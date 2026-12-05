module

public import PaperLib.Probability.HypoellipticDiffusion.ObservableGrowth
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Random Tensor Sequences and Entrywise Asymptotics

Develops random tensor sequences `RandomTensorSeq Ω V s` on a measurable space `Ω` with entries
in a seminormed additive commutative group `V`, entrywise power averages, asymptotic entrywise
magnitude predicates (`IsEntrywiseBigO`, `IsEntrywiseOmega`, `IsEntrywiseTheta`), almost-sure
polynomial-order error decay (`IsRandomScalarLittleOTilde`), moment-boundedness
(`HasEntrywiseBoundedMoments`), entrywise vanishing (`IsEntrywiseVanishing`), tensor equivalence
(`TensorEquiv`), and distributional equivalence (`TensorDistEquiv`, `TensorCondDistEquiv`).

## Main declarations

- `ProbabilityTheory.RandomTensorSeq`, `ProbabilityTheory.avgLast`,
  `ProbabilityTheory.entrySqAvg`, `ProbabilityTheory.entryPowAvg`: tensor ops and averages.
- `ProbabilityTheory.IsEntrywiseTheta`, `ProbabilityTheory.IsRandomScalarLittleOTilde`,
  `ProbabilityTheory.HasEntrywiseBoundedMoments`, `ProbabilityTheory.IsEntrywiseVanishing`,
  `ProbabilityTheory.TensorEquiv`, `ProbabilityTheory.TensorDistEquiv`,
  `ProbabilityTheory.TensorCondDistEquiv`: entrywise asymptotic scales and equivalences.
- `ProbabilityTheory.norm_sum_pow_le`, `ProbabilityTheory.tendsto_zero_ae_of_moment_bound`:
  power-mean norm inequality (with sharpness) and Markov–Borel–Cantelli convergence.
- `ProbabilityTheory.hasEntrywiseBoundedMoments_of_hasPolynomialGrowth_outerProd`,
  `ProbabilityTheory.isEntrywiseVanishing_of_pow_mean_bound`,
  `ProbabilityTheory.tensorEquiv_avgLast`,
  `ProbabilityTheory.tensorEquiv_of_tensorDistEquiv_const`: closure, sharpness, and equivalence.
-/

public section

open Filter MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

universe u

section TensorSeqOperations

variable {Ω : Type u} {V V' V₁ V₂ : Type*}

/-- A random tensor sequence of order `s` on `Ω` valued in `V`, indexed by ambient dimension
`n : ℕ` and multi-index `α : Fin s → Fin n`. -/
abbrev RandomTensorSeq (Ω : Type u) (V : Type*) (s : ℕ) : Type _ :=
  (n : ℕ) → Ω → (Fin s → Fin n) → V

/-- Lift a sequence of random scalars `c : ℕ → Ω → V` to an order-`0` random tensor sequence. -/
def scalarSeqOf (c : ℕ → Ω → V) : RandomTensorSeq Ω V 0 := fun n ω _ ↦ c n ω

theorem scalarSeqOf_def (c : ℕ → Ω → V) : scalarSeqOf c = fun n ω _ ↦ c n ω := by rfl

@[simp] theorem scalarSeqOf_apply (c : ℕ → Ω → V) (n : ℕ) (ω : Ω) (α : Fin 0 → Fin n) :
    scalarSeqOf c n ω α = c n ω := by rfl

/-- Project an order-`0` random tensor sequence to its underlying scalar sequence. -/
def toScalarSeq (x : RandomTensorSeq Ω V 0) (n : ℕ) (ω : Ω) : V := x n ω Fin.elim0

theorem toScalarSeq_def (x : RandomTensorSeq Ω V 0) :
    toScalarSeq x = fun n ω ↦ x n ω Fin.elim0 := by rfl

@[simp] theorem toScalarSeq_apply (x : RandomTensorSeq Ω V 0) (n : ℕ) (ω : Ω) :
    toScalarSeq x n ω = x n ω Fin.elim0 := by rfl

theorem toScalarSeq_scalarSeqOf (c : ℕ → Ω → V) (n : ℕ) (ω : Ω) :
    toScalarSeq (scalarSeqOf c) n ω = c n ω := by rfl

@[simp] theorem scalarSeqOf_toScalarSeq (x : RandomTensorSeq Ω V 0) :
    scalarSeqOf (toScalarSeq x) = x := by
  funext n ω α; rw [scalarSeqOf_apply, toScalarSeq_apply, Subsingleton.elim α Fin.elim0]

/-- Constant deterministic order-`0` random tensor sequence equal to `v : V`. -/
def constTensorSeq (v : V) : RandomTensorSeq Ω V 0 := fun _ _ _ ↦ v

theorem constTensorSeq_def (v : V) :
    (constTensorSeq v : RandomTensorSeq Ω V 0) = fun _ _ _ ↦ v := by rfl

@[simp] theorem constTensorSeq_apply (v : V) (n : ℕ) (ω : Ω) (α : Fin 0 → Fin n) :
    (constTensorSeq v : RandomTensorSeq Ω V 0) n ω α = v := by rfl

/-- Lift a sequence of random `n`-vectors to an order-`1` random tensor sequence. -/
def vecSeqOf (v : ∀ n : ℕ, Ω → Fin n → V) : RandomTensorSeq Ω V 1 := fun n ω α ↦ v n ω (α 0)

theorem vecSeqOf_def (v : ∀ n : ℕ, Ω → Fin n → V) :
    vecSeqOf v = fun n ω α ↦ v n ω (α 0) := by rfl

@[simp] theorem vecSeqOf_apply (v : ∀ n : ℕ, Ω → Fin n → V) (n : ℕ) (ω : Ω)
    (α : Fin 1 → Fin n) : vecSeqOf v n ω α = v n ω (α 0) := by rfl

/-- Lift a sequence of random `n × n` matrices to an order-`2` random tensor sequence. -/
def matSeqOf (A : ∀ n : ℕ, Ω → Fin n → Fin n → V) : RandomTensorSeq Ω V 2 :=
  fun n ω α ↦ A n ω (α 0) (α 1)

theorem matSeqOf_def (A : ∀ n : ℕ, Ω → Fin n → Fin n → V) :
    matSeqOf A = fun n ω α ↦ A n ω (α 0) (α 1) := by rfl

@[simp] theorem matSeqOf_apply (A : ∀ n : ℕ, Ω → Fin n → Fin n → V) (n : ℕ) (ω : Ω)
    (α : Fin 2 → Fin n) : matSeqOf A n ω α = A n ω (α 0) (α 1) := by rfl

/-- Entrywise sum of two random tensor sequences of order `s`. -/
def addTensorSeq [Add V] {s : ℕ} (x y : RandomTensorSeq Ω V s) : RandomTensorSeq Ω V s :=
  fun n ω α ↦ x n ω α + y n ω α

theorem addTensorSeq_def [Add V] {s : ℕ} (x y : RandomTensorSeq Ω V s) :
    addTensorSeq x y = fun n ω α ↦ x n ω α + y n ω α := by rfl

@[simp] theorem addTensorSeq_apply [Add V] {s : ℕ} (x y : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω)
    (α : Fin s → Fin n) : addTensorSeq x y n ω α = x n ω α + y n ω α := by rfl

/-- Entrywise difference of two random tensor sequences of order `s`. -/
def subTensorSeq [Sub V] {s : ℕ} (x y : RandomTensorSeq Ω V s) : RandomTensorSeq Ω V s :=
  fun n ω α ↦ x n ω α - y n ω α

theorem subTensorSeq_def [Sub V] {s : ℕ} (x y : RandomTensorSeq Ω V s) :
    subTensorSeq x y = fun n ω α ↦ x n ω α - y n ω α := by rfl

@[simp] theorem subTensorSeq_apply [Sub V] {s : ℕ} (x y : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω)
    (α : Fin s → Fin n) : subTensorSeq x y n ω α = x n ω α - y n ω α := by rfl

/-- Entrywise negation of a random tensor sequence of order `s`. -/
def negTensorSeq [Neg V] {s : ℕ} (x : RandomTensorSeq Ω V s) : RandomTensorSeq Ω V s :=
  fun n ω α ↦ -x n ω α

theorem negTensorSeq_def [Neg V] {s : ℕ} (x : RandomTensorSeq Ω V s) :
    negTensorSeq x = fun n ω α ↦ -x n ω α := by rfl

@[simp] theorem negTensorSeq_apply [Neg V] {s : ℕ} (x : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω)
    (α : Fin s → Fin n) : negTensorSeq x n ω α = -x n ω α := by rfl

/-- Entrywise scalar multiplication of a random tensor sequence of order `s`. -/
def smulTensorSeq {𝕜 : Type*} [SMul 𝕜 V] {s : ℕ} (c : 𝕜) (x : RandomTensorSeq Ω V s) :
    RandomTensorSeq Ω V s := fun n ω α ↦ c • x n ω α

theorem smulTensorSeq_def {𝕜 : Type*} [SMul 𝕜 V] {s : ℕ} (c : 𝕜) (x : RandomTensorSeq Ω V s) :
    smulTensorSeq c x = fun n ω α ↦ c • x n ω α := by rfl

@[simp] theorem smulTensorSeq_apply {𝕜 : Type*} [SMul 𝕜 V] {s : ℕ} (c : 𝕜)
    (x : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω) (α : Fin s → Fin n) :
    smulTensorSeq c x n ω α = c • x n ω α := by rfl

/-- Entrywise pairing of two random tensor sequences of the same order `s`. -/
def prodTensorSeq {s : ℕ} (x : RandomTensorSeq Ω V₁ s) (y : RandomTensorSeq Ω V₂ s) :
    RandomTensorSeq Ω (V₁ × V₂) s := fun n ω α ↦ (x n ω α, y n ω α)

theorem prodTensorSeq_def {s : ℕ} (x : RandomTensorSeq Ω V₁ s) (y : RandomTensorSeq Ω V₂ s) :
    prodTensorSeq x y = fun n ω α ↦ (x n ω α, y n ω α) := by rfl

@[simp] theorem prodTensorSeq_apply {s : ℕ} (x : RandomTensorSeq Ω V₁ s)
    (y : RandomTensorSeq Ω V₂ s) (n : ℕ) (ω : Ω) (α : Fin s → Fin n) :
    prodTensorSeq x y n ω α = (x n ω α, y n ω α) := by rfl

/-- Entrywise application of a map `φ : V → V'` across a random tensor sequence. -/
def broadcastTensorSeq (φ : V → V') {s : ℕ} (x : RandomTensorSeq Ω V s) :
    RandomTensorSeq Ω V' s := fun n ω α ↦ φ (x n ω α)

theorem broadcastTensorSeq_def (φ : V → V') {s : ℕ} (x : RandomTensorSeq Ω V s) :
    broadcastTensorSeq φ x = fun n ω α ↦ φ (x n ω α) := by rfl

@[simp] theorem broadcastTensorSeq_apply (φ : V → V') {s : ℕ} (x : RandomTensorSeq Ω V s)
    (n : ℕ) (ω : Ω) (α : Fin s → Fin n) : broadcastTensorSeq φ x n ω α = φ (x n ω α) := by rfl

/-- Semicolon product of two random tensor sequences of orders `s₁` and `s₂`, pairing entries
along `Fin.castAdd s₂` and `Fin.natAdd s₁`. -/
def semicolonProd {s₁ s₂ : ℕ} (x : RandomTensorSeq Ω V₁ s₁) (y : RandomTensorSeq Ω V₂ s₂) :
    RandomTensorSeq Ω (V₁ × V₂) (s₁ + s₂) :=
  fun n ω α ↦ (x n ω (α ∘ Fin.castAdd s₂), y n ω (α ∘ Fin.natAdd s₁))

theorem semicolonProd_def {s₁ s₂ : ℕ} (x : RandomTensorSeq Ω V₁ s₁)
    (y : RandomTensorSeq Ω V₂ s₂) : semicolonProd x y = fun n ω α ↦
      (x n ω (α ∘ Fin.castAdd s₂), y n ω (α ∘ Fin.natAdd s₁)) := by rfl

@[simp] theorem semicolonProd_apply {s₁ s₂ : ℕ} (x : RandomTensorSeq Ω V₁ s₁)
    (y : RandomTensorSeq Ω V₂ s₂) (n : ℕ) (ω : Ω) (α : Fin (s₁ + s₂) → Fin n) :
    semicolonProd x y n ω α = (x n ω (α ∘ Fin.castAdd s₂), y n ω (α ∘ Fin.natAdd s₁)) := by rfl

theorem semicolonProd_append {s₁ s₂ : ℕ} (x : RandomTensorSeq Ω V₁ s₁)
    (y : RandomTensorSeq Ω V₂ s₂) (n : ℕ) (ω : Ω) (α : Fin s₁ → Fin n) (β : Fin s₂ → Fin n) :
    semicolonProd x y n ω (Fin.append α β) = (x n ω α, y n ω β) := by
  simp [semicolonProd_apply, Function.comp_def]

/-- Generalized outer product combining `x` and `y` via a binary map `ψ : V₁ → V₂ → V'`. -/
def outerProd (ψ : V₁ → V₂ → V') {s₁ s₂ : ℕ} (x : RandomTensorSeq Ω V₁ s₁)
    (y : RandomTensorSeq Ω V₂ s₂) : RandomTensorSeq Ω V' (s₁ + s₂) :=
  fun n ω α ↦ ψ (x n ω (α ∘ Fin.castAdd s₂)) (y n ω (α ∘ Fin.natAdd s₁))

theorem outerProd_def (ψ : V₁ → V₂ → V') {s₁ s₂ : ℕ} (x : RandomTensorSeq Ω V₁ s₁)
    (y : RandomTensorSeq Ω V₂ s₂) : outerProd ψ x y = fun n ω α ↦
      ψ (x n ω (α ∘ Fin.castAdd s₂)) (y n ω (α ∘ Fin.natAdd s₁)) := by rfl

@[simp] theorem outerProd_apply (ψ : V₁ → V₂ → V') {s₁ s₂ : ℕ} (x : RandomTensorSeq Ω V₁ s₁)
    (y : RandomTensorSeq Ω V₂ s₂) (n : ℕ) (ω : Ω) (α : Fin (s₁ + s₂) → Fin n) :
    outerProd ψ x y n ω α = ψ (x n ω (α ∘ Fin.castAdd s₂)) (y n ω (α ∘ Fin.natAdd s₁)) := by rfl

theorem outerProd_append (ψ : V₁ → V₂ → V') {s₁ s₂ : ℕ} (x : RandomTensorSeq Ω V₁ s₁)
    (y : RandomTensorSeq Ω V₂ s₂) (n : ℕ) (ω : Ω) (α : Fin s₁ → Fin n) (β : Fin s₂ → Fin n) :
    outerProd ψ x y n ω (Fin.append α β) = ψ (x n ω α) (y n ω β) := by
  simp [outerProd_apply, Function.comp_def]

/-- Empirical average over the last `r` tensor indices. -/
noncomputable def avgLast [AddCommMonoid V] [Module ℝ V] {s r : ℕ}
    (x : RandomTensorSeq Ω V (s + r)) : RandomTensorSeq Ω V s :=
  fun (n : ℕ) ω α ↦ ((1 : ℝ) / (n : ℝ) ^ r) • ∑ β : Fin r → Fin n, x n ω (Fin.append α β)

theorem avgLast_def [AddCommMonoid V] [Module ℝ V] {s r : ℕ} (x : RandomTensorSeq Ω V (s + r)) :
    avgLast x = fun (n : ℕ) ω α ↦
      ((1 : ℝ) / (n : ℝ) ^ r) • ∑ β : Fin r → Fin n, x n ω (Fin.append α β) := by rfl

@[simp] theorem avgLast_apply [AddCommMonoid V] [Module ℝ V] {s r : ℕ}
    (x : RandomTensorSeq Ω V (s + r)) (n : ℕ) (ω : Ω) (α : Fin s → Fin n) : avgLast x n ω α =
      ((1 : ℝ) / (n : ℝ) ^ r) • ∑ β : Fin r → Fin n, x n ω (Fin.append α β) := by rfl

/-- Empirical entrywise `p`-th power average `(1 / n^s) ∑ α, ‖x n ω α‖ ^ p`. -/
noncomputable def entryPowAvg [SeminormedAddCommGroup V] (p : ℕ) {s : ℕ}
    (x : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ) ^ s) * ∑ α : Fin s → Fin n, ‖x n ω α‖ ^ p

theorem entryPowAvg_def [SeminormedAddCommGroup V] (p : ℕ) {s : ℕ} (x : RandomTensorSeq Ω V s) :
    entryPowAvg p x =
      fun (n : ℕ) ω ↦ (1 / (n : ℝ) ^ s) * ∑ α : Fin s → Fin n, ‖x n ω α‖ ^ p := by rfl

theorem entryPowAvg_apply [SeminormedAddCommGroup V] (p : ℕ) {s : ℕ}
    (x : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω) :
    entryPowAvg p x n ω = (1 / (n : ℝ) ^ s) * ∑ α : Fin s → Fin n, ‖x n ω α‖ ^ p := by rfl

theorem entryPowAvg_nonneg [SeminormedAddCommGroup V] (p : ℕ) {s : ℕ}
    (x : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω) : 0 ≤ entryPowAvg p x n ω :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) p)

/-- Empirical entrywise second moment `(1 / n^s) ∑ α, ‖x n ω α‖ ^ 2`. -/
noncomputable def entrySqAvg [SeminormedAddCommGroup V] {s : ℕ}
    (x : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ) ^ s) * ∑ α : Fin s → Fin n, ‖x n ω α‖ ^ 2

theorem entrySqAvg_def [SeminormedAddCommGroup V] {s : ℕ} (x : RandomTensorSeq Ω V s) :
    entrySqAvg x =
      fun (n : ℕ) ω ↦ (1 / (n : ℝ) ^ s) * ∑ α : Fin s → Fin n, ‖x n ω α‖ ^ 2 := by rfl

theorem entrySqAvg_apply [SeminormedAddCommGroup V] {s : ℕ} (x : RandomTensorSeq Ω V s)
    (n : ℕ) (ω : Ω) :
    entrySqAvg x n ω = (1 / (n : ℝ) ^ s) * ∑ α : Fin s → Fin n, ‖x n ω α‖ ^ 2 := by rfl

@[simp] theorem entryPowAvg_two [SeminormedAddCommGroup V] {s : ℕ} (x : RandomTensorSeq Ω V s) :
    entryPowAvg 2 x = entrySqAvg x := by rfl

theorem entrySqAvg_nonneg [SeminormedAddCommGroup V] {s : ℕ} (x : RandomTensorSeq Ω V s)
    (n : ℕ) (ω : Ω) : 0 ≤ entrySqAvg x n ω := entryPowAvg_nonneg 2 x n ω

@[simp] theorem entrySqAvg_zero [SeminormedAddCommGroup V] {s : ℕ} (n : ℕ) (ω : Ω) :
    entrySqAvg (0 : RandomTensorSeq Ω V s) n ω = 0 := by simp [entrySqAvg_apply]

@[simp] theorem entryPowAvg_zero [SeminormedAddCommGroup V] {p s : ℕ} (hp : 1 ≤ p)
    (n : ℕ) (ω : Ω) : entryPowAvg p (0 : RandomTensorSeq Ω V s) n ω = 0 := by
  simp [entryPowAvg_apply, Nat.ne_of_gt hp]

@[simp] theorem entrySqAvg_neg [SeminormedAddCommGroup V] {s : ℕ} (x : RandomTensorSeq Ω V s)
    (n : ℕ) (ω : Ω) : entrySqAvg (negTensorSeq x) n ω = entrySqAvg x n ω := by
  simp [entrySqAvg_apply]

@[simp] theorem entryPowAvg_neg [SeminormedAddCommGroup V] (p : ℕ) {s : ℕ}
    (x : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω) :
    entryPowAvg p (negTensorSeq x) n ω = entryPowAvg p x n ω := by simp [entryPowAvg_apply]

end TensorSeqOperations

section AsymptoticPredicates

variable {Ω Ω₁ Ω₂ : Type*} {V V₁ V₂ : Type*}

/-- Almost-sure entrywise `O(n^{-a})` bound: `(n : ℝ) ^ (2 * a) * entrySqAvg x n ω` is
eventually bounded for `μ`-a.e. `ω`. -/
def IsEntrywiseBigO [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω) (a : ℝ)
    {s : ℕ} (x : RandomTensorSeq Ω V s) : Prop :=
  ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 * a) * entrySqAvg x n ω ≤ C

theorem isEntrywiseBigO_iff [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω)
    (a : ℝ) {s : ℕ} (x : RandomTensorSeq Ω V s) :
    IsEntrywiseBigO μ a x ↔ ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 * a) * entrySqAvg x n ω ≤ C := Iff.rfl

/-- Almost-sure entrywise `Ω(n^{-a})` lower bound: `(n : ℝ) ^ (2 * a) * entrySqAvg x n ω` is
eventually bounded away from zero for `μ`-a.e. `ω`. -/
def IsEntrywiseOmega [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω) (a : ℝ)
    {s : ℕ} (x : RandomTensorSeq Ω V s) : Prop :=
  ∀ᵐ ω ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ (2 * a) * entrySqAvg x n ω

theorem isEntrywiseOmega_iff [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω)
    (a : ℝ) {s : ℕ} (x : RandomTensorSeq Ω V s) :
    IsEntrywiseOmega μ a x ↔ ∀ᵐ ω ∂μ, ∃ c : ℝ, 0 < c ∧
      ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ (2 * a) * entrySqAvg x n ω := Iff.rfl

/-- Almost-sure entrywise `Θ(n^{-a})` scale: both `IsEntrywiseBigO` and `IsEntrywiseOmega`. -/
def IsEntrywiseTheta [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω) (a : ℝ)
    {s : ℕ} (x : RandomTensorSeq Ω V s) : Prop :=
  IsEntrywiseBigO μ a x ∧ IsEntrywiseOmega μ a x

theorem isEntrywiseTheta_iff [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω)
    (a : ℝ) {s : ℕ} (x : RandomTensorSeq Ω V s) :
    IsEntrywiseTheta μ a x ↔ IsEntrywiseBigO μ a x ∧ IsEntrywiseOmega μ a x := Iff.rfl

theorem isEntrywiseTheta_iff_exists [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω)
    (a : ℝ) {s : ℕ} (x : RandomTensorSeq Ω V s) :
    IsEntrywiseTheta μ a x ↔
      ∀ᵐ ω ∂μ, ∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        c ≤ (n : ℝ) ^ (2 * a) * entrySqAvg x n ω ∧
        (n : ℝ) ^ (2 * a) * entrySqAvg x n ω ≤ C := by
  rw [isEntrywiseTheta_iff, isEntrywiseBigO_iff, isEntrywiseOmega_iff]
  refine ⟨fun ⟨hO, hΩ⟩ ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · filter_upwards [hO, hΩ] with ω ⟨C, _, hC⟩ ⟨c, hc, hclo⟩; exact ⟨c, C, hc, hclo.and hC⟩
  · filter_upwards [h] with ω ⟨_, C, _, hω⟩
    exact ⟨max C 1, by positivity, hω.mono fun _ hn ↦ hn.2.trans (le_max_left C 1)⟩
  · filter_upwards [h] with ω ⟨c, _, hc, hω⟩; exact ⟨c, hc, hω.mono fun _ hn ↦ hn.1⟩

theorem IsEntrywiseTheta.bigO [MeasurableSpace Ω] [SeminormedAddCommGroup V] {μ : Measure Ω}
    {a : ℝ} {s : ℕ} {x : RandomTensorSeq Ω V s} (h : IsEntrywiseTheta μ a x) :
    IsEntrywiseBigO μ a x := h.1

theorem IsEntrywiseTheta.omega [MeasurableSpace Ω] [SeminormedAddCommGroup V] {μ : Measure Ω}
    {a : ℝ} {s : ℕ} {x : RandomTensorSeq Ω V s} (h : IsEntrywiseTheta μ a x) :
    IsEntrywiseOmega μ a x := h.2

/-- Almost-sure `õ(n^k)` decay for a random scalar sequence `c : ℕ → Ω → V`. -/
def IsRandomScalarLittleOTilde [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω)
    (k : ℝ) (c : ℕ → Ω → V) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-k - ε) * ‖c n ω‖) atTop (nhds 0)

theorem isRandomScalarLittleOTilde_iff [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    (μ : Measure Ω) (k : ℝ) (c : ℕ → Ω → V) :
    IsRandomScalarLittleOTilde μ k c ↔ ∀ ε : ℝ, 0 < ε →
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-k - ε) * ‖c n ω‖) atTop (nhds 0) := Iff.rfl

/-- Almost-sure entrywise bounded moments: every `p`-th power average (`1 ≤ p`) is `õ(1)`. -/
def HasEntrywiseBoundedMoments [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω)
    {s : ℕ} (x : RandomTensorSeq Ω V s) : Prop :=
  ∀ p : ℕ, 1 ≤ p → IsRandomScalarLittleOTilde μ 0 (fun n ω ↦ entryPowAvg p x n ω)

theorem hasEntrywiseBoundedMoments_iff [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    (μ : Measure Ω) {s : ℕ} (x : RandomTensorSeq Ω V s) :
    HasEntrywiseBoundedMoments μ x ↔
      ∀ p : ℕ, 1 ≤ p → IsRandomScalarLittleOTilde μ 0 (fun n ω ↦ entryPowAvg p x n ω) := Iff.rfl

/-- Almost-sure entrywise vanishing: `entrySqAvg x` is `õ(n^{-1})`. -/
def IsEntrywiseVanishing [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω)
    {s : ℕ} (x : RandomTensorSeq Ω V s) : Prop :=
  IsRandomScalarLittleOTilde μ (-1) (fun n ω ↦ entrySqAvg x n ω)

theorem isEntrywiseVanishing_iff [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω)
    {s : ℕ} (x : RandomTensorSeq Ω V s) :
    IsEntrywiseVanishing μ x ↔
      IsRandomScalarLittleOTilde μ (-1) (fun n ω ↦ entrySqAvg x n ω) := Iff.rfl

/-- Almost-sure entrywise equivalence `x ≈ y`: `subTensorSeq x y` is `IsEntrywiseVanishing`. -/
def TensorEquiv [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω)
    {s : ℕ} (x y : RandomTensorSeq Ω V s) : Prop :=
  IsEntrywiseVanishing μ (subTensorSeq x y)

theorem tensorEquiv_iff [MeasurableSpace Ω] [SeminormedAddCommGroup V] (μ : Measure Ω) {s : ℕ}
    (x y : RandomTensorSeq Ω V s) :
    TensorEquiv μ x y ↔ IsEntrywiseVanishing μ (subTensorSeq x y) := Iff.rfl

/-- Distributional equivalence of random tensor sequences: joint sequence law equality after
almost-sure entrywise vanishing perturbations. -/
def TensorDistEquiv [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [SeminormedAddCommGroup V]
    [MeasurableSpace V] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) {s : ℕ}
    (x : RandomTensorSeq Ω₁ V s) (y : RandomTensorSeq Ω₂ V s) : Prop :=
  ∃ (x' : RandomTensorSeq Ω₁ V s) (y' : RandomTensorSeq Ω₂ V s), TensorEquiv μ₁ x' x ∧
    TensorEquiv μ₂ y' y ∧ Measurable (fun ω n ↦ x' n ω) ∧ Measurable (fun ω n ↦ y' n ω) ∧
    Measure.map (fun ω n ↦ x' n ω) μ₁ = Measure.map (fun ω n ↦ y' n ω) μ₂

theorem tensorDistEquiv_iff [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [SeminormedAddCommGroup V]
    [MeasurableSpace V] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) {s : ℕ}
    (x : RandomTensorSeq Ω₁ V s) (y : RandomTensorSeq Ω₂ V s) :
    TensorDistEquiv μ₁ μ₂ x y ↔ ∃ (x' : RandomTensorSeq Ω₁ V s) (y' : RandomTensorSeq Ω₂ V s),
      TensorEquiv μ₁ x' x ∧ TensorEquiv μ₂ y' y ∧ Measurable (fun ω n ↦ x' n ω) ∧
      Measurable (fun ω n ↦ y' n ω) ∧
      Measure.map (fun ω n ↦ x' n ω) μ₁ = Measure.map (fun ω n ↦ y' n ω) μ₂ := Iff.rfl

/-- Conditional distributional equivalence of `(x, y)` given `(z, z')` of possibly different
orders `s₁` and `s₂`, via `semicolonProd z x` and `semicolonProd z' y`. -/
def TensorCondDistEquiv [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [SeminormedAddCommGroup V₁] [MeasurableSpace V₁] [SeminormedAddCommGroup V₂]
    [MeasurableSpace V₂] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) {s₁ s₂ : ℕ}
    (z : RandomTensorSeq Ω₁ V₁ s₁) (z' : RandomTensorSeq Ω₂ V₁ s₁)
    (x : RandomTensorSeq Ω₁ V₂ s₂) (y : RandomTensorSeq Ω₂ V₂ s₂) : Prop :=
  TensorDistEquiv μ₁ μ₂ (semicolonProd z x) (semicolonProd z' y)

theorem tensorCondDistEquiv_iff [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [SeminormedAddCommGroup V₁] [MeasurableSpace V₁] [SeminormedAddCommGroup V₂]
    [MeasurableSpace V₂] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) {s₁ s₂ : ℕ}
    (z : RandomTensorSeq Ω₁ V₁ s₁) (z' : RandomTensorSeq Ω₂ V₁ s₁)
    (x : RandomTensorSeq Ω₁ V₂ s₂) (y : RandomTensorSeq Ω₂ V₂ s₂) :
    TensorCondDistEquiv μ₁ μ₂ z z' x y ↔
      TensorDistEquiv μ₁ μ₂ (semicolonProd z x) (semicolonProd z' y) := Iff.rfl

end AsymptoticPredicates

section ElementaryTools

private lemma tendsto_nat_rpow_neg {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-ε)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop

/-- Power-mean norm inequality: for `1 ≤ m` and any finite sum `∑ i ∈ s, a i` in a seminormed
additive commutative group, `‖∑ i ∈ s, a i‖ ^ m ≤ (#s : ℝ) ^ (m - 1) * ∑ i ∈ s, ‖a i‖ ^ m`. -/
theorem norm_sum_pow_le {ι V : Type*} [SeminormedAddCommGroup V] (s : Finset ι) (a : ι → V)
    {m : ℕ} (hm : 1 ≤ m) :
    ‖∑ i ∈ s, a i‖ ^ m ≤ (s.card : ℝ) ^ (m - 1) * ∑ i ∈ s, ‖a i‖ ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp only [Nat.add_sub_cancel]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hpow := pow_sum_div_card_le_sum_pow (s := s) (fun i _ ↦ norm_nonneg (a i)) k
    rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hs.card_pos) k),
      mul_comm _ ((s.card : ℝ) ^ k)] at hpow
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s a) _).trans hpow

/-- Sharpness of the negative-exponent harmonic bound `(∑ i, a i)⁻¹ ≤ k⁻² ∑ i, (a i)⁻¹`:
strict inequality fails for `k = 2` and `a = ![1, 1]`. -/
theorem exists_sum_pow_neg_one_lt_false :
    ∃ (k : ℕ) (a : Fin k → ℝ), 0 < k ∧ (∀ i, 0 < a i) ∧
      ¬ ((∑ i, a i) ^ (-1 : ℤ) < (k : ℝ) ^ (-2 : ℤ) * ∑ i, a i ^ (-1 : ℤ)) :=
  ⟨2, ![1, 1], by norm_num, fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Non-extension of `ProbabilityTheory.norm_sum_pow_le` to negative integer exponents on normed
groups: `k = 2` and `a = ![2, -1]` violate `‖∑ i, a i‖⁻¹ ≤ k⁻² ∑ i, ‖a i‖⁻¹`. -/
theorem exists_norm_sum_pow_neg_one_gt :
    ∃ (k : ℕ) (a : Fin k → ℝ), 0 < k ∧ (∀ i, a i ≠ 0) ∧
      (k : ℝ) ^ (-2 : ℤ) * ∑ i, ‖a i‖ ^ (-1 : ℤ) < ‖∑ i, a i‖ ^ (-1 : ℤ) :=
  ⟨2, ![2, -1], by norm_num, fun i ↦ by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Almost-sure convergence to zero from polynomial-decay `2p`-moments (`1 ≤ p`, `0 < γ`) via
Markov's inequality and the first Borel–Cantelli lemma. -/
theorem tendsto_zero_ae_of_moment_bound {Ω V : Type*} [MeasurableSpace Ω]
    [SeminormedAddCommGroup V] {μ : Measure Ω} {X : ℕ → Ω → V} {p : ℕ} (_hp : 1 ≤ p)
    {c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 < γ)
    (hbound : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω ↦ ‖X n ω‖ ^ (2 * p)) μ ∧
      ∫ ω, ‖X n ω‖ ^ (2 * p) ∂μ ≤ c * (n : ℝ) ^ (-1 - γ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X n ω) atTop (nhds 0) := by
  have hsingle : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ‖X n ω‖ < 1 / ((k : ℝ) + 1) := by
    intro k; set δ : ℝ := 1 / ((k : ℝ) + 1); have hδ : 0 < δ := by positivity
    let s : ℕ → Set Ω := fun n ↦ {ω | δ ≤ ‖X (n + 1) ω‖}
    have hs_le : ∀ n : ℕ, μ (s n) ≤
        ENNReal.ofReal (c / δ ^ (2 * p)) * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (-1 - γ)) := by
      intro n; obtain ⟨hint, hle⟩ := hbound (n + 1) (Nat.succ_pos n)
      have hmarkov : ENNReal.ofReal (δ ^ (2 * p)) * μ (s n) ≤
          ENNReal.ofReal (c * ((n + 1 : ℕ) : ℝ) ^ (-1 - γ)) :=
        ((mul_le_mul_of_nonneg_left (measure_mono fun ω hω ↦
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hδ.le hω (2 * p))) bot_le).trans
          (mul_meas_ge_le_lintegral₀ hint.aemeasurable.ennreal_ofReal _)).trans (by
            rw [← ofReal_integral_eq_lintegral_ofReal hint
              (Eventually.of_forall fun _ ↦ by positivity)]
            exact ENNReal.ofReal_le_ofReal hle)
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
        (Or.inl ENNReal.ofReal_ne_top)] at hmarkov
      exact hmarkov.trans_eq (by rw [← ENNReal.ofReal_div_of_pos (pow_pos hδ _),
        ← ENNReal.ofReal_mul (div_nonneg hc (pow_pos hδ _).le)]; congr 1; ring)
    have hsumm : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 - γ)) :=
      (Real.summable_nat_rpow.2 (by linarith)).comp_injective Nat.succ_injective
    have htsum : (∑' n : ℕ, μ (s n)) ≠ ∞ := ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsumm.tsum_ofReal_ne_top)
      (by rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum hs_le)
    filter_upwards [ae_eventually_notMem htsum] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    exact eventually_atTop.2 ⟨N + 1, fun n hn ↦ lt_of_not_ge fun hle ↦
      hN (n - 1) (by omega) (by simpa [s, Nat.sub_add_cancel (by omega : 1 ≤ n)] using hle)⟩
  filter_upwards [ae_all_iff.mpr hsingle] with ω hω
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro η hη; obtain ⟨k, hk⟩ := exists_nat_one_div_lt hη
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω k)
  exact ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using (hN n hn).trans hk⟩

end ElementaryTools

section LittleOTildeAndEquiv

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Zero scalar sequence is `õ(n^k)`. -/
theorem isRandomScalarLittleOTilde_zero {V : Type*} [SeminormedAddCommGroup V]
    (μ : Measure Ω) (k : ℝ) : IsRandomScalarLittleOTilde μ k (fun _ _ ↦ (0 : V)) :=
  fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp

/-- Closure of `ProbabilityTheory.IsRandomScalarLittleOTilde` under pointwise addition. -/
theorem isRandomScalarLittleOTilde_add {V : Type*} [SeminormedAddCommGroup V]
    {μ : Measure Ω} {k : ℝ} {c₁ c₂ : ℕ → Ω → V}
    (h₁ : IsRandomScalarLittleOTilde μ k c₁) (h₂ : IsRandomScalarLittleOTilde μ k c₂) :
    IsRandomScalarLittleOTilde μ k (fun n ω ↦ c₁ n ω + c₂ n ω) := fun ε hε ↦ by
  filter_upwards [h₁ ε hε, h₂ ε hε] with ω hω₁ hω₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hω₁.add hω₂) (fun _ ↦ by positivity) fun n ↦
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans_eq (mul_add _ _ _)

/-- Closure of `ProbabilityTheory.IsRandomScalarLittleOTilde` under pointwise negation. -/
theorem isRandomScalarLittleOTilde_neg {V : Type*} [SeminormedAddCommGroup V]
    {μ : Measure Ω} {k : ℝ} {c : ℕ → Ω → V} (h : IsRandomScalarLittleOTilde μ k c) :
    IsRandomScalarLittleOTilde μ k (fun n ω ↦ -c n ω) :=
  fun ε hε ↦ (h ε hε).mono fun _ hω ↦ by simpa [norm_neg] using hω

/-- Closure of `ProbabilityTheory.IsRandomScalarLittleOTilde` under `ℝ`-scalar multiplication. -/
theorem isRandomScalarLittleOTilde_const_mul {μ : Measure Ω} {k : ℝ} (r : ℝ)
    {c : ℕ → Ω → ℝ} (h : IsRandomScalarLittleOTilde μ k c) :
    IsRandomScalarLittleOTilde μ k (fun n ω ↦ r * c n ω) := fun ε hε ↦ by
  filter_upwards [h ε hε] with ω hω
  simpa [Real.norm_eq_abs, abs_mul, mul_left_comm] using hω.const_mul |r|

/-- Closure of `ProbabilityTheory.IsRandomScalarLittleOTilde` under bounded scalar
multiplication. -/
theorem isRandomScalarLittleOTilde_const_smul {𝕜 V : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup V] [SMulZeroClass 𝕜 V] [IsBoundedSMul 𝕜 V]
    {μ : Measure Ω} {k : ℝ} (r : 𝕜) {c : ℕ → Ω → V} (h : IsRandomScalarLittleOTilde μ k c) :
    IsRandomScalarLittleOTilde μ k (fun n ω ↦ r • c n ω) := fun ε hε ↦ by
  filter_upwards [h ε hε] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hω.const_mul ‖r‖) (fun _ ↦ by positivity) fun n ↦
      (mul_le_mul_of_nonneg_left (norm_smul_le r (c n ω)) (by positivity)).trans_eq
        (mul_left_comm _ _ _)

/-- Domination closure of `ProbabilityTheory.IsRandomScalarLittleOTilde`. -/
theorem isRandomScalarLittleOTilde_of_le {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] {μ : Measure Ω} {k : ℝ}
    {c₁ : ℕ → Ω → V₁} {c₂ : ℕ → Ω → V₂}
    (hle : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ‖c₁ n ω‖ ≤ ‖c₂ n ω‖)
    (h₂ : IsRandomScalarLittleOTilde μ k c₂) : IsRandomScalarLittleOTilde μ k c₁ := fun ε hε ↦ by
  filter_upwards [hle, h₂ ε hε] with ω hωle hω₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω₂
    (Eventually.of_forall fun _ ↦ by positivity)
    (hωle.mono fun _ hn ↦ mul_le_mul_of_nonneg_left hn (by positivity))

private lemma littleOTilde_of_le_nonneg {μ : Measure Ω} {k : ℝ} {f g : ℕ → Ω → ℝ}
    (hf : ∀ n ω, 0 ≤ f n ω) (hg : ∀ n ω, 0 ≤ g n ω) (hle : ∀ n ω, f n ω ≤ g n ω)
    (h : IsRandomScalarLittleOTilde μ k g) : IsRandomScalarLittleOTilde μ k f :=
  isRandomScalarLittleOTilde_of_le (Eventually.of_forall fun ω ↦ Eventually.of_forall fun n ↦
    by simpa [Real.norm_eq_abs, abs_of_nonneg (hf n ω), abs_of_nonneg (hg n ω)] using hle n ω) h

/-- Monotonicity of `ProbabilityTheory.IsRandomScalarLittleOTilde` in the exponent `k`. -/
theorem isRandomScalarLittleOTilde_mono {V : Type*} [SeminormedAddCommGroup V]
    {μ : Measure Ω} {k₁ k₂ : ℝ} (hk : k₁ ≤ k₂) {c : ℕ → Ω → V}
    (h : IsRandomScalarLittleOTilde μ k₁ c) : IsRandomScalarLittleOTilde μ k₂ c := fun ε hε ↦ by
  filter_upwards [h ε hε] with ω hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω
    (Eventually.of_forall fun _ ↦ by positivity) (eventually_atTop.2 ⟨1, fun _ hn ↦
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
        (by linarith)) (norm_nonneg _)⟩)

/-- The zero random tensor sequence is entrywise vanishing. -/
theorem isEntrywiseVanishing_zero {V : Type*} [SeminormedAddCommGroup V] (μ : Measure Ω)
    {s : ℕ} : IsEntrywiseVanishing μ (0 : RandomTensorSeq Ω V s) := by
  simpa [isEntrywiseVanishing_iff, entrySqAvg_zero] using
    isRandomScalarLittleOTilde_zero (V := ℝ) μ (-1)

omit [MeasurableSpace Ω] in
private lemma entrySqAvg_add_le {V : Type*} [SeminormedAddCommGroup V] {s : ℕ}
    (x y : RandomTensorSeq Ω V s) (n : ℕ) (ω : Ω) :
    entrySqAvg (addTensorSeq x y) n ω ≤ 2 * (entrySqAvg x n ω + entrySqAvg y n ω) := by
  simp only [entrySqAvg_apply, ← mul_add, mul_left_comm (2 : ℝ) (1 / (n : ℝ) ^ s)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x n ω α) (y n ω α)) 2
  simpa [addTensorSeq_apply] using h1.trans (by nlinarith [sq_nonneg (‖x n ω α‖ - ‖y n ω α‖)])

/-- Closure of `ProbabilityTheory.IsEntrywiseVanishing` under entrywise addition. -/
theorem isEntrywiseVanishing_add {V : Type*} [SeminormedAddCommGroup V] {μ : Measure Ω} {s : ℕ}
    {x y : RandomTensorSeq Ω V s} (hx : IsEntrywiseVanishing μ x)
    (hy : IsEntrywiseVanishing μ y) : IsEntrywiseVanishing μ (addTensorSeq x y) :=
  littleOTilde_of_le_nonneg (entrySqAvg_nonneg _) (fun n ω ↦ mul_nonneg zero_le_two
      (add_nonneg (entrySqAvg_nonneg x n ω) (entrySqAvg_nonneg y n ω)))
    (entrySqAvg_add_le x y)
    (isRandomScalarLittleOTilde_const_mul 2 (isRandomScalarLittleOTilde_add hx hy))

/-- Closure of `ProbabilityTheory.IsEntrywiseVanishing` under entrywise negation. -/
theorem isEntrywiseVanishing_neg {V : Type*} [SeminormedAddCommGroup V] {μ : Measure Ω}
    {s : ℕ} {x : RandomTensorSeq Ω V s} (hx : IsEntrywiseVanishing μ x) :
    IsEntrywiseVanishing μ (negTensorSeq x) := by
  simpa [isEntrywiseVanishing_iff, entrySqAvg_neg] using hx

/-- Closure of `ProbabilityTheory.IsEntrywiseVanishing` under bounded scalar multiplication. -/
theorem isEntrywiseVanishing_smul {𝕜 V : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup V]
    [SMulZeroClass 𝕜 V] [IsBoundedSMul 𝕜 V] {μ : Measure Ω} {s : ℕ} (c : 𝕜)
    {x : RandomTensorSeq Ω V s} (hx : IsEntrywiseVanishing μ x) :
    IsEntrywiseVanishing μ (smulTensorSeq c x) :=
  littleOTilde_of_le_nonneg (entrySqAvg_nonneg _)
    (fun n ω ↦ mul_nonneg (sq_nonneg _) (entrySqAvg_nonneg x n ω)) (fun n ω ↦ by
      simp only [entrySqAvg_apply, mul_left_comm (‖c‖ ^ 2) (1 / (n : ℝ) ^ s)]
      refine mul_le_mul_of_nonneg_left (by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [smulTensorSeq_apply, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_smul_le _ _) 2) (by positivity))
    (isRandomScalarLittleOTilde_const_mul (‖c‖ ^ 2) hx)

omit [MeasurableSpace Ω] in
private lemma entryPowAvg_prod_ge {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] (p : ℕ) {s : ℕ} (x : RandomTensorSeq Ω V₁ s)
    (y : RandomTensorSeq Ω V₂ s) (n : ℕ) (ω : Ω) :
    entryPowAvg p x n ω ≤ entryPowAvg p (prodTensorSeq x y) n ω ∧
      entryPowAvg p y n ω ≤ entryPowAvg p (prodTensorSeq x y) n ω :=
  ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (by rw [prodTensorSeq_apply, Prod.norm_def]; exact le_max_left _ _) p) (by positivity),
   mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    (by rw [prodTensorSeq_apply, Prod.norm_def]; exact le_max_right _ _) p) (by positivity)⟩

omit [MeasurableSpace Ω] in
private lemma entryPowAvg_prod_le_add {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] (p : ℕ) {s : ℕ} (x : RandomTensorSeq Ω V₁ s)
    (y : RandomTensorSeq Ω V₂ s) (n : ℕ) (ω : Ω) :
    entryPowAvg p (prodTensorSeq x y) n ω ≤ entryPowAvg p x n ω + entryPowAvg p y n ω := by
  simp only [entryPowAvg_apply]; rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ ?_) (by positivity)
  rw [prodTensorSeq_apply, Prod.norm_def]
  rcases max_cases ‖x n ω α‖ ‖y n ω α‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  exacts [le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)]

/-- Characterization of entrywise vanishing for paired tensor sequences. -/
theorem isEntrywiseVanishing_prod_iff {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] {μ : Measure Ω} {s : ℕ}
    (x : RandomTensorSeq Ω V₁ s) (y : RandomTensorSeq Ω V₂ s) :
    IsEntrywiseVanishing μ (prodTensorSeq x y) ↔
      IsEntrywiseVanishing μ x ∧ IsEntrywiseVanishing μ y :=
  ⟨fun h ↦ ⟨littleOTilde_of_le_nonneg (entrySqAvg_nonneg _) (entrySqAvg_nonneg _)
        (fun n ω ↦ (entryPowAvg_prod_ge 2 x y n ω).1) h,
      littleOTilde_of_le_nonneg (entrySqAvg_nonneg _) (entrySqAvg_nonneg _)
        (fun n ω ↦ (entryPowAvg_prod_ge 2 x y n ω).2) h⟩,
   fun ⟨hx, hy⟩ ↦ littleOTilde_of_le_nonneg (entrySqAvg_nonneg _)
      (fun n ω ↦ add_nonneg (entrySqAvg_nonneg x n ω) (entrySqAvg_nonneg y n ω))
      (entryPowAvg_prod_le_add 2 x y) (isRandomScalarLittleOTilde_add hx hy)⟩

/-- Entrywise `O(n^{-a})` scaling for `a ≥ 1 / 2` implies `IsEntrywiseVanishing`. -/
theorem isEntrywiseVanishing_of_isEntrywiseBigO {V : Type*} [SeminormedAddCommGroup V]
    {μ : Measure Ω} {a : ℝ} (ha : 1 / 2 ≤ a) {s : ℕ} {x : RandomTensorSeq Ω V s}
    (hx : IsEntrywiseBigO μ a x) : IsEntrywiseVanishing μ x := fun ε hε ↦ by
  filter_upwards [hx] with ω ⟨C, _, hω⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_nat_rpow_neg hε).const_mul C)
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [hω, eventually_ge_atTop 1] with n hn hn1
  rw [Real.norm_eq_abs, abs_of_nonneg (entrySqAvg_nonneg x n ω)]
  refine (mul_le_mul hn (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1)
    (by linarith : (1 : ℝ) - ε - 2 * a ≤ -ε)) (by positivity) (by positivity)).trans_eq' ?_
  rw [mul_right_comm, ← Real.rpow_add (Nat.cast_pos.mpr hn1)]; ring_nf

/-- `IsEntrywiseVanishing` implies `IsEntrywiseBigO` at every exponent `a < 1 / 2`. -/
theorem isEntrywiseBigO_of_isEntrywiseVanishing {V : Type*} [SeminormedAddCommGroup V]
    {μ : Measure Ω} {a : ℝ} (ha : a < 1 / 2) {s : ℕ} {x : RandomTensorSeq Ω V s}
    (hx : IsEntrywiseVanishing μ x) : IsEntrywiseBigO μ a x := by
  filter_upwards [hx (1 - 2 * a) (by linarith)] with ω hω
  refine ⟨1, zero_lt_one, ((tendsto_order.1 ?_).2 1 zero_lt_one).mono fun _ hn ↦ hn.le⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg (entrySqAvg_nonneg x _ ω),
    show -(-1 : ℝ) - (1 - 2 * a) = 2 * a by ring] using hω

/-- Reflexivity of `ProbabilityTheory.TensorEquiv`. -/
theorem tensorEquiv_refl {V : Type*} [SeminormedAddCommGroup V] (μ : Measure Ω) {s : ℕ}
    (x : RandomTensorSeq Ω V s) : TensorEquiv μ x x := by
  rw [tensorEquiv_iff]; convert isEntrywiseVanishing_zero μ; funext n ω α; simp

/-- Symmetry of `ProbabilityTheory.TensorEquiv`. -/
theorem TensorEquiv.symm {V : Type*} [SeminormedAddCommGroup V] {μ : Measure Ω} {s : ℕ}
    {x y : RandomTensorSeq Ω V s} (h : TensorEquiv μ x y) : TensorEquiv μ y x := by
  rw [tensorEquiv_iff]; convert isEntrywiseVanishing_neg h; funext n ω α; simp [neg_sub]

/-- Transitivity of `ProbabilityTheory.TensorEquiv`. -/
theorem TensorEquiv.trans {V : Type*} [SeminormedAddCommGroup V] {μ : Measure Ω} {s : ℕ}
    {x y z : RandomTensorSeq Ω V s} (hxy : TensorEquiv μ x y) (hyz : TensorEquiv μ y z) :
    TensorEquiv μ x z := by
  rw [tensorEquiv_iff]; convert isEntrywiseVanishing_add hxy hyz
  funext n ω α; simp [sub_add_sub_cancel]

/-- Congruence of `ProbabilityTheory.TensorEquiv` under entrywise addition. -/
theorem TensorEquiv.add {V : Type*} [SeminormedAddCommGroup V] {μ : Measure Ω} {s : ℕ}
    {x₁ x₂ y₁ y₂ : RandomTensorSeq Ω V s} (hx : TensorEquiv μ x₁ x₂)
    (hy : TensorEquiv μ y₁ y₂) : TensorEquiv μ (addTensorSeq x₁ y₁) (addTensorSeq x₂ y₂) := by
  rw [tensorEquiv_iff]; convert isEntrywiseVanishing_add hx hy
  funext n ω α; simp [add_sub_add_comm]

/-- Congruence of `ProbabilityTheory.TensorEquiv` under entrywise subtraction. -/
theorem TensorEquiv.sub {V : Type*} [SeminormedAddCommGroup V] {μ : Measure Ω} {s : ℕ}
    {x₁ x₂ y₁ y₂ : RandomTensorSeq Ω V s} (hx : TensorEquiv μ x₁ x₂)
    (hy : TensorEquiv μ y₁ y₂) : TensorEquiv μ (subTensorSeq x₁ y₁) (subTensorSeq x₂ y₂) := by
  rw [tensorEquiv_iff]; convert isEntrywiseVanishing_add hx (isEntrywiseVanishing_neg hy)
  funext n ω α; simp only [subTensorSeq_apply, addTensorSeq_apply, negTensorSeq_apply]; abel

/-- Congruence of `ProbabilityTheory.TensorEquiv` under entrywise negation. -/
theorem TensorEquiv.neg {V : Type*} [SeminormedAddCommGroup V] {μ : Measure Ω} {s : ℕ}
    {x y : RandomTensorSeq Ω V s} (h : TensorEquiv μ x y) :
    TensorEquiv μ (negTensorSeq x) (negTensorSeq y) := by
  rw [tensorEquiv_iff]; convert isEntrywiseVanishing_neg h
  funext n ω α; simp [sub_eq_add_neg, add_comm]

/-- Congruence of `ProbabilityTheory.TensorEquiv` under bounded scalar multiplication. -/
theorem TensorEquiv.smul {𝕜 V : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup V]
    [Module 𝕜 V] [IsBoundedSMul 𝕜 V] {μ : Measure Ω} {s : ℕ} (c : 𝕜)
    {x y : RandomTensorSeq Ω V s} (h : TensorEquiv μ x y) :
    TensorEquiv μ (smulTensorSeq c x) (smulTensorSeq c y) := by
  rw [tensorEquiv_iff]; convert isEntrywiseVanishing_smul c h; funext n ω α; simp [smul_sub]

/-- Factorization of `ProbabilityTheory.TensorEquiv` on paired tensor sequences. -/
theorem tensorEquiv_prod_iff {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] (μ : Measure Ω) {s : ℕ}
    (x₁ x₂ : RandomTensorSeq Ω V₁ s) (y₁ y₂ : RandomTensorSeq Ω V₂ s) :
    TensorEquiv μ (prodTensorSeq x₁ y₁) (prodTensorSeq x₂ y₂) ↔
      TensorEquiv μ x₁ x₂ ∧ TensorEquiv μ y₁ y₂ := by
  rw [tensorEquiv_iff, tensorEquiv_iff, tensorEquiv_iff,
    show subTensorSeq (prodTensorSeq x₁ y₁) (prodTensorSeq x₂ y₂) =
      prodTensorSeq (subTensorSeq x₁ x₂) (subTensorSeq y₁ y₂) from rfl,
    isEntrywiseVanishing_prod_iff]

end LittleOTildeAndEquiv

section MomentsAndAverages

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma inv_pow_mul_pow_sub_one {a : ℝ} (ha : a ≠ 0) {p : ℕ} (hp : 1 ≤ p) :
    (1 / a) ^ p * a ^ (p - 1) = 1 / a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [Nat.add_sub_cancel, one_div_pow, pow_succ]; field_simp [ha]

omit [MeasurableSpace Ω] in
private lemma sum_fin0 {n : ℕ} {α : Type*} [AddCommMonoid α] (f : (Fin 0 → Fin n) → α) :
    ∑ x : Fin 0 → Fin n, f x = f Fin.elim0 :=
  Fintype.sum_eq_single _ fun _ h ↦ (h (Subsingleton.elim _ _)).elim

/-- Constant deterministic order-`0` tensor sequences have entrywise bounded moments. -/
theorem hasEntrywiseBoundedMoments_const {V : Type*} [SeminormedAddCommGroup V]
    (μ : Measure Ω) (v : V) :
    HasEntrywiseBoundedMoments μ (constTensorSeq v : RandomTensorSeq Ω V 0) := fun p _ ε hε ↦
  Eventually.of_forall fun ω ↦ by
    simpa [entryPowAvg_apply, Finset.univ_unique, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg v) p), mul_comm] using
      (tendsto_nat_rpow_neg hε).const_mul (‖v‖ ^ p)

/-- Factorization of `ProbabilityTheory.HasEntrywiseBoundedMoments` on paired tensor sequences. -/
theorem hasEntrywiseBoundedMoments_prod_iff {V₁ V₂ : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] (μ : Measure Ω) {s : ℕ}
    (x : RandomTensorSeq Ω V₁ s) (y : RandomTensorSeq Ω V₂ s) :
    HasEntrywiseBoundedMoments μ (prodTensorSeq x y) ↔
      HasEntrywiseBoundedMoments μ x ∧ HasEntrywiseBoundedMoments μ y :=
  ⟨fun h ↦ ⟨fun p hp ↦ littleOTilde_of_le_nonneg (entryPowAvg_nonneg p x) (entryPowAvg_nonneg p _)
        (fun n ω ↦ (entryPowAvg_prod_ge p x y n ω).1) (h p hp),
      fun p hp ↦ littleOTilde_of_le_nonneg (entryPowAvg_nonneg p y) (entryPowAvg_nonneg p _)
        (fun n ω ↦ (entryPowAvg_prod_ge p x y n ω).2) (h p hp)⟩,
   fun ⟨hx, hy⟩ p hp ↦ littleOTilde_of_le_nonneg (entryPowAvg_nonneg p _)
      (fun n ω ↦ add_nonneg (entryPowAvg_nonneg p x n ω) (entryPowAvg_nonneg p y n ω))
      (entryPowAvg_prod_le_add p x y) (isRandomScalarLittleOTilde_add (hx p hp) (hy p hp))⟩

omit [MeasurableSpace Ω] in
private lemma entryPowAvg_outerProd_le {V₁ V₂ V' : Type*} [SeminormedAddCommGroup V₁]
    [SeminormedAddCommGroup V₂] [SeminormedAddCommGroup V']
    {ψ : V₁ → V₂ → V'} {C : ℝ} (hC : 0 ≤ C) {k p : ℕ} (hp : 1 ≤ p)
    (hψ : ∀ v₁ v₂, ‖ψ v₁ v₂‖ ≤ C * (1 + ‖(v₁, v₂)‖ ^ k))
    {s₁ s₂ : ℕ} (x : RandomTensorSeq Ω V₁ s₁) (y : RandomTensorSeq Ω V₂ s₂)
    (n : ℕ) (ω : Ω) :
    entryPowAvg p (outerProd ψ x y) n ω ≤
      C ^ p * (3 : ℝ) ^ (p - 1) *
        (1 + entryPowAvg (k * p) x n ω + entryPowAvg (k * p) y n ω) := by
  have h1 : ∀ v₁ v₂, ‖ψ v₁ v₂‖ ^ p ≤
      C ^ p * (3 : ℝ) ^ (p - 1) * (1 + ‖v₁‖ ^ (k * p) + ‖v₂‖ ^ (k * p)) := fun v₁ v₂ ↦ by
    have hmax : ‖(v₁, v₂)‖ ^ k ≤ ‖v₁‖ ^ k + ‖v₂‖ ^ k := by
      rw [Prod.norm_def]; rcases max_cases ‖v₁‖ ‖v₂‖ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      exacts [le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)]
    have hpow := norm_sum_pow_le (Finset.univ : Finset (Fin 3)) ![1, ‖v₁‖ ^ k, ‖v₂‖ ^ k] hp
    simp only [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpow
    norm_num [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖v₁‖ ^ k + ‖v₂‖ ^ k)] at hpow
    refine (pow_le_pow_left₀ (norm_nonneg _) (hψ v₁ v₂) p).trans ?_
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
      (show 1 + ‖(v₁, v₂)‖ ^ k ≤ 1 + ‖v₁‖ ^ k + ‖v₂‖ ^ k by linarith) p).trans
      (by simpa [← pow_mul, add_assoc] using hpow)) (pow_nonneg hC p)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hs : s₁ + s₂ = 0
    · obtain ⟨rfl, rfl⟩ : s₁ = 0 ∧ s₂ = 0 := ⟨by omega, by omega⟩
      simp only [entryPowAvg_apply, Nat.add_zero, pow_zero, div_one, one_mul, outerProd_apply,
        sum_fin0]
      rw [Subsingleton.elim ((Fin.elim0 : Fin 0 → Fin 0) ∘ Fin.castAdd 0) Fin.elim0,
        Subsingleton.elim ((Fin.elim0 : Fin 0 → Fin 0) ∘ Fin.natAdd 0) Fin.elim0]
      exact h1 _ _
    · have : IsEmpty (Fin (s₁ + s₂) → Fin 0) :=
        ⟨fun f ↦ Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hs⟩)⟩
      rw [entryPowAvg_apply, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      exact mul_nonneg (by positivity) (add_nonneg (add_nonneg zero_le_one
        (entryPowAvg_nonneg _ _ 0 ω)) (entryPowAvg_nonneg _ _ 0 ω))
  · have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
    have heq_sum : ∑ γ : Fin (s₁ + s₂) → Fin n, ‖outerProd ψ x y n ω γ‖ ^ p =
        ∑ α : Fin s₁ → Fin n, ∑ β : Fin s₂ → Fin n, ‖ψ (x n ω α) (y n ω β)‖ ^ p := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.appendEquiv s₁ s₂) _ _ fun p' ↦ by
        rw [show Fin.appendEquiv s₁ s₂ p' = Fin.append p'.1 p'.2 from
          funext (Fin.appendEquiv_apply s₁ s₂ p'), outerProd_append]).symm
    have hbound : ∑ α : Fin s₁ → Fin n, ∑ β : Fin s₂ → Fin n, ‖ψ (x n ω α) (y n ω β)‖ ^ p ≤
        C ^ p * (3 : ℝ) ^ (p - 1) * ((n : ℝ) ^ (s₁ + s₂) +
          (n : ℝ) ^ s₂ * ∑ α : Fin s₁ → Fin n, ‖x n ω α‖ ^ (k * p) +
          (n : ℝ) ^ s₁ * ∑ β : Fin s₂ → Fin n, ‖y n ω β‖ ^ (k * p)) := by
      refine (Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ h1 _ _).trans_eq ?_
      simp_rw [← Finset.mul_sum]; congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum, pow_add]; ring
    rw [entryPowAvg_apply, entryPowAvg_apply, entryPowAvg_apply, heq_sum]
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq
      (by rw [pow_add]; field_simp [hn0])

/-- Closure of `ProbabilityTheory.HasEntrywiseBoundedMoments` under outer products with
`ProbabilityTheory.HasPolynomialGrowth` nonlinearities. -/
theorem hasEntrywiseBoundedMoments_of_hasPolynomialGrowth_outerProd
    {V₁ V₂ V' : Type*} [SeminormedAddCommGroup V₁] [SeminormedAddCommGroup V₂]
    [SeminormedAddCommGroup V'] {μ : Measure Ω} {s₁ s₂ : ℕ}
    {ψ : V₁ → V₂ → V'} (hψ : HasPolynomialGrowth (Function.uncurry ψ))
    {x : RandomTensorSeq Ω V₁ s₁} {y : RandomTensorSeq Ω V₂ s₂}
    (hx : HasEntrywiseBoundedMoments μ x) (hy : HasEntrywiseBoundedMoments μ y) :
    HasEntrywiseBoundedMoments μ (outerProd ψ x y) := by
  obtain ⟨C, k, hC, hbound⟩ := (hasPolynomialGrowth_iff _).mp hψ; let k' : ℕ := max k 1
  have hbound' : ∀ v₁ v₂, ‖ψ v₁ v₂‖ ≤ (2 * C) * (1 + ‖(v₁, v₂)‖ ^ k') := fun v₁ v₂ ↦ by
    have hk_le : ‖(v₁, v₂)‖ ^ k ≤ 1 + ‖(v₁, v₂)‖ ^ k' := by
      rcases le_or_gt ‖(v₁, v₂)‖ 1 with ht | ht
      · exact le_add_of_le_of_nonneg (pow_le_one₀ (norm_nonneg _) ht) (by positivity)
      · exact le_add_of_nonneg_of_le zero_le_one (pow_le_pow_right₀ ht.le (le_max_left k 1))
    exact (hbound (v₁, v₂)).trans ((mul_le_mul_of_nonneg_left
      (show 1 + ‖(v₁, v₂)‖ ^ k ≤ 2 * (1 + ‖(v₁, v₂)‖ ^ k') by
        linarith [show (0 : ℝ) ≤ ‖(v₁, v₂)‖ ^ k' by positivity]) hC).trans_eq (by ring))
  intro p hp
  refine littleOTilde_of_le_nonneg (entryPowAvg_nonneg p _)
    (fun n ω ↦ mul_nonneg (by positivity) (add_nonneg (add_nonneg zero_le_one
      (entryPowAvg_nonneg _ _ n ω)) (entryPowAvg_nonneg _ _ n ω)))
    (entryPowAvg_outerProd_le (by linarith) hp hbound' x y)
    (isRandomScalarLittleOTilde_const_mul ((2 * C) ^ p * (3 : ℝ) ^ (p - 1))
      (isRandomScalarLittleOTilde_add (isRandomScalarLittleOTilde_add (fun _ hε ↦
        Eventually.of_forall fun _ ↦ by simpa using tendsto_nat_rpow_neg hε)
        (hx (k' * p) (Nat.mul_pos (le_max_right k 1) hp)))
        (hy (k' * p) (Nat.mul_pos (le_max_right k 1) hp))))

/-- Closure of `ProbabilityTheory.HasEntrywiseBoundedMoments` under entrywise application of a
`ProbabilityTheory.HasPolynomialGrowth` map. -/
theorem hasEntrywiseBoundedMoments_of_hasPolynomialGrowth_broadcast
    {V V' : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup V']
    {μ : Measure Ω} {s : ℕ} {φ : V → V'} (hφ : HasPolynomialGrowth φ)
    {x : RandomTensorSeq Ω V s} (hx : HasEntrywiseBoundedMoments μ x) :
    HasEntrywiseBoundedMoments μ (broadcastTensorSeq φ x) := by
  let ψ : V → ℝ → V' := fun v _ ↦ φ v
  have hψ : HasPolynomialGrowth (Function.uncurry ψ) := by
    obtain ⟨C, k, hC, hbound⟩ := (hasPolynomialGrowth_iff φ).mp hφ
    exact (hasPolynomialGrowth_iff _).mpr ⟨C, k, hC, fun p ↦ (hbound p.1).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _)
        (by rw [Prod.norm_def]; exact le_max_left _ _) k)) hC)⟩
  rw [show broadcastTensorSeq φ x = outerProd ψ x (constTensorSeq (0 : ℝ)) from rfl]
  exact hasEntrywiseBoundedMoments_of_hasPolynomialGrowth_outerProd hψ hx
    (hasEntrywiseBoundedMoments_const μ (0 : ℝ))

/-- Measurability helper: `entrySqAvg v n` is `AEStronglyMeasurable` whenever each entry is. -/
theorem aestronglyMeasurable_entrySqAvg {V : Type*} [SeminormedAddCommGroup V]
    {μ : Measure Ω} {s : ℕ} {v : RandomTensorSeq Ω V s} {n : ℕ}
    (hv : ∀ α : Fin s → Fin n, AEStronglyMeasurable (fun ω ↦ v n ω α) μ) :
    AEStronglyMeasurable (fun ω ↦ entrySqAvg v n ω) μ := by
  simp only [entrySqAvg_apply]
  simpa using (Finset.aestronglyMeasurable_sum Finset.univ fun α _ ↦
    (hv α).norm.pow 2).const_mul (1 / (n : ℝ) ^ s)

omit [MeasurableSpace Ω] in
private lemma entryPowAvg_pow_le {V : Type*} [SeminormedAddCommGroup V] {s q m : ℕ}
    (hm : 1 ≤ m) (x : RandomTensorSeq Ω V s) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    (entryPowAvg q x n ω) ^ m ≤ entryPowAvg (q * m) x n ω := by
  rw [entryPowAvg_apply, entryPowAvg_apply, mul_pow]
  have hns : (n : ℝ) ^ s ≠ 0 := by positivity
  have hj := norm_sum_pow_le (Finset.univ : Finset (Fin s → Fin n)) (fun α ↦ ‖x n ω α‖ ^ q) hm
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) q),
    abs_of_nonneg (pow_nonneg (norm_nonneg _) q), ← pow_mul] at hj
  refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq ?_
  rw [← mul_assoc, pow_mul (n : ℝ) s (m - 1), inv_pow_mul_pow_sub_one hns hm]

/-- Power-mean expectation decay `𝔼[entryPowAvg (2*p) v n] ≤ C * n^(-p + δ)` for all `p ≥ 1`
and `δ > 0` implies `IsEntrywiseVanishing μ v`. -/
theorem isEntrywiseVanishing_of_pow_mean_bound {V : Type*} [SeminormedAddCommGroup V]
    {μ : Measure Ω} {s : ℕ} {v : RandomTensorSeq Ω V s}
    (hv_meas : ∀ n : ℕ, 1 ≤ n → AEStronglyMeasurable (fun ω ↦ entrySqAvg v n ω) μ)
    (hmom : ∀ (p : ℕ) (δ : ℝ), 1 ≤ p → 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, 1 ≤ n →
        Integrable (fun ω ↦ entryPowAvg (2 * p) v n ω) μ ∧
        ∫ ω, entryPowAvg (2 * p) v n ω ∂μ ≤ C * (n : ℝ) ^ (-(p : ℝ) + δ)) :
    IsEntrywiseVanishing μ v := by
  intro ε hε; obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε); set m' : ℕ := m + 1
  have hm'_eps : 2 < ε * (m' : ℝ) := lt_of_lt_of_eq
    ((div_lt_iff₀ hε).mp (lt_trans hm (Nat.cast_lt.mpr (Nat.lt_succ_self m)))) (mul_comm _ _)
  obtain ⟨C, hC, hCbound⟩ := hmom (2 * m') (1 / 2) (by omega) (by norm_num)
  let X : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ) ^ (1 - ε) * entrySqAvg v n ω
  have hXbound : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω ↦ ‖X n ω‖ ^ (2 * m')) μ ∧
      ∫ ω, ‖X n ω‖ ^ (2 * m') ∂μ ≤ C * (n : ℝ) ^ (-1 - (2 * (m' : ℝ) * ε - 3 / 2)) := by
    intro n hn; obtain ⟨hint, hle⟩ := hCbound n hn; set c : ℝ := ((n : ℝ) ^ (1 - ε)) ^ (2 * m')
    have hpt : ∀ ω, ‖X n ω‖ ^ (2 * m') ≤ c * entryPowAvg (2 * (2 * m')) v n ω := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (entrySqAvg_nonneg v n ω)),
        mul_pow]
      exact mul_le_mul_of_nonneg_left (by
        simpa [← entryPowAvg_two] using entryPowAvg_pow_le (q := 2) (by omega : 1 ≤ 2 * m') v
          hn ω) (by positivity)
    refine ⟨(hint.const_mul c).mono' (((hv_meas n hn).const_mul _).norm.pow (2 * m'))
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt ω), ?_⟩
    refine ((integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      (hint.const_mul c) (Eventually.of_forall hpt)).trans_eq (integral_const_mul c _)).trans
      ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_)
    dsimp [c]; rw [← Real.rpow_natCast ((n : ℝ) ^ (1 - ε)) (2 * m'),
      ← Real.rpow_mul (Nat.cast_pos.mpr hn).le, mul_left_comm,
      ← Real.rpow_add (Nat.cast_pos.mpr hn)]; push_cast; congr 2; ring
  filter_upwards [tendsto_zero_ae_of_moment_bound (Nat.succ_pos m) hC (by linarith) hXbound]
    with ω hω
  simpa [X, Real.norm_eq_abs, abs_of_nonneg (entrySqAvg_nonneg v _ ω)] using hω

/-- Entrywise vanishing implies entrywise bounded moments at tensor order `s = 0`. -/
theorem hasEntrywiseBoundedMoments_of_isEntrywiseVanishing_zero {V : Type*}
    [SeminormedAddCommGroup V] {μ : Measure Ω} {x : RandomTensorSeq Ω V 0}
    (hx : IsEntrywiseVanishing μ x) : HasEntrywiseBoundedMoments μ x := fun p hp ε hε ↦ by
  filter_upwards [hx (1 / 2) (by norm_num)] with ω hω
  have hsq0 : Tendsto (fun n : ℕ ↦ ‖x n ω Fin.elim0‖ ^ 2) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hω
      (Eventually.of_forall fun _ ↦ sq_nonneg _) (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (entrySqAvg_nonneg x n ω),
          show entrySqAvg x n ω = ‖x n ω Fin.elim0‖ ^ 2 by
            simp only [entrySqAvg_apply, pow_zero, div_one, one_mul, sum_fin0]]
        exact le_mul_of_one_le_left (sq_nonneg _)
          (Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)))
  have hpow0 : Tendsto (fun n : ℕ ↦ entryPowAvg p x n ω) atTop (nhds 0) := by
    rw [show (fun n : ℕ ↦ entryPowAvg p x n ω) = fun n ↦ ‖x n ω Fin.elim0‖ ^ p by
      funext n; simp only [entryPowAvg_apply, pow_zero, div_one, one_mul, sum_fin0]]
    simpa [zero_pow (Nat.ne_of_gt hp), Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt.pow p
  simpa [Real.norm_eq_abs, abs_of_nonneg (entryPowAvg_nonneg p x _ ω)] using
    (tendsto_nat_rpow_neg hε).mul hpow0

/-- Entrywise vanishing implies entrywise bounded moments at tensor order `s = 1`. -/
theorem hasEntrywiseBoundedMoments_of_isEntrywiseVanishing_one {V : Type*}
    [SeminormedAddCommGroup V] {μ : Measure Ω} {x : RandomTensorSeq Ω V 1}
    (hx : IsEntrywiseVanishing μ x) : HasEntrywiseBoundedMoments μ x := fun p hp ε hε ↦ by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · filter_upwards [hx 1 zero_lt_one] with ω hω
    have hsq0 : Tendsto (fun n : ℕ ↦ entrySqAvg x n ω) atTop (nhds 0) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (entrySqAvg_nonneg x _ ω)] using hω
    have hp1 : Tendsto (fun n : ℕ ↦ entryPowAvg 1 x n ω) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hsq0.sqrt)
        (Eventually.of_forall fun n ↦ entryPowAvg_nonneg 1 x n ω)
        (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
          rw [Real.le_sqrt (entryPowAvg_nonneg 1 x n ω) (entrySqAvg_nonneg x n ω)]
          simpa [entryPowAvg_two] using entryPowAvg_pow_le (q := 1) (by omega : 1 ≤ 2) x hn ω)
    simpa [Real.norm_eq_abs, abs_of_nonneg (entryPowAvg_nonneg 1 x _ ω)] using
      (tendsto_nat_rpow_neg hε).mul hp1
  · have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (lt_trans zero_lt_one hp2)
    set δ : ℝ := 2 * ε / p
    filter_upwards [hx δ (by positivity)] with ω hω
    have hS : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ) * ∑ i : Fin 1 → Fin n, ‖x n ω i‖ ^ 2)
        atTop (nhds 0) := hω.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (entrySqAvg_nonneg x n ω), entrySqAvg_apply,
        pow_one, one_div, ← mul_assoc, ← Real.rpow_neg_one,
        ← Real.rpow_add (Nat.cast_pos.mpr hn)]; congr 2; ring)
    have hpowS : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-δ) * ∑ i : Fin 1 → Fin n, ‖x n ω i‖ ^ 2) ^
        ((p : ℝ) / 2)) atTop (nhds 0) := by
      simpa [Real.zero_rpow (div_pos hp_pos two_pos).ne'] using
        hS.rpow_const (p := (p : ℝ) / 2) (Or.inr (by positivity))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpowS
      (Eventually.of_forall fun _ ↦ by positivity) (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set S : ℝ := ∑ i : Fin 1 → Fin n, ‖x n ω i‖ ^ 2
    have havg : entryPowAvg p x n ω ≤ S ^ ((p : ℝ) / 2) := by
      have hentry : ∀ i : Fin 1 → Fin n, ‖x n ω i‖ ^ p ≤ S ^ ((p : ℝ) / 2) := fun i ↦ by
        rw [show ‖x n ω i‖ ^ p = (‖x n ω i‖ ^ 2) ^ ((p : ℝ) / 2) by
          rw [← Real.rpow_natCast ‖x n ω i‖ p, ← Real.rpow_natCast ‖x n ω i‖ 2,
            ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring]
        exact Real.rpow_le_rpow (sq_nonneg _) (Finset.single_le_sum
          (fun j _ ↦ sq_nonneg ‖x n ω j‖) (Finset.mem_univ i)) (by positivity)
      rw [entryPowAvg_apply]
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hentry i)
        (by positivity)).trans_eq ?_
      simp [pow_one]; field_simp [hn_pos.ne']
    rw [Real.norm_eq_abs, abs_of_nonneg (entryPowAvg_nonneg p x n ω), neg_zero, zero_sub]
    refine (mul_le_mul_of_nonneg_left havg (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Real.rpow_mul hn_pos.le]; congr 2; dsimp [δ]; field_simp [hp_pos.ne']

omit [MeasurableSpace Ω] in
private lemma isEntrywiseVanishing_dirac_of_inv {V : Type*} [SeminormedAddCommGroup V]
    {s : ℕ} {x : RandomTensorSeq Unit V s}
    (hx : ∀ n : ℕ, 1 ≤ n → entrySqAvg x n () = (n : ℝ)⁻¹) :
    IsEntrywiseVanishing (Measure.dirac ()) x := fun ε hε ↦ by
  rw [ae_dirac_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_nat_rpow_neg hε)
    (Eventually.of_forall fun _ ↦ by positivity) (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (entrySqAvg_nonneg x n ()), hx n hn,
    ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add (Nat.cast_pos.mpr hn)]
  exact le_of_eq (by congr 2; ring)

/-- Sharpness at order `s = 2`: placing `√n` at entry `(0, 0)` and `0` elsewhere gives an
entrywise vanishing matrix sequence on `Measure.dirac ()` that fails `HasEntrywiseBoundedMoments`.
-/
theorem exists_isEntrywiseVanishing_mat_not_hasEntrywiseBoundedMoments :
    ∃ x : RandomTensorSeq Unit ℝ 2,
      IsEntrywiseVanishing (Measure.dirac ()) x ∧
      ¬ HasEntrywiseBoundedMoments (Measure.dirac ()) x := by
  let x : RandomTensorSeq Unit ℝ 2 := matSeqOf fun n _ i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then Real.sqrt n else 0
  have hsum : ∀ (p n : ℕ), 1 ≤ p → 1 ≤ n →
      entryPowAvg p x n () = (1 / (n : ℝ) ^ 2) * (Real.sqrt n) ^ p := fun p n hp hn ↦ by
    rw [entryPowAvg_apply]; congr 1
    rw [Fintype.sum_eq_single (fun _ : Fin 2 ↦ (⟨0, hn⟩ : Fin n))]
    · simp [x, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg n)]
    · intro α hα
      have hne : ¬ ((α 0 : ℕ) = 0 ∧ (α 1 : ℕ) = 0) := fun ⟨h0, h1⟩ ↦ hα (by
        funext k; fin_cases k <;> exact Fin.ext (by assumption))
      simp [x, hne, Nat.ne_of_gt hp]
  refine ⟨x, isEntrywiseVanishing_dirac_of_inv fun n hn ↦ ?_, fun hbm ↦ ?_⟩
  · rw [← entryPowAvg_two, hsum 2 n (by omega) hn, Real.sq_sqrt (by positivity)]
    field_simp [(Nat.cast_pos.mpr hn).ne']
  · have h6 := hbm 6 (by omega) (1 / 2) (by norm_num); rw [ae_dirac_eq] at h6
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 h6).2 1 zero_lt_one)
    set n := max N 1; have hn : 1 ≤ n := le_max_right N 1; have hlt := hN n (le_max_left N 1)
    have h6val : entryPowAvg 6 x n () = n := by
      rw [hsum 6 n (by omega) hn, show (Real.sqrt n) ^ 6 = (n : ℝ) ^ 3 by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg n)]]
      field_simp [(Nat.cast_pos.mpr hn).ne']
    rw [Real.norm_eq_abs, abs_of_nonneg (entryPowAvg_nonneg 6 x n ()), h6val, neg_zero,
      zero_sub] at hlt
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) := calc
      (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (Nat.one_le_cast.mpr hn) (by norm_num)
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ) + 1) := by norm_num
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) := by
        rw [Real.rpow_add (Nat.cast_pos.mpr hn), Real.rpow_one]
    linarith

omit [MeasurableSpace Ω] in
private lemma entryPowAvg_avgLast_le {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {p s r : ℕ} (hp : 1 ≤ p) (x : RandomTensorSeq Ω V (s + r)) (n : ℕ) (ω : Ω) :
    entryPowAvg p (avgLast x) n ω ≤ entryPowAvg p x n ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hs : s = 0
    · subst hs; by_cases hr : r = 0
      · subst hr; simp only [entryPowAvg_apply, Nat.add_zero, pow_zero, div_one, one_mul,
          avgLast_apply, one_smul, sum_fin0]
        exact (congrArg (fun α ↦ ‖x 0 ω α‖ ^ p) (Subsingleton.elim _ _)).le
      · have : IsEmpty (Fin r → Fin 0) := ⟨fun f ↦ Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hr⟩)⟩
        simp only [entryPowAvg_apply, avgLast_apply, Finset.univ_eq_empty, Finset.sum_empty,
          smul_zero, norm_zero, zero_pow (Nat.ne_of_gt hp), Finset.sum_const_zero, mul_zero]
        exact entryPowAvg_nonneg p x 0 ω
    · have : IsEmpty (Fin s → Fin 0) := ⟨fun f ↦ Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hs⟩)⟩
      rw [entryPowAvg_apply, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      exact entryPowAvg_nonneg p x 0 ω
  · have hnr : (n : ℝ) ^ r ≠ 0 := by positivity
    have hα : ∀ α : Fin s → Fin n, ‖avgLast x n ω α‖ ^ p ≤
        (1 / (n : ℝ) ^ r) * ∑ β : Fin r → Fin n, ‖x n ω (Fin.append α β)‖ ^ p := fun α ↦ by
      rw [avgLast_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hj := norm_sum_pow_le Finset.univ (fun β : Fin r → Fin n ↦ x n ω (Fin.append α β)) hp
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at hj
      exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq
        (by rw [← mul_assoc, inv_pow_mul_pow_sub_one hnr hp])
    rw [entryPowAvg_apply, entryPowAvg_apply]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ ↦ hα α)
      (by positivity)).trans_eq ?_
    rw [← Finset.mul_sum, ← mul_assoc, pow_add, ← Fintype.sum_prod_type',
      show (∑ p' : (Fin s → Fin n) × (Fin r → Fin n), ‖x n ω (Fin.append p'.1 p'.2)‖ ^ p) =
        ∑ γ, ‖x n ω γ‖ ^ p from Fintype.sum_equiv (Fin.appendEquiv s r) _ _ fun _ ↦ rfl]; ring

/-- Tail-index averaging preserves `ProbabilityTheory.HasEntrywiseBoundedMoments`. -/
theorem hasEntrywiseBoundedMoments_avgLast {V : Type*} [SeminormedAddCommGroup V]
    [NormedSpace ℝ V] {μ : Measure Ω} {s r : ℕ} {x : RandomTensorSeq Ω V (s + r)}
    (hx : HasEntrywiseBoundedMoments μ x) : HasEntrywiseBoundedMoments μ (avgLast x) :=
  fun p hp ↦ littleOTilde_of_le_nonneg (entryPowAvg_nonneg p _) (entryPowAvg_nonneg p x)
    (entryPowAvg_avgLast_le hp x) (hx p hp)

/-- Tail-index averaging preserves `ProbabilityTheory.IsEntrywiseVanishing`. -/
theorem isEntrywiseVanishing_avgLast {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure Ω} {s r : ℕ} {x : RandomTensorSeq Ω V (s + r)}
    (hx : IsEntrywiseVanishing μ x) : IsEntrywiseVanishing μ (avgLast x) :=
  littleOTilde_of_le_nonneg (entrySqAvg_nonneg _) (entrySqAvg_nonneg x)
    (entryPowAvg_avgLast_le (by omega : 1 ≤ 2) x) hx

/-- Tail-index averaging preserves `ProbabilityTheory.TensorEquiv`. -/
theorem tensorEquiv_avgLast {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure Ω} {s r : ℕ} {x y : RandomTensorSeq Ω V (s + r)}
    (h : TensorEquiv μ x y) : TensorEquiv μ (avgLast x) (avgLast y) := by
  have hsub : subTensorSeq (avgLast x) (avgLast y) = avgLast (subTensorSeq x y) := by
    funext n ω α; simp [avgLast_apply, subTensorSeq_apply, Finset.sum_sub_distrib, smul_sub]
  rw [tensorEquiv_iff, hsub]; exact isEntrywiseVanishing_avgLast h

end MomentsAndAverages

section DistributionalEquivalenceAndWitnesses

variable {Ω Ω₁ Ω₂ : Type*} {V : Type*}

/-- Reflexivity of `ProbabilityTheory.TensorDistEquiv` on measurable random tensor sequences. -/
theorem tensorDistEquiv_refl [MeasurableSpace Ω] [SeminormedAddCommGroup V] [MeasurableSpace V]
    (μ : Measure Ω) {s : ℕ} {x : RandomTensorSeq Ω V s}
    (hx : Measurable (fun ω n ↦ x n ω)) : TensorDistEquiv μ μ x x :=
  ⟨x, x, tensorEquiv_refl μ x, tensorEquiv_refl μ x, hx, hx, rfl⟩

/-- Symmetry of `ProbabilityTheory.TensorDistEquiv`. -/
theorem TensorDistEquiv.symm [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [SeminormedAddCommGroup V]
    [MeasurableSpace V] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {s : ℕ}
    {x : RandomTensorSeq Ω₁ V s} {y : RandomTensorSeq Ω₂ V s}
    (h : TensorDistEquiv μ₁ μ₂ x y) : TensorDistEquiv μ₂ μ₁ y x :=
  let ⟨x', y', hx', hy', hmx, hmy, hmap⟩ := h; ⟨y', x', hy', hx', hmy, hmx, hmap.symm⟩

/-- Invariance of `ProbabilityTheory.TensorDistEquiv` under `ProbabilityTheory.TensorEquiv`. -/
theorem TensorDistEquiv.congr [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [SeminormedAddCommGroup V]
    [MeasurableSpace V] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {s : ℕ}
    {x₀ x : RandomTensorSeq Ω₁ V s} {y₀ y : RandomTensorSeq Ω₂ V s}
    (hx : TensorEquiv μ₁ x₀ x) (hy : TensorEquiv μ₂ y₀ y)
    (h : TensorDistEquiv μ₁ μ₂ x y) : TensorDistEquiv μ₁ μ₂ x₀ y₀ :=
  let ⟨x', y', hx', hy', hmx, hmy, hmap⟩ := h
  ⟨x', y', hx'.trans hx.symm, hy'.trans hy.symm, hmx, hmy, hmap⟩

/-- Distributional equivalence to a deterministic tensor sequence implies entrywise
equivalence. -/
theorem tensorEquiv_of_tensorDistEquiv_const [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [SeminormedAddCommGroup V] [MeasurableSpace V] [OpensMeasurableSpace V]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {s : ℕ} {x : RandomTensorSeq Ω₁ V s}
    (d : ∀ n : ℕ, (Fin s → Fin n) → V)
    (h : TensorDistEquiv μ₁ μ₂ x (fun n _ α ↦ d n α)) :
    TensorEquiv μ₁ x (fun n _ α ↦ d n α) := by
  rcases h with ⟨x', y', hx', hy', hmx, hmy, hmap⟩
  refine hx'.symm.trans fun ε hε ↦ ?_
  let g : ℕ → ((n : ℕ) → (Fin s → Fin n) → V) → ℝ := fun n u ↦
    (n : ℝ) ^ (1 - ε) * ((1 / (n : ℝ) ^ s) * ∑ α : Fin s → Fin n, ‖u n α - d n α‖ ^ 2)
  have hg : ∀ n : ℕ, Measurable (g n) := fun n ↦
    ((Finset.measurable_sum _ fun α _ ↦
      ((continuous_norm.comp (continuous_sub_right (d n α))).pow 2).measurable.comp
        ((measurable_pi_apply α).comp (measurable_pi_apply n))).const_mul _).const_mul _
  let A : Set ((n : ℕ) → (Fin s → Fin n) → V) := {u | Tendsto (fun n ↦ g n u) atTop (nhds 0)}
  have hyA : ∀ᵐ ω ∂μ₂, (fun n ↦ y' n ω) ∈ A := by
    filter_upwards [hy' ε hε] with ω hω
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (entrySqAvg_nonneg _ _ _), entrySqAvg_apply] at hω
    simpa [A, g, subTensorSeq_apply] using hω
  have hμ₁ : μ₁ ((fun ω n ↦ x' n ω) ⁻¹' Aᶜ) = 0 := by
    have hA : MeasurableSet A := measurableSet_tendsto (nhds 0) hg
    rw [← Measure.map_apply hmx hA.compl, hmap, Measure.map_apply hmy hA.compl]
    simpa [ae_iff, Set.preimage] using hyA
  filter_upwards [ae_iff.mpr hμ₁] with ω hω
  simp_rw [Real.norm_eq_abs, abs_of_nonneg (entrySqAvg_nonneg _ _ _), entrySqAvg_apply]
  simpa [A, g, subTensorSeq_apply] using hω

/-- Witness: constant `1` on `Measure.dirac ()` has entrywise bounded moments. -/
theorem hasEntrywiseBoundedMoments_const_one_dirac :
    HasEntrywiseBoundedMoments (Measure.dirac ()) (constTensorSeq (1 : ℝ)) :=
  hasEntrywiseBoundedMoments_const (Measure.dirac ()) (1 : ℝ)

/-- Witness: `1 / √n` on `Measure.dirac ()` is entrywise vanishing. -/
theorem isEntrywiseVanishing_inv_sqrt_dirac :
    IsEntrywiseVanishing (Measure.dirac ()) (scalarSeqOf (fun n _ ↦ (1 : ℝ) / Real.sqrt n)) :=
  isEntrywiseVanishing_dirac_of_inv fun n _ ↦ by
    simp [entrySqAvg_apply, Finset.univ_unique, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Witness: `1 / √n` on `Measure.dirac ()` satisfies entrywise `Θ(n^{-1/2})` scaling. -/
theorem isEntrywiseTheta_inv_sqrt_dirac :
    IsEntrywiseTheta (Measure.dirac ()) (1 / 2)
      (scalarSeqOf (fun n _ ↦ (1 : ℝ) / Real.sqrt n)) := by
  have heq : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (2 * (1 / 2 : ℝ)) *
      entrySqAvg (scalarSeqOf (fun n _ ↦ (1 : ℝ) / Real.sqrt n)) n () = 1 := fun n hn ↦ by
    simp only [entrySqAvg_apply, pow_zero, div_one, one_mul, Finset.univ_unique,
      Finset.sum_singleton, scalarSeqOf_apply, Real.norm_eq_abs, div_pow, one_pow, sq_abs,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    norm_num [Real.rpow_one]; exact mul_inv_cancel₀ (Nat.cast_pos.mpr hn).ne'
  rw [isEntrywiseTheta_iff, isEntrywiseBigO_iff, isEntrywiseOmega_iff]
  refine ⟨?_, ?_⟩ <;> rw [ae_dirac_eq] <;> refine ⟨1, zero_lt_one, ?_⟩ <;>
    filter_upwards [eventually_ge_atTop 1] with n hn <;> rw [heq n hn]

/-- Non-vacuity check: the zero tensor sequence cannot satisfy `IsEntrywiseOmega` on any nonzero
measure space. -/
theorem not_isEntrywiseOmega_zero [MeasurableSpace Ω] [SeminormedAddCommGroup V]
    {μ : Measure Ω} (hμ : μ ≠ 0) (a : ℝ) {s : ℕ} :
    ¬ IsEntrywiseOmega μ a (0 : RandomTensorSeq Ω V s) := fun h ↦ hμ <| by
  refine Measure.measure_univ_eq_zero.mp ?_
  rw [isEntrywiseOmega_iff, ae_iff] at h; convert h using 2; ext ω
  simp only [Set.mem_univ, Set.mem_ofPred_eq, entrySqAvg_zero, mul_zero, true_iff]
  rintro ⟨c, hc, hω⟩; obtain ⟨_, hn⟩ := hω.exists; linarith

end DistributionalEquivalenceAndWitnesses

end ProbabilityTheory
