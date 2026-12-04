module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Multiset
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Multiset.Count

/-!
# Tropical Power Series, Polynomials, and Tropical Valuations

Foundations of generalized tropical power series, tropical polynomials, finite-variable tropical
power series, and tropical valuations over the extended nonnegative reals `ℝ≥0∞` (the tropical
min-plus semiring / Lawvere quantale carrier `[0, ∞]`):

1. **Multiset pairing and generalized tropical power series**:
   For universe-polymorphic `X Y : Type*`, `multisetPairing μ x = (μ.map x).sum` pairs a finite
   multiset `μ : Multiset X` with `x : X → ℝ≥0∞`. We define `evalMatrix`, `evalScalar`,
   `evalLinear`, `evalBounded`, representation predicates `IsPowerSeries`, `IsScalarPowerSeries`,
   `IsPolynomial`, `IsLinear`, `IsBounded`, and `supportDeg`, proving monotonicity, commutation
   with arbitrary infima (`evalMatrix_iInf`), and canonical `⊤`-extensions
   (`evalBounded_eq_evalMatrix`, `evalLinear_eq_evalMatrix`).
2. **Finite-variable tropical power series**:
   For `k : ℕ`, `finPairing`, `finEval`, and `finPolyEval` are identified with the multiset
   formalism via `multisetFinEquiv k : Multiset (Fin k) ≃ (Fin k → ℕ)`
   (`multisetPairing_eq_finPairing`, `evalScalar_eq_finEval`).
3. **Tropical valuations and tropicalization**:
   `IsTropicalValuation` axiomatizes ultrametric multiplicative valuations into a linearly ordered
   commutative semiring, and `tropicalize` forms univariate tropical power series over `ℝ≥0∞`.
4. **Concrete examples**:
   Explicit evaluation of single monomials, two-term linear tropical polynomials, and the trivial
   tropical valuation on a domain without zero divisors.
-/

open scoped ENNReal

@[expose] public section

namespace TropicalPowerSeries

section MultisetPairing

variable {X Y : Type*}

/-- Pairing of a finite multiset `μ : Multiset X` with `x : X → ℝ≥0∞` as `(μ.map x).sum`. -/
noncomputable def multisetPairing (μ : Multiset X) (x : X → ℝ≥0∞) : ℝ≥0∞ :=
  (μ.map x).sum

theorem multisetPairing_def (μ : Multiset X) (x : X → ℝ≥0∞) :
    multisetPairing μ x = (μ.map x).sum := rfl

@[simp]
theorem multisetPairing_zero (x : X → ℝ≥0∞) : multisetPairing 0 x = 0 := by
  simp [multisetPairing]

@[simp]
theorem multisetPairing_singleton (a : X) (x : X → ℝ≥0∞) :
    multisetPairing ({a} : Multiset X) x = x a := by
  simp [multisetPairing]

@[simp]
theorem multisetPairing_add (μ ν : Multiset X) (x : X → ℝ≥0∞) :
    multisetPairing (μ + ν) x = multisetPairing μ x + multisetPairing ν x := by
  simp [multisetPairing]

@[simp]
theorem multisetPairing_cons (a : X) (μ : Multiset X) (x : X → ℝ≥0∞) :
    multisetPairing (a ::ₘ μ) x = x a + multisetPairing μ x := by
  simp [multisetPairing]

@[simp]
theorem multisetPairing_nsmul (n : ℕ) (μ : Multiset X) (x : X → ℝ≥0∞) :
    multisetPairing (n • μ) x = (n : ℝ≥0∞) * multisetPairing μ x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, multisetPairing_add, ih, Nat.cast_succ, add_mul, one_mul]

/-- Monotonicity of `multisetPairing` in `x`. -/
theorem multisetPairing_mono (μ : Multiset X) {x y : X → ℝ≥0∞} (h : x ≤ y) :
    multisetPairing μ x ≤ multisetPairing μ y := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    simp only [multisetPairing_cons]
    exact add_le_add (h a) ih

/-- Left homogeneity of `multisetPairing` under scalar multiplication by `ℝ≥0∞`. -/
theorem multisetPairing_smul_ennreal (μ : Multiset X) (c : ℝ≥0∞) (x : X → ℝ≥0∞) :
    multisetPairing μ (fun a => c * x a) = c * multisetPairing μ x := by
  simp [multisetPairing, Multiset.sum_map_mul_left]

/-- Upper bound on `multisetPairing μ x` by `μ.card * ⨆ a, x a`. -/
theorem multisetPairing_le_card_mul_iSup (μ : Multiset X) (x : X → ℝ≥0∞) :
    multisetPairing μ x ≤ (Multiset.card μ : ℝ≥0∞) * ⨆ a, x a := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    simp only [multisetPairing_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    rw [add_comm (x a)]
    exact add_le_add ih (le_iSup x a)

end MultisetPairing

section GeneralizedPowerSeries

variable {X Y : Type*}

/-- Matrix-valued generalized tropical power series evaluation. -/
noncomputable def evalMatrix (f : Multiset X → Y → ℝ≥0∞) (x : X → ℝ≥0∞) (b : Y) : ℝ≥0∞ :=
  ⨅ μ : Multiset X, multisetPairing μ x + f μ b

theorem evalMatrix_def (f : Multiset X → Y → ℝ≥0∞) (x : X → ℝ≥0∞) (b : Y) :
    evalMatrix f x b = ⨅ μ : Multiset X, multisetPairing μ x + f μ b := rfl

/-- Scalar-valued generalized tropical power series evaluation. -/
noncomputable def evalScalar (f : Multiset X → ℝ≥0∞) (x : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ μ : Multiset X, multisetPairing μ x + f μ

theorem evalScalar_def (f : Multiset X → ℝ≥0∞) (x : X → ℝ≥0∞) :
    evalScalar f x = ⨅ μ : Multiset X, multisetPairing μ x + f μ := rfl

/-- Linear tropical operator evaluation. -/
noncomputable def evalLinear (M : X → Y → ℝ≥0∞) (x : X → ℝ≥0∞) (b : Y) : ℝ≥0∞ :=
  ⨅ a : X, M a b + x a

theorem evalLinear_def (M : X → Y → ℝ≥0∞) (x : X → ℝ≥0∞) (b : Y) :
    evalLinear M x b = ⨅ a : X, M a b + x a := rfl

/-- Degree-bounded tropical power series evaluation over multisets of cardinality at most `n`. -/
noncomputable def evalBounded (n : ℕ) (M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞)
    (x : X → ℝ≥0∞) (b : Y) : ℝ≥0∞ :=
  ⨅ μ : {μ : Multiset X // Multiset.card μ ≤ n}, multisetPairing μ.1 x + M μ b

theorem evalBounded_def (n : ℕ) (M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞)
    (x : X → ℝ≥0∞) (b : Y) :
    evalBounded n M x b =
      ⨅ μ : {μ : Multiset X // Multiset.card μ ≤ n}, multisetPairing μ.1 x + M μ b := rfl

theorem le_evalMatrix_iff (f : Multiset X → Y → ℝ≥0∞) (x : X → ℝ≥0∞) (b : Y) (c : ℝ≥0∞) :
    c ≤ evalMatrix f x b ↔ ∀ μ : Multiset X, c ≤ multisetPairing μ x + f μ b := by
  simp [evalMatrix]

theorem evalMatrix_le_of_mem (f : Multiset X → Y → ℝ≥0∞) (x : X → ℝ≥0∞) (b : Y)
    (μ : Multiset X) : evalMatrix f x b ≤ multisetPairing μ x + f μ b :=
  iInf_le (fun ν => multisetPairing ν x + f ν b) μ

theorem le_evalScalar_iff (f : Multiset X → ℝ≥0∞) (x : X → ℝ≥0∞) (c : ℝ≥0∞) :
    c ≤ evalScalar f x ↔ ∀ μ : Multiset X, c ≤ multisetPairing μ x + f μ := by
  simp [evalScalar]

theorem evalScalar_le_of_mem (f : Multiset X → ℝ≥0∞) (x : X → ℝ≥0∞) (μ : Multiset X) :
    evalScalar f x ≤ multisetPairing μ x + f μ :=
  iInf_le (fun ν => multisetPairing ν x + f ν) μ

theorem le_evalLinear_iff (M : X → Y → ℝ≥0∞) (x : X → ℝ≥0∞) (b : Y) (c : ℝ≥0∞) :
    c ≤ evalLinear M x b ↔ ∀ a : X, c ≤ M a b + x a := by
  simp [evalLinear]

theorem evalLinear_le_of_mem (M : X → Y → ℝ≥0∞) (x : X → ℝ≥0∞) (b : Y) (a : X) :
    evalLinear M x b ≤ M a b + x a :=
  iInf_le (fun a' => M a' b + x a') a

theorem le_evalBounded_iff (n : ℕ) (M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞)
    (x : X → ℝ≥0∞) (b : Y) (c : ℝ≥0∞) :
    c ≤ evalBounded n M x b ↔
      ∀ μ : {μ : Multiset X // Multiset.card μ ≤ n}, c ≤ multisetPairing μ.1 x + M μ b := by
  simp [evalBounded]

theorem evalBounded_le_of_mem (n : ℕ) (M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞)
    (x : X → ℝ≥0∞) (b : Y) (μ : {μ : Multiset X // Multiset.card μ ≤ n}) :
    evalBounded n M x b ≤ multisetPairing μ.1 x + M μ b :=
  iInf_le (fun ν => multisetPairing ν.1 x + M ν b) μ

/-- `evalMatrix` commutes with arbitrary infima of coefficient matrices. -/
theorem evalMatrix_iInf {ι : Sort*} (f : ι → Multiset X → Y → ℝ≥0∞) :
    evalMatrix (⨅ i, f i) = ⨅ i, evalMatrix (f i) := by
  funext x b
  simp only [evalMatrix, iInf_apply]
  have h :
      (⨅ μ : Multiset X, multisetPairing μ x + ⨅ i, f i μ b) =
        ⨅ μ : Multiset X, ⨅ i, (multisetPairing μ x + f i μ b) :=
    iInf_congr fun μ => ENNReal.add_iInf (f := fun i => f i μ b)
  rw [h, iInf_comm]

/-- `evalScalar` commutes with arbitrary infima of coefficient families. -/
theorem evalScalar_iInf {ι : Sort*} (f : ι → Multiset X → ℝ≥0∞) :
    evalScalar (⨅ i, f i) = ⨅ i, evalScalar (f i) := by
  funext x
  simp only [evalScalar, iInf_apply]
  have h :
      (⨅ μ : Multiset X, multisetPairing μ x + ⨅ i, f i μ) =
        ⨅ μ : Multiset X, ⨅ i, (multisetPairing μ x + f i μ) :=
    iInf_congr fun μ => ENNReal.add_iInf (f := fun i => f i μ)
  rw [h, iInf_comm]

/-- Joint monotonicity of `evalMatrix` in the coefficient matrix and argument. -/
theorem evalMatrix_mono {f g : Multiset X → Y → ℝ≥0∞} {x y : X → ℝ≥0∞}
    (hf : f ≤ g) (hx : x ≤ y) : evalMatrix f x ≤ evalMatrix g y :=
  fun b => iInf_mono fun μ => add_le_add (multisetPairing_mono μ hx) (hf μ b)

/-- Joint monotonicity of `evalScalar` in the coefficients and argument. -/
theorem evalScalar_mono {f g : Multiset X → ℝ≥0∞} {x y : X → ℝ≥0∞}
    (hf : f ≤ g) (hx : x ≤ y) : evalScalar f x ≤ evalScalar g y :=
  iInf_mono fun μ => add_le_add (multisetPairing_mono μ hx) (hf μ)

/-- Extension of a degree-bounded coefficient matrix by `⊤` outside `{μ | μ.card ≤ n}`. -/
noncomputable def extendBounded (n : ℕ)
    (M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞)
    (μ : Multiset X) (b : Y) : ℝ≥0∞ :=
  if h : Multiset.card μ ≤ n then M ⟨μ, h⟩ b else ⊤

@[simp]
theorem extendBounded_of_le (n : ℕ) (M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞)
    {μ : Multiset X} (h : Multiset.card μ ≤ n) (b : Y) :
    extendBounded n M μ b = M ⟨μ, h⟩ b := by
  simp [extendBounded, h]

@[simp]
theorem extendBounded_of_gt (n : ℕ) (M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞)
    {μ : Multiset X} (h : n < Multiset.card μ) (b : Y) :
    extendBounded n M μ b = ⊤ := by
  simp [extendBounded, not_le.mpr h]

/-- Degree-bounded evaluation equals `evalMatrix` of its `⊤`-extension. -/
theorem evalBounded_eq_evalMatrix (n : ℕ)
    (M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞) :
    evalBounded n M = evalMatrix (extendBounded n M) := by
  funext x b
  apply le_antisymm
  · rw [le_evalMatrix_iff]
    intro μ
    by_cases h : Multiset.card μ ≤ n
    · rw [extendBounded_of_le n M h b]
      exact evalBounded_le_of_mem n M x b ⟨μ, h⟩
    · rw [extendBounded_of_gt n M (not_le.mp h) b, add_top]
      exact le_top
  · rw [le_evalBounded_iff]
    intro μ
    have hle := evalMatrix_le_of_mem (extendBounded n M) x b μ.1
    rwa [extendBounded_of_le n M μ.2 b] at hle

/-- Extension of a linear matrix to multisets by `⊤` outside singletons. -/
noncomputable def extendLinear (M : X → Y → ℝ≥0∞) (μ : Multiset X) (b : Y) : ℝ≥0∞ :=
  ⨅ (a : X) (_ : μ = ({a} : Multiset X)), M a b

@[simp]
theorem extendLinear_singleton (M : X → Y → ℝ≥0∞) (a : X) (b : Y) :
    extendLinear M ({a} : Multiset X) b = M a b := by
  simp [extendLinear]

theorem extendLinear_of_forall_ne_singleton (M : X → Y → ℝ≥0∞) {μ : Multiset X}
    (h : ∀ a : X, μ ≠ ({a} : Multiset X)) (b : Y) :
    extendLinear M μ b = ⊤ := by
  simp [extendLinear, h]

/-- Linear tropical evaluation equals `evalMatrix` of its `⊤`-extension outside singletons. -/
theorem evalLinear_eq_evalMatrix (M : X → Y → ℝ≥0∞) :
    evalLinear M = evalMatrix (extendLinear M) := by
  funext x b
  apply le_antisymm
  · rw [le_evalMatrix_iff]
    intro μ
    simp only [extendLinear]
    rw [ENNReal.add_iInf]
    refine le_iInf fun a => ?_
    rw [ENNReal.add_iInf]
    refine le_iInf fun hμ => ?_
    subst hμ
    rw [multisetPairing_singleton, add_comm]
    exact evalLinear_le_of_mem M x b a
  · rw [le_evalLinear_iff]
    intro a
    have hle := evalMatrix_le_of_mem (extendLinear M) x b ({a} : Multiset X)
    rwa [multisetPairing_singleton, extendLinear_singleton, add_comm] at hle

/-- Extension of a finite-support polynomial coefficient map by `⊤` outside `I`. -/
noncomputable def extendPoly (I : Finset (Multiset X)) (c : Multiset X → ℝ≥0∞)
    (μ : Multiset X) : ℝ≥0∞ :=
  ⨅ (_ : μ ∈ I), c μ

@[simp]
theorem extendPoly_of_mem {I : Finset (Multiset X)} {c : Multiset X → ℝ≥0∞} {μ : Multiset X}
    (h : μ ∈ I) : extendPoly I c μ = c μ := by
  simp [extendPoly, h]

@[simp]
theorem extendPoly_of_notMem {I : Finset (Multiset X)} {c : Multiset X → ℝ≥0∞} {μ : Multiset X}
    (h : μ ∉ I) : extendPoly I c μ = ⊤ := by
  simp [extendPoly, h]

/-- Predicate asserting that `F` is represented by `evalMatrix f` for some `f`. -/
def IsPowerSeries (F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)) : Prop :=
  ∃ f : Multiset X → Y → ℝ≥0∞, F = evalMatrix f

theorem isPowerSeries_iff (F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)) :
    IsPowerSeries F ↔ ∃ f : Multiset X → Y → ℝ≥0∞, ∀ x b, F x b = evalMatrix f x b :=
  ⟨fun ⟨f, h⟩ => ⟨f, fun _ _ => h ▸ rfl⟩, fun ⟨f, h⟩ => ⟨f, by funext x b; exact h x b⟩⟩

/-- Predicate asserting that `F` is represented by `evalScalar f` for some `f`. -/
def IsScalarPowerSeries (F : (X → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∃ f : Multiset X → ℝ≥0∞, F = evalScalar f

theorem isScalarPowerSeries_iff (F : (X → ℝ≥0∞) → ℝ≥0∞) :
    IsScalarPowerSeries F ↔ ∃ f : Multiset X → ℝ≥0∞, ∀ x, F x = evalScalar f x :=
  ⟨fun ⟨f, h⟩ => ⟨f, fun _ => h ▸ rfl⟩, fun ⟨f, h⟩ => ⟨f, funext h⟩⟩

/-- Predicate asserting that `F` is a tropical polynomial over a finite multiset support `I`. -/
def IsPolynomial (F : (X → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∃ (I : Finset (Multiset X)) (c : Multiset X → ℝ≥0∞),
    ∀ x, F x = ⨅ μ ∈ I, multisetPairing μ x + c μ

theorem isPolynomial_iff (F : (X → ℝ≥0∞) → ℝ≥0∞) :
    IsPolynomial F ↔
      ∃ (I : Finset (Multiset X)) (c : Multiset X → ℝ≥0∞),
        ∀ x, F x = ⨅ μ ∈ I, multisetPairing μ x + c μ := Iff.rfl

/-- Predicate asserting that `F` is a tropical linear operator. -/
def IsLinear (F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)) : Prop :=
  ∃ M : X → Y → ℝ≥0∞, F = evalLinear M

theorem isLinear_iff (F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)) :
    IsLinear F ↔ ∃ M : X → Y → ℝ≥0∞, ∀ x b, F x b = evalLinear M x b :=
  ⟨fun ⟨M, h⟩ => ⟨M, fun _ _ => h ▸ rfl⟩, fun ⟨M, h⟩ => ⟨M, by funext x b; exact h x b⟩⟩

/-- Predicate asserting that `F` is degree-bounded by `n`. -/
def IsBounded (n : ℕ) (F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)) : Prop :=
  ∃ M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞, F = evalBounded n M

theorem isBounded_iff (n : ℕ) (F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)) :
    IsBounded n F ↔
      ∃ M : {μ : Multiset X // Multiset.card μ ≤ n} → Y → ℝ≥0∞,
        ∀ x b, F x b = evalBounded n M x b :=
  ⟨fun ⟨M, h⟩ => ⟨M, fun _ _ => h ▸ rfl⟩, fun ⟨M, h⟩ => ⟨M, by funext x b; exact h x b⟩⟩

/-- Maximum multiset cardinality of a finite support `I` (`0` if `I` is empty). -/
def supportDeg (I : Finset (Multiset X)) : ℕ :=
  I.sup Multiset.card

theorem supportDeg_def (I : Finset (Multiset X)) : supportDeg I = I.sup Multiset.card := rfl

@[simp]
theorem supportDeg_empty : supportDeg (∅ : Finset (Multiset X)) = 0 := by
  simp [supportDeg]

@[simp]
theorem supportDeg_singleton (μ : Multiset X) :
    supportDeg ({μ} : Finset (Multiset X)) = Multiset.card μ := by
  simp [supportDeg]

theorem card_le_supportDeg {I : Finset (Multiset X)} {μ : Multiset X} (h : μ ∈ I) :
    Multiset.card μ ≤ supportDeg I :=
  Finset.le_sup (f := Multiset.card) h

theorem supportDeg_le_iff {I : Finset (Multiset X)} {n : ℕ} :
    supportDeg I ≤ n ↔ ∀ μ ∈ I, Multiset.card μ ≤ n :=
  Finset.sup_le_iff

theorem IsBounded.isPowerSeries {n : ℕ} {F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)} (hF : IsBounded n F) :
    IsPowerSeries F := by
  rcases hF with ⟨M, rfl⟩
  exact ⟨extendBounded n M, evalBounded_eq_evalMatrix n M⟩

theorem IsLinear.isPowerSeries {F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)} (hF : IsLinear F) :
    IsPowerSeries F := by
  rcases hF with ⟨M, rfl⟩
  exact ⟨extendLinear M, evalLinear_eq_evalMatrix M⟩

theorem IsLinear.isBounded_one {F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)} (hF : IsLinear F) :
    IsBounded 1 F := by
  rcases hF with ⟨M, rfl⟩
  refine ⟨fun μ b => extendLinear M μ.1 b, ?_⟩
  funext x b
  rw [evalLinear_eq_evalMatrix]
  apply le_antisymm
  · rw [le_evalBounded_iff]
    exact fun μ => evalMatrix_le_of_mem (extendLinear M) x b μ.1
  · rw [le_evalMatrix_iff]
    intro μ
    by_cases h1 : Multiset.card μ ≤ 1
    · exact evalBounded_le_of_mem 1 (fun ν b => extendLinear M ν.1 b) x b ⟨μ, h1⟩
    · have hne : ∀ a : X, μ ≠ ({a} : Multiset X) := fun a ha => h1 (by simp [ha])
      rw [extendLinear_of_forall_ne_singleton M hne b, add_top]
      exact le_top

theorem IsBounded.mono {m n : ℕ} (hmn : m ≤ n) {F : (X → ℝ≥0∞) → (Y → ℝ≥0∞)}
    (hF : IsBounded m F) : IsBounded n F := by
  rcases hF with ⟨M, rfl⟩
  refine ⟨fun μ b => extendBounded m M μ.1 b, ?_⟩
  funext x b
  rw [evalBounded_eq_evalMatrix]
  apply le_antisymm
  · rw [le_evalBounded_iff]
    exact fun μ => evalMatrix_le_of_mem (extendBounded m M) x b μ.1
  · rw [le_evalMatrix_iff]
    intro μ
    by_cases hm : Multiset.card μ ≤ m
    · exact evalBounded_le_of_mem n (fun ν b => extendBounded m M ν.1 b) x b
        ⟨μ, le_trans hm hmn⟩
    · rw [extendBounded_of_gt m M (not_le.mp hm) b, add_top]
      exact le_top

theorem IsPolynomial.isScalarPowerSeries {F : (X → ℝ≥0∞) → ℝ≥0∞} (hF : IsPolynomial F) :
    IsScalarPowerSeries F := by
  rcases hF with ⟨I, c, hI⟩
  refine ⟨extendPoly I c, ?_⟩
  funext x
  rw [hI x]
  apply le_antisymm
  · rw [le_evalScalar_iff]
    intro μ
    by_cases hμ : μ ∈ I
    · rw [extendPoly_of_mem hμ]
      exact biInf_le (fun ν => multisetPairing ν x + c ν) hμ
    · rw [extendPoly_of_notMem hμ, add_top]
      exact le_top
  · refine le_iInf fun μ => le_iInf fun hμ => ?_
    have hle := evalScalar_le_of_mem (extendPoly I c) x μ
    rwa [extendPoly_of_mem hμ] at hle

theorem IsPowerSeries.iInf {ι : Sort*} {F : ι → (X → ℝ≥0∞) → (Y → ℝ≥0∞)}
    (hF : ∀ i, IsPowerSeries (F i)) : IsPowerSeries (⨅ i, F i) := by
  classical
  choose f hf using hF
  refine ⟨⨅ i, f i, ?_⟩
  rw [evalMatrix_iInf]
  funext x b
  simp [hf]

end GeneralizedPowerSeries

section FiniteVariables

/-- Finite-variable tropical monomial pairing `∑ i, (n i : ℝ≥0∞) * x i`. -/
noncomputable def finPairing {k : ℕ} (n : Fin k → ℕ) (x : Fin k → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ i : Fin k, (n i : ℝ≥0∞) * x i

theorem finPairing_def {k : ℕ} (n : Fin k → ℕ) (x : Fin k → ℝ≥0∞) :
    finPairing n x = ∑ i : Fin k, (n i : ℝ≥0∞) * x i := rfl

@[simp]
theorem finPairing_zero {k : ℕ} (x : Fin k → ℝ≥0∞) : finPairing (0 : Fin k → ℕ) x = 0 := by
  simp [finPairing]

@[simp]
theorem finPairing_add {k : ℕ} (m n : Fin k → ℕ) (x : Fin k → ℝ≥0∞) :
    finPairing (m + n) x = finPairing m x + finPairing n x := by
  simp [finPairing, add_mul, Finset.sum_add_distrib]

theorem finPairing_mono {k : ℕ} (n : Fin k → ℕ) {x y : Fin k → ℝ≥0∞} (h : x ≤ y) :
    finPairing n x ≤ finPairing n y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_right (h i) _

theorem finPairing_smul_ennreal {k : ℕ} (n : Fin k → ℕ) (c : ℝ≥0∞) (x : Fin k → ℝ≥0∞) :
    finPairing n (fun i => c * x i) = c * finPairing n x := by
  simp only [finPairing, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Finite-variable tropical power series evaluation `⨅ n, finPairing n x + f n`. -/
noncomputable def finEval {k : ℕ} (f : (Fin k → ℕ) → ℝ≥0∞) (x : Fin k → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ n : Fin k → ℕ, finPairing n x + f n

theorem finEval_def {k : ℕ} (f : (Fin k → ℕ) → ℝ≥0∞) (x : Fin k → ℝ≥0∞) :
    finEval f x = ⨅ n : Fin k → ℕ, finPairing n x + f n := rfl

theorem le_finEval_iff {k : ℕ} (f : (Fin k → ℕ) → ℝ≥0∞) (x : Fin k → ℝ≥0∞) (c : ℝ≥0∞) :
    c ≤ finEval f x ↔ ∀ n : Fin k → ℕ, c ≤ finPairing n x + f n := by
  simp [finEval]

theorem finEval_le_of_mem {k : ℕ} (f : (Fin k → ℕ) → ℝ≥0∞) (x : Fin k → ℝ≥0∞)
    (n : Fin k → ℕ) : finEval f x ≤ finPairing n x + f n :=
  iInf_le (fun m => finPairing m x + f m) n

/-- Joint monotonicity of `finEval` in the coefficients and argument. -/
theorem finEval_mono {k : ℕ} {f g : (Fin k → ℕ) → ℝ≥0∞} {x y : Fin k → ℝ≥0∞}
    (hf : f ≤ g) (hx : x ≤ y) : finEval f x ≤ finEval g y :=
  iInf_mono fun n => add_le_add (finPairing_mono n hx) (hf n)

/-- Finite-variable tropical polynomial evaluation over a finite exponent set `I`. -/
noncomputable def finPolyEval {k : ℕ} (I : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℝ≥0∞)
    (x : Fin k → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ n ∈ I, finPairing n x + f n

theorem finPolyEval_def {k : ℕ} (I : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℝ≥0∞)
    (x : Fin k → ℝ≥0∞) : finPolyEval I f x = ⨅ n ∈ I, finPairing n x + f n := rfl

theorem le_finPolyEval_iff {k : ℕ} (I : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℝ≥0∞)
    (x : Fin k → ℝ≥0∞) (c : ℝ≥0∞) :
    c ≤ finPolyEval I f x ↔ ∀ n ∈ I, c ≤ finPairing n x + f n := by
  simp [finPolyEval]

theorem finPolyEval_le_of_mem {k : ℕ} (I : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℝ≥0∞)
    (x : Fin k → ℝ≥0∞) {n : Fin k → ℕ} (hn : n ∈ I) :
    finPolyEval I f x ≤ finPairing n x + f n :=
  biInf_le (fun m => finPairing m x + f m) hn

@[simp]
theorem finPolyEval_empty {k : ℕ} (f : (Fin k → ℕ) → ℝ≥0∞) (x : Fin k → ℝ≥0∞) :
    finPolyEval (∅ : Finset (Fin k → ℕ)) f x = ⊤ := by
  simp [finPolyEval]

@[simp]
theorem finPolyEval_singleton {k : ℕ} (n : Fin k → ℕ) (f : (Fin k → ℕ) → ℝ≥0∞)
    (x : Fin k → ℝ≥0∞) : finPolyEval ({n} : Finset (Fin k → ℕ)) f x = finPairing n x + f n := by
  simp [finPolyEval]

theorem finPolyEval_mono {k : ℕ} (I : Finset (Fin k → ℕ)) {f g : (Fin k → ℕ) → ℝ≥0∞}
    {x y : Fin k → ℝ≥0∞} (hf : f ≤ g) (hx : x ≤ y) :
    finPolyEval I f x ≤ finPolyEval I g y :=
  iInf₂_mono fun n _ => add_le_add (finPairing_mono n hx) (hf n)

/-- Canonical equivalence `Multiset (Fin k) ≃ (Fin k → ℕ)` via multiplicities `μ ↦ μ.count`. -/
def multisetFinEquiv (k : ℕ) : Multiset (Fin k) ≃ (Fin k → ℕ) where
  toFun μ i := μ.count i
  invFun n := ∑ i : Fin k, n i • ({i} : Multiset (Fin k))
  left_inv μ := by
    ext j
    simp [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]
  right_inv n := by
    funext j
    simp [Multiset.count_sum', Multiset.count_nsmul, Multiset.count_singleton]

@[simp]
theorem multisetFinEquiv_apply {k : ℕ} (μ : Multiset (Fin k)) (i : Fin k) :
    multisetFinEquiv k μ i = μ.count i := rfl

theorem multisetFinEquiv_symm_apply {k : ℕ} (n : Fin k → ℕ) :
    (multisetFinEquiv k).symm n = ∑ i : Fin k, n i • ({i} : Multiset (Fin k)) := rfl

theorem multisetFinEquiv_card {k : ℕ} (μ : Multiset (Fin k)) :
    Multiset.card μ = ∑ i : Fin k, multisetFinEquiv k μ i := by
  conv_lhs => rw [← (multisetFinEquiv k).symm_apply_apply μ]
  simp [multisetFinEquiv]

/-- Compatibility between `multisetPairing` and `finPairing` via `multisetFinEquiv`. -/
theorem multisetPairing_eq_finPairing {k : ℕ} (μ : Multiset (Fin k)) (x : Fin k → ℝ≥0∞) :
    multisetPairing μ x = finPairing (multisetFinEquiv k μ) x := by
  induction μ using Multiset.induction_on with
  | empty => simp [finPairing]
  | cons a μ ih =>
    rw [multisetPairing_cons, ih]
    simp only [finPairing, multisetFinEquiv_apply, Multiset.count_cons, Nat.cast_add, add_mul,
      Finset.sum_add_distrib]
    have hdelta : ∑ i : Fin k, ((if i = a then (1 : ℕ) else 0 : ℕ) : ℝ≥0∞) * x i = x a := by
      simp
    rw [hdelta, add_comm]

/-- Compatibility between `evalScalar` and `finEval` via `multisetFinEquiv`. -/
theorem evalScalar_eq_finEval {k : ℕ} (f : (Fin k → ℕ) → ℝ≥0∞) (x : Fin k → ℝ≥0∞) :
    evalScalar (f ∘ multisetFinEquiv k) x = finEval f x := by
  simp only [evalScalar, finEval, Function.comp_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun n => ?_
    have hle := iInf_le (fun μ => multisetPairing μ x + f (multisetFinEquiv k μ))
      ((multisetFinEquiv k).symm n)
    rwa [multisetPairing_eq_finPairing, Equiv.apply_symm_apply] at hle
  · refine le_iInf fun μ => ?_
    rw [multisetPairing_eq_finPairing]
    exact iInf_le (fun n => finPairing n x + f n) (multisetFinEquiv k μ)

/-- Every finite-variable tropical polynomial `finPolyEval I f` satisfies `IsPolynomial`. -/
theorem isPolynomial_finPolyEval {k : ℕ} (I : Finset (Fin k → ℕ))
    (f : (Fin k → ℕ) → ℝ≥0∞) : IsPolynomial (finPolyEval I f) := by
  refine ⟨I.map (multisetFinEquiv k).symm.toEmbedding, f ∘ multisetFinEquiv k, fun x => ?_⟩
  simp only [finPolyEval, Finset.mem_map, Equiv.toEmbedding_apply, iInf_exists,
    Function.comp_apply]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun μ => le_iInf fun n => le_iInf fun ⟨hn, hμ⟩ => ?_
    subst hμ
    rw [multisetPairing_eq_finPairing, Equiv.apply_symm_apply]
    exact biInf_le (fun m => finPairing m x + f m) hn
  · refine le_iInf fun n => le_iInf fun hn => ?_
    have hle :
        (⨅ μ, ⨅ m, ⨅ (_ : m ∈ I ∧ (multisetFinEquiv k).symm m = μ),
            multisetPairing μ x + f (multisetFinEquiv k μ)) ≤
          multisetPairing ((multisetFinEquiv k).symm n) x +
            f (multisetFinEquiv k ((multisetFinEquiv k).symm n)) :=
      iInf_le_of_le ((multisetFinEquiv k).symm n) (iInf_le_of_le n (iInf_le _ ⟨hn, rfl⟩))
    rwa [multisetPairing_eq_finPairing, Equiv.apply_symm_apply] at hle

end FiniteVariables

section TropicalValuation

/-- A tropical (ultrametric multiplicative) valuation from a semiring `Q` into a linearly ordered
commutative semiring `L` (in particular, a linearly ordered idempotent semiring with
`a ≤ b ↔ a + b = b`). -/
structure IsTropicalValuation {Q L : Type*} [Semiring Q] [CommSemiring L] [LinearOrder L]
    (v : Q → L) : Prop where
  /-- Valuation of `0` is `0`. -/
  map_zero : v 0 = 0
  /-- Valuation of `1` is `1`. -/
  map_one : v 1 = 1
  /-- Multiplicativity: `v (a * b) = v a * v b`. -/
  map_mul : ∀ a b, v (a * b) = v a * v b
  /-- Ultrametric inequality: `v (a + b) ≤ max (v a) (v b)`. -/
  map_add_le_max : ∀ a b, v (a + b) ≤ max (v a) (v b)

namespace IsTropicalValuation

variable {Q L : Type*} [Semiring Q] [CommSemiring L] [LinearOrder L] {v : Q → L}

theorem map_pow (hv : IsTropicalValuation v) (a : Q) (n : ℕ) : v (a ^ n) = v a ^ n := by
  induction n with
  | zero => simp [hv.map_one]
  | succ n ih => simp [pow_succ, hv.map_mul, ih]

/-- In a linearly ordered idempotent semiring (`x ≤ y ↔ x + y = y`), `v (a + b) ≤ v a + v b`. -/
theorem map_add_le_add (hv : IsTropicalValuation v)
    (hidem : ∀ x y : L, x ≤ y ↔ x + y = y) (a b : Q) : v (a + b) ≤ v a + v b := by
  refine le_trans (hv.map_add_le_max a b) ?_
  rcases le_total (v a) (v b) with h | h
  · rw [max_eq_right h, (hidem (v a) (v b)).mp h]
  · rw [max_eq_left h, add_comm, (hidem (v b) (v a)).mp h]

end IsTropicalValuation

/-- Univariate tropicalization of a series with coefficients `a : ℕ → Q` and support `I : Set ℕ`
under `v : Q → ℝ≥0∞`. -/
noncomputable def tropicalize {Q : Type*} (v : Q → ℝ≥0∞) (a : ℕ → Q) (I : Set ℕ)
    (x : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ i ∈ I, v (a i) + (i : ℝ≥0∞) * x

theorem tropicalize_def {Q : Type*} (v : Q → ℝ≥0∞) (a : ℕ → Q) (I : Set ℕ)
    (x : ℝ≥0∞) : tropicalize v a I x = ⨅ i ∈ I, v (a i) + (i : ℝ≥0∞) * x := rfl

theorem le_tropicalize_iff {Q : Type*} (v : Q → ℝ≥0∞) (a : ℕ → Q) (I : Set ℕ)
    (x c : ℝ≥0∞) : c ≤ tropicalize v a I x ↔ ∀ i ∈ I, c ≤ v (a i) + (i : ℝ≥0∞) * x := by
  simp [tropicalize]

theorem tropicalize_le_of_mem {Q : Type*} (v : Q → ℝ≥0∞) (a : ℕ → Q)
    {I : Set ℕ} {i : ℕ} (hi : i ∈ I) (x : ℝ≥0∞) :
    tropicalize v a I x ≤ v (a i) + (i : ℝ≥0∞) * x :=
  biInf_le (fun j => v (a j) + (j : ℝ≥0∞) * x) hi

theorem tropicalize_mono {Q : Type*} (v : Q → ℝ≥0∞) (a : ℕ → Q) (I : Set ℕ)
    {x y : ℝ≥0∞} (hxy : x ≤ y) : tropicalize v a I x ≤ tropicalize v a I y :=
  iInf₂_mono fun _ _ => add_le_add le_rfl (mul_le_mul_right hxy _)

@[simp]
theorem tropicalize_empty {Q : Type*} (v : Q → ℝ≥0∞) (a : ℕ → Q) (x : ℝ≥0∞) :
    tropicalize v a ∅ x = ⊤ := by
  simp [tropicalize]

@[simp]
theorem tropicalize_singleton {Q : Type*} (v : Q → ℝ≥0∞) (a : ℕ → Q) (i : ℕ)
    (x : ℝ≥0∞) : tropicalize v a {i} x = v (a i) + (i : ℝ≥0∞) * x := by
  simp [tropicalize]

/-- Univariate tropicalization coincides with 1-variable `finEval` extended by `⊤` outside `I`. -/
theorem tropicalize_eq_finEval {Q : Type*} (v : Q → ℝ≥0∞) (a : ℕ → Q)
    (I : Set ℕ) (x : ℝ≥0∞) :
    tropicalize v a I x =
      finEval (k := 1) (fun n => ⨅ (_ : n 0 ∈ I), v (a (n 0))) (fun _ => x) := by
  apply le_antisymm
  · rw [le_finEval_iff]
    intro n
    rw [ENNReal.add_iInf]
    refine le_iInf fun hn => ?_
    simpa [finPairing, add_comm] using tropicalize_le_of_mem v a hn x
  · rw [le_tropicalize_iff]
    intro i hi
    have hle := finEval_le_of_mem (k := 1)
      (fun n => ⨅ (_ : n 0 ∈ I), v (a (n 0))) (fun _ => x) (fun _ => i)
    simpa [finPairing, hi, add_comm] using hle

end TropicalValuation

section Examples

/-- Evaluating `evalScalar` of a single monomial supported at `{μ}` with coefficient `c` gives
`multisetPairing μ x + c`. -/
theorem evalScalar_monomial {X : Type*} (μ : Multiset X) (c : ℝ≥0∞) (x : X → ℝ≥0∞) :
    evalScalar (extendPoly ({μ} : Finset (Multiset X)) (fun _ => c)) x =
      multisetPairing μ x + c := by
  apply le_antisymm
  · simpa using evalScalar_le_of_mem (extendPoly ({μ} : Finset (Multiset X)) (fun _ => c)) x μ
  · rw [le_evalScalar_iff]
    intro ν
    by_cases h : ν = μ
    · subst h; simp
    · rw [extendPoly_of_notMem (by simpa using h), add_top]
      exact le_top

/-- Evaluating a two-term linear tropical polynomial on `Fin 2` yields
`min (x 0 + c₀) (x 1 + c₁)`. -/
theorem finPolyEval_two_linear (c₀ c₁ : ℝ≥0∞) (x : Fin 2 → ℝ≥0∞) :
    let e₀ : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℕ := fun i => if i = 1 then 1 else 0
    finPolyEval ({e₀, e₁} : Finset (Fin 2 → ℕ)) (fun n => if n = e₀ then c₀ else c₁) x =
      min (x 0 + c₀) (x 1 + c₁) := by
  intro e₀ e₁
  have hne : e₁ ≠ e₀ := by
    intro h
    have h0 : e₁ 0 = e₀ 0 := congrFun h 0
    simp [e₀, e₁] at h0
  have h0 : finPairing e₀ x = x 0 := by simp [finPairing, e₀]
  have h1 : finPairing e₁ x = x 1 := by simp [finPairing, e₁]
  simp only [finPolyEval, Finset.mem_insert, Finset.mem_singleton, iInf_or, iInf_inf_eq,
    iInf_iInf_eq_left, h0, h1, hne, ↓reduceIte]

/-- The trivial valuation `q ↦ if q = 0 then 0 else 1` on a nontrivial semiring without zero
divisors into a linearly ordered commutative semiring with `0 ≤ 1` is a tropical valuation. -/
theorem isTropicalValuation_trivial {Q L : Type*} [Semiring Q] [NoZeroDivisors Q] [Nontrivial Q]
    [DecidableEq Q] [CommSemiring L] [LinearOrder L] [ZeroLEOneClass L] :
    IsTropicalValuation (fun q : Q => if q = 0 then (0 : L) else 1) := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro a b
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, mul_eq_zero]
  · intro a b
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · by_cases hab : a + b = 0 <;> simp [ha, hb, hab]

end Examples

end TropicalPowerSeries
