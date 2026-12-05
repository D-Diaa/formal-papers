module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.MeanInequalities

/-!
# Sums of Nonnegative Circuit Polynomials (SONC): Trellises, Circuit Number, and Criterion

Foundational theory of Sums of Nonnegative Circuit Polynomials (SONC) over `MvPolynomial σ ℝ`:
even exponents (`EvenExponent`), real/Euclidean embeddings (`expToReal`, `expToEuclidean`),
trellises and circuit supports (`IsTrellis`, `IsCircuitSupport`, `IsProperCircuitSupport`),
barycentric `circuitWeights`, `circuitPoly`, `circuitNumber`, the Iliman–de Wolff nonnegativity
criterion (`circuitPoly_nonneg_iff`), `IsNonnegCircuit`, `soncCone`, support partitions
(`posEvenSupport`, `negSupport`, `circuitFamilies`, `remainingPosEvenSupport`), and a `Fin 2`
Motzkin benchmark witness. Cancellation-free SONC decomposition (Wang's theorem) is built on top
of this module in `Optimization.SONC.Decomposition`.

## Main declarations

- `MvPolynomial.EvenExponent`, `MvPolynomial.evenExponent_iff_exists_two_smul`.
- `Optimization.SONC.expToReal`, `Optimization.SONC.expToEuclidean`,
  `Optimization.SONC.IsTrellis`, `Optimization.SONC.IsCircuitSupport`,
  `Optimization.SONC.IsProperCircuitSupport`,
  `Optimization.SONC.isCircuitSupport_iff_mem_intrinsicInterior`,
  `Optimization.SONC.isProperCircuitSupport_iff_two_le_card`.
- `Optimization.SONC.circuitWeights`, `Optimization.SONC.circuitPoly`,
  `Optimization.SONC.circuitNumber`, `Optimization.SONC.circuitPoly_nonneg_iff`.
- `Optimization.SONC.IsNonnegCircuit`, `Optimization.SONC.soncCone`,
  `Optimization.SONC.posEvenSupport`, `Optimization.SONC.negSupport`,
  `Optimization.SONC.circuitFamilies`, `Optimization.SONC.remainingPosEvenSupport`.
-/

@[expose] public section

open Finset
open scoped BigOperators

/-! ### Even Multi-Indices and Real Monomial Evaluations -/

namespace MvPolynomial

section EvenExponent

variable {σ : Type*}

/-- A multi-index `α : σ →₀ ℕ` is *even* when every coordinate `α i` is an even natural number. -/
def EvenExponent (α : σ →₀ ℕ) : Prop := ∀ i, Even (α i)

/-- Definitional formula for `MvPolynomial.EvenExponent`. -/
theorem evenExponent_def (α : σ →₀ ℕ) : EvenExponent α ↔ ∀ i, Even (α i) := Iff.rfl

/-- Coordinatewise characterization of `MvPolynomial.EvenExponent`. -/
@[simp, grind =]
theorem evenExponent_iff {α : σ →₀ ℕ} : EvenExponent α ↔ ∀ i, Even (α i) := Iff.rfl

/-- Characterization of `MvPolynomial.EvenExponent` over the finite support `α.support`. -/
theorem evenExponent_iff_forall_mem_support {α : σ →₀ ℕ} :
    EvenExponent α ↔ ∀ i ∈ α.support, Even (α i) :=
  ⟨fun h i _ ↦ h i, fun h i ↦ by
    classical
    by_cases hi : i ∈ α.support; · exact h i hi
    · simp [Finsupp.notMem_support_iff.mp hi]⟩

instance instDecidablePredEvenExponent : DecidablePred (EvenExponent (σ := σ)) := fun α ↦
  decidable_of_iff (∀ i ∈ α.support, 2 ∣ α i) <| by
    rw [evenExponent_iff_forall_mem_support]; simp [even_iff_two_dvd]

/-- The zero multi-index is even. -/
theorem evenExponent_zero : EvenExponent (0 : σ →₀ ℕ) := fun _ ↦ Even.zero

/-- Sums of even multi-indices are even. -/
theorem EvenExponent.add {α β : σ →₀ ℕ} (hα : EvenExponent α) (hβ : EvenExponent β) :
    EvenExponent (α + β) := fun i ↦ by rw [Finsupp.add_apply]; exact (hα i).add (hβ i)

/-- Natural-number scalar multiples of even multi-indices are even. -/
theorem EvenExponent.nsmul {α : σ →₀ ℕ} (hα : EvenExponent α) (k : ℕ) :
    EvenExponent (k • α) := fun i ↦ by rw [Finsupp.smul_apply, smul_eq_mul]; exact (hα i).mul_left k

/-- Twice any multi-index is even. -/
theorem evenExponent_two_smul (γ : σ →₀ ℕ) : EvenExponent (2 • γ) := fun i ↦ by
  rw [Finsupp.smul_apply, smul_eq_mul]; exact even_two_mul (γ i)

/-- A multi-index is even if and only if it equals `2 • γ` for some `γ : σ →₀ ℕ`. -/
theorem evenExponent_iff_exists_two_smul {α : σ →₀ ℕ} :
    EvenExponent α ↔ ∃ γ : σ →₀ ℕ, α = 2 • γ := by
  refine ⟨fun hα ↦ ?_, fun ⟨γ, hγ⟩ ↦ hγ ▸ evenExponent_two_smul γ⟩
  refine ⟨α.mapRange (· / 2) (by simp), Finsupp.ext fun i ↦ ?_⟩
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, two_mul]
  exact ((even_iff_two_dvd.mp (hα i)).elim fun k hk ↦ by omega)

end EvenExponent

section RealMonomialEval

variable {σ : Type*}

private lemma eval_monomial_one (x : σ → ℝ) (α : σ →₀ ℕ) :
    eval x (monomial α (1 : ℝ)) = ∏ i ∈ α.support, x i ^ α i := by
  simp [eval_monomial, Finsupp.prod]

/-- Unit monomials with even exponents evaluate nonnegatively everywhere on `σ → ℝ`. -/
theorem eval_monomial_one_nonneg_of_even {α : σ →₀ ℕ} (hα : EvenExponent α) (x : σ → ℝ) :
    0 ≤ eval x (monomial α (1 : ℝ)) := by
  rw [eval_monomial_one]; exact Finset.prod_nonneg fun i _ ↦ (hα i).pow_nonneg (x i)

private lemma eval_monomial_one_nonneg {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) (α : σ →₀ ℕ) :
    0 ≤ eval x (monomial α (1 : ℝ)) := by
  rw [eval_monomial_one]; exact Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) (α i)

private lemma abs_eval_monomial_one (x : σ → ℝ) (α : σ →₀ ℕ) :
    |eval x (monomial α (1 : ℝ))| = eval (fun i ↦ |x i|) (monomial α (1 : ℝ)) := by
  simp only [eval_monomial_one, Finset.abs_prod, abs_pow]

/-- On an even exponent `α`, evaluating `monomial α 1` at `x` equals evaluating it at `|x|`. -/
theorem eval_monomial_one_abs_of_even {α : σ →₀ ℕ} (hα : EvenExponent α) (x : σ → ℝ) :
    eval (fun i ↦ |x i|) (monomial α (1 : ℝ)) = eval x (monomial α (1 : ℝ)) := by
  rw [← abs_eval_monomial_one, abs_of_nonneg (eval_monomial_one_nonneg_of_even hα x)]

end RealMonomialEval

end MvPolynomial

/-! ### Trellises, Circuit Supports, Weights, and Circuit Numbers -/

namespace Optimization.SONC

open MvPolynomial

section TrellisAndCircuit

variable {σ : Type*}

/-- Real embedding of an exponent multi-index `α : σ →₀ ℕ` into `σ → ℝ`. -/
def expToReal (α : σ →₀ ℕ) : σ → ℝ := fun i ↦ (α i : ℝ)

/-- Definitional formula for `Optimization.SONC.expToReal`. -/
theorem expToReal_def (α : σ →₀ ℕ) : expToReal α = fun i ↦ (α i : ℝ) := rfl

/-- Coordinate evaluation of `Optimization.SONC.expToReal`. -/
@[simp, grind =] theorem expToReal_apply (α : σ →₀ ℕ) (i : σ) : expToReal α i = (α i : ℝ) := rfl

/-- `Optimization.SONC.expToReal` is injective. -/
theorem expToReal_injective : Function.Injective (expToReal (σ := σ)) := fun _ _ h ↦
  Finsupp.ext fun i ↦ Nat.cast_injective (congrFun h i)

@[simp] theorem expToReal_zero : expToReal (0 : σ →₀ ℕ) = 0 := by ext i; simp

theorem expToReal_add (α β : σ →₀ ℕ) : expToReal (α + β) = expToReal α + expToReal β := by
  ext i; simp [Nat.cast_add]

/-- Euclidean embedding of an exponent multi-index `α : σ →₀ ℕ` into `EuclideanSpace ℝ σ`. -/
def expToEuclidean (α : σ →₀ ℕ) : EuclideanSpace ℝ σ := WithLp.toLp 2 (expToReal α)

/-- Definitional formula for `Optimization.SONC.expToEuclidean`. -/
theorem expToEuclidean_def (α : σ →₀ ℕ) : expToEuclidean α = WithLp.toLp 2 (expToReal α) := rfl

/-- Unwrapping `Optimization.SONC.expToEuclidean` returns `expToReal`. -/
@[simp, grind =] theorem expToEuclidean_ofLp (α : σ →₀ ℕ) :
    (expToEuclidean α).ofLp = expToReal α := rfl

private theorem expToReal_eq_sum_single [DecidableEq σ] (α : σ →₀ ℕ) :
    expToReal α = ∑ i ∈ α.support, (α i : ℝ) • Pi.single i (1 : ℝ) := by
  ext j; rw [expToReal_apply, Finset.sum_apply]
  by_cases hj : j ∈ α.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · exact fun h ↦ absurd hj h
  · rw [Finset.sum_eq_zero]
    · simp [Finsupp.notMem_support_iff.mp hj]
    · intro i hi; have hij : i ≠ j := fun h ↦ hj (h ▸ hi); simp [Pi.single_eq_of_ne hij.symm]

/-- Multiplicative identity linking weighted powers of positive monomial evaluations to the
target monomial evaluation. -/
theorem prod_eval_monomial_rpow_eq (T : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) (w : (σ →₀ ℕ) → ℝ)
    (hw : ∀ α ∈ T, 0 ≤ w α) (hβ : ∑ α ∈ T, w α • expToReal α = expToReal β)
    {y : σ → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∏ α ∈ T, eval y (monomial α (1 : ℝ)) ^ w α = eval y (monomial β (1 : ℝ)) := by
  classical
  have hcoord : ∀ i : σ, ∑ α ∈ T, w α * (α i : ℝ) = (β i : ℝ) := fun i ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, expToReal_apply] using congrFun hβ i
  by_cases hzero : ∃ i ∈ β.support, y i = 0
  · obtain ⟨i, hiβ, hyi⟩ := hzero
    have hpos_sum : 0 < ∑ α ∈ T, w α * (α i : ℝ) := by
      rw [hcoord i]; exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hiβ))
    obtain ⟨α₀, hα₀T, hα₀pos⟩ : ∃ α ∈ T, 0 < w α * (α i : ℝ) := by
      by_contra! hle; linarith [Finset.sum_nonpos fun α hα ↦ hle α hα]
    have hwα₀ : w α₀ ≠ 0 := fun h ↦ by simp [h] at hα₀pos
    have hα₀i : α₀ i ≠ 0 := fun h ↦ by simp [h] at hα₀pos
    have hevα₀ : eval y (monomial α₀ (1 : ℝ)) = 0 := by
      rw [eval_monomial_one]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hα₀i) (by simp [hyi, hα₀i])
    have hevβ : eval y (monomial β (1 : ℝ)) = 0 := by
      rw [eval_monomial_one]
      exact Finset.prod_eq_zero hiβ (by simp [hyi, Finsupp.mem_support_iff.mp hiβ])
    rw [hevβ, Finset.prod_eq_zero hα₀T (by rw [hevα₀, Real.zero_rpow hwα₀])]
  · push Not at hzero
    have hsupp : ∀ α ∈ T, w α ≠ 0 → α.support ⊆ β.support := fun α hαT hwα i hiα ↦ by
      rw [Finsupp.mem_support_iff] at hiα ⊢; intro hβ0
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun γ hγ ↦
        mul_nonneg (hw γ hγ) (Nat.cast_nonneg _)).mp
        (by rw [hcoord i, hβ0, Nat.cast_zero]) α hαT
      exact (mul_eq_zero.mp hterm).elim (absurd · hwα) (fun h ↦ absurd (Nat.cast_eq_zero.mp h) hiα)
    have hfilter : ∏ α ∈ T, eval y (monomial α (1 : ℝ)) ^ w α =
        ∏ α ∈ T with w α ≠ 0, eval y (monomial α (1 : ℝ)) ^ w α := by
      rw [← Finset.prod_filter_mul_prod_filter_not T (w · ≠ 0)]
      have h1 : ∏ α ∈ T with ¬w α ≠ 0, eval y (monomial α (1 : ℝ)) ^ w α = 1 :=
        Finset.prod_eq_one fun α hα ↦ by
          simp only [Finset.mem_filter] at hα; rw [not_not.mp hα.2, Real.rpow_zero]
      rw [h1, mul_one]
    rw [hfilter]
    have hprod_each : ∀ α ∈ T.filter (w · ≠ 0),
        eval y (monomial α (1 : ℝ)) ^ w α = ∏ i ∈ β.support, y i ^ (w α * (α i : ℝ)) := by
      intro α hα; rw [Finset.mem_filter] at hα
      rw [eval_monomial_one, Finset.prod_subset (hsupp α hα.1 hα.2) (fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi])]
      rw [(Real.finsetProd_rpow β.support (fun x ↦ y x ^ α x)
        (fun i _ ↦ pow_nonneg (hy i) _) _).symm]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hy i), mul_comm]
    rw [Finset.prod_congr rfl hprod_each, Finset.prod_comm, eval_monomial_one]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_sum_of_nonneg (hy i) (fun α hα ↦
      mul_nonneg (hw α (Finset.mem_filter.mp hα).1) (Nat.cast_nonneg _))]
    have hsum_filt : ∑ α ∈ T with w α ≠ 0, w α * (α i : ℝ) = (β i : ℝ) := by
      rw [← hcoord i, ← Finset.sum_filter_add_sum_filter_not T (w · ≠ 0)]
      have h0 : ∑ α ∈ T with ¬w α ≠ 0, w α * (α i : ℝ) = 0 := Finset.sum_eq_zero fun α hα ↦ by
        simp only [Finset.mem_filter] at hα; simp [not_not.mp hα.2]
      rw [h0, add_zero]
    rw [hsum_filt, Real.rpow_natCast]

/-- A finite set `T : Finset (σ →₀ ℕ)` is a *trellis* if every exponent in `T` is even and the
embedded points `expToReal α` (`α ∈ T`) are affinely independent in `σ → ℝ`. -/
def IsTrellis (T : Finset (σ →₀ ℕ)) : Prop :=
  (∀ α ∈ T, EvenExponent α) ∧ AffineIndependent ℝ (fun α : T ↦ expToReal α.1)

/-- Definitional formula for `Optimization.SONC.IsTrellis`. -/
theorem isTrellis_def (T : Finset (σ →₀ ℕ)) :
    IsTrellis T ↔
      (∀ α ∈ T, EvenExponent α) ∧ AffineIndependent ℝ (fun α : T ↦ expToReal α.1) := Iff.rfl

/-- Characterization of `Optimization.SONC.IsTrellis`. -/
@[grind =]
theorem isTrellis_iff {T : Finset (σ →₀ ℕ)} :
    IsTrellis T ↔
      (∀ α ∈ T, EvenExponent α) ∧ AffineIndependent ℝ (fun α : T ↦ expToReal α.1) := Iff.rfl

/-- A pair `(T, β)` forms a *circuit support* when `T` is a trellis and `expToReal β` is a
strictly positive convex combination of `{expToReal α | α ∈ T}`. -/
def IsCircuitSupport (T : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) : Prop :=
  IsTrellis T ∧
    ∃ w : (σ →₀ ℕ) → ℝ,
      (∀ α ∈ T, 0 < w α) ∧ ∑ α ∈ T, w α = 1 ∧ ∑ α ∈ T, w α • expToReal α = expToReal β

/-- Definitional formula for `Optimization.SONC.IsCircuitSupport`. -/
theorem isCircuitSupport_def (T : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) :
    IsCircuitSupport T β ↔ IsTrellis T ∧ ∃ w : (σ →₀ ℕ) → ℝ,
      (∀ α ∈ T, 0 < w α) ∧ ∑ α ∈ T, w α = 1 ∧ ∑ α ∈ T, w α • expToReal α = expToReal β := Iff.rfl

/-- Characterization of `Optimization.SONC.IsCircuitSupport`. -/
@[grind =]
theorem isCircuitSupport_iff {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} :
    IsCircuitSupport T β ↔ IsTrellis T ∧ ∃ w : (σ →₀ ℕ) → ℝ,
      (∀ α ∈ T, 0 < w α) ∧ ∑ α ∈ T, w α = 1 ∧ ∑ α ∈ T, w α • expToReal α = expToReal β := Iff.rfl

/-- A circuit support `(T, β)` is *proper* when `β ∉ T` (equivalently `2 ≤ T.card`). -/
def IsProperCircuitSupport (T : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) : Prop :=
  IsCircuitSupport T β ∧ β ∉ T

/-- Definitional formula for `Optimization.SONC.IsProperCircuitSupport`. -/
theorem isProperCircuitSupport_def (T : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) :
    IsProperCircuitSupport T β ↔ IsCircuitSupport T β ∧ β ∉ T := Iff.rfl

/-- Characterization of `Optimization.SONC.IsProperCircuitSupport`. -/
@[grind =]
theorem isProperCircuitSupport_iff {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} :
    IsProperCircuitSupport T β ↔ IsCircuitSupport T β ∧ β ∉ T := Iff.rfl

theorem IsCircuitSupport.isTrellis {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) : IsTrellis T := h.1

theorem IsCircuitSupport.nonempty {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) : T.Nonempty := by
  obtain ⟨_, w, _, hw1, _⟩ := h
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hw1

/-- Any trellis embedded into `EuclideanSpace ℝ σ` remains affinely independent. -/
theorem IsTrellis.affineIndependent_euclidean [Fintype σ] {T : Finset (σ →₀ ℕ)}
    (hT : IsTrellis T) : AffineIndependent ℝ (fun α : T ↦ expToEuclidean α.1) :=
  (AffineEquiv.affineIndependent_iff (WithLp.linearEquiv 2 ℝ (σ → ℝ)).symm.toAffineEquiv).mpr hT.2

/-- For a finite variable set `[Fintype σ]`, `(T, β)` is a circuit support if and only if `T` is
a trellis and `expToEuclidean β` lies in the intrinsic interior of the convex hull of
`expToEuclidean '' T` in `EuclideanSpace ℝ σ`. -/
theorem isCircuitSupport_iff_mem_intrinsicInterior [Fintype σ] {T : Finset (σ →₀ ℕ)}
    {β : σ →₀ ℕ} :
    IsCircuitSupport T β ↔ IsTrellis T ∧
      expToEuclidean β ∈
        intrinsicInterior ℝ (convexHull ℝ (expToEuclidean '' (T : Set (σ →₀ ℕ)))) := by
  classical
  have hrange :
      Set.range (fun α : T ↦ expToEuclidean α.1) = expToEuclidean '' (T : Set (σ →₀ ℕ)) := by
    ext x; simp
  constructor
  · rintro ⟨hT, w, hwpos, hw1, hβ⟩
    refine ⟨hT, ?_⟩
    rw [← hrange, hT.affineIndependent_euclidean.mem_intrinsicInterior_convexHull_iff]
    have hw1' : ∑ α : T, w α.1 = 1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach T w]; exact hw1
    refine ⟨fun α ↦ w α.1, fun α ↦ hwpos α.1 α.2, hw1', ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1']
    apply (WithLp.linearEquiv 2 ℝ (σ → ℝ)).injective
    simp only [WithLp.coe_linearEquiv, WithLp.ofLp_sum, WithLp.ofLp_smul, expToEuclidean_ofLp]
    rw [Finset.univ_eq_attach, Finset.sum_attach T (fun α ↦ w α • expToReal α)]; exact hβ
  · rintro ⟨hT, hmem⟩
    rw [← hrange, hT.affineIndependent_euclidean.mem_intrinsicInterior_convexHull_iff] at hmem
    obtain ⟨w, hwpos, hw1, hcomb⟩ := hmem
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
    refine ⟨hT, fun α ↦ if h : α ∈ T then w ⟨α, h⟩ else 0, fun α hα ↦ by simp [hα, hwpos], ?_, ?_⟩
    · rw [← hw1, Finset.univ_eq_attach, ← Finset.sum_attach T]
      exact Finset.sum_congr rfl fun α _ ↦ by
        split_ifs with hn
        · rfl
        · exact absurd α.2 hn
    · have hcomb' := congrArg WithLp.ofLp hcomb
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, expToEuclidean_ofLp] at hcomb'
      rw [← hcomb', Finset.univ_eq_attach,
        ← Finset.sum_attach T (fun α ↦ (if h : α ∈ T then w ⟨α, h⟩ else 0) • expToReal α)]
      exact Finset.sum_congr rfl fun α _ ↦ by
        split_ifs with hn
        · rfl
        · exact absurd α.2 hn

/-- For a circuit support `(T, β)`, `β ∈ T` holds if and only if `T` has cardinality `1`. -/
theorem IsCircuitSupport.mem_iff_card_eq_one {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) : β ∈ T ↔ T.card = 1 := by
  classical
  constructor
  · intro hβT; by_contra hne
    have h1lt : 1 < T.card := lt_of_le_of_ne (Finset.card_pos.mpr h.nonempty) (Ne.symm hne)
    obtain ⟨α, hαe⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hβT]; omega :
      0 < (T.erase β).card)
    obtain ⟨hT, w, hwpos, hw1, hβ⟩ := h
    let w₁ : T → ℝ := fun x ↦ w x.1; let w₂ : T → ℝ := fun x ↦ if x.1 = β then 1 else 0
    have hs₁ : ∑ x : T, w₁ x = 1 := by rw [Finset.univ_eq_attach, Finset.sum_attach T w]; exact hw1
    have hs₂ : ∑ x : T, w₂ x = 1 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach T (fun y ↦ if y = β then (1 : ℝ) else 0)]
      simp [Finset.sum_ite_eq', hβT]
    have heq : Finset.univ.affineCombination ℝ (fun x : T ↦ expToReal x.1) w₁ =
        Finset.univ.affineCombination ℝ (fun x : T ↦ expToReal x.1) w₂ := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hs₁,
        Finset.affineCombination_eq_linear_combination _ _ _ hs₂]
      have h1 : ∑ x : T, w₁ x • expToReal x.1 = expToReal β := by
        rw [Finset.univ_eq_attach, Finset.sum_attach T (fun y ↦ w y • expToReal y)]; exact hβ
      have h2 : ∑ x : T, w₂ x • expToReal x.1 = expToReal β := by
        rw [Finset.univ_eq_attach,
          Finset.sum_attach T (fun y ↦ (if y = β then (1 : ℝ) else 0) • expToReal y)]; simp [hβT]
      exact h1.trans h2.symm
    have hc := congrFun ((affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
      (fun x : T ↦ expToReal x.1)).mp hT.2 w₁ w₂ hs₁ hs₂ heq) ⟨α, Finset.mem_of_mem_erase hαe⟩
    simp only [w₁, w₂] at hc
    split_ifs at hc with hEq
    · exact Finset.ne_of_mem_erase hαe hEq
    · exact (hwpos α (Finset.mem_of_mem_erase hαe)).ne' hc
  · intro hcard
    obtain ⟨α, rfl⟩ := Finset.card_eq_one.mp hcard; obtain ⟨_, w, _, hw1, hβ⟩ := h
    simp only [Finset.sum_singleton] at hw1 hβ; rw [hw1, one_smul] at hβ
    rw [Finset.mem_singleton, expToReal_injective hβ.symm]

/-- A circuit support `(T, β)` is proper if and only if `2 ≤ T.card`. -/
theorem isProperCircuitSupport_iff_two_le_card {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ} :
    IsProperCircuitSupport T β ↔ IsCircuitSupport T β ∧ 2 ≤ T.card := by
  refine ⟨fun ⟨h, hnot⟩ ↦ ⟨h, ?_⟩, fun ⟨h, h2⟩ ↦ ⟨h, ?_⟩⟩
  · have hpos : 1 ≤ T.card := Finset.card_pos.mpr h.nonempty
    have hne : T.card ≠ 1 := fun h1 ↦ hnot (h.mem_iff_card_eq_one.mpr h1)
    omega
  · intro hmem; have h1 := h.mem_iff_card_eq_one.mp hmem; omega

theorem IsProperCircuitSupport.two_le_card {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsProperCircuitSupport T β) : 2 ≤ T.card :=
  (isProperCircuitSupport_iff_two_le_card.mp h).2

theorem IsCircuitSupport.eq_singleton_of_card_eq_one {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) (hcard : T.card = 1) : T = {β} := by
  obtain ⟨α, rfl⟩ := Finset.card_eq_one.mp hcard
  have hmem : β ∈ ({α} : Finset (σ →₀ ℕ)) := h.mem_iff_card_eq_one.mpr rfl
  rw [Finset.mem_singleton] at hmem; rw [hmem]

end TrellisAndCircuit

/-! ### Circuit Weights, Circuit Polynomials, Circuit Number, and Nonnegativity -/

section CircuitPolyAndNumber

variable {σ : Type*}

/-- The unique barycentric weight function of a circuit support `(T, β)`, extended by `0` outside
`T` (and `0` identically when `(T, β)` is not a circuit support). -/
noncomputable def circuitWeights (T : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) (α : σ →₀ ℕ) : ℝ :=
  @dite _ (IsCircuitSupport T β) (Classical.propDecidable _)
    (fun h ↦ @dite _ (α ∈ T) (Classical.propDecidable _) (fun _ ↦ h.2.choose α) (fun _ ↦ 0))
    (fun _ ↦ 0)

/-- When `(T, β)` is not a circuit support, `circuitWeights T β` is identically `0`. -/
theorem circuitWeights_eq_zero_of_not {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : ¬IsCircuitSupport T β) (α : σ →₀ ℕ) : circuitWeights T β α = 0 := by
  rw [circuitWeights, dite_eq_right_of_eq_false (eq_false h)]

/-- Outside `T`, `circuitWeights T β` vanishes. -/
@[simp, grind =] theorem circuitWeights_eq_zero_of_notMem {T : Finset (σ →₀ ℕ)} {β α : σ →₀ ℕ}
    (hα : α ∉ T) : circuitWeights T β α = 0 := by
  by_cases h : IsCircuitSupport T β
  · rw [circuitWeights, dite_eq_left_of_eq_true (eq_true h),
      dite_eq_right_of_eq_false (eq_false hα)]
  · exact circuitWeights_eq_zero_of_not h α

theorem IsCircuitSupport.circuitWeights_pos {T : Finset (σ →₀ ℕ)} {β α : σ →₀ ℕ}
    (h : IsCircuitSupport T β) (hα : α ∈ T) : 0 < circuitWeights T β α := by
  rw [circuitWeights, dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true hα)]
  exact h.2.choose_spec.1 α hα

theorem IsCircuitSupport.sum_circuitWeights {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) : ∑ α ∈ T, circuitWeights T β α = 1 :=
  (Finset.sum_congr rfl fun α hα ↦ by
    rw [circuitWeights, dite_eq_left_of_eq_true (eq_true h),
      dite_eq_left_of_eq_true (eq_true hα)]).trans h.2.choose_spec.2.1

theorem IsCircuitSupport.sum_circuitWeights_smul {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) : ∑ α ∈ T, circuitWeights T β α • expToReal α = expToReal β :=
  (Finset.sum_congr rfl fun α hα ↦ by
    rw [circuitWeights, dite_eq_left_of_eq_true (eq_true h),
      dite_eq_left_of_eq_true (eq_true hα)]).trans h.2.choose_spec.2.2

/-- Uniqueness of barycentric weights on a circuit support `(T, β)`. -/
theorem IsCircuitSupport.eq_circuitWeights_of_affineCombination {T : Finset (σ →₀ ℕ)}
    {β : σ →₀ ℕ} (h : IsCircuitSupport T β) {w : (σ →₀ ℕ) → ℝ} (hw1 : ∑ α ∈ T, w α = 1)
    (hwβ : ∑ α ∈ T, w α • expToReal α = expToReal β) {α : σ →₀ ℕ} (hα : α ∈ T) :
    w α = circuitWeights T β α := by
  classical
  let w₁ : T → ℝ := fun x ↦ w x.1; let w₂ : T → ℝ := fun x ↦ circuitWeights T β x.1
  have hs₁ : ∑ x : T, w₁ x = 1 := by rw [Finset.univ_eq_attach, Finset.sum_attach T w]; exact hw1
  have hs₂ : ∑ x : T, w₂ x = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach T (circuitWeights T β)]; exact h.sum_circuitWeights
  have heq : Finset.univ.affineCombination ℝ (fun x : T ↦ expToReal x.1) w₁ =
      Finset.univ.affineCombination ℝ (fun x : T ↦ expToReal x.1) w₂ := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs₁,
      Finset.affineCombination_eq_linear_combination _ _ _ hs₂]
    trans expToReal β
    · rw [Finset.univ_eq_attach, Finset.sum_attach T (fun y ↦ w y • expToReal y)]; exact hwβ
    · rw [Finset.univ_eq_attach,
        Finset.sum_attach T (fun y ↦ circuitWeights T β y • expToReal y)]
      exact h.sum_circuitWeights_smul.symm
  exact congrFun ((affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
    (fun x : T ↦ expToReal x.1)).mp h.1.2 w₁ w₂ hs₁ hs₂ heq) ⟨α, hα⟩

/-- A *circuit polynomial* supported on `(T, β)` with outer coefficients `c` and inner coefficient
`-d`: `∑ α ∈ T, C (c α) * monomial α 1 - C d * monomial β 1`. -/
noncomputable def circuitPoly (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (d : ℝ)
    (β : σ →₀ ℕ) : MvPolynomial σ ℝ := ∑ α ∈ T, C (c α) * monomial α 1 - C d * monomial β 1

/-- Definitional formula for `Optimization.SONC.circuitPoly`. -/
theorem circuitPoly_def (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (d : ℝ) (β : σ →₀ ℕ) :
    circuitPoly c T d β = ∑ α ∈ T, C (c α) * monomial α 1 - C d * monomial β 1 := rfl

/-- Evaluating a circuit polynomial at `x : σ → ℝ`. -/
@[simp, grind =]
theorem eval_circuitPoly (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (d : ℝ) (β : σ →₀ ℕ)
    (x : σ → ℝ) : eval x (circuitPoly c T d β) =
      ∑ α ∈ T, c α * eval x (monomial α 1) - d * eval x (monomial β 1) := by simp [circuitPoly]

theorem support_circuitPoly_subset [DecidableEq σ] (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ))
    (d : ℝ) (β : σ →₀ ℕ) : (circuitPoly c T d β).support ⊆ insert β T := by
  intro γ hγ; rw [circuitPoly, mem_support_iff, coeff_sub, coeff_sum] at hγ
  by_contra hnot; rw [Finset.mem_insert, not_or] at hnot
  have h1 : ∀ α ∈ T, (C (c α) * monomial α (1 : ℝ)).coeff γ = 0 := fun α hα ↦ by
    rw [C_mul_monomial, mul_one, coeff_monomial,
      ite_eq_right_iff.mpr fun (h : α = γ) ↦ absurd (h ▸ hα) hnot.2]
  have h2 : (C d * monomial β (1 : ℝ)).coeff γ = 0 := by
    rw [C_mul_monomial, mul_one, coeff_monomial,
      ite_eq_right_iff.mpr fun (h : β = γ) ↦ absurd h.symm hnot.1]
  rw [Finset.sum_eq_zero h1, h2, sub_zero] at hγ; exact hγ rfl

theorem coeff_circuitPoly_of_notMem (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (d : ℝ) (β : σ →₀ ℕ)
    {γ : σ →₀ ℕ} (hγT : γ ∉ T) (hγβ : γ ≠ β) : (circuitPoly c T d β).coeff γ = 0 := by
  classical
  rw [← notMem_support_iff]; intro hmem
  rcases Finset.mem_insert.mp (support_circuitPoly_subset c T d β hmem) with rfl | h
  · exact hγβ rfl
  · exact hγT h

theorem coeff_circuitPoly_self_of_notMem (c : (σ →₀ ℕ) → ℝ) {T : Finset (σ →₀ ℕ)} (d : ℝ)
    {β : σ →₀ ℕ} (hβ : β ∉ T) : (circuitPoly c T d β).coeff β = -d := by
  classical
  rw [circuitPoly, coeff_sub, coeff_sum, Finset.sum_eq_zero fun α hα ↦ by
    rw [C_mul_monomial, mul_one, coeff_monomial]
    exact ite_eq_right_iff.mpr fun (h : α = β) ↦ absurd (h ▸ hα) hβ,
    C_mul_monomial, mul_one, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring

theorem coeff_circuitPoly_mem_of_notMem (c : (σ →₀ ℕ) → ℝ) {T : Finset (σ →₀ ℕ)} (d : ℝ)
    {β α : σ →₀ ℕ} (hβ : β ∉ T) (hα : α ∈ T) : (circuitPoly c T d β).coeff α = c α := by
  classical
  rw [circuitPoly, coeff_sub, coeff_sum, Finset.sum_eq_single α
    (fun γ _ hγα ↦ by simp [C_mul_monomial, hγα]) (fun h ↦ absurd hα h),
    C_mul_monomial, mul_one, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    C_mul_monomial, mul_one, coeff_monomial,
    ite_eq_right_iff.mpr fun (h : β = α) ↦ absurd (h ▸ hα) hβ, sub_zero]

theorem smul_circuitPoly (r : ℝ) (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (d : ℝ) (β : σ →₀ ℕ) :
    r • circuitPoly c T d β = circuitPoly (fun α ↦ r * c α) T (r * d) β := by
  rw [circuitPoly, smul_sub, Finset.smul_sum, circuitPoly]
  simp only [smul_eq_C_mul, ← mul_assoc, ← C_mul]

/-- The *circuit number* `Θ_c(T, β) := ∏ α ∈ T, (c α / circuitWeights T β α) ^ circuitWeights T β α`
associated to a circuit polynomial. -/
noncomputable def circuitNumber (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) : ℝ :=
  ∏ α ∈ T, (c α / circuitWeights T β α) ^ circuitWeights T β α

/-- Definitional formula for `Optimization.SONC.circuitNumber`. -/
theorem circuitNumber_def (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (β : σ →₀ ℕ) :
    circuitNumber c T β = ∏ α ∈ T, (c α / circuitWeights T β α) ^ circuitWeights T β α := rfl

theorem IsCircuitSupport.circuitNumber_pos {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) {c : (σ →₀ ℕ) → ℝ} (hc : ∀ α ∈ T, 0 < c α) :
    0 < circuitNumber c T β :=
  Finset.prod_pos fun α hα ↦ Real.rpow_pos_of_pos (div_pos (hc α hα) (h.circuitWeights_pos hα)) _

theorem IsCircuitSupport.circuitNumber_nonneg {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) {c : (σ →₀ ℕ) → ℝ} (hc : ∀ α ∈ T, 0 ≤ c α) :
    0 ≤ circuitNumber c T β :=
  Finset.prod_nonneg fun α hα ↦
    Real.rpow_nonneg (div_nonneg (hc α hα) (h.circuitWeights_pos hα).le) _

theorem IsCircuitSupport.circuitNumber_smul {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) {r : ℝ} (hr : 0 ≤ r) {c : (σ →₀ ℕ) → ℝ}
    (hc : ∀ α ∈ T, 0 ≤ c α) :
    circuitNumber (fun α ↦ r * c α) T β = r * circuitNumber c T β := by
  rcases hr.eq_or_lt with rfl | hrpos
  · obtain ⟨α₀, hα₀⟩ := h.nonempty
    simp only [zero_mul]; rw [circuitNumber, Finset.prod_eq_zero hα₀]
    simp [Real.zero_rpow (h.circuitWeights_pos hα₀).ne']
  · rw [circuitNumber, circuitNumber, Finset.prod_congr rfl fun α hα ↦ by
        rw [mul_div_assoc, Real.mul_rpow hr (div_nonneg (hc α hα) (h.circuitWeights_pos hα).le)],
      Finset.prod_mul_distrib,
      ← Real.rpow_sum_of_nonneg hr (fun α hα ↦ (h.circuitWeights_pos hα).le),
      h.sum_circuitWeights, Real.rpow_one]

/-- Superadditivity of the circuit number on a fixed circuit support `(T, β)`. -/
theorem IsCircuitSupport.circuitNumber_add_le {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (h : IsCircuitSupport T β) {c₁ c₂ : (σ →₀ ℕ) → ℝ}
    (hc₁ : ∀ α ∈ T, 0 ≤ c₁ α) (hc₂ : ∀ α ∈ T, 0 ≤ c₂ α) :
    circuitNumber c₁ T β + circuitNumber c₂ T β ≤ circuitNumber (fun α ↦ c₁ α + c₂ α) T β := by
  simpa only [circuitNumber, ← add_div] using Real.prod_rpow_add_prod_rpow_le_prod_add_rpow T
    (w := circuitWeights T β) (a := fun α ↦ c₁ α / circuitWeights T β α)
    (b := fun α ↦ c₂ α / circuitWeights T β α)
    (fun α hα ↦ (h.circuitWeights_pos hα).le) h.sum_circuitWeights
    (fun α hα ↦ div_nonneg (hc₁ α hα) (h.circuitWeights_pos hα).le)
    (fun α hα ↦ div_nonneg (hc₂ α hα) (h.circuitWeights_pos hα).le)

/-- **Iliman–de Wolff nonnegativity criterion for circuit polynomials.**
Given a circuit support `(T, β)` and positive outer coefficients `c α > 0` (`α ∈ T`), the circuit
polynomial `circuitPoly c T d β` is globally nonnegative on `σ → ℝ` if and only if
`d ≤ circuitNumber c T β` (when `β` is even) or `|d| ≤ circuitNumber c T β` (otherwise). -/
theorem circuitPoly_nonneg_iff {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (hT : IsCircuitSupport T β) {c : (σ →₀ ℕ) → ℝ} (hc : ∀ α ∈ T, 0 < c α) (d : ℝ) :
    (∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β)) ↔
      if EvenExponent β then d ≤ circuitNumber c T β else |d| ≤ circuitNumber c T β := by
  classical
  let w := circuitWeights T β
  constructor
  · intro hnonneg; obtain ⟨α₀, hα₀⟩ := hT.nonempty
    let L : (σ →₀ ℕ) → ℝ := fun α ↦ Real.log (w α / c α)
    let v : {α : T // α.1 ≠ α₀} → (σ → ℝ) := fun α ↦ expToReal α.1.1 - expToReal α₀
    let e : {α : T // α.1 ≠ α₀} ≃ {x : T // x ≠ ⟨α₀, hα₀⟩} :=
      ⟨fun α ↦ ⟨α.1, fun h ↦ α.2 (congrArg Subtype.val h)⟩,
       fun x ↦ ⟨x.1, fun h ↦ x.2 (Subtype.ext h)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hlin : LinearIndependent ℝ v := ((affineIndependent_iff_linearIndependent_vsub ℝ
      (fun α : T ↦ expToReal α.1) ⟨α₀, hα₀⟩).mp hT.1.2).comp e e.injective
    let s := Set.range v; let hs := hlin.linearIndepOn_id; let b := Module.Basis.extend hs
    let f' : hs.extend (Set.subset_univ s) → ℝ := fun x ↦
      if hx : ∃ α : {α : T // α.1 ≠ α₀}, v α = x.1 then L hx.choose.1.1 - L α₀ else 0
    let φ : (σ → ℝ) →ₗ[ℝ] ℝ := b.constr ℝ f'
    have hφ_v : ∀ α : {α : T // α.1 ≠ α₀}, φ (v α) = L α.1.1 - L α₀ := fun α ↦ by
      have hmem := hs.subset_extend (Set.subset_univ s) (Set.mem_range_self α)
      have hbx : b ⟨v α, hmem⟩ = v α := Module.Basis.extend_apply_self hs ⟨v α, hmem⟩
      rw [← hbx, b.constr_basis]; dsimp only [f']
      have hex : ∃ β : {α : T // α.1 ≠ α₀}, v β = v α := ⟨α, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex), hlin.injective hex.choose_spec]
    have hφ_all : ∀ α ∈ T, φ (expToReal α) = φ (expToReal α₀) - L α₀ + L α := fun α hαT ↦ by
      by_cases hα : α = α₀; · subst hα; ring
      · have h := hφ_v ⟨⟨α, hαT⟩, hα⟩; simp only [v, map_sub] at h; linarith
    let y : σ → ℝ := fun i ↦ Real.exp (φ (Pi.single i (1 : ℝ)))
    have hy_eval : ∀ γ : σ →₀ ℕ, eval y (monomial γ 1) = Real.exp (φ (expToReal γ)) := fun γ ↦ by
      have hφγ : φ (expToReal γ) = ∑ i ∈ γ.support, (γ i : ℝ) * φ (Pi.single i 1) := by
        rw [expToReal_eq_sum_single γ, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      rw [eval_monomial_one, hφγ, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_nat_mul _ _).symm
    have hy_β : 0 < eval y (monomial β 1) := by rw [hy_eval]; exact Real.exp_pos _
    let K : ℝ := Real.exp (φ (expToReal α₀) - L α₀)
    have hK_eq : K = circuitNumber c T β * eval y (monomial β 1) := by
      have hφβ : φ (expToReal β) = φ (expToReal α₀) - L α₀ + ∑ α ∈ T, w α * L α := by
        rw [← hT.sum_circuitWeights_smul, map_sum]
        have hsum : ∑ α ∈ T, φ (w α • expToReal α) =
            ∑ α ∈ T, (w α * (φ (expToReal α₀) - L α₀) + w α * L α) :=
          Finset.sum_congr rfl fun α hα ↦ by rw [map_smul, smul_eq_mul, hφ_all α hα]; ring
        rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, hT.sum_circuitWeights, one_mul]
      have hprod_L : Real.exp (∑ α ∈ T, w α * L α) = (circuitNumber c T β)⁻¹ := by
        rw [Real.exp_sum, circuitNumber, ← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun α hα ↦ by
          have hwα := hT.circuitWeights_pos hα; have hcα := hc α hα
          rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hwα hcα),
            ← Real.inv_rpow (div_pos hcα hwα).le, inv_div]
      rw [hy_eval, hφβ, Real.exp_add, hprod_L]
      have hpos : 0 < circuitNumber c T β := hT.circuitNumber_pos hc
      change K = circuitNumber c T β * (K * (circuitNumber c T β)⁻¹); field_simp
    have hsum_y : ∑ α ∈ T, c α * eval y (monomial α 1) =
        circuitNumber c T β * eval y (monomial β 1) := by
      have hterm : ∀ α ∈ T, c α * eval y (monomial α 1) = w α * K := fun α hαT ↦ by
        rw [hy_eval, hφ_all α hαT, Real.exp_add,
          Real.exp_log (div_pos (hT.circuitWeights_pos hαT) (hc α hαT))]
        have hca : c α ≠ 0 := (hc α hαT).ne'
        change c α * (K * (w α / c α)) = w α * K; field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hT.sum_circuitWeights, one_mul, hK_eq]
    have hd_le : d ≤ circuitNumber c T β := by
      have hy0 := hnonneg y; rw [eval_circuitPoly, hsum_y, ← sub_mul] at hy0
      linarith [nonneg_of_mul_nonneg_left hy0 hy_β]
    split_ifs with hβ; · exact hd_le
    · rw [abs_le]; refine ⟨?_, hd_le⟩
      simp only [evenExponent_iff, not_forall] at hβ; obtain ⟨i₀, hi₀⟩ := hβ
      let y' : σ → ℝ := Function.update y i₀ (-y i₀)
      have hy'_even : ∀ α ∈ T, eval y' (monomial α 1) = eval y (monomial α 1) := fun α hαT ↦ by
        rw [eval_monomial_one, eval_monomial_one]; refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i = i₀
        · subst hi; simp only [y', Function.update_self]; exact (hT.1.1 α hαT i).neg_pow (y i)
        · simp [y', hi]
      have hy'_beta : eval y' (monomial β 1) = -eval y (monomial β 1) := by
        rw [eval_monomial_one, eval_monomial_one]
        have hi₀_m : i₀ ∈ β.support := Finsupp.mem_support_iff.mpr fun h0 ↦ hi₀ (h0 ▸ Even.zero)
        rw [← Finset.mul_prod_erase β.support _ hi₀_m, ← Finset.mul_prod_erase β.support _ hi₀_m]
        have hrest :
            ∏ i ∈ β.support.erase i₀, y' i ^ β i = ∏ i ∈ β.support.erase i₀, y i ^ β i :=
          Finset.prod_congr rfl fun i hi ↦ by simp [y', Finset.ne_of_mem_erase hi]
        rw [hrest]
        simp only [y', Function.update_self, (Nat.not_even_iff_odd.mp hi₀).neg_pow]; ring
      have hy'0 := hnonneg y'
      rw [eval_circuitPoly, Finset.sum_congr rfl (fun α hα ↦ by rw [hy'_even α hα]),
        hsum_y, hy'_beta, mul_neg, sub_neg_eq_add, ← add_mul] at hy'0
      linarith [nonneg_of_mul_nonneg_left hy'0 hy_β]
  · intro hbound x; rw [eval_circuitPoly, sub_nonneg]
    let y : σ → ℝ := fun i ↦ |x i|; have hy_nn : ∀ i, 0 ≤ y i := fun i ↦ abs_nonneg (x i)
    let z : (σ →₀ ℕ) → ℝ := fun α ↦ (c α / w α) * eval y (monomial α 1)
    have hmain : circuitNumber c T β * |eval x (monomial β 1)| ≤
        ∑ α ∈ T, c α * eval x (monomial α 1) := by
      have harith : ∑ α ∈ T, w α * z α = ∑ α ∈ T, c α * eval x (monomial α 1) :=
        Finset.sum_congr rfl fun α hα ↦ by
          have hwα : w α ≠ 0 := (hT.circuitWeights_pos hα).ne'
          change w α * ((c α / w α) * eval y (monomial α 1)) = c α * eval x (monomial α 1)
          rw [eval_monomial_one_abs_of_even (hT.1.1 α hα) x]; field_simp
      have hgeom : ∏ α ∈ T, z α ^ w α = circuitNumber c T β * |eval x (monomial β 1)| := by
        have hmul : ∏ α ∈ T, z α ^ w α =
            (∏ α ∈ T, (c α / w α) ^ w α) * ∏ α ∈ T, eval y (monomial α 1) ^ w α := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun α hα ↦ Real.mul_rpow
            (div_nonneg (hc α hα).le (hT.circuitWeights_pos hα).le)
            (eval_monomial_one_nonneg hy_nn α)
        rw [hmul, prod_eval_monomial_rpow_eq T β w (fun α hα ↦ (hT.circuitWeights_pos hα).le)
          hT.sum_circuitWeights_smul hy_nn, ← abs_eval_monomial_one x β]; rfl
      rw [← hgeom, ← harith]
      exact Real.geom_mean_le_arith_mean_weighted T w z (fun α hα ↦ (hT.circuitWeights_pos hα).le)
        hT.sum_circuitWeights (fun α hα ↦ mul_nonneg
          (div_nonneg (hc α hα).le (hT.circuitWeights_pos hα).le)
          (eval_monomial_one_nonneg hy_nn α))
    split_ifs at hbound with hβ
    · have hβnn := eval_monomial_one_nonneg_of_even hβ x
      calc d * eval x (monomial β 1) ≤ circuitNumber c T β * eval x (monomial β 1) :=
            mul_le_mul_of_nonneg_right hbound hβnn
        _ = circuitNumber c T β * |eval x (monomial β 1)| := by rw [abs_of_nonneg hβnn]
        _ ≤ ∑ α ∈ T, c α * eval x (monomial α 1) := hmain
    · calc d * eval x (monomial β 1) ≤ |d * eval x (monomial β 1)| := le_abs_self _
        _ = |d| * |eval x (monomial β 1)| := abs_mul _ _
        _ ≤ circuitNumber c T β * |eval x (monomial β 1)| :=
            mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
        _ ≤ ∑ α ∈ T, c α * eval x (monomial α 1) := hmain

/-- Specialization of `circuitPoly_nonneg_iff` to proper circuit supports. -/
theorem IsProperCircuitSupport.circuitPoly_nonneg_iff {T : Finset (σ →₀ ℕ)} {β : σ →₀ ℕ}
    (hT : IsProperCircuitSupport T β) {c : (σ →₀ ℕ) → ℝ} (hc : ∀ α ∈ T, 0 < c α) (d : ℝ) :
    (∀ x : σ → ℝ, 0 ≤ eval x (circuitPoly c T d β)) ↔
      if EvenExponent β then d ≤ circuitNumber c T β else |d| ≤ circuitNumber c T β :=
  Optimization.SONC.circuitPoly_nonneg_iff hT.1 hc d

end CircuitPolyAndNumber

/-! ### Nonnegative Circuit Polynomials, SONC Cone, and Support Decomposition -/

section SONCConeAndSupports

variable {σ : Type*}

/-- A real multivariate polynomial `f` is a *nonnegative circuit polynomial* if it is either a
nonnegative even-exponent monomial `C c * monomial α 1` (`0 ≤ c`, `EvenExponent α`) or a
globally nonnegative circuit polynomial `circuitPoly c T d β` supported on a circuit support
`(T, β)` with `∀ α ∈ T, 0 < c α`. -/
def IsNonnegCircuit (f : MvPolynomial σ ℝ) : Prop :=
  (∃ (c : ℝ) (α : σ →₀ ℕ), 0 ≤ c ∧ EvenExponent α ∧ f = C c * monomial α 1) ∨
    (∃ (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (d : ℝ) (β : σ →₀ ℕ),
      IsCircuitSupport T β ∧ (∀ α ∈ T, 0 < c α) ∧ f = circuitPoly c T d β ∧
        ∀ x : σ → ℝ, 0 ≤ eval x f)

/-- Definitional formula for `Optimization.SONC.IsNonnegCircuit`. -/
theorem isNonnegCircuit_def (f : MvPolynomial σ ℝ) :
    IsNonnegCircuit f ↔
      (∃ (c : ℝ) (α : σ →₀ ℕ), 0 ≤ c ∧ EvenExponent α ∧ f = C c * monomial α 1) ∨
        (∃ (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (d : ℝ) (β : σ →₀ ℕ),
          IsCircuitSupport T β ∧ (∀ α ∈ T, 0 < c α) ∧ f = circuitPoly c T d β ∧
            ∀ x : σ → ℝ, 0 ≤ eval x f) := Iff.rfl

/-- Proper-circuit characterization of `Optimization.SONC.IsNonnegCircuit`. -/
theorem isNonnegCircuit_iff_proper (f : MvPolynomial σ ℝ) :
    IsNonnegCircuit f ↔
      (∃ (c : ℝ) (α : σ →₀ ℕ), 0 ≤ c ∧ EvenExponent α ∧ f = C c * monomial α 1) ∨
        (∃ (c : (σ →₀ ℕ) → ℝ) (T : Finset (σ →₀ ℕ)) (d : ℝ) (β : σ →₀ ℕ),
          IsProperCircuitSupport T β ∧ (∀ α ∈ T, 0 < c α) ∧ f = circuitPoly c T d β ∧
            if EvenExponent β then d ≤ circuitNumber c T β
            else |d| ≤ circuitNumber c T β) := by
  constructor
  · rintro (⟨c, α, hc, hα, rfl⟩ | ⟨c, T, d, β, hT, hc, rfl, hnonneg⟩)
    · exact Or.inl ⟨c, α, hc, hα, rfl⟩
    · by_cases hβ : β ∈ T
      · have hTeq : T = {β} := hT.eq_singleton_of_card_eq_one (hT.mem_iff_card_eq_one.mp hβ)
        have hwβ : circuitWeights T β β = 1 := by
          have hs := hT.sum_circuitWeights
          rwa [← Finset.sum_singleton (circuitWeights T β) β, ← Finset.sum_congr hTeq fun _ _ ↦ rfl]
        have hnum : circuitNumber c T β = c β := by
          rw [circuitNumber, Finset.prod_congr hTeq fun _ _ ↦ rfl, Finset.prod_singleton, hwβ,
            div_one, Real.rpow_one]
        have hβev : EvenExponent β := hT.1.1 β hβ
        have hcd : d ≤ c β := by
          have h := (circuitPoly_nonneg_iff hT hc d).mp hnonneg
          rw [ite_eq_left_iff.mpr (fun hneg ↦ absurd hβev hneg)] at h; exact hnum ▸ h
        refine Or.inl ⟨c β - d, β, sub_nonneg.mpr hcd, hβev, ?_⟩
        rw [circuitPoly, C_sub, sub_mul, ← Finset.sum_singleton (fun α ↦ C (c α) * monomial α 1) β,
          ← Finset.sum_congr hTeq fun _ _ ↦ rfl]
      · exact Or.inr ⟨c, T, d, β, ⟨hT, hβ⟩, hc, rfl, (circuitPoly_nonneg_iff hT hc d).mp hnonneg⟩
  · rintro (⟨c, α, hc, hα, rfl⟩ | ⟨c, T, d, β, hT, hc, rfl, hbound⟩)
    · exact Or.inl ⟨c, α, hc, hα, rfl⟩
    · exact Or.inr ⟨c, T, d, β, hT.1, hc, rfl, (circuitPoly_nonneg_iff hT.1 hc d).mpr hbound⟩

theorem IsNonnegCircuit.eval_nonneg {f : MvPolynomial σ ℝ} (hf : IsNonnegCircuit f)
    (x : σ → ℝ) : 0 ≤ eval x f := by
  rcases hf with ⟨c, α, hc, hα, rfl⟩ | ⟨_, _, _, _, _, _, rfl, hnonneg⟩
  · simp only [eval_mul, eval_C]; exact mul_nonneg hc (eval_monomial_one_nonneg_of_even hα x)
  · exact hnonneg x

theorem isNonnegCircuit_zero : IsNonnegCircuit (0 : MvPolynomial σ ℝ) :=
  Or.inl ⟨0, 0, le_rfl, evenExponent_zero, by simp⟩

theorem isNonnegCircuit_monomial {c : ℝ} {α : σ →₀ ℕ} (hc : 0 ≤ c) (hα : EvenExponent α) :
    IsNonnegCircuit (C c * monomial α 1) := Or.inl ⟨c, α, hc, hα, rfl⟩

theorem isNonnegCircuit_circuitPoly {c : (σ →₀ ℕ) → ℝ} {T : Finset (σ →₀ ℕ)} {d : ℝ}
    {β : σ →₀ ℕ} (hT : IsCircuitSupport T β) (hc : ∀ α ∈ T, 0 < c α)
    (hd : if EvenExponent β then d ≤ circuitNumber c T β else |d| ≤ circuitNumber c T β) :
    IsNonnegCircuit (circuitPoly c T d β) :=
  Or.inr ⟨c, T, d, β, hT, hc, rfl, (circuitPoly_nonneg_iff hT hc d).mpr hd⟩

theorem IsNonnegCircuit.smul {r : ℝ} (hr : 0 ≤ r) {f : MvPolynomial σ ℝ}
    (hf : IsNonnegCircuit f) : IsNonnegCircuit (r • f) := by
  rcases hr.eq_or_lt with rfl | hrpos; · simpa using isNonnegCircuit_zero
  · rcases hf with ⟨c, α, hc, hα, rfl⟩ | ⟨c, T, d, β, hT, hc, rfl, hnonneg⟩
    · exact Or.inl ⟨r * c, α, mul_nonneg hr hc, hα, by rw [smul_eq_C_mul, ← mul_assoc, ← C_mul]⟩
    · refine Or.inr ⟨fun α ↦ r * c α, T, r * d, β, hT, fun α hα ↦ mul_pos hrpos (hc α hα),
        smul_circuitPoly r c T d β, fun x ↦ ?_⟩
      rw [smul_eq_C_mul, eval_mul, eval_C]; exact mul_nonneg hr (hnonneg x)

/-- The *SONC cone* (`soncCone σ : ConvexCone ℝ (MvPolynomial σ ℝ)`) generated by nonnegative
circuit polynomials. It is pointed (contains `0`) and closed under nonnegative scaling. -/
noncomputable def soncCone (σ : Type*) : ConvexCone ℝ (MvPolynomial σ ℝ) where
  carrier := (AddSubmonoid.closure {f : MvPolynomial σ ℝ | IsNonnegCircuit f} :
    Set (MvPolynomial σ ℝ))
  smul_mem' c hc f hf := by
    change f ∈ AddSubmonoid.closure _ at hf; change c • f ∈ AddSubmonoid.closure _
    induction hf using AddSubmonoid.closure_induction with
    | mem _ hg => exact AddSubmonoid.subset_closure (hg.smul hc.le)
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simpa [smul_add] using AddSubmonoid.add_mem _ ih1 ih2
  add_mem' f hf g hg := AddSubmonoid.add_mem _ hf hg

theorem mem_soncCone_iff_mem_closure {f : MvPolynomial σ ℝ} :
    f ∈ soncCone σ ↔ f ∈ AddSubmonoid.closure {g : MvPolynomial σ ℝ | IsNonnegCircuit g} := Iff.rfl

theorem subset_soncCone {f : MvPolynomial σ ℝ} (hf : IsNonnegCircuit f) : f ∈ soncCone σ :=
  AddSubmonoid.subset_closure hf

@[simp] theorem zero_mem_soncCone : (0 : MvPolynomial σ ℝ) ∈ soncCone σ := AddSubmonoid.zero_mem _

theorem soncCone_pointed : (soncCone σ).Pointed := zero_mem_soncCone

theorem soncCone_smul_mem {r : ℝ} (hr : 0 ≤ r) {f : MvPolynomial σ ℝ} (hf : f ∈ soncCone σ) :
    r • f ∈ soncCone σ := by
  rcases hr.eq_or_lt with rfl | hrpos; · simp
  · exact (soncCone σ).smul_mem hrpos hf

/-- Every polynomial in `soncCone σ` is globally nonnegative on `σ → ℝ`. -/
theorem soncCone_eval_nonneg {f : MvPolynomial σ ℝ} (hf : f ∈ soncCone σ) (x : σ → ℝ) :
    0 ≤ eval x f := by
  rw [mem_soncCone_iff_mem_closure] at hf
  induction hf using AddSubmonoid.closure_induction with
  | mem _ hg => exact hg.eval_nonneg x
  | zero => simp
  | add _ _ _ _ ih1 ih2 => rw [eval_add]; exact add_nonneg ih1 ih2

/-- A polynomial belongs to `soncCone σ` iff it is a finite sum of nonnegative circuits. -/
theorem mem_soncCone_iff_exists_fin_sum {f : MvPolynomial σ ℝ} :
    f ∈ soncCone σ ↔
      ∃ (n : ℕ) (g : Fin n → MvPolynomial σ ℝ), (∀ i, IsNonnegCircuit (g i)) ∧ f = ∑ i, g i := by
  constructor
  · intro hf; rw [mem_soncCone_iff_mem_closure] at hf
    induction hf using AddSubmonoid.closure_induction with
    | mem g hg => exact ⟨1, fun _ ↦ g, fun _ ↦ hg, by simp⟩
    | zero => exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨n₁, g₁, hg₁, rfl⟩ := ih1; obtain ⟨n₂, g₂, hg₂, rfl⟩ := ih2
      refine ⟨n₁ + n₂, Fin.addCases g₁ g₂, fun i ↦ Fin.addCases (by simpa using hg₁)
        (by simpa using hg₂) i, ?_⟩
      rw [Fin.sum_univ_add]; congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by simp
  · rintro ⟨n, g, hg, rfl⟩
    exact Finset.sum_induction g (· ∈ soncCone σ) (fun _ _ ha hb ↦ (soncCone σ).add_mem ha hb)
      zero_mem_soncCone fun i _ ↦ subset_soncCone (hg i)

/-- The set `Λ(f)` of positive even-exponent monomials in the support of `f`. -/
noncomputable def posEvenSupport (f : MvPolynomial σ ℝ) : Finset (σ →₀ ℕ) :=
  @Finset.filter _ (fun α ↦ EvenExponent α ∧ 0 < f.coeff α) (Classical.decPred _) f.support

theorem mem_posEvenSupport_iff {f : MvPolynomial σ ℝ} {α : σ →₀ ℕ} :
    α ∈ posEvenSupport f ↔ α ∈ f.support ∧ EvenExponent α ∧ 0 < f.coeff α := by
  rw [posEvenSupport, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The set `Γ(f)` of remaining support exponents (`f.support \ posEvenSupport f`). -/
noncomputable def negSupport [DecidableEq σ] (f : MvPolynomial σ ℝ) : Finset (σ →₀ ℕ) :=
  f.support \ posEvenSupport f

theorem mem_negSupport_iff [DecidableEq σ] {f : MvPolynomial σ ℝ} {β : σ →₀ ℕ} :
    β ∈ negSupport f ↔ β ∈ f.support ∧ ¬(EvenExponent β ∧ 0 < f.coeff β) := by
  rw [negSupport, Finset.mem_sdiff, mem_posEvenSupport_iff]; tauto

/-- The family `𝒞(β)` of circuit supports `T ⊆ posEvenSupport f` with `β` in their interior. -/
noncomputable def circuitFamilies (f : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    Finset (Finset (σ →₀ ℕ)) :=
  @Finset.filter _ (fun T ↦ IsCircuitSupport T β) (Classical.decPred _)
    (posEvenSupport f).powerset

theorem mem_circuitFamilies_iff {f : MvPolynomial σ ℝ} {β : σ →₀ ℕ} {T : Finset (σ →₀ ℕ)} :
    T ∈ circuitFamilies f β ↔ T ⊆ posEvenSupport f ∧ IsCircuitSupport T β := by
  rw [circuitFamilies, @Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]

/-- Every `T ∈ circuitFamilies f β` for `β ∈ negSupport f` is a proper circuit support (`β ∉ T`). -/
theorem isProperCircuitSupport_of_mem_circuitFamilies [DecidableEq σ] {f : MvPolynomial σ ℝ}
    {β : σ →₀ ℕ} (hβ : β ∈ negSupport f) {T : Finset (σ →₀ ℕ)} (hT : T ∈ circuitFamilies f β) :
    IsProperCircuitSupport T β := by
  rw [mem_circuitFamilies_iff] at hT
  exact ⟨hT.2, fun hmem ↦ (mem_negSupport_iff.mp hβ).2 (mem_posEvenSupport_iff.mp (hT.1 hmem)).2⟩

/-- Positive even-exponent monomials of `f` not belonging to any circuit in `circuitFamilies f β`
for any `β ∈ negSupport f`. -/
noncomputable def remainingPosEvenSupport [DecidableEq σ] (f : MvPolynomial σ ℝ) :
    Finset (σ →₀ ℕ) :=
  posEvenSupport f \ (negSupport f).biUnion fun β ↦ (circuitFamilies f β).biUnion id

theorem mem_remainingPosEvenSupport_iff [DecidableEq σ] {f : MvPolynomial σ ℝ} {α : σ →₀ ℕ} :
    α ∈ remainingPosEvenSupport f ↔
      α ∈ posEvenSupport f ∧ ∀ β ∈ negSupport f, ∀ T ∈ circuitFamilies f β, α ∉ T := by
  simp [remainingPosEvenSupport, Finset.mem_sdiff, Finset.mem_biUnion]

end SONCConeAndSupports

/-! ### Benchmark Witness: The Motzkin Circuit Polynomial -/

section BenchmarkWitness

/-- First trellis exponent `(4, 2)` of the Motzkin polynomial. -/
noncomputable def motzkinAlpha1 : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 2

theorem motzkinAlpha1_def : motzkinAlpha1 = Finsupp.single 0 4 + Finsupp.single 1 2 := rfl

/-- Second trellis exponent `(2, 4)` of the Motzkin polynomial. -/
noncomputable def motzkinAlpha2 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 4

theorem motzkinAlpha2_def : motzkinAlpha2 = Finsupp.single 0 2 + Finsupp.single 1 4 := rfl

/-- Interior exponent `(2, 2)` of the Motzkin polynomial. -/
noncomputable def motzkinBeta : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2

theorem motzkinBeta_def : motzkinBeta = Finsupp.single 0 2 + Finsupp.single 1 2 := rfl

/-- The interior exponent `(2, 2)` of the Motzkin polynomial is even. -/
theorem evenExponent_motzkinBeta : EvenExponent motzkinBeta := fun i ↦ by
  fin_cases i <;> simp [motzkinBeta, even_iff_two_dvd]

private lemma motzkin_pts_ne :
    motzkinAlpha1 ≠ motzkinAlpha2 ∧ motzkinAlpha1 ≠ 0 ∧ motzkinAlpha2 ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have := congrFun (congrArg DFunLike.coe h) 0 <;> simp [motzkinAlpha1, motzkinAlpha2] at this

private lemma motzkin_w1 :
    ∑ _α ∈ ({motzkinAlpha1, motzkinAlpha2, 0} : Finset (Fin 2 →₀ ℕ)), (1 : ℝ) / 3 = 1 := by
  have ⟨h12, h10, h20⟩ := motzkin_pts_ne
  rw [Finset.sum_insert (by simp [h12, h10]), Finset.sum_insert (by simp [h20]),
    Finset.sum_singleton]; norm_num

private lemma motzkin_wβ :
    ∑ α ∈ ({motzkinAlpha1, motzkinAlpha2, 0} : Finset (Fin 2 →₀ ℕ)),
      ((1 : ℝ) / 3) • expToReal α = expToReal motzkinBeta := by
  have ⟨h12, h10, h20⟩ := motzkin_pts_ne
  ext i; rw [Finset.sum_insert (by simp [h12, h10]), Finset.sum_insert (by simp [h20]),
    Finset.sum_singleton]; fin_cases i <;> simp [motzkinAlpha1, motzkinAlpha2, motzkinBeta] <;>
    norm_num

private lemma motzkin_isProperCircuitSupport :
    IsProperCircuitSupport {motzkinAlpha1, motzkinAlpha2, 0} motzkinBeta := by
  classical
  have ⟨h12, h10, h20⟩ := motzkin_pts_ne
  have hev : ∀ α ∈ ({motzkinAlpha1, motzkinAlpha2, 0} : Finset (Fin 2 →₀ ℕ)),
      EvenExponent α := fun α hα ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hα
    rcases hα with rfl | rfl | rfl <;> intro i <;> fin_cases i <;>
      simp [motzkinAlpha1, motzkinAlpha2, even_iff_two_dvd]
  have haff : AffineIndependent ℝ (fun α : ({motzkinAlpha1, motzkinAlpha2, 0} :
      Finset (Fin 2 →₀ ℕ)) ↦ expToReal α.1) := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨0, by simp⟩,
      Fintype.linearIndependent_iff]
    intro g hg x
    let S0 := {y : ({motzkinAlpha1, motzkinAlpha2, 0} : Finset (Fin 2 →₀ ℕ)) // y ≠ ⟨0, by simp⟩}
    let y₁ : S0 := ⟨⟨motzkinAlpha1, by simp⟩, fun h ↦ h10 (congrArg Subtype.val h)⟩
    let y₂ : S0 := ⟨⟨motzkinAlpha2, by simp⟩, fun h ↦ h20 (congrArg Subtype.val h)⟩
    have huniv : Finset.univ = ({y₁, y₂} : Finset S0) := by
      ext ⟨⟨a, ha⟩, hne⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl
      exacts [Or.inl (Subtype.ext (Subtype.ext rfl)), Or.inr (Subtype.ext (Subtype.ext rfl)),
        absurd (Subtype.ext rfl) hne]
    rw [huniv, Finset.sum_pair (fun h ↦ h12 (congrArg (·.1.1) h))] at hg
    have h0 := congrFun hg 0; have h1 := congrFun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply,
      expToReal_apply, Finsupp.coe_zero, Nat.cast_zero, sub_zero] at h0 h1
    have h1a : y₁.1.1 0 = 4 ∧ y₁.1.1 1 = 2 := by simp [y₁, motzkinAlpha1]
    have h2a : y₂.1.1 0 = 2 ∧ y₂.1.1 1 = 4 := by simp [y₂, motzkinAlpha2]
    rw [h1a.1, h2a.1] at h0; rw [h1a.2, h2a.2] at h1; norm_num at h0 h1
    rcases x with ⟨⟨a, ha⟩, hne⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl; exacts [by linarith, by linarith, absurd (Subtype.ext rfl) hne]
  refine ⟨⟨⟨hev, haff⟩, fun _ ↦ (1 : ℝ) / 3, fun _ _ ↦ by norm_num, motzkin_w1, motzkin_wβ⟩, ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun (congrArg DFunLike.coe h) 0; simp [motzkinBeta, motzkinAlpha1] at this
  · have := congrFun (congrArg DFunLike.coe h) 1; simp [motzkinBeta, motzkinAlpha2] at this
  · have := congrFun (congrArg DFunLike.coe h) 0; simp [motzkinBeta] at this

/-- The Motzkin circuit polynomial `x^4 y^2 + x^2 y^4 + 1 - 3 x^2 y^2` belongs to `soncCone (Fin 2)`
and is globally nonnegative on `Fin 2 → ℝ`. -/
theorem motzkin_mem_soncCone :
    circuitPoly (fun _ ↦ (1 : ℝ)) {motzkinAlpha1, motzkinAlpha2, 0} 3 motzkinBeta ∈
      soncCone (Fin 2) := by
  classical
  have ⟨h12, h10, h20⟩ := motzkin_pts_ne
  have hnum :
      circuitNumber (fun _ ↦ (1 : ℝ)) {motzkinAlpha1, motzkinAlpha2, 0} motzkinBeta = 3 := by
    rw [circuitNumber, Finset.prod_congr rfl fun α hα ↦ by
        rw [(motzkin_isProperCircuitSupport.1.eq_circuitWeights_of_affineCombination
          motzkin_w1 motzkin_wβ hα).symm],
      Finset.prod_insert (by simp [h12, h10]), Finset.prod_insert (by simp [h20]),
      Finset.prod_singleton]
    norm_num; rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; norm_num
  refine subset_soncCone (isNonnegCircuit_circuitPoly motzkin_isProperCircuitSupport.1
    (fun _ _ ↦ one_pos) (by rw [hnum]; split_ifs <;> norm_num))

/-- Global nonnegativity of the Motzkin polynomial on `Fin 2 → ℝ`. -/
theorem motzkin_nonneg (x : Fin 2 → ℝ) :
    0 ≤ eval x (circuitPoly (fun _ ↦ (1 : ℝ)) {motzkinAlpha1, motzkinAlpha2, 0} 3 motzkinBeta) :=
  soncCone_eval_nonneg motzkin_mem_soncCone x

end BenchmarkWitness

end Optimization.SONC
