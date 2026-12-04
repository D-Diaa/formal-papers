module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.GeneratingSeries
public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.TutteRecurrence
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Univariate Formal Power-Series Evaluation and Marked-Map Series Operators

This module provides the univariate formal power-series machinery needed to convert the
combinatorial multi-marked Tutte recurrence `PaperLib.RootedMap.markedMapCount_succ` into
algebraic functional equations over arbitrary commutative `ℚ`-algebras `A⟦X⟧`:

* `PaperLib.RootedMap.evalAtX`: formal evaluation `∑_{n ≥ 0} c n * x ^ n` for any `x : A⟦X⟧`
  with `PowerSeries.constantCoeff x = 0`, together with additivity, linearity, shifting, and
  Cauchy-product multiplicativity.
* `PaperLib.RootedMap.substEval`: the substitution ring homomorphism `A⟦X⟧ →+* A⟦X⟧` induced by
  `evalAtX`, proved injective whenever `constantCoeff x = 0` and `IsUnit (coeff 1 x)`.
* `PaperLib.RootedMap.evalPoly`: the polynomial-coefficient evaluation ring homomorphism
  `(Polynomial R)⟦X⟧ →+* A⟦X⟧`, commuting with `PowerSeries.posSqrt` and `evalAtX`.
* `PaperLib.RootedMap.coeffDeriv`: coefficientwise lifting of a derivation `d : A →+ A` to
  `A⟦X⟧`.
* `PaperLib.RootedMap.mapSeries1`, `PaperLib.RootedMap.mapSeries2`,
  `PaperLib.RootedMap.mapSeries3`, `PaperLib.RootedMap.splitSeries`,
  `PaperLib.RootedMap.eulerSeries`: multi-marked rooted map series and the cleared-denominator
  marked face-split identity `PaperLib.RootedMap.sq_sub_mul_splitSeries`.

## References

* W. T. Tutte, "A Census of Planar Maps," *Canad. J. Math.* **15** (1963), 249–271,
  DOI: `10.4153/cjm-1963-029-x`.
* D. Arquès, "Relations fonctionnelles et dénombrement des cartes pointées sur le tore,"
  *J. Combin. Theory Ser. B* **43** (1987), no. 3, 253–274, DOI: `10.1016/0095-8956(87)90002-5`.
* E. A. Bender and E. R. Canfield, "The number of rooted maps on an orientable surface,"
  *J. Combin. Theory Ser. B* **53** (1991), no. 2, 293–299.
-/

public section

namespace PaperLib.RootedMap

open Finset
open scoped PowerSeries

/-! ### 1. Univariate Power-Series Evaluation `evalAtX`, `substEval`, and `evalPoly` -/

section EvalAtX

variable {A : Type*} [CommRing A]

/-- If `constantCoeff x = 0`, then `coeff N (x ^ n) = 0` for all `N < n`. -/
theorem coeff_pow_eq_zero_of_lt {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) :
    ∀ {n N : ℕ}, N < n → PowerSeries.coeff N (x ^ n) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, N, h => by
    rw [pow_succ', PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.1 0 with h0 | hpos
    · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hx, zero_mul]
    · have hlt : p.2 < n := by omega
      rw [coeff_pow_eq_zero_of_lt hx hlt, mul_zero]

/-- If `constantCoeff x = 0`, then `coeff N (c * x ^ n) = 0` for all `N < n`. -/
theorem coeff_mul_pow_eq_zero_of_lt {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0)
    {n N : ℕ} (h : N < n) (c : A⟦X⟧) : PowerSeries.coeff N (c * x ^ n) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp_sum : p.1 + p.2 = N := Finset.mem_antidiagonal.mp hp
  rw [coeff_pow_eq_zero_of_lt hx (by omega : p.2 < n), mul_zero]

/-- If `constantCoeff x = 0`, then `coeff N (x ^ N) = (coeff 1 x) ^ N`. -/
theorem coeff_pow_self {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) :
    ∀ N : ℕ, PowerSeries.coeff N (x ^ N) = (PowerSeries.coeff 1 x) ^ N
  | 0 => by simp
  | N + 1 => by
    rw [pow_succ', pow_succ', PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (1, N)]
    · rw [coeff_pow_self hx N]
    · intro p hp hne
      have hp_sum : p.1 + p.2 = N + 1 := Finset.mem_antidiagonal.mp hp
      rcases eq_or_ne p.1 0 with h0 | hpos
      · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff_apply, hx, zero_mul]
      · have hgt : 1 < p.1 := by
          have : p.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by omega))
          omega
        rw [coeff_pow_eq_zero_of_lt hx (by omega : p.2 < N), mul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h

/-- Formal power series `∑_{n ≥ 0} c n * x ^ n` in `A⟦X⟧` (valid when `constantCoeff x = 0`). -/
noncomputable def evalAtX (x : A⟦X⟧) (c : ℕ → A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun N ↦ ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (c n * x ^ n)

theorem coeff_evalAtX (x : A⟦X⟧) (c : ℕ → A⟦X⟧) (N : ℕ) :
    PowerSeries.coeff N (evalAtX x c) =
      ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (c n * x ^ n) :=
  PowerSeries.coeff_mk N _

theorem coeff_evalAtX_of_le {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0)
    (c : ℕ → A⟦X⟧) {N M : ℕ} (hNM : N ≤ M) :
    PowerSeries.coeff N (evalAtX x c) =
      ∑ n ∈ Finset.range (M + 1), PowerSeries.coeff N (c n * x ^ n) := by
  rw [coeff_evalAtX]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNM)) fun n _ hn ↦ ?_
  have hlt : N < n := by simp only [Finset.mem_range] at hn; omega
  exact coeff_mul_pow_eq_zero_of_lt hx hlt (c n)

theorem evalAtX_congr (x : A⟦X⟧) {c₁ c₂ : ℕ → A⟦X⟧} (h : ∀ n, c₁ n = c₂ n) :
    evalAtX x c₁ = evalAtX x c₂ := by
  ext N; simp [coeff_evalAtX, h]

theorem evalAtX_zero (x : A⟦X⟧) : evalAtX x (fun _ ↦ (0 : A⟦X⟧)) = 0 := by
  ext N; simp [coeff_evalAtX]

theorem evalAtX_add (x : A⟦X⟧) (c₁ c₂ : ℕ → A⟦X⟧) :
    evalAtX x (fun n ↦ c₁ n + c₂ n) = evalAtX x c₁ + evalAtX x c₂ := by
  ext N
  simp only [coeff_evalAtX, map_add, add_mul, Finset.sum_add_distrib]

theorem evalAtX_sub (x : A⟦X⟧) (c₁ c₂ : ℕ → A⟦X⟧) :
    evalAtX x (fun n ↦ c₁ n - c₂ n) = evalAtX x c₁ - evalAtX x c₂ := by
  ext N
  simp only [coeff_evalAtX, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem evalAtX_sum {ι : Type*} (s : Finset ι) (x : A⟦X⟧) (c : ι → ℕ → A⟦X⟧) :
    evalAtX x (fun n ↦ ∑ i ∈ s, c i n) = ∑ i ∈ s, evalAtX x (c i) := by
  ext N
  simp only [coeff_evalAtX, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem evalAtX_mul_left {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0)
    (a : A⟦X⟧) (c : ℕ → A⟦X⟧) :
    evalAtX x (fun n ↦ a * c n) = a * evalAtX x c := by
  ext N
  rw [coeff_evalAtX, PowerSeries.coeff_mul]
  calc
    ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (a * c n * x ^ n)
      = ∑ n ∈ Finset.range (N + 1), ∑ p ∈ Finset.antidiagonal N,
          PowerSeries.coeff p.1 a * PowerSeries.coeff p.2 (c n * x ^ n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_assoc, PowerSeries.coeff_mul]
    _ = ∑ p ∈ Finset.antidiagonal N, ∑ n ∈ Finset.range (N + 1),
          PowerSeries.coeff p.1 a * PowerSeries.coeff p.2 (c n * x ^ n) := Finset.sum_comm
    _ = ∑ p ∈ Finset.antidiagonal N,
          PowerSeries.coeff p.1 a * PowerSeries.coeff p.2 (evalAtX x c) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hle : p.2 ≤ N := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [← Finset.mul_sum, coeff_evalAtX_of_le hx c hle]

theorem evalAtX_shift {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (c : ℕ → A⟦X⟧) :
    evalAtX x c = c 0 + x * evalAtX x (fun n ↦ c (n + 1)) := by
  rw [← evalAtX_mul_left hx]
  ext N
  simp only [coeff_evalAtX, map_add]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one, add_comm]
  congr 1
  rw [Finset.sum_range_succ]
  have hlast : PowerSeries.coeff N (x * c (N + 1) * x ^ N) = 0 := by
    rw [show x * c (N + 1) * x ^ N = c (N + 1) * x ^ (N + 1) by rw [pow_succ]; ring]
    exact coeff_mul_pow_eq_zero_of_lt hx (Nat.lt_succ_self N) _
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [pow_succ]; ring_nf

theorem evalAtX_cauchy {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0)
    (c₁ c₂ : ℕ → A⟦X⟧) :
    evalAtX x (fun n ↦ ∑ n₁ ∈ Finset.range (n + 1), c₁ n₁ * c₂ (n - n₁)) =
      evalAtX x c₁ * evalAtX x c₂ := by
  ext N
  rw [coeff_evalAtX, PowerSeries.coeff_mul]
  have hRHS :
      ∑ p ∈ Finset.antidiagonal N,
          PowerSeries.coeff p.1 (evalAtX x c₁) * PowerSeries.coeff p.2 (evalAtX x c₂) =
        ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
          PowerSeries.coeff N ((c₁ n₁ * c₂ n₂) * x ^ (n₁ + n₂)) := by
    calc
      ∑ p ∈ Finset.antidiagonal N,
          PowerSeries.coeff p.1 (evalAtX x c₁) * PowerSeries.coeff p.2 (evalAtX x c₂)
        = ∑ p ∈ Finset.antidiagonal N,
            (∑ n₁ ∈ Finset.range (N + 1), PowerSeries.coeff p.1 (c₁ n₁ * x ^ n₁)) *
            (∑ n₂ ∈ Finset.range (N + 1), PowerSeries.coeff p.2 (c₂ n₂ * x ^ n₂)) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hsum := Finset.mem_antidiagonal.mp hp
          rw [coeff_evalAtX_of_le hx c₁ (M := N) (by omega),
            coeff_evalAtX_of_le hx c₂ (M := N) (by omega)]
      _ = ∑ p ∈ Finset.antidiagonal N,
            ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
              PowerSeries.coeff p.1 (c₁ n₁ * x ^ n₁) *
                PowerSeries.coeff p.2 (c₂ n₂ * x ^ n₂) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
            ∑ p ∈ Finset.antidiagonal N,
              PowerSeries.coeff p.1 (c₁ n₁ * x ^ n₁) *
                PowerSeries.coeff p.2 (c₂ n₂ * x ^ n₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_comm
      _ = ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
            PowerSeries.coeff N ((c₁ n₁ * c₂ n₂) * x ^ (n₁ + n₂)) := by
          refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
          rw [← PowerSeries.coeff_mul]
          congr 1
          rw [pow_add]
          ring
  rw [hRHS]
  calc
    ∑ n ∈ Finset.range (N + 1),
        PowerSeries.coeff N ((∑ n₁ ∈ Finset.range (n + 1), c₁ n₁ * c₂ (n - n₁)) * x ^ n)
      = ∑ n ∈ Finset.range (N + 1), ∑ n₁ ∈ Finset.range (n + 1),
          PowerSeries.coeff N (c₁ n₁ * c₂ (n - n₁) * x ^ n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul, map_sum]
    _ = ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1 - n₁),
          PowerSeries.coeff N (c₁ n₁ * c₂ n₂ * x ^ (n₁ + n₂)) := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij
          (fun p _ ↦ (⟨p.2, p.1 - p.2⟩ : (_ : ℕ) × ℕ)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
          have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
          have hsub : p₁.1 - p₁.2 = p₂.1 - p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          exact Sigma.ext (by omega) (by rw [h2])
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_range] at hq
          refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · exact Sigma.ext rfl (by simp)
        · intro p hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          have hp_eq : p.2 + (p.1 - p.2) = p.1 := by omega
          rw [hp_eq]
    _ = ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1),
          PowerSeries.coeff N (c₁ n₁ * c₂ n₂ * x ^ (n₁ + n₂)) := by
        refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun n₂ _ hn₂ ↦ ?_
        simp only [Finset.mem_range] at hn₂
        exact coeff_mul_pow_eq_zero_of_lt hx (by omega) _

theorem constantCoeff_evalAtX (x : A⟦X⟧) (c : ℕ → A⟦X⟧) :
    PowerSeries.constantCoeff (evalAtX x c) = PowerSeries.constantCoeff (c 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_evalAtX]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Substitution ring homomorphism `f ↦ f(x)` on `A⟦X⟧` via `evalAtX` when `constantCoeff x = 0`. -/
noncomputable def substEval (x : A⟦X⟧) (hx : PowerSeries.constantCoeff x = 0) : A⟦X⟧ →+* A⟦X⟧ where
  toFun f := evalAtX x (fun n ↦ PowerSeries.C (PowerSeries.coeff n f))
  map_one' := by
    ext N
    rw [coeff_evalAtX, Finset.sum_eq_single 0]
    · simp
    · intro n _ hn; simp [PowerSeries.coeff_one, hn]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  map_mul' f g := by
    rw [← evalAtX_cauchy hx]
    refine evalAtX_congr x fun n ↦ ?_
    rw [PowerSeries.coeff_mul, map_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.C (PowerSeries.coeff i f * PowerSeries.coeff j g))]
    refine Finset.sum_congr rfl fun i _ ↦ map_mul _ _ _
  map_zero' := by
    ext N; simp [coeff_evalAtX]
  map_add' f g := by
    rw [← evalAtX_add]
    refine evalAtX_congr x fun n ↦ ?_
    rw [map_add, map_add]

theorem substEval_apply {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (f : A⟦X⟧) :
    substEval x hx f = evalAtX x (fun n ↦ PowerSeries.C (PowerSeries.coeff n f)) := by
  rfl

theorem substEval_C {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (a : A) :
    substEval x hx (PowerSeries.C a) = PowerSeries.C a := by
  ext N
  rw [substEval_apply, coeff_evalAtX, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [PowerSeries.coeff_C, hn]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h

theorem substEval_X {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) :
    substEval x hx PowerSeries.X = x := by
  ext N
  rw [substEval_apply, coeff_evalAtX]
  rcases N with _ | N
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hx]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn; simp [PowerSeries.coeff_X, hn]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem constantCoeff_substEval {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (f : A⟦X⟧) :
    PowerSeries.constantCoeff (substEval x hx f) = PowerSeries.constantCoeff f := by
  rw [substEval_apply, constantCoeff_evalAtX]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `substEval x hx` is injective whenever `constantCoeff x = 0` and `coeff 1 x` is a unit. -/
theorem substEval_injective {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0)
    (hu : IsUnit (PowerSeries.coeff 1 x)) : Function.Injective (substEval x hx) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    have hN : PowerSeries.coeff N (substEval x hx f) = 0 := by rw [hf]; simp
    rw [substEval_apply, coeff_evalAtX, Finset.sum_eq_single N] at hN
    · rw [PowerSeries.coeff_C_mul, coeff_pow_self hx N] at hN
      have h0 := (hu.pow N).mul_left_eq_zero.mp hN
      simpa using h0
    · intro n hn hne
      have hlt : n < N := by simp only [Finset.mem_range] at hn; omega
      have hzn : PowerSeries.coeff n f = 0 := by simpa using ih n hlt
      simp [hzn]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

/-- Evaluation ring homomorphism `(Polynomial R)⟦X⟧ →+* A⟦X⟧` sending `C (Polynomial.C r) ↦ e r`,
`C Polynomial.X ↦ y`, and `X ↦ X`. -/
noncomputable def evalPoly {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) :
    (Polynomial R)⟦X⟧ →+* A⟦X⟧ where
  toFun f := evalAtX PowerSeries.X (fun n ↦ Polynomial.eval₂ e y (PowerSeries.coeff n f))
  map_one' := by
    ext N
    rw [coeff_evalAtX, Finset.sum_eq_single 0]
    · simp
    · intro n _ hn; simp [PowerSeries.coeff_one, hn]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h
  map_mul' f g := by
    rw [← evalAtX_cauchy (PowerSeries.constantCoeff_X (R := A))]
    refine evalAtX_congr PowerSeries.X fun n ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j g)]
    change Polynomial.eval₂RingHom e y _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_mul (Polynomial.eval₂RingHom e y) _ _
  map_zero' := by
    ext N; simp [coeff_evalAtX]
  map_add' f g := by
    rw [← evalAtX_add]
    refine evalAtX_congr PowerSeries.X fun n ↦ ?_
    rw [map_add, Polynomial.eval₂_add]

theorem evalPoly_C {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) (p : Polynomial R) :
    evalPoly e y (PowerSeries.C p) = Polynomial.eval₂ e y p := by
  ext N
  change PowerSeries.coeff N (evalAtX PowerSeries.X _) = _
  rw [coeff_evalAtX, Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [PowerSeries.coeff_C, hn]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h

theorem evalPoly_C_X {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) :
    evalPoly e y (PowerSeries.C Polynomial.X) = y := by
  rw [evalPoly_C, Polynomial.eval₂_X]

theorem evalPoly_C_C {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) (r : R) :
    evalPoly e y (PowerSeries.C (Polynomial.C r)) = e r := by
  rw [evalPoly_C, Polynomial.eval₂_C]

theorem evalPoly_X {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧) :
    evalPoly e y PowerSeries.X = PowerSeries.X := by
  ext N
  change PowerSeries.coeff N (evalAtX PowerSeries.X _) = _
  rw [coeff_evalAtX]
  rcases N with _ | N
  · simp
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro n _ hn; simp [PowerSeries.coeff_X, hn]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem constantCoeff_evalPoly {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧)
    (f : (Polynomial R)⟦X⟧) :
    PowerSeries.constantCoeff (evalPoly e y f) =
      PowerSeries.constantCoeff (Polynomial.eval₂ e y (PowerSeries.constantCoeff f)) := by
  change PowerSeries.constantCoeff (evalAtX PowerSeries.X _) = _
  rw [constantCoeff_evalAtX]
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem evalPoly_posSqrt {R : Type*} [CommRing R] [Invertible (2 : Polynomial R)]
    [Invertible (2 : A)] (e : R →+* A⟦X⟧) (y : A⟦X⟧) {f : (Polynomial R)⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 1) :
    evalPoly e y (PowerSeries.posSqrt f) = PowerSeries.posSqrt (evalPoly e y f) := by
  refine PowerSeries.eq_posSqrt_of_sq_eq ?_ ?_
  · rw [constantCoeff_evalPoly, PowerSeries.constantCoeff_posSqrt, Polynomial.eval₂_one, map_one]
  · rw [← map_pow, PowerSeries.posSqrt_sq hf]

theorem evalPoly_evalAtX {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧)
    {xR : (Polynomial R)⟦X⟧} (hxR : PowerSeries.constantCoeff xR = 0)
    (c : ℕ → (Polynomial R)⟦X⟧) :
    evalPoly e y (evalAtX xR c) =
      evalAtX (evalPoly e y xR) (fun n ↦ evalPoly e y (c n)) := by
  ext N
  change PowerSeries.coeff N (evalAtX PowerSeries.X _) = _
  rw [coeff_evalAtX, coeff_evalAtX]
  calc
    ∑ m ∈ Finset.range (N + 1),
        PowerSeries.coeff N
          (Polynomial.eval₂ e y (PowerSeries.coeff m (evalAtX xR c)) * PowerSeries.X ^ m)
      = ∑ m ∈ Finset.range (N + 1),
          PowerSeries.coeff N
            ((∑ n ∈ Finset.range (N + 1),
                Polynomial.eval₂ e y (PowerSeries.coeff m (c n * xR ^ n))) *
              PowerSeries.X ^ m) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hle : m ≤ N := by simp only [Finset.mem_range] at hm; omega
        rw [coeff_evalAtX_of_le hxR c hle]
        change PowerSeries.coeff N (Polynomial.eval₂RingHom e y _ * _) = _
        rw [map_sum]
        rfl
    _ = ∑ n ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (N + 1),
          PowerSeries.coeff N
            (Polynomial.eval₂ e y (PowerSeries.coeff m (c n * xR ^ n)) *
              PowerSeries.X ^ m) := by
        conv_lhs =>
          arg 2; ext m
          rw [Finset.sum_mul, map_sum]
        exact Finset.sum_comm
    _ = ∑ n ∈ Finset.range (N + 1),
          PowerSeries.coeff N (evalPoly e y (c n) * (evalPoly e y xR) ^ n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← map_pow, ← map_mul]
        change _ = PowerSeries.coeff N (evalAtX PowerSeries.X _)
        rw [coeff_evalAtX]

/-- Coefficientwise lifting of an additive derivation `d : A →+ A` to `A⟦X⟧`. -/
noncomputable def coeffDeriv (d : A →+ A) (f : A⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun N ↦ d (PowerSeries.coeff N f)

theorem coeff_coeffDeriv (d : A →+ A) (f : A⟦X⟧) (N : ℕ) :
    PowerSeries.coeff N (coeffDeriv d f) = d (PowerSeries.coeff N f) :=
  PowerSeries.coeff_mk N _

theorem coeffDeriv_zero (d : A →+ A) : coeffDeriv d 0 = 0 := by
  ext N; simp [coeff_coeffDeriv]

theorem coeffDeriv_add (d : A →+ A) (f g : A⟦X⟧) :
    coeffDeriv d (f + g) = coeffDeriv d f + coeffDeriv d g := by
  ext N; simp [coeff_coeffDeriv]

theorem coeffDeriv_sub (d : A →+ A) (f g : A⟦X⟧) :
    coeffDeriv d (f - g) = coeffDeriv d f - coeffDeriv d g := by
  ext N; simp [coeff_coeffDeriv]

theorem coeffDeriv_sum {ι : Type*} (s : Finset ι) (d : A →+ A) (f : ι → A⟦X⟧) :
    coeffDeriv d (∑ i ∈ s, f i) = ∑ i ∈ s, coeffDeriv d (f i) := by
  ext N; simp [coeff_coeffDeriv]

theorem coeffDeriv_C (d : A →+ A) (a : A) :
    coeffDeriv d (PowerSeries.C a) = PowerSeries.C (d a) := by
  ext N
  rw [coeff_coeffDeriv]
  rcases N with _ | N <;> simp [PowerSeries.coeff_C]

theorem coeffDeriv_mul (d : A →+ A) (hd : ∀ a b, d (a * b) = a * d b + d a * b)
    (f g : A⟦X⟧) :
    coeffDeriv d (f * g) = f * coeffDeriv d g + coeffDeriv d f * g := by
  ext N
  simp only [coeff_coeffDeriv, map_add, PowerSeries.coeff_mul, map_sum, hd, Finset.sum_add_distrib]

theorem coeffDeriv_one (d : A →+ A) (hd : ∀ a b, d (a * b) = a * d b + d a * b) :
    coeffDeriv d 1 = 0 := by
  have h := coeffDeriv_mul d hd 1 1
  simp only [mul_one, one_mul] at h
  have h0 : coeffDeriv d 1 + coeffDeriv d 1 - coeffDeriv d 1 = coeffDeriv d 1 - coeffDeriv d 1 :=
    congrArg (· - coeffDeriv d 1) h.symm
  simpa using h0

theorem coeffDeriv_X (d : A →+ A) (hd : ∀ a b, d (a * b) = a * d b + d a * b) :
    coeffDeriv d PowerSeries.X = 0 := by
  have hd1 : d 1 = 0 := by
    have h1 := congrArg (PowerSeries.coeff 0) (coeffDeriv_one d hd)
    simpa [coeff_coeffDeriv] using h1
  ext N
  rw [coeff_coeffDeriv]
  rcases eq_or_ne N 1 with rfl | hne
  · simp [PowerSeries.coeff_X, hd1]
  · simp [PowerSeries.coeff_X, hne]

theorem coeffDeriv_pow (d : A →+ A) (hd : ∀ a b, d (a * b) = a * d b + d a * b)
    (f : A⟦X⟧) : ∀ k : ℕ, coeffDeriv d (f ^ k) = (k : A⟦X⟧) * f ^ (k - 1) * coeffDeriv d f
  | 0 => by simp [coeffDeriv_one d hd]
  | k + 1 => by
    rw [pow_succ, coeffDeriv_mul d hd, coeffDeriv_pow d hd f k]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ f k]
      ring

theorem coeffDeriv_evalAtX (d : A →+ A) (hd : ∀ a b, d (a * b) = a * d b + d a * b)
    {x : A⟦X⟧} (hdx : coeffDeriv d x = 0) (c : ℕ → A⟦X⟧) :
    coeffDeriv d (evalAtX x c) = evalAtX x (fun n ↦ coeffDeriv d (c n)) := by
  ext N
  simp only [coeff_coeffDeriv, coeff_evalAtX, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← coeff_coeffDeriv d (c n * x ^ n) N, coeffDeriv_mul d hd, coeffDeriv_pow d hd x n, hdx,
    mul_zero, mul_zero, zero_add]

/-- Marked face-split polynomial kernel `∑_{k=1}^{m+1} k y₀^{m+2-k} y₁^k`. -/
@[expose] noncomputable def splitKernel (m : ℕ) (y₀ y₁ : A⟦X⟧) : A⟦X⟧ :=
  ∑ k ∈ Finset.Icc 1 (m + 1), (k : A⟦X⟧) * y₀ ^ (m + 2 - k) * y₁ ^ k

theorem splitKernel_def (m : ℕ) (y₀ y₁ : A⟦X⟧) :
    splitKernel m y₀ y₁ =
      ∑ k ∈ Finset.Icc 1 (m + 1), (k : A⟦X⟧) * y₀ ^ (m + 2 - k) * y₁ ^ k := rfl

/-- Exact polynomial identity for `splitKernel` without division:
`(y₀ - y₁)^2 * splitKernel m y₀ y₁` equals
`y₀ * y₁ * (y₀^(m+2) - (2*y₀ - y₁)*y₁^(m+1) - (y₀ - y₁)*m*y₁^(m+1))`. -/
theorem sq_sub_mul_splitKernel (m : ℕ) (y₀ y₁ : A⟦X⟧) :
    (y₀ - y₁) ^ 2 * splitKernel m y₀ y₁ =
      y₀ * y₁ *
        (y₀ ^ 2 * y₀ ^ m - (2 * y₀ - y₁) * y₁ * y₁ ^ m -
          (y₀ - y₁) * y₁ * ((m : A⟦X⟧) * y₁ ^ m)) := by
  induction m with
  | zero =>
    simp only [splitKernel, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      one_mul, Nat.reduceSub, pow_one, pow_zero, Nat.cast_zero, zero_mul]
    ring
  | succ m ih =>
    have hsplit : splitKernel (m + 1) y₀ y₁ =
        y₀ * splitKernel m y₀ y₁ + ((m + 2 : ℕ) : A⟦X⟧) * y₀ * y₁ ^ (m + 2) := by
      unfold splitKernel
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have htail :
          ∑ k ∈ Finset.Icc 1 (m + 1), (k : A⟦X⟧) * y₀ ^ (m + 3 - k) * y₁ ^ k =
            y₀ * ∑ k ∈ Finset.Icc 1 (m + 1), (k : A⟦X⟧) * y₀ ^ (m + 2 - k) * y₁ ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
        have hexp : m + 3 - k = (m + 2 - k) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [htail, add_comm]
      have hsub : m + 1 + 2 - (m + 2) = 1 := by omega
      simp only [hsub, pow_one]
    rw [hsplit, mul_add, show (y₀ - y₁) ^ 2 * (y₀ * splitKernel m y₀ y₁) =
      y₀ * ((y₀ - y₁) ^ 2 * splitKernel m y₀ y₁) by ring, ih]
    push_cast
    rw [pow_succ y₀ m, pow_succ y₁ m, pow_succ y₁ (m + 1), pow_succ y₁ m]
    ring

/-- Marked face-split series operator for a family of coefficients `c : ℕ → ℕ → A⟦X⟧`. -/
@[expose] noncomputable def splitSeries (c : ℕ → ℕ → A⟦X⟧) (x y₀ y₁ : A⟦X⟧) : A⟦X⟧ :=
  evalAtX x (fun n ↦ ∑ m ∈ Finset.range (2 * n + 1), c n m * splitKernel m y₀ y₁)

/-- Euler `y * d/dy` operator on a series `evalAtX x (fun n ↦ ∑ m ≤ 2*n, c n m * y ^ m)`. -/
@[expose] noncomputable def eulerSeries (c : ℕ → ℕ → A⟦X⟧) (x y : A⟦X⟧) : A⟦X⟧ :=
  evalAtX x (fun n ↦ ∑ m ∈ Finset.range (2 * n + 1), c n m * ((m : A⟦X⟧) * y ^ m))

theorem eulerSeries_def (c : ℕ → ℕ → A⟦X⟧) (x y : A⟦X⟧) :
    eulerSeries c x y =
      evalAtX x (fun n ↦ ∑ m ∈ Finset.range (2 * n + 1), c n m * ((m : A⟦X⟧) * y ^ m)) := rfl

/-- Cleared-denominator identity expressing `(y₀ - y₁) ^ 2 * splitSeries c x y₀ y₁` in terms of
`evalAtX x (fun n ↦ ∑ m, c n m * y ^ m)` and `eulerSeries c x y₁`. -/
theorem sq_sub_mul_splitSeries (c : ℕ → ℕ → A⟦X⟧) {x : A⟦X⟧}
    (hx : PowerSeries.constantCoeff x = 0) (y₀ y₁ : A⟦X⟧) :
    (y₀ - y₁) ^ 2 * splitSeries c x y₀ y₁ =
      y₀ * y₁ *
        (y₀ ^ 2 * evalAtX x (fun n ↦ ∑ m ∈ Finset.range (2 * n + 1), c n m * y₀ ^ m) -
          (2 * y₀ - y₁) * y₁ *
            evalAtX x (fun n ↦ ∑ m ∈ Finset.range (2 * n + 1), c n m * y₁ ^ m) -
          (y₀ - y₁) * y₁ * eulerSeries c x y₁) := by
  unfold splitSeries eulerSeries
  rw [← evalAtX_mul_left hx, ← evalAtX_mul_left hx, ← evalAtX_mul_left hx,
    ← evalAtX_mul_left hx, ← evalAtX_sub, ← evalAtX_sub, ← evalAtX_mul_left hx]
  refine evalAtX_congr x fun n ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hk := sq_sub_mul_splitKernel m y₀ y₁
  calc
    (y₀ - y₁) ^ 2 * (c n m * splitKernel m y₀ y₁)
      = c n m * ((y₀ - y₁) ^ 2 * splitKernel m y₀ y₁) := by ring
    _ = c n m * (y₀ * y₁ *
          (y₀ ^ 2 * y₀ ^ m - (2 * y₀ - y₁) * y₁ * y₁ ^ m -
            (y₀ - y₁) * y₁ * ((m : A⟦X⟧) * y₁ ^ m))) := by rw [hk]
    _ = y₀ * y₁ *
          (y₀ ^ 2 * (c n m * y₀ ^ m) - (2 * y₀ - y₁) * y₁ * (c n m * y₁ ^ m) -
            (y₀ - y₁) * y₁ * (c n m * ((m : A⟦X⟧) * y₁ ^ m))) := by ring

/-- When `d` is a derivation annihilating `x` and `c n m`, with `coeffDeriv d y = 1`,
`eulerSeries c x y = y * coeffDeriv d (evalAtX x (fun n ↦ ∑ m, c n m * y ^ m))`. -/
theorem eulerSeries_eq_mul_coeffDeriv (d : A →+ A)
    (hd : ∀ a b, d (a * b) = a * d b + d a * b)
    (c : ℕ → ℕ → A⟦X⟧) (hdc : ∀ n m, coeffDeriv d (c n m) = 0)
    {x : A⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) (hdx : coeffDeriv d x = 0)
    {y : A⟦X⟧} (hdy : coeffDeriv d y = 1) :
    eulerSeries c x y =
      y * coeffDeriv d (evalAtX x (fun n ↦ ∑ m ∈ Finset.range (2 * n + 1), c n m * y ^ m)) := by
  unfold eulerSeries
  rw [coeffDeriv_evalAtX d hd hdx, ← evalAtX_mul_left hx]
  refine evalAtX_congr x fun n ↦ ?_
  rw [coeffDeriv_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeffDeriv_mul d hd, hdc n m, zero_mul, add_zero, coeffDeriv_pow d hd y m, hdy, mul_one]
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    ring

theorem evalPoly_splitKernel {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧)
    (m : ℕ) (y₀ y₁ : (Polynomial R)⟦X⟧) :
    evalPoly e y (splitKernel m y₀ y₁) = splitKernel m (evalPoly e y y₀) (evalPoly e y y₁) := by
  simp [splitKernel, map_sum, map_mul, map_pow]

theorem evalPoly_splitSeries {R : Type*} [CommRing R] (e : R →+* A⟦X⟧) (y : A⟦X⟧)
    (c : ℕ → ℕ → (Polynomial R)⟦X⟧) {xR : (Polynomial R)⟦X⟧}
    (hxR : PowerSeries.constantCoeff xR = 0) (y₀ y₁ : (Polynomial R)⟦X⟧) :
    evalPoly e y (splitSeries c xR y₀ y₁) =
      splitSeries (fun n m ↦ evalPoly e y (c n m)) (evalPoly e y xR)
        (evalPoly e y y₀) (evalPoly e y y₁) := by
  unfold splitSeries
  rw [evalPoly_evalAtX e y hxR]
  refine evalAtX_congr _ fun n ↦ ?_
  simp only [map_sum, map_mul, evalPoly_splitKernel]

end EvalAtX

/-! ### 2. Index-Renaming and Disjoint-Face Vanishing for `markedMapCount` -/

section MarkedMapExtras

/-- If `j ∈ S` and `d₀ + ds j > 2 * n`, then `markedMapCount g n S d₀ ds = 0` because the root face
and the `j`-marked face are disjoint subsets of the `2 * n` darts. -/
theorem markedMapCount_eq_zero_of_add_gt (g n : ℕ) {S : Finset ℕ} {j : ℕ} (hj : j ∈ S)
    {d₀ : ℕ} {ds : ℕ → ℕ} (h : 2 * n < d₀ + ds j) :
    markedMapCount g n S d₀ ds = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [markedMapCount_zero]
    simp [Finset.ne_empty_of_mem hj]
  · have hpos := Nat.pos_of_ne_zero hn
    rw [markedMapCount_of_pos g hpos]
    have _ : IsEmpty (LabeledMarkedMap g n hpos S d₀ ds) := ⟨fun ⟨σ, m, _, hd₀, hne, _, hds⟩ ↦ by
      classical
      let M := dartRibbonGraph n σ
      let f₀ : Finset M.D := Finset.univ.filter (fun x ↦ M.faceOf x = M.faceOf ⟨0, by omega⟩)
      let f₁ : Finset M.D := Finset.univ.filter (fun x ↦ M.faceOf x = M.faceOf (m ⟨j, hj⟩))
      have hdisj : Disjoint f₀ f₁ := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        have h0 := (Finset.mem_filter.mp hx0).2
        have h1 := (Finset.mem_filter.mp hx1).2
        exact hne ⟨j, hj⟩ (h1.symm.trans h0)
      have hc0 : f₀.card = d₀ := by
        have hcard := Fintype.card_congr (M.faceCycleEquiv ⟨0, by omega⟩)
        rw [Fintype.card_fin] at hcard
        have hsub : Fintype.card {x : M.D // M.faceOf x = M.faceOf ⟨0, by omega⟩} = f₀.card :=
          Fintype.card_subtype _
        have hd0' : M.faceDegree (M.faceOf ⟨0, by omega⟩) = d₀ := hd₀
        omega
      have hc1 : f₁.card = ds j := by
        have hcard := Fintype.card_congr (M.faceCycleEquiv (m ⟨j, hj⟩))
        rw [Fintype.card_fin] at hcard
        have hdj : M.faceDegree (M.faceOf (m ⟨j, hj⟩)) = ds j := hds ⟨j, hj⟩
        have hsub : Fintype.card {x : M.D // M.faceOf x = M.faceOf (m ⟨j, hj⟩)} = f₁.card :=
          Fintype.card_subtype _
        omega
      have hle : f₀.card + f₁.card ≤ 2 * n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact (Finset.card_le_univ _).trans (by
          change Fintype.card (Fin (2 * n)) ≤ 2 * n
          simp)
      omega⟩
    simp

/-- `markedMapCount` is invariant under reindexing the marked-face index set `S` by a bijection. -/
theorem markedMapCount_reindex {g n : ℕ} {S₁ S₂ : Finset ℕ} (e : S₁ ≃ S₂)
    (d₀ : ℕ) {ds₁ ds₂ : ℕ → ℕ} (hds : ∀ i : S₁, ds₁ i.1 = ds₂ (e i).1) :
    markedMapCount g n S₁ d₀ ds₁ = markedMapCount g n S₂ d₀ ds₂ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [markedMapCount_zero]
    have hiff : S₁ = ∅ ↔ S₂ = ∅ := by
      constructor
      · intro h1; ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have := (e.symm ⟨x, hx⟩).2; simp [h1] at this
      · intro h2; ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have := (e ⟨x, hx⟩).2; simp [h2] at this
    simp [hiff]
  · have hpos := Nat.pos_of_ne_zero hn
    rw [markedMapCount_of_pos g hpos, markedMapCount_of_pos g hpos]
    congr 2
    refine Nat.card_congr
      { toFun := fun ⟨σ, m, hcell, hd₀, hne, hinj, hdeg⟩ ↦
          ⟨σ, fun j ↦ m (e.symm j), hcell, hd₀,
            fun j ↦ hne (e.symm j),
            fun i j hij ↦ e.symm.injective (hinj _ _ hij),
            fun j ↦ by
              have h1 := hdeg (e.symm j)
              have h2 := hds (e.symm j)
              simpa using h1.trans h2⟩
        invFun := fun ⟨σ, m, hcell, hd₀, hne, hinj, hdeg⟩ ↦
          ⟨σ, fun i ↦ m (e i), hcell, hd₀,
            fun i ↦ hne (e i),
            fun i j hij ↦ e.injective (hinj _ _ hij),
            fun i ↦ (hdeg (e i)).trans (hds i).symm⟩
        left_inv := fun _ ↦ LabeledMarkedMap.ext rfl (funext fun i ↦ by simp)
        right_inv := fun _ ↦ LabeledMarkedMap.ext rfl (funext fun j ↦ by simp) }

end MarkedMapExtras

/-! ### 3. Multi-Marked Generating Series Definitions -/

section SeriesDefs

/-- Normalized 1-marked map count `c₁(g, n, d₀)`. -/
@[expose] noncomputable def c1 (g n d₀ : ℕ) : ℚ :=
  markedMapCount g n ∅ d₀ (fun _ ↦ 0)

/-- Normalized 2-marked map count `c₂(g, n, d₀, d₁)`. -/
@[expose] noncomputable def c2 (g n d₀ d₁ : ℕ) : ℚ :=
  markedMapCount g n {1} d₀ (fun _ ↦ d₁)

/-- Normalized 3-marked map count `c₃(g, n, d₀, d₁, d₂)`. -/
@[expose] noncomputable def c3 (g n d₀ d₁ d₂ : ℕ) : ℚ :=
  markedMapCount g n {1, 2} d₀ (fun i ↦ if i = 1 then d₁ else d₂)

theorem markedMapCount_singleton_eq (g n a d₀ : ℕ) (ds : ℕ → ℕ) :
    markedMapCount g n {a} d₀ ds = c2 g n d₀ (ds a) := by
  unfold c2
  exact markedMapCount_reindex
    { toFun := fun _ ↦ ⟨1, by simp⟩
      invFun := fun _ ↦ ⟨a, by simp⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hx).symm }
    d₀ (fun ⟨x, hx⟩ ↦ congrArg ds (Finset.mem_singleton.mp hx))

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Embed a rational scalar into `A⟦X⟧`. -/
noncomputable abbrev qC (q : ℚ) : A⟦X⟧ :=
  PowerSeries.C (algebraMap ℚ A q)

theorem qC_def (q : ℚ) : (qC q : A⟦X⟧) = PowerSeries.C (algebraMap ℚ A q) := rfl

theorem qC_zero : (qC (0 : ℚ) : A⟦X⟧) = 0 := by
  simp [qC]

theorem qC_one : (qC (1 : ℚ) : A⟦X⟧) = 1 := by
  simp [qC]

theorem qC_add (p q : ℚ) : (qC (p + q) : A⟦X⟧) = qC p + qC q := by
  simp [qC]

theorem qC_mul (p q : ℚ) : (qC (p * q) : A⟦X⟧) = qC p * qC q := by
  simp [qC]

theorem qC_nat (k : ℕ) : (qC (k : ℚ) : A⟦X⟧) = (k : A⟦X⟧) := by
  simp [qC]

/-- Degree-`n` polynomial in `y` for the 1-marked genus-`g` maps. -/
@[expose] noncomputable def poly1 (g n : ℕ) (y : A⟦X⟧) : A⟦X⟧ :=
  ∑ d₀ ∈ Finset.range (2 * n + 1), qC (c1 g n d₀) * y ^ d₀

theorem poly1_def (g n : ℕ) (y : A⟦X⟧) :
    poly1 g n y = ∑ d₀ ∈ Finset.range (2 * n + 1), qC (c1 g n d₀) * y ^ d₀ := rfl

/-- Degree-`n` polynomial in `(y₀, y₁)` for the 2-marked genus-`g` maps. -/
@[expose] noncomputable def poly2 (g n : ℕ) (y₀ y₁ : A⟦X⟧) : A⟦X⟧ :=
  ∑ d₀ ∈ Finset.range (2 * n + 1), ∑ d₁ ∈ Finset.range (2 * n + 1),
    qC (c2 g n d₀ d₁) * y₀ ^ d₀ * y₁ ^ d₁

theorem poly2_def (g n : ℕ) (y₀ y₁ : A⟦X⟧) :
    poly2 g n y₀ y₁ =
      ∑ d₀ ∈ Finset.range (2 * n + 1), ∑ d₁ ∈ Finset.range (2 * n + 1),
        qC (c2 g n d₀ d₁) * y₀ ^ d₀ * y₁ ^ d₁ := rfl

/-- Degree-`n` polynomial in `(y₀, y₁, y₂)` for the 3-marked genus-`g` maps. -/
@[expose] noncomputable def poly3 (g n : ℕ) (y₀ y₁ y₂ : A⟦X⟧) : A⟦X⟧ :=
  ∑ d₀ ∈ Finset.range (2 * n + 1), ∑ d₁ ∈ Finset.range (2 * n + 1),
    ∑ d₂ ∈ Finset.range (2 * n + 1),
      qC (c3 g n d₀ d₁ d₂) * y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂

theorem poly3_def (g n : ℕ) (y₀ y₁ y₂ : A⟦X⟧) :
    poly3 g n y₀ y₁ y₂ =
      ∑ d₀ ∈ Finset.range (2 * n + 1), ∑ d₁ ∈ Finset.range (2 * n + 1),
        ∑ d₂ ∈ Finset.range (2 * n + 1),
          qC (c3 g n d₀ d₁ d₂) * y₀ ^ d₀ * y₁ ^ d₁ * y₂ ^ d₂ := rfl

@[simp]
theorem poly1_zero (g : ℕ) (y : A⟦X⟧) :
    poly1 g 0 y = if g = 0 then 1 else 0 := by
  simp only [poly1, mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one,
    c1, markedMapCount_zero, and_true]
  split_ifs <;> simp [qC]

@[simp]
theorem poly2_zero (g : ℕ) (y₀ y₁ : A⟦X⟧) :
    poly2 g 0 y₀ y₁ = 0 := by
  simp [poly2, c2, markedMapCount_zero]

@[simp]
theorem poly3_zero (g : ℕ) (y₀ y₁ y₂ : A⟦X⟧) :
    poly3 g 0 y₀ y₁ y₂ = 0 := by
  simp [poly3, c3, markedMapCount_zero]

/-- 1-marked genus-`g` generating series `M_g^{(1)}(x; y)` in `A⟦X⟧`. -/
@[expose] noncomputable def mapSeries1 (g : ℕ) (x y : A⟦X⟧) : A⟦X⟧ :=
  evalAtX x (fun n ↦ poly1 g n y)

theorem mapSeries1_def (g : ℕ) (x y : A⟦X⟧) :
    mapSeries1 g x y = evalAtX x (fun n ↦ poly1 g n y) := rfl

/-- 2-marked genus-`g` generating series `M_g^{(2)}(x; y₀, y₁)` in `A⟦X⟧`. -/
@[expose] noncomputable def mapSeries2 (g : ℕ) (x y₀ y₁ : A⟦X⟧) : A⟦X⟧ :=
  evalAtX x (fun n ↦ poly2 g n y₀ y₁)

theorem mapSeries2_def (g : ℕ) (x y₀ y₁ : A⟦X⟧) :
    mapSeries2 g x y₀ y₁ = evalAtX x (fun n ↦ poly2 g n y₀ y₁) := rfl

/-- 3-marked genus-`g` generating series `M_g^{(3)}(x; y₀, y₁, y₂)` in `A⟦X⟧`. -/
@[expose] noncomputable def mapSeries3 (g : ℕ) (x y₀ y₁ y₂ : A⟦X⟧) : A⟦X⟧ :=
  evalAtX x (fun n ↦ poly3 g n y₀ y₁ y₂)

theorem mapSeries3_def (g : ℕ) (x y₀ y₁ y₂ : A⟦X⟧) :
    mapSeries3 g x y₀ y₁ y₂ = evalAtX x (fun n ↦ poly3 g n y₀ y₁ y₂) := rfl

/-- Specializing `mapSeries1 g x 1` in `ℚ⟦X⟧` equals `substEval x hx (rootedOrientableMapSeries g)`.
-/
theorem mapSeries1_one_eq_substEval (g : ℕ) {x : ℚ⟦X⟧} (hx : PowerSeries.constantCoeff x = 0) :
    mapSeries1 g x 1 = substEval x hx (rootedOrientableMapSeries g) := by
  rw [mapSeries1, substEval_apply]
  refine evalAtX_congr x fun n ↦ ?_
  simp only [poly1, one_pow, mul_one, qC, Algebra.algebraMap_self, RingHom.id_apply, ← map_sum,
    coeff_rootedOrientableMapSeries]
  congr 1
  exact sum_markedMapCount_empty g n (fun _ ↦ 0)

theorem evalPoly_qC {R : Type*} [CommRing R] [Algebra ℚ R] (e : R →+* A⟦X⟧)
    (he : ∀ q : ℚ, e (algebraMap ℚ R q) = qC q) (y : A⟦X⟧) (q : ℚ) :
    evalPoly e y (qC q) = qC q := by
  change evalPoly e y (PowerSeries.C (Polynomial.C (algebraMap ℚ R q))) = qC q
  rw [evalPoly_C_C, he]

theorem evalPoly_mapSeries1 {R : Type*} [CommRing R] [Algebra ℚ R] (e : R →+* A⟦X⟧)
    (he : ∀ q : ℚ, e (algebraMap ℚ R q) = qC q) (y : A⟦X⟧)
    {xR : (Polynomial R)⟦X⟧} (hxR : PowerSeries.constantCoeff xR = 0) (g : ℕ)
    (y₀ : (Polynomial R)⟦X⟧) :
    evalPoly e y (mapSeries1 g xR y₀) = mapSeries1 g (evalPoly e y xR) (evalPoly e y y₀) := by
  rw [mapSeries1, mapSeries1, evalPoly_evalAtX e y hxR]
  refine evalAtX_congr _ fun n ↦ ?_
  simp only [poly1, map_sum, map_mul, map_pow, evalPoly_qC e he y]

theorem evalPoly_mapSeries2 {R : Type*} [CommRing R] [Algebra ℚ R] (e : R →+* A⟦X⟧)
    (he : ∀ q : ℚ, e (algebraMap ℚ R q) = qC q) (y : A⟦X⟧)
    {xR : (Polynomial R)⟦X⟧} (hxR : PowerSeries.constantCoeff xR = 0) (g : ℕ)
    (y₀ y₁ : (Polynomial R)⟦X⟧) :
    evalPoly e y (mapSeries2 g xR y₀ y₁) =
      mapSeries2 g (evalPoly e y xR) (evalPoly e y y₀) (evalPoly e y y₁) := by
  rw [mapSeries2, mapSeries2, evalPoly_evalAtX e y hxR]
  refine evalAtX_congr _ fun n ↦ ?_
  simp only [poly2, map_sum, map_mul, map_pow, evalPoly_qC e he y]

theorem evalPoly_mapSeries3 {R : Type*} [CommRing R] [Algebra ℚ R] (e : R →+* A⟦X⟧)
    (he : ∀ q : ℚ, e (algebraMap ℚ R q) = qC q) (y : A⟦X⟧)
    {xR : (Polynomial R)⟦X⟧} (hxR : PowerSeries.constantCoeff xR = 0) (g : ℕ)
    (y₀ y₁ y₂ : (Polynomial R)⟦X⟧) :
    evalPoly e y (mapSeries3 g xR y₀ y₁ y₂) =
      mapSeries3 g (evalPoly e y xR) (evalPoly e y y₀) (evalPoly e y y₁) (evalPoly e y y₂) := by
  rw [mapSeries3, mapSeries3, evalPoly_evalAtX e y hxR]
  refine evalAtX_congr _ fun n ↦ ?_
  simp only [poly3, map_sum, map_mul, map_pow, evalPoly_qC e he y]

end SeriesDefs

end PaperLib.RootedMap
