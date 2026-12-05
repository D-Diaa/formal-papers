module

public import PaperLib.Algebra.Polynomial.Parity
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Analysis.Normed.BestApproximation
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sequential Minimax Composite Odd-Polynomial Approximation of the Sign Function

This module develops sequential minimax composite odd-polynomial filters approximating the constant
`1` on positive compact intervals `[a₀, b₀]` (and equivalently `sgn` on `[-b₀, -a₀] ∪ [a₀, b₀]`),
following Lee--Lee--No--Kim (2022) and Kang--Han--Groudiev--Yang (2025).

Building on `Polynomial.IsOdd` from `PaperLib.Algebra.Polynomial.Parity`, we define the
`(d + 1)`-dimensional real subspace `Polynomial.oddPolySubspace d` of odd polynomials of degree
at most `2 * d + 1`, prove its degree-and-parity characterization, dimension formula, and linear
rescaling closure, and introduce finite polynomial composition `Polynomial.compFin`. We then study
`Polynomial.uniformErrOne a b p = sup_{x ∈ [a, b]} |p(x) - 1|`, establish finite-dimensional
proximinal existence via `Submodule.isProximinal_of_finiteDimensional` in `C(Set.Icc a b, ℝ)`,
prove strict contractivity `uniformErrOne a b g < 1` on positive intervals via the rescaled linear
competitor `C (2 / (a + b)) * X`, and prove global minimax optimality of sequential minimax
composite filters (`Polynomial.IsSequentialMinimaxFilter.uniformErrOne_compFin_le`), together with
explicit optimal filters and hypothesis-sharpness counterexamples, all proved under standard Lean
axioms.

## Main declarations

* Odd-polynomial evaluation characterization: `Polynomial.isOdd_iff_eval_neg`
  (building on `Polynomial.IsOdd` from `PaperLib.Algebra.Polynomial.Parity`).
* Bounded-degree odd subspaces and finite composition: `Polynomial.oddPolySubspace`,
  `Polynomial.oddPolySubspace_def`, `Polynomial.mem_oddPolySubspace_iff`,
  `Polynomial.mem_oddPolySubspace_zero_iff`, `Polynomial.instFiniteDimensionalOddPolySubspace`,
  `Polynomial.finrank_oddPolySubspace`, `Polynomial.oddPolySubspace_mono`,
  `Polynomial.neg_mem_oddPolySubspace`, `Polynomial.add_mem_oddPolySubspace`,
  `Polynomial.smul_mem_oddPolySubspace`, `Polynomial.C_mul_mem_oddPolySubspace`,
  `Polynomial.comp_C_mul_X_mem_oddPolySubspace`, `Polynomial.compFin`, `Polynomial.compFin_zero`,
  `Polynomial.compFin_succ`, `Polynomial.compFin_cons`, `Polynomial.compFin_one`,
  `Polynomial.compFin_snoc`, `Polynomial.eval_compFin`, `Polynomial.isOdd_compFin`.
* Uniform error to `1` and proximinal minimax existence: `Polynomial.uniformErrOne`,
  `Polynomial.uniformErrOne_def`, `Polynomial.uniformErrOne_nonneg`, `Polynomial.le_uniformErrOne`,
  `Polynomial.uniformErrOne_le`, `Polynomial.uniformErrOne_le_iff`,
  `Polynomial.uniformErrOne_mono_Icc`, `Polynomial.uniformErrOne_comp_le_of_mapsTo`,
  `Polynomial.uniformErrOne_comp_eq_of_image_eq`, `Polynomial.exists_mem_uniformErrOne_eq`,
  `Polynomial.image_eval_Icc_eq_Icc`, `Polynomial.exists_minimax_oddPoly_Icc`,
  `Polynomial.uniformErrOne_C_two_div_add_mul_X`,
  `Polynomial.uniformErrOne_C_two_div_add_mul_X_lt_one`, `Polynomial.minimax_oddPolySubspace_zero`,
  `Polynomial.uniformErrOne_lt_one_of_minimax_oddPoly`,
  `Polynomial.exists_image_eval_Icc_of_minimax_oddPoly`.
* Sequential minimax composite filters and global optimality:
  `Polynomial.IsSequentialMinimaxFilter`, `Polynomial.isSequentialMinimaxFilter_def`,
  `Polynomial.isSequentialMinimaxFilter_iff`, `Polynomial.exists_isSequentialMinimaxFilter_of_le`,
  `Polynomial.IsSequentialMinimaxFilter.lo_pos`, `Polynomial.IsSequentialMinimaxFilter.hi_pos`,
  `Polynomial.exists_isSequentialMinimaxFilter`,
  `Polynomial.IsSequentialMinimaxFilter.uniformErrOne_compFin_eq_last`,
  `Polynomial.IsSequentialMinimaxFilter.uniformErrOne_compFin_lt_one`,
  `Polynomial.IsSequentialMinimaxFilter.uniformErrOne_compFin_le`,
  `Polynomial.IsSequentialMinimaxFilter.uniformErrOne_compFin_le_of_le`,
  `Polynomial.IsSequentialMinimaxFilter.uniformErrOne_compFin_mono`,
  `Polynomial.IsSequentialMinimaxFilter.uniformErrOne_compFin_eq`,
  `Polynomial.exists_isSequentialMinimaxFilter_const`,
  `Polynomial.IsSequentialMinimaxFilter.uniformErrOne_compFin_le_const`.
* Explicit witnesses and sharpness counterexamples:
  `Polynomial.isSequentialMinimaxFilter_linear_half_one`,
  `Polynomial.uniformErrOne_linear_half_one`,
  `Polynomial.eq_four_thirds_X_of_minimax_half_one`,
  `Polynomial.uniformErrOne_cubic_comp_linear_half_one_lt`,
  `Polynomial.uniformErrOne_minimax_zero_one_half_one_le`,
  `Polynomial.uniformErrOne_one_lt_minimax_oddPoly_half_one`,
  `Polynomial.one_le_uniformErrOne_compFin_of_zero_mem_Icc`.
-/

@[expose] public section

open Metric Set Topology
open scoped Polynomial

namespace Polynomial

/-! ### 1. Odd polynomials, bounded-degree odd subspaces, and finite composition -/

section OddPolynomialAPI

/-- Over any characteristic-zero integral domain `R` (in particular `ℝ`), `p : R[X]` is odd if and
only if `p.eval (-x) = -p.eval x` for all `x : R`. -/
theorem isOdd_iff_eval_neg {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : R[X]} :
    p.IsOdd ↔ ∀ x : R, p.eval (-x) = -p.eval x := by
  refine ⟨fun hp x ↦ hp.eval_neg x, fun h ↦ ?_⟩
  have : Infinite R := Infinite.of_injective (Nat.cast : ℕ → R) Nat.cast_injective
  refine isOdd_of_comp_neg_X (eq_neg_of_add_eq_zero_left ?_)
  exact Polynomial.funext fun x ↦ by
    rw [eval_add, eval_comp, eval_neg, eval_X, h x, neg_add_cancel, eval_zero]

end OddPolynomialAPI

section OddPolySubspace

/-- The `(d + 1)`-dimensional real subspace of `ℝ[X]` spanned by `X ^ (2 * i + 1)` for `0 ≤ i ≤ d`,
consisting of all odd real polynomials of degree at most `2 * d + 1`. -/
noncomputable def oddPolySubspace (d : ℕ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range fun i : Fin (d + 1) ↦ (X : ℝ[X]) ^ (2 * (i : ℕ) + 1))

/-- Defining formula for `Polynomial.oddPolySubspace`. -/
theorem oddPolySubspace_def (d : ℕ) :
    oddPolySubspace d =
      Submodule.span ℝ (Set.range fun i : Fin (d + 1) ↦ (X : ℝ[X]) ^ (2 * (i : ℕ) + 1)) := rfl

/-- For `k ≤ d`, the odd monomial `X ^ (2 * k + 1)` belongs to `oddPolySubspace d`. -/
theorem X_pow_two_mul_add_one_mem_oddPolySubspace {d k : ℕ} (hk : k ≤ d) :
    (X : ℝ[X]) ^ (2 * k + 1) ∈ oddPolySubspace d :=
  Submodule.subset_span ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩

/-- The monomial `X` belongs to `oddPolySubspace d` for every `d : ℕ`. -/
@[simp, grind .] theorem X_mem_oddPolySubspace (d : ℕ) : (X : ℝ[X]) ∈ oddPolySubspace d := by
  simpa using X_pow_two_mul_add_one_mem_oddPolySubspace (Nat.zero_le d)

/-- Every homogeneous linear polynomial `C c * X` belongs to `oddPolySubspace d`. -/
@[simp, grind .] theorem C_mul_X_mem_oddPolySubspace (d : ℕ) (c : ℝ) :
    C c * X ∈ oddPolySubspace d := by
  rw [← smul_eq_C_mul]; exact (oddPolySubspace d).smul_mem c (X_mem_oddPolySubspace d)

/-- Degree-and-parity characterization of `Polynomial.oddPolySubspace`: `p ∈ oddPolySubspace d`
holds if and only if `p.natDegree ≤ 2 * d + 1` and `p.IsOdd`. -/
theorem mem_oddPolySubspace_iff {d : ℕ} {p : ℝ[X]} :
    p ∈ oddPolySubspace d ↔ p.natDegree ≤ 2 * d + 1 ∧ p.IsOdd := by
  refine ⟨fun hp ↦ ?_, fun ⟨hdeg, hodd⟩ ↦ ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨i, rfl⟩
      exact ⟨by rw [natDegree_X_pow]; omega, isOdd_X_pow_of_odd ⟨(i : ℕ), rfl⟩⟩
    · exact ⟨by simp, IsOdd.zero⟩
    · exact fun q r _ _ hq hr ↦ ⟨(natDegree_add_le q r).trans (max_le hq.1 hr.1), hq.2.add hr.2⟩
    · exact fun c q _ hq ↦ ⟨(natDegree_smul_le c q).trans hq.1, hq.2.smul c⟩
  · rw [p.as_sum_range_C_mul_X_pow]
    refine (oddPolySubspace d).sum_mem fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rcases Nat.even_or_odd k with hev | ⟨m, rfl⟩
    · rw [isOdd_iff.mp hodd k hev, map_zero, zero_mul]; exact (oddPolySubspace d).zero_mem
    · rw [← smul_eq_C_mul]
      exact (oddPolySubspace d).smul_mem _ (X_pow_two_mul_add_one_mem_oddPolySubspace (by omega))

/-- Characterization of `oddPolySubspace 0`: its elements are the homogeneous linear polynomials
`C c * X` (`c : ℝ`). -/
theorem mem_oddPolySubspace_zero_iff {p : ℝ[X]} :
    p ∈ oddPolySubspace 0 ↔ ∃ c : ℝ, p = C c * X := by
  refine ⟨fun hp ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ C_mul_X_mem_oddPolySubspace 0 c⟩
  obtain ⟨hdeg, hodd⟩ := mem_oddPolySubspace_iff.mp hp
  refine ⟨p.coeff 1, ?_⟩
  ext k; rw [coeff_C_mul, coeff_X]
  rcases k with _ | _ | k
  · simpa using isOdd_iff.mp hodd 0 Even.zero
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- `Polynomial.oddPolySubspace d` is finite-dimensional over `ℝ` for every `d : ℕ`. -/
instance instFiniteDimensionalOddPolySubspace (d : ℕ) :
    FiniteDimensional ℝ (oddPolySubspace d) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private lemma linearIndependent_oddMonomial (d : ℕ) :
    LinearIndependent ℝ (fun i : Fin (d + 1) ↦ (X : ℝ[X]) ^ (2 * (i : ℕ) + 1)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hcoeff := congrArg (fun q : ℝ[X] ↦ q.coeff (2 * (i : ℕ) + 1)) hc
  rw [finsetSum_coeff, coeff_zero] at hcoeff
  have hsum : (∑ j : Fin (d + 1), (c j • (X : ℝ[X]) ^ (2 * (j : ℕ) + 1)).coeff (2 * (i : ℕ) + 1))
      = c i := by
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_pow]
    · intro j _ hji
      have hne : 2 * (i : ℕ) + 1 ≠ 2 * (j : ℕ) + 1 := fun heq ↦ hji (Fin.ext (by omega))
      rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  exact hsum.symm.trans hcoeff

/-- The dimension of `oddPolySubspace d` over `ℝ` equals `d + 1`. -/
@[simp]
theorem finrank_oddPolySubspace (d : ℕ) : Module.finrank ℝ (oddPolySubspace d) = d + 1 := by
  rw [oddPolySubspace_def, finrank_span_eq_card (linearIndependent_oddMonomial d),
    Fintype.card_fin]

/-- Monotonicity of `Polynomial.oddPolySubspace` in the degree parameter `d`. -/
theorem oddPolySubspace_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    oddPolySubspace d₁ ≤ oddPolySubspace d₂ := fun _ hp ↦ by
  obtain ⟨hdeg, hodd⟩ := mem_oddPolySubspace_iff.mp hp
  exact mem_oddPolySubspace_iff.mpr ⟨by omega, hodd⟩

/-- Negation closure of `Polynomial.oddPolySubspace d`. -/
theorem neg_mem_oddPolySubspace {d : ℕ} {p : ℝ[X]} (hp : p ∈ oddPolySubspace d) :
    -p ∈ oddPolySubspace d := (oddPolySubspace d).neg_mem hp

/-- Addition closure of `Polynomial.oddPolySubspace d`. -/
theorem add_mem_oddPolySubspace {d : ℕ} {p q : ℝ[X]} (hp : p ∈ oddPolySubspace d)
    (hq : q ∈ oddPolySubspace d) : p + q ∈ oddPolySubspace d :=
  (oddPolySubspace d).add_mem hp hq

/-- Real scalar-multiplication closure of `Polynomial.oddPolySubspace d`. -/
theorem smul_mem_oddPolySubspace {d : ℕ} (c : ℝ) {p : ℝ[X]} (hp : p ∈ oddPolySubspace d) :
    c • p ∈ oddPolySubspace d := (oddPolySubspace d).smul_mem c hp

/-- Closure of `Polynomial.oddPolySubspace d` under left multiplication by `C c`. -/
theorem C_mul_mem_oddPolySubspace {d : ℕ} (c : ℝ) {p : ℝ[X]} (hp : p ∈ oddPolySubspace d) :
    C c * p ∈ oddPolySubspace d := by
  rw [← smul_eq_C_mul]; exact smul_mem_oddPolySubspace c hp

/-- Dilation closure of `Polynomial.oddPolySubspace d`: for `p ∈ oddPolySubspace d` and `c : ℝ`,
`p.comp (C c * X)` belongs to `oddPolySubspace d`. -/
theorem comp_C_mul_X_mem_oddPolySubspace {d : ℕ} {p : ℝ[X]} (hp : p ∈ oddPolySubspace d)
    (c : ℝ) : p.comp (C c * X) ∈ oddPolySubspace d := by
  obtain ⟨hdeg, hodd⟩ := mem_oddPolySubspace_iff.mp hp
  refine mem_oddPolySubspace_iff.mpr ⟨?_, hodd.comp_isOdd ((isEven_C c).mul_X)⟩
  have hlin : (C c * X).natDegree ≤ 1 := (natDegree_C_mul_le c X).trans (by simp)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul hdeg hlin).trans_eq (Nat.mul_one _))
end OddPolySubspace

section CompFin
/-- Iterated polynomial composition `f (T - 1) ∘ ⋯ ∘ f 1 ∘ f 0` of `f : Fin T → R[X]`, equal to `X`
when `T = 0` and `(compFin (Fin.tail f)).comp (f 0)` for `f : Fin (T + 1) → R[X]`. -/
noncomputable def compFin {R : Type*} [CommSemiring R] : {T : ℕ} → (Fin T → R[X]) → R[X]
  | 0, _ => X
  | _ + 1, f => (compFin (Fin.tail f)).comp (f 0)

/-- Base identity `compFin f = X` for an empty sequence `f : Fin 0 → R[X]`. -/
@[simp, grind =] theorem compFin_zero {R : Type*} [CommSemiring R] (f : Fin 0 → R[X]) :
    compFin f = X := rfl

/-- Head-tail decomposition `compFin f = (compFin (Fin.tail f)).comp (f 0)`. -/
@[simp, grind =] theorem compFin_succ {R : Type*} [CommSemiring R] {T : ℕ}
    (f : Fin (T + 1) → R[X]) : compFin f = (compFin (Fin.tail f)).comp (f 0) := rfl

/-- Prepending `p` via `Fin.cons` composes `compFin g` on the right with `p`. -/
theorem compFin_cons {R : Type*} [CommSemiring R] {T : ℕ} (p : R[X]) (g : Fin T → R[X]) :
    compFin (Fin.cons p g) = (compFin g).comp p := by simp

/-- Single-stage specialization `compFin f = f 0` for `f : Fin 1 → R[X]`. -/
theorem compFin_one {R : Type*} [CommSemiring R] (f : Fin 1 → R[X]) : compFin f = f 0 := by simp

/-- Appending `p` via `Fin.snoc` composes `p` on the left with `compFin g`. -/
theorem compFin_snoc {R : Type*} [CommSemiring R] {T : ℕ} (g : Fin T → R[X]) (p : R[X]) :
    compFin (Fin.snoc g p) = p.comp (compFin g) := by
  induction T with
  | zero => simp [Fin.snoc]
  | succ m ih =>
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ R[X]) g p) =
        Fin.snoc (α := fun _ ↦ R[X]) (Fin.tail g) p := by
      funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change Fin.snoc (α := fun _ ↦ R[X]) g p (Fin.last (m + 1)) = _
        rw [Fin.snoc_last, Fin.snoc_last]
      · dsimp only [Fin.tail]; rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl
    have h0 : Fin.snoc (α := fun _ ↦ R[X]) g p 0 = g 0 := by
      change Fin.snoc (α := fun _ ↦ R[X]) g p (0 : Fin (m + 1)).castSucc = g 0
      rw [Fin.snoc_castSucc]
    rw [compFin_succ, htail, ih (Fin.tail g), h0, comp_assoc, ← compFin_succ]

/-- Pointwise evaluation of `Polynomial.compFin` equals left-to-right fold evaluation. -/
@[simp, grind =] theorem eval_compFin {R : Type*} [CommSemiring R] {T : ℕ} (f : Fin T → R[X])
    (x : R) : (compFin f).eval x = Fin.foldl T (fun acc t ↦ (f t).eval acc) x := by
  induction T generalizing x with
  | zero => simp
  | succ m ih => rw [compFin_succ, eval_comp, ih (Fin.tail f), Fin.foldl_succ]; rfl

/-- If every polynomial in `f : Fin T → R[X]` is odd, then `compFin f` is odd. -/
@[grind .] theorem isOdd_compFin {R : Type*} [CommSemiring R] {T : ℕ} {f : Fin T → R[X]}
    (hf : ∀ t : Fin T, (f t).IsOdd) : (compFin f).IsOdd := by
  induction T with
  | zero => exact isOdd_X
  | succ m ih => exact (ih fun i ↦ hf i.succ).comp_isOdd (hf 0)
end CompFin

/-! ### 2. Uniform error to `1` on intervals and proximinal minimax existence -/

section UniformErrOne

/-- Uniform approximation error `sup_{x ∈ [a, b]} |p(x) - 1|` of `p : ℝ[X]` to `1` on `Set.Icc a b`
(equal to `0` when `b < a`). -/
noncomputable def uniformErrOne (a b : ℝ) (p : ℝ[X]) : ℝ :=
  sSup ((fun x : ℝ ↦ |p.eval x - 1|) '' Set.Icc a b)

/-- Defining formula for `Polynomial.uniformErrOne`. -/
theorem uniformErrOne_def (a b : ℝ) (p : ℝ[X]) :
    uniformErrOne a b p = sSup ((fun x : ℝ ↦ |p.eval x - 1|) '' Set.Icc a b) := rfl

private lemma bddAbove_uniformErrOne (a b : ℝ) (p : ℝ[X]) :
    BddAbove ((fun x : ℝ ↦ |p.eval x - 1|) '' Set.Icc a b) :=
  (isCompact_Icc.image (p.continuous.sub continuous_const).abs).bddAbove

/-- When `b < a`, `Set.Icc a b` is empty and `uniformErrOne a b p = 0`. -/
@[simp, grind =] theorem uniformErrOne_of_lt {a b : ℝ} (h : b < a) (p : ℝ[X]) :
    uniformErrOne a b p = 0 := by simp [uniformErrOne_def, Set.Icc_eq_empty h.not_ge]

/-- On a singleton interval `[a, a]`, `uniformErrOne a a p = |p.eval a - 1|`. -/
@[simp, grind =] theorem uniformErrOne_same (a : ℝ) (p : ℝ[X]) :
    uniformErrOne a a p = |p.eval a - 1| := by simp [uniformErrOne_def]

/-- The constant polynomial `1` has zero uniform error to `1` on any interval. -/
@[simp, grind =] theorem uniformErrOne_one (a b : ℝ) : uniformErrOne a b 1 = 0 := by
  rw [uniformErrOne_def]
  rcases lt_or_ge b a with hlt | hab
  · simp [Set.Icc_eq_empty hlt.not_ge]
  · simp [Set.nonempty_Icc.mpr hab]

/-- On any nonempty interval `[a, b]` (`a ≤ b`), `0 : ℝ[X]` has uniform error `1` to `1`. -/
@[simp, grind =] theorem uniformErrOne_zero_poly {a b : ℝ} (hab : a ≤ b) :
    uniformErrOne a b 0 = 1 := by simp [uniformErrOne_def, Set.nonempty_Icc.mpr hab]

/-- `uniformErrOne a b p` is always nonnegative. -/
theorem uniformErrOne_nonneg (a b : ℝ) (p : ℝ[X]) : 0 ≤ uniformErrOne a b p :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; positivity)

/-- Pointwise evaluation error at `x ∈ Set.Icc a b` is bounded above by `uniformErrOne a b p`. -/
theorem le_uniformErrOne {a b x : ℝ} (p : ℝ[X]) (hx : x ∈ Set.Icc a b) :
    |p.eval x - 1| ≤ uniformErrOne a b p :=
  le_csSup (bddAbove_uniformErrOne a b p) ⟨x, hx, rfl⟩

/-- Upper-bound criterion for `uniformErrOne a b p` against any nonnegative bound `M`. -/
theorem uniformErrOne_le {a b M : ℝ} {p : ℝ[X]} (hM : 0 ≤ M)
    (h : ∀ x ∈ Set.Icc a b, |p.eval x - 1| ≤ M) : uniformErrOne a b p ≤ M :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hM

/-- Guarded upper-bound equivalence on a nonempty interval `Set.Icc a b` (`a ≤ b`). -/
theorem uniformErrOne_le_iff {a b M : ℝ} (hab : a ≤ b) {p : ℝ[X]} :
    uniformErrOne a b p ≤ M ↔ ∀ x ∈ Set.Icc a b, |p.eval x - 1| ≤ M := by
  refine ⟨fun h x hx ↦ (le_uniformErrOne p hx).trans h, fun h ↦ ?_⟩
  exact uniformErrOne_le ((abs_nonneg _).trans (h a (Set.left_mem_Icc.mpr hab))) h

/-- Interval monotonicity of `uniformErrOne` when `Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂`. -/
theorem uniformErrOne_mono_Icc {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (p : ℝ[X]) :
    uniformErrOne a₁ b₁ p ≤ uniformErrOne a₂ b₂ p :=
  uniformErrOne_le (uniformErrOne_nonneg a₂ b₂ p) fun _ hx ↦
    le_uniformErrOne p (Set.Icc_subset_Icc ha hb hx)

/-- Composition monotonicity: if `q` maps `Set.Icc a b` into `Set.Icc u v`, then
`uniformErrOne a b (p.comp q) ≤ uniformErrOne u v p`. -/
theorem uniformErrOne_comp_le_of_mapsTo {a b u v : ℝ} {q : ℝ[X]}
    (hq : Set.MapsTo (fun x ↦ q.eval x) (Set.Icc a b) (Set.Icc u v)) (p : ℝ[X]) :
    uniformErrOne a b (p.comp q) ≤ uniformErrOne u v p :=
  uniformErrOne_le (uniformErrOne_nonneg u v p) fun x hx ↦ by
    rw [eval_comp]; exact le_uniformErrOne p (hq hx)

/-- Composition invariance under exact interval image: if `(fun x ↦ q.eval x) '' Set.Icc a b =
Set.Icc u v`, then `uniformErrOne a b (p.comp q) = uniformErrOne u v p`. -/
theorem uniformErrOne_comp_eq_of_image_eq {a b u v : ℝ} {q : ℝ[X]}
    (hq : (fun x ↦ q.eval x) '' Set.Icc a b = Set.Icc u v) (p : ℝ[X]) :
    uniformErrOne a b (p.comp q) = uniformErrOne u v p := by
  rw [uniformErrOne_def, uniformErrOne_def, ← hq, Set.image_image]; simp only [eval_comp]

/-- Symmetry bridge to sign approximation on `[-b, -a]`: for an odd polynomial `p` and
`x ∈ Set.Icc (-b) (-a)`, `|p.eval x + 1| ≤ uniformErrOne a b p`. -/
theorem abs_eval_add_one_le_uniformErrOne_of_isOdd {a b x : ℝ} {p : ℝ[X]} (hp : p.IsOdd)
    (hx : x ∈ Set.Icc (-b) (-a)) : |p.eval x + 1| ≤ uniformErrOne a b p := by
  have hneg : -x ∈ Set.Icc a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have heq : |p.eval x + 1| = |p.eval (-x) - 1| := by rw [hp.eval_neg, ← abs_neg]; ring_nf
  exact heq ▸ le_uniformErrOne p hneg

/-- Compact attainment of `uniformErrOne a b p` on `Set.Icc a b` when `a ≤ b`. -/
theorem exists_mem_uniformErrOne_eq {a b : ℝ} (hab : a ≤ b) (p : ℝ[X]) :
    ∃ x ∈ Set.Icc a b, uniformErrOne a b p = |p.eval x - 1| := by
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab)
    (p.continuous.sub continuous_const).abs.continuousOn
  exact ⟨x, hx, le_antisymm
    (uniformErrOne_le (abs_nonneg _) fun y hy ↦ isMaxOn_iff.mp hmax y hy) (le_uniformErrOne p hx)⟩

/-- Connected compact interval image of `Set.Icc a b` under `p : ℝ[X]` for `a ≤ b`. -/
theorem image_eval_Icc_eq_Icc {a b : ℝ} (hab : a ≤ b) (p : ℝ[X]) :
    let S := (fun x : ℝ ↦ p.eval x) '' Set.Icc a b
    S = Set.Icc (sInf S) (sSup S) ∧ 1 - uniformErrOne a b p ≤ sInf S ∧
      sInf S ≤ sSup S ∧ sSup S ≤ 1 + uniformErrOne a b p := by
  intro S
  have hK : IsCompact S := isCompact_Icc.image p.continuous
  have hne : S.Nonempty := (Set.nonempty_Icc.mpr hab).image _
  have hmin : sInf S ∈ S := hK.sInf_mem hne
  have hmax : sSup S ∈ S := hK.sSup_mem hne
  have hle_sup : sInf S ≤ sSup S := csInf_le hK.bddBelow hmax
  have hconn : IsPreconnected S := isPreconnected_Icc.image _ p.continuous.continuousOn
  have hIcc : S = Set.Icc (sInf S) (sSup S) :=
    Set.Subset.antisymm (fun y hy ↦ ⟨csInf_le hK.bddBelow hy, le_csSup hK.bddAbove hy⟩)
      (hconn.Icc_subset hmin hmax)
  obtain ⟨x₀, hx₀, hx₀_eq⟩ := hmin
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := hmax
  have hb₀ := abs_sub_le_iff.mp (le_uniformErrOne p hx₀)
  have hb₁ := abs_sub_le_iff.mp (le_uniformErrOne p hx₁)
  exact ⟨hIcc, by linarith [hb₀.2], hle_sup, by linarith [hb₁.1]⟩

private def evalIccLinearMap (a b : ℝ) : ℝ[X] →ₗ[ℝ] C(Set.Icc a b, ℝ) where
  toFun p := ⟨fun x ↦ p.eval (x : ℝ), p.continuous.comp continuous_subtype_val⟩
  map_add' p q := by ext x; simp
  map_smul' c p := by ext x; simp [eval_smul]

private lemma dist_const_one_evalIccLinearMap {a b : ℝ} (hab : a ≤ b) (p : ℝ[X]) :
    dist (ContinuousMap.const (Set.Icc a b) (1 : ℝ)) (evalIccLinearMap a b p) =
      uniformErrOne a b p := by
  have : Nonempty (Set.Icc a b) := (Set.nonempty_Icc.mpr hab).to_subtype
  rw [dist_eq_norm]; refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le_of_nonempty]; intro x
    change |(1 : ℝ) - p.eval (x : ℝ)| ≤ uniformErrOne a b p
    rw [abs_sub_comm]; exact le_uniformErrOne p x.2
  · refine uniformErrOne_le (norm_nonneg _) fun x hx ↦ ?_
    have hle := ContinuousMap.norm_coe_le_norm
      (ContinuousMap.const (Set.Icc a b) (1 : ℝ) - evalIccLinearMap a b p) ⟨x, hx⟩
    change |(1 : ℝ) - p.eval x| ≤ _ at hle; rwa [abs_sub_comm] at hle

/-- **Finite-dimensional proximinal existence of minimax odd polynomials**: for every `d : ℕ` and
`a ≤ b`, there exists `g ∈ oddPolySubspace d` minimizing `uniformErrOne a b` over all
`q ∈ oddPolySubspace d`. -/
theorem exists_minimax_oddPoly_Icc (d : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ∃ g ∈ oddPolySubspace d, ∀ q ∈ oddPolySubspace d,
      uniformErrOne a b g ≤ uniformErrOne a b q := by
  let L := evalIccLinearMap a b
  let M : Submodule ℝ C(Set.Icc a b, ℝ) := (oddPolySubspace d).map L
  obtain ⟨y, hy⟩ := M.isProximinal_of_finiteDimensional (ContinuousMap.const (Set.Icc a b) 1)
  rw [NormedSpace.mem_metricProjSet_iff_forall_dist_le ⟨0, M.zero_mem⟩] at hy
  obtain ⟨⟨g, hg, rfl⟩, hmin⟩ := hy
  refine ⟨g, hg, fun q hq ↦ ?_⟩
  rw [← dist_const_one_evalIccLinearMap hab g, ← dist_const_one_evalIccLinearMap hab q]
  exact hmin (L q) ⟨q, hq, rfl⟩

/-- Exact uniform error `uniformErrOne a b (C (2 / (a + b)) * X) = (b - a) / (b + a)` on `[a, b]`
for `0 < a ≤ b`. -/
theorem uniformErrOne_C_two_div_add_mul_X {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    uniformErrOne a b (C (2 / (a + b)) * X) = (b - a) / (b + a) := by
  have hsum : 0 < a + b := by linarith
  have hsum' : 0 < b + a := by linarith
  refine le_antisymm ?_ ?_
  · refine uniformErrOne_le (div_nonneg (by linarith) hsum'.le) fun x hx ↦ ?_
    have heval : (C (2 / (a + b)) * X).eval x - 1 = (2 * x - (a + b)) / (b + a) := by
      simp only [eval_mul, eval_C, eval_X]; field_simp; ring
    rw [heval, abs_div, abs_of_pos hsum']
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) hsum'.le
  · have hle := le_uniformErrOne (C (2 / (a + b)) * X) (Set.right_mem_Icc.mpr hab)
    have heval_b : |(C (2 / (a + b)) * X).eval b - 1| = (b - a) / (b + a) := by
      have h1 : (C (2 / (a + b)) * X).eval b - 1 = (b - a) / (b + a) := by
        simp only [eval_mul, eval_C, eval_X]; field_simp; ring
      rw [h1, abs_of_nonneg (div_nonneg (by linarith) hsum'.le)]
    rwa [heval_b] at hle

/-- For `0 < a ≤ b`, `uniformErrOne a b (C (2 / (a + b)) * X) < 1`. -/
theorem uniformErrOne_C_two_div_add_mul_X_lt_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    uniformErrOne a b (C (2 / (a + b)) * X) < 1 := by
  rw [uniformErrOne_C_two_div_add_mul_X ha hab]; exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Exact optimality of `C (2 / (a + b)) * X` in `oddPolySubspace 0` on `[a, b]` for `0 < a ≤ b`
(and uniqueness when `a < b`). -/
theorem minimax_oddPolySubspace_zero {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∀ q ∈ oddPolySubspace 0,
      uniformErrOne a b (C (2 / (a + b)) * X) ≤ uniformErrOne a b q) ∧
    (a < b → ∀ q ∈ oddPolySubspace 0,
      uniformErrOne a b q ≤ (b - a) / (b + a) → q = C (2 / (a + b)) * X) := by
  have hsum : 0 < a + b := by linarith
  have hba : 0 < b + a := by linarith
  have hbound : ∀ c : ℝ, (b - a) / (b + a) ≤ uniformErrOne a b (C c * X) ∧
      (a < b → uniformErrOne a b (C c * X) ≤ (b - a) / (b + a) → c = 2 / (a + b)) := by
    intro c
    have ha_le : 1 - c * a ≤ uniformErrOne a b (C c * X) := by
      have h1 := le_uniformErrOne (C c * X) (Set.left_mem_Icc.mpr hab)
      simp only [eval_mul, eval_C, eval_X] at h1; linarith [(abs_le.mp h1).1]
    have hb_le : c * b - 1 ≤ uniformErrOne a b (C c * X) := by
      have h2 := le_uniformErrOne (C c * X) (Set.right_mem_Icc.mpr hab)
      simp only [eval_mul, eval_C, eval_X] at h2; linarith [(abs_le.mp h2).2]
    have hcomb : (b - a) / (b + a) =
        (b / (b + a)) * (1 - c * a) + (a / (b + a)) * (c * b - 1) := by field_simp; ring
    have hw1 : 0 ≤ b / (b + a) := div_nonneg (by linarith) hba.le
    have hw2 : 0 ≤ a / (b + a) := div_nonneg ha.le hba.le
    have hw_sum : b / (b + a) + a / (b + a) = 1 := by field_simp
    refine ⟨?_, fun hlt hle ↦ ?_⟩
    · calc (b - a) / (b + a)
          = (b / (b + a)) * (1 - c * a) + (a / (b + a)) * (c * b - 1) := hcomb
        _ ≤ (b / (b + a)) * uniformErrOne a b (C c * X) +
              (a / (b + a)) * uniformErrOne a b (C c * X) :=
            add_le_add (mul_le_mul_of_nonneg_left ha_le hw1) (mul_le_mul_of_nonneg_left hb_le hw2)
        _ = (b / (b + a) + a / (b + a)) * uniformErrOne a b (C c * X) := by ring
        _ = uniformErrOne a b (C c * X) := by rw [hw_sum, one_mul]
    · have ha'' : 2 * a ≤ c * a * (b + a) := by
        have := mul_le_mul_of_nonneg_right (ha_le.trans hle) hba.le; field_simp at this; linarith
      have hb'' : c * b * (b + a) ≤ 2 * b := by
        have := mul_le_mul_of_nonneg_right (hb_le.trans hle) hba.le; field_simp at this; linarith
      have hb_pos : 0 < b := ha.trans hlt
      exact le_antisymm ((le_div_iff₀ hsum).mpr (by nlinarith))
        ((div_le_iff₀ hsum).mpr (by nlinarith))
  refine ⟨fun q hq ↦ ?_, fun hlt q hq hle ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := mem_oddPolySubspace_zero_iff.mp hq
    rw [uniformErrOne_C_two_div_add_mul_X ha hab]; exact (hbound c).1
  · obtain ⟨c, rfl⟩ := mem_oddPolySubspace_zero_iff.mp hq
    rw [(hbound c).2 hlt hle]

/-- Any polynomial `g` dominating `oddPolySubspace d` on `0 < a ≤ b` satisfies
`uniformErrOne a b g < 1`. -/
theorem uniformErrOne_lt_one_of_minimax_oddPoly {d : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ[X]} (hmin : ∀ q ∈ oddPolySubspace d, uniformErrOne a b g ≤ uniformErrOne a b q) :
    uniformErrOne a b g < 1 :=
  (hmin _ (C_mul_X_mem_oddPolySubspace d (2 / (a + b)))).trans_lt
    (uniformErrOne_C_two_div_add_mul_X_lt_one ha hab)

/-- For `0 < a ≤ b`, any minimax odd polynomial `g` for `oddPolySubspace d` on `[a, b]` maps
`Set.Icc a b` onto `Set.Icc a' b'` with
`0 < 1 - uniformErrOne a b g ≤ a' ≤ b' ≤ 1 + uniformErrOne a b g`. -/
theorem exists_image_eval_Icc_of_minimax_oddPoly {d : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ[X]} (hmin : ∀ q ∈ oddPolySubspace d, uniformErrOne a b g ≤ uniformErrOne a b q) :
    ∃ a' b' : ℝ, (fun x : ℝ ↦ g.eval x) '' Set.Icc a b = Set.Icc a' b' ∧
      0 < 1 - uniformErrOne a b g ∧ 1 - uniformErrOne a b g ≤ a' ∧
      a' ≤ b' ∧ b' ≤ 1 + uniformErrOne a b g := by
  have hlt : uniformErrOne a b g < 1 := uniformErrOne_lt_one_of_minimax_oddPoly ha hab hmin
  obtain ⟨hIcc, hlo, hle, hhi⟩ := image_eval_Icc_eq_Icc hab g
  exact ⟨_, _, hIcc, sub_pos.mpr hlt, hlo, hle, hhi⟩
end UniformErrOne

/-! ### 3. Sequential minimax composite odd-polynomial filters and global optimality -/
section SequentialMinimax
/-- Predicate asserting that `g : Fin T → ℝ[X]` with propagated interval endpoints
`lo hi : Fin (T + 1) → ℝ` is a **sequential minimax composite odd-polynomial filter** of stage
degrees `d : Fin T → ℕ` starting from `[a₀, b₀]`. -/
def IsSequentialMinimaxFilter {T : ℕ} (d : Fin T → ℕ) (a₀ b₀ : ℝ) (g : Fin T → ℝ[X])
    (lo hi : Fin (T + 1) → ℝ) : Prop :=
  (lo 0 = a₀ ∧ hi 0 = b₀) ∧ (∀ t : Fin T, lo t.castSucc ≤ hi t.castSucc) ∧
  (∀ t : Fin T, g t ∈ oddPolySubspace (d t)) ∧
  (∀ t : Fin T, ∀ q ∈ oddPolySubspace (d t),
    uniformErrOne (lo t.castSucc) (hi t.castSucc) (g t) ≤
      uniformErrOne (lo t.castSucc) (hi t.castSucc) q) ∧
  (∀ t : Fin T, (fun x : ℝ ↦ (g t).eval x) '' Set.Icc (lo t.castSucc) (hi t.castSucc) =
    Set.Icc (lo t.succ) (hi t.succ) ∧ lo t.succ ≤ hi t.succ)

/-- Defining formula for `Polynomial.IsSequentialMinimaxFilter`. -/
theorem isSequentialMinimaxFilter_def {T : ℕ} (d : Fin T → ℕ) (a₀ b₀ : ℝ) (g : Fin T → ℝ[X])
    (lo hi : Fin (T + 1) → ℝ) :
    IsSequentialMinimaxFilter d a₀ b₀ g lo hi ↔
      (lo 0 = a₀ ∧ hi 0 = b₀) ∧ (∀ t : Fin T, lo t.castSucc ≤ hi t.castSucc) ∧
      (∀ t : Fin T, g t ∈ oddPolySubspace (d t)) ∧
      (∀ t : Fin T, ∀ q ∈ oddPolySubspace (d t),
        uniformErrOne (lo t.castSucc) (hi t.castSucc) (g t) ≤
          uniformErrOne (lo t.castSucc) (hi t.castSucc) q) ∧
      (∀ t : Fin T, (fun x : ℝ ↦ (g t).eval x) '' Set.Icc (lo t.castSucc) (hi t.castSucc) =
        Set.Icc (lo t.succ) (hi t.succ) ∧ lo t.succ ≤ hi t.succ) := Iff.rfl

/-- Unfolding characterization of `Polynomial.IsSequentialMinimaxFilter`. -/
@[grind =] theorem isSequentialMinimaxFilter_iff {T : ℕ} {d : Fin T → ℕ} {a₀ b₀ : ℝ}
    {g : Fin T → ℝ[X]} {lo hi : Fin (T + 1) → ℝ} :
    IsSequentialMinimaxFilter d a₀ b₀ g lo hi ↔
      (lo 0 = a₀ ∧ hi 0 = b₀) ∧ (∀ t : Fin T, lo t.castSucc ≤ hi t.castSucc) ∧
      (∀ t : Fin T, g t ∈ oddPolySubspace (d t)) ∧
      (∀ t : Fin T, ∀ q ∈ oddPolySubspace (d t),
        uniformErrOne (lo t.castSucc) (hi t.castSucc) (g t) ≤
          uniformErrOne (lo t.castSucc) (hi t.castSucc) q) ∧
      (∀ t : Fin T, (fun x : ℝ ↦ (g t).eval x) '' Set.Icc (lo t.castSucc) (hi t.castSucc) =
        Set.Icc (lo t.succ) (hi t.succ) ∧ lo t.succ ≤ hi t.succ) := Iff.rfl
namespace IsSequentialMinimaxFilter
section Projections
variable {T : ℕ} {d : Fin T → ℕ} {a₀ b₀ : ℝ} {g : Fin T → ℝ[X]} {lo hi : Fin (T + 1) → ℝ}

/-- Initial lower endpoint identity `lo 0 = a₀`. -/
theorem lo_zero (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) : lo 0 = a₀ := h.1.1

/-- Initial upper endpoint identity `hi 0 = b₀`. -/
theorem hi_zero (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) : hi 0 = b₀ := h.1.2

/-- Stagewise interval ordering `lo t.castSucc ≤ hi t.castSucc`. -/
theorem lo_le_hi_castSucc (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (t : Fin T) :
    lo t.castSucc ≤ hi t.castSucc := h.2.1 t

/-- Stagewise odd-subspace membership `g t ∈ oddPolySubspace (d t)`. -/
theorem mem_oddPolySubspace (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (t : Fin T) :
    g t ∈ oddPolySubspace (d t) := h.2.2.1 t

/-- Stagewise oddness `(g t).IsOdd`. -/
theorem isOdd_stage (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (t : Fin T) :
    (g t).IsOdd := (mem_oddPolySubspace_iff.mp (h.mem_oddPolySubspace t)).2

/-- Stagewise minimax optimality of `g t` on `[lo t.castSucc, hi t.castSucc]`. -/
theorem uniformErrOne_stage_le (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (t : Fin T)
    {q : ℝ[X]} (hq : q ∈ oddPolySubspace (d t)) :
    uniformErrOne (lo t.castSucc) (hi t.castSucc) (g t) ≤
      uniformErrOne (lo t.castSucc) (hi t.castSucc) q := h.2.2.2.1 t q hq

/-- Stagewise interval image propagation `(g t).eval '' [lo t, hi t] = [lo (t+1), hi (t+1)]`. -/
theorem image_eval_Icc (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (t : Fin T) :
    (fun x : ℝ ↦ (g t).eval x) '' Set.Icc (lo t.castSucc) (hi t.castSucc) =
      Set.Icc (lo t.succ) (hi t.succ) := (h.2.2.2.2 t).1

/-- Stagewise successor interval ordering `lo t.succ ≤ hi t.succ`. -/
theorem lo_succ_le_hi_succ (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (t : Fin T) :
    lo t.succ ≤ hi t.succ := (h.2.2.2.2 t).2

/-- When `T = m + 1`, every stage index `i : Fin (m + 2)` satisfies `lo i ≤ hi i`. -/
theorem lo_le_hi {m : ℕ} {d : Fin (m + 1) → ℕ} {g : Fin (m + 1) → ℝ[X]}
    {lo hi : Fin (m + 2) → ℝ} (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi)
    (i : Fin (m + 2)) : lo i ≤ hi i :=
  Fin.cases (h.lo_le_hi_castSucc 0) (fun t ↦ h.lo_succ_le_hi_succ t) i

/-- Tail sub-filter obtained by dropping stage `0`. -/
theorem tail {m : ℕ} {d : Fin (m + 1) → ℕ} {g : Fin (m + 1) → ℝ[X]} {lo hi : Fin (m + 2) → ℝ}
    (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) :
    IsSequentialMinimaxFilter (Fin.tail d) (lo (0 : Fin (m + 1)).succ)
      (hi (0 : Fin (m + 1)).succ) (Fin.tail g) (Fin.tail lo) (Fin.tail hi) := by
  refine ⟨⟨rfl, rfl⟩, fun t ↦ ?_, fun t ↦ h.mem_oddPolySubspace t.succ,
    fun t q hq ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [Fin.tail]; rw [Fin.succ_castSucc]; exact h.lo_le_hi_castSucc t.succ
  · dsimp only [Fin.tail]; rw [Fin.succ_castSucc]; exact h.uniformErrOne_stage_le t.succ hq
  · dsimp only [Fin.tail]; rw [Fin.succ_castSucc]; exact h.2.2.2.2 t.succ

/-- Strict positivity of all propagated lower endpoints `0 < lo i` whenever `0 < a₀`. -/
theorem lo_pos (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (ha₀ : 0 < a₀) :
    ∀ i : Fin (T + 1), 0 < lo i := by
  induction T generalizing a₀ b₀ with
  | zero => intro i; rw [Fin.eq_zero i, h.lo_zero]; exact ha₀
  | succ m ih =>
    have hab₀ : a₀ ≤ b₀ := by simpa [h.lo_zero, h.hi_zero] using h.lo_le_hi_castSucc 0
    have hlt0 : uniformErrOne a₀ b₀ (g 0) < 1 := by
      refine uniformErrOne_lt_one_of_minimax_oddPoly (d := d 0) ha₀ hab₀ fun q hq ↦ ?_
      simpa [h.lo_zero, h.hi_zero] using h.uniformErrOne_stage_le 0 hq
    have hlo1 : 0 < lo (0 : Fin (m + 1)).succ := by
      have hmem : lo (0 : Fin (m + 1)).succ ∈ Set.Icc (lo (0 : Fin (m + 1)).succ)
          (hi (0 : Fin (m + 1)).succ) := Set.left_mem_Icc.mpr (h.lo_succ_le_hi_succ 0)
      rw [← h.image_eval_Icc 0] at hmem
      obtain ⟨x, hx, hgx⟩ := hmem
      have hx_Icc : x ∈ Set.Icc a₀ b₀ := by simpa [h.lo_zero, h.hi_zero] using hx
      linarith [(abs_sub_le_iff.mp (le_uniformErrOne (g 0) hx_Icc)).2]
    exact fun i ↦ Fin.cases (by simpa [h.lo_zero] using ha₀) (fun j ↦ ih h.tail hlo1 j) i

/-- Strict positivity of all propagated upper endpoints `0 < hi i` whenever `0 < a₀ ≤ b₀`. -/
theorem hi_pos (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀)
    (i : Fin (T + 1)) : 0 < hi i := by
  cases T with
  | zero => rw [Fin.eq_zero i, h.hi_zero]; exact ha₀.trans_le hab₀
  | succ m => exact (h.lo_pos ha₀ i).trans_le (h.lo_le_hi i)

/-- Every stage `t` starting at `0 < a₀` has stage uniform error strictly less than `1`. -/
theorem uniformErrOne_stage_lt_one (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (ha₀ : 0 < a₀)
    (t : Fin T) : uniformErrOne (lo t.castSucc) (hi t.castSucc) (g t) < 1 :=
  uniformErrOne_lt_one_of_minimax_oddPoly (h.lo_pos ha₀ t.castSucc) (h.lo_le_hi_castSucc t)
    fun _ hq ↦ h.uniformErrOne_stage_le t hq

/-- The image of `Set.Icc a₀ b₀` under `compFin g` equals
`Set.Icc (lo (Fin.last T)) (hi (Fin.last T))`. -/
theorem image_eval_compFin (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (hab₀ : a₀ ≤ b₀) :
    (fun x : ℝ ↦ (compFin g).eval x) '' Set.Icc a₀ b₀ =
      Set.Icc (lo (Fin.last T)) (hi (Fin.last T)) := by
  induction T generalizing a₀ b₀ with
  | zero => simp [h.lo_zero, h.hi_zero]
  | succ m ih =>
    have h0 : (fun x : ℝ ↦ (g 0).eval x) '' Set.Icc a₀ b₀ =
        Set.Icc (lo (0 : Fin (m + 1)).succ) (hi (0 : Fin (m + 1)).succ) := by
      simpa [h.lo_zero, h.hi_zero] using h.image_eval_Icc 0
    have hcomp : (fun x : ℝ ↦ (compFin g).eval x) '' Set.Icc a₀ b₀ =
        (fun y : ℝ ↦ (compFin (Fin.tail g)).eval y) ''
          ((fun x : ℝ ↦ (g 0).eval x) '' Set.Icc a₀ b₀) := by
      rw [Set.image_image]; simp [compFin_succ]
    rw [hcomp, h0, ih h.tail (h.lo_succ_le_hi_succ 0)]; rfl

/-- For `T = m + 1` stages, `uniformErrOne a₀ b₀ (compFin g)` equals the final stage's error on
its input interval. -/
theorem uniformErrOne_compFin_eq_last {m : ℕ} {d : Fin (m + 1) → ℕ}
    {g : Fin (m + 1) → ℝ[X]} {lo hi : Fin (m + 2) → ℝ}
    (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) :
    uniformErrOne a₀ b₀ (compFin g) =
      uniformErrOne (lo (Fin.last m).castSucc) (hi (Fin.last m).castSucc) (g (Fin.last m)) := by
  induction m generalizing a₀ b₀ with
  | zero => simp [Fin.last, h.lo_zero, h.hi_zero]
  | succ k ih =>
    have h0 : (fun x : ℝ ↦ (g 0).eval x) '' Set.Icc a₀ b₀ =
        Set.Icc (lo (0 : Fin (k + 2)).succ) (hi (0 : Fin (k + 2)).succ) := by
      simpa [h.lo_zero, h.hi_zero] using h.image_eval_Icc 0
    rw [compFin_succ, uniformErrOne_comp_eq_of_image_eq h0, ih h.tail]; rfl

/-- For `T = m + 1` stages starting from `0 < a₀`, `uniformErrOne a₀ b₀ (compFin g) < 1`. -/
theorem uniformErrOne_compFin_lt_one {m : ℕ} {d : Fin (m + 1) → ℕ}
    {g : Fin (m + 1) → ℝ[X]} {lo hi : Fin (m + 2) → ℝ}
    (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (ha₀ : 0 < a₀) :
    uniformErrOne a₀ b₀ (compFin g) < 1 := by
  rw [h.uniformErrOne_compFin_eq_last]; exact h.uniformErrOne_stage_lt_one ha₀ (Fin.last m)
end Projections
end IsSequentialMinimaxFilter

/-- Inductive existence of a sequential minimax composite odd-polynomial filter for any `T : ℕ`,
`d : Fin T → ℕ`, and `a₀ ≤ b₀`. -/
theorem exists_isSequentialMinimaxFilter_of_le {T : ℕ} (d : Fin T → ℕ) {a₀ b₀ : ℝ}
    (hab₀ : a₀ ≤ b₀) :
    ∃ (g : Fin T → ℝ[X]) (lo hi : Fin (T + 1) → ℝ),
      IsSequentialMinimaxFilter d a₀ b₀ g lo hi := by
  induction T generalizing a₀ b₀ with
  | zero =>
    exact ⟨Fin.elim0, fun _ ↦ a₀, fun _ ↦ b₀,
      ⟨rfl, rfl⟩, fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0⟩
  | succ m ih =>
    obtain ⟨g₀, hg₀_mem, hg₀_min⟩ := exists_minimax_oddPoly_Icc (d 0) hab₀
    obtain ⟨hIcc, _, ha₁b₁, _⟩ := image_eval_Icc_eq_Icc hab₀ g₀
    set a₁ := sInf ((fun x : ℝ ↦ g₀.eval x) '' Set.Icc a₀ b₀)
    set b₁ := sSup ((fun x : ℝ ↦ g₀.eval x) '' Set.Icc a₀ b₀)
    obtain ⟨g_tl, lo_tl, hi_tl, htl⟩ := ih (Fin.tail d) ha₁b₁
    refine ⟨Fin.cons g₀ g_tl, Fin.cons a₀ lo_tl, Fin.cons b₀ hi_tl, ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
    · intro t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨i, rfl⟩
      · exact hab₀
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]; exact htl.lo_le_hi_castSucc i
    · intro t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨i, rfl⟩
      · exact hg₀_mem
      · exact htl.mem_oddPolySubspace i
    · intro t q hq; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨i, rfl⟩
      · exact hg₀_min q hq
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact htl.uniformErrOne_stage_le i hq
    · intro t; rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨i, rfl⟩
      · simp [htl.lo_zero, htl.hi_zero, hIcc, ha₁b₁]
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
        exact htl.2.2.2.2 i

/-- Unconditional existence and endpoint positivity of sequential minimax composite odd-polynomial
filters on positive intervals `0 < a₀ ≤ b₀`. -/
theorem exists_isSequentialMinimaxFilter {T : ℕ} (d : Fin T → ℕ) {a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) :
    ∃ (g : Fin T → ℝ[X]) (lo hi : Fin (T + 1) → ℝ),
      IsSequentialMinimaxFilter d a₀ b₀ g lo hi ∧ ∀ i : Fin (T + 1), 0 < lo i := by
  obtain ⟨g, lo, hi, h⟩ := exists_isSequentialMinimaxFilter_of_le d hab₀
  exact ⟨g, lo, hi, h, h.lo_pos ha₀⟩

private lemma scale_Icc_to_symm_around_one {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (fun y : ℝ ↦ ((u + v) / 2)⁻¹ * y) '' Set.Icc u v =
      Set.Icc (1 - (v - u) / (v + u)) (1 + (v - u) / (v + u)) := by
  have hsum : 0 < u + v := by linarith
  have hvu : v + u = u + v := add_comm v u
  have hc : 0 < (u + v) / 2 := by linarith
  have hcu : ((u + v) / 2)⁻¹ * u = 1 - (v - u) / (v + u) := by
    rw [hvu]; field_simp [hsum.ne']; ring
  have hcv : ((u + v) / 2)⁻¹ * v = 1 + (v - u) / (v + u) := by
    rw [hvu]; field_simp [hsum.ne']; ring
  ext y; simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨?_, fun ⟨hy1, hy2⟩ ↦
    ⟨((u + v) / 2) * y, ⟨?_, ?_⟩, inv_mul_cancel_left₀ hc.ne' y⟩⟩
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    exact ⟨hcu ▸ mul_le_mul_of_nonneg_left hz1 (inv_nonneg.mpr hc.le),
      hcv ▸ mul_le_mul_of_nonneg_left hz2 (inv_nonneg.mpr hc.le)⟩
  · rw [← hcu] at hy1; have h1 := mul_le_mul_of_nonneg_left hy1 hc.le
    rwa [mul_inv_cancel_left₀ hc.ne'] at h1
  · rw [← hcv] at hy2; have h2 := mul_le_mul_of_nonneg_left hy2 hc.le
    rwa [mul_inv_cancel_left₀ hc.ne'] at h2

private lemma uniformErrOne_compFin_le_of_pos_image {m : ℕ}
    (ih : ∀ (d' : Fin (m + 1) → ℕ) (a' b' : ℝ) (g' : Fin (m + 1) → ℝ[X])
      (lo' hi' : Fin (m + 2) → ℝ),
      IsSequentialMinimaxFilter d' a' b' g' lo' hi' → 0 < a' →
      ∀ (f' : Fin (m + 1) → ℝ[X]), (∀ i, f' i ∈ oddPolySubspace (d' i)) →
      uniformErrOne a' b' (compFin g') ≤ uniformErrOne a' b' (compFin f'))
    {d : Fin (m + 2) → ℕ} {a₀ b₀ : ℝ} {g : Fin (m + 2) → ℝ[X]} {lo hi : Fin (m + 3) → ℝ}
    (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (ha₀ : 0 < a₀)
    {f : Fin (m + 2) → ℝ[X]} (hf : ∀ t, f t ∈ oddPolySubspace (d t))
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (himg : (fun x : ℝ ↦ (f 0).eval x) '' Set.Icc a₀ b₀ = Set.Icc u v) :
    uniformErrOne a₀ b₀ (compFin g) ≤ uniformErrOne a₀ b₀ (compFin f) := by
  let c : ℝ := (u + v) / 2
  let r : ℝ := (v - u) / (v + u)
  have hc : 0 < c := by dsimp [c]; linarith
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  let f₀' : ℝ[X] := c⁻¹ • f 0
  let f₁' : ℝ[X] := (f 1).comp (C c * X)
  let f_tl' : Fin (m + 1) → ℝ[X] := Fin.cons f₁' (Fin.tail (Fin.tail f))
  have hf₀'_mem : f₀' ∈ oddPolySubspace (d 0) := smul_mem_oddPolySubspace c⁻¹ (hf 0)
  have hf_tl'_mem : ∀ i : Fin (m + 1), f_tl' i ∈ oddPolySubspace (Fin.tail d i) := fun i ↦
    Fin.cases (comp_C_mul_X_mem_oddPolySubspace (hf 1) c) (fun j ↦ hf j.succ.succ) i
  have hcomp_eq : (compFin f_tl').comp f₀' = compFin f := by
    have h10 : f₁'.comp f₀' = (f 1).comp (f 0) := by
      dsimp [f₁', f₀']
      rw [smul_eq_C_mul, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hc.ne', C_1, one_mul]
    have hftail : Fin.tail f = Fin.cons (f 1) (Fin.tail (Fin.tail f)) := by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [compFin_succ f, hftail]; simp only [f_tl', compFin_cons, comp_assoc, h10]
  have hf₀'_img : (fun x : ℝ ↦ f₀'.eval x) '' Set.Icc a₀ b₀ = Set.Icc (1 - r) (1 + r) := by
    have hscale : (fun x : ℝ ↦ f₀'.eval x) '' Set.Icc a₀ b₀ =
        (fun y : ℝ ↦ c⁻¹ * y) '' ((fun x : ℝ ↦ (f 0).eval x) '' Set.Icc a₀ b₀) := by
      rw [Set.image_image]; simp [f₀', eval_smul]
    rw [hscale, himg]; exact scale_Icc_to_symm_around_one hu huv
  have hf₀'_err : uniformErrOne a₀ b₀ f₀' ≤ r := by
    refine uniformErrOne_le hr_nn fun x hx ↦ ?_
    have hmem : f₀'.eval x ∈ Set.Icc (1 - r) (1 + r) := hf₀'_img ▸ ⟨x, hx, rfl⟩
    exact abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hg₀_err : uniformErrOne a₀ b₀ (g 0) ≤ r := by
    have hmin0 : uniformErrOne a₀ b₀ (g 0) ≤ uniformErrOne a₀ b₀ f₀' := by
      simpa [h.lo_zero, h.hi_zero] using h.uniformErrOne_stage_le 0 hf₀'_mem
    exact hmin0.trans hf₀'_err
  have hg₀_img : (fun x : ℝ ↦ (g 0).eval x) '' Set.Icc a₀ b₀ =
      Set.Icc (lo (0 : Fin (m + 2)).succ) (hi (0 : Fin (m + 2)).succ) := by
    simpa [h.lo_zero, h.hi_zero] using h.image_eval_Icc 0
  have hsub : Set.Icc (lo (0 : Fin (m + 2)).succ) (hi (0 : Fin (m + 2)).succ) ⊆
      Set.Icc (1 - r) (1 + r) := by
    rw [← hg₀_img]; rintro _ ⟨x, hx, rfl⟩
    have hb := abs_sub_le_iff.mp ((le_uniformErrOne (g 0) hx).trans hg₀_err)
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hlo1_le_hi1 : lo (0 : Fin (m + 2)).succ ≤ hi (0 : Fin (m + 2)).succ :=
    h.lo_succ_le_hi_succ 0
  calc uniformErrOne a₀ b₀ (compFin g)
      = uniformErrOne (lo (0 : Fin (m + 2)).succ) (hi (0 : Fin (m + 2)).succ)
          (compFin (Fin.tail g)) := by
          rw [compFin_succ, uniformErrOne_comp_eq_of_image_eq hg₀_img]
    _ ≤ uniformErrOne (lo (0 : Fin (m + 2)).succ) (hi (0 : Fin (m + 2)).succ)
          (compFin f_tl') := ih _ _ _ _ _ _ h.tail (h.lo_pos ha₀ _) _ hf_tl'_mem
    _ ≤ uniformErrOne (1 - r) (1 + r) (compFin f_tl') :=
          uniformErrOne_mono_Icc (hsub (Set.left_mem_Icc.mpr hlo1_le_hi1)).1
            (hsub (Set.right_mem_Icc.mpr hlo1_le_hi1)).2 _
    _ = uniformErrOne a₀ b₀ ((compFin f_tl').comp f₀') :=
          (uniformErrOne_comp_eq_of_image_eq hf₀'_img _).symm
    _ = uniformErrOne a₀ b₀ (compFin f) := by rw [hcomp_eq]

/-- **Global minimax optimality of sequential minimax composite odd-polynomial filters**
(Lee--Lee--No--Kim 2022; Kang--Han--Groudiev--Yang 2025): for every `T : ℕ`, stage degree profile
`d : Fin T → ℕ`, positive lower endpoint `0 < a₀`, sequential minimax filter `(g, lo, hi)` on
`[a₀, b₀]`, and arbitrary competing odd polynomial sequence `f : Fin T → ℝ[X]` with
`∀ t, f t ∈ oddPolySubspace (d t)`, one has
`uniformErrOne a₀ b₀ (compFin g) ≤ uniformErrOne a₀ b₀ (compFin f)`. -/
theorem IsSequentialMinimaxFilter.uniformErrOne_compFin_le {T : ℕ} {d : Fin T → ℕ}
    {a₀ b₀ : ℝ} {g : Fin T → ℝ[X]} {lo hi : Fin (T + 1) → ℝ}
    (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (ha₀ : 0 < a₀)
    {f : Fin T → ℝ[X]} (hf : ∀ t : Fin T, f t ∈ oddPolySubspace (d t)) :
    uniformErrOne a₀ b₀ (compFin g) ≤ uniformErrOne a₀ b₀ (compFin f) := by
  induction T generalizing a₀ b₀ with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      rw [compFin_one, compFin_one]
      simpa [h.lo_zero, h.hi_zero] using h.uniformErrOne_stage_le 0 (hf 0)
    | succ m =>
      have hab₀ : a₀ ≤ b₀ := by simpa [h.lo_zero, h.hi_zero] using h.lo_le_hi_castSucc 0
      obtain ⟨hIcc, _, huv, _⟩ := image_eval_Icc_eq_Icc hab₀ (f 0)
      set u := sInf ((fun x : ℝ ↦ (f 0).eval x) '' Set.Icc a₀ b₀)
      set v := sSup ((fun x : ℝ ↦ (f 0).eval x) '' Set.Icc a₀ b₀)
      rcases lt_or_ge 0 u with hu_pos | hu_nonpos
      · exact uniformErrOne_compFin_le_of_pos_image
          (fun _ _ _ _ _ _ h' ha' _ hf' ↦ ih h' ha' hf') h ha₀ hf hu_pos huv hIcc
      · rcases lt_or_ge v 0 with hv_neg | hv_nonneg
        · let f'' : Fin (m + 2) → ℝ[X] :=
            Fin.cons (-f 0) (Fin.cons (-f 1) (Fin.tail (Fin.tail f)))
          have hf'' : ∀ t, f'' t ∈ oddPolySubspace (d t) := fun t ↦
            Fin.cases (neg_mem_oddPolySubspace (hf 0))
              (fun i ↦ Fin.cases (neg_mem_oddPolySubspace (hf 1)) (fun j ↦ hf j.succ.succ) i) t
          have hcomp_neg : compFin f'' = compFin f := by
            have hf1_odd : (f 1).IsOdd := (mem_oddPolySubspace_iff.mp (hf 1)).2
            have h10 : (-f 1).comp (-f 0) = (f 1).comp (f 0) := by
              rw [← hf1_odd.comp_neg_X, comp_assoc, neg_comp, X_comp, neg_neg]
            have hftail : Fin.tail f = Fin.cons (f 1) (Fin.tail (Fin.tail f)) := by
              ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
            rw [compFin_succ f, hftail]
            simp only [f'', compFin_succ, Fin.tail_cons, Fin.cons_zero, comp_assoc, h10]
          have himg_neg : (fun x : ℝ ↦ (f'' 0).eval x) '' Set.Icc a₀ b₀ = Set.Icc (-v) (-u) := by
            have h1 : (fun x : ℝ ↦ (-f 0).eval x) '' Set.Icc a₀ b₀ =
                Neg.neg '' ((fun x : ℝ ↦ (f 0).eval x) '' Set.Icc a₀ b₀) := by
              rw [Set.image_image]; simp
            change (fun x : ℝ ↦ (-f 0).eval x) '' Set.Icc a₀ b₀ = Set.Icc (-v) (-u)
            rw [h1, hIcc, Set.image_neg_Icc]
          rw [← hcomp_neg]
          exact uniformErrOne_compFin_le_of_pos_image
            (fun _ _ _ _ _ _ h' ha' _ hf' ↦ ih h' ha' hf') h ha₀ hf''
            (neg_pos.mpr hv_neg) (neg_le_neg huv) himg_neg
        · have h0_mem : (0 : ℝ) ∈ (fun x : ℝ ↦ (f 0).eval x) '' Set.Icc a₀ b₀ :=
            hIcc.symm ▸ ⟨hu_nonpos, hv_nonneg⟩
          obtain ⟨x₀, hx₀, hfx₀⟩ := h0_mem
          dsimp only at hfx₀
          have htail_odd : (compFin (Fin.tail f)).IsOdd :=
            isOdd_compFin fun i ↦ (mem_oddPolySubspace_iff.mp (hf i.succ)).2
          have heval0 : (compFin f).eval x₀ = 0 := by
            rw [compFin_succ, eval_comp, hfx₀, htail_odd.eval_zero]
          have h1_le : 1 ≤ uniformErrOne a₀ b₀ (compFin f) := by
            have hle := le_uniformErrOne (compFin f) hx₀
            rw [heval0] at hle; norm_num at hle; exact hle
          exact (h.uniformErrOne_compFin_lt_one ha₀).le.trans h1_le

/-- Degree-monotonicity extension of `uniformErrOne_compFin_le` when `d' t ≤ d t`. -/
theorem IsSequentialMinimaxFilter.uniformErrOne_compFin_le_of_le {T : ℕ} {d d' : Fin T → ℕ}
    {a₀ b₀ : ℝ} {g : Fin T → ℝ[X]} {lo hi : Fin (T + 1) → ℝ}
    (h : IsSequentialMinimaxFilter d a₀ b₀ g lo hi) (ha₀ : 0 < a₀)
    (hd : ∀ t : Fin T, d' t ≤ d t)
    {f : Fin T → ℝ[X]} (hf : ∀ t : Fin T, f t ∈ oddPolySubspace (d' t)) :
    uniformErrOne a₀ b₀ (compFin g) ≤ uniformErrOne a₀ b₀ (compFin f) :=
  h.uniformErrOne_compFin_le ha₀ fun t ↦ oddPolySubspace_mono (hd t) (hf t)

/-- Joint monotonicity of the optimal composite minimax error under `[a₁, b₁] ⊆ [a₂, b₂]` and
`d₂ t ≤ d₁ t`. -/
theorem IsSequentialMinimaxFilter.uniformErrOne_compFin_mono {T : ℕ} {d₁ d₂ : Fin T → ℕ}
    {a₁ b₁ a₂ b₂ : ℝ} {g₁ g₂ : Fin T → ℝ[X]} {lo₁ hi₁ lo₂ hi₂ : Fin (T + 1) → ℝ}
    (h₁ : IsSequentialMinimaxFilter d₁ a₁ b₁ g₁ lo₁ hi₁)
    (h₂ : IsSequentialMinimaxFilter d₂ a₂ b₂ g₂ lo₂ hi₂)
    (ha₂ : 0 < a₂) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (hd : ∀ t : Fin T, d₂ t ≤ d₁ t) :
    uniformErrOne a₁ b₁ (compFin g₁) ≤ uniformErrOne a₂ b₂ (compFin g₂) :=
  (h₁.uniformErrOne_compFin_le_of_le (ha₂.trans_le ha) hd
    (fun t ↦ h₂.mem_oddPolySubspace t)).trans (uniformErrOne_mono_Icc ha hb (compFin g₂))

/-- Any two sequential minimax filters for the same `(d, a₀, b₀)` with `0 < a₀` achieve the exact
same composite uniform error. -/
theorem IsSequentialMinimaxFilter.uniformErrOne_compFin_eq {T : ℕ} {d : Fin T → ℕ}
    {a₀ b₀ : ℝ} {g₁ g₂ : Fin T → ℝ[X]} {lo₁ hi₁ lo₂ hi₂ : Fin (T + 1) → ℝ}
    (h₁ : IsSequentialMinimaxFilter d a₀ b₀ g₁ lo₁ hi₁)
    (h₂ : IsSequentialMinimaxFilter d a₀ b₀ g₂ lo₂ hi₂) (ha₀ : 0 < a₀) :
    uniformErrOne a₀ b₀ (compFin g₁) = uniformErrOne a₀ b₀ (compFin g₂) :=
  le_antisymm (h₁.uniformErrOne_compFin_le ha₀ fun t ↦ h₂.mem_oddPolySubspace t)
    (h₂.uniformErrOne_compFin_le ha₀ fun t ↦ h₁.mem_oddPolySubspace t)

/-- Uniform-degree specialization of `exists_isSequentialMinimaxFilter`. -/
theorem exists_isSequentialMinimaxFilter_const (T d₀ : ℕ) {a₀ b₀ : ℝ}
    (ha₀ : 0 < a₀) (hab₀ : a₀ ≤ b₀) :
    ∃ (g : Fin T → ℝ[X]) (lo hi : Fin (T + 1) → ℝ),
      IsSequentialMinimaxFilter (fun _ : Fin T ↦ d₀) a₀ b₀ g lo hi ∧
        ∀ i : Fin (T + 1), 0 < lo i :=
  exists_isSequentialMinimaxFilter (fun _ ↦ d₀) ha₀ hab₀

/-- Uniform-degree specialization of `uniformErrOne_compFin_le`. -/
theorem IsSequentialMinimaxFilter.uniformErrOne_compFin_le_const {T d₀ : ℕ}
    {a₀ b₀ : ℝ} {g : Fin T → ℝ[X]} {lo hi : Fin (T + 1) → ℝ}
    (h : IsSequentialMinimaxFilter (fun _ : Fin T ↦ d₀) a₀ b₀ g lo hi) (ha₀ : 0 < a₀)
    {f : Fin T → ℝ[X]} (hf : ∀ t : Fin T, f t ∈ oddPolySubspace d₀) :
    uniformErrOne a₀ b₀ (compFin g) ≤ uniformErrOne a₀ b₀ (compFin f) :=
  h.uniformErrOne_compFin_le ha₀ hf
end SequentialMinimax

/-! ### 4. Explicit optimal filters and hypothesis-sharpness counterexamples -/

section WitnessesAndSharpness

private lemma image_four_thirds_X_half_one :
    (fun x : ℝ ↦ (C (4 / 3 : ℝ) * X).eval x) '' Set.Icc (1 / 2 : ℝ) 1 =
      Set.Icc (2 / 3 : ℝ) (4 / 3) := by
  ext y; simp only [Set.mem_image, Set.mem_Icc, eval_mul, eval_C, eval_X]
  refine ⟨?_, fun ⟨hy1, hy2⟩ ↦ ⟨(3 / 4 : ℝ) * y, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩

/-- Explicit `T = 1, d = 0` sequential minimax filter `(4 / 3) * X` on `[1 / 2, 1]`. -/
theorem isSequentialMinimaxFilter_linear_half_one :
    IsSequentialMinimaxFilter (fun _ : Fin 1 ↦ 0) (1 / 2) 1
      (fun _ : Fin 1 ↦ C (4 / 3 : ℝ) * X)
      (Fin.cons (1 / 2 : ℝ) (fun _ : Fin 1 ↦ 2 / 3))
      (Fin.cons (1 : ℝ) (fun _ : Fin 1 ↦ 4 / 3)) := by
  have hc : (C (4 / 3 : ℝ) * X : ℝ[X]) = C (2 / ((1 / 2 : ℝ) + 1)) * X := by congr 2; norm_num
  refine ⟨⟨rfl, rfl⟩, fun t ↦ ?_, fun _ ↦ C_mul_X_mem_oddPolySubspace 0 (4 / 3),
    fun t q hq ↦ ?_, fun t ↦ ?_⟩
  · rw [Fin.eq_zero t]; norm_num
  · rw [Fin.eq_zero t, hc]
    simpa using (minimax_oddPolySubspace_zero (a := 1 / 2) (b := 1) (by norm_num)
      (by norm_num)).1 q hq
  · rw [Fin.eq_zero t]; exact ⟨by simpa using image_four_thirds_X_half_one, by norm_num⟩

/-- Exact minimax error `1 / 3` of `(4 / 3) * X` on `[1 / 2, 1]`. -/
theorem uniformErrOne_linear_half_one :
    uniformErrOne (1 / 2) 1 (compFin (fun _ : Fin 1 ↦ C (4 / 3 : ℝ) * X)) = 1 / 3 := by
  have hc : (C (4 / 3 : ℝ) * X : ℝ[X]) = C (2 / ((1 / 2 : ℝ) + 1)) * X := by congr 2; norm_num
  rw [compFin_one, hc, uniformErrOne_C_two_div_add_mul_X (by norm_num) (by norm_num)]; norm_num

/-- Uniqueness of the optimal linear odd filter on `[1 / 2, 1]`: every `q ∈ oddPolySubspace 0`
satisfying `uniformErrOne (1 / 2) 1 q ≤ 1 / 3` equals `C (4 / 3) * X`. -/
theorem eq_four_thirds_X_of_minimax_half_one {q : ℝ[X]} (hq : q ∈ oddPolySubspace 0)
    (herr : uniformErrOne (1 / 2) 1 q ≤ 1 / 3) : q = C (4 / 3 : ℝ) * X := by
  have h1 := (minimax_oddPolySubspace_zero (a := 1 / 2) (b := 1) (by norm_num)
    (by norm_num)).2 (by norm_num) q hq (by convert herr using 1; norm_num)
  convert h1 using 2; norm_num

/-- Multi-stage strict improvement witness (`T = 2`, `d = ![0, 1]`): composing `(4 / 3) * X` with
`(3 / 2) * X - (1 / 2) * X ^ 3 ∈ oddPolySubspace 1` achieves error `≤ 5 / 27 < 1 / 3`. -/
theorem uniformErrOne_cubic_comp_linear_half_one_lt :
    let p₁ : ℝ[X] := C (3 / 2 : ℝ) * X - C (1 / 2 : ℝ) * X ^ 3
    p₁ ∈ oddPolySubspace 1 ∧
      uniformErrOne (1 / 2) 1 (compFin (Fin.cons (C (4 / 3 : ℝ) * X) (fun _ : Fin 1 ↦ p₁))) ≤
        5 / 27 ∧ (5 / 27 : ℝ) < 1 / 3 := by
  intro p₁
  have hp₁_mem : p₁ ∈ oddPolySubspace 1 := by
    dsimp [p₁]; rw [sub_eq_add_neg]
    refine add_mem_oddPolySubspace (C_mul_X_mem_oddPolySubspace 1 (3 / 2)) ?_
    refine neg_mem_oddPolySubspace (C_mul_mem_oddPolySubspace (1 / 2) ?_)
    simpa using X_pow_two_mul_add_one_mem_oddPolySubspace (d := 1) (k := 1) le_rfl
  refine ⟨hp₁_mem, ?_, by norm_num⟩
  rw [compFin_cons, compFin_one, uniformErrOne_comp_eq_of_image_eq image_four_thirds_X_half_one]
  refine uniformErrOne_le (by norm_num) fun y hy ↦ ?_
  have hfac : p₁.eval y - 1 = -((1 / 2 : ℝ) * (y - 1) ^ 2 * (y + 2)) := by
    dsimp [p₁]; simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]; ring
  rw [hfac, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (by linarith [hy.1]))]
  have hsq : (y - 1) ^ 2 ≤ 1 / 9 := by nlinarith [hy.1, hy.2]
  have hy2 : y + 2 ≤ 10 / 3 := by linarith [hy.2]
  nlinarith

/-- Any sequential minimax filter of profile `(0, 1)` on `[1 / 2, 1]` achieves composite uniform
error at most `5 / 27` (strictly below `1 / 3`). -/
theorem uniformErrOne_minimax_zero_one_half_one_le {g : Fin 2 → ℝ[X]} {lo hi : Fin 3 → ℝ}
    (hg : IsSequentialMinimaxFilter ![0, 1] (1 / 2) 1 g lo hi) :
    uniformErrOne (1 / 2) 1 (compFin g) ≤ 5 / 27 := by
  let p₁ : ℝ[X] := C (3 / 2 : ℝ) * X - C (1 / 2 : ℝ) * X ^ 3
  have hf : ∀ t : Fin 2,
      (Fin.cons (C (4 / 3 : ℝ) * X) (fun _ : Fin 1 ↦ p₁) : Fin 2 → ℝ[X]) t ∈
        oddPolySubspace ((![0, 1] : Fin 2 → ℕ) t) := fun t ↦ by
    fin_cases t
    · exact C_mul_X_mem_oddPolySubspace 0 (4 / 3)
    · exact uniformErrOne_cubic_comp_linear_half_one_lt.1
  exact (hg.uniformErrOne_compFin_le (by norm_num) hf).trans
    uniformErrOne_cubic_comp_linear_half_one_lt.2.1

/-- **Hypothesis-sharpness counterexample (oddness required)**: `1 : ℝ[X]` has degree `0 ≤ 1` and
is not odd, and its uniform error `0` on `[1 / 2, 1]` strictly beats `1 / 3`. -/
theorem uniformErrOne_one_lt_minimax_oddPoly_half_one :
    (1 : ℝ[X]).natDegree ≤ 2 * 0 + 1 ∧ ¬ (1 : ℝ[X]).IsOdd ∧
      uniformErrOne (1 / 2) 1 (1 : ℝ[X]) <
        uniformErrOne (1 / 2) 1 (compFin (fun _ : Fin 1 ↦ C (4 / 3 : ℝ) * X)) := by
  refine ⟨by simp, not_isOdd_one, ?_⟩
  rw [uniformErrOne_one, uniformErrOne_linear_half_one]; norm_num

/-- **Hypothesis-sharpness counterexample (positivity `0 < a₀` required)**: whenever
`a₀ ≤ 0 ≤ b₀` and `T = m + 1 ≥ 1`, every composite odd polynomial `compFin f` satisfies
`1 ≤ uniformErrOne a₀ b₀ (compFin f)`. -/
theorem one_le_uniformErrOne_compFin_of_zero_mem_Icc {m : ℕ} {a₀ b₀ : ℝ}
    (ha₀ : a₀ ≤ 0) (hb₀ : 0 ≤ b₀) {f : Fin (m + 1) → ℝ[X]}
    (hf : ∀ t : Fin (m + 1), (f t).IsOdd) :
    1 ≤ uniformErrOne a₀ b₀ (compFin f) := by
  have heval : (compFin f).eval 0 = 0 := (isOdd_compFin hf).eval_zero
  have hle := le_uniformErrOne (compFin f) ⟨ha₀, hb₀⟩
  rw [heval] at hle; norm_num at hle; exact hle
end WitnessesAndSharpness
end Polynomial
