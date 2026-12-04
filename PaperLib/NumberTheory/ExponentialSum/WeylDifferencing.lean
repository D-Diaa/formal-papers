module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic

import PaperLib.Algebra.Group.ForwardDifference
import PaperLib.NumberTheory.Analytic.FareyArcs.Basic

/-!
# Weyl Differencing for Polynomial Exponential Sums

This module develops shift-tuple specializations and polynomial degree reduction for multi-increment
forward difference operators `TauCeti.fwdDiffList`, shrunk integer Weyl intervals
`CircleMethod.weylInterval`, the sharp linear exponential sum bound `Real.linearExpBound` bridged to
`Real.distInt` and `Real.expSumCap`, and Weyl's differencing inequality for `CircleMethod.stdExp` in
both unfolded and sign-folded forms together with its sharp specialization to real polynomials.

## Main declarations

* `TauCeti.fwdDiffList_ofFn_zero`, `TauCeti.fwdDiffList_ofFn_succ`,
  `TauCeti.fwdDiffList_ofFn_const`, `TauCeti.fwdDiffList_intCast_comp`,
  `TauCeti.fwdDiffList_ofFn_intCast_comp`: shift-tuple recursion, constant-tuple iteration, and
  integer-cast intertwining for `TauCeti.fwdDiffList`.
* `TauCeti.exists_fwdDiffList_eq_descFactorial_mul_prod_add_sum`,
  `Polynomial.exists_fwdDiffList_eval_eq`, `Polynomial.fwdDiffList_eval_eq_of_length_eq`,
  `Polynomial.exists_fwdDiffList_eval_intCast_eq`, `Polynomial.exists_fwdDiffList_ofFn_eval_eq`,
  `Polynomial.fwdDiffList_ofFn_eval_eq`, `Polynomial.exists_fwdDiffList_ofFn_eval_intCast_eq`:
  polynomial degree reduction under `TauCeti.fwdDiffList` along lists and shift tuples.
* `CircleMethod.stdExp_eq_coe_fourierChar`, `Real.distInt_eq_norm_unitAddCircle`: bridges from
  `CircleMethod.stdExp` and `Real.distInt` to `Real.fourierChar` and the norm on `UnitAddCircle`.
* `CircleMethod.weylIntervalBounds`, `CircleMethod.weylInterval`,
  `CircleMethod.card_weylInterval_le`: shrunk Weyl interval endpoints and finite integer intervals.
* `Real.linearExpBound`, `Real.linearExpBound_le_expSumCap`,
  `Real.linearExpBound_natCast_mul_of_irrational`: sharp piecewise linear exponential sum bound,
  comparison with `Real.expSumCap`, and irrational-multiple evaluation.
* `CircleMethod.norm_sum_stdExp_sq_le`, `CircleMethod.norm_sum_stdExp_sq_le_add_two_mul`,
  `CircleMethod.norm_sum_stdExp_pow_two_pow_le_Ico`,
  `CircleMethod.norm_sum_stdExp_pow_two_pow_le`,
  `CircleMethod.norm_sum_stdExp_pow_two_pow_le_folded`,
  `CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound`,
  `Polynomial.norm_sum_stdExp_pow_le_sharp`,
  `Polynomial.norm_sum_stdExp_pow_le_sharp_of_irrational`: single-step, iterated, linear, and sharp
  polynomial Weyl differencing inequalities.
-/

@[expose] public section

section ForwardDiffTupleHelpers

namespace TauCeti

open scoped fwdDiff

section Monoid

variable {M G : Type*} [AddCommMonoid M] [AddCommGroup G]

/-- Along the empty shift tuple `h : Fin 0 → M`, `TauCeti.fwdDiffList` is the identity on
`M → G`. -/
theorem fwdDiffList_ofFn_zero (h : Fin 0 → M) (f : M → G) :
    fwdDiffList (List.ofFn h) f = f := by
  rw [List.ofFn_zero, fwdDiffList_nil]

/-- Peeling the initial shift `h 0` in `TauCeti.fwdDiffList (List.ofFn h)` applies `fwdDiff (h 0)`
inside the remaining tail shifts `Fin.tail h`. -/
theorem fwdDiffList_ofFn_succ {r : ℕ} (h : Fin (r + 1) → M) (f : M → G) :
    fwdDiffList (List.ofFn h) f = fwdDiffList (List.ofFn (Fin.tail h)) (fwdDiff (h 0) f) := by
  rw [List.ofFn_succ, fwdDiffList_cons, fwdDiff_fwdDiffList_comm]
  rfl

/-- Along a constant shift tuple `fun _ : Fin r ↦ h₀`, `TauCeti.fwdDiffList` coincides with the
`r`-fold iterate `(fwdDiff h₀)^[r]`. -/
theorem fwdDiffList_ofFn_const (r : ℕ) (h₀ : M) (f : M → G) :
    fwdDiffList (List.ofFn (fun _ : Fin r ↦ h₀)) f = (fwdDiff h₀)^[r] f := by
  rw [List.ofFn_const, fwdDiffList_replicate]

/-- Multi-increment forward differencing along an integer list `l : List ℤ` commutes with
precomposition by `Int.cast : ℤ → R`. -/
theorem fwdDiffList_intCast_comp {R : Type*} [AddCommGroupWithOne R] (l : List ℤ) (F : R → G)
    (j : ℤ) :
    fwdDiffList l (fun k : ℤ ↦ F (k : R)) j =
      fwdDiffList (l.map (Int.cast : ℤ → R)) F (j : R) :=
  congr_fun (fwdDiffList_comp_addMonoidHom l F (Int.castAddHom R)) j

/-- Multi-increment forward differencing along an integer shift tuple `h : Fin r → ℤ` commutes with
precomposition by `Int.cast : ℤ → R`. -/
theorem fwdDiffList_ofFn_intCast_comp {R : Type*} [AddCommGroupWithOne R] {r : ℕ} (h : Fin r → ℤ)
    (F : R → G) (j : ℤ) :
    fwdDiffList (List.ofFn h) (fun k : ℤ ↦ F (k : R)) j =
      fwdDiffList (List.ofFn (fun i ↦ (h i : R))) F (j : R) := by
  rw [fwdDiffList_intCast_comp, List.map_ofFn]
  rfl

end Monoid

end TauCeti

end ForwardDiffTupleHelpers

section PolynomialDifferences

open Finset Polynomial
open scoped fwdDiff

variable {R : Type*} [CommRing R]

private lemma fwdDiff_pow_eq_sum_range (h : R) (m : ℕ) (x : R) :
    fwdDiff h (fun y : R ↦ y ^ m) x =
      ∑ i ∈ range m, ((m.choose i : R) * h ^ (m - i)) * x ^ i := by
  rw [fwdDiff_apply, add_pow, sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
    Nat.cast_one, mul_one, add_sub_cancel_right]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma exists_fwdDiff_sum (h : R) (d : ℕ) (c : ℕ → R) :
    ∃ c' : ℕ → R, ∀ x : R,
      fwdDiff h (fun y : R ↦ ∑ k ∈ range (d + 1), c k * y ^ k) x =
        ∑ i ∈ range d, c' i * x ^ i := by
  refine ⟨fun i ↦ ∑ k ∈ Ico (i + 1) (d + 1), c k * ((k.choose i : R) * h ^ (k - i)), fun x ↦ ?_⟩
  have h1 : fwdDiff h (fun y : R ↦ ∑ k ∈ range (d + 1), c k * y ^ k) x =
      ∑ k ∈ range (d + 1), c k * fwdDiff h (fun y : R ↦ y ^ k) x := by
    simp only [fwdDiff_apply, ← sum_sub_distrib, ← mul_sub]
  rw [h1]
  simp_rw [fwdDiff_pow_eq_sum_range, mul_sum, sum_mul]
  have h2 : (∑ k ∈ range (d + 1), ∑ i ∈ range k, c k * ((k.choose i : R) * h ^ (k - i) * x ^ i)) =
      ∑ k ∈ range (d + 1), ∑ i ∈ range d,
        if i < k then c k * ((k.choose i : R) * h ^ (k - i)) * x ^ i else 0 := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hfilt : (range d).filter (fun i ↦ i < k) = range k := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, hfilt]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [h2, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  omega

private lemma exists_fwdDiff_pow_add (h α : R) (d : ℕ) (c : ℕ → R) :
    ∃ c' : ℕ → R, ∀ x : R,
      fwdDiff h (fun y : R ↦ α * y ^ (d + 1) + ∑ i ∈ range (d + 1), c i * y ^ i) x =
        (((d + 1 : ℕ) : R) * h * α) * x ^ d + ∑ i ∈ range d, c' i * x ^ i := by
  obtain ⟨c₁, hc₁⟩ := exists_fwdDiff_sum h d c
  refine ⟨fun i ↦ α * (((d + 1).choose i : R) * h ^ (d + 1 - i)) + c₁ i, fun x ↦ ?_⟩
  have hsplit : fwdDiff h (fun y : R ↦ α * y ^ (d + 1) + ∑ i ∈ range (d + 1), c i * y ^ i) x =
      α * fwdDiff h (fun y : R ↦ y ^ (d + 1)) x +
        fwdDiff h (fun y : R ↦ ∑ i ∈ range (d + 1), c i * y ^ i) x := by
    simp only [fwdDiff_apply]
    ring
  have hpow : fwdDiff h (fun y : R ↦ y ^ (d + 1)) x = ((d + 1 : ℕ) : R) * h * x ^ d +
      ∑ i ∈ range d, (((d + 1).choose i : R) * h ^ (d + 1 - i)) * x ^ i := by
    rw [fwdDiff_pow_eq_sum_range h (d + 1) x, sum_range_succ, Nat.add_sub_cancel_left, pow_one,
      Nat.choose_succ_self_right, add_comm]
  rw [hsplit, hpow, hc₁ x, mul_add, mul_sum, add_assoc, ← sum_add_distrib]
  exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun _ _ ↦ by ring)

private lemma succ_descFactorial_self : ∀ r : ℕ, (r + 1).descFactorial r = (r + 1).factorial
  | 0 => rfl
  | r + 1 => by
      rw [Nat.succ_descFactorial_succ, succ_descFactorial_self r, Nat.factorial_succ (r + 1)]

private lemma eval_eq_lead_add_sum {P : R[X]} {d : ℕ} (hP : P.natDegree ≤ d) (x : R) :
    P.eval x = P.coeff d * x ^ d + ∑ i ∈ range d, P.coeff i * x ^ i := by
  rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hP), sum_range_succ, add_comm]

namespace TauCeti

/-- Polynomial degree reduction under multi-increment forward differencing along a list `l : List R`
of length `l.length ≤ d`: applying `TauCeti.fwdDiffList l` to `y ↦ α * y ^ d + ∑ i < d, c i * y ^ i`
isolates the leading term `(d.descFactorial l.length) * l.prod * α * x ^ (d - l.length)` up to a
polynomial of degree strictly less than `d - l.length`. -/
theorem exists_fwdDiffList_eq_descFactorial_mul_prod_add_sum {d : ℕ} {l : List R}
    (hl : l.length ≤ d) (α : R) (c : ℕ → R) :
    ∃ c' : ℕ → R, ∀ x : R,
      fwdDiffList l (fun y : R ↦ α * y ^ d + ∑ i ∈ range d, c i * y ^ i) x =
        (d.descFactorial l.length : R) * l.prod * α * x ^ (d - l.length) +
          ∑ i ∈ range (d - l.length), c' i * x ^ i := by
  induction l generalizing d α c with
  | nil =>
    refine ⟨c, fun x ↦ ?_⟩
    simp
  | cons h₀ l ih =>
    cases d with
    | zero =>
      simp only [List.length_cons] at hl
      omega
    | succ d =>
      simp only [List.length_cons] at hl
      obtain ⟨c₁, hc₁⟩ := exists_fwdDiff_pow_add h₀ α d c
      obtain ⟨c', hc'⟩ := ih (Nat.le_of_succ_le_succ hl) (((d + 1 : ℕ) : R) * h₀ * α) c₁
      refine ⟨c', fun x ↦ ?_⟩
      rw [fwdDiffList_cons, fwdDiff_fwdDiffList_comm, funext hc₁, hc' x, List.length_cons,
        Nat.succ_sub_succ_eq_sub, List.prod_cons, Nat.succ_descFactorial_succ]
      push_cast
      ring

end TauCeti

namespace Polynomial

/-- For any polynomial `P : R[X]` of degree at most `d` and any list `l : List R` of length at most
`d`, the multi-increment forward difference `TauCeti.fwdDiffList l (fun y ↦ P.eval y)` has leading
term `(d.descFactorial l.length) * l.prod * P.coeff d * x ^ (d - l.length)` plus lower-order terms
of degree strictly less than `d - l.length`. -/
theorem exists_fwdDiffList_eval_eq {P : R[X]} {d : ℕ} {l : List R} (hl : l.length ≤ d)
    (hP : P.natDegree ≤ d) :
    ∃ c : ℕ → R, ∀ x : R,
      TauCeti.fwdDiffList l (fun y : R ↦ P.eval y) x =
        (d.descFactorial l.length : R) * l.prod * P.coeff d * x ^ (d - l.length) +
          ∑ i ∈ range (d - l.length), c i * x ^ i := by
  rw [_root_.funext fun y ↦ eval_eq_lead_add_sum hP y]
  exact TauCeti.exists_fwdDiffList_eq_descFactorial_mul_prod_add_sum hl (P.coeff d)
    (fun i ↦ P.coeff i)

/-- For any polynomial `P : R[X]` of degree at most `d` and any list `l : List R` of length `d`, the
`d`-increment forward difference `TauCeti.fwdDiffList l (fun y ↦ P.eval y)` is the constant function
`(d.factorial : R) * l.prod * P.coeff d`. -/
theorem fwdDiffList_eval_eq_of_length_eq {P : R[X]} {d : ℕ} {l : List R} (hl : l.length = d)
    (hP : P.natDegree ≤ d) (x : R) :
    TauCeti.fwdDiffList l (fun y : R ↦ P.eval y) x =
      (d.factorial : R) * l.prod * P.coeff d := by
  obtain ⟨c, hc⟩ := P.exists_fwdDiffList_eval_eq hl.le hP
  have hx := hc x
  rwa [hl, Nat.sub_self, Nat.descFactorial_self, pow_zero, mul_one, sum_range_zero, add_zero] at hx

/-- For any polynomial `P : R[X]` of degree at most `d` (`1 ≤ d`) and any integer list `l : List ℤ`
of length `d - 1`, the `(d - 1)`-increment forward difference of `k ↦ P.eval (k : R)` on `ℤ` is
affine linear in `j` with slope `(d.factorial : R) * (l.prod : R) * P.coeff d`. -/
theorem exists_fwdDiffList_eval_intCast_eq {P : R[X]} {d : ℕ} (hd : 1 ≤ d) (hP : P.natDegree ≤ d)
    {l : List ℤ} (hl : l.length = d - 1) :
    ∃ c₀ : R, ∀ j : ℤ,
      TauCeti.fwdDiffList l (fun k : ℤ ↦ P.eval (k : R)) j =
        (d.factorial : R) * (l.prod : R) * P.coeff d * (j : R) + c₀ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hlen : (l.map (Int.cast : ℤ → R)).length ≤ r + 1 := by
    rw [List.length_map, hl]
    omega
  obtain ⟨c, hc⟩ := P.exists_fwdDiffList_eval_eq hlen hP
  refine ⟨c 0, fun j ↦ ?_⟩
  rw [TauCeti.fwdDiffList_intCast_comp l (fun y : R ↦ P.eval y) j, hc (j : R)]
  have hlen_eq : (l.map (Int.cast : ℤ → R)).length = r := by
    rw [List.length_map, hl, Nat.add_sub_cancel_right]
  rw [hlen_eq, Nat.add_sub_cancel_left, succ_descFactorial_self, pow_one, sum_range_one, pow_zero,
    mul_one, Int.cast_list_prod]

/-- Shift-tuple specialization of polynomial degree reduction: for `P : R[X]` of degree at most `d`,
`r ≤ d`, and `h : Fin r → R`, `TauCeti.fwdDiffList (List.ofFn h) (fun y ↦ P.eval y)` equals
`(d.descFactorial r) * (∏ i, h i) * P.coeff d * x ^ (d - r)` plus lower-order terms of degree
strictly less than `d - r`. -/
theorem exists_fwdDiffList_ofFn_eval_eq {P : R[X]} {r d : ℕ} (hrd : r ≤ d) (hP : P.natDegree ≤ d)
    (h : Fin r → R) :
    ∃ c : ℕ → R, ∀ x : R,
      TauCeti.fwdDiffList (List.ofFn h) (fun y : R ↦ P.eval y) x =
        (d.descFactorial r : R) * (∏ i, h i) * P.coeff d * x ^ (d - r) +
          ∑ i ∈ range (d - r), c i * x ^ i := by
  have hl : (List.ofFn h).length ≤ d := by simpa using hrd
  simpa [List.length_ofFn, List.prod_ofFn] using P.exists_fwdDiffList_eval_eq hl hP

/-- For any polynomial `P : R[X]` of degree at most `d` and any shift tuple `h : Fin d → R`, the
`d`-increment forward difference `TauCeti.fwdDiffList (List.ofFn h) (fun y ↦ P.eval y)` is the
constant function `(d.factorial : R) * (∏ i, h i) * P.coeff d`. -/
theorem fwdDiffList_ofFn_eval_eq {P : R[X]} {d : ℕ} (hP : P.natDegree ≤ d) (h : Fin d → R)
    (x : R) :
    TauCeti.fwdDiffList (List.ofFn h) (fun y : R ↦ P.eval y) x =
      (d.factorial : R) * (∏ i, h i) * P.coeff d := by
  simpa [List.prod_ofFn] using P.fwdDiffList_eval_eq_of_length_eq (List.length_ofFn (f := h)) hP x

/-- For any polynomial `P : R[X]` of degree at most `d` (`1 ≤ d`) and any integer shift tuple
`h : Fin (d - 1) → ℤ`, the `(d - 1)`-increment forward difference of `k ↦ P.eval (k : R)` on `ℤ`
is affine linear in `j` with slope `(d.factorial : R) * (∏ i, (h i : R)) * P.coeff d`. -/
theorem exists_fwdDiffList_ofFn_eval_intCast_eq {P : R[X]} {d : ℕ} (hd : 1 ≤ d)
    (hP : P.natDegree ≤ d) (h : Fin (d - 1) → ℤ) :
    ∃ c₀ : R, ∀ j : ℤ,
      TauCeti.fwdDiffList (List.ofFn h) (fun k : ℤ ↦ P.eval (k : R)) j =
        (d.factorial : R) * (∏ i, (h i : R)) * P.coeff d * (j : R) + c₀ := by
  simpa [List.prod_ofFn, Int.cast_prod] using
    P.exists_fwdDiffList_eval_intCast_eq hd hP (List.length_ofFn (f := h))

end Polynomial

end PolynomialDifferences

section CircleAndLinearBound

namespace Real

/-- The nearest-integer distance `Real.distInt t` coincides with the quotient norm
`‖(t : UnitAddCircle)‖` on `ℝ / ℤ`. -/
theorem distInt_eq_norm_unitAddCircle (t : ℝ) : distInt t = ‖(t : UnitAddCircle)‖ := by
  rw [distInt_def, UnitAddCircle.norm_eq]

/-- Sharp piecewise upper bound `B(N, t) = min(N, (2 ‖t‖_{ℝ/ℤ})⁻¹)` for a linear exponential sum
of length at most `N`, taking value `N` when `‖(t : UnitAddCircle)‖ = 0`. -/
noncomputable def linearExpBound (N : ℕ) (t : ℝ) : ℝ :=
  if ‖(t : UnitAddCircle)‖ = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * ‖(t : UnitAddCircle)‖))

/-- Definitional equality for `Real.linearExpBound`. -/
theorem linearExpBound_def (N : ℕ) (t : ℝ) :
    linearExpBound N t =
      if ‖(t : UnitAddCircle)‖ = 0 then (N : ℝ)
      else min (N : ℝ) (1 / (2 * ‖(t : UnitAddCircle)‖)) := rfl

/-- Expression of `Real.linearExpBound` in terms of `Real.distInt`. -/
theorem linearExpBound_eq_of_distInt (N : ℕ) (t : ℝ) :
    linearExpBound N t =
      if distInt t = 0 then (N : ℝ) else min (N : ℝ) (1 / (2 * distInt t)) := by
  rw [linearExpBound_def, distInt_eq_norm_unitAddCircle]

/-- At length `N = 0`, `Real.linearExpBound` vanishes for every `t : ℝ`. -/
@[simp, grind =]
theorem linearExpBound_zero_left (t : ℝ) : linearExpBound 0 t = 0 := by
  rw [linearExpBound_def, Nat.cast_zero]
  split_ifs
  · rfl
  · exact min_eq_left (by positivity)

/-- At `t = 0`, `Real.linearExpBound` equals `N`. -/
@[simp, grind =]
theorem linearExpBound_zero_right (N : ℕ) : linearExpBound N 0 = (N : ℝ) := by
  simp [linearExpBound_def]

/-- `Real.linearExpBound` is nonnegative for all `N : ℕ` and `t : ℝ`. -/
theorem linearExpBound_nonneg (N : ℕ) (t : ℝ) : 0 ≤ linearExpBound N t := by
  rw [linearExpBound_def]
  split_ifs
  · positivity
  · exact le_min (Nat.cast_nonneg N) (by positivity)

/-- `Real.linearExpBound N t` never exceeds `N`. -/
theorem linearExpBound_le (N : ℕ) (t : ℝ) : linearExpBound N t ≤ (N : ℝ) := by
  rw [linearExpBound_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- Evaluation of `Real.linearExpBound` when `‖(t : UnitAddCircle)‖ ≠ 0`. -/
theorem linearExpBound_ne_zero (N : ℕ) {t : ℝ} (ht : ‖(t : UnitAddCircle)‖ ≠ 0) :
    linearExpBound N t = min (N : ℝ) (1 / (2 * ‖(t : UnitAddCircle)‖)) := by
  simp only [linearExpBound_def, ht, ↓reduceIte]

/-- The sharp linear bound `Real.linearExpBound N t` is bounded above by the unhalved reciprocal cap
`Real.expSumCap (N : ℝ) t`. -/
theorem linearExpBound_le_expSumCap (N : ℕ) (t : ℝ) :
    linearExpBound N t ≤ expSumCap (N : ℝ) t := by
  rw [linearExpBound_eq_of_distInt]
  by_cases ht : distInt t = 0
  · simp only [ht, ↓reduceIte, expSumCap_of_distInt_eq_zero]
    exact le_rfl
  · have hpos : 0 < distInt t := lt_of_le_of_ne (distInt_nonneg t) (Ne.symm ht)
    simp only [ht, ↓reduceIte, expSumCap_of_distInt_pos hpos]
    refine min_le_min_left (N : ℝ) ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le hpos (by linarith)

/-- Nonvanishing of `‖((m : ℝ) * α : UnitAddCircle)‖` for irrational `α` and `1 ≤ m`. -/
theorem norm_coe_natCast_mul_ne_zero_of_irrational {α : ℝ} (hα : Irrational α) {m : ℕ}
    (hm : 1 ≤ m) :
    ‖((m : ℝ) * α : UnitAddCircle)‖ ≠ 0 := by
  rw [ne_eq, UnitAddCircle.norm_eq, abs_eq_zero, sub_eq_zero]
  intro hEq
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrat : α = (round ((m : ℝ) * α) : ℚ) / (m : ℚ) := by
    push_cast
    exact eq_div_of_mul_eq hm0 (by linarith)
  exact hα ⟨(round ((m : ℝ) * α) : ℚ) / (m : ℚ), by exact_mod_cast hrat.symm⟩

/-- Explicit form of `Real.linearExpBound` at `m * α` for irrational `α` and `1 ≤ m`. -/
theorem linearExpBound_natCast_mul_of_irrational (N : ℕ) {α : ℝ} (hα : Irrational α) {m : ℕ}
    (hm : 1 ≤ m) :
    linearExpBound N ((m : ℝ) * α) =
      min (N : ℝ) (1 / (2 * ‖((m : ℝ) * α : UnitAddCircle)‖)) :=
  linearExpBound_ne_zero N (norm_coe_natCast_mul_ne_zero_of_irrational hα hm)

end Real

namespace CircleMethod

/-- The standard additive character `CircleMethod.stdExp x` coincides with the coercion of
`Real.fourierChar x` from the unit circle to `ℂ`. -/
theorem stdExp_eq_coe_fourierChar (x : ℝ) : stdExp x = (Real.fourierChar x : ℂ) := by
  rw [stdExp_def, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- Triangle-inequality bound on a finite exponential sum of `CircleMethod.stdExp` by the
cardinality of the index set. -/
theorem norm_sum_stdExp_le_card {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ‖∑ j ∈ s, stdExp (g j)‖ ≤ (s.card : ℝ) :=
  (norm_sum_le _ _).trans_eq (by simp)

end CircleMethod

end CircleAndLinearBound

section WeylIntervalsAndDifferencing

open Finset
open scoped fwdDiff

private lemma sum_Ioo_erase_eq (N : ℕ) (φ : ℕ → ℝ) :
    (∑ z ∈ (Ioo (-(N : ℤ)) N).erase 0, φ z.natAbs) = 2 * ∑ k ∈ Ico 1 N, φ k := by
  let S := (Ioo (-(N : ℤ)) N).erase 0
  have hsplit := (sum_filter_add_sum_filter_not S (fun z : ℤ ↦ 0 < z) (fun z ↦ φ z.natAbs)).symm
  have hpos : (∑ z ∈ S.filter (fun z : ℤ ↦ 0 < z), φ z.natAbs) = ∑ k ∈ Ico 1 N, φ k := by
    refine sum_bij' (fun z _ ↦ z.natAbs) (fun k _ ↦ (k : ℤ)) (fun z hz ↦ ?_) (fun k hk ↦ ?_)
      (fun z hz ↦ ?_) (fun k _ ↦ Int.natAbs_natCast k) (fun _ _ ↦ rfl)
    · simp only [S, mem_filter, mem_erase, mem_Ioo, mem_Ico] at hz ⊢
      omega
    · simp only [S, mem_filter, mem_erase, mem_Ioo, mem_Ico] at hk ⊢
      omega
    · simp only [S, mem_filter] at hz
      omega
  have hneg : (∑ z ∈ S.filter (fun z : ℤ ↦ ¬0 < z), φ z.natAbs) = ∑ k ∈ Ico 1 N, φ k := by
    refine sum_bij' (fun z _ ↦ z.natAbs) (fun k _ ↦ -(k : ℤ)) (fun z hz ↦ ?_) (fun k hk ↦ ?_)
      (fun z hz ↦ ?_) (fun _ _ ↦ by simp) (fun _ _ ↦ rfl)
    · simp only [S, mem_filter, mem_erase, mem_Ioo, mem_Ico] at hz ⊢
      omega
    · simp only [S, mem_filter, mem_erase, mem_Ioo, mem_Ico] at hk ⊢
      omega
    · simp only [S, mem_filter, mem_erase] at hz
      omega
  linarith

private lemma pow_two_pow_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∀ m : ℕ, (∑ i ∈ s, g i) ^ (2 ^ m) ≤ (#s : ℝ) ^ (2 ^ m - 1) * ∑ i ∈ s, g i ^ (2 ^ m)
  | 0 => by simp
  | m + 1 => by
      have hcs : (∑ i ∈ s, g i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, g i ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) g
      have ih := pow_two_pow_sum_le s (fun i ↦ g i ^ 2) m
      have hpow_le : ((∑ i ∈ s, g i) ^ 2) ^ (2 ^ m) ≤ ((#s : ℝ) * ∑ i ∈ s, g i ^ 2) ^ (2 ^ m) :=
        pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ m)
      have hexp : 2 ^ m + (2 ^ m - 1) = 2 ^ (m + 1) - 1 := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      calc
        (∑ i ∈ s, g i) ^ (2 ^ (m + 1)) = ((∑ i ∈ s, g i) ^ 2) ^ (2 ^ m) := by
          rw [← pow_mul, pow_succ']
        _ ≤ ((#s : ℝ) * ∑ i ∈ s, g i ^ 2) ^ (2 ^ m) := hpow_le
        _ = (#s : ℝ) ^ (2 ^ m) * (∑ i ∈ s, g i ^ 2) ^ (2 ^ m) := mul_pow _ _ _
        _ ≤ (#s : ℝ) ^ (2 ^ m) * ((#s : ℝ) ^ (2 ^ m - 1) * ∑ i ∈ s, (g i ^ 2) ^ (2 ^ m)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (#s : ℝ) ^ (2 ^ (m + 1) - 1) * ∑ i ∈ s, g i ^ (2 ^ (m + 1)) := by
          rw [← mul_assoc, ← pow_add, hexp]
          congr 1
          exact sum_congr rfl fun _ _ ↦ by rw [← pow_mul, pow_succ']

private lemma sum_piFinset_succ {α : Type*} (m : ℕ) (S : Finset α) (F : (Fin (m + 1) → α) → ℝ) :
    (∑ h ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ S), F h) =
      ∑ h₀ ∈ S, ∑ h' ∈ Fintype.piFinset (fun _ : Fin m ↦ S), F (Fin.cons h₀ h') := by
  classical
  rw [← sum_product']
  refine sum_bij' (fun h _ ↦ (h 0, Fin.tail h)) (fun p _ ↦ Fin.cons p.1 p.2)
    (fun h hh ↦ ?_) (fun p hp ↦ ?_) (fun h _ ↦ Fin.cons_self_tail h)
    (fun p _ ↦ by ext <;> simp) (fun h _ ↦ by rw [Fin.cons_self_tail])
  · rw [Fintype.mem_piFinset] at hh
    rw [mem_product, Fintype.mem_piFinset]
    exact ⟨hh 0, fun i ↦ hh i.succ⟩
  · rw [mem_product, Fintype.mem_piFinset] at hp
    rw [Fintype.mem_piFinset]
    exact fun i ↦ Fin.cases hp.1 (fun j ↦ hp.2 j) i

private lemma succ_pow_sub_pow_le :
    ∀ {r : ℕ}, 1 ≤ r → ∀ b : ℕ, (b + 1) ^ r - b ^ r ≤ r * (b + 1) ^ (r - 1)
  | 1, _, _ => by simp
  | r + 2, _, b => by
      have ih := succ_pow_sub_pow_le (Nat.succ_pos r) b
      have hle : b ^ (r + 1) ≤ (b + 1) ^ (r + 1) := Nat.pow_le_pow_left (Nat.le_succ b) (r + 1)
      have hdecomp : (b + 1) ^ (r + 2) - b ^ (r + 2) =
          b * ((b + 1) ^ (r + 1) - b ^ (r + 1)) + (b + 1) ^ (r + 1) := by
        zify [hle, Nat.pow_le_pow_left (Nat.le_succ b) (r + 2)]
        ring
      rw [hdecomp]
      calc
        b * ((b + 1) ^ (r + 1) - b ^ (r + 1)) + (b + 1) ^ (r + 1) ≤
            (b + 1) * ((r + 1) * (b + 1) ^ r) + (b + 1) ^ (r + 1) :=
          Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_succ b) ih) _
        _ = (r + 2) * (b + 1) ^ (r + 1) := by ring

private lemma sum_pi_erase_eq : ∀ (r N : ℕ) (Φ : (Fin r → ℕ) → ℝ),
    (∑ h ∈ Fintype.piFinset (fun _ : Fin r ↦ (Ioo (-(N : ℤ)) N).erase 0),
        Φ (fun i ↦ (h i).natAbs)) =
      (2 : ℝ) ^ r * ∑ h' ∈ Fintype.piFinset (fun _ : Fin r ↦ Ico 1 N), Φ h'
  | 0, _, Φ => by
      simp only [pow_zero, one_mul, Fintype.piFinset_of_isEmpty, univ_unique, sum_singleton]
      congr 1
      ext i
      exact Fin.elim0 i
  | r + 1, N, Φ => by
      rw [sum_piFinset_succ, sum_piFinset_succ]
      have hinner : ∀ h₀ ∈ (Ioo (-(N : ℤ)) N).erase 0,
          (∑ h' ∈ Fintype.piFinset (fun _ : Fin r ↦ (Ioo (-(N : ℤ)) N).erase 0),
              Φ (fun i ↦ (Fin.cons (α := fun _ ↦ ℤ) h₀ h' i).natAbs)) =
            (2 : ℝ) ^ r * ∑ h' ∈ Fintype.piFinset (fun _ : Fin r ↦ Ico 1 N),
              Φ (Fin.cons h₀.natAbs h') := by
        intro h₀ _
        have heq : (fun h' : Fin r → ℤ ↦ Φ (fun i ↦ (Fin.cons (α := fun _ ↦ ℤ) h₀ h' i).natAbs)) =
            fun h' : Fin r → ℤ ↦ Φ (Fin.cons h₀.natAbs (fun j ↦ (h' j).natAbs)) := by
          ext h'
          congr 1
          ext i
          exact Fin.cases rfl (fun _ ↦ rfl) i
        rw [heq]
        exact sum_pi_erase_eq r N (fun h' ↦ Φ (Fin.cons h₀.natAbs h'))
      rw [sum_congr rfl hinner, ← mul_sum, sum_Ioo_erase_eq N
        (fun k ↦ ∑ h' ∈ Fintype.piFinset (fun _ : Fin r ↦ Ico 1 N), Φ (Fin.cons k h'))]
      ring

private lemma card_pi_sdiff_le {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) :
    #(Fintype.piFinset (fun _ : Fin r ↦ Ioo (-(N : ℤ)) N) \
        Fintype.piFinset (fun _ : Fin r ↦ (Ioo (-(N : ℤ)) N).erase 0)) ≤
      r * (2 * N) ^ (r - 1) := by
  let S := Ioo (-(N : ℤ)) N
  let S₀ := S.erase 0
  have hsub : Fintype.piFinset (fun _ : Fin r ↦ S₀) ⊆ Fintype.piFinset (fun _ : Fin r ↦ S) :=
    Fintype.piFinset_subset _ _ fun _ ↦ erase_subset 0 S
  have h0_mem : (0 : ℤ) ∈ S := by rw [mem_Ioo]; omega
  have hcard_S : #S = (2 * N - 2) + 1 := by
    dsimp [S]
    rw [Int.card_Ioo]
    omega
  have hcard_S₀ : #S₀ = 2 * N - 2 := by
    dsimp [S₀]
    rw [card_erase_of_mem h0_mem, hcard_S, Nat.add_sub_cancel]
  rw [card_sdiff, inter_eq_left.mpr hsub, Fintype.card_piFinset_const,
    Fintype.card_piFinset_const, hcard_S, hcard_S₀]
  exact (succ_pow_sub_pow_le hr (2 * N - 2)).trans
    (Nat.mul_le_mul_left r (Nat.pow_le_pow_left (by omega) (r - 1)))

private lemma sum_Ico_int_sub {G : Type*} [AddCommGroup G] (g : ℤ → G) {a b : ℤ} (hab : a ≤ b) :
    (∑ j ∈ Ico a b, (g (j + 1) - g j)) = g b - g a := by
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b _ ih =>
    have hIco : Ico a (b + 1) = insert b (Ico a b) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    rw [hIco, sum_insert (by simp [mem_Ico]), ih]
    abel

namespace CircleMethod

/-- Lower and upper endpoints `(a_r(h), b_r(h))` of the shrunk integer interval obtained from
`[a, b)` after `r` Weyl differencing steps along `h : Fin r → ℤ`. -/
def weylIntervalBounds : ∀ {r : ℕ}, ℤ → ℤ → (Fin r → ℤ) → ℤ × ℤ
  | 0, a, b, _ => (a, b)
  | _ + 1, a, b, h => weylIntervalBounds (max a (a - h 0)) (min b (b - h 0)) (Fin.tail h)

/-- At `r = 0`, `CircleMethod.weylIntervalBounds` returns `(a, b)`. -/
@[simp, grind =]
theorem weylIntervalBounds_zero (a b : ℤ) (h : Fin 0 → ℤ) :
    weylIntervalBounds a b h = (a, b) := rfl

/-- Recursive step of `CircleMethod.weylIntervalBounds` peeling off `h 0`. -/
@[simp, grind =]
theorem weylIntervalBounds_succ {r : ℕ} (a b : ℤ) (h : Fin (r + 1) → ℤ) :
    weylIntervalBounds a b h =
      weylIntervalBounds (max a (a - h 0)) (min b (b - h 0)) (Fin.tail h) := rfl

/-- The endpoint difference of `CircleMethod.weylIntervalBounds` never exceeds `b - a`. -/
theorem weylIntervalBounds_sub_le : ∀ {r : ℕ} (a b : ℤ) (h : Fin r → ℤ),
    (weylIntervalBounds a b h).2 - (weylIntervalBounds a b h).1 ≤ b - a
  | 0, _, _, _ => le_rfl
  | _ + 1, a, b, h =>
      (weylIntervalBounds_sub_le (max a (a - h 0)) (min b (b - h 0)) (Fin.tail h)).trans
        (by omega)

/-- The contiguous integer Weyl interval `I_{a,b}(h) = [a_r(h), b_r(h)) ∩ ℤ` obtained after `r`
steps of Weyl differencing along `h : Fin r → ℤ`. -/
def weylInterval {r : ℕ} (a b : ℤ) (h : Fin r → ℤ) : Finset ℤ :=
  Ico (weylIntervalBounds a b h).1 (weylIntervalBounds a b h).2

/-- Definitional equality for `CircleMethod.weylInterval`. -/
theorem weylInterval_def {r : ℕ} (a b : ℤ) (h : Fin r → ℤ) :
    weylInterval a b h = Ico (weylIntervalBounds a b h).1 (weylIntervalBounds a b h).2 := rfl

/-- At `r = 0`, `CircleMethod.weylInterval` coincides with `Finset.Ico a b`. -/
@[simp, grind =]
theorem weylInterval_zero (a b : ℤ) (h : Fin 0 → ℤ) : weylInterval a b h = Ico a b := rfl

/-- Recursive step of `CircleMethod.weylInterval` peeling off `h 0`. -/
@[simp, grind =]
theorem weylInterval_succ {r : ℕ} (a b : ℤ) (h : Fin (r + 1) → ℤ) :
    weylInterval a b h = weylInterval (max a (a - h 0)) (min b (b - h 0)) (Fin.tail h) := rfl

/-- Whenever `b - a ≤ N`, the Weyl interval `CircleMethod.weylInterval a b h` has cardinality at
most `N`. -/
theorem card_weylInterval_le {r : ℕ} {a b : ℤ} {N : ℕ} (hab : b - a ≤ N) (h : Fin r → ℤ) :
    #(weylInterval a b h) ≤ N := by
  rw [weylInterval_def, Int.card_Ico]
  have := (weylIntervalBounds_sub_le a b h).trans hab
  omega

private lemma weylIntervalBounds_add : ∀ {r : ℕ} (a b c : ℤ) (h : Fin r → ℤ),
    weylIntervalBounds (a + c) (b + c) h =
      ((weylIntervalBounds a b h).1 + c, (weylIntervalBounds a b h).2 + c)
  | 0, _, _, _, _ => rfl
  | _ + 1, a, b, c, h => by
      have ha : max (a + c) ((a + c) - h 0) = max a (a - h 0) + c := by omega
      have hb : min (b + c) ((b + c) - h 0) = min b (b - h 0) + c := by omega
      rw [weylIntervalBounds_succ, weylIntervalBounds_succ, ha, hb]
      exact weylIntervalBounds_add (max a (a - h 0)) (min b (b - h 0)) c (Fin.tail h)

private lemma norm_sum_weylInterval_shift_neg {r : ℕ} (a b c : ℤ) (h : Fin r → ℤ) (g : ℤ → ℝ) :
    ‖∑ j ∈ weylInterval (a + c) (b + c) h,
        stdExp (TauCeti.fwdDiffList (List.ofFn h) (-(fun k ↦ g (k - c))) j)‖ =
      ‖∑ j ∈ weylInterval a b h, stdExp (TauCeti.fwdDiffList (List.ofFn h) g j)‖ := by
  have hsh : TauCeti.fwdDiffList (List.ofFn h) (fun k ↦ g (k - c)) =
      fun j ↦ TauCeti.fwdDiffList (List.ofFn h) g (j - c) := by
    simpa [sub_eq_add_neg] using TauCeti.fwdDiffList_shift (List.ofFn h) (-c) g
  have h1 : (∑ j ∈ weylInterval (a + c) (b + c) h,
        stdExp (TauCeti.fwdDiffList (List.ofFn h) (-(fun k ↦ g (k - c))) j)) =
      star (∑ j ∈ weylInterval (a + c) (b + c) h,
        stdExp (TauCeti.fwdDiffList (List.ofFn h) g (j - c))) := by
    rw [star_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    have hneg : TauCeti.fwdDiffList (List.ofFn h) (-(fun k ↦ g (k - c))) j =
        -TauCeti.fwdDiffList (List.ofFn h) (fun k ↦ g (k - c)) j :=
      congr_fun (TauCeti.fwdDiffList_neg (List.ofFn h) (fun k ↦ g (k - c))) j
    rw [hneg, hsh, star_stdExp]
  rw [h1, norm_star]
  congr 1
  rw [weylInterval_def, weylInterval_def, weylIntervalBounds_add]
  refine sum_bij' (fun j _ ↦ j - c) (fun j' _ ↦ j' + c) (fun j hj ↦ ?_) (fun j' hj' ↦ ?_)
    (fun _ _ ↦ sub_add_cancel _ _) (fun _ _ ↦ add_sub_cancel_right _ _) (fun _ _ ↦ rfl)
  · simp only [mem_Ico] at hj ⊢
    omega
  · simp only [mem_Ico] at hj' ⊢
    omega

private lemma norm_sum_weylInterval_natAbs : ∀ {r : ℕ} (a b : ℤ) (h : Fin r → ℤ) (f : ℤ → ℝ),
    ‖∑ j ∈ weylInterval a b h, stdExp (TauCeti.fwdDiffList (List.ofFn h) f j)‖ =
      ‖∑ j ∈ weylInterval a b (fun i ↦ ((h i).natAbs : ℤ)),
          stdExp (TauCeti.fwdDiffList (List.ofFn (fun i ↦ ((h i).natAbs : ℤ))) f j)‖
  | 0, _, _, h, _ => by
      have heq : h = fun i ↦ ((h i).natAbs : ℤ) := funext fun i ↦ Fin.elim0 i
      rw [← heq]
  | _ + 1, a, b, h, f => by
      rcases le_or_gt 0 (h 0) with hh0 | hh0
      · rw [weylInterval_succ, TauCeti.fwdDiffList_ofFn_succ, weylInterval_succ,
          TauCeti.fwdDiffList_ofFn_succ, Int.natAbs_of_nonneg hh0]
        exact norm_sum_weylInterval_natAbs _ _ (Fin.tail h) (fwdDiff (h 0) f)
      · let k : ℤ := (h 0).natAbs
        have ha : max a (a - h 0) = max a (a - k) + k := by omega
        have hb : min b (b - h 0) = min b (b - k) + k := by omega
        have hfd : fwdDiff (h 0) f = -(fun j ↦ fwdDiff k f (j - k)) := by
          ext j
          simp only [fwdDiff_apply, Pi.neg_apply]
          have hj : j + h 0 = j - k := by omega
          rw [hj, sub_add_cancel]
          ring
        rw [weylInterval_succ, TauCeti.fwdDiffList_ofFn_succ, ha, hb, hfd,
          norm_sum_weylInterval_shift_neg]
        rw [weylInterval_succ, TauCeti.fwdDiffList_ofFn_succ]
        have hk0 : (((h 0).natAbs : ℤ).natAbs : ℤ) = k := by omega
        exact norm_sum_weylInterval_natAbs _ _ (Fin.tail h) (fwdDiff k f)

private lemma sum_stdExp_mul_star {a b : ℤ} {N : ℕ} (hab : b - a ≤ N) (f : ℤ → ℝ) :
    (∑ j₁ ∈ Ico a b, stdExp (f j₁)) * star (∑ j₂ ∈ Ico a b, stdExp (f j₂)) =
      ∑ h ∈ Ioo (-(N : ℤ)) N, ∑ j ∈ Ico (max a (a - h)) (min b (b - h)),
        stdExp (fwdDiff h f j) := by
  rw [star_sum, sum_mul_sum, ← sum_product', ← sum_sigma (Ioo (-(N : ℤ)) N)
    (fun h ↦ Ico (max a (a - h)) (min b (b - h))) (fun p ↦ stdExp (fwdDiff p.1 f p.2))]
  refine sum_bij' (fun p _ ↦ ⟨p.1 - p.2, p.2⟩) (fun q _ ↦ (q.2 + q.1, q.2)) (fun p hp ↦ ?_)
    (fun q hq ↦ ?_) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp) (fun p _ ↦ ?_)
  · rw [mem_product, mem_Ico, mem_Ico] at hp
    rw [mem_sigma, mem_Ioo, mem_Ico]
    dsimp
    omega
  · rw [mem_sigma, mem_Ioo, mem_Ico] at hq
    rw [mem_product, mem_Ico, mem_Ico]
    dsimp
    omega
  · rw [star_stdExp, ← stdExp_add, ← sub_eq_add_neg]
    congr 1
    rw [fwdDiff_apply, add_sub_cancel]

/-- Unfolded single-step Weyl differencing inequality on `Finset.Ico a b` of width `b - a ≤ N`:
`‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ 2 ≤ ∑ h ∈ Ioo (-N) N, ‖∑ j ∈ I_{a,b}(h), stdExp (Δ_h f j)‖`. -/
theorem norm_sum_stdExp_sq_le {a b : ℤ} {N : ℕ} (hab : b - a ≤ N) (f : ℤ → ℝ) :
    ‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ 2 ≤
      ∑ h ∈ Ioo (-(N : ℤ)) N,
        ‖∑ j ∈ Ico (max a (a - h)) (min b (b - h)), stdExp (fwdDiff h f j)‖ := by
  let S := ∑ j ∈ Ico a b, stdExp (f j)
  have hnorm : ‖S‖ ^ 2 = ‖S * star S‖ := by rw [norm_mul, norm_star, sq]
  rw [hnorm, sum_stdExp_mul_star hab f]
  exact norm_sum_le _ _

/-- Folding sign symmetries and isolating `h = 0` bounds the two-sided single-step Weyl sum over
`Ioo (-N) N` by `N + 2 * ∑ h ∈ Ico 1 N, ‖∑ j ∈ I_{a,b}(h), stdExp (Δ_h f j)‖`. -/
theorem sum_Ioo_norm_sum_stdExp_le_add_two_mul {a b : ℤ} {N : ℕ} (hab : b - a ≤ N) (f : ℤ → ℝ) :
    (∑ h ∈ Ioo (-(N : ℤ)) N,
        ‖∑ j ∈ Ico (max a (a - h)) (min b (b - h)), stdExp (fwdDiff h f j)‖) ≤
      (N : ℝ) + 2 * ∑ h ∈ Ico 1 N,
        ‖∑ j ∈ Ico (max a (a - (h : ℤ))) (min b (b - (h : ℤ))), stdExp (fwdDiff (h : ℤ) f j)‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h0_mem : (0 : ℤ) ∈ Ioo (-(N : ℤ)) N := by rw [mem_Ioo]; omega
    rw [← insert_erase h0_mem, sum_insert (notMem_erase 0 (Ioo (-(N : ℤ)) N))]
    have hzero : ‖∑ j ∈ Ico (max a (a - 0)) (min b (b - 0)), stdExp (fwdDiff 0 f j)‖ ≤ N := by
      refine (norm_sum_stdExp_le_card _ _).trans ?_
      rw [Int.card_Ico]
      exact_mod_cast (by omega : (min b (b - 0) - max a (a - 0)).toNat ≤ N)
    let φ : ℕ → ℝ := fun k ↦
      ‖∑ j ∈ Ico (max a (a - (k : ℤ))) (min b (b - (k : ℤ))), stdExp (fwdDiff (k : ℤ) f j)‖
    have herase : (∑ h ∈ (Ioo (-(N : ℤ)) N).erase 0,
          ‖∑ j ∈ Ico (max a (a - h)) (min b (b - h)), stdExp (fwdDiff h f j)‖) =
        ∑ h ∈ (Ioo (-(N : ℤ)) N).erase 0, φ h.natAbs := by
      refine sum_congr rfl fun h _ ↦ ?_
      have h1 := norm_sum_weylInterval_natAbs a b ![h] f
      have hfn : (fun i : Fin 1 ↦ ((![h] i).natAbs : ℤ)) = ![(h.natAbs : ℤ)] :=
        funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
      rw [hfn] at h1
      simpa [φ, TauCeti.fwdDiffList_singleton] using h1
    rw [herase, sum_Ioo_erase_eq]
    linarith

/-- Sign-folded single-step Weyl differencing inequality on `Finset.Ico a b` of width `b - a ≤ N`:
`‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ 2 ≤`
`N + 2 * ∑ h ∈ Ico 1 N, ‖∑ j ∈ I_{a,b}(h), stdExp (Δ_h f j)‖`. -/
theorem norm_sum_stdExp_sq_le_add_two_mul {a b : ℤ} {N : ℕ} (hab : b - a ≤ N) (f : ℤ → ℝ) :
    ‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ 2 ≤
      (N : ℝ) + 2 * ∑ h ∈ Ico 1 N,
        ‖∑ j ∈ Ico (max a (a - (h : ℤ))) (min b (b - (h : ℤ))), stdExp (fwdDiff (h : ℤ) f j)‖ :=
  (norm_sum_stdExp_sq_le hab f).trans (sum_Ioo_norm_sum_stdExp_le_add_two_mul hab f)

/-- Unfolded `m`-step iterated Weyl differencing inequality on `Finset.Ico a b` of width
`b - a ≤ N`. -/
theorem norm_sum_stdExp_pow_two_pow_le_Ico :
    ∀ (m : ℕ) {a b : ℤ} {N : ℕ}, b - a ≤ N → ∀ (f : ℤ → ℝ),
      ‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ (2 ^ m) ≤
        (2 * (N : ℝ)) ^ (2 ^ m - m - 1) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin m ↦ Ioo (-(N : ℤ)) N),
            ‖∑ j ∈ weylInterval a b h, stdExp (TauCeti.fwdDiffList (List.ofFn h) f j)‖
  | 0, _, _, _, _, _ => by simp
  | m + 1, a, b, N, hab, f => by
      let H := Ioo (-(N : ℤ)) N
      let g : ℤ → ℝ := fun h₀ ↦
        ‖∑ j ∈ Ico (max a (a - h₀)) (min b (b - h₀)), stdExp (fwdDiff h₀ f j)‖
      have hpow1 : ‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ (2 ^ (m + 1)) ≤
          (#H : ℝ) ^ (2 ^ m - 1) * ∑ h₀ ∈ H, g h₀ ^ (2 ^ m) := by
        calc
          ‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ (2 ^ (m + 1)) =
              (‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ 2) ^ (2 ^ m) := by rw [← pow_mul, pow_succ']
          _ ≤ (∑ h₀ ∈ H, g h₀) ^ (2 ^ m) :=
              pow_le_pow_left₀ (sq_nonneg _) (norm_sum_stdExp_sq_le hab f) (2 ^ m)
          _ ≤ (#H : ℝ) ^ (2 ^ m - 1) * ∑ h₀ ∈ H, g h₀ ^ (2 ^ m) := pow_two_pow_sum_le H g m
      have hcard_H : #H ≤ 2 * N := by
        dsimp [H]
        rw [Int.card_Ioo]
        omega
      have hcard_le : (#H : ℝ) ^ (2 ^ m - 1) ≤ (2 * (N : ℝ)) ^ (2 ^ m - 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hcard_H) _
      have hsum_ih : (∑ h₀ ∈ H, g h₀ ^ (2 ^ m)) ≤ (2 * (N : ℝ)) ^ (2 ^ m - m - 1) *
          ∑ h ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ H),
            ‖∑ j ∈ weylInterval a b h, stdExp (TauCeti.fwdDiffList (List.ofFn h) f j)‖ := by
        rw [sum_piFinset_succ, mul_sum]
        refine sum_le_sum fun h₀ _ ↦ ?_
        have ih := norm_sum_stdExp_pow_two_pow_le_Ico m
          (a := max a (a - h₀)) (b := min b (b - h₀)) (N := N) (by omega) (fwdDiff h₀ f)
        refine ih.trans_eq ?_
        congr 1
        refine sum_congr rfl fun h' _ ↦ ?_
        rw [weylInterval_succ, TauCeti.fwdDiffList_ofFn_succ, Fin.cons_zero, Fin.tail_cons]
      have hexp : (2 ^ m - 1) + (2 ^ m - m - 1) = 2 ^ (m + 1) - (m + 1) - 1 := by
        have := Nat.lt_two_pow_self (n := m)
        omega
      calc
        ‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ (2 ^ (m + 1)) ≤
            (#H : ℝ) ^ (2 ^ m - 1) * ∑ h₀ ∈ H, g h₀ ^ (2 ^ m) := hpow1
        _ ≤ (2 * (N : ℝ)) ^ (2 ^ m - 1) * ((2 * (N : ℝ)) ^ (2 ^ m - m - 1) *
              ∑ h ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ H),
                ‖∑ j ∈ weylInterval a b h, stdExp (TauCeti.fwdDiffList (List.ofFn h) f j)‖) :=
            mul_le_mul hcard_le hsum_ih (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = (2 * (N : ℝ)) ^ (2 ^ (m + 1) - (m + 1) - 1) *
              ∑ h ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ H),
                ‖∑ j ∈ weylInterval a b h, stdExp (TauCeti.fwdDiffList (List.ofFn h) f j)‖ := by
            rw [← mul_assoc, ← pow_add, hexp]

/-- Unfolded `(r - 1)`-step iterated Weyl differencing inequality on `[0, N)` for `1 ≤ r`. -/
theorem norm_sum_stdExp_pow_two_pow_le {r : ℕ} (hr : 1 ≤ r) (N : ℕ) (f : ℤ → ℝ) :
    ‖∑ j ∈ Ico (0 : ℤ) N, stdExp (f j)‖ ^ (2 ^ (r - 1)) ≤
      (2 * (N : ℝ)) ^ (2 ^ (r - 1) - r) *
        ∑ h ∈ Fintype.piFinset (fun _ : Fin (r - 1) ↦ Ioo (-(N : ℤ)) N),
          ‖∑ j ∈ weylInterval 0 N h, stdExp (TauCeti.fwdDiffList (List.ofFn h) f j)‖ := by
  have h := norm_sum_stdExp_pow_two_pow_le_Ico (r - 1) (a := 0) (b := N) (N := N) (by omega) f
  have hexp : 2 ^ (r - 1) - (r - 1) - 1 = 2 ^ (r - 1) - r := by omega
  rwa [hexp] at h

/-- Sign-folded `r`-step iterated Weyl differencing inequality on `Finset.Ico a b` (`1 ≤ r`,
`1 ≤ N`, `b - a ≤ N`). -/
theorem norm_sum_stdExp_pow_two_pow_le_folded {r N : ℕ} {a b : ℤ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    (hab : b - a ≤ N) (f : ℤ → ℝ) :
    ‖∑ j ∈ Ico a b, stdExp (f j)‖ ^ (2 ^ r) ≤
      (2 * (N : ℝ)) ^ (2 ^ r - r - 1) *
        ((r : ℝ) * (2 : ℝ) ^ (r - 1) * (N : ℝ) ^ r +
          (2 : ℝ) ^ r * ∑ h ∈ Fintype.piFinset (fun _ : Fin r ↦ Ico 1 N),
            ‖∑ j ∈ weylInterval a b (fun i ↦ (h i : ℤ)),
              stdExp (TauCeti.fwdDiffList (List.ofFn (fun i ↦ (h i : ℤ))) f j)‖) := by
  refine (norm_sum_stdExp_pow_two_pow_le_Ico r hab f).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let S := Ioo (-(N : ℤ)) N
  let A := Fintype.piFinset (fun _ : Fin r ↦ S)
  let A₀ := Fintype.piFinset (fun _ : Fin r ↦ S.erase 0)
  let term : (Fin r → ℤ) → ℝ :=
    fun h ↦ ‖∑ j ∈ weylInterval a b h, stdExp (TauCeti.fwdDiffList (List.ofFn h) f j)‖
  rw [← sum_sdiff (Fintype.piFinset_subset _ _ fun _ ↦ erase_subset 0 S : A₀ ⊆ A)]
  have hzero : (∑ h ∈ A \ A₀, term h) ≤ (r : ℝ) * (2 : ℝ) ^ (r - 1) * (N : ℝ) ^ r := by
    have hterm : ∀ h ∈ A \ A₀, term h ≤ (N : ℝ) := fun h _ ↦
      (norm_sum_stdExp_le_card _ _).trans (by exact_mod_cast card_weylInterval_le hab h)
    have hcard : (#(A \ A₀) : ℝ) * (N : ℝ) ≤ (((r * (2 * N) ^ (r - 1)) : ℕ) : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_pi_sdiff_le hr hN) (Nat.cast_nonneg N)
    refine (sum_le_sum hterm).trans ((by rw [sum_const, nsmul_eq_mul] : _ ≤ _).trans ?_)
    refine hcard.trans_eq ?_
    push_cast
    rw [mul_pow, mul_assoc, mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]
    ring
  have hnonzero : (∑ h ∈ A₀, term h) = (2 : ℝ) ^ r * ∑ h' ∈ Fintype.piFinset
      (fun _ : Fin r ↦ Ico 1 N), ‖∑ j ∈ weylInterval a b (fun i ↦ (h' i : ℤ)),
        stdExp (TauCeti.fwdDiffList (List.ofFn (fun i ↦ (h' i : ℤ))) f j)‖ := by
    have hcongr : ∀ h ∈ A₀, term h = ‖∑ j ∈ weylInterval a b (fun i ↦ ((h i).natAbs : ℤ)),
        stdExp (TauCeti.fwdDiffList (List.ofFn (fun i ↦ ((h i).natAbs : ℤ))) f j)‖ := fun h _ ↦
      norm_sum_weylInterval_natAbs a b h f
    rw [sum_congr rfl hcongr]
    exact sum_pi_erase_eq r N fun h' ↦ ‖∑ j ∈ weylInterval a b (fun i ↦ (h' i : ℤ)),
      stdExp (TauCeti.fwdDiffList (List.ofFn (fun i ↦ (h' i : ℤ))) f j)‖
  linarith

private lemma sum_Ico_stdExp_linear_mul_sub_one {a b : ℤ} (hab : a ≤ b) (β c₀ : ℝ) :
    (∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)) * (stdExp β - 1) =
      stdExp (β * (b : ℝ) + c₀) - stdExp (β * (a : ℝ) + c₀) := by
  rw [sum_mul]
  have hterm : ∀ j : ℤ, stdExp (β * (j : ℝ) + c₀) * (stdExp β - 1) =
      stdExp (β * ((j + 1 : ℤ) : ℝ) + c₀) - stdExp (β * (j : ℝ) + c₀) := by
    intro j
    rw [mul_sub, mul_one, ← stdExp_add]
    congr 2
    push_cast
    ring
  simp_rw [hterm]
  exact sum_Ico_int_sub (fun j : ℤ ↦ stdExp (β * (j : ℝ) + c₀)) hab

private lemma norm_sum_Ico_stdExp_linear_mul_le (a b : ℤ) (β c₀ : ℝ) :
    ‖∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)‖ * (2 * ‖(β : UnitAddCircle)‖) ≤ 1 := by
  rcases le_or_gt a b with hab | hba
  · have hprod : ‖(∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)) * (stdExp β - 1)‖ ≤ 2 := by
      rw [sum_Ico_stdExp_linear_mul_sub_one hab β c₀]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_stdExp, norm_stdExp]
      norm_num
    rw [norm_mul] at hprod
    have hlow : 4 * ‖(β : UnitAddCircle)‖ ≤ ‖stdExp β - 1‖ :=
      Real.distInt_eq_norm_unitAddCircle β ▸ four_mul_distInt_le_norm_stdExp_sub_one β
    have hnonneg : 0 ≤ ‖∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)‖ := norm_nonneg _
    nlinarith
  · rw [Ico_eq_empty (by omega)]
    simp

/-- On any integer interval `Finset.Ico a b` of width `b - a ≤ N`, the linear exponential sum
`∑ j ∈ Ico a b, stdExp (β * j + c₀)` is bounded in norm by `Real.linearExpBound N β`. -/
theorem norm_sum_Ico_stdExp_linear_le_linearExpBound {a b : ℤ} {N : ℕ} (hab : b - a ≤ N)
    (β c₀ : ℝ) :
    ‖∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)‖ ≤ Real.linearExpBound N β := by
  have hcard : ‖∑ j ∈ Ico a b, stdExp (β * (j : ℝ) + c₀)‖ ≤ (N : ℝ) := by
    refine (norm_sum_stdExp_le_card _ _).trans ?_
    rw [Int.card_Ico]
    exact_mod_cast (by omega : (b - a).toNat ≤ N)
  rw [Real.linearExpBound_def]
  split_ifs with h0
  · exact hcard
  · refine le_min hcard ?_
    have hpos : 0 < 2 * ‖(β : UnitAddCircle)‖ :=
      mul_pos zero_lt_two (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    rw [le_div_iff₀ hpos]
    exact norm_sum_Ico_stdExp_linear_mul_le a b β c₀

end CircleMethod

namespace Polynomial

/-- Sharp polynomial Weyl differencing inequality: for any polynomial `P : ℝ[X]` of degree at most
`d` (`2 ≤ d`) and any `1 ≤ N`, `‖∑ j ∈ Ico 0 N, stdExp (P.eval j)‖ ^ (2 ^ (d - 1))` is bounded by
`(2N)^(2^(d-1) - d) *`
`((d - 1) 2^(d-2) N^(d-1) + 2^(d-1) ∑_{h ∈ [1, N)^(d-1)} B(N, d! (∏ h_i) P_d))`. -/
theorem norm_sum_stdExp_pow_le_sharp {P : ℝ[X]} {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N)
    (hP : P.natDegree ≤ d) :
    ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ^ (2 ^ (d - 1)) ≤
      (2 * (N : ℝ)) ^ (2 ^ (d - 1) - d) *
        (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (N : ℝ) ^ (d - 1) +
          (2 : ℝ) ^ (d - 1) * ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 N),
            Real.linearExpBound N (((d.factorial * ∏ i, h i : ℕ) : ℝ) * P.coeff d)) := by
  have hfold := CircleMethod.norm_sum_stdExp_pow_two_pow_le_folded (r := d - 1) (N := N) (a := 0)
    (b := N) (by omega) hN (by omega) (fun j : ℤ ↦ P.eval (j : ℝ))
  have hexp1 : 2 ^ (d - 1) - (d - 1) - 1 = 2 ^ (d - 1) - d := by omega
  have hexp2 : d - 1 - 1 = d - 2 := by omega
  rw [hexp1, hexp2] at hfold
  refine hfold.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left ?_
    (by positivity)) _) (by positivity))
  refine sum_le_sum fun h _ ↦ ?_
  obtain ⟨c₀, hc₀⟩ :=
    P.exists_fwdDiffList_ofFn_eval_intCast_eq (by omega) hP (fun i ↦ (h i : ℤ))
  have hcongr : (∑ j ∈ CircleMethod.weylInterval 0 N (fun i ↦ (h i : ℤ)),
      CircleMethod.stdExp (TauCeti.fwdDiffList (List.ofFn (fun i ↦ (h i : ℤ)))
        (fun k : ℤ ↦ P.eval (k : ℝ)) j)) =
      ∑ j ∈ CircleMethod.weylInterval 0 N (fun i ↦ (h i : ℤ)),
        CircleMethod.stdExp
          ((((d.factorial * ∏ i, h i : ℕ) : ℝ) * P.coeff d) * (j : ℝ) + c₀) := by
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hc₀ j]
    congr 1
    push_cast
    ring
  rw [hcongr]
  exact CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound
    ((CircleMethod.weylIntervalBounds_sub_le 0 N (fun i ↦ (h i : ℤ))).trans (by omega)) _ c₀

/-- Sharp polynomial Weyl differencing inequality when the degree-`d` coefficient `P.coeff d` is
irrational (`2 ≤ d`, `1 ≤ N`), written directly with
`min N (1 / (2 * ‖((d! * ∏ i, h i : ℝ) * P.coeff d : UnitAddCircle)‖))`. -/
theorem norm_sum_stdExp_pow_le_sharp_of_irrational {P : ℝ[X]} {d N : ℕ} (hd : 2 ≤ d)
    (hN : 1 ≤ N) (hP : P.natDegree ≤ d) (hα : Irrational (P.coeff d)) :
    ‖∑ j ∈ Ico (0 : ℤ) N, CircleMethod.stdExp (P.eval (j : ℝ))‖ ^ (2 ^ (d - 1)) ≤
      (2 * (N : ℝ)) ^ (2 ^ (d - 1) - d) *
        (((d - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d - 2) * (N : ℝ) ^ (d - 1) +
          (2 : ℝ) ^ (d - 1) * ∑ h ∈ Fintype.piFinset (fun _ : Fin (d - 1) ↦ Ico 1 N),
            min (N : ℝ)
              (1 / (2 * ‖(((d.factorial * ∏ i, h i : ℕ) : ℝ) * P.coeff d : UnitAddCircle)‖))) := by
  refine (P.norm_sum_stdExp_pow_le_sharp hd hN hP).trans_eq ?_
  congr 3
  refine sum_congr rfl fun h hh ↦ ?_
  rw [Fintype.mem_piFinset] at hh
  have hprod : 1 ≤ d.factorial * ∏ i, h i :=
    Nat.mul_pos (Nat.factorial_pos d) (Finset.one_le_prod fun i _ ↦ (mem_Ico.mp (hh i)).1)
  exact Real.linearExpBound_natCast_mul_of_irrational N hα hprod

end Polynomial

end WeylIntervalsAndDifferencing
