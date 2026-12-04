/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import PaperLib.Algebra.Polynomial.DividedDifference
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive Newton Divided Differences and Interpolation Error

This module develops list-indexed recursive Newton divided differences over an arbitrary field `K`,
bridges them to the `Fin`-indexed partial-fraction divided differences of
`PaperLib.Algebra.Polynomial.DividedDifference` and the Lagrange interpolation polynomial of
`Mathlib.LinearAlgebra.Lagrange`, establishes permutation symmetry, the general endpoint
recurrence, the Leibniz product rule, polynomial vanishing and leading-coefficient extraction, the
Newton interpolation polynomial with its exact algebraic remainder formula, and the
Genocchi--Hermite mean-value theorem and Cauchy interpolation remainder on open intervals for
real `C^n` functions. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.DiscreteCalculus.dividedDiff`: recursive Newton divided difference on a node list
  `xs : List K`.
- `PaperLib.DiscreteCalculus.newtonInterpPoly`: Newton form of the interpolating polynomial.

## Main results

- `PaperLib.DiscreteCalculus.dividedDiff_eq_sum`,
  `PaperLib.DiscreteCalculus.dividedDiff_eq_finset_sum`:
  explicit partial-fraction Lagrange sum formulas on duplicate-free node lists.
- `PaperLib.DiscreteCalculus.dividedDiff_ofFn`: equality with `Lagrange.dividedDiff` on injective
  tuples.
- `PaperLib.DiscreteCalculus.dividedDiff_perm`: permutation invariance on duplicate-free node lists.
- `PaperLib.DiscreteCalculus.dividedDiff_append_recurrence`: general endpoint recurrence on
  `x :: xs ++ [y]`.
- `PaperLib.DiscreteCalculus.dividedDiff_mul`: Leibniz product rule for divided differences.
- `PaperLib.DiscreteCalculus.dividedDiff_poly_eval_eq_coeff`,
  `PaperLib.DiscreteCalculus.dividedDiff_poly_eval_eq_zero`,
  `PaperLib.DiscreteCalculus.dividedDiff_pow_eq_zero`,
  `PaperLib.DiscreteCalculus.dividedDiff_pow_eq_one`:
  action on polynomials and monomials.
- `PaperLib.DiscreteCalculus.newtonInterpPoly_append_singleton`,
  `PaperLib.DiscreteCalculus.degree_newtonInterpPoly_lt`,
  `PaperLib.DiscreteCalculus.natDegree_newtonInterpPoly_le`,
  `PaperLib.DiscreteCalculus.eval_newtonInterpPoly_of_mem`,
  `PaperLib.DiscreteCalculus.newtonInterpPoly_eq_lagrange_interpolate`,
  `PaperLib.DiscreteCalculus.newtonInterpPoly_eval_eq_self`,
  `PaperLib.DiscreteCalculus.sub_eval_newtonInterpPoly`,
  `PaperLib.DiscreteCalculus.coeff_newtonInterpPoly_top`:
  structural, interpolation, uniqueness, leading-coefficient, and exact algebraic error formulas.
- `PaperLib.DiscreteCalculus.exists_iteratedDeriv_eq_dividedDiff_strictMono`,
  `PaperLib.DiscreteCalculus.exists_iteratedDeriv_eq_dividedDiff`,
  `PaperLib.DiscreteCalculus.exists_eval_newtonInterpPoly_error`:
  Genocchi--Hermite mean-value theorem and Cauchy remainder theorem on open intervals.

## References

- J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002.
  doi:10.1007/978-0-387-21738-3.
- E. Süli and D. F. Mayers, *An Introduction to Numerical Analysis*, Cambridge University Press,
  2003. doi:10.1017/cbo9780511801181.
- C. de Boor, *Divided Differences*, Surv. Approx. Theory 1 (2005), 46--69, arXiv:math/0502036.
  doi:10.48550/arxiv.math/0502036.
-/

public section

namespace PaperLib.DiscreteCalculus

open scoped BigOperators

section RecursiveDef

variable {K : Type*} [Field K]

private theorem list_twoHead_rec {α : Type*} {P : List α → Prop}
    (nil : P []) (singleton : ∀ x, P [x])
    (cons_cons : ∀ x y rest, P (y :: rest) → P (x :: rest) → P (x :: y :: rest)) :
    ∀ xs, P xs := by
  intro xs
  suffices ∀ n (l : List α), l.length = n → P l from this xs.length xs rfl
  intro n
  induction n with
  | zero =>
    intro l hl
    rw [List.length_eq_zero_iff.mp hl]
    exact nil
  | succ n ih =>
    intro l hl
    match l with
    | [] => simp at hl
    | [x] => exact singleton x
    | x :: y :: rest =>
      exact cons_cons x y rest (ih (y :: rest) (by simpa using hl))
        (ih (x :: rest) (by simpa using hl))

/-- Recursive Newton divided difference of `f : K → K` on a list of nodes `xs : List K`.
Returns `0` on the empty list, `f x` on a singleton `[x]`, and
`(dividedDiff f (y :: rest) - dividedDiff f (x :: rest)) / (y - x)` on `x :: y :: rest`. -/
def dividedDiff (f : K → K) : List K → K
  | [] => 0
  | [x] => f x
  | x :: y :: rest =>
    (dividedDiff f (y :: rest) - dividedDiff f (x :: rest)) / (y - x)

/-- The divided difference on the empty list is `0`. -/
@[simp, grind =]
theorem dividedDiff_nil (f : K → K) : dividedDiff f [] = 0 := by rw [dividedDiff]

/-- The divided difference on a singleton `[x]` is `f x`. -/
@[simp, grind =]
theorem dividedDiff_singleton (f : K → K) (x : K) : dividedDiff f [x] = f x := by rw [dividedDiff]

/-- Defining two-head recurrence for `dividedDiff`. -/
theorem dividedDiff_cons_cons (f : K → K) (x y : K) (rest : List K) :
    dividedDiff f (x :: y :: rest) =
      (dividedDiff f (y :: rest) - dividedDiff f (x :: rest)) / (y - x) := by rw [dividedDiff]

/-- Explicit difference quotient for a pair of nodes `[x, y]`. -/
theorem dividedDiff_pair (f : K → K) (x y : K) :
    dividedDiff f [x, y] = (f y - f x) / (y - x) := by
  rw [dividedDiff_cons_cons, dividedDiff_singleton, dividedDiff_singleton]

/-- The divided difference of the zero function is `0`. -/
@[simp, grind =]
theorem dividedDiff_zero (xs : List K) : dividedDiff (fun _ ↦ (0 : K)) xs = 0 := by
  induction xs using list_twoHead_rec with
  | nil => exact dividedDiff_nil _
  | singleton x => exact dividedDiff_singleton _ x
  | cons_cons x y rest ihy ihx =>
    rw [dividedDiff_cons_cons, ihy, ihx, sub_self, zero_div]

/-- The divided difference of a constant function on at least two nodes is `0`. -/
theorem dividedDiff_const_of_two_le (c : K) {xs : List K} (h : 2 ≤ xs.length) :
    dividedDiff (fun _ ↦ c) xs = 0 := by
  induction xs using list_twoHead_rec with
  | nil => simp at h
  | singleton x => simp at h
  | cons_cons x y rest ihy ihx =>
    cases rest with
    | nil => rw [dividedDiff_pair, sub_self, zero_div]
    | cons z rest' =>
      have h2 : 2 ≤ (y :: z :: rest').length := by simp
      have h2' : 2 ≤ (x :: z :: rest').length := by simp
      rw [dividedDiff_cons_cons, ihy h2, ihx h2', sub_self, zero_div]

/-- Additivity of `dividedDiff` in the function argument. -/
theorem dividedDiff_add (f g : K → K) (xs : List K) :
    dividedDiff (fun t ↦ f t + g t) xs = dividedDiff f xs + dividedDiff g xs := by
  induction xs using list_twoHead_rec with
  | nil => simp
  | singleton x => simp
  | cons_cons x y rest ihy ihx =>
    rw [dividedDiff_cons_cons, dividedDiff_cons_cons, dividedDiff_cons_cons, ihy, ihx]
    ring

/-- Negation equivariance of `dividedDiff` in the function argument. -/
theorem dividedDiff_neg (f : K → K) (xs : List K) :
    dividedDiff (fun t ↦ -f t) xs = -dividedDiff f xs := by
  induction xs using list_twoHead_rec with
  | nil => simp
  | singleton x => simp
  | cons_cons x y rest ihy ihx =>
    rw [dividedDiff_cons_cons, dividedDiff_cons_cons, ihy, ihx]
    ring

/-- Subtractivity of `dividedDiff` in the function argument. -/
theorem dividedDiff_sub (f g : K → K) (xs : List K) :
    dividedDiff (fun t ↦ f t - g t) xs = dividedDiff f xs - dividedDiff g xs := by
  simp only [sub_eq_add_neg, dividedDiff_add, dividedDiff_neg]

/-- Left scalar homogeneity of `dividedDiff` in the function argument. -/
theorem dividedDiff_const_mul (c : K) (f : K → K) (xs : List K) :
    dividedDiff (fun t ↦ c * f t) xs = c * dividedDiff f xs := by
  induction xs using list_twoHead_rec with
  | nil => simp
  | singleton x => simp
  | cons_cons x y rest ihy ihx =>
    rw [dividedDiff_cons_cons, dividedDiff_cons_cons, ihy, ihx]
    ring

/-- Right scalar homogeneity of `dividedDiff` in the function argument. -/
theorem dividedDiff_mul_const (f : K → K) (c : K) (xs : List K) :
    dividedDiff (fun t ↦ f t * c) xs = dividedDiff f xs * c := by
  simpa only [mul_comm _ c] using dividedDiff_const_mul c f xs

/-- Finite-sum linearity of `dividedDiff` in the function argument. -/
theorem dividedDiff_sum {ι : Type*} (s : Finset ι) (F : ι → K → K) (xs : List K) :
    dividedDiff (fun t ↦ ∑ i ∈ s, F i t) xs = ∑ i ∈ s, dividedDiff (F i) xs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, dividedDiff_add, ih]

/-- Congruence of `dividedDiff`: the divided difference depends only on the values of `f` on
`xs`. -/
theorem dividedDiff_congr {f g : K → K} {xs : List K} (h : ∀ x ∈ xs, f x = g x) :
    dividedDiff f xs = dividedDiff g xs := by
  induction xs using list_twoHead_rec with
  | nil => simp
  | singleton x =>
    simp only [dividedDiff_singleton]
    exact h x (by simp)
  | cons_cons x y rest ihy ihx =>
    rw [dividedDiff_cons_cons, dividedDiff_cons_cons,
      ihy (fun z hz ↦ h z (by simp [hz])),
      ihx (fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact h z (by simp)
        · exact h z (by simp [hz']))]

end RecursiveDef

section ExplicitSumAndSymmetry

variable {K : Type*} [Field K]

/-- Partial-fraction Lagrange sum formula over `xs.toFinset` for `dividedDiff` on any
duplicate-free node list `xs`. -/
theorem dividedDiff_eq_finset_sum [DecidableEq K] (f : K → K) {xs : List K} (hnd : xs.Nodup) :
    dividedDiff f xs =
      ∑ x ∈ xs.toFinset, f x / ∏ y ∈ xs.toFinset.erase x, (x - y) := by
  induction xs using list_twoHead_rec with
  | nil => simp
  | singleton x => simp
  | cons_cons x y rest ihy ihx =>
    -- Step 1: Extract distinctness facts and apply the induction hypotheses on the two sublists.
    have hnd_cons := List.nodup_cons.mp hnd
    have hnd_y : (y :: rest).Nodup := hnd_cons.2
    have hnd_y_cons := List.nodup_cons.mp hnd_y
    have hxy_ne : x ≠ y := fun h ↦ hnd_cons.1 (by simp [h])
    have hx_not_rest : x ∉ rest := fun h ↦ hnd_cons.1 (List.mem_cons_of_mem y h)
    have hy_not_rest : y ∉ rest := hnd_y_cons.1
    have hnd_x : (x :: rest).Nodup := List.nodup_cons.mpr ⟨hx_not_rest, hnd_y_cons.2⟩
    have hxy : y - x ≠ 0 := sub_ne_zero.mpr hxy_ne.symm
    rw [dividedDiff_cons_cons, ihy hnd_y, ihx hnd_x, div_eq_iff hxy]
    -- Step 2: Decompose the finite sums into `x`, `y`, and `R = rest.toFinset`.
    set R : Finset K := rest.toFinset
    have hxR : x ∉ R := by simpa [R] using hx_not_rest
    have hyR : y ∉ R := by simpa [R] using hy_not_rest
    have h_toFinset_xy : (x :: y :: rest).toFinset = insert x (insert y R) := by simp [R]
    have h_toFinset_y : (y :: rest).toFinset = insert y R := by simp [R]
    have h_toFinset_x : (x :: rest).toFinset = insert x R := by simp [R]
    rw [h_toFinset_xy, h_toFinset_y, h_toFinset_x]
    have hx_not_yR : x ∉ insert y R := by simp [hxy_ne, hxR]
    rw [Finset.sum_insert hx_not_yR, Finset.sum_insert hyR, Finset.sum_insert hyR,
      Finset.sum_insert hxR]
    have h_er_x_xyR : (insert x (insert y R)).erase x = insert y R :=
      Finset.erase_insert hx_not_yR
    have h_er_y_xyR : (insert x (insert y R)).erase y = insert x R := by
      rw [Finset.insert_comm, Finset.erase_insert (by simp [hxy_ne.symm, hyR])]
    have h_er_x_xR : (insert x R).erase x = R := Finset.erase_insert hxR
    have h_er_y_yR : (insert y R).erase y = R := Finset.erase_insert hyR
    rw [h_er_x_xyR, h_er_y_xyR, h_er_x_xR, h_er_y_yR,
      Finset.prod_insert hyR, Finset.prod_insert hxR]
    -- Step 3: Match partial fractions term-by-term on `R`, `x`, and `y`.
    have h_sum_R :
        (∑ z ∈ R, f z / ∏ w ∈ (insert x (insert y R)).erase z, (z - w)) * (y - x) =
          (∑ z ∈ R, f z / ∏ w ∈ (insert y R).erase z, (z - w)) -
            (∑ z ∈ R, f z / ∏ w ∈ (insert x R).erase z, (z - w)) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzx : z ≠ x := fun h ↦ hxR (h ▸ hz)
      have hzy : z ≠ y := fun h ↦ hyR (h ▸ hz)
      have hzx_sub : z - x ≠ 0 := sub_ne_zero.mpr hzx
      have hzy_sub : z - y ≠ 0 := sub_ne_zero.mpr hzy
      have he1 : (insert x (insert y R)).erase z = insert x (insert y (R.erase z)) := by
        rw [Finset.erase_insert_of_ne hzx.symm, Finset.erase_insert_of_ne hzy.symm]
      have he2 : (insert y R).erase z = insert y (R.erase z) :=
        Finset.erase_insert_of_ne hzy.symm
      have he3 : (insert x R).erase z = insert x (R.erase z) :=
        Finset.erase_insert_of_ne hzx.symm
      have hx_not_yRz : x ∉ insert y (R.erase z) := by
        simp [hxy_ne, Finset.mem_erase, hxR]
      have hy_not_Rz : y ∉ R.erase z := fun h ↦ hyR (Finset.mem_of_mem_erase h)
      have hx_not_Rz : x ∉ R.erase z := fun h ↦ hxR (Finset.mem_of_mem_erase h)
      rw [he1, he2, he3, Finset.prod_insert hx_not_yRz, Finset.prod_insert hy_not_Rz,
        Finset.prod_insert hx_not_Rz]
      set P : K := ∏ w ∈ R.erase z, (z - w)
      have hP : P ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun w hw ↦ ?_
        exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm
      field_simp [hzx_sub, hzy_sub, hP]
      ring
    have h_x_term :
        f x / ((x - y) * ∏ w ∈ R, (x - w)) * (y - x) = -(f x / ∏ w ∈ R, (x - w)) := by
      have hPx : ∏ w ∈ R, (x - w) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun w hw ↦ sub_ne_zero.mpr fun h ↦ hxR (h ▸ hw)
      have hxy' : x - y ≠ 0 := sub_ne_zero.mpr hxy_ne
      field_simp [hxy', hPx]
      ring
    have h_y_term :
        f y / ((y - x) * ∏ w ∈ R, (y - w)) * (y - x) = f y / ∏ w ∈ R, (y - w) := by
      have hPy : ∏ w ∈ R, (y - w) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun w hw ↦ sub_ne_zero.mpr fun h ↦ hyR (h ▸ hw)
      field_simp [hxy, hPy]
    rw [add_mul, add_mul, h_x_term, h_y_term, h_sum_R]
    ring

/-- Partial-fraction Lagrange sum formula over `Fin xs.length` for `dividedDiff` on any
duplicate-free node list `xs`. -/
theorem dividedDiff_eq_sum (f : K → K) {xs : List K} (hnd : xs.Nodup) :
    dividedDiff f xs =
      ∑ i : Fin xs.length,
        f xs[i] / ∏ j ∈ Finset.univ.erase i, (xs[i] - xs[j]) := by
  classical
  rw [dividedDiff_eq_finset_sum f hnd]
  symm
  refine Finset.sum_bij (fun (i : Fin xs.length) _ ↦ xs[i]) ?_ ?_ ?_ ?_
  · intro i _
    exact List.mem_toFinset.mpr (List.getElem_mem i.isLt)
  · intro i₁ _ i₂ _ h
    exact (List.nodup_iff_injective_getElem.mp hnd) h
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  · intro i _
    congr 1
    refine Finset.prod_bij (fun (j : Fin xs.length) _ ↦ xs[j]) ?_ ?_ ?_ ?_
    · intro j hj
      refine Finset.mem_erase.mpr ⟨?_, List.mem_toFinset.mpr (List.getElem_mem j.isLt)⟩
      intro heq
      exact Finset.ne_of_mem_erase hj ((List.nodup_iff_injective_getElem.mp hnd) heq)
    · intro j₁ _ j₂ _ h
      exact (List.nodup_iff_injective_getElem.mp hnd) h
    · intro y hy
      rcases Finset.mem_erase.mp hy with ⟨hyne, hymem⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hymem)
      refine ⟨⟨j, hj⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      intro hji
      exact hyne (congrArg (fun k : Fin xs.length ↦ xs[k]) hji)
    · intro j _; rfl

/-- Bridge to `Lagrange.dividedDiff`: on `List.ofFn x` for an injective family `x : Fin m → K`,
`DiscreteCalculus.dividedDiff f (List.ofFn x)` agrees with `Lagrange.dividedDiff x f`. -/
theorem dividedDiff_ofFn {m : ℕ} (x : Fin m → K) (hx : Function.Injective x) (f : K → K) :
    dividedDiff f (List.ofFn x) = Lagrange.dividedDiff x f := by
  have hnd : (List.ofFn x).Nodup := List.nodup_ofFn.mpr hx
  rw [dividedDiff_eq_sum f hnd, Lagrange.dividedDiff_apply]
  refine Finset.sum_equiv (finCongr (List.length_ofFn)) (fun _ ↦ by simp) fun i _ ↦ ?_
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  have hi : (List.ofFn x)[i] = x ((finCongr (List.length_ofFn)) i) := by
    simp
    rfl
  rw [hi]
  congr 1
  refine Finset.prod_equiv (finCongr (List.length_ofFn)) (fun j ↦ ?_) fun j _ ↦ ?_
  · simp [Fin.ext_iff]
  · simp
    rfl

/-- Permutation invariance of `dividedDiff` on duplicate-free node lists. -/
theorem dividedDiff_perm (f : K → K) {xs ys : List K} (hperm : xs.Perm ys) (hnd : xs.Nodup) :
    dividedDiff f xs = dividedDiff f ys := by
  classical
  have hfs : xs.toFinset = ys.toFinset := by
    ext a
    simp [hperm.mem_iff]
  rw [dividedDiff_eq_finset_sum f hnd, dividedDiff_eq_finset_sum f (hperm.nodup_iff.mp hnd), hfs]

/-- General endpoint recurrence: on a duplicate-free node list `x :: xs ++ [y]`,
`dividedDiff f (x :: xs ++ [y])` is the difference quotient of `dividedDiff f (xs ++ [y])` and
`dividedDiff f (x :: xs)` divided by `y - x`. -/
theorem dividedDiff_append_recurrence (f : K → K) (x y : K) (xs : List K)
    (hnd : (x :: xs ++ [y]).Nodup) :
    dividedDiff f (x :: xs ++ [y]) =
      (dividedDiff f (xs ++ [y]) - dividedDiff f (x :: xs)) / (y - x) := by
  have hperm1 : (x :: xs ++ [y]).Perm (x :: y :: xs) :=
    List.Perm.cons x (List.perm_append_singleton y xs)
  have hperm2 : (xs ++ [y]).Perm (y :: xs) := List.perm_append_singleton y xs
  have hnd_tail : (xs ++ [y]).Nodup := (List.nodup_cons.mp hnd).2
  rw [dividedDiff_perm f hperm1 hnd, dividedDiff_cons_cons, dividedDiff_perm f hperm2 hnd_tail]

end ExplicitSumAndSymmetry

section LeibnizAndPolynomials

variable {K : Type*} [Field K]

/-- Leibniz product rule for Newton divided differences on a duplicate-free node list `xs`:
`(f * g)[x_0, ..., x_n] = ∑_{k = 0}^n f[x_0, ..., x_k] * g[x_k, ..., x_n]`. -/
theorem dividedDiff_mul (f g : K → K) {xs : List K} (hnd : xs.Nodup) :
    dividedDiff (fun t ↦ f t * g t) xs =
      ∑ k ∈ Finset.range xs.length,
        dividedDiff f (xs.take (k + 1)) * dividedDiff g (xs.drop k) := by
  suffices ∀ n (l : List K), l.length = n → l.Nodup →
      dividedDiff (fun t ↦ f t * g t) l =
        ∑ k ∈ Finset.range l.length,
          dividedDiff f (l.take (k + 1)) * dividedDiff g (l.drop k) from
    this xs.length xs rfl hnd
  intro n
  induction n with
  | zero =>
    intro l hl _
    rw [List.length_eq_zero_iff.mp hl]
    simp
  | succ n ih =>
    intro l hl hnd_l
    match l with
    | [] => simp at hl
    | [x] => simp
    | x :: w :: rest =>
      -- Split `w :: rest = mid ++ [y]` to expose both endpoints `x` and `y`.
      obtain ⟨mid, y, hwr⟩ : ∃ mid y, w :: rest = mid ++ [y] := by
        rcases (w :: rest).eq_nil_or_concat with h | ⟨mid, y, h⟩
        · exact absurd h (List.cons_ne_nil w rest)
        · exact ⟨mid, y, by simpa [List.concat_eq_append] using h⟩
      rw [hwr] at hl hnd_l ⊢
      have hlen_l : (x :: (mid ++ [y])).length = mid.length + 2 := by simp
      have hn_eq : n = mid.length + 1 := by simp at hl; omega
      have hnd_full : (x :: mid ++ [y]).Nodup := by simpa using hnd_l
      have hnd_left : (x :: mid).Nodup :=
        hnd_full.sublist (List.sublist_append_left (x :: mid) [y])
      have hnd_right : (mid ++ [y]).Nodup := (List.nodup_cons.mp hnd_full).2
      have hxy_ne : x ≠ y := by
        intro h
        have hy_mem : y ∈ mid ++ [y] := by simp
        exact (List.nodup_cons.mp hnd_full).1 (h ▸ hy_mem)
      have hxy : y - x ≠ 0 := sub_ne_zero.mpr hxy_ne.symm
      rw [show x :: (mid ++ [y]) = x :: mid ++ [y] from rfl,
        dividedDiff_append_recurrence _ x y mid hnd_full,
        ih (mid ++ [y]) (by simp; omega) hnd_right,
        ih (x :: mid) (by simp; omega) hnd_left,
        div_eq_iff hxy]
      set L : List K := x :: mid ++ [y]
      set N : ℕ := mid.length + 1
      have hL_len : L.length = N + 1 := by simp [L, N]
      have hright_len : (mid ++ [y]).length = N := by simp [N]
      have hleft_len : (x :: mid).length = N := by simp [N]
      rw [hL_len, hright_len, hleft_len]
      -- Split `(y - x) = (L[k] - x) + (y - L[k])` on each summand of the RHS.
      rw [Finset.sum_mul]
      have h_split :
          ∑ k ∈ Finset.range (N + 1),
              dividedDiff f (L.take (k + 1)) * dividedDiff g (L.drop k) * (y - x) =
            (∑ k ∈ Finset.range (N + 1),
              (if hk : k < L.length then (L[k] - x) else 0) *
                dividedDiff f (L.take (k + 1)) * dividedDiff g (L.drop k)) +
            (∑ k ∈ Finset.range (N + 1),
              dividedDiff f (L.take (k + 1)) *
                ((if hk : k < L.length then (y - L[k]) else 0) *
                  dividedDiff g (L.drop k))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k < L.length := by rw [hL_len]; exact Finset.mem_range.mp hk
        rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
        ring
      rw [h_split]
      -- Evaluate the first sum: the `k = 0` term vanishes and `k = j + 1` telescopes.
      have h_first :
          ∑ k ∈ Finset.range (N + 1),
              (if hk : k < L.length then (L[k] - x) else 0) *
                dividedDiff f (L.take (k + 1)) * dividedDiff g (L.drop k) =
            (∑ j ∈ Finset.range N,
              dividedDiff f ((mid ++ [y]).take (j + 1)) *
                dividedDiff g ((mid ++ [y]).drop j)) -
            (∑ j ∈ Finset.range N,
              dividedDiff f ((x :: mid).take (j + 1)) *
                dividedDiff g ((mid ++ [y]).drop j)) := by
        rw [Finset.sum_range_succ', ← Finset.sum_sub_distrib]
        have h0 : (if hk : 0 < L.length then (L[0] - x) else 0) *
            dividedDiff f (L.take 1) * dividedDiff g (L.drop 0) = 0 := by
          have h0lt : 0 < L.length := by rw [hL_len]; omega
          rw [dite_eq_left_of_eq_true (eq_true h0lt)]
          simp [L]
        rw [h0, add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjN : j < N := Finset.mem_range.mp hj
        have hlt : j + 1 < L.length := by rw [hL_len]; omega
        have hj_r : j < (mid ++ [y]).length := by rw [hright_len]; exact hjN
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        have h_drop : L.drop (j + 1) = (mid ++ [y]).drop j := by simp [L]
        have h_take_split :
            L.take (j + 2) = x :: ((mid ++ [y]).take j) ++ [(mid ++ [y])[j]'hj_r] := by
          have h1 : L.take (j + 2) = x :: (mid ++ [y]).take (j + 1) := by simp [L]
          rw [h1, List.take_succ_eq_append_getElem hj_r]
          rfl
        have h_Lx : L[j + 1]'hlt = (mid ++ [y])[j]'hj_r := by simp [L]
        have h_nd_take : (L.take (j + 2)).Nodup := hnd_full.sublist (List.take_sublist _ _)
        have h_ne_zx : (mid ++ [y])[j]'hj_r - x ≠ 0 := by
          refine sub_ne_zero.mpr fun h ↦ ?_
          exact (List.nodup_cons.mp hnd_full).1 (h ▸ List.getElem_mem hj_r)
        have h_rec :
            ((mid ++ [y])[j]'hj_r - x) * dividedDiff f (L.take (j + 2)) =
              dividedDiff f ((mid ++ [y]).take (j + 1)) -
                dividedDiff f ((x :: mid).take (j + 1)) := by
          have h_nd' : (x :: ((mid ++ [y]).take j) ++ [(mid ++ [y])[j]'hj_r]).Nodup := by
            rwa [← h_take_split]
          rw [h_take_split, dividedDiff_append_recurrence f x _ _ h_nd',
            mul_div_cancel₀ _ h_ne_zx]
          have h_r : (mid ++ [y]).take j ++ [(mid ++ [y])[j]'hj_r] =
              (mid ++ [y]).take (j + 1) := (List.take_succ_eq_append_getElem hj_r).symm
          have h_l : x :: (mid ++ [y]).take j = (x :: mid).take (j + 1) := by
            simp only [List.take_succ_cons]
            congr 1
            rw [List.take_append_of_le_length (by omega)]
          rw [h_r, h_l]
        rw [h_Lx, h_drop, h_rec]
        ring
      -- Evaluate the second sum: the `k = N` term vanishes and `k < N` telescopes.
      have h_second :
          ∑ k ∈ Finset.range (N + 1),
              dividedDiff f (L.take (k + 1)) *
                ((if hk : k < L.length then (y - L[k]) else 0) *
                  dividedDiff g (L.drop k)) =
            (∑ k ∈ Finset.range N,
              dividedDiff f ((x :: mid).take (k + 1)) *
                dividedDiff g ((mid ++ [y]).drop k)) -
            (∑ k ∈ Finset.range N,
              dividedDiff f ((x :: mid).take (k + 1)) *
                dividedDiff g ((x :: mid).drop k)) := by
        rw [Finset.sum_range_succ, ← Finset.sum_sub_distrib]
        have hN_term : dividedDiff f (L.take (N + 1)) *
            ((if hk : N < L.length then (y - L[N]) else 0) *
              dividedDiff g (L.drop N)) = 0 := by
          have hNlt : N < L.length := by rw [hL_len]; omega
          rw [dite_eq_left_of_eq_true (eq_true hNlt)]
          have hLN : L[N]'hNlt = y := by
            simp [L, N, List.getElem_append_right]
          rw [hLN, sub_self, zero_mul, mul_zero]
        rw [hN_term, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkN : k < N := Finset.mem_range.mp hk
        have hlt : k < L.length := by rw [hL_len]; omega
        have hk_left : k < (x :: mid).length := by rw [hleft_len]; exact hkN
        rw [dite_eq_left_of_eq_true (eq_true hlt)]
        have hL_eq : L = (x :: mid) ++ [y] := rfl
        have hLk : L[k]'hlt = (x :: mid)[k]'hk_left :=
          List.getElem_append_left (as := x :: mid) (bs := [y]) hk_left (h' := hlt)
        have h_take : L.take (k + 1) = (x :: mid).take (k + 1) := by
          rw [hL_eq, List.take_append_of_le_length (by omega)]
        have h_drop_split :
            L.drop k = L[k]'hlt :: ((x :: mid).drop (k + 1)) ++ [y] := by
          have h1 : L.drop k = (x :: mid).drop k ++ [y] := by
            rw [hL_eq, List.drop_append_of_le_length (by omega)]
          have h2 : (x :: mid).drop k = (x :: mid)[k]'hk_left :: (x :: mid).drop (k + 1) :=
            List.drop_eq_getElem_cons hk_left
          rw [h1, h2, hLk]
        have h_nd_drop : (L.drop k).Nodup := hnd_full.sublist (List.drop_sublist _ _)
        have h_ne_yz : y - L[k]'hlt ≠ 0 := by
          refine sub_ne_zero.mpr fun h ↦ ?_
          have h_mem_drop : L[k]'hlt ∈ (x :: mid) := by
            rw [hLk]
            exact List.getElem_mem hk_left
          have h_not_y : y ∉ (x :: mid) := by
            have hnd' : ((x :: mid) ++ [y]).Nodup := hnd_full
            rw [List.nodup_append] at hnd'
            exact fun hy ↦ hnd'.2.2 y hy y (by simp) rfl
          exact h_not_y (h ▸ h_mem_drop)
        have h_rec :
            (y - L[k]'hlt) * dividedDiff g (L.drop k) =
              dividedDiff g ((mid ++ [y]).drop k) -
                dividedDiff g ((x :: mid).drop k) := by
          have h_nd' : (L[k]'hlt :: ((x :: mid).drop (k + 1)) ++ [y]).Nodup := by
            rwa [← h_drop_split]
          rw [h_drop_split, dividedDiff_append_recurrence g _ y _ h_nd',
            mul_div_cancel₀ _ h_ne_yz]
          have h_r : (x :: mid).drop (k + 1) ++ [y] = (mid ++ [y]).drop k := by
            rw [List.drop_succ_cons, List.drop_append_of_le_length (by omega)]
          have h_l : L[k]'hlt :: (x :: mid).drop (k + 1) = (x :: mid).drop k := by
            rw [hLk]
            exact (List.drop_eq_getElem_cons hk_left).symm
          rw [h_r, h_l]
        rw [h_take, h_rec]
        ring
      rw [h_first, h_second]
      ring

/-- On a nonempty duplicate-free node list `xs`, the divided difference of a polynomial `p` of
degree `< xs.length` equals the `(xs.length - 1)`-st coefficient of `p`. -/
theorem dividedDiff_poly_eval_eq_coeff (p : Polynomial K) {xs : List K} (hnd : xs.Nodup)
    (hdeg : p.degree < xs.length) :
    dividedDiff p.eval xs = p.coeff (xs.length - 1) := by
  by_cases hne : xs = []
  · subst hne
    have hp0 : p = 0 := by
      rcases eq_or_ne p 0 with rfl | hp
      · rfl
      · exfalso
        rw [Polynomial.degree_eq_natDegree hp] at hdeg
        simp at hdeg
    subst hp0
    simp
  · let x : Fin xs.length → K := fun i ↦ xs[i]
    have hx : Function.Injective x := List.nodup_iff_injective_getElem.mp hnd
    have hof : List.ofFn x = xs := List.ofFn_getElem
    rw [← hof, dividedDiff_ofFn x hx p.eval, Lagrange.dividedDiff_eq_coeff_interpolate hx p.eval]
    have hinterp : Lagrange.interpolate Finset.univ x (p.eval ∘ x) = p := by
      symm
      refine Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) (v := x) (r := p.eval ∘ x)
        hx.injOn ?_ (fun i _ ↦ rfl)
      simpa using hdeg
    rw [hinterp, hof]

/-- Vanishing on low-degree polynomials: if `p.degree + 1 < xs.length` and `xs.Nodup`, then
`dividedDiff p.eval xs = 0`. -/
theorem dividedDiff_poly_eval_eq_zero (p : Polynomial K) {xs : List K} (hnd : xs.Nodup)
    (hdeg : p.degree + 1 < xs.length) :
    dividedDiff p.eval xs = 0 := by
  have hlt : p.degree < xs.length := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [Polynomial.degree_eq_natDegree hp] at hdeg ⊢
      norm_cast at hdeg ⊢
      omega
  rw [dividedDiff_poly_eval_eq_coeff p hnd hlt]
  refine Polynomial.coeff_eq_zero_of_degree_lt ?_
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [Polynomial.degree_eq_natDegree hp] at hdeg ⊢
    norm_cast at hdeg ⊢
    omega

/-- Monomial vanishing: if `d + 1 < xs.length` and `xs.Nodup`, then
`dividedDiff (fun t ↦ t ^ d) xs = 0`. -/
theorem dividedDiff_pow_eq_zero (d : ℕ) {xs : List K} (hnd : xs.Nodup) (hd : d + 1 < xs.length) :
    dividedDiff (fun t ↦ t ^ d) xs = 0 := by
  have h := dividedDiff_poly_eval_eq_zero (Polynomial.X ^ d : Polynomial K) hnd (by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hd)
  simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h

/-- Monomial normalization: if `d + 1 = xs.length` and `xs.Nodup`, then
`dividedDiff (fun t ↦ t ^ d) xs = 1`. -/
theorem dividedDiff_pow_eq_one (d : ℕ) {xs : List K} (hnd : xs.Nodup) (hd : d + 1 = xs.length) :
    dividedDiff (fun t ↦ t ^ d) xs = 1 := by
  have h := dividedDiff_poly_eval_eq_coeff (Polynomial.X ^ d : Polynomial K) hnd (by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast (by omega : d < xs.length))
  have hsub : xs.length - 1 = d := by omega
  simpa only [Polynomial.eval_pow, Polynomial.eval_X, hsub, Polynomial.coeff_X_pow_self] using h

end LeibnizAndPolynomials

section NewtonInterpolation

variable {K : Type*} [Field K]

/-- Newton form of the interpolating polynomial of `f : K → K` on a node list `xs : List K`:
`∑_{k = 0}^{n - 1} f[x_0, ..., x_k] * ∏_{j = 0}^{k - 1} (X - x_j)`. -/
noncomputable def newtonInterpPoly (f : K → K) (xs : List K) : Polynomial K :=
  ∑ k : Fin xs.length,
    Polynomial.C (dividedDiff f (xs.take (k.1 + 1))) *
      ((xs.take k.1).map (fun a ↦ Polynomial.X - Polynomial.C a)).prod

/-- Definitional formula for `newtonInterpPoly`. -/
theorem newtonInterpPoly_def (f : K → K) (xs : List K) :
    newtonInterpPoly f xs =
      ∑ k : Fin xs.length,
        Polynomial.C (dividedDiff f (xs.take (k.1 + 1))) *
          ((xs.take k.1).map (fun a ↦ Polynomial.X - Polynomial.C a)).prod := by
  rfl

/-- The Newton interpolating polynomial on the empty node list is `0`. -/
@[simp, grind =]
theorem newtonInterpPoly_nil (f : K → K) : newtonInterpPoly f [] = 0 := by
  simp [newtonInterpPoly_def]

/-- The Newton interpolating polynomial on a singleton `[x]` is the constant polynomial
`C (f x)`. -/
@[simp, grind =]
theorem newtonInterpPoly_singleton (f : K → K) (x : K) :
    newtonInterpPoly f [x] = Polynomial.C (f x) := by
  simp [newtonInterpPoly_def]

/-- Incremental update formula: appending a new node `y` adds the single Newton basis term
`C (dividedDiff f (xs ++ [y])) * ∏_{a ∈ xs} (X - C a)`. -/
theorem newtonInterpPoly_append_singleton (f : K → K) (xs : List K) (y : K) :
    newtonInterpPoly f (xs ++ [y]) =
      newtonInterpPoly f xs +
        Polynomial.C (dividedDiff f (xs ++ [y])) *
          (xs.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod := by
  rw [newtonInterpPoly_def, newtonInterpPoly_def]
  have hlen : (xs ++ [y]).length = xs.length + 1 := by simp
  trans ∑ k : Fin (xs.length + 1),
      Polynomial.C (dividedDiff f ((xs ++ [y]).take (k.1 + 1))) *
        (((xs ++ [y]).take k.1).map (fun a ↦ Polynomial.X - Polynomial.C a)).prod
  · refine Finset.sum_equiv (finCongr hlen) (fun _ ↦ by simp) fun k _ ↦ ?_
    simp
  · rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_castSucc]
      have h1 : (xs ++ [y]).take (k.1 + 1) = xs.take (k.1 + 1) :=
        List.take_append_of_le_length (by omega)
      have h2 : (xs ++ [y]).take k.1 = xs.take k.1 :=
        List.take_append_of_le_length (by omega)
      rw [h1, h2]
    · simp only [Fin.val_last]
      have h1 : (xs ++ [y]).take (xs.length + 1) = xs ++ [y] :=
        List.take_of_length_le (by simp)
      have h2 : (xs ++ [y]).take xs.length = xs := by
        rw [List.take_append_of_le_length le_rfl, List.take_length]
      rw [h1, h2]

private theorem degree_list_prod_X_sub_C (xs : List K) :
    ((xs.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod).degree =
      (xs.length : WithBot ℕ) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [Polynomial.degree_mul, Polynomial.degree_X_sub_C, ih, add_comm]

/-- Degree bound for `newtonInterpPoly`: `(newtonInterpPoly f xs).degree < xs.length`. -/
theorem degree_newtonInterpPoly_lt (f : K → K) (xs : List K) :
    (newtonInterpPoly f xs).degree < xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs y ih =>
    rw [newtonInterpPoly_append_singleton, List.length_append, List.length_singleton,
      Nat.cast_add, Nat.cast_one]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_lt_of_le ih (by exact_mod_cast Nat.le_succ xs.length)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      rw [degree_list_prod_X_sub_C]
      have hle : (Polynomial.C (dividedDiff f (xs ++ [y]))).degree + (xs.length : WithBot ℕ) ≤
          0 + (xs.length : WithBot ℕ) :=
        add_le_add_left Polynomial.degree_C_le _
      refine lt_of_le_of_lt hle ?_
      rw [zero_add]
      exact_mod_cast Nat.lt_succ_self xs.length

/-- Natural-degree bound for `newtonInterpPoly`:
`(newtonInterpPoly f xs).natDegree ≤ xs.length - 1`. -/
theorem natDegree_newtonInterpPoly_le (f : K → K) (xs : List K) :
    (newtonInterpPoly f xs).natDegree ≤ xs.length - 1 := by
  rcases eq_or_ne (newtonInterpPoly f xs) 0 with h0 | h0
  · simp [h0]
  · have hlt := degree_newtonInterpPoly_lt f xs
    rw [Polynomial.degree_eq_natDegree h0] at hlt
    norm_cast at hlt
    omega

/-- Exact algebraic interpolation error formula (Newton remainder): for a duplicate-free node list
`xs` and any point `x ∉ xs`,
`f x - (newtonInterpPoly f xs).eval x = dividedDiff f (xs ++ [x]) * ∏_{a ∈ xs} (x - a)`. -/
theorem sub_eval_newtonInterpPoly (f : K → K) {xs : List K} (hnd : xs.Nodup) {x : K}
    (hx : x ∉ xs) :
    f x - (newtonInterpPoly f xs).eval x =
      dividedDiff f (xs ++ [x]) * (xs.map (fun a ↦ x - a)).prod := by
  induction xs using List.reverseRecOn generalizing x with
  | nil => simp
  | append_singleton xs y ih =>
    have hnd_xs : xs.Nodup := hnd.sublist (List.sublist_append_left xs [y])
    have hy_not_xs : y ∉ xs := by
      rw [List.nodup_append] at hnd
      exact fun hy ↦ hnd.2.2 y hy y (by simp) rfl
    have hx_not_xs : x ∉ xs := fun h ↦ hx (List.mem_append_left [y] h)
    have hxy_ne : x ≠ y := fun h ↦ hx (by simp [h])
    rw [newtonInterpPoly_append_singleton, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_list_prod, List.map_map]
    have hmap : ((fun a ↦ Polynomial.eval x (Polynomial.X - Polynomial.C a))) =
        (fun a ↦ x - a) := by
      funext a; simp
    rw [show (Polynomial.eval x ∘ fun a ↦ Polynomial.X - Polynomial.C a) = (fun a ↦ x - a) from
      hmap]
    have hsub_ih := ih hnd_xs hx_not_xs
    have hstep :
        f x - ((newtonInterpPoly f xs).eval x +
            dividedDiff f (xs ++ [y]) * (xs.map (fun a ↦ x - a)).prod) =
          (dividedDiff f (xs ++ [x]) - dividedDiff f (xs ++ [y])) *
            (xs.map (fun a ↦ x - a)).prod := by
      rw [← sub_sub, hsub_ih, sub_mul]
    rw [hstep]
    have hnd_yxsx : (y :: xs ++ [x]).Nodup := by
      rw [List.cons_append, List.nodup_cons]
      refine ⟨fun h ↦ ?_, List.nodup_append.mpr ⟨hnd_xs, List.nodup_singleton x, ?_⟩⟩
      · rcases List.mem_append.mp h with hy | hy
        · exact hy_not_xs hy
        · exact hxy_ne (List.mem_singleton.mp hy).symm
      · intro a ha b hb hab
        rcases List.mem_singleton.mp hb with rfl
        exact hx_not_xs (hab ▸ ha)
    have hperm_all : ((xs ++ [y]) ++ [x]).Perm (y :: xs ++ [x]) :=
      (List.perm_append_singleton y xs).append_right [x]
    have hperm_y : (xs ++ [y]).Perm (y :: xs) := List.perm_append_singleton y xs
    have hnd_all : ((xs ++ [y]) ++ [x]).Nodup := hperm_all.nodup_iff.mpr hnd_yxsx
    have hnd_xy : (xs ++ [y]).Nodup := hnd
    have hrec := dividedDiff_append_recurrence f y x xs hnd_yxsx
    rw [← dividedDiff_perm f hperm_all hnd_all, ← dividedDiff_perm f hperm_y hnd_xy] at hrec
    have hxy_sub : x - y ≠ 0 := sub_ne_zero.mpr hxy_ne
    have hdiff : dividedDiff f (xs ++ [x]) - dividedDiff f (xs ++ [y]) =
        dividedDiff f ((xs ++ [y]) ++ [x]) * (x - y) := by
      rw [hrec, div_mul_cancel₀ _ hxy_sub]
    rw [hdiff, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    ring

/-- Interpolation property: for a duplicate-free node list `xs`, `newtonInterpPoly f xs` agrees
with `f` at every node `a ∈ xs`. -/
theorem eval_newtonInterpPoly_of_mem (f : K → K) {xs : List K} (hnd : xs.Nodup) {a : K}
    (ha : a ∈ xs) :
    (newtonInterpPoly f xs).eval a = f a := by
  induction xs using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton xs y ih =>
    have hnd_xs : xs.Nodup := hnd.sublist (List.sublist_append_left xs [y])
    have hy_not_xs : y ∉ xs := by
      rw [List.nodup_append] at hnd
      exact fun hy ↦ hnd.2.2 y hy y (by simp) rfl
    rw [newtonInterpPoly_append_singleton, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_list_prod, List.map_map]
    have hmap : (Polynomial.eval a ∘ fun b ↦ Polynomial.X - Polynomial.C b) =
        (fun b ↦ a - b) := by
      funext b; simp
    rw [hmap]
    rcases List.mem_append.mp ha with h_in | h_eq
    · have hprod0 : (xs.map (fun b ↦ a - b)).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨a, h_in, sub_self a⟩)
      rw [hprod0, mul_zero, add_zero]
      exact ih hnd_xs h_in
    · have ha_eq : a = y := List.mem_singleton.mp h_eq
      subst ha_eq
      have herr := sub_eval_newtonInterpPoly f hnd_xs hy_not_xs
      rw [← herr]
      ring

/-- Equivalence of Newton and Lagrange forms of the interpolating polynomial on a duplicate-free
node list `xs`. -/
theorem newtonInterpPoly_eq_lagrange_interpolate (f : K → K) {xs : List K} (hnd : xs.Nodup) :
    newtonInterpPoly f xs =
      Lagrange.interpolate Finset.univ (fun i : Fin xs.length ↦ xs[i]) (fun i ↦ f xs[i]) := by
  have hx : Function.Injective (fun i : Fin xs.length ↦ xs[i]) :=
    List.nodup_iff_injective_getElem.mp hnd
  refine Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ)
    (v := fun i : Fin xs.length ↦ xs[i]) (r := fun i ↦ f xs[i]) hx.injOn ?_ ?_
  · simpa using degree_newtonInterpPoly_lt f xs
  · intro i _
    exact eval_newtonInterpPoly_of_mem f hnd (List.getElem_mem i.isLt)

/-- Uniqueness / polynomial reproduction: if `p.degree < xs.length` and `xs.Nodup`, then the
Newton interpolating polynomial of `p.eval` at `xs` recovers `p`. -/
theorem newtonInterpPoly_eval_eq_self (p : Polynomial K) {xs : List K} (hnd : xs.Nodup)
    (hdeg : p.degree < xs.length) :
    newtonInterpPoly p.eval xs = p := by
  rw [newtonInterpPoly_eq_lagrange_interpolate p.eval hnd]
  symm
  have hx : Function.Injective (fun i : Fin xs.length ↦ xs[i]) :=
    List.nodup_iff_injective_getElem.mp hnd
  refine Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ)
    (v := fun i : Fin xs.length ↦ xs[i]) (r := fun i ↦ p.eval xs[i]) hx.injOn ?_ (fun _ _ ↦ rfl)
  simpa using hdeg

/-- On a duplicate-free node list `xs`, the `(xs.length - 1)`-st coefficient of
`newtonInterpPoly f xs` equals `dividedDiff f xs`. -/
theorem coeff_newtonInterpPoly_top (f : K → K) {xs : List K} (hnd : xs.Nodup) :
    (newtonInterpPoly f xs).coeff (xs.length - 1) = dividedDiff f xs := by
  by_cases hne : xs = []
  · subst hne; simp
  · let x : Fin xs.length → K := fun i ↦ xs[i]
    have hx : Function.Injective x := List.nodup_iff_injective_getElem.mp hnd
    have hof : List.ofFn x = xs := List.ofFn_getElem
    rw [newtonInterpPoly_eq_lagrange_interpolate f hnd]
    have hcomp : (fun i : Fin xs.length ↦ f xs[i]) = f ∘ x := rfl
    rw [hcomp, ← Lagrange.dividedDiff_eq_coeff_interpolate hx f, ← dividedDiff_ofFn x hx f, hof]

end NewtonInterpolation

section GenocchiHermite

/-- Genocchi--Hermite mean-value theorem on strictly increasing real nodes: if `xs : List ℝ` is
strictly increasing with `2 ≤ xs.length` and `f : ℝ → ℝ` is `C^(xs.length - 1)`, then there
exists `ξ` in the open interval `(xs.head _, xs.getLast _)` such that
`dividedDiff f xs = iteratedDeriv (xs.length - 1) f ξ / (xs.length - 1)!`. -/
theorem exists_iteratedDeriv_eq_dividedDiff_strictMono {f : ℝ → ℝ} {xs : List ℝ}
    (hmono : xs.Pairwise (· < ·)) (hxs : 2 ≤ xs.length)
    (hf : ContDiff ℝ (xs.length - 1 : ℕ) f) :
    ∃ ξ ∈ Set.Ioo (xs.head (List.ne_nil_of_length_pos (by omega)))
        (xs.getLast (List.ne_nil_of_length_pos (by omega))),
      dividedDiff f xs =
        iteratedDeriv (xs.length - 1) f ξ / ((xs.length - 1).factorial : ℝ) := by
  set m : ℕ := xs.length - 2
  have hlen : xs.length = m + 2 := by omega
  have hsub : xs.length - 1 = m + 1 := by omega
  have hnd : xs.Nodup := hmono.imp ne_of_lt
  let y : Fin (m + 2) → ℝ := fun i ↦ xs[i.1]'(by omega)
  have hy : StrictMono y := fun i j hij ↦
    (List.pairwise_iff_getElem.mp hmono) i.1 j.1 (by omega) (by omega) hij
  let P : Polynomial ℝ := newtonInterpPoly f xs
  have hP_natDeg : P.natDegree ≤ m + 1 := by
    simpa [P, hsub] using natDegree_newtonInterpPoly_le f xs
  have hP_coeff : P.coeff (m + 1) = dividedDiff f xs := by
    simpa [P, hsub] using coeff_newtonInterpPoly_top f hnd
  have h_iter_C : Polynomial.derivative^[m + 1] P =
      Polynomial.C (((m + 1).factorial : ℝ) * dividedDiff f xs) := by
    have hsub0 : P.natDegree - (m + 1) = 0 := Nat.sub_eq_zero_of_le hP_natDeg
    have hdeg0 : (Polynomial.derivative^[m + 1] P).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative P (m + 1)).trans hsub0.le)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul, hP_coeff]
  have hf' : ContDiff ℝ (m + 1 : ℕ) f := by rwa [← hsub]
  have hP_cd : ContDiff ℝ (m + 1 : ℕ) (fun t : ℝ ↦ P.eval t) :=
    Lagrange.contDiff_polynomial_eval P (m + 1 : ℕ)
  let g : ℝ → ℝ := fun t ↦ f t - P.eval t
  have hg_diff : ∀ j ≤ m, Differentiable ℝ (iteratedDeriv j g) := fun j hj ↦
    (hf'.sub hP_cd).differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_of_le hj)
  have hg_roots : ∀ i : Fin (m + 2), g (y i) = 0 := fun i ↦ by
    dsimp only [g, P, y]
    rw [eval_newtonInterpPoly_of_mem f hnd (List.getElem_mem (by omega)), sub_self]
  obtain ⟨ξ, hξ, hξ_zero⟩ :=
    Lagrange.exists_iteratedDeriv_eq_zero_of_strictMono_eq_zero hy hg_diff hg_roots
  have hy0 : y 0 = xs.head (List.ne_nil_of_length_pos (by omega)) := by
    simp [y, List.head_eq_getElem_zero]
  have hylast : y (Fin.last (m + 1)) = xs.getLast (List.ne_nil_of_length_pos (by omega)) := by
    simp [y, List.getLast_eq_getElem, hsub]
  refine ⟨ξ, by rwa [← hy0, ← hylast], ?_⟩
  have hsub_deriv : iteratedDeriv (m + 1) g ξ =
      iteratedDeriv (m + 1) f ξ - iteratedDeriv (m + 1) (fun t : ℝ ↦ P.eval t) ξ :=
    iteratedDeriv_fun_sub hf'.contDiffAt hP_cd.contDiffAt
  rw [hsub_deriv, congrFun (Lagrange.iteratedDeriv_polynomial_eval P (m + 1)) ξ, h_iter_C,
    Polynomial.eval_C, sub_eq_zero] at hξ_zero
  have hfac : (((m + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  rw [hsub]
  exact eq_div_iff_mul_eq hfac |>.mpr (by linarith)

/-- Genocchi--Hermite mean-value theorem on arbitrary duplicate-free real nodes: for any
duplicate-free list `xs : List ℝ` with `2 ≤ xs.length` and `f : ℝ → ℝ` of class
`C^(xs.length - 1)`, there exists `ξ` strictly between the minimum and maximum nodes of `xs`
such that `dividedDiff f xs = iteratedDeriv (xs.length - 1) f ξ / (xs.length - 1)!`. -/
theorem exists_iteratedDeriv_eq_dividedDiff {f : ℝ → ℝ} {xs : List ℝ}
    (hnd : xs.Nodup) (hxs : 2 ≤ xs.length)
    (hf : ContDiff ℝ (xs.length - 1 : ℕ) f)
    (hne : xs.toFinset.Nonempty :=
      ⟨xs[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega))⟩) :
    ∃ ξ ∈ Set.Ioo (xs.toFinset.min' hne) (xs.toFinset.max' hne),
      dividedDiff f xs =
        iteratedDeriv (xs.length - 1) f ξ / ((xs.length - 1).factorial : ℝ) := by
  let ys : List ℝ := xs.mergeSort (· ≤ ·)
  have hperm : ys.Perm xs := List.mergeSort_perm xs (· ≤ ·)
  have hys_nd : ys.Nodup := hperm.nodup_iff.mpr hnd
  have hys_len : ys.length = xs.length := hperm.length_eq
  have hys_le : ys.Pairwise (· ≤ ·) := by
    have hsorted := List.pairwise_mergeSort (le := fun a b : ℝ ↦ decide (a ≤ b))
      (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
      (fun a b ↦ by simp [le_total]) xs
    exact hsorted.imp (fun h ↦ by simpa using h)
  have hys_lt : ys.Pairwise (· < ·) :=
    (hys_le.and hys_nd).imp (fun ⟨hle, hne'⟩ ↦ lt_of_le_of_ne hle hne')
  have hys_ne : ys ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hys_2 : 2 ≤ ys.length := by omega
  have hf_ys : ContDiff ℝ (ys.length - 1 : ℕ) f := by rwa [hys_len]
  obtain ⟨ξ, hξ, hEq⟩ := exists_iteratedDeriv_eq_dividedDiff_strictMono hys_lt hys_2 hf_ys
  have hhead_eq : ys.head hys_ne = xs.toFinset.min' hne := by
    refine le_antisymm ?_ ?_
    · refine Finset.le_min' _ _ _ fun a ha ↦ ?_
      have hay : a ∈ ys := hperm.mem_iff.mpr (List.mem_toFinset.mp ha)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hay
      rw [List.head_eq_getElem_zero]
      rcases eq_or_ne i 0 with rfl | hi0
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hys_lt) 0 i (by omega) hi (by omega))
    · exact Finset.min'_le _ _ (List.mem_toFinset.mpr (hperm.mem_iff.mp (List.head_mem hys_ne)))
  have hlast_eq : ys.getLast hys_ne = xs.toFinset.max' hne := by
    refine le_antisymm ?_ ?_
    · exact Finset.le_max' _ _ (List.mem_toFinset.mpr (hperm.mem_iff.mp (List.getLast_mem hys_ne)))
    · refine Finset.max'_le _ _ _ fun a ha ↦ ?_
      have hay : a ∈ ys := hperm.mem_iff.mpr (List.mem_toFinset.mp ha)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hay
      rw [List.getLast_eq_getElem]
      rcases eq_or_ne i (ys.length - 1) with rfl | hilast
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hys_lt) i (ys.length - 1) hi (by omega)
          (by omega))
  refine ⟨ξ, ?_, ?_⟩
  · rwa [← hhead_eq, ← hlast_eq]
  · rw [dividedDiff_perm f hperm.symm hnd, hEq, hys_len]

/-- Cauchy interpolation remainder theorem: for a nonempty duplicate-free node list `xs : List ℝ`,
an evaluation point `x ∉ xs`, and `f : ℝ → ℝ` of class `C^(xs.length)`, there exists `ξ` strictly
between the minimum and maximum of `xs ++ [x]` such that
`f x - (newtonInterpPoly f xs).eval x = (iteratedDeriv xs.length f ξ / (xs.length)!) *
∏_{a ∈ xs} (x - a)`. -/
theorem exists_eval_newtonInterpPoly_error {f : ℝ → ℝ} {xs : List ℝ} {x : ℝ}
    (hnd : xs.Nodup) (hxs : xs ≠ []) (hx : x ∉ xs) (hf : ContDiff ℝ (xs.length : ℕ) f)
    (hne : (xs ++ [x]).toFinset.Nonempty := ⟨x, by simp⟩) :
    ∃ ξ ∈ Set.Ioo ((xs ++ [x]).toFinset.min' hne) ((xs ++ [x]).toFinset.max' hne),
      f x - (newtonInterpPoly f xs).eval x =
        (iteratedDeriv xs.length f ξ / (xs.length.factorial : ℝ)) *
          (xs.map (fun a ↦ x - a)).prod := by
  have hnd' : (xs ++ [x]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩
    rcases List.mem_singleton.mp hb with rfl
    exact hx (hab ▸ ha)
  have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
  have h2 : 2 ≤ (xs ++ [x]).length := by
    have hpos : 0 < xs.length := List.length_pos_iff.mpr hxs
    omega
  have hsub : (xs ++ [x]).length - 1 = xs.length := by omega
  have hf' : ContDiff ℝ ((xs ++ [x]).length - 1 : ℕ) f := by rwa [hsub]
  obtain ⟨ξ, hξ, hEq⟩ := exists_iteratedDeriv_eq_dividedDiff hnd' h2 hf' hne
  refine ⟨ξ, hξ, ?_⟩
  rw [sub_eval_newtonInterpPoly f hnd hx, hEq, hsub]

end GenocchiHermite

section Witnesses

/-- Concrete rational witness: the second divided difference of `t ^ 2 + 3 * t + 1` on
`[0, 1, 2]` equals its leading coefficient `1`. -/
private theorem dividedDiff_quadratic_witness :
    dividedDiff (fun t : ℚ ↦ t ^ 2 + 3 * t + 1) [0, 1, 2] = 1 := by
  rw [dividedDiff_cons_cons, dividedDiff_pair, dividedDiff_pair]
  norm_num

/-- Concrete rational witness for permutation symmetry and evaluation of `t ^ 3` on `[0, 1, 3]`
and `[3, 0, 1]`. -/
private theorem dividedDiff_perm_witness :
    dividedDiff (fun t : ℚ ↦ t ^ 3) [0, 1, 3] = dividedDiff (fun t : ℚ ↦ t ^ 3) [3, 0, 1] ∧
      dividedDiff (fun t : ℚ ↦ t ^ 3) [0, 1, 3] = 4 := by
  constructor <;>
    (simp only [dividedDiff_cons_cons, dividedDiff_singleton]; norm_num)

/-- Concrete rational witness: the Newton interpolating polynomial of `t ^ 2 + 1` at `[0, 1, 2]`
recovers `X ^ 2 + 1`. -/
private theorem newtonInterpPoly_quadratic_witness :
    newtonInterpPoly (fun t : ℚ ↦ t ^ 2 + 1) [0, 1, 2] = Polynomial.X ^ 2 + 1 := by
  have hnd : ([0, 1, 2] : List ℚ).Nodup := by decide
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).degree < ([0, 1, 2] : List ℚ).length := by
    have hd : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).degree = (2 : ℕ) := by
      compute_degree!
    rw [hd]
    norm_num
  have hfun : (fun t : ℚ ↦ t ^ 2 + 1) = (Polynomial.X ^ 2 + 1 : Polynomial ℚ).eval := by
    funext t
    simp
  rw [hfun]
  exact newtonInterpPoly_eval_eq_self (Polynomial.X ^ 2 + 1 : Polynomial ℚ) hnd hdeg

end Witnesses

end PaperLib.DiscreteCalculus
