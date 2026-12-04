module

public import PaperLib.Dynamics.PeriodicPts.SemigroupPreperiodic
public import PaperLib.NumberTheory.Height.PolyEval

import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Polynomial Dynamical Eigensystems and Kawaguchi Eigensystem Canonical Heights

This module develops finite-family polynomial word iterates (`Polynomial.wordIter`) and their bridge
to endomorphism word semigroups (`Dynamics.evalWord`, `Dynamics.semigroupOrbit`), degree sums
(`Polynomial.eigensystemDegSum`), and the Kawaguchi dynamical eigensystem canonical height
(`NumberField.eigensystemCanonicalHeight`) for a finite polynomial family $f : \iota \to K[X]$ over
a number field $K$ satisfying $\#\iota < \sum_{i \in \iota} \deg(f_i)$.

Using the uniform algebraic-extension Weil height distortion constant
`NumberField.polyHeightConst`, we construct the eigensystem averaging operator
`NumberField.eigensystemHeightOp`, prove geometric contraction of its iterates
`NumberField.eigensystemHeightApprox`, establish existence, uniform naive-height comparison,
nonnegativity, exact eigenfunction sum identity, word-sum height asymptotics, uniqueness, and the
complete Northcott characterization of vanishing via finiteness of the semigroup orbit over
arbitrary characteristic-zero extensions $L / K$, together with `Polynomial.eval` specializations
over $K$ and `[Nontrivial]` non-vacuity and hypothesis-sharpness witnesses over $\mathbb{Q}$.

## Main declarations

- `Polynomial.wordIter`, `Polynomial.wordIter_zero`, `Polynomial.wordIter_succ`,
  `Polynomial.wordIter_one`, `Polynomial.wordIter_snoc`,
  `Polynomial.aeval_wordIter_eq_evalWord_ofFn`, `Polynomial.eval_wordIter_eq_evalWord_ofFn`,
  `Polynomial.aeval_wordIter_mem_semigroupOrbit`, `Polynomial.semigroupOrbit_eq_iUnion_wordIter`,
  `Polynomial.sum_fin_succ_wordIter_aeval`, `Polynomial.sum_fin_succ_wordIter_aeval_snoc`:
  finite-family polynomial word iterates, semigroup orbit bridge, and word-sum splitting laws.
- `Polynomial.eigensystemDegSum`, `Polynomial.eigensystemDegSum_pos_of_card_lt`,
  `Polynomial.one_le_eigensystemDegSum_of_card_lt`,
  `Polynomial.two_le_eigensystemDegSum_of_card_lt`: total degree sum of a finite polynomial family.
- `NumberField.eigensystemHeightConst`, `NumberField.abs_sum_absLogHeight₁_aeval_sub_le`,
  `NumberField.eigensystemHeightOp`, `NumberField.eigensystemHeightOp_iterate_eq_sum`,
  `NumberField.eigensystemHeightApprox`, `NumberField.eigensystemCanonicalHeight`: uniform
  eigensystem distortion constant, averaging operator, approximants, and canonical height.
- `NumberField.abs_eigensystemHeightApprox_succ_sub_le`,
  `NumberField.cauchySeq_eigensystemHeightApprox`, `NumberField.tendsto_eigensystemHeightApprox`,
  `NumberField.abs_eigensystemCanonicalHeight_sub_absLogHeight₁_le`,
  `NumberField.eigensystemCanonicalHeight_nonneg`,
  `NumberField.sum_eigensystemCanonicalHeight_aeval`,
  `NumberField.sum_eigensystemCanonicalHeight_wordIter`,
  `NumberField.abs_sum_absLogHeight₁_wordIter_sub_le`,
  `NumberField.eq_eigensystemCanonicalHeight_of_sum_eq_and_bdd`: Kawaguchi eigensystem canonical
  height existence, uniform naive-height bound, eigenfunction sum identities, and uniqueness.
- `NumberField.eigensystemCanonicalHeight_eq_zero_iff`,
  `NumberField.eigensystemCanonicalHeight_pos_iff`,
  `NumberField.sum_eigensystemCanonicalHeight_eval`,
  `NumberField.sum_eigensystemCanonicalHeight_wordIter_eval`,
  `NumberField.abs_sum_absLogHeight₁_wordIter_eval_sub_le`,
  `NumberField.eigensystemCanonicalHeight_eq_zero_iff_eval`,
  `NumberField.eigensystemCanonicalHeight_pos_iff_eval`: semigroup-orbit finiteness
  characterization and `Polynomial.eval` specializations over $K$.
- `NumberField.tendsto_eigensystemHeightApprox_of_isAlgebraic`,
  `NumberField.exists_abs_eigensystemCanonicalHeight_sub_le`,
  `NumberField.sum_eigensystemCanonicalHeight_aeval_of_isAlgebraic`,
  `NumberField.eq_eigensystemCanonicalHeight_of_sum_eq_and_bdd_of_isAlgebraic`,
  `NumberField.eigensystemCanonicalHeight_eq_zero_iff_of_isAlgebraic`: Kawaguchi eigensystem
  canonical height over any characteristic-zero `ℚ`-algebraic base field `K` (including `ℚ̄`).
- `NumberField.pairEigensystemCanonicalHeight`,
  `NumberField.exists_abs_pairEigensystemCanonicalHeight_sub_le`,
  `NumberField.sum_pairEigensystemCanonicalHeight_aeval`,
  `NumberField.eq_pairEigensystemCanonicalHeight_of_sum_eq_and_bdd`,
  `NumberField.pairEigensystemCanonicalHeight_eq_zero_iff`: planar eigensystem canonical height on
  `L × L`.
- `NumberField.eigensystemCanonicalHeight_sq_witness`,
  `NumberField.eigensystemHeightApprox_shift_diverges`,
  `NumberField.not_exists_eigensystemCanonicalHeight_shift`: `[Nontrivial]` non-vacuity and
  sharpness witnesses on $\mathbb{Q}$ indexed by `Fin 2`.
-/

@[expose] public section

section PolynomialWordIter

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] {ι : Type*}

/-- The $n$-fold composite polynomial $f_{w(0)} \circ f_{w(1)} \circ \cdots \circ f_{w(n-1)} \in
R[X]$ associated to a word $w : \mathrm{Fin}\,n \to \iota$ in a family $f : \iota \to R[X]$, with
the empty word evaluating to $X$. -/
noncomputable def wordIter (f : ι → R[X]) : (n : ℕ) → (Fin n → ι) → R[X]
  | 0, _ => X
  | n + 1, w => (f (w 0)).comp (wordIter f n (Fin.tail w))

/-- Evaluating `Polynomial.wordIter` on the empty word yields $X$. -/
@[simp, grind =]
theorem wordIter_zero (f : ι → R[X]) (w : Fin 0 → ι) : wordIter f 0 w = X := rfl

/-- Recursive unfolding of `Polynomial.wordIter` at length $n + 1$. -/
@[simp, grind =]
theorem wordIter_succ (f : ι → R[X]) (n : ℕ) (w : Fin (n + 1) → ι) :
    wordIter f (n + 1) w = (f (w 0)).comp (wordIter f n (Fin.tail w)) := rfl

/-- Evaluating `Polynomial.wordIter` on a length-$1$ word $w : \mathrm{Fin}\,1 \to \iota$ yields
$f(w(0))$. -/
theorem wordIter_one (f : ι → R[X]) (w : Fin 1 → ι) : wordIter f 1 w = f (w 0) := by
  simp

/-- Evaluating `Polynomial.wordIter` on `Fin.cons i u` composes $f(i)$ on the left with
`wordIter f n u`. -/
theorem wordIter_cons (f : ι → R[X]) {n : ℕ} (i : ι) (u : Fin n → ι) :
    wordIter f (n + 1) (Fin.cons i u) = (f i).comp (wordIter f n u) := by
  simp

/-- Total degree sum $\sum_{i \in \iota} \mathrm{natDegree}(f_i)$ of a finitely indexed polynomial
family $f : \iota \to R[X]$. -/
def eigensystemDegSum [Fintype ι] (f : ι → R[X]) : ℕ :=
  ∑ i : ι, (f i).natDegree

/-- Definitional equality for `Polynomial.eigensystemDegSum`. -/
theorem eigensystemDegSum_def [Fintype ι] (f : ι → R[X]) :
    eigensystemDegSum f = ∑ i : ι, (f i).natDegree := rfl

/-- If $\#\iota < \sum_{i \in \iota} \mathrm{natDegree}(f_i)$, then the degree sum is strictly
positive. -/
theorem eigensystemDegSum_pos_of_card_lt [Fintype ι] {f : ι → R[X]}
    (hD : Fintype.card ι < eigensystemDegSum f) : 0 < eigensystemDegSum f :=
  Nat.zero_le (Fintype.card ι) |>.trans_lt hD

/-- If $\#\iota < \sum_{i \in \iota} \mathrm{natDegree}(f_i)$, then the degree sum is at least
$1$. -/
theorem one_le_eigensystemDegSum_of_card_lt [Fintype ι] {f : ι → R[X]}
    (hD : Fintype.card ι < eigensystemDegSum f) : 1 ≤ eigensystemDegSum f :=
  eigensystemDegSum_pos_of_card_lt hD

/-- Over a nonempty finite index type, $\#\iota < \sum_{i \in \iota} \mathrm{natDegree}(f_i)$
implies that the degree sum is at least $2$. -/
theorem two_le_eigensystemDegSum_of_card_lt [Fintype ι] [Nonempty ι] {f : ι → R[X]}
    (hD : Fintype.card ι < eigensystemDegSum f) : 2 ≤ eigensystemDegSum f := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  omega

/-- For a pair of polynomials indexed by `Fin 2`, `Polynomial.eigensystemDegSum` is the sum of the
two degrees. -/
theorem eigensystemDegSum_fin_two (f : Fin 2 → R[X]) :
    eigensystemDegSum f = (f 0).natDegree + (f 1).natDegree := by
  rw [eigensystemDegSum_def, Fin.sum_univ_two]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] {ι : Type*}

/-- Appending a letter $i$ to the right of a word $u : \mathrm{Fin}\,n \to \iota$ composes
`wordIter f n u` on the right with $f(i)$. -/
theorem wordIter_snoc (f : ι → R[X]) {n : ℕ} (u : Fin n → ι) (i : ι) :
    wordIter f (n + 1) (Fin.snoc u i) = (wordIter f n u).comp (f i) := by
  induction n with
  | zero =>
    rw [wordIter_succ, wordIter_zero, wordIter_zero, comp_X, X_comp]
    simp [Fin.snoc]
  | succ m ih =>
    have h0 : Fin.snoc (α := fun _ ↦ ι) u i 0 = u 0 := by simp
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ ι) u i) =
        Fin.snoc (α := fun _ ↦ ι) (Fin.tail u) i := by
      ext k
      simp only [Fin.tail]
      induction k using Fin.lastCases with
      | last =>
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
        rw [hlast, Fin.snoc_last, Fin.snoc_last]
      | cast j =>
        have hcast : j.castSucc.succ = j.succ.castSucc := (Fin.castSucc_succ j).symm
        rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
        rfl
    rw [wordIter_succ, h0, htail, ih (Fin.tail u), ← comp_assoc, wordIter_succ]

section Aeval

variable {S : Type*} [CommSemiring S] [Algebra R S]

/-- Evaluating `Polynomial.wordIter` at $x \in S$ via `Polynomial.aeval` on `Fin.snoc u i` applies
`wordIter f n u` to `aeval x (f i)`. -/
theorem aeval_wordIter_snoc (f : ι → R[X]) {n : ℕ} (u : Fin n → ι) (i : ι) (x : S) :
    aeval x (wordIter f (n + 1) (Fin.snoc u i)) = aeval (aeval x (f i)) (wordIter f n u) := by
  rw [wordIter_snoc, aeval_comp]

/-- Evaluating `Polynomial.wordIter f n w` via `Polynomial.aeval` agrees with `Dynamics.evalWord`
on the list `List.ofFn w`. -/
theorem aeval_wordIter_eq_evalWord_ofFn (f : ι → R[X]) (n : ℕ) (w : Fin n → ι) (x : S) :
    aeval x (wordIter f n w) =
      Dynamics.evalWord (fun i y ↦ aeval y (f i)) (List.ofFn w) x := by
  induction n with
  | zero =>
    rw [wordIter_zero, aeval_X, List.ofFn_zero, Dynamics.evalWord_nil_apply]
  | succ m ih =>
    rw [wordIter_succ, aeval_comp, ih (Fin.tail w), List.ofFn_succ, Dynamics.evalWord_cons_apply]
    rfl

/-- Every `Polynomial.aeval` value of `Polynomial.wordIter` lies in the semigroup orbit
`Dynamics.semigroupOrbit`. -/
theorem aeval_wordIter_mem_semigroupOrbit (f : ι → R[X]) (n : ℕ) (w : Fin n → ι) (x : S) :
    aeval x (wordIter f n w) ∈ Dynamics.semigroupOrbit (fun i y ↦ aeval y (f i)) x := by
  rw [aeval_wordIter_eq_evalWord_ofFn]
  exact Dynamics.evalWord_apply_mem_semigroupOrbit (fun i y ↦ aeval y (f i)) (List.ofFn w) x

/-- The semigroup orbit of $x \in S$ under the `Polynomial.aeval` action of $f : \iota \to R[X]$
equals the union over $n \in \mathbb{N}$ of the ranges of `Polynomial.wordIter f n`. -/
theorem semigroupOrbit_eq_iUnion_wordIter (f : ι → R[X]) (x : S) :
    Dynamics.semigroupOrbit (fun i y ↦ aeval y (f i)) x =
      ⋃ n : ℕ, Set.range (fun w : Fin n → ι ↦ aeval x (wordIter f n w)) := by
  ext y
  simp only [Dynamics.mem_semigroupOrbit_iff, Set.mem_iUnion, Set.mem_range]
  refine ⟨fun ⟨l, hl⟩ ↦ ⟨l.length, l.get, ?_⟩, fun ⟨n, w, hw⟩ ↦ ⟨List.ofFn w, ?_⟩⟩
  · rw [aeval_wordIter_eq_evalWord_ofFn, List.ofFn_get, hl]
  · rw [← aeval_wordIter_eq_evalWord_ofFn, hw]

/-- Outer-letter splitting of a sum over all length-$(n+1)$ words: summing over
$w : \mathrm{Fin}(n+1) \to \iota$ splits into the outermost generator $f(i)$ applied to
`wordIter f n u`. -/
theorem sum_fin_succ_wordIter_aeval {M : Type*} [AddCommMonoid M] [Fintype ι]
    (f : ι → R[X]) (n : ℕ) (x : S) (g : S → M) :
    ∑ w : Fin (n + 1) → ι, g (aeval x (wordIter f (n + 1) w)) =
      ∑ i : ι, ∑ u : Fin n → ι, g (aeval (aeval x (wordIter f n u)) (f i)) := by
  let e : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun w ↦ (w 0, Fin.tail w)
      left_inv := fun ⟨i, u⟩ ↦ by simp
      right_inv := fun w ↦ by simp }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, wordIter_cons, aeval_comp]

/-- Inner-letter splitting of a sum over all length-$(n+1)$ words: summing over
$w : \mathrm{Fin}(n+1) \to \iota$ splits into applying `wordIter f n u` to the innermost image
`aeval x (f i)`. -/
theorem sum_fin_succ_wordIter_aeval_snoc {M : Type*} [AddCommMonoid M] [Fintype ι]
    (f : ι → R[X]) (n : ℕ) (x : S) (g : S → M) :
    ∑ w : Fin (n + 1) → ι, g (aeval x (wordIter f (n + 1) w)) =
      ∑ i : ι, ∑ u : Fin n → ι, g (aeval (aeval x (f i)) (wordIter f n u)) := by
  let e : ι × (Fin n → ι) ≃ (Fin (n + 1) → ι) :=
    { toFun := fun p ↦ Fin.snoc p.2 p.1
      invFun := fun w ↦ (w (Fin.last n), Fin.init w)
      left_inv := fun ⟨i, u⟩ ↦ by
        simp only [Fin.snoc_last, Fin.init_snoc]
      right_inv := fun w ↦ Fin.snoc_init_self w }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, aeval_wordIter_snoc]

end Aeval

/-- Evaluating `Polynomial.wordIter f n w` via `Polynomial.eval` agrees with `Dynamics.evalWord` on
the list `List.ofFn w`. -/
theorem eval_wordIter_eq_evalWord_ofFn (f : ι → R[X]) (n : ℕ) (w : Fin n → ι) (x : R) :
    (wordIter f n w).eval x =
      Dynamics.evalWord (fun i y ↦ (f i).eval y) (List.ofFn w) x := by
  simpa [aeval_def, eval₂_eq_eval_map] using aeval_wordIter_eq_evalWord_ofFn (S := R) f n w x

/-- Every `Polynomial.eval` value of `Polynomial.wordIter` lies in the semigroup orbit
`Dynamics.semigroupOrbit`. -/
theorem eval_wordIter_mem_semigroupOrbit (f : ι → R[X]) (n : ℕ) (w : Fin n → ι) (x : R) :
    (wordIter f n w).eval x ∈ Dynamics.semigroupOrbit (fun i y ↦ (f i).eval y) x := by
  rw [eval_wordIter_eq_evalWord_ofFn]
  exact Dynamics.evalWord_apply_mem_semigroupOrbit (fun i y ↦ (f i).eval y) (List.ofFn w) x

/-- The semigroup orbit of $x \in R$ under the `Polynomial.eval` action of $f : \iota \to R[X]$
equals the union over $n \in \mathbb{N}$ of the ranges of `Polynomial.wordIter f n`. -/
theorem semigroupOrbit_eval_eq_iUnion_wordIter (f : ι → R[X]) (x : R) :
    Dynamics.semigroupOrbit (fun i y ↦ (f i).eval y) x =
      ⋃ n : ℕ, Set.range (fun w : Fin n → ι ↦ (wordIter f n w).eval x) := by
  simpa [aeval_def, eval₂_eq_eval_map] using semigroupOrbit_eq_iUnion_wordIter (S := R) f x

end CommSemiring

end Polynomial

end PolynomialWordIter

section EigensystemCanonicalHeight

namespace NumberField

open Filter Polynomial Topology

section Definitions

variable {ι : Type*} [Fintype ι]

section Const

variable {K : Type*} [Field K] [NumberField K]

/-- Uniform height distortion constant $\sum_{i \in \iota} C(f_i)$ for a finitely indexed
polynomial family $f : \iota \to K[X]$, built from `NumberField.polyHeightConst`. -/
noncomputable def eigensystemHeightConst (f : ι → K[X]) : ℝ :=
  ∑ i : ι, polyHeightConst (f i)

/-- Definitional equality for `NumberField.eigensystemHeightConst`. -/
theorem eigensystemHeightConst_def (f : ι → K[X]) :
    eigensystemHeightConst f = ∑ i : ι, polyHeightConst (f i) := rfl

/-- `NumberField.eigensystemHeightConst f` is nonnegative for every finite polynomial family. -/
theorem eigensystemHeightConst_nonneg (f : ι → K[X]) : 0 ≤ eigensystemHeightConst f :=
  Finset.sum_nonneg fun i _ ↦ (polyHeightConst_pos (f i)).le

/-- `NumberField.eigensystemHeightConst f` is strictly positive whenever the index type is
nonempty. -/
theorem eigensystemHeightConst_pos [Nonempty ι] (f : ι → K[X]) : 0 < eigensystemHeightConst f :=
  Finset.sum_pos (fun i _ ↦ polyHeightConst_pos (f i)) Finset.univ_nonempty

end Const

section OpAndApprox

variable {K : Type*} [Field K]

/-- One-step Kawaguchi eigensystem averaging operator
$(T_f h)(x) = \bigl(\sum_{i \in \iota} h(f_i(x))\bigr) / \sum_{i \in \iota} \mathrm{natDegree}(f_i)$
acting on real-valued functions on an arbitrary $K$-algebra $L$. -/
noncomputable def eigensystemHeightOp {L : Type*} [CommSemiring L] [Algebra K L]
    (f : ι → K[X]) (h : L → ℝ) (x : L) : ℝ :=
  (∑ i : ι, h (Polynomial.aeval x (f i))) / (Polynomial.eigensystemDegSum f : ℝ)

/-- Definitional equality for `NumberField.eigensystemHeightOp`. -/
theorem eigensystemHeightOp_def {L : Type*} [CommSemiring L] [Algebra K L]
    (f : ι → K[X]) (h : L → ℝ) (x : L) :
    eigensystemHeightOp f h x =
      (∑ i : ι, h (Polynomial.aeval x (f i))) / (Polynomial.eigensystemDegSum f : ℝ) := rfl

/-- The $n$-fold iterate of `NumberField.eigensystemHeightOp` averages $h$ over all
length-$n$ word iterates `Polynomial.wordIter f n w`, divided by
$(\sum_{i \in \iota} \mathrm{natDegree}(f_i))^n$. -/
theorem eigensystemHeightOp_iterate_eq_sum {L : Type*} [CommSemiring L] [Algebra K L]
    (f : ι → K[X]) (n : ℕ) (h : L → ℝ) (x : L) :
    (eigensystemHeightOp f)^[n] h x =
      (∑ w : Fin n → ι, h (Polynomial.aeval x (Polynomial.wordIter f n w))) /
        (Polynomial.eigensystemDegSum f : ℝ) ^ n := by
  induction n generalizing x with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', eigensystemHeightOp_def]
    simp_rw [ih]
    rw [← Finset.sum_div, div_div, ← pow_succ, ← Polynomial.sum_fin_succ_wordIter_aeval_snoc]

section FieldL

variable {L : Type*} [Field L] [CharZero L] [Algebra K L]

/-- The $n$-th approximant $T_f^{[n]} h(x)$ to the Kawaguchi eigensystem canonical height of
$x \in L$, starting from the absolute logarithmic Weil height `NumberField.absLogHeight₁`. -/
noncomputable def eigensystemHeightApprox (f : ι → K[X]) (n : ℕ) (x : L) : ℝ :=
  (eigensystemHeightOp f)^[n] absLogHeight₁ x

/-- Definitional equality for `NumberField.eigensystemHeightApprox`. -/
theorem eigensystemHeightApprox_def (f : ι → K[X]) (n : ℕ) (x : L) :
    eigensystemHeightApprox f n x = (eigensystemHeightOp f)^[n] absLogHeight₁ x := rfl

/-- At step $0$, `NumberField.eigensystemHeightApprox` equals the naive absolute logarithmic Weil
height `NumberField.absLogHeight₁`. -/
@[simp, grind =]
theorem eigensystemHeightApprox_zero (f : ι → K[X]) (x : L) :
    eigensystemHeightApprox f 0 x = absLogHeight₁ x := rfl

/-- Recursive relation for `NumberField.eigensystemHeightApprox` at step $n + 1$. -/
theorem eigensystemHeightApprox_succ (f : ι → K[X]) (n : ℕ) (x : L) :
    eigensystemHeightApprox f (n + 1) x =
      (∑ i : ι, eigensystemHeightApprox f n (Polynomial.aeval x (f i))) /
        (Polynomial.eigensystemDegSum f : ℝ) := by
  rw [eigensystemHeightApprox_def, Function.iterate_succ_apply', eigensystemHeightOp_def]
  rfl

/-- Explicit word-sum formula for `NumberField.eigensystemHeightApprox` at step $n$. -/
theorem eigensystemHeightApprox_eq_sum_div (f : ι → K[X]) (n : ℕ) (x : L) :
    eigensystemHeightApprox f n x =
      (∑ w : Fin n → ι, absLogHeight₁ (Polynomial.aeval x (Polynomial.wordIter f n w))) /
        (Polynomial.eigensystemDegSum f : ℝ) ^ n :=
  eigensystemHeightOp_iterate_eq_sum f n absLogHeight₁ x

/-- Every approximant `NumberField.eigensystemHeightApprox` is nonnegative. -/
theorem eigensystemHeightApprox_nonneg (f : ι → K[X]) (n : ℕ) (x : L) :
    0 ≤ eigensystemHeightApprox f n x := by
  rw [eigensystemHeightApprox_eq_sum_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ zero_le_absLogHeight₁ _)
    (pow_nonneg (Nat.cast_nonneg _) n)

/-- The Kawaguchi dynamical eigensystem canonical height $\hat{h}_f(x) = \lim_{n \to \infty}
T_f^{[n]} h(x)$ of $x \in L$ attached to a finite polynomial family $f : \iota \to K[X]$. -/
noncomputable def eigensystemCanonicalHeight (f : ι → K[X]) (x : L) : ℝ :=
  limUnder atTop (fun n ↦ eigensystemHeightApprox f n x)

/-- Definitional equality for `NumberField.eigensystemCanonicalHeight`. -/
theorem eigensystemCanonicalHeight_def (f : ι → K[X]) (x : L) :
    eigensystemCanonicalHeight f x = limUnder atTop (fun n ↦ eigensystemHeightApprox f n x) := rfl

/-- Planar Kawaguchi eigensystem canonical height `(x, y) ↦ ĥ_f(x) + ĥ_g(y)` on `L × L`. -/
noncomputable def pairEigensystemCanonicalHeight (f g : ι → K[X]) (p : L × L) : ℝ :=
  eigensystemCanonicalHeight f p.1 + eigensystemCanonicalHeight g p.2

/-- Definitional equality for `NumberField.pairEigensystemCanonicalHeight`. -/
theorem pairEigensystemCanonicalHeight_def (f g : ι → K[X]) (p : L × L) :
    pairEigensystemCanonicalHeight f g p =
      eigensystemCanonicalHeight f p.1 + eigensystemCanonicalHeight g p.2 := rfl

end FieldL

end OpAndApprox

end Definitions

section Theory

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι]
variable {L : Type*} [Field L] [CharZero L] [Algebra K L]

private lemma isAlgebraic_aeval_of_isAlgebraic (P : K[X]) {x : L} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (Polynomial.aeval x P) := by
  let E := IntermediateField.adjoin K ({x} : Set L)
  have hfdK : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (by rintro _ rfl; exact (IsAlgebraic.tower_top K hx).isIntegral)
  have hfdQ : FiniteDimensional ℚ E := Module.Finite.trans (R := ℚ) K E
  let y : E := ⟨x, IntermediateField.subset_adjoin K _ (Set.mem_singleton x)⟩
  have hmem : Polynomial.aeval x P = (Polynomial.aeval y P : E) := by
    have h := Polynomial.aeval_algHom_apply E.val y P
    simpa [y] using h
  rw [hmem]
  exact (Algebra.IsAlgebraic.isAlgebraic (Polynomial.aeval y P)).algHom
    (IsScalarTower.toAlgHom ℚ E L)

omit [NumberField K] [CharZero L] in
private lemma aeval_mem_adjoin_simple (P : K[X]) {x y : L}
    (hy : y ∈ IntermediateField.adjoin K ({x} : Set L)) :
    Polynomial.aeval y P ∈ IntermediateField.adjoin K ({x} : Set L) := by
  let E := IntermediateField.adjoin K ({x} : Set L)
  have h : Polynomial.aeval y P = (Polynomial.aeval (⟨y, hy⟩ : E) P : E) := by
    have h' := Polynomial.aeval_algHom_apply E.val ⟨y, hy⟩ P
    simpa using h'
  rw [h]
  exact (Polynomial.aeval (⟨y, hy⟩ : E) P).2

omit [NumberField K] [Fintype ι] [CharZero L] in
private lemma mem_adjoin_simple_of_mem_semigroupOrbit (f : ι → K[X]) {x z : L}
    (hz : z ∈ Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y (f i)) x) :
    z ∈ IntermediateField.adjoin K ({x} : Set L) := by
  rcases (Dynamics.mem_semigroupOrbit_iff.mp hz) with ⟨l, rfl⟩
  clear hz
  induction l with
  | nil =>
    rw [Dynamics.evalWord_nil_apply]
    exact IntermediateField.subset_adjoin K _ (Set.mem_singleton x)
  | cons i l ih =>
    rw [Dynamics.evalWord_cons_apply]
    exact aeval_mem_adjoin_simple (f i) ih

omit [NumberField K] in
private lemma degSum_pos_real {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) :
    (0 : ℝ) < (Polynomial.eigensystemDegSum f : ℝ) :=
  Nat.cast_pos.mpr (Polynomial.eigensystemDegSum_pos_of_card_lt hD)

omit [NumberField K] in
private lemma card_div_degSum_lt_one {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) :
    (Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ) < 1 :=
  (div_lt_one (degSum_pos_real hD)).mpr (Nat.cast_lt.mpr hD)

/-- Fundamental one-step distortion inequality: summing the absolute logarithmic Weil heights of
$f_i(x)$ over $i \in \iota$ differs from $\bigl(\sum_i \mathrm{natDegree}(f_i)\bigr) h(x)$ by at
most `NumberField.eigensystemHeightConst f` uniformly over all characteristic-zero extensions
$L / K$ and all $\mathbb{Q}$-algebraic $x \in L$. -/
theorem abs_sum_absLogHeight₁_aeval_sub_le (f : ι → K[X]) {x : L} (hx : IsAlgebraic ℚ x) :
    |∑ i : ι, absLogHeight₁ (Polynomial.aeval x (f i)) -
        (Polynomial.eigensystemDegSum f : ℝ) * absLogHeight₁ x| ≤
      eigensystemHeightConst f := by
  rw [Polynomial.eigensystemDegSum_def, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    eigensystemHeightConst_def]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ abs_absLogHeight₁_aeval_sub_le (f i) hx)

/-- One-step difference bound $|T_f h(x) - h(x)| \le C_f / D_f$ for a polynomial eigensystem with
$\#\iota < D_f$. -/
theorem abs_eigensystemHeightApprox_one_sub_le {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    |eigensystemHeightApprox f 1 x - absLogHeight₁ x| ≤
      eigensystemHeightConst f / (Polynomial.eigensystemDegSum f : ℝ) := by
  have hDpos : (0 : ℝ) < (Polynomial.eigensystemDegSum f : ℝ) := degSum_pos_real hD
  rw [eigensystemHeightApprox_succ]
  simp only [eigensystemHeightApprox_zero]
  rw [show (∑ i : ι, absLogHeight₁ (Polynomial.aeval x (f i))) /
        (Polynomial.eigensystemDegSum f : ℝ) - absLogHeight₁ x =
      (∑ i : ι, absLogHeight₁ (Polynomial.aeval x (f i)) -
        (Polynomial.eigensystemDegSum f : ℝ) * absLogHeight₁ x) /
      (Polynomial.eigensystemDegSum f : ℝ) by
        rw [sub_div, mul_div_cancel_left₀ _ hDpos.ne'],
    abs_div, abs_of_pos hDpos]
  exact div_le_div_of_nonneg_right (abs_sum_absLogHeight₁_aeval_sub_le f hx) hDpos.le

/-- Geometric contraction bound for successive eigensystem height approximants:
$|T_f^{[n+1]} h(x) - T_f^{[n]} h(x)| \le (C_f / D_f) \cdot (\#\iota / D_f)^n$. -/
theorem abs_eigensystemHeightApprox_succ_sub_le {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (n : ℕ)
    {x : L} (hx : IsAlgebraic ℚ x) :
    |eigensystemHeightApprox f (n + 1) x - eigensystemHeightApprox f n x| ≤
      (eigensystemHeightConst f / (Polynomial.eigensystemDegSum f : ℝ)) *
        ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ n := by
  have hDpos : (0 : ℝ) < (Polynomial.eigensystemDegSum f : ℝ) := degSum_pos_real hD
  induction n generalizing x with
  | zero =>
    simpa only [eigensystemHeightApprox_zero, pow_zero, mul_one] using
      abs_eigensystemHeightApprox_one_sub_le hD hx
  | succ m ih =>
    rw [eigensystemHeightApprox_succ f (m + 1) x, eigensystemHeightApprox_succ f m x,
      ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hDpos]
    calc |∑ i : ι, (eigensystemHeightApprox f (m + 1) (Polynomial.aeval x (f i)) -
            eigensystemHeightApprox f m (Polynomial.aeval x (f i)))| /
            (Polynomial.eigensystemDegSum f : ℝ)
        ≤ (∑ i : ι, |eigensystemHeightApprox f (m + 1) (Polynomial.aeval x (f i)) -
            eigensystemHeightApprox f m (Polynomial.aeval x (f i))|) /
            (Polynomial.eigensystemDegSum f : ℝ) :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hDpos.le
      _ ≤ (∑ _ : ι, (eigensystemHeightConst f / (Polynomial.eigensystemDegSum f : ℝ)) *
            ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ m) /
            (Polynomial.eigensystemDegSum f : ℝ) :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum fun i _ ↦ ih (isAlgebraic_aeval_of_isAlgebraic (f i) hx))
            hDpos.le
      _ = (eigensystemHeightConst f / (Polynomial.eigensystemDegSum f : ℝ)) *
            ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ (m + 1) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
          ring

/-- When $\#\iota < \sum_i \mathrm{natDegree}(f_i)$, the sequence of eigensystem height approximants
$n \mapsto T_f^{[n]} h(x)$ is Cauchy for every $\mathbb{Q}$-algebraic $x \in L$. -/
theorem cauchySeq_eigensystemHeightApprox {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    CauchySeq (fun n ↦ eigensystemHeightApprox f n x) :=
  cauchySeq_of_le_geometric ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ))
    (eigensystemHeightConst f / (Polynomial.eigensystemDegSum f : ℝ))
    (card_div_degSum_lt_one hD) fun n ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact abs_eigensystemHeightApprox_succ_sub_le hD n hx

/-- When $\#\iota < \sum_i \mathrm{natDegree}(f_i)$, the sequence of eigensystem height approximants
$n \mapsto T_f^{[n]} h(x)$ converges to `NumberField.eigensystemCanonicalHeight f x`. -/
theorem tendsto_eigensystemHeightApprox {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    Tendsto (fun n ↦ eigensystemHeightApprox f n x) atTop
      (𝓝 (eigensystemCanonicalHeight f x)) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_eigensystemHeightApprox hD hx)
  rw [eigensystemCanonicalHeight_def, ha.limUnder_eq]
  exact ha

/-- Explicit geometric error bound between the $n$-th approximant and the Kawaguchi eigensystem
canonical height:
$|T_f^{[n]} h(x) - \hat{h}_f(x)| \le \frac{C_f}{D_f - \#\iota} \cdot (\#\iota / D_f)^n$. -/
theorem abs_eigensystemHeightApprox_sub_canonical_le {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (n : ℕ)
    {x : L} (hx : IsAlgebraic ℚ x) :
    |eigensystemHeightApprox f n x - eigensystemCanonicalHeight f x| ≤
      (eigensystemHeightConst f / ((Polynomial.eigensystemDegSum f : ℝ) - Fintype.card ι)) *
        ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ n := by
  have hDpos : (0 : ℝ) < (Polynomial.eigensystemDegSum f : ℝ) := degSum_pos_real hD
  have hsub : (0 : ℝ) < (Polynomial.eigensystemDegSum f : ℝ) - Fintype.card ι :=
    sub_pos.mpr (Nat.cast_lt.mpr hD)
  have hdist := dist_le_of_le_geometric_of_tendsto
    ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ))
    (eigensystemHeightConst f / (Polynomial.eigensystemDegSum f : ℝ))
    (card_div_degSum_lt_one hD)
    (fun m ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact abs_eigensystemHeightApprox_succ_sub_le hD m hx)
    (tendsto_eigensystemHeightApprox hD hx) n
  rw [Real.dist_eq] at hdist
  refine hdist.trans_eq ?_
  field_simp [hDpos.ne', hsub.ne']

/-- Uniform naive-height comparison for the Kawaguchi eigensystem canonical height:
$|\hat{h}_f(x) - h(x)| \le \frac{C_f}{D_f - \#\iota}$ uniformly over all characteristic-zero
extensions $L / K$ and all $\mathbb{Q}$-algebraic $x \in L$. -/
theorem abs_eigensystemCanonicalHeight_sub_absLogHeight₁_le {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    |eigensystemCanonicalHeight f x - absLogHeight₁ x| ≤
      eigensystemHeightConst f / ((Polynomial.eigensystemDegSum f : ℝ) - Fintype.card ι) := by
  have h0 := abs_eigensystemHeightApprox_sub_canonical_le hD 0 hx
  simpa only [eigensystemHeightApprox_zero, pow_zero, mul_one, abs_sub_comm] using h0

/-- The Kawaguchi eigensystem canonical height is nonnegative on every $\mathbb{Q}$-algebraic
element $x \in L$. -/
theorem eigensystemCanonicalHeight_nonneg {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    0 ≤ eigensystemCanonicalHeight f x :=
  ge_of_tendsto (tendsto_eigensystemHeightApprox hD hx)
    (Eventually.of_forall fun n ↦ eigensystemHeightApprox_nonneg f n x)

/-- Exact Kawaguchi eigenfunction sum identity:
$\sum_{i \in \iota} \hat{h}_f(f_i(x)) = \bigl(\sum_{i \in \iota} \mathrm{natDegree}(f_i)\bigr)
\hat{h}_f(x)$ for every $\mathbb{Q}$-algebraic $x \in L$. -/
theorem sum_eigensystemCanonicalHeight_aeval {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    ∑ i : ι, eigensystemCanonicalHeight f (Polynomial.aeval x (f i)) =
      (Polynomial.eigensystemDegSum f : ℝ) * eigensystemCanonicalHeight f x := by
  have hDpos : (0 : ℝ) < (Polynomial.eigensystemDegSum f : ℝ) := degSum_pos_real hD
  have hlim_sum_raw : Tendsto
      (fun n ↦ ∑ i : ι, eigensystemHeightApprox f n (Polynomial.aeval x (f i))) atTop
      (𝓝 (∑ i : ι, eigensystemCanonicalHeight f (Polynomial.aeval x (f i)))) := by
    have haux : ∀ s : Finset ι, Tendsto
        (fun n ↦ ∑ i ∈ s, eigensystemHeightApprox f n (Polynomial.aeval x (f i))) atTop
        (𝓝 (∑ i ∈ s, eigensystemCanonicalHeight f (Polynomial.aeval x (f i)))) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simpa [Finset.sum_insert ha] using
          (tendsto_eigensystemHeightApprox hD (isAlgebraic_aeval_of_isAlgebraic (f a) hx)).add ih
    exact haux Finset.univ
  have hlim_shift : Tendsto
      (fun n ↦ (∑ i : ι, eigensystemHeightApprox f n (Polynomial.aeval x (f i))) /
        (Polynomial.eigensystemDegSum f : ℝ)) atTop (𝓝 (eigensystemCanonicalHeight f x)) := by
    simpa only [eigensystemHeightApprox_succ] using
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_eigensystemHeightApprox hD hx)
  have heq := tendsto_nhds_unique (hlim_sum_raw.div_const _) hlim_shift
  rwa [div_eq_iff hDpos.ne', mul_comm] at heq

/-- Iterated $n$-step word sum identity for the Kawaguchi eigensystem canonical height:
$\sum_{w : \mathrm{Fin}\,n \to \iota} \hat{h}_f(w(x)) = D_f^n \hat{h}_f(x)$. -/
theorem sum_eigensystemCanonicalHeight_wordIter {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (n : ℕ)
    {x : L} (hx : IsAlgebraic ℚ x) :
    ∑ w : Fin n → ι, eigensystemCanonicalHeight f (Polynomial.aeval x (Polynomial.wordIter f n w)) =
      (Polynomial.eigensystemDegSum f : ℝ) ^ n * eigensystemCanonicalHeight f x := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [Polynomial.sum_fin_succ_wordIter_aeval_snoc]
    simp_rw [fun i : ι ↦ ih (isAlgebraic_aeval_of_isAlgebraic (f i) hx)]
    rw [← Finset.mul_sum, sum_eigensystemCanonicalHeight_aeval hD hx, pow_succ]
    ring

/-- Quantitative comparison between the sum of naive heights over all length-$n$ words and
$D_f^n \hat{h}_f(x)$, with error bounded by $(\#\iota)^n \cdot \frac{C_f}{D_f - \#\iota}$. -/
theorem abs_sum_absLogHeight₁_wordIter_sub_le {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (n : ℕ)
    {x : L} (hx : IsAlgebraic ℚ x) :
    |∑ w : Fin n → ι, absLogHeight₁ (Polynomial.aeval x (Polynomial.wordIter f n w)) -
        (Polynomial.eigensystemDegSum f : ℝ) ^ n * eigensystemCanonicalHeight f x| ≤
      (Fintype.card ι : ℝ) ^ n *
        (eigensystemHeightConst f / ((Polynomial.eigensystemDegSum f : ℝ) - Fintype.card ι)) := by
  rw [← sum_eigensystemCanonicalHeight_wordIter hD n hx, ← Finset.sum_sub_distrib]
  calc |∑ w : Fin n → ι,
          (absLogHeight₁ (Polynomial.aeval x (Polynomial.wordIter f n w)) -
            eigensystemCanonicalHeight f (Polynomial.aeval x (Polynomial.wordIter f n w)))|
      ≤ ∑ w : Fin n → ι,
          |absLogHeight₁ (Polynomial.aeval x (Polynomial.wordIter f n w)) -
            eigensystemCanonicalHeight f (Polynomial.aeval x (Polynomial.wordIter f n w))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n → ι,
          eigensystemHeightConst f / ((Polynomial.eigensystemDegSum f : ℝ) - Fintype.card ι) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [abs_sub_comm]
        exact abs_eigensystemCanonicalHeight_sub_absLogHeight₁_le hD
          (isAlgebraic_aeval_of_isAlgebraic (Polynomial.wordIter f n w) hx)
    _ = (Fintype.card ι : ℝ) ^ n *
          (eigensystemHeightConst f / ((Polynomial.eigensystemDegSum f : ℝ) - Fintype.card ι)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow]

/-- Uniqueness of the Kawaguchi eigensystem canonical height: any function $H : L \to \mathbb{R}$
at uniformly bounded distance from `NumberField.absLogHeight₁` on $\mathbb{Q}$-algebraic elements
and satisfying $\sum_{i \in \iota} H(f_i(y)) = D_f H(y)$ coincides with
`NumberField.eigensystemCanonicalHeight f` on every $\mathbb{Q}$-algebraic $x \in L$. -/
theorem eq_eigensystemCanonicalHeight_of_sum_eq_and_bdd {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {H : L → ℝ}
    (hbdd : ∃ M : ℝ, ∀ y : L, IsAlgebraic ℚ y → |H y - absLogHeight₁ y| ≤ M)
    (hsum : ∀ y : L, IsAlgebraic ℚ y →
      ∑ i : ι, H (Polynomial.aeval y (f i)) = (Polynomial.eigensystemDegSum f : ℝ) * H y)
    {x : L} (hx : IsAlgebraic ℚ x) :
    H x = eigensystemCanonicalHeight f x := by
  obtain ⟨M, hM⟩ := hbdd
  have hDpos : (0 : ℝ) < (Polynomial.eigensystemDegSum f : ℝ) := degSum_pos_real hD
  have hstep : ∀ n : ℕ, ∀ y : L, IsAlgebraic ℚ y →
      |H y - eigensystemHeightApprox f n y| ≤
        M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ n := by
    intro n
    induction n with
    | zero =>
      intro y hy
      simpa only [eigensystemHeightApprox_zero, pow_zero, mul_one] using hM y hy
    | succ m ih =>
      intro y hy
      have hHy : H y = (∑ i : ι, H (Polynomial.aeval y (f i))) /
          (Polynomial.eigensystemDegSum f : ℝ) := by
        rw [hsum y hy, mul_div_cancel_left₀ _ hDpos.ne']
      rw [hHy, eigensystemHeightApprox_succ, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
        abs_of_pos hDpos]
      calc |∑ i : ι, (H (Polynomial.aeval y (f i)) -
              eigensystemHeightApprox f m (Polynomial.aeval y (f i)))| /
              (Polynomial.eigensystemDegSum f : ℝ)
          ≤ (∑ i : ι, |H (Polynomial.aeval y (f i)) -
              eigensystemHeightApprox f m (Polynomial.aeval y (f i))|) /
              (Polynomial.eigensystemDegSum f : ℝ) :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hDpos.le
        _ ≤ (∑ _ : ι, M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ m) /
              (Polynomial.eigensystemDegSum f : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun i _ ↦ ih _ (isAlgebraic_aeval_of_isAlgebraic (f i) hy))
              hDpos.le
        _ = M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ (m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]
            ring
  have hlim_lhs : Tendsto (fun n ↦ |H x - eigensystemHeightApprox f n x|) atTop
      (𝓝 |H x - eigensystemCanonicalHeight f x|) :=
    (tendsto_const_nhds.sub (tendsto_eigensystemHeightApprox hD hx)).abs
  have hlim_rhs : Tendsto
      (fun n ↦ M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ n)
      atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (Nat.cast_nonneg _) hDpos.le) (card_div_degSum_lt_one hD)
    simpa only [mul_zero] using hpow.const_mul M
  have hle : |H x - eigensystemCanonicalHeight f x| ≤ 0 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ hstep n x hx)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- **Northcott vanishing criterion for the Kawaguchi eigensystem canonical height**: for a finite
polynomial family $f : \iota \to K[X]$ with $\#\iota < \sum_i \mathrm{natDegree}(f_i)$ and a
$\mathbb{Q}$-algebraic element $x \in L$, we have $\hat{h}_f(x) = 0$ if and only if the semigroup
orbit of $x$ under $f$ is finite. -/
theorem eigensystemCanonicalHeight_eq_zero_iff {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    eigensystemCanonicalHeight f x = 0 ↔
      (Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y (f i)) x).Finite := by
  have hDpos : (0 : ℝ) < (Polynomial.eigensystemDegSum f : ℝ) := degSum_pos_real hD
  constructor
  · intro h0
    set B : ℝ :=
      eigensystemHeightConst f / ((Polynomial.eigensystemDegSum f : ℝ) - Fintype.card ι)
    let E := IntermediateField.adjoin K ({x} : Set L)
    have hfdK : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
      (by rintro _ rfl; exact (IsAlgebraic.tower_top K hx).isIntegral)
    have hfdQ : FiniteDimensional ℚ E := Module.Finite.trans (R := ℚ) K E
    refine (TauCeti.finite_setOf_absMulHeight₁_le (F := L)
      (Module.finrank ℚ E) (Real.exp B)).subset fun z hz ↦ ?_
    let e : E := ⟨z, mem_adjoin_simple_of_mem_semigroupOrbit f hz⟩
    have hz_alg : IsAlgebraic ℚ z :=
      (Algebra.IsAlgebraic.isAlgebraic e).algHom (IsScalarTower.toAlgHom ℚ E L)
    have hmin_eq : minpoly ℚ z = minpoly ℚ e :=
      minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ E L) (algebraMap E L).injective e
    have hdeg_le : (minpoly ℚ z).natDegree ≤ Module.finrank ℚ E := by
      rw [hmin_eq, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral e)]
      exact Submodule.finrank_le (IntermediateField.adjoin ℚ ({e} : Set E)).toSubmodule
    rw [Polynomial.semigroupOrbit_eq_iUnion_wordIter] at hz
    rcases Set.mem_iUnion.mp hz with ⟨n, w, rfl⟩
    have hsum0 : ∑ u : Fin n → ι,
        eigensystemCanonicalHeight f (Polynomial.aeval x (Polynomial.wordIter f n u)) = 0 := by
      rw [sum_eigensystemCanonicalHeight_wordIter hD n hx, h0, mul_zero]
    have hcan0 :
        eigensystemCanonicalHeight f (Polynomial.aeval x (Polynomial.wordIter f n w)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        eigensystemCanonicalHeight_nonneg hD
          (isAlgebraic_aeval_of_isAlgebraic (Polynomial.wordIter f n u) hx)).mp hsum0 w
        (Finset.mem_univ w)
    have hlog_le : absLogHeight₁ (Polynomial.aeval x (Polynomial.wordIter f n w)) ≤ B := by
      have hbd := abs_eigensystemCanonicalHeight_sub_absLogHeight₁_le hD hz_alg
      rw [hcan0, zero_sub, abs_neg, abs_of_nonneg (zero_le_absLogHeight₁ _)] at hbd
      exact hbd
    have hmul_le : absMulHeight₁ (Polynomial.aeval x (Polynomial.wordIter f n w)) ≤ Real.exp B := by
      rw [← Real.exp_log (zero_lt_one.trans_le (one_le_absMulHeight₁ _))]
      exact Real.exp_le_exp.mpr hlog_le
    exact ⟨hz_alg, hdeg_le, hmul_le⟩
  · intro hfin
    let M : ℝ := ∑ z ∈ hfin.toFinset, absLogHeight₁ z
    have hle_M : ∀ z ∈ Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y (f i)) x,
        absLogHeight₁ z ≤ M := fun z hz ↦
      Finset.single_le_sum (fun y _ ↦ zero_le_absLogHeight₁ y) (hfin.mem_toFinset.mpr hz)
    have happrox_le : ∀ n : ℕ,
        eigensystemHeightApprox f n x ≤
          M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ n := by
      intro n
      rw [eigensystemHeightApprox_eq_sum_div]
      calc (∑ w : Fin n → ι, absLogHeight₁ (Polynomial.aeval x (Polynomial.wordIter f n w))) /
              (Polynomial.eigensystemDegSum f : ℝ) ^ n
          ≤ (∑ _ : Fin n → ι, M) / (Polynomial.eigensystemDegSum f : ℝ) ^ n :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun w _ ↦
                hle_M _ (Polynomial.aeval_wordIter_mem_semigroupOrbit f n w x))
              (pow_nonneg hDpos.le n)
        _ = M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, div_pow]
            ring
    have hlim_rhs : Tendsto
        (fun n ↦ M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ n)
        atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (Nat.cast_nonneg _) hDpos.le) (card_div_degSum_lt_one hD)
      simpa only [mul_zero] using hpow.const_mul M
    have hle0 : eigensystemCanonicalHeight f x ≤ 0 :=
      le_of_tendsto_of_tendsto (tendsto_eigensystemHeightApprox hD hx) hlim_rhs
        (Eventually.of_forall happrox_le)
    exact le_antisymm hle0 (eigensystemCanonicalHeight_nonneg hD hx)

/-- Strict positivity criterion for the Kawaguchi eigensystem canonical height:
$0 < \hat{h}_f(x)$ if and only if the semigroup orbit of $x$ under $f$ is infinite. -/
theorem eigensystemCanonicalHeight_pos_iff {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    0 < eigensystemCanonicalHeight f x ↔
      (Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y (f i)) x).Infinite := by
  rw [lt_iff_le_and_ne, and_iff_right (eigensystemCanonicalHeight_nonneg hD hx), ne_comm,
    Ne, eigensystemCanonicalHeight_eq_zero_iff hD hx, Set.Infinite]

end Theory

section EvalSpecializations

variable {K : Type*} [Field K] [NumberField K]
variable {ι : Type*} [Fintype ι]

/-- Specialization of `NumberField.sum_eigensystemCanonicalHeight_aeval` to `Polynomial.eval`
over $K$. -/
theorem sum_eigensystemCanonicalHeight_eval {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (x : K) :
    ∑ i : ι, eigensystemCanonicalHeight f ((f i).eval x) =
      (Polynomial.eigensystemDegSum f : ℝ) * eigensystemCanonicalHeight f x := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    sum_eigensystemCanonicalHeight_aeval (L := K) hD (Algebra.IsAlgebraic.isAlgebraic x)

/-- Specialization of `NumberField.sum_eigensystemCanonicalHeight_wordIter` to `Polynomial.eval`
over $K$. -/
theorem sum_eigensystemCanonicalHeight_wordIter_eval {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (n : ℕ) (x : K) :
    ∑ w : Fin n → ι, eigensystemCanonicalHeight f ((Polynomial.wordIter f n w).eval x) =
      (Polynomial.eigensystemDegSum f : ℝ) ^ n * eigensystemCanonicalHeight f x := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    sum_eigensystemCanonicalHeight_wordIter (L := K) hD n (Algebra.IsAlgebraic.isAlgebraic x)

/-- Specialization of `NumberField.abs_sum_absLogHeight₁_wordIter_sub_le` to `Polynomial.eval`
over $K$. -/
theorem abs_sum_absLogHeight₁_wordIter_eval_sub_le {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (n : ℕ) (x : K) :
    |∑ w : Fin n → ι, absLogHeight₁ ((Polynomial.wordIter f n w).eval x) -
        (Polynomial.eigensystemDegSum f : ℝ) ^ n * eigensystemCanonicalHeight f x| ≤
      (Fintype.card ι : ℝ) ^ n *
        (eigensystemHeightConst f / ((Polynomial.eigensystemDegSum f : ℝ) - Fintype.card ι)) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    abs_sum_absLogHeight₁_wordIter_sub_le (L := K) hD n (Algebra.IsAlgebraic.isAlgebraic x)

/-- Specialization of `NumberField.eigensystemCanonicalHeight_eq_zero_iff` to `Polynomial.eval`
over $K$. -/
theorem eigensystemCanonicalHeight_eq_zero_iff_eval {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (x : K) :
    eigensystemCanonicalHeight f x = 0 ↔
      (Dynamics.semigroupOrbit (fun i y ↦ (f i).eval y) x).Finite := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    eigensystemCanonicalHeight_eq_zero_iff (L := K) hD (Algebra.IsAlgebraic.isAlgebraic x)

/-- Specialization of `NumberField.eigensystemCanonicalHeight_pos_iff` to `Polynomial.eval`
over $K$. -/
theorem eigensystemCanonicalHeight_pos_iff_eval {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (x : K) :
    0 < eigensystemCanonicalHeight f x ↔
      (Dynamics.semigroupOrbit (fun i y ↦ (f i).eval y) x).Infinite := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
    eigensystemCanonicalHeight_pos_iff (L := K) hD (Algebra.IsAlgebraic.isAlgebraic x)

end EvalSpecializations

section AlgebraicAndPlanar

section MapBridge

variable {E K L : Type*} [Field E] [Field K] [Algebra E K]
  [Field L] [CharZero L] [Algebra E L] [Algebra K L] [IsScalarTower E K L]
  {ι : Type*} [Fintype ι]

omit [Field L] [CharZero L] [Algebra E L] [Algebra K L] [IsScalarTower E K L] in
private lemma eigensystemDegSum_map_algebraMap (f₀ : ι → E[X]) :
    Polynomial.eigensystemDegSum (fun i ↦ (f₀ i).map (algebraMap E K)) =
      Polynomial.eigensystemDegSum f₀ := by
  simp only [Polynomial.eigensystemDegSum_def,
    Polynomial.natDegree_map_eq_of_injective (algebraMap E K).injective]

omit [Field L] [CharZero L] [Algebra E L] [Algebra K L] [IsScalarTower E K L] [Fintype ι] in
private lemma wordIter_map_algebraMap (f₀ : ι → E[X]) (n : ℕ) (w : Fin n → ι) :
    Polynomial.wordIter (fun i ↦ (f₀ i).map (algebraMap E K)) n w =
      (Polynomial.wordIter f₀ n w).map (algebraMap E K) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Polynomial.wordIter_succ, Polynomial.wordIter_succ, ih, Polynomial.map_comp]

private lemma eigensystemHeightApprox_map_algebraMap (f₀ : ι → E[X]) (n : ℕ) (x : L) :
    eigensystemHeightApprox (fun i ↦ (f₀ i).map (algebraMap E K)) n x =
      eigensystemHeightApprox f₀ n x := by
  rw [eigensystemHeightApprox_eq_sum_div, eigensystemHeightApprox_eq_sum_div,
    eigensystemDegSum_map_algebraMap]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [wordIter_map_algebraMap, Polynomial.aeval_map_algebraMap]

private lemma eigensystemCanonicalHeight_map_algebraMap (f₀ : ι → E[X]) (x : L) :
    eigensystemCanonicalHeight (fun i ↦ (f₀ i).map (algebraMap E K)) x =
      eigensystemCanonicalHeight f₀ x := by
  simp_rw [eigensystemCanonicalHeight_def, eigensystemHeightApprox_map_algebraMap]

omit [CharZero L] [Fintype ι] in
private lemma semigroupOrbit_map_algebraMap (f₀ : ι → E[X]) (x : L) :
    Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y ((f₀ i).map (algebraMap E K))) x =
      Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y (f₀ i)) x := by
  ext y; simp only [Dynamics.mem_semigroupOrbit_iff, Polynomial.aeval_map_algebraMap]

end MapBridge

variable {K L : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Field L] [CharZero L] [Algebra K L] {ι : Type*} [Fintype ι]

omit [Field L] [CharZero L] [Algebra K L] [Fintype ι] in
private lemma exists_family_lift [Finite ι] (f : ι → K[X]) :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E) (f₀ : ι → E[X]),
      f = fun i ↦ (f₀ i).map (algebraMap E K) := by
  classical
  cases nonempty_fintype ι
  let S : Finset K := Finset.univ.biUnion fun i ↦ (f i).support.image (f i).coeff
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ (S : Set K)
  have hfd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun c _ ↦
    (Algebra.IsAlgebraic.isAlgebraic c).isIntegral
  have hnf : NumberField E := {}
  have hcoeff : ∀ (i : ι) (n : ℕ), (f i).coeff n ∈ E := fun i n ↦ by
    rcases eq_or_ne ((f i).coeff n) 0 with h0 | hne
    · rw [h0]; exact E.zero_mem
    · exact IntermediateField.subset_adjoin ℚ (S : Set K)
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image.mpr ⟨n, Polynomial.mem_support_iff.mpr hne, rfl⟩⟩))
  let f₀ : ι → E[X] := fun i ↦
    ∑ n ∈ (f i).support, Polynomial.monomial n ⟨(f i).coeff n, hcoeff i n⟩
  refine ⟨E, hnf, f₀, funext fun i ↦ ?_⟩
  rw [Polynomial.map_sum]
  exact ((Finset.sum_congr rfl fun n _ ↦ by simp).trans (f i).as_sum_support.symm).symm

private lemma isAlgebraic_aeval_base (P : K[X]) {x : L} (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (Polynomial.aeval x P) := by
  have : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq fun q ↦ (map_ratCast (algebraMap K L) q).symm
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ K L)
      (Algebra.IsAlgebraic.isAlgebraic a)).mul (hx.pow n)

/-- Convergence of normalized eigensystem height approximants over any characteristic-zero
`ℚ`-algebraic field `K` (including `AlgebraicClosure ℚ`). -/
theorem tendsto_eigensystemHeightApprox_of_isAlgebraic {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    Tendsto (fun n ↦ eigensystemHeightApprox f n x) atTop (𝓝 (eigensystemCanonicalHeight f x)) := by
  obtain ⟨E, _, f₀, rfl⟩ := exists_family_lift f
  rw [eigensystemDegSum_map_algebraMap] at hD
  simp_rw [eigensystemHeightApprox_map_algebraMap, eigensystemCanonicalHeight_map_algebraMap]
  exact tendsto_eigensystemHeightApprox hD hx

/-- Uniform naive-height comparison for `eigensystemCanonicalHeight` over any characteristic-zero
`ℚ`-algebraic field `K`. -/
theorem exists_abs_eigensystemCanonicalHeight_sub_le {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : L}, IsAlgebraic ℚ x →
      |eigensystemCanonicalHeight f x - absLogHeight₁ x| ≤ C := by
  obtain ⟨E, _, f₀, rfl⟩ := exists_family_lift f
  rw [eigensystemDegSum_map_algebraMap] at hD
  have hsub : (0 : ℝ) ≤ (Polynomial.eigensystemDegSum f₀ : ℝ) - Fintype.card ι :=
    sub_nonneg.mpr (Nat.cast_le.mpr hD.le)
  refine ⟨eigensystemHeightConst f₀ / ((Polynomial.eigensystemDegSum f₀ : ℝ) - Fintype.card ι),
    div_nonneg (eigensystemHeightConst_nonneg f₀) hsub, fun {x} hx ↦ ?_⟩
  rw [eigensystemCanonicalHeight_map_algebraMap]
  exact abs_eigensystemCanonicalHeight_sub_absLogHeight₁_le hD hx

/-- Nonnegativity of `eigensystemCanonicalHeight` over any `ℚ`-algebraic field `K`. -/
theorem eigensystemCanonicalHeight_nonneg_of_isAlgebraic {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    0 ≤ eigensystemCanonicalHeight f x := by
  obtain ⟨E, _, f₀, rfl⟩ := exists_family_lift f
  rw [eigensystemDegSum_map_algebraMap] at hD
  rw [eigensystemCanonicalHeight_map_algebraMap]
  exact eigensystemCanonicalHeight_nonneg hD hx

/-- Eigenfunction sum identity for `eigensystemCanonicalHeight` over any `ℚ`-algebraic field `K`. -/
theorem sum_eigensystemCanonicalHeight_aeval_of_isAlgebraic {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    ∑ i : ι, eigensystemCanonicalHeight f (Polynomial.aeval x (f i)) =
      (Polynomial.eigensystemDegSum f : ℝ) * eigensystemCanonicalHeight f x := by
  obtain ⟨E, _, f₀, rfl⟩ := exists_family_lift f
  rw [eigensystemDegSum_map_algebraMap] at hD
  simp_rw [eigensystemCanonicalHeight_map_algebraMap, Polynomial.aeval_map_algebraMap,
    eigensystemDegSum_map_algebraMap]
  exact sum_eigensystemCanonicalHeight_aeval hD hx

/-- Iterated word-sum identity for `eigensystemCanonicalHeight` over any `ℚ`-algebraic field `K`. -/
theorem sum_eigensystemCanonicalHeight_wordIter_of_isAlgebraic {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) (n : ℕ)
    {x : L} (hx : IsAlgebraic ℚ x) :
    ∑ w : Fin n → ι, eigensystemCanonicalHeight f (Polynomial.aeval x (Polynomial.wordIter f n w)) =
      (Polynomial.eigensystemDegSum f : ℝ) ^ n * eigensystemCanonicalHeight f x := by
  obtain ⟨E, _, f₀, rfl⟩ := exists_family_lift f
  rw [eigensystemDegSum_map_algebraMap] at hD
  simp_rw [eigensystemCanonicalHeight_map_algebraMap, wordIter_map_algebraMap,
    Polynomial.aeval_map_algebraMap, eigensystemDegSum_map_algebraMap]
  exact sum_eigensystemCanonicalHeight_wordIter hD n hx

/-- Uniqueness of `eigensystemCanonicalHeight` over any characteristic-zero `ℚ`-algebraic field
`K`. -/
theorem eq_eigensystemCanonicalHeight_of_sum_eq_and_bdd_of_isAlgebraic {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {H : L → ℝ}
    (hbdd : ∃ M : ℝ, ∀ y : L, IsAlgebraic ℚ y → |H y - absLogHeight₁ y| ≤ M)
    (hsum : ∀ y : L, IsAlgebraic ℚ y →
      ∑ i : ι, H (Polynomial.aeval y (f i)) = (Polynomial.eigensystemDegSum f : ℝ) * H y)
    {x : L} (hx : IsAlgebraic ℚ x) :
    H x = eigensystemCanonicalHeight f x := by
  obtain ⟨E, _, f₀, rfl⟩ := exists_family_lift f
  rw [eigensystemDegSum_map_algebraMap] at hD hsum
  simp_rw [Polynomial.aeval_map_algebraMap] at hsum
  rw [eigensystemCanonicalHeight_map_algebraMap]
  exact eq_eigensystemCanonicalHeight_of_sum_eq_and_bdd hD hbdd hsum hx

/-- Northcott vanishing criterion for `eigensystemCanonicalHeight` over any characteristic-zero
`ℚ`-algebraic field `K`. -/
theorem eigensystemCanonicalHeight_eq_zero_iff_of_isAlgebraic {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    eigensystemCanonicalHeight f x = 0 ↔
      (Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y (f i)) x).Finite := by
  obtain ⟨E, _, f₀, rfl⟩ := exists_family_lift f
  rw [eigensystemDegSum_map_algebraMap] at hD
  rw [eigensystemCanonicalHeight_map_algebraMap, semigroupOrbit_map_algebraMap]
  exact eigensystemCanonicalHeight_eq_zero_iff hD hx

/-- Strict positivity criterion for `eigensystemCanonicalHeight` over any characteristic-zero
`ℚ`-algebraic field `K`. -/
theorem eigensystemCanonicalHeight_pos_iff_of_isAlgebraic {f : ι → K[X]}
    (hD : Fintype.card ι < Polynomial.eigensystemDegSum f) {x : L} (hx : IsAlgebraic ℚ x) :
    0 < eigensystemCanonicalHeight f x ↔
      (Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y (f i)) x).Infinite := by
  rw [lt_iff_le_and_ne, and_iff_right (eigensystemCanonicalHeight_nonneg_of_isAlgebraic hD hx),
    ne_comm, Ne, eigensystemCanonicalHeight_eq_zero_iff_of_isAlgebraic hD hx, Set.Infinite]

/-- Uniform naive-height comparison for `pairEigensystemCanonicalHeight` on `L × L`. -/
theorem exists_abs_pairEigensystemCanonicalHeight_sub_le {f g : ι → K[X]}
    (hDf : Fintype.card ι < Polynomial.eigensystemDegSum f)
    (hDg : Fintype.card ι < Polynomial.eigensystemDegSum g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : L × L}, IsAlgebraic ℚ p.1 → IsAlgebraic ℚ p.2 →
      |pairEigensystemCanonicalHeight f g p - (absLogHeight₁ p.1 + absLogHeight₁ p.2)| ≤ C := by
  obtain ⟨Cf, hCf0, hCf⟩ := exists_abs_eigensystemCanonicalHeight_sub_le (L := L) hDf
  obtain ⟨Cg, hCg0, hCg⟩ := exists_abs_eigensystemCanonicalHeight_sub_le (L := L) hDg
  refine ⟨Cf + Cg, add_nonneg hCf0 hCg0, fun {p} hp1 hp2 ↦ ?_⟩
  rw [pairEigensystemCanonicalHeight_def]
  calc |eigensystemCanonicalHeight f p.1 + eigensystemCanonicalHeight g p.2 -
          (absLogHeight₁ p.1 + absLogHeight₁ p.2)|
      = |(eigensystemCanonicalHeight f p.1 - absLogHeight₁ p.1) +
          (eigensystemCanonicalHeight g p.2 - absLogHeight₁ p.2)| := by ring_nf
    _ ≤ |eigensystemCanonicalHeight f p.1 - absLogHeight₁ p.1| +
          |eigensystemCanonicalHeight g p.2 - absLogHeight₁ p.2| := abs_add_le _ _
    _ ≤ Cf + Cg := add_le_add (hCf hp1) (hCg hp2)

/-- Nonnegativity of `pairEigensystemCanonicalHeight` on `L × L`. -/
theorem pairEigensystemCanonicalHeight_nonneg {f g : ι → K[X]}
    (hDf : Fintype.card ι < Polynomial.eigensystemDegSum f)
    (hDg : Fintype.card ι < Polynomial.eigensystemDegSum g)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    0 ≤ pairEigensystemCanonicalHeight f g p :=
  add_nonneg (eigensystemCanonicalHeight_nonneg_of_isAlgebraic hDf hp1)
    (eigensystemCanonicalHeight_nonneg_of_isAlgebraic hDg hp2)

/-- General planar sum identity for `pairEigensystemCanonicalHeight` on `L × L` without assuming
equal coordinate degree sums. -/
theorem sum_pairEigensystemCanonicalHeight_aeval_eq_add {f g : ι → K[X]}
    (hDf : Fintype.card ι < Polynomial.eigensystemDegSum f)
    (hDg : Fintype.card ι < Polynomial.eigensystemDegSum g)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    ∑ i : ι, pairEigensystemCanonicalHeight f g
        (Polynomial.aeval p.1 (f i), Polynomial.aeval p.2 (g i)) =
      (Polynomial.eigensystemDegSum f : ℝ) * eigensystemCanonicalHeight f p.1 +
        (Polynomial.eigensystemDegSum g : ℝ) * eigensystemCanonicalHeight g p.2 := by
  simp_rw [pairEigensystemCanonicalHeight_def]
  rw [Finset.sum_add_distrib, sum_eigensystemCanonicalHeight_aeval_of_isAlgebraic hDf hp1,
    sum_eigensystemCanonicalHeight_aeval_of_isAlgebraic hDg hp2]

/-- Planar eigenfunction sum identity for `pairEigensystemCanonicalHeight` when `f` and `g` have
matching degree sums. -/
theorem sum_pairEigensystemCanonicalHeight_aeval {f g : ι → K[X]}
    (hDf : Fintype.card ι < Polynomial.eigensystemDegSum f)
    (hdegEq : Polynomial.eigensystemDegSum f = Polynomial.eigensystemDegSum g)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    ∑ i : ι, pairEigensystemCanonicalHeight f g
        (Polynomial.aeval p.1 (f i), Polynomial.aeval p.2 (g i)) =
      (Polynomial.eigensystemDegSum f : ℝ) * pairEigensystemCanonicalHeight f g p := by
  have hDg : Fintype.card ι < Polynomial.eigensystemDegSum g := hdegEq ▸ hDf
  rw [sum_pairEigensystemCanonicalHeight_aeval_eq_add hDf hDg hp1 hp2,
    pairEigensystemCanonicalHeight_def, ← hdegEq]; ring

/-- Uniqueness of the planar Kawaguchi eigensystem canonical height `pairEigensystemCanonicalHeight`
on `L × L` for families with matching coordinate degree sums. -/
theorem eq_pairEigensystemCanonicalHeight_of_sum_eq_and_bdd {f g : ι → K[X]}
    (hDf : Fintype.card ι < Polynomial.eigensystemDegSum f)
    (hdegEq : Polynomial.eigensystemDegSum f = Polynomial.eigensystemDegSum g)
    {H : L × L → ℝ}
    (hbdd : ∃ M : ℝ, ∀ q : L × L, IsAlgebraic ℚ q.1 → IsAlgebraic ℚ q.2 →
      |H q - (absLogHeight₁ q.1 + absLogHeight₁ q.2)| ≤ M)
    (hsum : ∀ q : L × L, IsAlgebraic ℚ q.1 → IsAlgebraic ℚ q.2 →
      ∑ i : ι, H (Polynomial.aeval q.1 (f i), Polynomial.aeval q.2 (g i)) =
        (Polynomial.eigensystemDegSum f : ℝ) * H q)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    H p = pairEigensystemCanonicalHeight f g p := by
  obtain ⟨M, hM⟩ := hbdd
  have hDg : Fintype.card ι < Polynomial.eigensystemDegSum g := hdegEq ▸ hDf
  have hDpos : (0 : ℝ) < (Polynomial.eigensystemDegSum f : ℝ) :=
    Nat.cast_pos.mpr (Polynomial.eigensystemDegSum_pos_of_card_lt hDf)
  have hr_lt : (Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ) < 1 :=
    (div_lt_one hDpos).mpr (Nat.cast_lt.mpr hDf)
  have hstep : ∀ (n : ℕ) (q : L × L), IsAlgebraic ℚ q.1 → IsAlgebraic ℚ q.2 →
      |H q - (eigensystemHeightApprox f n q.1 + eigensystemHeightApprox g n q.2)| ≤
        M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ n := fun n ↦ by
    induction n with
    | zero => intro q hq1 hq2; simpa using hM q hq1 hq2
    | succ m ih =>
      intro q hq1 hq2
      have hHq : H q = (∑ i : ι, H (Polynomial.aeval q.1 (f i), Polynomial.aeval q.2 (g i))) /
          (Polynomial.eigensystemDegSum f : ℝ) := by
        rw [hsum q hq1 hq2, mul_div_cancel_left₀ _ hDpos.ne']
      rw [hHq, eigensystemHeightApprox_succ, eigensystemHeightApprox_succ, ← hdegEq, ← add_div,
        ← Finset.sum_add_distrib, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hDpos]
      calc |∑ i : ι, (H (Polynomial.aeval q.1 (f i), Polynomial.aeval q.2 (g i)) -
              (eigensystemHeightApprox f m (Polynomial.aeval q.1 (f i)) +
                eigensystemHeightApprox g m (Polynomial.aeval q.2 (g i))))| /
              (Polynomial.eigensystemDegSum f : ℝ)
          ≤ (∑ _ : ι, M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ m) /
              (Polynomial.eigensystemDegSum f : ℝ) := by
            refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hDpos.le
            exact Finset.sum_le_sum fun i _ ↦
              ih _ (isAlgebraic_aeval_base (f i) hq1) (isAlgebraic_aeval_base (g i) hq2)
        _ = M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ (m + 1) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ]; ring
  have hlim_lhs : Tendsto
      (fun n ↦ |H p - (eigensystemHeightApprox f n p.1 + eigensystemHeightApprox g n p.2)|) atTop
      (𝓝 |H p - pairEigensystemCanonicalHeight f g p|) := by
    rw [pairEigensystemCanonicalHeight_def]
    exact (tendsto_const_nhds.sub ((tendsto_eigensystemHeightApprox_of_isAlgebraic hDf hp1).add
      (tendsto_eigensystemHeightApprox_of_isAlgebraic hDg hp2))).abs
  have hlim_rhs : Tendsto
      (fun n ↦ M * ((Fintype.card ι : ℝ) / (Polynomial.eigensystemDegSum f : ℝ)) ^ n)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg (Nat.cast_nonneg _) hDpos.le) hr_lt).const_mul M
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n ↦ hstep n p hp1 hp2)))

/-- Northcott vanishing characterization for `pairEigensystemCanonicalHeight` on `L × L`. -/
theorem pairEigensystemCanonicalHeight_eq_zero_iff {f g : ι → K[X]}
    (hDf : Fintype.card ι < Polynomial.eigensystemDegSum f)
    (hDg : Fintype.card ι < Polynomial.eigensystemDegSum g)
    {p : L × L} (hp1 : IsAlgebraic ℚ p.1) (hp2 : IsAlgebraic ℚ p.2) :
    pairEigensystemCanonicalHeight f g p = 0 ↔
      (Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y (f i)) p.1).Finite ∧
        (Dynamics.semigroupOrbit (fun i y ↦ Polynomial.aeval y (g i)) p.2).Finite := by
  rw [pairEigensystemCanonicalHeight_def,
    add_eq_zero_iff_of_nonneg (eigensystemCanonicalHeight_nonneg_of_isAlgebraic hDf hp1)
      (eigensystemCanonicalHeight_nonneg_of_isAlgebraic hDg hp2),
    eigensystemCanonicalHeight_eq_zero_iff_of_isAlgebraic hDf hp1,
    eigensystemCanonicalHeight_eq_zero_iff_of_isAlgebraic hDg hp2]

end AlgebraicAndPlanar

section Witnesses

private lemma eigensystemDegSum_sq_pair :
    Polynomial.eigensystemDegSum (![Polynomial.X ^ 2, Polynomial.X ^ 2] : Fin 2 → ℚ[X]) = 4 := by
  rw [Polynomial.eigensystemDegSum_fin_two]
  simp

private lemma eigensystemHeightApprox_sq_pair (n : ℕ) (x : ℚ) :
    eigensystemHeightApprox (![Polynomial.X ^ 2, Polynomial.X ^ 2] : Fin 2 → ℚ[X]) n x =
      absLogHeight₁ x := by
  induction n generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [eigensystemHeightApprox_succ, eigensystemDegSum_sq_pair, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_pow, Polynomial.aeval_X, ih, absLogHeight₁_pow]
    push_cast; ring

/-- Concrete `[Nontrivial]` non-vacuity witness over $\mathbb{Q}$ indexed by `Fin 2`: for the
squaring pair $f = (X^2, X^2)$ of total degree sum $4 > 2$, we have $\hat{h}_f(2) = \log 2 > 0$
(with infinite semigroup orbit) and $\hat{h}_f(1) = 0$ (with finite semigroup orbit). -/
theorem eigensystemCanonicalHeight_sq_witness :
    let f : Fin 2 → ℚ[X] := ![Polynomial.X ^ 2, Polynomial.X ^ 2]
    Fintype.card (Fin 2) < Polynomial.eigensystemDegSum f ∧
      eigensystemCanonicalHeight f (2 : ℚ) = Real.log 2 ∧
      0 < eigensystemCanonicalHeight f (2 : ℚ) ∧
      (Dynamics.semigroupOrbit (fun i y ↦ (f i).eval y) (2 : ℚ)).Infinite ∧
      eigensystemCanonicalHeight f (1 : ℚ) = 0 ∧
      (Dynamics.semigroupOrbit (fun i y ↦ (f i).eval y) (1 : ℚ)).Finite := by
  intro f
  have hD : Fintype.card (Fin 2) < Polynomial.eigensystemDegSum f := by
    rw [Fintype.card_fin, eigensystemDegSum_sq_pair]; norm_num
  have hcan (x : ℚ) : eigensystemCanonicalHeight f x = absLogHeight₁ x := by
    have hlim : Tendsto (fun n ↦ eigensystemHeightApprox f n x) atTop (𝓝 (absLogHeight₁ x)) := by
      have hfn : (fun n ↦ eigensystemHeightApprox f n x) = fun _ ↦ absLogHeight₁ x :=
        funext fun n ↦ eigensystemHeightApprox_sq_pair n x
      rw [hfn]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_eigensystemHeightApprox hD
      (Algebra.IsAlgebraic.isAlgebraic x)) hlim
  have h2 : eigensystemCanonicalHeight f (2 : ℚ) = Real.log 2 := by
    rw [hcan]; simpa using absLogHeight₁_natCast (F := ℚ) 2
  have h2pos : 0 < eigensystemCanonicalHeight f (2 : ℚ) := by
    rw [h2]; exact Real.log_pos one_lt_two
  have h1 : eigensystemCanonicalHeight f (1 : ℚ) = 0 := by rw [hcan, absLogHeight₁_one]
  exact ⟨hD, h2, h2pos, (eigensystemCanonicalHeight_pos_iff_eval hD (2 : ℚ)).mp h2pos,
    h1, (eigensystemCanonicalHeight_eq_zero_iff_eval hD (1 : ℚ)).mp h1⟩

private lemma eigensystemDegSum_shift_pair :
    Polynomial.eigensystemDegSum (![Polynomial.X + 1, Polynomial.X + 1] : Fin 2 → ℚ[X]) = 2 := by
  rw [Polynomial.eigensystemDegSum_fin_two]
  have hdeg : (Polynomial.X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hdeg]

private lemma eigensystemHeightApprox_shift_pair (n : ℕ) (x : ℚ) :
    eigensystemHeightApprox (![Polynomial.X + 1, Polynomial.X + 1] : Fin 2 → ℚ[X]) n x =
      absLogHeight₁ (x + n) := by
  induction n generalizing x with
  | zero => simp
  | succ m ih =>
    rw [eigensystemHeightApprox_succ, eigensystemDegSum_shift_pair, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, Polynomial.aeval_X, map_one, ih]
    rw [show (x + 1 + (m : ℚ)) = x + ((m + 1 : ℕ) : ℚ) by push_cast; ring]
    push_cast; ring

/-- Hypothesis-sharpness witness on $\mathbb{Q}$ indexed by `Fin 2`: when $g = (X + 1, X + 1)$
satisfies $\sum_i \mathrm{natDegree}(g_i) = 2 = \#\mathrm{Fin}\,2$ (violating $\#\iota < D_g$),
the approximants at $0 \in \mathbb{Q}$ satisfy $T_g^{[n]} h(0) = \log n$ and diverge to
$+\infty$. -/
theorem eigensystemHeightApprox_shift_diverges :
    let g : Fin 2 → ℚ[X] := ![Polynomial.X + 1, Polynomial.X + 1]
    Polynomial.eigensystemDegSum g = Fintype.card (Fin 2) ∧
      (∀ n : ℕ, eigensystemHeightApprox g n (0 : ℚ) = Real.log n) ∧
      Tendsto (fun n : ℕ ↦ eigensystemHeightApprox g n (0 : ℚ)) atTop atTop := by
  intro g
  have hval : ∀ n : ℕ, eigensystemHeightApprox g n (0 : ℚ) = Real.log n := fun n ↦ by
    rw [eigensystemHeightApprox_shift_pair, zero_add, absLogHeight₁_natCast n]
  refine ⟨by rw [eigensystemDegSum_shift_pair, Fintype.card_fin], hval, ?_⟩
  simp_rw [hval]
  exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Hypothesis-sharpness non-existence witness on $\mathbb{Q}$ indexed by `Fin 2`: for
$g = (X + 1, X + 1)$ (where $D_g = 2 = \#\mathrm{Fin}\,2$), no function $H : \mathbb{Q} \to
\mathbb{R}$ at bounded distance from `NumberField.absLogHeight₁` satisfies the eigensystem sum
identity $\sum_i H(g_i(y)) = D_g H(y)$. -/
theorem not_exists_eigensystemCanonicalHeight_shift :
    let g : Fin 2 → ℚ[X] := ![Polynomial.X + 1, Polynomial.X + 1]
    ¬ ∃ H : ℚ → ℝ,
        (∃ M : ℝ, ∀ y : ℚ, |H y - absLogHeight₁ y| ≤ M) ∧
        (∀ y : ℚ, ∑ i : Fin 2, H ((g i).eval y) =
          (Polynomial.eigensystemDegSum g : ℝ) * H y) := by
  intro g
  rintro ⟨H, ⟨M, hM⟩, hsum⟩
  have hstep (y : ℚ) : H (y + 1) = H y := by
    have hy := hsum y
    rw [eigensystemDegSum_shift_pair, Fin.sum_univ_two] at hy
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hy
    push_cast at hy; linarith
  have hconst (n : ℕ) : H (n : ℚ) = H 0 := by
    induction n with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, hstep, ih]
  have hlog_le (n : ℕ) : Real.log n ≤ H 0 + M := by
    have h1 := hM (n : ℚ)
    rw [hconst n, absLogHeight₁_natCast n] at h1
    linarith [(abs_le.mp h1).1]
  have hdiv : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hdiv (H 0 + M + 1)).exists
  linarith [hlog_le N]

end Witnesses

end NumberField

end EigensystemCanonicalHeight
