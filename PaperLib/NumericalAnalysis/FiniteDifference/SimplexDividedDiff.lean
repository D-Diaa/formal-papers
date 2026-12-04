module

public import PaperLib.NumericalAnalysis.FiniteDifference.DividedDifference
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Simplex Divided-Difference Identities and Vandermonde Determinant Ratios

This module develops simplex partial-sum node configurations, tuple-indexed mixed forward
differences via `TauCeti.fwdDiffList`, the Vandermonde / function-augmented determinant ratio
representation of Newton divided differences, and the Gilányi–Páles permutation-sum identity:

1. **Simplex partial-sum nodes (`simplexNodes`)**: for a base point `x : K` and an `n`-tuple of
   steps `h : Fin n → K`, the `(n + 1)`-node configuration
   `simplexNodes x h j = x + ∑ i < j, h i`. We establish its boundary evaluations at `0` and
   `Fin.last n`, step and shift recursions (`simplexNodes_succ`, `simplexNodes_comp_succ`,
   `simplexNodes_comp_castSucc`), constant-step evaluation (`simplexNodes_const`), and strict
   monotonicity for positive steps (`simplexNodes_strictMono`).
2. **Tuple-step mixed forward differences**: connecting `TauCeti.fwdDiffList (List.ofFn h) f` to
   permutation invariance (`fwdDiffList_ofFn_comp_perm`), single-step extraction along
   `Fin.succAbove` (`fwdDiff_fwdDiffList_ofFn_succAbove`), constant-step iteration
   (`fwdDiffList_ofFn_const`), and the alternating subset-sum formula
   (`fwdDiffList_ofFn_eq_sum_powerset`).
3. **Vandermonde determinant ratio (`vandermondeTranspose`, `vandermondeAugmented`)**: over a field
   `K`, the column-power Vandermonde matrix `vandermondeTranspose x` (`(i, j) ↦ x j ^ i`) and the
   function-augmented matrix `vandermondeAugmented x f` replacing the top-degree row `Fin.last n`
   by `j ↦ f (x j)`, together with determinant nonvanishing, strict positivity for strictly
   increasing nodes over a strictly ordered field, and the Laplace-expansion identity
   `(vandermondeAugmented x f).det = (vandermondeTranspose x).det * dividedDiff Finset.univ x f`.
4. **Gilányi–Páles simplex divided-difference identity (`sum_perm_dividedDiff_simplexNodes`)**:
   over a strictly ordered field `K`, for strictly positive steps `h : Fin n → K`, summing the
   divided difference of `f` over all `n!` permuted simplex node tuples `simplexNodes x (h ∘ σ)`
   equals `TauCeti.fwdDiffList (List.ofFn h) f x / ∏ i, h i`, specializing for uniform steps to
   `(fwdDiff h₀)^[n] f x / ((Nat.factorial n : K) * h₀ ^ n)`
   (`dividedDiff_uniform_eq_fwdDiff_iter`).
5. **Non-vacuity and sharpness witnesses**: concrete witnesses on `ℚ` for `n = 2` with distinct
   positive steps `![1, 2]` and `f t = t ^ 3`, and a counterexample with `h = ![1, -1]`
   (`∑ i, h i = 0`) showing that positivity of the steps cannot be weakened to `h i ≠ 0`.

## Main declarations

* `FiniteDifference.simplexNodes`, `FiniteDifference.simplexNodes_def`,
  `FiniteDifference.simplexNodes_zero`, `FiniteDifference.simplexNodes_last`,
  `FiniteDifference.simplexNodes_succ`, `FiniteDifference.simplexNodes_comp_succ`,
  `FiniteDifference.simplexNodes_comp_castSucc`, `FiniteDifference.simplexNodes_const`,
  `FiniteDifference.simplexNodes_strictMono`: simplex partial-sum nodes and their algebraic and
  monotonicity API.
* `FiniteDifference.fwdDiffList_ofFn_comp_perm`,
  `FiniteDifference.fwdDiff_fwdDiffList_ofFn_succAbove`,
  `FiniteDifference.fwdDiffList_ofFn_const`,
  `FiniteDifference.fwdDiffList_ofFn_eq_sum_powerset`: permutation symmetry, `Fin.succAbove` step
  extraction, constant-tuple iteration, and powerset expansion for `TauCeti.fwdDiffList`.
* `FiniteDifference.vandermondeTranspose`, `FiniteDifference.vandermondeTranspose_def`,
  `FiniteDifference.vandermondeTranspose_apply`, `FiniteDifference.vandermonde_transpose_eq`,
  `FiniteDifference.vandermondeAugmented`, `FiniteDifference.vandermondeAugmented_def`,
  `FiniteDifference.vandermondeAugmented_apply`, `FiniteDifference.det_vandermondeTranspose`,
  `FiniteDifference.det_vandermondeTranspose_ne_zero`,
  `FiniteDifference.det_vandermondeTranspose_pos`,
  `FiniteDifference.det_vandermondeAugmented_eq_mul_dividedDiff`,
  `FiniteDifference.det_vandermondeAugmented_div_det_eq_dividedDiff`: transposed and
  function-augmented Vandermonde matrices and determinant-ratio formulas for `dividedDiff`.
* `FiniteDifference.sum_perm_dividedDiff_simplexNodes`,
  `FiniteDifference.dividedDiff_uniform_eq_fwdDiff_iter`: Gilányi–Páles simplex divided-difference
  permutation sum identity and uniform-step specialization.
* `FiniteDifference.exists_sum_perm_dividedDiff_simplexNodes_rat`,
  `FiniteDifference.exists_sum_perm_dividedDiff_simplexNodes_ne_rat`: active non-vacuity and
  step-positivity sharpness witnesses on `ℚ`.
-/

@[expose] public section

namespace FiniteDifference

section SimplexNodesMonoid

variable {K : Type*} [AddCommMonoid K] {n : ℕ}

/-- The `(n + 1)`-tuple of simplex partial-sum nodes associated with a base point `x : K` and an
`n`-tuple of increments `h : Fin n → K`, sending `j : Fin (n + 1)` to `x + ∑ i < j, h i`. -/
def simplexNodes (x : K) (h : Fin n → K) (j : Fin (n + 1)) : K :=
  x + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (j : ℕ)), h i

/-- Definitional formula for `simplexNodes`. -/
theorem simplexNodes_def (x : K) (h : Fin n → K) (j : Fin (n + 1)) :
    simplexNodes x h j =
      x + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (j : ℕ)), h i :=
  rfl

/-- Initial simplex node: at index `0`, `simplexNodes x h 0` equals the base point `x`. -/
@[simp, grind =]
theorem simplexNodes_zero (x : K) (h : Fin n → K) :
    simplexNodes x h 0 = x := by
  simp [simplexNodes_def]

/-- Terminal simplex node: at `Fin.last n`, `simplexNodes x h (Fin.last n)` equals
`x + ∑ i : Fin n, h i`. -/
@[simp, grind =]
theorem simplexNodes_last (x : K) (h : Fin n → K) :
    simplexNodes x h (Fin.last n) = x + ∑ i : Fin n, h i := by
  rw [simplexNodes_def]
  have hfilter :
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < ((Fin.last n : Fin (n + 1)) : ℕ)) =
        Finset.univ := by
    ext i
    simp
  rw [hfilter]

/-- Adjacent-node recursion for `simplexNodes`: advancing from `j.castSucc` to `j.succ` adds the
increment `h j`. -/
theorem simplexNodes_succ (x : K) (h : Fin n → K) (j : Fin n) :
    simplexNodes x h j.succ = simplexNodes x h j.castSucc + h j := by
  rw [simplexNodes_def, simplexNodes_def]
  have hfilter :
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (j.succ : ℕ)) =
        insert j (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (j.castSucc : ℕ))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc,
      Finset.mem_insert, Fin.ext_iff]
    omega
  have hj : j ∉ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (j.castSucc : ℕ)) := by
    simp [Fin.val_castSucc]
  rw [hfilter, Finset.sum_insert hj, add_assoc, add_comm (h j), ← add_assoc]

/-- Shifting the index along `Fin.succ` absorbs the initial increment `h 0` into the base point
`x + h 0` and restricts the step tuple to `h ∘ Fin.succ`. -/
theorem simplexNodes_comp_succ (x : K) (h : Fin (n + 1) → K) (j : Fin (n + 1)) :
    simplexNodes x h j.succ = simplexNodes (x + h 0) (h ∘ Fin.succ) j := by
  induction j using Fin.induction with
  | zero =>
    rw [simplexNodes_zero, simplexNodes_succ, Fin.castSucc_zero, simplexNodes_zero]
  | succ i ih =>
    rw [simplexNodes_succ, Fin.castSucc_succ, ih, simplexNodes_succ]
    rfl

/-- Restricting the index along `Fin.castSucc` drops the final increment and coincides with
`simplexNodes x (h ∘ Fin.castSucc)`. -/
theorem simplexNodes_comp_castSucc (x : K) (h : Fin (n + 1) → K) (j : Fin (n + 1)) :
    simplexNodes x h j.castSucc = simplexNodes x (h ∘ Fin.castSucc) j := by
  induction j using Fin.induction with
  | zero =>
    rw [Fin.castSucc_zero, simplexNodes_zero, simplexNodes_zero]
  | succ i ih =>
    rw [← Fin.succ_castSucc, simplexNodes_succ, ih, simplexNodes_succ]
    rfl

end SimplexNodesMonoid

section SimplexNodesSemiring

/-- Over a semiring `K`, simplex nodes with constant increment `c` form the arithmetic progression
`x + (j : K) * c`. -/
theorem simplexNodes_const {K : Type*} [Semiring K] {n : ℕ} (x c : K) (j : Fin (n + 1)) :
    simplexNodes x (fun _ : Fin n ↦ c) j = x + (j : K) * c := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [simplexNodes_succ, ih, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one,
      add_one_mul, add_assoc]

end SimplexNodesSemiring

section SimplexNodesOrdered

/-- Over a linearly ordered additive commutative group with translation-invariant order, strictly
positive increments `h i > 0` yield strictly increasing simplex nodes `simplexNodes x h`. -/
theorem simplexNodes_strictMono {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {n : ℕ} (x : K) {h : Fin n → K} (hh : ∀ i, 0 < h i) :
    StrictMono (simplexNodes x h) := by
  intro a b hab
  induction b using Fin.induction with
  | zero => exact absurd hab (Fin.not_lt_zero a)
  | succ j ih =>
    rw [simplexNodes_succ]
    rcases (Fin.le_castSucc_iff.mpr hab).eq_or_lt with rfl | hlt
    · exact lt_add_of_pos_right _ (hh j)
    · exact (ih hlt).trans (lt_add_of_pos_right _ (hh j))

end SimplexNodesOrdered

section MixedForwardDiff

variable {M G : Type*} [AddCommMonoid M] [AddCommGroup G]

private lemma perm_finRange_map_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((List.finRange n).map σ).Perm (List.finRange n) := by
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map σ.injective)
    (List.nodup_finRange n)).mpr fun i ↦ ?_
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨σ.symm i, σ.apply_symm_apply i⟩

private lemma perm_cons_succAbove_finRange {n : ℕ} (k : Fin (n + 1)) :
    (k :: (List.finRange n).map k.succAbove).Perm (List.finRange (n + 1)) := by
  have hnotMem : k ∉ (List.finRange n).map k.succAbove := by
    simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
    intro j
    exact Fin.succAbove_ne k j
  have hnodup : (k :: (List.finRange n).map k.succAbove).Nodup :=
    List.nodup_cons.mpr ⟨hnotMem, (List.nodup_finRange n).map Fin.succAbove_right_injective⟩
  refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange (n + 1))).mpr fun i ↦ ?_
  simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and, iff_true]
  by_cases hik : i = k
  · exact Or.inl hik
  · exact Or.inr (Fin.exists_succAbove_eq hik)

/-- Permuting the step tuple `h : Fin n → M` by any `σ : Equiv.Perm (Fin n)` leaves the mixed
forward difference `TauCeti.fwdDiffList (List.ofFn h) f` unchanged. -/
theorem fwdDiffList_ofFn_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → M)
    (f : M → G) :
    TauCeti.fwdDiffList (List.ofFn (h ∘ σ)) f = TauCeti.fwdDiffList (List.ofFn h) f := by
  apply TauCeti.fwdDiffList_eq_of_perm
  rw [List.ofFn_eq_map, List.ofFn_eq_map, ← List.map_map]
  exact (perm_finRange_map_perm σ).map h

/-- Extracting the `k`-th step `h k` from `TauCeti.fwdDiffList (List.ofFn h) f` leaves the mixed
forward difference along the remaining `(n)`-tuple `h ∘ k.succAbove`. -/
theorem fwdDiff_fwdDiffList_ofFn_succAbove {n : ℕ} (k : Fin (n + 1)) (h : Fin (n + 1) → M)
    (f : M → G) :
    fwdDiff (h k) (TauCeti.fwdDiffList (List.ofFn (h ∘ k.succAbove)) f) =
      TauCeti.fwdDiffList (List.ofFn h) f := by
  rw [← TauCeti.fwdDiffList_cons]
  apply TauCeti.fwdDiffList_eq_of_perm
  have hlhs : h k :: List.ofFn (h ∘ k.succAbove) =
      (k :: (List.finRange n).map k.succAbove).map h := by
    rw [List.map_cons, List.map_map, ← List.ofFn_eq_map]
  rw [hlhs, List.ofFn_eq_map]
  exact (perm_cons_succAbove_finRange k).map h

/-- Along a constant step tuple `fun _ : Fin n ↦ c`, `TauCeti.fwdDiffList` coincides with the
`n`-fold iterate `(fwdDiff c)^[n]`. -/
theorem fwdDiffList_ofFn_const (n : ℕ) (c : M) (f : M → G) :
    TauCeti.fwdDiffList (List.ofFn fun _ : Fin n ↦ c) f = (fwdDiff c)^[n] f := by
  rw [List.ofFn_const, TauCeti.fwdDiffList_replicate]

/-- Alternating subset-sum expansion of `TauCeti.fwdDiffList (List.ofFn h) f x` over the powerset
of `Finset.univ : Finset (Fin n)`. -/
theorem fwdDiffList_ofFn_eq_sum_powerset {n : ℕ} (h : Fin n → M) (f : M → G) (x : M) :
    TauCeti.fwdDiffList (List.ofFn h) f x =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ (n - s.card) • f (x + ∑ i ∈ s, h i) := by
  induction n generalizing x with
  | zero =>
    have hp : (Finset.univ : Finset (Fin 0)).powerset = {∅} := by
      ext s
      simp [Finset.eq_empty_of_forall_notMem]
    rw [List.ofFn_zero, TauCeti.fwdDiffList_nil, hp, Finset.sum_singleton]
    simp
  | succ n ih =>
    rw [List.ofFn_succ, TauCeti.fwdDiffList_cons]
    change TauCeti.fwdDiffList (List.ofFn fun i ↦ h i.succ) f (x + h 0) -
        TauCeti.fwdDiffList (List.ofFn fun i ↦ h i.succ) f x = _
    rw [ih (fun i ↦ h i.succ) (x + h 0), ih (fun i ↦ h i.succ) x]
    have hsplit : ∀ g : Finset (Fin (n + 1)) → G,
        ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, g s =
          (∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
            g (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective n⟩))) +
          ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset,
            g (t.map ⟨Fin.succ, Fin.succ_injective n⟩) := by
      intro g
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (n + 1))).powerset
        (fun s : Finset (Fin (n + 1)) ↦ (0 : Fin (n + 1)) ∈ s)]
      congr 1
      · refine (Finset.sum_bij (fun t _ ↦ insert 0 (t.map ⟨Fin.succ, Fin.succ_injective n⟩))
          (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            Finset.mem_insert_self _ _⟩)
          (fun t₁ _ t₂ _ heq ↦ ?_) (fun s hs ↦ ?_) fun _ _ ↦ rfl).symm
        · ext j
          simpa [Fin.succ_ne_zero] using Finset.ext_iff.mp heq j.succ
        · refine ⟨Finset.univ.filter fun j : Fin n ↦ j.succ ∈ s,
            Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          ext i
          exact Fin.cases (by simp [(Finset.mem_filter.mp hs).2]) (by simp [Fin.succ_ne_zero]) i
      · refine (Finset.sum_bij (fun t _ ↦ t.map ⟨Fin.succ, Fin.succ_injective n⟩)
          (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
            by simp [Fin.succ_ne_zero]⟩)
          (fun t₁ _ t₂ _ heq ↦ by simpa using heq) (fun s hs ↦ ?_) fun _ _ ↦ rfl).symm
        refine ⟨Finset.univ.filter fun j : Fin n ↦ j.succ ∈ s,
          Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        ext i
        exact Fin.cases (by simp [(Finset.mem_filter.mp hs).2]) (by simp) i
    rw [hsplit, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h0 : (0 : Fin (n + 1)) ∉ t.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
        simp [Fin.succ_ne_zero]
      have hcard : (insert 0 (t.map ⟨Fin.succ, Fin.succ_injective n⟩)).card = t.card + 1 := by
        rw [Finset.card_insert_of_notMem h0, Finset.card_map]
      have hsum : ∑ i ∈ insert 0 (t.map ⟨Fin.succ, Fin.succ_injective n⟩), h i =
          h 0 + ∑ j ∈ t, h j.succ := by
        rw [Finset.sum_insert h0, Finset.sum_map]
        rfl
      rw [hcard, Nat.succ_sub_succ_eq_sub, hsum, add_assoc]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hle : t.card ≤ n := by simpa [Fintype.card_fin] using t.card_le_univ
      rw [Finset.card_map, show n + 1 - t.card = (n - t.card) + 1 by omega, pow_succ, mul_neg_one,
        neg_zsmul, Finset.sum_map]
      rfl

end MixedForwardDiff

section VandermondeDividedDiff

open scoped Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- The transposed Vandermonde matrix associated with `x : Fin (n + 1) → K`, whose `(i, j)`-entry
is `x j ^ (i : ℕ)` (so its `j`-th column consists of the powers `1, x j, …, x j ^ n`). -/
def vandermondeTranspose (x : Fin (n + 1) → K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun (i j : Fin (n + 1)) ↦ x j ^ (i : ℕ)

/-- Definitional formula for `vandermondeTranspose`. -/
theorem vandermondeTranspose_def (x : Fin (n + 1) → K) :
    vandermondeTranspose x = Matrix.of fun (i j : Fin (n + 1)) ↦ x j ^ (i : ℕ) :=
  rfl

/-- Entrywise evaluation of `vandermondeTranspose`. -/
@[simp, grind =]
theorem vandermondeTranspose_apply (x : Fin (n + 1) → K) (i j : Fin (n + 1)) :
    vandermondeTranspose x i j = x j ^ (i : ℕ) :=
  rfl

/-- `vandermondeTranspose x` equals the matrix transpose `(Matrix.vandermonde x)ᵀ`. -/
theorem vandermonde_transpose_eq (x : Fin (n + 1) → K) :
    (Matrix.vandermonde x)ᵀ = vandermondeTranspose x := by
  ext i j
  rfl

/-- The function-augmented Vandermonde matrix associated with nodes `x : Fin (n + 1) → K` and
`f : K → K`, agreeing with `vandermondeTranspose x` in rows `0, …, n - 1` and placing `f (x j)` in
the final row `Fin.last n`. -/
def vandermondeAugmented (x : Fin (n + 1) → K) (f : K → K) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun (i j : Fin (n + 1)) ↦ if (i : ℕ) < n then x j ^ (i : ℕ) else f (x j)

/-- Definitional formula for `vandermondeAugmented`. -/
theorem vandermondeAugmented_def (x : Fin (n + 1) → K) (f : K → K) :
    vandermondeAugmented x f =
      Matrix.of fun (i j : Fin (n + 1)) ↦ if (i : ℕ) < n then x j ^ (i : ℕ) else f (x j) :=
  rfl

/-- Entrywise evaluation of `vandermondeAugmented`. -/
@[simp, grind =]
theorem vandermondeAugmented_apply (x : Fin (n + 1) → K) (f : K → K) (i j : Fin (n + 1)) :
    vandermondeAugmented x f i j = if (i : ℕ) < n then x j ^ (i : ℕ) else f (x j) :=
  rfl

/-- Determinant of `vandermondeTranspose x` as the upper-triangular product
`∏ i, ∏ j ∈ Finset.Ioi i, (x j - x i)`. -/
theorem det_vandermondeTranspose (x : Fin (n + 1) → K) :
    (vandermondeTranspose x).det =
      ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (x j - x i) := by
  rw [← vandermonde_transpose_eq, Matrix.det_transpose, Matrix.det_vandermonde]

/-- For injective nodes `x : Fin (n + 1) → K`, `(vandermondeTranspose x).det` is nonzero. -/
theorem det_vandermondeTranspose_ne_zero {x : Fin (n + 1) → K} (hx : Function.Injective x) :
    (vandermondeTranspose x).det ≠ 0 := by
  rw [← vandermonde_transpose_eq, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hx

private lemma card_filter_le_fin (j : Fin (n + 1)) :
    (Finset.univ.filter (fun b : Fin n ↦ (j : ℕ) ≤ (b : ℕ))).card = n - (j : ℕ) := by
  have hlt : (Finset.univ.filter (fun b : Fin n ↦ (b : ℕ) < (j : ℕ))).card = (j : ℕ) := by
    have hmap :
        (Finset.univ.filter (fun b : Fin n ↦ (b : ℕ) < (j : ℕ))).map
            ⟨Fin.val, Fin.val_injective⟩ = Finset.range (j : ℕ) := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range]
      exact ⟨by rintro ⟨b, hb, rfl⟩; exact hb, fun hmj ↦ ⟨⟨m, by omega⟩, hmj, rfl⟩⟩
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, Finset.card_range]
  have hnot :
      Finset.univ.filter (fun b : Fin n ↦ ¬ (b : ℕ) < (j : ℕ)) =
        Finset.univ.filter (fun b : Fin n ↦ (j : ℕ) ≤ (b : ℕ)) := by
    ext b
    simp
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun b : Fin n ↦ (b : ℕ) < (j : ℕ))
  rw [hlt, hnot, Finset.card_fin] at hsum
  have hjle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  omega

private lemma prod_erase_univ_eq_prod_succAbove (x : Fin (n + 1) → K) (j : Fin (n + 1)) :
    ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, (x j - x i) =
      ∏ b : Fin n, (x j - x (j.succAbove b)) := by
  have herase :
      (Finset.univ : Finset (Fin (n + 1))).erase j =
        Finset.univ.map ⟨j.succAbove, Fin.succAbove_right_injective⟩ := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_map,
      Function.Embedding.coeFn_mk, true_and]
    exact ⟨fun hij ↦ Fin.exists_succAbove_eq hij, by rintro ⟨b, rfl⟩; exact Fin.succAbove_ne j b⟩
  rw [herase, Finset.prod_map]
  rfl

private lemma det_vandermondeTranspose_eq_succAbove (x : Fin (n + 1) → K) (j : Fin (n + 1)) :
    (vandermondeTranspose x).det =
      (-1 : K) ^ (n - (j : ℕ)) *
        (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, (x j - x i)) *
        (Matrix.vandermonde (x ∘ j.succAbove)).det := by
  have hvand : ∀ {m : ℕ} (y : Fin m → K),
      (Matrix.vandermonde y).det =
        ∏ a : Fin m, ∏ b : Fin m, (if a < b then y b - y a else 1) := fun y ↦ by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext b
    simp [Finset.mem_Ioi]
  rw [← vandermonde_transpose_eq, Matrix.det_transpose, hvand x, hvand (x ∘ j.succAbove),
    Fin.prod_univ_succAbove _ j]
  have hfirst :
      (∏ b : Fin (n + 1), if j < b then x b - x j else 1) =
        ∏ b : Fin n, (if j < j.succAbove b then x (j.succAbove b) - x j else 1) := by
    rw [Fin.prod_univ_succAbove _ j, ite_eq_right (lt_irrefl j), one_mul]
  have hsecond :
      (∏ a : Fin n, ∏ b : Fin (n + 1),
          if j.succAbove a < b then x b - x (j.succAbove a) else 1) =
        (∏ a : Fin n, if j.succAbove a < j then x j - x (j.succAbove a) else 1) *
          ∏ a : Fin n, ∏ b : Fin n,
            (if a < b then x (j.succAbove b) - x (j.succAbove a) else 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Fin.prod_univ_succAbove _ j]
    congr 1
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    simp [Fin.succAbove_lt_succAbove_iff]
  rw [hfirst, hsecond, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  have hfactor : ∀ b : Fin n,
      (if j < j.succAbove b then x (j.succAbove b) - x j else 1) *
          (if j.succAbove b < j then x j - x (j.succAbove b) else 1) =
        (if (j : ℕ) ≤ (b : ℕ) then (-1 : K) else 1) * (x j - x (j.succAbove b)) := by
    intro b
    by_cases hjb : (j : ℕ) ≤ (b : ℕ)
    · have h1 : j < j.succAbove b := (Fin.lt_succAbove_iff_le_castSucc j b).mpr hjb
      have h2 : ¬ j.succAbove b < j := not_lt_of_gt h1
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hjb]
      ring
    · have hlt : b.castSucc < j := Nat.lt_of_not_ge hjb
      have h2 : j.succAbove b < j := (Fin.succAbove_lt_iff_castSucc_lt j b).mpr hlt
      have h1 : ¬ j < j.succAbove b := not_lt_of_gt h2
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right hjb, one_mul]
  rw [Finset.prod_congr rfl fun b _ ↦ hfactor b, Finset.prod_mul_distrib,
    prod_erase_univ_eq_prod_succAbove]
  congr 1
  rw [← Finset.prod_filter, Finset.prod_const, card_filter_le_fin]

/-- Determinant product formula for `vandermondeAugmented`: for injective nodes
`x : Fin (n + 1) → K` and any `f : K → K`,
`(vandermondeAugmented x f).det = (vandermondeTranspose x).det * dividedDiff Finset.univ x f`. -/
theorem det_vandermondeAugmented_eq_mul_dividedDiff {x : Fin (n + 1) → K}
    (hx : Function.Injective x) (f : K → K) :
    (vandermondeAugmented x f).det =
      (vandermondeTranspose x).det * dividedDiff Finset.univ x f := by
  rw [Matrix.det_succ_row (vandermondeAugmented x f) (Fin.last n), dividedDiff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlast : vandermondeAugmented x f (Fin.last n) j = f (x j) := by
    simp [vandermondeAugmented_apply]
  have hsub :
      (vandermondeAugmented x f).submatrix (Fin.last n).succAbove j.succAbove =
        (Matrix.vandermonde (x ∘ j.succAbove))ᵀ := by
    ext r c
    simp [vandermondeAugmented_apply, Fin.succAbove_last, Fin.val_castSucc, r.isLt]
  have hprod_ne : ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, (x j - x i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    exact sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hi).1.symm)
  have hsign : (-1 : K) ^ ((Fin.last n : ℕ) + (j : ℕ)) = (-1 : K) ^ (n - (j : ℕ)) := by
    have hjle : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
    rw [Fin.val_last, show n + (j : ℕ) = (n - (j : ℕ)) + 2 * (j : ℕ) by omega, pow_add, pow_mul]
    norm_num
  rw [hlast, hsub, Matrix.det_transpose, hsign, det_vandermondeTranspose_eq_succAbove x j,
    nodalWeight_eq_inv_prod]
  calc
    (-1 : K) ^ (n - (j : ℕ)) * f (x j) * (Matrix.vandermonde (x ∘ j.succAbove)).det
        = f (x j) * ((-1 : K) ^ (n - (j : ℕ)) * (Matrix.vandermonde (x ∘ j.succAbove)).det *
            ((∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, (x j - x i)) *
              (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, (x j - x i))⁻¹)) := by
          rw [mul_inv_cancel₀ hprod_ne, mul_one]
          ring
    _ = (-1 : K) ^ (n - (j : ℕ)) *
          (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, (x j - x i)) *
          (Matrix.vandermonde (x ∘ j.succAbove)).det *
          (f (x j) * (∏ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase j, (x j - x i))⁻¹) := by
          ring

/-- Determinant ratio representation of `dividedDiff`: for injective nodes `x : Fin (n + 1) → K`
and any `f : K → K`,
`(vandermondeAugmented x f).det / (vandermondeTranspose x).det = dividedDiff Finset.univ x f`. -/
theorem det_vandermondeAugmented_div_det_eq_dividedDiff {x : Fin (n + 1) → K}
    (hx : Function.Injective x) (f : K → K) :
    (vandermondeAugmented x f).det / (vandermondeTranspose x).det =
      dividedDiff Finset.univ x f := by
  rw [det_vandermondeAugmented_eq_mul_dividedDiff hx f,
    mul_div_cancel_left₀ _ (det_vandermondeTranspose_ne_zero hx)]

end VandermondeDividedDiff

section OrderedSimplexDividedDiff

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over a strictly ordered field, strictly increasing nodes `x : Fin (n + 1) → K` have strictly
positive transposed Vandermonde determinant `(vandermondeTranspose x).det > 0`. -/
theorem det_vandermondeTranspose_pos {n : ℕ} {x : Fin (n + 1) → K} (hx : StrictMono x) :
    0 < (vandermondeTranspose x).det := by
  rw [det_vandermondeTranspose]
  exact Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

private lemma dividedDiff_map_embedding {α β F : Type*} [Field F] [DecidableEq α] [DecidableEq β]
    (s : Finset α) (e : α ↪ β) (y : β → F) (f : F → F) :
    dividedDiff (s.map e) y f = dividedDiff s (y ∘ e) f := by
  rw [dividedDiff_def, dividedDiff_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [nodalWeight_def, nodalWeight_def]
  have herase : (s.map e).erase (e k) = (s.erase k).map e := by
    ext b
    simp only [Finset.mem_erase, Finset.mem_map, ne_eq]
    constructor
    · rintro ⟨hbk, a, ha, rfl⟩
      exact ⟨a, ⟨fun hak ↦ hbk (congr_arg e hak), ha⟩, rfl⟩
    · rintro ⟨a, ⟨hak, ha⟩, rfl⟩
      exact ⟨e.injective.ne hak, a, ha, rfl⟩
  rw [herase, Finset.prod_map]
  rfl

private lemma dividedDiff_univ_erase_zero {m : ℕ} {F : Type*} [Field F] (y : Fin (m + 1) → F)
    (f : F → F) :
    dividedDiff ((Finset.univ : Finset (Fin (m + 1))).erase 0) y f =
      dividedDiff Finset.univ (y ∘ Fin.succ) f := by
  have herase :
      (Finset.univ : Finset (Fin (m + 1))).erase 0 =
        (Finset.univ : Finset (Fin m)).map ⟨Fin.succ, Fin.succ_injective m⟩ := by
    ext i
    exact Fin.cases (by simp [Fin.succ_ne_zero]) (fun j ↦ by simp [Fin.succ_ne_zero]) i
  rw [herase, dividedDiff_map_embedding]
  rfl

private lemma dividedDiff_univ_erase_last {m : ℕ} {F : Type*} [Field F] (y : Fin (m + 1) → F)
    (f : F → F) :
    dividedDiff ((Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m)) y f =
      dividedDiff Finset.univ (y ∘ Fin.castSucc) f := by
  have herase :
      (Finset.univ : Finset (Fin (m + 1))).erase (Fin.last m) =
        (Finset.univ : Finset (Fin m)).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := by
    ext i
    exact Fin.lastCases (by simp [Fin.castSucc_ne_last])
      (fun j ↦ by simp [Fin.castSucc_ne_last]) i
  rw [herase, dividedDiff_map_embedding]
  rfl

private def permOfSuccAbove {n : ℕ} (p : Fin (n + 1)) (q : Fin (n + 1) × Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  ((finSuccEquiv' p).trans (Equiv.optionCongr q.2)).trans (finSuccEquiv' q.1).symm

private lemma permOfSuccAbove_apply_self {n : ℕ} (p k : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    permOfSuccAbove p (k, τ) p = k := by
  simp [permOfSuccAbove]

private lemma permOfSuccAbove_apply_succAbove {n : ℕ} (p k : Fin (n + 1))
    (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    permOfSuccAbove p (k, τ) (p.succAbove j) = k.succAbove (τ j) := by
  simp [permOfSuccAbove]

private noncomputable def permOfSuccAboveEquiv {n : ℕ} (p : Fin (n + 1)) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) := by
  refine Equiv.ofBijective (permOfSuccAbove p)
    ((Fintype.bijective_iff_injective_and_card (permOfSuccAbove p)).mpr ⟨?_, ?_⟩)
  · rintro ⟨k₁, τ₁⟩ ⟨k₂, τ₂⟩ h
    have hk : k₁ = k₂ := by
      simpa [permOfSuccAbove_apply_self] using DFunLike.congr_fun h p
    subst hk
    congr 1
    apply Equiv.ext
    intro j
    have hj := DFunLike.congr_fun h (p.succAbove j)
    rw [permOfSuccAbove_apply_succAbove, permOfSuccAbove_apply_succAbove] at hj
    exact Fin.succAbove_right_injective hj
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]

/-- **Gilányi–Páles simplex divided-difference permutation sum identity**: over a strictly ordered
field `K`, for any base point `x : K`, strictly positive step tuple `h : Fin n → K`, and function
`f : K → K`, summing the divided difference of `f` over all `n!` permuted simplex node
configurations `simplexNodes x (h ∘ σ)` equals
`TauCeti.fwdDiffList (List.ofFn h) f x / ∏ i : Fin n, h i`. -/
theorem sum_perm_dividedDiff_simplexNodes {n : ℕ} (x : K) {h : Fin n → K} (hh : ∀ i, 0 < h i)
    (f : K → K) :
    ∑ σ : Equiv.Perm (Fin n), dividedDiff Finset.univ (simplexNodes x (h ∘ σ)) f =
      TauCeti.fwdDiffList (List.ofFn h) f x / ∏ i : Fin n, h i := by
  induction n generalizing x with
  | zero =>
    simp [List.ofFn_zero]
  | succ n ih =>
    set S : K := ∑ i : Fin (n + 1), h i with hS_def
    have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hh i) Finset.univ_nonempty
    have hS_ne : S ≠ 0 := hS_pos.ne'
    have hrec : ∀ σ : Equiv.Perm (Fin (n + 1)),
        dividedDiff Finset.univ (simplexNodes x (h ∘ σ)) f =
          (dividedDiff Finset.univ (simplexNodes (x + h (σ 0)) (h ∘ σ ∘ Fin.succ)) f -
            dividedDiff Finset.univ (simplexNodes x (h ∘ σ ∘ Fin.castSucc)) f) / S := by
      intro σ
      have hmono : StrictMono (simplexNodes x (h ∘ σ)) :=
        simplexNodes_strictMono x (fun i ↦ hh (σ i))
      have h0_ne_last : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
      rw [dividedDiff_recurrence (Finset.mem_univ (0 : Fin (n + 2)))
        (Finset.mem_univ (Fin.last (n + 1))) h0_ne_last hmono.injective.injOn f,
        dividedDiff_univ_erase_zero, dividedDiff_univ_erase_last, simplexNodes_last,
        simplexNodes_zero, add_sub_cancel_left]
      have hsum_σ : ∑ i : Fin (n + 1), (h ∘ σ) i = S := Equiv.sum_comp σ h
      have hsucc_eq : simplexNodes x (h ∘ σ) ∘ Fin.succ =
          simplexNodes (x + h (σ 0)) (h ∘ σ ∘ Fin.succ) := by
        ext j
        exact simplexNodes_comp_succ x (h ∘ σ) j
      have hcast_eq : simplexNodes x (h ∘ σ) ∘ Fin.castSucc =
          simplexNodes x (h ∘ σ ∘ Fin.castSucc) := by
        ext j
        exact simplexNodes_comp_castSucc x (h ∘ σ) j
      rw [hsum_σ, hsucc_eq, hcast_eq]
    have hhead :
        ∑ σ : Equiv.Perm (Fin (n + 1)),
            dividedDiff Finset.univ (simplexNodes (x + h (σ 0)) (h ∘ σ ∘ Fin.succ)) f =
          ∑ k : Fin (n + 1),
            TauCeti.fwdDiffList (List.ofFn (h ∘ k.succAbove)) f (x + h k) /
              ∏ j : Fin n, h (k.succAbove j) := by
      rw [← Equiv.sum_comp (permOfSuccAboveEquiv 0), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hstep : ∀ τ : Equiv.Perm (Fin n),
          dividedDiff Finset.univ
              (simplexNodes (x + h (permOfSuccAboveEquiv 0 (k, τ) 0))
                (h ∘ permOfSuccAboveEquiv 0 (k, τ) ∘ Fin.succ)) f =
            dividedDiff Finset.univ (simplexNodes (x + h k) ((h ∘ k.succAbove) ∘ τ)) f := by
        intro τ
        have h0 : permOfSuccAboveEquiv 0 (k, τ) 0 = k := permOfSuccAbove_apply_self 0 k τ
        have hcomp : h ∘ permOfSuccAboveEquiv 0 (k, τ) ∘ Fin.succ = (h ∘ k.succAbove) ∘ τ := by
          ext j
          change h (permOfSuccAbove 0 (k, τ) ((0 : Fin (n + 1)).succAbove j)) = _
          rw [permOfSuccAbove_apply_succAbove]
          rfl
        rw [h0, hcomp]
      exact (Finset.sum_congr rfl fun τ _ ↦ hstep τ).trans
        (ih (x + h k) (fun j ↦ hh (k.succAbove j)))
    have htail :
        ∑ σ : Equiv.Perm (Fin (n + 1)),
            dividedDiff Finset.univ (simplexNodes x (h ∘ σ ∘ Fin.castSucc)) f =
          ∑ k : Fin (n + 1),
            TauCeti.fwdDiffList (List.ofFn (h ∘ k.succAbove)) f x /
              ∏ j : Fin n, h (k.succAbove j) := by
      rw [← Equiv.sum_comp (permOfSuccAboveEquiv (Fin.last n)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hstep : ∀ τ : Equiv.Perm (Fin n),
          dividedDiff Finset.univ
              (simplexNodes x (h ∘ permOfSuccAboveEquiv (Fin.last n) (k, τ) ∘ Fin.castSucc)) f =
            dividedDiff Finset.univ (simplexNodes x ((h ∘ k.succAbove) ∘ τ)) f := by
        intro τ
        have hcomp :
            h ∘ permOfSuccAboveEquiv (Fin.last n) (k, τ) ∘ Fin.castSucc =
              (h ∘ k.succAbove) ∘ τ := by
          ext j
          change h (permOfSuccAbove (Fin.last n) (k, τ) j.castSucc) = _
          rw [← Fin.succAbove_last, permOfSuccAbove_apply_succAbove]
          rfl
        rw [hcomp]
      exact (Finset.sum_congr rfl fun τ _ ↦ hstep τ).trans (ih x (fun j ↦ hh (k.succAbove j)))
    rw [Finset.sum_congr rfl fun σ _ ↦ hrec σ]
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [Finset.sum_sub_distrib, hhead, htail, ← Finset.sum_sub_distrib]
    have hcombine : ∀ k : Fin (n + 1),
        TauCeti.fwdDiffList (List.ofFn (h ∘ k.succAbove)) f (x + h k) /
            (∏ j : Fin n, h (k.succAbove j)) -
          TauCeti.fwdDiffList (List.ofFn (h ∘ k.succAbove)) f x /
            (∏ j : Fin n, h (k.succAbove j)) =
          h k * (TauCeti.fwdDiffList (List.ofFn h) f x / ∏ i : Fin (n + 1), h i) := by
      intro k
      rw [← sub_div]
      change fwdDiff (h k) (TauCeti.fwdDiffList (List.ofFn (h ∘ k.succAbove)) f) x /
          (∏ j : Fin n, h (k.succAbove j)) = _
      rw [fwdDiff_fwdDiffList_ofFn_succAbove k h f, Fin.prod_univ_succAbove h k]
      have hk_ne : h k ≠ 0 := (hh k).ne'
      have hprod_ne : ∏ j : Fin n, h (k.succAbove j) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦ hh (k.succAbove j)).ne'
      field_simp
    rw [Finset.sum_congr rfl fun k _ ↦ hcombine k, ← Finset.sum_mul, ← hS_def,
      mul_div_cancel_left₀ _ hS_ne]

/-- **Uniform-step divided-difference formula**: over a strictly ordered field `K`, for any
`n : ℕ`, base point `x : K`, positive step `h₀ > 0`, and `f : K → K`, the divided difference of `f`
on the arithmetic progression `j ↦ x + (j : K) * h₀` (`j : Fin (n + 1)`) equals
`(fwdDiff h₀)^[n] f x / ((Nat.factorial n : K) * h₀ ^ n)`. -/
theorem dividedDiff_uniform_eq_fwdDiff_iter (n : ℕ) (x : K) {h₀ : K} (hh₀ : 0 < h₀) (f : K → K) :
    dividedDiff Finset.univ (fun j : Fin (n + 1) ↦ x + (j : K) * h₀) f =
      (fwdDiff h₀)^[n] f x / ((Nat.factorial n : K) * h₀ ^ n) := by
  have hperm := sum_perm_dividedDiff_simplexNodes x (h := fun _ : Fin n ↦ h₀) (fun _ ↦ hh₀) f
  have hnodes : ∀ σ : Equiv.Perm (Fin n),
      simplexNodes x ((fun _ : Fin n ↦ h₀) ∘ σ) = fun j : Fin (n + 1) ↦ x + (j : K) * h₀ := by
    intro σ
    ext j
    exact simplexNodes_const x h₀ j
  simp only [hnodes, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, fwdDiffList_ofFn_const, Finset.prod_const] at hperm
  have hfact_ne : (Nat.factorial n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hh_ne : h₀ ^ n ≠ 0 := pow_ne_zero n hh₀.ne'
  apply mul_left_cancel₀ hfact_ne
  rw [hperm]
  field_simp

end OrderedSimplexDividedDiff

section Witnesses

private lemma dividedDiff_fin_three (y : Fin 3 → ℚ) (f : ℚ → ℚ) :
    dividedDiff Finset.univ y f =
      f (y 0) * ((y 0 - y 1)⁻¹ * (y 0 - y 2)⁻¹) +
        f (y 1) * ((y 1 - y 0)⁻¹ * (y 1 - y 2)⁻¹) +
        f (y 2) * ((y 2 - y 0)⁻¹ * (y 2 - y 1)⁻¹) := by
  rw [dividedDiff_def, Fin.sum_univ_three, nodalWeight_def, nodalWeight_def, nodalWeight_def]
  have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  rw [h0, h1, h2, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
    Finset.prod_pair (by decide)]

private lemma simplexNodes_fin_two_one (x : ℚ) (h : Fin 2 → ℚ) :
    simplexNodes x h 1 = x + h 0 := by
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, simplexNodes_succ, Fin.castSucc_zero,
    simplexNodes_zero]

private lemma simplexNodes_fin_two_two (x : ℚ) (h : Fin 2 → ℚ) :
    simplexNodes x h 2 = x + h 0 + h 1 := by
  rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, simplexNodes_succ,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, simplexNodes_fin_two_one]

private lemma sum_perm_fin_two (g : Equiv.Perm (Fin 2) → ℚ) :
    ∑ σ : Equiv.Perm (Fin 2), g σ = g 1 + g (Equiv.swap 0 1) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

/-- Active non-vacuity witness on `ℚ` at `n = 2` with distinct positive steps `h = ![1, 2]` and
cubic `f t = t ^ 3` at `x = 1`: the two permuted simplex divided differences are distinct (`7` and
`8`), their sum equals `TauCeti.fwdDiffList (List.ofFn h) f 1 / ∏ i, h i = 15 ≠ 0`, and the
Vandermonde determinant ratio equals `dividedDiff Finset.univ (simplexNodes 1 h) f = 7`. -/
theorem exists_sum_perm_dividedDiff_simplexNodes_rat :
    ∃ (h : Fin 2 → ℚ) (f : ℚ → ℚ),
      (∀ i, 0 < h i) ∧
      h 0 ≠ h 1 ∧
      dividedDiff Finset.univ (simplexNodes 1 h) f ≠
        dividedDiff Finset.univ (simplexNodes 1 (h ∘ Equiv.swap 0 1)) f ∧
      ∑ σ : Equiv.Perm (Fin 2), dividedDiff Finset.univ (simplexNodes 1 (h ∘ σ)) f = 15 ∧
      TauCeti.fwdDiffList (List.ofFn h) f 1 / ∏ i : Fin 2, h i = 15 ∧
      (vandermondeAugmented (simplexNodes 1 h) f).det /
          (vandermondeTranspose (simplexNodes 1 h)).det = 7 := by
  let h : Fin 2 → ℚ := ![1, 2]
  let f : ℚ → ℚ := fun t ↦ t ^ 3
  have hh : ∀ i : Fin 2, 0 < h i :=
    Fin.cases (by norm_num [h]) (Fin.cases (by norm_num [h]) fun i ↦ i.elim0)
  have hrhs : TauCeti.fwdDiffList (List.ofFn h) f 1 / ∏ i : Fin 2, h i = 15 := by
    have hlist : List.ofFn h = [1, 2] := rfl
    have hprod : ∏ i : Fin 2, h i = 2 := by
      rw [Fin.prod_univ_two]
      norm_num [h]
    rw [hlist, hprod, TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_nil]
    norm_num [fwdDiff, f]
  have hd1 : dividedDiff Finset.univ (simplexNodes 1 h) f = 7 := by
    rw [dividedDiff_fin_three, simplexNodes_zero, simplexNodes_fin_two_one,
      simplexNodes_fin_two_two]
    norm_num [h, f]
  have hd2 : dividedDiff Finset.univ (simplexNodes 1 (h ∘ Equiv.swap 0 1)) f = 8 := by
    rw [dividedDiff_fin_three, simplexNodes_zero, simplexNodes_fin_two_one,
      simplexNodes_fin_two_two]
    norm_num [h, f]
  refine ⟨h, f, hh, by norm_num [h], ?_, ?_, hrhs, ?_⟩
  · rw [hd1, hd2]
    norm_num
  · rw [sum_perm_dividedDiff_simplexNodes 1 hh f, hrhs]
  · rw [det_vandermondeAugmented_div_det_eq_dividedDiff (simplexNodes_strictMono 1 hh).injective f,
      hd1]

/-- Sharpness witness on `ℚ` at `n = 2`: when `h = ![1, -1]` (`∀ i, h i ≠ 0`, yet `h 0 + h 1 = 0`
so `h 1 < 0` and the outer simplex nodes collide), the permutation sum of divided differences of
`t ↦ t ^ 3` at `x = 1` equals `8`, whereas `TauCeti.fwdDiffList (List.ofFn h) (· ^ 3) 1 / ∏ i, h i`
equals `6 ≠ 8`. -/
theorem exists_sum_perm_dividedDiff_simplexNodes_ne_rat :
    ∃ (h : Fin 2 → ℚ) (f : ℚ → ℚ),
      (∀ i, h i ≠ 0) ∧
      ∑ i : Fin 2, h i = 0 ∧
      ∑ σ : Equiv.Perm (Fin 2), dividedDiff Finset.univ (simplexNodes 1 (h ∘ σ)) f ≠
        TauCeti.fwdDiffList (List.ofFn h) f 1 / ∏ i : Fin 2, h i := by
  let h : Fin 2 → ℚ := ![1, -1]
  let f : ℚ → ℚ := fun t ↦ t ^ 3
  have hh_ne : ∀ i : Fin 2, h i ≠ 0 :=
    Fin.cases (by norm_num [h]) (Fin.cases (by norm_num [h]) fun i ↦ i.elim0)
  have hsum_zero : ∑ i : Fin 2, h i = 0 := by
    rw [Fin.sum_univ_two]
    norm_num [h]
  have hlhs : ∑ σ : Equiv.Perm (Fin 2), dividedDiff Finset.univ (simplexNodes 1 (h ∘ σ)) f = 8 := by
    rw [sum_perm_fin_two, dividedDiff_fin_three, dividedDiff_fin_three]
    simp only [simplexNodes_zero, simplexNodes_fin_two_one, simplexNodes_fin_two_two]
    norm_num [h, f]
  have hrhs : TauCeti.fwdDiffList (List.ofFn h) f 1 / ∏ i : Fin 2, h i = 6 := by
    have hlist : List.ofFn h = [1, -1] := rfl
    have hprod : ∏ i : Fin 2, h i = -1 := by
      rw [Fin.prod_univ_two]
      norm_num [h]
    rw [hlist, hprod, TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_cons, TauCeti.fwdDiffList_nil]
    norm_num [fwdDiff, f]
  refine ⟨h, f, hh_ne, hsum_zero, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end Witnesses

end FiniteDifference
