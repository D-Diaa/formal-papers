/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Householder Reflections and Permutation Matrices

This module connects rank-one real Householder reflections (`Matrix.householder`) to permutation
matrices (`Equiv.Perm.permMatrix`), proves the tight `n - 1` transposition factorization length
bound on `Equiv.Perm (Fin n)` (and `Fin 5`), and develops entrywise permutation-matrix spacing,
row-argmax binarization, and geometric contraction stability, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Matrix.permEntryDist`: entrywise $\ell_\infty$ distance $\max_{i, j} |A_{ij} - B_{ij}|$ on
  `Matrix (Fin n) (Fin n) ℝ` (`0` when `n = 0`).
* `Matrix.rowArgmaxCol`: first column index in `Fin n` maximizing row `i` of `A`.
* `Matrix.rowArgmaxPermMatrix`: row-argmax binarization matrix with `(i, j)` entry `1` if
  `j = rowArgmaxCol A i` and `0` otherwise.

## Main results

* `Equiv.Perm.permMatrix_swap_eq_householder`, `Equiv.Perm.permMatrix_swap_eq_householder_unit`,
  `Equiv.Perm.permMatrix_swap_mem_unitaryGroup`, `Equiv.Perm.det_permMatrix_swap`,
  `Equiv.Perm.permMatrix_swap_sq`, `Equiv.Perm.permMatrix_swap_mul_self`,
  `Equiv.Perm.exists_householder_eq_permMatrix_of_isSwap`: transposition matrices equal
  `Matrix.householder (e_i - e_j)` (and the unit-vector normalization `(1 / √2) • (e_i - e_j)`),
  yielding orthogonality, determinant `-1`, and involutivity.
* `Equiv.Perm.exists_swapList_length_le`, `Equiv.Perm.exists_swapOrOneList_length_eq`,
  `Equiv.Perm.fin_five_exists_four_swaps`, `Equiv.Perm.fin_five_exists_exact_four_factors`,
  `Matrix.exists_householderList_length_le_of_perm`,
  `Matrix.exists_householderList_length_eq_of_perm`,
  `Matrix.fin_five_permMatrix_eq_prod_four_householder`: every `σ ∈ S_n` factors into `≤ n - 1`
  transpositions (`≤ 4` in `S_5`), giving `≤ n - 1` swap Householder factors (or `n - 1` padded
  by `Matrix.householder 0 = 1`).
* `Matrix.permEntryDist_mul_permMatrix`, `Matrix.permEntryDist_permMatrix_mul`,
  `Matrix.permEntryDist_permMatrix_eq_one_of_ne`, `Matrix.eq_of_permEntryDist_permMatrix_lt_half`,
  `Matrix.rowArgmaxPermMatrix_eq_of_permEntryDist_lt_half`, `Matrix.contraction_seq_le_div`,
  `Matrix.contraction_seq_lt_quarter`, `Matrix.rowArgmaxPermMatrix_eq_of_contraction`:
  permutation-invariant entrywise $\ell_\infty$ metric with unit spacing, exact row-argmax recovery
  on the `1 / 2`-ball, and `< 1 / 4` contraction stability.
* `Equiv.Perm.fin_five_swap_01_permMatrix_eq_householder`,
  `Equiv.Perm.fin_five_cycle_eq_four_swaps`,
  `Matrix.fin_five_cycle_permMatrix_eq_prod_four_householder`,
  `Matrix.fin_five_permEntryDist_witness`, `Matrix.fin_five_rowArgmax_contraction_witness`:
  concrete five-dimensional factorization, spacing, and contraction examples.

## References

* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, 4th ed., Johns Hopkins University
  Press, 2013, `doi:10.56021/9781421407944`, ISBN 978-1-4214-0794-4.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, `doi:10.1017/cbo9781139020411`, ISBN 978-0-521-54823-6.
* Alston S. Householder, *Unitary Triangularization of a Nonsymmetric Matrix*, J. ACM **5** (1958),
  339–342, `doi:10.1145/320941.320947`.
-/

public section

/-! ### 1. Householder reflections and transposition permutation matrices -/

namespace Equiv.Perm

private lemma single_sub_single_ne_zero {I : Type*} [DecidableEq I] {i j : I} (hij : i ≠ j) :
    (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) ≠ 0 := by
  intro h
  have hi := congrArg (fun x : EuclideanSpace ℝ I ↦ x.ofLp i) h
  simp [hij] at hi

private lemma norm_sq_single_sub_single {I : Type*} [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) :
    ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
  set v : EuclideanSpace ℝ I := EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (v.ofLp k) ^ 2) (Finset.mem_univ i),
    ← Finset.add_sum_erase (Finset.univ.erase i) (fun k ↦ (v.ofLp k) ^ 2)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hzero : ∑ k ∈ (Finset.univ.erase i).erase j, (v.ofLp k) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [v, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1]
  rw [hzero, add_zero, show v.ofLp i = 1 by simp [v, hij],
    show v.ofLp j = -1 by simp [v, hij.symm]]
  norm_num

private lemma norm_unitSwapVec_eq_one {I : Type*} [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) :
    ‖(1 / Real.sqrt 2 : ℝ) •
      (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))‖ = 1 := by
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ =
      Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_single_sub_single hij]
  rw [norm_smul, hnorm, Real.norm_of_nonneg (by positivity), one_div,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- For `i ≠ j`, `(Equiv.swap i j).permMatrix ℝ = Matrix.householder (e_i - e_j)`. -/
theorem permMatrix_swap_eq_householder {I : Type*} [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) :
    (Equiv.swap i j).permMatrix ℝ =
      Matrix.householder (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) := by
  set v : EuclideanSpace ℝ I := EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)
  ext a b
  rw [Matrix.householder_apply, ite_eq_right_iff.mpr fun h ↦ absurd h
    (single_sub_single_ne_zero hij), norm_sq_single_sub_single hij]
  rw [show (2 / 2 : ℝ) • (v.ofLp a * star (v.ofLp b)) = v.ofLp a * v.ofLp b by
    rw [div_self two_ne_zero, one_smul, star_trivial]]
  change (Equiv.swap i j).toPEquiv.toMatrix a b = (1 : Matrix I I ℝ) a b - v.ofLp a * v.ofLp b
  have hva : v.ofLp a = (if a = i then (1 : ℝ) else 0) - (if a = j then 1 else 0) := by simp [v]
  have hvb : v.ofLp b = (if b = i then (1 : ℝ) else 0) - (if b = j then 1 else 0) := by simp [v]
  rw [hva, hvb, Matrix.one_apply, PEquiv.toMatrix_apply]
  simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases hai : a = i
  · rw [hai, Equiv.swap_apply_left]
    by_cases hbi : b = i
    · rw [hbi]
      simp [hij, hij.symm]
    · by_cases hbj : b = j
      · rw [hbj]
        simp [hij, hij.symm]
      · simp [hij, hbi, hbj, Ne.symm hbi, Ne.symm hbj]
  · by_cases haj : a = j
    · rw [haj, Equiv.swap_apply_right]
      by_cases hbi : b = i
      · rw [hbi]
        simp [hij, hij.symm]
      · by_cases hbj : b = j
        · rw [hbj]
          simp [hij, hij.symm]
        · simp [hij.symm, hbi, hbj, Ne.symm hbi, Ne.symm hbj]
    · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
      simp [hai, haj]

/-- Normalized unit-vector form: `(Equiv.swap i j).permMatrix ℝ` equals
`Matrix.householder ((1 / √2) • (e_i - e_j))`. -/
theorem permMatrix_swap_eq_householder_unit {I : Type*} [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) :
    (Equiv.swap i j).permMatrix ℝ =
      Matrix.householder ((1 / Real.sqrt 2 : ℝ) •
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))) := by
  rw [Matrix.householder_smul (by positivity), permMatrix_swap_eq_householder hij]

/-- Every transposition permutation matrix belongs to `Matrix.unitaryGroup I ℝ`. -/
theorem permMatrix_swap_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) : (Equiv.swap i j).permMatrix ℝ ∈ Matrix.unitaryGroup I ℝ := by
  rw [permMatrix_swap_eq_householder hij]
  exact Matrix.householder_mem_unitaryGroup _

/-- For `i ≠ j`, `(Equiv.swap i j).permMatrix ℝ` has determinant `-1`. -/
theorem det_permMatrix_swap {I : Type*} [Fintype I] [DecidableEq I] {i j : I} (hij : i ≠ j) :
    ((Equiv.swap i j).permMatrix ℝ).det = -1 := by
  rw [permMatrix_swap_eq_householder hij]
  exact Matrix.det_householder_of_ne_zero (single_sub_single_ne_zero hij)

/-- Every transposition permutation matrix squares to `1`. -/
theorem permMatrix_swap_sq {I : Type*} [Fintype I] [DecidableEq I] {i j : I} (hij : i ≠ j) :
    (Equiv.swap i j).permMatrix ℝ ^ 2 = 1 := by
  rw [permMatrix_swap_eq_householder hij]
  exact Matrix.householder_sq _

/-- Every transposition permutation matrix satisfies `P * P = 1`. -/
theorem permMatrix_swap_mul_self {I : Type*} [Fintype I] [DecidableEq I] {i j : I} (hij : i ≠ j) :
    (Equiv.swap i j).permMatrix ℝ * (Equiv.swap i j).permMatrix ℝ = 1 := by
  rw [permMatrix_swap_eq_householder hij]
  exact Matrix.householder_mul_self _

/-- Every transposition `g : Equiv.Perm I` equals `Matrix.householder v` for a unit vector `v`. -/
theorem exists_householder_eq_permMatrix_of_isSwap {I : Type*} [Fintype I] [DecidableEq I]
    {g : Equiv.Perm I} (hg : g.IsSwap) :
    ∃ v : EuclideanSpace ℝ I, v ≠ 0 ∧ ‖v‖ = 1 ∧ g.permMatrix ℝ = Matrix.householder v := by
  rcases hg with ⟨i, j, hij, rfl⟩
  let v : EuclideanSpace ℝ I :=
    (1 / Real.sqrt 2 : ℝ) • (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ))
  have hv_norm : ‖v‖ = 1 := norm_unitSwapVec_eq_one hij
  exact ⟨v, norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero), hv_norm,
    permMatrix_swap_eq_householder_unit hij⟩

/-! ### 2. Transposition factorization length bound in `S_n` and `S_5` -/

private lemma decomposeFin_symm_eq_swap_mul {n : ℕ} (p : Fin (n + 1)) (e : Equiv.Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (p, e) =
      Equiv.swap 0 p * Equiv.Perm.decomposeFin.symm (0, e) := by
  ext x
  cases x using Fin.cases <;> simp

private lemma decomposeFin_symm_zero_swap {n : ℕ} (a b : Fin n) :
    Equiv.Perm.decomposeFin.symm (0, Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext x
  cases x using Fin.cases with
  | zero =>
    rw [Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm]
  | succ y =>
    simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.coe_refl, id_eq]
    rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.succ_inj]

private lemma list_prod_decomposeFin_symm_zero {n : ℕ} (l : List (Equiv.Perm (Fin n))) :
    (l.map fun g ↦ Equiv.Perm.decomposeFin.symm (0, g)).prod =
      Equiv.Perm.decomposeFin.symm (0, l.prod) := by
  induction l with
  | nil => ext x; simp
  | cons g gs ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    ext x
    cases x using Fin.cases <;> simp

/-- Every permutation `σ : Equiv.Perm (Fin n)` factors into at most `n - 1` transpositions. -/
theorem exists_swapList_length_le :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)),
      ∃ l : List (Equiv.Perm (Fin n)), l.length ≤ n - 1 ∧ l.prod = σ ∧ ∀ g ∈ l, g.IsSwap
  | 0, σ => ⟨[], by simp, by simp [Subsingleton.elim σ 1], fun _ h ↦ by simp at h⟩
  | n + 1, σ => by
    -- Step 1: Decompose `σ` via `decomposeFin` into `(p, e)` with `p = σ 0` and `e : Perm (Fin n)`.
    let pe := Equiv.Perm.decomposeFin σ
    have hpe : Equiv.Perm.decomposeFin.symm pe = σ := Equiv.Perm.decomposeFin.symm_apply_apply σ
    obtain ⟨l, hl_len, hl_prod, hl_swap⟩ := exists_swapList_length_le pe.2
    -- Step 2: Lift the inductive swap list of `pe.2` along `Fin.succ`.
    let f : Equiv.Perm (Fin n) → Equiv.Perm (Fin (n + 1)) :=
      fun g ↦ Equiv.Perm.decomposeFin.symm (0, g)
    have hf_swap : ∀ g ∈ l.map f, g.IsSwap := by
      intro g' hg'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
      obtain ⟨a, b, hab, rfl⟩ := hl_swap g hg
      exact ⟨a.succ, b.succ, fun h ↦ hab (Fin.succ_inj.mp h), decomposeFin_symm_zero_swap a b⟩
    have hf_prod : (l.map f).prod = f pe.2 := by
      simpa [f, hl_prod] using list_prod_decomposeFin_symm_zero l
    -- Step 3: Prepend `Equiv.swap 0 pe.1` only when `pe.1 ≠ 0`.
    by_cases hp0 : pe.1 = 0
    · refine ⟨l.map f, by simpa [List.length_map] using Nat.le_trans hl_len (Nat.sub_le n 1),
        ?_, hf_swap⟩
      rw [hf_prod, ← hpe]
      change f pe.2 = Equiv.Perm.decomposeFin.symm (pe.1, pe.2)
      rw [hp0]
    · have hn : 1 ≤ n := by
        by_contra hn0
        have hlt := pe.1.isLt
        exact hp0 (Fin.ext (by omega))
      refine ⟨Equiv.swap 0 pe.1 :: l.map f, by simp [List.length_map]; omega, ?_, ?_⟩
      · rw [List.prod_cons, hf_prod, ← hpe]
        exact (decomposeFin_symm_eq_swap_mul pe.1 pe.2).symm
      · intro g hg
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact ⟨0, pe.1, Ne.symm hp0, rfl⟩
        · exact hf_swap g hg'

/-- Padding with `1` yields an exact `(n - 1)`-element list from `{1} ∪ {swap i j}` multiplying
to `σ : Equiv.Perm (Fin n)`. -/
theorem exists_swapOrOneList_length_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ l : List (Equiv.Perm (Fin n)),
      l.length = n - 1 ∧ l.prod = σ ∧ ∀ g ∈ l, g = 1 ∨ g.IsSwap := by
  obtain ⟨l, hl_len, hl_prod, hl_swap⟩ := exists_swapList_length_le σ
  refine ⟨l ++ List.replicate (n - 1 - l.length) 1, by simp [hl_len], by simp [hl_prod], ?_⟩
  intro g hg
  rcases List.mem_append.mp hg with h1 | h2
  · exact Or.inr (hl_swap g h1)
  · exact Or.inl (List.eq_of_mem_replicate h2)

/-- Specialization to `S_5`: every permutation in `Fin 5` is a product of `≤ 4` swaps. -/
theorem fin_five_exists_four_swaps (σ : Equiv.Perm (Fin 5)) :
    ∃ l : List (Equiv.Perm (Fin 5)), l.length ≤ 4 ∧ l.prod = σ ∧ ∀ g ∈ l, g.IsSwap :=
  exists_swapList_length_le σ

/-- Specialization to `S_5`: every permutation in `Fin 5` factors into `4` elements of
`{1} ∪ {swap i j}`. -/
theorem fin_five_exists_exact_four_factors (σ : Equiv.Perm (Fin 5)) :
    ∃ l : List (Equiv.Perm (Fin 5)), l.length = 4 ∧ l.prod = σ ∧ ∀ g ∈ l, g = 1 ∨ g.IsSwap :=
  exists_swapOrOneList_length_eq σ

end Equiv.Perm

namespace Matrix

private lemma permMatrix_list_prod {n : ℕ} (l : List (Equiv.Perm (Fin n))) :
    (l.prod).permMatrix ℝ = (l.reverse.map fun g ↦ g.permMatrix ℝ).prod := by
  induction l with
  | nil => simp
  | cons g gs ih =>
    rw [List.prod_cons, permMatrix_mul, ih, List.reverse_cons, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton]

private lemma exists_householderList_of_swapList {n : ℕ} (l : List (Equiv.Perm (Fin n)))
    (hl : ∀ g ∈ l, g.IsSwap) :
    ∃ vs : List (EuclideanSpace ℝ (Fin n)), vs.length = l.length ∧
      (∀ v ∈ vs, ∃ i j : Fin n, i ≠ j ∧ v = (1 / Real.sqrt 2 : ℝ) •
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) ∧ ‖v‖ = 1) ∧
      vs.map Matrix.householder = l.map fun g ↦ g.permMatrix ℝ := by
  induction l with
  | nil => exact ⟨[], rfl, fun _ h ↦ by simp at h, rfl⟩
  | cons g gs ih =>
    obtain ⟨i, j, hij, rfl⟩ := hl g (by simp)
    obtain ⟨vs, hlen, hvs, hmap⟩ := ih fun x hx ↦ hl x (by simp [hx])
    refine ⟨((1 / Real.sqrt 2 : ℝ) • (EuclideanSpace.single i (1 : ℝ) -
      EuclideanSpace.single j (1 : ℝ))) :: vs, by simp [hlen], fun w hw ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨i, j, hij, rfl, Equiv.Perm.norm_unitSwapVec_eq_one hij⟩
      · exact hvs w hw'
    · rw [List.map_cons, List.map_cons, hmap, Equiv.Perm.permMatrix_swap_eq_householder_unit hij]

/-- Every `n × n` real permutation matrix factors into `≤ n - 1` swap Householder reflections. -/
theorem exists_householderList_length_le_of_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ vs : List (EuclideanSpace ℝ (Fin n)), vs.length ≤ n - 1 ∧
      (∀ v ∈ vs, ∃ i j : Fin n, i ≠ j ∧ v = (1 / Real.sqrt 2 : ℝ) •
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) ∧ ‖v‖ = 1) ∧
      (vs.map Matrix.householder).prod = σ.permMatrix ℝ := by
  obtain ⟨l, hl_len, hl_prod, hl_swap⟩ := Equiv.Perm.exists_swapList_length_le σ
  obtain ⟨vs, hvs_len, hvs_prop, hvs_map⟩ :=
    exists_householderList_of_swapList l.reverse fun g hg ↦ hl_swap g (List.mem_reverse.mp hg)
  refine ⟨vs, by simpa [hvs_len] using hl_len, hvs_prop, ?_⟩
  rw [hvs_map, ← permMatrix_list_prod, hl_prod]

/-- Exact `(n - 1)`-slot Householder factorization of `σ.permMatrix ℝ` (unused slots `0`). -/
theorem exists_householderList_length_eq_of_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ vs : List (EuclideanSpace ℝ (Fin n)), vs.length = n - 1 ∧
      (∀ v ∈ vs, v = 0 ∨ ∃ i j : Fin n, i ≠ j ∧ v = (1 / Real.sqrt 2 : ℝ) •
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) ∧ ‖v‖ = 1) ∧
      (vs.map Matrix.householder).prod = σ.permMatrix ℝ := by
  obtain ⟨vs, hlen, hvs, hprod⟩ := exists_householderList_length_le_of_perm σ
  refine ⟨vs ++ List.replicate (n - 1 - vs.length) 0, by simp [hlen], ?_, ?_⟩
  · intro v hv
    rcases List.mem_append.mp hv with h1 | h2
    exacts [Or.inr (hvs v h1), Or.inl (List.eq_of_mem_replicate h2)]
  · simp [List.map_replicate, Matrix.householder_zero, hprod]

/-- Specialization to `Fin 5`: every `5 × 5` permutation matrix is a product of `4` Householder
reflections (with unused slots set to `Matrix.householder 0 = 1`). -/
theorem fin_five_permMatrix_eq_prod_four_householder (σ : Equiv.Perm (Fin 5)) :
    ∃ vs : List (EuclideanSpace ℝ (Fin 5)), vs.length = 4 ∧
      (∀ v ∈ vs, v = 0 ∨ ∃ i j : Fin 5, i ≠ j ∧ v = (1 / Real.sqrt 2 : ℝ) •
        (EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)) ∧ ‖v‖ = 1) ∧
      (vs.map Matrix.householder).prod = σ.permMatrix ℝ :=
  exists_householderList_length_eq_of_perm σ

/-! ### 3. Permutation-matrix spacing, row-argmax binarization, and contraction stability -/

/-- Entrywise $\ell_\infty$ distance $\max_{i, j} |A_{ij} - B_{ij}|$ (`0` when `n = 0`). -/
@[expose] noncomputable def permEntryDist {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : 0 < n then (Finset.univ : Finset (Fin n × Fin n)).sup'
    ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩ fun p ↦ |A p.1 p.2 - B p.1 p.2| else 0

/-- Definitional formula for `Matrix.permEntryDist`. -/
theorem permEntryDist_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    permEntryDist A B = if h : 0 < n then (Finset.univ : Finset (Fin n × Fin n)).sup'
      ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩ fun p ↦ |A p.1 p.2 - B p.1 p.2| else 0 := by rfl

private lemma permEntryDist_of_not_pos {n : ℕ} (h : ¬ 0 < n) (A B : Matrix (Fin n) (Fin n) ℝ) :
    permEntryDist A B = 0 := by simp [permEntryDist_def, h]

/-- On `0 × 0` matrices, `Matrix.permEntryDist` vanishes identically. -/
@[simp, grind =] theorem permEntryDist_zero_dim (A B : Matrix (Fin 0) (Fin 0) ℝ) :
    permEntryDist A B = 0 := by simp [permEntryDist_def]

/-- When `[NeZero n]`, `Matrix.permEntryDist` equals `Finset.sup'` over `Fin n × Fin n`. -/
theorem permEntryDist_eq_sup' {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) :
    permEntryDist A B = (Finset.univ : Finset (Fin n × Fin n)).sup'
      Finset.univ_nonempty fun p ↦ |A p.1 p.2 - B p.1 p.2| := by
  simp [permEntryDist_def, Nat.pos_of_ne_zero (NeZero.ne n)]

/-- `Matrix.permEntryDist` is always nonnegative. -/
theorem permEntryDist_nonneg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ permEntryDist A B := by
  rw [permEntryDist_def]
  split_ifs with h
  · exact le_trans (abs_nonneg _) (Finset.le_sup'
      (fun p : Fin n × Fin n ↦ |A p.1 p.2 - B p.1 p.2|) (Finset.mem_univ (⟨0, h⟩, ⟨0, h⟩)))
  · exact le_rfl

/-- Every entrywise difference `|A i j - B i j|` is bounded above by `permEntryDist A B`. -/
theorem abs_sub_le_permEntryDist {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j - B i j| ≤ permEntryDist A B := by
  simp only [permEntryDist_def, i.pos, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin n × Fin n ↦ |A p.1 p.2 - B p.1 p.2|) (Finset.mem_univ (i, j))

/-- Characterization of `permEntryDist A B ≤ r` for `NeZero n`. -/
theorem permEntryDist_le_iff {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    permEntryDist A B ≤ r ↔ ∀ i j : Fin n, |A i j - B i j| ≤ r := by
  rw [permEntryDist_eq_sup', Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- Characterization of `permEntryDist A B < r` for `NeZero n`. -/
theorem permEntryDist_lt_iff {n : ℕ} [NeZero n] (A B : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    permEntryDist A B < r ↔ ∀ i j : Fin n, |A i j - B i j| < r := by
  rw [permEntryDist_eq_sup', Finset.sup'_lt_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h p _ ↦ h p.1 p.2⟩

/-- `permEntryDist A A = 0`. -/
@[simp, grind =] theorem permEntryDist_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    permEntryDist A A = 0 := by
  by_cases h : 0 < n
  · have : NeZero n := ⟨h.ne'⟩
    exact le_antisymm ((permEntryDist_le_iff A A 0).mpr fun i j ↦ by simp)
      (permEntryDist_nonneg A A)
  · exact permEntryDist_of_not_pos h A A

/-- `permEntryDist A B = 0 ↔ A = B`. -/
@[simp] theorem permEntryDist_eq_zero_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    permEntryDist A B = 0 ↔ A = B := by
  refine ⟨fun hdist ↦ ?_, by rintro rfl; exact permEntryDist_self A⟩
  ext i j
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (hdist ▸ abs_sub_le_permEntryDist A B i j))

/-- Symmetry of `Matrix.permEntryDist`. -/
theorem permEntryDist_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    permEntryDist A B = permEntryDist B A := by
  rw [permEntryDist_def, permEntryDist_def]
  split_ifs
  exacts [congrArg _ (funext fun p ↦ abs_sub_comm _ _), rfl]

/-- Triangle inequality for `Matrix.permEntryDist`. -/
theorem permEntryDist_triangle {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    permEntryDist A C ≤ permEntryDist A B + permEntryDist B C := by
  by_cases h : 0 < n
  · have : NeZero n := ⟨h.ne'⟩
    rw [permEntryDist_le_iff]
    intro i j
    exact (abs_sub_le (A i j) (B i j) (C i j)).trans
      (add_le_add (abs_sub_le_permEntryDist A B i j) (abs_sub_le_permEntryDist B C i j))
  · simp [permEntryDist_of_not_pos h]

private lemma permEntryDist_submatrix_perm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (r c : Equiv.Perm (Fin n)) :
    permEntryDist (A.submatrix r c) (B.submatrix r c) = permEntryDist A B := by
  by_cases h : 0 < n
  · have : NeZero n := ⟨h.ne'⟩
    refine le_antisymm ?_ ?_
    · rw [permEntryDist_le_iff]
      intro i j
      exact abs_sub_le_permEntryDist A B (r i) (c j)
    · rw [permEntryDist_le_iff]
      intro i j
      simpa using abs_sub_le_permEntryDist (A.submatrix r c) (B.submatrix r c) (r.symm i)
        (c.symm j)
  · simp [permEntryDist_of_not_pos h]

/-- Right-multiplication by any permutation matrix preserves `Matrix.permEntryDist`. -/
theorem permEntryDist_mul_permMatrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) :
    permEntryDist (A * σ.permMatrix ℝ) (B * σ.permMatrix ℝ) = permEntryDist A B := by
  simpa [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv] using
    permEntryDist_submatrix_perm A B (Equiv.refl (Fin n)) σ.symm

/-- Left-multiplication by any permutation matrix preserves `Matrix.permEntryDist`. -/
theorem permEntryDist_permMatrix_mul {n : ℕ} (σ : Equiv.Perm (Fin n))
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    permEntryDist (σ.permMatrix ℝ * A) (σ.permMatrix ℝ * B) = permEntryDist A B := by
  simpa [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul] using
    permEntryDist_submatrix_perm A B σ (Equiv.refl (Fin n))

private lemma permMatrix_apply_eq_ite {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    σ.permMatrix ℝ i j = if j = σ i then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Any two permutation matrices have `permEntryDist` at most `1`. -/
theorem permEntryDist_permMatrix_le_one {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permEntryDist (σ.permMatrix ℝ) (τ.permMatrix ℝ) ≤ 1 := by
  by_cases h : 0 < n
  · have : NeZero n := ⟨h.ne'⟩
    rw [permEntryDist_le_iff]
    intro i j
    rw [permMatrix_apply_eq_ite, permMatrix_apply_eq_ite]
    split_ifs <;> norm_num
  · rw [permEntryDist_of_not_pos h]
    exact zero_le_one

/-- Distinct permutation matrices (`σ ≠ τ`) are at exact entrywise distance `1`. -/
theorem permEntryDist_permMatrix_eq_one_of_ne {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : σ ≠ τ) :
    permEntryDist (σ.permMatrix ℝ) (τ.permMatrix ℝ) = 1 := by
  have hne : ∃ i : Fin n, σ i ≠ τ i := by
    by_contra hall
    push Not at hall
    exact h (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hne
  refine le_antisymm (permEntryDist_permMatrix_le_one σ τ) ?_
  have hentry := abs_sub_le_permEntryDist (σ.permMatrix ℝ) (τ.permMatrix ℝ) i (σ i)
  rw [permMatrix_apply_eq_ite, permMatrix_apply_eq_ite] at hentry
  simpa [hi] using hentry

/-- Exact entrywise distance between permutation matrices: `0` if `σ = τ` and `1` otherwise. -/
theorem permEntryDist_permMatrix_eq_ite {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permEntryDist (σ.permMatrix ℝ) (τ.permMatrix ℝ) = if σ = τ then 0 else 1 := by
  split_ifs with h
  exacts [h ▸ permEntryDist_self _, permEntryDist_permMatrix_eq_one_of_ne h]

/-- Uniqueness on the `1 / 2`-ball: at most one permutation matrix lies `< 1 / 2` from `A`. -/
theorem eq_of_permEntryDist_permMatrix_lt_half {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {σ τ : Equiv.Perm (Fin n)} (hσ : permEntryDist A (σ.permMatrix ℝ) < 1 / 2)
    (hτ : permEntryDist A (τ.permMatrix ℝ) < 1 / 2) : σ = τ := by
  by_contra hne
  have htri := permEntryDist_triangle (σ.permMatrix ℝ) A (τ.permMatrix ℝ)
  rw [permEntryDist_comm (σ.permMatrix ℝ) A, permEntryDist_permMatrix_eq_one_of_ne hne] at htri
  linarith

/-- Argmax column index in row `i` of `A` (tie-broken by first index in `Fin n`). -/
@[expose] noncomputable def rowArgmaxCol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Fin n :=
  ((List.finRange n).argmax (A i)).getD i

/-- Definitional formula for `Matrix.rowArgmaxCol`. -/
theorem rowArgmaxCol_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowArgmaxCol A i = ((List.finRange n).argmax (A i)).getD i := by rfl

/-- Maximality of `Matrix.rowArgmaxCol`: `A i j ≤ A i (rowArgmaxCol A i)` for all `j`. -/
theorem le_apply_rowArgmaxCol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    A i j ≤ A i (rowArgmaxCol A i) := by
  have hne : List.finRange n ≠ [] := List.ne_nil_of_mem (List.mem_finRange i)
  cases harg : (List.finRange n).argmax (A i) with
  | none => exact absurd (List.argmax_eq_none.mp harg) hne
  | some k =>
    have hcol : rowArgmaxCol A i = k := by simp [rowArgmaxCol_def, harg]
    rw [hcol]
    exact List.le_of_mem_argmax (List.mem_finRange j) harg

/-- If column `k` strictly dominates all other entries in row `i`, then `rowArgmaxCol A i = k`. -/
theorem rowArgmaxCol_eq_of_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {i k : Fin n}
    (hk : ∀ j ≠ k, A i j < A i k) : rowArgmaxCol A i = k := by
  by_contra hne
  exact not_le_of_gt (hk (rowArgmaxCol A i) hne) (le_apply_rowArgmaxCol A i k)

/-- Row-argmax binarization of `A`: entry `(i, j)` is `1` if `j = rowArgmaxCol A i`, else `0`. -/
@[expose] noncomputable def rowArgmaxPermMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if j = rowArgmaxCol A i then 1 else 0

/-- Definitional formula for `Matrix.rowArgmaxPermMatrix`. -/
theorem rowArgmaxPermMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    rowArgmaxPermMatrix A = Matrix.of fun i j ↦ if j = rowArgmaxCol A i then 1 else 0 := by rfl

/-- Entrywise formula for `Matrix.rowArgmaxPermMatrix`. -/
@[simp, grind =] theorem rowArgmaxPermMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : rowArgmaxPermMatrix A i j = if j = rowArgmaxCol A i then 1 else 0 := by rfl

/-- If `permEntryDist A (σ.permMatrix ℝ) < 1 / 2`, then `A i (σ i) > 1 / 2` and `A i j < 1 / 2`
for every `j ≠ σ i`. -/
theorem permMatrix_row_gap_of_permEntryDist_lt_half {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} (hA : permEntryDist A (σ.permMatrix ℝ) < 1 / 2) (i : Fin n) :
    1 / 2 < A i (σ i) ∧ ∀ j ≠ σ i, A i j < 1 / 2 := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · have h := lt_of_le_of_lt (abs_sub_le_permEntryDist A (σ.permMatrix ℝ) i (σ i)) hA
    rw [permMatrix_apply_eq_ite] at h
    simp only [↓reduceIte, abs_sub_lt_iff] at h
    linarith
  · have h := lt_of_le_of_lt (abs_sub_le_permEntryDist A (σ.permMatrix ℝ) i j) hA
    rw [permMatrix_apply_eq_ite] at h
    simp only [hj, ↓reduceIte, sub_zero, abs_lt] at h
    exact h.2

/-- Exact row-argmax column recovery when `permEntryDist A (σ.permMatrix ℝ) < 1 / 2`. -/
theorem rowArgmaxCol_eq_of_permEntryDist_lt_half {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} (hA : permEntryDist A (σ.permMatrix ℝ) < 1 / 2) (i : Fin n) :
    rowArgmaxCol A i = σ i := by
  obtain ⟨hgt, hlt⟩ := permMatrix_row_gap_of_permEntryDist_lt_half hA i
  exact rowArgmaxCol_eq_of_lt fun j hj ↦ lt_trans (hlt j hj) hgt

/-- Exact row-argmax absorption: `permEntryDist A (σ.permMatrix ℝ) < 1 / 2` implies
`rowArgmaxPermMatrix A = σ.permMatrix ℝ`. -/
theorem rowArgmaxPermMatrix_eq_of_permEntryDist_lt_half {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n)} (hA : permEntryDist A (σ.permMatrix ℝ) < 1 / 2) :
    rowArgmaxPermMatrix A = σ.permMatrix ℝ := by
  ext i j
  rw [rowArgmaxPermMatrix_apply, permMatrix_apply_eq_ite,
    rowArgmaxCol_eq_of_permEntryDist_lt_half hA i]

/-- Every permutation matrix is a fixed point of `Matrix.rowArgmaxPermMatrix`. -/
@[simp] theorem rowArgmaxPermMatrix_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rowArgmaxPermMatrix (σ.permMatrix ℝ) = σ.permMatrix ℝ :=
  rowArgmaxPermMatrix_eq_of_permEntryDist_lt_half (by simp)

/-- Invariant bound for `e (t + 1) ≤ lam * e t + δ` (`0 ≤ lam < 1`, `e 0 ≤ δ / (1 - lam)`). -/
theorem contraction_seq_le_div {e : ℕ → ℝ} {lam δ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (h0 : e 0 ≤ δ / (1 - lam))
    (hstep : ∀ t, e (t + 1) ≤ lam * e t + δ) (t : ℕ) : e t ≤ δ / (1 - lam) := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    have hne : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.ne'
    have hdiv : lam * (δ / (1 - lam)) + δ = δ / (1 - lam) := by
      field_simp [hne]
      ring
    exact (hstep t).trans (hdiv ▸ add_le_add (mul_le_mul_of_nonneg_left ih hlam0) le_rfl)

/-- Under `0 ≤ lam < 1`, `δ < (1 - lam) / 4`, `e 0 ≤ δ / (1 - lam)`, and
`e (t + 1) ≤ lam * e t + δ`, every iterate satisfies `e t < 1 / 4`. -/
theorem contraction_seq_lt_quarter_of_init_le {e : ℕ → ℝ} {lam δ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hδ1 : δ < (1 - lam) / 4)
    (h0 : e 0 ≤ δ / (1 - lam)) (hstep : ∀ t, e (t + 1) ≤ lam * e t + δ) (t : ℕ) :
    e t < 1 / 4 :=
  lt_of_le_of_lt (contraction_seq_le_div hlam0 hlam1 h0 hstep t)
    ((div_lt_iff₀ (sub_pos.mpr hlam1)).mpr (by linarith))

/-- Under `e 0 = 0`, `0 ≤ δ < (1 - lam) / 4`, `0 ≤ lam < 1`, and `e (t + 1) ≤ lam * e t + δ`,
every iterate satisfies `e t < 1 / 4`. -/
theorem contraction_seq_lt_quarter {e : ℕ → ℝ} {lam δ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < (1 - lam) / 4)
    (h0 : e 0 = 0) (hstep : ∀ t, e (t + 1) ≤ lam * e t + δ) (t : ℕ) : e t < 1 / 4 :=
  contraction_seq_lt_quarter_of_init_le hlam0 hlam1 hδ1
    (by rw [h0]; exact div_nonneg hδ0 (sub_nonneg.mpr hlam1.le)) hstep t

/-- Under the hypotheses of `contraction_seq_lt_quarter`, every iterate gives `e t < 1 / 2`. -/
theorem contraction_seq_lt_half {e : ℕ → ℝ} {lam δ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < (1 - lam) / 4)
    (h0 : e 0 = 0) (hstep : ∀ t, e (t + 1) ≤ lam * e t + δ) (t : ℕ) : e t < 1 / 2 :=
  lt_trans (contraction_seq_lt_quarter hlam0 hlam1 hδ0 hδ1 h0 hstep t) (by norm_num)

/-- Matrix contraction stability with row-argmax absorption along contractive sequences. -/
theorem rowArgmaxPermMatrix_eq_of_contraction {n : ℕ}
    {X : ℕ → Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)} {lam δ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hδ1 : δ < (1 - lam) / 4)
    (h0 : permEntryDist (X 0) (σ.permMatrix ℝ) ≤ δ / (1 - lam))
    (hstep : ∀ t, permEntryDist (X (t + 1)) (σ.permMatrix ℝ) ≤
      lam * permEntryDist (X t) (σ.permMatrix ℝ) + δ) (t : ℕ) :
    rowArgmaxPermMatrix (X t) = σ.permMatrix ℝ :=
  rowArgmaxPermMatrix_eq_of_permEntryDist_lt_half <|
    lt_trans (contraction_seq_lt_quarter_of_init_le
      (e := fun k ↦ permEntryDist (X k) (σ.permMatrix ℝ)) hlam0 hlam1 hδ1 h0 hstep t)
      (by norm_num)

end Matrix

/-! ### 4. Concrete non-vacuity witnesses on `Fin 5` -/

namespace Equiv.Perm

/-- Concrete witness in `S_5`: `(Equiv.swap (0 : Fin 5) 1).permMatrix ℝ = H(e_0 - e_1)`
with determinant `-1`. -/
theorem fin_five_swap_01_permMatrix_eq_householder :
    (Equiv.swap (0 : Fin 5) 1).permMatrix ℝ =
      Matrix.householder (EuclideanSpace.single (0 : Fin 5) 1 - EuclideanSpace.single 1 1) ∧
      ((Equiv.swap (0 : Fin 5) 1).permMatrix ℝ).det = -1 :=
  ⟨permMatrix_swap_eq_householder (by decide), det_permMatrix_swap (by decide)⟩

/-- Concrete 5-cycle witness in `S_5`: `finRotate 5` is a product of `4` transpositions. -/
theorem fin_five_cycle_eq_four_swaps :
    finRotate 5 =
      [Equiv.swap (0 : Fin 5) 1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 3 4].prod ∧
      ∀ g ∈ [Equiv.swap (0 : Fin 5) 1, Equiv.swap 1 2, Equiv.swap 2 3, Equiv.swap 3 4],
        g.IsSwap := by
  refine ⟨by ext i; fin_cases i <;> simp [Equiv.swap_apply_def], fun g hg ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨_, _, by decide, rfl⟩

end Equiv.Perm

namespace Matrix

/-- Concrete Householder factorization of `(finRotate 5).permMatrix ℝ` into `4` reflections. -/
theorem fin_five_cycle_permMatrix_eq_prod_four_householder :
    (finRotate 5).permMatrix ℝ =
      Matrix.householder (EuclideanSpace.single (3 : Fin 5) 1 - EuclideanSpace.single 4 1) *
      Matrix.householder (EuclideanSpace.single (2 : Fin 5) 1 - EuclideanSpace.single 3 1) *
      Matrix.householder (EuclideanSpace.single (1 : Fin 5) 1 - EuclideanSpace.single 2 1) *
      Matrix.householder (EuclideanSpace.single (0 : Fin 5) 1 - EuclideanSpace.single 1 1) := by
  rw [Equiv.Perm.fin_five_cycle_eq_four_swaps.1, List.prod_cons, List.prod_cons,
    List.prod_cons, List.prod_cons, List.prod_nil, mul_one]
  simp only [permMatrix_mul,
    Equiv.Perm.permMatrix_swap_eq_householder (by decide : (0 : Fin 5) ≠ 1),
    Equiv.Perm.permMatrix_swap_eq_householder (by decide : (1 : Fin 5) ≠ 2),
    Equiv.Perm.permMatrix_swap_eq_householder (by decide : (2 : Fin 5) ≠ 3),
    Equiv.Perm.permMatrix_swap_eq_householder (by decide : (3 : Fin 5) ≠ 4)]

/-- Concrete separation witness on `Fin 5`:
`permEntryDist 1 ((Equiv.swap 0 1).permMatrix ℝ) = 1`. -/
theorem fin_five_permEntryDist_witness :
    permEntryDist ((1 : Equiv.Perm (Fin 5)).permMatrix ℝ)
      ((Equiv.swap (0 : Fin 5) 1).permMatrix ℝ) = 1 :=
  permEntryDist_permMatrix_eq_one_of_ne fun h ↦ by
    have h0 := Equiv.ext_iff.mp h 0
    simp at h0

/-- Concrete contraction + argmax recovery witness on `Fin 5` along `λ = 1 / 2`, `δ = 1 / 16`. -/
theorem fin_five_rowArgmax_contraction_witness :
    ∀ t : ℕ,
      let X : ℕ → Matrix (Fin 5) (Fin 5) ℝ := fun k ↦ (finRotate 5).permMatrix ℝ +
        ((1 / 8 : ℝ) * (1 - (1 / 2 : ℝ) ^ k)) • (1 : Matrix (Fin 5) (Fin 5) ℝ)
      permEntryDist (X t) ((finRotate 5).permMatrix ℝ) < 1 / 4 ∧
        rowArgmaxPermMatrix (X t) = (finRotate 5).permMatrix ℝ := by
  intro t X
  have hdist : ∀ k, permEntryDist (X k) ((finRotate 5).permMatrix ℝ) =
      (1 / 8 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) := fun k ↦ by
    have hc : 0 ≤ (1 / 8 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) := by
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    refine le_antisymm ((permEntryDist_le_iff _ _ _).mpr fun i j ↦ ?_) ?_
    · have h : X k i j - (finRotate 5).permMatrix ℝ i j = if i = j then
          (1 / 8 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) else 0 := by
        simp [X, Matrix.one_apply]
      rw [h]
      split_ifs
      exacts [(abs_of_nonneg hc).le, by simpa using hc]
    · have h00 := abs_sub_le_permEntryDist (X k) ((finRotate 5).permMatrix ℝ) 0 0
      rwa [show X k 0 0 - (finRotate 5).permMatrix ℝ 0 0 =
        (1 / 8 : ℝ) * (1 - (1 / 2 : ℝ) ^ k) by simp [X], abs_of_nonneg hc] at h00
  have hstep : ∀ k, permEntryDist (X (k + 1)) ((finRotate 5).permMatrix ℝ) ≤
      (1 / 2 : ℝ) * permEntryDist (X k) ((finRotate 5).permMatrix ℝ) + (1 / 16 : ℝ) := by
    intro k
    rw [hdist (k + 1), hdist k, pow_succ']
    linarith
  have h0 : permEntryDist (X 0) ((finRotate 5).permMatrix ℝ) ≤ (1 / 16 : ℝ) / (1 - 1 / 2) := by
    rw [hdist 0]
    norm_num
  exact ⟨contraction_seq_lt_quarter_of_init_le (e := fun k ↦ permEntryDist (X k)
      ((finRotate 5).permMatrix ℝ)) (lam := 1 / 2) (δ := 1 / 16) (by norm_num) (by norm_num)
      (by norm_num) h0 hstep t,
    rowArgmaxPermMatrix_eq_of_contraction (lam := 1 / 2) (δ := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num) h0 hstep t⟩

end Matrix
