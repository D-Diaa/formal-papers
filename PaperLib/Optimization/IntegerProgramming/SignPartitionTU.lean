/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import TauCeti.Data.Finset.Laminar

import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl

/-!
# Ghouila–Houri Characterization, Laminar Incidence Matrices, and TU Integer LP Duality

This module builds on `PaperLib.Optimization.IntegerProgramming.TotalUnimodularity` and
`PaperLib.Optimization.LinearProgramming.StrongDuality` to establish three foundational results on
totally unimodular integer matrices and integer linear programming under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Ghouila–Houri sign-partition theorem** (`Matrix.isTotallyUnimodular_of_forall_rowSubset_sign`,
   `Matrix.isTotallyUnimodular_iff_forall_rowSubset_sign`): an integer matrix `A : Matrix m n ℤ` is
   totally unimodular if and only if every finite subset `W : Finset m` of rows admits signs
   `ε : m → ℤ` in `{-1, 1}` whose signed row sums `∑ k ∈ W, ε k * A k j` lie in `{-1, 0, 1}`
   for every column `j : n`.
2. **Laminar (forest-structured) incidence matrices** (`Matrix.finsetFamilyIncidence`,
   `Matrix.isTotallyUnimodular_finsetFamilyIncidence_of_laminar`): the `{0, 1}` row-incidence
   matrix of any laminar (pairwise nested or disjoint) family of finite sets is totally unimodular.
3. **Totally unimodular integer LP strong duality**
   (`Matrix.IsTotallyUnimodular.exists_int_ineqPrimalOptimal_and_ineqDualOptimal`):
   for any totally unimodular integer matrix `A : Matrix m n ℤ` and integer vectors `b : m → ℤ`,
   `c : n → ℤ`, whenever the inequality-form LP `min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0}` is both primal
   and dual feasible over `ℝ`, both the primal and the dual attain their common optimum at
   nonnegative integer vectors `x : n → ℤ` and `y : m → ℤ`.

## Main definitions

- `Matrix.finsetFamilyIncidence`: `{0, 1}` row-incidence matrix of a family of finite sets.

## Main results

- `Matrix.isTotallyUnimodular_of_forall_rowSubset_sign`,
  `Matrix.IsTotallyUnimodular.exists_rowSubset_sign`,
  `Matrix.isTotallyUnimodular_iff_forall_rowSubset_sign`: the Ghouila–Houri characterization of
  totally unimodular integer matrices.
- `Matrix.isTotallyUnimodular_finsetFamilyIncidence_of_laminar`: total unimodularity of
  incidence matrices of laminar (forest-structured) finite set families.
- `Matrix.IsTotallyUnimodular.exists_int_ineqPrimalOptimal_and_ineqDualOptimal`: integral
  primal-dual optimality for totally unimodular inequality-form LPs.
- `Matrix.isTotallyUnimodular_path3_finsetFamilyIncidence`,
  `Matrix.not_isTotallyUnimodular_triples_finsetFamilyIncidence`: non-laminar TU and non-TU
  set-family separation examples.

## References

- A. Ghouila-Houri, "Caractérisation des matrices totalement unimodulaires", *C. R. Acad. Sci.
  Paris* **254** (1962), 1192–1194.
- P. Camion, "Characterization of totally unimodular matrices", *Proc. Amer. Math. Soc.* **16**
  (1965), no. 5, 1068–1073, `doi:10.1090/s0002-9939-1965-0180568-2`.
- A. J. Hoffman and J. B. Kruskal, "Integral Boundary Points of Convex Polyhedra", *Linear
  Inequalities and Related Systems* (AM-38), Princeton University Press (1957), pp. 223–246,
  `doi:10.1515/9781400881987-014`.
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley-Interscience, Chichester (1986),
  Corollary 8.1b and Theorems 19.1, 19.3.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley (1988),
  `doi:10.1002/9781118627372`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer (2014),
  `doi:10.1007/978-3-319-11008-0`.

## Tags

totally unimodular matrix, Ghouila-Houri, laminar family, integer linear programming, strong duality
-/

public section

open scoped Matrix Finset

namespace Matrix

/-! ### Ghouila–Houri characterization of totally unimodular matrices -/

section GhouilaHouri

/-- Auxiliary: if `B : Matrix (Fin k) (Fin k) ℤ` has every proper square submatrix determinant in
`{-1, 0, 1}`, and every row subset `W ⊆ Fin k` admits signs `ε : Fin k → {-1, 1}` with
`∑ i ∈ W, ε i * B i j ∈ {-1, 0, 1}` for all `j`, then `B.det ∈ {-1, 0, 1}`. -/
private lemma det_mem_range_signType_of_ghouila_houri_step {k : ℕ}
    (B : Matrix (Fin k) (Fin k) ℤ)
    (hprop : ∀ {m : ℕ}, m < k → ∀ (f g : Fin m → Fin k),
      (B.submatrix f g).det ∈ Set.range SignType.cast)
    (hgh : ∀ W : Finset (Fin k), ∃ ε : Fin k → ℤ,
      (∀ i ∈ W, ε i = 1 ∨ ε i = -1) ∧
      ∀ j : Fin k, ∑ i ∈ W, ε i * B i j ∈ ({-1, 0, 1} : Set ℤ)) :
    B.det ∈ Set.range SignType.cast := by
  classical
  cases k with
  | zero => exact ⟨1, by simp⟩
  | succ k =>
    by_cases hdet0 : B.det = 0
    · exact ⟨0, by simp [hdet0]⟩
    by_cases hdet1 : B.det = 1
    · exact ⟨1, by simp [hdet1]⟩
    by_cases hdetm1 : B.det = -1
    · exact ⟨-1, by simp [hdetm1]⟩
    exfalso
    -- Step 1: Extract the `0`-th adjugate row `r` with entries in `{-1, 0, 1}` by minor IH.
    let r : Fin (k + 1) → ℤ := fun i ↦ B.adjugate 0 i
    have hr_val : ∀ i : Fin (k + 1), r i ∈ ({-1, 0, 1} : Set ℤ) := by
      intro i
      have hadj : B.adjugate 0 i = (-1 : ℤ) ^ (i : ℕ) *
          (B.submatrix i.succAbove (0 : Fin (k + 1)).succAbove).det := by
        rw [adjugate_fin_succ_eq_det_submatrix]
        simp only [Fin.val_zero, add_zero]
      obtain ⟨s, hs⟩ := hprop (Nat.lt_succ_self k) i.succAbove (0 : Fin (k + 1)).succAbove
      have hpow : (-1 : ℤ) ^ (i : ℕ) = 1 ∨ (-1 : ℤ) ^ (i : ℕ) = -1 :=
        neg_one_pow_eq_or ℤ (i : ℕ)
      change B.adjugate 0 i ∈ ({-1, 0, 1} : Set ℤ)
      rw [hadj, ← hs]
      cases s <;> rcases hpow with h1 | h1 <;> simp [h1]
    have hrB : ∀ j : Fin (k + 1), ∑ i : Fin (k + 1), r i * B i j =
        if j = 0 then B.det else 0 := by
      intro j
      have h := congrFun (congrFun (adjugate_mul B) 0) j
      change ∑ i : Fin (k + 1), r i * B i j = B.det * (if (0 : Fin (k + 1)) = j then 1 else 0) at h
      by_cases hj : j = 0
      · subst hj; simpa using h
      · have h0j : (0 : Fin (k + 1)) ≠ j := Ne.symm hj
        simpa [hj, h0j] using h
    -- Step 2: Apply the Ghouila–Houri sign hypothesis to `W = supp r`.
    let W : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ r i ≠ 0
    obtain ⟨ε, hε_pm, hε_sum⟩ := hgh W
    let y : Fin (k + 1) → ℤ := fun i ↦ if i ∈ W then ε i else 0
    have hyB : ∀ j : Fin (k + 1), ∑ i : Fin (k + 1), y i * B i j ∈ ({-1, 0, 1} : Set ℤ) := by
      intro j
      have heq : ∑ i : Fin (k + 1), y i * B i j = ∑ i ∈ W, ε i * B i j := by
        have hite : ∀ i : Fin (k + 1), y i * B i j = if i ∈ W then ε i * B i j else 0 :=
          fun i ↦ by dsimp [y]; split_ifs <;> simp
        simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [heq]
      exact hε_sum j
    -- Step 3: Compare `y` and `r` modulo `2` to force `y ᵥ* B` to vanish away from column `0`.
    have hparity : ∀ i : Fin (k + 1), (y i - r i) % 2 = 0 := by
      intro i
      by_cases hi : i ∈ W
      · have hri : r i ≠ 0 := (Finset.mem_filter.mp hi).2
        have hr_pm : r i = 1 ∨ r i = -1 := by
          have := hr_val i
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
          omega
        have hy_pm : y i = 1 ∨ y i = -1 := by
          simpa [y, hi] using hε_pm i hi
        rcases hr_pm with hr1 | hr1 <;> rcases hy_pm with hy1 | hy1 <;> omega
      · have hri : r i = 0 := by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [y, hi, hri]
    let z : Fin (k + 1) → ℤ := fun i ↦ (y i - r i) / 2
    have hyr : ∀ i : Fin (k + 1), y i - r i = 2 * z i := fun i ↦ by
      have hp := hparity i
      dsimp [z]
      omega
    let w : Fin (k + 1) → ℤ := fun j ↦ ∑ i : Fin (k + 1), y i * B i j
    have hw_val : ∀ j, w j ∈ ({-1, 0, 1} : Set ℤ) := hyB
    have hw_ne0 : ∀ j : Fin (k + 1), j ≠ 0 → w j = 0 := by
      intro j hj0
      have hdiff : w j = 2 * ∑ i : Fin (k + 1), z i * B i j := by
        have h1 : ∑ i : Fin (k + 1), (y i - r i) * B i j = w j - 0 := by
          rw [Finset.sum_congr rfl fun i _ ↦ sub_mul (y i) (r i) (B i j),
            Finset.sum_sub_distrib, hrB j, ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
        have h2 : ∑ i : Fin (k + 1), (y i - r i) * B i j =
            2 * ∑ i : Fin (k + 1), z i * B i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hyr i, mul_assoc]
        linarith
      have hmem := hw_val j
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega
    -- Step 4: Multiply `y ᵥ* B` on the right by `B.adjugate` to get `B.det * y i = w 0 * r i`.
    have hdet_y : ∀ i : Fin (k + 1), B.det * y i = w 0 * r i := by
      intro i
      have h1 : (y ᵥ* (B * B.adjugate)) i = B.det * y i := by
        rw [mul_adjugate, vecMul_smul, vecMul_one, Pi.smul_apply, smul_eq_mul]
      have h2 : (y ᵥ* (B * B.adjugate)) i = ((y ᵥ* B) ᵥ* B.adjugate) i := by
        rw [vecMul_vecMul]
      have h3 : ((y ᵥ* B) ᵥ* B.adjugate) i = w 0 * r i := by
        change ∑ j : Fin (k + 1), w j * B.adjugate j i = w 0 * r i
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · intro j _ hj0
          rw [hw_ne0 j hj0, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      linarith
    -- Step 5: Pick `i₀ ∈ W` (`|r i₀| = |y i₀| = 1`) to contradict `B.det ∉ {-1, 0, 1}`.
    have hW_ne : W.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : B.det = 0 := by
        have h := hrB 0
        simp only [↓reduceIte] at h
        rw [← h]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hri : r i = 0 := by
          by_contra hne
          have hmem : i ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty i hmem
        simp [hri]
      exact hdet0 h0
    obtain ⟨i₀, hi₀⟩ := hW_ne
    have hri₀ : r i₀ = 1 ∨ r i₀ = -1 := by
      have hne := (Finset.mem_filter.mp hi₀).2
      have hmem := hr_val i₀
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      omega
    have hyi₀ : y i₀ = 1 ∨ y i₀ = -1 := by
      simpa [y, hi₀] using hε_pm i₀ hi₀
    have hw0 := hw_val 0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw0
    have heq := hdet_y i₀
    rcases hri₀ with h1 | h1 <;> rcases hyi₀ with h2 | h2 <;>
      rcases hw0 with h3 | h3 | h3 <;>
      · rw [h1, h2, h3] at heq
        omega

/-- **Ghouila–Houri sufficiency theorem** (Schrijver, *Theory of Linear and Integer Programming*,
Theorem 19.3(iv)): an integer matrix `A : Matrix m n ℤ` is totally unimodular if every finite
subset `W : Finset m` of rows admits signs `ε : m → ℤ` in `{-1, 1}` such that
`∑ k ∈ W, ε k * A k j ∈ {-1, 0, 1}` for every column `j : n`. -/
theorem isTotallyUnimodular_of_forall_rowSubset_sign {m n : Type*} {A : Matrix m n ℤ}
    (hgh : ∀ W : Finset m, ∃ ε : m → ℤ,
      (∀ i ∈ W, ε i = 1 ∨ ε i = -1) ∧
      ∀ j : n, ∑ i ∈ W, ε i * A i j ∈ ({-1, 0, 1} : Set ℤ)) :
    A.IsTotallyUnimodular := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro f g hf _hg
    refine det_mem_range_signType_of_ghouila_houri_step (A.submatrix f g) ?_ ?_
    · intro m hm f' g'
      rw [submatrix_submatrix]
      by_cases hfg : (f ∘ f').Injective ∧ (g ∘ g').Injective
      · exact ih m hm (f ∘ f') (g ∘ g') hfg.1 hfg.2
      · refine ⟨0, ?_⟩
        rw [SignType.coe_zero, eq_comm]
        simp_rw [not_and_or, Function.not_injective_iff] at hfg
        obtain ⟨i, j, hfij, hij⟩ | ⟨i, j, hgij, hij⟩ := hfg
        · rw [← det_transpose, transpose_submatrix]
          exact det_zero_of_column_eq hij.symm fun r ↦ by
            simp only [transpose_apply, submatrix_apply, Function.comp_apply] at hfij ⊢
            rw [hfij]
        · exact det_zero_of_column_eq hij fun r ↦ by
            simp only [submatrix_apply, Function.comp_apply] at hgij ⊢
            rw [hgij]
    · classical
      intro W
      obtain ⟨ε, hε_pm, hε_sum⟩ := hgh (W.image f)
      refine ⟨fun i ↦ ε (f i), fun i hi ↦ hε_pm (f i) (Finset.mem_image_of_mem f hi), fun j ↦ ?_⟩
      have hsum : ∑ i ∈ W, ε (f i) * (A.submatrix f g) i j =
          ∑ r ∈ W.image f, ε r * A r (g j) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hf hab)]
        rfl
      rw [hsum]
      exact hε_sum (g j)

/-- **Ghouila–Houri necessity**: if an integer matrix `A : Matrix m n ℤ` over a finite column type
`n` is totally unimodular, then every finite subset `W : Finset m` of rows admits signs
`ε : m → ℤ` in `{-1, 1}` with `∑ i ∈ W, ε i * A i j ∈ {-1, 0, 1}` for all `j : n`. -/
theorem IsTotallyUnimodular.exists_rowSubset_sign {m n : Type*} [Finite n]
    {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) (W : Finset m) :
    ∃ ε : m → ℤ,
      (∀ i ∈ W, ε i = 1 ∨ ε i = -1) ∧
      ∀ j : n, ∑ i ∈ W, ε i * A i j ∈ ({-1, 0, 1} : Set ℤ) := by
  classical
  let _ := Fintype.ofFinite n
  -- Step 1: Set up the rounded half-sum box-and-row polyhedron `Q` for `B := (A_{W, n})ᵀ`.
  let B : Matrix n W ℤ := (A.submatrix (fun i : W ↦ i.1) id)ᵀ
  have hB_tu : B.IsTotallyUnimodular := (hA.submatrix (fun i : W ↦ i.1) id).transpose
  let s : n → ℤ := fun j ↦ ∑ i : W, A i.1 j
  let b₁ : n → ℤ := fun j ↦ s j / 2
  let b₂ : n → ℤ := fun j ↦ (s j + 1) / 2
  let Q : Set (W → ℝ) :=
    {x : W → ℝ | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ x ∧ x ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
      (fun j ↦ (b₁ j : ℝ)) ≤ B.map (Int.cast : ℤ → ℝ) *ᵥ x ∧
      B.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun j ↦ (b₂ j : ℝ))}
  have hhalf_mul (j : n) :
      (B.map (Int.cast : ℤ → ℝ) *ᵥ fun _ : W ↦ (1 / 2 : ℝ)) j = (s j : ℝ) / 2 := by
    simp only [B, s, mulVec, dotProduct, map_apply, transpose_apply, submatrix_apply, id_eq,
      Int.cast_sum]
    rw [← Finset.sum_mul, mul_one_div]
  have hhalf_mem : (fun _ : W ↦ (1 / 2 : ℝ)) ∈ Q := by
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun j ↦ ?_, fun j ↦ ?_⟩
    · rw [hhalf_mul j]
      have hleR : (2 : ℝ) * (b₁ j : ℝ) ≤ (s j : ℝ) := by
        exact_mod_cast (show 2 * b₁ j ≤ s j by dsimp [b₁]; omega)
      linarith
    · rw [hhalf_mul j]
      have hgeR : (s j : ℝ) ≤ (2 : ℝ) * (b₂ j : ℝ) := by
        exact_mod_cast (show s j ≤ 2 * b₂ j by dsimp [b₂]; omega)
      linarith
  -- Step 2: Extract a `{0, 1}` integer point `z ∈ Q` via Hoffman–Kruskal and set `ε := 2 * z - 1`.
  have hQ_hull : integerHull Q = Q := hB_tu.integerHull_box_inter_eq (fun _ ↦ 0) (fun _ ↦ 1) b₁ b₂
  have hQ_int_ne : (Q ∩ intPoints W).Nonempty := by
    rw [← integerHull_nonempty_iff, hQ_hull]
    exact ⟨fun _ ↦ 1 / 2, hhalf_mem⟩
  rcases hQ_int_ne with ⟨x, hxQ, ⟨z, rfl⟩⟩
  refine ⟨fun i ↦ if h : i ∈ W then 2 * z ⟨i, h⟩ - 1 else 1, fun i hi ↦ ?_, fun j ↦ ?_⟩
  · have h0 : (0 : ℝ) ≤ (z ⟨i, hi⟩ : ℝ) := by simpa using hxQ.1 ⟨i, hi⟩
    have h1 : (z ⟨i, hi⟩ : ℝ) ≤ (1 : ℝ) := by simpa using hxQ.2.1 ⟨i, hi⟩
    have hz0 : 0 ≤ z ⟨i, hi⟩ := by exact_mod_cast h0
    have hz1 : z ⟨i, hi⟩ ≤ 1 := by exact_mod_cast h1
    simp only [hi, ↓reduceDIte]
    omega
  · have hlo : (b₁ j : ℝ) ≤ (B.map (Int.cast : ℤ → ℝ) *ᵥ Pi.intCastAddMonoidHom W z) j :=
      hxQ.2.2.1 j
    have hhi : (B.map (Int.cast : ℤ → ℝ) *ᵥ Pi.intCastAddMonoidHom W z) j ≤ (b₂ j : ℝ) :=
      hxQ.2.2.2 j
    have hmul : (B.map (Int.cast : ℤ → ℝ) *ᵥ Pi.intCastAddMonoidHom W z) j =
        ((∑ i : W, z i * A i.1 j : ℤ) : ℝ) := by
      simp only [B, mulVec, dotProduct, map_apply, transpose_apply, submatrix_apply, id_eq,
        Pi.intCastAddMonoidHom_apply, Int.cast_sum, Int.cast_mul, mul_comm]
    rw [hmul] at hlo hhi
    have hloZ : b₁ j ≤ ∑ i : W, z i * A i.1 j := by exact_mod_cast hlo
    have hhiZ : ∑ i : W, z i * A i.1 j ≤ b₂ j := by exact_mod_cast hhi
    have hsum : ∑ i ∈ W, (if h : i ∈ W then 2 * z ⟨i, h⟩ - 1 else 1) * A i j =
        2 * (∑ i : W, z i * A i.1 j) - s j := by
      rw [← Finset.sum_coe_sort W (fun i ↦ (if h : i ∈ W then 2 * z ⟨i, h⟩ - 1 else 1) * A i j)]
      have h1 : ∑ i : W, (if h : i.1 ∈ W then 2 * z ⟨i.1, h⟩ - 1 else 1) * A i.1 j =
          ∑ i : W, (2 * (z i * A i.1 j) - A i.1 j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [i.2, ↓reduceDIte, Subtype.coe_eta]
        ring
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    change (s j / 2) ≤ ∑ i : W, z i * A i.1 j at hloZ
    change (∑ i : W, z i * A i.1 j) ≤ (s j + 1) / 2 at hhiZ
    omega

/-- **Ghouila–Houri characterization of total unimodularity**: for a finite column type `n`, an
integer matrix `A : Matrix m n ℤ` is totally unimodular if and only if every finite subset
`W : Finset m` of rows admits signs `ε : m → ℤ` in `{-1, 1}` whose signed row sums lie in
`{-1, 0, 1}` in every column. -/
theorem isTotallyUnimodular_iff_forall_rowSubset_sign {m n : Type*} [Finite n]
    (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔
      ∀ W : Finset m, ∃ ε : m → ℤ,
        (∀ i ∈ W, ε i = 1 ∨ ε i = -1) ∧
        ∀ j : n, ∑ i ∈ W, ε i * A i j ∈ ({-1, 0, 1} : Set ℤ) :=
  ⟨IsTotallyUnimodular.exists_rowSubset_sign, isTotallyUnimodular_of_forall_rowSubset_sign⟩

end GhouilaHouri

/-! ### Row-incidence matrices of laminar (forest-structured) set families -/

section LaminarIncidence

/-- The `{0, 1}` row-incidence matrix of a family of finite sets `R : κ → Finset ι` over a
semiring `S`, with entry `(k, i)` equal to `1` if `i ∈ R k` and `0` otherwise. -/
@[expose]
def finsetFamilyIncidence (S : Type*) [Zero S] [One S] {κ ι : Type*} [DecidableEq ι]
    (R : κ → Finset ι) : Matrix κ ι S :=
  of fun k i ↦ if i ∈ R k then 1 else 0

/-- Definitional unfolding of `Matrix.finsetFamilyIncidence`. -/
theorem finsetFamilyIncidence_def (S : Type*) [Zero S] [One S] {κ ι : Type*} [DecidableEq ι]
    (R : κ → Finset ι) :
    finsetFamilyIncidence S R = of fun k i ↦ if i ∈ R k then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.finsetFamilyIncidence`. -/
@[simp, grind =]
theorem finsetFamilyIncidence_apply (S : Type*) [Zero S] [One S] {κ ι : Type*} [DecidableEq ι]
    (R : κ → Finset ι) (k : κ) (i : ι) :
    finsetFamilyIncidence S R k i = if i ∈ R k then 1 else 0 :=
  rfl

/-- Exact alternating sum identity `∑ r ∈ Finset.range n, (-1 : ℤ) ^ r = if Even n then 0 else 1`.
-/
private lemma sum_neg_one_pow_range (n : ℕ) :
    ∑ r ∈ Finset.range n, (-1 : ℤ) ^ r = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with hn | hn
    · have hodd : ¬ Even (n + 1) := by rwa [Nat.even_add_one, not_not]
      simp [hn, hodd, hn.neg_one_pow]
    · have hev : Even (n + 1) := by
        rw [Nat.even_add_one]
        exact Nat.not_even_iff_odd.mpr hn
      have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
      simp [hev, hne, hn.neg_one_pow]

/-- **Total unimodularity of laminar (forest-structured) set-family incidence matrices**: if a
family of finite sets `R : κ → Finset ι` is laminar
(`∀ k k', Finset.NestedOrDisjoint (R k) (R k')`), then its `{0, 1}` row-incidence matrix
`finsetFamilyIncidence ℤ R` is totally unimodular (even if duplicate sets appear among the rows). -/
theorem isTotallyUnimodular_finsetFamilyIncidence_of_laminar {κ ι : Type*} [DecidableEq ι]
    {R : κ → Finset ι} (hlam : ∀ k k' : κ, Finset.NestedOrDisjoint (R k) (R k')) :
    (finsetFamilyIncidence ℤ R).IsTotallyUnimodular := by
  classical
  -- Step 1: Deduplicate rows by passing to `Set.range R`.
  suffices hF : (finsetFamilyIncidence ℤ (fun S : Set.range R ↦ S.1)).IsTotallyUnimodular by
    have hsub : finsetFamilyIncidence ℤ R =
        (finsetFamilyIncidence ℤ (fun S : Set.range R ↦ S.1)).submatrix
          (fun k ↦ ⟨R k, ⟨k, rfl⟩⟩) id := by
      ext k i
      rfl
    rw [hsub]
    exact hF.submatrix _ _
  -- Step 2: Assign alternating signs `(-1) ^ (strict superset count in W)` on each `W`.
  refine isTotallyUnimodular_of_forall_rowSubset_sign fun W ↦ ?_
  let h : Set.range R → ℕ := fun S ↦ #(W.filter fun T ↦ S.1 ⊂ T.1)
  refine ⟨fun S ↦ (-1 : ℤ) ^ h S, fun S _ ↦ neg_one_pow_eq_or ℤ (h S), fun i ↦ ?_⟩
  let Wi : Finset (Set.range R) := W.filter fun S ↦ i ∈ S.1
  have hsum_eq :
      ∑ S ∈ W, (-1 : ℤ) ^ h S * finsetFamilyIncidence ℤ (fun S : Set.range R ↦ S.1) S i =
      ∑ S ∈ Wi, (-1 : ℤ) ^ h S := by
    simp only [finsetFamilyIncidence_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    rfl
  rw [hsum_eq]
  have hcomp : ∀ S ∈ Wi, ∀ T ∈ Wi, S.1 ⊆ T.1 ∨ T.1 ⊆ S.1 := by
    intro S hS T hT
    have hiS : i ∈ S.1 := (Finset.mem_filter.mp hS).2
    have hiT : i ∈ T.1 := (Finset.mem_filter.mp hT).2
    rcases S.2 with ⟨k, hk⟩
    rcases T.2 with ⟨k', hk'⟩
    rcases Finset.nestedOrDisjoint_def.mp (hlam k k') with h1 | h2 | hdisj
    · exact Or.inl (hk ▸ hk' ▸ h1)
    · exact Or.inr (hk ▸ hk' ▸ h2)
    · exact absurd hiT (Finset.disjoint_left.mp (hk ▸ hk' ▸ hdisj) hiS)
  have hh_eq : ∀ S ∈ Wi, h S = #(Wi.filter fun T ↦ S.1 ⊂ T.1) := by
    intro S hS
    dsimp only [h]
    congr 1
    ext T
    simp only [Wi, Finset.mem_filter]
    exact ⟨fun ⟨hTW, hST⟩ ↦ ⟨⟨hTW, hST.1 (Finset.mem_filter.mp hS).2⟩, hST⟩,
      fun ⟨⟨hTW, _⟩, hST⟩ ↦ ⟨hTW, hST⟩⟩
  -- Step 3: Show `h` maps `Wi` bijectively onto `Finset.range #Wi`, making the sum `0` or `1`.
  have hbij : Finset.image h Wi = Finset.range #Wi := by
    have hlt_of_ssubset : ∀ {S T : Set.range R}, S ∈ Wi → T ∈ Wi → S.1 ⊂ T.1 → h T < h S := by
      intro S T hS hT hss
      have hsub_f : (Wi.filter fun U ↦ T.1 ⊂ U.1) ⊂ (Wi.filter fun U ↦ S.1 ⊂ U.1) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨T, Finset.mem_filter.mpr ⟨hT, hss⟩,
            fun hmem ↦ (Finset.mem_filter.mp hmem).2.ne rfl⟩
        · intro U hU
          rcases Finset.mem_filter.mp hU with ⟨hUW, hTU⟩
          exact Finset.mem_filter.mpr ⟨hUW, hss.trans hTU⟩
      simpa [hh_eq T hT, hh_eq S hS] using Finset.card_lt_card hsub_f
    have hinj : Set.InjOn h (Wi : Set (Set.range R)) := by
      intro S hS T hT hST
      by_contra hne
      have hne1 : S.1 ≠ T.1 := fun heq ↦ hne (Subtype.ext heq)
      rcases hcomp S hS T hT with hsub | hsub
      · have hlt := hlt_of_ssubset hS hT (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne1⟩)
        omega
      · have hlt := hlt_of_ssubset hT hS (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne1.symm⟩)
        omega
    have hsub_range : Finset.image h Wi ⊆ Finset.range #Wi := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨S, hS, rfl⟩
      rw [Finset.mem_range, hh_eq S hS]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨S, hS, fun hmem ↦ (Finset.mem_filter.mp hmem).2.ne rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub_range
      (by rw [Finset.card_range, Finset.card_image_of_injOn hinj])
  have hinj_on : ∀ S ∈ Wi, ∀ T ∈ Wi, h S = h T → S = T :=
    Finset.injOn_of_card_image_eq (by rw [hbij, Finset.card_range])
  have hreindex : ∑ S ∈ Wi, (-1 : ℤ) ^ h S = ∑ r ∈ Finset.range #Wi, (-1 : ℤ) ^ r := by
    rw [← hbij, Finset.sum_image hinj_on]
  rw [hreindex, sum_neg_one_pow_range]
  split_ifs <;> simp

end LaminarIncidence

/-! ### Totally unimodular inequality-form LP integrality and strong duality -/

section TUIneqLPIntegrality

open LinearProgramming

/-- Upper-bounds every coordinate of `v : ι → ℝ` by an explicit positive integer
`(Finset.univ.sup fun i ↦ (⌈v i⌉).toNat : ℕ) + 1`. -/
private lemma le_sup_ceil_toNat_add_one {ι : Type*} [Fintype ι] (v : ι → ℝ) (i : ι) :
    v i ≤ (((Finset.univ.sup fun k : ι ↦ (⌈v k⌉).toNat : ℕ) + 1 : ℤ) : ℝ) := by
  have h1 : v i ≤ (⌈v i⌉ : ℝ) := Int.le_ceil (v i)
  have h2 : ⌈v i⌉ ≤ ((⌈v i⌉).toNat : ℤ) := Int.self_le_toNat _
  have h3 : (⌈v i⌉).toNat ≤ Finset.univ.sup fun k : ι ↦ (⌈v k⌉).toNat :=
    Finset.le_sup (f := fun k : ι ↦ (⌈v k⌉).toNat) (Finset.mem_univ i)
  have h4 : (⌈v i⌉ : ℝ) ≤
      (((Finset.univ.sup fun k : ι ↦ (⌈v k⌉).toNat : ℕ) + 1 : ℤ) : ℝ) := by
    exact_mod_cast (show ⌈v i⌉ ≤ ((Finset.univ.sup fun k : ι ↦ (⌈v k⌉).toNat : ℕ) : ℤ) + 1 by
      omega)
  linarith

/-- Given a totally unimodular system `C *ᵥ x ≤ rhs`, `0 ≤ x ≤ U` inhabited by `x₀`, produces a
nonnegative integer vector `x : d → ℤ` satisfying `C *ᵥ x ≤ rhs` and maximizing `w ⬝ᵥ x` at least
as well as `x₀`. -/
private lemma exists_int_isMaxOn_nonneg_le_of_tu {r d : Type*} [Finite r] [Fintype d]
    {C : Matrix r d ℤ} (hC : C.IsTotallyUnimodular) (rhs : r → ℤ) (U : ℤ) (w : d → ℝ)
    {x₀ : d → ℝ}
    (hx₀_C : C.map (Int.cast : ℤ → ℝ) *ᵥ x₀ ≤ fun i ↦ (rhs i : ℝ))
    (hx₀_nonneg : ∀ j, 0 ≤ x₀ j) (hx₀_le : ∀ j, x₀ j ≤ (U : ℝ)) :
    ∃ x : d → ℤ,
      (∀ i, (C.map (Int.cast : ℤ → ℝ) *ᵥ fun j ↦ (x j : ℝ)) i ≤ (rhs i : ℝ)) ∧
      (∀ j, 0 ≤ x j) ∧
      w ⬝ᵥ x₀ ≤ w ⬝ᵥ (fun j ↦ (x j : ℝ)) := by
  classical
  let A : Matrix ((r ⊕ d) ⊕ d) d ℤ :=
    fromRows (fromRows C (-(1 : Matrix d d ℤ))) (1 : Matrix d d ℤ)
  let b : (r ⊕ d) ⊕ d → ℤ := Sum.elim (Sum.elim rhs 0) (fun _ ↦ U)
  have hA_tu : A.IsTotallyUnimodular := hC.fromRows_neg_one.fromRows_one
  let P : Set (d → ℝ) := (A.map (Int.cast : ℤ → ℝ)).halfspacePolyhedron (fun k ↦ (b k : ℝ))
  have hP_mem : ∀ x : d → ℝ, x ∈ P ↔
      (∀ i, (C.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (rhs i : ℝ)) ∧
      (∀ j, 0 ≤ x j) ∧ (∀ j, x j ≤ (U : ℝ)) := fun x ↦ by
    rw [mem_halfspacePolyhedron_iff, Pi.le_def]
    simp only [Sum.forall]
    have hmul : ∀ k, ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x) k =
        match k with
        | .inl (.inl i) => (C.map (Int.cast : ℤ → ℝ) *ᵥ x) i
        | .inl (.inr j) => -x j
        | .inr j => x j := fun k ↦ by
      rcases k with (i | j) | j
      · simp [A, mulVec, dotProduct]
      · simp [A, mulVec, dotProduct, Matrix.one_apply, apply_ite]
      · simp [A, mulVec, dotProduct, Matrix.one_apply, apply_ite]
    simp only [hmul, b, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Int.cast_zero, neg_nonpos]
    exact and_assoc
  have hP_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt d) P :=
    isRationalPolyhedron_int_halfspacePolyhedron A b
  have hP_bdd : Bornology.IsBounded P := by
    refine (isCompact_univ_pi fun _ : d ↦
      isCompact_Icc (a := (0 : ℝ)) (b := (U : ℝ))).isBounded.subset ?_
    intro x hx j _
    have h := (hP_mem x).mp hx
    exact ⟨h.2.1 j, h.2.2 j⟩
  have hP_ne : P.Nonempty := ⟨x₀, (hP_mem x₀).mpr ⟨hx₀_C, hx₀_nonneg, hx₀_le⟩⟩
  obtain ⟨x_ext, hx_ext, -, hx_max⟩ :=
    exists_mem_extremePoints_isMaxOn_of_isRationalPolyhedron hP_rat hP_bdd hP_ne w
  rcases hA_tu.extremePoints_halfspacePolyhedron_subset_intPoints b hx_ext with ⟨x, hx_eq⟩
  have hx_cast : x_ext = fun j ↦ (x j : ℝ) := hx_eq.symm
  have hx_mem := (hP_mem x_ext).mp hx_ext.1
  have hx₀_obj : w ⬝ᵥ x₀ ≤ w ⬝ᵥ x_ext :=
    hx_max ((hP_mem x₀).mpr ⟨hx₀_C, hx₀_nonneg, hx₀_le⟩)
  rw [hx_cast] at hx_mem hx₀_obj
  refine ⟨x, hx_mem.1, fun j ↦ ?_, hx₀_obj⟩
  exact_mod_cast show (0 : ℝ) ≤ (x j : ℝ) from hx_mem.2.1 j

/-- **Totally unimodular inequality-form LP integrality (Schrijver, Corollary 8.1b)**:
let `A : Matrix m n ℤ` be totally unimodular over finite index types `m` and `n`, and let
`b : m → ℤ` and `c : n → ℤ`. If the inequality-form LP `min {c ⬝ᵥ x | A *ᵥ x ≥ b, x ≥ 0}` is both
primal feasible and dual feasible over `ℝ`, then there exist nonnegative integer vectors
`x : n → ℤ` and `y : m → ℤ` whose real casts are primal optimal and dual optimal, respectively,
attaining `c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem IsTotallyUnimodular.exists_int_ineqPrimalOptimal_and_ineqDualOptimal
    {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℤ}
    (hA : A.IsTotallyUnimodular) (b : m → ℤ) (c : n → ℤ)
    (hP : ∃ x : n → ℝ, IsIneqPrimalFeasible (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) x)
    (hD : ∃ y : m → ℝ, IsIneqDualFeasible (A.map (Int.cast : ℤ → ℝ)) (fun j ↦ (c j : ℝ)) y) :
    ∃ (x : n → ℤ) (y : m → ℤ),
      (∀ j, 0 ≤ x j) ∧
      (∀ i, 0 ≤ y i) ∧
      IsIneqPrimalOptimal (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) (fun j ↦ (c j : ℝ))
        (fun j ↦ (x j : ℝ)) ∧
      IsIneqDualOptimal (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) (fun j ↦ (c j : ℝ))
        (fun i ↦ (y i : ℝ)) ∧
      c ⬝ᵥ x = b ⬝ᵥ y := by
  classical
  let A_ℝ : Matrix m n ℝ := A.map (Int.cast : ℤ → ℝ)
  let b_ℝ : m → ℝ := fun i ↦ (b i : ℝ)
  let c_ℝ : n → ℝ := fun j ↦ (c j : ℝ)
  -- Step 1: Obtain real primal and dual optimal solutions via strong LP duality.
  obtain ⟨x₀, y₀, hx₀, hy₀, hEq₀⟩ :=
    exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  -- Step 2: Truncate the primal and dual feasible regions to boxes and extract integer vertices.
  let M_p : ℤ := (Finset.univ.sup fun j : n ↦ (⌈x₀ j⌉).toNat : ℕ) + 1
  have hx₀_C : (-A).map (Int.cast : ℤ → ℝ) *ᵥ x₀ ≤ fun i ↦ ((-b) i : ℝ) := fun i ↦ by
    simpa [A_ℝ, b_ℝ, mulVec, dotProduct] using neg_le_neg (hx₀.isIneqPrimalFeasible.le_mulVec i)
  obtain ⟨x, hx_C, hx_nonneg, hx_obj⟩ :=
    exists_int_isMaxOn_nonneg_le_of_tu hA.neg (-b) M_p (-c_ℝ) hx₀_C
      hx₀.isIneqPrimalFeasible.nonneg (le_sup_ceil_toNat_add_one x₀)
  have hx_opt : IsIneqPrimalOptimal A_ℝ b_ℝ c_ℝ (fun j ↦ (x j : ℝ)) := by
    have hx_feas : IsIneqPrimalFeasible A_ℝ b_ℝ (fun j ↦ (x j : ℝ)) := by
      rw [isIneqPrimalFeasible_iff]
      refine ⟨fun i ↦ ?_, fun j ↦ by exact_mod_cast hx_nonneg j⟩
      have hi : -((A_ℝ *ᵥ fun j ↦ (x j : ℝ)) i) ≤ -(b_ℝ i) := by
        simpa [A_ℝ, b_ℝ, mulVec, dotProduct] using hx_C i
      exact neg_le_neg_iff.mp hi
    refine ⟨hx_feas, fun x' hx' ↦ ?_⟩
    rw [neg_dotProduct, neg_dotProduct, neg_le_neg_iff] at hx_obj
    exact hx_obj.trans (hx₀.le_dotProduct hx')
  let M_d : ℤ := (Finset.univ.sup fun i : m ↦ (⌈y₀ i⌉).toNat : ℕ) + 1
  have hy₀_C : Aᵀ.map (Int.cast : ℤ → ℝ) *ᵥ y₀ ≤ fun j ↦ (c j : ℝ) := fun j ↦ by
    simpa [A_ℝ, c_ℝ, mulVec, dotProduct] using hy₀.isIneqDualFeasible.le j
  obtain ⟨y, hy_C, hy_nonneg, hy_obj⟩ :=
    exists_int_isMaxOn_nonneg_le_of_tu hA.transpose c M_d b_ℝ hy₀_C
      hy₀.isIneqDualFeasible.nonneg (le_sup_ceil_toNat_add_one y₀)
  have hy_opt : IsIneqDualOptimal A_ℝ b_ℝ c_ℝ (fun i ↦ (y i : ℝ)) := by
    have hy_feas : IsIneqDualFeasible A_ℝ c_ℝ (fun i ↦ (y i : ℝ)) := by
      rw [isIneqDualFeasible_iff]
      refine ⟨fun j ↦ ?_, fun i ↦ by exact_mod_cast hy_nonneg i⟩
      simpa [A_ℝ, c_ℝ, mulVec, dotProduct] using hy_C j
    exact ⟨hy_feas, fun y' hy' ↦ (hy₀.dotProduct_le hy').trans hy_obj⟩
  -- Step 3: Conclude zero duality gap `c ⬝ᵥ x = b ⬝ᵥ y` over `ℤ`.
  have hEq_real : c_ℝ ⬝ᵥ (fun j ↦ (x j : ℝ)) = b_ℝ ⬝ᵥ (fun i ↦ (y i : ℝ)) :=
    le_antisymm
      ((hx_opt.le_dotProduct hx₀.isIneqPrimalFeasible).trans
        (hEq₀.trans_le (hy_opt.dotProduct_le hy₀.isIneqDualFeasible)))
      (ineq_weak_duality hx_opt.isIneqPrimalFeasible hy_opt.isIneqDualFeasible)
  have hEq_int : c ⬝ᵥ x = b ⬝ᵥ y := by
    have hcast : ((c ⬝ᵥ x : ℤ) : ℝ) = ((b ⬝ᵥ y : ℤ) : ℝ) := by
      simpa [c_ℝ, b_ℝ, dotProduct] using hEq_real
    exact_mod_cast hcast
  exact ⟨x, y, hx_nonneg, hy_nonneg, hx_opt, hy_opt, hEq_int⟩

end TUIneqLPIntegrality

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-laminar TU witness: the overlapping path family `{{0,1}, {1,2}, {2,3}}` on `Fin 4`
is not laminar, yet its incidence matrix is totally unimodular (by Ghouila–Houri). -/
theorem isTotallyUnimodular_path3_finsetFamilyIncidence :
    let R : Fin 3 → Finset (Fin 4) := ![{0, 1}, {1, 2}, {2, 3}]
    (¬ ∀ k k' : Fin 3, Finset.NestedOrDisjoint (R k) (R k')) ∧
    (finsetFamilyIncidence ℤ R).IsTotallyUnimodular := by
  intro R
  refine ⟨fun hlam ↦ ?_, isTotallyUnimodular_of_forall_rowSubset_sign fun W ↦ ?_⟩
  · have h01 := hlam 0 1
    rw [Finset.nestedOrDisjoint_def] at h01
    rcases h01 with h1 | h2 | h3
    · have : (0 : Fin 4) ∈ ({1, 2} : Finset (Fin 4)) := h1 (by simp [R])
      simp at this
    · have : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := h2 (by simp [R])
      simp at this
    · exact (Finset.disjoint_left.mp h3) (a := (1 : Fin 4)) (by simp [R]) (by simp [R])
  · refine ⟨fun k ↦ if k = 1 then -1 else 1, fun i _ ↦ ?_, fun j ↦ ?_⟩
    · dsimp only; split_ifs <;> simp
    · fin_cases j <;> revert W <;> decide

/-- Negative non-TU witness: the pairwise-doubles family `{{0,1}, {0,2}, {1,2}}` on `Fin 3` has
incidence matrix determinant `-2 ∉ {-1, 0, 1}`, hence is not totally unimodular. -/
theorem not_isTotallyUnimodular_triples_finsetFamilyIncidence :
    let R : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]
    ¬ (finsetFamilyIncidence ℤ R).IsTotallyUnimodular := by
  intro R htu
  obtain ⟨s, hs⟩ := htu 3 id id Function.injective_id Function.injective_id
  have hdet : ((finsetFamilyIncidence ℤ R).submatrix id id).det = -2 := by
    rw [submatrix_id_id, det_fin_three]
    decide
  rw [hdet] at hs
  cases s <;> simp at hs

end Witnesses

end Matrix
