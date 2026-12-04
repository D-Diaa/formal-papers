module

public import PaperLib.LinearAlgebra.Matrix.ClippedParallelepiped

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Column-Extension Subdeterminant Loci, Hyperplane Slices, and Box–Slab Volumes

This module studies the geometry and Lebesgue volume (`MeasureTheory.volume`) of sets of vectors
adjoined to a real matrix `M` with prescribed control on maximal subdeterminants $D_j(M \mid x)$,
together with singular-value volume bounds for intersections of boxes with slabs.

## Main declarations

* `Matrix.colExtLocus`, `Matrix.colExtBound`: the column-extension subdeterminant locus
  $S_C(M, R) \subseteq \mathbb{R}^p$ and singular-value threshold sequence $\tau_i(M, R)$, with
  `zero_mem_colExtLocus`, `sub_mem_colExtLocus`, and API lemmas.
* `Matrix.exists_pos_colExtLocus_abs_mulVec_le`: singular-vector box containment
  $S_C(M, R) \subseteq \{U y : |y_i| \le K\,\tau_i(M, R)\}$ in any full SVD $M = U \Sigma V^T$.
* `Matrix.maxSubdet_le_factorial_mul_of_abs_apply_le`: combinatorial minor bound for entrywise
  dominated square matrices over pairs of injective embeddings `Fin r ↪ Fin d`.
* `Matrix.exists_pos_volume_hyperplane_colExtLocus_le`,
  `Matrix.exists_pos_volume_annulus_hyperplane_colExtLocus_le`: Lebesgue volume bound for
  thickened, coordinate-rescaled hyperplane slices `{x ∈ S_C(M, R) | x_{d+1} = A}` when a column
  of `M` has bottom entry `> ε * σ_0(M)`, with `W` entry bounds independent of `ε`.
* `Matrix.exists_pos_volume_box_inter_euclidean_slab_le`,
  `Matrix.exists_pos_volume_box_inter_slab_le`,
  `Matrix.not_exists_independent_of_cols_volume_box_inter_slab_le`: singular-value product bounds
  for `ℓ^2` and `ℓ^∞` box–slab intersections, plus a `1 × b` witness showing `b`-dependence is
  unavoidable in the `ℓ^∞` slab bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Column-Extension Subdeterminant Locus and Singular-Vector Box Containment -/

section ColExtLocus

/-- The column-extension subdeterminant locus $S_C(M, R) \subseteq \mathbb{R}^p$ consisting of
vectors `x : Fin p → ℝ` with `maxSubdet j (appendCol M x) ≤ C * maxSubdet j M` for all
`1 ≤ j ≤ min p k`, and `maxSubdet (k + 1) (appendCol M x) ≤ R` when `k < p`. -/
def colExtLocus (C : ℝ) {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (R : ℝ) : Set (Fin p → ℝ) :=
  {x | (∀ j : ℕ, 1 ≤ j → j ≤ min p k → maxSubdet j (appendCol M x) ≤ C * maxSubdet j M) ∧
    (k < p → maxSubdet (k + 1) (appendCol M x) ≤ R)}

/-- Definitional expansion of `Matrix.colExtLocus`. -/
theorem colExtLocus_def (C : ℝ) {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (R : ℝ) :
    colExtLocus C M R =
      {x | (∀ j : ℕ, 1 ≤ j → j ≤ min p k → maxSubdet j (appendCol M x) ≤ C * maxSubdet j M) ∧
        (k < p → maxSubdet (k + 1) (appendCol M x) ≤ R)} :=
  rfl

/-- Membership characterization for `Matrix.colExtLocus`. -/
@[simp, grind =]
theorem mem_colExtLocus_iff {C R : ℝ} {p k : ℕ} {M : Matrix (Fin p) (Fin k) ℝ} {x : Fin p → ℝ} :
    x ∈ colExtLocus C M R ↔
      (∀ j : ℕ, 1 ≤ j → j ≤ min p k → maxSubdet j (appendCol M x) ≤ C * maxSubdet j M) ∧
        (k < p → maxSubdet (k + 1) (appendCol M x) ≤ R) :=
  Iff.rfl

/-- Non-vacuity witness: `0 ∈ colExtLocus C M R` whenever `1 ≤ C` and `0 ≤ R`. -/
theorem zero_mem_colExtLocus {C R : ℝ} {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ)
    (hC : 1 ≤ C) (hR : 0 ≤ R) : (0 : Fin p → ℝ) ∈ colExtLocus C M R := by
  refine ⟨fun j _ _ ↦ ?_, fun _ ↦ ?_⟩
  · have hnn : 0 ≤ C * maxSubdet j M := mul_nonneg (zero_le_one.trans hC) (maxSubdet_nonneg j M)
    refine (maxSubdet_le_iff hnn).mpr fun I J ↦ ?_
    by_cases hex : ∃ b : Fin j, J b = Fin.last k
    · obtain ⟨b, hb⟩ := hex
      rw [det_eq_zero_of_column_eq_zero b (fun a ↦ by simp [hb]), abs_zero]
      exact hnn
    · push Not at hex
      let J' : Fin j → Fin k := fun b ↦
        ⟨(J b).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (J b).2) (Fin.val_ne_of_ne (hex b))⟩
      have hsub : (appendCol M 0).submatrix I J = M.submatrix I J' := by
        ext a b
        have hJb : J b = (J' b).castSucc := Fin.ext rfl
        simp [hJb]
      rw [hsub]
      exact (abs_det_submatrix_le_maxSubdet M I J').trans
        (le_mul_of_one_le_left (maxSubdet_nonneg j M) hC)
  · refine (maxSubdet_le_iff hR).mpr fun I J ↦ ?_
    obtain ⟨b, hb⟩ :=
      ((Fintype.bijective_iff_injective_and_card J).mpr ⟨J.injective, rfl⟩).2 (Fin.last k)
    rw [det_eq_zero_of_column_eq_zero b (fun a ↦ by simp [hb]), abs_zero]
    exact hR

private lemma abs_det_appendCol_sub_le {p k m : ℕ} (M : Matrix (Fin p) (Fin k) ℝ)
    (x x₀ : Fin p → ℝ) (I : Fin m ↪o Fin p) (J : Fin m ↪o Fin (k + 1)) {b : Fin m}
    (hb : J b = Fin.last k) :
    |((appendCol M (x - x₀)).submatrix I J).det| ≤
      |((appendCol M x).submatrix I J).det| + |((appendCol M x₀).submatrix I J).det| := by
  let B₁ : Matrix (Fin m) (Fin m) ℝ := (appendCol M x).submatrix I J
  have hupd_sub : B₁.updateCol b (fun a ↦ x (I a) - x₀ (I a)) =
      (appendCol M (x - x₀)).submatrix I J := by
    ext a c
    by_cases hcb : c = b
    · subst hcb; simp [B₁, hb]
    · have hjc : J c ≠ Fin.last k := fun h ↦ hcb (J.injective (h.trans hb.symm))
      obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.mpr hjc
      simp [B₁, updateCol_ne hcb, ← hj']
  have hupd_x : B₁.updateCol b (fun a ↦ x (I a)) = B₁ := by
    ext a c
    by_cases hcb : c = b
    · subst hcb; simp [B₁, hb]
    · simp [updateCol_ne hcb]
  have hupd_x₀ : B₁.updateCol b (fun a ↦ x₀ (I a)) = (appendCol M x₀).submatrix I J := by
    ext a c
    by_cases hcb : c = b
    · subst hcb; simp [B₁, hb]
    · have hjc : J c ≠ Fin.last k := fun h ↦ hcb (J.injective (h.trans hb.symm))
      obtain ⟨j', hj'⟩ := Fin.exists_castSucc_eq.mpr hjc
      simp [B₁, updateCol_ne hcb, ← hj']
  have hcol_eq : (fun a ↦ x (I a) - x₀ (I a)) =
      (fun a ↦ x (I a)) + (-1 : ℝ) • (fun a ↦ x₀ (I a)) := by
    ext a; simp [sub_eq_add_neg]
  have hdet : ((appendCol M (x - x₀)).submatrix I J).det =
      B₁.det - ((appendCol M x₀).submatrix I J).det := by
    rw [← hupd_sub, hcol_eq, det_updateCol_add, det_updateCol_smul, hupd_x, hupd_x₀]
    ring
  rw [hdet]
  exact abs_sub _ _

/-- Subtracting two vectors in `colExtLocus C M R` lands in `colExtLocus (2 * max C 1) M (2 * R)`.
-/
theorem sub_mem_colExtLocus {C R : ℝ} {p k : ℕ} {M : Matrix (Fin p) (Fin k) ℝ} (hR : 0 ≤ R)
    {x x₀ : Fin p → ℝ} (hx : x ∈ colExtLocus C M R) (hx₀ : x₀ ∈ colExtLocus C M R) :
    x - x₀ ∈ colExtLocus (2 * max C 1) M (2 * R) := by
  have hC1 : 1 ≤ 2 * max C 1 := by linarith [le_max_right C 1]
  refine ⟨fun j hj1 hjmin ↦ ?_, fun hkp ↦ ?_⟩
  · have hnn : 0 ≤ 2 * max C 1 * maxSubdet j M :=
      mul_nonneg (zero_le_one.trans hC1) (maxSubdet_nonneg j M)
    refine (maxSubdet_le_iff hnn).mpr fun I J ↦ ?_
    by_cases hex : ∃ b : Fin j, J b = Fin.last k
    · obtain ⟨b, hb⟩ := hex
      have h1 : |((appendCol M x).submatrix I J).det| ≤ C * maxSubdet j M :=
        (abs_det_submatrix_le_maxSubdet _ I J).trans (hx.1 j hj1 hjmin)
      have h2 : |((appendCol M x₀).submatrix I J).det| ≤ C * maxSubdet j M :=
        (abs_det_submatrix_le_maxSubdet _ I J).trans (hx₀.1 j hj1 hjmin)
      have hCle : C ≤ max C 1 := le_max_left C 1
      have hM_nn : 0 ≤ maxSubdet j M := maxSubdet_nonneg j M
      exact (abs_det_appendCol_sub_le M x x₀ I J hb).trans (by nlinarith)
    · push Not at hex
      let J' : Fin j → Fin k := fun b ↦
        ⟨(J b).1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (J b).2) (Fin.val_ne_of_ne (hex b))⟩
      have hsub : (appendCol M (x - x₀)).submatrix I J = M.submatrix I J' := by
        ext a b
        have hJb : J b = (J' b).castSucc := Fin.ext rfl
        simp [hJb]
      rw [hsub]
      exact (abs_det_submatrix_le_maxSubdet M I J').trans
        (le_mul_of_one_le_left (maxSubdet_nonneg j M) hC1)
  · refine (maxSubdet_le_iff (by positivity : 0 ≤ 2 * R)).mpr fun I J ↦ ?_
    obtain ⟨b, hb⟩ :=
      ((Fintype.bijective_iff_injective_and_card J).mpr ⟨J.injective, rfl⟩).2 (Fin.last k)
    have h1 : |((appendCol M x).submatrix I J).det| ≤ R :=
      (abs_det_submatrix_le_maxSubdet _ I J).trans (hx.2 hkp)
    have h2 : |((appendCol M x₀).submatrix I J).det| ≤ R :=
      (abs_det_submatrix_le_maxSubdet _ I J).trans (hx₀.2 hkp)
    exact (abs_det_appendCol_sub_le M x x₀ I J hb).trans (by linarith)

/-- The `0`-indexed column-extension singular-value threshold $\tau_i(M, R)$ for
`M : Matrix (Fin p) (Fin k) ℝ`: equal to `matrixSingularValue M i` for `i < k`, to
`min (matrixSingularValue M (k - 1)) ((maxSubdet k M)⁻¹ * R)` for `k ≤ i` and `1 ≤ k`, and to `R`
for `k = 0`. -/
def colExtBound {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (R : ℝ) (i : ℕ) : ℝ :=
  if i < k then matrixSingularValue M i
  else if 1 ≤ k then min (matrixSingularValue M (k - 1)) ((maxSubdet k M)⁻¹ * R)
  else R

/-- Definitional expansion of `Matrix.colExtBound`. -/
theorem colExtBound_def {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (R : ℝ) (i : ℕ) :
    colExtBound M R i =
      if i < k then matrixSingularValue M i
      else if 1 ≤ k then min (matrixSingularValue M (k - 1)) ((maxSubdet k M)⁻¹ * R)
      else R :=
  rfl

/-- Below `k`, `colExtBound M R i` equals `matrixSingularValue M i`. -/
theorem colExtBound_of_lt {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (R : ℝ) {i : ℕ} (hi : i < k) :
    colExtBound M R i = matrixSingularValue M i := by
  simp [colExtBound_def, hi]

/-- At and above `k ≥ 1`, `colExtBound M R i` equals
`min (matrixSingularValue M (k - 1)) ((maxSubdet k M)⁻¹ * R)`. -/
theorem colExtBound_of_le_of_pos {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (R : ℝ) (hk : 1 ≤ k)
    {i : ℕ} (hi : k ≤ i) :
    colExtBound M R i = min (matrixSingularValue M (k - 1)) ((maxSubdet k M)⁻¹ * R) := by
  simp [colExtBound_def, not_lt_of_ge hi, hk]

/-- When `k = 0`, `colExtBound M R i = R` for every `i`. -/
@[simp, grind =]
theorem colExtBound_zero_cols {p : ℕ} (M : Matrix (Fin p) (Fin 0) ℝ) (R : ℝ) (i : ℕ) :
    colExtBound M R i = R := by
  simp [colExtBound_def]

/-- `colExtBound M R i` is nonnegative whenever `0 ≤ R`. -/
theorem colExtBound_nonneg {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) {R : ℝ} (hR : 0 ≤ R)
    (i : ℕ) : 0 ≤ colExtBound M R i := by
  rw [colExtBound_def]
  split_ifs
  · exact matrixSingularValue_nonneg M i
  · exact le_min (matrixSingularValue_nonneg M (k - 1))
      (mul_nonneg (inv_nonneg.mpr (maxSubdet_nonneg k M)) hR)
  · exact hR

/-- Doubling `R` multiplies `colExtBound M R i` by at most `2`. -/
theorem colExtBound_two_mul_le {p k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) (R : ℝ) (i : ℕ) :
    colExtBound M (2 * R) i ≤ 2 * colExtBound M R i := by
  rw [colExtBound_def, colExtBound_def]
  split_ifs
  · linarith [matrixSingularValue_nonneg M i]
  · rw [mul_min_of_nonneg _ _ zero_le_two]
    exact min_le_min (by linarith [matrixSingularValue_nonneg M (k - 1)]) (le_of_eq (by ring))
  · exact le_rfl

private lemma abs_mul_det_le_maxSubdet_appendCol_of_row_zero {p k r : ℕ}
    (N : Matrix (Fin p) (Fin k) ℝ) (y : Fin p → ℝ) {i : Fin p} (hzero : ∀ j : Fin k, N i j = 0)
    (rowTop : Fin r → Fin p) (J : Fin r → Fin k) :
    |y i| * |(N.submatrix rowTop J).det| ≤ maxSubdet (r + 1) (appendCol N y) := by
  let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
    (appendCol N y).submatrix (Fin.snoc rowTop i) (Fin.snoc (Fin.castSucc ∘ J) (Fin.last k))
  have hBdet : |B.det| = |y i| * |(N.submatrix rowTop J).det| := by
    rw [det_succ_row B (Fin.last r), Finset.sum_eq_single (Fin.last r)]
    · have hpow : ((-1 : ℝ) ^ ((Fin.last r).1 + (Fin.last r).1)) = 1 := by
        rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hlast : B (Fin.last r) (Fin.last r) = y i := by simp [B]
      have hsub : B.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
          N.submatrix rowTop J := by ext a b; simp [B, Fin.succAbove_last]
      rw [hpow, one_mul, hlast, hsub, abs_mul]
    · intro b _ hb
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.mpr hb
      have h0 : B (Fin.last r) b'.castSucc = 0 := by simp [B, hzero (J b')]
      rw [h0, mul_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  exact hBdet.symm.trans_le (abs_det_submatrix_le_maxSubdet _ _ _)

private lemma geom_sum_one_add_mul (q A : ℝ) :
    ∀ n : ℕ, A + q * ∑ a ∈ Finset.range n, (1 + q) ^ a * A = (1 + q) ^ n * A
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, geom_sum_one_add_mul q A n, pow_succ]
    ring

/-- **Singular-vector box containment of the column-extension locus.** For every `p k : ℕ` and
`C > 0`, there exists `K > 0` depending only on `(C, p, k)` such that for every
`M : Matrix (Fin p) (Fin k) ℝ`, every full SVD `D` of `M`, every `R ≥ 0`, and every
`x ∈ colExtLocus C M R`, the vector `y := D.Uᵀ *ᵥ x` satisfies `x = D.U *ᵥ y` and
`|y i| ≤ K * colExtBound M R i.1` for all `i : Fin p`. -/
theorem exists_pos_colExtLocus_abs_mulVec_le (p k : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ K > 0, ∀ (M : Matrix (Fin p) (Fin k) ℝ) {D : FullSVD p k}, D.IsFullSVD M →
      ∀ {R : ℝ}, 0 ≤ R → ∀ {x : Fin p → ℝ}, x ∈ colExtLocus C M R →
        x = D.U *ᵥ (D.Uᵀ *ᵥ x) ∧
          ∀ i : Fin p, |(D.Uᵀ *ᵥ x) i| ≤ K * colExtBound M R i.1 := by
  let A₀ : ℝ := (2 ^ p : ℝ) ^ 2 * (2 ^ k : ℝ) ^ 2 * max C 1
  let K : ℝ := (1 + 2 ^ k : ℝ) ^ min p k * A₀
  have h1p : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; positivity
  have h1_le_K : (1 : ℝ) ≤ (1 + 2 ^ k : ℝ) ^ min p k := one_le_pow₀ (by linarith)
  have hA₀_le_K : A₀ ≤ K := le_mul_of_one_le_left hA₀_pos.le h1_le_K
  have hK_pos : 0 < K := lt_of_lt_of_le hA₀_pos hA₀_le_K
  refine ⟨K, hK_pos, fun M {D} hD {R} hR {x} hx ↦ ?_⟩
  have hU := hD.1
  have hV := hD.2.1
  have hM := hD.2.2.2.2
  let y : Fin p → ℝ := D.Uᵀ *ᵥ x
  have hxy : x = D.U *ᵥ y := by
    dsimp [y]; rw [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec]
  refine ⟨hxy, fun i ↦ ?_⟩
  let N : Matrix (Fin p) (Fin k) ℝ := D.sigmaMatrix * D.Vᵀ
  have hNy : D.Uᵀ * appendCol M x = appendCol N y := by
    have h1 : D.U * appendCol N y = appendCol M x := by
      rw [mul_appendCol, ← hxy, hM, FullSVD.eval_def, Matrix.mul_assoc]
    rw [← h1, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' (Fin p) ℝ).mp hU, Matrix.one_mul]
  have hNy_subdet : ∀ j : ℕ, maxSubdet j (appendCol N y) ≤
      (2 ^ p : ℝ) * maxSubdet j (appendCol M x) := fun j ↦ by
    rw [← hNy]
    exact (maxSubdet_orthogonal_mul_le j (transpose_mem_orthogonalGroup hU) _).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_two_pow p j)
        (maxSubdet_nonneg j _))
  have hM_prod : ∀ {j : ℕ}, j ≤ min p k → maxSubdet j M ≤
      (2 ^ p : ℝ) * (2 ^ k : ℝ) * ∏ b ∈ Finset.range j, matrixSingularValue M b := fun {j} hj ↦
    (maxSubdet_le_choose_mul_prod_matrixSingularValue M hj).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow p j)
          (by exact_mod_cast Nat.choose_le_two_pow k j) (Nat.cast_nonneg _) (by positivity))
        (Finset.prod_nonneg fun _ _ ↦ matrixSingularValue_nonneg M _)
  have h2p_sq_le_A₀ : (2 ^ p : ℝ) ^ 2 ≤ A₀ := by
    dsimp [A₀]
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1k) (le_max_right C 1))
  rcases eq_or_ne k 0 with rfl | hk0
  · have h1 := abs_mul_det_le_maxSubdet_appendCol_of_row_zero (i := i) N y
      (fun j ↦ j.elim0) Fin.elim0 Fin.elim0
    simp only [det_fin_zero, abs_one, mul_one] at h1
    have h2 : maxSubdet 1 (appendCol M x) ≤ R := hx.2 (lt_of_le_of_lt (Nat.zero_le _) i.2)
    have h2p_le_K : (2 ^ p : ℝ) ≤ K :=
      ((le_mul_of_one_le_left (by positivity) h1p).trans_eq (sq _).symm).trans
        (h2p_sq_le_A₀.trans hA₀_le_K)
    rw [colExtBound_zero_cols]
    exact (h1.trans ((hNy_subdet 1).trans (mul_le_mul_of_nonneg_left h2 (by positivity)))).trans
      (mul_le_mul_of_nonneg_right h2p_le_K hR)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hind : ∀ n : ℕ, ∀ hn : n < min p k,
      (∀ a ≤ n, 0 < matrixSingularValue M a) →
      |y ⟨n, hn.trans_le (min_le_left p k)⟩| ≤
        ((1 + 2 ^ k : ℝ) ^ n * A₀) * matrixSingularValue M n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hpos_sv
      have hnp : n ≤ p := (hn.trans_le (min_le_left p k)).le
      have hnk : n ≤ k := (hn.trans_le (min_le_right p k)).le
      have hn1p : n + 1 ≤ p := hn.trans_le (min_le_left p k)
      have hn1k : n + 1 ≤ k := hn.trans_le (min_le_right p k)
      obtain ⟨J, hJ⟩ := exists_orderEmb_abs_det_ge_inv_choose hV hnk
      let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        (appendCol N y).submatrix (Fin.castLE hn1p) (Fin.snoc (Fin.castSucc ∘ J) (Fin.last k))
      have hB_exp : B.det =
          (∑ a : Fin n, (-1 : ℝ) ^ (a.1 + n) * y (Fin.castLE hn1p a.castSucc) *
            (B.submatrix a.castSucc.succAbove Fin.castSucc).det) +
          y (Fin.castLE hn1p (Fin.last n)) * (B.submatrix Fin.castSucc Fin.castSucc).det := by
        rw [det_succ_column B (Fin.last n), Fin.sum_univ_castSucc]
        congr 1
        · exact Finset.sum_congr rfl fun a _ ↦ by simp [B, Fin.succAbove_last]
        · have hpow : ((-1 : ℝ) ^ ((Fin.last n).1 + (Fin.last n).1)) = 1 := by
            rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [hpow, one_mul]
          simp [B, Fin.succAbove_last]
      have htri : |y ⟨n, hn1p⟩| * |(B.submatrix Fin.castSucc Fin.castSucc).det| ≤
          |B.det| + ∑ a : Fin n, |y ⟨a.1, a.2.trans hn1p⟩| *
            |(B.submatrix a.castSucc.succAbove Fin.castSucc).det| := by
        have hsub_eq : y ⟨n, hn1p⟩ * (B.submatrix Fin.castSucc Fin.castSucc).det =
            B.det - ∑ a : Fin n, (-1 : ℝ) ^ (a.1 + n) * y ⟨a.1, a.2.trans hn1p⟩ *
              (B.submatrix a.castSucc.succAbove Fin.castSucc).det := by
          have h1 : y (Fin.castLE hn1p (Fin.last n)) = y ⟨n, hn1p⟩ := rfl
          have h2 : ∀ a : Fin n, y (Fin.castLE hn1p a.castSucc) = y ⟨a.1, a.2.trans hn1p⟩ :=
            fun _ ↦ rfl
          simp_rw [h1, h2] at hB_exp
          linarith
        rw [← abs_mul, hsub_eq]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      let P_n : ℝ := ∏ a ∈ Finset.range n, matrixSingularValue M a
      have hPn_pos : 0 < P_n :=
        Finset.prod_pos fun a ha ↦ hpos_sv a (Finset.mem_range.mp ha).le
      have hlead_ge : (2 ^ k : ℝ)⁻¹ * P_n ≤ |(B.submatrix Fin.castSucc Fin.castSucc).det| := by
        have hsub : B.submatrix Fin.castSucc Fin.castSucc = N.submatrix (Fin.castLE hnp) J := by
          ext a b; simp [B]
        rw [hsub, hD.det_submatrix_sigmaMatrix_mul_transpose (Fin.castLE hnp)
          (fun a ↦ a.2.trans_le hnk) J, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ matrixSingularValue_nonneg M _)]
        have hprod_eq : (∏ a : Fin n, matrixSingularValue M (Fin.castLE hnp a).1) = P_n := by
          simpa [P_n] using Fin.prod_univ_eq_prod_range (fun a ↦ matrixSingularValue M a) n
        have hch_le : (k.choose n : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.choose_le_two_pow k n
        rw [hprod_eq, mul_comm P_n]
        exact mul_le_mul_of_nonneg_right
          ((inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos hnk)) hch_le).trans hJ) hPn_pos.le
      have hB_le : |B.det| ≤
          (2 ^ p : ℝ) ^ 2 * (2 ^ k : ℝ) * C * P_n * matrixSingularValue M n := by
        have h2 := hx.1 (n + 1) (Nat.succ_pos n) hn
        have h3 := hM_prod (Nat.succ_le_of_lt hn)
        rw [Finset.prod_range_succ] at h3
        calc
          |B.det| ≤ (2 ^ p : ℝ) * (C * maxSubdet (n + 1) M) :=
            (abs_det_submatrix_le_maxSubdet _ _ _).trans
              ((hNy_subdet (n + 1)).trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          _ ≤ (2 ^ p : ℝ) * (C * ((2 ^ p : ℝ) * (2 ^ k : ℝ) *
                (P_n * matrixSingularValue M n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC.le) (by positivity)
          _ = (2 ^ p : ℝ) ^ 2 * (2 ^ k : ℝ) * C * P_n * matrixSingularValue M n := by ring
      have hsum_le : (∑ a : Fin n, |y ⟨a.1, a.2.trans hn1p⟩| *
          |(B.submatrix a.castSucc.succAbove Fin.castSucc).det|) ≤
          (∑ a ∈ Finset.range n, (1 + 2 ^ k : ℝ) ^ a * A₀) * P_n * matrixSingularValue M n := by
        rw [← Fin.sum_univ_eq_sum_range (fun a ↦ (1 + 2 ^ k : ℝ) ^ a * A₀) n, Finset.sum_mul,
          Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        have hya := ih a.1 a.2 (a.2.trans hn) fun b hb ↦ hpos_sv b (hb.trans a.2.le)
        have hminor_sub : B.submatrix a.castSucc.succAbove Fin.castSucc =
            N.submatrix (Fin.castLE hn1p ∘ a.castSucc.succAbove) J := by ext r' c'; simp [B]
        have hminor_le : |(B.submatrix a.castSucc.succAbove Fin.castSucc).det| ≤
            ∏ b : Fin n, matrixSingularValue M (a.castSucc.succAbove b).1 := by
          rw [hminor_sub, hD.det_submatrix_sigmaMatrix_mul_transpose _
            (fun b ↦ (a.castSucc.succAbove b).2.trans_le hn1k) J, abs_mul,
            abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ matrixSingularValue_nonneg M _)]
          exact mul_le_of_le_one_right
            (Finset.prod_nonneg fun _ _ ↦ matrixSingularValue_nonneg M _)
            (abs_det_submatrix_le_one_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hV)
              _ J)
        have hprod_all : matrixSingularValue M a.1 *
            (∏ b : Fin n, matrixSingularValue M (a.castSucc.succAbove b).1) =
            P_n * matrixSingularValue M n := by
          simpa only [Fin.val_castSucc, Fin.prod_univ_eq_prod_range, Finset.prod_range_succ, P_n]
            using (Fin.prod_univ_succAbove
              (fun b : Fin (n + 1) ↦ matrixSingularValue M b.1) a.castSucc).symm
        calc
          |y ⟨a.1, a.2.trans hn1p⟩| * |(B.submatrix a.castSucc.succAbove Fin.castSucc).det|
              ≤ (((1 + 2 ^ k : ℝ) ^ a.1 * A₀) * matrixSingularValue M a.1) *
                  (∏ b : Fin n, matrixSingularValue M (a.castSucc.succAbove b).1) :=
            mul_le_mul hya hminor_le (abs_nonneg _)
              (mul_nonneg (mul_nonneg (by positivity) hA₀_pos.le) (matrixSingularValue_nonneg M _))
          _ = ((1 + 2 ^ k : ℝ) ^ a.1 * A₀) * P_n * matrixSingularValue M n := by
            rw [mul_assoc, hprod_all]; ring
      have hfac_pos : 0 < (2 ^ k : ℝ)⁻¹ * P_n := mul_pos (by positivity) hPn_pos
      refine le_of_mul_le_mul_right ?_ hfac_pos
      have hstep := (mul_le_mul_of_nonneg_left hlead_ge (abs_nonneg _)).trans
        (htri.trans (add_le_add hB_le hsum_le))
      refine hstep.trans ?_
      have hC_le : (2 ^ k : ℝ) * ((2 ^ p : ℝ) ^ 2 * (2 ^ k : ℝ) * C) ≤ A₀ := by
        dsimp [A₀]
        have h1 : C ≤ max C 1 := le_max_left C 1
        nlinarith [pow_pos (zero_lt_two' ℝ) p, pow_pos (zero_lt_two' ℝ) k]
      have hgeom := geom_sum_one_add_mul (2 ^ k : ℝ) A₀ n
      have hcoef : (2 ^ p : ℝ) ^ 2 * (2 ^ k : ℝ) * C +
          ∑ a ∈ Finset.range n, (1 + 2 ^ k : ℝ) ^ a * A₀ ≤
          ((1 + 2 ^ k : ℝ) ^ n * A₀) * (2 ^ k : ℝ)⁻¹ := by
        rw [le_mul_inv_iff₀ (pow_pos zero_lt_two k), mul_comm _ (2 ^ k : ℝ), mul_add]
        exact (add_le_add hC_le le_rfl).trans_eq hgeom
      calc
        (2 ^ p : ℝ) ^ 2 * (2 ^ k : ℝ) * C * P_n * matrixSingularValue M n +
            (∑ a ∈ Finset.range n, (1 + 2 ^ k : ℝ) ^ a * A₀) * P_n * matrixSingularValue M n
            = ((2 ^ p : ℝ) ^ 2 * (2 ^ k : ℝ) * C +
                ∑ a ∈ Finset.range n, (1 + 2 ^ k : ℝ) ^ a * A₀) *
                (P_n * matrixSingularValue M n) := by ring
        _ ≤ (((1 + 2 ^ k : ℝ) ^ n * A₀) * (2 ^ k : ℝ)⁻¹) * (P_n * matrixSingularValue M n) :=
          mul_le_mul_of_nonneg_right hcoef (mul_nonneg hPn_pos.le (matrixSingularValue_nonneg M n))
        _ = (1 + 2 ^ k : ℝ) ^ n * A₀ * matrixSingularValue M n * ((2 ^ k : ℝ)⁻¹ * P_n) := by ring
  have hex_zero : ∃ r : ℕ, matrixSingularValue M r = 0 :=
    ⟨min p k, matrixSingularValue_of_le M le_rfl⟩
  classical
  let r₀ : ℕ := Nat.find hex_zero
  have hr₀_eq : matrixSingularValue M r₀ = 0 := Nat.find_spec hex_zero
  have hr₀_le : r₀ ≤ min p k := Nat.find_min' hex_zero (matrixSingularValue_of_le M le_rfl)
  have hr₀_pos_lt : ∀ a < r₀, 0 < matrixSingularValue M a := fun a ha ↦
    lt_of_le_of_ne (matrixSingularValue_nonneg M a) (Ne.symm (Nat.find_min hex_zero ha))
  by_cases hi_lt_r₀ : i.1 < r₀
  · have hi_min : i.1 < min p k := hi_lt_r₀.trans_le hr₀_le
    rw [colExtBound_of_lt M R (hi_min.trans_le (min_le_right p k))]
    have hyi := hind i.1 hi_min fun a ha ↦ hr₀_pos_lt a (ha.trans_lt hi_lt_r₀)
    have hK_ge : (1 + 2 ^ k : ℝ) ^ i.1 * A₀ ≤ K :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hi_min.le) hA₀_pos.le
    exact hyi.trans (mul_le_mul_of_nonneg_right hK_ge (matrixSingularValue_nonneg M i.1))
  · have hr₀_le_i : r₀ ≤ i.1 := not_lt.mp hi_lt_r₀
    rcases lt_or_eq_of_le hr₀_le with hr₀_lt_min | hr₀_eq_min
    · have hsv_i0 : matrixSingularValue M i.1 = 0 :=
        le_antisymm ((matrixSingularValue_antitone M hr₀_le_i).trans_eq hr₀_eq)
          (matrixSingularValue_nonneg M i.1)
      have hN_row0 : ∀ j : Fin k, N i j = 0 := fun j ↦ by
        dsimp [N]; rw [hD.sigmaMatrix_mul_transpose_apply]; split_ifs <;> simp [hsv_i0]
      have hr₀p : r₀ ≤ p := hr₀_lt_min.le.trans (min_le_left p k)
      have hr₀k : r₀ ≤ k := hr₀_lt_min.le.trans (min_le_right p k)
      obtain ⟨J, hJ⟩ := exists_orderEmb_abs_det_ge_inv_choose hV hr₀k
      have h1 := abs_mul_det_le_maxSubdet_appendCol_of_row_zero N y hN_row0 (Fin.castLE hr₀p) J
      rw [hD.det_submatrix_sigmaMatrix_mul_transpose (Fin.castLE hr₀p)
        (fun a ↦ a.2.trans_le hr₀k) J, abs_mul,
        abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ matrixSingularValue_nonneg M _)] at h1
      have hsub_zero : maxSubdet (r₀ + 1) M = 0 := by
        have hub := hM_prod (Nat.succ_le_of_lt hr₀_lt_min)
        rw [Finset.prod_range_succ, hr₀_eq, mul_zero, mul_zero] at hub
        exact le_antisymm hub (maxSubdet_nonneg _ M)
      have hrhs0 : maxSubdet (r₀ + 1) (appendCol N y) ≤ 0 := by
        have h2 := hx.1 (r₀ + 1) (Nat.succ_pos r₀) hr₀_lt_min
        rw [hsub_zero, mul_zero] at h2
        exact (hNy_subdet (r₀ + 1)).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2)
      have hfac_pos : 0 < (∏ a : Fin r₀, matrixSingularValue M (Fin.castLE hr₀p a).1) *
          |(D.Vᵀ.submatrix (fun a ↦ ⟨(Fin.castLE hr₀p a).1, a.2.trans_le hr₀k⟩) J).det| :=
        mul_pos (Finset.prod_pos fun a _ ↦ hr₀_pos_lt a.1 a.2)
          (lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hr₀k))) hJ)
      have hyi0 : |y i| = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_left (h1.trans hrhs0) hfac_pos) (abs_nonneg _)
      rw [hyi0]
      exact mul_nonneg hK_pos.le (colExtBound_nonneg M hR i.1)
    · have hmin_le_i : min p k ≤ i.1 := hr₀_eq_min ▸ hr₀_le_i
      have hki : k ≤ i.1 := by have := i.2; omega
      have hkp_lt : k < p := lt_of_le_of_lt hki i.2
      have hk_min : k ≤ min p k := le_min hkp_lt.le le_rfl
      rw [colExtBound_of_le_of_pos M R hk1 hki, mul_min_of_nonneg _ _ hK_pos.le]
      have hN_row0 : ∀ j : Fin k, N i j = 0 := fun j ↦ by
        have hn : ¬ i.1 < k := not_lt_of_ge hki
        simp [N, hD.sigmaMatrix_mul_transpose_apply, hn]
      have hk_pos_sv : ∀ a < k, 0 < matrixSingularValue M a := fun a ha ↦
        hr₀_pos_lt a (by omega)
      refine le_min ?_ ?_
      · have hk_sub_p : k - 1 ≤ p := by omega
        have hk_sub_k : k - 1 ≤ k := Nat.sub_le k 1
        obtain ⟨J, hJ⟩ := exists_orderEmb_abs_det_ge_inv_choose hV hk_sub_k
        have h1 := abs_mul_det_le_maxSubdet_appendCol_of_row_zero N y hN_row0
          (Fin.castLE hk_sub_p) J
        rw [Nat.sub_add_cancel hk1, hD.det_submatrix_sigmaMatrix_mul_transpose
          (Fin.castLE hk_sub_p) (fun a ↦ a.2.trans_le hk_sub_k) J, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ matrixSingularValue_nonneg M _)] at h1
        let P_pred : ℝ := ∏ a ∈ Finset.range (k - 1), matrixSingularValue M a
        have hP_pred_pos : 0 < P_pred :=
          Finset.prod_pos fun a ha ↦ hk_pos_sv a ((Finset.mem_range.mp ha).trans_le hk_sub_k)
        have hprod_eq : (∏ a : Fin (k - 1), matrixSingularValue M (Fin.castLE hk_sub_p a).1) =
            P_pred := by
          simpa [P_pred] using Fin.prod_univ_eq_prod_range (fun a ↦ matrixSingularValue M a) (k - 1)
        have hJ_ge : (2 ^ k : ℝ)⁻¹ ≤
            |(D.Vᵀ.submatrix (fun a ↦ ⟨(Fin.castLE hk_sub_p a).1, a.2.trans_le hk_sub_k⟩) J).det| :=
          (inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos hk_sub_k))
            (by exact_mod_cast Nat.choose_le_two_pow k (k - 1))).trans hJ
        have hprod_k : (∏ b ∈ Finset.range k, matrixSingularValue M b) =
            P_pred * matrixSingularValue M (k - 1) := by
          conv_lhs => arg 1; rw [← Nat.sub_add_cancel hk1]
          exact Finset.prod_range_succ _ _
        have hlhs : |y i| * (P_pred * (2 ^ k : ℝ)⁻¹) ≤
            (2 ^ p : ℝ) * (C * ((2 ^ p : ℝ) * (2 ^ k : ℝ) *
              (P_pred * matrixSingularValue M (k - 1)))) := by
          calc
            |y i| * (P_pred * (2 ^ k : ℝ)⁻¹)
                ≤ |y i| * ((∏ a : Fin (k - 1), matrixSingularValue M (Fin.castLE hk_sub_p a).1) *
                    |(D.Vᵀ.submatrix _ J).det|) := by
              rw [hprod_eq]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_ge hP_pred_pos.le)
                (abs_nonneg _)
            _ ≤ maxSubdet k (appendCol N y) := h1
            _ ≤ (2 ^ p : ℝ) * (C * maxSubdet k M) :=
              (hNy_subdet k).trans (mul_le_mul_of_nonneg_left (hx.1 k hk1 hk_min) (by positivity))
            _ ≤ (2 ^ p : ℝ) * (C * ((2 ^ p : ℝ) * (2 ^ k : ℝ) *
                  (P_pred * matrixSingularValue M (k - 1)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hprod_k ▸ hM_prod hk_min) hC.le) (by positivity)
        have hy_le : |y i| ≤
            (2 ^ p : ℝ) ^ 2 * (2 ^ k : ℝ) ^ 2 * C * matrixSingularValue M (k - 1) := by
          refine le_of_mul_le_mul_right ?_ (mul_pos hP_pred_pos (by positivity : 0 < (2 ^ k : ℝ)⁻¹))
          refine hlhs.trans_eq ?_
          have h2k_ne : (2 ^ k : ℝ) ≠ 0 := pow_ne_zero k two_ne_zero
          field_simp [h2k_ne]
        have hK_ge : (2 ^ p : ℝ) ^ 2 * (2 ^ k : ℝ) ^ 2 * C ≤ K :=
          (mul_le_mul_of_nonneg_left (le_max_left C 1) (by positivity)).trans hA₀_le_K
        exact hy_le.trans (mul_le_mul_of_nonneg_right hK_ge (matrixSingularValue_nonneg M _))
      · have h1 := abs_mul_det_le_maxSubdet_appendCol_of_row_zero N y hN_row0
          (Fin.castLE hkp_lt.le) id
        rw [hD.det_submatrix_sigmaMatrix_mul_transpose (Fin.castLE hkp_lt.le)
          (fun a ↦ a.2) id, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ matrixSingularValue_nonneg M _)] at h1
        have hVt_det : |(D.Vᵀ.submatrix (fun a : Fin k ↦ ⟨(Fin.castLE hkp_lt.le a).1, a.2⟩)
            id).det| = 1 := by
          have heq : D.Vᵀ.submatrix (fun a : Fin k ↦ ⟨(Fin.castLE hkp_lt.le a).1, a.2⟩) id =
              D.Vᵀ := by ext; rfl
          rw [heq, det_transpose]
          exact abs_det_eq_one_of_mem_orthogonalGroup hV
        let P_k : ℝ := ∏ a ∈ Finset.range k, matrixSingularValue M a
        have hPk_eq : (∏ a : Fin k, matrixSingularValue M (Fin.castLE hkp_lt.le a).1) = P_k := by
          simpa [P_k] using Fin.prod_univ_eq_prod_range (fun a ↦ matrixSingularValue M a) k
        rw [hVt_det, mul_one, hPk_eq] at h1
        have hMk_le : maxSubdet k M ≤ (2 ^ p : ℝ) * P_k := by
          have h3 := maxSubdet_le_choose_mul_prod_matrixSingularValue M hk_min
          rw [Nat.choose_self, Nat.cast_one, mul_one] at h3
          exact h3.trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_two_pow p k)
            (Finset.prod_nonneg fun _ _ ↦ matrixSingularValue_nonneg M _))
        have hMk_pos : 0 < maxSubdet k M :=
          lt_of_lt_of_le
            (mul_pos (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkp_lt.le))
              (Nat.cast_pos.mpr (Nat.choose_pos le_rfl)))) (Finset.prod_pos fun a ha ↦
              hk_pos_sv a (Finset.mem_range.mp ha)))
            (inv_choose_mul_prod_matrixSingularValue_le_maxSubdet M hk_min)
        have hlhs : |y i| * ((2 ^ p : ℝ)⁻¹ * maxSubdet k M) ≤ (2 ^ p : ℝ) * R :=
          (mul_le_mul_of_nonneg_left
            ((inv_mul_le_iff₀ (pow_pos zero_lt_two p)).mpr hMk_le) (abs_nonneg _)).trans
            (h1.trans ((hNy_subdet (k + 1)).trans
              (mul_le_mul_of_nonneg_left (hx.2 hkp_lt) (by positivity))))
        have hy_le : |y i| ≤ (2 ^ p : ℝ) ^ 2 * ((maxSubdet k M)⁻¹ * R) := by
          refine le_of_mul_le_mul_right ?_
            (mul_pos (by positivity : 0 < (2 ^ p : ℝ)⁻¹) hMk_pos)
          refine hlhs.trans_eq ?_
          have h2p_ne : (2 ^ p : ℝ) ≠ 0 := pow_ne_zero p two_ne_zero
          have hMk_ne : maxSubdet k M ≠ 0 := hMk_pos.ne'
          field_simp [h2p_ne, hMk_ne]
        exact hy_le.trans (mul_le_mul_of_nonneg_right (h2p_sq_le_A₀.trans hA₀_le_K)
          (mul_nonneg (inv_nonneg.mpr hMk_pos.le) hR))

end ColExtLocus

/-! ### 2. Thickened Volume of Rescaled Hyperplane Slices -/

section HyperplaneSliceVolume

/-- If `|W j i| ≤ K * B j i` entrywise with `0 ≤ K`, then every order-`r` maximal subdeterminant of
`W` is bounded by `r! * K ^ r` times the maximum product of `B` over pairs of injective embeddings
`Fin r ↪ Fin d`. -/
theorem maxSubdet_le_factorial_mul_of_abs_apply_le {d r : ℕ} (W : Matrix (Fin d) (Fin d) ℝ)
    {K : ℝ} (hK : 0 ≤ K) {B : Fin d → Fin d → ℝ}
    (hW : ∀ i j : Fin d, |W j i| ≤ K * B j i) :
    maxSubdet r W ≤ (r.factorial : ℝ) * K ^ r *
      Finset.fold max 0
        (fun P : (Fin r ↪ Fin d) × (Fin r ↪ Fin d) ↦ ∏ l : Fin r, B (P.1 l) (P.2 l))
        Finset.univ := by
  let M_fold : ℝ := Finset.fold max 0
    (fun P : (Fin r ↪ Fin d) × (Fin r ↪ Fin d) ↦ ∏ l : Fin r, B (P.1 l) (P.2 l)) Finset.univ
  have hM_nn : 0 ≤ M_fold := (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  have hrhs_nn : 0 ≤ (r.factorial : ℝ) * K ^ r * M_fold :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hK r)) hM_nn
  refine (maxSubdet_le_iff hrhs_nn).mpr fun I J ↦ ?_
  rw [det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ σ : Equiv.Perm (Fin r), |Equiv.Perm.sign σ • ∏ l : Fin r, W (I (σ l)) (J l)|
        ≤ ∑ _ : Equiv.Perm (Fin r), (K ^ r * M_fold) := Finset.sum_le_sum fun σ _ ↦ by
      have hsign : |Equiv.Perm.sign σ • ∏ l : Fin r, W (I (σ l)) (J l)| =
          ∏ l : Fin r, |W (I (σ l)) (J l)| := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ, Finset.abs_prod]
      rw [hsign]
      let Pσ : (Fin r ↪ Fin d) × (Fin r ↪ Fin d) :=
        (σ.toEmbedding.trans I.toEmbedding, J.toEmbedding)
      have hP_le : (∏ l : Fin r, B (I (σ l)) (J l)) ≤ M_fold :=
        (Finset.le_fold_max _).mpr (Or.inr ⟨Pσ, Finset.mem_univ Pσ, le_rfl⟩)
      calc
        ∏ l : Fin r, |W (I (σ l)) (J l)| ≤ ∏ l : Fin r, (K * B (I (σ l)) (J l)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ hW (J l) (I (σ l))
        _ = K ^ r * ∏ l : Fin r, B (I (σ l)) (J l) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ K ^ r * M_fold := mul_le_mul_of_nonneg_left hP_le (pow_nonneg hK r)
    _ = (r.factorial : ℝ) * K ^ r * M_fold := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc]

private lemma exists_pivot_col_of_lt_abs_entry {d k : ℕ} (M : Matrix (Fin (d + 1)) (Fin k) ℝ)
    {D : FullSVD (d + 1) k} (hD : D.IsFullSVD M) {ε : ℝ} (hε : 0 < ε) {j₀ : Fin k}
    (hM_bot : ε * matrixSingularValue M 0 < |M (Fin.last d) j₀|) :
    ∃ a₀ : Fin (min (d + 1) k),
      let η := min 1 (ε / ((min (d + 1) k : ℕ) : ℝ))
      0 < η ∧ η ≤ 1 ∧
        η ≤ |D.U (Fin.last d) ⟨a₀.1, a₀.2.trans_le (min_le_left (d + 1) k)⟩| ∧
        η * matrixSingularValue M 0 ≤ matrixSingularValue M a₀.1 := by
  let m : ℕ := min (d + 1) k
  have hm_pos : 0 < m := Nat.lt_min.mpr ⟨Nat.succ_pos d, Nat.zero_lt_of_lt j₀.2⟩
  have hm_cast_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let η : ℝ := min 1 (ε / (m : ℝ))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε hm_cast_pos)
  have hη_le1 : η ≤ 1 := min_le_left _ _
  have hU := hD.1
  have hV := hD.2.1
  have hM_eq := hD.2.2.2.2
  have hbot_sum : M (Fin.last d) j₀ =
      ∑ a : Fin m, D.U (Fin.last d) ⟨a.1, a.2.trans_le (min_le_left (d + 1) k)⟩ *
        (matrixSingularValue M a.1 *
          D.Vᵀ ⟨a.1, a.2.trans_le (min_le_right (d + 1) k)⟩ j₀) := by
    conv_lhs => rw [hM_eq, FullSVD.eval_def, Matrix.mul_assoc]
    rw [Matrix.mul_apply]
    simp_rw [hD.sigmaMatrix_mul_transpose_apply]
    let emb : Fin m ↪ Fin (d + 1) := ⟨Fin.castLE (min_le_left (d + 1) k), Fin.castLE_injective _⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb)), Finset.sum_map]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hak : a.1 < k := a.2.trans_le (min_le_right (d + 1) k)
      simp only [emb, Function.Embedding.coeFn_mk, Fin.val_castLE, hak, ↓reduceDIte]
      rfl
    · intro r _ hr
      have hrk : ¬ r.1 < k := fun h ↦ hr <| Finset.mem_map.mpr
        ⟨⟨r.1, Nat.lt_min.mpr ⟨r.2, h⟩⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [hrk]
  have hub_sum : |M (Fin.last d) j₀| ≤
      ∑ a : Fin m, |D.U (Fin.last d) ⟨a.1, a.2.trans_le (min_le_left (d + 1) k)⟩| *
        matrixSingularValue M a.1 := by
    rw [hbot_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (matrixSingularValue_nonneg M a.1), ← mul_assoc]
    have hV_le : |D.Vᵀ ⟨a.1, a.2.trans_le (min_le_right (d + 1) k)⟩ j₀| ≤ 1 := by
      simpa only [det_fin_one, submatrix_apply] using
        abs_det_submatrix_le_one_of_mem_orthogonalGroup (k := 1) (transpose_mem_orthogonalGroup hV)
          (fun _ ↦ ⟨a.1, a.2.trans_le (min_le_right (d + 1) k)⟩) (fun _ ↦ j₀)
    exact mul_le_of_le_one_right
      (mul_nonneg (abs_nonneg _) (matrixSingularValue_nonneg M a.1)) hV_le
  have hsv0_pos : 0 < matrixSingularValue M 0 := by
    refine lt_of_le_of_ne (matrixSingularValue_nonneg M 0) fun h0 ↦ ?_
    have hsum0 : (∑ a : Fin m, |D.U (Fin.last d) ⟨a.1, a.2.trans_le (min_le_left (d + 1) k)⟩| *
        matrixSingularValue M a.1) = 0 := Finset.sum_eq_zero fun a _ ↦ by
      have ha0 : matrixSingularValue M a.1 = 0 := le_antisymm
        ((matrixSingularValue_antitone M (Nat.zero_le a.1)).trans_eq h0.symm)
        (matrixSingularValue_nonneg M a.1)
      rw [ha0, mul_zero]
    rw [← h0, mul_zero] at hM_bot
    linarith [hM_bot, hub_sum]
  have hsum_ge : ∑ a : Fin m, |D.U (Fin.last d) ⟨a.1, a.2.trans_le (min_le_left (d + 1) k)⟩| *
      matrixSingularValue M a.1 ≥ ∑ _ : Fin m, ((ε / (m : ℝ)) * matrixSingularValue M 0) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_div_cancel₀ _ hm_cast_pos.ne']
    exact hM_bot.le.trans hub_sum
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_le_of_sum_le ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ hsum_ge
  let u₀ : Fin (d + 1) := ⟨a₀.1, a₀.2.trans_le (min_le_left (d + 1) k)⟩
  have hU_le1 : |D.U (Fin.last d) u₀| ≤ 1 := by
    simpa only [det_fin_one, submatrix_apply] using
      abs_det_submatrix_le_one_of_mem_orthogonalGroup (k := 1) hU
        (fun _ ↦ Fin.last d) (fun _ ↦ u₀)
  have hη_le_div : η ≤ ε / (m : ℝ) := min_le_right _ _
  have hprod_ge :
      η * matrixSingularValue M 0 ≤ |D.U (Fin.last d) u₀| * matrixSingularValue M a₀.1 :=
    (mul_le_mul_of_nonneg_right hη_le_div hsv0_pos.le).trans ha₀
  refine ⟨a₀, hη_pos, hη_le1, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ hsv0_pos
    exact hprod_ge.trans (mul_le_mul_of_nonneg_left
      (matrixSingularValue_antitone M (Nat.zero_le a₀.1)) (abs_nonneg _))
  · exact hprod_ge.trans
      (mul_le_of_le_one_left (matrixSingularValue_nonneg M a₀.1) hU_le1)

/-- **Thickened volume bound for coordinate-rescaled hyperplane slices of the column-extension
locus (`ℓ^∞` cube thickening).** Let `d k : ℕ` and `C > 0`. There exists `K₂ > 0` depending only on
`(d, k, C)` (independent of `ε`) such that for every `ε > 0`, there exists `K₁ > 0` depending only
on `(ε, d, k, C)` with the following property: for every `μ : Fin d → ℝ` (`∀ j, 0 < μ j`), every
`M : Matrix (Fin (d + 1)) (Fin k) ℝ` having some column `j₀ : Fin k` with
`ε * matrixSingularValue M 0 < |M (Fin.last d) j₀|`, every `R ≥ 0`, and every `A : ℝ`, there exists
`W : Matrix (Fin d) (Fin d) ℝ` satisfying:
1. `|W j i| ≤ K₂ * (μ j)⁻¹ * min (colExtBound M R (i.1 + 1)) (μ j ^ 2)` for all `i j : Fin d`;
2. `maxSubdet r W ≤ r! * K₂ ^ r * max_{α, β : Fin r ↪ Fin d} ∏ l, ...` for all `1 ≤ r ≤ d`;
3. the Lebesgue measure of `{(fun j ↦ (μ j)⁻¹ * x j.castSucc) + w | x ∈ colExtLocus C M R,
   x (Fin.last d) = A, ∀ j, |x j.castSucc| ≤ C * μ j ^ 2, ∀ j, |w j| ≤ 1}` is at most
   `K₁ * (1 + ∑ r ∈ Icc 1 d, maxSubdet r W)`. -/
theorem exists_pos_volume_hyperplane_colExtLocus_le (d k : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ K₂ > 0, ∀ {ε : ℝ}, 0 < ε →
      ∃ K₁ > 0, ∀ {μ : Fin d → ℝ}, (∀ j, 0 < μ j) →
        ∀ (M : Matrix (Fin (d + 1)) (Fin k) ℝ) {j₀ : Fin k},
          ε * matrixSingularValue M 0 < |M (Fin.last d) j₀| →
          ∀ {R : ℝ}, 0 ≤ R → ∀ (A : ℝ),
            ∃ W : Matrix (Fin d) (Fin d) ℝ,
              (∀ i j : Fin d,
                |W j i| ≤ K₂ * ((μ j)⁻¹ * min (colExtBound M R (i.1 + 1)) (μ j ^ 2))) ∧
              (∀ r : ℕ, 1 ≤ r → r ≤ d →
                maxSubdet r W ≤ (r.factorial : ℝ) * K₂ ^ r *
                  Finset.fold max 0
                    (fun P : (Fin r ↪ Fin d) × (Fin r ↪ Fin d) ↦
                      ∏ l : Fin r,
                        (μ (P.1 l))⁻¹ * min (colExtBound M R ((P.2 l).1 + 1)) (μ (P.1 l) ^ 2))
                    Finset.univ) ∧
              (volume : Measure (Fin d → ℝ))
                {u | ∃ (x : Fin (d + 1) → ℝ) (w : Fin d → ℝ),
                  x ∈ colExtLocus C M R ∧ x (Fin.last d) = A ∧
                  (∀ j : Fin d, |x j.castSucc| ≤ C * μ j ^ 2) ∧
                  (∀ j : Fin d, |w j| ≤ 1) ∧
                  u = (fun j ↦ (μ j)⁻¹ * x j.castSucc) + w} ≤
                ENNReal.ofReal (K₁ * (1 + ∑ r ∈ Finset.Icc 1 d, maxSubdet r W)) := by
  let C' : ℝ := 2 * max C 1
  have hC'_pos : 0 < C' := by dsimp [C']; positivity
  obtain ⟨K_box, hK_box, hbox_ext⟩ := exists_pos_colExtLocus_abs_mulVec_le (d + 1) k hC'_pos
  obtain ⟨C_clip, hC_clip, hclip⟩ := exists_pos_clipped_parallelepiped_basis d
  obtain ⟨C_zon, hC_zon, hzon⟩ := exists_pos_volume_thickened_zonotope_box_le d
  let K₂ : ℝ := C_clip * max K_box (2 * C)
  have hK₂_pos : 0 < K₂ := mul_pos hC_clip (lt_max_of_lt_left hK_box)
  refine ⟨K₂, hK₂_pos, fun {ε} hε ↦ ?_⟩
  let m : ℕ := min (d + 1) k
  let η_min : ℝ := min 1 (ε / (max m 1 : ℝ))
  have hη_min_pos : 0 < η_min := lt_min zero_lt_one (div_pos hε (by positivity))
  let δ_min : ℝ := η_min ^ 2 / 4
  have hδ_min_pos : 0 < δ_min := by dsimp [δ_min]; positivity
  let K₁ : ℝ := (δ_min⁻¹) ^ d * C_zon
  have hK₁_pos : 0 < K₁ := mul_pos (pow_pos (inv_pos.mpr hδ_min_pos) d) hC_zon
  refine ⟨K₁, hK₁_pos, fun {μ} hμ M {j₀} hM_bot {R} hR A ↦ ?_⟩
  let B_entry : Fin d → Fin d → ℝ := fun j i ↦
    (μ j)⁻¹ * min (colExtBound M R (i.1 + 1)) (μ j ^ 2)
  have hB_nn : ∀ j i : Fin d, 0 ≤ B_entry j i := fun j i ↦
    mul_nonneg (inv_nonneg.mpr (hμ j).le)
      (le_min (colExtBound_nonneg M hR (i.1 + 1)) (sq_nonneg _))
  let E : Set (Fin d → ℝ) :=
    {u | ∃ (x : Fin (d + 1) → ℝ) (w : Fin d → ℝ),
      x ∈ colExtLocus C M R ∧ x (Fin.last d) = A ∧
      (∀ j : Fin d, |x j.castSucc| ≤ C * μ j ^ 2) ∧
      (∀ j : Fin d, |w j| ≤ 1) ∧
      u = (fun j ↦ (μ j)⁻¹ * x j.castSucc) + w}
  rcases eq_or_ne d 0 with rfl | hd0
  · refine ⟨0, fun i ↦ i.elim0, fun r hr1 hrd ↦ by omega, ?_⟩
    have hvol : (volume : Measure (Fin 0 → ℝ)) (Set.Icc 0 0) = 1 := by
      simpa using (Real.volume_Icc_pi (a := (0 : Fin 0 → ℝ)) (b := 0))
    refine (measure_mono (t := Set.Icc (0 : Fin 0 → ℝ) 0)
      fun z _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩).trans ?_
    rw [hvol]
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero, mul_one,
      K₁, pow_zero, one_mul]
    have hC_zon_ge1 : 1 ≤ C_zon := by
      have hsub0 : Set.Icc (0 : Fin 0 → ℝ) 0 ⊆
          {z | ∃ t w : Fin 0 → ℝ, (∀ i, |t i| ≤ 1) ∧ (∀ j, |w j| ≤ 1) ∧ z = 0 *ᵥ t + w} :=
        fun z _ ↦ ⟨0, z, fun i ↦ i.elim0, fun j ↦ j.elim0, Subsingleton.elim _ _⟩
      have h1 : (1 : ENNReal) ≤ ENNReal.ofReal C_zon := by
        simpa only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero,
          mul_one] using hvol.symm.trans_le ((measure_mono hsub0).trans (hzon 0))
      exact (ENNReal.ofReal_le_ofReal_iff hC_zon.le).mp (by simpa using h1)
    exact ENNReal.one_le_ofReal.mpr hC_zon_ge1
  by_cases hE : E.Nonempty
  · obtain ⟨u₀_vec, x₀, w₀, hx₀_mem, hx₀_last, hx₀_box, hw₀_box, hu₀_eq⟩ := hE
    let D := canonicalFullSVD M
    have hD : D.IsFullSVD M := isFullSVD_canonicalFullSVD M
    have hU := hD.1
    obtain ⟨a₀, hη_pos, hη_le1, hη_le_U, hη_sv⟩ :=
      exists_pivot_col_of_lt_abs_entry M hD hε hM_bot
    let η : ℝ := min 1 (ε / (m : ℝ))
    let δ : ℝ := η ^ 2 / 4
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_le_quarter : δ ≤ 1 / 4 := by
      dsimp [δ]; nlinarith [hη_pos, hη_le1]
    have hm_ge1 : 1 ≤ m := Nat.lt_min.mpr ⟨Nat.succ_pos d, Nat.zero_lt_of_lt j₀.2⟩
    have hη_eq_min : η = η_min := by
      dsimp [η, η_min]; rw [max_eq_left (Nat.one_le_cast.mpr hm_ge1)]
    have hδ_eq_min : δ = δ_min := by dsimp [δ, δ_min]; rw [hη_eq_min]
    let u₀ : Fin (d + 1) := ⟨a₀.1, a₀.2.trans_le (min_le_left (d + 1) k)⟩
    have hU_piv_ne : D.U (Fin.last d) u₀ ≠ 0 :=
      fun h0 ↦ (by rw [h0, abs_zero] at hη_le_U; linarith : False)
    let ratio : Fin d → ℝ := fun i ↦ D.U (Fin.last d) (u₀.succAbove i) / D.U (Fin.last d) u₀
    let Vmat : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j i ↦
      (η / 2) * (D.U j.castSucc (u₀.succAbove i) - ratio i * D.U j.castSucc u₀)
    have hVmat_indep : LinearIndependent ℝ Vmat.col := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let coeff' : Fin (d + 1) → ℝ :=
        (∑ i : Fin d, ((η / 2) * c i) • Pi.single (u₀.succAbove i) (1 : ℝ)) -
          (∑ i : Fin d, ((η / 2) * c i) * ratio i) • Pi.single u₀ (1 : ℝ)
      have hUw : D.U *ᵥ coeff' = 0 := by
        ext r
        refine Fin.lastCases ?_ (fun j ↦ ?_) r
        · simp only [coeff', mulVec_sub, mulVec_sum, mulVec_smul, mulVec_single, MulOpposite.op_one,
            one_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
            Pi.zero_apply]
          rw [Finset.sum_mul, sub_eq_zero]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [ratio]
          rw [mul_assoc ((η / 2) * c i), div_mul_cancel₀ _ hU_piv_ne, mul_assoc]
        · have hj := congrFun hc j
          simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, Vmat, of_apply,
            smul_eq_mul, Pi.zero_apply] at hj
          simp only [coeff', mulVec_sub, mulVec_sum, mulVec_smul, mulVec_single, MulOpposite.op_one,
            one_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
            Pi.zero_apply]
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hj
          ring
      have hcoeff'_zero : coeff' = 0 := by
        have h1 := congrArg (D.Uᵀ *ᵥ ·) hUw
        simpa only [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin (d + 1)) ℝ).mp hU, one_mulVec,
          mulVec_zero] using h1
      intro i
      have hi := congrFun hcoeff'_zero (u₀.succAbove i)
      simp only [coeff', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Fin.succAbove_ne u₀ i), mul_zero, sub_zero, Pi.zero_apply] at hi
      rw [Finset.sum_eq_single i
        (fun b _ hb ↦ by
          simp [Pi.single_eq_of_ne ((Fin.strictMono_succAbove u₀).injective.ne hb.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at hi
      simp only [Pi.single_eq_same, mul_one] at hi
      exact (mul_eq_zero.mp hi).resolve_left (by positivity)
    have hU_col_norm : ∀ r : Fin (d + 1),
        ‖WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc r)‖ ≤ 1 := fun r ↦ by
      have hsq : ‖WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc r)‖ ^ 2 ≤ 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, one_pow]
        simp only [Real.norm_eq_abs, sq_abs]
        have horth := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin (d + 1)) ℝ).mp hU) r) r
        simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, ← sq] at horth
        rw [Fin.sum_univ_castSucc] at horth
        linarith [sq_nonneg (D.U (Fin.last d) r)]
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hVmat_col_le1 : ∀ i : Fin d, ‖WithLp.toLp 2 (Vmat.col i)‖ ≤ 1 := fun i ↦ by
      have hcol_eq : WithLp.toLp 2 (Vmat.col i) =
          (η / 2) • (WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc (u₀.succAbove i)) -
            ratio i • WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc u₀)) := by
        ext j; simp [Vmat, Matrix.col]
      rw [hcol_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < η / 2)]
      have hrat_le : |ratio i| ≤ η⁻¹ := by
        dsimp [ratio]
        rw [abs_div]
        have htop_le1 : |D.U (Fin.last d) (u₀.succAbove i)| ≤ 1 := by
          simpa only [det_fin_one, submatrix_apply] using
            abs_det_submatrix_le_one_of_mem_orthogonalGroup (k := 1) hU
              (fun _ ↦ Fin.last d) (fun _ ↦ u₀.succAbove i)
        calc
          |D.U (Fin.last d) (u₀.succAbove i)| / |D.U (Fin.last d) u₀|
              ≤ 1 / |D.U (Fin.last d) u₀| :=
            div_le_div_of_nonneg_right htop_le1 (abs_nonneg _)
          _ ≤ 1 / η := one_div_le_one_div_of_le hη_pos hη_le_U
          _ = η⁻¹ := one_div η
      have htri : ‖WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc (u₀.succAbove i)) -
          ratio i • WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc u₀)‖ ≤ 1 + η⁻¹ := by
        calc
          ‖WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc (u₀.succAbove i)) -
              ratio i • WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc u₀)‖
              ≤ ‖WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc (u₀.succAbove i))‖ +
                  ‖ratio i • WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc u₀)‖ := norm_sub_le _ _
          _ ≤ 1 + |ratio i| * 1 := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add (hU_col_norm _) (mul_le_mul_of_nonneg_left (hU_col_norm _)
              (abs_nonneg _))
          _ ≤ 1 + η⁻¹ := by linarith
      calc
        (η / 2) * ‖WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc (u₀.succAbove i)) -
            ratio i • WithLp.toLp 2 (fun j : Fin d ↦ D.U j.castSucc u₀)‖
            ≤ (η / 2) * (1 + η⁻¹) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (η + 1) / 2 := by
          rw [mul_add, mul_one, div_mul_eq_mul_div, mul_inv_cancel₀ hη_pos.ne']; ring
        _ ≤ 1 := by linarith
    let Y : Fin d → ℝ := fun i ↦ K_box * colExtBound M R (i.1 + 1)
    let Z : Fin d → ℝ := fun j ↦ 2 * C * μ j ^ 2
    have hY_nn : ∀ i : Fin d, 0 ≤ Y i := fun i ↦
      mul_nonneg hK_box.le (colExtBound_nonneg M hR (i.1 + 1))
    have hZ_pos : ∀ j : Fin d, 0 < Z j := fun j ↦
      mul_pos (mul_pos zero_lt_two hC) (pow_pos (hμ j) 2)
    obtain ⟨W₀, hW₀_bound, hW₀_repr⟩ := hclip Vmat hVmat_indep hY_nn hZ_pos
    let W : Matrix (Fin d) (Fin d) ℝ := diagonal (fun j : Fin d ↦ (μ j)⁻¹) * W₀
    have hW_entry : ∀ i j : Fin d, |W j i| ≤ K₂ * B_entry j i := fun i j ↦ by
      dsimp [W, B_entry]
      rw [diagonal_mul, abs_mul, abs_of_pos (inv_pos.mpr (hμ j))]
      have hmin_le : min (Y i * ‖WithLp.toLp 2 (Vmat.col i)‖) (Z j) ≤
          max K_box (2 * C) * min (colExtBound M R (i.1 + 1)) (μ j ^ 2) := by
        rw [mul_min_of_nonneg _ _ (le_trans hK_box.le (le_max_left _ _))]
        refine min_le_min ?_ ?_
        · calc
            Y i * ‖WithLp.toLp 2 (Vmat.col i)‖ ≤ Y i * 1 :=
              mul_le_mul_of_nonneg_left (hVmat_col_le1 i) (hY_nn i)
            _ = K_box * colExtBound M R (i.1 + 1) := mul_one _
            _ ≤ max K_box (2 * C) * colExtBound M R (i.1 + 1) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (colExtBound_nonneg M hR _)
        · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      have h1 := (hW₀_bound i j).trans (mul_le_mul_of_nonneg_left hmin_le hC_clip.le)
      calc
        (μ j)⁻¹ * |W₀ j i|
            ≤ (μ j)⁻¹ * (C_clip * (max K_box (2 * C) *
                min (colExtBound M R (i.1 + 1)) (μ j ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hμ j).le)
        _ = K₂ * ((μ j)⁻¹ * min (colExtBound M R (i.1 + 1)) (μ j ^ 2)) := by dsimp [K₂]; ring
    refine ⟨W, hW_entry,
      fun r _ _ ↦ maxSubdet_le_factorial_mul_of_abs_apply_le W hK₂_pos.le hW_entry, ?_⟩
    let T_body : Set (Fin d → ℝ) :=
      {z | ∃ t w : Fin d → ℝ, (∀ i, |t i| ≤ 1) ∧ (∀ j, |w j| ≤ 1) ∧ z = W *ᵥ t + w}
    let L_scale : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      (δ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toLin'
    have hE_sub : E ⊆ (fun u ↦ u + -u₀_vec) ⁻¹' (L_scale '' T_body) := by
      rintro u ⟨x, w, hx_mem, hx_last, hx_box, hw_box, rfl⟩
      let x' : Fin (d + 1) → ℝ := x - x₀
      have hx'_mem : x' ∈ colExtLocus C' M (2 * R) := sub_mem_colExtLocus hR hx_mem hx₀_mem
      have hx'_last : x' (Fin.last d) = 0 := by simp [x', hx_last, hx₀_last]
      obtain ⟨hx'_Uy, hy_bound⟩ := hbox_ext M hD (by positivity : 0 ≤ 2 * R) hx'_mem
      let y : Fin (d + 1) → ℝ := D.Uᵀ *ᵥ x'
      have hy_piv : D.U (Fin.last d) u₀ * y u₀ =
          - ∑ i : Fin d, D.U (Fin.last d) (u₀.succAbove i) * y (u₀.succAbove i) := by
        have h0 : (D.U *ᵥ y) (Fin.last d) = 0 := hx'_Uy ▸ hx'_last
        simp only [mulVec, dotProduct] at h0
        rw [Fin.sum_univ_succAbove _ u₀] at h0
        linarith
      let ytilde : Fin d → ℝ := fun i ↦ (η / 2) * y (u₀.succAbove i)
      let z_vec : Fin d → ℝ := fun j ↦ δ * x' j.castSucc
      have hz_eq : z_vec = Vmat *ᵥ ytilde := by
        ext j
        have hj : x' j.castSucc = (D.U *ᵥ y) j.castSucc := congrFun hx'_Uy j.castSucc
        simp only [mulVec, dotProduct] at hj
        rw [Fin.sum_univ_succAbove _ u₀] at hj
        have hyu₀ : y u₀ = - ∑ i : Fin d, ratio i * y (u₀.succAbove i) := by
          rw [eq_neg_iff_add_eq_zero]
          have h1 : D.U (Fin.last d) u₀ *
              (y u₀ + ∑ i : Fin d, ratio i * y (u₀.succAbove i)) = 0 := by
            rw [mul_add, Finset.mul_sum]
            have hsum_eq : (∑ i : Fin d, D.U (Fin.last d) u₀ * (ratio i * y (u₀.succAbove i))) =
                ∑ i : Fin d, D.U (Fin.last d) (u₀.succAbove i) * y (u₀.succAbove i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                dsimp [ratio]; rw [← mul_assoc, mul_div_cancel₀ _ hU_piv_ne]
            rw [hsum_eq]; linarith
          exact (mul_eq_zero.mp h1).resolve_left hU_piv_ne
        rw [hyu₀, mul_neg, Finset.mul_sum] at hj
        dsimp [z_vec, Vmat, ytilde, δ]
        simp only [mulVec, dotProduct, of_apply]
        rw [hj]
        rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hytilde_le : ∀ i : Fin d, |ytilde i| ≤ Y i := fun i ↦ by
        dsimp [ytilde, Y]
        rw [abs_mul, abs_of_pos (by positivity : 0 < η / 2)]
        have hy_i : |y (u₀.succAbove i)| ≤ 2 * K_box * colExtBound M R (u₀.succAbove i).1 :=
          (hy_bound (u₀.succAbove i)).trans <| by
            nlinarith [colExtBound_two_mul_le M R (u₀.succAbove i).1, hK_box]
        have hstep1 : (η / 2) * |y (u₀.succAbove i)| ≤
            K_box * (η * colExtBound M R (u₀.succAbove i).1) := by nlinarith [hη_pos]
        refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ hK_box.le)
        by_cases hlt : i.castSucc < u₀
        · have hval : (u₀.succAbove i).1 = i.1 := by
            rw [Fin.succAbove_of_castSucc_lt u₀ i hlt, Fin.val_castSucc]
          have hi1_le_a₀ : i.1 + 1 ≤ a₀.1 := hlt
          have ha₀_lt_k : a₀.1 < k := a₀.2.trans_le (min_le_right (d + 1) k)
          rw [hval, colExtBound_of_lt M R (by omega), colExtBound_of_lt M R (by omega)]
          exact (mul_le_mul_of_nonneg_left (matrixSingularValue_antitone M (Nat.zero_le i.1))
            hη_pos.le).trans (hη_sv.trans (matrixSingularValue_antitone M hi1_le_a₀))
        · have hval : (u₀.succAbove i).1 = i.1 + 1 := by
            rw [Fin.succAbove_of_le_castSucc u₀ i (not_lt.mp hlt), Fin.val_succ]
          rw [hval]
          exact mul_le_of_le_one_left (colExtBound_nonneg M hR (i.1 + 1)) hη_le1
      have hz_le : ∀ j : Fin d, |z_vec j| ≤ Z j := fun j ↦ by
        dsimp [z_vec, Z, x']
        rw [abs_mul, abs_of_pos hδ_pos]
        have hsub_le : |x j.castSucc - x₀ j.castSucc| ≤ 2 * C * μ j ^ 2 := by
          linarith [abs_sub (x j.castSucc) (x₀ j.castSucc), hx_box j, hx₀_box j]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith : δ ≤ 1)).trans hsub_le
      obtain ⟨t, ht_abs, ht_eq⟩ := hW₀_repr hz_eq hytilde_le hz_le
      let w_scaled : Fin d → ℝ := δ • (w - w₀)
      have hw_scaled : ∀ j : Fin d, |w_scaled j| ≤ 1 := fun j ↦ by
        dsimp [w_scaled]
        rw [abs_mul, abs_of_pos hδ_pos]
        nlinarith [abs_sub (w j) (w₀ j), hw_box j, hw₀_box j, hδ_le_quarter]
      have hmem_T : δ • (((fun j ↦ (μ j)⁻¹ * x j.castSucc) + w) + -u₀_vec) ∈ T_body := by
        refine ⟨t, w_scaled, ht_abs, hw_scaled, ?_⟩
        ext j
        have hz_j : (W *ᵥ t) j = (μ j)⁻¹ * z_vec j := by
          dsimp [W]; rw [← mulVec_mulVec, mulVec_diagonal, ← ht_eq]
        rw [Pi.add_apply, hz_j]
        simp only [hu₀_eq, w_scaled, z_vec, x', Pi.smul_apply, Pi.add_apply, Pi.neg_apply,
          Pi.sub_apply, smul_eq_mul]
        ring
      refine ⟨δ • (((fun j ↦ (μ j)⁻¹ * x j.castSucc) + w) + -u₀_vec), hmem_T, ?_⟩
      change (δ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
        (δ • (((fun j ↦ (μ j)⁻¹ * x j.castSucc) + w) + -u₀_vec)) = _
      rw [smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul]
    have hvol_pre : (volume : Measure (Fin d → ℝ)) ((fun u ↦ u + -u₀_vec) ⁻¹' (L_scale '' T_body)) =
        ENNReal.ofReal ((δ⁻¹) ^ d) * (volume : Measure (Fin d → ℝ)) T_body := by
      rw [measure_preimage_add_right,
        (volume : Measure (Fin d → ℝ)).addHaar_image_linearMap L_scale T_body]
      simp only [L_scale, LinearMap.det_toLin', det_smul, Fintype.card_fin, det_one, mul_one,
        abs_pow, abs_of_pos (inv_pos.mpr hδ_pos)]
    refine (measure_mono hE_sub).trans (hvol_pre.trans_le ?_)
    refine (mul_le_mul_of_nonneg_left (hzon W) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hδ_pos.le) d), hδ_eq_min, mul_assoc]
  · have hE0 : (volume : Measure (Fin d → ℝ)) E = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty]
    have h0_bound : ∀ i j : Fin d, |(0 : Matrix (Fin d) (Fin d) ℝ) j i| ≤ K₂ * B_entry j i :=
      fun i j ↦ by simp only [Matrix.zero_apply, abs_zero]; exact mul_nonneg hK₂_pos.le (hB_nn j i)
    exact ⟨0, h0_bound,
      fun r _ _ ↦ maxSubdet_le_factorial_mul_of_abs_apply_le 0 hK₂_pos.le h0_bound,
      hE0.trans_le zero_le⟩

/-- **Dyadic-annulus Euclidean-ball specialization of
`Matrix.exists_pos_volume_hyperplane_colExtLocus_le`.** Specializes to vectors `x` in the dyadic
annulus `μ j ^ 2 / C ≤ |x j.castSucc| ≤ C * μ j ^ 2` and Euclidean-ball perturbations
`‖WithLp.toLp 2 w‖ ≤ 1`. -/
theorem exists_pos_volume_annulus_hyperplane_colExtLocus_le (d k : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ K₂ > 0, ∀ {ε : ℝ}, 0 < ε →
      ∃ K₁ > 0, ∀ {μ : Fin d → ℝ}, (∀ j, 0 < μ j) →
        ∀ (M : Matrix (Fin (d + 1)) (Fin k) ℝ) {j₀ : Fin k},
          ε * matrixSingularValue M 0 < |M (Fin.last d) j₀| →
          ∀ {R : ℝ}, 0 ≤ R → ∀ (A : ℝ),
            ∃ W : Matrix (Fin d) (Fin d) ℝ,
              (∀ i j : Fin d,
                |W j i| ≤ K₂ * ((μ j)⁻¹ * min (colExtBound M R (i.1 + 1)) (μ j ^ 2))) ∧
              (∀ r : ℕ, 1 ≤ r → r ≤ d →
                maxSubdet r W ≤ (r.factorial : ℝ) * K₂ ^ r *
                  Finset.fold max 0
                    (fun P : (Fin r ↪ Fin d) × (Fin r ↪ Fin d) ↦
                      ∏ l : Fin r,
                        (μ (P.1 l))⁻¹ * min (colExtBound M R ((P.2 l).1 + 1)) (μ (P.1 l) ^ 2))
                    Finset.univ) ∧
              (volume : Measure (Fin d → ℝ))
                {u | ∃ (x : Fin (d + 1) → ℝ) (w : Fin d → ℝ),
                  x ∈ colExtLocus C M R ∧ x (Fin.last d) = A ∧
                  (∀ j : Fin d, |x j.castSucc| ∈ Set.Icc (μ j ^ 2 / C) (C * μ j ^ 2)) ∧
                  ‖WithLp.toLp 2 w‖ ≤ 1 ∧
                  u = (fun j ↦ (μ j)⁻¹ * x j.castSucc) + w} ≤
                ENNReal.ofReal (K₁ * (1 + ∑ r ∈ Finset.Icc 1 d, maxSubdet r W)) := by
  obtain ⟨K₂, hK₂, hmain⟩ := exists_pos_volume_hyperplane_colExtLocus_le d k hC
  refine ⟨K₂, hK₂, fun {ε} hε ↦ ?_⟩
  obtain ⟨K₁, hK₁, hvol⟩ := hmain hε
  refine ⟨K₁, hK₁, fun {μ} hμ M {j₀} hM_bot {R} hR A ↦ ?_⟩
  obtain ⟨W, hW1, hW2, hW3⟩ := hvol hμ M hM_bot hR A
  refine ⟨W, hW1, hW2, (measure_mono ?_).trans hW3⟩
  rintro u ⟨x, w, hx, hlast, hann, hw, rfl⟩
  exact ⟨x, w, hx, hlast, fun j ↦ (hann j).2,
    fun j ↦ (PiLp.norm_apply_le (WithLp.toLp 2 w) j).trans hw, rfl⟩

end HyperplaneSliceVolume

/-! ### 3. Singular-Value Volume Bounds for Box–Slab Intersections -/

section BoxSlabVolume

/-- **Singular-value volume bound for `ℓ^∞` box ∩ Euclidean `ℓ^2` slab.** For every `p : ℕ` and
`R > 0`, there exists `C > 0` depending only on `(p, R)` (independent of `b`, `P`, `q`, and `r`)
such that for every `b : ℕ`, `P : Matrix (Fin p) (Fin b) ℝ`, `q : Fin b → ℝ`, and `r ≥ 0`, the
Lebesgue measure of `{γ | (∀ i, |γ i| ≤ R) ∧ ‖Pᵀ *ᵥ γ - q‖₂ ≤ r}` is bounded by
`C * ∏_{i < min p b, r < σ_i(P)} (r / σ_i(P))`. -/
theorem exists_pos_volume_box_inter_euclidean_slab_le (p : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ (b : ℕ) (P : Matrix (Fin p) (Fin b) ℝ) (q : Fin b → ℝ) {r : ℝ}, 0 ≤ r →
      (volume : Measure (Fin p → ℝ))
        {γ | (∀ i, |γ i| ≤ R) ∧ ‖WithLp.toLp 2 (Pᵀ *ᵥ γ - q)‖ ≤ r} ≤
          ENNReal.ofReal (C *
            ∏ i ∈ (Finset.range (min p b)).filter (fun i ↦ r < matrixSingularValue P i),
              (r / matrixSingularValue P i)) := by
  let L : ℝ := max (Real.sqrt (p : ℝ) * R) 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge1
  let C : ℝ := (2 * L) ^ p
  have hC_pos : 0 < C := pow_pos (by positivity) p
  refine ⟨C, hC_pos, fun b P q {r} hr ↦ ?_⟩
  let D := canonicalFullSVD P
  have hD : D.IsFullSVD P := isFullSVD_canonicalFullSVD P
  rcases hD with ⟨hU, hV, _, _, hP_eq⟩
  let q' : Fin b → ℝ := D.Vᵀ *ᵥ q
  let lo : Fin p → ℝ := fun l ↦
    if hl : l.1 < min p b ∧ r < matrixSingularValue P l.1 then
      (q' ⟨l.1, hl.1.trans_le (min_le_right p b)⟩ - r) / matrixSingularValue P l.1
    else -L
  let hi : Fin p → ℝ := fun l ↦
    if hl : l.1 < min p b ∧ r < matrixSingularValue P l.1 then
      (q' ⟨l.1, hl.1.trans_le (min_le_right p b)⟩ + r) / matrixSingularValue P l.1
    else L
  have hlo_hi : ∀ l : Fin p, lo l ≤ hi l := fun l ↦ by
    dsimp [lo, hi]
    split_ifs with hl
    · exact div_le_div_of_nonneg_right (by linarith) (lt_of_le_of_lt hr hl.2).le
    · linarith
  have hsub : {γ | (∀ i, |γ i| ≤ R) ∧ ‖WithLp.toLp 2 (Pᵀ *ᵥ γ - q)‖ ≤ r} ⊆
      (fun u ↦ D.U *ᵥ u) '' Set.Icc lo hi := by
    rintro γ ⟨hγ_box, hγ_slab⟩
    let u : Fin p → ℝ := D.Uᵀ *ᵥ γ
    have hu_sq : ∑ l : Fin p, u l ^ 2 ≤ L ^ 2 := by
      have hdot : dotProduct u u = dotProduct γ γ := by
        dsimp [u]
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
          (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec, dotProduct_comm]
      have h1 : ∑ l : Fin p, u l ^ 2 = ∑ l : Fin p, γ l ^ 2 := by
        simpa only [dotProduct, sq] using hdot
      rw [h1]
      calc
        ∑ l : Fin p, γ l ^ 2 ≤ ∑ _ : Fin p, R ^ 2 := Finset.sum_le_sum fun l _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ_box l) 2
        _ = (Real.sqrt (p : ℝ) * R) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg p)]
        _ ≤ L ^ 2 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hR.le) (le_max_left _ _) 2
    have hu_abs : ∀ l : Fin p, |u l| ≤ L := fun l ↦ by
      have h1 : |u l| ^ 2 ≤ L ^ 2 := by
        rw [sq_abs]
        exact (Finset.single_le_sum (f := fun l' : Fin p ↦ u l' ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ l)).trans hu_sq
      exact (sq_le_sq₀ (abs_nonneg _) hL_pos.le).mp h1
    have hVt_slab : ‖WithLp.toLp 2 (D.sigmaMatrixᵀ *ᵥ u - q')‖ ≤ r := by
      have heq_vec : D.sigmaMatrixᵀ *ᵥ u - q' = D.Vᵀ *ᵥ (Pᵀ *ᵥ γ - q) := by
        dsimp [u, q']
        rw [mulVec_sub, hP_eq, FullSVD.eval_def, transpose_mul, transpose_mul, transpose_transpose,
          mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc D.Vᵀ,
          (mem_orthogonalGroup_iff' (Fin b) ℝ).mp hV, Matrix.one_mul, ← mulVec_mulVec]
      have hnorm_eq : ‖WithLp.toLp 2 (D.Vᵀ *ᵥ (Pᵀ *ᵥ γ - q))‖ = ‖WithLp.toLp 2 (Pᵀ *ᵥ γ - q)‖ := by
        have hsq : ‖WithLp.toLp 2 (D.Vᵀ *ᵥ (Pᵀ *ᵥ γ - q))‖ ^ 2 =
            ‖WithLp.toLp 2 (Pᵀ *ᵥ γ - q)‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
          simp only [Real.norm_eq_abs, sq_abs]
          have hd : dotProduct (D.Vᵀ *ᵥ (Pᵀ *ᵥ γ - q)) (D.Vᵀ *ᵥ (Pᵀ *ᵥ γ - q)) =
              dotProduct (Pᵀ *ᵥ γ - q) (Pᵀ *ᵥ γ - q) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
              (mem_orthogonalGroup_iff _ _).mp hV, one_mulVec, dotProduct_comm]
          simpa only [dotProduct, sq] using hd
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [heq_vec, hnorm_eq]
      exact hγ_slab
    have hu_mem : ∀ l : Fin p, lo l ≤ u l ∧ u l ≤ hi l := fun l ↦ by
      dsimp [lo, hi]
      split_ifs with hl
      · let jb : Fin b := ⟨l.1, hl.1.trans_le (min_le_right p b)⟩
        have hcoord : (D.sigmaMatrixᵀ *ᵥ u) jb = matrixSingularValue P l.1 * u l := by
          simp only [mulVec, dotProduct, transpose_apply]
          rw [Finset.sum_eq_single l
            (fun a _ ha ↦ by
              have hne : a.1 ≠ jb.1 := Fin.val_ne_of_ne ha
              simp [FullSVD.sigmaMatrix_apply, hne])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp only [FullSVD.sigmaMatrix_apply, jb, ↓reduceDIte]
          rw [← (isFullSVD_canonicalFullSVD P).matrixSingularValue_eq ⟨l.1, hl.1⟩]
        have habs_jb : |matrixSingularValue P l.1 * u l - q' jb| ≤ r := by
          simpa only [Pi.sub_apply, Real.norm_eq_abs, WithLp.ofLp_toLp, hcoord] using
            (PiLp.norm_apply_le (WithLp.toLp 2 (D.sigmaMatrixᵀ *ᵥ u - q')) jb).trans hVt_slab
        have hsv_pos : 0 < matrixSingularValue P l.1 := lt_of_le_of_lt hr hl.2
        exact ⟨(div_le_iff₀ hsv_pos).mpr (by linarith [neg_le_of_abs_le habs_jb]),
          (le_div_iff₀ hsv_pos).mpr (by linarith [le_of_abs_le habs_jb])⟩
      · exact ⟨neg_le_of_abs_le (hu_abs l), le_of_abs_le (hu_abs l)⟩
    refine ⟨u, ⟨fun l ↦ (hu_mem l).1, fun l ↦ (hu_mem l).2⟩, ?_⟩
    dsimp [u]; rw [mulVec_mulVec, (mem_orthogonalGroup_iff _ _).mp hU, one_mulVec]
  refine (measure_mono hsub).trans ((volume_image_mulVec_Icc D.U hlo_hi).trans_le ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [abs_det_eq_one_of_mem_orthogonalGroup hU, one_mul]
  let f : ℕ → ℝ := fun i ↦
    if i < min p b ∧ r < matrixSingularValue P i then r / matrixSingularValue P i else 1
  have hterm_le : ∀ l : Fin p, hi l - lo l ≤ (2 * L) * f l.1 := fun l ↦ by
    dsimp [lo, hi, f]
    split_ifs with hl
    · have hlen : (q' ⟨l.1, hl.1.trans_le (min_le_right p b)⟩ + r) / matrixSingularValue P l.1 -
          (q' ⟨l.1, hl.1.trans_le (min_le_right p b)⟩ - r) / matrixSingularValue P l.1 =
          2 * (r / matrixSingularValue P l.1) := by ring
      rw [hlen]
      have hdiv_nn : 0 ≤ r / matrixSingularValue P l.1 :=
        div_nonneg hr (lt_of_le_of_lt hr hl.2).le
      nlinarith [hL_ge1]
    · ring_nf; exact le_rfl
  have hprod_le : (∏ l : Fin p, (hi l - lo l)) ≤ C * ∏ l : Fin p, f l.1 := by
    calc
      ∏ l : Fin p, (hi l - lo l) ≤ ∏ l : Fin p, ((2 * L) * f l.1) :=
        Finset.prod_le_prod₀ (fun l _ ↦ sub_nonneg.mpr (hlo_hi l)) (fun l _ ↦ hterm_le l)
      _ = C * ∏ l : Fin p, f l.1 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine hprod_le.trans_eq ?_
  congr 1
  rw [Fin.prod_univ_eq_prod_range]
  have hsub_range : (Finset.range (min p b)).filter (fun i ↦ r < matrixSingularValue P i) ⊆
      Finset.range p := fun i hi ↦ by
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact Finset.mem_range.mpr (hi.1.trans_le (min_le_left p b))
  rw [← Finset.prod_subset hsub_range]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hi
    simp only [f, hi.1, hi.2, and_self, ↓reduceIte]
  · intro i _ hi_not
    have hnot : ¬ (i < min p b ∧ r < matrixSingularValue P i) := fun h ↦
      hi_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, h.2⟩)
    simp only [f, hnot, ↓reduceIte]

/-- **Singular-value volume bound for coordinatewise `ℓ^∞` box–slab intersections.** For every
`p b : ℕ` and `R > 0`, there exists `C > 0` depending only on `(p, b, R)` such that for every
`P : Matrix (Fin p) (Fin b) ℝ`, `q : Fin b → ℝ`, and `r ≥ 0`, the Lebesgue measure of
`{γ | (∀ i, |γ i| ≤ R) ∧ ∀ j, |(Pᵀ *ᵥ γ - q) j| ≤ r}` is bounded by
`C * ∏_{i < min p b, r < σ_i(P)} (r / σ_i(P))`. -/
theorem exists_pos_volume_box_inter_slab_le (p b : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ (P : Matrix (Fin p) (Fin b) ℝ) (q : Fin b → ℝ) {r : ℝ}, 0 ≤ r →
      (volume : Measure (Fin p → ℝ))
        {γ | (∀ i, |γ i| ≤ R) ∧ ∀ j : Fin b, |(Pᵀ *ᵥ γ - q) j| ≤ r} ≤
          ENNReal.ofReal (C *
            ∏ i ∈ (Finset.range (min p b)).filter (fun i ↦ r < matrixSingularValue P i),
              (r / matrixSingularValue P i)) := by
  obtain ⟨C₀, hC₀, heucl⟩ := exists_pos_volume_box_inter_euclidean_slab_le p hR
  let s : ℝ := max (Real.sqrt (b : ℝ)) 1
  have hs_ge1 : 1 ≤ s := le_max_right _ _
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge1
  refine ⟨C₀ * s ^ p, mul_pos hC₀ (pow_pos hs_pos p), fun P q {r} hr ↦ ?_⟩
  have hsub_eucl : {γ | (∀ i, |γ i| ≤ R) ∧ ∀ j : Fin b, |(Pᵀ *ᵥ γ - q) j| ≤ r} ⊆
      {γ | (∀ i, |γ i| ≤ R) ∧ ‖WithLp.toLp 2 (Pᵀ *ᵥ γ - q)‖ ≤ s * r} := by
    rintro γ ⟨hbox, hslab⟩
    refine ⟨hbox, (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hs_pos.le hr)).mp ?_⟩
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    calc
      ∑ j : Fin b, (Pᵀ *ᵥ γ - q) j ^ 2 ≤ ∑ _ : Fin b, r ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hslab j) 2
      _ = (Real.sqrt (b : ℝ) * r) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg b)]
      _ ≤ (s * r) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hr)
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hr) 2
  refine (measure_mono hsub_eucl).trans ((heucl b P q (mul_nonneg hs_pos.le hr)).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC₀.le
  let M_set := Finset.range (min p b)
  rw [Finset.prod_filter, Finset.prod_filter]
  have hterm : ∀ i ∈ M_set,
      (if s * r < matrixSingularValue P i then s * r / matrixSingularValue P i else 1) ≤
        s * (if r < matrixSingularValue P i then r / matrixSingularValue P i else 1) := by
    intro i _
    have hr_le_sr : r ≤ s * r := le_mul_of_one_le_left hr hs_ge1
    by_cases hsr : s * r < matrixSingularValue P i
    · simp [hsr, lt_of_le_of_lt hr_le_sr hsr, mul_div_assoc]
    · by_cases hr_lt : r < matrixSingularValue P i
      · simp only [hsr, hr_lt, ↓reduceIte]
        rw [← mul_div_assoc, one_le_div (lt_of_le_of_lt hr hr_lt)]
        exact not_lt.mp hsr
      · simp [hsr, hr_lt, hs_ge1]
  refine (Finset.prod_le_prod₀ (fun i _ ↦ ?_) hterm).trans ?_
  · split_ifs with h
    · exact div_nonneg (mul_nonneg hs_pos.le hr) (lt_of_le_of_lt (mul_nonneg hs_pos.le hr) h).le
    · exact zero_le_one
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs_ge1 (min_le_left p b))
    (Finset.prod_nonneg fun i _ ↦ by
      split_ifs with h
      · exact div_nonneg hr (lt_of_le_of_lt hr h).le
      · exact zero_le_one)

/-- **Dimension-dependence witness for coordinatewise `ℓ^∞` box–slab intersections.** There is no
constant `C > 0` independent of the number of columns `b` that bounds the `1`-dimensional volume of
`{γ : Fin 1 → ℝ | |γ 0| ≤ 1 ∧ ∀ j : Fin b, |(Pᵀ *ᵥ γ) j| ≤ r}` by
`C * ∏_{i < min 1 b, r < σ_i(P)} (r / σ_i(P))` for all `b`, `P`, and `r ≥ 0`. -/
theorem not_exists_independent_of_cols_volume_box_inter_slab_le :
    ¬ ∃ C > 0, ∀ (b : ℕ) (P : Matrix (Fin 1) (Fin b) ℝ) (q : Fin b → ℝ) {r : ℝ}, 0 ≤ r →
      (volume : Measure (Fin 1 → ℝ))
        {γ | (∀ i, |γ i| ≤ 1) ∧ ∀ j : Fin b, |(Pᵀ *ᵥ γ - q) j| ≤ r} ≤
          ENNReal.ofReal (C *
            ∏ i ∈ (Finset.range (min 1 b)).filter (fun i ↦ r < matrixSingularValue P i),
              (r / matrixSingularValue P i)) := by
  rintro ⟨C, hC, hall⟩
  let b : ℕ := max 2 (Nat.floor (C * C) + 1)
  have hb_ge2 : 2 ≤ b := le_max_left _ _
  have hb_pos : 0 < (b : ℝ) := by positivity
  have hC_lt_sqrt : C < Real.sqrt (b : ℝ) :=
    (Real.lt_sqrt hC.le).mpr <| by
      rw [sq]
      exact (Nat.lt_floor_add_one (C * C)).trans_le (by exact_mod_cast le_max_right 2 _)
  let r : ℝ := (Real.sqrt (b : ℝ))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hb_pos)
  have hr_lt1 : r < 1 :=
    inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact_mod_cast hb_ge2))
  let P : Matrix (Fin 1) (Fin b) ℝ := Matrix.of fun _ _ ↦ r
  have hsv0 : matrixSingularValue P 0 = 1 := by
    let D := canonicalFullSVD P
    have hD : D.IsFullSVD P := isFullSVD_canonicalFullSVD P
    rcases hD with ⟨hU, hV, _, _, hP_eq⟩
    have hPPt : (P * Pᵀ) 0 0 = 1 := by
      simp only [Matrix.mul_apply, transpose_apply, P, of_apply, ← sq, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [r]; rw [inv_pow, Real.sq_sqrt hb_pos.le, mul_inv_cancel₀ hb_pos.ne']
    have hsvd_PPt : (P * Pᵀ) 0 0 = matrixSingularValue P 0 ^ 2 := by
      have hmid : D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ =
          diagonal (fun _ : Fin 1 ↦ matrixSingularValue P 0 ^ 2) := by
        rw [(mem_orthogonalGroup_iff' (Fin b) ℝ).mp hV, Matrix.mul_one]
        ext i l
        fin_cases i; fin_cases l
        simp only [Matrix.mul_apply, transpose_apply, diagonal_apply_eq, Fin.zero_eta]
        rw [Finset.sum_eq_single ⟨0, by omega⟩
          (fun j _ hj ↦ by
            have hne : (0 : ℕ) ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
            simp [FullSVD.sigmaMatrix_apply, hne])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hsig0 : D.sigmaMatrix 0 ⟨0, by omega⟩ = D.s ⟨0, by omega⟩ := by
          simp [FullSVD.sigmaMatrix_apply]
        rw [hsig0, ← sq, (isFullSVD_canonicalFullSVD P).matrixSingularValue_eq ⟨0, by omega⟩]
      have h1 : P * Pᵀ = D.U * (D.sigmaMatrix * (D.Vᵀ * D.V) * D.sigmaMatrixᵀ) * D.Uᵀ := by
        conv_lhs => rw [hP_eq, FullSVD.eval_def]
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
      rw [h1, hmid]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, diagonal_apply_eq, transpose_apply]
      have hu1 := congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 1) ℝ).mp hU) 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, transpose_apply, Matrix.one_apply_eq] at hu1
      nlinarith
    exact (sq_eq_sq₀ (matrixSingularValue_nonneg P 0) zero_le_one).mp
      ((hsvd_PPt.symm.trans hPPt).trans (one_pow 2).symm)
  have hsub : Set.Icc (-1 : Fin 1 → ℝ) 1 ⊆
      {γ | (∀ i, |γ i| ≤ 1) ∧ ∀ j : Fin b, |(Pᵀ *ᵥ γ - 0) j| ≤ r} := by
    intro γ hγ
    have hγ0 : |γ 0| ≤ 1 := abs_le.mpr ⟨hγ.1 0, hγ.2 0⟩
    refine ⟨fun i ↦ by fin_cases i; exact hγ0, fun j ↦ ?_⟩
    have hj : (Pᵀ *ᵥ γ - 0) j = r * γ 0 := by
      simp [mulVec, dotProduct, P]
    rw [hj, abs_mul, abs_of_pos hr_pos]
    exact mul_le_of_le_one_right hr_pos.le hγ0
  have hvol_lhs : (volume : Measure (Fin 1 → ℝ)) (Set.Icc (-1 : Fin 1 → ℝ) 1) =
      ENNReal.ofReal 2 := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_one]
    norm_num
  have hprod_eq : (∏ i ∈ (Finset.range (min 1 b)).filter (fun i ↦ r < matrixSingularValue P i),
      (r / matrixSingularValue P i)) = r := by
    have hmin1 : min 1 b = 1 := min_eq_left (by omega)
    rw [hmin1, Finset.range_one, Finset.filter_singleton]
    simp only [hsv0, hr_lt1, ↓reduceIte, Finset.prod_singleton, div_one]
  have hbound := (measure_mono hsub).trans (hall b P 0 hr_pos.le)
  rw [hvol_lhs, hprod_eq] at hbound
  have h2_le : (2 : ℝ) ≤ C * r :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hr_pos.le)).mp hbound
  have hCr_lt1 : C * r < 1 := by
    dsimp [r]
    exact (mul_inv_lt_iff₀ (Real.sqrt_pos.mpr hb_pos)).mpr (by linarith)
  linarith

end BoxSlabVolume

end Matrix

