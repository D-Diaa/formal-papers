module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry

/-!
# Restricted Orthogonality Property and Candès–Tao Polarization

This module formalizes the Candès–Tao **Restricted Orthogonality Property (ROP)** and **$\ell_1$
(Babel) coherence** on arbitrary finite index types, complementing
`PaperLib.Statistics.HighDimensional.RestrictedIsometry` and
`PaperLib.Statistics.HighDimensional.CompressedSensing.Compressible`:

1. **Restricted Orthogonality Property (`PaperLib.Matrix.IsRestrictedOrthogonal`)**:
   inner-product control `|dotProduct (A *ᵥ u) (A *ᵥ v)| ≤ θ * vecL2Norm u * vecL2Norm v` on
   disjointly supported `s`-sparse and `t`-sparse vectors, symmetry in `(s, t)`, monotonicity
   in `(s, t, θ)`, scaling, and exact orthogonality `θ = 0` for matrices with orthonormal columns.
2. **Candès–Tao polarization (`PaperLib.Matrix.IsRestrictedIsometry.isRestrictedOrthogonal`)**:
   any sensing matrix satisfying the Restricted Isometry Property of order `s + t` with constant
   `δ` satisfies the Restricted Orthogonality Property of order `(s, t)` with constant `δ`.
3. **$\ell_1$ / Babel coherence (`PaperLib.Matrix.l1Coherence`)**: cumulative off-diagonal column
   inner-product supremum `μ₁(k)` of Tropp (2004) and Foucart–Rauhut (2013), nonnegativity,
   zero-order identity, upper-bound characterization, and concrete `2 × 2` ROP separation
   witnesses (`PaperLib.Matrix.exists_isRestrictedOrthogonal_and_not_fin2`).

## Main declarations

- `PaperLib.Matrix.IsRestrictedOrthogonal`, `PaperLib.Matrix.isRestrictedOrthogonal_def`,
  `PaperLib.Matrix.isRestrictedOrthogonal_iff`.
- `PaperLib.Matrix.IsRestrictedOrthogonal.theta_nonneg`,
  `PaperLib.Matrix.IsRestrictedOrthogonal.abs_dotProduct_le`,
  `PaperLib.Matrix.IsRestrictedOrthogonal.symm`,
  `PaperLib.Matrix.IsRestrictedOrthogonal.mono`,
  `PaperLib.Matrix.IsRestrictedOrthogonal.smul`,
  `PaperLib.Matrix.IsOrthonormalCols.isRestrictedOrthogonal`.
- `PaperLib.Matrix.IsRestrictedIsometry.isRestrictedOrthogonal`.
- `PaperLib.Matrix.l1Coherence`, `PaperLib.Matrix.l1Coherence_def`,
  `PaperLib.Matrix.l1Coherence_zero`, `PaperLib.Matrix.l1Coherence_nonneg`,
  `PaperLib.Matrix.sum_abs_dotProduct_col_le_l1Coherence`, `PaperLib.Matrix.l1Coherence_le_iff`.
- `PaperLib.Matrix.exists_isRestrictedOrthogonal_and_not_fin2`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section RestrictedOrthogonality

variable {m J : Type*} [Fintype m] [Fintype J]

/-- A matrix `A : Matrix m J ℝ` satisfies the **Restricted Orthogonality Property (ROP)** of
orders `(s, t)` with constant `θ ≥ 0` if `|⟨A u, A v⟩| ≤ θ ‖u‖₂ ‖v‖₂` for all `s`-sparse `u` and
`t`-sparse `v` having disjoint supports. -/
def IsRestrictedOrthogonal (A : Matrix m J ℝ) (s t : ℕ) (θ : ℝ) : Prop :=
  0 ≤ θ ∧ ∀ u v : J → ℝ, IsSparseVec s u → IsSparseVec t v →
    Disjoint (sparseSupport u) (sparseSupport v) →
    |dotProduct (A *ᵥ u) (A *ᵥ v)| ≤ θ * vecL2Norm u * vecL2Norm v

theorem isRestrictedOrthogonal_def (A : Matrix m J ℝ) (s t : ℕ) (θ : ℝ) :
    IsRestrictedOrthogonal A s t θ =
      (0 ≤ θ ∧ ∀ u v : J → ℝ, IsSparseVec s u → IsSparseVec t v →
        Disjoint (sparseSupport u) (sparseSupport v) →
        |dotProduct (A *ᵥ u) (A *ᵥ v)| ≤ θ * vecL2Norm u * vecL2Norm v) := by rfl

theorem isRestrictedOrthogonal_iff {A : Matrix m J ℝ} {s t : ℕ} {θ : ℝ} :
    IsRestrictedOrthogonal A s t θ ↔
      0 ≤ θ ∧ ∀ u v : J → ℝ, IsSparseVec s u → IsSparseVec t v →
        Disjoint (sparseSupport u) (sparseSupport v) →
        |dotProduct (A *ᵥ u) (A *ᵥ v)| ≤ θ * vecL2Norm u * vecL2Norm v := by
  rw [isRestrictedOrthogonal_def]

/-- Nonnegativity of the restricted orthogonality constant `θ`. -/
theorem IsRestrictedOrthogonal.theta_nonneg {A : Matrix m J ℝ} {s t : ℕ} {θ : ℝ}
    (h : IsRestrictedOrthogonal A s t θ) : 0 ≤ θ := h.1

/-- Bilinear inner-product bound under the Restricted Orthogonality Property. -/
theorem IsRestrictedOrthogonal.abs_dotProduct_le {A : Matrix m J ℝ} {s t : ℕ} {θ : ℝ}
    (h : IsRestrictedOrthogonal A s t θ) {u v : J → ℝ}
    (hu : IsSparseVec s u) (hv : IsSparseVec t v)
    (hdisj : Disjoint (sparseSupport u) (sparseSupport v)) :
    |dotProduct (A *ᵥ u) (A *ᵥ v)| ≤ θ * vecL2Norm u * vecL2Norm v :=
  h.2 u v hu hv hdisj

/-- Symmetry of the Restricted Orthogonality Property in the sparsity orders `(s, t)`. -/
theorem IsRestrictedOrthogonal.symm {A : Matrix m J ℝ} {s t : ℕ} {θ : ℝ}
    (h : IsRestrictedOrthogonal A s t θ) :
    IsRestrictedOrthogonal A t s θ := by
  refine ⟨h.1, fun u v hu hv hdisj ↦ ?_⟩
  rw [dotProduct_comm]
  calc |dotProduct (A *ᵥ v) (A *ᵥ u)|
      ≤ θ * vecL2Norm v * vecL2Norm u := h.2 v u hv hu hdisj.symm
    _ = θ * vecL2Norm u * vecL2Norm v := by ring

/-- Monotonicity of the Restricted Orthogonality Property in orders `(s, t)` and constant `θ`. -/
theorem IsRestrictedOrthogonal.mono {A : Matrix m J ℝ} {s₁ s₂ t₁ t₂ : ℕ} {θ₁ θ₂ : ℝ}
    (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) (hθ : θ₁ ≤ θ₂)
    (h : IsRestrictedOrthogonal A s₂ t₂ θ₁) :
    IsRestrictedOrthogonal A s₁ t₁ θ₂ := by
  refine ⟨le_trans h.1 hθ, fun u v hu hv hdisj ↦ ?_⟩
  calc |dotProduct (A *ᵥ u) (A *ᵥ v)|
      ≤ θ₁ * vecL2Norm u * vecL2Norm v := h.2 u v (hu.mono hs) (hv.mono ht) hdisj
    _ ≤ θ₂ * vecL2Norm u * vecL2Norm v :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hθ (vecL2Norm_nonneg u)) (vecL2Norm_nonneg v)

/-- Scaling law for the Restricted Orthogonality Property under scalar multiplication of `A`. -/
theorem IsRestrictedOrthogonal.smul {A : Matrix m J ℝ} {s t : ℕ} {θ : ℝ} (c : ℝ)
    (h : IsRestrictedOrthogonal A s t θ) :
    IsRestrictedOrthogonal (c • A) s t (c ^ 2 * θ) := by
  refine ⟨mul_nonneg (sq_nonneg c) h.1, fun u v hu hv hdisj ↦ ?_⟩
  have hmul : dotProduct ((c • A) *ᵥ u) ((c • A) *ᵥ v) =
      c ^ 2 * dotProduct (A *ᵥ u) (A *ᵥ v) := by
    simp only [smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hmul, abs_mul, abs_of_nonneg (sq_nonneg c)]
  calc c ^ 2 * |dotProduct (A *ᵥ u) (A *ᵥ v)|
      ≤ c ^ 2 * (θ * vecL2Norm u * vecL2Norm v) :=
        mul_le_mul_of_nonneg_left (h.2 u v hu hv hdisj) (sq_nonneg c)
    _ = c ^ 2 * θ * vecL2Norm u * vecL2Norm v := by ring

/-- Matrices with orthonormal columns satisfy the Restricted Orthogonality Property with `θ = 0`
(and hence any `θ ≥ 0`). -/
theorem IsOrthonormalCols.isRestrictedOrthogonal [DecidableEq J] {W : Matrix m J ℝ}
    (hW : W.IsOrthonormalCols) (s t : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) :
    IsRestrictedOrthogonal W s t θ := by
  refine ⟨hθ, fun u v _ _ hdisj ↦ ?_⟩
  rw [hW.dotProduct_mulVec]
  have hzero : dotProduct u v = 0 := by
    simp only [dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hu0 : u j = 0
    · simp [hu0]
    · have hj_u : j ∈ sparseSupport u := mem_sparseSupport_iff.mpr hu0
      have hj_v : j ∉ sparseSupport v := Finset.disjoint_left.mp hdisj hj_u
      have hv0 : v j = 0 := by
        by_contra hv_ne
        exact hj_v (mem_sparseSupport_iff.mpr hv_ne)
      simp [hv0]
  rw [hzero, abs_zero]
  exact mul_nonneg (mul_nonneg hθ (vecL2Norm_nonneg u)) (vecL2Norm_nonneg v)

private lemma disjoint_dotProduct_eq_zero {u v : J → ℝ}
    (hdisj : Disjoint (sparseSupport u) (sparseSupport v)) :
    dotProduct u v = 0 := by
  simp only [dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hu0 : u j = 0
  · simp [hu0]
  · have hj_u : j ∈ sparseSupport u := mem_sparseSupport_iff.mpr hu0
    have hj_v : j ∉ sparseSupport v := Finset.disjoint_left.mp hdisj hj_u
    have hv0 : v j = 0 := by
      by_contra hv_ne
      exact hj_v (mem_sparseSupport_iff.mpr hv_ne)
    simp [hv0]

omit [Fintype m] [Fintype J] in
private lemma isSparseVec_add_of_sparse {s t : ℕ} {u v : J → ℝ}
    (hu : IsSparseVec s u) (hv : IsSparseVec t v) :
    IsSparseVec (s + t) (u + v) := by
  classical
  rcases hu with ⟨Su, hSu, hu0⟩
  rcases hv with ⟨Sv, hSv, hv0⟩
  refine ⟨Su ∪ Sv, (Finset.card_union_le Su Sv).trans (add_le_add hSu hSv), fun j hj ↦ ?_⟩
  rw [Finset.mem_union, not_or] at hj
  simp [hu0 j hj.1, hv0 j hj.2]

/-- **Candès–Tao polarization theorem (`RIP(s + t) ⟹ ROP(s, t)`).** Every matrix satisfying the
Restricted Isometry Property of order `s + t` with constant `δ` satisfies the Restricted
Orthogonality Property of orders `(s, t)` with the same constant `δ`. -/
theorem IsRestrictedIsometry.isRestrictedOrthogonal {A : Matrix m J ℝ} {s t : ℕ} {δ : ℝ}
    (hA : A.IsRestrictedIsometry (s + t) δ) :
    IsRestrictedOrthogonal A s t δ := by
  refine ⟨hA.delta_nonneg, fun u v hu hv hdisj ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hunorm_pos : 0 < vecL2Norm u :=
    lt_of_le_of_ne (vecL2Norm_nonneg u) (Ne.symm (mt vecL2Norm_eq_zero_iff.mp hu0))
  have hvnorm_pos : 0 < vecL2Norm v :=
    lt_of_le_of_ne (vecL2Norm_nonneg v) (Ne.symm (mt vecL2Norm_eq_zero_iff.mp hv0))
  let u' : J → ℝ := (vecL2Norm u)⁻¹ • u
  let v' : J → ℝ := (vecL2Norm v)⁻¹ • v
  have hu'_sp : IsSparseVec s u' := hu.smul _
  have hv'_sp : IsSparseVec t v' := hv.smul _
  have hdisj' : Disjoint (sparseSupport u') (sparseSupport v') := by
    refine Finset.disjoint_left.mpr fun j hju hjv ↦ ?_
    simp only [u', v', mem_sparseSupport_iff, Pi.smul_apply, smul_eq_mul] at hju hjv
    exact Finset.disjoint_left.mp hdisj
      (mem_sparseSupport_iff.mpr (right_ne_zero_of_mul hju))
      (mem_sparseSupport_iff.mpr (right_ne_zero_of_mul hjv))
  have hu'_sq : vecL2NormSq u' = 1 := by
    rw [vecL2NormSq_smul, ← sq_vecL2Norm]
    field_simp [hunorm_pos.ne']
  have hv'_sq : vecL2NormSq v' = 1 := by
    rw [vecL2NormSq_smul, ← sq_vecL2Norm]
    field_simp [hvnorm_pos.ne']
  have huv_dot : dotProduct u' v' = 0 := disjoint_dotProduct_eq_zero hdisj'
  have hadd_sq : vecL2NormSq (u' + v') = 2 := by
    rw [vecL2NormSq_add, hu'_sq, hv'_sq, huv_dot]; ring
  have hsub_sq : vecL2NormSq (u' - v') = 2 := by
    rw [vecL2NormSq_sub, hu'_sq, hv'_sq, huv_dot]; ring
  have hadd_sp : IsSparseVec (s + t) (u' + v') := isSparseVec_add_of_sparse hu'_sp hv'_sp
  have hsub_sp : IsSparseVec (s + t) (u' - v') := by
    simpa [sub_eq_add_neg] using isSparseVec_add_of_sparse hu'_sp hv'_sp.neg
  have h_up_add := hA.upper_bound hadd_sp
  have h_lo_add := hA.lower_bound hadd_sp
  have h_up_sub := hA.upper_bound hsub_sp
  have h_lo_sub := hA.lower_bound hsub_sp
  rw [hadd_sq] at h_up_add h_lo_add
  rw [hsub_sq] at h_up_sub h_lo_sub
  have hpol_add : vecL2NormSq (A *ᵥ (u' + v')) =
      vecL2NormSq (A *ᵥ u') + 2 * dotProduct (A *ᵥ u') (A *ᵥ v') + vecL2NormSq (A *ᵥ v') := by
    rw [mulVec_add, vecL2NormSq_add]
  have hpol_sub : vecL2NormSq (A *ᵥ (u' - v')) =
      vecL2NormSq (A *ᵥ u') - 2 * dotProduct (A *ᵥ u') (A *ᵥ v') + vecL2NormSq (A *ᵥ v') := by
    rw [mulVec_sub, vecL2NormSq_sub]
  have hunit_bound : |dotProduct (A *ᵥ u') (A *ᵥ v')| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith
  have hscale : dotProduct (A *ᵥ u') (A *ᵥ v') =
      (vecL2Norm u)⁻¹ * (vecL2Norm v)⁻¹ * dotProduct (A *ᵥ u) (A *ᵥ v) := by
    simp only [u', v', mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [hscale, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hunorm_pos),
    abs_of_pos (inv_pos.mpr hvnorm_pos)] at hunit_bound
  have hmul := mul_le_mul_of_nonneg_right hunit_bound
    (mul_nonneg hunorm_pos.le hvnorm_pos.le)
  calc |dotProduct (A *ᵥ u) (A *ᵥ v)|
      = (vecL2Norm u)⁻¹ * (vecL2Norm v)⁻¹ * |dotProduct (A *ᵥ u) (A *ᵥ v)| *
          (vecL2Norm u * vecL2Norm v) := by
            field_simp [hunorm_pos.ne', hvnorm_pos.ne']
    _ ≤ δ * (vecL2Norm u * vecL2Norm v) := hmul
    _ = δ * vecL2Norm u * vecL2Norm v := by ring

end RestrictedOrthogonality

/-! ### $\ell_1$ (Babel) coherence function -/

section L1Coherence

variable {m J : Type*} [Fintype m]

/-- The **$\ell_1$-coherence (Babel) function** `μ₁(k)` of a matrix `A : Matrix m J ℝ` at sparsity
level `k : ℕ`, defined as the supremum of `∑ j ∈ S, |⟨A_{:, i}, A_{:, j}⟩|` over all column indices
`i : J` and subsets `S ⊆ J \ {i}` of cardinality `k` (with `0` inserted so `μ₁(k) = 0` when no
such subset exists). -/
noncomputable def l1Coherence (A : Matrix m J ℝ) (k : ℕ) : ℝ :=
  sSup (insert (0 : ℝ)
    {c : ℝ | ∃ (i : J) (S : Finset J), i ∉ S ∧ S.card = k ∧
      c = ∑ j ∈ S, |dotProduct (A.col i) (A.col j)|})

theorem l1Coherence_def (A : Matrix m J ℝ) (k : ℕ) :
    l1Coherence A k = sSup (insert (0 : ℝ)
      {c : ℝ | ∃ (i : J) (S : Finset J), i ∉ S ∧ S.card = k ∧
        c = ∑ j ∈ S, |dotProduct (A.col i) (A.col j)|}) := by rfl

private lemma bddAbove_l1CoherenceSet [Finite J] (A : Matrix m J ℝ) (k : ℕ) :
    BddAbove (insert (0 : ℝ)
      {c : ℝ | ∃ (i : J) (S : Finset J), i ∉ S ∧ S.card = k ∧
        c = ∑ j ∈ S, |dotProduct (A.col i) (A.col j)|}) := by
  let _ := Fintype.ofFinite J
  refine ⟨∑ i : J, ∑ j : J, |dotProduct (A.col i) (A.col j)|, ?_⟩
  rintro c (rfl | ⟨i, S, _, _, rfl⟩)
  · positivity
  · calc ∑ j ∈ S, |dotProduct (A.col i) (A.col j)|
        ≤ ∑ j : J, |dotProduct (A.col i) (A.col j)| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
      _ ≤ ∑ i' : J, ∑ j : J, |dotProduct (A.col i') (A.col j)| :=
          Finset.single_le_sum
            (f := fun i' : J ↦ ∑ j : J, |dotProduct (A.col i') (A.col j)|)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)

/-- At `k = 0`, the $\ell_1$-coherence `l1Coherence A 0` is `0`. -/
@[simp]
theorem l1Coherence_zero (A : Matrix m J ℝ) : l1Coherence A 0 = 0 := by
  rw [l1Coherence_def]
  have hset : insert (0 : ℝ)
      {c : ℝ | ∃ (i : J) (S : Finset J), i ∉ S ∧ S.card = 0 ∧
        c = ∑ j ∈ S, |dotProduct (A.col i) (A.col j)|} = {0} := by
    ext c
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, or_iff_left_iff_imp]
    rintro ⟨_, S, _, hcard, rfl⟩
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
  rw [hset, csSup_singleton]

/-- The $\ell_1$-coherence `l1Coherence A k` is always nonnegative. -/
theorem l1Coherence_nonneg [Finite J] (A : Matrix m J ℝ) (k : ℕ) : 0 ≤ l1Coherence A k :=
  le_csSup (bddAbove_l1CoherenceSet A k) (Set.mem_insert 0 _)

/-- Every off-diagonal column correlation sum over a size-`k` subset `S` not containing `i` is
bounded above by `l1Coherence A k`. -/
theorem sum_abs_dotProduct_col_le_l1Coherence [Finite J] (A : Matrix m J ℝ) {i : J} {S : Finset J}
    (hi : i ∉ S) :
    ∑ j ∈ S, |dotProduct (A.col i) (A.col j)| ≤ l1Coherence A S.card :=
  le_csSup (bddAbove_l1CoherenceSet A S.card) (Set.mem_insert_of_mem _ ⟨i, S, hi, rfl, rfl⟩)

/-- Upper-bound characterization of `l1Coherence A k` for nonnegative thresholds `C ≥ 0`. -/
theorem l1Coherence_le_iff [Finite J] (A : Matrix m J ℝ) (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    l1Coherence A k ≤ C ↔
      ∀ (i : J) (S : Finset J), i ∉ S → S.card = k →
        ∑ j ∈ S, |dotProduct (A.col i) (A.col j)| ≤ C := by
  constructor
  · intro hle i S hi hcard
    exact le_trans (hcard ▸ sum_abs_dotProduct_col_le_l1Coherence A hi) hle
  · intro hbound
    refine csSup_le (Set.insert_nonempty 0 _) ?_
    rintro c (rfl | ⟨i, S, hi, hcard, rfl⟩)
    · exact hC
    · exact hbound i S hi hcard

/-- Concrete `2 × 2` positive and negative witnesses for `PaperLib.Matrix.IsRestrictedOrthogonal`:
the `2 × 2` identity satisfies `(1, 1)`-ROP with constant `0`, while the rank-one all-ones matrix
fails `(1, 1)`-ROP with constant `1 / 2`. -/
theorem exists_isRestrictedOrthogonal_and_not_fin2 :
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsRestrictedOrthogonal A 1 1 0) ∧
    (∃ A : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsRestrictedOrthogonal A 1 1 (1 / 2)) := by
  refine ⟨⟨1, ?_⟩, ⟨Matrix.of fun _ _ ↦ 1, ?_⟩⟩
  · have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsOrthonormalCols := by
      rw [isOrthonormalCols_iff, transpose_one, Matrix.mul_one]
    exact IsOrthonormalCols.isRestrictedOrthogonal h1 1 1 le_rfl
  · intro h
    let u : Fin 2 → ℝ := Pi.single 0 1
    let v : Fin 2 → ℝ := Pi.single 1 1
    have hu : IsSparseVec 1 u := ⟨{0}, by simp, fun j hj ↦ by
      fin_cases j
      · exact absurd (Finset.mem_singleton_self 0) hj
      · simp [u]⟩
    have hv : IsSparseVec 1 v := ⟨{1}, by simp, fun j hj ↦ by
      fin_cases j
      · simp [v]
      · exact absurd (Finset.mem_singleton_self 1) hj⟩
    have hdisj : Disjoint (sparseSupport u) (sparseSupport v) := by
      refine Finset.disjoint_left.mpr fun j hju hjv ↦ ?_
      rw [mem_sparseSupport_iff] at hju hjv
      fin_cases j
      · exact hjv (by simp [v])
      · exact hju (by simp [u])
    have hbd := h.abs_dotProduct_le hu hv hdisj
    have hdot : dotProduct ((Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) *ᵥ u)
        ((Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ)) *ᵥ v) = 2 := by
      simp [u, v, dotProduct, mulVec]
    have hun : vecL2Norm u = 1 := by
      simp [vecL2Norm_def, vecL2NormSq_def, u, Fin.sum_univ_two]
    have hvn : vecL2Norm v = 1 := by
      simp [vecL2Norm_def, vecL2NormSq_def, v, Fin.sum_univ_two]
    rw [hdot, hun, hvn] at hbd
    norm_num at hbd

end L1Coherence

end PaperLib.Matrix
