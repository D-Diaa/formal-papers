module

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Sym.Sym2

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Diagonal Commutators and Connes Spectral Distance on Matrices

This module develops the matrix-level foundations of Alain Connes' spectral (noncommutative)
distance on finite index sets, where functions on a finite set `V` act as diagonal matrices on
Euclidean space `ℓ²(V)` and symmetric real matrices play the role of discrete Dirac operators.

## Main declarations

* `Matrix.commutator_diagonal_apply`, `Matrix.IsSymm.isAlternating_commutator_diagonal`: pointwise
  diagonal commutator formula `(a i - a j) * D i j` and alternating structure when `D` is symmetric.
* `Matrix.l2_opNorm_map_ofReal`, `Matrix.l2_opNorm_submatrix_embedding_le`,
  `Matrix.l2_opNorm_reindex`, `Matrix.l2_opNorm_induceVerts_le`: Euclidean `ℓ²` operator norm under
  complexification, principal submatrix embeddings, index equivalences, and subset compression.
* `Matrix.IsAdmissibleDiag`, `Matrix.connesDist`, `Matrix.connesDist_eq_iSup_real`,
  `Matrix.connesDist_self`, `Matrix.connesDist_symm`, `Matrix.connesDist_triangle`,
  `Matrix.connesDist_smul_of_pos`, `Matrix.connesDist_reindex`: diagonal admissibility, Connes
  spectral distance in `ℝ≥0∞`, real diagonal reduction, extended pseudometric axioms, scaling, and
  reindexing invariance.
* `Matrix.edgeWeight`, `Matrix.deleteEdge`, `Matrix.restrictVerts`, `Matrix.deleteVert`,
  `Matrix.induceVerts`: extended inverse edge weights `(ENNReal.ofReal (D i j))⁻¹` and matrix
  modifications for edge deletion, zero-extended vertex restriction, single-vertex deletion, and
  principal compression.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace Matrix

/-! ### Diagonal commutators and alternating structure -/

section CommutatorDiagonal
variable {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]

/-- Over a commutative ring `R`, the `(i, j)`-entry of `⁅Matrix.diagonal a, D⁆` equals
`(a i - a j) * D i j`. -/
theorem commutator_diagonal_apply (a : V → R) (D : Matrix V V R) (i j : V) :
    (⁅Matrix.diagonal a, D⁆) i j = (a i - a j) * D i j := by
  simp [Ring.lie_def, mul_comm (D i j), sub_mul]

/-- For a symmetric matrix `D` over a commutative ring `R`, the diagonal commutator
`⁅Matrix.diagonal a, D⁆` is alternating (`Mᵀ = -M ∧ ∀ i, M i i = 0`). -/
theorem IsSymm.isAlternating_commutator_diagonal {D : Matrix V V R} (hD : D.IsSymm) (a : V → R) :
    (⁅Matrix.diagonal a, D⁆).IsAlternating := by
  refine isAlternating_iff.mpr ⟨?_, fun i ↦ by simp [commutator_diagonal_apply]⟩
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, commutator_diagonal_apply, hD.apply j i]
  ring

end CommutatorDiagonal

/-! ### Euclidean `ℓ²` operator norm under complexification, embeddings, and reindexing -/

section L2OpNorm

/-- Real-to-complex entrywise complexification preserves the Euclidean `ℓ²` operator norm of any
real rectangular matrix `M : Matrix m n ℝ`. -/
theorem l2_opNorm_map_ofReal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : ‖M.map Complex.ofReal‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun z ↦ ?_
    let u : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z.ofLp j).re
    let v : EuclideanSpace ℝ n := WithLp.toLp 2 fun j ↦ (z.ofLp j).im
    let w : EuclideanSpace ℂ m :=
      (toEuclideanLin.trans LinearMap.toContinuousLinearMap) (M.map Complex.ofReal) z
    let mu : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm (M *ᵥ u.ofLp)
    let mv : EuclideanSpace ℝ m := (EuclideanSpace.equiv m ℝ).symm (M *ᵥ v.ofLp)
    refine (sq_le_sq₀ (norm_nonneg w) (mul_nonneg (norm_nonneg M) (norm_nonneg z))).mp ?_
    have hcoord (i : m) : ‖w.ofLp i‖ ^ 2 = (mu.ofLp i) ^ 2 + (mv.ofLp i) ^ 2 := by
      have hre : (w.ofLp i).re = mu.ofLp i := by simp [w, mu, u, mulVec, dotProduct]
      have him : (w.ofLp i).im = mv.ofLp i := by simp [w, mv, v, mulVec, dotProduct]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]; ring
    have hw_sq : ‖w‖ ^ 2 = ‖mu‖ ^ 2 + ‖mv‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hcoord i
    have hz_sq : ‖u‖ ^ 2 + ‖v‖ ^ 2 = ‖z‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hmu : ‖mu‖ ^ 2 ≤ (‖M‖ * ‖u‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg mu) (mul_nonneg (norm_nonneg M) (norm_nonneg u))).mpr
        (M.l2_opNorm_mulVec u)
    have hmv : ‖mv‖ ^ 2 ≤ (‖M‖ * ‖v‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg mv) (mul_nonneg (norm_nonneg M) (norm_nonneg v))).mpr
        (M.l2_opNorm_mulVec v)
    calc ‖w‖ ^ 2 = ‖mu‖ ^ 2 + ‖mv‖ ^ 2 := hw_sq
      _ ≤ (‖M‖ * ‖u‖) ^ 2 + (‖M‖ * ‖v‖) ^ 2 := add_le_add hmu hmv
      _ = ‖M‖ ^ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by ring
      _ = (‖M‖ * ‖z‖) ^ 2 := by rw [hz_sq]; ring
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (M.map Complex.ofReal)) fun u ↦ ?_
    let uC : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ (u.ofLp j : ℂ)
    let wR : EuclideanSpace ℝ m := (toEuclideanLin.trans LinearMap.toContinuousLinearMap) M u
    let wC : EuclideanSpace ℂ m :=
      (EuclideanSpace.equiv m ℂ).symm ((M.map Complex.ofReal) *ᵥ uC.ofLp)
    have huC : ‖uC‖ = ‖u‖ :=
      (sq_eq_sq₀ (norm_nonneg uC) (norm_nonneg u)).mp (by simp [EuclideanSpace.norm_sq_eq, uC])
    have hwC : ‖wR‖ = ‖wC‖ := by
      refine (sq_eq_sq₀ (norm_nonneg wR) (norm_nonneg wC)).mp ?_
      simp only [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : wC.ofLp i = (wR.ofLp i : ℂ) := by simp [wC, wR, uC, mulVec, dotProduct]
      rw [hi, Complex.norm_real]
    rw [hwC, ← huC]; exact (M.map Complex.ofReal).l2_opNorm_mulVec uC

/-- Principal compression along an injective embedding `f : J ↪ I` does not increase the Euclidean
`ℓ²` operator norm of `M : Matrix I I 𝕜`. -/
theorem l2_opNorm_submatrix_embedding_le {I J 𝕜 : Type*} [RCLike 𝕜]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (M : Matrix I I 𝕜) (f : J ↪ I) :
    ‖M.submatrix f f‖ ≤ ‖M‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let xExt : EuclideanSpace 𝕜 I :=
    WithLp.toLp 2 fun i ↦ ∑ j : J, if f j = i then x.ofLp j else 0
  have hxExt_apply (j : J) : xExt.ofLp (f j) = x.ofLp j := by simp [xExt, f.injective.eq_iff]
  have hxExt_zero {i : I} (hi : i ∉ Finset.univ.image f) : xExt.ofLp i = 0 := by
    simp only [xExt]
    exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hfj ↦
      (hi (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hfj⟩)).elim
  have hxExt_norm : ‖xExt‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg xExt) (norm_nonneg x)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun i _ hi ↦ by
      simp [hxExt_zero hi], Finset.sum_image fun _ _ _ _ h ↦ f.injective h]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hxExt_apply j]
  let ySub : EuclideanSpace 𝕜 J :=
    (toEuclideanLin.trans LinearMap.toContinuousLinearMap) (M.submatrix f f) x
  let yFull : EuclideanSpace 𝕜 I := (EuclideanSpace.equiv I 𝕜).symm (M *ᵥ xExt.ofLp)
  have hmul (p : J) : ySub.ofLp p = yFull.ofLp (f p) := by
    simp only [ySub, yFull, toEuclideanLin, toLpLin_apply, LinearEquiv.trans_apply,
      LinearMap.coe_toContinuousLinearMap', PiLp.coe_symm_continuousLinearEquiv, mulVec,
      dotProduct, submatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun i _ hi ↦ by
      simp [hxExt_zero hi], Finset.sum_image fun _ _ _ _ h ↦ f.injective h]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hxExt_apply q]
  have hle : ‖ySub‖ ≤ ‖yFull‖ := by
    refine (sq_le_sq₀ (norm_nonneg ySub) (norm_nonneg yFull)).mp ?_
    simp only [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ p : J, ‖ySub.ofLp p‖ ^ 2) =
        ∑ i ∈ Finset.univ.image f, ‖yFull.ofLp i‖ ^ 2 := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ f.injective h]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hmul p]
    rw [hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact hle.trans ((M.l2_opNorm_mulVec xExt).trans_eq (by rw [hxExt_norm]))

/-- Reindexing both rows and columns of a square matrix along `e : I ≃ J` preserves the Euclidean
`ℓ²` operator norm. -/
theorem l2_opNorm_reindex {I J 𝕜 : Type*} [RCLike 𝕜]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (M : Matrix I I 𝕜) : ‖Matrix.reindex e e M‖ = ‖M‖ := by
  refine le_antisymm (l2_opNorm_submatrix_embedding_le M e.symm.toEmbedding) ?_
  simpa using l2_opNorm_submatrix_embedding_le (Matrix.reindex e e M) e.toEmbedding

private lemma l2_opNorm_map_conj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) : ‖M.map (starRingEnd ℂ)‖ = ‖M‖ := by
  have hle : ∀ A : Matrix m n ℂ, ‖A.map (starRingEnd ℂ)‖ ≤ ‖A‖ := fun A ↦ by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    let x' : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ starRingEnd ℂ (x.ofLp j)
    have hx' : ‖x'‖ = ‖x‖ :=
      (sq_eq_sq₀ (norm_nonneg x') (norm_nonneg x)).mp (by simp [EuclideanSpace.norm_sq_eq, x'])
    let y : EuclideanSpace ℂ m :=
      (toEuclideanLin.trans LinearMap.toContinuousLinearMap) (A.map (starRingEnd ℂ)) x
    let y' : EuclideanSpace ℂ m := (EuclideanSpace.equiv m ℂ).symm (A *ᵥ x'.ofLp)
    have hy : ‖y‖ = ‖y'‖ := by
      refine (sq_eq_sq₀ (norm_nonneg y) (norm_nonneg y')).mp ?_
      simp only [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : y.ofLp i = starRingEnd ℂ (y'.ofLp i) := by
        simp [y, y', x', mulVec, dotProduct]
      rw [hcoord, RingHomIsometric.norm_map]
    rw [hy, ← hx']; exact A.l2_opNorm_mulVec x'
  refine le_antisymm (hle M) ?_
  have hinv : (M.map (starRingEnd ℂ)).map (starRingEnd ℂ) = M := by ext i j; simp
  simpa [hinv] using hle (M.map (starRingEnd ℂ))

end L2OpNorm

/-! ### Admissible diagonals and Connes spectral distance -/

section AdmissibleDiag
variable {V W J 𝕜 : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype J] [DecidableEq J] [RCLike 𝕜]

/-- A diagonal vector `a : V → 𝕜` is *admissible* for a real matrix `D : Matrix V V ℝ` if the
commutator `⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆` has Euclidean `ℓ²` operator norm at most
`1`. -/
def IsAdmissibleDiag (D : Matrix V V ℝ) (a : V → 𝕜) : Prop :=
  ‖⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆‖ ≤ 1

/-- Definitional unfolding of `Matrix.IsAdmissibleDiag`. -/
theorem isAdmissibleDiag_def (D : Matrix V V ℝ) (a : V → 𝕜) :
    D.IsAdmissibleDiag a = (‖⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆‖ ≤ 1) := by rfl

@[simp, grind =] theorem isAdmissibleDiag_iff {D : Matrix V V ℝ} {a : V → 𝕜} :
    D.IsAdmissibleDiag a ↔ ‖⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆‖ ≤ 1 := Iff.rfl

/-- Over `ℝ`, `D.IsAdmissibleDiag a` holds if and only if `‖⁅Matrix.diagonal a, D⁆‖ ≤ 1`. -/
theorem isAdmissibleDiag_real_iff {D : Matrix V V ℝ} {a : V → ℝ} :
    D.IsAdmissibleDiag a ↔ ‖⁅Matrix.diagonal a, D⁆‖ ≤ 1 := by
  have hmap : D.map (algebraMap ℝ ℝ) = D := by ext i j; simp
  rw [isAdmissibleDiag_iff, hmap]

/-- Every constant diagonal `fun _ ↦ c` commutes with `D` and is therefore admissible. -/
theorem isAdmissibleDiag_const (D : Matrix V V ℝ) (c : 𝕜) :
    D.IsAdmissibleDiag (fun _ : V ↦ c) := by
  have hcomm : ⁅Matrix.diagonal (fun _ : V ↦ c), D.map (algebraMap ℝ 𝕜)⁆ = 0 := by
    ext i j; simp [commutator_diagonal_apply]
  simp [hcomm]

/-- The zero diagonal is admissible for every matrix `D`. -/
theorem isAdmissibleDiag_zero (D : Matrix V V ℝ) : D.IsAdmissibleDiag (0 : V → 𝕜) :=
  isAdmissibleDiag_const D 0

/-- Adding a constant function preserves diagonal admissibility. -/
theorem IsAdmissibleDiag.add_const {D : Matrix V V ℝ} {a : V → 𝕜}
    (ha : D.IsAdmissibleDiag a) (c : 𝕜) : D.IsAdmissibleDiag (a + fun _ ↦ c) := by
  rw [isAdmissibleDiag_iff] at ha ⊢
  have hcomm : ⁅Matrix.diagonal (a + fun _ ↦ c), D.map (algebraMap ℝ 𝕜)⁆ =
      ⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆ := by
    ext i j; simp [commutator_diagonal_apply]
  rwa [hcomm]

/-- Constant-shift invariance of `Matrix.IsAdmissibleDiag`. -/
theorem isAdmissibleDiag_add_const_iff {D : Matrix V V ℝ} {a : V → 𝕜} (c : 𝕜) :
    D.IsAdmissibleDiag (a + fun _ ↦ c) ↔ D.IsAdmissibleDiag a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_const c⟩
  have h' := h.add_const (-c)
  have heq : (a + fun _ : V ↦ c) + (fun _ : V ↦ -c) = a := by ext v; simp
  rwa [heq] at h'

/-- Subtracting a constant function preserves diagonal admissibility. -/
theorem IsAdmissibleDiag.sub_const {D : Matrix V V ℝ} {a : V → 𝕜}
    (ha : D.IsAdmissibleDiag a) (c : 𝕜) : D.IsAdmissibleDiag (a - fun _ ↦ c) := by
  have heq : (a - fun _ : V ↦ c) = (a + fun _ : V ↦ -c) := by ext v; simp [sub_eq_add_neg]
  rw [heq]; exact ha.add_const (-c)

/-- Negating an admissible diagonal preserves `Matrix.IsAdmissibleDiag`. -/
theorem IsAdmissibleDiag.neg {D : Matrix V V ℝ} {a : V → 𝕜} (ha : D.IsAdmissibleDiag a) :
    D.IsAdmissibleDiag (-a) := by
  rw [isAdmissibleDiag_iff] at ha ⊢
  have hcomm : ⁅Matrix.diagonal (-a), D.map (algebraMap ℝ 𝕜)⁆ =
      -⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆ := by
    ext i j; rw [Matrix.neg_apply, commutator_diagonal_apply, commutator_diagonal_apply]
    simp only [Pi.neg_apply]; ring
  rwa [hcomm, norm_neg]

/-- Negation invariance of `Matrix.IsAdmissibleDiag`. -/
theorem isAdmissibleDiag_neg_iff {D : Matrix V V ℝ} {a : V → 𝕜} :
    D.IsAdmissibleDiag (-a) ↔ D.IsAdmissibleDiag a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, IsAdmissibleDiag.neg⟩

/-- Scaling an admissible diagonal by `c : 𝕜` with `‖c‖ ≤ 1` preserves `Matrix.IsAdmissibleDiag`. -/
theorem IsAdmissibleDiag.smul {D : Matrix V V ℝ} {a : V → 𝕜}
    (ha : D.IsAdmissibleDiag a) {c : 𝕜} (hc : ‖c‖ ≤ 1) : D.IsAdmissibleDiag (c • a) := by
  rw [isAdmissibleDiag_iff] at ha ⊢
  have hcomm : ⁅Matrix.diagonal (c • a), D.map (algebraMap ℝ 𝕜)⁆ =
      c • ⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆ := by
    ext i j; rw [Matrix.smul_apply, commutator_diagonal_apply, commutator_diagonal_apply]
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hcomm, norm_smul]
  exact (mul_le_mul hc ha (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Reindexing characterization of `Matrix.IsAdmissibleDiag` along `e : V ≃ W`. -/
theorem isAdmissibleDiag_reindex_iff (D : Matrix V V ℝ) (e : V ≃ W) (b : W → 𝕜) :
    (D.reindex e e).IsAdmissibleDiag b ↔ D.IsAdmissibleDiag (b ∘ e) := by
  rw [isAdmissibleDiag_iff, isAdmissibleDiag_iff]
  have hcomm : ⁅Matrix.diagonal b, (D.reindex e e).map (algebraMap ℝ 𝕜)⁆ =
      Matrix.reindex e e ⁅Matrix.diagonal (b ∘ e), D.map (algebraMap ℝ 𝕜)⁆ := by
    ext i j; simp [commutator_diagonal_apply, Function.comp_apply]
  rw [hcomm, l2_opNorm_reindex]

/-- Pushing an admissible diagonal `a : V → 𝕜` forward along `e : V ≃ W` via `a ∘ e.symm` yields an
admissible diagonal for `D.reindex e e`. -/
theorem IsAdmissibleDiag.reindex {D : Matrix V V ℝ} {a : V → 𝕜}
    (ha : D.IsAdmissibleDiag a) (e : V ≃ W) : (D.reindex e e).IsAdmissibleDiag (a ∘ e.symm) := by
  rw [isAdmissibleDiag_reindex_iff]
  have heq : (a ∘ e.symm) ∘ e = a := by ext v; simp
  rwa [heq]

/-- Pulling back an admissible diagonal along an embedding `f : J ↪ V` yields an admissible
diagonal for the principal compression `D.submatrix f f`. -/
theorem IsAdmissibleDiag.comp_embedding {D : Matrix V V ℝ} {a : V → 𝕜}
    (ha : D.IsAdmissibleDiag a) (f : J ↪ V) : (D.submatrix f f).IsAdmissibleDiag (a ∘ f) := by
  rw [isAdmissibleDiag_iff] at ha ⊢
  have hsub : ⁅Matrix.diagonal (a ∘ f), (D.submatrix f f).map (algebraMap ℝ 𝕜)⁆ =
      (⁅Matrix.diagonal a, D.map (algebraMap ℝ 𝕜)⁆).submatrix f f := by
    ext p q; simp [commutator_diagonal_apply, Function.comp_apply]
  rw [hsub]; exact (l2_opNorm_submatrix_embedding_le _ f).trans ha

end AdmissibleDiag

section ConnesDist
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Real-to-complex coercion preserves and reflects diagonal admissibility for
`D : Matrix V V ℝ`. -/
theorem isAdmissibleDiag_ofReal_iff {D : Matrix V V ℝ} {b : V → ℝ} :
    D.IsAdmissibleDiag (fun v ↦ (b v : ℂ)) ↔ D.IsAdmissibleDiag b := by
  rw [isAdmissibleDiag_iff, isAdmissibleDiag_real_iff]
  have hmap : ⁅Matrix.diagonal (fun v ↦ (b v : ℂ)), D.map (algebraMap ℝ ℂ)⁆ =
      (⁅Matrix.diagonal b, D⁆).map Complex.ofReal := by
    ext i j; simp [commutator_diagonal_apply]
  rw [hmap, l2_opNorm_map_ofReal]

/-- Pointwise complex conjugation `star a` preserves complex diagonal admissibility for a real
matrix `D`. -/
theorem IsAdmissibleDiag.star_complex {D : Matrix V V ℝ} {a : V → ℂ}
    (ha : D.IsAdmissibleDiag a) : D.IsAdmissibleDiag (star a) := by
  rw [isAdmissibleDiag_iff] at ha ⊢
  have hconj : ⁅Matrix.diagonal (star a), D.map (algebraMap ℝ ℂ)⁆ =
      (⁅Matrix.diagonal a, D.map (algebraMap ℝ ℂ)⁆).map (starRingEnd ℂ) := by
    ext i j; simp [commutator_diagonal_apply]
  rwa [hconj, l2_opNorm_map_conj]

/-- Taking the pointwise real part `fun v ↦ (a v).re` of a complex `D`-admissible diagonal yields a
real `D`-admissible diagonal. -/
theorem IsAdmissibleDiag.re_of_complex {D : Matrix V V ℝ} {a : V → ℂ}
    (ha : D.IsAdmissibleDiag a) : D.IsAdmissibleDiag (fun v ↦ (a v).re) := by
  rw [← isAdmissibleDiag_ofReal_iff, isAdmissibleDiag_iff]
  have havg : ⁅Matrix.diagonal (fun v ↦ ((a v).re : ℂ)), D.map (algebraMap ℝ ℂ)⁆ =
      (2 : ℂ)⁻¹ • (⁅Matrix.diagonal a, D.map (algebraMap ℝ ℂ)⁆ +
        ⁅Matrix.diagonal (star a), D.map (algebraMap ℝ ℂ)⁆) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.add_apply, commutator_diagonal_apply, commutator_diagonal_apply,
      commutator_diagonal_apply]
    simp only [Pi.star_apply, RCLike.star_def, Complex.re_eq_add_conj, smul_eq_mul]; ring
  have hstar : ‖⁅Matrix.diagonal (star a), D.map (algebraMap ℝ ℂ)⁆‖ ≤ 1 :=
    isAdmissibleDiag_iff.mp ha.star_complex
  have ha' : ‖⁅Matrix.diagonal a, D.map (algebraMap ℝ ℂ)⁆‖ ≤ 1 := isAdmissibleDiag_iff.mp ha
  have hnorm2 : ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ := by norm_num
  have hsum : ‖⁅Matrix.diagonal a, D.map (algebraMap ℝ ℂ)⁆ +
      ⁅Matrix.diagonal (star a), D.map (algebraMap ℝ ℂ)⁆‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith)
  rw [havg, norm_smul, hnorm2]; linarith

/-- The Connes spectral (noncommutative) distance `D.connesDist x y ∈ ℝ≥0∞` associated to a real
matrix `D : Matrix V V ℝ`, defined as the supremum of `‖a x - a y‖` over all complex `D`-admissible
diagonals `a : V → ℂ`. -/
noncomputable def connesDist (D : Matrix V V ℝ) (x y : V) : ℝ≥0∞ :=
  ⨆ (a : V → ℂ) (_ : D.IsAdmissibleDiag a), ENNReal.ofReal ‖a x - a y‖

/-- Definitional unfolding of `Matrix.connesDist`. -/
theorem connesDist_def (D : Matrix V V ℝ) (x y : V) :
    D.connesDist x y = ⨆ (a : V → ℂ) (_ : D.IsAdmissibleDiag a), ENNReal.ofReal ‖a x - a y‖ := by
  rfl

/-- Any complex `D`-admissible diagonal `a : V → ℂ` gives a lower bound
`ENNReal.ofReal ‖a x - a y‖ ≤ D.connesDist x y`. -/
theorem le_connesDist_of_isAdmissibleDiag {D : Matrix V V ℝ} {a : V → ℂ}
    (ha : D.IsAdmissibleDiag a) (x y : V) :
    ENNReal.ofReal ‖a x - a y‖ ≤ D.connesDist x y :=
  le_iSup₂ (f := fun (b : V → ℂ) (_ : D.IsAdmissibleDiag b) ↦ ENNReal.ofReal ‖b x - b y‖) a ha

/-- **Real reduction for Connes spectral distance**: for any real matrix `D : Matrix V V ℝ`, the
supremum over complex `D`-admissible diagonals equals the supremum over real `D`-admissible
diagonals. -/
theorem connesDist_eq_iSup_real (D : Matrix V V ℝ) (x y : V) :
    D.connesDist x y = ⨆ (a : V → ℝ) (_ : D.IsAdmissibleDiag a), ENNReal.ofReal |a x - a y| := by
  rw [connesDist_def]
  refine le_antisymm (iSup₂_le fun a ha ↦ ?_) (iSup₂_le fun b hb ↦ ?_)
  · let δ : ℂ := a x - a y
    let ω : ℂ := if δ = 0 then 1 else star δ / (‖δ‖ : ℂ)
    have hω_norm : ‖ω‖ ≤ 1 := by
      dsimp only [ω]; split_ifs with hδ
      · simp
      · have hpos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    have hω_mul : ω * δ = (‖δ‖ : ℂ) := by
      dsimp only [ω]; split_ifs with hδ
      · simp [hδ]
      · have hpos : (‖δ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hδ)
        rw [div_mul_eq_mul_div, RCLike.star_def, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hpos]
    let b : V → ℝ := fun v ↦ ((ω • a) v).re
    have hb : D.IsAdmissibleDiag b := (ha.smul hω_norm).re_of_complex
    have hdiff : |b x - b y| = ‖a x - a y‖ := by
      have hre : b x - b y = ‖δ‖ := by
        calc b x - b y = (ω * a x - ω * a y).re := by simp [b, Complex.sub_re]
          _ = (ω * δ).re := by rw [← mul_sub]
          _ = ((‖δ‖ : ℂ)).re := by rw [hω_mul]
          _ = ‖δ‖ := Complex.ofReal_re ‖δ‖
      rw [hre, abs_of_nonneg (norm_nonneg δ)]
    rw [← hdiff]
    exact le_iSup₂ (f := fun (c : V → ℝ) (_ : D.IsAdmissibleDiag c) ↦ ENNReal.ofReal |c x - c y|)
      b hb
  · have hbC : D.IsAdmissibleDiag (fun v ↦ (b v : ℂ)) := isAdmissibleDiag_ofReal_iff.mpr hb
    have hnorm : ‖(b x : ℂ) - (b y : ℂ)‖ = |b x - b y| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm]
    exact le_iSup₂ (f := fun (a : V → ℂ) (_ : D.IsAdmissibleDiag a) ↦ ENNReal.ofReal ‖a x - a y‖)
      (fun v ↦ (b v : ℂ)) hbC

/-- Any real `D`-admissible diagonal `a : V → ℝ` gives a lower bound
`ENNReal.ofReal |a x - a y| ≤ D.connesDist x y`. -/
theorem le_connesDist_of_isAdmissibleDiag_real {D : Matrix V V ℝ} {a : V → ℝ}
    (ha : D.IsAdmissibleDiag a) (x y : V) :
    ENNReal.ofReal |a x - a y| ≤ D.connesDist x y := by
  rw [connesDist_eq_iSup_real]
  exact le_iSup₂ (f := fun (b : V → ℝ) (_ : D.IsAdmissibleDiag b) ↦ ENNReal.ofReal |b x - b y|) a ha

/-- Upper-bound characterization of `D.connesDist x y` in terms of real `D`-admissible diagonals. -/
theorem connesDist_le_iff_real {D : Matrix V V ℝ} {x y : V} {r : ℝ≥0∞} :
    D.connesDist x y ≤ r ↔ ∀ a : V → ℝ, D.IsAdmissibleDiag a → ENNReal.ofReal |a x - a y| ≤ r := by
  rw [connesDist_eq_iSup_real, iSup₂_le_iff]

/-- The Connes spectral distance from any vertex to itself is `0`. -/
@[simp, grind =] theorem connesDist_self (D : Matrix V V ℝ) (x : V) : D.connesDist x x = 0 := by
  simp [connesDist_def]

/-- The Connes spectral distance is symmetric: `D.connesDist x y = D.connesDist y x`. -/
theorem connesDist_symm (D : Matrix V V ℝ) (x y : V) : D.connesDist x y = D.connesDist y x := by
  simp_rw [connesDist_eq_iSup_real, abs_sub_comm]

/-- Triangle inequality for the Connes spectral distance in `ℝ≥0∞`. -/
theorem connesDist_triangle (D : Matrix V V ℝ) (x y z : V) :
    D.connesDist x z ≤ D.connesDist x y + D.connesDist y z := by
  rw [connesDist_le_iff_real]; intro a ha
  calc ENNReal.ofReal |a x - a z|
      ≤ ENNReal.ofReal (|a x - a y| + |a y - a z|) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le (a x) (a y) (a z))
    _ = ENNReal.ofReal |a x - a y| + ENNReal.ofReal |a y - a z| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ D.connesDist x y + D.connesDist y z :=
        add_le_add (le_connesDist_of_isAdmissibleDiag_real ha x y)
          (le_connesDist_of_isAdmissibleDiag_real ha y z)

private lemma connesDist_smul_le_of_pos (D : Matrix V V ℝ) {c : ℝ} (hc : 0 < c) (x y : V) :
    (c • D).connesDist x y ≤ (ENNReal.ofReal c)⁻¹ * D.connesDist x y := by
  rw [connesDist_le_iff_real]; intro a ha
  have hca : D.IsAdmissibleDiag (c • a) := by
    rw [isAdmissibleDiag_real_iff] at ha ⊢
    have hcomm : ⁅Matrix.diagonal (c • a), D⁆ = ⁅Matrix.diagonal a, c • D⁆ := by
      ext i j; rw [commutator_diagonal_apply, commutator_diagonal_apply]
      simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
    rwa [hcomm]
  have habs : |a x - a y| = c⁻¹ * |(c • a) x - (c • a) y| := by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hc]
    rw [inv_mul_cancel_left₀ hc.ne']
  rw [habs, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ENNReal.ofReal_inv_of_pos hc]
  exact mul_le_mul_right (le_connesDist_of_isAdmissibleDiag_real hca x y) _

/-- Positive-scalar inverse homogeneity of Connes spectral distance: for `0 < c`,
`(c • D).connesDist x y = (ENNReal.ofReal c)⁻¹ * D.connesDist x y`. -/
theorem connesDist_smul_of_pos (D : Matrix V V ℝ) {c : ℝ} (hc : 0 < c) (x y : V) :
    (c • D).connesDist x y = (ENNReal.ofReal c)⁻¹ * D.connesDist x y := by
  refine le_antisymm (connesDist_smul_le_of_pos D hc x y) ?_
  have hinv := connesDist_smul_le_of_pos (c • D) (inv_pos.mpr hc) x y
  rw [inv_smul_smul₀ hc.ne', ENNReal.ofReal_inv_of_pos hc, inv_inv] at hinv
  have hc0 : ENNReal.ofReal c ≠ 0 := by simp [hc]
  have hctop : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc (ENNReal.ofReal c)⁻¹ * D.connesDist x y
      ≤ (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal c * (c • D).connesDist x y) :=
        mul_le_mul_right hinv _
    _ = ((ENNReal.ofReal c)⁻¹ * ENNReal.ofReal c) * (c • D).connesDist x y :=
        (mul_assoc _ _ _).symm
    _ = (c • D).connesDist x y := by rw [ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Reindexing both rows and columns of `D` along `e : V ≃ W` preserves Connes spectral distance. -/
theorem connesDist_reindex (D : Matrix V V ℝ) (e : V ≃ W) (x y : V) :
    (D.reindex e e).connesDist (e x) (e y) = D.connesDist x y := by
  refine le_antisymm ?_ ?_
  · rw [connesDist_le_iff_real]; intro b hb
    have hbe : D.IsAdmissibleDiag (b ∘ e) := (isAdmissibleDiag_reindex_iff D e b).mp hb
    simpa [Function.comp_apply] using le_connesDist_of_isAdmissibleDiag_real hbe x y
  · rw [connesDist_le_iff_real]; intro a ha
    have hae : (D.reindex e e).IsAdmissibleDiag (a ∘ e.symm) := ha.reindex e
    simpa [Function.comp_apply] using le_connesDist_of_isAdmissibleDiag_real hae (e x) (e y)

end ConnesDist

/-! ### Extended edge weights, edge deletion, and vertex restrictions -/

section GraphMatrixModifications
variable {V : Type*}

/-- Extended edge weight `D.edgeWeight i j = (ENNReal.ofReal (D i j))⁻¹ ∈ ℝ≥0∞` associated to an
entry of `D : Matrix V V ℝ`, taking value `⊤` whenever `D i j ≤ 0`. -/
noncomputable def edgeWeight (D : Matrix V V ℝ) (i j : V) : ℝ≥0∞ := (ENNReal.ofReal (D i j))⁻¹

/-- Definitional unfolding of `Matrix.edgeWeight`. -/
theorem edgeWeight_def (D : Matrix V V ℝ) (i j : V) :
    D.edgeWeight i j = (ENNReal.ofReal (D i j))⁻¹ := by rfl

@[simp, grind =] theorem edgeWeight_eq_top_iff {D : Matrix V V ℝ} {i j : V} :
    D.edgeWeight i j = ⊤ ↔ D i j ≤ 0 := by
  rw [edgeWeight_def, ENNReal.inv_eq_top, ENNReal.ofReal_eq_zero]

/-- `D.edgeWeight i j` is finite (`< ⊤`) if and only if `0 < D i j`. -/
theorem edgeWeight_lt_top_iff {D : Matrix V V ℝ} {i j : V} :
    D.edgeWeight i j < ⊤ ↔ 0 < D i j := by
  rw [lt_top_iff_ne_top, ne_eq, edgeWeight_eq_top_iff, not_le]

/-- When `0 < D i j`, `D.edgeWeight i j` equals `ENNReal.ofReal (D i j)⁻¹`. -/
theorem edgeWeight_of_pos {D : Matrix V V ℝ} {i j : V} (h : 0 < D i j) :
    D.edgeWeight i j = ENNReal.ofReal (D i j)⁻¹ :=
  (ENNReal.ofReal_inv_of_pos h).symm

/-- Symmetric matrices have symmetric extended edge weights. -/
theorem IsSymm.edgeWeight_symm {D : Matrix V V ℝ} (hD : D.IsSymm) (i j : V) :
    D.edgeWeight i j = D.edgeWeight j i := by
  rw [edgeWeight_def, edgeWeight_def, hD.apply i j]

/-- Deleting an unordered pair `e : Sym2 V` from `D : Matrix V V ℝ` zeroes out the off-diagonal
entries `(i, j)` with `i ≠ j` and `s(i, j) = e`, leaving all other entries unchanged. -/
def deleteEdge [DecidableEq V] (D : Matrix V V ℝ) (e : Sym2 V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i ≠ j ∧ s(i, j) = e then 0 else D i j

/-- Definitional unfolding of `Matrix.deleteEdge`. -/
theorem deleteEdge_def [DecidableEq V] (D : Matrix V V ℝ) (e : Sym2 V) :
    D.deleteEdge e = Matrix.of fun i j ↦ if i ≠ j ∧ s(i, j) = e then 0 else D i j := by rfl

@[simp, grind =] theorem deleteEdge_apply [DecidableEq V] (D : Matrix V V ℝ) (e : Sym2 V)
    (i j : V) : D.deleteEdge e i j = if i ≠ j ∧ s(i, j) = e then 0 else D i j := by rfl

private lemma ne_and_sym2_eq_comm {i j : V} {e : Sym2 V} :
    (j ≠ i ∧ s(j, i) = e) ↔ (i ≠ j ∧ s(i, j) = e) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, Sym2.eq_swap.trans h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, Sym2.eq_swap.trans h2⟩⟩

/-- Symmetry is preserved by `Matrix.deleteEdge`. -/
theorem IsSymm.deleteEdge [DecidableEq V] {D : Matrix V V ℝ} (hD : D.IsSymm) (e : Sym2 V) :
    (D.deleteEdge e).IsSymm := by
  ext i j; simp only [transpose_apply, deleteEdge_apply, hD.apply j i, ne_and_sym2_eq_comm]

/-- The alternating property `Mᵀ = -M ∧ ∀ i, M i i = 0` is preserved by `Matrix.deleteEdge`. -/
theorem IsAlternating.deleteEdge [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsAlternating) (e : Sym2 V) : (M.deleteEdge e).IsAlternating := by
  refine isAlternating_iff.mpr ⟨?_, fun i ↦ by simp [hM.diag_eq_zero i]⟩
  ext i j; simp only [transpose_apply, Matrix.neg_apply, deleteEdge_apply, hM.apply_symm i j,
    ne_and_sym2_eq_comm]; split_ifs <;> simp

/-- Diagonal commutation commutes with `Matrix.deleteEdge`. -/
theorem commutator_diagonal_deleteEdge [Fintype V] [DecidableEq V]
    (a : V → ℝ) (D : Matrix V V ℝ) (e : Sym2 V) :
    ⁅Matrix.diagonal a, D.deleteEdge e⁆ = (⁅Matrix.diagonal a, D⁆).deleteEdge e := by
  ext i j; simp only [commutator_diagonal_apply, deleteEdge_apply]; split_ifs <;> ring

/-- Zero-extended restriction of `D : Matrix V V ℝ` to `S : Set V`, retaining entries on `S × S`
and setting all rows and columns outside `S` to `0`. -/
noncomputable def restrictVerts (D : Matrix V V ℝ) (S : Set V) : Matrix V V ℝ := by
  classical exact Matrix.of fun i j ↦ if i ∈ S ∧ j ∈ S then D i j else 0

/-- Indicator characterization of `Matrix.restrictVerts`. -/
theorem restrictVerts_def (D : Matrix V V ℝ) (S : Set V) :
    D.restrictVerts S = Matrix.of fun i j ↦ (S ×ˢ S).indicator (fun p ↦ D p.1 p.2) (i, j) := by
  classical ext i j; simp [restrictVerts, Set.indicator_apply, Set.mem_prod]

@[simp, grind =] theorem restrictVerts_apply (D : Matrix V V ℝ) (S : Set V) (i j : V)
    [Decidable (i ∈ S ∧ j ∈ S)] :
    D.restrictVerts S i j = if i ∈ S ∧ j ∈ S then D i j else 0 := by
  by_cases h : i ∈ S ∧ j ∈ S <;> simp [restrictVerts, h]

/-- Evaluation of `D.restrictVerts S` inside `S × S`. -/
theorem restrictVerts_apply_of_mem (D : Matrix V V ℝ) {S : Set V} {i j : V}
    (hi : i ∈ S) (hj : j ∈ S) : D.restrictVerts S i j = D i j := by classical simp [hi, hj]

/-- Evaluation of `D.restrictVerts S` when `i ∉ S`. -/
theorem restrictVerts_apply_of_not_mem_left (D : Matrix V V ℝ) {S : Set V} {i : V}
    (hi : i ∉ S) (j : V) : D.restrictVerts S i j = 0 := by classical simp [hi]

/-- Evaluation of `D.restrictVerts S` when `j ∉ S`. -/
theorem restrictVerts_apply_of_not_mem_right (D : Matrix V V ℝ) {S : Set V} (i : V) {j : V}
    (hj : j ∉ S) : D.restrictVerts S i j = 0 := by classical simp [hj]

/-- Symmetry is preserved by `Matrix.restrictVerts`. -/
theorem IsSymm.restrictVerts {D : Matrix V V ℝ} (hD : D.IsSymm) (S : Set V) :
    (D.restrictVerts S).IsSymm := by
  classical ext i j; simp only [transpose_apply, restrictVerts_apply, hD.apply j i, and_comm]

/-- Single-vertex deletion `D.deleteVert z := D.restrictVerts {z}ᶜ`, zeroing row `z` and column
`z` of `D`. -/
noncomputable def deleteVert (D : Matrix V V ℝ) (z : V) : Matrix V V ℝ := D.restrictVerts {z}ᶜ

/-- Definitional unfolding of `Matrix.deleteVert`. -/
theorem deleteVert_def (D : Matrix V V ℝ) (z : V) : D.deleteVert z = D.restrictVerts {z}ᶜ := by rfl

@[simp, grind =] theorem deleteVert_apply [DecidableEq V] (D : Matrix V V ℝ) (z i j : V) :
    D.deleteVert z i j = if i ≠ z ∧ j ≠ z then D i j else 0 := by
  rw [deleteVert_def]; classical simp

/-- Symmetry is preserved by `Matrix.deleteVert`. -/
theorem IsSymm.deleteVert {D : Matrix V V ℝ} (hD : D.IsSymm) (z : V) :
    (D.deleteVert z).IsSymm := hD.restrictVerts {z}ᶜ

/-- Principal compression `D.induceVerts S : Matrix S S ℝ` of `D : Matrix V V ℝ` onto a vertex
subset `S : Set V`. -/
def induceVerts (D : Matrix V V ℝ) (S : Set V) : Matrix S S ℝ := D.submatrix Subtype.val Subtype.val

/-- Definitional unfolding of `Matrix.induceVerts`. -/
theorem induceVerts_def (D : Matrix V V ℝ) (S : Set V) :
    D.induceVerts S = D.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =] theorem induceVerts_apply (D : Matrix V V ℝ) (S : Set V) (i j : S) :
    D.induceVerts S i j = D i.1 j.1 := by rfl

/-- Symmetry is preserved by `Matrix.induceVerts`. -/
theorem IsSymm.induceVerts {D : Matrix V V ℝ} (hD : D.IsSymm) (S : Set V) :
    (D.induceVerts S).IsSymm := hD.submatrix Subtype.val

/-- Principal compression onto `S : Set V` does not increase the Euclidean `ℓ²` operator norm. -/
theorem l2_opNorm_induceVerts_le [Fintype V] [DecidableEq V] (M : Matrix V V ℝ)
    (S : Set V) [Fintype S] : ‖M.induceVerts S‖ ≤ ‖M‖ := by
  classical exact l2_opNorm_submatrix_embedding_le M (Function.Embedding.subtype _)

/-- Restricting a `D`-admissible diagonal `a` to `S : Set V` yields a `(D.induceVerts S)`-admissible
diagonal. -/
theorem IsAdmissibleDiag.induceVerts {𝕜 : Type*} [RCLike 𝕜] [Fintype V] [DecidableEq V]
    {D : Matrix V V ℝ} {a : V → 𝕜} (ha : D.IsAdmissibleDiag a)
    (S : Set V) [Fintype S] [DecidableEq S] :
    (D.induceVerts S).IsAdmissibleDiag (fun u : S ↦ a u.1) :=
  ha.comp_embedding (Function.Embedding.subtype _)

end GraphMatrixModifications

end Matrix
