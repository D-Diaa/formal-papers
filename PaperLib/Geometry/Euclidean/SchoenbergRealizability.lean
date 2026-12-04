module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.LinearAlgebra.Matrix.SemidefLDLT
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Schoenberg Realizability, Cayley–Menger Determinants, and Spherical Criteria

Realizability of finite squared-distance matrices in Euclidean spaces $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), the Cayley–Menger bordered determinant identity, intrinsic
dimension bounds, Cayley–Menger spherical determinant identities, algebraic sphericity
characterizations via the Schoenberg–Gram matrix, and concrete positive/negative `Fin 3`
realizability witnesses, all verified under standard Lean axioms.

## Main declarations

* `EuclideanGeometry.cayleyMengerMatrixOfDist`: the bordered `(Option ι) × (Option ι)`
  Cayley–Menger matrix of an arbitrary squared-distance matrix `D : Matrix ι ι ℝ`.
* `EuclideanGeometry.schoenbergGram`: the centered Schoenberg–Gram matrix of `D` relative to a
  basepoint `i₀ : ι`, indexed by `{i : ι // i ≠ i₀}`.
* `EuclideanGeometry.schoenbergGram_eq_gram`: equality of `schoenbergGram D i₀` with the Gram
  matrix of displacements `p i - p i₀` for any realization `p` of `D`.
* `EuclideanGeometry.det_cayleyMengerMatrixOfDist_eq_det_schoenbergGram`: the determinant identity
  relating `(cayleyMengerMatrixOfDist D).det` to `(schoenbergGram D i₀).det`.
* `EuclideanGeometry.exists_euclidean_sq_dist_eq_iff`: Schoenberg's Euclidean embedding theorem
  (1935) characterizing realizability in `EuclideanSpace ℝ (Fin d)` by positive semidefiniteness
  and rank `≤ d` of `schoenbergGram D i₀`.
* `EuclideanGeometry.areFrameworkCongruent_iff_schoenbergGram_eq`,
  `EuclideanGeometry.exists_affineIsometryEquiv_of_sq_dist_eq`: congruence and affine-isometry
  rigidity via `schoenbergGram`.
* `EuclideanGeometry.schoenbergGram_posSemidef_of_points`,
  `EuclideanGeometry.finrank_vectorSpan_eq_rank_schoenbergGram`,
  `EuclideanGeometry.rank_schoenbergGram_le_finrank_of_points`: point-configuration rank and
  positivity properties.
* `EuclideanGeometry.det_gram_sphere_eq`,
  `EuclideanGeometry.det_dist_add_two_mul_sq_radius_mul_det_cayleyMenger_eq_zero`,
  `EuclideanGeometry.det_dist_add_sq_radius_cayleyMenger_eq_zero_of_mem_affineSpan`,
  `EuclideanGeometry.det_dist_add_sq_radius_cayleyMenger_eq_zero_of_finrank_lt`,
  `EuclideanGeometry.det_dist_eq_zero_of_isSpherical_of_finrank_add_one_lt`:
  Cayley–Menger spherical determinant identities and circumradius / cosphericality consequences.
* `EuclideanGeometry.isSphericalInAffineSpan_of_schoenbergGram_mulVec`,
  `EuclideanGeometry.isSpherical_range_iff_exists_schoenbergGram_mulVec`: algebraic sphericity and
  affine-hull circumcenter characterization via `schoenbergGram`.
* `EuclideanGeometry.equilateralSqDistThree`, `EuclideanGeometry.triangleViolatingSqDistThree`,
  and realizability / non-realizability witnesses on `Fin 3`.
-/

public section

open scoped InnerProductSpace Matrix

namespace EuclideanGeometry

/-! ### 1. Cayley–Menger Matrix and Schoenberg–Gram Matrix -/

section Matrices

variable {ι : Type*}

/-- The bordered `(Option ι) × (Option ι)` Cayley–Menger matrix associated with a
squared-distance matrix `D : Matrix ι ι ℝ`, with `0` at `(none, none)`, `1` along the bordering
row and column, and `D i j` at `(some i, some j)`. -/
def cayleyMengerMatrixOfDist (D : Matrix ι ι ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun a b ↦ match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some i, some j => D i j

/-- Definitional unfolding of `EuclideanGeometry.cayleyMengerMatrixOfDist`. -/
theorem cayleyMengerMatrixOfDist_def (D : Matrix ι ι ℝ) :
    cayleyMengerMatrixOfDist D =
      Matrix.of fun a b ↦ match a, b with
        | none, none => 0
        | none, some _ => 1
        | some _, none => 1
        | some i, some j => D i j := by rfl

@[simp, grind =]
theorem cayleyMengerMatrixOfDist_none_none (D : Matrix ι ι ℝ) :
    cayleyMengerMatrixOfDist D none none = 0 := by rfl

@[simp, grind =]
theorem cayleyMengerMatrixOfDist_none_some (D : Matrix ι ι ℝ) (j : ι) :
    cayleyMengerMatrixOfDist D none (some j) = 1 := by rfl

@[simp, grind =]
theorem cayleyMengerMatrixOfDist_some_none (D : Matrix ι ι ℝ) (i : ι) :
    cayleyMengerMatrixOfDist D (some i) none = 1 := by rfl

@[simp, grind =]
theorem cayleyMengerMatrixOfDist_some_some (D : Matrix ι ι ℝ) (i j : ι) :
    cayleyMengerMatrixOfDist D (some i) (some j) = D i j := by rfl

/-- The Cayley–Menger matrix of a symmetric matrix is symmetric. -/
theorem isSymm_cayleyMengerMatrixOfDist {D : Matrix ι ι ℝ} (hD : D.IsSymm) :
    (cayleyMengerMatrixOfDist D).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply]
  rcases a with _ | i <;> rcases b with _ | j <;> simp [hD.apply]

/-- The centered Schoenberg–Gram matrix of a squared-distance matrix `D : Matrix ι ι ℝ` relative
to a basepoint `i₀ : ι`, indexed by `{i : ι // i ≠ i₀}` with entries
`(1 / 2) * (D i₀ i + D i₀ j - D i j)`. -/
noncomputable def schoenbergGram (D : Matrix ι ι ℝ) (i₀ : ι) :
    Matrix {i : ι // i ≠ i₀} {i : ι // i ≠ i₀} ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * (D i₀ i.1 + D i₀ j.1 - D i.1 j.1)

/-- Definitional unfolding of `EuclideanGeometry.schoenbergGram`. -/
theorem schoenbergGram_def (D : Matrix ι ι ℝ) (i₀ : ι) :
    schoenbergGram D i₀ =
      Matrix.of fun i j ↦ (1 / 2 : ℝ) * (D i₀ i.1 + D i₀ j.1 - D i.1 j.1) := by rfl

@[simp, grind =]
theorem schoenbergGram_apply (D : Matrix ι ι ℝ) (i₀ : ι) (i j : {i : ι // i ≠ i₀}) :
    schoenbergGram D i₀ i j = (1 / 2 : ℝ) * (D i₀ i.1 + D i₀ j.1 - D i.1 j.1) := by rfl

/-- The Schoenberg–Gram matrix of a symmetric matrix is symmetric. -/
theorem isSymm_schoenbergGram {D : Matrix ι ι ℝ} (hD : D.IsSymm) (i₀ : ι) :
    (schoenbergGram D i₀).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, schoenbergGram_apply, hD.apply j.1 i.1]
  ring

end Matrices

/-! ### 2. Gram Representation and Bordered Determinant Identity -/

section GramAndDet

/-- For any family `p : ι → E` realizing `D` (`‖p i - p j‖ ^ 2 = D i j`), `schoenbergGram D i₀`
equals the Gram matrix of the displacement vectors `p i.1 - p i₀`. -/
theorem schoenbergGram_eq_gram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Matrix ι ι ℝ} {p : ι → E} (hp : ∀ i j, ‖p i - p j‖ ^ 2 = D i j) (i₀ : ι) :
    schoenbergGram D i₀ = Matrix.gram ℝ (fun i : {i : ι // i ≠ i₀} ↦ p i.1 - p i₀) := by
  ext i j
  rw [schoenbergGram_apply, Matrix.gram_apply]
  have h1 : ‖(p i.1 - p i₀) - (p j.1 - p i₀)‖ ^ 2 = D i.1 j.1 := by
    rw [sub_sub_sub_cancel_right, hp i.1 j.1]
  rw [norm_sub_sq_real (p i.1 - p i₀) (p j.1 - p i₀)] at h1
  have hi : ‖p i.1 - p i₀‖ ^ 2 = D i₀ i.1 := by rw [norm_sub_rev, hp i₀ i.1]
  have hj : ‖p j.1 - p i₀‖ ^ 2 = D i₀ j.1 := by rw [norm_sub_rev, hp i₀ j.1]
  linarith

private def optionBoundaryEquiv {ι : Type*} [DecidableEq ι] (i₀ : ι) :
    Fin 2 ⊕ {i : ι // i ≠ i₀} ≃ Option ι where
  toFun
    | Sum.inl 0 => some i₀
    | Sum.inl 1 => none
    | Sum.inr i => some i.1
  invFun
    | none => Sum.inl 1
    | some i => if h : i = i₀ then Sum.inl 0 else Sum.inr ⟨i, h⟩
  left_inv x := by
    rcases x with a | i
    · fin_cases a <;> simp
    · simp [i.2]
  right_inv x := by
    rcases x with _ | i
    · rfl
    · by_cases h : i = i₀ <;> simp [h]

/-- Exact determinant identity connecting the bordered Cayley–Menger matrix of a symmetric
zero-diagonal matrix `D` to its centered Schoenberg–Gram matrix at any basepoint `i₀ : ι`. -/
theorem det_cayleyMengerMatrixOfDist_eq_det_schoenbergGram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hsymm : D.IsSymm) (hdiag : ∀ i, D i i = 0) (i₀ : ι) :
    (cayleyMengerMatrixOfDist D).det =
      (-1 : ℝ) ^ Fintype.card ι * 2 ^ (Fintype.card ι - 1) * (schoenbergGram D i₀).det := by
  let κ := {i : ι // i ≠ i₀}
  let e : Fin 2 ⊕ κ ≃ Option ι := optionBoundaryEquiv i₀
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ if a = b then 0 else 1
  let B : Matrix (Fin 2) κ ℝ := Matrix.of fun a j ↦ if a = 0 then D i₀ j.1 else 1
  let Dsub : Matrix κ κ ℝ := Matrix.of fun i j ↦ D i.1 j.1
  have hAA : A * A = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have _ : Invertible A := invertibleOfLeftInverse A A hAA
  have hinvA : ⅟A = A := by
    rw [invOf_eq_left_inv hAA]
  have hAdet : A.det = -1 := by
    rw [Matrix.det_fin_two]
    simp [A]
  have hsub : (cayleyMengerMatrixOfDist D).submatrix e e = Matrix.fromBlocks A B Bᵀ Dsub := by
    ext x y
    rcases x with a | i <;> rcases y with b | j
    · fin_cases a <;> fin_cases b <;> simp [e, optionBoundaryEquiv, A, hdiag i₀]
    · fin_cases a <;> simp [e, optionBoundaryEquiv, B]
    · fin_cases b
      · simp [e, optionBoundaryEquiv, B, Function.swap, hsymm.apply i.1 i₀]
      · simp [e, optionBoundaryEquiv, B, Function.swap]
    · simp [e, optionBoundaryEquiv, Dsub]
  have hschur : Dsub - Bᵀ * ⅟A * B = (-2 : ℝ) • schoenbergGram D i₀ := by
    rw [hinvA]
    ext i j
    have hmul : (Bᵀ * A * B) i j = D i₀ i.1 + D i₀ j.1 := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, B, A,
        Matrix.of_apply]
      norm_num
      ring
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, schoenbergGram_apply, Dsub,
      Matrix.of_apply, hmul]
    ring
  have hdet_eq : (cayleyMengerMatrixOfDist D).det =
      A.det * ((-2 : ℝ) • schoenbergGram D i₀).det := by
    rw [← Matrix.det_submatrix_equiv_self e (cayleyMengerMatrixOfDist D), hsub,
      Matrix.det_fromBlocks₁₁, hschur]
  have hcard : Fintype.card ι = Fintype.card κ + 1 := by
    have hsum : Fintype.card (Fin 2 ⊕ κ) = Fintype.card (Fin 2) + Fintype.card κ :=
      Fintype.card_sum
    rw [Fintype.card_congr e, Fintype.card_option, Fintype.card_fin] at hsum
    omega
  rw [hdet_eq, hAdet, Matrix.det_smul, show Fintype.card κ = Fintype.card ι - 1 by omega]
  have hpow : (-1 : ℝ) * (-2 : ℝ) ^ (Fintype.card ι - 1) =
      (-1 : ℝ) ^ Fintype.card ι * 2 ^ (Fintype.card ι - 1) := by
    have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
    rw [show (-2 : ℝ) = (-1 : ℝ) * 2 by ring, mul_pow, ← mul_assoc, ← pow_succ',
      Nat.sub_add_cancel hcard_pos]
  rw [← mul_assoc, hpow]

end GramAndDet

/-! ### 3. Schoenberg's Euclidean Embedding Theorem and Rank Identities -/

section SchoenbergEmbedding

/-- Any family of points `p : ι → E` in a real inner product space yields a positive-semidefinite
Schoenberg–Gram matrix. -/
theorem schoenbergGram_posSemidef_of_points {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ι → E) (i₀ : ι) :
    (schoenbergGram (fun i j ↦ ‖p i - p j‖ ^ 2) i₀).PosSemidef := by
  rw [schoenbergGram_eq_gram (D := fun i j ↦ ‖p i - p j‖ ^ 2) (fun _ _ ↦ rfl) i₀]
  exact Matrix.posSemidef_gram ℝ _

private lemma span_sub_ne_eq_vectorSpan {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ι → E) (i₀ : ι) :
    Submodule.span ℝ (Set.range fun i : {i : ι // i ≠ i₀} ↦ p i.1 - p i₀) =
      vectorSpan ℝ (Set.range p) := by
  rw [vectorSpan_range_eq_span_range_vsub_right ℝ p i₀]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = i₀
    · subst hi
      simp only [vsub_self]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- The dimension of the vector span of `Set.range p` equals the rank of its centered
Schoenberg–Gram matrix at any basepoint `i₀ : ι`. -/
theorem finrank_vectorSpan_eq_rank_schoenbergGram {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ι → E) (i₀ : ι) :
    Module.finrank ℝ (vectorSpan ℝ (Set.range p)) =
      (schoenbergGram (fun i j ↦ ‖p i - p j‖ ^ 2) i₀).rank := by
  rw [schoenbergGram_eq_gram (D := fun i j ↦ ‖p i - p j‖ ^ 2) (fun _ _ ↦ rfl) i₀,
    Matrix.rank_gram_eq_finrank_span, span_sub_ne_eq_vectorSpan]

/-- In a finite-dimensional real inner product space `E`, the rank of the Schoenberg–Gram matrix
of `p : ι → E` is at most `Module.finrank ℝ E`. -/
theorem rank_schoenbergGram_le_finrank_of_points {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p : ι → E) (i₀ : ι) :
    (schoenbergGram (fun i j ↦ ‖p i - p j‖ ^ 2) i₀).rank ≤ Module.finrank ℝ E := by
  rw [← finrank_vectorSpan_eq_rank_schoenbergGram p i₀]
  exact Submodule.finrank_le _

/-- **Schoenberg Euclidean embedding theorem (1935).** A symmetric zero-diagonal matrix
`D : Matrix ι ι ℝ` is realized as the pairwise squared Euclidean distances of a configuration
`p : ι → EuclideanSpace ℝ (Fin d)` if and only if `schoenbergGram D i₀` is positive semidefinite
and has rank at most `d`. -/
theorem exists_euclidean_sq_dist_eq_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℝ) (hsymm : D.IsSymm) (hdiag : ∀ i, D i i = 0) (i₀ : ι) (d : ℕ) :
    (∃ p : ι → EuclideanSpace ℝ (Fin d), ∀ i j, ‖p i - p j‖ ^ 2 = D i j) ↔
      (schoenbergGram D i₀).PosSemidef ∧ (schoenbergGram D i₀).rank ≤ d := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩
    have hgram :
        schoenbergGram D i₀ = Matrix.gram ℝ (fun i : {i : ι // i ≠ i₀} ↦ p i.1 - p i₀) :=
      schoenbergGram_eq_gram hp i₀
    refine ⟨?_, ?_⟩
    · rw [hgram]
      exact Matrix.posSemidef_gram ℝ _
    · rw [hgram, Matrix.rank_gram_eq_finrank_span]
      exact (Submodule.finrank_le _).trans_eq (finrank_euclideanSpace_fin (𝕜 := ℝ))
  · rintro ⟨hpsd, hrank⟩
    rw [← Fintype.card_fin d] at hrank
    obtain ⟨A, hA⟩ :=
      Matrix.posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self.mp ⟨hpsd, hrank⟩
    let u : {i : ι // i ≠ i₀} → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ WithLp.toLp 2 (fun k : Fin d ↦ A k i)
    have hu_inner : ∀ i j : {i : ι // i ≠ i₀},
        ⟪u i, u j⟫_ℝ = (1 / 2 : ℝ) * (D i₀ i.1 + D i₀ j.1 - D i.1 j.1) := fun i j ↦ by
      have hij := congrFun (congrFun hA i) j
      rw [schoenbergGram_apply, Matrix.mul_apply] at hij
      have hdot : ⟪u i, u j⟫_ℝ = ∑ k : Fin d, Aᴴ i k * A k j := by
        simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Matrix.conjTranspose_apply]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hdot, ← hij]
    have hu_norm : ∀ i : {i : ι // i ≠ i₀}, ‖u i‖ ^ 2 = D i₀ i.1 := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, hu_inner i i, hdiag i.1]
      ring
    refine ⟨fun i ↦ if h : i = i₀ then 0 else u ⟨i, h⟩, fun i j ↦ ?_⟩
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · simp [hi, hj, hdiag i₀]
    · simp [hi, hj, hu_norm ⟨j, hj⟩]
    · simp [hi, hj, hu_norm ⟨i, hi⟩, hsymm.apply i i₀]
    · simp only [hi, ↓reduceDIte, hj]
      rw [norm_sub_sq_real, hu_norm ⟨i, hi⟩, hu_norm ⟨j, hj⟩, hu_inner ⟨i, hi⟩ ⟨j, hj⟩]
      ring

/-- Two configurations `p : ι → V` and `q : ι → W` are congruent if and only if their centered
Schoenberg–Gram matrices at a common basepoint `i₀ : ι` are equal. -/
theorem areFrameworkCongruent_iff_schoenbergGram_eq {ι V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {p : ι → V} {q : ι → W} (i₀ : ι) :
    AreFrameworkCongruent p q ↔
      schoenbergGram (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) i₀ =
        schoenbergGram (Matrix.of fun i j ↦ ‖q i - q j‖ ^ 2) i₀ := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i j
    have hij := areFrameworkCongruent_iff_norm_sub_sq_eq.mp h
    simp only [schoenbergGram_apply, Matrix.of_apply, hij i₀ i.1, hij i₀ j.1, hij i.1 j.1]
  · rw [areFrameworkCongruent_iff_norm_sub_sq_eq]
    rw [schoenbergGram_eq_gram (D := Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) (fun _ _ ↦ rfl) i₀,
      schoenbergGram_eq_gram (D := Matrix.of fun i j ↦ ‖q i - q j‖ ^ 2) (fun _ _ ↦ rfl) i₀] at h
    have hinner : ∀ i j : {i : ι // i ≠ i₀},
        ⟪p i.1 - p i₀, p j.1 - p i₀⟫_ℝ = ⟪q i.1 - q i₀, q j.1 - q i₀⟫_ℝ := fun i j ↦ by
      simpa [Matrix.gram_apply] using congrFun (congrFun h i) j
    have hnorm0 : ∀ i : {i : ι // i ≠ i₀}, ‖p i.1 - p i₀‖ ^ 2 = ‖q i.1 - q i₀‖ ^ 2 := fun i ↦ by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hinner i i]
    intro i j
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · simp [hi, hj]
    · rw [hi, norm_sub_rev (p i₀), norm_sub_rev (q i₀)]
      exact hnorm0 ⟨j, hj⟩
    · rw [hj]
      exact hnorm0 ⟨i, hi⟩
    · have hpij : ‖p i - p j‖ ^ 2 =
          ‖p i - p i₀‖ ^ 2 - 2 * ⟪p i - p i₀, p j - p i₀⟫_ℝ + ‖p j - p i₀‖ ^ 2 := by
        rw [← sub_sub_sub_cancel_right (p i) (p j) (p i₀), norm_sub_sq_real]
      have hqij : ‖q i - q j‖ ^ 2 =
          ‖q i - q i₀‖ ^ 2 - 2 * ⟪q i - q i₀, q j - q i₀⟫_ℝ + ‖q j - q i₀‖ ^ 2 := by
        rw [← sub_sub_sub_cancel_right (q i) (q j) (q i₀), norm_sub_sq_real]
      rw [hpij, hqij, hnorm0 ⟨i, hi⟩, hnorm0 ⟨j, hj⟩, hinner ⟨i, hi⟩ ⟨j, hj⟩]

/-- Any two realizations `p, q : ι → E` of the same squared-distance matrix in a
finite-dimensional real inner product space `E` are related by an ambient Euclidean affine
isometry `Φ : E ≃ᵃⁱ[ℝ] E`. -/
theorem exists_affineIsometryEquiv_of_sq_dist_eq {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Matrix ι ι ℝ} {p q : ι → E} (hp : ∀ i j, ‖p i - p j‖ ^ 2 = D i j)
    (hq : ∀ i j, ‖q i - q j‖ ^ 2 = D i j) :
    ∃ Φ : E ≃ᵃⁱ[ℝ] E, ∀ i, Φ (p i) = q i :=
  areFrameworkCongruent_iff_exists_affineIsometryEquiv.mp
    (areFrameworkCongruent_iff_norm_sub_sq_eq.mpr fun i j ↦ (hp i j).trans (hq i j).symm)

end SchoenbergEmbedding

/-! ### 4. Cayley–Menger Spherical Determinant Identities -/

section SphericalDet

private def optionUnitSumEquiv (ι : Type*) : Option ι ≃ Unit ⊕ ι where
  toFun
    | none => Sum.inl ()
    | some i => Sum.inr i
  invFun
    | Sum.inl () => none
    | Sum.inr i => some i
  left_inv x := by rcases x with _ | i <;> rfl
  right_inv x := by
    rcases x with u | i
    · exact (Subsingleton.elim u ()).symm ▸ rfl
    · rfl

/-- **Cayley–Menger spherical determinant identity.** If `p : ι → E` lies on the sphere of
squared radius `r` centered at `c : E`, then with `D i j = ‖p i - p j‖ ^ 2` and
`G = Matrix.gram ℝ (fun i ↦ p i - c)`, we have
`((-2 : ℝ) • G).det = D.det + 2 * r * (cayleyMengerMatrixOfDist D).det`. -/
theorem det_gram_sphere_eq {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (c : E) (r : ℝ) (hsph : ∀ i, ‖p i - c‖ ^ 2 = r) :
    ((-2 : ℝ) • Matrix.gram ℝ (fun i : ι ↦ p i - c)).det =
      (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2).det +
        2 * r * (cayleyMengerMatrixOfDist (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2)).det := by
  let D : Matrix ι ι ℝ := Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2
  let G : Matrix ι ι ℝ := Matrix.gram ℝ (fun i : ι ↦ p i - c)
  let CM : Matrix (Option ι) (Option ι) ℝ := cayleyMengerMatrixOfDist D
  let e : Unit ⊕ ι ≃ Option ι := (optionUnitSumEquiv ι).symm
  let e₀ : Option ι → ℝ := fun x ↦ match x with | none => 1 | some _ => 0
  let u : Option ι → ℝ := fun x ↦ match x with | none => 0 | some _ => 1
  let M₁ : Matrix (Option ι) (Option ι) ℝ := CM.updateRow none (e₀ + (2 * r) • u)
  let M₀ : Matrix (Option ι) (Option ι) ℝ := CM.updateRow none e₀
  have hCMu : CM.updateRow none u = CM := by
    ext a b
    rcases a with _ | i <;> rcases b with _ | j <;> simp [CM, u]
  have hM₁_det : M₁.det = M₀.det + 2 * r * CM.det := by
    rw [show M₁ = CM.updateRow none (e₀ + (2 * r) • u) from rfl, Matrix.det_updateRow_add,
      Matrix.det_updateRow_smul, hCMu]
  have hM₀_det : M₀.det = D.det := by
    have hsub : M₀.submatrix e e =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 (Matrix.of fun _ _ ↦ 1) D := by
      ext x y
      rcases x with a | i <;> rcases y with b | j
      · simp [M₀, e, optionUnitSumEquiv, e₀]
      · simp [M₀, e, optionUnitSumEquiv, e₀]
      · simp [M₀, CM, e, optionUnitSumEquiv]
      · simp [M₀, CM, e, optionUnitSumEquiv]
    rw [← Matrix.det_submatrix_equiv_self e M₀, hsub, Matrix.det_fromBlocks_one₁₁,
      Matrix.mul_zero, sub_zero]
  have hM₁_gram : M₁.det = ((-2 : ℝ) • G).det := by
    have hsub : M₁.submatrix e e =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ 2 * r)
          (Matrix.of fun _ _ ↦ 1) D := by
      ext x y
      rcases x with a | i <;> rcases y with b | j
      · simp [M₁, e, optionUnitSumEquiv, e₀, u]
      · simp [M₁, e, optionUnitSumEquiv, e₀, u]
      · simp [M₁, CM, e, optionUnitSumEquiv]
      · simp [M₁, CM, e, optionUnitSumEquiv]
    have hschur : D - (Matrix.of fun (_ : ι) (_ : Unit) ↦ (1 : ℝ)) *
        (Matrix.of fun (_ : Unit) (_ : ι) ↦ 2 * r) = (-2 : ℝ) • G := by
      ext i j
      have hGij : D i j - 2 * r = (-2 : ℝ) * ⟪p i - c, p j - c⟫_ℝ := by
        have h1 : ‖(p i - c) - (p j - c)‖ ^ 2 = D i j := by
          simp [D, sub_sub_sub_cancel_right]
        rw [norm_sub_sq_real (p i - c) (p j - c), hsph i, hsph j] at h1
        linarith
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply,
        one_mul, Matrix.smul_apply, smul_eq_mul]
      exact hGij
    rw [← Matrix.det_submatrix_equiv_self e M₁, hsub, Matrix.det_fromBlocks_one₁₁, hschur]
  rw [← hM₁_gram, hM₁_det, hM₀_det]

private lemma det_eq_zero_of_rank_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (h : M.rank < Fintype.card ι) : M.det = 0 := by
  by_contra hne
  have hli : LinearIndependent ℝ M.col := Matrix.linearIndependent_cols_of_det_ne_zero hne
  have hrank : M.rank = Fintype.card ι := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli]
  omega

/-- If `p : ι → E` lies on a sphere of squared radius `r` centered at `c : E` and the centered
rays `p i - c` span a subspace of dimension strictly less than `Fintype.card ι`, then
`D.det + 2 * r * (cayleyMengerMatrixOfDist D).det = 0`. -/
theorem det_dist_add_two_mul_sq_radius_mul_det_cayleyMenger_eq_zero {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (c : E) (r : ℝ) (hsph : ∀ i, ‖p i - c‖ ^ 2 = r)
    (hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : ι ↦ p i - c)) <
      Fintype.card ι) :
    (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2).det +
      2 * r * (cayleyMengerMatrixOfDist (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2)).det = 0 := by
  let G : Matrix ι ι ℝ := Matrix.gram ℝ (fun i : ι ↦ p i - c)
  have hrank : G.rank < Fintype.card ι := by
    simpa [G, Matrix.rank_gram_eq_finrank_span] using hdim
  have hdetG : G.det = 0 := det_eq_zero_of_rank_lt hrank
  rw [← det_gram_sphere_eq p c r hsph, Matrix.det_smul, hdetG, mul_zero]

/-- If `p : ι → E` lies on a sphere of squared radius `r` centered at
`c ∈ affineSpan ℝ (Set.range p)` with `Module.finrank ℝ (vectorSpan ℝ (Set.range p)) <
Fintype.card ι`, then `D.det + 2 * r * (cayleyMengerMatrixOfDist D).det = 0`. -/
theorem det_dist_add_sq_radius_cayleyMenger_eq_zero_of_mem_affineSpan
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (c : E) (r : ℝ) (hsph : ∀ i, ‖p i - c‖ ^ 2 = r)
    (hc : c ∈ affineSpan ℝ (Set.range p))
    (hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) < Fintype.card ι) :
    (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2).det +
      2 * r * (cayleyMengerMatrixOfDist (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2)).det = 0 := by
  have hcard_pos : 0 < Fintype.card ι := lt_of_le_of_lt (Nat.zero_le _) hdim
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard_pos
  have _ : Module.Finite ℝ (vectorSpan ℝ (Set.range p)) := by
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ p i₀]
    exact Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hle : Submodule.span ℝ (Set.range fun i : ι ↦ p i - c) ≤ vectorSpan ℝ (Set.range p) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [← vsub_eq_sub, ← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨i, rfl⟩) hc
  exact det_dist_add_two_mul_sq_radius_mul_det_cayleyMenger_eq_zero p c r hsph
    (lt_of_le_of_lt (Submodule.finrank_mono hle) hdim)

/-- If `p : ι → E` lies on any sphere of squared radius `r` centered at `c : E` and
`Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 < Fintype.card ι`, then
`D.det + 2 * r * (cayleyMengerMatrixOfDist D).det = 0`. -/
theorem det_dist_add_sq_radius_cayleyMenger_eq_zero_of_finrank_lt
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (c : E) (r : ℝ) (hsph : ∀ i, ‖p i - c‖ ^ 2 = r)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 < Fintype.card ι) :
    (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2).det +
      2 * r * (cayleyMengerMatrixOfDist (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2)).det = 0 := by
  have hcard_pos : 0 < Fintype.card ι := lt_of_le_of_lt (Nat.zero_le _) hdim
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard_pos
  let W : Submodule ℝ E := vectorSpan ℝ (Set.range p)
  let L : Submodule ℝ E := Submodule.span ℝ {p i₀ - c}
  have _ : FiniteDimensional ℝ W := by
    rw [show W = vectorSpan ℝ (Set.range p) from rfl,
      vectorSpan_range_eq_span_range_vsub_right ℝ p i₀]
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have _ : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  have hle : Submodule.span ℝ (Set.range fun i : ι ↦ p i - c) ≤ W ⊔ L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    have hpi : p i - p i₀ ∈ W := vsub_mem_vectorSpan ℝ ⟨i, rfl⟩ ⟨i₀, rfl⟩
    have hpc : p i₀ - c ∈ L := Submodule.subset_span (Set.mem_singleton _)
    rw [show p i - c = (p i - p i₀) + (p i₀ - c) by abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hpi) (Submodule.mem_sup_right hpc)
  have hsup_le : Module.finrank ℝ (W ⊔ L : Submodule ℝ E) ≤
      Module.finrank ℝ W + Module.finrank ℝ L := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W L
    omega
  have hL_le : Module.finrank ℝ L ≤ 1 := by
    simpa using finrank_span_le_card ({p i₀ - c} : Set E)
  have hsub_lt : Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : ι ↦ p i - c)) <
      Fintype.card ι :=
    lt_of_le_of_lt
      ((Submodule.finrank_mono hle).trans (hsup_le.trans (Nat.add_le_add_left hL_le _))) hdim
  exact det_dist_add_two_mul_sq_radius_mul_det_cayleyMenger_eq_zero p c r hsph hsub_lt

/-- Any cospherical configuration `p : ι → E` with
`Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 < Fintype.card ι` has vanishing
squared-distance determinant `(Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2).det = 0`. -/
theorem det_dist_eq_zero_of_isSpherical_of_finrank_add_one_lt {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (hsph : (Set.range p).IsSpherical)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) + 1 < Fintype.card ι) :
    (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2).det = 0 := by
  obtain ⟨c, r, hc⟩ := hsph
  have hsph_i : ∀ i, ‖p i - c‖ ^ 2 = r := fun i ↦ hc (p i) ⟨i, rfl⟩
  have hcm0 : (cayleyMengerMatrixOfDist (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2)).det = 0 := by
    have hcard_pos : 0 < Fintype.card ι := lt_of_le_of_lt (Nat.zero_le _) hdim
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard_pos
    have hrank : (schoenbergGram (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) i₀).rank <
        Fintype.card {i : ι // i ≠ i₀} := by
      have hcard_sub : Fintype.card {i : ι // i ≠ i₀} = Fintype.card ι - 1 := by
        have h : Fintype.card (Fin 2 ⊕ {i : ι // i ≠ i₀}) =
            Fintype.card (Fin 2) + Fintype.card {i : ι // i ≠ i₀} := Fintype.card_sum
        rw [Fintype.card_congr (optionBoundaryEquiv i₀),
          Fintype.card_option, Fintype.card_fin] at h
        omega
      have hrank_eq : Module.finrank ℝ (vectorSpan ℝ (Set.range p)) =
          (schoenbergGram (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) i₀).rank :=
        finrank_vectorSpan_eq_rank_schoenbergGram p i₀
      rw [← hrank_eq]
      omega
    have hdet_sg : (schoenbergGram (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) i₀).det = 0 :=
      det_eq_zero_of_rank_lt hrank
    rw [det_cayleyMengerMatrixOfDist_eq_det_schoenbergGram _
      (Matrix.ext fun i j ↦ by simp [Matrix.transpose_apply, norm_sub_rev])
      (fun i ↦ by simp) i₀, hdet_sg, mul_zero]
  have hid := det_dist_add_sq_radius_cayleyMenger_eq_zero_of_finrank_lt p c r hsph_i hdim
  rw [hcm0, mul_zero, add_zero] at hid
  exact hid

end SphericalDet

/-! ### 5. Algebraic Sphericity Criterion via `schoenbergGram` -/

section Sphericity

/-- If `α : {i : ι // i ≠ i₀} → ℝ` solves
`(2 : ℝ) • (schoenbergGram D i₀ *ᵥ α) = fun i ↦ D i₀ i.1`, then the affine combination
`c := p i₀ + ∑ j : {j : ι // j ≠ i₀}, α j • (p j.1 - p i₀)` lies in `affineSpan ℝ (Set.range p)`
and witnesses sphericity of `Set.range p` with squared radius
`α ⬝ᵥ (schoenbergGram D i₀ *ᵥ α)`. -/
theorem isSphericalInAffineSpan_of_schoenbergGram_mulVec {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (i₀ : ι) (α : {i : ι // i ≠ i₀} → ℝ)
    (hα : (2 : ℝ) • (schoenbergGram (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) i₀ *ᵥ α) =
      fun i ↦ ‖p i₀ - p i.1‖ ^ 2) :
    (Set.range p).IsSphericalInAffineSpan
      (p i₀ + ∑ j : {j : ι // j ≠ i₀}, α j • (p j.1 - p i₀))
      (α ⬝ᵥ (schoenbergGram (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) i₀ *ᵥ α)) := by
  let v : {i : ι // i ≠ i₀} → E := fun i ↦ p i.1 - p i₀
  let w : E := ∑ j : {j : ι // j ≠ i₀}, α j • v j
  let c : E := p i₀ + w
  have hc_mem : c ∈ affineSpan ℝ (Set.range p) := by
    have hw_mem : w ∈ (affineSpan ℝ (Set.range p)).direction := by
      rw [direction_affineSpan]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ ⟨j.1, rfl⟩ ⟨i₀, rfl⟩)
    simpa [c, vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction hw_mem (subset_affineSpan ℝ _ ⟨i₀, rfl⟩)
  have hgram : schoenbergGram (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) i₀ = Matrix.gram ℝ v :=
    schoenbergGram_eq_gram (D := Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) (fun _ _ ↦ rfl) i₀
  have hw_norm : ‖w‖ ^ 2 =
      α ⬝ᵥ (schoenbergGram (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) i₀ *ᵥ α) := by
    rw [hgram, ← real_inner_self_eq_norm_sq]
    simpa [w, star_trivial] using (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) v α α).symm
  have hinner : ∀ i : {i : ι // i ≠ i₀}, 2 * ⟪v i, w⟫_ℝ = ‖p i₀ - p i.1‖ ^ 2 := fun i ↦ by
    have hi := congrFun hα i
    rw [Pi.smul_apply, smul_eq_mul, hgram, Matrix.mulVec, dotProduct] at hi
    have hsum : ∑ j : {j : ι // j ≠ i₀}, Matrix.gram ℝ v i j * α j = ⟪v i, w⟫_ℝ := by
      simp only [w, inner_sum, inner_smul_right, Matrix.gram_apply, mul_comm]
    rwa [hsum] at hi
  refine ⟨hc_mem, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k = i₀
  · rw [hk, show p i₀ - (p i₀ + ∑ j : {j : ι // j ≠ i₀}, α j • (p j.1 - p i₀)) = -w by
        dsimp [w, v]; abel, norm_neg, hw_norm]
  · rw [show p k - (p i₀ + ∑ j : {j : ι // j ≠ i₀}, α j • (p j.1 - p i₀)) = v ⟨k, hk⟩ - w by
        dsimp [w, v]; abel,
      norm_sub_sq_real, norm_sub_rev (p k) (p i₀), hinner ⟨k, hk⟩, hw_norm]
    ring

/-- **Algebraic sphericity characterization.** A nonempty indexed point family `p : ι → E`
(with basepoint `i₀ : ι`) lies on a sphere in `E` if and only if the linear system
`(2 : ℝ) • (schoenbergGram D i₀ *ᵥ α) = (D i₀ ·)` admits a solution
`α : {i : ι // i ≠ i₀} → ℝ`. -/
theorem isSpherical_range_iff_exists_schoenbergGram_mulVec {ι E : Type*}
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ι → E) (i₀ : ι) :
    (Set.range p).IsSpherical ↔
      ∃ α : {i : ι // i ≠ i₀} → ℝ,
        (2 : ℝ) • (schoenbergGram (Matrix.of fun i j ↦ ‖p i - p j‖ ^ 2) i₀ *ᵥ α) =
          fun i ↦ ‖p i₀ - p i.1‖ ^ 2 := by
  refine ⟨?_, fun ⟨α, hα⟩ ↦
    ⟨_, _, (isSphericalInAffineSpan_of_schoenbergGram_mulVec p i₀ α hα).2⟩⟩
  rintro ⟨c, t, ht⟩
  let κ := {i : ι // i ≠ i₀}
  let n := Fintype.card κ
  let e : κ ≃ Fin n := Fintype.equivFin κ
  let v : κ → E := fun i ↦ p i.1 - p i₀
  let tv : Fin n → E := fun j ↦ v (e.symm j)
  obtain ⟨L, d, hldlt⟩ :=
    (Matrix.posSemidef_iff_exists_isSemidefLDLT (Matrix.gram ℝ tv)).mp
      (Matrix.posSemidef_gram ℝ tv)
  let p₀ : Fin n → ℝ :=
    (fun j : Fin n ↦ ⟪c - p i₀, tv j⟫_ℝ) ᵥ* Matrix.ldltProjMatrix L d
  have hp₀ : Matrix.gram ℝ tv *ᵥ p₀ = fun j ↦ ⟪c - p i₀, tv j⟫_ℝ :=
    hldlt.gram_mulVec_vecMul_ldltProjMatrix (c - p i₀)
  refine ⟨fun i ↦ p₀ (e i), ?_⟩
  ext i
  have hgram : schoenbergGram (Matrix.of fun a b ↦ ‖p a - p b‖ ^ 2) i₀ = Matrix.gram ℝ v :=
    schoenbergGram_eq_gram (D := Matrix.of fun a b ↦ ‖p a - p b‖ ^ 2) (fun _ _ ↦ rfl) i₀
  have hmul : (schoenbergGram (Matrix.of fun a b ↦ ‖p a - p b‖ ^ 2) i₀ *ᵥ
      fun k ↦ p₀ (e k)) i = ⟪c - p i₀, v i⟫_ℝ := by
    rw [hgram, Matrix.mulVec, dotProduct]
    have hreidx : ∑ k : κ, Matrix.gram ℝ v i k * p₀ (e k) =
        ∑ j : Fin n, Matrix.gram ℝ tv (e i) j * p₀ j := by
      refine Fintype.sum_equiv e _ _ fun k ↦ ?_
      simp [tv, Matrix.gram_apply]
    rw [hreidx]
    simpa [Matrix.mulVec, dotProduct, tv] using congrFun hp₀ (e i)
  have hdist : 2 * ⟪c - p i₀, v i⟫_ℝ = ‖p i₀ - p i.1‖ ^ 2 := by
    have h1 : ‖(p i.1 - c) - (p i₀ - c)‖ ^ 2 = ‖p i₀ - p i.1‖ ^ 2 := by
      rw [sub_sub_sub_cancel_right, norm_sub_rev]
    rw [norm_sub_sq_real (p i.1 - c) (p i₀ - c), ht (p i.1) ⟨i.1, rfl⟩,
      ht (p i₀) ⟨i₀, rfl⟩] at h1
    have h2 : ⟪c - p i₀, v i⟫_ℝ = t - ⟪p i.1 - c, p i₀ - c⟫_ℝ := by
      rw [show c - p i₀ = -(p i₀ - c) by abel,
        show v i = (p i.1 - c) - (p i₀ - c) by dsimp [v]; abel,
        inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq, ht (p i₀) ⟨i₀, rfl⟩,
        real_inner_comm (p i₀ - c) (p i.1 - c)]
      ring
    linarith
  simpa [Pi.smul_apply, smul_eq_mul, hmul] using hdist

end Sphericity

/-! ### 6. Positive and Negative Witnesses on `Fin 3` -/

section Witnesses

/-- Unit equilateral triangle squared-distance matrix on `Fin 3` (`0` on the diagonal and `1`
off the diagonal). -/
def equilateralSqDistThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Definitional unfolding of `EuclideanGeometry.equilateralSqDistThree`. -/
theorem equilateralSqDistThree_def :
    equilateralSqDistThree = Matrix.of fun i j : Fin 3 ↦ if i = j then (0 : ℝ) else 1 := by rfl

@[simp, grind =]
theorem equilateralSqDistThree_apply (i j : Fin 3) :
    equilateralSqDistThree i j = if i = j then 0 else 1 := by rfl

/-- `equilateralSqDistThree` is symmetric. -/
theorem isSymm_equilateralSqDistThree : equilateralSqDistThree.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Diagonal entries of `equilateralSqDistThree` vanish. -/
theorem equilateralSqDistThree_diag (i : Fin 3) : equilateralSqDistThree i i = 0 := by simp

private def subtypeFinThreeNeZeroEquivFinTwo : {i : Fin 3 // i ≠ 0} ≃ Fin 2 where
  toFun i := if i.1 = 1 then 0 else 1
  invFun a := if a = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  left_inv i := by
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact (hi rfl).elim
    · simp
    · simp
  right_inv a := by fin_cases a <;> simp

/-- The Cayley–Menger determinant of the unit equilateral triangle equals `-3`. -/
theorem det_cayleyMengerMatrixOfDist_equilateralSqDistThree :
    (cayleyMengerMatrixOfDist equilateralSqDistThree).det = -3 := by
  rw [det_cayleyMengerMatrixOfDist_eq_det_schoenbergGram equilateralSqDistThree
    isSymm_equilateralSqDistThree equilateralSqDistThree_diag 0]
  have hsub : (schoenbergGram equilateralSqDistThree 0).submatrix
      subtypeFinThreeNeZeroEquivFinTwo.symm subtypeFinThreeNeZeroEquivFinTwo.symm =
      Matrix.of fun a b : Fin 2 ↦ if a = b then (1 : ℝ) else 1 / 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [subtypeFinThreeNeZeroEquivFinTwo, schoenbergGram_apply] <;> norm_num
  have hdet_sg : (schoenbergGram equilateralSqDistThree 0).det = 3 / 4 := by
    rw [← Matrix.det_submatrix_equiv_self subtypeFinThreeNeZeroEquivFinTwo.symm, hsub,
      Matrix.det_fin_two]
    norm_num
  rw [Fintype.card_fin, hdet_sg]
  norm_num

/-- The unit equilateral triangle `equilateralSqDistThree` is realizable in `ℝ²`. -/
theorem exists_euclidean_sq_dist_eq_equilateralSqDistThree_two :
    ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 2),
      ∀ i j, ‖p i - p j‖ ^ 2 = equilateralSqDistThree i j := by
  rw [exists_euclidean_sq_dist_eq_iff equilateralSqDistThree isSymm_equilateralSqDistThree
    equilateralSqDistThree_diag 0 2]
  have hpsd : (schoenbergGram equilateralSqDistThree 0).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      exact isSymm_schoenbergGram isSymm_equilateralSqDistThree 0
    · let a : ℝ := x ⟨1, by decide⟩
      let b : ℝ := x ⟨2, by decide⟩
      have hquad : star x ⬝ᵥ (schoenbergGram equilateralSqDistThree 0 *ᵥ x) =
          (a + b / 2) ^ 2 + (3 / 4 : ℝ) * b ^ 2 := by
        have hsum : ∀ f : {i : Fin 3 // i ≠ 0} → ℝ,
            ∑ i : {i : Fin 3 // i ≠ 0}, f i = f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := fun f ↦ by
          rw [Fintype.sum_equiv subtypeFinThreeNeZeroEquivFinTwo f
            (fun k ↦ f (subtypeFinThreeNeZeroEquivFinTwo.symm k)) (fun i ↦ by simp),
            Fin.sum_univ_two]
          simp [subtypeFinThreeNeZeroEquivFinTwo]
        simp only [dotProduct, Matrix.mulVec, star_trivial, hsum, schoenbergGram_apply,
          equilateralSqDistThree_apply]
        norm_num [a, b]
        ring
      rw [hquad]
      positivity
  have hcard : Fintype.card {i : Fin 3 // i ≠ 0} = 2 := by
    rw [Fintype.card_congr subtypeFinThreeNeZeroEquivFinTwo, Fintype.card_fin]
  refine ⟨hpsd, (Matrix.rank_le_card_width _).trans_eq hcard⟩

/-- The unit equilateral triangle `equilateralSqDistThree` is not realizable in `ℝ¹`. -/
theorem not_exists_euclidean_sq_dist_eq_equilateralSqDistThree_one :
    ¬ ∃ p : Fin 3 → EuclideanSpace ℝ (Fin 1),
      ∀ i j, ‖p i - p j‖ ^ 2 = equilateralSqDistThree i j := by
  rw [exists_euclidean_sq_dist_eq_iff equilateralSqDistThree isSymm_equilateralSqDistThree
    equilateralSqDistThree_diag 0 1]
  rintro ⟨_, hrank⟩
  have hsub : (schoenbergGram equilateralSqDistThree 0).submatrix
      subtypeFinThreeNeZeroEquivFinTwo.symm subtypeFinThreeNeZeroEquivFinTwo.symm =
      Matrix.of fun a b : Fin 2 ↦ if a = b then (1 : ℝ) else 1 / 2 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [subtypeFinThreeNeZeroEquivFinTwo, schoenbergGram_apply] <;> norm_num
  have hdet_sg : (schoenbergGram equilateralSqDistThree 0).det = 3 / 4 := by
    rw [← Matrix.det_submatrix_equiv_self subtypeFinThreeNeZeroEquivFinTwo.symm, hsub,
      Matrix.det_fin_two]
    norm_num
  have hunit : IsUnit (schoenbergGram equilateralSqDistThree 0) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [hdet_sg]; exact isUnit_iff_ne_zero.mpr (by norm_num))
  have hrank_eq : (schoenbergGram equilateralSqDistThree 0).rank = 2 := by
    rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_congr subtypeFinThreeNeZeroEquivFinTwo,
      Fintype.card_fin]
  omega

/-- A `3 × 3` symmetric zero-diagonal matrix with squared side lengths `1, 1, 5`, violating the
triangle inequality since `√5 > 1 + 1`. -/
def triangleViolatingSqDistThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 5 else 1

/-- Definitional unfolding of `EuclideanGeometry.triangleViolatingSqDistThree`. -/
theorem triangleViolatingSqDistThree_def :
    triangleViolatingSqDistThree =
      Matrix.of fun i j : Fin 3 ↦
        if i = j then 0 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 5 else 1 := by rfl

@[simp, grind =]
theorem triangleViolatingSqDistThree_apply (i j : Fin 3) :
    triangleViolatingSqDistThree i j =
      if i = j then 0 else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 5 else 1 := by rfl

/-- `triangleViolatingSqDistThree` is symmetric. -/
theorem isSymm_triangleViolatingSqDistThree : triangleViolatingSqDistThree.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Diagonal entries of `triangleViolatingSqDistThree` vanish. -/
theorem triangleViolatingSqDistThree_diag (i : Fin 3) :
    triangleViolatingSqDistThree i i = 0 := by simp

/-- The Schoenberg–Gram matrix of `triangleViolatingSqDistThree` at basepoint `0` fails to be
positive semidefinite. -/
theorem not_posSemidef_schoenbergGram_triangleViolatingSqDistThree :
    ¬ (schoenbergGram triangleViolatingSqDistThree 0).PosSemidef := by
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg (fun _ : {i : Fin 3 // i ≠ 0} ↦ (1 : ℝ))
  have hsum : ∀ f : {i : Fin 3 // i ≠ 0} → ℝ,
      ∑ i : {i : Fin 3 // i ≠ 0}, f i = f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := fun f ↦ by
    rw [Fintype.sum_equiv subtypeFinThreeNeZeroEquivFinTwo f
      (fun k ↦ f (subtypeFinThreeNeZeroEquivFinTwo.symm k)) (fun i ↦ by simp),
      Fin.sum_univ_two]
    simp [subtypeFinThreeNeZeroEquivFinTwo]
  simp only [dotProduct, Matrix.mulVec, star_trivial, hsum, schoenbergGram_apply,
    triangleViolatingSqDistThree_apply] at hnn
  norm_num at hnn

/-- `triangleViolatingSqDistThree` cannot be realized in any real inner product space `E`. -/
theorem not_exists_sq_dist_eq_triangleViolatingSqDistThree {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ¬ ∃ p : Fin 3 → E, ∀ i j, ‖p i - p j‖ ^ 2 = triangleViolatingSqDistThree i j := by
  rintro ⟨p, hp⟩
  apply not_posSemidef_schoenbergGram_triangleViolatingSqDistThree
  rw [schoenbergGram_eq_gram hp 0]
  exact Matrix.posSemidef_gram ℝ _

/-- `triangleViolatingSqDistThree` cannot be realized in `EuclideanSpace ℝ (Fin d)` for any
dimension `d : ℕ`. -/
theorem not_exists_euclidean_sq_dist_eq_triangleViolatingSqDistThree (d : ℕ) :
    ¬ ∃ p : Fin 3 → EuclideanSpace ℝ (Fin d),
      ∀ i j, ‖p i - p j‖ ^ 2 = triangleViolatingSqDistThree i j :=
  not_exists_sq_dist_eq_triangleViolatingSqDistThree

end Witnesses

end EuclideanGeometry
