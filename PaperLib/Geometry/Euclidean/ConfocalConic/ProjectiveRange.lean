module

public import PaperLib.Geometry.Euclidean.ProjectiveConic

/-!
# Projective Dual Conic Ranges, Chasles--Poncelet Theorem, and Confocal Specialization

Projective dual conic pencil theory on `Fin 3 → K` extending
`PaperLib.Geometry.Euclidean.ProjectiveConic`, proving the projective Chasles--Poncelet range
theorem and its Euclidean confocal conic specialization over `ℝ` under standard Lean axioms.

## Main definitions

* `PaperLib.EuclideanGeometry.dualPencilPair`: matrix $A B^\top + B A^\top$ of a line-pencil pair.
* `PaperLib.EuclideanGeometry.rankOneConic`: rank-at-most-one matrix $R R^\top$ (double pencil).

## Main results

* **Dual pencils & Plücker**: `PaperLib.EuclideanGeometry.dualPencilPair_isSymm`,
  `PaperLib.EuclideanGeometry.dualPencilPair_symm_pts`,
  `PaperLib.EuclideanGeometry.isOnConic_dualPencilPair_iff`,
  `PaperLib.EuclideanGeometry.isOnConic_rankOneConic_iff`,
  `PaperLib.EuclideanGeometry.plucker_dualPencilPair`.
* **Decomposition**: `PaperLib.EuclideanGeometry.dual_decomposition_nonvanishing`,
  `PaperLib.EuclideanGeometry.dual_decomposition_identity`,
  `PaperLib.EuclideanGeometry.det_smul_dualPencilPair_add_smul_rankOneConic`,
  `PaperLib.EuclideanGeometry.adjugate_smul_dualPencilPair_add_smul_rankOneConic`,
  `PaperLib.EuclideanGeometry.converse_dual_pencil_regular`,
  `PaperLib.EuclideanGeometry.converse_dual_pencil_collinear`.
* **Chasles--Poncelet**: `PaperLib.EuclideanGeometry.dualConic_eq_dualPencilPair_comb`,
  `PaperLib.EuclideanGeometry.chasles_dual_net_quadrilateral`,
  `PaperLib.EuclideanGeometry.tangent_limit_dualPencilPair_identity`,
  `PaperLib.EuclideanGeometry.chasles_dual_net_tangent_limit`.
* **Confocal**: `PaperLib.EuclideanGeometry.confocalDual_eq_add_smul`,
  `PaperLib.EuclideanGeometry.confocal_dual_pencil_classification`,
  `PaperLib.EuclideanGeometry.confocal_quadrilateral_opposite_pairs`,
  `PaperLib.EuclideanGeometry.confocal_quadrilateral_opposite_pairs_affine`,
  `PaperLib.EuclideanGeometry.confocal_tangent_limit_pair`,
  `PaperLib.EuclideanGeometry.confocal_tangent_limit_pair_affine`.

## References

* M. Berger, *Geometry I*, Springer, 1987, `doi:10.1007/978-3-540-93815-6`.
* V. Dragović, M. Radnović, *Poncelet Porisms and Beyond*, 2011, `doi:10.1007/978-3-0348-0015-0`.
* G. Glaeser, H. Stachel, B. Odehnal, *The Universe of Conics*, Springer, 2016,
  `doi:10.1007/978-3-662-45450-3`.
* P. Griffiths, J. Harris, "On Cayley's explicit solution to Poncelet's porism",
  *L'Enseignement Math.* 24 (1978), 31--40, `doi:10.5169/seals-49688`.
* A. Akopyan, A. Bobenko, "Incircular nets and confocal conics", *Trans. Amer. Math. Soc.*
  370(4) (2017), 2825--2854, `doi:10.1090/tran/7292`.
* I. Izmestiev, S. Tabachnikov, "Ivory's theorem revisited", *J. Integrable Syst.*
  2(1) (2017), `doi:10.1093/integr/xyx006`.
-/

public section

open Matrix EuclideanGeometry
open scoped Matrix

namespace PaperLib.EuclideanGeometry

section InternalHelpers

private lemma det_vec3_eq {K : Type*} [CommRing K] (u v w : Fin 3 → K) :
    Matrix.det ![u, v, w] =
      u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0) := by
  change (Matrix.of ![u, v, w]).det = _
  rw [det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring

private lemma dot_symm_mulVec' {K : Type*} [CommRing K] {M : Matrix (Fin 3) (Fin 3) K}
    (hM : M.IsSymm) (x y : Fin 3 → K) : dotProduct x (M.mulVec y) = dotProduct y (M.mulVec x) := by
  calc
    dotProduct x (M.mulVec y) = dotProduct (vecMul x Mᵀ) y := by rw [dotProduct_mulVec, hM.eq]
    _ = dotProduct y (M.mulVec x) := by rw [vecMul_transpose, dotProduct_comm]

private lemma cross_skew' {K : Type*} [CommRing K] (a b : Fin 3 → K) : -(a ⨯₃ b) = b ⨯₃ a := by
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

private lemma cross_dot_cross {K : Type*} [CommRing K] (u v x y : Fin 3 → K) :
    dotProduct (u ⨯₃ v) (x ⨯₃ y) =
      dotProduct u x * dotProduct v y - dotProduct u y * dotProduct v x := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val]; ring

private lemma double_cross_eq_det {K : Type*} [CommRing K] (a b c d : Fin 3 → K) :
    (a ⨯₃ b) ⨯₃ (c ⨯₃ d) = Matrix.det ![a, b, d] • c - Matrix.det ![a, b, c] • d := by
  ext i; fin_cases i <;> simp [cross_apply, det_vec3_eq] <;> ring

private lemma cross_double_eq_det {K : Type*} [CommRing K] (a b c : Fin 3 → K) :
    (a ⨯₃ b) ⨯₃ (a ⨯₃ c) = Matrix.det ![a, b, c] • a := by
  rw [double_cross_eq_det, show Matrix.det ![a, b, a] = 0 from by rw [det_vec3_eq]; ring,
    zero_smul, sub_zero]

private lemma det_vec3_cramer {K : Type*} [CommRing K] (t₁ t₂ t₃ t₄ : Fin 3 → K) :
    Matrix.det ![t₂, t₃, t₄] • t₁ - Matrix.det ![t₁, t₃, t₄] • t₂ +
      Matrix.det ![t₁, t₂, t₄] • t₃ = Matrix.det ![t₁, t₂, t₃] • t₄ := by
  ext i; fin_cases i <;> simp [det_vec3_eq] <;> ring

private lemma dot_cross_eq_det {K : Type*} [CommRing K] (a b c : Fin 3 → K) :
    dotProduct a (b ⨯₃ c) = Matrix.det ![a, b, c] := triple_product_eq_det a b c

private lemma cross_dot_eq_det {K : Type*} [CommRing K] (a b c : Fin 3 → K) :
    dotProduct (a ⨯₃ b) c = Matrix.det ![a, b, c] := by
  rw [dotProduct_comm, triple_product_permutation, triple_product_eq_det]

private lemma cross_triple_bac_cab {K : Type*} [CommRing K] (a b c : Fin 3 → K) :
    (a ⨯₃ b) ⨯₃ c = dotProduct a c • b - dotProduct b c • a := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma col_mulVec_basis {K : Type*} [CommRing K] (a b c : Fin 3 → K) :
    let P : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![a, b, c])ᵀ
    P.mulVec ![1, 0, 0] = a ∧ P.mulVec ![0, 1, 0] = b ∧ P.mulVec ![0, 0, 1] = c := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma conj_basis_entry {K : Type*} [CommRing K] (C_d : Matrix (Fin 3) (Fin 3) K)
    (a b c : Fin 3 → K) (i j : Fin 3) :
    (((Matrix.of ![a, b, c])ᵀ)ᵀ * C_d * (Matrix.of ![a, b, c])ᵀ) i j =
      dotProduct (![a, b, c] i) (C_d.mulVec (![a, b, c] j)) := by
  change ((Matrix.of ![a, b, c] * C_d) * (Matrix.of ![a, b, c])ᵀ) i j = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, mulVec, dotProduct,
    Fin.sum_univ_three]
  ring

private lemma basis_transpose_mulVec_cross {K : Type*} [CommRing K] (a b c u v : Fin 3 → K) :
    ((Matrix.of ![a, b, c])ᵀ)ᵀ.mulVec (u ⨯₃ v) =
      ![Matrix.det ![a, u, v], Matrix.det ![b, u, v], Matrix.det ![c, u, v]] := by
  ext i; fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, cross_apply, det_vec3_eq] <;> ring

private lemma det_conj_eq_zero_iff {K : Type*} [Field K] {M P : Matrix (Fin 3) (Fin 3) K}
    (hP : P.det ≠ 0) : Pᵀ * M * P = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP)
    have hinvT : (P⁻¹)ᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hinv, Matrix.transpose_one]
    calc
      M = ((P⁻¹)ᵀ * Pᵀ) * M * (P * P⁻¹) := by rw [hinvT, hinv, Matrix.one_mul, Matrix.mul_one]
      _ = (P⁻¹)ᵀ * (Pᵀ * M * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]
  · intro h; rw [h, Matrix.mul_zero, Matrix.zero_mul]

private lemma mulVec_eq_zero_of_det_ne_zero' {K : Type*} [Field K] {A : Matrix (Fin 3) (Fin 3) K}
    (hA : A.det ≠ 0) {v : Fin 3 → K} (hv : A.mulVec v = 0) : v = 0 := by
  have h := congrArg A⁻¹.mulVec hv
  rwa [mulVec_mulVec, nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), one_mulVec, mulVec_zero] at h

private lemma vec_eq_smul_of_cross_eq_zero {K : Type*} [Field K] {u v : Fin 3 → K} (hu : u ≠ 0)
    (huv : v ⨯₃ u = 0) : ∃ c : K, v = c • u := by
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  refine ⟨v i / u i, ?_⟩
  have h0 := congrFun huv 0; have h1 := congrFun huv 1; have h2 := congrFun huv 2
  simp only [cross_apply, Pi.zero_apply, Matrix.cons_val] at h0 h1 h2
  ext j; fin_cases i <;> fin_cases j <;>
    simp only [Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] at hi ⊢ <;> field_simp <;>
    first | linear_combination -h2 | linear_combination h1 | linear_combination h2 |
      linear_combination -h0 | linear_combination -h1 | linear_combination h0

private lemma exists_ne_zero_smul_eq_cross {K : Type*} [Field K] {p l₁ l₂ : Fin 3 → K}
    (hp : p ≠ 0) (hc : l₁ ⨯₃ l₂ ≠ 0) (h₁ : dotProduct l₁ p = 0) (h₂ : dotProduct l₂ p = 0) :
    ∃ c : K, c ≠ 0 ∧ l₁ ⨯₃ l₂ = c • p := by
  have hcross : (l₁ ⨯₃ l₂) ⨯₃ p = 0 := by
    rw [cross_triple_bac_cab, h₁, h₂, zero_smul, zero_smul, sub_zero]
  obtain ⟨c, hc_eq⟩ := vec_eq_smul_of_cross_eq_zero hp hcross
  exact ⟨c, fun h0 ↦ hc (by rw [hc_eq, h0, zero_smul]), hc_eq⟩

private lemma cross_quad_opp_ne_zero {K : Type*} [Field K] {a b c d : Fin 3 → K}
    (habc : Matrix.det ![a, b, c] ≠ 0) (hacd : Matrix.det ![a, c, d] ≠ 0) :
    (a ⨯₃ b) ⨯₃ (c ⨯₃ d) ≠ 0 := by
  intro h0
  have hdot : dotProduct (a ⨯₃ c) ((a ⨯₃ b) ⨯₃ (c ⨯₃ d)) =
      -(Matrix.det ![a, b, c] * Matrix.det ![a, c, d]) := by
    rw [double_cross_eq_det, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, cross_dot_eq_det, show Matrix.det ![a, c, c] = 0 from by rw [det_vec3_eq]; ring,
      mul_zero, zero_sub, cross_dot_eq_det]
  rw [h0, dotProduct_zero] at hdot
  exact mul_ne_zero habc hacd (neg_eq_zero.mp hdot.symm)

end InternalHelpers

section DualPencilPrimitives
variable {K : Type*} [CommRing K]

/-- Symmetric matrix $A B^\top + B A^\top$ of the dual pencil pair at points $A, B$. -/
def dualPencilPair (A B : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ A i * B j + B i * A j

theorem dualPencilPair_def (A B : Fin 3 → K) :
    dualPencilPair A B = Matrix.of fun i j ↦ A i * B j + B i * A j := by rfl

@[simp, grind =] theorem dualPencilPair_apply (A B : Fin 3 → K) (i j : Fin 3) :
    dualPencilPair A B i j = A i * B j + B i * A j := by rfl

/-- The degenerate dual pencil conic `dualPencilPair A B` is symmetric. -/
theorem dualPencilPair_isSymm (A B : Fin 3 → K) : (dualPencilPair A B).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, dualPencilPair_apply]; ring

/-- `dualPencilPair` is symmetric in its two base points $A$ and $B$. -/
theorem dualPencilPair_symm_pts (A B : Fin 3 → K) :
    dualPencilPair A B = dualPencilPair B A := by
  ext i j; simp only [dualPencilPair_apply, add_comm]

/-- Left homogeneity of `dualPencilPair` under scalar multiplication. -/
theorem dualPencilPair_smul_left (c : K) (A B : Fin 3 → K) :
    dualPencilPair (c • A) B = c • dualPencilPair A B := by
  ext i j; simp only [dualPencilPair_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Right homogeneity of `dualPencilPair` under scalar multiplication. -/
theorem dualPencilPair_smul_right (c : K) (A B : Fin 3 → K) :
    dualPencilPair A (c • B) = c • dualPencilPair A B := by
  rw [dualPencilPair_symm_pts, dualPencilPair_smul_left, dualPencilPair_symm_pts]

/-- Action of `dualPencilPair A B` on a vector $l$ as $(B \cdot l)\, A + (A \cdot l)\, B$. -/
theorem dualPencilPair_mulVec (A B l : Fin 3 → K) :
    (dualPencilPair A B).mulVec l = dotProduct B l • A + dotProduct A l • B := by
  ext i; simp only [mulVec, dotProduct, Fin.sum_univ_three, dualPencilPair_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]; ring

/-- Quadratic form of `dualPencilPair A B` on a line $l$: $2(l \cdot A)(l \cdot B)$. -/
theorem dotProduct_dualPencilPair_self (A B l : Fin 3 → K) :
    dotProduct l ((dualPencilPair A B).mulVec l) = 2 * (dotProduct l A * dotProduct l B) := by
  simp only [dualPencilPair_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm B l, dotProduct_comm A l]; ring

/-- Every degenerate dual pencil pair `dualPencilPair A B` has determinant zero. -/
theorem dualPencilPair_det (A B : Fin 3 → K) : (dualPencilPair A B).det = 0 := by
  rw [dualPencilPair_def, det_fin_three]; simp only [Matrix.of_apply]; ring

/-- Linear congruence transformation for `dualPencilPair`: $Q(A B^\top + B A^\top)Q^\top$. -/
theorem mul_dualPencilPair_mul_transpose (Q : Matrix (Fin 3) (Fin 3) K) (A B : Fin 3 → K) :
    Q * dualPencilPair A B * Qᵀ = dualPencilPair (Q.mulVec A) (Q.mulVec B) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, dualPencilPair_apply, mulVec,
    dotProduct, Fin.sum_univ_three]; ring

/-- Transpose-congruence transformation for `dualPencilPair`: $Q^\top(A B^\top + B A^\top)Q$. -/
theorem transpose_mul_dualPencilPair_mul (Q : Matrix (Fin 3) (Fin 3) K) (A B : Fin 3 → K) :
    Qᵀ * dualPencilPair A B * Q = dualPencilPair (Qᵀ.mulVec A) (Qᵀ.mulVec B) := by
  simpa only [transpose_transpose] using mul_dualPencilPair_mul_transpose Qᵀ A B

/-- Symmetric rank-at-most-one matrix $R R^\top$ representing a double line pencil at $R$. -/
def rankOneConic (R : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j ↦ R i * R j

theorem rankOneConic_def (R : Fin 3 → K) :
    rankOneConic R = Matrix.of fun i j ↦ R i * R j := by rfl

@[simp, grind =] theorem rankOneConic_apply (R : Fin 3 → K) (i j : Fin 3) :
    rankOneConic R i j = R i * R j := by rfl

/-- The rank-at-most-one conic `rankOneConic R` is symmetric. -/
theorem rankOneConic_isSymm (R : Fin 3 → K) : (rankOneConic R).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, rankOneConic_apply, mul_comm]

/-- Every `rankOneConic R` has determinant zero. -/
theorem rankOneConic_det (R : Fin 3 → K) : (rankOneConic R).det = 0 := by
  rw [rankOneConic_def, det_fin_three]; simp only [Matrix.of_apply]; ring

/-- Every `rankOneConic R` has zero adjugate matrix. -/
theorem rankOneConic_adjugate (R : Fin 3 → K) : (rankOneConic R).adjugate = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_three, rankOneConic_apply] <;> ring

/-- Action of `rankOneConic R` on a vector $l$ as $(R \cdot l)\, R$. -/
theorem rankOneConic_mulVec (R l : Fin 3 → K) :
    (rankOneConic R).mulVec l = dotProduct R l • R := by
  ext i; simp only [mulVec, dotProduct, Fin.sum_univ_three, rankOneConic_apply, Pi.smul_apply,
    smul_eq_mul]; ring

/-- Quadratic form of `rankOneConic R` evaluated on a line $l$: $(l \cdot R)^2$. -/
theorem dotProduct_rankOneConic_self (R l : Fin 3 → K) :
    dotProduct l ((rankOneConic R).mulVec l) = dotProduct l R ^ 2 := by
  simp only [rankOneConic_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm R l, sq]

/-- Diagonal collapse: `dualPencilPair R R = 2 • rankOneConic R`. -/
theorem dualPencilPair_self (R : Fin 3 → K) :
    dualPencilPair R R = (2 : K) • rankOneConic R := by
  ext i j
  simp only [dualPencilPair_apply, Matrix.smul_apply, rankOneConic_apply, smul_eq_mul]
  ring

/-- Linear congruence transformation law for `rankOneConic`: $Q (R R^\top) Q^\top$. -/
theorem mul_rankOneConic_mul_transpose (Q : Matrix (Fin 3) (Fin 3) K) (R : Fin 3 → K) :
    Q * rankOneConic R * Qᵀ = rankOneConic (Q.mulVec R) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, rankOneConic_apply, mulVec,
    dotProduct, Fin.sum_univ_three]; ring

/-- Transpose-congruence transformation law for `rankOneConic`: $Q^\top (R R^\top) Q$. -/
theorem transpose_mul_rankOneConic_mul (Q : Matrix (Fin 3) (Fin 3) K) (R : Fin 3 → K) :
    Qᵀ * rankOneConic R * Q = rankOneConic (Qᵀ.mulVec R) := by
  simpa only [transpose_transpose] using mul_rankOneConic_mul_transpose Qᵀ R

/-- The adjugate of `dualPencilPair A B` equals `-rankOneConic (A ⨯₃ B)`. -/
theorem dualPencilPair_adjugate (A B : Fin 3 → K) :
    (dualPencilPair A B).adjugate = -rankOneConic (A ⨯₃ B) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three, dualPencilPair_apply, rankOneConic_apply, cross_apply] <;> ring

/-- **Plücker relation for pairs of opposite vertices of a complete quadrilateral**: for any four
homogeneous lines $t_1, t_2, t_3, t_4 \in K^3$, $D_1 - D_2 + D_3 = 0$. -/
theorem plucker_dualPencilPair (t₁ t₂ t₃ t₄ : Fin 3 → K) :
    dualPencilPair (t₁ ⨯₃ t₂) (t₃ ⨯₃ t₄) - dualPencilPair (t₁ ⨯₃ t₃) (t₂ ⨯₃ t₄) +
      dualPencilPair (t₁ ⨯₃ t₄) (t₂ ⨯₃ t₃) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dualPencilPair_apply, cross_apply] <;> ring

end DualPencilPrimitives

section IncidenceOverRings

/-- Over a reduced commutative ring, a line $l$ lies on `rankOneConic R` iff $l \cdot R = 0$. -/
theorem isOnConic_rankOneConic_iff {K : Type*} [CommRing K] [IsReduced K] (R l : Fin 3 → K) :
    IsOnConic (rankOneConic R) l ↔ dotProduct l R = 0 := by
  rw [isOnConic_iff, dotProduct_rankOneConic_self, sq_eq_zero_iff]

/-- Over an integral domain with $(2 : K) \ne 0$, a line $l$ lies on `dualPencilPair A B` iff
$l \cdot A = 0$ or $l \cdot B = 0$. -/
theorem isOnConic_dualPencilPair_iff {K : Type*} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    (A B l : Fin 3 → K) :
    IsOnConic (dualPencilPair A B) l ↔ dotProduct l A = 0 ∨ dotProduct l B = 0 := by
  rw [isOnConic_iff, dotProduct_dualPencilPair_self, mul_eq_zero, mul_eq_zero]; simp [h2]

end IncidenceOverRings

section DualDecomposition

/-- Determinant identity $\det[A, B, (M A) \times_3 (M B)] = -(A \cdot M B)^2$ for any symmetric
matrix $M$ passing through $A$ and $B$. -/
theorem det_cross_mulVec_of_isOnConic {K : Type*} [CommRing K] {M : Matrix (Fin 3) (Fin 3) K}
    (hMsym : M.IsSymm) {A B : Fin 3 → K} (hA : IsOnConic M A) (hB : IsOnConic M B) :
    Matrix.det ![A, B, (M.mulVec A) ⨯₃ (M.mulVec B)] = -(dotProduct A (M.mulVec B) ^ 2) := by
  rw [← cross_dot_eq_det, cross_dot_cross, isOnConic_iff.mp hA, isOnConic_iff.mp hB,
    dot_symm_mulVec' hMsym B A]
  ring

/-- Value of $R \cdot (M R)$ for $R = (M A) \times_3 (M B)$ when $M$ is symmetric and passes
through $A$ and $B$: $R \cdot (M R) = -\det(M)\, (A \cdot M B)^2$. -/
theorem dotProduct_mulVec_cross_mulVec_of_isOnConic {K : Type*} [CommRing K]
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) {A B : Fin 3 → K} (hA : IsOnConic M A)
    (hB : IsOnConic M B) :
    let R := (M.mulVec A) ⨯₃ (M.mulVec B)
    dotProduct R (M.mulVec R) = -(M.det * dotProduct A (M.mulVec B) ^ 2) := by
  intro R
  have hMR : M.mulVec R = M.det • (A ⨯₃ B) := by
    dsimp only [R]; rw [crossProduct_mulVec, hMsym.adjugate.eq, mulVec_mulVec, mul_adjugate,
      smul_mulVec, one_mulVec]
  rw [hMR, dotProduct_smul, smul_eq_mul, dotProduct_comm R (A ⨯₃ B), cross_dot_eq_det,
    det_cross_mulVec_of_isOnConic hMsym hA hB]
  ring

/-- Non-vanishing of $s = A \cdot (M B)$, $\mathrm{rmr} = R \cdot (M R)$, and $\det[A, B, R]$
for a nonsingular symmetric conic $M$ passing through linearly independent points $A, B$. -/
theorem dual_decomposition_nonvanishing {K : Type*} [Field K] {M : Matrix (Fin 3) (Fin 3) K}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {A B : Fin 3 → K} (hAB : A ⨯₃ B ≠ 0)
    (hA : IsOnConic M A) (hB : IsOnConic M B) :
    let R := (M.mulVec A) ⨯₃ (M.mulVec B)
    dotProduct A (M.mulVec B) ≠ 0 ∧ dotProduct R (M.mulVec R) ≠ 0 ∧
      Matrix.det ![A, B, R] ≠ 0 := by
  intro R
  have hs : dotProduct A (M.mulVec B) ≠ 0 := by
    intro hs0
    have h1 : (M.mulVec A) ⨯₃ (A ⨯₃ B) = 0 := by
      rw [← cross_skew', cross_triple_bac_cab, isOnConic_iff.mp hA, ← dot_symm_mulVec' hMsym A B,
        hs0]
      simp
    have h2 : (M.mulVec B) ⨯₃ (A ⨯₃ B) = 0 := by
      rw [← cross_skew', cross_triple_bac_cab, hs0, isOnConic_iff.mp hB]
      simp
    obtain ⟨c₁, hc₁⟩ := vec_eq_smul_of_cross_eq_zero hAB h1
    obtain ⟨c₂, hc₂⟩ := vec_eq_smul_of_cross_eq_zero hAB h2
    have hR0 : R = 0 := by
      dsimp only [R]; rw [hc₁, hc₂]
      simp only [map_smul, LinearMap.smul_apply, cross_self, smul_zero]
    have hMR : M.mulVec R = M.det • (A ⨯₃ B) := by
      dsimp only [R]; rw [crossProduct_mulVec, hMsym.adjugate.eq, mulVec_mulVec, mul_adjugate,
        smul_mulVec, one_mulVec]
    rw [hR0, mulVec_zero] at hMR
    exact hAB ((smul_eq_zero.mp hMR.symm).resolve_left hMdet)
  have hrmr : dotProduct R (M.mulVec R) ≠ 0 := by
    rw [dotProduct_mulVec_cross_mulVec_of_isOnConic hMsym hA hB]
    exact neg_ne_zero.mpr (mul_ne_zero hMdet (pow_ne_zero 2 hs))
  have hdet : Matrix.det ![A, B, R] ≠ 0 := by
    rw [det_cross_mulVec_of_isOnConic hMsym hA hB]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hs)
  exact ⟨hs, hrmr, hdet⟩

/-- Exact dual decomposition of the adjugate of a nonsingular symmetric conic $M$ passing through
linearly independent points $A, B$ with pole $R = (M A) \times_3 (M B)$. -/
theorem dual_decomposition_identity {K : Type*} [Field K] {M : Matrix (Fin 3) (Fin 3) K}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {A B : Fin 3 → K} (hAB : A ⨯₃ B ≠ 0)
    (hA : IsOnConic M A) (hB : IsOnConic M B) :
    let R := (M.mulVec A) ⨯₃ (M.mulVec B)
    let s := dotProduct A (M.mulVec B)
    let rmr := dotProduct R (M.mulVec R)
    (s * rmr) • M.adjugate = M.det • (rmr • dualPencilPair A B + s • rankOneConic R) := by
  intro R s rmr
  have hdetABR := (dual_decomposition_nonvanishing hMsym hMdet hAB hA hB).2.2
  let P : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![A, B, R])ᵀ
  let S : Matrix (Fin 3) (Fin 3) K := M * P
  have hSdet : S.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]; exact mul_ne_zero hMdet hdetABR
  let L : Matrix (Fin 3) (Fin 3) K := (s * rmr) • M.adjugate
  let T : Matrix (Fin 3) (Fin 3) K := M.det • (rmr • dualPencilPair A B + s • rankOneConic R)
  have hPcol := col_mulVec_basis A B R
  have hL : ∀ v : Fin 3 → K, L.mulVec (M.mulVec v) = (s * rmr * M.det) • v := fun v ↦ by
    dsimp only [L]
    rw [smul_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul, mul_comm]
  have hRA : dotProduct R (M.mulVec A) = 0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
  have hRB : dotProduct R (M.mulVec B) = 0 := by rw [dotProduct_comm]; exact dot_cross_self _ _
  have hTA : T.mulVec (M.mulVec A) = (s * rmr * M.det) • A := by
    dsimp only [T, s, rmr]
    simp only [smul_mulVec, add_mulVec, dualPencilPair_mulVec, rankOneConic_mulVec,
      ← dot_symm_mulVec' hMsym A B, isOnConic_iff.mp hA, hRA, zero_smul, smul_zero, add_zero,
      smul_smul]
    congr 1; ring
  have hTB : T.mulVec (M.mulVec B) = (s * rmr * M.det) • B := by
    dsimp only [T, s, rmr]
    simp only [smul_mulVec, add_mulVec, dualPencilPair_mulVec, rankOneConic_mulVec,
      isOnConic_iff.mp hB, hRB, zero_smul, smul_zero, zero_add, add_zero, smul_smul]
    congr 1; ring
  have hTR : T.mulVec (M.mulVec R) = (s * rmr * M.det) • R := by
    have hAR : dotProduct A (M.mulVec R) = 0 := by rw [dot_symm_mulVec' hMsym]; exact hRA
    have hBR : dotProduct B (M.mulVec R) = 0 := by rw [dot_symm_mulVec' hMsym]; exact hRB
    dsimp only [T, s, rmr]
    simp only [smul_mulVec, add_mulVec, dualPencilPair_mulVec, rankOneConic_mulVec,
      hAR, hBR, zero_smul, smul_zero, add_zero, zero_add, smul_smul]
    congr 1; ring
  have hLS : L * S = T * S := by
    have hcol : ∀ j : Fin 3, (L * S).mulVec (Pi.single j 1) = (T * S).mulVec (Pi.single j 1) := by
      intro j; fin_cases j
      · simpa only [← mulVec_mulVec] using by
          change L.mulVec (S.mulVec ![1, 0, 0]) = T.mulVec (S.mulVec ![1, 0, 0])
          rw [show S.mulVec ![1, 0, 0] = M.mulVec A from by rw [← mulVec_mulVec, hPcol.1], hL, hTA]
      · simpa only [← mulVec_mulVec] using by
          change L.mulVec (S.mulVec ![0, 1, 0]) = T.mulVec (S.mulVec ![0, 1, 0])
          rw [show S.mulVec ![0, 1, 0] = M.mulVec B from by rw [← mulVec_mulVec, hPcol.2.1],
            hL, hTB]
      · simpa only [← mulVec_mulVec] using by
          change L.mulVec (S.mulVec ![0, 0, 1]) = T.mulVec (S.mulVec ![0, 0, 1])
          rw [show S.mulVec ![0, 0, 1] = M.mulVec R from by rw [← mulVec_mulVec, hPcol.2.2],
            hL, hTR]
    ext i j
    have hv := congrFun (hcol j) i
    simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using hv
  have hSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)
  calc
    L = L * (S * S⁻¹) := by rw [hSinv, Matrix.mul_one]
    _ = (L * S) * S⁻¹ := by rw [← Matrix.mul_assoc]
    _ = (T * S) * S⁻¹ := by rw [hLS]
    _ = T * (S * S⁻¹) := by rw [Matrix.mul_assoc]
    _ = T := by rw [hSinv, Matrix.mul_one]

/-- Rearranged dual decomposition expressing `dualPencilPair A B` in terms of `M.adjugate` and
`rankOneConic R` for a nonsingular symmetric conic $M$ through linearly independent $A, B$. -/
theorem dualPencilPair_eq_adjugate_sub_rankOneConic {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {A B : Fin 3 → K}
    (hAB : A ⨯₃ B ≠ 0) (hA : IsOnConic M A) (hB : IsOnConic M B) :
    let R := (M.mulVec A) ⨯₃ (M.mulVec B)
    let s := dotProduct A (M.mulVec B)
    let rmr := dotProduct R (M.mulVec R)
    dualPencilPair A B = (s / M.det) • M.adjugate - (s / rmr) • rankOneConic R := by
  intro R s rmr
  obtain ⟨hs, hrmr, _⟩ := dual_decomposition_nonvanishing hMsym hMdet hAB hA hB
  have hid := dual_decomposition_identity hMsym hMdet hAB hA hB
  dsimp only [R, s, rmr] at hid hs hrmr ⊢
  ext i j
  have hij := congrFun (congrFun hid i) j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul] at hij ⊢
  field_simp; linear_combination -hij

end DualDecomposition

section ConverseReconstruction

private lemma pencil_factorization {K : Type*} [CommRing K] (A B R : Fin 3 → K) (α β : K) :
    let P : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![A, B, R])ᵀ
    let M₀ : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, α, 0], ![α, 0, 0], ![0, 0, β]]
    α • dualPencilPair A B + β • rankOneConic R = P * M₀ * Pᵀ := by
  intro P M₀; ext i j
  simp only [P, M₀, Matrix.add_apply, Matrix.smul_apply, dualPencilPair_apply, rankOneConic_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val, smul_eq_mul,
    Fin.sum_univ_three]
  ring

/-- Determinant of $\alpha\, \mathrm{dualPencilPair}(A, B) + \beta\, \mathrm{rankOneConic}(R)$:
$-(\alpha^2 \beta\, \det[A, B, R]^2)$. -/
theorem det_smul_dualPencilPair_add_smul_rankOneConic {K : Type*} [CommRing K]
    (A B R : Fin 3 → K) (α β : K) :
    (α • dualPencilPair A B + β • rankOneConic R).det =
      -(α ^ 2 * β * Matrix.det ![A, B, R] ^ 2) := by
  rw [pencil_factorization A B R α β, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hM₀ : (Matrix.of ![![0, α, 0], ![α, 0, 0], ![0, 0, β]]).det = -(α ^ 2 * β) := by
    rw [det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
  rw [hM₀]
  change (Matrix.of ![A, B, R]).det * -(α ^ 2 * β) * (Matrix.of ![A, B, R]).det =
    -(α ^ 2 * β * (Matrix.of ![A, B, R]).det ^ 2)
  ring

/-- Exact adjugate formula for $\alpha\, \mathrm{dualPencilPair}(A, B) +
\beta\, \mathrm{rankOneConic}(R)$ over any commutative ring. -/
theorem adjugate_smul_dualPencilPair_add_smul_rankOneConic {K : Type*} [CommRing K]
    (A B R : Fin 3 → K) (α β : K) :
    (α • dualPencilPair A B + β • rankOneConic R).adjugate =
      -(α * β) • dualPencilPair (B ⨯₃ R) (R ⨯₃ A) - α ^ 2 • rankOneConic (A ⨯₃ B) := by
  let P : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![A, B, R])ᵀ
  let M₀ : Matrix (Fin 3) (Fin 3) K := Matrix.of ![![0, α, 0], ![α, 0, 0], ![0, 0, β]]
  have hM₀adj : M₀.adjugate =
      -(α * β) • dualPencilPair ![1, 0, 0] ![0, 1, 0] - α ^ 2 • rankOneConic ![0, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M₀, adjugate_fin_three, dualPencilPair_apply, rankOneConic_apply]; ring
  have hcol := col_mulVec_basis A B R
  have hP0 : P.adjugateᵀ.mulVec ![1, 0, 0] = B ⨯₃ R := by
    rw [← show (![0, 1, 0] : Fin 3 → K) ⨯₃ ![0, 0, 1] = ![1, 0, 0] from by
      ext i; fin_cases i <;> simp [cross_apply], ← crossProduct_mulVec, hcol.2.1, hcol.2.2]
  have hP1 : P.adjugateᵀ.mulVec ![0, 1, 0] = R ⨯₃ A := by
    rw [← show (![0, 0, 1] : Fin 3 → K) ⨯₃ ![1, 0, 0] = ![0, 1, 0] from by
      ext i; fin_cases i <;> simp [cross_apply], ← crossProduct_mulVec, hcol.2.2, hcol.1]
  have hP2 : P.adjugateᵀ.mulVec ![0, 0, 1] = A ⨯₃ B := by
    rw [← show (![1, 0, 0] : Fin 3 → K) ⨯₃ ![0, 1, 0] = ![0, 0, 1] from by
      ext i; fin_cases i <;> simp [cross_apply], ← crossProduct_mulVec, hcol.1, hcol.2.1]
  rw [pencil_factorization A B R α β, adjugate_mul_distrib, adjugate_mul_distrib,
    ← adjugate_transpose, hM₀adj, Matrix.sub_mul, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc]
  rw [transpose_mul_dualPencilPair_mul, transpose_mul_rankOneConic_mul, hP0, hP1, hP2]

/-- Converse reconstruction (regular case): if $\det[A, B, R] \ne 0$ and $\alpha, \beta \ne 0$,
then $N = \alpha\, \mathrm{dualPencilPair}(A, B) + \beta\, \mathrm{rankOneConic}(R)$ is symmetric
and nonsingular, and $M = \mathrm{adj}(N)$ passes through $A, B$ with tangents concurring at $R$. -/
theorem converse_dual_pencil_regular {K : Type*} [CommRing K] [IsDomain K] {A B R : Fin 3 → K}
    {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hdet : Matrix.det ![A, B, R] ≠ 0) :
    let N := α • dualPencilPair A B + β • rankOneConic R
    let M := N.adjugate
    N.IsSymm ∧ N.det ≠ 0 ∧ M.IsSymm ∧ M.det ≠ 0 ∧ IsOnConic M A ∧ IsOnConic M B ∧
      dotProduct R (M.mulVec A) = 0 ∧ dotProduct R (M.mulVec B) = 0 ∧
      IsTangentToConic M (M.mulVec A) ∧ IsTangentToConic M (M.mulVec B) ∧
      (M.mulVec A) ⨯₃ (M.mulVec B) = -(α ^ 2 * β ^ 2 * Matrix.det ![A, B, R] ^ 3) • R := by
  intro N M
  have hNsym : N.IsSymm := ((dualPencilPair_isSymm A B).smul α).add ((rankOneConic_isSymm R).smul β)
  have hNdet : N.det ≠ 0 := by
    rw [det_smul_dualPencilPair_add_smul_rankOneConic]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hβ) (pow_ne_zero 2 hdet))
  have hMdet : M.det ≠ 0 := by
    rw [det_adjugate]; simp only [Fintype.card_fin, Nat.add_one_sub_one]; exact pow_ne_zero 2 hNdet
  have hMadj := adjugate_smul_dualPencilPair_add_smul_rankOneConic A B R α β
  have hMA : M.mulVec A = -(α * β * Matrix.det ![A, B, R]) • (R ⨯₃ A) := by
    dsimp only [M, N]
    rw [hMadj, sub_mulVec, smul_mulVec, smul_mulVec, dualPencilPair_mulVec, rankOneConic_mulVec,
      dotProduct_comm (R ⨯₃ A) A, dot_cross_self, dotProduct_comm (A ⨯₃ B) A, dot_self_cross,
      show dotProduct (B ⨯₃ R) A = Matrix.det ![A, B, R] from by
        rw [cross_dot_eq_det, det_vec3_eq, det_vec3_eq]; ring]
    simp only [zero_smul, smul_zero, zero_add, sub_zero, smul_smul]
    congr 1; ring
  have hMB : M.mulVec B = -(α * β * Matrix.det ![A, B, R]) • (B ⨯₃ R) := by
    dsimp only [M, N]
    rw [hMadj, sub_mulVec, smul_mulVec, smul_mulVec, dualPencilPair_mulVec, rankOneConic_mulVec,
      dotProduct_comm (B ⨯₃ R) B, dot_self_cross, dotProduct_comm (A ⨯₃ B) B, dot_cross_self,
      show dotProduct (R ⨯₃ A) B = Matrix.det ![A, B, R] from by
        rw [cross_dot_eq_det, det_vec3_eq, det_vec3_eq]; ring]
    simp only [zero_smul, smul_zero, add_zero, sub_zero, smul_smul]
    congr 1; ring
  have hOnA : IsOnConic M A := by
    rw [isOnConic_iff, hMA, dotProduct_smul, smul_eq_mul, dot_cross_self, mul_zero]
  have hOnB : IsOnConic M B := by
    rw [isOnConic_iff, hMB, dotProduct_smul, smul_eq_mul, dot_self_cross, mul_zero]
  have htanA : IsTangentToConic M (M.mulVec A) := by
    rw [isTangentToConic_iff, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (M.mulVec A) A, isOnConic_iff.mp hOnA, mul_zero]
  have htanB : IsTangentToConic M (M.mulVec B) := by
    rw [isTangentToConic_iff, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (M.mulVec B) B, isOnConic_iff.mp hOnB, mul_zero]
  have hcross : (M.mulVec A) ⨯₃ (M.mulVec B) =
      -(α ^ 2 * β ^ 2 * Matrix.det ![A, B, R] ^ 3) • R := by
    rw [hMA, hMB]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, double_cross_eq_det]
    rw [show Matrix.det ![R, A, R] = 0 from by rw [det_vec3_eq]; ring,
      show Matrix.det ![R, A, B] = Matrix.det ![A, B, R] from by
        rw [det_vec3_eq, det_vec3_eq]; ring,
      zero_smul, zero_sub, smul_neg, smul_smul]
    rw [← neg_smul]; congr 1; ring
  exact ⟨hNsym, hNdet, hNsym.adjugate, hMdet, hOnA, hOnB,
    by rw [hMA, dotProduct_smul, smul_eq_mul, dot_self_cross, mul_zero],
    by rw [hMB, dotProduct_smul, smul_eq_mul, dot_cross_self, mul_zero], htanA, htanB, hcross⟩

/-- Converse reconstruction (collinear degenerate case): if $\det[A, B, R] = 0$ and
$A \times_3 B \ne 0$, then $N = \alpha\, \mathrm{dualPencilPair}(A, B) +
\beta\, \mathrm{rankOneConic}(R)$ has determinant $0$ and its point-conic adjugate is proportional
to $\mathrm{rankOneConic}(A \times_3 B)$. -/
theorem converse_dual_pencil_collinear {K : Type*} [Field K] {A B R : Fin 3 → K}
    (hAB : A ⨯₃ B ≠ 0) (hdet : Matrix.det ![A, B, R] = 0) (α β : K) :
    let N := α • dualPencilPair A B + β • rankOneConic R
    N.det = 0 ∧ ∃ c : K, N.adjugate = c • rankOneConic (A ⨯₃ B) := by
  intro N
  have hBR0 : (B ⨯₃ R) ⨯₃ (A ⨯₃ B) = 0 := by
    rw [← cross_skew', double_cross_eq_det, hdet,
      show Matrix.det ![A, B, B] = 0 from by rw [det_vec3_eq]; ring,
      zero_smul, zero_smul, sub_zero, neg_zero]
  have hRA0 : (R ⨯₃ A) ⨯₃ (A ⨯₃ B) = 0 := by
    rw [← cross_skew', double_cross_eq_det, hdet,
      show Matrix.det ![A, B, A] = 0 from by rw [det_vec3_eq]; ring,
      zero_smul, zero_smul, sub_zero, neg_zero]
  obtain ⟨k₁, hk₁⟩ := vec_eq_smul_of_cross_eq_zero hAB hBR0
  obtain ⟨k₂, hk₂⟩ := vec_eq_smul_of_cross_eq_zero hAB hRA0
  refine ⟨by rw [det_smul_dualPencilPair_add_smul_rankOneConic, hdet]; ring,
    -(2 * α * β * k₁ * k₂ + α ^ 2), ?_⟩
  rw [adjugate_smul_dualPencilPair_add_smul_rankOneConic, hk₁, hk₂, dualPencilPair_smul_left,
    dualPencilPair_smul_right, dualPencilPair_self]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, rankOneConic_apply, smul_eq_mul]; ring

end ConverseReconstruction

section ChaslesPonceletRange

/-- **Quadrilateral Dual Range Membership**: if $C_d$ is a symmetric dual conic tangent to four
lines $t_1, t_2, t_3, t_4$ with no three concurrent over a field with $2 \ne 0$, then $C_d$ lies in
$\mathrm{span}(D_1, D_2)$ and $\mathrm{span}(D_1, D_3)$ with explicit coefficients that are all
nonzero whenever $\det C_d \ne 0$. -/
theorem dualConic_eq_dualPencilPair_comb {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {C_d : Matrix (Fin 3) (Fin 3) K} (hCsym : C_d.IsSymm) {t₁ t₂ t₃ t₄ : Fin 3 → K}
    (ht₁ : IsOnConic C_d t₁) (ht₂ : IsOnConic C_d t₂) (ht₃ : IsOnConic C_d t₃)
    (ht₄ : IsOnConic C_d t₄) (h123 : Matrix.det ![t₁, t₂, t₃] ≠ 0)
    (h124 : Matrix.det ![t₁, t₂, t₄] ≠ 0) (h134 : Matrix.det ![t₁, t₃, t₄] ≠ 0)
    (h234 : Matrix.det ![t₂, t₃, t₄] ≠ 0) :
    let D₁ := dualPencilPair (t₁ ⨯₃ t₂) (t₃ ⨯₃ t₄)
    let D₂ := dualPencilPair (t₁ ⨯₃ t₃) (t₂ ⨯₃ t₄)
    let D₃ := dualPencilPair (t₁ ⨯₃ t₄) (t₂ ⨯₃ t₃)
    let α₁ := dotProduct t₁ (C_d.mulVec t₃) / (Matrix.det ![t₁, t₂, t₃] * Matrix.det ![t₁, t₃, t₄])
    let α₂ := -(dotProduct t₁ (C_d.mulVec t₂) /
      (Matrix.det ![t₁, t₂, t₃] * Matrix.det ![t₁, t₂, t₄]))
    C_d = α₁ • D₁ + α₂ • D₂ ∧ C_d = (α₁ + α₂) • D₁ + α₂ • D₃ ∧
      (C_d.det ≠ 0 → α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₁ + α₂ ≠ 0) := by
  intro D₁ D₂ D₃ α₁ α₂
  let δ₁₂₃ := Matrix.det ![t₁, t₂, t₃]; let δ₁₂₄ := Matrix.det ![t₁, t₂, t₄]
  let δ₁₃₄ := Matrix.det ![t₁, t₃, t₄]; let δ₂₃₄ := Matrix.det ![t₂, t₃, t₄]
  let c₁₂ := dotProduct t₁ (C_d.mulVec t₂); let c₁₃ := dotProduct t₁ (C_d.mulVec t₃)
  let c₂₃ := dotProduct t₂ (C_d.mulVec t₃)
  let P : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![t₁, t₂, t₃])ᵀ
  have hPdet : P.det ≠ 0 := by rw [Matrix.det_transpose]; exact h123
  have hc₂₃ : δ₁₃₄ * δ₁₂₄ * c₂₃ = δ₂₃₄ * δ₁₂₄ * c₁₃ - δ₂₃₄ * δ₁₃₄ * c₁₂ := by
    have h0 : dotProduct (δ₁₂₃ • t₄) (C_d.mulVec (δ₁₂₃ • t₄)) = 0 := by
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        isOnConic_iff.mp ht₄, mul_zero, mul_zero]
    rw [(det_vec3_cramer t₁ t₂ t₃ t₄).symm] at h0
    simp only [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul,
      add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, isOnConic_iff.mp ht₁,
      isOnConic_iff.mp ht₂, isOnConic_iff.mp ht₃, dot_symm_mulVec' hCsym t₂ t₁,
      dot_symm_mulVec' hCsym t₃ t₁, dot_symm_mulVec' hCsym t₃ t₂] at h0
    have h0' : 2 * (δ₂₃₄ * δ₁₂₄ * c₁₃ - δ₂₃₄ * δ₁₃₄ * c₁₂ - δ₁₃₄ * δ₁₂₄ * c₂₃) = 0 := by
      linear_combination h0
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left h2)).symm
  have hPtD₁ : Pᵀ * D₁ * P = dualPencilPair ![0, 0, δ₁₂₃] ![δ₁₃₄, δ₂₃₄, 0] := by
    rw [transpose_mul_dualPencilPair_mul, basis_transpose_mulVec_cross,
      basis_transpose_mulVec_cross]
    congr 1 <;> ext i <;> fin_cases i <;> simp [det_vec3_eq, δ₁₂₃, δ₁₃₄, δ₂₃₄] <;> ring
  have hPtD₂ : Pᵀ * D₂ * P = dualPencilPair ![0, -δ₁₂₃, 0] ![δ₁₂₄, 0, -δ₂₃₄] := by
    rw [transpose_mul_dualPencilPair_mul, basis_transpose_mulVec_cross,
      basis_transpose_mulVec_cross]
    congr 1 <;> ext i <;> fin_cases i <;> simp [det_vec3_eq, δ₁₂₃, δ₁₂₄, δ₂₃₄] <;> ring
  have hC_eq : C_d = α₁ • D₁ + α₂ • D₂ := by
    rw [← sub_eq_zero, ← det_conj_eq_zero_iff hPdet, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, hPtD₁, hPtD₂]
    have hM00 : (Pᵀ * C_d * P) 0 0 = 0 := by
      dsimp only [P]; rw [conj_basis_entry]; exact isOnConic_iff.mp ht₁
    have hM11 : (Pᵀ * C_d * P) 1 1 = 0 := by
      dsimp only [P]; rw [conj_basis_entry]; exact isOnConic_iff.mp ht₂
    have hM22 : (Pᵀ * C_d * P) 2 2 = 0 := by
      dsimp only [P]; rw [conj_basis_entry]; exact isOnConic_iff.mp ht₃
    have hM01 : (Pᵀ * C_d * P) 0 1 = c₁₂ := by dsimp only [P]; rw [conj_basis_entry]; rfl
    have hM10 : (Pᵀ * C_d * P) 1 0 = c₁₂ := by
      dsimp only [P]; rw [conj_basis_entry]; exact dot_symm_mulVec' hCsym t₂ t₁
    have hM02 : (Pᵀ * C_d * P) 0 2 = c₁₃ := by dsimp only [P]; rw [conj_basis_entry]; rfl
    have hM20 : (Pᵀ * C_d * P) 2 0 = c₁₃ := by
      dsimp only [P]; rw [conj_basis_entry]; exact dot_symm_mulVec' hCsym t₃ t₁
    have hM12 : (Pᵀ * C_d * P) 1 2 = c₂₃ := by dsimp only [P]; rw [conj_basis_entry]; rfl
    have hM21 : (Pᵀ * C_d * P) 2 1 = c₂₃ := by
      dsimp only [P]; rw [conj_basis_entry]; exact dot_symm_mulVec' hCsym t₃ t₂
    have h12 : c₂₃ - (α₁ * (δ₁₂₃ * δ₂₃₄) + α₂ * (δ₁₂₃ * δ₂₃₄)) = 0 := by
      have h1 : α₁ * (δ₁₂₃ * δ₂₃₄) = c₁₃ * δ₂₃₄ / δ₁₃₄ := by
        dsimp only [α₁, δ₁₂₃, δ₁₃₄, δ₂₃₄, c₁₃]; field_simp
      have h2' : α₂ * (δ₁₂₃ * δ₂₃₄) = -(c₁₂ * δ₂₃₄ / δ₁₂₄) := by
        dsimp only [α₂, δ₁₂₃, δ₁₂₄, δ₂₃₄, c₁₂]; field_simp
      rw [h1, h2']
      dsimp only [δ₁₂₄, δ₁₃₄, δ₂₃₄, c₁₂, c₁₃, c₂₃] at hc₂₃ ⊢
      field_simp; linear_combination hc₂₃
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        hM00, hM11, hM22, hM01, hM10, hM02, hM20, hM12, hM21, dualPencilPair_apply,
        Matrix.cons_val, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · ring
    · dsimp only [α₁, α₂, δ₁₂₃, δ₁₂₄, δ₁₃₄, δ₂₃₄, c₁₂, c₁₃]; field_simp; ring
    · dsimp only [α₁, α₂, δ₁₂₃, δ₁₂₄, δ₁₃₄, δ₂₃₄, c₁₂, c₁₃]; field_simp; ring
    · dsimp only [α₁, α₂, δ₁₂₃, δ₁₂₄, δ₁₃₄, δ₂₃₄, c₁₂, c₁₃]; field_simp; ring
    · ring
    · linear_combination h12
    · dsimp only [α₁, α₂, δ₁₂₃, δ₁₂₄, δ₁₃₄, δ₂₃₄, c₁₂, c₁₃]; field_simp; ring
    · linear_combination h12
    · ring
  have hD₂ : D₂ = D₁ + D₃ := by
    ext i j
    have hij := congrFun (congrFun (plucker_dualPencilPair t₁ t₂ t₃ t₄) i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hij
    change D₂ i j = D₁ i j + D₃ i j
    linear_combination -hij
  have hC_eq3 : C_d = (α₁ + α₂) • D₁ + α₂ • D₃ := by rw [hC_eq, hD₂, smul_add, add_smul]; abel
  refine ⟨hC_eq, hC_eq3, fun hCdet ↦ ⟨fun h0 ↦ hCdet ?_, fun h0 ↦ hCdet ?_, fun h0 ↦ hCdet ?_⟩⟩
  · rw [h0, zero_smul, zero_add] at hC_eq; rw [hC_eq, Matrix.det_smul, dualPencilPair_det, mul_zero]
  · rw [h0, zero_smul, add_zero] at hC_eq; rw [hC_eq, Matrix.det_smul, dualPencilPair_det, mul_zero]
  · rw [h0, zero_smul, zero_add] at hC_eq3
    rw [hC_eq3, Matrix.det_smul, dualPencilPair_det, mul_zero]

private lemma chasles_dual_net_eliminate {K : Type*} [Field K]
    {C_d M₁ : Matrix (Fin 3) (Fin 3) K} (hM₁sym : M₁.IsSymm) (hM₁det : M₁.det ≠ 0)
    {A₁ B₁ A_i B_i : Fin 3 → K} (hAB₁ : A₁ ⨯₃ B₁ ≠ 0) (hABi : A_i ⨯₃ B_i ≠ 0)
    (hM₁A : IsOnConic M₁ A₁) (hM₁B : IsOnConic M₁ B₁)
    {a₁ aᵢ : K} (ha₁ : a₁ ≠ 0) (haᵢ : aᵢ ≠ 0)
    (hCd : C_d = a₁ • dualPencilPair A₁ B₁ + aᵢ • dualPencilPair A_i B_i) :
    let R := (M₁.mulVec A₁) ⨯₃ (M₁.mulVec B₁)
    ∃ u v α β : K, u ≠ 0 ∧ v ≠ 0 ∧ α ≠ 0 ∧ β ≠ 0 ∧
      let N := u • C_d + v • M₁.adjugate
      N = α • dualPencilPair A_i B_i + β • rankOneConic R ∧
      (Matrix.det ![A_i, B_i, R] ≠ 0 →
        N.IsSymm ∧ N.det ≠ 0 ∧ N.adjugate.IsSymm ∧ N.adjugate.det ≠ 0 ∧
        IsOnConic N.adjugate A_i ∧ IsOnConic N.adjugate B_i ∧
        dotProduct R (N.adjugate.mulVec A_i) = 0 ∧
        dotProduct R (N.adjugate.mulVec B_i) = 0) ∧
      (Matrix.det ![A_i, B_i, R] = 0 →
        N.det = 0 ∧ ∃ c : K, N.adjugate = c • rankOneConic (A_i ⨯₃ B_i)) := by
  intro R
  obtain ⟨hs, hrmr, _⟩ := dual_decomposition_nonvanishing hM₁sym hM₁det hAB₁ hM₁A hM₁B
  have hD₁ := dualPencilPair_eq_adjugate_sub_rankOneConic hM₁sym hM₁det hAB₁ hM₁A hM₁B
  dsimp only at hD₁
  let s := dotProduct A₁ (M₁.mulVec B₁)
  let rmr := dotProduct R (M₁.mulVec R)
  have hNeq : (1 : K) • C_d + (-(a₁ * s / M₁.det)) • M₁.adjugate =
      aᵢ • dualPencilPair A_i B_i + (-(a₁ * s / rmr)) • rankOneConic R := by
    dsimp only [R, s, rmr]
    rw [one_smul, hCd, hD₁, smul_sub, smul_smul, smul_smul]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨1, -(a₁ * s / M₁.det), aᵢ, -(a₁ * s / rmr), one_ne_zero,
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha₁ hs) hM₁det), haᵢ,
    neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha₁ hs) hrmr), hNeq, ?_, ?_⟩
  · intro hdet
    have hreg := converse_dual_pencil_regular haᵢ
      (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha₁ hs) hrmr)) hdet
    rw [← hNeq] at hreg
    exact ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1, hreg.2.2.2.2.2.1,
      hreg.2.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2.1⟩
  · intro hdet
    have hcol := converse_dual_pencil_collinear hABi hdet aᵢ (-(a₁ * s / rmr))
    rw [← hNeq] at hcol; exact hcol

/-- **Chasles--Poncelet Range Theorem, Part 1 (Complete Quadrilateral)**: given a regular dual
conic $C_d$, four tangents $t_1, \dots, t_4$ with no three concurrent, opposite vertex pairs
$(A_i, B_i)$, and a regular point conic $M_1$ through $A_1, B_1$ with tangent intersection
$R = (M_1 A_1) \times_3 (M_1 B_1)$, the range $\mathrm{span}(C_d, \mathrm{adj}(M_1))$ yields for
$i \in \{2, 3\}$ either a regular conic through $A_i, B_i$ with tangents concurring at $R$ or a
rank-2 double diagonal $[A_i, B_i]$ when $R$ lies on $[A_i, B_i]$. -/
theorem chasles_dual_net_quadrilateral {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {C_d M₁ : Matrix (Fin 3) (Fin 3) K} (hCsym : C_d.IsSymm) (hCdet : C_d.det ≠ 0)
    {t₁ t₂ t₃ t₄ : Fin 3 → K} (ht₁ : IsOnConic C_d t₁) (ht₂ : IsOnConic C_d t₂)
    (ht₃ : IsOnConic C_d t₃) (ht₄ : IsOnConic C_d t₄) (h123 : Matrix.det ![t₁, t₂, t₃] ≠ 0)
    (h124 : Matrix.det ![t₁, t₂, t₄] ≠ 0) (h134 : Matrix.det ![t₁, t₃, t₄] ≠ 0)
    (h234 : Matrix.det ![t₂, t₃, t₄] ≠ 0) (hM₁sym : M₁.IsSymm) (hM₁det : M₁.det ≠ 0)
    (hM₁A : IsOnConic M₁ (t₁ ⨯₃ t₂)) (hM₁B : IsOnConic M₁ (t₃ ⨯₃ t₄)) :
    let A₁ := t₁ ⨯₃ t₂; let B₁ := t₃ ⨯₃ t₄; let A₂ := t₁ ⨯₃ t₃; let B₂ := t₂ ⨯₃ t₄
    let A₃ := t₁ ⨯₃ t₄; let B₃ := t₂ ⨯₃ t₃; let R := (M₁.mulVec A₁) ⨯₃ (M₁.mulVec B₁)
    (∃ u₂ v₂ α₂ β₂ : K, u₂ ≠ 0 ∧ v₂ ≠ 0 ∧ α₂ ≠ 0 ∧ β₂ ≠ 0 ∧
      let N₂ := u₂ • C_d + v₂ • M₁.adjugate
      N₂ = α₂ • dualPencilPair A₂ B₂ + β₂ • rankOneConic R ∧
      (Matrix.det ![A₂, B₂, R] ≠ 0 →
        N₂.IsSymm ∧ N₂.det ≠ 0 ∧ N₂.adjugate.IsSymm ∧ N₂.adjugate.det ≠ 0 ∧
        IsOnConic N₂.adjugate A₂ ∧ IsOnConic N₂.adjugate B₂ ∧
        dotProduct R (N₂.adjugate.mulVec A₂) = 0 ∧
        dotProduct R (N₂.adjugate.mulVec B₂) = 0) ∧
      (Matrix.det ![A₂, B₂, R] = 0 →
        N₂.det = 0 ∧ ∃ c : K, N₂.adjugate = c • rankOneConic (A₂ ⨯₃ B₂))) ∧
    (∃ u₃ v₃ α₃ β₃ : K, u₃ ≠ 0 ∧ v₃ ≠ 0 ∧ α₃ ≠ 0 ∧ β₃ ≠ 0 ∧
      let N₃ := u₃ • C_d + v₃ • M₁.adjugate
      N₃ = α₃ • dualPencilPair A₃ B₃ + β₃ • rankOneConic R ∧
      (Matrix.det ![A₃, B₃, R] ≠ 0 →
        N₃.IsSymm ∧ N₃.det ≠ 0 ∧ N₃.adjugate.IsSymm ∧ N₃.adjugate.det ≠ 0 ∧
        IsOnConic N₃.adjugate A₃ ∧ IsOnConic N₃.adjugate B₃ ∧
        dotProduct R (N₃.adjugate.mulVec A₃) = 0 ∧
        dotProduct R (N₃.adjugate.mulVec B₃) = 0) ∧
      (Matrix.det ![A₃, B₃, R] = 0 →
        N₃.det = 0 ∧ ∃ c : K, N₃.adjugate = c • rankOneConic (A₃ ⨯₃ B₃))) := by
  intro A₁ B₁ A₂ B₂ A₃ B₃ R
  obtain ⟨hC12, hC13, hne⟩ :=
    dualConic_eq_dualPencilPair_comb h2 hCsym ht₁ ht₂ ht₃ ht₄ h123 h124 h134 h234
  obtain ⟨hα₁, hα₂, hα₁₂⟩ := hne hCdet
  have h132 : Matrix.det ![t₁, t₃, t₂] ≠ 0 := fun hz ↦
    h123 (by rw [det_vec3_eq] at hz ⊢; linear_combination -hz)
  have h142 : Matrix.det ![t₁, t₄, t₂] ≠ 0 := fun hz ↦
    h124 (by rw [det_vec3_eq] at hz ⊢; linear_combination -hz)
  exact ⟨chasles_dual_net_eliminate hM₁sym hM₁det (cross_quad_opp_ne_zero h123 h134)
      (cross_quad_opp_ne_zero h132 h124) hM₁A hM₁B hα₁ hα₂ hC12,
    chasles_dual_net_eliminate hM₁sym hM₁det (cross_quad_opp_ne_zero h123 h134)
      (cross_quad_opp_ne_zero h142 h123) hM₁A hM₁B hα₁₂ hα₂ hC13⟩

/-- Exact tangent-limit identity for a symmetric dual conic $C_d$ contacting $\tau$ at
$Q = C_d \tau$ and tangent to $t_3, t_4$:
$\delta\, \mathrm{dualPencilPair}(Q, S) = \delta^2\, C_d + (t_3 \cdot C_d t_4)\,
\mathrm{dualPencilPair}(\tau \times_3 t_3, \tau \times_3 t_4)$. -/
theorem tangent_limit_dualPencilPair_identity {K : Type*} [Field K]
    {C_d : Matrix (Fin 3) (Fin 3) K} (hCsym : C_d.IsSymm) {τ t₃ t₄ : Fin 3 → K}
    (hτ : IsOnConic C_d τ) (ht₃ : IsOnConic C_d t₃) (ht₄ : IsOnConic C_d t₄)
    (hδ : Matrix.det ![τ, t₃, t₄] ≠ 0) :
    let Q := C_d.mulVec τ; let A₁ := τ ⨯₃ t₃; let B₁ := τ ⨯₃ t₄; let S := t₃ ⨯₃ t₄
    let δ := Matrix.det ![τ, t₃, t₄]
    δ • dualPencilPair Q S =
      δ ^ 2 • C_d + dotProduct t₃ (C_d.mulVec t₄) • dualPencilPair A₁ B₁ := by
  intro Q A₁ B₁ S δ
  let P : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![τ, t₃, t₄])ᵀ
  have hPdet : P.det ≠ 0 := by rw [Matrix.det_transpose]; exact hδ
  rw [← sub_eq_zero, ← det_conj_eq_zero_iff hPdet, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, transpose_mul_dualPencilPair_mul,
    transpose_mul_dualPencilPair_mul]
  have hPtQ : Pᵀ.mulVec Q = ![0, dotProduct τ (C_d.mulVec t₃), dotProduct τ (C_d.mulVec t₄)] := by
    ext i; fin_cases i
    · simpa [P, Q, mulVec, dotProduct, Fin.sum_univ_three] using isOnConic_iff.mp hτ
    · simpa [P, Q, mulVec, dotProduct, Fin.sum_univ_three] using dot_symm_mulVec' hCsym t₃ τ
    · simpa [P, Q, mulVec, dotProduct, Fin.sum_univ_three] using dot_symm_mulVec' hCsym t₄ τ
  have hPtS : Pᵀ.mulVec S = ![δ, 0, 0] := by
    rw [show Pᵀ.mulVec S = _ from basis_transpose_mulVec_cross τ t₃ t₄ t₃ t₄]
    ext i; fin_cases i <;> simp [δ, det_vec3_eq] <;> ring
  have hPtA₁ : Pᵀ.mulVec A₁ = ![0, 0, δ] := by
    rw [show Pᵀ.mulVec A₁ = _ from basis_transpose_mulVec_cross τ t₃ t₄ τ t₃]
    ext i; fin_cases i <;> simp [δ, det_vec3_eq] <;> ring
  have hPtB₁ : Pᵀ.mulVec B₁ = ![0, -δ, 0] := by
    rw [show Pᵀ.mulVec B₁ = _ from basis_transpose_mulVec_cross τ t₃ t₄ τ t₄]
    ext i; fin_cases i <;> simp [δ, det_vec3_eq] <;> ring
  rw [hPtQ, hPtS, hPtA₁, hPtB₁]
  have hM : (Pᵀ * C_d * P) 0 0 = 0 ∧ (Pᵀ * C_d * P) 1 1 = 0 ∧ (Pᵀ * C_d * P) 2 2 = 0 ∧
      (Pᵀ * C_d * P) 0 1 = dotProduct τ (C_d.mulVec t₃) ∧
      (Pᵀ * C_d * P) 1 0 = dotProduct τ (C_d.mulVec t₃) ∧
      (Pᵀ * C_d * P) 0 2 = dotProduct τ (C_d.mulVec t₄) ∧
      (Pᵀ * C_d * P) 2 0 = dotProduct τ (C_d.mulVec t₄) ∧
      (Pᵀ * C_d * P) 1 2 = dotProduct t₃ (C_d.mulVec t₄) ∧
      (Pᵀ * C_d * P) 2 1 = dotProduct t₃ (C_d.mulVec t₄) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [P, conj_basis_entry]
    · exact isOnConic_iff.mp hτ
    · exact isOnConic_iff.mp ht₃
    · exact isOnConic_iff.mp ht₄
    · rfl
    · exact dot_symm_mulVec' hCsym t₃ τ
    · rfl
    · exact dot_symm_mulVec' hCsym t₄ τ
    · rfl
    · exact dot_symm_mulVec' hCsym t₄ t₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hM, dualPencilPair_apply,
      smul_eq_mul] <;> ring

/-- **Chasles--Poncelet Range Theorem, Part 2 (Tangent Limit)**: for $\tau$ touching $C_d$ at
$Q = C_d \tau$ and tangents $t_3, t_4$ ($\det[\tau, t_3, t_4] \ne 0$), any regular point conic
$M_1$ through $A_1 = \tau \times_3 t_3$ and $B_1 = \tau \times_3 t_4$ produces a dual conic in
$\mathrm{span}(C_d, \mathrm{adj}(M_1))$ with the regular tangency or double-diagonal conclusion
for $(Q, t_3 \times_3 t_4)$. -/
theorem chasles_dual_net_tangent_limit {K : Type*} [Field K]
    {C_d M₁ : Matrix (Fin 3) (Fin 3) K} (hCsym : C_d.IsSymm) (hCdet : C_d.det ≠ 0)
    {τ t₃ t₄ : Fin 3 → K} (hτ : IsOnConic C_d τ) (ht₃ : IsOnConic C_d t₃)
    (ht₄ : IsOnConic C_d t₄) (hδ : Matrix.det ![τ, t₃, t₄] ≠ 0)
    (hM₁sym : M₁.IsSymm) (hM₁det : M₁.det ≠ 0)
    (hM₁A : IsOnConic M₁ (τ ⨯₃ t₃)) (hM₁B : IsOnConic M₁ (τ ⨯₃ t₄)) :
    let Q := C_d.mulVec τ; let A₁ := τ ⨯₃ t₃; let B₁ := τ ⨯₃ t₄; let S := t₃ ⨯₃ t₄
    let R := (M₁.mulVec A₁) ⨯₃ (M₁.mulVec B₁)
    ∃ u₂ v₂ α₂ β₂ : K, u₂ ≠ 0 ∧ v₂ ≠ 0 ∧ α₂ ≠ 0 ∧ β₂ ≠ 0 ∧
      let N₂ := u₂ • C_d + v₂ • M₁.adjugate
      N₂ = α₂ • dualPencilPair Q S + β₂ • rankOneConic R ∧
      (Matrix.det ![Q, S, R] ≠ 0 →
        N₂.IsSymm ∧ N₂.det ≠ 0 ∧ N₂.adjugate.IsSymm ∧ N₂.adjugate.det ≠ 0 ∧
        IsOnConic N₂.adjugate Q ∧ IsOnConic N₂.adjugate S ∧
        dotProduct R (N₂.adjugate.mulVec Q) = 0 ∧
        dotProduct R (N₂.adjugate.mulVec S) = 0) ∧
      (Matrix.det ![Q, S, R] = 0 →
        N₂.det = 0 ∧ ∃ c : K, N₂.adjugate = c • rankOneConic (Q ⨯₃ S)) := by
  intro Q A₁ B₁ S R
  let δ := Matrix.det ![τ, t₃, t₄]; let c₃₄ := dotProduct t₃ (C_d.mulVec t₄)
  have hid := tangent_limit_dualPencilPair_identity hCsym hτ ht₃ ht₄ hδ
  dsimp only at hid
  have hc₃₄ : c₃₄ ≠ 0 := by
    intro h0
    have hCd_eq : C_d = δ⁻¹ • dualPencilPair Q S := by
      have hid' : δ • dualPencilPair Q S = δ ^ 2 • C_d := by
        simpa only [c₃₄, h0, zero_smul, add_zero] using hid
      calc
        C_d = (δ ^ 2)⁻¹ • (δ ^ 2 • C_d) := by
          rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hδ), one_smul]
        _ = (δ ^ 2)⁻¹ • (δ • dualPencilPair Q S) := by rw [hid']
        _ = δ⁻¹ • dualPencilPair Q S := by rw [smul_smul]; congr 1; field_simp
    exact hCdet (by rw [hCd_eq, Matrix.det_smul, dualPencilPair_det, mul_zero])
  have hτ_ne : τ ≠ 0 := fun h0 ↦ hδ (by simp [h0, det_vec3_eq])
  have hAB₁ : A₁ ⨯₃ B₁ ≠ 0 := by
    dsimp only [A₁, B₁]; rw [cross_double_eq_det]; exact smul_ne_zero hδ hτ_ne
  have hQS : Q ⨯₃ S ≠ 0 := by
    intro h0
    have hS_ne : S ≠ 0 := fun hS0 ↦ hδ (by
      rw [← dot_cross_eq_det]; change dotProduct τ S = 0; rw [hS0, dotProduct_zero])
    obtain ⟨k, hk⟩ := vec_eq_smul_of_cross_eq_zero hS_ne h0
    have hτQ : dotProduct τ Q = 0 := isOnConic_iff.mp hτ
    rw [hk, dotProduct_smul, smul_eq_mul, dot_cross_eq_det] at hτQ
    rw [(mul_eq_zero.mp hτQ).resolve_right hδ, zero_smul] at hk
    exact hτ_ne (mulVec_eq_zero_of_det_ne_zero' hCdet hk)
  obtain ⟨hs, hrmr, _⟩ := dual_decomposition_nonvanishing hM₁sym hM₁det hAB₁ hM₁A hM₁B
  have hD₁ := dualPencilPair_eq_adjugate_sub_rankOneConic hM₁sym hM₁det hAB₁ hM₁A hM₁B
  dsimp only at hD₁
  let s := dotProduct A₁ (M₁.mulVec B₁); let rmr := dotProduct R (M₁.mulVec R)
  have hNeq : δ ^ 2 • C_d + (c₃₄ * s / M₁.det) • M₁.adjugate =
      δ • dualPencilPair Q S + (c₃₄ * s / rmr) • rankOneConic R := by
    have hstep : δ • dualPencilPair Q S =
        δ ^ 2 • C_d + (c₃₄ * s / M₁.det) • M₁.adjugate - (c₃₄ * s / rmr) • rankOneConic R := by
      rw [hid, hD₁, smul_sub, smul_smul, smul_smul]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    ext i j; have hij := congrFun (congrFun hstep i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at hij ⊢; linear_combination -hij
  refine ⟨δ ^ 2, c₃₄ * s / M₁.det, δ, c₃₄ * s / rmr, pow_ne_zero 2 hδ,
    div_ne_zero (mul_ne_zero hc₃₄ hs) hM₁det, hδ, div_ne_zero (mul_ne_zero hc₃₄ hs) hrmr,
    hNeq, ?_, ?_⟩
  · intro hdet
    have hreg := converse_dual_pencil_regular hδ (div_ne_zero (mul_ne_zero hc₃₄ hs) hrmr) hdet
    rw [← hNeq] at hreg
    exact ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, hreg.2.2.2.2.1, hreg.2.2.2.2.2.1,
      hreg.2.2.2.2.2.2.1, hreg.2.2.2.2.2.2.2.1⟩
  · intro hdet
    have hcol := converse_dual_pencil_collinear hQS hdet δ (c₃₄ * s / rmr)
    rw [← hNeq] at hcol; exact hcol

end ChaslesPonceletRange

section ConfocalSpecialization

/-- Decomposition of a confocal dual conic matrix into base conic plus $k$ times the circular-points
dual conic: $\mathrm{diag}(a^2 + k, b^2 + k, -1) = \mathrm{diag}(a^2, b^2, -1) +
k\, \mathrm{diag}(1, 1, 0)$. -/
theorem confocalDual_eq_add_smul (a b k : ℝ) :
    Matrix.diagonal ![a ^ 2 + k, b ^ 2 + k, -1] =
      Matrix.diagonal ![a ^ 2, b ^ 2, -1] + k • Matrix.diagonal ![1, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- Exact adjugate of the confocal dual conic matrix $\mathrm{diag}(a^2 + k, b^2 + k, -1)$. -/
theorem confocalDual_adjugate (a b k : ℝ) :
    (Matrix.diagonal ![a ^ 2 + k, b ^ 2 + k, -1]).adjugate =
      Matrix.diagonal ![-(b ^ 2 + k), -(a ^ 2 + k), (a ^ 2 + k) * (b ^ 2 + k)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_three, Matrix.diagonal]

/-- Non-degenerate confocal dual-point adjugate identity for $k \ne -a^2, -b^2$. -/
theorem confocalDual_adjugate_regular {a b k : ℝ} (ha : a ^ 2 + k ≠ 0) (hb : b ^ 2 + k ≠ 0) :
    (Matrix.diagonal ![a ^ 2 + k, b ^ 2 + k, -1]).adjugate =
      -((a ^ 2 + k) * (b ^ 2 + k)) • Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1] := by
  rw [confocalDual_adjugate]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal] <;> field_simp <;> ring

/-- Evaluation of the confocal point conic $\mathrm{diag}(1/(a^2+k), 1/(b^2+k), -1)$ on
$\iota(p) = (p_0, p_1, 1)$. -/
theorem isOnConic_confocalPoint_affineToProj_iff (a b k : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) (affineToProj p) ↔
      p 0 ^ 2 / (a ^ 2 + k) + p 1 ^ 2 / (b ^ 2 + k) = 1 := by
  have hval : dotProduct (affineToProj p)
      ((Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]).mulVec (affineToProj p)) =
      p 0 ^ 2 / (a ^ 2 + k) + p 1 ^ 2 / (b ^ 2 + k) - 1 := by
    simp [mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal, affineToProj_def]
    ring
  rw [isOnConic_iff, hval, sub_eq_zero]

/-- Adjugate of the degenerate confocal dual conic at $k = -a^2$ ($y$-axis $x^2 = 0$). -/
theorem confocalDual_adjugate_neg_fst_sq (a b : ℝ) :
    (Matrix.diagonal ![a ^ 2 + (-a ^ 2), b ^ 2 + (-a ^ 2), -1]).adjugate =
      (a ^ 2 - b ^ 2) • rankOneConic ![1, 0, 0] := by
  rw [confocalDual_adjugate]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, rankOneConic_apply]; ring

/-- Adjugate of the degenerate confocal dual conic at $k = -b^2$ ($x$-axis $y^2 = 0$). -/
theorem confocalDual_adjugate_neg_snd_sq (a b : ℝ) :
    (Matrix.diagonal ![a ^ 2 + (-b ^ 2), b ^ 2 + (-b ^ 2), -1]).adjugate =
      (b ^ 2 - a ^ 2) • rankOneConic ![0, 1, 0] := by
  rw [confocalDual_adjugate]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, rankOneConic_apply]; ring

/-- Adjugate of the circular-points rank-2 dual conic $\mathrm{diag}(1, 1, 0)$
(line at $\infty$). -/
theorem circularPointsDual_adjugate :
    (Matrix.diagonal ![1, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).adjugate = rankOneConic ![0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjugate_fin_three, Matrix.diagonal, rankOneConic_apply]

/-- Classification of every nonzero conic in the confocal dual pencil spanned by distinct
confocal conics $(k_0, k_1)$: regular confocal conic $D(k)$, degenerate focal pair at $k = -a^2$
or $-b^2$ (axes $x^2 = 0$ or $y^2 = 0$), or circular-points dual conic $\mathrm{diag}(1, 1, 0)$
(line at infinity $z^2 = 0$). -/
theorem confocal_dual_pencil_classification {a b k₀ k₁ u v : ℝ} (hk : k₀ ≠ k₁)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    let N := u • Matrix.diagonal ![a ^ 2 + k₀, b ^ 2 + k₀, -1] +
      v • Matrix.diagonal ![a ^ 2 + k₁, b ^ 2 + k₁, -1]
    (∃ k c : ℝ, c ≠ 0 ∧ k ≠ -a ^ 2 ∧ k ≠ -b ^ 2 ∧
      N = c • Matrix.diagonal ![a ^ 2 + k, b ^ 2 + k, -1] ∧ N.det ≠ 0 ∧
      N.adjugate = -(c ^ 2 * (a ^ 2 + k) * (b ^ 2 + k)) •
        Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) ∨
    (∃ c : ℝ, c ≠ 0 ∧
      N = c • Matrix.diagonal ![a ^ 2 + (-a ^ 2), b ^ 2 + (-a ^ 2), -1] ∧
      N.det = 0 ∧ N.adjugate = (c ^ 2 * (a ^ 2 - b ^ 2)) • rankOneConic ![1, 0, 0]) ∨
    (∃ c : ℝ, c ≠ 0 ∧
      N = c • Matrix.diagonal ![a ^ 2 + (-b ^ 2), b ^ 2 + (-b ^ 2), -1] ∧
      N.det = 0 ∧ N.adjugate = (c ^ 2 * (b ^ 2 - a ^ 2)) • rankOneConic ![0, 1, 0]) ∨
    (∃ c : ℝ, c ≠ 0 ∧ N = c • Matrix.diagonal ![1, 1, 0] ∧
      N.det = 0 ∧ N.adjugate = c ^ 2 • rankOneConic ![0, 0, 1]) := by
  intro N
  by_cases huv_sum : u + v = 0
  · right; right; right
    have hu : u ≠ 0 := huv.elim id fun hv hu0 ↦ hv (by linarith)
    have hNeq : N = (u * (k₀ - k₁)) • Matrix.diagonal ![1, 1, 0] := by
      have hv : v = -u := by linarith
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.diagonal, hv] <;> ring
    refine ⟨u * (k₀ - k₁), mul_ne_zero hu (sub_ne_zero.mpr hk), hNeq, ?_, ?_⟩
    · rw [hNeq, Matrix.det_smul, Matrix.det_diagonal]; simp [Fin.prod_univ_three]
    · rw [hNeq, adjugate_smul]
      simp only [Fintype.card_fin, Nat.add_one_sub_one, circularPointsDual_adjugate]
  · let k := (u * k₀ + v * k₁) / (u + v)
    have hNeq : N = (u + v) • Matrix.diagonal ![a ^ 2 + k, b ^ 2 + k, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.diagonal, k] <;> field_simp <;> ring
    by_cases hka : k = -a ^ 2
    · right; left
      refine ⟨u + v, huv_sum, by simpa only [hka] using hNeq, ?_, ?_⟩
      · rw [hNeq, hka, Matrix.det_smul, Matrix.det_diagonal]; simp [Fin.prod_univ_three]
      · rw [hNeq, hka, adjugate_smul]
        simp only [Fintype.card_fin, Nat.add_one_sub_one,
          confocalDual_adjugate_neg_fst_sq, smul_smul]
    · by_cases hkb : k = -b ^ 2
      · right; right; left
        refine ⟨u + v, huv_sum, by simpa only [hkb] using hNeq, ?_, ?_⟩
        · rw [hNeq, hkb, Matrix.det_smul, Matrix.det_diagonal]; simp [Fin.prod_univ_three]
        · rw [hNeq, hkb, adjugate_smul]
          simp only [Fintype.card_fin, Nat.add_one_sub_one,
            confocalDual_adjugate_neg_snd_sq, smul_smul]
      · left
        have ha : a ^ 2 + k ≠ 0 := fun h ↦ hka (by linarith)
        have hb : b ^ 2 + k ≠ 0 := fun h ↦ hkb (by linarith)
        refine ⟨k, u + v, huv_sum, hka, hkb, hNeq, ?_, ?_⟩
        · rw [hNeq, Matrix.det_smul, Matrix.det_diagonal]
          simp only [Fin.prod_univ_three, Matrix.cons_val]
          exact mul_ne_zero (pow_ne_zero 3 huv_sum) (mul_ne_zero (mul_ne_zero ha hb) (by norm_num))
        · rw [hNeq, adjugate_smul]
          simp only [Fintype.card_fin, Nat.add_one_sub_one, confocalDual_adjugate_regular ha hb,
            smul_smul]
          congr 1; ring

private lemma confocal_degenerate_pair_incidence {X Y R axis : Fin 3 → ℝ} {α β m : ℝ}
    (hXY : X ⨯₃ Y ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hm : m ≠ 0)
    (hNdet : (α • dualPencilPair X Y + β • rankOneConic R).det = 0)
    (hAdj : (α • dualPencilPair X Y + β • rankOneConic R).adjugate = m • rankOneConic axis) :
    IsOnConic (rankOneConic axis) X ∧ IsOnConic (rankOneConic axis) Y := by
  have hdetXYR : Matrix.det ![X, Y, R] = 0 := by
    rw [det_smul_dualPencilPair_add_smul_rankOneConic] at hNdet
    by_contra hnz
    exact absurd hNdet (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα) hβ)
      (pow_ne_zero 2 hnz)))
  obtain ⟨_, c₀, hc₀⟩ := converse_dual_pencil_collinear hXY hdetXYR α β
  have hM_eq : m • rankOneConic axis = c₀ • rankOneConic (X ⨯₃ Y) := by rw [← hAdj, hc₀]
  have hX0 : IsOnConic (rankOneConic (X ⨯₃ Y)) X := by
    rw [isOnConic_rankOneConic_iff, dot_self_cross]
  have hY0 : IsOnConic (rankOneConic (X ⨯₃ Y)) Y := by
    rw [isOnConic_rankOneConic_iff, dot_cross_self]
  exact ⟨(isOnConic_smul_matrix_iff hm).mp (hM_eq ▸ isOnConic_smul_matrix c₀ hX0),
    (isOnConic_smul_matrix_iff hm).mp (hM_eq ▸ isOnConic_smul_matrix c₀ hY0)⟩

private lemma confocal_pencil_point_incidence {a b k_c k_e : ℝ} (hab : a ^ 2 ≠ b ^ 2)
    (hkce : k_c ≠ k_e) (ha_e : a ^ 2 + k_e ≠ 0) (hb_e : b ^ 2 + k_e ≠ 0)
    {X Y R : Fin 3 → ℝ} (hXY : X ⨯₃ Y ≠ 0) {u v α β : ℝ} (hu : u ≠ 0)
    (hα : α ≠ 0) (hβ : β ≠ 0)
    (hNeq : u • Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1] +
        v • (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]).adjugate =
      α • dualPencilPair X Y + β • rankOneConic R) :
    (∃ k : ℝ, k ≠ -a ^ 2 ∧ k ≠ -b ^ 2 ∧
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) X ∧
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) Y) ∨
    (IsOnConic (rankOneConic ![1, 0, 0]) X ∧ IsOnConic (rankOneConic ![1, 0, 0]) Y) ∨
    (IsOnConic (rankOneConic ![0, 1, 0]) X ∧ IsOnConic (rankOneConic ![0, 1, 0]) Y) ∨
    (IsOnConic (rankOneConic ![0, 0, 1]) X ∧ IsOnConic (rankOneConic ![0, 0, 1]) Y) := by
  have hMe_adj : (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]).adjugate =
      -(1 / ((a ^ 2 + k_e) * (b ^ 2 + k_e))) • Matrix.diagonal ![a ^ 2 + k_e, b ^ 2 + k_e, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_three, Matrix.diagonal] <;>
      field_simp
  let v' := -(v * (1 / ((a ^ 2 + k_e) * (b ^ 2 + k_e))))
  have hNcomb : u • Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1] +
      v' • Matrix.diagonal ![a ^ 2 + k_e, b ^ 2 + k_e, -1] =
      α • dualPencilPair X Y + β • rankOneConic R := by
    simpa only [v', hMe_adj, smul_neg, neg_smul, smul_smul] using hNeq
  rcases confocal_dual_pencil_classification (a := a) (b := b) hkce (Or.inl hu) with
    ⟨k, c, hc, hka, hkb, _, hNdet, hNadj⟩ | ⟨c, hc, _, hNdet, hNadj⟩ |
    ⟨c, hc, _, hNdet, hNadj⟩ | ⟨c, hc, _, hNdet, hNadj⟩
  · left
    have hdetXYR : Matrix.det ![X, Y, R] ≠ 0 := fun hz ↦ hNdet (by
      rw [hNcomb, det_smul_dualPencilPair_add_smul_rankOneConic, hz]; ring)
    have hreg := converse_dual_pencil_regular hα hβ hdetXYR
    have hNadj' : (α • dualPencilPair X Y + β • rankOneConic R).adjugate =
        -(c ^ 2 * (a ^ 2 + k) * (b ^ 2 + k)) •
          Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1] := by rw [← hNcomb]; exact hNadj
    have hμ : -(c ^ 2 * (a ^ 2 + k) * (b ^ 2 + k)) ≠ 0 := by
      refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc) ?_) ?_) <;>
        intro h <;> [exact hka (by linarith); exact hkb (by linarith)]
    exact ⟨k, hka, hkb, (isOnConic_smul_matrix_iff hμ).mp (hNadj' ▸ hreg.2.2.2.2.1),
      (isOnConic_smul_matrix_iff hμ).mp (hNadj' ▸ hreg.2.2.2.2.2.1)⟩
  · exact Or.inr (Or.inl (confocal_degenerate_pair_incidence hXY hα hβ
      (mul_ne_zero (pow_ne_zero 2 hc) (sub_ne_zero.mpr hab)) (hNcomb ▸ hNdet) (hNcomb ▸ hNadj)))
  · exact Or.inr (Or.inr (Or.inl (confocal_degenerate_pair_incidence hXY hα hβ
      (mul_ne_zero (pow_ne_zero 2 hc) (sub_ne_zero.mpr hab.symm))
      (hNcomb ▸ hNdet) (hNcomb ▸ hNadj))))
  · exact Or.inr (Or.inr (Or.inr (confocal_degenerate_pair_incidence hXY hα hβ (pow_ne_zero 2 hc)
      (hNcomb ▸ hNdet) (hNcomb ▸ hNadj))))

/-- **Confocal Quadrilateral Opposite-Pairs Theorem**: if $t_1, \dots, t_4$ are tangents (no three
concurrent) to a regular confocal conic $c$ ($k_c$) whose first opposite pair lies on a distinct
regular confocal conic $e$ ($k_e$), then each of $(A_2, B_2)$ and $(A_3, B_3)$ lies on a common
confocal conic of the family, a coordinate symmetry axis, or the line at infinity. -/
theorem confocal_quadrilateral_opposite_pairs {a b k_c k_e : ℝ} (hab : a ^ 2 ≠ b ^ 2)
    (hkce : k_c ≠ k_e) (ha_c : a ^ 2 + k_c ≠ 0) (hb_c : b ^ 2 + k_c ≠ 0)
    (ha_e : a ^ 2 + k_e ≠ 0) (hb_e : b ^ 2 + k_e ≠ 0) {t₁ t₂ t₃ t₄ : Fin 3 → ℝ}
    (ht₁ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₁)
    (ht₂ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₂)
    (ht₃ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₃)
    (ht₄ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₄)
    (h123 : Matrix.det ![t₁, t₂, t₃] ≠ 0) (h124 : Matrix.det ![t₁, t₂, t₄] ≠ 0)
    (h134 : Matrix.det ![t₁, t₃, t₄] ≠ 0) (h234 : Matrix.det ![t₂, t₃, t₄] ≠ 0)
    (hA₁ : IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]) (t₁ ⨯₃ t₂))
    (hB₁ : IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]) (t₃ ⨯₃ t₄)) :
    let A₂ := t₁ ⨯₃ t₃; let B₂ := t₂ ⨯₃ t₄; let A₃ := t₁ ⨯₃ t₄; let B₃ := t₂ ⨯₃ t₃
    ((∃ k : ℝ, k ≠ -a ^ 2 ∧ k ≠ -b ^ 2 ∧
        IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) A₂ ∧
        IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) B₂) ∨
      (IsOnConic (rankOneConic ![1, 0, 0]) A₂ ∧ IsOnConic (rankOneConic ![1, 0, 0]) B₂) ∨
      (IsOnConic (rankOneConic ![0, 1, 0]) A₂ ∧ IsOnConic (rankOneConic ![0, 1, 0]) B₂) ∨
      (IsOnConic (rankOneConic ![0, 0, 1]) A₂ ∧ IsOnConic (rankOneConic ![0, 0, 1]) B₂)) ∧
    ((∃ k : ℝ, k ≠ -a ^ 2 ∧ k ≠ -b ^ 2 ∧
        IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) A₃ ∧
        IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) B₃) ∨
      (IsOnConic (rankOneConic ![1, 0, 0]) A₃ ∧ IsOnConic (rankOneConic ![1, 0, 0]) B₃) ∨
      (IsOnConic (rankOneConic ![0, 1, 0]) A₃ ∧ IsOnConic (rankOneConic ![0, 1, 0]) B₃) ∨
      (IsOnConic (rankOneConic ![0, 0, 1]) A₃ ∧ IsOnConic (rankOneConic ![0, 0, 1]) B₃)) := by
  let C_d := Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]
  let M₁ := Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]
  have hCdet : C_d.det ≠ 0 := by
    rw [Matrix.det_diagonal]; simp only [Fin.prod_univ_three, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero ha_c hb_c) (by norm_num)
  have hM₁det : M₁.det ≠ 0 := by
    rw [Matrix.det_diagonal]; simp only [Fin.prod_univ_three, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero (one_div_ne_zero ha_e) (one_div_ne_zero hb_e)) (by norm_num)
  obtain ⟨⟨u₂, v₂, α₂, β₂, hu₂, _, hα₂, hβ₂, hN₂, _, _⟩,
      ⟨u₃, v₃, α₃, β₃, hu₃, _, hα₃, hβ₃, hN₃, _, _⟩⟩ :=
    chasles_dual_net_quadrilateral (K := ℝ) (by norm_num) (Matrix.isSymm_diagonal _) hCdet
      ht₁ ht₂ ht₃ ht₄ h123 h124 h134 h234 (Matrix.isSymm_diagonal _) hM₁det hA₁ hB₁
  have h132 : Matrix.det ![t₁, t₃, t₂] ≠ 0 := fun hz ↦ h123 (by rw [det_vec3_eq] at hz ⊢; linarith)
  have h142 : Matrix.det ![t₁, t₄, t₂] ≠ 0 := fun hz ↦ h124 (by rw [det_vec3_eq] at hz ⊢; linarith)
  exact ⟨confocal_pencil_point_incidence hab hkce ha_e hb_e (cross_quad_opp_ne_zero h132 h124)
      hu₂ hα₂ hβ₂ hN₂,
    confocal_pencil_point_incidence hab hkce ha_e hb_e (cross_quad_opp_ne_zero h142 h123)
      hu₃ hα₃ hβ₃ hN₃⟩

/-- Affine finite-points specialization of `confocal_quadrilateral_opposite_pairs`. -/
theorem confocal_quadrilateral_opposite_pairs_affine {a b k_c k_e : ℝ} (hab : a ^ 2 ≠ b ^ 2)
    (hkce : k_c ≠ k_e) (ha_c : a ^ 2 + k_c ≠ 0) (hb_c : b ^ 2 + k_c ≠ 0)
    (ha_e : a ^ 2 + k_e ≠ 0) (hb_e : b ^ 2 + k_e ≠ 0) {p₁ q₁ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ 0 ^ 2 / (a ^ 2 + k_e) + p₁ 1 ^ 2 / (b ^ 2 + k_e) = 1)
    (hq₁ : q₁ 0 ^ 2 / (a ^ 2 + k_e) + q₁ 1 ^ 2 / (b ^ 2 + k_e) = 1)
    {t₁ t₂ t₃ t₄ : Fin 3 → ℝ}
    (ht₁ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₁)
    (ht₂ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₂)
    (ht₃ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₃)
    (ht₄ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₄)
    (hp₁t₁ : dotProduct t₁ (affineToProj p₁) = 0) (hp₁t₂ : dotProduct t₂ (affineToProj p₁) = 0)
    (hq₁t₃ : dotProduct t₃ (affineToProj q₁) = 0) (hq₁t₄ : dotProduct t₄ (affineToProj q₁) = 0)
    (h123 : Matrix.det ![t₁, t₂, t₃] ≠ 0) (h124 : Matrix.det ![t₁, t₂, t₄] ≠ 0)
    (h134 : Matrix.det ![t₁, t₃, t₄] ≠ 0) (h234 : Matrix.det ![t₂, t₃, t₄] ≠ 0) :
    let A₂ := t₁ ⨯₃ t₃; let B₂ := t₂ ⨯₃ t₄; let A₃ := t₁ ⨯₃ t₄; let B₃ := t₂ ⨯₃ t₃
    ((∃ k : ℝ, k ≠ -a ^ 2 ∧ k ≠ -b ^ 2 ∧
        IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) A₂ ∧
        IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) B₂) ∨
      (IsOnConic (rankOneConic ![1, 0, 0]) A₂ ∧ IsOnConic (rankOneConic ![1, 0, 0]) B₂) ∨
      (IsOnConic (rankOneConic ![0, 1, 0]) A₂ ∧ IsOnConic (rankOneConic ![0, 1, 0]) B₂) ∨
      (IsOnConic (rankOneConic ![0, 0, 1]) A₂ ∧ IsOnConic (rankOneConic ![0, 0, 1]) B₂)) ∧
    ((∃ k : ℝ, k ≠ -a ^ 2 ∧ k ≠ -b ^ 2 ∧
        IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) A₃ ∧
        IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) B₃) ∨
      (IsOnConic (rankOneConic ![1, 0, 0]) A₃ ∧ IsOnConic (rankOneConic ![1, 0, 0]) B₃) ∨
      (IsOnConic (rankOneConic ![0, 1, 0]) A₃ ∧ IsOnConic (rankOneConic ![0, 1, 0]) B₃) ∨
      (IsOnConic (rankOneConic ![0, 0, 1]) A₃ ∧ IsOnConic (rankOneConic ![0, 0, 1]) B₃)) := by
  have hc₁₂ : t₁ ⨯₃ t₂ ≠ 0 := fun h0 ↦ h123 (by rw [← cross_dot_eq_det, h0, zero_dotProduct])
  have hc₃₄ : t₃ ⨯₃ t₄ ≠ 0 := fun h0 ↦ h134 (by rw [← dot_cross_eq_det, h0, dotProduct_zero])
  obtain ⟨c₁, _, hc₁⟩ := exists_ne_zero_smul_eq_cross (affineToProj_ne_zero p₁) hc₁₂ hp₁t₁ hp₁t₂
  obtain ⟨c₂, _, hc₂⟩ := exists_ne_zero_smul_eq_cross (affineToProj_ne_zero q₁) hc₃₄ hq₁t₃ hq₁t₄
  have hA₁ :
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]) (t₁ ⨯₃ t₂) := by
    rw [hc₁]
    exact isOnConic_smul c₁ ((isOnConic_confocalPoint_affineToProj_iff a b k_e p₁).mpr hp₁)
  have hB₁ :
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]) (t₃ ⨯₃ t₄) := by
    rw [hc₂]
    exact isOnConic_smul c₂ ((isOnConic_confocalPoint_affineToProj_iff a b k_e q₁).mpr hq₁)
  exact confocal_quadrilateral_opposite_pairs hab hkce ha_c hb_c ha_e hb_e ht₁ ht₂ ht₃ ht₄
    h123 h124 h134 h234 hA₁ hB₁

/-- **Confocal Tangent-Limit Pair Theorem**: for $\tau$ touching confocal conic $c$ ($k_c$) at
$Q = C_d \tau$ and tangents $t_3, t_4$ ($\det[\tau, t_3, t_4] \ne 0$) with $\tau \times_3 t_3,
\tau \times_3 t_4$ on $e$ ($k_e$), $(Q, t_3 \times_3 t_4)$ lies on a common confocal conic,
symmetry axis, or line at infinity. -/
theorem confocal_tangent_limit_pair {a b k_c k_e : ℝ} (hab : a ^ 2 ≠ b ^ 2) (hkce : k_c ≠ k_e)
    (ha_c : a ^ 2 + k_c ≠ 0) (hb_c : b ^ 2 + k_c ≠ 0) (ha_e : a ^ 2 + k_e ≠ 0)
    (hb_e : b ^ 2 + k_e ≠ 0) {τ t₃ t₄ : Fin 3 → ℝ}
    (hτ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) τ)
    (ht₃ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₃)
    (ht₄ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₄)
    (hδ : Matrix.det ![τ, t₃, t₄] ≠ 0)
    (hA₁ : IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]) (τ ⨯₃ t₃))
    (hB₁ : IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]) (τ ⨯₃ t₄)) :
    let Q := (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]).mulVec τ; let S := t₃ ⨯₃ t₄
    (∃ k : ℝ, k ≠ -a ^ 2 ∧ k ≠ -b ^ 2 ∧
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) Q ∧
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) S) ∨
    (IsOnConic (rankOneConic ![1, 0, 0]) Q ∧ IsOnConic (rankOneConic ![1, 0, 0]) S) ∨
    (IsOnConic (rankOneConic ![0, 1, 0]) Q ∧ IsOnConic (rankOneConic ![0, 1, 0]) S) ∨
    (IsOnConic (rankOneConic ![0, 0, 1]) Q ∧ IsOnConic (rankOneConic ![0, 0, 1]) S) := by
  intro Q S
  let C_d := Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]
  let M₁ := Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]
  have hCdet : C_d.det ≠ 0 := by
    rw [Matrix.det_diagonal]; simp only [Fin.prod_univ_three, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero ha_c hb_c) (by norm_num)
  have hM₁det : M₁.det ≠ 0 := by
    rw [Matrix.det_diagonal]; simp only [Fin.prod_univ_three, Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero (one_div_ne_zero ha_e) (one_div_ne_zero hb_e)) (by norm_num)
  obtain ⟨u₂, v₂, α₂, β₂, hu₂, _, hα₂, hβ₂, hN₂, _, _⟩ :=
    chasles_dual_net_tangent_limit (Matrix.isSymm_diagonal _) hCdet hτ ht₃ ht₄ hδ
      (Matrix.isSymm_diagonal _) hM₁det hA₁ hB₁
  have hQS : Q ⨯₃ S ≠ 0 := by
    intro h0
    have hS_ne : S ≠ 0 := fun hS0 ↦ hδ (by
      rw [← dot_cross_eq_det]; change dotProduct τ S = 0; rw [hS0, dotProduct_zero])
    obtain ⟨k, hk⟩ := vec_eq_smul_of_cross_eq_zero hS_ne h0
    have hτQ : dotProduct τ Q = 0 := isOnConic_iff.mp hτ
    rw [hk, dotProduct_smul, smul_eq_mul, dot_cross_eq_det] at hτQ
    rw [(mul_eq_zero.mp hτQ).resolve_right hδ, zero_smul] at hk
    exact hδ (by simp [mulVec_eq_zero_of_det_ne_zero' hCdet hk, det_vec3_eq])
  exact confocal_pencil_point_incidence hab hkce ha_e hb_e hQS hu₂ hα₂ hβ₂ hN₂

/-- Affine finite-points specialization of `confocal_tangent_limit_pair`. -/
theorem confocal_tangent_limit_pair_affine {a b k_c k_e : ℝ} (hab : a ^ 2 ≠ b ^ 2)
    (hkce : k_c ≠ k_e) (ha_c : a ^ 2 + k_c ≠ 0) (hb_c : b ^ 2 + k_c ≠ 0)
    (ha_e : a ^ 2 + k_e ≠ 0) (hb_e : b ^ 2 + k_e ≠ 0) {p₁ q₁ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : p₁ 0 ^ 2 / (a ^ 2 + k_e) + p₁ 1 ^ 2 / (b ^ 2 + k_e) = 1)
    (hq₁ : q₁ 0 ^ 2 / (a ^ 2 + k_e) + q₁ 1 ^ 2 / (b ^ 2 + k_e) = 1)
    {τ t₃ t₄ : Fin 3 → ℝ}
    (hτ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) τ)
    (ht₃ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₃)
    (ht₄ : IsOnConic (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]) t₄)
    (hp₁τ : dotProduct τ (affineToProj p₁) = 0) (hq₁τ : dotProduct τ (affineToProj q₁) = 0)
    (hp₁t₃ : dotProduct t₃ (affineToProj p₁) = 0) (hq₁t₄ : dotProduct t₄ (affineToProj q₁) = 0)
    (hδ : Matrix.det ![τ, t₃, t₄] ≠ 0) :
    let Q := (Matrix.diagonal ![a ^ 2 + k_c, b ^ 2 + k_c, -1]).mulVec τ; let S := t₃ ⨯₃ t₄
    (∃ k : ℝ, k ≠ -a ^ 2 ∧ k ≠ -b ^ 2 ∧
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) Q ∧
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) S) ∨
    (IsOnConic (rankOneConic ![1, 0, 0]) Q ∧ IsOnConic (rankOneConic ![1, 0, 0]) S) ∨
    (IsOnConic (rankOneConic ![0, 1, 0]) Q ∧ IsOnConic (rankOneConic ![0, 1, 0]) S) ∨
    (IsOnConic (rankOneConic ![0, 0, 1]) Q ∧ IsOnConic (rankOneConic ![0, 0, 1]) S) := by
  have hc₁ : τ ⨯₃ t₃ ≠ 0 := fun h0 ↦ hδ (by rw [← cross_dot_eq_det, h0, zero_dotProduct])
  have hc₂ : τ ⨯₃ t₄ ≠ 0 := fun h0 ↦ hδ (by
    have h0' : Matrix.det ![t₃, τ, t₄] = 0 := by rw [← dot_cross_eq_det, h0, dotProduct_zero]
    rw [det_vec3_eq] at h0' ⊢; linarith)
  obtain ⟨c₁, _, hc₁eq⟩ := exists_ne_zero_smul_eq_cross (affineToProj_ne_zero p₁) hc₁ hp₁τ hp₁t₃
  obtain ⟨c₂, _, hc₂eq⟩ := exists_ne_zero_smul_eq_cross (affineToProj_ne_zero q₁) hc₂ hq₁τ hq₁t₄
  have hA₁ :
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]) (τ ⨯₃ t₃) := by
    rw [hc₁eq]
    exact isOnConic_smul c₁ ((isOnConic_confocalPoint_affineToProj_iff a b k_e p₁).mpr hp₁)
  have hB₁ :
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k_e), 1 / (b ^ 2 + k_e), -1]) (τ ⨯₃ t₄) := by
    rw [hc₂eq]
    exact isOnConic_smul c₂ ((isOnConic_confocalPoint_affineToProj_iff a b k_e q₁).mpr hq₁)
  exact confocal_tangent_limit_pair hab hkce ha_c hb_c ha_e hb_e hτ ht₃ ht₄ hδ hA₁ hB₁

end ConfocalSpecialization

section Witnesses

private lemma rat_unit_circle_quad_facts :
    let C_d : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 1, -1]
    let t₁ : Fin 3 → ℚ := ![1, 0, -1]; let t₂ : Fin 3 → ℚ := ![0, 1, -1]
    let t₃ : Fin 3 → ℚ := ![3, 4, -5]; let t₄ : Fin 3 → ℚ := ![-3, 4, -5]
    C_d.IsSymm ∧ C_d.det ≠ 0 ∧ IsOnConic C_d t₁ ∧ IsOnConic C_d t₂ ∧ IsOnConic C_d t₃ ∧
      IsOnConic C_d t₄ ∧ Matrix.det ![t₁, t₂, t₃] ≠ 0 ∧ Matrix.det ![t₁, t₂, t₄] ≠ 0 ∧
      Matrix.det ![t₁, t₃, t₄] ≠ 0 ∧ Matrix.det ![t₂, t₃, t₄] ≠ 0 := by
  intro C_d t₁ t₂ t₃ t₄
  refine ⟨Matrix.isSymm_diagonal _,
    by rw [Matrix.det_diagonal]; simp only [Fin.prod_univ_three, Matrix.cons_val]; norm_num,
    by simp [C_d, t₁, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three],
    by simp [C_d, t₂, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three],
    by simp [C_d, t₃, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num,
    by simp [C_d, t₄, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num,
    by simp [t₁, t₂, t₃, det_vec3_eq]; norm_num, by simp [t₁, t₂, t₄, det_vec3_eq]; norm_num,
    by simp [t₁, t₃, t₄, det_vec3_eq]; norm_num, by simp [t₂, t₃, t₄, det_vec3_eq]; norm_num⟩

/-- Concrete rational witness of Part 1 on $C_d = \mathrm{diag}(1, 1, -1)$ with regular $N_2$. -/
private theorem chasles_quadrilateral_regular_witness_rat :
    let C_d : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 1, -1]
    let M₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![9, 16, -25]
    let t₁ : Fin 3 → ℚ := ![1, 0, -1]; let t₂ : Fin 3 → ℚ := ![0, 1, -1]
    let t₃ : Fin 3 → ℚ := ![3, 4, -5]; let t₄ : Fin 3 → ℚ := ![-3, 4, -5]
    let A₂ := t₁ ⨯₃ t₃; let B₂ := t₂ ⨯₃ t₄
    let R := (M₁.mulVec (t₁ ⨯₃ t₂)) ⨯₃ (M₁.mulVec (t₃ ⨯₃ t₄))
    ∃ u₂ v₂ : ℚ, u₂ ≠ 0 ∧ v₂ ≠ 0 ∧
      let N₂ := u₂ • C_d + v₂ • M₁.adjugate
      N₂.IsSymm ∧ N₂.det ≠ 0 ∧ IsOnConic N₂.adjugate A₂ ∧ IsOnConic N₂.adjugate B₂ ∧
      dotProduct R (N₂.adjugate.mulVec A₂) = 0 ∧ dotProduct R (N₂.adjugate.mulVec B₂) = 0 := by
  intro C_d M₁ t₁ t₂ t₃ t₄ A₂ B₂ R
  obtain ⟨hCs, hCd, ht₁, ht₂, ht₃, ht₄, h123, h124, h134, h234⟩ := rat_unit_circle_quad_facts
  obtain ⟨⟨u₂, v₂, _, _, hu₂, hv₂, _, _, _, hreg, _⟩, _⟩ :=
    chasles_dual_net_quadrilateral (K := ℚ) (by norm_num) hCs hCd ht₁ ht₂ ht₃ ht₄ h123 h124 h134
      h234 (M₁ := M₁) (Matrix.isSymm_diagonal _)
      (by rw [Matrix.det_diagonal]; simp only [Fin.prod_univ_three, Matrix.cons_val]; norm_num)
      (by simp [M₁, isOnConic_iff, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
          norm_num)
      (by simp [M₁, isOnConic_iff, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
          norm_num)
  have hdet2 : Matrix.det ![A₂, B₂, R] ≠ 0 := by
    rw [det_vec3_eq]; simp [A₂, B₂, R, M₁, t₁, t₂, t₃, t₄, cross_apply, mulVec, dotProduct,
      Fin.sum_univ_three]; norm_num
  obtain ⟨hNsym, hNdet, _, _, hOnA, hOnB, hRA, hRB⟩ := hreg hdet2
  exact ⟨u₂, v₂, hu₂, hv₂, hNsym, hNdet, hOnA, hOnB, hRA, hRB⟩

/-- Concrete rational witness of the collinear rank-2 double-diagonal degeneration in Part 1 with
$R_0 = (7, 0, 3)$ on $[A_2, B_2]$ and nonzero diagonal coefficient $c \ne 0$. -/
private theorem chasles_quadrilateral_collinear_diagonal_witness_rat :
    let C_d : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 1, -1]
    let t₁ : Fin 3 → ℚ := ![1, 0, -1]; let t₂ : Fin 3 → ℚ := ![0, 1, -1]
    let t₃ : Fin 3 → ℚ := ![3, 4, -5]; let t₄ : Fin 3 → ℚ := ![-3, 4, -5]
    let A₁ := t₁ ⨯₃ t₂; let B₁ := t₃ ⨯₃ t₄; let A₂ := t₁ ⨯₃ t₃; let B₂ := t₂ ⨯₃ t₄
    let R₀ : Fin 3 → ℚ := ![7, 0, 3]
    let M₁ := (dualPencilPair A₁ ![0, 5, 4] + rankOneConic R₀).adjugate
    let R := (M₁.mulVec A₁) ⨯₃ (M₁.mulVec B₁)
    M₁.IsSymm ∧ M₁.det ≠ 0 ∧ IsOnConic M₁ A₁ ∧ IsOnConic M₁ B₁ ∧
    Matrix.det ![A₂, B₂, R] = 0 ∧
    ∃ u₂ v₂ c : ℚ, u₂ ≠ 0 ∧ v₂ ≠ 0 ∧ c ≠ 0 ∧
      (u₂ • C_d + v₂ • M₁.adjugate).det = 0 ∧
      (u₂ • C_d + v₂ • M₁.adjugate).adjugate = c • rankOneConic (A₂ ⨯₃ B₂) := by
  intro C_d t₁ t₂ t₃ t₄ A₁ B₁ A₂ B₂ R₀ M₁ R
  have hdet1 : Matrix.det ![A₁, (![0, 5, 4] : Fin 3 → ℚ), R₀] ≠ 0 := by
    rw [det_vec3_eq]; simp [A₁, t₁, t₂, R₀, cross_apply]; norm_num
  have hreg1 := converse_dual_pencil_regular (A := A₁) (B := ![0, 5, 4]) (R := R₀)
    one_ne_zero one_ne_zero hdet1
  simp only [one_smul] at hreg1
  have hB1eq : B₁ = (6 : ℚ) • ![0, 5, 4] := by
    ext i; fin_cases i <;> simp [B₁, t₃, t₄, cross_apply] <;> norm_num
  have hM₁B : IsOnConic M₁ B₁ := by rw [hB1eq]; exact isOnConic_smul 6 hreg1.2.2.2.2.2.1
  have hR_smul : ∃ μ : ℚ, μ ≠ 0 ∧ R = μ • R₀ := by
    refine ⟨-(6 : ℚ) * (1 ^ 2 * 1 ^ 2 * Matrix.det ![A₁, ![0, 5, 4], R₀] ^ 3),
      mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero one_ne_zero one_ne_zero)
        (pow_ne_zero 3 hdet1)), ?_⟩
    dsimp only [R]; rw [hB1eq, mulVec_smul, map_smul, hreg1.2.2.2.2.2.2.2.2.2.2, smul_smul]
    congr 1; ring
  have hR₀dot : dotProduct R₀ (A₂ ⨯₃ B₂) = 0 := by
    simp [A₂, B₂, R₀, t₁, t₂, t₃, t₄, cross_apply, dotProduct, Fin.sum_univ_three]; norm_num
  have hdet2 : Matrix.det ![A₂, B₂, R] = 0 := by
    obtain ⟨μ, _, hReq⟩ := hR_smul
    rw [hReq, ← cross_dot_eq_det, dotProduct_smul, dotProduct_comm, smul_eq_mul, hR₀dot, mul_zero]
  obtain ⟨hCs, hCd, ht₁, ht₂, ht₃, ht₄, h123, h124, h134, h234⟩ := rat_unit_circle_quad_facts
  obtain ⟨⟨u₂, v₂, α₂, β₂, hu₂, hv₂, _, _, hN₂eq, _, hdeg⟩, _⟩ :=
    chasles_dual_net_quadrilateral (K := ℚ) (by norm_num) hCs hCd ht₁ ht₂ ht₃ ht₄ h123 h124 h134
      h234 (M₁ := M₁) hreg1.2.2.1 hreg1.2.2.2.1 hreg1.2.2.2.2.1 hM₁B
  obtain ⟨hNdet, c, hc_eq⟩ := hdeg hdet2
  have hc_ne : c ≠ 0 := by
    intro hc0; rw [hc0, zero_smul] at hc_eq
    have hker : (u₂ • C_d + v₂ • M₁.adjugate).mulVec (A₂ ⨯₃ B₂) = 0 := by
      obtain ⟨μ, _, hReq⟩ := hR_smul
      have hN₂eq' : u₂ • C_d + v₂ • M₁.adjugate =
          α₂ • dualPencilPair A₂ B₂ + β₂ • rankOneConic R := hN₂eq
      rw [hN₂eq', hReq, add_mulVec, smul_mulVec, smul_mulVec, dualPencilPair_mulVec,
        rankOneConic_mulVec, dot_cross_self, dot_self_cross, smul_dotProduct, hR₀dot]
      simp
    have hM₁_adj : M₁.adjugate =
        (-64 : ℚ) • (dualPencilPair A₁ ![0, 5, 4] + rankOneConic R₀) := by
      have hd : (dualPencilPair A₁ ![0, 5, 4] + rankOneConic R₀).det = -64 := by
        rw [← one_smul ℚ (dualPencilPair A₁ ![0, 5, 4]), ← one_smul ℚ (rankOneConic R₀),
          det_smul_dualPencilPair_add_smul_rankOneConic]
        simp [A₁, t₁, t₂, R₀, cross_apply, det_vec3_eq]; norm_num
      dsimp only [M₁]; rw [adjugate_adjugate']; simp [Fintype.card_fin, hd]
    have hCd0 : (C_d.mulVec (A₂ ⨯₃ B₂)) 0 = -6 := by
      simp [C_d, A₂, B₂, t₁, t₂, t₃, t₄, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
    have hN10 : (M₁.adjugate.mulVec (A₂ ⨯₃ B₂)) 0 = 1536 := by
      rw [hM₁_adj]; simp [A₁, A₂, B₂, R₀, t₁, t₂, t₃, t₄, cross_apply, mulVec, dotProduct,
        Fin.sum_univ_three]; norm_num
    have hker0 : u₂ * (C_d.mulVec (A₂ ⨯₃ B₂)) 0 + v₂ * (M₁.adjugate.mulVec (A₂ ⨯₃ B₂)) 0 = 0 := by
      simpa only [add_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
        using congrFun hker 0
    rw [hCd0, hN10] at hker0
    have hv_eq : v₂ = (1 / 256 : ℚ) * u₂ := by linarith
    have hfac : u₂ • C_d + ((1 / 256 : ℚ) * u₂) • M₁.adjugate =
        (-u₂ / 8) • (dualPencilPair A₂ B₂ + (2 : ℚ) • rankOneConic R₀) := by
      rw [hM₁_adj]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [C_d, A₁, A₂, B₂, R₀, t₁, t₂, t₃, t₄, dualPencilPair_apply, rankOneConic_apply,
          cross_apply] <;> ring
    rw [hv_eq, hfac, adjugate_smul] at hc_eq
    simp only [Fintype.card_fin, Nat.add_one_sub_one] at hc_eq
    have h00 := congrFun (congrFun hc_eq 0) 0
    have hnz0 :
        ((dualPencilPair A₂ B₂ + (2 : ℚ) • rankOneConic R₀ : Matrix (Fin 3) (Fin 3) ℚ)).adjugate
          0 0 = 180 := by
      simp [adjugate_fin_three, A₂, B₂, R₀, t₁, t₂, t₃, t₄, dualPencilPair_apply,
        rankOneConic_apply, cross_apply]; norm_num
    simp only [Matrix.smul_apply, smul_eq_mul, hnz0, Matrix.zero_apply] at h00
    exact hu₂ (by nlinarith)
  exact ⟨hreg1.2.2.1, hreg1.2.2.2.1, hreg1.2.2.2.2.1, hM₁B, hdet2, u₂, v₂, c, hu₂, hv₂, hc_ne,
    hNdet, hc_eq⟩

/-- Concrete rational witness of Part 2 on $C_d = \mathrm{diag}(1, 1, -1)$ with $\tau = (3, 4, -5)$,
$t_3 = (1, 0, -1)$, $t_4 = (0, 1, -1)$, and $M_1 = \mathrm{diag}(27, 32, -35)$. -/
private theorem chasles_tangent_limit_witness_rat :
    let C_d : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 1, -1]
    let M₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![27, 32, -35]
    let τ : Fin 3 → ℚ := ![3, 4, -5]
    let t₃ : Fin 3 → ℚ := ![1, 0, -1]
    let t₄ : Fin 3 → ℚ := ![0, 1, -1]
    let Q := C_d.mulVec τ; let S := t₃ ⨯₃ t₄
    let R := (M₁.mulVec (τ ⨯₃ t₃)) ⨯₃ (M₁.mulVec (τ ⨯₃ t₄))
    ∃ u₂ v₂ : ℚ, u₂ ≠ 0 ∧ v₂ ≠ 0 ∧
      let N₂ := u₂ • C_d + v₂ • M₁.adjugate
      N₂.IsSymm ∧ N₂.det ≠ 0 ∧ IsOnConic N₂.adjugate Q ∧ IsOnConic N₂.adjugate S ∧
      dotProduct R (N₂.adjugate.mulVec Q) = 0 ∧ dotProduct R (N₂.adjugate.mulVec S) = 0 := by
  intro C_d M₁ τ t₃ t₄ Q S R
  obtain ⟨u₂, v₂, _, _, hu₂, hv₂, _, _, _, hreg, _⟩ :=
    chasles_dual_net_tangent_limit (K := ℚ) (C_d := C_d) (M₁ := M₁)
      (Matrix.isSymm_diagonal _)
      (by rw [Matrix.det_diagonal]; simp only [Fin.prod_univ_three, Matrix.cons_val]; norm_num)
      (τ := τ) (t₃ := t₃) (t₄ := t₄)
      (by simp [C_d, τ, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
      (by simp [C_d, t₃, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three])
      (by simp [C_d, t₄, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three])
      (by simp [τ, t₃, t₄, det_vec3_eq]; norm_num)
      (Matrix.isSymm_diagonal _)
      (by rw [Matrix.det_diagonal]; simp only [Fin.prod_univ_three, Matrix.cons_val]; norm_num)
      (by simp [M₁, τ, t₃, isOnConic_iff, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
          norm_num)
      (by simp [M₁, τ, t₄, isOnConic_iff, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
          norm_num)
  have hdet2 : Matrix.det ![Q, S, R] ≠ 0 := by
    rw [det_vec3_eq]; simp [Q, S, R, C_d, M₁, τ, t₃, t₄, cross_apply, mulVec, dotProduct,
      Fin.sum_univ_three]; norm_num
  obtain ⟨hNsym, hNdet, _, _, hOnQ, hOnS, hRQ, hRS⟩ := hreg hdet2
  exact ⟨u₂, v₂, hu₂, hv₂, hNsym, hNdet, hOnQ, hOnS, hRQ, hRS⟩

/-- Concrete confocal quadrilateral witness over $\mathbb{R}$ ($a = 9, b = 5, k_c = 0, k_e = 144$)
whose second opposite pair $(A_2, B_2)$ lies on the confocal hyperbola $k = -45$. -/
private theorem confocal_quadrilateral_hyperbola_witness_real :
    let a : ℝ := 9; let b : ℝ := 5
    let t₁ : Fin 3 → ℝ := ![5, 12, -75]; let t₂ : Fin 3 → ℝ := ![5, -12, -75]
    let t₃ : Fin 3 → ℝ := ![4, 3, -39]; let t₄ : Fin 3 → ℝ := ![-4, 3, -39]
    let A₂ := t₁ ⨯₃ t₃; let B₂ := t₂ ⨯₃ t₄
    IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + (-45)), 1 / (b ^ 2 + (-45)), -1]) A₂ ∧
    IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + (-45)), 1 / (b ^ 2 + (-45)), -1]) B₂ ∧
    ∃ k : ℝ, k ≠ -a ^ 2 ∧ k ≠ -b ^ 2 ∧
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) A₂ ∧
      IsOnConic (Matrix.diagonal ![1 / (a ^ 2 + k), 1 / (b ^ 2 + k), -1]) B₂ := by
  intro a b t₁ t₂ t₃ t₄ A₂ B₂
  let k_c : ℝ := 0; let k_e : ℝ := 144
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[15, 0]; let q₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 13]
  have hmain := confocal_quadrilateral_opposite_pairs_affine (a := a) (b := b) (k_c := k_c)
    (k_e := k_e) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (p₁ := p₁) (q₁ := q₁) (by simp [p₁, a, b, k_e]; norm_num) (by simp [q₁, a, b, k_e]; norm_num)
    (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (t₄ := t₄)
    (by simp [a, b, k_c, t₁, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
    (by simp [a, b, k_c, t₂, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
    (by simp [a, b, k_c, t₃, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
    (by simp [a, b, k_c, t₄, isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
    (by simp [t₁, p₁, dotProduct, affineToProj_def, Fin.sum_univ_three]; norm_num)
    (by simp [t₂, p₁, dotProduct, affineToProj_def, Fin.sum_univ_three]; norm_num)
    (by simp [t₃, q₁, dotProduct, affineToProj_def, Fin.sum_univ_three]; norm_num)
    (by simp [t₄, q₁, dotProduct, affineToProj_def, Fin.sum_univ_three]; norm_num)
    (by simp [t₁, t₂, t₃, det_vec3_eq]; norm_num) (by simp [t₁, t₂, t₄, det_vec3_eq]; norm_num)
    (by simp [t₁, t₃, t₄, det_vec3_eq]; norm_num) (by simp [t₂, t₃, t₄, det_vec3_eq]; norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp [A₂, a, b, t₁, t₃, isOnConic_iff, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  · simp [B₂, a, b, t₂, t₄, isOnConic_iff, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  · rcases hmain.1 with h | h | h | h
    · exact h
    all_goals
      exfalso; have h0 := h.1
      simp [t₁, t₃, isOnConic_iff, rankOneConic_apply, cross_apply, mulVec, dotProduct,
        Fin.sum_univ_three] at h0; norm_num at h0

end Witnesses

end PaperLib.EuclideanGeometry
