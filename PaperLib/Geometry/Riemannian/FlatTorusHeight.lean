module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Spectral Zeta Function and Height of Flat Tori

Lattice theta function, multidimensional Gaussian Poisson summation, analytic continuation of the
spectral zeta function, zeta-regularized determinant of the Laplacian, and spectral height for
flat `n`-dimensional tori `ℝⁿ / Λ` with positive-definite Gram matrix
`G : Matrix (Fin n) (Fin n) ℝ`.

## Main declarations

* `FlatTorus.quadForm`, `FlatTorus.minQuadForm`: lattice quadratic form `Q_G(m)` and its minimum.
* `FlatTorus.poisson_summation_posDef`, `FlatTorus.poisson_summation_posDef_shifted`:
  multidimensional Gaussian Poisson summation (unshifted and shifted) for `G.PosDef`.
* `FlatTorus.thetaTail`, `FlatTorus.upperThetaIntegral`, `FlatTorus.spectralZeta`,
  `FlatTorus.spectralZeta_eq_tsum_of_re_gt`, `FlatTorus.spectralZeta_at_zero`: analytic
  continuation of `∑' m ≠ 0, (4 * π ^ 2 * Q_{G⁻¹}(m)) ^ (-s)`.
* `FlatTorus.height`, `FlatTorus.regDetLaplacian`, `FlatTorus.hasDerivAt_spectralZeta_re_zero`,
  `FlatTorus.height_eq_deriv_spectralZeta`, `FlatTorus.height_eq_incompleteGamma_series`:
  spectral height `ζ_G'(0)` and incomplete Gamma series expansion in terms of
  `Real.upperIncompleteGamma`.
* `FlatTorus.spectralZeta_smul_of_re_gt`, `FlatTorus.spectralZeta_conj_unimodular`,
  `FlatTorus.height_conj_unimodular`, `FlatTorus.height_conj_orthogonal_basis`: scaling and
  invariance theorems.
* `FlatTorus.ChiuHeightMinimizationConjecture`: Chiu's height minimization conjecture.

## References

* P. Chiu, *Height of flat tori*, Proc. Amer. Math. Soc. **125** (1997), no. 3, 723–730.
* P. Sarnak and A. Strömbergsson, *Minima of Epstein's zeta function and heights of flat tori*,
  Invent. Math. **165** (2006), no. 1, 115–151.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Matrix Set Topology
open scoped Real

namespace FlatTorus

/-! ### Lattice quadratic forms and shortest nonzero vectors -/

section QuadForm

variable {n : ℕ}

/-- The real quadratic form `Q_G(m) = ∑ i, ∑ j, m_i G_{ij} m_j` evaluated on an integer lattice
vector `m : Fin n → ℤ`. -/
def quadForm (G : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℤ) : ℝ :=
  ∑ i, ∑ j, (m i : ℝ) * G i j * (m j : ℝ)

theorem quadForm_def (G : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℤ) :
    quadForm G m = ∑ i, ∑ j, (m i : ℝ) * G i j * (m j : ℝ) := rfl

/-- Express `quadForm G m` as the matrix dot product `v ⬝ᵥ (G *ᵥ v)` with `v i = (m i : ℝ)`. -/
theorem quadForm_eq_dotProduct_mulVec (G : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℤ) :
    quadForm G m = (fun i ↦ (m i : ℝ)) ⬝ᵥ (G *ᵥ fun i ↦ (m i : ℝ)) := by
  simp [quadForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

@[simp] theorem quadForm_zero (G : Matrix (Fin n) (Fin n) ℝ) :
    quadForm G 0 = 0 := by simp [quadForm]

@[simp] theorem quadForm_neg (G : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℤ) :
    quadForm G (-m) = quadForm G m := by simp [quadForm]

/-- For a positive-definite matrix `G`, `quadForm G m` is nonnegative for all `m`. -/
theorem quadForm_nonneg {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (m : Fin n → ℤ) :
    0 ≤ quadForm G m := by
  rw [quadForm_eq_dotProduct_mulVec]
  simpa using hG.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (m i : ℝ))

/-- For a positive-definite matrix `G`, `quadForm G m` is strictly positive whenever `m ≠ 0`. -/
theorem quadForm_pos {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {m : Fin n → ℤ}
    (hm : m ≠ 0) : 0 < quadForm G m := by
  rw [quadForm_eq_dotProduct_mulVec]
  simpa using hG.dotProduct_mulVec_pos
    (fun h ↦ hm (funext fun i ↦ Int.cast_eq_zero.mp (congr_fun h i)))

@[simp] theorem quadForm_eq_zero_iff {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {m : Fin n → ℤ} : quadForm G m = 0 ↔ m = 0 :=
  ⟨fun h ↦ by by_contra hm; exact (quadForm_pos hG hm).ne' h, fun h ↦ by simp [h]⟩

/-- Changing integer lattice coordinates by `U : Matrix (Fin n) (Fin n) ℤ` transforms `quadForm`
by `quadForm ((U.map (Int.castRingHom ℝ))ᵀ * G * U.map (Int.castRingHom ℝ)) m =
quadForm G (U *ᵥ m)`. -/
theorem quadForm_conj_int (G : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℤ)
    (m : Fin n → ℤ) : quadForm ((U.map (Int.castRingHom ℝ))ᵀ * G * U.map (Int.castRingHom ℝ)) m =
      quadForm G (U *ᵥ m) := by
  rw [quadForm_eq_dotProduct_mulVec, quadForm_eq_dotProduct_mulVec,
    show (fun i ↦ ((U *ᵥ m) i : ℝ)) = (U.map (Int.castRingHom ℝ)) *ᵥ (fun i ↦ (m i : ℝ)) by
      ext i; simp [mulVec, dotProduct], ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

/-- Conjugating `G` by an orthogonal matrix `O` evaluates `quadForm` at the rotated real vector
`O.1 *ᵥ (fun i ↦ (m i : ℝ))`. -/
theorem quadForm_conj_orthogonal (G : Matrix (Fin n) (Fin n) ℝ)
    (O : Matrix.orthogonalGroup (Fin n) ℝ) (m : Fin n → ℤ) : quadForm (O.1ᵀ * G * O.1) m =
      (O.1 *ᵥ fun i ↦ (m i : ℝ)) ⬝ᵥ (G *ᵥ (O.1 *ᵥ fun i ↦ (m i : ℝ))) := by
  rw [quadForm_eq_dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

/-- The shortest nonzero value `min_{m ∈ ℤⁿ \ {0}} Q_G(m)` of the quadratic form associated with
`G : Matrix (Fin n) (Fin n) ℝ` (equal to `0` when `n = 0`). -/
def minQuadForm (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {q : ℝ | ∃ m : Fin n → ℤ, m ≠ 0 ∧ quadForm G m = q}

theorem minQuadForm_def (G : Matrix (Fin n) (Fin n) ℝ) :
    minQuadForm G = sInf {q : ℝ | ∃ m : Fin n → ℤ, m ≠ 0 ∧ quadForm G m = q} := rfl

@[simp] theorem minQuadForm_zero_dim (G : Matrix (Fin 0) (Fin 0) ℝ) : minQuadForm G = 0 := by
  rw [minQuadForm_def, show {q : ℝ | ∃ m : Fin 0 → ℤ, m ≠ 0 ∧ quadForm G m = q} = ∅ by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨m, hm, _⟩ ↦ hm (Subsingleton.elim _ _), Real.sInf_empty]

/-- Any nonzero integer vector `m` bounds `minQuadForm G` from above when `G` is positive
definite. -/
theorem minQuadForm_le {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {m : Fin n → ℤ}
    (hm : m ≠ 0) : minQuadForm G ≤ quadForm G m :=
  csInf_le ⟨0, by rintro q ⟨k, -, rfl⟩; exact quadForm_nonneg hG k⟩ ⟨m, hm, rfl⟩

/-- For a positive-definite matrix `G`, `minQuadForm G` is nonnegative. -/
theorem minQuadForm_nonneg {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) : 0 ≤ minQuadForm G := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  refine le_csInf ⟨quadForm G (Pi.single ⟨0, hn⟩ 1), Pi.single ⟨0, hn⟩ 1, ?_, rfl⟩ ?_
  · intro h; have := congr_fun h ⟨0, hn⟩; simp at this
  · rintro q ⟨m, -, rfl⟩; exact quadForm_nonneg hG m

private lemma coord_sq_le_const_mul_dotProduct {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ (v : Fin n → ℝ) (i : Fin n), (v i) ^ 2 ≤ c * (v ⬝ᵥ (G *ᵥ v)) := by
  let _ := hG.isUnit.invertible
  let M : ℝ := 1 + ∑ i : Fin n, ∑ j : Fin n, |G⁻¹ i j| * Real.sqrt (G j j)
  refine ⟨M ^ 2, sq_pos_of_pos (by positivity), fun v i ↦ ?_⟩
  have hq : 0 ≤ v ⬝ᵥ (G *ᵥ v) := by simpa using hG.posSemidef.dotProduct_mulVec_nonneg v
  have hv_eq : v = G⁻¹ *ᵥ (G *ᵥ v) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit),
      one_mulVec]
  have hcs : ∀ j : Fin n, |(G *ᵥ v) j| ≤ Real.sqrt (G j j * (v ⬝ᵥ (G *ᵥ v))) := fun j ↦ by
    have h1 := hG.star_dotProduct_mulVec_mul_le (Pi.single j 1) v
    simp only [star_trivial, single_dotProduct, one_mul, mulVec_single, MulOpposite.op_one,
      one_smul] at h1
    rw [← Real.sqrt_sq (abs_nonneg _)]; exact Real.sqrt_le_sqrt (by simpa [sq_abs, sq] using h1)
  have hvi : |v i| ≤ M * Real.sqrt (v ⬝ᵥ (G *ᵥ v)) := by
    calc |v i| = |(G⁻¹ *ᵥ (G *ᵥ v)) i| := by rw [← hv_eq]
      _ = |∑ j, G⁻¹ i j * (G *ᵥ v) j| := by simp [mulVec, dotProduct]
      _ ≤ ∑ j, |G⁻¹ i j * (G *ᵥ v) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |G⁻¹ i j| * Real.sqrt (G j j * (v ⬝ᵥ (G *ᵥ v))) := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcs j) (abs_nonneg _)
      _ = (∑ j, |G⁻¹ i j| * Real.sqrt (G j j)) * Real.sqrt (v ⬝ᵥ (G *ᵥ v)) := by
          simp_rw [Real.sqrt_mul hG.diag_pos.le, ← mul_assoc, ← Finset.sum_mul]
      _ ≤ M * Real.sqrt (v ⬝ᵥ (G *ᵥ v)) := mul_le_mul_of_nonneg_right (by
          have h_le : ∑ j, |G⁻¹ i j| * Real.sqrt (G j j) ≤
              ∑ i', ∑ j, |G⁻¹ i' j| * Real.sqrt (G j j) :=
            Finset.single_le_sum (f := fun i' ↦ ∑ j, |G⁻¹ i' j| * Real.sqrt (G j j))
              (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) (Finset.mem_univ i)
          linarith) (Real.sqrt_nonneg _)
  calc (v i) ^ 2 = |v i| ^ 2 := (sq_abs _).symm
    _ ≤ (M * Real.sqrt (v ⬝ᵥ (G *ᵥ v))) ^ 2 := by gcongr
    _ = M ^ 2 * (v ⬝ᵥ (G *ᵥ v)) := by rw [mul_pow, Real.sq_sqrt hq]

/-- For `0 < n` and positive-definite `G`, the shortest nonzero lattice vector has strictly
positive norm squared `0 < minQuadForm G`. -/
theorem minQuadForm_pos (hn : 0 < n) {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    0 < minQuadForm G := by
  obtain ⟨c, hc, hbound⟩ := coord_sq_le_const_mul_dotProduct hG
  refine lt_of_lt_of_le (inv_pos.mpr hc) (le_csInf ?_ ?_)
  · refine ⟨quadForm G (Pi.single ⟨0, hn⟩ 1), Pi.single ⟨0, hn⟩ 1, ?_, rfl⟩
    intro h; have := congr_fun h ⟨0, hn⟩; simp at this
  · rintro q ⟨m, hm, rfl⟩; by_contra! hlt; apply hm; ext i
    have hi := hbound (fun j ↦ (m j : ℝ)) i; rw [← quadForm_eq_dotProduct_mulVec] at hi
    have hsq : ((m i : ℝ)) ^ 2 < 1 :=
      lt_of_le_of_lt hi ((mul_lt_mul_of_pos_left hlt hc).trans_eq (mul_inv_cancel₀ hc.ne'))
    have habs : |(m i : ℝ)| < 1 := by
      rw [← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hsq)
    exact abs_eq_zero.mp (by linarith [abs_nonneg (m i), (by exact_mod_cast habs : |m i| < 1)])

/-- `minQuadForm` is invariant under unimodular congruence `G ↦ Uᵀ G U` for `U ∈ GL_n(ℤ)`. -/
theorem minQuadForm_conj_unimodular (G : Matrix (Fin n) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin n) ℤ) (hU : IsUnit U.det) :
    minQuadForm ((U.map (Int.castRingHom ℝ))ᵀ * G * U.map (Int.castRingHom ℝ)) =
      minQuadForm G := by
  let _ := (Matrix.isUnit_iff_isUnit_det U).mpr hU |>.invertible
  have hbij : Function.Bijective (fun m : Fin n → ℤ ↦ U *ᵥ m) :=
    ⟨mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det U).mpr hU),
      fun y ↦ ⟨U⁻¹ *ᵥ y, by dsimp; rw [mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]⟩⟩
  have hset : {q : ℝ | ∃ m : Fin n → ℤ, m ≠ 0 ∧
        quadForm ((U.map (Int.castRingHom ℝ))ᵀ * G * U.map (Int.castRingHom ℝ)) m = q} =
      {q : ℝ | ∃ m : Fin n → ℤ, m ≠ 0 ∧ quadForm G m = q} := by
    ext q; simp only [Set.mem_ofPred_eq, quadForm_conj_int]; refine ⟨?_, ?_⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨U *ᵥ m, fun h ↦ hm (hbij.1 (h.trans (mulVec_zero U).symm)), rfl⟩
    · rintro ⟨k, hk, rfl⟩; obtain ⟨m, rfl⟩ := hbij.2 k; exact ⟨m, fun h ↦ hk (by simp [h]), rfl⟩
  simp only [minQuadForm_def, hset]

end QuadForm

/-! ### Schur complement and multidimensional Poisson summation -/

section PoissonSummation

private def topLeftBlock {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := G.submatrix Fin.castSucc Fin.castSucc

private def rightColBlock {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Fin n → ℝ :=
  fun i ↦ G i.castSucc (Fin.last n)

private def bottomRightScalar {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : ℝ :=
  G (Fin.last n) (Fin.last n)

private def schurTopLeft {n : ℕ} (G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  topLeftBlock G - (bottomRightScalar G)⁻¹ • vecMulVec (rightColBlock G) (rightColBlock G)

private lemma bottomRightScalar_pos {n : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hG : G.PosDef) : 0 < bottomRightScalar G := hG.diag_pos

private lemma isSymm_schurTopLeft {n : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hG : G.PosDef) : (schurTopLeft G).IsSymm := by
  ext i j
  have h : G j.castSucc i.castSucc = G i.castSucc j.castSucc := by
    simpa using congr_fun (congr_fun hG.1.eq i.castSucc) j.castSucc
  dsimp [schurTopLeft, topLeftBlock, rightColBlock, vecMulVec]
  rw [h]; ring

private lemma dotProduct_snoc_mulVec {n : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hG : G.PosDef) (x : Fin n → ℝ) (y : ℝ) :
    (Fin.snoc x y) ⬝ᵥ (G *ᵥ Fin.snoc x y) = x ⬝ᵥ (schurTopLeft G *ᵥ x) +
      bottomRightScalar G * (y + (bottomRightScalar G)⁻¹ * (rightColBlock G ⬝ᵥ x)) ^ 2 := by
  have hd : bottomRightScalar G ≠ 0 := (bottomRightScalar_pos hG).ne'
  have hsym : ∀ j : Fin n, G (Fin.last n) j.castSucc = rightColBlock G j := fun j ↦
    congr_fun (congr_fun hG.1.eq j.castSucc) (Fin.last n)
  have hlhs : (Fin.snoc x y) ⬝ᵥ (G *ᵥ Fin.snoc x y) = x ⬝ᵥ (topLeftBlock G *ᵥ x) +
      2 * (rightColBlock G ⬝ᵥ x) * y + bottomRightScalar G * y ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      topLeftBlock, submatrix_apply, rightColBlock, bottomRightScalar, hsym]
    have h1 : ∀ i : Fin n,
        x i * ((∑ j : Fin n, G i.castSucc j.castSucc * x j) + G i.castSucc (Fin.last n) * y) =
          (∑ j : Fin n, x i * (G i.castSucc j.castSucc * x j)) +
            x i * (G i.castSucc (Fin.last n) * y) := fun i ↦ by rw [mul_add, Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    have hsum2 : y * (∑ i : Fin n, G i.castSucc (Fin.last n) * x i) +
        (∑ i : Fin n, x i * (G i.castSucc (Fin.last n) * y)) =
        ∑ i : Fin n, y * G i.castSucc (Fin.last n) * x i * 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [mul_add, ← add_assoc, add_assoc (∑ x_1, ∑ j, x x_1 * (G x_1.castSucc j.castSucc * x j)),
      add_comm (∑ x_1, x x_1 * (G x_1.castSucc (Fin.last n) * y)), hsum2]; ring_nf
  have hrhs : x ⬝ᵥ (schurTopLeft G *ᵥ x) =
      x ⬝ᵥ (topLeftBlock G *ᵥ x) - (bottomRightScalar G)⁻¹ * (rightColBlock G ⬝ᵥ x) ^ 2 := by
    simp only [schurTopLeft, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
      vecMulVec_mulVec, op_smul_eq_smul, smul_eq_mul, dotProduct_comm (rightColBlock G) x, sq]
  rw [hlhs, hrhs]; field_simp [hd]; ring

private lemma posDef_schurTopLeft {n : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hG : G.PosDef) : (schurTopLeft G).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isSymm_schurTopLeft hG) fun x hx ↦ ?_
  set y : ℝ := -(bottomRightScalar G)⁻¹ * (rightColBlock G ⬝ᵥ x)
  have hpos := hG.dotProduct_mulVec_pos (x := Fin.snoc x y)
    (fun h ↦ hx (funext fun i ↦ by simpa using congr_fun h i.castSucc))
  simp only [star_trivial] at hpos; rw [dotProduct_snoc_mulVec hG] at hpos; simpa [y] using hpos

private lemma det_eq_mul_det_schurTopLeft {n : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hG : G.PosDef) : G.det = bottomRightScalar G * (schurTopLeft G).det := by
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n),
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl, left_inv := by rintro (i | ⟨⟩) <;> simp,
      right_inv := fun i ↦ by refine Fin.lastCases ?_ ?_ i <;> simp }
  have hsym : ∀ j : Fin n, G (Fin.last n) j.castSucc = rightColBlock G j := fun j ↦
    congr_fun (congr_fun hG.1.eq j.castSucc) (Fin.last n)
  let B : Matrix (Fin n) Unit ℝ := replicateCol Unit (rightColBlock G)
  let C : Matrix Unit (Fin n) ℝ := replicateRow Unit (rightColBlock G)
  let D : Matrix Unit Unit ℝ := diagonal fun _ ↦ bottomRightScalar G
  have hblock : G.submatrix e e = fromBlocks (topLeftBlock G) B C D := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;>
      simp [e, topLeftBlock, B, C, D, rightColBlock, bottomRightScalar, hsym]
  have hD_unit : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det]; simp [D, (bottomRightScalar_pos hG).ne']
  let _ : Invertible D := hD_unit.invertible
  have hschur : topLeftBlock G - B * ⅟D * C = schurTopLeft G := by
    ext i j; dsimp [schurTopLeft]; congr 1
    simp [B, C, D, Matrix.mul_apply, vecMulVec, Ring.inverse_eq_inv']; ring
  rw [← det_submatrix_equiv_self e G, hblock, det_fromBlocks₂₂, hschur]; simp [D]

private lemma inv_dotProduct_snoc_mulVec {n : ℕ} {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hG : G.PosDef) (u : Fin n → ℝ) (r : ℝ) : (Fin.snoc u r) ⬝ᵥ (G⁻¹ *ᵥ Fin.snoc u r) =
      (u - (r * (bottomRightScalar G)⁻¹) • rightColBlock G) ⬝ᵥ
        ((schurTopLeft G)⁻¹ *ᵥ (u - (r * (bottomRightScalar G)⁻¹) • rightColBlock G)) +
        (bottomRightScalar G)⁻¹ * r ^ 2 := by
  have hS := posDef_schurTopLeft hG; have hd := (bottomRightScalar_pos hG).ne'
  have hsym : ∀ j : Fin n, G (Fin.last n) j.castSucc = rightColBlock G j := fun j ↦
    congr_fun (congr_fun hG.1.eq j.castSucc) (Fin.last n)
  let _ := hG.isUnit.invertible; let _ := hS.isUnit.invertible
  set b : Fin n → ℝ := rightColBlock G; set d : ℝ := bottomRightScalar G
  set z : Fin n → ℝ := (schurTopLeft G)⁻¹ *ᵥ (u - (r * d⁻¹) • b)
  set y : ℝ := d⁻¹ * r - d⁻¹ * (b ⬝ᵥ z)
  have hGw : G *ᵥ Fin.snoc z y = Fin.snoc u r := by
    ext k; refine Fin.lastCases ?_ ?_ k
    · simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hsym]
      change b ⬝ᵥ z + d * y = r; dsimp [y]; field_simp [hd]; ring
    · intro i
      have hSz : (schurTopLeft G *ᵥ z) i = u i - r * d⁻¹ * b i := by
        dsimp only [z]; rw [mulVec_mulVec,
          mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit), one_mulVec]; rfl
      have hSz' : (topLeftBlock G *ᵥ z) i - d⁻¹ * (b ⬝ᵥ z) * b i = u i - r * d⁻¹ * b i := by
        have := hSz; simp only [schurTopLeft, sub_mulVec, Pi.sub_apply, smul_mulVec,
          vecMulVec_mulVec, Pi.smul_apply, op_smul_eq_smul, smul_eq_mul, d, b] at this; linarith
      simp only [mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
        topLeftBlock, submatrix_apply, rightColBlock, b, d, y] at hSz' ⊢; linarith
  have hinv_eq : G⁻¹ *ᵥ Fin.snoc u r = Fin.snoc z y := by
    rw [← hGw, mulVec_mulVec, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit),
      one_mulVec]
  rw [hinv_eq]; simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    y, z, d, b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum]; ring

private lemma summable_real_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    Summable fun k : ℤ ↦ Real.exp (-a * (k : ℝ) ^ 2) := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp ((rexp_neg_quadratic_isLittleO_rpow_atTop
    (a := -a) (neg_lt_zero.mpr ha) 0 (-2)).bound zero_lt_one)
  have hnat : Summable fun m : ℕ ↦ Real.exp (-a * (m : ℝ) ^ 2) := by
    refine Summable.of_norm_bounded_eventually_nat
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)) ?_
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (max 1 M))] with m hm
    have hm1 : 1 ≤ (m : ℝ) := le_trans (le_max_left 1 M) (Nat.ceil_le.mp hm)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa [Real.rpow_neg (zero_le_one.trans hm1)] using
      hM (m : ℝ) (le_trans (le_max_right 1 M) (Nat.ceil_le.mp hm))
  rw [summable_int_iff_summable_nat_and_neg]; exact ⟨hnat, by simpa using hnat⟩

private lemma summable_real_exp_neg_mul_sq_shift {a : ℝ} (ha : 0 < a) (β : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-a * ((k : ℝ) + β) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
    ((summable_real_exp_neg_mul_sq (half_pos ha)).mul_left (Real.exp (a * β ^ 2)))
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have hsq : 0 ≤ ((k : ℝ) + 2 * β) ^ 2 := sq_nonneg _; nlinarith

private lemma csum_exp_neg_sq_shift_phase {a : ℝ} (ha : 0 < a) (β γ : ℝ) :
    (∑' k : ℤ, Complex.exp (-((a * ((k : ℝ) + β) ^ 2 : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * (k : ℂ) * (γ : ℂ))) = (((Real.pi / a) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        ∑' r : ℤ, Complex.exp (-((Real.pi ^ 2 / a * ((r : ℝ) + γ) ^ 2 : ℝ) : ℂ) -
          2 * Real.pi * Complex.I * ((r : ℂ) + (γ : ℂ)) * (β : ℂ)) := by
  have hpi_a : 0 < Real.pi / a := div_pos Real.pi_pos ha
  set b0 : ℂ := -Complex.I * (β : ℂ) - ((Real.pi * γ / a : ℝ) : ℂ)
  have hpoi := Complex.tsum_exp_neg_quadratic (a := ((Real.pi / a : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact hpi_a) b0
  set phase0 : ℂ := Complex.exp (-((Real.pi ^ 2 * γ ^ 2 / a : ℝ) : ℂ) -
    2 * Real.pi * Complex.I * (β : ℂ) * (γ : ℂ))
  have hlhs : (∑' r : ℤ, phase0 * Complex.exp (-Real.pi * ((Real.pi / a : ℝ) : ℂ) * (r : ℂ) ^ 2 +
        2 * Real.pi * b0 * (r : ℂ))) =
      ∑' r : ℤ, Complex.exp (-((Real.pi ^ 2 / a * ((r : ℝ) + γ) ^ 2 : ℝ) : ℂ) -
        2 * Real.pi * Complex.I * ((r : ℂ) + (γ : ℂ)) * (β : ℂ)) := by
    congr 1; ext r; dsimp only [phase0, b0]; rw [← Complex.exp_add]; congr 1
    simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_add, ofReal_intCast]; ring
  have hrhs : (∑' k : ℤ, phase0 * Complex.exp (-Real.pi / ((Real.pi / a : ℝ) : ℂ) *
        ((k : ℂ) + Complex.I * b0) ^ 2)) =
      ∑' k : ℤ, Complex.exp (-((a * ((k : ℝ) + β) ^ 2 : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * (k : ℂ) * (γ : ℂ)) := by
    congr 1; ext k; dsimp only [phase0, b0]; rw [← Complex.exp_add]; congr 1
    have hI : Complex.I * (-Complex.I * (β : ℂ) - ((Real.pi * γ / a : ℝ) : ℂ)) =
        (β : ℂ) - Complex.I * ((Real.pi * γ / a : ℝ) : ℂ) := by
      rw [mul_sub, ← mul_assoc, mul_neg, Complex.I_mul_I]; ring
    rw [hI]; simp only [ofReal_mul, ofReal_div, ofReal_pow, ofReal_add]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [Real.pi_ne_zero, ha.ne']; linear_combination -Real.pi ^ 2 * (γ : ℂ) ^ 2 * hI2
  have hpoi'' := congr_arg (phase0 * ·) hpoi; rw [← tsum_mul_left] at hpoi''
  conv_rhs at hpoi'' => rw [← mul_assoc, mul_comm phase0, mul_assoc, ← tsum_mul_left]
  rw [hlhs, hrhs] at hpoi''
  have hcpow : ((Real.pi / a : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((Real.pi / a) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← (by norm_num : ((1 / 2 : ℝ) : ℂ) = 1 / 2), ← Complex.ofReal_cpow hpi_a.le]
  rw [hcpow, one_div_mul_eq_div] at hpoi''; conv_rhs => rw [mul_comm]
  exact (div_eq_iff (ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpi_a _).ne')).mp hpoi''.symm

private lemma tsum_real_exp_neg_mul_sq_shift_le {a : ℝ} (ha : 0 < a) (β : ℝ) :
    (∑' k : ℤ, Real.exp (-a * ((k : ℝ) + β) ^ 2)) ≤
      (Real.pi / a) ^ (1 / 2 : ℝ) * ∑' r : ℤ, Real.exp (-(Real.pi ^ 2 / a) * (r : ℝ) ^ 2) := by
  have hsum_r : Summable fun r : ℤ ↦ Real.exp (-(Real.pi ^ 2 / a) * (r : ℝ) ^ 2) :=
    summable_real_exp_neg_mul_sq (by positivity)
  have h1 : (∑' k : ℤ, Real.exp (-a * ((k : ℝ) + β) ^ 2)) =
      ‖∑' k : ℤ, Complex.exp (-((a * ((k : ℝ) + β) ^ 2 : ℝ) : ℂ))‖ := by
    rw [show (∑' k : ℤ, Complex.exp (-((a * ((k : ℝ) + β) ^ 2 : ℝ) : ℂ))) =
        ((∑' k : ℤ, Real.exp (-a * ((k : ℝ) + β) ^ 2) : ℝ) : ℂ) by
          simp [Complex.ofReal_exp, Complex.ofReal_tsum], Complex.norm_real,
      Real.norm_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)]
  have h0 := csum_exp_neg_sq_shift_phase ha β 0; simp only [ofReal_zero, mul_zero, add_zero] at h0
  rw [h1, h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _)
  have hbound : ∀ r : ℤ, ‖Complex.exp (-((Real.pi ^ 2 / a * (r : ℝ) ^ 2 : ℝ) : ℂ) -
        2 * Real.pi * Complex.I * (r : ℂ) * (β : ℂ))‖ ≤
      Real.exp (-(Real.pi ^ 2 / a) * (r : ℝ) ^ 2) := fun r ↦ by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
      show (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) * (β : ℂ)).re = 0 by simp, sub_zero, neg_mul]
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hsum_r
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hbound hsum_r)

private def addShift {n : ℕ} (m : Fin n → ℤ) (ξ : Fin n → ℝ) : Fin n → ℝ := fun i ↦ (m i : ℝ) + ξ i

private lemma addShift_zero {n : ℕ} (m : Fin n → ℤ) : addShift m 0 = fun i ↦ (m i : ℝ) :=
  funext fun _ ↦ add_zero _

private lemma addShift_snoc {n : ℕ} (m' : Fin n → ℤ) (k : ℤ) (ξ : Fin (n + 1) → ℝ) :
    addShift (Fin.snoc m' k) ξ =
      Fin.snoc (addShift m' fun i ↦ ξ i.castSucc) ((k : ℝ) + ξ (Fin.last n)) := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp [addShift]

private lemma summable_exp_neg_mul_dotProduct :
    ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (_hG : G.PosDef) {c : ℝ} (_hc : 0 < c)
      (ξ : Fin n → ℝ),
      Summable fun m : Fin n → ℤ ↦ Real.exp (-c * (addShift m ξ ⬝ᵥ (G *ᵥ addShift m ξ)))
  | 0, _, _, _, _, _ => (hasSum_fintype _).summable
  | n + 1, G, hG, c, hc, ξ => by
    have hS := posDef_schurTopLeft hG; have hd := bottomRightScalar_pos hG
    let eSnoc : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      (Equiv.prodComm (Fin n → ℤ) ℤ).trans (Fin.snocEquiv fun _ ↦ ℤ)
    refine eSnoc.summable_iff.mp ?_; dsimp [Function.comp_def]
    rw [summable_prod_of_nonneg (fun _ ↦ (Real.exp_pos _).le)]
    set ξ' : Fin n → ℝ := fun i ↦ ξ i.castSucc
    have hrewrite : ∀ (m' : Fin n → ℤ) (k : ℤ),
        Real.exp (-c * (addShift (Fin.snoc m' k) ξ ⬝ᵥ (G *ᵥ addShift (Fin.snoc m' k) ξ))) =
        Real.exp (-c * (addShift m' ξ' ⬝ᵥ (schurTopLeft G *ᵥ addShift m' ξ'))) *
        Real.exp (-(c * bottomRightScalar G) *
          ((k : ℝ) + (ξ (Fin.last n) + (bottomRightScalar G)⁻¹ *
            (rightColBlock G ⬝ᵥ addShift m' ξ'))) ^ 2) :=
      fun m' k ↦ by rw [addShift_snoc, dotProduct_snoc_mulVec hG, ← Real.exp_add]; congr 1; ring
    simp only [eSnoc, Equiv.trans_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Fin.snocEquiv_apply, hrewrite]
    refine ⟨fun m' ↦ (summable_real_exp_neg_mul_sq_shift (mul_pos hc hd) _).mul_left _, ?_⟩
    simp_rw [tsum_mul_left]; set C0 : ℝ := (Real.pi / (c * bottomRightScalar G)) ^ (1 / 2 : ℝ) *
      ∑' r : ℤ, Real.exp (-(Real.pi ^ 2 / (c * bottomRightScalar G)) * (r : ℝ) ^ 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le
      (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)) (fun m' ↦ ?_)
      ((summable_exp_neg_mul_dotProduct hS hc ξ').mul_right C0)
    exact mul_le_mul_of_nonneg_left
      (tsum_real_exp_neg_mul_sq_shift_le (mul_pos hc hd) _) (Real.exp_pos _).le

private lemma summable_mul_prod {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable fun p : α × β ↦ f p.1 * g p.2 := by
  rw [summable_prod_of_nonneg (fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2))]
  refine ⟨fun a ↦ hg.mul_left (f a), ?_⟩; simp_rw [tsum_mul_left]; exact hf.mul_right (∑' b, g b)

private lemma poisson_summation_posDef_shifted_aux :
    ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (_hG : G.PosDef) {t : ℝ} (_ht : 0 < t)
      (ξ η : Fin n → ℝ),
      (∑' m : Fin n → ℤ, Complex.exp (-(((addShift m ξ ⬝ᵥ (G *ᵥ addShift m ξ)) /
          (4 * t) : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ∑ i, (m i : ℂ) * (η i : ℂ))) =
        (((4 * Real.pi * t) ^ ((n : ℝ) / 2) / Real.sqrt G.det : ℝ) : ℂ) *
          ∑' u : Fin n → ℤ, Complex.exp (-((4 * Real.pi ^ 2 * t *
            (addShift u η ⬝ᵥ (G⁻¹ *ᵥ addShift u η)) : ℝ) : ℂ) -
            2 * Real.pi * Complex.I * ∑ i, ((u i : ℂ) + (η i : ℂ)) * (ξ i : ℂ))
  | 0, G, _, t, _, ξ, η => by have hdet : G.det = 1 := Matrix.det_isEmpty; simp [hdet]
  | n + 1, G, hG, t, ht, ξ, η => by
    have hS := posDef_schurTopLeft hG; have hd := bottomRightScalar_pos hG
    set d : ℝ := bottomRightScalar G; set b : Fin n → ℝ := rightColBlock G
    set ξ' : Fin n → ℝ := fun i ↦ ξ i.castSucc; set ξn : ℝ := ξ (Fin.last n)
    set η' : Fin n → ℝ := fun i ↦ η i.castSucc; set ηn : ℝ := η (Fin.last n)
    let eSnoc : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      (Equiv.prodComm (Fin n → ℤ) ℤ).trans (Fin.snocEquiv fun _ ↦ ℤ)
    let P0 : (Fin n → ℤ) → ℤ → ℂ := fun m' k ↦
      Complex.exp (-(((addShift (Fin.snoc m' k) ξ ⬝ᵥ (G *ᵥ addShift (Fin.snoc m' k) ξ)) /
          (4 * t) : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * ∑ i, ((Fin.snoc m' k : Fin (n + 1) → ℤ) i : ℂ) * (η i : ℂ))
    have hsum_primal : Summable fun p : (Fin n → ℤ) × ℤ ↦ P0 p.1 p.2 := by
      refine (eSnoc.summable_iff.mpr (summable_exp_neg_mul_dotProduct hG
        (by positivity : 0 < (4 * t)⁻¹) ξ)).of_norm_bounded fun p ↦ ?_
      dsimp only [P0, Function.comp_apply, eSnoc, Equiv.trans_apply, Equiv.prodComm_apply,
        Fin.snocEquiv_apply, Prod.fst_swap, Prod.snd_swap]
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re, show (2 * (Real.pi : ℂ) * Complex.I *
          ∑ i, ((Fin.snoc p.1 p.2 : Fin (n + 1) → ℤ) i : ℂ) * (η i : ℂ)).re = 0 by simp, add_zero]
      field_simp [ht.ne']; rfl
    rw [← eSnoc.tsum_eq]; change (∑' p : (Fin n → ℤ) × ℤ, P0 p.1 p.2) = _
    rw [Summable.tsum_prod hsum_primal]
    let F : (Fin n → ℤ) → ℤ → ℂ := fun m' r ↦
      Complex.exp (-(((addShift m' ξ' ⬝ᵥ (schurTopLeft G *ᵥ addShift m' ξ')) /
          (4 * t) : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ∑ i, (m' i : ℂ) * (η' i : ℂ) -
        ((4 * Real.pi ^ 2 * t * d⁻¹ * ((r : ℝ) + ηn) ^ 2 : ℝ) : ℂ) -
        2 * Real.pi * Complex.I * ((r : ℂ) + (ηn : ℂ)) *
          ((ξn + d⁻¹ * (b ⬝ᵥ addShift m' ξ') : ℝ) : ℂ))
    have hstep1 : ∀ m' : Fin n → ℤ, (∑' k : ℤ, P0 m' k) =
        (((4 * Real.pi * t / d) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ∑' r : ℤ, F m' r := fun m' ↦ by
      set β : ℝ := ξn + d⁻¹ * (b ⬝ᵥ addShift m' ξ'); have hterm : ∀ k : ℤ, P0 m' k =
          Complex.exp (-(((addShift m' ξ' ⬝ᵥ (schurTopLeft G *ᵥ addShift m' ξ')) /
              (4 * t) : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ∑ i, (m' i : ℂ) * (η' i : ℂ)) *
          Complex.exp (-((d / (4 * t) * ((k : ℝ) + β) ^ 2 : ℝ) : ℂ) +
            2 * Real.pi * Complex.I * (k : ℂ) * (ηn : ℂ)) := fun k ↦ by
        dsimp only [P0]; rw [addShift_snoc, dotProduct_snoc_mulVec hG, ← Complex.exp_add]; congr 1
        simp only [d, b, β, η', ηn, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          ofReal_add, ofReal_div, ofReal_mul, ofReal_pow, ofReal_intCast]; ring
      simp_rw [hterm, tsum_mul_left,
        csum_exp_neg_sq_shift_phase (by positivity : 0 < d / (4 * t)) β ηn]
      rw [show Real.pi / (d / (4 * t)) = 4 * Real.pi * t / d by field_simp [ht.ne', hd.ne'],
        show Real.pi ^ 2 / (d / (4 * t)) = 4 * Real.pi ^ 2 * t * d⁻¹ by field_simp [ht.ne', hd.ne'],
        ← mul_assoc, mul_comm _ (((4 * Real.pi * t / d) ^ (1 / 2 : ℝ) : ℝ) : ℂ), mul_assoc,
        ← tsum_mul_left]; congr 2; ext r; dsimp only [F]; rw [← Complex.exp_add]; congr 1; ring
    simp_rw [hstep1]; rw [tsum_mul_left]
    have hsum_mr : Summable fun p : (Fin n → ℤ) × ℤ ↦ F p.1 p.2 := by
      refine (summable_mul_prod
        (summable_exp_neg_mul_dotProduct hS (by positivity : 0 < (4 * t)⁻¹) ξ')
        (summable_real_exp_neg_mul_sq_shift (by positivity : 0 < 4 * Real.pi ^ 2 * t * d⁻¹) ηn)
        (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)).of_norm_bounded fun p ↦ ?_
      dsimp only [F]; rw [Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      rw [Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_re,
        show (2 * (Real.pi : ℂ) * Complex.I * ∑ i, (p.1 i : ℂ) * (η' i : ℂ)).re = 0 by simp,
        show (2 * (Real.pi : ℂ) * Complex.I * ((p.2 : ℂ) + (ηn : ℂ)) *
          ((ξn + d⁻¹ * (b ⬝ᵥ addShift p.1 ξ') : ℝ) : ℂ)).re = 0 by simp]
      refine le_of_eq ?_; field_simp [ht.ne', hd.ne']; ring
    rw [← Summable.tsum_comm (f := F) hsum_mr]
    let Q0 : ℤ → (Fin n → ℤ) → ℂ := fun r u ↦ Complex.exp (-((4 * Real.pi ^ 2 * t *
        (addShift (Fin.snoc u r) η ⬝ᵥ (G⁻¹ *ᵥ addShift (Fin.snoc u r) η)) : ℝ) : ℂ) -
        2 * Real.pi * Complex.I *
          ∑ i, (((Fin.snoc u r : Fin (n + 1) → ℤ) i : ℂ) + (η i : ℂ)) * (ξ i : ℂ))
    have hstep2 : ∀ r : ℤ, (∑' m' : Fin n → ℤ, F m' r) =
        (((4 * Real.pi * t) ^ ((n : ℝ) / 2) / Real.sqrt (schurTopLeft G).det : ℝ) : ℂ) *
          ∑' u : Fin n → ℤ, Q0 r u := fun r ↦ by
      set η'' : Fin n → ℝ := η' - (((r : ℝ) + ηn) * d⁻¹) • b
      have hsplit : ∀ m' : Fin n → ℤ, F m' r =
          Complex.exp (-((4 * Real.pi ^ 2 * t * d⁻¹ * ((r : ℝ) + ηn) ^ 2 : ℝ) : ℂ) -
            2 * Real.pi * Complex.I * ((r : ℂ) + (ηn : ℂ)) * (ξn : ℂ) -
            2 * Real.pi * Complex.I * ∑ i, (((r : ℂ) + (ηn : ℂ)) * (d⁻¹ : ℂ) * (b i : ℂ)) *
              (ξ' i : ℂ)) *
          Complex.exp (-(((addShift m' ξ' ⬝ᵥ (schurTopLeft G *ᵥ addShift m' ξ')) /
              (4 * t) : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ∑ i, (m' i : ℂ) * (η'' i : ℂ)) := by
        intro m'; dsimp only [F]; rw [← Complex.exp_add]; congr 1
        simp only [η'', η', addShift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
          ofReal_sub, ofReal_add, ofReal_mul, ofReal_inv, ofReal_sum, ofReal_intCast]
        have hsum_eq : 2 * (Real.pi : ℂ) * Complex.I * ((r : ℂ) + (ηn : ℂ)) *
              ((d⁻¹ : ℂ) * ∑ i, (b i : ℂ) * ((m' i : ℂ) + (ξ' i : ℂ))) =
            2 * (Real.pi : ℂ) * Complex.I *
              ∑ i, (((r : ℂ) + (ηn : ℂ)) * (d⁻¹ : ℂ) * (b i : ℂ)) * (ξ' i : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I *
              ∑ i, (m' i : ℂ) * (((r : ℂ) + (ηn : ℂ)) * (d⁻¹ : ℂ) * (b i : ℂ)) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp only [mul_sub, Finset.sum_sub_distrib]; linear_combination -hsum_eq
      simp_rw [hsplit, tsum_mul_left, poisson_summation_posDef_shifted_aux hS ht ξ' η'']
      rw [← mul_assoc, mul_comm _ (((4 * Real.pi * t) ^ ((n : ℝ) / 2) /
        Real.sqrt (schurTopLeft G).det : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
      congr 2; ext u; dsimp only [Q0]; rw [← Complex.exp_add]; congr 1
      rw [addShift_snoc, inv_dotProduct_snoc_mulVec hG,
        show addShift u η' - (((r : ℝ) + ηn) * d⁻¹) • b = addShift u η'' by
          ext i; simp [addShift, η'', sub_eq_add_neg, add_assoc]]
      simp only [d, b, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ξ', ξn, η', ηn,
        η'', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofReal_add, ofReal_sub, ofReal_mul,
        ofReal_inv, ofReal_intCast, add_mul, sub_mul, mul_add, mul_sub, Finset.mul_sum,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    simp_rw [hstep2]; rw [tsum_mul_left]
    have hsum_ur : Summable fun p : ℤ × (Fin n → ℤ) ↦ Q0 p.1 p.2 := by
      let eSwap : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.snocEquiv fun _ ↦ ℤ
      refine (eSwap.summable_iff.mpr (summable_exp_neg_mul_dotProduct hG.inv
        (by positivity : 0 < 4 * Real.pi ^ 2 * t) η)).of_norm_bounded fun p ↦ ?_
      dsimp only [Q0, Function.comp_apply, eSwap, Fin.snocEquiv_apply]
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      rw [Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
        show (2 * (Real.pi : ℂ) * Complex.I * ∑ i, (((Fin.snoc p.2 p.1 : Fin (n + 1) → ℤ) i : ℂ) +
          (η i : ℂ)) * (ξ i : ℂ)).re = 0 by simp, sub_zero, neg_mul]
    rw [← Summable.tsum_comm (f := Q0) hsum_ur, ← eSnoc.tsum_eq]
    change _ = (((4 * Real.pi * t) ^ (((n + 1 : ℕ) : ℝ) / 2) / Real.sqrt G.det : ℝ) : ℂ) *
      ∑' p : (Fin n → ℤ) × ℤ, Q0 p.2 p.1
    rw [Summable.tsum_prod (f := fun p : (Fin n → ℤ) × ℤ ↦ Q0 p.2 p.1)
      ((Equiv.prodComm (Fin n → ℤ) ℤ).summable_iff.mpr hsum_ur), ← mul_assoc]
    congr 1; rw [← Complex.ofReal_mul]; congr 1
    rw [det_eq_mul_det_schurTopLeft hG, Real.sqrt_mul hd.le, Nat.cast_add, Nat.cast_one,
      add_div, Real.rpow_add (by positivity), Real.div_rpow (by positivity) hd.le,
      ← Real.sqrt_eq_rpow d]; field_simp [hd.ne', (Real.sqrt_pos.mpr hS.det_pos).ne']

/-- **Shifted multidimensional Gaussian Poisson summation**: for any real positive-definite matrix
`G : Matrix (Fin n) (Fin n) ℝ`, `t > 0`, and shift vectors `ξ, η : Fin n → ℝ`,
`∑' m : Fin n → ℤ, exp (-Q_G(m + ξ) / (4 t) + 2 π i ⟨m, η⟩)` equals
`((4 π t)^(n / 2) / √(det G))` times
`∑' u : Fin n → ℤ, exp (-4 π² t Q_{G⁻¹}(u + η) - 2 π i ⟨u + η, ξ⟩)`. -/
theorem poisson_summation_posDef_shifted {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {t : ℝ} (ht : 0 < t) (ξ η : Fin n → ℝ) :
    (∑' m : Fin n → ℤ, Complex.exp (-((((fun i ↦ (m i : ℝ) + ξ i) ⬝ᵥ
        (G *ᵥ fun i ↦ (m i : ℝ) + ξ i)) / (4 * t) : ℝ) : ℂ) +
      2 * Real.pi * Complex.I * ∑ i, (m i : ℂ) * (η i : ℂ))) =
      (((4 * Real.pi * t) ^ ((n : ℝ) / 2) / Real.sqrt G.det : ℝ) : ℂ) *
        ∑' u : Fin n → ℤ, Complex.exp (-((4 * Real.pi ^ 2 * t *
          ((fun i ↦ (u i : ℝ) + η i) ⬝ᵥ (G⁻¹ *ᵥ fun i ↦ (u i : ℝ) + η i)) : ℝ) : ℂ) -
          2 * Real.pi * Complex.I * ∑ i, ((u i : ℂ) + (η i : ℂ)) * (ξ i : ℂ)) :=
  poisson_summation_posDef_shifted_aux hG ht ξ η

/-- **Multidimensional Gaussian Poisson summation**: for any real positive-definite matrix
`G : Matrix (Fin n) (Fin n) ℝ` and `t > 0`,
`∑' m : Fin n → ℤ, exp (-4 π² t Q_{G⁻¹}(m)) = (√(det G) / (4 π t)^(n / 2)) *
∑' m : Fin n → ℤ, exp (-Q_G(m) / (4 t))`. -/
theorem poisson_summation_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {t : ℝ} (ht : 0 < t) : (∑' m : Fin n → ℤ, Real.exp (-4 * Real.pi ^ 2 * t * quadForm G⁻¹ m)) =
      (Real.sqrt G.det / (4 * Real.pi * t) ^ ((n : ℝ) / 2)) *
        ∑' m : Fin n → ℤ, Real.exp (-quadForm G m / (4 * t)) := by
  have h := poisson_summation_posDef_shifted_aux hG ht 0 0
  have hlhs :
      (∑' m : Fin n → ℤ, Complex.exp (-(((addShift m 0 ⬝ᵥ (G *ᵥ addShift m 0)) /
          (4 * t) : ℝ) : ℂ) + 2 * Real.pi * Complex.I * ∑ i, (m i : ℂ) * ((0 : Fin n → ℝ) i : ℂ))) =
      ((∑' m : Fin n → ℤ, Real.exp (-quadForm G m / (4 * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; congr 1; ext m; rw [Complex.ofReal_exp]; congr 1
    simp [addShift_zero, quadForm_eq_dotProduct_mulVec, neg_div]
  have hrhs :
      (∑' u : Fin n → ℤ, Complex.exp (-((4 * Real.pi ^ 2 * t *
          (addShift u 0 ⬝ᵥ (G⁻¹ *ᵥ addShift u 0)) : ℝ) : ℂ) -
        2 * Real.pi * Complex.I * ∑ i, ((u i : ℂ) + ((0 : Fin n → ℝ) i : ℂ)) *
          ((0 : Fin n → ℝ) i : ℂ))) =
      ((∑' u : Fin n → ℤ, Real.exp (-4 * Real.pi ^ 2 * t * quadForm G⁻¹ u) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; congr 1; ext u; rw [Complex.ofReal_exp]; congr 1
    simp [addShift_zero, quadForm_eq_dotProduct_mulVec, neg_mul]
  rw [hlhs, hrhs, ← Complex.ofReal_mul, Complex.ofReal_inj] at h
  rw [h, ← mul_assoc]; field_simp [(Real.rpow_pos_of_pos (by positivity : 0 < 4 * Real.pi * t)
    ((n : ℝ) / 2)).ne', (Real.sqrt_pos.mpr hG.det_pos).ne']

end PoissonSummation

/-! ### Lattice theta function and analytic continuation of the spectral zeta function -/

section SpectralZeta

/-- The nonzero-lattice theta remainder `∑' m ≠ 0, exp (-π * Q_G(m) * u)` for `u > 0`. -/
noncomputable def thetaTail {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) : ℝ :=
  ∑' m : {m : Fin n → ℤ // m ≠ 0}, Real.exp (-Real.pi * quadForm G m.1 * u)

/-- Definitional unfolding of `thetaTail`. -/
theorem thetaTail_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    thetaTail G u = ∑' m : {m : Fin n → ℤ // m ≠ 0}, Real.exp (-Real.pi * quadForm G m.1 * u) :=
  rfl

/-- The upper Mellin theta integral `∫ u in Set.Ioi 1, u ^ z * thetaTail G u`. -/
noncomputable def upperThetaIntegral {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ z * (thetaTail G u : ℂ)

/-- Definitional unfolding of `upperThetaIntegral`. -/
theorem upperThetaIntegral_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    upperThetaIntegral G z = ∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ z * (thetaTail G u : ℂ) := rfl

/-- Analytic continuation of the flat-torus spectral zeta function
`ζ_G(s) = ∑' m ≠ 0, (4 * π ^ 2 * Q_{G⁻¹}(m)) ^ (-s)`, obtained by splitting the Mellin
transform of the theta function at `t₀ = 1 / (4 * π)` and applying Poisson summation.
For `n = 0` (the point torus), `ζ_G(s) = 0`. -/
noncomputable def spectralZeta {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) : ℂ :=
  if n = 0 then 0 else ((4 * Real.pi : ℝ) : ℂ) ^ (-s) / Complex.Gamma (s + 1) *
      ((s * (Real.sqrt G.det : ℂ)) / (s - (n : ℂ) / 2) - 1 + s * upperThetaIntegral G⁻¹ (s - 1) +
        s * (Real.sqrt G.det : ℂ) * upperThetaIntegral G ((n : ℂ) / 2 - s - 1))

/-- Definitional unfolding of `spectralZeta`. -/
theorem spectralZeta_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (s : ℂ) :
    spectralZeta G s = if n = 0 then 0 else
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) / Complex.Gamma (s + 1) *
        ((s * (Real.sqrt G.det : ℂ)) / (s - (n : ℂ) / 2) - 1 + s * upperThetaIntegral G⁻¹ (s - 1) +
          s * (Real.sqrt G.det : ℂ) * upperThetaIntegral G ((n : ℂ) / 2 - s - 1)) := rfl

private lemma summable_thetaTail {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {u : ℝ} (hu : 0 < u) :
    Summable fun m : {m : Fin n → ℤ // m ≠ 0} ↦ Real.exp (-Real.pi * quadForm G m.1 * u) := by
  have hs := (summable_exp_neg_mul_dotProduct hG (by positivity : 0 < Real.pi * u) 0).comp_injective
    (Subtype.val_injective (p := fun m : Fin n → ℤ ↦ m ≠ 0))
  refine hs.congr fun m ↦ ?_; simp [addShift_zero, quadForm_eq_dotProduct_mulVec]; ring_nf

private lemma thetaTail_nonneg {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) : 0 ≤ thetaTail G u :=
  tsum_nonneg fun _ ↦ (Real.exp_pos _).le

private lemma thetaTail_antitoneOn {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    AntitoneOn (thetaTail G) (Set.Ioi 0) := by
  intro u hu v hv huv
  refine (summable_thetaTail hG hv).tsum_le_tsum (fun m ↦ Real.exp_le_exp.mpr ?_)
    (summable_thetaTail hG hu)
  nlinarith [mul_nonneg Real.pi_pos.le (quadForm_nonneg hG m.1)]

private lemma thetaTail_le_exp_minQuadForm {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {u : ℝ} (hu : 1 ≤ u) : thetaTail G u ≤ (thetaTail G 1 * Real.exp (Real.pi * minQuadForm G)) *
      Real.exp (-Real.pi * minQuadForm G * u) := by
  have hbound : ∀ m : {m : Fin n → ℤ // m ≠ 0}, Real.exp (-Real.pi * quadForm G m.1 * u) ≤
        (Real.exp (Real.pi * minQuadForm G) * Real.exp (-Real.pi * minQuadForm G * u)) *
          Real.exp (-Real.pi * quadForm G m.1 * 1) := fun m ↦ by
    rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hm := minQuadForm_le hG m.2
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu)]
  refine ((summable_thetaTail hG (zero_lt_one.trans_le hu)).tsum_le_tsum hbound
    ((summable_thetaTail hG zero_lt_one).mul_left _)).trans_eq ?_
  rw [tsum_mul_left]; dsimp only [thetaTail]; ring_nf

private lemma measurable_thetaTail {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (thetaTail G) := by
  unfold thetaTail; exact Measurable.tsum fun _ ↦ (measurable_const.mul measurable_id).exp

private lemma ofReal_inv_cpow {r : ℝ} (hr : 0 < r) (s : ℂ) : ((r : ℂ)⁻¹) ^ s = (r : ℂ) ^ (-s) := by
  rw [Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h
    (by rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm), ← Complex.cpow_neg]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi (a : ℝ) {c : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ u ^ a * Real.exp (-c * u)) (Set.Ioi 1) := by
  have hlo := isLittleO_exp_neg_mul_rpow_atTop hc (-a - 2); rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hlo zero_lt_one)
  let M : ℝ := max 1 R; have hM1 : 1 ≤ M := le_max_left 1 R
  rw [← Set.Ioc_union_Ioi_eq_Ioi hM1]; refine MeasureTheory.IntegrableOn.union ?_ ?_
  · have hcont : ContinuousOn (fun u : ℝ ↦ u ^ a * Real.exp (-c * u)) (Set.Icc 1 M) :=
      (continuousOn_id.rpow_const (p := a) fun x (hx : x ∈ Set.Icc 1 M) ↦
        Or.inl (zero_lt_one.trans_le hx.1).ne').mul (by fun_prop)
    exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  · refine (integrableOn_Ioi_rpow_of_lt (a := -2) (c := M) (by norm_num)
        (zero_lt_one.trans_le hM1)).mono' (((measurable_id.pow_const a).mul
        (measurable_const.mul measurable_id).exp).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := zero_lt_one.trans (hM1.trans_lt hu)
    have hbound := hR u ((le_max_right 1 R).trans hu.le)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), one_mul] at hbound
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hu0.le _)).trans_eq
      (by rw [← Real.rpow_add hu0]; ring_nf)

private lemma integrableOn_cpow_mul_thetaTail {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (z : ℂ) :
    MeasureTheory.IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ z * (thetaTail G u : ℂ)) (Set.Ioi 1) := by
  have hc : 0 < Real.pi * minQuadForm G := mul_pos Real.pi_pos (minQuadForm_pos hn hG)
  let C : ℝ := thetaTail G 1 * Real.exp (Real.pi * minQuadForm G)
  refine ((integrableOn_rpow_mul_exp_neg_mul_Ioi z.re hc).const_mul C).mono'
    (((Complex.measurable_ofReal.pow_const z).mul
      (Complex.measurable_ofReal.comp (measurable_thetaTail G))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu), Complex.norm_real,
    Real.norm_of_nonneg (thetaTail_nonneg G u)]
  exact (mul_le_mul_of_nonneg_left (thetaTail_le_exp_minQuadForm hG hu.le)
    (Real.rpow_nonneg (zero_lt_one.trans hu).le _)).trans_eq (by dsimp only [C]; ring_nf)

private lemma continuousAt_upperThetaIntegral {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (z₀ : ℂ) :
    ContinuousAt (upperThetaIntegral G) z₀ := by
  have hc : 0 < Real.pi * minQuadForm G := mul_pos Real.pi_pos (minQuadForm_pos hn hG)
  let C : ℝ := thetaTail G 1 * Real.exp (Real.pi * minQuadForm G)
  unfold upperThetaIntegral
  refine MeasureTheory.continuousAt_of_dominated
    (F := fun (z : ℂ) (u : ℝ) ↦ (u : ℂ) ^ z * (thetaTail G u : ℂ))
    (bound := fun u : ℝ ↦ C * (u ^ (|z₀.re| + 1) * Real.exp (-(Real.pi * minQuadForm G) * u)))
    (Filter.Eventually.of_forall fun z ↦ ((Complex.measurable_ofReal.pow_const z).mul
      (Complex.measurable_ofReal.comp (measurable_thetaTail G))).aestronglyMeasurable) ?_
    ((integrableOn_rpow_mul_exp_neg_mul_Ioi (|z₀.re| + 1) hc).const_mul C) ?_
  · refine Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) fun z hz ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hu), Complex.norm_real,
      Real.norm_of_nonneg (thetaTail_nonneg G u)]
    have hre : z.re ≤ |z₀.re| + 1 := by
      have h1 := Complex.re_le_norm (z - z₀)
      rw [Metric.mem_ball, dist_eq_norm] at hz; simp only [Complex.sub_re] at h1
      linarith [le_abs_self z₀.re]
    exact (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hu.le hre)
      (thetaTail_le_exp_minQuadForm hG hu.le) (thetaTail_nonneg G u)
      (Real.rpow_nonneg (zero_lt_one.trans hu).le _)).trans_eq (by dsimp only [C]; ring_nf)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
    simp_rw [Complex.cpow_def_of_ne_zero hu_ne]; fun_prop

private lemma one_add_thetaTail_eq_tsum {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {u : ℝ} (hu : 0 < u) :
    1 + thetaTail G u = ∑' m : Fin n → ℤ, Real.exp (-Real.pi * quadForm G m * u) := by
  have hs : Summable fun m : Fin n → ℤ ↦ Real.exp (-Real.pi * quadForm G m * u) := by
    refine (summable_exp_neg_mul_dotProduct hG (by positivity : 0 < Real.pi * u) 0).congr fun m ↦ ?_
    simp [addShift_zero, quadForm_eq_dotProduct_mulVec]; ring_nf
  rw [hs.tsum_eq_add_tsum_ite (0 : Fin n → ℤ),
    show Real.exp (-Real.pi * quadForm G 0 * u) = 1 by simp [quadForm_zero]]; congr 1
  rw [show (∑' m : Fin n → ℤ, if m = 0 then 0 else Real.exp (-Real.pi * quadForm G m * u)) =
      ∑' m : ({0}ᶜ : Set (Fin n → ℤ)), Real.exp (-Real.pi * quadForm G m.1 * u) by
    rw [tsum_subtype ({0}ᶜ : Set (Fin n → ℤ)) (fun m ↦ Real.exp (-Real.pi * quadForm G m * u))]
    congr 1; ext m; by_cases hm : m = 0 <;> simp [hm]]; rfl

private lemma theta_modular_inversion {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {u : ℝ} (hu : 0 < u) :
    1 + thetaTail G⁻¹ u = (Real.sqrt G.det / u ^ ((n : ℝ) / 2)) * (1 + thetaTail G u⁻¹) := by
  rw [one_add_thetaTail_eq_tsum hG.inv hu, one_add_thetaTail_eq_tsum hG (inv_pos.mpr hu),
    show (∑' m : Fin n → ℤ, Real.exp (-Real.pi * quadForm G⁻¹ m * u)) =
      ∑' m : Fin n → ℤ, Real.exp (-4 * Real.pi ^ 2 * (u / (4 * Real.pi)) * quadForm G⁻¹ m) by
        congr 1; ext m; congr 1; field_simp [Real.pi_ne_zero],
    show (∑' m : Fin n → ℤ, Real.exp (-Real.pi * quadForm G m * u⁻¹)) =
      ∑' m : Fin n → ℤ, Real.exp (-quadForm G m / (4 * (u / (4 * Real.pi)))) by
        congr 1; ext m; congr 1; field_simp [Real.pi_ne_zero, hu.ne'],
    poisson_summation_posDef hG (t := u / (4 * Real.pi)) (by positivity),
    show 4 * Real.pi * (u / (4 * Real.pi)) = u by field_simp [Real.pi_ne_zero]]

private lemma dotProduct_ge_const_mul_sum_sq :
    ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (_hG : G.PosDef),
      ∃ c₀ > 0, ∀ x : Fin n → ℝ, c₀ * ∑ i : Fin n, (x i) ^ 2 ≤ x ⬝ᵥ (G *ᵥ x)
  | 0, _, _ => ⟨1, zero_lt_one, fun _ ↦ by simp⟩
  | n + 1, G, hG => by
    have hS := posDef_schurTopLeft hG; have hd := bottomRightScalar_pos hG
    obtain ⟨cS, hcS, hS_bound⟩ := dotProduct_ge_const_mul_sum_sq hS
    set d : ℝ := bottomRightScalar G; set b : Fin n → ℝ := rightColBlock G
    let B2 : ℝ := ∑ i : Fin n, (b i) ^ 2
    have hB2 : 0 ≤ B2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    let eps : ℝ := cS / (cS + 2 * d⁻¹ * B2 + 1)
    have heps_pos : 0 < eps := div_pos hcS (by positivity)
    have heps_lt : eps < 1 := by
      rw [div_lt_one (by positivity)]; linarith [show 0 ≤ 2 * d⁻¹ * B2 by positivity]
    have h1_eps : 0 < 1 - eps := sub_pos.mpr heps_lt
    refine ⟨min (cS / 2) (d * eps), lt_min (half_pos hcS) (mul_pos hd heps_pos), fun x ↦ ?_⟩
    set x' : Fin n → ℝ := fun i ↦ x i.castSucc; set y : ℝ := x (Fin.last n)
    have hx : x = Fin.snoc x' y := by ext i; refine Fin.lastCases ?_ ?_ i <;> simp [x', y]
    rw [hx, dotProduct_snoc_mulVec hG, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hcs : (b ⬝ᵥ x') ^ 2 ≤ B2 * ∑ i : Fin n, (x' i) ^ 2 := by
      simpa [B2, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ b x'
    have hsq : eps * y ^ 2 - (eps / (1 - eps)) * (d⁻¹ * (b ⬝ᵥ x')) ^ 2 ≤
        (y + d⁻¹ * (b ⬝ᵥ x')) ^ 2 := by
      have hid : (y + d⁻¹ * (b ⬝ᵥ x')) ^ 2 -
          (eps * y ^ 2 - (eps / (1 - eps)) * (d⁻¹ * (b ⬝ᵥ x')) ^ 2) =
          (1 - eps) * (y + (1 - eps)⁻¹ * (d⁻¹ * (b ⬝ᵥ x'))) ^ 2 := by field_simp [h1_eps.ne']; ring
      linarith [mul_nonneg h1_eps.le (sq_nonneg (y + (1 - eps)⁻¹ * (d⁻¹ * (b ⬝ᵥ x'))))]
    have heps_ratio : d * (eps / (1 - eps)) * (d⁻¹) ^ 2 * B2 ≤ cS / 2 := by
      have hden : 1 - eps = (2 * d⁻¹ * B2 + 1) / (cS + 2 * d⁻¹ * B2 + 1) := by
        dsimp only [eps]; field_simp [(show cS + 2 * d⁻¹ * B2 + 1 ≠ 0 by positivity)]; ring
      have hrat : eps / (1 - eps) = cS / (2 * d⁻¹ * B2 + 1) := by
        rw [hden]; dsimp only [eps]; field_simp [(show cS + 2 * d⁻¹ * B2 + 1 ≠ 0 by positivity),
          (show 2 * d⁻¹ * B2 + 1 ≠ 0 by positivity)]
      rw [hrat, show d * (cS / (2 * d⁻¹ * B2 + 1)) * (d⁻¹) ^ 2 * B2 =
        cS * (d⁻¹ * B2) / (2 * d⁻¹ * B2 + 1) by field_simp [hd.ne'],
        div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith [show 0 ≤ d⁻¹ * B2 by positivity]
    have hquad_y : d * eps * y ^ 2 - cS / 2 * ∑ i : Fin n, (x' i) ^ 2 ≤
        d * (y + d⁻¹ * (b ⬝ᵥ x')) ^ 2 := by
      have h2 : d * ((eps / (1 - eps)) * (d⁻¹ * (b ⬝ᵥ x')) ^ 2) ≤
          (cS / 2) * ∑ i : Fin n, (x' i) ^ 2 := by
        calc d * ((eps / (1 - eps)) * (d⁻¹ * (b ⬝ᵥ x')) ^ 2) =
              (d * (eps / (1 - eps)) * (d⁻¹) ^ 2) * (b ⬝ᵥ x') ^ 2 := by ring
          _ ≤ (d * (eps / (1 - eps)) * (d⁻¹) ^ 2) * (B2 * ∑ i : Fin n, (x' i) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
          _ ≤ (cS / 2) * ∑ i : Fin n, (x' i) ^ 2 := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right heps_ratio
                (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hsq hd.le]
    have hmin1 := mul_le_mul_of_nonneg_right (min_le_left (cS / 2) (d * eps))
      (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (x' i))
    have hmin2 := mul_le_mul_of_nonneg_right (min_le_right (cS / 2) (d * eps)) (sq_nonneg y)
    linarith [hS_bound x', show min (cS / 2) (d * eps) * ((∑ i : Fin n, (x' i) ^ 2) + y ^ 2) =
      min (cS / 2) (d * eps) * (∑ i : Fin n, (x' i) ^ 2) + min (cS / 2) (d * eps) * y ^ 2 by ring]

private lemma summable_one_add_sq_rpow_neg_1d {α : ℝ} (hα : 1 / 2 < α) :
    ∃ Cα > 0, ∀ {A : ℝ}, 1 ≤ A → Summable (fun k : ℤ ↦ (A + (k : ℝ) ^ 2) ^ (-α)) ∧
        (∑' k : ℤ, (A + (k : ℝ) ^ 2) ^ (-α)) ≤ Cα * A ^ (-(α - 1 / 2)) := by
  have hα0 : 0 < α := by linarith
  have hp_succ : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by linarith))
  let S2 : ℝ := ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)
  refine ⟨5 + 2 * (2 : ℝ) ^ (2 * α - 1) * S2, by positivity, fun {A} hA ↦ ?_⟩
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hsum_nat : Summable fun k : ℕ ↦ (A + (k : ℝ) ^ 2) ^ (-α) := by
    have hmax : Summable fun k : ℕ ↦ (((max k 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ := by
      rw [← summable_nat_add_iff 1]; exact hp_succ.congr fun k ↦ by simp
    refine hmax.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _) fun k ↦ ?_
    have hm0 : (0 : ℝ) < (max k 1 : ℕ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    rw [Real.rpow_neg (by positivity)]; refine inv_anti₀ (Real.rpow_pos_of_pos hm0 _) ?_
    have hsq_le : ((max k 1 : ℕ) : ℝ) ^ 2 ≤ A + (k : ℝ) ^ 2 := by
      rcases eq_or_ne k 0 with rfl | hk
      · simpa using hA
      · rw [Nat.max_eq_left (Nat.one_le_iff_ne_zero.mpr hk)]; linarith
    rw [Real.rpow_mul hm0.le, Real.rpow_two]
    exact Real.rpow_le_rpow (sq_nonneg _) hsq_le hα0.le
  have hsum_int : Summable fun k : ℤ ↦ (A + (k : ℝ) ^ 2) ^ (-α) := by
    rw [summable_int_iff_summable_nat_and_neg]; exact ⟨hsum_nat, by simpa using hsum_nat⟩
  refine ⟨hsum_int, ?_⟩; rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun k ↦ by simp) hsum_int,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (A + ((n : ℤ) : ℝ) ^ 2) ^ (-α))]
  simp only [Int.cast_natCast, nsmul_eq_mul, Nat.cast_ofNat, Int.cast_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  let N : ℕ := Nat.floor (Real.sqrt A)
  have hN_gt : Real.sqrt A < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt A)
  have hN_le : (N : ℝ) ≤ Real.sqrt A := Nat.floor_le (Real.sqrt_nonneg A)
  have hN1 : 1 ≤ N := Nat.le_floor (by rw [Nat.cast_one, Real.le_sqrt zero_le_one hA0.le]; linarith)
  have hN_pos : 0 < N := zero_lt_one.trans_le hN1
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hsplit := (Summable.sum_add_tsum_nat_add (N + 1) hsum_nat).symm
  have h0_le : A ^ (-α) ≤ A ^ (-(α - 1 / 2)) := Real.rpow_le_rpow_of_exponent_le hA (by linarith)
  have hhead : (∑ k ∈ Finset.range (N + 1), (A + (k : ℝ) ^ 2) ^ (-α)) ≤ 2 * A ^ (-(α - 1 / 2)) := by
    calc (∑ k ∈ Finset.range (N + 1), (A + (k : ℝ) ^ 2) ^ (-α)) ≤
          ∑ _k ∈ Finset.range (N + 1), A ^ (-α) := Finset.sum_le_sum fun k _ ↦ by
            rw [Real.rpow_neg (by positivity), Real.rpow_neg hA0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hA0 _)
              (Real.rpow_le_rpow hA0.le (by linarith [sq_nonneg (k : ℝ)]) hα0.le)
      _ = ((N + 1 : ℕ) : ℝ) * A ^ (-α) := by simp
      _ ≤ (2 * Real.sqrt A) * A ^ (-α) := by
          have h1 : 1 ≤ Real.sqrt A := (Real.le_sqrt zero_le_one hA0.le).mpr (by simpa using hA)
          exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (Real.rpow_nonneg hA0.le (-α))
      _ = 2 * A ^ (-(α - 1 / 2)) := by
          rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hA0]; congr 2; ring
  let eBlk : ℕ × Fin N ≃ ℕ :=
    { toFun := fun p ↦ p.1 * N + p.2.1, invFun := fun m ↦ (m / N, ⟨m % N, Nat.mod_lt m hN_pos⟩),
      left_inv := fun ⟨j, r⟩ ↦ Prod.ext
        (by dsimp; rw [add_comm (j * N), Nat.add_mul_div_right _ _ hN_pos,
          Nat.div_eq_of_lt r.2, zero_add]) (Fin.ext (by simp [Nat.mod_eq_of_lt r.2])),
      right_inv := fun m ↦ Nat.div_add_mod' m N }
  have htail : (∑' k : ℕ, (A + ((k + (N + 1) : ℕ) : ℝ) ^ 2) ^ (-α)) ≤
      ((2 : ℝ) ^ (2 * α - 1) * S2) * A ^ (-(α - 1 / 2)) := by
    rw [← eBlk.tsum_eq]
    have hblk_sum := eBlk.summable_iff.mpr ((summable_nat_add_iff (N + 1)).mpr hsum_nat)
    have hcomp : ∀ p : ℕ × Fin N, (A + ((eBlk p + (N + 1) : ℕ) : ℝ) ^ 2) ^ (-α) ≤
        (N : ℝ) ^ (-2 * α) * (((p.1 + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ := fun ⟨j, r⟩ ↦ by
      have hge : ((j + 1) * N : ℕ) ≤ eBlk (j, r) + (N + 1) := by
        dsimp only [eBlk, Equiv.coe_fn_mk]; nlinarith
      have hstep_a : (A + ((eBlk (j, r) + (N + 1) : ℕ) : ℝ) ^ 2) ^ (-α) ≤
          ((eBlk (j, r) + (N + 1) : ℕ) : ℝ) ^ (-2 * α) := by
        rw [Real.rpow_neg (by positivity), show -2 * α = -(2 * α) by ring,
          Real.rpow_neg (by positivity)]
        refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
        rw [Real.rpow_mul (by positivity), Real.rpow_two]
        exact Real.rpow_le_rpow (sq_nonneg _)
          (by linarith : ((eBlk (j, r) + (N + 1) : ℕ) : ℝ) ^ 2 ≤
            A + ((eBlk (j, r) + (N + 1) : ℕ) : ℝ) ^ 2) hα0.le
      calc (A + ((eBlk (j, r) + (N + 1) : ℕ) : ℝ) ^ 2) ^ (-α) ≤
            ((eBlk (j, r) + (N + 1) : ℕ) : ℝ) ^ (-2 * α) := hstep_a
        _ ≤ (((j + 1 : ℕ) : ℝ) * (N : ℝ)) ^ (-2 * α) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hge) (by linarith)
        _ = (N : ℝ) ^ (-2 * α) * (((j + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ := by
          rw [Real.mul_rpow (by positivity) hN_rpos.le, show -2 * α = -(2 * α) by ring,
            Real.rpow_neg (by positivity), mul_comm]
    have hprod_sum : Summable fun p : ℕ × Fin N ↦
        (N : ℝ) ^ (-2 * α) * (((p.1 + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ :=
      (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr
        ⟨fun _ ↦ (hasSum_fintype _).summable, by
          simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; exact (hp_succ.mul_left _).mul_left _⟩
    calc (∑' p : ℕ × Fin N, (A + ((eBlk p + (N + 1) : ℕ) : ℝ) ^ 2) ^ (-α)) ≤
          ∑' p : ℕ × Fin N, (N : ℝ) ^ (-2 * α) * (((p.1 + 1 : ℕ) : ℝ) ^ (2 * α))⁻¹ :=
        hblk_sum.tsum_le_tsum hcomp hprod_sum
      _ = ((N : ℝ) * (N : ℝ) ^ (-2 * α)) * S2 := by
        rw [hprod_sum.tsum_prod]; simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, tsum_mul_left, S2]; ring
      _ = (N : ℝ) ^ (1 - 2 * α) * S2 := by
        have hN_pow : (N : ℝ) * (N : ℝ) ^ (-2 * α) = (N : ℝ) ^ (1 - 2 * α) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_rpos]; ring_nf
        rw [hN_pow]
      _ ≤ ((2 : ℝ) ^ (2 * α - 1) * S2) * A ^ (-(α - 1 / 2)) := by
        have hhalf : Real.sqrt A / 2 ≤ (N : ℝ) := by
          linarith [hN_gt, (Nat.one_le_cast.mpr hN1 : (1 : ℝ) ≤ N)]
        have hN_bound : (N : ℝ) ^ (1 - 2 * α) ≤ (2 : ℝ) ^ (2 * α - 1) * A ^ (-(α - 1 / 2)) := by
          calc (N : ℝ) ^ (1 - 2 * α) ≤ (Real.sqrt A / 2) ^ (1 - 2 * α) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
            _ = (2 : ℝ) ^ (2 * α - 1) * (Real.sqrt A) ^ (1 - 2 * α) := by
                rw [Real.div_rpow (Real.sqrt_nonneg A) zero_le_two, div_eq_mul_inv,
                  ← Real.rpow_neg zero_le_two, neg_sub, mul_comm]
            _ = (2 : ℝ) ^ (2 * α - 1) * A ^ (-(α - 1 / 2)) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA0.le]; congr 2; ring
        exact (mul_le_mul_of_nonneg_right hN_bound hS2_nn).trans_eq (by ring)
  have hsplit0 : (∑' i : ℕ, (A + (i : ℝ) ^ 2) ^ (-α)) =
      A ^ (-α) + ∑' k : ℕ, (A + ((k + 1 : ℕ) : ℝ) ^ 2) ^ (-α) := by
    simpa [Finset.sum_range_one] using (Summable.sum_add_tsum_nat_add 1 hsum_nat).symm
  have hnat_succ : (∑' k : ℕ, (A + ((k + 1 : ℕ) : ℝ) ^ 2) ^ (-α)) ≤
      (2 + (2 : ℝ) ^ (2 * α - 1) * S2) * A ^ (-(α - 1 / 2)) := by
    linarith [hsplit0, hsplit, hhead, htail, Real.rpow_nonneg hA0.le (-α)]
  linarith [h0_le, hnat_succ]

private lemma summable_one_add_sum_sq_rpow_neg :
    ∀ {n : ℕ} {α : ℝ} (_hα : (n : ℝ) / 2 < α),
      Summable fun m : Fin n → ℤ ↦ (1 + ∑ i : Fin n, (m i : ℝ) ^ 2) ^ (-α)
  | 0, _, _ => (hasSum_fintype _).summable
  | n + 1, α, hα => by
    have hα' : (n : ℝ) / 2 < α - 1 / 2 := by push_cast at hα; linarith
    obtain ⟨Cα, _, hCα⟩ := summable_one_add_sq_rpow_neg_1d
      (by linarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity] : 1 / 2 < α)
    let eSnoc : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      (Equiv.prodComm (Fin n → ℤ) ℤ).trans (Fin.snocEquiv fun _ ↦ ℤ)
    refine eSnoc.summable_iff.mp ?_; dsimp [Function.comp_def]
    rw [summable_prod_of_nonneg (fun _ ↦ Real.rpow_nonneg (by positivity) _)]
    have hrewrite : ∀ (m' : Fin n → ℤ) (k : ℤ),
        (1 + ∑ i : Fin (n + 1), (((Fin.snoc m' k : Fin (n + 1) → ℤ) i : ℤ) : ℝ) ^ 2) ^ (-α) =
        ((1 + ∑ i : Fin n, (m' i : ℝ) ^ 2) + (k : ℝ) ^ 2) ^ (-α) := fun m' k ↦ by
      rw [Fin.sum_univ_castSucc]; simp [add_assoc]
    simp only [eSnoc, Equiv.trans_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Fin.snocEquiv_apply, hrewrite]
    have hA : ∀ m' : Fin n → ℤ, 1 ≤ 1 + ∑ i : Fin n, (m' i : ℝ) ^ 2 := fun m' ↦ by
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (m' i : ℝ)]
    refine ⟨fun m' ↦ (hCα (hA m')).1,
      ((summable_one_add_sum_sq_rpow_neg hα').mul_left Cα).of_nonneg_of_le
        (fun m' ↦ tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _) fun m' ↦ (hCα (hA m')).2⟩

private lemma summable_cpow_quadForm_inv {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {s : ℂ} (hs : (n : ℝ) / 2 < s.re) : Summable fun m : {m : Fin n → ℤ // m ≠ 0} ↦
      ((4 * Real.pi ^ 2 * quadForm G⁻¹ m.1 : ℝ) : ℂ) ^ (-s) := by
  have hs0 : 0 < s.re := lt_of_le_of_lt (by positivity) hs
  obtain ⟨c₀, hc₀, hquad⟩ := dotProduct_ge_const_mul_sum_sq hG.inv
  let C : ℝ := (2 / (4 * Real.pi ^ 2 * c₀)) ^ s.re
  refine (((summable_one_add_sum_sq_rpow_neg hs).comp_injective Subtype.val_injective).mul_left
    C).of_norm_bounded fun m ↦ ?_
  have hq : 0 < quadForm G⁻¹ m.1 := quadForm_pos hG.inv m.2
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp m.2
  have h1_le_sq : 1 ≤ ∑ i : Fin n, (m.1 i : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (m.1 i₀ : ℝ) ^ 2 := by
      rw [← sq_abs]; exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hi₀)
    exact h1.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (m.1 i : ℝ)) (Finset.mem_univ i₀))
  have hlow : (4 * Real.pi ^ 2 * c₀ / 2) * (1 + ∑ i : Fin n, (m.1 i : ℝ) ^ 2) ≤
      4 * Real.pi ^ 2 * quadForm G⁻¹ m.1 := by
    have hq' := hquad (fun i ↦ (m.1 i : ℝ)); rw [← quadForm_eq_dotProduct_mulVec] at hq'
    have h1 : c₀ * (1 + ∑ i, (m.1 i : ℝ) ^ 2) ≤ 2 * quadForm G⁻¹ m.1 := by nlinarith [hc₀.le]
    nlinarith [show (0 : ℝ) < 4 * Real.pi ^ 2 by positivity]
  dsimp only [Function.comp_def]
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
  calc ((4 * Real.pi ^ 2 * quadForm G⁻¹ m.1) ^ s.re)⁻¹ ≤
        (((4 * Real.pi ^ 2 * c₀ / 2) * (1 + ∑ i : Fin n, (m.1 i : ℝ) ^ 2)) ^ s.re)⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hlow hs0.le)
    _ = C * ((1 + ∑ i : Fin n, (m.1 i : ℝ) ^ 2) ^ s.re)⁻¹ := by
      rw [Real.mul_rpow (by positivity) (by positivity), mul_inv, ← Real.inv_rpow (by positivity),
        inv_div]

private lemma integral_Ioo_cpow_mul_thetaTail_inv {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (w : ℂ) : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ w * (thetaTail G u⁻¹ : ℂ)) (Set.Ioo (0 : ℝ) 1) ∧
    (∫ u in Set.Ioo (0 : ℝ) 1, (u : ℂ) ^ w * (thetaTail G u⁻¹ : ℂ)) =
      upperThetaIntegral G (-w - 2) := by
  have h_img : (fun u : ℝ ↦ u⁻¹) '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (1 : ℝ) := by
    ext v; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]; constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩; exact (one_lt_inv₀ hu0).mpr hu1
    · intro hv
      exact ⟨v⁻¹, ⟨inv_pos.mpr (zero_lt_one.trans hv), inv_lt_one_of_one_lt₀ hv⟩, inv_inv v⟩
  have h_iff := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt) (fun _ _ _ _ h ↦ inv_injective h)
    (fun v : ℝ ↦ (v : ℂ) ^ (-w - 2) * (thetaTail G v : ℂ))
  have h_jac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
    (fun u hu ↦ (hasDerivAt_inv hu.1.ne').hasDerivWithinAt) (fun _ _ _ _ h ↦ inv_injective h)
    (fun v : ℝ ↦ (v : ℂ) ^ (-w - 2) * (thetaTail G v : ℂ))
  rw [h_img] at h_iff h_jac
  have hcongr : Set.EqOn
      (fun u : ℝ ↦ |-(u ^ 2)⁻¹| • (((u⁻¹ : ℝ) : ℂ) ^ (-w - 2) * (thetaTail G u⁻¹ : ℂ)))
      (fun u : ℝ ↦ (u : ℂ) ^ w * (thetaTail G u⁻¹ : ℂ)) (Set.Ioo (0 : ℝ) 1) := by
    intro u hu; dsimp only
    rw [Complex.real_smul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu.1)),
      Complex.ofReal_inv, Complex.ofReal_inv, ofReal_inv_cpow hu.1, neg_sub, sub_neg_eq_add,
      add_comm (2 : ℂ), Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.1.ne'),
      Complex.cpow_two, Complex.ofReal_pow, mul_comm ((u : ℂ) ^ w), ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hu.1.ne')), one_mul]
  refine ⟨(h_iff.mp (integrableOn_cpow_mul_thetaTail hn hG (-w - 2))).congr_fun hcongr
    measurableSet_Ioo, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioo hcongr, ← h_jac]; rfl

/-- In dimension `0` (the point torus), `spectralZeta G s = 0`. -/
@[simp] theorem spectralZeta_zero_dim (G : Matrix (Fin 0) (Fin 0) ℝ) (s : ℂ) :
    spectralZeta G s = 0 := by simp [spectralZeta]

/-- In positive dimension `n > 0`, the analytically continued spectral zeta function satisfies
`ζ_G(0) = -1` (reflecting the one-dimensional kernel of the Laplacian on constants). -/
@[simp] theorem spectralZeta_at_zero {n : ℕ} (hn : 0 < n) (G : Matrix (Fin n) (Fin n) ℝ) :
    spectralZeta G 0 = -1 := by simp [spectralZeta, hn.ne']

/-- **Dirichlet series representation of `spectralZeta`** in the half-plane `Re(s) > n / 2`:
for any positive-definite `G : Matrix (Fin n) (Fin n) ℝ` and `s : ℂ` with `(n : ℝ) / 2 < s.re`,
`spectralZeta G s = ∑' m ≠ 0, (4 * π ^ 2 * Q_{G⁻¹}(m)) ^ (-s)`. -/
theorem spectralZeta_eq_tsum_of_re_gt {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {s : ℂ} (hs : (n : ℝ) / 2 < s.re) : spectralZeta G s =
      ∑' m : {m : Fin n → ℤ // m ≠ 0}, ((4 * Real.pi ^ 2 * quadForm G⁻¹ m.1 : ℝ) : ℂ) ^ (-s) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty {m : Fin 0 → ℤ // m ≠ 0} := ⟨fun m ↦ m.2 (Subsingleton.elim _ _)⟩
    simp [spectralZeta]
  have hs0 : 0 < s.re := lt_of_le_of_lt (by positivity) hs
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  let c : {m : Fin n → ℤ // m ≠ 0} → ℝ := fun m ↦ Real.pi * quadForm G⁻¹ m.1
  have hc : ∀ m, 0 < c m := fun m ↦ mul_pos Real.pi_pos (quadForm_pos hG.inv m.2)
  let F : {m : Fin n → ℤ // m ≠ 0} → ℝ → ℂ :=
    fun m u ↦ (u : ℂ) ^ (s - 1) * (Real.exp (-c m * u) : ℂ)
  have hpt : ∀ (m : {m : Fin n → ℤ // m ≠ 0}) {u : ℝ}, 0 < u →
      ‖F m u‖ = u ^ (s.re - 1) * Real.exp (-c m * u) := fun m u hu ↦ by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Complex.sub_re, Complex.one_re]
  have hF_int : ∀ m : {m : Fin n → ℤ // m ≠ 0},
      Integrable (F m) (volume.restrict (Set.Ioi (0 : ℝ))) := fun m ↦ by
    have hmeas : AEStronglyMeasurable (F m) := ((Complex.measurable_ofReal.pow_const (s - 1)).mul
      (Complex.measurable_ofReal.comp
        (measurable_const.mul measurable_id).exp)).aestronglyMeasurable
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]; refine MeasureTheory.IntegrableOn.union ?_ ?_
    · refine ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := s.re - 1)
        (by linarith)).1).mono' (hmeas.mono_measure Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu; rw [hpt m hu.1]
      have hexp : Real.exp (-c m * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hc m, hu.1])
      nlinarith [Real.rpow_nonneg hu.1.le (s.re - 1)]
    · refine (integrableOn_rpow_mul_exp_neg_mul_Ioi (s.re - 1) (hc m)).mono'
        (hmeas.mono_measure Measure.restrict_le_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hpt m (zero_lt_one.trans hu)]
  have hF_eval : ∀ m : {m : Fin n → ℤ // m ≠ 0},
      (∫ u in Set.Ioi (0 : ℝ), F m u) = Complex.Gamma s * ((c m : ℝ) : ℂ) ^ (-s) := fun m ↦ by
    rw [← ofReal_inv_cpow (hc m) s]
    simpa [F, mul_comm, mul_left_comm, mul_assoc] using integral_cpow_mul_exp_neg_mul_Ioi hs0 (hc m)
  have hF_norm_sum : Summable fun m : {m : Fin n → ℤ // m ≠ 0} ↦
      ∫ u in Set.Ioi (0 : ℝ), ‖F m u‖ := by
    refine ((summable_cpow_quadForm_inv hG hs).norm.mul_left
      (Real.Gamma s.re * (4 * Real.pi) ^ s.re)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hnorm_eq : (∫ u in Set.Ioi (0 : ℝ), ‖F m u‖) = Real.Gamma s.re * (c m) ^ (-s.re) := by
      have hre := congr_arg Complex.re
        (integral_cpow_mul_exp_neg_mul_Ioi (a := (s.re : ℂ)) hs0 (hc m))
      have hpow : (1 / ((c m : ℝ) : ℂ)) ^ (s.re : ℂ) = (((c m) ^ (-s.re) : ℝ) : ℂ) := by
        rw [one_div, ofReal_inv_cpow (hc m), Complex.ofReal_cpow (hc m).le, Complex.ofReal_neg]
      rw [Complex.Gamma_ofReal, hpow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm] at hre
      rw [← hre, ← RCLike.re_to_complex, ← integral_re]
      · refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        rw [hpt m hu, RCLike.re_to_complex, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_cpow hu.le, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re, neg_mul]
      · refine (hF_int m).norm.mono'
          ((((Complex.measurable_ofReal.pow_const ((s.re : ℂ) - 1)).mul
            (Complex.measurable_exp.comp
              (measurable_const.mul Complex.measurable_ofReal).neg)).aestronglyMeasurable
            ).mono_measure Measure.restrict_le_self) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [hpt m hu, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_exp]
        simp [Complex.sub_re, Complex.mul_re]
    rw [hnorm_eq, Complex.norm_cpow_eq_rpow_re_of_pos
        (mul_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2) (quadForm_pos hG.inv m.2)),
      Complex.neg_re,
      show 4 * Real.pi ^ 2 * quadForm G⁻¹ m.1 = (4 * Real.pi) * c m by dsimp only [c]; ring,
      Real.mul_rpow (by positivity) (hc m).le,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * Real.pi), Real.rpow_neg (hc m).le]
    field_simp [(Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi) s.re).ne',
      (Real.rpow_pos_of_pos (hc m) s.re).ne']; exact le_rfl
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hdir :
      (∑' m : {m : Fin n → ℤ // m ≠ 0}, ((4 * Real.pi ^ 2 * quadForm G⁻¹ m.1 : ℝ) : ℂ) ^ (-s)) =
      ((4 * Real.pi : ℝ) : ℂ) ^ (-s) / Complex.Gamma s *
        ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * (thetaTail G⁻¹ u : ℂ) := by
    have hterm : ∀ m : {m : Fin n → ℤ // m ≠ 0},
        ((4 * Real.pi ^ 2 * quadForm G⁻¹ m.1 : ℝ) : ℂ) ^ (-s) =
        (((4 * Real.pi : ℝ) : ℂ) ^ (-s) / Complex.Gamma s) *
          ∫ u in Set.Ioi (0 : ℝ), F m u := fun m ↦ by
      rw [hF_eval m, ← mul_assoc, div_mul_cancel₀ _ hGamma_ne, ← Complex.mul_cpow_ofReal_nonneg
        (by positivity) (mul_nonneg Real.pi_pos.le (quadForm_nonneg hG.inv m.1))]
      congr 2; push_cast; ring
    simp_rw [hterm, tsum_mul_left, htsum_int]; congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    dsimp only [F, thetaTail, c]; rw [Complex.ofReal_tsum, tsum_mul_left]
    congr 2; ext m; congr 2; ring
  rw [hdir]
  obtain ⟨h_inv_int, h_inv_eq⟩ := integral_Ioo_cpow_mul_thetaTail_inv hn hG (s - (n : ℂ) / 2 - 1)
  have hcpow_oo : ∀ w : ℂ, -1 < w.re →
      MeasureTheory.IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ w) (Set.Ioo (0 : ℝ) 1) := fun w hw ↦
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp
      (intervalIntegral.intervalIntegrable_cpow' (by simpa using hw)).1
  have h1_oo := hcpow_oo (s - (n : ℂ) / 2 - 1) (by simp; linarith)
  have h2_oo := hcpow_oo (s - 1) (by simp; linarith)
  have h_oo_split : Set.EqOn
      (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * (thetaTail G⁻¹ u : ℂ))
      (fun u : ℝ ↦ (Real.sqrt G.det : ℂ) * (u : ℂ) ^ (s - (n : ℂ) / 2 - 1) - (u : ℂ) ^ (s - 1) +
        (Real.sqrt G.det : ℂ) * ((u : ℂ) ^ (s - (n : ℂ) / 2 - 1) * (thetaTail G u⁻¹ : ℂ)))
      (Set.Ioo (0 : ℝ) 1) := by
    intro u hu
    have hθ : (thetaTail G⁻¹ u : ℂ) = (Real.sqrt G.det : ℂ) * ((u : ℂ) ^ (-(n : ℂ) / 2)) - 1 +
          (Real.sqrt G.det : ℂ) * ((u : ℂ) ^ (-(n : ℂ) / 2)) * (thetaTail G u⁻¹ : ℂ) := by
      have hcast := congr_arg (fun x : ℝ ↦ (x : ℂ)) (theta_modular_inversion hG hu.1)
      simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_div] at hcast
      have hrpow : ((u ^ ((n : ℝ) / 2) : ℝ) : ℂ) = (u : ℂ) ^ ((n : ℂ) / 2) := by
        rw [Complex.ofReal_cpow hu.1.le]; push_cast; rfl
      rw [hrpow, div_eq_mul_inv, ← Complex.cpow_neg, ← neg_div] at hcast; linear_combination hcast
    have hpow : (u : ℂ) ^ (s - 1) * (u : ℂ) ^ (-(n : ℂ) / 2) = (u : ℂ) ^ (s - (n : ℂ) / 2 - 1) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.1.ne')]; congr 1; ring
    dsimp only; rw [hθ]; simp only [mul_add, mul_sub, mul_one, ← mul_assoc]
    rw [mul_right_comm ((u : ℂ) ^ (s - 1)) (Real.sqrt G.det : ℂ), hpow]; ring
  have h_oo_int : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * (thetaTail G⁻¹ u : ℂ)) (Set.Ioo (0 : ℝ) 1) :=
    MeasureTheory.IntegrableOn.congr_fun (((h1_oo.const_mul (Real.sqrt G.det : ℂ)).sub h2_oo).add
      (h_inv_int.const_mul (Real.sqrt G.det : ℂ))) h_oo_split.symm measurableSet_Ioo
  have hcpow_eval : ∀ w : ℂ, -1 < w.re →
      (∫ u in Set.Ioo (0 : ℝ) 1, (u : ℂ) ^ w) = 1 / (w + 1) := fun w hw ↦ by
    have hw1 : w + 1 ≠ 0 := by intro h; have := congr_arg Complex.re h; simp at this; linarith
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl (by simpa using hw))]; simp [Complex.zero_cpow hw1]
  have h12_oo : MeasureTheory.IntegrableOn
      (fun u : ℝ ↦ (Real.sqrt G.det : ℂ) * (u : ℂ) ^ (s - (n : ℂ) / 2 - 1) - (u : ℂ) ^ (s - 1))
      (Set.Ioo (0 : ℝ) 1) := (h1_oo.const_mul (Real.sqrt G.det : ℂ)).sub h2_oo
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr h_oo_int)
      (integrableOn_cpow_mul_thetaTail hn hG.inv (s - 1)),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo h_oo_split,
    MeasureTheory.integral_add h12_oo (h_inv_int.const_mul (Real.sqrt G.det : ℂ)),
    MeasureTheory.integral_sub (h1_oo.const_mul (Real.sqrt G.det : ℂ)) h2_oo,
    integral_const_mul, integral_const_mul, h_inv_eq,
    show -((s - (n : ℂ) / 2 - 1) : ℂ) - 2 = (n : ℂ) / 2 - s - 1 by ring,
    hcpow_eval _ (by simp; linarith), hcpow_eval _ (by simp; linarith),
    sub_add_cancel, sub_add_cancel]
  unfold spectralZeta; simp only [hn.ne', ↓reduceIte, upperThetaIntegral]
  rw [Complex.Gamma_add_one s hs_ne]
  have hs_sub : s - (n : ℂ) / 2 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  field_simp [hGamma_ne, hs_ne, hs_sub]; ring

end SpectralZeta

/-! ### Spectral height, regularized determinant of the Laplacian, and incomplete Gamma series -/

section Height

/-- The spectral height `h(G) = (ζ_G'(0)).re` of the flat torus `(ℝⁿ / Λ, G)`, equal to
`-log det'(Δ_G)`. -/
noncomputable def height {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ (spectralZeta G s).re) 0

/-- Definitional unfolding of `height`. -/
theorem height_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    height G = deriv (fun s : ℝ ↦ (spectralZeta G s).re) 0 := rfl

/-- The zeta-regularized determinant `det'(Δ_G) = exp (-height G)` of the Laplacian on the
flat torus `(ℝⁿ / Λ, G)`. -/
noncomputable def regDetLaplacian {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.exp (-height G)

/-- Definitional unfolding of `regDetLaplacian`. -/
theorem regDetLaplacian_def {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    regDetLaplacian G = Real.exp (-height G) := rfl

/-- The zeta-regularized determinant `regDetLaplacian G` is strictly positive. -/
theorem regDetLaplacian_pos {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) :
    0 < regDetLaplacian G := Real.exp_pos _

/-- In dimension `0`, `height G = 0` and `regDetLaplacian G = 1`. -/
@[simp] theorem height_zero_dim (G : Matrix (Fin 0) (Fin 0) ℝ) : height G = 0 := by
  simp [height, spectralZeta]

/-- In dimension `0`, `regDetLaplacian G = 1`. -/
@[simp] theorem regDetLaplacian_zero_dim (G : Matrix (Fin 0) (Fin 0) ℝ) :
    regDetLaplacian G = 1 := by simp [regDetLaplacian]

private lemma hasDerivAt_id_mul_of_continuousAt {f : ℝ → ℝ} (hf : ContinuousAt f 0) :
    HasDerivAt (fun s : ℝ ↦ s * f s) (f 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hcongr : ∀ᶠ s in 𝓝[≠] (0 : ℝ), f s = s⁻¹ • (s * f s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs; rw [smul_eq_mul, inv_mul_cancel_left₀ hs]
  simpa using (hf.tendsto.mono_left nhdsWithin_le_nhds).congr' hcongr

/-- **Derivative of `spectralZeta` at `s = 0`** for any positive-definite
`G : Matrix (Fin n) (Fin n) ℝ` with `n > 0`:
`ζ_G'(0) = -γ + log(4π) - 2 √(det G) / n + ∫₁^∞ u⁻¹ θ_tail(G⁻¹, u) du +
√(det G) ∫₁^∞ u^(n/2 - 1) θ_tail(G, u) du`. -/
theorem hasDerivAt_spectralZeta_re_zero {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    HasDerivAt (fun s : ℝ ↦ (spectralZeta G s).re)
      (-Real.eulerMascheroniConstant + Real.log (4 * Real.pi) -
        2 * Real.sqrt G.det / (n : ℝ) + (upperThetaIntegral G⁻¹ (-1)).re +
        Real.sqrt G.det * (upperThetaIntegral G ((n : ℝ) / 2 - 1)).re) 0 := by
  let A : ℝ → ℝ := fun s ↦ (4 * Real.pi) ^ (-s) / Real.Gamma (s + 1)
  let B : ℝ → ℝ := fun s ↦ (s * Real.sqrt G.det) / (s - (n : ℝ) / 2) - 1 +
    s * (upperThetaIntegral G⁻¹ ((s : ℂ) - 1)).re +
    s * (Real.sqrt G.det * (upperThetaIntegral G ((n : ℂ) / 2 - (s : ℂ) - 1)).re)
  have hAB : (fun s : ℝ ↦ (spectralZeta G s).re) = fun s ↦ A s * B s := by
    ext s; simp only [spectralZeta, hn.ne', ↓reduceIte, A]
    rw [show ((4 * Real.pi : ℝ) : ℂ) ^ (-(s : ℂ)) = (((4 * Real.pi) ^ (-s) : ℝ) : ℂ) by
          rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl,
      show Complex.Gamma ((s : ℂ) + 1) = ((Real.Gamma (s + 1) : ℝ) : ℂ) by
          rw [← Complex.Gamma_ofReal]; push_cast; rfl,
      ← Complex.ofReal_div, Complex.re_ofReal_mul,
      show ((s : ℂ) * (Real.sqrt G.det : ℂ)) / ((s : ℂ) - (n : ℂ) / 2) =
          (((s * Real.sqrt G.det) / (s - (n : ℝ) / 2) : ℝ) : ℂ) by push_cast; rfl,
      Complex.add_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    simp [B, mul_assoc]
  rw [hAB]
  have hA1 : HasDerivAt (fun s : ℝ ↦ (4 * Real.pi) ^ (-s)) (-Real.log (4 * Real.pi)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.const_rpow (by positivity : (0 : ℝ) < 4 * Real.pi)
  have hA2 : HasDerivAt (fun s : ℝ ↦ Real.Gamma (s + 1)) (-Real.eulerMascheroniConstant) 0 := by
    convert Real.hasDerivAt_Gamma_one.comp_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)) (by simp) using 1 <;> first | rfl | simp
  have hA : HasDerivAt A (Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) 0 := by
    convert hA1.div hA2 (by simp : Real.Gamma (0 + 1) ≠ 0) using 1; simp [Real.Gamma_one]; ring
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hB_rat : HasDerivAt (fun s : ℝ ↦ (s * Real.sqrt G.det) / (s - (n : ℝ) / 2))
      (-2 * Real.sqrt G.det / (n : ℝ)) 0 := by
    refine (((hasDerivAt_id (0 : ℝ)).mul_const (Real.sqrt G.det)).div
      ((hasDerivAt_id (0 : ℝ)).sub_const ((n : ℝ) / 2)) (by simp [hn_ne])).congr_deriv ?_
    simp only [id_eq, zero_sub, zero_mul, sub_zero, one_mul]; field_simp [hn_ne]
  have hc1 : ContinuousAt (fun s : ℝ ↦ (upperThetaIntegral G⁻¹ ((s : ℂ) - 1)).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((continuousAt_upperThetaIntegral hn hG.inv _).comp
      (Complex.continuous_ofReal.continuousAt.sub continuousAt_const))
  have hc2 : ContinuousAt
      (fun s : ℝ ↦ Real.sqrt G.det * (upperThetaIntegral G ((n : ℂ) / 2 - (s : ℂ) - 1)).re) 0 :=
    continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      ((continuousAt_upperThetaIntegral hn hG _).comp
        ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).sub continuousAt_const)))
  have hB : HasDerivAt B (-2 * Real.sqrt G.det / (n : ℝ) + (upperThetaIntegral G⁻¹ (-1)).re +
      Real.sqrt G.det * (upperThetaIntegral G ((n : ℝ) / 2 - 1)).re) 0 := by
    convert ((hB_rat.sub_const 1).add (hasDerivAt_id_mul_of_continuousAt hc1)).add
      (hasDerivAt_id_mul_of_continuousAt hc2) using 1
    simp only [Complex.ofReal_zero, zero_sub, sub_zero]; push_cast; ring
  convert hA.mul hB using 1; simp only [A, B, neg_zero, Real.rpow_zero, zero_add,
    Real.Gamma_one, div_one, zero_mul, zero_div, zero_sub, add_zero, one_mul]; ring

/-- The spectral height `height G` equals the closed-form Mellin remainder expression at `s = 0`. -/
theorem height_eq_deriv_spectralZeta {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    height G = -Real.eulerMascheroniConstant + Real.log (4 * Real.pi) -
      2 * Real.sqrt G.det / (n : ℝ) + (upperThetaIntegral G⁻¹ (-1)).re +
      Real.sqrt G.det * (upperThetaIntegral G ((n : ℝ) / 2 - 1)).re :=
  (hasDerivAt_spectralZeta_re_zero hn hG).deriv

/-- **Incomplete Gamma series expansion of the spectral height** (Chowla–Selberg / Chiu formula):
for `n > 0` and positive-definite `G : Matrix (Fin n) (Fin n) ℝ`,
`height G = -γ + log(4π) - 2 √(det G) / n + ∑' m ≠ 0, Γ(0, π Q_{G⁻¹}(m)) +
√(det G) ∑' m ≠ 0, (π Q_G(m))^(-n/2) Γ(n/2, π Q_G(m))`. -/
theorem height_eq_incompleteGamma_series {n : ℕ} (hn : 0 < n)
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) :
    height G = -Real.eulerMascheroniConstant + Real.log (4 * Real.pi) -
        2 * Real.sqrt G.det / (n : ℝ) +
        (∑' m : {m : Fin n → ℤ // m ≠ 0},
          Real.upperIncompleteGamma 0 (Real.pi * quadForm G⁻¹ m.1)) +
        Real.sqrt G.det * ∑' m : {m : Fin n → ℤ // m ≠ 0},
          (Real.pi * quadForm G m.1) ^ (-(n : ℝ) / 2) *
            Real.upperIncompleteGamma ((n : ℝ) / 2) (Real.pi * quadForm G m.1) := by
  have hterm_eq : ∀ {H : Matrix (Fin n) (Fin n) ℝ} (_hH : H.PosDef) (a : ℝ),
      (upperThetaIntegral H ((a - 1 : ℝ) : ℂ)).re = ∑' m : {m : Fin n → ℤ // m ≠ 0},
        (Real.pi * quadForm H m.1) ^ (-a) *
          Real.upperIncompleteGamma a (Real.pi * quadForm H m.1) := by
    intro H hH a
    have hre : (upperThetaIntegral H ((a - 1 : ℝ) : ℂ)).re =
        ∫ u in Set.Ioi (1 : ℝ), u ^ (a - 1) * thetaTail H u := by
      rw [upperThetaIntegral, ← RCLike.re_to_complex,
        ← integral_re (integrableOn_cpow_mul_thetaTail hn hH ((a - 1 : ℝ) : ℂ))]
      exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [← Complex.ofReal_cpow (zero_lt_one.trans hu).le, ← Complex.ofReal_mul,
          RCLike.re_to_complex, Complex.ofReal_re]
    rw [hre]
    let g : {m : Fin n → ℤ // m ≠ 0} → ℝ → ℝ :=
      fun m u ↦ u ^ (a - 1) * Real.exp (-Real.pi * quadForm H m.1 * u)
    have hg_int : ∀ m, Integrable (g m) (volume.restrict (Set.Ioi (1 : ℝ))) := fun m ↦
      (integrableOn_rpow_mul_exp_neg_mul_Ioi (a - 1)
        (mul_pos Real.pi_pos (quadForm_pos hH m.2))).congr_fun
        (fun u _ ↦ by dsimp only [g]; congr 2; ring) measurableSet_Ioi
    have hg_sum : Summable fun m ↦ ∫ u in Set.Ioi (1 : ℝ), ‖g m u‖ := by
      let C0 : ℝ := Real.exp (Real.pi * minQuadForm H) *
        ∫ u in Set.Ioi (1 : ℝ), u ^ (a - 1) * Real.exp (-(Real.pi * minQuadForm H) * u)
      refine ((summable_thetaTail hH zero_lt_one).mul_left C0).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
      rw [setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hu).le _) (Real.exp_pos _).le)]
      have hle : ∀ u ∈ Set.Ioi (1 : ℝ), g m u ≤
          (Real.exp (Real.pi * minQuadForm H) * Real.exp (-Real.pi * quadForm H m.1 * 1)) *
            (u ^ (a - 1) * Real.exp (-(Real.pi * minQuadForm H) * u)) := fun u hu ↦ by
        have hm := minQuadForm_le hH m.2
        have hexp : -Real.pi * quadForm H m.1 * u ≤ Real.pi * minQuadForm H -
            Real.pi * quadForm H m.1 * 1 - Real.pi * minQuadForm H * u := by
          nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hu.le)]
        exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp)
          (Real.rpow_nonneg (zero_lt_one.trans hu).le _)).trans_eq
          (by rw [mul_left_comm (Real.exp _ * _), ← Real.exp_add, ← Real.exp_add]; ring_nf)
      exact (setIntegral_mono_on (hg_int m)
        ((integrableOn_rpow_mul_exp_neg_mul_Ioi (a - 1)
          (mul_pos Real.pi_pos (minQuadForm_pos hn hH))).const_mul _)
        measurableSet_Ioi hle).trans_eq (by rw [integral_const_mul]; dsimp only [C0]; ring)
    rw [setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        simp only [thetaTail]; exact tsum_mul_left.symm,
      ← MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_sum]
    exact tsum_congr fun m ↦ by
      have hc : 0 < Real.pi * quadForm H m.1 := mul_pos Real.pi_pos (quadForm_pos hH m.2)
      have hint := Real.integral_Ioi_one_rpow_mul_exp_neg_mul a hc
      rw [Real.scaledUpperGamma_def] at hint
      simpa [g, neg_mul] using hint
  rw [height_eq_deriv_spectralZeta hn hG]
  have h1 := hterm_eq hG.inv 0; have h2 := hterm_eq hG ((n : ℝ) / 2)
  simp only [zero_sub, Complex.ofReal_neg, Complex.ofReal_one, neg_zero, Real.rpow_zero,
    one_mul] at h1
  rw [show (((n : ℝ) / 2 - 1 : ℝ) : ℂ) = (n : ℝ) / 2 - 1 by push_cast; rfl] at h2
  rw [h1, h2]; simp only [neg_div]

/-- **Homothety scaling of the spectral zeta function**: for `c > 0` and `G.PosDef`,
`spectralZeta (c • G) s = (c : ℂ) ^ s * spectralZeta G s` on the half-plane `Re(s) > n / 2`. -/
theorem spectralZeta_smul_of_re_gt {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : (n : ℝ) / 2 < s.re) :
    spectralZeta (c • G) s = (c : ℂ) ^ s * spectralZeta G s := by
  have hcG : (c • G).PosDef := PosDef.of_dotProduct_mulVec_pos
    (by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, star_trivial,
      smul_eq_mul]; congr 1; simpa using hG.1.apply i j) fun x hx ↦ by
      simpa [smul_mulVec, dotProduct_smul] using mul_pos hc (hG.dotProduct_mulVec_pos hx)
  rw [spectralZeta_eq_tsum_of_re_gt hcG hs, spectralZeta_eq_tsum_of_re_gt hG hs, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have hq : quadForm (c • G)⁻¹ m.1 = c⁻¹ * quadForm G⁻¹ m.1 := by
    rw [Matrix.inv_eq_right_inv (by rw [smul_mul_smul, mul_inv_cancel₀ hc.ne', one_smul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)])]
    simp only [quadForm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show ((4 * Real.pi ^ 2 * quadForm (c • G)⁻¹ m.1 : ℝ) : ℂ) = ((c⁻¹ : ℝ) : ℂ) *
      ((4 * Real.pi ^ 2 * quadForm G⁻¹ m.1 : ℝ) : ℂ) by rw [hq]; push_cast; ring,
    Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hc.le)
      (mul_pos (by positivity) (quadForm_pos hG.inv m.2)).le,
    Complex.ofReal_inv, ofReal_inv_cpow hc (-s), neg_neg]

end Height

/-! ### Invariance theorems and Chiu's height minimization conjecture -/

section InvarianceAndConjecture

private lemma unimodular_det_sq_eq_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    ((U.map (Int.castRingHom ℝ)).det) ^ 2 = 1 := by
  rw [show (U.map (Int.castRingHom ℝ)).det = (U.det : ℝ) from ((Int.castRingHom ℝ).map_det U).symm]
  rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]

private lemma thetaTail_conj_unimodular {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) (u : ℝ) :
    thetaTail ((U.map (Int.castRingHom ℝ))ᵀ * G * U.map (Int.castRingHom ℝ)) u =
      thetaTail G u := by
  have hmul_inv := Matrix.mul_nonsing_inv U hU; have hinv_mul := Matrix.nonsing_inv_mul U hU
  let eU : {m : Fin n → ℤ // m ≠ 0} ≃ {m : Fin n → ℤ // m ≠ 0} :=
    { toFun := fun m ↦ ⟨U⁻¹ *ᵥ m.1, fun h ↦ m.2 (by
        have h' := congr_arg (U *ᵥ ·) h; simpa [Matrix.mulVec_mulVec, hmul_inv] using h')⟩,
      invFun := fun m ↦ ⟨U *ᵥ m.1, fun h ↦ m.2 (by
        have h' := congr_arg (U⁻¹ *ᵥ ·) h; simpa [Matrix.mulVec_mulVec, hinv_mul] using h')⟩,
      left_inv := fun m ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec, hmul_inv]),
      right_inv := fun m ↦ Subtype.ext (by simp [Matrix.mulVec_mulVec, hinv_mul]) }
  unfold thetaTail; rw [← eU.tsum_eq]; exact tsum_congr fun m ↦ by
    simp only [eU, Equiv.coe_fn_mk, quadForm_conj_int, Matrix.mulVec_mulVec, hmul_inv, one_mulVec]

/-- **Unimodular invariance of the spectral zeta function**: for any `G.PosDef` and unimodular
integer matrix `U ∈ GL_n(ℤ)` (`IsUnit U.det`), `spectralZeta (Uᵀ G U) s = spectralZeta G s`. -/
theorem spectralZeta_conj_unimodular {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) (s : ℂ) :
    spectralZeta ((U.map (Int.castRingHom ℝ))ᵀ * G * U.map (Int.castRingHom ℝ)) s =
      spectralZeta G s := by
  let UR : Matrix (Fin n) (Fin n) ℝ := U.map (Int.castRingHom ℝ)
  have hmul_inv := Matrix.mul_nonsing_inv U hU; have hinv_mul := Matrix.nonsing_inv_mul U hU
  have hdet_eq : (URᵀ * G * UR).det = G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_left_cancel₀ hG.det_pos.ne'
      (by linear_combination G.det ^ 2 * unimodular_det_sq_eq_one hU)
  have hUinv_unit : IsUnit (U⁻¹ᵀ).det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_exists_inv.mpr ⟨U.det, by rw [← Matrix.det_mul, hinv_mul, Matrix.det_one]⟩
  have hUR_inv : UR⁻¹ = U⁻¹.map (Int.castRingHom ℝ) := Matrix.inv_eq_right_inv (by
    rw [← Matrix.map_mul, hmul_inv, Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)])
  have hinv_eq : (URᵀ * G * UR)⁻¹ =
      ((U⁻¹ᵀ).map (Int.castRingHom ℝ))ᵀ * G⁻¹ * (U⁻¹ᵀ).map (Int.castRingHom ℝ) := by
    rw [show ((U⁻¹ᵀ).map (Int.castRingHom ℝ))ᵀ = U⁻¹.map (Int.castRingHom ℝ) by ext i j; simp,
      show (U⁻¹ᵀ).map (Int.castRingHom ℝ) = (U⁻¹.map (Int.castRingHom ℝ))ᵀ by ext i j; simp,
      ← hUR_inv, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_nonsing_inv, mul_assoc]
  unfold spectralZeta; split_ifs; · rfl
  congr 1; rw [hdet_eq, hinv_eq]; simp_rw [upperThetaIntegral,
    thetaTail_conj_unimodular hUinv_unit, thetaTail_conj_unimodular hU]

/-- **Unimodular invariance of the spectral height**: changing the lattice basis by `U ∈ GL_n(ℤ)`
leaves `height G` unchanged. -/
theorem height_conj_unimodular {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    height ((U.map (Int.castRingHom ℝ))ᵀ * G * U.map (Int.castRingHom ℝ)) = height G := by
  simp only [height, spectralZeta_conj_unimodular hG hU]

/-- **Orthogonal basis-rotation invariance of the spectral height**: rotating a lattice basis
matrix `B : Matrix (Fin n) (Fin n) ℝ` on the left by `O ∈ O(n)` preserves the Gram matrix
`Bᵀ * B` and hence `height (Bᵀ * B)`. -/
theorem height_conj_orthogonal_basis {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (O : Matrix.orthogonalGroup (Fin n) ℝ) :
    height ((O.1 * B)ᵀ * (O.1 * B)) = height (Bᵀ * B) := by
  have hO : O.1ᵀ * O.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self O
  rw [show (O.1 * B)ᵀ * (O.1 * B) = Bᵀ * B by
    rw [Matrix.transpose_mul, mul_assoc, ← mul_assoc O.1ᵀ, hO, one_mul]]

/-- **Chiu's height minimization conjecture** in dimension `n`: there exists a unit-covolume
positive-definite Gram matrix `G₀ : Matrix (Fin n) (Fin n) ℝ` (`G₀.det = 1`) that simultaneously
maximizes the minimal nonzero squared norm `minQuadForm` and minimizes the spectral height
`height` among all unit-determinant positive-definite `n × n` Gram matrices.

Reference: P. Chiu, *Height of flat tori*, Proc. Amer. Math. Soc. **125** (1997), 723–730;
P. Sarnak and A. Strömbergsson, *Minima of Epstein's zeta function and heights of flat tori*,
Invent. Math. **165** (2006), 115–151. -/
def ChiuHeightMinimizationConjecture (n : ℕ) : Prop :=
  ∃ G₀ : Matrix (Fin n) (Fin n) ℝ, G₀.PosDef ∧ G₀.det = 1 ∧
    (∀ H : Matrix (Fin n) (Fin n) ℝ, H.PosDef → H.det = 1 → minQuadForm H ≤ minQuadForm G₀) ∧
    (∀ G : Matrix (Fin n) (Fin n) ℝ, G.PosDef → G.det = 1 → height G₀ ≤ height G)

/-- Definitional unfolding of `ChiuHeightMinimizationConjecture`. -/
theorem chiuHeightMinimizationConjecture_def (n : ℕ) :
    ChiuHeightMinimizationConjecture n ↔
      ∃ G₀ : Matrix (Fin n) (Fin n) ℝ, G₀.PosDef ∧ G₀.det = 1 ∧
        (∀ H : Matrix (Fin n) (Fin n) ℝ, H.PosDef → H.det = 1 → minQuadForm H ≤ minQuadForm G₀) ∧
        (∀ G : Matrix (Fin n) (Fin n) ℝ, G.PosDef → G.det = 1 → height G₀ ≤ height G) := Iff.rfl

/-- Chiu's height minimization conjecture holds trivially in dimension `0`. -/
theorem chiuHeightMinimizationConjecture_zero : ChiuHeightMinimizationConjecture 0 :=
  ⟨1, PosDef.of_dotProduct_mulVec_pos Matrix.isSymm_one
      fun _ hx ↦ absurd (Subsingleton.elim _ 0) hx,
    Matrix.det_one, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

end InvarianceAndConjecture

end FlatTorus
