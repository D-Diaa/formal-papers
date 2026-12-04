module

public import PaperLib.Optimization.SelfConcordant.Defs
public import PaperLib.Optimization.SelfConcordant.LewisBarrierBounds
public import PaperLib.Optimization.SelfConcordant.LewisBarrierEstimators
public import PaperLib.Optimization.SelfConcordant.LewisPotential
public import PaperLib.Optimization.SelfConcordant.LewisWeights
public import PaperLib.Optimization.SelfConcordant.PolytopeBarrier
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lee–Sidford Third-Derivative Bound and $\tilde{O}(n)$ Lewis-Weight Barrier

Combining the implicit-function calculus of `PaperLib.Optimization.SelfConcordant.LewisPotential`
with the Hessian Loewner sandwich, scaling bridge, and estimator perturbation bounds of
`PaperLib.Optimization.SelfConcordant.LewisBarrierBounds` and
`PaperLib.Optimization.SelfConcordant.LewisBarrierEstimators`, this module proves the
Lee–Sidford third-derivative estimate for `lewisPotential` at `p = 4 + 4 * Real.log m`
under standard Lean axioms alone, deduces the explicit $O(n \log^5 m)$-self-concordant barrier and
estimator accuracy corollary on nonempty bounded open polyhedra, and records the one-dimensional
half-line sharpness counterexample showing necessity of `2 ≤ m`.

## Main declarations

* `Optimization.lee_sidford_lewisPotential_thirdDeriv_bound`: elementary third-derivative bound
  `|D³ϕ_p(x)[u, u, u]| ≤ 100000 * (Real.log m)^(5/2) * (uᵀ ∇²ϕ_p(x) u)^(3/2)` for `2 ≤ m`
  and `p = 4 + 4 * Real.log m`.
* `Optimization.exists_lee_sidford_lewisWeightBarrier`: explicit `(C_ν n log^5 m)`-self-concordant
  barrier on every nonempty bounded open polyhedron (`1 ≤ n`) together with polynomial-tolerance
  accuracy guarantees for `approxLewisBarrierGrad`, `approxLewisBarrierHessLog`, and
  `approxLewisBarrierHessHigh`.
* `Optimization.not_lee_sidford_thirdDeriv_bound_finOne_halfLine`: `m = 1` half-line counterexample
  showing necessity of `2 ≤ m` in `lee_sidford_lewisPotential_thirdDeriv_bound`.
-/

open Filter InnerProductSpace Set Topology
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Optimization

/-! ### Matrix, Cauchy–Schwarz, and Hessian-Core Helpers -/

section MatrixHelpers

private def lwb2Gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Aᵀ * Matrix.diagonal w * A

private lemma lwb2Gram_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (j k : Fin n) : lwb2Gram A w j k = ∑ i, w i * A i j * A i k := by
  simp only [lwb2Gram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma lwb2Gram_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    (lwb2Gram A w)ᵀ = lwb2Gram A w := by
  simp [lwb2Gram, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma posSemidef_lwb2Gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (lwb2Gram A w).PosSemidef := by
  simpa only [lwb2Gram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same A

private lemma posDef_lwb2Gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) : (lwb2Gram A w).PosDef := by
  simpa only [lwb2Gram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same hA

private noncomputable def lwb2Proj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A * (lwb2Gram A w)⁻¹ * Aᵀ *
    Matrix.diagonal (fun i ↦ Real.sqrt (w i))

private lemma lwb2Proj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (i j : Fin m) :
    lwb2Proj A w i j = Real.sqrt (w i) * Real.sqrt (w j) * (A i ⬝ᵥ ((lwb2Gram A w)⁻¹ *ᵥ A j)) := by
  simp only [lwb2Proj, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    dotProduct, Matrix.mulVec, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma lwb2Proj_isSymm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    (lwb2Proj A w).IsSymm := by
  simp [Matrix.IsSymm, lwb2Proj, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    lwb2Gram_transpose, Matrix.mul_assoc]

private lemma lwb2Proj_posSemidef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (lwb2Proj A w).PosSemidef := by
  set C : Matrix (Fin n) (Fin m) ℝ := Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i))
  exact (show lwb2Proj A w = Cᴴ * (lwb2Gram A w)⁻¹ * C by
    simp [lwb2Proj, C, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc]) ▸ (posSemidef_lwb2Gram A hw).inv.conjTranspose_mul_mul_same C

private lemma lwb2Proj_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    lwb2Proj A w * lwb2Proj A w = lwb2Proj A w := by
  have hinv : (lwb2Gram A w)⁻¹ * lwb2Gram A w = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_lwb2Gram A hA hw).det_pos.ne')
  have hsqrt : Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)) = Matrix.diagonal w := by
    ext i j; by_cases hij : i = j <;> simp [hij, Real.mul_self_sqrt (hw _).le]
  rw [show lwb2Proj A w * lwb2Proj A w = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A *
      ((lwb2Gram A w)⁻¹ * (Aᵀ * (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (w i))) * A)) *
      (lwb2Gram A w)⁻¹ * Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) by
    simp only [lwb2Proj, Matrix.mul_assoc], hsqrt, ← lwb2Gram, hinv, Matrix.mul_one]; rfl

private lemma lwb2Proj_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) : lwb2Proj A w ≤ 1 := by
  rw [Matrix.le_iff]; set Q := (1 : Matrix (Fin m) (Fin m) ℝ) - lwb2Proj A w
  have hQ_sq : Qᴴ * Q = Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      (lwb2Proj_isSymm A w).eq]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      lwb2Proj_mul_self A hA hw]; abel
  exact show Q.PosSemidef from hQ_sq ▸ Matrix.posSemidef_conjTranspose_mul_self Q

private lemma lwb2_le_of_sub_eq {k : ℕ} {A B C D : Matrix (Fin k) (Fin k) ℝ} (h : A ≤ B)
    (heq : D - C = B - A) : C ≤ D := by rw [Matrix.le_iff] at h ⊢; rwa [heq]

private lemma lwb2_diag_conj_inv {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) {s : ℝ}
    (hs : 0 < s) :
    Matrix.diagonal u * (s • Matrix.diagonal u)⁻¹ * Matrix.diagonal u =
      s⁻¹ • Matrix.diagonal u := by
  have hinv_smul : (s • Matrix.diagonal u)⁻¹ = s⁻¹ • (Matrix.diagonal u)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hs.ne', one_smul]
      exact Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (Matrix.PosDef.diagonal hu).det_pos.ne'))
  have hinv_diag : (Matrix.diagonal u)⁻¹ = Matrix.diagonal (fun i ↦ (u i)⁻¹) :=
    Matrix.inv_eq_right_inv (by rw [Matrix.diagonal_mul_diagonal]; simp [fun i ↦ (hu i).ne'])
  rw [hinv_smul, Matrix.mul_smul, Matrix.smul_mul, hinv_diag]
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij, (hu _).ne']

private lemma lwb2_dot_symm {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Qᵀ = Q)
    (a b : Fin k → ℝ) : a ⬝ᵥ (Q *ᵥ b) = b ⬝ᵥ (Q *ᵥ a) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ, dotProduct_comm]

private lemma lwb2_psd_cauchySchwarz {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} (hQ : Q.PosSemidef)
    (a b : Fin k → ℝ) : (a ⬝ᵥ (Q *ᵥ b)) ^ 2 ≤ (a ⬝ᵥ (Q *ᵥ a)) * (b ⬝ᵥ (Q *ᵥ b)) := by
  have hsymm : Qᵀ = Q := (Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian).eq
  set aa := a ⬝ᵥ (Q *ᵥ a); set ab := a ⬝ᵥ (Q *ᵥ b); set bb := b ⬝ᵥ (Q *ᵥ b)
  have hbb : 0 ≤ bb := by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg b
  have hquad : ∀ t : ℝ, 0 ≤ aa + 2 * t * ab + t ^ 2 * bb := fun t ↦ by
    have h0 := hQ.dotProduct_mulVec_nonneg (a + t • b)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at h0
    rw [lwb2_dot_symm hsymm b a] at h0; dsimp only [aa, ab, bb]; linarith
  rcases eq_or_lt_of_le hbb with hbb0 | hbb_pos
  · have hab0 : ab = 0 := by
      by_contra hne
      have hval := hquad (-(aa + 1) / (2 * ab))
      have heq : 2 * (-(aa + 1) / (2 * ab)) * ab = -(aa + 1) := by
        have h2 : 2 * ab ≠ 0 := mul_ne_zero two_ne_zero hne; field_simp
      rw [← hbb0, mul_zero, add_zero, heq] at hval; linarith
    rw [hab0, ← hbb0]; norm_num
  · have hval := hquad (-ab / bb)
    have halg : aa + 2 * (-ab / bb) * ab + (-ab / bb) ^ 2 * bb = aa - ab ^ 2 / bb := by
      field_simp [hbb_pos.ne']; ring
    rw [halg, sub_nonneg, div_le_iff₀ hbb_pos] at hval; dsimp only [aa, ab, bb] at hval ⊢; linarith

private lemma lwb2_isOpen_polytope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} := by
  have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} =
      ⋂ i : Fin m, (fun x : EuclideanSpace ℝ (Fin n) ↦
        innerSL ℝ (WithLp.toLp 2 (A i)) x - b i) ⁻¹' Set.Ioi 0 := by
    ext x; simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      Matrix.mulVec, sub_pos]
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage ((innerSL ℝ (WithLp.toLp 2 (A i))).continuous.sub continuous_const)

private lemma lwb2_slack_lw {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i) :
    Function.Injective (polytopeSlackMatrix A b x).mulVec ∧
      (∀ i, polytopeSlackMatrix A b x i ≠ 0) ∧
      IsLpLewisWeight (polytopeSlackMatrix A b x) p
        (lpLewisWeight (polytopeSlackMatrix A b x) p) :=
  let hAx := injective_mulVec_polytopeSlackMatrix hA hx
  ⟨hAx, row_ne_zero_polytopeSlackMatrix hrows hx,
    isLpLewisWeight_lpLewisWeight hAx (row_ne_zero_polytopeSlackMatrix hrows hx) hp0⟩

private lemma lwb2_proj_sq_sum {m n : ℕ} {Ax : Matrix (Fin m) (Fin n) ℝ} {p : ℝ} (hp0 : 0 < p)
    (hAx : Function.Injective Ax.mulVec) (hrows : ∀ i, Ax i ≠ 0) :
    let u := lpLewisWeight Ax p; let w := fun i ↦ u i ^ (1 - 2 / p); let P₀ := lwb2Proj Ax w
    (∀ i, P₀ i i = u i) ∧ (∀ i, ∑ j, P₀ i j ^ 2 = u i) ∧
      (∀ i j, P₀ i j ^ 2 ≤ u i * u j) ∧ P₀ ⊙ P₀ ≤ Matrix.diagonal u := by
  dsimp only; have hu_lw := isLpLewisWeight_lpLewisWeight hAx hrows hp0
  set u := lpLewisWeight Ax p; set w : Fin m → ℝ := fun i ↦ u i ^ (1 - 2 / p)
  have hw_pos : ∀ i, 0 < w i := fun i ↦ Real.rpow_pos_of_pos (hu_lw.pos i) _
  set P₀ := lwb2Proj Ax w
  have hP_symm : ∀ a b, P₀ a b = P₀ b a := fun a b ↦
    congrFun (congrFun (lwb2Proj_isSymm Ax w).eq b) a
  have hP_diag : ∀ i, P₀ i i = u i := fun i ↦ by
    dsimp only [P₀]
    rw [lwb2Proj_apply, lwb2Gram, Real.mul_self_sqrt (hw_pos i).le, ← hu_lw.eq_apply i,
      ← Real.rpow_add (hu_lw.pos i), show 1 - 2 / p + 2 / p = 1 by ring, Real.rpow_one]
  have hP_sq_row : ∀ i, ∑ j, P₀ i j ^ 2 = u i := fun i ↦ by
    have hmul : (P₀ * P₀) i i = P₀ i i := congrFun (congrFun (lwb2Proj_mul_self Ax hAx hw_pos) i) i
    rw [Matrix.mul_apply, hP_diag i] at hmul
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hmul; rw [hP_symm j i, sq]
  have hP_entry_sq : ∀ i j, P₀ i j ^ 2 ≤ u i * u j := fun i j ↦ by
    have hij : P₀ i j = ∑ k, P₀ i k * P₀ j k := by
      have hmul : (P₀ * P₀) i j = P₀ i j :=
        congrFun (congrFun (lwb2Proj_mul_self Ax hAx hw_pos) i) j
      rw [Matrix.mul_apply] at hmul
      exact hmul.symm.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hP_symm k j])
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) (P₀ i) (P₀ j)
    rwa [← hij, hP_sq_row i, hP_sq_row j] at hcs
  have hP_had : P₀ ⊙ P₀ ≤ Matrix.diagonal u := by
    rw [show Matrix.diagonal u = Matrix.diagonal P₀.diag by
      ext i j; by_cases hij : i = j <;> simp [hij, hP_diag]]
    simpa only [one_smul] using
      (lwb2Proj_posSemidef Ax fun i ↦ (hw_pos i).le).hadamard_le_smul_diagonal_diag (M := (1 : ℝ))
        (by simpa only [one_smul] using lwb2Proj_le_one Ax hAx hw_pos)
  exact ⟨hP_diag, hP_sq_row, hP_entry_sq, hP_had⟩

private lemma lwb2_hessCore_bounds {m n : ℕ} {Ax : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    (hp : 4 ≤ p) (hAx : Function.Injective Ax.mulVec) (hrows : ∀ i, Ax i ≠ 0) :
    let α := 2 / (p - 2); let u := lpLewisWeight Ax p
    let P₀ := lwb2Proj Ax (fun i ↦ u i ^ (1 - 2 / p)); let W := Matrix.diagonal u
    let B := P₀ ⊙ P₀ + α • W; let M := (2 * (1 + α) ^ 2) • (W * B⁻¹ * W) - (1 + 2 * α) • W
    B.PosDef ∧ α • W ≤ B ∧ W ≤ M ∧ M ≤ (p + 3) • W ∧
      (2 * (1 + α) ^ 2) • (W * B⁻¹ * W) ≤ (2 + 2 * α) • M := by
  dsimp only; have hp0 : 0 < p := by linarith
  set α := 2 / (p - 2); have hα : 0 < α := div_pos zero_lt_two (by linarith)
  have h1α : 0 < 1 + α := by linarith
  set u := lpLewisWeight Ax p; set w : Fin m → ℝ := fun i ↦ u i ^ (1 - 2 / p)
  have hu_lw := isLpLewisWeight_lpLewisWeight hAx hrows hp0
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ Real.rpow_nonneg (hu_lw.pos i).le _
  set P₀ := lwb2Proj Ax w; set W := Matrix.diagonal u; set B := P₀ ⊙ P₀ + α • W
  set M := (2 * (1 + α) ^ 2) • (W * B⁻¹ * W) - (1 + 2 * α) • W
  have hPP_psd := (lwb2Proj_posSemidef Ax hw_nn).hadamard (lwb2Proj_posSemidef Ax hw_nn)
  have hB_pd : B.PosDef := (show B = α • W + P₀ ⊙ P₀ from add_comm _ _) ▸
    ((Matrix.PosDef.diagonal hu_lw.pos).smul hα).add_posSemidef hPP_psd
  have hαW_le_B : α • W ≤ B := by
    rw [Matrix.le_iff, show B - α • W = P₀ ⊙ P₀ by simp [B]]; exact hPP_psd
  have hB_le : B ≤ (1 + α) • W := lwb2_le_of_sub_eq (lwb2_proj_sq_sum hp0 hAx hrows).2.2.2
    (by ext i j; simp [B, W]; ring)
  have hW_le_M : W ≤ M := by
    have hconj := Matrix.transpose_mul_mul_le_of_le (hB_pd.inv_le_inv hB_le) W
    rw [Matrix.diagonal_transpose, lwb2_diag_conj_inv hu_lw.pos h1α] at hconj
    have h1 := smul_le_smul_of_nonneg_left hconj (by positivity : 0 ≤ 2 * (1 + α) ^ 2)
    rw [smul_smul, show 2 * (1 + α) ^ 2 * (1 + α)⁻¹ = 2 * (1 + α) by
      rw [sq, mul_assoc, mul_inv_cancel_right₀ h1α.ne']] at h1
    exact lwb2_le_of_sub_eq h1 (by ext i j; simp [M, W]; ring)
  have hM_le : M ≤ (p + 3) • W := by
    have hconj := Matrix.transpose_mul_mul_le_of_le
      (((Matrix.PosDef.diagonal hu_lw.pos).smul hα).inv_le_inv hαW_le_B) W
    rw [Matrix.diagonal_transpose, lwb2_diag_conj_inv hu_lw.pos hα] at hconj
    have hscalar : 2 * (1 + α) ^ 2 * α⁻¹ - (1 + 2 * α) ≤ p + 3 := by
      have h2α : 2 * α⁻¹ = p - 2 := by dsimp only [α]; rw [inv_div]; field_simp
      rw [show 2 * (1 + α) ^ 2 * α⁻¹ - (1 + 2 * α) = 2 * α⁻¹ + 3 by
        rw [inv_eq_one_div]; field_simp [hα.ne']; ring]; linarith
    have h1 := smul_le_smul_of_nonneg_left hconj (by positivity : 0 ≤ 2 * (1 + α) ^ 2)
    rw [smul_smul] at h1
    refine (show M ≤ (2 * (1 + α) ^ 2 * α⁻¹ - (1 + 2 * α)) • W by
      rw [Matrix.le_iff] at h1 ⊢; convert h1 using 1; ext i j; simp [M]; ring).trans ?_
    rw [Matrix.le_iff, ← sub_smul]
    exact (Matrix.PosDef.diagonal hu_lw.pos).posSemidef.smul (sub_nonneg.mpr hscalar)
  exact ⟨hB_pd, hαW_le_B, hW_le_M, hM_le, lwb2_le_of_sub_eq
    (smul_le_smul_of_nonneg_left hW_le_M (by positivity : 0 ≤ 1 + 2 * α))
    (by ext i j; simp [M]; ring)⟩

end MatrixHelpers

/-! ### $\ell_\infty$ Bootstrap and Perturbation Bounds on $h, r, \dot{u}_{\log}$ -/

section BootstrapBounds

private lemma lwb2_m_ge_two_scalar {m : ℕ} (hm : 2 ≤ m) :
    let p : ℝ := 4 + 4 * Real.log m
    (1 / 2 : ℝ) ≤ Real.log m ∧ 6 ≤ p ∧ p ≤ 12 * Real.log m ∧ (2 / (p - 2)) ≤ 1 / 2 ∧
      Real.log 2 < 1 ∧ Real.exp 1 < 3 ∧ p ^ ((5 : ℝ) / 2) ≤ 500 * (Real.log m) ^ ((5 : ℝ) / 2) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
    exact (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      ((((le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 2) (Real.exp_pos _)).mp h1).trans_eq
        (by norm_num)).trans hm2))
  set p : ℝ := 4 + 4 * Real.log m; have hp12 : p ≤ 12 * Real.log m := by dsimp only [p]; linarith
  have h12_52 : (12 : ℝ) ^ ((5 : ℝ) / 2) ≤ 500 := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num)
    (by rw [← Real.rpow_natCast ((12 : ℝ) ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
      show ((5 : ℝ) / 2) * (2 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]; norm_num)
  have hp52 : p ^ ((5 : ℝ) / 2) ≤ 500 * (Real.log m) ^ ((5 : ℝ) / 2) :=
    (Real.rpow_le_rpow (by dsimp only [p]; linarith) hp12 (by norm_num)).trans
      ((Real.mul_rpow (by norm_num) (by linarith)).trans_le
        (mul_le_mul_of_nonneg_right h12_52 (Real.rpow_nonneg (by linarith) _)))
  exact ⟨hlogm, by dsimp only [p]; linarith, hp12,
    by rw [div_le_div_iff₀ (by dsimp only [p]; linarith) zero_lt_two]; dsimp only [p]; linarith,
    Real.log_lt_iff_lt_exp zero_lt_two |>.mpr (by linarith [Real.exp_one_gt_d9]),
    by linarith [Real.exp_one_lt_d9], hp52⟩

private lemma lwb2_linf_bootstrap {m n : ℕ} (hm : 2 ≤ m) {Ax : Matrix (Fin m) (Fin n) ℝ}
    (hAx : Function.Injective Ax.mulVec) (hrows : ∀ i, Ax i ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    let p : ℝ := 4 + 4 * Real.log m; let u := lpLewisWeight Ax p
    let W := Matrix.diagonal u; let d := Ax *ᵥ v.ofLp
    (∀ i, d i ^ 2 ≤ 6 * (d ⬝ᵥ (W *ᵥ d))) ∧ (∀ i, |d i| ≤ 3 * Real.sqrt (d ⬝ᵥ (W *ᵥ d))) := by
  dsimp only; obtain ⟨_, hp6, _, _, hlog2, hexp3, _⟩ := lwb2_m_ge_two_scalar hm
  set p : ℝ := 4 + 4 * Real.log m; have hp0 : 0 < p := by linarith
  have hu_lw := isLpLewisWeight_lpLewisWeight hAx hrows hp0
  set u := lpLewisWeight Ax p; set w : Fin m → ℝ := fun i ↦ u i ^ (1 - 2 / p)
  set W := Matrix.diagonal u; set d := Ax *ᵥ v.ofLp; set G := lwb2Gram Ax w
  have hG_pd : G.PosDef := posDef_lwb2Gram Ax hAx fun i ↦ Real.rpow_pos_of_pos (hu_lw.pos i) _
  have hd_cs : ∀ i, d i ^ 2 ≤ u i ^ (2 / p) * ∑ j, w j * d j ^ 2 := fun i ↦ by
    have hinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne')
    have hdi : d i = Ax i ⬝ᵥ (G⁻¹ *ᵥ (G *ᵥ v.ofLp)) := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]; rfl
    have hquad_y : (G *ᵥ v.ofLp) ⬝ᵥ (G⁻¹ *ᵥ (G *ᵥ v.ofLp)) = ∑ j, w j * d j ^ 2 := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, lwb2Gram_transpose, dotProduct_comm (G *ᵥ v.ofLp)]
      rw [show v.ofLp ⬝ᵥ (lwb2Gram Ax w *ᵥ v.ofLp) = d ⬝ᵥ (Matrix.diagonal w *ᵥ d) by
        simp only [lwb2Gram, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose, d]]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrow : Ax i ⬝ᵥ (G⁻¹ *ᵥ Ax i) = u i ^ (2 / p) := by
      dsimp only [G, lwb2Gram, w]; exact (hu_lw.eq_apply i).symm
    have hcs := lwb2_psd_cauchySchwarz hG_pd.posSemidef.inv (Ax i) (G *ᵥ v.ofLp)
    rwa [← hdi, hquad_y, hrow] at hcs
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  set dmax2 : ℝ := Finset.univ.sup' hne fun j ↦ d j ^ 2
  have h_le_dmax : ∀ j, d j ^ 2 ≤ dmax2 := fun j ↦
    Finset.le_sup' (fun j ↦ d j ^ 2) (Finset.mem_univ j)
  have h4m_bound : (4 * (m : ℝ) ^ 2) ^ (2 / p) ≤ 3 := by
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [Real.rpow_def_of_pos (by positivity)]
    have hlog_eq : Real.log (4 * (m : ℝ) ^ 2) * (2 / p) = (4 / p) * (Real.log 2 + Real.log m) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hm_pos.ne'), Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hlt1 : (4 / p) * (Real.log 2 + Real.log m) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (by linarith : Real.log 2 + Real.log m ≤ 1 + Real.log m)
        (by positivity)).trans_eq (by dsimp only [p]; field_simp [hp0.ne'])
    rw [hlog_eq]; exact (Real.exp_le_exp.mpr hlt1).trans hexp3.le
  have hterm : ∀ j : Fin m, w j * d j ^ 2 ≤ (2 * (m : ℝ))⁻¹ * dmax2 + 3 * (u j * d j ^ 2) :=
    fun j ↦ by
      have huj : 0 < u j := hu_lw.pos j
      have hdmax_nn : 0 ≤ dmax2 := (sq_nonneg (d j)).trans (h_le_dmax j)
      rcases lt_or_ge (u j) ((4 * (m : ℝ) ^ 2)⁻¹) with hlt | hge
      · have hexp_ge : (1 / 2 : ℝ) ≤ 1 - 2 / p := by
          have : 2 / p ≤ 1 / 3 := (div_le_div_iff₀ hp0 (by norm_num)).mpr (by linarith); linarith
        have hw_le : w j ≤ (2 * (m : ℝ))⁻¹ :=
          (Real.sqrt_eq_rpow (u j) ▸
            Real.rpow_le_rpow_of_exponent_ge huj (hu_lw.le_one hAx hp0 j) hexp_ge).trans
              ((Real.sqrt_le_sqrt hlt.le).trans_eq (by
                rw [Real.sqrt_inv, show 4 * (m : ℝ) ^ 2 = (2 * (m : ℝ)) ^ 2 by ring,
                  Real.sqrt_sq (by positivity)]))
        linarith [mul_le_mul hw_le (h_le_dmax j) (sq_nonneg _) (by positivity),
          (by positivity : 0 ≤ 3 * (u j * d j ^ 2))]
      · have hm_pos : (0 : ℝ) < m := by positivity
        have hneg_rpow : u j ^ (-(2 / p)) ≤ (4 * (m : ℝ) ^ 2) ^ (2 / p) :=
          (Real.rpow_le_rpow_of_nonpos (by positivity) hge
            (neg_nonpos.mpr (by positivity))).trans_eq
              (by rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv])
        have hw_le : w j ≤ 3 * u j :=
          (show w j = u j * u j ^ (-(2 / p)) by
            dsimp only [w]; rw [sub_eq_add_neg, Real.rpow_add huj, Real.rpow_one]) ▸
            (mul_le_mul_of_nonneg_left (hneg_rpow.trans h4m_bound) huj.le).trans_eq (mul_comm _ 3)
        nlinarith [sq_nonneg (d j), (by positivity : 0 ≤ (2 * (m : ℝ))⁻¹ * dmax2)]
  have hsum_le : ∑ j, w j * d j ^ 2 ≤ (1 / 2 : ℝ) * dmax2 + 3 * (d ⬝ᵥ (W *ᵥ d)) := by
    rw [show d ⬝ᵥ (W *ᵥ d) = ∑ j, u j * d j ^ 2 by
      simp only [dotProduct, W, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq ?_
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.mul_sum]; congr 1; field_simp
  have hdi_boot : ∀ i, d i ^ 2 ≤ (1 / 2 : ℝ) * dmax2 + 3 * (d ⬝ᵥ (W *ᵥ d)) := fun i ↦
    (hd_cs i).trans ((mul_le_of_le_one_left
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (hu_lw.pos j).le _) (sq_nonneg _))
      (Real.rpow_le_one (hu_lw.pos i).le (hu_lw.le_one hAx hp0 i) (by positivity))).trans hsum_le)
  have hd_sq : ∀ i, d i ^ 2 ≤ 6 * (d ⬝ᵥ (W *ᵥ d)) := fun i ↦
    (h_le_dmax i).trans (by have hsup := Finset.sup'_le hne _ fun k _ ↦ hdi_boot k; linarith)
  refine ⟨hd_sq, fun i ↦ ?_⟩
  have hW_nn : 0 ≤ d ⬝ᵥ (W *ᵥ d) := by
    simpa only [star_trivial] using
      (Matrix.PosDef.diagonal hu_lw.pos).posSemidef.dotProduct_mulVec_nonneg d
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [sq_abs, mul_pow, Real.sq_sqrt hW_nn]; nlinarith [hd_sq i]

private lemma lwb2_step2_bounds {m n : ℕ} (hm : 2 ≤ m) {Ax : Matrix (Fin m) (Fin n) ℝ}
    (hAx : Function.Injective Ax.mulVec) (hrows : ∀ i, Ax i ≠ 0) (v : EuclideanSpace ℝ (Fin n)) :
    let p : ℝ := 4 + 4 * Real.log m; let α := 2 / (p - 2); let u := lpLewisWeight Ax p
    let P₀ := lwb2Proj Ax (fun i ↦ u i ^ (1 - 2 / p)); let W := Matrix.diagonal u
    let B := P₀ ⊙ P₀ + α • W; let M := (2 * (1 + α) ^ 2) • (W * B⁻¹ * W) - (1 + 2 * α) • W
    let d := Ax *ᵥ v.ofLp; let η := Real.sqrt (d ⬝ᵥ (M *ᵥ d))
    let h := B⁻¹ *ᵥ (W *ᵥ d); let r := -(1 + α) • h
    let udot : Fin m → ℝ := fun i ↦ 2 * (1 + α) * (d i - (1 + α) * h i)
    0 ≤ η ∧ d ⬝ᵥ (W *ᵥ d) ≤ η ^ 2 ∧ α * (h ⬝ᵥ (W *ᵥ h)) ≤ 2 * η ^ 2 ∧
      h ⬝ᵥ (W *ᵥ h) ≤ p * η ^ 2 ∧ (∀ i, |d i| ≤ 3 * η) ∧
      (∀ i, |h i| ≤ (5 / 4 : ℝ) * p ^ ((3 : ℝ) / 2) * η) ∧
      (∀ i, |r i| ≤ 2 * p ^ ((3 : ℝ) / 2) * η) ∧ (∀ i, |udot i| ≤ 7 * p ^ ((3 : ℝ) / 2) * η) := by
  dsimp only; obtain ⟨_, hp6, _, hα_half, _, _, _⟩ := lwb2_m_ge_two_scalar hm
  set p : ℝ := 4 + 4 * Real.log m; have hp0 : 0 < p := by linarith
  have hp4 : 4 ≤ p := by linarith
  set α := 2 / (p - 2); have hα : 0 < α := div_pos zero_lt_two (by linarith)
  set u := lpLewisWeight Ax p; set P₀ := lwb2Proj Ax (fun i ↦ u i ^ (1 - 2 / p))
  set W := Matrix.diagonal u; set B := P₀ ⊙ P₀ + α • W
  set M := (2 * (1 + α) ^ 2) • (W * B⁻¹ * W) - (1 + 2 * α) • W
  set d := Ax *ᵥ v.ofLp; set η := Real.sqrt (d ⬝ᵥ (M *ᵥ d))
  set h := B⁻¹ *ᵥ (W *ᵥ d); set r := -(1 + α) • h
  set udot : Fin m → ℝ := fun i ↦ 2 * (1 + α) * (d i - (1 + α) * h i)
  have hu_lw := isLpLewisWeight_lpLewisWeight hAx hrows hp0
  obtain ⟨hB_pd, hαW_le_B, hW_le_M, _, h2W_le_2aM⟩ := lwb2_hessCore_bounds hp4 hAx hrows
  have hW_nn : 0 ≤ d ⬝ᵥ (W *ᵥ d) := by
    simpa only [star_trivial] using
      (Matrix.PosDef.diagonal hu_lw.pos).posSemidef.dotProduct_mulVec_nonneg d
  have hWM_le : d ⬝ᵥ (W *ᵥ d) ≤ d ⬝ᵥ (M *ᵥ d) := Matrix.dotProduct_mulVec_le_of_loewner hW_le_M d
  have hη_sq : η ^ 2 = d ⬝ᵥ (M *ᵥ d) := Real.sq_sqrt (hW_nn.trans hWM_le)
  have hη_nn : 0 ≤ η := Real.sqrt_nonneg _
  have hd_abs : ∀ i, |d i| ≤ 3 * η := fun i ↦
    ((lwb2_linf_bootstrap hm hAx hrows v).2 i).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hWM_le) (by norm_num))
  have hBh : B *ᵥ h = W *ᵥ d := by
    dsimp only [h]; rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne'), Matrix.one_mulVec]
  have hB_quad : h ⬝ᵥ (B *ᵥ h) = d ⬝ᵥ ((W * B⁻¹ * W) *ᵥ d) := by
    rw [hBh, (lwb2_dot_symm (Matrix.diagonal_transpose u) d (B⁻¹ *ᵥ (W *ᵥ d))).symm,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hB_le_2η : h ⬝ᵥ (B *ᵥ h) ≤ 2 * η ^ 2 := by
    have h1 := Matrix.dotProduct_mulVec_le_of_loewner h2W_le_2aM d
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, ← hB_quad, ← hη_sq] at h1
    have hBh_nn : 0 ≤ h ⬝ᵥ (B *ᵥ h) := by
      simpa only [star_trivial] using hB_pd.posSemidef.dotProduct_mulVec_nonneg h
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith [hα.le] : (2 : ℝ) ≤ 2 * (1 + α) ^ 2) hBh_nn,
      sq_nonneg η]
  have hα_Wh : α * (h ⬝ᵥ (W *ᵥ h)) ≤ 2 * η ^ 2 := by
    have h1 := Matrix.dotProduct_mulVec_le_of_loewner hαW_le_B h
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1; exact h1.trans hB_le_2η
  have hWh_le : h ⬝ᵥ (W *ᵥ h) ≤ p * η ^ 2 := by
    have h2α_inv : 2 * α⁻¹ = p - 2 := by dsimp only [α]; rw [inv_div]; field_simp
    calc h ⬝ᵥ (W *ᵥ h) = α⁻¹ * (α * (h ⬝ᵥ (W *ᵥ h))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
      _ ≤ α⁻¹ * (2 * η ^ 2) := mul_le_mul_of_nonneg_left hα_Wh (inv_nonneg.mpr hα.le)
      _ ≤ p * η ^ 2 := by rw [← mul_assoc, mul_comm α⁻¹ 2, h2α_inv]; nlinarith [sq_nonneg η]
  have hWh_sum : h ⬝ᵥ (W *ᵥ h) = ∑ j, u j * h j ^ 2 := by
    simp only [dotProduct, W, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP2h_abs : ∀ i, |((P₀ ⊙ P₀) *ᵥ h) i| ≤ u i * Real.sqrt (h ⬝ᵥ (W *ᵥ h)) := fun i ↦ by
    obtain ⟨_, hP_sq_row, hP_entry_sq, _⟩ := lwb2_proj_sq_sum hp0 hAx hrows
    set c : Fin m → ℝ := fun j ↦ P₀ i j ^ 2 / Real.sqrt (u j)
    set y : Fin m → ℝ := fun j ↦ Real.sqrt (u j) * |h j|
    have hcy : ∑ j, c j * y j = ∑ j, P₀ i j ^ 2 * |h j| := Finset.sum_congr rfl fun j _ ↦ by
      have hne : Real.sqrt (u j) ≠ 0 := (Real.sqrt_pos.mpr (hu_lw.pos j)).ne'
      dsimp only [c, y]; field_simp [hne]
    have hc2 : ∑ j, c j ^ 2 ≤ u i ^ 2 :=
      (Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [c]; rw [div_pow, Real.sq_sqrt (hu_lw.pos j).le]; ring :
        ∑ j, c j ^ 2 = ∑ j, P₀ i j ^ 2 * (P₀ i j ^ 2 / u j)).trans_le
        ((Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ((div_le_iff₀ (hu_lw.pos j)).mpr
          (hP_entry_sq i j)) (sq_nonneg _)).trans_eq
          (by rw [← Finset.sum_mul, hP_sq_row i, sq]))
    have hy2 : ∑ j, y j ^ 2 = h ⬝ᵥ (W *ᵥ h) := by
      rw [hWh_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [y]; rw [mul_pow, Real.sq_sqrt (hu_lw.pos j).le, sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) c y
    rw [hcy, hy2] at hcs
    have h_abs_sum : |((P₀ ⊙ P₀) *ᵥ h) i| ≤ ∑ j, P₀ i j ^ 2 * |h j| := by
      rw [Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Matrix.hadamard_apply, abs_mul, ← sq, abs_of_nonneg (sq_nonneg _)]
    exact h_abs_sum.trans (le_of_pow_le_pow_left₀ two_ne_zero
      (mul_nonneg (hu_lw.pos i).le (Real.sqrt_nonneg _))
      (hcs.trans ((mul_le_mul_of_nonneg_right hc2 (by rw [← hy2]; positivity)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (by rw [← hy2]; positivity)]))))
  have hp32_eq : Real.sqrt p * p = p ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, mul_comm, ← Real.rpow_one_add' hp0.le (by norm_num)]; norm_num
  have hh_abs : ∀ i, |h i| ≤ (5 / 4 : ℝ) * p ^ ((3 : ℝ) / 2) * η := fun i ↦ by
    have hui : 0 < u i := hu_lw.pos i
    have hrow : α * u i * h i = u i * d i - ((P₀ ⊙ P₀) *ᵥ h) i := by
      have hBi := congrFun hBh i
      simp only [B, W, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] at hBi; linarith
    have hαu_pos : 0 < α * u i := mul_pos hα hui
    have hαu_abs : α * u i * |h i| ≤ u i * (|d i| + Real.sqrt (h ⬝ᵥ (W *ᵥ h))) := by
      rw [← abs_of_pos hαu_pos, ← abs_mul, hrow]
      exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos hui]; linarith [hP2h_abs i])
    have hh_le_raw : |h i| ≤ α⁻¹ * (|d i| + Real.sqrt (h ⬝ᵥ (W *ᵥ h))) :=
      le_of_mul_le_mul_left (hαu_abs.trans_eq (by have := hα.ne'; field_simp)) hαu_pos
    have h3_le : (3 : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt p := le_of_pow_le_pow_left₀ two_ne_zero
      (by positivity) (by rw [mul_pow, Real.sq_sqrt hp0.le]; norm_num; linarith)
    have hα_inv_le : α⁻¹ ≤ p / 2 := by dsimp only [α]; rw [inv_div]; linarith
    have hsqrt_Wh : Real.sqrt (h ⬝ᵥ (W *ᵥ h)) ≤ Real.sqrt p * η :=
      (Real.sqrt_le_sqrt hWh_le).trans_eq (by rw [Real.sqrt_mul hp0.le, Real.sqrt_sq hη_nn])
    have hd_p : |d i| ≤ (3 / 2 : ℝ) * (Real.sqrt p * η) :=
      (hd_abs i).trans ((mul_le_mul_of_nonneg_right h3_le hη_nn).trans_eq (by ring))
    have hsum_le : |d i| + Real.sqrt (h ⬝ᵥ (W *ᵥ h)) ≤ (5 / 2 : ℝ) * (Real.sqrt p * η) := by
      linarith [hd_p, hsqrt_Wh]
    exact (hh_le_raw.trans ((mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hα.le)).trans
      (mul_le_mul_of_nonneg_right hα_inv_le (by positivity)))).trans_eq (by rw [← hp32_eq]; ring)
  have hr_abs : ∀ i, |r i| ≤ 2 * p ^ ((3 : ℝ) / 2) * η := fun i ↦ by
    simp only [r, Pi.smul_apply, smul_eq_mul, abs_neg, abs_mul,
      abs_of_pos (by linarith : 0 < 1 + α)]
    have hp32_nn : 0 ≤ p ^ ((3 : ℝ) / 2) * η := mul_nonneg (Real.rpow_nonneg hp0.le _) hη_nn
    nlinarith [mul_le_mul_of_nonneg_left (hh_abs i) (by linarith : 0 ≤ 1 + α)]
  have hudot_abs : ∀ i, |udot i| ≤ 7 * p ^ ((3 : ℝ) / 2) * η := fun i ↦ by
    dsimp only [udot]; rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * (1 + α))]
    have h3_le_p32 : (3 : ℝ) ≤ (1 / 4 : ℝ) * p ^ ((3 : ℝ) / 2) := by
      have hsq : (144 : ℝ) ≤ p ^ 3 :=
        (by norm_num : (144 : ℝ) ≤ 6 ^ 3).trans (pow_le_pow_left₀ (by norm_num) hp6 3)
      rw [show p ^ ((3 : ℝ) / 2) = Real.sqrt (p ^ 3) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast p 3, ← Real.rpow_mul hp0.le]; norm_num]
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
        (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
    have hp32_nn : 0 ≤ p ^ ((3 : ℝ) / 2) * η := mul_nonneg (Real.rpow_nonneg hp0.le _) hη_nn
    have hd_small : |d i| ≤ (1 / 4 : ℝ) * p ^ ((3 : ℝ) / 2) * η :=
      (hd_abs i).trans (by nlinarith [mul_le_mul_of_nonneg_right h3_le_p32 hη_nn])
    have hh_scaled : |(1 + α) * h i| ≤ (15 / 8 : ℝ) * p ^ ((3 : ℝ) / 2) * η := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + α)]; nlinarith [hh_abs i]
    nlinarith [mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith :
      |d i| + |(1 + α) * h i| ≤ (17 / 8 : ℝ) * p ^ ((3 : ℝ) / 2) * η))
        (by linarith : 0 ≤ 2 * (1 + α))]
  exact ⟨hη_nn, hη_sq ▸ hWM_le, hα_Wh, hWh_le, hd_abs, hh_abs, hr_abs, hudot_abs⟩

end BootstrapBounds

end Optimization

public section

namespace Optimization

/-! ### Exact Directional Third-Derivative Identity Along $x + t v$ -/

section Step3Calculus

open scoped Matrix.Norms.Operator

private lemma lwb2_hasDerivAt_pi {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ι → E} {f' : ι → E}
    (h : ∀ i, HasDerivAt (fun t ↦ f t i) (f' i) 0) : HasDerivAt f f' 0 := by
  let _ := Fintype.ofFinite ι
  exact ((hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt).hasDerivAt).congr_deriv
    (funext fun i ↦ one_smul ℝ (f' i))

private lemma lwb2_hasDerivAt_pi_apply {ι E : Type*} [Finite ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → ι → E} {f' : ι → E}
    (h : HasDerivAt f f' 0) (i : ι) : HasDerivAt (fun t ↦ f t i) (f' i) 0 := by
  let _ := Fintype.ofFinite ι
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h

private lemma lwb2_hasDerivAt_dot {m : ℕ} {a b : ℝ → Fin m → ℝ} {a' b' : Fin m → ℝ}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) :
    HasDerivAt (fun t ↦ a t ⬝ᵥ b t) (a' ⬝ᵥ b 0 + a 0 ⬝ᵥ b') 0 := by
  simpa [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun i _ ↦
    (lwb2_hasDerivAt_pi_apply ha i).mul (lwb2_hasDerivAt_pi_apply hb i)

private lemma lwb2_hasDerivAt_diag {m : ℕ} {v : ℝ → Fin m → ℝ} {v' : Fin m → ℝ}
    (hv : HasDerivAt v v' 0) : HasDerivAt (fun t ↦ Matrix.diagonal (v t)) (Matrix.diagonal v') 0 :=
  let L : (Fin m → ℝ) →L[ℝ] Matrix (Fin m) (Fin m) ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.diagonal, map_add' := fun _ _ ↦ (Matrix.diagonal_add _ _).symm
      map_smul' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [h] }
  L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv

private lemma lwb2_hasDerivAt_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {v : ℝ → Fin m → ℝ} {v' : Fin m → ℝ} (hv : HasDerivAt v v' 0) :
    HasDerivAt (fun t ↦ lwb2Gram A (v t)) (lwb2Gram A v') 0 :=
  let L : (Fin m → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ := LinearMap.toContinuousLinearMap
    { toFun := lwb2Gram A
      map_add' := fun _ _ ↦ by ext j k; simp [lwb2Gram_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext j k; simp only [lwb2Gram_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hv

private lemma lwb2_hasDerivAt_conj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {Q : ℝ → Matrix (Fin n) (Fin n) ℝ} {Q' : Matrix (Fin n) (Fin n) ℝ} (hQ : HasDerivAt Q Q' 0) :
    HasDerivAt (fun t ↦ A * Q t * Aᵀ) (A * Q' * Aᵀ) 0 :=
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ A * M * Aᵀ, map_add' := fun _ _ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hQ

private lemma lwb2_hasDerivAt_matrix_apply {m n : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin n) ℝ} {M' : Matrix (Fin m) (Fin n) ℝ}
    (hM : HasDerivAt M M' 0) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun t ↦ M t i j) (M' i j) 0 :=
  let L : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hM

private lemma lwb2_hasDerivAt_ofEntries {m n : ℕ}
    {X : ℝ → Fin m → Fin n → ℝ} {X' : Fin m → Fin n → ℝ} (hX : HasDerivAt X X' 0) :
    HasDerivAt (fun t ↦ Matrix.of (X t)) (Matrix.of X') 0 :=
  let L : (Fin m → Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ := LinearMap.toContinuousLinearMap
    { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hX

private lemma lwb2_hasDerivAt_hadamard {m : ℕ} {X Y : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {X' Y' : Matrix (Fin m) (Fin m) ℝ} (hX : HasDerivAt X X' 0) (hY : HasDerivAt Y Y' 0) :
    HasDerivAt (fun t ↦ X t ⊙ Y t) (X' ⊙ Y 0 + X 0 ⊙ Y') 0 :=
  (lwb2_hasDerivAt_ofEntries (lwb2_hasDerivAt_pi fun i ↦ lwb2_hasDerivAt_pi fun j ↦
    (lwb2_hasDerivAt_matrix_apply hX i j).mul
      (lwb2_hasDerivAt_matrix_apply hY i j))).congr_deriv (by ext i j; rfl)

private lemma lwb2_hasDerivAt_mulVec {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ}
    {M' : Matrix (Fin m) (Fin m) ℝ} {v : ℝ → Fin m → ℝ} {v' : Fin m → ℝ}
    (hM : HasDerivAt M M' 0) (hv : HasDerivAt v v' 0) :
    HasDerivAt (fun t ↦ M t *ᵥ v t) (M' *ᵥ v 0 + M 0 *ᵥ v') 0 := lwb2_hasDerivAt_pi fun i ↦ by
  simpa [Matrix.mulVec, dotProduct, Matrix.add_mulVec, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun j _ ↦
      (lwb2_hasDerivAt_matrix_apply hM i j).mul (lwb2_hasDerivAt_pi_apply hv j)

private lemma lwb2_hasDerivAt_matrix_inv {k : ℕ} {M : ℝ → Matrix (Fin k) (Fin k) ℝ}
    {M' : Matrix (Fin k) (Fin k) ℝ} (hM_pd : (M 0).PosDef) (hM : HasDerivAt M M' 0) :
    HasDerivAt (fun t ↦ (M t)⁻¹) (-(M 0)⁻¹ * M' * (M 0)⁻¹) 0 := by
  have hu := hM_pd.isUnit
  have hcomp := (hasFDerivAt_ringInverse hu.unit).comp_hasDerivAt (0 : ℝ) hM
  rw [show (↑hu.unit⁻¹ : Matrix (Fin k) (Fin k) ℝ) = (M 0)⁻¹ by
    rw [← Ring.inverse_unit hu.unit, IsUnit.unit_spec, Matrix.nonsing_inv_eq_ringInverse]] at hcomp
  refine (hcomp.congr_of_eventuallyEq
    (EventuallyEq.of_eq (funext fun _ ↦ Matrix.nonsing_inv_eq_ringInverse _))).congr_deriv ?_
  simp [Matrix.mul_assoc]

private lemma lwb2_P0_deriv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {e₀ r : Fin m → ℝ} {GA₀ : Matrix (Fin n) (Fin n) ℝ} {P₀ : Matrix (Fin m) (Fin m) ℝ}
    {e_fn : ℝ → Fin m → ℝ} {GA_fn : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hGA0_pd : GA₀.PosDef) (he0 : e_fn 0 = e₀) (hGA0 : GA_fn 0 = GA₀)
    (hGA_eq : GA_fn = fun t ↦ lwb2Gram A fun i ↦ e_fn t i ^ 2)
    (hP0_eq : P₀ = Matrix.diagonal e₀ * (A * GA₀⁻¹ * Aᵀ) * Matrix.diagonal e₀)
    (hde : HasDerivAt e_fn (fun i ↦ r i * e₀ i) 0) :
    HasDerivAt (fun t ↦ Matrix.diagonal (e_fn t) * (A * (GA_fn t)⁻¹ * Aᵀ) *
      Matrix.diagonal (e_fn t))
      (Matrix.diagonal r * P₀ + P₀ * Matrix.diagonal r -
        (2 : ℝ) • (P₀ * Matrix.diagonal r * P₀)) 0 := by
  set GA' := lwb2Gram A fun i ↦ 2 * r i * e₀ i ^ 2
  have hdGA : HasDerivAt GA_fn GA' 0 := hGA_eq ▸ lwb2_hasDerivAt_gram A
    (lwb2_hasDerivAt_pi fun i ↦ ((lwb2_hasDerivAt_pi_apply hde i).pow 2).congr_deriv
      (by rw [he0]; ring))
  have hdQ : HasDerivAt (fun t ↦ A * (GA_fn t)⁻¹ * Aᵀ) (A * (-GA₀⁻¹ * GA' * GA₀⁻¹) * Aᵀ) 0 := by
    refine (lwb2_hasDerivAt_conj A (lwb2_hasDerivAt_matrix_inv (hGA0.symm ▸ hGA0_pd) hdGA))
      |>.congr_deriv ?_
    rw [hGA0]
  refine (((lwb2_hasDerivAt_diag hde).fun_mul hdQ).fun_mul
    (lwb2_hasDerivAt_diag hde)).congr_deriv ?_
  have hDr : Matrix.diagonal (fun i ↦ r i * e₀ i) = Matrix.diagonal r * Matrix.diagonal e₀ := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hrD : Matrix.diagonal (fun i ↦ r i * e₀ i) = Matrix.diagonal e₀ * Matrix.diagonal r := by
    ext i j; by_cases h : i = j <;> simp [h]; ring
  have hGA'_eq : GA' = Aᵀ * Matrix.diagonal e₀ * ((2 : ℝ) • Matrix.diagonal r) *
      Matrix.diagonal e₀ * A := by
    ext j k; simp only [GA', lwb2Gram_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hGA0, he0, Matrix.add_mul, Matrix.mul_assoc (Matrix.diagonal (fun i ↦ r i * e₀ i)),
    Matrix.mul_assoc (Matrix.diagonal e₀)]
  have ht1 : Matrix.diagonal (fun i ↦ r i * e₀ i) * (A * GA₀⁻¹ * Aᵀ * Matrix.diagonal e₀) =
      Matrix.diagonal r * P₀ := by
    rw [hDr, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal e₀), ← hP0_eq]
  have ht3 : Matrix.diagonal e₀ * (A * GA₀⁻¹ * Aᵀ) * Matrix.diagonal (fun i ↦ r i * e₀ i) =
      P₀ * Matrix.diagonal r := by rw [hrD, ← Matrix.mul_assoc, ← hP0_eq]
  have ht2 : Matrix.diagonal e₀ * (A * (-GA₀⁻¹ * GA' * GA₀⁻¹) * Aᵀ * Matrix.diagonal e₀) =
      -((2 : ℝ) • (P₀ * Matrix.diagonal r * P₀)) := by
    rw [hGA'_eq]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    rw [show Matrix.diagonal e₀ * (A * (GA₀⁻¹ * (Aᵀ * (Matrix.diagonal e₀ *
        (((2 : ℝ) • Matrix.diagonal r) * (Matrix.diagonal e₀ * (A * (GA₀⁻¹ * (Aᵀ *
          Matrix.diagonal e₀))))))))) = P₀ * ((2 : ℝ) • Matrix.diagonal r) * P₀ by
      simp only [hP0_eq, Matrix.mul_assoc]]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [ht1, ht2, ht3, sub_eq_add_neg]; abel

private lemma lwb2_curve_deriv {m : ℕ} {α : ℝ}
    {u d h : Fin m → ℝ} {P₀ B M Wdot P0dot Bdot : Matrix (Fin m) (Fin m) ℝ}
    {u_fn d_fn : ℝ → Fin m → ℝ} {P0_fn : ℝ → Matrix (Fin m) (Fin m) ℝ}
    (hB_pd : B.PosDef) (hB_symm : Bᵀ = B) (hWdot_symm : Wdotᵀ = Wdot)
    (hB_eq : B = P₀ ⊙ P₀ + α • Matrix.diagonal u)
    (hM_eq : M = (2 * (1 + α) ^ 2) • (Matrix.diagonal u * B⁻¹ * Matrix.diagonal u) -
      (1 + 2 * α) • Matrix.diagonal u)
    (hh_eq : h = B⁻¹ *ᵥ (Matrix.diagonal u *ᵥ d))
    (hBdot_eq : Bdot = (2 : ℝ) • (P₀ ⊙ P0dot) + α • Wdot)
    (hu0 : u_fn 0 = u) (hd0 : d_fn 0 = d) (hP0_0 : P0_fn 0 = P₀)
    (hdu : HasDerivAt u_fn (fun i ↦ u i * ((Wdot i i) / (u i))) 0)
    (hWdot_eq : Wdot = Matrix.diagonal fun i ↦ u i * ((Wdot i i) / (u i)))
    (hdd : HasDerivAt d_fn (fun i ↦ -(d i ^ 2)) 0) (hdP0 : HasDerivAt P0_fn P0dot 0) :
    let B_fn : ℝ → Matrix (Fin m) (Fin m) ℝ :=
      fun t ↦ P0_fn t ⊙ P0_fn t + α • Matrix.diagonal (u_fn t)
    let Wd_fn : ℝ → (Fin m → ℝ) := fun t ↦ Matrix.diagonal (u_fn t) *ᵥ d_fn t
    let h_fn : ℝ → (Fin m → ℝ) := fun t ↦ (B_fn t)⁻¹ *ᵥ Wd_fn t
    let g_fn : ℝ → ℝ := fun t ↦
      2 * (1 + α) ^ 2 * (Wd_fn t ⬝ᵥ h_fn t) - (1 + 2 * α) * (d_fn t ⬝ᵥ Wd_fn t)
    HasDerivAt g_fn
      (-2 * ((fun i ↦ d i ^ 2) ⬝ᵥ (M *ᵥ d)) + 4 * (1 + α) ^ 2 * (d ⬝ᵥ (Wdot *ᵥ h)) -
        2 * (1 + α) ^ 2 * (h ⬝ᵥ (Bdot *ᵥ h)) - (1 + 2 * α) * (d ⬝ᵥ (Wdot *ᵥ d))) 0 := by
  dsimp only; set W := Matrix.diagonal u
  set B_fn : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun t ↦ P0_fn t ⊙ P0_fn t + α • Matrix.diagonal (u_fn t)
  have hB0 : B_fn 0 = B := by simp [B_fn, hP0_0, hu0, hB_eq, W]
  have hdW : HasDerivAt (fun t ↦ Matrix.diagonal (u_fn t)) Wdot 0 :=
    (lwb2_hasDerivAt_diag hdu).congr_deriv hWdot_eq.symm
  have hdB' : HasDerivAt B_fn Bdot 0 := by
    refine ((lwb2_hasDerivAt_hadamard hdP0 hdP0).add (hdW.const_smul α)).congr_deriv ?_
    rw [hP0_0, hBdot_eq]; ext i j; simp; ring
  set Wd_fn : ℝ → (Fin m → ℝ) := fun t ↦ Matrix.diagonal (u_fn t) *ᵥ d_fn t
  have hWd0 : Wd_fn 0 = W *ᵥ d := by simp [Wd_fn, hu0, hd0, W]
  have hdWd : HasDerivAt Wd_fn (Wdot *ᵥ d - W *ᵥ fun i ↦ d i ^ 2) 0 := by
    refine (lwb2_hasDerivAt_mulVec hdW hdd).congr_deriv ?_
    rw [hu0, hd0, show (fun i ↦ -(d i ^ 2)) = -(fun i ↦ d i ^ 2) from rfl, Matrix.mulVec_neg]
    exact sub_eq_add_neg _ _
  set h_fn : ℝ → (Fin m → ℝ) := fun t ↦ (B_fn t)⁻¹ *ᵥ Wd_fn t
  have hh0 : h_fn 0 = h := by simp [h_fn, hB0, hWd0, hh_eq, W]
  have hdh : HasDerivAt h_fn
      (-(B⁻¹ *ᵥ (Bdot *ᵥ h)) + B⁻¹ *ᵥ (Wdot *ᵥ d - W *ᵥ fun i ↦ d i ^ 2)) 0 := by
    refine (lwb2_hasDerivAt_mulVec (lwb2_hasDerivAt_matrix_inv (hB0 ▸ hB_pd) hdB')
      hdWd).congr_deriv ?_
    rw [hB0, hWd0, Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← hh_eq]
  refine (((lwb2_hasDerivAt_dot hdWd hdh).const_mul (2 * (1 + α) ^ 2)).sub
    ((lwb2_hasDerivAt_dot hdd hdWd).const_mul (1 + 2 * α))).congr_deriv ?_
  rw [hh0, hWd0, hd0]
  have hBinv_symm : (B⁻¹)ᵀ = B⁻¹ := by rw [Matrix.transpose_nonsing_inv, hB_symm]
  have hW_symm : Wᵀ = W := Matrix.diagonal_transpose _
  have hid1 : (W *ᵥ d) ⬝ᵥ (-(B⁻¹ *ᵥ (Bdot *ᵥ h)) + B⁻¹ *ᵥ (Wdot *ᵥ d - W *ᵥ fun i ↦ d i ^ 2)) =
      -(h ⬝ᵥ (Bdot *ᵥ h)) + (Wdot *ᵥ d - W *ᵥ fun i ↦ d i ^ 2) ⬝ᵥ h := by
    rw [dotProduct_add, dotProduct_neg, lwb2_dot_symm hBinv_symm (W *ᵥ d) (Bdot *ᵥ h),
      lwb2_dot_symm hBinv_symm (W *ᵥ d) (Wdot *ᵥ d - W *ᵥ fun i ↦ d i ^ 2), ← hh_eq,
      dotProduct_comm (Bdot *ᵥ h) h]
  have hid2 : (Wdot *ᵥ d - W *ᵥ fun i ↦ d i ^ 2) ⬝ᵥ h =
      d ⬝ᵥ (Wdot *ᵥ h) - (fun i ↦ d i ^ 2) ⬝ᵥ (W *ᵥ h) := by
    rw [sub_dotProduct, dotProduct_comm _ h, dotProduct_comm _ h, lwb2_dot_symm hWdot_symm h d,
      lwb2_dot_symm hW_symm h (fun i ↦ d i ^ 2)]
  have hid3 : (fun i ↦ -(d i ^ 2)) ⬝ᵥ (W *ᵥ d) + d ⬝ᵥ (Wdot *ᵥ d - W *ᵥ fun i ↦ d i ^ 2) =
      -2 * ((fun i ↦ d i ^ 2) ⬝ᵥ (W *ᵥ d)) + d ⬝ᵥ (Wdot *ᵥ d) := by
    rw [show (fun i ↦ -(d i ^ 2)) = -(fun i ↦ d i ^ 2) from rfl, neg_dotProduct, dotProduct_sub,
      lwb2_dot_symm hW_symm d (fun i ↦ d i ^ 2)]; ring
  have hM_quad : (fun i ↦ d i ^ 2) ⬝ᵥ (M *ᵥ d) =
      2 * (1 + α) ^ 2 * ((fun i ↦ d i ^ 2) ⬝ᵥ (W *ᵥ h)) -
        (1 + 2 * α) * ((fun i ↦ d i ^ 2) ⬝ᵥ (W *ᵥ d)) := by
    rw [hM_eq]; simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, ← Matrix.mulVec_mulVec, ← hh_eq]
  rw [hid1, hid2, hid3, hM_quad]; ring

private lemma lwb2_thirdDeriv_formula {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {p α : ℝ} (hp : 4 ≤ p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i)
    (v : EuclideanSpace ℝ (Fin n)) (u d h r udot : Fin m → ℝ)
    (P₀ B M Wdot P0dot Bdot : Matrix (Fin m) (Fin m) ℝ)
    (hα_eq : α = 2 / (p - 2)) (hu_eq : u = lpLewisWeight (polytopeSlackMatrix A b x) p)
    (hP0_eq : P₀ = lwb2Proj (polytopeSlackMatrix A b x) (fun i ↦ u i ^ (1 - 2 / p)))
    (hB_eq : B = P₀ ⊙ P₀ + α • Matrix.diagonal u)
    (hM_eq : M = (2 * (1 + α) ^ 2) • (Matrix.diagonal u * B⁻¹ * Matrix.diagonal u) -
      (1 + 2 * α) • Matrix.diagonal u)
    (hd_eq : d = polytopeSlackMatrix A b x *ᵥ v.ofLp)
    (hh_eq : h = B⁻¹ *ᵥ (Matrix.diagonal u *ᵥ d)) (hr_eq : r = -(1 + α) • h)
    (hudot_eq : udot = fun i ↦ 2 * (1 + α) * (d i - (1 + α) * h i))
    (hWdot_eq : Wdot = Matrix.diagonal fun i ↦ u i * udot i)
    (hP0dot_eq : P0dot = Matrix.diagonal r * P₀ + P₀ * Matrix.diagonal r -
      (2 : ℝ) • (P₀ * Matrix.diagonal r * P₀))
    (hBdot_eq : Bdot = (2 : ℝ) • (P₀ ⊙ P0dot) + α • Wdot) :
    iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![v, v, v] =
      -2 * ((fun i ↦ d i ^ 2) ⬝ᵥ (M *ᵥ d)) + 4 * (1 + α) ^ 2 * (d ⬝ᵥ (Wdot *ᵥ h)) -
        2 * (1 + α) ^ 2 * (h ⬝ᵥ (Bdot *ᵥ h)) - (1 + 2 * α) * (d ⬝ᵥ (Wdot *ᵥ d)) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 2 < p := by linarith
  set Ax := polytopeSlackMatrix A b x; set w : Fin m → ℝ := fun i ↦ u i ^ (1 - 2 / p)
  set W := Matrix.diagonal u
  obtain ⟨hAx, hAx_rows, hu_lw⟩ := lwb2_slack_lw hp0 hA hrows hx
  have hu_lw' : IsLpLewisWeight Ax p u := hu_eq ▸ hu_lw
  have hB_pd : B.PosDef := by
    have hb := (lwb2_hessCore_bounds hp hAx hAx_rows).1
    rwa [← hα_eq, ← hu_eq, ← hP0_eq, ← hB_eq] at hb
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hmem_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ {y | ∀ i, b i < (A *ᵥ y.ofLp) i} :=
    hγ.continuousAt.eventually ((lwb2_isOpen_polytope A b).mem_nhds (by simpa [γ] using hx))
  set s_fn : ℝ → Fin m → ℝ := fun t i ↦ (A *ᵥ (γ t).ofLp) i - b i
  have hs0 : ∀ i, s_fn 0 i = (A *ᵥ x.ofLp) i - b i := fun i ↦ by simp [s_fn, γ]
  have hs0_pos : ∀ i, 0 < s_fn 0 i := fun i ↦ by rw [hs0 i]; exact sub_pos.mpr (hx i)
  have hds : ∀ i, HasDerivAt (fun t ↦ s_fn t i) ((A *ᵥ v.ofLp) i) 0 := fun i ↦ by
    have heq : (fun t ↦ s_fn t i) = fun t ↦ (A *ᵥ x.ofLp) i - b i + t * (A *ᵥ v.ofLp) i :=
      funext fun t ↦ by simp [s_fn, γ, Matrix.mulVec_add, Matrix.mulVec_smul]; ring
    rw [heq]; simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((A *ᵥ v.ofLp) i)).const_add
      ((A *ᵥ x.ofLp) i - b i)
  set d_fn : ℝ → Fin m → ℝ := fun t i ↦ (s_fn t i)⁻¹ * (A *ᵥ v.ofLp) i
  have hd0 : d_fn 0 = d := funext fun i ↦ by
    rw [hd_eq]; simp only [d_fn, hs0, Ax, polytopeSlackMatrix_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdd : HasDerivAt d_fn (fun i ↦ -(d i ^ 2)) 0 := lwb2_hasDerivAt_pi fun i ↦ by
    refine (((hds i).inv (hs0_pos i).ne').mul_const ((A *ᵥ v.ofLp) i)).congr_deriv ?_
    have hdi : d i = (s_fn 0 i)⁻¹ * (A *ᵥ v.ofLp) i := (congrFun hd0 i).symm
    have hsne := (hs0_pos i).ne'; dsimp only [Pi.inv_apply]; rw [hdi]; field_simp
  set u_fn : ℝ → Fin m → ℝ := fun t i ↦ lpLewisWeight (polytopeSlackMatrix A b (γ t)) p i
  have hu0 : u_fn 0 = u := funext fun i ↦ by dsimp only [u_fn]; rw [hγ0, ← hu_eq]
  have hlog_u : ∀ i, HasDerivAt (fun t ↦ Real.log (u_fn t i)) (udot i) 0 := fun i ↦ by
    refine ((hasFDerivAt_log_lpLewisWeight_polytopeSlackMatrix A b hp2 hA hrows hx
      i).comp_hasDerivAt_of_eq 0 hγ hγ0.symm).congr_deriv ?_
    dsimp only [Function.comp_def]
    rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    have hP_raw : Matrix.diagonal (fun k ↦ Real.sqrt (lpLewisWeight Ax p k ^ (1 - 2 / p))) * Ax *
        (Axᵀ * Matrix.diagonal (fun k ↦ lpLewisWeight Ax p k ^ (1 - 2 / p)) * Ax)⁻¹ * Axᵀ *
        Matrix.diagonal (fun k ↦ Real.sqrt (lpLewisWeight Ax p k ^ (1 - 2 / p))) = P₀ := by
      rw [hP0_eq, ← hu_eq]; rfl
    have hWsub : W - P₀ ⊙ P₀ = (1 + α) • W - B := by rw [hB_eq]; ext j k; simp [W]; ring
    have hdot_mv : ∀ (Q : Matrix (Fin m) (Fin n) ℝ), Q i ⬝ᵥ v.ofLp = (Q *ᵥ v.ofLp) i := fun _ ↦ rfl
    rw [hdot_mv, show polytopeSlackMatrix A b x = Ax from rfl, hP_raw, ← hu_eq, ← hα_eq, ← hB_eq,
      hWsub, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec, ← hd_eq,
      ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, ← hh_eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne'), Matrix.one_mulVec]
    change -2 * (1 + α) * ((1 + α) * h i - d i) = udot i; rw [hudot_eq]; ring
  have hdu : HasDerivAt u_fn (fun i ↦ u i * udot i) 0 := lwb2_hasDerivAt_pi fun i ↦ by
    have hev : (fun t ↦ u_fn t i) =ᶠ[𝓝 (0 : ℝ)] (fun t ↦ Real.exp (Real.log (u_fn t i))) := by
      filter_upwards [hmem_nhds] with t ht
      exact (Real.exp_log ((lwb2_slack_lw hp0 hA hrows ht).2.2.pos i)).symm
    refine ((hlog_u i).exp.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [Real.exp_log (by simpa [hu0] using hu_lw'.pos i)]; simp [hu0]
  have he_exp : (1 + α) * (1 - 2 / p) = 1 := by
    rw [hα_eq]; have hp2ne : p - 2 ≠ 0 := by linarith
    field_simp [hp0.ne', hp2ne]; ring
  set e_fn : ℝ → Fin m → ℝ :=
    fun t i ↦ Real.exp (((1 - 2 / p) / 2) * Real.log (u_fn t i)) * (s_fn t i)⁻¹
  set e₀ := e_fn 0
  have hde : HasDerivAt e_fn (fun i ↦ r i * e₀ i) 0 := lwb2_hasDerivAt_pi fun i ↦ by
    refine (((hlog_u i).const_mul ((1 - 2 / p) / 2)).exp.mul
      ((hds i).inv (hs0_pos i).ne')).congr_deriv ?_
    have hdi : d i = (s_fn 0 i)⁻¹ * (A *ᵥ v.ofLp) i := (congrFun hd0 i).symm
    have hr_i : r i = ((1 - 2 / p) / 2) * udot i - d i := by
      rw [hr_eq, hudot_eq, Pi.smul_apply, smul_eq_mul]
      have hmul := congrArg (· * (d i - (1 + α) * h i)) he_exp; linarith
    rw [hr_i, hdi]; dsimp only [e₀, e_fn, Pi.inv_apply]; have hsne := (hs0_pos i).ne'
    field_simp [hp0.ne', hsne]; ring
  set GA_fn : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ lwb2Gram A fun i ↦ e_fn t i ^ 2
  have he_eq : ∀ t i, (∀ a, b a < (A *ᵥ (γ t).ofLp) a) →
      e_fn t i = Real.sqrt (u_fn t i ^ (1 - 2 / p)) * (s_fn t i)⁻¹ := fun t i ht ↦ by
    have hup := (lwb2_slack_lw hp0 hA hrows ht).2.2.pos i
    dsimp only [e_fn]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hup.le, Real.rpow_def_of_pos hup]
    congr 2; ring
  have he_sq : ∀ t i, (∀ a, b a < (A *ᵥ (γ t).ofLp) a) →
      e_fn t i ^ 2 = u_fn t i ^ (1 - 2 / p) * (s_fn t i ^ 2)⁻¹ := fun t i ht ↦ by
    dsimp only [e_fn]; rw [mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (((1 - 2 / p) / 2) * Real.log (u_fn t i)) =
        Real.log (u_fn t i) * (1 - 2 / p) by push_cast; ring,
      ← Real.rpow_def_of_pos ((lwb2_slack_lw hp0 hA hrows ht).2.2.pos i), inv_pow]
  have hGA0 : GA_fn 0 = lwb2Gram Ax w := by
    ext j k; simp only [GA_fn, lwb2Gram_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [he_sq 0 i (by simpa [hγ0] using hx), hu0, hs0]
    dsimp only [Ax, w]; simp_rw [polytopeSlackMatrix_apply, ← inv_pow]; ring
  have hGA0_pd : (lwb2Gram Ax w).PosDef :=
    posDef_lwb2Gram Ax hAx fun i ↦ Real.rpow_pos_of_pos (hu_lw'.pos i) _
  have hP0_mat : P₀ = Matrix.diagonal e₀ * (A * (lwb2Gram Ax w)⁻¹ * Aᵀ) * Matrix.diagonal e₀ := by
    ext i j; rw [hP0_eq, lwb2Proj_apply]
    have hmid : (A * (lwb2Gram Ax w)⁻¹ * Aᵀ) i j = A i ⬝ᵥ ((lwb2Gram Ax w)⁻¹ *ᵥ A j) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmat : (Matrix.diagonal e₀ * (A * (lwb2Gram Ax w)⁻¹ * Aᵀ) * Matrix.diagonal e₀) i j =
        e₀ i * e₀ j * (A * (lwb2Gram Ax w)⁻¹ * Aᵀ) i j := by
      simp [Matrix.mul_apply, Matrix.diagonal_apply]; ring
    have hrow : ∀ k, Ax k = (s_fn 0 k)⁻¹ • A k := fun k ↦ by
      ext l; simp [Ax, hs0 k, polytopeSlackMatrix_apply]
    rw [hmat, hmid]; dsimp only [e₀]
    rw [he_eq 0 i (by simpa [hγ0] using hx), he_eq 0 j (by simpa [hγ0] using hx), hu0, hrow i,
      hrow j, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  set P0_fn : ℝ → Matrix (Fin m) (Fin m) ℝ := fun t ↦
    Matrix.diagonal (e_fn t) * (A * (GA_fn t)⁻¹ * Aᵀ) * Matrix.diagonal (e_fn t)
  have hP0_0 : P0_fn 0 = P₀ := by dsimp only [P0_fn]; rw [hGA0, ← hP0_mat]
  have hdP0 : HasDerivAt P0_fn P0dot 0 :=
    (lwb2_P0_deriv A hGA0_pd rfl hGA0 rfl hP0_mat hde).congr_deriv hP0dot_eq.symm
  have hB_symm : Bᵀ = B := by
    rw [hB_eq, Matrix.transpose_add, Matrix.transpose_smul, Matrix.diagonal_transpose,
      Matrix.transpose_hadamard, hP0_eq, (lwb2Proj_isSymm Ax _).eq]
  have hWdot_diag : Wdot = Matrix.diagonal fun i ↦ u i * (Wdot i i / u i) := by
    rw [hWdot_eq]; ext i j; by_cases hij : i = j <;> simp [hij, (hu_lw'.pos _).ne']
  have hdu' : HasDerivAt u_fn (fun i ↦ u i * (Wdot i i / u i)) 0 := by
    convert hdu using 2; rw [hWdot_eq]; simp [(hu_lw'.pos _).ne']
  have hg_deriv := lwb2_curve_deriv hB_pd hB_symm
    (show Wdotᵀ = Wdot by rw [hWdot_eq, Matrix.diagonal_transpose])
    hB_eq hM_eq hh_eq hBdot_eq hu0 hd0 hP0_0 hdu' hWdot_diag hdd hdP0
  dsimp only at hg_deriv
  set B_fn : ℝ → Matrix (Fin m) (Fin m) ℝ :=
    fun t ↦ P0_fn t ⊙ P0_fn t + α • Matrix.diagonal (u_fn t)
  set Wd_fn : ℝ → (Fin m → ℝ) := fun t ↦ Matrix.diagonal (u_fn t) *ᵥ d_fn t
  set h_fn : ℝ → (Fin m → ℝ) := fun t ↦ (B_fn t)⁻¹ *ᵥ Wd_fn t
  set g_fn : ℝ → ℝ := fun t ↦
    2 * (1 + α) ^ 2 * (Wd_fn t ⬝ᵥ h_fn t) - (1 + 2 * α) * (d_fn t ⬝ᵥ Wd_fn t)
  have hev_g :
      (fun t ↦ iteratedFDeriv ℝ 2 (lewisPotential A b p) (γ t) ![v, v]) =ᶠ[𝓝 (0 : ℝ)] g_fn := by
    filter_upwards [hmem_nhds] with t ht
    rw [iteratedFDeriv_two_apply, show (![v, v] 0) = v from rfl, show (![v, v] 1) = v from rfl,
      ← dotProduct_hessianMat_mulVec, hessianMat_lewisPotential A b hp2 hA hrows ht,
      approxLewisBarrierHessHigh_def, one_smul]
    dsimp only
    have hGt : (polytopeSlackMatrix A b (γ t))ᵀ * Matrix.diagonal (fun i ↦ u_fn t i ^ (1 - 2 / p)) *
        polytopeSlackMatrix A b (γ t) = GA_fn t := by
      ext j k; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        polytopeSlackMatrix_apply, GA_fn, lwb2Gram_apply, he_sq t _ ht, s_fn, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq, mul_inv]; ring
    have hm1 : Matrix.diagonal (fun r ↦ Real.sqrt (u_fn t r ^ (1 - 2 / p))) *
        polytopeSlackMatrix A b (γ t) = Matrix.diagonal (e_fn t) * A := by
      ext l k; simp [Matrix.diagonal_mul, polytopeSlackMatrix_apply, he_eq t l ht, s_fn]; ring
    have hm2 : (polytopeSlackMatrix A b (γ t))ᵀ *
        Matrix.diagonal (fun r ↦ Real.sqrt (u_fn t r ^ (1 - 2 / p))) =
        Aᵀ * Matrix.diagonal (e_fn t) := by
      ext l k; simp [Matrix.mul_diagonal, Matrix.transpose_apply, polytopeSlackMatrix_apply,
        he_eq t k ht, s_fn]; ring
    have hPt : Matrix.diagonal (fun i ↦ Real.sqrt (u_fn t i ^ (1 - 2 / p))) *
        polytopeSlackMatrix A b (γ t) *
        ((polytopeSlackMatrix A b (γ t))ᵀ * Matrix.diagonal (fun i ↦ u_fn t i ^ (1 - 2 / p)) *
          polytopeSlackMatrix A b (γ t))⁻¹ * (polytopeSlackMatrix A b (γ t))ᵀ *
        Matrix.diagonal (fun i ↦ Real.sqrt (u_fn t i ^ (1 - 2 / p))) = P0_fn t := by
      rw [hGt, Matrix.mul_assoc _ _ (Matrix.diagonal _), hm2]
      simp only [← Matrix.mul_assoc, hm1]; simp only [P0_fn, Matrix.mul_assoc]
    have hdt : polytopeSlackMatrix A b (γ t) *ᵥ v.ofLp = d_fn t := funext fun i ↦ by
      simp only [d_fn, s_fn, polytopeSlackMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hPt, ← hα_eq, ← Matrix.mulVec_mulVec, hdt, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, hdt]
    change d_fn t ⬝ᵥ (((2 * (1 + α) ^ 2) • (Matrix.diagonal (u_fn t) * (B_fn t)⁻¹ *
      Matrix.diagonal (u_fn t)) - (1 + 2 * α) • Matrix.diagonal (u_fn t)) *ᵥ d_fn t) = g_fn t
    simp only [g_fn, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change 2 * (1 + α) ^ 2 * (d_fn t ⬝ᵥ (Matrix.diagonal (u_fn t) *ᵥ h_fn t)) -
        (1 + 2 * α) * (d_fn t ⬝ᵥ Wd_fn t) =
      2 * (1 + α) ^ 2 * (Wd_fn t ⬝ᵥ h_fn t) - (1 + 2 * α) * (d_fn t ⬝ᵥ Wd_fn t)
    rw [lwb2_dot_symm (Matrix.diagonal_transpose (u_fn t)) (d_fn t) (h_fn t),
      dotProduct_comm (h_fn t)]
  have hd2 := ((contDiffOn_lewisPotential A b hp2 hA hrows).contDiffAt
    ((lwb2_isOpen_polytope A b).mem_nhds hx)).differentiableAt_iteratedFDeriv
    (by norm_num : (2 : WithTop ℕ∞) < 3)
  set ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) ℝ ![v, v]
  have hcomp : HasDerivAt (fun t ↦ iteratedFDeriv ℝ 2 (lewisPotential A b p) (γ t) ![v, v])
      (iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![v, v, v]) 0 := by
    have h3 : (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (lewisPotential A b p)) x)) v =
        iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![v, v, v] := by
      have htail : Fin.tail ![v, v, v] = ![v, v] := by ext i; fin_cases i <;> rfl
      change fderiv ℝ (iteratedFDeriv ℝ 2 (lewisPotential A b p)) x v ![v, v] = _
      rw [iteratedFDeriv_succ_apply_left (m := ![v, v, v]), htail]; rfl
    simpa only [Function.comp_def, ev, ContinuousMultilinearMap.apply_apply, h3] using
      (ev.hasFDerivAt.comp x hd2.hasFDerivAt).comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  exact hcomp.unique (hg_deriv.congr_of_eventuallyEq hev_g)

end Step3Calculus

/-! ### Step 4: Termwise Bounds, Main Third-Derivative Theorem, Barrier Corollary, and Sharpness -/

section MainTheorems

private lemma lwb2_abs_weighted_dot_le {m : ℕ} {u s : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i) {C : ℝ}
    (hC : 0 ≤ C) (hs : ∀ i, |s i| ≤ C) (a b : Fin m → ℝ) :
    |a ⬝ᵥ (Matrix.diagonal (fun i ↦ u i * s i) *ᵥ b)| ≤
      C * Real.sqrt (a ⬝ᵥ (Matrix.diagonal u *ᵥ a)) *
        Real.sqrt (b ⬝ᵥ (Matrix.diagonal u *ᵥ b)) := by
  have h1 : |∑ i, a i * (u i * s i * b i)| ≤
      C * ∑ i, (Real.sqrt (u i) * |a i|) * (Real.sqrt (u i) * |b i|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hu i)]
    calc |a i| * (u i * |s i| * |b i|) ≤ |a i| * (u i * C * |b i|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hs i) (hu i)) (abs_nonneg _)) (abs_nonneg _)
      _ = C * ((Real.sqrt (u i) * |a i|) * (Real.sqrt (u i) * |b i|)) := by
          conv_lhs => rw [← Real.mul_self_sqrt (hu i)]
          ring
  have hsq : ∀ v : Fin m → ℝ, ∑ i, (Real.sqrt (u i) * |v i|) ^ 2 =
      v ⬝ᵥ (Matrix.diagonal u *ᵥ v) := fun v ↦ by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hu i), sq_abs]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun i ↦ Real.sqrt (u i) * |a i|) (fun i ↦ Real.sqrt (u i) * |b i|)
  have hsqrt : ∑ i, (Real.sqrt (u i) * |a i|) * (Real.sqrt (u i) * |b i|) ≤
      Real.sqrt (a ⬝ᵥ (Matrix.diagonal u *ᵥ a)) * Real.sqrt (b ⬝ᵥ (Matrix.diagonal u *ᵥ b)) :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (by rw [hsq a, hsq b] at hcs; rwa [mul_pow,
        Real.sq_sqrt (hsq a ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (hsq b ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
  rw [dotProduct]; simp_rw [Matrix.mulVec_diagonal]
  exact h1.trans ((mul_le_mul_of_nonneg_left hsqrt hC).trans_eq (by ring))

private lemma lwb2_term3b_bound {m : ℕ} {p α η : ℝ} (hp0 : 0 < p) (hα : 0 < α) (hα1 : α ≤ 1 / 2)
    (hη : 0 ≤ η) {u₀ r h : Fin m → ℝ} {P₀ P0dot : Matrix (Fin m) (Fin m) ℝ}
    (hu₀ : ∀ i, 0 < u₀ i) (hP_symm : ∀ i j, P₀ i j = P₀ j i)
    (hP_psd : P₀.PosSemidef) (hP_le_1 : P₀ ≤ 1)
    (hP_sq : ∀ i, ∑ j, P₀ i j ^ 2 = u₀ i) (hPP_le : P₀ ⊙ P₀ ≤ Matrix.diagonal u₀)
    (hP0dot : P0dot = Matrix.diagonal r * P₀ + P₀ * Matrix.diagonal r -
      (2 : ℝ) • (P₀ * Matrix.diagonal r * P₀))
    (hr_abs : ∀ i, |r i| ≤ 2 * p ^ ((3 : ℝ) / 2) * η)
    (hWh_le : h ⬝ᵥ (Matrix.diagonal u₀ *ᵥ h) ≤ p * η ^ 2) :
    |4 * (1 + α) ^ 2 * (h ⬝ᵥ ((P₀ ⊙ P0dot) *ᵥ h))| ≤ 72 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
  set W := Matrix.diagonal u₀; set rh : Fin m → ℝ := fun i ↦ r i * h i
  set y : Fin m → Fin m → ℝ := fun k i ↦ h i * P₀ i k
  have hp52_eq : p ^ ((3 : ℝ) / 2) * p = p ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_add_one hp0.ne']; norm_num
  have hP0dot_entry : ∀ i j, P0dot i j =
      (r i + r j) * P₀ i j - 2 * ∑ k, r k * P₀ i k * P₀ k j := fun i j ↦ by
    rw [hP0dot]; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul, Finset.mul_sum]
    rw [sub_eq_add_neg, sub_eq_add_neg]; congr 1
    · ring
    · rw [neg_inj]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs1 : ∑ i, ∑ j, h i * (P₀ i j * ((r i + r j) * P₀ i j)) * h j =
      2 * (rh ⬝ᵥ ((P₀ ⊙ P₀) *ᵥ h)) := by
    have hswap : ∑ i, ∑ j, h i * (P₀ i j * (r j * P₀ i j)) * h j =
        ∑ i, ∑ j, h i * (P₀ i j * (r i * P₀ i j)) * h j := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hP_symm j i]; ring
    calc ∑ i, ∑ j, h i * (P₀ i j * ((r i + r j) * P₀ i j)) * h j
        = ∑ i, ∑ j, h i * (P₀ i j * (r i * P₀ i j)) * h j +
            ∑ i, ∑ j, h i * (P₀ i j * (r j * P₀ i j)) * h j := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 2 * ∑ i, ∑ j, h i * (P₀ i j * (r i * P₀ i j)) * h j := by rw [hswap, ← two_mul]
      _ = 2 * (rh ⬝ᵥ ((P₀ ⊙ P₀) *ᵥ h)) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, rh, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : ∑ i, ∑ j, h i * (P₀ i j * (2 * ∑ k, r k * P₀ i k * P₀ k j)) * h j =
      2 * ∑ k, r k * (y k ⬝ᵥ (P₀ *ᵥ y k)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hP_symm j i, hP_symm k i]; ring
  have hexp : h ⬝ᵥ ((P₀ ⊙ P0dot) *ᵥ h) =
      2 * (rh ⬝ᵥ ((P₀ ⊙ P₀) *ᵥ h)) - 2 * ∑ k, r k * (y k ⬝ᵥ (P₀ *ᵥ y k)) := by
    rw [show h ⬝ᵥ ((P₀ ⊙ P0dot) *ᵥ h) = ∑ i, ∑ j, h i * (P₀ i j * P0dot i j) * h j by
      simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Finset.mul_sum, mul_assoc]]
    simp_rw [hP0dot_entry, mul_sub, sub_mul, Finset.sum_sub_distrib, hs1, hs2]
  have hPP_psd : (P₀ ⊙ P₀).PosSemidef := hP_psd.hadamard hP_psd
  have hWh_nn : 0 ≤ h ⬝ᵥ (W *ᵥ h) := by
    simpa only [star_trivial] using
      (Matrix.PosDef.diagonal hu₀).posSemidef.dotProduct_mulVec_nonneg h
  have hterm_rh : |2 * (rh ⬝ᵥ ((P₀ ⊙ P₀) *ᵥ h))| ≤ 4 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
    have hrh_W : rh ⬝ᵥ (W *ᵥ rh) ≤ (2 * p ^ ((3 : ℝ) / 2) * η) ^ 2 * (h ⬝ᵥ (W *ᵥ h)) := by
      simp only [dotProduct, W, Matrix.mulVec_diagonal, rh, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hr2 := (sq_abs (r i)).symm ▸ pow_le_pow_left₀ (abs_nonneg _) (hr_abs i) 2
      have hmul := mul_le_mul_of_nonneg_right hr2 (mul_nonneg (hu₀ i).le (sq_nonneg (h i)))
      linarith only [show r i * h i * (u₀ i * (r i * h i)) = r i ^ 2 * (u₀ i * h i ^ 2) by ring,
        show (2 * p ^ ((3 : ℝ) / 2) * η) ^ 2 * (u₀ i * h i ^ 2) =
          (2 * p ^ ((3 : ℝ) / 2) * η) ^ 2 * (h i * (u₀ i * h i)) by ring, hmul]
    have hPP_rh := (Matrix.dotProduct_mulVec_le_of_loewner hPP_le rh).trans hrh_W
    have hPP_h := Matrix.dotProduct_mulVec_le_of_loewner hPP_le h
    have hPP_h_nn : 0 ≤ h ⬝ᵥ ((P₀ ⊙ P₀) *ᵥ h) := by
      simpa only [star_trivial] using hPP_psd.dotProduct_mulVec_nonneg h
    have hquad : (rh ⬝ᵥ ((P₀ ⊙ P₀) *ᵥ h)) ^ 2 ≤ (2 * p ^ ((5 : ℝ) / 2) * η ^ 3) ^ 2 :=
      (lwb2_psd_cauchySchwarz hPP_psd rh h).trans
        ((mul_le_mul hPP_rh hPP_h hPP_h_nn (mul_nonneg (sq_nonneg _) hWh_nn)).trans
          ((mul_le_mul (mul_le_mul_of_nonneg_left hWh_le (sq_nonneg _)) hWh_le hWh_nn
            (by positivity)).trans_eq (by rw [← hp52_eq]; ring)))
    have habs : |rh ⬝ᵥ ((P₀ ⊙ P₀) *ᵥ h)| ≤ 2 * p ^ ((5 : ℝ) / 2) * η ^ 3 :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rwa [sq_abs])
    rw [abs_mul, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left habs zero_le_two).trans_eq (by ring)
  have hterm_yk : |2 * ∑ k, r k * (y k ⬝ᵥ (P₀ *ᵥ y k))| ≤ 4 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
    have hy_sum : ∑ k, y k ⬝ᵥ y k = h ⬝ᵥ (W *ᵥ h) := by
      simp only [dotProduct, y]
      rw [show ∑ k, ∑ i, (h i * P₀ i k) * (h i * P₀ i k) = ∑ i, h i ^ 2 * ∑ k, P₀ i k ^ 2 by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      simp only [W, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hP_sq i]; ring
    have hsum : ∑ k, |r k| * |y k ⬝ᵥ (P₀ *ᵥ y k)| ≤
        ∑ k, (2 * p ^ ((3 : ℝ) / 2) * η) * (y k ⬝ᵥ y k) := Finset.sum_le_sum fun k _ ↦ by
      have hnn : 0 ≤ y k ⬝ᵥ (P₀ *ᵥ y k) := by
        simpa only [star_trivial] using hP_psd.dotProduct_mulVec_nonneg (y k)
      have hle : y k ⬝ᵥ (P₀ *ᵥ y k) ≤ y k ⬝ᵥ y k := by
        simpa only [Matrix.one_mulVec] using Matrix.dotProduct_mulVec_le_of_loewner hP_le_1 (y k)
      rw [abs_of_nonneg hnn]; exact mul_le_mul (hr_abs k) hle hnn (by positivity)
    have h1 : |∑ k, r k * (y k ⬝ᵥ (P₀ *ᵥ y k))| ≤ 2 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦
        abs_mul _ _)).trans (hsum.trans ?_); rw [← Finset.mul_sum, hy_sum]
      exact (mul_le_mul_of_nonneg_left hWh_le (by positivity)).trans_eq (by rw [← hp52_eq]; ring)
    rw [abs_mul, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left h1 zero_le_two).trans_eq (by ring)
  have hP0dot_sum : |h ⬝ᵥ ((P₀ ⊙ P0dot) *ᵥ h)| ≤ 8 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
    rw [hexp]; exact (abs_sub _ _).trans (by linarith only [hterm_rh, hterm_yk])
  rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * (1 + α) ^ 2)]
  exact (mul_le_mul (by nlinarith only [hα.le, hα1] : 4 * (1 + α) ^ 2 ≤ 9) hP0dot_sum
    (abs_nonneg _) (by norm_num)).trans_eq (by ring)

private lemma lwb2_step4_combine {m : ℕ} {p α η : ℝ} (hp0 : 0 < p) (hp6 : 6 ≤ p) (hα : 0 < α)
    (hα1 : α ≤ 1 / 2) (hη : 0 ≤ η) (u₀ d h r udot : Fin m → ℝ)
    (P₀ W M Wdot P0dot Bdot : Matrix (Fin m) (Fin m) ℝ) (hu₀ : ∀ i, 0 < u₀ i)
    (hW : W = Matrix.diagonal u₀) (hWdot : Wdot = Matrix.diagonal fun i ↦ u₀ i * udot i)
    (hP0dot : P0dot = Matrix.diagonal r * P₀ + P₀ * Matrix.diagonal r -
      (2 : ℝ) • (P₀ * Matrix.diagonal r * P₀))
    (hBdot : Bdot = (2 : ℝ) • (P₀ ⊙ P0dot) + α • Wdot)
    (hM_psd : M.PosSemidef) (hM_le : M ≤ (p + 3) • W)
    (hP_symm : ∀ i j, P₀ i j = P₀ j i) (hP_psd : P₀.PosSemidef) (hP_le_1 : P₀ ≤ 1)
    (hP_sq : ∀ i, ∑ j, P₀ i j ^ 2 = u₀ i) (hPP_le : P₀ ⊙ P₀ ≤ W)
    (hdM : d ⬝ᵥ (M *ᵥ d) = η ^ 2) (hdWd_le : d ⬝ᵥ (W *ᵥ d) ≤ η ^ 2)
    (hαWh_le : α * (h ⬝ᵥ (W *ᵥ h)) ≤ 2 * η ^ 2) (hWh_le : h ⬝ᵥ (W *ᵥ h) ≤ p * η ^ 2)
    (hdd_sq : ∀ i, d i ^ 2 ≤ 6 * η ^ 2) (hr_abs : ∀ i, |r i| ≤ 2 * p ^ ((3 : ℝ) / 2) * η)
    (hudot_abs : ∀ i, |udot i| ≤ 7 * p ^ ((3 : ℝ) / 2) * η) :
    |-2 * ((fun i ↦ d i ^ 2) ⬝ᵥ (M *ᵥ d)) + 4 * (1 + α) ^ 2 * (d ⬝ᵥ (Wdot *ᵥ h)) -
        2 * (1 + α) ^ 2 * (h ⬝ᵥ (Bdot *ᵥ h)) - (1 + 2 * α) * (d ⬝ᵥ (Wdot *ᵥ d))| ≤
      120 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
  subst hW hWdot
  have hM_nn : 0 ≤ d ⬝ᵥ (M *ᵥ d) := by
    simpa only [star_trivial] using hM_psd.dotProduct_mulVec_nonneg d
  have hW_nn : ∀ i, 0 ≤ u₀ i := fun i ↦ (hu₀ i).le
  have hWh_nn : 0 ≤ h ⬝ᵥ (Matrix.diagonal u₀ *ᵥ h) := by
    simpa only [star_trivial] using
      (Matrix.PosDef.diagonal hu₀).posSemidef.dotProduct_mulVec_nonneg h
  have hdd_W_le : (fun i ↦ d i ^ 2) ⬝ᵥ (Matrix.diagonal u₀ *ᵥ fun i ↦ d i ^ 2) ≤ 6 * η ^ 4 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]
    have hsum : ∑ i : Fin m, d i ^ 2 * (u₀ i * d i ^ 2) ≤
        ∑ i : Fin m, 6 * η ^ 2 * (u₀ i * d i ^ 2) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hdd_sq i) (mul_nonneg (hu₀ i).le (sq_nonneg (d i)))
    have heq : ∑ i, 6 * η ^ 2 * (u₀ i * d i ^ 2) =
        6 * η ^ 2 * (d ⬝ᵥ (Matrix.diagonal u₀ *ᵥ d)) := by
      rw [← Finset.mul_sum]; simp only [dotProduct, Matrix.mulVec_diagonal]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact (hsum.trans_eq heq).trans
      ((mul_le_mul_of_nonneg_left hdWd_le (by positivity)).trans_eq (by ring))
  have hterm1 : |-2 * ((fun i ↦ d i ^ 2) ⬝ᵥ (M *ᵥ d))| ≤ 6 * Real.sqrt p * η ^ 3 := by
    set dd : Fin m → ℝ := fun i ↦ d i ^ 2
    have hdd_M : dd ⬝ᵥ (M *ᵥ dd) ≤ 9 * p * η ^ 4 := by
      have h1 := Matrix.dotProduct_mulVec_le_of_loewner hM_le dd
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
      exact (h1.trans (mul_le_mul_of_nonneg_left hdd_W_le (by linarith only [hp0]))).trans
        ((mul_le_mul_of_nonneg_right (by linarith only [hp6] : p + 3 ≤ 3 / 2 * p)
          (by positivity)).trans_eq (by ring))
    have hquad_le : (dd ⬝ᵥ (M *ᵥ d)) ^ 2 ≤ (3 * Real.sqrt p * η ^ 3) ^ 2 :=
      (lwb2_psd_cauchySchwarz hM_psd dd d).trans ((mul_le_mul hdd_M hdM.le hM_nn
        (by positivity)).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt hp0.le]; ring))
    have habs : |dd ⬝ᵥ (M *ᵥ d)| ≤ 3 * Real.sqrt p * η ^ 3 :=
      le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by rwa [sq_abs])
    rw [abs_mul, abs_neg, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left habs zero_le_two).trans_eq (by ring)
  have hp32_nn : 0 ≤ p ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hp0.le _
  have hp2_eq : p ^ ((3 : ℝ) / 2) * Real.sqrt p = p ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp0, show (3 : ℝ) / 2 + 1 / 2 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
  have hp52_eq : p ^ ((3 : ℝ) / 2) * p = p ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_add_one hp0.ne']; norm_num
  have hsqrt_d : Real.sqrt (d ⬝ᵥ (Matrix.diagonal u₀ *ᵥ d)) ≤ η :=
    (Real.sqrt_le_sqrt hdWd_le).trans_eq (Real.sqrt_sq hη)
  have hsqrt_h : Real.sqrt (h ⬝ᵥ (Matrix.diagonal u₀ *ᵥ h)) ≤ Real.sqrt p * η :=
    (Real.sqrt_le_sqrt hWh_le).trans_eq (by rw [Real.sqrt_mul hp0.le, Real.sqrt_sq hη])
  have hterm2 : |4 * (1 + α) ^ 2 * (d ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ h))| ≤
      63 * p ^ 2 * η ^ 3 := by
    have hdot_le : |d ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ h)| ≤ 7 * p ^ 2 * η ^ 3 :=
      ((lwb2_abs_weighted_dot_le hW_nn (by positivity) hudot_abs d h).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_d (by positivity)) hsqrt_h
          (Real.sqrt_nonneg _) (by positivity))).trans_eq (by rw [← hp2_eq]; ring)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * (1 + α) ^ 2)]
    exact (mul_le_mul (by nlinarith only [hα.le, hα1] : 4 * (1 + α) ^ 2 ≤ 9) hdot_le
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hterm4 : |-(1 + 2 * α) * (d ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ d))| ≤
      14 * p ^ ((3 : ℝ) / 2) * η ^ 3 := by
    have hdot_le := ((lwb2_abs_weighted_dot_le hW_nn (by positivity) hudot_abs d d).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_d (by positivity)) hsqrt_d
        (Real.sqrt_nonneg _) (by positivity))).trans_eq (by ring :
          7 * p ^ ((3 : ℝ) / 2) * η * η * η = 7 * p ^ ((3 : ℝ) / 2) * η ^ 3)
    rw [abs_mul, abs_neg, abs_of_pos (by linarith only [hα])]
    exact (mul_le_mul (by linarith only [hα1] : 1 + 2 * α ≤ 2) hdot_le (abs_nonneg _)
      zero_le_two).trans_eq (by ring)
  have hterm3a' : |-(2 * (1 + α) ^ 2 * α *
      (h ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ h)))| ≤ 63 * p ^ ((3 : ℝ) / 2) * η ^ 3 := by
    have hdot := (lwb2_abs_weighted_dot_le hW_nn (by positivity) hudot_abs h h).trans_eq
      (by rw [mul_assoc, Real.mul_self_sqrt hWh_nn])
    have hα_dot : α * |h ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ h)| ≤
        14 * p ^ ((3 : ℝ) / 2) * η ^ 3 :=
      (mul_le_mul_of_nonneg_left hdot hα.le).trans ((by ring :
        α * (7 * p ^ ((3 : ℝ) / 2) * η * (h ⬝ᵥ (Matrix.diagonal u₀ *ᵥ h))) =
        7 * p ^ ((3 : ℝ) / 2) * η * (α * (h ⬝ᵥ (Matrix.diagonal u₀ *ᵥ h)))) ▸
        (mul_le_mul_of_nonneg_left hαWh_le (by positivity)).trans_eq (by ring))
    rw [abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + α) ^ 2 * α),
      show 2 * (1 + α) ^ 2 * α * |h ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ h)| =
        (2 * (1 + α) ^ 2) * (α * |h ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ h)|) by ring]
    exact (mul_le_mul (by nlinarith only [hα.le, hα1] : 2 * (1 + α) ^ 2 ≤ 9 / 2) hα_dot
      (by positivity) (by norm_num)).trans_eq (by ring)
  have hterm3b' : |-(4 * (1 + α) ^ 2 * (h ⬝ᵥ ((P₀ ⊙ P0dot) *ᵥ h)))| ≤
      72 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
    rw [abs_neg]
    exact lwb2_term3b_bound hp0 hα hα1 hη hu₀ hP_symm hP_psd hP_le_1 hP_sq hPP_le hP0dot hr_abs
      hWh_le
  have hsplit : -2 * ((fun i ↦ d i ^ 2) ⬝ᵥ (M *ᵥ d)) +
        4 * (1 + α) ^ 2 * (d ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ h)) -
        2 * (1 + α) ^ 2 * (h ⬝ᵥ (Bdot *ᵥ h)) -
        (1 + 2 * α) * (d ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ d)) =
      (-2 * ((fun i ↦ d i ^ 2) ⬝ᵥ (M *ᵥ d))) +
        (4 * (1 + α) ^ 2 * (d ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ h))) +
        (-(2 * (1 + α) ^ 2 * α * (h ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ h)))) +
        (-(4 * (1 + α) ^ 2 * (h ⬝ᵥ ((P₀ ⊙ P0dot) *ᵥ h)))) +
        (-(1 + 2 * α) * (d ⬝ᵥ (Matrix.diagonal (fun i ↦ u₀ i * udot i) *ᵥ d))) := by
    rw [hBdot]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]; ring
  have hη3_nn : 0 ≤ η ^ 3 := pow_nonneg hη 3
  have hsqrtp_le : 6 * Real.sqrt p ≤ p ^ ((5 : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_right (by nlinarith only [hp6] : (6 : ℝ) ≤ p ^ 2)
      (Real.sqrt_nonneg _)).trans_eq
        (by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast p 2, ← Real.rpow_add hp0]; norm_num)
  have hp2_le : 2 * p ^ 2 ≤ p ^ ((5 : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _)
      (by rw [Real.sq_sqrt hp0.le]; linarith only [hp6])) (sq_nonneg _)).trans_eq
        (by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast p 2, ← Real.rpow_add hp0]; norm_num)
  have hp32_le : 6 * p ^ ((3 : ℝ) / 2) ≤ p ^ ((5 : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_right hp6 hp32_nn).trans_eq (by rw [mul_comm, hp52_eq])
  have h1 := mul_le_mul_of_nonneg_right hsqrtp_le hη3_nn
  have h2 : 63 * p ^ 2 * η ^ 3 ≤ 32 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right hp2_le hη3_nn, mul_nonneg (sq_nonneg p) hη3_nn]
  have h3 : 63 * p ^ ((3 : ℝ) / 2) * η ^ 3 ≤ 11 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right hp32_le hη3_nn, mul_nonneg hp32_nn hη3_nn]
  have h4 : 14 * p ^ ((3 : ℝ) / 2) * η ^ 3 ≤ 3 * p ^ ((5 : ℝ) / 2) * η ^ 3 := by
    linarith only [mul_le_mul_of_nonneg_right hp32_le hη3_nn, mul_nonneg hp32_nn hη3_nn]
  have hp52_nn : 0 ≤ p ^ ((5 : ℝ) / 2) * η ^ 3 := by positivity
  rw [hsplit]
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
      hterm3a')) hterm3b')) hterm4)
  linarith only [htri, h1, h2, h3, h4, hp52_nn]

/-- **Lee–Sidford $\ell_p$ Lewis-weight potential third-derivative bound**: for `2 ≤ m`,
full-column-rank `A : Matrix (Fin m) (Fin n) ℝ` with nonzero rows, `b : Fin m → ℝ`, and
`p = 4 + 4 * Real.log m`, the third directional derivative of `lewisPotential A b p` satisfies
`|D³ϕ_p(x)[u, u, u]| ≤ 100000 * (Real.log m)^(5/2) * (uᵀ ∇²ϕ_p(x) u)^(3/2)` everywhere on
`{x | ∀ i, b i < (A *ᵥ x.ofLp) i}` under standard Lean axioms alone. -/
theorem lee_sidford_lewisPotential_thirdDeriv_bound {m n : ℕ} (hm : 2 ≤ m)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    (b : Fin m → ℝ) :
    let P : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, b i < (A *ᵥ x.ofLp) i}
    let p : ℝ := 4 + 4 * Real.log m
    ∀ x ∈ P, ∀ u : EuclideanSpace ℝ (Fin n),
      |iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![u, u, u]| ≤
        100000 * (Real.log m) ^ ((5 : ℝ) / 2) *
          (u.ofLp ⬝ᵥ (hessianMat (lewisPotential A b p) x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2) := by
  dsimp only; obtain ⟨_, hp6, _, hα_half, _, _, hp52⟩ := lwb2_m_ge_two_scalar hm
  set p : ℝ := 4 + 4 * Real.log m; have hp0 : 0 < p := by linarith
  have hp2 : 2 < p := by linarith
  have hp4 : 4 ≤ p := by linarith
  set α : ℝ := 2 / (p - 2); have hα : 0 < α := div_pos zero_lt_two (by linarith)
  intro x hx u; obtain ⟨hAx, hAx_rows, hu_lw⟩ := lwb2_slack_lw hp0 hA hrows hx
  set Ax := polytopeSlackMatrix A b x; set u₀ := lpLewisWeight Ax p
  set w : Fin m → ℝ := fun i ↦ u₀ i ^ (1 - 2 / p)
  set P₀ := lwb2Proj Ax w; set W := Matrix.diagonal u₀; set B := P₀ ⊙ P₀ + α • W
  set M := (2 * (1 + α) ^ 2) • (W * B⁻¹ * W) - (1 + 2 * α) • W
  set d := Ax *ᵥ u.ofLp; set η := Real.sqrt (d ⬝ᵥ (M *ᵥ d))
  set h := B⁻¹ *ᵥ (W *ᵥ d); set r := -(1 + α) • h
  set udot : Fin m → ℝ := fun i ↦ 2 * (1 + α) * (d i - (1 + α) * h i)
  set Wdot := Matrix.diagonal fun i ↦ u₀ i * udot i
  set P0dot :=
    Matrix.diagonal r * P₀ + P₀ * Matrix.diagonal r - (2 : ℝ) • (P₀ * Matrix.diagonal r * P₀)
  set Bdot := (2 : ℝ) • (P₀ ⊙ P0dot) + α • Wdot
  have hhess_quad : u.ofLp ⬝ᵥ (hessianMat (lewisPotential A b p) x *ᵥ u.ofLp) = d ⬝ᵥ (M *ᵥ d) := by
    rw [hessianMat_lewisPotential A b hp2 hA hrows hx, approxLewisBarrierHessHigh_def, one_smul]
    dsimp only; rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]; rfl
  obtain ⟨hη_nn, hdWd_le, hαWh_le, hWh_le, _, _, hr_abs, hudot_abs⟩ :=
    lwb2_step2_bounds hm hAx hAx_rows u
  obtain ⟨_, _, hW_le_M, hM_le_p3, _⟩ := lwb2_hessCore_bounds hp4 hAx hAx_rows
  have hM_psd : M.PosSemidef := by
    rw [Matrix.le_iff] at hW_le_M
    exact (sub_add_cancel M W).symm ▸ hW_le_M.add (Matrix.PosDef.diagonal hu_lw.pos).posSemidef
  have hM_nn : 0 ≤ d ⬝ᵥ (M *ᵥ d) := by
    simpa only [star_trivial] using hM_psd.dotProduct_mulVec_nonneg d
  have hdd_sq : ∀ i, d i ^ 2 ≤ 6 * η ^ 2 := fun i ↦
    ((lwb2_linf_bootstrap hm hAx hAx_rows u).1 i).trans
      (mul_le_mul_of_nonneg_left hdWd_le (by norm_num))
  obtain ⟨_, hP_sq_row, _, hPP_le_W⟩ := lwb2_proj_sq_sum hp0 hAx hAx_rows
  have hsum_all := lwb2_step4_combine hp0 hp6 hα hα_half hη_nn u₀ d h r udot P₀ W M Wdot P0dot
    Bdot hu_lw.pos rfl rfl rfl rfl hM_psd hM_le_p3
    (fun i j ↦ (congrFun (congrFun (lwb2Proj_isSymm Ax w).eq i) j).symm)
    (lwb2Proj_posSemidef Ax fun i ↦ Real.rpow_nonneg (hu_lw.pos i).le _)
    (lwb2Proj_le_one Ax hAx fun i ↦ Real.rpow_pos_of_pos (hu_lw.pos i) _)
    hP_sq_row hPP_le_W (Real.sq_sqrt hM_nn).symm hdWd_le hαWh_le hWh_le hdd_sq hr_abs hudot_abs
  rw [← lwb2_thirdDeriv_formula (α := α) hp4 hA hrows hx u u₀ d h r udot P₀ B M Wdot
    P0dot Bdot rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl] at hsum_all
  rw [show (u.ofLp ⬝ᵥ (hessianMat (lewisPotential A b p) x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2) = η ^ 3 by
    rw [hhess_quad]; dsimp only [η]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hM_nn]; norm_num]
  have hnn : 0 ≤ (Real.log m) ^ ((5 : ℝ) / 2) * η ^ 3 :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))) _)
      (pow_nonneg hη_nn 3)
  linarith only [hnn, hsum_all.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp52 (by norm_num)) (pow_nonneg hη_nn 3))]

/-- **Lee–Sidford $\ell_p$ Lewis-weight self-concordant barrier and explicit estimator bounds**:
combining `lee_sidford_lewisPotential_thirdDeriv_bound` with the scaling bridge and explicit
estimator perturbation theorems yields an $O(n \log^5 m)$-self-concordant barrier on every
nonempty bounded open polyhedron together with explicit polynomial-tolerance accuracy guarantees
for `approxLewisBarrierGrad`, `approxLewisBarrierHessLog`, and `approxLewisBarrierHessHigh`. -/
theorem exists_lee_sidford_lewisWeightBarrier :
    ∃ (C_p C_ν C_H C_δ : ℝ),
      0 < C_p ∧ 0 < C_ν ∧ 0 < C_H ∧ 1 ≤ C_δ ∧
        ∀ {m n : ℕ}, 1 ≤ n →
          ∀ (A : Matrix (Fin m) (Fin n) ℝ),
            Function.Injective A.mulVec → (∀ i, A i ≠ 0) →
            ∀ (b : Fin m → ℝ),
              let P : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, b i < (A *ᵥ x.ofLp) i}
              let p : ℝ := 4 + C_p * Real.log m
              let c_scale : ℝ := C_ν * (Real.log m) ^ 5
              let ψ := lewisWeightBarrier A b p c_scale
              P.Nonempty → Bornology.IsBounded P →
              IsSelfConcordantBarrierOn P ψ (C_ν * (n : ℝ) * (Real.log m) ^ 5) ∧
                ∀ x ∈ P, ∀ {ε : ℝ}, 0 < ε →
                  let δ : ℝ := (min ε (1 / 2) / (C_δ * (m : ℝ) * (Real.log m) ^ 3)) ^ 2
                  0 < δ ∧ δ ≤ 1 / 2 ∧
                    ∀ (u_hat : Fin m → ℝ),
                      (∀ i, ApproxMul δ (u_hat i)
                        (lpLewisWeight (polytopeSlackMatrix A b x) p i)) →
                      let g := approxLewisBarrierGrad A b c_scale x u_hat
                      let H_log := approxLewisBarrierHessLog A b p c_scale (2 * δ) x u_hat
                      let H_high := approxLewisBarrierHessHigh A b p c_scale x u_hat
                      (g - gradient ψ x).ofLp ⬝ᵥ
                          ((hessianMat ψ x)⁻¹ *ᵥ (g - gradient ψ x).ofLp) ≤ ε ^ 2 ∧
                        (H_log.IsSymm ∧ hessianMat ψ x ≤ H_log ∧
                          H_log ≤ (C_H * Real.log m) • hessianMat ψ x) ∧
                        (H_high.IsSymm ∧ (1 - ε) • hessianMat ψ x ≤ H_high ∧
                          H_high ≤ (1 + ε) • hessianMat ψ x) := by
  let C_p : ℝ := 4; let C_M : ℝ := 100000; let C_ν : ℝ := C_M ^ 2 / 4
  let C_H : ℝ := 56 + 4 * C_p; let C_δ : ℝ := 1 + 4 * C_ν + 4000 * (8 + C_p) ^ 2
  have hCν : 0 < C_ν := by positivity
  refine ⟨C_p, C_ν, C_H, C_δ, by norm_num [C_p], hCν, by norm_num [C_H],
    by norm_num [C_δ, C_ν, C_M, C_p], fun {m n} hn A hA hrows b hP_ne hP_bdd ↦ ?_⟩
  dsimp only; have hm : 2 ≤ m := polyhedron_two_le_of_nonempty_isBounded hn hP_ne hP_bdd
  have hm_cast : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlog_m : (1 / 2 : ℝ) ≤ Real.log (m : ℝ) := (lwb2_m_ge_two_scalar hm).1
  have hlog_pos : 0 < Real.log (m : ℝ) := by linarith
  set p : ℝ := 4 + C_p * Real.log m
  have hp4 : 4 ≤ p := by dsimp only [p, C_p]; linarith
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  set M : ℝ := C_M * (Real.log m) ^ ((5 : ℝ) / 2); have hM_pos : 0 < M := by positivity
  have hM_sq : M ^ 2 / 4 = C_ν * (Real.log m) ^ 5 := by
    dsimp only [M, C_ν]; rw [mul_pow, ← Real.rpow_natCast ((Real.log (m : ℝ)) ^ ((5 : ℝ) / 2)) 2,
      ← Real.rpow_mul hlog_pos.le, show ((5 : ℝ) / 2) * (2 : ℕ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]; ring
  have hbar : IsSelfConcordantBarrierOn {x | ∀ i, b i < (A *ᵥ x.ofLp) i}
      (lewisWeightBarrier A b p (C_ν * (Real.log m) ^ 5))
      (C_ν * (n : ℝ) * (Real.log m) ^ 5) := by
    have hb0 := isSelfConcordantBarrierOn_lewisWeightBarrier_of_thirdDeriv_bound A b hp2 hM_pos
      hA hrows (lee_sidford_lewisPotential_thirdDeriv_bound hm A hA hrows b)
    rwa [hM_sq, mul_right_comm] at hb0
  refine ⟨hbar, fun x hx {ε} hε ↦ ?_⟩
  set c_scale : ℝ := C_ν * (Real.log m) ^ 5; have hc_pos : 0 < c_scale := by positivity
  set D : ℝ := C_δ * (m : ℝ) * (Real.log m) ^ 3; have hD_pos : 0 < D := by positivity
  have hD_ge : 4 ≤ D := by
    have hCδ_ge : 16 ≤ C_δ := by norm_num [C_δ, C_ν, C_M, C_p]
    have hlog3 : (1 / 8 : ℝ) ≤ (Real.log m) ^ 3 := by
      have h2 := pow_le_pow_left₀ (by norm_num) hlog_m 3; norm_num at h2; exact h2
    exact (by norm_num : (4 : ℝ) ≤ 32 * (1 / 8)).trans
      (mul_le_mul (by nlinarith) hlog3 (by norm_num) (by positivity))
  set t : ℝ := min ε (1 / 2) / D; have ht_pos : 0 < t := div_pos (lt_min hε (by norm_num)) hD_pos
  have ht_le : t ≤ 1 / 8 := (div_le_iff₀ hD_pos).mpr (by linarith [min_le_right ε (1 / 2 : ℝ)])
  set δ : ℝ := t ^ 2; have hδ_pos : 0 < δ := sq_pos_of_pos ht_pos
  have hδ_le_t : δ ≤ t := by dsimp only [δ]; nlinarith
  have hδ_half : δ ≤ 1 / 2 := by dsimp only [δ]; nlinarith
  refine ⟨hδ_pos, hδ_half, fun u_hat hu ↦ ?_⟩
  have hn_le_m : (n : ℝ) ≤ (m : ℝ) := by
    have hAx := injective_mulVec_polytopeSlackMatrix hA hx
    have hAx_rows := row_ne_zero_polytopeSlackMatrix hrows hx
    exact ((sum_lpLewisWeight hAx hAx_rows hp0).symm.trans_le
      (Finset.sum_le_sum fun i _ ↦ lpLewisWeight_le_one hAx hAx_rows hp0 i)).trans_eq (by simp)
  have hg_err : 4 * c_scale * δ ^ 2 * (n : ℝ) ≤ ε ^ 2 := by
    have hδ2 := pow_le_pow_left₀ hδ_pos.le
      (hδ_le_t.trans (div_le_div_of_nonneg_right (min_le_left _ _) hD_pos.le)) 2
    have hCδ2 : 8 * C_ν ≤ C_δ ^ 2 := by norm_num [C_δ, C_ν, C_M, C_p]
    have hlog6 : (Real.log m) ^ 5 ≤ 2 * (Real.log m) ^ 6 := by nlinarith [hlog_m]
    have hcoef : 4 * c_scale * (n : ℝ) ≤ D ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog6 hCν.le) (by norm_num))
        (by nlinarith : (n : ℝ) ≤ (m : ℝ) ^ 2) (Nat.cast_nonneg n) (by positivity)).trans
        ((by ring : 4 * (C_ν * (2 * (Real.log m) ^ 6)) * (m : ℝ) ^ 2 =
          8 * C_ν * ((m : ℝ) ^ 2 * (Real.log m) ^ 6)) ▸
          (mul_le_mul_of_nonneg_right hCδ2 (by positivity)).trans_eq (by dsimp only [D]; ring))
    exact ((mul_le_mul hcoef hδ2 (by positivity) (by positivity)).trans_eq
      (by rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hD_pos.ne')])).trans_eq' (by ring)
  have hlog_sand := approxLewisBarrierHessLog_loewner_sandwich A b hp4 hc_pos hδ_pos.le hδ_half
    hA hrows hx hu
  have hhigh_δ : δ ≤ min ε (1 / 2) / (1000 * ((m : ℝ) + 1) * p ^ 2) := by
    have hp2_le : p ^ 2 ≤ (8 + C_p) ^ 2 * (Real.log m) ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (by positivity)
        (by dsimp only [p]; nlinarith : p ≤ (8 + C_p) * Real.log m) 2
    have hprod := mul_le_mul (by linarith : 1000 * ((m : ℝ) + 1) ≤ 1000 * (2 * (m : ℝ))) hp2_le
      (by positivity) (by positivity)
    have hD_ge_high : 1000 * ((m : ℝ) + 1) * p ^ 2 ≤ D :=
      (by nlinarith [(by positivity :
        0 ≤ 1000 * (2 * (m : ℝ)) * ((8 + C_p) ^ 2 * (Real.log m) ^ 2))] :
        1000 * ((m : ℝ) + 1) * p ^ 2 ≤ 4000 * (8 + C_p) ^ 2 * (m : ℝ) * (Real.log m) ^ 3).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by dsimp only [C_δ]; linarith) (by positivity)) (by positivity))
    exact hδ_le_t.trans (div_le_div_of_nonneg_left (le_min hε.le (by norm_num))
      (by positivity) hD_ge_high)
  refine ⟨(approxLewisBarrierGrad_err_le A b hp2 hc_pos hδ_pos.le hδ_half hA hrows hx hu).trans
    hg_err, ⟨hlog_sand.1, hlog_sand.2.1, hlog_sand.2.2.trans ?_⟩,
    approxLewisBarrierHessHigh_loewner_sandwich A b hp4 hc_pos hε hδ_pos.le hhigh_δ
      hA hrows hx hu⟩
  rw [Matrix.le_iff, ← sub_smul]
  exact ((hessianMat_lewisWeightBarrier A b c_scale hp2 hA hrows hx) ▸
    (posDef_hessianMat_lewisPotential A b hp2 hA hrows hx).smul hc_pos).posSemidef.smul
    (sub_nonneg.mpr (by dsimp only [p, C_H]; nlinarith))

/-- **Half-line / `m = 1` hypothesis sharpness**: on `{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0}`
(`m = 1, n = 1`), `Real.log (1 : ℕ) = 0`, whereas `|D³ϕ_p(x)[u, u, u]| = 2` at `x = u = ![1]`,
refuting `lee_sidford_lewisPotential_thirdDeriv_bound` whenever `2 ≤ m` is dropped. -/
theorem not_lee_sidford_thirdDeriv_bound_finOne_halfLine (C_p C_M : ℝ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let b : Fin 1 → ℝ := ![0]
    let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | ∀ i, b i < (A *ᵥ x.ofLp) i}
    let p : ℝ := 4 + C_p * Real.log (1 : ℕ)
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    Function.Injective A.mulVec ∧ (∀ i, A i ≠ 0) ∧ P.Nonempty ∧ x ∈ P ∧
      C_M * (Real.log (1 : ℕ)) ^ ((5 : ℝ) / 2) *
          (u.ofLp ⬝ᵥ (hessianMat (lewisPotential A b p) x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2) <
        |iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![u, u, u]| := by
  intro A b P p x u
  have hp_eq : p = 4 := by simp [p]
  have hp2 : 2 < p := by rw [hp_eq]; norm_num
  have hA : Function.Injective A.mulVec := fun _ _ hv ↦ by
    ext j; fin_cases j; simpa [A, Matrix.mulVec, dotProduct] using congrFun hv 0
  have hrows : ∀ i, A i ≠ 0 := fun i h0 ↦ by fin_cases i; have h := congrFun h0 0; norm_num [A] at h
  have hxP : x ∈ P := fun i ↦ by fin_cases i; simp [A, b, x, Matrix.mulVec, dotProduct]
  have hpot_eq : ∀ y : EuclideanSpace ℝ (Fin 1), y.ofLp 0 ∈ Set.Ioi (0 : ℝ) →
      lewisPotential A b p y = -Real.log (y.ofLp 0) - 1 / 4 := fun y hy ↦ by
    have hyP : y ∈ P := fun i ↦ by fin_cases i; simpa [A, b, Matrix.mulVec, dotProduct] using hy
    rw [lewisPotential_apply_of_mem A b p hyP]; dsimp only
    have hu_one : lpLewisWeight (polytopeSlackMatrix A b y) p = 1 := by
      ext i; fin_cases i
      simpa using sum_lpLewisWeight (injective_mulVec_polytopeSlackMatrix hA hyP)
        (row_ne_zero_polytopeSlackMatrix hrows hyP) (by linarith [hp_eq] : 0 < p)
    rw [hu_one, hp_eq, Matrix.det_fin_one]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Pi.one_apply,
      Real.one_rpow, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
      polytopeSlackMatrix_apply, A, b, Matrix.of_apply, Matrix.cons_val_fin_one, Matrix.mulVec,
      dotProduct, mul_one, sub_zero, one_mul]
    rw [← sq, Real.log_pow, Real.log_inv]; norm_num; ring
  set π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hnhds : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < z.ofLp 0 →
      {y : EuclideanSpace ℝ (Fin 1) | y.ofLp 0 ∈ Set.Ioi (0 : ℝ)} ∈ 𝓝 z := fun _ hz ↦
    (isOpen_Ioi.preimage π₀.continuous).mem_nhds hz
  have hfd1 : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < z.ofLp 0 →
      fderiv ℝ (lewisPotential A b p) z = (-(z.ofLp 0)⁻¹) • π₀ := fun z hz ↦
    (((((Real.hasDerivAt_log hz.ne').neg).sub_const (1 / 4 : ℝ)).comp_hasFDerivAt z
      π₀.hasFDerivAt).congr_of_eventuallyEq (Eventually.mono (hnhds z hz) hpot_eq)).fderiv
  have hfd2 : ∀ z : EuclideanSpace ℝ (Fin 1), 0 < z.ofLp 0 →
      fderiv ℝ (fderiv ℝ (lewisPotential A b p)) z = ((z.ofLp 0 ^ 2)⁻¹ • π₀).smulRight π₀ :=
    fun z hz ↦ (((((hasDerivAt_inv hz.ne').neg.congr_deriv (neg_neg _)).comp_hasFDerivAt z
      π₀.hasFDerivAt).smul_const π₀).congr_of_eventuallyEq
        (Eventually.mono (hnhds z hz) fun y hy ↦ by rw [hfd1 y hy]; rfl)).fderiv
  have hd2 := ((contDiffOn_lewisPotential A b hp2 hA hrows).contDiffAt
    ((lwb2_isOpen_polytope A b).mem_nhds hxP)).differentiableAt_iteratedFDeriv
    (by norm_num : (2 : WithTop ℕ∞) < 3)
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  set ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ℝ ![u, u]
  have hcomp :
      HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ 2 (lewisPotential A b p) (x + s • u) ![u, u])
        (iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![u, u, u]) 0 := by
    have h3 : (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (lewisPotential A b p)) x)) u =
        iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![u, u, u] := by
      have htail : Fin.tail ![u, u, u] = ![u, u] := by ext i; fin_cases i <;> rfl
      change fderiv ℝ (iteratedFDeriv ℝ 2 (lewisPotential A b p)) x u ![u, u] = _
      rw [iteratedFDeriv_succ_apply_left (m := ![u, u, u]), htail]; rfl
    simpa only [Function.comp_def, ev, ContinuousMultilinearMap.apply_apply, h3] using
      (ev.hasFDerivAt.comp x hd2.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have hev2 : (fun s : ℝ ↦ iteratedFDeriv ℝ 2 (lewisPotential A b p) (x + s • u) ![u, u]) =ᶠ[𝓝 0]
      fun s : ℝ ↦ ((1 + s) ^ 2)⁻¹ := by
    filter_upwards [hγ.continuousAt.eventually ((isOpen_Ioi.preimage π₀.continuous).mem_nhds
      (by simp [π₀, x] : (fun s : ℝ ↦ x + s • u) 0 ∈ π₀ ⁻¹' Set.Ioi 0))] with s hs
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ (lewisPotential A b p)) (x + s • u) u u = _; rw [hfd2 (x + s • u) hs]
    simp [π₀, show (x + s • u).ofLp 0 = 1 + s by simp [x, u], show u.ofLp 0 = 1 from rfl]
  have hd3_eq : iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![u, u, u] = -2 :=
    hcomp.unique ((((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).inv
      (by norm_num)).congr_deriv (by norm_num)).congr_of_eventuallyEq hev2)
  refine ⟨hA, hrows, ⟨x, hxP⟩, hxP, ?_⟩
  rw [Nat.cast_one, Real.log_one, Real.zero_rpow (by norm_num), mul_zero, zero_mul, hd3_eq]
  norm_num

end MainTheorems

end Optimization
