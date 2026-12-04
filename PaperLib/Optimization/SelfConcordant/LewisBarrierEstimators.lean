module

public import PaperLib.Optimization.SelfConcordant.LewisPotential
public import PaperLib.Optimization.SelfConcordant.LewisWeights
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Optimization.SelfConcordant.LewisBarrierBounds
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Perturbation Bounds for Approximate $\ell_p$ Lewis-Weight Barrier Estimators

Explicit error bounds for the approximate gradient estimator (`approxLewisBarrierGrad`), the coarse
$O(p)$-accurate Hessian estimator (`approxLewisBarrierHessLog`), and the high-precision
$(1 \pm \varepsilon)$-accurate Hessian estimator (`approxLewisBarrierHessHigh`) computed from any
multiplicatively $(1 \pm \delta)$-accurate Lewis-weight vector `u_hat`.

## Main declarations

* `Optimization.approxLewisBarrierGrad_err_le`: dual local-norm error bound
  `‖g - ∇ψ(x)‖_{∇²ψ(x)⁻¹}^2 ≤ 4 c δ² n` for `2 < p` and `0 ≤ δ ≤ 1 / 2`.
* `Optimization.approxLewisBarrierHessLog_loewner_sandwich`: symmetry and
  `∇²ψ(x) ≤ H_log ≤ 4(p + 3) ∇²ψ(x)` for `4 ≤ p` and `0 ≤ δ ≤ 1 / 2`.
* `Optimization.approxLewisBarrierHessHigh_loewner_sandwich`: symmetry and
  `(1 - ε) ∇²ψ(x) ≤ H_high ≤ (1 + ε) ∇²ψ(x)` for `4 ≤ p`, `0 < ε`, and
  `0 ≤ δ ≤ min ε (1 / 2) / (1000 (m + 1) p²)`.
-/

public section

open Filter InnerProductSpace Set Topology
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Optimization

/-! ### Private Matrix, Projection, and Perturbation Helpers -/

section PrivateHelpers

private def lbeGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Aᵀ * Matrix.diagonal w * A

private lemma lbeGram_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (j k : Fin n) : lbeGram A w j k = ∑ i, w i * A i j * A i k := by
  simp only [lbeGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma lbeGram_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    (lbeGram A w)ᵀ = lbeGram A w := by simp [lbeGram, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma lbe_smul_lbeGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) (c : ℝ) :
    c • lbeGram A w = lbeGram A (fun i ↦ c * w i) := by
  ext j k; simp only [Matrix.smul_apply, lbeGram_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_lbeGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (lbeGram A w).PosSemidef := by
  simpa only [lbeGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same A

private lemma posDef_lbeGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) : (lbeGram A w).PosDef := by
  simpa only [lbeGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same hA

private lemma lbeGram_le_of_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w₁ w₂ : Fin m → ℝ}
    (hle : ∀ i, w₁ i ≤ w₂ i) : lbeGram A w₁ ≤ lbeGram A w₂ := by
  rw [Matrix.le_iff, show lbeGram A w₂ - lbeGram A w₁ = lbeGram A (w₂ - w₁) by
    ext j k; simp only [Matrix.sub_apply, lbeGram_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact posSemidef_lbeGram A fun i ↦ sub_nonneg.mpr (hle i)

private lemma lbe_le_of_sub_eq {k : ℕ} {A B C D : Matrix (Fin k) (Fin k) ℝ} (h : A ≤ B)
    (heq : D - C = B - A) : C ≤ D := by rw [Matrix.le_iff] at h ⊢; rwa [heq]

private lemma lbe_smul_le_smul {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    {a b : ℝ} (hab : a ≤ b) : a • M ≤ b • M := by
  rw [Matrix.le_iff, ← sub_smul]; exact hM.smul (sub_nonneg.mpr hab)

private lemma lbe_diagonal_le_diagonal {k : ℕ} {f g : Fin k → ℝ} (h : ∀ i, f i ≤ g i) :
    Matrix.diagonal f ≤ Matrix.diagonal g := by
  rw [Matrix.le_iff, show Matrix.diagonal g - Matrix.diagonal f = Matrix.diagonal (g - f) by
    ext i j; by_cases hij : i = j <;> simp [hij]]
  exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (h i)

private lemma lbe_symm_dotProduct_mulVec {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : Mᵀ = M)
    (a b : Fin k → ℝ) : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]

private lemma lbe_smul_inv {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {s : ℝ}
    (hs : 0 < s) : (s • G)⁻¹ = s⁻¹ • G⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hs.ne', one_smul]
  exact Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')

private lemma lbe_diagonal_inv {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  simp [hd, Matrix.diagonal_one]

private lemma lbe_diag_conj_inv {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) {s : ℝ}
    (hs : 0 < s) :
    Matrix.diagonal u * (s • Matrix.diagonal u)⁻¹ * Matrix.diagonal u =
      s⁻¹ • Matrix.diagonal u := by
  rw [lbe_smul_inv (Matrix.PosDef.diagonal hu) hs, Matrix.mul_smul, Matrix.smul_mul,
    lbe_diagonal_inv fun i ↦ (hu i).ne']
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij, (hu _).ne']

private noncomputable def lbeProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A * (lbeGram A w)⁻¹ * Aᵀ *
    Matrix.diagonal (fun i ↦ Real.sqrt (w i))

private lemma lbeProj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (i j : Fin m) :
    lbeProj A w i j = Real.sqrt (w i) * Real.sqrt (w j) * (A i ⬝ᵥ ((lbeGram A w)⁻¹ *ᵥ A j)) := by
  have hmid : (A * (lbeGram A w)⁻¹ * Aᵀ) i j = A i ⬝ᵥ ((lbeGram A w)⁻¹ *ᵥ A j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show lbeProj A w = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * (A * (lbeGram A w)⁻¹ * Aᵀ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (w i)) by simp only [lbeProj, Matrix.mul_assoc],
    show ∀ (d : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
      (Matrix.diagonal d * M * Matrix.diagonal d) i j = d i * M i j * d j by
      intro d M; simp [Matrix.mul_apply, Matrix.diagonal_apply], hmid]; ring

private lemma lbeProj_isSymm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    (lbeProj A w).IsSymm := by
  simp [Matrix.IsSymm, lbeProj, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    lbeGram_transpose, Matrix.mul_assoc]

private lemma lbeProj_posSemidef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (lbeProj A w).PosSemidef := by
  let C : Matrix (Fin n) (Fin m) ℝ := Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i))
  exact (show lbeProj A w = Cᴴ * (lbeGram A w)⁻¹ * C by
    simp [lbeProj, C, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc]) ▸ (posSemidef_lbeGram A hw).inv.conjTranspose_mul_mul_same C

private lemma lbeProj_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    lbeProj A w * lbeProj A w = lbeProj A w := by
  have hinv : (lbeGram A w)⁻¹ * lbeGram A w = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_lbeGram A hA hw).det_pos.ne')
  have hsqrt : Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)) = Matrix.diagonal w := by
    ext i j; by_cases hij : i = j <;> simp [hij, Real.mul_self_sqrt (hw _).le]
  calc lbeProj A w * lbeProj A w
      = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A * ((lbeGram A w)⁻¹ * (Aᵀ *
          (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (w i))) * A)) *
          (lbeGram A w)⁻¹ * Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) := by
        simp only [lbeProj, Matrix.mul_assoc]
    _ = lbeProj A w := by rw [hsqrt, ← lbeGram, hinv, Matrix.mul_one]; rfl

private lemma lbeProj_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) : lbeProj A w ≤ 1 := by
  rw [Matrix.le_iff]; let Q := (1 : Matrix (Fin m) (Fin m) ℝ) - lbeProj A w
  have hQ_sq : Qᴴ * Q = Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      (lbeProj_isSymm A w).eq]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      lbeProj_mul_self A hA hw]; abel
  exact show Q.PosSemidef from hQ_sq ▸ Matrix.posSemidef_conjTranspose_mul_self Q

private lemma lbeProj_hadamard_le_diag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    lbeProj A w ⊙ lbeProj A w ≤ Matrix.diagonal (lbeProj A w).diag := by
  simpa only [one_smul] using
    (lbeProj_posSemidef A (fun i ↦ (hw i).le)).hadamard_le_smul_diagonal_diag (M := 1)
      (by simpa only [one_smul] using lbeProj_le_one A hA hw)

private lemma lbe_hessCore_posDef {m n : ℕ} (Ax : Matrix (Fin m) (Fin n) ℝ) {p α : ℝ} (hα : 0 < α)
    {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) :
    (lbeProj Ax (fun i ↦ u i ^ (1 - 2 / p)) ⊙ lbeProj Ax (fun i ↦ u i ^ (1 - 2 / p)) +
      α • Matrix.diagonal u).PosDef := by
  have hw_nn : ∀ i, 0 ≤ u i ^ (1 - 2 / p) := fun i ↦ Real.rpow_nonneg (hu i).le _
  rw [add_comm]; exact ((Matrix.PosDef.diagonal hu).smul hα).add_posSemidef
    ((lbeProj_posSemidef Ax hw_nn).hadamard (lbeProj_posSemidef Ax hw_nn))

private lemma lbe_le_hessianCore {m n : ℕ} {Ax : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    (hp : 2 < p) (hAx : Function.Injective Ax.mulVec) (hrows : ∀ i, Ax i ≠ 0) :
    let α := 2 / (p - 2); let u₀ := lpLewisWeight Ax p
    let P₀ := lbeProj Ax (fun i ↦ u₀ i ^ (1 - 2 / p)); let W₀ := Matrix.diagonal u₀
    W₀ ≤ (2 * (1 + α) ^ 2) • (W₀ * (P₀ ⊙ P₀ + α • W₀)⁻¹ * W₀) - (1 + 2 * α) • W₀ := by
  dsimp only; let α := 2 / (p - 2); have hp0 : 0 < p := by linarith
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp); have h1α : 0 < 1 + α := by linarith
  let u₀ := lpLewisWeight Ax p; let w₀ : Fin m → ℝ := fun i ↦ u₀ i ^ (1 - 2 / p)
  let P₀ := lbeProj Ax w₀; let W₀ := Matrix.diagonal u₀; let B₀ := P₀ ⊙ P₀ + α • W₀
  have hu₀_lw := isLpLewisWeight_lpLewisWeight hAx hrows hp0
  have hw₀_pos : ∀ i, 0 < w₀ i := fun i ↦ Real.rpow_pos_of_pos (hu₀_lw.pos i) _
  have hP₀_diag : Matrix.diagonal P₀.diag = W₀ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, P₀, W₀, w₀, u₀,
        lbeProj_apply, lbeGram, Real.mul_self_sqrt (hw₀_pos _).le, ← hu₀_lw.eq_apply i,
        ← Real.rpow_add (hu₀_lw.pos i), show 1 - 2 / p + 2 / p = 1 by ring, Real.rpow_one]
    · simp [hij, W₀]
  have hB_le : B₀ ≤ (1 + α) • W₀ := lbe_le_of_sub_eq
    (hP₀_diag ▸ lbeProj_hadamard_le_diag Ax hAx hw₀_pos) (by ext i j; simp [B₀]; ring)
  have hconj := Matrix.transpose_mul_mul_le_of_le
    ((lbe_hessCore_posDef Ax hα hu₀_lw.pos).inv_le_inv hB_le) W₀
  rw [Matrix.diagonal_transpose, lbe_diag_conj_inv hu₀_lw.pos h1α] at hconj
  have h1 := smul_le_smul_of_nonneg_left hconj (by positivity : 0 ≤ 2 * (1 + α) ^ 2)
  rw [smul_smul, show 2 * (1 + α) ^ 2 * (1 + α)⁻¹ = 2 * (1 + α) by
    rw [sq, mul_assoc, mul_inv_cancel_right₀ h1α.ne']] at h1
  exact lbe_le_of_sub_eq h1 (by ext i j; simp [W₀]; ring)

private lemma lbe_approxMul_pos_and_abs {δ u_hat u_bar : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hub : 0 < u_bar) (h : ApproxMul δ u_hat u_bar) :
    0 < u_hat ∧ u_hat ≤ 2 * u_bar ∧ |u_hat - u_bar| ≤ 2 * δ * u_bar := by
  have hu_pos : 0 < u_hat := by rw [approxMul_iff] at h; nlinarith
  have hs := h.symm_of_le_half hδ0 hδ hu_pos; rw [approxMul_iff] at h hs
  exact ⟨hu_pos, by nlinarith, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

private lemma lbe_symm_le_smul_one_of_abs_le {m : ℕ} {E : Matrix (Fin m) (Fin m) ℝ} {c : ℝ}
    (hE : E.IsSymm) (hc : 0 ≤ c) (hab : ∀ i j, |E i j| ≤ c) :
    E ≤ (c * (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rw [Matrix.le_iff]; refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr ?_) fun z ↦ ?_
  · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hE.eq]
  · rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg]
    calc z ⬝ᵥ (E *ᵥ z) = ∑ i : Fin m, ∑ j : Fin m, z i * E i j * z j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, (c / 2) * (z i ^ 2 + z j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            have h1 : |z i * E i j * z j| ≤ c * (|z i| * |z j|) := by
              rw [abs_mul, abs_mul]
              nlinarith [hab i j, mul_nonneg (abs_nonneg (z i)) (abs_nonneg (z j))]
            nlinarith [le_abs_self (z i * E i j * z j), sq_nonneg (|z i| - |z j|),
              sq_abs (z i), sq_abs (z j)]
      _ = c * (m : ℝ) * (z ⬝ᵥ z) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, dotProduct, ← sq]; ring

private lemma lbe_posDef_inv_sandwich {k : ℕ} {Q₁ Q₂ : Matrix (Fin k) (Fin k) ℝ} {η : ℝ}
    (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2)
    (hlo : (1 - η) • Q₁ ≤ Q₂) (hhi : Q₂ ≤ (1 + η) • Q₁) :
    (1 - 2 * η) • Q₁⁻¹ ≤ Q₂⁻¹ ∧ Q₂⁻¹ ≤ (1 + 2 * η) • Q₁⁻¹ := by
  have h1p : 0 < 1 + η := by linarith
  have h1m : 0 < 1 - η := by linarith
  have hinv_lo := lbe_smul_inv hQ₁ h1p ▸ hQ₂.inv_le_inv hhi
  have hinv_hi := lbe_smul_inv hQ₁ h1m ▸ (hQ₁.smul h1m).inv_le_inv hlo
  exact ⟨(lbe_smul_le_smul hQ₁.inv.posSemidef
      (by rw [inv_eq_one_div, le_div_iff₀ h1p]; nlinarith)).trans hinv_lo,
    hinv_hi.trans (lbe_smul_le_smul hQ₁.inv.posSemidef
      (by rw [inv_eq_one_div, div_le_iff₀ h1m]; nlinarith))⟩

private lemma lbe_hessCore_inv_eq {m n : ℕ} (Ax : Matrix (Fin m) (Fin n) ℝ) {p α : ℝ}
    (hα : 0 < α) {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) :
    let w : Fin m → ℝ := fun i ↦ u i ^ (1 - 2 / p); let P := lbeProj Ax w
    let W := Matrix.diagonal u; let Q := W⁻¹ * (P ⊙ P) * W⁻¹ + α • W⁻¹
    Q.PosDef ∧ W * (P ⊙ P + α • W)⁻¹ * W = Q⁻¹ ∧ ∀ i j, (W⁻¹ * (P ⊙ P) * W⁻¹) i j =
      (((u i ^ (-1 / p)) • Ax i) ⬝ᵥ ((lbeGram Ax w)⁻¹ *ᵥ ((u j ^ (-1 / p)) • Ax j))) ^ 2 := by
  dsimp only; let w : Fin m → ℝ := fun i ↦ u i ^ (1 - 2 / p); let P := lbeProj Ax w
  let W := Matrix.diagonal u; let B := P ⊙ P + α • W; let Q := W⁻¹ * (P ⊙ P) * W⁻¹ + α • W⁻¹
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ Real.rpow_nonneg (hu i).le _
  have hPP_psd := (lbeProj_posSemidef Ax hw_nn).hadamard (lbeProj_posSemidef Ax hw_nn)
  have hWinv_eq : W⁻¹ = Matrix.diagonal (fun i ↦ (u i)⁻¹) := lbe_diagonal_inv fun i ↦ (hu i).ne'
  have hWinv_pd : W⁻¹.PosDef := hWinv_eq ▸ Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (hu i)
  have hQ_pd : Q.PosDef := by
    have hc := hPP_psd.conjTranspose_mul_mul_same W⁻¹
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hWinv_eq, Matrix.diagonal_transpose,
      ← hWinv_eq] at hc
    exact (show Q = α • W⁻¹ + W⁻¹ * (P ⊙ P) * W⁻¹ from add_comm _ _) ▸
      (hWinv_pd.smul hα).add_posSemidef hc
  have hB_pd : B.PosDef := (show B = α • W + P ⊙ P from add_comm _ _) ▸
    ((Matrix.PosDef.diagonal hu).smul hα).add_posSemidef hPP_psd
  have hWW : W⁻¹ * W = 1 :=
    Matrix.nonsing_inv_mul W (isUnit_iff_ne_zero.mpr (Matrix.PosDef.diagonal hu).det_pos.ne')
  have hinv_eq : W * B⁻¹ * W = Q⁻¹ := by
    symm; refine Matrix.inv_eq_right_inv ?_
    have hQW : Q * W = W⁻¹ * B := by
      simp only [Q, B, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_assoc, hWW, Matrix.mul_one]
    calc Q * (W * B⁻¹ * W) = (Q * W) * B⁻¹ * W := by simp only [Matrix.mul_assoc]
      _ = W⁻¹ * (B * B⁻¹) * W := by rw [hQW]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB_pd.det_pos.ne'),
          Matrix.mul_one, hWW]
  refine ⟨hQ_pd, hinv_eq, fun i j ↦ ?_⟩
  have hpow_id : ∀ k, (u k)⁻¹ * w k = (u k ^ (-1 / p)) ^ 2 := fun k ↦ by
    dsimp only [w]; rw [← Real.rpow_neg_one, ← Real.rpow_add (hu k),
      show (-1 : ℝ) + (1 - 2 / p) = (-1 / p) + (-1 / p) by ring, Real.rpow_add (hu k), ← sq]
  rw [show (W⁻¹ * (lbeProj Ax w ⊙ lbeProj Ax w) * W⁻¹) i j =
      (u i)⁻¹ * (lbeProj Ax w i j * lbeProj Ax w i j) * (u j)⁻¹ by
      rw [hWinv_eq]; simp [Matrix.mul_apply, Matrix.diagonal_apply],
    lbeProj_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  calc (u i)⁻¹ * ((Real.sqrt (w i) * Real.sqrt (w j) * (Ax i ⬝ᵥ ((lbeGram Ax w)⁻¹ *ᵥ Ax j))) *
        (Real.sqrt (w i) * Real.sqrt (w j) * (Ax i ⬝ᵥ ((lbeGram Ax w)⁻¹ *ᵥ Ax j)))) * (u j)⁻¹
      = ((u i)⁻¹ * (Real.sqrt (w i) * Real.sqrt (w i))) *
          ((u j)⁻¹ * (Real.sqrt (w j) * Real.sqrt (w j))) *
          (Ax i ⬝ᵥ ((lbeGram Ax w)⁻¹ *ᵥ Ax j)) ^ 2 := by ring
    _ = _ := by rw [Real.mul_self_sqrt (hw_nn i), Real.mul_self_sqrt (hw_nn j), hpow_id i,
        hpow_id j]; ring

private lemma lbe_hessHigh_S_entry_diff {m n : ℕ} (Ax : Matrix (Fin m) (Fin n) ℝ) {p δ : ℝ}
    (hp : 4 ≤ p) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hAx : Function.Injective Ax.mulVec)
    (hAx_rows : ∀ i, Ax i ≠ 0) {u_hat : Fin m → ℝ}
    (hu : ∀ i, ApproxMul δ (u_hat i) (lpLewisWeight Ax p i)) :
    let u_bar := lpLewisWeight Ax p
    let P_bar := lbeProj Ax (fun i ↦ u_bar i ^ (1 - 2 / p))
    let P_hat := lbeProj Ax (fun i ↦ u_hat i ^ (1 - 2 / p))
    let W_bar := Matrix.diagonal u_bar; let W_hat := Matrix.diagonal u_hat
    ∀ i j, |(W_hat⁻¹ * (P_hat ⊙ P_hat) * W_hat⁻¹ - W_bar⁻¹ * (P_bar ⊙ P_bar) * W_bar⁻¹) i j| ≤
      48 * δ := by
  dsimp only; have hp0 : 0 < p := by linarith
  let u_bar := lpLewisWeight Ax p; have hu_lw := isLpLewisWeight_lpLewisWeight hAx hAx_rows hp0
  have hub_pos : ∀ i, 0 < u_bar i := hu_lw.pos
  have hu_hat_pos : ∀ i, 0 < u_hat i := fun i ↦
    (lbe_approxMul_pos_and_abs hδ0 hδ (hub_pos i) (hu i)).1
  let w_bar : Fin m → ℝ := fun i ↦ u_bar i ^ (1 - 2 / p)
  let w_hat : Fin m → ℝ := fun i ↦ u_hat i ^ (1 - 2 / p)
  let G_bar := lbeGram Ax w_bar; let G_hat := lbeGram Ax w_hat
  have hG_bar_pd : G_bar.PosDef :=
    posDef_lbeGram Ax hAx fun i ↦ Real.rpow_pos_of_pos (hub_pos i) _
  have hG_hat_pd : G_hat.PosDef :=
    posDef_lbeGram Ax hAx fun i ↦ Real.rpow_pos_of_pos (hu_hat_pos i) _
  have hw_approx : ∀ i, ApproxMul δ (w_hat i) (w_bar i) := fun i ↦
    (hu i).rpow_of_pos hδ0 (by linarith) (hu_hat_pos i)
      (sub_nonneg.mpr ((div_le_one hp0).mpr (by linarith)))
      (by linarith [div_pos zero_lt_two hp0])
  have hG_inv_sand : (1 - δ) • G_bar⁻¹ ≤ G_hat⁻¹ ∧ G_hat⁻¹ ≤ (1 + δ) • G_bar⁻¹ := by
    have h1m : 0 < 1 - δ := by linarith
    have h1p : 0 < 1 + δ := by linarith
    have hlo : (1 - δ) • G_hat ≤ G_bar := by
      rw [lbe_smul_lbeGram]; exact lbeGram_le_of_le Ax fun i ↦ (approxMul_iff.mp (hw_approx i)).1
    have hhi : G_bar ≤ (1 + δ) • G_hat := by
      rw [lbe_smul_lbeGram]; exact lbeGram_le_of_le Ax fun i ↦ (approxMul_iff.mp (hw_approx i)).2
    have h1 := lbe_smul_inv hG_hat_pd h1m ▸ (hG_hat_pd.smul h1m).inv_le_inv hlo
    have h2 := lbe_smul_inv hG_hat_pd h1p ▸ hG_bar_pd.inv_le_inv hhi
    exact ⟨by simpa only [smul_inv_smul₀ h1m.ne'] using smul_le_smul_of_nonneg_left h1 h1m.le,
      by simpa only [smul_inv_smul₀ h1p.ne'] using smul_le_smul_of_nonneg_left h2 h1p.le⟩
  let v_bar : Fin m → Fin n → ℝ := fun i ↦ (u_bar i ^ (-1 / p)) • Ax i
  let v_hat : Fin m → Fin n → ℝ := fun i ↦ (u_hat i ^ (-1 / p)) • Ax i
  have hβ_diag : ∀ i, v_bar i ⬝ᵥ (G_bar⁻¹ *ᵥ v_bar i) = 1 := fun i ↦ by
    dsimp only [v_bar]; rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, show G_bar = lbeGram Ax (fun k ↦ u_bar k ^ (1 - 2 / p)) from rfl, lbeGram,
      ← hu_lw.eq_apply i, ← mul_assoc, ← Real.rpow_add (hub_pos i), ← Real.rpow_add (hub_pos i),
      show -1 / p + -1 / p + 2 / p = 0 by ring, Real.rpow_zero]
  have hGb_symm := lbe_symm_dotProduct_mulVec (M := G_bar⁻¹)
    (by rw [Matrix.transpose_nonsing_inv, lbeGram_transpose])
  have hGh_symm := lbe_symm_dotProduct_mulVec (M := G_hat⁻¹)
    (by rw [Matrix.transpose_nonsing_inv, lbeGram_transpose])
  have hβ_bar_le : ∀ i j, |v_bar i ⬝ᵥ (G_bar⁻¹ *ᵥ v_bar j)| ≤ 1 := fun i j ↦ by
    have hnn1 : 0 ≤ (v_bar i - v_bar j) ⬝ᵥ (G_bar⁻¹ *ᵥ (v_bar i - v_bar j)) := by
      simpa only [star_trivial, RCLike.re_to_real] using
        hG_bar_pd.inv.posSemidef.re_dotProduct_nonneg (v_bar i - v_bar j)
    have hnn2 : 0 ≤ (v_bar i + v_bar j) ⬝ᵥ (G_bar⁻¹ *ᵥ (v_bar i + v_bar j)) := by
      simpa only [star_trivial, RCLike.re_to_real] using
        hG_bar_pd.inv.posSemidef.re_dotProduct_nonneg (v_bar i + v_bar j)
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hGb_symm (v_bar j) (v_bar i), hβ_diag i, hβ_diag j] at hnn1
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hGb_symm (v_bar j) (v_bar i), hβ_diag i, hβ_diag j] at hnn2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hα : 0 < 2 / (p - 2) := div_pos zero_lt_two (by linarith)
  have hS_bar := (lbe_hessCore_inv_eq Ax (p := p) hα hub_pos).2.2
  have hS_hat := (lbe_hessCore_inv_eq Ax (p := p) hα hu_hat_pos).2.2
  intro i j; rw [Matrix.sub_apply, hS_hat i j, hS_bar i j]
  let β_bar := v_bar i ⬝ᵥ (G_bar⁻¹ *ᵥ v_bar j); let β_til := v_bar i ⬝ᵥ (G_hat⁻¹ *ᵥ v_bar j)
  have hquad_diff : ∀ z : Fin n → ℝ,
      |z ⬝ᵥ ((G_hat⁻¹ - G_bar⁻¹) *ᵥ z)| ≤ δ * (z ⬝ᵥ (G_bar⁻¹ *ᵥ z)) := fun z ↦ by
    have hlo_z := Matrix.dotProduct_mulVec_le_of_loewner hG_inv_sand.1 z
    have hhi_z := Matrix.dotProduct_mulVec_le_of_loewner hG_inv_sand.2 z
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hlo_z hhi_z
    rw [Matrix.sub_mulVec, dotProduct_sub]; exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hpol : 4 * (β_til - β_bar) =
      (v_bar i + v_bar j) ⬝ᵥ ((G_hat⁻¹ - G_bar⁻¹) *ᵥ (v_bar i + v_bar j)) -
        (v_bar i - v_bar j) ⬝ᵥ ((G_hat⁻¹ - G_bar⁻¹) *ᵥ (v_bar i - v_bar j)) := by
    have hD_symm : ∀ a b, a ⬝ᵥ ((G_hat⁻¹ - G_bar⁻¹) *ᵥ b) = b ⬝ᵥ ((G_hat⁻¹ - G_bar⁻¹) *ᵥ a) :=
      fun a b ↦ by simp only [Matrix.sub_mulVec, dotProduct_sub, hGh_symm a b, hGb_symm a b]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, hD_symm (v_bar j) (v_bar i)]
    dsimp only [β_til, β_bar]; simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
  have hsum_z : (v_bar i + v_bar j) ⬝ᵥ (G_bar⁻¹ *ᵥ (v_bar i + v_bar j)) +
      (v_bar i - v_bar j) ⬝ᵥ (G_bar⁻¹ *ᵥ (v_bar i - v_bar j)) = 4 := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub,
      add_dotProduct, sub_dotProduct, hGb_symm (v_bar j) (v_bar i), hβ_diag i, hβ_diag j]; ring
  have htil_diff : |β_til - β_bar| ≤ 2 * δ := by
    have h1 := abs_sub ((v_bar i + v_bar j) ⬝ᵥ ((G_hat⁻¹ - G_bar⁻¹) *ᵥ (v_bar i + v_bar j)))
      ((v_bar i - v_bar j) ⬝ᵥ ((G_hat⁻¹ - G_bar⁻¹) *ᵥ (v_bar i - v_bar j)))
    rw [← hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    nlinarith [hquad_diff (v_bar i + v_bar j), hquad_diff (v_bar i - v_bar j)]
  let r : Fin m → ℝ := fun k ↦ (u_bar k / u_hat k) ^ (1 / p)
  have hr_approx : ∀ k, 1 - δ ≤ r k ∧ r k ≤ 1 + δ := fun k ↦ by
    have hk := approxMul_iff.mp (hu k)
    have hdiv : ApproxMul δ 1 (u_bar k / u_hat k) := by
      rw [approxMul_iff, mul_one, mul_one]
      exact ⟨(le_div_iff₀ (hu_hat_pos k)).mpr hk.1, (div_le_iff₀ (hu_hat_pos k)).mpr hk.2⟩
    have hrk := hdiv.rpow_of_pos (q := 1 / p) hδ0 (by linarith) zero_lt_one (by positivity)
      ((div_le_one hp0).mpr (by linarith))
    rwa [approxMul_iff, Real.one_rpow, mul_one, mul_one] at hrk
  have hv_rel : ∀ k, v_hat k = r k • v_bar k := fun k ↦ by
    dsimp only [v_hat, v_bar, r]; rw [smul_smul]; congr 1
    rw [Real.div_rpow (hub_pos k).le (hu_hat_pos k).le, show -1 / p = -(1 / p) by ring,
      Real.rpow_neg (hu_hat_pos k).le, Real.rpow_neg (hub_pos k).le]
    field_simp [(Real.rpow_pos_of_pos (hu_hat_pos k) _).ne',
      (Real.rpow_pos_of_pos (hub_pos k) _).ne']
  rw [show v_hat i ⬝ᵥ (G_hat⁻¹ *ᵥ v_hat j) = r i * r j * β_til by
    rw [hv_rel i, hv_rel j, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul]; dsimp only [β_til]; ring]
  have hri_abs : |r i - 1| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [(hr_approx i).2],
    by linarith [(hr_approx i).1]⟩
  have hrj_abs : |r j - 1| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [(hr_approx j).2],
    by linarith [(hr_approx j).1]⟩
  have hrj_le : |r j| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [(hr_approx j).1],
    by linarith [(hr_approx j).2]⟩
  have hprod_diff : |r i * r j - 1| ≤ 3 * δ := by
    rw [show r i * r j - 1 = (r i - 1) * r j + (r j - 1) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    nlinarith [abs_nonneg (r i - 1), abs_nonneg (r j)]
  have htil_abs : |β_til| ≤ 2 := by
    have h1 := abs_add_le (β_til - β_bar) β_bar
    rw [sub_add_cancel] at h1; linarith [hβ_bar_le i j]
  have hhat_diff : |r i * r j * β_til - β_bar| ≤ 8 * δ := by
    rw [show r i * r j * β_til - β_bar = (r i * r j - 1) * β_til + (β_til - β_bar) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    nlinarith [abs_nonneg (r i * r j - 1), abs_nonneg β_til]
  have hsum_abs : |r i * r j * β_til + β_bar| ≤ 6 := by
    have h2b : |2 * β_bar| ≤ 2 := by
      rw [abs_mul, abs_of_pos zero_lt_two]; linarith [hβ_bar_le i j]
    rw [show r i * r j * β_til + β_bar = (r i * r j * β_til - β_bar) + 2 * β_bar by ring]
    linarith [abs_add_le (r i * r j * β_til - β_bar) (2 * β_bar)]
  calc |(r i * r j * β_til) ^ 2 - β_bar ^ 2|
      = |r i * r j * β_til - β_bar| * |r i * r j * β_til + β_bar| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (8 * δ) * 6 := mul_le_mul hhat_diff hsum_abs (abs_nonneg _) (by positivity)
    _ = 48 * δ := by ring

end PrivateHelpers

/-! ### Explicit Estimator Perturbation Theorems -/

section EstimatorPerturbation

/-- Dual-norm squared perturbation bound for `approxLewisBarrierGrad` under multiplicative
`(1 ± δ)` Lewis-weight approximation (`2 < p`, `0 ≤ δ ≤ 1 / 2`). -/
theorem approxLewisBarrierGrad_err_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {p c_scale δ : ℝ} (hp : 2 < p) (hc : 0 < c_scale) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i})
    {u_hat : Fin m → ℝ}
    (hu : ∀ i, ApproxMul δ (u_hat i) (lpLewisWeight (polytopeSlackMatrix A b x) p i)) :
    let ψ := lewisWeightBarrier A b p c_scale
    let g := approxLewisBarrierGrad A b c_scale x u_hat
    (g - gradient ψ x).ofLp ⬝ᵥ ((hessianMat ψ x)⁻¹ *ᵥ (g - gradient ψ x).ofLp) ≤
      4 * c_scale * δ ^ 2 * (n : ℝ) := by
  dsimp only; have hp0 : 0 < p := by linarith
  let Ax := polytopeSlackMatrix A b x; let u_bar := lpLewisWeight Ax p
  have hAx := injective_mulVec_polytopeSlackMatrix hA hx
  have hAx_rows := row_ne_zero_polytopeSlackMatrix hrows hx
  have hub_pos := lpLewisWeight_pos hAx hAx_rows hp0
  let s : Fin m → ℝ := fun i ↦ Real.sqrt (u_bar i)
  let d : Fin m → ℝ := fun i ↦ (u_hat i - u_bar i) / s i
  let v := (Axᵀ * Matrix.diagonal s) *ᵥ d
  have herr_eq : (approxLewisBarrierGrad A b c_scale x u_hat -
      gradient (lewisWeightBarrier A b p c_scale) x).ofLp = -(c_scale • v) := by
    rw [approxLewisBarrierGrad_def, gradient_lewisWeightBarrier A b c_scale hp hA hrows hx,
      gradient_lewisPotential A b hp hA hrows hx]
    have hsd : Matrix.diagonal s *ᵥ d = u_hat - u_bar := by
      ext i; rw [Matrix.mulVec_diagonal, Pi.sub_apply]
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hub_pos i)).ne'
    ext j; simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul, v, ← Matrix.mulVec_mulVec, hsd,
      Matrix.mulVec_sub]; ring
  rw [herr_eq, hessianMat_lewisWeightBarrier A b c_scale hp hA hrows hx,
    lbe_smul_inv (posDef_hessianMat_lewisPotential A b hp hA hrows hx) hc, Matrix.mulVec_neg,
    Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_neg, neg_dotProduct, neg_neg,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel_left₀ hc.ne']
  have hs1 := Matrix.dotProduct_mulVec_le_of_loewner ((posDef_lbeGram Ax hAx hub_pos).inv_le_inv
    (hessianMat_lewisPotential_loewner_sandwich A b hp hA hrows hx).1) v
  have hquad_Q : v ⬝ᵥ ((lbeGram Ax u_bar)⁻¹ *ᵥ v) = d ⬝ᵥ (lbeProj Ax u_bar *ᵥ d) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      dotProduct_comm]
    simp only [v, lbeProj, s, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  have hd_le : d ⬝ᵥ d ≤ 4 * δ ^ 2 * (n : ℝ) := by
    calc d ⬝ᵥ d = ∑ i : Fin m, d i * d i := rfl
      _ ≤ ∑ i : Fin m, 4 * δ ^ 2 * u_bar i := Finset.sum_le_sum fun i _ ↦ by
          have habs := (lbe_approxMul_pos_and_abs hδ0 hδ (hub_pos i) (hu i)).2.2
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2; rw [sq_abs] at hsq
          dsimp only [d, s]; rw [div_mul_div_comm, Real.mul_self_sqrt (hub_pos i).le,
            div_le_iff₀ (hub_pos i)]; nlinarith
      _ = 4 * δ ^ 2 * (n : ℝ) := by rw [← Finset.mul_sum, sum_lpLewisWeight hAx hAx_rows hp0]
  have hs2 : d ⬝ᵥ (lbeProj Ax u_bar *ᵥ d) ≤ d ⬝ᵥ d := by
    simpa only [Matrix.one_mulVec] using
      Matrix.dotProduct_mulVec_le_of_loewner (lbeProj_le_one Ax hAx hub_pos) d
  nlinarith

/-- Symmetry and $O(p)$ Loewner sandwich for `approxLewisBarrierHessLog` under multiplicative
`(1 ± δ)` Lewis-weight approximation (`4 ≤ p`, `0 ≤ δ ≤ 1 / 2`). -/
theorem approxLewisBarrierHessLog_loewner_sandwich {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {p c_scale δ : ℝ} (hp : 4 ≤ p) (hc : 0 < c_scale) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 2) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i})
    {u_hat : Fin m → ℝ}
    (hu : ∀ i, ApproxMul δ (u_hat i) (lpLewisWeight (polytopeSlackMatrix A b x) p i)) :
    let ψ := lewisWeightBarrier A b p c_scale
    let H_log := approxLewisBarrierHessLog A b p c_scale (2 * δ) x u_hat
    H_log.IsSymm ∧ hessianMat ψ x ≤ H_log ∧ H_log ≤ (4 * (p + 3)) • hessianMat ψ x := by
  dsimp only
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  let Ax := polytopeSlackMatrix A b x; let u_bar := lpLewisWeight Ax p
  have hub_pos := lpLewisWeight_pos (injective_mulVec_polytopeSlackMatrix hA hx)
    (row_ne_zero_polytopeSlackMatrix hrows hx) hp0
  have hsand := hessianMat_lewisPotential_loewner_sandwich A b hp2 hA hrows hx; dsimp only at hsand
  rw [approxLewisBarrierHessLog_def, hessianMat_lewisWeightBarrier A b c_scale hp2 hA hrows hx]
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_smul, ← lbeGram, lbeGram_transpose], ?_, ?_⟩
  · have hlo_w : lbeGram Ax u_bar ≤ (1 + 2 * δ) • lbeGram Ax u_hat := by
      rw [lbe_smul_lbeGram]; refine lbeGram_le_of_le Ax fun i ↦ ?_
      have := (lbe_approxMul_pos_and_abs hδ0 hδ (hub_pos i) (hu i)).1
      have := (approxMul_iff.mp (hu i)).2; nlinarith
    exact ((smul_le_smul_of_nonneg_left hsand.2 hc.le).trans (smul_le_smul_of_nonneg_left
      (smul_le_smul_of_nonneg_left hlo_w (by linarith)) hc.le)).trans_eq
      (by rw [smul_smul, smul_smul]; rfl)
  · have hhi_w : (1 + 2 * δ) • lbeGram Ax u_hat ≤ (4 : ℝ) • lbeGram Ax u_bar := by
      rw [lbe_smul_lbeGram, lbe_smul_lbeGram]; refine lbeGram_le_of_le Ax fun i ↦ ?_
      have := lbe_approxMul_pos_and_abs hδ0 hδ (hub_pos i) (hu i); nlinarith
    exact (by rw [smul_smul] : (c_scale * (p + 3) * (1 + 2 * δ)) • lbeGram Ax u_hat =
      (c_scale * (p + 3)) • ((1 + 2 * δ) • lbeGram Ax u_hat)).trans_le
      (((smul_le_smul_of_nonneg_left hhi_w (by positivity)).trans (smul_le_smul_of_nonneg_left
        (smul_le_smul_of_nonneg_left hsand.1 (by norm_num)) (by positivity))).trans_eq
        (by rw [smul_smul, smul_smul]; congr 1; ring))

/-- Symmetry and `(1 ± ε)` Loewner sandwich for `approxLewisBarrierHessHigh` under multiplicative
`(1 ± δ)` Lewis-weight approximation with `δ ≤ min ε (1 / 2) / (1000 * (m + 1) * p ^ 2)`. -/
theorem approxLewisBarrierHessHigh_loewner_sandwich {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {p c_scale ε δ : ℝ} (hp : 4 ≤ p) (hc : 0 < c_scale) (hε : 0 < ε)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ min ε (1 / 2) / (1000 * ((m : ℝ) + 1) * p ^ 2))
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i})
    {u_hat : Fin m → ℝ}
    (hu : ∀ i, ApproxMul δ (u_hat i) (lpLewisWeight (polytopeSlackMatrix A b x) p i)) :
    let ψ := lewisWeightBarrier A b p c_scale
    let H_high := approxLewisBarrierHessHigh A b p c_scale x u_hat
    H_high.IsSymm ∧ (1 - ε) • hessianMat ψ x ≤ H_high ∧ H_high ≤ (1 + ε) • hessianMat ψ x := by
  dsimp only
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  let α := 2 / (p - 2); have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp2)
  have hα_le1 : α ≤ 1 := (div_le_one (sub_pos.mpr hp2)).mpr (by linarith)
  have hdenom_pos : 0 < 1000 * ((m : ℝ) + 1) * p ^ 2 := by positivity
  have hδ_half : δ ≤ 1 / 2 := by
    have h1 := min_le_right ε (1 / 2 : ℝ)
    have h2 : (1 : ℝ) ≤ 1000 * ((m : ℝ) + 1) * p ^ 2 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
    exact hδ.trans ((div_le_iff₀ hdenom_pos).mpr (by nlinarith))
  let Ax := polytopeSlackMatrix A b x; let u_bar := lpLewisWeight Ax p
  have hAx := injective_mulVec_polytopeSlackMatrix hA hx
  have hAx_rows := row_ne_zero_polytopeSlackMatrix hrows hx
  have hu_lw := isLpLewisWeight_lpLewisWeight hAx hAx_rows hp0
  have hub_pos := hu_lw.pos
  have hu_hat_pos : ∀ i, 0 < u_hat i := fun i ↦
    (lbe_approxMul_pos_and_abs hδ0 hδ_half (hub_pos i) (hu i)).1
  let w_bar : Fin m → ℝ := fun i ↦ u_bar i ^ (1 - 2 / p)
  let w_hat : Fin m → ℝ := fun i ↦ u_hat i ^ (1 - 2 / p)
  let P_bar := lbeProj Ax w_bar; let P_hat := lbeProj Ax w_hat
  let W_bar := Matrix.diagonal u_bar; let W_hat := Matrix.diagonal u_hat
  let Q_bar := W_bar⁻¹ * (P_bar ⊙ P_bar) * W_bar⁻¹ + α • W_bar⁻¹
  let Q_hat := W_hat⁻¹ * (P_hat ⊙ P_hat) * W_hat⁻¹ + α • W_hat⁻¹
  obtain ⟨hQ_bar_pd, hQ_bar_inv, _⟩ := lbe_hessCore_inv_eq Ax (p := p) hα hub_pos
  obtain ⟨hQ_hat_pd, hQ_hat_inv, _⟩ := lbe_hessCore_inv_eq Ax (p := p) hα hu_hat_pos
  have hsymm_high : (approxLewisBarrierHessHigh A b p c_scale x u_hat).IsSymm := by
    rw [approxLewisBarrierHessHigh_def]; dsimp only
    change (c_scale • (Axᵀ * ((2 * (1 + α) ^ 2) •
      (W_hat * (P_hat ⊙ P_hat + α • W_hat)⁻¹ * W_hat) - (1 + 2 * α) • W_hat) * Ax)).IsSymm
    rw [hQ_hat_inv]
    have hQ_inv_tr : (Q_hat⁻¹)ᵀ = Q_hat⁻¹ := by
      rw [Matrix.transpose_nonsing_inv]
      exact congrArg Inv.inv (Matrix.isHermitian_iff_isSymm.mp hQ_hat_pd.isHermitian).eq
    change (c_scale • (Axᵀ * ((2 * (1 + α) ^ 2) • Q_hat⁻¹ - (1 + 2 * α) • W_hat) * Ax)).IsSymm
    rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_smul, hQ_inv_tr, Matrix.diagonal_transpose, Matrix.mul_assoc]
  let η₁ : ℝ := 50 * ((m : ℝ) + 1) * p * δ
  have hη₁_0 : 0 ≤ η₁ := by positivity
  have hη₁_le : η₁ ≤ min ε (1 / 2) / (20 * p) := by
    refine (mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 50 * ((m : ℝ) + 1) * p)).trans_eq ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1, hp0.ne']; norm_num
  have hη₁_half : η₁ ≤ 1 / 2 :=
    hη₁_le.trans ((div_le_iff₀ (by positivity)).mpr (by linarith [min_le_right ε (1 / 2 : ℝ)]))
  have hαW_le_Q : α • W_bar⁻¹ ≤ Q_bar := by
    rw [Matrix.le_iff,
      show Q_bar - α • W_bar⁻¹ = W_bar⁻¹ * (P_bar ⊙ P_bar) * W_bar⁻¹ by simp [Q_bar]]
    have hWinv := lbe_diagonal_inv fun i ↦ (hub_pos i).ne'
    have hP := lbeProj_posSemidef Ax fun i ↦ Real.rpow_nonneg (hub_pos i).le (1 - 2 / p)
    have hc := (hP.hadamard hP).conjTranspose_mul_mul_same W_bar⁻¹
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hWinv,
      Matrix.diagonal_transpose, ← hWinv] at hc
  have hone_le_Qbar : (1 : Matrix (Fin m) (Fin m) ℝ) ≤ α⁻¹ • Q_bar := by
    have h1_le_Winv : (1 : Matrix (Fin m) (Fin m) ℝ) ≤ W_bar⁻¹ := by
      rw [lbe_diagonal_inv fun i ↦ (hub_pos i).ne', ← Matrix.diagonal_one]
      exact lbe_diagonal_le_diagonal fun i ↦
        (one_le_inv₀ (hub_pos i)).mpr (lpLewisWeight_le_one hAx hAx_rows hp0 i)
    exact h1_le_Winv.trans (by simpa only [inv_smul_smul₀ hα.ne'] using
      smul_le_smul_of_nonneg_left hαW_le_Q (inv_nonneg.mpr hα.le))
  have hQ_sand : (1 - η₁) • Q_bar ≤ Q_hat ∧ Q_hat ≤ (1 + η₁) • Q_bar := by
    let E_S := W_hat⁻¹ * (P_hat ⊙ P_hat) * W_hat⁻¹ - W_bar⁻¹ * (P_bar ⊙ P_bar) * W_bar⁻¹
    have hS_diff := lbe_hessHigh_S_entry_diff Ax hp hδ0 hδ_half hAx hAx_rows hu
    have hS_symm : ∀ (W : Matrix (Fin m) (Fin m) ℝ) (w : Fin m → ℝ), Wᵀ = W →
        (W * (lbeProj Ax w ⊙ lbeProj Ax w) * W).IsSymm := fun W w hW ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hW,
        Matrix.transpose_hadamard, (lbeProj_isSymm Ax w).eq, Matrix.mul_assoc]
    have hES_symm : E_S.IsSymm :=
      (hS_symm W_hat⁻¹ w_hat (by rw [lbe_diagonal_inv fun i ↦ (hu_hat_pos i).ne',
        Matrix.diagonal_transpose])).sub
        (hS_symm W_bar⁻¹ w_bar (by rw [lbe_diagonal_inv fun i ↦ (hub_pos i).ne',
          Matrix.diagonal_transpose]))
    have hES_bound : ∀ {M : Matrix (Fin m) (Fin m) ℝ}, M.IsSymm →
        (∀ i j, |M i j| ≤ 48 * δ) → M ≤ (48 * δ * (m : ℝ) * p) • Q_bar := fun hM hm ↦ by
      have h1 := (lbe_symm_le_smul_one_of_abs_le hM (by positivity) hm).trans
        (smul_le_smul_of_nonneg_left hone_le_Qbar (by positivity))
      rw [smul_smul] at h1
      exact h1.trans (lbe_smul_le_smul hQ_bar_pd.posSemidef
        (mul_le_mul_of_nonneg_left (by dsimp only [α]; rw [inv_div]; linarith) (by positivity)))
    have hES_hi := hES_bound hES_symm hS_diff
    have hES_lo := hES_bound hES_symm.neg fun i j ↦ by
      rw [Matrix.neg_apply, abs_neg]; exact hS_diff i j
    have hWinv_diff : α • (W_hat⁻¹ - W_bar⁻¹) ≤ (2 * δ) • Q_bar ∧
        α • (W_bar⁻¹ - W_hat⁻¹) ≤ (2 * δ) • Q_bar := by
      have hWinv_eb : ∀ i, |(u_hat i)⁻¹ - (u_bar i)⁻¹| ≤ 2 * δ * (u_bar i)⁻¹ := fun i ↦ by
        have hk := approxMul_iff.mp (hu i)
        have hinv1 : (u_hat i)⁻¹ ≤ (1 + δ) * (u_bar i)⁻¹ := by
          have h1p : 0 < 1 + δ := by linarith
          calc (u_hat i)⁻¹ = (1 + δ) * ((1 + δ)⁻¹ * (u_hat i)⁻¹) := by
                rw [← mul_assoc, mul_inv_cancel₀ h1p.ne', one_mul]
            _ ≤ (1 + δ) * (u_bar i)⁻¹ := mul_le_mul_of_nonneg_left
                (by rw [← mul_inv]; exact inv_anti₀ (hub_pos i) hk.2) h1p.le
        have hinv2 : (1 - δ) * (u_bar i)⁻¹ ≤ (u_hat i)⁻¹ := by
          have h1m : 0 < 1 - δ := by linarith
          calc (1 - δ) * (u_bar i)⁻¹ ≤ (1 - δ) * ((1 - δ)⁻¹ * (u_hat i)⁻¹) :=
                mul_le_mul_of_nonneg_left
                  (by rw [← mul_inv]; exact inv_anti₀ (mul_pos h1m (hu_hat_pos i)) hk.1) h1m.le
            _ = (u_hat i)⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ h1m.ne', one_mul]
        have hnn : 0 ≤ δ * (u_bar i)⁻¹ := mul_nonneg hδ0 (inv_nonneg.mpr (hub_pos i).le)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hdiag_le : ∀ s : ℝ, |s| = 1 →
          α • (s • (W_hat⁻¹ - W_bar⁻¹)) ≤ (2 * δ) • Q_bar := fun s hs ↦ by
        have hle := lbe_diagonal_le_diagonal fun i ↦ by
          have h_eb := abs_le.mp (hWinv_eb i)
          have hprod : s * ((u_hat i)⁻¹ - (u_bar i)⁻¹) ≤ 2 * δ * (u_bar i)⁻¹ := by
            rcases (abs_eq zero_le_one).mp hs with rfl | rfl <;> linarith
          exact mul_le_mul_of_nonneg_left hprod hα.le
        refine (lbe_le_of_sub_eq hle ?_).trans
          (smul_le_smul_of_nonneg_left hαW_le_Q (by positivity))
        rw [lbe_diagonal_inv fun i ↦ (hu_hat_pos i).ne', lbe_diagonal_inv fun i ↦ (hub_pos i).ne']
        ext i j; by_cases hij : i = j <;> simp [hij]; ring
      exact ⟨by simpa using hdiag_le 1 (by norm_num),
        by simpa [neg_sub] using hdiag_le (-1) (by norm_num)⟩
    have hη_mono := lbe_smul_le_smul hQ_bar_pd.posSemidef
      (show 48 * δ * (m : ℝ) * p + 2 * δ ≤ η₁ by
        dsimp only [η₁]; have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith)
    have hlo := (add_le_add hES_lo hWinv_diff.2).trans ((add_smul _ _ _).symm.trans_le hη_mono)
    have hhi := (add_le_add hES_hi hWinv_diff.1).trans ((add_smul _ _ _).symm.trans_le hη_mono)
    exact ⟨lbe_le_of_sub_eq hlo (by ext i j; simp [Q_hat, Q_bar, E_S]; ring),
      lbe_le_of_sub_eq hhi (by ext i j; simp [Q_hat, Q_bar, E_S]; ring)⟩
  have hQ_inv_sand :=
    lbe_posDef_inv_sandwich hQ_bar_pd hQ_hat_pd hη₁_0 hη₁_half hQ_sand.1 hQ_sand.2
  let M_bar := (2 * (1 + α) ^ 2) • Q_bar⁻¹ - (1 + 2 * α) • W_bar
  let M_hat := (2 * (1 + α) ^ 2) • Q_hat⁻¹ - (1 + 2 * α) • W_hat
  have hW_le_M : W_bar ≤ M_bar := by
    dsimp only [M_bar]; rw [← hQ_bar_inv]; exact lbe_le_hessianCore hp2 hAx hAx_rows
  have hM_psd : M_bar.PosSemidef := by
    have h1 := (Matrix.PosDef.diagonal hub_pos).posSemidef
    rw [Matrix.le_iff] at hW_le_M
    have hsum := h1.add hW_le_M
    rwa [show W_bar = Matrix.diagonal u_bar from rfl, add_sub_cancel] at hsum
  have hQinv_le_4M : (2 * (1 + α) ^ 2) • Q_bar⁻¹ ≤ (4 : ℝ) • M_bar := by
    have h3 := (lbe_smul_le_smul (Matrix.PosDef.diagonal hub_pos).posSemidef
      (by linarith : 1 + 2 * α ≤ 3)).trans (smul_le_smul_of_nonneg_left hW_le_M (by norm_num))
    exact lbe_le_of_sub_eq h3 (by ext i j; simp [M_bar]; ring)
  have hW_diff : (1 + 2 * α) • (W_hat - W_bar) ≤ (6 * δ) • M_bar ∧
      (1 + 2 * α) • (W_bar - W_hat) ≤ (6 * δ) • M_bar := by
    have hdiag : ∀ s : ℝ, |s| = 1 → (1 + 2 * α) • (s • (W_hat - W_bar)) ≤ (6 * δ) • W_bar :=
      fun s hs ↦ by
        have h_le_diag : Matrix.diagonal (fun i ↦ (1 + 2 * α) * (s * (u_hat i - u_bar i))) ≤
            Matrix.diagonal (fun i ↦ 6 * δ * u_bar i) := lbe_diagonal_le_diagonal fun i ↦ by
          have habs := abs_le.mp (lbe_approxMul_pos_and_abs hδ0 hδ_half (hub_pos i) (hu i)).2.2
          have hprod : s * (u_hat i - u_bar i) ≤ 2 * δ * u_bar i := by
            rcases (abs_eq zero_le_one).mp hs with rfl | rfl <;> linarith
          nlinarith [hub_pos i]
        refine lbe_le_of_sub_eq h_le_diag ?_
        ext i j; simp only [W_bar, W_hat, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> ring
    have h1 : (1 + 2 * α) • (W_hat - W_bar) ≤ (6 * δ) • W_bar := by
      simpa using hdiag 1 (by norm_num)
    have h2 : (1 + 2 * α) • (W_bar - W_hat) ≤ (6 * δ) • W_bar := by
      simpa [neg_sub] using hdiag (-1) (by norm_num)
    exact ⟨h1.trans (smul_le_smul_of_nonneg_left hW_le_M (by positivity)),
      h2.trans (smul_le_smul_of_nonneg_left hW_le_M (by positivity))⟩
  have herr_le_ε : 8 * η₁ + 6 * δ ≤ ε := by
    have hmin := min_le_left ε (1 / 2 : ℝ)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpm : δ ≤ ((m : ℝ) + 1) * p * δ := by
      have h1 : 1 ≤ ((m : ℝ) + 1) * p := by nlinarith
      nlinarith
    have hpp : ((m : ℝ) + 1) * p * δ ≤ ((m : ℝ) + 1) * p ^ 2 * δ := by
      have h0 : 0 ≤ ((m : ℝ) + 1) * δ := by positivity
      nlinarith
    have h2 : 1000 * ((m : ℝ) + 1) * p ^ 2 * δ ≤ min ε (1 / 2) := by
      rw [mul_comm]; exact (le_div_iff₀ hdenom_pos).mp hδ
    dsimp only [η₁]; linarith
  have hM_sand : (1 - ε) • M_bar ≤ M_hat ∧ M_hat ≤ (1 + ε) • M_bar := by
    have hQ_bound : ∀ {D : Matrix (Fin m) (Fin m) ℝ}, D ≤ (2 * η₁) • Q_bar⁻¹ →
        (2 * (1 + α) ^ 2) • D ≤ (8 * η₁) • M_bar := fun hD ↦
      ((smul_le_smul_of_nonneg_left hD (by positivity)).trans_eq (smul_comm _ _ _)).trans
        ((smul_le_smul_of_nonneg_left hQinv_le_4M (by positivity)).trans_eq
          (by rw [smul_smul]; congr 1; ring))
    have hQ_hi : (2 * (1 + α) ^ 2) • (Q_hat⁻¹ - Q_bar⁻¹) ≤ (8 * η₁) • M_bar :=
      hQ_bound (lbe_le_of_sub_eq hQ_inv_sand.2 (by ext i j; simp; ring))
    have hQ_lo : (2 * (1 + α) ^ 2) • (Q_bar⁻¹ - Q_hat⁻¹) ≤ (8 * η₁) • M_bar :=
      hQ_bound (lbe_le_of_sub_eq hQ_inv_sand.1 (by ext i j; simp; ring))
    have hε_mono := lbe_smul_le_smul hM_psd herr_le_ε
    have hlo_comb := (add_le_add hQ_lo hW_diff.1).trans ((add_smul _ _ _).symm.trans_le hε_mono)
    have hhi_comb := (add_le_add hQ_hi hW_diff.2).trans ((add_smul _ _ _).symm.trans_le hε_mono)
    exact ⟨lbe_le_of_sub_eq hlo_comb (by ext i j; simp [M_hat, M_bar]; ring),
      lbe_le_of_sub_eq hhi_comb (by ext i j; simp [M_hat, M_bar]; ring)⟩
  have hH_bar_eq : hessianMat (lewisWeightBarrier A b p c_scale) x =
      c_scale • (Axᵀ * M_bar * Ax) := by
    rw [hessianMat_lewisWeightBarrier A b c_scale hp2 hA hrows hx,
      hessianMat_lewisPotential A b hp2 hA hrows hx, approxLewisBarrierHessHigh_def, one_smul]
    dsimp only; change c_scale • (Axᵀ * ((2 * (1 + α) ^ 2) •
      (W_bar * (P_bar ⊙ P_bar + α • W_bar)⁻¹ * W_bar) - (1 + 2 * α) • W_bar) * Ax) = _
    rw [hQ_bar_inv]
  have hH_hat_eq : approxLewisBarrierHessHigh A b p c_scale x u_hat =
      c_scale • (Axᵀ * M_hat * Ax) := by
    rw [approxLewisBarrierHessHigh_def]; dsimp only
    change c_scale • (Axᵀ * ((2 * (1 + α) ^ 2) •
      (W_hat * (P_hat ⊙ P_hat + α • W_hat)⁻¹ * W_hat) - (1 + 2 * α) • W_hat) * Ax) = _
    rw [hQ_hat_inv]
  refine ⟨hsymm_high, ?_, ?_⟩
  · rw [hH_bar_eq, hH_hat_eq, smul_comm (1 - ε) c_scale]
    refine smul_le_smul_of_nonneg_left ?_ hc.le
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using
      Matrix.transpose_mul_mul_le_of_le hM_sand.1 Ax
  · rw [hH_bar_eq, hH_hat_eq, smul_comm (1 + ε) c_scale]
    refine smul_le_smul_of_nonneg_left ?_ hc.le
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using
      Matrix.transpose_mul_mul_le_of_le hM_sand.2 Ax

end EstimatorPerturbation

end Optimization
