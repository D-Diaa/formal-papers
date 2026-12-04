module

public import PaperLib.Optimization.SelfConcordant.Defs
public import PaperLib.Optimization.SelfConcordant.LewisPotential
public import PaperLib.Optimization.SelfConcordant.LewisWeights
public import PaperLib.Optimization.SelfConcordant.PolytopeBarrier
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.LogDet
import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Optimization.SelfConcordant.MatrixBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# $\ell_p$ Lewis-Weight Potential: Loewner Sandwich, Barrier Properties, and Base Cases

For the concrete $\ell_p$ Lewis-weight potential $\phi_p$ and rescaled barrier $\psi = c \phi_p$
defined in `PaperLib.Optimization.SelfConcordant.LewisPotential`, this module establishes under
standard Lean axioms:

1. **Barrier scaling derivatives and Hessian Loewner sandwich (`2 < p`)**:
   $\nabla (c \phi_p)(x) = c \nabla \phi_p(x)$, $\nabla^2 (c \phi_p)(x) = c \nabla^2 \phi_p(x)$,
   and $A_x^\top \mathrm{diag}(u(A_x, p)) A_x \preceq \nabla^2 \phi_p(x) \preceq (p + 3) A_x^\top
   \mathrm{diag}(u(A_x, p)) A_x$.
2. **Self-concordant barrier prerequisites (`2 < p`)**: positive definiteness of $\nabla^2 \phi_p$,
   convexity on the open polyhedron $P$, the dimension Newton-decrement bound $\nabla \phi_p(x)^\top
   \nabla^2 \phi_p(x)^{-1} \nabla \phi_p(x) \le n$, boundary blow-up along $\partial P$, and the
   scaling bridge from a third-derivative constant $M > 0$ to an $((M^2 / 4) n)$-self-concordant
   barrier.
3. **One-dimensional interval base case and zero-row sharpness**: unconditional third-derivative
   factor $3 + 9 p$ and self-concordant barrier on $(-1, 1)$ for all $p \ge 4$, together with a
   $3 \times 1$ zero-row counterexample demonstrating necessity of the nonzero-row hypothesis.

## Main declarations

* `Optimization.gradient_lewisWeightBarrier`, `Optimization.hessianMat_lewisWeightBarrier`.
* `Optimization.hessianMat_lewisPotential_loewner_sandwich`,
  `Optimization.posDef_hessianMat_lewisPotential`, `Optimization.convexOn_lewisPotential`,
  `Optimization.newtonDecrement_sq_lewisPotential_le`,
  `Optimization.tendsto_frontier_lewisPotential`,
  `Optimization.isSelfConcordantBarrierOn_lewisWeightBarrier_of_thirdDeriv_bound`.
* `Optimization.lewisPotential_thirdDeriv_bound_finOne_interval`,
  `Optimization.isSelfConcordantBarrierOn_lewisWeightBarrier_finOne_interval`,
  `Optimization.gradient_lewisPotential_ne_of_zero_row`.
-/

public section

open Filter InnerProductSpace Set Topology
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Optimization

/-! ### Private Matrix, Projection, and Open-Polyhedron Helpers -/

section PrivateHelpers

private def lbbGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Aᵀ * Matrix.diagonal w * A

private lemma lbbGram_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (j k : Fin n) : lbbGram A w j k = ∑ i, w i * A i j * A i k := by
  simp only [lbbGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma lbbGram_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    (lbbGram A w)ᵀ = lbbGram A w := by simp [lbbGram, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma lbbGram_eq_sum_vecMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    lbbGram A w = ∑ i, w i • Matrix.vecMulVec (A i) (A i) := by
  ext j k; simp only [lbbGram_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_lbbGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (lbbGram A w).PosSemidef := by
  simpa only [lbbGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same A

private lemma posDef_lbbGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) : (lbbGram A w).PosDef := by
  simpa only [lbbGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same hA

private lemma lbbGram_le_of_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w₁ w₂ : Fin m → ℝ}
    (hle : ∀ i, w₁ i ≤ w₂ i) : lbbGram A w₁ ≤ lbbGram A w₂ := by
  rw [Matrix.le_iff, show lbbGram A w₂ - lbbGram A w₁ = lbbGram A (w₂ - w₁) by
    ext j k; simp only [Matrix.sub_apply, lbbGram_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact posSemidef_lbbGram A fun i ↦ sub_nonneg.mpr (hle i)

private lemma lbb_le_of_sub_eq {k : ℕ} {A B C D : Matrix (Fin k) (Fin k) ℝ} (h : A ≤ B)
    (heq : D - C = B - A) : C ≤ D := by rw [Matrix.le_iff] at h ⊢; rwa [heq]

private lemma lbb_smul_le_smul {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosSemidef)
    {a b : ℝ} (hab : a ≤ b) : a • M ≤ b • M := by
  rw [Matrix.le_iff, ← sub_smul]; exact hM.smul (sub_nonneg.mpr hab)

private lemma lbb_smul_inv {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) {s : ℝ}
    (hs : 0 < s) : (s • G)⁻¹ = s⁻¹ • G⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hs.ne', one_smul]
  exact Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG.det_pos.ne')

private lemma lbb_diagonal_inv {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  simp [hd, Matrix.diagonal_one]

private lemma lbb_diag_conj_inv {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) {s : ℝ}
    (hs : 0 < s) :
    Matrix.diagonal u * (s • Matrix.diagonal u)⁻¹ * Matrix.diagonal u =
      s⁻¹ • Matrix.diagonal u := by
  rw [lbb_smul_inv (Matrix.PosDef.diagonal hu) hs, Matrix.mul_smul, Matrix.smul_mul,
    lbb_diagonal_inv fun i ↦ (hu i).ne']
  congr 1; ext i j; by_cases hij : i = j <;> simp [hij, (hu _).ne']

private lemma lbb_slackGram_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) :
    lbbGram (polytopeSlackMatrix A b x) w =
      lbbGram A (fun i ↦ w i * (((A *ᵥ x.ofLp) i - b i) ^ 2)⁻¹) := by
  ext j k; simp only [lbbGram_apply, polytopeSlackMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sq, mul_inv]; ring

private noncomputable def lbbProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A * (lbbGram A w)⁻¹ * Aᵀ *
    Matrix.diagonal (fun i ↦ Real.sqrt (w i))

private lemma lbbProj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (i j : Fin m) :
    lbbProj A w i j = Real.sqrt (w i) * Real.sqrt (w j) * (A i ⬝ᵥ ((lbbGram A w)⁻¹ *ᵥ A j)) := by
  have hmid : (A * (lbbGram A w)⁻¹ * Aᵀ) i j = A i ⬝ᵥ ((lbbGram A w)⁻¹ *ᵥ A j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show lbbProj A w = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * (A * (lbbGram A w)⁻¹ * Aᵀ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (w i)) by simp only [lbbProj, Matrix.mul_assoc],
    show ∀ (d : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
      (Matrix.diagonal d * M * Matrix.diagonal d) i j = d i * M i j * d j by
      intro d M; simp [Matrix.mul_apply, Matrix.diagonal_apply], hmid]; ring

private lemma lbbProj_isSymm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    (lbbProj A w).IsSymm := by
  simp [Matrix.IsSymm, lbbProj, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    lbbGram_transpose, Matrix.mul_assoc]

private lemma lbbProj_posSemidef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (lbbProj A w).PosSemidef := by
  let C : Matrix (Fin n) (Fin m) ℝ := Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i))
  exact (show lbbProj A w = Cᴴ * (lbbGram A w)⁻¹ * C by
    simp [lbbProj, C, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc]) ▸ (posSemidef_lbbGram A hw).inv.conjTranspose_mul_mul_same C

private lemma lbbProj_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    lbbProj A w * lbbProj A w = lbbProj A w := by
  have hinv : (lbbGram A w)⁻¹ * lbbGram A w = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_lbbGram A hA hw).det_pos.ne')
  have hsqrt : Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (w i)) = Matrix.diagonal w := by
    ext i j; by_cases hij : i = j <;> simp [hij, Real.mul_self_sqrt (hw _).le]
  calc lbbProj A w * lbbProj A w
      = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A * ((lbbGram A w)⁻¹ * (Aᵀ *
          (Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
            Matrix.diagonal (fun i ↦ Real.sqrt (w i))) * A)) *
          (lbbGram A w)⁻¹ * Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) := by
        simp only [lbbProj, Matrix.mul_assoc]
    _ = lbbProj A w := by rw [hsqrt, ← lbbGram, hinv, Matrix.mul_one]; rfl

private lemma lbbProj_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) : lbbProj A w ≤ 1 := by
  rw [Matrix.le_iff]; let Q := (1 : Matrix (Fin m) (Fin m) ℝ) - lbbProj A w
  have hQ_sq : Qᴴ * Q = Q := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      (lbbProj_isSymm A w).eq]
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      lbbProj_mul_self A hA hw]; abel
  exact show Q.PosSemidef from hQ_sq ▸ Matrix.posSemidef_conjTranspose_mul_self Q

private lemma lbbProj_hadamard_le_diag {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) :
    lbbProj A w ⊙ lbbProj A w ≤ Matrix.diagonal (lbbProj A w).diag := by
  simpa only [one_smul] using
    (lbbProj_posSemidef A (fun i ↦ (hw i).le)).hadamard_le_smul_diagonal_diag (M := 1)
      (by simpa only [one_smul] using lbbProj_le_one A hA hw)

private lemma lbb_hessCore_posDef {m n : ℕ} (Ax : Matrix (Fin m) (Fin n) ℝ) {p α : ℝ} (hα : 0 < α)
    {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) :
    (lbbProj Ax (fun i ↦ u i ^ (1 - 2 / p)) ⊙ lbbProj Ax (fun i ↦ u i ^ (1 - 2 / p)) +
      α • Matrix.diagonal u).PosDef := by
  have hw_nn : ∀ i, 0 ≤ u i ^ (1 - 2 / p) := fun i ↦ Real.rpow_nonneg (hu i).le _
  rw [add_comm]; exact ((Matrix.PosDef.diagonal hu).smul hα).add_posSemidef
    ((lbbProj_posSemidef Ax hw_nn).hadamard (lbbProj_posSemidef Ax hw_nn))

private noncomputable def lbbRowCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (A i))

private lemma lbbRowCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : lbbRowCLM A i x = (A *ᵥ x.ofLp) i := by
  rw [lbbRowCLM, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, WithLp.ofLp_toLp, Matrix.mulVec]

private noncomputable def lbbSlack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ := (A *ᵥ x.ofLp) i - b i

private lemma lbbSlack_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : lbbSlack A b i = fun x ↦ lbbRowCLM A i x - b i :=
  funext fun x ↦ by rw [lbbSlack, lbbRowCLM_apply]

private lemma lbb_isOpen_polytope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} =
      ⋂ i : Fin m, (fun x ↦ lbbSlack A b i x) ⁻¹' Set.Ioi 0 by ext x; simp [lbbSlack, sub_pos]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage
    (by rw [lbbSlack_eq]; exact (lbbRowCLM A i).continuous.sub continuous_const)

private lemma lbb_slack_lw {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i) :
    Function.Injective (polytopeSlackMatrix A b x).mulVec ∧
      (∀ i, polytopeSlackMatrix A b x i ≠ 0) ∧
      IsLpLewisWeight (polytopeSlackMatrix A b x) p
        (lpLewisWeight (polytopeSlackMatrix A b x) p) :=
  let hAx := injective_mulVec_polytopeSlackMatrix hA hx
  let hr := row_ne_zero_polytopeSlackMatrix hrows hx
  ⟨hAx, hr, isLpLewisWeight_lpLewisWeight hAx hr hp0⟩

end PrivateHelpers

/-! ### Barrier Derivatives, Loewner Sandwich, and Self-Concordant Barrier Prerequisites -/

section BarrierBounds

/-- Exact Euclidean gradient of `lewisWeightBarrier A b p c_scale` on
`{x | ∀ i, b i < (A *ᵥ x.ofLp) i}` (`2 < p`): `∇(c ϕ_p)(x) = c • ∇ϕ_p(x)`. -/
theorem gradient_lewisWeightBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {p : ℝ} (c_scale : ℝ) (hp : 2 < p) (hA : Function.Injective A.mulVec)
    (hrows : ∀ i, A i ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    gradient (lewisWeightBarrier A b p c_scale) x =
      c_scale • gradient (lewisPotential A b p) x := by
  have hd_x := ((contDiffOn_lewisPotential A b hp hA hrows).contDiffAt
    ((lbb_isOpen_polytope A b).mem_nhds hx)).differentiableAt (by norm_num)
  rw [lewisWeightBarrier_def]
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  rw [map_smul]; exact (hasGradientAt_iff_hasFDerivAt.mp hd_x.hasGradientAt).const_mul c_scale

/-- Exact standard-basis Hessian matrix of `lewisWeightBarrier A b p c_scale` on
`{x | ∀ i, b i < (A *ᵥ x.ofLp) i}` (`2 < p`): `∇²(c ϕ_p)(x) = c • ∇²ϕ_p(x)`. -/
theorem hessianMat_lewisWeightBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {p : ℝ} (c_scale : ℝ) (hp : 2 < p) (hA : Function.Injective A.mulVec)
    (hrows : ∀ i, A i ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    hessianMat (lewisWeightBarrier A b p c_scale) x =
      c_scale • hessianMat (lewisPotential A b p) x := by
  let ϕ := lewisPotential A b p; have hcd_ϕ := contDiffOn_lewisPotential A b hp hA hrows
  have hev_fd : fderiv ℝ (lewisWeightBarrier A b p c_scale) =ᶠ[𝓝 x]
      fun y ↦ c_scale • fderiv ℝ ϕ y := by
    filter_upwards [(lbb_isOpen_polytope A b).mem_nhds hx] with y hy
    rw [lewisWeightBarrier_def]
    exact (((hcd_ϕ.contDiffAt ((lbb_isOpen_polytope A b).mem_nhds hy)).differentiableAt
      (by norm_num)).hasFDerivAt.const_mul c_scale).fderiv
  have hd_fd : DifferentiableAt ℝ (fderiv ℝ ϕ) x :=
    (((hcd_ϕ.contDiffAt ((lbb_isOpen_polytope A b).mem_nhds hx)).of_le
      (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).fderiv_right
      (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt one_ne_zero
  have hf2 := ((hd_fd.hasFDerivAt.const_smul c_scale).congr_of_eventuallyEq hev_fd).fderiv
  ext i j; simp [hessianMat_apply, hf2, ϕ]

private lemma lbb_le_hessianCore {m n : ℕ} {Ax : Matrix (Fin m) (Fin n) ℝ} {p : ℝ}
    (hp : 2 < p) (hAx : Function.Injective Ax.mulVec) (hrows : ∀ i, Ax i ≠ 0) :
    let α := 2 / (p - 2); let u₀ := lpLewisWeight Ax p
    let P₀ := lbbProj Ax (fun i ↦ u₀ i ^ (1 - 2 / p)); let W₀ := Matrix.diagonal u₀
    W₀ ≤ (2 * (1 + α) ^ 2) • (W₀ * (P₀ ⊙ P₀ + α • W₀)⁻¹ * W₀) - (1 + 2 * α) • W₀ := by
  dsimp only; let α := 2 / (p - 2); have hp0 : 0 < p := by linarith
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp); have h1α : 0 < 1 + α := by linarith
  let u₀ := lpLewisWeight Ax p; let w₀ : Fin m → ℝ := fun i ↦ u₀ i ^ (1 - 2 / p)
  let P₀ := lbbProj Ax w₀; let W₀ := Matrix.diagonal u₀; let B₀ := P₀ ⊙ P₀ + α • W₀
  have hu₀_lw := isLpLewisWeight_lpLewisWeight hAx hrows hp0
  have hw₀_pos : ∀ i, 0 < w₀ i := fun i ↦ Real.rpow_pos_of_pos (hu₀_lw.pos i) _
  have hP₀_diag : Matrix.diagonal P₀.diag = W₀ := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, P₀, W₀, w₀, u₀,
        lbbProj_apply, lbbGram, Real.mul_self_sqrt (hw₀_pos _).le, ← hu₀_lw.eq_apply i,
        ← Real.rpow_add (hu₀_lw.pos i), show 1 - 2 / p + 2 / p = 1 by ring, Real.rpow_one]
    · simp [hij, W₀]
  have hB_le : B₀ ≤ (1 + α) • W₀ := lbb_le_of_sub_eq
    (hP₀_diag ▸ lbbProj_hadamard_le_diag Ax hAx hw₀_pos) (by ext i j; simp [B₀]; ring)
  have hconj := Matrix.transpose_mul_mul_le_of_le
    ((lbb_hessCore_posDef Ax hα hu₀_lw.pos).inv_le_inv hB_le) W₀
  rw [Matrix.diagonal_transpose, lbb_diag_conj_inv hu₀_lw.pos h1α] at hconj
  have h1 := smul_le_smul_of_nonneg_left hconj (by positivity : 0 ≤ 2 * (1 + α) ^ 2)
  rw [smul_smul, show 2 * (1 + α) ^ 2 * (1 + α)⁻¹ = 2 * (1 + α) by
    rw [sq, mul_assoc, mul_inv_cancel_right₀ h1α.ne']] at h1
  exact lbb_le_of_sub_eq h1 (by ext i j; simp [W₀]; ring)

/-- **Hessian Loewner sandwich (`2 < p`)**: on `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`,
`A_xᵀ diag(u_bar) A_x ≤ ∇²ϕ_p(x) ≤ (p + 3) • (A_xᵀ diag(u_bar) A_x)`. -/
theorem hessianMat_lewisPotential_loewner_sandwich {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec)
    (hrows : ∀ i, A i ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    let Ax := polytopeSlackMatrix A b x
    let u_bar := lpLewisWeight Ax p
    Axᵀ * Matrix.diagonal u_bar * Ax ≤ hessianMat (lewisPotential A b p) x ∧
      hessianMat (lewisPotential A b p) x ≤ (p + 3) • (Axᵀ * Matrix.diagonal u_bar * Ax) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨hAx, hAx_rows, hu₀_lw⟩ := lbb_slack_lw hp0 hA hrows hx
  refine ⟨?_, ?_⟩
  · rw [hessianMat_lewisPotential A b hp hA hrows hx, approxLewisBarrierHessHigh_def, one_smul]
    exact Matrix.transpose_mul_mul_le_of_le (lbb_le_hessianCore hp hAx hAx_rows) _
  · let α := 2 / (p - 2); have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp)
    let Ax := polytopeSlackMatrix A b x; let u₀ := lpLewisWeight Ax p
    let w₀ : Fin m → ℝ := fun i ↦ u₀ i ^ (1 - 2 / p)
    let P₀ := lbbProj Ax w₀; let W₀ := Matrix.diagonal u₀; let B₀ := P₀ ⊙ P₀ + α • W₀
    have hαW_le : α • W₀ ≤ B₀ := by
      rw [Matrix.le_iff, show B₀ - α • W₀ = P₀ ⊙ P₀ by simp [B₀]]
      have hw₀_nn : ∀ i, 0 ≤ w₀ i := fun i ↦ Real.rpow_nonneg (hu₀_lw.pos i).le _
      exact (lbbProj_posSemidef Ax hw₀_nn).hadamard (lbbProj_posSemidef Ax hw₀_nn)
    have hconj := Matrix.transpose_mul_mul_le_of_le
      (((Matrix.PosDef.diagonal hu₀_lw.pos).smul hα).inv_le_inv hαW_le) W₀
    rw [Matrix.diagonal_transpose, lbb_diag_conj_inv hu₀_lw.pos hα] at hconj
    have hscalar : 2 * (1 + α) ^ 2 * α⁻¹ - (1 + 2 * α) ≤ p + 3 := by
      have h2α : 2 * α⁻¹ = p - 2 := by dsimp only [α]; rw [inv_div]; field_simp
      rw [show 2 * (1 + α) ^ 2 * α⁻¹ - (1 + 2 * α) = 2 * α⁻¹ + 3 by
        rw [inv_eq_one_div]; field_simp [hα.ne']; ring]; linarith
    have h1 := smul_le_smul_of_nonneg_left hconj (by positivity : 0 ≤ 2 * (1 + α) ^ 2)
    rw [smul_smul] at h1
    have hM_le : (2 * (1 + α) ^ 2) • (W₀ * B₀⁻¹ * W₀) - (1 + 2 * α) • W₀ ≤ (p + 3) • W₀ :=
      (show _ ≤ (2 * (1 + α) ^ 2 * α⁻¹ - (1 + 2 * α)) • W₀ by
        rw [Matrix.le_iff] at h1 ⊢; convert h1 using 1; ext i j; simp; ring).trans
        (lbb_smul_le_smul (Matrix.PosDef.diagonal hu₀_lw.pos).posSemidef hscalar)
    rw [hessianMat_lewisPotential A b hp hA hrows hx, approxLewisBarrierHessHigh_def, one_smul]
    simpa only [Ax, W₀, u₀, α, w₀, P₀, B₀, lbbProj, lbbGram, Matrix.mul_smul,
      Matrix.smul_mul] using Matrix.transpose_mul_mul_le_of_le hM_le Ax

/-- For `2 < p`, `hessianMat (lewisPotential A b p) x` is positive definite at every interior
point `x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}`. -/
theorem posDef_hessianMat_lewisPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    (hessianMat (lewisPotential A b p) x).PosDef := by
  obtain ⟨hAx, _, hu_lw⟩ := lbb_slack_lw (by linarith) hA hrows hx
  have hG_pd := posDef_lbbGram (polytopeSlackMatrix A b x) hAx hu_lw.pos
  have hle := (hessianMat_lewisPotential_loewner_sandwich A b hp hA hrows hx).1
  rw [Matrix.le_iff] at hle; rw [lbbGram] at hG_pd
  simpa only [add_sub_cancel] using hG_pd.add_posSemidef hle

/-- For `2 < p`, `lewisPotential A b p` is convex on `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`. -/
theorem convexOn_lewisPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) :
    ConvexOn ℝ {x | ∀ i, b i < (A *ᵥ x.ofLp) i} (lewisPotential A b p) := by
  have hP_conv : Convex ℝ {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} := by
    intro x hx y hy a c ha hc hac i
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simpa [show c = 1 by linarith] using hy i
    · linarith [mul_lt_mul_of_pos_left (hx i) ha_pos, mul_le_mul_of_nonneg_left (hy i).le hc,
        show a * b i + c * b i = b i by linear_combination b i * hac]
  refine (Convex.strictConvexOn_of_hessian_pos (lbb_isOpen_polytope A b) hP_conv
    ((contDiffOn_lewisPotential A b hp hA hrows).of_le (by norm_num)) ?_).convexOn
  intro z hz v hv; rw [← dotProduct_hessianMat_mulVec]
  simpa only [star_trivial] using (posDef_hessianMat_lewisPotential A b hp hA hrows
    hz).dotProduct_mulVec_pos (fun h0 ↦ hv ((WithLp.ofLp_injective 2) h0))

/-- Squared Newton decrement bound for `lewisPotential A b p`: at every interior point `x ∈ P`,
`∇ϕ_p(x)ᵀ ∇²ϕ_p(x)⁻¹ ∇ϕ_p(x) ≤ n`. -/
theorem newtonDecrement_sq_lewisPotential_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec)
    (hrows : ∀ i, A i ≠ 0) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    (gradient (lewisPotential A b p) x).ofLp ⬝ᵥ
      ((hessianMat (lewisPotential A b p) x)⁻¹ *ᵥ
        (gradient (lewisPotential A b p) x).ofLp) ≤ (n : ℝ) := by
  have hp0 : 0 < p := by linarith
  let Ax := polytopeSlackMatrix A b x; let u₀ := lpLewisWeight Ax p
  obtain ⟨hAx, hAx_rows, hu₀_lw⟩ := lbb_slack_lw hp0 hA hrows hx
  have hu₀_pos := hu₀_lw.pos
  let g := (gradient (lewisPotential A b p) x).ofLp; let s : Fin m → ℝ := fun i ↦ Real.sqrt (u₀ i)
  have hg_eq : g = -((Axᵀ * Matrix.diagonal s) *ᵥ s) := by
    rw [show g = (gradient (lewisPotential A b p) x).ofLp from rfl,
      gradient_lewisPotential A b hp hA hrows hx, WithLp.ofLp_neg, WithLp.ofLp_toLp,
      ← Matrix.mulVec_mulVec]
    congr 2; ext i; rw [Matrix.mulVec_diagonal]; exact (Real.mul_self_sqrt (hu₀_pos i).le).symm
  have hquad_Q : g ⬝ᵥ ((lbbGram Ax u₀)⁻¹ *ᵥ g) = s ⬝ᵥ (lbbProj Ax u₀ *ᵥ s) := by
    rw [hg_eq, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_comm,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.transpose_transpose, dotProduct_comm]
    simp only [lbbProj, s, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  calc g ⬝ᵥ ((hessianMat (lewisPotential A b p) x)⁻¹ *ᵥ g)
      ≤ g ⬝ᵥ ((lbbGram Ax u₀)⁻¹ *ᵥ g) := Matrix.dotProduct_mulVec_le_of_loewner
          ((posDef_lbbGram Ax hAx hu₀_pos).inv_le_inv
            (hessianMat_lewisPotential_loewner_sandwich A b hp hA hrows hx).1) g
    _ = s ⬝ᵥ (lbbProj Ax u₀ *ᵥ s) := hquad_Q
    _ ≤ s ⬝ᵥ s := by simpa only [Matrix.one_mulVec] using
        Matrix.dotProduct_mulVec_le_of_loewner (lbbProj_le_one Ax hAx hu₀_pos) s
    _ = ∑ i, u₀ i := Finset.sum_congr rfl fun i _ ↦ Real.mul_self_sqrt (hu₀_pos i).le
    _ = (n : ℝ) := sum_lpLewisWeight hAx hAx_rows hp0

/-- Frontier blow-up of `lewisPotential A b p`: for `2 < p`, `ϕ_p(x) → +∞` as `x → x₀` within
`{x | ∀ i, b i < (A *ᵥ x.ofLp) i}` at every boundary point `x₀`. -/
theorem tendsto_frontier_lewisPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) :
    ∀ x₀ ∈ frontier {x | ∀ i, b i < (A *ᵥ x.ofLp) i},
      Filter.Tendsto (lewisPotential A b p)
        (nhdsWithin x₀ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) Filter.atTop := by
  let P := {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}
  intro x₀ hx₀; have hp0 : 0 < p := by linarith
  rw [frontier_eq_closure_inter_closure, (lbb_isOpen_polytope A b).isClosed_compl.closure_eq] at hx₀
  have hcont_sl : ∀ i : Fin m, Continuous (lbbSlack A b i) := fun i ↦ by
    rw [lbbSlack_eq]; exact (lbbRowCLM A i).continuous.sub continuous_const
  have hsl_nn : ∀ i : Fin m, 0 ≤ lbbSlack A b i x₀ := fun i ↦
    (closure_minimal (s := P) (fun _ hx ↦ (sub_pos.mpr (hx i)).le)
      (isClosed_Ici.preimage (hcont_sl i))) hx₀.1
  obtain ⟨i₀, hi₀_le⟩ : ∃ i₀ : Fin m, lbbSlack A b i₀ x₀ ≤ 0 := by
    by_contra hno; push Not at hno; exact hx₀.2 fun i ↦ sub_pos.mp (hno i)
  have hi₀_zero : lbbSlack A b i₀ x₀ = 0 := le_antisymm hi₀_le (hsl_nn i₀)
  have htend_i₀ : Filter.Tendsto (fun x ↦ -Real.log (lbbSlack A b i₀ x))
      (nhdsWithin x₀ P) Filter.atTop :=
    Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hi₀_zero ▸ (hcont_sl i₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun _ hx ↦ sub_pos.mpr (hx i₀))))
  let B : ℝ := 1 + ∑ i : Fin m, lbbSlack A b i x₀
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ hsl_nn i))
  let G₀ : Matrix (Fin n) (Fin n) ℝ := (B ^ 2)⁻¹ • lbbGram A (fun _ ↦ 1)
  have hG₀_pd : G₀.PosDef :=
    (posDef_lbbGram A hA fun _ ↦ zero_lt_one).smul (inv_pos.mpr (sq_pos_of_pos hB0))
  let q₀ : ℝ := A i₀ ⬝ᵥ (G₀⁻¹ *ᵥ A i₀)
  have hq₀_pos : 0 < q₀ := by
    simpa only [star_trivial] using hG₀_pd.inv.dotProduct_mulVec_pos (hrows i₀)
  let C_const : ℝ := (1 / 2 : ℝ) * Real.log (G₀.det * (q₀ / 2)) - ((m : ℝ) * (p - 2)) / (2 * p)
  have hev_all : ∀ᶠ x in nhdsWithin x₀ P, ∀ i : Fin m, lbbSlack A b i x < B :=
    eventually_all.mpr fun i ↦ nhdsWithin_le_nhds ((hcont_sl i).continuousAt.tendsto.eventually
      (Iio_mem_nhds (by linarith [Finset.single_le_sum (fun j _ ↦ hsl_nn j) (Finset.mem_univ i)])))
  have hev_i₀ : ∀ᶠ x in nhdsWithin x₀ P, lbbSlack A b i₀ x < B / 2 :=
    nhdsWithin_le_nhds ((hcont_sl i₀).continuousAt.tendsto.eventually
      (Iio_mem_nhds (by rw [hi₀_zero]; positivity)))
  have hev_bound : ∀ᶠ x in nhdsWithin x₀ P,
      -Real.log (lbbSlack A b i₀ x) + C_const ≤ lewisPotential A b p x := by
    filter_upwards [eventually_mem_nhdsWithin, hev_all, hev_i₀] with x hx hx_ub hx_i₀
    let Ax := polytopeSlackMatrix A b x; let u_bar := lpLewisWeight Ax p
    obtain ⟨hAx, hAx_rows, hu_lw⟩ := lbb_slack_lw hp0 hA hrows hx
    let Gw := lbbGram Ax (fun i ↦ u_bar i ^ (1 - 2 / p)); let G1 := lbbGram Ax (fun _ ↦ 1)
    have hGw_pd : Gw.PosDef := posDef_lbbGram Ax hAx fun i ↦ Real.rpow_pos_of_pos (hu_lw.pos i) _
    have htan := Matrix.log_det_le_add_trace_mul_sub hGw_pd
      (posDef_lbbGram Ax hAx fun _ ↦ zero_lt_one)
    rw [Matrix.trace_inv_mul_sub_self hGw_pd.det_pos.ne', Fintype.card_fin] at htan
    have htr_le : (Gw⁻¹ * G1).trace ≤ (2 / p) * (n : ℝ) + (m : ℝ) * (1 - 2 / p) := by
      have htr_eq : (Gw⁻¹ * G1).trace = ∑ i : Fin m, u_bar i ^ (2 / p) := by
        rw [show G1 = ∑ i : Fin m, (1 : ℝ) • Matrix.vecMulVec (Ax i) (Ax i) from
          lbbGram_eq_sum_vecMulVec Ax _, Matrix.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [one_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
        exact (hu_lw.eq_apply i).symm
      rw [htr_eq]
      calc ∑ i : Fin m, u_bar i ^ (2 / p)
          ≤ ∑ i : Fin m, ((2 / p) * u_bar i + (1 - 2 / p)) := Finset.sum_le_sum fun i _ ↦ by
            simpa using Real.geom_mean_le_arith_mean2_weighted (w₁ := 2 / p) (w₂ := 1 - 2 / p)
              (p₁ := u_bar i) (p₂ := 1) (by positivity)
              (sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)) (hu_lw.pos i).le zero_le_one (by ring)
        _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_lpLewisWeight hAx hAx_rows hp0,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpot_ge_G1 : (1 / 2 : ℝ) * Real.log G1.det - ((m : ℝ) * (p - 2)) / (2 * p) ≤
        lewisPotential A b p x := by
      rw [lewisPotential_apply_of_mem A b p hx]; dsimp only
      change _ ≤ (1 / 2 : ℝ) * Real.log Gw.det - ((n : ℝ) * (p - 2)) / (2 * p)
      linarith [show ((n : ℝ) - (m : ℝ)) * (1 - 2 / p) / 2 =
        ((n : ℝ) * (p - 2)) / (2 * p) - ((m : ℝ) * (p - 2)) / (2 * p) by field_simp]
    have hs0_pos : 0 < lbbSlack A b i₀ x := sub_pos.mpr (hx i₀)
    have hinv_s0_pos : 0 < (lbbSlack A b i₀ x ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hs0_pos)
    let c₀ : ℝ := (lbbSlack A b i₀ x ^ 2)⁻¹ - (B ^ 2)⁻¹
    have hc₀_gt : (1 / 2 : ℝ) * (lbbSlack A b i₀ x ^ 2)⁻¹ ≤ c₀ := by
      have hinv4 : (B ^ 2)⁻¹ ≤ (4 * lbbSlack A b i₀ x ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (by nlinarith)
      rw [mul_inv] at hinv4; dsimp only [c₀]; linarith
    have hG1_ge : G₀ + c₀ • Matrix.vecMulVec (A i₀) (A i₀) ≤ G1 := by
      rw [show G1 = _ from lbb_slackGram_eq A b x (fun _ ↦ 1),
        show G₀ + c₀ • Matrix.vecMulVec (A i₀) (A i₀) =
            lbbGram A (fun i ↦ (B ^ 2)⁻¹ + if i = i₀ then c₀ else 0) by
          ext j k; simp only [G₀, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
            lbbGram_apply, smul_eq_mul, Finset.mul_sum, add_mul, ite_mul, zero_mul,
            Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine lbbGram_le_of_le A fun i ↦ ?_; by_cases hi : i = i₀
      · subst hi; simp [c₀, lbbSlack]
      · simp only [hi, ↓reduceIte, add_zero, one_mul]
        exact inv_anti₀ (sq_pos_of_pos (sub_pos.mpr (hx i)))
          (pow_le_pow_left₀ (sub_pos.mpr (hx i)).le (hx_ub i).le 2)
    have hdet_ge : G₀.det * (q₀ / 2) * (lbbSlack A b i₀ x ^ 2)⁻¹ ≤ G1.det := by
      have h1 := Matrix.PosSemidef.det_le_det (hG₀_pd.posSemidef.add
        ((Matrix.posSemidef_vecMulVec_self_star (A i₀)).smul (le_trans (by positivity) hc₀_gt)))
        hG1_ge
      rw [star_trivial, show c₀ • Matrix.vecMulVec (A i₀) (A i₀) =
          Matrix.vecMulVec (c₀ • A i₀) (A i₀) by ext j k; simp,
        Matrix.det_add_vecMulVec hG₀_pd.isUnit, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        at h1
      have hq_ge : q₀ / 2 * (lbbSlack A b i₀ x ^ 2)⁻¹ ≤
          1 + c₀ * (A i₀ ⬝ᵥ (G₀⁻¹ *ᵥ A i₀)) := by
        dsimp only [q₀]; linarith [mul_le_mul_of_nonneg_right hc₀_gt hq₀_pos.le]
      exact ((mul_le_mul_of_nonneg_left hq_ge hG₀_pd.det_pos.le).trans_eq' (by ring)).trans h1
    have hlog := Real.log_le_log (mul_pos (mul_pos hG₀_pd.det_pos (by positivity)) hinv_s0_pos)
      hdet_ge
    rw [Real.log_mul (mul_pos hG₀_pd.det_pos (by positivity)).ne' hinv_s0_pos.ne',
      Real.log_inv, Real.log_pow, Nat.cast_ofNat] at hlog
    dsimp only [C_const]; linarith
  exact Filter.tendsto_atTop_mono' _ hev_bound
    (Filter.tendsto_atTop_add_const_right _ C_const htend_i₀)

/-- **Scaling bridge for `lewisWeightBarrier`**: if `lewisPotential A b p` satisfies a third
directional derivative bound with constant `M > 0` on `P`, then `lewisWeightBarrier A b p (M²/4)`
is an `((M² / 4) * n)`-self-concordant barrier on `P`. -/
theorem isSelfConcordantBarrierOn_lewisWeightBarrier_of_thirdDeriv_bound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {p M : ℝ} (hp : 2 < p) (hM : 0 < M)
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    (hD3 : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i},
      ∀ u : EuclideanSpace ℝ (Fin n),
        |iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![u, u, u]| ≤
          M * (u.ofLp ⬝ᵥ (hessianMat (lewisPotential A b p) x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2)) :
    IsSelfConcordantBarrierOn {x | ∀ i, b i < (A *ᵥ x.ofLp) i}
      (lewisWeightBarrier A b p (M ^ 2 / 4)) ((M ^ 2 / 4) * (n : ℝ)) := by
  let P := {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}
  let c : ℝ := M ^ 2 / 4; have hc : 0 < c := by positivity
  let ϕ := lewisPotential A b p; have hcd_ϕ := contDiffOn_lewisPotential A b hp hA hrows
  rw [isSelfConcordantBarrierOn_iff]
  refine ⟨by positivity, (lewisWeightBarrier_def A b p c).symm ▸ contDiffOn_const.mul hcd_ϕ,
    (lewisWeightBarrier_def A b p c).symm ▸ (convexOn_lewisPotential A b hp hA hrows).smul hc.le,
    fun x hx ↦ (hessianMat_lewisWeightBarrier A b c hp hA hrows hx) ▸
      (posDef_hessianMat_lewisPotential A b hp hA hrows hx).smul hc,
    fun x hx u ↦ ?_, fun x hx ↦ ?_,
    fun x₀ hx₀ ↦ (lewisWeightBarrier_def A b p c).symm ▸
      Filter.Tendsto.const_mul_atTop hc (tendsto_frontier_lewisPotential A b hp hA hrows x₀ hx₀)⟩
  · have hiter :
        iteratedFDeriv ℝ 3 (lewisWeightBarrier A b p c) x = c • iteratedFDeriv ℝ 3 ϕ x := by
      have hfn : lewisWeightBarrier A b p c = fun y ↦ c • ϕ y := by
        ext y; simp [lewisWeightBarrier_apply, smul_eq_mul, ϕ]
      rw [hfn]
      exact iteratedFDeriv_const_smul_apply' (i := 3)
        (hcd_ϕ.contDiffAt ((lbb_isOpen_polytope A b).mem_nhds hx))
    have hquad_nn : 0 ≤ u.ofLp ⬝ᵥ (hessianMat ϕ x *ᵥ u.ofLp) := by
      simpa only [star_trivial, RCLike.re_to_real] using
        (posDef_hessianMat_lewisPotential A b hp hA hrows hx).posSemidef.re_dotProduct_nonneg
          u.ofLp
    rw [hiter, smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc,
      hessianMat_lewisWeightBarrier A b c hp hA hrows hx, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Real.mul_rpow hc.le hquad_nn]
    have hc_id : 2 * c ^ ((3 : ℝ) / 2) = c * M := by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hc, Real.rpow_one,
        ← Real.sqrt_eq_rpow]; dsimp only [c]; rw [Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]; ring
    rw [← mul_assoc, hc_id, mul_assoc]; exact mul_le_mul_of_nonneg_left (hD3 x hx u) hc.le
  · rw [gradient_lewisWeightBarrier A b c hp hA hrows hx,
      hessianMat_lewisWeightBarrier A b c hp hA hrows hx,
      lbb_smul_inv (posDef_hessianMat_lewisPotential A b hp hA hrows hx) hc, WithLp.ofLp_smul,
      Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hc.ne']
    exact mul_le_mul_of_nonneg_left
      (newtonDecrement_sq_lewisPotential_le A b hp hA hrows hx) hc.le

end BarrierBounds

/-! ### Unconditional Interval Base Case and Zero-Row Sharpness -/

section BaseCaseAndSharpness

private lemma lbb_finOne_inj {m : ℕ} {A : Matrix (Fin m) (Fin 1) ℝ} {i₀ : Fin m}
    (h : A i₀ 0 ≠ 0) : Function.Injective A.mulVec := fun _ _ hv ↦ by
  ext j; fin_cases j
  have hi := congrFun hv i₀
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at hi
  exact mul_left_cancel₀ h hi

private lemma lbb_finOne_hess_and_d3 {U : Set ℝ} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} {f f₁ f₂ : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hx : x.ofLp 0 ∈ U) (hcd : ContDiffAt ℝ 3 g x)
    (hev : ∀ y : EuclideanSpace ℝ (Fin 1), y.ofLp 0 ∈ U → g y = f (y.ofLp 0))
    (hf₁ : ∀ t ∈ U, HasDerivAt f (f₁ t) t) (hf₂ : ∀ t ∈ U, HasDerivAt f₁ (f₂ t) t)
    {d₃ : ℝ} (hf₃ : HasDerivAt f₂ d₃ (x.ofLp 0)) (u : EuclideanSpace ℝ (Fin 1)) :
    u.ofLp ⬝ᵥ (hessianMat g x *ᵥ u.ofLp) = f₂ (x.ofLp 0) * (u.ofLp 0) ^ 2 ∧
      iteratedFDeriv ℝ 3 g x ![u, u, u] = d₃ * (u.ofLp 0) ^ 3 := by
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hnhds : ∀ z : EuclideanSpace ℝ (Fin 1), z.ofLp 0 ∈ U → {y | y.ofLp 0 ∈ U} ∈ 𝓝 z :=
    fun _ hz ↦ (hU.preimage π₀.continuous).mem_nhds hz
  have hfd1 : ∀ z : EuclideanSpace ℝ (Fin 1), z.ofLp 0 ∈ U → fderiv ℝ g z = f₁ (z.ofLp 0) • π₀ :=
    fun z hz ↦ (((hf₁ _ hz).comp_hasFDerivAt z π₀.hasFDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hnhds z hz) fun y hy ↦ hev y hy)).fderiv
  have hfd2 : ∀ z : EuclideanSpace ℝ (Fin 1), z.ofLp 0 ∈ U →
      fderiv ℝ (fderiv ℝ g) z = ((f₂ (z.ofLp 0)) • π₀).smulRight π₀ := fun z hz ↦
    ((((hf₂ _ hz).comp_hasFDerivAt z π₀.hasFDerivAt).smul_const π₀).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hnhds z hz) fun y hy ↦ hfd1 y hy)).fderiv
  have hquad : u.ofLp ⬝ᵥ (hessianMat g x *ᵥ u.ofLp) = f₂ (x.ofLp 0) * (u.ofLp 0) ^ 2 := by
    rw [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec,
      dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hessianMat_apply,
      hfd2 x hx]; simp [π₀]; ring
  have hd2 := hcd.differentiableAt_iteratedFDeriv (by norm_num : (2 : WithTop ℕ∞) < 3)
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 1)) ℝ ![u, u]
  have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ 2 g (x + s • u) ![u, u])
      (iteratedFDeriv ℝ 3 g x ![u, u, u]) 0 := by
    have h1 := (ev.hasFDerivAt.comp x hd2.hasFDerivAt).comp_hasDerivAt_of_eq 0 hγ (by simp)
    have h3 : (ev.comp (fderiv ℝ (iteratedFDeriv ℝ 2 g) x)) u =
        iteratedFDeriv ℝ 3 g x ![u, u, u] := by
      have htail : Fin.tail ![u, u, u] = ![u, u] := by ext i; fin_cases i <;> rfl
      change fderiv ℝ (iteratedFDeriv ℝ 2 g) x u ![u, u] = iteratedFDeriv ℝ 3 g x ![u, u, u]
      rw [iteratedFDeriv_succ_apply_left (m := ![u, u, u]), htail]; rfl
    simpa only [Function.comp_def, ev, ContinuousMultilinearMap.apply_apply, h3] using h1
  have hev2 : (fun s : ℝ ↦ iteratedFDeriv ℝ 2 g (x + s • u) ![u, u]) =ᶠ[𝓝 0]
      fun s : ℝ ↦ f₂ (x.ofLp 0 + s * u.ofLp 0) * (u.ofLp 0) ^ 2 := by
    filter_upwards [hγ.continuousAt.eventually
      ((hU.preimage π₀.continuous).mem_nhds (by simpa [π₀] using hx))] with s hs
    rw [iteratedFDeriv_two_apply]
    change fderiv ℝ (fderiv ℝ g) (x + s • u) u u = _; rw [hfd2 (x + s • u) hs]
    simp [π₀]; ring
  have hlin : HasDerivAt (fun s : ℝ ↦ x.ofLp 0 + s * u.ofLp 0) (u.ofLp 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u.ofLp 0)).const_add (x.ofLp 0)
  have hf₃_comp : HasDerivAt (fun s : ℝ ↦ f₂ (x.ofLp 0 + s * u.ofLp 0)) (d₃ * u.ofLp 0) 0 := by
    simpa [Function.comp_def] using
      (by simpa [zero_mul, add_zero] using hf₃ :
        HasDerivAt f₂ d₃ (x.ofLp 0 + 0 * u.ofLp 0)).comp 0 hlin
  exact ⟨hquad, hcomp.unique
    (((hf₃_comp.mul_const ((u.ofLp 0) ^ 2)).congr_deriv (by ring)).congr_of_eventuallyEq hev2)⟩

private lemma lbb_interval_scalar_d3_bound {c0 c1 u0 u1 p : ℝ}
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hu0 : 0 < u0) (hu1 : 0 < u1) (husum : u0 + u1 = 1)
    (hp : 1 ≤ p) (h0 : c1 ≤ c0 → 1 / 2 ≤ u0) (h1 : c0 ≤ c1 → 1 / 2 ≤ u1) :
    let d₂ := u0 * c0 ^ 2 + u1 * c1 ^ 2 + p * u0 * u1 * (c0 + c1) ^ 2
    let d₃ := 2 * (u1 * c1 ^ 3 - u0 * c0 ^ 3) +
      3 * p * u0 * u1 * (c0 + c1) * (c1 ^ 2 - c0 ^ 2) +
      p ^ 2 * u0 * u1 * (u0 - u1) * (c0 + c1) ^ 3
    |d₃| ≤ (3 + 9 * p) * d₂ * Real.sqrt d₂ := by
  dsimp only; have hp0 : 0 < p := by linarith
  let d₂ := u0 * c0 ^ 2 + u1 * c1 ^ 2 + p * u0 * u1 * (c0 + c1) ^ 2
  let d₃ := 2 * (u1 * c1 ^ 3 - u0 * c0 ^ 3) +
    3 * p * u0 * u1 * (c0 + c1) * (c1 ^ 2 - c0 ^ 2) +
    p ^ 2 * u0 * u1 * (u0 - u1) * (c0 + c1) ^ 3
  have hd₂_pos : 0 < d₂ := by positivity
  let M : ℝ := max c0 c1; have hM_pos : 0 < M := lt_max_of_lt_left hc0
  have hc0_le : c0 ≤ M := le_max_left _ _; have hc1_le : c1 ≤ M := le_max_right _ _
  have hM_sq : M ^ 2 ≤ 2 * d₂ := by
    rcases le_total c1 c0 with hle | hle
    · dsimp only [M]; rw [max_eq_left hle]
      nlinarith [h0 hle, mul_nonneg hu1.le (sq_nonneg c1),
        (by positivity : 0 ≤ p * u0 * u1 * (c0 + c1) ^ 2)]
    · dsimp only [M]; rw [max_eq_right hle]
      nlinarith [h1 hle, mul_nonneg hu0.le (sq_nonneg c0),
        (by positivity : 0 ≤ p * u0 * u1 * (c0 + c1) ^ 2)]
  have hM_le : M ≤ (3 / 2 : ℝ) * Real.sqrt d₂ :=
    le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      (by rw [mul_pow, Real.sq_sqrt hd₂_pos.le]; linarith)
  have hbase : u1 * c1 ^ 2 + u0 * c0 ^ 2 ≤ d₂ := by
    dsimp only [d₂]; linarith [(by positivity : 0 ≤ p * u0 * u1 * (c0 + c1) ^ 2)]
  have hvar : p * u0 * u1 * (c0 + c1) ^ 2 ≤ d₂ := by
    dsimp only [d₂]
    nlinarith [mul_nonneg hu0.le (sq_nonneg c0), mul_nonneg hu1.le (sq_nonneg c1)]
  have ht1 : |2 * (u1 * c1 ^ 3 - u0 * c0 ^ 3)| ≤ 2 * d₂ * M := by
    have hsub : |u1 * c1 ^ 3 - u0 * c0 ^ 3| ≤ u1 * c1 ^ 2 * M + u0 * c0 ^ 2 * M := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      nlinarith [mul_nonneg hu1.le (sq_nonneg c1), mul_nonneg hu0.le (sq_nonneg c0)]
    rw [abs_mul, abs_of_pos zero_lt_two]; nlinarith [mul_le_mul_of_nonneg_right hbase hM_pos.le]
  have ht2 : |3 * p * u0 * u1 * (c0 + c1) * (c1 ^ 2 - c0 ^ 2)| ≤ 3 * d₂ * M := by
    rw [show 3 * p * u0 * u1 * (c0 + c1) * (c1 ^ 2 - c0 ^ 2) =
      3 * (p * u0 * u1 * (c0 + c1) ^ 2) * (c1 - c0) by ring, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by positivity)]
    have : |c1 - c0| ≤ M := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg (c1 - c0)]
  have ht3 : |p ^ 2 * u0 * u1 * (u0 - u1) * (c0 + c1) ^ 3| ≤ 2 * p * d₂ * M := by
    rw [show p ^ 2 * u0 * u1 * (u0 - u1) * (c0 + c1) ^ 3 =
      p * (p * u0 * u1 * (c0 + c1) ^ 2) * (u0 - u1) * (c0 + c1) by ring, abs_mul, abs_mul,
      abs_mul, abs_of_pos hp0, abs_of_pos (by positivity : 0 < p * u0 * u1 * (c0 + c1) ^ 2),
      abs_of_pos (add_pos hc0 hc1)]
    have hu_diff : |u0 - u1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hstep1 : p * (p * u0 * u1 * (c0 + c1) ^ 2) * |u0 - u1| ≤ p * d₂ :=
      (mul_le_mul_of_nonneg_left hu_diff (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hvar hp0.le)
    exact (mul_le_mul hstep1 (by linarith : c0 + c1 ≤ 2 * M) (add_pos hc0 hc1).le
      (by positivity)).trans_eq (by ring)
  have hsum3 : |d₃| ≤ (5 + 2 * p) * d₂ * M := by
    have h12 := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have h123 := (abs_add_le _ _).trans (add_le_add h12 ht3)
    dsimp only [d₃]; linarith
  have hbound : |d₃| ≤ (15 / 2 + 3 * p) * (d₂ * Real.sqrt d₂) :=
    (hsum3.trans (mul_le_mul_of_nonneg_left hM_le (by positivity))).trans_eq (by ring)
  exact hbound.trans ((mul_le_mul_of_nonneg_right (by linarith : 15 / 2 + 3 * p ≤ 3 + 9 * p)
    (by positivity)).trans_eq (by ring))

/-- **Unconditional base case (`m = 2, n = 1` open interval `(-1, 1)`)**: for all `4 ≤ p`,
`lewisPotential (Matrix.of ![![1], ![-1]]) ![-1, -1] p` satisfies the third-derivative bound with
explicit factor `3 + 9 * p` under standard Lean axioms alone. -/
theorem lewisPotential_thirdDeriv_bound_finOne_interval {p : ℝ} (hp : 4 ≤ p) :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
    let b : Fin 2 → ℝ := ![-1, -1]
    let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | ∀ i, b i < (A *ᵥ x.ofLp) i}
    ∀ x ∈ P, ∀ u : EuclideanSpace ℝ (Fin 1),
      |iteratedFDeriv ℝ 3 (lewisPotential A b p) x ![u, u, u]| ≤
        (3 + 9 * p) *
          (u.ofLp ⬝ᵥ (hessianMat (lewisPotential A b p) x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]; let b : Fin 2 → ℝ := ![-1, -1]
  have hp1 : 1 ≤ p := by linarith
  have hp2 : 2 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hA : Function.Injective A.mulVec := lbb_finOne_inj (i₀ := 0) (by norm_num [A])
  have hrows : ∀ i, A i ≠ 0 := fun i h0 ↦ by
    fin_cases i <;> have h := congrFun h0 0 <;> norm_num [A] at h
  let U : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hmem_iff : ∀ y : EuclideanSpace ℝ (Fin 1), (∀ i, b i < (A *ᵥ y.ofLp) i) ↔ y.ofLp 0 ∈ U :=
    fun y ↦ by
      simp only [Fin.forall_fin_two, A, b, Matrix.mulVec, dotProduct, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, U, Set.mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  let f : ℝ → ℝ := fun t ↦
    (1 / p) * Real.log (((1 + t)⁻¹) ^ p + ((1 - t)⁻¹) ^ p) - (p - 2) / (2 * p)
  have hpot_eq : ∀ y : EuclideanSpace ℝ (Fin 1), y.ofLp 0 ∈ U →
      lewisPotential A b p y = f (y.ofLp 0) := fun y hy ↦ by
    have hyP := (hmem_iff y).mpr hy; rw [lewisPotential_apply_of_mem A b p hyP]; dsimp only
    let t := y.ofLp 0; let c0 := (1 + t)⁻¹; let c1 := (1 - t)⁻¹
    have hc0 : 0 < c0 := inv_pos.mpr (by linarith [hy.1])
    have hc1 : 0 < c1 := inv_pos.mpr (by linarith [hy.2])
    let Z := c0 ^ p + c1 ^ p
    have hZ : 0 < Z := add_pos (Real.rpow_pos_of_pos hc0 p) (Real.rpow_pos_of_pos hc1 p)
    let u_ex : Fin 2 → ℝ := ![c0 ^ p / Z, c1 ^ p / Z]; let Ax := polytopeSlackMatrix A b y
    have hAx0 : Ax 0 0 = c0 := by simp [Ax, A, b, Matrix.mulVec, dotProduct, c0, t]; ring
    have hAx1 : Ax 1 0 = -c1 := by simp [Ax, A, b, Matrix.mulVec, dotProduct, c1, t]; ring
    let G := Axᵀ * Matrix.diagonal (fun i ↦ u_ex i ^ (1 - 2 / p)) * Ax
    have hG00 : G 0 0 = Z ^ (2 / p) := by
      have hterm : ∀ c : ℝ, 0 < c → (c ^ p / Z) ^ (1 - 2 / p) * c ^ 2 =
          c ^ p * Z ^ (-(1 - 2 / p)) := fun c hcp ↦ by
        rw [Real.div_rpow (Real.rpow_nonneg hcp.le p) hZ.le, ← Real.rpow_mul hcp.le,
          show p * (1 - 2 / p) = p - 2 by field_simp, div_eq_mul_inv, ← Real.rpow_neg hZ.le,
          mul_right_comm, ← Real.rpow_natCast c 2, ← Real.rpow_add hcp]; congr 2; push_cast; ring
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        Fin.sum_univ_two, ↓reduceIte, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, mul_zero, add_zero, zero_add, hAx0, hAx1, u_ex,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show c0 * (c0 ^ p / Z) ^ (1 - 2 / p) * c0 = (c0 ^ p / Z) ^ (1 - 2 / p) * c0 ^ 2 by ring,
        show -c1 * (c1 ^ p / Z) ^ (1 - 2 / p) * -c1 = (c1 ^ p / Z) ^ (1 - 2 / p) * c1 ^ 2 by ring,
        hterm c0 hc0, hterm c1 hc1, ← add_mul, show c0 ^ p + c1 ^ p = Z from rfl,
        ← Real.rpow_one_add' hZ.le (by linarith [div_pos zero_lt_two hp0])]; congr 1; ring
    have hG_det : G.det = G 0 0 := Matrix.det_fin_one G
    have hG_inv : G⁻¹ 0 0 = (G 0 0)⁻¹ := by
      have hm : (G * G⁻¹) 0 0 = 1 := by
        rw [Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr (hG_det ▸ hG00 ▸
          (Real.rpow_pos_of_pos hZ _).ne'))]; rfl
      simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
        at hm
      exact eq_inv_of_mul_eq_one_right hm
    have hu_lw : IsLpLewisWeight Ax p u_ex := by
      rw [isLpLewisWeight_iff]
      refine ⟨fun i ↦ by fin_cases i <;> dsimp [u_ex] <;> positivity, fun i ↦ ?_⟩
      change u_ex i ^ (2 / p) = Ax i ⬝ᵥ (G⁻¹ *ᵥ Ax i)
      simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, hG_inv, hG00]
      fin_cases i
      · change (c0 ^ p / Z) ^ (2 / p) = Ax 0 0 * ((Z ^ (2 / p))⁻¹ * Ax 0 0); rw [hAx0]
        rw [Real.div_rpow (Real.rpow_nonneg hc0.le p) hZ.le, ← Real.rpow_mul hc0.le,
          mul_div_cancel₀ _ hp0.ne', Real.rpow_two, div_eq_mul_inv]; ring
      · change (c1 ^ p / Z) ^ (2 / p) = Ax 1 0 * ((Z ^ (2 / p))⁻¹ * Ax 1 0); rw [hAx1]
        rw [Real.div_rpow (Real.rpow_nonneg hc1.le p) hZ.le, ← Real.rpow_mul hc1.le,
          mul_div_cancel₀ _ hp0.ne', Real.rpow_two, div_eq_mul_inv]; ring
    have hu_eq := eq_lpLewisWeight_of_isLpLewisWeight
      (injective_mulVec_polytopeSlackMatrix hA hyP) (row_ne_zero_polytopeSlackMatrix hrows hyP)
      hp0 hu_lw
    change (1 / 2 : ℝ) * Real.log (Axᵀ * Matrix.diagonal
      (fun i ↦ lpLewisWeight Ax p i ^ (1 - 2 / p)) * Ax).det -
        ((1 : ℕ) : ℝ) * (p - 2) / (2 * p) = f t
    rw [← hu_eq, show Axᵀ * Matrix.diagonal (fun i ↦ u_ex i ^ (1 - 2 / p)) * Ax = G from rfl,
      hG_det, hG00, Real.log_rpow hZ, Nat.cast_one, one_mul]; dsimp only [f, Z, c0, c1]; ring
  let c0f : ℝ → ℝ := fun t ↦ (1 + t)⁻¹; let c1f : ℝ → ℝ := fun t ↦ (1 - t)⁻¹
  let u0f : ℝ → ℝ := fun t ↦ c0f t ^ p / (c0f t ^ p + c1f t ^ p)
  let u1f : ℝ → ℝ := fun t ↦ c1f t ^ p / (c0f t ^ p + c1f t ^ p)
  let f₁ : ℝ → ℝ := fun t ↦ -u0f t * c0f t + u1f t * c1f t
  let f₂ : ℝ → ℝ := fun t ↦
    u0f t * c0f t ^ 2 + u1f t * c1f t ^ 2 + p * u0f t * u1f t * (c0f t + c1f t) ^ 2
  let f₃ : ℝ → ℝ := fun t ↦ 2 * (u1f t * c1f t ^ 3 - u0f t * c0f t ^ 3) +
    3 * p * u0f t * u1f t * (c0f t + c1f t) * (c1f t ^ 2 - c0f t ^ 2) +
    p ^ 2 * u0f t * u1f t * (u0f t - u1f t) * (c0f t + c1f t) ^ 3
  have hderivs : ∀ t ∈ U,
      HasDerivAt f (f₁ t) t ∧ HasDerivAt f₁ (f₂ t) t ∧ HasDerivAt f₂ (f₃ t) t :=
    fun t ht ↦ by
      have h1pt : 0 < 1 + t := by linarith [ht.1]
      have h1mt : 0 < 1 - t := by linarith [ht.2]
      have hc0 : 0 < c0f t := inv_pos.mpr h1pt
      have hc1 : 0 < c1f t := inv_pos.mpr h1mt
      have hdc0 : HasDerivAt c0f (-(c0f t ^ 2)) t :=
        (((hasDerivAt_id t).const_add 1).inv h1pt.ne').congr_deriv (by
          simp only [c0f, id_eq, inv_pow]; ring)
      have hdc1 : HasDerivAt c1f (c1f t ^ 2) t :=
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).inv h1mt.ne').congr_deriv (by
          simp only [c1f, inv_pow]; change -(0 - 1) / (1 - t) ^ 2 = ((1 - t) ^ 2)⁻¹; ring)
      have hrp : ∀ {c : ℝ → ℝ} {dc : ℝ}, 0 < c t → HasDerivAt c dc t →
          HasDerivAt (fun s ↦ c s ^ p) (p * c t ^ p * (c t)⁻¹ * dc) t := fun {c dc} hct hdc ↦
        (hdc.rpow_const (Or.inl hct.ne')).congr_deriv (by
          rw [show c t ^ (p - 1) = c t ^ p * (c t)⁻¹ by
            rw [← Real.rpow_neg_one, ← Real.rpow_add hct, sub_eq_add_neg]]; ring)
      have hda0 : HasDerivAt (fun s ↦ c0f s ^ p) (-p * c0f t ^ p * c0f t) t :=
        (hrp hc0 hdc0).congr_deriv (by field_simp [hc0.ne'])
      have hda1 : HasDerivAt (fun s ↦ c1f s ^ p) (p * c1f t ^ p * c1f t) t :=
        (hrp hc1 hdc1).congr_deriv (by field_simp [hc1.ne'])
      let Z := c0f t ^ p + c1f t ^ p
      have hZ : 0 < Z := add_pos (Real.rpow_pos_of_pos hc0 p) (Real.rpow_pos_of_pos hc1 p)
      have hdZ : HasDerivAt (fun s ↦ c0f s ^ p + c1f s ^ p)
          (-p * c0f t ^ p * c0f t + p * c1f t ^ p * c1f t) t := hda0.add hda1
      have hdu0 : HasDerivAt u0f (-p * u0f t * u1f t * (c0f t + c1f t)) t :=
        (hda0.div hdZ hZ.ne').congr_deriv (by dsimp only [u0f, u1f, Z]; field_simp [hZ.ne']; ring)
      have hdu1 : HasDerivAt u1f (p * u0f t * u1f t * (c0f t + c1f t)) t :=
        (hda1.div hdZ hZ.ne').congr_deriv (by dsimp only [u0f, u1f, Z]; field_simp [hZ.ne']; ring)
      refine ⟨(((hdZ.log hZ.ne').const_mul (1 / p)).sub_const ((p - 2) / (2 * p))).congr_deriv
          (by dsimp only [f₁, u0f, u1f, Z]; field_simp [hp0.ne', hZ.ne']),
        ((hdu0.neg.mul hdc0).add (hdu1.mul hdc1)).congr_deriv
          (by dsimp only [f₂, Pi.neg_apply]; ring), ?_⟩
      refine (((hdu0.mul (hdc0.pow 2)).add (hdu1.mul (hdc1.pow 2))).add
        (((hdu0.const_mul p).mul hdu1).mul ((hdc0.add hdc1).pow 2))).congr_deriv ?_
      dsimp only [f₃]; simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat]
      norm_num; ring
  intro x hx u; have hxU := (hmem_iff x).mp hx
  obtain ⟨hquad, hd3⟩ := lbb_finOne_hess_and_d3 isOpen_Ioo hxU
    ((contDiffOn_lewisPotential A b hp2 hA hrows).contDiffAt
      ((lbb_isOpen_polytope A b).mem_nhds hx))
    hpot_eq (fun s hs ↦ (hderivs s hs).1) (fun s hs ↦ (hderivs s hs).2.1)
    (hderivs _ hxU).2.2 u
  rw [hd3, hquad]; let t := x.ofLp 0
  have hc0 : 0 < c0f t := inv_pos.mpr (by linarith [hxU.1])
  have hc1 : 0 < c1f t := inv_pos.mpr (by linarith [hxU.2])
  have hZ : 0 < c0f t ^ p + c1f t ^ p :=
    add_pos (Real.rpow_pos_of_pos hc0 p) (Real.rpow_pos_of_pos hc1 p)
  have hu_sum : u0f t + u1f t = 1 := by dsimp only [u0f, u1f]; field_simp [hZ.ne']
  have hf₃_le := lbb_interval_scalar_d3_bound hc0 hc1
    (div_pos (Real.rpow_pos_of_pos hc0 p) hZ) (div_pos (Real.rpow_pos_of_pos hc1 p) hZ)
    hu_sum hp1
    (fun hle ↦ by have ha := Real.rpow_le_rpow hc1.le hle hp0.le
                  change 1 / 2 ≤ c0f t ^ p / (c0f t ^ p + c1f t ^ p)
                  rw [div_le_div_iff₀ (by norm_num) hZ]; linarith)
    (fun hle ↦ by have ha := Real.rpow_le_rpow hc0.le hle hp0.le
                  change 1 / 2 ≤ c1f t ^ p / (c0f t ^ p + c1f t ^ p)
                  rw [div_le_div_iff₀ (by norm_num) hZ]; linarith)
  have hf₂_pos : 0 < f₂ t := by dsimp only [f₂]; positivity
  rw [abs_mul, abs_pow, Real.mul_rpow hf₂_pos.le (sq_nonneg _),
    show f₂ t ^ ((3 : ℝ) / 2) = f₂ t * Real.sqrt (f₂ t) by
      rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hf₂_pos,
        Real.rpow_one, Real.sqrt_eq_rpow],
    show ((u.ofLp 0) ^ 2) ^ ((3 : ℝ) / 2) = |u.ofLp 0| ^ 3 by
      rw [← sq_abs (u.ofLp 0), ← Real.rpow_natCast |u.ofLp 0| 2, ← Real.rpow_mul (abs_nonneg _),
        show (2 : ℕ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]]
  dsimp only [f₂, f₃] at hf₃_le ⊢
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hf₃_le (pow_nonneg (abs_nonneg _) 3)

/-- **Unconditional self-concordant barrier on `(-1, 1)`**: for all `4 ≤ p`, the rescaled
Lewis-weight barrier is a `((3 + 9 * p) ^ 2 / 4)`-self-concordant barrier on the open interval
`(-1, 1)` under standard Lean axioms alone. -/
theorem isSelfConcordantBarrierOn_lewisWeightBarrier_finOne_interval {p : ℝ} (hp : 4 ≤ p) :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
    let b : Fin 2 → ℝ := ![-1, -1]
    let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | ∀ i, b i < (A *ᵥ x.ofLp) i}
    IsSelfConcordantBarrierOn P (lewisWeightBarrier A b p ((3 + 9 * p) ^ 2 / 4))
      ((3 + 9 * p) ^ 2 / 4) := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]; let b : Fin 2 → ℝ := ![-1, -1]
  have hA : Function.Injective A.mulVec := lbb_finOne_inj (i₀ := 0) (by norm_num [A])
  have hrows : ∀ i, A i ≠ 0 := fun i h0 ↦ by
    fin_cases i <;> have h := congrFun h0 0 <;> norm_num [A] at h
  simpa only [Nat.cast_one, mul_one] using
    isSelfConcordantBarrierOn_lewisWeightBarrier_of_thirdDeriv_bound A b (by linarith : 2 < p)
      (by linarith : 0 < 3 + 9 * p) hA hrows (lewisPotential_thirdDeriv_bound_finOne_interval hp)

/-- **Zero-row hypothesis sharpness (`m = 3, n = 1`)**: when a zero row is appended to the
nonempty bounded interval description of `(-1, 1)`, `Function.Injective A.mulVec`, `P.Nonempty`,
and `Bornology.IsBounded P` all still hold, yet at `x = WithLp.toLp 2 ![1 / 2] ∈ P` no $\ell_p$
Lewis weight exists and `gradient_lewisPotential` fails (`26 / 15 ≠ 4 / 3`). -/
theorem gradient_lewisPotential_ne_of_zero_row (p : ℝ) :
    let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![-1], ![0]]
    let b : Fin 3 → ℝ := ![-1, -1, -1]
    let P : Set (EuclideanSpace ℝ (Fin 1)) := {x | ∀ i, b i < (A *ᵥ x.ofLp) i}
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    Function.Injective A.mulVec ∧ P.Nonempty ∧ Bornology.IsBounded P ∧ x ∈ P ∧
      (¬∃ u, IsLpLewisWeight (polytopeSlackMatrix A b x) p u) ∧
      gradient (lewisPotential A b p) x ≠
        -WithLp.toLp 2
          ((polytopeSlackMatrix A b x)ᵀ *ᵥ lpLewisWeight (polytopeSlackMatrix A b x) p) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![-1], ![0]]
  let b : Fin 3 → ℝ := ![-1, -1, -1]
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {y | ∀ i, b i < (A *ᵥ y.ofLp) i}
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  have hmem_iff : ∀ y : EuclideanSpace ℝ (Fin 1), y ∈ P ↔ -1 < y.ofLp 0 ∧ y.ofLp 0 < 1 :=
    fun y ↦ by
      simp only [P, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.isValue, Matrix.mulVec,
        dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        IsEmpty.forall_iff, and_true, A, b, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Matrix.cons_val_fin_one]
      exact ⟨fun ⟨h0, h1, _⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith, by norm_num⟩⟩
  have hxP : x ∈ P := (hmem_iff x).mpr (by norm_num [x])
  have hA : Function.Injective A.mulVec := lbb_finOne_inj (i₀ := 0) (by norm_num [A])
  have hP_bdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨1, fun y hy ↦ ?_⟩
    obtain ⟨h0, h1⟩ := (hmem_iff y).mp hy
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs]
    exact Real.sqrt_le_one.mpr (by nlinarith)
  have hrow2_zero : ∀ y : EuclideanSpace ℝ (Fin 1), polytopeSlackMatrix A b y 2 = 0 := fun y ↦ by
    ext j; fin_cases j; simp [polytopeSlackMatrix_apply, A]
  have hno_lw : ¬∃ u, IsLpLewisWeight (polytopeSlackMatrix A b x) p u := fun ⟨u, hu⟩ ↦ by
    have h2 := hu.eq_apply 2; rw [hrow2_zero x, Matrix.mulVec_zero, dotProduct_zero] at h2
    exact (Real.rpow_pos_of_pos (hu.pos 2) (2 / p)).ne' h2
  have hlp_one : ∀ y : EuclideanSpace ℝ (Fin 1),
      lpLewisWeight (polytopeSlackMatrix A b y) p = 1 := fun y ↦ by
      classical
      rw [lpLewisWeight_def, dite_eq_right_iff]; intro hcond
      exact absurd (hrow2_zero y) (hcond.2.1 2)
  let f : ℝ → ℝ := fun t ↦
    (1 / 2 : ℝ) * Real.log (((1 + t)⁻¹) ^ 2 + ((1 - t)⁻¹) ^ 2) - (p - 2) / (2 * p)
  have hev : lewisPotential A b p =ᶠ[𝓝 x] fun y ↦ f (y.ofLp 0) := by
    filter_upwards [(lbb_isOpen_polytope A b).mem_nhds hxP] with y hy
    rw [lewisPotential_apply_of_mem A b p hy]; dsimp only; rw [hlp_one y]
    have hdet : ((polytopeSlackMatrix A b y)ᵀ *
        Matrix.diagonal (fun i : Fin 3 ↦ (1 : Fin 3 → ℝ) i ^ (1 - 2 / p)) *
        polytopeSlackMatrix A b y).det =
        ((1 + y.ofLp 0)⁻¹) ^ 2 + ((1 - y.ofLp 0)⁻¹) ^ 2 := by
      rw [Matrix.det_fin_one]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Pi.one_apply,
        Real.one_rpow, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Fin.sum_univ_three, ↓reduceIte, Fin.isValue, show (0 : Fin 3) ≠ 1 by decide,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
        show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide, mul_zero, add_zero, zero_add, polytopeSlackMatrix_apply,
        Matrix.mulVec, dotProduct]
      have hA0 : A 0 0 = 1 := rfl; have hA1 : A 1 0 = -1 := rfl; have hA2 : A 2 0 = 0 := rfl
      have hb0 : b 0 = -1 := rfl; have hb1 : b 1 = -1 := rfl; have hb2 : b 2 = -1 := rfl
      rw [hA0, hA1, hA2, hb0, hb1, hb2]; ring
    rw [hdet, Nat.cast_one, one_mul]
  have hdf : HasDerivAt f (26 / 15 : ℝ) (1 / 2 : ℝ) := by
    have hc0 : HasDerivAt (fun t : ℝ ↦ ((1 + t)⁻¹) ^ 2) (-16 / 27 : ℝ) (1 / 2 : ℝ) :=
      (((((hasDerivAt_id (1 / 2 : ℝ)).const_add 1).inv (by norm_num)).pow 2).congr_deriv
        (by norm_num))
    have hc1 : HasDerivAt (fun t : ℝ ↦ ((1 - t)⁻¹) ^ 2) (16 : ℝ) (1 / 2 : ℝ) :=
      (((((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).sub
        (hasDerivAt_id (1 / 2 : ℝ))).inv (by norm_num)).pow 2).congr_deriv (by norm_num))
    exact ((((hc0.add hc1).log (by norm_num)).const_mul (1 / 2 : ℝ)).sub_const
      ((p - 2) / (2 * p))).congr_deriv (by norm_num)
  have hgrad_x : (gradient (lewisPotential A b p) x).ofLp 0 = 26 / 15 := by
    have hfd1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (y.ofLp 0))
        ((26 / 15 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
      (show HasDerivAt f (26 / 15 : ℝ) (EuclideanSpace.proj (𝕜 := ℝ) 0 x) from
        hdf).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    have hfd : HasFDerivAt (lewisPotential A b p)
        ((26 / 15 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) x := hfd1.congr_of_eventuallyEq hev
    have hgrad : HasGradientAt (lewisPotential A b p) (WithLp.toLp 2 ![(26 / 15 : ℝ)]) x :=
      hasGradientAt_iff_hasFDerivAt.mpr (hfd.congr_fderiv (by
        ext v; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]; ring))
    rw [hgrad.gradient]; rfl
  have hrhs_x : (-WithLp.toLp 2
      ((polytopeSlackMatrix A b x)ᵀ *ᵥ lpLewisWeight (polytopeSlackMatrix A b x) p)).ofLp 0 =
      4 / 3 := by
    rw [hlp_one x]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, polytopeSlackMatrix_apply, A, b, x]
    norm_num
  refine ⟨hA, ⟨x, hxP⟩, hP_bdd, hxP, hno_lw, fun heq ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
  rw [hgrad_x, hrhs_x] at h0; norm_num at h0

end BaseCaseAndSharpness

end Optimization
