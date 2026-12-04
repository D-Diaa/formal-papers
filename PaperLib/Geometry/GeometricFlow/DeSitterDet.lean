module

public import PaperLib.Geometry.GeometricFlow.DeSitterForms
public import PaperLib.Geometry.GeometricFlow.DeSitterGraphs
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls

/-!
# Pointwise De Sitter Determinant Generating Identities

Pointwise area-element determinant identity and normal-parallel generating polynomial identities
(proved under standard Lean axioms) for smooth spacelike graphs in de Sitter space
$\mathbb{S}_+^{n,1} \subset \mathbb{R}^{n+1,1}$.

## Main results

* `PaperLib.SpaceForm.det2_dsExtY_orthonormal`: area-element determinant identity
  $\Omega_n(\tilde{\nu}(\theta), \tilde{Y}(\theta), D\tilde{Y}(\theta)(f_1), \dots,
  D\tilde{Y}(\theta)(f_n)) = \cosh^n\rho(\theta)\,\mathrm{deSitterTilt}(\rho, \theta)$.
* `PaperLib.SpaceForm.sphereFormContract_dsExtZ_eq`: generating polynomial identity for the
  normal parallel map $\tilde{Z}_s = \tilde{Y} + s\,\tilde{\nu}$.
* `PaperLib.SpaceForm.sum_sphereFormContract_update_dsExtNu_eq`: first-variation $s$-derivative
  spherical contraction identity for $\tilde{Z}_s$.
* `PaperLib.SpaceForm.smul_sum_sphereFormContract_update_dsExtY_eq`: complementary Euler spherical
  contraction identity for $\tilde{Z}_s$.

## References

* G. Solanes and E. Teufel, *Integral geometry in constant curvature Lorentz spaces*,
  Manuscripta Math. 118 (2005), 411–423.
* C. Gerhardt, *Inverse curvature flows in hyperbolic space*,
  J. Differential Geom. 89 (2011), 487–527.
-/

public section
open PaperLib.Geometry.GeometricFlow
noncomputable section

open Filter Function Metric Module Set TauCeti
open scoped Matrix RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 1. Base Area-Element Determinant on an Oriented Orthonormal Frame -/

private lemma inner_orthFrame_matrix_mul {n : ℕ}
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1)
    (f : Fin n → SpaceForm.EuclideanAmbient n)
    (hfθ : ∀ i, ⟪f i, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0)
    (hfor : ∀ i j, ⟪f i, f j⟫ = if i = j then 1 else 0) :
    let u : Fin (n + 1) → SpaceForm.EuclideanAmbient n :=
      Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) (θ : SpaceForm.EuclideanAmbient n) f
    ∀ a b : Fin (n + 1), ⟪u a, u b⟫ = if a = b then 1 else 0 := by
  intro u a b
  refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [u, norm_eq_of_mem_sphere θ]
  · simp only [u, Fin.cons_zero, Fin.cons_succ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Fin.succ_ne_zero j)), real_inner_comm, hfθ j]
  · simp [u, Fin.succ_ne_zero i, hfθ i]
  · simp only [u, Fin.cons_succ, Fin.succ_inj]
    exact hfor i j

private lemma parseval_orthFrame {n : ℕ}
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1)
    (f : Fin n → SpaceForm.EuclideanAmbient n)
    (hfθ : ∀ i, ⟪f i, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0)
    (hfor : ∀ i j, ⟪f i, f j⟫ = if i = j then 1 else 0)
    (g : SpaceForm.EuclideanAmbient n) (hgθ : ⟪g, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0) :
    ∑ i : Fin n, ⟪g, f i⟫ ^ 2 = ⟪g, g⟫ := by
  let u : Fin (n + 1) → SpaceForm.EuclideanAmbient n :=
    Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) (θ : SpaceForm.EuclideanAmbient n) f
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun r c ↦ u c r
  have hQtQ : Qᵀ * Q = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ k : Fin (n + 1), u a k * u b k = ⟪u a, u b⟫ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [hinner, inner_orthFrame_matrix_mul θ f hfθ hfor a b]
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hsum_all : ∑ c : Fin (n + 1), ⟪g, u c⟫ ^ 2 = ⟪g, g⟫ := by
    have hlhs : ∑ c : Fin (n + 1), ⟪g, u c⟫ ^ 2 =
        ∑ r : Fin (n + 1), ∑ s : Fin (n + 1), g r * (Q * Qᵀ) r s * g s := by
      simp_rw [sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul,
        Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hlhs, hQQt]
    simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ by rw [RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_succ] at hsum_all
  simp only [u, Fin.cons_zero, Fin.cons_succ, hgθ, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at hsum_all
  exact hsum_all

private lemma sum_sq_fderiv_sphereRadialExt {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1)
    (f : Fin n → SpaceForm.EuclideanAmbient n)
    (hfθ : ∀ i, ⟪f i, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0)
    (hfor : ∀ i j, ⟪f i, f j⟫ = if i = j then 1 else 0) :
    ∑ i : Fin n,
        (fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n) (f i)) ^ 2 =
      ⟪dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n),
        dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n)⟫ := by
  have hθn : ‖(θ : SpaceForm.EuclideanAmbient n)‖ = 1 := norm_eq_of_mem_sphere θ
  have hθne : (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := by intro h0; simp [h0] at hθn
  have hinner_grad : ∀ v : SpaceForm.EuclideanAmbient n,
      ⟪dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n), v⟫ =
        fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n) v := fun v ↦ by
    simp [dsExtGrad_def, hθn]
  have hgθ : ⟪dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n),
      (θ : SpaceForm.EuclideanAmbient n)⟫ = 0 := by
    rw [hinner_grad]
    have hconst : (fun r : ℝ ↦ SpaceForm.sphereRadialExt ρ (r • (θ : SpaceForm.EuclideanAmbient n)))
        =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ ρ θ := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
      rw [SpaceForm.sphereRadialExt_def]
      have hrne : r • (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := smul_ne_zero (ne_of_gt hr) hθne
      simp only [hrne, ↓reduceDIte]
      congr 1
      apply Subtype.ext
      simp [norm_smul, Real.norm_of_nonneg (le_of_lt hr), hθn, smul_smul,
        inv_mul_cancel₀ (ne_of_gt hr)]
    have hcomp : HasDerivAt
        (fun r : ℝ ↦ SpaceForm.sphereRadialExt ρ (r • (θ : SpaceForm.EuclideanAmbient n)))
        (fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n)
          (θ : SpaceForm.EuclideanAmbient n)) 1 := by
      have hd : HasFDerivAt (SpaceForm.sphereRadialExt ρ)
          (fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n))
          ((1 : ℝ) • (θ : SpaceForm.EuclideanAmbient n)) := by
        rw [one_smul]
        exact ((hρ.1.differentiableOn (by simp) _ hθne).differentiableAt
          (isOpen_ne.mem_nhds hθne)).hasFDerivAt
      have hsm : HasDerivAt (fun r : ℝ ↦ r • (θ : SpaceForm.EuclideanAmbient n))
          (θ : SpaceForm.EuclideanAmbient n) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const (θ : SpaceForm.EuclideanAmbient n)
      exact hd.comp_hasDerivAt 1 hsm
    have hzero : HasDerivAt
        (fun r : ℝ ↦ SpaceForm.sphereRadialExt ρ (r • (θ : SpaceForm.EuclideanAmbient n))) 0 1 :=
      (hasDerivAt_const (1 : ℝ) (ρ θ)).congr_of_eventuallyEq hconst
    exact hcomp.unique hzero
  rw [← parseval_orthFrame θ f hfθ hfor (dsExtGrad ρ θ) hgθ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hinner_grad]

private lemma det_liftBlock {n : ℕ} (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    let Qlift : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
      Matrix.of fun r c ↦ Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) c)
        (fun r' ↦ Fin.cases (0 : ℝ) (fun c' ↦ Q r' c') c) r
    Qlift.det = Q.det := by
  intro Qlift
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i.succ : ℕ) * Qlift 0 i.succ *
      (Qlift.submatrix Fin.succ i.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Qlift]
  rw [hrest, add_zero]
  have h00 : Qlift 0 0 = 1 := by simp [Qlift]
  have hsub : Qlift.submatrix Fin.succ (0 : Fin (n + 2)).succAbove = Q := by
    ext r c; simp [Qlift]
  rw [h00, hsub]; simp

private lemma det_lorentzRot {n : ℕ} (c s : ℝ) (hcs : c ^ 2 - s ^ 2 = 1) :
    let R : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
      Matrix.of fun r k ↦
        Fin.cases (Fin.cases c (Fin.cases (-s) (fun _ ↦ 0)) k)
          (Fin.cases (Fin.cases (-s) (Fin.cases c (fun _ ↦ 0)) k)
            (fun r' ↦ Fin.cases 0 (Fin.cases 0 (fun k' ↦ if r' = k' then 1 else 0)) k)) r
    R.det = 1 := by
  intro R
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hrest : ∑ i : Fin n, (-1 : ℝ) ^ (i.succ.succ : ℕ) * R 0 i.succ.succ *
      (R.submatrix Fin.succ i.succ.succ.succAbove).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [R]
  rw [hrest, add_zero]
  have hsub0 : (R.submatrix Fin.succ (0 : Fin (n + 2)).succAbove).det = c := by
    let M0 := R.submatrix Fin.succ (0 : Fin (n + 2)).succAbove
    have hdiag : M0 = Matrix.diagonal (Fin.cases c (fun _ : Fin n ↦ (1 : ℝ))) := by
      ext i j
      refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j) (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · rfl
      · rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm]; rfl
      · rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i')]; rfl
      · by_cases hij : i' = j'
        · subst hij; simp [M0, R]
        · simp [M0, R, hij]
    change M0.det = c
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_succ]; simp
  have hsub1 : (R.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove).det = -s := by
    let M1 := R.submatrix Fin.succ (Fin.succ (0 : Fin (n + 1))).succAbove
    have hdiag : M1 = Matrix.diagonal (Fin.cases (-s) (fun _ : Fin n ↦ (1 : ℝ))) := by
      ext i j
      refine Fin.cases (Fin.cases ?_ (fun j' ↦ ?_) j) (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
      · rfl
      · rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j').symm]; rfl
      · rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i')]; rfl
      · by_cases hij : i' = j'
        · subst hij; simp [M1, R, Fin.succAbove]
        · simp [M1, R, Fin.succAbove, hij]
    change M1.det = -s
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_succ]; simp
  have hR00 : R 0 0 = c := rfl
  have hR01 : R 0 (Fin.succ 0) = -s := rfl
  rw [hR00, hR01, hsub0, hsub1]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one]
  linarith

/-- Base area-element determinant identity on a positively oriented orthonormal frame
$(\theta, f_1, \dots, f_n)$ of $\mathbb{R}^{n+1}$:
$\Omega_n(\tilde{\nu}(\theta), \tilde{Y}(\theta), D\tilde{Y}(\theta)(f_1), \dots,
D\tilde{Y}(\theta)(f_n)) = \cosh^n\rho(\theta)\,\mathrm{deSitterTilt}(\rho, \theta)$. -/
theorem det2_dsExtY_orthonormal {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1)
    (f : Fin n → SpaceForm.EuclideanAmbient n)
    (hfθ : ∀ i, ⟪f i, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0)
    (hfor : ∀ i j, ⟪f i, f j⟫ = if i = j then 1 else 0)
    (hdet : Matrix.det (Matrix.of fun r c : Fin (n + 1) ↦
      (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n)
        (θ : SpaceForm.EuclideanAmbient n) f c) r) = 1) :
    det2 (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
      (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
      (fun i ↦ fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) (f i)) =
      Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ := by
  let c : ℝ := Real.cosh (ρ θ)
  let s : ℝ := Real.sinh (ρ θ)
  let v : ℝ := SpaceForm.deSitterTilt ρ θ
  have hc_pos : 0 < c := Real.cosh_pos (ρ θ)
  have hθn : ‖(θ : SpaceForm.EuclideanAmbient n)‖ = 1 := norm_eq_of_mem_sphere θ
  have hθne : (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := by intro h0; simp [h0] at hθn
  have hv_pos : 0 < v := by
    dsimp only [v]; rw [← dsExtTilt_sphere ρ θ]; exact dsExtTilt_pos hρ hθne
  let a : Fin n → ℝ := fun i ↦
    fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n) (f i)
  have ha_sq : ∑ i : Fin n, a i ^ 2 =
      ⟪dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n),
        dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n)⟫ :=
    sum_sq_fderiv_sphereRadialExt hρ θ f hfθ hfor
  have hv_sq : v ^ 2 = 1 - (∑ i : Fin n, a i ^ 2) / c ^ 2 := by
    dsimp only [v]; rw [ha_sq, ← dsExtTilt_sphere ρ θ, dsExtTilt_def]
    have hrad : 0 ≤ 1 - ⟪dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n),
        dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n)⟫ / c ^ 2 := by
      have hv0 := dsExtTilt_pos hρ hθne
      rw [dsExtTilt_def, Real.sqrt_pos] at hv0
      simpa [c] using hv0.le
    simpa [c] using Real.sq_sqrt hrad
  let vecs : Fin (n + 2) → SpaceForm.DeSitterAmbient n :=
    Fin.cons (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
      (Fin.cons (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
        (fun i ↦ fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) (f i)))
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun r k ↦ Fin.cons (α := fun _ ↦ ℝ) (vecs r).1 (fun j ↦ (vecs r).2 j) k
  have hM_eq : det2 (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
      (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
      (fun i ↦ fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) (f i)) = M.det := rfl
  let u : Fin (n + 1) → SpaceForm.EuclideanAmbient n :=
    Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n) (θ : SpaceForm.EuclideanAmbient n) f
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun r k ↦ u k r
  let Qlift : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun r k ↦ Fin.cases (Fin.cases (1 : ℝ) (fun _ ↦ 0) k)
      (fun r' ↦ Fin.cases (0 : ℝ) (fun k' ↦ Q r' k') k) r
  have hQlift_det : Qlift.det = 1 := (det_liftBlock Q).trans hdet
  let R : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun r k ↦
      Fin.cases (Fin.cases c (Fin.cases (-s) (fun _ ↦ 0)) k)
        (Fin.cases (Fin.cases (-s) (Fin.cases c (fun _ ↦ 0)) k)
          (fun r' ↦ Fin.cases 0 (Fin.cases 0 (fun k' ↦ if r' = k' then 1 else 0)) k)) r
  have hR_det : R.det = 1 := det_lorentzRot c s (Real.cosh_sq_sub_sinh_sq (ρ θ))
  let L : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
    Matrix.of fun r k ↦
      Fin.cases (Fin.cases (1 : ℝ) (Fin.cases (0 : ℝ) (fun k' ↦ -(v⁻¹ * c⁻¹ ^ 2 * a k'))) k)
        (fun r' ↦ if r'.succ = k then 1 else 0) r
  have hL_det : L.det = 1 := by
    have htri : L.BlockTriangular id := by
      intro i j hij
      dsimp only [id_eq] at hij
      revert hij
      refine Fin.cases (fun hij ↦ absurd hij (Fin.not_lt_zero j)) (fun i' hij ↦ ?_) i
      have hne : i'.succ ≠ j := ne_of_gt hij
      simp [L, hne]
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_succ]
    simp [L]
  let N : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := M * Qlift
  have hN0 : ∀ r : Fin (n + 2), N r 0 = (vecs r).1 := fun r ↦ by
    simp only [N, Matrix.mul_apply, Fin.sum_univ_succ, M, Qlift, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, Fin.cons_zero, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
  have hNs : ∀ (r : Fin (n + 2)) (k : Fin (n + 1)), N r k.succ = ⟪(vecs r).2, u k⟫ := fun r k ↦ by
    dsimp only [N]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : Qlift 0 k.succ = 0 := rfl
    rw [h0, mul_zero, zero_add, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (vecs r).2 j * (u k) j = ⟪(vecs r).2 j, (u k) j⟫
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hgrad_inner : ∀ w : SpaceForm.EuclideanAmbient n,
      ⟪dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n), w⟫ =
        fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n) w := fun w ↦ by
    simp [dsExtGrad_def, hθn]
  have hgrad_θ : ⟪dsExtGrad ρ (θ : SpaceForm.EuclideanAmbient n),
      (θ : SpaceForm.EuclideanAmbient n)⟫ = 0 := by
    rw [hgrad_inner]
    have hconst : (fun r : ℝ ↦ SpaceForm.sphereRadialExt ρ (r • (θ : SpaceForm.EuclideanAmbient n)))
        =ᶠ[𝓝 (1 : ℝ)] fun _ ↦ ρ θ := by
      filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr
      rw [SpaceForm.sphereRadialExt_def]
      have hrne : r • (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := smul_ne_zero (ne_of_gt hr) hθne
      simp only [hrne, ↓reduceDIte]
      congr 1; apply Subtype.ext
      simp [norm_smul, Real.norm_of_nonneg (le_of_lt hr), hθn, smul_smul,
        inv_mul_cancel₀ (ne_of_gt hr)]
    have hd : HasFDerivAt (SpaceForm.sphereRadialExt ρ)
        (fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n))
        ((1 : ℝ) • (θ : SpaceForm.EuclideanAmbient n)) := by
      rw [one_smul]
      exact ((hρ.1.differentiableOn (by simp) _ hθne).differentiableAt
        (isOpen_ne.mem_nhds hθne)).hasFDerivAt
    have hsm : HasDerivAt (fun r : ℝ ↦ r • (θ : SpaceForm.EuclideanAmbient n))
        (θ : SpaceForm.EuclideanAmbient n) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (θ : SpaceForm.EuclideanAmbient n)
    have hcomp : HasDerivAt
        (fun r : ℝ ↦ SpaceForm.sphereRadialExt ρ (r • (θ : SpaceForm.EuclideanAmbient n)))
        (fderiv ℝ (SpaceForm.sphereRadialExt ρ) (θ : SpaceForm.EuclideanAmbient n)
          (θ : SpaceForm.EuclideanAmbient n)) 1 := by
      simpa only [Function.comp_def] using hd.comp_hasDerivAt 1 hsm
    exact hcomp.unique ((hasDerivAt_const (1 : ℝ) (ρ θ)).congr_of_eventuallyEq hconst)
  have hN_entries :
      (N 0 0 = v⁻¹ * c ∧ N 0 1 = v⁻¹ * s ∧ ∀ j : Fin n, N 0 j.succ.succ = v⁻¹ * c⁻¹ * a j) ∧
      (N 1 0 = s ∧ N 1 1 = c ∧ ∀ j : Fin n, N 1 j.succ.succ = 0) ∧
      (∀ i : Fin n, N i.succ.succ 0 = c * a i ∧ N i.succ.succ 1 = s * a i ∧
        ∀ j : Fin n, N i.succ.succ j.succ.succ = if i = j then c else 0) := by
    have hθf : ∀ j : Fin n, ⟪(θ : SpaceForm.EuclideanAmbient n), f j⟫ = 0 := fun j ↦ by
      rw [real_inner_comm]; exact hfθ j
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun i ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [hN0]; simp [vecs, dsExtNu_def, hθn, c, v]
    · rw [show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl, hNs]
      simp [vecs, dsExtNu_def, u, hθn, inner_add_left, real_inner_smul_left, hgrad_θ, s, v]
    · intro j; rw [hNs]
      simp only [vecs, Fin.cons_zero, dsExtNu_def, Prod.smul_snd, hθn, inv_one, one_smul,
        SpaceForm.sphereRadialExt_of_mem_sphere, u, Fin.cons_succ, real_inner_smul_left,
        inner_add_left, hθf j, mul_zero, zero_add, hgrad_inner, a, c, v, dsExtTilt_sphere]
      ring
    · rw [hN0]; simp [vecs, dsExtY_def, s]
    · rw [show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl, hNs]
      simp [vecs, dsExtY_def, u, hθn, real_inner_smul_left, c]
    · intro j; rw [hNs]
      simp [vecs, dsExtY_def, u, hθn, real_inner_smul_left, hθf j]
    · rw [hN0]
      simp [vecs, fderiv_dsExtY_sphere_orth hρ θ (hfθ i), c, a]
    · rw [show (1 : Fin (n + 2)) = (0 : Fin (n + 1)).succ from rfl, hNs]
      simp [vecs, fderiv_dsExtY_sphere_orth hρ θ (hfθ i), u, inner_add_left,
        real_inner_smul_left, hfθ i, s, a]
    · intro j; rw [hNs]
      simp [vecs, fderiv_dsExtY_sphere_orth hρ θ (hfθ i), u, inner_add_left,
        real_inner_smul_left, hθf j, hfor i j, c]
  let P : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := N * R
  have hP_col0 : ∀ r : Fin (n + 2), P r 0 = N r 0 * c - N r 1 * s := fun r ↦ by
    change ∑ k : Fin (n + 2), N r k * R k 0 = N r 0 * c - N r 1 * s
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : R 0 0 = c := rfl
    have h1 : R (Fin.succ 0) 0 = -s := rfl
    have hrest : ∀ i : Fin n, R i.succ.succ 0 = 0 := fun _ ↦ rfl
    simp only [h0, h1, hrest, mul_zero, Finset.sum_const_zero, add_zero]
    change N r 0 * c + N r 1 * -s = N r 0 * c - N r 1 * s
    ring
  have hP_col1 : ∀ r : Fin (n + 2), P r 1 = -N r 0 * s + N r 1 * c := fun r ↦ by
    change ∑ k : Fin (n + 2), N r k * R k (Fin.succ 0) = -N r 0 * s + N r 1 * c
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : R 0 (Fin.succ 0) = -s := rfl
    have h1 : R (Fin.succ 0) (Fin.succ 0) = c := rfl
    have hrest : ∀ i : Fin n, R i.succ.succ (Fin.succ 0) = 0 := fun _ ↦ rfl
    simp only [h0, h1, hrest, mul_zero, Finset.sum_const_zero, add_zero]
    change N r 0 * -s + N r 1 * c = -N r 0 * s + N r 1 * c
    ring
  have hP_colj : ∀ (r : Fin (n + 2)) (j : Fin n), P r j.succ.succ = N r j.succ.succ := fun r j ↦ by
    simp only [P, Matrix.mul_apply, Fin.sum_univ_succ, R, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hcs : c ^ 2 - s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (ρ θ)
  have hP_entries :
      (P 0 0 = v⁻¹ ∧ P 0 1 = 0 ∧ ∀ j : Fin n, P 0 j.succ.succ = v⁻¹ * c⁻¹ * a j) ∧
      (P 1 0 = 0 ∧ P 1 1 = 1 ∧ ∀ j : Fin n, P 1 j.succ.succ = 0) ∧
      (∀ i : Fin n, P i.succ.succ 0 = a i ∧ P i.succ.succ 1 = 0 ∧
        ∀ j : Fin n, P i.succ.succ j.succ.succ = if i = j then c else 0) := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun i ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [hP_col0, hN_entries.1.1, hN_entries.1.2.1]
      calc v⁻¹ * c * c - v⁻¹ * s * s = v⁻¹ * (c ^ 2 - s ^ 2) := by ring
        _ = v⁻¹ := by rw [hcs, mul_one]
    · rw [hP_col1, hN_entries.1.1, hN_entries.1.2.1]; ring
    · intro j; rw [hP_colj, hN_entries.1.2.2 j]
    · rw [hP_col0, hN_entries.2.1.1, hN_entries.2.1.2.1]; ring
    · rw [hP_col1, hN_entries.2.1.1, hN_entries.2.1.2.1]
      calc -s * s + c * c = c ^ 2 - s ^ 2 := by ring
        _ = 1 := hcs
    · intro j; rw [hP_colj, hN_entries.2.1.2.2 j]
    · rw [hP_col0, (hN_entries.2.2 i).1, (hN_entries.2.2 i).2.1]
      calc c * a i * c - s * a i * s = (c ^ 2 - s ^ 2) * a i := by ring
        _ = a i := by rw [hcs, one_mul]
    · rw [hP_col1, (hN_entries.2.2 i).1, (hN_entries.2.2 i).2.1]; ring
    · intro j; rw [hP_colj, (hN_entries.2.2 i).2.2 j]
  let U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := L * P
  have hU_row0 : ∀ k : Fin (n + 2),
      U 0 k = P 0 k - ∑ i : Fin n, v⁻¹ * c⁻¹ ^ 2 * a i * P i.succ.succ k := fun k ↦ by
    simp only [U, Matrix.mul_apply, Fin.sum_univ_succ, L, Matrix.of_apply, Fin.cases_zero,
      Fin.cases_succ, one_mul, zero_mul, zero_add, neg_mul, Finset.sum_neg_distrib]
    ring
  have hU_rows : ∀ (r' : Fin (n + 1)) (k : Fin (n + 2)), U r'.succ k = P r'.succ k := fun r' k ↦ by
    simp only [U, Matrix.mul_apply, L, Matrix.of_apply, Fin.cases_succ, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hU_lower : Uᵀ.BlockTriangular id := by
    intro k r hkr
    dsimp only [id_eq] at hkr
    simp only [Matrix.transpose_apply]
    revert hkr
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · refine Fin.cases (fun hkr ↦ absurd hkr (lt_irrefl _)) (fun k' ↦ ?_) k
      refine Fin.cases (fun _ ↦ ?_) (fun j _ ↦ ?_) k'
      · rw [hU_row0]
        change P 0 1 - ∑ i : Fin n, v⁻¹ * c⁻¹ ^ 2 * a i * P i.succ.succ 1 = 0
        rw [hP_entries.1.2.1]
        have hz : ∀ i : Fin n, P i.succ.succ 1 = 0 := fun i ↦ (hP_entries.2.2 i).2.1
        simp [hz]
      · rw [hU_row0, hP_entries.1.2.2 j]
        have hsum : ∑ i : Fin n, v⁻¹ * c⁻¹ ^ 2 * a i * P i.succ.succ j.succ.succ =
            v⁻¹ * c⁻¹ * a j := by
          simp only [(hP_entries.2.2 _).2.2 j, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          field_simp [hc_pos.ne', hv_pos.ne']
        rw [hsum, sub_self]
    · rw [hU_rows]
      refine Fin.cases ?_ (fun i ↦ ?_) r'
      · refine Fin.cases (fun hkr ↦ absurd hkr (Fin.not_lt_zero _)) (fun k' ↦ ?_) k
        refine Fin.cases (fun hkr ↦ absurd hkr (lt_irrefl _)) (fun j _ ↦ ?_) k'
        exact hP_entries.2.1.2.2 j
      · refine Fin.cases (fun hkr ↦ absurd hkr (Fin.not_lt_zero _)) (fun k' ↦ ?_) k
        refine Fin.cases (fun hkr ↦ ?_) (fun j hkr ↦ ?_) k'
        · exfalso
          exact absurd hkr (not_lt_of_gt
            (show (Fin.succ (0 : Fin (n + 1))) < i.succ.succ from
              Fin.succ_lt_succ_iff.mpr (Fin.succ_pos i)))
        · have hne : i ≠ j := by intro h; subst h; exact lt_irrefl _ hkr
          rw [(hP_entries.2.2 i).2.2 j, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  have hU00 : U 0 0 = v := by
    rw [hU_row0, hP_entries.1.1]
    have hP0 : ∀ i : Fin n, P i.succ.succ 0 = a i := fun i ↦ (hP_entries.2.2 i).1
    have hsum : ∑ i : Fin n, v⁻¹ * c⁻¹ ^ 2 * a i * P i.succ.succ 0 =
        v⁻¹ * ((∑ i : Fin n, a i ^ 2) / c ^ 2) := by
      simp_rw [hP0]
      rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    calc v⁻¹ - v⁻¹ * ((∑ i : Fin n, a i ^ 2) / c ^ 2)
        = v⁻¹ * (1 - (∑ i : Fin n, a i ^ 2) / c ^ 2) := by ring
      _ = v⁻¹ * v ^ 2 := by rw [hv_sq]
      _ = v := by field_simp [hv_pos.ne']
  have hU_det : U.det = c ^ n * v := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hU_lower, Fin.prod_univ_succ,
      Fin.prod_univ_succ]
    simp only [Matrix.transpose_apply, hU00, hU_rows]
    have hdiag : ∀ i : Fin n, P i.succ.succ i.succ.succ = c := fun i ↦ by
      rw [(hP_entries.2.2 i).2.2 i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    change v * (P 1 1 * ∏ i : Fin n, P i.succ.succ i.succ.succ) = c ^ n * v
    rw [hP_entries.2.1.2.1]; simp [hdiag, mul_comm]
  rw [hM_eq]
  calc M.det = L.det * (M.det * Qlift.det * R.det) := by rw [hL_det, hQlift_det, hR_det]; ring
    _ = U.det := by simp only [U, P, N, Matrix.det_mul]
    _ = c ^ n * v := hU_det

/-! ### 2. Pointwise Generating Polynomial and Variational Update Identities -/

private lemma sphereFormContract_update_eq_of_orthonormal {n : ℕ}
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1)
    (f : Fin n → SpaceForm.EuclideanAmbient n)
    (hfθ : ∀ i, ⟪f i, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0)
    (hdet : Matrix.det (Matrix.of fun r c : Fin (n + 1) ↦
      (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n)
        (θ : SpaceForm.EuclideanAmbient n) f c) r) = 1)
    (v₀ v₁ : SpaceForm.DeSitterAmbient n)
    (L₁ L₂ : SpaceForm.EuclideanAmbient n →ₗ[ℝ] SpaceForm.DeSitterAmbient n) :
    ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
        ∑ m : Fin n, det2 v₀ v₁
          (Function.update (fun r ↦ L₁ (EuclideanSpace.single (j.succAbove r) 1)) m
            (L₂ (EuclideanSpace.single (j.succAbove m) 1))) =
      ∑ m : Fin n, det2 v₀ v₁ (Function.update (fun i ↦ L₁ (f i)) m (L₂ (f m))) := by
  have hdet2_deriv : ∀ (a b : Fin n → SpaceForm.DeSitterAmbient n),
      HasDerivAt (fun ε : ℝ ↦ det2 v₀ v₁ (fun i ↦ a i + ε • b i))
        (∑ m : Fin n, det2 v₀ v₁ (Function.update a m (b m))) 0 := by
    intro a b
    have hline : ∀ ε : ℝ, det2 v₀ v₁ (fun i ↦ a i + ε • b i) =
        ∑ S : Finset (Fin n), ε ^ S.card *
          det2 v₀ v₁ (fun i ↦ if i ∈ S then b i else a i) := by
      intro ε
      have hexp : ∀ (s : Finset (Fin n)) (u : Fin n → SpaceForm.DeSitterAmbient n),
          det2 v₀ v₁ (fun i ↦ if i ∈ s then a i + ε • b i else u i) =
            ∑ t ∈ s.powerset, ε ^ t.card *
              det2 v₀ v₁ (fun i ↦ if i ∈ t then b i else if i ∈ s then a i else u i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro u; simp
        | insert x s hx ih =>
          intro u
          have hupd : (fun i ↦ if i ∈ insert x s then a i + ε • b i else u i) =
              Function.update (fun i ↦ if i ∈ s then a i + ε • b i else u i) x
                (a x + ε • b x) := funext fun i ↦ by
            by_cases hi : i = x
            · subst hi; simp
            · simp [hi]
          have hadd : det2 v₀ v₁ (Function.update
              (fun i ↦ if i ∈ s then a i + ε • b i else u i) x (a x + ε • b x)) =
              det2 v₀ v₁ (Function.update
                (fun i ↦ if i ∈ s then a i + ε • b i else u i) x (a x)) +
              ε * det2 v₀ v₁ (Function.update
                (fun i ↦ if i ∈ s then a i + ε • b i else u i) x (b x)) := by
            simp only [det2_def]
            have hcons : ∀ w : SpaceForm.DeSitterAmbient n,
                Fin.cons (α := fun _ ↦ SpaceForm.DeSitterAmbient n) v₀
                  (Fin.cons (α := fun _ ↦ SpaceForm.DeSitterAmbient n) v₁ (Function.update
                    (fun i ↦ if i ∈ s then a i + ε • b i else u i) x w)) =
                Function.update
                  (Fin.cons (α := fun _ ↦ SpaceForm.DeSitterAmbient n) v₀
                    (Fin.cons (α := fun _ ↦ SpaceForm.DeSitterAmbient n) v₁
                      (fun i ↦ if i ∈ s then a i + ε • b i else u i))) x.succ.succ w := fun w ↦ by
              funext k
              refine Fin.cases ?_ (fun k' ↦ Fin.cases ?_ (fun i ↦ ?_) k') k
              · simp [Function.update, (Fin.succ_ne_zero _).symm]
              · have hne1 : (Fin.succ (0 : Fin (n + 1))) ≠ x.succ.succ := by
                  intro h; exact (Fin.succ_ne_zero x) (Fin.succ_injective _ h).symm
                simp only [Fin.cons_succ, Fin.cons_zero]
                rw [Function.update_of_ne hne1]
                simp
              · by_cases hi : i = x
                · subst hi; simp [Function.update]
                · have hne2 : i.succ.succ ≠ x.succ.succ := fun h ↦
                    hi (Fin.succ_injective _ (Fin.succ_injective _ h))
                  simp only [Fin.cons_succ]
                  rw [Function.update_of_ne hi, Function.update_of_ne hne2]
                  simp
            rw [hcons, hcons, hcons, (ambientDet n).map_update_add,
              (ambientDet n).map_update_smul, smul_eq_mul]
          rw [hupd, hadd]
          have hu1 : Function.update (fun i ↦ if i ∈ s then a i + ε • b i else u i) x (a x) =
              fun i ↦ if i ∈ s then a i + ε • b i else Function.update u x (a x) i :=
            funext fun i ↦ by
              by_cases hi : i = x
              · subst hi; simp [hx]
              · simp [hi]
          have hu2 : Function.update (fun i ↦ if i ∈ s then a i + ε • b i else u i) x (b x) =
              fun i ↦ if i ∈ s then a i + ε • b i else Function.update u x (b x) i :=
            funext fun i ↦ by
              by_cases hi : i = x
              · subst hi; simp [hx]
              · simp [hi]
          have hdisj : Disjoint s.powerset (s.powerset.image (insert x)) := by
            rw [Finset.disjoint_left]
            intro t ht1 ht2
            rw [Finset.mem_image] at ht2
            rcases ht2 with ⟨t', _, rfl⟩
            exact hx (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self x t'))
          have hinj : Set.InjOn (insert x) (s.powerset : Set (Finset (Fin n))) := by
            intro t₁ ht₁ t₂ ht₂ heq
            have h1 : x ∉ t₁ := fun h ↦ hx (Finset.mem_powerset.mp ht₁ h)
            have h2 : x ∉ t₂ := fun h ↦ hx (Finset.mem_powerset.mp ht₂ h)
            have h3 := congrArg (fun t ↦ t.erase x) heq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h3
          rw [hu1, hu2, ih, ih, Finset.powerset_insert,
            Finset.sum_union hdisj, Finset.sum_image hinj, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hxt : x ∉ t := fun h ↦ hx (Finset.mem_powerset.mp ht h)
            congr 2; funext i; by_cases hi : i = x
            · subst hi; simp [hxt]
            · simp [hi]
          · refine Finset.sum_congr rfl fun t ht ↦ ?_
            have hxt : x ∉ t := fun h ↦ hx (Finset.mem_powerset.mp ht h)
            rw [Finset.card_insert_of_notMem hxt, pow_succ', mul_assoc]
            refine congrArg (ε * ·)
              (congrArg (ε ^ t.card * ·) (congrArg (det2 v₀ v₁) (funext fun i ↦ ?_)))
            by_cases hi : i = x
            · subst hi; simp [hxt, hx]
            · simp [hi]
      simpa using hexp Finset.univ a
    have hsum_d : HasDerivAt
        (fun ε : ℝ ↦ ∑ S : Finset (Fin n), ε ^ S.card *
          det2 v₀ v₁ (fun i ↦ if i ∈ S then b i else a i))
        (∑ S : Finset (Fin n),
          ((S.card : ℝ) * (0 : ℝ) ^ (S.card - 1)) *
            det2 v₀ v₁ (fun i ↦ if i ∈ S then b i else a i)) 0 :=
      HasDerivAt.fun_sum fun S _ ↦ (hasDerivAt_pow S.card (0 : ℝ)).mul_const _
    refine (hsum_d.congr_of_eventuallyEq (Filter.Eventually.of_forall hline)).congr_deriv ?_
    have hcard1 : ∀ S : Finset (Fin n),
        ((S.card : ℝ) * (0 : ℝ) ^ (S.card - 1)) *
          det2 v₀ v₁ (fun i ↦ if i ∈ S then b i else a i) =
        if S.card = 1 then det2 v₀ v₁ (fun i ↦ if i ∈ S then b i else a i) else 0 := by
      intro S
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · simp [h0]
      · rcases eq_or_ne S.card 1 with h1 | hne1
        · simp [h1]
        · have hge2 : 0 < S.card - 1 := by omega
          simp [hne1, zero_pow hge2.ne']
    simp_rw [hcard1, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun m _ ↦ ({m} : Finset (Fin n)))
      (fun m _ ↦ by simp) (fun m₁ _ m₂ _ h ↦ Finset.singleton_injective h)
      (fun S hS ↦ by
        rw [Finset.mem_filter] at hS
        obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hS.2
        exact ⟨m, Finset.mem_univ m, rfl⟩)
      (fun m _ ↦ by
        congr 1; funext i; by_cases hi : i = m
        · subst hi; simp
        · simp [hi])
  have hEq : ∀ ε : ℝ,
      det2 v₀ v₁ (fun i ↦ (L₁ + ε • L₂) (f i)) =
        sphereFormContract (θ : SpaceForm.EuclideanAmbient n) v₀ v₁
          (fun j ↦ (L₁ + ε • L₂) (EuclideanSpace.single j 1)) := fun ε ↦
    (sphereFormContract_eq_det2_of_orthonormal θ f hfθ hdet v₀ v₁ (L₁ + ε • L₂)).symm
  have hLHS : HasDerivAt
      (fun ε : ℝ ↦ sphereFormContract (θ : SpaceForm.EuclideanAmbient n) v₀ v₁
        (fun j ↦ (L₁ + ε • L₂) (EuclideanSpace.single j 1)))
      (∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
        ∑ m : Fin n, det2 v₀ v₁
          (Function.update (fun r ↦ L₁ (EuclideanSpace.single (j.succAbove r) 1)) m
            (L₂ (EuclideanSpace.single (j.succAbove m) 1)))) 0 := by
    simp_rw [sphereFormContract_def]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    exact (hdet2_deriv (fun r ↦ L₁ (EuclideanSpace.single (j.succAbove r) 1))
      (fun r ↦ L₂ (EuclideanSpace.single (j.succAbove r) 1))).const_mul _
  have hRHS : HasDerivAt
      (fun ε : ℝ ↦ det2 v₀ v₁ (fun i ↦ (L₁ + ε • L₂) (f i)))
      (∑ m : Fin n, det2 v₀ v₁ (Function.update (fun i ↦ L₁ (f i)) m (L₂ (f m)))) 0 :=
    hdet2_deriv (fun i ↦ L₁ (f i)) (fun i ↦ L₂ (f i))
  exact (hLHS.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)).unique hRHS

private lemma exists_dsExt_frame_weingarten {n : ℕ} (hn : 1 ≤ n)
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) :
    ∃ (f : Fin n → SpaceForm.EuclideanAmbient n)
      (W : Module.End ℝ (EuclideanSpace ℝ (Fin n)))
      (hSymm : W.IsSymmetric)
      (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] SpaceForm.DeSitterAmbient n)
      (e : Fin n → EuclideanSpace ℝ (Fin n)),
      (∀ i, ⟪f i, (θ : SpaceForm.EuclideanAmbient n)⟫ = 0) ∧
      (∀ i j, ⟪f i, f j⟫ = if i = j then 1 else 0) ∧
      Matrix.det (Matrix.of fun r c : Fin (n + 1) ↦
        (Fin.cons (α := fun _ ↦ SpaceForm.EuclideanAmbient n)
          (θ : SpaceForm.EuclideanAmbient n) f c) r) = 1 ∧
      SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ =
        hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) ∧
      (∀ i, A (e i) = fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) (f i)) ∧
      (∀ i, A (W (e i)) = fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n) (f i)) := by
  obtain ⟨f, hfθ, hfor, hdet⟩ := exists_posOriented_orthFrame hn θ
  have hrad : SpaceForm.deSitterRadialHeight (SpaceForm.deSitterCoordSlab ρ) = ρ :=
    funext fun ψ ↦ SpaceForm.deSitterRadialHeight_coordSlab (fun χ ↦ (hρ.2 χ).1.le) ψ
  have hEx : ∃ φ, SpaceForm.IsDeSitterGraphChart
      (SpaceForm.deSitterRadialHeight (SpaceForm.deSitterCoordSlab ρ)) θ φ := by
    rw [hrad]; exact exists_isDeSitterGraphChart hρ θ
  obtain ⟨φ, hφ_slab, hSymm_slab, heig⟩ :=
    SpaceForm.deSitterPrincipalCurvatures_spec (SpaceForm.deSitterCoordSlab ρ) θ hEx
  have hφ : SpaceForm.IsDeSitterGraphChart ρ θ φ := hrad ▸ hφ_slab
  obtain ⟨L, hLθ, hLinj, _, hW_int⟩ := dsExt_weingarten_intertwine hρ θ hφ
  let W : Module.End ℝ (EuclideanSpace ℝ (Fin n)) :=
    SpaceForm.lorentzWeingarten φ (SpaceForm.deSitterGraphUnitNormal ρ θ)
  have hWeq : SpaceForm.lorentzWeingarten φ
      (SpaceForm.deSitterGraphUnitNormal
        (SpaceForm.deSitterRadialHeight (SpaceForm.deSitterCoordSlab ρ)) θ) = W := by
    rw [hrad]
  have hSymm : W.IsSymmetric := hWeq ▸ hSymm_slab
  have heig' : SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ =
      hSymm.eigenvalues (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) := by
    rw [heig]; congr 1
  let θorth : Submodule ℝ (SpaceForm.EuclideanAmbient n) :=
    (ℝ ∙ (θ : SpaceForm.EuclideanAmbient n))ᗮ
  have hθn : ‖(θ : SpaceForm.EuclideanAmbient n)‖ = 1 := norm_eq_of_mem_sphere θ
  have hθne : (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := by intro h0; simp [h0] at hθn
  have hdim_orth : Module.finrank ℝ θorth = n := by
    have h := (ℝ ∙ (θ : SpaceForm.EuclideanAmbient n)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hθne, finrank_euclideanSpace_fin] at h
    change 1 + Module.finrank ℝ θorth = n + 1 at h
    omega
  let Lsub : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] θorth :=
    L.codRestrict θorth (fun v ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hLθ v))
  have hLsub_inj : Function.Injective Lsub := fun u v h ↦
    hLinj (congrArg Subtype.val h)
  have hLsub_surj : Function.Surjective Lsub := by
    have hbij := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Lsub)
      (by rw [finrank_euclideanSpace_fin, hdim_orth] :
        Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ θorth)
    exact hbij.mp hLsub_inj
  have hf_mem : ∀ i : Fin n, f i ∈ θorth := fun i ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hfθ i)
  choose e he using fun i : Fin n ↦ hLsub_surj ⟨f i, hf_mem i⟩
  have hLe : ∀ i : Fin n, L (e i) = f i := fun i ↦ congrArg Subtype.val (he i)
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] SpaceForm.DeSitterAmbient n :=
    (fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n)).toLinearMap.comp L
  refine ⟨f, W, hSymm, A, e, hfθ, hfor, hdet, heig', ?_, ?_⟩
  · intro i; simp [A, hLe i]
  · intro i; simp [A, W, ← hW_int (e i), hLe i]

private lemma fderiv_dsExtZ_apply {n : ℕ}
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) (s : ℝ)
    (v : SpaceForm.EuclideanAmbient n) :
    fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) v =
      fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) v +
        s • fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n) v := by
  have hθne : (θ : SpaceForm.EuclideanAmbient n) ≠ 0 := by
    intro h0; have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
  have hdY := ((contDiffOn_dsExtY hρ).differentiableOn (by simp) _ hθne).differentiableAt
    (isOpen_ne.mem_nhds hθne) |>.hasFDerivAt
  have hdN := ((contDiffOn_dsExtNu hρ).differentiableOn (by simp) _ hθne).differentiableAt
    (isOpen_ne.mem_nhds hθne) |>.hasFDerivAt
  have hZ : HasFDerivAt (dsExtZ ρ s)
      (fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) +
        s • fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n))
      (θ : SpaceForm.EuclideanAmbient n) := hdY.add (hdN.const_smul s)
  simp [hZ.fderiv]

/-- Generating polynomial identity for the normal parallel map
$\tilde{Z}_s = \tilde{Y} + s\,\tilde{\nu}$ of a smooth spacelike de Sitter graph. -/
theorem sphereFormContract_dsExtZ_eq {n : ℕ} (hn : 1 ≤ n)
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) (s : ℝ) :
    sphereFormContract (θ : SpaceForm.EuclideanAmbient n)
        (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
        (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
        (fun j ↦ fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n)
          (EuclideanSpace.single j 1)) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * s ^ k *
        normElemSymm k
          (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ)) *
        (Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ) := by
  obtain ⟨f, W, hSymm, A, e, hfθ, hfor, hdet, heig, hAe, hAWe⟩ :=
    exists_dsExt_frame_weingarten hn hρ θ
  have hstep := sphereFormContract_eq_det2_of_orthonormal θ f hfθ hdet
    (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n)) (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
    (fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n)).toLinearMap
  change sphereFormContract (θ : SpaceForm.EuclideanAmbient n)
      (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
      (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
      (fun j ↦ fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n)
        (EuclideanSpace.single j 1)) =
    det2 (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
      (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
      (fun i ↦ fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) (f i)) at hstep
  rw [hstep]
  have harg : (fun i : Fin n ↦
      fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) (f i)) =
      fun i ↦ A (e i) + s • A (W (e i)) := funext fun i ↦ by
    simp [fderiv_dsExtZ_apply hρ θ s (f i), hAe i, hAWe i]
  rw [harg, det2_comp_id_add_smul hSymm _ _ A e s, ← heig]
  congr 1
  simpa [hAe] using det2_dsExtY_orthonormal hρ θ f hfθ hfor hdet

/-- First variational $s$-derivative spherical contraction identity for a smooth spacelike de
Sitter graph. -/
theorem sum_sphereFormContract_update_dsExtNu_eq {n : ℕ} (hn : 1 ≤ n)
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) (s : ℝ) :
    ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
        ∑ m : Fin n, det2 (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
          (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
          (Function.update
            (fun r ↦ fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n)
              (EuclideanSpace.single (j.succAbove r) 1))
            m (fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n)
              (EuclideanSpace.single (j.succAbove m) 1))) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n : ℝ) - k) * s ^ k *
        normElemSymm (k + 1)
          (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ)) *
        (Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ) := by
  obtain ⟨f, W, hSymm, A, e, hfθ, hfor, hdet, heig, hAe, hAWe⟩ :=
    exists_dsExt_frame_weingarten hn hρ θ
  have hstep := sphereFormContract_update_eq_of_orthonormal θ f hfθ hdet
    (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n)) (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
    (fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n)).toLinearMap
    (fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n)).toLinearMap
  change ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
        ∑ m : Fin n, det2 (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
          (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
          (Function.update
            (fun r ↦ fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n)
              (EuclideanSpace.single (j.succAbove r) 1))
            m (fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n)
              (EuclideanSpace.single (j.succAbove m) 1))) =
      ∑ m : Fin n, det2 (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
        (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
        (Function.update (fun i ↦ fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) (f i))
          m (fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n) (f m))) at hstep
  rw [hstep]
  have harg : (fun i : Fin n ↦
      fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) (f i)) =
      fun i ↦ A (e i) + s • A (W (e i)) := funext fun i ↦ by
    simp [fderiv_dsExtZ_apply hρ θ s (f i), hAe i, hAWe i]
  have hupd : ∀ m : Fin n,
      fderiv ℝ (dsExtNu ρ) (θ : SpaceForm.EuclideanAmbient n) (f m) = A (W (e m)) :=
    fun m ↦ (hAWe m).symm
  simp_rw [harg, hupd]
  rw [sum_det2_update_comp_W hSymm _ _ A e s, ← heig]
  congr 1
  simpa [hAe] using det2_dsExtY_orthonormal hρ θ f hfθ hfor hdet

/-- Complementary Euler spherical contraction identity for a smooth spacelike de Sitter graph. -/
theorem smul_sum_sphereFormContract_update_dsExtY_eq {n : ℕ} (hn : 1 ≤ n)
    {ρ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1 → ℝ}
    (hρ : SpaceForm.IsSmoothDeSitterGraph ρ)
    (θ : Metric.sphere (0 : SpaceForm.EuclideanAmbient n) 1) (s : ℝ) :
    s * ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
        ∑ m : Fin n, det2 (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
          (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
          (Function.update
            (fun r ↦ fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n)
              (EuclideanSpace.single (j.succAbove r) 1))
            m (fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n)
              (EuclideanSpace.single (j.succAbove m) 1))) =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (k : ℝ) * s ^ k *
        normElemSymm (k - 1)
          (SpaceForm.deSitterPrincipalCurvatures (SpaceForm.deSitterCoordSlab ρ) θ)) *
        (Real.cosh (ρ θ) ^ n * SpaceForm.deSitterTilt ρ θ) := by
  obtain ⟨f, W, hSymm, A, e, hfθ, hfor, hdet, heig, hAe, hAWe⟩ :=
    exists_dsExt_frame_weingarten hn hρ θ
  have hstep := sphereFormContract_update_eq_of_orthonormal θ f hfθ hdet
    (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n)) (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
    (fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n)).toLinearMap
    (fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n)).toLinearMap
  change ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) * (θ : SpaceForm.EuclideanAmbient n) j *
        ∑ m : Fin n, det2 (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
          (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
          (Function.update
            (fun r ↦ fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n)
              (EuclideanSpace.single (j.succAbove r) 1))
            m (fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n)
              (EuclideanSpace.single (j.succAbove m) 1))) =
      ∑ m : Fin n, det2 (dsExtNu ρ (θ : SpaceForm.EuclideanAmbient n))
        (dsExtY ρ (θ : SpaceForm.EuclideanAmbient n))
        (Function.update (fun i ↦ fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) (f i))
          m (fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) (f m))) at hstep
  rw [hstep]
  have harg : (fun i : Fin n ↦
      fderiv ℝ (dsExtZ ρ s) (θ : SpaceForm.EuclideanAmbient n) (f i)) =
      fun i ↦ A (e i) + s • A (W (e i)) := funext fun i ↦ by
    simp [fderiv_dsExtZ_apply hρ θ s (f i), hAe i, hAWe i]
  have hupd : ∀ m : Fin n,
      fderiv ℝ (dsExtY ρ) (θ : SpaceForm.EuclideanAmbient n) (f m) = A (e m) :=
    fun m ↦ (hAe m).symm
  simp_rw [harg, hupd]
  rw [smul_sum_det2_update_comp_id hSymm _ _ A e s, ← heig]
  congr 1
  simpa [hAe] using det2_dsExtY_orthonormal hρ θ f hfθ hfor hdet

end PaperLib.SpaceForm
