module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.NoellStratify
public import Mathlib.Analysis.Calculus.VectorField

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Analytic.Inverse

/-!
# Local Cone Charts and Commuting Levi-Kernel Frames

Given a constant-rank stratum `M = st.Y \ st.YNext` of the Levi-degeneracy locus of a homogeneous
smooth plurisubharmonic polynomial `P` on `ℂ^n`, this module constructs:
1. A local real-analytic cone chart `χ(r, y) = r • ψ(y)` for `C(M) = (0, ∞) • M` with
   real-analytic left inverse `π` and exact tangent-space characterization.
2. A rational Cramer frame `X_a` for `V = T(C(M)) ∩ ker L_P` whose pullbacks `Y_a` to the chart
   domain are real-analytic and pairwise commuting (`[Y_a, Y_b] = 0`) by symmetry of third
   derivatives of `Q` and positive semidefiniteness of `H_Q`.

## Main declarations

* `Complex.leviRealMatrixPoly_mulVec_realJ`: `H_Q(x) (J v) = J (H_Q(x) v)`.
* `Complex.leviRealMatrixPoly_hom`: `(2k - 2)`-homogeneity of `H_Q`.
* `Complex.exists_local_cone_chart`: local real-analytic cone chart `χ` and left inverse `π`.
* `Complex.exists_commuting_levi_kernel_frame`: pairwise commuting real-analytic Levi-kernel frame.
-/

open Set Metric Filter Topology Matrix
open scoped BigOperators ContDiff

namespace Complex

public section

/-! ### Part 1: Real-analytic utilities and algebraic properties of `leviRealMatrixPoly` -/

/-- `Real.sqrt` is real-analytic at every strictly positive real number. -/
private lemma analyticAt_real_sqrt {c : ℝ} (hc : 0 < c) : AnalyticAt ℝ Real.sqrt c := by
  let r : ℝ := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  have hr2 : r ^ 2 = c := Real.sq_sqrt hc.le
  let sqFn : ℝ → ℝ := fun t ↦ t ^ 2
  have hsq_an : AnalyticAt ℝ sqFn r := analyticAt_id.pow 2
  have hder : HasStrictDerivAt sqFn (2 * r) r := by
    simpa [sqFn, pow_one] using hasStrictDerivAt_pow 2 r
  let L : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (2 * r) (mul_ne_zero two_ne_zero hr.ne'))
  have hL : HasStrictFDerivAt sqFn (L : ℝ →L[ℝ] ℝ) r := by
    convert hder.hasStrictFDerivAt using 1
    ext
    simp [L, smul_eq_mul]
  have hinv_an : AnalyticAt ℝ (hL.localInverse sqFn L r) c := by
    simpa [sqFn, hr2] using hL.analyticAt_localInverse hsq_an
  have hev : Real.sqrt =ᶠ[𝓝 c] hL.localInverse sqFn L r := by
    have hcont : ContinuousAt Real.sqrt c := Real.continuous_sqrt.continuousAt
    have hleft := hL.eventually_left_inverse
    filter_upwards [hcont.preimage_mem_nhds hleft, Ioi_mem_nhds hc] with y hy hy_pos
    have hsqy : sqFn (Real.sqrt y) = y := Real.sq_sqrt hy_pos.le
    simpa [hsqy] using hy.symm
  exact hinv_an.congr hev.symm

/-- Every real multivariate polynomial defines a real-analytic function at every point. -/
private lemma analyticAt_eval_mvPoly {N : ℕ} (p : MvPolynomial (Fin N) ℝ) (x : Fin N → ℝ) :
    AnalyticAt ℝ (fun y : Fin N → ℝ ↦ MvPolynomial.eval y p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticAt_const (𝕜 := ℝ) (v := a) (x := x))
  | add p q hp hq =>
    have heq : (fun y ↦ MvPolynomial.eval y (p + q)) =
        fun y ↦ MvPolynomial.eval y p + MvPolynomial.eval y q := by
      funext y; exact map_add _ _ _
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : (fun y ↦ MvPolynomial.eval y (p * MvPolynomial.X i)) =
        fun y ↦ MvPolynomial.eval y p * y i := by
      funext y; simp
    rw [heq]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt x)

/-- Evaluating a real polynomial matrix determinant is real-analytic. -/
private lemma analyticAt_matrix_det {d r : ℕ} {M : (Fin d → ℝ) → Matrix (Fin r) (Fin r) ℝ}
    {x : Fin d → ℝ} (hM : ∀ i j, AnalyticAt ℝ (fun y ↦ M y i j) x) :
    AnalyticAt ℝ (fun y ↦ (M y).det) x := by
  have heq : (fun y ↦ (M y).det) =
      fun y ↦ ∑ σ : Equiv.Perm (Fin r),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin r, M y (σ i) i := by
    funext y
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      AnalyticAt ℝ (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin r, M y (σ i) i) x := by
    intro σ
    have hprod : AnalyticAt ℝ (fun y ↦ ∏ i : Fin r, M y (σ i) i) x := by
      convert! Finset.analyticAt_fun_prod (Finset.univ : Finset (Fin r)) fun i _ ↦ hM (σ i) i
    rw [show (fun y ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin r, M y (σ i) i) =
        (fun _ : Fin d → ℝ ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ)) •
          (fun y ↦ ∏ i : Fin r, M y (σ i) i) by
      funext y; simp]
    exact analyticAt_const.smul hprod
  exact Finset.analyticAt_fun_sum (Finset.univ : Finset (Equiv.Perm (Fin r))) fun σ _ ↦ hterm σ

/-- Every entry of the adjugate of a real-analytic matrix family is real-analytic. -/
private lemma analyticAt_matrix_adjugate {d r : ℕ}
    {M : (Fin d → ℝ) → Matrix (Fin r) (Fin r) ℝ} {x : Fin d → ℝ}
    (hM : ∀ i j, AnalyticAt ℝ (fun y ↦ M y i j) x) (i j : Fin r) :
    AnalyticAt ℝ (fun y ↦ (M y).adjugate i j) x := by
  have heq : (fun y ↦ (M y).adjugate i j) =
      fun y ↦ (Matrix.updateRow (M y) j (Pi.single i 1)).det := by
    funext y; exact Matrix.adjugate_apply (M y) i j
  rw [heq]
  refine analyticAt_matrix_det fun a b ↦ ?_
  by_cases ha : a = j
  · subst ha
    have : (fun y ↦ Matrix.updateRow (M y) a (Pi.single i 1) a b) =
        fun _ ↦ (Pi.single i (1 : ℝ) : Fin r → ℝ) b := by
      funext y; simp
    rw [this]; exact analyticAt_const
  · have : (fun y ↦ Matrix.updateRow (M y) j (Pi.single i 1) a b) = fun y ↦ M y a b := by
      funext y; simp [Matrix.updateRow_ne ha]
    rw [this]; exact hM a b

/-- `H_Q(x)` commutes with `realJ n`: `H_Q(x) *ᵥ (J *ᵥ v) = J *ᵥ (H_Q(x) *ᵥ v)`. -/
theorem leviRealMatrixPoly_mulVec_realJ {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (x v : Fin (2 * n) → ℝ) :
    ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) *ᵥ (realJ n *ᵥ v) =
      realJ n *ᵥ (((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) *ᵥ v) := by
  let H : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    (leviRealMatrixPoly Q).map (MvPolynomial.eval x)
  let D : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
    Matrix.of fun a b ↦ MvPolynomial.eval x (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q))
  let J : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ := realJ n
  have hH_eq : H = D + Jᵀ * D * J := by
    ext a b
    simp only [H, D, J, Matrix.map_apply, leviRealMatrixPoly_apply, map_add, map_sum, map_mul,
      MvPolynomial.eval_C, Matrix.add_apply, Matrix.mul_apply, transpose_apply, of_apply,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  have hJJ : J * J = -1 := realJ_mul_realJ n
  have hJT : Jᵀ = -J := realJ_transpose n
  have hHJ : H * J = J * H := by
    calc H * J = (D + Jᵀ * D * J) * J := by rw [hH_eq]
      _ = D * J + (-J) * D * (J * J) := by rw [add_mul, hJT, Matrix.mul_assoc]
      _ = D * J + J * D := by rw [hJJ]; simp
      _ = J * D + (-(J * J)) * D * J := by rw [hJJ]; simp [add_comm]
      _ = J * D + J * ((-J) * D * J) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
      _ = J * H := by rw [hH_eq, mul_add, hJT]
  change H *ᵥ (J *ᵥ v) = J *ᵥ (H *ᵥ v)
  rw [Matrix.mulVec_mulVec, hHJ, ← Matrix.mulVec_mulVec]

/-- Homogeneity of `leviRealMatrixPoly Q`: if `P` is `(2k)`-homogeneous (`k ≥ 1`) and represented
by `Q`, then `H_Q(r • x) = r ^ (2 * k - 2) • H_Q(x)` for `r > 0`. -/
theorem leviRealMatrixPoly_hom {n k : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin n) → ℝ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    (hPQ : ∀ z, P z = MvPolynomial.eval (realCoordsCLE n z) Q)
    {r : ℝ} (hr : 0 < r) (x : Fin (2 * n) → ℝ) :
    (leviRealMatrixPoly Q).map (MvPolynomial.eval (r • x)) =
      r ^ (2 * k - 2) • ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) := by
  have hQ_hom : ∀ y : Fin (2 * n) → ℝ,
      MvPolynomial.eval (r • y) Q = r ^ (2 * k) * MvPolynomial.eval y Q := by
    intro y
    let z := (realCoordsCLE n).symm y
    have hy : realCoordsCLE n z = y := (realCoordsCLE n).apply_symm_apply y
    have hrz : realCoordsCLE n (r • z) = r • y := by rw [map_smul, hy]
    have hh := (isRealHomogeneous_iff.mp hP_hom) r hr.le z
    have hcast : (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast] at hh
    rw [← hrz, ← hPQ (r • z), hh, hPQ z, hy]
  have hp2 : ∀ a b : Fin (2 * n),
      MvPolynomial.eval (r • x) (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q)) =
        r ^ (2 * k - 2) *
          MvPolynomial.eval x (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q)) := by
    intro a b
    let F : (Fin (2 * n) → ℝ) → ℝ := fun y ↦ MvPolynomial.eval y Q
    let sc : (Fin (2 * n) → ℝ) →L[ℝ] (Fin (2 * n) → ℝ) :=
      r • ContinuousLinearMap.id ℝ (Fin (2 * n) → ℝ)
    have hcomp_eq : (fun y ↦ F (sc y)) = fun y ↦ r ^ (2 * k) * F y := funext hQ_hom
    have hF_sm : ContDiff ℝ ∞ F := contDiff_eval_mvPoly Q
    have hfd1 : ∀ y, fderiv ℝ (fun u ↦ F (sc u)) y = (fderiv ℝ F (sc y)).comp sc :=
      fun y ↦
        ((hF_sm.differentiable (by simp) (sc y)).hasFDerivAt.comp y sc.hasFDerivAt).fderiv
    have hfd1' : ∀ y, fderiv ℝ (fun u ↦ r ^ (2 * k) * F u) y =
        r ^ (2 * k) • fderiv ℝ F y := fun y ↦
      ((hF_sm.differentiable (by simp) y).hasFDerivAt.const_mul (r ^ (2 * k))).fderiv
    have hfd2_lhs : fderiv ℝ (fderiv ℝ (fun u ↦ F (sc u))) x (Pi.single a 1) (Pi.single b 1) =
        r ^ 2 * fderiv ℝ (fderiv ℝ F) (r • x) (Pi.single a 1) (Pi.single b 1) := by
      let compSc :=
        (ContinuousLinearMap.compL ℝ (Fin (2 * n) → ℝ) (Fin (2 * n) → ℝ) ℝ).flip sc
      have hdiff_fd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (sc x)) (sc x) :=
        ((hF_sm.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable
          (by simp) (sc x)).hasFDerivAt
      have hcomp2 := (compSc.hasFDerivAt.comp x (hdiff_fd.comp x sc.hasFDerivAt)).fderiv
      have hfun_eq :
          compSc ∘ fderiv ℝ F ∘ sc = fderiv ℝ (fun u ↦ F (sc u)) := by
        funext y; exact (hfd1 y).symm
      rw [← hfun_eq, hcomp2]
      simp [compSc, sc, sq, mul_assoc]
    have hfd2_rhs : fderiv ℝ (fderiv ℝ (fun u ↦ r ^ (2 * k) * F u)) x
          (Pi.single a 1) (Pi.single b 1) =
        r ^ (2 * k) * fderiv ℝ (fderiv ℝ F) x (Pi.single a 1) (Pi.single b 1) := by
      have hfun : fderiv ℝ (fun u ↦ r ^ (2 * k) * F u) =
          r ^ (2 * k) • fderiv ℝ F := funext hfd1'
      rw [hfun]
      have hdiff_fd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
        ((hF_sm.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiable (by simp) x).hasFDerivAt
      rw [(hdiff_fd.const_smul (r ^ (2 * k))).fderiv]
      simp [smul_eq_mul]
    have heq2 : r ^ 2 * fderiv ℝ (fderiv ℝ F) (r • x) (Pi.single a 1) (Pi.single b 1) =
        r ^ (2 * k) * fderiv ℝ (fderiv ℝ F) x (Pi.single a 1) (Pi.single b 1) := by
      rw [← hfd2_lhs, ← hfd2_rhs, hcomp_eq]
    have hval1 : fderiv ℝ (fderiv ℝ F) (r • x) (Pi.single a 1) (Pi.single b 1) =
        MvPolynomial.eval (r • x) (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q)) := by
      rw [fderiv_fderiv_eval_mvPoly Q (r • x) (Pi.single a 1) (Pi.single b 1)]
      simp [Pi.single_apply, MvPolynomial.pderiv_comm]
    have hval2 : fderiv ℝ (fderiv ℝ F) x (Pi.single a 1) (Pi.single b 1) =
        MvPolynomial.eval x (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q)) := by
      rw [fderiv_fderiv_eval_mvPoly Q x (Pi.single a 1) (Pi.single b 1)]
      simp [Pi.single_apply, MvPolynomial.pderiv_comm]
    rw [hval1, hval2] at heq2
    have hpow : r ^ (2 * k) = r ^ 2 * r ^ (2 * k - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_assoc] at heq2
    exact mul_left_cancel₀ (pow_ne_zero 2 hr.ne') heq2
  ext a b
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, leviRealMatrixPoly_apply, map_add,
    map_sum, map_mul, MvPolynomial.eval_C, hp2]
  rw [mul_add]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

/-- Entrywise directional derivative of `leviRealMatrixPoly Q` at `x` along `u`. -/
private noncomputable def leviMatrixDeriv {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (x u : Fin (2 * n) → ℝ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun a b ↦
    ∑ k : Fin (2 * n),
      MvPolynomial.eval x (MvPolynomial.pderiv k (leviRealMatrixPoly Q a b)) * u k

/-- Derivative of `y ↦ H_Q(y) a b` along `u` equals `leviMatrixDeriv Q x u a b`. -/
private lemma hasFDerivAt_leviRealMatrixPoly_entry {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (x : Fin (2 * n) → ℝ) (a b : Fin (2 * n)) :
    HasFDerivAt (fun y ↦ ((leviRealMatrixPoly Q).map (MvPolynomial.eval y)) a b)
      (∑ k : Fin (2 * n),
        MvPolynomial.eval x (MvPolynomial.pderiv k (leviRealMatrixPoly Q a b)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) k) x := by
  simpa [Matrix.map_apply] using hasFDerivAt_eval_mvPoly (leviRealMatrixPoly Q a b) x

/-- First-variation lemma for PSD polynomial matrices: if `H_Q(y)` is PSD for all `y` and
`ξ, η ∈ ker H_Q(x)`, then `ξ · (D_b H_Q(x) *ᵥ η) = 0` for every direction `b`. -/
private lemma psd_dotProduct_leviMatrixDeriv_eq_zero {n : ℕ}
    {P : EuclideanSpace ℂ (Fin n) → ℝ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hPQ : ∀ z, P z = MvPolynomial.eval (realCoordsCLE n z) Q)
    (x b ξ η : Fin (2 * n) → ℝ)
    (hξ : ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) *ᵥ ξ = 0)
    (hη : ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) *ᵥ η = 0) :
    dotProduct ξ (leviMatrixDeriv Q x b *ᵥ η) = 0 := by
  have hdiag : ∀ w : Fin (2 * n) → ℝ,
      ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) *ᵥ w = 0 →
      dotProduct w (leviMatrixDeriv Q x b *ᵥ w) = 0 := by
    intro w hw
    let φ : ℝ → ℝ := fun t ↦
      dotProduct w (((leviRealMatrixPoly Q).map (MvPolynomial.eval (x + t • b))) *ᵥ w)
    have hmin : IsLocalMin φ 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      change φ 0 ≤ φ t
      have h0 : φ 0 = 0 := by simp [φ, hw]
      rw [h0]
      exact leviRealMatrixPoly_psd hP_psh hP_sm hPQ (x + t • b) w
    have hder : HasDerivAt φ (dotProduct w (leviMatrixDeriv Q x b *ᵥ w)) 0 := by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • b) b 0 :=
        (hasDerivAt_const_add_iff x).mpr (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const b)
      have hentry : ∀ i j : Fin (2 * n),
          HasDerivAt (fun t : ℝ ↦
              ((leviRealMatrixPoly Q).map (MvPolynomial.eval (x + t • b))) i j)
            (leviMatrixDeriv Q x b i j) 0 := fun i j ↦ by
        have hcomp := (hasFDerivAt_leviRealMatrixPoly_entry Q (x + (0 : ℝ) • b) i j).comp_hasDerivAt
          (0 : ℝ) hline
        simp only [zero_smul, add_zero] at hcomp
        have hval : (∑ k : Fin (2 * n),
            MvPolynomial.eval x (MvPolynomial.pderiv k (leviRealMatrixPoly Q i j)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) k) b =
            leviMatrixDeriv Q x b i j := by
          simp only [leviMatrixDeriv, of_apply, sum_apply, smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [hval] at hcomp
        exact hcomp
      have hφ_eq : φ = fun t ↦
          ∑ i : Fin (2 * n), w i * ∑ j : Fin (2 * n),
            ((leviRealMatrixPoly Q).map (MvPolynomial.eval (x + t • b))) i j * w j := by
        funext t; simp [φ, dotProduct, Matrix.mulVec]
      rw [hφ_eq]
      have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (2 * n))))
        fun i _ ↦ (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (2 * n))))
          fun j _ ↦ (hentry i j).mul_const (w j)).const_mul (w i)
      have hval : (∑ i : Fin (2 * n), w i * ∑ j : Fin (2 * n), leviMatrixDeriv Q x b i j * w j) =
          dotProduct w (leviMatrixDeriv Q x b *ᵥ w) := by
        simp [dotProduct, Matrix.mulVec]
      rw [hval] at hsum
      exact hsum
    have h0 := hmin.deriv_eq_zero
    rw [hder.deriv] at h0
    exact h0
  have hsym : (leviMatrixDeriv Q x b).IsSymm := by
    ext i j
    simp only [transpose_apply, leviMatrixDeriv, of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcomm : leviRealMatrixPoly Q j i = leviRealMatrixPoly Q i j := by
      simp only [leviRealMatrixPoly_apply]
      congr 1
      · exact MvPolynomial.pderiv_comm j i Q
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
        rw [MvPolynomial.pderiv_comm c d Q, mul_comm (realJ n d j)]
    rw [hcomm]
  have hsum_ker : ((leviRealMatrixPoly Q).map (MvPolynomial.eval x)) *ᵥ (ξ + η) = 0 := by
    rw [Matrix.mulVec_add, hξ, hη, add_zero]
  have h1 := hdiag ξ hξ
  have h2 := hdiag η hη
  have h3 := hdiag (ξ + η) hsum_ker
  have hsym_val : dotProduct η (leviMatrixDeriv Q x b *ᵥ ξ) =
      dotProduct ξ (leviMatrixDeriv Q x b *ᵥ η) := by
    calc dotProduct η (leviMatrixDeriv Q x b *ᵥ ξ)
        = dotProduct (η ᵥ* leviMatrixDeriv Q x b) ξ := dotProduct_mulVec _ _ _
      _ = dotProduct ((leviMatrixDeriv Q x b)ᵀ *ᵥ η) ξ := by rw [mulVec_transpose]
      _ = dotProduct (leviMatrixDeriv Q x b *ᵥ η) ξ := by rw [hsym]
      _ = dotProduct ξ (leviMatrixDeriv Q x b *ᵥ η) := dotProduct_comm _ _
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h1, h2, hsym_val] at h3
  linarith

/-- Third-derivative symmetry identity: for any `x, u, v, w : Fin (2 * n) → ℝ`,
`w · (D_v H_Q(x) *ᵥ u) - w · (D_u H_Q(x) *ᵥ v) = - u · (D_{J w} H_Q(x) *ᵥ (J v))`. -/
private lemma leviMatrixDeriv_involutivity_identity {n : ℕ} (Q : MvPolynomial (Fin (2 * n)) ℝ)
    (x u v w : Fin (2 * n) → ℝ) :
    dotProduct w (leviMatrixDeriv Q x v *ᵥ u) - dotProduct w (leviMatrixDeriv Q x u *ᵥ v) =
      -dotProduct u (leviMatrixDeriv Q x (realJ n *ᵥ w) *ᵥ (realJ n *ᵥ v)) := by
  let T : (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) → ℝ :=
    fun α β γ ↦
      ∑ k : Fin (2 * n), ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        MvPolynomial.eval x
          (MvPolynomial.pderiv k (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q))) *
          α k * β a * γ b
  have hT_sym12 : ∀ α β γ, T α β γ = T β α γ := fun α β γ ↦ by
    dsimp only [T]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    rw [MvPolynomial.pderiv_comm k a]; ring
  have hT_sym23 : ∀ α β γ, T α β γ = T α γ β := fun α β γ ↦ by
    dsimp only [T]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MvPolynomial.pderiv_comm a b]; ring
  have hT_neg3 : ∀ α β γ, T α β (-γ) = -T α β γ := fun α β γ ↦ by
    simp only [T, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hform : ∀ α β γ : Fin (2 * n) → ℝ,
      dotProduct β (leviMatrixDeriv Q x α *ᵥ γ) =
        T α β γ + T α (realJ n *ᵥ β) (realJ n *ᵥ γ) := by
    intro α β γ
    have hpderiv_entry : ∀ k a b : Fin (2 * n),
        MvPolynomial.eval x (MvPolynomial.pderiv k (leviRealMatrixPoly Q a b)) =
          MvPolynomial.eval x
            (MvPolynomial.pderiv k (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q))) +
          ∑ c : Fin (2 * n), ∑ d : Fin (2 * n),
            realJ n c a * realJ n d b *
              MvPolynomial.eval x
                (MvPolynomial.pderiv k (MvPolynomial.pderiv c (MvPolynomial.pderiv d Q))) := by
      intro k a b
      simp only [leviRealMatrixPoly_apply, map_add, map_sum, Derivation.leibniz,
        MvPolynomial.pderiv_C, smul_eq_mul, map_mul, MvPolynomial.eval_C,
        mul_zero, add_zero]
    simp only [dotProduct, Matrix.mulVec, leviMatrixDeriv, of_apply, hpderiv_entry]
    have hsplit : ∀ a b : Fin (2 * n),
        ∑ k : Fin (2 * n),
          (MvPolynomial.eval x
            (MvPolynomial.pderiv k (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q))) +
            ∑ c : Fin (2 * n), ∑ d : Fin (2 * n),
              realJ n c a * realJ n d b *
                MvPolynomial.eval x
                  (MvPolynomial.pderiv k (MvPolynomial.pderiv c (MvPolynomial.pderiv d Q)))) *
          α k =
        (∑ k, MvPolynomial.eval x
          (MvPolynomial.pderiv k (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q))) * α k) +
        (∑ k, ∑ c, ∑ d, realJ n c a * realJ n d b *
          MvPolynomial.eval x
            (MvPolynomial.pderiv k (MvPolynomial.pderiv c (MvPolynomial.pderiv d Q))) * α k) := by
      intro a b
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    simp_rw [hsplit, add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
    congr 1
    · dsimp only [T]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc ∑ a, ∑ b, ∑ k, β a * (MvPolynomial.eval x
              (MvPolynomial.pderiv k (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q))) *
              α k * γ b)
          = ∑ a, ∑ k, ∑ b, β a * (MvPolynomial.eval x
              (MvPolynomial.pderiv k (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q))) *
              α k * γ b) := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ k, ∑ a, ∑ b, MvPolynomial.eval x
              (MvPolynomial.pderiv k (MvPolynomial.pderiv a (MvPolynomial.pderiv b Q))) *
              α k * β a * γ b := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦
              Finset.sum_congr rfl fun b _ ↦ by ring
    · dsimp only [T]
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      have hswap5 : ∀ F : Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → Fin (2 * n) → ℝ,
          (∑ a, ∑ b, ∑ k, ∑ c, ∑ d, F a b k c d) = ∑ k, ∑ c, ∑ d, ∑ b, ∑ a, F a b k c d := by
        intro F
        calc (∑ a, ∑ b, ∑ k, ∑ c, ∑ d, F a b k c d)
            = ∑ a, ∑ k, ∑ b, ∑ c, ∑ d, F a b k c d :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k, ∑ a, ∑ b, ∑ c, ∑ d, F a b k c d := Finset.sum_comm
          _ = ∑ k, ∑ a, ∑ c, ∑ b, ∑ d, F a b k c d :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k, ∑ c, ∑ a, ∑ b, ∑ d, F a b k c d :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k, ∑ c, ∑ a, ∑ d, ∑ b, F a b k c d :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k, ∑ c, ∑ d, ∑ a, ∑ b, F a b k c d :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k, ∑ c, ∑ d, ∑ b, ∑ a, F a b k c d :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap5]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun c _ ↦
        Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦
          Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hform v w u, hform u w v, hform (realJ n *ᵥ w) u (realJ n *ᵥ v)]
  have hJJ : realJ n *ᵥ (realJ n *ᵥ v) = -v := by
    rw [Matrix.mulVec_mulVec, realJ_mul_realJ, Matrix.neg_mulVec, Matrix.one_mulVec]
  rw [hJJ, hT_neg3]
  have h1 : T v w u = T u w v := by rw [hT_sym12 v w u, hT_sym23 w v u, hT_sym12 w u v]
  have h2 : T (realJ n *ᵥ w) u (realJ n *ᵥ v) = T u (realJ n *ᵥ w) (realJ n *ᵥ v) :=
    hT_sym12 _ _ _
  have h3 : T (realJ n *ᵥ w) (realJ n *ᵥ u) v = T v (realJ n *ᵥ w) (realJ n *ᵥ u) := by
    rw [hT_sym23, hT_sym12, hT_sym23]
  linarith

/-! ### Part 2: Step A — Local real-analytic cone chart `χ` and tangent space -/

/-- Local real-analytic cone chart `χ(u) = (u 0) • ψ(tail u)` for the cone `C(M)` over a
`LeviStratum` `M = st.Y \ st.YNext`, together with its real-analytic left inverse `π` and the
exact tangent-space characterization `A_cone(ψ(tail u)) *ᵥ v = 0 ↔ v = Dχ(u)(Dπ(χ u) v)`. -/
theorem exists_local_cone_chart {n : ℕ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (st : LeviStratum n Q) {x₀ : Fin (2 * n) → ℝ} (hx₀ : x₀ ∈ st.Y \ st.YNext) :
    ∃ (d_S : ℕ) (r_χ r_π : ℝ)
      (u₀ : Fin (d_S + 1) → ℝ)
      (ψ : (Fin d_S → ℝ) → (Fin (2 * n) → ℝ))
      (χ : (Fin (d_S + 1) → ℝ) → (Fin (2 * n) → ℝ))
      (π : (Fin (2 * n) → ℝ) → (Fin (d_S + 1) → ℝ)),
      0 < r_χ ∧ 0 < r_π ∧
      u₀ 0 = 1 ∧
      ψ (fun i ↦ u₀ i.succ) = x₀ ∧
      χ u₀ = x₀ ∧
      (∀ u, χ u = u 0 • ψ (fun i ↦ u i.succ)) ∧
      AnalyticOnNhd ℝ ψ (ball (fun i ↦ u₀ i.succ) r_χ) ∧
      AnalyticOnNhd ℝ χ (ball u₀ r_χ) ∧
      AnalyticOnNhd ℝ π (ball x₀ r_π) ∧
      (∀ u ∈ ball u₀ r_χ,
        0 < u 0 ∧ ψ (fun i ↦ u i.succ) ∈ st.Y \ st.YNext ∧
        χ u ∈ ball x₀ r_π ∧ π (χ u) = u) ∧
      (∀ u ∈ ball u₀ r_χ, ∀ v : Fin (2 * n) → ℝ,
        ((coneGradMatrix st.f).map (MvPolynomial.eval (ψ (fun i ↦ u i.succ)))) *ᵥ v = 0 ↔
          v = fderiv ℝ χ u (fderiv ℝ π (χ u) v)) := by
  classical
  let DepType := {j : Fin (2 * n) // j ∈ st.SDep}
  let FreeType := {j : Fin (2 * n) // j ∉ st.SDep}
  let d_D : ℕ := Fintype.card DepType
  let d_S : ℕ := Fintype.card FreeType
  let eDep : Fin d_D ≃ DepType := (Fintype.equivFin DepType).symm
  let eFree : Fin d_S ≃ FreeType := (Fintype.equivFin FreeType).symm
  -- Assemble a vector in `ℝ^{2n}` from free coordinates `y : Fin d_S → ℝ` and dependent
  -- coordinates `w : Fin d_D → ℝ`.
  let assembleCLM : ((Fin d_S → ℝ) × (Fin d_D → ℝ)) →L[ℝ] (Fin (2 * n) → ℝ) :=
    ContinuousLinearMap.pi fun k ↦
      if hk : k ∈ st.SDep then
        (ContinuousLinearMap.proj (R := ℝ) (eDep.symm ⟨k, hk⟩)).comp
          (ContinuousLinearMap.snd ℝ (Fin d_S → ℝ) (Fin d_D → ℝ))
      else
        (ContinuousLinearMap.proj (R := ℝ) (eFree.symm ⟨k, hk⟩)).comp
          (ContinuousLinearMap.fst ℝ (Fin d_S → ℝ) (Fin d_D → ℝ))
  have hassemble_dep : ∀ y w (a : Fin d_D), assembleCLM (y, w) (eDep a).1 = w a := by
    intro y w a
    have hm : (eDep a).1 ∈ st.SDep := (eDep a).2
    simp only [assembleCLM, ContinuousLinearMap.pi_apply, hm, ↓reduceDIte,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.proj_apply]
    have heq : (⟨(eDep a).1, hm⟩ : DepType) = eDep a := Subtype.ext rfl
    rw [heq, eDep.symm_apply_apply]
  have hassemble_free : ∀ y w (b : Fin d_S), assembleCLM (y, w) (eFree b).1 = y b := by
    intro y w b
    have hm : (eFree b).1 ∉ st.SDep := (eFree b).2
    simp only [assembleCLM, ContinuousLinearMap.pi_apply, hm, ↓reduceDIte,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.proj_apply]
    have heq : (⟨(eFree b).1, hm⟩ : FreeType) = eFree b := Subtype.ext rfl
    rw [heq, eFree.symm_apply_apply]
  let y₀ : Fin d_S → ℝ := fun b ↦ x₀ (eFree b).1
  let w₀ : Fin d_D → ℝ := fun a ↦ x₀ (eDep a).1
  have hassemble₀ : assembleCLM (y₀, w₀) = x₀ := by
    ext k
    by_cases hk : k ∈ st.SDep
    · have := hassemble_dep y₀ w₀ (eDep.symm ⟨k, hk⟩)
      simpa [w₀] using this
    · have := hassemble_free y₀ w₀ (eFree.symm ⟨k, hk⟩)
      simpa [y₀] using this
  -- Defining map `F(y, w) = (f_j (assembleCLM (y, w)))_j`.
  let F : ((Fin d_S → ℝ) × (Fin d_D → ℝ)) → (Fin d_D → ℝ) :=
    fun p a ↦ MvPolynomial.eval (assembleCLM p) (st.f (eDep a))
  have hF_an : ∀ p, AnalyticAt ℝ F p := fun p ↦ by
    rw [analyticAt_pi_iff]
    intro a
    exact (analyticAt_eval_mvPoly (st.f (eDep a)) (assembleCLM p)).comp
      (assembleCLM.analyticAt p)
  have hF0 : F (y₀, w₀) = 0 := by
    ext a
    simp only [F, hassemble₀, Pi.zero_apply]
    exact st.hf_zero (eDep a) x₀ hx₀.1
  have hF_strict : HasStrictFDerivAt F (fderiv ℝ F (y₀, w₀)) (y₀, w₀) :=
    (hF_an (y₀, w₀)).hasStrictFDerivAt
  -- Partial derivative in `w` at `(y₀, w₀)` is diagonal with nonzero entries `st.hjac_diag`.
  let diagVal : Fin d_D → ℝ := fun a ↦
    MvPolynomial.eval x₀ (MvPolynomial.pderiv (eDep a).1 (st.f (eDep a)))
  have hdiag_ne : ∀ a : Fin d_D, diagVal a ≠ 0 := fun a ↦ st.hjac_diag x₀ hx₀ (eDep a)
  let diagCLE : (Fin d_D → ℝ) ≃L[ℝ] (Fin d_D → ℝ) :=
    ContinuousLinearEquiv.piCongrRight fun a ↦
      ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (diagVal a) (hdiag_ne a))
  have hF_inr : (fderiv ℝ F (y₀, w₀)).comp
      (ContinuousLinearMap.inr ℝ (Fin d_S → ℝ) (Fin d_D → ℝ)) =
      (diagCLE : (Fin d_D → ℝ) →L[ℝ] (Fin d_D → ℝ)) := by
    have hcomp_deriv : HasFDerivAt (fun w ↦ F (y₀, w))
        ((fderiv ℝ F (y₀, w₀)).comp (ContinuousLinearMap.inr ℝ _ _)) w₀ :=
      hF_strict.hasFDerivAt.comp w₀ (hasFDerivAt_prodMk_right y₀ w₀)
    ext v a
    have hcoord := ((ContinuousLinearMap.proj (R := ℝ) a).hasFDerivAt.comp w₀ hcomp_deriv)
    have hcoord_eq : (fun w ↦ F (y₀, w) a) =
        (fun z ↦ MvPolynomial.eval z (st.f (eDep a))) ∘ (fun w ↦ assembleCLM (y₀, w)) := rfl
    have hinr_ass : HasFDerivAt (fun w ↦ assembleCLM (y₀, w))
        (assembleCLM.comp (ContinuousLinearMap.inr ℝ _ _)) w₀ :=
      assembleCLM.hasFDerivAt.comp w₀ (hasFDerivAt_prodMk_right y₀ w₀)
    have hpoly_der := (hasFDerivAt_eval_mvPoly (st.f (eDep a)) x₀)
    rw [← hassemble₀] at hpoly_der
    have hcoord2 := hpoly_der.comp w₀ hinr_ass
    have huniq := hcoord.unique hcoord2
    have hv := congrArg (fun L ↦ L v) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      sum_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.inr_apply] at hv
    have hass0v : ∀ k : Fin (2 * n),
        assembleCLM (0, v) k =
          if hk : k ∈ st.SDep then v (eDep.symm ⟨k, hk⟩) else 0 := fun k ↦ by
      by_cases hk : k ∈ st.SDep <;> simp [assembleCLM, hk]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, diagCLE,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.piCongrRight_apply,
      ContinuousLinearEquiv.unitsEquivAut_apply, Units.val_mk0]
    rw [hv, hassemble₀]
    change ∑ k : Fin (2 * n),
        MvPolynomial.eval x₀ (MvPolynomial.pderiv k (st.f (eDep a))) * assembleCLM (0, v) k =
      v a * diagVal a
    rw [Finset.sum_eq_single (eDep a).1]
    · rw [hassemble_dep, mul_comm]
    · intro k _ hk_ne
      by_cases hkS : k ∈ st.SDep
      · have hne_sub : eDep a ≠ ⟨k, hkS⟩ := fun heq ↦ hk_ne (congrArg Subtype.val heq).symm
        rw [st.hjac_offdiag x₀ hx₀ (eDep a) ⟨k, hkS⟩ hne_sub, zero_mul]
      · simp [hass0v k, hkS]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hinv : ((fderiv ℝ F (y₀, w₀)).comp
      (ContinuousLinearMap.inr ℝ (Fin d_S → ℝ) (Fin d_D → ℝ))).IsInvertible :=
    ⟨diagCLE, hF_inr.symm⟩
  let g_imp : (Fin d_S → ℝ) → (Fin d_D → ℝ) := hF_strict.implicitFunctionOfProdDomain hinv
  have hg_an0 : AnalyticAt ℝ g_imp y₀ :=
    hF_strict.analyticAt_implicitFunctionOfProdDomain hinv (hF_an (y₀, w₀))
  have hg0 : g_imp y₀ = w₀ :=
    eq_of_tendsto_nhds (hF_strict.tendsto_implicitFunctionOfProdDomain hinv)
  have hg_eq : ∀ᶠ y in 𝓝 y₀, F (y, g_imp y) = 0 := by
    simpa [hF0] using hF_strict.eventually_apply_implicitFunctionOfProdDomain hinv
  -- Define `ψ(y) = assembleCLM (y, g_imp y)` and `χ(u) = u 0 • ψ (tail u)`.
  let ψ : (Fin d_S → ℝ) → (Fin (2 * n) → ℝ) := fun y ↦ assembleCLM (y, g_imp y)
  have hψ0 : ψ y₀ = x₀ := by simp [ψ, hg0, hassemble₀]
  have hψ_an0 : AnalyticAt ℝ ψ y₀ :=
    (assembleCLM.analyticAt _).comp (analyticAt_id.prod hg_an0)
  let u₀ : Fin (d_S + 1) → ℝ := Fin.cons 1 y₀
  have hu₀0 : u₀ 0 = 1 := Fin.cons_zero _ _
  have hu₀_tail : (fun i : Fin d_S ↦ u₀ i.succ) = y₀ := by
    ext i; simp [u₀]
  let χ : (Fin (d_S + 1) → ℝ) → (Fin (2 * n) → ℝ) :=
    fun u ↦ u 0 • ψ (fun i ↦ u i.succ)
  have hχ0 : χ u₀ = x₀ := by simp [χ, hu₀0, hu₀_tail, hψ0]
  -- Left inverse `π(z) = (‖z‖_2, (z / ‖z‖_2)|_Free)`.
  let sqNorm : (Fin (2 * n) → ℝ) → ℝ := fun z ↦ ∑ i : Fin (2 * n), (z i) ^ 2
  have hsqNorm_an : ∀ z, AnalyticAt ℝ sqNorm z := fun z ↦ by
    exact Finset.analyticAt_fun_sum (Finset.univ : Finset (Fin (2 * n))) fun i _ ↦ by
      convert! ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt z).pow 2
  have hsqNorm0 : sqNorm x₀ = 1 := st.hsphere x₀ hx₀.1
  let rad : (Fin (2 * n) → ℝ) → ℝ := fun z ↦ Real.sqrt (sqNorm z)
  have hrad_an0 : AnalyticAt ℝ rad x₀ :=
    (analyticAt_real_sqrt (by linarith : (0 : ℝ) < sqNorm x₀)).comp (hsqNorm_an x₀)
  let π : (Fin (2 * n) → ℝ) → (Fin (d_S + 1) → ℝ) := fun z ↦
    Fin.cons (rad z) (fun b : Fin d_S ↦ (rad z)⁻¹ * z (eFree b).1)
  have hπ_an0 : AnalyticAt ℝ π x₀ := by
    rw [analyticAt_pi_iff]
    intro i
    refine Fin.cases ?_ (fun b ↦ ?_) i
    · simpa [π] using hrad_an0
    · have hinv_rad : AnalyticAt ℝ (fun z ↦ (rad z)⁻¹) x₀ :=
        (analyticAt_inv (by simp [rad, hsqNorm0] : rad x₀ ≠ 0)).comp hrad_an0
      rw [show (fun z ↦ π z (Fin.succ b)) =
          (fun z ↦ (rad z)⁻¹) • ⇑(ContinuousLinearMap.proj (R := ℝ) (eFree b).1) by
        funext z; simp [π]]
      exact hinv_rad.smul ((ContinuousLinearMap.proj (R := ℝ) (eFree b).1).analyticAt x₀)
  -- Find `r_π > 0` where `π` is analytic on `ball x₀ r_π`.
  obtain ⟨r_π, hr_π, hπ_an⟩ := Metric.eventually_nhds_iff_ball.mp
    ((isOpen_analyticAt ℝ π).mem_nhds hπ_an0)
  -- Find `r_χ > 0` where `ψ` is analytic, `ψ y ∈ Y \ YNext`, `u 0 > 0`, and `χ u ∈ ball x₀ r_π`
  have hh_ne : MvPolynomial.eval x₀ st.h ≠ 0 := fun h0 ↦
    hx₀.2 (st.hYNext_eq.symm ▸ ⟨hx₀.1, h0⟩)
  have hψ_mem_nhd : ∀ᶠ y in 𝓝 y₀, ψ y ∈ st.Y \ st.YNext := by
    have hh_cont : ContinuousAt (fun y ↦ MvPolynomial.eval (ψ y) st.h) y₀ :=
      ((contDiff_eval_mvPoly st.h).continuous.continuousAt).comp hψ_an0.continuousAt
    have hh_ne_nhd : ∀ᶠ y in 𝓝 y₀, MvPolynomial.eval (ψ y) st.h ≠ 0 :=
      hh_cont.eventually_ne (by rwa [hψ0])
    filter_upwards [hg_eq, hh_ne_nhd] with y hyF hyh
    have hyY : ψ y ∈ st.Y := (st.hCI (ψ y) hyh).mpr fun j ↦ by
      have := congrFun hyF (eDep.symm j)
      simpa [F, ψ] using this
    exact ⟨hyY, fun hnext ↦ hyh (st.hYNext_eq ▸ hnext).2⟩
  obtain ⟨r₁, hr₁, hr₁_prop⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.inter_mem ((isOpen_analyticAt ℝ ψ).mem_nhds hψ_an0) hψ_mem_nhd)
  have hχ_an0 : AnalyticAt ℝ χ u₀ := by
    let tailL : (Fin (d_S + 1) → ℝ) →L[ℝ] (Fin d_S → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) i.succ
    exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin (d_S + 1))).analyticAt u₀).smul
      (hψ_an0.comp_of_eq (tailL.analyticAt u₀) hu₀_tail)
  have hχ_in_ball : ∀ᶠ u in 𝓝 u₀, χ u ∈ ball x₀ r_π :=
    hχ_an0.continuousAt.preimage_mem_nhds (by rw [hχ0]; exact ball_mem_nhds x₀ hr_π)
  obtain ⟨r₂, hr₂, hr₂_prop⟩ := Metric.eventually_nhds_iff_ball.mp hχ_in_ball
  let r_χ : ℝ := min (min r₁ r₂) (1 / 2)
  have hr_χ : 0 < r_χ := lt_min (lt_min hr₁ hr₂) (by norm_num)
  have htail_mem : ∀ u ∈ ball u₀ r_χ, (fun i ↦ u i.succ) ∈ ball y₀ r₁ := by
    intro u hu
    rw [mem_ball, dist_pi_lt_iff hr₁]
    intro i
    have hlt := (dist_pi_lt_iff hr_χ).mp (mem_ball.mp hu) i.succ
    simp only [u₀, Fin.cons_succ] at hlt
    exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu0_pos : ∀ u ∈ ball u₀ r_χ, 0 < u 0 := fun u hu ↦ by
    have hlt := ((dist_pi_lt_iff hr_χ).mp (mem_ball.mp hu) 0).trans_le (min_le_right _ _)
    rw [hu₀0, Real.dist_eq, abs_lt] at hlt
    linarith
  have hψ_an : AnalyticOnNhd ℝ ψ (ball y₀ r_χ) := fun y hy ↦
    (hr₁_prop y (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hy)).1
  have hχ_an : AnalyticOnNhd ℝ χ (ball u₀ r_χ) := fun u hu ↦ by
    let tailL : (Fin (d_S + 1) → ℝ) →L[ℝ] (Fin d_S → ℝ) :=
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) i.succ
    have hmem : tailL u ∈ ball y₀ r₁ := htail_mem u hu
    exact ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin (d_S + 1))).analyticAt u).smul
      ((hr₁_prop _ hmem).1.comp (tailL.analyticAt u))
  have hπχ : ∀ u ∈ ball u₀ r_χ, π (χ u) = u := fun u hu ↦ by
    have hpos : 0 < u 0 := hu0_pos u hu
    have hmemM : ψ (fun i ↦ u i.succ) ∈ st.Y \ st.YNext := (hr₁_prop _ (htail_mem u hu)).2
    have hrad_val : rad (χ u) = u 0 := by
      have hsq : sqNorm (χ u) = (u 0) ^ 2 := by
        simp only [sqNorm, χ, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
          st.hsphere _ hmemM.1, mul_one]
      dsimp only [rad]; rw [hsq, Real.sqrt_sq hpos.le]
    ext i
    refine Fin.cases ?_ (fun b ↦ ?_) i
    · simp [π, hrad_val]
    · simp only [π, Fin.cons_succ, hrad_val, χ, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      exact hassemble_free (fun i ↦ u i.succ) (g_imp (fun i ↦ u i.succ)) b
  refine ⟨d_S, r_χ, r_π, u₀, ψ, χ, π, hr_χ, hr_π, hu₀0, by rw [hu₀_tail, hψ0], hχ0,
    fun _ ↦ rfl, by rwa [hu₀_tail], hχ_an, hπ_an, ?_, ?_⟩
  · intro u hu
    exact ⟨hu0_pos u hu, (hr₁_prop _ (htail_mem u hu)).2,
      hr₂_prop u (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu), hπχ u hu⟩
  · -- Tangent space characterization: `ker A_cone(ψ(tail u)) = range (fderiv ℝ χ u)`.
    intro u hu v
    have hpos : 0 < u 0 := hu0_pos u hu
    have hmemM : ψ (fun i ↦ u i.succ) ∈ st.Y \ st.YNext := (hr₁_prop _ (htail_mem u hu)).2
    have hχ_mem : χ u ∈ ball x₀ r_π :=
      hr₂_prop u (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hu)
    have hleft_inv : (fderiv ℝ π (χ u)).comp (fderiv ℝ χ u) =
        ContinuousLinearMap.id ℝ (Fin (d_S + 1) → ℝ) := by
      have hev : π ∘ χ =ᶠ[𝓝 u] id := by
        filter_upwards [isOpen_ball.mem_nhds hu] with u' hu'
        exact hπχ u' hu'
      have hd := (hπ_an (χ u) hχ_mem).differentiableAt.hasFDerivAt.comp u
        (hχ_an u hu).differentiableAt.hasFDerivAt
      exact (hd.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id u)
    have hDχ_inj : Function.Injective (fderiv ℝ χ u) := by
      intro w₁ w₂ hw
      have := congrArg (fderiv ℝ π (χ u)) hw
      have h1 := congrArg (fun L ↦ L w₁) hleft_inv
      have h2 := congrArg (fun L ↦ L w₂) hleft_inv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, this]
    -- Every `Dχ u w` lies in `ker (A_cone(ψ(tail u)))`.
    let x : Fin (2 * n) → ℝ := ψ (fun i ↦ u i.succ)
    let A : Matrix DepType (Fin (2 * n)) ℝ := (coneGradMatrix st.f).map (MvPolynomial.eval x)
    have hrange_le :
        LinearMap.range (fderiv ℝ χ u).toLinearMap ≤ LinearMap.ker A.mulVecLin := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      ext j
      -- Differentiate `z ↦ f j (z / ‖z‖_2)` along `χ` at `u`!
      let normMap : (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) := fun z ↦ (rad z)⁻¹ • z
      have hconst_zero : (fun u' ↦ MvPolynomial.eval (normMap (χ u')) (st.f j)) =ᶠ[𝓝 u]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hu] with u' hu'
        have hp' : 0 < u' 0 := hu0_pos u' hu'
        have hm' : ψ (fun i ↦ u' i.succ) ∈ st.Y \ st.YNext :=
          (hr₁_prop _ (htail_mem u' hu')).2
        have hrad' : rad (χ u') = u' 0 := by
          have hsq : sqNorm (χ u') = (u' 0) ^ 2 := by
            simp only [sqNorm, χ, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
              st.hsphere _ hm'.1, mul_one]
          dsimp only [rad]; rw [hsq, Real.sqrt_sq hp'.le]
        have hnm : normMap (χ u') = ψ (fun i ↦ u' i.succ) := by
          simp [normMap, hrad', χ, smul_smul, inv_mul_cancel₀ hp'.ne']
        rw [hnm]
        exact st.hf_zero j _ hm'.1
      have hsq_pos : 0 < sqNorm (χ u) := by
        have hsq : sqNorm (χ u) = (u 0) ^ 2 := by
          simp only [sqNorm, χ, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
            st.hsphere _ hmemM.1, mul_one]
        rw [hsq]; positivity
      have hrad_val : rad (χ u) = u 0 := by
        have hsq : sqNorm (χ u) = (u 0) ^ 2 := by
          simp only [sqNorm, χ, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
            st.hsphere _ hmemM.1, mul_one]
        dsimp only [rad]; rw [hsq, Real.sqrt_sq hpos.le]
      have hnm_val : normMap (χ u) = x := by
        simp [normMap, hrad_val, χ, x, smul_smul, inv_mul_cancel₀ hpos.ne']
      -- Compute `HasFDerivAt normMap` at `χ u = (u 0) • x`.
      have hsq_der : HasFDerivAt sqNorm
          (∑ k : Fin (2 * n),
            (2 * (χ u k)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) k) (χ u) := by
        have h := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (2 * n)))) fun k _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) k).hasFDerivAt
            (x := χ u)).pow 2
        refine h.congr_fderiv ?_
        ext z
        simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hrad_der : HasFDerivAt rad
          ((2 * rad (χ u))⁻¹ •
            ∑ k : Fin (2 * n), (2 * (χ u k)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) k) (χ u) :=
        (hsq_der.sqrt hsq_pos.ne').congr_fderiv (by
          ext z
          simp only [rad, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
          ring)
      have hinv_der : HasFDerivAt (fun z ↦ (rad z)⁻¹)
          ((-(rad (χ u) ^ 2)⁻¹) • ((2 * rad (χ u))⁻¹ •
            ∑ k : Fin (2 * n), (2 * (χ u k)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) k)) (χ u) :=
        ((hasDerivAt_inv (by rw [hrad_val]; exact hpos.ne')).hasFDerivAt.comp (χ u) hrad_der
          ).congr_fderiv (by
          ext z
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
            smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
          ring)
      have hnm_der := hinv_der.smul (hasFDerivAt_id (χ u))
      have hf_der : HasFDerivAt (fun y ↦ MvPolynomial.eval y (st.f j))
          (∑ k : Fin (2 * n),
            MvPolynomial.eval x (MvPolynomial.pderiv k (st.f j)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) k)
          (normMap (χ u)) := by
        rw [hnm_val]; exact hasFDerivAt_eval_mvPoly (st.f j) x
      have hcomp_der := (hf_der.comp (χ u) hnm_der).comp u
        (hχ_an u hu).differentiableAt.hasFDerivAt
      have hzero_der :
          HasFDerivAt (fun u' ↦ MvPolynomial.eval (normMap (χ u')) (st.f j))
            (0 : (Fin (d_S + 1) → ℝ) →L[ℝ] ℝ) u :=
        (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hconst_zero
      have h0 := congrArg (fun L ↦ L w) (hcomp_der.unique hzero_der)
      simp only [ContinuousLinearMap.comp_apply, zero_apply,
        sum_apply, smul_apply, ContinuousLinearMap.proj_apply, add_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Pi.add_apply, Pi.smul_apply, hrad_val, χ, x] at h0
      have hsimp : (u 0)⁻¹ * (A.mulVecLin (fderiv ℝ χ u w) j) = 0 := by
        let g : Fin (2 * n) → ℝ := fun k ↦
          MvPolynomial.eval (ψ (fun i ↦ u i.succ)) (MvPolynomial.pderiv k (st.f j))
        let xv : Fin (2 * n) → ℝ := ψ (fun i ↦ u i.succ)
        let vv : Fin (2 * n) → ℝ := fderiv ℝ χ u w
        have hdot : ∑ k : Fin (2 * n), 2 * (u 0 * xv k) * vv k =
            2 * u 0 * ∑ k : Fin (2 * n), xv k * vv k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
        have hrhs : ∑ k : Fin (2 * n), g k *
              ((u 0)⁻¹ * vv k + (-(u 0 ^ 2)⁻¹ *
                ((2 * u 0)⁻¹ * ∑ a : Fin (2 * n), 2 * (u 0 * xv a) * vv a)) *
                (u 0 * xv k)) =
            (u 0)⁻¹ * ∑ k : Fin (2 * n), g k * vv k -
              (u 0)⁻¹ * (∑ k : Fin (2 * n), g k * xv k) * ∑ a : Fin (2 * n), xv a * vv a := by
          rw [hdot]
          have hterm : ∀ k : Fin (2 * n),
              g k * ((u 0)⁻¹ * vv k + (-(u 0 ^ 2)⁻¹ * ((2 * u 0)⁻¹ *
                (2 * u 0 * ∑ a : Fin (2 * n), xv a * vv a))) * (u 0 * xv k)) =
              (u 0)⁻¹ * (g k * vv k) -
                (u 0)⁻¹ * (g k * xv k) * ∑ a : Fin (2 * n), xv a * vv a :=
            fun k ↦ by field_simp [hpos.ne']; ring
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        have hlhs : (u 0)⁻¹ * (A.mulVecLin (fderiv ℝ χ u w) j) =
            (u 0)⁻¹ * ∑ k : Fin (2 * n), g k * vv k -
              (u 0)⁻¹ * (∑ k : Fin (2 * n), g k * xv k) * ∑ a : Fin (2 * n), xv a * vv a := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.map_apply,
            coneGradMatrix_apply, map_sub, map_mul, map_sum, MvPolynomial.eval_X, x]
          change (u 0)⁻¹ * ∑ k : Fin (2 * n),
              (g k - (∑ a : Fin (2 * n), g a * xv a) * xv k) * vv k = _
          simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hlhs, ← hrhs]
        simpa [g, xv, vv, χ, id_eq] using h0
      exact (mul_eq_zero.mp hsimp).resolve_left (inv_ne_zero hpos.ne')
    -- Dimension equality `finrank (ker A) = d_S + 1 = finrank (range Dχ u)`.
    have hfin_range :
        Module.finrank ℝ (LinearMap.range (fderiv ℝ χ u).toLinearMap) = d_S + 1 := by
      rw [LinearMap.finrank_range_of_inj hDχ_inj, Module.finrank_pi, Fintype.card_fin]
    have hfin_ker : Module.finrank ℝ (LinearMap.ker A.mulVecLin) ≤ d_S + 1 := by
      -- Map `v ∈ ker A` to `(x · v, v|_Free) ∈ ℝ × (Fin d_S → ℝ)` and show injectivity!
      let φ : LinearMap.ker A.mulVecLin →ₗ[ℝ] (ℝ × (Fin d_S → ℝ)) :=
        { toFun := fun z ↦ (dotProduct x z.1, fun b ↦ z.1 (eFree b).1)
          map_add' := fun z₁ z₂ ↦ Prod.ext (dotProduct_add x z₁.1 z₂.1) rfl
          map_smul' := fun c z ↦ Prod.ext (dotProduct_smul c x z.1) rfl }
      have hφ_inj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨z, hz⟩ h0
        have hdot0 : dotProduct x z = 0 := congrArg Prod.fst h0
        have hfree0 : ∀ b : Fin d_S, z (eFree b).1 = 0 :=
          fun b ↦ congrFun (congrArg Prod.snd h0) b
        have hdep0 : ∀ j : DepType, z j.1 = 0 := fun j ↦ by
          have hj := congrFun (LinearMap.mem_ker.mp hz) j
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.map_apply,
            coneGradMatrix_apply, map_sub, map_mul, map_sum, MvPolynomial.eval_X,
            Pi.zero_apply] at hj
          have hsub0 : ∑ k : Fin (2 * n),
              MvPolynomial.eval x (MvPolynomial.pderiv k (st.f j)) * z k = 0 := by
            have h2 : ∑ k : Fin (2 * n),
                (∑ a : Fin (2 * n),
                  MvPolynomial.eval x (MvPolynomial.pderiv a (st.f j)) * x a) * x k * z k = 0 := by
              have : ∑ k : Fin (2 * n),
                  (∑ a : Fin (2 * n),
                    MvPolynomial.eval x (MvPolynomial.pderiv a (st.f j)) * x a) * x k * z k =
                  (∑ a : Fin (2 * n),
                    MvPolynomial.eval x (MvPolynomial.pderiv a (st.f j)) * x a) *
                    dotProduct x z := by
                rw [dotProduct, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
              rw [this, hdot0, mul_zero]
            simp_rw [sub_mul, Finset.sum_sub_distrib] at hj
            linarith
          rw [Finset.sum_eq_single j.1] at hsub0
          · exact (mul_eq_zero.mp hsub0).resolve_left (st.hjac_diag x hmemM j)
          · intro k _ hkj
            by_cases hkS : k ∈ st.SDep
            · have hne : j ≠ ⟨k, hkS⟩ := fun h ↦ hkj (congrArg Subtype.val h).symm
              rw [st.hjac_offdiag x hmemM j ⟨k, hkS⟩ hne, zero_mul]
            · have hzk : z k = 0 := by
                have := hfree0 (eFree.symm ⟨k, hkS⟩)
                simpa using this
              rw [hzk, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        apply Subtype.ext
        ext k
        by_cases hkS : k ∈ st.SDep
        · exact hdep0 ⟨k, hkS⟩
        · simpa using hfree0 (eFree.symm ⟨k, hkS⟩)
      calc Module.finrank ℝ (LinearMap.ker A.mulVecLin)
          ≤ Module.finrank ℝ (ℝ × (Fin d_S → ℝ)) :=
            LinearMap.finrank_le_finrank_of_injective hφ_inj
        _ = d_S + 1 := by
          rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_fin]
          omega
    have heq_sub : LinearMap.range (fderiv ℝ χ u).toLinearMap = LinearMap.ker A.mulVecLin :=
      Submodule.eq_of_le_of_finrank_le hrange_le (hfin_ker.trans hfin_range.symm.le)
    constructor
    · intro hv
      have hv_mem : v ∈ LinearMap.range (fderiv ℝ χ u).toLinearMap := by
        rw [heq_sub]; exact LinearMap.mem_ker.mpr hv
      obtain ⟨w, rfl⟩ := hv_mem
      have h1 := congrArg (fun L ↦ L w) hleft_inv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      change fderiv ℝ χ u w = fderiv ℝ χ u (fderiv ℝ π (χ u) (fderiv ℝ χ u w))
      rw [h1]
    · intro hv
      rw [hv]
      exact LinearMap.mem_ker.mp (hrange_le ⟨fderiv ℝ π (χ u) v, rfl⟩)

/-! ### Part 3: Step B — Commuting Cramer frame for the Levi-kernel distribution -/

/-- On a local cone chart `χ` around `x₀`, constructs `s = 2 * n - st.rV` real-analytic pairwise
commuting vector fields `Y_a` whose pushforwards `Dχ(u) (Y_a u)` form an `ℝ`-basis of
`ker (B_V(ψ(tail u)))` at every `u ∈ ball u₀ r_Y`. -/
theorem exists_commuting_levi_kernel_frame {n k d_S : ℕ} (hk : 1 ≤ k)
    {P : EuclideanSpace ℂ (Fin n) → ℝ} {Q : MvPolynomial (Fin (2 * n)) ℝ}
    (hP_psh : IsPlurisubharmonicOn (fun z ↦ (P z : EReal)) univ)
    (hP_sm : ContDiff ℝ ∞ P)
    (hP_hom : IsRealHomogeneous n (2 * k : ℝ) P)
    (hPQ : ∀ z, P z = MvPolynomial.eval (realCoordsCLE n z) Q)
    (st : LeviStratum n Q) {x₀ : Fin (2 * n) → ℝ}
    {r_χ r_π : ℝ} (hr_χ : 0 < r_χ)
    {u₀ : Fin (d_S + 1) → ℝ}
    {ψ : (Fin d_S → ℝ) → (Fin (2 * n) → ℝ)}
    {χ : (Fin (d_S + 1) → ℝ) → (Fin (2 * n) → ℝ)}
    {π : (Fin (2 * n) → ℝ) → (Fin (d_S + 1) → ℝ)}
    (hχ_def : ∀ u, χ u = u 0 • ψ (fun i ↦ u i.succ))
    (hψ_an : AnalyticOnNhd ℝ ψ (ball (fun i ↦ u₀ i.succ) r_χ))
    (hχ_an : AnalyticOnNhd ℝ χ (ball u₀ r_χ))
    (hπ_an : AnalyticOnNhd ℝ π (ball x₀ r_π))
    (hχ_prop : ∀ u ∈ ball u₀ r_χ,
      0 < u 0 ∧ ψ (fun i ↦ u i.succ) ∈ st.Y \ st.YNext ∧
      χ u ∈ ball x₀ r_π ∧ π (χ u) = u)
    (htang : ∀ u ∈ ball u₀ r_χ, ∀ v : Fin (2 * n) → ℝ,
      ((coneGradMatrix st.f).map (MvPolynomial.eval (ψ (fun i ↦ u i.succ)))) *ᵥ v = 0 ↔
        v = fderiv ℝ χ u (fderiv ℝ π (χ u) v)) :
    ∃ (Y : Fin (2 * n - st.rV) → (Fin (d_S + 1) → ℝ) → (Fin (d_S + 1) → ℝ)),
      (∀ a, AnalyticOnNhd ℝ (Y a) (ball u₀ r_χ)) ∧
      (∀ u ∈ ball u₀ r_χ,
        LinearIndependent ℝ (fun a ↦ fderiv ℝ χ u (Y a u)) ∧
        Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u (Y a u)) =
          LinearMap.ker (((matrixBV Q st.f).map
            (MvPolynomial.eval (ψ (fun i ↦ u i.succ)))).mulVecLin)) ∧
      (∀ a b, ∀ u ∈ ball u₀ r_χ, VectorField.lieBracket ℝ (Y a) (Y b) u = 0) := by
  classical
  let s : ℕ := 2 * n - st.rV
  let FreeV := {j : Fin (2 * n) // j ∉ Set.range st.colsV}
  have hcard_free : Fintype.card FreeV = s := by
    have h1 : Fintype.card FreeV =
        (Finset.univ.filter (fun j : Fin (2 * n) ↦ j ∉ Set.range st.colsV)).card :=
      Fintype.card_subtype _
    have h2 : (Finset.univ.filter
        (fun j : Fin (2 * n) ↦ j ∈ Set.range st.colsV)).card = st.rV := by
      have hfilt : Finset.univ.filter (fun j : Fin (2 * n) ↦ j ∈ Set.range st.colsV) =
          Finset.univ.image st.colsV := by ext j; simp
      rw [hfilt, Finset.card_image_of_injective _ st.colsV.injective, Finset.card_fin]
    have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * n))))
      (p := fun j ↦ j ∈ Set.range st.colsV)
    rw [h2, Finset.card_fin] at h3
    omega
  let eFreeV : Fin s ≃ FreeV := (Fintype.equivFinOfCardEq hcard_free).symm
  -- Cramer kernel vectors `X a x` solving `B_V(x) *ᵥ X a x = 0` with free coords `δ_{ab}`.
  let Piv (x : Fin (2 * n) → ℝ) : Matrix (Fin st.rV) (Fin st.rV) ℝ :=
    ((matrixBV Q st.f).map (MvPolynomial.eval x)).submatrix st.rowsV st.colsV
  let rhsCol (a : Fin s) (x : Fin (2 * n) → ℝ) : Fin st.rV → ℝ :=
    fun r ↦ -(((matrixBV Q st.f).map (MvPolynomial.eval x)) (st.rowsV r) (eFreeV a).1)
  let pivSol (a : Fin s) (x : Fin (2 * n) → ℝ) : Fin st.rV → ℝ :=
    ((Piv x).det)⁻¹ • ((Piv x).adjugate *ᵥ rhsCol a x)
  let X (a : Fin s) (x : Fin (2 * n) → ℝ) : Fin (2 * n) → ℝ := fun j ↦
    if hj : ∃ b : Fin st.rV, st.colsV b = j then
      pivSol a x hj.choose
    else
      if j = (eFreeV a).1 then 1 else 0
  have hX_piv : ∀ a x (b : Fin st.rV), X a x (st.colsV b) = pivSol a x b := fun a x b ↦ by
    have hex : ∃ b' : Fin st.rV, st.colsV b' = st.colsV b := ⟨b, rfl⟩
    simp only [X, hex, ↓reduceDIte]
    exact congrArg (pivSol a x) (st.colsV.injective hex.choose_spec)
  have hX_free : ∀ a x (c : Fin s), X a x (eFreeV c).1 = if c = a then 1 else 0 := by
    intro a x c
    have hnot : ¬ ∃ b : Fin st.rV, st.colsV b = (eFreeV c).1 := (eFreeV c).2
    simp only [X, hnot, ↓reduceDIte]
    by_cases hca : c = a
    · subst hca; simp
    · have hne : (eFreeV c).1 ≠ (eFreeV a).1 := fun h ↦ hca (eFreeV.injective (Subtype.ext h))
      simp [hca, hne]
  have hX_an : ∀ a, ∀ x ∈ st.Y \ st.YNext, AnalyticAt ℝ (X a) x := fun a x hx ↦ by
    have hPiv_an : ∀ i j : Fin st.rV, AnalyticAt ℝ (fun y ↦ Piv y i j) x := fun i j ↦
      analyticAt_eval_mvPoly (matrixBV Q st.f (st.rowsV i) (st.colsV j)) x
    have hdet_ne : (Piv x).det ≠ 0 := st.hV_det_ne x hx
    have hdet_inv_an : AnalyticAt ℝ (fun y ↦ ((Piv y).det)⁻¹) x :=
      AnalyticAt.comp (g := Inv.inv) (f := fun y ↦ (Piv y).det)
        (analyticAt_inv hdet_ne) (analyticAt_matrix_det hPiv_an)
    have hrhs_an : ∀ r : Fin st.rV, AnalyticAt ℝ (fun y ↦ rhsCol a y r) x := fun r ↦
      (analyticAt_eval_mvPoly (matrixBV Q st.f (st.rowsV r) (eFreeV a).1) x).neg
    have hpivSol_an : ∀ b : Fin st.rV, AnalyticAt ℝ (fun y ↦ pivSol a y b) x := fun b ↦ by
      have hmul : AnalyticAt ℝ (fun y ↦ ((Piv y).adjugate *ᵥ rhsCol a y) b) x := by
        rw [show (fun y ↦ ((Piv y).adjugate *ᵥ rhsCol a y) b) =
            fun y ↦ ∑ r : Fin st.rV,
              ((fun y' ↦ (Piv y').adjugate b r) • (fun y' ↦ rhsCol a y' r)) y by
          funext y; simp [Matrix.mulVec, dotProduct]]
        exact Finset.analyticAt_fun_sum Finset.univ fun r _ ↦
          (analyticAt_matrix_adjugate hPiv_an b r).smul (hrhs_an r)
      rw [show (fun y ↦ pivSol a y b) =
          (fun y ↦ ((Piv y).det)⁻¹) • (fun y ↦ ((Piv y).adjugate *ᵥ rhsCol a y) b) by
        funext y; simp [pivSol]]
      exact hdet_inv_an.smul hmul
    rw [analyticAt_pi_iff]
    intro j
    by_cases hj : ∃ b : Fin st.rV, st.colsV b = j
    · simpa [X, hj] using hpivSol_an hj.choose
    · simp only [hj, ↓reduceDIte]
      exact analyticAt_const
  have hX_ker : ∀ a, ∀ x ∈ st.Y \ st.YNext,
      ((matrixBV Q st.f).map (MvPolynomial.eval x)) *ᵥ X a x = 0 := fun a x hx ↦ by
    rw [mulVec_eq_zero_iff_submatrix_rows (st.hV_det_ne x hx) (st.hV_succ_zero x hx)]
    intro r
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (2 * n) ↦ j ∈ Set.range st.colsV)]
    have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∈ Set.range st.colsV),
        ((matrixBV Q st.f).map (MvPolynomial.eval x)) (st.rowsV r) j * X a x j =
        (Piv x *ᵥ pivSol a x) r := by
      have hfilt : Finset.univ.filter (fun j : Fin (2 * n) ↦ j ∈ Set.range st.colsV) =
          Finset.univ.image st.colsV := by ext j; simp
      rw [hfilt, Finset.sum_image fun _ _ _ _ h ↦ st.colsV.injective h]
      simp only [Matrix.mulVec, dotProduct, Piv, submatrix_apply]
      refine Finset.sum_congr rfl fun b _ ↦ by rw [hX_piv]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ Set.range st.colsV),
        ((matrixBV Q st.f).map (MvPolynomial.eval x)) (st.rowsV r) j * X a x j =
        -rhsCol a x r := by
      rw [Finset.sum_eq_single (eFreeV a).1]
      · simp [hX_free a x a, rhsCol]
      · intro j hj hne
        have hj_not : ¬ ∃ b : Fin st.rV, st.colsV b = j := (Finset.mem_filter.mp hj).2
        simp [X, hj_not, hne]
      · intro hnot
        have hmem : (eFreeV a).1 ∈
            Finset.univ.filter (fun j : Fin (2 * n) ↦ j ∉ Set.range st.colsV) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ (eFreeV a).1, (eFreeV a).2⟩
        exact absurd hmem hnot
    have hPiv_sol : (Piv x *ᵥ pivSol a x) r = rhsCol a x r := by
      have hmul : Piv x *ᵥ pivSol a x = rhsCol a x := by
        dsimp only [pivSol]
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
          Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (st.hV_det_ne x hx), one_smul]
      exact congrFun hmul r
    rw [h1, h2, hPiv_sol, add_neg_cancel]
  -- Pull back `X a (ψ(tail u))` via `fderiv ℝ π (χ u)` to define `Y a` on `ball u₀ r_χ`.
  let tailL : (Fin (d_S + 1) → ℝ) →L[ℝ] (Fin d_S → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) i.succ
  let Xtilde (a : Fin s) (u : Fin (d_S + 1) → ℝ) : Fin (2 * n) → ℝ := X a (ψ (tailL u))
  let Y (a : Fin s) (u : Fin (d_S + 1) → ℝ) : Fin (d_S + 1) → ℝ :=
    fderiv ℝ π (χ u) (Xtilde a u)
  have htail_mem : ∀ u ∈ ball u₀ r_χ, tailL u ∈ ball (fun i ↦ u₀ i.succ) r_χ := by
    intro u hu
    rw [mem_ball, dist_pi_lt_iff hr_χ]
    intro i
    exact (dist_pi_lt_iff hr_χ).mp (mem_ball.mp hu) i.succ
  have hXtilde_an : ∀ a, AnalyticOnNhd ℝ (Xtilde a) (ball u₀ r_χ) := fun a u hu ↦
    AnalyticAt.comp (g := X a) (f := fun u' ↦ ψ (tailL u'))
      (hX_an a _ (hχ_prop u hu).2.1)
      ((hψ_an _ (htail_mem u hu)).comp (tailL.analyticAt u))
  have hY_an : ∀ a, AnalyticOnNhd ℝ (Y a) (ball u₀ r_χ) := fun a u hu ↦ by
    have hDπ_an : AnalyticAt ℝ (fun u' ↦ fderiv ℝ π (χ u')) u :=
      ((hπ_an (χ u) (hχ_prop u hu).2.2.1).fderiv).comp (hχ_an u hu)
    exact ((ContinuousLinearMap.id ℝ
      ((Fin (2 * n) → ℝ) →L[ℝ] (Fin (d_S + 1) → ℝ))).analyticAt_bilinear _).comp
        (hDπ_an.prod (hXtilde_an a u hu))
  have hDχY : ∀ a, ∀ u ∈ ball u₀ r_χ, fderiv ℝ χ u (Y a u) = Xtilde a u := by
    intro a u hu
    have hA0 : ((coneGradMatrix st.f).map (MvPolynomial.eval (ψ (tailL u)))) *ᵥ
        Xtilde a u = 0 :=
      ((matrixBV_mulVec_eq_zero_iff Q st.f _ _).mp (hX_ker a _ (hχ_prop u hu).2.1)).1
    exact ((htang u hu (Xtilde a u)).mp hA0).symm
  refine ⟨Y, hY_an, ?_, ?_⟩
  · -- Basis property at every `u ∈ ball u₀ r_χ`.
    intro u hu
    have hmemM := (hχ_prop u hu).2.1
    have hind : LinearIndependent ℝ (fun a ↦ fderiv ℝ χ u (Y a u)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have hcoord := congrFun hc (eFreeV a).1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcoord
      have hterm : ∀ b : Fin s, fderiv ℝ χ u (Y b u) (eFreeV a).1 =
          if a = b then 1 else 0 := fun b ↦ by
        rw [hDχY b u hu]; exact hX_free b _ a
      simp_rw [hterm] at hcoord
      simpa using hcoord
    have hle : Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u (Y a u)) ≤
        LinearMap.ker (((matrixBV Q st.f).map
          (MvPolynomial.eval (ψ (fun i ↦ u i.succ)))).mulVecLin) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply, hDχY a u hu]
      exact hX_ker a _ hmemM
    have hfr1 :
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun a ↦ fderiv ℝ χ u (Y a u))) = s :=
      by rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hfr2 : Module.finrank ℝ (LinearMap.ker (((matrixBV Q st.f).map
        (MvPolynomial.eval (ψ (fun i ↦ u i.succ)))).mulVecLin)) = s :=
      finrank_ker_mulVecLin_eq_sub (st.hV_det_ne _ hmemM) (st.hV_succ_zero _ hmemM)
    exact ⟨hind, Submodule.eq_of_le_of_finrank_le hle (hfr2.trans_le hfr1.symm.le)⟩
  · -- Pairwise commutativity `[Y a, Y b] = 0` on `ball u₀ r_χ`.
    intro a b u hu
    have hpos : 0 < u 0 := (hχ_prop u hu).1
    have hmemM := (hχ_prop u hu).2.1
    have hχ_mem := (hχ_prop u hu).2.2.1
    -- `Dχ u` is injective because `π ∘ χ = id` on `ball u₀ r_χ`.
    have hleft_inv : (fderiv ℝ π (χ u)).comp (fderiv ℝ χ u) =
        ContinuousLinearMap.id ℝ (Fin (d_S + 1) → ℝ) := by
      have hev : π ∘ χ =ᶠ[𝓝 u] id := by
        filter_upwards [isOpen_ball.mem_nhds hu] with u' hu'; exact (hχ_prop u' hu').2.2.2
      exact (((hπ_an (χ u) hχ_mem).differentiableAt.hasFDerivAt.comp u
        (hχ_an u hu).differentiableAt.hasFDerivAt).congr_of_eventuallyEq hev.symm).unique
          (hasFDerivAt_id u)
    let Z : Fin (2 * n) → ℝ := fderiv ℝ χ u (VectorField.lieBracket ℝ (Y a) (Y b) u)
    have hZ_eq : Z = fderiv ℝ (Xtilde b) u (Y a u) - fderiv ℝ (Xtilde a) u (Y b u) := by
      have h1 := VectorField.fderiv_apply_lieBracket (𝕜 := ℝ)
        (hχ_an u hu).contDiffAt le_top
        (hY_an a u hu).differentiableAt (hY_an b u hu).differentiableAt
      have hev_a : (fun u' ↦ fderiv ℝ χ u' (Y a u')) =ᶠ[𝓝 u] Xtilde a := by
        filter_upwards [isOpen_ball.mem_nhds hu] with u' hu'; exact hDχY a u' hu'
      have hev_b : (fun u' ↦ fderiv ℝ χ u' (Y b u')) =ᶠ[𝓝 u] Xtilde b := by
        filter_upwards [isOpen_ball.mem_nhds hu] with u' hu'; exact hDχY b u' hu'
      dsimp only [Z]
      rw [h1, hev_b.fderiv_eq, hev_a.fderiv_eq]
    -- 1. `A_cone *ᵥ Z = 0` since `Z ∈ range (Dχ u)`.
    have hZ_cone : ((coneGradMatrix st.f).map (MvPolynomial.eval (ψ (tailL u)))) *ᵥ Z = 0 := by
      change ((coneGradMatrix st.f).map (MvPolynomial.eval (ψ (fun i ↦ u i.succ)))) *ᵥ Z = 0
      rw [htang u hu Z]
      have h1 := congrArg (fun L ↦ L (VectorField.lieBracket ℝ (Y a) (Y b) u)) hleft_inv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      dsimp only [Z]; rw [h1]
    -- 2. All free coordinates of `Z` vanish since `Xtilde _ _ (eFreeV c)` is constant.
    have hZ_free : ∀ c : Fin s, Z (eFreeV c).1 = 0 := fun c ↦ by
      have hconst : ∀ idx : Fin s,
          fderiv ℝ (fun u' ↦ Xtilde idx u' (eFreeV c).1) u = 0 := fun idx ↦ by
        have hfun : (fun u' ↦ Xtilde idx u' (eFreeV c).1) =
            fun _ ↦ (if c = idx then (1 : ℝ) else 0) := by
          funext u'; exact hX_free idx (ψ (tailL u')) c
        rw [hfun]
        exact fderiv_const_apply (if c = idx then (1 : ℝ) else 0)
      have hproj : ∀ idx : Fin s, ∀ w,
          (fderiv ℝ (Xtilde idx) u w) (eFreeV c).1 = 0 := fun idx w ↦ by
        have hd := ((ContinuousLinearMap.proj (R := ℝ) (eFreeV c).1).hasFDerivAt.comp u
          (hXtilde_an idx u hu).differentiableAt.hasFDerivAt).fderiv
        have hv := congrArg (fun L ↦ L w) (hd.symm.trans (hconst idx))
        simpa using hv
      rw [hZ_eq, Pi.sub_apply, hproj b (Y a u), hproj a (Y b u), sub_self]
    -- 3. `H_Q(χ u) *ᵥ Z = 0` via the algebraic involutivity identity + PSD first variation.
    have hH_Xtilde : ∀ idx : Fin s, ∀ u' ∈ ball u₀ r_χ,
        ((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u'))) *ᵥ Xtilde idx u' = 0 := by
      intro idx u' hu'
      rw [hχ_def u', leviRealMatrixPoly_hom hk hP_hom hPQ (hχ_prop u' hu').1,
        Matrix.smul_mulVec]
      have h0 : ((leviRealMatrixPoly Q).map (MvPolynomial.eval (ψ (fun i ↦ u' i.succ)))) *ᵥ
          Xtilde idx u' = 0 :=
        ((matrixBV_mulVec_eq_zero_iff Q st.f _ _).mp
          (hX_ker idx _ (hχ_prop u' hu').2.1)).2
      rw [h0, smul_zero]
    have hZ_Hχ : ((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u))) *ᵥ Z = 0 := by
      ext i
      let w : Fin (2 * n) → ℝ := Pi.single i 1
      have hdot_eq : (((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u))) *ᵥ Z) i =
          dotProduct w (((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u))) *ᵥ Z) := by
        simp [w, dotProduct, Pi.single_apply]
      rw [hdot_eq, Pi.zero_apply]
      -- Differentiate `u' ↦ w · (H_Q(χ u') *ᵥ Xtilde idx u') = 0` along `Y other u`.
      have hdiff_id : ∀ idx other : Fin s,
          dotProduct w (leviMatrixDeriv Q (χ u) (Xtilde other u) *ᵥ Xtilde idx u) +
            dotProduct w (((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u))) *ᵥ
              fderiv ℝ (Xtilde idx) u (Y other u)) = 0 := fun idx other ↦ by
        let G : (Fin (d_S + 1) → ℝ) → ℝ := fun u' ↦
          dotProduct w (((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u'))) *ᵥ Xtilde idx u')
        have hG0 : G =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isOpen_ball.mem_nhds hu] with u' hu'
          simp [G, hH_Xtilde idx u' hu']
        have hG_der0 : HasFDerivAt G (0 : (Fin (d_S + 1) → ℝ) →L[ℝ] ℝ) u :=
          (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hG0
        have hG_eq : G = fun u' ↦
            ∑ p : Fin (2 * n), w p * ∑ q : Fin (2 * n),
              ((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u'))) p q * Xtilde idx u' q := by
          funext u'; simp [G, dotProduct, Matrix.mulVec]
        have hentry_der : ∀ p q : Fin (2 * n),
            HasFDerivAt (fun u' ↦ ((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u'))) p q)
              ((∑ r : Fin (2 * n),
                MvPolynomial.eval (χ u) (MvPolynomial.pderiv r (leviRealMatrixPoly Q p q)) •
                  ContinuousLinearMap.proj (R := ℝ) r).comp (fderiv ℝ χ u)) u := fun p q ↦
          (hasFDerivAt_leviRealMatrixPoly_entry Q (χ u) p q).comp u
            (hχ_an u hu).differentiableAt.hasFDerivAt
        have hX_der : ∀ q : Fin (2 * n),
            HasFDerivAt (fun u' ↦ Xtilde idx u' q)
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) q).comp
                (fderiv ℝ (Xtilde idx) u)) u := fun q ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) q).hasFDerivAt.comp u
            (hXtilde_an idx u hu).differentiableAt.hasFDerivAt
        have hG_der := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (2 * n)))) fun p _ ↦
          (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (2 * n)))) fun q _ ↦
            (hentry_der p q).mul (hX_der q)).const_mul (w p)
        simp only [Pi.mul_apply] at hG_der
        rw [← hG_eq] at hG_der
        have hv := congrArg (fun L ↦ L (Y other u)) (hG_der.unique hG_der0)
        simp only [zero_apply, sum_apply,
          smul_apply, add_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          hDχY other u hu] at hv
        rw [← hv]
        simp only [dotProduct, Matrix.mulVec, leviMatrixDeriv, of_apply, Finset.mul_sum,
          Finset.sum_mul, mul_add, Finset.sum_add_distrib]
        rw [add_comm]
        refine congrArg₂ (· + ·) ?_ ?_
        · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
        · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
            Finset.sum_congr rfl fun r _ ↦ by ring
      have h1 := hdiff_id b a
      have h2 := hdiff_id a b
      have hsub : dotProduct w (((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u))) *ᵥ Z) =
          dotProduct w (leviMatrixDeriv Q (χ u) (Xtilde b u) *ᵥ Xtilde a u) -
            dotProduct w (leviMatrixDeriv Q (χ u) (Xtilde a u) *ᵥ Xtilde b u) := by
        rw [hZ_eq, Matrix.mulVec_sub, dotProduct_sub]; linarith
      rw [hsub, leviMatrixDeriv_involutivity_identity]
      have hJ_ker : ((leviRealMatrixPoly Q).map (MvPolynomial.eval (χ u))) *ᵥ
          (realJ n *ᵥ Xtilde b u) = 0 := by
        rw [leviRealMatrixPoly_mulVec_realJ, hH_Xtilde b u hu, Matrix.mulVec_zero]
      rw [psd_dotProduct_leviMatrixDeriv_eq_zero hP_psh hP_sm hPQ (χ u) (realJ n *ᵥ w)
        (Xtilde a u) (realJ n *ᵥ Xtilde b u) (hH_Xtilde a u hu) hJ_ker, neg_zero]
    -- 4. Homogeneity converts `H_Q(χ u) *ᵥ Z = 0` to `H_Q(ψ(tail u)) *ᵥ Z = 0`, so `Z = 0`.
    have hZ_Hψ : ((leviRealMatrixPoly Q).map (MvPolynomial.eval (ψ (tailL u)))) *ᵥ Z = 0 := by
      rw [hχ_def u, leviRealMatrixPoly_hom hk hP_hom hPQ hpos, Matrix.smul_mulVec] at hZ_Hχ
      exact (smul_eq_zero.mp hZ_Hχ).resolve_left (pow_ne_zero _ hpos.ne')
    have hZ_BV : ((matrixBV Q st.f).map (MvPolynomial.eval (ψ (tailL u)))) *ᵥ Z = 0 :=
      (matrixBV_mulVec_eq_zero_iff Q st.f _ _).mpr ⟨hZ_cone, hZ_Hψ⟩
    have hZ_zero : Z = 0 := by
      have hPiv_Z : Piv (ψ (fun i ↦ u i.succ)) *ᵥ (Z ∘ st.colsV) = 0 := by
        ext r
        have hrow := congrFun hZ_BV (st.rowsV r)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Piv, submatrix_apply,
          Function.comp_apply] at hrow ⊢
        rw [← hrow]
        rw [← Finset.sum_image (f := fun j ↦
            ((matrixBV Q st.f).map (MvPolynomial.eval (ψ (fun i ↦ u i.succ)))) (st.rowsV r) j *
              Z j) (fun _ _ _ _ h ↦ st.colsV.injective h)]
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hj_not : j ∉ Set.range st.colsV := by simpa [Finset.mem_image] using hj
        have hZj : Z j = 0 := by
          have := hZ_free (eFreeV.symm ⟨j, hj_not⟩)
          simpa using this
        rw [hZj, mul_zero]
      have hcols0 : Z ∘ st.colsV = 0 :=
        Matrix.mulVec_injective_of_det_ne_zero (st.hV_det_ne _ hmemM)
          (by rw [hPiv_Z, Matrix.mulVec_zero])
      ext j
      by_cases hj : j ∈ Set.range st.colsV
      · obtain ⟨c, rfl⟩ := hj; exact congrFun hcols0 c
      · simpa using hZ_free (eFreeV.symm ⟨j, hj⟩)
    have h1 := congrArg (fun L ↦ L (VectorField.lieBracket ℝ (Y a) (Y b) u)) hleft_inv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    rw [← h1]
    change fderiv ℝ π (χ u) Z = 0
    rw [hZ_zero, map_zero]


end

end Complex
