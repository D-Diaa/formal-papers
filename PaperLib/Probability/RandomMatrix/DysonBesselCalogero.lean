module

public import PaperLib.Probability.RandomMatrix.CalogeroSutherlandTorus
public import PaperLib.Probability.RandomMatrix.DysonBesselSymmetry
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix

/-!
# Calogero–Sutherland Operator Duality for Dyson Matrix Bessel Moments

Duality between the holomorphic matrix Laplacian on `ProbabilityTheory.dysonBesselKernelFun`,
`ProbabilityTheory.rawCalogeroDiffOp`, and `ProbabilityTheory.calogeroSuthOp` across
$\beta \in \{1, 2, 4\}$ under standard Lean axioms:
* `ProbabilityTheory.rawCalogeroDiffOp`: second-order holomorphic differential operator.
* `ProbabilityTheory.rawCalogeroDiffOp_dysonBesselMoment_symm`: symmetry on pairwise distinct
  tuples via Givens-type curves and `matrixLaplacianOp_kernel_symm`.
* `ProbabilityTheory.calogeroSuthOp_eval_eq_rawCalogeroDiffOp`: polynomial/raw agreement on
  symmetric polynomials at pairwise distinct coordinates.
* `ProbabilityTheory.calogeroSuthOp_dysonBesselMomentPoly_symm`: unconditional symmetry by
  continuity from the pairwise-distinct locus.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix

namespace ProbabilityTheory

/-! ### Section 1: Raw Calogero–Sutherland Differential Operator and Euler Identity -/

/-- The raw second-order Calogero–Sutherland holomorphic differential operator acting on
`f : (Fin d → ℂ) → ℂ` at `z : Fin d → ℂ` with coupling parameter `β : DysonIndex`. -/
def rawCalogeroDiffOp (β : DysonIndex) {d : ℕ} (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) : ℂ :=
  ∑ a : Fin d, (z a ^ 2 *
      fderiv ℂ (fun y ↦ fderiv ℂ f y (Pi.single a 1)) z (Pi.single a 1) +
      z a * fderiv ℂ f z (Pi.single a 1)) +
    (2 / (β : ℂ)) * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a,
      ((z a + z b) / (z a - z b)) *
        (z a * fderiv ℂ f z (Pi.single a 1) - z b * fderiv ℂ f z (Pi.single b 1))

theorem rawCalogeroDiffOp_def (β : DysonIndex) {d : ℕ} (f : (Fin d → ℂ) → ℂ) (z : Fin d → ℂ) :
    rawCalogeroDiffOp β f z = ∑ a : Fin d, (z a ^ 2 *
      fderiv ℂ (fun y ↦ fderiv ℂ f y (Pi.single a 1)) z (Pi.single a 1) +
      z a * fderiv ℂ f z (Pi.single a 1)) + (2 / (β : ℂ)) * ∑ a : Fin d,
      ∑ b ∈ Finset.Ioi a, ((z a + z b) / (z a - z b)) *
        (z a * fderiv ℂ f z (Pi.single a 1) - z b * fderiv ℂ f z (Pi.single b 1)) := by rfl

private abbrev Mat (m : ℕ) : Type := Matrix (Fin m) (Fin m) ℂ
private abbrev MatSpace (m : ℕ) : Type := Fin m → Fin m → ℂ
private abbrev oDual : DysonIndex := DysonIndex.orthogonal.dual
private def ofMat {m : ℕ} (M : Mat m) : MatSpace m := fun i j ↦ M i j
private def matSingle {m : ℕ} (u v : Fin m) : MatSpace m := fun i j ↦ Matrix.single u v (1 : ℂ) i j
@[simp] private lemma matrix_of_ofMat {m : ℕ} (M : Mat m) : Matrix.of (ofMat M) = M := rfl
@[simp] private lemma matrix_of_matSingle {m : ℕ} (u v : Fin m) :
    Matrix.of (matSingle u v) = Matrix.single u v (1 : ℂ) := rfl
private lemma ofMat_add {m : ℕ} (A B : Mat m) : ofMat (A + B) = ofMat A + ofMat B := rfl
private lemma ofMat_sub {m : ℕ} (A B : Mat m) : ofMat (A - B) = ofMat A - ofMat B := rfl
private lemma ofMat_smul {m : ℕ} (c : ℂ) (A : Mat m) : ofMat (c • A) = c • ofMat A := rfl
private lemma ofMat_single {m : ℕ} (u v : Fin m) :
    ofMat (Matrix.single u v (1 : ℂ)) = matSingle u v := rfl
private lemma matSpace_eq_sum_matSingle {m : ℕ} (H : MatSpace m) :
    H = ∑ i : Fin m, ∑ j : Fin m, H i j • matSingle i j := by
  ext a b; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matSingle, Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun _ _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp_all)
    (by simp), Finset.sum_eq_single b (fun _ _ _ ↦ by split_ifs <;> simp_all) (by simp)]
  simp
private def diagBlockLM (βt : DysonIndex) (d : ℕ) :
    (Fin d → ℂ) →ₗ[ℂ] MatSpace (βt.gamma2 * d) where
  toFun r i j := if i = j then r ⟨i.1 % d, Nat.mod_lt i.1 (Nat.pos_of_ne_zero fun hd ↦
    Nat.not_lt_zero i.1 (by simpa [hd] using i.isLt))⟩ else 0
  map_add' _ _ := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' _ _ := by ext i j; by_cases h : i = j <;> simp [h]
private def diagBlockCLM (βt : DysonIndex) (d : ℕ) :
    (Fin d → ℂ) →L[ℂ] MatSpace (βt.gamma2 * d) := (diagBlockLM βt d).toContinuousLinearMap
private lemma matrix_of_diagBlockCLM (βt : DysonIndex) (d : ℕ) (r : Fin d → ℂ) :
    Matrix.of (diagBlockCLM βt d r) = dysonDiagBlock βt r := by
  ext i j; rw [dysonDiagBlock_def]; by_cases h : i = j <;> simp [diagBlockCLM, diagBlockLM, h]
private lemma diagBlockCLM_eq_ofMat (βt : DysonIndex) (d : ℕ) (r : Fin d → ℂ) :
    diagBlockCLM βt d r = ofMat (dysonDiagBlock βt r) := by
  rw [← matrix_of_diagBlockCLM βt d r]; rfl
private lemma dysonBesselMoment_eq_kernelFun (β : DysonIndex) (d k : ℕ) (x q : Fin d → ℂ) :
    dysonBesselMoment β d k x q =
      dysonBesselKernelFun β d k (dysonDiagBlock β.dual q) (diagBlockCLM β.dual d x) := by
  rw [dysonBesselKernelFun_def, matrix_of_diagBlockCLM, matrixBesselMomentKernel_diag]
private lemma differentiable_dysonBesselMoment_left (β : DysonIndex) (d k : ℕ) (q : Fin d → ℂ) :
    Differentiable ℂ (fun x ↦ dysonBesselMoment β d k x q) := by
  rw [show (fun x ↦ dysonBesselMoment β d k x q) = dysonBesselKernelFun β d k
    (dysonDiagBlock β.dual q) ∘ diagBlockCLM β.dual d from
    funext (dysonBesselMoment_eq_kernelFun β d k · q)]
  exact (differentiable_dysonBesselKernelFun β d k _).comp (diagBlockCLM β.dual d).differentiable
private lemma fderiv_dysonBesselMoment_left (β : DysonIndex) (d k : ℕ) (z q h : Fin d → ℂ) :
    fderiv ℂ (fun x ↦ dysonBesselMoment β d k x q) z h =
      fderiv ℂ (dysonBesselKernelFun β d k (dysonDiagBlock β.dual q))
        (diagBlockCLM β.dual d z) (diagBlockCLM β.dual d h) := by
  rw [show (fun x ↦ dysonBesselMoment β d k x q) = dysonBesselKernelFun β d k
      (dysonDiagBlock β.dual q) ∘ diagBlockCLM β.dual d from
      funext (dysonBesselMoment_eq_kernelFun β d k · q),
    (((differentiable_dysonBesselKernelFun β d k _ _).hasFDerivAt).comp z
      (diagBlockCLM β.dual d).hasFDerivAt).fderiv]; rfl
private lemma fderiv_fderiv_dysonBesselMoment_left (β : DysonIndex) (d k : ℕ)
    (z q h₁ h₂ : Fin d → ℂ) :
    fderiv ℂ (fun y ↦ fderiv ℂ (fun x ↦ dysonBesselMoment β d k x q) y h₁) z h₂ =
      fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k (dysonDiagBlock β.dual q)) Y
          (diagBlockCLM β.dual d h₁)) (diagBlockCLM β.dual d z) (diagBlockCLM β.dual d h₂) := by
  rw [show (fun y ↦ fderiv ℂ (fun x ↦ dysonBesselMoment β d k x q) y h₁) = (fun Y ↦ fderiv ℂ
      (dysonBesselKernelFun β d k (dysonDiagBlock β.dual q)) Y (diagBlockCLM β.dual d h₁)) ∘
      diagBlockCLM β.dual d from funext fun y ↦ fderiv_dysonBesselMoment_left β d k y q h₁,
    (((differentiable_fderiv_dysonBesselKernelFun β d k _ _ _).hasFDerivAt).comp z
      (diagBlockCLM β.dual d).hasFDerivAt).fderiv]; rfl
private lemma euler_dysonBesselMoment (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ) :
    ∑ a : Fin d, z a * fderiv ℂ (fun x ↦ dysonBesselMoment β d k x q) z (Pi.single a 1) =
      (k : ℂ) * dysonBesselMoment β d k z q := by
  let f := fun x : Fin d → ℂ ↦ dysonBesselMoment β d k x q
  have hofR : HasDerivAt (fun c : ℝ ↦ (c : ℂ)) 1 (1 : ℝ) := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, id_eq, Complex.ofReal_one] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) (hasDerivAt_id (1 : ℝ))
  have h1 : HasDerivAt (fun c : ℝ ↦ f ((c : ℂ) • z)) (fderiv ℂ f z z) 1 := by
    have hfd : HasFDerivAt f (fderiv ℂ f z) ((1 : ℂ) • z) := by
      rw [one_smul]; exact (differentiable_dysonBesselMoment_left β d k q z).hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', one_smul] using
      (hfd.restrictScalars ℝ).comp_hasDerivAt (1 : ℝ) (hofR.smul_const z)
  have h2 : HasDerivAt (fun c : ℝ ↦ f ((c : ℂ) • z)) ((k : ℂ) * f z) 1 := by
    rw [show (fun c : ℝ ↦ f ((c : ℂ) • z)) = fun c : ℝ ↦ (c : ℂ) ^ k * f z from
      funext fun c ↦ dysonBesselMoment_smul_left β d k (c : ℂ) z q]
    simpa using (hofR.pow k).mul_const (f z)
  have hz : z = ∑ a : Fin d, z a • Pi.single (M := fun _ : Fin d ↦ ℂ) a 1 := by
    ext b; simp [Pi.single_apply]
  calc ∑ a : Fin d, z a * fderiv ℂ f z (Pi.single a 1)
      = fderiv ℂ f z (∑ a : Fin d, z a • Pi.single (M := fun _ : Fin d ↦ ℂ) a 1) := by
        simp only [map_sum, map_smul, smul_eq_mul]
    _ = (k : ℂ) * f z := by rw [← hz]; exact h1.unique h2
private lemma sum_Ioi_add_eq_mul_sum_C (d : ℕ) (u : Fin d → ℂ) :
    ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, (u a + u b) = ((d : ℂ) - 1) * ∑ a : Fin d, u a := by
  cases d with
  | zero => simp
  | succ m =>
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hswap : (∑ a : Fin (m + 1), ∑ b ∈ Finset.Ioi a, u b) =
        ∑ b : Fin (m + 1), ((Finset.Iio b).card : ℂ) * u b := by
      simp_rw [show ∀ a : Fin (m + 1), Finset.Ioi a = Finset.univ.filter (a < ·) from fun _ ↦ by
        ext; simp, Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Finset.sum_filter, show Finset.univ.filter (· < b) = Finset.Iio b from by ext; simp,
        Finset.sum_const, nsmul_eq_mul]
    rw [hswap, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Fin.card_Ioi a, Fin.card_Iio a, Nat.add_sub_cancel,
      Nat.cast_sub (Nat.lt_succ_iff.mp a.isLt), Nat.cast_succ]; ring
private lemma sum_diag_add_two_sum_Ioi {d : ℕ} (A : Fin d → Fin d → ℂ)
    (hcomm : ∀ a b, A a b = A b a) : ∑ a : Fin d, ∑ b : Fin d, A a b =
      ∑ a : Fin d, A a a + 2 * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, A a b := by
  have hsplit : ∀ a : Fin d, ∑ b : Fin d, A a b =
      A a a + (∑ b ∈ Finset.Ioi a, A a b + ∑ b ∈ Finset.Iio a, A a b) := fun a ↦ by
    rw [← Finset.add_sum_erase Finset.univ (A a) (Finset.mem_univ a),
      ← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        lt_asymm (Finset.mem_Ioi.mp h1) (Finset.mem_Iio.mp h2)),
      show Finset.Ioi a ∪ Finset.Iio a = Finset.univ.erase a from by
        ext b; simp [Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase, ne_comm]]
  have hswap : ∑ a : Fin d, ∑ b ∈ Finset.Iio a, A a b =
      ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, A a b := by
    simp_rw [show ∀ a : Fin d, Finset.Iio a = Finset.univ.filter (· < a) from fun _ ↦ by
      ext; simp, Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show Finset.Ioi b = Finset.univ.filter (b < ·) from by ext; simp, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp [hcomm]
  simp_rw [hsplit, Finset.sum_add_distrib]; rw [hswap]; ring
private lemma pair_kernel_identity (za zb fa fb : ℂ) (h : za ≠ zb) :
    2 * za * zb * ((fa - fb) / (za - zb)) =
      ((za + zb) / (za - zb)) * (za * fa - zb * fb) - (za * fa + zb * fb) := by
  have hne : za - zb ≠ 0 := sub_ne_zero.mpr h; field_simp [hne]; ring

/-! ### Section 2: Second Derivatives and Givens-Type Unitary Curves -/

private lemma second_deriv_kernel_symm (β : DysonIndex) (d k : ℕ) (Q : Mat (β.dual.gamma2 * d))
    (X H₁ H₂ : MatSpace (β.dual.gamma2 * d)) :
    fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₁) X H₂ =
      fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₂) X H₁ := by
  rw [fderiv_fderiv_dysonBesselKernelFun, fderiv_fderiv_dysonBesselKernelFun]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
private lemma second_deriv_kernel_add_left (β : DysonIndex) (d k : ℕ)
    (Q : Mat (β.dual.gamma2 * d)) (X H₁ H₁' H₂ : MatSpace (β.dual.gamma2 * d)) :
    fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y (H₁ + H₁')) X H₂ =
      fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₁) X H₂ +
        fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₁') X H₂ := by
  rw [second_deriv_kernel_symm, second_deriv_kernel_symm β d k Q X H₁,
    second_deriv_kernel_symm β d k Q X H₁', map_add]
private lemma second_deriv_kernel_sub_left (β : DysonIndex) (d k : ℕ)
    (Q : Mat (β.dual.gamma2 * d)) (X H₁ H₁' H₂ : MatSpace (β.dual.gamma2 * d)) :
    fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y (H₁ - H₁')) X H₂ =
      fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₁) X H₂ -
        fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₁') X H₂ := by
  rw [second_deriv_kernel_symm, second_deriv_kernel_symm β d k Q X H₁,
    second_deriv_kernel_symm β d k Q X H₁', map_sub]
private lemma second_deriv_kernel_smul_left (β : DysonIndex) (d k : ℕ)
    (Q : Mat (β.dual.gamma2 * d)) (X : MatSpace (β.dual.gamma2 * d)) (c : ℂ)
    (H₁ H₂ : MatSpace (β.dual.gamma2 * d)) :
    fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y (c • H₁)) X H₂ =
      c * fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₁) X H₂ := by
  rw [second_deriv_kernel_symm, second_deriv_kernel_symm β d k Q X H₁, map_smul, smul_eq_mul]
private def givensMatrix {m : ℕ} (K P : Mat m) (t : ℝ) : Mat m :=
  1 + (Real.sin t : ℂ) • K + ((Real.cos t - 1 : ℝ) : ℂ) • P
private lemma givensMatrix_star {m : ℕ} {K P : Mat m} (hKs : star K = -K) (hPs : star P = P)
    (t : ℝ) : star (givensMatrix K P t) =
      1 - (Real.sin t : ℂ) • K + ((Real.cos t - 1 : ℝ) : ℂ) • P := by
  simp only [givensMatrix, star_add, star_one, star_smul, hKs, hPs, Complex.star_def,
    Complex.conj_ofReal, smul_neg]; abel
private lemma givens_algebra_one {m : ℕ} {K P : Mat m} (hKsq : K * K = -P) (hPsq : P * P = P)
    (hKP : K * P = K) (hPK : P * K = K) (t : ℝ) :
    (1 + (Real.sin t : ℂ) • K + ((Real.cos t - 1 : ℝ) : ℂ) • P) *
      (1 - (Real.sin t : ℂ) • K + ((Real.cos t - 1 : ℝ) : ℂ) • P) = 1 := by
  set s : ℂ := (Real.sin t : ℂ); set c : ℂ := ((Real.cos t - 1 : ℝ) : ℂ)
  have htrig : 2 * c + c * c + s * s = 0 := by
    have hr : (2 : ℝ) * (Real.cos t - 1) + (Real.cos t - 1) * (Real.cos t - 1) +
        Real.sin t * Real.sin t = 0 := by linarith [Real.cos_sq_add_sin_sq t]
    simpa [s, c] using congrArg Complex.ofReal hr
  calc (1 + s • K + c • P) * (1 - s • K + c • P)
      = 1 + (2 * c + c * c + s * s) • P := by
        simp only [sub_eq_add_neg, add_mul, mul_add, one_mul, mul_one, mul_neg,
          smul_mul_assoc, mul_smul_comm, hKsq, hPsq, hKP, hPK, smul_neg]; module
    _ = 1 := by rw [htrig, zero_smul, add_zero]
private lemma givensMatrix_mem_unitaryGroup {m : ℕ} {K P : Mat m} (hKs : star K = -K)
    (hPs : star P = P) (hKsq : K * K = -P) (hPsq : P * P = P) (hKP : K * P = K)
    (hPK : P * K = K) (t : ℝ) : givensMatrix K P t ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, givensMatrix_star hKs hPs]
  exact givens_algebra_one hKsq hPsq hKP hPK t
private lemma givensMatrix_mem_unitary {βt : DysonIndex} (hβ : βt = DysonIndex.unitary) {d : ℕ}
    {K P : Mat (βt.gamma2 * d)} (hKs : star K = -K) (hPs : star P = P) (hKsq : K * K = -P)
    (hPsq : P * P = P) (hKP : K * P = K) (hPK : P * K = K) (t : ℝ) :
    givensMatrix K P t ∈ dysonUnitaryCarrier βt d := by
  subst hβ; rw [dysonUnitaryCarrier_def]
  exact ⟨givensMatrix_mem_unitaryGroup hKs hPs hKsq hPsq hKP hPK t, by simp⟩
private lemma givensMatrix_mem_orthogonal {βt : DysonIndex} (hβ : βt = DysonIndex.orthogonal)
    {d : ℕ} {K P : Mat (βt.gamma2 * d)} (hKs : star K = -K) (hPs : star P = P)
    (hKsq : K * K = -P) (hPsq : P * P = P) (hKP : K * P = K) (hPK : P * K = K)
    (hKr : K.map star = K) (hPr : P.map star = P) (t : ℝ) :
    givensMatrix K P t ∈ dysonUnitaryCarrier βt d := by
  subst hβ; rw [dysonUnitaryCarrier_def]
  refine ⟨givensMatrix_mem_unitaryGroup hKs hPs hKsq hPsq hKP hPK t, ?_⟩
  simp only [DysonIndex.orthogonal_val, ↓reduceIte]; ext i j
  have hKij : star (K i j) = K i j := by simpa using congrFun (congrFun hKr i) j
  have hPij : star (P i j) = P i j := by simpa using congrFun (congrFun hPr i) j
  change star (givensMatrix K P t i j) = givensMatrix K P t i j
  simp only [givensMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul,
    hKij, hPij, Complex.star_def, Complex.conj_ofReal]
  by_cases h : i = j <;> simp [Matrix.one_apply, h, mul_comm]
private lemma givensMatrix_mem_symplectic {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic)
    {d : ℕ} {K P : Mat (βt.gamma2 * d)} (hKs : star K = -K) (hPs : star P = P)
    (hKsq : K * K = -P) (hPsq : P * P = P) (hKP : K * P = K) (hPK : P * K = K) (hPT : Pᵀ = P)
    (hPJ : P * dysonSymplecticForm βt d = dysonSymplecticForm βt d * P)
    (hKJ : K * dysonSymplecticForm βt d = -(dysonSymplecticForm βt d * Kᵀ)) (t : ℝ) :
    givensMatrix K P t ∈ dysonUnitaryCarrier βt d := by
  subst hβ; rw [dysonUnitaryCarrier_def]
  refine ⟨givensMatrix_mem_unitaryGroup hKs hPs hKsq hPsq hKP hPK t, ?_⟩
  simp only [DysonIndex.symplectic_val, ↓reduceIte]
  let J := dysonSymplecticForm DysonIndex.symplectic d; change P * J = J * P at hPJ
  have hJK : J * Kᵀ = -(K * J) := neg_inj.mp (by simpa only [J, neg_neg] using hKJ.symm)
  have hJRT : J * (givensMatrix K P t)ᵀ =
      (1 - (Real.sin t : ℂ) • K + ((Real.cos t - 1 : ℝ) : ℂ) • P) * J := by
    simp only [givensMatrix, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hPT,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, mul_smul_comm, smul_mul_assoc,
      hJK, hPJ, neg_mul, smul_neg, sub_eq_add_neg]
  calc givensMatrix K P t * J * (givensMatrix K P t)ᵀ
      = (givensMatrix K P t * (1 - (Real.sin t : ℂ) • K + ((Real.cos t - 1 : ℝ) : ℂ) • P)) * J := by
          rw [Matrix.mul_assoc, hJRT, Matrix.mul_assoc]
    _ = J := by rw [givensMatrix, givens_algebra_one hKsq hPsq hKP hPK t, Matrix.one_mul]
private lemma hasDerivAt_ofReal_sin (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (Real.sin τ : ℂ)) (Real.cos t : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_sin t)
private lemma hasDerivAt_ofReal_cos_sub_one (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ ((Real.cos τ - 1 : ℝ) : ℂ)) (-(Real.sin t : ℂ)) t := by
  simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_cos t).sub_const (1 : ℝ))
private lemma hasDerivAt_matrix_mul {m : ℕ} {A A' B B' : ℝ → Mat m} {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' t i j) t)
    (hB : ∀ i j, HasDerivAt (fun τ ↦ B τ i j) (B' t i j) t) :
    ∀ i j, HasDerivAt (fun τ ↦ (A τ * B τ) i j) ((A' t * B t + A t * B' t) i j) t := fun i j ↦ by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ ↦ (hA i k).fun_mul (hB k j)
private lemma hasDerivAt_matrix_mul_const {m : ℕ} {A A' : ℝ → Mat m} (C : Mat m) {t : ℝ}
    (hA : ∀ i j, HasDerivAt (fun τ ↦ A τ i j) (A' t i j) t) :
    ∀ i j, HasDerivAt (fun τ ↦ (A τ * C) i j) ((A' t * C) i j) t := fun i j ↦ by
  simpa only [Matrix.mul_zero, add_zero] using hasDerivAt_matrix_mul
    (B := fun _ ↦ C) (B' := fun _ ↦ 0) hA (fun r s ↦ hasDerivAt_const t (C r s)) i j
private lemma second_deriv_givens_eq_zero (β : DysonIndex) (d k : ℕ)
    (Q X₀ K P : Mat (β.dual.gamma2 * d)) (hKs : star K = -K) (hPs : star P = P)
    (hconj : ∀ t : ℝ, dysonBesselKernelFun β d k Q
      (ofMat (givensMatrix K P t * X₀ * star (givensMatrix K P t))) =
        dysonBesselKernelFun β d k Q (ofMat X₀)) :
    fderiv ℂ (dysonBesselKernelFun β d k Q) (ofMat X₀)
        (ofMat (-(P * X₀ + X₀ * P) - 2 * K * X₀ * K)) +
      fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y (ofMat (K * X₀ - X₀ * K)))
        (ofMat X₀) (ofMat (K * X₀ - X₀ * K)) = 0 := by
  let g := dysonBesselKernelFun β d k Q; let R := givensMatrix K P
  let Rs := fun t : ℝ ↦ 1 - (Real.sin t : ℂ) • K + ((Real.cos t - 1 : ℝ) : ℂ) • P
  let R' := fun t : ℝ ↦ (Real.cos t : ℂ) • K - (Real.sin t : ℂ) • P
  let Rs' := fun t : ℝ ↦ -(Real.cos t : ℂ) • K - (Real.sin t : ℂ) • P
  let s : ℝ → MatSpace (β.dual.gamma2 * d) := fun t ↦ ofMat (R t * X₀ * Rs t)
  let s' : ℝ → MatSpace (β.dual.gamma2 * d) :=
    fun t ↦ ofMat (R' t * X₀ * Rs t + R t * X₀ * Rs' t)
  have hR_d : ∀ t i j, HasDerivAt (fun τ ↦ R τ i j) (R' t i j) t := fun t i j ↦ by
    simp only [R, R', givensMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    convert ((hasDerivAt_const t _).fun_add ((hasDerivAt_ofReal_sin t).mul_const (K i j))).fun_add
      ((hasDerivAt_ofReal_cos_sub_one t).mul_const (P i j)) using 1; ring
  have hRs_d : ∀ t i j, HasDerivAt (fun τ ↦ Rs τ i j) (Rs' t i j) t := fun t i j ↦ by
    simp only [Rs, Rs', Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    convert ((hasDerivAt_const t _).fun_sub ((hasDerivAt_ofReal_sin t).mul_const (K i j))).fun_add
      ((hasDerivAt_ofReal_cos_sub_one t).mul_const (P i j)) using 1; simp only [neg_mul]; ring
  have hs_d : ∀ t, HasDerivAt s (s' t) t := fun t ↦ (hasDerivAt_pi).mpr fun i ↦
    (hasDerivAt_pi).mpr fun j ↦ by
      simpa only [s, s', ofMat, Matrix.add_mul, Matrix.mul_assoc] using
        (hasDerivAt_matrix_mul (A := fun τ ↦ R τ * X₀) (A' := fun τ ↦ R' τ * X₀) (B := Rs)
          (B' := Rs') (hasDerivAt_matrix_mul_const X₀ (hR_d t)) (hRs_d t)) i j
  have h1z : ∀ t : ℝ, fderiv ℂ g (s t) (s' t) = 0 := fun t ↦
    ((((differentiable_dysonBesselKernelFun β d k Q (s t)).hasFDerivAt).restrictScalars
      ℝ).comp_hasDerivAt t (hs_d t)).unique
      ((hasDerivAt_const t (g (ofMat X₀))).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        dsimp only [Function.comp_def, g, s, R, Rs]; rw [← givensMatrix_star hKs hPs τ]
        exact hconj τ))
  have hcos : HasDerivAt (fun τ : ℝ ↦ (Real.cos τ : ℂ)) (-(Real.sin 0 : ℂ)) 0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_cos 0)
  have hR'0 : ∀ i j, HasDerivAt (fun τ ↦ R' τ i j) ((-P) i j) 0 := fun i j ↦ by
    simp only [R', Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    convert (hcos.mul_const (K i j)).fun_sub ((hasDerivAt_ofReal_sin 0).mul_const (P i j)) using 1
    simp [Real.sin_zero, Real.cos_zero]
  have hRs'0 : ∀ i j, HasDerivAt (fun τ ↦ Rs' τ i j) ((-P) i j) 0 := fun i j ↦ by
    simp only [Rs', Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    convert (hcos.fun_neg.mul_const (K i j)).fun_sub ((hasDerivAt_ofReal_sin 0).mul_const (P i j))
      using 1; simp [Real.sin_zero, Real.cos_zero]
  let W := -(P * X₀ + X₀ * P) - 2 * K * X₀ * K; let V := K * X₀ - X₀ * K
  have hR0 : R 0 = 1 := (by simp [R, givensMatrix]); have hRs0 : Rs 0 = 1 := (by simp [Rs])
  have hR'z : R' 0 = K := (by simp [R']); have hRs'z : Rs' 0 = -K := (by simp [Rs'])
  have hs0 : s 0 = ofMat X₀ := (by simp [s, hR0, hRs0])
  have hs'0 : s' 0 = ofMat V := (by simp [s', V, hR0, hRs0, hR'z, hRs'z, sub_eq_add_neg])
  have hs'_d : HasDerivAt s' (ofMat W) 0 := (hasDerivAt_pi).mpr fun i ↦
    (hasDerivAt_pi).mpr fun j ↦ by
      have h12 := (hasDerivAt_matrix_mul (A := fun τ ↦ R' τ * X₀) (A' := fun _ ↦ (-P) * X₀)
        (B := Rs) (B' := Rs') (hasDerivAt_matrix_mul_const X₀ (A' := fun _ ↦ -P) hR'0)
        (hRs_d 0) i j).fun_add (hasDerivAt_matrix_mul (A := fun τ ↦ R τ * X₀)
          (A' := fun τ ↦ R' τ * X₀) (B := Rs') (B' := fun _ ↦ -P)
          (hasDerivAt_matrix_mul_const X₀ (hR_d 0)) hRs'0 i j)
      rw [← Matrix.add_apply, show ((-P) * X₀ * Rs 0 + R' 0 * X₀ * Rs' 0) +
        (R' 0 * X₀ * Rs' 0 + R 0 * X₀ * (-P)) = W by
          simp only [hR0, hRs0, hR'z, hRs'z, W]; noncomm_ring] at h12
      exact h12.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hsum_d : HasDerivAt (fun t ↦ ∑ i, ∑ j, s' t i j * fderiv ℂ g (s t) (matSingle i j))
      (∑ i, ∑ j, (ofMat W i j * fderiv ℂ g (ofMat X₀) (matSingle i j) +
        ofMat V i j * fderiv ℂ (fun Y ↦ fderiv ℂ g Y (matSingle i j)) (ofMat X₀) (ofMat V))) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have hB : HasDerivAt (fun τ ↦ fderiv ℂ g (s τ) (matSingle i j))
        (fderiv ℂ (fun Y ↦ fderiv ℂ g Y (matSingle i j)) (ofMat X₀) (ofMat V)) 0 := by
      have hfd := (((differentiable_fderiv_dysonBesselKernelFun β d k Q (matSingle i j)
        (s 0)).hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) (hs'0 ▸ hs_d 0)
      rw [hs0] at hfd; exact hfd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    simpa only [hs0, hs'0] using (hasDerivAt_pi.mp (hasDerivAt_pi.mp hs'_d i) j).fun_mul hB
  have h0_d : HasDerivAt (fun t ↦ ∑ i, ∑ j, s' t i j * fderiv ℂ g (s t) (matSingle i j)) 0 0 := by
    simp_rw [show ∀ t, ∑ i, ∑ j, s' t i j * fderiv ℂ g (s t) (matSingle i j) = 0 from fun t ↦ by
      have h := congrArg (fderiv ℂ g (s t)) (matSpace_eq_sum_matSingle (s' t))
      simp only [map_sum, map_smul, smul_eq_mul] at h; rw [← h, h1z t]]
    exact hasDerivAt_const 0 _
  have heq0 := hsum_d.unique h0_d
  have hW_sum : (∑ i, ∑ j, ofMat W i j * fderiv ℂ g (ofMat X₀) (matSingle i j)) =
      fderiv ℂ g (ofMat X₀) (ofMat W) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using
      (congrArg (fderiv ℂ g (ofMat X₀)) (matSpace_eq_sum_matSingle (ofMat W))).symm
  have hV_sum : (∑ i, ∑ j, ofMat V i j *
      fderiv ℂ (fun Y ↦ fderiv ℂ g Y (matSingle i j)) (ofMat X₀) (ofMat V)) =
      fderiv ℂ (fun Y ↦ fderiv ℂ g Y (ofMat V)) (ofMat X₀) (ofMat V) := by
    rw [show fderiv ℂ (fun Y ↦ fderiv ℂ g Y (ofMat V)) (ofMat X₀) (ofMat V) = ∑ i, ∑ j,
        ofMat V i j * fderiv ℂ (fun Y ↦ fderiv ℂ g Y (ofMat V)) (ofMat X₀) (matSingle i j) by
      simpa only [map_sum, map_smul, smul_eq_mul] using
        congrArg (fderiv ℂ (fun Y ↦ fderiv ℂ g Y (ofMat V)) (ofMat X₀))
          (matSpace_eq_sum_matSingle (ofMat V))]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [g]; rw [second_deriv_kernel_symm]
  simp_rw [Finset.sum_add_distrib] at heq0; rwa [hW_sum, hV_sum] at heq0
private lemma second_deriv_givens_add_sub (β : DysonIndex) (d k : ℕ)
    (Q : Mat (β.dual.gamma2 * d)) (X₀ H₁ H₂ : MatSpace (β.dual.gamma2 * d)) {c D : ℂ} (hD : D ≠ 0)
    (h1 : 2 * D * c + fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y
      (D • (H₁ + H₂))) X₀ (D • (H₁ + H₂)) = 0)
    (h2 : 2 * D * c + fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y
      ((Complex.I * D) • (H₁ - H₂))) X₀ ((Complex.I * D) • (H₁ - H₂)) = 0) :
    fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₂) X₀ H₁ = -c / D := by
  rw [second_deriv_kernel_smul_left, second_deriv_kernel_add_left] at h1
  rw [second_deriv_kernel_smul_left, second_deriv_kernel_sub_left] at h2
  simp only [map_smul, smul_eq_mul, map_add, map_sub] at h1 h2
  rw [second_deriv_kernel_symm β d k Q X₀ H₁ H₂] at h1 h2
  set g₁₁ := fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₁) X₀ H₁
  set g₂₁ := fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₂) X₀ H₁
  set g₂₂ := fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₂) X₀ H₂
  have h2' : 2 * D * c - D * (D * (g₁₁ - 2 * g₂₁ + g₂₂)) = 0 := by
    rw [← h2]; ring_nf; rw [Complex.I_sq]; ring
  have hDX : c + D * g₂₁ = 0 :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hD) (by linear_combination h1 + h2')
  exact (eq_div_iff hD).mpr (by linear_combination hDX)

/-! ### Section 3: Matrix Laplacian Duality Across $\beta \in \{1, 2, 4\}$ -/

private lemma two_mul_mat {m : ℕ} (M : Mat m) : 2 * M = (2 : ℂ) • M := by rw [two_mul, two_smul]
private lemma trace_matSingle_mul {m : ℕ} (u v : Fin m) (B : Mat m) :
    Matrix.trace (Matrix.of (matSingle u v) * B) = B v u := by
  rw [matrix_of_matSingle, Matrix.trace_mul_comm, Matrix.trace_mul_single]; simp
private lemma single_mul_diagonal {m : ℕ} (r s : Fin m) (c : ℂ) (w : Fin m → ℂ) :
    Matrix.single r s c * Matrix.diagonal w = Matrix.single r s (c * w s) := by
  ext i j; simp only [Matrix.mul_diagonal, Matrix.single_apply]; split_ifs <;> simp_all
private lemma diagonal_mul_single {m : ℕ} (w : Fin m → ℂ) (r s : Fin m) (c : ℂ) :
    Matrix.diagonal w * Matrix.single r s c = Matrix.single r s (w r * c) := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.single_apply]; split_ifs <;> simp_all
private lemma star_single {m : ℕ} (r s : Fin m) (c : ℂ) :
    star (Matrix.single r s c) = Matrix.single s r (star c) := by
  ext i j; simp only [Matrix.star_apply, Matrix.single_apply]
  by_cases h1 : s = i <;> by_cases h2 : r = j <;> simp [h1, h2, and_comm]
private lemma dysonDiagBlock_of_gamma2_one {βt : DysonIndex} (hγ : βt.gamma2 = 1) {d : ℕ}
    (z : Fin d → ℂ) : dysonDiagBlock βt z =
      Matrix.diagonal (fun i : Fin (βt.gamma2 * d) ↦ z ((finCongr (by rw [hγ, one_mul])) i)) := by
  ext i j; rw [dysonDiagBlock_def]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; congr 1; ext
    exact Nat.mod_eq_of_lt (by simpa [hγ, one_mul] using i.isLt)
  · simp [hij]
private lemma diagBlockCLM_single_of_gamma2_one {βt : DysonIndex} (hγ : βt.gamma2 = 1) {d : ℕ}
    (a : Fin d) : diagBlockCLM βt d (Pi.single a 1) =
      matSingle ((finCongr (by rw [hγ, one_mul])).symm a)
        ((finCongr (by rw [hγ, one_mul])).symm a) := by
  let e : Fin d ≃ Fin (βt.gamma2 * d) := (finCongr (by rw [hγ, one_mul])).symm
  change diagBlockCLM βt d (Pi.single a 1) = matSingle (e a) (e a)
  rw [diagBlockCLM_eq_ofMat, dysonDiagBlock_of_gamma2_one hγ]
  ext i j; simp only [ofMat, matSingle, Matrix.diagonal_apply, Matrix.single_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, and_self, show (finCongr (by rw [hγ, one_mul])) i = a ↔
      e a = i from ⟨fun h ↦ ((finCongr _).eq_symm_apply.mpr h).symm,
      fun h ↦ (finCongr _).eq_symm_apply.mp h.symm⟩]
  · simp [hij, show ¬ (e a = i ∧ e a = j) from fun h ↦ hij (h.1.symm.trans h.2)]
private lemma two_by_two_alg {m : ℕ} {u v : Fin m} (huv : u ≠ v) (c₁ c₂ : ℂ) (w : Fin m → ℂ) :
    let P : Mat m := Matrix.single u u 1 + Matrix.single v v 1
    let K : Mat m := c₁ • Matrix.single u v 1 + c₂ • Matrix.single v u 1
    P * P = P ∧ K * P = K ∧ P * K = K ∧ K * K = (c₁ * c₂) • P ∧
      K * Matrix.diagonal w - Matrix.diagonal w * K =
        (w v - w u) • (c₁ • Matrix.single u v 1 - c₂ • Matrix.single v u 1) ∧
      P * Matrix.diagonal w + Matrix.diagonal w * P =
        (2 : ℂ) • (w u • Matrix.single u u 1 + w v • Matrix.single v v 1) ∧
      K * Matrix.diagonal w * K =
        (c₁ * c₂) • (w v • Matrix.single u u 1 + w u • Matrix.single v v 1) := by
  intro P K; have hvu : v ≠ u := huv.symm; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [P, Matrix.add_mul, Matrix.mul_add, huv, hvu]
  · simp [K, P, Matrix.add_mul, Matrix.mul_add, huv, hvu]; abel
  · simp [K, P, Matrix.add_mul, Matrix.mul_add, huv, hvu]
  · simp only [K, P, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ huv,
      Matrix.single_mul_single_of_ne _ _ _ _ hvu, one_mul, smul_zero, add_zero, zero_add, smul_add,
      mul_comm c₂ c₁]; abel
  · simp only [K, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
      single_mul_diagonal, diagonal_mul_single, one_mul, mul_one]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]; split_ifs <;> simp_all <;> ring
  · simp only [P, Matrix.add_mul, Matrix.mul_add, single_mul_diagonal, diagonal_mul_single,
      one_mul, mul_one]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]; split_ifs <;> simp_all <;> ring
  · simp only [K, Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, mul_smul_comm,
      single_mul_diagonal, one_mul, mul_one, Matrix.smul_single, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ huv, Matrix.single_mul_single_of_ne _ _ _ _ hvu]
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> simp_all <;> ring
private lemma two_by_two_givens {m : ℕ} {u v : Fin m} (huv : u ≠ v) {c₁ c₂ : ℂ}
    (hc : c₁ * c₂ = -1) (hs1 : star c₁ = -c₂) (w : Fin m → ℂ) :
    let P : Mat m := Matrix.single u u 1 + Matrix.single v v 1
    let K : Mat m := c₁ • Matrix.single u v 1 + c₂ • Matrix.single v u 1
    star K = -K ∧ star P = P ∧ K * K = -P ∧ P * P = P ∧ K * P = K ∧ P * K = K ∧
      K * Matrix.diagonal w - Matrix.diagonal w * K =
        (w v - w u) • (c₁ • Matrix.single u v 1 - c₂ • Matrix.single v u 1) ∧
      -(P * Matrix.diagonal w + Matrix.diagonal w * P) - 2 * K * Matrix.diagonal w * K =
        (2 * (w v - w u)) • (Matrix.single u u 1 - Matrix.single v v 1) := by
  intro P K
  have hs2 : star c₂ = -c₁ := by
    simpa only [star_neg, star_star, neg_eq_iff_eq_neg] using (congrArg star hs1).symm
  obtain ⟨hPsq, hKP, hPK, hKsq, hV, hPD, hKDK⟩ := two_by_two_alg huv c₁ c₂ w
  refine ⟨?_, by simp [P, star_single], by rw [hKsq, hc, neg_one_smul], hPsq, hKP, hPK, hV, ?_⟩
  · simp only [K, star_add, star_smul, star_single, star_one, hs1, hs2, neg_add, neg_smul, add_comm]
  · rw [two_mul_mat, smul_mul_assoc, smul_mul_assoc, hPD, hKDK, hc, neg_one_smul, smul_neg,
      sub_neg_eq_add]; simp only [smul_add, smul_sub, smul_smul]; module
private lemma givens_K1_of_gamma2_one (β : DysonIndex) (hγ2 : β.dual.gamma2 = 1)
    (d k : ℕ) (z q : Fin d → ℂ) {a b : Fin d} (hab : a ≠ b)
    (hmem : ∀ t : ℝ,
      let e : Fin d ≃ Fin (β.dual.gamma2 * d) := (finCongr (by rw [hγ2, one_mul])).symm
      let P : Mat (β.dual.gamma2 * d) :=
        Matrix.single (e a) (e a) 1 + Matrix.single (e b) (e b) 1
      let K₁ : Mat (β.dual.gamma2 * d) :=
        (1 : ℂ) • Matrix.single (e a) (e b) 1 + (-1 : ℂ) • Matrix.single (e b) (e a) 1
      star K₁ = -K₁ → star P = P → K₁ * K₁ = -P → P * P = P → K₁ * P = K₁ → P * K₁ = K₁ →
        givensMatrix K₁ P t ∈ dysonUnitaryCarrier β.dual d) :
    let e : Fin d ≃ Fin (β.dual.gamma2 * d) := (finCongr (by rw [hγ2, one_mul])).symm
    let g := dysonBesselKernelFun β d k (dysonDiagBlock β.dual q)
    let X₀ := ofMat (dysonDiagBlock β.dual z)
    2 * (z b - z a) * (fderiv ℂ g X₀ (matSingle (e a) (e a)) -
        fderiv ℂ g X₀ (matSingle (e b) (e b))) +
      fderiv ℂ (fun Y ↦ fderiv ℂ g Y ((z b - z a) •
          (matSingle (e a) (e b) + matSingle (e b) (e a)))) X₀
        ((z b - z a) • (matSingle (e a) (e b) + matSingle (e b) (e a))) = 0 := by
  intro e g X₀; have huv : e a ≠ e b := fun h ↦ hab (e.injective h)
  let w : Fin (β.dual.gamma2 * d) → ℂ := fun i ↦ z ((finCongr (by rw [hγ2, one_mul])) i)
  have hX : dysonDiagBlock β.dual z = Matrix.diagonal w := dysonDiagBlock_of_gamma2_one hγ2 z
  let P : Mat (β.dual.gamma2 * d) := Matrix.single (e a) (e a) 1 + Matrix.single (e b) (e b) 1
  let K₁ : Mat (β.dual.gamma2 * d) :=
    (1 : ℂ) • Matrix.single (e a) (e b) 1 + (-1 : ℂ) • Matrix.single (e b) (e a) 1
  obtain ⟨hK1s, hPs, hK1sq, hPsq, hK1P, hPK1, hV1, hW1⟩ :=
    two_by_two_givens huv (c₁ := 1) (c₂ := -1) (by norm_num) (by simp) w
  have heq1 := second_deriv_givens_eq_zero β d k (dysonDiagBlock β.dual q) (dysonDiagBlock β.dual z)
    K₁ P hK1s hPs fun t ↦ by
      simpa [g, X₀, dysonBesselKernelFun_def] using matrixBesselMomentKernel_conj β d k
        ⟨givensMatrix K₁ P t,
          DysonUnitaryGroup.mem_carrier_iff.mpr (hmem t hK1s hPs hK1sq hPsq hK1P hPK1)⟩
        (dysonDiagBlock β.dual z) (dysonDiagBlock β.dual q)
  rw [hX, hV1, hW1, show w (e a) = z a by simp [w, e], show w (e b) = z b by simp [w, e], ← hX]
    at heq1
  simp only [one_smul, neg_smul, sub_neg_eq_add, ofMat_smul, ofMat_add, ofMat_sub, ofMat_single]
    at heq1
  simpa only [map_smul, map_sub, smul_eq_mul] using heq1
private lemma givens_pair_unitary (d k : ℕ) (z q : Fin d → ℂ) {a b : Fin d}
    (hab : a ≠ b) (hz : z a ≠ z b) :
    let e : Fin d ≃ Fin (DysonIndex.unitary.dual.gamma2 * d) :=
      (finCongr (by rw [DysonIndex.gamma2_dual, DysonIndex.gamma1_unitary, one_mul])).symm
    let g := dysonBesselKernelFun DysonIndex.unitary d k (dysonDiagBlock DysonIndex.unitary.dual q)
    let X₀ := ofMat (dysonDiagBlock DysonIndex.unitary.dual z)
    fderiv ℂ (fun Y ↦ fderiv ℂ g Y (matSingle (e b) (e a))) X₀ (matSingle (e a) (e b)) =
      (fderiv ℂ g X₀ (matSingle (e a) (e a)) - fderiv ℂ g X₀ (matSingle (e b) (e b))) /
        (z a - z b) := by
  intro e g X₀; have huv : e a ≠ e b := fun h ↦ hab (e.injective h)
  let w : Fin (DysonIndex.unitary.dual.gamma2 * d) → ℂ := fun i ↦ z (e.symm i)
  have hX : dysonDiagBlock DysonIndex.unitary.dual z = Matrix.diagonal w :=
    dysonDiagBlock_of_gamma2_one (by simp) z
  let P : Mat (DysonIndex.unitary.dual.gamma2 * d) :=
    Matrix.single (e a) (e a) 1 + Matrix.single (e b) (e b) 1
  let K₂ : Mat (DysonIndex.unitary.dual.gamma2 * d) :=
    Complex.I • Matrix.single (e a) (e b) 1 + Complex.I • Matrix.single (e b) (e a) 1
  obtain ⟨hK2s, hPs, hK2sq, hPsq, hK2P, hPK2, hV2, hW2⟩ :=
    two_by_two_givens huv (c₁ := Complex.I) (c₂ := Complex.I) Complex.I_mul_I (by simp) w
  have heq1 := givens_K1_of_gamma2_one DysonIndex.unitary (by simp) d k z q hab
    fun t h1 h2 h3 h4 h5 h6 ↦ givensMatrix_mem_unitary DysonIndex.dual_unitary h1 h2 h3 h4 h5 h6 t
  have heq2 := second_deriv_givens_eq_zero DysonIndex.unitary d k
    (dysonDiagBlock DysonIndex.unitary.dual q) (dysonDiagBlock DysonIndex.unitary.dual z) K₂ P
    hK2s hPs fun t ↦ by
      simpa [g, X₀, dysonBesselKernelFun_def] using matrixBesselMomentKernel_conj DysonIndex.unitary
        d k ⟨givensMatrix K₂ P t, DysonUnitaryGroup.mem_carrier_iff.mpr
          (givensMatrix_mem_unitary DysonIndex.dual_unitary hK2s hPs hK2sq hPsq hK2P hPK2 t)⟩
        (dysonDiagBlock DysonIndex.unitary.dual z) (dysonDiagBlock DysonIndex.unitary.dual q)
  rw [hX, hV2, hW2, show w (e a) = z a by simp [w], show w (e b) = z b by simp [w], ← hX] at heq2
  conv at heq2 => lhs; rhs; rw [← smul_sub, smul_smul, mul_comm (z b - z a) Complex.I]
  simp only [ofMat_smul, ofMat_sub, ofMat_single] at heq2
  conv at heq2 => lhs; lhs; rw [map_smul, map_sub, smul_eq_mul]
  have hD : z b - z a ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [second_deriv_givens_add_sub DysonIndex.unitary d k (dysonDiagBlock DysonIndex.unitary.dual q)
    X₀ (matSingle (e a) (e b)) (matSingle (e b) (e a)) hD heq1 heq2]
  field_simp [sub_ne_zero.mpr hz, hD]; ring
private lemma conjQ_orthogonal_transpose {βt : DysonIndex} (hβ : βt = DysonIndex.orthogonal)
    {d : ℕ} (q : Fin d → ℂ) (U : DysonUnitaryGroup βt d) :
    ((U : Mat (βt.gamma2 * d)) * dysonDiagBlock βt q * star (U : Mat (βt.gamma2 * d)))ᵀ =
      (U : Mat (βt.gamma2 * d)) * dysonDiagBlock βt q * star (U : Mat (βt.gamma2 * d)) := by
  subst hβ; let Um : Mat (DysonIndex.orthogonal.gamma2 * d) := (U : Mat _)
  have hUm := DysonUnitaryGroup.mem_carrier_iff.mp U.2
  rw [dysonUnitaryCarrier_def] at hUm; simp only [DysonIndex.orthogonal_val, ↓reduceIte] at hUm
  have hsUt : (star Um)ᵀ = Um := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_transpose, hUm.2]
  have hUT : Umᵀ = star Um := by rw [← Matrix.transpose_inj, Matrix.transpose_transpose, hsUt]
  have hQt : (dysonDiagBlock DysonIndex.orthogonal q)ᵀ =
      dysonDiagBlock DysonIndex.orthogonal q := by
    rw [dysonDiagBlock_def, Matrix.diagonal_transpose]
  change (Um * dysonDiagBlock DysonIndex.orthogonal q * star Um)ᵀ = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hsUt, hQt, hUT, Matrix.mul_assoc]
private lemma givens_pair_symplectic (d k : ℕ) (z q : Fin d → ℂ) {a b : Fin d}
    (hab : a ≠ b) (hz : z a ≠ z b) :
    let e : Fin d ≃ Fin (DysonIndex.symplectic.dual.gamma2 * d) :=
      (finCongr (by rw [DysonIndex.gamma2_dual, DysonIndex.gamma1_symplectic, one_mul])).symm
    let g := dysonBesselKernelFun DysonIndex.symplectic d k
      (dysonDiagBlock DysonIndex.symplectic.dual q)
    let X₀ := ofMat (dysonDiagBlock DysonIndex.symplectic.dual z)
    fderiv ℂ (fun Y ↦ fderiv ℂ g Y (matSingle (e b) (e a))) X₀ (matSingle (e a) (e b)) =
      (1 / 2 : ℂ) * (fderiv ℂ g X₀ (matSingle (e a) (e a)) -
        fderiv ℂ g X₀ (matSingle (e b) (e b))) / (z a - z b) := by
  intro e g X₀
  have heq1 := givens_K1_of_gamma2_one DysonIndex.symplectic (by simp) d k z q hab
    fun t h1 h2 h3 h4 h5 h6 ↦ givensMatrix_mem_orthogonal DysonIndex.dual_symplectic h1 h2 h3 h4 h5
      h6 (by ext i j; simp [Matrix.map_apply, Matrix.single_apply])
      (by ext i j; simp [Matrix.map_apply, Matrix.single_apply]) t
  dsimp only at heq1; rw [second_deriv_kernel_smul_left, second_deriv_kernel_add_left] at heq1
  simp only [map_smul, map_add, smul_eq_mul] at heq1
  have htr : ∀ U : DysonUnitaryGroup DysonIndex.symplectic.dual d,
      Matrix.trace (Matrix.of (matSingle (e a) (e b)) * ((U : Mat _) *
        dysonDiagBlock DysonIndex.symplectic.dual q * star (U : Mat _))) =
      Matrix.trace (Matrix.of (matSingle (e b) (e a)) * ((U : Mat _) *
        dysonDiagBlock DysonIndex.symplectic.dual q * star (U : Mat _))) := fun U ↦ by
    rw [trace_matSingle_mul, trace_matSingle_mul]
    simpa [Matrix.transpose_apply] using
      congrFun (congrFun (conjQ_orthogonal_transpose DysonIndex.dual_symplectic q U) (e a)) (e b)
  have hdeq : ∀ H₁ H₂ : MatSpace (DysonIndex.symplectic.dual.gamma2 * d),
      (H₁ = matSingle (e a) (e b) ∨ H₁ = matSingle (e b) (e a)) →
      (H₂ = matSingle (e a) (e b) ∨ H₂ = matSingle (e b) (e a)) →
      fderiv ℂ (fun Y ↦ fderiv ℂ g Y H₁) X₀ H₂ = fderiv ℂ
        (fun Y ↦ fderiv ℂ g Y (matSingle (e b) (e a))) X₀ (matSingle (e a) (e b)) := by
    intro H₁ H₂ h1 h2; dsimp only [g, X₀]
    rw [fderiv_fderiv_dysonBesselKernelFun, fderiv_fderiv_dysonBesselKernelFun]
    exact integral_congr_ae (ae_of_all _ fun U ↦ by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp only [htr U])
  rw [hdeq _ _ (Or.inl rfl) (Or.inl rfl), hdeq _ _ (Or.inl rfl) (Or.inr rfl),
    hdeq _ _ (Or.inr rfl) (Or.inr rfl)] at heq1
  have hlin : 2 * (fderiv ℂ g X₀ (matSingle (e a) (e a)) - fderiv ℂ g X₀ (matSingle (e b) (e b))) +
      (z b - z a) * (4 * fderiv ℂ (fun Y ↦ fderiv ℂ g Y (matSingle (e b) (e a))) X₀
        (matSingle (e a) (e b))) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr hz.symm) (by linear_combination heq1)
  exact (eq_div_iff (sub_ne_zero.mpr hz)).mpr (by linear_combination -(1 / 4 : ℂ) * hlin)
private lemma laplacian_sum_to_rawCalogero (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ)
    (hz : ∀ a b : Fin d, a ≠ b → z a ≠ z b)
    (hlap : (β.gamma1 : ℂ) * matrixLaplacianOp (dysonDiagBlock β.dual z)
          (dysonBesselKernelFun β d k (dysonDiagBlock β.dual q)) =
      ∑ a : Fin d, z a ^ 2 *
          fderiv ℂ (fun y ↦ fderiv ℂ (fun x ↦ dysonBesselMoment β d k x q) y (Pi.single a 1))
            z (Pi.single a 1) +
        (2 / (β : ℂ)) * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, 2 * z a * z b *
            ((fderiv ℂ (fun x ↦ dysonBesselMoment β d k x q) z (Pi.single a 1) -
              fderiv ℂ (fun x ↦ dysonBesselMoment β d k x q) z (Pi.single b 1)) /
              (z a - z b))) :
    (β.gamma1 : ℂ) * matrixLaplacianOp (dysonDiagBlock β.dual z)
          (dysonBesselKernelFun β d k (dysonDiagBlock β.dual q)) =
      rawCalogeroDiffOp β (fun x ↦ dysonBesselMoment β d k x q) z -
        (1 + (2 / (β : ℂ)) * ((d : ℂ) - 1)) * (k : ℂ) * dysonBesselMoment β d k z q := by
  let f : (Fin d → ℂ) → ℂ := fun x ↦ dysonBesselMoment β d k x q
  have hpair_sum : (2 / (β : ℂ)) * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, 2 * z a * z b *
          ((fderiv ℂ f z (Pi.single a 1) - fderiv ℂ f z (Pi.single b 1)) / (z a - z b)) =
        (2 / (β : ℂ)) * ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, ((z a + z b) / (z a - z b)) *
            (z a * fderiv ℂ f z (Pi.single a 1) - z b * fderiv ℂ f z (Pi.single b 1)) -
          (2 / (β : ℂ)) * ((d : ℂ) - 1) * ∑ a : Fin d, z a * fderiv ℂ f z (Pi.single a 1) := by
    rw [show ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, 2 * z a * z b * ((fderiv ℂ f z (Pi.single a 1) -
          fderiv ℂ f z (Pi.single b 1)) / (z a - z b)) = ∑ a : Fin d, ∑ b ∈ Finset.Ioi a,
        (((z a + z b) / (z a - z b)) * (z a * fderiv ℂ f z (Pi.single a 1) -
          z b * fderiv ℂ f z (Pi.single b 1)) - (z a * fderiv ℂ f z (Pi.single a 1) +
          z b * fderiv ℂ f z (Pi.single b 1))) from Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b hb ↦ pair_kernel_identity (z a) (z b) _ _
        (hz a b (ne_of_lt (Finset.mem_Ioi.mp hb)))]
    simp_rw [Finset.sum_sub_distrib]
    rw [sum_Ioi_add_eq_mul_sum_C d (fun a ↦ z a * fderiv ℂ f z (Pi.single a 1)), mul_sub, mul_assoc]
  have heuler := euler_dysonBesselMoment β d k z q
  rw [hlap, hpair_sum, rawCalogeroDiffOp_def]; dsimp only [f] at heuler ⊢
  simp_rw [Finset.sum_add_distrib]
  linear_combination -(1 + (2 / (β : ℂ)) * ((d : ℂ) - 1)) * heuler
private lemma laplacian_eq_of_gamma2_one (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ)
    (hγ1 : β.gamma1 = 1) (hγ2 : β.dual.gamma2 = 1) (hz : ∀ a b : Fin d, a ≠ b → z a ≠ z b)
    (hpair : ∀ a b : Fin d, a ≠ b →
      let e : Fin d ≃ Fin (β.dual.gamma2 * d) := (finCongr (by rw [hγ2, one_mul])).symm
      let g := dysonBesselKernelFun β d k (dysonDiagBlock β.dual q)
      let X₀ := ofMat (dysonDiagBlock β.dual z)
      fderiv ℂ (fun Y ↦ fderiv ℂ g Y (matSingle (e b) (e a))) X₀ (matSingle (e a) (e b)) =
        (2 / (β : ℂ)) *
          (fderiv ℂ g X₀ (matSingle (e a) (e a)) - fderiv ℂ g X₀ (matSingle (e b) (e b))) /
          (z a - z b)) :
    (β.gamma1 : ℂ) * matrixLaplacianOp (dysonDiagBlock β.dual z)
          (dysonBesselKernelFun β d k (dysonDiagBlock β.dual q)) =
      rawCalogeroDiffOp β (fun x ↦ dysonBesselMoment β d k x q) z -
        (1 + (2 / (β : ℂ)) * ((d : ℂ) - 1)) * (k : ℂ) * dysonBesselMoment β d k z q := by
  let e : Fin d ≃ Fin (β.dual.gamma2 * d) := (finCongr (by rw [hγ2, one_mul])).symm
  let g := dysonBesselKernelFun β d k (dysonDiagBlock β.dual q)
  let f : (Fin d → ℂ) → ℂ := fun x ↦ dysonBesselMoment β d k x q
  let X₀ : MatSpace (β.dual.gamma2 * d) := ofMat (dysonDiagBlock β.dual z)
  have hf1 : ∀ a : Fin d, fderiv ℂ f z (Pi.single a 1) =
      fderiv ℂ g X₀ (matSingle (e a) (e a)) := fun a ↦ by
    rw [fderiv_dysonBesselMoment_left, diagBlockCLM_single_of_gamma2_one hγ2, diagBlockCLM_eq_ofMat]
  have hf2 : ∀ a : Fin d, fderiv ℂ (fun y ↦ fderiv ℂ f y (Pi.single a 1)) z (Pi.single a 1) =
      fderiv ℂ (fun Y ↦ fderiv ℂ g Y (matSingle (e a) (e a))) X₀ (matSingle (e a) (e a)) :=
    fun a ↦ by rw [fderiv_fderiv_dysonBesselMoment_left, diagBlockCLM_single_of_gamma2_one hγ2,
      diagBlockCLM_eq_ofMat]
  have hdiag := dysonDiagBlock_of_gamma2_one hγ2 z
  refine laplacian_sum_to_rawCalogero β d k z q hz ?_
  rw [hγ1, Nat.cast_one, one_mul, hdiag, matrixLaplacianOp_diagonal]
  simp_rw [show (fun i j ↦ Matrix.diagonal (fun i ↦ z ((finCongr (by rw [hγ2, one_mul])) i)) i j) =
    X₀ by rw [← hdiag]; rfl]
  rw [← Equiv.sum_comp e]; simp_rw [← Equiv.sum_comp e, show ∀ a : Fin d,
    (finCongr (by rw [hγ2, one_mul])) (e a) = a from fun a ↦ by simp [e]]
  let A : Fin d → Fin d → ℂ := fun a b ↦
    z a * z b * fderiv ℂ (fun Y ↦ fderiv ℂ g Y (matSingle (e b) (e a))) X₀ (matSingle (e a) (e b))
  have hcomm : ∀ a b, A a b = A b a := fun a b ↦ by
    dsimp only [A]; rw [mul_comm (z a) (z b), second_deriv_kernel_symm]
  change ∑ a : Fin d, ∑ b : Fin d, A a b = _
  rw [sum_diag_add_two_sum_Ioi A hcomm]; congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [A]; rw [← hf2 a, sq]
  · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl
      fun b hb ↦ ?_
    dsimp only [A]; rw [hpair a b (ne_of_lt (Finset.mem_Ioi.mp hb)), hf1 a, hf1 b]; ring

private noncomputable def sympEquiv {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) (d : ℕ) :
    Fin d ⊕ Fin d ≃ Fin (βt.gamma2 * d) :=
  (dysonSplitEquiv d).trans (finCongr (by rw [hβ, DysonIndex.gamma2_symplectic]))
private def sympBlock {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (M₁ M₂ M₃ M₄ : Mat d) : Mat (βt.gamma2 * d) :=
  Matrix.reindex (sympEquiv hβ d) (sympEquiv hβ d) (Matrix.fromBlocks M₁ M₂ M₃ M₄)
private lemma sympBlock_eq_alg {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (M₁ M₂ M₃ M₄ : Mat d) : sympBlock hβ M₁ M₂ M₃ M₄ =
      Matrix.reindexAlgEquiv ℂ ℂ (sympEquiv hβ d) (Matrix.fromBlocks M₁ M₂ M₃ M₄) :=
  (congrFun (Matrix.coe_reindexAlgEquiv ℂ ℂ (sympEquiv hβ d)) _).symm
private lemma sympBlock_add {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Mat d) : sympBlock hβ A₁ A₂ A₃ A₄ + sympBlock hβ B₁ B₂ B₃ B₄ =
      sympBlock hβ (A₁ + B₁) (A₂ + B₂) (A₃ + B₃) (A₄ + B₄) := by
  simp only [sympBlock_eq_alg, ← map_add, Matrix.fromBlocks_add]
private lemma sympBlock_neg {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (A₁ A₂ A₃ A₄ : Mat d) : -sympBlock hβ A₁ A₂ A₃ A₄ =
      sympBlock hβ (-A₁) (-A₂) (-A₃) (-A₄) := by
  simp only [sympBlock_eq_alg, ← map_neg, Matrix.fromBlocks_neg]
private lemma sympBlock_sub {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Mat d) : sympBlock hβ A₁ A₂ A₃ A₄ - sympBlock hβ B₁ B₂ B₃ B₄ =
      sympBlock hβ (A₁ - B₁) (A₂ - B₂) (A₃ - B₃) (A₄ - B₄) := by
  simp only [sub_eq_add_neg, sympBlock_neg, sympBlock_add]
private lemma sympBlock_smul_diag {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (c : ℂ) (A₁ A₄ : Mat d) : sympBlock hβ (c • A₁) 0 0 (c • A₄) =
      c • sympBlock hβ A₁ 0 0 A₄ := by
  simp only [sympBlock_eq_alg, ← map_smul, Matrix.fromBlocks_smul, smul_zero]
private lemma sympBlock_smul_off {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (c : ℂ) (A₂ A₃ : Mat d) : sympBlock hβ 0 (c • A₂) (c • A₃) 0 =
      c • sympBlock hβ 0 A₂ A₃ 0 := by
  simp only [sympBlock_eq_alg, ← map_smul, Matrix.fromBlocks_smul, smul_zero]
private lemma sympBlock_mul {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : Mat d) : sympBlock hβ A₁ A₂ A₃ A₄ * sympBlock hβ B₁ B₂ B₃ B₄ =
      sympBlock hβ (A₁ * B₁ + A₂ * B₃) (A₁ * B₂ + A₂ * B₄)
        (A₃ * B₁ + A₄ * B₃) (A₃ * B₂ + A₄ * B₄) := by
  simp only [sympBlock_eq_alg, ← map_mul, Matrix.fromBlocks_multiply]
private lemma sympBlock_transpose {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (A₁ A₂ A₃ A₄ : Mat d) : (sympBlock hβ A₁ A₂ A₃ A₄)ᵀ = sympBlock hβ A₁ᵀ A₃ᵀ A₂ᵀ A₄ᵀ := by
  simp only [sympBlock, Matrix.transpose_reindex, Matrix.fromBlocks_transpose]
private lemma sympBlock_star {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (A₁ A₂ A₃ A₄ : Mat d) : star (sympBlock hβ A₁ A₂ A₃ A₄) =
      sympBlock hβ (star A₁) (star A₃) (star A₂) (star A₄) := by
  simp only [sympBlock, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
    Matrix.fromBlocks_conjTranspose]
private lemma sympBlock_J {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) (d : ℕ) :
    sympBlock hβ (0 : Mat d) (-1) 1 0 = dysonSymplecticForm βt d := by
  subst hβ; rw [dysonSymplecticForm_symplectic, dysonSymplecticJ_def]; ext i j
  simp only [sympBlock, sympEquiv, Matrix.J, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_trans_apply]; congr 2
private lemma sympBlock_ext {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    {M₁ M₂ M₃ M₄ : Mat d} {T : Mat (βt.gamma2 * d)}
    (h1 : ∀ x y, M₁ x y = T (sympEquiv hβ d (Sum.inl x)) (sympEquiv hβ d (Sum.inl y)))
    (h2 : ∀ x y, M₂ x y = T (sympEquiv hβ d (Sum.inl x)) (sympEquiv hβ d (Sum.inr y)))
    (h3 : ∀ x y, M₃ x y = T (sympEquiv hβ d (Sum.inr x)) (sympEquiv hβ d (Sum.inl y)))
    (h4 : ∀ x y, M₄ x y = T (sympEquiv hβ d (Sum.inr x)) (sympEquiv hβ d (Sum.inr y))) :
    sympBlock hβ M₁ M₂ M₃ M₄ = T := by
  ext i j; obtain ⟨x | x, rfl⟩ := (sympEquiv hβ d).surjective i <;>
    obtain ⟨y | y, rfl⟩ := (sympEquiv hβ d).surjective j <;> simp [sympBlock, h1, h2, h3, h4]
private lemma sympBlock_single {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (a b : Fin d) :
    sympBlock hβ (Matrix.single a b (1 : ℂ)) 0 0 0 =
        Matrix.single (sympEquiv hβ d (Sum.inl a)) (sympEquiv hβ d (Sum.inl b)) 1 ∧
      sympBlock hβ 0 0 0 (Matrix.single a b (1 : ℂ)) =
        Matrix.single (sympEquiv hβ d (Sum.inr a)) (sympEquiv hβ d (Sum.inr b)) 1 ∧
      sympBlock hβ 0 (Matrix.single a b (1 : ℂ)) 0 0 =
        Matrix.single (sympEquiv hβ d (Sum.inl a)) (sympEquiv hβ d (Sum.inr b)) 1 ∧
      sympBlock hβ 0 0 (Matrix.single a b (1 : ℂ)) 0 =
        Matrix.single (sympEquiv hβ d (Sum.inr a)) (sympEquiv hβ d (Sum.inl b)) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine sympBlock_ext hβ ?_ ?_ ?_ ?_ <;> intro x y <;>
    simp [Matrix.single_apply, (sympEquiv hβ d).injective.eq_iff]
private lemma sympBlock_diag {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (z : Fin d → ℂ) :
    sympBlock hβ (Matrix.diagonal z) 0 0 (Matrix.diagonal z) = dysonDiagBlock βt z := by
  subst hβ; rw [dysonDiagBlock_def]; refine sympBlock_ext rfl ?_ ?_ ?_ ?_ <;> intro x y
  · by_cases hxy : x = y
    · subst hxy; simp only [Matrix.diagonal_apply_eq]; congr 2; ext
      change x.1 = (dysonSplitEquiv d (Sum.inl x)).1 % d
      rw [dysonSplitEquiv_inl_val, Nat.mod_eq_of_lt x.isLt]
    · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _
        ((sympEquiv rfl d).injective.ne (Sum.inl_injective.ne hxy))]
  · rw [Matrix.zero_apply, Matrix.diagonal_apply_ne _
      ((sympEquiv rfl d).injective.ne Sum.inl_ne_inr)]
  · rw [Matrix.zero_apply, Matrix.diagonal_apply_ne _
      ((sympEquiv rfl d).injective.ne Sum.inr_ne_inl)]
  · by_cases hxy : x = y
    · subst hxy; simp only [Matrix.diagonal_apply_eq]; congr 2; ext
      change x.1 = (dysonSplitEquiv d (Sum.inr x)).1 % d
      rw [dysonSplitEquiv_inr_val, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
    · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _
        ((sympEquiv rfl d).injective.ne (Sum.inr_injective.ne hxy))]
private abbrev oDim (d : ℕ) : ℕ := oDual.gamma2 * d
private abbrev sympB {d : ℕ} := sympBlock DysonIndex.dual_orthogonal (d := d)
private abbrev sympP {d : ℕ} (a b : Fin d) :=
  sympB (Matrix.single a a 1 + Matrix.single b b 1) 0 0 (Matrix.single a a 1 + Matrix.single b b 1)
private abbrev sympD {d : ℕ} (z : Fin d → ℂ) := sympB (Matrix.diagonal z) 0 0 (Matrix.diagonal z)
private abbrev sympG (d k : ℕ) (q : Fin d → ℂ) :=
  dysonBesselKernelFun DysonIndex.orthogonal d k (dysonDiagBlock oDual q)
private abbrev sympX {d : ℕ} (z : Fin d → ℂ) : MatSpace (oDim d) := ofMat (dysonDiagBlock oDual z)
private abbrev sympF (d k : ℕ) (q x : Fin d → ℂ) : ℂ :=
  dysonBesselMoment DysonIndex.orthogonal d k x q
private abbrev conjB {d : ℕ} (q : Fin d → ℂ) (U : DysonUnitaryGroup oDual d) : Mat (oDim d) :=
  (U : Mat _) * dysonDiagBlock oDual q * star (U : Mat _)
private lemma conjQ_symplectic_entries {βt : DysonIndex} (hβ : βt = DysonIndex.symplectic) {d : ℕ}
    (q : Fin d → ℂ) (U : DysonUnitaryGroup βt d) :
    let B := (U : Mat (βt.gamma2 * d)) * dysonDiagBlock βt q * star (U : Mat (βt.gamma2 * d))
    (∀ a b : Fin d, B (sympEquiv hβ d (Sum.inr a)) (sympEquiv hβ d (Sum.inr b)) =
        B (sympEquiv hβ d (Sum.inl b)) (sympEquiv hβ d (Sum.inl a))) ∧
      (∀ a b : Fin d, B (sympEquiv hβ d (Sum.inl a)) (sympEquiv hβ d (Sum.inr b)) =
        -B (sympEquiv hβ d (Sum.inl b)) (sympEquiv hβ d (Sum.inr a))) ∧
      (∀ a b : Fin d, B (sympEquiv hβ d (Sum.inr a)) (sympEquiv hβ d (Sum.inl b)) =
        -B (sympEquiv hβ d (Sum.inr b)) (sympEquiv hβ d (Sum.inl a))) := by
  subst hβ; intro B; let Um : Mat (DysonIndex.symplectic.gamma2 * d) := (U : Mat _)
  let Q := dysonDiagBlock DysonIndex.symplectic q
  let J := dysonSymplecticForm DysonIndex.symplectic d
  have hUs : Um * J * Umᵀ = J := by
    have hUm := DysonUnitaryGroup.mem_carrier_iff.mp U.2
    rw [dysonUnitaryCarrier_def] at hUm; simp only [DysonIndex.symplectic_val, ↓reduceIte] at hUm
    exact hUm.2
  have hJT : Jᵀ = -J := by
    dsimp only [J]; rw [dysonSymplecticForm_transpose]
    simp only [DysonIndex.symplectic_val, ↓reduceIte]
  have hJsq : J * J = -1 := by
    dsimp only [J]; rw [dysonSymplecticForm_sq]; simp only [DysonIndex.symplectic_val, ↓reduceIte]
  have hJtJ : Jᵀ * J = 1 := by rw [hJT, neg_mul, hJsq, neg_neg]
  have hUtstar : Umᵀ * (star Um)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, DysonUnitaryGroup.star_mul_self U, Matrix.transpose_one]
  have hsUt : (star Um)ᵀ = J * Um * Jᵀ := calc
    (star Um)ᵀ = Jᵀ * ((Um * J * Umᵀ) * (star Um)ᵀ) := by
        rw [hUs, ← Matrix.mul_assoc, hJtJ, Matrix.one_mul]
    _ = Jᵀ * Um * J * (Umᵀ * (star Um)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = J * Um * Jᵀ := by
        rw [hUtstar, Matrix.mul_one, hJT]; simp only [Matrix.neg_mul, Matrix.mul_neg]
  have hUT : Umᵀ = Jᵀ * star Um * J := calc
    Umᵀ = Jᵀ * ((star Um * Um) * J * Umᵀ) := by
        rw [DysonUnitaryGroup.star_mul_self U, Matrix.one_mul, ← Matrix.mul_assoc, hJtJ,
          Matrix.one_mul]
    _ = Jᵀ * star Um * (Um * J * Umᵀ) := by simp only [Matrix.mul_assoc]
    _ = Jᵀ * star Um * J := by rw [hUs]
  have hJQ : Jᵀ * Q * Jᵀ = -Q := by
    rw [hJT, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc,
      dysonDiagBlock_symplectic_comm q, ← Matrix.mul_assoc, hJsq, Matrix.neg_mul, Matrix.one_mul]
  have hBT : Bᵀ = J * B * Jᵀ := calc
    Bᵀ = (star Um)ᵀ * Qᵀ * Umᵀ := by
        change (Um * Q * star Um)ᵀ = _; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = J * Um * (-Q) * star Um * J := by
        rw [hsUt, (by simp [Q, dysonDiagBlock_def] : Qᵀ = Q), hUT, ← hJQ]
        simp only [Matrix.mul_assoc]
    _ = J * B * Jᵀ := by
        rw [hJT]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, B, Um, Q]
  let B' := B.submatrix (sympEquiv rfl d) (sympEquiv rfl d)
  have hre : B = sympBlock rfl B'.toBlocks₁₁ B'.toBlocks₁₂ B'.toBlocks₂₁ B'.toBlocks₂₂ := by
    rw [sympBlock, Matrix.fromBlocks_toBlocks]; ext i j; simp [B']
  have hBT' : (sympBlock rfl B'.toBlocks₁₁ B'.toBlocks₁₂ B'.toBlocks₂₁ B'.toBlocks₂₂)ᵀ =
      sympBlock rfl B'.toBlocks₂₂ (-B'.toBlocks₂₁) (-B'.toBlocks₁₂) B'.toBlocks₁₁ := by
    rw [← hre, hBT, hre, show J = sympBlock rfl (0 : Mat d) (-1) 1 0 from (sympBlock_J rfl d).symm,
      sympBlock_transpose, sympBlock_mul, sympBlock_mul]
    simp only [Matrix.transpose_zero, Matrix.transpose_one, Matrix.transpose_neg, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, zero_add,
      add_zero, neg_neg]
  rw [sympBlock_transpose] at hBT'
  obtain ⟨h11, h21, h12, _⟩ := Matrix.fromBlocks_inj.mp
    ((Matrix.reindex (sympEquiv rfl d) (sympEquiv rfl d)).injective hBT')
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · simpa [B', Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.transpose_apply] using
      (congrFun (congrFun h11 a) b).symm
  · simpa [B', Matrix.toBlocks₁₂, Matrix.transpose_apply] using
      (congrArg Neg.neg (congrFun (congrFun h12 a) b)).symm
  · simpa [B', Matrix.toBlocks₂₁, Matrix.transpose_apply] using
      (congrArg Neg.neg (congrFun (congrFun h21 a) b)).symm
private lemma diagBlockCLM_symplectic_single {d : ℕ} (a : Fin d) :
    diagBlockCLM oDual d (Pi.single a 1) =
      matSingle (sympEquiv DysonIndex.dual_orthogonal d (Sum.inl a))
          (sympEquiv DysonIndex.dual_orthogonal d (Sum.inl a)) +
        matSingle (sympEquiv DysonIndex.dual_orthogonal d (Sum.inr a))
          (sympEquiv DysonIndex.dual_orthogonal d (Sum.inr a)) := by
  rw [diagBlockCLM_eq_ofMat, ← sympBlock_diag DysonIndex.dual_orthogonal, Matrix.diagonal_single,
    ← ofMat_single, ← ofMat_single, ← ofMat_add,
    ← (sympBlock_single DysonIndex.dual_orthogonal a a).1,
    ← (sympBlock_single DysonIndex.dual_orthogonal a a).2.1, sympBlock_add]
  simp only [add_zero, zero_add]
private lemma symp_first_and_diag_derivs (d k : ℕ) (z q : Fin d → ℂ) (a : Fin d) :
    let e := sympEquiv DysonIndex.dual_orthogonal d
    let a₀ := e (Sum.inl a); let a₁ := e (Sum.inr a)
    fderiv ℂ (sympG d k q) (sympX z) (matSingle a₁ a₁) =
        fderiv ℂ (sympG d k q) (sympX z) (matSingle a₀ a₀) ∧
      fderiv ℂ (sympF d k q) z (Pi.single a 1) =
        2 * fderiv ℂ (sympG d k q) (sympX z) (matSingle a₀ a₀) ∧
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle a₁ a₁)) (sympX z) (matSingle a₁ a₁) =
        fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle a₀ a₀)) (sympX z)
          (matSingle a₀ a₀) ∧
      fderiv ℂ (fun y ↦ fderiv ℂ (sympF d k q) y (Pi.single a 1)) z (Pi.single a 1) =
        4 * fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle a₀ a₀)) (sympX z)
          (matSingle a₀ a₀) ∧
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle a₁ a₀)) (sympX z)
        (matSingle a₀ a₁) = 0 := by
  intro e a₀ a₁
  have hB : ∀ U, conjB q U a₁ a₁ = conjB q U a₀ a₀ ∧ conjB q U a₀ a₁ = 0 ∧
      conjB q U a₁ a₀ = 0 := fun U ↦
    let ⟨h1, h2, h3⟩ := conjQ_symplectic_entries DysonIndex.dual_orthogonal q U
    ⟨h1 a a, CharZero.eq_neg_self_iff.mp (h2 a a), CharZero.eq_neg_self_iff.mp (h3 a a)⟩
  have h1 : fderiv ℂ (sympG d k q) (sympX z) (matSingle a₁ a₁) =
      fderiv ℂ (sympG d k q) (sympX z) (matSingle a₀ a₀) := by
    dsimp only [sympG, sympX]; rw [fderiv_dysonBesselKernelFun, fderiv_dysonBesselKernelFun]
    exact integral_congr_ae (ae_of_all _ fun U ↦ by
      dsimp only; rw [trace_matSingle_mul, trace_matSingle_mul]
      linear_combination (k : ℂ) *
        (Matrix.trace (Matrix.of (sympX z) * conjB q U)) ^ (k - 1) * (hB U).1)
  have hf1 : fderiv ℂ (sympF d k q) z (Pi.single a 1) =
      2 * fderiv ℂ (sympG d k q) (sympX z) (matSingle a₀ a₀) := by
    dsimp only [sympF, sympG, sympX]
    rw [fderiv_dysonBesselMoment_left, diagBlockCLM_symplectic_single, diagBlockCLM_eq_ofMat,
      map_add]
    change fderiv ℂ (sympG d k q) (sympX z) (matSingle a₀ a₀) +
      fderiv ℂ (sympG d k q) (sympX z) (matSingle a₁ a₁) = _; rw [h1]; ring
  have h2_eq : ∀ H₁ H₂ : MatSpace (oDim d), (H₁ = matSingle a₀ a₀ ∨ H₁ = matSingle a₁ a₁) →
      (H₂ = matSingle a₀ a₀ ∨ H₂ = matSingle a₁ a₁) →
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y H₁) (sympX z) H₂ =
        fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle a₀ a₀)) (sympX z)
          (matSingle a₀ a₀) := fun H₁ H₂ p1 p2 ↦ by
    dsimp only [sympG, sympX]
    rw [fderiv_fderiv_dysonBesselKernelFun, fderiv_fderiv_dysonBesselKernelFun]
    exact integral_congr_ae (ae_of_all _ fun U ↦ by
      rcases p1 with rfl | rfl <;> rcases p2 with rfl | rfl <;>
        simp only [trace_matSingle_mul, (hB U).1])
  have h2a := h2_eq _ _ (Or.inr rfl) (Or.inr rfl)
  refine ⟨h1, hf1, h2a, ?_, ?_⟩
  · dsimp only [sympF, sympG, sympX]
    rw [fderiv_fderiv_dysonBesselMoment_left, diagBlockCLM_symplectic_single, diagBlockCLM_eq_ofMat,
      second_deriv_kernel_add_left, map_add, map_add, h2_eq _ _ (Or.inl rfl) (Or.inr rfl),
      h2_eq _ _ (Or.inr rfl) (Or.inl rfl), h2a]; ring
  · dsimp only [sympG, sympX]; rw [fderiv_fderiv_dysonBesselKernelFun]
    simp only [show ∀ U : DysonUnitaryGroup oDual d, (k : ℂ) * ((k - 1 : ℕ) : ℂ) *
      Matrix.trace (Matrix.of (matSingle a₁ a₀) * conjB q U) *
      Matrix.trace (Matrix.of (matSingle a₀ a₁) * conjB q U) *
      (Matrix.trace (Matrix.of (ofMat (dysonDiagBlock oDual z)) * conjB q U)) ^ (k - 2) = 0 from
      fun U ↦ by rw [trace_matSingle_mul, (hB U).2.1]; simp, integral_zero]
private lemma symp_givens_run (d k : ℕ) (z q : Fin d → ℂ) {a b : Fin d} (hab : a ≠ b)
    (K : Mat (oDim d)) (hKs : star K = -K) (hKsq : K * K = -sympP a b)
    (hKP : K * sympP a b = K) (hPK : sympP a b * K = K)
    (hKJ : K * dysonSymplecticForm oDual d = -(dysonSymplecticForm oDual d * Kᵀ))
    (hKDK : K * sympD z * K = sympB (-(z b • Matrix.single a a 1 + z a • Matrix.single b b 1))
      0 0 (-(z b • Matrix.single a a 1 + z a • Matrix.single b b 1))) :
    2 * (z b - z a) * (fderiv ℂ (sympF d k q) z (Pi.single a 1) -
        fderiv ℂ (sympF d k q) z (Pi.single b 1)) +
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (ofMat (K * sympD z - sympD z * K)))
        (sympX z) (ofMat (K * sympD z - sympD z * K)) = 0 := by
  let hβ := DysonIndex.dual_orthogonal; let e := sympEquiv hβ d
  let a₀ := e (Sum.inl a); let a₁ := e (Sum.inr a)
  let b₀ := e (Sum.inl b); let b₁ := e (Sum.inr b)
  let P := sympP a b; let J := dysonSymplecticForm oDual d
  obtain ⟨ha1, hfa, _, _, _⟩ := symp_first_and_diag_derivs d k z q a
  obtain ⟨hb1, hfb, _, _, _⟩ := symp_first_and_diag_derivs d k z q b
  have hPT : Pᵀ = P := by simp [P, sympP, sympBlock_transpose]
  have hPs : star P = P := by simp [P, sympP, sympBlock_star, star_single]
  have hPJ : P * J = J * P := by simp [P, sympP, J, ← sympBlock_J hβ, sympBlock_mul]
  have hPsq : P * P = P := by
    simp only [P, sympP, sympBlock_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [(two_by_two_alg hab (1 : ℂ) (1 : ℂ) z).1]
  have hPD : P * sympD z + sympD z * P =
      sympB ((2 : ℂ) • (z a • Matrix.single a a 1 + z b • Matrix.single b b 1)) 0 0
        ((2 : ℂ) • (z a • Matrix.single a a 1 + z b • Matrix.single b b 1)) := by
    simp only [P, sympP, sympD, sympBlock_mul, sympBlock_add, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, (two_by_two_alg hab (1 : ℂ) (1 : ℂ) z).2.2.2.2.2.1]
  have hKW : -(P * sympD z + sympD z * P) - 2 * K * sympD z * K = (2 * (z b - z a)) • sympB
      (Matrix.single a a 1 - Matrix.single b b 1) 0 0
      (Matrix.single a a 1 - Matrix.single b b 1) := by
    rw [hPD, two_mul_mat, smul_mul_assoc, smul_mul_assoc, hKDK, ← sympBlock_smul_diag,
      sympBlock_neg, sympBlock_sub, neg_zero, sub_zero, ← sympBlock_smul_diag]
    congr 1 <;> (ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]; ring)
  have hW_eval : fderiv ℂ (sympG d k q) (sympX z) (ofMat ((2 * (z b - z a)) •
      sympB (Matrix.single a a 1 - Matrix.single b b 1) 0 0
        (Matrix.single a a 1 - Matrix.single b b 1))) =
      2 * (z b - z a) * (fderiv ℂ (sympF d k q) z (Pi.single a 1) -
        fderiv ℂ (sympF d k q) z (Pi.single b 1)) := by
    rw [show sympB (Matrix.single a a (1 : ℂ) - Matrix.single b b 1) 0 0
        (Matrix.single a a 1 - Matrix.single b b 1) =
        (Matrix.single a₀ a₀ 1 + Matrix.single a₁ a₁ 1) -
          (Matrix.single b₀ b₀ 1 + Matrix.single b₁ b₁ 1) by
      simp only [a₀, a₁, b₀, b₁, e, ← (sympBlock_single hβ a a).1,
        ← (sympBlock_single hβ b b).1, ← (sympBlock_single hβ a a).2.1,
        ← (sympBlock_single hβ b b).2.1, sympBlock_add, sympBlock_sub, add_zero, zero_add,
        sub_zero],
      ofMat_smul, ofMat_sub, ofMat_add, ofMat_add, ofMat_single, ofMat_single, ofMat_single,
      ofMat_single, map_smul, map_sub, map_add, map_add, smul_eq_mul]
    change 2 * (z b - z a) * ((fderiv ℂ (sympG d k q) (sympX z) (matSingle a₀ a₀) +
        fderiv ℂ (sympG d k q) (sympX z) (matSingle a₁ a₁)) -
      (fderiv ℂ (sympG d k q) (sympX z) (matSingle b₀ b₀) +
        fderiv ℂ (sympG d k q) (sympX z) (matSingle b₁ b₁))) = _
    rw [ha1, hb1, hfa, hfb]; ring
  have hz0 := second_deriv_givens_eq_zero DysonIndex.orthogonal d k (dysonDiagBlock oDual q)
    (dysonDiagBlock oDual z) K P hKs hPs fun t ↦ by
      simpa [dysonBesselKernelFun_def] using matrixBesselMomentKernel_conj DysonIndex.orthogonal d k
        ⟨givensMatrix K P t, DysonUnitaryGroup.mem_carrier_iff.mpr
          (givensMatrix_mem_symplectic hβ hKs hPs hKsq hPsq hKP hPK hPT hPJ hKJ t)⟩
        (dysonDiagBlock oDual z) (dysonDiagBlock oDual q)
  have hDz := (sympBlock_diag hβ z).symm
  rw [show -(P * dysonDiagBlock oDual z + dysonDiagBlock oDual z * P) -
      2 * K * dysonDiagBlock oDual z * K =
      -(P * sympD z + sympD z * P) - 2 * K * sympD z * K by rw [hDz],
    show K * dysonDiagBlock oDual z - dysonDiagBlock oDual z * K =
      K * sympD z - sympD z * K by rw [hDz], hKW, hW_eval] at hz0; exact hz0
private lemma symp_givens_diag (d k : ℕ) (z q : Fin d → ℂ) {a b : Fin d} (hab : a ≠ b)
    (K₁₁ : Mat d) (hKs : star K₁₁ = -K₁₁)
    (hKsq : K₁₁ * K₁₁ = -(Matrix.single a a 1 + Matrix.single b b 1))
    (hKP : K₁₁ * (Matrix.single a a 1 + Matrix.single b b 1) = K₁₁)
    (hPK : (Matrix.single a a 1 + Matrix.single b b 1) * K₁₁ = K₁₁)
    (hKz : K₁₁ * Matrix.diagonal z * K₁₁ =
      -(z b • Matrix.single a a 1 + z a • Matrix.single b b 1)) :
    let D := Matrix.diagonal z
    let H := ofMat (sympB (K₁₁ * D - D * K₁₁) 0 0 ((-K₁₁ᵀ) * D - D * (-K₁₁ᵀ)))
    2 * (z b - z a) * (fderiv ℂ (sympF d k q) z (Pi.single a 1) -
        fderiv ℂ (sympF d k q) z (Pi.single b 1)) +
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y H) (sympX z) H = 0 := by
  intro D H; let hβ := DysonIndex.dual_orthogonal; let K₂₂ := -K₁₁ᵀ; let K := sympB K₁₁ 0 0 K₂₂
  have hPT₀ : (Matrix.single a a (1 : ℂ) + Matrix.single b b 1)ᵀ =
      Matrix.single a a 1 + Matrix.single b b 1 := by simp
  have hKs2 : star K₂₂ = -K₂₂ := by
    ext i j; simpa [K₂₂, Matrix.star_apply] using congrArg Neg.neg (congrFun (congrFun hKs j) i)
  have hKsq2 : K₂₂ * K₂₂ = -(Matrix.single a a 1 + Matrix.single b b 1) := by
    simp only [K₂₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.transpose_mul, hKsq,
      Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_single]
  have hKP2 : K₂₂ * (Matrix.single a a 1 + Matrix.single b b 1) = K₂₂ := by
    rw [← hPT₀]; simp only [K₂₂, Matrix.neg_mul, ← Matrix.transpose_mul, hPK]
  have hPK2 : (Matrix.single a a 1 + Matrix.single b b 1) * K₂₂ = K₂₂ := by
    rw [← hPT₀]; simp only [K₂₂, Matrix.mul_neg, ← Matrix.transpose_mul, hKP]
  have hKz2 : K₂₂ * Matrix.diagonal z * K₂₂ =
      -(z b • Matrix.single a a 1 + z a • Matrix.single b b 1) := by
    simp only [K₂₂, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [← Matrix.diagonal_transpose z, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← Matrix.mul_assoc, hKz, Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_single, Matrix.transpose_single]
  simpa only [K, H, D, sympD, sympBlock_mul, sympBlock_sub, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, sub_zero] using symp_givens_run d k z q hab K
    (by simp only [K, sympBlock_star, hKs, hKs2, sympBlock_neg, star_zero, neg_zero])
    (by simp only [K, sympP, sympBlock_mul, hKsq, hKsq2, sympBlock_neg, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, neg_zero])
    (by simp only [K, sympP, sympBlock_mul, hKP, hKP2, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add])
    (by simp only [K, sympP, sympBlock_mul, hPK, hPK2, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      zero_add])
    (by rw [← sympBlock_J hβ]; simp only [K, sympBlock_mul, sympBlock_transpose, sympBlock_neg,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_zero, neg_neg, K₂₂,
      Matrix.transpose_neg, Matrix.transpose_transpose])
    (by simp only [K, sympD, sympBlock_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hKz, hKz2])
private lemma symp_givens_off_S (d k : ℕ) (z q : Fin d → ℂ) {a b : Fin d} (hab : a ≠ b)
    {c₁ c₂ : ℂ} (hc : c₁ * c₂ = -1) (hs : star c₁ = -c₂) :
    let S : Mat d := Matrix.single a b 1 + Matrix.single b a 1
    let D := Matrix.diagonal z
    let H := ofMat (sympB 0 ((c₁ • S) * D - D * (c₁ • S)) ((c₂ • S) * D - D * (c₂ • S)) 0)
    2 * (z b - z a) * (fderiv ℂ (sympF d k q) z (Pi.single a 1) -
        fderiv ℂ (sympF d k q) z (Pi.single b 1)) +
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y H) (sympX z) H = 0 := by
  intro S D H; let hβ := DysonIndex.dual_orthogonal; let K := sympB 0 (c₁ • S) (c₂ • S) 0
  obtain ⟨_, hSP, hPS, hSsq, _, _, hSDS⟩ := two_by_two_alg hab (1 : ℂ) (1 : ℂ) z
  simp only [one_smul, one_mul] at hSP hPS hSsq hSDS
  have hs' : star c₂ = -c₁ := by
    simpa [star_neg, star_star, neg_eq_iff_eq_neg] using (congrArg star hs).symm
  have hc' : c₂ * c₁ = -1 := mul_comm c₁ c₂ ▸ hc
  simpa only [K, H, D, sympD, sympBlock_mul, sympBlock_sub, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, sub_zero] using symp_givens_run d k z q hab K
    (by simp only [K, sympBlock_star, star_smul, show star S = S by simp [S, star_single, add_comm],
      hs, hs', sympBlock_neg, star_zero, neg_zero, neg_smul])
    (by simp only [K, sympP, S, sympBlock_mul, smul_mul_assoc, mul_smul_comm, smul_smul, hSsq, hc,
      hc', neg_one_smul, sympBlock_neg, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero,
      zero_add, neg_zero])
    (by simp only [K, sympP, S, sympBlock_mul, smul_mul_assoc, hSP, Matrix.mul_zero,
      Matrix.zero_mul, smul_zero, add_zero, zero_add])
    (by simp only [K, sympP, S, sympBlock_mul, mul_smul_comm, hPS, Matrix.mul_zero, Matrix.zero_mul,
      smul_zero, add_zero, zero_add])
    (by rw [← sympBlock_J hβ]; simp only [K, sympBlock_mul, sympBlock_transpose, sympBlock_neg,
      Matrix.transpose_zero, Matrix.transpose_smul, show Sᵀ = S by simp [S, add_comm],
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, add_zero, zero_add, neg_zero, neg_neg])
    (by simp only [K, sympD, S, sympBlock_mul, smul_mul_assoc, mul_smul_comm, smul_smul, hSDS, hc,
      hc', neg_one_smul, Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add])
private lemma symp_pair_mul_four (d k : ℕ) (z q : Fin d → ℂ) {u₁ v₁ u₂ v₂ : Fin (oDim d)}
    (ε : ℂ) (hε : ε * ε = 1)
    (hB : ∀ U : DysonUnitaryGroup oDual d, conjB q U v₂ u₂ = ε * conjB q U v₁ u₁ ∧
      conjB q U u₂ v₂ = ε * conjB q U u₁ v₁) :
    fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle v₁ u₁ + ε • matSingle v₂ u₂))
        (sympX z) (matSingle u₁ v₁ + ε • matSingle u₂ v₂) =
      4 * fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle v₁ u₁)) (sympX z)
        (matSingle u₁ v₁) := by
  dsimp only [sympG, sympX]
  rw [fderiv_fderiv_dysonBesselKernelFun, fderiv_fderiv_dysonBesselKernelFun, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_); dsimp only; obtain ⟨h1, h2⟩ := hB U
  rw [show Matrix.of (matSingle u₁ v₁ + ε • matSingle u₂ v₂) =
      Matrix.of (matSingle u₁ v₁) + ε • Matrix.of (matSingle u₂ v₂) from rfl,
    show Matrix.of (matSingle v₁ u₁ + ε • matSingle v₂ u₂) =
      Matrix.of (matSingle v₁ u₁) + ε • Matrix.of (matSingle v₂ u₂) from rfl,
    add_mul, add_mul, Matrix.trace_add, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, trace_matSingle_mul,
    trace_matSingle_mul, trace_matSingle_mul, trace_matSingle_mul]
  have hprod : (conjB q U u₁ v₁ + ε * conjB q U u₂ v₂) *
      (conjB q U v₁ u₁ + ε * conjB q U v₂ u₂) = 4 * (conjB q U u₁ v₁ * conjB q U v₁ u₁) := by
    linear_combination (conjB q U u₁ v₁ + ε * conjB q U u₂ v₂) * ε * h1 +
      (1 + ε * ε) * conjB q U v₁ u₁ * ε * h2 +
      (3 + ε * ε) * conjB q U u₁ v₁ * conjB q U v₁ u₁ * hε
  linear_combination (k : ℂ) * ((k - 1 : ℕ) : ℂ) *
    (Matrix.trace (Matrix.of (sympX z) * conjB q U)) ^ (k - 2) * hprod
private lemma symp_pair_derivs (d k : ℕ) (z q : Fin d → ℂ) {a b : Fin d}
    (hab : a ≠ b) (hz : z a ≠ z b) :
    let e := sympEquiv DysonIndex.dual_orthogonal d
    let a₀ := e (Sum.inl a); let a₁ := e (Sum.inr a)
    let b₀ := e (Sum.inl b); let b₁ := e (Sum.inr b)
    fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle b₁ a₁)) (sympX z) (matSingle a₁ b₁) =
        fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle b₀ a₀)) (sympX z)
          (matSingle a₀ b₀) ∧
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle b₀ a₁)) (sympX z) (matSingle a₁ b₀) =
        fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle b₁ a₀)) (sympX z)
          (matSingle a₀ b₁) ∧
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle b₀ a₀)) (sympX z) (matSingle a₀ b₀) =
        (1 / 4 : ℂ) * (fderiv ℂ (sympF d k q) z (Pi.single a 1) -
          fderiv ℂ (sympF d k q) z (Pi.single b 1)) / (z a - z b) ∧
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle b₁ a₀)) (sympX z) (matSingle a₀ b₁) =
        (1 / 4 : ℂ) * (fderiv ℂ (sympF d k q) z (Pi.single a 1) -
          fderiv ℂ (sympF d k q) z (Pi.single b 1)) / (z a - z b) := by
  intro e a₀ a₁ b₀ b₁; let hβ := DysonIndex.dual_orthogonal
  have hB : ∀ U : DysonUnitaryGroup oDual d, conjB q U a₁ b₁ = conjB q U b₀ a₀ ∧
      conjB q U b₁ a₁ = conjB q U a₀ b₀ ∧ conjB q U a₀ b₁ = -conjB q U b₀ a₁ ∧
      conjB q U a₁ b₀ = -conjB q U b₁ a₀ := fun U ↦
    let ⟨h1, h2, h3⟩ := conjQ_symplectic_entries hβ q U; ⟨h1 a b, h1 b a, h2 a b, h3 a b⟩
  have hpair_sym : ∀ u₁ v₁ u₂ v₂ : Fin (oDim d), (∀ U : DysonUnitaryGroup oDual d,
      conjB q U u₁ v₁ * conjB q U v₁ u₁ = conjB q U u₂ v₂ * conjB q U v₂ u₂) →
      fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle v₁ u₁)) (sympX z) (matSingle u₁ v₁) =
        fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle v₂ u₂)) (sympX z)
          (matSingle u₂ v₂) := fun u₁ v₁ u₂ v₂ hU ↦ by
    dsimp only [sympG, sympX]
    rw [fderiv_fderiv_dysonBesselKernelFun, fderiv_fderiv_dysonBesselKernelFun]
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_); dsimp only
    rw [trace_matSingle_mul, trace_matSingle_mul, trace_matSingle_mul, trace_matSingle_mul]
    linear_combination (k : ℂ) * ((k - 1 : ℕ) : ℂ) *
      (Matrix.trace (Matrix.of (sympX z) * conjB q U)) ^ (k - 2) * hU U
  let P₀ : Mat d := Matrix.single a a 1 + Matrix.single b b 1
  let A : Mat d := (1 : ℂ) • Matrix.single a b 1 + (-1 : ℂ) • Matrix.single b a 1
  let S : Mat d := Matrix.single a b 1 + Matrix.single b a 1
  obtain ⟨_, hAP, hPA, hAsq, hAD, _, hADA⟩ := two_by_two_alg hab (1 : ℂ) (-1 : ℂ) z
  obtain ⟨_, hSP, hPS, hSsq, hSD, _, hSDS⟩ := two_by_two_alg hab (1 : ℂ) (1 : ℂ) z
  have hAD' : A * Matrix.diagonal z - Matrix.diagonal z * A = (z b - z a) • S := by
    simpa [S, A, one_smul, sub_eq_add_neg] using hAD
  have hSD' : S * Matrix.diagonal z - Matrix.diagonal z * S = (z b - z a) • A := by
    simpa [S, A, one_smul, sub_eq_add_neg] using hSD
  have hISD : (Complex.I • S) * Matrix.diagonal z - Matrix.diagonal z * (Complex.I • S) =
      (Complex.I * (z b - z a)) • A := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, hSD', smul_smul]
  have hEq1 := symp_givens_diag d k z q hab A (by simp [A, star_single])
    (by dsimp only [A, P₀]; rw [hAsq, one_mul, neg_one_smul]) hAP hPA
    (by dsimp only [A]; rw [hADA, one_mul, neg_one_smul])
  have hEq2 := symp_givens_diag d k z q hab (Complex.I • S)
    (by rw [star_smul, Complex.star_def, Complex.conj_I, show star S = S by
      simp [S, star_single, add_comm], neg_smul])
    (by rw [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I,
      show S * S = P₀ from by simpa [S] using hSsq, neg_one_smul])
    (by rw [smul_mul_assoc, show S * P₀ = S from by simpa [S, P₀] using hSP])
    (by rw [mul_smul_comm, show P₀ * S = S from by simpa [S, P₀] using hPS])
    (by simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul,
      show S * Matrix.diagonal z * S = z b • Matrix.single a a 1 + z a • Matrix.single b b 1 from
        by simpa [S] using hSDS])
  have hEq3 := symp_givens_off_S d k z q hab (c₁ := 1) (c₂ := -1) (by norm_num) (by simp)
  have hEq4 := symp_givens_off_S d k z q hab (c₁ := Complex.I) (c₂ := Complex.I)
    Complex.I_mul_I (by simp)
  have s₁ := sympBlock_single hβ a b; have s₂ := sympBlock_single hβ b a
  have h1 : sympB S 0 0 S = (Matrix.single a₀ b₀ 1 + Matrix.single b₁ a₁ 1) +
      (Matrix.single b₀ a₀ 1 + Matrix.single a₁ b₁ 1) := by
    simp only [S, a₀, a₁, b₀, b₁, e, ← s₁.1, ← s₂.1, ← s₁.2.1, ← s₂.2.1, sympBlock_add, add_zero,
      zero_add]; congr 1; exact add_comm _ _
  have h2 : sympB A 0 0 (-A) = (Matrix.single a₀ b₀ 1 + Matrix.single b₁ a₁ 1) -
      (Matrix.single b₀ a₀ 1 + Matrix.single a₁ b₁ 1) := by
    simp only [A, one_smul, neg_smul, a₀, a₁, b₀, b₁, e, ← s₁.1, ← s₂.1, ← s₁.2.1, ← s₂.2.1,
      sympBlock_add, sympBlock_sub, add_zero, zero_add, sub_zero]; congr 1; abel
  have h3 : sympB 0 A (-A) 0 = (Matrix.single a₀ b₁ 1 - Matrix.single b₀ a₁ 1) +
      (Matrix.single b₁ a₀ 1 - Matrix.single a₁ b₀ 1) := by
    simp only [A, one_smul, neg_smul, a₀, a₁, b₀, b₁, e, ← s₁.2.2.1, ← s₂.2.2.1, ← s₁.2.2.2,
      ← s₂.2.2.2, sympBlock_add, sympBlock_sub, add_zero, zero_add, sub_zero]; congr 1; abel
  have h4 : sympB 0 A A 0 = (Matrix.single a₀ b₁ 1 - Matrix.single b₀ a₁ 1) -
      (Matrix.single b₁ a₀ 1 - Matrix.single a₁ b₀ 1) := by
    simp only [A, one_smul, neg_smul, a₀, a₁, b₀, b₁, e, ← s₁.2.2.1, ← s₂.2.2.1, ← s₁.2.2.2,
      ← s₂.2.2.2, sympBlock_sub, sub_zero]; congr 1; abel
  have hneg_c : ∀ M : Mat d, (-M) * Matrix.diagonal z - Matrix.diagonal z * (-M) =
      -(M * Matrix.diagonal z - Matrix.diagonal z * M) := fun M ↦ by noncomm_ring
  dsimp only [sympB] at h1 h2 h3 h4 hEq1 hEq2 hEq3 hEq4
  rw [show Aᵀ = -A by simp [A], neg_neg, hAD', sympBlock_smul_diag, h1] at hEq1
  rw [Matrix.transpose_smul, show Sᵀ = S by simp [S, add_comm], hISD, hneg_c, hISD, ← smul_neg,
    sympBlock_smul_diag, h2] at hEq2
  rw [one_smul, neg_one_smul, hneg_c, hSD', ← smul_neg, sympBlock_smul_off, h3] at hEq3
  rw [hISD, sympBlock_smul_off, h4] at hEq4
  simp only [ofMat_smul, ofMat_add, ofMat_sub, ofMat_single] at hEq1 hEq2 hEq3 hEq4
  have hD_ne : z b - z a ≠ 0 := sub_ne_zero.mpr hz.symm
  have hsub_ne : z a - z b ≠ 0 := sub_ne_zero.mpr hz
  have h12_mul := symp_pair_mul_four d k z q (u₁ := a₀) (v₁ := b₀) (u₂ := b₁) (v₂ := a₁) 1
    (by norm_num) (fun U ↦ ⟨by rw [one_mul]; exact (hB U).1, by rw [one_mul]; exact (hB U).2.1⟩)
  have h34_mul := symp_pair_mul_four d k z q (u₁ := a₀) (v₁ := b₁) (u₂ := b₀) (v₂ := a₁) (-1)
    (by norm_num) (fun U ↦ ⟨by rw [(hB U).2.2.2]; ring, by rw [(hB U).2.2.1]; ring⟩)
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at h12_mul h34_mul
  refine ⟨hpair_sym a₁ b₁ a₀ b₀ fun U ↦ by rw [(hB U).1, (hB U).2.1]; ring,
    hpair_sym a₁ b₀ a₀ b₁ fun U ↦ by rw [(hB U).2.2.1, (hB U).2.2.2]; ring, ?_, ?_⟩
  · have hsum12 := second_deriv_givens_add_sub DysonIndex.orthogonal d k (dysonDiagBlock oDual q)
      (sympX z) (matSingle a₀ b₀ + matSingle b₁ a₁) (matSingle b₀ a₀ + matSingle a₁ b₁) hD_ne
      hEq1 hEq2
    rw [h12_mul] at hsum12; rw [eq_div_iff hsub_ne]; field_simp [hD_ne] at hsum12
    linear_combination -(1 / 4 : ℂ) * hsum12
  · have hsum34 := second_deriv_givens_add_sub DysonIndex.orthogonal d k (dysonDiagBlock oDual q)
      (sympX z) (matSingle a₀ b₁ - matSingle b₀ a₁) (matSingle b₁ a₀ - matSingle a₁ b₀) hD_ne
      hEq3 hEq4
    rw [h34_mul] at hsum34; rw [eq_div_iff hsub_ne]; field_simp [hD_ne] at hsum34
    linear_combination -(1 / 4 : ℂ) * hsum34
private lemma laplacian_eq_of_orthogonal (d k : ℕ) (z q : Fin d → ℂ)
    (hz : ∀ a b : Fin d, a ≠ b → z a ≠ z b) :
    (DysonIndex.orthogonal.gamma1 : ℂ) *
        matrixLaplacianOp (dysonDiagBlock oDual z) (sympG d k q) =
      rawCalogeroDiffOp DysonIndex.orthogonal (sympF d k q) z -
        (1 + (2 / (DysonIndex.orthogonal : ℂ)) * ((d : ℂ) - 1)) * (k : ℂ) * sympF d k q z := by
  let e := sympEquiv DysonIndex.dual_orthogonal d
  let w : Fin (oDim d) → ℂ := fun i ↦ z ⟨i.1 % d, Nat.mod_lt i.1 (Nat.pos_of_ne_zero fun hd ↦
    Nat.not_lt_zero i.1 (by simpa [hd] using i.isLt))⟩
  have hw_inl : ∀ a : Fin d, w (e (Sum.inl a)) = z a := fun a ↦ by
    dsimp only [w]; congr 1; ext; change (dysonSplitEquiv d (Sum.inl a)).1 % d = a.1
    rw [dysonSplitEquiv_inl_val, Nat.mod_eq_of_lt a.isLt]
  have hw_inr : ∀ a : Fin d, w (e (Sum.inr a)) = z a := fun a ↦ by
    dsimp only [w]; congr 1; ext; change (dysonSplitEquiv d (Sum.inr a)).1 % d = a.1
    rw [dysonSplitEquiv_inr_val, Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
  have hdiag : dysonDiagBlock oDual z = Matrix.diagonal w := by rw [dysonDiagBlock_def]
  let F : Fin (oDim d) → Fin (oDim d) → ℂ := fun α γ ↦ w α * w γ *
    fderiv ℂ (fun Y ↦ fderiv ℂ (sympG d k q) Y (matSingle γ α)) (sympX z) (matSingle α γ)
  have hlap_split : matrixLaplacianOp (dysonDiagBlock oDual z) (sympG d k q) = 2 * ∑ a : Fin d,
      ∑ b : Fin d, (F (e (Sum.inl a)) (e (Sum.inl b)) + F (e (Sum.inl a)) (e (Sum.inr b))) := by
    rw [hdiag, matrixLaplacianOp_diagonal]
    simp_rw [show (fun i j ↦ (Matrix.diagonal w) i j) = sympX z by rw [← hdiag]; rfl]
    change (∑ α, ∑ γ, F α γ) = _; rw [← Equiv.sum_comp e]
    simp_rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    have h11 : ∀ a b : Fin d, F (e (Sum.inr a)) (e (Sum.inr b)) =
        F (e (Sum.inl a)) (e (Sum.inl b)) := fun a b ↦ by
      dsimp only [F]; rw [hw_inl, hw_inl, hw_inr, hw_inr]; by_cases hab : a = b
      · subst hab; exact congrArg _ (symp_first_and_diag_derivs d k z q a).2.2.1
      · exact congrArg _ (symp_pair_derivs d k z q hab (hz a b hab)).1
    have h10 : ∀ a b : Fin d, F (e (Sum.inr a)) (e (Sum.inl b)) =
        F (e (Sum.inl a)) (e (Sum.inr b)) := fun a b ↦ by
      dsimp only [F]; rw [hw_inl, hw_inl, hw_inr, hw_inr]; by_cases hab : a = b
      · subst hab; conv_lhs => rw [second_deriv_kernel_symm]
      · exact congrArg _ (symp_pair_derivs d k z q hab (hz a b hab)).2.1
    simp_rw [h11, h10, Finset.sum_add_distrib]; ring
  let A : Fin d → Fin d → ℂ :=
    fun a b ↦ F (e (Sum.inl a)) (e (Sum.inl b)) + F (e (Sum.inl a)) (e (Sum.inr b))
  have hcomm : ∀ a b, A a b = A b a := fun a b ↦ by
    dsimp only [A, F]; rw [hw_inl, hw_inl, hw_inr, hw_inr, mul_comm (z a) (z b)]; congr 1
    · rw [second_deriv_kernel_symm]
    · by_cases hab : a = b
      · subst hab; rfl
      · rw [(symp_pair_derivs d k z q hab (hz a b hab)).2.2.2,
          (symp_pair_derivs d k z q (Ne.symm hab) (hz b a (Ne.symm hab))).2.2.2,
          ← neg_sub (fderiv ℂ (sympF d k q) z (Pi.single b 1)), ← neg_sub (z b) (z a),
          mul_neg, neg_div_neg_eq]
  have hdiag_sum : ∑ a : Fin d, A a a = (1 / 4 : ℂ) * ∑ a : Fin d, z a ^ 2 *
      fderiv ℂ (fun y ↦ fderiv ℂ (sympF d k q) y (Pi.single a 1)) z (Pi.single a 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    obtain ⟨_, _, _, hf2, h01⟩ := symp_first_and_diag_derivs d k z q a
    dsimp only [A, F]
    rw [hw_inl, hw_inr, second_deriv_kernel_symm, h01, mul_zero, add_zero, hf2]; ring
  have hoff_sum : ∑ a : Fin d, ∑ b ∈ Finset.Ioi a, A a b = (1 / 2 : ℂ) * ∑ a : Fin d,
      ∑ b ∈ Finset.Ioi a, z a * z b * ((fderiv ℂ (sympF d k q) z (Pi.single a 1) -
        fderiv ℂ (sympF d k q) z (Pi.single b 1)) / (z a - z b)) := by
    simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl
      fun b hb ↦ by
        have hab : a ≠ b := ne_of_lt (Finset.mem_Ioi.mp hb)
        obtain ⟨_, _, h00, h01⟩ := symp_pair_derivs d k z q hab (hz a b hab)
        dsimp only [A, F]; rw [hw_inl, hw_inl, hw_inr, h00, h01]; ring
  refine laplacian_sum_to_rawCalogero DysonIndex.orthogonal d k z q hz ?_
  rw [hlap_split, sum_diag_add_two_sum_Ioi A hcomm, hdiag_sum, hoff_sum,
    DysonIndex.gamma1_orthogonal, Nat.cast_ofNat, DysonIndex.orthogonal_val, Nat.cast_one, div_one,
    mul_add, mul_add]; congr 1
  · rw [← mul_assoc]; ring
  · simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
private lemma matrixLaplacianOp_dysonBesselKernel_eq (β : DysonIndex) (d k : ℕ)
    {z : Fin d → ℂ} (q : Fin d → ℂ) (hz : ∀ a b : Fin d, a ≠ b → z a ≠ z b) :
    (β.gamma1 : ℂ) * matrixLaplacianOp (dysonDiagBlock β.dual z)
          (dysonBesselKernelFun β d k (dysonDiagBlock β.dual q)) =
      rawCalogeroDiffOp β (fun x ↦ dysonBesselMoment β d k x q) z -
        (1 + (2 / (β : ℂ)) * ((d : ℂ) - 1)) * (k : ℂ) * dysonBesselMoment β d k z q := by
  rcases β.eq_cases with rfl | rfl | rfl
  · exact laplacian_eq_of_orthogonal d k z q hz
  · refine laplacian_eq_of_gamma2_one DysonIndex.unitary d k z q DysonIndex.gamma1_unitary
      (by simp) hz fun a b hab ↦ by
        intro e g X₀
        rw [show (2 / (DysonIndex.unitary : ℂ)) = 1 by rw [DysonIndex.unitary_val]; norm_num,
          one_mul]; convert givens_pair_unitary d k z q hab (hz a b hab) using 2
  · refine laplacian_eq_of_gamma2_one DysonIndex.symplectic d k z q DysonIndex.gamma1_symplectic
      (by simp) hz fun a b hab ↦ by
        intro e g X₀
        rw [show (2 / (DysonIndex.symplectic : ℂ)) = 1 / 2 by
          rw [DysonIndex.symplectic_val]; norm_num]
        convert givens_pair_symplectic d k z q hab (hz a b hab) using 2

/-- Symmetry of the raw Calogero–Sutherland differential operator `rawCalogeroDiffOp` acting
on `dysonBesselMoment β d k` on the locus of pairwise distinct coordinates. -/
theorem rawCalogeroDiffOp_dysonBesselMoment_symm
    (β : DysonIndex) (d k : ℕ) {z q : Fin d → ℂ}
    (hz : ∀ a b : Fin d, a ≠ b → z a ≠ z b) (hq : ∀ a b : Fin d, a ≠ b → q a ≠ q b) :
    rawCalogeroDiffOp β (fun x ↦ dysonBesselMoment β d k x q) z =
      rawCalogeroDiffOp β (fun y ↦ dysonBesselMoment β d k z y) q := by
  have hz_eq := matrixLaplacianOp_dysonBesselKernel_eq β d k q hz
  have hq_eq := matrixLaplacianOp_dysonBesselKernel_eq β d k z hq
  have hlap := matrixLaplacianOp_kernel_symm β d k (dysonDiagBlock β.dual z)
    (dysonDiagBlock β.dual q)
  rw [show (fun x ↦ dysonBesselMoment β d k x z) = fun y ↦ dysonBesselMoment β d k z y from
    funext fun y ↦ dysonBesselMoment_comm β d k y z] at hq_eq
  linear_combination -hz_eq + hq_eq + (β.gamma1 : ℂ) * hlap +
    (1 + (2 / (β : ℂ)) * ((d : ℂ) - 1)) * (k : ℂ) * (dysonBesselMoment_comm β d k z q)

/-! ### Section 4: Polynomial Calogero–Sutherland Duality -/

private lemma hasFDerivAt_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (z : Fin d → ℂ) :
    HasFDerivAt (fun x : Fin d → ℂ ↦ MvPolynomial.eval x P) (∑ a : Fin d,
      MvPolynomial.eval z (MvPolynomial.pderiv a P) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) a) z := by
  induction P using MvPolynomial.induction_on with
  | C c => convert hasFDerivAt_const (E := Fin d → ℂ) c z using 1 <;> ext <;> simp
  | add _ _ hP hQ =>
    convert hP.add hQ using 1 <;> [ext x; ext v] <;> simp [add_mul, Finset.sum_add_distrib]
  | mul_X P b hP =>
    have hX :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) b).hasFDerivAt (x := z)
    convert hP.mul hX using 1
    · ext x; simp
    · ext v; simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul, MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul, map_add,
        MvPolynomial.pderiv_X, Pi.single_apply, apply_ite (MvPolynomial.eval z), map_zero, mul_ite,
        mul_one, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [add_comm (MvPolynomial.eval z P * v b), Finset.mul_sum]
      exact congrArg (· + MvPolynomial.eval z P * v b) (Finset.sum_congr rfl fun i _ ↦ by ring)
private lemma differentiable_mvPolynomial_eval {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Differentiable ℂ (fun x : Fin d → ℂ ↦ MvPolynomial.eval x P) :=
  fun z ↦ (hasFDerivAt_mvPolynomial_eval P z).differentiableAt
private lemma fderiv_mvPolynomial_eval_single {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (z : Fin d → ℂ) (a : Fin d) :
    fderiv ℂ (fun x : Fin d → ℂ ↦ MvPolynomial.eval x P) z (Pi.single a 1) =
      MvPolynomial.eval z (MvPolynomial.pderiv a P) := by
  rw [(hasFDerivAt_mvPolynomial_eval P z).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
  exact (Finset.sum_eq_single a (fun b _ hb ↦ by simp [hb])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans (by simp)

/-- On symmetric multivariate polynomials `P`, evaluation of `calogeroSuthOp d (2 / β) P` at
any point `z` with pairwise distinct coordinates agrees with `rawCalogeroDiffOp β` applied to
`x ↦ MvPolynomial.eval x P`. -/
theorem calogeroSuthOp_eval_eq_rawCalogeroDiffOp
    (β : DysonIndex) {d : ℕ} {P : MvPolynomial (Fin d) ℂ} (hP : P.IsSymmetric)
    {z : Fin d → ℂ} (hz : ∀ a b : Fin d, a ≠ b → z a ≠ z b) :
    MvPolynomial.eval z (calogeroSuthOp d (2 / (β : ℂ)) P) =
      rawCalogeroDiffOp β (fun x ↦ MvPolynomial.eval x P) z := by
  let F : (Fin d → ℂ) → ℂ := fun x ↦ MvPolynomial.eval x P
  rw [calogeroSuthOp_apply, map_add, MvPolynomial.eval_sum, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_sum, rawCalogeroDiffOp_def]; congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [eulerOp_apply, MvPolynomial.eval_mul, MvPolynomial.eval_X,
      ← fderiv_mvPolynomial_eval_single (eulerOp a P) z a,
      show (fun x : Fin d → ℂ ↦ MvPolynomial.eval x (eulerOp a P)) =
        ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) a) *
          (fun x ↦ fderiv ℂ F x (Pi.single a 1)) from funext fun x ↦ by
          simp [F, eulerOp_apply, fderiv_mvPolynomial_eval_single]]
    have hfd : HasFDerivAt (fun x : Fin d → ℂ ↦ fderiv ℂ F x (Pi.single a 1))
        (fderiv ℂ (fun y ↦ fderiv ℂ F y (Pi.single a 1)) z) z := by
      rw [show (fun x : Fin d → ℂ ↦ fderiv ℂ F x (Pi.single a 1)) =
          fun x ↦ MvPolynomial.eval x (MvPolynomial.pderiv a P) from
        funext fun x ↦ fderiv_mvPolynomial_eval_single P x a]
      exact (differentiable_mvPolynomial_eval (MvPolynomial.pderiv a P) z).hasFDerivAt
    rw [(((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) a).hasFDerivAt
      (x := z)).mul hfd).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      smul_eq_mul]; ring
  · congr 1; refine Finset.sum_congr rfl fun a _ ↦ by
      rw [MvPolynomial.eval_sum]; refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hne : z a - z b ≠ 0 := sub_ne_zero.mpr (hz a b (ne_of_lt (Finset.mem_Ioi.mp hb)))
      have hmul := congrArg (MvPolynomial.eval z) (calogeroPairOp_mul_sub hP a b)
      simp only [MvPolynomial.eval_mul, map_sub, map_add, MvPolynomial.eval_X,
        ← fderiv_mvPolynomial_eval_single] at hmul ⊢
      field_simp [hne]; linear_combination hmul
private lemma continuous_eval_calogeroSuthOp_dysonBesselMomentPoly
    (β : DysonIndex) (d k : ℕ) (z : Fin d → ℂ) : Continuous (fun q : Fin d → ℂ ↦
      MvPolynomial.eval z (calogeroSuthOp d (2 / (β : ℂ)) (dysonBesselMomentPoly β d k q))) := by
  let coeffMat : Fin d → Fin d → DysonUnitaryGroup β.dual d → ℂ := fun a b U ↦ Matrix.trace
    (dysonDiagBlock β.dual (Pi.single a 1) * (U : Mat _) *
      dysonDiagBlock β.dual (Pi.single b 1) * star (U : Mat _))
  let c : (Fin k → Fin d) → (Fin d → ℂ) → ℂ := fun f q ↦ ∫ U : DysonUnitaryGroup β.dual d,
    (∏ j : Fin k, Matrix.trace (dysonDiagBlock β.dual (Pi.single (f j) 1) * (U : Mat _) *
      dysonDiagBlock β.dual q * star (U : Mat _))) ∂(dysonUnitaryHaarMeasure β.dual d)
  rw [show (fun q : Fin d → ℂ ↦ MvPolynomial.eval z (calogeroSuthOp d (2 / (β : ℂ))
      (dysonBesselMomentPoly β d k q))) = fun q ↦ ∑ f : Fin k → Fin d, c f q *
      MvPolynomial.eval z (calogeroSuthOp d (2 / (β : ℂ)) (∏ j : Fin k, MvPolynomial.X (f j))) from
    funext fun q ↦ by
      rw [dysonBesselMomentPoly_def]; simp_rw [← MvPolynomial.smul_eq_C_mul]
      rw [map_sum, MvPolynomial.eval_sum]; refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]]
  refine continuous_finsetSum Finset.univ fun f _ ↦ Continuous.mul ?_ continuous_const
  have hc_eq : c f = fun q ↦ ∑ g : Fin k → Fin d, (∏ j : Fin k, q (g j)) *
      (∫ U : DysonUnitaryGroup β.dual d, (∏ j : Fin k, coeffMat (f j) (g j) U)
        ∂(dysonUnitaryHaarMeasure β.dual d)) := funext fun q ↦ by
    have hDq : dysonDiagBlock β.dual q =
        ∑ b : Fin d, q b • dysonDiagBlock β.dual (Pi.single b 1) := by
      ext i j; simp only [dysonDiagBlock_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply]; split_ifs <;> simp [Pi.single_apply]
    have htr_q : ∀ (U : DysonUnitaryGroup β.dual d) (a : Fin d), Matrix.trace (dysonDiagBlock β.dual
        (Pi.single a 1) * (U : Mat _) * dysonDiagBlock β.dual q * star (U : Mat _)) =
        ∑ b : Fin d, q b * coeffMat a b U := fun U a ↦ by
      rw [hDq]; simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, coeffMat]
    have hint : ∀ g ∈ (Finset.univ : Finset (Fin k → Fin d)), Integrable (fun U ↦
        (∏ j : Fin k, q (g j)) * (∏ j : Fin k, coeffMat (f j) (g j) U))
        (dysonUnitaryHaarMeasure β.dual d) := fun g _ ↦ (continuous_const.mul
      (continuous_finsetProd Finset.univ fun j _ ↦ Continuous.matrix_trace (((continuous_const.mul
        continuous_subtype_val).mul continuous_const).mul
        continuous_subtype_val.star))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    dsimp only [c]; simp_rw [htr_q, Fintype.prod_sum]
    rw [show (∫ U, ∑ g : Fin k → Fin d, (∏ j : Fin k, q (g j) * coeffMat (f j) (g j) U)
          ∂(dysonUnitaryHaarMeasure β.dual d)) =
        ∑ g : Fin k → Fin d, ∫ U, (∏ j : Fin k, q (g j)) *
          (∏ j : Fin k, coeffMat (f j) (g j) U) ∂(dysonUnitaryHaarMeasure β.dual d) by
      rw [← integral_finsetSum _ hint]
      exact integral_congr_ae (ae_of_all _ fun U ↦ Finset.sum_congr rfl fun g _ ↦
        Finset.prod_mul_distrib)]
    simp_rw [integral_const_mul]
  rw [hc_eq]; exact continuous_finsetSum Finset.univ fun g _ ↦
    (continuous_finsetProd Finset.univ fun j _ ↦ continuous_apply (g j)).mul continuous_const
private lemma tendsto_perturb_pairwise_ne {d : ℕ} (z : Fin d → ℂ) :
    let δ : Fin d → ℂ := fun a ↦ (a : ℂ)
    Tendsto (fun r : ℝ ↦ z + (r : ℂ) • δ) (𝓝[>] (0 : ℝ)) (𝓝 z) ∧
      ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ a b : Fin d, a ≠ b →
        (z + (r : ℂ) • δ) a ≠ (z + (r : ℂ) • δ) b := by
  intro δ; refine ⟨by simpa using ((show Continuous (fun r : ℝ ↦ z + (r : ℂ) • δ) by
    fun_prop).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  rw [eventually_all]; intro a; rw [eventually_all]; intro b; by_cases hab : a = b
  · exact Eventually.of_forall fun _ hne ↦ absurd hab hne
  · by_cases hzab : z a = z b
    · refine eventually_nhdsWithin_of_forall fun r hr _ heq ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, δ, hzab] at heq
      exact hab (Fin.ext (Nat.cast_injective (mul_left_cancel₀
        (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) (add_left_cancel heq))))
    · exact (((show Continuous (fun r : ℝ ↦ (z + (r : ℂ) • δ) a - (z + (r : ℂ) • δ) b) by
        fun_prop).continuousAt (x := (0 : ℝ))).eventually_ne (by simpa [sub_ne_zero] using hzab)
        |>.filter_mono nhdsWithin_le_nhds).mono fun _ hr _ ↦ sub_ne_zero.mp hr
private lemma eq_of_eqOn_pairwise_ne {d : ℕ} {F G : (Fin d → ℂ) → ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (hEq : ∀ z : Fin d → ℂ, (∀ a b : Fin d, a ≠ b → z a ≠ z b) → F z = G z) :
    ∀ z : Fin d → ℂ, F z = G z := fun z ↦ by
  obtain ⟨ht, hev⟩ := tendsto_perturb_pairwise_ne z
  exact tendsto_nhds_unique ((hF.continuousAt.tendsto.comp ht).congr' (hev.mono fun _ hr ↦
    hEq _ hr)) (hG.continuousAt.tendsto.comp ht)

/-- Unconditional symmetry of the polynomial Calogero–Sutherland operator acting on the
Dyson matrix Bessel moment polynomials `dysonBesselMomentPoly β d k`. -/
theorem calogeroSuthOp_dysonBesselMomentPoly_symm
    (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ) :
    MvPolynomial.eval z (calogeroSuthOp d (2 / (β : ℂ)) (dysonBesselMomentPoly β d k q)) =
      MvPolynomial.eval q (calogeroSuthOp d (2 / (β : ℂ)) (dysonBesselMomentPoly β d k z)) := by
  refine eq_of_eqOn_pairwise_ne (continuous_eval_calogeroSuthOp_dysonBesselMomentPoly β d k z)
    (differentiable_mvPolynomial_eval _).continuous (fun q₀ hq₀ ↦ ?_) q
  refine eq_of_eqOn_pairwise_ne (differentiable_mvPolynomial_eval _).continuous
    (continuous_eval_calogeroSuthOp_dysonBesselMomentPoly β d k q₀) (fun z₀ hz₀ ↦ ?_) z
  rw [calogeroSuthOp_eval_eq_rawCalogeroDiffOp β (isSymmetric_dysonBesselMomentPoly β d k q₀) hz₀,
    calogeroSuthOp_eval_eq_rawCalogeroDiffOp β (isSymmetric_dysonBesselMomentPoly β d k z₀) hq₀]
  simp only [show ∀ u, (fun x ↦ MvPolynomial.eval x (dysonBesselMomentPoly β d k u)) =
      fun x ↦ dysonBesselMoment β d k x u from
    fun u ↦ funext fun x ↦ (dysonBesselMoment_eq_eval β d k x u).symm,
    show (fun y ↦ dysonBesselMoment β d k y z₀) = fun y ↦ dysonBesselMoment β d k z₀ y from
    funext fun y ↦ dysonBesselMoment_comm β d k y z₀]
  exact rawCalogeroDiffOp_dysonBesselMoment_symm β d k hz₀ hq₀

end ProbabilityTheory
end
