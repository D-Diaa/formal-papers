module

public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.InformationTheory.Entropy.MatrixPhiEntropy.ClassFM

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Inverse Daleckii–Krein Calculus and Second-Derivative Positivity for `MatrixPhiClass`

This module provides the spectral Fréchet calculus foundations for `MatrixPhiClass`:

- `PaperLib.InformationTheory.traceMulLeftCLM`: continuous `ℝ`-linear functional
  `H ↦ (M * H).trace` on self-adjoint matrices.
- `PaperLib.InformationTheory.isHermitian_daleckiiKreinCLM`,
  `PaperLib.InformationTheory.isSelfAdjoint_daleckiiKreinCLM`: Hermiticity and self-adjointness of
  `daleckiiKreinCLM f A H`.
- `PaperLib.InformationTheory.daleckiiKreinDerivInvCLM`: the inverse Daleckii–Krein
  Schur-multiplier operator $(\mathsf{D}\Phi'(A))^{-1}$ on self-adjoint matrices.
- `PaperLib.InformationTheory.deriv2_pos_of_matrixPhiClass`: strict positivity $0 < \Phi''(s)$ on
  $(0, \infty)$ for every $\Phi \in \mathscr{F}_M$.
- `PaperLib.InformationTheory.daleckiiKreinCLM_daleckiiKreinDerivInvCLM`,
  `PaperLib.InformationTheory.daleckiiKreinDerivInvCLM_daleckiiKreinCLM`, and
  `PaperLib.InformationTheory.re_traceMulLeft_daleckiiKreinDerivInvCLM_eq_sum`: two-sided inverse
  identities and eigenbasis quadratic form for $(\mathsf{D}\Phi'(A))^{-1}$.
- Integral remainder identities
  (`PaperLib.InformationTheory.SpectralDetail.matrixPhiDefect_eq_integral_hessian`) and continuity
  helpers used in `SpectralChar`.

## Main definitions

- `PaperLib.InformationTheory.traceMulLeftCLM`,
  `PaperLib.InformationTheory.daleckiiKreinDerivInvCLM`.

## Main results

- `PaperLib.InformationTheory.deriv2_pos_of_matrixPhiClass`,
  `PaperLib.InformationTheory.daleckiiKreinCLM_daleckiiKreinDerivInvCLM`,
  `PaperLib.InformationTheory.daleckiiKreinDerivInvCLM_daleckiiKreinCLM`,
  `PaperLib.InformationTheory.re_traceMulLeft_daleckiiKreinDerivInvCLM_eq_sum`.

## References

- R. Y. Chen and J. A. Tropp, *Subadditivity of matrix $\varphi$-entropy and concentration of
  random matrices*, Electronic Journal of Probability 19 (2014), no. 27, 1–30,
  DOI: 10.1214/EJP.v19-2964.
- R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997,
  DOI: 10.1007/978-1-4612-0653-8.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

namespace PaperLib.InformationTheory

section InverseDaleckiiKrein

/-- Continuous `ℝ`-linear functional `H ↦ (M * H).trace` on `selfAdjoint (Matrix ι ι 𝕜)`. -/
def traceMulLeftCLM {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) : selfAdjoint (Matrix ι ι 𝕜) →L[ℝ] 𝕜 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  let trCLM : Matrix ι ι 𝕜 →L[ℝ] 𝕜 :=
    { toFun := Matrix.trace
      map_add' := trace_add
      map_smul' := fun _ _ ↦ by simp [RCLike.real_smul_eq_coe_mul]
      cont := by unfold Matrix.trace; fun_prop }
  exact
    { toFun := fun H ↦ (M * (H : Matrix ι ι 𝕜)).trace
      map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun r H ↦ by
        change (M * (r • (H : Matrix ι ι 𝕜))).trace = _
        simp [RCLike.real_smul_eq_coe_mul]
      cont := trCLM.continuous.comp (continuous_const.matrix_mul continuous_subtype_val) }

/-- Evaluation of `traceMulLeftCLM`. -/
@[simp, grind =]
theorem traceMulLeftCLM_apply {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) (H : selfAdjoint (Matrix ι ι 𝕜)) :
    traceMulLeftCLM M H = (M * (H : Matrix ι ι 𝕜)).trace := by rfl

namespace SpectralDetail

private lemma isHermitian_conj_unitary {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (U : Matrix ι ι 𝕜) (H : selfAdjoint (Matrix ι ι 𝕜)) :
    (Uᴴ * (H : Matrix ι ι 𝕜) * U).IsHermitian := by
  have hH : (H : Matrix ι ι 𝕜)ᴴ = H := isHermitian_iff_isSelfAdjoint.mpr H.2
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hH, Matrix.mul_assoc]

private lemma isHermitian_unitary_conj_hadamard {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    (U : Matrix ι ι 𝕜) {Γ : Matrix ι ι ℝ} (hΓ : ∀ i j, Γ j i = Γ i j)
    (H : selfAdjoint (Matrix ι ι 𝕜)) :
    (U * (Γ.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (H : Matrix ι ι 𝕜) * U)) * Uᴴ).IsHermitian := by
  set M : Matrix ι ι 𝕜 := Uᴴ * (H : Matrix ι ι 𝕜) * U
  have hM : M.IsHermitian := isHermitian_conj_unitary U H
  have hhad : (Γ.map (algebraMap ℝ 𝕜) ⊙ M).IsHermitian := by
    ext i j
    simp only [conjTranspose_apply, hadamard_apply, map_apply, RCLike.algebraMap_eq_ofReal,
      star_mul, RCLike.star_def, RCLike.conj_ofReal]
    have hMji : (starRingEnd 𝕜) (M j i) = M i j := by
      simpa [conjTranspose_apply, RCLike.star_def] using congr_fun₂ hM.eq i j
    rw [hΓ i j, hMji, mul_comm]
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hhad.eq,
    Matrix.mul_assoc]

end SpectralDetail

open SpectralDetail

/-- `daleckiiKreinCLM f A H` is Hermitian for any `f : ℝ → ℝ` and self-adjoint `A, H`. -/
theorem isHermitian_daleckiiKreinCLM (f : ℝ → ℝ) {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A H : selfAdjoint (Matrix ι ι 𝕜)) :
    (daleckiiKreinCLM f A H).IsHermitian := by
  rw [daleckiiKreinCLM_apply]
  refine isHermitian_unitary_conj_hadamard _ (fun i j ↦ ?_) H
  simpa [transpose_apply] using
    (congrArg (fun M : Matrix ι ι ℝ ↦ M j i)
      (dividedDiffMatrix_transpose f (A : Matrix ι ι 𝕜)
        (isHermitian_iff_isSelfAdjoint.mpr A.2))).symm

/-- `daleckiiKreinCLM f A H` is self-adjoint for any `f : ℝ → ℝ` and self-adjoint `A, H`. -/
theorem isSelfAdjoint_daleckiiKreinCLM (f : ℝ → ℝ) {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A H : selfAdjoint (Matrix ι ι 𝕜)) :
    IsSelfAdjoint (daleckiiKreinCLM f A H) :=
  isHermitian_iff_isSelfAdjoint.mp (isHermitian_daleckiiKreinCLM f A H)

/-- The inverse Daleckii–Krein Schur-multiplier operator $(\mathsf{D}\Phi'(A))^{-1}$ on
self-adjoint matrices, defined by entrywise Hadamard multiplication with
`fun i j ↦ (dividedDiffMatrix (deriv Φ) (A : Matrix ι ι 𝕜) hA i j)⁻¹` in the eigenbasis of `A`. -/
def daleckiiKreinDerivInvCLM (Φ : ℝ → ℝ) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (A : selfAdjoint (Matrix ι ι 𝕜)) :
    selfAdjoint (Matrix ι ι 𝕜) →L[ℝ] selfAdjoint (Matrix ι ι 𝕜) :=
  let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
  let Γinv : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ (dividedDiffMatrix (deriv Φ) (A : Matrix ι ι 𝕜) hA i j)⁻¹
  have hΓinv : ∀ i j, Γinv j i = Γinv i j := fun i j ↦ by
    simp only [Γinv, Matrix.of_apply]
    congr 1
    simpa [transpose_apply] using
      (congrArg (fun M : Matrix ι ι ℝ ↦ M j i)
        (dividedDiffMatrix_transpose (deriv Φ) (A : Matrix ι ι 𝕜) hA)).symm
  { toFun := fun B ↦
      ⟨U * (Γinv.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) * Uᴴ,
        isHermitian_iff_isSelfAdjoint.mp (isHermitian_unitary_conj_hadamard U hΓinv B)⟩
    map_add' := fun B₁ B₂ ↦ by ext i j; simp [AddSubgroup.coe_add, mul_add, add_mul, hadamard_add]
    map_smul' := fun r B ↦ by
      ext i j
      have hcoe : ((r • B : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜) = r • B := rfl
      simp [hcoe, hadamard_smul]
    cont := Continuous.subtype_mk
      ((continuous_const.matrix_mul (continuous_matrix fun i j ↦ continuous_const.mul
        (((continuous_const.matrix_mul continuous_subtype_val).matrix_mul
          continuous_const).matrix_elem i j))).matrix_mul continuous_const) _ }

/-- Entrywise eigenbasis formula for `daleckiiKreinDerivInvCLM`. -/
@[simp, grind =]
theorem daleckiiKreinDerivInvCLM_apply (Φ : ℝ → ℝ) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
    [DecidableEq ι] (A B : selfAdjoint (Matrix ι ι 𝕜)) :
    (daleckiiKreinDerivInvCLM Φ A B : Matrix ι ι 𝕜) =
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
      let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
      let Γinv : Matrix ι ι ℝ :=
        Matrix.of fun i j ↦ (dividedDiffMatrix (deriv Φ) (A : Matrix ι ι 𝕜) hA i j)⁻¹
      U * (Γinv.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) * Uᴴ := by rfl

/-- Eigenbasis quadratic form identity for `daleckiiKreinDerivInvCLM`:
$\mathrm{Re}\,\mathrm{tr}((\mathsf{D}\Phi'(A))^{-1}(B) \cdot B) =
\sum_{i, j} (\Phi'[\lambda_i(A), \lambda_j(A)])^{-1} \|(U^* B U)_{ij}\|^2$. -/
theorem re_traceMulLeft_daleckiiKreinDerivInvCLM_eq_sum (Φ : ℝ → ℝ) {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A B : selfAdjoint (Matrix ι ι 𝕜)) :
    RCLike.re (traceMulLeftCLM (daleckiiKreinDerivInvCLM Φ A B) B) =
      let hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
      let U : Matrix ι ι 𝕜 := hA.eigenvectorUnitary
      ∑ i : ι, ∑ j : ι,
        (dslope (deriv Φ) (hA.eigenvalues i) (hA.eigenvalues j))⁻¹ *
          ‖(Uᴴ * (B : Matrix ι ι 𝕜) * U) i j‖ ^ 2 := by
  rw [traceMulLeftCLM_apply, daleckiiKreinDerivInvCLM_apply]
  dsimp only
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary
  set M : Matrix ι ι 𝕜 := Uᴴ * (B : Matrix ι ι 𝕜) * U
  set Γinv : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ (dividedDiffMatrix (deriv Φ) (A : Matrix ι ι 𝕜) hA i j)⁻¹
  have hconj : ∀ D : Matrix ι ι 𝕜,
      (U * D * Uᴴ * (B : Matrix ι ι 𝕜)).trace = (D * M).trace := fun D ↦ by
    rw [Matrix.mul_assoc U, Matrix.mul_assoc U, trace_mul_comm]
    simp only [M, Matrix.mul_assoc]
  rw [hconj]
  have htr : (Γinv.map (algebraMap ℝ 𝕜) ⊙ M * M).trace =
      ∑ i : ι, ∑ j : ι, (Γinv.map (algebraMap ℝ 𝕜) ⊙ M) i j * M j i := by
    simp only [trace, diag_apply, Matrix.mul_apply]
  rw [htr, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : M j i = star (M i j) := ((isHermitian_conj_unitary U B).apply j i).symm
  simp only [hadamard_apply, map_apply, Γinv, Matrix.of_apply, dividedDiffMatrix_apply,
    RCLike.algebraMap_eq_ofReal]
  rw [hsym, mul_assoc, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

namespace SpectralDetail

/-- Vanishing second derivative on `(0, ∞)` forces an affine formula on `[0, ∞)`. -/
lemma eq_affine_of_deriv2_eq_zero_on_Ioi {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    (h0 : ∀ x ∈ Set.Ioi (0 : ℝ), deriv (deriv Φ) x = 0) :
    ∃ a b : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), Φ x = a * x + b := by
  have hd1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi 0) :=
    hdiff.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hderiv_const : ∀ x ∈ Set.Ioi (0 : ℝ), deriv Φ x = deriv Φ 1 := by
    intro x hx
    have hle := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := deriv Φ) (f' := fun _ ↦ (0 : ℝ)) (C := 0)
      (fun y hy ↦ by
        rw [← h0 y hy]
        exact ((hd1.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioi.mem_nhds hy)).hasDerivAt.hasDerivWithinAt)
      (fun _ _ ↦ by simp) (Set.mem_Ioi.2 zero_lt_one) hx
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hle
  set a : ℝ := deriv Φ 1
  set b : ℝ := Φ 1 - a * 1
  have hIoi_eq : ∀ x ∈ Set.Ioi (0 : ℝ), Φ x = a * x + b := by
    intro x hx
    have hle := (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun y ↦ Φ y - a * y) (f' := fun _ ↦ (0 : ℝ)) (C := 0)
      (fun y hy ↦ by
        have hΦy : HasDerivAt Φ (deriv Φ y) y :=
          ((hdiff.differentiableOn (by simp)).differentiableAt
            (isOpen_Ioi.mem_nhds hy)).hasDerivAt
        have hlin : HasDerivAt (fun t : ℝ ↦ a * t) (a * 1) y := (hasDerivAt_id y).const_mul a
        convert (hΦy.sub hlin).hasDerivWithinAt using 1
        rw [hderiv_const y hy, mul_one, sub_self])
      (fun _ _ ↦ by simp) (Set.mem_Ioi.2 zero_lt_one) hx
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
    linarith
  refine ⟨a, b, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with rfl | hx_pos
  · have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
    have hlim1 : Tendsto Φ (𝓝[>] (0 : ℝ)) (𝓝 (Φ 0)) :=
      (hcont 0 h0mem).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    have hlim2 : Tendsto (fun t : ℝ ↦ a * t + b) (𝓝[>] (0 : ℝ)) (𝓝 (a * 0 + b)) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousWithinAt
    have hev : Φ =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ a * t + b :=
      eventually_nhdsWithin_of_forall fun t ht ↦ hIoi_eq t ht
    exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
  · exact hIoi_eq x hx_pos

/-- Second derivative nonnegativity on `(0, ∞)` for convex `C²` functions on `[0, ∞)`. -/
lemma deriv2_nonneg_of_convexOn {Φ : ℝ → ℝ} (hconv : ConvexOn ℝ (Set.Ici 0) Φ)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) :
    ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv (deriv Φ) x := by
  have hmono : ∀ x ∈ Set.Ioi (0 : ℝ), ∀ y ∈ Set.Ioi (0 : ℝ), x ≤ y → deriv Φ x ≤ deriv Φ y := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hdx : HasDerivAt Φ (deriv Φ x) x :=
        ((hdiff.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
      have hdy : HasDerivAt Φ (deriv Φ y) y :=
        ((hdiff.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt
      have hsec1 : deriv Φ x * (y - x) ≤ Φ y - Φ x := by
        have htend : Tendsto (fun t : ℝ ↦ (Φ (x + t * (y - x)) - Φ x) / t) (𝓝[>] 0)
            (𝓝 (deriv Φ x * (y - x))) := by
          have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (x + t * (y - x))) (deriv Φ x * (y - x)) 0 := by
            have hl : HasDerivAt (fun t : ℝ ↦ x + t * (y - x)) (y - x) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
            exact hdx.comp_of_eq 0 hl (by simp)
          simpa [div_eq_inv_mul, smul_eq_mul] using hcomp.tendsto_slope_zero_right
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have hcomb : x + t * (y - x) = (1 - t) * x + t * y := by ring
        have hineq := hconv.2 (Set.Ioi_subset_Ici_self hx) (Set.Ioi_subset_Ici_self hy)
          (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
        simp only [smul_eq_mul] at hineq
        rw [hcomb, div_le_iff₀ ht.1]; linarith
      have hsec2 : Φ y - Φ x ≤ deriv Φ y * (y - x) := by
        have htend : Tendsto (fun t : ℝ ↦ (Φ (y + t * (x - y)) - Φ y) / t) (𝓝[>] 0)
            (𝓝 (deriv Φ y * (x - y))) := by
          have hcomp : HasDerivAt (fun t : ℝ ↦ Φ (y + t * (x - y))) (deriv Φ y * (x - y)) 0 := by
            have hl : HasDerivAt (fun t : ℝ ↦ y + t * (x - y)) (x - y) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x - y)).const_add y
            exact hdy.comp_of_eq 0 hl (by simp)
          simpa [div_eq_inv_mul, smul_eq_mul] using hcomp.tendsto_slope_zero_right
        have hle' : deriv Φ y * (x - y) ≤ Φ x - Φ y := by
          refine le_of_tendsto htend ?_
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          have hcomb : y + t * (x - y) = (1 - t) * y + t * x := by ring
          have hineq := hconv.2 (Set.Ioi_subset_Ici_self hy) (Set.Ioi_subset_Ici_self hx)
            (sub_nonneg.2 ht.2.le) ht.1.le (by ring)
          simp only [smul_eq_mul] at hineq
          rw [hcomb, div_le_iff₀ ht.1]; linarith
        linarith
      exact le_of_mul_le_mul_right (hsec1.trans hsec2) (sub_pos.2 hlt)
  intro x hx
  have hx0 : 0 < x := hx
  have hd1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi 0) :=
    hdiff.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hd2 : HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x :=
    ((hd1.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt
  refine ge_of_tendsto hd2.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [smul_eq_mul]; rw [← div_eq_inv_mul]
  exact div_nonneg (sub_nonneg.2 (hmono x hx (x + t) (by change 0 < x + t; linarith)
    (by linarith))) ht.le

/-- Propagation of a single positive zero to all of `(0, ∞)` under half-ray zero propagation. -/
lemma forall_eq_zero_of_half_eq_zero {g : ℝ → ℝ}
    (hhalf : ∀ x₀ > 0, g x₀ = 0 → ∀ y > x₀ / 2, g y = 0)
    (s₀ : ℝ) (hs₀ : 0 < s₀) (hgs₀ : g s₀ = 0) :
    ∀ y > 0, g y = 0 := by
  have hpow : ∀ n : ℕ, ∀ y > (3 / 4 : ℝ) ^ n * (s₀ / 2), g y = 0 := by
    intro n
    induction n with
    | zero => intro y hy; rw [pow_zero, one_mul] at hy; exact hhalf s₀ hs₀ hgs₀ y hy
    | succ m ih =>
      intro y hy
      set c : ℝ := (3 / 4 : ℝ) ^ m * (s₀ / 2)
      have hc : 0 < c := by positivity
      have hs₁ : c < (3 / 2 : ℝ) * c := by linarith
      have hgs₁ : g ((3 / 2 : ℝ) * c) = 0 := ih ((3 / 2 : ℝ) * c) hs₁
      have hy' : ((3 / 2 : ℝ) * c) / 2 < y := by
        have heq : ((3 / 2 : ℝ) * c) / 2 = (3 / 4 : ℝ) ^ (m + 1) * (s₀ / 2) := by
          dsimp [c]; rw [pow_succ]; ring
        linarith
      exact hhalf ((3 / 2 : ℝ) * c) (by positivity) hgs₁ y hy'
  intro y hy
  have htend : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n * (s₀ / 2)) atTop (𝓝 (0 * (s₀ / 2))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hy)).exists
  exact hpow n y hn

private lemma finOne_eq_smul_one (x : ℝ) :
    Matrix.of (fun _ _ : Fin 1 ↦ (x : ℂ)) = x • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  ext i j; fin_cases i; fin_cases j; simp [Complex.real_smul]

private lemma finOne_cfc_const (Φ : ℝ → ℝ) (x : ℝ) :
    cfc Φ (Matrix.of (fun _ _ : Fin 1 ↦ (x : ℂ))) =
      Matrix.of (fun _ _ : Fin 1 ↦ (Φ x : ℂ)) := by
  rw [finOne_eq_smul_one x, finOne_eq_smul_one (Φ x), ← Algebra.algebraMap_eq_smul_one,
    ← Algebra.algebraMap_eq_smul_one, cfc_algebraMap (R := ℝ) (A := Matrix (Fin 1) (Fin 1) ℂ) x Φ]

private lemma finOne_posSemidef_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (Matrix.of (fun _ _ : Fin 1 ↦ (x : ℂ))).PosSemidef := by
  rw [finOne_eq_smul_one]; exact PosSemidef.one.smul hx

/-- The `1 × 1` self-adjoint complex matrix with sole entry `(x : ℂ)`. -/
def finOneSA (x : ℝ) : selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ) :=
  ⟨Matrix.of (fun _ _ : Fin 1 ↦ (x : ℂ)),
    isHermitian_iff_isSelfAdjoint.mp (by ext i j; fin_cases i; fin_cases j; simp)⟩

/-- Definitional unfolding of `finOneSA`. -/
lemma finOneSA_def (x : ℝ) :
    finOneSA x = ⟨Matrix.of (fun _ _ : Fin 1 ↦ (x : ℂ)),
      isHermitian_iff_isSelfAdjoint.mp (by ext i j; fin_cases i; fin_cases j; simp)⟩ := by rfl

/-- Matrix coercion of `finOneSA x`. -/
@[simp, grind =]
lemma finOneSA_coe (x : ℝ) :
    (finOneSA x : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.of (fun _ _ : Fin 1 ↦ (x : ℂ)) := by rfl

/-- Entry evaluation of `finOneSA x`. -/
lemma finOneSA_apply (x : ℝ) (i j : Fin 1) :
    (finOneSA x : Matrix (Fin 1) (Fin 1) ℂ) i j = (x : ℂ) := by rfl

/-- Positive definiteness of `finOneSA x` when `0 < x`. -/
lemma finOne_posDef_of_pos {x : ℝ} (hx : 0 < x) :
    (finOneSA x : Matrix (Fin 1) (Fin 1) ℂ).PosDef := by
  rw [finOneSA_coe, finOne_eq_smul_one]; exact PosDef.one.smul hx

private lemma finOne_matrixPhiDefect (Φ : ℝ → ℝ) (t u v : ℝ) :
    matrixPhiDefect Φ t (Matrix.of (fun _ _ : Fin 1 ↦ (u : ℂ)))
        (Matrix.of (fun _ _ : Fin 1 ↦ (v : ℂ))) =
      t * Φ u + (1 - t) * Φ v - Φ (t * u + (1 - t) * v) := by
  have hcomb : t • Matrix.of (fun _ _ : Fin 1 ↦ (u : ℂ)) +
      (1 - t : ℝ) • Matrix.of (fun _ _ : Fin 1 ↦ (v : ℂ)) =
      Matrix.of (fun _ _ : Fin 1 ↦ ((t * u + (1 - t) * v : ℝ) : ℂ)) := by
    ext i j; fin_cases i; fin_cases j; simp [Complex.real_smul]
  rw [matrixPhiDefect_def, hcomb, finOne_cfc_const, finOne_cfc_const, finOne_cfc_const,
    normTrace_def]
  simp [trace, Complex.real_smul]

end SpectralDetail

open SpectralDetail

/-- **Strict positivity of second derivative**: for every $\Phi \in \mathscr{F}_M$,
$0 < \Phi''(s)$ for all $s \in (0, \infty)$. -/
theorem deriv2_pos_of_matrixPhiClass {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ) :
    ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s := by
  have hnn : ∀ x > 0, 0 ≤ deriv (deriv Φ) x :=
    fun x hx ↦ deriv2_nonneg_of_convexOn hΦ.convexOn hΦ.contDiffOn x hx
  have hhalf : ∀ x₀ > 0, deriv (deriv Φ) x₀ = 0 →
      ∀ y > x₀ / 2, deriv (deriv Φ) y = 0 := by
    intro x₀ hx₀ hdx₀ y hy
    have hy_pos : 0 < y := by linarith
    set v : ℝ := 2 * y - x₀
    have hv : 0 < v := by linarith
    have hy_eq : (x₀ + v) / 2 = y := by dsimp [v]; ring
    let h : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * Φ u + (1 / 2 : ℝ) * Φ v - Φ ((u + v) / 2)
    have hh_conv : ConvexOn ℝ (Set.Ici 0) h := by
      refine ⟨convex_Ici 0, fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ ?_⟩
      have h1 : (Matrix.of (fun _ _ : Fin 1 ↦ (u₁ : ℂ)),
          Matrix.of (fun _ _ : Fin 1 ↦ (v : ℂ))) ∈
          ({A : Matrix (Fin 1) (Fin 1) ℂ | A.PosSemidef} ×ˢ
            {B : Matrix (Fin 1) (Fin 1) ℂ | B.PosSemidef}) :=
        ⟨finOne_posSemidef_of_nonneg hu₁, finOne_posSemidef_of_nonneg (le_of_lt hv)⟩
      have h2 : (Matrix.of (fun _ _ : Fin 1 ↦ (u₂ : ℂ)),
          Matrix.of (fun _ _ : Fin 1 ↦ (v : ℂ))) ∈
          ({A : Matrix (Fin 1) (Fin 1) ℂ | A.PosSemidef} ×ˢ
            {B : Matrix (Fin 1) (Fin 1) ℂ | B.PosSemidef}) :=
        ⟨finOne_posSemidef_of_nonneg hu₂, finOne_posSemidef_of_nonneg (le_of_lt hv)⟩
      have hdef := (hΦ.convexOn_matrixPhiDefect_fin 1 (t := 1 / 2) (by norm_num)).2 h1 h2 ha hb hab
      have hp1 : (a • (Matrix.of (fun _ _ : Fin 1 ↦ (u₁ : ℂ)),
            Matrix.of (fun _ _ : Fin 1 ↦ (v : ℂ))) +
          b • (Matrix.of (fun _ _ : Fin 1 ↦ (u₂ : ℂ)),
            Matrix.of (fun _ _ : Fin 1 ↦ (v : ℂ)))).1 =
          Matrix.of (fun _ _ : Fin 1 ↦ ((a * u₁ + b * u₂ : ℝ) : ℂ)) := by
        ext i j; fin_cases i; fin_cases j; simp [Complex.real_smul]
      have hp2 : (a • (Matrix.of (fun _ _ : Fin 1 ↦ (u₁ : ℂ)),
            Matrix.of (fun _ _ : Fin 1 ↦ (v : ℂ))) +
          b • (Matrix.of (fun _ _ : Fin 1 ↦ (u₂ : ℂ)),
            Matrix.of (fun _ _ : Fin 1 ↦ (v : ℂ)))).2 =
          Matrix.of (fun _ _ : Fin 1 ↦ (v : ℂ)) := by
        ext i j; fin_cases i; fin_cases j
        simp only [Prod.snd_add, Prod.smul_snd, Matrix.add_apply, Matrix.smul_apply,
          Complex.real_smul, Matrix.of_apply]
        rw [← add_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
      dsimp only at hdef
      rw [hp1, hp2, finOne_matrixPhiDefect, finOne_matrixPhiDefect, finOne_matrixPhiDefect] at hdef
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hdef
      simp only [smul_eq_mul] at hdef
      simpa only [h, smul_eq_mul,
        show ∀ u : ℝ, (1 / 2 : ℝ) * u + (1 / 2 : ℝ) * v = (u + v) / 2 by intro u; ring] using hdef
    have hh_c2 : ContDiffOn ℝ 2 h (Set.Ioi 0) := by
      have h1 : ContDiffOn ℝ 2 (fun u : ℝ ↦ (1 / 2 : ℝ) * Φ u + (1 / 2 : ℝ) * Φ v) (Set.Ioi 0) :=
        (hΦ.contDiffOn.const_smul (1 / 2 : ℝ)).add contDiffOn_const
      have h2 : ContDiffOn ℝ 2 (fun u : ℝ ↦ Φ ((u + v) / 2)) (Set.Ioi 0) :=
        hΦ.contDiffOn.comp (by fun_prop) fun u hu ↦ by
          simp only [Set.mem_Ioi] at hu ⊢; positivity
      exact h1.sub h2
    have hh_d2 : 0 ≤ deriv (deriv h) x₀ :=
      deriv2_nonneg_of_convexOn hh_conv hh_c2 x₀ hx₀
    have hd_eq : ∀ u ∈ Set.Ioi (0 : ℝ),
        deriv h u = (1 / 2 : ℝ) * deriv Φ u - (1 / 2 : ℝ) * deriv Φ ((u + v) / 2) := by
      intro u hu
      have hΦu : HasDerivAt Φ (deriv Φ u) u :=
        ((hΦ.contDiffOn.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioi.mem_nhds hu)).hasDerivAt
      have hum : (u + v) / 2 ∈ Set.Ioi (0 : ℝ) := by
        simp only [Set.mem_Ioi] at hu ⊢; positivity
      have hΦm : HasDerivAt Φ (deriv Φ ((u + v) / 2)) ((u + v) / 2) :=
        ((hΦ.contDiffOn.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioi.mem_nhds hum)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ ↦ (t + v) / 2) (1 / 2 : ℝ) u := by
        simpa [add_div] using ((hasDerivAt_id u).div_const 2).add_const (v / 2)
      have htot : HasDerivAt h
          ((1 / 2 : ℝ) * deriv Φ u - (1 / 2 : ℝ) * deriv Φ ((u + v) / 2)) u := by
        have ha : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Φ t + (1 / 2 : ℝ) * Φ v)
            ((1 / 2 : ℝ) * deriv Φ u) u :=
          (hΦu.const_mul (1 / 2 : ℝ)).add_const ((1 / 2 : ℝ) * Φ v)
        have hb : HasDerivAt (fun t : ℝ ↦ Φ ((t + v) / 2))
            (deriv Φ ((u + v) / 2) * (1 / 2 : ℝ)) u :=
          hΦm.comp u hlin
        have hsub := ha.sub hb
        rwa [mul_comm (deriv Φ ((u + v) / 2)) (1 / 2 : ℝ)] at hsub
      exact htot.deriv
    have hd2_val : deriv (deriv h) x₀ =
        (1 / 2 : ℝ) * deriv (deriv Φ) x₀ - (1 / 4 : ℝ) * deriv (deriv Φ) y := by
      have hd1_Φ : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi 0) :=
        hΦ.contDiffOn.deriv_of_isOpen isOpen_Ioi (by norm_num)
      have hdΦ0 : HasDerivAt (deriv Φ) (deriv (deriv Φ) x₀) x₀ :=
        ((hd1_Φ.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioi.mem_nhds hx₀)).hasDerivAt
      have hdΦy : HasDerivAt (deriv Φ) (deriv (deriv Φ) y) y :=
        ((hd1_Φ.differentiableOn (by simp)).differentiableAt
          (isOpen_Ioi.mem_nhds hy_pos)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ ↦ (t + v) / 2) (1 / 2 : ℝ) x₀ := by
        simpa [add_div] using ((hasDerivAt_id x₀).div_const 2).add_const (v / 2)
      have hd_rhs : HasDerivAt
          (fun u : ℝ ↦ (1 / 2 : ℝ) * deriv Φ u - (1 / 2 : ℝ) * deriv Φ ((u + v) / 2))
          ((1 / 2 : ℝ) * deriv (deriv Φ) x₀ - (1 / 4 : ℝ) * deriv (deriv Φ) y) x₀ := by
        have ha : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * deriv Φ u)
            ((1 / 2 : ℝ) * deriv (deriv Φ) x₀) x₀ :=
          hdΦ0.const_mul (1 / 2 : ℝ)
        have hb : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * deriv Φ ((u + v) / 2))
            ((1 / 2 : ℝ) * (deriv (deriv Φ) y * (1 / 2 : ℝ))) x₀ :=
          (hdΦy.comp_of_eq x₀ hlin hy_eq.symm).const_mul (1 / 2 : ℝ)
        have hsub := ha.sub hb
        rwa [show (1 / 2 : ℝ) * (deriv (deriv Φ) y * (1 / 2 : ℝ)) =
          (1 / 4 : ℝ) * deriv (deriv Φ) y by ring] at hsub
      have hev : deriv h =ᶠ[𝓝 x₀]
          fun u : ℝ ↦ (1 / 2 : ℝ) * deriv Φ u - (1 / 2 : ℝ) * deriv Φ ((u + v) / 2) :=
        eventually_nhds_iff.mpr ⟨Set.Ioi 0, hd_eq, isOpen_Ioi, hx₀⟩
      rw [hev.deriv_eq]
      exact hd_rhs.deriv
    rw [hd2_val, hdx₀, mul_zero, zero_sub] at hh_d2
    linarith [hnn y hy_pos]
  intro s hs
  by_contra hle
  push Not at hle
  have hs0 : deriv (deriv Φ) s = 0 := le_antisymm hle (hnn s hs)
  have hall : ∀ y > 0, deriv (deriv Φ) y = 0 :=
    forall_eq_zero_of_half_eq_zero hhalf s hs hs0
  exact hΦ.not_affine (eq_affine_of_deriv2_eq_zero_on_Ioi hΦ.continuousOn hΦ.contDiffOn hall)

namespace SpectralDetail

/-- Real spectrum of a positive definite matrix is contained in `(0, ∞)`. -/
lemma spectrum_subset_Ioi_of_posDef {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) : spectrum ℝ A ⊆ Set.Ioi 0 := by
  intro x hx
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hA.eigenvalues_pos i

/-- Positivity of every entry of `dividedDiffMatrix (deriv Φ) A` when `Φ'' > 0` and `A > 0`. -/
lemma dividedDiffMatrix_deriv_pos_of_posDef {Φ : ℝ → ℝ}
    (hΦ_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosDef) (i j : ι) :
    0 < dividedDiffMatrix (deriv Φ) A hA.isHermitian i j := by
  have hd1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi 0) :=
    hdiff.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  rw [dividedDiffMatrix_eq_integral isOpen_Ioi (convex_Ioi 0) hd1 A hA.isHermitian
    (spectrum_subset_Ioi_of_posDef hA) i j]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * hA.isHermitian.eigenvalues i + t * hA.isHermitian.eigenvalues j ∈ Set.Ioi 0 :=
    fun t ht ↦ (convex_Ioi (0 : ℝ)) (hA.eigenvalues_pos i) (hA.eigenvalues_pos j)
      (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hcont : ContinuousOn (fun t : ℝ ↦
      deriv (deriv Φ) ((1 - t) * hA.isHermitian.eigenvalues i + t * hA.isHermitian.eigenvalues j))
      (Set.Icc 0 1) :=
    (hd1.deriv_of_isOpen isOpen_Ioi (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.comp
      (by fun_prop) fun t ht ↦ hseg t ht
  exact intervalIntegral.integral_pos zero_lt_one hcont
    (fun t ht ↦ (hΦ_pos _ (hseg t (Set.Ioc_subset_Icc_self ht))).le)
    ⟨0, ⟨le_rfl, zero_le_one⟩, hΦ_pos _ (hseg 0 ⟨le_rfl, zero_le_one⟩)⟩

/-- Right inverse identity for `daleckiiKreinDerivInvCLM` assuming `Φ'' > 0` on `(0, ∞)`. -/
lemma daleckiiKreinCLM_daleckiiKreinDerivInvCLM_of_pos {Φ : ℝ → ℝ}
    (hΦ_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hA : (A : Matrix ι ι 𝕜).PosDef)
    (B : selfAdjoint (Matrix ι ι 𝕜)) :
    daleckiiKreinCLM (deriv Φ) A (daleckiiKreinDerivInvCLM Φ A B) = (B : Matrix ι ι 𝕜) := by
  set hAh : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  set U : Matrix ι ι 𝕜 := ↑hAh.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hAh.eigenvectorUnitary
  rw [daleckiiKreinCLM_apply, daleckiiKreinDerivInvCLM_apply]; dsimp only
  set Γ : Matrix ι ι ℝ := dividedDiffMatrix (deriv Φ) (A : Matrix ι ι 𝕜) hAh
  set Γinv : Matrix ι ι ℝ := Matrix.of fun i j ↦ (Γ i j)⁻¹
  have hconj :
      Uᴴ * (U * (Γinv.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) * Uᴴ) * U =
      Γinv.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U) := by
    calc Uᴴ * (U * (Γinv.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) * Uᴴ) * U
        = (Uᴴ * U) * (Γinv.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Γinv.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
  rw [hconj]
  have hhad :
      Γ.map (algebraMap ℝ 𝕜) ⊙ (Γinv.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) =
      Uᴴ * (B : Matrix ι ι 𝕜) * U := by
    ext i j
    have hpos : 0 < Γ i j := by
      simpa [Γ] using dividedDiffMatrix_deriv_pos_of_posDef hΦ_pos hdiff hA i j
    simp only [hadamard_apply, map_apply, Γinv, Matrix.of_apply, RCLike.algebraMap_eq_ofReal,
      ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hpos.ne', RCLike.ofReal_one, one_mul]
  rw [hhad]
  calc U * (Uᴴ * (B : Matrix ι ι 𝕜) * U) * Uᴴ
      = (U * Uᴴ) * (B : Matrix ι ι 𝕜) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = (B : Matrix ι ι 𝕜) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]

/-- Left inverse identity for `daleckiiKreinDerivInvCLM` assuming `Φ'' > 0` on `(0, ∞)`. -/
lemma daleckiiKreinDerivInvCLM_daleckiiKreinCLM_of_pos {Φ : ℝ → ℝ}
    (hΦ_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < deriv (deriv Φ) s)
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hA : (A : Matrix ι ι 𝕜).PosDef)
    (B : selfAdjoint (Matrix ι ι 𝕜)) :
    daleckiiKreinDerivInvCLM Φ A
      ⟨daleckiiKreinCLM (deriv Φ) A B, isSelfAdjoint_daleckiiKreinCLM (deriv Φ) A B⟩ = B := by
  ext i j
  set hAh : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  set U : Matrix ι ι 𝕜 := ↑hAh.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hAh.eigenvectorUnitary
  rw [daleckiiKreinDerivInvCLM_apply]; dsimp only; rw [daleckiiKreinCLM_apply]; dsimp only
  set Γ : Matrix ι ι ℝ := dividedDiffMatrix (deriv Φ) (A : Matrix ι ι 𝕜) hAh
  set Γinv : Matrix ι ι ℝ := Matrix.of fun r c ↦ (Γ r c)⁻¹
  have hconj :
      Uᴴ * (U * (Γ.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) * Uᴴ) * U =
      Γ.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U) := by
    calc Uᴴ * (U * (Γ.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) * Uᴴ) * U
        = (Uᴴ * U) * (Γ.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) * (Uᴴ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Γ.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
  rw [hconj]
  have hhad :
      Γinv.map (algebraMap ℝ 𝕜) ⊙ (Γ.map (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (B : Matrix ι ι 𝕜) * U)) =
      Uᴴ * (B : Matrix ι ι 𝕜) * U := by
    ext r c
    have hpos : 0 < Γ r c := by
      simpa [Γ] using dividedDiffMatrix_deriv_pos_of_posDef hΦ_pos hdiff hA r c
    simp only [hadamard_apply, map_apply, Γinv, Matrix.of_apply, RCLike.algebraMap_eq_ofReal,
      ← mul_assoc, ← RCLike.ofReal_mul, inv_mul_cancel₀ hpos.ne', RCLike.ofReal_one, one_mul]
  rw [hhad]
  have hmul : U * (Uᴴ * (B : Matrix ι ι 𝕜) * U) * Uᴴ = (B : Matrix ι ι 𝕜) := by
    calc U * (Uᴴ * (B : Matrix ι ι 𝕜) * U) * Uᴴ
        = (U * Uᴴ) * (B : Matrix ι ι 𝕜) * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = (B : Matrix ι ι 𝕜) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  rw [hmul]

end SpectralDetail

/-- Right inverse identity for `daleckiiKreinDerivInvCLM` when $\Phi \in \mathscr{F}_M$ and
$A > 0$. -/
theorem daleckiiKreinCLM_daleckiiKreinDerivInvCLM {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ)
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hA : (A : Matrix ι ι 𝕜).PosDef)
    (B : selfAdjoint (Matrix ι ι 𝕜)) :
    daleckiiKreinCLM (deriv Φ) A (daleckiiKreinDerivInvCLM Φ A B) = (B : Matrix ι ι 𝕜) :=
  daleckiiKreinCLM_daleckiiKreinDerivInvCLM_of_pos
    (deriv2_pos_of_matrixPhiClass hΦ) hΦ.contDiffOn hA B

/-- Left inverse identity for `daleckiiKreinDerivInvCLM` when $\Phi \in \mathscr{F}_M$ and
$A > 0$. -/
theorem daleckiiKreinDerivInvCLM_daleckiiKreinCLM {Φ : ℝ → ℝ} (hΦ : MatrixPhiClass Φ)
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hA : (A : Matrix ι ι 𝕜).PosDef)
    (B : selfAdjoint (Matrix ι ι 𝕜)) :
    daleckiiKreinDerivInvCLM Φ A
      ⟨daleckiiKreinCLM (deriv Φ) A B, isSelfAdjoint_daleckiiKreinCLM (deriv Φ) A B⟩ = B :=
  daleckiiKreinDerivInvCLM_daleckiiKreinCLM_of_pos
    (deriv2_pos_of_matrixPhiClass hΦ) hΦ.contDiffOn hA B

end InverseDaleckiiKrein

namespace SpectralDetail

/-- Openness along lines: `A + t • V` remains positive definite for small `t` when `A > 0`. -/
lemma posDef_add_smul_eventually {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι]
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hA : (A : Matrix ι ι 𝕜).PosDef)
    (V : selfAdjoint (Matrix ι ι 𝕜)) :
    ∀ᶠ t : ℝ in 𝓝 0, ((A + t • V : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜).PosDef := by
  have hcont0 : Continuous (fun t : ℝ ↦ (A : Matrix ι ι 𝕜) + t • (V : Matrix ι ι 𝕜)) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    exact continuous_const.add ((RCLike.continuous_ofReal.comp continuous_id).mul continuous_const)
  have hcont : Continuous (fun t : ℝ ↦ A + t • V) := hcont0.subtype_mk _
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ A + t • V) ⁻¹' {X : selfAdjoint (Matrix ι ι 𝕜) |
      (X : Matrix ι ι 𝕜).PosDef} := by simpa using hA
  exact (Matrix.isOpen_setOfPred_posDef_selfAdjoint.preimage hcont).mem_nhds h0

/-- Directional derivative at `t = 0` of `t ↦ Re tr(Φ(A + t • V))` for `A > 0`. -/
lemma hasDerivAt_re_traceSpectralFun {Φ : ℝ → ℝ} (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0))
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hA : (A : Matrix ι ι 𝕜).PosDef)
    (V : selfAdjoint (Matrix ι ι 𝕜)) :
    HasDerivAt
      (fun t : ℝ ↦
        RCLike.re (cfc Φ ((A + t • V : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜)).trace)
      (RCLike.re (daleckiiKreinCLM Φ A V).trace) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hf : HasFDerivAt (traceSpectralFun Φ) (traceSpectralGradCLM Φ A) (A + (0 : ℝ) • V) := by
    rw [zero_smul, add_zero]
    exact hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioi (convex_Ioi 0)
      (hdiff.of_le (by norm_num)) (spectrum_subset_Ioi_of_posDef hA)
  have hline : HasDerivAt (fun t : ℝ ↦ A + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add A
  have hcomp := (RCLike.reCLM.hasFDerivAt.comp (A + (0 : ℝ) • V) hf).comp_hasDerivAt 0 hline
  convert hcomp using 1
  · ext t; simp only [Function.comp_apply, RCLike.reCLM_apply, traceSpectralFun_def]
  · simp only [ContinuousLinearMap.comp_apply, RCLike.reCLM_apply]
    rw [trace_daleckiiKreinCLM, traceSpectralGradCLM_apply]

/-- Directional derivative at `t = 0` of `t ↦ Re tr(DΦ(A + t • V)(V))` for `A > 0`. -/
lemma hasDerivAt_re_trace_daleckiiKreinCLM {Φ : ℝ → ℝ}
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : selfAdjoint (Matrix ι ι 𝕜)} (hA : (A : Matrix ι ι 𝕜).PosDef)
    (V : selfAdjoint (Matrix ι ι 𝕜)) :
    HasDerivAt
      (fun t : ℝ ↦ RCLike.re (daleckiiKreinCLM Φ (A + t • V) V).trace)
      (RCLike.re (traceSpectralHessianCLM Φ A V V)) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hf : HasFDerivAt (traceSpectralGradCLM Φ) (traceSpectralHessianCLM Φ A) A :=
    hasFDerivAt_traceSpectralGradCLM_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hdiff
      (spectrum_subset_Ioi_of_posDef hA)
  have hev0 := (ContinuousLinearMap.apply ℝ 𝕜 V).hasFDerivAt.comp A hf
  have hev : HasFDerivAt
      (⇑(ContinuousLinearMap.apply ℝ 𝕜 V) ∘ traceSpectralGradCLM Φ)
      ((ContinuousLinearMap.apply ℝ 𝕜 V).comp (traceSpectralHessianCLM Φ A))
      (A + (0 : ℝ) • V) := by rw [zero_smul, add_zero]; exact hev0
  have hline : HasDerivAt (fun t : ℝ ↦ A + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add A
  have hcomp := (RCLike.reCLM.hasFDerivAt.comp (A + (0 : ℝ) • V) hev).comp_hasDerivAt 0 hline
  convert hcomp using 1
  · ext t
    simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, RCLike.reCLM_apply]
    rw [trace_daleckiiKreinCLM, traceSpectralGradCLM_apply]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, RCLike.reCLM_apply]

/-- Integral representation of divided differences `dslope f a b` on an open convex set. -/
lemma dslope_eq_integral_of_contDiffOn {f : ℝ → ℝ} {s : Set ℝ} (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s) (hf : ContDiffOn ℝ 1 f s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    dslope f a b = ∫ t in (0 : ℝ)..1, deriv f ((1 - t) * a + t * b) := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + t * (b - a) ∈ s := fun t ht ↦ by
    rw [show a + t * (b - a) = (1 - t) * a + t * b by ring]
    exact hs_conv ha hb (sub_nonneg.2 ht.2) ht.1 (by ring)
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt f (deriv f (a + t * (b - a))) (a + t * (b - a)) := fun t ht ↦
    ((hf.differentiableOn (by simp)).differentiableAt (hs_open.mem_nhds (hseg t ht))).hasDerivAt
  have hcont : ContinuousOn (fun t : ℝ ↦ deriv f (a + t * (b - a))) (Set.Icc 0 1) :=
    (hf.deriv_of_isOpen hs_open (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.comp
      (by fun_prop) fun _ ht ↦ hseg _ ht
  simp_rw [show ∀ t : ℝ, (1 - t) * a + t * b = a + t * (b - a) by intro; ring]
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub hcont hdiff
  simp only [smul_eq_mul, add_sub_cancel] at hftc
  rcases eq_or_ne b a with rfl | hne
  · rw [dslope_same]; simp
  · rw [dslope_of_ne f hne, slope_def_field, div_eq_iff (sub_ne_zero.2 hne)]
    simpa only [mul_comm] using hftc.symm

private lemma daleckiiKreinCLM_pow_eq_sum_aux {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (n : ℕ) (A H : selfAdjoint (Matrix ι ι 𝕜)) :
    daleckiiKreinCLM (fun x : ℝ ↦ x ^ n) A H = ∑ k ∈ Finset.range n,
      (A : Matrix ι ι 𝕜) ^ k * (H : Matrix ι ι 𝕜) * (A : Matrix ι ι 𝕜) ^ (n - 1 - k) := by
  set hA : (A : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr A.2
  set U : Matrix ι ι 𝕜 := ↑hA.eigenvectorUnitary
  set D : Matrix ι ι 𝕜 := diagonal (fun i ↦ (hA.eigenvalues i : 𝕜))
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := by
    simpa [U, Unitary.coe_star, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hApow : ∀ m : ℕ, (A : Matrix ι ι 𝕜) ^ m = U * D ^ m * Uᴴ := fun m ↦ by
    induction m with
    | zero => simp [U, hUU']
    | succ m ih =>
      have hA_eq : (A : Matrix ι ι 𝕜) = U * D * Uᴴ := by
        simpa only [U, D, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
          Function.comp_def] using hA.spectral_theorem
      rw [pow_succ, pow_succ, ih, hA_eq]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hUU, one_mul, ← Matrix.mul_assoc (D ^ m)]
  rw [show ∑ k ∈ Finset.range n, (A : Matrix ι ι 𝕜) ^ k * (H : Matrix ι ι 𝕜) *
        (A : Matrix ι ι 𝕜) ^ (n - 1 - k) = U * (∑ k ∈ Finset.range n,
        D ^ k * (Uᴴ * (H : Matrix ι ι 𝕜) * U) * D ^ (n - 1 - k)) * Uᴴ by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hApow k, hApow (n - 1 - k)]
    simp [Matrix.mul_assoc]]
  rw [daleckiiKreinCLM_apply]
  dsimp only
  congr 2
  ext i j
  simp only [D, hadamard_apply, map_apply, dividedDiffMatrix_pow, RCLike.algebraMap_eq_ofReal,
    Matrix.sum_apply, diagonal_pow, diagonal_mul, mul_diagonal, Pi.pow_apply, map_sum,
    RCLike.ofReal_mul, RCLike.ofReal_pow, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma daleckiiKreinCLM_poly_continuous {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    (q : Polynomial ℝ) (V : selfAdjoint (Matrix ι ι 𝕜)) :
    Continuous (fun X : selfAdjoint (Matrix ι ι 𝕜) ↦ daleckiiKreinCLM (fun x ↦ q.eval x) X V) := by
  have heq : (fun X : selfAdjoint (Matrix ι ι 𝕜) ↦ daleckiiKreinCLM (fun x ↦ q.eval x) X V) =
      fun X : selfAdjoint (Matrix ι ι 𝕜) ↦
        ∑ k ∈ q.support, (q.coeff k : ℝ) •
          ∑ m ∈ Finset.range k, (X : Matrix ι ι 𝕜) ^ m * (V : Matrix ι ι 𝕜) *
            (X : Matrix ι ι 𝕜) ^ (k - 1 - m) := by
    ext X i j
    set hX : (X : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr X.2
    have hpoly : dividedDiffMatrix (fun x : ℝ ↦ q.eval x) (X : Matrix ι ι 𝕜) hX =
        ∑ k ∈ q.support, q.coeff k •
          dividedDiffMatrix (fun x : ℝ ↦ x ^ k) (X : Matrix ι ι 𝕜) hX := by
      ext r c
      simp only [dividedDiffMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      have hsum : (fun x : ℝ ↦ q.eval x) = fun x : ℝ ↦ ∑ k ∈ q.support, q.coeff k * x ^ k := by
        ext x; simp [Polynomial.eval_eq_sum, Polynomial.sum_def]
      rw [hsum]
      rcases eq_or_ne (hX.eigenvalues c) (hX.eigenvalues r) with h | h
      · simp only [h, dslope_same]
        have hd : HasDerivAt (fun x : ℝ ↦ ∑ k ∈ q.support, q.coeff k * x ^ k)
            (∑ k ∈ q.support, q.coeff k * (k * hX.eigenvalues r ^ (k - 1)))
            (hX.eigenvalues r) := by
          simpa using HasDerivAt.fun_sum fun k _ ↦
            (hasDerivAt_pow k (hX.eigenvalues r)).const_mul (q.coeff k)
        rw [hd.deriv]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [deriv_pow_field]
      · simp only [dslope_of_ne _ h, slope_def_field, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    rw [daleckiiKreinCLM_apply]
    dsimp only
    rw [hpoly]
    have hlin :
        ((∑ k ∈ q.support, q.coeff k •
            dividedDiffMatrix (fun x : ℝ ↦ x ^ k) (X : Matrix ι ι 𝕜) hX).map
          (algebraMap ℝ 𝕜)) =
        ∑ k ∈ q.support, (q.coeff k : ℝ) •
          ((dividedDiffMatrix (fun x : ℝ ↦ x ^ k) (X : Matrix ι ι 𝕜) hX).map
            (algebraMap ℝ 𝕜)) := by
      ext r c
      simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
        RCLike.algebraMap_eq_ofReal, RCLike.real_smul_eq_coe_mul]
    rw [hlin]
    simp_rw [← daleckiiKreinCLM_pow_eq_sum_aux]
    simp only [daleckiiKreinCLM_apply]
    have hsum_had :
        (∑ k ∈ q.support, (q.coeff k : ℝ) •
          (dividedDiffMatrix (fun x : ℝ ↦ x ^ k) (X : Matrix ι ι 𝕜) hX).map (algebraMap ℝ 𝕜)) ⊙
          ((hX.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * (V : Matrix ι ι 𝕜) *
            (hX.eigenvectorUnitary : Matrix ι ι 𝕜)) =
        ∑ k ∈ q.support, (q.coeff k : ℝ) •
          ((dividedDiffMatrix (fun x : ℝ ↦ x ^ k) (X : Matrix ι ι 𝕜) hX).map (algebraMap ℝ 𝕜) ⊙
            ((hX.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ * (V : Matrix ι ι 𝕜) *
              (hX.eigenvectorUnitary : Matrix ι ι 𝕜))) := by
      ext r c
      simp only [hadamard_apply, Matrix.sum_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul,
        Finset.sum_mul, mul_assoc]
    rw [hsum_had, Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
  rw [heq]
  fun_prop

/-- Continuity of `s ↦ Re (traceSpectralHessianCLM Φ ((1 - s) • Q + s • P) V V)` on `[0, 1]`. -/
lemma continuousOn_re_traceSpectralHessianCLM_segment {Φ : ℝ → ℝ}
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {Q P : selfAdjoint (Matrix ι ι 𝕜)} (hQ : (Q : Matrix ι ι 𝕜).PosDef)
    (hP : (P : Matrix ι ι 𝕜).PosDef) (V : selfAdjoint (Matrix ι ι 𝕜)) :
    ContinuousOn
      (fun s : ℝ ↦ RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • Q + s • P) V V))
      (Set.Icc 0 1) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hzero :
        (fun s : ℝ ↦ RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • Q + s • P) V V)) =
        fun _ ↦ 0 := by ext s; simp [traceSpectralHessianCLM_apply, trace]
    rw [hzero]; exact continuousOn_const
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℝ (Matrix ι ι 𝕜) := Matrix.l2OpNormedAlgebraReal
  set γ : ℝ → selfAdjoint (Matrix ι ι 𝕜) := fun s ↦ (1 - s) • Q + s • P
  set lamQ : ℝ := Finset.univ.inf' Finset.univ_nonempty hQ.isHermitian.eigenvalues
  set lamP : ℝ := Finset.univ.inf' Finset.univ_nonempty hP.isHermitian.eigenvalues
  have hlamQ : 0 < lamQ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hQ.eigenvalues_pos i
  have hlamP : 0 < lamP :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hP.eigenvalues_pos i
  set a : ℝ := min lamQ lamP
  have ha : 0 < a := lt_min hlamQ hlamP
  set b : ℝ := ‖(Q : Matrix ι ι 𝕜)‖ + ‖(P : Matrix ι ι 𝕜)‖ + a
  have hab : a ≤ b := by linarith [norm_nonneg (Q : Matrix ι ι 𝕜), norm_nonneg (P : Matrix ι ι 𝕜)]
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha hx.1
  have heig_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ i : ι,
      (isHermitian_iff_isSelfAdjoint.mpr (γ s).2).eigenvalues i ∈ Set.Icc a b := by
    intro s hs i
    let hγ : (γ s : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (γ s).2
    have hγ_coe : (γ s : Matrix ι ι 𝕜) =
        (1 - s) • (Q : Matrix ι ι 𝕜) + s • (P : Matrix ι ι 𝕜) := rfl
    have hupper : hγ.eigenvalues i ≤ b := by
      have h1 : |hγ.eigenvalues i| ≤ ‖(γ s : Matrix ι ι 𝕜)‖ := by
        rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hγ]
        exact norm_le_pi_norm hγ.eigenvalues i
      have h2 : ‖(γ s : Matrix ι ι 𝕜)‖ ≤ ‖(Q : Matrix ι ι 𝕜)‖ + ‖(P : Matrix ι ι 𝕜)‖ := by
        rw [hγ_coe]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs.2),
          Real.norm_of_nonneg hs.1]
        have h1s : (1 - s) * ‖(Q : Matrix ι ι 𝕜)‖ ≤ 1 * ‖(Q : Matrix ι ι 𝕜)‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hs.1]) (norm_nonneg _)
        have hs' : s * ‖(P : Matrix ι ι 𝕜)‖ ≤ 1 * ‖(P : Matrix ι ι 𝕜)‖ :=
          mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        linarith
      linarith [(le_abs_self (hγ.eigenvalues i)).trans (h1.trans h2)]
    have hlower : a ≤ hγ.eigenvalues i := by
      set v : EuclideanSpace 𝕜 ι := hγ.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hγ.eigenvectorBasis.norm_eq_one i
      have heig_v : hγ.eigenvalues i = RCLike.re ⟪v, (γ s : Matrix ι ι 𝕜).toEuclideanLin v⟫_𝕜 := by
        have h0 : (hγ.eigenvalues i : 𝕜) = ⟪v, (γ s : Matrix ι ι 𝕜).toEuclideanLin v⟫_𝕜 := by
          rw [hγ.toEuclideanLin_eigenvectorBasis i, inner_smul_right,
            hγ.eigenvectorBasis.inner_eq_one i, mul_one]
        rw [← h0, RCLike.ofReal_re]
      have hquad_lower : ∀ {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (μ : ℝ),
          (∀ j, μ ≤ hM.eigenvalues j) → μ ≤ RCLike.re ⟪v, M.toEuclideanLin v⟫_𝕜 := by
        intro M hM μ hμ
        have hrepr : v = ∑ j : ι, ⟪hM.eigenvectorBasis j, v⟫_𝕜 • hM.eigenvectorBasis j :=
          (hM.eigenvectorBasis.sum_repr' v).symm
        have hquad : ⟪v, M.toEuclideanLin v⟫_𝕜 =
            ∑ j : ι, (hM.eigenvalues j : 𝕜) * (‖⟪hM.eigenvectorBasis j, v⟫_𝕜‖ : 𝕜) ^ 2 := by
          conv_lhs => rw [hrepr]
          exact hM.inner_toEuclideanLin_sum_smul_eigenvectorBasis _
        rw [hquad, map_sum]
        have hsum_w : ∑ j : ι, ‖⟪hM.eigenvectorBasis j, v⟫_𝕜‖ ^ 2 = 1 := by
          rw [OrthonormalBasis.sum_sq_norm_inner_right hM.eigenvectorBasis v, hv_norm, one_pow]
        calc μ = ∑ j : ι, μ * ‖⟪hM.eigenvectorBasis j, v⟫_𝕜‖ ^ 2 := by
              rw [← Finset.mul_sum, hsum_w, mul_one]
          _ ≤ ∑ j : ι, RCLike.re ((hM.eigenvalues j : 𝕜) *
                (‖⟪hM.eigenvectorBasis j, v⟫_𝕜‖ : 𝕜) ^ 2) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              simp only [← RCLike.ofReal_pow, ← RCLike.ofReal_mul, RCLike.ofReal_re]
              exact mul_le_mul_of_nonneg_right (hμ j) (sq_nonneg _)
      have hQv : lamQ ≤ RCLike.re ⟪v, (Q : Matrix ι ι 𝕜).toEuclideanLin v⟫_𝕜 :=
        hquad_lower hQ.isHermitian lamQ fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
      have hPv : lamP ≤ RCLike.re ⟪v, (P : Matrix ι ι 𝕜).toEuclideanLin v⟫_𝕜 :=
        hquad_lower hP.isHermitian lamP fun j ↦ Finset.inf'_le _ (Finset.mem_univ j)
      have hlin : (γ s : Matrix ι ι 𝕜).toEuclideanLin =
          (1 - s) • (Q : Matrix ι ι 𝕜).toEuclideanLin + s • (P : Matrix ι ι 𝕜).toEuclideanLin := by
        ext w j
        simp [hγ_coe, toLpLin_apply, smul_mulVec, RCLike.real_smul_eq_coe_mul]
      have hsmul : ∀ (r : ℝ) (w : EuclideanSpace 𝕜 ι), r • w = (r : 𝕜) • w := fun r w ↦ by
        ext j
        simp [RCLike.real_smul_eq_coe_mul]
      have hre_mul : ∀ (r : ℝ) (z : 𝕜), RCLike.re ((r : 𝕜) * z) = r * RCLike.re z := fun r z ↦ by
        simp
      rw [heig_v, hlin, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hsmul (1 - s), hsmul s, inner_add_right, inner_smul_right, inner_smul_right, map_add,
        hre_mul, hre_mul]
      have h1 : (1 - s) * a ≤ (1 - s) * RCLike.re ⟪v, (Q : Matrix ι ι 𝕜).toEuclideanLin v⟫_𝕜 :=
        mul_le_mul_of_nonneg_left ((min_le_left lamQ lamP).trans hQv) (sub_nonneg.2 hs.2)
      have h2 : s * a ≤ s * RCLike.re ⟪v, (P : Matrix ι ι 𝕜).toEuclideanLin v⟫_𝕜 :=
        mul_le_mul_of_nonneg_left ((min_le_right lamQ lamP).trans hPv) hs.1
      linarith
    exact ⟨hlower, hupper⟩
  have hd2_cont : ContinuousOn (deriv (deriv Φ)) (Set.Icc a b) :=
    ((hdiff.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).deriv_of_isOpen
      isOpen_Ioi (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn.mono hIcc_sub
  have hpoly : ∀ n : ℕ, ∃ Qp : Polynomial ℝ,
      ∀ x ∈ Set.Icc a b, |Qp.derivative.eval x - deriv (deriv Φ) x| ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b (deriv (deriv Φ)) hd2_cont
      (1 / ((n : ℝ) + 1)) (by positivity)
    let Qp : Polynomial ℝ :=
      q.sum fun k c ↦ Polynomial.C (c / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
    have hQpd : Qp.derivative = q := by
      dsimp only [Qp]
      rw [Polynomial.sum_def, map_sum]
      conv_rhs => rw [q.as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.derivative_C_mul_X_pow]
      simp [div_mul_cancel₀ _ (show ((k : ℝ) + 1) ≠ 0 by positivity)]
    exact ⟨Qp, fun x hx ↦ hQpd ▸ (hq x hx).le⟩
  choose Qp hQp using hpoly
  have hcont_seq : ∀ n : ℕ, ContinuousOn
      (fun s : ℝ ↦ RCLike.re (daleckiiKreinCLM (fun x ↦ (Qp n).eval x) (γ s) V *
        (V : Matrix ι ι 𝕜)).trace) (Set.Icc 0 1) := by
    intro n
    have hγ_cont : Continuous γ :=
      Continuous.subtype_mk
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)) _
    have hc1 : Continuous (fun s : ℝ ↦ daleckiiKreinCLM (fun x ↦ (Qp n).eval x) (γ s) V) :=
      (daleckiiKreinCLM_poly_continuous (Qp n) V).comp hγ_cont
    have hc2 : Continuous (fun s : ℝ ↦
        RCLike.re (daleckiiKreinCLM (fun x ↦ (Qp n).eval x) (γ s) V *
          (V : Matrix ι ι 𝕜)).trace) := by
      refine RCLike.reCLM.continuous.comp ?_
      have hmul : Continuous (fun s : ℝ ↦
          daleckiiKreinCLM (fun x ↦ (Qp n).eval x) (γ s) V * (V : Matrix ι ι 𝕜)) :=
        hc1.matrix_mul continuous_const
      unfold Matrix.trace
      have hsum_cont : ∀ s : Finset ι,
          Continuous (fun t : ℝ ↦ ∑ i ∈ s, (daleckiiKreinCLM (fun x ↦ (Qp n).eval x) (γ t) V *
            (V : Matrix ι ι 𝕜)) i i) := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp [continuous_const]
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (hmul.matrix_elem a a).add ih
      exact hsum_cont Finset.univ
    exact hc2.continuousOn
  have hunif : TendstoUniformlyOn
      (fun (n : ℕ) (s : ℝ) ↦ RCLike.re (daleckiiKreinCLM (fun x ↦ (Qp n).eval x) (γ s) V *
        (V : Matrix ι ι 𝕜)).trace)
      (fun s : ℝ ↦ RCLike.re (traceSpectralHessianCLM Φ (γ s) V V))
      atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    set C : ℝ := (Fintype.card ι : ℝ) * (Fintype.card ι : ℝ) * ‖(V : Matrix ι ι 𝕜)‖ ^ 2
    have hC : 0 ≤ C := by positivity
    have hC1 : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hε hC1)
    refine Filter.eventually_atTop.2 ⟨N, fun n hn s hs ↦ ?_⟩
    let Mdiff : Matrix ι ι 𝕜 :=
      daleckiiKreinCLM (deriv Φ) (γ s) V - daleckiiKreinCLM (fun x ↦ (Qp n).eval x) (γ s) V
    have habs :
        |RCLike.re (daleckiiKreinCLM (fun x ↦ (Qp n).eval x) (γ s) V * (V : Matrix ι ι 𝕜)).trace -
          RCLike.re (traceSpectralHessianCLM Φ (γ s) V V)| =
        |RCLike.re (Mdiff * (V : Matrix ι ι 𝕜)).trace| := by
      rw [abs_sub_comm, traceSpectralHessianCLM_apply, ← map_sub, ← trace_sub, ← sub_mul]
    rw [dist_comm, dist_eq_norm, Real.norm_eq_abs, habs]
    have hnorm_le :
        ‖Mdiff‖ ≤ (1 / ((n : ℝ) + 1)) * (Fintype.card ι : ℝ) * ‖(V : Matrix ι ι 𝕜)‖ := by
      let hγ : (γ s : Matrix ι ι 𝕜).IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (γ s).2
      set U : Matrix ι ι 𝕜 := ↑hγ.eigenvectorUnitary
      have hU : U ∈ unitary (Matrix ι ι 𝕜) := hγ.eigenvectorUnitary.2
      have hMdiff_eq : Mdiff = U *
          ((dividedDiffMatrix (deriv Φ) (γ s : Matrix ι ι 𝕜) hγ -
            dividedDiffMatrix (fun x ↦ (Qp n).eval x) (γ s : Matrix ι ι 𝕜) hγ).map
            (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (V : Matrix ι ι 𝕜) * U)) * Uᴴ := by
        simp only [Mdiff, daleckiiKreinCLM_apply]
        have hU_eq : (↑(isHermitian_iff_isSelfAdjoint.mpr (γ s).2).eigenvectorUnitary :
            Matrix ι ι 𝕜) = U := rfl
        have hγ_eq : isHermitian_iff_isSelfAdjoint.mpr (γ s).2 = hγ := rfl
        rw [hU_eq, hγ_eq, ← sub_mul, ← mul_sub]
        congr 2
        ext i j
        simp [sub_mul]
      rw [hMdiff_eq,
        CStarRing.norm_mul_mem_unitary _
          (by simpa [star_eq_conjTranspose] using Unitary.star_mem hU),
        CStarRing.norm_mem_unitary_mul _ hU]
      have hUconj : ‖Uᴴ * (V : Matrix ι ι 𝕜) * U‖ = ‖(V : Matrix ι ι 𝕜)‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ hU,
          CStarRing.norm_mem_unitary_mul _
            (by simpa [star_eq_conjTranspose] using Unitary.star_mem hU)]
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      change ‖((dividedDiffMatrix (deriv Φ) (γ s : Matrix ι ι 𝕜) hγ -
          dividedDiffMatrix (fun x ↦ (Qp n).eval x) (γ s : Matrix ι ι 𝕜) hγ).map
          (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (V : Matrix ι ι 𝕜) * U)).toEuclideanLin y‖ ^ 2 ≤ _
      rw [EuclideanSpace.norm_sq_eq]
      have hQp_contDiff : ContDiff ℝ ⊤ (fun x : ℝ ↦ (Qp n).eval x) := by
        generalize Qp n = p
        induction p using Polynomial.induction_on' with
        | add p q hp hq =>
          simp only [Polynomial.eval_add]
          exact hp.add hq
        | monomial k a =>
          simp only [Polynomial.eval_monomial]
          exact contDiff_const.mul (contDiff_id.pow k)
      have hQp_deriv : ∀ x : ℝ, deriv (fun y : ℝ ↦ (Qp n).eval y) x =
          (Qp n).derivative.eval x := fun x ↦ (Qp n).hasDerivAt x |>.deriv
      have hrow : ∀ i : ι,
          ‖(((dividedDiffMatrix (deriv Φ) (γ s : Matrix ι ι 𝕜) hγ -
              dividedDiffMatrix (fun x ↦ (Qp n).eval x) (γ s : Matrix ι ι 𝕜) hγ).map
              (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (V : Matrix ι ι 𝕜) * U)).toEuclideanLin y).ofLp i‖ ^ 2 ≤
            (Fintype.card ι : ℝ) * ((1 / ((n : ℝ) + 1)) * ‖(V : Matrix ι ι 𝕜)‖) ^ 2 * ‖y‖ ^ 2 := by
        intro i
        have hdom : ∀ j : ι,
            ‖(dividedDiffMatrix (deriv Φ) (γ s : Matrix ι ι 𝕜) hγ -
              dividedDiffMatrix (fun x ↦ (Qp n).eval x) (γ s : Matrix ι ι 𝕜) hγ) i j‖ *
              ‖(Uᴴ * (V : Matrix ι ι 𝕜) * U) i j‖ ≤
            (1 / ((n : ℝ) + 1)) * ‖(V : Matrix ι ι 𝕜)‖ := by
          intro j
          have h1 : |dslope (deriv Φ) (hγ.eigenvalues i) (hγ.eigenvalues j) -
              dslope (fun x ↦ (Qp n).eval x) (hγ.eigenvalues i) (hγ.eigenvalues j)| ≤
              1 / ((n : ℝ) + 1) := by
            have hxi := heig_mem s hs i
            have hxj := heig_mem s hs j
            have hd1 : ContDiffOn ℝ 1 (deriv Φ) (Set.Ioi 0) :=
              hdiff.deriv_of_isOpen isOpen_Ioi (by norm_num)
            have hcont_f : ContinuousOn (fun t : ℝ ↦
                deriv (deriv Φ) ((1 - t) * hγ.eigenvalues i + t * hγ.eigenvalues j))
                (Set.Icc 0 1) :=
              hd2_cont.comp (by fun_prop) fun _ ht ↦ by
                simpa only [smul_eq_mul] using
                  convex_Icc a b hxi hxj (sub_nonneg.2 ht.2) ht.1 (by ring)
            have hcont_g : Continuous (fun t : ℝ ↦
                deriv (fun x : ℝ ↦ (Qp n).eval x)
                  ((1 - t) * hγ.eigenvalues i + t * hγ.eigenvalues j)) :=
              (hQp_contDiff.continuous_deriv (by simp)).comp (by fun_prop)
            rw [dslope_eq_integral_of_contDiffOn isOpen_Ioi (convex_Ioi 0) hd1
                (hIcc_sub hxi) (hIcc_sub hxj),
              dslope_eq_integral_of_contDiffOn isOpen_univ convex_univ
                (hQp_contDiff.of_le (by simp)).contDiffOn (Set.mem_univ _) (Set.mem_univ _),
              ← intervalIntegral.integral_sub (hcont_f.intervalIntegrable_of_Icc zero_le_one)
                (hcont_g.intervalIntegrable 0 1),
              ← Real.norm_eq_abs]
            exact (intervalIntegral.norm_integral_le_of_norm_le_const fun _ ht ↦ by
              rw [Set.uIoc_of_le zero_le_one] at ht
              rw [Real.norm_eq_abs, abs_sub_comm, hQp_deriv]
              exact hQp n _ (convex_Icc a b hxi hxj (sub_nonneg.2 ht.2) ht.1.le (by ring))
              ).trans_eq (by simp)
          have h2 : ‖(Uᴴ * (V : Matrix ι ι 𝕜) * U) i j‖ ≤ ‖(V : Matrix ι ι 𝕜)‖ :=
            hUconj ▸ norm_apply_le_l2_opNorm (Uᴴ * (V : Matrix ι ι 𝕜) * U) i j
          rw [Real.norm_eq_abs, Matrix.sub_apply, dividedDiffMatrix_apply, dividedDiffMatrix_apply]
          exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        calc ‖(((dividedDiffMatrix (deriv Φ) (γ s : Matrix ι ι 𝕜) hγ -
                dividedDiffMatrix (fun x ↦ (Qp n).eval x) (γ s : Matrix ι ι 𝕜) hγ).map
                (algebraMap ℝ 𝕜) ⊙ (Uᴴ * (V : Matrix ι ι 𝕜) * U)).toEuclideanLin y).ofLp i‖ ^ 2
            = ‖∑ j : ι, ((dividedDiffMatrix (deriv Φ) (γ s : Matrix ι ι 𝕜) hγ -
                dividedDiffMatrix (fun x ↦ (Qp n).eval x) (γ s : Matrix ι ι 𝕜) hγ) i j : 𝕜) *
                (Uᴴ * (V : Matrix ι ι 𝕜) * U) i j * y.ofLp j‖ ^ 2 := by
              simp [toLpLin_apply, mulVec, dotProduct]
          _ ≤ (∑ j : ι, ((1 / ((n : ℝ) + 1)) * ‖(V : Matrix ι ι 𝕜)‖) * ‖y.ofLp j‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
                (Finset.sum_le_sum fun j _ ↦ by
                  simp only [norm_mul, RCLike.norm_ofReal, ← Real.norm_eq_abs]
                  exact mul_le_mul_of_nonneg_right (hdom j) (norm_nonneg _))) 2
          _ ≤ (∑ _j : ι, ((1 / ((n : ℝ) + 1)) * ‖(V : Matrix ι ι 𝕜)‖) ^ 2) *
                ∑ j : ι, ‖y.ofLp j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq ..
          _ = _ := by simp [EuclideanSpace.norm_sq_eq]
      exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by simp; ring)
    have htr_le : |RCLike.re (Mdiff * (V : Matrix ι ι 𝕜)).trace| ≤ (1 / ((n : ℝ) + 1)) * C := by
      have h1 : |RCLike.re (Mdiff * (V : Matrix ι ι 𝕜)).trace| ≤
          ‖(Mdiff * (V : Matrix ι ι 𝕜)).trace‖ := RCLike.abs_re_le_norm _
      have h2 : ‖(Mdiff * (V : Matrix ι ι 𝕜)).trace‖ ≤
          (Fintype.card ι : ℝ) * ‖Mdiff * (V : Matrix ι ι 𝕜)‖ :=
        norm_trace_le_card_mul_l2_opNorm _
      have h3 : ‖Mdiff * (V : Matrix ι ι 𝕜)‖ ≤ ‖Mdiff‖ * ‖(V : Matrix ι ι 𝕜)‖ :=
        norm_mul_le Mdiff (V : Matrix ι ι 𝕜)
      calc |RCLike.re (Mdiff * (V : Matrix ι ι 𝕜)).trace|
          ≤ (Fintype.card ι : ℝ) * (‖Mdiff‖ * ‖(V : Matrix ι ι 𝕜)‖) :=
            h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
        _ ≤ (Fintype.card ι : ℝ) *
              (((1 / ((n : ℝ) + 1)) * (Fintype.card ι : ℝ) * ‖(V : Matrix ι ι 𝕜)‖) *
                ‖(V : Matrix ι ι 𝕜)‖) := by
            gcongr
        _ = (1 / ((n : ℝ) + 1)) * C := by dsimp [C]; ring
    have h1n : (1 : ℝ) / ((n : ℝ) + 1) < ε / (C + 1) :=
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
    calc |RCLike.re (Mdiff * (V : Matrix ι ι 𝕜)).trace|
        ≤ (1 / ((n : ℝ) + 1)) * C := htr_le
      _ ≤ (1 / ((n : ℝ) + 1)) * (C + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_right h1n hC1
      _ = ε := div_mul_cancel₀ ε hC1.ne'
  exact hunif.continuousOn (Filter.Eventually.of_forall hcont_seq).frequently

private lemma re_trace_cfc_sub_sub_daleckiiKreinCLM_eq_integral {Φ : ℝ → ℝ}
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {Q P : selfAdjoint (Matrix ι ι 𝕜)} (hQ : (Q : Matrix ι ι 𝕜).PosDef)
    (hP : (P : Matrix ι ι 𝕜).PosDef) :
    RCLike.re (cfc Φ (P : Matrix ι ι 𝕜) - cfc Φ (Q : Matrix ι ι 𝕜) -
        daleckiiKreinCLM Φ Q (P - Q)).trace =
      ∫ s in (0 : ℝ)..1,
        (1 - s) * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • Q + s • P) (P - Q) (P - Q)) := by
  set V : selfAdjoint (Matrix ι ι 𝕜) := P - Q
  have hseg_eq : ∀ s : ℝ, (1 - s) • Q + s • P = Q + s • V := fun s ↦ by dsimp [V]; module
  simp_rw [hseg_eq]
  have hseg_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ((Q + s • V : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜).PosDef := fun s hs ↦ by
    rw [← hseg_eq s]; exact hQ.one_sub_smul_add_smul hP hs
  let φ : ℝ → ℝ := fun s ↦
    RCLike.re (cfc Φ ((Q + s • V : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜)).trace
  let ψ : ℝ → ℝ := fun s ↦ RCLike.re (daleckiiKreinCLM Φ (Q + s • V) V).trace
  let H : ℝ → ℝ := fun s ↦ RCLike.re (traceSpectralHessianCLM Φ (Q + s • V) V V)
  let g : ℝ → ℝ := fun s ↦ (1 - s) * ψ s + φ s
  have hg_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g ((1 - s) * H s) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hs_pos : ((Q + s • V : selfAdjoint (Matrix ι ι 𝕜)) : Matrix ι ι 𝕜).PosDef :=
      hseg_pos s hs
    have hshift : ∀ t : ℝ, Q + (s + t) • V = (Q + s • V) + t • V := fun t ↦ by module
    have hφ : HasDerivAt φ (ψ s) s := by
      have hd := hasDerivAt_re_traceSpectralFun hdiff hs_pos V
      have hcomp := hd.comp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
      convert hcomp using 1
      · ext t; simp only [φ, Function.comp_apply, id_eq]; rw [← hshift (t - s), add_sub_cancel]
      · simp [ψ]
    have hψ : HasDerivAt ψ (H s) s := by
      have hd := hasDerivAt_re_trace_daleckiiKreinCLM hdiff hs_pos V
      have hcomp := hd.comp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
      convert hcomp using 1
      · ext t; simp only [ψ, Function.comp_apply, id_eq]; rw [← hshift (t - s), add_sub_cancel]
      · simp [H]
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) s :=
      (hasDerivAt_id s).const_sub (1 : ℝ)
    have htot : HasDerivAt g (((-1 : ℝ) * ψ s + (1 - s) * H s) + ψ s) s :=
      (hlin.mul hψ).add hφ
    convert htot using 1; ring
  have hH_cont : ContinuousOn H (Set.Icc 0 1) := by
    have hc := continuousOn_re_traceSpectralHessianCLM_segment hdiff hQ hP V
    convert hc using 1; ext s; simp only [H, hseg_eq s]
  have hint : IntervalIntegrable (fun s ↦ (1 - s) * H s) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop) hH_cont).intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint]
  have hg1 : g 1 = RCLike.re (cfc Φ (P : Matrix ι ι 𝕜)).trace := by simp [g, φ, V]
  have hg0 : g 0 = RCLike.re (daleckiiKreinCLM Φ Q V).trace +
      RCLike.re (cfc Φ (Q : Matrix ι ι 𝕜)).trace := by
    have h0V : (Q : Matrix ι ι 𝕜) + (0 : ℝ) • (V : Matrix ι ι 𝕜) = Q := by simp
    have hQ0 : Q + (0 : ℝ) • V = Q := by simp
    dsimp [g, φ, ψ]; rw [hQ0, h0V, sub_zero, one_mul, add_comm]
  rw [hg1, hg0, trace_sub, trace_sub, map_sub, map_sub]; ring

/-- Integral Hessian remainder formula for `d * matrixPhiDefect Φ t X Y` on `PosDef` pairs. -/
lemma matrixPhiDefect_eq_integral_hessian {Φ : ℝ → ℝ}
    (hdiff : ContDiffOn ℝ 2 Φ (Set.Ioi 0)) {d : ℕ} [NeZero d]
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosDef) (hY : Y.PosDef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (d : ℝ) * matrixPhiDefect Φ t X Y =
      ∫ s in (0 : ℝ)..1, (1 - s) * t * (1 - t) *
        ((1 - t) * RCLike.re (traceSpectralHessianCLM Φ
          ((1 - s) • (t • ⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩ +
            (1 - t) • ⟨Y, isHermitian_iff_isSelfAdjoint.mp hY.isHermitian⟩) +
            s • ⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩)
          (⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩ -
            ⟨Y, isHermitian_iff_isSelfAdjoint.mp hY.isHermitian⟩)
          (⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩ -
            ⟨Y, isHermitian_iff_isSelfAdjoint.mp hY.isHermitian⟩)) +
        t * RCLike.re (traceSpectralHessianCLM Φ
          ((1 - s) • (t • ⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩ +
            (1 - t) • ⟨Y, isHermitian_iff_isSelfAdjoint.mp hY.isHermitian⟩) +
            s • ⟨Y, isHermitian_iff_isSelfAdjoint.mp hY.isHermitian⟩)
          (⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩ -
            ⟨Y, isHermitian_iff_isSelfAdjoint.mp hY.isHermitian⟩)
          (⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩ -
            ⟨Y, isHermitian_iff_isSelfAdjoint.mp hY.isHermitian⟩))) := by
  set X_sa : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
    ⟨X, isHermitian_iff_isSelfAdjoint.mp hX.isHermitian⟩
  set Y_sa : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) :=
    ⟨Y, isHermitian_iff_isSelfAdjoint.mp hY.isHermitian⟩
  set M_sa : selfAdjoint (Matrix (Fin d) (Fin d) ℂ) := t • X_sa + (1 - t) • Y_sa
  have hM : (M_sa : Matrix (Fin d) (Fin d) ℂ).PosDef := by
    have hcomb : (M_sa : Matrix (Fin d) (Fin d) ℂ) = (1 - (1 - t)) • X + (1 - t) • Y := by
      simp [M_sa, X_sa, Y_sa]
    rw [hcomb]
    exact hX.one_sub_smul_add_smul hY ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
  have hI1 := re_trace_cfc_sub_sub_daleckiiKreinCLM_eq_integral hdiff hM
    (show (X_sa : Matrix (Fin d) (Fin d) ℂ).PosDef from hX)
  have hI2 := re_trace_cfc_sub_sub_daleckiiKreinCLM_eq_integral hdiff hM
    (show (Y_sa : Matrix (Fin d) (Fin d) ℂ).PosDef from hY)
  have hXM : X_sa - M_sa = (1 - t) • (X_sa - Y_sa) := by dsimp [M_sa]; module
  have hYM : Y_sa - M_sa = (-t) • (X_sa - Y_sa) := by dsimp [M_sa]; module
  have hbilin : ∀ (A V : selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) (c : ℝ),
      RCLike.re (traceSpectralHessianCLM Φ A (c • V) (c • V)) =
      c ^ 2 * RCLike.re (traceSpectralHessianCLM Φ A V V) := fun A V c ↦ by
    simp only [map_smul, smul_apply, RCLike.smul_re]; ring
  have hI1' :
      t * RCLike.re (cfc Φ X - cfc Φ (M_sa : Matrix (Fin d) (Fin d) ℂ) -
        daleckiiKreinCLM Φ M_sa (X_sa - M_sa)).trace =
      ∫ s in (0 : ℝ)..1,
        (1 - s) * t * (1 - t) ^ 2 *
          RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M_sa + s • X_sa)
            (X_sa - Y_sa) (X_sa - Y_sa)) := by
    rw [hI1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [hXM, hbilin]; ring
  have hI2' :
      (1 - t) * RCLike.re (cfc Φ Y - cfc Φ (M_sa : Matrix (Fin d) (Fin d) ℂ) -
        daleckiiKreinCLM Φ M_sa (Y_sa - M_sa)).trace =
      ∫ s in (0 : ℝ)..1,
        (1 - s) * (1 - t) * t ^ 2 *
          RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M_sa + s • Y_sa)
            (X_sa - Y_sa) (X_sa - Y_sa)) := by
    rw [hI2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; rw [hYM, hbilin]; ring
  have hint1 : IntervalIntegrable (fun s : ℝ ↦
      (1 - s) * t * (1 - t) ^ 2 *
        RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M_sa + s • X_sa)
          (X_sa - Y_sa) (X_sa - Y_sa))) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop)
      (continuousOn_re_traceSpectralHessianCLM_segment hdiff hM hX _)).intervalIntegrable_of_Icc
      zero_le_one
  have hint2 : IntervalIntegrable (fun s : ℝ ↦
      (1 - s) * (1 - t) * t ^ 2 *
        RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M_sa + s • Y_sa)
          (X_sa - Y_sa) (X_sa - Y_sa))) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop)
      (continuousOn_re_traceSpectralHessianCLM_segment hdiff hM hY _)).intervalIntegrable_of_Icc
      zero_le_one
  have hsum_int :
      t * RCLike.re (cfc Φ X - cfc Φ (M_sa : Matrix (Fin d) (Fin d) ℂ) -
          daleckiiKreinCLM Φ M_sa (X_sa - M_sa)).trace +
        (1 - t) * RCLike.re (cfc Φ Y - cfc Φ (M_sa : Matrix (Fin d) (Fin d) ℂ) -
          daleckiiKreinCLM Φ M_sa (Y_sa - M_sa)).trace =
      ∫ s in (0 : ℝ)..1, (1 - s) * t * (1 - t) *
        ((1 - t) * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M_sa + s • X_sa)
            (X_sa - Y_sa) (X_sa - Y_sa)) +
          t * RCLike.re (traceSpectralHessianCLM Φ ((1 - s) • M_sa + s • Y_sa)
            (X_sa - Y_sa) (X_sa - Y_sa))) := by
    rw [hI1', hI2', ← intervalIntegral.integral_add hint1 hint2]
    exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [← hsum_int]
  have hd_cancel :
      t • daleckiiKreinCLM Φ M_sa (X_sa - M_sa) +
        (1 - t) • daleckiiKreinCLM Φ M_sa (Y_sa - M_sa) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add]
    have h0 : t • (X_sa - M_sa) + (1 - t) • (Y_sa - M_sa) = 0 := by dsimp [M_sa]; module
    rw [h0, map_zero]
  have hd_pos : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [matrixPhiDefect_def, normTrace_def, Fintype.card_fin, mul_div_cancel₀ _ hd_pos]
  have hM_coe : (M_sa : Matrix (Fin d) (Fin d) ℂ) = t • X + (1 - t) • Y := rfl
  rw [hM_coe]
  have htr_eq :
      t * RCLike.re (cfc Φ X - cfc Φ (t • X + (1 - t) • Y) -
          daleckiiKreinCLM Φ M_sa (X_sa - M_sa)).trace +
        (1 - t) * RCLike.re (cfc Φ Y - cfc Φ (t • X + (1 - t) • Y) -
          daleckiiKreinCLM Φ M_sa (Y_sa - M_sa)).trace =
      RCLike.re (t • cfc Φ X + (1 - t) • cfc Φ Y - cfc Φ (t • X + (1 - t) • Y)).trace := by
    have hcomb_tr :
        t • (cfc Φ X - cfc Φ (t • X + (1 - t) • Y) - daleckiiKreinCLM Φ M_sa (X_sa - M_sa)) +
          (1 - t) • (cfc Φ Y - cfc Φ (t • X + (1 - t) • Y) -
            daleckiiKreinCLM Φ M_sa (Y_sa - M_sa)) =
        t • cfc Φ X + (1 - t) • cfc Φ Y - cfc Φ (t • X + (1 - t) • Y) := by
      calc t • (cfc Φ X - cfc Φ (t • X + (1 - t) • Y) - daleckiiKreinCLM Φ M_sa (X_sa - M_sa)) +
            (1 - t) • (cfc Φ Y - cfc Φ (t • X + (1 - t) • Y) -
              daleckiiKreinCLM Φ M_sa (Y_sa - M_sa))
          = (t • cfc Φ X + (1 - t) • cfc Φ Y) - (t + (1 - t)) • cfc Φ (t • X + (1 - t) • Y) -
              (t • daleckiiKreinCLM Φ M_sa (X_sa - M_sa) +
                (1 - t) • daleckiiKreinCLM Φ M_sa (Y_sa - M_sa)) := by module
        _ = t • cfc Φ X + (1 - t) • cfc Φ Y - cfc Φ (t • X + (1 - t) • Y) := by
            rw [hd_cancel, sub_zero, add_sub_cancel, one_smul]
    have hre := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ RCLike.re M.trace) hcomb_tr
    simpa only [trace_add, trace_smul, map_add, RCLike.smul_re, smul_eq_mul] using hre
  exact htr_eq.symm

private lemma tendsto_re_trace_cfc_add_smul_one {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ RCLike.re (cfc Φ (A + ε • (1 : Matrix ι ι 𝕜))).trace)
      (𝓝[>] 0) (𝓝 (RCLike.re (cfc Φ A).trace)) := by
  have hspec_eq : ∀ ε : ℝ, 0 < ε →
      RCLike.re (cfc Φ (A + ε • (1 : Matrix ι ι 𝕜))).trace =
      ∑ i : ι, Φ (hA.isHermitian.eigenvalues i + ε) := by
    intro ε hε
    have h1 : A + ε • (1 : Matrix ι ι 𝕜) = cfc (fun x : ℝ ↦ x + ε) A := by
      rw [cfc_add_const (R := ℝ) ε (fun x : ℝ ↦ x) A continuous_id.continuousOn
        hA.isHermitian.isSelfAdjoint, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
        Algebra.algebraMap_eq_smul_one]
    have hcont_comp : ContinuousOn Φ ((fun x : ℝ ↦ x + ε) '' spectrum ℝ A) := by
      refine hcont.mono ?_
      rintro y ⟨x, hx, rfl⟩
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      change (0 : ℝ) ≤ hA.isHermitian.eigenvalues i + ε
      linarith [hA.eigenvalues_nonneg i]
    rw [h1, ← cfc_comp Φ (fun x : ℝ ↦ x + ε) A (hg := hcont_comp)
      (hf := (continuous_id.add continuous_const).continuousOn)
      (ha := hA.isHermitian.isSelfAdjoint), hA.isHermitian.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re, Function.comp_apply]
  have hterm : ∀ i : ι,
      Tendsto (fun ε : ℝ ↦ Φ (hA.isHermitian.eigenvalues i + ε))
        (𝓝[>] 0) (𝓝 (Φ (hA.isHermitian.eigenvalues i))) := by
    intro i
    have hmem : hA.isHermitian.eigenvalues i ∈ Set.Ici (0 : ℝ) := hA.eigenvalues_nonneg i
    have htend : Tendsto (fun ε : ℝ ↦ hA.isHermitian.eigenvalues i + ε)
        (𝓝[>] 0) (𝓝[Set.Ici 0] (hA.isHermitian.eigenvalues i)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (continuous_const_add (hA.isHermitian.eigenvalues i)).tendsto (0 : ℝ)),
        ?_⟩
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Set.mem_Ici]; linarith [hA.eigenvalues_nonneg i]
    exact (hcont _ hmem).tendsto.comp htend
  have hsum_lim : ∀ s : Finset ι,
      Tendsto (fun ε : ℝ ↦ ∑ i ∈ s, Φ (hA.isHermitian.eigenvalues i + ε))
        (𝓝[>] 0) (𝓝 (∑ i ∈ s, Φ (hA.isHermitian.eigenvalues i))) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
  have hlim_univ := hsum_lim Finset.univ
  rw [hA.isHermitian.trace_cfc, map_sum]
  simp only [RCLike.ofReal_re]
  exact hlim_univ.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
    (hspec_eq ε hε).symm)

/-- Right-continuity of `matrixPhiDefect Φ t (X + ε • 1) (Y + ε • 1)` as `ε → 0⁺` for PSD `X, Y`. -/
lemma tendsto_matrixPhiDefect_add_smul_one {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ici 0)) {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦ matrixPhiDefect Φ t (X + ε • 1) (Y + ε • 1))
      (𝓝[>] 0) (𝓝 (matrixPhiDefect Φ t X Y)) := by
  have hcomb : ∀ ε : ℝ,
      t • (X + ε • (1 : Matrix (Fin d) (Fin d) ℂ)) +
        (1 - t) • (Y + ε • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (t • X + (1 - t) • Y) + ε • (1 : Matrix (Fin d) (Fin d) ℂ) := fun ε ↦ by module
  have hlim1 := tendsto_re_trace_cfc_add_smul_one hcont hX
  have hlim2 := tendsto_re_trace_cfc_add_smul_one hcont hY
  have hlim3 := tendsto_re_trace_cfc_add_smul_one hcont
    ((hX.smul ht.1).add (hY.smul (sub_nonneg.2 ht.2)))
  have heq : (fun ε : ℝ ↦ matrixPhiDefect Φ t (X + ε • 1) (Y + ε • 1)) =
      fun ε : ℝ ↦ (t * RCLike.re (cfc Φ (X + ε • 1)).trace +
        (1 - t) * RCLike.re (cfc Φ (Y + ε • 1)).trace -
        RCLike.re (cfc Φ ((t • X + (1 - t) • Y) + ε • 1)).trace) / d := by
    ext ε
    rw [matrixPhiDefect_def, hcomb ε, normTrace_def, Fintype.card_fin]
    simp only [trace_sub, trace_add, trace_smul, map_sub, map_add, RCLike.smul_re]
  rw [heq]
  simp only [matrixPhiDefect_def, normTrace_def, Fintype.card_fin, trace_sub, trace_add,
    trace_smul, map_sub, map_add, RCLike.smul_re]
  exact (((hlim1.const_mul t).add (hlim2.const_mul (1 - t))).sub hlim3).div_const d

end SpectralDetail

end PaperLib.InformationTheory
