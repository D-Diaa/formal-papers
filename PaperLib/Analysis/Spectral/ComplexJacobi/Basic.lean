module

public import PaperLib.Analysis.Spectral.JacobiOperator.Basic
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Normed.Lp.Diagonal.Positive

/-!
# Complex-Hopping Whole-Line Jacobi Operators, Resolvent Distance, and Dirichlet Truncations

Foundations for bounded self-adjoint complex-hopping whole-line Jacobi operators on
$\ell^2(\mathbb{Z}; \mathbb{C})$, general self-adjoint resolvent-distance and Weyl spectral
characterizations, finite-volume Hermitian Dirichlet truncations, characteristic polynomials and
eigenvalue factorization, and finite-support cutoff spillover estimates:

- Complex-hopping whole-line Jacobi operators (`complexFormalDiff`, `ofRealLpInfty`,
  `complexJacobiOp`): formal difference expression
  $(J_{a,b}\psi)_n = \overline{a_{n-1}}\psi_{n-1} + a_n\psi_{n+1} + b_n\psi_n$ for
  $a \in \ell^\infty(\mathbb{Z}; \mathbb{C})$ and $b \in \ell^\infty(\mathbb{Z}; \mathbb{R})$,
  self-adjointness (`isSelfAdjoint_complexJacobiOp`), sharp operator-norm bounds
  (`max_norm_le_norm_complexJacobiOp`, `norm_complexJacobiOp_le`), nonempty compact real and
  complex spectra (`spectrum_real_complexJacobiOp_nonempty`,
  `isCompact_spectrum_real_complexJacobiOp`, `isCompact_spectrum_complexJacobiOp`,
  `spectrum_complex_complexJacobiOp_nonempty`, `spectrum_real_complexJacobiOp_subset_Icc`,
  `spectrum_complex_complexJacobiOp_eq_image_real`), and agreement with
  `JacobiOperator.jacobiOperator` for real hopping (`complexJacobiOp_ofReal`,
  `complexJacobiOp_eq_jacobiOperator`).
- General self-adjoint resolvent-distance and Weyl characterization
  (`isUnit_sub_smul_iff_notMem_spectrum`, `norm_ringInverse_sub_smul_eq_inv_infDist`,
  `mem_spectrum_iff_weyl`): characterization of resolvent membership, exact norm formula
  $\|(T - E I)^{-1}\| = \mathrm{dist}(E, \sigma(T))^{-1}$ via the complex isometric continuous
  functional calculus, and Weyl's approximate-eigenvector criterion.
- Finite-volume Dirichlet truncations and cutoff spillover (`complexDirichletMatrix`,
  `isHermitian_complexDirichletMatrix`, `complexDirichletMatrix_mulVec`, `complexDirichletPoly`,
  `complexDirichletPoly_succ_succ`, `norm_complexDirichletPoly_eq_prod_eigenvalues`,
  `exists_eigenvalue_dist_lt_of_norm_poly_lt`, `cutoffVec`, `norm_cutoffVec`, `norm_cutoffVec_sq`,
  `norm_sq_complexJacobiOp_sub_smul_cutoffVec_eq`, `norm_sq_complexJacobiOp_sub_smul_cutoffVec_le`):
  Hermitian tridiagonal truncations on $[j, j + N)$, characteristic polynomials with three-term
  recurrence and eigenvalue factorization, eigenvalue proximity from small polynomial modulus, and
  exact two-endpoint boundary spillover identity and bound for cutoff eigenvectors.
- Non-vacuity and sharpness witnesses (`imaginaryHopping`,
  `isSelfAdjoint_complexJacobiOp_imaginary`, `zero_mem_spectrum_complexJacobiOp_imaginary`,
  `three_notMem_spectrum_complexJacobiOp_imaginary`, `complexJacobiOp_zero_zero`,
  `complexDirichletPoly_zero_zero`, `norm_sq_cutoffVec_imaginary_eq_two`): explicit non-real
  hopping, zero-operator degeneracy, and boundary-spillover attainment witnesses.

## Main declarations

- `ComplexJacobi.complexFormalDiff`, `ComplexJacobi.ofRealLpInfty`,
  `ComplexJacobi.complexJacobiOp`, `ComplexJacobi.isSelfAdjoint_complexJacobiOp`,
  `ComplexJacobi.max_norm_le_norm_complexJacobiOp`, `ComplexJacobi.norm_complexJacobiOp_le`,
  `ComplexJacobi.spectrum_real_complexJacobiOp_nonempty`,
  `ComplexJacobi.isCompact_spectrum_real_complexJacobiOp`,
  `ComplexJacobi.isCompact_spectrum_complexJacobiOp`,
  `ComplexJacobi.spectrum_complex_complexJacobiOp_nonempty`,
  `ComplexJacobi.spectrum_real_complexJacobiOp_subset_Icc`,
  `ComplexJacobi.spectrum_complex_complexJacobiOp_eq_image_real`,
  `ComplexJacobi.complexJacobiOp_ofReal`, `ComplexJacobi.complexJacobiOp_eq_jacobiOperator`:
  whole-line complex-hopping Jacobi operators and spectral bounds.
- `ComplexJacobi.isUnit_sub_smul_iff_notMem_spectrum`,
  `ComplexJacobi.norm_ringInverse_sub_smul_eq_inv_infDist`, `ComplexJacobi.mem_spectrum_iff_weyl`:
  abstract self-adjoint resolvent distance and Weyl criterion.
- `ComplexJacobi.complexDirichletMatrix`, `ComplexJacobi.isHermitian_complexDirichletMatrix`,
  `ComplexJacobi.complexDirichletMatrix_mulVec`, `ComplexJacobi.complexDirichletPoly`,
  `ComplexJacobi.complexDirichletPoly_succ_succ`,
  `ComplexJacobi.norm_complexDirichletPoly_eq_prod_eigenvalues`,
  `ComplexJacobi.exists_eigenvalue_dist_lt_of_norm_poly_lt`, `ComplexJacobi.cutoffVec`,
  `ComplexJacobi.norm_cutoffVec`, `ComplexJacobi.norm_cutoffVec_sq`,
  `ComplexJacobi.norm_sq_complexJacobiOp_sub_smul_cutoffVec_eq`,
  `ComplexJacobi.norm_sq_complexJacobiOp_sub_smul_cutoffVec_le`: finite Dirichlet truncations and
  cutoff spillover estimates.
- `ComplexJacobi.imaginaryHopping`, `ComplexJacobi.isSelfAdjoint_complexJacobiOp_imaginary`,
  `ComplexJacobi.zero_mem_spectrum_complexJacobiOp_imaginary`,
  `ComplexJacobi.three_notMem_spectrum_complexJacobiOp_imaginary`,
  `ComplexJacobi.norm_ringInverse_sub_three_imaginary_bounds`,
  `ComplexJacobi.complexJacobiOp_zero_zero`, `ComplexJacobi.complexDirichletPoly_zero_zero`,
  `ComplexJacobi.norm_sq_cutoffVec_imaginary_eq_two`: non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

open Filter
open scoped ENNReal InnerProductSpace Matrix Topology

namespace ComplexJacobi

/-! ### Complex-Hopping Whole-Line Jacobi Operators -/

/-- The formal complex-hopping Jacobi difference expression
$(\tau_{a,b} u)_n = \overline{a_{n-1}} u_{n-1} + a_n u_{n+1} + b_n u_n$ on
$\mathbb{C}^{\mathbb{Z}}$. -/
def complexFormalDiff (a : ℤ → ℂ) (b : ℤ → ℝ) (u : ℤ → ℂ) : ℤ → ℂ :=
  fun n ↦ star (a (n - 1)) * u (n - 1) + a n * u (n + 1) + (b n : ℂ) * u n

/-- Definitional equality for `complexFormalDiff`. -/
lemma complexFormalDiff_def (a : ℤ → ℂ) (b : ℤ → ℝ) (u : ℤ → ℂ) : complexFormalDiff a b u =
      fun n ↦ star (a (n - 1)) * u (n - 1) + a n * u (n + 1) + (b n : ℂ) * u n := by rfl

/-- Coordinate evaluation of the formal complex Jacobi difference expression
`complexFormalDiff a b u n`. -/
@[simp, grind =] lemma complexFormalDiff_apply (a : ℤ → ℂ) (b : ℤ → ℝ) (u : ℤ → ℂ) (n : ℤ) :
    complexFormalDiff a b u n =
      star (a (n - 1)) * u (n - 1) + a n * u (n + 1) + (b n : ℂ) * u n := by rfl

/-- Embedding of a real bounded sequence $c \in \ell^\infty(\mathbb{Z}; \mathbb{R})$ into
$\ell^\infty(\mathbb{Z}; \mathbb{C})$. -/
def ofRealLpInfty (c : lp (fun _ : ℤ ↦ ℝ) ⊤) : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
  ⟨fun n ↦ (c n : ℂ), memℓp_infty ⟨‖c‖, by
    rintro _ ⟨n, rfl⟩; simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero c n⟩⟩

/-- Definitional equality for `ofRealLpInfty`. -/
lemma ofRealLpInfty_def (c : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    (ofRealLpInfty c : ℤ → ℂ) = fun n ↦ (c n : ℂ) := by rfl

/-- Coordinate evaluation of `ofRealLpInfty c`. -/
@[simp, grind =] lemma ofRealLpInfty_apply (c : lp (fun _ : ℤ ↦ ℝ) ⊤) (n : ℤ) :
    ofRealLpInfty c n = (c n : ℂ) := by rfl

/-- The $\ell^\infty$ norm is preserved under `ofRealLpInfty`. -/
@[simp] lemma norm_ofRealLpInfty (c : lp (fun _ : ℤ ↦ ℝ) ⊤) : ‖ofRealLpInfty c‖ = ‖c‖ :=
  le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg c) fun n ↦ by
      simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero c n)
    (lp.norm_le_of_forall_le (norm_nonneg _) fun n ↦ by
      simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (ofRealLpInfty c) n)

private lemma adjoint_diagonalCLM (d : lp (fun _ : ℤ ↦ ℂ) ⊤) :
    ContinuousLinearMap.adjoint (lp.diagonalCLM (p := 2) d) =
      lp.diagonalCLM (p := 2) (star d) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp only [lp.inner_eq_tsum, lp.diagonalCLM_apply, lp.star_apply, RCLike.inner_apply']
  refine tsum_congr fun n ↦ ?_
  change star (star (d n) * x n) * y n = star (x n) * (d n * y n)
  rw [star_mul, star_star]; ring

/-- The bounded whole-line complex-hopping Jacobi operator
$J_{a,b} \in \mathcal{B}(\ell^2(\mathbb{Z}; \mathbb{C}))$ associated with bounded hopping
$a \in \ell^\infty(\mathbb{Z}; \mathbb{C})$ and bounded real potential
$b \in \ell^\infty(\mathbb{Z}; \mathbb{R})$. -/
def complexJacobiOp (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap ∘L
      lp.diagonalCLM (p := 2) (star a) +
    lp.diagonalCLM (p := 2) a ∘L
      JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap +
    lp.diagonalCLM (p := 2) (ofRealLpInfty b)

/-- Coordinate evaluation of the complex-hopping whole-line Jacobi operator
`complexJacobiOp a b ψ n`. -/
@[simp, grind =] lemma complexJacobiOp_apply (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) : complexJacobiOp a b ψ n =
      star (a (n - 1)) * ψ (n - 1) + a n * ψ (n + 1) + (b n : ℂ) * ψ n := by
  simp [complexJacobiOp]

/-- Agreement of `complexJacobiOp a b ψ` with the formal difference expression
`complexFormalDiff a b ψ`. -/
lemma complexJacobiOp_def (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤)
    (ψ : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ) :
    complexJacobiOp a b ψ n = complexFormalDiff a b ψ n := complexJacobiOp_apply a b ψ n

/-- Every complex-hopping whole-line Jacobi operator `complexJacobiOp a b` is self-adjoint on
$\ell^2(\mathbb{Z}; \mathbb{C})$. -/
theorem isSelfAdjoint_complexJacobiOp (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    IsSelfAdjoint (complexJacobiOp a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  have hb : ContinuousLinearMap.adjoint (lp.diagonalCLM (p := 2) (ofRealLpInfty b)) =
      lp.diagonalCLM (p := 2) (ofRealLpInfty b) :=
    (lp.isSelfAdjoint_diagonalCLM_iff _).2 fun _ ↦ by simp
  have hSinv : ContinuousLinearMap.adjoint
      JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap =
      JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap := by
    rw [← JacobiOperator.adjoint_bilateralShift, ContinuousLinearMap.adjoint_adjoint]
  simp only [complexJacobiOp, map_add, ContinuousLinearMap.adjoint_comp, adjoint_diagonalCLM,
    star_star, JacobiOperator.adjoint_bilateralShift, hSinv, hb]
  abel

/-- Sharp lower bound $\max\{\|a\|_\infty, \|b\|_\infty\} \le \|J_{a,b}\|$ on the operator norm
of `complexJacobiOp a b`. -/
theorem max_norm_le_norm_complexJacobiOp (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) : max ‖a‖ ‖b‖ ≤ ‖complexJacobiOp a b‖ := by
  have hp2 : (0 : ℝ≥0∞) < 2 := by norm_num
  refine max_le (lp.norm_le_of_forall_le (norm_nonneg _) fun k ↦ ?_)
    (lp.norm_le_of_forall_le (norm_nonneg _) fun k ↦ ?_)
  · let δk : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 k 1
    have hnormδ : ‖δk‖ = 1 := by simp [δk, lp.norm_single hp2]
    have heval : complexJacobiOp a b δk (k + 1) = star (a k) := by
      have h1 : k + 1 + 1 ≠ k := by omega
      have h2 : k + 1 ≠ k := by omega
      have h3 : k + 1 - 1 = k := by omega
      rw [complexJacobiOp_apply, h3, lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 k 1 h1,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 k 1 h2]
      simp [δk]
    calc ‖a k‖ = ‖star (a k)‖ := (norm_star _).symm
      _ = ‖complexJacobiOp a b δk (k + 1)‖ := by rw [heval]
      _ ≤ ‖complexJacobiOp a b δk‖ := lp.norm_apply_le_norm hp2.ne' _ (k + 1)
      _ ≤ ‖complexJacobiOp a b‖ * ‖δk‖ := (complexJacobiOp a b).le_opNorm δk
      _ = ‖complexJacobiOp a b‖ := by rw [hnormδ, mul_one]
  · let δk : lp (fun _ : ℤ ↦ ℂ) 2 := lp.single 2 k 1
    have hnormδ : ‖δk‖ = 1 := by simp [δk, lp.norm_single hp2]
    have heval : complexJacobiOp a b δk k = (b k : ℂ) := by
      have h1 : k + 1 ≠ k := by omega
      have h2 : k - 1 ≠ k := by omega
      rw [complexJacobiOp_apply, lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 k 1 h1,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℂ) 2 k 1 h2]
      simp [δk]
    calc ‖b k‖ = ‖complexJacobiOp a b δk k‖ := by rw [heval, Complex.norm_real]
      _ ≤ ‖complexJacobiOp a b δk‖ := lp.norm_apply_le_norm hp2.ne' _ k
      _ ≤ ‖complexJacobiOp a b‖ * ‖δk‖ := (complexJacobiOp a b).le_opNorm δk
      _ = ‖complexJacobiOp a b‖ := by rw [hnormδ, mul_one]

/-- Sharp upper bound $\|J_{a,b}\| \le \|b\|_\infty + 2\|a\|_\infty$ on the operator norm of
`complexJacobiOp a b`. -/
theorem norm_complexJacobiOp_le (a : lp (fun _ : ℤ ↦ ℂ) ⊤) (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    ‖complexJacobiOp a b‖ ≤ ‖b‖ + 2 * ‖a‖ := by
  let Ma := lp.diagonalCLM (p := 2) a
  let Msa := lp.diagonalCLM (p := 2) (star a)
  let Mb := lp.diagonalCLM (p := 2) (ofRealLpInfty b)
  let S := JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap
  let Sinv := JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap
  have hMa : ‖Ma‖ = ‖a‖ := by simp [Ma]
  have hMsa : ‖Msa‖ = ‖a‖ := by simp [Msa]
  have hMb : ‖Mb‖ = ‖b‖ := by simp [Mb]
  have hS : ‖S‖ ≤ 1 := JacobiOperator.bilateralShift.toLinearIsometry.norm_toContinuousLinearMap_le
  have hSinv : ‖Sinv‖ ≤ 1 :=
    JacobiOperator.bilateralShift.symm.toLinearIsometry.norm_toContinuousLinearMap_le
  have h1 : ‖Sinv ∘L Msa‖ ≤ ‖a‖ := (ContinuousLinearMap.opNorm_comp_le Sinv Msa).trans
    (by rw [hMsa]; exact mul_le_of_le_one_left (norm_nonneg a) hSinv)
  have h2 : ‖Ma ∘L S‖ ≤ ‖a‖ := (ContinuousLinearMap.opNorm_comp_le Ma S).trans
    (by rw [hMa]; exact mul_le_of_le_one_right (norm_nonneg a) hS)
  change ‖Sinv ∘L Msa + Ma ∘L S + Mb‖ ≤ ‖b‖ + 2 * ‖a‖
  calc ‖Sinv ∘L Msa + Ma ∘L S + Mb‖ ≤ ‖Sinv ∘L Msa + Ma ∘L S‖ + ‖Mb‖ := norm_add_le _ _
    _ ≤ ‖Sinv ∘L Msa‖ + ‖Ma ∘L S‖ + ‖Mb‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖b‖ + 2 * ‖a‖ := by linarith

private lemma nontrivial_l2_int : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) :=
  ⟨⟨lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ), 0, fun h ↦ by
    have h0 : lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (1 : ℂ) 0 = 0 := congr($h 0); simp at h0⟩⟩

/-- The real spectrum of `complexJacobiOp a b` is nonempty. -/
theorem spectrum_real_complexJacobiOp_nonempty (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) : (spectrum ℝ (complexJacobiOp a b)).Nonempty := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  exact ContinuousFunctionalCalculus.spectrum_nonempty (complexJacobiOp a b)
    (isSelfAdjoint_complexJacobiOp a b)

/-- The real spectrum of `complexJacobiOp a b` is compact. -/
theorem isCompact_spectrum_real_complexJacobiOp (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) : IsCompact (spectrum ℝ (complexJacobiOp a b)) :=
  ContinuousFunctionalCalculus.isCompact_spectrum (complexJacobiOp a b)

/-- The complex spectrum of `complexJacobiOp a b` is nonempty. -/
theorem spectrum_complex_complexJacobiOp_nonempty (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) : (spectrum ℂ (complexJacobiOp a b)).Nonempty := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  exact spectrum.nonempty (complexJacobiOp a b)

/-- The complex spectrum of `complexJacobiOp a b` is compact. -/
theorem isCompact_spectrum_complexJacobiOp (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) : IsCompact (spectrum ℂ (complexJacobiOp a b)) :=
  spectrum.isCompact (complexJacobiOp a b)

/-- The real spectrum of `complexJacobiOp a b` lies in
$[-\|b\|_\infty - 2\|a\|_\infty,\, \|b\|_\infty + 2\|a\|_\infty]$. -/
theorem spectrum_real_complexJacobiOp_subset_Icc (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    spectrum ℝ (complexJacobiOp a b) ⊆ Set.Icc (-‖b‖ - 2 * ‖a‖) (‖b‖ + 2 * ‖a‖) := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  intro x hx
  have hxC : (x : ℂ) ∈ spectrum ℂ (complexJacobiOp a b) :=
    (isSelfAdjoint_complexJacobiOp a b).spectrumRestricts.algebraMap_image ▸ ⟨x, hx, rfl⟩
  have hle : |x| ≤ ‖b‖ + 2 * ‖a‖ := by
    simpa [Complex.norm_real] using
      (spectrum.norm_le_norm_of_mem hxC).trans (norm_complexJacobiOp_le a b)
  exact Set.mem_Icc.mpr ⟨by linarith [(abs_le.mp hle).1], (abs_le.mp hle).2⟩

/-- The complex spectrum of `complexJacobiOp a b` equals the image of its real spectrum under
$\mathbb{R} \hookrightarrow \mathbb{C}$. -/
theorem spectrum_complex_complexJacobiOp_eq_image_real (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    spectrum ℂ (complexJacobiOp a b) = ((↑) : ℝ → ℂ) '' spectrum ℝ (complexJacobiOp a b) :=
  (isSelfAdjoint_complexJacobiOp a b).spectrumRestricts.algebraMap_image.symm

/-- For real hopping `a`, `complexJacobiOp (ofRealLpInfty a) b` agrees with
`JacobiOperator.jacobiOperator a b`. -/
theorem complexJacobiOp_ofReal (a b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    complexJacobiOp (ofRealLpInfty a) b = JacobiOperator.jacobiOperator a b := by
  ext ψ n
  simp only [complexJacobiOp_apply, ofRealLpInfty_apply, Complex.star_def, Complex.conj_ofReal,
    JacobiOperator.jacobiOperator_apply]
  ring

/-- Any complex hopping sequence `a` taking real values `a n = (a₀ n : ℂ)` satisfies
`complexJacobiOp a b = JacobiOperator.jacobiOperator a₀ b`. -/
theorem complexJacobiOp_eq_jacobiOperator {a₀ b : lp (fun _ : ℤ ↦ ℝ) ⊤}
    {a : lp (fun _ : ℤ ↦ ℂ) ⊤} (ha : ∀ n : ℤ, a n = (a₀ n : ℂ)) :
    complexJacobiOp a b = JacobiOperator.jacobiOperator a₀ b := by
  ext ψ n
  simp only [complexJacobiOp_apply, ha, Complex.star_def, Complex.conj_ofReal,
    JacobiOperator.jacobiOperator_apply]
  ring

/-! ### General Self-Adjoint Resolvent Distance and Weyl Criterion -/

/-- A scalar $E \in \mathbb{C}$ lies outside the complex spectrum of a bounded operator $T$ if and
only if $T - E I$ is a unit in $\mathcal{B}(H)$. -/
theorem isUnit_sub_smul_iff_notMem_spectrum {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : H →L[ℂ] H) (E : ℂ) :
    IsUnit (T - E • (1 : H →L[ℂ] H)) ↔ E ∉ spectrum ℂ T := by
  rw [spectrum.mem_iff, not_not]
  have heq : -(T - E • (1 : H →L[ℂ] H)) = algebraMap ℂ (H →L[ℂ] H) E - T := by
    rw [Algebra.algebraMap_eq_smul_one]; abel
  rw [← heq]
  exact ⟨fun h ↦ h.neg, fun h ↦ by simpa only [neg_neg] using h.neg⟩

/-- **Resolvent-distance formula for bounded self-adjoint operators**: for every $E \notin
\sigma(T)$ on a nontrivial complex Hilbert space $H$,
$\|(T - E I)^{-1}\| = \mathrm{dist}(E, \sigma(T))^{-1}$. -/
theorem norm_ringInverse_sub_smul_eq_inv_infDist {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {E : ℂ} (hE : E ∉ spectrum ℂ T) :
    ‖Ring.inverse (T - E • (1 : H →L[ℂ] H))‖ = (Metric.infDist E (spectrum ℂ T))⁻¹ := by
  have := hT.isStarNormal
  let g : ℂ → ℂ := fun z ↦ z - E
  let f : ℂ → ℂ := fun z ↦ (z - E)⁻¹
  have hg_ne : ∀ z ∈ spectrum ℂ T, g z ≠ 0 := fun z hz h0 ↦ hE (sub_eq_zero.mp h0 ▸ hz)
  have hg_cont : ContinuousOn g (spectrum ℂ T) := continuousOn_id.sub continuousOn_const
  have hf_cont : ContinuousOn f (spectrum ℂ T) := hg_cont.inv₀ hg_ne
  have hg_cfc : cfc g T = T - E • (1 : H →L[ℂ] H) := by
    rw [show g = fun z : ℂ ↦ (id : ℂ → ℂ) z - (fun _ : ℂ ↦ E) z from rfl,
      cfc_sub (id : ℂ → ℂ) (fun _ : ℂ ↦ E) T, cfc_id ℂ T, cfc_const E T,
      Algebra.algebraMap_eq_smul_one]
  have hinv_eq : Ring.inverse (T - E • (1 : H →L[ℂ] H)) = cfc f T := by
    rw [← hg_cfc]; exact (cfc_inv g T hg_ne hg_cont).symm
  have hgreat : IsGreatest ((fun z ↦ ‖f z‖) '' spectrum ℂ T) ‖cfc f T‖ :=
    IsGreatest.norm_cfc f T hf_cont
  have hne : (spectrum ℂ T).Nonempty := spectrum.nonempty T
  have hinf_pos : 0 < Metric.infDist E (spectrum ℂ T) :=
    ((spectrum.isCompact T).isClosed.notMem_iff_infDist_pos hne).mp hE
  obtain ⟨z₀, hz₀_spec, hz₀_norm⟩ := hgreat.1
  have hz₀_ne : z₀ ≠ E := fun h ↦ hE (h ▸ hz₀_spec)
  have hcfc_pos : 0 < ‖cfc f T‖ := by
    rw [← hz₀_norm]
    simpa [f, norm_inv] using inv_pos.mpr (norm_sub_pos_iff.mpr hz₀_ne)
  rw [hinv_eq]
  refine le_antisymm ?_ ?_
  · rw [← hz₀_norm]
    simp only [f, norm_inv, ← dist_eq_norm, dist_comm z₀ E]
    exact inv_anti₀ hinf_pos (Metric.infDist_le_dist_of_mem hz₀_spec)
  · rw [← inv_inv ‖cfc f T‖]
    refine inv_anti₀ (inv_pos.mpr hcfc_pos) ((Metric.le_infDist hne).2 fun z hz ↦ ?_)
    have hfz : ‖f z‖ ≤ ‖cfc f T‖ := hgreat.2 ⟨z, hz, rfl⟩
    have hze : 0 < dist E z := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_pos_iff.mpr fun h ↦ hE (h ▸ hz)
    have hfz' : (dist E z)⁻¹ ≤ ‖cfc f T‖ := by
      simpa [f, norm_inv, ← dist_eq_norm, dist_comm z E] using hfz
    exact (inv_le_comm₀ hze hcfc_pos).mp hfz'

/-- **Weyl criterion** for a bounded self-adjoint operator $T$ on a complex Hilbert space $H$:
$E \in \sigma(T)$ if and only if for every $\varepsilon > 0$ there exists a unit vector $u \in H$
with $\|(T - E I) u\| < \varepsilon$. -/
theorem mem_spectrum_iff_weyl {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (E : ℂ) :
    E ∈ spectrum ℂ T ↔
      ∀ ε > 0, ∃ u : H, ‖u‖ = 1 ∧ ‖(T - E • (1 : H →L[ℂ] H)) u‖ < ε := by
  refine ⟨fun hE ε hε ↦ ?_, fun h ↦ ?_⟩
  · have := hT.isStarNormal
    let bump : ℂ → ℂ := fun z ↦ ((max (0 : ℝ) (1 - dist z E / (ε / 3)) : ℝ) : ℂ)
    have hbump_cont : Continuous bump :=
      Complex.continuous_ofReal.comp
        (continuous_const.max
          (continuous_const.sub ((continuous_id.dist continuous_const).div_const _)))
    have hbump_E : bump E = 1 := by simp [bump]
    have hnorm_ge : 1 ≤ ‖cfc bump T‖ := by
      simpa [hbump_E] using norm_apply_le_norm_cfc bump T hE hbump_cont.continuousOn
    have hhalf_lt : (1 / 2 : ℝ) < ‖cfc bump T‖ := by linarith
    have hv : ∃ v : H, (1 / 2 : ℝ) * ‖v‖ < ‖cfc bump T v‖ := by
      by_contra hnot
      push Not at hnot
      have hle : ‖cfc bump T‖ ≤ 1 / 2 :=
        ContinuousLinearMap.opNorm_le_bound _ (by norm_num) hnot
      linarith
    obtain ⟨v, hv⟩ := hv
    have hv_pos : 0 < ‖v‖ := by
      by_contra h0
      have hv0 : ‖v‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg v)
      rw [norm_eq_zero.mp hv0] at hv
      simp at hv
    let v₀ : H := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hv₀_norm : ‖v₀‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hv_pos.ne']
    let w : H := cfc bump T v₀
    have hw_gt : (1 / 2 : ℝ) < ‖w‖ := by
      change (1 / 2 : ℝ) < ‖cfc bump T (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖
      rw [map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_eq_div, lt_div_iff₀ hv_pos]
      simpa [mul_comm] using hv
    have hw_pos : 0 < ‖w‖ := lt_trans (by norm_num) hw_gt
    have hprod_cfc : (T - E • (1 : H →L[ℂ] H)) * cfc bump T =
        cfc (fun z ↦ (z - E) * bump z) T := by
      have hsub : T - E • (1 : H →L[ℂ] H) = cfc (fun z : ℂ ↦ z - E) T := by
        rw [show (fun z : ℂ ↦ z - E) = fun z ↦ (id : ℂ → ℂ) z - (fun _ : ℂ ↦ E) z from rfl,
          cfc_sub (id : ℂ → ℂ) (fun _ : ℂ ↦ E) T, cfc_id ℂ T, cfc_const E T,
          Algebra.algebraMap_eq_smul_one]
      rw [hsub, ← cfc_mul (fun z : ℂ ↦ z - E) bump T
        (continuousOn_id.sub continuousOn_const) hbump_cont.continuousOn]
    have hprod_norm : ‖(T - E • (1 : H →L[ℂ] H)) * cfc bump T‖ ≤ ε / 3 := by
      rw [hprod_cfc]
      refine norm_cfc_le (by positivity) fun z _ ↦ ?_
      rw [norm_mul]
      by_cases hz : dist z E < ε / 3
      · have h1 : 1 - dist z E / (ε / 3) ≤ 1 :=
          sub_le_self _ (div_nonneg dist_nonneg (by positivity))
        have hbump_le : ‖bump z‖ ≤ 1 := by
          rw [show bump z = ((max 0 (1 - dist z E / (ε / 3)) : ℝ) : ℂ) from rfl,
            Complex.norm_real, Real.norm_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one h1
        calc ‖z - E‖ * ‖bump z‖ = dist z E * ‖bump z‖ := by rw [dist_eq_norm]
          _ ≤ (ε / 3) * 1 := mul_le_mul hz.le hbump_le (norm_nonneg _) (by positivity)
          _ = ε / 3 := mul_one _
      · have hle0 : 1 - dist z E / (ε / 3) ≤ 0 :=
          sub_nonpos.mpr ((one_le_div (by positivity)).mpr (not_lt.mp hz))
        have hbump0 : bump z = 0 := by simp [bump, max_eq_left hle0]
        simp only [hbump0, norm_zero, mul_zero]; positivity
    let u : H := ((‖w‖⁻¹ : ℝ) : ℂ) • w
    refine ⟨u, ?_, ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
        inv_mul_cancel₀ hw_pos.ne']
    · have hAw : ‖(T - E • (1 : H →L[ℂ] H)) w‖ ≤ ε / 3 := by
        calc ‖(T - E • (1 : H →L[ℂ] H)) w‖
            = ‖((T - E • (1 : H →L[ℂ] H)) * cfc bump T) v₀‖ := rfl
          _ ≤ ‖(T - E • (1 : H →L[ℂ] H)) * cfc bump T‖ * ‖v₀‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (ε / 3) * 1 := mul_le_mul hprod_norm hv₀_norm.le (norm_nonneg _) (by positivity)
          _ = ε / 3 := mul_one _
      have hinv_lt : ‖w‖⁻¹ < 2 := (inv_lt_comm₀ hw_pos (by norm_num)).mpr (by linarith)
      calc ‖(T - E • (1 : H →L[ℂ] H)) u‖
          = ‖((‖w‖⁻¹ : ℝ) : ℂ) • (T - E • (1 : H →L[ℂ] H)) w‖ := by rw [map_smul]
        _ = ‖w‖⁻¹ * ‖(T - E • (1 : H →L[ℂ] H)) w‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le)]
        _ ≤ ‖w‖⁻¹ * (ε / 3) := mul_le_mul_of_nonneg_left hAw (inv_nonneg.mpr hw_pos.le)
        _ < 2 * (ε / 3) := mul_lt_mul_of_pos_right hinv_lt (by positivity)
        _ < ε := by linarith
  · by_contra hE
    have hunit : IsUnit (T - E • (1 : H →L[ℂ] H)) :=
      (isUnit_sub_smul_iff_notMem_spectrum T E).mpr hE
    let R : H →L[ℂ] H := Ring.inverse (T - E • (1 : H →L[ℂ] H))
    have hε : 0 < (‖R‖ + 1)⁻¹ := inv_pos.mpr (by linarith [norm_nonneg R])
    obtain ⟨u, hu_norm, hu_lt⟩ := h _ hε
    have hRu : R ((T - E • (1 : H →L[ℂ] H)) u) = u := by
      change (R * (T - E • (1 : H →L[ℂ] H))) u = u
      rw [Ring.inverse_mul_cancel _ hunit]; rfl
    have h1 : 1 ≤ ‖R‖ * (‖R‖ + 1)⁻¹ := by
      calc (1 : ℝ) = ‖u‖ := hu_norm.symm
        _ = ‖R ((T - E • (1 : H →L[ℂ] H)) u)‖ := by rw [hRu]
        _ ≤ ‖R‖ * ‖(T - E • (1 : H →L[ℂ] H)) u‖ := R.le_opNorm _
        _ ≤ ‖R‖ * (‖R‖ + 1)⁻¹ := mul_le_mul_of_nonneg_left hu_lt.le (norm_nonneg R)
    have hlt : ‖R‖ * (‖R‖ + 1)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (by linarith [norm_nonneg R])]
      linarith
    linarith

/-! ### Finite Dirichlet Truncations and Cutoff Perturbation -/

/-- The $N \times N$ finite-volume Hermitian Dirichlet tridiagonal truncation of `complexJacobiOp`
on the integer interval $[j, j + N)$. -/
def complexDirichletMatrix (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun (i k : Fin N) ↦
    if (i : ℕ) = (k : ℕ) then (b (j + (i : ℕ)) : ℂ)
    else if (i : ℕ) + 1 = (k : ℕ) then a (j + (i : ℕ))
    else if (k : ℕ) + 1 = (i : ℕ) then star (a (j + (k : ℕ)))
    else 0

/-- Definitional equality for `complexDirichletMatrix`. -/
lemma complexDirichletMatrix_def (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (N : ℕ) :
    complexDirichletMatrix a b j N = Matrix.of fun (i k : Fin N) ↦
      if (i : ℕ) = (k : ℕ) then (b (j + (i : ℕ)) : ℂ)
      else if (i : ℕ) + 1 = (k : ℕ) then a (j + (i : ℕ))
      else if (k : ℕ) + 1 = (i : ℕ) then star (a (j + (k : ℕ)))
      else 0 := by rfl

/-- Entrywise evaluation of `complexDirichletMatrix`. -/
@[simp, grind =] lemma complexDirichletMatrix_apply (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (N : ℕ)
    (i k : Fin N) : complexDirichletMatrix a b j N i k =
      if (i : ℕ) = (k : ℕ) then (b (j + (i : ℕ)) : ℂ)
      else if (i : ℕ) + 1 = (k : ℕ) then a (j + (i : ℕ))
      else if (k : ℕ) + 1 = (i : ℕ) then star (a (j + (k : ℕ)))
      else 0 := by rfl

/-- Every finite-volume Dirichlet tridiagonal matrix `complexDirichletMatrix a b j N` is Hermitian.
-/
theorem isHermitian_complexDirichletMatrix (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (N : ℕ) :
    (complexDirichletMatrix a b j N).IsHermitian := by
  ext i k
  simp only [Matrix.conjTranspose_apply, complexDirichletMatrix_apply]
  by_cases hik : (i : ℕ) = (k : ℕ)
  · simp [hik]
  · by_cases hik1 : (i : ℕ) + 1 = (k : ℕ)
    · have hki : (k : ℕ) ≠ (i : ℕ) := by omega
      have hki1 : (k : ℕ) + 1 ≠ (i : ℕ) := by omega
      simp [hik, hik1, hki, hki1]
    · by_cases hki1 : (k : ℕ) + 1 = (i : ℕ)
      · have hki : (k : ℕ) ≠ (i : ℕ) := by omega
        simp [hik, hik1, hki1, hki]
      · have hki : (k : ℕ) ≠ (i : ℕ) := by omega
        simp [hik, hik1, hki1, hki]

/-- Matrix-vector action of `complexDirichletMatrix a b j N`, matching Dirichlet boundary conditions
at the left and right endpoints of $[j, j + N)$. -/
theorem complexDirichletMatrix_mulVec (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) {N : ℕ}
    (u : Fin N → ℂ) (i : Fin N) : (complexDirichletMatrix a b j N *ᵥ u) i =
      (if 0 < (i : ℕ) then star (a (j + (i : ℕ) - 1)) * u ⟨(i : ℕ) - 1, by omega⟩ else 0) +
        (b (j + (i : ℕ)) : ℂ) * u i +
        (if hi : (i : ℕ) + 1 < N then a (j + (i : ℕ)) * u ⟨(i : ℕ) + 1, hi⟩ else 0) := by
  rw [Matrix.mulVec, dotProduct]
  let f : Fin N → ℂ := fun k ↦ complexDirichletMatrix a b j N i k * u k
  have hsupport : ∀ k : Fin N, k ≠ i →
      (∀ _ : 0 < (i : ℕ), k ≠ ⟨(i : ℕ) - 1, by omega⟩) →
      (∀ hi : (i : ℕ) + 1 < N, k ≠ ⟨(i : ℕ) + 1, hi⟩) → f k = 0 := by
    intro k hki hkm hkp
    have hne1 : (i : ℕ) ≠ (k : ℕ) := fun h ↦ hki (Fin.ext h.symm)
    have hne2 : (i : ℕ) + 1 ≠ (k : ℕ) := fun h ↦ by
      have hi : (i : ℕ) + 1 < N := by omega
      exact hkp hi (Fin.ext h.symm)
    have hne3 : (k : ℕ) + 1 ≠ (i : ℕ) := fun h ↦ by
      have hi : 0 < (i : ℕ) := by omega
      exact hkm hi (Fin.ext (by dsimp; omega))
    simp [f, hne1, hne2, hne3]
  have hdiag : f i = (b (j + (i : ℕ)) : ℂ) * u i := by simp [f]
  have hleft : (if 0 < (i : ℕ) then f ⟨(i : ℕ) - 1, by omega⟩ else 0) =
      if 0 < (i : ℕ) then star (a (j + (i : ℕ) - 1)) * u ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
    split_ifs with hi
    · have h1 : (i : ℕ) ≠ (i : ℕ) - 1 := by omega
      have h2 : (i : ℕ) + 1 ≠ (i : ℕ) - 1 := by omega
      have h3 : (i : ℕ) - 1 + 1 = (i : ℕ) := by omega
      have hj : j + (((i : ℕ) - 1 : ℕ) : ℤ) = j + (i : ℕ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hi), Nat.cast_one]; ring
      simp [f, h1, h2, h3, hj]
    · rfl
  have hright : (if hi : (i : ℕ) + 1 < N then f ⟨(i : ℕ) + 1, hi⟩ else 0) =
      if hi : (i : ℕ) + 1 < N then a (j + (i : ℕ)) * u ⟨(i : ℕ) + 1, hi⟩ else 0 := by
    split_ifs with hi
    · simp [f]
    · rfl
  rw [← hdiag, ← hleft, ← hright]
  by_cases hl : 0 < (i : ℕ) <;> by_cases hr : (i : ℕ) + 1 < N
  · simp only [hl, hr, ↓reduceIte, ↓reduceDIte]
    let k₀ : Fin N := ⟨(i : ℕ) - 1, by omega⟩
    let k₁ : Fin N := ⟨(i : ℕ) + 1, hr⟩
    have h0i : k₀ ≠ i := Fin.ne_of_val_ne (by dsimp [k₀]; omega)
    have h1i : k₁ ≠ i := Fin.ne_of_val_ne (by dsimp [k₁]; omega)
    have h01 : k₀ ≠ k₁ := Fin.ne_of_val_ne (by dsimp [k₀, k₁]; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0i, Finset.mem_univ k₀⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm,
        Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ k₁⟩⟩)]
    have hzero : ∑ k ∈ ((Finset.univ.erase i).erase k₀).erase k₁, f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        exact hsupport k hk.2.2 (fun _ ↦ hk.2.1) (fun _ ↦ hk.1)
    rw [hzero]; ring
  · simp only [hl, hr, ↓reduceIte, ↓reduceDIte, add_zero]
    let k₀ : Fin N := ⟨(i : ℕ) - 1, by omega⟩
    have h0i : k₀ ≠ i := Fin.ne_of_val_ne (by dsimp [k₀]; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0i, Finset.mem_univ k₀⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase i).erase k₀, f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        exact hsupport k hk.2 (fun _ ↦ hk.1) (fun hi ↦ absurd hi hr)
    rw [hzero]; ring
  · simp only [hl, hr, ↓reduceIte, ↓reduceDIte, zero_add]
    let k₁ : Fin N := ⟨(i : ℕ) + 1, hr⟩
    have h1i : k₁ ≠ i := Fin.ne_of_val_ne (by dsimp [k₁]; omega)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h1i, Finset.mem_univ k₁⟩)]
    have hzero : ∑ k ∈ (Finset.univ.erase i).erase k₁, f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        exact hsupport k hk.2 (fun hi ↦ absurd hi hl) (fun _ ↦ hk.1)
    rw [hzero]; ring
  · simp only [hl, hr, ↓reduceIte, ↓reduceDIte, zero_add, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hzero : ∑ k ∈ Finset.univ.erase i, f k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
        exact hsupport k hk (fun hi ↦ absurd hi hl) (fun hi ↦ absurd hi hr)
    rw [hzero, add_zero]

/-- The finite-volume Dirichlet characteristic polynomial
$p_N(j, E) := \det(E I_N - J_{[j, j+N)})$. -/
def complexDirichletPoly (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (N : ℕ) (E : ℂ) : ℂ :=
  (E • (1 : Matrix (Fin N) (Fin N) ℂ) - complexDirichletMatrix a b j N).det

/-- Definitional equality for `complexDirichletPoly`. -/
lemma complexDirichletPoly_def (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (N : ℕ) (E : ℂ) :
    complexDirichletPoly a b j N E =
      (E • (1 : Matrix (Fin N) (Fin N) ℂ) - complexDirichletMatrix a b j N).det := by rfl

/-- Base value `complexDirichletPoly a b j 0 E = 1`. -/
@[simp, grind =] lemma complexDirichletPoly_zero (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (E : ℂ) :
    complexDirichletPoly a b j 0 E = 1 := by
  simp [complexDirichletPoly_def]

/-- Degree-one value `complexDirichletPoly a b j 1 E = E - (b j : ℂ)`. -/
@[simp, grind =] lemma complexDirichletPoly_one (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (E : ℂ) :
    complexDirichletPoly a b j 1 E = E - (b j : ℂ) := by
  simp [complexDirichletPoly_def]

/-- Three-term recurrence for the finite-volume Dirichlet characteristic polynomials:
$p_{n+2}(j, E) = (E - b_{j+n+1}) p_{n+1}(j, E) - \|a_{j+n}\|^2 p_n(j, E)$. -/
theorem complexDirichletPoly_succ_succ (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ) (n : ℕ) (E : ℂ) :
    complexDirichletPoly a b j (n + 2) E =
      (E - (b (j + (n + 1 : ℕ)) : ℂ)) * complexDirichletPoly a b j (n + 1) E -
        (‖a (j + (n : ℕ))‖ ^ 2 : ℝ) * complexDirichletPoly a b j n E := by
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
    E • 1 - complexDirichletMatrix a b j (n + 2)
  have hsucc_last : (Fin.last n).castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
    ext; simp [Fin.succAbove]
  have hsub_last : M.submatrix Fin.castSucc Fin.castSucc =
      E • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - complexDirichletMatrix a b j (n + 1) := by
    ext i k; simp [M, complexDirichletMatrix, Matrix.one_apply, Fin.ext_iff]
  let B := M.submatrix Fin.castSucc ((Fin.last n).castSucc.succAbove)
  have hB_det : B.det = -a (j + (n : ℕ)) *
      (E • (1 : Matrix (Fin n) (Fin n) ℂ) - complexDirichletMatrix a b j n).det := by
    have hlast : B (Fin.last n) (Fin.last n) = -a (j + (n : ℕ)) := by
      simp [B, M, hsucc_last, complexDirichletMatrix, Fin.ext_iff]
    have hzero : ∀ i : Fin n, B i.castSucc (Fin.last n) = 0 := fun i ↦ by
      have hi : (i : ℕ) < n := i.isLt
      simp only [B, M, Matrix.submatrix_apply, hsucc_last, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, complexDirichletMatrix_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> try omega
      simp
    have hminor : B.submatrix Fin.castSucc Fin.castSucc =
        E • (1 : Matrix (Fin n) (Fin n) ℂ) - complexDirichletMatrix a b j n := by
      ext i k
      have hsucc_k : (Fin.last n).castSucc.succAbove k.castSucc = k.castSucc.castSucc := by
        ext; simp [Fin.succAbove]
      simp [B, M, hsucc_k, complexDirichletMatrix, Matrix.one_apply, Fin.ext_iff]
    rw [Matrix.det_succ_column B (Fin.last n), Fin.sum_univ_castSucc]
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      Fin.succAbove_last, hminor, hlast, Fin.val_last]
    rw [Even.neg_one_pow ⟨n, rfl⟩, one_mul]
  change M.det = _
  rw [Matrix.det_succ_row M (Fin.last (n + 1)), Fin.sum_univ_castSucc,
    Finset.sum_eq_single (Fin.last n)]
  · have hM_last_last : M (Fin.last (n + 1)) (Fin.last (n + 1)) =
        E - (b (j + (n + 1 : ℕ)) : ℂ) := by
      simp [M, complexDirichletMatrix]
    have hM_last_prev : M (Fin.last (n + 1)) (Fin.last n).castSucc = -star (a (j + (n : ℕ))) := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        complexDirichletMatrix_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> try omega
      simp
    simp only [Fin.succAbove_last, hsub_last, hM_last_last, hM_last_prev]
    change (-1 : ℂ) ^ ((Fin.last (n + 1) : ℕ) + ((Fin.last n).castSucc : ℕ)) *
          (-star (a (j + (n : ℕ)))) * B.det +
        (-1 : ℂ) ^ ((Fin.last (n + 1) : ℕ) + (Fin.last (n + 1) : ℕ)) *
          (E - (b (j + (n + 1 : ℕ)) : ℂ)) *
          (E • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) -
            complexDirichletMatrix a b j (n + 1)).det = _
    simp only [hB_det, Fin.val_last, Fin.val_castSucc]
    rw [Odd.neg_one_pow ⟨n, by ring⟩, Even.neg_one_pow ⟨n + 1, rfl⟩]
    have hnormSq : star (a (j + (n : ℕ))) * a (j + (n : ℕ)) =
        ((‖a (j + (n : ℕ))‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    simp only [complexDirichletPoly_def, ← hnormSq]
    ring
  · intro k _ hk
    have hklt : (k : ℕ) < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (Fin.val_ne_of_ne hk)
    have hM0 : M (Fin.last (n + 1)) k.castSucc = 0 := by
      simp only [M, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        complexDirichletMatrix_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> try omega
      simp
    simp [hM0]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Exact eigenvalue product factorization for the modulus of `complexDirichletPoly`:
$\|p_N(j, E)\| = \prod_{k \in \mathrm{Fin}\,N} \|E - \lambda_k(J_{[j,j+N)})\|$. -/
theorem norm_complexDirichletPoly_eq_prod_eigenvalues (a : ℤ → ℂ) (b : ℤ → ℝ) (j : ℤ)
    (N : ℕ) (E : ℂ) : ‖complexDirichletPoly a b j N E‖ =
      ∏ k : Fin N, ‖E - ((isHermitian_complexDirichletMatrix a b j N).eigenvalues k : ℂ)‖ := by
  have hpoly : complexDirichletPoly a b j N E =
      (complexDirichletMatrix a b j N).charpoly.eval E := by
    rw [Matrix.eval_charpoly, complexDirichletPoly_def]
    congr 1; ext i k; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hpoly, (isHermitian_complexDirichletMatrix a b j N).charpoly_eq, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_prod,
    Complex.coe_algebraMap]

/-- If $|p_N(j, E)| < \varepsilon^N$ with $\varepsilon > 0$, then some eigenvalue of
`complexDirichletMatrix a b j N` lies within distance $\varepsilon$ of $E$. -/
theorem exists_eigenvalue_dist_lt_of_norm_poly_lt {a : ℤ → ℂ} {b : ℤ → ℝ} {j : ℤ}
    {N : ℕ} {E : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hlt : ‖complexDirichletPoly a b j N E‖ < ε ^ N) : ∃ k : Fin N,
      ‖E - ((isHermitian_complexDirichletMatrix a b j N).eigenvalues k : ℂ)‖ < ε := by
  by_contra hnot
  push Not at hnot
  have hprod : ε ^ N ≤ ‖complexDirichletPoly a b j N E‖ := by
    rw [norm_complexDirichletPoly_eq_prod_eigenvalues]
    calc ε ^ N = ∏ _k : Fin N, ε := by simp
      _ ≤ ∏ k : Fin N, ‖E - ((isHermitian_complexDirichletMatrix a b j N).eigenvalues k : ℂ)‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun k _ ↦ hnot k
  linarith

/-- Zero-extension cutoff vector of $u : \mathrm{Fin}\,N \to \mathbb{C}$ supported on the integer
interval $[j, j + N)$ inside $\ell^2(\mathbb{Z}; \mathbb{C})$. -/
def cutoffVec {N : ℕ} (u : Fin N → ℂ) (j : ℤ) : lp (fun _ : ℤ ↦ ℂ) 2 :=
  ⟨fun n : ℤ ↦ if h : j ≤ n ∧ n < j + N then u ⟨(n - j).toNat, by omega⟩ else 0, by
    refine memℓp_gen ?_
    refine summable_of_ne_finset_zero (s := Finset.image (fun k : Fin N ↦ j + (k : ℕ)) Finset.univ)
      fun n hn ↦ ?_
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hn
    by_cases h : j ≤ n ∧ n < j + N
    · exfalso; refine hn ⟨(n - j).toNat, by omega⟩ ?_; dsimp; omega
    · simp [h]⟩

/-- Definitional evaluation formula for `cutoffVec`. -/
lemma cutoffVec_def {N : ℕ} (u : Fin N → ℂ) (j n : ℤ) : cutoffVec u j n =
      if h : j ≤ n ∧ n < j + N then u ⟨(n - j).toNat, by omega⟩ else 0 := by rfl

/-- Coordinate evaluation of `cutoffVec`. -/
@[simp, grind =] lemma cutoffVec_apply {N : ℕ} (u : Fin N → ℂ) (j n : ℤ) : cutoffVec u j n =
      if h : j ≤ n ∧ n < j + N then u ⟨(n - j).toNat, by omega⟩ else 0 := by rfl

/-- Evaluation of `cutoffVec u j` at site `j + (k : ℕ)` for `k : Fin N`. -/
lemma cutoffVec_apply_add {N : ℕ} (u : Fin N → ℂ) (j : ℤ) (k : Fin N) :
    cutoffVec u j (j + (k : ℕ)) = u k := by
  have hk : j ≤ j + (k : ℕ) ∧ j + (k : ℕ) < j + N := by omega
  simp [hk]

/-- Vanishing of `cutoffVec u j` strictly to the left of `j`. -/
lemma cutoffVec_apply_of_lt {N : ℕ} (u : Fin N → ℂ) {j n : ℤ} (hn : n < j) :
    cutoffVec u j n = 0 := by
  have hnot : ¬ (j ≤ n ∧ n < j + N) := by omega
  simp [hnot]

/-- Vanishing of `cutoffVec u j` at or to the right of `j + N`. -/
lemma cutoffVec_apply_of_le {N : ℕ} (u : Fin N → ℂ) {j n : ℤ}
    (hn : j + N ≤ n) : cutoffVec u j n = 0 := by
  have hnot : ¬ (j ≤ n ∧ n < j + N) := by omega
  simp [hnot]

/-- Squared $\ell^2$ norm of `cutoffVec u j` equals $\sum_{k} \|u_k\|^2$. -/
theorem norm_cutoffVec_sq {N : ℕ} (u : Fin N → ℂ) (j : ℤ) :
    ‖cutoffVec u j‖ ^ 2 = ∑ k : Fin N, ‖u k‖ ^ 2 := by
  have hnorm_sq : ‖cutoffVec u j‖ ^ 2 = ∑' n : ℤ, ‖cutoffVec u j n‖ ^ 2 := by
    simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (cutoffVec u j)
  let s : Finset ℤ := Finset.image (fun k : Fin N ↦ j + (k : ℕ)) Finset.univ
  have hs : ∀ n ∉ s, ‖cutoffVec u j n‖ ^ 2 = 0 := fun n hn ↦ by
    simp only [s, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hn
    by_cases h : j ≤ n ∧ n < j + N
    · exfalso; refine hn ⟨(n - j).toNat, by omega⟩ ?_; dsimp; omega
    · simp [h]
  calc ‖cutoffVec u j‖ ^ 2 = ∑' n : ℤ, ‖cutoffVec u j n‖ ^ 2 := hnorm_sq
    _ = ∑ n ∈ s, ‖cutoffVec u j n‖ ^ 2 := tsum_eq_sum hs
    _ = ∑ k : Fin N, ‖cutoffVec u j (j + (k : ℕ))‖ ^ 2 :=
        Finset.sum_image fun x _ y _ hxy ↦ Fin.ext (Int.ofNat.inj (add_left_cancel hxy))
    _ = ∑ k : Fin N, ‖u k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by simp

/-- `cutoffVec u j` has the same norm as `WithLp.toLp 2 u` in `EuclideanSpace ℂ (Fin N)`. -/
theorem norm_cutoffVec {N : ℕ} (u : Fin N → ℂ) (j : ℤ) :
    ‖cutoffVec u j‖ = ‖WithLp.toLp 2 u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_cutoffVec_sq, PiLp.norm_sq_eq_of_L2]

/-- Exact boundary-spillover identity for a cutoff eigenvector `cutoffVec u j` solving
`(complexDirichletMatrix a b j N - E₀ • 1) *ᵥ u = 0` with `0 < N`. -/
theorem norm_sq_complexJacobiOp_sub_smul_cutoffVec_eq (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (j : ℤ) {N : ℕ} (hN : 0 < N) (u : Fin N → ℂ) {E₀ : ℂ}
    (heig : (complexDirichletMatrix a b j N - E₀ • 1) *ᵥ u = 0) :
    ‖(complexJacobiOp a b - E₀ • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
        (cutoffVec u j)‖ ^ 2 =
      ‖a (j - 1) * u ⟨0, hN⟩‖ ^ 2 +
        ‖star (a (j + (N : ℤ) - 1)) * u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 := by
  let w : lp (fun _ : ℤ ↦ ℂ) 2 :=
    (complexJacobiOp a b - E₀ • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
      (cutoffVec u j)
  have hw_eval : ∀ n : ℤ, w n =
      complexJacobiOp a b (cutoffVec u j) n - E₀ * cutoffVec u j n := fun n ↦ by
    change (complexJacobiOp a b (cutoffVec u j) - E₀ • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ]
        lp (fun _ : ℤ ↦ ℂ) 2) (cutoffVec u j)) n = _
    rfl
  have heig_k : ∀ k : Fin N, (complexDirichletMatrix a b j N *ᵥ u) k = E₀ * u k := fun k ↦ by
    have hk := congrFun heig k
    simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] using hk
  have hw_interior : ∀ k : Fin N, w (j + (k : ℕ)) = 0 := fun k ↦ by
    rw [hw_eval, cutoffVec_apply_add, complexJacobiOp_apply, cutoffVec_apply_add]
    have hleft : cutoffVec u j (j + (k : ℕ) - 1) =
        if 0 < (k : ℕ) then u ⟨(k : ℕ) - 1, by omega⟩ else 0 := by
      by_cases hk : 0 < (k : ℕ)
      · have hj : j + (k : ℕ) - 1 = j + (((⟨(k : ℕ) - 1, by omega⟩ : Fin N) : ℕ) : ℤ) := by
          dsimp; rw [Nat.cast_sub hk, Nat.cast_one]; ring
        rw [hj, cutoffVec_apply_add]; simp [hk]
      · rw [cutoffVec_apply_of_lt u (by omega)]; simp [hk]
    have hright : cutoffVec u j (j + (k : ℕ) + 1) =
        if hk : (k : ℕ) + 1 < N then u ⟨(k : ℕ) + 1, hk⟩ else 0 := by
      by_cases hk : (k : ℕ) + 1 < N
      · have hj : j + (k : ℕ) + 1 = j + (((⟨(k : ℕ) + 1, hk⟩ : Fin N) : ℕ) : ℤ) := by
          dsimp; ring
        rw [hj, cutoffVec_apply_add]; simp [hk]
      · rw [cutoffVec_apply_of_le u (by omega)]; simp [hk]
    rw [hleft, hright]
    have hmul : (complexDirichletMatrix a b j N *ᵥ u) k =
        star (a (j + (k : ℕ) - 1)) * (if 0 < (k : ℕ) then u ⟨(k : ℕ) - 1, by omega⟩ else 0) +
          a (j + (k : ℕ)) * (if hk : (k : ℕ) + 1 < N then u ⟨(k : ℕ) + 1, hk⟩ else 0) +
          (b (j + (k : ℕ)) : ℂ) * u k := by
      rw [complexDirichletMatrix_mulVec]
      by_cases hk1 : 0 < (k : ℕ) <;> by_cases hk2 : (k : ℕ) + 1 < N <;>
        simp [hk1, hk2] <;> ring
    rw [← hmul, heig_k k, sub_self]
  have hw_left : w (j - 1) = a (j - 1) * u ⟨0, hN⟩ := by
    rw [hw_eval, complexJacobiOp_apply,
      cutoffVec_apply_of_lt u (n := j - 1 - 1) (by omega),
      cutoffVec_apply_of_lt u (n := j - 1) (by omega)]
    have hj : j - 1 + 1 = j + (((⟨0, hN⟩ : Fin N) : ℕ) : ℤ) := by simp
    rw [hj, cutoffVec_apply_add]
    simp
  have hw_right : w (j + (N : ℤ)) =
      star (a (j + (N : ℤ) - 1)) * u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
    rw [hw_eval, complexJacobiOp_apply,
      cutoffVec_apply_of_le u (n := j + (N : ℤ) + 1) (by omega),
      cutoffVec_apply_of_le u (n := j + (N : ℤ)) (by omega)]
    have hj : j + (N : ℤ) - 1 =
        j + (((⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) : ℕ) : ℤ) := by
      have hval : ((⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin N) : ℕ) = N - 1 := rfl
      rw [hval]; omega
    rw [hj, cutoffVec_apply_add]
    simp
  have hw_out : ∀ n : ℤ, n ∉ ({j - 1, j + (N : ℤ)} : Finset ℤ) → w n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    by_cases hlt : n < j - 1
    · rw [hw_eval, complexJacobiOp_apply, cutoffVec_apply_of_lt u (by omega),
        cutoffVec_apply_of_lt u (by omega), cutoffVec_apply_of_lt u (by omega)]
      simp
    · by_cases hgt : j + (N : ℤ) < n
      · rw [hw_eval, complexJacobiOp_apply, cutoffVec_apply_of_le u (by omega),
          cutoffVec_apply_of_le u (by omega), cutoffVec_apply_of_le u (by omega)]
        simp
      · have hin : j ≤ n ∧ n < j + N := by omega
        have hn_eq : n = j + ((⟨(n - j).toNat, by omega⟩ : Fin N) : ℕ) := by dsimp; omega
        rw [hn_eq]
        exact hw_interior _
  have hnorm_sq : ‖w‖ ^ 2 = ∑' n : ℤ, ‖w n‖ ^ 2 := by
    simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) w
  have hne : j - 1 ≠ j + (N : ℤ) := by omega
  calc ‖w‖ ^ 2 = ∑' n : ℤ, ‖w n‖ ^ 2 := hnorm_sq
    _ = ∑ n ∈ ({j - 1, j + (N : ℤ)} : Finset ℤ), ‖w n‖ ^ 2 :=
        tsum_eq_sum fun n hn ↦ by simp [hw_out n hn]
    _ = ‖w (j - 1)‖ ^ 2 + ‖w (j + (N : ℤ))‖ ^ 2 := by
        rw [Finset.sum_pair hne]
    _ = ‖a (j - 1) * u ⟨0, hN⟩‖ ^ 2 +
          ‖star (a (j + (N : ℤ) - 1)) * u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2 := by
        rw [hw_left, hw_right]

/-- **Boundary spillover bound** for a unit-norm eigenvector `u` of `complexDirichletMatrix a b j N`
with eigenvalue `E₀`:
$\|(J_{a,b} - E_0 I)(\chi_{[j,j+N)} u)\|^2 \le |a_{j-1}|^2 + |a_{j+N-1}|^2$. -/
theorem norm_sq_complexJacobiOp_sub_smul_cutoffVec_le (a : lp (fun _ : ℤ ↦ ℂ) ⊤)
    (b : lp (fun _ : ℤ ↦ ℝ) ⊤) (j : ℤ) {N : ℕ} (u : Fin N → ℂ) {E₀ : ℂ}
    (heig : (complexDirichletMatrix a b j N - E₀ • 1) *ᵥ u = 0)
    (hnorm : ‖WithLp.toLp 2 u‖ = 1) :
    ‖(complexJacobiOp a b - E₀ • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
        (cutoffVec u j)‖ ^ 2 ≤
      ‖a (j - 1)‖ ^ 2 + ‖a (j + (N : ℤ) - 1)‖ ^ 2 := by
  have hsum_sq : ∑ k : Fin N, ‖u k‖ ^ 2 = 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    simpa [PiLp.norm_sq_eq_of_L2] using hsq
  have hN : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    simp at hsum_sq
  have hu_le : ∀ k : Fin N, ‖u k‖ ^ 2 ≤ 1 := fun k ↦ by
    rw [← hsum_sq]
    exact Finset.single_le_sum (f := fun k : Fin N ↦ ‖u k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  rw [norm_sq_complexJacobiOp_sub_smul_cutoffVec_eq a b j hN u heig, norm_mul, norm_mul,
    norm_star, mul_pow, mul_pow]
  calc ‖a (j - 1)‖ ^ 2 * ‖u ⟨0, hN⟩‖ ^ 2 +
        ‖a (j + (N : ℤ) - 1)‖ ^ 2 * ‖u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩‖ ^ 2
      ≤ ‖a (j - 1)‖ ^ 2 * 1 + ‖a (j + (N : ℤ) - 1)‖ ^ 2 * 1 := by
        gcongr
        · exact hu_le ⟨0, hN⟩
        · exact hu_le ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    _ = ‖a (j - 1)‖ ^ 2 + ‖a (j + (N : ℤ) - 1)‖ ^ 2 := by ring

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Constant purely imaginary unit hopping sequence $a_n = i$ ($n \in \mathbb{Z}$). -/
def imaginaryHopping : lp (fun _ : ℤ ↦ ℂ) ⊤ :=
  Complex.I • (1 : lp (fun _ : ℤ ↦ ℂ) ⊤)

/-- Definitional equality for `imaginaryHopping`. -/
lemma imaginaryHopping_def : imaginaryHopping = Complex.I • (1 : lp (fun _ : ℤ ↦ ℂ) ⊤) := by rfl

/-- Coordinate evaluation `imaginaryHopping n = Complex.I`. -/
@[simp, grind =] lemma imaginaryHopping_apply (n : ℤ) : imaginaryHopping n = Complex.I := by
  simp [imaginaryHopping_def]

/-- Active non-real hopping witness: `complexJacobiOp imaginaryHopping 0` is self-adjoint, has
genuinely non-real hopping (`(imaginaryHopping 0).im = 1`), and satisfies
$1 \le \|J_{i\mathbf{1}, \mathbf{0}}\| \le 2$. -/
theorem isSelfAdjoint_complexJacobiOp_imaginary :
    (imaginaryHopping 0).im = 1 ∧ IsSelfAdjoint (complexJacobiOp imaginaryHopping 0) ∧
      1 ≤ ‖complexJacobiOp imaginaryHopping 0‖ ∧ ‖complexJacobiOp imaginaryHopping 0‖ ≤ 2 := by
  have hnorm_im : ‖imaginaryHopping‖ = 1 := by
    rw [imaginaryHopping_def, norm_smul, Complex.norm_I, one_mul]
    exact norm_one
  refine ⟨by simp, isSelfAdjoint_complexJacobiOp imaginaryHopping 0, ?_, ?_⟩
  · simpa [hnorm_im] using max_norm_le_norm_complexJacobiOp imaginaryHopping 0
  · simpa [hnorm_im] using norm_complexJacobiOp_le imaginaryHopping 0

/-- Active spectral witness for non-real hopping: $0 \in \sigma(J_{i\mathbf{1}, \mathbf{0}})$
via Weyl's criterion applied to normalized constant cutoff vectors. -/
theorem zero_mem_spectrum_complexJacobiOp_imaginary :
    (0 : ℂ) ∈ spectrum ℂ (complexJacobiOp imaginaryHopping 0) := by
  rw [mem_spectrum_iff_weyl (isSelfAdjoint_complexJacobiOp imaginaryHopping 0)]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε ^ 2)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (by positivity) hN
    exact Nat.cast_pos.mp this
  let v : lp (fun _ : ℤ ↦ ℂ) 2 := cutoffVec (fun _ : Fin N ↦ (1 : ℂ)) 0
  have hv_sq : ‖v‖ ^ 2 = (N : ℝ) := by
    simp [v, norm_cutoffVec_sq]
  have hv_pos : 0 < ‖v‖ := by
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := by rw [hv_sq]; exact Nat.cast_pos.mpr hN_pos
    exact lt_of_not_ge fun hle ↦ by
      have : ‖v‖ ^ 2 ≤ 0 := by
        have h0 : ‖v‖ = 0 := le_antisymm hle (norm_nonneg v)
        simp [h0]
      linarith
  let u : lp (fun _ : ℤ ↦ ℂ) 2 := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  refine ⟨u, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  · let w := (complexJacobiOp imaginaryHopping 0 -
      (0 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) v
    have hv_mem : ∀ m : ℤ, 0 ≤ m → m < N → v m = 1 := fun m hm1 hm2 ↦ by
      have hm : m = 0 + (((⟨m.toNat, by omega⟩ : Fin N) : ℕ) : ℤ) := by dsimp; omega
      rw [hm]; exact cutoffVec_apply_add _ 0 _
    have hv_out : ∀ m : ℤ, m < 0 ∨ (N : ℤ) ≤ m → v m = 0 := fun m hm ↦ by
      rcases hm with hm | hm
      · exact cutoffVec_apply_of_lt _ (by omega)
      · exact cutoffVec_apply_of_le _ (by omega)
    have hw_out : ∀ n : ℤ, n ∉ ({-1, 0, (N : ℤ) - 1, (N : ℤ)} : Finset ℤ) → w n = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hw_n : w n = -Complex.I * v (n - 1) + Complex.I * v (n + 1) := by
        simp [w, complexJacobiOp_apply]
      rw [hw_n]
      by_cases hlt : n < -1
      · rw [hv_out (n - 1) (Or.inl (by omega)), hv_out (n + 1) (Or.inl (by omega))]; simp
      · by_cases hgt : (N : ℤ) < n
        · rw [hv_out (n - 1) (Or.inr (by omega)), hv_out (n + 1) (Or.inr (by omega))]; simp
        · rw [hv_mem (n - 1) (by omega) (by omega), hv_mem (n + 1) (by omega) (by omega)]; ring
    have hw_norm_bd : ∀ n ∈ ({-1, 0, (N : ℤ) - 1, (N : ℤ)} : Finset ℤ), ‖w n‖ ≤ 1 := by
      intro n _
      have hw_n : w n = -Complex.I * v (n - 1) + Complex.I * v (n + 1) := by
        simp [w, complexJacobiOp_apply]
      rw [hw_n]
      by_cases h1 : (0 : ℤ) ≤ n - 1 ∧ n - 1 < N <;> by_cases h2 : (0 : ℤ) ≤ n + 1 ∧ n + 1 < N
      · rw [hv_mem (n - 1) h1.1 h1.2, hv_mem (n + 1) h2.1 h2.2]; simp
      · rw [hv_mem (n - 1) h1.1 h1.2, hv_out (n + 1) (by omega)]; simp
      · rw [hv_out (n - 1) (by omega), hv_mem (n + 1) h2.1 h2.2]; simp
      · rw [hv_out (n - 1) (by omega), hv_out (n + 1) (by omega)]; simp
    have hw_sq_le : ‖w‖ ^ 2 ≤ 4 := by
      have hw_sq : ‖w‖ ^ 2 = ∑' n : ℤ, ‖w n‖ ^ 2 := by
        simpa [Real.rpow_two] using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) w
      have hcard : ({-1, 0, (N : ℤ) - 1, (N : ℤ)} : Finset ℤ).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (by simp)))))
      rw [hw_sq, tsum_eq_sum (s := ({-1, 0, (N : ℤ) - 1, (N : ℤ)} : Finset ℤ))
        fun n hn ↦ by simp [hw_out n hn]]
      calc ∑ n ∈ ({-1, 0, (N : ℤ) - 1, (N : ℤ)} : Finset ℤ), ‖w n‖ ^ 2
          ≤ ∑ _n ∈ ({-1, 0, (N : ℤ) - 1, (N : ℤ)} : Finset ℤ), (1 : ℝ) :=
            Finset.sum_le_sum fun n hn ↦ by
              have hle := hw_norm_bd n hn
              nlinarith [norm_nonneg (w n)]
        _ ≤ 4 := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast hcard
    have hu_sq : ‖(complexJacobiOp imaginaryHopping 0 -
        (0 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) u‖ ^ 2 < ε ^ 2 := by
      have heq : (complexJacobiOp imaginaryHopping 0 -
          (0 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) u =
          ((‖v‖⁻¹ : ℝ) : ℂ) • w := by
        rw [map_smul]
      rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        mul_pow, inv_pow, hv_sq, inv_mul_eq_div, div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      have h4 : 4 < ε ^ 2 * (N : ℝ) := by
        linarith [(div_lt_iff₀ (sq_pos_of_pos hε)).mp hN]
      linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hu_sq

/-- Active resolvent witness for non-real hopping: $3 \notin \sigma(J_{i\mathbf{1}, \mathbf{0}})$
and $J_{i\mathbf{1}, \mathbf{0}} - 3 I$ is a unit. -/
theorem three_notMem_spectrum_complexJacobiOp_imaginary :
    (3 : ℂ) ∉ spectrum ℂ (complexJacobiOp imaginaryHopping 0) ∧
      IsUnit (complexJacobiOp imaginaryHopping 0 -
        (3 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)) := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  have hnot : (3 : ℂ) ∉ spectrum ℂ (complexJacobiOp imaginaryHopping 0) := fun hmem ↦ by
    have hle := (spectrum.norm_le_norm_of_mem hmem).trans
      isSelfAdjoint_complexJacobiOp_imaginary.2.2.2
    norm_num at hle
  exact ⟨hnot, (isUnit_sub_smul_iff_notMem_spectrum _ _).mpr hnot⟩

/-- Sharpness / degeneracy witness: when $a = 0$ and $b = 0$, `complexJacobiOp 0 0 = 0`,
`complexDirichletPoly 0 0 j N E = E ^ N`, and $0 \in \sigma(J_{0,0})$. -/
theorem complexJacobiOp_zero_zero :
    complexJacobiOp 0 0 = 0 ∧
      (0 : ℂ) ∈ spectrum ℂ (complexJacobiOp 0 0) := by
  have hzero : complexJacobiOp 0 0 = 0 := by ext ψ n; simp [complexJacobiOp_apply]
  refine ⟨hzero, ?_⟩
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  rw [hzero]
  exact spectrum.zero_mem ℂ not_isUnit_zero

/-- For $a = 0$ and $b = 0$, the finite-volume Dirichlet characteristic polynomial equals $E^N$. -/
theorem complexDirichletPoly_zero_zero (j : ℤ) (N : ℕ) (E : ℂ) :
    complexDirichletPoly 0 0 j N E = E ^ N := by
  have hM0 : complexDirichletMatrix 0 0 j N = 0 := by
    ext i k; simp [complexDirichletMatrix_apply]
  rw [complexDirichletPoly_def, hM0, sub_zero, Matrix.det_smul, Matrix.det_one]
  simp

/-- Sharpness witness for boundary spillover: for `imaginaryHopping`, any potential `b`, `N = 1`,
`j = 0`, `E₀ = (b 0 : ℂ)`, and `u = fun _ : Fin 1 ↦ 1`, the spillover bound is attained with value
$2 > 0$. -/
theorem norm_sq_cutoffVec_imaginary_eq_two (b : lp (fun _ : ℤ ↦ ℝ) ⊤) :
    let u : Fin 1 → ℂ := fun _ ↦ 1
    (complexDirichletMatrix imaginaryHopping b 0 1 - (b 0 : ℂ) • 1) *ᵥ u = 0 ∧
      ‖WithLp.toLp 2 u‖ = 1 ∧
      ‖(complexJacobiOp imaginaryHopping b -
        (b 0 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
        (cutoffVec u 0)‖ ^ 2 = 2 ∧
      ‖imaginaryHopping (0 - 1)‖ ^ 2 + ‖imaginaryHopping (0 + (1 : ℕ) - 1)‖ ^ 2 = 2 := by
  intro u
  have heig : (complexDirichletMatrix imaginaryHopping b 0 1 - (b 0 : ℂ) • 1) *ᵥ u = 0 := by
    ext i
    fin_cases i
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, complexDirichletMatrix_mulVec, u]
  have hnorm : ‖WithLp.toLp 2 u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]
    simp [u]
  have hspill : ‖(complexJacobiOp imaginaryHopping b -
      (b 0 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))
      (cutoffVec u 0)‖ ^ 2 = 2 := by
    rw [norm_sq_complexJacobiOp_sub_smul_cutoffVec_eq imaginaryHopping b 0 zero_lt_one u heig]
    simp [u]
    norm_num
  refine ⟨heig, hnorm, hspill, ?_⟩
  simp; norm_num

/-- Active resolvent-distance witness for non-real hopping:
$1/3 \le \|(J_{i\mathbf{1}, \mathbf{0}} - 3 I)^{-1}\| \le 1$. -/
theorem norm_ringInverse_sub_three_imaginary_bounds :
    (1 / 3 : ℝ) ≤ ‖Ring.inverse (complexJacobiOp imaginaryHopping 0 -
        (3 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))‖ ∧
      ‖Ring.inverse (complexJacobiOp imaginaryHopping 0 -
        (3 : ℂ) • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2))‖ ≤ 1 := by
  have : Nontrivial (lp (fun _ : ℤ ↦ ℂ) 2) := nontrivial_l2_int
  have hnot := three_notMem_spectrum_complexJacobiOp_imaginary.1
  rw [norm_ringInverse_sub_smul_eq_inv_infDist
    (isSelfAdjoint_complexJacobiOp imaginaryHopping 0) hnot]
  have hne : (spectrum ℂ (complexJacobiOp imaginaryHopping 0)).Nonempty :=
    spectrum_complex_complexJacobiOp_nonempty _ _
  have hinf_pos : 0 < Metric.infDist (3 : ℂ) (spectrum ℂ (complexJacobiOp imaginaryHopping 0)) :=
    ((isCompact_spectrum_complexJacobiOp imaginaryHopping 0).isClosed.notMem_iff_infDist_pos
      hne).mp hnot
  have hinf_le : Metric.infDist (3 : ℂ) (spectrum ℂ (complexJacobiOp imaginaryHopping 0)) ≤ 3 := by
    calc Metric.infDist (3 : ℂ) (spectrum ℂ (complexJacobiOp imaginaryHopping 0))
        ≤ dist (3 : ℂ) 0 :=
          Metric.infDist_le_dist_of_mem zero_mem_spectrum_complexJacobiOp_imaginary
      _ = 3 := by simp
  have hge_one : 1 ≤ Metric.infDist (3 : ℂ) (spectrum ℂ (complexJacobiOp imaginaryHopping 0)) := by
    refine (Metric.le_infDist hne).2 fun z hz ↦ ?_
    have hz_le : ‖z‖ ≤ 2 :=
      (spectrum.norm_le_norm_of_mem hz).trans isSelfAdjoint_complexJacobiOp_imaginary.2.2.2
    have htri : ‖(3 : ℂ)‖ - ‖z‖ ≤ ‖(3 : ℂ) - z‖ := norm_sub_norm_le _ _
    rw [dist_eq_norm]
    have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
    linarith
  refine ⟨?_, ?_⟩
  · simpa only [one_div] using inv_anti₀ hinf_pos hinf_le
  · simpa only [inv_one] using inv_anti₀ zero_lt_one hge_one

end ComplexJacobi
