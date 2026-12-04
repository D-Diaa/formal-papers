module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.KrylovChebyshev.ChebyshevClusterBounds

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Symmetric Indefinite MINRES and Non-Normal GMRES / Elman Convergence Bounds

This module develops spectral and field-of-values convergence theory for minimal residual Krylov
methods (Paige--Saunders MINRES for Hermitian matrices, including symmetric indefinite systems,
and general non-normal GMRES):

- Exact spectral Parseval representation of `‖p(A) v‖_2` for Hermitian matrices and the resulting
  unit-normalized residual-polynomial infimum identity for MINRES
  (`minres_residual_eq_inf_unitPoly`), spectral supremum upper bound, and exact finite termination
  in at most the number of distinct eigenvalues.
- SPD MINRES Chebyshev convergence rate on `[a, b]` (`minres_spd_chebyshev_rate`) and Greenbaum's
  two-interval symmetric-indefinite MINRES convergence rate
  `2 ((sqrt(b d) - sqrt(a c)) / (sqrt(b d) + sqrt(a c))) ^ (k / 2)` for spectra contained in
  `[-b, -a] ∪ [c, d]` of equal length `b - a = d - c`
  (`minres_symmetricIndefinite_twoInterval_rate`), together with the general unequal-length
  enlargement and symmetric-interval specializations.
- Eisenstat--Elman--Schultz / Bauer--Fike diagonalizable GMRES spectral minimax bound
  (`gmres_diagonalizable_spectral_bound`) and its shifted-disk specialization
  (`gmres_diagonalizable_disk_rate`).
- Field-of-values coercivity constant `fieldOfValuesMinRe A = inf_{z ∈ W(A)} Re z` bridged to
  `ContinuousLinearMap.numericalRange`, automatic nonsingularity when `fieldOfValuesMinRe A > 0`,
  and Elman's field-of-values contraction bound
  `‖r_k‖_2 ≤ (1 - μ^2 / ‖A‖_2^2)^(k/2) ‖r_0‖_2` (`gmres_elman_fieldOfValues_rate`).

## Main declarations

- `NumericalAnalysis.KrylovChebyshev.norm_aeval_toEuclideanLin_eq_sqrt_sum_eigenvalues`,
  `NumericalAnalysis.KrylovChebyshev.minres_residual_eq_inf_unitPoly`,
  `NumericalAnalysis.KrylovChebyshev.minres_residual_le_eval_sup`,
  `NumericalAnalysis.KrylovChebyshev.minres_residual_le_inf_spectral_sup`,
  `NumericalAnalysis.KrylovChebyshev.minres_finiteTermination_distinctEigenvalues`.
- `NumericalAnalysis.KrylovChebyshev.minres_spd_chebyshev_rate`,
  `NumericalAnalysis.KrylovChebyshev.minres_symmetricIndefinite_twoInterval_rate`,
  `NumericalAnalysis.KrylovChebyshev.minres_symmetricIndefinite_twoInterval_general_rate`,
  `NumericalAnalysis.KrylovChebyshev.minres_symmetricIndefinite_symmetricInterval_rate`.
- `NumericalAnalysis.KrylovChebyshev.gmres_diagonalizable_spectral_bound`,
  `NumericalAnalysis.KrylovChebyshev.gmres_diagonalizable_disk_rate`.
- `NumericalAnalysis.KrylovChebyshev.fieldOfValuesMinRe`,
  `NumericalAnalysis.KrylovChebyshev.fieldOfValuesMinRe_def`,
  `NumericalAnalysis.KrylovChebyshev.exists_unit_re_inner_eq_fieldOfValuesMinRe`,
  `NumericalAnalysis.KrylovChebyshev.fieldOfValuesMinRe_le_re_inner`,
  `NumericalAnalysis.KrylovChebyshev.isUnit_of_fieldOfValuesMinRe_pos`,
  `NumericalAnalysis.KrylovChebyshev.fieldOfValuesMinRe_le_opNorm`,
  `NumericalAnalysis.KrylovChebyshev.gmres_elman_fieldOfValues_rate`,
  `NumericalAnalysis.KrylovChebyshev.gmres_elman_fieldOfValues_rate_of_le`,
  `NumericalAnalysis.KrylovChebyshev.exists_minres_indefinite_and_elman_witness`.
-/

public section

open Polynomial

namespace NumericalAnalysis.KrylovChebyshev

open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder Matrix.Norms.L2Operator

section MINRESSpectral

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma toEuclideanLin_eigenvectorBasis {A : Matrix I I 𝕜} (hA : A.IsHermitian) (i : I) :
    A.toEuclideanLin (hA.eigenvectorBasis i) =
      (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hA.mulVec_eigenvectorBasis i, WithLp.ofLp_smul]
  ext j
  simp [RCLike.real_smul_eq_coe_mul]

private lemma aeval_toEuclideanLin_eigenvectorBasis {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (p : 𝕜[X]) (i : I) :
    (aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) (hA.eigenvectorBasis i) =
      p.eval (hA.eigenvalues i : 𝕜) • hA.eigenvectorBasis i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial n c =>
    rw [aeval_monomial, eval_monomial]
    have hpow : ∀ m : ℕ,
        ((A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) ^ m) (hA.eigenvectorBasis i) =
          (hA.eigenvalues i : 𝕜) ^ m • hA.eigenvectorBasis i := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, toEuclideanLin_eigenvectorBasis,
          smul_smul, mul_comm, ← pow_succ']
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow n,
      smul_smul]

/-- **Spectral Parseval identity for Hermitian matrix polynomials**: for any Hermitian matrix $A$,
polynomial $p \in \mathbb{K}[X]$, and vector $v \in \ell^2(I, \mathbb{K})$,
$\|p(A) v\|_2 = \sqrt{\sum_{i \in I} |p(\lambda_i)|^2 |\langle v_i, v \rangle|^2}$. -/
theorem norm_aeval_toEuclideanLin_eq_sqrt_sum_eigenvalues {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) (p : 𝕜[X]) (v : EuclideanSpace 𝕜 I) :
    ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v‖ =
      Real.sqrt (∑ i : I, ‖p.eval (hA.eigenvalues i : 𝕜)‖ ^ 2 *
        ‖⟪hA.eigenvectorBasis i, v⟫_𝕜‖ ^ 2) := by
  let b := hA.eigenvectorBasis
  have hexp : (aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v =
      ∑ j : I, (p.eval (hA.eigenvalues j : 𝕜) * ⟪b j, v⟫_𝕜) • b j := by
    conv_lhs => rw [← b.sum_repr' v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, aeval_toEuclideanLin_eigenvectorBasis hA p j, smul_smul, mul_comm]
  have hcoord : ∀ i : I,
      b.repr ((aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) p) v) i =
        p.eval (hA.eigenvalues i : 𝕜) * ⟪b i, v⟫_𝕜 := fun i ↦ by
    rw [hexp, b.repr_apply_apply, inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, RCLike.ofReal_one,
        one_pow, mul_one]
    · intro j _ hji
      rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← b.repr.norm_map, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoord i, norm_mul, mul_pow]

/-- **Paige--Saunders MINRES spectral residual minimization**: for any nonsingular Hermitian matrix
$A$, the $k$-th minimal-residual iterate satisfies
$\|b - A x_k\|_2 = \inf_{p \in \mathcal{P}_k^{(1)}(\mathbb{K})}
  \sqrt{\sum_{i \in I} |p(\lambda_i)|^2 |\langle v_i, r_0 \rangle|^2}$. -/
theorem minres_residual_eq_inf_unitPoly {A : Matrix I I 𝕜} (hA : A.IsHermitian) (hAu : IsUnit A)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ =
      sInf ((fun p : 𝕜[X] ↦
        Real.sqrt (∑ i : I, ‖p.eval (hA.eigenvalues i : 𝕜)‖ ^ 2 *
          ‖⟪hA.eigenvectorBasis i, r₀⟫_𝕜‖ ^ 2)) '' Polynomial.residualPolySet 𝕜 k) := by
  intro r₀
  rw [Matrix.norm_sub_gmresIterate_eq_sInf_residualPolySet hAu rhs x₀ k]
  congr 1
  ext y
  simp only [Set.mem_image]
  constructor <;> rintro ⟨p, hp, rfl⟩ <;>
    exact ⟨p, hp, by rw [norm_aeval_toEuclideanLin_eq_sqrt_sum_eigenvalues hA p r₀]⟩

private lemma minres_residual_le_of_forall_abs_eval_le {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hAu : IsUnit A) (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.residualPolySet ℝ k) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : I, |p.eval (hA.eigenvalues i)| ≤ M) :
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤ M * ‖r₀‖ := by
  intro r₀
  have ⟨hp_deg, hp0⟩ := Polynomial.mem_residualPolySet_iff.mp hp
  let pK : 𝕜[X] := p.map (algebraMap ℝ 𝕜)
  have heval_map : ∀ t : ℝ, pK.eval (t : 𝕜) = ((p.eval t : ℝ) : 𝕜) := fun t ↦ by
    rw [show pK = p.map (algebraMap ℝ 𝕜) from rfl, eval_map, ← aeval_def,
      aeval_algebraMap_apply]
    rfl
  have hpK_mem : pK ∈ Polynomial.residualPolySet 𝕜 k :=
    Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr (degree_map_le.trans (Polynomial.mem_degreeLE.mp hp_deg)),
        by rw [← RCLike.ofReal_zero, heval_map 0, hp0, RCLike.ofReal_one]⟩
  have hmin : ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      ‖(aeval (A.toEuclideanLin : Module.End 𝕜 (EuclideanSpace 𝕜 I)) pK) r₀‖ :=
    (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hAu rhs x₀ k).2 ⟨pK, hpK_mem, rfl⟩
  refine hmin.trans ?_
  rw [norm_aeval_toEuclideanLin_eq_sqrt_sum_eigenvalues hA pK r₀]
  have hparseval : ∑ i : I, ‖⟪hA.eigenvectorBasis i, r₀⟫_𝕜‖ ^ 2 = ‖r₀‖ ^ 2 := by
    rw [← hA.eigenvectorBasis.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA.eigenvectorBasis.repr_apply_apply]
  have hsum_le : ∑ i : I, ‖pK.eval (hA.eigenvalues i : 𝕜)‖ ^ 2 *
      ‖⟪hA.eigenvectorBasis i, r₀⟫_𝕜‖ ^ 2 ≤ (M * ‖r₀‖) ^ 2 := by
    calc ∑ i : I, ‖pK.eval (hA.eigenvalues i : 𝕜)‖ ^ 2 * ‖⟪hA.eigenvectorBasis i, r₀⟫_𝕜‖ ^ 2
        ≤ ∑ i : I, M ^ 2 * ‖⟪hA.eigenvectorBasis i, r₀⟫_𝕜‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : ‖pK.eval (hA.eigenvalues i : 𝕜)‖ ≤ M := by
            rw [heval_map, RCLike.norm_ofReal]
            exact hM i
          exact mul_le_mul_of_nonneg_right
            (sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM0]))
            (sq_nonneg _)
      _ = M ^ 2 * ∑ i : I, ‖⟪hA.eigenvectorBasis i, r₀⟫_𝕜‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = (M * ‖r₀‖) ^ 2 := by rw [hparseval, mul_pow]
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq
    (Real.sqrt_sq (mul_nonneg hM0 (norm_nonneg _)))

/-- Spectral-supremum upper bound for MINRES at any fixed real residual polynomial
$p \in \mathcal{P}_k^{(1)}(\mathbb{R})$. -/
theorem minres_residual_le_eval_sup [Nonempty I] {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hAu : IsUnit A) (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) {p : ℝ[X]}
    (hp : p ∈ Polynomial.residualPolySet ℝ k) :
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      sSup (Set.range fun i : I ↦ |p.eval (hA.eigenvalues i)|) * ‖r₀‖ := by
  intro r₀
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hfin : (Set.range fun i : I ↦ |p.eval (hA.eigenvalues i)|).Finite := Set.finite_range _
  have hM0 : 0 ≤ sSup (Set.range fun i : I ↦ |p.eval (hA.eigenvalues i)|) :=
    (abs_nonneg _).trans (le_csSup hfin.bddAbove ⟨i₀, rfl⟩)
  exact minres_residual_le_of_forall_abs_eval_le hA hAu rhs x₀ k hp hM0 fun i ↦
    le_csSup hfin.bddAbove ⟨i, rfl⟩

/-- **Spectral minimax upper bound for MINRES**:
$\|b - A x_k\|_2 \le \bigl(\inf_{p \in \mathcal{P}_k^{(1)}(\mathbb{R})}
  \sup_{i \in I} |p(\lambda_i)|\bigr) \|r_0\|_2$. -/
theorem minres_residual_le_inf_spectral_sup [Nonempty I] {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) (hAu : IsUnit A) (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      sInf ((fun p : ℝ[X] ↦ sSup (Set.range fun i : I ↦ |p.eval (hA.eigenvalues i)|)) ''
        Polynomial.residualPolySet ℝ k) * ‖r₀‖ := by
  intro r₀
  set S := (fun p : ℝ[X] ↦ sSup (Set.range fun i : I ↦ |p.eval (hA.eigenvalues i)|)) ''
    Polynomial.residualPolySet ℝ k
  have hSne : S.Nonempty := ⟨_, 1, Polynomial.one_mem_residualPolySet k, rfl⟩
  rcases eq_or_lt_of_le (norm_nonneg r₀) with hr0 | hr0_pos
  · have hzero : ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ = 0 := by
      have h1 := (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hAu rhs x₀ k).2
        ⟨1, Polynomial.one_mem_residualPolySet k, rfl⟩
      simp only [map_one] at h1
      change ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤ ‖r₀‖ at h1
      rw [← hr0] at h1
      exact le_antisymm h1 (norm_nonneg _)
    rw [hzero, ← hr0, mul_zero]
  · rw [← div_le_iff₀ hr0_pos]
    refine le_csInf hSne ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [div_le_iff₀ hr0_pos]
    exact minres_residual_le_eval_sup hA hAu rhs x₀ k hp

/-- **Exact finite termination of MINRES in at most the number of distinct eigenvalues**:
if $A$ is nonsingular Hermitian and $k \ge |\mathrm{range}(\lambda(A))|$, then
$b - A x_k = 0$. -/
theorem minres_finiteTermination_distinctEigenvalues {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hAu : IsUnit A) (rhs x₀ : EuclideanSpace 𝕜 I) {k : ℕ}
    (hk : (Set.range hA.eigenvalues).ncard ≤ k) :
    rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k) = 0 := by
  have hfin : (Set.range hA.eigenvalues).Finite := Set.finite_range _
  let σ := hfin.toFinset
  have hcard : σ.card ≤ k := by rwa [Set.ncard_eq_toFinset_card _ hfin] at hk
  have hne0 : ∀ μ ∈ σ, μ ≠ 0 := by
    intro μ hμ
    rcases hfin.mem_toFinset.mp hμ with ⟨i, rfl⟩
    intro h0
    have hv := toEuclideanLin_eigenvectorBasis hA i
    rw [h0, RCLike.ofReal_zero, zero_smul] at hv
    have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hAu
    have hinv : A⁻¹.toEuclideanLin (A.toEuclideanLin (hA.eigenvectorBasis i)) =
        hA.eigenvectorBasis i := by
      simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
        Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one, LinearMap.id_apply]
    have hbasis0 : hA.eigenvectorBasis i = 0 := by
      rw [← hinv, hv, map_zero]
    have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    rw [hbasis0, norm_zero] at h1
    norm_num at h1
  let p : ℝ[X] := ∏ μ ∈ σ, (1 - C μ⁻¹ * X)
  have hp_deg : p.degree ≤ k := by
    refine (degree_prod_le σ _).trans ?_
    have hsum : ∑ μ ∈ σ, (1 - C μ⁻¹ * X).degree ≤ ∑ _μ ∈ σ, (1 : WithBot ℕ) :=
      Finset.sum_le_sum fun μ _ ↦ (degree_sub_le _ _).trans
        (max_le (degree_one_le.trans (by norm_cast)) (Polynomial.degree_C_mul_X_le _))
    refine hsum.trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hcard
  have hp_mem : p ∈ Polynomial.residualPolySet ℝ k :=
    Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr hp_deg, by
        simp only [p, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_zero, sub_zero,
          Finset.prod_const_one]⟩
  have hp_eval : ∀ i : I, |p.eval (hA.eigenvalues i)| ≤ 0 := fun i ↦ by
    have hmem : hA.eigenvalues i ∈ σ := hfin.mem_toFinset.mpr ⟨i, rfl⟩
    have hzero : p.eval (hA.eigenvalues i) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero hmem (by simp [inv_mul_cancel₀ (hne0 _ hmem)])
    rw [hzero, abs_zero]
  have hle := minres_residual_le_of_forall_abs_eval_le hA hAu rhs x₀ k hp_mem le_rfl hp_eval
  dsimp only at hle
  rw [zero_mul] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

end MINRESSpectral

section MINRESRates

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

private lemma isUnit_of_eigenvalues_ne_zero {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    (hne : ∀ i : I, hA.eigenvalues i ≠ 0) : IsUnit A := by
  let U := hA.eigenvectorUnitary
  have hspec : A = (U : Matrix I I 𝕜) * Matrix.diagonal (fun i ↦ (hA.eigenvalues i : 𝕜)) *
      ((star U : Matrix.unitaryGroup I 𝕜) : Matrix I I 𝕜) :=
    hA.spectral_theorem.trans rfl
  have hdiag : IsUnit (Matrix.diagonal (fun i ↦ (hA.eigenvalues i : 𝕜))) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    exact fun i _ ↦ RCLike.ofReal_ne_zero.mpr (hne i)
  rw [hspec]
  exact (Unitary.isUnit_coe.mul hdiag).mul Unitary.isUnit_coe

/-- **SPD MINRES Chebyshev convergence rate**: when $A > 0$ has eigenvalues in $[a, b]$
($0 < a \le b$) and $\kappa = b / a$,
$\|b - A x_k\|_2 \le 2 \bigl((\sqrt{\kappa} - 1)/(\sqrt{\kappa} + 1)\bigr)^k \|b - A x_0\|_2$. -/
theorem minres_spd_chebyshev_rate {A : Matrix I I 𝕜} (hA : A.PosDef)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (heig : ∀ i : I, hA.isHermitian.eigenvalues i ∈ Set.Icc a b)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := rhs - A.toEuclideanLin x₀
    let κ := b / a
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * ‖r₀‖ := by
  have hκ_ge : 1 ≤ b / a := (one_le_div ha).mpr hab
  have hsqrt_ge : 1 ≤ Real.sqrt (b / a) := Real.le_sqrt_of_sq_le (by linarith)
  have hM0 : 0 ≤ 2 * ((Real.sqrt (b / a) - 1) / (Real.sqrt (b / a) + 1)) ^ k :=
    mul_nonneg zero_le_two (pow_nonneg (div_nonneg (sub_nonneg.mpr hsqrt_ge) (by positivity)) k)
  exact minres_residual_le_of_forall_abs_eval_le hA.isHermitian hA.isUnit rhs x₀ k
    (shiftedChebyshevUnitPoly_mem_residualPolySet ha hab k) hM0 fun i ↦
      abs_eval_shiftedChebyshevUnitPoly_le ha hab k (heig i)

/-- **Greenbaum two-interval symmetric-indefinite MINRES convergence rate**: if $A$ is Hermitian
with spectrum contained in $[-b, -a] \cup [c, d]$ where $0 < a \le b$, $0 < c \le d$, and the two
intervals have equal length $b - a = d - c$, then $A$ is nonsingular and
$\|b - A x_k\|_2 \le 2 \bigl((\sqrt{b d} - \sqrt{a c})/(\sqrt{b d} + \sqrt{a c})\bigr)^{k/2}
  \|b - A x_0\|_2$ (with integer floor $k / 2$). -/
theorem minres_symmetricIndefinite_twoInterval_rate {A : Matrix I I 𝕜} (hA : A.IsHermitian)
    {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (hlen : b - a = d - c)
    (heig : ∀ i : I, hA.eigenvalues i ∈ Set.Icc (-b) (-a) ∨
      hA.eigenvalues i ∈ Set.Icc c d)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      2 * ((Real.sqrt (b * d) - Real.sqrt (a * c)) /
        (Real.sqrt (b * d) + Real.sqrt (a * c))) ^ (k / 2) * ‖r₀‖ := by
  have hAu : IsUnit A := isUnit_of_eigenvalues_ne_zero hA fun i ↦ by
    rcases heig i with hneg | hpos
    · linarith [hneg.2]
    · linarith [hpos.1]
  let m : ℕ := k / 2
  have h2m : 2 * m ≤ k := Nat.mul_div_le k 2
  let q : ℝ[X] := X ^ 2 + C (a - c) * X
  have hq0 : q.eval 0 = 0 := by simp [q]
  have hq_natDeg : q.natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact ((natDegree_C_mul_le _ _).trans (by simp)).trans (by norm_num : (1 : ℕ) ≤ 2)
  have hac_pos : 0 < a * c := mul_pos ha hc
  have hac_le_bd : a * c ≤ b * d := mul_le_mul hab hcd hc.le (ha.le.trans hab)
  let p₀ : ℝ[X] := shiftedChebyshevUnitPoly (a * c) (b * d) m
  let p : ℝ[X] := p₀.comp q
  have hp_deg : p.degree ≤ k := by
    apply degree_le_of_natDegree_le
    rw [natDegree_comp]
    have hp₀_nat : p₀.natDegree ≤ m :=
      natDegree_le_of_degree_le (shiftedChebyshevUnitPoly_degree_le (a * c) (b * d) m)
    calc p₀.natDegree * q.natDegree ≤ m * 2 := Nat.mul_le_mul hp₀_nat hq_natDeg
      _ = 2 * m := Nat.mul_comm m 2
      _ ≤ k := h2m
  have hp_mem : p ∈ Polynomial.residualPolySet ℝ k :=
    Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr hp_deg, by
        rw [eval_comp, hq0]
        exact shiftedChebyshev_eval_zero_eq_one hac_pos hac_le_bd m⟩
  have hrate_eq : (Real.sqrt ((b * d) / (a * c)) - 1) / (Real.sqrt ((b * d) / (a * c)) + 1) =
      (Real.sqrt (b * d) - Real.sqrt (a * c)) / (Real.sqrt (b * d) + Real.sqrt (a * c)) := by
    have hs_pos : 0 < Real.sqrt (a * c) := Real.sqrt_pos.mpr hac_pos
    have hbd_nn : 0 ≤ b * d := mul_nonneg (ha.le.trans hab) (hc.le.trans hcd)
    rw [Real.sqrt_div hbd_nn]
    have hden1 : Real.sqrt (b * d) / Real.sqrt (a * c) + 1 ≠ 0 := by positivity
    have hden2 : Real.sqrt (b * d) + Real.sqrt (a * c) ≠ 0 := by positivity
    field_simp [hs_pos.ne', hden1, hden2]
  have hrate_nn : 0 ≤ (Real.sqrt (b * d) - Real.sqrt (a * c)) /
      (Real.sqrt (b * d) + Real.sqrt (a * c)) :=
    div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hac_le_bd)) (by positivity)
  have hM0 : 0 ≤ 2 * ((Real.sqrt (b * d) - Real.sqrt (a * c)) /
      (Real.sqrt (b * d) + Real.sqrt (a * c))) ^ m :=
    mul_nonneg zero_le_two (pow_nonneg hrate_nn m)
  refine minres_residual_le_of_forall_abs_eval_le hA hAu rhs x₀ k hp_mem hM0 fun i ↦ ?_
  have hqt : q.eval (hA.eigenvalues i) ∈ Set.Icc (a * c) (b * d) := by
    simp only [q, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    rcases heig i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hfac : hA.eigenvalues i ^ 2 + (a - c) * hA.eigenvalues i =
          (-hA.eigenvalues i) * (-hA.eigenvalues i - a + c) := by ring
      rw [hfac]
      exact ⟨by nlinarith, by nlinarith⟩
    · have hfac : hA.eigenvalues i ^ 2 + (a - c) * hA.eigenvalues i =
          hA.eigenvalues i * (hA.eigenvalues i + a - c) := by ring
      rw [hfac]
      exact ⟨by nlinarith, by nlinarith⟩
  rw [eval_comp, ← hrate_eq]
  exact abs_eval_shiftedChebyshevUnitPoly_le hac_pos hac_le_bd m hqt

/-- **General unequal-length two-interval symmetric-indefinite MINRES rate**: for arbitrary
$0 < a \le b$ and $0 < c \le d$ (without assuming $b - a = d - c$), setting
$L = \max(b - a, d - c)$, $b' = a + L$, and $d' = c + L$ yields
$\|b - A x_k\|_2 \le 2 \bigl((\sqrt{b' d'} - \sqrt{a c})/(\sqrt{b' d'} + \sqrt{a c})\bigr)^{k/2}
  \|b - A x_0\|_2$. -/
theorem minres_symmetricIndefinite_twoInterval_general_rate {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) {a b c d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (heig : ∀ i : I, hA.eigenvalues i ∈ Set.Icc (-b) (-a) ∨
      hA.eigenvalues i ∈ Set.Icc c d)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let L := max (b - a) (d - c)
    let b' := a + L
    let d' := c + L
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      2 * ((Real.sqrt (b' * d') - Real.sqrt (a * c)) /
        (Real.sqrt (b' * d') + Real.sqrt (a * c))) ^ (k / 2) * ‖r₀‖ := by
  intro L b' d'
  have hb_le : b ≤ b' := by
    have : b - a ≤ L := le_max_left _ _
    simp only [b']; linarith
  have hd_le : d ≤ d' := by
    have : d - c ≤ L := le_max_right _ _
    simp only [d']; linarith
  have hab' : a ≤ b' := hab.trans hb_le
  have hcd' : c ≤ d' := hcd.trans hd_le
  have hlen' : b' - a = d' - c := by simp [b', d']
  refine minres_symmetricIndefinite_twoInterval_rate hA ha hab' hc hcd' hlen' (fun i ↦ ?_)
    rhs x₀ k
  rcases heig i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by linarith, h2⟩
  · exact Or.inr ⟨h1, by linarith⟩

/-- **Symmetric two-interval MINRES convergence rate**: when
$\mathrm{spec}(A) \subseteq [-b, -a] \cup [a, b]$ ($0 < a \le b$),
$\|b - A x_k\|_2 \le 2 \bigl((b - a)/(b + a)\bigr)^{\lfloor k/2 \rfloor} \|b - A x_0\|_2$. -/
theorem minres_symmetricIndefinite_symmetricInterval_rate {A : Matrix I I 𝕜}
    (hA : A.IsHermitian) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (heig : ∀ i : I, hA.eigenvalues i ∈ Set.Icc (-b) (-a) ∨
      hA.eigenvalues i ∈ Set.Icc a b)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      2 * ((b - a) / (b + a)) ^ (k / 2) * ‖r₀‖ := by
  have h := minres_symmetricIndefinite_twoInterval_rate hA ha hab ha hab rfl heig rhs x₀ k
  have hsq_b : Real.sqrt (b * b) = b := by
    rw [← sq, Real.sqrt_sq (ha.le.trans hab)]
  have hsq_a : Real.sqrt (a * a) = a := by
    rw [← sq, Real.sqrt_sq ha.le]
  dsimp only at h ⊢
  rwa [hsq_b, hsq_a] at h

end MINRESRates

section GMRESDiagonalizableAndElman

variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- **Eisenstat--Elman--Schultz / Bauer--Fike diagonalizable GMRES spectral minimax bound**:
if $A = V \mathrm{diag}(d) V^{-1}$ with $A, V$ nonsingular, then
$\|b - A x_k\|_2 \le \kappa_2(V) \bigl(\inf_{p \in \mathcal{P}_k^{(1)}(\mathbb{K})}
  \sup_{i \in I} |p(d_i)|\bigr) \|b - A x_0\|_2$. -/
theorem gmres_diagonalizable_spectral_bound [Nonempty I] {A V : Matrix I I 𝕜} {d : I → 𝕜}
    (hA : IsUnit A) (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      V.l2CondNumber *
        sInf ((fun p : 𝕜[X] ↦ sSup (Set.range fun i : I ↦ ‖p.eval (d i)‖)) ''
          Polynomial.residualPolySet 𝕜 k) * ‖r₀‖ := by
  intro r₀
  obtain ⟨i₀⟩ := ‹Nonempty I›
  set S := (fun p : 𝕜[X] ↦ sSup (Set.range fun i : I ↦ ‖p.eval (d i)‖)) ''
    Polynomial.residualPolySet 𝕜 k
  have hSne : S.Nonempty := ⟨_, 1, Polynomial.one_mem_residualPolySet k, rfl⟩
  have hcond_pos : 0 < V.l2CondNumber := by
    have hV_ne : V ≠ 0 := by
      intro h0
      have hdet := V.isUnit_iff_isUnit_det.mp hV
      rw [h0, Matrix.det_zero] at hdet
      exact not_isUnit_zero hdet
    have hVinv_ne : V⁻¹ ≠ 0 := by
      intro h0
      have h1 : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (V.isUnit_iff_isUnit_det.mp hV)
      rw [h0, Matrix.mul_zero] at h1
      have h00 := congr_fun (congr_fun h1 i₀) i₀
      simp at h00
    rw [Matrix.l2CondNumber_def]
    exact mul_pos (norm_pos_iff.mpr hV_ne) (norm_pos_iff.mpr hVinv_ne)
  rcases eq_or_lt_of_le (norm_nonneg r₀) with hr0 | hr0_pos
  · have hzero : ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ = 0 := by
      have h1 := (Matrix.isLeast_residualPolySet_norm_sub_gmresIterate hA rhs x₀ k).2
        ⟨1, Polynomial.one_mem_residualPolySet k, rfl⟩
      simp only [map_one] at h1
      change ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤ ‖r₀‖ at h1
      rw [← hr0] at h1
      exact le_antisymm h1 (norm_nonneg _)
    rw [hzero, ← hr0, mul_zero]
  · have hpos : 0 < V.l2CondNumber * ‖r₀‖ := mul_pos hcond_pos hr0_pos
    rw [mul_right_comm, mul_comm (V.l2CondNumber * ‖r₀‖), ← div_le_iff₀ hpos]
    refine le_csInf hSne ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [div_le_iff₀ hpos, mul_comm _ (V.l2CondNumber * ‖r₀‖), mul_right_comm]
    exact Matrix.norm_sub_gmresIterate_le_l2CondNumber_mul_sSup hA hV hAdiag rhs x₀ k hp

/-- **Shifted-disk diagonalizable GMRES rate**: if $A = V \mathrm{diag}(d) V^{-1}$ has all
eigenvalues $d_i$ in the closed disk $\overline{B}(c, R)$ with $0 \le R < \|c\|$, then
$\|b - A x_k\|_2 \le \kappa_2(V) (R / \|c\|)^k \|b - A x_0\|_2$. -/
theorem gmres_diagonalizable_disk_rate [Nonempty I] {A V : Matrix I I 𝕜} {d : I → 𝕜}
    (hA : IsUnit A) (hV : IsUnit V) (hAdiag : A = V * Matrix.diagonal d * V⁻¹)
    {c : 𝕜} {R : ℝ} (hR : 0 ≤ R) (hRc : R < ‖c‖)
    (hdisk : ∀ i : I, ‖d i - c‖ ≤ R)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      V.l2CondNumber * (R / ‖c‖) ^ k * ‖r₀‖ := by
  intro r₀
  have hc_pos : 0 < ‖c‖ := lt_of_le_of_lt hR hRc
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  let p : 𝕜[X] := (1 - C c⁻¹ * X) ^ k
  have hp_mem : p ∈ Polynomial.residualPolySet 𝕜 k := by
    refine Polynomial.mem_residualPolySet_iff.mpr
      ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le (natDegree_pow_le.trans ?_)),
        by simp [p]⟩
    have h1 : (1 - C c⁻¹ * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact (Nat.mul_le_mul_left k h1).trans (Nat.mul_one k).le
  have hsup_le : sSup (Set.range fun i : I ↦ ‖p.eval (d i)‖) ≤ (R / ‖c‖) ^ k := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    have hev : p.eval (d i) = ((c - d i) / c) ^ k := by
      simp only [p, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X]
      congr 1
      field_simp [hc_ne]
    rw [hev, norm_pow, norm_div, norm_sub_rev]
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hc_pos.le)
      (div_le_div_of_nonneg_right (hdisk i) hc_pos.le) k
  have hbound :=
    Matrix.norm_sub_gmresIterate_le_l2CondNumber_mul_sSup hA hV hAdiag rhs x₀ k hp_mem
  have hcond_nn : 0 ≤ V.l2CondNumber := by
    rw [Matrix.l2CondNumber_def]
    positivity
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsup_le hcond_nn) (norm_nonneg _))

/-- Minimum real part of the numerical range (field of values) of a matrix $A$:
$\mu(A) \coloneqq \inf_{z \in W(A)} \mathrm{Re}\,z
  = \inf_{\|x\|_2 = 1} \mathrm{Re}\langle x, A x \rangle$. -/
noncomputable def fieldOfValuesMinRe (A : Matrix I I 𝕜) : ℝ :=
  sInf (RCLike.re '' (A.toEuclideanLin.toContinuousLinearMap).numericalRange)

/-- Definitional expansion of `fieldOfValuesMinRe`. -/
theorem fieldOfValuesMinRe_def (A : Matrix I I 𝕜) :
    fieldOfValuesMinRe A =
      sInf (RCLike.re '' (A.toEuclideanLin.toContinuousLinearMap).numericalRange) := by rfl

private lemma isCompact_re_numericalRange (A : Matrix I I 𝕜) :
    IsCompact (RCLike.re '' (A.toEuclideanLin.toContinuousLinearMap).numericalRange) := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hEq : RCLike.re '' T.numericalRange =
      (fun x : EuclideanSpace 𝕜 I ↦ RCLike.re ⟪x, T x⟫_𝕜) ''
        Metric.sphere (0 : EuclideanSpace 𝕜 I) 1 := by
    rw [ContinuousLinearMap.numericalRange_def, Set.image_image]
  rw [hEq]
  have hcont : Continuous (fun x : EuclideanSpace 𝕜 I ↦ RCLike.re ⟪x, T x⟫_𝕜) :=
    RCLike.reCLM.continuous.comp (continuous_id.inner T.continuous)
  exact (isCompact_sphere (0 : EuclideanSpace 𝕜 I) 1).image hcont

/-- Attainment of `fieldOfValuesMinRe A` on the Euclidean unit sphere for nonempty index sets. -/
theorem exists_unit_re_inner_eq_fieldOfValuesMinRe [Nonempty I] (A : Matrix I I 𝕜) :
    ∃ x : EuclideanSpace 𝕜 I, ‖x‖ = 1 ∧
      RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 = fieldOfValuesMinRe A := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hne : (RCLike.re '' T.numericalRange).Nonempty := by
    refine ⟨RCLike.re ⟪EuclideanSpace.single i₀ (1 : 𝕜),
        T (EuclideanSpace.single i₀ 1)⟫_𝕜, _, ?_, rfl⟩
    exact T.inner_apply_self_mem_numericalRange (by simp)
  have hmem := (isCompact_re_numericalRange A).sInf_mem hne
  rcases hmem with ⟨z, hz, hz_eq⟩
  rcases ContinuousLinearMap.mem_numericalRange_iff.mp hz with ⟨x, hx, rfl⟩
  exact ⟨x, hx, hz_eq⟩

/-- Quadratic-form coercivity bound: for every $v \in \ell^2(I, \mathbb{K})$,
$\mu(A) \|v\|_2^2 \le \mathrm{Re}\langle v, A v \rangle$. -/
theorem fieldOfValuesMinRe_le_re_inner (A : Matrix I I 𝕜) (v : EuclideanSpace 𝕜 I) :
    fieldOfValuesMinRe A * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace 𝕜 I := ((‖v‖⁻¹ : ℝ) : 𝕜) • v
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    have hmem : RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 ∈
        RCLike.re '' (A.toEuclideanLin.toContinuousLinearMap).numericalRange :=
      ⟨⟪u, A.toEuclideanLin u⟫_𝕜,
        (A.toEuclideanLin.toContinuousLinearMap).inner_apply_self_mem_numericalRange hu_norm, rfl⟩
    have hle : fieldOfValuesMinRe A ≤ RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 :=
      csInf_le (isCompact_re_numericalRange A).bddBelow hmem
    have hinner : RCLike.re ⟪u, A.toEuclideanLin u⟫_𝕜 =
        (‖v‖ ^ 2)⁻¹ * RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 := by
      simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal, ← mul_assoc,
        ← RCLike.ofReal_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hinner, inv_mul_eq_div, le_div_iff₀ (pow_pos hnorm_pos 2)] at hle
    exact hle

/-- Strict right-half-plane containment of the field of values (`0 < fieldOfValuesMinRe A`)
implies nonsingularity (`IsUnit A`). -/
theorem isUnit_of_fieldOfValuesMinRe_pos {A : Matrix I I 𝕜} (hμ : 0 < fieldOfValuesMinRe A) :
    IsUnit A := by
  have hinj : Function.Injective A.toEuclideanLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hcoerc := fieldOfValuesMinRe_le_re_inner A v
    rw [hv, inner_zero_right, map_zero] at hcoerc
    have hsq0 : ‖v‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hcoerc hμ) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hmulVec_inj : Function.Injective A.mulVec := fun u w h ↦ by
    have hlin : A.toEuclideanLin (WithLp.toLp 2 u) = A.toEuclideanLin (WithLp.toLp 2 w) := by
      apply WithLp.ofLp_injective 2
      exact h
    exact congr_arg WithLp.ofLp (hinj hlin)
  exact Matrix.mulVec_injective_iff_isUnit.mp hmulVec_inj

/-- The minimum real part of the field of values never exceeds the Euclidean operator norm:
`fieldOfValuesMinRe A ≤ ‖A‖`. -/
theorem fieldOfValuesMinRe_le_opNorm [Nonempty I] (A : Matrix I I 𝕜) :
    fieldOfValuesMinRe A ≤ ‖A‖ := by
  obtain ⟨x, hx, hx_eq⟩ := exists_unit_re_inner_eq_fieldOfValuesMinRe A
  calc fieldOfValuesMinRe A = RCLike.re ⟪x, A.toEuclideanLin x⟫_𝕜 := hx_eq.symm
    _ ≤ ‖⟪x, A.toEuclideanLin x⟫_𝕜‖ := RCLike.re_le_norm _
    _ ≤ ‖x‖ * ‖A.toEuclideanLin x‖ := norm_inner_le_norm _ _
    _ = ‖A.toEuclideanLin x‖ := by rw [hx, one_mul]
    _ ≤ ‖A‖ * ‖x‖ := A.l2_opNorm_mulVec x
    _ = ‖A‖ := by rw [hx, mul_one]

/-- **Elman's field-of-values GMRES contraction bound**: if
$\mu = \inf_{\|x\|_2 = 1} \mathrm{Re}\langle x, A x \rangle > 0$, then $A$ is nonsingular and
$\|b - A x_k\|_2 \le (1 - \mu^2 / \|A\|_{2 \to 2}^2)^{k / 2} \|b - A x_0\|_2$. -/
theorem gmres_elman_fieldOfValues_rate [Nonempty I] {A : Matrix I I 𝕜}
    (hμ : 0 < fieldOfValuesMinRe A) (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let μ := fieldOfValuesMinRe A
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      (1 - μ ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2) * ‖r₀‖ :=
  Matrix.norm_sub_gmresIterate_le_rpow_of_re_inner_ge
    (isUnit_of_fieldOfValuesMinRe_pos hμ) hμ (fieldOfValuesMinRe_le_re_inner A) rhs x₀ k

/-- **Elman's field-of-values GMRES bound for an explicit lower bound $\mu > 0$**: if
$\mathrm{Re}\,z \ge \mu > 0$ for all $z \in W(A)$, then
$\|b - A x_k\|_2 \le (1 - \mu^2 / \|A\|_{2 \to 2}^2)^{k / 2} \|b - A x_0\|_2$. -/
theorem gmres_elman_fieldOfValues_rate_of_le [Nonempty I] {A : Matrix I I 𝕜} {μ : ℝ}
    (hμ : 0 < μ)
    (hW : ∀ z ∈ (A.toEuclideanLin.toContinuousLinearMap).numericalRange, μ ≤ RCLike.re z)
    (rhs x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := rhs - A.toEuclideanLin x₀
    ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
      (1 - μ ^ 2 / ‖A‖ ^ 2) ^ ((k : ℝ) / 2) * ‖r₀‖ := by
  have hμ_le : μ ≤ fieldOfValuesMinRe A := by
    obtain ⟨x, hx, hx_eq⟩ := exists_unit_re_inner_eq_fieldOfValuesMinRe A
    rw [← hx_eq]
    exact hW _ ((A.toEuclideanLin.toContinuousLinearMap).inner_apply_self_mem_numericalRange hx)
  have hAu : IsUnit A := isUnit_of_fieldOfValuesMinRe_pos (hμ.trans_le hμ_le)
  have hacc : ∀ v : EuclideanSpace 𝕜 I, μ * ‖v‖ ^ 2 ≤ RCLike.re ⟪v, A.toEuclideanLin v⟫_𝕜 :=
    fun v ↦ (mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)).trans
      (fieldOfValuesMinRe_le_re_inner A v)
  exact Matrix.norm_sub_gmresIterate_le_rpow_of_re_inner_ge hAu hμ hacc rhs x₀ k

end GMRESDiagonalizableAndElman

section Witness

/-- Concrete non-vacuity witness for both symmetric-indefinite MINRES and non-normal Elman GMRES:
1. $A = \mathrm{diag}(-3, -1, 1, 3)$ is Hermitian indefinite (`¬ A.PosDef`, `¬ (-A).PosDef`) with
   spectrum in $[-3, -1] \cup [1, 3]$, where the two-interval MINRES bound contracts at rate
   $(3 - 1)/(3 + 1) = 1/2$ per pair of steps.
2. $B = \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$ is non-symmetric (`B ≠ Bᵀ`) with strictly
   positive field-of-values real-part infimum `1 ≤ fieldOfValuesMinRe B`, so Elman's contraction
   applies. -/
theorem exists_minres_indefinite_and_elman_witness :
    (∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      A.IsHermitian ∧ ¬ A.PosDef ∧ ¬ (-A).PosDef ∧ IsUnit A ∧
      ∀ (rhs x₀ : EuclideanSpace ℝ (Fin 4)) (k : ℕ),
        ‖rhs - A.toEuclideanLin (A.gmresIterate rhs x₀ k)‖ ≤
          2 * ((1 : ℝ) / 2) ^ (k / 2) * ‖rhs - A.toEuclideanLin x₀‖) ∧
    (∃ (B : Matrix (Fin 2) (Fin 2) ℝ),
      B ≠ Bᵀ ∧ 0 < fieldOfValuesMinRe B ∧ IsUnit B) := by
  constructor
  · let d : Fin 4 → ℝ := ![-3, -1, 1, 3]
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
    have hA : A.IsHermitian :=
      Matrix.isHermitian_diagonal_of_self_adjoint d (isSelfAdjoint_iff.mpr rfl)
    have hnot_pd : ¬ A.PosDef := by
      intro hpd
      have h0 : 0 < d 0 := (Matrix.posDef_diagonal_iff.mp hpd) 0
      simp [d] at h0
      linarith
    have hnot_nd : ¬ (-A).PosDef := by
      intro hnd
      have hneg_eq : -A = Matrix.diagonal (-d) := by
        ext i j
        by_cases hij : i = j <;> simp [A, hij]
      rw [hneg_eq] at hnd
      have h3 : 0 < (-d) 3 := (Matrix.posDef_diagonal_iff.mp hnd) 3
      simp [d] at h3
      linarith
    have heig : ∀ i : Fin 4, hA.eigenvalues i ∈ Set.Icc (-3 : ℝ) (-1) ∨
        hA.eigenvalues i ∈ Set.Icc (1 : ℝ) 3 := by
      intro i
      have hv : A.mulVec (hA.eigenvectorBasis i).ofLp =
          hA.eigenvalues i • (hA.eigenvectorBasis i).ofLp := hA.mulVec_eigenvectorBasis i
      have hne : (hA.eigenvectorBasis i).ofLp ≠ 0 := by
        intro hz
        have h1 : ‖hA.eigenvectorBasis i‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
        rw [show hA.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 hz, norm_zero] at h1
        norm_num at h1
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hcomp := congr_fun hv j
      simp only [A, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcomp
      have hlam : hA.eigenvalues i = d j := (mul_right_cancel₀ hj hcomp).symm
      rw [hlam]
      fin_cases j
      · exact Or.inl ⟨by norm_num [d], by norm_num [d]⟩
      · exact Or.inl ⟨by norm_num [d], by norm_num [d]⟩
      · exact Or.inr ⟨by norm_num [d], by norm_num [d]⟩
      · exact Or.inr ⟨by norm_num [d], by norm_num [d]⟩
    have hAu : IsUnit A := isUnit_of_eigenvalues_ne_zero hA fun i ↦ by
      rcases heig i with h1 | h2
      · linarith [h1.2]
      · linarith [h2.1]
    refine ⟨A, hA, hnot_pd, hnot_nd, hAu, fun rhs x₀ k ↦ ?_⟩
    have hrate := minres_symmetricIndefinite_symmetricInterval_rate hA (a := 1) (b := 3)
      (by norm_num) (by norm_num) heig rhs x₀ k
    dsimp only at hrate
    norm_num at hrate
    exact hrate
  · let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (2 : ℝ) else 1) else (if j = 1 then 2 else 0)
    have hnsym : B ≠ Bᵀ := fun h ↦ by
      have h01 := congr_fun (congr_fun h 0) 1
      simp [B] at h01
    have hμ_ge : (1 : ℝ) ≤ fieldOfValuesMinRe B := by
      obtain ⟨x, hx, hx_eq⟩ := exists_unit_re_inner_eq_fieldOfValuesMinRe B
      rw [← hx_eq, RCLike.re_to_real]
      have hnorm : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 := by
        have hsq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
        simpa only [Real.norm_eq_abs, sq_abs] using hsq
      have hinner : ⟪x, B.toEuclideanLin x⟫_ℝ =
          2 * x.ofLp 0 ^ 2 + x.ofLp 0 * x.ofLp 1 + 2 * x.ofLp 1 ^ 2 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, B]
        ring
      rw [hinner]
      nlinarith [sq_nonneg (x.ofLp 0 + x.ofLp 1)]
    have hμ_pos : 0 < fieldOfValuesMinRe B := lt_of_lt_of_le zero_lt_one hμ_ge
    exact ⟨B, hnsym, hμ_pos, isUnit_of_fieldOfValuesMinRe_pos hμ_pos⟩

end Witness

end NumericalAnalysis.KrylovChebyshev
