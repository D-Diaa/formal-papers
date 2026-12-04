module

public import PaperLib.Analysis.PDE.EllipticParabolic.PucciUniformElliptic
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Lagrangian Phase Operator, Special Lagrangian Identity, and Comparison Principle

Under standard Lean axioms, this module develops the real matrix-analytic and fully nonlinear
elliptic PDE foundations of the **Lagrangian phase operator**
`lagrangianPhase M := ∑ i, Real.arctan λᵢ(coefficientSymmetricPart M)` on
`Matrix (Fin n) (Fin n) ℝ`, following Harvey–Lawson, Caffarelli–Nirenberg–Spruck, Yuan,
Wang–Yuan, and Bhattacharya–Mooney–Shankar.

## Main definitions

- `PaperLib.PDE.lagrangianPhase`: Lagrangian phase via `TauCeti.PDE.coefficientSymmetricPart`.

## Main results

- `PaperLib.PDE.lagrangianPhase_def`, `PaperLib.PDE.lagrangianPhase_eq_sum_eigenvalues₀`,
  `PaperLib.PDE.lagrangianPhase_eq_sum_eigenvalues`,
  `PaperLib.PDE.lagrangianPhase_coefficientSymmetricPart`, `PaperLib.PDE.lagrangianPhase_diagonal`,
  `PaperLib.PDE.lagrangianPhase_zero`, `PaperLib.PDE.lagrangianPhase_smul_one`,
  `PaperLib.PDE.lagrangianPhase_one`, `PaperLib.PDE.lagrangianPhase_conj_orthogonal`,
  `PaperLib.PDE.lagrangianPhase_neg`, `PaperLib.PDE.lagrangianPhase_lt_mul_pi_div_two`,
  `PaperLib.PDE.neg_mul_pi_div_two_lt_lagrangianPhase`, `PaperLib.PDE.continuous_lagrangianPhase`:
  spectral identities, orthogonal invariance, range bounds, and continuity.
- `PaperLib.PDE.lagrangianPhase_le_of_posSemidef_sub`,
  `PaperLib.PDE.lagrangianPhase_lt_of_posSemidef_sub_ne`,
  `PaperLib.PDE.lagrangianPhase_lt_add_smul_one`: degenerate and strict Loewner monotonicity.
- `PaperLib.PDE.det_one_add_I_smul_eq_prod_eigenvalues`,
  `PaperLib.PDE.det_one_add_I_smul_eq_norm_mul_exp`, `PaperLib.PDE.det_one_add_I_smul_ne_zero`,
  `PaperLib.PDE.re_det_one_add_I_smul`, `PaperLib.PDE.im_det_one_add_I_smul`,
  `PaperLib.PDE.specialLagrangian_eq_zero_iff_exists_int_mul_pi`,
  `PaperLib.PDE.specialLagrangian_eq_zero_of_lagrangianPhase_eq`: Special Lagrangian determinant
  and elementary-symmetric-polynomial identities.
- `PaperLib.PDE.le_of_critical_phase_of_neg`, `PaperLib.PDE.lt_of_supercritical_phase_of_neg`,
  `PaperLib.PDE.critical_phase_sub_lt_inv_abs`, `PaperLib.PDE.sum_nonneg_of_critical_phase`,
  `PaperLib.PDE.sum_ge_phase_of_two_nonneg`, `PaperLib.PDE.sum_ge_inv_sqrt_three_of_critical_phase`,
  `PaperLib.PDE.trace_nonneg_of_critical_lagrangianPhase`,
  `PaperLib.PDE.trace_ge_lagrangianPhase_fin_two`,
  `PaperLib.PDE.trace_ge_inv_sqrt_three_of_critical_lagrangianPhase`,
  `PaperLib.PDE.hessianMatrix_isHermitian`: critical/supercritical phase bounds and matrix /
  Hessian trace corollaries.
- `PaperLib.PDE.lagrangianPhase_comparison`, `PaperLib.PDE.lagrangianPhase_dirichlet_unique`:
  comparison principle and Dirichlet uniqueness.

## References

- R. Harvey and H. B. Lawson, Jr., *Calibrated geometries*, Acta Math. **148** (1982), 47–157,
  `doi:10.1007/bf02392726`.
- L. Caffarelli, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear second order
  elliptic equations, III: Functions of the eigenvalues of the Hessian*, Acta Math. **155** (1985),
  261–301, `doi:10.1007/bf02392544`.
- Y. Yuan, *A Bernstein problem for special Lagrangian equations*, Invent. Math. **150** (2002),
  117–125, `doi:10.1007/s00222-002-0232-0`.
- Y. Yuan, *Global solutions to special Lagrangian equations*, Proc. Amer. Math. Soc. **134**
  (2006), 1355–1358, `doi:10.1090/s0002-9939-05-08081-0`.
- D. Wang and Y. Yuan, *Hessian estimates for special Lagrangian equations with critical and
  supercritical phases in general dimensions*, Amer. J. Math. **136** (2014), 481–499,
  `doi:10.1353/ajm.2014.0009`.
- L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, Colloq. Publ. **43**, Amer.
  Math. Soc., 1995, `doi:10.1090/coll/043`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open PaperLib.Analysis.PDE
open Filter InnerProductSpace Laplacian Matrix Metric Set TopologicalSpace
open TauCeti.PDE (coefficientSymmetricPart coefficientSymmetricPart_apply
  coefficientSymmetricPart_eq_self_of_isSymm posSemidef_neg_fderiv_fderiv)
open scoped ContDiff Matrix RealInnerProductSpace Topology

/-! ### 1. Symmetric Part Helpers and the Lagrangian Phase Operator -/

section BasicOperator

variable {n : ℕ}

private lemma coefficientSymmetricPart_eq_self_of_isHermitian {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : coefficientSymmetricPart M = M :=
  coefficientSymmetricPart_eq_self_of_isSymm (Matrix.isHermitian_iff_isSymm.mp hM)

private lemma coefficientSymmetricPart_add (A B : Matrix (Fin n) (Fin n) ℝ) :
    coefficientSymmetricPart (A + B) =
      coefficientSymmetricPart A + coefficientSymmetricPart B := by
  ext i j; simp only [coefficientSymmetricPart_apply, Matrix.add_apply]; ring

private lemma coefficientSymmetricPart_smul (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    coefficientSymmetricPart (c • M) = c • coefficientSymmetricPart M := by
  ext i j; simp only [coefficientSymmetricPart_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma coefficientSymmetricPart_neg (M : Matrix (Fin n) (Fin n) ℝ) :
    coefficientSymmetricPart (-M) = -coefficientSymmetricPart M := by
  ext i j; simp only [coefficientSymmetricPart_apply, Matrix.neg_apply]; ring

private lemma continuous_coefficientSymmetricPart :
    Continuous
      (coefficientSymmetricPart : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  have heq : (coefficientSymmetricPart : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) =
      fun M ↦ (1 / 2 : ℝ) • (M + Mᵀ) := by
    ext M i j; simp [coefficientSymmetricPart_apply]; ring
  rw [heq]; fun_prop

/-- The **Lagrangian phase** `∑ i, Real.arctan λᵢ(coefficientSymmetricPart M)` of a real `n × n`
matrix `M`. -/
@[expose] def lagrangianPhase (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, Real.arctan ((isHermitian_coefficientSymmetricPart M).eigenvalues₀ i)

theorem lagrangianPhase_def (M : Matrix (Fin n) (Fin n) ℝ) :
    lagrangianPhase M =
      ∑ i, Real.arctan ((isHermitian_coefficientSymmetricPart M).eigenvalues₀ i) := rfl

private lemma eigenvalues₀_eq_of_charpoly_eq {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hcp : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ :=
  List.ofFn_injective (by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hcp])

/-- On any symmetric matrix `M`, `lagrangianPhase M = ∑ i, Real.arctan (hM.eigenvalues₀ i)`. -/
theorem lagrangianPhase_eq_sum_eigenvalues₀ {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    lagrangianPhase M = ∑ i, Real.arctan (hM.eigenvalues₀ i) := by
  rw [lagrangianPhase_def,
    eigenvalues₀_eq_of_charpoly_eq (isHermitian_coefficientSymmetricPart M) hM
      (congr_arg Matrix.charpoly (coefficientSymmetricPart_eq_self_of_isHermitian hM))]

/-- On symmetric `M`, `lagrangianPhase M = ∑ i : Fin n, Real.arctan (hM.eigenvalues i)`. -/
theorem lagrangianPhase_eq_sum_eigenvalues {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    lagrangianPhase M = ∑ i : Fin n, Real.arctan (hM.eigenvalues i) := by
  rw [lagrangianPhase_eq_sum_eigenvalues₀ hM]
  exact ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.sum_comp
    (fun j ↦ Real.arctan (hM.eigenvalues₀ j))).symm

/-- `lagrangianPhase` is invariant under replacing `M` by `coefficientSymmetricPart M`. -/
@[simp] theorem lagrangianPhase_coefficientSymmetricPart (M : Matrix (Fin n) (Fin n) ℝ) :
    lagrangianPhase (coefficientSymmetricPart M) = lagrangianPhase M :=
  lagrangianPhase_eq_sum_eigenvalues₀ (isHermitian_coefficientSymmetricPart M)

/-- The Lagrangian phase of a diagonal matrix `diagonal d` is `∑ i, Real.arctan (d i)`. -/
@[simp] theorem lagrangianPhase_diagonal (d : Fin n → ℝ) :
    lagrangianPhase (diagonal d) = ∑ i : Fin n, Real.arctan (d i) := by
  set hD : (diagonal d).IsHermitian := isHermitian_diagonal d
  rw [lagrangianPhase_eq_sum_eigenvalues hD]
  have h1 : (diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [charpoly_diagonal, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have h2 : (diagonal d).charpoly.roots = Multiset.map hD.eigenvalues Finset.univ.val := by
    simpa [Function.comp_def] using hD.roots_charpoly_eq_eigenvalues
  simpa [Finset.sum, Multiset.map_map, Function.comp_def] using
    congr_arg (fun m : Multiset ℝ ↦ (m.map Real.arctan).sum) (h2.symm.trans h1)

/-- The Lagrangian phase of the zero matrix vanishes. -/
@[simp] theorem lagrangianPhase_zero : lagrangianPhase (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [← diagonal_zero, lagrangianPhase_diagonal]; simp

/-- The Lagrangian phase of `c • 1` is `n * Real.arctan c`. -/
theorem lagrangianPhase_smul_one (c : ℝ) :
    lagrangianPhase (c • (1 : Matrix (Fin n) (Fin n) ℝ)) = (n : ℝ) * Real.arctan c := by
  have hdiag : c • (1 : Matrix (Fin n) (Fin n) ℝ) = diagonal (fun _ ↦ c) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.smul_apply, hij]
  rw [hdiag, lagrangianPhase_diagonal]; simp

/-- The Lagrangian phase of the identity matrix `1` is `n * (Real.pi / 4)`. -/
theorem lagrangianPhase_one :
    lagrangianPhase (1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) * (Real.pi / 4) := by
  simpa [one_smul, Real.arctan_one] using lagrangianPhase_smul_one (n := n) 1

/-- Orthogonal conjugation invariance: if `Q * Qᵀ = 1`, then
`lagrangianPhase (Q * M * Qᵀ) = lagrangianPhase M`. -/
theorem lagrangianPhase_conj_orthogonal (M Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q * Qᵀ = 1) :
    lagrangianPhase (Q * M * Qᵀ) = lagrangianPhase M := by
  have hsym_def : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      coefficientSymmetricPart A = (1 / 2 : ℝ) • (A + Aᵀ) := fun A ↦ by
    ext i j; simp [coefficientSymmetricPart_apply]; ring
  have hsym : coefficientSymmetricPart (Q * M * Qᵀ) = Q * coefficientSymmetricPart M * Qᵀ := by
    simp only [hsym_def, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_add, ← Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [← lagrangianPhase_coefficientSymmetricPart (Q * M * Qᵀ), hsym,
    ← lagrangianPhase_coefficientSymmetricPart M]
  set S := coefficientSymmetricPart M
  have hS : S.IsHermitian := isHermitian_coefficientSymmetricPart M
  have hST : Sᵀ = S := Matrix.isHermitian_iff_isSymm.mp hS
  have hQSQ : (Q * S * Qᵀ).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; change (Q * S * Qᵀ)ᵀ = Q * S * Qᵀ
    simp [transpose_mul, transpose_transpose, Matrix.mul_assoc, hST]
  rw [lagrangianPhase_eq_sum_eigenvalues₀ hQSQ, lagrangianPhase_eq_sum_eigenvalues₀ hS,
    eigenvalues₀_eq_of_charpoly_eq hQSQ hS (by
      rw [Matrix.charpoly_mul_comm (Q * S) Qᵀ, ← Matrix.mul_assoc, mul_eq_one_comm.mp hQ, one_mul])]

/-- Oddness of `lagrangianPhase`: `lagrangianPhase (-M) = -lagrangianPhase M`. -/
theorem lagrangianPhase_neg (M : Matrix (Fin n) (Fin n) ℝ) :
    lagrangianPhase (-M) = -lagrangianPhase M := by
  rw [← lagrangianPhase_coefficientSymmetricPart (-M), coefficientSymmetricPart_neg,
    ← lagrangianPhase_coefficientSymmetricPart M]
  set S := coefficientSymmetricPart M
  have hS : S.IsHermitian := isHermitian_coefficientSymmetricPart M
  let U : Matrix (Fin n) (Fin n) ℝ := ↑hS.eigenvectorUnitary
  have hUU : U * Uᵀ = 1 := by
    simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hS.eigenvectorUnitary.prop
  have hspec : S = U * diagonal hS.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hS.spectral_theorem
  have hneg : -S = U * diagonal (-hS.eigenvalues) * Uᵀ := by
    have hd : diagonal (-hS.eigenvalues) = -diagonal hS.eigenvalues := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_neg, Matrix.neg_mul, ← hspec]
  rw [hneg, lagrangianPhase_conj_orthogonal _ U hUU, lagrangianPhase_diagonal,
    lagrangianPhase_eq_sum_eigenvalues hS, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.arctan_neg]

/-- Strict upper range bound: for `0 < n`, `lagrangianPhase M < n * (π / 2)`. -/
theorem lagrangianPhase_lt_mul_pi_div_two (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    lagrangianPhase M < (n : ℝ) * (Real.pi / 2) := by
  have : Nonempty (Fin (Fintype.card (Fin n))) := Fin.pos_iff_nonempty.mp (by simpa using hn)
  rw [lagrangianPhase_def]
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun _ _ ↦
    Real.arctan_lt_pi_div_two _).trans_eq (by simp)

/-- Strict lower range bound: for `0 < n`, `-(n * (π / 2)) < lagrangianPhase M`. -/
theorem neg_mul_pi_div_two_lt_lagrangianPhase (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) :
    -((n : ℝ) * (Real.pi / 2)) < lagrangianPhase M := by
  have h := lagrangianPhase_lt_mul_pi_div_two hn (-M); rw [lagrangianPhase_neg] at h; linarith

private lemma continuous_eigenvalues₀_coefficientSymmetricPart (i : Fin (Fintype.card (Fin n))) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      (isHermitian_coefficientSymmetricPart M).eigenvalues₀ i) := by
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 i
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    refine continuous_iff_continuousAt.mpr fun M ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have heta : 0 < ε / (2 * (n : ℝ)) := div_pos hε (mul_pos zero_lt_two hn_pos)
    have hball : ∀ᶠ N : Matrix (Fin n) (Fin n) ℝ in 𝓝 M,
        ∀ p q : Fin n, ‖coefficientSymmetricPart M p q -
          coefficientSymmetricPart N p q‖ ≤ ε / (2 * (n : ℝ)) := by
      rw [Filter.eventually_all]; intro p; rw [Filter.eventually_all]; intro q
      have hcpq : Continuous (fun N ↦
          ‖coefficientSymmetricPart M p q - coefficientSymmetricPart N p q‖) :=
        (continuous_const.sub (((continuous_apply q).comp (continuous_apply p)).comp
          continuous_coefficientSymmetricPart)).norm
      exact (hcpq.tendsto M).eventually (gt_mem_nhds (by simpa using heta)) |>.mono
        fun _ hN ↦ le_of_lt hN
    filter_upwards [hball] with N hentry
    have hweyl := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_entry_le
      (isHermitian_coefficientSymmetricPart M) (isHermitian_coefficientSymmetricPart N)
      hentry i
    rw [Real.dist_eq, abs_sub_comm]
    have hmul : (Fintype.card (Fin n) : ℝ) * (ε / (2 * (n : ℝ))) = ε / 2 := by
      rw [Fintype.card_fin]; field_simp [ne_of_gt hn_pos]
    linarith [hweyl.trans_eq hmul]

/-- Continuity of `lagrangianPhase` on `Matrix (Fin n) (Fin n) ℝ`. -/
@[fun_prop] theorem continuous_lagrangianPhase :
    Continuous (lagrangianPhase : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  unfold lagrangianPhase
  have : ∀ i : Fin (Fintype.card (Fin n)), Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      Real.arctan ((isHermitian_coefficientSymmetricPart M).eigenvalues₀ i)) :=
    fun i ↦ Real.continuous_arctan.comp (continuous_eigenvalues₀_coefficientSymmetricPart i)
  fun_prop

end BasicOperator

/-! ### 2. Strict Loewner Monotonicity -/

section Monotonicity

variable {n : ℕ}

private lemma eigenvalues₀_mono_of_posSemidef_sub {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef)
    (i : Fin (Fintype.card (Fin n))) : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  simp only [Matrix.IsHermitian.eigenvalues₀]
  refine LinearMap.IsSymmetric.eigenvalue_mono (isSymmetric_toEuclideanLin_iff.mpr hA)
    (isSymmetric_toEuclideanLin_iff.mpr hB) finrank_euclideanSpace (fun x ↦ ?_) i
  have hquad : 0 ≤ dotProduct (star x.ofLp) ((B - A) *ᵥ x.ofLp) := by
    simpa using hBA.re_dotProduct_nonneg x.ofLp
  have hexp : @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (B.toEuclideanLin x) x -
      @inner ℝ (EuclideanSpace ℝ (Fin n)) _ (A.toEuclideanLin x) x =
      dotProduct (star x.ofLp) ((B - A) *ᵥ x.ofLp) := by
    simp [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, sub_mulVec, dotProduct_sub]
  simp only [RCLike.re_to_real]; linarith

/-- Degenerate Loewner monotonicity: if `A` and `B` are symmetric and `B - A` is positive
semidefinite, then `lagrangianPhase A ≤ lagrangianPhase B`. -/
theorem lagrangianPhase_le_of_posSemidef_sub {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) :
    lagrangianPhase A ≤ lagrangianPhase B := by
  rw [lagrangianPhase_eq_sum_eigenvalues₀ hA, lagrangianPhase_eq_sum_eigenvalues₀ hB]
  exact Finset.sum_le_sum fun i _ ↦
    Real.arctan_mono (eigenvalues₀_mono_of_posSemidef_sub hA hB hBA i)

/-- Strict Loewner monotonicity: if `A` and `B` are symmetric, `B - A` is positive semidefinite,
and `A ≠ B`, then `lagrangianPhase A < lagrangianPhase B`. -/
theorem lagrangianPhase_lt_of_posSemidef_sub_ne {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) (hne : A ≠ B) :
    lagrangianPhase A < lagrangianPhase B := by
  refine lt_of_le_of_ne (lagrangianPhase_le_of_posSemidef_sub hA hB hBA) fun hEq ↦ ?_
  rw [lagrangianPhase_eq_sum_eigenvalues₀ hA, lagrangianPhase_eq_sum_eigenvalues₀ hB] at hEq
  have hsub : ∑ i, (Real.arctan (hB.eigenvalues₀ i) - Real.arctan (hA.eigenvalues₀ i)) = 0 := by
    rw [Finset.sum_sub_distrib, hEq, sub_self]
  have heig0 : hA.eigenvalues₀ = hB.eigenvalues₀ := funext fun i ↦ Real.arctan_injective (by
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr
      (Real.arctan_mono (eigenvalues₀_mono_of_posSemidef_sub hA hB hBA j))).mp hsub i
      (Finset.mem_univ i)])
  have heig : hA.eigenvalues = hB.eigenvalues := funext fun i ↦ congr_fun heig0
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i)
  have htr : (B - A).trace = 0 := by
    rw [trace_sub, hB.trace_eq_sum_eigenvalues, hA.trace_eq_sum_eigenvalues, heig, sub_self]
  exact hne (sub_eq_zero.mp (hBA.trace_eq_zero_iff.mp htr)).symm

private lemma isHermitian_smul_one (c : ℝ) : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  by_cases hij : i = j <;> simp [transpose_apply, Matrix.smul_apply, hij, eq_comm]

private lemma posSemidef_smul_one {c : ℝ} (hc : 0 ≤ c) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_smul_one c) fun v ↦ ?_
  rw [smul_mulVec, dotProduct_smul, one_mulVec, smul_eq_mul]
  exact mul_nonneg hc (Finset.sum_nonneg fun _ _ ↦ by simpa [star_trivial] using mul_self_nonneg _)

/-- Adding a positive scalar multiple of the identity strictly increases `lagrangianPhase` in
positive dimension (`0 < n`, `0 < ε`). -/
theorem lagrangianPhase_lt_add_smul_one (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    lagrangianPhase M < lagrangianPhase (M + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hsymAdd : coefficientSymmetricPart (M + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      coefficientSymmetricPart M + ε • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [coefficientSymmetricPart_add, coefficientSymmetricPart_smul,
      coefficientSymmetricPart_eq_self_of_isHermitian isHermitian_one]
  rw [← lagrangianPhase_coefficientSymmetricPart M,
    ← lagrangianPhase_coefficientSymmetricPart (M + ε • 1), hsymAdd]
  have hpsd : ((coefficientSymmetricPart M + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) -
      coefficientSymmetricPart M).PosSemidef := by
    rw [add_sub_cancel_left]; exact posSemidef_smul_one hε.le
  have hne : coefficientSymmetricPart M ≠
      coefficientSymmetricPart M + ε • (1 : Matrix (Fin n) (Fin n) ℝ) := fun hEq ↦ by
    have hentry := congr_fun₂ hEq ⟨0, hn⟩ ⟨0, hn⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at hentry
    linarith
  exact lagrangianPhase_lt_of_posSemidef_sub_ne (isHermitian_coefficientSymmetricPart M)
    ((isHermitian_coefficientSymmetricPart M).add (isHermitian_smul_one ε)) hpsd hne

end Monotonicity

/-! ### 3. Complex Determinant Factorization and Special Lagrangian Identity -/

section SpecialLagrangian

variable {n : ℕ}

private lemma isHermitian_map_ofReal {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (M.map Complex.ofReal).IsHermitian := by
  ext i j
  have hij : M j i = M i j := by
    simpa [transpose_apply] using congr_fun₂ (Matrix.isHermitian_iff_isSymm.mp hM) i j
  simp [conjTranspose_apply, hij]

private lemma eigenvalues_map_ofReal {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (isHermitian_map_ofReal hM).eigenvalues = hM.eigenvalues := by
  set hMC := isHermitian_map_ofReal hM
  have hcp : (M.map Complex.ofReal).charpoly = M.charpoly.map (algebraMap ℝ ℂ) := by
    simpa [RingHom.mapMatrix_apply] using M.charpoly_map (algebraMap ℝ ℂ)
  have hroots : (M.map Complex.ofReal).charpoly.roots.map RCLike.re =
      M.charpoly.roots.map RCLike.re := by
    rw [hcp, hM.splits_charpoly.roots_map (algebraMap ℝ ℂ), Multiset.map_map]; rfl
  have heq0 : hMC.eigenvalues₀ = hM.eigenvalues₀ := List.ofFn_injective (by
    rw [← hMC.sort_roots_charpoly_eq_eigenvalues₀, ← hM.sort_roots_charpoly_eq_eigenvalues₀,
      hroots])
  exact funext fun i ↦ congr_fun heq0
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i)

/-- Eigenvalue factorization of `det (1 + I • M.map Complex.ofReal)` for symmetric `M`. -/
theorem det_one_add_I_smul_eq_prod_eigenvalues {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    (1 + Complex.I • M.map Complex.ofReal).det =
      ∏ i : Fin n, (1 + Complex.I * (hM.eigenvalues i : ℂ)) := by
  have hsub : (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • M.map Complex.ofReal =
      1 - (-Complex.I) • M.map Complex.ofReal := by rw [neg_smul, sub_neg_eq_add]
  rw [hsub, (isHermitian_map_ofReal hM).det_one_sub_smul (-Complex.I), eigenvalues_map_ofReal hM]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

private lemma one_add_I_mul_eq_sqrt_mul_exp (x : ℝ) :
    (1 : ℂ) + Complex.I * (x : ℂ) =
      (Real.sqrt (1 + x ^ 2) : ℂ) * Complex.exp (Complex.I * (Real.arctan x : ℂ)) := by
  have hne : (Real.sqrt (1 + x ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
  have hexp : Complex.exp (Complex.I * (Real.arctan x : ℂ)) =
      (Real.cos (Real.arctan x) : ℂ) + Complex.I * (Real.sin (Real.arctan x) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      mul_comm _ Complex.I]
  rw [hexp, Real.cos_arctan, Real.sin_arctan]; push_cast; field_simp [hne]

/-- Polar factorization `det (1 + I • M_ℂ) = (∏ i, √(1 + λᵢ²)) * exp (I * lagrangianPhase M)`. -/
theorem det_one_add_I_smul_eq_norm_mul_exp {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (1 + Complex.I • M.map Complex.ofReal).det =
      ((∏ i : Fin n, Real.sqrt (1 + hM.eigenvalues i ^ 2) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (lagrangianPhase M : ℂ)) := by
  rw [det_one_add_I_smul_eq_prod_eigenvalues hM, lagrangianPhase_eq_sum_eigenvalues hM]
  have hprod : ∏ i : Fin n, ((1 : ℂ) + Complex.I * (hM.eigenvalues i : ℂ)) =
      ∏ i : Fin n, ((Real.sqrt (1 + hM.eigenvalues i ^ 2) : ℂ) *
        Complex.exp (Complex.I * (Real.arctan (hM.eigenvalues i) : ℂ))) :=
    Finset.prod_congr rfl fun i _ ↦ one_add_I_mul_eq_sqrt_mul_exp (hM.eigenvalues i)
  rw [hprod, Finset.prod_mul_distrib, ← Complex.exp_sum]; push_cast; rw [Finset.mul_sum]

/-- `det (1 + I • M.map Complex.ofReal) ≠ 0` for every real symmetric matrix `M`. -/
theorem det_one_add_I_smul_ne_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (1 + Complex.I • M.map Complex.ofReal).det ≠ 0 := by
  rw [det_one_add_I_smul_eq_norm_mul_exp hM]
  have hprod_pos : 0 < ∏ i : Fin n, Real.sqrt (1 + hM.eigenvalues i ^ 2) :=
    Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (by positivity)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hprod_pos)) (Complex.exp_ne_zero _)

private lemma det_one_add_I_smul_eq_sum_powersetCard {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    (1 + Complex.I • M.map Complex.ofReal).det =
      ∑ m ∈ Finset.range (n + 1), Complex.I ^ m *
        ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
          ∏ i ∈ S, hM.eigenvalues i : ℝ) : ℂ) := by
  rw [det_one_add_I_smul_eq_prod_eigenvalues hM, Finset.prod_one_add, Finset.sum_powerset,
    show (Finset.univ : Finset (Fin n)).card + 1 = n + 1 by simp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S hS ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]

/-- Elementary-symmetric-polynomial expansion of `Re det(1 + I • M.map Complex.ofReal)` for a
symmetric matrix `M` over even-sized subsets `Finset.powersetCard (2 * k)`. -/
theorem re_det_one_add_I_smul {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (1 + Complex.I • M.map Complex.ofReal).det.re =
      ∑ k ∈ Finset.range (n / 2 + 1), (-1 : ℝ) ^ k *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * k),
          ∏ i ∈ S, hM.eigenvalues i := by
  rw [det_one_add_I_smul_eq_sum_powersetCard hM, Complex.re_sum]
  set esym : ℕ → ℝ := fun m ↦
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ i ∈ S, hM.eigenvalues i
  trans ∑ m ∈ (Finset.range (n + 1)).filter Even, (Complex.I ^ m * (esym m : ℂ)).re
  · symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
    obtain ⟨k, rfl⟩ : Odd m :=
      Nat.not_even_iff_odd.mp fun he ↦ hnot (Finset.mem_filter.mpr ⟨hm, he⟩)
    have hneg : ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by norm_cast
    rw [pow_add, pow_mul, Complex.I_sq, pow_one, hneg, mul_comm _ Complex.I, mul_assoc,
      ← Complex.ofReal_mul, Complex.I_mul_re, Complex.ofReal_im, neg_zero]
  · refine Finset.sum_nbij' (· / 2) (2 * ·)
      (fun m hm ↦ by rw [Finset.mem_filter, Finset.mem_range] at hm; rw [Finset.mem_range]; omega)
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, ⟨k, by ring⟩⟩)
      (fun m hm ↦ by obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp hm; omega)
      (fun _ _ ↦ by omega) fun m hm ↦ ?_
    obtain ⟨_, k, hk⟩ := Finset.mem_filter.mp hm; obtain rfl : m = 2 * k := by omega
    rw [show 2 * k / 2 = k by omega, pow_mul, Complex.I_sq]; norm_cast

/-- Elementary-symmetric-polynomial expansion of `Im det(1 + I • M.map Complex.ofReal)` for a
symmetric matrix `M` over odd-sized subsets `Finset.powersetCard (2 * k + 1)`. -/
theorem im_det_one_add_I_smul {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    (1 + Complex.I • M.map Complex.ofReal).det.im =
      ∑ k ∈ Finset.range ((n + 1) / 2), (-1 : ℝ) ^ k *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * k + 1),
          ∏ i ∈ S, hM.eigenvalues i := by
  rw [det_one_add_I_smul_eq_sum_powersetCard hM, Complex.im_sum]
  set esym : ℕ → ℝ := fun m ↦
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∏ i ∈ S, hM.eigenvalues i
  trans ∑ m ∈ (Finset.range (n + 1)).filter Odd, (Complex.I ^ m * (esym m : ℂ)).im
  · symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
    obtain ⟨k, hk⟩ : Even m :=
      Nat.not_odd_iff_even.mp fun ho ↦ hnot (Finset.mem_filter.mpr ⟨hm, ho⟩)
    obtain rfl : m = 2 * k := by omega
    rw [pow_mul, Complex.I_sq]; norm_cast
  · refine Finset.sum_nbij' (· / 2) (fun k ↦ 2 * k + 1)
      (fun m hm ↦ by
        obtain ⟨hlt, k, rfl⟩ := Finset.mem_filter.mp hm; rw [Finset.mem_range] at hlt ⊢; omega)
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, ⟨k, rfl⟩⟩)
      (fun m hm ↦ by obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp hm; omega)
      (fun _ _ ↦ by omega) fun m hm ↦ ?_
    obtain ⟨_, k, rfl⟩ := Finset.mem_filter.mp hm
    have hneg : ((-1 : ℂ) ^ k) = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by norm_cast
    rw [show (2 * k + 1) / 2 = k by omega, pow_add, pow_mul, Complex.I_sq, pow_one, hneg,
      mul_comm _ Complex.I, mul_assoc, ← Complex.ofReal_mul, Complex.I_mul_im, Complex.ofReal_re]

/-- **Special Lagrangian polynomial phase characterization**: for symmetric `M` and `c : ℝ`,
`cos c * Im det(1 + I • M_ℂ) - sin c * Re det(1 + I • M_ℂ) = 0 ↔ ∃ k : ℤ, lagrangianPhase M - c =
k * π`. -/
theorem specialLagrangian_eq_zero_iff_exists_int_mul_pi {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (c : ℝ) :
    Real.cos c * (1 + Complex.I • M.map Complex.ofReal).det.im -
        Real.sin c * (1 + Complex.I • M.map Complex.ofReal).det.re = 0 ↔
      ∃ k : ℤ, lagrangianPhase M - c = (k : ℝ) * Real.pi := by
  set R : ℝ := ∏ i : Fin n, Real.sqrt (1 + hM.eigenvalues i ^ 2)
  have hR_pos : 0 < R := Finset.prod_pos fun i _ ↦ Real.sqrt_pos.mpr (by positivity)
  have hexp : Complex.exp (Complex.I * (lagrangianPhase M : ℂ)) =
      (Real.cos (lagrangianPhase M) : ℂ) + Complex.I * (Real.sin (lagrangianPhase M) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      mul_comm _ Complex.I]
  have hdet : (1 + Complex.I • M.map Complex.ofReal).det =
      ((R * Real.cos (lagrangianPhase M) : ℝ) : ℂ) +
        Complex.I * ((R * Real.sin (lagrangianPhase M) : ℝ) : ℂ) := by
    rw [det_one_add_I_smul_eq_norm_mul_exp hM]
    change (R : ℂ) * Complex.exp (Complex.I * (lagrangianPhase M : ℂ)) = _
    rw [hexp, Complex.ofReal_mul, Complex.ofReal_mul]; ring
  have hlhs : Real.cos c * (1 + Complex.I • M.map Complex.ofReal).det.im -
      Real.sin c * (1 + Complex.I • M.map Complex.ofReal).det.re =
      R * Real.sin (lagrangianPhase M - c) := by
    rw [hdet, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_mul_re, Complex.I_mul_im, Complex.ofReal_re, Complex.ofReal_im, Real.sin_sub]; ring
  rw [hlhs, mul_eq_zero, or_iff_right (ne_of_gt hR_pos), Real.sin_eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- If `lagrangianPhase M = c` for symmetric `M`, then
`cos c * Im det(1 + I • M_ℂ) - sin c * Re det(1 + I • M_ℂ) = 0`. -/
theorem specialLagrangian_eq_zero_of_lagrangianPhase_eq {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {c : ℝ} (hc : lagrangianPhase M = c) :
    Real.cos c * (1 + Complex.I • M.map Complex.ofReal).det.im -
      Real.sin c * (1 + Complex.I • M.map Complex.ofReal).det.re = 0 :=
  (specialLagrangian_eq_zero_iff_exists_int_mul_pi hM c).mpr ⟨0, by simp [hc]⟩

end SpecialLagrangian

/-! ### 4. Critical and Supercritical Phase Algebraic Lemmas -/

section CriticalPhaseAlgebra

variable {n : ℕ}

private lemma sum_arctan_erase_two_le (lam : Fin n → ℝ) {k j : Fin n} (hjk : j ≠ k) :
    ∑ i : Fin n, Real.arctan (lam i) ≤
      Real.arctan (lam k) + Real.arctan (lam j) + ((n : ℝ) - 2) * (Real.pi / 2) := by
  have hk_mem : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
  have hj_mem : j ∈ (Finset.univ : Finset (Fin n)).erase k :=
    Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt; interval_cases n
    · exact Fin.elim0 k
    · exact hjk (Subsingleton.elim j k)
  have hnat : ((Finset.univ.erase k).erase j).card = n - 2 := by
    rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem hk_mem, Finset.card_fin]; omega
  have hrest_le : ∑ i ∈ (Finset.univ.erase k).erase j, Real.arctan (lam i) ≤
      ((n : ℝ) - 2) * (Real.pi / 2) :=
    (Finset.sum_le_sum fun i _ ↦ le_of_lt (Real.arctan_lt_pi_div_two (lam i))).trans_eq
      (by simp [hnat, Nat.cast_sub hn2])
  linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun i ↦ Real.arctan (lam i)) hk_mem,
    Finset.add_sum_erase ((Finset.univ : Finset (Fin n)).erase k)
    (fun i ↦ Real.arctan (lam i)) hj_mem]

/-- **Critical phase dominance**: if `∑ i, arctan (lam i) ≥ (n - 2) * (π / 2)` and `lam k < 0`,
then `0 < |lam k| ∧ |lam k| ≤ lam j` for every `j ≠ k`. -/
theorem le_of_critical_phase_of_neg {lam : Fin n → ℝ}
    (hcrit : ((n : ℝ) - 2) * (Real.pi / 2) ≤ ∑ i : Fin n, Real.arctan (lam i))
    {k j : Fin n} (hk : lam k < 0) (hjk : j ≠ k) :
    0 < |lam k| ∧ |lam k| ≤ lam j := by
  have harc : Real.arctan (-lam k) ≤ Real.arctan (lam j) := by
    rw [Real.arctan_neg]; linarith [sum_arctan_erase_two_le lam hjk]
  rw [abs_of_neg hk]; exact ⟨by linarith, Real.arctan_le_arctan_iff.mp harc⟩

/-- **Supercritical strict dominance**: if `(n - 2) * (π / 2) < ∑ i, arctan (lam i)` and
`lam k < 0`, then `0 < |lam k| ∧ |lam k| < lam j` for every `j ≠ k`. -/
theorem lt_of_supercritical_phase_of_neg {lam : Fin n → ℝ}
    (hsup : ((n : ℝ) - 2) * (Real.pi / 2) < ∑ i : Fin n, Real.arctan (lam i))
    {k j : Fin n} (hk : lam k < 0) (hjk : j ≠ k) :
    0 < |lam k| ∧ |lam k| < lam j := by
  have harc : Real.arctan (-lam k) < Real.arctan (lam j) := by
    rw [Real.arctan_neg]; linarith [sum_arctan_erase_two_le lam hjk]
  rw [abs_of_neg hk]; exact ⟨by linarith, Real.arctan_lt_arctan_iff.mp harc⟩

/-- **Critical phase excess bound**: for all `n : ℕ` and `lam : Fin n → ℝ`, if `lam k < 0`, then
`∑ i, Real.arctan (lam i) - ((n : ℝ) - 2) * (Real.pi / 2) < 1 / |lam k|`. -/
theorem critical_phase_sub_lt_inv_abs {lam : Fin n → ℝ} {k : Fin n} (hk : lam k < 0) :
    ∑ i : Fin n, Real.arctan (lam i) - ((n : ℝ) - 2) * (Real.pi / 2) < 1 / |lam k| := by
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos k)
  have hrest : ∑ i ∈ Finset.univ.erase k, Real.arctan (lam i) ≤ ((n : ℝ) - 1) * (Real.pi / 2) :=
    (Finset.sum_le_sum fun i _ ↦ le_of_lt (Real.arctan_lt_pi_div_two (lam i))).trans_eq
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ k), Nat.cast_sub hn1])
  have ha_pos : 0 < |lam k| := abs_pos.mpr (ne_of_lt hk)
  have harc_k : Real.arctan (lam k) = -Real.arctan |lam k| := by
    rw [abs_of_neg hk, Real.arctan_neg, neg_neg]
  rw [one_div]
  linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun i ↦ Real.arctan (lam i))
    (Finset.mem_univ k), Real.arctan_inv_of_pos ha_pos, Real.arctan_lt_self (inv_pos.mpr ha_pos)]

/-- **Critical phase sum nonnegativity**: for `2 ≤ n`, if
`((n : ℝ) - 2) * (Real.pi / 2) ≤ ∑ i, Real.arctan (lam i)`, then `0 ≤ ∑ i, lam i`. -/
theorem sum_nonneg_of_critical_phase (hn : 2 ≤ n) {lam : Fin n → ℝ}
    (hcrit : ((n : ℝ) - 2) * (Real.pi / 2) ≤ ∑ i : Fin n, Real.arctan (lam i)) :
    0 ≤ ∑ i : Fin n, lam i := by
  by_cases hall : ∀ i : Fin n, 0 ≤ lam i
  · exact Finset.sum_nonneg fun i _ ↦ hall i
  · push Not at hall; obtain ⟨k, hk⟩ := hall
    have hcard : (1 : ℝ) ≤ ((Finset.univ.erase k).card : ℝ) := by
      exact_mod_cast (show 1 ≤ (Finset.univ.erase k).card by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega)
    have hsum_ge : ((Finset.univ.erase k).card : ℝ) * (-lam k) ≤ ∑ j ∈ Finset.univ.erase k, lam j :=
      (by simp : ((Finset.univ.erase k).card : ℝ) * (-lam k) =
        ∑ _j ∈ Finset.univ.erase k, (-lam k)).trans_le (Finset.sum_le_sum fun j hj ↦ by
          have hd := (le_of_critical_phase_of_neg hcrit hk (Finset.mem_erase.mp hj).1).2
          rwa [abs_of_neg hk] at hd)
    have hrest : -lam k ≤ ∑ j ∈ Finset.univ.erase k, lam j := by nlinarith
    linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin n)) lam (Finset.mem_univ k)]

private lemma monotoneOn_sub_arctan_Ici :
    MonotoneOn (fun x : ℝ ↦ x - Real.arctan x) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_id.sub Real.continuous_arctan).continuousOn
    (differentiable_id.sub Real.differentiable_arctan).differentiableOn fun x _ ↦ ?_
  have hd : HasDerivAt (fun t : ℝ ↦ t - Real.arctan t) (1 - (1 + x ^ 2)⁻¹) x :=
    (hasDerivAt_id x).sub (Real.hasDerivAt_arctan' x)
  rw [hd.deriv]; linarith [inv_le_one_of_one_le₀ (by nlinarith : (1 : ℝ) ≤ 1 + x ^ 2)]

/-- **Planar phase-to-sum inequality** (`n = 2`): if `0 ≤ arctan a + arctan b`, then
`arctan a + arctan b ≤ a + b`. -/
theorem sum_ge_phase_of_two_nonneg {a b : ℝ} (hnonneg : 0 ≤ Real.arctan a + Real.arctan b) :
    Real.arctan a + Real.arctan b ≤ a + b := by
  have haux : ∀ {x y : ℝ}, x < 0 → 0 ≤ Real.arctan x + Real.arctan y →
      Real.arctan x + Real.arctan y ≤ x + y := fun {x y} hx hsum ↦ by
    have hle : -x ≤ y := Real.arctan_le_arctan_iff.mp (by rw [Real.arctan_neg]; linarith)
    have hmono := monotoneOn_sub_arctan_Ici (Set.mem_Ici.mpr (by linarith))
      (Set.mem_Ici.mpr (by linarith)) hle
    have hx_arc := Real.arctan_le_self (by linarith : 0 ≤ -x)
    simp only [Real.arctan_neg] at hx_arc hmono ⊢; linarith
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · linarith [Real.arctan_le_self ha, Real.arctan_le_self hb]
    · push Not at hb; linarith [haux hb (by linarith : 0 ≤ Real.arctan b + Real.arctan a)]
  · push Not at ha; exact haux ha hnonneg

private lemma concaveOn_arctan_Ici : ConcaveOn ℝ (Set.Ici 0) Real.arctan := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn ?_
  rw [Real.deriv_arctan]; intro x hx _ _ hxy; rw [interior_Ici] at hx
  have hx0 : 0 < x := hx
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

private lemma sum_compl_arctan_le_of_card_three {T : Finset (Fin n)} (hn : 3 ≤ n)
    (hT : T.card = 3) (lam : Fin n → ℝ) :
    ∑ i ∈ (Finset.univ : Finset (Fin n)) \ T, Real.arctan (lam i) ≤
      ((n : ℝ) - 3) * (Real.pi / 2) := by
  have hcard : (((Finset.univ : Finset (Fin n)) \ T).card : ℝ) = (n : ℝ) - 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_fin, hT, Nat.cast_sub hn]
    norm_num
  exact (Finset.sum_le_sum fun i _ ↦ le_of_lt (Real.arctan_lt_pi_div_two (lam i))).trans_eq
    (by simp [hcard])

/-- **Universal `1 / √3` sum bound** for `3 ≤ n`: if
`((n : ℝ) - 2) * (Real.pi / 2) ≤ ∑ i, Real.arctan (lam i)`, then `1 / Real.sqrt 3 ≤ ∑ i, lam i`. -/
theorem sum_ge_inv_sqrt_three_of_critical_phase (hn : 3 ≤ n) {lam : Fin n → ℝ}
    (hcrit : ((n : ℝ) - 2) * (Real.pi / 2) ≤ ∑ i : Fin n, Real.arctan (lam i)) :
    1 / Real.sqrt 3 ≤ ∑ i : Fin n, lam i := by
  by_cases hall : ∀ i : Fin n, 0 ≤ lam i
  · let T : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
    have hT_card : T.card = 3 := by
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
      simp [T, Finset.card_insert_of_notMem, h01, h02, h12]
    have hT_phase : Real.pi / 2 ≤ ∑ i ∈ T, Real.arctan (lam i) := by
      linarith [Finset.sum_sdiff (Finset.subset_univ T) (f := fun i ↦ Real.arctan (lam i)),
        sum_compl_arctan_le_of_card_three hn hT_card lam]
    have hjensen := concaveOn_arctan_Ici.le_map_sum (t := T) (w := fun _ ↦ (1 / 3 : ℝ))
      (p := lam) (fun _ _ ↦ by norm_num) (by simp [hT_card]) (fun i _ ↦ Set.mem_Ici.mpr (hall i))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have havg : (Real.sqrt 3)⁻¹ ≤ (1 / 3 : ℝ) * ∑ i ∈ T, lam i :=
      Real.arctan_le_arctan_iff.mp (by rw [Real.arctan_inv_sqrt_three]; linarith)
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 3 * (Real.sqrt 3)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hsq3_pos)
    have hsq2 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    exact (((div_le_iff₀ hsq3_pos).mpr (by nlinarith)).trans (by nlinarith)).trans
      (Finset.sum_le_univ_sum_of_nonneg hall)
  · push Not at hall; obtain ⟨k, hk⟩ := hall
    set a := -lam k
    have ha_pos : 0 < a := by linarith
    have hdom : ∀ j : Fin n, j ≠ k → a ≤ lam j := fun j hj ↦ by
      have hd := (le_of_critical_phase_of_neg hcrit hk hj).2; rwa [abs_of_neg hk] at hd
    by_cases ha_big : 1 / Real.sqrt 3 ≤ a
    · have hcard : (2 : ℝ) ≤ ((Finset.univ.erase k).card : ℝ) := by
        exact_mod_cast (show 2 ≤ (Finset.univ.erase k).card by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega)
      have hsum_ge : ((Finset.univ.erase k).card : ℝ) * a ≤ ∑ j ∈ Finset.univ.erase k, lam j :=
        (by simp : ((Finset.univ.erase k).card : ℝ) * a = ∑ _j ∈ Finset.univ.erase k, a).trans_le
          (Finset.sum_le_sum fun j hj ↦ hdom j (Finset.mem_erase.mp hj).1)
      have hrest : 2 * a ≤ ∑ j ∈ Finset.univ.erase k, lam j :=
        (mul_le_mul_of_nonneg_right hcard ha_pos.le).trans hsum_ge
      linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin n)) lam (Finset.mem_univ k)]
    · push Not at ha_big
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (show 1 < (Finset.univ.erase k).card by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]; omega)
      have huk : u ≠ k := (Finset.mem_erase.mp hu).1
      have hvk : v ≠ k := (Finset.mem_erase.mp hv).1
      let S3 : Finset (Fin n) := {k, u, v}
      have hS3_card : S3.card = 3 := by
        simp [S3, Finset.card_insert_of_notMem, huk.symm, hvk.symm, huv]
      have hS3_arc : ∑ i ∈ S3, Real.arctan (lam i) =
          Real.arctan (lam k) + Real.arctan (lam u) + Real.arctan (lam v) := by
        simp [S3, Finset.sum_insert, huk.symm, hvk.symm, huv, add_assoc]
      have hS3_lam : ∑ i ∈ S3, lam i = lam k + lam u + lam v := by
        simp [S3, Finset.sum_insert, huk.symm, hvk.symm, huv, add_assoc]
      have harc_a_pos : 0 < Real.arctan a := by simpa using Real.arctan_lt_arctan_iff.mpr ha_pos
      have harc_k_eq : Real.arctan (lam k) = -Real.arctan a := by
        rw [show lam k = -a by ring, Real.arctan_neg]
      have huv_phase : Real.pi / 2 < Real.arctan (lam u) + Real.arctan (lam v) := by
        linarith [Finset.sum_sdiff (Finset.subset_univ S3) (f := fun i ↦ Real.arctan (lam i)),
          sum_compl_arctan_le_of_card_three hn hS3_card lam]
      let T2 : Finset (Fin n) := {u, v}
      have hmid := concaveOn_arctan_Ici.le_map_sum (t := T2) (w := fun _ ↦ (1 / 2 : ℝ))
        (p := lam) (fun _ _ ↦ by norm_num) (by simp [T2, huv]) (fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with hi_eq | hmem
          · rw [hi_eq]; exact Set.mem_Ici.mpr (ha_pos.le.trans (hdom u huk))
          · rw [Finset.mem_singleton.mp hmem]; exact Set.mem_Ici.mpr (ha_pos.le.trans (hdom v hvk)))
      have hmid_exp : (1 / 2 : ℝ) * Real.arctan (lam u) + (1 / 2 : ℝ) * Real.arctan (lam v) ≤
          Real.arctan ((1 / 2 : ℝ) * lam u + (1 / 2 : ℝ) * lam v) := by
        simpa [T2, huv, smul_eq_mul] using hmid
      have huv_gt : 2 < lam u + lam v := by
        linarith [Real.arctan_lt_arctan_iff.mp
          (show Real.arctan 1 < Real.arctan ((1 / 2 : ℝ) * lam u + (1 / 2 : ℝ) * lam v) by
            rw [Real.arctan_one]; linarith)]
      have hcompl_nonneg : 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin n)) \ S3, lam i :=
        Finset.sum_nonneg fun i hi ↦ ha_pos.le.trans
          (hdom i fun hEq ↦ (Finset.mem_sdiff.mp hi).2 (by simp [S3, hEq]))
      have hinv_lt_one : 1 / Real.sqrt 3 < 1 := (div_lt_one (by positivity)).mpr
        (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
      linarith [Finset.sum_sdiff (Finset.subset_univ S3) (f := lam)]

/-- Matrix trace nonnegativity at and above the critical phase (`2 ≤ n`). -/
theorem trace_nonneg_of_critical_lagrangianPhase (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (hcrit : ((n : ℝ) - 2) * (Real.pi / 2) ≤ lagrangianPhase M) :
    0 ≤ M.trace := by
  rw [hM.trace_eq_sum_eigenvalues]; rw [lagrangianPhase_eq_sum_eigenvalues hM] at hcrit
  exact sum_nonneg_of_critical_phase hn hcrit

/-- Planar matrix trace dominance (`n = 2`): if `M` is symmetric and `0 ≤ lagrangianPhase M`, then
`lagrangianPhase M ≤ M.trace`. -/
theorem trace_ge_lagrangianPhase_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHermitian) (hnonneg : 0 ≤ lagrangianPhase M) :
    lagrangianPhase M ≤ M.trace := by
  rw [lagrangianPhase_eq_sum_eigenvalues hM, hM.trace_eq_sum_eigenvalues, Fin.sum_univ_two,
    Fin.sum_univ_two]
  rw [lagrangianPhase_eq_sum_eigenvalues hM, Fin.sum_univ_two] at hnonneg
  exact sum_ge_phase_of_two_nonneg hnonneg

/-- Universal `1 / √3` matrix trace lower bound at and above the critical phase (`3 ≤ n`). -/
theorem trace_ge_inv_sqrt_three_of_critical_lagrangianPhase (hn : 3 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hcrit : ((n : ℝ) - 2) * (Real.pi / 2) ≤ lagrangianPhase M) :
    1 / Real.sqrt 3 ≤ M.trace := by
  rw [hM.trace_eq_sum_eigenvalues]; rw [lagrangianPhase_eq_sum_eigenvalues hM] at hcrit
  exact sum_ge_inv_sqrt_three_of_critical_phase hn hcrit

/-- The coordinate Hessian matrix `coordHessianMatrix f x` of a `C²` scalar function is
Hermitian. -/
theorem hessianMatrix_isHermitian {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    (coordHessianMatrix f x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hessianMatrix hf)

end CriticalPhaseAlgebra

/-! ### 5. Classical Comparison Principle, Uniqueness, and Witnesses -/

section ComparisonPrinciple

variable {n : ℕ}

private lemma hessianMatrix_eq_fderiv_fderiv {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    coordHessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [coordHessianMatrix_apply, partialDeriv_apply, partialDeriv_def,
    fderiv_clm_apply hd (differentiableAt_const _)]; simp

private lemma hessianMatrix_add {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    coordHessianMatrix (fun y ↦ f y + g y) x = coordHessianMatrix f x + coordHessianMatrix g x := by
  ext i j
  have hev : partialDeriv j (fun y ↦ f y + g y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv j f y + partialDeriv j g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact partialDeriv_add j (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num))
  rw [coordHessianMatrix_apply, partialDeriv_congr_nhds i hev,
    partialDeriv_add i
      ((ContDiffAt.partialDeriv hf (m := 1) (by norm_num) j).differentiableAt (by norm_num))
      ((ContDiffAt.partialDeriv hg (m := 1) (by norm_num) j).differentiableAt (by norm_num)),
    Matrix.add_apply, coordHessianMatrix_apply, coordHessianMatrix_apply]

private lemma hessianMatrix_sub {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    coordHessianMatrix (fun y ↦ f y - g y) x = coordHessianMatrix f x - coordHessianMatrix g x := by
  ext i j
  have hev : partialDeriv j (fun y ↦ f y - g y) =ᶠ[𝓝 x]
      fun y ↦ partialDeriv j f y - partialDeriv j g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
    exact partialDeriv_sub j (hyf.differentiableAt (by norm_num))
      (hyg.differentiableAt (by norm_num))
  rw [coordHessianMatrix_apply, partialDeriv_congr_nhds i hev,
    partialDeriv_sub i
      ((ContDiffAt.partialDeriv hf (m := 1) (by norm_num) j).differentiableAt (by norm_num))
      ((ContDiffAt.partialDeriv hg (m := 1) (by norm_num) j).differentiableAt (by norm_num)),
    Matrix.sub_apply, coordHessianMatrix_apply, coordHessianMatrix_apply]

private lemma contDiff_half_mul_norm_sq (ε : ℝ) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ (ε / 2) * ‖y‖ ^ 2) := by
  rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ (ε / 2) * ‖y‖ ^ 2) =
      fun y ↦ (ε / 2) * ∑ k : Fin n, (y k) ^ 2 by
    ext y; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  exact contDiff_const.mul (ContDiff.sum fun k _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.pow 2)

private lemma partialDeriv_coord {d : ℕ} (k a : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    partialDeriv a (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) y = if a = k then (1 : ℝ) else 0 := by
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) y := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  rw [partialDeriv_apply, hproj.fderiv]
  change Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) k = if a = k then 1 else 0
  by_cases hak : a = k
  · subst hak; simp
  · simp [hak]

private lemma partialDeriv_coord_sq {d : ℕ} (k a : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    partialDeriv a (fun z : EuclideanSpace ℝ (Fin d) ↦ (z k) ^ 2) y =
      if a = k then 2 * y k else 0 := by
  have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) y := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hpow : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (z k) ^ 2)
      ((2 * y k) • EuclideanSpace.proj (𝕜 := ℝ) k) y := by simpa [nsmul_eq_mul] using hproj.pow 2
  rw [partialDeriv_apply, hpow.fderiv, smul_apply, smul_eq_mul]
  change (2 * y k) * Pi.single (M := fun _ ↦ ℝ) a (1 : ℝ) k = if a = k then 2 * y k else 0
  by_cases hak : a = k
  · subst hak; simp
  · simp [hak]

private lemma hessianMatrix_half_mul_norm_sq (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    coordHessianMatrix (fun y : EuclideanSpace ℝ (Fin n) ↦ (ε / 2) * ‖y‖ ^ 2) x =
      ε • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hpd1 : ∀ (j : Fin n) (y : EuclideanSpace ℝ (Fin n)),
      partialDeriv j (fun z : EuclideanSpace ℝ (Fin n) ↦ (ε / 2) * ‖z‖ ^ 2) y = ε • y j := by
    intro j y
    have hd_sq : ∀ k : Fin n, DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ (z k) ^ 2) y :=
      fun k ↦ ((EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt).pow 2
    rw [show (fun z : EuclideanSpace ℝ (Fin n) ↦ (ε / 2) * ‖z‖ ^ 2) =
          fun z ↦ (ε / 2) • ∑ k : Fin n, (z k) ^ 2 by
        ext z; rw [EuclideanSpace.norm_sq_eq, smul_eq_mul]; simp [Real.norm_eq_abs, sq_abs],
      partialDeriv_const_smul j (ε / 2) (DifferentiableAt.fun_sum fun k _ ↦ hd_sq k),
      partialDeriv_sum Finset.univ j (fun k _ ↦ hd_sq k)]
    have hsum_j : ∑ k : Fin n, partialDeriv j (fun z : EuclideanSpace ℝ (Fin n) ↦ (z k) ^ 2) y =
        2 * y j := by simp [partialDeriv_coord_sq]
    rw [hsum_j, smul_eq_mul, smul_eq_mul]; ring
  ext i j
  have hd_coord : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
  rw [coordHessianMatrix_apply, partialDeriv_congr_nhds i (Eventually.of_forall (hpd1 j)),
    partialDeriv_const_smul i ε hd_coord, partialDeriv_coord j i x,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]

private lemma posSemidef_neg_hessianMatrix_of_isLocalMax {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) :
    (-coordHessianMatrix f x).PosSemidef := by
  convert posSemidef_neg_fderiv_fderiv hf
    (TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax
      ((hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)) hmax) using 1
  ext i j; rw [Matrix.neg_apply, of_apply, hessianMatrix_eq_fderiv_fderiv hf i j]

/-- **Classical elliptic comparison principle** for the Lagrangian phase operator on a bounded open
domain `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`0 < n`). -/
theorem lagrangianPhase_comparison (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (hv_c2 : ContDiffOn ℝ 2 v Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hpde : ∀ x ∈ Ω,
      lagrangianPhase (coordHessianMatrix v x) ≤ lagrangianPhase (coordHessianMatrix u x))
    (hbdry : ∀ x ∈ frontier Ω, u x ≤ v x) : ∀ x ∈ closure Ω, u x ≤ v x := by
  intro x hx; obtain ⟨R, hR⟩ := hΩ_bdd.closure.exists_norm_le
  by_contra hlt; push Not at hlt
  set δ : ℝ := u x - v x
  have hR2_pos : 0 < R ^ 2 + 1 := by positivity
  set ε : ℝ := δ / (R ^ 2 + 1)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) hR2_pos
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (ε / 2) * ‖y‖ ^ 2
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (u y - v y) + q y
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ := hΩ_bdd.isCompact_closure.exists_isMaxOn ⟨x, hx⟩
    ((hu_cont.sub hv_cont).add (contDiff_half_mul_norm_sq ε).continuous.continuousOn)
  by_cases hx₀_in : x₀ ∈ Ω
  · have hu_at : ContDiffAt ℝ 2 u x₀ := hu_c2.contDiffAt (hΩ_open.mem_nhds hx₀_in)
    have hv_at : ContDiffAt ℝ 2 v x₀ := hv_c2.contDiffAt (hΩ_open.mem_nhds hx₀_in)
    have hq_at : ContDiffAt ℝ 2 q x₀ := (contDiff_half_mul_norm_sq ε).contDiffAt
    have hloc : IsLocalMax w x₀ :=
      (hx₀_max.of_subset subset_closure).isLocalMax (hΩ_open.mem_nhds hx₀_in)
    have hpsd : (coordHessianMatrix v x₀ -
        (coordHessianMatrix u x₀ + ε • (1 : Matrix (Fin n) (Fin n) ℝ))).PosSemidef := by
      convert posSemidef_neg_hessianMatrix_of_isLocalMax ((hu_at.sub hv_at).add hq_at) hloc using 1
      rw [hessianMatrix_add (hu_at.sub hv_at) hq_at, hessianMatrix_sub hu_at hv_at,
        hessianMatrix_half_mul_norm_sq ε x₀]; abel
    linarith [lagrangianPhase_lt_add_smul_one hn (coordHessianMatrix u x₀) hε_pos,
      lagrangianPhase_le_of_posSemidef_sub
        ((hessianMatrix_isHermitian hu_at).add (isHermitian_smul_one ε))
        (hessianMatrix_isHermitian hv_at) hpsd, hpde x₀ hx₀_in]
  · have huv_bdry : u x₀ ≤ v x₀ := hbdry x₀ (by
      rw [frontier, interior_eq_iff_isOpen.mpr hΩ_open]; exact ⟨hx₀_cl, hx₀_in⟩)
    have hwx_le : (u x - v x) + q x ≤ (u x₀ - v x₀) + q x₀ := isMaxOn_iff.mp hx₀_max x hx
    have hqx_nonneg : 0 ≤ q x := by positivity
    have hqx₀_le : q x₀ ≤ (ε / 2) * R ^ 2 := mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg x₀, hR x₀ hx₀_cl]) (hR x₀ hx₀_cl)) (by positivity)
    have hmul : ε * (R ^ 2 + 1) = δ := div_mul_cancel₀ δ (ne_of_gt hR2_pos)
    nlinarith

/-- **Dirichlet uniqueness** for `lagrangianPhase (coordHessianMatrix u x) = ψ x` on a bounded
open set
`Ω ⊆ EuclideanSpace ℝ (Fin n)` (`0 < n`). -/
theorem lagrangianPhase_dirichlet_unique (hn : 0 < n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) {u v ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u Ω) (hv_c2 : ContDiffOn ℝ 2 v Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hv_cont : ContinuousOn v (closure Ω))
    (hu_eq : ∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix u x) = ψ x)
    (hv_eq : ∀ x ∈ Ω, lagrangianPhase (coordHessianMatrix v x) = ψ x)
    (hbdry : ∀ x ∈ frontier Ω, u x = v x) : ∀ x ∈ closure Ω, u x = v x := fun x hx ↦
  le_antisymm
    (lagrangianPhase_comparison hn hΩ_open hΩ_bdd hu_c2 hv_c2 hu_cont hv_cont
      (fun y hy ↦ by rw [hu_eq y hy, hv_eq y hy]) (fun y hy ↦ (hbdry y hy).le) x hx)
    (lagrangianPhase_comparison hn hΩ_open hΩ_bdd hv_c2 hu_c2 hv_cont hu_cont
      (fun y hy ↦ by rw [hu_eq y hy, hv_eq y hy]) (fun y hy ↦ (hbdry y hy).symm.le) x hx)

/-- Explicit planar witnesses (`Fin 2`) demonstrating vanishing phase on `diag(1, -1)`, positive
phase `π / 2` on `1`, and a harmonic quadratic polynomial solving
`lagrangianPhase (coordHessianMatrix u x) = 0`. -/
private theorem lagrangianPhase_witness_fin_two :
    lagrangianPhase (diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)) = 0 ∧
      lagrangianPhase (1 : Matrix (Fin 2) (Fin 2) ℝ) = Real.pi / 2 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), lagrangianPhase (coordHessianMatrix
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((y 0) ^ 2 - (y 1) ^ 2)) x) = 0 := by
  refine ⟨by rw [lagrangianPhase_diagonal, Fin.sum_univ_two]; simp [Real.arctan_neg],
    by rw [lagrangianPhase_one]; ring, fun x ↦ ?_⟩
  have hpd1 : ∀ (j : Fin 2) (y : EuclideanSpace ℝ (Fin 2)),
      partialDeriv j (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((z 0) ^ 2 - (z 1) ^ 2)) y =
        (if j = 0 then (1 : ℝ) else -1) • y j := fun j y ↦ by
    have hd0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt).pow 2
    have hd1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2) y :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).pow 2
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((z 0) ^ 2 - (z 1) ^ 2)) =
        fun z ↦ (1 / 2 : ℝ) • ((z 0) ^ 2 - (z 1) ^ 2) by ext z; simp [smul_eq_mul],
      partialDeriv_const_smul j (1 / 2 : ℝ) (hd0.fun_sub hd1), partialDeriv_sub j hd0 hd1,
      partialDeriv_coord_sq 0 j y, partialDeriv_coord_sq 1 j y, smul_eq_mul, smul_eq_mul]
    fin_cases j <;> simp
  have hH : coordHessianMatrix
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ((y 0) ^ 2 - (y 1) ^ 2))
      x = diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1) := by
    ext i j
    have hd_coord : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
    rw [coordHessianMatrix_apply, partialDeriv_congr_nhds i (Eventually.of_forall (hpd1 j)),
      partialDeriv_const_smul i (if j = 0 then (1 : ℝ) else -1) hd_coord,
      partialDeriv_coord j i x, diagonal_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  rw [hH, lagrangianPhase_diagonal, Fin.sum_univ_two]; simp [Real.arctan_neg]

end ComparisonPrinciple

end PaperLib.PDE
