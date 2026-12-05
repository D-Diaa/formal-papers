/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.NumericalAnalysis.LinearAlgebra.Bidiagonal
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GMRES
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.GolubKahan
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos

/-!
# Nonsymmetric Bi-Lanczos, Tridiagonal Symmetrization, Coupled QMR, Golub–Kahan, MINRES, and CGS

Paper-independent numerical linear algebra infrastructure proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **MINRES iterate, finite termination, and happy breakdown (`Matrix.minresIterate`)**:
   minimal-residual optimality, finite termination in at most `Fintype.card I` steps,
   nonsingularity of `T` at happy breakdown `β_sub = 0`, and exact solution recovery
   `x₀ + Q * T⁻¹ *ᵥ (β e₀) = A⁻¹ b` with `b - A.toEuclideanLin (A.minresIterate b x₀ k) = 0`.
2. **Tridiagonal symmetrization and coupled QMR LU (`Matrix.tridiagSymmScale`,
   `Matrix.upperUnitBidiag`)**: diagonal similarity `F * T * F⁻¹ = Tᵀ` for
   `Matrix.tridiagonalMatrix`, coupled two-term LU factorization `T = L * H`, dual bidiagonal
   similarity `F⁻¹ * Hᵀ * F = L * D_ℓ⁻¹`, and coupled QMR orthogonality `Zᵀ * A * Q = F * D_ℓ`.
3. **Biorthonormal linear independence and constructive Bi-Lanczos (`Matrix.BiLanczosStepState`,
   `Matrix.biLanczosSeq`)**: column linear independence of biorthogonal pairs, completeness
   annihilation `Wᵀ *ᵥ r = 0 → r = 0`, and inductive biorthonormality
   (`Matrix.biLanczos_biorthonormal`).
4. **Golub–Kahan bidiagonalization positivity, happy breakdown, and normal equations**:
   rank-injectivity positivity of `α₀` and `αₘ` for nonsingular `A`, happy-breakdown solution
   recovery, and normal-equations projection `(Aᵀ * A) * V = V * (Lᵀ * L)`.
5. **Sonneveld CGS polynomial-squaring recurrences (`Polynomial.bicgPhi`, `Polynomial.bicgPsi`,
   `Polynomial.cgsPhi`, `Polynomial.cgsPsi`, `Polynomial.cgsOmega`, `Polynomial.cgsGamma`)**:
   `Φᵢ = φᵢ ^ 2`, `Ψᵢ = ψᵢ ^ 2`, `Ωᵢ = φᵢ * ψᵢ`, and `Γᵢ = φᵢ * ψᵢ₊₁`.
6. **Non-vacuity witnesses**: `Matrix.exists_tridiagSymmScale_fin_two`,
   `Matrix.exists_biLanczos_biorthonormal_fin_two`, and `Polynomial.exists_cgs_poly_identity_fin`.

## Main definitions

- `Matrix.minresIterate`: $k$-th MINRES iterate on `EuclideanSpace 𝕜 I`, defined via
  `Matrix.gmresIterate`.
- `Matrix.tridiagSymmScale`: diagonal symmetrizing weights `f₀ = 1`, `fᵢ₊₁ = fᵢ * (βᵢ / αᵢ)`.
- `Matrix.upperUnitBidiag`: unit upper bidiagonal matrix with `1`s on the diagonal and `φᵢ` on
  the superdiagonal.
- `Matrix.BiLanczosStepState`, `Matrix.biLanczosStep`, `Matrix.biLanczosSeq`, `Matrix.biLanczosU`,
  `Matrix.biLanczosW`, `Matrix.biLanczosDiag`, `Matrix.biLanczosTildeU`,
  `Matrix.biLanczosTildeW`: constructive nonsymmetric Bi-Lanczos three-term recurrence state and
  iterates.
- `Polynomial.bicgPair`, `Polynomial.bicgPhi`, `Polynomial.bicgPsi`: coupled BiCG residual and
  direction polynomial sequences.
- `Polynomial.cgsTriple`, `Polynomial.cgsPhi`, `Polynomial.cgsPsi`, `Polynomial.cgsGamma`,
  `Polynomial.cgsOmega`: Sonneveld CGS squared and mixed polynomial sequences.

## Main results

- **MINRES**: `Matrix.minresIterate_def`, `Matrix.minresIterate_zero`,
  `Matrix.isLeast_norm_sub_minresIterate`, `Matrix.minresIterate_eq_zero_residual_of_card_le`,
  `Matrix.isLanczosDecomp_happy_breakdown_solve`.
- **Tridiagonal symmetrization & coupled QMR**: `Matrix.tridiagSymmScale_def`,
  `Matrix.tridiagSymmScale_zero`, `Matrix.tridiagSymmScale_succ`, `Matrix.tridiagSymmScale_ne_zero`,
  `Matrix.diagonal_tridiagSymmScale_mul_tridiagonalMatrix_mul_inv`,
  `Matrix.isUnit_upperUnitBidiag`, `Matrix.tridiagonalMatrix_eq_lowerBidiag_mul_upperUnitBidiag`,
  `Matrix.inv_symmScale_mul_upperUnitBidiag_transpose_mul_symmScale`,
  `Matrix.coupledQMR_dual_orthog`.
- **Biorthonormality & Bi-Lanczos**: `Matrix.IsBiorthogonalPair.linearIndependent_cols`,
  `Matrix.dotProduct_eq_zero_of_biorthogonal_span`, `Matrix.biLanczosStep_def`,
  `Matrix.biLanczosU_zero`, `Matrix.biLanczosW_zero`, `Matrix.biLanczosU_succ`,
  `Matrix.biLanczosW_succ`, `Matrix.biLanczos_biorthonormal`.
- **Golub–Kahan**: `Matrix.golubKahan_alpha_pos_of_step`, `Matrix.golubKahan_alpha_zero_pos`,
  `Matrix.golubKahan_alpha_succ_pos`, `Matrix.golubKahan_happy_breakdown_eq_sol`,
  `Matrix.golubKahan_happy_breakdown_inv_eq_sol`, `Matrix.golubKahan_transpose_mul_self_eq`.
- **CGS polynomial squaring**: `Polynomial.bicgPhi_zero`, `Polynomial.bicgPsi_zero`,
  `Polynomial.bicgPsi_one`, `Polynomial.bicgPhi_succ`, `Polynomial.bicgPsi_succ_succ`,
  `Polynomial.cgsPhi_zero`, `Polynomial.cgsPsi_zero`, `Polynomial.cgsPsi_one`,
  `Polynomial.cgsOmega_zero`, `Polynomial.cgsGamma_zero`, `Polynomial.cgsOmega_succ`,
  `Polynomial.cgsPhi_succ`, `Polynomial.cgsGamma_succ`, `Polynomial.cgsPsi_succ_succ`,
  `Polynomial.cgsPhi_eq_bicgPhi_sq`, `Polynomial.cgsPsi_eq_bicgPsi_sq`,
  `Polynomial.cgsOmega_eq_bicgPhi_mul_bicgPsi`, `Polynomial.cgsGamma_eq_bicgPhi_mul_bicgPsi_succ`.
- **Witnesses**: `Matrix.exists_tridiagSymmScale_fin_two`,
  `Matrix.exists_biLanczos_biorthonormal_fin_two`, `Polynomial.exists_cgs_poly_identity_fin`.

## References

* C. Lanczos, "An iteration method for the solution of the eigenvalue problem of linear
  differential and integral operators," *Journal of Research of the National Bureau of Standards*,
  vol. 45, no. 4, pp. 255–282, 1950, DOI `10.6028/jres.045.026`.
* G. H. Golub and W. Kahan, "Calculating the singular values and pseudo-inverse of a matrix,"
  *Journal of the Society for Industrial and Applied Mathematics, Series B: Numerical Analysis*,
  vol. 2, no. 2, pp. 205–224, 1965, DOI `10.1137/0702016`.
* C. C. Paige and M. A. Saunders, "Solution of sparse indefinite systems of linear equations,"
  *SIAM Journal on Numerical Analysis*, vol. 12, no. 4, pp. 617–629, 1975, DOI `10.1137/0712047`.
* P. Sonneveld, "CGS, a fast Lanczos-type solver for nonsymmetric linear systems," *SIAM Journal
  on Scientific and Statistical Computing*, vol. 10, no. 1, pp. 36–52, 1989, DOI `10.1137/0910004`.
* R. W. Freund and N. M. Nachtigal, "QMR: a quasi-minimal residual method for non-Hermitian
  linear systems," *Numerische Mathematik*, vol. 60, pp. 315–339, 1991, DOI `10.1007/BF01385726`.
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, Frontiers in Applied Mathematics,
  vol. 17, SIAM, Philadelphia, PA, 1997, ISBN `978-0-89871-393-0`, DOI `10.1137/1.9781611970937`.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd edition, SIAM, Philadelphia, PA,
  2003, ISBN `978-0-89871-534-7`, DOI `10.1137/1.9780898718003`.
* H. A. van der Vorst, *Iterative Krylov Methods for Large Linear Systems*, Cambridge University
  Press, Cambridge, 2003, DOI `10.1017/CBO9780511615115`.

## Tags

Bi-Lanczos, QMR, MINRES, Golub-Kahan bidiagonalization, CGS, tridiagonal symmetrization
-/

public section

open Finset Polynomial
open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. MINRES iterate, finite termination, and happy breakdown -/

section MINRES
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- The $k$-th MINRES iterate $x_k \in x_0 + \mathcal{K}_k(A, b - A x_0)$. -/
noncomputable abbrev minresIterate (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I)
    (k : ℕ) : EuclideanSpace 𝕜 I :=
  A.gmresIterate b x₀ k

/-- Definitional expansion of `Matrix.minresIterate`. -/
theorem minresIterate_def (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    A.minresIterate b x₀ k = A.gmresIterate b x₀ k := rfl

/-- The `0`-th MINRES iterate equals `x₀`. -/
theorem minresIterate_zero (A : Matrix I I 𝕜) (b x₀ : EuclideanSpace 𝕜 I) :
    A.minresIterate b x₀ 0 = x₀ :=
  A.gmresIterate_zero b x₀

/-- `Matrix.minresIterate` minimizes $\|b - A x\|_2$ over $x_0 + \mathcal{K}_k(A, b - A x_0)$. -/
theorem isLeast_norm_sub_minresIterate {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let r₀ := b - A.toEuclideanLin x₀
    IsLeast {t : ℝ | ∃ x : EuclideanSpace 𝕜 I,
      x - x₀ ∈ Module.End.krylovSubspace A.toEuclideanLin r₀ k ∧ t = ‖b - A.toEuclideanLin x‖}
      ‖b - A.toEuclideanLin (A.minresIterate b x₀ k)‖ :=
  isLeast_norm_sub_gmresIterate hA b x₀ k

/-- Finite termination of MINRES in at most $|I|$ steps. -/
theorem minresIterate_eq_zero_residual_of_card_le {A : Matrix I I 𝕜} (hA : IsUnit A)
    (b x₀ : EuclideanSpace 𝕜 I) {k : ℕ} (hk : Fintype.card I ≤ k) :
    b - A.toEuclideanLin (A.minresIterate b x₀ k) = 0 :=
  sub_toEuclideanLin_gmresIterate_eq_zero_of_card_le hA b x₀ hk

private lemma isUnit_of_mulVec_injective {k : ℕ} {T : Matrix (Fin k) (Fin k) 𝕜}
    (hinj : Function.Injective T.mulVec) : IsUnit T := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hv0 (hinj (by simpa using hv))

private lemma toEuclideanLin_mul_apply {m n o : Type*}
    [Fintype n] [DecidableEq n] [Fintype o] [DecidableEq o]
    (M : Matrix m n 𝕜) (N : Matrix n o 𝕜) (v : EuclideanSpace 𝕜 o) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) := by
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]

private lemma toEuclideanLin_mul_inv_self {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m 𝕜} (hM : IsUnit M) (v : EuclideanSpace 𝕜 m) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  rw [← toEuclideanLin_mul_apply, mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM),
    toEuclideanLin, toLpLin_one, LinearMap.id_apply]

private lemma exists_inv_eq_aeval_degreeLT {k : ℕ} (hk : 0 < k) {T : Matrix (Fin k) (Fin k) 𝕜}
    (hT : IsUnit T) : ∃ p ∈ Polynomial.degreeLT 𝕜 k, T⁻¹ = aeval T p := by
  have hch : aeval T T.charpoly = 0 := Matrix.aeval_self_charpoly T
  have hdeg : T.charpoly.natDegree = k := by simp
  have hc₀ : T.charpoly.coeff 0 ≠ 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
    simp [Matrix.det_neg, (T.isUnit_iff_isUnit_det.mp hT).ne_zero]
  set c₀ : 𝕜 := T.charpoly.coeff 0
  set p : 𝕜[X] := -C c₀⁻¹ * T.charpoly.divX
  have hsplit : T * aeval T T.charpoly.divX + algebraMap 𝕜 (Matrix (Fin k) (Fin k) 𝕜) c₀ = 0 := by
    have h1 : aeval T (X * T.charpoly.divX + C c₀) = aeval T T.charpoly :=
      congrArg (aeval T) (Polynomial.X_mul_divX_add T.charpoly)
    simpa [map_add, map_mul, aeval_X, aeval_C, hch] using h1
  have hinv : T * aeval T p = 1 := by
    have hmul : T * aeval T p = -(c₀⁻¹ • (T * aeval T T.charpoly.divX)) := by
      simp only [p, neg_mul, map_neg, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_smul]
    rw [hmul, eq_neg_of_add_eq_zero_left hsplit]
    ext i j
    simp [c₀, Algebra.algebraMap_eq_smul_one, inv_mul_cancel_left₀ hc₀]
  refine ⟨p, Polynomial.mem_degreeLT.mpr ?_, Matrix.inv_eq_right_inv hinv⟩
  have hdiv_deg : T.charpoly.divX.natDegree < k := by
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hdeg]; omega
  calc p.degree ≤ (-C c₀⁻¹).degree + T.charpoly.divX.degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + (T.charpoly.divX.natDegree : WithBot ℕ) :=
        add_le_add (by rw [Polynomial.degree_neg]; exact Polynomial.degree_C_le)
          Polynomial.degree_le_natDegree
    _ < (k : WithBot ℕ) := by rw [zero_add]; exact WithBot.coe_lt_coe.mpr hdiv_deg

/-- **MINRES happy-breakdown theorem**: if $A Q = Q T$ is a $k$-step Lanczos decomposition with
$\beta_{\mathrm{sub}} = 0$, $A$ is nonsingular, $0 < k$, and $r_0 = b - A x_0 = \beta Q e_0$,
then $T$ is nonsingular, $x_0 + Q T^{-1} (\beta e_0)$ solves $A x = b$, and
$b - A x_k^{\mathrm{MINRES}} = 0$. -/
theorem isLanczosDecomp_happy_breakdown_solve {A : Matrix I I 𝕜} (hA : IsUnit A)
    {k : ℕ} (hk : 0 < k) {Q : Matrix I (Fin k) 𝕜} {T : Matrix (Fin k) (Fin k) 𝕜}
    {q_next : EuclideanSpace 𝕜 I} (hL : A.IsLanczosDecomp Q T 0 q_next)
    (b x₀ : EuclideanSpace 𝕜 I) {β : 𝕜}
    (hr₀ : b - A.toEuclideanLin x₀ = β • Q.toEuclideanLin (EuclideanSpace.single ⟨0, hk⟩ 1)) :
    IsUnit T ∧
      A.toEuclideanLin (x₀ + Q.toEuclideanLin
        (T⁻¹.toEuclideanLin (β • EuclideanSpace.single ⟨0, hk⟩ 1))) = b ∧
      b - A.toEuclideanLin (A.minresIterate b x₀ k) = 0 := by
  have hAQ : A * Q = Q * T := hL.mul_eq_of_eq_zero rfl
  have hQorth : Qᴴ * Q = 1 := (isLanczosDecomp_iff.mp hL).1
  -- Step 1: Deduce invertibility of T from A Q = Q T, Qᴴ Q = 1, and IsUnit A.
  have hT : IsUnit T := isUnit_of_mulVec_injective fun y₁ y₂ hTy ↦ by
    have hQy : Q *ᵥ y₁ = Q *ᵥ y₂ := mulVec_injective_of_isUnit hA <| by
      rw [mulVec_mulVec, hAQ, ← mulVec_mulVec, hTy, mulVec_mulVec, ← hAQ, ← mulVec_mulVec]
    calc y₁ = (Qᴴ * Q) *ᵥ y₁ := by rw [hQorth, one_mulVec]
      _ = Qᴴ *ᵥ (Q *ᵥ y₂) := by rw [← mulVec_mulVec, hQy]
      _ = y₂ := by rw [mulVec_mulVec, hQorth, one_mulVec]
  -- Step 2: Verify A x = b for the Krylov iterate x = x₀ + Q T⁻¹ (β e₀).
  set e₀ : EuclideanSpace 𝕜 (Fin k) := EuclideanSpace.single ⟨0, hk⟩ 1
  set x : EuclideanSpace 𝕜 I := x₀ + Q.toEuclideanLin (T⁻¹.toEuclideanLin (β • e₀))
  have hAx : A.toEuclideanLin x = b := by
    rw [map_add, ← toEuclideanLin_mul_apply, hAQ, toEuclideanLin_mul_apply,
      toEuclideanLin_mul_inv_self hT, map_smul, ← hr₀, add_sub_cancel]
  -- Step 3: Place x - x₀ in the k-th Krylov subspace via Cayley-Hamilton and apply optimality.
  obtain ⟨p, hp_deg, hTinv_eq⟩ := exists_inv_eq_aeval_degreeLT hk hT
  have hne : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hmem : x - x₀ ∈
      Module.End.krylovSubspace A.toEuclideanLin (b - A.toEuclideanLin x₀) k := by
    rw [Module.End.mem_krylovSubspace_iff_exists_degreeLT]
    refine ⟨p, hp_deg, ?_⟩
    apply WithLp.ofLp_injective
    have he₀_lp : e₀.ofLp = Pi.single (0 : Fin k) (1 : 𝕜) := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [e₀]
      · simp [e₀, hi]
    have hx_sub : (x - x₀).ofLp = Q *ᵥ (T⁻¹ *ᵥ (β • e₀.ofLp)) := by
      rw [add_sub_cancel_left]; rfl
    calc ((aeval A.toEuclideanLin p) (b - A.toEuclideanLin x₀)).ofLp
        = (aeval A p) *ᵥ (b - A.toEuclideanLin x₀).ofLp := by rw [aeval_toEuclideanLin_eq]; rfl
      _ = β • ((aeval A p) *ᵥ (Q *ᵥ Pi.single 0 1)) := by
            rw [hr₀]; change (aeval A p) *ᵥ (β • (Q *ᵥ e₀.ofLp)) = _
            rw [mulVec_smul, he₀_lp]
      _ = β • (Q *ᵥ ((aeval T p) *ᵥ Pi.single 0 1)) := by rw [hL.aeval_mulVec_single_zero hp_deg]
      _ = (x - x₀).ofLp := by
            rw [hx_sub, hTinv_eq, he₀_lp, mulVec_smul, mulVec_smul]
  have hle := (isLeast_norm_sub_minresIterate hA b x₀ k).2 ⟨x, hmem, rfl⟩
  rw [hAx, sub_self, norm_zero] at hle
  exact ⟨hT, hAx, norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))⟩

end MINRES

/-! ### 2. Tridiagonal matrices, symmetrization, and coupled QMR LU factorizations -/

section TridiagonalSymm
variable {R K : Type*}

/-- Diagonal symmetrizing weights $f_0 = 1$, $f_{i+1} = f_i (\beta_i / \alpha_i)$. -/
@[expose] def tridiagSymmScale [Div K] [Mul K] [One K] (α β : ℕ → K) (n : ℕ) : Fin n → K :=
  fun i ↦ Nat.rec 1 (fun m ih ↦ ih * (β m / α m)) i.1

/-- Definitional expansion of `Matrix.tridiagSymmScale`. -/
theorem tridiagSymmScale_def [Div K] [Mul K] [One K] (α β : ℕ → K) (n : ℕ) (i : Fin n) :
    tridiagSymmScale α β n i = Nat.rec 1 (fun m ih ↦ ih * (β m / α m)) i.1 := rfl

/-- Initial weight `f₀ = 1` in `Matrix.tridiagSymmScale`. -/
@[simp, grind =] theorem tridiagSymmScale_zero [Div K] [Mul K] [One K] (α β : ℕ → K)
    {n : ℕ} (hn : 0 < n) : tridiagSymmScale α β n ⟨0, hn⟩ = 1 := rfl

/-- Step recurrence `f_{i+1} = f_i * (β_i / α_i)` in `Matrix.tridiagSymmScale`. -/
@[simp, grind =] theorem tridiagSymmScale_succ [Div K] [Mul K] [One K] (α β : ℕ → K)
    {n i : ℕ} (hi : i + 1 < n) :
    tridiagSymmScale α β n ⟨i + 1, hi⟩ = tridiagSymmScale α β n ⟨i, by omega⟩ * (β i / α i) := rfl

/-- Nonvanishing of every entry of `Matrix.tridiagSymmScale` under nonzero off-diagonals. -/
theorem tridiagSymmScale_ne_zero [Field K] (α β : ℕ → K) {n : ℕ}
    (hαβ : ∀ i < n - 1, α i ≠ 0 ∧ β i ≠ 0) (i : Fin n) :
    tridiagSymmScale α β n i ≠ 0 := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero => exact one_ne_zero
  | succ r ih =>
    rw [tridiagSymmScale_succ α β hm]
    have hr := hαβ r (by omega)
    exact mul_ne_zero (ih (by omega)) (div_ne_zero hr.2 hr.1)

private lemma diagonal_inv_of_ne_zero [Field K] {n : ℕ} {d : Fin n → K}
    (hd : ∀ i, d i ≠ 0) : (diagonal d)⁻¹ = diagonal fun i ↦ (d i)⁻¹ :=
  Matrix.inv_eq_right_inv (by simp [Matrix.diagonal_mul_diagonal, hd])

/-- **Diagonal symmetrization of a tridiagonal matrix**: $F T F^{-1} = T^{\mathsf{T}}$. -/
theorem diagonal_tridiagSymmScale_mul_tridiagonalMatrix_mul_inv [Field K]
    (α γ β : ℕ → K) {n : ℕ} (hαβ : ∀ i < n - 1, α i ≠ 0 ∧ β i ≠ 0) :
    let F := diagonal (tridiagSymmScale α β n)
    let T := tridiagonalMatrix α γ β n
    F * T * F⁻¹ = Tᵀ := by
  intro F T
  have hf := tridiagSymmScale_ne_zero α β hαβ
  have hFinv : F⁻¹ = diagonal fun i ↦ (tridiagSymmScale α β n i)⁻¹ := diagonal_inv_of_ne_zero hf
  ext i j
  dsimp only [F, T]
  rw [hFinv, Matrix.mul_assoc, diagonal_mul, mul_diagonal, tridiagonalMatrix_transpose]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rcases Fin.ext hij with rfl
    simp [mul_left_comm, mul_inv_cancel₀ (hf i)]
  · by_cases hsub : (i : ℕ) = (j : ℕ) + 1
    · have hi_eq : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext hsub
      have hαj := (hαβ j (by omega)).1; have hfj := hf j
      rw [tridiagonalMatrix_apply, tridiagonalMatrix_apply]
      split_ifs <;> try omega
      rw [hi_eq, tridiagSymmScale_succ]
      field_simp
    · by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
      · have hj_eq : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hsup.symm
        obtain ⟨hαi, hβi⟩ := hαβ i (by omega); have hfi := hf i
        rw [tridiagonalMatrix_apply, tridiagonalMatrix_apply]
        split_ifs
        rw [hj_eq, tridiagSymmScale_succ]
        field_simp
      · rw [tridiagonalMatrix_apply, tridiagonalMatrix_apply]
        split_ifs
        simp

/-- Square $n \times n$ unit upper bidiagonal matrix with `1`s on the diagonal and $\varphi_i$ at
$(i, i + 1)$. -/
abbrev upperUnitBidiag [Zero R] [One R] (φ : ℕ → R) {n : ℕ} : Matrix (Fin n) (Fin n) R :=
  upperBidiag (fun _ ↦ 1) (fun i : Fin (n - 1) ↦ φ i)

/-- Every unit upper bidiagonal matrix over a commutative ring is a unit. -/
theorem isUnit_upperUnitBidiag [CommRing R] (φ : ℕ → R) {n : ℕ} :
    IsUnit (upperUnitBidiag (n := n) φ) := by
  rw [isUnit_iff_isUnit_det, det_upperBidiag, Finset.prod_const_one]
  exact isUnit_one

/-- **Coupled two-term QMR LU factorization**: $T = L H$. -/
theorem tridiagonalMatrix_eq_lowerBidiag_mul_upperUnitBidiag [Field K]
    (α γ β ℓ φ : ℕ → K) {n : ℕ}
    (hℓ0 : ℓ 0 = γ 0)
    (hφ : ∀ i < n - 1, φ i = β i / ℓ i)
    (hℓ_succ : ∀ i < n - 1, ℓ (i + 1) = γ (i + 1) - φ i * α i)
    (hℓ_ne : ∀ i < n - 1, ℓ i ≠ 0) :
    tridiagonalMatrix α γ β n =
      lowerBidiag (fun i : Fin n ↦ ℓ i) (fun i : Fin (n - 1) ↦ α i) *
        upperUnitBidiag (n := n) φ := by
  set L := lowerBidiag (fun i : Fin n ↦ ℓ i) (fun i : Fin (n - 1) ↦ α i)
  set H := upperUnitBidiag (n := n) φ
  ext i j; rw [Matrix.mul_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rcases Fin.ext hij with rfl
    rcases i with ⟨_ | m, hm⟩
    · rw [Finset.sum_eq_single ⟨0, hm⟩ (fun k _ hk ↦ by
        have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk (Fin.ext h)
        dsimp only [L]
        rw [lowerBidiag_apply_ne _ _ ⟨hk0.symm, by dsimp; omega⟩, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [L, H, hℓ0]
    · have hpair : (Finset.univ : Finset (Fin n)).filter
          (fun k : Fin n ↦ k = ⟨m, by omega⟩ ∨ k = ⟨m + 1, hm⟩) =
          {⟨m, by omega⟩, ⟨m + 1, hm⟩} := by ext k; simp
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin n ↦ k = ⟨m, by omega⟩ ∨ k = ⟨m + 1, hm⟩)
        fun k _ hk ↦ by
          by_contra hmem; push Not at hmem
          have hk1 : (k : ℕ) ≠ m := fun h ↦ hmem.1 (Fin.ext h)
          have hk2 : (k : ℕ) ≠ m + 1 := fun h ↦ hmem.2 (Fin.ext h)
          exact hk (by dsimp only [L]; rw [lowerBidiag_apply_ne _ _ ⟨hk2.symm, by dsimp; omega⟩,
            zero_mul])]
      rw [hpair, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
      simp only [tridiagonalMatrix_apply, ↓reduceIte, L, H,
        lowerBidiag_apply_of_eq_add_one (i := ⟨m + 1, hm⟩) (j := ⟨m, by omega⟩) _ _ rfl,
        upperBidiag_apply_of_eq_add_one (i := ⟨m, by omega⟩) (j := ⟨m + 1, hm⟩) _ _ rfl,
        lowerBidiag_apply_self, upperBidiag_apply_self, mul_one, hℓ_succ m (by omega)]
      ring
  · by_cases hsub : (i : ℕ) = (j : ℕ) + 1
    · rw [Finset.sum_eq_single j (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
      · rw [tridiagonalMatrix_apply]; split_ifs <;> try omega
        simp [L, H, lowerBidiag_apply_of_eq_add_one _ _ hsub]
      · have hkj : (k : ℕ) ≠ (j : ℕ) := fun h ↦ hk (Fin.ext h)
        dsimp only [L, H, upperUnitBidiag]
        by_cases hkj1 : (j : ℕ) = (k : ℕ) + 1
        · rw [lowerBidiag_apply_ne _ _ ⟨by omega, by omega⟩, zero_mul]
        · rw [upperBidiag_apply_of_ne _ _ ⟨Ne.symm hkj, hkj1⟩, mul_zero]
    · by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
      · rw [Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)]
        · rw [tridiagonalMatrix_apply]; split_ifs
          simp only [L, H, lowerBidiag_apply_self,
            upperBidiag_apply_of_eq_add_one _ _ hsup.symm, hφ i (by omega)]
          exact (mul_div_cancel₀ _ (hℓ_ne i (by omega))).symm
        · have hki : (k : ℕ) ≠ (i : ℕ) := fun h ↦ hk (Fin.ext h)
          dsimp only [L, H, upperUnitBidiag]
          by_cases hki1 : (k : ℕ) + 1 = (i : ℕ)
          · rw [upperBidiag_apply_of_ne _ _ ⟨by omega, by omega⟩, mul_zero]
          · rw [lowerBidiag_apply_ne _ _ ⟨by omega, by omega⟩, zero_mul]
      · rw [tridiagonalMatrix_apply]; split_ifs
        rw [Finset.sum_eq_zero]; intro k _
        dsimp only [L, H, upperUnitBidiag]
        by_cases hki : (k : ℕ) = (i : ℕ) ∨ (k : ℕ) + 1 = (i : ℕ)
        · rw [upperBidiag_apply_of_ne _ _ ⟨by omega, by omega⟩, mul_zero]
        · rw [lowerBidiag_apply_ne _ _ ⟨by omega, by omega⟩, zero_mul]

/-- **Dual bidiagonal similarity**: $F^{-1} H^{\mathsf{T}} F = L \mathrm{diag}(\ell)^{-1}$. -/
theorem inv_symmScale_mul_upperUnitBidiag_transpose_mul_symmScale [Field K]
    (α β ℓ φ : ℕ → K) {n : ℕ}
    (hαβ : ∀ i < n - 1, α i ≠ 0 ∧ β i ≠ 0)
    (hφ : ∀ i < n - 1, φ i = β i / ℓ i)
    (hℓ_ne : ∀ i < n, ℓ i ≠ 0) :
    let F := diagonal (tridiagSymmScale α β n)
    let H := upperUnitBidiag (n := n) φ
    let L := lowerBidiag (fun i : Fin n ↦ ℓ i) (fun i : Fin (n - 1) ↦ α i)
    F⁻¹ * Hᵀ * F = L * (diagonal fun i : Fin n ↦ ℓ i)⁻¹ := by
  intro F H L
  have hf := tridiagSymmScale_ne_zero α β hαβ
  have hFinv : F⁻¹ = diagonal fun i ↦ (tridiagSymmScale α β n i)⁻¹ := diagonal_inv_of_ne_zero hf
  have hDinv : (diagonal fun i : Fin n ↦ ℓ i)⁻¹ = diagonal fun i : Fin n ↦ (ℓ i)⁻¹ :=
    diagonal_inv_of_ne_zero fun i ↦ hℓ_ne i i.2
  ext i j
  dsimp only [F, H, L, upperUnitBidiag]
  rw [hFinv, hDinv, Matrix.mul_assoc, diagonal_mul, mul_diagonal, mul_diagonal, transpose_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rcases Fin.ext hij with rfl
    simp [inv_mul_cancel₀ (hf i), mul_inv_cancel₀ (hℓ_ne i i.2)]
  · by_cases hsub : (i : ℕ) = (j : ℕ) + 1
    · have hi_eq : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext hsub
      obtain ⟨hαj, hβj⟩ := hαβ j (by omega); have hℓj := hℓ_ne j j.2; have hfj := hf j
      rw [hi_eq, tridiagSymmScale_succ,
        lowerBidiag_apply_of_eq_add_one (i := ⟨(j : ℕ) + 1, by omega⟩) (j := j) _ _ rfl,
        upperBidiag_apply_of_eq_add_one (i := j) (j := ⟨(j : ℕ) + 1, by omega⟩) _ _ rfl,
        hφ j (by omega)]
      dsimp only
      field_simp
    · simp [lowerBidiag_apply_ne _ _ ⟨hij, hsub⟩,
        upperBidiag_apply_of_ne _ _ ⟨hij, hsub⟩]

/-- **Coupled QMR dual biorthogonality**: if $V^{\mathsf{T}} U = F$ and $A Q = U L$, then
$Z^{\mathsf{T}} A Q = F \mathrm{diag}(\ell)$ where $Z = V H^{-1}$. -/
theorem coupledQMR_dual_orthog {I : Type*} [Fintype I] [Field K]
    (A : Matrix I I K) {n : ℕ} (Q U V : Matrix I (Fin n) K)
    (α β ℓ φ : ℕ → K)
    (hαβ : ∀ i < n - 1, α i ≠ 0 ∧ β i ≠ 0)
    (hφ : ∀ i < n - 1, φ i = β i / ℓ i)
    (hℓ_ne : ∀ i < n, ℓ i ≠ 0)
    (hVU : Vᵀ * U = diagonal (tridiagSymmScale α β n))
    (hAQ : A * Q = U * lowerBidiag (fun i : Fin n ↦ ℓ i) (fun i : Fin (n - 1) ↦ α i)) :
    let H := upperUnitBidiag (n := n) φ
    let Z := V * H⁻¹
    Zᵀ * A * Q = diagonal (tridiagSymmScale α β n) * diagonal (fun i : Fin n ↦ ℓ i) := by
  intro H Z
  set F := diagonal (tridiagSymmScale α β n)
  set L := lowerBidiag (fun i : Fin n ↦ ℓ i) (fun i : Fin (n - 1) ↦ α i)
  set D := diagonal fun i : Fin n ↦ ℓ i
  have hFdet : IsUnit F.det := by
    rw [det_diagonal, IsUnit.prod_univ_iff]
    exact fun i ↦ (tridiagSymmScale_ne_zero α β hαβ i).isUnit
  have hDdet : IsUnit D.det := by
    rw [det_diagonal, IsUnit.prod_univ_iff]; exact fun i ↦ (hℓ_ne i i.2).isUnit
  have hHdet : IsUnit H.det := (isUnit_iff_isUnit_det _).mp (isUnit_upperUnitBidiag φ)
  have hsim := inv_symmScale_mul_upperUnitBidiag_transpose_mul_symmScale α β ℓ φ hαβ hφ hℓ_ne
  have hHT : Hᵀ * F * D = F * L := by
    have h1 : F * (F⁻¹ * Hᵀ * F) * D = Hᵀ * F * D := by
      calc F * (F⁻¹ * Hᵀ * F) * D = (F * F⁻¹) * Hᵀ * F * D := by simp only [Matrix.mul_assoc]
        _ = Hᵀ * F * D := by rw [mul_nonsing_inv F hFdet, Matrix.one_mul]
    rw [← h1, hsim]
    calc F * (L * D⁻¹) * D = F * L * (D⁻¹ * D) := by simp only [Matrix.mul_assoc]
      _ = F * L := by rw [nonsing_inv_mul D hDdet, Matrix.mul_one]
  calc Zᵀ * A * Q = (H⁻¹)ᵀ * (Vᵀ * U) * L := by
        simp only [Z, transpose_mul, Matrix.mul_assoc, hAQ]
    _ = ((H⁻¹)ᵀ * Hᵀ) * (F * D) := by
      rw [hVU, Matrix.mul_assoc, ← hHT]; simp only [Matrix.mul_assoc]
    _ = F * D := by rw [← transpose_mul, mul_nonsing_inv H hHdet, transpose_one, Matrix.one_mul]

end TridiagonalSymm

/-! ### 3. Biorthonormal linear independence and constructive Bi-Lanczos recurrence -/

section BiLanczosRecurrence

/-- Column linear independence of any biorthogonal pair $(V, W)$ over a star field. -/
theorem IsBiorthogonalPair.linearIndependent_cols {I J K : Type*} [Fintype I] [DecidableEq J]
    [Field K] [StarRing K] {V W : Matrix I J K} (h : IsBiorthogonalPair V W) :
    LinearIndependent K V.col ∧ LinearIndependent K W.col := by
  have hleft : ∀ {A B : Matrix I J K}, Bᴴ * A = 1 → LinearIndependent K A.col := by
    intro A B hBA
    rw [linearIndependent_iff']; intro s g hg i hi
    have h0 : ∑ k : I, star (B k i) * (∑ j ∈ s, g j * A k j) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hk := congr_fun hg k
        simp only [Finset.sum_apply, Pi.smul_apply, col_apply, smul_eq_mul, Pi.zero_apply] at hk
        rw [hk, mul_zero]
    have h1 : ∑ j ∈ s, g j * (Bᴴ * A) i j = 0 := by
      calc ∑ j ∈ s, g j * (Bᴴ * A) i j
          = ∑ k : I, star (B k i) * (∑ j ∈ s, g j * A k j) := by
            simp only [Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := h0
    have h2 : ∑ j ∈ s, g j * (Bᴴ * A) i j = g i := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [hBA, Matrix.one_apply_ne (Ne.symm hj), mul_zero]) (fun hni ↦ absurd hi hni),
        hBA, Matrix.one_apply_eq, mul_one]
    exact h2.symm.trans h1
  exact ⟨hleft (isBiorthogonalPair_iff.mp h),
    hleft (isBiorthogonalPair_iff.mp (isBiorthogonalPair_comm.mp h))⟩

/-- If $W^{\mathsf{T}} U = 1$ over a field and $W^{\mathsf{T}} r = 0$, then $r = 0$. -/
theorem dotProduct_eq_zero_of_biorthogonal_span {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {U W : Matrix I I K} (hWU : Wᵀ * U = 1) {r : I → K} (hr : Wᵀ *ᵥ r = 0) : r = 0 := by
  have hUW : U * Wᵀ = 1 := mul_eq_one_comm.mp hWU
  calc r = (U * Wᵀ) *ᵥ r := by rw [hUW, one_mulVec]
    _ = U *ᵥ (Wᵀ *ᵥ r) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hr, mulVec_zero]

/-- Two-step state `(u_i, w_i, u_{i-1}, w_{i-1})` of the nonsymmetric Bi-Lanczos recurrence. -/
structure BiLanczosStepState (I K : Type*) where
  /-- Current right Lanczos vector `u_i`. -/
  u : I → K
  /-- Current left Lanczos vector `w_i`. -/
  w : I → K
  /-- Previous right Lanczos vector `u_{i-1}`. -/
  uPrev : I → K
  /-- Previous left Lanczos vector `w_{i-1}`. -/
  wPrev : I → K

/-- Single step of the nonsymmetric Bi-Lanczos three-term recurrence with current scalars
$(\alpha, \beta)$ and previous-step scalars $(\alpha_{\mathrm{prev}}, \beta_{\mathrm{prev}})$. -/
@[expose] def biLanczosStep {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (α β αPrev βPrev : K) (isFirst : Bool) (st : BiLanczosStepState I K) :
    BiLanczosStepState I K :=
  let γ : K := st.w ⬝ᵥ (A *ᵥ st.u)
  let uTilde : I → K := A *ᵥ st.u - γ • st.u - if isFirst then 0 else βPrev • st.uPrev
  let wTilde : I → K := Aᵀ *ᵥ st.w - γ • st.w - if isFirst then 0 else αPrev • st.wPrev
  { u := α⁻¹ • uTilde, w := β⁻¹ • wTilde, uPrev := st.u, wPrev := st.w }

/-- Definitional unfolding of `biLanczosStep`. -/
theorem biLanczosStep_def {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (α β αPrev βPrev : K) (isFirst : Bool) (st : BiLanczosStepState I K) :
    biLanczosStep A α β αPrev βPrev isFirst st =
      let γ : K := st.w ⬝ᵥ (A *ᵥ st.u)
      let uTilde : I → K := A *ᵥ st.u - γ • st.u - if isFirst then 0 else βPrev • st.uPrev
      let wTilde : I → K := Aᵀ *ᵥ st.w - γ • st.w - if isFirst then 0 else αPrev • st.wPrev
      { u := α⁻¹ • uTilde, w := β⁻¹ • wTilde, uPrev := st.u, wPrev := st.w } := rfl

/-- Sequence of nonsymmetric Bi-Lanczos states. -/
@[expose] def biLanczosSeq {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) : ℕ → BiLanczosStepState I K
  | 0 => ⟨u₀, w₀, 0, 0⟩
  | i + 1 =>
    let st := biLanczosSeq A u₀ w₀ α β i
    biLanczosStep A (α i) (β i) (α (i - 1)) (β (i - 1)) (decide (i = 0)) st

/-- Right Bi-Lanczos vector `u_i`. -/
@[expose] def biLanczosU {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) (i : ℕ) : I → K :=
  (biLanczosSeq A u₀ w₀ α β i).u

/-- Left Bi-Lanczos vector `w_i`. -/
@[expose] def biLanczosW {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) (i : ℕ) : I → K :=
  (biLanczosSeq A u₀ w₀ α β i).w

/-- Diagonal tridiagonal coefficient `γ_i = w_i ⬝ᵥ (A *ᵥ u_i)`. -/
@[expose] def biLanczosDiag {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) (i : ℕ) : K :=
  (biLanczosW A u₀ w₀ α β i) ⬝ᵥ (A *ᵥ biLanczosU A u₀ w₀ α β i)

/-- Unnormalized right Bi-Lanczos residual vector `ũ_i`. -/
@[expose] def biLanczosTildeU {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) (i : ℕ) : I → K :=
  let u := biLanczosU A u₀ w₀ α β
  let γ := biLanczosDiag A u₀ w₀ α β i
  A *ᵥ u i - γ • u i - if i = 0 then 0 else β (i - 1) • u (i - 1)

/-- Unnormalized left Bi-Lanczos residual vector `w̃_i`. -/
@[expose] def biLanczosTildeW {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) (i : ℕ) : I → K :=
  let w := biLanczosW A u₀ w₀ α β
  let γ := biLanczosDiag A u₀ w₀ α β i
  Aᵀ *ᵥ w i - γ • w i - if i = 0 then 0 else α (i - 1) • w (i - 1)

/-- Initial right Bi-Lanczos vector `u₀`. -/
@[simp, grind =] theorem biLanczosU_zero {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) : biLanczosU A u₀ w₀ α β 0 = u₀ := rfl

/-- Initial left Bi-Lanczos vector `w₀`. -/
@[simp, grind =] theorem biLanczosW_zero {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) : biLanczosW A u₀ w₀ α β 0 = w₀ := rfl

/-- Step relation `u_{i+1} = α_i⁻¹ • ũ_i`. -/
@[simp, grind =] theorem biLanczosU_succ {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) (i : ℕ) :
    biLanczosU A u₀ w₀ α β (i + 1) = (α i)⁻¹ • biLanczosTildeU A u₀ w₀ α β i := by
  cases i <;> rfl

/-- Step relation `w_{i+1} = β_i⁻¹ • w̃_i`. -/
@[simp, grind =] theorem biLanczosW_succ {I K : Type*} [Fintype I] [CommRing K] [Inv K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) (i : ℕ) :
    biLanczosW A u₀ w₀ α β (i + 1) = (β i)⁻¹ • biLanczosTildeW A u₀ w₀ α β i := by
  cases i <;> rfl

private lemma transpose_mulVec_dotProduct {I K : Type*} [Fintype I] [CommRing K]
    (A : Matrix I I K) (w u : I → K) : (Aᵀ *ᵥ w) ⬝ᵥ u = w ⬝ᵥ (A *ᵥ u) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]

private lemma biLanczos_mulVec_U {I K : Type*} [Fintype I] [Field K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) (i : ℕ) (hα : α i ≠ 0) :
    A *ᵥ biLanczosU A u₀ w₀ α β i =
      α i • biLanczosU A u₀ w₀ α β (i + 1) +
        biLanczosDiag A u₀ w₀ α β i • biLanczosU A u₀ w₀ α β i +
        if i = 0 then 0 else β (i - 1) • biLanczosU A u₀ w₀ α β (i - 1) := by
  have hsmul := congrArg (fun v : I → K ↦ α i • v) (biLanczosU_succ A u₀ w₀ α β i)
  simp only [smul_smul, mul_inv_cancel₀ hα, one_smul] at hsmul
  dsimp only [biLanczosTildeU] at hsmul
  rw [hsmul]
  abel

private lemma biLanczos_mulVec_transpose_W {I K : Type*} [Fintype I] [Field K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) (j : ℕ) (hβ : β j ≠ 0) :
    Aᵀ *ᵥ biLanczosW A u₀ w₀ α β j =
      β j • biLanczosW A u₀ w₀ α β (j + 1) +
        biLanczosDiag A u₀ w₀ α β j • biLanczosW A u₀ w₀ α β j +
        if j = 0 then 0 else α (j - 1) • biLanczosW A u₀ w₀ α β (j - 1) := by
  have hsmul := congrArg (fun v : I → K ↦ β j • v) (biLanczosW_succ A u₀ w₀ α β j)
  simp only [smul_smul, mul_inv_cancel₀ hβ, one_smul] at hsmul
  dsimp only [biLanczosTildeW] at hsmul
  rw [hsmul]
  abel

private lemma biLanczos_dot_tildeU_eq_zero {I K : Type*} [Fintype I] [Field K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) {k : ℕ}
    (ihk : ∀ i j, i ≤ k → j ≤ k →
      (biLanczosW A u₀ w₀ α β j) ⬝ᵥ (biLanczosU A u₀ w₀ α β i) = if i = j then 1 else 0)
    (hβk : ∀ j < k, β j ≠ 0) {j : ℕ} (hjk : j ≤ k) :
    biLanczosW A u₀ w₀ α β j ⬝ᵥ biLanczosTildeU A u₀ w₀ α β k = 0 := by
  set u := biLanczosU A u₀ w₀ α β
  set w := biLanczosW A u₀ w₀ α β
  set γ := biLanczosDiag A u₀ w₀ α β
  dsimp only [biLanczosTildeU]
  rw [dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  by_cases hjk_eq : j = k
  · subst hjk_eq
    have hdiag : w j ⬝ᵥ (A *ᵥ u j) = γ j := rfl
    rw [hdiag, ihk j j le_rfl le_rfl, ite_eq_left rfl, mul_one, sub_self, zero_sub]
    cases j with
    | zero => simp
    | succ r =>
      rw [ite_eq_right (Nat.succ_ne_zero r), dotProduct_smul, smul_eq_mul]
      change -(β r * (w (r + 1) ⬝ᵥ u r)) = 0
      rw [ihk r (r + 1) (by omega) le_rfl, ite_eq_right (by omega), mul_zero, neg_zero]
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hne_rj : r + 1 ≠ j := Ne.symm hjk_eq
    rw [ihk (r + 1) j le_rfl hjk, ite_eq_right hne_rj, mul_zero, sub_zero,
      ite_eq_right (Nat.succ_ne_zero r), dotProduct_smul, smul_eq_mul]
    change w j ⬝ᵥ (A *ᵥ u (r + 1)) - β r * (w j ⬝ᵥ u r) = 0
    rw [ihk r j (by omega) hjk, ← transpose_mulVec_dotProduct,
      biLanczos_mulVec_transpose_W A u₀ w₀ α β j (hβk j (by omega)), add_dotProduct,
      add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ihk (r + 1) (j + 1) le_rfl (by omega), ihk (r + 1) j le_rfl hjk,
      ite_eq_right hne_rj, mul_zero, add_zero]
    have hprev : (if j = 0 then (0 : I → K) else α (j - 1) • w (j - 1)) ⬝ᵥ u (r + 1) = 0 := by
      cases j with
      | zero => simp
      | succ j' =>
        rw [ite_eq_right (Nat.succ_ne_zero j'), smul_dotProduct, smul_eq_mul]
        change α j' * (w j' ⬝ᵥ u (r + 1)) = 0
        rw [ihk (r + 1) j' le_rfl (by omega), ite_eq_right (by omega), mul_zero]
    rw [hprev, add_zero]
    by_cases hrj : r = j
    · subst hrj; simp [sub_self]
    · simp [hrj]

private lemma biLanczos_tildeW_dot_eq_zero {I K : Type*} [Fintype I] [Field K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) {k : ℕ}
    (ihk : ∀ i j, i ≤ k → j ≤ k →
      (biLanczosW A u₀ w₀ α β j) ⬝ᵥ (biLanczosU A u₀ w₀ α β i) = if i = j then 1 else 0)
    (hαk : ∀ i < k, α i ≠ 0) {i : ℕ} (hik : i ≤ k) :
    biLanczosTildeW A u₀ w₀ α β k ⬝ᵥ biLanczosU A u₀ w₀ α β i = 0 := by
  set u := biLanczosU A u₀ w₀ α β
  set w := biLanczosW A u₀ w₀ α β
  set γ := biLanczosDiag A u₀ w₀ α β
  dsimp only [biLanczosTildeW]
  rw [sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  by_cases hik_eq : i = k
  · subst hik_eq
    have hdiag : w i ⬝ᵥ (A *ᵥ u i) = γ i := rfl
    rw [transpose_mulVec_dotProduct, hdiag, ihk i i le_rfl le_rfl,
      ite_eq_left rfl, mul_one, sub_self, zero_sub]
    cases i with
    | zero => simp
    | succ r =>
      rw [ite_eq_right (Nat.succ_ne_zero r), smul_dotProduct, smul_eq_mul]
      change -(α r * (w r ⬝ᵥ u (r + 1))) = 0
      rw [ihk (r + 1) r le_rfl (by omega), ite_eq_right (by omega), mul_zero, neg_zero]
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [ihk i (r + 1) hik le_rfl, ite_eq_right hik_eq, mul_zero, sub_zero,
      ite_eq_right (Nat.succ_ne_zero r), smul_dotProduct, smul_eq_mul]
    change (Aᵀ *ᵥ w (r + 1)) ⬝ᵥ u i - α r * (w r ⬝ᵥ u i) = 0
    rw [ihk i r hik (by omega), transpose_mulVec_dotProduct,
      biLanczos_mulVec_U A u₀ w₀ α β i (hαk i (by omega)), dotProduct_add,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ihk (i + 1) (r + 1) (by omega) le_rfl, ihk i (r + 1) hik le_rfl,
      ite_eq_right hik_eq, mul_zero, add_zero]
    have hprev : w (r + 1) ⬝ᵥ
        (if i = 0 then (0 : I → K) else β (i - 1) • u (i - 1)) = 0 := by
      cases i with
      | zero => simp
      | succ i' =>
        rw [ite_eq_right (Nat.succ_ne_zero i'), dotProduct_smul, smul_eq_mul]
        change β i' * (w (r + 1) ⬝ᵥ u i') = 0
        rw [ihk i' (r + 1) (by omega) le_rfl, ite_eq_right (by omega), mul_zero]
    rw [hprev, add_zero]
    by_cases hir : i = r
    · subst hir; simp [sub_self]
    · simp [hir]

/-- **Inductive biorthonormality of the nonsymmetric Bi-Lanczos recurrence**:
$w_j \cdot u_i = \delta_{ij}$ for all $i, j \le n$. -/
theorem biLanczos_biorthonormal {I K : Type*} [Fintype I] [Field K]
    (A : Matrix I I K) (u₀ w₀ : I → K) (α β : ℕ → K) {n : ℕ}
    (h0 : w₀ ⬝ᵥ u₀ = 1)
    (hα : ∀ r < n, α r ≠ 0)
    (hβ : ∀ r < n, β r ≠ 0)
    (hαβ : ∀ r < n, α r * β r =
      (biLanczosTildeW A u₀ w₀ α β r) ⬝ᵥ (biLanczosTildeU A u₀ w₀ α β r))
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (biLanczosW A u₀ w₀ α β j) ⬝ᵥ (biLanczosU A u₀ w₀ α β i) = if i = j then 1 else 0 := by
  set u := biLanczosU A u₀ w₀ α β
  set w := biLanczosW A u₀ w₀ α β
  have hmain : ∀ m ≤ n, ∀ i j, i ≤ m → j ≤ m → w j ⬝ᵥ u i = if i = j then 1 else 0 := by
    intro m; induction m with
    | zero =>
      intro _ i j hi0 hj0
      obtain rfl := Nat.le_zero.mp hi0; obtain rfl := Nat.le_zero.mp hj0
      simpa [u, w] using h0
    | succ k ih =>
      intro hk1
      have ihk := ih (by omega)
      have htildeU_dot : ∀ j ≤ k, w j ⬝ᵥ biLanczosTildeU A u₀ w₀ α β k = 0 := fun j hjk ↦
        biLanczos_dot_tildeU_eq_zero A u₀ w₀ α β ihk (fun r hr ↦ hβ r (by omega)) hjk
      have htildeW_dot : ∀ i ≤ k, biLanczosTildeW A u₀ w₀ α β k ⬝ᵥ u i = 0 := fun i hik ↦
        biLanczos_tildeW_dot_eq_zero A u₀ w₀ α β ihk (fun r hr ↦ hα r (by omega)) hik
      intro i j hi' hj'
      by_cases hi_top : i = k + 1
      · subst hi_top
        by_cases hj_top : j = k + 1
        · subst hj_top
          simp only [u, w, biLanczosU_succ, biLanczosW_succ, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, ↓reduceIte]
          rw [← mul_assoc, ← hαβ k hk1]
          have hαk := hα k hk1; have hβk := hβ k hk1; field_simp
        · simp only [u, biLanczosU_succ, dotProduct_smul, smul_eq_mul,
            htildeU_dot j (by omega), mul_zero, ite_eq_right (Ne.symm hj_top)]
      · by_cases hj_top : j = k + 1
        · subst hj_top
          simp only [w, biLanczosW_succ, smul_dotProduct, smul_eq_mul,
            htildeW_dot i (by omega), mul_zero, ite_eq_right hi_top]
        · exact ihk i j (by omega) (by omega)
  exact hmain n le_rfl i j hi hj

end BiLanczosRecurrence

/-! ### 4. Golub–Kahan lower bidiagonalization positivity, breakdown, and normal equations -/

section GolubKahanProps

private lemma false_of_transpose_mul_eq_mul_of_isUnit {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {U : Matrix (Fin n) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {V : Matrix (Fin n) (Fin m) ℝ} {B : Matrix (Fin m) (Fin (m + 1)) ℝ}
    (hAtU : Aᵀ * U = V * B) : False := by
  have hnot_inj : ¬ Function.Injective B.mulVecLin := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj; simp at hle
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨c, hBc, hc0⟩ := hnot_inj
  have hAt : IsUnit Aᵀ := by
    rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  have hUc : U *ᵥ c = 0 := mulVec_injective_of_isUnit hAt <| by
    rw [mulVec_zero, mulVec_mulVec, hAtU, ← mulVec_mulVec]
    change V *ᵥ B.mulVecLin c = 0; rw [hBc, mulVec_zero]
  have hc_zero : c = 0 := by
    calc c = (Uᵀ * U) *ᵥ c := by rw [hU, one_mulVec]
      _ = 0 := by rw [← mulVec_mulVec, hUc, mulVec_zero]
  exact hc0 hc_zero

/-- **Golub–Kahan step positivity**: $\|A^{\mathsf{T}} u_m - V w\|_2 > 0$ for every
$w \in \mathbb{R}^m$ when $A$ is nonsingular, $U^{\mathsf{T}} U = 1$, and
$A^{\mathsf{T}} u_j \in \mathrm{col}(V)$ for $j < m$. -/
theorem golubKahan_alpha_pos_of_step {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {U : Matrix (Fin n) (Fin (m + 1)) ℝ} (hU : Uᵀ * U = 1)
    {V : Matrix (Fin n) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin m) ℝ}
    (hprev : ∀ j : Fin m, Aᵀ *ᵥ U.col j.castSucc = V *ᵥ B₀.col j)
    (w : Fin m → ℝ) :
    0 < ‖(WithLp.toLp 2 (Aᵀ *ᵥ U.col (Fin.last m) - V *ᵥ w) : EuclideanSpace ℝ (Fin n))‖ := by
  rw [norm_pos_iff, ne_eq, WithLp.toLp_eq_zero]; intro hdiff
  have hlast : Aᵀ *ᵥ U.col (Fin.last m) = V *ᵥ w := sub_eq_zero.mp hdiff
  let B : Matrix (Fin m) (Fin (m + 1)) ℝ :=
    Matrix.of fun r (c : Fin (m + 1)) ↦ Fin.lastCases (w r) (fun j : Fin m ↦ B₀ r j) c
  have hAtU : Aᵀ * U = V * B := by
    ext r c; refine Fin.lastCases ?_ (fun j ↦ ?_) c
    · simpa [B, mulVec_apply_eq_sum, Matrix.mul_apply] using congr_fun hlast r
    · simpa [B, mulVec_apply_eq_sum, Matrix.mul_apply] using congr_fun (hprev j) r
  exact false_of_transpose_mul_eq_mul_of_isUnit hA hU hAtU

/-- Positivity of $\alpha_0 = \|A^{\mathsf{T}} u_0\|_2$ for nonsingular $A$ and unit $u_0$. -/
theorem golubKahan_alpha_zero_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {u₀ : Fin n → ℝ} (hu₀ : u₀ ⬝ᵥ u₀ = 1) :
    0 < ‖(WithLp.toLp 2 (Aᵀ *ᵥ u₀) : EuclideanSpace ℝ (Fin n))‖ := by
  rw [norm_pos_iff, ne_eq, WithLp.toLp_eq_zero]; intro h0
  have hAt : IsUnit Aᵀ := by
    rwa [isUnit_iff_isUnit_det, det_transpose, ← isUnit_iff_isUnit_det]
  have hu_zero : u₀ = 0 := mulVec_injective_of_isUnit hAt (by simpa using h0)
  rw [hu_zero, dotProduct_zero] at hu₀; exact zero_ne_one hu₀

/-- Positivity of $\alpha_{r+1} = \|A^{\mathsf{T}} u_{r+1} - \beta_r v_r\|_2$ at step $r + 1$. -/
theorem golubKahan_alpha_succ_pos {n r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {U : Matrix (Fin n) (Fin (r + 2)) ℝ} (hU : Uᵀ * U = 1)
    {V : Matrix (Fin n) (Fin (r + 1)) ℝ} {B₀ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ}
    (hprev : ∀ j : Fin (r + 1), Aᵀ *ᵥ U.col j.castSucc = V *ᵥ B₀.col j)
    (β_prev : ℝ) :
    0 < ‖(WithLp.toLp 2 (Aᵀ *ᵥ U.col (Fin.last (r + 1)) - β_prev • V.col (Fin.last r)) :
      EuclideanSpace ℝ (Fin n))‖ := by
  have hw : V *ᵥ Pi.single (Fin.last r) β_prev = β_prev • V.col (Fin.last r) := by
    ext i; rw [mulVec_apply_eq_sum, Finset.sum_eq_single (Fin.last r)]
    · simp [mul_comm]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hw]; exact golubKahan_alpha_pos_of_step hA hU hprev (Pi.single (Fin.last r) β_prev)

/-- **Golub–Kahan happy-breakdown solution identity**: $A (x_0 + V y) = b$. -/
theorem golubKahan_happy_breakdown_eq_sol {I K : Type*} [Fintype I] [CommRing K]
    {k : ℕ} [NeZero k] {A : Matrix I I K} {U V : Matrix I (Fin k) K} {L : Matrix (Fin k) (Fin k) K}
    (hAV : A * V = U * L) {b x₀ r₀ : I → K} {β : K} {y : Fin k → K}
    (hr₀ : r₀ = β • (U *ᵥ Pi.single 0 1)) (hres : r₀ = b - A *ᵥ x₀)
    (hLy : L *ᵥ y = β • Pi.single 0 1) :
    A *ᵥ (x₀ + V *ᵥ y) = b := by
  calc A *ᵥ (x₀ + V *ᵥ y) = A *ᵥ x₀ + U *ᵥ (L *ᵥ y) := by
        rw [mulVec_add, mulVec_mulVec, hAV, mulVec_mulVec]
    _ = b := by rw [hLy, mulVec_smul, ← hr₀, hres, add_sub_cancel]

/-- Inverse form of Golub–Kahan happy-breakdown solution recovery when `IsUnit L`. -/
theorem golubKahan_happy_breakdown_inv_eq_sol {I K : Type*} [Fintype I] [CommRing K]
    {k : ℕ} [NeZero k] {A : Matrix I I K} {U V : Matrix I (Fin k) K} {L : Matrix (Fin k) (Fin k) K}
    (hL : IsUnit L) (hAV : A * V = U * L) {b x₀ r₀ : I → K} {β : K}
    (hr₀ : r₀ = β • (U *ᵥ Pi.single 0 1)) (hres : r₀ = b - A *ᵥ x₀) :
    A *ᵥ (x₀ + V *ᵥ (L⁻¹ *ᵥ (β • Pi.single 0 1))) = b := by
  refine golubKahan_happy_breakdown_eq_sol hAV hr₀ hres ?_
  rw [mulVec_mulVec, mul_nonsing_inv L (L.isUnit_iff_isUnit_det.mp hL), one_mulVec]

/-- **Golub–Kahan normal-equations Krylov projection**:
$(A^{\mathsf{T}} A) V = V (L^{\mathsf{T}} L)$ with symmetric tridiagonal $L^{\mathsf{T}} L$. -/
theorem golubKahan_transpose_mul_self_eq {I R : Type*} [Fintype I] [CommRing R] {k : ℕ}
    {A : Matrix I I R} {U V : Matrix I (Fin k) R}
    (α : Fin k → R) (β : Fin (k - 1) → R)
    (hV : Vᵀ * V = 1)
    (hAV : A * V = U * lowerBidiag α β)
    (hAtU : Aᵀ * U = V * (lowerBidiag α β)ᵀ) :
    let L := lowerBidiag α β
    (Aᵀ * A) * V = V * (Lᵀ * L) ∧
      Vᵀ * (Aᵀ * A) * V = Lᵀ * L ∧
      (Lᵀ * L).IsSymm ∧
      (Lᵀ * L).IsTridiagonal := by
  intro L
  have hAtAV : (Aᵀ * A) * V = V * (Lᵀ * L) := by
    calc (Aᵀ * A) * V = (Aᵀ * U) * L := by rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc]
      _ = V * (Lᵀ * L) := by rw [hAtU, Matrix.mul_assoc]
  have hproj : Vᵀ * (Aᵀ * A) * V = Lᵀ * L := by
    calc Vᵀ * (Aᵀ * A) * V = (Vᵀ * V) * (Lᵀ * L) := by
          rw [Matrix.mul_assoc, hAtAV, ← Matrix.mul_assoc]
      _ = Lᵀ * L := by rw [hV, Matrix.one_mul]
  have hsymm : (Lᵀ * L).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]
  have htri : (Lᵀ * L).IsTridiagonal := by
    have hmul := (isUpperBidiagonal_upperBidiag α β).isTridiagonal_mul_transpose_self
    rw [← lowerBidiag_transpose, transpose_transpose] at hmul
    exact hmul
  exact ⟨hAtAV, hproj, hsymm, htri⟩

end GolubKahanProps

end Matrix

/-! ### 5. Sonneveld CGS polynomial-squaring recurrences -/

namespace Polynomial

section CGSPoly
variable {R : Type*} [CommRing R]

/-- Coupled BiCG polynomial state $(\varphi_i, \psi_{i+1})$. -/
@[expose] noncomputable def bicgPair (lam mu : ℕ → R) : ℕ → R[X] × R[X]
  | 0 => (1, 1)
  | i + 1 =>
    let st := bicgPair lam mu i
    let φ1 := st.1 - C (lam (i + 1)) * X * st.2
    (φ1, φ1 + C (mu (i + 1)) * st.2)

/-- BiCG residual polynomial $\varphi_i \in R[X]$. -/
@[expose] noncomputable def bicgPhi (lam mu : ℕ → R) (i : ℕ) : R[X] := (bicgPair lam mu i).1

/-- BiCG direction polynomial $\psi_i \in R[X]$. -/
@[expose] noncomputable def bicgPsi (lam mu : ℕ → R) : ℕ → R[X]
  | 0 => 0
  | i + 1 => (bicgPair lam mu i).2

/-- Base identity $\varphi_0 = 1$. -/
@[simp, grind =] theorem bicgPhi_zero (lam mu : ℕ → R) : bicgPhi lam mu 0 = 1 := rfl

/-- Base identity $\psi_0 = 0$. -/
@[simp, grind =] theorem bicgPsi_zero (lam mu : ℕ → R) : bicgPsi lam mu 0 = 0 := rfl

/-- Base identity $\psi_1 = 1$. -/
@[simp, grind =] theorem bicgPsi_one (lam mu : ℕ → R) : bicgPsi lam mu 1 = 1 := rfl

/-- Recurrence $\varphi_{i+1} = \varphi_i - \lambda_{i+1} X \psi_{i+1}$. -/
@[simp, grind =] theorem bicgPhi_succ (lam mu : ℕ → R) (i : ℕ) :
    bicgPhi lam mu (i + 1) = bicgPhi lam mu i - C (lam (i + 1)) * X * bicgPsi lam mu (i + 1) := rfl

/-- Recurrence $\psi_{i+2} = \varphi_{i+1} + \mu_{i+1} \psi_{i+1}$. -/
@[simp, grind =] theorem bicgPsi_succ_succ (lam mu : ℕ → R) (i : ℕ) :
    bicgPsi lam mu (i + 2) =
      bicgPhi lam mu (i + 1) + C (mu (i + 1)) * bicgPsi lam mu (i + 1) := rfl

/-- Coupled CGS polynomial triple $(\Phi_i, \Psi_{i+1}, \Gamma_i)$. -/
@[expose] noncomputable def cgsTriple (lam mu : ℕ → R) : ℕ → R[X] × R[X] × R[X]
  | 0 => (1, 1, 1)
  | i + 1 =>
    let st := cgsTriple lam mu i
    let Ω1 := st.2.2 - C (lam (i + 1)) * X * st.2.1
    let Φ1 := st.1 - C (lam (i + 1)) * X * (st.2.2 + Ω1)
    let Γ1 := Φ1 + C (mu (i + 1)) * Ω1
    let Ψ2 := Γ1 + C (mu (i + 1)) * (Ω1 + C (mu (i + 1)) * st.2.1)
    (Φ1, Ψ2, Γ1)

/-- CGS squared residual polynomial $\Phi_i \in R[X]$. -/
@[expose] noncomputable def cgsPhi (lam mu : ℕ → R) (i : ℕ) : R[X] := (cgsTriple lam mu i).1

/-- CGS squared direction polynomial $\Psi_i \in R[X]$. -/
@[expose] noncomputable def cgsPsi (lam mu : ℕ → R) : ℕ → R[X]
  | 0 => 0
  | i + 1 => (cgsTriple lam mu i).2.1

/-- CGS mixed polynomial $\Gamma_i \in R[X]$. -/
@[expose] noncomputable def cgsGamma (lam mu : ℕ → R) (i : ℕ) : R[X] := (cgsTriple lam mu i).2.2

/-- CGS mixed polynomial $\Omega_i \in R[X]$. -/
@[expose] noncomputable def cgsOmega (lam mu : ℕ → R) : ℕ → R[X]
  | 0 => 0
  | i + 1 => cgsGamma lam mu i - C (lam (i + 1)) * X * cgsPsi lam mu (i + 1)

/-- Base identity $\Phi_0 = 1$. -/
@[simp, grind =] theorem cgsPhi_zero (lam mu : ℕ → R) : cgsPhi lam mu 0 = 1 := rfl

/-- Base identity $\Psi_0 = 0$. -/
@[simp, grind =] theorem cgsPsi_zero (lam mu : ℕ → R) : cgsPsi lam mu 0 = 0 := rfl

/-- Base identity $\Psi_1 = 1$. -/
@[simp, grind =] theorem cgsPsi_one (lam mu : ℕ → R) : cgsPsi lam mu 1 = 1 := rfl

/-- Base identity $\Omega_0 = 0$. -/
@[simp, grind =] theorem cgsOmega_zero (lam mu : ℕ → R) : cgsOmega lam mu 0 = 0 := rfl

/-- Base identity $\Gamma_0 = 1$. -/
@[simp, grind =] theorem cgsGamma_zero (lam mu : ℕ → R) : cgsGamma lam mu 0 = 1 := rfl

/-- Recurrence $\Omega_{i+1} = \Gamma_i - \lambda_{i+1} X \Psi_{i+1}$. -/
@[simp, grind =] theorem cgsOmega_succ (lam mu : ℕ → R) (i : ℕ) :
    cgsOmega lam mu (i + 1) =
      cgsGamma lam mu i - C (lam (i + 1)) * X * cgsPsi lam mu (i + 1) := rfl

/-- Recurrence $\Phi_{i+1} = \Phi_i - \lambda_{i+1} X (\Gamma_i + \Omega_{i+1})$. -/
@[simp, grind =] theorem cgsPhi_succ (lam mu : ℕ → R) (i : ℕ) :
    cgsPhi lam mu (i + 1) =
      cgsPhi lam mu i - C (lam (i + 1)) * X * (cgsGamma lam mu i + cgsOmega lam mu (i + 1)) := rfl

/-- Recurrence $\Gamma_{i+1} = \Phi_{i+1} + \mu_{i+1} \Omega_{i+1}$. -/
@[simp, grind =] theorem cgsGamma_succ (lam mu : ℕ → R) (i : ℕ) :
    cgsGamma lam mu (i + 1) = cgsPhi lam mu (i + 1) + C (mu (i + 1)) * cgsOmega lam mu (i + 1) :=
      rfl

/-- Recurrence $\Psi_{i+2} = \Gamma_{i+1} + \mu_{i+1} (\Omega_{i+1} + \mu_{i+1} \Psi_{i+1})$. -/
@[simp, grind =] theorem cgsPsi_succ_succ (lam mu : ℕ → R) (i : ℕ) :
    cgsPsi lam mu (i + 2) =
      cgsGamma lam mu (i + 1) +
        C (mu (i + 1)) * (cgsOmega lam mu (i + 1) + C (mu (i + 1)) * cgsPsi lam mu (i + 1)) := rfl

private lemma cgs_squaring_induction (lam mu : ℕ → R) (i : ℕ) :
    cgsPhi lam mu i = bicgPhi lam mu i ^ 2 ∧
      cgsPsi lam mu (i + 1) = bicgPsi lam mu (i + 1) ^ 2 ∧
      cgsGamma lam mu i = bicgPhi lam mu i * bicgPsi lam mu (i + 1) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hΦ, hΨ, hΓ⟩
    have hΩ : cgsOmega lam mu (k + 1) = bicgPhi lam mu (k + 1) * bicgPsi lam mu (k + 1) := by
      rw [cgsOmega_succ, hΓ, hΨ, bicgPhi_succ]; ring
    have hΦ1 : cgsPhi lam mu (k + 1) = bicgPhi lam mu (k + 1) ^ 2 := by
      rw [cgsPhi_succ, hΦ, hΓ, hΩ, bicgPhi_succ]; ring
    have hΓ1 : cgsGamma lam mu (k + 1) = bicgPhi lam mu (k + 1) * bicgPsi lam mu (k + 2) := by
      rw [cgsGamma_succ, hΦ1, hΩ, bicgPsi_succ_succ]; ring
    have hΨ2 : cgsPsi lam mu (k + 2) = bicgPsi lam mu (k + 2) ^ 2 := by
      rw [cgsPsi_succ_succ, hΓ1, hΩ, hΨ, bicgPsi_succ_succ]; ring
    exact ⟨hΦ1, hΨ2, hΓ1⟩

/-- Sonneveld CGS residual polynomial squaring identity $\Phi_i = \varphi_i^2$. -/
theorem cgsPhi_eq_bicgPhi_sq (lam mu : ℕ → R) (i : ℕ) :
    cgsPhi lam mu i = bicgPhi lam mu i ^ 2 := (cgs_squaring_induction lam mu i).1

/-- Sonneveld CGS direction polynomial squaring identity $\Psi_i = \psi_i^2$. -/
theorem cgsPsi_eq_bicgPsi_sq (lam mu : ℕ → R) (i : ℕ) :
    cgsPsi lam mu i = bicgPsi lam mu i ^ 2 := by
  cases i with
  | zero => simp
  | succ k => exact (cgs_squaring_induction lam mu k).2.1

/-- Sonneveld CGS mixed polynomial identity $\Omega_i = \varphi_i \psi_i$. -/
theorem cgsOmega_eq_bicgPhi_mul_bicgPsi (lam mu : ℕ → R) (i : ℕ) :
    cgsOmega lam mu i = bicgPhi lam mu i * bicgPsi lam mu i := by
  cases i with
  | zero => simp
  | succ k =>
    rw [cgsOmega_succ, (cgs_squaring_induction lam mu k).2.2,
      (cgs_squaring_induction lam mu k).2.1, bicgPhi_succ]; ring

/-- Sonneveld CGS mixed polynomial identity $\Gamma_i = \varphi_i \psi_{i+1}$. -/
theorem cgsGamma_eq_bicgPhi_mul_bicgPsi_succ (lam mu : ℕ → R) (i : ℕ) :
    cgsGamma lam mu i = bicgPhi lam mu i * bicgPsi lam mu (i + 1) :=
  (cgs_squaring_induction lam mu i).2.2

end CGSPoly
end Polynomial

/-! ### 6. Positive and negative non-vacuity witnesses -/

namespace Matrix

/-- Positive and negative `Fin 2` witnesses for tridiagonal diagonal symmetrization. -/
theorem exists_tridiagSymmScale_fin_two :
    (∃ (α γ β : ℕ → ℚ),
      let T := tridiagonalMatrix α γ β 2
      let F := diagonal (tridiagSymmScale α β 2)
      T ≠ Tᵀ ∧ F * T * F⁻¹ = Tᵀ) ∧
    (∃ (α γ β : ℕ → ℚ),
      let T := tridiagonalMatrix α γ β 2
      ∀ d : Fin 2 → ℚ, diagonal d * T * (diagonal d)⁻¹ ≠ Tᵀ) := by
  refine ⟨⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 4, ?_, ?_⟩,
    ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, fun d h ↦ ?_⟩⟩
  · intro h; have h10 := congr_fun (congr_fun h 1) 0; simp at h10
  · exact diagonal_tridiagSymmScale_mul_tridiagonalMatrix_mul_inv (n := 2) (fun _ ↦ (1 : ℚ))
      (fun _ ↦ 2) (fun _ ↦ 4) (fun _ _ ↦ ⟨one_ne_zero, by norm_num⟩)
  · have h10 := congr_fun (congr_fun h 1) 0; simp [Matrix.mul_apply] at h10

/-- Concrete non-degenerate `Fin 2` witness for `Matrix.biLanczos_biorthonormal` with a
nonsymmetric `2 × 2` matrix $A$ and distinct starting vectors $u_0 \ne w_0$. -/
theorem exists_biLanczos_biorthonormal_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ) (u₀ w₀ : Fin 2 → ℚ) (α β : ℕ → ℚ),
      A ≠ Aᵀ ∧ u₀ ≠ w₀ ∧
      w₀ ⬝ᵥ u₀ = 1 ∧
      (∀ r < 1, α r ≠ 0) ∧
      (∀ r < 1, β r ≠ 0) ∧
      (∀ r < 1, α r * β r =
        (biLanczosTildeW A u₀ w₀ α β r) ⬝ᵥ (biLanczosTildeU A u₀ w₀ α β r)) ∧
      ∀ {i j : ℕ}, i ≤ 1 → j ≤ 1 →
        (biLanczosW A u₀ w₀ α β j) ⬝ᵥ (biLanczosU A u₀ w₀ α β i) = if i = j then 1 else 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 3, 0]
  let u₀ : Fin 2 → ℚ := ![1, 0]
  let w₀ : Fin 2 → ℚ := ![1, 1]
  let α : ℕ → ℚ := fun _ ↦ 2
  let β : ℕ → ℚ := fun _ ↦ -3
  have hAt : A ≠ Aᵀ := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A] at h01
  have huw : u₀ ≠ w₀ := fun h ↦ by
    have h1 := congr_fun h 1
    simp [u₀, w₀] at h1
  have h0 : w₀ ⬝ᵥ u₀ = 1 := by simp [u₀, w₀, dotProduct]
  have hα : ∀ r < 1, α r ≠ 0 := fun r hr ↦ by
    rcases Nat.lt_one_iff.mp hr with rfl; norm_num [α]
  have hβ : ∀ r < 1, β r ≠ 0 := fun r hr ↦ by
    rcases Nat.lt_one_iff.mp hr with rfl; norm_num [β]
  have hαβ : ∀ r < 1, α r * β r =
      (biLanczosTildeW A u₀ w₀ α β r) ⬝ᵥ (biLanczosTildeU A u₀ w₀ α β r) := fun r hr ↦ by
    rcases Nat.lt_one_iff.mp hr with rfl
    have hAu : A *ᵥ u₀ = ![1, 3] := by
      ext i; fin_cases i <;> simp [A, u₀, mulVec_apply_eq_sum, Fin.sum_univ_two]
    have hAtw : Aᵀ *ᵥ w₀ = ![4, 2] := by
      ext i
      fin_cases i
      · simp [A, w₀, mulVec_apply_eq_sum, Fin.sum_univ_two]; norm_num
      · simp [A, w₀, mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp [biLanczosTildeW, biLanczosTildeU, biLanczosDiag, hAu, hAtw, u₀, w₀, α, β, dotProduct]
    norm_num
  exact ⟨A, u₀, w₀, α, β, hAt, huw, h0, hα, hβ, hαβ,
    fun hi hj ↦ biLanczos_biorthonormal A u₀ w₀ α β h0 hα hβ hαβ hi hj⟩

end Matrix

namespace Polynomial

/-- Positive and negative `Fin`-step witnesses for CGS polynomial squaring. -/
theorem exists_cgs_poly_identity_fin (R : Type*) [CommRing R] [Nontrivial R] :
    let lam : ℕ → R := fun _ ↦ 1
    let mu : ℕ → R := fun _ ↦ 1
    cgsPhi lam mu 1 = bicgPhi lam mu 1 ^ 2 ∧
      cgsPhi lam mu 1 = (1 - X) ^ 2 ∧
      cgsPhi lam mu 1 ≠ bicgPhi lam mu 1 := by
  intro lam mu
  have hsq := cgsPhi_eq_bicgPhi_sq lam mu 1
  have hφ1 : bicgPhi lam mu 1 = 1 - X := by simp [lam]
  refine ⟨hsq, by rw [hsq, hφ1], fun hne ↦ ?_⟩
  rw [hsq, hφ1] at hne
  have hc2 := congrArg (fun p : R[X] ↦ p.coeff 2) hne
  have hpoly : ((1 - X : R[X]) ^ 2) = 1 - 2 * X + X ^ 2 := by ring
  rw [hpoly, coeff_add, coeff_sub, coeff_sub, coeff_X_pow] at hc2
  simp [coeff_one, coeff_X] at hc2

end Polynomial
