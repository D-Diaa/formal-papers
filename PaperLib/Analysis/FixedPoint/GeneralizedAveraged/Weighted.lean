module

public import PaperLib.Analysis.FixedPoint.GeneralizedAveraged.Defs
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.ProximalGradient

import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Weighted-Norm, Coordinatewise $\ell_1$, and Convex-Optimization GAN Operators

This module extends `PaperLib.Analysis.FixedPoint.GeneralizedAveraged.Defs` under standard Lean
axioms to weighted quadratic norms, coordinatewise $\ell_1$ norms, and Hilbert-space convex
optimization operators:

1. **Weighted quadratic norms (`H.PosDef`)**:
   `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged`,
   `PaperLib.GeneralizedAveraged.IsWeightedAveraged`, and
   `PaperLib.GeneralizedAveraged.IsWeightedFirmlyNonexpansive` on `EuclideanSpace ℝ ι`, Gram-factor
   conjugation equivalences (`PaperLib.GeneralizedAveraged.isWeightedGeneralizedAveraged_iff_conj`,
   `PaperLib.GeneralizedAveraged.isWeightedGeneralizedAveraged_iff_exists_conj`), characterizations
   (`PaperLib.GeneralizedAveraged.isWeightedAveraged_iff_isWeightedGeneralizedAveraged_two`,
   `PaperLib.GeneralizedAveraged.isWeightedFirmlyNonexpansive_iff_inner`), composition
   (`PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.comp`), and exponent monotonicity
   (`PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.mono_exponent`).
2. **Coordinatewise $\ell_1$ norms**: `PaperLib.GeneralizedAveraged.l1Norm`,
   `PaperLib.GeneralizedAveraged.IsL1GeneralizedAveraged`, `PiLp 1` transfer
   (`PaperLib.GeneralizedAveraged.isL1GeneralizedAveraged_iff_piLp_one`), and coordinatewise
   separability at $\gamma = 1$ (`PaperLib.GeneralizedAveraged.isL1GeneralizedAveraged_one_pi`).
3. **Convex optimization operators**:
   `PaperLib.GeneralizedAveraged.isAveraged_sub_smul_of_isCocoercive`,
   `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_two_sub_smul_of_isCocoercive`,
   `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_two_sub_smul_grad`,
   `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_two_proxGradStep`,
   `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_one_sub_smul_deriv`, and
   `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_one_sub_smul_grad_of_bilipschitz`.
4. **Nontrivial separation witnesses**: private examples verifying weighted-GAN, $\ell_1$-GAN,
   and one-dimensional and anisotropic quadratic gradient-descent separations.

## Main declarations

- Weighted GAN:
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged`,
  `PaperLib.GeneralizedAveraged.isWeightedGeneralizedAveraged_def`,
  `PaperLib.GeneralizedAveraged.isWeightedGeneralizedAveraged_iff`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.pos_exp`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.pos_const`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.ineq`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.fixedPt_ineq`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.mono_const`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.weightedDist_le`,
  `PaperLib.GeneralizedAveraged.isWeightedGeneralizedAveraged_one_iff`,
  `PaperLib.GeneralizedAveraged.isWeightedGeneralizedAveraged_id`,
  `PaperLib.GeneralizedAveraged.isWeightedGeneralizedAveraged_const`,
  `PaperLib.GeneralizedAveraged.isWeightedGeneralizedAveraged_iff_conj`,
  `PaperLib.GeneralizedAveraged.isWeightedGeneralizedAveraged_iff_exists_conj`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.continuous`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.comp`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.mono_exponent`,
  `PaperLib.GeneralizedAveraged.IsWeightedGeneralizedAveraged.mono_exponent_of_one_le`,
  `PaperLib.GeneralizedAveraged.IsWeightedAveraged`,
  `PaperLib.GeneralizedAveraged.isWeightedAveraged_def`,
  `PaperLib.GeneralizedAveraged.isWeightedAveraged_iff`,
  `PaperLib.GeneralizedAveraged.isWeightedAveraged_one_iff`,
  `PaperLib.GeneralizedAveraged.isWeightedAveraged_iff_conj`,
  `PaperLib.GeneralizedAveraged.isWeightedAveraged_iff_exists_conj`,
  `PaperLib.GeneralizedAveraged.isWeightedAveraged_iff_isWeightedGeneralizedAveraged_two`,
  `PaperLib.GeneralizedAveraged.IsWeightedFirmlyNonexpansive`,
  `PaperLib.GeneralizedAveraged.isWeightedFirmlyNonexpansive_def`,
  `PaperLib.GeneralizedAveraged.isWeightedFirmlyNonexpansive_iff`,
  `PaperLib.GeneralizedAveraged.isWeightedFirmlyNonexpansive_one_iff`,
  `PaperLib.GeneralizedAveraged.isWeightedFirmlyNonexpansive_iff_conj`,
  `PaperLib.GeneralizedAveraged.isWeightedFirmlyNonexpansive_iff_isWeightedAveraged_one_half`,
  `PaperLib.GeneralizedAveraged.isWeightedFirmlyNonexpansive_iff_inner`, and
PaperLib.GeneralizedAveraged.isWeightedFirmlyNonexpansive_iff_isWeightedGeneralizedAveraged_two_one
  (weighted firm nonexpansiveness characterizations).
- Coordinatewise $\ell_1$ GAN:
  `PaperLib.GeneralizedAveraged.l1Norm`,
  `PaperLib.GeneralizedAveraged.l1Norm_def`,
  `PaperLib.GeneralizedAveraged.l1Norm_nonneg`,
  `PaperLib.GeneralizedAveraged.l1Norm_zero`,
  `PaperLib.GeneralizedAveraged.l1Norm_neg`,
  `PaperLib.GeneralizedAveraged.l1Norm_smul`,
  `PaperLib.GeneralizedAveraged.l1Norm_add_le`,
  `PaperLib.GeneralizedAveraged.l1Norm_eq_zero_iff`,
  `PaperLib.GeneralizedAveraged.l1Norm_eq_norm_piLp_one`,
  `PaperLib.GeneralizedAveraged.IsL1GeneralizedAveraged`,
  `PaperLib.GeneralizedAveraged.isL1GeneralizedAveraged_def`,
  `PaperLib.GeneralizedAveraged.isL1GeneralizedAveraged_iff`,
  `PaperLib.GeneralizedAveraged.IsL1GeneralizedAveraged.pos_exp`,
  `PaperLib.GeneralizedAveraged.IsL1GeneralizedAveraged.pos_const`,
  `PaperLib.GeneralizedAveraged.IsL1GeneralizedAveraged.ineq`,
  `PaperLib.GeneralizedAveraged.IsL1GeneralizedAveraged.mono_const`,
  `PaperLib.GeneralizedAveraged.isL1GeneralizedAveraged_iff_piLp_one`,
  `PaperLib.GeneralizedAveraged.IsL1GeneralizedAveraged.comp`,
  `PaperLib.GeneralizedAveraged.IsL1GeneralizedAveraged.mono_exponent`,
  `PaperLib.GeneralizedAveraged.isL1GeneralizedAveraged_one_pi`.
- Convex optimization GAN:
  `PaperLib.GeneralizedAveraged.isAveraged_sub_smul_of_isCocoercive`,
  `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_two_sub_smul_of_isCocoercive`,
  `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_two_sub_smul_grad`,
  `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_two_proxGradStep`,
  `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_one_sub_smul_deriv`,
  `PaperLib.GeneralizedAveraged.isGeneralizedAveraged_one_sub_smul_grad_of_bilipschitz`.

## References

* P. L. Combettes, *Solving monotone inclusions via compositions of nonexpansive averaged
  operators*, Optimization **53** (2004), 475–504, `doi:10.1080/02331930412331327157`.
* P. L. Combettes and I. Yamada, *Compositions and convex combinations of averaged nonexpansive
  operators*, J. Math. Anal. Appl. **425** (2015), 55–70, `doi:10.1016/j.jmaa.2014.11.044`.
* Hong-Kun Xu, *Averaged mappings and the gradient-projection algorithm*, J. Optim. Theory Appl.
  **150** (2011), 360–378, `doi:10.1007/s10957-011-9837-z`.
* A. Pazy, *On the asymptotic behavior of semigroups of nonlinear contractions in Hilbert space*,
  J. Funct. Anal. **27** (1978), 292–307, `doi:10.1016/0022-1236(78)90010-1`.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, 2nd ed., Springer, 2017, `doi:10.1007/978-3-319-48311-5`.
* Kazimierz Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University
  Press, 1990, `doi:10.1017/cbo9780511526152`.
-/

public section

namespace PaperLib.GeneralizedAveraged

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix NNReal RealInnerProductSpace

/-! ### Weighted Quadratic GAN, Averaged, and Firmly Nonexpansive Operators -/

section WeightedGAN

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma exists_gram_factor_det_ne_zero {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    ∃ A : Matrix ι ι ℝ, A.det ≠ 0 ∧ Aᵀ * A = H := by
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hH.posSemidef
  have hAT : Aᵀ * A = H := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.symm
  have hunit : IsUnit A := (Matrix.isUnit_iff_posDef_of_transpose_mul_self hAT).mpr hH
  exact ⟨A, ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero, hAT⟩

private lemma norm_toEuclideanCLE_sub_eq_weightedNorm {A H : Matrix ι ι ℝ} (hAT : Aᵀ * A = H)
    (hdet : A.det ≠ 0) (u v : EuclideanSpace ℝ ι) :
    ‖A.toEuclideanCLE hdet u - A.toEuclideanCLE hdet v‖ = Matrix.weightedNorm H (u - v) := by
  rw [← map_sub, Matrix.toEuclideanCLE_apply, Matrix.weightedNorm_eq_norm_toEuclideanLin hAT]

/-- A map $T$ on `EuclideanSpace ℝ ι` is *$(\gamma, \mu)$-generalized averaged with respect to the
weighted quadratic norm* of $H$ if $\gamma > 0$, $\mu > 0$, and
$\|T(x) - T(y)\|_H^\gamma + \mu \|(x - T(x)) - (y - T(y))\|_H^\gamma \le \|x - y\|_H^\gamma$
for all $x, y$. -/
@[expose] def IsWeightedGeneralizedAveraged (H : Matrix ι ι ℝ) (γ μ : ℝ)
    (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  0 < γ ∧ 0 < μ ∧ ∀ x y : EuclideanSpace ℝ ι, Matrix.weightedNorm H (T x - T y) ^ γ +
    μ * Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ γ ≤ Matrix.weightedNorm H (x - y) ^ γ

/-- Definitional equality for `IsWeightedGeneralizedAveraged`. -/
theorem isWeightedGeneralizedAveraged_def (H : Matrix ι ι ℝ) (γ μ : ℝ)
    (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsWeightedGeneralizedAveraged H γ μ T = (0 < γ ∧ 0 < μ ∧ ∀ x y : EuclideanSpace ℝ ι,
      Matrix.weightedNorm H (T x - T y) ^ γ + μ * Matrix.weightedNorm H ((x - T x) -
        (y - T y)) ^ γ ≤ Matrix.weightedNorm H (x - y) ^ γ) := rfl

/-- Characterization of `IsWeightedGeneralizedAveraged`. -/
@[grind =]
theorem isWeightedGeneralizedAveraged_iff {H : Matrix ι ι ℝ} {γ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedGeneralizedAveraged H γ μ T ↔ (0 < γ ∧ 0 < μ ∧ ∀ x y : EuclideanSpace ℝ ι,
      Matrix.weightedNorm H (T x - T y) ^ γ + μ * Matrix.weightedNorm H ((x - T x) -
        (y - T y)) ^ γ ≤ Matrix.weightedNorm H (x - y) ^ γ) := Iff.rfl

/-- The exponent $\gamma$ of a weighted $(\gamma, \mu)$-GAN operator is strictly positive. -/
theorem IsWeightedGeneralizedAveraged.pos_exp {H : Matrix ι ι ℝ} {γ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hT : IsWeightedGeneralizedAveraged H γ μ T) :
    0 < γ := hT.1

/-- The averaging weight $\mu$ of a weighted $(\gamma, \mu)$-GAN operator is strictly positive. -/
theorem IsWeightedGeneralizedAveraged.pos_const {H : Matrix ι ι ℝ} {γ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hT : IsWeightedGeneralizedAveraged H γ μ T) :
    0 < μ := hT.2.1

/-- Pointwise defining inequality of a weighted $(\gamma, \mu)$-GAN operator. -/
theorem IsWeightedGeneralizedAveraged.ineq {H : Matrix ι ι ℝ} {γ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hT : IsWeightedGeneralizedAveraged H γ μ T)
    (x y : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm H (T x - T y) ^ γ + μ * Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ γ ≤
      Matrix.weightedNorm H (x - y) ^ γ := hT.2.2 x y

/-- Fixed-point specialization of `IsWeightedGeneralizedAveraged`: if $\bar{x} \in \mathrm{Fix}(T)$,
then $\|T(x) - \bar{x}\|_H^\gamma + \mu \|x - T(x)\|_H^\gamma \le \|x - \bar{x}\|_H^\gamma$. -/
theorem IsWeightedGeneralizedAveraged.fixedPt_ineq {H : Matrix ι ι ℝ} {γ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hT : IsWeightedGeneralizedAveraged H γ μ T)
    (x : EuclideanSpace ℝ ι) {xBar : EuclideanSpace ℝ ι} (hxBar : xBar ∈ Function.fixedPoints T) :
    Matrix.weightedNorm H (T x - xBar) ^ γ + μ * Matrix.weightedNorm H (x - T x) ^ γ ≤
      Matrix.weightedNorm H (x - xBar) ^ γ := by
  have hxBar_eq : T xBar = xBar := hxBar
  simpa only [hxBar_eq, sub_self, sub_zero] using hT.ineq x xBar

/-- Monotonicity of `IsWeightedGeneralizedAveraged` in $\mu$: any $0 < \mu' \le \mu$ stays valid. -/
theorem IsWeightedGeneralizedAveraged.mono_const {H : Matrix ι ι ℝ} {γ μ μ' : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hT : IsWeightedGeneralizedAveraged H γ μ T)
    (hμ' : 0 < μ') (hle : μ' ≤ μ) : IsWeightedGeneralizedAveraged H γ μ' T := by
  refine ⟨hT.pos_exp, hμ', fun x y ↦ ?_⟩
  have hmul : μ' * Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ γ ≤
      μ * Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ γ :=
    mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (Matrix.weightedNorm_nonneg H _) _)
  linarith [hT.ineq x y]

/-- Every weighted $(\gamma, \mu)$-GAN operator is nonexpansive in `Matrix.weightedDist H`. -/
theorem IsWeightedGeneralizedAveraged.weightedDist_le {H : Matrix ι ι ℝ} {γ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hT : IsWeightedGeneralizedAveraged H γ μ T)
    (x y : EuclideanSpace ℝ ι) : Matrix.weightedDist H (T x) (T y) ≤ Matrix.weightedDist H x y := by
  rw [Matrix.weightedDist_def, Matrix.weightedDist_def]
  have hnonneg : 0 ≤ μ * Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ γ :=
    mul_nonneg hT.pos_const.le (Real.rpow_nonneg (Matrix.weightedNorm_nonneg H _) _)
  have hpow : Matrix.weightedNorm H (T x - T y) ^ γ ≤ Matrix.weightedNorm H (x - y) ^ γ := by
    linarith [hT.ineq x y]
  exact (Real.rpow_le_rpow_iff (Matrix.weightedNorm_nonneg H _)
    (Matrix.weightedNorm_nonneg H _) hT.pos_exp).mp hpow

/-- For `1`, weighted GAN reduces to standard `IsGeneralizedAveraged`. -/
@[grind =]
theorem isWeightedGeneralizedAveraged_one_iff {γ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedGeneralizedAveraged (1 : Matrix ι ι ℝ) γ μ T ↔ IsGeneralizedAveraged γ μ T := by
  simp [isWeightedGeneralizedAveraged_iff, isGeneralizedAveraged_iff]

/-- The identity map is weighted $(\gamma, \mu)$-GAN for all $\gamma > 0$, $\mu > 0$, and $H$. -/
theorem isWeightedGeneralizedAveraged_id {H : Matrix ι ι ℝ} {γ μ : ℝ} (hγ : 0 < γ) (hμ : 0 < μ) :
    IsWeightedGeneralizedAveraged H γ μ (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :=
  ⟨hγ, hμ, fun x y ↦ by simp [Real.zero_rpow hγ.ne']⟩

/-- Any constant map is weighted $(\gamma, \mu)$-GAN whenever $\gamma > 0$ and $0 < \mu \le 1$. -/
theorem isWeightedGeneralizedAveraged_const {H : Matrix ι ι ℝ} {γ μ : ℝ} (hγ : 0 < γ)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (c : EuclideanSpace ℝ ι) :
    IsWeightedGeneralizedAveraged H γ μ (fun _ : EuclideanSpace ℝ ι ↦ c) := by
  refine ⟨hγ, hμ0, fun x y ↦ ?_⟩
  rw [sub_self, Matrix.weightedNorm_zero, Real.zero_rpow hγ.ne', zero_add,
    show (x - c) - (y - c) = x - y by abel]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Matrix.weightedNorm_nonneg H _) _) hμ1

/-- **Gram-factor conjugation equivalence for `IsWeightedGeneralizedAveraged`**: whenever
$A^{\mathsf{T}} A = H$ and $\det A \ne 0$, an operator $T$ is weighted $(\gamma, \mu)$-GAN for $H$
if and only if its conjugate $e \circ T \circ e^{-1}$ (for `e = A.toEuclideanCLE hdet`) is
$(\gamma, \mu)$-GAN in the standard Euclidean norm. -/
theorem isWeightedGeneralizedAveraged_iff_conj {A H : Matrix ι ι ℝ} (hAT : Aᵀ * A = H)
    (hdet : A.det ≠ 0) {γ μ : ℝ} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedGeneralizedAveraged H γ μ T ↔
      IsGeneralizedAveraged γ μ (A.toEuclideanCLE hdet ∘ T ∘ (A.toEuclideanCLE hdet).symm) := by
  let e := A.toEuclideanCLE hdet
  let T' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := e ∘ T ∘ e.symm
  have hpt : ∀ x y : EuclideanSpace ℝ ι,
      (‖T' (e x) - T' (e y)‖ ^ γ + μ * ‖(e x - T' (e x)) - (e y - T' (e y))‖ ^ γ ≤
          ‖e x - e y‖ ^ γ) ↔
        (Matrix.weightedNorm H (T x - T y) ^ γ +
            μ * Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ γ ≤
          Matrix.weightedNorm H (x - y) ^ γ) := fun x y ↦ by
    have h1 : T' (e x) - T' (e y) = e (T x) - e (T y) := by
      simp only [T', Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have h2 : (e x - T' (e x)) - (e y - T' (e y)) = e (x - T x) - e (y - T y) := by
      simp only [T', Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, map_sub]
    rw [h1, h2, norm_toEuclideanCLE_sub_eq_weightedNorm hAT hdet,
      norm_toEuclideanCLE_sub_eq_weightedNorm hAT hdet,
      norm_toEuclideanCLE_sub_eq_weightedNorm hAT hdet]
  rw [isWeightedGeneralizedAveraged_iff, isGeneralizedAveraged_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z w ↦ ?_, fun h x y ↦ ?_⟩
  · simpa only [ContinuousLinearEquiv.apply_symm_apply] using
      (hpt (e.symm z) (e.symm w)).mpr (h (e.symm z) (e.symm w))
  · exact (hpt x y).mp (h (e x) (e y))

/-- **Existential Gram-factor conjugation equivalence for SPD matrices**: for any positive-definite
matrix $H$, $T$ is weighted $(\gamma, \mu)$-GAN for $H$ if and only if there exists an invertible
Gram factor $A$ with $A^{\mathsf{T}} A = H$ such that $e \circ T \circ e^{-1}$ is
$(\gamma, \mu)$-GAN in the standard Euclidean norm. -/
theorem isWeightedGeneralizedAveraged_iff_exists_conj {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {γ μ : ℝ} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedGeneralizedAveraged H γ μ T ↔
      ∃ (A : Matrix ι ι ℝ) (hdet : A.det ≠ 0), Aᵀ * A = H ∧
        IsGeneralizedAveraged γ μ (A.toEuclideanCLE hdet ∘ T ∘ (A.toEuclideanCLE hdet).symm) := by
  refine ⟨fun hT ↦ ?_, fun ⟨A, hdet, hAT, hT'⟩ ↦
    (isWeightedGeneralizedAveraged_iff_conj hAT hdet).mpr hT'⟩
  obtain ⟨A, hdet, hAT⟩ := exists_gram_factor_det_ne_zero hH
  exact ⟨A, hdet, hAT, (isWeightedGeneralizedAveraged_iff_conj hAT hdet).mp hT⟩

/-- Every weighted $(\gamma, \mu)$-GAN operator with respect to a positive-definite matrix $H$ is
continuous. -/
theorem IsWeightedGeneralizedAveraged.continuous {H : Matrix ι ι ℝ} (hH : H.PosDef) {γ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT : IsWeightedGeneralizedAveraged H γ μ T) : Continuous T := by
  obtain ⟨A, hdet, _, hT'⟩ := (isWeightedGeneralizedAveraged_iff_exists_conj hH).mp hT
  let e := A.toEuclideanCLE hdet
  rw [show T = fun x ↦ e.symm ((e ∘ T ∘ e.symm) (e x)) from
    funext fun x ↦ by simp only [Function.comp_apply, e.symm_apply_apply]]
  exact e.symm.continuous.comp (hT'.continuous.comp e.continuous)

/-- Exponent monotonicity for `IsWeightedGeneralizedAveraged`: increasing the exponent from
$\gamma_1$ to $\gamma_2 > \gamma_1$ preserves weighted GAN with weight $\mu^{\gamma_2/\gamma_1}$. -/
theorem IsWeightedGeneralizedAveraged.mono_exponent {H : Matrix ι ι ℝ} {γ₁ γ₂ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT : IsWeightedGeneralizedAveraged H γ₁ μ T) (hγ : γ₁ < γ₂) :
    IsWeightedGeneralizedAveraged H γ₂ (μ ^ (γ₂ / γ₁)) T := by
  have hγ₁ : 0 < γ₁ := hT.pos_exp
  have hμ : 0 < μ := hT.pos_const
  refine ⟨hγ₁.trans hγ, Real.rpow_pos_of_pos hμ _, fun x y ↦ ?_⟩
  let b : ℝ := μ ^ (1 / γ₁) * Matrix.weightedNorm H ((x - T x) - (y - T y))
  have hb₁ : b ^ γ₁ = μ * Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ γ₁ := by
    dsimp only [b]; rw [Real.mul_rpow (Real.rpow_nonneg hμ.le _)
      (Matrix.weightedNorm_nonneg H _), one_div, Real.rpow_inv_rpow hμ.le hγ₁.ne']
  have hb₂ : b ^ γ₂ = μ ^ (γ₂ / γ₁) * Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ γ₂ := by
    dsimp only [b]; rw [Real.mul_rpow (Real.rpow_nonneg hμ.le _)
      (Matrix.weightedNorm_nonneg H _), ← Real.rpow_mul hμ.le, one_div_mul_eq_div]
  have hres := rpow_add_le_rpow_of_le (Matrix.weightedNorm_nonneg H _)
    (mul_nonneg (Real.rpow_nonneg hμ.le _) (Matrix.weightedNorm_nonneg H _))
    (Matrix.weightedNorm_nonneg H _) hγ₁ hγ (by rw [hb₁]; exact hT.ineq x y)
  rwa [hb₂] at hres

/-- When $\mu \ge 1$, increasing the exponent $\gamma_1 < \gamma_2$ of a weighted GAN operator
preserves the same weight $\mu$. -/
theorem IsWeightedGeneralizedAveraged.mono_exponent_of_one_le {H : Matrix ι ι ℝ} {γ₁ γ₂ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT : IsWeightedGeneralizedAveraged H γ₁ μ T) (hγ : γ₁ < γ₂) (hμ : 1 ≤ μ) :
    IsWeightedGeneralizedAveraged H γ₂ μ T := by
  have hmono := hT.mono_exponent hγ
  have hle : μ ≤ μ ^ (γ₂ / γ₁) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hμ ((one_le_div hT.pos_exp).mpr hγ.le)
  exact hmono.mono_const hT.pos_const hle

/-- Composition stability of `IsWeightedGeneralizedAveraged` for positive-definite $H$ when
$\gamma \ge 1$. -/
theorem IsWeightedGeneralizedAveraged.comp {H : Matrix ι ι ℝ} (hH : H.PosDef) {γ μ₁ μ₂ : ℝ}
    {T₁ T₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT₁ : IsWeightedGeneralizedAveraged H γ μ₁ T₁)
    (hT₂ : IsWeightedGeneralizedAveraged H γ μ₂ T₂) (hγ : 1 ≤ γ) :
    IsWeightedGeneralizedAveraged H γ (2 ^ (1 - γ) * min μ₁ μ₂) (T₁ ∘ T₂) := by
  obtain ⟨A, hdet, hAT⟩ := exists_gram_factor_det_ne_zero hH
  rw [isWeightedGeneralizedAveraged_iff_conj hAT hdet] at hT₁ hT₂ ⊢
  have hcomp :
      A.toEuclideanCLE hdet ∘ (T₁ ∘ T₂) ∘ (A.toEuclideanCLE hdet).symm =
        (A.toEuclideanCLE hdet ∘ T₁ ∘ (A.toEuclideanCLE hdet).symm) ∘
          (A.toEuclideanCLE hdet ∘ T₂ ∘ (A.toEuclideanCLE hdet).symm) := by
    funext x; simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hcomp]
  exact hT₁.comp hT₂ hγ

/-- A map $T$ on `EuclideanSpace ℝ ι` is *$H$-weighted $\alpha$-averaged* if $\alpha \in (0, 1)$
and $T(x) = (1 - \alpha) x + \alpha N(x)$ for some $H$-nonexpansive map $N$. -/
@[expose] def IsWeightedAveraged (H : Matrix ι ι ℝ) (α : ℝ)
    (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  α ∈ Set.Ioo (0 : ℝ) 1 ∧ ∃ N : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι,
    (∀ x y : EuclideanSpace ℝ ι, Matrix.weightedDist H (N x) (N y) ≤ Matrix.weightedDist H x y) ∧
      ∀ x : EuclideanSpace ℝ ι, T x = (1 - α) • x + α • N x

/-- Definitional equality for `IsWeightedAveraged`. -/
theorem isWeightedAveraged_def (H : Matrix ι ι ℝ) (α : ℝ)
    (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsWeightedAveraged H α T = (α ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ N : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, (∀ x y : EuclideanSpace ℝ ι,
        Matrix.weightedDist H (N x) (N y) ≤ Matrix.weightedDist H x y) ∧
        ∀ x : EuclideanSpace ℝ ι, T x = (1 - α) • x + α • N x) := rfl

/-- Characterization of `IsWeightedAveraged`. -/
@[grind =]
theorem isWeightedAveraged_iff {H : Matrix ι ι ℝ} {α : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedAveraged H α T ↔ (α ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∃ N : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι, (∀ x y : EuclideanSpace ℝ ι,
        Matrix.weightedDist H (N x) (N y) ≤ Matrix.weightedDist H x y) ∧
        ∀ x : EuclideanSpace ℝ ι, T x = (1 - α) • x + α • N x) := Iff.rfl

/-- For the identity matrix `1`, weighted $\alpha$-averagedness reduces to `IsAveraged`. -/
@[grind =]
theorem isWeightedAveraged_one_iff {α : ℝ} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedAveraged (1 : Matrix ι ι ℝ) α T ↔ IsAveraged α T := by
  simp only [isWeightedAveraged_iff, isAveraged_iff, Matrix.weightedDist_one,
    lipschitzWith_iff_dist_le_mul, NNReal.coe_one, one_mul]

/-- Gram-factor conjugation equivalence for `IsWeightedAveraged`. -/
theorem isWeightedAveraged_iff_conj {A H : Matrix ι ι ℝ} (hAT : Aᵀ * A = H) (hdet : A.det ≠ 0)
    {α : ℝ} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedAveraged H α T ↔
      IsAveraged α (A.toEuclideanCLE hdet ∘ T ∘ (A.toEuclideanCLE hdet).symm) := by
  rw [isWeightedAveraged_iff, isAveraged_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨N, hN, hT⟩
    refine ⟨A.toEuclideanCLE hdet ∘ N ∘ (A.toEuclideanCLE hdet).symm,
      LipschitzWith.of_dist_le_mul fun z w ↦ ?_, fun z ↦ ?_⟩
    · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      dsimp only [Function.comp_apply]
      rw [norm_toEuclideanCLE_sub_eq_weightedNorm hAT hdet, ← Matrix.weightedDist_def]
      exact (hN _ _).trans_eq <| by
        rw [Matrix.weightedDist_def, ← norm_toEuclideanCLE_sub_eq_weightedNorm hAT hdet,
          ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    · dsimp only [Function.comp_apply]
      rw [hT _, map_add, map_smul, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨N', hN', hT'⟩
    refine ⟨(A.toEuclideanCLE hdet).symm ∘ N' ∘ A.toEuclideanCLE hdet, fun x y ↦ ?_, fun x ↦ ?_⟩
    · rw [Matrix.weightedDist_def, Matrix.weightedDist_def,
        ← norm_toEuclideanCLE_sub_eq_weightedNorm hAT hdet,
        ← norm_toEuclideanCLE_sub_eq_weightedNorm hAT hdet]
      dsimp only [Function.comp_apply]
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        hN'.dist_le_mul (A.toEuclideanCLE hdet x) (A.toEuclideanCLE hdet y)
    · have hx := congrArg (A.toEuclideanCLE hdet).symm (hT' (A.toEuclideanCLE hdet x))
      dsimp only [Function.comp_apply] at hx ⊢
      rw [ContinuousLinearEquiv.symm_apply_apply, map_add, map_smul, map_smul,
        ContinuousLinearEquiv.symm_apply_apply] at hx
      exact hx

/-- Existential Gram-factor conjugation equivalence for `IsWeightedAveraged` under `H.PosDef`. -/
theorem isWeightedAveraged_iff_exists_conj {H : Matrix ι ι ℝ} (hH : H.PosDef) {α : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedAveraged H α T ↔
      ∃ (A : Matrix ι ι ℝ) (hdet : A.det ≠ 0), Aᵀ * A = H ∧
        IsAveraged α (A.toEuclideanCLE hdet ∘ T ∘ (A.toEuclideanCLE hdet).symm) := by
  refine ⟨fun hT ↦ ?_, fun ⟨A, hdet, hAT, hT'⟩ ↦ (isWeightedAveraged_iff_conj hAT hdet).mpr hT'⟩
  obtain ⟨A, hdet, hAT⟩ := exists_gram_factor_det_ne_zero hH
  exact ⟨A, hdet, hAT, (isWeightedAveraged_iff_conj hAT hdet).mp hT⟩

/-- For a positive-definite matrix $H$ and $\alpha \in (0, 1)$, weighted $\alpha$-averagedness
is equivalent to weighted $(2, (1 - \alpha)/\alpha)$-generalized averagedness. -/
theorem isWeightedAveraged_iff_isWeightedGeneralizedAveraged_two {H : Matrix ι ι ℝ}
    (hH : H.PosDef) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedAveraged H α T ↔ IsWeightedGeneralizedAveraged H 2 ((1 - α) / α) T := by
  obtain ⟨A, hdet, hAT⟩ := exists_gram_factor_det_ne_zero hH
  rw [isWeightedAveraged_iff_conj hAT hdet, isWeightedGeneralizedAveraged_iff_conj hAT hdet]
  exact isAveraged_iff_isGeneralizedAveraged_two hα

/-- A map $T$ on `EuclideanSpace ℝ ι` is *$H$-weighted firmly nonexpansive* if
$\|T(x) - T(y)\|_H^2 + \|(x - T(x)) - (y - T(y))\|_H^2 \le \|x - y\|_H^2$ for all $x, y$. -/
@[expose] def IsWeightedFirmlyNonexpansive (H : Matrix ι ι ℝ)
    (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  ∀ x y : EuclideanSpace ℝ ι, Matrix.weightedNorm H (T x - T y) ^ 2 +
    Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ 2 ≤ Matrix.weightedNorm H (x - y) ^ 2

/-- Definitional equality for `IsWeightedFirmlyNonexpansive`. -/
theorem isWeightedFirmlyNonexpansive_def (H : Matrix ι ι ℝ)
    (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsWeightedFirmlyNonexpansive H T = (∀ x y : EuclideanSpace ℝ ι,
      Matrix.weightedNorm H (T x - T y) ^ 2 + Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ 2 ≤
        Matrix.weightedNorm H (x - y) ^ 2) := rfl

/-- Characterization of `IsWeightedFirmlyNonexpansive`. -/
@[grind =]
theorem isWeightedFirmlyNonexpansive_iff {H : Matrix ι ι ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedFirmlyNonexpansive H T ↔ (∀ x y : EuclideanSpace ℝ ι,
      Matrix.weightedNorm H (T x - T y) ^ 2 + Matrix.weightedNorm H ((x - T x) - (y - T y)) ^ 2 ≤
        Matrix.weightedNorm H (x - y) ^ 2) := Iff.rfl

/-- For `1`, weighted firm nonexpansiveness reduces to `IsFirmlyNonexpansive`. -/
@[grind =]
theorem isWeightedFirmlyNonexpansive_one_iff {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedFirmlyNonexpansive (1 : Matrix ι ι ℝ) T ↔ IsFirmlyNonexpansive T := by
  simp [isWeightedFirmlyNonexpansive_iff, isFirmlyNonexpansive_iff]

/-- Weighted firm nonexpansiveness coincides with weighted $(2, 1)$-generalized averagedness. -/
theorem isWeightedFirmlyNonexpansive_iff_isWeightedGeneralizedAveraged_two_one {H : Matrix ι ι ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedFirmlyNonexpansive H T ↔ IsWeightedGeneralizedAveraged H 2 1 T := by
  simp [isWeightedFirmlyNonexpansive_iff, isWeightedGeneralizedAveraged_iff]

/-- Gram-factor conjugation equivalence for `IsWeightedFirmlyNonexpansive`. -/
theorem isWeightedFirmlyNonexpansive_iff_conj {A H : Matrix ι ι ℝ} (hAT : Aᵀ * A = H)
    (hdet : A.det ≠ 0) {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedFirmlyNonexpansive H T ↔
      IsFirmlyNonexpansive (A.toEuclideanCLE hdet ∘ T ∘ (A.toEuclideanCLE hdet).symm) := by
  rw [isWeightedFirmlyNonexpansive_iff_isWeightedGeneralizedAveraged_two_one,
    isFirmlyNonexpansive_iff_isGeneralizedAveraged_two_one]
  exact isWeightedGeneralizedAveraged_iff_conj hAT hdet

/-- For $H > 0$, weighted firm nonexpansiveness is equivalent to weighted $(1/2)$-averagedness. -/
theorem isWeightedFirmlyNonexpansive_iff_isWeightedAveraged_one_half {H : Matrix ι ι ℝ}
    (hH : H.PosDef) {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedFirmlyNonexpansive H T ↔ IsWeightedAveraged H (1 / 2) T := by
  rw [isWeightedFirmlyNonexpansive_iff_isWeightedGeneralizedAveraged_two_one,
    isWeightedAveraged_iff_isWeightedGeneralizedAveraged_two hH (by norm_num)]
  norm_num

/-- For a positive-semidefinite matrix $H$, weighted firm nonexpansiveness is equivalent to
$\|T(x) - T(y)\|_H^2 \le \langle T(x) - T(y), H(x - y) \rangle$. -/
theorem isWeightedFirmlyNonexpansive_iff_inner {H : Matrix ι ι ℝ} (hH : H.PosSemidef)
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsWeightedFirmlyNonexpansive H T ↔
      ∀ x y : EuclideanSpace ℝ ι,
        Matrix.weightedNorm H (T x - T y) ^ 2 ≤ ⟪T x - T y, H.toEuclideanLin (x - y)⟫_ℝ := by
  rw [isWeightedFirmlyNonexpansive_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hsub : (x - T x) - (y - T y) = (x - y) - (T x - T y) := by abel
  have hsymm : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  rw [hsub, Matrix.weightedNorm_sq_of_posSemidef hH (x - y - (T x - T y)),
    Matrix.weightedNorm_sq_of_posSemidef hH (x - y),
    Matrix.weightedNorm_sq_of_posSemidef hH (T x - T y),
    Matrix.inner_sub_toEuclideanLin_sub_of_isSymm hsymm (x - y) (T x - T y),
    Matrix.inner_toEuclideanLin_comm_of_isSymm hsymm (x - y) (T x - T y)]
  constructor <;> intro h <;> linarith

end WeightedGAN

/-! ### Coordinatewise $\ell_1$-Norm GAN Transfer -/

section L1GAN

variable {ι : Type*} [Fintype ι]

/-- The $\ell_1$ norm `∑ i, |x i|` on `EuclideanSpace ℝ ι`. -/
@[expose] def l1Norm (x : EuclideanSpace ℝ ι) : ℝ := ∑ i : ι, |x i|

/-- Definitional equality for `l1Norm`. -/
theorem l1Norm_def (x : EuclideanSpace ℝ ι) : l1Norm x = ∑ i : ι, |x i| := rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg (x : EuclideanSpace ℝ ι) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $\ell_1$ norm vanishes at `0`. -/
@[simp, grind =]
theorem l1Norm_zero : l1Norm (0 : EuclideanSpace ℝ ι) = 0 := by simp [l1Norm_def]

/-- Negation invariance of `l1Norm`. -/
@[simp, grind =]
theorem l1Norm_neg (x : EuclideanSpace ℝ ι) : l1Norm (-x) = l1Norm x := by simp [l1Norm_def]

/-- Absolute homogeneity of `l1Norm`. -/
@[simp, grind =]
theorem l1Norm_smul (c : ℝ) (x : EuclideanSpace ℝ ι) : l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm_def, PiLp.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le (x y : EuclideanSpace ℝ ι) : l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- Definiteness of `l1Norm`: `l1Norm x = 0 ↔ x = 0`. -/
theorem l1Norm_eq_zero_iff {x : EuclideanSpace ℝ ι} : l1Norm x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ l1Norm_zero⟩
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)] at hx
  exact WithLp.ofLp_injective 2 <| funext fun i ↦ abs_eq_zero.mp (hx i (Finset.mem_univ i))

/-- Identification of `l1Norm x` with the norm in `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
theorem l1Norm_eq_norm_piLp_one (x : EuclideanSpace ℝ ι) : l1Norm x = ‖WithLp.toLp 1 x.ofLp‖ := by
  rw [l1Norm_def, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

/-- A map $T$ on `EuclideanSpace ℝ ι` is *$(\gamma, \mu)$-generalized averaged with respect to the
$\ell_1$ norm* if $\gamma > 0$, $\mu > 0$, and
$\|T(x) - T(y)\|_1^\gamma + \mu \|(x - T(x)) - (y - T(y))\|_1^\gamma \le \|x - y\|_1^\gamma$ for
all $x, y$. -/
@[expose] def IsL1GeneralizedAveraged (γ μ : ℝ) (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    Prop :=
  0 < γ ∧ 0 < μ ∧ ∀ x y : EuclideanSpace ℝ ι,
    l1Norm (T x - T y) ^ γ + μ * l1Norm ((x - T x) - (y - T y)) ^ γ ≤ l1Norm (x - y) ^ γ

/-- Definitional equality for `IsL1GeneralizedAveraged`. -/
theorem isL1GeneralizedAveraged_def (γ μ : ℝ) (T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    IsL1GeneralizedAveraged γ μ T = (0 < γ ∧ 0 < μ ∧ ∀ x y : EuclideanSpace ℝ ι, l1Norm
      (T x - T y) ^ γ + μ * l1Norm ((x - T x) - (y - T y)) ^ γ ≤ l1Norm (x - y) ^ γ) := rfl

/-- Characterization of `IsL1GeneralizedAveraged`. -/
@[grind =]
theorem isL1GeneralizedAveraged_iff {γ μ : ℝ} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsL1GeneralizedAveraged γ μ T ↔ (0 < γ ∧ 0 < μ ∧ ∀ x y : EuclideanSpace ℝ ι, l1Norm
      (T x - T y) ^ γ + μ * l1Norm ((x - T x) - (y - T y)) ^ γ ≤ l1Norm (x - y) ^ γ) := Iff.rfl

/-- The exponent $\gamma$ of an $\ell_1$-GAN operator is strictly positive. -/
theorem IsL1GeneralizedAveraged.pos_exp {γ μ : ℝ} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT : IsL1GeneralizedAveraged γ μ T) : 0 < γ := hT.1

/-- The averaging weight $\mu$ of an $\ell_1$-GAN operator is strictly positive. -/
theorem IsL1GeneralizedAveraged.pos_const {γ μ : ℝ} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT : IsL1GeneralizedAveraged γ μ T) : 0 < μ := hT.2.1

/-- Pointwise defining inequality of an $\ell_1$-GAN operator. -/
theorem IsL1GeneralizedAveraged.ineq {γ μ : ℝ} {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT : IsL1GeneralizedAveraged γ μ T) (x y : EuclideanSpace ℝ ι) :
    l1Norm (T x - T y) ^ γ + μ * l1Norm ((x - T x) - (y - T y)) ^ γ ≤
      l1Norm (x - y) ^ γ := hT.2.2 x y

/-- Monotonicity of `IsL1GeneralizedAveraged` in the weight $\mu$. -/
theorem IsL1GeneralizedAveraged.mono_const {γ μ μ' : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hT : IsL1GeneralizedAveraged γ μ T)
    (hμ' : 0 < μ') (hle : μ' ≤ μ) : IsL1GeneralizedAveraged γ μ' T := by
  refine ⟨hT.pos_exp, hμ', fun x y ↦ ?_⟩
  linarith [hT.ineq x y, mul_le_mul_of_nonneg_right hle
    (Real.rpow_nonneg (l1Norm_nonneg ((x - T x) - (y - T y))) γ)]

/-- Exact equivalence between `IsL1GeneralizedAveraged γ μ T` on `EuclideanSpace ℝ ι` and
`IsGeneralizedAveraged γ μ` for the transported map on `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
theorem isL1GeneralizedAveraged_iff_piLp_one {γ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} :
    IsL1GeneralizedAveraged γ μ T ↔ IsGeneralizedAveraged γ μ
      (fun z : PiLp 1 (fun _ : ι ↦ ℝ) ↦ WithLp.toLp 1 (T (WithLp.toLp 2 z.ofLp)).ofLp) := by
  let toL1 : EuclideanSpace ℝ ι → PiLp 1 (fun _ : ι ↦ ℝ) := fun x ↦ WithLp.toLp 1 x.ofLp
  let toL2 : PiLp 1 (fun _ : ι ↦ ℝ) → EuclideanSpace ℝ ι := fun z ↦ WithLp.toLp 2 z.ofLp
  let T1 : PiLp 1 (fun _ : ι ↦ ℝ) → PiLp 1 (fun _ : ι ↦ ℝ) := fun z ↦ toL1 (T (toL2 z))
  have hsub : ∀ u v : EuclideanSpace ℝ ι, toL1 u - toL1 v = toL1 (u - v) := fun _ _ ↦
    WithLp.ofLp_injective 1 rfl
  have hnorm : ∀ u v : EuclideanSpace ℝ ι, ‖toL1 u - toL1 v‖ = l1Norm (u - v) := fun u v ↦ by
    rw [hsub, ← l1Norm_eq_norm_piLp_one]
  have hpt : ∀ x y : EuclideanSpace ℝ ι,
      (‖T1 (toL1 x) - T1 (toL1 y)‖ ^ γ +
          μ * ‖(toL1 x - T1 (toL1 x)) - (toL1 y - T1 (toL1 y))‖ ^ γ ≤ ‖toL1 x - toL1 y‖ ^ γ) ↔
        (l1Norm (T x - T y) ^ γ + μ * l1Norm ((x - T x) - (y - T y)) ^ γ ≤
          l1Norm (x - y) ^ γ) := fun x y ↦ by
    have h2 : (toL1 x - T1 (toL1 x)) - (toL1 y - T1 (toL1 y)) =
        toL1 (x - T x) - toL1 (y - T y) := by
      change (toL1 x - toL1 (T x)) - (toL1 y - toL1 (T y)) = _; rw [hsub, hsub]
    rw [show T1 (toL1 x) - T1 (toL1 y) = toL1 (T x) - toL1 (T y) from rfl, h2, hnorm, hnorm, hnorm]
  rw [isL1GeneralizedAveraged_iff, isGeneralizedAveraged_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h z w ↦ ?_, fun h x y ↦ ?_⟩
  · simpa only [toL1, toL2, WithLp.toLp_ofLp] using
      (hpt (toL2 z) (toL2 w)).mpr (h (toL2 z) (toL2 w))
  · exact (hpt x y).mp (h (toL1 x) (toL1 y))

/-- Composition stability of `IsL1GeneralizedAveraged` for $\gamma \ge 1$. -/
theorem IsL1GeneralizedAveraged.comp {γ μ₁ μ₂ : ℝ}
    {T₁ T₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT₁ : IsL1GeneralizedAveraged γ μ₁ T₁) (hT₂ : IsL1GeneralizedAveraged γ μ₂ T₂)
    (hγ : 1 ≤ γ) :
    IsL1GeneralizedAveraged γ (2 ^ (1 - γ) * min μ₁ μ₂) (T₁ ∘ T₂) := by
  rw [isL1GeneralizedAveraged_iff_piLp_one] at hT₁ hT₂ ⊢
  rw [show (fun z : PiLp 1 (fun _ : ι ↦ ℝ) ↦
      WithLp.toLp 1 ((T₁ ∘ T₂) (WithLp.toLp 2 z.ofLp)).ofLp) =
      (fun z : PiLp 1 (fun _ : ι ↦ ℝ) ↦ WithLp.toLp 1 (T₁ (WithLp.toLp 2 z.ofLp)).ofLp) ∘
        (fun z : PiLp 1 (fun _ : ι ↦ ℝ) ↦ WithLp.toLp 1 (T₂ (WithLp.toLp 2 z.ofLp)).ofLp) from
    funext fun z ↦ by simp only [Function.comp_apply]]
  exact hT₁.comp hT₂ hγ

/-- Exponent monotonicity for `IsL1GeneralizedAveraged`. -/
theorem IsL1GeneralizedAveraged.mono_exponent {γ₁ γ₂ μ : ℝ}
    {T : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hT : IsL1GeneralizedAveraged γ₁ μ T) (hγ : γ₁ < γ₂) :
    IsL1GeneralizedAveraged γ₂ (μ ^ (γ₂ / γ₁)) T := by
  rw [isL1GeneralizedAveraged_iff_piLp_one] at hT ⊢; exact hT.mono_exponent hγ

/-- **Coordinatewise separability at $\gamma = 1$**: if $T(x) = (T_i(x_i))_{i \in \iota}$ where
each coordinate map $T_i : \mathbb{R} \to \mathbb{R}$ is $(1, \mu_i)$-generalized averaged with
$0 < \mu_{\min} \le \mu_i$ for all $i$, then $T$ is $(1, \mu_{\min})$-generalized averaged with
respect to `l1Norm` on `EuclideanSpace ℝ ι`. -/
theorem isL1GeneralizedAveraged_one_pi {Tᵢ : ι → ℝ → ℝ} {μᵢ : ι → ℝ} {μMin : ℝ}
    (hμMin : 0 < μMin) (hμ_le : ∀ i, μMin ≤ μᵢ i)
    (hTᵢ : ∀ i, IsGeneralizedAveraged 1 (μᵢ i) (Tᵢ i)) :
    IsL1GeneralizedAveraged 1 μMin (fun x ↦ WithLp.toLp 2 fun i ↦ Tᵢ i (x i)) := by
  refine ⟨zero_lt_one, hμMin, fun x y ↦ ?_⟩
  simp only [Real.rpow_one, l1Norm_def, PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := (hTᵢ i).ineq (x i) (y i)
  simp only [Real.rpow_one, Real.norm_eq_abs] at hi
  linarith [mul_le_mul_of_nonneg_right (hμ_le i)
    (abs_nonneg ((x i - Tᵢ i (x i)) - (y i - Tᵢ i (y i))))]

end L1GAN

/-! ### Hilbert-Space Convex Optimization GAN Lemmas -/

section ConvexOptimizationGAN

/-- **Cocoercive forward step averagedness**: if $g : E \to E$ on a real inner product space is
$(1/L)$-cocoercive with $L > 0$ and $\beta \in (0, 2/L)$, then $x \mapsto x - \beta g(x)$ is
$(\beta L / 2)$-averaged. -/
theorem isAveraged_sub_smul_of_isCocoercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → E} {L β : ℝ} (hL : 0 < L)
    (hg : IsCocoercive (1 / L) g) (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) :
    IsAveraged (β * L / 2) (fun x ↦ x - β • g x) := by
  have hβL_lt : β * L < 2 := (lt_div_iff₀ hL).mp hβ.2
  have hα : β * L / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos (mul_pos hβ.1 hL) zero_lt_two, by linarith⟩
  let N : E → E := fun x ↦ x - (2 / L) • g x
  have hN_lip : LipschitzWith 1 N := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub : N x - N y = (x - y) - (2 / L) • (g x - g y) := by
      dsimp only [N]; rw [smul_sub]; abel
    have hsq : ‖N x - N y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hcomm : ⟪x - y, g x - g y⟫_ℝ = ⟪g x - g y, x - y⟫_ℝ := real_inner_comm _ _
      rw [hsub, norm_sub_sq_real, real_inner_smul_right, hcomm, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow]
      have hcoco := isCocoercive_iff.mp hg x y
      have hL_ne : L ≠ 0 := hL.ne'
      have hcancel : -2 * (2 / L * ⟪g x - g y, x - y⟫_ℝ) + (2 / L) ^ 2 * ‖g x - g y‖ ^ 2 ≤
          -2 * (2 / L * ((1 / L) * ‖g x - g y‖ ^ 2)) + (2 / L) ^ 2 * ‖g x - g y‖ ^ 2 := by
        nlinarith [div_pos zero_lt_two hL]
      have hzero : -2 * (2 / L * ((1 / L) * ‖g x - g y‖ ^ 2)) +
          (2 / L) ^ 2 * ‖g x - g y‖ ^ 2 = 0 := by field_simp; ring
      linarith
    nlinarith [norm_nonneg (N x - N y), norm_nonneg (x - y)]
  refine isAveraged_iff.mpr ⟨hα, N, hN_lip, fun x ↦ ?_⟩
  dsimp only [N]
  have hsmul : (1 - β * L / 2) • x + (β * L / 2) • (x - (2 / L) • g x) =
      x - (β * L / 2 * (2 / L)) • g x := by rw [smul_sub, sub_smul, one_smul, smul_smul]; abel
  rw [hsmul, show β * L / 2 * (2 / L) = β by field_simp [hL.ne']]

/-- **Cocoercive forward step $(2, \mu)$-GAN bound**: under the hypotheses of
`isAveraged_sub_smul_of_isCocoercive`, $x \mapsto x - \beta g(x)$ is
$(2, (2 - \beta L) / (\beta L))$-generalized averaged. -/
theorem isGeneralizedAveraged_two_sub_smul_of_isCocoercive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : E → E} {L β : ℝ} (hL : 0 < L)
    (hg : IsCocoercive (1 / L) g) (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) :
    IsGeneralizedAveraged 2 ((2 - β * L) / (β * L)) (fun x ↦ x - β • g x) := by
  have hβL_lt : β * L < 2 := (lt_div_iff₀ hL).mp hβ.2
  have havg := isAveraged_iff_isGeneralizedAveraged_two
    ⟨div_pos (mul_pos hβ.1 hL) zero_lt_two, by linarith⟩ |>.mp
    (isAveraged_sub_smul_of_isCocoercive hL hg hβ)
  have hne : β * L ≠ 0 := (mul_pos hβ.1 hL).ne'
  rwa [show (1 - β * L / 2) / (β * L / 2) = (2 - β * L) / (β * L) by field_simp] at havg

/-- **Smooth convex gradient-descent $(2, \mu)$-GAN theorem**: if $f : E \to \mathbb{R}$ is convex
on `Set.univ` with $L$-Lipschitz gradient $g$ ($L > 0$) on a real Hilbert space $E$, then for any
$\beta \in (0, 2 / L)$ the gradient step $x \mapsto x - \beta g(x)$ is
$(2, (2 - \beta L) / (\beta L))$-generalized averaged. -/
theorem isGeneralizedAveraged_two_sub_smul_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E} {L : ℝ≥0}
    (hL : 0 < L) (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hg_lip : LipschitzWith L g) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / (L : ℝ))) :
    IsGeneralizedAveraged 2 ((2 - β * (L : ℝ)) / (β * (L : ℝ))) (fun x ↦ x - β • g x) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hcoco : IsCocoercive (1 / (L : ℝ)) g :=
    (baillon_haddad_isCocoercive_iff_of_hasGradientAt hL_pos hg).mp
      ⟨hf, fun x y ↦ by simpa only [dist_eq_norm] using hg_lip.dist_le_mul x y⟩
  exact isGeneralizedAveraged_two_sub_smul_of_isCocoercive hL_pos hcoco hβ

/-- **Proximal-gradient $(2, \mu)$-GAN theorem**: for a proper lower semicontinuous convex
regularizer $\psi : E \to \overline{\mathbb{R}}$ and convex smooth $f : E \to \mathbb{R}$ with
$L$-Lipschitz gradient $g$ ($L > 0$) on a real Hilbert space $E$,
`TauCeti.proxGradStep g ψ ⟨β, hβ.1.le⟩` is $(2, \mu)$-generalized averaged for some $\mu > 0$
whenever $\beta \in (0, 2 / L)$. -/
theorem isGeneralizedAveraged_two_proxGradStep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E → E} {ψ : E → EReal}
    {L : ℝ≥0} (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ p.2}) (hL : 0 < L)
    (hf : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hg_lip : LipschitzWith L g) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / (L : ℝ))) :
    ∃ μ > 0, IsGeneralizedAveraged 2 μ (TauCeti.proxGradStep g ψ ⟨β, hβ.1.le⟩) := by
  let γ : ℝ≥0 := ⟨β, hβ.1.le⟩
  have hγ : 0 < γ := NNReal.coe_pos.mp hβ.1
  have hprox_gan : IsGeneralizedAveraged 2 1 (TauCeti.proximalMap ψ γ) :=
    isFirmlyNonexpansive_iff_isGeneralizedAveraged_two_one.mp (isFirmlyNonexpansive_iff.mpr
      fun x y ↦ TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hψ hconv hlsc hγ x y)
  have hcomp := hprox_gan.comp (isGeneralizedAveraged_two_sub_smul_grad hL hf hg hg_lip hβ)
    (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨_, hcomp.pos_const, ?_⟩
  rwa [← show TauCeti.proxGradStep g ψ γ = TauCeti.proximalMap ψ γ ∘ (fun x ↦ x - β • g x) from
    funext fun x ↦ TauCeti.proxGradStep_def g ψ γ x] at hcomp

/-- **One-dimensional convex gradient-descent $(1, \mu)$-GAN theorem**: if $f : \mathbb{R} \to
\mathbb{R}$ is convex on `Set.univ` with $L$-Lipschitz derivative $f'$ ($L > 0$), then for every
$\beta \in (0, 2 / L)$, $x \mapsto x - \beta f'(x)$ is $(1, \min(1/2, 2/(\beta L) - 1))$-generalized
averaged. -/
theorem isGeneralizedAveraged_one_sub_smul_deriv {f f' : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf' : ∀ x, HasDerivAt f (f' x) x)
    {L : ℝ} (hL : 0 < L) (hLip : LipschitzWith ⟨L, hL.le⟩ f')
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L)) :
    IsGeneralizedAveraged 1 (min (1 / 2) (2 / (β * L) - 1)) (fun x ↦ x - β * f' x) := by
  have hβL_pos : 0 < β * L := mul_pos hβ.1 hL
  have hβL_lt : β * L < 2 := (lt_div_iff₀ hL).mp hβ.2
  let μ : ℝ := min (1 / 2) (2 / (β * L) - 1)
  have hμ_pos : 0 < μ := lt_min (by norm_num) (sub_pos.mpr ((one_lt_div hβL_pos).mpr hβL_lt))
  have hμ_le_one : μ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hμ_mul_le : (1 + μ) * (β * L) ≤ 2 :=
    (le_div_iff₀ hβL_pos).mp (by linarith [min_le_right (1 / 2) (2 / (β * L) - 1)])
  have hmono_grad : ∀ u v : ℝ, v ≤ u → 0 ≤ f' u - f' v := fun u v hvu ↦ by
    have hin := (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun z _ ↦ (hf' z).hasGradientAt')).mp hf v (mem_univ _) u (mem_univ _)
    simp only [Real.inner_apply] at hin
    rcases eq_or_lt_of_le hvu with rfl | hlt
    · simp
    · exact nonneg_of_mul_nonneg_left hin (sub_pos.mpr hlt)
  let T : ℝ → ℝ := fun x ↦ x - β * f' x
  have hle : ∀ u v : ℝ, v ≤ u → |T u - T v| + μ * |(u - T u) - (v - T v)| ≤ |u - v| := by
    intro u v hvu
    have hderiv_nn : 0 ≤ f' u - f' v := hmono_grad u v hvu
    have hderiv_le : f' u - f' v ≤ L * (u - v) := by
      have hd := hLip.dist_le_mul u v
      change |f' u - f' v| ≤ L * |u - v| at hd
      rwa [abs_of_nonneg hderiv_nn, abs_of_nonneg (sub_nonneg.mpr hvu)] at hd
    have hres_eq : (u - T u) - (v - T v) = β * (f' u - f' v) := by dsimp only [T]; ring
    have hres_nn : 0 ≤ β * (f' u - f' v) := mul_nonneg hβ.1.le hderiv_nn
    have hres_ub : β * (f' u - f' v) ≤ (β * L) * (u - v) := by nlinarith [hβ.1]
    have hT_eq : T u - T v = (u - v) - β * (f' u - f' v) := by dsimp only [T]; ring
    rw [hres_eq, abs_of_nonneg hres_nn, abs_of_nonneg (sub_nonneg.mpr hvu)]
    rcases le_or_gt 0 (T u - T v) with hpos | hneg
    · rw [abs_of_nonneg hpos, hT_eq]; nlinarith
    · rw [abs_of_neg hneg, hT_eq]
      have hcomb : ((1 + μ) * (β * L) - 1) * (u - v) ≤ 1 * (u - v) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hvu)
      nlinarith
  refine ⟨zero_lt_one, hμ_pos, fun x y ↦ ?_⟩
  simp only [Real.rpow_one, Real.norm_eq_abs]
  rcases le_total y x with hyx | hxy
  · exact hle x y hyx
  · rw [abs_sub_comm (T x) (T y), abs_sub_comm (x - T x) (y - T y), abs_sub_comm x y]
    exact hle y x hxy

/-- **Bi-Lipschitz convex gradient-descent $(1, \mu)$-GAN theorem**: on a real Hilbert space $E$,
if $f : E \to \mathbb{R}$ is convex on `Set.univ` with gradient $g$ satisfying
$L_2 \|x - y\| \le \|g(x) - g(y)\| \le L_1 \|x - y\|$ ($0 < L_2 \le L_1$), then for every
$\beta \in (0, 2 / L_1)$ there exists $\mu > 0$ such that $x \mapsto x - \beta g(x)$ is
$(1, \mu)$-generalized averaged. -/
theorem isGeneralizedAveraged_one_sub_smul_grad_of_bilipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g : E → E} {L₁ L₂ : ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x) (hL₂ : 0 < L₂) (hL₂₁ : L₂ ≤ L₁)
    (hlb : ∀ x y : E, L₂ * ‖x - y‖ ≤ ‖g x - g y‖)
    (hub : ∀ x y : E, ‖g x - g y‖ ≤ L₁ * ‖x - y‖)
    {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) (2 / L₁)) :
    ∃ μ > 0, IsGeneralizedAveraged 1 μ (fun x ↦ x - β • g x) := by
  have hL₁ : 0 < L₁ := hL₂.trans_le hL₂₁
  have hcoco_g : IsCocoercive (1 / L₁) g :=
    (baillon_haddad_isCocoercive_iff_of_hasGradientAt hL₁ hg).mp ⟨hf, hub⟩
  let T : E → E := fun x ↦ (1 / L₁) • g x
  have hT_firm : IsFirmlyNonexpansive T := by
    rw [isFirmlyNonexpansive_iff_isCocoercive_one, isCocoercive_iff]
    intro x y
    rw [show T x - T y = (1 / L₁) • (g x - g y) by dsimp only [T]; rw [smul_sub],
      norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, real_inner_smul_left, one_mul,
      show (1 / L₁) ^ 2 * ‖g x - g y‖ ^ 2 = (1 / L₁) * ((1 / L₁) * ‖g x - g y‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (isCocoercive_iff.mp hcoco_g x y) (by positivity)
  have hα : L₂ / L₁ ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hL₂ hL₁, (div_le_one hL₁).mpr hL₂₁⟩
  have hT_lb : ∀ x y : E, (L₂ / L₁) * ‖x - y‖ ≤ ‖T x - T y‖ := fun x y ↦ by
    rw [show T x - T y = (1 / L₁) • (g x - g y) by dsimp only [T]; rw [smul_sub], norm_smul,
      Real.norm_of_nonneg (by positivity),
      show (L₂ / L₁) * ‖x - y‖ = (1 / L₁) * (L₂ * ‖x - y‖) by ring]
    exact mul_le_mul_of_nonneg_left (hlb x y) (by positivity)
  obtain ⟨μ, hμ_pos, hgan⟩ := id_sub_smul_isGeneralizedAveraged_one hT_firm hα hT_lb
    ⟨mul_pos hβ.1 hL₁, (lt_div_iff₀ hL₁).mp hβ.2⟩
  rw [show (fun x : E ↦ x - (β * L₁) • T x) = fun x ↦ x - β • g x from funext fun x ↦ by
    dsimp only [T]; rw [smul_smul, show β * L₁ * (1 / L₁) = β by field_simp [hL₁.ne']]] at hgan
  exact ⟨μ, hμ_pos, hgan⟩

end ConvexOptimizationGAN

/-! ### Nontrivial Separation and Sharpness Witnesses -/

section Witnesses

/-- **SPD $2 \times 2$ diagonal weighted-GAN witness**: for $H = \mathrm{diag}(1, 4)$ on
`EuclideanSpace ℝ (Fin 2)`, the map $T(x_0, x_1) = ((x_0 + 2 x_1)/2, (x_0 + 2 x_1)/4)$ satisfies
`IsWeightedGeneralizedAveraged H 2 1 T`, `IsWeightedFirmlyNonexpansive H T`, and
`IsWeightedAveraged H (1 / 2) T`, yet fails to be $(\gamma, \mu)$-GAN in the standard Euclidean norm
for every $\gamma, \mu > 0$. -/
private theorem weightedGAN_fin_two_witness :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![(x 0 + 2 * x 1) / 2, (x 0 + 2 * x 1) / 4]
    H.PosDef ∧ Aᵀ * A = H ∧ A.det ≠ 0 ∧ T ≠ id ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints T ∧
      IsWeightedGeneralizedAveraged H 2 1 T ∧ IsWeightedFirmlyNonexpansive H T ∧
      IsWeightedAveraged H (1 / 2) T ∧ ∀ γ μ : ℝ, ¬ IsGeneralizedAveraged γ μ T := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  set T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![(x 0 + 2 * x 1) / 2, (x 0 + 2 * x 1) / 4]
  have hH : H.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAT : Aᵀ * A = H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, H, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hdet : A.det ≠ 0 := by simp [A, Matrix.det_diagonal]
  have hne_id : T ≠ id := fun hid ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (congrFun hid (WithLp.toLp 2 ![1, 0]))
    simp [T] at h0
  have hfix0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints T := by
    change T 0 = 0
    exact WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp [T]
  have hT_gan : IsWeightedGeneralizedAveraged H 2 1 T := by
    refine ⟨by norm_num, by norm_num, fun x y ↦ ?_⟩
    simp only [Real.rpow_two, one_mul, Matrix.weightedNorm_sq_of_posSemidef hH.posSemidef]
    have hquad : ∀ u : EuclideanSpace ℝ (Fin 2),
        ⟪u, H.toEuclideanLin u⟫_ℝ = u 0 ^ 2 + 4 * u 1 ^ 2 := fun u ↦ by
      rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM, dotProduct, Fin.sum_univ_two]
      simp [H, Matrix.mulVec_diagonal]; ring
    rw [hquad, hquad, hquad]
    simp only [PiLp.sub_apply, T, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    linarith
  have hT_firm := isWeightedFirmlyNonexpansive_iff_isWeightedGeneralizedAveraged_two_one.mpr hT_gan
  have hnot_gan : ∀ γ μ : ℝ, ¬ IsGeneralizedAveraged γ μ T := fun γ μ hgan ↦ by
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hdist := hgan.lipschitzWith_one.dist_le_mul e₁ 0
    have hT0 : T 0 = 0 := hfix0
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, hT0, sub_zero] at hdist
    have he₁_norm : ‖e₁‖ ^ 2 = 1 := by simp [e₁, PiLp.norm_single]
    have hTe₁_sq : ‖T e₁‖ ^ 2 = 5 / 4 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, show T e₁ 0 = 1 by simp [T, e₁],
        show T e₁ 1 = 1 / 2 by simp [T, e₁]; norm_num]; norm_num
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdist 2
    rw [he₁_norm, hTe₁_sq] at hsq; norm_num at hsq
  exact ⟨hH, hAT, hdet, hne_id, hfix0, hT_gan, hT_firm,
    (isWeightedFirmlyNonexpansive_iff_isWeightedAveraged_one_half hH).mp hT_firm, hnot_gan⟩

/-- **Coordinatewise $\ell_1$-GAN separation witness**: on `EuclideanSpace ℝ (Fin 2)`, the product
map $T(x_0, x_1) = (\mathrm{softThreshold}_1(x_0), x_1)$ satisfies `IsL1GeneralizedAveraged 1 1 T`
by coordinatewise separability, yet fails `IsGeneralizedAveraged 1 1 T` in the Euclidean $\ell_2$
norm. -/
private theorem l1GAN_fin_two_separation_witness :
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![Real.softThreshold 1 (x 0), x 1]
    T ≠ id ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints T ∧
      IsL1GeneralizedAveraged 1 1 T ∧ ¬ IsGeneralizedAveraged 1 1 T := by
  dsimp only
  set T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![Real.softThreshold 1 (x 0), x 1]
  have hL1 : IsL1GeneralizedAveraged 1 1 T := by
    rw [show T = fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        (if i = 0 then Real.softThreshold 1 else id) (x i) from
      funext fun x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp [T]]
    refine isL1GeneralizedAveraged_one_pi zero_lt_one (fun _ ↦ le_rfl) fun i ↦ ?_
    fin_cases i
    · exact (isGeneralizedAveraged_one_softThreshold zero_lt_one).1
    · exact isGeneralizedAveraged_id zero_lt_one zero_lt_one
  have hst2 : Real.softThreshold 1 2 = 1 := by
    rw [Real.softThreshold_of_ge (by norm_num) (by norm_num)]; norm_num
  have hne_id : T ≠ id := fun hid ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (congrFun hid (WithLp.toLp 2 ![2, 0]))
    simp [T, hst2] at h0
  have hfix0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Function.fixedPoints T := by
    change T 0 = 0
    have hst0 : Real.softThreshold 1 0 = 0 := Real.softThreshold_of_abs_le (by norm_num)
    exact WithLp.ofLp_injective 2 <| funext fun i ↦ by fin_cases i <;> simp [T, hst0]
  have hnot_L2 : ¬ IsGeneralizedAveraged 1 1 T := fun hgan ↦ by
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    have hT0 : T 0 = 0 := hfix0
    have hineq := hgan.ineq x 0
    simp only [Real.rpow_one, one_mul, hT0, sub_zero] at hineq
    rw [show ‖T x‖ = Real.sqrt 2 by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [T, x, hst2]; norm_num,
      show ‖x - T x‖ = 1 by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [T, x, hst2]; norm_num,
      show ‖x‖ = Real.sqrt 5 by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x]; norm_num] at hineq
    have hsq := pow_le_pow_left₀ (by positivity) hineq 2
    rw [Real.sq_sqrt (by norm_num), show (Real.sqrt 2 + 1) ^ 2 = 3 + 2 * Real.sqrt 2 by
      rw [add_sq, Real.sq_sqrt (by norm_num)]; ring] at hsq
    have hsqrt2 : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    linarith
  exact ⟨hne_id, hfix0, hL1, hnot_L2⟩

/-- **1D quadratic gradient-descent $(1, \mu)$-GAN witness**: for $f(x) = x^2$ on $\mathbb{R}$
with $L = 2$ and $\beta = 3 / 4 \in (0, 1)$, $T(x) = x - \frac{3}{4} f'(x) = -\frac{1}{2} x$ is
$(1, 1/3)$-GAN and $(2, 1/3)$-GAN. -/
private theorem quadratic_grad_descent_gan_one_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let f' : ℝ → ℝ := fun x ↦ 2 * x
    let T : ℝ → ℝ := fun x ↦ x - (3 / 4 : ℝ) * f' x
    ConvexOn ℝ Set.univ f ∧ (∀ x, HasDerivAt f (f' x) x) ∧
      LipschitzWith ⟨2, by norm_num⟩ f' ∧ T ≠ id ∧
      IsGeneralizedAveraged 1 (1 / 3) T ∧ IsGeneralizedAveraged 2 (1 / 3) T := by
  dsimp only
  set f : ℝ → ℝ := fun x ↦ x ^ 2
  set f' : ℝ → ℝ := fun x ↦ 2 * x
  set T : ℝ → ℝ := fun x ↦ x - (3 / 4 : ℝ) * f' x
  have hf_deriv : ∀ x, HasDerivAt f (f' x) x := fun x ↦ by simpa [f, f'] using hasDerivAt_pow 2 x
  have hf_conv : ConvexOn ℝ Set.univ f :=
    (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun x _ ↦ (hf_deriv x).hasGradientAt')).mpr fun x _ y _ ↦ by
        simp only [f', Real.inner_apply]; nlinarith [sq_nonneg (y - x)]
  have hf'_lip : LipschitzWith ⟨2, by norm_num⟩ f' :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
      simp [f', dist_eq_norm, Real.norm_eq_abs, ← mul_sub]; rfl
  have hgan1 : IsGeneralizedAveraged 1 (1 / 3) T := by
    have h := isGeneralizedAveraged_one_sub_smul_deriv hf_conv hf_deriv (by norm_num : (0 : ℝ) < 2)
      hf'_lip (β := 3 / 4) ⟨by norm_num, by norm_num⟩
    rwa [show min (1 / 2 : ℝ) (2 / ((3 / 4) * 2) - 1) = 1 / 3 by norm_num] at h
  have hgan2 : IsGeneralizedAveraged 2 (1 / 3) T := by
    have h := isGeneralizedAveraged_two_sub_smul_grad (L := (2 : ℝ≥0)) (by norm_num) hf_conv
      (fun x ↦ (hf_deriv x).hasGradientAt') hf'_lip (β := 3 / 4) ⟨by norm_num, by norm_num⟩
    simpa only [smul_eq_mul, NNReal.coe_ofNat,
      show (2 - (3 / 4 : ℝ) * 2) / ((3 / 4 : ℝ) * 2) = 1 / 3 by norm_num] using h
  exact ⟨hf_conv, hf_deriv, hf'_lip,
    fun hid ↦ by have h1 := congrFun hid 1; simp [T, f'] at h1, hgan1, hgan2⟩

/-- **Anisotropic 2D quadratic gradient-descent $(1, \mu)$-GAN witness**: for
$f(x) = x_0^2 + 2 x_1^2$ on `EuclideanSpace ℝ (Fin 2)` with bi-Lipschitz constants $L_2 = 2$,
$L_1 = 4$ and stepsize $\beta = 1 / 4 \in (0, 1/2)$, $x \mapsto x - \beta \nabla f(x)$ is both
$(2, 1)$-GAN (firmly nonexpansive) and $(1, \mu)$-GAN for some $\mu > 0$. -/
private theorem anisotropic_quadratic_grad_descent_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + 2 * x 1 ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![2 * x 0, 4 * x 1]
    ConvexOn ℝ Set.univ f ∧ (∀ x, HasGradientAt f (g x) x) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), 2 * ‖x - y‖ ≤ ‖g x - g y‖) ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), ‖g x - g y‖ ≤ 4 * ‖x - y‖) ∧
      (fun x ↦ x - (1 / 4 : ℝ) • g x) ≠ id ∧
      IsGeneralizedAveraged 2 1 (fun x ↦ x - (1 / 4 : ℝ) • g x) ∧
      ∃ μ > 0, IsGeneralizedAveraged 1 μ (fun x ↦ x - (1 / 4 : ℝ) • g x) := by
  dsimp only
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2 + 2 * x 1 ^ 2
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![2 * x 0, 4 * x 1]
  have hf_conv : ConvexOn ℝ Set.univ f := by
    have hsq : ∀ a b s t : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        (a * s + b * t) ^ 2 ≤ a * s ^ 2 + b * t ^ 2 := fun a b s t ha hb hab ↦ by
      have hid : a * s ^ 2 + b * t ^ 2 - (a * s + b * t) ^ 2 = a * b * (s - t) ^ 2 := by
        rw [show a * s ^ 2 + b * t ^ 2 - (a * s + b * t) ^ 2 =
          (a + b) * (a * s ^ 2 + b * t ^ 2) - (a * s + b * t) ^ 2 by rw [hab, one_mul]]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (s - t)]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [hsq a b (x 0) (y 0) ha hb hab, hsq a b (x 1) (y 1) ha hb hab]
  have hg_grad : ∀ x, HasGradientAt f (g x) x := fun x ↦ by
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    let p0 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hraw := ((p0.hasFDerivAt (x := x)).pow 2).add
      (((p1.hasFDerivAt (x := x)).pow 2).const_mul (2 : ℝ))
    refine hraw.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, p0, p1, PiLp.proj_apply,
      innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, g, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, Nat.cast_ofNat]
    ring
  have hnorm_sq : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖g x - g y‖ ^ 2 = 4 * (x 0 - y 0) ^ 2 + 16 * (x 1 - y 1) ^ 2 := fun x y ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [g, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    ring
  have hlb : ∀ x y : EuclideanSpace ℝ (Fin 2), 2 * ‖x - y‖ ≤ ‖g x - g y‖ := fun x y ↦ by
    refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hnorm_sq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x 1 - y 1)]
  have hub : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖g x - g y‖ ≤ 4 * ‖x - y‖ := fun x y ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [hnorm_sq, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (x 0 - y 0)]
  have hg_lip : LipschitzWith 4 g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat]; exact hub x y
  have hne_id : (fun x ↦ x - (1 / 4 : ℝ) • g x) ≠ id := fun hid ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
      (congrFun hid (WithLp.toLp 2 ![1, 0]))
    simp [g] at h0
  have hgan2 : IsGeneralizedAveraged 2 1 (fun x ↦ x - (1 / 4 : ℝ) • g x) := by
    have h := isGeneralizedAveraged_two_sub_smul_grad (L := (4 : ℝ≥0)) (by norm_num) hf_conv hg_grad
      hg_lip (β := 1 / 4) ⟨by norm_num, by norm_num⟩
    simpa only [NNReal.coe_ofNat, show (2 - (1 / 4 : ℝ) * 4) / ((1 / 4 : ℝ) * 4) = 1 by norm_num]
      using h
  exact ⟨hf_conv, hg_grad, hlb, hub, hne_id, hgan2,
    isGeneralizedAveraged_one_sub_smul_grad_of_bilipschitz hf_conv hg_grad (by norm_num)
      (by norm_num) hlb hub (β := 1 / 4) ⟨by norm_num, by norm_num⟩⟩

end Witnesses

end PaperLib.GeneralizedAveraged
