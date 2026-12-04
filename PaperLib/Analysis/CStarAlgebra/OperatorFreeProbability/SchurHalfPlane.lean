module

public import PaperLib.Analysis.CStarAlgebra.OperatorFreeProbability.BlockMatrix
public import PaperLib.Analysis.OperatorSpace.KadisonSchwarz

/-!
# Two-by-Two Upper Half-Plane Matrices and Positive Linear Functionals

This module characterizes strict positivity and upper half-plane membership of $2 \times 2$ block
C⋆-matrices over a unital C⋆-algebra `B`, bridges $2 \times 2$ blocks `CStarMatrix.twoByTwo` with
$1 \times 1$ block constructors `PaperLib.CStarMatrix.finFromBlocks` and
`PaperLib.CStarMatrix.finUpperBlock`, and derives the positive linear functional matrix inequality.

## Main results

* `PaperLib.CStarMatrix.isStrictlyPositive_twoByTwo_one_iff_norm_lt_one` and
  `PaperLib.CStarMatrix.nonneg_and_isUnit_twoByTwo_one_iff_norm_lt_one`:
  $\bigl(\begin{smallmatrix} 1 & v \\ v^* & 1 \end{smallmatrix}\bigr)$ is strictly positive (i.e.,
  nonnegative and invertible) in $M_2(B)$ if and only if $\|v\| < 1$.
* `PaperLib.CStarMatrix.twoByTwo_mem_upperHalfPlane_iff` and
  `PaperLib.CStarMatrix.twoByTwo_mem_upperHalfPlane_iff_rpow`: for $b_1, b_2 \in \mathbb{H}_+(B)$
  and $w \in B$, $\bigl(\begin{smallmatrix} b_1 & w \\ 0 & b_2 \end{smallmatrix}\bigr)$ lies in
  $\mathbb{H}_+(M_2(B))$ if and only if
  $\|(\mathfrak{I} b_2)^{-1/2} w^* (\mathfrak{I} b_1)^{-1} w (\mathfrak{I} b_2)^{-1/2}\| < 4$.
* `PaperLib.CStarMatrix.twoByTwo_mem_upperHalfPlane_of_norm_sq_lt`,
  `PaperLib.CStarMatrix.norm_sq_lt_of_twoByTwo_mem_upperHalfPlane`, and
  `PaperLib.CStarMatrix.norm_sq_le_of_twoByTwo_mem_upperHalfPlane`: quantitative sufficient and
  necessary norm-squared bounds for upper-triangular $2 \times 2$ matrices in
  $\mathbb{H}_+(M_2(B))$.
* `PaperLib.CStarMatrix.finFromBlocks_scalarOneEquiv_eq_twoByTwo` and
  `PaperLib.CStarMatrix.finUpperBlock_scalarOneEquiv_eq_twoByTwo`: block bridge lemmas relating
  `CStarMatrix.twoByTwo` to `PaperLib.CStarMatrix.finFromBlocks` and
  `PaperLib.CStarMatrix.finUpperBlock` via `PaperLib.CStarMatrix.scalarOneEquiv`.
* `PaperLib.PositiveLinearMap.map_cstarMatrix_nonneg_complex`,
  `PaperLib.PositiveLinearMap.nonneg_twoByTwo_map_complex`, and
  `PaperLib.PositiveLinearMap.norm_map_le_neg_im_of_twoByTwo_lowerHalfPlane`: automatic complete
  positivity of complex positive linear functionals $\varphi : B \to_{\mathrm{p}} \mathbb{C}$ and
  the bound $\|\varphi(w)\| \le 2(-\mathrm{Im}\,\varphi(a))$ when
  $\bigl(\begin{smallmatrix} a & w \\ 0 & a \end{smallmatrix}\bigr)$ lies in the lower half-plane.

## References

* J. A. Mingo and R. Speicher, *Free Probability and Random Matrices*, Springer, 2017,
  DOI `10.1007/978-1-4939-6942-5`.
* M. Takesaki, *Theory of Operator Algebras II*, Springer, 2003,
  DOI `10.1007/978-3-662-10451-4`.
* J. W. Helton, R. Rashidi Far, and R. Speicher, *Operator-valued Semicircular Elements: Solving
  A Quadratic Matrix Equation with Positivity Constraints*, Int. Math. Res. Not. (2007),
  DOI `10.1093/imrn/rnm086`.
* S. T. Belinschi, R. Speicher, J. Treilhard, and C. Vargas, *Operator-Valued Free Multiplicative
  Convolution: Analytic Subordination Theory and Applications to Random Matrix Theory*, Int. Math.
  Res. Not. (2014), DOI `10.1093/imrn/rnu114`.
-/

public section

noncomputable section

open Complex ComplexStarModule
open scoped CStarAlgebra ComplexOrder ComplexStarModule Ring

namespace PaperLib

namespace CStarMatrix

open _root_.CStarMatrix

section Helpers

private lemma ringInverse_algebraMap_real {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] {r : ℝ} (hr : 0 < r) :
    (algebraMap ℝ C r)⁻¹ʳ = algebraMap ℝ C r⁻¹ := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  have hu : IsUnit (r • (1 : C)) := (isStrictlyPositive_one.smul hr).isUnit
  have hmul : (r • (1 : C)) * (r⁻¹ • (1 : C)) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hr.ne', one_mul, one_smul]
  simpa using (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ hu).mpr hmul.symm

private lemma algebraMap_norm_inv_ringInverse_le {C : Type*} [CStarAlgebra C] [PartialOrder C]
    [StarOrderedRing C] [Nontrivial C] {M : C} (hM : IsStrictlyPositive M) :
    algebraMap ℝ C ‖M⁻¹ʳ‖⁻¹ ≤ M := by
  have hinv_pos : IsStrictlyPositive M⁻¹ʳ := hM.ringInverse
  have hnorm_pos : 0 < ‖M⁻¹ʳ‖ := norm_pos_iff.mpr hinv_pos.isUnit.ne_zero
  have hle_norm : M⁻¹ʳ ≤ algebraMap ℝ C ‖M⁻¹ʳ‖ :=
    hinv_pos.isSelfAdjoint.le_algebraMap_norm_self
  have hanti := CStarAlgebra.ringInverse_le_ringInverse hle_norm hinv_pos
  rwa [Ring.inverse_inverse hM.isUnit, ringInverse_algebraMap_real hnorm_pos] at hanti

/-- Imaginary part of a $2 \times 2$ C⋆-matrix `twoByTwo a b c d`. -/
theorem imaginaryPart_twoByTwo {B : Type*} [CStarAlgebra B] (a b c d : B) :
    (ℑ (twoByTwo a b c d) : CStarMatrix (Fin 2) (Fin 2) B) =
      twoByTwo (ℑ a : B) ((-Complex.I) • (2 : ℝ)⁻¹ • (b - star c))
        ((-Complex.I) • (2 : ℝ)⁻¹ • (c - star b)) (ℑ d : B) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [imaginaryPart_apply_coe, ← Complex.coe_smul, star_twoByTwo]

private lemma complex_imaginaryPart_coe (z : ℂ) : (ℑ z : ℂ) = (z.im : ℂ) := by
  rw [imaginaryPart_apply_coe, Complex.star_def, Complex.sub_conj]
  simp only [smul_eq_mul, Complex.real_smul, neg_mul]
  push_cast
  calc -(Complex.I * ((2 : ℂ)⁻¹ * (2 * ↑z.im * Complex.I)))
      = -((Complex.I * Complex.I) * ((2 : ℂ)⁻¹ * 2) * ↑z.im) := by ring
    _ = ↑z.im := by
        rw [Complex.I_mul_I]
        norm_num

end Helpers

section StrictlyPositiveTwoByTwo

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A $2 \times 2$ block matrix $\bigl(\begin{smallmatrix} 1 & v \\ v^* & 1 \end{smallmatrix}\bigr)$
in $M_2(B)$ is strictly positive if and only if $\|v\| < 1$. -/
theorem isStrictlyPositive_twoByTwo_one_iff_norm_lt_one (v : B) :
    IsStrictlyPositive (twoByTwo 1 v (star v) 1) ↔ ‖v‖ < 1 := by
  refine ⟨fun hM ↦ ?_, fun hv ↦ ?_⟩
  · obtain hsub | hnontriv := subsingleton_or_nontrivial B
    · rw [Subsingleton.elim v 0, norm_zero]
      exact zero_lt_one
    · have : Nontrivial (CStarMatrix (Fin 2) (Fin 2) B) :=
        ⟨⟨twoByTwo 1 0 0 0, 0, fun h ↦ one_ne_zero (congrArg (fun M ↦ M 0 0) h)⟩⟩
      have : ContinuousFunctionalCalculus ℝ (CStarMatrix (Fin 2) (Fin 2) B) IsSelfAdjoint :=
        IsSelfAdjoint.instContinuousFunctionalCalculus
      set M : CStarMatrix (Fin 2) (Fin 2) B := twoByTwo 1 v (star v) 1
      have hnorm_pos : 0 < ‖M⁻¹ʳ‖ := norm_pos_iff.mpr hM.ringInverse.isUnit.ne_zero
      have hanti : algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) B) ‖M⁻¹ʳ‖⁻¹ ≤ M :=
        algebraMap_norm_inv_ringInverse_le hM
      set ε : ℝ := min ‖M⁻¹ʳ‖⁻¹ (1 / 2)
      have hε_le_inv : ε ≤ ‖M⁻¹ʳ‖⁻¹ := min_le_left _ _
      have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
      have hε_pos : 0 < ε := lt_min (inv_pos.mpr hnorm_pos) (by norm_num)
      have hε_alg : algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) B) ε ≤ M := by
        refine le_trans ?_ hanti
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact smul_le_smul_of_nonneg_right hε_le_inv zero_le_one
      have hsub_nn : 0 ≤ twoByTwo ((1 - ε) • (1 : B)) v (star v) ((1 - ε) • 1) := by
        have hdiff : M - algebraMap ℝ (CStarMatrix (Fin 2) (Fin 2) B) ε =
            twoByTwo ((1 - ε) • (1 : B)) v (star v) ((1 - ε) • 1) := by
          rw [Algebra.algebraMap_eq_smul_one, ← twoByTwo_one]
          ext i j
          fin_cases i <;> fin_cases j <;> simp [M, sub_smul]
        rw [← hdiff]
        exact sub_nonneg.mpr hε_alg
      have hnorm_le : ‖v‖ ≤ 1 - ε :=
        (nonneg_twoByTwo_smul_one_iff_norm_le (by linarith) v).mp hsub_nn
      linarith
  · set ε : ℝ := (1 - ‖v‖) / 2
    have hε_eq : ε = (1 - ‖v‖) / 2 := rfl
    have hε : 0 < ε := by rw [hε_eq]; linarith
    have hr : 0 < 1 - ε := by rw [hε_eq]; linarith [norm_nonneg v]
    have hle : ‖v‖ ≤ 1 - ε := by rw [hε_eq]; linarith [norm_nonneg v]
    have hnn : 0 ≤ twoByTwo ((1 - ε) • (1 : B)) v (star v) ((1 - ε) • 1) :=
      (nonneg_twoByTwo_smul_one_iff_norm_le hr v).mpr hle
    have hsplit :
        ε • (1 : CStarMatrix (Fin 2) (Fin 2) B) +
          twoByTwo ((1 - ε) • (1 : B)) v (star v) ((1 - ε) • 1) =
          twoByTwo 1 v (star v) 1 := by
      rw [← twoByTwo_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← add_smul]
    rw [← hsplit]
    exact (isStrictlyPositive_one.smul hε).add_nonneg hnn

/-- A $2 \times 2$ block matrix $\bigl(\begin{smallmatrix} 1 & v \\ v^* & 1 \end{smallmatrix}\bigr)$
in $M_2(B)$ is nonnegative and invertible if and only if $\|v\| < 1$. -/
theorem nonneg_and_isUnit_twoByTwo_one_iff_norm_lt_one (v : B) :
    (0 ≤ twoByTwo 1 v (star v) 1 ∧ IsUnit (twoByTwo 1 v (star v) 1)) ↔ ‖v‖ < 1 := by
  rw [← IsStrictlyPositive.iff_of_unital]
  exact isStrictlyPositive_twoByTwo_one_iff_norm_lt_one v

end StrictlyPositiveTwoByTwo

section TwoByTwoHalfPlane

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Characterization of upper half-plane membership for upper-triangular $2 \times 2$ block
C⋆-matrices: for $b_1, b_2 \in \mathbb{H}_+(B)$ and $w \in B$,
$\bigl(\begin{smallmatrix} b_1 & w \\ 0 & b_2 \end{smallmatrix}\bigr) \in \mathbb{H}_+(M_2(B))$
if and only if
$\|(\mathfrak{I} b_2)^{-1/2} w^* (\mathfrak{I} b_1)^{-1} w (\mathfrak{I} b_2)^{-1/2}\| < 4$. -/
theorem twoByTwo_mem_upperHalfPlane_iff {b₁ b₂ : B}
    (hb₁ : b₁ ∈ CStarAlgebra.upperHalfPlane B)
    (hb₂ : b₂ ∈ CStarAlgebra.upperHalfPlane B) (w : B) :
    twoByTwo b₁ w 0 b₂ ∈ CStarAlgebra.upperHalfPlane (CStarMatrix (Fin 2) (Fin 2) B) ↔
      ‖(CFC.sqrt (ℑ b₂ : B))⁻¹ʳ * star w * (ℑ b₁ : B)⁻¹ʳ * w * (CFC.sqrt (ℑ b₂ : B))⁻¹ʳ‖ < 4 := by
  let y₁ : B := (ℑ b₁ : B)
  let y₂ : B := (ℑ b₂ : B)
  have hy₁ : IsStrictlyPositive y₁ := CStarAlgebra.isStrictlyPositive_im_of_mem_upperHalfPlane hb₁
  have hy₂ : IsStrictlyPositive y₂ := CStarAlgebra.isStrictlyPositive_im_of_mem_upperHalfPlane hb₂
  let u₁ : B := CFC.sqrt y₁
  let u₂ : B := CFC.sqrt y₂
  have hu₁ : IsStrictlyPositive u₁ := hy₁.sqrt
  have hu₂ : IsStrictlyPositive u₂ := hy₂.sqrt
  have hu₁_inv : IsStrictlyPositive u₁⁻¹ʳ := hu₁.ringInverse
  have hu₂_inv : IsStrictlyPositive u₂⁻¹ʳ := hu₂.ringInverse
  let D : CStarMatrix (Fin 2) (Fin 2) B := twoByTwo u₁ 0 0 u₂
  let D' : CStarMatrix (Fin 2) (Fin 2) B := twoByTwo u₁⁻¹ʳ 0 0 u₂⁻¹ʳ
  have hD'_sa : IsSelfAdjoint D' := by
    change star D' = D'
    simp [D', hu₁_inv.isSelfAdjoint.star_eq, hu₂_inv.isSelfAdjoint.star_eq]
  have hD'_mul : D' * D = 1 := by
    simp [D', D, Ring.inverse_mul_cancel _ hu₁.isUnit, Ring.inverse_mul_cancel _ hu₂.isUnit]
  have hmul_D' : D * D' = 1 := by
    simp [D', D, Ring.mul_inverse_cancel _ hu₁.isUnit, Ring.mul_inverse_cancel _ hu₂.isUnit]
  have hD'_unit : IsUnit D' := ⟨⟨D', D, hD'_mul, hmul_D'⟩, rfl⟩
  let z : B := u₁⁻¹ʳ * w * u₂⁻¹ʳ
  let v : B := (-Complex.I) • (2 : ℝ)⁻¹ • z
  have hv_star : star v = Complex.I • (2 : ℝ)⁻¹ • (u₂⁻¹ʳ * star w * u₁⁻¹ʳ) := by
    simp [v, z, star_smul, hu₁_inv.isSelfAdjoint.star_eq, hu₂_inv.isSelfAdjoint.star_eq,
      mul_assoc]
  have hconj :
      D' * (ℑ (twoByTwo b₁ w 0 b₂) : CStarMatrix (Fin 2) (Fin 2) B) * D' =
        twoByTwo 1 v (star v) 1 := by
    rw [imaginaryPart_twoByTwo]
    have hy₁_eq : u₁⁻¹ʳ * y₁ * u₁⁻¹ʳ = 1 := by
      calc u₁⁻¹ʳ * y₁ * u₁⁻¹ʳ = u₁⁻¹ʳ * (u₁ * u₁) * u₁⁻¹ʳ := by
            rw [CFC.sqrt_mul_sqrt_self y₁ hy₁.nonneg]
        _ = (u₁⁻¹ʳ * u₁) * (u₁ * u₁⁻¹ʳ) := by noncomm_ring
        _ = 1 := by
            rw [Ring.inverse_mul_cancel _ hu₁.isUnit, Ring.mul_inverse_cancel _ hu₁.isUnit,
              one_mul]
    have hy₂_eq : u₂⁻¹ʳ * y₂ * u₂⁻¹ʳ = 1 := by
      calc u₂⁻¹ʳ * y₂ * u₂⁻¹ʳ = u₂⁻¹ʳ * (u₂ * u₂) * u₂⁻¹ʳ := by
            rw [CFC.sqrt_mul_sqrt_self y₂ hy₂.nonneg]
        _ = (u₂⁻¹ʳ * u₂) * (u₂ * u₂⁻¹ʳ) := by noncomm_ring
        _ = 1 := by
            rw [Ring.inverse_mul_cancel _ hu₂.isUnit, Ring.mul_inverse_cancel _ hu₂.isUnit,
              one_mul]
    have hw₁ : u₁⁻¹ʳ * ((-Complex.I) • (2 : ℝ)⁻¹ • (w - star (0 : B))) * u₂⁻¹ʳ = v := by
      simp [v, z, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
    have hw₂ : u₂⁻¹ʳ * ((-Complex.I) • (2 : ℝ)⁻¹ • ((0 : B) - star w)) * u₁⁻¹ʳ = star v := by
      rw [hv_star, zero_sub, smul_neg, smul_neg, ← neg_smul, neg_neg]
      simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
    simp only [D', twoByTwo_mul, zero_mul, mul_zero, add_zero, zero_add]
    rw [hy₁_eq, hy₂_eq, hw₁, hw₂]
  rw [CStarAlgebra.mem_upperHalfPlane_iff_isStrictlyPositive,
    ← hD'_unit.isStrictlyPositive_iff_conjugate_of_isSelfAdjoint
      (ℑ (twoByTwo b₁ w 0 b₂) : CStarMatrix (Fin 2) (Fin 2) B) D' hD'_sa,
    hconj, isStrictlyPositive_twoByTwo_one_iff_norm_lt_one]
  have hnorm_v : ‖v‖ = (2 : ℝ)⁻¹ * ‖z‖ := by
    simp [v, norm_smul]
  have hstar_z_mul : star z * z = u₂⁻¹ʳ * star w * y₁⁻¹ʳ * w * u₂⁻¹ʳ := by
    have hu₁_inv_sq : u₁⁻¹ʳ * u₁⁻¹ʳ = y₁⁻¹ʳ := by
      rw [← Ring.inverse_mul (Or.inl hu₁.isUnit), CFC.sqrt_mul_sqrt_self y₁ hy₁.nonneg]
    calc star z * z
        = (u₂⁻¹ʳ * star w * u₁⁻¹ʳ) * (u₁⁻¹ʳ * w * u₂⁻¹ʳ) := by
          simp [z, hu₁_inv.isSelfAdjoint.star_eq, hu₂_inv.isSelfAdjoint.star_eq, mul_assoc]
      _ = u₂⁻¹ʳ * star w * (u₁⁻¹ʳ * u₁⁻¹ʳ) * w * u₂⁻¹ʳ := by noncomm_ring
      _ = u₂⁻¹ʳ * star w * y₁⁻¹ʳ * w * u₂⁻¹ʳ := by rw [hu₁_inv_sq]
  have hnorm_sq : ‖z‖ ^ 2 = ‖u₂⁻¹ʳ * star w * y₁⁻¹ʳ * w * u₂⁻¹ʳ‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hstar_z_mul]
  rw [hnorm_v, ← hnorm_sq]
  constructor <;> intro h
  · have : ‖z‖ < 2 := by linarith
    nlinarith [norm_nonneg z]
  · have : ‖z‖ < 2 := by nlinarith [norm_nonneg z]
    linarith

/-- Real-power variant of `PaperLib.CStarMatrix.twoByTwo_mem_upperHalfPlane_iff` expressing
`(CFC.sqrt (ℑ b₂ : B))⁻¹ʳ` as `(ℑ b₂ : B) ^ (-(1 / 2 : ℝ))`. -/
theorem twoByTwo_mem_upperHalfPlane_iff_rpow {b₁ b₂ : B}
    (hb₁ : b₁ ∈ CStarAlgebra.upperHalfPlane B)
    (hb₂ : b₂ ∈ CStarAlgebra.upperHalfPlane B) (w : B) :
    twoByTwo b₁ w 0 b₂ ∈ CStarAlgebra.upperHalfPlane (CStarMatrix (Fin 2) (Fin 2) B) ↔
      ‖(ℑ b₂ : B) ^ (-(1 / 2 : ℝ)) * star w * (ℑ b₁ : B)⁻¹ʳ * w *
        (ℑ b₂ : B) ^ (-(1 / 2 : ℝ))‖ < 4 := by
  have hy₂ : IsStrictlyPositive (ℑ b₂ : B) :=
    CStarAlgebra.isStrictlyPositive_im_of_mem_upperHalfPlane hb₂
  have hrpow : (CFC.sqrt (ℑ b₂ : B))⁻¹ʳ = (ℑ b₂ : B) ^ (-(1 / 2 : ℝ)) := by
    rw [CFC.sqrt_eq_rpow, CFC.inverse_rpow _ _ hy₂]
  rw [twoByTwo_mem_upperHalfPlane_iff hb₁ hb₂ w, hrpow]

/-- Quantitative sufficient condition for upper half-plane membership of
$\bigl(\begin{smallmatrix} b_1 & w \\ 0 & b_2 \end{smallmatrix}\bigr)$:
if $\|w\|^2 < 4 \|(\mathfrak{I} b_1)^{-1}\|^{-1} \|(\mathfrak{I} b_2)^{-1}\|^{-1}$, then
$\bigl(\begin{smallmatrix} b_1 & w \\ 0 & b_2 \end{smallmatrix}\bigr) \in \mathbb{H}_+(M_2(B))$. -/
theorem twoByTwo_mem_upperHalfPlane_of_norm_sq_lt {b₁ b₂ : B}
    (hb₁ : b₁ ∈ CStarAlgebra.upperHalfPlane B)
    (hb₂ : b₂ ∈ CStarAlgebra.upperHalfPlane B) {w : B}
    (hw : ‖w‖ ^ 2 < 4 * ‖((ℑ b₁ : B))⁻¹ʳ‖⁻¹ * ‖((ℑ b₂ : B))⁻¹ʳ‖⁻¹) :
    twoByTwo b₁ w 0 b₂ ∈ CStarAlgebra.upperHalfPlane (CStarMatrix (Fin 2) (Fin 2) B) := by
  obtain hsub | hnontriv := subsingleton_or_nontrivial B
  · rw [Subsingleton.elim w 0, Subsingleton.elim ((ℑ b₁ : B)⁻¹ʳ) 0] at hw
    simp at hw
  · rw [twoByTwo_mem_upperHalfPlane_iff hb₁ hb₂ w]
    let y₁ : B := (ℑ b₁ : B)
    let y₂ : B := (ℑ b₂ : B)
    let u₂ : B := CFC.sqrt y₂
    have hy₁ : IsStrictlyPositive y₁ := CStarAlgebra.isStrictlyPositive_im_of_mem_upperHalfPlane hb₁
    have hy₂ : IsStrictlyPositive y₂ := CStarAlgebra.isStrictlyPositive_im_of_mem_upperHalfPlane hb₂
    have hu₂ : IsStrictlyPositive u₂ := hy₂.sqrt
    have hu₂_inv : IsStrictlyPositive u₂⁻¹ʳ := hu₂.ringInverse
    have hnorm_u₂ : ‖u₂⁻¹ʳ‖ ^ 2 = ‖y₂⁻¹ʳ‖ := by
      have hu₂_inv_sq : u₂⁻¹ʳ * u₂⁻¹ʳ = y₂⁻¹ʳ := by
        rw [← Ring.inverse_mul (Or.inl hu₂.isUnit), CFC.sqrt_mul_sqrt_self y₂ hy₂.nonneg]
      rw [sq, ← CStarRing.norm_star_mul_self, hu₂_inv.isSelfAdjoint.star_eq, hu₂_inv_sq]
    have hmul_le :
        ‖u₂⁻¹ʳ * star w * y₁⁻¹ʳ * w * u₂⁻¹ʳ‖ ≤ ‖y₂⁻¹ʳ‖ * ‖y₁⁻¹ʳ‖ * ‖w‖ ^ 2 := by
      calc ‖u₂⁻¹ʳ * star w * y₁⁻¹ʳ * w * u₂⁻¹ʳ‖
          ≤ ‖u₂⁻¹ʳ * star w * y₁⁻¹ʳ * w‖ * ‖u₂⁻¹ʳ‖ := _root_.norm_mul_le _ _
        _ ≤ ‖u₂⁻¹ʳ * star w * y₁⁻¹ʳ‖ * ‖w‖ * ‖u₂⁻¹ʳ‖ :=
            mul_le_mul_of_nonneg_right (_root_.norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖u₂⁻¹ʳ * star w‖ * ‖y₁⁻¹ʳ‖ * ‖w‖ * ‖u₂⁻¹ʳ‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (_root_.norm_mul_le _ _) (norm_nonneg _))
              (norm_nonneg _)
        _ ≤ (‖u₂⁻¹ʳ‖ * ‖star w‖) * ‖y₁⁻¹ʳ‖ * ‖w‖ * ‖u₂⁻¹ʳ‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (_root_.norm_mul_le _ _) (norm_nonneg _))
              (norm_nonneg _)) (norm_nonneg _)
        _ = ‖u₂⁻¹ʳ‖ ^ 2 * ‖y₁⁻¹ʳ‖ * ‖w‖ ^ 2 := by rw [norm_star]; ring
        _ = ‖y₂⁻¹ʳ‖ * ‖y₁⁻¹ʳ‖ * ‖w‖ ^ 2 := by rw [hnorm_u₂]
    have hy₁_pos : 0 < ‖y₁⁻¹ʳ‖ := norm_pos_iff.mpr hy₁.ringInverse.isUnit.ne_zero
    have hy₂_pos : 0 < ‖y₂⁻¹ʳ‖ := norm_pos_iff.mpr hy₂.ringInverse.isUnit.ne_zero
    have hprod_pos : 0 < ‖y₂⁻¹ʳ‖ * ‖y₁⁻¹ʳ‖ := mul_pos hy₂_pos hy₁_pos
    have hlt : ‖y₂⁻¹ʳ‖ * ‖y₁⁻¹ʳ‖ * ‖w‖ ^ 2 <
        ‖y₂⁻¹ʳ‖ * ‖y₁⁻¹ʳ‖ * (4 * ‖y₁⁻¹ʳ‖⁻¹ * ‖y₂⁻¹ʳ‖⁻¹) :=
      mul_lt_mul_of_pos_left hw hprod_pos
    have hcancel :
        ‖y₂⁻¹ʳ‖ * ‖y₁⁻¹ʳ‖ * (4 * ‖y₁⁻¹ʳ‖⁻¹ * ‖y₂⁻¹ʳ‖⁻¹) = 4 := by
      field_simp [hy₁_pos.ne', hy₂_pos.ne']
    exact hmul_le.trans_lt (hlt.trans_eq hcancel)

/-- Necessary strict off-diagonal norm-squared bound in a nontrivial C⋆-algebra: if
$\bigl(\begin{smallmatrix} b_1 & w \\ 0 & b_2 \end{smallmatrix}\bigr) \in \mathbb{H}_+(M_2(B))$,
then $\|w\|^2 < 4 \|\mathfrak{I} b_1\| \|\mathfrak{I} b_2\|$. -/
theorem norm_sq_lt_of_twoByTwo_mem_upperHalfPlane [Nontrivial B] {b₁ b₂ : B}
    (hb₁ : b₁ ∈ CStarAlgebra.upperHalfPlane B)
    (hb₂ : b₂ ∈ CStarAlgebra.upperHalfPlane B) {w : B}
    (hM : twoByTwo b₁ w 0 b₂ ∈ CStarAlgebra.upperHalfPlane (CStarMatrix (Fin 2) (Fin 2) B)) :
    ‖w‖ ^ 2 < 4 * ‖(ℑ b₁ : B)‖ * ‖(ℑ b₂ : B)‖ := by
  let y₁ : B := (ℑ b₁ : B)
  let y₂ : B := (ℑ b₂ : B)
  let u₂ : B := CFC.sqrt y₂
  have hy₁ : IsStrictlyPositive y₁ := CStarAlgebra.isStrictlyPositive_im_of_mem_upperHalfPlane hb₁
  have hy₂ : IsStrictlyPositive y₂ := CStarAlgebra.isStrictlyPositive_im_of_mem_upperHalfPlane hb₂
  have hu₂ : IsStrictlyPositive u₂ := hy₂.sqrt
  have hu₂_inv : IsStrictlyPositive u₂⁻¹ʳ := hu₂.ringInverse
  have hy₁_pos : 0 < ‖y₁‖ := norm_pos_iff.mpr hy₁.isUnit.ne_zero
  have hy₂_pos : 0 < ‖y₂‖ := norm_pos_iff.mpr hy₂.isUnit.ne_zero
  have hle₁ : algebraMap ℝ B ‖y₁‖⁻¹ ≤ y₁⁻¹ʳ := by
    rw [← ringInverse_algebraMap_real hy₁_pos]
    exact CStarAlgebra.ringInverse_le_ringInverse hy₁.isSelfAdjoint.le_algebraMap_norm_self hy₁
  have hconj₁ :
      star w * algebraMap ℝ B ‖y₁‖⁻¹ * w ≤ star w * y₁⁻¹ʳ * w :=
    star_left_conjugate_le_conjugate hle₁ w
  have hconj₂ :
      u₂⁻¹ʳ * (star w * algebraMap ℝ B ‖y₁‖⁻¹ * w) * u₂⁻¹ʳ ≤
        u₂⁻¹ʳ * (star w * y₁⁻¹ʳ * w) * u₂⁻¹ʳ :=
    hu₂_inv.isSelfAdjoint.conjugate_le_conjugate hconj₁
  let q : B := w * u₂⁻¹ʳ
  have hlhs_eq :
      u₂⁻¹ʳ * (star w * algebraMap ℝ B ‖y₁‖⁻¹ * w) * u₂⁻¹ʳ = ‖y₁‖⁻¹ • (star q * q) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    simp [q, star_mul, hu₂_inv.isSelfAdjoint.star_eq, mul_assoc]
  have hrhs_eq :
      u₂⁻¹ʳ * (star w * y₁⁻¹ʳ * w) * u₂⁻¹ʳ = u₂⁻¹ʳ * star w * y₁⁻¹ʳ * w * u₂⁻¹ʳ := by
    noncomm_ring
  have hnorm_le :
      ‖‖y₁‖⁻¹ • (star q * q)‖ ≤ ‖u₂⁻¹ʳ * star w * y₁⁻¹ʳ * w * u₂⁻¹ʳ‖ := by
    rw [← hlhs_eq, ← hrhs_eq]
    refine CStarAlgebra.norm_le_norm_of_le_of_nonneg hconj₂ ?_
    rw [hlhs_eq]
    exact smul_nonneg (inv_nonneg.mpr hy₁_pos.le) (star_mul_self_nonneg q)
  have hiff := (twoByTwo_mem_upperHalfPlane_iff hb₁ hb₂ w).mp hM
  have hq_norm : ‖‖y₁‖⁻¹ • (star q * q)‖ = ‖y₁‖⁻¹ * ‖q‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy₁_pos.le),
      CStarRing.norm_star_mul_self, sq]
  have hq_sq_lt : ‖q‖ ^ 2 < 4 * ‖y₁‖ := by
    have hlt4 : ‖y₁‖⁻¹ * ‖q‖ ^ 2 < 4 := by
      simpa [hq_norm] using hnorm_le.trans_lt hiff
    rw [inv_mul_lt_iff₀ hy₁_pos] at hlt4
    simpa [mul_comm] using hlt4
  have hw_eq : w = q * u₂ := by
    simp [q, mul_assoc, Ring.inverse_mul_cancel u₂ hu₂.isUnit]
  have hu₂_sq : ‖u₂‖ ^ 2 = ‖y₂‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hu₂.isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self y₂ hy₂.nonneg]
  have hw_sq_le : ‖w‖ ^ 2 ≤ ‖q‖ ^ 2 * ‖y₂‖ := by
    have hle : ‖w‖ ≤ ‖q‖ * ‖u₂‖ := hw_eq ▸ _root_.norm_mul_le q u₂
    calc ‖w‖ ^ 2 ≤ (‖q‖ * ‖u₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hle 2
      _ = ‖q‖ ^ 2 * ‖u₂‖ ^ 2 := by ring
      _ = ‖q‖ ^ 2 * ‖y₂‖ := by rw [hu₂_sq]
  calc ‖w‖ ^ 2 ≤ ‖q‖ ^ 2 * ‖y₂‖ := hw_sq_le
    _ < (4 * ‖y₁‖) * ‖y₂‖ := mul_lt_mul_of_pos_right hq_sq_lt hy₂_pos
    _ = 4 * ‖y₁‖ * ‖y₂‖ := by ring

/-- Necessary off-diagonal norm-squared bound (without `[Nontrivial B]`): if
$\bigl(\begin{smallmatrix} b_1 & w \\ 0 & b_2 \end{smallmatrix}\bigr) \in \mathbb{H}_+(M_2(B))$,
then $\|w\|^2 \le 4 \|\mathfrak{I} b_1\| \|\mathfrak{I} b_2\|$. -/
theorem norm_sq_le_of_twoByTwo_mem_upperHalfPlane {b₁ b₂ : B}
    (hb₁ : b₁ ∈ CStarAlgebra.upperHalfPlane B)
    (hb₂ : b₂ ∈ CStarAlgebra.upperHalfPlane B) {w : B}
    (hM : twoByTwo b₁ w 0 b₂ ∈ CStarAlgebra.upperHalfPlane (CStarMatrix (Fin 2) (Fin 2) B)) :
    ‖w‖ ^ 2 ≤ 4 * ‖(ℑ b₁ : B)‖ * ‖(ℑ b₂ : B)‖ := by
  obtain hsub | hnontriv := subsingleton_or_nontrivial B
  · rw [Subsingleton.elim w 0, Subsingleton.elim (ℑ b₁ : B) 0,
      Subsingleton.elim (ℑ b₂ : B) 0, norm_zero]
    norm_num
  · exact (norm_sq_lt_of_twoByTwo_mem_upperHalfPlane hb₁ hb₂ hM).le

end TwoByTwoHalfPlane

section BlockBridge

variable {B : Type*} [CStarAlgebra B]

/-- Bridge between `PaperLib.CStarMatrix.finFromBlocks` on $1 \times 1$ scalar blocks via
`PaperLib.CStarMatrix.scalarOneEquiv` and `CStarMatrix.twoByTwo`. -/
@[simp]
theorem finFromBlocks_scalarOneEquiv_eq_twoByTwo (a b c d : B) :
    finFromBlocks (scalarOneEquiv B a) (scalarOneEquiv B b)
      (scalarOneEquiv B c) (scalarOneEquiv B d) = twoByTwo a b c d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Bridge between `PaperLib.CStarMatrix.finUpperBlock` on $1 \times 1$ scalar blocks via
`PaperLib.CStarMatrix.scalarOneEquiv` and `CStarMatrix.twoByTwo`. -/
@[simp]
theorem finUpperBlock_scalarOneEquiv_eq_twoByTwo (b₁ w b₂ : B) :
    finUpperBlock (scalarOneEquiv B b₁) (scalarOneEquiv B w) (scalarOneEquiv B b₂) =
      twoByTwo b₁ w 0 b₂ := by
  rw [finUpperBlock_def, ← map_zero (scalarOneEquiv B), finFromBlocks_scalarOneEquiv_eq_twoByTwo]

end BlockBridge

end CStarMatrix

namespace PositiveLinearMap

open _root_.PositiveLinearMap

section ComplexFunctionals

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every complex positive linear functional $\varphi : B \to_{\mathrm{p}} \mathbb{C}$ on a
unital C⋆-algebra is completely positive: entrywise application preserves positivity in
`CStarMatrix (Fin k) (Fin k) B` for every $k \in \mathbb{N}$. -/
theorem map_cstarMatrix_nonneg_complex (φ : B →ₚ[ℂ] ℂ) {k : ℕ}
    {M : CStarMatrix (Fin k) (Fin k) B} (hM : 0 ≤ M) :
    0 ≤ M.map φ := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  have hB : 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      star ((v i) • (1 : B)) * M i j * ((v j) • (1 : B)) :=
    CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM (fun i ↦ (v i) • (1 : B))
  have hφ : 0 ≤ φ (∑ i : Fin k, ∑ j : Fin k,
      star ((v i) • (1 : B)) * M i j * ((v j) • (1 : B))) :=
    φ.map_nonneg hB
  have hsum : φ (∑ i : Fin k, ∑ j : Fin k,
      star ((v i) • (1 : B)) * M i j * ((v j) • (1 : B))) =
      ∑ i : Fin k, ∑ j : Fin k, star (v i) * (M.map φ) i j * v j := by
    simp only [star_smul, star_one, Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm,
      mul_one, smul_smul, map_sum, map_smul, CStarMatrix.map_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rwa [hsum] at hφ

/-- Entrywise application of a complex positive linear functional $\varphi : B \to_{\mathrm{p}}
\mathbb{C}$ preserves positivity of $2 \times 2$ block C⋆-matrices. -/
theorem nonneg_twoByTwo_map_complex (φ : B →ₚ[ℂ] ℂ) {a b c d : B}
    (h : 0 ≤ CStarMatrix.twoByTwo a b c d) :
    0 ≤ CStarMatrix.twoByTwo (φ a) (φ b) (φ c) (φ d) := by
  simpa only [CStarMatrix.map_twoByTwo] using map_cstarMatrix_nonneg_complex φ h

private lemma map_imaginaryPart_complex (φ : B →ₚ[ℂ] ℂ) (a : B) :
    φ (ℑ a : B) = ((φ a).im : ℂ) := by
  rw [← (map_imaginaryPart φ a).symm, CStarMatrix.complex_imaginaryPart_coe]

/-- If $\bigl(\begin{smallmatrix} a & w \\ 0 & a \end{smallmatrix}\bigr)$ lies in the lower
half-plane of $M_2(B)$, then every complex positive linear functional
$\varphi : B \to_{\mathrm{p}} \mathbb{C}$ satisfies
$\|\varphi(w)\| \le 2(-\mathrm{Im} \varphi(a))$. -/
theorem norm_map_le_neg_im_of_twoByTwo_lowerHalfPlane (φ : B →ₚ[ℂ] ℂ) {a w : B}
    (h : CStarMatrix.twoByTwo a w 0 a ∈
      CStarAlgebra.lowerHalfPlane (CStarMatrix (Fin 2) (Fin 2) B)) :
    ‖φ w‖ ≤ 2 * -(φ a).im := by
  have hneg_im :
      0 ≤ -(ℑ (CStarMatrix.twoByTwo a w 0 a) : CStarMatrix (Fin 2) (Fin 2) B) :=
    (CStarAlgebra.mem_lowerHalfPlane_iff_isStrictlyPositive.mp h).nonneg
  have hmap := map_cstarMatrix_nonneg_complex φ hneg_im
  rw [CStarMatrix.imaginaryPart_twoByTwo, CStarMatrix.twoByTwo_neg, CStarMatrix.map_twoByTwo]
    at hmap
  have h11 : φ (-(ℑ a : B)) = -((φ a).im : ℂ) := by
    rw [map_neg, map_imaginaryPart_complex]
  have h12 :
      φ (-((-Complex.I) • (2 : ℝ)⁻¹ • (w - star (0 : B)))) =
        (Complex.I * (2 : ℂ)⁻¹) * φ w := by
    rw [star_zero, sub_zero, ← Complex.coe_smul, map_neg, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have h21 :
      φ (-((-Complex.I) • (2 : ℝ)⁻¹ • ((0 : B) - star w))) =
        star ((Complex.I * (2 : ℂ)⁻¹) * φ w) := by
    rw [zero_sub, smul_neg, smul_neg, neg_neg, ← Complex.coe_smul, map_smul, map_smul, map_star,
      smul_eq_mul, smul_eq_mul]
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_inv, Complex.conj_ofNat]
    push_cast
    ring
  rw [h11, h12, h21] at hmap
  obtain ⟨hp_nn, hnorm⟩ := CStarMatrix.nonneg_and_norm_le_of_nonneg_twoByTwo hmap
  have him_nn : 0 ≤ -(φ a).im := by
    simpa [← Complex.ofReal_neg, Complex.real_le_real] using hp_nn
  have hlhs : ‖(Complex.I * (2 : ℂ)⁻¹) * φ w‖ = (2 : ℝ)⁻¹ * ‖φ w‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_ofNat]
  have hrhs : ‖-((φ a).im : ℂ)‖ = -(φ a).im := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonpos (neg_nonneg.mp him_nn)]
  rw [hlhs, hrhs] at hnorm
  linarith

end ComplexFunctionals

end PositiveLinearMap

namespace CStarMatrix

open _root_.CStarMatrix

section Witnesses

private lemma imaginaryPart_I_complex : (ℑ (Complex.I : ℂ) : ℂ) = 1 := by
  simpa using complex_imaginaryPart_coe Complex.I

example :
    twoByTwo (Complex.I : ℂ) 1 0 Complex.I ∈
      CStarAlgebra.upperHalfPlane (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rw [twoByTwo_mem_upperHalfPlane_iff
      PaperLib.Complex.I_mem_upperHalfPlane PaperLib.Complex.I_mem_upperHalfPlane 1,
    imaginaryPart_I_complex, CFC.sqrt_one, Ring.inverse_one]
  norm_num

example :
    twoByTwo (Complex.I : ℂ) 2 0 Complex.I ∉
      CStarAlgebra.upperHalfPlane (CStarMatrix (Fin 2) (Fin 2) ℂ) := by
  rw [twoByTwo_mem_upperHalfPlane_iff
      PaperLib.Complex.I_mem_upperHalfPlane PaperLib.Complex.I_mem_upperHalfPlane 2,
    imaginaryPart_I_complex, CFC.sqrt_one, Ring.inverse_one]
  norm_num

end Witnesses

end CStarMatrix

end PaperLib

end
