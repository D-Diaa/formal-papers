module

public import PaperLib.NumberTheory.ModularForms.MaassOperator
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Archimedean Standard Sections, Maass Calculus, and Dual Separation

Archimedean Eisenstein-series calculus, constant-term asymptotics, and finite-dimensional dual
separation used for unitary Shimura varieties:

1. Iwasawa decomposition on $\mathrm{SL}_2(\mathbb{R})$, `so2ComplexUnit`, weight-$\ell$
   archimedean standard section `archStdSection`, and Eisenstein-summand formula.
2. Maass lowering/raising on `eisensteinSummand` and smooth central-derivative lowering.
3. Constant-term Laurent expansion and four-regime $v \to \infty$ asymptotics.
4. Finite-dimensional rational and integral dual-functional separation.

## Main declarations

- `UnitaryShimura.iwasawaN`, `UnitaryShimura.iwasawaM`, `UnitaryShimura.gTau`,
  `UnitaryShimura.so2ComplexUnit`, `UnitaryShimura.archStdSection`,
  `UnitaryShimura.gTau_smul_I`, `UnitaryShimura.denom_gTau_I`,
  `UnitaryShimura.exists_iwasawa_mul_gTau`, `UnitaryShimura.archStdSection_mul_gTau`,
  `UnitaryShimura.tsum_archStdSection_mul_gTau`.
- `UnitaryShimura.eisensteinSummand`, `UnitaryShimura.maassLowering_eisensteinSummand`,
  `UnitaryShimura.maassRaising_eisensteinSummand`, `UnitaryShimura.vecMaassLowering`,
  `UnitaryShimura.vecMaassLowering_at_base_eq_zero`,
  `UnitaryShimura.vecMaassLowering_deriv_at_base`.
- `UnitaryShimura.siegelWeilKappa`, `UnitaryShimura.constTermCoeff`,
  `UnitaryShimura.tendsto_constTerm_sub_kappa_log`,
  `UnitaryShimura.tendsto_eisensteinCoeffDeriv_sub_kappa_log`.
- `UnitaryShimura.exists_dual_mem_annihilator_ne_zero`,
  `UnitaryShimura.exists_int_dual_mem_annihilator_ne_zero`.
-/

public section
noncomputable section

open Complex Filter Matrix Matrix.SpecialLinearGroup ModularForm
open scoped ContDiff MatrixGroups ModularForm Real Topology UpperHalfPlane

namespace UnitaryShimura

/-! ### 1. Iwasawa Decomposition on `SL(2, ℝ)` and Archimedean Standard Sections -/

/-- Unipotent upper-triangular matrix `n(b) = [[1, b], [0, 1]] ∈ SL(2, ℝ)`. -/
def iwasawaN (b : ℝ) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => b | 1, 0 => 0 | 1, 1 => 1, by simp [Matrix.det_fin_two]⟩

/-- Diagonal Levi matrix `m(a) = [[a, 0], [0, a⁻¹]] ∈ SL(2, ℝ)` for `a ≠ 0`. -/
def iwasawaM (a : ℝ) (ha : a ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => a⁻¹, by simp [Matrix.det_fin_two, ha]⟩

/-- The Iwasawa representative `g_τ = n(Re τ) * m(√(Im τ)) ∈ SL(2, ℝ)` for `τ ∈ ℍ`. -/
def gTau (τ : ℍ) : SL(2, ℝ) :=
  iwasawaN τ.re * iwasawaM (Real.sqrt τ.im) (Real.sqrt_pos.mpr τ.im_pos).ne'

/-- The complex character `k ↦ k₀₀ + i k₀₁` on `SL(2, ℝ)` restricting to `SO(2, ℝ) ≃ S¹`. -/
def so2ComplexUnit (k : SL(2, ℝ)) : ℂ := (k 0 0 : ℂ) + I * (k 0 1 : ℂ)

theorem iwasawaN_def (b : ℝ) : (iwasawaN b : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => b | 1, 0 => 0 | 1, 1 => 1 := by rfl

theorem iwasawaM_def (a : ℝ) (ha : a ≠ 0) : (iwasawaM a ha : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of fun i j ↦ match i, j with | 0, 0 => a | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => a⁻¹ := by rfl

theorem gTau_def (τ : ℍ) :
    gTau τ = iwasawaN τ.re * iwasawaM (Real.sqrt τ.im) (Real.sqrt_pos.mpr τ.im_pos).ne' := by rfl

theorem so2ComplexUnit_def (k : SL(2, ℝ)) :
    so2ComplexUnit k = (k 0 0 : ℂ) + I * (k 0 1 : ℂ) := by rfl

@[simp] theorem so2ComplexUnit_one : so2ComplexUnit 1 = 1 := by simp [so2ComplexUnit]

private lemma iN00 (b : ℝ) : iwasawaN b 0 0 = 1 := rfl

private lemma iN01 (b : ℝ) : iwasawaN b 0 1 = b := rfl

private lemma iN10 (b : ℝ) : iwasawaN b 1 0 = 0 := rfl

private lemma iN11 (b : ℝ) : iwasawaN b 1 1 = 1 := rfl

private lemma iM00 (a : ℝ) (h : a ≠ 0) : iwasawaM a h 0 0 = a := rfl

private lemma iM01 (a : ℝ) (h : a ≠ 0) : iwasawaM a h 0 1 = 0 := rfl

private lemma iM10 (a : ℝ) (h : a ≠ 0) : iwasawaM a h 1 0 = 0 := rfl

private lemma iM11 (a : ℝ) (h : a ≠ 0) : iwasawaM a h 1 1 = a⁻¹ := rfl

private lemma gT00 (τ : ℍ) : gTau τ 0 0 = Real.sqrt τ.im := by
  simp [gTau, Matrix.mul_apply, Fin.sum_univ_two, iN00, iN01, iM00, iM10]

private lemma gT01 (τ : ℍ) : gTau τ 0 1 = τ.re * (Real.sqrt τ.im)⁻¹ := by
  simp [gTau, Matrix.mul_apply, Fin.sum_univ_two, iN00, iN01, iM01, iM11]

private lemma gT10 (τ : ℍ) : gTau τ 1 0 = 0 := by
  simp [gTau, Matrix.mul_apply, Fin.sum_univ_two, iN10, iN11, iM00, iM10]

private lemma gT11 (τ : ℍ) : gTau τ 1 1 = (Real.sqrt τ.im)⁻¹ := by
  simp [gTau, Matrix.mul_apply, Fin.sum_univ_two, iN10, iN11, iM01, iM11]

private lemma sl_det_val (γ : SL(2, ℝ)) : ((γ : GL (Fin 2) ℝ)).det.val = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply]; simp

private lemma sl_det_pos (γ : SL(2, ℝ)) : 0 < ((γ : GL (Fin 2) ℝ)).det.val := by
  rw [sl_det_val]; exact zero_lt_one

private lemma so2_entries {k : SL(2, ℝ)} (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈
    Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    k 1 0 = -k 0 1 ∧ k 1 1 = k 0 0 ∧ (k 0 0) ^ 2 + (k 0 1) ^ 2 = 1 := by
  have horth : (k : Matrix (Fin 2) (Fin 2) ℝ) * (k : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp ((Matrix.mem_specialOrthogonalGroup_iff).mp hk).1
  have hdet : k 0 0 * k 1 1 - k 0 1 * k 1 0 = 1 :=
    (Matrix.det_fin_two (k : Matrix (Fin 2) (Fin 2) ℝ)).symm.trans k.det_coe
  have h00 : k 0 0 * k 0 0 + k 0 1 * k 0 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun horth 0) 0
  have h01 : k 0 0 * k 1 0 + k 0 1 * k 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun horth 0) 1
  exact ⟨by nlinarith [sq_nonneg (k 0 0 - k 1 1), sq_nonneg (k 0 1 + k 1 0)],
    by nlinarith [sq_nonneg (k 0 0 - k 1 1), sq_nonneg (k 0 1 + k 1 0)], by nlinarith⟩

/-- Right multiplicativity of `so2ComplexUnit` by an element of `SO(2, ℝ)`. -/
theorem so2ComplexUnit_mul {k₁ k₂ : SL(2, ℝ)}
    (hk₂ : (k₂ : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    so2ComplexUnit (k₁ * k₂) = so2ComplexUnit k₁ * so2ComplexUnit k₂ := by
  obtain ⟨h10₂, h11₂, -⟩ := so2_entries hk₂
  have hm00 : (k₁ * k₂) 0 0 = k₁ 0 0 * k₂ 0 0 + k₁ 0 1 * (-k₂ 0 1) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10₂]
  have hm01 : (k₁ * k₂) 0 1 = k₁ 0 0 * k₂ 0 1 + k₁ 0 1 * k₂ 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h11₂]
  rw [so2ComplexUnit, so2ComplexUnit, so2ComplexUnit, hm00, hm01]
  push_cast; linear_combination -(k₁ 0 1 : ℂ) * (k₂ 0 1 : ℂ) * I_sq

/-- Every element of `SO(2, ℝ)` has unit-norm complex unit `‖so2ComplexUnit k‖ = 1`. -/
theorem norm_so2ComplexUnit {k : SL(2, ℝ)}
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ‖so2ComplexUnit k‖ = 1 := by
  obtain ⟨-, -, hsq⟩ := so2_entries hk
  have hnorm_sq : ‖so2ComplexUnit k‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, so2ComplexUnit, Complex.normSq_apply]
    simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      add_zero, add_im, mul_im, one_mul, zero_add]; nlinarith
  nlinarith [norm_nonneg (so2ComplexUnit k)]

private lemma sl_smul_eq_toGL_smul (γ : SL(2, ℝ)) (τ : ℍ) : γ • τ = (γ : GL (Fin 2) ℝ) • τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (sl_det_pos γ), UpperHalfPlane.specialLinearGroup_apply]
  rfl

/-- The Iwasawa representative `gTau τ` maps `UpperHalfPlane.I` to `τ`. -/
theorem gTau_smul_I (τ : ℍ) : gTau τ • UpperHalfPlane.I = τ := by
  apply UpperHalfPlane.ext
  rw [sl_smul_eq_toGL_smul, UpperHalfPlane.coe_smul_of_det_pos (sl_det_pos _)]
  have hsc : (Real.sqrt τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr τ.im_pos).ne'
  have hsq : (Real.sqrt τ.im : ℂ) * (Real.sqrt τ.im : ℂ) = (τ.im : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt τ.im_pos.le
  change ((gTau τ 0 0 : ℂ) * I + (gTau τ 0 1 : ℂ)) /
      ((gTau τ 1 0 : ℂ) * I + (gTau τ 1 1 : ℂ)) = (τ : ℂ)
  rw [gT00, gT01, gT10, gT11]; push_cast
  have hτ : (τ : ℂ) = (τ.re : ℂ) + (τ.im : ℂ) * I := (Complex.re_add_im (τ : ℂ)).symm
  rw [hτ]; field_simp [hsc]; linear_combination I * hsq

/-- The automorphy factor of `gTau τ` at `i` is `(√(Im τ))⁻¹`. -/
theorem denom_gTau_I (τ : ℍ) :
    UpperHalfPlane.denom (gTau τ) UpperHalfPlane.I = ((Real.sqrt τ.im)⁻¹ : ℂ) := by
  change (gTau τ 1 0 : ℂ) * I + (gTau τ 1 1 : ℂ) = ((Real.sqrt τ.im)⁻¹ : ℂ); rw [gT10, gT11]; simp

private lemma norm_denom_SL_pos (γ : SL(2, ℝ)) (τ : ℍ) :
    0 < ‖UpperHalfPlane.denom γ τ‖ := norm_pos_iff.mpr (UpperHalfPlane.denom_ne_zero γ τ)

/-- Iwasawa factorization of `γ * gTau τ` on `SL(2, ℝ)`: there exist `β : ℝ`, `α > 0`, and
`k ∈ SO(2, ℝ)` such that `γ * gTau τ = iwasawaN β * iwasawaM α hα.ne' * k`, with
`α = √(Im τ) / ‖j(γ, τ)‖` and `so2ComplexUnit k = star (j(γ, τ)) / ‖j(γ, τ)‖`. -/
theorem exists_iwasawa_mul_gTau (γ : SL(2, ℝ)) (τ : ℍ) :
    ∃ (β α : ℝ) (hα : 0 < α) (k : SL(2, ℝ)),
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      γ * gTau τ = iwasawaN β * iwasawaM α hα.ne' * k ∧
      α = Real.sqrt τ.im / ‖UpperHalfPlane.denom γ τ‖ ∧
      so2ComplexUnit k = star (UpperHalfPlane.denom γ τ) / (‖UpperHalfPlane.denom γ τ‖ : ℂ) := by
  set r : ℝ := ‖UpperHalfPlane.denom γ τ‖
  have hr : 0 < r := norm_denom_SL_pos γ τ; have hr0 : r ≠ 0 := hr.ne'
  set sv : ℝ := Real.sqrt τ.im
  have hsv : 0 < sv := Real.sqrt_pos.mpr τ.im_pos; have hsv0 : sv ≠ 0 := hsv.ne'
  have hsv_sq : sv ^ 2 = τ.im := Real.sq_sqrt τ.im_pos.le
  set p : ℝ := (UpperHalfPlane.denom γ τ).re; set q : ℝ := (UpperHalfPlane.denom γ τ).im
  have hp : p = γ 1 0 * τ.re + γ 1 1 := by
    change ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)).re = _; simp [Complex.mul_re]
  have hq : q = γ 1 0 * τ.im := by
    change ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)).im = _; simp [Complex.mul_im]
  have hpq : p ^ 2 + q ^ 2 = r ^ 2 := by
    have hns := Complex.normSq_eq_norm_sq (UpperHalfPlane.denom γ τ)
    rw [Complex.normSq_apply] at hns; linarith
  set kmat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p / r | 0, 1 => -(q / r) | 1, 0 => q / r | 1, 1 => p / r
  have hkdet : kmat.det = 1 := by
    simp only [kmat, Matrix.det_fin_two, Matrix.of_apply]; field_simp [hr0]; linarith
  let k : SL(2, ℝ) := ⟨kmat, hkdet⟩
  have hkSO : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
    refine ⟨?_, hkdet⟩; ext i j; fin_cases i <;> fin_cases j <;>
      simp [k, kmat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hr0] <;> linarith
  set α : ℝ := sv / r; have hα : 0 < α := div_pos hsv hr
  set a := γ 0 0; set b := γ 0 1; set c := γ 1 0; set d := γ 1 1
  have hγdet : a * d - b * c = 1 :=
    (Matrix.det_fin_two (γ : Matrix (Fin 2) (Fin 2) ℝ)).symm.trans γ.det_coe
  set β : ℝ := ((a * τ.re + b) * p + a * τ.im * q) / r ^ 2
  have hNM (i j : Fin 2) :
      ((iwasawaN β * iwasawaM α hα.ne' * k : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (iwasawaN β i 0 * iwasawaM α hα.ne' 0 0 + iwasawaN β i 1 * iwasawaM α hα.ne' 1 0) * k 0 j +
        (iwasawaN β i 0 * iwasawaM α hα.ne' 0 1 + iwasawaN β i 1 * iwasawaM α hα.ne' 1 1) * k 1 j :=
    by simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hγg (i j : Fin 2) : ((γ * gTau τ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      γ i 0 * gTau τ 0 j + γ i 1 * gTau τ 1 j := by simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨β, α, hα, k, hkSO, ?_, rfl, ?_⟩
  · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
    · change ((γ * gTau τ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
        ((iwasawaN β * iwasawaM α hα.ne' * k : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [hγg 0 0, hNM 0 0, gT00, gT10, iN00, iN01, iM00, iM01, iM10, iM11]
      change a * sv + b * 0 = (1 * α + β * 0) * (p / r) + (1 * 0 + β * α⁻¹) * (q / r)
      dsimp only [α, β]; field_simp [hr0, hsv0]
      rw [show sv * (a * sv + b * 0) * r ^ 3 = a * r * sv ^ 2 * r ^ 2 by ring,
        show sv * p * (sv * r + 0 * ((a * τ.re + b) * p + a * τ.im * q)) +
            r * q * (sv * 0 * r + ((a * τ.re + b) * p + a * τ.im * q)) =
            sv ^ 2 * r * p + r * q * ((a * τ.re + b) * p + a * τ.im * q) by ring,
        ← hpq, hsv_sq, hp, hq]
      linear_combination (r * τ.im * (c * τ.re + d)) * hγdet
    · change ((γ * gTau τ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        ((iwasawaN β * iwasawaM α hα.ne' * k : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      rw [hγg 0 1, hNM 0 1, gT01, gT11, iN00, iN01, iM00, iM01, iM10, iM11]
      change a * (τ.re * sv⁻¹) + b * sv⁻¹ =
        (1 * α + β * 0) * (-(q / r)) + (1 * 0 + β * α⁻¹) * (p / r)
      dsimp only [α, β]; field_simp [hr0, hsv0]
      rw [show (a * τ.re + b) * r ^ 3 = (a * τ.re + b) * r * r ^ 2 by ring,
        show -(sv * q * (sv * r + ((a * τ.re + b) * p + a * τ.im * q) * 0)) +
            r * p * (sv * r * 0 + ((a * τ.re + b) * p + a * τ.im * q)) =
            -(sv ^ 2 * r * q) + r * p * ((a * τ.re + b) * p + a * τ.im * q) by ring,
        ← hpq, hsv_sq, hp, hq]
      linear_combination -(r * c * τ.im ^ 2) * hγdet
    · change ((γ * gTau τ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
        ((iwasawaN β * iwasawaM α hα.ne' * k : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [hγg 1 0, hNM 1 0, gT00, gT10, iN10, iN11, iM00, iM01, iM10, iM11]
      change c * sv + d * 0 = (0 * α + 1 * 0) * (p / r) + (0 * 0 + 1 * α⁻¹) * (q / r)
      dsimp only [α]; field_simp [hr0, hsv0]
      rw [show sv * (c * sv + d * 0) * r ^ 2 = c * sv ^ 2 * r ^ 2 by ring, hsv_sq, hq]; ring
    · change ((γ * gTau τ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        ((iwasawaN β * iwasawaM α hα.ne' * k : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [hγg 1 1, hNM 1 1, gT01, gT11, iN10, iN11, iM00, iM01, iM10, iM11]
      change c * (τ.re * sv⁻¹) + d * sv⁻¹ =
        (0 * α + 1 * 0) * (-(q / r)) + (0 * 0 + 1 * α⁻¹) * (p / r)
      dsimp only [α]; field_simp [hr0, hsv0]; rw [hp]; ring
  · simp only [so2ComplexUnit, k, kmat, Matrix.of_apply]
    conv_rhs => rw [← Complex.re_add_im (UpperHalfPlane.denom γ τ)]
    simp only [star_add, star_mul', RCLike.star_def, conj_ofReal, conj_I, ofReal_neg, ofReal_div]
    dsimp only [p, q, r]; ring

/-- Normalized weight-`ℓ` archimedean standard section `Φ_∞(g, s)` on `SL(2, ℝ)`. -/
def archStdSection (ℓ : ℤ) (g : SL(2, ℝ)) (s : ℂ) : ℂ :=
  ((‖UpperHalfPlane.denom g UpperHalfPlane.I‖ : ℂ) ^ (-(2 * s + 1 - (ℓ : ℂ)))) *
    UpperHalfPlane.denom g UpperHalfPlane.I ^ (-ℓ)

theorem archStdSection_def (ℓ : ℤ) (g : SL(2, ℝ)) (s : ℂ) : archStdSection ℓ g s =
    ((‖UpperHalfPlane.denom g UpperHalfPlane.I‖ : ℂ) ^ (-(2 * s + 1 - (ℓ : ℂ)))) *
      UpperHalfPlane.denom g UpperHalfPlane.I ^ (-ℓ) := by rfl

@[simp] theorem archStdSection_one (ℓ : ℤ) (s : ℂ) : archStdSection ℓ 1 s = 1 := by
  have hden : UpperHalfPlane.denom ((1 : SL(2, ℝ)) : GL (Fin 2) ℝ) UpperHalfPlane.I = 1 := by
    change ((1 : SL(2, ℝ)) 1 0 : ℂ) * I + ((1 : SL(2, ℝ)) 1 1 : ℂ) = 1; simp
  rw [archStdSection, hden]; simp

/-- Left `N`-invariance of `archStdSection`. -/
theorem archStdSection_iwasawaN_mul (ℓ : ℤ) (b : ℝ) (g : SL(2, ℝ)) (s : ℂ) :
    archStdSection ℓ (iwasawaN b * g) s = archStdSection ℓ g s := by
  have hd : UpperHalfPlane.denom ((iwasawaN b * g : SL(2, ℝ)) : GL (Fin 2) ℝ) UpperHalfPlane.I =
      UpperHalfPlane.denom (g : GL (Fin 2) ℝ) UpperHalfPlane.I := by
    change ((iwasawaN b * g) 1 0 : ℂ) * I + ((iwasawaN b * g) 1 1 : ℂ) =
      (g 1 0 : ℂ) * I + (g 1 1 : ℂ); simp [Matrix.mul_apply, Fin.sum_univ_two, iN10, iN11]
  rw [archStdSection, archStdSection, hd]

/-- Left `M`-scaling of `archStdSection` for `a > 0`: `Φ_∞(m(a) g, s) = a^{2s + 1} Φ_∞(g, s)`. -/
theorem archStdSection_iwasawaM_mul (ℓ : ℤ) {a : ℝ} (ha : 0 < a) (g : SL(2, ℝ)) (s : ℂ) :
    archStdSection ℓ (iwasawaM a ha.ne' * g) s = (a : ℂ) ^ (2 * s + 1) * archStdSection ℓ g s := by
  have hd : UpperHalfPlane.denom ((iwasawaM a ha.ne' * g : SL(2, ℝ)) : GL (Fin 2) ℝ)
      UpperHalfPlane.I = (a⁻¹ : ℂ) * UpperHalfPlane.denom (g : GL (Fin 2) ℝ) UpperHalfPlane.I := by
    change ((iwasawaM a ha.ne' * g) 1 0 : ℂ) * I + ((iwasawaM a ha.ne' * g) 1 1 : ℂ) =
      (a⁻¹ : ℂ) * ((g 1 0 : ℂ) * I + (g 1 1 : ℂ))
    simp [Matrix.mul_apply, Fin.sum_univ_two, iM10, iM11]; ring
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha
  rw [archStdSection, archStdSection, hd, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le, ofReal_mul, mul_zpow, _root_.inv_zpow, _root_.zpow_neg, inv_inv,
    Complex.mul_cpow_ofReal_nonneg ha_inv_pos.le (norm_denom_SL_pos g _).le]
  have h1 : ((a⁻¹ : ℝ) : ℂ) ^ (-(2 * s + 1 - (ℓ : ℂ))) = (a : ℂ) ^ (2 * s + 1 - (ℓ : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha_inv_pos.ne'),
      Complex.cpow_def_of_ne_zero ha0, ← Complex.ofReal_log ha_inv_pos.le, Real.log_inv,
      ofReal_neg, Complex.ofReal_log ha.le]; congr 1; ring
  have h2 : (a : ℂ) ^ (2 * s + 1 - (ℓ : ℂ)) * (a : ℂ) ^ ℓ = (a : ℂ) ^ (2 * s + 1) := by
    rw [← Complex.cpow_intCast, ← Complex.cpow_add _ _ ha0]; congr 1; ring
  rw [h1]
  linear_combination (‖UpperHalfPlane.denom (g : GL (Fin 2) ℝ) UpperHalfPlane.I‖ : ℂ) ^
    (-(2 * s + 1 - (ℓ : ℂ))) * UpperHalfPlane.denom (g : GL (Fin 2) ℝ) UpperHalfPlane.I ^ (-ℓ) * h2

/-- Right `SO(2, ℝ)`-equivariance of `archStdSection`. -/
theorem archStdSection_mul_so2 (ℓ : ℤ) (g k : SL(2, ℝ))
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) (s : ℂ) :
    archStdSection ℓ (g * k) s = archStdSection ℓ g s * so2ComplexUnit k ^ ℓ := by
  have hd : UpperHalfPlane.denom ((g * k : SL(2, ℝ)) : GL (Fin 2) ℝ) UpperHalfPlane.I =
      UpperHalfPlane.denom (g : GL (Fin 2) ℝ) UpperHalfPlane.I * star (so2ComplexUnit k) := by
    obtain ⟨h10, h11, -⟩ := so2_entries hk
    have hm10 : (g * k) 1 0 = g 1 0 * k 0 0 + g 1 1 * (-k 0 1) := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h10]
    have hm11 : (g * k) 1 1 = g 1 0 * k 0 1 + g 1 1 * k 0 0 := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
    change ((g * k) 1 0 : ℂ) * I + ((g * k) 1 1 : ℂ) =
      ((g 1 0 : ℂ) * I + (g 1 1 : ℂ)) * star ((k 0 0 : ℂ) + I * (k 0 1 : ℂ))
    rw [hm10, hm11]; simp only [star_add, star_mul', RCLike.star_def, conj_ofReal, conj_I]
    push_cast; linear_combination (g 1 0 : ℂ) * (k 0 1 : ℂ) * I_sq
  have hnorm : ‖so2ComplexUnit k‖ = 1 := norm_so2ComplexUnit hk
  have hunit : so2ComplexUnit k * star (so2ComplexUnit k) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj', hnorm]; norm_num
  have hstar_inv : (star (so2ComplexUnit k)) ^ (-ℓ) = so2ComplexUnit k ^ ℓ := by
    rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_eq_of_mul_eq_one_left hunit]
  rw [archStdSection, archStdSection, hd, norm_mul, norm_star, hnorm, mul_one, mul_zpow, hstar_inv]
  ring

/-- Archimedean standard section formula on `γ * gTau τ`:
`Φ_∞(γ g_τ, s) = j(g_τ, i)^{-ℓ} * Im(γ τ)^{s + (1 - ℓ)/2} * j(γ, τ)^{-ℓ}`. -/
theorem archStdSection_mul_gTau (ℓ : ℤ) (γ : SL(2, ℝ)) (τ : ℍ) (s : ℂ) :
    archStdSection ℓ (γ * gTau τ) s =
      UpperHalfPlane.denom (gTau τ) UpperHalfPlane.I ^ (-ℓ) *
        (((γ • τ).im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2)) *
        UpperHalfPlane.denom γ τ ^ (-ℓ) := by
  obtain ⟨β, α, hα, k, hkSO, hfac, hα_eq, hk_eq⟩ := exists_iwasawa_mul_gTau γ τ
  rw [hfac, archStdSection_mul_so2 ℓ _ k hkSO, archStdSection_iwasawaN_mul,
    show iwasawaM α hα.ne' = iwasawaM α hα.ne' * 1 by simp,
    archStdSection_iwasawaM_mul ℓ hα 1, archStdSection_one, mul_one, hα_eq, hk_eq, denom_gTau_I]
  set r : ℝ := ‖UpperHalfPlane.denom γ τ‖
  have hr : 0 < r := norm_denom_SL_pos γ τ
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsv : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
  have hsv0 : (Real.sqrt τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsv.ne'
  have hden0 : UpperHalfPlane.denom γ τ ≠ 0 := UpperHalfPlane.denom_ne_zero γ τ
  have hk_zpow : (star (UpperHalfPlane.denom γ τ) / (r : ℂ)) ^ ℓ =
      (r : ℂ) ^ ℓ * UpperHalfPlane.denom γ τ ^ (-ℓ) := by
    have hq : star (UpperHalfPlane.denom γ τ) / (r : ℂ) =
        (r : ℂ) * (UpperHalfPlane.denom γ τ)⁻¹ := by
      field_simp [hr0, hden0]; linear_combination (by rw [RCLike.star_def, Complex.mul_conj'] :
        UpperHalfPlane.denom γ τ * star (UpperHalfPlane.denom γ τ) = (r : ℂ) ^ 2)
    rw [hq, mul_zpow, _root_.inv_zpow, _root_.zpow_neg]
  have himR : (γ • τ).im = (Real.sqrt τ.im / r) ^ 2 := by
    rw [sl_smul_eq_toGL_smul, UpperHalfPlane.im_smul_eq_div_normSq, sl_det_val, abs_one, one_mul,
      div_pow, Real.sq_sqrt τ.im_pos.le, Complex.normSq_eq_norm_sq]
  have hratio_pos : 0 < Real.sqrt τ.im / r := div_pos hsv hr
  have hcpow_im : (((γ • τ).im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2)) =
      ((Real.sqrt τ.im / r : ℝ) : ℂ) ^ (2 * s + 1) *
        ((Real.sqrt τ.im / r : ℝ) : ℂ) ^ (-(ℓ : ℂ)) := by
    rw [himR,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hratio_pos.ne')),
      ← Complex.ofReal_log (pow_nonneg hratio_pos.le 2), Real.log_pow, Nat.cast_ofNat,
      ofReal_mul, ofReal_ofNat, Complex.ofReal_log hratio_pos.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hratio_pos.ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hratio_pos.ne')]; congr 1; ring
  have hinv_sv : ((Real.sqrt τ.im : ℂ)⁻¹) ^ (-ℓ) = (Real.sqrt τ.im : ℂ) ^ ℓ := by
    rw [_root_.inv_zpow, _root_.zpow_neg, inv_inv]
  have hdiv_pow : ((Real.sqrt τ.im / r : ℝ) : ℂ) ^ (-(ℓ : ℂ)) =
      (r : ℂ) ^ ℓ * ((Real.sqrt τ.im : ℂ) ^ ℓ)⁻¹ := by
    rw [← Int.cast_neg, Complex.cpow_intCast, ofReal_div, div_zpow, _root_.zpow_neg,
      _root_.zpow_neg, div_inv_eq_mul, mul_comm]
  rw [hk_zpow, hcpow_im, hinv_sv, hdiv_pow]
  linear_combination -((Real.sqrt τ.im / r : ℝ) : ℂ) ^ (2 * s + 1) *
    UpperHalfPlane.denom γ τ ^ (-ℓ) * (r : ℂ) ^ ℓ * mul_inv_cancel₀ (zpow_ne_zero ℓ hsv0)

/-- Summed archimedean standard section identity factoring out `j(g_τ, i)^{-ℓ}`. -/
theorem tsum_archStdSection_mul_gTau {ι : Type*} (ℓ : ℤ) (γ : ι → SL(2, ℝ))
    (Φ_f : ι → ℂ) (τ : ℍ) (s : ℂ) :
    ∑' i : ι, archStdSection ℓ (γ i * gTau τ) s * Φ_f i =
      UpperHalfPlane.denom (gTau τ) UpperHalfPlane.I ^ (-ℓ) *
        ∑' i : ι, (((γ i • τ).im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2)) *
          UpperHalfPlane.denom (γ i) τ ^ (-ℓ) * Φ_f i := by
  rw [← tsum_mul_left]; exact tsum_congr fun i ↦ by rw [archStdSection_mul_gTau]; ring

/-! ### 2. Maass Lowering and Raising on Eisenstein Summands -/

/-- The classical Eisenstein summand `Im(γ τ)^{s + (1 - ℓ)/2} * j(γ, τ)^{-ℓ}` on `ℍ`. -/
def eisensteinSummand (ℓ : ℤ) (s : ℂ) (γ : SL(2, ℝ)) (τ : ℍ) : ℂ :=
  (((γ • τ).im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2)) * UpperHalfPlane.denom γ τ ^ (-ℓ)

theorem eisensteinSummand_def (ℓ : ℤ) (s : ℂ) (γ : SL(2, ℝ)) (τ : ℍ) :
    eisensteinSummand ℓ s γ τ =
      (((γ • τ).im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2)) * UpperHalfPlane.denom γ τ ^ (-ℓ) := by rfl

private lemma isC1OnUpperHalfPlane_im_cpow (α : ℂ) :
    IsC1OnUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ α) := by
  rw [isC1OnUpperHalfPlane_iff]
  have him : ContDiffOn ℝ 1 (fun w : ℂ ↦ (w.im : ℂ)) {w : ℂ | 0 < w.im} :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn Complex.imCLM.contDiff.contDiffOn
  have hlog : ContDiffOn ℝ 1 (fun w : ℂ ↦ Complex.log (w.im : ℂ)) {w : ℂ | 0 < w.im} := by
    intro w hw
    have hc : ContDiffAt ℂ 1 Complex.log (w.im : ℂ) :=
      Complex.contDiffAt_log (Or.inl (by simpa using hw))
    exact (hc.restrict_scalars ℝ).comp_contDiffWithinAt w (him w hw)
  have hexp : ContDiff ℝ 1 Complex.exp :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := 1)).restrict_scalars ℝ
  have hprod : ContDiffOn ℝ 1 (fun w : ℂ ↦ Complex.log (w.im : ℂ) * α) {w : ℂ | 0 < w.im} :=
    hlog.mul contDiffOn_const
  refine (hexp.comp_contDiffOn hprod).congr fun w hw ↦ ?_
  simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hw)) α

private lemma wirtinger_im_cpow (α : ℂ) (τ : ℍ) :
    dbarUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ α) τ =
      (2 : ℂ)⁻¹ * I * α * (τ.im : ℂ) ^ (α - 1) ∧
    dUpperHalfPlane (fun z : ℍ ↦ (z.im : ℂ) ^ α) τ =
      -(2 : ℂ)⁻¹ * I * α * (τ.im : ℂ) ^ (α - 1) := by
  have hx : (fun x : ℝ ↦ ((fun z : ℍ ↦ (z.im : ℂ) ^ α) ∘ UpperHalfPlane.ofComplex)
      ((x : ℂ) + (τ.im : ℂ) * I)) = fun _ : ℝ ↦ (τ.im : ℂ) ^ α := by
    ext x; simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((x : ℂ) + (τ.im : ℂ) * I).im by simp [τ.im_pos])]
  have hy_ev : (fun y : ℝ ↦ ((fun z : ℍ ↦ (z.im : ℂ) ^ α) ∘ UpperHalfPlane.ofComplex)
      ((τ.re : ℂ) + (y : ℂ) * I)) =ᶠ[𝓝 τ.im] fun y : ℝ ↦ (y : ℂ) ^ α := by
    filter_upwards [isOpen_Ioi.mem_nhds τ.im_pos] with y hy
    simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos
      (show 0 < ((τ.re : ℂ) + (y : ℂ) * I).im by simp [show 0 < y from hy])]
  have hy_d : deriv (fun y : ℝ ↦ (y : ℂ) ^ α) τ.im = α * (τ.im : ℂ) ^ (α - 1) :=
    Complex.deriv_ofReal_cpow_const α τ.im_pos.ne'
  exact ⟨by rw [dbarUpperHalfPlane_def, hx, deriv_const, zero_add, hy_ev.deriv_eq, hy_d]; ring,
    by rw [dUpperHalfPlane_def, hx, deriv_const, hy_ev.deriv_eq, hy_d]; ring⟩

private lemma eisensteinSummand_eq_slash (ℓ : ℤ) (s : ℂ) (γ : SL(2, ℝ)) :
    eisensteinSummand ℓ s γ =
      (fun z : ℍ ↦ (z.im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2)) ∣[ℓ] (γ : GL (Fin 2) ℝ) := by
  ext τ
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, ite_eq_left (sl_det_pos γ),
    ContinuousAlgEquiv.refl_apply, sl_det_val, abs_one, ofReal_one, _root_.one_zpow, mul_one,
    eisensteinSummand_def, sl_smul_eq_toGL_smul]

/-- Maass lowering on Eisenstein summands shifts the weight by `-2` with factor `s + (1 - ℓ)/2`. -/
theorem maassLowering_eisensteinSummand (ℓ : ℤ) (s : ℂ) (γ : SL(2, ℝ)) (τ : ℍ) :
    maassLowering (eisensteinSummand ℓ s γ) τ =
      (s + (1 - (ℓ : ℂ)) / 2) * eisensteinSummand (ℓ - 2) s γ τ := by
  have h1 := congrFun (maassLowering_SL2R_slash ℓ
    (isC1OnUpperHalfPlane_im_cpow (s + (1 - (ℓ : ℂ)) / 2)) γ) τ
  rw [← eisensteinSummand_eq_slash] at h1; rw [h1]
  have hfun : maassLowering (fun z : ℍ ↦ (z.im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2)) =
      (s + (1 - (ℓ : ℂ)) / 2) •
        fun z : ℍ ↦ (z.im : ℂ) ^ (s + (1 - ((ℓ - 2 : ℤ) : ℂ)) / 2) := by
    ext z; have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    rw [maassLowering_def, (wirtinger_im_cpow _ z).1, Pi.smul_apply, smul_eq_mul,
      show (z.im : ℂ) ^ (s + (1 - ((ℓ - 2 : ℤ) : ℂ)) / 2) =
          (z.im : ℂ) ^ 2 * (z.im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2 - 1) by
        rw [show (z.im : ℂ) ^ 2 = (z.im : ℂ) ^ (2 : ℂ) by norm_cast,
          ← Complex.cpow_add _ _ him]; congr 1; push_cast; ring]
    linear_combination -(s + (1 - (ℓ : ℂ)) / 2) * (z.im : ℂ) ^ 2 *
      (z.im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2 - 1) * I_sq
  rw [hfun, ModularForm.smul_slash, UpperHalfPlane.σ, ite_eq_left (sl_det_pos γ),
    ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul, ← eisensteinSummand_eq_slash]

/-- Maass raising on Eisenstein summands shifts the weight by `+2` with factor `s + (1 + ℓ)/2`. -/
theorem maassRaising_eisensteinSummand (ℓ : ℤ) (s : ℂ) (γ : SL(2, ℝ)) (τ : ℍ) :
    maassRaising (ℓ : ℂ) (eisensteinSummand ℓ s γ) τ =
      (s + (1 + (ℓ : ℂ)) / 2) * eisensteinSummand (ℓ + 2) s γ τ := by
  have h1 := congrFun (maassRaising_SL2R_slash ℓ
    (isC1OnUpperHalfPlane_im_cpow (s + (1 - (ℓ : ℂ)) / 2)) γ) τ
  rw [← eisensteinSummand_eq_slash] at h1; rw [h1]
  have hfun : maassRaising (ℓ : ℂ) (fun z : ℍ ↦ (z.im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2)) =
      (s + (1 + (ℓ : ℂ)) / 2) •
        fun z : ℍ ↦ (z.im : ℂ) ^ (s + (1 - ((ℓ + 2 : ℤ) : ℂ)) / 2) := by
    ext z; have him : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
    have hpow : (z.im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2) =
        (z.im : ℂ) ^ (s + (1 - (ℓ : ℂ)) / 2 - 1) * (z.im : ℂ) := by
      simpa [sub_add_cancel] using Complex.cpow_add (s + (1 - (ℓ : ℂ)) / 2 - 1) 1 him
    have hexp : s + (1 - ((ℓ + 2 : ℤ) : ℂ)) / 2 = s + (1 - (ℓ : ℂ)) / 2 - 1 := by push_cast; ring
    rw [maassRaising_def, (wirtinger_im_cpow _ z).2, hpow, hexp, Pi.smul_apply, smul_eq_mul]
    field_simp [him]; rw [I_sq]; ring
  rw [hfun, ModularForm.smul_slash, UpperHalfPlane.σ, ite_eq_left (sl_det_pos γ),
    ContinuousAlgEquiv.refl_apply, Pi.smul_apply, smul_eq_mul, ← eisensteinSummand_eq_slash]

section VectorMaass
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Vector-valued anti-holomorphic Wirtinger derivative `∂f / ∂τ̄ = ½ (∂_x f + i ∂_y f)`. -/
def vecDbarUpperHalfPlane (f : ℍ → V) (τ : ℍ) : V :=
  ((2 : ℂ)⁻¹) •
    (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re +
      I • deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im)

/-- Vector-valued Maass lowering operator `L f (τ) = -2 i (Im τ)² ∂f / ∂τ̄`. -/
def vecMaassLowering (f : ℍ → V) (τ : ℍ) : V :=
  (-2 * I * (τ.im : ℂ) ^ 2) • vecDbarUpperHalfPlane f τ

theorem vecDbarUpperHalfPlane_def (f : ℍ → V) (τ : ℍ) : vecDbarUpperHalfPlane f τ =
    ((2 : ℂ)⁻¹) •
      (deriv (fun x : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((x : ℂ) + (τ.im : ℂ) * I)) τ.re +
        I • deriv (fun y : ℝ ↦ (f ∘ UpperHalfPlane.ofComplex) ((τ.re : ℂ) + (y : ℂ) * I)) τ.im) :=
  by rfl

theorem vecMaassLowering_def (f : ℍ → V) (τ : ℍ) :
    vecMaassLowering f τ = (-2 * I * (τ.im : ℂ) ^ 2) • vecDbarUpperHalfPlane f τ := by rfl

@[simp] theorem vecMaassLowering_complex (f : ℍ → ℂ) (τ : ℍ) :
    vecMaassLowering f τ = maassLowering f τ := by
  simp [vecMaassLowering, vecDbarUpperHalfPlane, maassLowering_def, dbarUpperHalfPlane_def]

/-- If `L(E s)(τ) = (s - s₀) • F s τ` identically, then `E s₀` is annihilated by Maass lowering. -/
theorem vecMaassLowering_at_base_eq_zero {E F : ℂ → ℍ → V} {s₀ : ℂ}
    (hL : ∀ s τ, vecMaassLowering (E s) τ = (s - s₀) • F s τ) (τ : ℍ) :
    vecMaassLowering (E s₀) τ = 0 := by rw [hL s₀ τ, sub_self, zero_smul]

private lemma hasDerivAt_complex_swap_real {G : ℂ × ℝ → V} {s₀ : ℂ} {t₀ : ℝ}
    (hG : ContDiffAt ℝ 2 G (s₀, t₀))
    (hhol : ∀ᶠ p in 𝓝 (s₀, t₀), DifferentiableAt ℂ (fun s ↦ G (s, p.2)) p.1) :
    HasDerivAt (fun s : ℂ ↦ deriv (fun t : ℝ ↦ G (s, t)) t₀)
      (deriv (fun t : ℝ ↦ deriv (fun s : ℂ ↦ G (s, t)) s₀) t₀) s₀ := by
  have hsymm := (hG.isSymmSndFDerivAt (by norm_num)).eq
  have hdiffG : ∀ᶠ p in 𝓝 (s₀, t₀), DifferentiableAt ℝ G p :=
    (hG.eventually (by norm_num)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hdiffF : DifferentiableAt ℝ (fderiv ℝ G) (s₀, t₀) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hfderiv_apply (u v : ℂ × ℝ) :
      fderiv ℝ (fun p ↦ fderiv ℝ G p u) (s₀, t₀) v = fderiv ℝ (fderiv ℝ G) (s₀, t₀) v u := by
    have hc : HasFDerivAt (fun p ↦ (ContinuousLinearMap.apply ℝ V u) (fderiv ℝ G p))
        ((ContinuousLinearMap.apply ℝ V u).comp (fderiv ℝ (fderiv ℝ G) (s₀, t₀))) (s₀, t₀) :=
      (ContinuousLinearMap.apply ℝ V u).hasFDerivAt.comp (s₀, t₀) hdiffF.hasFDerivAt
    simpa [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hc.fderiv v
  have h_emb_s (s : ℂ) (t : ℝ) : HasFDerivAt (fun z : ℂ ↦ (z, t))
      (ContinuousLinearMap.inl ℝ ℂ ℝ) s := (hasFDerivAt_id s).prodMk (hasFDerivAt_const t s)
  have h_emb_t (s : ℂ) (t : ℝ) : HasFDerivAt (fun u : ℝ ↦ (s, u))
      (ContinuousLinearMap.inr ℝ ℂ ℝ) t := (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t)
  have hCR : ∀ᶠ p in 𝓝 (s₀, t₀),
      fderiv ℝ G p ((I : ℂ), (0 : ℝ)) = I • fderiv ℝ G p ((1 : ℂ), (0 : ℝ)) ∧
      deriv (fun z : ℂ ↦ G (z, p.2)) p.1 = fderiv ℝ G p ((1 : ℂ), (0 : ℝ)) := by
    filter_upwards [hhol, hdiffG] with p hp_hol hp_diff
    have hR := (hp_hol.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    have hcomp := (hp_diff.hasFDerivAt.comp p.1 (h_emb_s p.1 p.2)).fderiv
    have h1 := DFunLike.congr_fun (hR.symm.trans hcomp) (1 : ℂ)
    have hI := DFunLike.congr_fun (hR.symm.trans hcomp) I
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at h1 hI
    exact ⟨by rw [← hI, h1], h1⟩
  have h_ds_ev : (fun t : ℝ ↦ deriv (fun s : ℂ ↦ G (s, t)) s₀) =ᶠ[𝓝 t₀]
      fun t : ℝ ↦ fderiv ℝ G (s₀, t) ((1 : ℂ), (0 : ℝ)) :=
    ((continuous_const.prodMk continuous_id).tendsto t₀).eventually hCR |>.mono fun _ ht ↦ ht.2
  have h_dt_ev : (fun s : ℂ ↦ deriv (fun t : ℝ ↦ G (s, t)) t₀) =ᶠ[𝓝 s₀]
      fun s : ℂ ↦ fderiv ℝ G (s, t₀) ((0 : ℂ), (1 : ℝ)) :=
    ((continuous_id.prodMk continuous_const).tendsto s₀).eventually hdiffG |>.mono fun s hs ↦
      (show HasDerivAt (fun t : ℝ ↦ G (s, t)) (fderiv ℝ G (s, t₀) ((0 : ℂ), (1 : ℝ))) t₀ by
        simpa [Function.comp_def, ContinuousLinearMap.inr_apply] using
          (hs.hasFDerivAt.comp t₀ (h_emb_t s t₀)).hasDerivAt).deriv
  set v₀ : V := fderiv ℝ (fderiv ℝ G) (s₀, t₀) ((0 : ℂ), (1 : ℝ)) ((1 : ℂ), (0 : ℝ))
  have hv₀_eq : deriv (fun t : ℝ ↦ deriv (fun s : ℂ ↦ G (s, t)) s₀) t₀ = v₀ := by
    rw [h_ds_ev.deriv_eq]
    exact (show HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (s₀, t) ((1 : ℂ), (0 : ℝ))) v₀ t₀ by
      simpa [Function.comp_def, ContinuousLinearMap.inr_apply, hfderiv_apply, v₀] using
        ((hdiffF.clm_apply (differentiableAt_const _)).hasFDerivAt.comp t₀
          (h_emb_t s₀ t₀)).hasDerivAt).deriv
  rw [hv₀_eq]
  have hCR_snd : fderiv ℝ (fderiv ℝ G) (s₀, t₀) ((0 : ℂ), (1 : ℝ)) ((I : ℂ), (0 : ℝ)) = I • v₀ := by
    have hev : (fun p ↦ fderiv ℝ G p ((I : ℂ), (0 : ℝ))) =ᶠ[𝓝 (s₀, t₀)]
        fun p ↦ I • fderiv ℝ G p ((1 : ℂ), (0 : ℝ)) := hCR.mono fun _ hp ↦ hp.1
    have hval := DFunLike.congr_fun
      (hev.fderiv_eq.trans ((hdiffF.clm_apply (differentiableAt_const _)).hasFDerivAt.const_smul
        I).fderiv) ((0 : ℂ), (1 : ℝ))
    simp only [smul_apply, hfderiv_apply] at hval; exact hval
  have hreal : HasFDerivAt (fun s : ℂ ↦ fderiv ℝ G (s, t₀) ((0 : ℂ), (1 : ℝ)))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v₀).restrictScalars ℝ) s₀ := by
    refine ((hdiffF.clm_apply (differentiableAt_const _)).hasFDerivAt.comp s₀
      (h_emb_s s₀ t₀)).congr_fderiv ?_; ext w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, hfderiv_apply]
    conv_lhs => rw [show w = (w.re : ℝ) • (1 : ℂ) + (w.im : ℝ) • I by
      simp [Complex.real_smul, Complex.re_add_im]]
    rw [show ((w.re • (1 : ℂ) + w.im • I, (0 : ℝ)) : ℂ × ℝ) =
        w.re • ((1 : ℂ), (0 : ℝ)) + w.im • ((I : ℂ), (0 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      hsymm ((1 : ℂ), (0 : ℝ)), hsymm ((I : ℂ), (0 : ℝ)), hCR_snd]
    conv_rhs => rw [← Complex.re_add_im w]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have hcf : HasFDerivAt (fun s : ℂ ↦ fderiv ℝ G (s, t₀) ((0 : ℂ), (1 : ℝ)))
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v₀) s₀ :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mpr (hasFDerivAt_iff_isLittleO_nhds_zero.mp hreal)
  exact (show HasDerivAt (fun s : ℂ ↦ fderiv ℝ G (s, t₀) ((0 : ℂ), (1 : ℝ))) v₀ s₀ by
    simpa [ContinuousLinearMap.smulRight_apply] using hcf.hasDerivAt).congr_of_eventuallyEq h_dt_ev

/-- Central-derivative Maass lowering identity: if `E` is jointly `C²` in `(s, τ)`, holomorphic in
`s` near `(s₀, τ)`, and `L(E s)(τ) = (s - s₀) • F s τ` near `s₀` with `F (·) τ` continuous at `s₀`,
then `L(∂_s E|_{s = s₀})(τ) = F s₀ τ`. -/
theorem vecMaassLowering_deriv_at_base {E F : ℂ → ℍ → V} {s₀ : ℂ} {τ : ℍ}
    (hE : ContDiffAt ℝ 2 (fun p : ℂ × ℂ ↦ E p.1 (UpperHalfPlane.ofComplex p.2)) (s₀, (τ : ℂ)))
    (hhol : ∀ᶠ p : ℂ × ℂ in 𝓝 (s₀, (τ : ℂ)),
      DifferentiableAt ℂ (fun z ↦ E z (UpperHalfPlane.ofComplex p.2)) p.1)
    (hL : ∀ᶠ s in 𝓝 s₀, vecMaassLowering (E s) τ = (s - s₀) • F s τ)
    (hF : ContinuousAt (fun s ↦ F s τ) s₀) :
    vecMaassLowering (fun τ' ↦ deriv (fun s ↦ E s τ') s₀) τ = F s₀ τ := by
  let φx : ℂ × ℝ → ℂ × ℂ := fun p ↦ (p.1, (p.2 : ℂ) + (τ.im : ℂ) * I)
  let φy : ℂ × ℝ → ℂ × ℂ := fun p ↦ (p.1, (τ.re : ℂ) + (p.2 : ℂ) * I)
  have hφx_at : φx (s₀, τ.re) = (s₀, (τ : ℂ)) := Prod.ext rfl (Complex.re_add_im (τ : ℂ))
  have hφy_at : φy (s₀, τ.im) = (s₀, (τ : ℂ)) := Prod.ext rfl (Complex.re_add_im (τ : ℂ))
  have hφx_cd : ContDiff ℝ 2 φx :=
    contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_snd).add contDiff_const)
  have hφy_cd : ContDiff ℝ 2 φy := contDiff_fst.prodMk
    (contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))
  have hdx := hasDerivAt_complex_swap_real ((hφx_at.symm ▸ hE).comp (s₀, τ.re) hφx_cd.contDiffAt)
    ((hφx_cd.continuous.tendsto (s₀, τ.re)).eventually (by rwa [hφx_at]))
  have hdy := hasDerivAt_complex_swap_real ((hφy_at.symm ▸ hE).comp (s₀, τ.im) hφy_cd.contDiffAt)
    ((hφy_cd.continuous.tendsto (s₀, τ.im)).eventually (by rwa [hφy_at]))
  have hcomb : HasDerivAt (fun s : ℂ ↦ vecMaassLowering (E s) τ)
      (vecMaassLowering (fun τ' ↦ deriv (fun s ↦ E s τ') s₀) τ) s₀ :=
    ((hdx.add (hdy.const_smul I)).const_smul ((2 : ℂ)⁻¹)).const_smul (-2 * I * (τ.im : ℂ) ^ 2)
  have hrhs : HasDerivAt (fun s : ℂ ↦ (s - s₀) • F s τ) (F s₀ τ) s₀ := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc : Tendsto (fun t : ℂ ↦ s₀ + t) (𝓝[≠] 0) (𝓝 s₀) := by
      have h0 : ContinuousAt (fun t : ℂ ↦ s₀ + t) 0 :=
        (continuous_const.add continuous_id).continuousAt
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    refine (hF.tendsto.comp hc).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    dsimp only [Function.comp_apply]
    rw [add_sub_cancel_left, sub_self, zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ ht,
      one_smul]
  exact (hcomb.congr_of_eventuallyEq (hL.mono fun _ h ↦ h.symm)).unique hrhs

end VectorMaass

/-! ### 3. Constant-Term Laurent Expansion and Asymptotic Limit -/

/-- The constant-term logarithmic coefficient `κ = 2` for `n = 1` and `κ = 1` for `n > 1`. -/
def siegelWeilKappa (n : ℕ) : ℝ := if n = 1 then 2 else 1

theorem siegelWeilKappa_def (n : ℕ) : siegelWeilKappa n = if n = 1 then 2 else 1 := by rfl

@[simp] theorem siegelWeilKappa_one : siegelWeilKappa 1 = 2 := by rfl

/-- For `n > 1`, `siegelWeilKappa n = 1`. -/
theorem siegelWeilKappa_of_one_lt {n : ℕ} (hn : 1 < n) : siegelWeilKappa n = 1 := by
  simp [siegelWeilKappa, hn.ne']

/-- The constant-term family `B(0, μ; s, v) = δ_{μ,0} v^{s+1/2-n/2} + B0(s) v^{-s+1/2-n/2}`. -/
def constTermCoeff (n : ℕ) (isZeroMu : Bool) (B0 : ℂ → ℂ) (s : ℂ) (v : ℝ) : ℂ :=
  (if isZeroMu then (1 : ℂ) else 0) * (v : ℂ) ^ (s + 1 / 2 - (n : ℂ) / 2) +
    B0 s * (v : ℂ) ^ (-s + 1 / 2 - (n : ℂ) / 2)

theorem constTermCoeff_def (n : ℕ) (isZeroMu : Bool) (B0 : ℂ → ℂ) (s : ℂ) (v : ℝ) :
    constTermCoeff n isZeroMu B0 s v =
      (if isZeroMu then (1 : ℂ) else 0) * (v : ℂ) ^ (s + 1 / 2 - (n : ℂ) / 2) +
        B0 s * (v : ℂ) ^ (-s + 1 / 2 - (n : ℂ) / 2) := by rfl

/-- Exact derivative of the constant term `B(0, μ; s, v)` in `s` at `s₀ = (n - 1) / 2`. -/
theorem hasDerivAt_constTermCoeff (n : ℕ) (isZeroMu : Bool) {B0 : ℂ → ℂ} {B0' : ℂ}
    (hB0 : HasDerivAt B0 B0' (((n : ℂ) - 1) / 2)) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun s ↦ constTermCoeff n isZeroMu B0 s v)
      ((if isZeroMu then (1 : ℂ) else 0) * (Real.log v : ℂ) +
        (-B0 (((n : ℂ) - 1) / 2) * (Real.log v : ℂ) + B0') *
          (v : ℂ) ^ (-((n : ℂ) - 1)))
      (((n : ℂ) - 1) / 2) := by
  set s₀ : ℂ := ((n : ℂ) - 1) / 2
  have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hd1 : HasDerivAt (fun s : ℂ ↦ (v : ℂ) ^ (s + 1 / 2 - (n : ℂ) / 2))
      ((v : ℂ) ^ (s₀ + 1 / 2 - (n : ℂ) / 2) * Complex.log (v : ℂ) * 1) s₀ :=
    HasDerivAt.const_cpow (c := (v : ℂ))
      (by simpa using ((hasDerivAt_id s₀).add_const (1 / 2 : ℂ)).sub_const ((n : ℂ) / 2))
      (Or.inl hv0)
  have hd2 : HasDerivAt (fun s : ℂ ↦ (v : ℂ) ^ (-s + 1 / 2 - (n : ℂ) / 2))
      ((v : ℂ) ^ (-s₀ + 1 / 2 - (n : ℂ) / 2) * Complex.log (v : ℂ) * (-1)) s₀ :=
    HasDerivAt.const_cpow (c := (v : ℂ))
      (by simpa using (((hasDerivAt_id s₀).neg).add_const (1 / 2 : ℂ)).sub_const ((n : ℂ) / 2))
      (Or.inl hv0)
  refine ((hd1.const_mul (if isZeroMu then (1 : ℂ) else 0)).add (hB0.mul hd2)).congr_deriv ?_
  rw [show s₀ + 1 / 2 - (n : ℂ) / 2 = 0 by dsimp only [s₀]; ring,
    show -s₀ + 1 / 2 - (n : ℂ) / 2 = -((n : ℂ) - 1) by dsimp only [s₀]; ring,
    Complex.cpow_zero, (Complex.ofReal_log hv.le).symm]; ring

/-- Constant-term asymptotic limit as `v → ∞` after subtracting `κ * δ_{μ,0} * log v`. -/
theorem tendsto_constTerm_sub_kappa_log {n : ℕ} (hn : 1 ≤ n) (isZeroMu : Bool)
    {B0 : ℂ → ℂ} {B0' : ℂ} (hB0 : HasDerivAt B0 B0' (((n : ℂ) - 1) / 2))
    (hhol : if n = 1 then B0 0 = -(if isZeroMu then (1 : ℂ) else 0)
            else B0 (((n : ℂ) - 1) / 2) = 0) :
    Tendsto
      (fun v : ℝ ↦
        deriv (fun s ↦ constTermCoeff n isZeroMu B0 s v) (((n : ℂ) - 1) / 2) -
          (siegelWeilKappa n : ℂ) * (if isZeroMu then (1 : ℂ) else 0) * (Real.log v : ℂ))
      atTop (𝓝 (if n = 1 then B0' else 0)) := by
  by_cases hn1 : n = 1
  · subst hn1; simp only [↓reduceIte, siegelWeilKappa_one] at hhol ⊢
    refine tendsto_const_nhds.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun v hv ↦ ?_
    dsimp only; have hd := (hasDerivAt_constTermCoeff 1 isZeroMu hB0 hv).deriv
    simp only [Nat.cast_one, sub_self, zero_div, neg_zero, Complex.cpow_zero, mul_one] at hd ⊢
    rw [hd, hhol]; push_cast; ring
  · have hn_gt : 1 < n := lt_of_le_of_ne hn (Ne.symm hn1)
    simp only [hn1, ↓reduceIte] at hhol ⊢; rw [siegelWeilKappa_of_one_lt hn_gt]
    have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
      linarith
    refine (by simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_rpow_neg_atTop hpos)).const_mul B0' :
        Tendsto (fun v : ℝ ↦ B0' * ((v ^ (-((n : ℝ) - 1)) : ℝ) : ℂ)) atTop (𝓝 0)).congr' <|
      (eventually_gt_atTop (0 : ℝ)).mono fun v hv ↦ ?_
    dsimp only; have hd := (hasDerivAt_constTermCoeff n isZeroMu hB0 hv).deriv
    rw [hd, hhol, neg_zero, zero_mul, zero_add,
      show (v : ℂ) ^ (-((n : ℂ) - 1)) = ((v ^ (-((n : ℝ) - 1)) : ℝ) : ℂ) by
        rw [show (-((n : ℂ) - 1)) = ((-((n : ℝ) - 1) : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_cpow hv.le]]
    push_cast; ring

/-- Four-regime `v → ∞` asymptotic limit for the central derivative of Fourier coefficients. -/
theorem tendsto_eisensteinCoeffDeriv_sub_kappa_log
    {n : ℕ} (hn : 1 ≤ n) (m : ℝ) (isZeroMu : Bool) (B : ℂ → ℂ) (W : ℂ → ℝ → ℂ)
    {B' : ℂ} (hB : HasDerivAt B B' (((n : ℂ) - 1) / 2))
    (hW_diff : m ≠ 0 → ∀ᶠ v : ℝ in atTop,
      DifferentiableAt ℂ (fun s ↦ W s v) (((n : ℂ) - 1) / 2))
    (hW_pos : 0 < m →
      Tendsto (fun v : ℝ ↦ W (((n : ℂ) - 1) / 2) v) atTop (𝓝 1) ∧
      Tendsto (fun v : ℝ ↦ deriv (fun s ↦ W s v) (((n : ℂ) - 1) / 2)) atTop (𝓝 0))
    (hW_neg : m < 0 →
      B (((n : ℂ) - 1) / 2) = 0 ∧
      Tendsto (fun v : ℝ ↦ W (((n : ℂ) - 1) / 2) v) atTop (𝓝 0))
    (hhol0 : m = 0 →
      if n = 1 then B 0 = -(if isZeroMu then (1 : ℂ) else 0)
      else B (((n : ℂ) - 1) / 2) = 0) :
    Tendsto
      (fun v : ℝ ↦
        deriv (fun s ↦ if m = 0 then constTermCoeff n isZeroMu B s v else B s * W s v)
          (((n : ℂ) - 1) / 2) -
        (siegelWeilKappa n : ℂ) * (if m = 0 ∧ isZeroMu then (1 : ℂ) else 0) * (Real.log v : ℂ))
      atTop (𝓝 (if 0 < m then B' else if m = 0 ∧ n = 1 then B' else 0)) := by
  rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
  · have hm0 : m ≠ 0 := hm_neg.ne
    simp only [hm0, false_and, ↓reduceIte, not_lt.mpr hm_neg.le, mul_zero, zero_mul, sub_zero]
    obtain ⟨hB0, hW0⟩ := hW_neg hm_neg
    refine (by simpa using hW0.const_mul B' :
      Tendsto (fun v : ℝ ↦ B' * W (((n : ℂ) - 1) / 2) v) atTop (𝓝 0)).congr' <|
        (hW_diff hm0).mono fun v hv ↦ ?_
    dsimp only; have hmul : HasDerivAt (fun s ↦ B s * W s v)
        (B' * W (((n : ℂ) - 1) / 2) v +
          B (((n : ℂ) - 1) / 2) * deriv (fun s ↦ W s v) (((n : ℂ) - 1) / 2))
        (((n : ℂ) - 1) / 2) := hB.mul hv.hasDerivAt
    rw [hmul.deriv, hB0, zero_mul, add_zero]
  · simp only [↓reduceIte, lt_irrefl, true_and]
    exact tendsto_constTerm_sub_kappa_log hn isZeroMu hB (hhol0 rfl)
  · have hm0 : m ≠ 0 := hm_pos.ne'
    simp only [hm0, false_and, ↓reduceIte, hm_pos, mul_zero, zero_mul, sub_zero]
    obtain ⟨hW1, hW'0⟩ := hW_pos hm_pos
    exact (by simpa using (hW1.const_mul B').add (hW'0.const_mul (B (((n : ℂ) - 1) / 2))) :
      Tendsto (fun v : ℝ ↦ B' * W (((n : ℂ) - 1) / 2) v +
        B (((n : ℂ) - 1) / 2) * deriv (fun s ↦ W s v) (((n : ℂ) - 1) / 2)) atTop (𝓝 B')).congr' <|
      (hW_diff hm0).mono fun v hv ↦ (hB.mul hv.hasDerivAt).deriv.symm

/-! ### 4. Finite-Dimensional Dual-Functional Separation Theorem -/

section DualSeparation
private lemma rat_matrix_inj_real {d k : ℕ} (A : Fin d → Fin k → ℚ)
    (hQ : Function.Injective (fun (v : Fin d → ℚ) j ↦ ∑ i : Fin d, v i * A i j)) :
    Function.Injective (fun (x : Fin d → ℝ) j ↦ ∑ i : Fin d, x i * (A i j : ℝ)) := by
  let TQ : (Fin d → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
    { toFun := fun v j ↦ ∑ i : Fin d, v i * A i j
      map_add' := fun _ _ ↦ by ext _; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext _; simp [Finset.mul_sum, mul_assoc] }
  let TR : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x j ↦ ∑ i : Fin d, x i * (A i j : ℝ)
      map_add' := fun _ _ ↦ by ext _; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext _; simp [Finset.mul_sum, mul_assoc] }
  change Function.Injective TR; rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨LQ, hLQ⟩ := TQ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hQ)
  have hmat (i₀ i₁ : Fin d) :
      ∑ j : Fin k, (LQ (Pi.single j 1) i₀ : ℝ) * (A i₁ j : ℝ) = if i₀ = i₁ then 1 else 0 := by
    have hq : ∑ j : Fin k, LQ (Pi.single j 1) i₀ * A i₁ j = if i₀ = i₁ then 1 else 0 := by
      have h1 := congrFun (LinearMap.congr_fun hLQ (Pi.single i₁ (1 : ℚ))) i₀
      have hTQ_s : TQ (Pi.single i₁ (1 : ℚ)) = ∑ j : Fin k, A i₁ j • Pi.single j (1 : ℚ) := by
        ext j; simp [TQ, Pi.single_apply, Finset.sum_apply, mul_comm]
      rw [LinearMap.comp_apply, hTQ_s, map_sum, LinearMap.id_apply] at h1
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
      rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, h1]
    have hcast := congrArg (Rat.cast : ℚ → ℝ) hq
    push_cast at hcast; split_ifs at hcast ⊢ <;> simpa using hcast
  ext i₀
  have h0 : ∑ j : Fin k, (LQ (Pi.single j 1) i₀ : ℝ) * TR x j = 0 := by simp [hx]
  have hswap : ∑ j : Fin k, (LQ (Pi.single j 1) i₀ : ℝ) * TR x j = x i₀ := by
    simp only [TR, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]; rw [Finset.sum_comm]
    have hin (i₁ : Fin d) : ∑ j : Fin k, (LQ (Pi.single j 1) i₀ : ℝ) * (x i₁ * (A i₁ j : ℝ)) =
        x i₁ * if i₀ = i₁ then 1 else 0 := by
      rw [← hmat i₀ i₁, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hin]; simp
  exact hswap.symm.trans h0

/-- Finite-dimensional rational dual-functional separation: if `a m E` grows strictly faster than
`a m g` on an infinite index set `A` for all `g ∈ S`, then some finite `ℚ`-linear combination of
`{a m | m ∈ A}` vanishes on `S` and is nonzero on `E`. -/
theorem exists_dual_mem_annihilator_ne_zero
    {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (S : Submodule ℚ M) (a : ℕ → Module.Dual ℚ M) {A : Set ℕ} (hA : A.Infinite) (E : M)
    (hgrowth : ∃ C > 0, ∃ α β : ℝ, 0 ≤ β ∧ β < α ∧
      (∀ m ∈ A, 0 < m → C * (m : ℝ) ^ α ≤ |(a m E : ℝ)|) ∧
      (∀ g ∈ S, ∃ Cg > 0, ∀ m ∈ A, 0 < m → |(a m g : ℝ)| ≤ Cg * (m : ℝ) ^ β)) :
    ∃ (F : Finset ℕ) (c : ℕ → ℚ),
      (↑F : Set ℕ) ⊆ A ∧
      (∀ g ∈ S, (∑ m ∈ F, c m • a m) g = 0) ∧
      (∑ m ∈ F, c m • a m) E ≠ 0 := by
  classical
  obtain ⟨C, hC, α, β, hβ, hβα, hE_lb, hS_ub⟩ := hgrowth
  let pr : Module.Dual ℚ M →ₗ[ℚ] Module.Dual ℚ S :=
    { toFun := fun φ ↦ φ.comp S.subtype
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
  let W : Submodule ℚ (Module.Dual ℚ M) := Submodule.span ℚ (a '' A)
  let V : Submodule ℚ (Module.Dual ℚ S) := W.map pr
  let d := Module.finrank ℚ V; let b : Module.Basis (Fin d) ℚ V := Module.finBasis ℚ V
  choose e heW hpre using fun i : Fin d ↦ Submodule.mem_map.mp (b i).2
  let k := Module.finrank ℚ S; let sBasis : Module.Basis (Fin k) ℚ S := Module.finBasis ℚ S
  suffices hmem : ∃ φ ∈ W, pr φ = 0 ∧ φ E ≠ 0 by
    obtain ⟨φ, hφW, hφker, hφE⟩ := hmem
    obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp hφW
    choose idx hidxA hidx_eq using fun i : Fin n ↦ (g i).2
    let F : Finset ℕ := Finset.univ.image idx
    let c : ℕ → ℚ := fun m ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = m), f i
    have hFc : ∑ m ∈ F, c m • a m = φ := by
      rw [← hsum]
      exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_smul.trans <| Finset.sum_congr rfl fun i hi ↦
        by rw [← hidx_eq i, (Finset.mem_filter.mp hi).2]).trans <| Finset.sum_fiberwise_of_maps_to
        (fun i _ ↦ Finset.mem_image_of_mem idx (Finset.mem_univ i)) _
    refine ⟨F, c, fun m hm ↦ ?_, fun x hx ↦ ?_, by rwa [hFc]⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm); exact hidxA i
    · rw [hFc]; simpa [pr] using LinearMap.congr_fun hφker ⟨x, hx⟩
  by_contra hcontra; push Not at hcontra
  have haW : ∀ m ∈ A, a m ∈ W := fun m hm ↦ Submodule.subset_span ⟨m, hm, rfl⟩
  let r : ∀ m ∈ A, Fin d → ℚ := fun m hm ↦ b.repr ⟨pr (a m), Submodule.mem_map_of_mem (haW m hm)⟩
  have hpr_eq (m : ℕ) (hm : m ∈ A) : pr (a m) = ∑ i : Fin d, r m hm i • pr (e i) := by
    have h2 := congrArg Subtype.val (b.sum_repr ⟨pr (a m), Submodule.mem_map_of_mem (haW m hm)⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, ← hpre] at h2; exact h2.symm
  have haE_eq (m : ℕ) (hm : m ∈ A) : a m E = ∑ i : Fin d, r m hm i * e i E := by
    let φ : Module.Dual ℚ M := a m - ∑ i : Fin d, r m hm i • e i
    have h0 := hcontra φ (W.sub_mem (haW m hm) (W.sum_mem fun i _ ↦ W.smul_mem _ (heW i)))
      (by simp only [φ, map_sub, map_sum, map_smul, hpr_eq m hm, sub_self])
    simp only [φ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      sub_eq_zero] at h0; exact h0
  let T : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x j ↦ ∑ i : Fin d, x i * ((e i (sBasis j : M) : ℚ) : ℝ)
      map_add' := fun _ _ ↦ by ext _; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext _; simp [Finset.mul_sum, mul_assoc] }
  have hT_inj : Function.Injective T := rat_matrix_inj_real (fun i j ↦ e i (sBasis j : M)) <| by
    let TQ : (Fin d → ℚ) →ₗ[ℚ] (Fin k → ℚ) :=
      { toFun := fun v j ↦ ∑ i : Fin d, v i * e i (sBasis j : M)
        map_add' := fun _ _ ↦ by ext _; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by ext _; simp [Finset.mul_sum, mul_assoc] }
    change Function.Injective TQ; rw [injective_iff_map_eq_zero]; intro v hv
    refine funext (Fintype.linearIndependent_iff.mp b.linearIndependent v ?_)
    apply Subtype.ext; apply sBasis.ext; intro j
    simp only [Submodule.coe_sum, SetLike.val_smul, ← hpre, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, pr, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_zero, LinearMap.zero_apply]
    simpa [TQ] using congrFun hv j
  obtain ⟨c, -, hc⟩ := T.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hT_inj)
  set ε : ℝ := ((c : ℝ) + 1)⁻¹; have hε : 0 < ε := by positivity
  have hlower (x : Fin d → ℝ) : ε * ‖x‖ ≤ ‖T x‖ := by
    have hdist := hc.le_mul_dist x 0
    rw [dist_zero_right, map_zero, dist_zero_right] at hdist
    exact (inv_mul_le_iff₀ (by positivity)).mpr (by nlinarith [norm_nonneg (T x)])
  choose Cj hCj_pos hCj_bound using fun j : Fin k ↦ hS_ub (sBasis j : M) (sBasis j).2
  set Cs : ℝ := ∑ j : Fin k, Cj j
  have hCs_nonneg : 0 ≤ Cs := Finset.sum_nonneg fun j _ ↦ (hCj_pos j).le
  set Ce : ℝ := ∑ i : Fin d, |(e i E : ℝ)|
  have hCe_nonneg : 0 ≤ Ce := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hbound : ∀ m ∈ A, 0 < m → C * (m : ℝ) ^ α ≤ (Ce / ε) * Cs * (m : ℝ) ^ β := by
    intro m hm hm_pos; let rv : Fin d → ℝ := fun i ↦ (r m hm i : ℝ)
    have hE_ub : |(a m E : ℝ)| ≤ Ce * ‖rv‖ := by
      have hcast : (a m E : ℝ) = ∑ i : Fin d, rv i * (e i E : ℝ) := by
        have := congrArg (Rat.cast : ℚ → ℝ) (haE_eq m hm); push_cast at this; exact this
      rw [hcast]; calc _ ≤ ∑ i : Fin d, |rv i * (e i E : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |rv i| * |(e i E : ℝ)| := by simp_rw [abs_mul]
        _ ≤ ∑ i : Fin d, ‖rv‖ * |(e i E : ℝ)| := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (norm_le_pi_norm rv i) (abs_nonneg _)
        _ = Ce * ‖rv‖ := by rw [← Finset.mul_sum, mul_comm]
    have hTrv_ub : ‖T rv‖ ≤ Cs * (m : ℝ) ^ β := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCs_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) β))]
      intro j
      have hTrvj : T rv j = (a m (sBasis j : M) : ℝ) := by
        have hq : a m (sBasis j : M) = ∑ i : Fin d, r m hm i * e i (sBasis j : M) := by
          simpa [pr, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using
            LinearMap.congr_fun (hpr_eq m hm) (sBasis j)
        have hcast := congrArg (Rat.cast : ℚ → ℝ) hq
        push_cast at hcast; simpa [T, rv] using hcast.symm
      rw [hTrvj, Real.norm_eq_abs]
      exact (hCj_bound j m hm hm_pos).trans <| mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j' _ ↦ (hCj_pos j').le) (Finset.mem_univ j))
        (Real.rpow_nonneg (Nat.cast_nonneg m) β)
    have hrv_le : ‖rv‖ ≤ ‖T rv‖ / ε := (le_div_iff₀ hε).mpr (by linarith [hlower rv])
    calc C * (m : ℝ) ^ α ≤ |(a m E : ℝ)| := hE_lb m hm hm_pos
      _ ≤ Ce * ‖rv‖ := hE_ub
      _ ≤ Ce * (‖T rv‖ / ε) := mul_le_mul_of_nonneg_left hrv_le hCe_nonneg
      _ ≤ (Ce / ε) * (Cs * (m : ℝ) ^ β) := by
          rw [show Ce * (‖T rv‖ / ε) = (Ce / ε) * ‖T rv‖ by ring]
          exact mul_le_mul_of_nonneg_left hTrv_ub (div_nonneg hCe_nonneg hε.le)
      _ = (Ce / ε) * Cs * (m : ℝ) ^ β := by ring
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (sub_pos.mpr hβα)).eventually_gt_atTop ((Ce / ε) * Cs / C))
  obtain ⟨N, hN⟩ := exists_nat_gt (max M₀ 1); obtain ⟨m, hmA, hm_gt⟩ := hA.exists_gt N
  have hm_pos : 0 < m := by omega
  have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hgt := hM₀ (m : ℝ)
    (by have : (N : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hm_gt; linarith [le_max_left M₀ 1])
  have hmul : (Ce / ε) * Cs < C * (m : ℝ) ^ (α - β) := by linarith [(div_lt_iff₀ hC).mp hgt]
  have hcontra2 : (Ce / ε) * Cs * (m : ℝ) ^ β < C * (m : ℝ) ^ α := by
    calc (Ce / ε) * Cs * (m : ℝ) ^ β < C * (m : ℝ) ^ (α - β) * (m : ℝ) ^ β :=
          mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hm_real_pos β)
      _ = C * (m : ℝ) ^ α := by
          rw [mul_assoc, ← Real.rpow_add hm_real_pos, sub_add_cancel]
  linarith [hbound m hmA hm_pos]

/-- Finite-dimensional integral dual-functional separation: under the growth gap of
`exists_dual_mem_annihilator_ne_zero`, the separating combination can be chosen with integer
coefficients. -/
theorem exists_int_dual_mem_annihilator_ne_zero
    {M : Type*} [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    (S : Submodule ℚ M) (a : ℕ → Module.Dual ℚ M) {A : Set ℕ} (hA : A.Infinite) (E : M)
    (hgrowth : ∃ C > 0, ∃ α β : ℝ, 0 ≤ β ∧ β < α ∧
      (∀ m ∈ A, 0 < m → C * (m : ℝ) ^ α ≤ |(a m E : ℝ)|) ∧
      (∀ g ∈ S, ∃ Cg > 0, ∀ m ∈ A, 0 < m → |(a m g : ℝ)| ≤ Cg * (m : ℝ) ^ β)) :
    ∃ (F : Finset ℕ) (c : ℕ → ℤ),
      (↑F : Set ℕ) ⊆ A ∧
      (∀ g ∈ S, (∑ m ∈ F, (c m : ℚ) • a m) g = 0) ∧
      (∑ m ∈ F, (c m : ℚ) • a m) E ≠ 0 := by
  classical
  obtain ⟨F, c, hFA, hS0, hE0⟩ := exists_dual_mem_annihilator_ne_zero S a hA E hgrowth
  let D : ℕ := ∏ m ∈ F, (c m).den
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun m _ ↦ (c m).pos).ne'
  let cZ : ℕ → ℤ := fun m ↦ if m ∈ F then (c m).num * ((D / (c m).den : ℕ) : ℤ) else 0
  have hcZ (m : ℕ) (hm : m ∈ F) : (cZ m : ℚ) = (D : ℚ) * c m := by
    have hdvd : (c m).den ∣ D := Finset.dvd_prod_of_mem (fun k ↦ (c k).den) hm
    have hden0 : ((c m).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c m).pos.ne'
    simp only [cZ, hm, ↓reduceIte, Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden0]
    rw [← mul_div_assoc, mul_comm ((c m).num : ℚ), mul_div_assoc, Rat.num_div_den]
  have hsum_eq : ∑ m ∈ F, (cZ m : ℚ) • a m = (D : ℚ) • ∑ m ∈ F, c m • a m := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun m hm ↦ by rw [hcZ m hm, mul_smul]
  exact ⟨F, cZ, hFA, fun g hg ↦ by rw [hsum_eq, LinearMap.smul_apply, hS0 g hg, smul_zero],
    by rw [hsum_eq, LinearMap.smul_apply, smul_eq_mul]; exact mul_ne_zero hD_ne hE0⟩

end DualSeparation

/-! ### 5. Concrete Positive Witnesses -/

/-- Positive witness for `archStdSection_mul_gTau` at `γ = 1`, `τ = i`, `ℓ = 2`, `s = 1`. -/
theorem archStdSection_mul_gTau_witness : archStdSection 2 (1 * gTau UpperHalfPlane.I) 1 = 1 := by
  rw [archStdSection_mul_gTau, one_smul, denom_gTau_I, UpperHalfPlane.I_im, Real.sqrt_one]
  rw [show UpperHalfPlane.denom ((1 : SL(2, ℝ)) : GL (Fin 2) ℝ) UpperHalfPlane.I = 1 by
    change ((1 : SL(2, ℝ)) 1 0 : ℂ) * I + ((1 : SL(2, ℝ)) 1 1 : ℂ) = 1; simp]; simp

/-- Positive witness for `maassLowering_eisensteinSummand` at `ℓ = 4`, `s = 3/2`, `γ = 1`. -/
theorem maassLowering_eisensteinSummand_witness :
    maassLowering (eisensteinSummand 4 (3 / 2 : ℂ) 1) UpperHalfPlane.I = 0 := by
  rw [maassLowering_eisensteinSummand]; norm_num

/-- Positive witness for `exists_int_dual_mem_annihilator_ne_zero` on `M = ℚ × ℚ`. -/
theorem exists_int_dual_mem_annihilator_ne_zero_witness :
    let S : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
    let a : ℕ → Module.Dual ℚ (ℚ × ℚ) := fun m ↦
      LinearMap.fst ℚ ℚ ℚ + (m : ℚ) • LinearMap.snd ℚ ℚ ℚ
    ∃ (F : Finset ℕ) (c : ℕ → ℤ), (↑F : Set ℕ) ⊆ Set.Ici 1 ∧
      (∀ g ∈ S, (∑ m ∈ F, (c m : ℚ) • a m) g = 0) ∧
      (∑ m ∈ F, (c m : ℚ) • a m) (0, 1) ≠ 0 := by
  refine exists_int_dual_mem_annihilator_ne_zero (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ))
    (fun m ↦ LinearMap.fst ℚ ℚ ℚ + (m : ℚ) • LinearMap.snd ℚ ℚ ℚ) (Set.Ici_infinite 1) (0, 1) ?_
  refine ⟨1, zero_lt_one, 1, 0, le_rfl, zero_lt_one, fun m _ _ ↦ ?_, fun g hg ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply,
      smul_eq_mul, mul_one, zero_add, Rat.cast_natCast, Real.rpow_one, one_mul]
    exact le_abs_self (m : ℝ)
  · have hg2 : g.2 = 0 := hg
    refine ⟨|(g.1 : ℝ)| + 1, by positivity, fun m _ _ ↦ ?_⟩
    simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply,
      smul_eq_mul, hg2, mul_zero, add_zero, Real.rpow_zero, mul_one]; linarith

end UnitaryShimura
