module

public import PaperLib.GroupTheory.SpecificGroups.HypergeometricGroup
public import PaperLib.GroupTheory.ArithmeticHypergeometric.Defs
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TFAE
import TauCeti.Data.Int.Round
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# The Arithmetic–Thin Dichotomy in Rank-Two Symplectic Hypergeometric Groups

Sharp arithmetic–thin dichotomy for $\mathcal{H}_2\bigl((X - 1)^2, X^2 + (k - 2) X + 1\bigr) \le
\mathrm{GL}_2(\mathbb{Z})$ ($k \in \mathbb{Z}$) via $\Gamma_k = \langle U_1, L_k \rangle \le
\mathrm{SL}_2(\mathbb{Z})$: universal rank-two symplectic preservation over commutative rings,
rational coprimality ($k \ne 0$) and unimodular Hecke conjugacy ($P^{-1} C_2(f)^{-1} P = U_1$,
$P^{-1} h_1(f, g_k) P = L_k$, $\Gamma_{-k} = \Gamma_k$), congruence subgroup identifications
$\Gamma_{\pm 1} = \mathrm{SL}_2(\mathbb{Z})$, $\Gamma_{\pm 2} = \Gamma_0(2)$, and
$\Gamma_{\pm m} = \Gamma_1(m)$ ($m \in \{3, 4\}$), free-group ping-pong ($\lvert k \rvert \ge 4$),
strict angular cone-gap thinness ($\lvert k \rvert \ge 5$), and the four-way equivalence
`Matrix.heckeHypergeometricGroup_dichotomy_tfae` ($k \ne 0$) with witnesses at $k = 1, 5$.

## Main declarations

- `Matrix.hypergeometricGroup_le_formIsometrySubgroup_JFin_one`, `Matrix.heckeCuspPoly`,
  `Matrix.heckeParamPoly`, `Matrix.heckeHypergeometricGroup`,
  `Matrix.SpecialLinearGroup.heckeLowerGen`, `Matrix.SpecialLinearGroup.heckeParabolicSubgroup`,
  `Matrix.SpecialLinearGroup.heckeConjSL`, `Matrix.heckeHypergeometricMulEquiv`.
- `Matrix.SpecialLinearGroup.heckeParabolicSubgroup_one`,
  `Matrix.SpecialLinearGroup.heckeParabolicSubgroup_two`,
  `Matrix.SpecialLinearGroup.heckeParabolicSubgroup_three`,
  `Matrix.SpecialLinearGroup.heckeParabolicSubgroup_four`,
  `Matrix.SpecialLinearGroup.isCongruenceSubgroup_heckeParabolic_of_abs_le_four`.
- `Matrix.SpecialLinearGroup.injective_freeGroup_lift_hecke`,
  `Matrix.SpecialLinearGroup.freeGroupBoolMulEquivHeckeParabolicSubgroup`,
  `Matrix.SpecialLinearGroup.heckeConeA`, `Matrix.SpecialLinearGroup.heckeConeB`,
  `Matrix.SpecialLinearGroup.heckeConeGap`, `Matrix.SpecialLinearGroup.heckeGapMatrix`,
  `Matrix.SpecialLinearGroup.mulVec_mem_heckeConeA_union_heckeConeB`,
  `Matrix.SpecialLinearGroup.heckeGapMatrix_pow_mulVec_mem_heckeConeGap`,
  `Matrix.SpecialLinearGroup.not_finiteIndex_heckeParabolicSubgroup`.
- `Matrix.heckeHypergeometricGroup_dichotomy_tfae`,
  `Matrix.isFormArithmetic_heckeHypergeometricGroup_iff_abs_le_four`,
  `Matrix.isArithmeticSubgroup_heckeHypergeometricGroup_iff_abs_le_four`,
  `Matrix.isCongruenceSubgroup_heckeParabolicSubgroup_iff_abs_le_four`.
-/

@[expose] public section


open PaperLib PaperLib.Matrix
open Polynomial Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups Pointwise

namespace Matrix

/-! ### Universal rank-two symplectic preservation -/

section RankTwoSymplectic
variable {R : Type*} [CommRing R]

/-- Over any commutative ring $R$, $X^2 + C(a) X + 1 \in R[X]$ has unit constant term ($1$). -/
theorem isUnit_coeff_zero_X_sq_add_C_mul_X_add_one (a : R) :
    IsUnit ((X ^ 2 + C a * X + 1 : R[X]).coeff 0) := by
  simp only [coeff_add, coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, coeff_C_mul, coeff_X_zero,
    mul_zero, zero_add, AddMonoidAlgebra.coeff_one_zero]; exact isUnit_one

/-- Over any commutative ring $R$, `companionGL 1 (X ^ 2 + C a * X + 1)` preserves $J_2$. -/
theorem companionGL_mem_formIsometrySubgroup_JFin_one (a : R) :
    companionGL 1 (X ^ 2 + C a * X + 1 : R[X])
      (isUnit_coeff_zero_X_sq_add_C_mul_X_add_one a) ∈
      GeneralLinearGroup.formIsometrySubgroup (TauCeti.JFin 1 R) := by
  rw [GeneralLinearGroup.formIsometrySubgroup_JFin_one_eq_range_toGL,
    SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, Units.ext_iff,
    GeneralLinearGroup.val_det_apply, Units.val_one, coe_companionGL, det_companion]; simp

/-- Universal rank-two symplectic preservation $\mathcal{H}_2(X^2 + a X + 1, X^2 + b X + 1) \le
\mathrm{Aut}_R(J_2)$. -/
theorem hypergeometricGroup_le_formIsometrySubgroup_JFin_one (a b : R) :
    hypergeometricGroup 1 (X ^ 2 + C a * X + 1 : R[X]) (X ^ 2 + C b * X + 1 : R[X])
      (isUnit_coeff_zero_X_sq_add_C_mul_X_add_one a)
      (isUnit_coeff_zero_X_sq_add_C_mul_X_add_one b) ≤
      GeneralLinearGroup.formIsometrySubgroup (TauCeti.JFin 1 R) := by
  rw [hypergeometricGroup_def, Subgroup.closure_le, Set.pair_subset_iff]
  exact ⟨companionGL_mem_formIsometrySubgroup_JFin_one a,
    companionGL_mem_formIsometrySubgroup_JFin_one b⟩

/-- Over any commutative ring $R$, $\mathcal{H}_2(X^2 + a X + 1, X^2 + b X + 1) \le
\mathrm{SL}_2(R)$. -/
theorem hypergeometricGroup_le_range_toGL (a b : R) :
    hypergeometricGroup 1 (X ^ 2 + C a * X + 1 : R[X]) (X ^ 2 + C b * X + 1 : R[X])
      (isUnit_coeff_zero_X_sq_add_C_mul_X_add_one a)
      (isUnit_coeff_zero_X_sq_add_C_mul_X_add_one b) ≤
      (SpecialLinearGroup.toGL (n := Fin 2) (R := R)).range :=
  GeneralLinearGroup.formIsometrySubgroup_JFin_one_eq_range_toGL (R := R) ▸
    hypergeometricGroup_le_formIsometrySubgroup_JFin_one a b
end RankTwoSymplectic
/-! ### Parabolic Hecke subgroups and unimodular conjugacy -/

namespace SpecialLinearGroup
/-- The lower parabolic generator $L_k = \begin{psmallmatrix} 1 & 0 \\ k & 1 \end{psmallmatrix}$ in
`SL(2, ℤ)`. -/
def heckeLowerGen (k : ℤ) : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, 0], ![k, 1]], by simp [Matrix.det_fin_two]⟩

/-- Explicit matrix coercion of `heckeLowerGen k` to `Matrix (Fin 2) (Fin 2) ℤ`. -/
@[simp, grind =] lemma coe_heckeLowerGen (k : ℤ) :
    (heckeLowerGen k : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 0], ![k, 1]] := rfl

/-- At parameter `0`, the lower parabolic generator `heckeLowerGen 0` is the identity in
`SL(2, ℤ)`. -/
@[simp] lemma heckeLowerGen_zero : heckeLowerGen 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplicativity of the lower parabolic one-parameter family:
`heckeLowerGen k * heckeLowerGen l = heckeLowerGen (k + l)`. -/
@[simp] lemma heckeLowerGen_mul (k l : ℤ) :
    heckeLowerGen k * heckeLowerGen l = heckeLowerGen (k + l) := by
  ext i j; rw [coe_mul, coe_heckeLowerGen, coe_heckeLowerGen, coe_heckeLowerGen,
    Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- The inverse of `heckeLowerGen k` in `SL(2, ℤ)` is `heckeLowerGen (-k)`. -/
@[simp] lemma heckeLowerGen_inv (k : ℤ) : (heckeLowerGen k)⁻¹ = heckeLowerGen (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [heckeLowerGen_mul, add_neg_cancel, heckeLowerGen_zero])

/-- Natural-number power formula: `heckeLowerGen k ^ n = heckeLowerGen (n * k)`. -/
@[simp] lemma heckeLowerGen_pow (k : ℤ) (n : ℕ) : heckeLowerGen k ^ n = heckeLowerGen (n * k) := by
  induction n with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, heckeLowerGen_mul]; congr 1; push_cast; ring

/-- Integer power formula: `heckeLowerGen k ^ n = heckeLowerGen (n * k)`. -/
@[simp] lemma heckeLowerGen_zpow (k n : ℤ) : heckeLowerGen k ^ n = heckeLowerGen (n * k) := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [zpow_negSucc, Int.negSucc_eq, heckeLowerGen_pow, heckeLowerGen_inv]
    congr 1; push_cast; ring

/-- Explicit matrix coercion of the integer power `heckeLowerGen k ^ n` in `SL(2, ℤ)`. -/
lemma coe_heckeLowerGen_zpow (k n : ℤ) :
    ((heckeLowerGen k ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, 0], ![n * k, 1]] := by rw [heckeLowerGen_zpow, coe_heckeLowerGen]

/-- The parabolic Hecke subgroup $\Gamma_k = \langle U_1, L_k \rangle \le \mathrm{SL}_2(\mathbb{Z})$
generated by `ModularGroup.T` and `heckeLowerGen k`. -/
def heckeParabolicSubgroup (k : ℤ) : Subgroup SL(2, ℤ) :=
  Subgroup.closure {ModularGroup.T, heckeLowerGen k}

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.heckeParabolicSubgroup`. -/
lemma heckeParabolicSubgroup_def (k : ℤ) :
    heckeParabolicSubgroup k = Subgroup.closure {ModularGroup.T, heckeLowerGen k} := rfl

/-- `ModularGroup.T` belongs to `heckeParabolicSubgroup k`. -/
theorem T_mem_heckeParabolicSubgroup (k : ℤ) : ModularGroup.T ∈ heckeParabolicSubgroup k :=
  Subgroup.subset_closure (Set.mem_insert _ _)

/-- `heckeLowerGen k` belongs to `heckeParabolicSubgroup k`. -/
theorem heckeLowerGen_mem_heckeParabolicSubgroup (k : ℤ) :
    heckeLowerGen k ∈ heckeParabolicSubgroup k :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Sign symmetry $\Gamma_{-k} = \Gamma_k$ for the parabolic Hecke subgroups in `SL(2, ℤ)`. -/
@[simp] theorem heckeParabolicSubgroup_neg (k : ℤ) :
    heckeParabolicSubgroup (-k) = heckeParabolicSubgroup k := by
  have haux : ∀ m : ℤ, heckeParabolicSubgroup (-m) ≤ heckeParabolicSubgroup m := fun m ↦ by
    rw [heckeParabolicSubgroup_def, Subgroup.closure_le, Set.pair_subset_iff]
    exact ⟨T_mem_heckeParabolicSubgroup m,
      heckeLowerGen_inv m ▸ inv_mem (heckeLowerGen_mem_heckeParabolicSubgroup m)⟩
  exact le_antisymm (haux k) (by simpa using haux (-k))

/-- The unimodular conjugator $P = \begin{psmallmatrix} 1 & 1 \\ -1 & 0 \end{psmallmatrix}$ in
`SL(2, ℤ)`. -/
def heckeConjSL : SL(2, ℤ) := ⟨Matrix.of ![![1, 1], ![-1, 0]], by simp [Matrix.det_fin_two]⟩

/-- Explicit matrix coercion of `heckeConjSL` to `Matrix (Fin 2) (Fin 2) ℤ`. -/
@[simp, grind =] lemma coe_heckeConjSL :
    (heckeConjSL : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![-1, 0]] := rfl

/-- Explicit matrix coercion of `heckeConjSL⁻¹` in `SL(2, ℤ)`. -/
lemma coe_heckeConjSL_inv :
    ((heckeConjSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, -1], ![1, 1]] := by
  rw [coe_inv, coe_heckeConjSL, adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
end SpecialLinearGroup

/-- The maximally unipotent cusp polynomial $f(X) = (X - 1)^2 \in \mathbb{Z}[X]$. -/
noncomputable def heckeCuspPoly : ℤ[X] := (X - 1) ^ 2

/-- Definitional unfolding of `Matrix.heckeCuspPoly`. -/
lemma heckeCuspPoly_def : heckeCuspPoly = (X - 1 : ℤ[X]) ^ 2 := rfl

/-- Expanded quadratic form $f(X) = X^2 + C(-2) X + 1$ of `Matrix.heckeCuspPoly`. -/
theorem heckeCuspPoly_eq : heckeCuspPoly = X ^ 2 + C (-2 : ℤ) * X + 1 := by
  rw [heckeCuspPoly_def, map_neg, map_ofNat]; ring

/-- The constant coefficient of `Matrix.heckeCuspPoly` equals `1`. -/
@[simp, grind =] lemma heckeCuspPoly_coeff_zero : heckeCuspPoly.coeff 0 = 1 := by
  rw [heckeCuspPoly_eq]; simp [coeff_X_pow]

/-- The degree-`1` coefficient of `Matrix.heckeCuspPoly` equals `-2`. -/
@[simp, grind =] lemma heckeCuspPoly_coeff_one : heckeCuspPoly.coeff 1 = -2 := by
  rw [heckeCuspPoly_eq]; simp [coeff_X_pow, coeff_one]

/-- The constant coefficient of `Matrix.heckeCuspPoly` is a unit in `ℤ`. -/
theorem isUnit_heckeCuspPoly_coeff_zero : IsUnit (heckeCuspPoly.coeff 0) :=
  heckeCuspPoly_coeff_zero ▸ isUnit_one

/-- The one-parameter quadratic family $g_k(X) = X^2 + (k - 2) X + 1 \in \mathbb{Z}[X]$. -/
noncomputable def heckeParamPoly (k : ℤ) : ℤ[X] := X ^ 2 + C (k - 2) * X + 1

/-- Definitional unfolding of `Matrix.heckeParamPoly`. -/
lemma heckeParamPoly_def (k : ℤ) : heckeParamPoly k = X ^ 2 + C (k - 2) * X + 1 := rfl

/-- The constant coefficient of `Matrix.heckeParamPoly k` equals `1`. -/
@[simp, grind =] lemma heckeParamPoly_coeff_zero (k : ℤ) : (heckeParamPoly k).coeff 0 = 1 := by
  rw [heckeParamPoly_def]; simp [coeff_X_pow]

/-- The degree-`1` coefficient of `Matrix.heckeParamPoly k` equals `k - 2`. -/
@[simp, grind =] lemma heckeParamPoly_coeff_one (k : ℤ) : (heckeParamPoly k).coeff 1 = k - 2 := by
  rw [heckeParamPoly_def]; simp [coeff_X_pow, coeff_one]

/-- The constant coefficient of `Matrix.heckeParamPoly k` is a unit in `ℤ`. -/
theorem isUnit_heckeParamPoly_coeff_zero (k : ℤ) : IsUnit ((heckeParamPoly k).coeff 0) :=
  heckeParamPoly_coeff_zero k ▸ isUnit_one

/-- The rank-two symplectic hypergeometric monodromy subgroup
$\mathcal{H}_2\bigl((X - 1)^2, X^2 + (k - 2) X + 1\bigr) \le \mathrm{GL}_2(\mathbb{Z})$. -/
noncomputable def heckeHypergeometricGroup (k : ℤ) : Subgroup (GL (Fin 2) ℤ) :=
  hypergeometricGroup 1 heckeCuspPoly (heckeParamPoly k)
    isUnit_heckeCuspPoly_coeff_zero (isUnit_heckeParamPoly_coeff_zero k)

/-- Definitional unfolding of `Matrix.heckeHypergeometricGroup`. -/
lemma heckeHypergeometricGroup_def (k : ℤ) :
    heckeHypergeometricGroup k = hypergeometricGroup 1 heckeCuspPoly (heckeParamPoly k)
      isUnit_heckeCuspPoly_coeff_zero (isUnit_heckeParamPoly_coeff_zero k) := rfl

/-- `heckeHypergeometricGroup k` preserves the standard symplectic form `TauCeti.JFin 1 ℤ`. -/
theorem heckeHypergeometricGroup_le_formIsometrySubgroup_JFin_one (k : ℤ) :
    heckeHypergeometricGroup k ≤ GeneralLinearGroup.formIsometrySubgroup (TauCeti.JFin 1 ℤ) := by
  rw [heckeHypergeometricGroup_def, hypergeometricGroup_def, Subgroup.closure_le,
    Set.pair_subset_iff]
  refine ⟨?_, ?_⟩ <;>
    rw [SetLike.mem_coe, GeneralLinearGroup.formIsometrySubgroup_JFin_one_eq_range_toGL (R := ℤ),
      SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, Units.ext_iff,
      GeneralLinearGroup.val_det_apply, Units.val_one, coe_companionGL, det_companion] <;> simp

/-- Over $\mathbb{Q}[X]$, `(heckeCuspPoly, heckeParamPoly k)` is coprime iff $k \ne 0$. -/
@[simp] theorem isCoprime_heckeCuspPoly_heckeParamPoly_iff (k : ℤ) :
    IsCoprime (heckeCuspPoly.map (Int.castRingHom ℚ))
      ((heckeParamPoly k).map (Int.castRingHom ℚ)) ↔ k ≠ 0 := by
  have hf : heckeCuspPoly.map (Int.castRingHom ℚ) = X ^ 2 - 2 * X + 1 := by
    rw [heckeCuspPoly_eq]; simp [Polynomial.map_add, Polynomial.map_mul, sub_eq_add_neg]
  have hg : (heckeParamPoly k).map (Int.castRingHom ℚ) = X ^ 2 + (C (k : ℚ) - 2) * X + 1 := by
    rw [heckeParamPoly_def]; simp [Polynomial.map_add, Polynomial.map_mul]
  rw [hf, hg]; refine ⟨?_, fun hk ↦ ?_⟩
  · rintro h rfl
    have heq : X ^ 2 + (C ((0 : ℤ) : ℚ) - 2) * X + 1 = (X ^ 2 - 2 * X + 1 : ℚ[X]) := by simp; ring
    have hdeg : (X ^ 2 - 2 * X + 1 : ℚ[X]).degree = 2 := by
      rw [show (X ^ 2 - 2 * X + 1 : ℚ[X]) = (X - C 1) ^ 2 by simp; ring, degree_pow, degree_X_sub_C]
      norm_num
    exact absurd (degree_eq_zero_of_isUnit (isCoprime_self.mp (heq ▸ h))) (by rw [hdeg]; decide)
  · refine ⟨1 + C (k : ℚ)⁻¹ * (X - 2), -(C (k : ℚ)⁻¹ * (X - 2)), ?_⟩
    have hinv : C (k : ℚ)⁻¹ * C (k : ℚ) = (1 : ℚ[X]) := by
      rw [← C_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hk), C_1]
    linear_combination -(X ^ 2 - 2 * X) * hinv

/-- The unimodular conjugator $P = \begin{psmallmatrix} 1 & 1 \\ -1 & 0 \end{psmallmatrix}$ viewed
in `GL (Fin 2) ℤ` via `SpecialLinearGroup.toGL`. -/
def GeneralLinearGroup.heckeConjGL : GL (Fin 2) ℤ :=
  SpecialLinearGroup.toGL SpecialLinearGroup.heckeConjSL

/-- Definitional unfolding of `Matrix.GeneralLinearGroup.heckeConjGL`. -/
lemma GeneralLinearGroup.heckeConjGL_def :
    GeneralLinearGroup.heckeConjGL = SpecialLinearGroup.toGL SpecialLinearGroup.heckeConjSL := rfl

/-- Explicit matrix coercion of `Matrix.GeneralLinearGroup.heckeConjGL`. -/
@[simp, grind =] lemma GeneralLinearGroup.coe_heckeConjGL :
    (GeneralLinearGroup.heckeConjGL : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, 1], ![-1, 0]] := rfl

/-- Explicit matrix coercion of `GeneralLinearGroup.heckeConjGL⁻¹` in `GL (Fin 2) ℤ`. -/
lemma GeneralLinearGroup.coe_heckeConjGL_inv :
    ((GeneralLinearGroup.heckeConjGL⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![0, -1], ![1, 1]] := by
  rw [GeneralLinearGroup.heckeConjGL_def, ← map_inv, SpecialLinearGroup.coe_GL_coe_matrix,
    SpecialLinearGroup.coe_heckeConjSL_inv]

private lemma companionInv_heckeCuspPoly_eq :
    companionInv 1 heckeCuspPoly isUnit_heckeCuspPoly_coeff_zero.unit =
      Matrix.of ![![2, 1], ![-1, 0]] := by
  have hunit : isUnit_heckeCuspPoly_coeff_zero.unit = 1 :=
    Units.ext (isUnit_heckeCuspPoly_coeff_zero.unit_spec.trans heckeCuspPoly_coeff_zero)
  ext i j; rw [companionInv_apply, hunit]; fin_cases i <;> fin_cases j <;> simp

/-- Exact generator conjugation $P^{-1} C_2(f)^{-1} P = U_1$ (`ModularGroup.T`). -/
theorem heckeConjGL_inv_mul_companionGL_heckeCuspPoly_inv_mul :
    GeneralLinearGroup.heckeConjGL⁻¹ *
        (companionGL 1 heckeCuspPoly isUnit_heckeCuspPoly_coeff_zero)⁻¹ *
        GeneralLinearGroup.heckeConjGL = SpecialLinearGroup.toGL ModularGroup.T := by
  ext i j; rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_heckeConjGL_inv,
    GeneralLinearGroup.coe_heckeConjGL, coe_companionGL_inv, companionInv_heckeCuspPoly_eq,
    SpecialLinearGroup.coe_GL_coe_matrix, ModularGroup.coe_T]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- Exact generator conjugation $P^{-1} h_1(f, g_k) P = L_k$ (`heckeLowerGen k`). -/
theorem heckeConjGL_inv_mul_leveltOne_hecke_mul (k : ℤ) :
    GeneralLinearGroup.heckeConjGL⁻¹ *
        leveltOne 1 heckeCuspPoly (heckeParamPoly k)
          isUnit_heckeCuspPoly_coeff_zero (isUnit_heckeParamPoly_coeff_zero k) *
        GeneralLinearGroup.heckeConjGL =
      SpecialLinearGroup.toGL (SpecialLinearGroup.heckeLowerGen k) := by
  have hg : companion 2 (heckeParamPoly k) = Matrix.of ![![0, -1], ![1, 2 - k]] := by
    ext i j; rw [companion_apply]; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg, add_comm]
  ext i j; rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_heckeConjGL_inv,
    GeneralLinearGroup.coe_heckeConjGL, coe_leveltOne, companionInv_heckeCuspPoly_eq, hg,
    SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.coe_heckeLowerGen]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp

/-- Conjugation by `heckeConjGL⁻¹` maps `heckeHypergeometricGroup k` onto `(heckeParabolicSubgroup
k).map toGL`. -/
theorem map_conj_heckeConjGL_inv_heckeHypergeometricGroup (k : ℤ) :
    (heckeHypergeometricGroup k).map
        (MulAut.conj GeneralLinearGroup.heckeConjGL⁻¹).toMonoidHom =
      (SpecialLinearGroup.heckeParabolicSubgroup k).map SpecialLinearGroup.toGL := by
  have hgen : heckeHypergeometricGroup k = Subgroup.closure
      {(companionGL 1 heckeCuspPoly isUnit_heckeCuspPoly_coeff_zero)⁻¹,
        leveltOne 1 heckeCuspPoly (heckeParamPoly k)
          isUnit_heckeCuspPoly_coeff_zero (isUnit_heckeParamPoly_coeff_zero k)} := by
    rw [heckeHypergeometricGroup_def, ← closure_leveltInfty_leveltOne_eq_hypergeometricGroup,
      leveltInfty_def]; refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le, Set.pair_subset_iff]
    · exact ⟨inv_inv (companionGL 1 heckeCuspPoly isUnit_heckeCuspPoly_coeff_zero) ▸
        inv_mem (Subgroup.subset_closure (Set.mem_insert _ _)),
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    · exact ⟨inv_mem (Subgroup.subset_closure (Set.mem_insert _ _)),
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  rw [hgen, SpecialLinearGroup.heckeParabolicSubgroup_def, MonoidHom.map_closure,
    MonoidHom.map_closure]; congr 1; rw [Set.image_pair, Set.image_pair, MulEquiv.coe_toMonoidHom]
  have h1 : (MulAut.conj GeneralLinearGroup.heckeConjGL⁻¹)
      (companionGL 1 heckeCuspPoly isUnit_heckeCuspPoly_coeff_zero)⁻¹ =
      SpecialLinearGroup.toGL ModularGroup.T := by
    simpa [MulAut.conj_apply] using heckeConjGL_inv_mul_companionGL_heckeCuspPoly_inv_mul
  have h2 : (MulAut.conj GeneralLinearGroup.heckeConjGL⁻¹)
      (leveltOne 1 heckeCuspPoly (heckeParamPoly k)
        isUnit_heckeCuspPoly_coeff_zero (isUnit_heckeParamPoly_coeff_zero k)) =
      SpecialLinearGroup.toGL (SpecialLinearGroup.heckeLowerGen k) := by
    simpa [MulAut.conj_apply] using heckeConjGL_inv_mul_leveltOne_hecke_mul k
  rw [h1, h2]

/-- Group isomorphism $\mathcal{H}_2(f, g_k) \simeq^* \Gamma_k$ via $M \mapsto P^{-1} M P$. -/
noncomputable def heckeHypergeometricMulEquiv (k : ℤ) :
    heckeHypergeometricGroup k ≃* SpecialLinearGroup.heckeParabolicSubgroup k :=
  ((heckeHypergeometricGroup k).equivMapOfInjective
      (MulAut.conj GeneralLinearGroup.heckeConjGL⁻¹).toMonoidHom
      (MulAut.conj GeneralLinearGroup.heckeConjGL⁻¹).injective).trans
    ((MulEquiv.subgroupCongr (map_conj_heckeConjGL_inv_heckeHypergeometricGroup k)).trans
      ((SpecialLinearGroup.heckeParabolicSubgroup k).equivMapOfInjective
        SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective).symm)

/-- Forward `GL (Fin 2) ℤ` formula for `Matrix.heckeHypergeometricMulEquiv k`: it acts by
conjugation `g ↦ heckeConjGL⁻¹ * g * heckeConjGL`. -/
@[simp] theorem toGL_heckeHypergeometricMulEquiv_apply (k : ℤ) (g : heckeHypergeometricGroup k) :
    SpecialLinearGroup.toGL ((heckeHypergeometricMulEquiv k g : SL(2, ℤ))) =
      GeneralLinearGroup.heckeConjGL⁻¹ * (g : GL (Fin 2) ℤ) * GeneralLinearGroup.heckeConjGL := by
  let eSL := (SpecialLinearGroup.heckeParabolicSubgroup k).equivMapOfInjective
    SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective
  let y : (SpecialLinearGroup.heckeParabolicSubgroup k).map SpecialLinearGroup.toGL :=
    (MulEquiv.subgroupCongr (map_conj_heckeConjGL_inv_heckeHypergeometricGroup k))
      (((heckeHypergeometricGroup k).equivMapOfInjective _
        (MulAut.conj GeneralLinearGroup.heckeConjGL⁻¹).injective) g)
  exact congrArg Subtype.val (eSL.apply_symm_apply y)

/-- Inverse `GL (Fin 2) ℤ` formula for `(Matrix.heckeHypergeometricMulEquiv k).symm`: it acts by
conjugation `γ ↦ heckeConjGL * toGL γ * heckeConjGL⁻¹`. -/
@[simp] theorem coe_heckeHypergeometricMulEquiv_symm_apply (k : ℤ)
    (γ : SpecialLinearGroup.heckeParabolicSubgroup k) :
    ((heckeHypergeometricMulEquiv k).symm γ : GL (Fin 2) ℤ) =
      GeneralLinearGroup.heckeConjGL * SpecialLinearGroup.toGL (γ : SL(2, ℤ)) *
        GeneralLinearGroup.heckeConjGL⁻¹ := by
  have h := toGL_heckeHypergeometricMulEquiv_apply k ((heckeHypergeometricMulEquiv k).symm γ)
  rw [MulEquiv.apply_symm_apply] at h
  calc ((heckeHypergeometricMulEquiv k).symm γ : GL (Fin 2) ℤ)
      = GeneralLinearGroup.heckeConjGL * (GeneralLinearGroup.heckeConjGL⁻¹ *
          ((heckeHypergeometricMulEquiv k).symm γ : GL (Fin 2) ℤ) *
          GeneralLinearGroup.heckeConjGL) * GeneralLinearGroup.heckeConjGL⁻¹ := by group
    _ = GeneralLinearGroup.heckeConjGL * SpecialLinearGroup.toGL (γ : SL(2, ℤ)) *
          GeneralLinearGroup.heckeConjGL⁻¹ := by rw [← h]
end Matrix
namespace Matrix.SpecialLinearGroup
/-! ### Congruence subgroup identifications for $1 \le \lvert k \rvert \le 4$ -/

private lemma T_zpow_mul_zero_zero (t : ℤ) (M : SL(2, ℤ)) :
    (ModularGroup.T ^ t * M) 0 0 = M 0 0 + t * M 1 0 := by
  simp [coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

private lemma heckeLowerGen_zpow_mul_zero_zero (k t : ℤ) (M : SL(2, ℤ)) :
    (heckeLowerGen k ^ t * M) 0 0 = M 0 0 := by
  simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma heckeLowerGen_zpow_mul_one_zero (k t : ℤ) (M : SL(2, ℤ)) :
    (heckeLowerGen k ^ t * M) 1 0 = M 1 0 + t * (k * M 0 0) := by
  simp [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma two_mul_abs_ne_of_isCoprime {p r : ℤ} (hcop : IsCoprime p r)
    (hnot2 : ¬ (r = 2 ∨ r = -2)) : 2 * |p| ≠ |r| := by
  intro heq
  have hp1 : |p| = 1 := by
    have hu : IsUnit |p| := hcop.isUnit_of_dvd' (abs_dvd_self p)
      ((dvd_abs |p| r).mp (heq ▸ dvd_mul_left |p| 2))
    rcases Int.isUnit_iff.mp hu with h1 | hn1
    · exact h1
    · exfalso; linarith [abs_nonneg p]
  rw [hp1, mul_one] at heq; rcases le_or_gt 0 r with hrp | hrn
  · rw [abs_of_nonneg hrp] at heq; exact hnot2 (Or.inl heq.symm)
  · rw [abs_of_neg hrn] at heq; exact hnot2 (Or.inr (by omega))

/-- At $k = 1$, $\Gamma_1 = \langle U_1, L_1 \rangle$ is $\mathrm{SL}_2(\mathbb{Z})$. -/
@[simp] theorem heckeParabolicSubgroup_one : heckeParabolicSubgroup 1 = ⊤ := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le, Set.pair_subset_iff]
  have hT := T_mem_heckeParabolicSubgroup 1; have hL := heckeLowerGen_mem_heckeParabolicSubgroup 1
  have hS : ModularGroup.S = (ModularGroup.T * (heckeLowerGen 1)⁻¹ * ModularGroup.T)⁻¹ := by
    ext i j; rw [coe_inv, coe_mul, coe_mul, heckeLowerGen_inv, ModularGroup.coe_S,
      ModularGroup.coe_T, coe_heckeLowerGen, adjugate_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
  exact ⟨hS ▸ inv_mem (mul_mem (mul_mem hT (inv_mem hL)) hT), hT⟩

/-- At $k = -1$, $\Gamma_{-1} = \langle U_1, L_{-1} \rangle$ is $\mathrm{SL}_2(\mathbb{Z})$. -/
theorem heckeParabolicSubgroup_neg_one : heckeParabolicSubgroup (-1) = ⊤ :=
  (heckeParabolicSubgroup_neg 1).trans heckeParabolicSubgroup_one

/-- At $k = 2$, $\Gamma_2 = \langle U_1, L_2 \rangle$ coincides with $\Gamma_0(2)$. -/
theorem heckeParabolicSubgroup_two : heckeParabolicSubgroup 2 = Gamma0 2 := by
  have hT := T_mem_heckeParabolicSubgroup 2; have hL := heckeLowerGen_mem_heckeParabolicSubgroup 2
  have hL2_mem : ∀ t : ℤ, heckeLowerGen 2 ^ t ∈ Gamma0 2 := fun t ↦
    mem_Gamma0_iff_dvd.mpr (heckeLowerGen_zpow 2 t ▸ dvd_mul_left 2 t)
  have hT_mem : ∀ t : ℤ, ModularGroup.T ^ t ∈ Gamma0 2 := fun t ↦
    Gamma1_in_Gamma0 2 (T_zpow_mem_Gamma1 2 t)
  refine le_antisymm (by
    rw [heckeParabolicSubgroup_def, Subgroup.closure_le, Set.pair_subset_iff]
    exact ⟨zpow_one ModularGroup.T ▸ hT_mem 1, zpow_one (heckeLowerGen 2) ▸ hL2_mem 1⟩) ?_
  have hneg1 : (-1 : SL(2, ℤ)) ∈ heckeParabolicSubgroup 2 := by
    have heq : (-1 : SL(2, ℤ)) = (ModularGroup.T * (heckeLowerGen 2)⁻¹) ^ 2 := by
      ext i j; rw [sq, coe_mul, coe_mul, heckeLowerGen_inv, ModularGroup.coe_T, coe_heckeLowerGen]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
    exact heq ▸ pow_mem (mul_mem hT (inv_mem hL)) 2
  have hzero_c : ∀ {A : SL(2, ℤ)}, A 1 0 = 0 → A ∈ heckeParabolicSubgroup 2 := fun {A} hc ↦ by
    rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h1 | h2
    · exact h1 ▸ zpow_mem hT _
    · rw [h2, ← neg_one_mul]; exact mul_mem hneg1 (zpow_mem hT _)
  have hind : ∀ n : ℕ, ∀ M : SL(2, ℤ), M ∈ Gamma0 2 →
      (M 0 0).natAbs + (M 1 0).natAbs = n → M ∈ heckeParabolicSubgroup 2 := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro M hM hn
      have hp0 : M 0 0 ≠ 0 := by
        rintro hp0; obtain ⟨b, hb⟩ := mem_Gamma0_iff_dvd.mp hM
        have hdet := M.fin_two_mul_sub_mul_eq_one; rw [hp0, hb] at hdet
        have hdvd : (2 : ℤ) ∣ 1 := ⟨-(M 0 1 * b), by ring_nf at hdet ⊢; linarith⟩; omega
      rcases eq_or_ne (M 1 0) 0 with hr0 | hr0; · exact hzero_c hr0
      by_cases hcmp : |M 1 0| ≤ 2 * |M 0 0|
      · obtain ⟨c, ht⟩ := Int.exists_two_mul_abs_sub_mul_le (M 0 0) hr0
        rw [sub_eq_add_neg, ← neg_mul] at ht; set t := -c
        let M' := ModularGroup.T ^ t * M; have hM' : M' ∈ Gamma0 2 := mul_mem (hT_mem t) hM
        have hp' : M' 0 0 = M 0 0 + t * M 1 0 := T_zpow_mul_zero_zero t M
        have hr' : M' 1 0 = M 1 0 := by simp [M']
        rcases lt_or_eq_of_le ht with hlt | heq
        · have hlt_p : (M' 0 0).natAbs < (M 0 0).natAbs := by zify; rw [hp']; omega
          exact (inv_mul_cancel_left (ModularGroup.T ^ t) M) ▸
            mul_mem (inv_mem (zpow_mem hT t)) (ih _ (by rw [← hn, hr']; omega) M' hM' rfl)
        · have h2or : M' 1 0 = 2 ∨ M' 1 0 = -2 := by
            by_contra hnot2
            exact two_mul_abs_ne_of_isCoprime (isCoprime_col M' 0) hnot2 (by rwa [hp', hr'])
          have hp1_or : M' 0 0 = 1 ∨ M' 0 0 = -1 := by
            have habs2 : |M' 1 0| = 2 := by
              rcases h2or with h2 | hn2 <;> [rw [h2]; rw [hn2]] <;> rfl
            have h2p : 2 * |M' 0 0| = 2 := by rw [hp', heq, ← hr', habs2]
            exact (abs_eq (by norm_num)).mp (by linarith)
          obtain ⟨s, hs0⟩ : ∃ s : ℤ, M' 1 0 + s * (2 * M' 0 0) = 0 := by
            rcases hp1_or with hp1 | hpn1 <;> rcases h2or with hr2 | hrn2 <;>
              [exact ⟨-1, by omega⟩; exact ⟨1, by omega⟩; exact ⟨1, by omega⟩; exact ⟨-1, by omega⟩]
          have hM'_mem : M' ∈ heckeParabolicSubgroup 2 :=
            (inv_mul_cancel_left (heckeLowerGen 2 ^ s) M') ▸ mul_mem (inv_mem (zpow_mem hL s))
              (hzero_c ((heckeLowerGen_zpow_mul_one_zero 2 s M').trans hs0))
          exact (inv_mul_cancel_left (ModularGroup.T ^ t) M) ▸
            mul_mem (inv_mem (zpow_mem hT t)) hM'_mem
      · push Not at hcmp
        obtain ⟨c, ht⟩ := Int.exists_two_mul_abs_sub_mul_le (M 1 0) (mul_ne_zero two_ne_zero hp0)
        rw [sub_eq_add_neg, ← neg_mul] at ht; set t := -c
        let M' := heckeLowerGen 2 ^ t * M; have hM' : M' ∈ Gamma0 2 := mul_mem (hL2_mem t) hM
        have hp' : M' 0 0 = M 0 0 := heckeLowerGen_zpow_mul_zero_zero 2 t M
        have h2abs : |2 * M 0 0| = 2 * |M 0 0| := by rw [abs_mul]; rfl
        have hlt_r : (M' 1 0).natAbs < (M 1 0).natAbs := by
          zify; rw [heckeLowerGen_zpow_mul_one_zero 2 t M]; linarith
        exact (inv_mul_cancel_left (heckeLowerGen 2 ^ t) M) ▸
          mul_mem (inv_mem (zpow_mem hL t)) (ih _ (by rw [← hn, hp']; omega) M' hM' rfl)
  exact fun M hM ↦ hind _ M hM rfl

/-- At $k = -2$, $\Gamma_{-2} = \langle U_1, L_{-2} \rangle$ coincides with $\Gamma_0(2)$. -/
theorem heckeParabolicSubgroup_neg_two : heckeParabolicSubgroup (-2) = Gamma0 2 :=
  (heckeParabolicSubgroup_neg 2).trans heckeParabolicSubgroup_two

private lemma heckeParabolicSubgroup_three_or_four {m : ℕ} (hm : m = 3 ∨ m = 4) :
    heckeParabolicSubgroup m = Gamma1 m := by
  have hT := T_mem_heckeParabolicSubgroup m; have hL := heckeLowerGen_mem_heckeParabolicSubgroup m
  have hLm_mem : ∀ t : ℤ, heckeLowerGen m ^ t ∈ Gamma1 m := fun t ↦
    mem_Gamma1_iff_dvd_lowerRow.mpr (heckeLowerGen_zpow m t ▸ ⟨dvd_mul_left (m : ℤ) t, by simp⟩)
  have hT_mem : ∀ t : ℤ, ModularGroup.T ^ t ∈ Gamma1 m := T_zpow_mem_Gamma1 m
  refine le_antisymm (by
    rw [heckeParabolicSubgroup_def, Subgroup.closure_le, Set.pair_subset_iff]
    exact ⟨zpow_one ModularGroup.T ▸ hT_mem 1, zpow_one (heckeLowerGen m) ▸ hLm_mem 1⟩) ?_
  have hind : ∀ n : ℕ, ∀ M : SL(2, ℤ), M ∈ Gamma1 m →
      2 * (M 0 0).natAbs + (M 1 0).natAbs = n → M ∈ heckeParabolicSubgroup m := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro M hM hn
      have hr_dvd : (m : ℤ) ∣ M 1 0 := (mem_Gamma1_iff_dvd_lowerRow.mp hM).1
      have hp_dvd : (m : ℤ) ∣ M 0 0 - 1 := by
        have hsub : (1 : ZMod m) = (M 0 0 : ZMod m) := ((Gamma1_mem m M).mp hM).1.symm
        rwa [← Int.cast_one, ZMod.intCast_eq_intCast_iff_dvd_sub] at hsub
      have hp0 : M 0 0 ≠ 0 := fun hp0 ↦ by rw [hp0] at hp_dvd; rcases hm with rfl | rfl <;> omega
      rcases eq_or_ne (M 1 0) 0 with hr0 | hr0
      · rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hr0 with h1 | h2
        · exact h1 ▸ zpow_mem hT _
        · exfalso
          have hneg : (-1 : SL(2, ℤ)) ∈ Gamma1 m := by
            have := mul_mem hM (hT_mem (M 0 1)); nth_rw 1 [h2] at this
            simpa only [neg_mul, ← _root_.zpow_add, neg_add_cancel, _root_.zpow_zero] using this
          have := neg_one_mem_Gamma1_iff.mp hneg; rcases hm with rfl | rfl <;> omega
      · have hr_not2 : ¬ (M 1 0 = 2 ∨ M 1 0 = -2) := by
          rintro (hr2 | hrn2) <;> [rw [hr2] at hr_dvd; rw [hrn2] at hr_dvd] <;>
            (rcases hm with rfl | rfl <;> omega)
        by_cases hcmp : |M 1 0| < 2 * |M 0 0|
        · obtain ⟨c, ht⟩ := Int.exists_two_mul_abs_sub_mul_le (M 0 0) hr0
          rw [sub_eq_add_neg, ← neg_mul] at ht; set t := -c
          let M' := ModularGroup.T ^ t * M; have hM' : M' ∈ Gamma1 m := mul_mem (hT_mem t) hM
          have hp' : M' 0 0 = M 0 0 + t * M 1 0 := T_zpow_mul_zero_zero t M
          have hr' : M' 1 0 = M 1 0 := by simp [M']
          have hlt' : 2 * |M' 0 0| < |M 1 0| := lt_of_le_of_ne (hp' ▸ ht)
            (hr' ▸ two_mul_abs_ne_of_isCoprime (isCoprime_col M' 0) (hr' ▸ hr_not2))
          have hlt_p : (M' 0 0).natAbs < (M 0 0).natAbs := by zify; linarith
          exact (inv_mul_cancel_left (ModularGroup.T ^ t) M) ▸
            mul_mem (inv_mem (zpow_mem hT t)) (ih _ (by rw [← hn, hr']; omega) M' hM' rfl)
        · push Not at hcmp
          have hlt_r0 : 2 * |M 0 0| < |M 1 0| :=
            lt_of_le_of_ne hcmp (two_mul_abs_ne_of_isCoprime (isCoprime_col M 0) hr_not2)
          have hmp0 : (m : ℤ) * (M 0 0 : ℤ) ≠ 0 :=
            mul_ne_zero (by rcases hm with rfl | rfl <;> decide) hp0
          obtain ⟨c, ht⟩ := Int.exists_two_mul_abs_sub_mul_le (M 1 0) hmp0
          rw [sub_eq_add_neg, ← neg_mul] at ht; set t := -c
          let M' := heckeLowerGen m ^ t * M; have hM' : M' ∈ Gamma1 m := mul_mem (hLm_mem t) hM
          have hp' : M' 0 0 = M 0 0 := heckeLowerGen_zpow_mul_zero_zero m t M
          have h2le : 2 * |M' 1 0| ≤ (m : ℤ) * |M 0 0| :=
            (congrArg (2 * |·|) (heckeLowerGen_zpow_mul_one_zero m t M)).trans_le
              (ht.trans_eq (by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]))
          have hlt_r : (M' 1 0).natAbs < (M 1 0).natAbs := by
            zify; rcases hm with rfl | rfl
            · push_cast at h2le; linarith [abs_pos.mpr hp0]
            · push_cast at h2le
              rcases lt_or_eq_of_le (by linarith : |M' 1 0| ≤ 2 * |M 0 0|) with hlt2 | heq2
              · linarith
              · exfalso; obtain ⟨c, hc⟩ := (mem_Gamma1_iff_dvd_lowerRow.mp hM').1
                have habs4 : |M' 1 0| = 4 * |c| := by rw [hc, abs_mul]; rfl
                have h2p : |M 0 0| = 2 * |c| := by linarith [heq2.symm.trans habs4]
                obtain ⟨u, hu⟩ : (2 : ℤ) ∣ M 0 0 := (dvd_abs 2 (M 0 0)).mp (h2p ▸ dvd_mul_right 2 _)
                obtain ⟨v, hv⟩ := hp_dvd; push_cast at hv; omega
          exact (inv_mul_cancel_left (heckeLowerGen m ^ t) M) ▸
            mul_mem (inv_mem (zpow_mem hL t)) (ih _ (by rw [← hn, hp']; omega) M' hM' rfl)
  exact fun M hM ↦ hind _ M hM rfl

/-- At $k = 3$, $\Gamma_3 = \langle U_1, L_3 \rangle$ coincides with $\Gamma_1(3)$. -/
theorem heckeParabolicSubgroup_three : heckeParabolicSubgroup 3 = Gamma1 3 :=
  heckeParabolicSubgroup_three_or_four (Or.inl rfl)

/-- At $k = -3$, $\Gamma_{-3} = \langle U_1, L_{-3} \rangle$ coincides with $\Gamma_1(3)$. -/
theorem heckeParabolicSubgroup_neg_three : heckeParabolicSubgroup (-3) = Gamma1 3 :=
  (heckeParabolicSubgroup_neg 3).trans heckeParabolicSubgroup_three

/-- At $k = 4$, $\Gamma_4 = \langle U_1, L_4 \rangle$ coincides with $\Gamma_1(4)$. -/
theorem heckeParabolicSubgroup_four : heckeParabolicSubgroup 4 = Gamma1 4 :=
  heckeParabolicSubgroup_three_or_four (Or.inr rfl)

/-- At $k = -4$, $\Gamma_{-4} = \langle U_1, L_{-4} \rangle$ coincides with $\Gamma_1(4)$. -/
theorem heckeParabolicSubgroup_neg_four : heckeParabolicSubgroup (-4) = Gamma1 4 :=
  (heckeParabolicSubgroup_neg 4).trans heckeParabolicSubgroup_four

/-- For $1 \le \lvert k \rvert \le 4$, $\Gamma(\lvert k \rvert) \le \Gamma_k$. -/
theorem gamma_natAbs_le_heckeParabolicSubgroup {k : ℤ} (hk1 : 1 ≤ |k|) (hk4 : |k| ≤ 4) :
    Gamma k.natAbs ≤ heckeParabolicSubgroup k := by
  have hk_nat : 1 ≤ k.natAbs ∧ k.natAbs ≤ 4 := by zify; exact ⟨hk1, hk4⟩
  have hk_cases : k = 1 ∨ k = -1 ∨ k = 2 ∨ k = -2 ∨ k = 3 ∨ k = -3 ∨ k = 4 ∨ k = -4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [heckeParabolicSubgroup_two, heckeParabolicSubgroup_three, heckeParabolicSubgroup_four,
      Gamma_le_Gamma0, Gamma_le_Gamma1]

/-- For $1 \le \lvert k \rvert \le 4$, `heckeParabolicSubgroup k` is a congruence subgroup. -/
theorem isCongruenceSubgroup_heckeParabolic_of_abs_le_four {k : ℤ}
    (hk1 : 1 ≤ |k|) (hk4 : |k| ≤ 4) :
    CongruenceSubgroup.IsCongruenceSubgroup (heckeParabolicSubgroup k) :=
  ⟨k.natAbs, Int.natAbs_ne_zero.mpr (fun hk0 ↦ by rw [hk0, abs_zero] at hk1; omega),
    gamma_natAbs_le_heckeParabolicSubgroup hk1 hk4⟩

/-- For $1 \le \lvert k \rvert \le 4$, `heckeParabolicSubgroup k` has finite index. -/
theorem finiteIndex_heckeParabolicSubgroup_of_abs_le_four {k : ℤ}
    (hk1 : 1 ≤ |k|) (hk4 : |k| ≤ 4) : (heckeParabolicSubgroup k).FiniteIndex :=
  (isCongruenceSubgroup_heckeParabolic_of_abs_le_four hk1 hk4).finiteIndex

/-! ### Free-group structure and strict cone-gap thinness -/

private lemma T_zpow_mulVec (n : ℤ) (v : Fin 2 → ℤ) :
    (((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0 = v 0 + n * v 1 ∧
      (((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1 = v 1 := by
  simp [ModularGroup.coe_T_zpow, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma heckeLowerGen_zpow_mulVec (k n : ℤ) (v : Fin 2 → ℤ) :
    (((heckeLowerGen k ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0 = v 0 ∧
      (((heckeLowerGen k ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1 =
        n * k * v 0 + v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma abs_add_T_zpow_bound {v : Fin 2 → ℤ} {n : ℤ} (hn : n ≠ 0) :
    |v 1| ≤ |v 0 + n * v 1| + |v 0| := by
  have hmul : |v 1| ≤ |n * v 1| := by rw [abs_mul]; nlinarith [Int.one_le_abs hn, abs_nonneg (v 1)]
  linarith [show |n * v 1| ≤ |v 0 + n * v 1| + |v 0| by
    simpa [add_comm] using abs_sub_le (n * v 1) (-v 0) 0]

private lemma abs_add_lowerGen_zpow_bound {k m c : ℤ} {v : Fin 2 → ℤ}
    (hc : 0 ≤ c) (hk : c ≤ |k|) (hm : m ≠ 0) : c * |v 0| ≤ |m * k * v 0 + v 1| + |v 1| := by
  have hmk : c ≤ |m * k| := by rw [abs_mul]; nlinarith [Int.one_le_abs hm, abs_nonneg k]
  have hprod : c * |v 0| ≤ |m * k * v 0| := by rw [abs_mul]; nlinarith [abs_nonneg (v 0)]
  linarith [show |m * k * v 0| ≤ |m * k * v 0 + v 1| + |v 1| by
    simpa using abs_sub_le (m * k * v 0) (-v 1) 0]

/-- Free-group ping-pong for $\lvert k \rvert \ge 4$: `FreeGroup.lift` to $U_1, L_k$ injects. -/
theorem injective_freeGroup_lift_hecke {k : ℤ} (hk : 4 ≤ |k|) :
    Function.Injective
      (FreeGroup.lift fun b : Bool ↦ if b then ModularGroup.T else heckeLowerGen k) := by
  let XU : Set (Fin 2 → ℤ) := {v | |v 1| < 2 * |v 0|}
  let XL : Set (Fin 2 → ℤ) := {v | 2 * |v 0| < |v 1|}
  have hXU : XU.Nonempty := ⟨![1, 0], by simp [XU]⟩
  have hdisj : Disjoint XU XL := Set.disjoint_left.mpr fun v hU hL ↦ by
    change |v 1| < 2 * |v 0| at hU; change 2 * |v 0| < |v 1| at hL; exact lt_asymm hU hL
  have hU : ∀ n : ℤ, n ≠ 0 → ModularGroup.T ^ n • XL ⊆ XU := by
    rintro n hn _ ⟨v, hv, rfl⟩; change 2 * |v 0| < |v 1| at hv
    rcases T_zpow_mulVec n v with ⟨hv0, hv1⟩
    change |(((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1| <
      2 * |(((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0|
    rw [hv1, hv0]; linarith [abs_add_T_zpow_bound (v := v) hn, abs_nonneg (v 0)]
  have hL : ∀ n : ℤ, n ≠ 0 → heckeLowerGen k ^ n • XU ⊆ XL := by
    rintro n hn _ ⟨v, hv, rfl⟩; change |v 1| < 2 * |v 0| at hv
    rcases heckeLowerGen_zpow_mulVec k n v with ⟨hv0, hv1⟩
    change 2 * |(((heckeLowerGen k ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0| <
      |(((heckeLowerGen k ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1|
    rw [hv0, hv1]; linarith [abs_add_lowerGen_zpow_bound (v := v) (by norm_num) hk hn,
      abs_nonneg (v 1)]
  let e : Bool ≃ Fin 2 := ⟨fun b ↦ if b then 0 else 1, fun i ↦ i = 0,
    fun b ↦ by cases b <;> decide, fun i ↦ by fin_cases i <;> decide⟩
  have hcomp : (FreeGroup.lift fun b : Bool ↦ if b then ModularGroup.T else heckeLowerGen k) =
      (FreeGroup.lift ![ModularGroup.T, heckeLowerGen k]).comp (FreeGroup.map e) := by
    ext b; cases b <;> simp [e]
  rw [hcomp, MonoidHom.coe_comp]
  exact (FreeGroup.injective_lift_of_ping_pong_pair hXU hdisj hU hL).comp
    (FreeGroup.map_injective e.injective)

/-- Group isomorphism `FreeGroup Bool ≃* heckeParabolicSubgroup k` for $\lvert k \rvert \ge 4$. -/
noncomputable def freeGroupBoolMulEquivHeckeParabolicSubgroup {k : ℤ} (hk : 4 ≤ |k|) :
    FreeGroup Bool ≃* heckeParabolicSubgroup k :=
  (MonoidHom.ofInjective (injective_freeGroup_lift_hecke hk)).trans
    (MulEquiv.subgroupCongr (by
      rw [FreeGroup.range_lift_eq_closure, heckeParabolicSubgroup_def]; congr 1; ext g
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨b, hb⟩ ↦ by cases b <;> [exact Or.inr hb.symm; exact Or.inl hb.symm],
        by rintro (rfl | rfl) <;> [exact ⟨true, rfl⟩; exact ⟨false, rfl⟩]⟩))

/-- Underlying `SL(2, ℤ)` evaluation of `freeGroupBoolMulEquivHeckeParabolicSubgroup hk`, matching
`FreeGroup.lift` on `ModularGroup.T` and `heckeLowerGen k`. -/
@[simp] theorem coe_freeGroupBoolMulEquivHeckeParabolic_apply {k : ℤ} (hk : 4 ≤ |k|)
    (w : FreeGroup Bool) :
    (freeGroupBoolMulEquivHeckeParabolicSubgroup hk w : SL(2, ℤ)) =
      FreeGroup.lift (fun b : Bool ↦ if b then ModularGroup.T else heckeLowerGen k) w := by
  simp [freeGroupBoolMulEquivHeckeParabolicSubgroup, MonoidHom.ofInjective_apply]

/-- Horizontal cone $A = \{v \in \mathbb{Z}^2 : \lvert v_1 \rvert < 2\lvert v_0 \rvert\}$. -/
def heckeConeA : Set (Fin 2 → ℤ) := {v | |v 1| < 2 * |v 0|}

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.heckeConeA`. -/
lemma heckeConeA_def : heckeConeA = {v : Fin 2 → ℤ | |v 1| < 2 * |v 0|} := rfl

/-- Membership characterization for `Matrix.SpecialLinearGroup.heckeConeA`. -/
@[simp, grind =] lemma mem_heckeConeA_iff {v : Fin 2 → ℤ} :
    v ∈ heckeConeA ↔ |v 1| < 2 * |v 0| := Iff.rfl

/-- Vertical cone $B = \{v \in \mathbb{Z}^2 : 3\lvert v_0 \rvert < \lvert v_1 \rvert\}$. -/
def heckeConeB : Set (Fin 2 → ℤ) := {v | 3 * |v 0| < |v 1|}

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.heckeConeB`. -/
lemma heckeConeB_def : heckeConeB = {v : Fin 2 → ℤ | 3 * |v 0| < |v 1|} := rfl

/-- Membership characterization for `Matrix.SpecialLinearGroup.heckeConeB`. -/
@[simp, grind =] lemma mem_heckeConeB_iff {v : Fin 2 → ℤ} :
    v ∈ heckeConeB ↔ 3 * |v 0| < |v 1| := Iff.rfl

/-- Strict angular cone gap $G = \{v \in \mathbb{Z}^2 : 2\lvert v_0 \rvert \le \lvert v_1 \rvert \le
3\lvert v_0 \rvert,\; v_0 \ne 0\}$. -/
def heckeConeGap : Set (Fin 2 → ℤ) := {v | 2 * |v 0| ≤ |v 1| ∧ |v 1| ≤ 3 * |v 0| ∧ v 0 ≠ 0}

/-- Definitional unfolding of `Matrix.SpecialLinearGroup.heckeConeGap`. -/
lemma heckeConeGap_def :
    heckeConeGap = {v : Fin 2 → ℤ | 2 * |v 0| ≤ |v 1| ∧ |v 1| ≤ 3 * |v 0| ∧ v 0 ≠ 0} := rfl

/-- Membership characterization for `Matrix.SpecialLinearGroup.heckeConeGap`. -/
@[simp, grind =] lemma mem_heckeConeGap_iff {v : Fin 2 → ℤ} :
    v ∈ heckeConeGap ↔ 2 * |v 0| ≤ |v 1| ∧ |v 1| ≤ 3 * |v 0| ∧ v 0 ≠ 0 := Iff.rfl

/-- Hyperbolic cone-gap matrix $N = \begin{psmallmatrix} 1 & 1 \\ 2 & 3 \end{psmallmatrix}$. -/
def heckeGapMatrix : SL(2, ℤ) := ⟨Matrix.of ![![1, 1], ![2, 3]], by simp [Matrix.det_fin_two]⟩

/-- Explicit matrix coercion of `Matrix.SpecialLinearGroup.heckeGapMatrix`. -/
@[simp, grind =] lemma coe_heckeGapMatrix :
    (heckeGapMatrix : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![2, 3]] := rfl

/-- `heckeConeA ∪ heckeConeB` and `heckeConeGap` are disjoint. -/
theorem disjoint_heckeConeA_union_heckeConeB_heckeConeGap :
    Disjoint (heckeConeA ∪ heckeConeB) heckeConeGap :=
  Set.disjoint_left.mpr fun _ hvAB hvG ↦ by
    rw [mem_heckeConeGap_iff] at hvG
    rcases hvAB with hvA | hvB <;> [linarith [mem_heckeConeA_iff.mp hvA];
      linarith [mem_heckeConeB_iff.mp hvB]]

/-- The intersection `(heckeConeA ∪ heckeConeB) ∩ heckeConeGap` is empty. -/
@[simp] theorem heckeConeA_union_heckeConeB_inter_heckeConeGap :
    (heckeConeA ∪ heckeConeB) ∩ heckeConeGap = ∅ :=
  disjoint_heckeConeA_union_heckeConeB_heckeConeGap.inter_eq

private inductive AltWord : Option Bool → Type
  | nil : AltWord none
  | consU (n : ℤ) (hn : n ≠ 0) {o : Option Bool} (ho : o ≠ some true) :
      AltWord o → AltWord (some true)
  | consL (m : ℤ) (hm : m ≠ 0) {o : Option Bool} (ho : o ≠ some false) :
      AltWord o → AltWord (some false)

private def AltWord.eval {G : Type*} [Group G] (u l : G) : {o : Option Bool} → AltWord o → G
  | _, .nil => 1 | _, .consU n _ _ w => u ^ n * w.eval u l | _, .consL m _ _ w => l ^ m * w.eval u l

private lemma AltWord.mul_u {G : Type*} [Group G] (u l : G) {n : ℤ} (hn : n ≠ 0) {o : Option Bool}
    (w : AltWord o) : ∃ (o' : Option Bool) (w' : AltWord o'), u ^ n * w.eval u l = w'.eval u l := by
  cases w with
  | nil => exact ⟨some true, .consU n hn (by decide) .nil, by simp [AltWord.eval]⟩
  | consL m hm ho w' => exact ⟨some true, .consU n hn (by decide) (.consL m hm ho w'), rfl⟩
  | @consU n' _ o₀ ho w' =>
    rcases eq_or_ne (n + n') 0 with h0 | hne
    · exact ⟨o₀, w', by rw [AltWord.eval, ← mul_assoc, ← _root_.zpow_add, h0, _root_.zpow_zero,
        one_mul]⟩
    · exact ⟨some true, .consU (n + n') hne ho w',
        by rw [AltWord.eval, AltWord.eval, ← mul_assoc, ← _root_.zpow_add]⟩

private lemma AltWord.mul_l {G : Type*} [Group G] (u l : G) {m : ℤ} (hm : m ≠ 0) {o : Option Bool}
    (w : AltWord o) : ∃ (o' : Option Bool) (w' : AltWord o'), l ^ m * w.eval u l = w'.eval u l := by
  cases w with
  | nil => exact ⟨some false, .consL m hm (by decide) .nil, by simp [AltWord.eval]⟩
  | consU n hn ho w' => exact ⟨some false, .consL m hm (by decide) (.consU n hn ho w'), rfl⟩
  | @consL m' _ o₀ ho w' =>
    rcases eq_or_ne (m + m') 0 with h0 | hne
    · exact ⟨o₀, w', by rw [AltWord.eval, ← mul_assoc, ← _root_.zpow_add, h0, _root_.zpow_zero,
        one_mul]⟩
    · exact ⟨some false, .consL (m + m') hne ho w',
        by rw [AltWord.eval, AltWord.eval, ← mul_assoc, ← _root_.zpow_add]⟩

private lemma exists_altWord_of_mem_closure {G : Type*} [Group G] (u l : G)
    {γ : G} (hγ : γ ∈ Subgroup.closure ({u, l} : Set G)) :
    ∃ (o : Option Bool) (w : AltWord o), γ = w.eval u l := by
  induction hγ using Subgroup.closure_induction_left with
  | one => exact ⟨none, .nil, rfl⟩
  | mul_left x hx _ _ ih =>
    obtain ⟨_, w, rfl⟩ := ih; rcases Set.mem_insert_iff.mp hx with hx1 | hx2
    · rw [hx1]; obtain ⟨o', w', hw'⟩ := AltWord.mul_u u l one_ne_zero w
      exact ⟨o', w', by simpa using hw'⟩
    · rw [Set.mem_singleton_iff.mp hx2]; obtain ⟨o', w', hw'⟩ := AltWord.mul_l u l one_ne_zero w
      exact ⟨o', w', by simpa using hw'⟩
  | inv_mul_cancel x hx _ _ ih =>
    obtain ⟨_, w, rfl⟩ := ih; rcases Set.mem_insert_iff.mp hx with hx1 | hx2
    · rw [hx1]; obtain ⟨o', w', hw'⟩ := AltWord.mul_u u l (by decide : (-1 : ℤ) ≠ 0) w
      exact ⟨o', w', by simpa using hw'⟩
    · rw [Set.mem_singleton_iff.mp hx2]
      obtain ⟨o', w', hw'⟩ := AltWord.mul_l u l (by decide : (-1 : ℤ) ≠ 0) w
      exact ⟨o', w', by simpa using hw'⟩

/-- For $\lvert k \rvert \ge 5$ and $\gamma \in \Gamma_k$, $\gamma e_0 \in A \cup B$. -/
theorem mulVec_mem_heckeConeA_union_heckeConeB {k : ℤ} (hk : 5 ≤ |k|)
    {γ : SL(2, ℤ)} (hγ : γ ∈ heckeParabolicSubgroup k) :
    (γ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] ∈ heckeConeA ∪ heckeConeB := by
  have hAB : ∀ {o : Option Bool} (w : AltWord o),
      let v := ((w.eval ModularGroup.T (heckeLowerGen k) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0]
      (o ≠ some false → v ∈ heckeConeA) ∧ (o = some false → v ∈ heckeConeB) := by
    intro o w; induction w with
    | nil => exact ⟨fun _ ↦ by rw [mem_heckeConeA_iff]; simp [AltWord.eval],
        fun h ↦ absurd h (by decide)⟩
    | @consU n hn o₀ ho w' ih =>
      refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩; rcases o₀ with _ | b
      · have hw' : w'.eval ModularGroup.T (heckeLowerGen k) = 1 := by cases w'; rfl
        rw [mem_heckeConeA_iff]; simp [AltWord.eval, hw', ModularGroup.coe_T_zpow, Matrix.mulVec,
          dotProduct, Fin.sum_univ_two]
      · cases b
        · have hvB := mem_heckeConeB_iff.mp (ih.2 rfl)
          set v := ((w'.eval ModularGroup.T (heckeLowerGen k) : SL(2, ℤ)) :
            Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0]
          rcases T_zpow_mulVec n v with ⟨hv0, hv1⟩
          rw [mem_heckeConeA_iff, show (((w'.consU n hn ho).eval ModularGroup.T
            (heckeLowerGen k) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] =
            ((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v by
              rw [AltWord.eval, coe_mul, mulVec_mulVec], hv1, hv0]
          linarith [abs_add_T_zpow_bound (v := v) hn, abs_nonneg (v 0)]
        · exact absurd rfl ho
    | @consL m hm o₀ ho w' ih =>
      refine ⟨fun h ↦ absurd rfl h, fun _ ↦ ?_⟩; have hvA := mem_heckeConeA_iff.mp (ih.1 ho)
      set v := ((w'.eval ModularGroup.T (heckeLowerGen k) : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0]
      rcases heckeLowerGen_zpow_mulVec k m v with ⟨hv0, hv1⟩
      rw [mem_heckeConeB_iff, show (((w'.consL m hm ho).eval ModularGroup.T
        (heckeLowerGen k) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] =
        ((heckeLowerGen k ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v by
          rw [AltWord.eval, coe_mul, mulVec_mulVec], hv0, hv1]
      linarith [abs_add_lowerGen_zpow_bound (v := v) (by norm_num) hk hm, abs_nonneg (v 1)]
  obtain ⟨o, w, rfl⟩ := exists_altWord_of_mem_closure ModularGroup.T (heckeLowerGen k) hγ
  exact if ho : o = some false then Or.inr ((hAB w).2 ho) else Or.inl ((hAB w).1 ho)

/-- For every $n \ge 1$, `heckeGapMatrix ^ n` maps $e_0 = (1, 0)^\top$ into `heckeConeGap`. -/
theorem heckeGapMatrix_pow_mulVec_mem_heckeConeGap {n : ℕ} (hn : 1 ≤ n) :
    ((heckeGapMatrix ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] ∈ heckeConeGap := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm 1 m]
  have hpos : ∀ t : ℕ,
      let v := ((heckeGapMatrix ^ (t + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0]
      1 ≤ v 0 ∧ 2 * v 0 ≤ v 1 ∧ v 1 ≤ 3 * v 0 := by
    intro t; induction t with
    | zero => simp [pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    | succ t ih =>
      rcases ih with ⟨hx, h2, h3⟩
      set v := ((heckeGapMatrix ^ (t + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0]
      have hv : ((heckeGapMatrix : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 0 = v 0 + v 1 ∧
          ((heckeGapMatrix : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) 1 = 2 * v 0 + 3 * v 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hstep : ((heckeGapMatrix ^ (t + 1 + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
          ![1, 0] = (heckeGapMatrix : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v := by
        rw [pow_succ', coe_mul, mulVec_mulVec]
      dsimp only; rw [hstep, hv.1, hv.2]
      exact ⟨by linarith, by linarith, by linarith⟩
  rcases hpos m with ⟨hx, h2, h3⟩
  set v := ((heckeGapMatrix ^ (m + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0]
  rw [mem_heckeConeGap_iff, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact ⟨h2, h3, by omega⟩

/-- For $\lvert k \rvert \ge 5$, the left cosets $N^{n+1} \Gamma_k$ ($n \in \mathbb{N}$) are
distinct. -/
theorem injective_quotient_mk_heckeGapMatrix_pow_succ {k : ℤ} (hk : 5 ≤ |k|) :
    Function.Injective (fun n : ℕ ↦
      (QuotientGroup.mk (s := heckeParabolicSubgroup k) (heckeGapMatrix ^ (n + 1)) :
        SL(2, ℤ) ⧸ heckeParabolicSubgroup k)) := by
  have haux : ∀ {a b : ℕ}, a < b →
      (QuotientGroup.mk (s := heckeParabolicSubgroup k) (heckeGapMatrix ^ (a + 1)) :
        SL(2, ℤ) ⧸ heckeParabolicSubgroup k) ≠
      QuotientGroup.mk (s := heckeParabolicSubgroup k) (heckeGapMatrix ^ (b + 1)) := by
    intro a b hab heq
    have hmem : (heckeGapMatrix ^ (a + 1))⁻¹ * heckeGapMatrix ^ (b + 1) ∈
        heckeParabolicSubgroup k := QuotientGroup.eq.mp heq
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
    have hb : heckeGapMatrix ^ (b + 1) = heckeGapMatrix ^ (a + 1) * heckeGapMatrix ^ (d + 1) := by
      rw [← _root_.pow_add]; congr 1; omega
    rw [hb, inv_mul_cancel_left] at hmem
    exact Set.disjoint_left.mp disjoint_heckeConeA_union_heckeConeB_heckeConeGap
      (mulVec_mem_heckeConeA_union_heckeConeB hk hmem)
      (heckeGapMatrix_pow_mulVec_mem_heckeConeGap (Nat.succ_pos d))
  intro a b heq; rcases lt_trichotomy a b with hab | rfl | hba <;>
    [exact absurd heq (haux hab); rfl; exact absurd heq.symm (haux hba)]

/-- For $\lvert k \rvert \ge 5$, `SL(2, ℤ) ⧸ heckeParabolicSubgroup k` is infinite. -/
theorem infinite_quotient_heckeParabolicSubgroup {k : ℤ} (hk : 5 ≤ |k|) :
    Infinite (SL(2, ℤ) ⧸ heckeParabolicSubgroup k) :=
  Infinite.of_injective _ (injective_quotient_mk_heckeGapMatrix_pow_succ hk)

/-- For $\lvert k \rvert \ge 5$, `(heckeParabolicSubgroup k).index = 0`. -/
theorem index_heckeParabolicSubgroup_eq_zero {k : ℤ} (hk : 5 ≤ |k|) :
    (heckeParabolicSubgroup k).index = 0 :=
  Subgroup.index_eq_zero_iff_infinite.mpr (infinite_quotient_heckeParabolicSubgroup hk)

/-- For $\lvert k \rvert \ge 5$, `heckeParabolicSubgroup k` has infinite index in `SL(2, ℤ)`. -/
theorem not_finiteIndex_heckeParabolicSubgroup {k : ℤ} (hk : 5 ≤ |k|) :
    ¬ (heckeParabolicSubgroup k).FiniteIndex := fun hfin ↦
  hfin.index_ne_zero (index_heckeParabolicSubgroup_eq_zero hk)
end Matrix.SpecialLinearGroup
namespace Matrix
/-! ### Sharp four-way arithmetic–thin classification and witnesses -/

/-- **Sharp arithmetic–thin classification for
$\mathcal{H}_2\bigl((X - 1)^2, X^2 + (k - 2) X + 1\bigr)$**: for every $k \in \mathbb{Z} \setminus
\{0\}$, form-arithmeticity relative to `TauCeti.JFin 1 ℤ`, arithmeticity in `GL (Fin 2) ℤ`,
congruence-subgroup structure of `heckeParabolicSubgroup k`, and $\lvert k \rvert \le 4$ are
equivalent. -/
theorem heckeHypergeometricGroup_dichotomy_tfae {k : ℤ} (hk : k ≠ 0) :
    [GeneralLinearGroup.IsFormArithmetic (TauCeti.JFin 1 ℤ) (heckeHypergeometricGroup k),
     GeneralLinearGroup.IsArithmeticSubgroup (heckeHypergeometricGroup k),
     CongruenceSubgroup.IsCongruenceSubgroup (SpecialLinearGroup.heckeParabolicSubgroup k),
     |k| ≤ 4].TFAE := by
  have hle_sl : heckeHypergeometricGroup k ≤
      (SpecialLinearGroup.toGL (n := Fin 2) (R := ℤ)).range :=
    GeneralLinearGroup.formIsometrySubgroup_JFin_one_eq_range_toGL (R := ℤ) ▸
      heckeHypergeometricGroup_le_formIsometrySubgroup_JFin_one k
  have hid_gl : (GeneralLinearGroup.map (Int.castRingHom ℤ) : GL (Fin 2) ℤ →* GL (Fin 2) ℤ) =
      MonoidHom.id (GL (Fin 2) ℤ) := by
    rw [RingHom.ext_int (Int.castRingHom ℤ) (RingHom.id ℤ), GeneralLinearGroup.map_id]
  have harith_iff_fin : ∀ Δ : Subgroup (GL (Fin 2) ℤ),
      GeneralLinearGroup.IsArithmeticSubgroup Δ ↔ Δ.FiniteIndex := fun Δ ↦ by
    rw [← GeneralLinearGroup.isArithmeticSubgroup_map_intCast_iff (R := ℤ), hid_gl, Subgroup.map_id]
  have hfin_iff : (SpecialLinearGroup.heckeParabolicSubgroup k).FiniteIndex ↔
      GeneralLinearGroup.IsArithmeticSubgroup (heckeHypergeometricGroup k) := by
    have hΓ_fin : (SpecialLinearGroup.heckeParabolicSubgroup k).FiniteIndex ↔
        ((SpecialLinearGroup.heckeParabolicSubgroup k).map
          SpecialLinearGroup.toGL).FiniteIndex := by
      rw [← harith_iff_fin, SpecialLinearGroup.isArithmeticSubgroup_map_toGL_iff]
      have hid_sl : (SpecialLinearGroup.map (Int.castRingHom ℤ) : SL(2, ℤ) →* SL(2, ℤ)) =
          MonoidHom.id SL(2, ℤ) := by ext g i j; simp [RingHom.ext_int _ (RingHom.id ℤ)]
      rw [← SpecialLinearGroup.isArithmeticSubgroup_map_intCast_iff (R := ℤ), hid_sl,
        Subgroup.map_id]
    rw [hΓ_fin, ← map_conj_heckeConjGL_inv_heckeHypergeometricGroup k, harith_iff_fin,
      ← Subgroup.Commensurable.top_right_iff, ← Subgroup.Commensurable.top_right_iff]
    have htop : (⊤ : Subgroup (GL (Fin 2) ℤ)).map
        (MulAut.conj GeneralLinearGroup.heckeConjGL⁻¹).toMonoidHom = ⊤ := by
      ext x; exact ⟨fun _ ↦ Subgroup.mem_top _, fun _ ↦
        ⟨GeneralLinearGroup.heckeConjGL * x * GeneralLinearGroup.heckeConjGL⁻¹,
          Subgroup.mem_top _, by simp [mul_assoc]⟩⟩
    conv_lhs => rw [← htop]
    rw [Subgroup.Commensurable.map_injective_iff
      (MulAut.conj GeneralLinearGroup.heckeConjGL⁻¹).injective]
  tfae_have 1 ↔ 2 := by
    rw [GeneralLinearGroup.isFormArithmetic_JFin_one_iff_isArithmeticSubgroup,
      and_iff_right hle_sl]
  tfae_have 4 → 3 := fun hk4 ↦
    SpecialLinearGroup.isCongruenceSubgroup_heckeParabolic_of_abs_le_four (Int.one_le_abs hk) hk4
  tfae_have 3 → 2 := fun hc ↦ hfin_iff.mp hc.finiteIndex
  tfae_have 2 → 4 := fun ha ↦ by
    by_contra hnot4
    exact SpecialLinearGroup.not_finiteIndex_heckeParabolicSubgroup (by omega) (hfin_iff.mpr ha)
  tfae_finish

/-- `heckeHypergeometricGroup k` is $J_2$-form-arithmetic iff it is arithmetic in `GL (Fin 2) ℤ`. -/
theorem isFormArithmetic_heckeHypergeometricGroup_iff_isArithmeticSubgroup (k : ℤ) :
    GeneralLinearGroup.IsFormArithmetic (TauCeti.JFin 1 ℤ) (heckeHypergeometricGroup k) ↔
      GeneralLinearGroup.IsArithmeticSubgroup (heckeHypergeometricGroup k) := by
  rw [GeneralLinearGroup.isFormArithmetic_JFin_one_iff_isArithmeticSubgroup, and_iff_right]
  exact GeneralLinearGroup.formIsometrySubgroup_JFin_one_eq_range_toGL (R := ℤ) ▸
    heckeHypergeometricGroup_le_formIsometrySubgroup_JFin_one k

/-- For $k \ne 0$, `heckeHypergeometricGroup k` is $J_2$-form-arithmetic iff $\Gamma_k$ is
congruence. -/
theorem isFormArithmetic_heckeHypergeometricGroup_iff_isCongruenceSubgroup {k : ℤ} (hk : k ≠ 0) :
    GeneralLinearGroup.IsFormArithmetic (TauCeti.JFin 1 ℤ) (heckeHypergeometricGroup k) ↔
      CongruenceSubgroup.IsCongruenceSubgroup (SpecialLinearGroup.heckeParabolicSubgroup k) :=
  (heckeHypergeometricGroup_dichotomy_tfae hk).out 1 3

/-- For $k \ne 0$, `heckeHypergeometricGroup k` is $J_2$-form-arithmetic iff $\lvert k \rvert \le
4$. -/
theorem isFormArithmetic_heckeHypergeometricGroup_iff_abs_le_four {k : ℤ} (hk : k ≠ 0) :
    GeneralLinearGroup.IsFormArithmetic (TauCeti.JFin 1 ℤ) (heckeHypergeometricGroup k) ↔
      |k| ≤ 4 := (heckeHypergeometricGroup_dichotomy_tfae hk).out 1 4

/-- For $k \ne 0$, `heckeHypergeometricGroup k` is arithmetic iff $\Gamma_k$ is congruence. -/
theorem isArithmeticSubgroup_heckeHypergeometricGroup_iff_isCongruenceSubgroup {k : ℤ}
    (hk : k ≠ 0) :
    GeneralLinearGroup.IsArithmeticSubgroup (heckeHypergeometricGroup k) ↔
      CongruenceSubgroup.IsCongruenceSubgroup (SpecialLinearGroup.heckeParabolicSubgroup k) :=
  (heckeHypergeometricGroup_dichotomy_tfae hk).out 2 3

/-- For $k \ne 0$, `heckeHypergeometricGroup k` is arithmetic iff $\lvert k \rvert \le 4$. -/
theorem isArithmeticSubgroup_heckeHypergeometricGroup_iff_abs_le_four {k : ℤ} (hk : k ≠ 0) :
    GeneralLinearGroup.IsArithmeticSubgroup (heckeHypergeometricGroup k) ↔ |k| ≤ 4 :=
  (heckeHypergeometricGroup_dichotomy_tfae hk).out 2 4

/-- For $k \ne 0$, `heckeParabolicSubgroup k` is congruence iff $\lvert k \rvert \le 4$. -/
theorem isCongruenceSubgroup_heckeParabolicSubgroup_iff_abs_le_four {k : ℤ} (hk : k ≠ 0) :
    CongruenceSubgroup.IsCongruenceSubgroup (SpecialLinearGroup.heckeParabolicSubgroup k) ↔
      |k| ≤ 4 := (heckeHypergeometricGroup_dichotomy_tfae hk).out 3 4

/-- Positive witness ($k = 1$): `heckeHypergeometricGroup 1` is $J_2$-form-arithmetic. -/
theorem isFormArithmetic_heckeHypergeometricGroup_one :
    GeneralLinearGroup.IsFormArithmetic (TauCeti.JFin 1 ℤ) (heckeHypergeometricGroup 1) :=
  (isFormArithmetic_heckeHypergeometricGroup_iff_abs_le_four one_ne_zero).mpr (by norm_num)

/-- Positive witness ($k = 1$): `heckeHypergeometricGroup 1` is arithmetic in `GL (Fin 2) ℤ`. -/
theorem isArithmeticSubgroup_heckeHypergeometricGroup_one :
    GeneralLinearGroup.IsArithmeticSubgroup (heckeHypergeometricGroup 1) :=
  (isArithmeticSubgroup_heckeHypergeometricGroup_iff_abs_le_four one_ne_zero).mpr (by norm_num)

/-- Thin witness ($k = 5$): `heckeHypergeometricGroup 5` is not $J_2$-form-arithmetic. -/
theorem not_isFormArithmetic_heckeHypergeometricGroup_five :
    ¬ GeneralLinearGroup.IsFormArithmetic (TauCeti.JFin 1 ℤ) (heckeHypergeometricGroup 5) := by
  rw [isFormArithmetic_heckeHypergeometricGroup_iff_abs_le_four (by decide)]; norm_num

/-- Thin witness ($k = 5$): `heckeHypergeometricGroup 5` is not arithmetic in `GL (Fin 2) ℤ`. -/
theorem not_isArithmeticSubgroup_heckeHypergeometricGroup_five :
    ¬ GeneralLinearGroup.IsArithmeticSubgroup (heckeHypergeometricGroup 5) := by
  rw [isArithmeticSubgroup_heckeHypergeometricGroup_iff_abs_le_four (by decide)]; norm_num

/-- Non-congruence witness ($k = 5$): `heckeParabolicSubgroup 5` is not a congruence subgroup. -/
theorem SpecialLinearGroup.not_isCongruenceSubgroup_heckeParabolicSubgroup_five :
    ¬ CongruenceSubgroup.IsCongruenceSubgroup (SpecialLinearGroup.heckeParabolicSubgroup 5) := by
  rw [isCongruenceSubgroup_heckeParabolicSubgroup_iff_abs_le_four (by decide)]; norm_num
end Matrix
