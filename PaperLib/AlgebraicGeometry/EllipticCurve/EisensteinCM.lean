module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import PaperLib.AlgebraicGeometry.EllipticCurve.SpecialAut
import TauCeti.Algebra.Polynomial.QuadraticDiscriminant
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# The Eisenstein Quadratic Order and Normalized Complex Multiplication at $j = 0$

This module formalizes the ring of Eisenstein integers
$\mathbb{Z}[\omega] = \mathrm{QuadraticAlgebra}\,\mathbb{Z}\,(-1)\,(-1)$, positive definiteness
and multiplicativity of its algebraic norm $N_{\mathbb{Z}[\omega]}(a + b\omega) = a^2 - a b + b^2$,
normalized complex multiplication by $\mathbb{Z}[\omega]$ on short Weierstrass curves
$y^2 = x^3 + a_6$ ($a_4 = 0$), and unconditional geometric complex multiplication over every field.

## Main declarations

- `EisensteinInt`, `EisensteinInt.eisensteinNorm`: the Eisenstein quadratic order
  $\mathbb{Z}[\omega] = \mathrm{QuadraticAlgebra}\,\mathbb{Z}\,(-1)\,(-1)$ and its positive
  definite multiplicative algebraic norm $a^2 - a b + b^2$.
- `EisensteinInt.omega_sq_add_omega_add_one`, `EisensteinInt.omega_pow_three`,
  `EisensteinInt.neg_omega_pow_three`, `EisensteinInt.neg_omega_pow_six`,
  `EisensteinInt.four_mul_eisensteinNorm`, `EisensteinInt.eisensteinNorm_nonneg`,
  `EisensteinInt.eisensteinNorm_omega`, `EisensteinInt.eisensteinNorm_eq_zero_iff`,
  `EisensteinInt.eisensteinNorm_mul`, `EisensteinInt.instIsDomain`,
  `EisensteinInt.charZero_eisensteinInt`: root-of-unity relations, completed-square positivity,
  concrete unit-norm witness for $\omega$, and domain structure of $\mathbb{Z}[\omega]$.
- `WeierstrassCurve.eisensteinIntCMAction`,
  `WeierstrassCurve.eisensteinIntCMAction_omega_mk_C_X`,
  `WeierstrassCurve.eisensteinIntCMAction_omega_mk_Y`,
  `WeierstrassCurve.pullbackDifferential_eisensteinIntCMAction_invariantDifferential`:
  normalized complex multiplication by $\mathbb{Z}[\omega]$ on $y^2 = x^3 + a_6$ over any field $K$
  containing a root $\zeta$ of $\zeta^2 + \zeta + 1 = 0$.
- `WeierstrassCurve.hasGeometricCM_of_a₄_eq_zero`,
  `WeierstrassCurve.hasGeometricCM_shortCurve_zero_one_rat`: every elliptic short Weierstrass curve
  $y^2 = x^3 + a_6$ over any field $K$ has geometric complex multiplication, witnessed concretely on
  $y^2 = x^3 + 1$ over $\mathbb{Q}$.
-/

public section

open Polynomial TauCeti.Isogeny
open scoped Polynomial.Bivariate

/-! ### The Eisenstein quadratic order and its algebraic norm -/

/-- The ring of Eisenstein integers $\mathbb{Z}[\omega] = \mathbb{Z} \oplus \mathbb{Z}\omega$ with
$\omega^2 = -1 - \omega$, modeled as `QuadraticAlgebra ℤ (-1) (-1)`. -/
abbrev EisensteinInt : Type :=
  QuadraticAlgebra ℤ (-1) (-1)

namespace EisensteinInt

/-- The algebraic norm $N_{\mathbb{Z}[\omega]}(a + b\omega) = a^2 - a b + b^2$ on the Eisenstein
integers. -/
def eisensteinNorm (z : EisensteinInt) : ℤ :=
  z.re ^ 2 - z.re * z.im + z.im ^ 2

/-- Definitional formula for `eisensteinNorm`. -/
theorem eisensteinNorm_def (z : EisensteinInt) :
    eisensteinNorm z = z.re ^ 2 - z.re * z.im + z.im ^ 2 := (rfl)

/-- Compatibility of `eisensteinNorm` with `QuadraticAlgebra.norm`. -/
theorem eisensteinNorm_eq_norm (z : EisensteinInt) :
    eisensteinNorm z = QuadraticAlgebra.norm z := by
  rw [eisensteinNorm_def, QuadraticAlgebra.norm_def]; ring

/-- Conjugation in $\mathbb{Z}[\omega]$ satisfies $\overline{a + b\omega} = (a - b) - b\omega$. -/
theorem star_mk_eisenstein (a b : ℤ) : star (⟨a, b⟩ : EisensteinInt) = ⟨a - b, -b⟩ := by
  ext
  · simp; ring
  · simp

/-- The generator $\omega \in \mathbb{Z}[\omega]$ satisfies $\omega^2 + \omega + 1 = 0$. -/
theorem omega_sq_add_omega_add_one :
    (QuadraticAlgebra.omega : EisensteinInt) ^ 2 + QuadraticAlgebra.omega + 1 = 0 := by
  ext <;> simp [sq, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- The canonical generator $\omega \in \mathbb{Z}[\omega]$ satisfies $\omega^3 = 1$. -/
theorem omega_pow_three : (QuadraticAlgebra.omega : EisensteinInt) ^ 3 = 1 := by
  ext <;> simp [pow_succ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- In $\mathbb{Z}[\omega]$, $(-\omega)^3 = -1$. -/
theorem neg_omega_pow_three : (-(QuadraticAlgebra.omega : EisensteinInt)) ^ 3 = -1 := by
  ext <;> simp [pow_succ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- In $\mathbb{Z}[\omega]$, $-\omega$ is a sixth root of unity: $(-\omega)^6 = 1$. -/
theorem neg_omega_pow_six : (-(QuadraticAlgebra.omega : EisensteinInt)) ^ 6 = 1 := by
  have h : (-(QuadraticAlgebra.omega : EisensteinInt)) ^ 6 =
      ((-(QuadraticAlgebra.omega : EisensteinInt)) ^ 3) ^ 2 := by ring
  rw [h, neg_omega_pow_three]; norm_num

/-- Completing the square: $4 N_{\mathbb{Z}[\omega]}(a + b\omega) = (2 a - b)^2 + 3 b^2$. -/
theorem four_mul_eisensteinNorm (z : EisensteinInt) :
    4 * eisensteinNorm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by
  rw [eisensteinNorm_def]; ring

/-- The Eisenstein norm is nonnegative on all $z \in \mathbb{Z}[\omega]$. -/
theorem eisensteinNorm_nonneg (z : EisensteinInt) : 0 ≤ eisensteinNorm z := by
  have h : 0 ≤ 4 * eisensteinNorm z := by rw [four_mul_eisensteinNorm]; positivity
  omega

/-- The Eisenstein norm of $0$ is $0$. -/
@[simp] theorem eisensteinNorm_zero : eisensteinNorm 0 = 0 := by simp [eisensteinNorm_def]

/-- The Eisenstein norm of $1$ is $1$. -/
@[simp]
theorem eisensteinNorm_one : eisensteinNorm 1 = 1 := by
  rw [eisensteinNorm_eq_norm, QuadraticAlgebra.norm_one]

/-- The canonical generator $\omega \in \mathbb{Z}[\omega]$ has Eisenstein norm $1$. -/
@[simp]
theorem eisensteinNorm_omega : eisensteinNorm (QuadraticAlgebra.omega : EisensteinInt) = 1 := by
  simp [eisensteinNorm_def]

/-- Positive definiteness of the Eisenstein norm: $N_{\mathbb{Z}[\omega]}(z) = 0$ iff $z = 0$. -/
@[simp]
theorem eisensteinNorm_eq_zero_iff (z : EisensteinInt) : eisensteinNorm z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact eisensteinNorm_zero⟩
  have h4 : (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 = 0 := by
    rw [← four_mul_eisensteinNorm, h, mul_zero]
  have him : z.im = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im])
  have hre : z.re = 0 := by
    have h2re : 2 * z.re - z.im = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg z.im])
    omega
  exact QuadraticAlgebra.ext hre him

/-- Multiplicativity of the Eisenstein norm:
$N_{\mathbb{Z}[\omega]}(z w) = N_{\mathbb{Z}[\omega]}(z)\,N_{\mathbb{Z}[\omega]}(w)$. -/
@[simp]
theorem eisensteinNorm_mul (z w : EisensteinInt) :
    eisensteinNorm (z * w) = eisensteinNorm z * eisensteinNorm w := by
  simp only [eisensteinNorm_eq_norm, map_mul]

/-- The ring of Eisenstein integers $\mathbb{Z}[\omega]$ is an integral domain. -/
instance instIsDomain : IsDomain EisensteinInt := by
  have : NoZeroDivisors EisensteinInt :=
    ⟨fun {z w} hzw ↦ by
      have hn : eisensteinNorm z * eisensteinNorm w = 0 := by
        rw [← eisensteinNorm_mul, hzw, eisensteinNorm_zero]
      exact (mul_eq_zero.mp hn).imp (eisensteinNorm_eq_zero_iff z).mp
        (eisensteinNorm_eq_zero_iff w).mp⟩
  exact NoZeroDivisors.to_isDomain EisensteinInt

/-- The ring of Eisenstein integers $\mathbb{Z}[\omega]$ has characteristic zero. -/
theorem charZero_eisensteinInt : CharZero EisensteinInt := inferInstance

end EisensteinInt

namespace WeierstrassCurve

/-! ### Normalized Eisenstein complex multiplication at $j = 0$ -/

section EisensteinCM

variable {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsShortNF]

private theorem smul_eq_self_of_sq_add_self_add_one (ha₄ : W.a₄ = 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    VariableChange.scaleHom (cubeRootUnityUnit hζ) • W = W := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ6 : ζ ^ 6 = 1 := by
    calc ζ ^ 6 = (ζ ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hζ3, one_pow]
  ext <;> simp [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, a₂_of_isShortNF, ha₄, hζ6]

variable [W.IsElliptic]

private noncomputable def cubeRootUnityHom (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Hom W W :=
  Hom.ofIsogeny (variableChangeIsogeny _ (W.smul_eq_self_of_sq_add_self_add_one ha₄ hζ))

omit [W.IsElliptic] in
private theorem pullbackDifferential_cubeRootUnityHom_invariantDifferential (ha₄ : W.a₄ = 0)
    {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (W.cubeRootUnityHom ha₄ hζ).pullbackDifferential (Affine.invariantDifferential W) =
      ζ • Affine.invariantDifferential W := by
  rw [cubeRootUnityHom, Hom.pullbackDifferential_ofIsogeny,
    pullbackDifferential_variableChangeIsogeny_invariantDifferential, VariableChange.scaleHom_u,
    coe_cubeRootUnityUnit]

private theorem three_ne_zero_of_isShortNF_of_a₄_eq_zero (ha₄ : W.a₄ = 0) : (3 : K) ≠ 0 := by
  intro h3
  have hΔ := W.isUnit_Δ.ne_zero
  rw [Δ_of_isShortNF, ha₄] at hΔ
  exact hΔ (by linear_combination -144 * W.a₆ ^ 2 * h3)

private theorem cubeRootUnityHom_pow_three (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    W.cubeRootUnityHom ha₄ hζ ^ 3 = 1 := by
  have hC : VariableChange.scaleHom (cubeRootUnityUnit hζ) *
      (VariableChange.scaleHom (cubeRootUnityUnit hζ) *
        VariableChange.scaleHom (cubeRootUnityUnit hζ)) = 1 := by
    rw [← map_mul, ← map_mul]
    have hu : cubeRootUnityUnit hζ * (cubeRootUnityUnit hζ * cubeRootUnityUnit hζ) = 1 := by
      ext
      simp only [Units.val_mul, Units.val_one, coe_cubeRootUnityUnit]
      linear_combination (ζ - 1) * hζ
    rw [hu, map_one]
  rw [pow_three, cubeRootUnityHom, Hom.mul_def, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny,
    Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp, variableChangeIsogeny_comp,
    Hom.one_def, Hom.id_def]
  congr 1
  convert variableChangeIsogeny_one (one_smul _ W) using 2

private theorem cubeRootUnityHom_ne_one (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    W.cubeRootUnityHom ha₄ hζ ≠ 1 := by
  intro h1
  have hdiff := congrArg
    (fun f : Hom W W ↦ f.pullbackDifferential (Affine.invariantDifferential W)) h1
  rw [pullbackDifferential_cubeRootUnityHom_invariantDifferential, Hom.one_def,
    Hom.pullbackDifferential_id, LinearMap.id_apply] at hdiff
  have hsub : (ζ - 1) • Affine.invariantDifferential W = 0 := by
    rw [sub_smul, one_smul, hdiff, sub_self]
  have hζ1 : ζ = 1 :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (Affine.invariantDifferential_ne_zero W))
  exact W.three_ne_zero_of_isShortNF_of_a₄_eq_zero ha₄ (by rw [hζ1] at hζ; linear_combination hζ)

private theorem cubeRootUnityHom_sq_add_self_add_one (ha₄ : W.a₄ = 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    W.cubeRootUnityHom ha₄ hζ ^ 2 + W.cubeRootUnityHom ha₄ hζ + 1 = 0 := by
  set φ := W.cubeRootUnityHom ha₄ hζ
  have hmul : (φ - 1) * (φ ^ 2 + φ + 1) = 0 := by
    have hcomm : (φ - 1) * (φ ^ 2 + φ + 1) = φ ^ 3 - 1 := by noncomm_ring
    rw [hcomm, W.cubeRootUnityHom_pow_three ha₄ hζ, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (W.cubeRootUnityHom_ne_one ha₄ hζ))

private noncomputable def eisensteinIntHom (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    EisensteinInt →+* Hom W W :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1)
    ⟨W.cubeRootUnityHom ha₄ hζ, by
      rw [neg_one_smul, neg_one_smul, ← sq, ← neg_add_rev]
      exact eq_neg_of_add_eq_zero_left
        ((add_assoc _ _ _).symm.trans (W.cubeRootUnityHom_sq_add_self_add_one ha₄ hζ))⟩).toRingHom

private theorem eisensteinIntHom_apply (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (z : EisensteinInt) :
    W.eisensteinIntHom ha₄ hζ z = z.re + z.im * W.cubeRootUnityHom ha₄ hζ := by
  simp [eisensteinIntHom, zsmul_eq_mul]

private theorem eisensteinIntHom_injective (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Function.Injective (W.eisensteinIntHom ha₄ hζ) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hnorm : W.eisensteinIntHom ha₄ hζ (z * star z) = 0 := by rw [map_mul, hz, zero_mul]
  have hcast : algebraMap ℤ EisensteinInt z.norm = (z.norm : EisensteinInt) := by
    rw [Algebra.algebraMap_eq_smul_one, zsmul_one]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hcast, map_intCast, Int.cast_eq_zero]
    at hnorm
  have h0 : EisensteinInt.eisensteinNorm z = 0 := by
    rw [EisensteinInt.eisensteinNorm_def, QuadraticAlgebra.norm_def] at *
    linarith
  exact (EisensteinInt.eisensteinNorm_eq_zero_iff z).mp h0

/-- Normalized complex multiplication by the Eisenstein integers $\mathbb{Z}[\omega]$ on an
elliptic short Weierstrass curve $W : y^2 = x^3 + a_6$ over a field $K$ containing a root $\zeta$
of $\zeta^2 + \zeta + 1 = 0$, sending $\omega$ to the degree-one scaling endomorphism attached to
$S(\zeta) = (\zeta, 0, 0, 0)$. -/
noncomputable def eisensteinIntCMAction (ha₄ : W.a₄ = 0) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    TauCeti.CMAction EisensteinInt W :=
  ⟨W.eisensteinIntHom ha₄ hζ, W.eisensteinIntHom_injective ha₄ hζ⟩

private theorem eisensteinIntCMAction_omega (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    W.eisensteinIntCMAction ha₄ ζ hζ QuadraticAlgebra.omega = W.cubeRootUnityHom ha₄ hζ := by
  rw [eisensteinIntCMAction, TauCeti.CMAction.coe_mk, eisensteinIntHom_apply]; simp

omit [W.IsElliptic] in
private theorem cubeRootUnityHom_mk_C_X (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (W.cubeRootUnityHom ha₄ hζ).toNonUnitalAlgHom (Affine.CoordinateRing.mk W (C X)) =
      algebraMap K W.FunctionField ζ * Affine.genericX W := by
  have hζ2_inv : (ζ ^ 2)⁻¹ = ζ := inv_eq_of_mul_eq_one_right (by linear_combination (ζ - 1) * hζ)
  simp [cubeRootUnityHom, Affine.CoordinateRing.mk, VariableChange.inv_def, ← map_pow, hζ2_inv,
    Affine.genericX_def, ← IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField]

omit [W.IsElliptic] in
private theorem cubeRootUnityHom_mk_Y (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (W.cubeRootUnityHom ha₄ hζ).toNonUnitalAlgHom (Affine.CoordinateRing.mk W Y) =
      Affine.genericY W := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  simp [cubeRootUnityHom, Affine.CoordinateRing.mk, VariableChange.inv_def, ← map_pow, hζ3,
    Affine.genericY_def]

/-- Under `eisensteinIntCMAction`, $\omega \in \mathbb{Z}[\omega]$ pulls $x$ back to $\zeta x$. -/
theorem eisensteinIntCMAction_omega_mk_C_X (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (W.eisensteinIntCMAction ha₄ ζ hζ QuadraticAlgebra.omega).toNonUnitalAlgHom
      (Affine.CoordinateRing.mk W (C X)) = algebraMap K W.FunctionField ζ * Affine.genericX W := by
  rw [eisensteinIntCMAction_omega, cubeRootUnityHom_mk_C_X]

/-- Under `eisensteinIntCMAction`, $\omega \in \mathbb{Z}[\omega]$ pulls $y$ back to $y$. -/
theorem eisensteinIntCMAction_omega_mk_Y (ha₄ : W.a₄ = 0) {ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (W.eisensteinIntCMAction ha₄ ζ hζ QuadraticAlgebra.omega).toNonUnitalAlgHom
      (Affine.CoordinateRing.mk W Y) = Affine.genericY W := by
  rw [eisensteinIntCMAction_omega, cubeRootUnityHom_mk_Y]

/-- Normalized differential pullback for Eisenstein complex multiplication: every
$z = a + b\omega \in \mathbb{Z}[\omega]$ pulls the invariant differential $\omega_W$ back to
$(a + b\zeta)\,\omega_W$. -/
theorem pullbackDifferential_eisensteinIntCMAction_invariantDifferential (ha₄ : W.a₄ = 0) {ζ : K}
    (hζ : ζ ^ 2 + ζ + 1 = 0) (z : EisensteinInt) :
    (W.eisensteinIntCMAction ha₄ ζ hζ z).pullbackDifferential (Affine.invariantDifferential W) =
      ((z.re : K) + z.im * ζ) • Affine.invariantDifferential W := by
  have hz : W.eisensteinIntCMAction ha₄ ζ hζ z =
      z.re • Hom.id W + z.im • W.cubeRootUnityHom ha₄ hζ := by
    rw [eisensteinIntCMAction, TauCeti.CMAction.coe_mk, eisensteinIntHom_apply, ← Hom.one_def,
      zsmul_eq_mul, zsmul_eq_mul, mul_one]
  rw [hz, Hom.pullbackDifferential_add_invariantDifferential,
    Hom.pullbackDifferential_zsmul_id_invariantDifferential,
    Hom.pullbackDifferential_zsmul_invariantDifferential,
    pullbackDifferential_cubeRootUnityHom_invariantDifferential]
  simp [add_smul, mul_smul, Int.cast_smul_eq_zsmul]

/-- Every elliptic short Weierstrass curve $W : y^2 = x^3 + a_6$ over any field $K$ has geometric
complex multiplication: its endomorphism ring over a separable closure $K^{\mathrm{sep}}$ strictly
contains $\mathbb{Z}$. -/
theorem hasGeometricCM_of_a₄_eq_zero (ha₄ : W.a₄ = 0) : W.HasGeometricCM := by
  set L := SeparableClosure K
  have h3 : (3 : K) ≠ 0 := W.three_ne_zero_of_isShortNF_of_a₄_eq_zero ha₄
  have h3L : (3 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap K L) 3]; exact (_root_.map_ne_zero _).mpr h3
  set q : L[X] := C 1 * X ^ 2 + C 1 * X + C 1
  have hdisc : discrim (1 : L) 1 1 = -3 := by rw [discrim]; ring
  have hsep : q.Separable :=
    separable_quadratic_of_isUnit_discrim (hdisc ▸ isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr h3L))
  have hdeg : q.degree ≠ 0 := by rw [degree_quadratic one_ne_zero]; norm_num
  obtain ⟨ζ, hζ⟩ := IsSepClosed.exists_root q hdeg hsep
  have hζ0 : ζ ^ 2 + ζ + 1 = 0 := by simpa [q] using hζ
  rw [hasGeometricCM_iff]
  refine ⟨(W.map (algebraMap K L)).eisensteinIntCMAction (by simp [ha₄]) ζ hζ0
    QuadraticAlgebra.omega, (TauCeti.CMAction.apply_mem_range_intCast_iff _).not.mpr ?_⟩
  rintro ⟨n, hn⟩
  simpa using congrArg QuadraticAlgebra.im hn

end EisensteinCM

section EisensteinCMWitnesses

/-- Concrete witness over $\mathbb{Q}$: the short Weierstrass curve $y^2 = x^3 + 1$ is elliptic
($\Delta = -432 \ne 0$) and has geometric complex multiplication. -/
theorem hasGeometricCM_shortCurve_zero_one_rat :
    ∃ hE : (shortCurve (0 : ℚ) 1).IsElliptic,
      @HasGeometricCM ℚ _ (shortCurve (0 : ℚ) 1) hE := by
  have hE : (shortCurve (0 : ℚ) 1).IsElliptic := by
    rw [isElliptic_iff, Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆, isUnit_iff_ne_zero]
    norm_num
  exact ⟨hE, hasGeometricCM_of_a₄_eq_zero (shortCurve (0 : ℚ) 1).toAffine
    (shortCurve_a₄ (0 : ℚ) 1)⟩

end EisensteinCMWitnesses

end WeierstrassCurve

end
