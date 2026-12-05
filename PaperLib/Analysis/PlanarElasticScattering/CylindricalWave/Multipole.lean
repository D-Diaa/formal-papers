module

public import PaperLib.Analysis.PlanarElasticScattering.CylindricalWave.WeberBessel
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cylindrical Multipole Potentials and the Two-Dimensional Helmholtz Equation

Unit polar phasors `Elasticity.polarPhasor`, general cylindrical multipole potentials
`Elasticity.cylindricalMultipole`, regular and outgoing Helmholtz multipoles
`Elasticity.regularHelmholtzMultipole` and `Elasticity.outgoingHelmholtzMultipole`, their explicit
radial-tangential Fréchet derivatives, `C^∞` smoothness, and the two-dimensional Helmholtz equation
on `EuclideanSpace ℝ (Fin 2) \ {0}`.

## Main declarations

* `Elasticity.polarPhasor`, `Elasticity.cylindricalMultipole`,
  `Elasticity.regularHelmholtzMultipole`, `Elasticity.outgoingHelmholtzMultipole`: polar phasor and
  cylindrical multipole potentials on `EuclideanSpace ℝ (Fin 2)`.
* `Elasticity.norm_polarPhasor`, `Elasticity.polarPhasor_ne_zero`, `Elasticity.star_polarPhasor`,
  `Elasticity.hasFDerivAt_cylindricalMultipole`, `Elasticity.fderiv_cylindricalMultipole_apply`,
  `Elasticity.contDiffAt_cylindricalMultipole`: modulus, conjugation, Fréchet derivatives, and
  `C^m` smoothness on `ℝ^2 \ {0}`.
* `Elasticity.second_partials_cylindricalMultipole_add_sq_eq_zero`,
  `Elasticity.laplacian_cylindricalMultipole_add_sq_eq_zero`,
  `Elasticity.contDiffAt_regularHelmholtzMultipole`,
  `Elasticity.second_partials_regularHelmholtzMultipole_add_sq_eq_zero`,
  `Elasticity.laplacian_regularHelmholtzMultipole_add_sq_eq_zero`,
  `Elasticity.contDiffAt_outgoingHelmholtzMultipole`,
  `Elasticity.second_partials_outgoingHelmholtzMultipole_add_sq_eq_zero`,
  `Elasticity.laplacian_outgoingHelmholtzMultipole_add_sq_eq_zero`: coordinate second-partial and
  Laplacian (`Δ`) forms of the 2D Helmholtz equation.
-/

public section

noncomputable section

open Filter Set Laplacian InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

private lemma contDiffAt_zpow_of_ne_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedField F] [NormedAlgebra 𝕜 F]
    {m : WithTop ℕ∞} {f : E → F} {x : E} (hf : ContDiffAt 𝕜 m f x) (hx : f x ≠ 0) (n : ℤ) :
    ContDiffAt 𝕜 m (fun y ↦ (f y) ^ n) x := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact (hf.pow k).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; rw [zpow_natCast])
  · exact ((hf.pow k).fun_inv (pow_ne_zero k hx)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp; rw [zpow_neg, zpow_natCast])

private lemma real_ofReal_deriv_comp (f : ℝ → ℝ) (x : ℝ) (hf : DifferentiableAt ℝ f x) :
    deriv (fun y : ℝ ↦ (f y : ℂ)) x = ((deriv f x : ℝ) : ℂ) :=
  ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).deriv

/-! ### Cylindrical Multipole Potentials and the Two-Dimensional Helmholtz Equation -/

namespace Elasticity

/-- Unit polar phasor `e^{i θ(x)} = (x_0 + i x_1) / ‖x‖` on `EuclideanSpace ℝ (Fin 2) \ {0}`,
extended by `0` at the origin. -/
def polarPhasor (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if x = 0 then 0 else ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ)

/-- Definitional unfolding of `polarPhasor`. -/
lemma polarPhasor_def (x : EuclideanSpace ℝ (Fin 2)) :
    polarPhasor x = if x = 0 then 0 else ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ) := by rfl

/-- At the origin, `polarPhasor 0 = 0`. -/
@[simp, grind =] theorem polarPhasor_zero : polarPhasor 0 = 0 := by simp [polarPhasor]

/-- Explicit formula for `polarPhasor x` at a nonzero point `x ≠ 0`. -/
lemma polarPhasor_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    polarPhasor x = ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (‖x‖ : ℂ) := by
  rw [polarPhasor, ite_eq_right hx]

/-- Cylindrical multipole scalar potential `Z(‖x‖) (polarPhasor x)^n` on `ℝ^2`. -/
def cylindricalMultipole (Z : ℝ → ℂ) (n : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Z ‖x‖ * (polarPhasor x) ^ n

/-- Definitional unfolding of `cylindricalMultipole`. -/
lemma cylindricalMultipole_def (Z : ℝ → ℂ) (n : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    cylindricalMultipole Z n x = Z ‖x‖ * (polarPhasor x) ^ n := by rfl

/-- Evaluation of `cylindricalMultipole Z n x` as `Z ‖x‖ * (polarPhasor x) ^ n`. -/
@[simp, grind =] theorem cylindricalMultipole_apply (Z : ℝ → ℂ) (n : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    cylindricalMultipole Z n x = Z ‖x‖ * (polarPhasor x) ^ n := by rfl

/-- Regular cylindrical Helmholtz multipole potential `J_n(k ‖x‖) (polarPhasor x)^n`. -/
def regularHelmholtzMultipole (n : ℤ) (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  cylindricalMultipole (fun r ↦ (Real.besselJ n (k * r) : ℂ)) n x

/-- Definitional unfolding of `regularHelmholtzMultipole`. -/
lemma regularHelmholtzMultipole_def (n : ℤ) (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    regularHelmholtzMultipole n k x =
      cylindricalMultipole (fun r ↦ (Real.besselJ n (k * r) : ℂ)) n x := by rfl

/-- Outgoing cylindrical Helmholtz multipole potential `H_n^{(1)}(k ‖x‖) (polarPhasor x)^n`. -/
def outgoingHelmholtzMultipole (n : ℤ) (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  cylindricalMultipole (fun r ↦ Complex.hankelH1Int n (k * r)) n x

/-- Definitional unfolding of `outgoingHelmholtzMultipole`. -/
lemma outgoingHelmholtzMultipole_def (n : ℤ) (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    outgoingHelmholtzMultipole n k x =
      cylindricalMultipole (fun r ↦ Complex.hankelH1Int n (k * r)) n x := by rfl

private def toComplexCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (EuclideanSpace.proj 0)) +
    Complex.I • (Complex.ofRealCLM.comp (EuclideanSpace.proj 1))

private def perpCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  -(ContinuousLinearMap.smulRight (EuclideanSpace.proj 1) (EuclideanSpace.single 0 (1 : ℝ))) +
    ContinuousLinearMap.smulRight (EuclideanSpace.proj 0) (EuclideanSpace.single 1 (1 : ℝ))

private lemma norm_toComplexCLM (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplexCLM x‖ = ‖x‖ := by
  have hsq : ‖toComplexCLM x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [show toComplexCLM x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I by simp [toComplexCLM, mul_comm],
      ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    simp
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

/-- For `x ≠ 0`, `polarPhasor x` has unit modulus `‖polarPhasor x‖ = 1`. -/
@[simp, grind =] theorem norm_polarPhasor {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ‖polarPhasor x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [polarPhasor, ite_eq_right hx, show (x 0 : ℂ) + Complex.I * (x 1 : ℂ) = toComplexCLM x by
    simp [toComplexCLM], norm_div, norm_toComplexCLM, Complex.norm_real,
    Real.norm_of_nonneg hpos.le, div_self hpos.ne']

/-- For `x ≠ 0`, `polarPhasor x ≠ 0`. -/
theorem polarPhasor_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) : polarPhasor x ≠ 0 := by
  intro h0; have := norm_polarPhasor hx; simp [h0] at this

/-- Complex conjugate of `polarPhasor x` equals `(polarPhasor x)⁻¹`. -/
@[simp, grind =] theorem star_polarPhasor (x : EuclideanSpace ℝ (Fin 2)) :
    star (polarPhasor x) = (polarPhasor x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · refine eq_inv_of_mul_eq_one_left ?_
    change starRingEnd ℂ (polarPhasor x) * polarPhasor x = 1
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_polarPhasor hx, one_pow,
      Complex.ofReal_one]

private lemma hasFDerivAt_norm_euclidean {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) ((‖x‖)⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hd := (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by dsimp; exact (Real.sqrt_sq (norm_nonneg y)).symm)).congr_fderiv
    ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, Real.sqrt_sq hpos.le, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hpos.ne']

private lemma hasFDerivAt_polarPhasor {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt polarPhasor
      ((Complex.I * polarPhasor x / (‖x‖ ^ 2 : ℂ)) •
        (Complex.ofRealCLM.comp (innerSL ℝ (perpCLM x)))) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_c : ((‖x‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦ toComplexCLM y * ((‖y‖ : ℂ))⁻¹) =ᶠ[𝓝 x]
      polarPhasor := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [polarPhasor, hy, toComplexCLM, div_eq_mul_inv]
  have hd_inv_r : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (‖y‖)⁻¹)
      (-((‖x‖ ^ 2)⁻¹ • ((‖x‖)⁻¹ • innerSL ℝ x))) x :=
    ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x (hasFDerivAt_norm_euclidean hx)).congr_fderiv
      (by ext v; simp [mul_comm])
  have hd_inv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((‖y‖ : ℂ))⁻¹)
      (Complex.ofRealCLM.comp (-((‖x‖ ^ 2)⁻¹ • ((‖x‖)⁻¹ • innerSL ℝ x)))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x hd_inv_r).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp)
  refine ((toComplexCLM.hasFDerivAt.mul hd_inv).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  ext v
  have hnorm_r : (‖x‖ : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by
    exact_mod_cast (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp :
      ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2)
  have hinner_x : ⟪x, v⟫ = x 0 * v 0 + x 1 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hinner_p : ⟪perpCLM x, v⟫ = -(x 1) * v 0 + x 0 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [perpCLM, mul_comm]
  have htc (w : EuclideanSpace ℝ (Fin 2)) :
      toComplexCLM w = (w 0 : ℂ) + Complex.I * (w 1 : ℂ) := by simp [toComplexCLM]
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, polarPhasor, ite_eq_right hx, hinner_x, hinner_p, map_neg,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_neg, htc]
  field_simp [hnorm_c]; rw [hnorm_r]
  linear_combination ((x 1 : ℂ) ^ 2 * (v 0 : ℂ) - (x 0 : ℂ) * (x 1 : ℂ) * (v 1 : ℂ)) *
    Complex.I_sq

private lemma hasFDerivAt_polarPhasor_zpow (n : ℤ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (polarPhasor y) ^ n)
      (((Complex.I * (n : ℂ) * (polarPhasor x) ^ n) / (‖x‖ ^ 2 : ℂ)) •
        (Complex.ofRealCLM.comp (innerSL ℝ (perpCLM x)))) x := by
  have hp_ne : polarPhasor x ≠ 0 := polarPhasor_ne_zero hx
  have hd := ((hasDerivAt_zpow n (polarPhasor x) (Or.inl hp_ne)).hasFDerivAt.restrictScalars ℝ)
    |>.comp x (hasFDerivAt_polarPhasor hx)
  refine hd.congr_fderiv ?_
  ext v
  have hp_pow : polarPhasor x * (polarPhasor x) ^ (n - 1) = (polarPhasor x) ^ n := by
    conv_rhs => rw [show n = 1 + (n - 1) by omega, zpow_add₀ hp_ne, zpow_one]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply]
  linear_combination (Complex.I * (n : ℂ) * (⟪perpCLM x, v⟫ : ℂ) / (‖x‖ ^ 2 : ℂ)) * hp_pow

/-- Explicit Fréchet derivative of `cylindricalMultipole Z n` at `x ≠ 0` decomposed into radial and
tangential components. -/
theorem hasFDerivAt_cylindricalMultipole {Z : ℝ → ℂ} {Z' : ℂ} (n : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hZ : HasDerivAt Z Z' ‖x‖) :
    HasFDerivAt (cylindricalMultipole Z n)
      (((Z' * (polarPhasor x) ^ n) / (‖x‖ : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ x)) +
        ((Complex.I * (n : ℂ) * cylindricalMultipole Z n x) / (‖x‖ ^ 2 : ℂ)) •
          (Complex.ofRealCLM.comp (innerSL ℝ (EuclideanSpace.single 1 (x 0) -
            EuclideanSpace.single 0 (x 1))))) x := by
  have hnorm_c : ((‖x‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hx).ne'
  have hd := (hZ.hasFDerivAt.comp x (hasFDerivAt_norm_euclidean hx)).mul
    (hasFDerivAt_polarPhasor_zpow n hx)
  rw [← show perpCLM x = EuclideanSpace.single 1 (x 0) - EuclideanSpace.single 0 (x 1) by
    ext i; fin_cases i <;> simp [perpCLM]]
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, cylindricalMultipole, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_inv]
  field_simp [hnorm_c]; ring

/-- Directional Fréchet derivative evaluation for `cylindricalMultipole Z n` at `x ≠ 0`. -/
theorem fderiv_cylindricalMultipole_apply {Z : ℝ → ℂ} (n : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hZ : DifferentiableAt ℝ Z ‖x‖)
    (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (cylindricalMultipole Z n) x v =
      (deriv Z ‖x‖ / (‖x‖ : ℂ)) * (((x 0 * v 0 + x 1 * v 1 : ℝ) : ℂ)) * (polarPhasor x) ^ n +
        (Complex.I * (n : ℂ) / (‖x‖ ^ 2 : ℂ)) * (((-(x 1) * v 0 + x 0 * v 1 : ℝ) : ℂ)) *
          cylindricalMultipole Z n x := by
  rw [(hasFDerivAt_cylindricalMultipole n hx hZ.hasDerivAt).fderiv]
  have hx_v : ⟪x, v⟫ = x 0 * v 0 + x 1 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hp_v : ⟪EuclideanSpace.single 1 (x 0) - EuclideanSpace.single 0 (x 1), v⟫ =
      -(x 1) * v 0 + x 0 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm, sub_eq_add_neg, add_comm]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, hx_v, hp_v]; ring

private lemma contDiffAt_polarPhasor {m : WithTop ℕ∞} {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ m polarPhasor x := by
  have hnorm_c : ((‖x‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hx).ne'
  have hev : polarPhasor =ᶠ[𝓝 x]
      fun y : EuclideanSpace ℝ (Fin 2) ↦ toComplexCLM y * ((‖y‖ : ℂ))⁻¹ := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [polarPhasor, hy, toComplexCLM, div_eq_mul_inv]
  exact ((toComplexCLM.contDiff.contDiffAt (x := x)).mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_norm ℝ hx)).inv hnorm_c))
    |>.congr_of_eventuallyEq hev

/-- If `Z` is `C^m` at `‖x‖` with `x ≠ 0`, then `cylindricalMultipole Z n` is `C^m` at `x`. -/
theorem contDiffAt_cylindricalMultipole {m : WithTop ℕ∞} {Z : ℝ → ℂ} (n : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hZ : ContDiffAt ℝ m Z ‖x‖) :
    ContDiffAt ℝ m (cylindricalMultipole Z n) x :=
  (hZ.comp x (contDiffAt_norm ℝ hx)).mul
    (contDiffAt_zpow_of_ne_zero (contDiffAt_polarPhasor hx) (polarPhasor_ne_zero hx) n)

private lemma second_partials_cylindricalMultipole_eq {Z : ℝ → ℂ} (n : ℤ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hZ : ContDiffAt ℝ 2 Z ‖x‖) :
    fderiv ℝ (fun y ↦ fderiv ℝ (cylindricalMultipole Z n) y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ fderiv ℝ (cylindricalMultipole Z n) y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) =
      (deriv (deriv Z) ‖x‖ + deriv Z ‖x‖ / (‖x‖ : ℂ) -
        ((n : ℂ) ^ 2 / (‖x‖ ^ 2 : ℂ)) * Z ‖x‖) * (polarPhasor x) ^ n := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_c : ((‖x‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  let G1 : ℝ → ℂ := fun r ↦ deriv Z r * ((r⁻¹ : ℝ) : ℂ)
  let G2 : ℝ → ℂ := fun r ↦ Complex.I * (n : ℂ) * Z r * (((r ^ 2)⁻¹ : ℝ) : ℂ)
  have hdZ1 : HasDerivAt Z (deriv Z ‖x‖) ‖x‖ := (hZ.differentiableAt (by norm_num)).hasDerivAt
  have hdZ2 : HasDerivAt (deriv Z) (deriv (deriv Z) ‖x‖) ‖x‖ :=
    ((hZ.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hr_inv1 : HasDerivAt (fun r : ℝ ↦ ((r⁻¹ : ℝ) : ℂ)) (((-(‖x‖ ^ 2)⁻¹ : ℝ) : ℂ)) ‖x‖ :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ‖x‖ (hasDerivAt_inv hpos.ne')).congr_deriv rfl
  have hr_inv2 : HasDerivAt (fun r : ℝ ↦ (((r ^ 2)⁻¹ : ℝ) : ℂ))
      (((-(2 * ‖x‖) / (‖x‖ ^ 2) ^ 2 : ℝ) : ℂ)) ‖x‖ := by
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ‖x‖) ‖x‖ := by simpa using hasDerivAt_pow 2 ‖x‖
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt ‖x‖
      ((hp.inv (pow_ne_zero 2 hpos.ne')).congr_deriv rfl)).congr_deriv rfl
  have hG1 : HasDerivAt G1 (deriv (deriv Z) ‖x‖ / (‖x‖ : ℂ) - deriv Z ‖x‖ / (‖x‖ : ℂ) ^ 2) ‖x‖ :=
    (hdZ2.mul hr_inv1).congr_deriv (by push_cast; field_simp [hnorm_c]; ring)
  have hG2 : HasDerivAt G2
      (Complex.I * (n : ℂ) * deriv Z ‖x‖ / (‖x‖ : ℂ) ^ 2 -
        2 * Complex.I * (n : ℂ) * Z ‖x‖ / (‖x‖ : ℂ) ^ 3) ‖x‖ :=
    ((hdZ1.const_mul (Complex.I * (n : ℂ))).mul hr_inv2).congr_deriv
      (by push_cast; field_simp [hnorm_c]; ring)
  have hev_Z : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ Z ‖y‖ := by
    filter_upwards [(continuous_norm.continuousAt (x := x)).eventually (hZ.eventually (by simp))]
      with y hy using hy.differentiableAt (by norm_num)
  have hdir (v : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun y ↦ fderiv ℝ (cylindricalMultipole Z n) y v) x v =
        (fderiv ℝ (cylindricalMultipole G1 n) x v) * (((x 0 * v 0 + x 1 * v 1 : ℝ) : ℂ)) +
        (cylindricalMultipole G1 n x) * (((v 0 * v 0 + v 1 * v 1 : ℝ) : ℂ)) +
        (fderiv ℝ (cylindricalMultipole G2 n) x v) * (((-(x 1) * v 0 + x 0 * v 1 : ℝ) : ℂ)) +
        (cylindricalMultipole G2 n x) * (((-(v 1) * v 0 + v 0 * v 1 : ℝ) : ℂ)) := by
    have hev_fv : (fun y ↦ fderiv ℝ (cylindricalMultipole Z n) y v) =ᶠ[𝓝 x]
        (((cylindricalMultipole G1 n) * fun y ↦ (((y 0 * v 0 + y 1 * v 1 : ℝ) : ℂ))) +
          (cylindricalMultipole G2 n) * fun y ↦ (((-(y 1) * v 0 + y 0 * v 1 : ℝ) : ℂ))) := by
      filter_upwards [eventually_ne_nhds hx, hev_Z] with y hy hZy
      dsimp only [Pi.add_apply, Pi.mul_apply]
      rw [fderiv_cylindricalMultipole_apply n hy hZy v]
      dsimp only [G1, G2, cylindricalMultipole]; push_cast; ring
    let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((v 0) • EuclideanSpace.proj 0 + (v 1) • EuclideanSpace.proj 1)
    let L2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (-(v 0) • EuclideanSpace.proj 1 + (v 1) • EuclideanSpace.proj 0)
    have hL1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (((y 0 * v 0 + y 1 * v 1 : ℝ) : ℂ))) = L1 := by
      ext y; simp [L1, mul_comm]
    have hL2 :
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (((-(y 1) * v 0 + y 0 * v 1 : ℝ) : ℂ))) = L2 := by
      ext y; simp [L2, mul_comm]
    rw [hL1, hL2] at hev_fv
    have hdA := hasFDerivAt_cylindricalMultipole n hx hG1
    have hdB := hasFDerivAt_cylindricalMultipole n hx hG2
    have hdf := ((hdA.mul L1.hasFDerivAt).add (hdB.mul L2.hasFDerivAt)).congr_of_eventuallyEq hev_fv
    rw [hdf.fderiv, hdA.fderiv, hdB.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, L1, L2]
    push_cast; ring
  rw [hdir (EuclideanSpace.single 0 1), hdir (EuclideanSpace.single 1 1),
    fderiv_cylindricalMultipole_apply n hx hG1.differentiableAt,
    fderiv_cylindricalMultipole_apply n hx hG2.differentiableAt,
    fderiv_cylindricalMultipole_apply n hx hG1.differentiableAt,
    fderiv_cylindricalMultipole_apply n hx hG2.differentiableAt, hG1.deriv, hG2.deriv]
  have hnorm_r : (‖x‖ : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by
    exact_mod_cast (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp :
      ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2)
  simp only [PiLp.single_apply, ite_true, Fin.isValue, zero_ne_one, one_ne_zero,
    ite_false, cylindricalMultipole, G1, G2]
  push_cast; field_simp [hnorm_c]; rw [hnorm_r]
  linear_combination
    (polarPhasor x ^ n * (n : ℂ) ^ 2 * Z ‖x‖ * ((x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2)) * Complex.I_sq

private lemma laplacian_eq_second_partials {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single 1 1)) x
          (EuclideanSpace.single 1 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heval (v : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun y ↦ fderiv ℝ f y v) x v = (fderiv ℝ (fderiv ℝ f) x v) v := by
    rw [fderiv_clm_apply hdf (differentiableAt_const v)]; simp
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply, heval]

/-- **Two-dimensional Helmholtz equation (coordinate partial form)** for a general cylindrical
multipole `Z(‖x‖) e^{i n θ(x)}` whose radial profile satisfies the scaled Bessel equation. -/
theorem second_partials_cylindricalMultipole_add_sq_eq_zero {Z : ℝ → ℂ} (n : ℤ) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hZ : ContDiffAt ℝ 2 Z ‖x‖)
    (hode : (‖x‖ ^ 2 : ℂ) * deriv (deriv Z) ‖x‖ + (‖x‖ : ℂ) * deriv Z ‖x‖ +
      ((k ^ 2 * ‖x‖ ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) * Z ‖x‖ = 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ (cylindricalMultipole Z n) y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ fderiv ℝ (cylindricalMultipole Z n) y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) +
      (k ^ 2 : ℂ) * cylindricalMultipole Z n x = 0 := by
  have hnorm_c : ((‖x‖ : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hx).ne'
  rw [second_partials_cylindricalMultipole_eq n hx hZ, cylindricalMultipole]
  push_cast at hode ⊢; field_simp [hnorm_c]; linear_combination (polarPhasor x) ^ n * hode

/-- **Two-dimensional Helmholtz equation (`Δ` form)** for a general cylindrical multipole
`Z(‖x‖) e^{i n θ(x)}` whose radial profile satisfies the scaled Bessel equation at `‖x‖`. -/
theorem laplacian_cylindricalMultipole_add_sq_eq_zero {Z : ℝ → ℂ} (n : ℤ) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) (hZ : ContDiffAt ℝ 2 Z ‖x‖)
    (hode : (‖x‖ ^ 2 : ℂ) * deriv (deriv Z) ‖x‖ + (‖x‖ : ℂ) * deriv Z ‖x‖ +
      ((k ^ 2 * ‖x‖ ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) * Z ‖x‖ = 0) :
    Δ (cylindricalMultipole Z n) x + (k ^ 2 : ℂ) * cylindricalMultipole Z n x = 0 := by
  rw [laplacian_eq_second_partials (contDiffAt_cylindricalMultipole n hx hZ)]
  exact second_partials_cylindricalMultipole_add_sq_eq_zero n k hx hZ hode

private lemma scaled_bessel_ode {F : ℝ → ℂ} (n : ℤ) (k : ℝ) {r : ℝ}
    (hF : ContDiffAt ℝ 2 F (k * r))
    (hode : ((k * r : ℝ) : ℂ) ^ 2 * deriv (deriv F) (k * r) + ((k * r : ℝ) : ℂ) * deriv F (k * r) +
      (((k * r : ℝ) : ℂ) ^ 2 - (n : ℂ) ^ 2) * F (k * r) = 0) :
    (r ^ 2 : ℂ) * deriv (deriv (fun s ↦ F (k * s))) r + (r : ℂ) * deriv (fun s ↦ F (k * s)) r +
      ((k ^ 2 * r ^ 2 - (n : ℝ) ^ 2 : ℝ) : ℂ) * F (k * r) = 0 := by
  have hev1 : deriv (fun s ↦ F (k * s)) =ᶠ[𝓝 r] fun s ↦ (k : ℂ) * deriv F (k * s) := by
    filter_upwards [((continuous_const.mul continuous_id).continuousAt (x := r)).eventually
      (hF.eventually (by simp))] with s hs
    exact ((((hs.differentiableAt (by norm_num)).hasDerivAt).scomp s
      ((hasDerivAt_id' s).const_mul k)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv.trans (by simp [Complex.real_smul])
  have hd1_r : deriv (fun s ↦ F (k * s)) r = (k : ℂ) * deriv F (k * r) :=
    ((((hF.differentiableAt (by norm_num)).hasDerivAt).scomp r
      ((hasDerivAt_id' r).const_mul k)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv.trans (by simp [Complex.real_smul])
  have hdF2 : HasDerivAt (deriv F) (deriv (deriv F) (k * r)) (k * r) :=
    ((hF.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hd2_r : deriv (deriv (fun s ↦ F (k * s))) r = (k : ℂ) ^ 2 * deriv (deriv F) (k * r) :=
    (((hdF2.scomp r ((hasDerivAt_id' r).const_mul k)).const_mul (k : ℂ)).congr_of_eventuallyEq
      hev1).deriv.trans (by simp [Complex.real_smul, sq, mul_assoc])
  rw [hd1_r, hd2_r]; push_cast at hode ⊢; linear_combination hode

/-- Smoothness (`C^∞`) of `regularHelmholtzMultipole n k` at every `x ≠ 0`. -/
theorem contDiffAt_regularHelmholtzMultipole (n : ℤ) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (regularHelmholtzMultipole n k) x := by
  change ContDiffAt ℝ ∞ (cylindricalMultipole (fun r ↦ (Real.besselJ n (k * r) : ℂ)) n) x
  exact contDiffAt_cylindricalMultipole n hx
    ((Complex.ofRealCLM.contDiff.comp
      ((Real.contDiff_besselJ_int n).comp (contDiff_const.mul contDiff_id))).contDiffAt)

/-- Coordinate second-partial Helmholtz equation for `regularHelmholtzMultipole n k` at `x ≠ 0`. -/
theorem second_partials_regularHelmholtzMultipole_add_sq_eq_zero (n : ℤ) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ (regularHelmholtzMultipole n k) y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ fderiv ℝ (regularHelmholtzMultipole n k) y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) +
      (k ^ 2 : ℂ) * regularHelmholtzMultipole n k x = 0 := by
  let F : ℝ → ℂ := fun u ↦ (Real.besselJ (n : ℝ) u : ℂ)
  have hF_smooth : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp (Real.contDiff_besselJ_int n)
  have hZ : ContDiffAt ℝ 2 (fun r ↦ F (k * r)) ‖x‖ :=
    ((hF_smooth.comp (contDiff_const.mul contDiff_id)).contDiffAt).of_le (by simp)
  have hF_ode : ((k * ‖x‖ : ℝ) : ℂ) ^ 2 * deriv (deriv F) (k * ‖x‖) +
      ((k * ‖x‖ : ℝ) : ℂ) * deriv F (k * ‖x‖) +
      (((k * ‖x‖ : ℝ) : ℂ) ^ 2 - (n : ℂ) ^ 2) * F (k * ‖x‖) = 0 := by
    have hd1 : deriv F = fun u ↦ ((deriv (Real.besselJ (n : ℝ)) u : ℝ) : ℂ) :=
      funext fun u ↦ real_ofReal_deriv_comp (Real.besselJ (n : ℝ)) u
        (((Real.contDiff_besselJ_int n).contDiffAt (x := u)).differentiableAt (by norm_num))
    have hd2 : deriv (deriv F) (k * ‖x‖) =
        ((deriv (deriv (Real.besselJ (n : ℝ))) (k * ‖x‖) : ℝ) : ℂ) := by
      rw [hd1]
      exact real_ofReal_deriv_comp (deriv (Real.besselJ (n : ℝ))) (k * ‖x‖)
        ((((Real.contDiff_besselJ_int n).contDiffAt (x := k * ‖x‖)).derivWithin (m := 1) (by simp))
          |>.differentiableAt one_ne_zero)
    rw [hd2, hd1]; dsimp only [F]
    have hJc := congrArg Complex.ofReal (Real.sq_mul_deriv_deriv_besselJ_int_add n (k * ‖x‖))
    push_cast at hJc ⊢; linear_combination hJc
  change fderiv ℝ (fun y ↦ fderiv ℝ (cylindricalMultipole (fun r ↦ F (k * r)) n) y _) x _ +
    fderiv ℝ (fun y ↦ fderiv ℝ (cylindricalMultipole (fun r ↦ F (k * r)) n) y _) x _ +
    (k ^ 2 : ℂ) * cylindricalMultipole (fun r ↦ F (k * r)) n x = 0
  exact second_partials_cylindricalMultipole_add_sq_eq_zero n k hx hZ
    (scaled_bessel_ode n k ((hF_smooth.contDiffAt (x := k * ‖x‖)).of_le (by simp)) hF_ode)

/-- **Two-dimensional Helmholtz equation (`Δ` form)** for `regularHelmholtzMultipole n k` at
`x ≠ 0`. -/
theorem laplacian_regularHelmholtzMultipole_add_sq_eq_zero (n : ℤ) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ (regularHelmholtzMultipole n k) x + (k ^ 2 : ℂ) * regularHelmholtzMultipole n k x = 0 := by
  rw [laplacian_eq_second_partials ((contDiffAt_regularHelmholtzMultipole n k hx).of_le (by simp))]
  exact second_partials_regularHelmholtzMultipole_add_sq_eq_zero n k hx

/-- Smoothness (`C^∞`) of `outgoingHelmholtzMultipole n k` at every `x ≠ 0` when `0 < k`. -/
theorem contDiffAt_outgoingHelmholtzMultipole (n : ℤ) {k : ℝ} (hk : 0 < k)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (outgoingHelmholtzMultipole n k) x := by
  change ContDiffAt ℝ ∞ (cylindricalMultipole (fun r ↦ Complex.hankelH1Int n (k * r)) n) x
  exact contDiffAt_cylindricalMultipole n hx
    ((Complex.contDiffAt_hankelH1Int n (mul_pos hk (norm_pos_iff.mpr hx))).comp ‖x‖
      (contDiffAt_const.mul contDiffAt_id))

/-- Coordinate second-partial Helmholtz equation for `outgoingHelmholtzMultipole n k` at `x ≠ 0`
when `0 < k`. -/
theorem second_partials_outgoingHelmholtzMultipole_add_sq_eq_zero (n : ℤ) {k : ℝ} (hk : 0 < k)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    fderiv ℝ (fun y ↦ fderiv ℝ (outgoingHelmholtzMultipole n k) y (EuclideanSpace.single 0 1)) x
        (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun y ↦ fderiv ℝ (outgoingHelmholtzMultipole n k) y (EuclideanSpace.single 1 1)) x
        (EuclideanSpace.single 1 1) +
      (k ^ 2 : ℂ) * outgoingHelmholtzMultipole n k x = 0 := by
  change fderiv ℝ (fun y ↦ fderiv ℝ
      (cylindricalMultipole (fun r ↦ Complex.hankelH1Int n (k * r)) n) y _) x _ +
    fderiv ℝ (fun y ↦ fderiv ℝ
      (cylindricalMultipole (fun r ↦ Complex.hankelH1Int n (k * r)) n) y _) x _ +
    (k ^ 2 : ℂ) * cylindricalMultipole (fun r ↦ Complex.hankelH1Int n (k * r)) n x = 0
  have hkr : 0 < k * ‖x‖ := mul_pos hk (norm_pos_iff.mpr hx)
  have hH2 : ContDiffAt ℝ 2 (Complex.hankelH1Int n) (k * ‖x‖) :=
    (Complex.contDiffAt_hankelH1Int n hkr).of_le (by simp)
  exact second_partials_cylindricalMultipole_add_sq_eq_zero n k hx
    (hH2.comp ‖x‖ (contDiffAt_const.mul contDiffAt_id))
    (scaled_bessel_ode n k hH2 (Complex.sq_mul_deriv_deriv_hankelH1Int_add n hkr))

/-- **Two-dimensional Helmholtz equation (`Δ` form)** for `outgoingHelmholtzMultipole n k` at
`x ≠ 0` when `0 < k`. -/
theorem laplacian_outgoingHelmholtzMultipole_add_sq_eq_zero (n : ℤ) {k : ℝ} (hk : 0 < k)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    Δ (outgoingHelmholtzMultipole n k) x +
      (k ^ 2 : ℂ) * outgoingHelmholtzMultipole n k x = 0 := by
  rw [laplacian_eq_second_partials
    ((contDiffAt_outgoingHelmholtzMultipole n hk hx).of_le (by simp))]
  exact second_partials_outgoingHelmholtzMultipole_add_sq_eq_zero n hk hx

end Elasticity

end
