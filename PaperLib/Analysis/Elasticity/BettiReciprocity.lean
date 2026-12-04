module

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.Orthotropic

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isotropic Hooke Tensor Bridge, Clapeyron's Theorem, and Betti's Reciprocity

Reusable mathematical theory bridging the fourth-order Walpole isotropic tensor algebra
(`Elasticity.isotropicTensor`) to isotropic linear Hooke elasticity (`Elasticity.hookeStress`),
and establishing the Principle of Virtual Work, Clapeyron's theorem, and Betti's reciprocal
theorem on bounded sets of locally finite perimeter via the De Giorgi–Gauss–Green divergence
calculus.

1. **Isotropic Hooke fourth-order tensor bridge**: `Elasticity.hookeIsoTensor`, its minor,
   major, Hooke, and isotropy predicates, exact double-contraction identity with
   `Elasticity.hookeStress`, and specialization of `Elasticity.hookeStoredEnergy`.
2. **Continuum tensor stress field and virtual work**: `Elasticity.tensorStressField`, symmetry
   and $C^1$ regularity for $C^2$ displacements, and the De Giorgi–Gauss–Green Principle of
   Virtual Work (with body forces and in body-force-free equilibrium).
3. **Clapeyron's theorem**: equilibrium stored-energy equality to one-half the boundary traction
   work, and the boundary-split total potential-energy identity.
4. **Betti's reciprocal theorem**: pointwise, volume-integrated, body-force-with-traction, and
   pure-equilibrium boundary reciprocal work identities under major and Hooke symmetry.
5. **Non-vacuous intended-domain witnesses**: positive Clapeyron and Betti witnesses on the open
   unit disk in $\mathbb{R}^2$ (`Metric.ball 0 1`), and a sharp negative witness showing failure
   of Betti reciprocity for a minor-symmetric tensor lacking major symmetry.

## Main declarations

- `Elasticity.hookeIsoTensor`, `Elasticity.hookeIsoTensor_def`,
  `Elasticity.hookeIsoTensor_apply`, `Elasticity.hasMinorSymm_hookeIsoTensor`,
  `Elasticity.hasMajorSymm_hookeIsoTensor`, `Elasticity.isHookeTensor_hookeIsoTensor`,
  `Elasticity.isIsotropicTensor_hookeIsoTensor`, `Elasticity.applyMatrix_hookeIsoTensor`,
  `Elasticity.applyMatrix_hookeIsoTensor_of_isSymm`,
  `Elasticity.hookeStoredEnergy_hookeIsoTensor_of_isSymm`.
- `Elasticity.tensorStressField`, `Elasticity.tensorStressField_def`,
  `Elasticity.tensorStressField_apply`, `Elasticity.tensorStressField_hookeIsoTensor`,
  `Elasticity.isSymm_tensorStressField_of_hasMinorSymm`,
  `Elasticity.contDiffOn_tensorStressField`,
  `Elasticity.integral_inner_stress_symmGrad_eq_virtual_work`,
  `Elasticity.integral_inner_stress_symmGrad_eq_boundary_traction`,
  `Elasticity.integral_inner_tensorStressField_symmGrad_eq_virtual_work`,
  `Elasticity.integral_inner_tensorStressField_symmGrad_eq_boundary_work`.
- `Elasticity.integral_hookeStoredEnergy_eq_half_boundary_work`,
  `Elasticity.potentialEnergy_eq_neg_half_traction_work`.
- `Elasticity.inner_tensorStressField_symmGrad_comm`, `Elasticity.betti_reciprocity_volume`,
  `Elasticity.betti_reciprocity_of_divMatrix_add_eq_zero`,
  `Elasticity.betti_reciprocity_boundary`.
- `Elasticity.clapeyron_and_betti_witness_ball_fin_two`,
  `Elasticity.betti_reciprocity_counterexample_nonMajorSymm_fin_two`.
-/

public section

namespace Elasticity

open Matrix MeasureTheory PaperLib.Analysis.PDE Set TauCeti
open PaperLib.Geometry.MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Isotropic Hooke Fourth-Order Tensor Bridge -/

section IsotropicHookeTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic Hooke fourth-order stiffness tensor
`((card ι : ℝ) * lam + 2 * μs) • J + (2 * μs) • K` corresponding to Lamé parameters
`(lam, μs)`. -/
noncomputable def hookeIsoTensor (lam μs : ℝ) : FourthOrderTensor ι :=
  isotropicTensor ((Fintype.card ι : ℝ) * lam + 2 * μs) (2 * μs)

/-- Definitional unfolding of `Elasticity.hookeIsoTensor`. -/
theorem hookeIsoTensor_def (lam μs : ℝ) :
    (hookeIsoTensor lam μs : FourthOrderTensor ι) =
      isotropicTensor ((Fintype.card ι : ℝ) * lam + 2 * μs) (2 * μs) := by rfl

@[simp, grind =]
theorem hookeIsoTensor_apply (lam μs : ℝ) (i j k l : ι) :
    (hookeIsoTensor lam μs : FourthOrderTensor ι) i j k l =
      ((Fintype.card ι : ℝ) * lam + 2 * μs) * sphericalProjector i j k l +
        (2 * μs) * deviatoricProjector i j k l := by
  rw [hookeIsoTensor_def, isotropicTensor_apply]

/-- `hookeIsoTensor lam μs` satisfies the minor index symmetries. -/
theorem hasMinorSymm_hookeIsoTensor (lam μs : ℝ) :
    HasMinorSymm (hookeIsoTensor lam μs : FourthOrderTensor ι) :=
  hasMinorSymm_isotropicTensor _ _

/-- `hookeIsoTensor lam μs` satisfies the major index symmetry. -/
theorem hasMajorSymm_hookeIsoTensor (lam μs : ℝ) :
    HasMajorSymm (hookeIsoTensor lam μs : FourthOrderTensor ι) :=
  hasMajorSymm_isotropicTensor _ _

/-- `hookeIsoTensor lam μs` is a Hooke elasticity tensor (both minor and major symmetric). -/
theorem isHookeTensor_hookeIsoTensor (lam μs : ℝ) :
    IsHookeTensor (hookeIsoTensor lam μs : FourthOrderTensor ι) :=
  isHookeTensor_iff.mpr ⟨hasMinorSymm_hookeIsoTensor lam μs, hasMajorSymm_hookeIsoTensor lam μs⟩

/-- `hookeIsoTensor lam μs` is an isotropic fourth-order tensor in the Walpole span. -/
theorem isIsotropicTensor_hookeIsoTensor (lam μs : ℝ) :
    IsIsotropicTensor (hookeIsoTensor lam μs : FourthOrderTensor ι) :=
  isIsotropicTensor_isotropicTensor _ _

/-- Double contraction of `hookeIsoTensor lam μs` against a symmetric matrix `A` recovers the
isotropic Hooke stress `hookeStress lam μs A`. -/
theorem applyMatrix_hookeIsoTensor_of_isSymm (lam μs : ℝ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    applyMatrix (hookeIsoTensor lam μs) A = hookeStress lam μs A := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · ext i
    exact isEmptyElim i
  · have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hookeIsoTensor_def, applyMatrix_isotropicTensor_of_isSymm _ _ hA, deviatoric_def,
      hookeStress_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_one]
      field_simp [hd]
      ring
    · simp only [hij, ite_false, mul_zero]
      ring

/-- Double contraction of `hookeIsoTensor lam μs` against an arbitrary matrix `A` equals
`hookeStress lam μs (Matrix.infinitesimalStrain A)`. -/
theorem applyMatrix_hookeIsoTensor (lam μs : ℝ) (A : Matrix ι ι ℝ) :
    applyMatrix (hookeIsoTensor lam μs) A =
      hookeStress lam μs (Matrix.infinitesimalStrain A) := by
  rw [← applyMatrix_infinitesimalStrain_of_hasMinorSymm (hasMinorSymm_hookeIsoTensor lam μs)]
  exact applyMatrix_hookeIsoTensor_of_isSymm lam μs (Matrix.isSymm_infinitesimalStrain A)

/-- For a symmetric strain matrix `A`, the stored energy of `hookeIsoTensor lam μs` equals
`(1 / 2) * (2 * μs * ‖A‖ ^ 2 + lam * A.trace ^ 2)`. -/
theorem hookeStoredEnergy_hookeIsoTensor_of_isSymm (lam μs : ℝ) {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) :
    hookeStoredEnergy (hookeIsoTensor lam μs) A =
      (1 / 2 : ℝ) * (2 * μs * ‖A‖ ^ 2 + lam * A.trace ^ 2) := by
  rw [hookeStoredEnergy_def, applyMatrix_hookeIsoTensor_of_isSymm lam μs hA,
    frobenius_inner_hookeStress_self]

end IsotropicHookeTensor

/-! ### 2. Continuum Tensor Stress Field and Equilibrium Virtual Work -/

section ContinuumVirtualWork

variable {d : ℕ}

/-- Spatial Cauchy stress field `σ(u)(x) = W : ε(u)(x)` induced by a fourth-order elasticity
tensor `W` and displacement field `u`. -/
noncomputable def tensorStressField (W : FourthOrderTensor (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  applyMatrix W (symmGrad u x)

/-- Definitional unfolding of `Elasticity.tensorStressField`. -/
theorem tensorStressField_def (W : FourthOrderTensor (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorStressField W u x = applyMatrix W (symmGrad u x) := by rfl

@[simp, grind =]
theorem tensorStressField_apply (W : FourthOrderTensor (Fin d))
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    tensorStressField W u x i j =
      ∑ k : Fin d, ∑ l : Fin d, W i j k l * symmGrad u x k l := by
  rw [tensorStressField_def, applyMatrix_apply]

/-- For `hookeIsoTensor lam μs`, `tensorStressField` coincides with `hookeStressField`. -/
theorem tensorStressField_hookeIsoTensor (lam μs : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorStressField (hookeIsoTensor lam μs) u x = hookeStressField lam μs u x := by
  rw [tensorStressField_def, applyMatrix_hookeIsoTensor_of_isSymm _ _ (isSymm_symmGrad u x),
    hookeStressField_def]

/-- When `W` has minor symmetry, `tensorStressField W u x` is symmetric everywhere. -/
theorem isSymm_tensorStressField_of_hasMinorSymm {W : FourthOrderTensor (Fin d)}
    (hW : HasMinorSymm W) (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : (tensorStressField W u x).IsSymm :=
  applyMatrix_isSymm hW (symmGrad u x)

private lemma contDiffOn_symmGrad {n m : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hu : ContDiffOn ℝ n u U) (hU : IsOpen U)
    (hm : m + 1 ≤ n) : ContDiffOn ℝ m (symmGrad u) U := by
  let mk : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hpi : ContDiffOn ℝ m (fun x i j ↦ symmGrad u x i j) U := by
    refine contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
    have h1 : ContDiffOn ℝ m (partialDeriv j (fun y ↦ u y i)) U :=
      ContDiffOn.partialDeriv
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hu (mapsTo_univ _ _))
        hU hm j
    have h2 : ContDiffOn ℝ m (partialDeriv i (fun y ↦ u y j)) U :=
      ContDiffOn.partialDeriv
        ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffOn.comp hu (mapsTo_univ _ _))
        hU hm i
    have hEq : (fun y ↦ symmGrad u y i j) =
        fun y ↦ (1 / 2 : ℝ) * (partialDeriv j (fun z ↦ u z i) y +
          partialDeriv i (fun z ↦ u z j) y) :=
      funext fun y ↦ symmGrad_apply u y i j
    rw [hEq]
    exact contDiffOn_const.mul (h1.add h2)
  have hEq : symmGrad u = mk ∘ (fun x i j ↦ symmGrad u x i j) := by
    funext x
    ext i j
    rfl
  rw [hEq]
  exact (mk.contDiff.contDiffOn).comp hpi (mapsTo_univ _ _)

/-- If `u` is `C^n` on an open set `U` and `m + 1 ≤ n`, then `tensorStressField W u` is `C^m` on
`U`. -/
theorem contDiffOn_tensorStressField (W : FourthOrderTensor (Fin d)) {n m : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hu : ContDiffOn ℝ n u U) (hU : IsOpen U)
    (hm : m + 1 ≤ n) : ContDiffOn ℝ m (tensorStressField W u) U := by
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := applyMatrix W
        map_add' := applyMatrix_add_right W
        map_smul' := fun c A ↦ applyMatrix_smul_right W c A }
  have hEq : tensorStressField W u = L ∘ symmGrad u :=
    funext fun y ↦ tensorStressField_def W u y
  rw [hEq]
  exact (L.contDiff.contDiffOn).comp (contDiffOn_symmGrad hu hU hm) (mapsTo_univ _ _)

private lemma nullMeasurableSet_of_hasLocallyFinitePerimeterOn
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : HasLocallyFinitePerimeterOn volume ⊤ s) :
    NullMeasurableSet s volume := by
  simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
    hs.nullMeasurableSet_restrict

/-- **Principle of Virtual Work with body forces**: for a $C^1$ symmetric stress field $\sigma$
on an open neighborhood $U$ of $\overline{\Omega}$ satisfying $\mathrm{div}\,\sigma + b = 0$ on
$\Omega$ and any $C^1$ virtual displacement $v$ on $U$,
$$\int_\Omega \langle \sigma, \varepsilon(v) \rangle_{\mathrm{F}}
  = \int_\Omega \langle b, v \rangle
  + \int_{\partial^* \Omega} \langle \sigma \nu_\Omega, v \rangle
    \, \mathrm{d}\mathcal{H}^{d-1}.$$ -/
theorem integral_inner_stress_symmGrad_eq_virtual_work
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hv : ContDiffOn ℝ 1 v U)
    (hσ_symm : ∀ y ∈ U, (σ y).IsSymm)
    (heq : ∀ x ∈ Ω, divMatrix σ x + b x = 0) :
    ∫ x in Ω, ⟪σ x, symmGrad v x⟫_ℝ =
      (∫ x in Ω, ⟪b x, v x⟫_ℝ) +
        ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] := by
  have hibp := neg_integral_inner_divMatrix_eq_integral_inner_symmGrad hΩ hΩ_bdd hU hsub hσ hv
    hσ_symm
  have hsm := nullMeasurableSet_of_hasLocallyFinitePerimeterOn hΩ
  have hbody : ∫ x in Ω, ⟪b x, v x⟫_ℝ = -(∫ x in Ω, ⟪divMatrix σ x, v x⟫_ℝ) := by
    have hpt : ∀ x ∈ Ω, ⟪b x, v x⟫_ℝ = -⟪divMatrix σ x, v x⟫_ℝ := fun x hx ↦ by
      have hbx : b x = -divMatrix σ x := eq_neg_of_add_eq_zero_right (heq x hx)
      rw [hbx, inner_neg_left]
    rw [setIntegral_congr_fun₀ hsm hpt, integral_neg]
  linarith

/-- **Equilibrium Principle of Virtual Work**: for a $C^1$ symmetric stress field $\sigma$ in
body-force-free equilibrium ($\mathrm{div}\,\sigma = 0$ on $\Omega$) and any $C^1$ virtual
displacement $v$, internal virtual work equals boundary traction work:
$$\int_\Omega \langle \sigma, \varepsilon(v) \rangle_{\mathrm{F}}
  = \int_{\partial^* \Omega} \langle \sigma \nu_\Omega, v \rangle
    \, \mathrm{d}\mathcal{H}^{d-1}.$$ -/
theorem integral_inner_stress_symmGrad_eq_boundary_traction
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hσ : ContDiffOn ℝ 1 σ U) (hv : ContDiffOn ℝ 1 v U)
    (hσ_symm : ∀ y ∈ U, (σ y).IsSymm)
    (heq : ∀ x ∈ Ω, divMatrix σ x = 0) :
    ∫ x in Ω, ⟪σ x, symmGrad v x⟫_ℝ =
      ∫ y in reducedBoundary volume ⊤ Ω,
        ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ ∂μHE[d - 1] := by
  have hvw := integral_inner_stress_symmGrad_eq_virtual_work (b := 0) hΩ hΩ_bdd hU hsub hσ hv
    hσ_symm (fun x hx ↦ by simp [heq x hx])
  have hzero : ∫ x in Ω, ⟪(0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x, v x⟫_ℝ =
      0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp
  linarith

/-- Virtual work identity specialized to the constitutive stress field `tensorStressField W u`
of a minor-symmetric tensor `W` with body force `b`. -/
theorem integral_inner_tensorStressField_symmGrad_eq_virtual_work
    {W : FourthOrderTensor (Fin d)} (hW : HasMinorSymm W)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u b v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U)
    (heq : ∀ x ∈ Ω, divMatrix (tensorStressField W u) x + b x = 0) :
    ∫ x in Ω, ⟪tensorStressField W u x, symmGrad v x⟫_ℝ =
      (∫ x in Ω, ⟪b x, v x⟫_ℝ) +
        ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ
            ∂μHE[d - 1] :=
  integral_inner_stress_symmGrad_eq_virtual_work hΩ hΩ_bdd hU hsub
    (contDiffOn_tensorStressField W hu hU (by norm_num)) hv
    (fun y _ ↦ isSymm_tensorStressField_of_hasMinorSymm hW u y) heq

/-- Equilibrium virtual work identity specialized to `tensorStressField W u` for a
minor-symmetric tensor `W` and a $C^2$ displacement field `u` satisfying
`divMatrix (tensorStressField W u) = 0` on `Ω`. -/
theorem integral_inner_tensorStressField_symmGrad_eq_boundary_work
    {W : FourthOrderTensor (Fin d)} (hW : HasMinorSymm W)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U)
    (heq : ∀ x ∈ Ω, divMatrix (tensorStressField W u) x = 0) :
    ∫ x in Ω, ⟪tensorStressField W u x, symmGrad v x⟫_ℝ =
      ∫ y in reducedBoundary volume ⊤ Ω,
        ⟪(tensorStressField W u y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ
          ∂μHE[d - 1] :=
  integral_inner_stress_symmGrad_eq_boundary_traction hΩ hΩ_bdd hU hsub
    (contDiffOn_tensorStressField W hu hU (by norm_num)) hv
    (fun y _ ↦ isSymm_tensorStressField_of_hasMinorSymm hW u y) heq

end ContinuumVirtualWork

/-! ### 3. Clapeyron's Theorem and Potential-Energy Identity -/

section Clapeyron

variable {d : ℕ}

/-- **Clapeyron's Theorem**: for a Hooke tensor `W` and a $C^2$ equilibrium displacement field `u`
(`divMatrix (tensorStressField W u) = 0` on `Ω`), the total elastic strain energy equals one-half
the boundary traction work:
$$\int_\Omega \mathcal{W}(\varepsilon(u))
  = \frac{1}{2} \int_{\partial^* \Omega} \langle \sigma(u)\nu_\Omega, u \rangle
    \, \mathrm{d}\mathcal{H}^{d-1}.$$ -/
theorem integral_hookeStoredEnergy_eq_half_boundary_work
    {W : FourthOrderTensor (Fin d)} (hW : IsHookeTensor W)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u U)
    (heq : ∀ x ∈ Ω, divMatrix (tensorStressField W u) x = 0) :
    ∫ x in Ω, hookeStoredEnergy W (symmGrad u x) =
      (1 / 2 : ℝ) * ∫ y in reducedBoundary volume ⊤ Ω,
        ⟪(tensorStressField W u y).toEuclideanLin (outerNormal volume ⊤ Ω y), u y⟫_ℝ
          ∂μHE[d - 1] := by
  have hpt : (fun x ↦ hookeStoredEnergy W (symmGrad u x)) =
      fun x ↦ (1 / 2 : ℝ) * ⟪tensorStressField W u x, symmGrad u x⟫_ℝ :=
    funext fun x ↦ by rw [hookeStoredEnergy_def, tensorStressField_def]
  rw [hpt, integral_const_mul]
  congr 1
  exact integral_inner_tensorStressField_symmGrad_eq_boundary_work (isHookeTensor_iff.mp hW).1 hΩ
    hΩ_bdd hU hsub hu (hu.of_le (by norm_num)) heq

private lemma integrableOn_traction_work_reducedBoundary
    {W : FourthOrderTensor (Fin d)} (hW : HasMinorSymm W)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 1 v U) :
    IntegrableOn
      (fun y ↦ ⟪(tensorStressField W u y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ)
      (reducedBoundary volume ⊤ Ω) μHE[d - 1] := by
  let R := reducedBoundary volume ⊤ Ω
  let σ := tensorStressField W u
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (σ y).toEuclideanLin (v y)
  have hσ_cd : ContDiffOn ℝ 1 σ U := contDiffOn_tensorStressField W hu hU (by norm_num)
  let B : Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M.toEuclideanLin.toContinuousLinearMap
        map_add' := fun M N ↦ by
          ext z i
          change ((M + N).mulVec z) i = (M.mulVec z) i + (N.mulVec z) i
          rw [Matrix.add_mulVec, Pi.add_apply]
        map_smul' := fun c M ↦ by
          ext z i
          change ((c • M).mulVec z) i = c * (M.mulVec z) i
          rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] }
  have hw_cont_U : ContinuousOn w U :=
    ((B.isBoundedBilinearMap.contDiff.contDiffOn).comp (hσ_cd.prodMk hv)
      (mapsTo_univ _ _)).continuousOn
  have hR_sub_cl : R ⊆ closure Ω := fun _ hy ↦ (reducedBoundary_subset_frontier hy).1
  have hw_meas : AEStronglyMeasurable w (μHE[d - 1].restrict R) :=
    (hw_cont_U.mono (hR_sub_cl.trans hsub)).aestronglyMeasurable
      measurableSet_reducedBoundary_measurability
  have hg_meas : AEStronglyMeasurable
      (fun y ↦ ⟪w y, outerNormalBorel volume ⊤ Ω y⟫_ℝ) (μHE[d - 1].restrict R) :=
    continuous_inner.comp_aestronglyMeasurable
      (hw_meas.prodMk measurable_outerNormalBorel.aestronglyMeasurable)
  have hcongr : (fun y ↦ ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ) =ᵐ[
      μHE[d - 1].restrict R] fun y ↦ ⟪w y, outerNormalBorel volume ⊤ Ω y⟫_ℝ := by
    filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
    rw [outerNormalBorel_of_mem hy, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, w]
    change (v y).ofLp ⬝ᵥ (σ y).mulVec (outerNormal volume ⊤ Ω y).ofLp =
      (outerNormal volume ⊤ Ω y).ofLp ⬝ᵥ (σ y).mulVec (v y).ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose,
      (isSymm_tensorStressField_of_hasMinorSymm hW u y).eq, dotProduct_comm]
  have hf_meas : AEStronglyMeasurable
      (fun y ↦ ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ)
      (μHE[d - 1].restrict R) := hg_meas.congr hcongr.symm
  obtain ⟨M, hM⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn (hw_cont_U.mono hsub)
  have hμ_fin : (μHE[d - 1].restrict R) Set.univ ≠ ∞ := by
    have hlt := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := ⊤) Ω
      hΩ_bdd.isCompact_closure (subset_univ _)
    rw [finrank_euclideanSpace_fin, inter_eq_left.mpr hR_sub_cl] at hlt
    rw [Measure.restrict_apply_univ]
    exact hlt.ne
  refine integrableOn_univ.mp (Measure.integrableOn_of_bounded hμ_fin hf_meas (M := M) ?_)
  rw [Measure.restrict_univ]
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
  have hsym_eq : ⟪(σ y).toEuclideanLin (outerNormal volume ⊤ Ω y), v y⟫_ℝ =
      ⟪w y, outerNormal volume ⊤ Ω y⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, w]
    change (v y).ofLp ⬝ᵥ (σ y).mulVec (outerNormal volume ⊤ Ω y).ofLp =
      (outerNormal volume ⊤ Ω y).ofLp ⬝ᵥ (σ y).mulVec (v y).ofLp
    rw [dotProduct_mulVec, ← mulVec_transpose,
      (isSymm_tensorStressField_of_hasMinorSymm hW u y).eq, dotProduct_comm]
  rw [hsym_eq, Real.norm_eq_abs]
  calc |⟪w y, outerNormal volume ⊤ Ω y⟫_ℝ|
      ≤ ‖w y‖ * ‖outerNormal volume ⊤ Ω y‖ := abs_real_inner_le_norm _ _
    _ = ‖w y‖ * 1 := by rw [norm_outerNormal hy]
    _ = ‖w y‖ := mul_one _
    _ ≤ M := hM y (hR_sub_cl hy)

/-- **Boundary-split Clapeyron potential-energy identity**: when the reduced boundary partitions
into disjoint traction and Dirichlet parts `reducedBoundary volume ⊤ Ω = S_t ∪ S_u` with `u = 0`
on `S_u`, the equilibrium total potential energy equals minus one-half the traction boundary
work:
$$\int_\Omega \mathcal{W}(\varepsilon(u))
  - \int_{S_t} \langle \sigma(u)\nu_\Omega, u \rangle\,\mathrm{d}\mathcal{H}^{d-1}
  = -\frac{1}{2} \int_{S_t} \langle \sigma(u)\nu_\Omega, u \rangle
    \,\mathrm{d}\mathcal{H}^{d-1}.$$ -/
theorem potentialEnergy_eq_neg_half_traction_work
    {W : FourthOrderTensor (Fin d)} (hW : IsHookeTensor W)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffOn ℝ 2 u U)
    (heq : ∀ x ∈ Ω, divMatrix (tensorStressField W u) x = 0)
    {S_t S_u : Set (EuclideanSpace ℝ (Fin d))}
    (hsplit : reducedBoundary volume ⊤ Ω = S_t ∪ S_u)
    (hdisj : Disjoint S_t S_u)
    (hSu_meas : NullMeasurableSet S_u (μHE[d - 1]))
    (hu_bdy : ∀ y ∈ S_u, u y = 0) :
    (∫ x in Ω, hookeStoredEnergy W (symmGrad u x)) -
        ∫ y in S_t, ⟪(tensorStressField W u y).toEuclideanLin (outerNormal volume ⊤ Ω y),
          u y⟫_ℝ ∂μHE[d - 1] =
      -(1 / 2 : ℝ) *
        ∫ y in S_t, ⟪(tensorStressField W u y).toEuclideanLin (outerNormal volume ⊤ Ω y),
          u y⟫_ℝ ∂μHE[d - 1] := by
  have hint := integrableOn_traction_work_reducedBoundary (isHookeTensor_iff.mp hW).1 hΩ_bdd hU
    hsub hu (hu.of_le (by norm_num))
  have hint_t := hint.mono_set (hsplit ▸ subset_union_left)
  have hint_u := hint.mono_set (hsplit ▸ subset_union_right)
  have hSu_zero : ∫ y in S_u,
      ⟪(tensorStressField W u y).toEuclideanLin (outerNormal volume ⊤ Ω y), u y⟫_ℝ ∂μHE[d - 1] =
      0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hu_bdy y hy, inner_zero_right]
  have h_clap := integral_hookeStoredEnergy_eq_half_boundary_work hW hΩ hΩ_bdd hU hsub hu heq
  rw [hsplit, setIntegral_union₀ hdisj.aedisjoint hSu_meas hint_t hint_u, hSu_zero,
    add_zero] at h_clap
  linarith

end Clapeyron

/-! ### 4. Betti's Reciprocal Theorem -/

section BettiReciprocity

variable {d : ℕ}

/-- **Pointwise Betti reciprocity**: for a major-symmetric fourth-order tensor `W`, the stress
of `u₁` paired with the strain of `u₂` equals the stress of `u₂` paired with the strain of
`u₁`. -/
theorem inner_tensorStressField_symmGrad_comm
    {W : FourthOrderTensor (Fin d)} (hW : HasMajorSymm W)
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪tensorStressField W u₁ x, symmGrad u₂ x⟫_ℝ =
      ⟪tensorStressField W u₂ x, symmGrad u₁ x⟫_ℝ := by
  rw [tensorStressField_def, tensorStressField_def, frobenius_inner_applyMatrix_comm hW]

/-- **Volume Betti reciprocity**: for a major-symmetric fourth-order tensor `W` and any subset
`Ω ⊆ ℝ^d`, the mutual internal elastic work of `u₁` and `u₂` is symmetric. -/
theorem betti_reciprocity_volume
    {W : FourthOrderTensor (Fin d)} (hW : HasMajorSymm W)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∫ x in Ω, ⟪tensorStressField W u₁ x, symmGrad u₂ x⟫_ℝ =
      ∫ x in Ω, ⟪tensorStressField W u₂ x, symmGrad u₁ x⟫_ℝ := by
  have hpt : (fun x ↦ ⟪tensorStressField W u₁ x, symmGrad u₂ x⟫_ℝ) =
      fun x ↦ ⟪tensorStressField W u₂ x, symmGrad u₁ x⟫_ℝ :=
    funext fun x ↦ inner_tensorStressField_symmGrad_comm hW u₁ u₂ x
  rw [hpt]

/-- **Betti's Reciprocal Theorem with body forces and boundary tractions**: for a Hooke tensor `W`
and two $C^2$ displacement fields `u₁`, `u₂` in equilibrium with body forces `b₁`, `b₂` on `Ω`
(`divMatrix (tensorStressField W uᵢ) + bᵢ = 0`), the external work done by `(b₁, t₁)` along `u₂`
equals the external work done by `(b₂, t₂)` along `u₁`. -/
theorem betti_reciprocity_of_divMatrix_add_eq_zero
    {W : FourthOrderTensor (Fin d)} (hW : IsHookeTensor W)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u₁ u₂ b₁ b₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (heq₁ : ∀ x ∈ Ω, divMatrix (tensorStressField W u₁) x + b₁ x = 0)
    (heq₂ : ∀ x ∈ Ω, divMatrix (tensorStressField W u₂) x + b₂ x = 0) :
    (∫ x in Ω, ⟪b₁ x, u₂ x⟫_ℝ) +
        (∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₂ y⟫_ℝ
            ∂μHE[d - 1]) =
      (∫ x in Ω, ⟪b₂ x, u₁ x⟫_ℝ) +
        ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₂ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₁ y⟫_ℝ
            ∂μHE[d - 1] := by
  have h1 := integral_inner_tensorStressField_symmGrad_eq_virtual_work
    (isHookeTensor_iff.mp hW).1 hΩ hΩ_bdd hU hsub hu₁ (hu₂.of_le (by norm_num)) heq₁
  have h2 := integral_inner_tensorStressField_symmGrad_eq_virtual_work
    (isHookeTensor_iff.mp hW).1 hΩ hΩ_bdd hU hsub hu₂ (hu₁.of_le (by norm_num)) heq₂
  rw [← h1, ← h2, betti_reciprocity_volume (isHookeTensor_iff.mp hW).2]

/-- **Betti's Reciprocal Theorem (boundary-traction form)**: for a Hooke tensor `W` and two $C^2$
body-force-free equilibrium displacement fields `u₁`, `u₂` on `Ω`,
$$\int_{\partial^* \Omega} \langle \sigma(u_1)\nu_\Omega, u_2 \rangle
    \,\mathrm{d}\mathcal{H}^{d-1}
  = \int_{\partial^* \Omega} \langle \sigma(u_2)\nu_\Omega, u_1 \rangle
    \,\mathrm{d}\mathcal{H}^{d-1}.$$ -/
theorem betti_reciprocity_boundary
    {W : FourthOrderTensor (Fin d)} (hW : IsHookeTensor W)
    {Ω U : Set (EuclideanSpace ℝ (Fin d))} (hΩ : HasLocallyFinitePerimeterOn volume ⊤ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hU : IsOpen U) (hsub : closure Ω ⊆ U)
    {u₁ u₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu₁ : ContDiffOn ℝ 2 u₁ U) (hu₂ : ContDiffOn ℝ 2 u₂ U)
    (heq₁ : ∀ x ∈ Ω, divMatrix (tensorStressField W u₁) x = 0)
    (heq₂ : ∀ x ∈ Ω, divMatrix (tensorStressField W u₂) x = 0) :
    ∫ y in reducedBoundary volume ⊤ Ω,
        ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₂ y⟫_ℝ
          ∂μHE[d - 1] =
      ∫ y in reducedBoundary volume ⊤ Ω,
        ⟪(tensorStressField W u₂ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₁ y⟫_ℝ
          ∂μHE[d - 1] := by
  have h1 := integral_inner_tensorStressField_symmGrad_eq_boundary_work
    (isHookeTensor_iff.mp hW).1 hΩ hΩ_bdd hU hsub hu₁ (hu₂.of_le (by norm_num)) heq₁
  have h2 := integral_inner_tensorStressField_symmGrad_eq_boundary_work
    (isHookeTensor_iff.mp hW).1 hΩ hΩ_bdd hU hsub hu₂ (hu₁.of_le (by norm_num)) heq₂
  rw [← h1, ← h2, betti_reciprocity_volume (isHookeTensor_iff.mp hW).2]

end BettiReciprocity

/-! ### 5. Non-Vacuous Unit-Disk Positive and Negative Witnesses -/

section Witnesses

private lemma divMatrix_tensorStressField_toEuclideanLin {d : ℕ}
    (W : FourthOrderTensor (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    divMatrix (tensorStressField W (fun y ↦ A.toEuclideanLin y)) x = 0 := by
  ext i
  rw [divMatrix_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hconst : (fun y ↦ tensorStressField W (fun z ↦ A.toEuclideanLin z) y i j) =
      fun _ ↦ applyMatrix W (Matrix.infinitesimalStrain A) i j := by
    funext y
    rw [tensorStressField_def, symmGrad_toEuclideanLin]
  rw [hconst, partialDeriv_const]

/-- Positive intended-domain witness on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1`: for
`W = hookeIsoTensor 1 1` and two distinct symmetric linear displacement fields `u₁` (combined
uniaxial extension and shear) and `u₂` (pure shear), both fields satisfy equilibrium
`divMatrix (tensorStressField W uᵢ) = 0`, Clapeyron's theorem yields strictly positive stored
energy and boundary work `7 * volume.real (ball 0 1)`, and Betti's reciprocal boundary work
integrals are strictly positive (`4 * volume.real (ball 0 1) > 0`) and equal. -/
theorem clapeyron_and_betti_witness_ball_fin_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let W : FourthOrderTensor (Fin 2) := hookeIsoTensor 1 1
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else 0) else 1
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = j then 0 else 1
    let u₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A₁.toEuclideanLin x
    let u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A₂.toEuclideanLin x
    u₁ ≠ u₂ ∧
      IsHookeTensor W ∧
      (∀ x, divMatrix (tensorStressField W u₁) x = 0) ∧
      (∀ x, divMatrix (tensorStressField W u₂) x = 0) ∧
      0 < ∫ x in Ω, hookeStoredEnergy W (symmGrad u₁ x) ∧
      ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₁ y⟫_ℝ
            ∂μHE[1] =
        7 * volume.real Ω ∧
      0 < ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₂ y⟫_ℝ
            ∂μHE[1] ∧
      ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₂ y⟫_ℝ
            ∂μHE[1] =
        ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₂ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₁ y⟫_ℝ
            ∂μHE[1] := by
  intro Ω W A₁ A₂ u₁ u₂
  have hA₁ : A₁.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
  have hA₂ : A₂.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hu_ne : u₁ ≠ u₂ := by
    intro h
    have h0 := congrFun (congrArg (fun f ↦ f (EuclideanSpace.single 0 1)) h) 0
    change (A₁.mulVec (Pi.single 0 1)) 0 = (A₂.mulVec (Pi.single 0 1)) 0 at h0
    simp [A₁, A₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  have hW : IsHookeTensor W := isHookeTensor_hookeIsoTensor 1 1
  have heq₁ : ∀ x, divMatrix (tensorStressField W u₁) x = 0 :=
    divMatrix_tensorStressField_toEuclideanLin W A₁
  have heq₂ : ∀ x, divMatrix (tensorStressField W u₂) x = 0 :=
    divMatrix_tensorStressField_toEuclideanLin W A₂
  have hu₁_cd : ContDiffOn ℝ 2 u₁ Set.univ :=
    (A₁.toEuclideanLin.toContinuousLinearMap.contDiff).contDiffOn
  have hu₂_cd : ContDiffOn ℝ 2 u₂ Set.univ :=
    (A₂.toEuclideanLin.toContinuousLinearMap.contDiff).contDiffOn
  have hΩ_per : HasLocallyFinitePerimeterOn volume ⊤ Ω := hasLocallyFinitePerimeterOn_ball_fin_two
  have hΩ_bdd : Bornology.IsBounded Ω := Metric.isBounded_ball
  have hvol_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hA₁_tr : A₁.trace = 1 := by simp [Matrix.trace, A₁]
  have hA₁_norm : ‖A₁‖ ^ 2 = 3 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two, A₁]
    norm_num
  have hE₁ : ∀ x, hookeStoredEnergy W (symmGrad u₁ x) = (7 / 2 : ℝ) := fun x ↦ by
    rw [symmGrad_toEuclideanLin, Matrix.infinitesimalStrain_eq_self_of_isSymm hA₁,
      hookeStoredEnergy_hookeIsoTensor_of_isSymm 1 1 hA₁, hA₁_norm, hA₁_tr]
    norm_num
  have hIntE₁ : ∫ x in Ω, hookeStoredEnergy W (symmGrad u₁ x) = (7 / 2 : ℝ) * volume.real Ω := by
    simp_rw [hE₁, setIntegral_const, smul_eq_mul, mul_comm]
  have hClap := integral_hookeStoredEnergy_eq_half_boundary_work hW hΩ_per hΩ_bdd isOpen_univ
    (subset_univ _) hu₁_cd (fun x _ ↦ heq₁ x)
  have hBdy₁ :
      ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₁ y⟫_ℝ
            ∂μHE[1] =
        7 * volume.real Ω := by
    change ∫ y in reducedBoundary volume ⊤ Ω,
        ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₁ y⟫_ℝ
          ∂μHE[2 - 1] = 7 * volume.real Ω
    linarith [hClap, hIntE₁]
  have hMutual : ∀ x, ⟪tensorStressField W u₁ x, symmGrad u₂ x⟫_ℝ = 4 := fun x ↦ by
    rw [tensorStressField_def, symmGrad_toEuclideanLin, symmGrad_toEuclideanLin,
      Matrix.infinitesimalStrain_eq_self_of_isSymm hA₁,
      Matrix.infinitesimalStrain_eq_self_of_isSymm hA₂,
      applyMatrix_hookeIsoTensor_of_isSymm 1 1 hA₁, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two, hookeStress_apply, hA₁_tr, A₁, A₂]
    norm_num
  have hInt12 : ∫ x in Ω, ⟪tensorStressField W u₁ x, symmGrad u₂ x⟫_ℝ = 4 * volume.real Ω := by
    simp_rw [hMutual, setIntegral_const, smul_eq_mul, mul_comm]
  have hVW := integral_inner_tensorStressField_symmGrad_eq_boundary_work
    (isHookeTensor_iff.mp hW).1 hΩ_per hΩ_bdd isOpen_univ (subset_univ _) hu₁_cd
    (hu₂_cd.of_le (by norm_num)) (fun x _ ↦ heq₁ x)
  have hBdy12 :
      ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₂ y⟫_ℝ
            ∂μHE[1] =
        4 * volume.real Ω := by
    change ∫ y in reducedBoundary volume ⊤ Ω,
        ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₂ y⟫_ℝ
          ∂μHE[2 - 1] = 4 * volume.real Ω
    linarith [hVW, hInt12]
  have hBetti := betti_reciprocity_boundary hW hΩ_per hΩ_bdd isOpen_univ (subset_univ _) hu₁_cd
    hu₂_cd (fun x _ ↦ heq₁ x) (fun x _ ↦ heq₂ x)
  refine ⟨hu_ne, hW, heq₁, heq₂, ?_, hBdy₁, ?_, hBetti⟩
  · rw [hIntE₁]; positivity
  · rw [hBdy12]; positivity

/-- Negative sharpness witness: on `Fin 2`, `W = outerProd E₀₀ E₁₁` has minor symmetry and makes
two symmetric linear displacement fields `u₁`, `u₂` satisfy equilibrium `divMatrix = 0`, yet `W`
fails major symmetry (and hence `IsHookeTensor W`) and violates both volume and boundary Betti
reciprocity on `Metric.ball 0 1`. -/
theorem betti_reciprocity_counterexample_nonMajorSymm_fin_two :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
    let E₀₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    let E₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
    let W : FourthOrderTensor (Fin 2) := outerProd E₀₀ E₁₁
    let u₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ E₁₁.toEuclideanLin x
    let u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ E₀₀.toEuclideanLin x
    HasMinorSymm W ∧
      ¬ HasMajorSymm W ∧
      ¬ IsHookeTensor W ∧
      (∀ x, divMatrix (tensorStressField W u₁) x = 0) ∧
      (∀ x, divMatrix (tensorStressField W u₂) x = 0) ∧
      ∫ x in Ω, ⟪tensorStressField W u₁ x, symmGrad u₂ x⟫_ℝ ≠
        ∫ x in Ω, ⟪tensorStressField W u₂ x, symmGrad u₁ x⟫_ℝ ∧
      ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₂ y⟫_ℝ
            ∂μHE[1] ≠
        ∫ y in reducedBoundary volume ⊤ Ω,
          ⟪(tensorStressField W u₂ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₁ y⟫_ℝ
            ∂μHE[1] := by
  intro Ω E₀₀ E₁₁ W u₁ u₂
  have hE₀₀ : E₀₀.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₀₀]
  have hE₁₁ : E₁₁.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₁]
  have hmin : HasMinorSymm W := hasMinorSymm_outerProd hE₀₀ hE₁₁
  have hnmaj : ¬ HasMajorSymm W := fun h ↦ by
    have h01 := hasMajorSymm_iff.mp h 0 0 1 1
    simp [W, outerProd_apply, E₀₀, E₁₁] at h01
  have hnHooke : ¬ IsHookeTensor W := fun h ↦ hnmaj (isHookeTensor_iff.mp h).2
  have heq₁ : ∀ x, divMatrix (tensorStressField W u₁) x = 0 :=
    divMatrix_tensorStressField_toEuclideanLin W E₁₁
  have heq₂ : ∀ x, divMatrix (tensorStressField W u₂) x = 0 :=
    divMatrix_tensorStressField_toEuclideanLin W E₀₀
  have hvol_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hpt12 : ∀ x, ⟪tensorStressField W u₁ x, symmGrad u₂ x⟫_ℝ = 1 := fun x ↦ by
    rw [tensorStressField_def, symmGrad_toEuclideanLin, symmGrad_toEuclideanLin,
      Matrix.infinitesimalStrain_eq_self_of_isSymm hE₁₁,
      Matrix.infinitesimalStrain_eq_self_of_isSymm hE₀₀]
    simp only [W, applyMatrix_outerProd, frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two,
      E₀₀, E₁₁, Matrix.of_apply]
    norm_num [Matrix.smul_apply, smul_eq_mul]
  have hpt21 : ∀ x, ⟪tensorStressField W u₂ x, symmGrad u₁ x⟫_ℝ = 0 := fun x ↦ by
    rw [tensorStressField_def, symmGrad_toEuclideanLin, symmGrad_toEuclideanLin,
      Matrix.infinitesimalStrain_eq_self_of_isSymm hE₀₀,
      Matrix.infinitesimalStrain_eq_self_of_isSymm hE₁₁]
    simp only [W, applyMatrix_outerProd, frobenius_real_inner_eq_sum_mul, Fin.sum_univ_two,
      E₀₀, E₁₁, Matrix.of_apply]
    norm_num [Matrix.smul_apply, smul_eq_mul]
  have hvol_ne :
      ∫ x in Ω, ⟪tensorStressField W u₁ x, symmGrad u₂ x⟫_ℝ ≠
        ∫ x in Ω, ⟪tensorStressField W u₂ x, symmGrad u₁ x⟫_ℝ := by
    simp_rw [hpt12, hpt21, setIntegral_const, smul_eq_mul, mul_one, mul_zero]
    exact hvol_pos.ne'
  have hu₁_cd : ContDiffOn ℝ 2 u₁ Set.univ :=
    (E₁₁.toEuclideanLin.toContinuousLinearMap.contDiff).contDiffOn
  have hu₂_cd : ContDiffOn ℝ 2 u₂ Set.univ :=
    (E₀₀.toEuclideanLin.toContinuousLinearMap.contDiff).contDiffOn
  have hΩ_per : HasLocallyFinitePerimeterOn volume ⊤ Ω := hasLocallyFinitePerimeterOn_ball_fin_two
  have hVW₁ := integral_inner_tensorStressField_symmGrad_eq_boundary_work hmin hΩ_per
    Metric.isBounded_ball isOpen_univ (subset_univ _) hu₁_cd (hu₂_cd.of_le (by norm_num))
    (fun x _ ↦ heq₁ x)
  have hVW₂ := integral_inner_tensorStressField_symmGrad_eq_boundary_work hmin hΩ_per
    Metric.isBounded_ball isOpen_univ (subset_univ _) hu₂_cd (hu₁_cd.of_le (by norm_num))
    (fun x _ ↦ heq₂ x)
  refine ⟨hmin, hnmaj, hnHooke, heq₁, heq₂, hvol_ne, ?_⟩
  change ∫ y in reducedBoundary volume ⊤ Ω,
      ⟪(tensorStressField W u₁ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₂ y⟫_ℝ
        ∂μHE[2 - 1] ≠
    ∫ y in reducedBoundary volume ⊤ Ω,
      ⟪(tensorStressField W u₂ y).toEuclideanLin (outerNormal volume ⊤ Ω y), u₁ y⟫_ℝ
        ∂μHE[2 - 1]
  rw [← hVW₁, ← hVW₂]
  exact hvol_ne

end Witnesses

end Elasticity
