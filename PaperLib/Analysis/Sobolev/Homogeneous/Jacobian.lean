module

public import PaperLib.Analysis.Sobolev.Homogeneous.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation

/-!
# Hadamard's Operator-Norm Bound, Critical Weak Jacobians, and Planar Null-Lagrangian Integrals

Under standard Lean axioms, this module proves Hadamard's sharp operator-norm determinant
inequality `|L.det| ≤ ‖L‖ ^ Module.finrank ℝ E` for continuous linear endomorphisms of
finite-dimensional real inner product spaces, defines the weak Jacobian determinant
`PaperLib.MeasureTheory.weakJacobianDet` on homogeneous Sobolev spaces, proves the critical
Sobolev–Jacobian `L^p` integrability theorem
`u ∈ \dot{W}^{1, n p}(Ω, μ; E) → det(∇u) ∈ L^p(Ω, μ)`, and establishes the planar null-Lagrangian
identity `∫ z, (fderiv ℝ u z).det = 0` for `u ∈ C_c¹(ℝ²; ℝ²)` together with a smooth globally
bounded counterexample showing that compact support cannot be omitted.

## Main definitions

* `PaperLib.MeasureTheory.weakJacobianDet`: weak Jacobian determinant of a self-map `u : E → E` on
  `Ω` relative to `μ`.
* `PaperLib.MeasureTheory.planarArctanMap`: coordinatewise arctangent diffeomorphism
  `z ↦ (arctan (z 0), arctan (z 1))` on `ℝ²`.

## Main results

* `PaperLib.ContinuousLinearMap.abs_det_le_norm_pow`,
  `PaperLib.ContinuousLinearMap.abs_det_smul_id_eq_norm_pow`: Hadamard's operator-norm determinant
  bound `|L.det| ≤ ‖L‖ ^ Module.finrank ℝ E` and its equality along scalar dilations of the
  identity.
* `PaperLib.MeasureTheory.weakJacobianDet_def`, `PaperLib.MeasureTheory.weakJacobianDet_apply`:
  definitional unfolding and pointwise evaluation of `PaperLib.MeasureTheory.weakJacobianDet`.
* `PaperLib.MeasureTheory.HasWeakFDerivOn.weakJacobianDet_ae_eq`,
  `PaperLib.MeasureTheory.LocallyLipschitzOn.weakJacobianDet_ae_eq_fderiv_det`,
  `PaperLib.MeasureTheory.ContDiffOn.weakJacobianDet_ae_eq_fderiv_det`,
  `PaperLib.MeasureTheory.ContDiff.weakJacobianDet_ae_eq_fderiv_det`,
  `PaperLib.MeasureTheory.weakJacobianDet_zero`,
  `PaperLib.MeasureTheory.weakJacobianDet_const`,
  `PaperLib.MeasureTheory.weakJacobianDet_comp_add_right`,
  `PaperLib.MeasureTheory.weakJacobianDet_comp_sub_const`: consistency with weak, locally
  Lipschitz, and `C¹` derivatives, vanishing on constants, and whole-space translation invariance.
* `PaperLib.MeasureTheory.MemHomogeneousW1p.memLp_weakJacobianDet`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.eLpNorm_weakJacobianDet_le`,
  `PaperLib.MeasureTheory.MemHomogeneousW1p.integrable_weakJacobianDet`: critical Sobolev–Jacobian
  `L^p` integrability and norm bound.
* `PaperLib.MeasureTheory.integrable_fderiv_det_of_hasCompactSupport`,
  `PaperLib.MeasureTheory.integral_fderiv_det_eq_zero_of_hasCompactSupport`,
  `PaperLib.MeasureTheory.integral_weakJacobianDet_eq_zero_of_hasCompactSupport`: planar
  compact-support null-Lagrangian integrability and zero-integral identity.
* `PaperLib.MeasureTheory.planarArctanMap_def`, `PaperLib.MeasureTheory.planarArctanMap_apply`,
  `PaperLib.MeasureTheory.contDiff_planarArctanMap`,
  `PaperLib.MeasureTheory.memHomogeneousW1p_infty_planarArctanMap`,
  `PaperLib.MeasureTheory.fderiv_planarArctanMap_det`,
  `PaperLib.MeasureTheory.integrable_fderiv_planarArctanMap_det`,
  `PaperLib.MeasureTheory.integral_fderiv_planarArctanMap_det`,
  `PaperLib.MeasureTheory.integral_fderiv_planarArctanMap_det_ne_zero`: smooth non-compact-support
  sharpness witness with `∫ z, (fderiv ℝ planarArctanMap z).det = π² > 0`.

## References

* John M. Ball, *Convexity conditions and existence theorems in nonlinear elasticity*, Archive for
  Rational Mechanics and Analysis **63** (1976), no. 4, 337–403,
  doi:10.1007/bf00279992.
* Tadeusz Iwaniec and Gaven Martin, *Geometric Function Theory and Non-linear Analysis*, Oxford
  University Press, 2001, doi:10.1093/oso/9780198509295.001.0001.
* Vladimir Maz'ya, *Sobolev Spaces*, Springer, 2011, doi:10.1007/978-3-642-15564-2.
* William P. Ziemer, *Weakly Differentiable Functions*, Springer, 1989,
  doi:10.1007/978-1-4612-1015-3.
-/

public section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib

/-! ### 1. Hadamard's Operator-Norm Determinant Inequality -/

/-- **Hadamard's operator-norm determinant inequality.** For any continuous linear endomorphism `L`
of a finite-dimensional real inner product space `E`, `|L.det| ≤ ‖L‖ ^ Module.finrank ℝ E`. -/
theorem ContinuousLinearMap.abs_det_le_norm_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] E) :
    |L.det| ≤ ‖L‖ ^ Module.finrank ℝ E := by
  calc |L.det|
      = L.toLinearMap.normDet := L.toLinearMap.normDet_eq_abs_det.symm
    _ = ∏ i ∈ Finset.range (Module.finrank ℝ E), L.toLinearMap.singularValues i :=
        L.toLinearMap.normDet_eq_prod_singularValues
    _ ≤ ∏ _i ∈ Finset.range (Module.finrank ℝ E), ‖L‖ :=
        Finset.prod_le_prod₀ (fun i _ ↦ L.toLinearMap.singularValues_nonneg i)
          (fun i _ ↦ L.toLinearMap.singularValues_le_of_norm_apply_le (norm_nonneg L) L.le_opNorm i)
    _ = ‖L‖ ^ Module.finrank ℝ E := by simp

/-- Sharpness of Hadamard's operator-norm determinant inequality: on a finite-dimensional real
inner product space `E`, every scalar multiple `c • id` attains equality
`|(c • id).det| = ‖c • id‖ ^ Module.finrank ℝ E`. -/
theorem ContinuousLinearMap.abs_det_smul_id_eq_norm_pow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (c : ℝ) :
    |(c • ContinuousLinearMap.id ℝ E).det| =
      ‖c • ContinuousLinearMap.id ℝ E‖ ^ Module.finrank ℝ E := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hdim
    simp [hdim, ContinuousLinearMap.det]
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hdim)
    simp [ContinuousLinearMap.det, norm_smul, ContinuousLinearMap.norm_id, abs_pow]

end PaperLib

namespace PaperLib.MeasureTheory

/-! ### 2. Weak Jacobian Determinant and Basic Properties -/

section WeakJacobianBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {μ : Measure E} {Ω : Opens E}

/-- Weak Jacobian determinant of a self-map `u : E → E` on `Ω` relative to `μ`, defined pointwise
as the determinant of its canonical weak Fréchet derivative representative. -/
noncomputable def weakJacobianDet (μ : Measure E) (Ω : Opens E) (u : E → E) (x : E) : ℝ :=
  (weakFDerivOn μ Ω u x).det

/-- Definitional unfolding of `PaperLib.MeasureTheory.weakJacobianDet`. -/
theorem weakJacobianDet_def (μ : Measure E) (Ω : Opens E) (u : E → E) :
    weakJacobianDet μ Ω u = fun x ↦ (weakFDerivOn μ Ω u x).det := by
  rfl

@[simp, grind =]
theorem weakJacobianDet_apply (μ : Measure E) (Ω : Opens E) (u : E → E) (x : E) :
    weakJacobianDet μ Ω u x = (weakFDerivOn μ Ω u x).det := by
  rfl

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- If `U` is any weak Fréchet derivative of `u : E → E` on `Ω` relative to `μ`, then
`weakJacobianDet μ Ω u` agrees `μ`-almost everywhere on `Ω` with `x ↦ (U x).det`. -/
theorem HasWeakFDerivOn.weakJacobianDet_ae_eq {u : E → E} {U : E → E →L[ℝ] E}
    (h : HasWeakFDerivOn μ Ω u U) :
    weakJacobianDet μ Ω u =ᵐ[μ.restrict Ω] fun x ↦ (U x).det :=
  (HasWeakFDerivOn.weakFDerivOn_ae_eq h).mono fun _ hx ↦ by simp [hx]

/-- For a self-map `u : E → E` that is locally Lipschitz on `Ω`, `weakJacobianDet μ Ω u` agrees
`μ`-almost everywhere on `Ω` with `x ↦ (fderiv ℝ u x).det`. -/
theorem LocallyLipschitzOn.weakJacobianDet_ae_eq_fderiv_det [μ.IsAddHaarMeasure]
    {u : E → E} (hu : LocallyLipschitzOn Ω u) :
    weakJacobianDet μ Ω u =ᵐ[μ.restrict Ω] fun x ↦ (fderiv ℝ u x).det :=
  HasWeakFDerivOn.weakJacobianDet_ae_eq (hu.hasWeakFDerivOn_fderiv (μ := μ))

/-- For a self-map `u : E → E` that is `C¹` on `Ω`, `weakJacobianDet μ Ω u` agrees `μ`-almost
everywhere on `Ω` with `x ↦ (fderiv ℝ u x).det`. -/
theorem ContDiffOn.weakJacobianDet_ae_eq_fderiv_det [μ.IsAddHaarMeasure]
    {u : E → E} (hu : ContDiffOn ℝ 1 u Ω) :
    weakJacobianDet μ Ω u =ᵐ[μ.restrict Ω] fun x ↦ (fderiv ℝ u x).det := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact HasWeakFDerivOn.weakJacobianDet_ae_eq (hu.hasWeakFDerivOn_fderiv (μ := μ))

/-- For a globally `C¹` self-map `u : E → E`, `weakJacobianDet μ Ω u` agrees `μ`-almost everywhere
on `Ω` with `x ↦ (fderiv ℝ u x).det`. -/
theorem ContDiff.weakJacobianDet_ae_eq_fderiv_det [μ.IsAddHaarMeasure]
    {u : E → E} (hu : ContDiff ℝ 1 u) :
    weakJacobianDet μ Ω u =ᵐ[μ.restrict Ω] fun x ↦ (fderiv ℝ u x).det :=
  ContDiffOn.weakJacobianDet_ae_eq_fderiv_det hu.contDiffOn

/-- On a positive-dimensional Borel normed space `E`, the weak Jacobian determinant of `0 : E → E`
vanishes `μ`-almost everywhere on `Ω`. -/
theorem weakJacobianDet_zero (hdim : 1 ≤ Module.finrank ℝ E) :
    weakJacobianDet μ Ω (0 : E → E) =ᵐ[μ.restrict Ω] 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hdim⟩⟩
  refine (HasWeakFDerivOn.weakJacobianDet_ae_eq
    (hasWeakFDerivOn_zero (μ := μ) (Ω := Ω) (F := E))).trans ?_
  exact Eventually.of_forall fun _ ↦ by
    simp [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.det_zero' (Module.finBasis ℝ E)]

/-- On a positive-dimensional Borel normed space `E` with additive Haar measure `μ`, the weak
Jacobian determinant of every constant self-map vanishes `μ`-almost everywhere on `Ω`. -/
theorem weakJacobianDet_const [μ.IsAddHaarMeasure] (hdim : 1 ≤ Module.finrank ℝ E) (c : E) :
    weakJacobianDet μ Ω (fun _ : E ↦ c) =ᵐ[μ.restrict Ω] 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0, hdim⟩⟩
  refine (HasWeakFDerivOn.weakJacobianDet_ae_eq
    (hasWeakFDerivOn_const (μ := μ) (Ω := Ω) c)).trans ?_
  exact Eventually.of_forall fun _ ↦ by
    simp [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.det_zero' (Module.finBasis ℝ E)]

/-- Whole-space right-translation invariance of the weak Jacobian determinant: against an additive
Haar measure `μ`, `weakJacobianDet μ ⊤ (fun x ↦ u (x + x₀))` agrees `μ`-almost everywhere with
`x ↦ weakJacobianDet μ ⊤ u (x + x₀)`. -/
theorem weakJacobianDet_comp_add_right [μ.IsAddHaarMeasure] (u : E → E) (x₀ : E) :
    weakJacobianDet μ ⊤ (fun x ↦ u (x + x₀)) =ᵐ[μ] fun x ↦ weakJacobianDet μ ⊤ u (x + x₀) := by
  by_cases hex : ∃ U, HasWeakFDerivOn μ ⊤ u U
  · obtain ⟨U, hU⟩ := hex
    have hU_ae : weakJacobianDet μ ⊤ u =ᵐ[μ] fun y ↦ (U y).det := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        HasWeakFDerivOn.weakJacobianDet_ae_eq hU
    have hshift : (fun x ↦ weakJacobianDet μ ⊤ u (x + x₀)) =ᵐ[μ] fun x ↦ (U (x + x₀)).det :=
      (measurePreserving_add_right μ x₀).quasiMeasurePreserving.ae_eq_comp hU_ae
    have htr : HasWeakFDerivOn μ ⊤ (fun x ↦ u (x + x₀)) (fun x ↦ U (x + x₀)) :=
      hU.comp_add_right fun _ _ ↦ trivial
    have htr_ae : weakJacobianDet μ ⊤ (fun x ↦ u (x + x₀)) =ᵐ[μ] fun x ↦ (U (x + x₀)).det := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        HasWeakFDerivOn.weakJacobianDet_ae_eq htr
    exact htr_ae.trans hshift.symm
  · have hex' : ¬∃ W, HasWeakFDerivOn μ ⊤ (fun x ↦ u (x + x₀)) W := by
      rintro ⟨W, hW⟩
      refine hex ⟨fun y ↦ W (y - x₀), ?_⟩
      have hback := hW.comp_add_right (V := (⊤ : Opens E)) (h := -x₀) fun _ _ ↦ trivial
      simpa only [← sub_eq_add_neg, sub_add_cancel] using hback
    exact Eventually.of_forall fun x ↦ by
      simp [weakFDerivOn_of_not_exists hex, weakFDerivOn_of_not_exists hex']

/-- Whole-space shift invariance of the weak Jacobian determinant: against an additive Haar measure
`μ`, `weakJacobianDet μ ⊤ (fun x ↦ u (x - x₀))` agrees `μ`-almost everywhere with
`x ↦ weakJacobianDet μ ⊤ u (x - x₀)`. -/
theorem weakJacobianDet_comp_sub_const [μ.IsAddHaarMeasure] (u : E → E) (x₀ : E) :
    weakJacobianDet μ ⊤ (fun x ↦ u (x - x₀)) =ᵐ[μ] fun x ↦ weakJacobianDet μ ⊤ u (x - x₀) := by
  simpa only [sub_eq_add_neg] using weakJacobianDet_comp_add_right (μ := μ) u (-x₀)

end WeakJacobianBasic

/-! ### 3. Critical Sobolev–Jacobian `L^p` Integrability -/

section CriticalSobolevJacobian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}

/-- **Critical Sobolev–Jacobian `L^p` norm estimate.** On a finite-dimensional real inner product
space `E` with `1 ≤ Module.finrank ℝ E`, for `0 < p` and
`u ∈ \dot{W}^{1, (Module.finrank ℝ E) * p}(Ω, μ; E)`, the `L^p(Ω, μ)` extended seminorm of
`weakJacobianDet μ Ω u` is at most the `(Module.finrank ℝ E)`-th power of the `L^{n p}(Ω, μ)`
extended seminorm of `weakFDerivOn μ Ω u`. -/
theorem MemHomogeneousW1p.eLpNorm_weakJacobianDet_le (hdim : 1 ≤ Module.finrank ℝ E) {p : ℝ}
    (hp : 0 < p) {u : E → E}
    (hu : MemHomogeneousW1p μ Ω (ENNReal.ofReal (Module.finrank ℝ E * p)) u) :
    eLpNorm (weakJacobianDet μ Ω u) (ENNReal.ofReal p) (μ.restrict Ω) ≤
      eLpNorm (weakFDerivOn μ Ω u) (ENNReal.ofReal (Module.finrank ℝ E * p))
        (μ.restrict Ω) ^ Module.finrank ℝ E := by
  set n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdim
  have hULp := hu.memLp_weakFDerivOn
  have haesm : AEStronglyMeasurable (weakJacobianDet μ Ω u) (μ.restrict Ω) :=
    ContinuousLinearMap.continuous_det.comp_aestronglyMeasurable hULp.aestronglyMeasurable
  have hle : eLpNorm (weakJacobianDet μ Ω u) (ENNReal.ofReal p) (μ.restrict Ω) ≤
      eLpNorm (fun x ↦ ‖weakFDerivOn μ Ω u x‖ ^ (n : ℝ)) (ENNReal.ofReal p) (μ.restrict Ω) := by
    refine eLpNorm_mono_real haesm fun x ↦ ?_
    rw [Real.rpow_natCast, Real.norm_eq_abs, weakJacobianDet_apply]
    exact PaperLib.ContinuousLinearMap.abs_det_le_norm_pow (weakFDerivOn μ Ω u x)
  rw [eLpNorm_norm_rpow _ hULp.aestronglyMeasurable hn_pos, ← ENNReal.ofReal_mul hp.le,
    mul_comm p (n : ℝ), ENNReal.rpow_natCast] at hle
  exact hle

/-- **Critical Sobolev–Jacobian `L^p` integrability.** On a finite-dimensional real inner product
space `E` with `1 ≤ Module.finrank ℝ E`, if `0 < p` and
`u ∈ \dot{W}^{1, (Module.finrank ℝ E) * p}(Ω, μ; E)`, then `weakJacobianDet μ Ω u` belongs to
`L^p(Ω, μ; ℝ)`. -/
theorem MemHomogeneousW1p.memLp_weakJacobianDet (hdim : 1 ≤ Module.finrank ℝ E) {p : ℝ}
    (hp : 0 < p) {u : E → E}
    (hu : MemHomogeneousW1p μ Ω (ENNReal.ofReal (Module.finrank ℝ E * p)) u) :
    MemLp (weakJacobianDet μ Ω u) (ENNReal.ofReal p) (μ.restrict Ω) :=
  memLp_iff.2 ((hu.eLpNorm_weakJacobianDet_le hdim hp).trans_lt
    (ENNReal.pow_lt_top hu.memLp_weakFDerivOn.eLpNorm_lt_top))

/-- **Critical `L¹` integrability of the weak Jacobian.** On a finite-dimensional real inner
product space `E` with `1 ≤ Module.finrank ℝ E`, every `u ∈ \dot{W}^{1, dim E}(Ω, μ; E)` has
integrable weak Jacobian determinant on `Ω`. -/
theorem MemHomogeneousW1p.integrable_weakJacobianDet (hdim : 1 ≤ Module.finrank ℝ E) {u : E → E}
    (hu : MemHomogeneousW1p μ Ω (Module.finrank ℝ E) u) :
    Integrable (weakJacobianDet μ Ω u) (μ.restrict Ω) := by
  rw [← memLp_one_iff_integrable, ← ENNReal.ofReal_one]
  refine MemHomogeneousW1p.memLp_weakJacobianDet hdim zero_lt_one ?_
  simpa only [mul_one, ENNReal.ofReal_natCast] using hu

end CriticalSobolevJacobian

/-! ### 4. Planar Compact-Support Null-Lagrangian Identity and Sharpness -/

section PlanarNullLagrangian

private def planarAreaForm : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin 2)) :=
  LinearMap.mk₂ ℝ (fun v w ↦ v 0 * w 1 - v 1 * w 0)
    (fun v₁ v₂ w ↦ by simp; ring)
    (fun c v w ↦ by simp; ring)
    (fun v w₁ w₂ ↦ by simp; ring)
    (fun c v w ↦ by simp; ring)

private lemma isAlt_planarAreaForm : planarAreaForm.IsAlt := fun v ↦ by
  simp [planarAreaForm]; ring

private lemma det_eq_planarAreaForm
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    L.det = planarAreaForm (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis, Matrix.det_fin_two]
  simp [planarAreaForm, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr]
  ring

private lemma det_fderiv_eq_zero_of_notMem_tsupport
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∉ tsupport f) :
    (fderiv ℝ f z).det = 0 := by
  rw [fderiv_of_notMem_tsupport ℝ hz, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_zero,
    LinearMap.det_zero' (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]

/-- For any compactly supported `C¹` planar map `u : ℝ² → ℝ²`, the Jacobian determinant
`z ↦ (fderiv ℝ u z).det` is integrable with respect to Lebesgue measure. -/
theorem integrable_fderiv_det_of_hasCompactSupport
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    Integrable (fun z ↦ (fderiv ℝ u z).det) volume := by
  have hcont : Continuous fun z ↦ (fderiv ℝ u z).det :=
    ContinuousLinearMap.continuous_det.comp (hu.continuous_fderiv one_ne_zero)
  have hcpt : HasCompactSupport fun z ↦ (fderiv ℝ u z).det :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun z hz ↦ by
      by_contra hnot
      exact hz (det_fderiv_eq_zero_of_notMem_tsupport hnot)
  exact hcont.integrable_of_hasCompactSupport hcpt

/-- **Planar compact-support null-Lagrangian theorem.** For every compactly supported `C¹` planar
self-map `u : ℝ² → ℝ²`, the integral of its Jacobian determinant over `ℝ²` vanishes:
`∫ z, (fderiv ℝ u z).det = 0`. -/
theorem integral_fderiv_det_eq_zero_of_hasCompactSupport
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ∫ z, (fderiv ℝ u z).det = 0 := by
  obtain ⟨g, K, hK, -, hg, hlim⟩ :=
    hu.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hsupp isOpen_univ
      (subset_univ (tsupport u))
  have hlim1 : TendstoUniformly (fun n ↦ iteratedFDeriv ℝ 1 (g n)) (iteratedFDeriv ℝ 1 u) atTop :=
    hlim 1 le_rfl
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hlim1 1 zero_lt_one)
  let g' : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun n ↦ g (n + N₀)
  let K' : Set (EuclideanSpace ℝ (Fin 2)) := K ∪ tsupport u
  have hK' : IsCompact K' := hK.union hsupp.isCompact
  have hsmooth_int : ∀ n, ∫ z, (fderiv ℝ (g' n) z).det = 0 := fun n ↦ by
    have hgn_cd : ContDiff ℝ 2 (g' n) := (hg (n + N₀)).1.of_le (by simp)
    have hgn_supp : HasCompactSupport (g' n) :=
      HasCompactSupport.of_support_subset_isCompact hK
        ((subset_tsupport _).trans (hg (n + N₀)).2)
    simp_rw [det_eq_planarAreaForm]
    exact integral_bilinForm_fderiv_apply_eq_zero_of_isAlt isAlt_planarAreaForm hgn_cd hgn_supp
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  have hdu_cont : Continuous fun z ↦ ‖fderiv ℝ u z‖ := (hu.continuous_fderiv one_ne_zero).norm
  obtain ⟨M, hM_nn, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖fderiv ℝ u z‖ ≤ M := by
    rcases (tsupport u).eq_empty_or_nonempty with hempty | hne
    · refine ⟨0, le_rfl, fun z ↦ ?_⟩
      have hz : z ∉ tsupport u := by simp [hempty]
      simp [fderiv_of_notMem_tsupport ℝ hz]
    · obtain ⟨z₀, -, hz₀⟩ := hsupp.isCompact.exists_isMaxOn hne hdu_cont.continuousOn
      refine ⟨‖fderiv ℝ u z₀‖, norm_nonneg _, fun z ↦ ?_⟩
      by_cases hz : z ∈ tsupport u
      · exact hz₀ hz
      · simp [fderiv_of_notMem_tsupport ℝ hz]
  have hfderiv_tend : ∀ z, Tendsto (fun n ↦ fderiv ℝ (g' n) z) atTop (𝓝 (fderiv ℝ u z)) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hlim1 ε hε)
    refine ⟨N₁, fun n hn ↦ ?_⟩
    have hdist := hN₁ (n + N₀) (by omega) z
    have hgn1 : ContDiff ℝ 1 (g' n) := (hg (n + N₀)).1.of_le (by simp)
    rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (f := u) (g := g' n)
      hu.contDiffAt hgn1.contDiffAt, norm_iteratedFDeriv_one,
      fderiv_sub (hu.differentiable one_ne_zero z) (hgn1.differentiable one_ne_zero z),
      norm_sub_rev] at hdist
    simpa only [dist_eq_norm] using hdist
  have hdet_tend : ∀ z, Tendsto (fun n ↦ (fderiv ℝ (g' n) z).det) atTop
      (𝓝 ((fderiv ℝ u z).det)) :=
    fun z ↦ (ContinuousLinearMap.continuous_det.tendsto _).comp (hfderiv_tend z)
  have hbound : ∀ n z, ‖(fderiv ℝ (g' n) z).det‖ ≤ K'.indicator (fun _ ↦ (M + 1) ^ 2) z := by
    intro n z
    by_cases hzK : z ∈ K'
    · rw [indicator_of_mem hzK, Real.norm_eq_abs]
      have hdist : ‖fderiv ℝ (g' n) z - fderiv ℝ u z‖ < 1 := by
        have hd := hN₀ (n + N₀) (Nat.le_add_left N₀ n) z
        have hgn1 : ContDiff ℝ 1 (g' n) := (hg (n + N₀)).1.of_le (by simp)
        rw [dist_eq_norm, ← iteratedFDeriv_sub_apply (f := u) (g := g' n)
          hu.contDiffAt hgn1.contDiffAt, norm_iteratedFDeriv_one,
          fderiv_sub (hu.differentiable one_ne_zero z) (hgn1.differentiable one_ne_zero z),
          norm_sub_rev] at hd
        exact hd
      have hnorm : ‖fderiv ℝ (g' n) z‖ ≤ M + 1 := by
        have h1 := norm_sub_norm_le (fderiv ℝ (g' n) z) (fderiv ℝ u z)
        linarith [hM z]
      calc |(fderiv ℝ (g' n) z).det|
          ≤ ‖fderiv ℝ (g' n) z‖ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
            PaperLib.ContinuousLinearMap.abs_det_le_norm_pow (fderiv ℝ (g' n) z)
        _ = ‖fderiv ℝ (g' n) z‖ ^ 2 := by simp
        _ ≤ (M + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    · have hz_not_gn : z ∉ tsupport (g' n) :=
        fun h ↦ hzK (Or.inl ((hg (n + N₀)).2 h))
      simp [indicator_of_notMem hzK, det_fderiv_eq_zero_of_notMem_tsupport hz_not_gn]
  have hint_dom : Integrable (K'.indicator fun _ : EuclideanSpace ℝ (Fin 2) ↦ (M + 1) ^ 2)
      volume :=
    (integrableOn_const hK'.measure_lt_top.ne).integrable_indicator hK'.measurableSet
  have hlim_int : Tendsto (fun n ↦ ∫ z, (fderiv ℝ (g' n) z).det) atTop
      (𝓝 (∫ z, (fderiv ℝ u z).det)) :=
    tendsto_integral_of_dominated_convergence _
      (fun n ↦ (ContinuousLinearMap.continuous_det.comp
        ((hg (n + N₀)).1.continuous_fderiv (by simp))).aestronglyMeasurable)
      hint_dom
      (fun n ↦ Eventually.of_forall (hbound n))
      (Eventually.of_forall hdet_tend)
  exact tendsto_nhds_unique hlim_int (by simp [hsmooth_int])

/-- **Weak-Jacobian form of the planar compact-support null-Lagrangian theorem.** For every
compactly supported `C¹` planar map `u : ℝ² → ℝ²`, `∫ z, weakJacobianDet volume ⊤ u z = 0`. -/
theorem integral_weakJacobianDet_eq_zero_of_hasCompactSupport
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiff ℝ 1 u) (hsupp : HasCompactSupport u) :
    ∫ z, weakJacobianDet volume ⊤ u z = 0 := by
  have hae : weakJacobianDet volume ⊤ u =ᵐ[volume] fun z ↦ (fderiv ℝ u z).det := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      ContDiff.weakJacobianDet_ae_eq_fderiv_det (μ := volume) (Ω := ⊤) hu
  rw [integral_congr_ae hae]
  exact integral_fderiv_det_eq_zero_of_hasCompactSupport hu hsupp

/-- Coordinatewise arctangent diffeomorphism `z ↦ (arctan (z 0), arctan (z 1))` on `ℝ²`, serving
as a smooth globally bounded witness that compact support cannot be omitted from
`integral_fderiv_det_eq_zero_of_hasCompactSupport`. -/
noncomputable def planarArctanMap (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ Real.arctan (z i)

/-- Definitional unfolding of `PaperLib.MeasureTheory.planarArctanMap`. -/
theorem planarArctanMap_def (z : EuclideanSpace ℝ (Fin 2)) :
    planarArctanMap z = WithLp.toLp 2 fun i ↦ Real.arctan (z i) := by
  rfl

@[simp, grind =]
theorem planarArctanMap_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarArctanMap z i = Real.arctan (z i) := by
  rfl

/-- `planarArctanMap` is smooth (`C^∞`) on `ℝ²`. -/
theorem contDiff_planarArctanMap {n : WithTop ℕ∞} : ContDiff ℝ n planarArctanMap := by
  change ContDiff ℝ n ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
    fun (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ Real.arctan (z i))
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  exact Real.contDiff_arctan.comp
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

/-- `planarArctanMap` belongs to the homogeneous Sobolev class `\dot{W}^{1,∞}(ℝ², volume; ℝ²)`. -/
theorem memHomogeneousW1p_infty_planarArctanMap :
    MemHomogeneousW1p volume ⊤ ∞ planarArctanMap := by
  have hlip : LipschitzWith 1 planarArctanMap := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    have h1 : LipschitzWith 1 Real.arctan :=
      lipschitzWith_of_nnNorm_deriv_le Real.differentiable_arctan fun t ↦ by
        rw [congrFun Real.deriv_arctan t, one_div, ← NNReal.coe_le_coe, coe_nnNorm,
          Real.norm_eq_abs, abs_of_pos (by positivity), NNReal.coe_one]
        exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg t])
    have hd : dist (Real.arctan (x i)) (Real.arctan (y i)) ≤ dist (x i) (y i) := by
      simpa using h1.dist_le_mul (x i) (y i)
    exact sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr hd
  exact LipschitzWith.memHomogeneousW1p_infty hlip

/-- Pointwise Jacobian determinant of `planarArctanMap`:
`(fderiv ℝ planarArctanMap z).det = (1 + (z 0) ^ 2)⁻¹ * (1 + (z 1) ^ 2)⁻¹`. -/
theorem fderiv_planarArctanMap_det (z : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ planarArctanMap z).det = (1 + (z 0) ^ 2)⁻¹ * (1 + (z 1) ^ 2)⁻¹ := by
  let pL : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hcoord : ∀ i : Fin 2,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ planarArctanMap w i)
        ((1 + (z i) ^ 2)⁻¹ • pL i) z := fun i ↦ by
    have hcomp := (Real.hasDerivAt_arctan (z i)).comp_hasFDerivAt z (pL i).hasFDerivAt
    simpa only [planarArctanMap_apply, Function.comp_def, one_div, pL, EuclideanSpace.proj,
      ContinuousLinearMap.coe_coe, LinearIsometryEquiv.coe_coe, PiLp.proj_apply] using hcomp
  have hpi : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦ planarArctanMap w i)
      (ContinuousLinearMap.pi fun i ↦ (1 + (z i) ^ 2)⁻¹ • pL i) z :=
    hasFDerivAt_pi.mpr hcoord
  have hfd : HasFDerivAt planarArctanMap
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ (1 + (z i) ^ 2)⁻¹ • pL i)) z :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp z hpi
  rw [hfd.fderiv, det_eq_planarAreaForm]
  simp [planarAreaForm, pL, EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.single,
    PiLp.single_apply]

/-- The Jacobian determinant of `planarArctanMap` is integrable on `ℝ²`. -/
theorem integrable_fderiv_planarArctanMap_det :
    Integrable (fun z ↦ (fderiv ℝ planarArctanMap z).det) volume := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  have heq : (fun z ↦ (fderiv ℝ planarArctanMap z).det) =
      (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) ∘ e :=
    funext fun z ↦ fderiv_planarArctanMap_det z
  rw [heq]
  exact he.integrable_comp_of_integrable hprod

/-- **Non-compact-support sharpness witness.** Without `HasCompactSupport`, the smooth globally
bounded map `planarArctanMap : ℝ² → ℝ²` has integrable Jacobian determinant with integral
`∫ z, (fderiv ℝ planarArctanMap z).det = π²`. -/
theorem integral_fderiv_planarArctanMap_det :
    ∫ z, (fderiv ℝ planarArctanMap z).det = Real.pi ^ 2 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have heq : (fun z ↦ (fderiv ℝ planarArctanMap z).det) =
      fun z ↦ (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) (e z) :=
    funext fun z ↦ fderiv_planarArctanMap_det z
  rw [heq, he.integral_comp e.measurableEmbedding
      (fun p : ℝ × ℝ ↦ (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹),
    Measure.volume_eq_prod,
    integral_prod_mul (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (fun y : ℝ ↦ (1 + y ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, sq]

/-- Compact support cannot be omitted from `integral_fderiv_det_eq_zero_of_hasCompactSupport`:
`∫ z, (fderiv ℝ planarArctanMap z).det ≠ 0`. -/
theorem integral_fderiv_planarArctanMap_det_ne_zero :
    ∫ z, (fderiv ℝ planarArctanMap z).det ≠ 0 := by
  rw [integral_fderiv_planarArctanMap_det]
  positivity

end PlanarNullLagrangian

end PaperLib.MeasureTheory
