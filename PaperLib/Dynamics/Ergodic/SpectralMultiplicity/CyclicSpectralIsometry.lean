module

public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Circle Spectral Measures and the Cyclic Spectral Isometry on `UnitAddCircle`

For a unitary operator `U : H →L[ℂ] H` (`hU : U ∈ unitary (H →L[ℂ] H)`) on a complex Hilbert space
`H`, this module transports the continuous functional calculus projection-valued measure on
`Metric.sphere (0 : ℂ) 1` to `UnitAddCircle = AddCircle (1 : ℝ)`, proves Fourier moment and
`{0}`-atom characterizations, and constructs the canonical cyclic spectral isometry
`PaperLib.MeasureTheory.cyclicSpectralIsometry U hU ξ` on
`Lp ℂ 2 (unitarySpectralMeasure U hU ξ)` intertwining `U` with pointwise multiplication by
`fourier (-1)` as well as its Hilbert direct-sum counterpart
`PaperLib.MeasureTheory.fourierNegOneMulLpSum`.

## Main declarations

- Circle spectral PVM and scalar spectral measures (`PaperLib.MeasureTheory`):
  `circleToUnitAddCircle`, `eq_of_forall_integral_fourier_eq`,
  `ae_eq_zero_of_forall_integral_fourier_mul_eq_zero`,
  `unitaryAddCirclePVM`, `unitarySpectralMeasure`, `unitarySpectralMeasure_univ`,
  `isProbabilityMeasure_unitarySpectralMeasure`, `unitaryAddCirclePVM_integral_fourier_neg`,
  `inner_unitary_pow_eq_integral_fourier_neg`, `inner_unitary_pow_left_eq_integral_fourier`,
  `inner_unitary_zpow_eq_integral_fourier_neg`, `inner_unitary_zpow_left_eq_integral_fourier`,
  `unitaryAddCirclePVM_proj_singleton_zero_fixed`,
  `unitaryAddCirclePVM_proj_singleton_zero_eq_self_iff`,
  `unitarySpectralMeasure_singleton_zero_eq_zero_of_forall_fixed`,
  `intertwine_unitary_zpow`, `unitarySpectralMeasure_intertwine`.
- Cyclic spectral isometry and direct-sum multiplication (`PaperLib.MeasureTheory`):
  `unitaryCyclicSubspace`, `fourierMulLp`, `fourierMulLp_zero`, `fourierMulLp_add`,
  `fourierNegOneMulLp`, `fourierMulLpSum`, `fourierNegOneMulLpSum`, `fourierNegOneMulLpSum_apply`,
  `cyclicSpectralIsometry`, `cyclicSpectralIsometry_indicatorConstLp`,
  `cyclicSpectralIsometry_toLp_continuousMap`, `unitary_cyclicSpectralIsometry`,
  `unitary_zpow_cyclicSpectralIsometry`, `range_cyclicSpectralIsometry`,
  `unitaryCyclicSubspace_eq_topologicalClosure_span_proj`,
  `unitarySpectralMeasure_cyclicSpectralIsometry`,
  `inner_cyclicSpectralIsometry_eq_zero_of_proj_orthog`,
  `inner_cyclicSpectralIsometry_eq_zero_of_zpow_orthog`.

## References

- P. R. Halmos, *Introduction to Hilbert Space: And the Theory of Spectral Multiplicity*,
  AMS Chelsea Publishing, Providence, RI (1998), ISBN `978-0-8218-1378-2`.
- M. G. Nadkarni, *Spectral Theory of Dynamical Systems*, Birkhäuser, Basel (1998),
  DOI `10.1007/978-3-0348-8841-7`.
- M. Reed and B. Simon, *Methods of Modern Mathematical Physics*, Vol. I, Academic Press (1972),
  DOI `10.1016/b978-0-12-585001-8.x5001-6`.
-/

public section

noncomputable section

open _root_.MeasureTheory Filter Function Set TauCeti Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 1. Circle spectral PVM and scalar spectral measures on `UnitAddCircle` -/

section CircleMeasure

/-- Homeomorphism from `Metric.sphere (0 : ℂ) 1` to `UnitAddCircle = AddCircle (1 : ℝ)`, normalized
so that the inverse map sends `θ` to `fourier (-1) θ`. -/
def circleToUnitAddCircle : Metric.sphere (0 : ℂ) 1 ≃ₜ UnitAddCircle :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.trans (Homeomorph.neg UnitAddCircle)

/-- Definitional unfolding of `PaperLib.MeasureTheory.circleToUnitAddCircle`. -/
lemma circleToUnitAddCircle_def :
    circleToUnitAddCircle =
      (AddCircle.homeomorphCircle one_ne_zero).symm.trans (Homeomorph.neg UnitAddCircle) := by
  rfl

/-- `PaperLib.MeasureTheory.circleToUnitAddCircle` maps `(1 : Circle)` to `0`. -/
@[simp, grind =]
theorem circleToUnitAddCircle_one : circleToUnitAddCircle (1 : Circle) = 0 := by
  change -((AddCircle.homeomorphCircle one_ne_zero).symm (1 : Circle)) = 0
  rw [neg_eq_zero, Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_zero]

/-- The inverse of `PaperLib.MeasureTheory.circleToUnitAddCircle` maps `0` to `(1 : Circle)`. -/
@[simp, grind =]
theorem circleToUnitAddCircle_symm_zero : circleToUnitAddCircle.symm 0 = (1 : Circle) :=
  circleToUnitAddCircle.symm_apply_eq.mpr circleToUnitAddCircle_one.symm

/-- Coercing `circleToUnitAddCircle.symm θ` to `ℂ` yields `fourier (-1) θ`. -/
@[simp, grind =]
theorem coe_circleToUnitAddCircle_symm (θ : UnitAddCircle) :
    ((circleToUnitAddCircle.symm θ : Metric.sphere (0 : ℂ) 1) : ℂ) = fourier (-1) θ := by
  change (AddCircle.homeomorphCircle one_ne_zero (-θ) : ℂ) = fourier (-1) θ
  rw [AddCircle.homeomorphCircle_apply, fourier_apply, neg_one_zsmul]

/-- Integer powers of `(circleToUnitAddCircle.symm θ : ℂ)` evaluate to `fourier (-k) θ`. -/
theorem coe_circleToUnitAddCircle_symm_zpow (k : ℤ) (θ : UnitAddCircle) :
    ((circleToUnitAddCircle.symm θ : Metric.sphere (0 : ℂ) 1) : ℂ) ^ k = fourier (-k) θ := by
  rw [coe_circleToUnitAddCircle_symm]
  have hne : (fourier (-1) θ : ℂ) ≠ 0 := by
    rw [← coe_circleToUnitAddCircle_symm]; exact Circle.coe_ne_zero _
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one₀ hne, ih, ← fourier_add]; congr 2; abel
  | pred n ih =>
    have hinv : (fourier (-1) θ)⁻¹ = fourier 1 θ :=
      inv_eq_of_mul_eq_one_right (by rw [← fourier_add]; simp)
    rw [zpow_sub_one₀ hne, ih, hinv, ← fourier_add]; congr 2; abel

/-- Natural powers of `(circleToUnitAddCircle.symm θ : ℂ)` evaluate to `fourier (-(n : ℤ)) θ`. -/
theorem coe_circleToUnitAddCircle_symm_pow (n : ℕ) (θ : UnitAddCircle) :
    ((circleToUnitAddCircle.symm θ : Metric.sphere (0 : ℂ) 1) : ℂ) ^ n = fourier (-(n : ℤ)) θ := by
  simpa only [zpow_natCast] using coe_circleToUnitAddCircle_symm_zpow (n : ℤ) θ

private lemma fourier_comp_circleToUnitAddCircle (k : ℤ) (z : Metric.sphere (0 : ℂ) 1) :
    fourier (-k) (circleToUnitAddCircle z) = (z : ℂ) ^ k := by
  rw [← coe_circleToUnitAddCircle_symm_zpow k (circleToUnitAddCircle z),
    Homeomorph.symm_apply_apply]

private lemma clm_eq_zero_of_forall_fourier (L : C(UnitAddCircle, ℂ) →L[ℂ] ℂ)
    (h : ∀ k : ℤ, L (fourier k) = 0) : L = 0 := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hspan : Submodule.span ℂ (range (fourier (T := 1))) ≤ LinearMap.ker L.toLinearMap :=
    Submodule.span_le.mpr <| range_subset_iff.mpr h
  have htop := (Submodule.span ℂ (range (fourier (T := 1)))).topologicalClosure_minimal hspan
    L.isClosed_ker
  rw [span_fourier_closure_eq_top] at htop
  ext f; exact htop (Submodule.mem_top : f ∈ ⊤)

/-- Two finite Borel measures on `UnitAddCircle` with equal integer Fourier integrals are equal. -/
theorem eq_of_forall_integral_fourier_eq {μ ν : Measure UnitAddCircle} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν]
    (h : ∀ k : ℤ, ∫ θ : UnitAddCircle, fourier k θ ∂μ = ∫ θ : UnitAddCircle, fourier k θ ∂ν) :
    μ = ν := by
  have hint (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ] (f : C(UnitAddCircle, ℂ)) :
      Integrable f ρ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let L (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ] : C(UnitAddCircle, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ θ, f θ ∂ρ
        map_add' := fun f g ↦ integral_add (hint ρ f) (hint ρ g)
        map_smul' := fun c f ↦ by
          simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
          exact integral_const_mul c _ }
      (ρ.real univ) fun f ↦ by
        simpa [mul_comm] using
          norm_integral_le_of_norm_le_const (μ := ρ) (Eventually.of_forall f.norm_coe_le_norm)
  have hzero := clm_eq_zero_of_forall_fourier (L μ - L ν) fun k ↦ sub_eq_zero.mpr (h k)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  let fc : C(UnitAddCircle, ℂ) := ⟨fun θ ↦ (f θ : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hfc : (L μ - L ν) fc = 0 := by rw [hzero]; rfl
  exact Complex.ofReal_injective (by simpa [L, fc, integral_complex_ofReal, sub_eq_zero] using hfc)

/-- An `Integrable` function `f : UnitAddCircle → ℂ` whose products with all `fourier k` have
zero integral vanishes `μ`-almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_fourier_mul_eq_zero {μ : Measure UnitAddCircle}
    {f : UnitAddCircle → ℂ} (hf : Integrable f μ)
    (h : ∀ k : ℤ, ∫ θ : UnitAddCircle, fourier k θ * f θ ∂μ = 0) : f =ᵐ[μ] 0 := by
  have hint (φ : C(UnitAddCircle, ℂ)) : Integrable (fun θ ↦ φ θ * f θ) μ :=
    hf.bdd_smul ‖φ‖ φ.continuous.aestronglyMeasurable (Eventually.of_forall φ.norm_coe_le_norm)
  let L : C(UnitAddCircle, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ ∫ θ, φ θ * f θ ∂μ
        map_add' := fun φ ψ ↦ by
          simp_rw [ContinuousMap.add_apply, add_mul]; exact integral_add (hint φ) (hint ψ)
        map_smul' := fun c φ ↦ by
          simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
          exact integral_const_mul c _ }
      (∫ θ, ‖f θ‖ ∂μ) fun φ ↦ by
        refine (norm_integral_le_of_norm_le (hf.norm.const_mul ‖φ‖)
          (Eventually.of_forall fun θ ↦ ?_)).trans_eq (by rw [integral_const_mul, mul_comm])
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm θ) (norm_nonneg _)
  have hzero := clm_eq_zero_of_forall_fourier L h
  refine hf.ae_eq_zero_of_forall_integral_smul_eq_zero fun φ ↦ ?_
  let φc : C(UnitAddCircle, ℂ) := ⟨fun θ ↦ (φ θ : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  have h0 : L φc = 0 := by rw [hzero]; rfl
  simpa [L, φc, Complex.real_smul] using h0

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **projection-valued spectral measure** on `UnitAddCircle` associated with a unitary
operator `U : H →L[ℂ] H`, pushing `unitarySpectralPVM U hU` along `circleToUnitAddCircle`. -/
def unitaryAddCirclePVM (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    ProjValMeasure UnitAddCircle H :=
  (unitarySpectralPVM U hU).map circleToUnitAddCircle circleToUnitAddCircle.continuous.measurable

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitaryAddCirclePVM`. -/
lemma unitaryAddCirclePVM_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) :
    unitaryAddCirclePVM U hU =
      (unitarySpectralPVM U hU).map circleToUnitAddCircle
        circleToUnitAddCircle.continuous.measurable := by rfl

/-- The **scalar spectral measure** on `UnitAddCircle` of a unitary operator `U` at `ξ : H`. -/
def unitarySpectralMeasure (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    Measure UnitAddCircle :=
  (unitaryAddCirclePVM U hU).diag ξ

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitarySpectralMeasure`. -/
lemma unitarySpectralMeasure_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    unitarySpectralMeasure U hU ξ = (unitaryAddCirclePVM U hU).diag ξ := by rfl

instance instIsFiniteMeasureUnitarySpectralMeasure (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ξ : H) : IsFiniteMeasure (unitarySpectralMeasure U hU ξ) := by
  rw [unitarySpectralMeasure_def]; infer_instance

/-- Total mass of `PaperLib.MeasureTheory.unitarySpectralMeasure U hU ξ` equals `‖ξ‖ₑ ^ 2`. -/
@[simp, grind =]
theorem unitarySpectralMeasure_univ (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    unitarySpectralMeasure U hU ξ Set.univ = ‖ξ‖ₑ ^ 2 :=
  (unitaryAddCirclePVM U hU).diag_univ ξ

/-- For any unit vector `‖ξ‖ = 1`, `unitarySpectralMeasure U hU ξ` is a probability measure. -/
theorem isProbabilityMeasure_unitarySpectralMeasure (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    {ξ : H} (hξ : ‖ξ‖ = 1) : IsProbabilityMeasure (unitarySpectralMeasure U hU ξ) :=
  ⟨by rw [unitarySpectralMeasure_univ, ← ofReal_norm, hξ, ENNReal.ofReal_one, one_pow]⟩

/-- Integrating `fourier (-k)` against `unitaryAddCirclePVM U hU` recovers `(U ^ k : H →L[ℂ] H)`. -/
theorem unitaryAddCirclePVM_integral_fourier_neg (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (k : ℤ) :
    (unitaryAddCirclePVM U hU).integral (BoundedBorelFunction.ofContinuousMap (fourier (-k))) =
      (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  rw [unitaryAddCirclePVM_def, ProjValMeasure.integral_map]
  let gmap : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtype_val.zpow₀ k fun z ↦
      Or.inl (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero))⟩
  have hpull : BoundedBorelFunction.compStarAlgHom' circleToUnitAddCircle
      circleToUnitAddCircle.continuous.measurable
        (BoundedBorelFunction.ofContinuousMap (fourier (-k))) =
      BoundedBorelFunction.ofContinuousMap gmap := by
    ext z
    simp only [BoundedBorelFunction.compStarAlgHom'_apply,
      BoundedBorelFunction.ofContinuousMap_apply]
    exact fourier_comp_circleToUnitAddCircle k z
  rw [hpull]; exact unitarySpectralPVM_integral_zpow U hU k

/-- Integrating `fourier (-1)` against `unitaryAddCirclePVM U hU` recovers `U`. -/
@[simp]
theorem unitaryAddCirclePVM_integral_fourier_neg_one (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) :
    (unitaryAddCirclePVM U hU).integral (BoundedBorelFunction.ofContinuousMap (fourier (-1))) =
      U := by simpa using unitaryAddCirclePVM_integral_fourier_neg U hU 1

/-- Integer-power Fourier moment formula in the second inner-product slot. -/
theorem inner_unitary_zpow_eq_integral_fourier_neg (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (k : ℤ) (ξ : H) :
    ⟪ξ, (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ⟫_ℂ =
      ∫ θ : UnitAddCircle, fourier (-k) θ ∂(unitarySpectralMeasure U hU ξ) := by
  have h := (unitaryAddCirclePVM U hU).integral_diag_eq_inner_integral
    (BoundedBorelFunction.ofContinuousMap (fourier (-k))) ξ
  rw [unitaryAddCirclePVM_integral_fourier_neg, ← unitarySpectralMeasure_def] at h
  simpa only [BoundedBorelFunction.ofContinuousMap_apply] using h.symm

/-- Natural-power Fourier moment formula in the second inner-product slot. -/
theorem inner_unitary_pow_eq_integral_fourier_neg (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (n : ℕ) (ξ : H) :
    ⟪ξ, (U ^ n) ξ⟫_ℂ =
      ∫ θ : UnitAddCircle, fourier (-(n : ℤ)) θ ∂(unitarySpectralMeasure U hU ξ) := by
  simpa only [zpow_natCast, SubmonoidClass.coe_pow] using
    inner_unitary_zpow_eq_integral_fourier_neg U hU n ξ

/-- Integer-power Fourier moment formula in the first inner-product slot. -/
theorem inner_unitary_zpow_left_eq_integral_fourier (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (k : ℤ) (ξ : H) :
    ⟪(((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ, ξ⟫_ℂ =
      ∫ θ : UnitAddCircle, fourier k θ ∂(unitarySpectralMeasure U hU ξ) := by
  rw [← inner_conj_symm _ ξ, inner_unitary_zpow_eq_integral_fourier_neg U hU k ξ, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
  dsimp only; rw [← fourier_neg, neg_neg]

/-- Natural-power Fourier moment formula in the first inner-product slot. -/
theorem inner_unitary_pow_left_eq_integral_fourier (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (n : ℕ) (ξ : H) :
    ⟪(U ^ n) ξ, ξ⟫_ℂ =
      ∫ θ : UnitAddCircle, fourier (n : ℤ) θ ∂(unitarySpectralMeasure U hU ξ) := by
  simpa only [zpow_natCast, SubmonoidClass.coe_pow] using
    inner_unitary_zpow_left_eq_integral_fourier U hU n ξ

/-- Diagonal spectral measure of `B` vanishes at `ξ` iff the projection `P.proj B hB ξ` is `0`. -/
theorem pvm_diag_apply_eq_zero_iff {X : Type*} [MeasurableSpace X] (P : ProjValMeasure X H)
    {B : Set X} (hB : MeasurableSet B) (ξ : H) :
    P.diag ξ B = 0 ↔ P.proj B hB ξ = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖P.proj B hB ξ‖), P.norm_sq_proj_apply B hB ξ,
    ENNReal.toReal_eq_zero_iff]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right (measure_ne_top (P.diag ξ) B)⟩

/-- A vector `w` is fixed by `P.proj B hB` iff `P.diag w Bᶜ = 0`. -/
theorem pvm_proj_apply_eq_self_iff {X : Type*} [MeasurableSpace X] (P : ProjValMeasure X H)
    {B : Set X} (hB : MeasurableSet B) (w : H) :
    P.proj B hB w = w ↔ P.diag w Bᶜ = 0 := by
  rw [pvm_diag_apply_eq_zero_iff P hB.compl w, P.proj_compl B hB,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm]

/-- Every vector in the range of the `{0}`-spectral projection of `unitaryAddCirclePVM U hU` is
fixed by `U`. -/
theorem unitaryAddCirclePVM_proj_singleton_zero_fixed (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    U ((unitaryAddCirclePVM U hU).proj {0} (measurableSet_singleton 0) ξ) =
      (unitaryAddCirclePVM U hU).proj {0} (measurableSet_singleton 0) ξ := by
  let P := unitaryAddCirclePVM U hU
  have h0 : MeasurableSet ({0} : Set UnitAddCircle) := measurableSet_singleton 0
  have hsym : BoundedBorelFunction.ofContinuousMap (fourier (-1)) *
      BoundedBorelFunction.indicator {0} h0 1 = BoundedBorelFunction.indicator {0} h0 1 := by
    ext θ; by_cases hθ : θ = 0 <;> simp [hθ]
  change U (P.proj {0} h0 ξ) = P.proj {0} h0 ξ
  rw [← unitaryAddCirclePVM_integral_fourier_neg_one U hU, ← P.integral_indicator h0,
    ← mul_apply_eq_comp, ← map_mul, hsym]

/-- Every `U`-fixed vector `U w = w` is fixed by the `{0}`-spectral projection of
`unitaryAddCirclePVM U hU`. -/
theorem unitaryAddCirclePVM_proj_singleton_zero_eq_self_of_fixed (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {w : H} (hw : U w = w) :
    (unitaryAddCirclePVM U hU).proj {0} (measurableSet_singleton 0) w = w := by
  let P := unitaryAddCirclePVM U hU
  have h0 : MeasurableSet ({0} : Set UnitAddCircle) := measurableSet_singleton 0
  rw [pvm_proj_apply_eq_self_iff P h0 w]
  have hint : P.integral (BoundedBorelFunction.ofContinuousMap (fourier (-1)) - 1) w = 0 := by
    rw [map_sub, map_one, sub_apply, one_apply_eq_self,
      unitaryAddCirclePVM_integral_fourier_neg_one, hw, sub_self]
  have hae : ∀ᵐ θ ∂(P.diag w), θ = 0 := by
    filter_upwards [(P.integral_apply_eq_zero_iff _ w).mp hint] with θ hθ
    have h1 : fourier (-1) θ = (1 : ℂ) := sub_eq_zero.mp (by simpa using hθ)
    rw [← coe_circleToUnitAddCircle_symm] at h1
    have h2 := congrArg circleToUnitAddCircle (Subtype.ext h1 : circleToUnitAddCircle.symm θ = 1)
    rw [Homeomorph.apply_symm_apply] at h2
    exact h2.trans circleToUnitAddCircle_one
  exact measure_mono_null (fun θ (hθ : θ ∉ ({0} : Set UnitAddCircle)) ↦ by simpa using hθ)
    (ae_iff.mp hae)

/-- A vector `w : H` is fixed by the `{0}`-spectral projection of `unitaryAddCirclePVM U hU` iff
`U w = w`. -/
theorem unitaryAddCirclePVM_proj_singleton_zero_eq_self_iff (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (w : H) :
    (unitaryAddCirclePVM U hU).proj {0} (measurableSet_singleton 0) w = w ↔ U w = w :=
  ⟨fun h ↦ by simpa [h] using unitaryAddCirclePVM_proj_singleton_zero_fixed U hU w,
    unitaryAddCirclePVM_proj_singleton_zero_eq_self_of_fixed U hU⟩

/-- If `U` has no nonzero fixed vectors, then `unitarySpectralMeasure U hU ξ {0} = 0` for every
`ξ : H`. -/
theorem unitarySpectralMeasure_singleton_zero_eq_zero_of_forall_fixed (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (hfix : ∀ w : H, U w = w → w = 0) (ξ : H) :
    unitarySpectralMeasure U hU ξ {0} = 0 := by
  rw [unitarySpectralMeasure_def,
    pvm_diag_apply_eq_zero_iff (unitaryAddCirclePVM U hU) (measurableSet_singleton 0) ξ]
  exact hfix _ (unitaryAddCirclePVM_proj_singleton_zero_fixed U hU ξ)

/-- A linear isometry intertwining `U₁` and `U₂` intertwines all integer unitary powers. -/
theorem intertwine_unitary_zpow {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {U₁ : H₁ →L[ℂ] H₁} (hU₁ : U₁ ∈ unitary (H₁ →L[ℂ] H₁)) {U₂ : H₂ →L[ℂ] H₂}
    (hU₂ : U₂ ∈ unitary (H₂ →L[ℂ] H₂)) (V : H₁ →ₗᵢ[ℂ] H₂) (hV : ∀ x, V (U₁ x) = U₂ (V x))
    (k : ℤ) (x : H₁) :
    V ((((⟨U₁, hU₁⟩ : unitary (H₁ →L[ℂ] H₁)) ^ k : unitary _) : H₁ →L[ℂ] H₁) x) =
      (((⟨U₂, hU₂⟩ : unitary (H₂ →L[ℂ] H₂)) ^ k : unitary _) : H₂ →L[ℂ] H₂) (V x) := by
  have hpow (n : ℕ) (y : H₁) : V ((U₁ ^ n) y) = (U₂ ^ n) (V y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hV, ih]
  induction k using Int.induction_on with
  | zero => simp
  | succ n _ =>
    rw [← Nat.cast_succ, zpow_natCast, zpow_natCast, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
    exact hpow (n + 1) x
  | pred n _ =>
    rw [show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_neg, zpow_natCast,
      zpow_natCast]
    let u₁ : unitary (H₁ →L[ℂ] H₁) := ⟨U₁, hU₁⟩ ^ (n + 1)
    let u₂ : unitary (H₂ →L[ℂ] H₂) := ⟨U₂, hU₂⟩ ^ (n + 1)
    let y : H₁ := ((u₁⁻¹ : unitary _) : H₁ →L[ℂ] H₁) x
    have hu : (u₂ : H₂ →L[ℂ] H₂) (V y) = V x := by
      have h1 := (hpow (n + 1) y).symm
      have h2 : (U₁ ^ (n + 1)) y = x := by
        change (u₁ : H₁ →L[ℂ] H₁) (((u₁⁻¹ : unitary _) : H₁ →L[ℂ] H₁) x) = x
        rw [← mul_apply_eq_comp, ← MulMemClass.coe_mul, mul_inv_cancel,
          OneMemClass.coe_one, one_apply_eq_self]
      rwa [h2] at h1
    change V y = ((u₂⁻¹ : unitary _) : H₂ →L[ℂ] H₂) (V x)
    rw [← hu, ← mul_apply_eq_comp, ← MulMemClass.coe_mul, inv_mul_cancel,
      OneMemClass.coe_one, one_apply_eq_self]

/-- Unitary intertwiners preserve scalar spectral measures on `UnitAddCircle`. -/
theorem unitarySpectralMeasure_intertwine {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {U₁ : H₁ →L[ℂ] H₁} (hU₁ : U₁ ∈ unitary (H₁ →L[ℂ] H₁)) {U₂ : H₂ →L[ℂ] H₂}
    (hU₂ : U₂ ∈ unitary (H₂ →L[ℂ] H₂)) (V : H₁ ≃ₗᵢ[ℂ] H₂) (hV : ∀ x, V (U₁ x) = U₂ (V x))
    (ξ : H₁) :
    unitarySpectralMeasure U₂ hU₂ (V ξ) = unitarySpectralMeasure U₁ hU₁ ξ := by
  refine eq_of_forall_integral_fourier_eq fun k ↦ ?_
  have h1 := inner_unitary_zpow_left_eq_integral_fourier U₂ hU₂ k (V ξ)
  have h2 := inner_unitary_zpow_left_eq_integral_fourier U₁ hU₁ k ξ
  rw [← h1, ← h2]
  have hinter := intertwine_unitary_zpow hU₁ hU₂ V.toLinearIsometry hV k ξ
  change ⟪(((⟨U₂, hU₂⟩ : unitary _) ^ k : unitary _) : H₂ →L[ℂ] H₂) (V.toLinearIsometry ξ),
    V.toLinearIsometry ξ⟫_ℂ = _
  rw [← hinter, V.toLinearIsometry.inner_map_map]

end CircleMeasure

/-! ### 2. Cyclic subspaces and the cyclic spectral isometry -/

section CyclicSpectralIsometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The **cyclic subspace** generated by `ξ : H` under all integer powers of a unitary operator `U`.
-/
def unitaryCyclicSubspace (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    Submodule ℂ H :=
  (Submodule.span ℂ
    {(((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ |
      k : ℤ}).topologicalClosure

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitaryCyclicSubspace`. -/
lemma unitaryCyclicSubspace_def (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    unitaryCyclicSubspace U hU ξ =
      (Submodule.span ℂ
        {(((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ |
          k : ℤ}).topologicalClosure := by rfl

instance instIsClosedUnitaryCyclicSubspace (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ξ : H) : IsClosed (unitaryCyclicSubspace U hU ξ : Set H) :=
  Submodule.isClosed_topologicalClosure _

/-- Every integer power `(U ^ k) ξ` belongs to `unitaryCyclicSubspace U hU ξ`. -/
theorem zpow_mem_unitaryCyclicSubspace (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H)
    (k : ℤ) :
    (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ ∈
      unitaryCyclicSubspace U hU ξ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The generating vector `ξ` belongs to `unitaryCyclicSubspace U hU ξ`. -/
theorem self_mem_unitaryCyclicSubspace (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    ξ ∈ unitaryCyclicSubspace U hU ξ := by simpa using zpow_mem_unitaryCyclicSubspace U hU ξ 0

/-- `unitaryCyclicSubspace U hU ξ` is invariant under every integer unitary power of `U`. -/
theorem unitary_zpow_mem_unitaryCyclicSubspace (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    {ξ w : H} (hw : w ∈ unitaryCyclicSubspace U hU ξ) (k : ℤ) :
    (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) w ∈
      unitaryCyclicSubspace U hU ξ := by
  let T : H →L[ℂ] H := (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary _) : H →L[ℂ] H)
  have hspan : Submodule.span ℂ
      {(((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ m : unitary _) : H →L[ℂ] H) ξ | m : ℤ} ≤
      (unitaryCyclicSubspace U hU ξ).comap T.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_comap]
    change (((⟨U, hU⟩ : unitary _) ^ k : unitary _) : H →L[ℂ] H)
        ((((⟨U, hU⟩ : unitary _) ^ m : unitary _) : H →L[ℂ] H) ξ) ∈ unitaryCyclicSubspace U hU ξ
    rw [← mul_apply_eq_comp, ← MulMemClass.coe_mul, ← zpow_add]
    exact zpow_mem_unitaryCyclicSubspace U hU ξ (k + m)
  exact Submodule.topologicalClosure_minimal _ hspan
    ((instIsClosedUnitaryCyclicSubspace U hU ξ).preimage T.continuous) hw

private lemma norm_fourier_int (k : ℤ) (θ : UnitAddCircle) : ‖fourier k θ‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma memLp_fourier_mul {ν : Measure UnitAddCircle} (k : ℤ) (f : Lp ℂ 2 ν) :
    MemLp (fun θ ↦ fourier k θ * f θ) 2 ν :=
  (Lp.memLp f).of_le_mul (c := 1)
    ((fourier k).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun θ ↦ by rw [norm_mul, norm_fourier_int, one_mul])

/-- Pointwise multiplication by `fourier k` (`k : ℤ`) as a `ℂ`-linear isometric equivalence on
`Lp ℂ 2 ν` for any measure `ν` on `UnitAddCircle`. -/
def fourierMulLp (ν : Measure UnitAddCircle) (k : ℤ) : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν where
  toFun f := (memLp_fourier_mul k f).toLp (fun θ ↦ fourier k θ * f θ)
  invFun f := (memLp_fourier_mul (-k) f).toLp (fun θ ↦ fourier (-k) θ * f θ)
  map_add' f g := by
    rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_add f g] with θ hθ; rw [Pi.add_apply, hθ, Pi.add_apply, mul_add]
  map_smul' c f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
    filter_upwards [Lp.coeFn_smul c f] with θ hθ; simp only [Pi.smul_apply, hθ, smul_eq_mul]; ring
  left_inv f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_fourier_mul (-k) ((memLp_fourier_mul k f).toLp _)).coeFn_toLp,
      (memLp_fourier_mul k f).coeFn_toLp] with θ h1 h2
    rw [h1, h2, ← mul_assoc, ← fourier_add, neg_add_cancel, fourier_zero, one_mul]
  right_inv f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_fourier_mul k ((memLp_fourier_mul (-k) f).toLp _)).coeFn_toLp,
      (memLp_fourier_mul (-k) f).coeFn_toLp] with θ h1 h2
    rw [h1, h2, ← mul_assoc, ← fourier_add, add_neg_cancel, fourier_zero, one_mul]
  norm_map' f := by
    change ‖(memLp_fourier_mul k f).toLp (fun θ ↦ fourier k θ * f θ)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]; congr 1
    exact eLpNorm_congr_norm_ae (memLp_fourier_mul k f).aestronglyMeasurable
      (Lp.aestronglyMeasurable f) (Eventually.of_forall fun θ ↦ by
        rw [norm_mul, norm_fourier_int, one_mul])

/-- Almost-everywhere evaluation of `PaperLib.MeasureTheory.fourierMulLp`. -/
theorem coeFn_fourierMulLp (ν : Measure UnitAddCircle) (k : ℤ) (f : Lp ℂ 2 ν) :
    fourierMulLp ν k f =ᵐ[ν] fun θ ↦ fourier k θ * f θ := (memLp_fourier_mul k f).coeFn_toLp

/-- Multiplication by `fourier 0` on `Lp ℂ 2 ν` is the identity. -/
@[simp]
theorem fourierMulLp_zero (ν : Measure UnitAddCircle) (f : Lp ℂ 2 ν) :
    fourierMulLp ν 0 f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourierMulLp ν 0 f] with θ hθ; simpa [fourier_zero] using hθ

/-- Composing `fourierMulLp ν a` and `fourierMulLp ν b` yields `fourierMulLp ν (a + b)`. -/
theorem fourierMulLp_add (ν : Measure UnitAddCircle) (a b : ℤ) (f : Lp ℂ 2 ν) :
    fourierMulLp ν b (fourierMulLp ν a f) = fourierMulLp ν (a + b) f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fourierMulLp ν b (fourierMulLp ν a f), coeFn_fourierMulLp ν a f,
    coeFn_fourierMulLp ν (a + b) f] with θ h1 h2 h3
  rw [h1, h2, h3, ← mul_assoc, ← fourier_add, add_comm]

/-- Pointwise multiplication by `fourier (-1)` as a `ℂ`-linear isometric equivalence on `Lp ℂ 2 ν`.
-/
def fourierNegOneMulLp (ν : Measure UnitAddCircle) : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν :=
  fourierMulLp ν (-1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.fourierNegOneMulLp`. -/
lemma fourierNegOneMulLp_def (ν : Measure UnitAddCircle) :
    fourierNegOneMulLp ν = fourierMulLp ν (-1) := by rfl

/-- Almost-everywhere evaluation of `PaperLib.MeasureTheory.fourierNegOneMulLp`. -/
theorem coeFn_fourierNegOneMulLp (ν : Measure UnitAddCircle) (f : Lp ℂ 2 ν) :
    fourierNegOneMulLp ν f =ᵐ[ν] fun θ ↦ fourier (-1) θ * f θ := coeFn_fourierMulLp ν (-1) f

private lemma memLp_bbf (μ : Measure UnitAddCircle) [IsFiniteMeasure μ]
    (g : BoundedBorelFunction UnitAddCircle) : MemLp g 2 μ :=
  MemLp.of_bound g.measurable.aestronglyMeasurable ‖g‖ (Eventually.of_forall g.norm_coe_le_norm)

private def bbfToL2 (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    BoundedBorelFunction UnitAddCircle →ₗ[ℂ] Lp ℂ 2 μ where
  toFun g := (memLp_bbf μ g).toLp g
  map_add' g₁ g₂ := (MemLp.toLp_add (memLp_bbf μ g₁) (memLp_bbf μ g₂)).symm
  map_smul' c g := by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl

private lemma coeFn_bbfToL2 (μ : Measure UnitAddCircle) [IsFiniteMeasure μ]
    (g : BoundedBorelFunction UnitAddCircle) : bbfToL2 μ g =ᵐ[μ] g := (memLp_bbf μ g).coeFn_toLp

private lemma denseRange_bbfToL2 (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    DenseRange (bbfToL2 μ) := by
  refine (Lp.simpleFunc.denseRange (E := ℂ) (p := 2) (μ := μ) ENNReal.ofNat_ne_top).mono ?_
  rintro _ ⟨s, rfl⟩
  let g := BoundedBorelFunction.ofSimpleFunc (Lp.simpleFunc.toSimpleFunc s)
  refine ⟨g, Lp.ext ?_⟩
  filter_upwards [coeFn_bbfToL2 μ g, Lp.simpleFunc.toSimpleFunc_eq_toFun s] with θ h1 h2
  rw [h1, BoundedBorelFunction.coe_ofSimpleFunc, h2]

private def cyclicIntegralLinearMap (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    BoundedBorelFunction UnitAddCircle →ₗ[ℂ] H where
  toFun g := (unitaryAddCirclePVM U hU).integral g ξ
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma norm_cyclicIntegralLinearMap (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H)
    (g : BoundedBorelFunction UnitAddCircle) :
    ‖cyclicIntegralLinearMap U hU ξ g‖ = ‖bbfToL2 (unitarySpectralMeasure U hU ξ) g‖ := by
  let μ := unitarySpectralMeasure U hU ξ
  have hsq1 : ‖cyclicIntegralLinearMap U hU ξ g‖ ^ 2 = ∫ θ, ‖g θ‖ ^ 2 ∂μ :=
    (unitaryAddCirclePVM U hU).norm_sq_integral_apply g ξ
  have hsq2 : ‖bbfToL2 μ g‖ ^ 2 = ∫ θ, ‖g θ‖ ^ 2 ∂μ := by
    have hinner := L2.inner_def (𝕜 := ℂ) (E := ℂ) (μ := μ) (bbfToL2 μ g) (bbfToL2 μ g)
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hrhs : ∫ θ, ⟪(bbfToL2 μ g : UnitAddCircle → ℂ) θ,
          (bbfToL2 μ g : UnitAddCircle → ℂ) θ⟫_ℂ ∂μ = ∫ θ, ((‖g θ‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_bbfToL2 μ g] with θ hθ
      rw [hθ, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hrhs, integral_complex_ofReal] at hinner
    exact Complex.ofReal_injective (by simpa using hinner)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq1.trans hsq2.symm)

/-- The **cyclic spectral isometry** `Lp ℂ 2 (unitarySpectralMeasure U hU ξ) →ₗᵢ[ℂ] H`, extending
`s ↦ (unitaryAddCirclePVM U hU).integral (BoundedBorelFunction.ofSimpleFunc s) ξ` by continuity
from `Lp` simple functions. -/
def cyclicSpectralIsometry (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    Lp ℂ 2 (unitarySpectralMeasure U hU ξ) →ₗᵢ[ℂ] H :=
  (cyclicIntegralLinearMap U hU ξ).extendOfIsometry
    (denseRange_bbfToL2 (unitarySpectralMeasure U hU ξ)) (norm_cyclicIntegralLinearMap U hU ξ)

private lemma cyclicSpectralIsometry_eq_integral_of_ae_eq (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) {f : Lp ℂ 2 (unitarySpectralMeasure U hU ξ)}
    {g : BoundedBorelFunction UnitAddCircle}
    (hfg : (f : UnitAddCircle → ℂ) =ᵐ[unitarySpectralMeasure U hU ξ] g) :
    cyclicSpectralIsometry U hU ξ f = (unitaryAddCirclePVM U hU).integral g ξ := by
  have hf : f = bbfToL2 (unitarySpectralMeasure U hU ξ) g :=
    Lp.ext (hfg.trans (coeFn_bbfToL2 _ g).symm)
  rw [hf, cyclicSpectralIsometry, LinearMap.extendOfIsometry_eq]; rfl

/-- On any `Lp` simple function `s`, `cyclicSpectralIsometry` evaluates to the PVM integral of
`Lp.simpleFunc.toSimpleFunc s` applied to `ξ`. -/
theorem cyclicSpectralIsometry_simpleFunc (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H)
    (s : Lp.simpleFunc ℂ 2 (unitarySpectralMeasure U hU ξ)) :
    cyclicSpectralIsometry U hU ξ s =
      (unitaryAddCirclePVM U hU).integral
        (BoundedBorelFunction.ofSimpleFunc (Lp.simpleFunc.toSimpleFunc s)) ξ := by
  refine cyclicSpectralIsometry_eq_integral_of_ae_eq U hU ξ ?_
  rw [BoundedBorelFunction.coe_ofSimpleFunc]; exact (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm

/-- `cyclicSpectralIsometry` maps `indicatorConstLp 2 hB hμB c` to
`c • (unitaryAddCirclePVM U hU).proj B hB ξ`. -/
@[simp]
theorem cyclicSpectralIsometry_indicatorConstLp (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ξ : H) {B : Set UnitAddCircle} (hB : MeasurableSet B)
    (hμB : unitarySpectralMeasure U hU ξ B ≠ ∞) (c : ℂ) :
    cyclicSpectralIsometry U hU ξ (indicatorConstLp 2 hB hμB c) =
      c • (unitaryAddCirclePVM U hU).proj B hB ξ := by
  rw [cyclicSpectralIsometry_eq_integral_of_ae_eq U hU ξ
    (g := c • BoundedBorelFunction.indicator B hB 1)]
  · rw [map_smul, smul_apply, (unitaryAddCirclePVM U hU).integral_indicator hB]
  · filter_upwards [indicatorConstLp_coeFn (p := 2) (hμs := hμB) (c := c)] with θ hθ
    rw [hθ]; by_cases hmem : θ ∈ B <;> simp [hmem]

/-- `cyclicSpectralIsometry` maps `ContinuousMap.toLp` of `f : C(UnitAddCircle, ℂ)` to
`(unitaryAddCirclePVM U hU).integral (ofContinuousMap f) ξ`. -/
@[simp]
theorem cyclicSpectralIsometry_toLp_continuousMap (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ξ : H) (f : C(UnitAddCircle, ℂ)) :
    cyclicSpectralIsometry U hU ξ
        (ContinuousMap.toLp (E := ℂ) 2 (unitarySpectralMeasure U hU ξ) ℂ f) =
      (unitaryAddCirclePVM U hU).integral (BoundedBorelFunction.ofContinuousMap f) ξ := by
  refine cyclicSpectralIsometry_eq_integral_of_ae_eq U hU ξ ?_
  rw [BoundedBorelFunction.coe_ofContinuousMap]
  exact ContinuousMap.coeFn_toLp (unitarySpectralMeasure U hU ξ) f

/-- `cyclicSpectralIsometry` maps `ContinuousMap.toLp (fourier (-k))` to `(U ^ k) ξ`. -/
theorem cyclicSpectralIsometry_fourier_neg (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H)
    (k : ℤ) :
    cyclicSpectralIsometry U hU ξ
        (ContinuousMap.toLp (E := ℂ) 2 (unitarySpectralMeasure U hU ξ) ℂ (fourier (-k))) =
      (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H) ξ := by
  rw [cyclicSpectralIsometry_toLp_continuousMap, unitaryAddCirclePVM_integral_fourier_neg]

/-- Integer-power intertwining identity for `PaperLib.MeasureTheory.cyclicSpectralIsometry`. -/
theorem unitary_zpow_cyclicSpectralIsometry (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H)
    (k : ℤ) (f : Lp ℂ 2 (unitarySpectralMeasure U hU ξ)) :
    (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary (H →L[ℂ] H)) : H →L[ℂ] H)
        (cyclicSpectralIsometry U hU ξ f) =
      cyclicSpectralIsometry U hU ξ (fourierMulLp (unitarySpectralMeasure U hU ξ) (-k) f) := by
  let μ := unitarySpectralMeasure U hU ξ
  let Ψ := cyclicSpectralIsometry U hU ξ
  let Uk : H →L[ℂ] H := (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary _) : H →L[ℂ] H)
  change Uk (Ψ f) = Ψ (fourierMulLp μ (-k) f)
  induction f using (denseRange_bbfToL2 μ).induction_on with
  | hp =>
    exact isClosed_eq (Uk.continuous.comp Ψ.continuous)
      (Ψ.continuous.comp (fourierMulLp μ (-k)).continuous)
  | ih g =>
    have hmul : fourierMulLp μ (-k) (bbfToL2 μ g) =
        bbfToL2 μ (BoundedBorelFunction.ofContinuousMap (fourier (-k)) * g) := by
      refine Lp.ext ?_
      filter_upwards [coeFn_fourierMulLp μ (-k) (bbfToL2 μ g), coeFn_bbfToL2 μ g,
        coeFn_bbfToL2 μ (BoundedBorelFunction.ofContinuousMap (fourier (-k)) * g)] with θ h1 h2 h3
      rw [h1, h2, h3, BoundedBorelFunction.mul_apply, BoundedBorelFunction.ofContinuousMap_apply]
    change Uk (Ψ (bbfToL2 μ g)) = Ψ (fourierMulLp μ (-k) (bbfToL2 μ g))
    rw [hmul, cyclicSpectralIsometry_eq_integral_of_ae_eq U hU ξ (coeFn_bbfToL2 μ g),
      cyclicSpectralIsometry_eq_integral_of_ae_eq U hU ξ (coeFn_bbfToL2 μ _), map_mul,
      mul_apply_eq_comp, unitaryAddCirclePVM_integral_fourier_neg]

/-- `cyclicSpectralIsometry` intertwines pointwise multiplication by `fourier (-1)` with `U`. -/
theorem unitary_cyclicSpectralIsometry (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H)
    (f : Lp ℂ 2 (unitarySpectralMeasure U hU ξ)) :
    U (cyclicSpectralIsometry U hU ξ f) =
      cyclicSpectralIsometry U hU ξ (fourierNegOneMulLp (unitarySpectralMeasure U hU ξ) f) := by
  simpa only [zpow_one, fourierNegOneMulLp_def] using
    unitary_zpow_cyclicSpectralIsometry U hU ξ 1 f

private lemma span_fourier_toLp_closure_eq_top (μ : Measure UnitAddCircle) [IsFiniteMeasure μ] :
    (Submodule.span ℂ
      (range fun k : ℤ ↦ ContinuousMap.toLp (E := ℂ) 2 μ ℂ (fourier k))).topologicalClosure =
      ⊤ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hdense :=
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2)
      ENNReal.ofNat_ne_top).topologicalClosure_map_submodule (span_fourier_closure_eq_top (T := 1))
  rwa [Submodule.map_span, ← range_comp] at hdense

/-- The range of `cyclicSpectralIsometry U hU ξ` equals `unitaryCyclicSubspace U hU ξ`. -/
theorem range_cyclicSpectralIsometry (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    LinearMap.range (cyclicSpectralIsometry U hU ξ).toLinearMap =
      unitaryCyclicSubspace U hU ξ := by
  let μ := unitarySpectralMeasure U hU ξ
  let Ψ := cyclicSpectralIsometry U hU ξ
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    have hspan : Submodule.span ℂ
        (range fun k : ℤ ↦ ContinuousMap.toLp (E := ℂ) 2 μ ℂ (fourier k)) ≤
        (unitaryCyclicSubspace U hU ξ).comap Ψ.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_comap]
      change Ψ (ContinuousMap.toLp (E := ℂ) 2 μ ℂ (fourier k)) ∈ unitaryCyclicSubspace U hU ξ
      rw [show fourier (T := 1) k = fourier (- -k) by rw [neg_neg],
        cyclicSpectralIsometry_fourier_neg]
      exact zpow_mem_unitaryCyclicSubspace U hU ξ (-k)
    have htop := Submodule.topologicalClosure_minimal _ hspan
      ((instIsClosedUnitaryCyclicSubspace U hU ξ).preimage Ψ.continuous)
    rw [span_fourier_toLp_closure_eq_top μ] at htop
    exact htop (Submodule.mem_top : f ∈ ⊤)
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      Ψ.isometry.isUniformInducing.isComplete_range.isClosed
    rintro _ ⟨k, rfl⟩
    exact ⟨ContinuousMap.toLp (E := ℂ) 2 μ ℂ (fourier (-k)),
      cyclicSpectralIsometry_fourier_neg U hU ξ k⟩

/-- `unitaryCyclicSubspace U hU ξ` coincides with the closed linear span of all spectral
projections `(unitaryAddCirclePVM U hU).proj B hB ξ`. -/
theorem unitaryCyclicSubspace_eq_topologicalClosure_span_proj (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) :
    unitaryCyclicSubspace U hU ξ =
      (Submodule.span ℂ
        {w : H | ∃ (B : Set UnitAddCircle) (hB : MeasurableSet B),
          w = (unitaryAddCirclePVM U hU).proj B hB ξ}).topologicalClosure := by
  rw [← range_cyclicSpectralIsometry]
  let μ := unitarySpectralMeasure U hU ξ
  let Ψ := cyclicSpectralIsometry U hU ξ
  let P := unitaryAddCirclePVM U hU
  let S := Submodule.span ℂ
    {w : H | ∃ (B : Set UnitAddCircle) (hB : MeasurableSet B), w = P.proj B hB ξ}
  refine le_antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    induction f using (denseRange_bbfToL2 μ).induction_on with
    | hp => exact S.isClosed_topologicalClosure.preimage Ψ.continuous
    | ih g =>
      change Ψ (bbfToL2 μ g) ∈ S.topologicalClosure
      rw [cyclicSpectralIsometry_eq_integral_of_ae_eq U hU ξ (coeFn_bbfToL2 μ g)]
      induction g using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
      | hp =>
        exact S.isClosed_topologicalClosure.preimage
          ((ContinuousLinearMap.apply ℂ H ξ).continuous.comp P.continuous_integral)
      | ih s =>
        rw [P.integral_ofSimpleFunc s, sum_apply]
        refine Submodule.le_topologicalClosure S (S.sum_mem fun c _ ↦ ?_)
        rw [smul_apply]
        exact S.smul_mem c (Submodule.subset_span ⟨s ⁻¹' {c}, s.measurableSet_fiber c, rfl⟩)
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      Ψ.isometry.isUniformInducing.isComplete_range.isClosed
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨indicatorConstLp 2 hB (measure_ne_top μ B) 1, by simp⟩

private lemma withDensity_enorm_sq_univ {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (f : Lp ℂ 2 ν) : (ν.withDensity fun x ↦ ‖(f : X → ℂ) x‖ₑ ^ 2) Set.univ = ‖f‖ₑ ^ 2 := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable f)]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast, Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero,
    ENNReal.rpow_one]
  exact lintegral_congr fun _ ↦ by rw [← ENNReal.rpow_natCast, Nat.cast_ofNat]

private lemma integral_fourier_withDensity_enorm_sq {ν : Measure UnitAddCircle}
    (f : Lp ℂ 2 ν) (k : ℤ) :
    ∫ θ, fourier k θ ∂(ν.withDensity fun θ ↦ ‖(f : UnitAddCircle → ℂ) θ‖ₑ ^ 2) =
      ⟪fourierMulLp ν (-k) f, f⟫_ℂ := by
  let w : UnitAddCircle → ℝ≥0∞ := fun θ ↦ ‖(f : UnitAddCircle → ℂ) θ‖ₑ ^ 2
  have hw_meas : AEMeasurable w ν :=
    ((Lp.stronglyMeasurable f).measurable.eNorm.pow_const 2).aemeasurable
  have hw_lt_top : ∀ᵐ θ ∂ν, w θ < ∞ := Eventually.of_forall fun _ ↦ by simp [w, eNorm_lt_top]
  rw [L2.inner_def, integral_withDensity_eq_integral_toReal_smul₀ hw_meas hw_lt_top]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourierMulLp ν (-k) f] with θ hθ
  dsimp only [w]
  simp only [RCLike.inner_apply, hθ, map_mul, ← fourier_neg, neg_neg, Complex.real_smul,
    ENNReal.toReal_pow, toReal_eNorm, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

/-- The scalar spectral measure of `cyclicSpectralIsometry U hU ξ f` is
`(unitarySpectralMeasure U hU ξ).withDensity (fun θ ↦ ‖f θ‖ₑ ^ 2)`. -/
theorem unitarySpectralMeasure_cyclicSpectralIsometry (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) (ξ : H) (f : Lp ℂ 2 (unitarySpectralMeasure U hU ξ)) :
    unitarySpectralMeasure U hU (cyclicSpectralIsometry U hU ξ f) =
      (unitarySpectralMeasure U hU ξ).withDensity (fun θ ↦ ‖f θ‖ₑ ^ 2) := by
  let μ := unitarySpectralMeasure U hU ξ
  have : IsFiniteMeasure (μ.withDensity fun θ ↦ ‖(f : UnitAddCircle → ℂ) θ‖ₑ ^ 2) :=
    ⟨by rw [withDensity_enorm_sq_univ]; exact ENNReal.pow_lt_top eNorm_lt_top⟩
  refine eq_of_forall_integral_fourier_eq fun k ↦ ?_
  rw [← inner_unitary_zpow_left_eq_integral_fourier U hU k,
    unitary_zpow_cyclicSpectralIsometry U hU ξ k f,
    (cyclicSpectralIsometry U hU ξ).inner_map_map, integral_fourier_withDensity_enorm_sq]

omit [CompleteSpace H] in
private lemma topologicalClosure_span_le_orthogonal {A B : Set H}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫_ℂ = 0) :
    (Submodule.span ℂ B).topologicalClosure ≤ ((Submodule.span ℂ A).topologicalClosure)ᗮ := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun b hb ↦ ?_)
    (Submodule.isClosed_orthogonal _)
  refine SetLike.mem_coe.mpr ((Submodule.mem_orthogonal _ _).mpr ?_)
  have hleft : (Submodule.span ℂ A).topologicalClosure ≤ (Submodule.span ℂ {b})ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun a ha ↦ ?_)
      (Submodule.isClosed_orthogonal _)
    refine SetLike.mem_coe.mpr ((Submodule.mem_orthogonal _ _).mpr fun y hy ↦ ?_)
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    rw [inner_smul_left, inner_eq_zero_symm.mp (hAB a ha b hb), mul_zero]
  exact fun u hu ↦ inner_eq_zero_symm.mp
    ((Submodule.mem_orthogonal _ _).mp (hleft hu) b (Submodule.subset_span rfl))

/-- If `(U ^ k) ξ₂` is orthogonal to `ξ₁` for every `k : ℤ`, then the cyclic spectral isometries at
`ξ₁` and `ξ₂` have mutually orthogonal images. -/
theorem inner_cyclicSpectralIsometry_eq_zero_of_zpow_orthog (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {ξ₁ ξ₂ : H}
    (horth : ∀ k : ℤ,
      ⟪ξ₁, (((⟨U, hU⟩ : unitary (H →L[ℂ] H)) ^ k : unitary _) : H →L[ℂ] H) ξ₂⟫_ℂ = 0)
    (f₁ : Lp ℂ 2 (unitarySpectralMeasure U hU ξ₁))
    (f₂ : Lp ℂ 2 (unitarySpectralMeasure U hU ξ₂)) :
    ⟪cyclicSpectralIsometry U hU ξ₁ f₁, cyclicSpectralIsometry U hU ξ₂ f₂⟫_ℂ = 0 := by
  have hsub : unitaryCyclicSubspace U hU ξ₂ ≤ (unitaryCyclicSubspace U hU ξ₁)ᗮ := by
    refine topologicalClosure_span_le_orthogonal ?_
    rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
    let u₁ : unitary (H →L[ℂ] H) := ⟨U, hU⟩ ^ k₁
    let u₂ : unitary (H →L[ℂ] H) := ⟨U, hU⟩ ^ k₂
    calc
      ⟪(u₁ : H →L[ℂ] H) ξ₁, (u₂ : H →L[ℂ] H) ξ₂⟫_ℂ =
          ⟪ξ₁, (((u₁⁻¹ * u₂ : unitary _) : H →L[ℂ] H)) ξ₂⟫_ℂ := by
        rw [MulMemClass.coe_mul, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← Unitary.coe_star, Unitary.star_eq_inv]
      _ = ⟪ξ₁, (((⟨U, hU⟩ : unitary _) ^ (-k₁ + k₂) : unitary _) : H →L[ℂ] H) ξ₂⟫_ℂ := by
        simp [u₁, u₂, zpow_add]
      _ = 0 := horth (-k₁ + k₂)
  exact (Submodule.mem_orthogonal _ _).mp
    (hsub (by rw [← range_cyclicSpectralIsometry]; exact ⟨f₂, rfl⟩)) _
    (by rw [← range_cyclicSpectralIsometry]; exact ⟨f₁, rfl⟩)

/-- If spectral projections of `ξ₁` and `ξ₂` are pairwise orthogonal, then the cyclic spectral
isometries at `ξ₁` and `ξ₂` have mutually orthogonal images. -/
theorem inner_cyclicSpectralIsometry_eq_zero_of_proj_orthog (U : H →L[ℂ] H)
    (hU : U ∈ unitary (H →L[ℂ] H)) {ξ₁ ξ₂ : H}
    (horth : ∀ (B₁ B₂ : Set UnitAddCircle) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂),
      ⟪(unitaryAddCirclePVM U hU).proj B₁ hB₁ ξ₁,
        (unitaryAddCirclePVM U hU).proj B₂ hB₂ ξ₂⟫_ℂ = 0)
    (f₁ : Lp ℂ 2 (unitarySpectralMeasure U hU ξ₁))
    (f₂ : Lp ℂ 2 (unitarySpectralMeasure U hU ξ₂)) :
    ⟪cyclicSpectralIsometry U hU ξ₁ f₁, cyclicSpectralIsometry U hU ξ₂ f₂⟫_ℂ = 0 := by
  have hsub : unitaryCyclicSubspace U hU ξ₂ ≤ (unitaryCyclicSubspace U hU ξ₁)ᗮ := by
    rw [unitaryCyclicSubspace_eq_topologicalClosure_span_proj U hU ξ₁,
      unitaryCyclicSubspace_eq_topologicalClosure_span_proj U hU ξ₂]
    refine topologicalClosure_span_le_orthogonal ?_
    rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩; exact horth B₁ B₂ hB₁ hB₂
  exact (Submodule.mem_orthogonal _ _).mp
    (hsub (by rw [← range_cyclicSpectralIsometry]; exact ⟨f₂, rfl⟩)) _
    (by rw [← range_cyclicSpectralIsometry]; exact ⟨f₁, rfl⟩)

/-- Coordinatewise `ℂ`-linear isometric equivalence on `lp E 2`. -/
def lpCongrRight {ι : Type*} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    (e : ∀ i, E i ≃ₗᵢ[ℂ] F i) : lp E 2 ≃ₗᵢ[ℂ] lp F 2 where
  toFun x := ⟨fun i ↦ e i (x i), memℓp_gen <| by
    simpa only [(e _).norm_map] using (lp.memℓp x).summable (by norm_num)⟩
  invFun y := ⟨fun i ↦ (e i).symm (y i), memℓp_gen <| by
    simpa only [(e _).symm.norm_map] using (lp.memℓp y).summable (by norm_num)⟩
  map_add' x y := by ext i; exact map_add (e i) (x i) (y i)
  map_smul' c x := by ext i; exact map_smul (e i) c (x i)
  left_inv _ := by ext i; simp
  right_inv _ := by ext i; simp
  norm_map' x := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]; congr 1
    refine tsum_congr fun i ↦ ?_
    change ‖e i (x i)‖ ^ (2 : ℝ≥0∞).toReal = ‖x i‖ ^ (2 : ℝ≥0∞).toReal
    rw [(e i).norm_map]

/-- Coordinate evaluation of `PaperLib.MeasureTheory.lpCongrRight`. -/
@[simp]
theorem lpCongrRight_apply {ι : Type*} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℂ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
    (e : ∀ i, E i ≃ₗᵢ[ℂ] F i) (x : lp E 2) (i : ι) :
    lpCongrRight e x i = e i (x i) := by rfl

/-- Coordinatewise multiplication by `fourier k` (`k : ℤ`) on a Hilbert direct sum of `L²` spaces
over `UnitAddCircle`. -/
def fourierMulLpSum {ι : Type*} (μ : ι → Measure UnitAddCircle) (k : ℤ) :
    lp (fun i ↦ Lp ℂ 2 (μ i)) 2 ≃ₗᵢ[ℂ] lp (fun i ↦ Lp ℂ 2 (μ i)) 2 :=
  lpCongrRight fun i ↦ fourierMulLp (μ i) k

/-- Coordinate evaluation of `PaperLib.MeasureTheory.fourierMulLpSum`. -/
@[simp]
theorem fourierMulLpSum_apply {ι : Type*} (μ : ι → Measure UnitAddCircle) (k : ℤ)
    (x : lp (fun i ↦ Lp ℂ 2 (μ i)) 2) (i : ι) :
    fourierMulLpSum μ k x i = fourierMulLp (μ i) k (x i) := by rfl

/-- Coordinatewise multiplication by `fourier (-1)` on a Hilbert direct sum of `L²` spaces over
`UnitAddCircle`. -/
def fourierNegOneMulLpSum {ι : Type*} (μ : ι → Measure UnitAddCircle) :
    lp (fun i ↦ Lp ℂ 2 (μ i)) 2 ≃ₗᵢ[ℂ] lp (fun i ↦ Lp ℂ 2 (μ i)) 2 :=
  fourierMulLpSum μ (-1)

/-- Coordinate evaluation of `PaperLib.MeasureTheory.fourierNegOneMulLpSum`. -/
@[simp]
theorem fourierNegOneMulLpSum_apply {ι : Type*} (μ : ι → Measure UnitAddCircle)
    (x : lp (fun i ↦ Lp ℂ 2 (μ i)) 2) (i : ι) :
    fourierNegOneMulLpSum μ x i = fourierNegOneMulLp (μ i) (x i) := by rfl

end CyclicSpectralIsometry

end PaperLib.MeasureTheory
