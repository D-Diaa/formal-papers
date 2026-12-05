module

public import PaperLib.Analysis.Ultradifferentiable.Class
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Torus Carrier, Haar Measure, Fourier Modes, and Complex Multi-Index Calculus

Foundational torus carrier `PeriodicTorus n = Fin n → AddCircle (2 * Real.pi)`, normalized Haar
probability measure `torusMeasure n`, rescaling identification with `UnitAddTorus (Fin n)`,
orthonormal Fourier basis `torusFourier`, Fourier coefficients `torusFourierCoeff`, and complex
multi-index calculus helpers (`partialDerivVec_comp_clm`, `partialDerivVec_mul_complex`,
`norm_iteratedFDeriv_le_of_partialDerivVec`).
-/

open Complex Filter Finset Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Ultradifferentiable

@[expose] public section
/-! ### 1. Torus Carrier, Normalized Haar Measure, Lifts, and Fourier Modes -/

section TorusAndFourier

/-- The $n$-dimensional $(2\pi)$-periodic torus $(\mathbb{R} / 2\pi \mathbb{Z})^n$. -/
abbrev PeriodicTorus (n : ℕ) : Type := Fin n → AddCircle (2 * Real.pi)

/-- Positivity fact for the period `2 * Real.pi`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Canonical quotient map from `Fin n → ℝ` onto `PeriodicTorus n`. -/
noncomputable def torusCoe {n : ℕ} (x : Fin n → ℝ) : PeriodicTorus n :=
  fun i ↦ (x i : AddCircle (2 * Real.pi))

@[simp]
theorem torusCoe_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    torusCoe x i = (x i : AddCircle (2 * Real.pi)) := rfl

@[simp]
theorem torusCoe_add {n : ℕ} (x y : Fin n → ℝ) :
    torusCoe (x + y) = torusCoe x + torusCoe y := by ext i; simp

theorem continuous_torusCoe {n : ℕ} : Continuous (@torusCoe n) := by unfold torusCoe; fun_prop

theorem surjective_torusCoe {n : ℕ} : Function.Surjective (@torusCoe n) := fun z ↦
  ⟨fun i ↦ (z i).out, by ext i; simp [torusCoe]⟩

theorem isOpenQuotientMap_torusCoe {n : ℕ} : IsOpenQuotientMap (@torusCoe n) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

/-- Lift a function on `PeriodicTorus n` to a $(2\pi\mathbb{Z})^n$-periodic function on
`Fin n → ℝ`. -/
noncomputable def torusLift {n : ℕ} (f : PeriodicTorus n → ℂ) : (Fin n → ℝ) → ℂ :=
  fun x ↦ f (torusCoe x)

@[simp]
theorem torusLift_apply {n : ℕ} (f : PeriodicTorus n → ℂ) (x : Fin n → ℝ) :
    torusLift f x = f (torusCoe x) := rfl

theorem periodic_torusLift {n : ℕ} (f : PeriodicTorus n → ℂ) (m : Fin n → ℤ) :
    Function.Periodic (torusLift f) (fun i ↦ (m i : ℝ) * (2 * Real.pi)) := fun x ↦ by
  have hcoe : torusCoe (x + fun i ↦ (m i : ℝ) * (2 * Real.pi)) = torusCoe x := by
    ext i; simp [← zsmul_eq_mul]
  simp [torusLift_apply, hcoe]

theorem torusCoe_eq_iff {n : ℕ} {x y : Fin n → ℝ} :
    torusCoe x = torusCoe y ↔ ∃ m : Fin n → ℤ, y = x + fun i ↦ (m i : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    choose m hm using fun i ↦ AddSubgroup.mem_zmultiples_iff.1
      (QuotientAddGroup.eq_iff_sub_mem.1 (congr_fun h i).symm)
    refine ⟨m, funext fun i ↦ ?_⟩
    have hmi : (m i : ℝ) * (2 * Real.pi) = y i - x i := by simpa [zsmul_eq_mul] using hm i
    simp only [Pi.add_apply]; linarith
  · rintro ⟨m, rfl⟩; ext i; simp [← zsmul_eq_mul]

/-- Normalized Haar probability measure on `PeriodicTorus n`. -/
noncomputable def torusMeasure (n : ℕ) : Measure (PeriodicTorus n) :=
  Measure.pi fun _ ↦ AddCircle.haarAddCircle

instance instIsProbabilityMeasureTorusMeasure (n : ℕ) :
    IsProbabilityMeasure (torusMeasure n) := by rw [torusMeasure]; infer_instance

theorem integral_torusMeasure_add_right {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : PeriodicTorus n → E) (v : PeriodicTorus n) :
    ∫ z : PeriodicTorus n, f (z + v) ∂torusMeasure n = ∫ z, f z ∂torusMeasure n := by
  have : (torusMeasure n).IsAddLeftInvariant := by rw [torusMeasure]; infer_instance
  have : (torusMeasure n).IsAddRightInvariant := inferInstance
  exact MeasureTheory.integral_add_right_eq_self f v

/-- Relation between `volume` on `PeriodicTorus n` (total mass `(2π)^n`) and `torusMeasure n`. -/
theorem volume_periodicTorus_eq (n : ℕ) :
    (volume : Measure (PeriodicTorus n)) = ENNReal.ofReal (2 * Real.pi) ^ n • torusMeasure n := by
  rw [torusMeasure, MeasureTheory.volume_pi]
  refine Measure.pi_eq fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]
  simp [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem integral_torusMeasure_eq_volume {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : PeriodicTorus n → E) :
    ∫ x : PeriodicTorus n, f x ∂torusMeasure n =
      ((2 * Real.pi) ^ n)⁻¹ • ∫ x : PeriodicTorus n, f x := by
  rw [volume_periodicTorus_eq, integral_smul_measure, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), inv_smul_smul₀ (pow_ne_zero n (by positivity))]

/-- Rescaling additive equivalence `AddCircle (2 * Real.pi) ≃+ UnitAddCircle`. -/
noncomputable def circleToUnitAddEquiv : AddCircle (2 * Real.pi) ≃+ UnitAddCircle :=
  AddCircle.equivAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero

/-- Rescaling homeomorphism `AddCircle (2 * Real.pi) ≃ₜ UnitAddCircle`. -/
noncomputable def circleToUnitHomeo : AddCircle (2 * Real.pi) ≃ₜ UnitAddCircle :=
  AddCircle.homeomorphAddCircle (2 * Real.pi) 1 (by positivity) one_ne_zero

@[simp]
theorem circleToUnitHomeo_apply_mk (x : ℝ) :
    circleToUnitHomeo (x : AddCircle (2 * Real.pi)) =
      ((x * (2 * Real.pi)⁻¹ : ℝ) : UnitAddCircle) := by
  simp [circleToUnitHomeo, AddCircle.homeomorphAddCircle_apply_mk]

@[simp]
theorem circleToUnitHomeo_symm_apply_mk (x : ℝ) :
    circleToUnitHomeo.symm (x : UnitAddCircle) =
      ((x * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) := by
  simp [circleToUnitHomeo, AddCircle.homeomorphAddCircle_symm_apply_mk]

/-- Rescaling homeomorphism `PeriodicTorus n ≃ₜ UnitAddTorus (Fin n)`. -/
noncomputable def torusToUnitHomeo (n : ℕ) : PeriodicTorus n ≃ₜ UnitAddTorus (Fin n) :=
  Homeomorph.piCongrRight fun _ ↦ circleToUnitHomeo

/-- Measurable equivalence `PeriodicTorus n ≃ᵐ UnitAddTorus (Fin n)`. -/
noncomputable def torusToUnitMeasurableEquiv (n : ℕ) : PeriodicTorus n ≃ᵐ UnitAddTorus (Fin n) :=
  (torusToUnitHomeo n).toMeasurableEquiv

@[simp] theorem torusToUnitHomeo_apply {n : ℕ} (z : PeriodicTorus n) (i : Fin n) :
    torusToUnitHomeo n z i = circleToUnitHomeo (z i) := rfl

@[simp] theorem torusToUnitHomeo_symm_apply {n : ℕ} (w : UnitAddTorus (Fin n)) (i : Fin n) :
    (torusToUnitHomeo n).symm w i = circleToUnitHomeo.symm (w i) := rfl

private lemma measurePreserving_circleToUnitHomeo :
    MeasurePreserving circleToUnitHomeo
      (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))
      (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
  refine ⟨circleToUnitHomeo.continuous.measurable, ?_⟩
  set μ' : Measure UnitAddCircle :=
    Measure.map circleToUnitHomeo (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))
  have hprob : IsProbabilityMeasure μ' :=
    ⟨by rw [Measure.map_apply circleToUnitHomeo.continuous.measurable .univ,
      Set.preimage_univ, measure_univ]⟩
  have hinv : μ'.IsAddLeftInvariant := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := circleToUnitAddEquiv.surjective y
    have hcomp : ((fun z ↦ circleToUnitAddEquiv x + z) ∘ circleToUnitHomeo) =
        circleToUnitHomeo ∘ (fun w ↦ x + w) := by
      ext w; exact (circleToUnitAddEquiv.map_add x w).symm
    calc Measure.map (fun z ↦ circleToUnitAddEquiv x + z) μ'
        = Measure.map ((fun z ↦ circleToUnitAddEquiv x + z) ∘ circleToUnitHomeo)
            (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) :=
          Measure.map_map
            (continuous_const_add _).measurable circleToUnitHomeo.continuous.measurable
      _ = Measure.map (circleToUnitHomeo ∘ (fun w ↦ x + w))
            (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) := by rw [hcomp]
      _ = Measure.map circleToUnitHomeo (Measure.map (fun w ↦ x + w)
            (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi)))) :=
          (Measure.map_map circleToUnitHomeo.continuous.measurable
            (continuous_const_add _).measurable).symm
      _ = μ' := by rw [MeasureTheory.map_add_left_eq_self]
  have heq := MeasureTheory.Measure.isAddInvariant_eq_smul_of_compactSpace μ'
    (AddCircle.haarAddCircle : Measure UnitAddCircle)
  have huniv := congrArg (fun m : Measure UnitAddCircle ↦ m Set.univ) heq
  simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at huniv
  have h1 : μ'.addHaarScalarFactor AddCircle.haarAddCircle = 1 :=
    ENNReal.coe_eq_one.1 huniv.symm
  simpa [h1] using heq

theorem measurePreserving_torusToUnitMeasurableEquiv (n : ℕ) :
    MeasurePreserving (torusToUnitMeasurableEquiv n) (torusMeasure n)
      (volume : Measure (UnitAddTorus (Fin n))) := by
  rw [torusMeasure, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_circleToUnitHomeo

/-- Smoothness predicate on `PeriodicTorus n`: `f` is smooth iff `torusLift f` is `C^∞`. -/
def IsSmoothTorus {n : ℕ} (f : PeriodicTorus n → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (torusLift f)

theorem isSmoothTorus_def {n : ℕ} (f : PeriodicTorus n → ℂ) :
    IsSmoothTorus f = ContDiff ℝ (⊤ : ℕ∞) (torusLift f) := rfl

@[simp, grind =]
theorem isSmoothTorus_iff {n : ℕ} (f : PeriodicTorus n → ℂ) :
    IsSmoothTorus f ↔ ContDiff ℝ (⊤ : ℕ∞) (torusLift f) := Iff.rfl

theorem IsSmoothTorus.continuous {n : ℕ} {f : PeriodicTorus n → ℂ} (hf : IsSmoothTorus f) :
    Continuous f :=
  isOpenQuotientMap_torusCoe.isQuotientMap.continuous_iff.2 (ContDiff.continuous hf)

theorem isSmoothTorus_zero {n : ℕ} : IsSmoothTorus (0 : PeriodicTorus n → ℂ) := contDiff_const

theorem isSmoothTorus_one {n : ℕ} : IsSmoothTorus (1 : PeriodicTorus n → ℂ) := contDiff_const

theorem IsSmoothTorus.add {n : ℕ} {f g : PeriodicTorus n → ℂ} (hf : IsSmoothTorus f)
    (hg : IsSmoothTorus g) : IsSmoothTorus (f + g) := ContDiff.add hf hg

theorem IsSmoothTorus.neg {n : ℕ} {f : PeriodicTorus n → ℂ} (hf : IsSmoothTorus f) :
    IsSmoothTorus (-f) := ContDiff.neg hf

theorem IsSmoothTorus.smul {n : ℕ} {f : PeriodicTorus n → ℂ} (c : ℂ) (hf : IsSmoothTorus f) :
    IsSmoothTorus (c • f) := ContDiff.const_smul c hf

theorem IsSmoothTorus.mul {n : ℕ} {f g : PeriodicTorus n → ℂ} (hf : IsSmoothTorus f)
    (hg : IsSmoothTorus g) : IsSmoothTorus (f * g) := ContDiff.mul hf hg

/-- A continuous $(2\pi\mathbb{Z})^n$-periodic function on `Fin n → ℝ` descends uniquely to
`PeriodicTorus n`. -/
theorem exists_continuous_descend_of_periodic {n : ℕ} {X : Type*} [TopologicalSpace X]
    {F : (Fin n → ℝ) → X} (hF : Continuous F)
    (hper : ∀ m : Fin n → ℤ, Function.Periodic F (fun i ↦ (m i : ℝ) * (2 * Real.pi))) :
    ∃ g : PeriodicTorus n → X, Continuous g ∧ ∀ x : Fin n → ℝ, g (torusCoe x) = F x := by
  have hq := (isOpenQuotientMap_torusCoe (n := n)).isQuotientMap
  have hfac : Function.FactorsThrough F (@torusCoe n) := fun x y h ↦ by
    obtain ⟨m, rfl⟩ := torusCoe_eq_iff.1 h; exact (hper m x).symm
  refine ⟨hq.lift (f := ⟨_, hq.continuous⟩) ⟨F, hF⟩ hfac, ContinuousMap.continuous _, fun x ↦ ?_⟩
  exact DFunLike.congr_fun (hq.lift_comp (f := ⟨_, hq.continuous⟩) ⟨F, hF⟩ hfac) x

/-- Multivariate Fourier character `x ↦ ∏ i, exp(i ξ_i x_i)` on `PeriodicTorus n`. -/
noncomputable def torusFourier {n : ℕ} (ξ : Fin n → ℤ) : PeriodicTorus n → ℂ :=
  fun x ↦ ∏ i, _root_.fourier (T := 2 * Real.pi) (ξ i) (x i)

@[simp]
theorem norm_torusFourier_apply {n : ℕ} (ξ : Fin n → ℤ) (x : PeriodicTorus n) :
    ‖torusFourier ξ x‖ = 1 := by simp [torusFourier, norm_prod, Circle.norm_coe]

theorem torusFourier_eq_mFourier {n : ℕ} (ξ : Fin n → ℤ) (z : PeriodicTorus n) :
    torusFourier ξ z = UnitAddTorus.mFourier ξ (torusToUnitHomeo n z) := by
  simp only [torusFourier, UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusToUnitHomeo_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  induction z i using QuotientAddGroup.induction_on with | H x =>
  rw [circleToUnitHomeo_apply_mk, _root_.fourier_coe_apply, _root_.fourier_coe_apply]
  congr 1; have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < 2 * Real.pi).ne'
  push_cast; field_simp [hpi]

theorem torusFourier_lift {n : ℕ} (ξ : Fin n → ℤ) (x : Fin n → ℝ) :
    torusLift (torusFourier ξ) x =
      Complex.exp (Complex.I * ∑ i : Fin n, (ξ i : ℂ) * (x i : ℂ)) := by
  simp only [torusLift_apply, torusCoe_apply, torusFourier, _root_.fourier_coe_apply,
    ← Complex.exp_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < 2 * Real.pi).ne'
  push_cast; field_simp [hpi]

@[continuity, fun_prop]
theorem torusFourier_continuous {n : ℕ} (ξ : Fin n → ℤ) : Continuous (torusFourier ξ) := by
  unfold torusFourier; fun_prop

theorem torusFourier_smooth {n : ℕ} (ξ : Fin n → ℤ) : IsSmoothTorus (torusFourier ξ) := by
  rw [isSmoothTorus_iff]
  have h : torusLift (torusFourier ξ) =
      fun x : Fin n → ℝ ↦ Complex.exp (Complex.I * ∑ i : Fin n, (ξ i : ℂ) * (x i : ℂ)) :=
    funext (torusFourier_lift ξ)
  rw [h]
  have hofReal : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (t : ℂ)) := Complex.ofRealCLM.contDiff
  fun_prop


@[simp]
theorem torusFourier_zero {n : ℕ} (x : PeriodicTorus n) :
    torusFourier (0 : Fin n → ℤ) x = 1 := by simp [torusFourier]

@[simp]
theorem torusFourier_add {n : ℕ} (ξ η : Fin n → ℤ) (x : PeriodicTorus n) :
    torusFourier (ξ + η) x = torusFourier ξ x * torusFourier η x := by
  simp only [torusFourier, Pi.add_apply, _root_.fourier_add, Finset.prod_mul_distrib]

@[simp]
theorem torusFourier_neg {n : ℕ} (ξ : Fin n → ℤ) (x : PeriodicTorus n) :
    torusFourier (-ξ) x = star (torusFourier ξ x) := by
  simp only [torusFourier, Pi.neg_apply, _root_.fourier_neg, starRingEnd_apply]
  exact (map_prod (starRingEnd ℂ) _ _).symm

/-- Partial derivatives of `torusLift (torusFourier ξ)`. -/
theorem partialDerivVec_torusLift_torusFourier {n : ℕ} (ξ : Fin n → ℤ) :
    ∀ (k : ℕ) (α : MultiIndex n) (x : Fin n → ℝ), α.degree = k →
      partialDerivVec ℝ α (torusLift (torusFourier ξ)) x =
        (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (α i)) * torusLift (torusFourier ξ) x
  | 0, α, x, hk => by
    have hα : α = 0 := MultiIndex.eq_zero_of_degree_eq_zero hk
    subst hα; simp [partialDerivVec_zero]
  | k + 1, α, x, hk => by
    have hα_ne : α ≠ 0 := fun h ↦ by subst h; simp at hk
    obtain ⟨j, hj⟩ : ∃ j : Fin n, 0 < α j := by
      by_contra! h; exact hα_ne (funext fun i ↦ Nat.eq_zero_of_le_zero (h i))
    let α' : MultiIndex n := α - Pi.single j 1
    have hα_eq : α = Pi.single j 1 + α' := by
      ext i
      by_cases hij : i = j
      · subst hij; simp only [α', Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
      · simp [α', hij]
    have hα'_deg : α'.degree = k := by
      have h := congr_arg MultiIndex.degree hα_eq
      rw [MultiIndex.degree_add, MultiIndex.degree_single, hk] at h; omega
    have hcd := (torusFourier_smooth ξ).contDiffAt (x := x)
    rw [hα_eq, partialDerivVec_single_add (𝕜 := ℝ) j α' (hcd.of_le (by simp))]
    have hfun : partialDerivVec ℝ α' (torusLift (torusFourier ξ)) =
        fun y ↦ (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (α' i)) *
          torusLift (torusFourier ξ) y :=
      funext fun y ↦ partialDerivVec_torusLift_torusFourier ξ k α' y hα'_deg
    rw [hfun]
    let L : (Fin n → ℝ) →L[ℝ] ℂ :=
      (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ |>.comp
        (∑ i : Fin n, ((ξ i : ℝ) • Complex.ofRealCLM).comp (ContinuousLinearMap.proj i))
    have hL_apply (y : Fin n → ℝ) : L y = Complex.I * ∑ i : Fin n, (ξ i : ℂ) * (y i : ℂ) := by
      simp [L, ContinuousLinearMap.comp_apply, Complex.real_smul, Complex.ofRealCLM_apply]
    have hL_single : L (Pi.single j 1) = Complex.I * (ξ j : ℂ) := by
      rw [hL_apply, Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]; simp
    have hderiv_lift : HasFDerivAt (torusLift (torusFourier ξ))
        ((torusLift (torusFourier ξ) x) • L) x := by
      have heq : torusLift (torusFourier ξ) = Complex.exp ∘ L := by
        funext y; rw [torusFourier_lift, Function.comp_apply, hL_apply]
      rw [heq]
      convert ((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).comp x L.hasFDerivAt
        using 1
      ext v; simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]
    rw [(hderiv_lift.const_mul _).fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      hL_single]
    have hprod : (∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (α' i)) * (Complex.I * (ξ j : ℂ)) =
        ∏ i : Fin n, (Complex.I * (ξ i : ℂ)) ^ (((Pi.single j 1 + α' : MultiIndex n)) i) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) _ (Finset.mem_univ j)]
      have hpow :
          (Complex.I * (ξ j : ℂ)) ^ (((Pi.single j 1 + α' : MultiIndex n)) j) =
            (Complex.I * (ξ j : ℂ)) ^ (α' j) * (Complex.I * (ξ j : ℂ)) := by
        simp [Pi.add_apply, Pi.single_eq_same, pow_add, mul_comm]
      have hrest :
          ∏ i ∈ Finset.univ.erase j,
              (Complex.I * (ξ i : ℂ)) ^ (((Pi.single j 1 + α' : MultiIndex n)) i) =
            ∏ i ∈ Finset.univ.erase j, (Complex.I * (ξ i : ℂ)) ^ (α' i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          simp [(Finset.mem_erase.1 hi).1, Pi.add_apply]
      rw [hpow, hrest]; ring
    rw [← hprod]; ring

theorem norm_partialDerivVec_torusLift_torusFourier_le {n : ℕ} (ξ : Fin n → ℤ)
    (α : MultiIndex n) (x : Fin n → ℝ) :
    ‖partialDerivVec ℝ α (torusLift (torusFourier ξ)) x‖ ≤
      (∑ i : Fin n, |(ξ i : ℝ)|) ^ α.degree := by
  rw [partialDerivVec_torusLift_torusFourier ξ α.degree α x rfl, norm_mul, torusLift_apply,
    norm_torusFourier_apply, mul_one, norm_prod]
  simp_rw [norm_pow]
  calc ∏ i : Fin n, ‖Complex.I * (ξ i : ℂ)‖ ^ (α i)
      ≤ ∏ i : Fin n, (∑ j : Fin n, |(ξ j : ℝ)|) ^ (α i) := by
        gcongr with i; simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (ξ j : ℝ)) (Finset.mem_univ i)
    _ = (∑ j : Fin n, |(ξ j : ℝ)|) ^ α.degree := by
        simp [Finset.prod_pow_eq_pow_sum, MultiIndex.degree_def]

/-- `torusFourier ξ` considered as an element of `L^p(torusMeasure n)`. -/
noncomputable def torusFourierLp {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (ξ : Fin n → ℤ) :
    Lp ℂ p (torusMeasure n) :=
  ContinuousMap.toLp (E := ℂ) p (torusMeasure n) ℂ ⟨torusFourier ξ, torusFourier_continuous ξ⟩

theorem orthonormal_torusFourier {n : ℕ} : Orthonormal ℂ (@torusFourierLp n 2 _) := by
  rw [orthonormal_iff_ite]; intro ξ η
  have hint : inner ℂ (torusFourierLp (n := n) 2 ξ) (torusFourierLp (n := n) 2 η) =
      ∫ z : PeriodicTorus n, torusFourier η z * star (torusFourier ξ z) ∂torusMeasure n := by
    simp only [torusFourierLp, ContinuousMap.inner_toLp, ContinuousMap.coe_mk, starRingEnd_apply]
  rw [hint]
  have heq : (fun z : PeriodicTorus n ↦ torusFourier η z * star (torusFourier ξ z)) =
      fun z ↦ UnitAddTorus.mFourier η (torusToUnitMeasurableEquiv n z) *
        star (UnitAddTorus.mFourier ξ (torusToUnitMeasurableEquiv n z)) := by
    funext z; simp [torusFourier_eq_mFourier, torusToUnitMeasurableEquiv]
  have hmp : MeasurePreserving (torusToUnitMeasurableEquiv n) (torusMeasure n)
      (Measure.pi fun _ ↦ AddCircle.haarAddCircle) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_circleToUnitHomeo
  rw [heq, hmp.integral_comp'
    (g := fun w : UnitAddTorus (Fin n) ↦
      UnitAddTorus.mFourier η w * star (UnitAddTorus.mFourier ξ w))]
  have horth := orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d := Fin n)) ξ η
  simp only [UnitAddTorus.mFourierLp, ContinuousMap.inner_toLp, starRingEnd_apply] at horth
  exact horth

theorem integral_torusFourier_mul_star {n : ℕ} (ξ η : Fin n → ℤ) :
    ∫ z : PeriodicTorus n, torusFourier ξ z * star (torusFourier η z) ∂torusMeasure n =
      if ξ = η then 1 else 0 := by
  have horth := orthonormal_iff_ite.mp (orthonormal_torusFourier (n := n)) η ξ
  simp only [torusFourierLp, ContinuousMap.inner_toLp, ContinuousMap.coe_mk, starRingEnd_apply]
    at horth
  simpa only [eq_comm] using horth

/-- Fourier coefficient `∫ x, f x * star (torusFourier ξ x) ∂torusMeasure n`. -/
noncomputable def torusFourierCoeff {n : ℕ} (f : PeriodicTorus n → ℂ) (ξ : Fin n → ℤ) : ℂ :=
  ∫ x : PeriodicTorus n, f x * star (torusFourier ξ x) ∂torusMeasure n

theorem torusFourierCoeff_eq_mFourierCoeff {n : ℕ} (f : PeriodicTorus n → ℂ) (ξ : Fin n → ℤ) :
    torusFourierCoeff f ξ =
      UnitAddTorus.mFourierCoeff (f ∘ (torusToUnitHomeo n).symm) ξ := by
  rw [torusFourierCoeff, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have heq : (fun x : PeriodicTorus n ↦ f x * star (torusFourier ξ x)) =
      fun x ↦ UnitAddTorus.mFourier (-ξ) (torusToUnitMeasurableEquiv n x) *
        (f ∘ (torusToUnitHomeo n).symm) (torusToUnitMeasurableEquiv n x) := by
    funext x; simp [torusFourier_eq_mFourier, UnitAddTorus.mFourier_neg,
      torusToUnitMeasurableEquiv, mul_comm]
  rw [heq]
  exact (measurePreserving_torusToUnitMeasurableEquiv n).integral_comp'
    (g := fun y : UnitAddTorus (Fin n) ↦ UnitAddTorus.mFourier (-ξ) y •
      (f ∘ (torusToUnitHomeo n).symm) y)

theorem hasSum_torusFourier_apply_of_summable {n : ℕ} {f : C(PeriodicTorus n, ℂ)}
    (h : Summable (torusFourierCoeff f)) (x : PeriodicTorus n) :
    HasSum (fun ξ ↦ torusFourierCoeff f ξ * torusFourier ξ x) (f x) := by
  let f' : C(UnitAddTorus (Fin n), ℂ) := ⟨f ∘ (torusToUnitHomeo n).symm,
    f.continuous.comp (torusToUnitHomeo n).symm.continuous⟩
  have hcoeff : ∀ ξ, UnitAddTorus.mFourierCoeff f' ξ = torusFourierCoeff f ξ := fun ξ ↦
    (torusFourierCoeff_eq_mFourierCoeff f ξ).symm
  have h' : Summable (UnitAddTorus.mFourierCoeff f') := h.congr fun ξ ↦ (hcoeff ξ).symm
  have hsum := UnitAddTorus.hasSum_mFourier_series_apply_of_summable h' (torusToUnitHomeo n x)
  simp only [f', ContinuousMap.coe_mk, Function.comp_apply, Homeomorph.symm_apply_apply,
    smul_eq_mul] at hsum
  refine hsum.congr_fun fun ξ ↦ ?_
  rw [← torusFourier_eq_mFourier]; congr 1
  exact (hcoeff ξ).symm

theorem hasSum_torusFourier_apply_of_isSmoothTorus {n : ℕ} {f : PeriodicTorus n → ℂ}
    (hf : IsSmoothTorus f) (x : PeriodicTorus n) :
    HasSum (fun ξ ↦ torusFourierCoeff f ξ * torusFourier ξ x) (f x) := by
  let f' : C(UnitAddTorus (Fin n), ℂ) :=
    ⟨f ∘ (torusToUnitHomeo n).symm, hf.continuous.comp (torusToUnitHomeo n).symm.continuous⟩
  have hlift : (fun y : Fin n → ℝ ↦ f' (fun i ↦ (y i : UnitAddCircle))) =
      fun y ↦ torusLift f ((2 * Real.pi) • y) := by
    funext y; simp only [f', ContinuousMap.coe_mk, Function.comp_apply, torusLift_apply]
    congr 1; ext i; simp [mul_comm]
  let S : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (2 * Real.pi) • ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hcd : ContDiff ℝ (n + 1 : ℕ) fun y : Fin n → ℝ ↦ f' (fun i ↦ (y i : UnitAddCircle)) := by
    rw [hlift]
    exact (hf.comp S.contDiff).of_le (WithTop.coe_le_coe.2 le_top)
  have hsumm : Summable fun ξ ↦ ‖UnitAddTorus.mFourierCoeff f' ξ‖ :=
    TauCeti.UnitAddTorus.summable_norm_mFourierCoeff (k := n + 1) (by simp) hcd
  have hcoeff : Summable (torusFourierCoeff (⟨f, hf.continuous⟩ : C(PeriodicTorus n, ℂ))) :=
    hsumm.of_norm.congr fun ξ ↦ (torusFourierCoeff_eq_mFourierCoeff f ξ).symm
  exact hasSum_torusFourier_apply_of_summable (f := ⟨f, hf.continuous⟩) hcoeff x

theorem eq_zero_of_forall_torusFourierCoeff_eq_zero {n : ℕ} {f : PeriodicTorus n → ℂ}
    (hf : IsSmoothTorus f) (h : ∀ ξ, torusFourierCoeff f ξ = 0) : f = 0 := by
  ext x; have hs := hasSum_torusFourier_apply_of_isSmoothTorus hf x
  simp_rw [h, zero_mul] at hs; exact hs.unique hasSum_zero

end TorusAndFourier

/-! ### 2. Complex Multi-Index Calculus Helpers -/

section CalculusHelpers

/-- `partialDerivVec` commutes with a continuous `ℝ`-linear post-composition. -/
theorem partialDerivVec_comp_clm {d : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (α : MultiIndex d)
    {u : (Fin d → ℝ) → E} {x : Fin d → ℝ} (hu : ContDiffAt ℝ α.degree u x) :
    partialDerivVec ℝ α (L ∘ u) x = L (partialDerivVec ℝ α u x) := by
  rw [partialDerivVec_def, partialDerivVec_def, L.iteratedFDeriv_comp_left hu le_rfl]; rfl

/-- Complex Leibniz rule for `partialDerivVec`. -/
theorem partialDerivVec_mul_complex {d : ℕ} {f g : (Fin d → ℝ) → ℂ} {x : Fin d → ℝ}
    (α : MultiIndex d) (hf : ContDiffAt ℝ α.degree f x) (hg : ContDiffAt ℝ α.degree g x) :
    partialDerivVec ℝ α (f * g) x =
      ∑ β ∈ MultiIndex.iicFinset α,
        (α.choose β : ℂ) * partialDerivVec ℝ β f x * partialDerivVec ℝ (α - β) g x := by
  let fR : (Fin d → ℝ) → ℝ := fun y ↦ Complex.reCLM (f y)
  let fI : (Fin d → ℝ) → ℝ := fun y ↦ Complex.imCLM (f y)
  let gR : (Fin d → ℝ) → ℝ := fun y ↦ Complex.reCLM (g y)
  let gI : (Fin d → ℝ) → ℝ := fun y ↦ Complex.imCLM (g y)
  have hfR : ContDiffAt ℝ α.degree fR x := Complex.reCLM.contDiff.contDiffAt.comp x hf
  have hfI : ContDiffAt ℝ α.degree fI x := Complex.imCLM.contDiff.contDiffAt.comp x hf
  have hgR : ContDiffAt ℝ α.degree gR x := Complex.reCLM.contDiff.contDiffAt.comp x hg
  have hgI : ContDiffAt ℝ α.degree gI x := Complex.imCLM.contDiff.contDiffAt.comp x hg
  have hprod : f * g = (Complex.ofRealCLM ∘ (fR * gR + -(fI * gI))) +
      (Complex.I • Complex.ofRealCLM) ∘ (fR * gI + fI * gR) := by
    ext y; apply Complex.ext
    · simp [fR, fI, gR, gI, sub_eq_add_neg]
    · simp [fR, fI, gR, gI]
  have hcd1 : ContDiffAt ℝ α.degree (fR * gR + -(fI * gI)) x := (hfR.mul hgR).add (hfI.mul hgI).neg
  have hcd2 : ContDiffAt ℝ α.degree (fR * gI + fI * gR) x := (hfR.mul hgI).add (hfI.mul hgR)
  have hsub1 : partialDerivVec ℝ α (fR * gR + -(fI * gI)) x =
      partialDerivVec ℝ α (fR * gR) x - partialDerivVec ℝ α (fI * gI) x := by
    have hmul : (fR * gR + -(fI * gI)) =
        (fun y ↦ fR y * gR y) + (fun y ↦ -(fI y * gI y)) := rfl
    rw [hmul, partialDerivVec_add (hfR.mul hgR) (hfI.mul hgI).neg,
      show (fun y ↦ -(fI y * gI y)) = -(fI * gI) from rfl, partialDerivVec_neg, sub_eq_add_neg]
    rfl
  have hadd2 : partialDerivVec ℝ α (fR * gI + fI * gR) x =
      partialDerivVec ℝ α (fR * gI) x + partialDerivVec ℝ α (fI * gR) x :=
    partialDerivVec_add (hfR.mul hgI) (hfI.mul hgR)
  have hsplit (h : (Fin d → ℝ) → ℂ) (hh : ContDiffAt ℝ α.degree h x)
      (γ : MultiIndex d) (hγ : γ ≤ α) :
      partialDerivVec ℝ γ h x = ((partialDerivVec ℝ γ (fun y ↦ Complex.reCLM (h y)) x : ℝ) : ℂ) +
        Complex.I * ((partialDerivVec ℝ γ (fun y ↦ Complex.imCLM (h y)) x : ℝ) : ℂ) := by
    let hr : (Fin d → ℝ) → ℝ := fun y ↦ Complex.reCLM (h y)
    let hi : (Fin d → ℝ) → ℝ := fun y ↦ Complex.imCLM (h y)
    have hγdeg : (γ.degree : WithTop ℕ∞) ≤ α.degree := by
      exact_mod_cast Finset.sum_le_sum fun i _ ↦ hγ i
    have hR : ContDiffAt ℝ γ.degree hr x :=
      (Complex.reCLM.contDiff.contDiffAt.comp x hh).of_le hγdeg
    have hI : ContDiffAt ℝ γ.degree hi x :=
      (Complex.imCLM.contDiff.contDiffAt.comp x hh).of_le hγdeg
    have heq : h = (⇑Complex.ofRealCLM ∘ hr) + (⇑(Complex.I • Complex.ofRealCLM) ∘ hi) := by
      funext y; simp only [Function.comp_apply, Pi.add_apply, Complex.ofRealCLM_apply,
        smul_apply, smul_eq_mul, hr, hi, Complex.reCLM_apply, Complex.imCLM_apply]
      rw [mul_comm Complex.I, Complex.re_add_im]
    conv_lhs => rw [heq]
    rw [partialDerivVec_add (Complex.ofRealCLM.contDiff.contDiffAt.comp x hR)
        ((Complex.I • Complex.ofRealCLM).contDiff.contDiffAt.comp x hI),
      partialDerivVec_comp_clm _ γ hR, partialDerivVec_comp_clm _ γ hI]
    simp only [smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]; rfl
  rw [hprod, partialDerivVec_add (Complex.ofRealCLM.contDiff.contDiffAt.comp x hcd1)
      ((Complex.I • Complex.ofRealCLM).contDiff.contDiffAt.comp x hcd2),
    partialDerivVec_comp_clm _ α hcd1, partialDerivVec_comp_clm _ α hcd2, hsub1, hadd2,
    partialDerivVec_mul α hfR hgR, partialDerivVec_mul α hfI hgI,
    partialDerivVec_mul α hfR hgI, partialDerivVec_mul α hfI hgR]
  simp only [smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [hsplit f hf β (MultiIndex.mem_iicFinset_iff.1 hβ),
    hsplit g hg (α - β) (fun i ↦ Nat.sub_le _ _)]
  change _ = _ * (((partialDerivVec ℝ β fR x : ℝ) : ℂ) +
      Complex.I * ((partialDerivVec ℝ β fI x : ℝ) : ℂ)) *
    (((partialDerivVec ℝ (α - β) gR x : ℝ) : ℂ) +
      Complex.I * ((partialDerivVec ℝ (α - β) gI x : ℝ) : ℂ))
  ring_nf; simp [Complex.I_sq]; ring

/-- Evaluation of `iteratedFDeriv ℝ j F x` on basis vectors agrees with `partialDerivVec`. -/
theorem iteratedFDeriv_piSingle_eq_partialDerivVec {n : ℕ} {F : (Fin n → ℝ) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ∀ (j : ℕ) (σ : Fin j → Fin n) (x : Fin n → ℝ),
      iteratedFDeriv ℝ j F x (fun r ↦ Pi.single (σ r) 1) =
        partialDerivVec ℝ (∑ r : Fin j, Pi.single (σ r) 1) F x
  | 0, _, x => by simp [partialDerivVec_zero]
  | j + 1, σ, x => by
    let α' : MultiIndex n := ∑ r : Fin j, Pi.single (σ r.succ) 1
    have hfun : (fun y : Fin n → ℝ ↦
        iteratedFDeriv ℝ j F y (fun r ↦ Pi.single (σ r.succ) 1)) =
        partialDerivVec ℝ α' F := funext fun y ↦
      iteratedFDeriv_piSingle_eq_partialDerivVec hF j (fun r ↦ σ r.succ) y
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j F) x :=
      (hF.differentiable_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top j))).differentiableAt
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ Fin n → ℝ) ℂ
      (fun r ↦ Pi.single (σ r.succ) 1)
    have hfd : fderiv ℝ (L ∘ iteratedFDeriv ℝ j F) x =
        L.comp (fderiv ℝ (iteratedFDeriv ℝ j F) x) :=
      L.hasFDerivAt.comp x hdiff.hasFDerivAt |>.fderiv
    rw [iteratedFDeriv_succ_apply_left]
    change L (fderiv ℝ (iteratedFDeriv ℝ j F) x (Pi.single (σ 0) 1)) = _
    rw [← ContinuousLinearMap.comp_apply, ← hfd, show (L ∘ iteratedFDeriv ℝ j F) = _ from hfun,
      ← partialDerivVec_single_add (𝕜 := ℝ) (σ 0) α' (hF.contDiffAt.of_le (by simp))]
    congr 1; rw [Fin.sum_univ_succ]

/-- Bound on `‖iteratedFDeriv ℝ j F x‖` in terms of coordinate partial derivatives of degree `j`. -/
theorem norm_iteratedFDeriv_le_of_partialDerivVec {n j : ℕ} {F : (Fin n → ℝ) → ℂ}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) {x : Fin n → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ α : MultiIndex n, α.degree = j → ‖partialDerivVec ℝ α F x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j F x‖ ≤ (n : ℝ) ^ j * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv (r : Fin j) : v r = ∑ i : Fin n, (v r i) • (Pi.single i 1 : Fin n → ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : iteratedFDeriv ℝ j F x v =
      ∑ σ : Fin j → Fin n, (∏ r : Fin j, v r (σ r)) •
        iteratedFDeriv ℝ j F x (fun r ↦ Pi.single (σ r) 1) := by
    conv_lhs => rw [show v = fun r ↦ ∑ i : Fin n, (v r i) • (Pi.single i 1 : Fin n → ℝ)
      from funext hv, ContinuousMultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦
      (iteratedFDeriv ℝ j F x).toMultilinearMap.map_smul_univ (fun r ↦ v r (σ r)) _
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Fin j → Fin n,
        ‖(∏ r : Fin j, v r (σ r)) • iteratedFDeriv ℝ j F x (fun r ↦ Pi.single (σ r) 1)‖
      = ∑ σ : Fin j → Fin n,
          (∏ r : Fin j, |v r (σ r)|) * ‖partialDerivVec ℝ (∑ r, Pi.single (σ r) 1) F x‖ := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [iteratedFDeriv_piSingle_eq_partialDerivVec hF, norm_smul, Real.norm_eq_abs, abs_prod]
    _ ≤ ∑ _σ : Fin j → Fin n, (∏ r : Fin j, ‖v r‖) * B := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hdeg : MultiIndex.degree (∑ r : Fin j, Pi.single (σ r) 1) = j := by
          simp_rw [MultiIndex.degree_def, Finset.sum_apply, Pi.single_apply]
          rw [Finset.sum_comm]; simp
        have hprod : ∏ r : Fin j, |v r (σ r)| ≤ ∏ r : Fin j, ‖v r‖ := by
          gcongr with r; exact norm_le_pi_norm (v r) (σ r)
        exact mul_le_mul hprod (hB _ hdeg) (norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = (n : ℝ) ^ j * B * ∏ r : Fin j, ‖v r‖ := by
        simp [Finset.sum_const, Fintype.card_fin]; ring

end CalculusHelpers

end

end Ultradifferentiable
