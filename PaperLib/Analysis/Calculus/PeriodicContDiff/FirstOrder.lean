module

public import PaperLib.Analysis.Calculus.PeriodicContDiff.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# First-Order Periodic $C^1$ Space, Trigonometric Modes, and Zero-Mean Primitives

Constructs the Banach space `C_T^1(ℝ, E)` (`PaperLib.PeriodicContDiff.PeriodicC1Space T E`) of
`T`-periodic continuously differentiable maps `ℝ → E` equipped with the exact sum norm
`‖u‖ = ‖u.toC0‖ + ‖u.derivC0‖`, together with rescaled `T`-periodic trigonometric modes on `C_T^0`
and `C_T^1`, structural continuous linear operators, half-period symmetry projections and closed
periodic/antiperiodic submodules, and the zero-mean periodic antiderivative operator
`PeriodicC0Space.zeroMeanAntiderivL`.

## Main declarations

* `PaperLib.PeriodicContDiff.PeriodicC0Space.cosMode`,
  `PaperLib.PeriodicContDiff.PeriodicC0Space.sinMode`,
  `PaperLib.PeriodicContDiff.PeriodicC0Space.cosModeL`,
  `PaperLib.PeriodicContDiff.PeriodicC0Space.sinModeL`:
  rescaled `T`-periodic trigonometric modes on `C_T^0(ℝ, E)`.
* `PaperLib.PeriodicContDiff.PeriodicC0Space.halfPeriodPosProj`,
  `PaperLib.PeriodicContDiff.PeriodicC0Space.halfPeriodNegProj`,
  `PaperLib.PeriodicContDiff.PeriodicC0Space.halfPeriodPosSubmodule`,
  `PaperLib.PeriodicContDiff.PeriodicC0Space.halfPeriodNegSubmodule`: half-period symmetry
  projections and closed invariant submodules on `C_T^0(ℝ, E)`.
* `PaperLib.PeriodicContDiff.PeriodicC1Space`: Banach space `C_T^1(ℝ, E)` with exact norm
  `‖u.toC0‖ + ‖u.derivC0‖`, `ofHasDerivAtPeriodic`, and `ofContDiffPeriodic`.
* `PeriodicC1Space.toC0L`, `PeriodicC1Space.derivC0L`, `PeriodicC1Space.evalCLM`,
  `PeriodicC1Space.constL`, `PeriodicC1Space.compLeftL`, `PeriodicC1Space.phaseShiftL`,
  `PeriodicC1Space.reflectL`: bounded linear structural operators on `C_T^1(ℝ, E)`.
* `PeriodicC1Space.cosModeC1L`, `PeriodicC1Space.sinModeC1L`, `PeriodicC1Space.halfPeriodPosProj`,
  `PeriodicC1Space.halfPeriodNegProj`, `PeriodicC1Space.halfPeriodPosSubmodule`,
  `PeriodicC1Space.halfPeriodNegSubmodule`: rescaled modes and half-period splitting on `C_T^1`.
* `PeriodicC0Space.zeroMeanAntiderivL`, `PeriodicC1Space.periodMeanL_derivC0`,
  `PeriodicC1Space.eq_zeroMeanAntiderivL_of_derivC0L_eq`: zero-mean periodic primitives.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace PaperLib.PeriodicContDiff

/-! ### 1. Rescaled Trigonometric Modes and Half-Period Projections on `PeriodicC0Space` -/

namespace PeriodicC0Space

section Modes

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar `T`-periodic cosine mode `t ↦ cos (n * (2π / T) * t)` in `PeriodicC0Space T ℝ`. -/
def cosMode (hT : 0 < T) (n : ℕ) : PeriodicC0Space T ℝ :=
  ofPeriodicContinuous hT (fun t : ℝ ↦ Real.cos ((n : ℝ) * (2 * Real.pi / T) * t)) (by fun_prop)
    fun t ↦ by
      dsimp only
      have harg : (n : ℝ) * (2 * Real.pi / T) * (t + T) =
          (n : ℝ) * (2 * Real.pi / T) * t + n * (2 * Real.pi) := by
        field_simp [hT.ne']
      rw [harg, Real.cos_add_nat_mul_two_pi]

/-- Scalar `T`-periodic sine mode `t ↦ sin (n * (2π / T) * t)` in `PeriodicC0Space T ℝ`. -/
def sinMode (hT : 0 < T) (n : ℕ) : PeriodicC0Space T ℝ :=
  ofPeriodicContinuous hT (fun t : ℝ ↦ Real.sin ((n : ℝ) * (2 * Real.pi / T) * t)) (by fun_prop)
    fun t ↦ by
      dsimp only
      have harg : (n : ℝ) * (2 * Real.pi / T) * (t + T) =
          (n : ℝ) * (2 * Real.pi / T) * t + n * (2 * Real.pi) := by
        field_simp [hT.ne']
      rw [harg, Real.sin_add_nat_mul_two_pi]

@[simp, grind =]
theorem cosMode_apply (hT : 0 < T) (n : ℕ) (t : ℝ) :
    cosMode hT n t = Real.cos ((n : ℝ) * (2 * Real.pi / T) * t) := by
  exact ofPeriodicContinuous_apply hT _ _ _ t

@[simp, grind =]
theorem sinMode_apply (hT : 0 < T) (n : ℕ) (t : ℝ) :
    sinMode hT n t = Real.sin ((n : ℝ) * (2 * Real.pi / T) * t) := by
  exact ofPeriodicContinuous_apply hT _ _ _ t

theorem norm_cosMode_le_one (hT : 0 < T) (n : ℕ) : ‖cosMode hT n‖ ≤ 1 :=
  norm_le_of_forall_apply_le zero_le_one fun t ↦ by
    simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _

theorem norm_sinMode_le_one (hT : 0 < T) (n : ℕ) : ‖sinMode hT n‖ ≤ 1 :=
  norm_le_of_forall_apply_le zero_le_one fun t ↦ by
    simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _

/-- Rescaled cosine mode operator `a ↦ (t ↦ cos (n * (2π / T) * t) • a)` into `C_T^0(ℝ, E)`. -/
def cosModeL (hT : 0 < T) (n : ℕ) : E →L[ℝ] PeriodicC0Space T E :=
  (bilinearComp (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    (cosMode hT n)).comp constL

/-- Rescaled sine mode operator `a ↦ (t ↦ sin (n * (2π / T) * t) • a)` into `C_T^0(ℝ, E)`. -/
def sinModeL (hT : 0 < T) (n : ℕ) : E →L[ℝ] PeriodicC0Space T E :=
  (bilinearComp (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    (sinMode hT n)).comp constL

@[simp, grind =]
theorem cosModeL_apply (hT : 0 < T) (n : ℕ) (a : E) (t : ℝ) :
    cosModeL hT n a t = Real.cos ((n : ℝ) * (2 * Real.pi / T) * t) • a := by
  simp [cosModeL]

@[simp, grind =]
theorem sinModeL_apply (hT : 0 < T) (n : ℕ) (a : E) (t : ℝ) :
    sinModeL hT n a t = Real.sin ((n : ℝ) * (2 * Real.pi / T) * t) • a := by
  simp [sinModeL]

theorem norm_cosModeL_le_one (hT : 0 < T) (n : ℕ) :
    ‖cosModeL (E := E) hT n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [one_mul]
    exact norm_le_of_forall_apply_le (norm_nonneg a) fun t ↦ by
      rw [cosModeL_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg a) (Real.abs_cos_le_one _)

theorem norm_sinModeL_le_one (hT : 0 < T) (n : ℕ) :
    ‖sinModeL (E := E) hT n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    rw [one_mul]
    exact norm_le_of_forall_apply_le (norm_nonneg a) fun t ↦ by
      rw [sinModeL_apply, norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg a) (Real.abs_sin_le_one _)

end Modes

section HalfPeriodSymmetry

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Half-period translation `S = phaseShiftL (T / 2)` satisfies `S ∘ S = id` on `C_T^0(ℝ, E)`. -/
@[simp]
theorem phaseShiftL_half_comp_self :
    (phaseShiftL (T := T) (E := E) (T / 2)).comp (phaseShiftL (T / 2)) =
      ContinuousLinearMap.id ℝ _ := by
  ext u t
  simp [add_halves]

/-- Continuous projection `(1 / 2) • (id + τ_{T/2})` onto the `T/2`-periodic subspace of
`C_T^0(ℝ, E)`. -/
def halfPeriodPosProj : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + phaseShiftL (T / 2))

/-- Continuous projection `(1 / 2) • (id - τ_{T/2})` onto the `T/2`-antiperiodic subspace of
`C_T^0(ℝ, E)`. -/
def halfPeriodNegProj : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ - phaseShiftL (T / 2))

@[simp, grind =]
theorem halfPeriodPosProj_apply (u : PeriodicC0Space T E) (t : ℝ) :
    halfPeriodPosProj u t = (1 / 2 : ℝ) • (u t + u (t - T / 2)) := by
  simp [halfPeriodPosProj]

@[simp, grind =]
theorem halfPeriodNegProj_apply (u : PeriodicC0Space T E) (t : ℝ) :
    halfPeriodNegProj u t = (1 / 2 : ℝ) • (u t - u (t - T / 2)) := by
  simp [halfPeriodNegProj]

@[simp]
theorem halfPeriodPosProj_add_halfPeriodNegProj :
    halfPeriodPosProj (T := T) (E := E) + halfPeriodNegProj = ContinuousLinearMap.id ℝ _ := by
  ext u t
  simp only [_root_.add_apply, halfPeriodPosProj_apply, halfPeriodNegProj_apply,
    ContinuousLinearMap.id_apply, add_apply]
  module

@[simp]
theorem halfPeriodPosProj_comp_halfPeriodPosProj :
    (halfPeriodPosProj (T := T) (E := E)).comp halfPeriodPosProj = halfPeriodPosProj := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, halfPeriodPosProj_apply, sub_sub, add_halves,
    apply_sub_period]
  module

@[simp]
theorem halfPeriodNegProj_comp_halfPeriodNegProj :
    (halfPeriodNegProj (T := T) (E := E)).comp halfPeriodNegProj = halfPeriodNegProj := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, halfPeriodNegProj_apply, sub_sub, add_halves,
    apply_sub_period]
  module

@[simp]
theorem halfPeriodPosProj_comp_halfPeriodNegProj :
    (halfPeriodPosProj (T := T) (E := E)).comp halfPeriodNegProj = 0 := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, halfPeriodPosProj_apply, halfPeriodNegProj_apply,
    sub_sub, add_halves, apply_sub_period, _root_.zero_apply, zero_apply]
  module

@[simp]
theorem halfPeriodNegProj_comp_halfPeriodPosProj :
    (halfPeriodNegProj (T := T) (E := E)).comp halfPeriodPosProj = 0 := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, halfPeriodPosProj_apply, halfPeriodNegProj_apply,
    sub_sub, add_halves, apply_sub_period, _root_.zero_apply, zero_apply]
  module

variable (T E) in
/-- Closed `ℝ`-submodule of `T/2`-periodic functions inside `PeriodicC0Space T E`. -/
def halfPeriodPosSubmodule : Submodule ℝ (PeriodicC0Space T E) where
  carrier := {u | ∀ t : ℝ, u (t - T / 2) = u t}
  zero_mem' _ := rfl
  add_mem' hu hv t := by simp [hu t, hv t]
  smul_mem' c u hu t := by simp [hu t]

variable (T E) in
/-- Closed `ℝ`-submodule of `T/2`-antiperiodic functions inside `PeriodicC0Space T E`. -/
def halfPeriodNegSubmodule : Submodule ℝ (PeriodicC0Space T E) where
  carrier := {u | ∀ t : ℝ, u (t - T / 2) = -u t}
  zero_mem' _ := by simp
  add_mem' hu hv t := by simp [hu t, hv t]; abel
  smul_mem' c u hu t := by simp [hu t]

@[grind =]
theorem mem_halfPeriodPosSubmodule_iff {u : PeriodicC0Space T E} :
    u ∈ halfPeriodPosSubmodule T E ↔ ∀ t : ℝ, u (t - T / 2) = u t :=
  Iff.rfl

@[grind =]
theorem mem_halfPeriodNegSubmodule_iff {u : PeriodicC0Space T E} :
    u ∈ halfPeriodNegSubmodule T E ↔ ∀ t : ℝ, u (t - T / 2) = -u t :=
  Iff.rfl

theorem isClosed_halfPeriodPosSubmodule :
    IsClosed (halfPeriodPosSubmodule T E : Set (PeriodicC0Space T E)) := by
  let F : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E :=
    phaseShiftL (T / 2) - ContinuousLinearMap.id ℝ _
  have h : (halfPeriodPosSubmodule T E : Set (PeriodicC0Space T E)) = F ⁻¹' {0} := by
    ext u
    simp [mem_halfPeriodPosSubmodule_iff, F, sub_eq_zero, PeriodicC0Space.ext_iff]
  rw [h]
  exact isClosed_singleton.preimage F.continuous

theorem isClosed_halfPeriodNegSubmodule :
    IsClosed (halfPeriodNegSubmodule T E : Set (PeriodicC0Space T E)) := by
  let F : PeriodicC0Space T E →L[ℝ] PeriodicC0Space T E :=
    phaseShiftL (T / 2) + ContinuousLinearMap.id ℝ _
  have h : (halfPeriodNegSubmodule T E : Set (PeriodicC0Space T E)) = F ⁻¹' {0} := by
    ext u
    simp [mem_halfPeriodNegSubmodule_iff, F, add_eq_zero_iff_eq_neg, PeriodicC0Space.ext_iff]
  rw [h]
  exact isClosed_singleton.preimage F.continuous

instance instCompleteSpace_halfPeriodPosSubmodule [CompleteSpace E] :
    CompleteSpace (halfPeriodPosSubmodule T E) :=
  (isClosed_halfPeriodPosSubmodule (T := T) (E := E)).completeSpace_coe

instance instCompleteSpace_halfPeriodNegSubmodule [CompleteSpace E] :
    CompleteSpace (halfPeriodNegSubmodule T E) :=
  (isClosed_halfPeriodNegSubmodule (T := T) (E := E)).completeSpace_coe

theorem halfPeriodPosProj_mem (u : PeriodicC0Space T E) :
    halfPeriodPosProj u ∈ halfPeriodPosSubmodule T E := fun t ↦ by
  simp only [halfPeriodPosProj_apply, sub_sub, add_halves, apply_sub_period]
  rw [add_comm]

theorem halfPeriodNegProj_mem (u : PeriodicC0Space T E) :
    halfPeriodNegProj u ∈ halfPeriodNegSubmodule T E := fun t ↦ by
  simp only [halfPeriodNegProj_apply, sub_sub, add_halves, apply_sub_period]
  module

end HalfPeriodSymmetry

end PeriodicC0Space

/-! ### 2. The Banach Space `PeriodicC1Space` (`C_T^1(ℝ, E)`) -/

/-- The Banach space `C_T^1(ℝ, E)` of `T`-periodic continuously differentiable maps `ℝ → E`
endowed with the exact `ℓ¹`-sum norm `‖u‖ = ‖u.toC0‖ + ‖u.derivC0‖`. -/
structure PeriodicC1Space (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying `T`-periodic continuous function. -/
  toC0 : PeriodicC0Space T E
  /-- The `T`-periodic continuous first derivative. -/
  derivC0 : PeriodicC0Space T E
  /-- Pointwise differentiability `HasDerivAt u (u' t) t`. -/
  hasDerivAt' : ∀ t : ℝ, HasDerivAt (toC0 : ℝ → E) (derivC0 t) t

namespace PeriodicC1Space

section Basic

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

instance : FunLike (PeriodicC1Space T E) ℝ E where
  coe u := u.toC0
  coe_injective u v h := by
    cases u with | mk u u' hu =>
    cases v with | mk v v' hv =>
    have huv : u = v := PeriodicC0Space.ext fun t ↦ congrFun h t
    subst huv
    have huv' : u' = v' := PeriodicC0Space.ext fun t ↦ (hu t).unique (hv t)
    subst huv'
    rfl

/-- Extensionality by pointwise equality on `ℝ`. -/
@[ext]
theorem ext {u v : PeriodicC1Space T E} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h

@[simp, grind =]
theorem toC0_apply (u : PeriodicC1Space T E) (t : ℝ) : u.toC0 t = u t := rfl

theorem toC0_injective : Function.Injective (toC0 : PeriodicC1Space T E → PeriodicC0Space T E) :=
  fun _ _ h ↦ ext fun t ↦ by rw [← toC0_apply, ← toC0_apply, h]

/-- Pointwise differentiability `HasDerivAt u (u.derivC0 t) t`. -/
theorem hasDerivAt (u : PeriodicC1Space T E) (t : ℝ) : HasDerivAt (u : ℝ → E) (u.derivC0 t) t :=
  u.hasDerivAt' t

theorem differentiable (u : PeriodicC1Space T E) : Differentiable ℝ (u : ℝ → E) :=
  fun t ↦ (u.hasDerivAt t).differentiableAt

@[simp, grind =]
theorem deriv_eq (u : PeriodicC1Space T E) (t : ℝ) : deriv (u : ℝ → E) t = u.derivC0 t :=
  (u.hasDerivAt t).deriv

theorem periodic (u : PeriodicC1Space T E) : Function.Periodic u T := u.toC0.periodic

theorem periodic_deriv (u : PeriodicC1Space T E) : Function.Periodic (deriv (u : ℝ → E)) T :=
  u.periodic.deriv

@[simp, grind =]
theorem apply_add_period (u : PeriodicC1Space T E) (t : ℝ) : u (t + T) = u t := u.periodic t

@[simp, grind =]
theorem apply_sub_period (u : PeriodicC1Space T E) (t : ℝ) : u (t - T) = u t := u.periodic.sub_eq t

theorem continuous (u : PeriodicC1Space T E) : Continuous (u : ℝ → E) := u.toC0.continuous

theorem continuous_deriv (u : PeriodicC1Space T E) : Continuous (deriv (u : ℝ → E)) := by
  have heq : deriv (u : ℝ → E) = u.derivC0 := funext u.deriv_eq
  rw [heq]
  exact u.derivC0.continuous

private theorem periodic_coe_nsmul (n : ℕ) (u : PeriodicC0Space T E) (t : ℝ) :
    (n • u) t = n • u t := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, succ_nsmul, PeriodicC0Space.add_apply, ih]

private theorem periodic_coe_zsmul (n : ℤ) (u : PeriodicC0Space T E) (t : ℝ) :
    (n • u) t = n • u t := by
  cases n with
  | ofNat n => simpa using periodic_coe_nsmul n u t
  | negSucc n => rw [negSucc_zsmul, negSucc_zsmul, PeriodicC0Space.neg_apply, periodic_coe_nsmul]

instance : Zero (PeriodicC1Space T E) :=
  ⟨⟨0, 0, fun t ↦ by convert hasDerivAt_const t (0 : E) using 1 <;> simp [funext_iff]⟩⟩

instance : Add (PeriodicC1Space T E) :=
  ⟨fun u v ↦ ⟨u.toC0 + v.toC0, u.derivC0 + v.derivC0, fun t ↦ by
    convert (u.hasDerivAt t).add (v.hasDerivAt t) using 1 <;> simp [funext_iff]⟩⟩

instance : Neg (PeriodicC1Space T E) :=
  ⟨fun u ↦ ⟨-u.toC0, -u.derivC0, fun t ↦ by
    convert (u.hasDerivAt t).neg using 1 <;> simp [funext_iff]⟩⟩

instance : Sub (PeriodicC1Space T E) :=
  ⟨fun u v ↦ ⟨u.toC0 - v.toC0, u.derivC0 - v.derivC0, fun t ↦ by
    convert (u.hasDerivAt t).sub (v.hasDerivAt t) using 1 <;> simp [funext_iff]⟩⟩

instance : SMul ℝ (PeriodicC1Space T E) :=
  ⟨fun c u ↦ ⟨c • u.toC0, c • u.derivC0, fun t ↦ by
    convert (u.hasDerivAt t).const_smul c using 1 <;> simp [funext_iff]⟩⟩

instance : SMul ℕ (PeriodicC1Space T E) :=
  ⟨fun n u ↦ ⟨n • u.toC0, n • u.derivC0, fun t ↦ by
    convert (u.hasDerivAt t).const_smul (n : ℝ) using 1
    · exact funext fun s ↦ by rw [periodic_coe_nsmul, Nat.cast_smul_eq_nsmul]; rfl
    · rw [periodic_coe_nsmul, Nat.cast_smul_eq_nsmul]⟩⟩

instance : SMul ℤ (PeriodicC1Space T E) :=
  ⟨fun n u ↦ ⟨n • u.toC0, n • u.derivC0, fun t ↦ by
    convert (u.hasDerivAt t).const_smul (n : ℝ) using 1
    · exact funext fun s ↦ by rw [periodic_coe_zsmul, Int.cast_smul_eq_zsmul]; rfl
    · rw [periodic_coe_zsmul, Int.cast_smul_eq_zsmul]⟩⟩

section AlgSimp

variable (u v : PeriodicC1Space T E) (c t : ℝ) (n : ℕ) (m : ℤ)

@[simp] theorem toC0_zero : (0 : PeriodicC1Space T E).toC0 = 0 := rfl

@[simp] theorem toC0_add : (u + v).toC0 = u.toC0 + v.toC0 := rfl

@[simp] theorem toC0_neg : (-u).toC0 = -u.toC0 := rfl

@[simp] theorem toC0_sub : (u - v).toC0 = u.toC0 - v.toC0 := rfl

@[simp] theorem toC0_smul : (c • u).toC0 = c • u.toC0 := rfl

@[simp] theorem toC0_nsmul : (n • u).toC0 = n • u.toC0 := rfl

@[simp] theorem toC0_zsmul : (m • u).toC0 = m • u.toC0 := rfl

@[simp] theorem derivC0_zero : (0 : PeriodicC1Space T E).derivC0 = 0 := rfl

@[simp] theorem derivC0_add : (u + v).derivC0 = u.derivC0 + v.derivC0 := rfl

@[simp] theorem derivC0_neg : (-u).derivC0 = -u.derivC0 := rfl

@[simp] theorem derivC0_sub : (u - v).derivC0 = u.derivC0 - v.derivC0 := rfl

@[simp] theorem derivC0_smul : (c • u).derivC0 = c • u.derivC0 := rfl

@[simp, grind =] theorem zero_apply : (0 : PeriodicC1Space T E) t = 0 := rfl

@[simp, grind =] theorem add_apply : (u + v) t = u t + v t := rfl

@[simp, grind =] theorem neg_apply : (-u) t = -u t := rfl

@[simp, grind =] theorem sub_apply : (u - v) t = u t - v t := rfl

@[simp, grind =] theorem smul_apply : (c • u) t = c • u t := rfl

end AlgSimp

instance : AddCommGroup (PeriodicC1Space T E) :=
  Function.Injective.addCommGroup toC0 toC0_injective toC0_zero toC0_add toC0_neg toC0_sub
    (fun u n ↦ toC0_nsmul u n) (fun u m ↦ toC0_zsmul u m)

instance : Module ℝ (PeriodicC1Space T E) :=
  Function.Injective.module ℝ
    ({ toFun := toC0, map_zero' := toC0_zero, map_add' := toC0_add } :
      PeriodicC1Space T E →+ PeriodicC0Space T E)
    toC0_injective fun c u ↦ toC0_smul u c

/-- Exact `ℓ¹`-sum norm `‖u‖ = ‖u.toC0‖ + ‖u.derivC0‖`. -/
instance instNorm : Norm (PeriodicC1Space T E) := ⟨fun u ↦ ‖u.toC0‖ + ‖u.derivC0‖⟩

theorem norm_def (u : PeriodicC1Space T E) : ‖u‖ = ‖u.toC0‖ + ‖u.derivC0‖ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicC1Space T E) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ add_nonneg (norm_nonneg u.toC0) (norm_nonneg u.derivC0)
      norm_smul := fun (c : ℝ) u ↦ by
        rw [norm_def, norm_def, toC0_smul, derivC0_smul, norm_smul, norm_smul, mul_add]
      norm_triangle := fun u v ↦ by
        rw [norm_def, norm_def, norm_def, toC0_add, derivC0_add]
        linarith [norm_add_le u.toC0 v.toC0, norm_add_le u.derivC0 v.derivC0]
      norm_eq_zero_iff := fun u ↦ by
        rw [norm_def]
        refine ⟨fun h ↦ toC0_injective (norm_eq_zero.mp
          (le_antisymm (by linarith [norm_nonneg u.derivC0]) (norm_nonneg _))), ?_⟩
        rintro rfl
        simp }

instance instNormedSpace : NormedSpace ℝ (PeriodicC1Space T E) where
  norm_smul_le c u := by
    rw [norm_def, toC0_smul, derivC0_smul, norm_smul, norm_smul, ← mul_add, norm_def]

/-- `PeriodicC1Space T E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicC1Space T E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hlip₀ : LipschitzWith 1 (toC0 : PeriodicC1Space T E → PeriodicC0Space T E) :=
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_def, toC0_sub]
        exact le_add_of_nonneg_right (norm_nonneg _)
    have hlip₁ : LipschitzWith 1 (derivC0 : PeriodicC1Space T E → PeriodicC0Space T E) :=
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_def, derivC0_sub]
        exact le_add_of_nonneg_left (norm_nonneg _)
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (hlip₀.uniformContinuous.comp_cauchySeq hu)
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (hlip₁.uniformContinuous.comp_cauchySeq hu)
    have toUnif : ∀ (w : ℕ → PeriodicC0Space T E) (z : PeriodicC0Space T E),
        Tendsto w atTop (𝓝 z) → TendstoUniformly (fun n ↦ (w n : ℝ → E)) (z : ℝ → E) atTop := by
      intro w z hw
      have h : Tendsto (fun n ↦ (w n).toBoundedContinuousFunction) atTop
          (𝓝 z.toBoundedContinuousFunction) := by
        simpa only [Function.comp_def, PeriodicC0Space.toBoundedContinuousFunctionL_apply] using
          (PeriodicC0Space.toBoundedContinuousFunctionL.continuous.tendsto z).comp hw
      simpa only [PeriodicC0Space.coe_toBoundedContinuousFunction] using
        BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp h
    have hf_unif := toUnif (fun n ↦ (u n).toC0) f hf
    have hg_unif := toUnif (fun n ↦ (u n).derivC0) g hg
    refine ⟨⟨f, g, fun t ↦ hasDerivAt_of_tendstoUniformly hg_unif
      (Eventually.of_forall fun n x ↦ (u n).hasDerivAt x) (fun x ↦ hf_unif.tendsto_at x) t⟩,
      tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    simpa [norm_def] using (tendsto_iff_norm_sub_tendsto_zero.mp hf).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hg)

/-- Construct a `PeriodicC1Space` element from a `T`-periodic function with continuous pointwise
derivative `f'` (`0 < T`). -/
def ofHasDerivAtPeriodic (hT : 0 < T) (f f' : ℝ → E) (hf'c : Continuous f')
    (hp : Function.Periodic f T) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) :
    PeriodicC1Space T E :=
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have hp' : Function.Periodic f' T := by
    have heq : f' = deriv f := funext fun t ↦ (hf t).deriv.symm
    rw [heq]
    exact hp.deriv
  ⟨PeriodicC0Space.ofPeriodicContinuous hT f hfc hp,
    PeriodicC0Space.ofPeriodicContinuous hT f' hf'c hp',
    fun t ↦ by
      convert hf t using 1
      · funext s
        exact PeriodicC0Space.ofPeriodicContinuous_apply hT f hfc hp s
      · exact PeriodicC0Space.ofPeriodicContinuous_apply hT f' hf'c hp' t⟩

@[simp, grind =]
theorem ofHasDerivAtPeriodic_apply (hT : 0 < T) (f f' : ℝ → E) (hf'c : Continuous f')
    (hp : Function.Periodic f T) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (t : ℝ) :
    ofHasDerivAtPeriodic hT f f' hf'c hp hf t = f t := by
  exact PeriodicC0Space.ofPeriodicContinuous_apply hT f _ hp t

@[simp]
theorem derivC0_ofHasDerivAtPeriodic (hT : 0 < T) (f f' : ℝ → E) (hf'c : Continuous f')
    (hp : Function.Periodic f T) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (t : ℝ) :
    (ofHasDerivAtPeriodic hT f f' hf'c hp hf).derivC0 t = f' t := by
  exact PeriodicC0Space.ofPeriodicContinuous_apply hT f' hf'c _ t

/-- Construct a `PeriodicC1Space` element from any `ContDiff ℝ 1` `T`-periodic map (`0 < T`). -/
def ofContDiffPeriodic (hT : 0 < T) (f : ℝ → E) (hfc : ContDiff ℝ 1 f)
    (hp : Function.Periodic f T) : PeriodicC1Space T E :=
  ofHasDerivAtPeriodic hT f (deriv f) (hfc.continuous_deriv (le_refl 1)) hp
    fun t ↦ (hfc.differentiable one_ne_zero t).hasDerivAt

@[simp, grind =]
theorem ofContDiffPeriodic_apply (hT : 0 < T) (f : ℝ → E) (hfc : ContDiff ℝ 1 f)
    (hp : Function.Periodic f T) (t : ℝ) :
    ofContDiffPeriodic hT f hfc hp t = f t :=
  ofHasDerivAtPeriodic_apply hT f _ _ hp _ t

end Basic

/-! ### 3. Structural Bounded Linear Operators on `PeriodicC1Space` -/

section Operators

variable {T : ℝ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical inclusion `PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E`. -/
def toC0L : PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E :=
  LinearMap.mkContinuous
    { toFun := toC0, map_add' := toC0_add, map_smul' := fun c u ↦ toC0_smul u c }
    1 fun u ↦ by rw [one_mul, norm_def]; exact le_add_of_nonneg_right (norm_nonneg _)

@[simp]
theorem toC0L_apply (u : PeriodicC1Space T E) : toC0L u = u.toC0 := by rfl

theorem norm_toC0L_le_one : ‖toC0L (T := T) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Differentiation operator `PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E`. -/
def derivC0L : PeriodicC1Space T E →L[ℝ] PeriodicC0Space T E :=
  LinearMap.mkContinuous
    { toFun := derivC0, map_add' := derivC0_add, map_smul' := fun c u ↦ derivC0_smul u c }
    1 fun u ↦ by rw [one_mul, norm_def]; exact le_add_of_nonneg_left (norm_nonneg _)

@[simp]
theorem derivC0L_apply (u : PeriodicC1Space T E) : derivC0L u = u.derivC0 := by rfl

theorem norm_derivC0L_le_one : ‖derivC0L (T := T) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Evaluation at `t : ℝ` as a continuous `ℝ`-linear map `PeriodicC1Space T E →L[ℝ] E`. -/
def evalCLM (t : ℝ) : PeriodicC1Space T E →L[ℝ] E :=
  (PeriodicC0Space.evalCLM t).comp toC0L

@[simp, grind =]
theorem evalCLM_apply (t : ℝ) (u : PeriodicC1Space T E) : evalCLM t u = u t := by
  simp [evalCLM]

@[simp]
theorem evalCLM_add_period (t : ℝ) :
    evalCLM (T := T) (E := E) (t + T) = evalCLM t := by
  ext u
  simp

theorem norm_evalCLM_le_one (t : ℝ) : ‖evalCLM (T := T) (E := E) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, evalCLM_apply]
    exact (u.toC0.norm_apply_le t).trans (by
      rw [norm_def]
      exact le_add_of_nonneg_right (norm_nonneg _))

/-- Constant function as an element of `PeriodicC1Space T E`. -/
def const (a : E) : PeriodicC1Space T E :=
  ⟨PeriodicC0Space.const a, 0, fun t ↦ by
    convert hasDerivAt_const t a using 1 <;> simp [funext_iff]⟩

@[simp, grind =]
theorem const_apply (a : E) (t : ℝ) : const (T := T) a t = a :=
  PeriodicC0Space.const_apply a t

@[simp]
theorem toC0_const (a : E) : (const (T := T) a).toC0 = PeriodicC0Space.const a := by rfl

@[simp]
theorem derivC0_const (a : E) : (const (T := T) a).derivC0 = 0 := by rfl

@[simp]
theorem norm_const (a : E) : ‖const (T := T) a‖ = ‖a‖ := by simp [norm_def]

@[simp] theorem const_zero : const (T := T) (0 : E) = 0 := ext fun _ ↦ by simp

@[simp] theorem const_neg (a : E) : const (T := T) (-a) = -const a := ext fun _ ↦ by simp

@[simp] theorem const_add (a b : E) :
    const (T := T) (a + b) = const a + const b := ext fun _ ↦ by simp

@[simp] theorem const_smul (c : ℝ) (a : E) :
    const (T := T) (c • a) = c • const a := ext fun _ ↦ by simp

/-- Constant-function embedding `E →L[ℝ] PeriodicC1Space T E`. -/
def constL : E →L[ℝ] PeriodicC1Space T E :=
  LinearMap.mkContinuous
    { toFun := const, map_add' := const_add, map_smul' := const_smul }
    1 fun a ↦ by simp

@[simp]
theorem constL_apply (a : E) : constL (T := T) a = const a := by rfl

theorem norm_constL_le_one : ‖constL (T := T) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem isClosed_range_constL : IsClosed (Set.range (constL (T := T) (E := E))) := by
  have h : Set.range (constL (T := T) (E := E)) =
      ⋂ t : ℝ, (evalCLM (T := T) (E := E) t - evalCLM (T := T) (E := E) 0) ⁻¹' {0} := by
    ext u
    simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff, _root_.sub_apply,
      evalCLM_apply, sub_eq_zero]
    exact ⟨fun ⟨a, ha⟩ t ↦ by rw [← ha]; simp, fun hu ↦ ⟨u 0, ext fun t ↦ by simp [hu t]⟩⟩
  rw [h]
  exact isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (ContinuousLinearMap.continuous _)

instance instNontrivial [Nontrivial E] : Nontrivial (PeriodicC1Space T E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨const a, const b, fun h ↦ hab (by simpa using DFunLike.congr_fun h 0)⟩

private def compLeftFun (L : E →L[ℝ] F) (u : PeriodicC1Space T E) : PeriodicC1Space T F :=
  ⟨PeriodicC0Space.compLeftL L u.toC0, PeriodicC0Space.compLeftL L u.derivC0, fun t ↦ by
    convert L.hasFDerivAt.comp_hasDerivAt t (u.hasDerivAt t) using 1
    · exact funext fun s ↦ PeriodicC0Space.compLeftL_apply L u.toC0 s
    · exact PeriodicC0Space.compLeftL_apply L u.derivC0 t⟩

private theorem compLeftFun_apply (L : E →L[ℝ] F) (u : PeriodicC1Space T E) (t : ℝ) :
    compLeftFun L u t = L (u t) :=
  PeriodicC0Space.compLeftL_apply L u.toC0 t

/-- Postcomposition with a continuous `ℝ`-linear map `L : E →L[ℝ] F` on `C_T^1`. -/
def compLeftL (L : E →L[ℝ] F) : PeriodicC1Space T E →L[ℝ] PeriodicC1Space T F :=
  LinearMap.mkContinuous
    { toFun := compLeftFun L
      map_add' := fun u v ↦ ext fun t ↦ by simp [compLeftFun_apply]
      map_smul' := fun c u ↦ ext fun t ↦ by simp [compLeftFun_apply] }
    ‖L‖ fun u ↦ by
      have hL := fun w : PeriodicC0Space T E ↦
        ((PeriodicC0Space.compLeftL L).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (PeriodicC0Space.norm_compLeftL_le L) (norm_nonneg _))
      change ‖PeriodicC0Space.compLeftL L u.toC0‖ +
        ‖PeriodicC0Space.compLeftL L u.derivC0‖ ≤ ‖L‖ * ‖u‖
      rw [norm_def u, mul_add]
      exact add_le_add (hL u.toC0) (hL u.derivC0)

@[simp, grind =]
theorem compLeftL_apply (L : E →L[ℝ] F) (u : PeriodicC1Space T E) (t : ℝ) :
    compLeftL L u t = L (u t) :=
  compLeftFun_apply L u t

@[simp]
theorem toC0_compLeftL (L : E →L[ℝ] F) (u : PeriodicC1Space T E) :
    (compLeftL L u).toC0 = PeriodicC0Space.compLeftL L u.toC0 := by rfl

@[simp]
theorem derivC0_compLeftL (L : E →L[ℝ] F) (u : PeriodicC1Space T E) :
    (compLeftL L u).derivC0 = PeriodicC0Space.compLeftL L u.derivC0 := by rfl

theorem norm_compLeftL_le (L : E →L[ℝ] F) : ‖compLeftL (T := T) L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

private def phaseShiftFun (θ : ℝ) (u : PeriodicC1Space T E) : PeriodicC1Space T E :=
  ⟨PeriodicC0Space.phaseShiftL θ u.toC0, PeriodicC0Space.phaseShiftL θ u.derivC0, fun t ↦ by
    have h := (u.hasDerivAt (t - θ)).scomp t ((hasDerivAt_id t).sub_const θ)
    rw [one_smul] at h
    convert h using 1
    · exact funext fun s ↦ PeriodicC0Space.phaseShiftL_apply θ u.toC0 s
    · exact PeriodicC0Space.phaseShiftL_apply θ u.derivC0 t⟩

private theorem phaseShiftFun_apply (θ : ℝ) (u : PeriodicC1Space T E) (t : ℝ) :
    phaseShiftFun θ u t = u (t - θ) :=
  PeriodicC0Space.phaseShiftL_apply θ u.toC0 t

/-- Isometric translation operator `(phaseShiftL θ u) t = u (t - θ)` on `PeriodicC1Space T E`. -/
def phaseShiftL (θ : ℝ) : PeriodicC1Space T E →L[ℝ] PeriodicC1Space T E :=
  LinearMap.mkContinuous
    { toFun := phaseShiftFun θ
      map_add' := fun u v ↦ ext fun t ↦ by simp [phaseShiftFun_apply]
      map_smul' := fun c u ↦ ext fun t ↦ by simp [phaseShiftFun_apply] }
    1 fun u ↦ by
      change ‖PeriodicC0Space.phaseShiftL θ u.toC0‖ +
        ‖PeriodicC0Space.phaseShiftL θ u.derivC0‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_def u, PeriodicC0Space.norm_phaseShiftL, PeriodicC0Space.norm_phaseShiftL]

@[simp, grind =]
theorem phaseShiftL_apply (θ : ℝ) (u : PeriodicC1Space T E) (t : ℝ) :
    phaseShiftL θ u t = u (t - θ) :=
  phaseShiftFun_apply θ u t

@[simp]
theorem toC0_phaseShiftL (θ : ℝ) (u : PeriodicC1Space T E) :
    (phaseShiftL θ u).toC0 = PeriodicC0Space.phaseShiftL θ u.toC0 := by rfl

@[simp]
theorem derivC0_phaseShiftL (θ : ℝ) (u : PeriodicC1Space T E) :
    (phaseShiftL θ u).derivC0 = PeriodicC0Space.phaseShiftL θ u.derivC0 := by rfl

@[simp]
theorem norm_phaseShiftL (θ : ℝ) (u : PeriodicC1Space T E) : ‖phaseShiftL θ u‖ = ‖u‖ := by
  rw [norm_def, toC0_phaseShiftL, derivC0_phaseShiftL, PeriodicC0Space.norm_phaseShiftL,
    PeriodicC0Space.norm_phaseShiftL, ← norm_def]

@[simp]
theorem phaseShiftL_phaseShiftL (θ₁ θ₂ : ℝ) (u : PeriodicC1Space T E) :
    phaseShiftL θ₁ (phaseShiftL θ₂ u) = phaseShiftL (θ₁ + θ₂) u := by
  ext t
  simp [sub_sub]

@[simp]
theorem phaseShiftL_zero :
    phaseShiftL (T := T) (E := E) 0 = ContinuousLinearMap.id ℝ _ := by
  ext u t
  simp

@[simp]
theorem phaseShiftL_period :
    phaseShiftL (T := T) (E := E) T = ContinuousLinearMap.id ℝ _ := by
  ext u t
  simp

private def reflectFun (u : PeriodicC1Space T E) : PeriodicC1Space T E :=
  ⟨PeriodicC0Space.reflectL u.toC0, -PeriodicC0Space.reflectL u.derivC0, fun t ↦ by
    have h := (u.hasDerivAt (-t)).scomp t (hasDerivAt_neg t)
    rw [neg_one_smul] at h
    convert h using 1
    · exact funext fun s ↦ PeriodicC0Space.reflectL_apply u.toC0 s
    · change -(PeriodicC0Space.reflectL u.derivC0 t) = _
      rw [PeriodicC0Space.reflectL_apply]⟩

private theorem reflectFun_apply (u : PeriodicC1Space T E) (t : ℝ) :
    reflectFun u t = u (-t) :=
  PeriodicC0Space.reflectL_apply u.toC0 t

/-- Isometric reflection operator `(reflectL u) t = u (-t)` on `PeriodicC1Space T E`. -/
def reflectL : PeriodicC1Space T E →L[ℝ] PeriodicC1Space T E :=
  LinearMap.mkContinuous
    { toFun := reflectFun
      map_add' := fun u v ↦ ext fun t ↦ by simp [reflectFun_apply]
      map_smul' := fun c u ↦ ext fun t ↦ by simp [reflectFun_apply] }
    1 fun u ↦ by
      change ‖PeriodicC0Space.reflectL u.toC0‖ +
        ‖-PeriodicC0Space.reflectL u.derivC0‖ ≤ 1 * ‖u‖
      rw [one_mul, norm_neg, PeriodicC0Space.norm_reflectL, PeriodicC0Space.norm_reflectL,
        ← norm_def]

@[simp, grind =]
theorem reflectL_apply (u : PeriodicC1Space T E) (t : ℝ) : reflectL u t = u (-t) :=
  reflectFun_apply u t

@[simp]
theorem toC0_reflectL (u : PeriodicC1Space T E) :
    (reflectL u).toC0 = PeriodicC0Space.reflectL u.toC0 := by rfl

@[simp]
theorem derivC0_reflectL (u : PeriodicC1Space T E) :
    (reflectL u).derivC0 = -PeriodicC0Space.reflectL u.derivC0 := by rfl

@[simp]
theorem reflectL_reflectL (u : PeriodicC1Space T E) : reflectL (reflectL u) = u := by
  ext t
  simp

@[simp]
theorem norm_reflectL (u : PeriodicC1Space T E) : ‖reflectL u‖ = ‖u‖ := by
  rw [norm_def, toC0_reflectL, derivC0_reflectL, norm_neg, PeriodicC0Space.norm_reflectL,
    PeriodicC0Space.norm_reflectL, ← norm_def]

end Operators

/-! ### 4. Rescaled `C^1` Trigonometric Modes and Half-Period Splitting -/

section ModesAndHalfPeriod

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def mkRealModeC1L (F G : E →L[ℝ] PeriodicC0Space T E) (c : ℝ)
    (hderiv : ∀ a t, HasDerivAt (F a : ℝ → E) ((c • G a) t) t) :
    E →L[ℝ] PeriodicC1Space T E :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨F a, c • G a, hderiv a⟩
      map_add' := fun a b ↦ ext fun t ↦ by change F (a + b) t = F a t + F b t; simp
      map_smul' := fun r a ↦ ext fun t ↦ by change F (r • a) t = r • F a t; simp }
    (‖F‖ + |c| * ‖G‖) fun a ↦ by
      change ‖F a‖ + ‖c • G a‖ ≤ (‖F‖ + |c| * ‖G‖) * ‖a‖
      rw [add_mul, mul_assoc, norm_smul, Real.norm_eq_abs]
      exact add_le_add (F.le_opNorm a) (mul_le_mul_of_nonneg_left (G.le_opNorm a) (abs_nonneg c))

/-- Rescaled cosine mode operator `a ↦ (t ↦ cos (n * (2π / T) * t) • a)` into `C_T^1(ℝ, E)`. -/
def cosModeC1L (hT : 0 < T) (n : ℕ) : E →L[ℝ] PeriodicC1Space T E :=
  mkRealModeC1L (PeriodicC0Space.cosModeL hT n) (PeriodicC0Space.sinModeL hT n)
    (-((n : ℝ) * (2 * Real.pi / T))) fun a t ↦ by
      convert ((Real.hasDerivAt_cos ((n : ℝ) * (2 * Real.pi / T) * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ((n : ℝ) * (2 * Real.pi / T)))).smul_const a
        using 1
      · funext s
        simp
      · simp [mul_comm, smul_smul]

/-- Rescaled sine mode operator `a ↦ (t ↦ sin (n * (2π / T) * t) • a)` into `C_T^1(ℝ, E)`. -/
def sinModeC1L (hT : 0 < T) (n : ℕ) : E →L[ℝ] PeriodicC1Space T E :=
  mkRealModeC1L (PeriodicC0Space.sinModeL hT n) (PeriodicC0Space.cosModeL hT n)
    ((n : ℝ) * (2 * Real.pi / T)) fun a t ↦ by
      convert ((Real.hasDerivAt_sin ((n : ℝ) * (2 * Real.pi / T) * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul ((n : ℝ) * (2 * Real.pi / T)))).smul_const a
        using 1
      · funext s
        simp
      · simp [mul_comm, smul_smul]

@[simp, grind =]
theorem cosModeC1L_apply (hT : 0 < T) (n : ℕ) (a : E) (t : ℝ) :
    cosModeC1L hT n a t = Real.cos ((n : ℝ) * (2 * Real.pi / T) * t) • a := by
  change PeriodicC0Space.cosModeL hT n a t = _
  simp

@[simp, grind =]
theorem sinModeC1L_apply (hT : 0 < T) (n : ℕ) (a : E) (t : ℝ) :
    sinModeC1L hT n a t = Real.sin ((n : ℝ) * (2 * Real.pi / T) * t) • a := by
  change PeriodicC0Space.sinModeL hT n a t = _
  simp

@[simp]
theorem toC0_cosModeC1L (hT : 0 < T) (n : ℕ) (a : E) :
    (cosModeC1L hT n a).toC0 = PeriodicC0Space.cosModeL hT n a := by rfl

@[simp]
theorem toC0_sinModeC1L (hT : 0 < T) (n : ℕ) (a : E) :
    (sinModeC1L hT n a).toC0 = PeriodicC0Space.sinModeL hT n a := by rfl

@[simp]
theorem derivC0_cosModeC1L (hT : 0 < T) (n : ℕ) (a : E) :
    (cosModeC1L hT n a).derivC0 =
      -((n : ℝ) * (2 * Real.pi / T)) • PeriodicC0Space.sinModeL hT n a := by
  change (-((n : ℝ) * (2 * Real.pi / T))) • PeriodicC0Space.sinModeL hT n a = _
  rw [neg_smul]

@[simp]
theorem derivC0_sinModeC1L (hT : 0 < T) (n : ℕ) (a : E) :
    (sinModeC1L hT n a).derivC0 =
      ((n : ℝ) * (2 * Real.pi / T)) • PeriodicC0Space.cosModeL hT n a := by rfl

/-- Half-period translation `S = phaseShiftL (T / 2)` satisfies `S ∘ S = id` on `C_T^1(ℝ, E)`. -/
@[simp]
theorem phaseShiftL_half_comp_self :
    (phaseShiftL (T := T) (E := E) (T / 2)).comp (phaseShiftL (T / 2)) =
      ContinuousLinearMap.id ℝ _ := by
  ext u t
  simp [add_halves]

/-- Continuous projection `(1 / 2) • (id + τ_{T/2})` onto the `T/2`-periodic subspace of
`C_T^1(ℝ, E)`. -/
def halfPeriodPosProj : PeriodicC1Space T E →L[ℝ] PeriodicC1Space T E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + phaseShiftL (T / 2))

/-- Continuous projection `(1 / 2) • (id - τ_{T/2})` onto the `T/2`-antiperiodic subspace of
`C_T^1(ℝ, E)`. -/
def halfPeriodNegProj : PeriodicC1Space T E →L[ℝ] PeriodicC1Space T E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ - phaseShiftL (T / 2))

@[simp, grind =]
theorem halfPeriodPosProj_apply (u : PeriodicC1Space T E) (t : ℝ) :
    halfPeriodPosProj u t = (1 / 2 : ℝ) • (u t + u (t - T / 2)) := by
  simp [halfPeriodPosProj]

@[simp, grind =]
theorem halfPeriodNegProj_apply (u : PeriodicC1Space T E) (t : ℝ) :
    halfPeriodNegProj u t = (1 / 2 : ℝ) • (u t - u (t - T / 2)) := by
  simp [halfPeriodNegProj]

@[simp]
theorem halfPeriodPosProj_add_halfPeriodNegProj :
    halfPeriodPosProj (T := T) (E := E) + halfPeriodNegProj = ContinuousLinearMap.id ℝ _ := by
  ext u t
  simp only [_root_.add_apply, halfPeriodPosProj_apply, halfPeriodNegProj_apply,
    ContinuousLinearMap.id_apply, add_apply]
  module

@[simp]
theorem halfPeriodPosProj_comp_halfPeriodPosProj :
    (halfPeriodPosProj (T := T) (E := E)).comp halfPeriodPosProj = halfPeriodPosProj := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, halfPeriodPosProj_apply, sub_sub, add_halves,
    apply_sub_period]
  module

@[simp]
theorem halfPeriodNegProj_comp_halfPeriodNegProj :
    (halfPeriodNegProj (T := T) (E := E)).comp halfPeriodNegProj = halfPeriodNegProj := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, halfPeriodNegProj_apply, sub_sub, add_halves,
    apply_sub_period]
  module

@[simp]
theorem halfPeriodPosProj_comp_halfPeriodNegProj :
    (halfPeriodPosProj (T := T) (E := E)).comp halfPeriodNegProj = 0 := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, halfPeriodPosProj_apply, halfPeriodNegProj_apply,
    sub_sub, add_halves, apply_sub_period, _root_.zero_apply, zero_apply]
  module

@[simp]
theorem halfPeriodNegProj_comp_halfPeriodPosProj :
    (halfPeriodNegProj (T := T) (E := E)).comp halfPeriodPosProj = 0 := by
  ext u t
  simp only [ContinuousLinearMap.comp_apply, halfPeriodPosProj_apply, halfPeriodNegProj_apply,
    sub_sub, add_halves, apply_sub_period, _root_.zero_apply, zero_apply]
  module

variable (T E) in
/-- Closed `ℝ`-submodule of `T/2`-periodic functions inside `PeriodicC1Space T E`. -/
def halfPeriodPosSubmodule : Submodule ℝ (PeriodicC1Space T E) where
  carrier := {u | ∀ t : ℝ, u (t - T / 2) = u t}
  zero_mem' _ := rfl
  add_mem' hu hv t := by simp [hu t, hv t]
  smul_mem' c u hu t := by simp [hu t]

variable (T E) in
/-- Closed `ℝ`-submodule of `T/2`-antiperiodic functions inside `PeriodicC1Space T E`. -/
def halfPeriodNegSubmodule : Submodule ℝ (PeriodicC1Space T E) where
  carrier := {u | ∀ t : ℝ, u (t - T / 2) = -u t}
  zero_mem' _ := by simp
  add_mem' hu hv t := by simp [hu t, hv t]; abel
  smul_mem' c u hu t := by simp [hu t]

@[grind =]
theorem mem_halfPeriodPosSubmodule_iff {u : PeriodicC1Space T E} :
    u ∈ halfPeriodPosSubmodule T E ↔ ∀ t : ℝ, u (t - T / 2) = u t :=
  Iff.rfl

@[grind =]
theorem mem_halfPeriodNegSubmodule_iff {u : PeriodicC1Space T E} :
    u ∈ halfPeriodNegSubmodule T E ↔ ∀ t : ℝ, u (t - T / 2) = -u t :=
  Iff.rfl

theorem isClosed_halfPeriodPosSubmodule :
    IsClosed (halfPeriodPosSubmodule T E : Set (PeriodicC1Space T E)) := by
  let F : PeriodicC1Space T E →L[ℝ] PeriodicC1Space T E :=
    phaseShiftL (T / 2) - ContinuousLinearMap.id ℝ _
  have h : (halfPeriodPosSubmodule T E : Set (PeriodicC1Space T E)) = F ⁻¹' {0} := by
    ext u
    simp [mem_halfPeriodPosSubmodule_iff, F, sub_eq_zero, PeriodicC1Space.ext_iff]
  rw [h]
  exact isClosed_singleton.preimage F.continuous

theorem isClosed_halfPeriodNegSubmodule :
    IsClosed (halfPeriodNegSubmodule T E : Set (PeriodicC1Space T E)) := by
  let F : PeriodicC1Space T E →L[ℝ] PeriodicC1Space T E :=
    phaseShiftL (T / 2) + ContinuousLinearMap.id ℝ _
  have h : (halfPeriodNegSubmodule T E : Set (PeriodicC1Space T E)) = F ⁻¹' {0} := by
    ext u
    simp [mem_halfPeriodNegSubmodule_iff, F, add_eq_zero_iff_eq_neg, PeriodicC1Space.ext_iff]
  rw [h]
  exact isClosed_singleton.preimage F.continuous

instance instCompleteSpace_halfPeriodPosSubmodule [CompleteSpace E] :
    CompleteSpace (halfPeriodPosSubmodule T E) :=
  (isClosed_halfPeriodPosSubmodule (T := T) (E := E)).completeSpace_coe

instance instCompleteSpace_halfPeriodNegSubmodule [CompleteSpace E] :
    CompleteSpace (halfPeriodNegSubmodule T E) :=
  (isClosed_halfPeriodNegSubmodule (T := T) (E := E)).completeSpace_coe

theorem halfPeriodPosProj_mem (u : PeriodicC1Space T E) :
    halfPeriodPosProj u ∈ halfPeriodPosSubmodule T E := fun t ↦ by
  simp only [halfPeriodPosProj_apply, sub_sub, add_halves, apply_sub_period]
  rw [add_comm]

theorem halfPeriodNegProj_mem (u : PeriodicC1Space T E) :
    halfPeriodNegProj u ∈ halfPeriodNegSubmodule T E := fun t ↦ by
  simp only [halfPeriodNegProj_apply, sub_sub, add_halves, apply_sub_period]
  module

end ModesAndHalfPeriod

end PeriodicC1Space

/-! ### 5. Zero-Mean Periodic Antiderivatives -/

section ZeroMeanAntideriv

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def zeroMeanPart (hT : 0 < T) (u : PeriodicC0Space T E) : PeriodicC0Space T E :=
  u - PeriodicC0Space.const (PeriodicC0Space.periodMeanL hT u)

omit [CompleteSpace E] in
private theorem zeroMeanPart_apply (hT : 0 < T) (u : PeriodicC0Space T E) (t : ℝ) :
    zeroMeanPart hT u t = u t - PeriodicC0Space.periodMeanL hT u := by
  simp [zeroMeanPart]

omit [CompleteSpace E] in
private theorem norm_zeroMeanPart_le (hT : 0 < T) (u : PeriodicC0Space T E) :
    ‖zeroMeanPart hT u‖ ≤ 2 * ‖u‖ := by
  have hm : ‖PeriodicC0Space.const (T := T) (PeriodicC0Space.periodMeanL hT u)‖ ≤ ‖u‖ := by
    rw [PeriodicC0Space.norm_const]
    exact ((PeriodicC0Space.periodMeanL hT).le_opNorm u).trans
      (mul_le_of_le_one_left (norm_nonneg u) (PeriodicC0Space.norm_periodMeanL_le_one hT))
  calc ‖zeroMeanPart hT u‖ ≤ ‖u‖ +
      ‖PeriodicC0Space.const (T := T) (PeriodicC0Space.periodMeanL hT u)‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + ‖u‖ := add_le_add_right hm _
    _ = 2 * ‖u‖ := (two_mul _).symm

private theorem periodIntegral_zeroMeanPart (hT : 0 < T) (u : PeriodicC0Space T E) :
    ∫ s in (0 : ℝ)..T, (zeroMeanPart hT u s) = 0 := by
  have hint1 : IntervalIntegrable (u : ℝ → E) volume 0 T := u.continuous.intervalIntegrable 0 T
  have hint2 : IntervalIntegrable
      (fun _ : ℝ ↦ PeriodicC0Space.periodMeanL hT u) volume 0 T := intervalIntegrable_const
  simp_rw [zeroMeanPart_apply]
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const, sub_zero,
    PeriodicC0Space.periodMeanL_def, smul_smul, mul_inv_cancel₀ hT.ne', one_smul, sub_self]

private def primitiveRawFun (hT : 0 < T) (u : PeriodicC0Space T E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, zeroMeanPart hT u s

omit [CompleteSpace E] in
private theorem continuous_primitiveRawFun (hT : 0 < T) (u : PeriodicC0Space T E) :
    Continuous (primitiveRawFun hT u) :=
  intervalIntegral.continuous_primitive
    (fun a b ↦ (zeroMeanPart hT u).continuous.intervalIntegrable a b) 0

private theorem periodic_primitiveRawFun (hT : 0 < T) (u : PeriodicC0Space T E) :
    Function.Periodic (primitiveRawFun hT u) T := fun t ↦ by
  dsimp only [primitiveRawFun]
  have hint : ∀ a b : ℝ, IntervalIntegrable (zeroMeanPart hT u : ℝ → E) volume a b :=
    fun a b ↦ (zeroMeanPart hT u).continuous.intervalIntegrable a b
  have hsplit : ∫ s in (0 : ℝ)..(t + T), zeroMeanPart hT u s =
      (∫ s in (0 : ℝ)..t, zeroMeanPart hT u s) +
        ∫ s in t..(t + T), zeroMeanPart hT u s :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t (t + T))).symm
  have hper := (zeroMeanPart hT u).periodic.intervalIntegral_add_eq t 0
  rw [zero_add] at hper
  rw [hsplit, hper, periodIntegral_zeroMeanPart hT u, add_zero]

private def primitiveRawC0 (hT : 0 < T) (u : PeriodicC0Space T E) : PeriodicC0Space T E :=
  PeriodicC0Space.ofPeriodicContinuous hT (primitiveRawFun hT u)
    (continuous_primitiveRawFun hT u) (periodic_primitiveRawFun hT u)

private theorem primitiveRawC0_apply (hT : 0 < T) (u : PeriodicC0Space T E) (t : ℝ) :
    primitiveRawC0 hT u t = primitiveRawFun hT u t :=
  PeriodicC0Space.ofPeriodicContinuous_apply hT _ _ _ t

private theorem norm_primitiveRawC0_le (hT : 0 < T) (u : PeriodicC0Space T E) :
    ‖primitiveRawC0 hT u‖ ≤ 2 * T * ‖u‖ := by
  refine PeriodicC0Space.norm_le_of_Icc_apply_le hT (by positivity) fun t ht ↦ ?_
  rw [primitiveRawC0_apply, primitiveRawFun]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := (zeroMeanPart hT u : ℝ → E)) (C := ‖zeroMeanPart hT u‖) fun s _ ↦
      (zeroMeanPart hT u).norm_apply_le s
  rw [sub_zero, abs_of_nonneg ht.1] at hint
  calc ‖∫ s in (0 : ℝ)..t, zeroMeanPart hT u s‖
      ≤ ‖zeroMeanPart hT u‖ * t := hint
    _ ≤ (2 * ‖u‖) * T := mul_le_mul (norm_zeroMeanPart_le hT u) ht.2 ht.1 (by positivity)
    _ = 2 * T * ‖u‖ := by ring

private def zeroMeanAntiderivFun (hT : 0 < T) (u : PeriodicC0Space T E) : PeriodicC1Space T E :=
  ⟨primitiveRawC0 hT u -
      PeriodicC0Space.const (PeriodicC0Space.periodMeanL hT (primitiveRawC0 hT u)),
    zeroMeanPart hT u,
    fun t ↦ by
      have hprim : HasDerivAt (primitiveRawFun hT u) (zeroMeanPart hT u t) t :=
        intervalIntegral.integral_hasDerivAt_right
          ((zeroMeanPart hT u).continuous.intervalIntegrable 0 t)
          ((zeroMeanPart hT u).continuous.stronglyMeasurableAtFilter _ _)
          (zeroMeanPart hT u).continuous.continuousAt
      convert (hprim.sub_const (PeriodicC0Space.periodMeanL hT (primitiveRawC0 hT u))) using 1
      funext s
      exact (PeriodicC0Space.sub_apply (primitiveRawC0 hT u) _ s).trans
        (by rw [primitiveRawC0_apply, PeriodicC0Space.const_apply])⟩

private theorem zeroMeanAntiderivFun_apply (hT : 0 < T) (u : PeriodicC0Space T E) (t : ℝ) :
    zeroMeanAntiderivFun hT u t =
      primitiveRawFun hT u t - PeriodicC0Space.periodMeanL hT (primitiveRawC0 hT u) :=
  (PeriodicC0Space.sub_apply (primitiveRawC0 hT u) _ t).trans
    (by rw [primitiveRawC0_apply, PeriodicC0Space.const_apply])

private theorem norm_zeroMeanAntiderivFun_le (hT : 0 < T) (u : PeriodicC0Space T E) :
    ‖zeroMeanAntiderivFun hT u‖ ≤ (4 * T + 2) * ‖u‖ := by
  have hm : ‖PeriodicC0Space.const (T := T)
      (PeriodicC0Space.periodMeanL hT (primitiveRawC0 hT u))‖ ≤ 2 * T * ‖u‖ := by
    rw [PeriodicC0Space.norm_const]
    exact (((PeriodicC0Space.periodMeanL hT).le_opNorm (primitiveRawC0 hT u)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (PeriodicC0Space.norm_periodMeanL_le_one hT))).trans
      (norm_primitiveRawC0_le hT u)
  rw [PeriodicC1Space.norm_def]
  change ‖primitiveRawC0 hT u -
      PeriodicC0Space.const (PeriodicC0Space.periodMeanL hT (primitiveRawC0 hT u))‖ +
      ‖zeroMeanPart hT u‖ ≤ (4 * T + 2) * ‖u‖
  have h1 : ‖primitiveRawC0 hT u -
      PeriodicC0Space.const (PeriodicC0Space.periodMeanL hT (primitiveRawC0 hT u))‖ ≤
      4 * T * ‖u‖ :=
    (norm_sub_le _ _).trans (by linarith [norm_primitiveRawC0_le hT u, hm])
  linarith [norm_zeroMeanPart_le hT u]

/-- Zero-mean periodic antiderivative continuous linear operator
`PeriodicC0Space T E →L[ℝ] PeriodicC1Space T E` (`0 < T`, `[CompleteSpace E]`). -/
def PeriodicC0Space.zeroMeanAntiderivL (hT : 0 < T) :
    PeriodicC0Space T E →L[ℝ] PeriodicC1Space T E :=
  LinearMap.mkContinuous
    { toFun := zeroMeanAntiderivFun hT
      map_add' := fun u v ↦ PeriodicC1Space.ext fun t ↦ by
        have hint : ∀ (w : PeriodicC0Space T E) (r : ℝ),
            IntervalIntegrable (fun s ↦ zeroMeanPart hT w s) volume 0 r :=
          fun w r ↦ (zeroMeanPart hT w).continuous.intervalIntegrable 0 r
        have hzero_add (s : ℝ) :
            zeroMeanPart hT (u + v) s = zeroMeanPart hT u s + zeroMeanPart hT v s := by
          simp only [zeroMeanPart_apply, PeriodicC0Space.add_apply, map_add]
          abel
        have hprim_add (r : ℝ) :
            primitiveRawFun hT (u + v) r = primitiveRawFun hT u r + primitiveRawFun hT v r := by
          simp only [primitiveRawFun]
          simp_rw [hzero_add]
          exact intervalIntegral.integral_add (hint u r) (hint v r)
        have hpc0 : primitiveRawC0 hT (u + v) = primitiveRawC0 hT u + primitiveRawC0 hT v :=
          PeriodicC0Space.ext fun r ↦ by
            rw [PeriodicC0Space.add_apply, primitiveRawC0_apply, primitiveRawC0_apply,
              primitiveRawC0_apply]
            exact hprim_add r
        change zeroMeanAntiderivFun hT (u + v) t =
          zeroMeanAntiderivFun hT u t + zeroMeanAntiderivFun hT v t
        rw [zeroMeanAntiderivFun_apply, zeroMeanAntiderivFun_apply, zeroMeanAntiderivFun_apply,
          hprim_add, hpc0, map_add]
        abel
      map_smul' := fun c u ↦ PeriodicC1Space.ext fun t ↦ by
        have hzero_smul (s : ℝ) : zeroMeanPart hT (c • u) s = c • zeroMeanPart hT u s := by
          simp only [zeroMeanPart_apply, PeriodicC0Space.smul_apply, map_smul, smul_sub]
        have hprim_smul (r : ℝ) :
            primitiveRawFun hT (c • u) r = c • primitiveRawFun hT u r := by
          simp only [primitiveRawFun]
          simp_rw [hzero_smul]
          exact intervalIntegral.integral_smul c _
        have hpc0 : primitiveRawC0 hT (c • u) = c • primitiveRawC0 hT u :=
          PeriodicC0Space.ext fun r ↦ by
            rw [PeriodicC0Space.smul_apply, primitiveRawC0_apply, primitiveRawC0_apply]
            exact hprim_smul r
        change zeroMeanAntiderivFun hT (c • u) t = c • zeroMeanAntiderivFun hT u t
        rw [zeroMeanAntiderivFun_apply, zeroMeanAntiderivFun_apply, hprim_smul, hpc0, map_smul,
          smul_sub] }
    (4 * T + 2) (norm_zeroMeanAntiderivFun_le hT)

@[simp]
theorem PeriodicC0Space.periodMeanL_zeroMeanAntiderivL (hT : 0 < T)
    (u : PeriodicC0Space T E) :
    PeriodicC0Space.periodMeanL hT (PeriodicC0Space.zeroMeanAntiderivL hT u).toC0 = 0 := by
  change PeriodicC0Space.periodMeanL hT (primitiveRawC0 hT u -
    PeriodicC0Space.const (PeriodicC0Space.periodMeanL hT (primitiveRawC0 hT u))) = 0
  rw [map_sub, PeriodicC0Space.periodMeanL_const, sub_self]

@[simp]
theorem PeriodicC1Space.derivC0_zeroMeanAntiderivL (hT : 0 < T) (u : PeriodicC0Space T E) :
    (PeriodicC0Space.zeroMeanAntiderivL hT u).derivC0 =
      u - PeriodicC0Space.const (PeriodicC0Space.periodMeanL hT u) := by
  apply PeriodicC0Space.ext
  intro t
  change zeroMeanPart hT u t = _
  rw [zeroMeanPart_apply, PeriodicC0Space.sub_apply, PeriodicC0Space.const_apply]

theorem PeriodicC1Space.derivC0L_zeroMeanAntiderivL_of_periodMeanL_eq_zero (hT : 0 < T)
    {u : PeriodicC0Space T E} (hu : PeriodicC0Space.periodMeanL hT u = 0) :
    derivC0L (PeriodicC0Space.zeroMeanAntiderivL hT u) = u := by
  rw [derivC0L_apply, derivC0_zeroMeanAntiderivL, hu, PeriodicC0Space.const_zero, sub_zero]

/-- Every derivative `v.derivC0` of `v : PeriodicC1Space T E` has period mean `0`. -/
@[simp]
theorem PeriodicC1Space.periodMeanL_derivC0 (hT : 0 < T) (v : PeriodicC1Space T E) :
    PeriodicC0Space.periodMeanL hT v.derivC0 = 0 := by
  rw [PeriodicC0Space.periodMeanL_def]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ v.hasDerivAt t) (v.derivC0.continuous.intervalIntegrable 0 T)
  have hper : v T = v 0 := by simpa using v.apply_add_period 0
  rw [hftc, hper, sub_self, smul_zero]

omit [CompleteSpace E] in
/-- A `T`-periodic `C¹` function with vanishing derivative is constant. -/
theorem PeriodicC1Space.eq_const_of_derivC0_eq_zero {v : PeriodicC1Space T E}
    (hv : v.derivC0 = 0) : v = const (v 0) := by
  ext t
  have hzero : ∀ s : ℝ, deriv (v : ℝ → E) s = 0 := fun s ↦ by
    rw [v.deriv_eq, hv, PeriodicC0Space.zero_apply]
  rw [const_apply]
  exact is_const_of_deriv_eq_zero v.differentiable hzero t 0

/-- Uniqueness of the zero-mean periodic primitive: if `v ∈ C_T^1` has `v' = u` and
`μ_T(v) = 0`, then `v = zeroMeanAntiderivL hT u`. -/
theorem PeriodicC1Space.eq_zeroMeanAntiderivL_of_derivC0L_eq (hT : 0 < T)
    {v : PeriodicC1Space T E} {u : PeriodicC0Space T E} (hv : v.derivC0 = u)
    (hm : PeriodicC0Space.periodMeanL hT v.toC0 = 0) :
    v = PeriodicC0Space.zeroMeanAntiderivL hT u := by
  have hu : PeriodicC0Space.periodMeanL hT u = 0 := by
    rw [← hv]
    exact periodMeanL_derivC0 hT v
  set w := v - PeriodicC0Space.zeroMeanAntiderivL hT u
  have hw_deriv : w.derivC0 = 0 := by
    rw [PeriodicC1Space.derivC0_sub,
      show (PeriodicC0Space.zeroMeanAntiderivL hT u).derivC0 =
        PeriodicC1Space.derivC0L (PeriodicC0Space.zeroMeanAntiderivL hT u) from rfl,
      PeriodicC1Space.derivC0L_zeroMeanAntiderivL_of_periodMeanL_eq_zero hT hu, hv, sub_self]
  have hw_const := eq_const_of_derivC0_eq_zero hw_deriv
  have hw_mean : PeriodicC0Space.periodMeanL hT w.toC0 = 0 := by
    rw [show w.toC0 = v.toC0 - (PeriodicC0Space.zeroMeanAntiderivL hT u).toC0 from rfl,
      map_sub, hm, PeriodicC0Space.periodMeanL_zeroMeanAntiderivL, sub_zero]
  rw [hw_const, toC0_const, PeriodicC0Space.periodMeanL_const] at hw_mean
  have hw0 : w = 0 := by rw [hw_const, hw_mean, const_zero]
  exact sub_eq_zero.mp hw0

end ZeroMeanAntideriv

end PaperLib.PeriodicContDiff
