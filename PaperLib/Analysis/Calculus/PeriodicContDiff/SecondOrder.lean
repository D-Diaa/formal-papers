module

public import PaperLib.Analysis.Calculus.PeriodicContDiff.FirstOrder

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Second-Order Periodic $C^2$ Space, Modes, Antiderivatives, and Half-Period Symmetry

Constructs the Banach space `C_T^2(ℝ, E)` (`PaperLib.PeriodicContDiff.PeriodicC2Space T E`) of
`T`-periodic twice continuously differentiable maps `ℝ → E` recursively atop `PeriodicC1Space T E`,
endowed with the exact `ℓ¹`-sum norm `‖u‖ = ‖u.toC1‖ + ‖u.secondDerivC0‖` (expanding to
`‖u.toC0‖ + ‖u.derivC0‖ + ‖u.secondDerivC0‖`), together with structural continuous linear operators,
rescaled `C^2` trigonometric modes, half-period symmetry projections and closed invariant
submodules, and the lifted zero-mean periodic antiderivative operator
`PeriodicC1Space.zeroMeanAntiderivC2L`.

## Main declarations

* `PaperLib.PeriodicContDiff.PeriodicC2Space`: Banach space `C_T^2(ℝ, E)` with exact sum norm,
  `PeriodicC2Space.ofHasDerivAtPeriodic`, and `PeriodicC2Space.ofContDiffPeriodic`.
* `PeriodicC2Space.toC1L`, `PeriodicC2Space.toC0L`, `PeriodicC2Space.derivC1L`,
  `PeriodicC2Space.derivC0L`, `PeriodicC2Space.secondDerivC0L`, `PeriodicC2Space.evalCLM`,
  `PeriodicC2Space.constL`, `PeriodicC2Space.compLeftL`, `PeriodicC2Space.phaseShiftL`,
  `PeriodicC2Space.reflectL`: structural continuous linear operators on `C_T^2(ℝ, E)`.
* `PeriodicC2Space.cosModeC2L`, `PeriodicC2Space.sinModeC2L`: rescaled `T`-periodic
  trigonometric modes into `C_T^2(ℝ, E)`.
* `PeriodicC2Space.halfPeriodPosProj`, `PeriodicC2Space.halfPeriodNegProj`,
  `PeriodicC2Space.halfPeriodPosSubmodule`, `PeriodicC2Space.halfPeriodNegSubmodule`:
  half-period symmetry projections and closed invariant submodules on `C_T^2(ℝ, E)`.
* `PeriodicC1Space.zeroMeanAntiderivC2L`, `PeriodicC0Space.periodMeanL_zeroMeanAntiderivC2L`,
  `PeriodicC2Space.derivC1_zeroMeanAntiderivC2L`,
  `PeriodicC2Space.secondDerivC0_zeroMeanAntiderivC2L`,
  `PeriodicC2Space.eq_zeroMeanAntiderivC2L_of_derivC1_eq`: zero-mean periodic primitives in `C_T^2`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace PaperLib.PeriodicContDiff

/-! ### 1. The Banach Space `PeriodicC2Space` (`C_T^2(ℝ, E)`) -/

/-- The Banach space `C_T^2(ℝ, E)` of `T`-periodic twice continuously differentiable maps `ℝ → E`
built recursively atop `PeriodicC1Space T E` with exact `ℓ¹`-sum norm
`‖u‖ = ‖u.toC1‖ + ‖u.secondDerivC0‖`. -/
structure PeriodicC2Space (T : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying `T`-periodic `C¹` function. -/
  toC1 : PeriodicC1Space T E
  /-- The first derivative as a `T`-periodic `C¹` function. -/
  derivC1 : PeriodicC1Space T E
  /-- Compatibility of the first derivative between `toC1` and `derivC1`. -/
  toC1_derivC0_eq : toC1.derivC0 = derivC1.toC0

namespace PeriodicC2Space

section Basic

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The underlying `T`-periodic continuous function. -/
def toC0 (u : PeriodicC2Space T E) : PeriodicC0Space T E := u.toC1.toC0

/-- The `T`-periodic continuous first derivative. -/
def derivC0 (u : PeriodicC2Space T E) : PeriodicC0Space T E := u.derivC1.toC0

/-- The `T`-periodic continuous second derivative. -/
def secondDerivC0 (u : PeriodicC2Space T E) : PeriodicC0Space T E := u.derivC1.derivC0

instance : FunLike (PeriodicC2Space T E) ℝ E where
  coe u := u.toC1
  coe_injective u v h := by
    cases u with | mk u₁ u₂ hu =>
    cases v with | mk v₁ v₂ hv =>
    have h1 : u₁ = v₁ := PeriodicC1Space.ext fun t ↦ congrFun h t
    subst h1
    cases PeriodicC1Space.toC0_injective (hu.symm.trans hv)
    rfl

/-- Extensionality by pointwise equality on `ℝ`. -/
@[ext]
theorem ext {u v : PeriodicC2Space T E} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h

@[simp, grind =]
theorem toC1_apply (u : PeriodicC2Space T E) (t : ℝ) : u.toC1 t = u t := rfl

@[simp, grind =]
theorem toC0_apply (u : PeriodicC2Space T E) (t : ℝ) : u.toC0 t = u t := by rfl

@[simp, grind =]
theorem derivC1_apply (u : PeriodicC2Space T E) (t : ℝ) : u.derivC1 t = u.derivC0 t := by rfl

/-- Pointwise equality between `u.derivC0` and `u.toC1.derivC0`. -/
theorem derivC0_apply (u : PeriodicC2Space T E) (t : ℝ) : u.derivC0 t = u.toC1.derivC0 t := by
  rw [derivC0, ← u.toC1_derivC0_eq]

/-- Injectivity of the projection `PeriodicC2Space.toC1`. -/
theorem toC1_injective : Function.Injective (toC1 : PeriodicC2Space T E → PeriodicC1Space T E) :=
  fun _ _ h ↦ ext fun t ↦ by rw [← toC1_apply, ← toC1_apply, h]

/-- Injectivity of the projection `PeriodicC2Space.toC0`. -/
theorem toC0_injective : Function.Injective (toC0 : PeriodicC2Space T E → PeriodicC0Space T E) :=
  fun _ _ h ↦ toC1_injective (PeriodicC1Space.toC0_injective h)

/-- Pointwise differentiability `HasDerivAt u (u.derivC0 t) t`. -/
theorem hasDerivAt (u : PeriodicC2Space T E) (t : ℝ) : HasDerivAt (u : ℝ → E) (u.derivC0 t) t := by
  convert u.toC1.hasDerivAt t using 1
  rw [derivC0, u.toC1_derivC0_eq]

/-- Pointwise differentiability `HasDerivAt u.derivC0 (u.secondDerivC0 t) t`. -/
theorem hasDerivAt_deriv (u : PeriodicC2Space T E) (t : ℝ) :
    HasDerivAt (u.derivC0 : ℝ → E) (u.secondDerivC0 t) t :=
  u.derivC1.hasDerivAt t

@[simp, grind =]
theorem deriv_eq (u : PeriodicC2Space T E) (t : ℝ) : deriv (u : ℝ → E) t = u.derivC0 t :=
  (u.hasDerivAt t).deriv

@[simp, grind =]
theorem deriv_deriv_eq (u : PeriodicC2Space T E) (t : ℝ) :
    deriv (u.derivC0 : ℝ → E) t = u.secondDerivC0 t :=
  (u.hasDerivAt_deriv t).deriv

/-- Continuity of the underlying function of a `PeriodicC2Space` element. -/
theorem continuous (u : PeriodicC2Space T E) : Continuous (u : ℝ → E) := u.toC1.continuous

/-- Continuity of the first derivative of a `PeriodicC2Space` element. -/
theorem continuous_deriv (u : PeriodicC2Space T E) : Continuous (deriv (u : ℝ → E)) := by
  have heq : deriv (u : ℝ → E) = u.derivC0 := funext u.deriv_eq
  rw [heq]
  exact u.derivC0.continuous

/-- Periodicity of a `PeriodicC2Space` element. -/
theorem periodic (u : PeriodicC2Space T E) : Function.Periodic u T := u.toC1.periodic

/-- Periodicity of the first derivative of a `PeriodicC2Space` element. -/
theorem periodic_deriv (u : PeriodicC2Space T E) : Function.Periodic (deriv (u : ℝ → E)) T :=
  u.toC1.periodic_deriv

@[simp, grind =]
theorem apply_add_period (u : PeriodicC2Space T E) (t : ℝ) : u (t + T) = u t := u.periodic t

@[simp, grind =]
theorem apply_sub_period (u : PeriodicC2Space T E) (t : ℝ) : u (t - T) = u t :=
  u.periodic.sub_eq t

/-- Every element of `PeriodicC2Space T E` is `ContDiff ℝ 2` on `ℝ`. -/
theorem contDiff_two (u : PeriodicC2Space T E) : ContDiff ℝ 2 (u : ℝ → E) := by
  have h0 : ContDiff ℝ 0 (deriv (u.derivC0 : ℝ → E)) := by
    rw [contDiff_zero]
    have heq : deriv (u.derivC0 : ℝ → E) = u.secondDerivC0 := funext u.deriv_deriv_eq
    rw [heq]
    exact u.secondDerivC0.continuous
  have h1 : ContDiff ℝ 1 (u.derivC0 : ℝ → E) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num]
    exact (contDiff_succ_iff_deriv (n := 0)).mpr
      ⟨u.derivC1.differentiable, fun h ↦ absurd h (by simp), h0⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num]
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨u.toC1.differentiable, fun h ↦ absurd h (by simp), ?_⟩
  have heq : deriv (u : ℝ → E) = u.derivC0 := funext u.deriv_eq
  rw [heq]
  exact h1

instance : Zero (PeriodicC2Space T E) := ⟨⟨0, 0, rfl⟩⟩

instance : Add (PeriodicC2Space T E) :=
  ⟨fun u v ↦ ⟨u.toC1 + v.toC1, u.derivC1 + v.derivC1, by
    simp [u.toC1_derivC0_eq, v.toC1_derivC0_eq]⟩⟩

instance : Neg (PeriodicC2Space T E) :=
  ⟨fun u ↦ ⟨-u.toC1, -u.derivC1, by simp [u.toC1_derivC0_eq]⟩⟩

instance : Sub (PeriodicC2Space T E) :=
  ⟨fun u v ↦ ⟨u.toC1 - v.toC1, u.derivC1 - v.derivC1, by
    simp [u.toC1_derivC0_eq, v.toC1_derivC0_eq]⟩⟩

instance : SMul ℝ (PeriodicC2Space T E) :=
  ⟨fun c u ↦ ⟨c • u.toC1, c • u.derivC1, by simp [u.toC1_derivC0_eq]⟩⟩

instance : SMul ℕ (PeriodicC2Space T E) :=
  ⟨fun n u ↦ ⟨n • u.toC1, n • u.derivC1, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]
    simp [u.toC1_derivC0_eq]⟩⟩

instance : SMul ℤ (PeriodicC2Space T E) :=
  ⟨fun m u ↦ ⟨m • u.toC1, m • u.derivC1, by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]
    simp [u.toC1_derivC0_eq]⟩⟩

section AlgSimp

variable (u v : PeriodicC2Space T E) (c t : ℝ) (n : ℕ) (m : ℤ)

@[simp] theorem toC1_zero : (0 : PeriodicC2Space T E).toC1 = 0 := rfl

@[simp] theorem toC1_add : (u + v).toC1 = u.toC1 + v.toC1 := rfl

@[simp] theorem toC1_neg : (-u).toC1 = -u.toC1 := rfl

@[simp] theorem toC1_sub : (u - v).toC1 = u.toC1 - v.toC1 := rfl

@[simp] theorem toC1_smul : (c • u).toC1 = c • u.toC1 := rfl

@[simp] theorem toC1_nsmul : (n • u).toC1 = n • u.toC1 := rfl

@[simp] theorem toC1_zsmul : (m • u).toC1 = m • u.toC1 := rfl

@[simp] theorem toC0_zero : (0 : PeriodicC2Space T E).toC0 = 0 := by rfl

@[simp] theorem toC0_add : (u + v).toC0 = u.toC0 + v.toC0 := by rfl

@[simp] theorem toC0_neg : (-u).toC0 = -u.toC0 := by rfl

@[simp] theorem toC0_sub : (u - v).toC0 = u.toC0 - v.toC0 := by rfl

@[simp] theorem toC0_smul : (c • u).toC0 = c • u.toC0 := by rfl

@[simp] theorem toC0_nsmul : (n • u).toC0 = n • u.toC0 := by rfl

@[simp] theorem toC0_zsmul : (m • u).toC0 = m • u.toC0 := by rfl

@[simp] theorem derivC1_zero : (0 : PeriodicC2Space T E).derivC1 = 0 := rfl

@[simp] theorem derivC1_add : (u + v).derivC1 = u.derivC1 + v.derivC1 := rfl

@[simp] theorem derivC1_neg : (-u).derivC1 = -u.derivC1 := rfl

@[simp] theorem derivC1_sub : (u - v).derivC1 = u.derivC1 - v.derivC1 := rfl

@[simp] theorem derivC1_smul : (c • u).derivC1 = c • u.derivC1 := rfl

@[simp] theorem derivC1_nsmul : (n • u).derivC1 = n • u.derivC1 := rfl

@[simp] theorem derivC1_zsmul : (m • u).derivC1 = m • u.derivC1 := rfl

@[simp] theorem derivC0_zero : (0 : PeriodicC2Space T E).derivC0 = 0 := by rfl

@[simp] theorem derivC0_add : (u + v).derivC0 = u.derivC0 + v.derivC0 := by rfl

@[simp] theorem derivC0_neg : (-u).derivC0 = -u.derivC0 := by rfl

@[simp] theorem derivC0_sub : (u - v).derivC0 = u.derivC0 - v.derivC0 := by rfl

@[simp] theorem derivC0_smul : (c • u).derivC0 = c • u.derivC0 := by rfl

@[simp] theorem derivC0_nsmul : (n • u).derivC0 = n • u.derivC0 := by rfl

@[simp] theorem derivC0_zsmul : (m • u).derivC0 = m • u.derivC0 := by rfl

@[simp] theorem secondDerivC0_zero : (0 : PeriodicC2Space T E).secondDerivC0 = 0 := by rfl

@[simp] theorem secondDerivC0_add :
    (u + v).secondDerivC0 = u.secondDerivC0 + v.secondDerivC0 := by rfl

@[simp] theorem secondDerivC0_neg : (-u).secondDerivC0 = -u.secondDerivC0 := by rfl

@[simp] theorem secondDerivC0_sub :
    (u - v).secondDerivC0 = u.secondDerivC0 - v.secondDerivC0 := by rfl

@[simp] theorem secondDerivC0_smul : (c • u).secondDerivC0 = c • u.secondDerivC0 := by rfl

@[simp] theorem secondDerivC0_nsmul : (n • u).secondDerivC0 = n • u.secondDerivC0 := by
  rw [secondDerivC0, derivC1_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
    PeriodicC1Space.derivC0_smul]
  rfl

@[simp] theorem secondDerivC0_zsmul : (m • u).secondDerivC0 = m • u.secondDerivC0 := by
  rw [secondDerivC0, derivC1_zsmul, ← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ,
    PeriodicC1Space.derivC0_smul]
  rfl

@[simp, grind =] theorem zero_apply : (0 : PeriodicC2Space T E) t = 0 := rfl

@[simp, grind =] theorem add_apply : (u + v) t = u t + v t := rfl

@[simp, grind =] theorem neg_apply : (-u) t = -u t := rfl

@[simp, grind =] theorem sub_apply : (u - v) t = u t - v t := rfl

@[simp, grind =] theorem smul_apply : (c • u) t = c • u t := rfl

end AlgSimp

instance : AddCommGroup (PeriodicC2Space T E) :=
  Function.Injective.addCommGroup toC1 toC1_injective toC1_zero toC1_add toC1_neg toC1_sub
    (fun u n ↦ toC1_nsmul u n) (fun u m ↦ toC1_zsmul u m)

instance : Module ℝ (PeriodicC2Space T E) :=
  Function.Injective.module ℝ
    ({ toFun := toC1, map_zero' := toC1_zero, map_add' := toC1_add } :
      PeriodicC2Space T E →+ PeriodicC1Space T E)
    toC1_injective fun c u ↦ toC1_smul u c

/-- Exact `ℓ¹`-sum norm `‖u‖ = ‖u.toC1‖ + ‖u.secondDerivC0‖`. -/
instance instNorm : Norm (PeriodicC2Space T E) := ⟨fun u ↦ ‖u.toC1‖ + ‖u.secondDerivC0‖⟩

/-- Exact norm formula `‖u‖ = ‖u.toC1‖ + ‖u.secondDerivC0‖`. -/
theorem norm_eq_toC1_add (u : PeriodicC2Space T E) :
    ‖u‖ = ‖u.toC1‖ + ‖u.secondDerivC0‖ := rfl

/-- Expanded exact `ℓ¹`-sum norm `‖u‖ = ‖u.toC0‖ + ‖u.derivC0‖ + ‖u.secondDerivC0‖`. -/
theorem norm_def (u : PeriodicC2Space T E) :
    ‖u‖ = ‖u.toC0‖ + ‖u.derivC0‖ + ‖u.secondDerivC0‖ := by
  rw [norm_eq_toC1_add, PeriodicC1Space.norm_def, u.toC1_derivC0_eq]
  rfl

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicC2Space T E) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ add_nonneg (norm_nonneg u.toC1) (norm_nonneg u.secondDerivC0)
      norm_smul := fun (c : ℝ) u ↦ by
        rw [norm_eq_toC1_add, norm_eq_toC1_add, toC1_smul, secondDerivC0_smul,
          norm_smul, norm_smul, mul_add]
      norm_triangle := fun u v ↦ by
        rw [norm_eq_toC1_add, norm_eq_toC1_add, norm_eq_toC1_add, toC1_add, secondDerivC0_add]
        linarith [norm_add_le u.toC1 v.toC1, norm_add_le u.secondDerivC0 v.secondDerivC0]
      norm_eq_zero_iff := fun u ↦ by
        rw [norm_eq_toC1_add]
        refine ⟨fun h ↦ toC1_injective (norm_eq_zero.mp (le_antisymm
          (by linarith [norm_nonneg u.secondDerivC0]) (norm_nonneg _))), ?_⟩
        rintro rfl
        change ‖(0 : PeriodicC1Space T E)‖ + ‖(0 : PeriodicC0Space T E)‖ = 0
        simp }

instance instNormedSpace : NormedSpace ℝ (PeriodicC2Space T E) where
  norm_smul_le c u := by
    rw [norm_eq_toC1_add, toC1_smul, secondDerivC0_smul, norm_smul, norm_smul, ← mul_add,
      norm_eq_toC1_add]

/-- `PeriodicC2Space T E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicC2Space T E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hlip₁ : LipschitzWith 1 (toC1 : PeriodicC2Space T E → PeriodicC1Space T E) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_eq_toC1_add, toC1_sub]
        exact le_add_of_nonneg_right (norm_nonneg _)
    have hlip₂ : LipschitzWith 1 (derivC1 : PeriodicC2Space T E → PeriodicC1Space T E) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← derivC1_sub,
          PeriodicC1Space.norm_def, norm_def]
        change ‖(x - y).derivC0‖ + ‖(x - y).secondDerivC0‖ ≤ _
        linarith [norm_nonneg (x - y).toC0]
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (hlip₁.uniformContinuous.comp_cauchySeq hu)
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (hlip₂.uniformContinuous.comp_cauchySeq hu)
    have hfg : f.derivC0 = g.toC0 := tendsto_nhds_unique
      (by simpa [Function.comp_def, fun n ↦ (u n).toC1_derivC0_eq] using
        (PeriodicC1Space.derivC0L.continuous.tendsto f).comp hf)
      (by simpa [Function.comp_def] using
        (PeriodicC1Space.toC0L.continuous.tendsto g).comp hg)
    refine ⟨⟨f, g, hfg⟩, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hg2 : Tendsto (fun n ↦ (u n).secondDerivC0) atTop (𝓝 g.derivC0) := by
      simpa [Function.comp_def, secondDerivC0] using
        (PeriodicC1Space.derivC0L.continuous.tendsto g).comp hg
    simpa [norm_eq_toC1_add, secondDerivC0] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hf).add (tendsto_iff_norm_sub_tendsto_zero.mp hg2)

/-- Construct a `PeriodicC2Space` element from a `T`-periodic function with continuous second
derivative `f''` and everywhere pointwise derivatives `f'` and `f''` (`0 < T`). -/
def ofHasDerivAtPeriodic (hT : 0 < T) (f f' f'' : ℝ → E) (hf''c : Continuous f'')
    (hp : Function.Periodic f T) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' (f'' t) t) : PeriodicC2Space T E :=
  have hf'c : Continuous f' := continuous_iff_continuousAt.mpr fun t ↦ (hf' t).continuousAt
  have hp' : Function.Periodic f' T := by
    have heq : f' = deriv f := funext fun t ↦ (hf t).deriv.symm
    rw [heq]
    exact hp.deriv
  { toC1 := PeriodicC1Space.ofHasDerivAtPeriodic hT f f' hf'c hp hf
    derivC1 := PeriodicC1Space.ofHasDerivAtPeriodic hT f' f'' hf''c hp' hf'
    toC1_derivC0_eq := PeriodicC0Space.ext fun t ↦ by
      rw [PeriodicC1Space.derivC0_ofHasDerivAtPeriodic, PeriodicC1Space.toC0_apply,
        PeriodicC1Space.ofHasDerivAtPeriodic_apply] }

@[simp, grind =]
theorem ofHasDerivAtPeriodic_apply (hT : 0 < T) (f f' f'' : ℝ → E) (hf''c : Continuous f'')
    (hp : Function.Periodic f T) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' (f'' t) t) (t : ℝ) :
    ofHasDerivAtPeriodic hT f f' f'' hf''c hp hf hf' t = f t :=
  PeriodicC1Space.ofHasDerivAtPeriodic_apply hT f f' _ hp hf t

@[simp]
theorem derivC0_ofHasDerivAtPeriodic (hT : 0 < T) (f f' f'' : ℝ → E) (hf''c : Continuous f'')
    (hp : Function.Periodic f T) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' (f'' t) t) (t : ℝ) :
    (ofHasDerivAtPeriodic hT f f' f'' hf''c hp hf hf').derivC0 t = f' t :=
  PeriodicC1Space.ofHasDerivAtPeriodic_apply hT f' f'' hf''c _ hf' t

@[simp]
theorem secondDerivC0_ofHasDerivAtPeriodic (hT : 0 < T) (f f' f'' : ℝ → E) (hf''c : Continuous f'')
    (hp : Function.Periodic f T) (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf' : ∀ t : ℝ, HasDerivAt f' (f'' t) t) (t : ℝ) :
    (ofHasDerivAtPeriodic hT f f' f'' hf''c hp hf hf').secondDerivC0 t = f'' t :=
  PeriodicC1Space.derivC0_ofHasDerivAtPeriodic hT f' f'' hf''c _ hf' t

/-- Construct a `PeriodicC2Space` element from any `ContDiff ℝ 2` `T`-periodic map (`0 < T`). -/
def ofContDiffPeriodic (hT : 0 < T) (f : ℝ → E) (hf : ContDiff ℝ 2 f)
    (hp : Function.Periodic f T) : PeriodicC2Space T E :=
  have hf' : ContDiff ℝ 1 (deriv f) := by
    have hf2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
      rwa [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]
    exact ((contDiff_succ_iff_deriv (n := 1)).mp hf2).2.2
  ofHasDerivAtPeriodic hT f (deriv f) (deriv (deriv f)) (hf'.continuous_deriv le_rfl) hp
    (fun t ↦ ((hf.of_le one_le_two).differentiable one_ne_zero t).hasDerivAt)
    (fun t ↦ (hf'.differentiable one_ne_zero t).hasDerivAt)

@[simp, grind =]
theorem ofContDiffPeriodic_apply (hT : 0 < T) (f : ℝ → E) (hf : ContDiff ℝ 2 f)
    (hp : Function.Periodic f T) (t : ℝ) :
    ofContDiffPeriodic hT f hf hp t = f t := by
  dsimp only [ofContDiffPeriodic]
  exact ofHasDerivAtPeriodic_apply hT f (deriv f) (deriv (deriv f)) _ hp _ _ t

@[simp]
theorem derivC0_ofContDiffPeriodic (hT : 0 < T) (f : ℝ → E) (hf : ContDiff ℝ 2 f)
    (hp : Function.Periodic f T) (t : ℝ) :
    (ofContDiffPeriodic hT f hf hp).derivC0 t = deriv f t := by
  dsimp only [ofContDiffPeriodic]
  exact derivC0_ofHasDerivAtPeriodic hT f (deriv f) (deriv (deriv f)) _ hp _ _ t

@[simp]
theorem secondDerivC0_ofContDiffPeriodic (hT : 0 < T) (f : ℝ → E) (hf : ContDiff ℝ 2 f)
    (hp : Function.Periodic f T) (t : ℝ) :
    (ofContDiffPeriodic hT f hf hp).secondDerivC0 t = deriv (deriv f) t := by
  dsimp only [ofContDiffPeriodic]
  exact secondDerivC0_ofHasDerivAtPeriodic hT f (deriv f) (deriv (deriv f)) _ hp _ _ t

end Basic

/-! ### 2. Structural Bounded Linear Operators on `PeriodicC2Space` -/

section Operators

variable {T : ℝ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Canonical inclusion `PeriodicC2Space T E →L[ℝ] PeriodicC1Space T E`. -/
def toC1L : PeriodicC2Space T E →L[ℝ] PeriodicC1Space T E :=
  LinearMap.mkContinuous
    { toFun := toC1, map_add' := toC1_add, map_smul' := fun c u ↦ toC1_smul u c }
    1 fun u ↦ by rw [one_mul, norm_eq_toC1_add]; exact le_add_of_nonneg_right (norm_nonneg _)

@[simp]
theorem toC1L_apply (u : PeriodicC2Space T E) : toC1L u = u.toC1 := by rfl

theorem norm_toC1L_le_one : ‖toC1L (T := T) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Canonical inclusion `PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E`. -/
def toC0L : PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E :=
  PeriodicC1Space.toC0L.comp toC1L

@[simp]
theorem toC0L_apply (u : PeriodicC2Space T E) : toC0L u = u.toC0 := by
  simp only [toC0L, ContinuousLinearMap.comp_apply, toC1L_apply, PeriodicC1Space.toC0L_apply]
  rfl

theorem norm_toC0L_le_one : ‖toC0L (T := T) (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, toC0L_apply, norm_def]
    linarith [norm_nonneg u.derivC0, norm_nonneg u.secondDerivC0]

/-- First-derivative operator `PeriodicC2Space T E →L[ℝ] PeriodicC1Space T E`. -/
def derivC1L : PeriodicC2Space T E →L[ℝ] PeriodicC1Space T E :=
  LinearMap.mkContinuous
    { toFun := derivC1, map_add' := derivC1_add, map_smul' := fun c u ↦ derivC1_smul u c }
    1 fun u ↦ by
      change ‖u.derivC1‖ ≤ 1 * ‖u‖
      rw [one_mul, PeriodicC1Space.norm_def, norm_def]
      change ‖u.derivC0‖ + ‖u.secondDerivC0‖ ≤ _
      linarith [norm_nonneg u.toC0]

@[simp]
theorem derivC1L_apply (u : PeriodicC2Space T E) : derivC1L u = u.derivC1 := by rfl

theorem norm_derivC1L_le_one : ‖derivC1L (T := T) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- First-derivative operator `PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E`. -/
def derivC0L : PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E :=
  PeriodicC1Space.derivC0L.comp toC1L

@[simp]
theorem derivC0L_apply (u : PeriodicC2Space T E) : derivC0L u = u.derivC0 := by
  simp only [derivC0L, ContinuousLinearMap.comp_apply, toC1L_apply, PeriodicC1Space.derivC0L_apply,
    u.toC1_derivC0_eq]
  rfl

theorem norm_derivC0L_le_one : ‖derivC0L (T := T) (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, derivC0L_apply, norm_def]
    linarith [norm_nonneg u.toC0, norm_nonneg u.secondDerivC0]

/-- Second-derivative operator `PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E`. -/
def secondDerivC0L : PeriodicC2Space T E →L[ℝ] PeriodicC0Space T E :=
  PeriodicC1Space.derivC0L.comp derivC1L

@[simp]
theorem secondDerivC0L_apply (u : PeriodicC2Space T E) :
    secondDerivC0L u = u.secondDerivC0 := by
  simp only [secondDerivC0L, ContinuousLinearMap.comp_apply, derivC1L_apply,
    PeriodicC1Space.derivC0L_apply]
  rfl

theorem norm_secondDerivC0L_le_one : ‖secondDerivC0L (T := T) (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, secondDerivC0L_apply, norm_eq_toC1_add]
    exact le_add_of_nonneg_left (norm_nonneg _)

/-- Evaluation at `t : ℝ` as a continuous `ℝ`-linear map `PeriodicC2Space T E →L[ℝ] E`. -/
def evalCLM (t : ℝ) : PeriodicC2Space T E →L[ℝ] E :=
  (PeriodicC0Space.evalCLM t).comp toC0L

@[simp, grind =]
theorem evalCLM_apply (t : ℝ) (u : PeriodicC2Space T E) : evalCLM t u = u t := by
  simp [evalCLM]

@[simp]
theorem evalCLM_add_period (t : ℝ) :
    evalCLM (T := T) (E := E) (t + T) = evalCLM t := by
  ext u
  simp

theorem norm_evalCLM_le_one (t : ℝ) : ‖evalCLM (T := T) (E := E) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, evalCLM_apply, ← toC0_apply, norm_def]
    linarith [u.toC0.norm_apply_le t, norm_nonneg u.derivC0, norm_nonneg u.secondDerivC0]

/-- Constant function as an element of `PeriodicC2Space T E`. -/
def const (a : E) : PeriodicC2Space T E :=
  ⟨PeriodicC1Space.const a, 0, PeriodicC1Space.derivC0_const a⟩

@[simp, grind =] theorem const_apply (a : E) (t : ℝ) : const (T := T) a t = a :=
  PeriodicC1Space.const_apply a t

@[simp] theorem toC1_const (a : E) : (const (T := T) a).toC1 = PeriodicC1Space.const a := by rfl

@[simp] theorem toC0_const (a : E) : (const (T := T) a).toC0 = PeriodicC0Space.const a := by
  simp [toC0]

@[simp] theorem derivC1_const (a : E) : (const (T := T) a).derivC1 = 0 := by rfl

@[simp] theorem derivC0_const (a : E) : (const (T := T) a).derivC0 = 0 := by rfl

@[simp] theorem secondDerivC0_const (a : E) : (const (T := T) a).secondDerivC0 = 0 := by rfl

@[simp] theorem norm_const (a : E) : ‖const (T := T) a‖ = ‖a‖ := by
  rw [norm_eq_toC1_add, toC1_const, secondDerivC0_const, norm_zero, add_zero,
    PeriodicC1Space.norm_const]

@[simp] theorem const_zero : const (T := T) (0 : E) = 0 := ext fun _ ↦ by simp

@[simp] theorem const_neg (a : E) : const (T := T) (-a) = -const a := ext fun _ ↦ by simp

@[simp] theorem const_add (a b : E) :
    const (T := T) (a + b) = const a + const b := ext fun _ ↦ by simp

@[simp] theorem const_smul (c : ℝ) (a : E) :
    const (T := T) (c • a) = c • const a := ext fun _ ↦ by simp

/-- Constant-function embedding `E →L[ℝ] PeriodicC2Space T E`. -/
def constL : E →L[ℝ] PeriodicC2Space T E :=
  LinearMap.mkContinuous
    { toFun := const, map_add' := const_add, map_smul' := const_smul }
    1 fun a ↦ by simp

@[simp]
theorem constL_apply (a : E) : constL (T := T) a = const a := by rfl

theorem norm_constL_le_one : ‖constL (T := T) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The range of `constL` is closed in `PeriodicC2Space T E`. -/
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

instance instNontrivial [Nontrivial E] : Nontrivial (PeriodicC2Space T E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨const a, const b, fun h ↦ hab (by simpa using DFunLike.congr_fun h 0)⟩

private def liftC2L (A B : PeriodicC1Space T E →L[ℝ] PeriodicC1Space T F)
    (hAB : ∀ u : PeriodicC2Space T E, (A u.toC1).derivC0 = (B u.derivC1).toC0)
    (C : ℝ) (hnorm : ∀ u : PeriodicC2Space T E,
      ‖A u.toC1‖ + ‖(B u.derivC1).derivC0‖ ≤ C * ‖u‖) :
    PeriodicC2Space T E →L[ℝ] PeriodicC2Space T F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨A u.toC1, B u.derivC1, hAB u⟩
      map_add' := fun _ _ ↦ toC1_injective (by simp [map_add])
      map_smul' := fun _ _ ↦ toC1_injective (by simp [map_smul]) }
    C hnorm

private theorem norm_liftC2L_le (A B : PeriodicC1Space T E →L[ℝ] PeriodicC1Space T F)
    (hAB : ∀ u : PeriodicC2Space T E, (A u.toC1).derivC0 = (B u.derivC1).toC0)
    {C : ℝ} (hC : 0 ≤ C) (hnorm : ∀ u : PeriodicC2Space T E,
      ‖A u.toC1‖ + ‖(B u.derivC1).derivC0‖ ≤ C * ‖u‖) :
    ‖liftC2L A B hAB C hnorm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Postcomposition with a continuous `ℝ`-linear map `L : E →L[ℝ] F` on `C_T^2`. -/
def compLeftL (L : E →L[ℝ] F) : PeriodicC2Space T E →L[ℝ] PeriodicC2Space T F :=
  liftC2L (PeriodicC1Space.compLeftL L) (PeriodicC1Space.compLeftL L)
    (fun u ↦ by simp [u.toC1_derivC0_eq]) ‖L‖ fun u ↦ by
      rw [PeriodicC1Space.derivC0_compLeftL, norm_eq_toC1_add u, mul_add]
      exact add_le_add
        (((PeriodicC1Space.compLeftL (T := T) L).le_opNorm u.toC1).trans
          (mul_le_mul_of_nonneg_right (PeriodicC1Space.norm_compLeftL_le L) (norm_nonneg _)))
        (((PeriodicC0Space.compLeftL (T := T) L).le_opNorm u.secondDerivC0).trans
          (mul_le_mul_of_nonneg_right (PeriodicC0Space.norm_compLeftL_le L) (norm_nonneg _)))

@[simp, grind =] theorem compLeftL_apply (L : E →L[ℝ] F) (u : PeriodicC2Space T E) (t : ℝ) :
    compLeftL L u t = L (u t) :=
  PeriodicC1Space.compLeftL_apply L u.toC1 t

@[simp] theorem toC1_compLeftL (L : E →L[ℝ] F) (u : PeriodicC2Space T E) :
    (compLeftL L u).toC1 = PeriodicC1Space.compLeftL L u.toC1 := by rfl

@[simp] theorem toC0_compLeftL (L : E →L[ℝ] F) (u : PeriodicC2Space T E) :
    (compLeftL L u).toC0 = PeriodicC0Space.compLeftL L u.toC0 := by simp [toC0]

@[simp] theorem derivC1_compLeftL (L : E →L[ℝ] F) (u : PeriodicC2Space T E) :
    (compLeftL L u).derivC1 = PeriodicC1Space.compLeftL L u.derivC1 := by rfl

@[simp] theorem derivC0_compLeftL (L : E →L[ℝ] F) (u : PeriodicC2Space T E) :
    (compLeftL L u).derivC0 = PeriodicC0Space.compLeftL L u.derivC0 := by simp [derivC0]

@[simp] theorem secondDerivC0_compLeftL (L : E →L[ℝ] F) (u : PeriodicC2Space T E) :
    (compLeftL L u).secondDerivC0 = PeriodicC0Space.compLeftL L u.secondDerivC0 := by
  simp [secondDerivC0]

theorem norm_compLeftL_le (L : E →L[ℝ] F) : ‖compLeftL (T := T) L‖ ≤ ‖L‖ :=
  norm_liftC2L_le _ _ _ (norm_nonneg L) _

/-- Isometric translation operator `(phaseShiftL θ u) t = u (t - θ)` on `PeriodicC2Space T E`. -/
def phaseShiftL (θ : ℝ) : PeriodicC2Space T E →L[ℝ] PeriodicC2Space T E :=
  liftC2L (PeriodicC1Space.phaseShiftL θ) (PeriodicC1Space.phaseShiftL θ)
    (fun u ↦ by simp [u.toC1_derivC0_eq]) 1 fun u ↦ by
      rw [one_mul, PeriodicC1Space.derivC0_phaseShiftL,
        PeriodicC1Space.norm_phaseShiftL, PeriodicC0Space.norm_phaseShiftL, norm_eq_toC1_add]
      exact le_rfl

@[simp, grind =] theorem phaseShiftL_apply (θ : ℝ) (u : PeriodicC2Space T E) (t : ℝ) :
    phaseShiftL θ u t = u (t - θ) :=
  PeriodicC1Space.phaseShiftL_apply θ u.toC1 t

@[simp] theorem toC1_phaseShiftL (θ : ℝ) (u : PeriodicC2Space T E) :
    (phaseShiftL θ u).toC1 = PeriodicC1Space.phaseShiftL θ u.toC1 := by rfl

@[simp] theorem toC0_phaseShiftL (θ : ℝ) (u : PeriodicC2Space T E) :
    (phaseShiftL θ u).toC0 = PeriodicC0Space.phaseShiftL θ u.toC0 := by simp [toC0]

@[simp] theorem derivC1_phaseShiftL (θ : ℝ) (u : PeriodicC2Space T E) :
    (phaseShiftL θ u).derivC1 = PeriodicC1Space.phaseShiftL θ u.derivC1 := by rfl

@[simp] theorem derivC0_phaseShiftL (θ : ℝ) (u : PeriodicC2Space T E) :
    (phaseShiftL θ u).derivC0 = PeriodicC0Space.phaseShiftL θ u.derivC0 := by simp [derivC0]

@[simp] theorem secondDerivC0_phaseShiftL (θ : ℝ) (u : PeriodicC2Space T E) :
    (phaseShiftL θ u).secondDerivC0 = PeriodicC0Space.phaseShiftL θ u.secondDerivC0 := by
  simp [secondDerivC0]

@[simp] theorem norm_phaseShiftL (θ : ℝ) (u : PeriodicC2Space T E) : ‖phaseShiftL θ u‖ = ‖u‖ := by
  rw [norm_eq_toC1_add, toC1_phaseShiftL, secondDerivC0_phaseShiftL,
    PeriodicC1Space.norm_phaseShiftL, PeriodicC0Space.norm_phaseShiftL, ← norm_eq_toC1_add]

@[simp] theorem phaseShiftL_phaseShiftL (θ₁ θ₂ : ℝ) (u : PeriodicC2Space T E) :
    phaseShiftL θ₁ (phaseShiftL θ₂ u) = phaseShiftL (θ₁ + θ₂) u := by
  ext t; simp [sub_sub]

@[simp] theorem phaseShiftL_zero :
    phaseShiftL (T := T) (E := E) 0 = ContinuousLinearMap.id ℝ _ := by
  ext u t; simp

@[simp] theorem phaseShiftL_period :
    phaseShiftL (T := T) (E := E) T = ContinuousLinearMap.id ℝ _ := by
  ext u t; simp

/-- Isometric reflection operator `(reflectL u) t = u (-t)` on `PeriodicC2Space T E`. -/
def reflectL : PeriodicC2Space T E →L[ℝ] PeriodicC2Space T E :=
  liftC2L PeriodicC1Space.reflectL (-PeriodicC1Space.reflectL)
    (fun u ↦ by simp [u.toC1_derivC0_eq]) 1 fun u ↦ by
      rw [one_mul, _root_.neg_apply, PeriodicC1Space.derivC0_neg,
        PeriodicC1Space.derivC0_reflectL, neg_neg,
        PeriodicC1Space.norm_reflectL, PeriodicC0Space.norm_reflectL, norm_eq_toC1_add]
      exact le_rfl

@[simp, grind =] theorem reflectL_apply (u : PeriodicC2Space T E) (t : ℝ) : reflectL u t = u (-t) :=
  PeriodicC1Space.reflectL_apply u.toC1 t

@[simp] theorem toC1_reflectL (u : PeriodicC2Space T E) :
    (reflectL u).toC1 = PeriodicC1Space.reflectL u.toC1 := by rfl

@[simp] theorem toC0_reflectL (u : PeriodicC2Space T E) :
    (reflectL u).toC0 = PeriodicC0Space.reflectL u.toC0 := by simp [toC0]

@[simp] theorem derivC1_reflectL (u : PeriodicC2Space T E) :
    (reflectL u).derivC1 = -PeriodicC1Space.reflectL u.derivC1 := by rfl

@[simp] theorem derivC0_reflectL (u : PeriodicC2Space T E) :
    (reflectL u).derivC0 = -PeriodicC0Space.reflectL u.derivC0 := by simp [derivC0]

@[simp] theorem secondDerivC0_reflectL (u : PeriodicC2Space T E) :
    (reflectL u).secondDerivC0 = PeriodicC0Space.reflectL u.secondDerivC0 := by
  rw [secondDerivC0, derivC1_reflectL, PeriodicC1Space.derivC0_neg,
    PeriodicC1Space.derivC0_reflectL, neg_neg]
  rfl

@[simp] theorem reflectL_reflectL (u : PeriodicC2Space T E) : reflectL (reflectL u) = u := by
  ext t; simp

@[simp] theorem norm_reflectL (u : PeriodicC2Space T E) : ‖reflectL u‖ = ‖u‖ := by
  rw [norm_eq_toC1_add, toC1_reflectL, secondDerivC0_reflectL, PeriodicC1Space.norm_reflectL,
    PeriodicC0Space.norm_reflectL, ← norm_eq_toC1_add]

end Operators

/-! ### 3. Rescaled `C^2` Trigonometric Modes and Half-Period Splitting -/

section ModesAndHalfPeriod

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def mkRealModeC2L (F G : E →L[ℝ] PeriodicC1Space T E) (c : ℝ)
    (hFG : ∀ a, (F a).derivC0 = (c • G a).toC0) :
    E →L[ℝ] PeriodicC2Space T E :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨F a, c • G a, hFG a⟩
      map_add' := fun a b ↦ ext fun t ↦ by change F (a + b) t = F a t + F b t; simp
      map_smul' := fun r a ↦ ext fun t ↦ by change F (r • a) t = r • F a t; simp }
    (‖F‖ + |c| * ‖G‖) fun a ↦ by
      change ‖F a‖ + ‖(c • G a).derivC0‖ ≤ (‖F‖ + |c| * ‖G‖) * ‖a‖
      have hG : ‖(c • G a).derivC0‖ ≤ |c| * ‖G‖ * ‖a‖ := by
        rw [PeriodicC1Space.derivC0_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_left (norm_nonneg (G a).toC0)).trans
            (by rw [← PeriodicC1Space.norm_def]; exact G.le_opNorm a))
          (abs_nonneg c)
      linarith [F.le_opNorm a]

/-- Rescaled cosine mode operator `a ↦ (t ↦ cos (n * (2π / T) * t) • a)` into `C_T^2(ℝ, E)`. -/
def cosModeC2L (hT : 0 < T) (n : ℕ) : E →L[ℝ] PeriodicC2Space T E :=
  mkRealModeC2L (PeriodicC1Space.cosModeC1L hT n) (PeriodicC1Space.sinModeC1L hT n)
    (-((n : ℝ) * (2 * Real.pi / T))) fun a ↦ by
      rw [PeriodicC1Space.derivC0_cosModeC1L, PeriodicC1Space.toC0_smul, neg_smul]
      ext t
      simp

/-- Rescaled sine mode operator `a ↦ (t ↦ sin (n * (2π / T) * t) • a)` into `C_T^2(ℝ, E)`. -/
def sinModeC2L (hT : 0 < T) (n : ℕ) : E →L[ℝ] PeriodicC2Space T E :=
  mkRealModeC2L (PeriodicC1Space.sinModeC1L hT n) (PeriodicC1Space.cosModeC1L hT n)
    ((n : ℝ) * (2 * Real.pi / T)) fun a ↦ by
      rw [PeriodicC1Space.derivC0_sinModeC1L, PeriodicC1Space.toC0_smul]
      ext t
      simp

@[simp, grind =] theorem cosModeC2L_apply (hT : 0 < T) (n : ℕ) (a : E) (t : ℝ) :
    cosModeC2L hT n a t = Real.cos ((n : ℝ) * (2 * Real.pi / T) * t) • a :=
  PeriodicC1Space.cosModeC1L_apply hT n a t

@[simp, grind =] theorem sinModeC2L_apply (hT : 0 < T) (n : ℕ) (a : E) (t : ℝ) :
    sinModeC2L hT n a t = Real.sin ((n : ℝ) * (2 * Real.pi / T) * t) • a :=
  PeriodicC1Space.sinModeC1L_apply hT n a t

@[simp] theorem toC1_cosModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (cosModeC2L hT n a).toC1 = PeriodicC1Space.cosModeC1L hT n a := by rfl

@[simp] theorem toC1_sinModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (sinModeC2L hT n a).toC1 = PeriodicC1Space.sinModeC1L hT n a := by rfl

@[simp] theorem toC0_cosModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (cosModeC2L hT n a).toC0 = PeriodicC0Space.cosModeL hT n a := by simp [toC0]

@[simp] theorem toC0_sinModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (sinModeC2L hT n a).toC0 = PeriodicC0Space.sinModeL hT n a := by simp [toC0]

@[simp] theorem derivC1_cosModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (cosModeC2L hT n a).derivC1 =
      -((n : ℝ) * (2 * Real.pi / T)) • PeriodicC1Space.sinModeC1L hT n a := by rfl

@[simp] theorem derivC1_sinModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (sinModeC2L hT n a).derivC1 =
      ((n : ℝ) * (2 * Real.pi / T)) • PeriodicC1Space.cosModeC1L hT n a := by rfl

@[simp] theorem derivC0_cosModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (cosModeC2L hT n a).derivC0 =
      -((n : ℝ) * (2 * Real.pi / T)) • PeriodicC0Space.sinModeL hT n a := by
  rw [derivC0, derivC1_cosModeC2L, PeriodicC1Space.toC0_smul, PeriodicC1Space.toC0_sinModeC1L]

@[simp] theorem derivC0_sinModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (sinModeC2L hT n a).derivC0 =
      ((n : ℝ) * (2 * Real.pi / T)) • PeriodicC0Space.cosModeL hT n a := by simp [derivC0]

@[simp] theorem secondDerivC0_cosModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (cosModeC2L hT n a).secondDerivC0 =
      -((n : ℝ) * (2 * Real.pi / T)) ^ 2 • PeriodicC0Space.cosModeL hT n a := by
  rw [secondDerivC0, derivC1_cosModeC2L, PeriodicC1Space.derivC0_smul,
    PeriodicC1Space.derivC0_sinModeC1L, smul_smul, neg_mul, ← sq]

@[simp] theorem secondDerivC0_sinModeC2L (hT : 0 < T) (n : ℕ) (a : E) :
    (sinModeC2L hT n a).secondDerivC0 =
      -((n : ℝ) * (2 * Real.pi / T)) ^ 2 • PeriodicC0Space.sinModeL hT n a := by
  rw [secondDerivC0, derivC1_sinModeC2L, PeriodicC1Space.derivC0_smul,
    PeriodicC1Space.derivC0_cosModeC1L, smul_smul, mul_neg, ← sq]

/-- Half-period translation `S = phaseShiftL (T / 2)` satisfies `S ∘ S = id` on `C_T^2(ℝ, E)`. -/
@[simp]
theorem phaseShiftL_half_comp_self :
    (phaseShiftL (T := T) (E := E) (T / 2)).comp (phaseShiftL (T / 2)) =
      ContinuousLinearMap.id ℝ _ := by
  ext u t
  simp [add_halves]

/-- Continuous projection `(1 / 2) • (id + τ_{T/2})` onto the `T/2`-periodic subspace of
`C_T^2(ℝ, E)`. -/
def halfPeriodPosProj : PeriodicC2Space T E →L[ℝ] PeriodicC2Space T E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + phaseShiftL (T / 2))

/-- Continuous projection `(1 / 2) • (id - τ_{T/2})` onto the `T/2`-antiperiodic subspace of
`C_T^2(ℝ, E)`. -/
def halfPeriodNegProj : PeriodicC2Space T E →L[ℝ] PeriodicC2Space T E :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ - phaseShiftL (T / 2))

@[simp, grind =]
theorem halfPeriodPosProj_apply (u : PeriodicC2Space T E) (t : ℝ) :
    halfPeriodPosProj u t = (1 / 2 : ℝ) • (u t + u (t - T / 2)) := by
  simp [halfPeriodPosProj]

@[simp, grind =]
theorem halfPeriodNegProj_apply (u : PeriodicC2Space T E) (t : ℝ) :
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
/-- Closed `ℝ`-submodule of `T/2`-periodic functions inside `PeriodicC2Space T E`. -/
def halfPeriodPosSubmodule : Submodule ℝ (PeriodicC2Space T E) where
  carrier := {u | ∀ t : ℝ, u (t - T / 2) = u t}
  zero_mem' _ := rfl
  add_mem' hu hv t := by simp [hu t, hv t]
  smul_mem' c u hu t := by simp [hu t]

variable (T E) in
/-- Closed `ℝ`-submodule of `T/2`-antiperiodic functions inside `PeriodicC2Space T E`. -/
def halfPeriodNegSubmodule : Submodule ℝ (PeriodicC2Space T E) where
  carrier := {u | ∀ t : ℝ, u (t - T / 2) = -u t}
  zero_mem' _ := by simp
  add_mem' hu hv t := by simp [hu t, hv t]; abel
  smul_mem' c u hu t := by simp [hu t]

@[grind =]
theorem mem_halfPeriodPosSubmodule_iff {u : PeriodicC2Space T E} :
    u ∈ halfPeriodPosSubmodule T E ↔ ∀ t : ℝ, u (t - T / 2) = u t :=
  Iff.rfl

@[grind =]
theorem mem_halfPeriodNegSubmodule_iff {u : PeriodicC2Space T E} :
    u ∈ halfPeriodNegSubmodule T E ↔ ∀ t : ℝ, u (t - T / 2) = -u t :=
  Iff.rfl

/-- `halfPeriodPosSubmodule T E` is closed in `PeriodicC2Space T E`. -/
theorem isClosed_halfPeriodPosSubmodule :
    IsClosed (halfPeriodPosSubmodule T E : Set (PeriodicC2Space T E)) := by
  let F : PeriodicC2Space T E →L[ℝ] PeriodicC2Space T E :=
    phaseShiftL (T / 2) - ContinuousLinearMap.id ℝ _
  have h : (halfPeriodPosSubmodule T E : Set (PeriodicC2Space T E)) = F ⁻¹' {0} := by
    ext u
    simp [mem_halfPeriodPosSubmodule_iff, F, sub_eq_zero, PeriodicC2Space.ext_iff]
  rw [h]
  exact isClosed_singleton.preimage F.continuous

/-- `halfPeriodNegSubmodule T E` is closed in `PeriodicC2Space T E`. -/
theorem isClosed_halfPeriodNegSubmodule :
    IsClosed (halfPeriodNegSubmodule T E : Set (PeriodicC2Space T E)) := by
  let F : PeriodicC2Space T E →L[ℝ] PeriodicC2Space T E :=
    phaseShiftL (T / 2) + ContinuousLinearMap.id ℝ _
  have h : (halfPeriodNegSubmodule T E : Set (PeriodicC2Space T E)) = F ⁻¹' {0} := by
    ext u
    simp [mem_halfPeriodNegSubmodule_iff, F, add_eq_zero_iff_eq_neg, PeriodicC2Space.ext_iff]
  rw [h]
  exact isClosed_singleton.preimage F.continuous

instance instCompleteSpace_halfPeriodPosSubmodule [CompleteSpace E] :
    CompleteSpace (halfPeriodPosSubmodule T E) :=
  (isClosed_halfPeriodPosSubmodule (T := T) (E := E)).completeSpace_coe

instance instCompleteSpace_halfPeriodNegSubmodule [CompleteSpace E] :
    CompleteSpace (halfPeriodNegSubmodule T E) :=
  (isClosed_halfPeriodNegSubmodule (T := T) (E := E)).completeSpace_coe

/-- Every image of `halfPeriodPosProj` lies in `halfPeriodPosSubmodule T E`. -/
theorem halfPeriodPosProj_mem (u : PeriodicC2Space T E) :
    halfPeriodPosProj u ∈ halfPeriodPosSubmodule T E := fun t ↦ by
  simp only [halfPeriodPosProj_apply, sub_sub, add_halves, apply_sub_period]
  rw [add_comm]

/-- Every image of `halfPeriodNegProj` lies in `halfPeriodNegSubmodule T E`. -/
theorem halfPeriodNegProj_mem (u : PeriodicC2Space T E) :
    halfPeriodNegProj u ∈ halfPeriodNegSubmodule T E := fun t ↦ by
  simp only [halfPeriodNegProj_apply, sub_sub, add_halves, apply_sub_period]
  module

end ModesAndHalfPeriod

end PeriodicC2Space

/-! ### 4. Zero-Mean Periodic Antiderivatives in `C_T^2` -/

section ZeroMeanAntideriv

variable {T : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Zero-mean periodic antiderivative continuous linear operator
`PeriodicC1Space T E →L[ℝ] PeriodicC2Space T E` (`0 < T`, `[CompleteSpace E]`). -/
def PeriodicC1Space.zeroMeanAntiderivC2L (hT : 0 < T) :
    PeriodicC1Space T E →L[ℝ] PeriodicC2Space T E :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        ⟨PeriodicC0Space.zeroMeanAntiderivL hT v.toC0,
          v - PeriodicC1Space.const (PeriodicC0Space.periodMeanL hT v.toC0),
          by rw [PeriodicC1Space.derivC0_zeroMeanAntiderivL, PeriodicC1Space.toC0_sub,
            PeriodicC1Space.toC0_const]⟩
      map_add' := fun _ _ ↦ PeriodicC2Space.toC1_injective (by simp [map_add])
      map_smul' := fun _ _ ↦ PeriodicC2Space.toC1_injective (by simp [map_smul]) }
    (‖PeriodicC0Space.zeroMeanAntiderivL (T := T) (E := E) hT‖ + 1) fun v ↦ by
      have hA := (PeriodicC0Space.zeroMeanAntiderivL (T := T) (E := E) hT).le_opNorm v.toC0
      change ‖PeriodicC0Space.zeroMeanAntiderivL hT v.toC0‖ +
        ‖(v - PeriodicC1Space.const (PeriodicC0Space.periodMeanL hT v.toC0)).derivC0‖ ≤ _
      rw [PeriodicC1Space.derivC0_sub, PeriodicC1Space.derivC0_const, sub_zero,
        PeriodicC1Space.norm_def v]
      nlinarith [norm_nonneg (PeriodicC0Space.zeroMeanAntiderivL (T := T) (E := E) hT),
        norm_nonneg v.toC0, norm_nonneg v.derivC0]

@[simp]
theorem PeriodicC0Space.periodMeanL_zeroMeanAntiderivC2L (hT : 0 < T)
    (v : PeriodicC1Space T E) :
    PeriodicC0Space.periodMeanL hT (PeriodicC1Space.zeroMeanAntiderivC2L hT v).toC0 = 0 :=
  PeriodicC0Space.periodMeanL_zeroMeanAntiderivL hT v.toC0

@[simp]
theorem PeriodicC2Space.derivC1_zeroMeanAntiderivC2L (hT : 0 < T)
    (v : PeriodicC1Space T E) :
    (PeriodicC1Space.zeroMeanAntiderivC2L hT v).derivC1 =
      v - PeriodicC1Space.const (PeriodicC0Space.periodMeanL hT v.toC0) := by rfl

/-- When `v : PeriodicC1Space T E` has period mean zero, the first derivative of
`PeriodicC1Space.zeroMeanAntiderivC2L hT v` equals `v`. -/
theorem PeriodicC2Space.derivC1_zeroMeanAntiderivC2L_of_periodMeanL_eq_zero (hT : 0 < T)
    {v : PeriodicC1Space T E} (hv : PeriodicC0Space.periodMeanL hT v.toC0 = 0) :
    (PeriodicC1Space.zeroMeanAntiderivC2L hT v).derivC1 = v := by
  rw [derivC1_zeroMeanAntiderivC2L, hv, PeriodicC1Space.const_zero, sub_zero]

@[simp]
theorem PeriodicC2Space.secondDerivC0_zeroMeanAntiderivC2L (hT : 0 < T)
    (v : PeriodicC1Space T E) :
    (PeriodicC1Space.zeroMeanAntiderivC2L hT v).secondDerivC0 = v.derivC0 := by
  change (v - PeriodicC1Space.const (PeriodicC0Space.periodMeanL hT v.toC0)).derivC0 = v.derivC0
  simp

/-- Uniqueness of the zero-mean periodic primitive in `PeriodicC2Space`: if `w ∈ C_T^2` has
`w.derivC1 = v` and `μ_T(w) = 0`, then `w = PeriodicC1Space.zeroMeanAntiderivC2L hT v`. -/
theorem PeriodicC2Space.eq_zeroMeanAntiderivC2L_of_derivC1_eq (hT : 0 < T)
    {w : PeriodicC2Space T E} {v : PeriodicC1Space T E} (hw : w.derivC1 = v)
    (hm : PeriodicC0Space.periodMeanL hT w.toC0 = 0) :
    w = PeriodicC1Space.zeroMeanAntiderivC2L hT v := by
  apply toC1_injective
  have hv : w.toC1.derivC0 = v.toC0 := w.toC1_derivC0_eq.trans (congrArg PeriodicC1Space.toC0 hw)
  exact PeriodicC1Space.eq_zeroMeanAntiderivL_of_derivC0L_eq hT hv hm

end ZeroMeanAntideriv

end PaperLib.PeriodicContDiff
