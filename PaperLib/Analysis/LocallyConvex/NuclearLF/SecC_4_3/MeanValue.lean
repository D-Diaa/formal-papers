module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.LocallyConvex.Polar
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Algebraic Weak Pettis Integral and Mean-Value Theorem

This module defines scalar/weak integrability of a map `f : X → E` into a locally convex complex
topological vector space `E` against a complex measure `μ : ComplexMeasure X`, its algebraic weak
integral `algWeakIntegral f μ : AlgebraicBidualWeak E` in the algebraic dual `(E')*` equipped with
the weak topology `σ((E')*, E')`, the canonical evaluation embedding
`evalAlgebraicDual : E →ₗ[ℂ] AlgebraicBidualWeak E`, and strong (Pettis) integrability
`IsPettisIntegrableComplex f μ` (meaning `algWeakIntegral f μ` lies in the image of `E`).

We prove linearity and basic functoriality of `algWeakIntegral` and `pettisIntegralComplex`, the
bipolar theorem in the weak dual pair `⟨(E')*, E'⟩`, and the vector-valued mean-value theorem:
for any weakly `μ`-integrable map `f : X → E` against a complex measure `μ`,
`algWeakIntegral f μ ∈ |μ|(X) • cch_{σ((E')*, E')}(insert 0 (ι_E(f(X))))` (and without `insert 0`
when `X` is nonempty), together with the probability-measure convex-hull mean-value theorem.

## Main declarations

- `MeasureTheory.algebraicBidualPairing`, `MeasureTheory.AlgebraicBidualWeak`,
  `MeasureTheory.toAlgebraicBidualWeak`, `MeasureTheory.evalAlgebraicDual`,
  `MeasureTheory.doubleTransposeWeak`: the pairing `⟨(E')*, E'⟩`, weak topology `σ((E')*, E')`,
  canonical embedding `ι_E : E → (E')*`, and weak double transpose `(T')*`.
- `MeasureTheory.bipolar_algebraicBidualWeak_eq_closedAbsConvexHull`,
  `MeasureTheory.mem_closedAbsConvexHull_evalAlgebraicDual_iff`,
  `MeasureTheory.mem_closure_convexHull_evalAlgebraicDual_iff`: bipolar and Hahn–Banach
  characterizations of `σ((E')*, E')`-closed hulls in `(E')*`.
- `MeasureTheory.IsWeaklyIntegrableComplex`, `MeasureTheory.algWeakIntegral`: weak integrability
  against a complex measure and the algebraic weak integral `∫ f dμ ∈ (E')*`.
- `MeasureTheory.IsPettisIntegrableComplex`, `MeasureTheory.pettisIntegralComplex`: Pettis
  integrability in `E` and the Pettis integral `∫_P f dμ ∈ E` with uniqueness on Hausdorff locally
  convex spaces.
- `MeasureTheory.algWeakIntegral_mem_smul_closedAbsConvexHull`,
  `MeasureTheory.algWeakIntegral_mem_smul_closedAbsConvexHull_of_nonempty`,
  `MeasureTheory.algWeakIntegral_mem_closure_convexHull_of_isProbabilityMeasure`: the vector-valued
  mean-value theorems.

## Source correspondence

Supports Section C.4.3.1 (Lemma C.4.3.1, Mean-Value Theorem) and core definitions for Section C.4.3
of the coordinated GRH prerequisite library.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal Pointwise

namespace MeasureTheory

section AlgebraicBidual

variable (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- The canonical evaluation bilinear pairing `⟨u, φ⟩ = u φ` between the algebraic dual
`(E')* = Module.Dual ℂ (StrongDual ℂ E)` and the continuous dual `E' = StrongDual ℂ E`. -/
def algebraicBidualPairing :
    Module.Dual ℂ (StrongDual ℂ E) →ₗ[ℂ] StrongDual ℂ E →ₗ[ℂ] ℂ :=
  LinearMap.id

/-- Definitional unfolding of `algebraicBidualPairing`. -/
theorem algebraicBidualPairing_def :
    algebraicBidualPairing E = LinearMap.id := rfl

@[simp, grind =]
theorem algebraicBidualPairing_apply (u : Module.Dual ℂ (StrongDual ℂ E)) (φ : StrongDual ℂ E) :
    algebraicBidualPairing E u φ = u φ := rfl

/-- The algebraic dual `(E')*` endowed with the weak topology `σ((E')*, E')` induced by evaluation
at elements of `E' = StrongDual ℂ E`. -/
abbrev AlgebraicBidualWeak := WeakBilin (algebraicBidualPairing E)

variable {E}

/-- The canonical linear equivalence viewing an element of `(E')*` in the weak topology
`σ((E')*, E')`. -/
def toAlgebraicBidualWeak :
    Module.Dual ℂ (StrongDual ℂ E) ≃ₗ[ℂ] AlgebraicBidualWeak E :=
  LinearEquiv.refl ℂ _

/-- Evaluate an element of `AlgebraicBidualWeak E` at a continuous linear functional `φ ∈ E'`. -/
def algebraicBidualEval (u : AlgebraicBidualWeak E) (φ : StrongDual ℂ E) : ℂ :=
  algebraicBidualPairing E u φ

theorem algebraicBidualEval_def (u : AlgebraicBidualWeak E) (φ : StrongDual ℂ E) :
    algebraicBidualEval u φ = algebraicBidualPairing E u φ := rfl

@[simp, grind =]
theorem algebraicBidualEval_toAlgebraicBidualWeak
    (u : Module.Dual ℂ (StrongDual ℂ E)) (φ : StrongDual ℂ E) :
    algebraicBidualEval (toAlgebraicBidualWeak u) φ = u φ := rfl

@[simp, grind =]
theorem algebraicBidualEval_zero (φ : StrongDual ℂ E) :
    algebraicBidualEval (0 : AlgebraicBidualWeak E) φ = 0 := rfl

@[simp, grind =]
theorem algebraicBidualEval_add (u v : AlgebraicBidualWeak E) (φ : StrongDual ℂ E) :
    algebraicBidualEval (u + v) φ = algebraicBidualEval u φ + algebraicBidualEval v φ := rfl

@[simp, grind =]
theorem algebraicBidualEval_neg (u : AlgebraicBidualWeak E) (φ : StrongDual ℂ E) :
    algebraicBidualEval (-u) φ = -algebraicBidualEval u φ := rfl

@[simp, grind =]
theorem algebraicBidualEval_sub (u v : AlgebraicBidualWeak E) (φ : StrongDual ℂ E) :
    algebraicBidualEval (u - v) φ = algebraicBidualEval u φ - algebraicBidualEval v φ := rfl

@[simp, grind =]
theorem algebraicBidualEval_smul (c : ℂ) (u : AlgebraicBidualWeak E) (φ : StrongDual ℂ E) :
    algebraicBidualEval (c • u) φ = c * algebraicBidualEval u φ := rfl

@[simp, grind =]
theorem algebraicBidualEval_real_smul (r : ℝ) (u : AlgebraicBidualWeak E) (φ : StrongDual ℂ E) :
    algebraicBidualEval (r • u) φ = (r : ℂ) * algebraicBidualEval u φ := by
  change (r • (toAlgebraicBidualWeak.symm u)) φ = (r : ℂ) * (toAlgebraicBidualWeak.symm u) φ
  rw [LinearMap.smul_apply, Complex.real_smul]

/-- Extensionality for `AlgebraicBidualWeak E`: two elements agree iff their evaluations on every
`φ : StrongDual ℂ E` coincide. -/
theorem algebraicBidualWeak_ext {u v : AlgebraicBidualWeak E}
    (h : ∀ φ : StrongDual ℂ E, algebraicBidualEval u φ = algebraicBidualEval v φ) :
    u = v :=
  toAlgebraicBidualWeak.symm.injective (LinearMap.ext h)

@[simp, grind =]
theorem toAlgebraicBidualWeak_symm_apply (u : AlgebraicBidualWeak E) :
    toAlgebraicBidualWeak (toAlgebraicBidualWeak.symm u) = u := rfl

@[simp, grind =]
theorem toAlgebraicBidualWeak_apply_symm (u : Module.Dual ℂ (StrongDual ℂ E)) :
    toAlgebraicBidualWeak.symm (toAlgebraicBidualWeak u) = u := rfl

/-- `algebraicBidualPairing E` is injective (left-separating). -/
theorem injective_algebraicBidualPairing :
    Function.Injective (algebraicBidualPairing E) :=
  Function.injective_id

/-- `AlgebraicBidualWeak E` is Hausdorff. -/
instance instT2SpaceAlgebraicBidualWeak : T2Space (AlgebraicBidualWeak E) :=
  (WeakBilin.isEmbedding injective_algebraicBidualPairing).t2Space

/-- `AlgebraicBidualWeak E` carries a real scalar module structure compatible with `ℂ`. -/
instance instModuleRealAlgebraicBidualWeak : Module ℝ (AlgebraicBidualWeak E) :=
  inferInstanceAs (Module ℝ (Module.Dual ℂ (StrongDual ℂ E)))

/-- Scalar tower `ℝ → ℂ → AlgebraicBidualWeak E`. -/
instance instIsScalarTowerRealAlgebraicBidualWeak :
    IsScalarTower ℝ ℂ (AlgebraicBidualWeak E) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (Module.Dual ℂ (StrongDual ℂ E)))

/-- Continuous real scalar multiplication on `AlgebraicBidualWeak E`. -/
instance instContinuousSMulRealAlgebraicBidualWeak :
    ContinuousSMul ℝ (AlgebraicBidualWeak E) :=
  IsScalarTower.continuousSMul ℂ

/-- `AlgebraicBidualWeak E` is a real locally convex topological vector space. -/
instance instLocallyConvexSpaceAlgebraicBidualWeak :
    LocallyConvexSpace ℝ (AlgebraicBidualWeak E) :=
  WeakBilin.locallyConvexSpace

/-- Evaluation at a fixed `φ : StrongDual ℂ E` is continuous on `AlgebraicBidualWeak E`. -/
@[fun_prop]
theorem continuous_algebraicBidualEval (φ : StrongDual ℂ E) :
    Continuous fun u : AlgebraicBidualWeak E ↦ algebraicBidualEval u φ :=
  WeakBilin.eval_continuous (algebraicBidualPairing E) φ

/-- The canonical evaluation map `ι_E : E → (E')*` sending `x ↦ (φ ↦ φ x)`. -/
def evalAlgebraicDual : E →ₗ[ℂ] AlgebraicBidualWeak E where
  toFun x := toAlgebraicBidualWeak
    { toFun := fun φ ↦ φ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_add' x y := algebraicBidualWeak_ext fun φ ↦ map_add φ x y
  map_smul' c x := algebraicBidualWeak_ext fun φ ↦ map_smul φ c x

/-- Definitional unfolding of `evalAlgebraicDual`. -/
theorem evalAlgebraicDual_def (x : E) (φ : StrongDual ℂ E) :
    algebraicBidualEval (evalAlgebraicDual x) φ = φ x := rfl

@[simp, grind =]
theorem algebraicBidualEval_evalAlgebraicDual (x : E) (φ : StrongDual ℂ E) :
    algebraicBidualEval (evalAlgebraicDual x) φ = φ x := rfl

/-- `evalAlgebraicDual` is continuous from `E` to `((E')*, σ((E')*, E'))`. -/
@[fun_prop]
theorem continuous_evalAlgebraicDual : Continuous (evalAlgebraicDual (E := E)) :=
  WeakBilin.continuous_of_continuous_eval (algebraicBidualPairing E) fun φ ↦ φ.continuous

/-- Every Hausdorff locally convex complex TVS has separating `ℂ`-linear continuous dual. -/
theorem separatingDual_complex_of_locallyConvex [IsTopologicalAddGroup E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E] :
    SeparatingDual ℂ E where
  exists_ne_zero' x hx := by
    obtain ⟨φ, hφ⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx.symm
    refine ⟨φ, fun h0 ↦ ?_⟩
    simp [h0] at hφ

/-- On a Hausdorff locally convex complex TVS, the evaluation embedding `ι_E : E → (E')*` is
injective. -/
theorem injective_evalAlgebraicDual [IsTopologicalAddGroup E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E] :
    Function.Injective (evalAlgebraicDual (E := E)) := by
  have : SeparatingDual ℂ E := separatingDual_complex_of_locallyConvex
  intro x y hxy
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun φ ↦
    congrArg (fun u : AlgebraicBidualWeak E ↦ algebraicBidualEval u φ) hxy

/-- For any continuous linear map `T : E →L[ℂ] F`, the double transpose `(T')* : (E')* → (F')*`
is continuous for the weak topologies `σ((E')*, E')` and `σ((F')*, F')`. -/
def doubleTransposeWeak {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (T : E →L[ℂ] F) : AlgebraicBidualWeak E →L[ℂ] AlgebraicBidualWeak F where
  toFun u := toAlgebraicBidualWeak
    { toFun := fun ψ ↦ algebraicBidualEval u (ψ.comp T)
      map_add' := fun ψ₁ ψ₂ ↦ by
        change algebraicBidualEval u ((ψ₁ + ψ₂).comp T) = _
        rw [ContinuousLinearMap.add_comp]
        exact map_add (toAlgebraicBidualWeak.symm u) (ψ₁.comp T) (ψ₂.comp T)
      map_smul' := fun c ψ ↦ by
        change algebraicBidualEval u ((c • ψ).comp T) = _
        rw [ContinuousLinearMap.smul_comp]
        exact map_smul (toAlgebraicBidualWeak.symm u) c (ψ.comp T) }
  map_add' u v := algebraicBidualWeak_ext fun _ ↦ rfl
  map_smul' c u := algebraicBidualWeak_ext fun _ ↦ rfl
  cont := WeakBilin.continuous_of_continuous_eval (algebraicBidualPairing F) fun ψ ↦
    continuous_algebraicBidualEval (ψ.comp T)

@[simp, grind =]
theorem algebraicBidualEval_doubleTransposeWeak {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] (T : E →L[ℂ] F) (u : AlgebraicBidualWeak E) (ψ : StrongDual ℂ F) :
    algebraicBidualEval (doubleTransposeWeak T u) ψ = algebraicBidualEval u (ψ.comp T) := rfl

@[simp, grind =]
theorem doubleTransposeWeak_evalAlgebraicDual {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] (T : E →L[ℂ] F) (x : E) :
    doubleTransposeWeak T (evalAlgebraicDual x) = evalAlgebraicDual (T x) :=
  algebraicBidualWeak_ext fun _ ↦ rfl

/-- The bipolar of `S ⊆ E` inside `AlgebraicBidualWeak E`: those `u ∈ (E')*` with `‖u φ‖ ≤ 1` for
all `φ ∈ StrongDual.polar ℂ S`. -/
def algebraicBipolar (S : Set E) : Set (AlgebraicBidualWeak E) :=
  {u : AlgebraicBidualWeak E | ∀ φ ∈ StrongDual.polar ℂ S, ‖algebraicBidualEval u φ‖ ≤ 1}

theorem algebraicBipolar_def (S : Set E) :
    algebraicBipolar S =
      {u : AlgebraicBidualWeak E | ∀ φ ∈ StrongDual.polar ℂ S, ‖algebraicBidualEval u φ‖ ≤ 1} :=
  rfl

@[simp, grind =]
theorem mem_algebraicBipolar_iff {S : Set E} {u : AlgebraicBidualWeak E} :
    u ∈ algebraicBipolar S ↔ ∀ φ ∈ StrongDual.polar ℂ S, ‖algebraicBidualEval u φ‖ ≤ 1 := Iff.rfl

/-- Bipolar theorem in `((E')*, σ((E')*, E'))`: for any set `S ⊆ E`, the second polar
`algebraicBipolar S` equals the `σ((E')*, E')`-closed absolutely convex hull of
`insert 0 (ι_E '' S)`. -/
theorem bipolar_algebraicBidualWeak_eq_closedAbsConvexHull (S : Set E) :
    algebraicBipolar S =
      closedAbsConvexHull ℂ (insert (0 : AlgebraicBidualWeak E) (evalAlgebraicDual '' S)) := by
  let A : Set (AlgebraicBidualWeak E) :=
    closedAbsConvexHull ℂ (insert (0 : AlgebraicBidualWeak E) (evalAlgebraicDual '' S))
  have hA_abs : AbsConvex ℂ A := absConvex_convexClosedHull
  have hA_closed : IsClosed A := isClosed_closedAbsConvexHull
  have hA_ne : A.Nonempty := ⟨0, subset_closedAbsConvexHull (mem_insert _ _)⟩
  refine Subset.antisymm ?_ ?_
  · intro u hu
    by_contra huA
    obtain ⟨Λ, hΛ_pol, hΛ_gt⟩ :=
      hA_abs.exists_mem_polar_norm_apply_gt_one hA_ne (by rwa [hA_closed.closure_eq])
    obtain ⟨φ, hφ_eq⟩ := LinearMap.dualEmbedding_surjective (algebraicBidualPairing E) Λ
    have hΛ_apply : ∀ v : AlgebraicBidualWeak E, Λ v = algebraicBidualEval v φ := by
      intro v
      rw [← hφ_eq]
      rfl
    have hφ_polar : φ ∈ StrongDual.polar ℂ S := by
      rw [StrongDual.mem_polar_iff]
      intro x hx
      have hmem : evalAlgebraicDual x ∈ A :=
        subset_closedAbsConvexHull (mem_insert_of_mem _ ⟨x, hx, rfl⟩)
      have hle := hΛ_pol (evalAlgebraicDual x) hmem
      simpa [hΛ_apply] using hle
    have hle_u : ‖algebraicBidualEval u φ‖ ≤ 1 := hu φ hφ_polar
    rw [hΛ_apply u] at hΛ_gt
    exact hΛ_gt.not_ge hle_u
  · refine closedAbsConvexHull_min ?_ ?_ ?_
    · refine insert_subset (fun φ _ ↦ by simp) ?_
      rintro _ ⟨x, hx, rfl⟩ φ hφ
      exact hφ x hx
    · refine ⟨?_, ?_⟩
      · intro c hc
        rintro _ ⟨v, hv, rfl⟩ φ hφ
        rw [algebraicBidualEval_smul, norm_mul]
        calc ‖c‖ * ‖algebraicBidualEval v φ‖
            ≤ 1 * 1 := mul_le_mul hc (hv φ hφ) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      · intro u hu v hv a b ha hb hab φ hφ
        have ha_re : 0 ≤ a.re ∧ 0 = a.im := by simpa [Complex.le_def] using ha
        have hb_re : 0 ≤ b.re ∧ 0 = b.im := by simpa [Complex.le_def] using hb
        have ha_eq : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [← ha_re.2])
        have hb_eq : b = (b.re : ℂ) := Complex.ext (by simp) (by simp [← hb_re.2])
        have hnorm_a : ‖a‖ = a.re := by
          conv_lhs => rw [ha_eq]
          rw [Complex.norm_real, Real.norm_of_nonneg ha_re.1]
        have hnorm_b : ‖b‖ = b.re := by
          conv_lhs => rw [hb_eq]
          rw [Complex.norm_real, Real.norm_of_nonneg hb_re.1]
        rw [algebraicBidualEval_add, algebraicBidualEval_smul, algebraicBidualEval_smul]
        calc ‖a * algebraicBidualEval u φ + b * algebraicBidualEval v φ‖
            ≤ ‖a * algebraicBidualEval u φ‖ + ‖b * algebraicBidualEval v φ‖ := norm_add_le _ _
          _ = ‖a‖ * ‖algebraicBidualEval u φ‖ + ‖b‖ * ‖algebraicBidualEval v φ‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ ‖a‖ * 1 + ‖b‖ * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (hu φ hφ) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hv φ hφ) (norm_nonneg _))
          _ = a.re + b.re := by rw [hnorm_a, hnorm_b, mul_one, mul_one]
          _ = 1 := by
              have hre := congrArg Complex.re hab
              simpa using hre
    · rw [show algebraicBipolar S =
          ⋂ φ ∈ StrongDual.polar ℂ S,
            (fun u : AlgebraicBidualWeak E ↦ algebraicBidualEval u φ) ⁻¹'
              Metric.closedBall (0 : ℂ) 1 by
          ext u
          simp [mem_algebraicBipolar_iff]]
      exact isClosed_biInter fun φ _ ↦
        Metric.isClosed_closedBall.preimage (continuous_algebraicBidualEval φ)

/-- Characterization of membership in `closedAbsConvexHull ℂ (evalAlgebraicDual '' S)` for a
nonempty set `S ⊆ E` via polars in `E'`. -/
theorem mem_closedAbsConvexHull_evalAlgebraicDual_iff {S : Set E} (hS : S.Nonempty)
    {u : AlgebraicBidualWeak E} :
    u ∈ closedAbsConvexHull ℂ (evalAlgebraicDual '' S) ↔
      ∀ φ ∈ StrongDual.polar ℂ S, ‖algebraicBidualEval u φ‖ ≤ 1 := by
  have hne : (evalAlgebraicDual '' S).Nonempty := hS.image _
  have hzero : (0 : AlgebraicBidualWeak E) ∈ closedAbsConvexHull ℂ (evalAlgebraicDual '' S) :=
    absConvex_convexClosedHull.1.zero_mem (hne.mono subset_closedAbsConvexHull)
  have heq :
      closedAbsConvexHull ℂ (insert (0 : AlgebraicBidualWeak E) (evalAlgebraicDual '' S)) =
        closedAbsConvexHull ℂ (evalAlgebraicDual '' S) :=
    (closedAbsConvexHull_min (insert_subset hzero subset_closedAbsConvexHull)
      absConvex_convexClosedHull isClosed_closedAbsConvexHull).antisymm
      ((closedAbsConvexHull ℂ).monotone (subset_insert _ _))
  rw [← heq, ← bipolar_algebraicBidualWeak_eq_closedAbsConvexHull S, mem_algebraicBipolar_iff]

/-- Characterization of membership in the `σ((E')*, E')`-closed real convex hull of
`evalAlgebraicDual '' S` via real-part bounds against `E'`. -/
theorem mem_closure_convexHull_evalAlgebraicDual_iff {S : Set E}
    {u : AlgebraicBidualWeak E} :
    u ∈ closure (convexHull ℝ (evalAlgebraicDual '' S)) ↔
      ∀ (φ : StrongDual ℂ E) (c : ℝ),
        (∀ x ∈ S, (φ x).re ≤ c) → (algebraicBidualEval u φ).re ≤ c := by
  constructor
  · intro hu φ c hc
    have hsub : convexHull ℝ (evalAlgebraicDual '' S) ⊆
        {v : AlgebraicBidualWeak E | (algebraicBidualEval v φ).re ≤ c} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact hc x hx
      · intro v₁ hv₁ v₂ hv₂ a b ha hb hab
        have hv₁' : (algebraicBidualEval v₁ φ).re ≤ c := hv₁
        have hv₂' : (algebraicBidualEval v₂ φ).re ≤ c := hv₂
        change (algebraicBidualEval (a • v₁ + b • v₂) φ).re ≤ c
        rw [algebraicBidualEval_add, algebraicBidualEval_real_smul, algebraicBidualEval_real_smul,
          Complex.add_re, Complex.mul_re, Complex.mul_re]
        simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        calc a * (algebraicBidualEval v₁ φ).re + b * (algebraicBidualEval v₂ φ).re
            ≤ a * c + b * c :=
              add_le_add (mul_le_mul_of_nonneg_left hv₁' ha) (mul_le_mul_of_nonneg_left hv₂' hb)
          _ = (a + b) * c := by ring
          _ = c := by rw [hab, one_mul]
    have hcl : IsClosed {v : AlgebraicBidualWeak E | (algebraicBidualEval v φ).re ≤ c} :=
      isClosed_le (Complex.continuous_re.comp (continuous_algebraicBidualEval φ)) continuous_const
    exact closure_minimal hsub hcl hu
  · intro hu
    by_contra hu_not
    obtain ⟨Λ, c, hΛ_lt, hΛ_gt⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (convex_convexHull ℝ (evalAlgebraicDual '' S)).closure isClosed_closure hu_not
    obtain ⟨φ, hφ_eq⟩ := LinearMap.dualEmbedding_surjective (algebraicBidualPairing E) Λ
    have hΛ_apply : ∀ v : AlgebraicBidualWeak E, Λ v = algebraicBidualEval v φ := by
      intro v
      rw [← hφ_eq]
      rfl
    have hle : (algebraicBidualEval u φ).re ≤ c :=
      hu φ c fun x hx ↦ by
        have h := hΛ_lt (evalAlgebraicDual x) (subset_closure (subset_convexHull ℝ _ ⟨x, hx, rfl⟩))
        simpa [hΛ_apply] using h.le
    rw [hΛ_apply u] at hΛ_gt
    exact hΛ_gt.not_ge hle

end AlgebraicBidual

section WeakAndPettisIntegral

variable {X E : Type*} [MeasurableSpace X] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A map `f : X → E` is **weakly `μ`-integrable** against a complex measure `μ : ComplexMeasure X`
if for every continuous linear functional `φ : StrongDual ℂ E`, the scalar function `x ↦ φ (f x)`
is integrable with respect to the total variation `|μ|` (equivalently `μ.Integrable`). -/
def IsWeaklyIntegrableComplex (f : X → E) (μ : ComplexMeasure X) : Prop :=
  ∀ φ : StrongDual ℂ E, μ.Integrable (fun x ↦ φ (f x))

/-- Definitional unfolding of `IsWeaklyIntegrableComplex`. -/
theorem isWeaklyIntegrableComplex_def (f : X → E) (μ : ComplexMeasure X) :
    IsWeaklyIntegrableComplex f μ = (∀ φ : StrongDual ℂ E, μ.Integrable (fun x ↦ φ (f x))) := rfl

@[simp, grind =]
theorem isWeaklyIntegrableComplex_iff {f : X → E} {μ : ComplexMeasure X} :
    IsWeaklyIntegrableComplex f μ ↔ ∀ φ : StrongDual ℂ E, μ.Integrable (fun x ↦ φ (f x)) := Iff.rfl

/-- Every continuous function on a compact space is weakly integrable against every complex
measure. -/
theorem isWeaklyIntegrableComplex_of_continuous [TopologicalSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] {f : X → E} (hf : Continuous f) (μ : ComplexMeasure X) :
    IsWeaklyIntegrableComplex f μ := fun φ ↦
  (⟨fun x ↦ φ (f x), φ.continuous.comp hf⟩ : C(X, ℂ)).integrable μ.variation

/-- Every continuous function with bounded image is weakly integrable against every complex
measure on a topological space with open sets measurable. -/
theorem isWeaklyIntegrableComplex_of_continuous_isVonNBounded [TopologicalSpace X]
    [OpensMeasurableSpace X] {f : X → E} (hf : Continuous f)
    (hbdd : Bornology.IsVonNBounded ℂ (Set.range f)) (μ : ComplexMeasure X) :
    IsWeaklyIntegrableComplex f μ := by
  intro φ
  have hbdd_φ : Bornology.IsVonNBounded ℂ (Set.range (fun x ↦ φ (f x))) := by
    have h := hbdd.image φ
    rwa [← Set.range_comp] at h
  obtain ⟨C, hC⟩ := (NormedSpace.isVonNBounded_iff' ℂ).mp hbdd_φ
  exact Integrable.of_bound (φ.continuous.comp hf).aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC _ ⟨x, rfl⟩)

/-- Weak integrability is preserved under addition. -/
theorem IsWeaklyIntegrableComplex.add {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsWeaklyIntegrableComplex f μ) (hg : IsWeaklyIntegrableComplex g μ) :
    IsWeaklyIntegrableComplex (fun x ↦ f x + g x) μ := fun φ ↦ by
  have h : (fun x ↦ φ (f x + g x)) = (fun x ↦ φ (f x)) + (fun x ↦ φ (g x)) := by
    ext x
    exact map_add φ (f x) (g x)
  rw [h]
  exact VectorMeasure.Integrable.add (hf φ) (hg φ)

/-- Weak integrability is preserved under scalar multiplication. -/
theorem IsWeaklyIntegrableComplex.smul {f : X → E} {μ : ComplexMeasure X} (c : ℂ)
    (hf : IsWeaklyIntegrableComplex f μ) :
    IsWeaklyIntegrableComplex (fun x ↦ c • f x) μ := fun φ ↦ by
  have h : (fun x ↦ φ (c • f x)) = c • (fun x ↦ φ (f x)) := by
    ext x
    exact map_smul φ c (f x)
  rw [h]
  exact VectorMeasure.Integrable.smul c (hf φ)

/-- Weak integrability is preserved under negation. -/
theorem IsWeaklyIntegrableComplex.neg {f : X → E} {μ : ComplexMeasure X}
    (hf : IsWeaklyIntegrableComplex f μ) :
    IsWeaklyIntegrableComplex (fun x ↦ -f x) μ := fun φ ↦ by
  have h : (fun x ↦ φ (-f x)) = -(fun x ↦ φ (f x)) := by
    ext x
    exact map_neg φ (f x)
  rw [h]
  exact VectorMeasure.Integrable.neg (hf φ)

/-- Weak integrability is preserved under subtraction. -/
theorem IsWeaklyIntegrableComplex.sub {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsWeaklyIntegrableComplex f μ) (hg : IsWeaklyIntegrableComplex g μ) :
    IsWeaklyIntegrableComplex (fun x ↦ f x - g x) μ := fun φ ↦ by
  have h : (fun x ↦ φ (f x - g x)) = (fun x ↦ φ (f x)) - (fun x ↦ φ (g x)) := by
    ext x
    exact map_sub φ (f x) (g x)
  rw [h]
  exact VectorMeasure.Integrable.sub (hf φ) (hg φ)

/-- Weak integrability is preserved under post-composition with a continuous linear map. -/
theorem IsWeaklyIntegrableComplex.comp_continuousLinearMap {F : Type*} [AddCommGroup F]
    [Module ℂ F] [TopologicalSpace F] {f : X → E} {μ : ComplexMeasure X}
    (hf : IsWeaklyIntegrableComplex f μ) (T : E →L[ℂ] F) :
    IsWeaklyIntegrableComplex (fun x ↦ T (f x)) μ := fun ψ ↦ hf (ψ.comp T)

/-- Weak integrability is preserved under restricting the measure to a measurable set. -/
theorem IsWeaklyIntegrableComplex.restrict {f : X → E} {μ : ComplexMeasure X}
    (hf : IsWeaklyIntegrableComplex f μ) (s : Set X) :
    IsWeaklyIntegrableComplex f (μ.restrict s) := fun φ ↦ (hf φ).integrableOn

/-- Weak integrability is preserved under adding complex measures. -/
theorem IsWeaklyIntegrableComplex.add_measure {f : X → E} {μ ν : ComplexMeasure X}
    (hμ : IsWeaklyIntegrableComplex f μ) (hν : IsWeaklyIntegrableComplex f ν) :
    IsWeaklyIntegrableComplex f (μ + ν) := fun φ ↦
  ((hμ φ).add_measure (hν φ)).mono_measure VectorMeasure.variation_add_le

/-- Weak integrability is preserved under scaling the complex measure. -/
theorem IsWeaklyIntegrableComplex.smul_measure {f : X → E} {μ : ComplexMeasure X} (c : ℂ)
    (hμ : IsWeaklyIntegrableComplex f μ) :
    IsWeaklyIntegrableComplex f (c • μ) := fun φ ↦ by
  rw [VectorMeasure.Integrable, VectorMeasure.variation_smul]
  exact (hμ φ).smul_measure ENNReal.coe_ne_top

/-- The **algebraic weak integral** `∫ f dμ ∈ (E')*` of a weakly `μ`-integrable map `f : X → E`
against a complex measure `μ : ComplexMeasure X`, valued in `AlgebraicBidualWeak E`. -/
def algWeakIntegral (f : X → E) (μ : ComplexMeasure X)
    (hf : IsWeaklyIntegrableComplex f μ) : AlgebraicBidualWeak E :=
  toAlgebraicBidualWeak
    { toFun := fun φ ↦ ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]
      map_add' := fun φ ψ ↦ by
        have h : (fun x ↦ (φ + ψ) (f x)) = (fun x ↦ φ (f x)) + (fun x ↦ ψ (f x)) := rfl
        change ∫ᵛ x, (φ + ψ) (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = _
        rw [h]
        exact VectorMeasure.integral_add (hf φ) (hf ψ)
      map_smul' := fun c φ ↦ by
        change ∫ᵛ x, (c • φ) (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = _
        simpa only [smul_apply, smul_eq_mul, RingHom.id_apply] using
          VectorMeasure.integral_const_mul μ c (fun x ↦ φ (f x)) }

/-- Definitional evaluation formula for `algWeakIntegral`. -/
@[simp, grind =]
theorem algebraicBidualEval_algWeakIntegral {f : X → E} {μ : ComplexMeasure X}
    (hf : IsWeaklyIntegrableComplex f μ) (φ : StrongDual ℂ E) :
    algebraicBidualEval (algWeakIntegral f μ hf) φ =
      ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := rfl

/-- Naturality of `algWeakIntegral` under a continuous linear map `T : E →L[ℂ] F`. -/
theorem algWeakIntegral_comp_continuousLinearMap {F : Type*} [AddCommGroup F] [Module ℂ F]
    [TopologicalSpace F] {f : X → E} {μ : ComplexMeasure X}
    (hf : IsWeaklyIntegrableComplex f μ) (T : E →L[ℂ] F) :
    algWeakIntegral (fun x ↦ T (f x)) μ (hf.comp_continuousLinearMap T) =
      doubleTransposeWeak T (algWeakIntegral f μ hf) :=
  algebraicBidualWeak_ext fun _ ↦ rfl

/-- Additivity of `algWeakIntegral` in the integrand. -/
theorem algWeakIntegral_add {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsWeaklyIntegrableComplex f μ) (hg : IsWeaklyIntegrableComplex g μ) :
    algWeakIntegral (fun x ↦ f x + g x) μ (hf.add hg) =
      algWeakIntegral f μ hf + algWeakIntegral g μ hg := by
  refine algebraicBidualWeak_ext fun φ ↦ ?_
  rw [algebraicBidualEval_add, algebraicBidualEval_algWeakIntegral,
    algebraicBidualEval_algWeakIntegral, algebraicBidualEval_algWeakIntegral]
  have h : (fun x ↦ φ (f x + g x)) = (fun x ↦ φ (f x)) + (fun x ↦ φ (g x)) := by
    ext x
    exact map_add φ (f x) (g x)
  rw [h]
  exact VectorMeasure.integral_add (hf φ) (hg φ)

/-- Homogeneity of `algWeakIntegral` in the integrand. -/
theorem algWeakIntegral_smul {f : X → E} {μ : ComplexMeasure X} (c : ℂ)
    (hf : IsWeaklyIntegrableComplex f μ) :
    algWeakIntegral (fun x ↦ c • f x) μ (hf.smul c) =
      c • algWeakIntegral f μ hf := by
  refine algebraicBidualWeak_ext fun φ ↦ ?_
  rw [algebraicBidualEval_smul, algebraicBidualEval_algWeakIntegral,
    algebraicBidualEval_algWeakIntegral]
  simpa only [map_smul, smul_eq_mul] using VectorMeasure.integral_const_mul μ c (fun x ↦ φ (f x))

/-- Additivity of `algWeakIntegral` in the measure. -/
theorem algWeakIntegral_add_measure {f : X → E} {μ ν : ComplexMeasure X}
    (hμ : IsWeaklyIntegrableComplex f μ) (hν : IsWeaklyIntegrableComplex f ν) :
    algWeakIntegral f (μ + ν) (hμ.add_measure hν) =
      algWeakIntegral f μ hμ + algWeakIntegral f ν hν := by
  refine algebraicBidualWeak_ext fun φ ↦ ?_
  rw [algebraicBidualEval_add, algebraicBidualEval_algWeakIntegral,
    algebraicBidualEval_algWeakIntegral, algebraicBidualEval_algWeakIntegral]
  exact VectorMeasure.integral_add_vectorMeasure (hμ φ) (hν φ)

/-- Homogeneity of `algWeakIntegral` in the measure. -/
theorem algWeakIntegral_smul_measure {f : X → E} {μ : ComplexMeasure X} (c : ℂ)
    (hμ : IsWeaklyIntegrableComplex f μ) :
    algWeakIntegral f (c • μ) (hμ.smul_measure c) =
      c • algWeakIntegral f μ hμ := by
  refine algebraicBidualWeak_ext fun φ ↦ ?_
  rw [algebraicBidualEval_smul, algebraicBidualEval_algWeakIntegral,
    algebraicBidualEval_algWeakIntegral]
  exact VectorMeasure.integral_smul_vectorMeasure_mul μ c (fun x ↦ φ (f x))

/-- Evaluation of `algWeakIntegral` against a Dirac complex measure. -/
theorem algWeakIntegral_dirac {f : X → E} (x : X) (c : ℂ)
    (hf : IsWeaklyIntegrableComplex f (VectorMeasure.dirac x c))
    (hmeas : ∀ φ : StrongDual ℂ E, StronglyMeasurable (fun y ↦ φ (f y))) :
    algWeakIntegral f (VectorMeasure.dirac x c) hf = c • evalAlgebraicDual (f x) := by
  refine algebraicBidualWeak_ext fun φ ↦ ?_
  rw [algebraicBidualEval_algWeakIntegral, algebraicBidualEval_smul,
    algebraicBidualEval_evalAlgebraicDual]
  rw [VectorMeasure.integral_dirac' (hmeas φ), ContinuousLinearMap.mul_apply', mul_comm]

/-- A map `f : X → E` is **Pettis `μ`-integrable** (with integral in `E`) if it is weakly
`μ`-integrable and its algebraic weak integral belongs to the image of `ι_E : E → (E')*`. -/
def IsPettisIntegrableComplex (f : X → E) (μ : ComplexMeasure X) : Prop :=
  ∃ (hf : IsWeaklyIntegrableComplex f μ) (e : E),
    evalAlgebraicDual e = algWeakIntegral f μ hf

/-- Definitional characterization of `IsPettisIntegrableComplex`. -/
theorem isPettisIntegrableComplex_iff {f : X → E} {μ : ComplexMeasure X} :
    IsPettisIntegrableComplex f μ ↔
      IsWeaklyIntegrableComplex f μ ∧
        ∃ e : E, ∀ φ : StrongDual ℂ E, φ e = ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  constructor
  · rintro ⟨hf, e, he⟩
    refine ⟨hf, e, fun φ ↦ ?_⟩
    exact congrArg (fun u : AlgebraicBidualWeak E ↦ algebraicBidualEval u φ) he
  · rintro ⟨hf, e, he⟩
    exact ⟨hf, e, algebraicBidualWeak_ext he⟩

/-- A Pettis integrable map is weakly integrable. -/
theorem IsPettisIntegrableComplex.isWeaklyIntegrableComplex {f : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) : IsWeaklyIntegrableComplex f μ :=
  hf.1

/-- The **Pettis integral** `pettisIntegralComplex f μ : E`, chosen to represent
`algWeakIntegral f μ` when `f` is Pettis `μ`-integrable, and `0` otherwise. -/
noncomputable def pettisIntegralComplex (f : X → E) (μ : ComplexMeasure X) : E :=
  @dite _ (IsPettisIntegrableComplex f μ) (Classical.propDecidable _)
    (fun h ↦ h.2.choose) (fun _ ↦ 0)

/-- For a Pettis `μ`-integrable map `f : X → E`, every continuous linear functional commutes with
`pettisIntegralComplex`. -/
theorem apply_pettisIntegralComplex {f : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) (φ : StrongDual ℂ E) :
    φ (pettisIntegralComplex f μ) = ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [pettisIntegralComplex, dite_eq_left_of_eq_true (eq_true hf)]
  exact congrArg (fun u : AlgebraicBidualWeak E ↦ algebraicBidualEval u φ) hf.2.choose_spec

/-- On a Pettis `μ`-integrable map, `ι_E (pettisIntegralComplex f μ) = algWeakIntegral f μ`. -/
theorem evalAlgebraicDual_pettisIntegralComplex {f : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) :
    evalAlgebraicDual (pettisIntegralComplex f μ) =
      algWeakIntegral f μ hf.isWeaklyIntegrableComplex :=
  algebraicBidualWeak_ext fun φ ↦ apply_pettisIntegralComplex hf φ

/-- Uniqueness of the Pettis integral on a Hausdorff locally convex complex TVS. -/
theorem pettisIntegralComplex_eq_of_forall_dual [IsTopologicalAddGroup E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f : X → E} {μ : ComplexMeasure X} (hf : IsPettisIntegrableComplex f μ) {e : E}
    (he : ∀ φ : StrongDual ℂ E, φ e = ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) :
    pettisIntegralComplex f μ = e := by
  apply injective_evalAlgebraicDual
  refine algebraicBidualWeak_ext fun φ ↦ ?_
  rw [algebraicBidualEval_evalAlgebraicDual, algebraicBidualEval_evalAlgebraicDual,
    apply_pettisIntegralComplex hf φ, he φ]

/-- Additivity of Pettis integrability. -/
theorem IsPettisIntegrableComplex.add {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) (hg : IsPettisIntegrableComplex g μ) :
    IsPettisIntegrableComplex (fun x ↦ f x + g x) μ := by
  rcases hf with ⟨hfw, ef, hef⟩
  rcases hg with ⟨hgw, eg, heg⟩
  refine ⟨hfw.add hgw, ef + eg, ?_⟩
  rw [map_add, hef, heg, algWeakIntegral_add]

/-- Homogeneity of Pettis integrability. -/
theorem IsPettisIntegrableComplex.smul {f : X → E} {μ : ComplexMeasure X} (c : ℂ)
    (hf : IsPettisIntegrableComplex f μ) :
    IsPettisIntegrableComplex (fun x ↦ c • f x) μ := by
  rcases hf with ⟨hfw, ef, hef⟩
  refine ⟨hfw.smul c, c • ef, ?_⟩
  rw [map_smul, hef, algWeakIntegral_smul]

/-- Negation preserves Pettis integrability. -/
theorem IsPettisIntegrableComplex.neg {f : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) :
    IsPettisIntegrableComplex (fun x ↦ -f x) μ := by
  have h := hf.smul (-1 : ℂ)
  simpa using h

/-- Subtraction preserves Pettis integrability. -/
theorem IsPettisIntegrableComplex.sub {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) (hg : IsPettisIntegrableComplex g μ) :
    IsPettisIntegrableComplex (fun x ↦ f x - g x) μ := by
  have h := hf.add hg.neg
  simpa [sub_eq_add_neg] using h

/-- Additivity of `pettisIntegralComplex` in the integrand. -/
theorem pettisIntegralComplex_add [IsTopologicalAddGroup E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) (hg : IsPettisIntegrableComplex g μ) :
    pettisIntegralComplex (fun x ↦ f x + g x) μ =
      pettisIntegralComplex f μ + pettisIntegralComplex g μ := by
  refine pettisIntegralComplex_eq_of_forall_dual (hf.add hg) fun φ ↦ ?_
  rw [map_add, apply_pettisIntegralComplex hf φ, apply_pettisIntegralComplex hg φ]
  have h : (fun x ↦ φ (f x + g x)) = (fun x ↦ φ (f x)) + (fun x ↦ φ (g x)) := by
    ext x
    exact map_add φ (f x) (g x)
  rw [h]
  exact (VectorMeasure.integral_add (hf.1 φ) (hg.1 φ)).symm

/-- Homogeneity of `pettisIntegralComplex` in the integrand. -/
theorem pettisIntegralComplex_smul [IsTopologicalAddGroup E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f : X → E} {μ : ComplexMeasure X} (c : ℂ) (hf : IsPettisIntegrableComplex f μ) :
    pettisIntegralComplex (fun x ↦ c • f x) μ = c • pettisIntegralComplex f μ := by
  refine pettisIntegralComplex_eq_of_forall_dual (hf.smul c) fun φ ↦ ?_
  rw [map_smul, apply_pettisIntegralComplex hf φ, smul_eq_mul]
  simpa only [map_smul, smul_eq_mul] using
    (VectorMeasure.integral_const_mul μ c (fun x ↦ φ (f x))).symm

/-- Subtraction formula for `pettisIntegralComplex`. -/
theorem pettisIntegralComplex_sub [IsTopologicalAddGroup E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] [T1Space E]
    {f g : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) (hg : IsPettisIntegrableComplex g μ) :
    pettisIntegralComplex (fun x ↦ f x - g x) μ =
      pettisIntegralComplex f μ - pettisIntegralComplex g μ := by
  have h1 : pettisIntegralComplex (fun x ↦ -g x) μ = -pettisIntegralComplex g μ := by
    simpa using pettisIntegralComplex_smul (-1 : ℂ) hg
  have h2 := pettisIntegralComplex_add hf hg.neg
  simpa [sub_eq_add_neg, h1] using h2

/-- Commutation of Pettis integration with a continuous linear map `T : E →L[ℂ] F`. -/
theorem IsPettisIntegrableComplex.comp_continuousLinearMap {F : Type*} [AddCommGroup F]
    [Module ℂ F] [TopologicalSpace F] {f : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) (T : E →L[ℂ] F) :
    IsPettisIntegrableComplex (fun x ↦ T (f x)) μ := by
  rcases hf with ⟨hfw, e, he⟩
  refine ⟨hfw.comp_continuousLinearMap T, T e, ?_⟩
  rw [algWeakIntegral_comp_continuousLinearMap hfw T, ← he, doubleTransposeWeak_evalAlgebraicDual]

/-- A continuous linear map `T : E →L[ℂ] F` commutes with `pettisIntegralComplex`. -/
theorem map_pettisIntegralComplex {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [Module ℝ F] [IsScalarTower ℝ ℂ F] [ContinuousSMul ℂ F]
    [LocallyConvexSpace ℝ F] [T1Space F] {f : X → E} {μ : ComplexMeasure X}
    (hf : IsPettisIntegrableComplex f μ) (T : E →L[ℂ] F) :
    T (pettisIntegralComplex f μ) = pettisIntegralComplex (fun x ↦ T (f x)) μ := by
  symm
  refine pettisIntegralComplex_eq_of_forall_dual (hf.comp_continuousLinearMap T) fun ψ ↦ ?_
  simpa only [ContinuousLinearMap.comp_apply] using apply_pettisIntegralComplex hf (ψ.comp T)

/-! ### Vector-Valued Mean-Value Theorem (Lemma C.4.3.1) -/

/-- **Vector-valued Mean-Value Theorem** (Lemma C.4.3.1): for any weakly `μ`-integrable map
`f : X → E` against a complex measure `μ : ComplexMeasure X`,
`∫ f dμ ∈ |μ|(X) • cch_{σ((E')*, E')}(insert 0 (ι_E(f(X))))`, where `|μ|(X) = μ.variation.real univ`
is the total-variation norm of `μ`. -/
theorem algWeakIntegral_mem_smul_closedAbsConvexHull {f : X → E} {μ : ComplexMeasure X}
    (hf : IsWeaklyIntegrableComplex f μ) :
    algWeakIntegral f μ hf ∈
      (μ.variation.real Set.univ) •
        closedAbsConvexHull ℂ
          (insert (0 : AlgebraicBidualWeak E) (evalAlgebraicDual '' Set.range f)) := by
  set M : ℝ := μ.variation.real Set.univ
  have hM_nonneg : 0 ≤ M := measureReal_nonneg
  by_cases hM0 : M = 0
  · have hμ0 : μ = 0 := by
      have hvar0 : μ.variation Set.univ = 0 := by
        simpa [M, measureReal_def, ENNReal.toReal_eq_zero_iff, measure_ne_top] using hM0
      exact VectorMeasure.variation_eq_zero.mp (Measure.measure_univ_eq_zero.mp hvar0)
    have hint0 : algWeakIntegral f μ hf = 0 := algebraicBidualWeak_ext fun φ ↦ by
      simp [algebraicBidualEval_algWeakIntegral, hμ0]
    refine ⟨0, subset_closedAbsConvexHull (mem_insert _ _), ?_⟩
    simp [hint0]
  · have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM0)
    refine ⟨M⁻¹ • algWeakIntegral f μ hf, ?_, ?_⟩
    · rw [← bipolar_algebraicBidualWeak_eq_closedAbsConvexHull (Set.range f),
        mem_algebraicBipolar_iff]
      intro φ hφ
      have hbd : ∀ x : X, ‖φ (f x)‖ ≤ 1 := fun x ↦ hφ (f x) ⟨x, rfl⟩
      have hint_le : ‖∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ ≤ M := by
        have h1 := VectorMeasure.norm_integral_le_of_norm_le_const
          (B := ContinuousLinearMap.mul ℝ ℂ) (μ := μ) (f := fun x ↦ φ (f x)) (C := 1)
          (Eventually.of_forall hbd)
        have hmul : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℂ
        calc ‖∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖
            ≤ 1 * ‖ContinuousLinearMap.mul ℝ ℂ‖ * M := h1
          _ ≤ 1 * 1 * M := by gcongr
          _ = M := by ring
      rw [algebraicBidualEval_real_smul, algebraicBidualEval_algWeakIntegral, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM_pos.le)]
      calc M⁻¹ * ‖∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖
          ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hM_pos.le)
        _ = 1 := inv_mul_cancel₀ hM_pos.ne'
    · change M • (M⁻¹ • algWeakIntegral f μ hf) = algWeakIntegral f μ hf
      rw [smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]

/-- Variant of Lemma C.4.3.1 when `X` is nonempty, omitting the `insert 0` since a nonempty
absolutely convex set already contains `0`. -/
theorem algWeakIntegral_mem_smul_closedAbsConvexHull_of_nonempty [Nonempty X] {f : X → E}
    {μ : ComplexMeasure X} (hf : IsWeaklyIntegrableComplex f μ) :
    algWeakIntegral f μ hf ∈
      (μ.variation.real Set.univ) •
        closedAbsConvexHull ℂ (evalAlgebraicDual '' Set.range f) := by
  have hne : (evalAlgebraicDual '' Set.range f).Nonempty := (Set.range_nonempty f).image _
  have hzero : (0 : AlgebraicBidualWeak E) ∈
      closedAbsConvexHull ℂ (evalAlgebraicDual '' Set.range f) :=
    absConvex_convexClosedHull.1.zero_mem (hne.mono subset_closedAbsConvexHull)
  have heq :
      closedAbsConvexHull ℂ
          (insert (0 : AlgebraicBidualWeak E) (evalAlgebraicDual '' Set.range f)) =
        closedAbsConvexHull ℂ (evalAlgebraicDual '' Set.range f) :=
    (closedAbsConvexHull_min (insert_subset hzero subset_closedAbsConvexHull)
      absConvex_convexClosedHull isClosed_closedAbsConvexHull).antisymm
      ((closedAbsConvexHull ℂ).monotone (subset_insert _ _))
  simpa only [heq] using algWeakIntegral_mem_smul_closedAbsConvexHull hf

/-- Positive probability-measure Mean-Value Theorem: if `ν` is a Borel probability measure on `X`
viewed as the complex measure `scalarMeasureOfReal ν.toSignedMeasure`, then
`algWeakIntegral f μ_ν ∈ cl_{σ((E')*, E')}(co_ℝ(ι_E(f(X))))`. -/
theorem algWeakIntegral_mem_closure_convexHull_of_isProbabilityMeasure {f : X → E}
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hf : IsWeaklyIntegrableComplex f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure)) :
    algWeakIntegral f (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure) hf ∈
      closure (convexHull ℝ (evalAlgebraicDual '' Set.range f)) := by
  rw [mem_closure_convexHull_evalAlgebraicDual_iff]
  intro φ c hc
  rw [algebraicBidualEval_algWeakIntegral]
  have hint_φ : Integrable (fun x ↦ φ (f x)) ν := by
    have h1 := hf φ
    rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
      Measure.variation_toSignedMeasure] at h1
    exact h1
  have hre_int :
      (∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ;
        VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure]).re =
      ∫ x, (φ (f x)).re ∂ν := by
    have heq_f : (fun x ↦ φ (f x)) =
        (fun x ↦ ((φ (f x)).re : ℂ)) + (fun x ↦ (Complex.I : ℂ) * ((φ (f x)).im : ℂ)) := by
      ext x
      simp [mul_comm Complex.I, Complex.re_add_im]
    have hre_int_v :
        (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X).Integrable
          (fun x ↦ ((φ (f x)).re : ℂ)) := by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
        Measure.variation_toSignedMeasure]
      exact hint_φ.re.ofReal
    have him_int_v :
        (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X).Integrable
          (fun x ↦ (Complex.I : ℂ) * ((φ (f x)).im : ℂ)) := by
      rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
        Measure.variation_toSignedMeasure]
      exact hint_φ.im.ofReal.const_mul Complex.I
    have hsplit : ∫ᵛ x, φ (f x) ∂[ContinuousLinearMap.mul ℝ ℂ;
        VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] =
        ∫ᵛ x, ((φ (f x)).re : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
          VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] +
        Complex.I * ∫ᵛ x, ((φ (f x)).im : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
          VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] := by
      conv_lhs => rw [heq_f]
      rw [VectorMeasure.integral_add hre_int_v him_int_v]
      congr 1
      exact VectorMeasure.integral_const_mul _ Complex.I (fun x ↦ ((φ (f x)).im : ℂ))
    have hofReal : ∀ g : X → ℝ, Integrable g ν →
        ∫ᵛ x, (g x : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ;
          VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure] =
        (∫ x, g x ∂ν : ℝ) := fun g hg ↦ by
      have hg_v :
          (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure :
            ComplexMeasure X).Integrable g := by
        rw [VectorMeasure.Integrable, VectorMeasure.variation_scalarMeasureOfReal,
          Measure.variation_toSignedMeasure]
        exact hg
      have hre := VectorMeasure.re_integral_ofReal
        (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
        (𝕜 := ℂ) (f := g) hg_v
      have him := VectorMeasure.im_integral_ofReal
        (μ := (VectorMeasure.scalarMeasureOfReal ν.toSignedMeasure : ComplexMeasure X))
        (𝕜 := ℂ) (f := g) hg_v
      refine Complex.ext ?_ ?_
      · simpa [VectorMeasure.integral_mul_toSignedMeasure] using hre
      · simpa using him
    rw [hsplit, hofReal (fun x ↦ (φ (f x)).re) (by simpa using hint_φ.re),
      hofReal (fun x ↦ (φ (f x)).im) (by simpa using hint_φ.im)]
    simp
  rw [hre_int]
  calc ∫ x, (φ (f x)).re ∂ν
      ≤ ∫ _x, c ∂ν := integral_mono hint_φ.re (integrable_const c) fun x ↦ hc (f x) ⟨x, rfl⟩
    _ = c := by simp

end WeakAndPettisIntegral

end MeasureTheory
