module

public import PaperLib.Analysis.FunctionSpace.WeightedOscillation
public import PaperLib.Analysis.PDE.NonlocalHJB.ErgodicSolution
public import PaperLib.Analysis.PDE.NonlocalHJB.ViscositySolution
public import PaperLib.MeasureTheory.Measure.WeightedTotalVariation
public import PaperLib.Probability.LargeDeviations.ConvexSanov
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Hamiltonians, Mean-Field Couplings, and Nonlocal Mean Field Game Systems

This module provides reusable, universe-polymorphic definitions and foundational properties for
nonlocal Mean Field Game (MFG) systems driven by pure-jump Lévy operators on real Hilbert spaces:

1. **Hamiltonian growth, Lipschitz, convexity, and higher-regularity predicates**:
   `HasLinearGrowthHamiltonian`, `IsMomentumLipschitzHamiltonian`,
   `IsStateLipschitzHamiltonian`, `IsLocallyUniformlyConvexHamiltonian`, and
   `IsC3LocallyBoundedHamiltonian`, together with the smooth pseudo-Huber Hamiltonian
   `pseudoHuberHamiltonian` satisfying all five properties and the negative witness
   `not_hasLinearGrowthHamiltonian_norm_sq`.
2. **Mean-field coupling predicates and separable witness**: Lasry–Lions monotonicity
   (`IsLasryLionsMonotone`), bounded-Lipschitz continuity with respect to the
   Kantorovich–Rubinstein / bounded-Lipschitz metric (`IsBoundedLipschitzCoupling`), and weighted
   total variation Lipschitz regularity (`IsWeightedTVRegularCoupling`), together with the
   separable mean-field coupling `separableCoupling`, the smooth bounded test profile
   `invOneAddNormSq`, and the negative monotonicity witness
   `not_isLasryLionsMonotone_neg_separableCoupling_invOneAddNormSq`.
3. **Nonlocal Fokker–Planck duality solutions**: weak-$*$ continuous measure-valued curves
   (`IsWeakStarContinuousMeasureCurve`), evolutionary duality solutions
   (`IsNonlocalFokkerPlanckSolution`, `IsNonlocalFokkerPlanckProbSolution`), and stationary
   duality solutions (`IsNonlocalStationaryFokkerPlanckSolution`,
   `IsNonlocalStationaryFokkerPlanckProbSolution`).
4. **Evolutionary and stationary ergodic nonlocal MFG systems**:
   `IsNonlocalEvolutionaryMFGSolution` and `IsNonlocalErgodicMFGSolution`.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace NonlocalPDE

open MeasureTheory
open scoped ENNReal NNReal ContDiff

/-! ### Hamiltonian Predicates and Pseudo-Huber Witness -/

/-- A Hamiltonian `H : E → E → ℝ` has linear growth in momentum with constant `CH > 0` if
`|H(x, p)| ≤ CH (1 + ‖p‖)` for all `x, p ∈ E`. -/
def HasLinearGrowthHamiltonian {E : Type*} [NormedAddCommGroup E]
    (CH : ℝ) (H : E → E → ℝ) : Prop :=
  0 < CH ∧ ∀ x p : E, |H x p| ≤ CH * (1 + ‖p‖)

/-- Unfolding equality for `HasLinearGrowthHamiltonian`. -/
theorem hasLinearGrowthHamiltonian_def {E : Type*} [NormedAddCommGroup E]
    (CH : ℝ) (H : E → E → ℝ) :
    HasLinearGrowthHamiltonian CH H = (0 < CH ∧ ∀ x p : E, |H x p| ≤ CH * (1 + ‖p‖)) := by
  rfl

/-- Characterization of `HasLinearGrowthHamiltonian`. -/
@[simp]
theorem hasLinearGrowthHamiltonian_iff {E : Type*} [NormedAddCommGroup E]
    (CH : ℝ) (H : E → E → ℝ) :
    HasLinearGrowthHamiltonian CH H ↔ 0 < CH ∧ ∀ x p : E, |H x p| ≤ CH * (1 + ‖p‖) :=
  Iff.rfl

/-- A Hamiltonian `H : E → E → ℝ` is globally Lipschitz in momentum with constant `LH > 0` if
`|H(x, p) - H(x, q)| ≤ LH ‖p - q‖` for all `x, p, q ∈ E`. -/
def IsMomentumLipschitzHamiltonian {E : Type*} [NormedAddCommGroup E]
    (LH : ℝ) (H : E → E → ℝ) : Prop :=
  0 < LH ∧ ∀ x p q : E, |H x p - H x q| ≤ LH * ‖p - q‖

/-- Unfolding equality for `IsMomentumLipschitzHamiltonian`. -/
theorem isMomentumLipschitzHamiltonian_def {E : Type*} [NormedAddCommGroup E]
    (LH : ℝ) (H : E → E → ℝ) :
    IsMomentumLipschitzHamiltonian LH H =
      (0 < LH ∧ ∀ x p q : E, |H x p - H x q| ≤ LH * ‖p - q‖) := by
  rfl

/-- Characterization of `IsMomentumLipschitzHamiltonian`. -/
@[simp]
theorem isMomentumLipschitzHamiltonian_iff {E : Type*} [NormedAddCommGroup E]
    (LH : ℝ) (H : E → E → ℝ) :
    IsMomentumLipschitzHamiltonian LH H ↔
      0 < LH ∧ ∀ x p q : E, |H x p - H x q| ≤ LH * ‖p - q‖ :=
  Iff.rfl

/-- A Hamiltonian `H : E → E → ℝ` is locally Lipschitz in the state variable with linear
momentum growth constant `C > 0` if `|H(x, p) - H(y, p)| ≤ C (1 + ‖p‖) ‖x - y‖`. -/
def IsStateLipschitzHamiltonian {E : Type*} [NormedAddCommGroup E]
    (C : ℝ) (H : E → E → ℝ) : Prop :=
  0 < C ∧ ∀ x y p : E, |H x p - H y p| ≤ C * (1 + ‖p‖) * ‖x - y‖

/-- Unfolding equality for `IsStateLipschitzHamiltonian`. -/
theorem isStateLipschitzHamiltonian_def {E : Type*} [NormedAddCommGroup E]
    (C : ℝ) (H : E → E → ℝ) :
    IsStateLipschitzHamiltonian C H =
      (0 < C ∧ ∀ x y p : E, |H x p - H y p| ≤ C * (1 + ‖p‖) * ‖x - y‖) := by
  rfl

/-- Characterization of `IsStateLipschitzHamiltonian`. -/
@[simp]
theorem isStateLipschitzHamiltonian_iff {E : Type*} [NormedAddCommGroup E]
    (C : ℝ) (H : E → E → ℝ) :
    IsStateLipschitzHamiltonian C H ↔
      0 < C ∧ ∀ x y p : E, |H x p - H y p| ≤ C * (1 + ‖p‖) * ‖x - y‖ :=
  Iff.rfl

/-- A Hamiltonian `H : E → E → ℝ` is `C^2` and locally uniformly convex in momentum if on every
ball `‖p‖ ≤ K` (`K > 0`) there exist `0 < α_K, C_K` such that the momentum Hessian quadratic
form satisfies `α_K ‖ξ‖^2 ≤ ⟨D_pp H(x, p) ξ, ξ⟩ ≤ C_K ‖ξ‖^2`. -/
def IsLocallyUniformlyConvexHamiltonian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (H : E → E → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry H) ∧
    ∀ K : ℝ, 0 < K → ∃ αK CK : ℝ, 0 < αK ∧ 0 < CK ∧
      ∀ x p ξ : E, ‖p‖ ≤ K →
        αK * ‖ξ‖ ^ 2 ≤ inner ℝ (fderiv ℝ (fun q ↦ gradient (H x) q) p ξ) ξ ∧
        inner ℝ (fderiv ℝ (fun q ↦ gradient (H x) q) p ξ) ξ ≤ CK * ‖ξ‖ ^ 2

/-- Unfolding equality for `IsLocallyUniformlyConvexHamiltonian`. -/
theorem isLocallyUniformlyConvexHamiltonian_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (H : E → E → ℝ) :
    IsLocallyUniformlyConvexHamiltonian H =
      (ContDiff ℝ 2 (Function.uncurry H) ∧
        ∀ K : ℝ, 0 < K → ∃ αK CK : ℝ, 0 < αK ∧ 0 < CK ∧
          ∀ x p ξ : E, ‖p‖ ≤ K →
            αK * ‖ξ‖ ^ 2 ≤ inner ℝ (fderiv ℝ (fun q ↦ gradient (H x) q) p ξ) ξ ∧
            inner ℝ (fderiv ℝ (fun q ↦ gradient (H x) q) p ξ) ξ ≤ CK * ‖ξ‖ ^ 2) := by
  rfl

/-- Characterization of `IsLocallyUniformlyConvexHamiltonian`. -/
@[simp]
theorem isLocallyUniformlyConvexHamiltonian_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (H : E → E → ℝ) :
    IsLocallyUniformlyConvexHamiltonian H ↔
      ContDiff ℝ 2 (Function.uncurry H) ∧
        ∀ K : ℝ, 0 < K → ∃ αK CK : ℝ, 0 < αK ∧ 0 < CK ∧
          ∀ x p ξ : E, ‖p‖ ≤ K →
            αK * ‖ξ‖ ^ 2 ≤ inner ℝ (fderiv ℝ (fun q ↦ gradient (H x) q) p ξ) ξ ∧
            inner ℝ (fderiv ℝ (fun q ↦ gradient (H x) q) p ξ) ξ ≤ CK * ‖ξ‖ ^ 2 :=
  Iff.rfl

/-- A Hamiltonian `H : E → E → ℝ` is `C^3` with derivatives up to order `3` uniformly bounded on
every cylinder `E × B_R` (`R > 0`). -/
def IsC3LocallyBoundedHamiltonian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (H : E → E → ℝ) : Prop :=
  ContDiff ℝ 3 (Function.uncurry H) ∧
    ∀ R : ℝ, 0 < R → ∃ CR : ℝ, 0 < CR ∧
      ∀ x p : E, ‖p‖ < R → ∀ m : ℕ, m ≤ 3 →
        ‖iteratedFDeriv ℝ m (Function.uncurry H) (x, p)‖ ≤ CR

/-- Unfolding equality for `IsC3LocallyBoundedHamiltonian`. -/
theorem isC3LocallyBoundedHamiltonian_def {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (H : E → E → ℝ) :
    IsC3LocallyBoundedHamiltonian H =
      (ContDiff ℝ 3 (Function.uncurry H) ∧
        ∀ R : ℝ, 0 < R → ∃ CR : ℝ, 0 < CR ∧
          ∀ x p : E, ‖p‖ < R → ∀ m : ℕ, m ≤ 3 →
            ‖iteratedFDeriv ℝ m (Function.uncurry H) (x, p)‖ ≤ CR) := by
  rfl

/-- Characterization of `IsC3LocallyBoundedHamiltonian`. -/
@[simp]
theorem isC3LocallyBoundedHamiltonian_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (H : E → E → ℝ) :
    IsC3LocallyBoundedHamiltonian H ↔
      ContDiff ℝ 3 (Function.uncurry H) ∧
        ∀ R : ℝ, 0 < R → ∃ CR : ℝ, 0 < CR ∧
          ∀ x p : E, ‖p‖ < R → ∀ m : ℕ, m ≤ 3 →
            ‖iteratedFDeriv ℝ m (Function.uncurry H) (x, p)‖ ≤ CR :=
  Iff.rfl

/-- The smooth pseudo-Huber Hamiltonian `H(x, p) = √(1 + ‖p‖^2) - 1`. -/
noncomputable def pseudoHuberHamiltonian {E : Type*} [NormedAddCommGroup E] (_x p : E) : ℝ :=
  Real.sqrt (1 + ‖p‖ ^ 2) - 1

/-- Unfolding equality for `pseudoHuberHamiltonian`. -/
theorem pseudoHuberHamiltonian_def {E : Type*} [NormedAddCommGroup E] :
    pseudoHuberHamiltonian (E := E) = fun _ p ↦ Real.sqrt (1 + ‖p‖ ^ 2) - 1 := by
  rfl

/-- Pointwise evaluation of `pseudoHuberHamiltonian`. -/
@[simp]
theorem pseudoHuberHamiltonian_apply {E : Type*} [NormedAddCommGroup E] (x p : E) :
    pseudoHuberHamiltonian x p = Real.sqrt (1 + ‖p‖ ^ 2) - 1 := by
  rfl

/-- `pseudoHuberHamiltonian` satisfies linear growth with constant `1`. -/
theorem hasLinearGrowthHamiltonian_pseudoHuberHamiltonian {E : Type*} [NormedAddCommGroup E] :
    HasLinearGrowthHamiltonian 1 (pseudoHuberHamiltonian (E := E)) := by
  refine ⟨zero_lt_one, fun _ p ↦ ?_⟩
  have h1 : 1 ≤ Real.sqrt (1 + ‖p‖ ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p‖])
  have h2 : Real.sqrt (1 + ‖p‖ ^ 2) ≤ 1 + ‖p‖ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [norm_nonneg p]
  rw [pseudoHuberHamiltonian_apply, abs_of_nonneg (by linarith)]
  linarith

/-- `pseudoHuberHamiltonian` is globally `1`-Lipschitz in momentum. -/
theorem isMomentumLipschitzHamiltonian_pseudoHuberHamiltonian {E : Type*} [NormedAddCommGroup E] :
    IsMomentumLipschitzHamiltonian 1 (pseudoHuberHamiltonian (E := E)) := by
  refine ⟨zero_lt_one, fun _ p q ↦ ?_⟩
  simp only [pseudoHuberHamiltonian_apply, sub_sub_sub_cancel_right, one_mul]
  set sp := Real.sqrt (1 + ‖p‖ ^ 2)
  set sq := Real.sqrt (1 + ‖q‖ ^ 2)
  have hsp_nonneg : 0 ≤ sp := Real.sqrt_nonneg _
  have hsq_nonneg : 0 ≤ sq := Real.sqrt_nonneg _
  have hp_le_sp : ‖p‖ ≤ sp := by
    rw [← Real.sqrt_sq (norm_nonneg p)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hq_le_sq : ‖q‖ ≤ sq := by
    rw [← Real.sqrt_sq (norm_nonneg q)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsp_sq : sp ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq_sq : sq ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : (sp - sq) * (sp + sq) = (‖p‖ - ‖q‖) * (‖p‖ + ‖q‖) := by
    nlinarith
  have hsum_pos : 0 < sp + sq := by
    have : 1 ≤ sp :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p‖])
    linarith
  have habs_mul : |sp - sq| * (sp + sq) = |‖p‖ - ‖q‖| * (‖p‖ + ‖q‖) := by
    have h1 : |sp - sq| * (sp + sq) = |(sp - sq) * (sp + sq)| := by
      rw [abs_mul, abs_of_pos hsum_pos]
    have h2 : |‖p‖ - ‖q‖| * (‖p‖ + ‖q‖) = |(‖p‖ - ‖q‖) * (‖p‖ + ‖q‖)| := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg p) (norm_nonneg q))]
    rw [h1, h2, hprod]
  have hstep : |sp - sq| ≤ |‖p‖ - ‖q‖| := by
    nlinarith [abs_nonneg (sp - sq), abs_nonneg (‖p‖ - ‖q‖)]
  exact hstep.trans (abs_norm_sub_norm_le p q)

/-- `pseudoHuberHamiltonian` is state-independent, hence `x`-Lipschitz with constant `1`. -/
theorem isStateLipschitzHamiltonian_pseudoHuberHamiltonian {E : Type*} [NormedAddCommGroup E] :
    IsStateLipschitzHamiltonian 1 (pseudoHuberHamiltonian (E := E)) := by
  refine ⟨zero_lt_one, fun x y p ↦ ?_⟩
  simp only [pseudoHuberHamiltonian_apply, sub_self, abs_zero]
  positivity

private noncomputable def pseudoHuberMomentum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) : ℝ :=
  Real.sqrt (1 + inner ℝ p p) - 1

private theorem pseudoHuberHamiltonian_eq_uncurry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Function.uncurry (pseudoHuberHamiltonian (E := E)) =
      fun z : E × E ↦ pseudoHuberMomentum z.2 := by
  funext z
  simp [Function.uncurry, pseudoHuberMomentum]

private theorem contDiff_pseudoHuberMomentum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : WithTop ℕ∞) :
    ContDiff ℝ n (pseudoHuberMomentum (E := E)) := by
  have hbase : ContDiff ℝ n (fun p : E ↦ (1 : ℝ) + inner ℝ p p) :=
    contDiff_const.add (ContDiff.inner (𝕜 := ℝ) contDiff_id contDiff_id)
  have hpos : ∀ p : E, (1 : ℝ) + inner ℝ p p ≠ 0 := by
    intro p
    rw [real_inner_self_eq_norm_sq]
    positivity
  exact (hbase.sqrt hpos).sub contDiff_const

private theorem hasFDerivAt_pseudoHuberMomentum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : E) :
    HasFDerivAt (pseudoHuberMomentum (E := E))
      ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • innerSL ℝ p) p := by
  have hinner := HasFDerivAt.inner ℝ (hasFDerivAt_id p) (hasFDerivAt_id p)
  have h1 : HasFDerivAt (fun q : E ↦ (1 : ℝ) + inner ℝ q q) ((2 : ℝ) • innerSL ℝ p) p := by
    refine (hinner.const_add (1 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      id_eq, smul_eq_mul]
    rw [real_inner_comm v p]
    ring
  have hpos : (1 : ℝ) + inner ℝ p p ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  refine ((h1.sqrt hpos).sub_const (1 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [real_inner_self_eq_norm_sq]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < 1 + ‖p‖ ^ 2))]

private theorem gradient_pseudoHuberHamiltonian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x p : E) :
    gradient (pseudoHuberHamiltonian x) p = (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p := by
  have hfn : pseudoHuberHamiltonian x = pseudoHuberMomentum := by
    funext q
    simp [pseudoHuberMomentum]
  rw [hfn, (hasFDerivAt_pseudoHuberMomentum p).hasGradientAt.gradient, map_smul]
  congr 1
  exact (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl

private theorem hasFDerivAt_gradient_pseudoHuber {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x p : E) :
    HasFDerivAt (fun q ↦ gradient (pseudoHuberHamiltonian x) q)
      ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • ContinuousLinearMap.id ℝ E -
        ((Real.sqrt (1 + ‖p‖ ^ 2)) ^ 3)⁻¹ • (innerSL ℝ p).smulRight p) p := by
  have hfn : (fun q ↦ gradient (pseudoHuberHamiltonian x) q) =
      fun q ↦ (Real.sqrt (1 + inner ℝ q q))⁻¹ • q := by
    funext q
    rw [gradient_pseudoHuberHamiltonian, real_inner_self_eq_norm_sq]
  rw [hfn]
  have hinner := HasFDerivAt.inner ℝ (hasFDerivAt_id p) (hasFDerivAt_id p)
  have hbase : HasFDerivAt (fun q : E ↦ (1 : ℝ) + inner ℝ q q) ((2 : ℝ) • innerSL ℝ p) p := by
    refine (hinner.const_add (1 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      id_eq, smul_eq_mul]
    rw [real_inner_comm v p]
    ring
  have hpos_gt : 0 < (1 : ℝ) + inner ℝ p p := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  have hsqrt : HasFDerivAt (fun q : E ↦ Real.sqrt (1 + inner ℝ q q))
      ((Real.sqrt (1 + inner ℝ p p))⁻¹ • innerSL ℝ p) p := by
    refine (hbase.sqrt hpos_gt.ne').congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos_gt)]
  have hsqrt_ne : Real.sqrt (1 + inner ℝ p p) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hpos_gt)
  have hinv : HasFDerivAt (fun q : E ↦ (Real.sqrt (1 + inner ℝ q q))⁻¹)
      (-((Real.sqrt (1 + inner ℝ p p)) ^ 2)⁻¹ •
        ((Real.sqrt (1 + inner ℝ p p))⁻¹ • innerSL ℝ p)) p :=
    (hasDerivAt_inv hsqrt_ne).comp_hasFDerivAt p hsqrt
  have hsmul := hinv.smul (hasFDerivAt_id p)
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [real_inner_self_eq_norm_sq]
  simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    id_eq, smul_eq_mul]
  module

/-- `pseudoHuberHamiltonian` is `C^2` and locally uniformly convex in momentum. -/
theorem isLocallyUniformlyConvexHamiltonian_pseudoHuberHamiltonian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    IsLocallyUniformlyConvexHamiltonian (pseudoHuberHamiltonian (E := E)) := by
  refine ⟨?_, fun K hK ↦ ?_⟩
  · rw [pseudoHuberHamiltonian_eq_uncurry]
    exact (contDiff_pseudoHuberMomentum 2).comp contDiff_snd
  · set αK := ((Real.sqrt (1 + K ^ 2)) ^ 3)⁻¹
    have hsK_pos : 0 < Real.sqrt (1 + K ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨αK, 1, by positivity, zero_lt_one, fun x p ξ hp ↦ ?_⟩
    rw [(hasFDerivAt_gradient_pseudoHuber x p).fderiv]
    set s := Real.sqrt (1 + ‖p‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_ge_one : 1 ≤ s :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖p‖])
    have hs_le_sK : s ≤ Real.sqrt (1 + K ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [norm_nonneg p, sq_nonneg (K - ‖p‖)]
    have hs_sq : s ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hquad : inner ℝ ((s⁻¹ • ContinuousLinearMap.id ℝ E -
        (s ^ 3)⁻¹ • (innerSL ℝ p).smulRight p) ξ) ξ =
        s⁻¹ * ‖ξ‖ ^ 2 - (s ^ 3)⁻¹ * (inner ℝ p ξ) ^ 2 := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm ξ p]
      ring
    rw [hquad]
    have hcs : (inner ℝ p ξ) ^ 2 ≤ ‖p‖ ^ 2 * ‖ξ‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm p ξ
      rw [← abs_of_nonneg (mul_nonneg (norm_nonneg p) (norm_nonneg ξ))] at h1
      have h2 := sq_le_sq.mpr h1
      linarith [mul_pow ‖p‖ ‖ξ‖ 2]
    have hlow_step : (s ^ 3)⁻¹ * ‖ξ‖ ^ 2 ≤ s⁻¹ * ‖ξ‖ ^ 2 - (s ^ 3)⁻¹ * (inner ℝ p ξ) ^ 2 := by
      have h1 : (s ^ 3)⁻¹ * (inner ℝ p ξ) ^ 2 ≤ (s ^ 3)⁻¹ * (‖p‖ ^ 2 * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      have hid : s⁻¹ * ‖ξ‖ ^ 2 - (s ^ 3)⁻¹ * (‖p‖ ^ 2 * ‖ξ‖ ^ 2) = (s ^ 3)⁻¹ * ‖ξ‖ ^ 2 := by
        field_simp [hs_pos.ne']
        nlinarith [hs_sq]
      linarith
    have hα_le : αK ≤ (s ^ 3)⁻¹ := by
      exact inv_anti₀ (pow_pos hs_pos 3) (pow_le_pow_left₀ hs_pos.le hs_le_sK 3)
    have hup_step : s⁻¹ * ‖ξ‖ ^ 2 - (s ^ 3)⁻¹ * (inner ℝ p ξ) ^ 2 ≤ 1 * ‖ξ‖ ^ 2 := by
      have h1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge_one
      have h2 : 0 ≤ (s ^ 3)⁻¹ * (inner ℝ p ξ) ^ 2 := by positivity
      nlinarith [sq_nonneg ‖ξ‖]
    exact ⟨(mul_le_mul_of_nonneg_right hα_le (sq_nonneg ‖ξ‖)).trans hlow_step, hup_step⟩

/-- On any proper Hilbert space `E` (such as `ℝ^d`), `pseudoHuberHamiltonian` is `C^3` with
derivatives up to order `3` uniformly bounded on every cylinder `E × B_R`. -/
theorem isC3LocallyBoundedHamiltonian_pseudoHuberHamiltonian {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] :
    IsC3LocallyBoundedHamiltonian (pseudoHuberHamiltonian (E := E)) := by
  have hC3 : ContDiff ℝ 3 (Function.uncurry (pseudoHuberHamiltonian (E := E))) := by
    rw [pseudoHuberHamiltonian_eq_uncurry]
    exact (contDiff_pseudoHuberMomentum 3).comp contDiff_snd
  refine ⟨hC3, fun R hR ↦ ?_⟩
  have hC3_mom : ContDiff ℝ 3 (pseudoHuberMomentum (E := E)) := contDiff_pseudoHuberMomentum 3
  have hbound_m : ∀ m : ℕ, m ≤ 3 →
      ∃ Bm : ℝ, 0 ≤ Bm ∧ ∀ p ∈ Metric.closedBall (0 : E) R,
        ‖iteratedFDeriv ℝ m (pseudoHuberMomentum (E := E)) p‖ ≤ Bm := by
    intro m hm
    have hcont : Continuous (fun p : E ↦ ‖iteratedFDeriv ℝ m (pseudoHuberMomentum (E := E)) p‖) :=
      (hC3_mom.continuous_iteratedFDeriv (by exact_mod_cast hm)).norm
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun p hp ↦ ?_⟩
    have h1 := hB p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨B0, hB0, h0⟩ := hbound_m 0 (by omega)
  obtain ⟨B1, hB1, h1⟩ := hbound_m 1 (by omega)
  obtain ⟨B2, hB2, h2⟩ := hbound_m 2 (by omega)
  obtain ⟨B3, hB3, h3⟩ := hbound_m 3 (by omega)
  refine ⟨B0 + B1 + B2 + B3 + 1, by linarith, fun x p hp m hm ↦ ?_⟩
  have hp_mem : p ∈ Metric.closedBall (0 : E) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hp.le
  have hiter : iteratedFDeriv ℝ m (Function.uncurry (pseudoHuberHamiltonian (E := E))) (x, p) =
      (iteratedFDeriv ℝ m (pseudoHuberMomentum (E := E)) p).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.snd ℝ E E) := by
    rw [pseudoHuberHamiltonian_eq_uncurry]
    have hCm : ContDiff ℝ m (pseudoHuberMomentum (E := E)) :=
      hC3_mom.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr hm))
    exact (ContinuousLinearMap.snd ℝ E E).iteratedFDeriv_comp_right hCm (x, p) le_rfl
  rw [hiter]
  have hcomp_le : ‖(iteratedFDeriv ℝ m (pseudoHuberMomentum (E := E)) p).compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.snd ℝ E E)‖ ≤
      ‖iteratedFDeriv ℝ m (pseudoHuberMomentum (E := E)) p‖ *
        ∏ _i : Fin m, ‖ContinuousLinearMap.snd ℝ E E‖ :=
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have hsnd_le : ‖ContinuousLinearMap.snd ℝ E E‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z ↦ ?_)
    simpa using norm_snd_le z
  have hprod_le : ∏ _i : Fin m, ‖ContinuousLinearMap.snd ℝ E E‖ ≤ 1 := by
    have hall : ∀ n : ℕ, ∏ _i : Fin n, ‖ContinuousLinearMap.snd ℝ E E‖ ≤ 1 := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Fin.prod_univ_succ]
        calc
          ‖ContinuousLinearMap.snd ℝ E E‖ * ∏ _i : Fin k, ‖ContinuousLinearMap.snd ℝ E E‖
            ≤ 1 * 1 := mul_le_mul hsnd_le ih (by positivity) zero_le_one
          _ = 1 := mul_one 1
    exact hall m
  have hnorm_le : ‖iteratedFDeriv ℝ m (pseudoHuberMomentum (E :=
    E)) p‖ ≤ B0 + B1 + B2 + B3 + 1 := by
    interval_cases m
    · linarith [h0 p hp_mem]
    · linarith [h1 p hp_mem]
    · linarith [h2 p hp_mem]
    · linarith [h3 p hp_mem]
  calc
    ‖(iteratedFDeriv ℝ m (pseudoHuberMomentum (E := E)) p).compContinuousLinearMap
        (fun _ ↦ ContinuousLinearMap.snd ℝ E E)‖
      ≤ ‖iteratedFDeriv ℝ m (pseudoHuberMomentum (E := E)) p‖ *
          ∏ _i : Fin m, ‖ContinuousLinearMap.snd ℝ E E‖ := hcomp_le
    _ ≤ ‖iteratedFDeriv ℝ m (pseudoHuberMomentum (E := E)) p‖ * 1 :=
        mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ m (pseudoHuberMomentum (E := E)) p‖ := mul_one _
    _ ≤ B0 + B1 + B2 + B3 + 1 := hnorm_le

/-- Negative sharpness witness: the quadratic Hamiltonian `H(x, p) = ‖p‖^2` on any nontrivial
normed space does not satisfy linear growth in momentum. -/
theorem not_hasLinearGrowthHamiltonian_norm_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (CH : ℝ) :
    ¬ HasLinearGrowthHamiltonian CH (fun _ p : E ↦ ‖p‖ ^ 2) := by
  rintro ⟨hCH, hbound⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set t : ℝ := (2 * CH + 1) / ‖v‖
  have ht_pos : 0 < t := div_pos (by linarith) hv_pos
  have hnorm : ‖t • v‖ = 2 * CH + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hv_pos.ne']
  have h := hbound 0 (t • v)
  rw [hnorm, abs_of_nonneg (sq_nonneg _)] at h
  nlinarith

/-! ### Mean-Field Coupling Predicates -/

/-- A coupling cost `F : E → 𝒫(E) → ℝ` is Lasry–Lions monotone if
`∫_E (F(x, m₁) - F(x, m₂)) d(m₁ - m₂)(x) ≥ 0` for all `m₁, m₂ ∈ 𝒫(E)`. -/
def IsLasryLionsMonotone {E : Type*} [MeasurableSpace E]
    (F : E → ProbabilityMeasure E → ℝ) : Prop :=
  ∀ m₁ m₂ : ProbabilityMeasure E,
    0 ≤ (SignedMeasure.diffOfProb m₁ m₂).signedIntegral (fun x ↦ F x m₁ - F x m₂)

/-- Unfolding equality for `IsLasryLionsMonotone`. -/
theorem isLasryLionsMonotone_def {E : Type*} [MeasurableSpace E]
    (F : E → ProbabilityMeasure E → ℝ) :
    IsLasryLionsMonotone F =
      (∀ m₁ m₂ : ProbabilityMeasure E,
        0 ≤ (SignedMeasure.diffOfProb m₁ m₂).signedIntegral (fun x ↦ F x m₁ - F x m₂)) := by
  rfl

/-- Characterization of `IsLasryLionsMonotone`. -/
@[simp]
theorem isLasryLionsMonotone_iff {E : Type*} [MeasurableSpace E]
    (F : E → ProbabilityMeasure E → ℝ) :
    IsLasryLionsMonotone F ↔
      ∀ m₁ m₂ : ProbabilityMeasure E,
        0 ≤ (SignedMeasure.diffOfProb m₁ m₂).signedIntegral (fun x ↦ F x m₁ - F x m₂) :=
  Iff.rfl

/-- The zero coupling `F(x, μ) = 0` is Lasry–Lions monotone. -/
theorem isLasryLionsMonotone_zero {E : Type*} [MeasurableSpace E] :
    IsLasryLionsMonotone (fun (_ : E) (_ : ProbabilityMeasure E) ↦ (0 : ℝ)) := by
  intro m₁ m₂
  simp

/-- A coupling cost `F : E → 𝒫(E) → ℝ` is bounded and globally Lipschitz with respect to the
metric distance plus the bounded-Lipschitz metric `d₀` on `𝒫(E)` with constant `CF > 0`. -/
def IsBoundedLipschitzCoupling {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (CF : ℝ) (F : E → ProbabilityMeasure E → ℝ) : Prop :=
  0 < CF ∧ ∀ (x y : E) (μ ν : ProbabilityMeasure E),
    |F x μ| + |F x μ - F y ν| / (dist x y + ProbabilityMeasure.boundedLipschitzDist μ ν) ≤ CF

/-- Unfolding equality for `IsBoundedLipschitzCoupling`. -/
theorem isBoundedLipschitzCoupling_def {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (CF : ℝ) (F : E → ProbabilityMeasure E → ℝ) :
    IsBoundedLipschitzCoupling CF F =
      (0 < CF ∧ ∀ (x y : E) (μ ν : ProbabilityMeasure E),
        |F x μ| +
          |F x μ - F y ν| / (dist x y + ProbabilityMeasure.boundedLipschitzDist μ ν) ≤ CF) := by
  rfl

/-- Characterization of `IsBoundedLipschitzCoupling`. -/
@[simp]
theorem isBoundedLipschitzCoupling_iff {E : Type*} [MetricSpace E] [MeasurableSpace E]
    (CF : ℝ) (F : E → ProbabilityMeasure E → ℝ) :
    IsBoundedLipschitzCoupling CF F ↔
      0 < CF ∧ ∀ (x y : E) (μ ν : ProbabilityMeasure E),
        |F x μ| +
          |F x μ - F y ν| / (dist x y + ProbabilityMeasure.boundedLipschitzDist μ ν) ≤ CF :=
  Iff.rfl

/-- Uniform sup bound implied by `IsBoundedLipschitzCoupling`. -/
theorem IsBoundedLipschitzCoupling.abs_le {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {CF : ℝ} {F : E → ProbabilityMeasure E → ℝ}
    (hF : IsBoundedLipschitzCoupling CF F) (x : E) (μ : ProbabilityMeasure E) :
    |F x μ| ≤ CF := by
  have h := hF.2 x x μ μ
  simp only [dist_self, ProbabilityMeasure.boundedLipschitzDist_self, add_zero, sub_self, abs_zero,
    zero_div] at h
  exact h

/-- Joint Lipschitz bound implied by `IsBoundedLipschitzCoupling`. -/
theorem IsBoundedLipschitzCoupling.abs_sub_le {E : Type*} [MetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {CF : ℝ} {F : E → ProbabilityMeasure E → ℝ}
    (hF : IsBoundedLipschitzCoupling CF F) (x y : E) (μ ν : ProbabilityMeasure E) :
    |F x μ - F y ν| ≤ CF * (dist x y + ProbabilityMeasure.boundedLipschitzDist μ ν) := by
  set d := dist x y + ProbabilityMeasure.boundedLipschitzDist μ ν
  have hd_nonneg : 0 ≤ d :=
    add_nonneg dist_nonneg (ProbabilityMeasure.boundedLipschitzDist_nonneg μ ν)
  rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
  · have hdist0 : dist x y = 0 := by
      linarith [dist_nonneg (x := x) (y := y),
        ProbabilityMeasure.boundedLipschitzDist_nonneg μ ν]
    have hbl0 : ProbabilityMeasure.boundedLipschitzDist μ ν = 0 := by
      linarith [dist_nonneg (x := x) (y := y),
        ProbabilityMeasure.boundedLipschitzDist_nonneg μ ν]
    have hxy : x = y := dist_eq_zero.mp hdist0
    have hμν : μ = ν := (ProbabilityMeasure.boundedLipschitzDist_eq_zero_iff μ ν).mp hbl0
    subst hxy
    subst hμν
    simp [d]
  · have h := hF.2 x y μ ν
    have hdiv : |F x μ - F y ν| / d ≤ CF := by
      linarith [abs_nonneg (F x μ)]
    exact (div_le_iff₀ hd_pos).mp hdiv

/-- The zero coupling `F(x, μ) = 0` is bounded and Lipschitz for any `CF > 0`. -/
theorem isBoundedLipschitzCoupling_zero {E : Type*} [MetricSpace E] [MeasurableSpace E]
    {CF : ℝ} (hCF : 0 < CF) :
    IsBoundedLipschitzCoupling CF (fun (_ : E) (_ : ProbabilityMeasure E) ↦ (0 : ℝ)) := by
  refine ⟨hCF, fun _ _ _ _ ↦ ?_⟩
  simpa using hCF.le

/-- Weighted oscillation and gradient Lipschitz regularity of `F : E → 𝒫(E) → ℝ` with respect to
the `⟨x⟩^k`-weighted total variation norm of `m - ν`, requiring spatial differentiability of
`x ↦ F(x, m)` and boundedness of both weighted norms whenever `m - ν` has finite `k`-moment. -/
def IsWeightedTVRegularCoupling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (k C : ℝ) (F : E → ProbabilityMeasure E → ℝ) : Prop :=
  0 < C ∧ (∀ m : ProbabilityMeasure E, Differentiable ℝ (fun x ↦ F x m)) ∧
    ∀ m ν : ProbabilityMeasure E,
      (SignedMeasure.diffOfProb m ν).HasFiniteBracketMoment k →
      WeightedFunctionSpace.HasWeightedOscBound
        (WeightedFunctionSpace.japaneseWeight k) (fun x ↦ F x m - F x ν) ∧
      WeightedFunctionSpace.HasWeightedSupBound
        (WeightedFunctionSpace.japaneseWeight (-k))
        (fun x ↦ gradient (fun y ↦ F y m) x - gradient (fun y ↦ F y ν) x) ∧
      WeightedFunctionSpace.weightedOscSeminorm
        (WeightedFunctionSpace.japaneseWeight k) (fun x ↦ F x m - F x ν) +
      WeightedFunctionSpace.weightedSupNorm
        (WeightedFunctionSpace.japaneseWeight (-k))
        (fun x ↦ gradient (fun y ↦ F y m) x - gradient (fun y ↦ F y ν) x) ≤
        C * (SignedMeasure.diffOfProb m ν).weightedTVNorm
          (WeightedFunctionSpace.japaneseWeight k)

/-- Unfolding equality for `IsWeightedTVRegularCoupling`. -/
theorem isWeightedTVRegularCoupling_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (k C : ℝ) (F : E → ProbabilityMeasure E → ℝ) :
    IsWeightedTVRegularCoupling k C F =
      (0 < C ∧ (∀ m : ProbabilityMeasure E, Differentiable ℝ (fun x ↦ F x m)) ∧
        ∀ m ν : ProbabilityMeasure E,
          (SignedMeasure.diffOfProb m ν).HasFiniteBracketMoment k →
          WeightedFunctionSpace.HasWeightedOscBound
            (WeightedFunctionSpace.japaneseWeight k) (fun x ↦ F x m - F x ν) ∧
          WeightedFunctionSpace.HasWeightedSupBound
            (WeightedFunctionSpace.japaneseWeight (-k))
            (fun x ↦ gradient (fun y ↦ F y m) x - gradient (fun y ↦ F y ν) x) ∧
          WeightedFunctionSpace.weightedOscSeminorm
            (WeightedFunctionSpace.japaneseWeight k) (fun x ↦ F x m - F x ν) +
          WeightedFunctionSpace.weightedSupNorm
            (WeightedFunctionSpace.japaneseWeight (-k))
            (fun x ↦ gradient (fun y ↦ F y m) x - gradient (fun y ↦ F y ν) x) ≤
            C * (SignedMeasure.diffOfProb m ν).weightedTVNorm
              (WeightedFunctionSpace.japaneseWeight k)) := by
  rfl

/-- Characterization of `IsWeightedTVRegularCoupling`. -/
@[simp]
theorem isWeightedTVRegularCoupling_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (k C : ℝ) (F : E → ProbabilityMeasure E → ℝ) :
    IsWeightedTVRegularCoupling k C F ↔
      0 < C ∧ (∀ m : ProbabilityMeasure E, Differentiable ℝ (fun x ↦ F x m)) ∧
        ∀ m ν : ProbabilityMeasure E,
          (SignedMeasure.diffOfProb m ν).HasFiniteBracketMoment k →
          WeightedFunctionSpace.HasWeightedOscBound
            (WeightedFunctionSpace.japaneseWeight k) (fun x ↦ F x m - F x ν) ∧
          WeightedFunctionSpace.HasWeightedSupBound
            (WeightedFunctionSpace.japaneseWeight (-k))
            (fun x ↦ gradient (fun y ↦ F y m) x - gradient (fun y ↦ F y ν) x) ∧
          WeightedFunctionSpace.weightedOscSeminorm
            (WeightedFunctionSpace.japaneseWeight k) (fun x ↦ F x m - F x ν) +
          WeightedFunctionSpace.weightedSupNorm
            (WeightedFunctionSpace.japaneseWeight (-k))
            (fun x ↦ gradient (fun y ↦ F y m) x - gradient (fun y ↦ F y ν) x) ≤
            C * (SignedMeasure.diffOfProb m ν).weightedTVNorm
              (WeightedFunctionSpace.japaneseWeight k) :=
  Iff.rfl

/-- The zero coupling `F(x, μ) = 0` satisfies `IsWeightedTVRegularCoupling k C` for any `k` and
`C > 0`. -/
theorem isWeightedTVRegularCoupling_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (k : ℝ) {C : ℝ} (hC : 0 < C) :
    IsWeightedTVRegularCoupling k C (fun (_ : E) (_ : ProbabilityMeasure E) ↦ (0 : ℝ)) := by
  refine ⟨hC, fun _ ↦ differentiable_const (0 : ℝ), fun m ν _ ↦ ?_⟩
  have hosc0 : WeightedFunctionSpace.weightedOscSeminorm
      (WeightedFunctionSpace.japaneseWeight k) (fun _ : E ↦ (0 : ℝ)) = 0 :=
    WeightedFunctionSpace.weightedOscSeminorm_const _ 0
  refine ⟨?_, ?_, ?_⟩
  · refine WeightedFunctionSpace.hasWeightedOscBound_of_forall_le
      (WeightedFunctionSpace.japaneseWeight_pos k) (M := 0) (fun x y ↦ ?_)
    simp
  · refine WeightedFunctionSpace.hasWeightedSupBound_of_forall_le (M := 0) (fun x ↦ ?_)
    simp
  · simp only [sub_self]
    rw [hosc0, show (fun _ : E ↦ (0 : E)) = (0 : E → E) from rfl,
      WeightedFunctionSpace.weightedSupNorm_zero, add_zero]
    exact mul_nonneg hC.le
      (SignedMeasure.weightedTVNorm_nonneg
        (fun x ↦ (WeightedFunctionSpace.japaneseWeight_pos k x).le) _)

/-! ### Separable Mean-Field Couplings and Smooth Non-Zero Witness -/

/-- Separable rank-one mean-field coupling `F(x, μ) = φ(x) ∫_E φ(y) dμ(y)`. -/
noncomputable def separableCoupling {E : Type*} [MeasurableSpace E]
    (φ : E → ℝ) (x : E) (μ : ProbabilityMeasure E) : ℝ :=
  φ x * ∫ y, φ y ∂(μ : Measure E)

/-- Unfolding equality for `separableCoupling`. -/
theorem separableCoupling_def {E : Type*} [MeasurableSpace E] (φ : E → ℝ) :
    separableCoupling φ = fun x (μ : ProbabilityMeasure E) ↦ φ x * ∫ y, φ y ∂(μ : Measure E) := by
  rfl

/-- Pointwise evaluation of `separableCoupling`. -/
@[simp]
theorem separableCoupling_apply {E : Type*} [MeasurableSpace E]
    (φ : E → ℝ) (x : E) (μ : ProbabilityMeasure E) :
    separableCoupling φ x μ = φ x * ∫ y, φ y ∂(μ : Measure E) := by
  rfl

/-- Every bounded measurable separable coupling `F(x, μ) = φ(x) ∫ φ dμ` is Lasry–Lions
monotone. -/
theorem isLasryLionsMonotone_separableCoupling {E : Type*} [MeasurableSpace E]
    {φ : E → ℝ} (hφ_meas : Measurable φ) (hφ_bdd : ∃ M : ℝ, ∀ x, |φ x| ≤ M) :
    IsLasryLionsMonotone (separableCoupling φ) := by
  obtain ⟨M, hM⟩ := hφ_bdd
  intro m₁ m₂
  set I₁ : ℝ := ∫ y, φ y ∂(m₁ : Measure E)
  set I₂ : ℝ := ∫ y, φ y ∂(m₂ : Measure E)
  have hint₁ : Integrable φ (m₁ : Measure E) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hint₂ : Integrable φ (m₂ : Measure E) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hfun : (fun x ↦ separableCoupling φ x m₁ - separableCoupling φ x m₂) =
      fun x ↦ (I₁ - I₂) * φ x := by
    funext x
    simp only [separableCoupling_apply]
    change φ x * I₁ - φ x * I₂ = (I₁ - I₂) * φ x
    ring
  rw [hfun, SignedMeasure.signedIntegral_smul_fun,
    SignedMeasure.signedIntegral_diffOfProb m₁ m₂ hint₁ hint₂]
  change 0 ≤ (I₁ - I₂) * (I₁ - I₂)
  rw [← sq]
  exact sq_nonneg (I₁ - I₂)

/-- If `φ : E → ℝ` is bounded by `M > 0` and globally `L`-Lipschitz (`L > 0`), then
`separableCoupling φ` satisfies `IsBoundedLipschitzCoupling` with constant
`M ^ 2 + M * max M L + 1`. -/
theorem isBoundedLipschitzCoupling_separableCoupling {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {φ : E → ℝ} {M : ℝ} {L : ℝ≥0}
    (hM : 0 < M) (hφ_bdd : ∀ x, |φ x| ≤ M) (hφ_lip : LipschitzWith L φ) :
    IsBoundedLipschitzCoupling (M ^ 2 + M * max M (L : ℝ) + 1) (separableCoupling φ) := by
  set K : ℝ := max M (L : ℝ)
  have hK_pos : 0 < K := lt_of_lt_of_le hM (le_max_left M (L : ℝ))
  have hM_le_K : M ≤ K := le_max_left M (L : ℝ)
  have hL_le_K : (L : ℝ) ≤ K := le_max_right M (L : ℝ)
  have hφ_cont : Continuous φ := hφ_lip.continuous
  refine ⟨by positivity, fun x y μ ν ↦ ?_⟩
  have hF_bound : |separableCoupling φ x μ| ≤ M ^ 2 := by
    rw [separableCoupling_apply, abs_mul]
    have hint_bound : |∫ z, φ z ∂(μ : Measure E)| ≤ M := by
      have hint : Integrable φ (μ : Measure E) :=
        Integrable.of_bound hφ_cont.aestronglyMeasurable M
          (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hφ_bdd z)
      calc
        |∫ z, φ z ∂(μ : Measure E)|
          ≤ ∫ z, |φ z| ∂(μ : Measure E) := abs_integral_le_integral_abs
        _ ≤ ∫ _z, M ∂(μ : Measure E) :=
            integral_mono hint.abs (integrable_const M) hφ_bdd
        _ = M := by simp
    calc
      |φ x| * |∫ z, φ z ∂(μ : Measure E)|
        ≤ M * M := mul_le_mul (hφ_bdd x) hint_bound (abs_nonneg _) hM.le
      _ = M ^ 2 := by ring
  set d := dist x y + ProbabilityMeasure.boundedLipschitzDist μ ν
  have hd_nonneg : 0 ≤ d :=
    add_nonneg dist_nonneg (ProbabilityMeasure.boundedLipschitzDist_nonneg μ ν)
  have hdiff_bound : |separableCoupling φ x μ - separableCoupling φ y ν| / d ≤ M * K + 1 := by
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · have h0 : d = 0 := hd0.symm
      rw [h0, div_zero]
      positivity
    · have hψ_lip : LipschitzWith 1 (fun z ↦ K⁻¹ * φ z) := by
        refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hK_pos)]
        have hstep : |φ a - φ b| ≤ (L : ℝ) * dist a b := by
          simpa [Real.dist_eq] using hφ_lip.dist_le_mul a b
        have hstepK : |φ a - φ b| ≤ K * dist a b :=
          hstep.trans (mul_le_mul_of_nonneg_right hL_le_K dist_nonneg)
        calc
          K⁻¹ * |φ a - φ b| ≤ K⁻¹ * (K * dist a b) :=
              mul_le_mul_of_nonneg_left hstepK (inv_pos.mpr hK_pos).le
          _ = dist a b := by field_simp [hK_pos.ne']
      have hψ_bdd : ∀ z, ‖K⁻¹ * φ z‖ ≤ 1 := fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hK_pos)]
        calc
          K⁻¹ * |φ z| ≤ K⁻¹ * M := mul_le_mul_of_nonneg_left (hφ_bdd z) (inv_pos.mpr hK_pos).le
          _ ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left hM_le_K (inv_pos.mpr hK_pos).le
          _ = 1 := inv_mul_cancel₀ hK_pos.ne'
      have hed :
          ENNReal.ofReal |∫ z, K⁻¹ * φ z ∂(μ : Measure E) - ∫ z, K⁻¹ * φ z ∂(ν : Measure E)| ≤
            μ.boundedLipschitzEDist ν := by
        rw [ProbabilityMeasure.boundedLipschitzEDist_def]
        exact le_iSup_of_le (fun z ↦ K⁻¹ * φ z)
          (le_iSup_of_le hψ_lip (le_iSup_of_le hψ_bdd le_rfl))
      have hψ_int :
          |∫ z, K⁻¹ * φ z ∂(μ : Measure E) - ∫ z, K⁻¹ * φ z ∂(ν : Measure E)| ≤
            μ.boundedLipschitzDist ν := by
        rw [ProbabilityMeasure.boundedLipschitzDist_def]
        have htoReal :
            (ENNReal.ofReal
              |∫ z, K⁻¹ * φ z ∂(μ : Measure E) - ∫ z, K⁻¹ * φ z ∂(ν : Measure E)|).toReal ≤
              (μ.boundedLipschitzEDist ν).toReal :=
          ENNReal.toReal_mono (ProbabilityMeasure.boundedLipschitzEDist_ne_top μ ν) hed
        simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using htoReal
      have hI_diff :
          |∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)| ≤
            K * μ.boundedLipschitzDist ν := by
        have hmul :
            |∫ z, K⁻¹ * φ z ∂(μ : Measure E) - ∫ z, K⁻¹ * φ z ∂(ν : Measure E)| =
              K⁻¹ * |∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)| := by
          rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
            abs_of_pos (inv_pos.mpr hK_pos)]
        rw [hmul] at hψ_int
        have hmulK := mul_le_mul_of_nonneg_left hψ_int hK_pos.le
        simpa [mul_assoc, hK_pos.ne'] using hmulK
      have hν_int : Integrable φ (ν : Measure E) :=
        Integrable.of_bound hφ_cont.aestronglyMeasurable M
          (Filter.Eventually.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hφ_bdd z)
      have hν_bound : |∫ z, φ z ∂(ν : Measure E)| ≤ M := by
        calc
          |∫ z, φ z ∂(ν : Measure E)|
            ≤ ∫ z, |φ z| ∂(ν : Measure E) := abs_integral_le_integral_abs
          _ ≤ ∫ _z, M ∂(ν : Measure E) :=
              integral_mono hν_int.abs (integrable_const M) hφ_bdd
          _ = M := by simp
      have hφ_xy : |φ x - φ y| ≤ K * dist x y := by
        have hstep : |φ x - φ y| ≤ (L : ℝ) * dist x y := by
          simpa [Real.dist_eq] using hφ_lip.dist_le_mul x y
        exact hstep.trans (mul_le_mul_of_nonneg_right hL_le_K dist_nonneg)
      have hsep_diff :
          |separableCoupling φ x μ - separableCoupling φ y ν| ≤ (M * K + 1) * d := by
        have hdecomp :
            separableCoupling φ x μ - separableCoupling φ y ν =
              φ x * (∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)) +
                (φ x - φ y) * ∫ z, φ z ∂(ν : Measure E) := by
          simp only [separableCoupling_apply]
          ring
        rw [hdecomp]
        calc
          |φ x * (∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)) +
              (φ x - φ y) * ∫ z, φ z ∂(ν : Measure E)|
            ≤ |φ x| * |∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)| +
                |φ x - φ y| * |∫ z, φ z ∂(ν : Measure E)| := by
              simpa [abs_mul] using
                abs_add_le (φ x * (∫ z, φ z ∂(μ : Measure E) - ∫ z, φ z ∂(ν : Measure E)))
                  ((φ x - φ y) * ∫ z, φ z ∂(ν : Measure E))
          _ ≤ M * (K * μ.boundedLipschitzDist ν) + (K * dist x y) * M :=
              add_le_add
                (mul_le_mul (hφ_bdd x) hI_diff (abs_nonneg _) hM.le)
                (mul_le_mul hφ_xy hν_bound (abs_nonneg _) (mul_nonneg hK_pos.le dist_nonneg))
          _ = (M * K) * d := by
              simp only [d]
              ring
          _ ≤ (M * K + 1) * d :=
              mul_le_mul_of_nonneg_right (by linarith) hd_nonneg
      exact (div_le_iff₀ hd_pos).mpr hsep_diff
  linarith

/-- If `φ : E → ℝ` is differentiable with `|φ x| ≤ M` (`M ≥ 0`) and `‖gradient φ x‖ ≤ G`
(`G ≥ 0`), then for any `k ≥ 0`, `separableCoupling φ` is `IsWeightedTVRegularCoupling` with
constant `M ^ 2 + M * G + 1`. -/
theorem isWeightedTVRegularCoupling_separableCoupling {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {φ : E → ℝ} {M G k : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G) (hk : 0 ≤ k)
    (hφ_diff : Differentiable ℝ φ) (hφ_bdd : ∀ x, |φ x| ≤ M)
    (hφ_grad : ∀ x, ‖gradient φ x‖ ≤ G) :
    IsWeightedTVRegularCoupling k (M ^ 2 + M * G + 1) (separableCoupling φ) := by
  have hφ_cont : Continuous φ := hφ_diff.continuous
  refine ⟨by positivity, ?_, fun m ν hmν ↦ ?_⟩
  · intro μ
    simpa [separableCoupling_def, mul_comm] using
      hφ_diff.mul_const (∫ y, φ y ∂(μ : Measure E))
  · set Δ : ℝ := ∫ y, φ y ∂(m : Measure E) - ∫ y, φ y ∂(ν : Measure E)
    have hint_m : Integrable φ (m : Measure E) :=
      Integrable.of_bound hφ_cont.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hφ_bdd y)
    have hint_ν : Integrable φ (ν : Measure E) :=
      Integrable.of_bound hφ_cont.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hφ_bdd y)
    have hΔ_eq : (SignedMeasure.diffOfProb m ν).signedIntegral φ = Δ :=
      SignedMeasure.signedIntegral_diffOfProb m ν hint_m hint_ν
    have hmν_w : (SignedMeasure.diffOfProb m ν).HasFiniteWeight
        (WeightedFunctionSpace.japaneseWeight k) := by
      rw [SignedMeasure.hasFiniteWeight_iff]
      simpa [SignedMeasure.hasFiniteBracketMoment_iff, WeightedFunctionSpace.japaneseWeight_def]
        using hmν
    have hΔ_bound : |Δ| ≤
        M * (SignedMeasure.diffOfProb m ν).weightedTVNorm
          (WeightedFunctionSpace.japaneseWeight k) := by
      rw [← hΔ_eq]
      refine SignedMeasure.abs_signedIntegral_le_mul_weightedTVNorm
        hφ_cont.aestronglyMeasurable (fun x ↦ ?_) hmν_w
      calc
        |φ x| ≤ M := hφ_bdd x
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * WeightedFunctionSpace.japaneseWeight k x :=
            mul_le_mul_of_nonneg_left (WeightedFunctionSpace.one_le_japaneseWeight hk x) hM
    have hdiff_pt : ∀ x : E,
        separableCoupling φ x m - separableCoupling φ x ν = Δ * φ x := by
      intro x
      simp only [separableCoupling_apply]
      change _ = (∫ y, φ y ∂(m : Measure E) - ∫ y, φ y ∂(ν : Measure E)) * φ x
      ring
    have hosc_point : ∀ x y : E,
        |(separableCoupling φ x m - separableCoupling φ x ν) -
          (separableCoupling φ y m - separableCoupling φ y ν)| ≤
          (M * |Δ|) * (WeightedFunctionSpace.japaneseWeight k x +
            WeightedFunctionSpace.japaneseWeight k y) := by
      intro x y
      rw [hdiff_pt x, hdiff_pt y]
      have h1 : |Δ * φ x - Δ * φ y| ≤ |Δ| * (|φ x| + |φ y|) := by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sub (φ x) (φ y)) (abs_nonneg Δ)
      have h2 : |Δ| * (|φ x| + |φ y|) ≤ |Δ| * (M + M) :=
        mul_le_mul_of_nonneg_left (add_le_add (hφ_bdd x) (hφ_bdd y)) (abs_nonneg Δ)
      have h3 : |Δ| * (M + M) = (M * |Δ|) * (1 + 1) := by ring
      have h4 : (M * |Δ|) * (1 + 1) ≤ (M * |Δ|) *
          (WeightedFunctionSpace.japaneseWeight k x +
            WeightedFunctionSpace.japaneseWeight k y) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (WeightedFunctionSpace.one_le_japaneseWeight hk x)
            (WeightedFunctionSpace.one_le_japaneseWeight hk y))
          (mul_nonneg hM (abs_nonneg Δ))
      exact h1.trans (h2.trans (h3.symm ▸ h4))
    have hosc_bound :
        WeightedFunctionSpace.HasWeightedOscBound
          (WeightedFunctionSpace.japaneseWeight k)
          (fun x ↦ separableCoupling φ x m - separableCoupling φ x ν) :=
      WeightedFunctionSpace.hasWeightedOscBound_of_forall_le
        (WeightedFunctionSpace.japaneseWeight_pos k) hosc_point
    have hosc_le :
        WeightedFunctionSpace.weightedOscSeminorm
          (WeightedFunctionSpace.japaneseWeight k)
          (fun x ↦ separableCoupling φ x m - separableCoupling φ x ν) ≤ M * |Δ| :=
      WeightedFunctionSpace.weightedOscSeminorm_le
        (WeightedFunctionSpace.japaneseWeight_pos k)
        (mul_nonneg hM (abs_nonneg Δ)) hosc_point
    have hgrad_eq : ∀ x : E,
        gradient (fun y ↦ separableCoupling φ y m) x -
          gradient (fun y ↦ separableCoupling φ y ν) x =
          Δ • gradient φ x := by
      intro x
      have hsmul_m : (fun y ↦ separableCoupling φ y m) =
          (∫ z, φ z ∂(m : Measure E)) • φ := by
        funext y
        simp [separableCoupling_apply, smul_eq_mul, mul_comm]
      have hsmul_ν : (fun y ↦ separableCoupling φ y ν) =
          (∫ z, φ z ∂(ν : Measure E)) • φ := by
        funext y
        simp [separableCoupling_apply, smul_eq_mul, mul_comm]
      rw [hsmul_m, hsmul_ν, TauCeti.gradient_const_smul, TauCeti.gradient_const_smul]
      simp only [starRingEnd_apply, star_trivial, ← sub_smul]
      rfl
    have hsup_point : ∀ x : E,
        |WeightedFunctionSpace.japaneseWeight (-k) x| *
          ‖gradient (fun y ↦ separableCoupling φ y m) x -
            gradient (fun y ↦ separableCoupling φ y ν) x‖ ≤ G * |Δ| := by
      intro x
      rw [hgrad_eq x, norm_smul, Real.norm_eq_abs,
        abs_of_pos (WeightedFunctionSpace.japaneseWeight_pos (-k) x),
        WeightedFunctionSpace.japaneseWeight_neg]
      have hinv_le : (WeightedFunctionSpace.japaneseWeight k x)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (WeightedFunctionSpace.one_le_japaneseWeight hk x)
      calc
        (WeightedFunctionSpace.japaneseWeight k x)⁻¹ * (|Δ| * ‖gradient φ x‖)
          ≤ 1 * (|Δ| * G) :=
            mul_le_mul hinv_le (mul_le_mul_of_nonneg_left (hφ_grad x) (abs_nonneg Δ))
              (by positivity) zero_le_one
        _ = G * |Δ| := by ring
    have hsup_bound :
        WeightedFunctionSpace.HasWeightedSupBound
          (WeightedFunctionSpace.japaneseWeight (-k))
          (fun x ↦ gradient (fun y ↦ separableCoupling φ y m) x -
            gradient (fun y ↦ separableCoupling φ y ν) x) :=
      WeightedFunctionSpace.hasWeightedSupBound_of_forall_le hsup_point
    have hsup_le :
        WeightedFunctionSpace.weightedSupNorm
          (WeightedFunctionSpace.japaneseWeight (-k))
          (fun x ↦ gradient (fun y ↦ separableCoupling φ y m) x -
            gradient (fun y ↦ separableCoupling φ y ν) x) ≤ G * |Δ| :=
      WeightedFunctionSpace.weightedSupNorm_le (mul_nonneg hG (abs_nonneg Δ)) hsup_point
    have htv_nonneg : 0 ≤ (SignedMeasure.diffOfProb m ν).weightedTVNorm
        (WeightedFunctionSpace.japaneseWeight k) :=
      SignedMeasure.weightedTVNorm_nonneg
        (fun x ↦ (WeightedFunctionSpace.japaneseWeight_pos k x).le) _
    refine ⟨hosc_bound, hsup_bound, ?_⟩
    calc
      WeightedFunctionSpace.weightedOscSeminorm
          (WeightedFunctionSpace.japaneseWeight k)
          (fun x ↦ separableCoupling φ x m - separableCoupling φ x ν) +
        WeightedFunctionSpace.weightedSupNorm
          (WeightedFunctionSpace.japaneseWeight (-k))
          (fun x ↦ gradient (fun y ↦ separableCoupling φ y m) x -
            gradient (fun y ↦ separableCoupling φ y ν) x)
        ≤ M * |Δ| + G * |Δ| := add_le_add hosc_le hsup_le
      _ = (M + G) * |Δ| := by ring
      _ ≤ (M + G) * (M * (SignedMeasure.diffOfProb m ν).weightedTVNorm
            (WeightedFunctionSpace.japaneseWeight k)) :=
          mul_le_mul_of_nonneg_left hΔ_bound (add_nonneg hM hG)
      _ = (M ^ 2 + M * G) * (SignedMeasure.diffOfProb m ν).weightedTVNorm
            (WeightedFunctionSpace.japaneseWeight k) := by ring
      _ ≤ (M ^ 2 + M * G + 1) * (SignedMeasure.diffOfProb m ν).weightedTVNorm
            (WeightedFunctionSpace.japaneseWeight k) :=
          mul_le_mul_of_nonneg_right (by linarith) htv_nonneg

/-- Smooth bounded spatial profile `x ↦ (1 + ‖x‖^2)⁻¹`. -/
noncomputable def invOneAddNormSq {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ :=
  (1 + ‖x‖ ^ 2)⁻¹

/-- Unfolding equality for `invOneAddNormSq`. -/
theorem invOneAddNormSq_def {E : Type*} [NormedAddCommGroup E] :
    invOneAddNormSq (E := E) = fun x ↦ (1 + ‖x‖ ^ 2)⁻¹ := by
  rfl

/-- Pointwise evaluation of `invOneAddNormSq`. -/
@[simp]
theorem invOneAddNormSq_apply {E : Type*} [NormedAddCommGroup E] (x : E) :
    invOneAddNormSq x = (1 + ‖x‖ ^ 2)⁻¹ := by
  rfl

/-- `invOneAddNormSq` is everywhere nonnegative. -/
theorem invOneAddNormSq_nonneg {E : Type*} [NormedAddCommGroup E] (x : E) :
    0 ≤ invOneAddNormSq x := by
  rw [invOneAddNormSq_apply]
  positivity

/-- `invOneAddNormSq` is bounded above by `1`. -/
theorem invOneAddNormSq_le_one {E : Type*} [NormedAddCommGroup E] (x : E) :
    invOneAddNormSq x ≤ 1 := by
  rw [invOneAddNormSq_apply]
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])

/-- At the origin, `invOneAddNormSq 0 = 1`. -/
theorem invOneAddNormSq_zero {E : Type*} [NormedAddCommGroup E] :
    invOneAddNormSq (0 : E) = 1 := by
  simp [invOneAddNormSq_apply]

private theorem hasFDerivAt_invOneAddNormSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (invOneAddNormSq (E := E))
      (-((2 : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) • innerSL ℝ x) x := by
  have hfn : invOneAddNormSq (E := E) = fun y ↦ (1 + inner ℝ y y)⁻¹ := by
    funext y
    rw [invOneAddNormSq_apply, real_inner_self_eq_norm_sq]
  rw [hfn]
  have hinner := HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)
  have hbase : HasFDerivAt (fun y : E ↦ (1 : ℝ) + inner ℝ y y) ((2 : ℝ) • innerSL ℝ x) x := by
    refine (hinner.const_add (1 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      id_eq, smul_eq_mul]
    rw [real_inner_comm v x]
    ring
  have hpos : (1 : ℝ) + inner ℝ x x ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    positivity
  refine ((hasDerivAt_inv hpos).comp_hasFDerivAt x hbase).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [real_inner_self_eq_norm_sq]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- `invOneAddNormSq` is globally differentiable on any real inner product space. -/
theorem differentiable_invOneAddNormSq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    Differentiable ℝ (invOneAddNormSq (E := E)) :=
  fun x ↦ (hasFDerivAt_invOneAddNormSq x).differentiableAt

/-- The gradient of `invOneAddNormSq` has norm at most `1` everywhere. -/
theorem norm_gradient_invOneAddNormSq_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    ‖gradient (invOneAddNormSq (E := E)) x‖ ≤ 1 := by
  have hgrad : gradient (invOneAddNormSq (E := E)) x =
      -((2 : ℝ) / (1 + ‖x‖ ^ 2) ^ 2) • x := by
    rw [(hasFDerivAt_invOneAddNormSq x).hasGradientAt.gradient, map_smul]
    congr 1
    exact (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl
  rw [hgrad, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) / (1 + ‖x‖ ^ 2) ^ 2)]
  have hden_pos : 0 < (1 + ‖x‖ ^ 2) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_one hden_pos]
  nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg ‖x‖]

/-- `invOneAddNormSq` is globally `1`-Lipschitz on any normed space. -/
theorem lipschitzWith_one_invOneAddNormSq {E : Type*} [NormedAddCommGroup E] :
    LipschitzWith 1 (invOneAddNormSq (E := E)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, invOneAddNormSq_apply, invOneAddNormSq_apply]
  have hx_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hy_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hdiff :
      (1 + ‖x‖ ^ 2)⁻¹ - (1 + ‖y‖ ^ 2)⁻¹ =
        (‖y‖ - ‖x‖) * (‖x‖ + ‖y‖) / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) := by
    field_simp [hx_pos.ne', hy_pos.ne']
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hx_pos hy_pos),
    abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
  have hden_le : ‖x‖ + ‖y‖ ≤ (1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
    nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖y‖ - 1), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  have hfrac_le : (‖x‖ + ‖y‖) / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2)) ≤ 1 :=
    (div_le_one (mul_pos hx_pos hy_pos)).mpr hden_le
  calc
    |‖y‖ - ‖x‖| * (‖x‖ + ‖y‖) / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2))
      = |‖y‖ - ‖x‖| * ((‖x‖ + ‖y‖) / ((1 + ‖x‖ ^ 2) * (1 + ‖y‖ ^ 2))) := by ring
    _ ≤ |‖y‖ - ‖x‖| * 1 := mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)
    _ = |‖x‖ - ‖y‖| := by rw [mul_one, abs_sub_comm]
    _ ≤ dist x y := by
        rw [dist_eq_norm]
        exact abs_norm_sub_norm_le x y

/-- Non-degeneracy witness: `separableCoupling invOneAddNormSq` evaluates to `1 ≠ 0` at `0`
and the Dirac measure `δ₀`. -/
theorem separableCoupling_invOneAddNormSq_ne_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] :
    separableCoupling (invOneAddNormSq (E := E)) 0
        (Measure.dirac (0 : E)).toProbabilityMeasure = 1 := by
  have hcont : Continuous (invOneAddNormSq (E := E)) :=
    (lipschitzWith_one_invOneAddNormSq (E := E)).continuous
  rw [separableCoupling_apply, Measure.coe_toProbabilityMeasure,
    integral_dirac' _ (0 : E) hcont.measurable.stronglyMeasurable, invOneAddNormSq_zero, mul_one]

/-- `separableCoupling invOneAddNormSq` is Lasry–Lions monotone. -/
theorem isLasryLionsMonotone_separableCoupling_invOneAddNormSq {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] :
    IsLasryLionsMonotone (separableCoupling (invOneAddNormSq (E := E))) :=
  isLasryLionsMonotone_separableCoupling
    (lipschitzWith_one_invOneAddNormSq (E := E)).continuous.measurable
    ⟨1, fun x ↦ by
      rw [abs_of_nonneg (invOneAddNormSq_nonneg x)]
      exact invOneAddNormSq_le_one x⟩

/-- `separableCoupling invOneAddNormSq` satisfies `IsBoundedLipschitzCoupling` with constant
`3`. -/
theorem isBoundedLipschitzCoupling_separableCoupling_invOneAddNormSq {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] :
    IsBoundedLipschitzCoupling 3 (separableCoupling (invOneAddNormSq (E := E))) := by
  have h := isBoundedLipschitzCoupling_separableCoupling (E := E) (M := 1) (L := 1)
    zero_lt_one
    (fun x ↦ by
      rw [abs_of_nonneg (invOneAddNormSq_nonneg x)]
      exact invOneAddNormSq_le_one x)
    (lipschitzWith_one_invOneAddNormSq (E := E))
  have hconst : (1 : ℝ) ^ 2 + 1 * max (1 : ℝ) ((1 : ℝ≥0) : ℝ) + 1 = 3 := by norm_num
  rwa [hconst] at h

/-- `separableCoupling invOneAddNormSq` satisfies `IsWeightedTVRegularCoupling k 3` for every
`k ≥ 0`. -/
theorem isWeightedTVRegularCoupling_separableCoupling_invOneAddNormSq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {k : ℝ} (hk : 0 ≤ k) :
    IsWeightedTVRegularCoupling k 3 (separableCoupling (invOneAddNormSq (E := E))) := by
  have h := isWeightedTVRegularCoupling_separableCoupling (E := E) zero_le_one zero_le_one hk
    (differentiable_invOneAddNormSq (E := E))
    (fun x ↦ by
      rw [abs_of_nonneg (invOneAddNormSq_nonneg x)]
      exact invOneAddNormSq_le_one x)
    (norm_gradient_invOneAddNormSq_le_one (E := E))
  have hconst : (1 : ℝ) ^ 2 + 1 * 1 + 1 = 3 := by norm_num
  rwa [hconst] at h

/-- Negative sharpness witness: negating `separableCoupling invOneAddNormSq` violates
Lasry–Lions monotonicity on any nontrivial normed additive commutative group. -/
theorem not_isLasryLionsMonotone_neg_separableCoupling_invOneAddNormSq {E : Type*}
    [NormedAddCommGroup E] [Nontrivial E] [MeasurableSpace E]
    [OpensMeasurableSpace E] :
    ¬ IsLasryLionsMonotone
      (fun x μ ↦ -separableCoupling (invOneAddNormSq (E := E)) x μ) := by
  intro hmono
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hcont : Continuous (invOneAddNormSq (E := E)) :=
    (lipschitzWith_one_invOneAddNormSq (E := E)).continuous
  have hstr : StronglyMeasurable (invOneAddNormSq (E := E)) :=
    hcont.measurable.stronglyMeasurable
  set m₁ : ProbabilityMeasure E := (Measure.dirac (0 : E)).toProbabilityMeasure
  set m₂ : ProbabilityMeasure E := (Measure.dirac v).toProbabilityMeasure
  have hint₁ : Integrable (invOneAddNormSq (E := E)) (m₁ : Measure E) := by
    rw [Measure.coe_toProbabilityMeasure]
    exact integrable_dirac' hstr (by simp)
  have hint₂ : Integrable (invOneAddNormSq (E := E)) (m₂ : Measure E) := by
    rw [Measure.coe_toProbabilityMeasure]
    exact integrable_dirac' hstr (by simp)
  have hI₁ : ∫ y, invOneAddNormSq y ∂(m₁ : Measure E) = 1 := by
    rw [Measure.coe_toProbabilityMeasure, integral_dirac' _ (0 : E) hstr, invOneAddNormSq_zero]
  have hI₂ : ∫ y, invOneAddNormSq y ∂(m₂ : Measure E) = invOneAddNormSq v := by
    rw [Measure.coe_toProbabilityMeasure, integral_dirac' _ v hstr]
  have hfun :
      (fun x ↦
        (-separableCoupling (invOneAddNormSq (E := E)) x m₁) -
          (-separableCoupling (invOneAddNormSq (E := E)) x m₂)) =
        fun x ↦ (-(1 - invOneAddNormSq v)) * invOneAddNormSq x := by
    funext x
    simp only [separableCoupling_apply, hI₁, hI₂]
    ring
  have htest := hmono m₁ m₂
  rw [hfun, SignedMeasure.signedIntegral_smul_fun,
    SignedMeasure.signedIntegral_diffOfProb m₁ m₂ hint₁ hint₂, hI₁, hI₂] at htest
  have hv_lt : invOneAddNormSq v < 1 := by
    rw [invOneAddNormSq_apply]
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hsq_pos : 0 < (1 - invOneAddNormSq v) ^ 2 := sq_pos_of_pos (sub_pos.mpr hv_lt)
  linarith

/-! ### Nonlocal Fokker–Planck Duality Solutions -/

/-- A curve `m : ℝ → SignedMeasure E` is weak-$*$ continuous on `[0, T]` if `t ↦ ∫ ψ dm(t)` is
continuous on `[0, T]` for every bounded continuous function `ψ : E → ℝ`. -/
def IsWeakStarContinuousMeasureCurve {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (T : ℝ) (m : ℝ → SignedMeasure E) : Prop :=
  ∀ ψ : E → ℝ, Continuous ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
    ContinuousOn (fun t ↦ (m t).signedIntegral ψ) (Set.Icc 0 T)

/-- Unfolding equality for `IsWeakStarContinuousMeasureCurve`. -/
theorem isWeakStarContinuousMeasureCurve_def {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (T : ℝ) (m : ℝ → SignedMeasure E) :
    IsWeakStarContinuousMeasureCurve T m =
      (∀ ψ : E → ℝ, Continuous ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
        ContinuousOn (fun t ↦ (m t).signedIntegral ψ) (Set.Icc 0 T)) := by
  rfl

/-- Characterization of `IsWeakStarContinuousMeasureCurve`. -/
@[simp]
theorem isWeakStarContinuousMeasureCurve_iff {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (T : ℝ) (m : ℝ → SignedMeasure E) :
    IsWeakStarContinuousMeasureCurve T m ↔
      ∀ ψ : E → ℝ, Continuous ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
        ContinuousOn (fun t ↦ (m t).signedIntegral ψ) (Set.Icc 0 T) :=
  Iff.rfl

/-- Every constant signed-measure curve is weak-$*$ continuous. -/
theorem isWeakStarContinuousMeasureCurve_const {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (T : ℝ) (m₀ : SignedMeasure E) :
    IsWeakStarContinuousMeasureCurve T (fun _ ↦ m₀) := by
  intro _ _ _
  exact continuousOn_const

/-- Duality solution predicate for the nonlocal Fokker–Planck equation
`∂_t m - ℒ^* m - div(m B(t, x)) = 0`, `m(0) = m₀` on `[0, T)` tested against bounded continuous
viscosity solutions `φ` of the backward linear terminal problem `-∂_s φ - ℒ φ + ⟨B(s, x), Dφ⟩ = f`,
`φ(t, x) = ξ(x)` on `(0, t) × E`. -/
def IsNonlocalFokkerPlanckSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (B : ℝ → E → E) (T : ℝ)
    (m₀ : SignedMeasure E) (m : ℝ → SignedMeasure E) : Prop :=
  IsWeakStarContinuousMeasureCurve T m ∧ m 0 = m₀ ∧
    ∀ t : ℝ, t ∈ Set.Ioo 0 T →
      ∀ (ξ : E → ℝ) (f : ℝ → E → ℝ) (φ : ℝ → E → ℝ),
        IsBoundedContinuousOn Set.univ ξ →
        IsBoundedContinuousOn (parabolicCylinder t E) (Function.uncurry f) →
        IsBoundedContinuousOn (closedParabolicCylinder t E) (Function.uncurry φ) →
        IsNonlocalBackwardLinearTerminalSolution ν B f t ξ φ →
        (m t).signedIntegral ξ + ∫ s in (0 : ℝ)..t, (m s).signedIntegral (f s) =
          m₀.signedIntegral (φ 0)

/-- Unfolding equality for `IsNonlocalFokkerPlanckSolution`. -/
theorem isNonlocalFokkerPlanckSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : ℝ → E → E) (T : ℝ) (m₀ : SignedMeasure E) (m : ℝ → SignedMeasure E) :
    IsNonlocalFokkerPlanckSolution ν B T m₀ m =
      (IsWeakStarContinuousMeasureCurve T m ∧ m 0 = m₀ ∧
        ∀ t : ℝ, t ∈ Set.Ioo 0 T →
          ∀ (ξ : E → ℝ) (f : ℝ → E → ℝ) (φ : ℝ → E → ℝ),
            IsBoundedContinuousOn Set.univ ξ →
            IsBoundedContinuousOn (parabolicCylinder t E) (Function.uncurry f) →
            IsBoundedContinuousOn (closedParabolicCylinder t E) (Function.uncurry φ) →
            IsNonlocalBackwardLinearTerminalSolution ν B f t ξ φ →
            (m t).signedIntegral ξ + ∫ s in (0 : ℝ)..t, (m s).signedIntegral (f s) =
              m₀.signedIntegral (φ 0)) := by
  rfl

/-- Characterization of `IsNonlocalFokkerPlanckSolution`. -/
theorem isNonlocalFokkerPlanckSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : ℝ → E → E) (T : ℝ) (m₀ : SignedMeasure E) (m : ℝ → SignedMeasure E) :
    IsNonlocalFokkerPlanckSolution ν B T m₀ m ↔
      IsWeakStarContinuousMeasureCurve T m ∧ m 0 = m₀ ∧
        ∀ t : ℝ, t ∈ Set.Ioo 0 T →
          ∀ (ξ : E → ℝ) (f : ℝ → E → ℝ) (φ : ℝ → E → ℝ),
            IsBoundedContinuousOn Set.univ ξ →
            IsBoundedContinuousOn (parabolicCylinder t E) (Function.uncurry f) →
            IsBoundedContinuousOn (closedParabolicCylinder t E) (Function.uncurry φ) →
            IsNonlocalBackwardLinearTerminalSolution ν B f t ξ φ →
            (m t).signedIntegral ξ + ∫ s in (0 : ℝ)..t, (m s).signedIntegral (f s) =
              m₀.signedIntegral (φ 0) :=
  Iff.rfl

/-- Probability-measure-valued duality solution of the evolutionary nonlocal Fokker–Planck
equation. -/
def IsNonlocalFokkerPlanckProbSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (B : ℝ → E → E) (T : ℝ)
    (m₀ : ProbabilityMeasure E) (m : ℝ → ProbabilityMeasure E) : Prop :=
  IsNonlocalFokkerPlanckSolution ν B T (m₀ : Measure E).toSignedMeasure
    (fun t ↦ (m t : Measure E).toSignedMeasure)

/-- Unfolding equality for `IsNonlocalFokkerPlanckProbSolution`. -/
theorem isNonlocalFokkerPlanckProbSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : ℝ → E → E) (T : ℝ) (m₀ : ProbabilityMeasure E) (m : ℝ → ProbabilityMeasure E) :
    IsNonlocalFokkerPlanckProbSolution ν B T m₀ m =
      IsNonlocalFokkerPlanckSolution ν B T (m₀ : Measure E).toSignedMeasure
        (fun t ↦ (m t : Measure E).toSignedMeasure) := by
  rfl

/-- Characterization of `IsNonlocalFokkerPlanckProbSolution`. -/
theorem isNonlocalFokkerPlanckProbSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : ℝ → E → E) (T : ℝ) (m₀ : ProbabilityMeasure E) (m : ℝ → ProbabilityMeasure E) :
    IsNonlocalFokkerPlanckProbSolution ν B T m₀ m ↔
      IsNonlocalFokkerPlanckSolution ν B T (m₀ : Measure E).toSignedMeasure
        (fun t ↦ (m t : Measure E).toSignedMeasure) :=
  Iff.rfl

/-- Stationary nonlocal Fokker–Planck duality solution predicate for `-ℒ^* m̄ - div(m̄ B(x)) = 0`:
the constant curve `t ↦ m̄` solves the evolutionary equation on every finite horizon `(0, T)`. -/
def IsNonlocalStationaryFokkerPlanckSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : E → E) (mBar : SignedMeasure E) : Prop :=
  ∀ T : ℝ, 0 < T → IsNonlocalFokkerPlanckSolution ν (fun _ ↦ B) T mBar (fun _ ↦ mBar)

/-- Unfolding equality for `IsNonlocalStationaryFokkerPlanckSolution`. -/
theorem isNonlocalStationaryFokkerPlanckSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : E → E) (mBar : SignedMeasure E) :
    IsNonlocalStationaryFokkerPlanckSolution ν B mBar =
      (∀ T : ℝ, 0 < T → IsNonlocalFokkerPlanckSolution ν (fun _ ↦ B) T mBar (fun _ ↦ mBar)) := by
  rfl

/-- Characterization of `IsNonlocalStationaryFokkerPlanckSolution`. -/
theorem isNonlocalStationaryFokkerPlanckSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : E → E) (mBar : SignedMeasure E) :
    IsNonlocalStationaryFokkerPlanckSolution ν B mBar ↔
      ∀ T : ℝ, 0 < T → IsNonlocalFokkerPlanckSolution ν (fun _ ↦ B) T mBar (fun _ ↦ mBar) :=
  Iff.rfl

/-- Probability-measure-valued stationary nonlocal Fokker–Planck duality solution predicate. -/
def IsNonlocalStationaryFokkerPlanckProbSolution {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : E → E) (mBar : ProbabilityMeasure E) : Prop :=
  IsNonlocalStationaryFokkerPlanckSolution ν B (mBar : Measure E).toSignedMeasure

/-- Unfolding equality for `IsNonlocalStationaryFokkerPlanckProbSolution`. -/
theorem isNonlocalStationaryFokkerPlanckProbSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : E → E) (mBar : ProbabilityMeasure E) :
    IsNonlocalStationaryFokkerPlanckProbSolution ν B mBar =
      IsNonlocalStationaryFokkerPlanckSolution ν B (mBar : Measure E).toSignedMeasure := by
  rfl

/-- Characterization of `IsNonlocalStationaryFokkerPlanckProbSolution`. -/
theorem isNonlocalStationaryFokkerPlanckProbSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E)
    (B : E → E) (mBar : ProbabilityMeasure E) :
    IsNonlocalStationaryFokkerPlanckProbSolution ν B mBar ↔
      IsNonlocalStationaryFokkerPlanckSolution ν B (mBar : Measure E).toSignedMeasure :=
  Iff.rfl

/-! ### Nonlocal Mean Field Game Systems -/

/-- Solution predicate for the finite-horizon evolutionary nonlocal Mean Field Game system:
`-∂_t u - ℒ u + H(x, Du) + ⟨b(x), Du⟩ = F(x, m(t))`, `u(T, ·) = uT`,
`∂_t m - ℒ^* m - div(m (b(x) + D_p H(x, Du))) = 0`, `m(0) = m₀`, with `m(t) ∈ 𝒫_k(E)`. -/
def IsNonlocalEvolutionaryMFGSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (b : E → E) (H : E → E → ℝ)
    (F : E → ProbabilityMeasure E → ℝ) (k T : ℝ) (m₀ : ProbabilityMeasure E)
    (uT : E → ℝ) (u : ℝ → E → ℝ) (m : ℝ → ProbabilityMeasure E) : Prop :=
  IsBoundedContinuousOn (closedParabolicCylinder T E) (Function.uncurry u) ∧
    m 0 = m₀ ∧
    (∀ t ∈ Set.Icc 0 T, (m t).HasFiniteBracketMoment k) ∧
    IsNonlocalBackwardParabolicHJBTerminalSolution ν b H (fun t x ↦ F x (m t)) T uT u ∧
    IsNonlocalFokkerPlanckProbSolution ν
      (fun t x ↦ b x + gradient (H x) (gradient (u t) x)) T m₀ m

/-- Unfolding equality for `IsNonlocalEvolutionaryMFGSolution`. -/
theorem isNonlocalEvolutionaryMFGSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (b : E → E)
    (H : E → E → ℝ) (F : E → ProbabilityMeasure E → ℝ) (k T : ℝ) (m₀ : ProbabilityMeasure E)
    (uT : E → ℝ) (u : ℝ → E → ℝ) (m : ℝ → ProbabilityMeasure E) :
    IsNonlocalEvolutionaryMFGSolution ν b H F k T m₀ uT u m =
      (IsBoundedContinuousOn (closedParabolicCylinder T E) (Function.uncurry u) ∧
        m 0 = m₀ ∧
        (∀ t ∈ Set.Icc 0 T, (m t).HasFiniteBracketMoment k) ∧
        IsNonlocalBackwardParabolicHJBTerminalSolution ν b H (fun t x ↦ F x (m t)) T uT u ∧
        IsNonlocalFokkerPlanckProbSolution ν
          (fun t x ↦ b x + gradient (H x) (gradient (u t) x)) T m₀ m) := by
  rfl

/-- Characterization of `IsNonlocalEvolutionaryMFGSolution`. -/
theorem isNonlocalEvolutionaryMFGSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (b : E → E)
    (H : E → E → ℝ) (F : E → ProbabilityMeasure E → ℝ) (k T : ℝ) (m₀ : ProbabilityMeasure E)
    (uT : E → ℝ) (u : ℝ → E → ℝ) (m : ℝ → ProbabilityMeasure E) :
    IsNonlocalEvolutionaryMFGSolution ν b H F k T m₀ uT u m ↔
      IsBoundedContinuousOn (closedParabolicCylinder T E) (Function.uncurry u) ∧
        m 0 = m₀ ∧
        (∀ t ∈ Set.Icc 0 T, (m t).HasFiniteBracketMoment k) ∧
        IsNonlocalBackwardParabolicHJBTerminalSolution ν b H (fun t x ↦ F x (m t)) T uT u ∧
        IsNonlocalFokkerPlanckProbSolution ν
          (fun t x ↦ b x + gradient (H x) (gradient (u t) x)) T m₀ m :=
  Iff.rfl

/-- Solution predicate for the stationary ergodic nonlocal Mean Field Game system:
`λ - ℒ ū + H(x, Dū) + ⟨b(x), Dū⟩ = F(x, m̄)`, `-ℒ^* m̄ - div(m̄ (b(x) + D_p H(x, Dū))) = 0`,
with `m̄ ∈ 𝒫(E)` and normalization `ū(0) = 0`. -/
def IsNonlocalErgodicMFGSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (b : E → E) (H : E → E → ℝ)
    (F : E → ProbabilityMeasure E → ℝ) (lam : ℝ) (uBar : E → ℝ)
    (mBar : ProbabilityMeasure E) : Prop :=
  uBar 0 = 0 ∧
    IsNonlocalErgodicHJBSolution ν b H (fun x ↦ F x mBar) lam uBar ∧
    IsNonlocalStationaryFokkerPlanckProbSolution ν
      (fun x ↦ b x + gradient (H x) (gradient uBar x)) mBar

/-- Unfolding equality for `IsNonlocalErgodicMFGSolution`. -/
theorem isNonlocalErgodicMFGSolution_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (b : E → E)
    (H : E → E → ℝ) (F : E → ProbabilityMeasure E → ℝ) (lam : ℝ) (uBar : E → ℝ)
    (mBar : ProbabilityMeasure E) :
    IsNonlocalErgodicMFGSolution ν b H F lam uBar mBar =
      (uBar 0 = 0 ∧
        IsNonlocalErgodicHJBSolution ν b H (fun x ↦ F x mBar) lam uBar ∧
        IsNonlocalStationaryFokkerPlanckProbSolution ν
          (fun x ↦ b x + gradient (H x) (gradient uBar x)) mBar) := by
  rfl

/-- Characterization of `IsNonlocalErgodicMFGSolution`. -/
theorem isNonlocalErgodicMFGSolution_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] (ν : Measure E) (b : E → E)
    (H : E → E → ℝ) (F : E → ProbabilityMeasure E → ℝ) (lam : ℝ) (uBar : E → ℝ)
    (mBar : ProbabilityMeasure E) :
    IsNonlocalErgodicMFGSolution ν b H F lam uBar mBar ↔
      uBar 0 = 0 ∧
        IsNonlocalErgodicHJBSolution ν b H (fun x ↦ F x mBar) lam uBar ∧
        IsNonlocalStationaryFokkerPlanckProbSolution ν
          (fun x ↦ b x + gradient (H x) (gradient uBar x)) mBar :=
  Iff.rfl

end NonlocalPDE
