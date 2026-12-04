/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P2.ExpSchwartz
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Smooth Periodic Functions on $\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}$ and Fourier Modes

For a scaling parameter $\gamma > 1$ (with period $T = \log \gamma > 0$), this module constructs
the Fréchet space $\mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ (`SmoothMulCircle γ`) of
smooth $\gamma$-periodic functions on $\mathbb{R}_{>0}$ equipped with the seminorms
$$p_N(\phi) = \sup_{t > 0} |(t\partial_t)^N \phi(t)| = \sup_{x \in \mathbb{R}} |\Phi^{(N)}(x)|,$$
together with the exponential system $e_m(t) = \exp(2\pi i m \log t / \log \gamma)$ and the
continuous Fourier coefficient functionals
$$a_m(\phi) = \frac{1}{\log \gamma} \int_0^{\log \gamma}
\phi(e^x) e^{-2\pi i m x / \log \gamma}\,dx.$$

## Main declarations

- `PeriodicSchauder.SmoothMulCircle`, `PeriodicSchauder.SmoothMulCircle.evalPos`,
  `PeriodicSchauder.SmoothMulCircle.seminorm`, `PeriodicSchauder.SmoothMulCircle.withSeminorms`,
  `PeriodicSchauder.SmoothMulCircle.instIsFrechetSpace`,
  `PeriodicSchauder.SmoothMulCircle.instBarrelledSpace`,
  `PeriodicSchauder.SmoothMulCircle.eulerDerivCLM`
- `PeriodicSchauder.SmoothMulCircle.expMode`,
  `PeriodicSchauder.SmoothMulCircle.seminorm_expMode`
- `PeriodicSchauder.SmoothMulCircle.fourierCoeffCLM`,
  `PeriodicSchauder.SmoothMulCircle.fourierCoeffCLM_expMode`,
  `PeriodicSchauder.SmoothMulCircle.fourierCoeffCLM_iterate_eulerDerivCLM`,
  `PeriodicSchauder.SmoothMulCircle.pow_mul_norm_fourierCoeffCLM_le`,
  `PeriodicSchauder.SmoothMulCircle.summable_norm_fourierCoeff_mul_seminorm`,
  `PeriodicSchauder.SmoothMulCircle.hasSum_fourier_expansion`
-/

open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal Uniformity

@[expose] public noncomputable section

namespace PeriodicSchauder

section SmoothMulCircleDef

/-- The space $\mathcal{D}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ of smooth complex-valued
functions on $\mathbb{R}_{>0}$ that are invariant under multiplication by $\gamma$.

In logarithmic coordinates $x = \log t$, elements are represented by smooth
$(\log \gamma)$-periodic functions $\Phi : \mathbb{R} \to \mathbb{C}$, so that
$\phi(t) = \Phi(\log t)$ satisfies $\phi(\gamma t) = \phi(t)$ for all $t > 0$ and
$(t \partial_t)^N \phi(t) = \Phi^{(N)}(\log t)$. -/
@[ext]
structure SmoothMulCircle (γ : ℝ) [Fact (1 < γ)] where
  /-- The logarithmic pullback `Φ(x) = φ(exp x)`. -/
  logFun : ℝ → ℂ
  /-- `Φ` is `C^∞` on `ℝ`. -/
  smooth' : ContDiff ℝ ∞ logFun
  /-- `Φ` is periodic with period `Real.log γ`. -/
  periodic' : Function.Periodic logFun (Real.log γ)

namespace SmoothMulCircle

variable {γ : ℝ} [hγ : Fact (1 < γ)]

private lemma log_gamma_pos : 0 < Real.log γ := Real.log_pos hγ.out

private lemma gamma_pos : 0 < γ := zero_lt_one.trans hγ.out

lemma smooth (φ : SmoothMulCircle γ) (n : ℕ) : ContDiff ℝ n φ.logFun :=
  φ.smooth'.of_le (mod_cast le_top)

lemma periodic_iteratedDeriv (φ : SmoothMulCircle γ) (k : ℕ) :
    Function.Periodic (iteratedDeriv k φ.logFun) (Real.log γ) := by
  intro x
  have h1 : iteratedDeriv k (fun y ↦ φ.logFun (y + Real.log γ)) x =
      iteratedDeriv k φ.logFun (x + Real.log γ) :=
    congr_fun (iteratedDeriv_comp_add_const k φ.logFun (Real.log γ)) x
  have h2 : (fun y ↦ φ.logFun (y + Real.log γ)) = φ.logFun :=
    funext φ.periodic'
  rw [← h1, h2]

/-- Evaluation of `φ ∈ SmoothMulCircle γ` at `t ∈ ℝ` (canonical on `t > 0`, `0` for `t ≤ 0`). -/
def evalPos (φ : SmoothMulCircle γ) : ℝ → ℂ := expPushforward φ.logFun

lemma evalPos_of_pos (φ : SmoothMulCircle γ) {t : ℝ} (ht : 0 < t) :
    φ.evalPos t = φ.logFun (Real.log t) :=
  expPushforward_of_pos φ.logFun ht

lemma evalPos_exp (φ : SmoothMulCircle γ) (x : ℝ) :
    φ.evalPos (Real.exp x) = φ.logFun x :=
  expPushforward_exp φ.logFun x

lemma evalPos_mul_gamma (φ : SmoothMulCircle γ) {t : ℝ} (ht : 0 < t) :
    φ.evalPos (γ * t) = φ.evalPos t := by
  rw [evalPos_of_pos φ (mul_pos gamma_pos ht), evalPos_of_pos φ ht,
    Real.log_mul gamma_pos.ne' ht.ne', add_comm]
  exact φ.periodic' (Real.log t)

lemma evalPos_zpow_mul (φ : SmoothMulCircle γ) (k : ℤ) {t : ℝ} (ht : 0 < t) :
    φ.evalPos (γ ^ k * t) = φ.evalPos t := by
  rw [evalPos_of_pos φ (mul_pos (zpow_pos gamma_pos k) ht), evalPos_of_pos φ ht,
    Real.log_mul (zpow_pos gamma_pos k).ne' ht.ne', Real.log_zpow, add_comm]
  have hper := φ.periodic'.zsmul k (Real.log t)
  simpa [zsmul_eq_mul] using hper

lemma iterate_eulerDerivC_evalPos (φ : SmoothMulCircle γ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    (eulerDerivC^[k] φ.evalPos) t = iteratedDeriv k φ.logFun (Real.log t) :=
  iterate_eulerDerivC_expPushforward φ.smooth' k ht

lemma bounded_iteratedDeriv (φ : SmoothMulCircle γ) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, ‖iteratedDeriv k φ.logFun x‖ ≤ C := by
  have hcont : Continuous (fun x ↦ ‖iteratedDeriv k φ.logFun x‖) :=
    ((φ.smooth k).continuous_iteratedDeriv k le_rfl).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc 0 (Real.log γ)) hcont.continuousOn
  refine ⟨max C 0, fun x ↦ ?_⟩
  have hT : 0 < Real.log γ := log_gamma_pos (γ := γ)
  let m : ℤ := ⌊x / Real.log γ⌋
  let y : ℝ := x - (m : ℝ) * Real.log γ
  have hy0 : 0 ≤ y := by
    have hfl : (m : ℝ) ≤ x / Real.log γ := Int.floor_le _
    have hmul : (m : ℝ) * Real.log γ ≤ x := (le_div_iff₀ hT).mp hfl
    linarith
  have hy1 : y ≤ Real.log γ := by
    have hlt : x / Real.log γ < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul : x < ((m : ℝ) + 1) * Real.log γ := (div_lt_iff₀ hT).mp hlt
    linarith
  have hper : iteratedDeriv k φ.logFun x = iteratedDeriv k φ.logFun y := by
    have hxy : x = y + m • Real.log γ := by
      simp [y, zsmul_eq_mul]
    rw [hxy]
    exact (φ.periodic_iteratedDeriv k).zsmul m y
  rw [hper]
  have hby := hC y ⟨hy0, hy1⟩
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hby
  exact hby.trans (le_max_left C 0)

/-- Raw value of the `N`-th seminorm on `SmoothMulCircle γ`. -/
def seminormVal (N : ℕ) (φ : SmoothMulCircle γ) : ℝ :=
  ⨆ x : ℝ, ‖iteratedDeriv N φ.logFun x‖

lemma bddAbove_range (N : ℕ) (φ : SmoothMulCircle γ) :
    BddAbove (Set.range fun x : ℝ ↦ ‖iteratedDeriv N φ.logFun x‖) := by
  obtain ⟨C, hC⟩ := φ.bounded_iteratedDeriv N
  exact ⟨C, Set.forall_mem_range.2 hC⟩

lemma le_seminormVal (N : ℕ) (φ : SmoothMulCircle γ) (x : ℝ) :
    ‖iteratedDeriv N φ.logFun x‖ ≤ seminormVal N φ :=
  le_ciSup (bddAbove_range N φ) x

lemma seminormVal_nonneg (N : ℕ) (φ : SmoothMulCircle γ) :
    0 ≤ seminormVal N φ :=
  (norm_nonneg _).trans (le_seminormVal N φ 0)

lemma seminormVal_le_bound (N : ℕ) (φ : SmoothMulCircle γ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖iteratedDeriv N φ.logFun x‖ ≤ M) :
    seminormVal N φ ≤ M :=
  ciSup_le fun x ↦ hM x

instance instZero : Zero (SmoothMulCircle γ) where
  zero :=
    { logFun := 0
      smooth' := contDiff_const
      periodic' := fun _ ↦ rfl }

@[simp, grind =]
lemma logFun_zero : (0 : SmoothMulCircle γ).logFun = 0 := rfl

instance instAdd : Add (SmoothMulCircle γ) where
  add φ ψ :=
    { logFun := φ.logFun + ψ.logFun
      smooth' := φ.smooth'.add ψ.smooth'
      periodic' := fun x ↦ by
        change φ.logFun (x + Real.log γ) + ψ.logFun (x + Real.log γ) =
          φ.logFun x + ψ.logFun x
        rw [φ.periodic' x, ψ.periodic' x] }

@[simp, grind =]
lemma logFun_add (φ ψ : SmoothMulCircle γ) : (φ + ψ).logFun = φ.logFun + ψ.logFun := rfl

instance instNeg : Neg (SmoothMulCircle γ) where
  neg φ :=
    { logFun := -φ.logFun
      smooth' := φ.smooth'.neg
      periodic' := fun x ↦ by
        change -φ.logFun (x + Real.log γ) = -φ.logFun x
        rw [φ.periodic' x] }

@[simp, grind =]
lemma logFun_neg (φ : SmoothMulCircle γ) : (-φ).logFun = -φ.logFun := rfl

instance instSub : Sub (SmoothMulCircle γ) where
  sub φ ψ := φ + (-ψ)

@[simp, grind =]
lemma logFun_sub (φ ψ : SmoothMulCircle γ) : (φ - ψ).logFun = φ.logFun - ψ.logFun := by
  change φ.logFun + (-ψ.logFun) = φ.logFun - ψ.logFun
  rw [sub_eq_add_neg]

instance instSMulComplex : SMul ℂ (SmoothMulCircle γ) where
  smul c φ :=
    { logFun := c • φ.logFun
      smooth' := φ.smooth'.const_smul c
      periodic' := fun x ↦ by
        change c * φ.logFun (x + Real.log γ) = c * φ.logFun x
        rw [φ.periodic' x] }

instance instSMulReal : SMul ℝ (SmoothMulCircle γ) where
  smul r φ := (r : ℂ) • φ

@[simp, grind =]
lemma logFun_smul (c : ℂ) (φ : SmoothMulCircle γ) : (c • φ).logFun = c • φ.logFun := rfl

@[simp, grind =]
lemma logFun_real_smul (r : ℝ) (φ : SmoothMulCircle γ) : (r • φ).logFun = r • φ.logFun := by
  ext x
  change (r : ℂ) * φ.logFun x = r • φ.logFun x
  rw [Complex.real_smul]

instance instAddCommGroup : AddCommGroup (SmoothMulCircle γ) where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; simp
  add_comm a b := by ext x; simp [add_comm]
  sub_eq_add_neg _ _ := rfl

instance instModuleComplex : Module ℂ (SmoothMulCircle γ) where
  one_smul a := by ext x; simp
  mul_smul c₁ c₂ a := by ext x; simp [mul_assoc]
  smul_zero c := by ext x; simp
  smul_add c a b := by ext x; simp [mul_add]
  add_smul c₁ c₂ a := by ext x; simp [add_mul]
  zero_smul a := by ext x; simp

instance instModuleReal : Module ℝ (SmoothMulCircle γ) where
  one_smul a := by ext x; simp
  mul_smul r₁ r₂ a := by ext x; simp [mul_assoc]
  smul_zero r := by ext x; simp
  smul_add r a b := by ext x; simp [smul_add]
  add_smul r₁ r₂ a := by ext x; simp [add_mul, Complex.real_smul]
  zero_smul a := by ext x; simp

instance instIsScalarTower : IsScalarTower ℝ ℂ (SmoothMulCircle γ) where
  smul_assoc r c a := by
    ext x
    simp [Complex.real_smul, mul_assoc]

/-- The `N`-th generating `ℂ`-seminorm on `SmoothMulCircle γ`:
`seminorm N φ = sup_{t > 0} |(t ∂_t)^N φ(t)| = sup_{x ∈ ℝ} ‖Φ^{(N)}(x)‖`. -/
def seminorm (N : ℕ) : Seminorm ℂ (SmoothMulCircle γ) :=
  Seminorm.ofSMulLE (seminormVal N)
    (le_antisymm (seminormVal_le_bound N 0 fun x ↦ by simp) (seminormVal_nonneg N 0))
    (fun φ ψ ↦ seminormVal_le_bound N (φ + ψ) fun x ↦ by
      have hadd : iteratedDeriv N (φ + ψ).logFun x =
          iteratedDeriv N φ.logFun x + iteratedDeriv N ψ.logFun x :=
        iteratedDeriv_add (𝕜 := ℝ) (n := N) ((φ.smooth N).contDiffAt) ((ψ.smooth N).contDiffAt)
      rw [hadd]
      exact (norm_add_le _ _).trans
        (add_le_add (le_seminormVal N φ x) (le_seminormVal N ψ x)))
    (fun c φ ↦ seminormVal_le_bound N (c • φ) fun x ↦ by
      rw [logFun_smul, iteratedDeriv_const_smul_field, norm_smul]
      exact mul_le_mul_of_nonneg_left (le_seminormVal N φ x) (norm_nonneg c))

lemma seminorm_apply (N : ℕ) (φ : SmoothMulCircle γ) :
    seminorm N φ = seminormVal N φ := rfl

lemma le_seminorm (N : ℕ) (φ : SmoothMulCircle γ) (x : ℝ) :
    ‖iteratedDeriv N φ.logFun x‖ ≤ seminorm N φ :=
  le_seminormVal N φ x

lemma norm_logFun_le_seminorm_zero (φ : SmoothMulCircle γ) (x : ℝ) :
    ‖φ.logFun x‖ ≤ seminorm 0 φ := by
  simpa [iteratedDeriv_zero] using le_seminorm 0 φ x

lemma seminorm_le_bound (N : ℕ) (φ : SmoothMulCircle γ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖iteratedDeriv N φ.logFun x‖ ≤ M) :
    seminorm N φ ≤ M :=
  seminormVal_le_bound N φ hM

lemma seminorm_eq_iSup_pos (N : ℕ) (φ : SmoothMulCircle γ) :
    seminorm N φ = ⨆ t : Set.Ioi (0 : ℝ), ‖(eulerDerivC^[N] φ.evalPos) t‖ := by
  change (⨆ x : ℝ, ‖iteratedDeriv N φ.logFun x‖) =
    ⨆ t : Set.Ioi (0 : ℝ), ‖(eulerDerivC^[N] φ.evalPos) t‖
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun x ↦ ?_
    have hbd : BddAbove (Set.range fun t : Set.Ioi (0 : ℝ) ↦ ‖(eulerDerivC^[N] φ.evalPos) t‖) := by
      refine ⟨seminorm N φ, Set.forall_mem_range.2 fun t ↦ ?_⟩
      rw [φ.iterate_eulerDerivC_evalPos N t.2]
      exact le_seminorm N φ (Real.log t)
    have hval : ‖iteratedDeriv N φ.logFun x‖ =
        ‖(eulerDerivC^[N] φ.evalPos) (⟨Real.exp x, Real.exp_pos x⟩ : Set.Ioi (0 : ℝ))‖ := by
      rw [φ.iterate_eulerDerivC_evalPos N (Real.exp_pos x), Real.log_exp]
    rw [hval]
    exact le_ciSup hbd ⟨Real.exp x, Real.exp_pos x⟩
  · refine ciSup_le fun t ↦ ?_
    rw [φ.iterate_eulerDerivC_evalPos N t.2]
    exact le_seminorm N φ (Real.log t)

/-- The countable generating `SeminormFamily` on `SmoothMulCircle γ`. -/
def seminormFamily : SeminormFamily ℂ (SmoothMulCircle γ) ℕ :=
  seminorm (γ := γ)

@[simp, grind =]
lemma seminormFamily_apply (N : ℕ) : seminormFamily (γ := γ) N = seminorm (γ := γ) N := rfl

instance instTopologicalSpace : TopologicalSpace (SmoothMulCircle γ) :=
  (seminormFamily (γ := γ)).moduleFilterBasis.topology'

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SmoothMulCircle γ) :=
  (seminormFamily (γ := γ)).moduleFilterBasis.isTopologicalAddGroup

instance instUniformSpace : UniformSpace (SmoothMulCircle γ) :=
  IsTopologicalAddGroup.rightUniformSpace (SmoothMulCircle γ)

instance instIsUniformAddGroup : IsUniformAddGroup (SmoothMulCircle γ) :=
  isUniformAddGroup_of_addCommGroup

lemma withSeminorms : WithSeminorms (seminormFamily (γ := γ)) :=
  ⟨rfl⟩

lemma withSeminorms_real :
    WithSeminorms (fun N : ℕ ↦ (seminorm (γ := γ) N).restrictScalars ℝ) := by
  have hC := withSeminorms (γ := γ)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hC ⊢
  rw [hC]
  rfl

instance instContinuousSMulComplex : ContinuousSMul ℂ (SmoothMulCircle γ) :=
  (seminormFamily (γ := γ)).moduleFilterBasis.continuousSMul

instance instContinuousSMulReal : ContinuousSMul ℝ (SmoothMulCircle γ) :=
  IsScalarTower.continuousSMul ℂ

instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (SmoothMulCircle γ) :=
  withSeminorms_real.toLocallyConvexSpace

instance instPolynormableSpaceComplex : PolynormableSpace ℂ (SmoothMulCircle γ) :=
  withSeminorms.toPolynormableSpace

instance instFirstCountableTopology : FirstCountableTopology (SmoothMulCircle γ) :=
  withSeminorms.firstCountableTopology

instance instT1Space : T1Space (SmoothMulCircle γ) := by
  refine withSeminorms.T1_of_separating fun φ hφ ↦ ?_
  have hne : ∃ x : ℝ, φ.logFun x ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (by ext x; exact h x)
  obtain ⟨x, hx⟩ := hne
  refine ⟨0, ne_of_gt ?_⟩
  exact (norm_pos_iff.2 hx).trans_le (norm_logFun_le_seminorm_zero φ x)

instance instT2Space : T2Space (SmoothMulCircle γ) :=
  inferInstance

private def derivBCF (N : ℕ) (φ : SmoothMulCircle γ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ iteratedDeriv N φ.logFun x, (φ.smooth N).continuous_iteratedDeriv N le_rfl⟩
    (2 * seminorm N φ) fun x y ↦ by
      rw [dist_eq_norm]
      calc ‖iteratedDeriv N φ.logFun x - iteratedDeriv N φ.logFun y‖
          ≤ ‖iteratedDeriv N φ.logFun x‖ + ‖iteratedDeriv N φ.logFun y‖ := norm_sub_le _ _
        _ ≤ seminorm N φ + seminorm N φ := add_le_add (le_seminorm N φ x) (le_seminorm N φ y)
        _ = 2 * seminorm N φ := (two_mul _).symm

private lemma norm_derivBCF (N : ℕ) (φ : SmoothMulCircle γ) :
    ‖derivBCF N φ‖ = seminorm N φ := by
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.norm_le (apply_nonneg _ _)]
    intro x
    exact le_seminorm N φ x
  · exact seminorm_le_bound N φ fun x ↦ (derivBCF N φ).norm_coe_le_norm x

private def derivPiLM : SmoothMulCircle γ →ₗ[ℂ] (∀ _ : ℕ, ℝ →ᵇ ℂ) where
  toFun φ N := derivBCF N φ
  map_add' φ ψ := funext fun N ↦ by
    ext x
    exact iteratedDeriv_add (𝕜 := ℝ) (n := N) ((φ.smooth N).contDiffAt) ((ψ.smooth N).contDiffAt)
  map_smul' c φ := funext fun N ↦ by
    ext x
    change iteratedDeriv N (c • φ.logFun) x = c * iteratedDeriv N φ.logFun x
    rw [iteratedDeriv_const_smul_field, smul_eq_mul]

private lemma isUniformInducing_derivPiLM :
    IsUniformInducing (derivPiLM (γ := γ)) := by
  have hpi := (withSeminorms_pi (𝕜 := ℂ) (E := fun _ : ℕ ↦ ℝ →ᵇ ℂ)
    fun _ ↦ norm_withSeminorms ℂ _).congr_equiv (Equiv.sigmaPUnit ℕ).symm
  have hnhds : 𝓝 (0 : SmoothMulCircle γ) =
      (𝓝 (0 : ∀ _ : ℕ, ℝ →ᵇ ℂ)).comap (derivPiLM (γ := γ)) := by
    rw [(SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 (withSeminorms (γ := γ)),
      (SeminormFamily.withSeminorms_iff_nhds_eq_iInf _).1 hpi, Filter.comap_iInf]
    refine iInf_congr fun N ↦ ?_
    rw [Filter.comap_comap]
    congr 1
    ext φ
    exact (norm_derivBCF N φ).symm
  rw [isUniformInducing_iff_uniformSpace]
  apply UniformSpace.ext
  change Filter.comap (Prod.map (derivPiLM (γ := γ)) (derivPiLM (γ := γ))) (𝓤 _) =
    𝓤 (SmoothMulCircle γ)
  rw [uniformity_eq_comap_nhds_zero, uniformity_eq_comap_nhds_zero, Filter.comap_comap, hnhds,
    Filter.comap_comap]
  congr 1
  funext ⟨φ, ψ⟩
  exact (map_sub (derivPiLM (γ := γ)) ψ φ).symm

instance instCompleteSpace : CompleteSpace (SmoothMulCircle γ) := by
  refine ⟨fun {l} hl ↦ ?_⟩
  have := hl.1
  have huni := isUniformInducing_derivPiLM (γ := γ)
  obtain ⟨g, hg⟩ := CompleteSpace.complete (hl.map huni.uniformContinuous)
  have hunif (N : ℕ) :
      TendstoUniformly (fun φ : SmoothMulCircle γ ↦ ⇑(derivBCF N φ)) (g N) l :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 (tendsto_pi_nhds.1 hg N)
  let Φ : ℝ → ℂ := fun x ↦ g 0 x
  have hΦ_deriv (k : ℕ) (x : ℝ) :
      HasDerivAt (fun y ↦ g k y) (g (k + 1) x) x :=
    hasDerivAt_of_tendstoUniformly (hunif (k + 1))
      (Filter.Eventually.of_forall fun φ y ↦ by
        have hd : DifferentiableAt ℝ (iteratedDeriv k φ.logFun) y :=
          ((φ.smooth (k + 1)).differentiable_iteratedDeriv k (by norm_cast; omega)).differentiableAt
        change HasDerivAt (iteratedDeriv k φ.logFun) (iteratedDeriv (k + 1) φ.logFun y) y
        rw [iteratedDeriv_succ]
        exact hd.hasDerivAt)
      (fun y ↦ (hunif k).tendsto_at y) x
  have hΦ_iter (k : ℕ) : iteratedDeriv k Φ = fun x ↦ g k x := by
    induction k with
    | zero => ext x; simp [Φ]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      exact (hΦ_deriv k x).deriv
  have hΦ_smooth : ContDiff ℝ ∞ Φ := by
    have hstep : ∀ n : ℕ, ∀ k : ℕ, ContDiff ℝ n (fun x ↦ g k x) := by
      intro n
      induction n with
      | zero => intro k; exact contDiff_zero.2 (g k).continuous
      | succ n ih =>
        intro k
        rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
          contDiff_succ_iff_deriv]
        refine ⟨fun x ↦ (hΦ_deriv k x).differentiableAt, by simp, ?_⟩
        have hderiv_eq : deriv (fun x ↦ g k x) = fun x ↦ g (k + 1) x :=
          funext fun x ↦ (hΦ_deriv k x).deriv
        rw [hderiv_eq]
        exact ih (k + 1)
    rw [contDiff_infty]
    intro n
    exact hstep n 0
  have hΦ_per : Function.Periodic Φ (Real.log γ) := by
    intro x
    have h1 := (hunif 0).tendsto_at (x + Real.log γ)
    have h2 := (hunif 0).tendsto_at x
    have h1' : Filter.Tendsto (fun φ : SmoothMulCircle γ ↦ φ.logFun x) l
        (𝓝 (g 0 (x + Real.log γ))) := by
      refine h1.congr fun φ ↦ ?_
      change iteratedDeriv 0 φ.logFun (x + Real.log γ) = φ.logFun x
      rw [iteratedDeriv_zero]
      exact φ.periodic' x
    have h2' : Filter.Tendsto (fun φ : SmoothMulCircle γ ↦ φ.logFun x) l (𝓝 (g 0 x)) := by
      refine h2.congr fun φ ↦ ?_
      change iteratedDeriv 0 φ.logFun x = φ.logFun x
      rw [iteratedDeriv_zero]
    exact tendsto_nhds_unique h1' h2'
  let φ₀ : SmoothMulCircle γ :=
    { logFun := Φ
      smooth' := hΦ_smooth
      periodic' := hΦ_per }
  have hφ₀ : derivPiLM φ₀ = g := funext fun k ↦ by
    ext x
    change iteratedDeriv k Φ x = g k x
    rw [hΦ_iter k]
  exact ⟨φ₀, huni.isInducing.tendsto_nhds_iff.2 (hφ₀ ▸ hg)⟩

/-- `SmoothMulCircle γ` is a Fréchet space over `ℂ`. -/
instance instIsFrechetSpace : IsFrechetSpace ℂ (SmoothMulCircle γ) :=
  IsFrechetSpace.of_withSeminorms withSeminorms

/-- `SmoothMulCircle γ` is barrelled over `ℂ`. -/
instance instBarrelledSpace : BarrelledSpace ℂ (SmoothMulCircle γ) :=
  IsFrechetSpace.barrelledSpace

/-- The Euler differential operator $t \partial_t$ as a continuous linear endomorphism of
`SmoothMulCircle γ`. -/
def eulerDerivCLM : SmoothMulCircle γ →L[ℂ] SmoothMulCircle γ :=
  let L : SmoothMulCircle γ →ₗ[ℂ] SmoothMulCircle γ :=
    { toFun := fun φ ↦
        { logFun := deriv φ.logFun
          smooth' := (contDiff_infty_iff_deriv.mp φ.smooth').2
          periodic' := by
            have hp := φ.periodic_iteratedDeriv 1
            simpa [iteratedDeriv_one] using hp }
      map_add' := fun φ ψ ↦ by
        ext x
        exact deriv_add ((φ.smooth 1).differentiable one_ne_zero x)
          ((ψ.smooth 1).differentiable one_ne_zero x)
      map_smul' := fun c φ ↦ by
        ext x
        exact deriv_const_smul c ((φ.smooth 1).differentiable one_ne_zero x) }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms L fun N ↦
      ⟨{N + 1}, 1, fun φ ↦ by
        simp only [Finset.sup_singleton, one_smul, seminormFamily]
        refine seminorm_le_bound N (L φ) fun x ↦ ?_
        change ‖iteratedDeriv N (deriv φ.logFun) x‖ ≤ seminorm (N + 1) φ
        rw [← iteratedDeriv_succ']
        exact le_seminorm (N + 1) φ x⟩ }

@[simp, grind =]
lemma logFun_eulerDerivCLM (φ : SmoothMulCircle γ) :
    (eulerDerivCLM φ).logFun = deriv φ.logFun := rfl

lemma logFun_iterate_eulerDerivCLM (k : ℕ) (φ : SmoothMulCircle γ) :
    (eulerDerivCLM^[k] φ).logFun = iteratedDeriv k φ.logFun := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', logFun_eulerDerivCLM, ih, iteratedDeriv_succ]

lemma evalPos_eulerDerivCLM (φ : SmoothMulCircle γ) {t : ℝ} (ht : 0 < t) :
    (eulerDerivCLM φ).evalPos t = eulerDerivC φ.evalPos t := by
  rw [evalPos_of_pos _ ht, logFun_eulerDerivCLM,
    show deriv φ.logFun (Real.log t) = iteratedDeriv 1 φ.logFun (Real.log t) by
      rw [iteratedDeriv_one],
    ← φ.iterate_eulerDerivC_evalPos 1 ht, Function.iterate_one]

/-- The `m`-th exponential frequency `c_m = 2π i m / log γ`. -/
def expFreq (m : ℤ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (Real.log γ : ℂ)

lemma norm_expFreq (m : ℤ) :
    ‖expFreq (γ := γ) m‖ = 2 * Real.pi * |(m : ℝ)| / Real.log γ := by
  have hT : 0 < Real.log γ := log_gamma_pos (γ := γ)
  simp only [expFreq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
    Real.norm_of_nonneg hT.le]

/-- The `m`-th exponential mode $e_m(t) = \exp(2\pi i m \log t / \log \gamma)$ in
`SmoothMulCircle γ`. -/
def expMode (m : ℤ) : SmoothMulCircle γ where
  logFun x := Complex.exp (expFreq (γ := γ) m * (x : ℂ))
  smooth' :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  periodic' x := by
    change Complex.exp (expFreq (γ := γ) m * ((x + Real.log γ : ℝ) : ℂ)) =
      Complex.exp (expFreq (γ := γ) m * (x : ℂ))
    have hT : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (log_gamma_pos (γ := γ)).ne'
    have hexp : expFreq (γ := γ) m * ((x + Real.log γ : ℝ) : ℂ) =
        expFreq (γ := γ) m * (x : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [Complex.ofReal_add, mul_add]
      congr 1
      simp only [expFreq]
      field_simp [hT]
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp, grind =]
lemma logFun_expMode (m : ℤ) (x : ℝ) :
    (expMode (γ := γ) m).logFun x = Complex.exp (expFreq (γ := γ) m * (x : ℂ)) := rfl

lemma evalPos_expMode (m : ℤ) {t : ℝ} (ht : 0 < t) :
    (expMode (γ := γ) m).evalPos t =
      Complex.exp (2 * Real.pi * Complex.I * m * Real.log t / Real.log γ) := by
  rw [evalPos_of_pos _ ht, logFun_expMode]
  congr 1
  simp only [expFreq]
  ring

lemma logFun_expMode_eq_fourier (m : ℤ) (x : ℝ) :
    (expMode (γ := γ) m).logFun x =
      fourier m (x : AddCircle (Real.log γ)) := by
  rw [logFun_expMode, fourier_coe_apply]
  congr 1
  simp only [expFreq]
  ring

lemma hasDerivAt_expMode_logFun (m : ℤ) (x : ℝ) :
    HasDerivAt (expMode (γ := γ) m).logFun
      (expFreq (γ := γ) m * (expMode (γ := γ) m).logFun x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ expFreq (γ := γ) m * (y : ℂ)) (expFreq (γ := γ) m) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (expFreq (γ := γ) m)
  have h2 := (Complex.hasDerivAt_exp (expFreq (γ := γ) m * (x : ℂ))).comp x h1
  have hfun : (Complex.exp ∘ fun y : ℝ ↦ expFreq (γ := γ) m * (y : ℂ)) =
      (expMode (γ := γ) m).logFun := rfl
  rw [hfun] at h2
  simpa [logFun_expMode, mul_comm] using h2

lemma iteratedDeriv_expMode (m : ℤ) (N : ℕ) (x : ℝ) :
    iteratedDeriv N (expMode (γ := γ) m).logFun x =
      (expFreq (γ := γ) m) ^ N * (expMode (γ := γ) m).logFun x := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv N (expMode (γ := γ) m).logFun =
        fun y ↦ (expFreq (γ := γ) m) ^ N * (expMode (γ := γ) m).logFun y :=
      funext ih
    rw [heq]
    have hd := (hasDerivAt_expMode_logFun (γ := γ) m x).const_mul ((expFreq (γ := γ) m) ^ N)
    rw [hd.deriv, pow_succ, mul_assoc]

lemma norm_logFun_expMode (m : ℤ) (x : ℝ) :
    ‖(expMode (γ := γ) m).logFun x‖ = 1 := by
  rw [logFun_expMode]
  have hre : (expFreq (γ := γ) m * (x : ℂ)).re = 0 := by
    simp only [expFreq]
    have hmul : (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (Real.log γ : ℂ)) * (x : ℂ) =
        ((2 * Real.pi * (m : ℝ) * x / Real.log γ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Exact value of the `N`-th seminorm on the `m`-th exponential mode:
`seminorm N (expMode m) = (2 * π * |m| / log γ) ^ N`. -/
theorem seminorm_expMode (N : ℕ) (m : ℤ) :
    seminorm N (expMode (γ := γ) m) = (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N := by
  have hval (x : ℝ) :
      ‖iteratedDeriv N (expMode (γ := γ) m).logFun x‖ =
        (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N := by
    rw [iteratedDeriv_expMode, norm_mul, norm_pow, norm_expFreq, norm_logFun_expMode, mul_one]
  refine le_antisymm ?_ ?_
  · refine seminorm_le_bound N (expMode m) fun x ↦ ?_
    rw [hval x]
  · rw [← hval 0]
    exact le_seminorm N (expMode m) 0

/-- The `m`-th Fourier coefficient functional on `SmoothMulCircle γ`:
`a_m(φ) = (log γ)⁻¹ ∫_0^{log γ} φ(exp x) exp(-2π i m x / log γ) dx`. -/
def fourierCoeffVal (m : ℤ) (φ : SmoothMulCircle γ) : ℂ :=
  fourierCoeffOn (Real.log_pos hγ.out) φ.logFun m

lemma fourierCoeffVal_eq_integral (m : ℤ) (φ : SmoothMulCircle γ) :
    fourierCoeffVal m φ =
      (1 / Real.log γ) • ∫ x in (0 : ℝ)..Real.log γ,
        fourier (-m) (x : AddCircle (Real.log γ)) * φ.logFun x := by
  simpa [fourierCoeffVal, sub_zero, smul_eq_mul] using
    fourierCoeffOn_eq_integral φ.logFun m (Real.log_pos hγ.out)

lemma norm_fourierCoeffVal_le (m : ℤ) (φ : SmoothMulCircle γ) :
    ‖fourierCoeffVal m φ‖ ≤ seminorm 0 φ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ.out
  rw [fourierCoeffVal_eq_integral, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint : ‖∫ x in (0 : ℝ)..Real.log γ,
      fourier (-m) (x : AddCircle (Real.log γ)) * φ.logFun x‖ ≤
      seminorm 0 φ * |Real.log γ - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    rw [norm_mul, ← logFun_expMode_eq_fourier (γ := γ) (-m) x, norm_logFun_expMode, one_mul]
    exact norm_logFun_le_seminorm_zero φ x
  calc (1 / Real.log γ) * ‖∫ x in (0 : ℝ)..Real.log γ,
        fourier (-m) (x : AddCircle (Real.log γ)) * φ.logFun x‖
      ≤ (1 / Real.log γ) * (seminorm 0 φ * |Real.log γ - 0|) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = seminorm 0 φ := by
        rw [sub_zero, abs_of_pos hT]
        field_simp [hT.ne']

/-- The `m`-th Fourier coefficient as a continuous linear functional in
`StrongDual ℂ (SmoothMulCircle γ)`. -/
def fourierCoeffCLM (m : ℤ) : StrongDual ℂ (SmoothMulCircle γ) :=
  let L : SmoothMulCircle γ →ₗ[ℂ] ℂ :=
    { toFun := fourierCoeffVal m
      map_add' := fun φ ψ ↦ by
        have hf : Continuous (fun x : ℝ ↦
            fourier (-m) (x : AddCircle (Real.log γ)) * φ.logFun x) :=
          ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).mul
            (φ.smooth 0).continuous
        have hg : Continuous (fun x : ℝ ↦
            fourier (-m) (x : AddCircle (Real.log γ)) * ψ.logFun x) :=
          ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).mul
            (ψ.smooth 0).continuous
        simp only [fourierCoeffVal_eq_integral, logFun_add, Pi.add_apply, mul_add]
        rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
          smul_add]
      map_smul' := fun c φ ↦ by
        simp only [fourierCoeffVal, logFun_smul, RingHom.id_apply]
        exact fourierCoeffOn.const_smul φ.logFun c m (Real.log_pos hγ.out) }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded withSeminorms (norm_withSeminorms ℂ ℂ) L fun _ ↦
      ⟨{0}, 1, fun φ ↦ by
        change ‖L φ‖ ≤ (1 : ℝ≥0) • ({0} : Finset ℕ).sup (seminormFamily (γ := γ)) φ
        simp only [Finset.sup_singleton, one_smul, seminormFamily]
        exact norm_fourierCoeffVal_le m φ⟩ }

@[simp, grind =]
lemma fourierCoeffCLM_apply (m : ℤ) (φ : SmoothMulCircle γ) :
    fourierCoeffCLM m φ = fourierCoeffOn (Real.log_pos hγ.out) φ.logFun m := rfl

lemma norm_fourierCoeffCLM_le (m : ℤ) (φ : SmoothMulCircle γ) :
    ‖fourierCoeffCLM m φ‖ ≤ seminorm 0 φ :=
  norm_fourierCoeffVal_le m φ

/-- Lift `φ ∈ SmoothMulCircle γ` to a continuous function on `AddCircle (Real.log γ)`. -/
def toAddCircleCMap (φ : SmoothMulCircle γ) : C(AddCircle (Real.log γ), ℂ) where
  toFun := φ.periodic'.lift
  continuous_toFun := continuous_quot_lift _ (φ.smooth 0).continuous

lemma toAddCircleCMap_coe (φ : SmoothMulCircle γ) (x : ℝ) :
    φ.toAddCircleCMap (x : AddCircle (Real.log γ)) = φ.logFun x :=
  φ.periodic'.lift_coe x

lemma fourierCoeff_toAddCircleCMap (φ : SmoothMulCircle γ) (m : ℤ) :
    have : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ.out⟩
    fourierCoeff (T := Real.log γ) φ.toAddCircleCMap m = fourierCoeffCLM m φ := by
  dsimp only
  have : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ.out⟩
  rw [fourierCoeffCLM_apply, fourierCoeffOn_eq_integral,
    fourierCoeff_eq_intervalIntegral φ.toAddCircleCMap m 0]
  simp only [sub_zero, zero_add, toAddCircleCMap_coe, smul_eq_mul, fourier_coe_apply]

/-- Biorthogonality of `{expMode n}` and `{fourierCoeffCLM m}`:
`fourierCoeffCLM m (expMode n) = if m = n then 1 else 0`. -/
theorem fourierCoeffCLM_expMode (m n : ℤ) :
    fourierCoeffCLM m (expMode (γ := γ) n) = if m = n then 1 else 0 := by
  have : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ.out⟩
  rw [← fourierCoeff_toAddCircleCMap]
  have hfun : (expMode (γ := γ) n).toAddCircleCMap = fourier n := by
    ext z
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      rw [toAddCircleCMap_coe, logFun_expMode_eq_fourier]
  rw [hfun]
  have hff := congr_fun (fourierCoeff_fourier (T := Real.log γ) n) m
  simpa [Pi.single_apply] using hff

/-- Integration by parts:
`fourierCoeffCLM m (eulerDerivCLM φ) = (2π i m / log γ) * fourierCoeffCLM m φ`. -/
lemma fourierCoeffCLM_eulerDerivCLM (m : ℤ) (φ : SmoothMulCircle γ) :
    fourierCoeffCLM m (eulerDerivCLM φ) = expFreq (γ := γ) m * fourierCoeffCLM m φ := by
  by_cases hm : m = 0
  · subst hm
    simp only [expFreq, Int.cast_zero, mul_zero, zero_div, zero_mul]
    change fourierCoeffVal 0 (eulerDerivCLM φ) = 0
    rw [fourierCoeffVal_eq_integral]
    have h1 : ∀ x : ℝ, fourier (-(0 : ℤ)) (x : AddCircle (Real.log γ)) = 1 := by
      intro x; simp
    simp_rw [h1, one_mul, logFun_eulerDerivCLM]
    have hint : ∫ x in (0 : ℝ)..Real.log γ, deriv φ.logFun x =
        φ.logFun (Real.log γ) - φ.logFun 0 :=
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ ((φ.smooth 1).differentiable one_ne_zero x))
        (((φ.smooth 1).continuous_deriv le_rfl).intervalIntegrable _ _)
    have hper : φ.logFun (Real.log γ) = φ.logFun 0 := by
      simpa using φ.periodic' 0
    rw [hint, hper, sub_self, smul_zero]
  · have hT : 0 < Real.log γ := Real.log_pos hγ.out
    have hTC : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hibp := fourierCoeffOn_of_hasDerivAt hT hm
      (f := φ.logFun) (f' := deriv φ.logFun)
      (fun x _ ↦ ((φ.smooth 1).differentiable one_ne_zero x).hasDerivAt)
      (((φ.smooth 1).continuous_deriv le_rfl).intervalIntegrable _ _)
    have hper : φ.logFun (Real.log γ) - φ.logFun 0 = 0 := by
      have hp := φ.periodic' 0
      rw [zero_add] at hp
      rw [hp, sub_self]
    rw [hper, mul_zero, zero_sub, Complex.ofReal_zero, sub_zero] at hibp
    change fourierCoeffOn hT (deriv φ.logFun) m =
      expFreq (γ := γ) m * fourierCoeffOn hT φ.logFun m
    have hden : (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
      simp [hpi, Complex.I_ne_zero, hmC]
    rw [hibp]
    simp only [expFreq]
    field_simp [hTC, hden]

/-- Iterated integration by parts for Fourier coefficients. -/
lemma fourierCoeffCLM_iterate_eulerDerivCLM (N : ℕ) (m : ℤ) (φ : SmoothMulCircle γ) :
    fourierCoeffCLM m (eulerDerivCLM^[N] φ) =
      (expFreq (γ := γ) m) ^ N * fourierCoeffCLM m φ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', fourierCoeffCLM_eulerDerivCLM, ih, pow_succ]
    ring

/-- Rapid decay of Fourier coefficients in terms of the `N`-th seminorm:
`(2π |m| / log γ)^N * ‖a_m(φ)‖ ≤ seminorm N φ`. -/
theorem pow_mul_norm_fourierCoeffCLM_le (N : ℕ) (m : ℤ) (φ : SmoothMulCircle γ) :
    (2 * Real.pi * |(m : ℝ)| / Real.log γ) ^ N * ‖fourierCoeffCLM m φ‖ ≤ seminorm N φ := by
  have h1 := norm_fourierCoeffCLM_le m (eulerDerivCLM^[N] φ)
  rw [fourierCoeffCLM_iterate_eulerDerivCLM, norm_mul, norm_pow, norm_expFreq] at h1
  have hsem : seminorm 0 (eulerDerivCLM^[N] φ) = seminorm N φ := by
    refine le_antisymm ?_ ?_
    · refine seminorm_le_bound 0 _ fun x ↦ ?_
      rw [iteratedDeriv_zero, logFun_iterate_eulerDerivCLM]
      exact le_seminorm N φ x
    · refine seminorm_le_bound N _ fun x ↦ ?_
      have hx := le_seminorm 0 (eulerDerivCLM^[N] φ) x
      rwa [iteratedDeriv_zero, logFun_iterate_eulerDerivCLM] at hx
  rwa [hsem] at h1

/-- Summability of `1 / (1 + m^2)` over `ℤ` (utility bound). -/
lemma summable_inv_one_add_sq_int : Summable (fun m : ℤ ↦ ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹) := by
  have hnat : Summable (fun n : ℕ ↦ ((1 : ℝ) + (n : ℝ) ^ 2)⁻¹) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)
    have h0 : Summable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
        simp [Finset.mem_singleton.not.mp hn]
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) ?_ (hp.add h0)
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte, add_zero]
      have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      exact inv_anti₀ hpos (by linarith)
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa [neg_sq] using hnat

/-- Explicit quantitative bound on the weighted Fourier norm `‖a_m(φ)‖ * seminorm N (expMode m)`. -/
lemma norm_fourierCoeff_mul_seminorm_expMode_le (N : ℕ) (m : ℤ) (φ : SmoothMulCircle γ) :
    ‖fourierCoeffCLM m φ‖ * seminorm N (expMode (γ := γ) m) ≤
      (seminorm N φ + (Real.log γ / (2 * Real.pi)) ^ 2 * seminorm (N + 2) φ) *
        ((1 : ℝ) + (m : ℝ) ^ 2)⁻¹ := by
  have hT : 0 < Real.log γ := log_gamma_pos (γ := γ)
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [seminorm_expMode]
  set c : ℝ := 2 * Real.pi / Real.log γ
  have hc : 0 < c := div_pos hpi hT
  have hfactor : 2 * Real.pi * |(m : ℝ)| / Real.log γ = c * |(m : ℝ)| := by
    simp only [c]; ring
  rw [hfactor]
  have h0 : ‖fourierCoeffCLM m φ‖ * (c * |(m : ℝ)|) ^ N ≤ seminorm N φ := by
    rw [mul_comm, ← hfactor]
    exact pow_mul_norm_fourierCoeffCLM_le N m φ
  have h2 : (m : ℝ) ^ 2 * (‖fourierCoeffCLM m φ‖ * (c * |(m : ℝ)|) ^ N) ≤
      (Real.log γ / (2 * Real.pi)) ^ 2 * seminorm (N + 2) φ := by
    have hpow : (c * |(m : ℝ)|) ^ (N + 2) * ‖fourierCoeffCLM m φ‖ ≤ seminorm (N + 2) φ := by
      rw [← hfactor]
      exact pow_mul_norm_fourierCoeffCLM_le (N + 2) m φ
    have hsq : (c * |(m : ℝ)|) ^ 2 = c ^ 2 * (m : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs]
    have hc_inv : c⁻¹ = Real.log γ / (2 * Real.pi) := by
      simp only [c, inv_div]
    calc (m : ℝ) ^ 2 * (‖fourierCoeffCLM m φ‖ * (c * |(m : ℝ)|) ^ N)
        = (c⁻¹) ^ 2 * ((c * |(m : ℝ)|) ^ (N + 2) * ‖fourierCoeffCLM m φ‖) := by
          rw [pow_add, hsq]
          field_simp [hc.ne']
      _ ≤ (c⁻¹) ^ 2 * seminorm (N + 2) φ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (Real.log γ / (2 * Real.pi)) ^ 2 * seminorm (N + 2) φ := by rw [hc_inv]
  have hpos : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  calc ‖fourierCoeffCLM m φ‖ * (c * |(m : ℝ)|) ^ N * (1 + (m : ℝ) ^ 2)
      = ‖fourierCoeffCLM m φ‖ * (c * |(m : ℝ)|) ^ N +
          (m : ℝ) ^ 2 * (‖fourierCoeffCLM m φ‖ * (c * |(m : ℝ)|) ^ N) := by ring
    _ ≤ seminorm N φ + (Real.log γ / (2 * Real.pi)) ^ 2 * seminorm (N + 2) φ :=
        add_le_add h0 h2

/-- Absolute summability of the Fourier series with respect to every generating seminorm `p_N`. -/
theorem summable_norm_fourierCoeff_mul_seminorm (N : ℕ) (φ : SmoothMulCircle γ) :
    Summable (fun m : ℤ ↦ ‖fourierCoeffCLM m φ‖ * seminorm N (expMode (γ := γ) m)) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg _ _))
    (fun m ↦ norm_fourierCoeff_mul_seminorm_expMode_le N m φ)
    (summable_inv_one_add_sq_int.mul_left _)

/-- Summability of the Fourier coefficients of any `φ ∈ SmoothMulCircle γ`. -/
lemma summable_fourierCoeffCLM (φ : SmoothMulCircle γ) :
    Summable (fun m : ℤ ↦ fourierCoeffCLM m φ) := by
  refine Summable.of_norm ?_
  simpa [seminorm_expMode] using summable_norm_fourierCoeff_mul_seminorm 0 φ

/-- Pointwise Fourier expansion of every derivative `iteratedDeriv N φ.logFun`. -/
lemma hasSum_iteratedDeriv_fourier (N : ℕ) (φ : SmoothMulCircle γ) (x : ℝ) :
    HasSum (fun m : ℤ ↦ fourierCoeffCLM m φ * iteratedDeriv N (expMode (γ := γ) m).logFun x)
      (iteratedDeriv N φ.logFun x) := by
  have : Fact (0 < Real.log γ) := ⟨log_gamma_pos (γ := γ)⟩
  let ψ : SmoothMulCircle γ := eulerDerivCLM^[N] φ
  have hsum : Summable (fourierCoeff (T := Real.log γ) ψ.toAddCircleCMap) := by
    have heq : fourierCoeff (T := Real.log γ) ψ.toAddCircleCMap = fun m ↦ fourierCoeffCLM m ψ :=
      funext (fourierCoeff_toAddCircleCMap ψ)
    rw [heq]
    exact summable_fourierCoeffCLM ψ
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (x : AddCircle (Real.log γ))
  have htarget : ψ.toAddCircleCMap (x : AddCircle (Real.log γ)) = iteratedDeriv N φ.logFun x := by
    rw [toAddCircleCMap_coe, logFun_iterate_eulerDerivCLM]
  rw [htarget] at hpt
  refine hpt.congr_fun fun m ↦ ?_
  rw [fourierCoeff_toAddCircleCMap, fourierCoeffCLM_iterate_eulerDerivCLM,
    smul_eq_mul, iteratedDeriv_expMode, logFun_expMode_eq_fourier]
  ring

/-- The Fourier series $\sum_{m \in \mathbb{Z}} a_m(\phi) e_m$ converges unconditionally to $\phi$
in the Fréchet topology of `SmoothMulCircle γ`. -/
theorem hasSum_fourier_expansion (φ : SmoothMulCircle γ) :
    HasSum (fun m : ℤ ↦ fourierCoeffCLM m φ • expMode (γ := γ) m) φ := by
  have hlog_sum (s : Finset ℤ) :
      (∑ m ∈ s, fourierCoeffCLM m φ • expMode (γ := γ) m).logFun =
        ∑ m ∈ s, fourierCoeffCLM m φ • (expMode (γ := γ) m).logFun := by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s' ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, logFun_add, logFun_smul, ih]
  rw [HasSum, withSeminorms.tendsto_nhds _ _]
  intro N ε hε
  have hsumm := summable_norm_fourierCoeff_mul_seminorm N φ
  have hfin : ∀ᶠ s : Finset ℤ in Filter.atTop,
      ∑' m : ℤ, (if m ∈ s then 0 else
        ‖fourierCoeffCLM m φ‖ * seminorm N (expMode (γ := γ) m)) < ε := by
    have hconv := Metric.tendsto_atTop.mp hsumm.hasSum (ε / 2) (half_pos hε)
    obtain ⟨s₀, hs₀⟩ := hconv
    refine Filter.eventually_atTop.2 ⟨s₀, fun s hs ↦ ?_⟩
    have hsum_s : ∑ m ∈ s, ‖fourierCoeffCLM m φ‖ * seminorm N (expMode (γ := γ) m) +
        ∑' m : ℤ, (if m ∈ s then 0 else
          ‖fourierCoeffCLM m φ‖ * seminorm N (expMode (γ := γ) m)) =
        ∑' m : ℤ, ‖fourierCoeffCLM m φ‖ * seminorm N (expMode (γ := γ) m) := by
      have hsub := hsumm.sum_add_tsum_compl (s := s)
      have hcompl : (∑' m : {x : ℤ // x ∉ (s : Set ℤ)},
          ‖fourierCoeffCLM m.1 φ‖ * seminorm N (expMode (γ := γ) m.1)) =
          ∑' m : ℤ, (if m ∈ s then 0 else
            ‖fourierCoeffCLM m φ‖ * seminorm N (expMode (γ := γ) m)) := by
        rw [← tsum_subtype_eq_of_support_subset (s := (s : Set ℤ)ᶜ)]
        · refine tsum_congr fun m ↦ ?_
          have hm : m.1 ∉ s := m.2
          simp [hm]
        · intro m hm
          rw [Function.mem_support] at hm
          intro hmem
          apply hm
          have hmem' : m ∈ s := hmem
          simp [hmem']
      rw [← hcompl]
      exact hsub
    have hdist := hs₀ s hs
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  filter_upwards [hfin] with s hs
  refine lt_of_le_of_lt ?_ hs
  refine seminorm_le_bound N _ fun x ↦ ?_
  have hsum_x := hasSum_iteratedDeriv_fourier N φ x
  have hfin_deriv : iteratedDeriv N (∑ m ∈ s, fourierCoeffCLM m φ • expMode (γ := γ) m).logFun x =
      ∑ m ∈ s, fourierCoeffCLM m φ * iteratedDeriv N (expMode (γ := γ) m).logFun x := by
    rw [hlog_sum s]
    have hiter := iteratedDeriv_sum (𝕜 := ℝ) (n := N) (I := s)
      (f := fun m ↦ fourierCoeffCLM m φ • (expMode (γ := γ) m).logFun) (x := x)
      (fun m _ ↦ (((expMode (γ := γ) m).smooth N).const_smul (fourierCoeffCLM m φ)).contDiffAt)
    rw [hiter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [iteratedDeriv_const_smul_field, smul_eq_mul]
  have hdiff : iteratedDeriv N ((∑ m ∈ s, fourierCoeffCLM m φ • expMode (γ := γ) m) - φ).logFun x =
      -(∑' m : ℤ, if m ∈ s then (0 : ℂ) else
        fourierCoeffCLM m φ * iteratedDeriv N (expMode (γ := γ) m).logFun x) := by
    have hsub : iteratedDeriv N
        ((∑ m ∈ s, fourierCoeffCLM m φ • expMode (γ := γ) m) - φ).logFun x =
        iteratedDeriv N (∑ m ∈ s, fourierCoeffCLM m φ • expMode (γ := γ) m).logFun x -
          iteratedDeriv N φ.logFun x := by
      have h1 := ((∑ m ∈ s, fourierCoeffCLM m φ • expMode (γ := γ) m).smooth N).contDiffAt (x := x)
      have h2 := (φ.smooth N).contDiffAt (x := x)
      simpa [logFun_sub] using iteratedDeriv_sub (𝕜 := ℝ) (n := N) h1 h2
    rw [hsub, hfin_deriv]
    have hsumm_x : Summable (fun m : ℤ ↦
        fourierCoeffCLM m φ * iteratedDeriv N (expMode (γ := γ) m).logFun x) :=
      hsum_x.summable
    have hsplit : (∑ m ∈ s, fourierCoeffCLM m φ * iteratedDeriv N (expMode (γ := γ) m).logFun x) +
        (∑' m : ℤ, if m ∈ s then (0 : ℂ) else
          fourierCoeffCLM m φ * iteratedDeriv N (expMode (γ := γ) m).logFun x) =
        iteratedDeriv N φ.logFun x := by
      rw [← hsum_x.tsum_eq]
      have hsub' := hsumm_x.sum_add_tsum_compl (s := s)
      have hcompl : (∑' m : {y : ℤ // y ∉ (s : Set ℤ)},
          fourierCoeffCLM m.1 φ * iteratedDeriv N (expMode (γ := γ) m.1).logFun x) =
          ∑' m : ℤ, if m ∈ s then (0 : ℂ) else
            fourierCoeffCLM m φ * iteratedDeriv N (expMode (γ := γ) m).logFun x := by
        rw [← tsum_subtype_eq_of_support_subset (s := (s : Set ℤ)ᶜ)]
        · refine tsum_congr fun m ↦ ?_
          have hm : m.1 ∉ s := m.2
          simp [hm]
        · intro m hm
          rw [Function.mem_support] at hm
          intro hmem
          apply hm
          have hmem' : m ∈ s := hmem
          simp [hmem']
      rw [← hcompl]
      exact hsub'
    rw [← hsplit]
    ring
  rw [hdiff, norm_neg]
  have hsumm_tail : Summable (fun m : ℤ ↦ if m ∈ s then (0 : ℝ) else
      ‖fourierCoeffCLM m φ‖ * seminorm N (expMode (γ := γ) m)) :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by
        split_ifs
        · exact mul_nonneg (norm_nonneg _) (apply_nonneg _ _)
        · exact le_rfl)
      hsumm
  have hnorm_le : ∀ m : ℤ,
      ‖if m ∈ s then (0 : ℂ) else
        fourierCoeffCLM m φ * iteratedDeriv N (expMode (γ := γ) m).logFun x‖ ≤
      if m ∈ s then (0 : ℝ) else
        ‖fourierCoeffCLM m φ‖ * seminorm N (expMode (γ := γ) m) := by
    intro m
    split_ifs
    · simp
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (le_seminorm N (expMode m) x) (norm_nonneg _)
  have hsumm_lhs : Summable (fun m : ℤ ↦
      ‖if m ∈ s then (0 : ℂ) else
        fourierCoeffCLM m φ * iteratedDeriv N (expMode (γ := γ) m).logFun x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hsumm_tail
  exact (norm_tsum_le_tsum_norm hsumm_lhs).trans (hsumm_lhs.tsum_le_tsum hnorm_le hsumm_tail)

/-- Uniqueness of Fourier expansion coefficients in `SmoothMulCircle γ`. -/
theorem eq_fourierCoeffCLM_of_hasSum {c : ℤ → ℂ} {φ : SmoothMulCircle γ}
    (hc : HasSum (fun m : ℤ ↦ c m • expMode (γ := γ) m) φ) (n : ℤ) :
    c n = fourierCoeffCLM n φ := by
  have h1 : HasSum (fun m : ℤ ↦ fourierCoeffCLM n (c m • expMode (γ := γ) m))
      (fourierCoeffCLM n φ) :=
    (fourierCoeffCLM n).hasSum hc
  have h2 : (fun m : ℤ ↦ fourierCoeffCLM n (c m • expMode (γ := γ) m)) =
      fun m : ℤ ↦ if m = n then c n else 0 := by
    ext m
    rw [map_smul, smul_eq_mul, fourierCoeffCLM_expMode]
    by_cases hmn : m = n
    · subst hmn; simp
    · have hnm : n ≠ m := Ne.symm hmn
      simp [hmn, hnm]
  rw [h2] at h1
  exact (hasSum_ite_eq n (c n)).unique h1

end SmoothMulCircle

end SmoothMulCircleDef

end PeriodicSchauder
