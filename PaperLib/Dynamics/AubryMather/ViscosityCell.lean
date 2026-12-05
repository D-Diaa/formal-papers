module

public import PaperLib.Dynamics.AubryMather.Torus
public import PaperLib.Dynamics.Hamiltonian.LaxOleinik.Viscosity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Periodic Hamilton–Jacobi Viscosity Cell and Discounted Theory

Periodic Hamilton–Jacobi viscosity cell and discounted theory on `EuclideanSpace ℝ (Fin d)`,
bridging `Dynamics.IsHJViscositySolution` and `Dynamics.backwardLaxOleinik`: dual-coordinate bridge
(`hamToDual`), cell & discounted viscosity predicates with `[NeZero d]` witnesses, uniform
Lipschitz regularity, smooth periodic mollification & AC action bounds, Crandall–Ishii–Lions
doubling comparison and uniqueness, uniform stability & vanishing-discount limit, and backward
Lax–Oleinik upper semicontinuity & evolutive comparison.

## Main declarations
- `Dynamics.hamToDual`, `Dynamics.isHJViscositySubsolution_hamToDual_iff`,
  `Dynamics.isHJViscositySupersolution_hamToDual_iff`: dual-coordinate bridge to
  `Dynamics.IsHJViscositySolution`.
- `Dynamics.IsDiscountedHJSubsolution`, `Dynamics.IsDiscountedHJSupersolution`,
  `Dynamics.IsPeriodicViscosityCellSolution`, `Dynamics.IsPeriodicDiscountedViscositySolution`:
  periodic cell and discounted Hamilton–Jacobi viscosity predicates with `[NeZero d]` witnesses.
- `Dynamics.lipschitz_of_isHJViscositySubsolution`,
  `Dynamics.lipschitz_of_isDiscountedHJSubsolution`, `Dynamics.exists_smooth_approx_subsolution`,
  `Dynamics.sub_le_action_of_isHJViscositySubsolution`: Lipschitz regularity, smooth periodic
  mollification, and absolutely continuous curve action bounds.
- `Dynamics.le_of_isDiscountedHJSubsolution_supersolution`,
  `Dynamics.eq_of_isPeriodicDiscountedViscositySolution`: Crandall–Ishii–Lions doubling comparison
  and uniqueness for periodic discounted viscosity solutions.
- `Dynamics.isPeriodicViscosityCellSolution_of_tendstoUniformly_discounted`,
  `Dynamics.upperSemicontinuousOn_backwardLaxOleinik`,
  `Dynamics.backwardLaxOleinik_add_mul_le_of_isHJViscositySupersolution`: vanishing-discount
  stability and evolutive Lax–Oleinik comparison.
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Convolution NNReal RealInnerProductSpace

/-! ### Dual-coordinate bridge, periodic cell and discounted viscosity predicates -/

section DualBridge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Convert `H : E × E → ℝ` to dual covector coordinates `E → StrongDual ℝ E → ℝ`. -/
noncomputable def hamToDual (H : E × E → ℝ) (x : E) (p : StrongDual ℝ E) : ℝ :=
  H (x, (toDual ℝ E).symm p)

lemma hamToDual_def (H : E × E → ℝ) : hamToDual H = fun x p ↦ H (x, (toDual ℝ E).symm p) := rfl

@[simp, grind =] lemma hamToDual_apply (H : E × E → ℝ) (x : E) (p : StrongDual ℝ E) :
    hamToDual H x p = H (x, (toDual ℝ E).symm p) := rfl

lemma hamToDual_toDual (H : E × E → ℝ) (x p : E) :
    hamToDual H x (toDual ℝ E p) = H (x, p) := by simp [hamToDual_apply]

/-- Gradient characterization of `Dynamics.IsHJViscositySubsolution (hamToDual H) Ω u c`. -/
theorem isHJViscositySubsolution_hamToDual_iff {H : E × E → ℝ} {Ω : Set E} {u : E → ℝ} {c : ℝ} :
    IsHJViscositySubsolution (hamToDual H) Ω u c ↔ ∀ x₀ ∈ Ω, ∀ φ : E → ℝ,
      DifferentiableAt ℝ φ x₀ → IsLocalMax (fun x ↦ u x - φ x) x₀ →
        H (x₀, gradient φ x₀) ≤ c := Iff.rfl

/-- Gradient characterization of `Dynamics.IsHJViscositySupersolution (hamToDual H) Ω u c`. -/
theorem isHJViscositySupersolution_hamToDual_iff {H : E × E → ℝ} {Ω : Set E} {u : E → ℝ} {c : ℝ} :
    IsHJViscositySupersolution (hamToDual H) Ω u c ↔ ∀ x₀ ∈ Ω, ∀ ψ : E → ℝ,
      DifferentiableAt ℝ ψ x₀ → IsLocalMin (fun x ↦ u x - ψ x) x₀ →
        c ≤ H (x₀, gradient ψ x₀) := Iff.rfl

/-- Crandall–Lions **discounted viscosity subsolution** of `δ u(x) + H(x, ∇u(x)) = f(x)`. -/
def IsDiscountedHJSubsolution (H : E × E → ℝ) (δ : ℝ) (f u : E → ℝ) : Prop :=
  ∀ x₀ : E, ∀ φ : E → ℝ, DifferentiableAt ℝ φ x₀ → IsLocalMax (fun x ↦ u x - φ x) x₀ →
    δ * u x₀ + H (x₀, gradient φ x₀) ≤ f x₀

lemma isDiscountedHJSubsolution_def (H : E × E → ℝ) (δ : ℝ) (f u : E → ℝ) :
    IsDiscountedHJSubsolution H δ f u = (∀ x₀ : E, ∀ φ : E → ℝ, DifferentiableAt ℝ φ x₀ →
      IsLocalMax (fun x ↦ u x - φ x) x₀ → δ * u x₀ + H (x₀, gradient φ x₀) ≤ f x₀) := rfl

@[simp, grind =] lemma isDiscountedHJSubsolution_iff {H : E × E → ℝ} {δ : ℝ} {f u : E → ℝ} :
    IsDiscountedHJSubsolution H δ f u ↔ ∀ x₀ : E, ∀ φ : E → ℝ, DifferentiableAt ℝ φ x₀ →
      IsLocalMax (fun x ↦ u x - φ x) x₀ → δ * u x₀ + H (x₀, gradient φ x₀) ≤ f x₀ := Iff.rfl

/-- Crandall–Lions **discounted viscosity supersolution** of `δ u(x) + H(x, ∇u(x)) = f(x)`. -/
def IsDiscountedHJSupersolution (H : E × E → ℝ) (δ : ℝ) (f u : E → ℝ) : Prop :=
  ∀ x₀ : E, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ → IsLocalMin (fun x ↦ u x - ψ x) x₀ →
    f x₀ ≤ δ * u x₀ + H (x₀, gradient ψ x₀)

lemma isDiscountedHJSupersolution_def (H : E × E → ℝ) (δ : ℝ) (f u : E → ℝ) :
    IsDiscountedHJSupersolution H δ f u = (∀ x₀ : E, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ →
      IsLocalMin (fun x ↦ u x - ψ x) x₀ → f x₀ ≤ δ * u x₀ + H (x₀, gradient ψ x₀)) := rfl

@[simp, grind =] lemma isDiscountedHJSupersolution_iff {H : E × E → ℝ} {δ : ℝ} {f u : E → ℝ} :
    IsDiscountedHJSupersolution H δ f u ↔ ∀ x₀ : E, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ →
      IsLocalMin (fun x ↦ u x - ψ x) x₀ → f x₀ ≤ δ * u x₀ + H (x₀, gradient ψ x₀) := Iff.rfl
end DualBridge

section PeriodicPredicates
variable {d : ℕ}

/-- Continuous `ℤ^d`-periodic viscosity solution of the cell equation `H(x, ∇u(x)) = c`. -/
def IsPeriodicViscosityCellSolution (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) : Prop :=
  Continuous u ∧ IsLatticePeriodic u ∧ IsHJViscositySolution (hamToDual H) Set.univ u c

lemma isPeriodicViscosityCellSolution_def
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) : IsPeriodicViscosityCellSolution H u c =
      (Continuous u ∧ IsLatticePeriodic u ∧ IsHJViscositySolution (hamToDual H) Set.univ u c) := rfl

@[simp, grind =] lemma isPeriodicViscosityCellSolution_iff
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ} : IsPeriodicViscosityCellSolution H u c ↔
      Continuous u ∧ IsLatticePeriodic u ∧ IsHJViscositySolution (hamToDual H) Set.univ u c :=
  Iff.rfl

/-- Continuous `ℤ^d`-periodic viscosity solution of `δ u(x) + H(x, ∇u(x)) = 0`. -/
def IsPeriodicDiscountedViscositySolution
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous u ∧ IsLatticePeriodic u ∧
    IsDiscountedHJSubsolution H δ 0 u ∧ IsDiscountedHJSupersolution H δ 0 u

lemma isPeriodicDiscountedViscositySolution_def
    (H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : IsPeriodicDiscountedViscositySolution H δ u =
      (Continuous u ∧ IsLatticePeriodic u ∧
        IsDiscountedHJSubsolution H δ 0 u ∧ IsDiscountedHJSupersolution H δ 0 u) := rfl

@[simp, grind =] lemma isPeriodicDiscountedViscositySolution_iff
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} : IsPeriodicDiscountedViscositySolution H δ u ↔
      Continuous u ∧ IsLatticePeriodic u ∧
        IsDiscountedHJSubsolution H δ 0 u ∧ IsDiscountedHJSupersolution H δ 0 u := Iff.rfl

/-- Positive and negative witnesses for `Dynamics.IsPeriodicViscosityCellSolution` (`d ≠ 0`). -/
theorem exists_isPeriodicViscosityCellSolution_and_not [NeZero d] :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPeriodicViscosityCellSolution (fun xp ↦ (1 / 2 : ℝ) * ‖xp.2‖ ^ 2) u₁ 0 ∧
      ¬ IsPeriodicViscosityCellSolution (fun xp ↦ (1 / 2 : ℝ) * ‖xp.2‖ ^ 2) u₂ 0 :=
  ⟨fun _ ↦ 0, fun x ↦ x 0, ⟨continuous_const, isLatticePeriodic_const 0,
    fun x₀ _ φ _ hm ↦ by
      have hmin : IsLocalMin φ x₀ := by simpa only [zero_sub, neg_neg] using hm.neg
      change (1 / 2 : ℝ) * ‖gradient φ x₀‖ ^ 2 ≤ 0
      simp [show gradient φ x₀ = 0 by simp [gradient, hmin.fderiv_eq_zero]],
    fun x₀ _ ψ _ _ ↦ by change (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖gradient ψ x₀‖ ^ 2; positivity⟩,
    fun h ↦ not_isLatticePeriodic_coord_zero h.2.1⟩

/-- Positive and negative witnesses for discounted viscosity predicates. -/
theorem exists_isPeriodicDiscountedViscositySolution_and_not :
    ∃ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin d) → ℝ,
      IsPeriodicDiscountedViscositySolution (fun xp ↦ (1 / 2 : ℝ) * ‖xp.2‖ ^ 2) 1 u₁ ∧
      ¬ IsDiscountedHJSubsolution (fun xp ↦ (1 / 2 : ℝ) * ‖xp.2‖ ^ 2) 1 0 u₂ ∧
      ¬ IsDiscountedHJSupersolution (fun xp ↦ (1 / 2 : ℝ) * ‖xp.2‖ ^ 2) 1 0 u₃ := by
  have hg0 : ∀ c : ℝ, gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) 0 = 0 := fun _ ↦ by
    simp [gradient]
  refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ -1, ⟨continuous_const, isLatticePeriodic_const 0,
    fun x₀ φ _ hm ↦ by
      have hmin : IsLocalMin φ x₀ := by simpa only [zero_sub, neg_neg] using hm.neg
      simp [show gradient φ x₀ = 0 by simp [gradient, hmin.fderiv_eq_zero]],
    fun _ _ _ _ ↦ by simp only [Pi.zero_apply, mul_zero, zero_add]; positivity⟩,
    fun h ↦ by
      have h1 := h 0 _ (differentiableAt_const 1) (Eventually.of_forall fun _ ↦ by simp)
      simp [hg0] at h1; linarith,
    fun h ↦ by
      have h1 := h 0 _ (differentiableAt_const (-1)) (Eventually.of_forall fun _ ↦ by simp)
      simp [hg0] at h1; linarith⟩

/-- Uniform continuity of a continuous phase lattice-periodic map on `univ ×ˢ closedBall 0 R`. -/
theorem IsPhaseLatticePeriodic.uniformContinuousOn_closedBall {α : Type*} [UniformSpace α]
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → α}
    (hH_per : IsPhaseLatticePeriodic H) (hH_cont : Continuous H) (R : ℝ) :
    UniformContinuousOn H (Set.univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have huc := IsCompact.uniformContinuousOn_of_continuous
    (isCompact_univ.prod (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
    (hH_per.continuous_descendPhasePeriodic hH_cont).continuousOn
  rw [show H = descendPhasePeriodic H ∘
      Prod.map (toUnitAddTorus (d := d)) (id : EuclideanSpace ℝ (Fin d) → _) from
    funext fun p ↦ (hH_per.descendPhasePeriodic_toUnitAddTorus p.1 p.2).symm]
  exact huc.comp (uniformContinuous_toUnitAddTorus.prodMap uniformContinuous_id).uniformContinuousOn
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩

/-- Lattice periodicity of `backwardLaxOleinik L t u`. -/
theorem IsLatticePeriodic.backwardLaxOleinik
    {L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_per : IsPhaseLatticePeriodic L) (hu_per : IsLatticePeriodic u) (t : ℝ) :
    IsLatticePeriodic (Dynamics.backwardLaxOleinik L t u) := fun x k ↦ by
  by_cases ht : 0 < t
  · rw [backwardLaxOleinik_of_pos ht, backwardLaxOleinik_of_pos ht]; congr 1
    have hsub : ∀ (m : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)),
        laxOleinikActionSet L u t (intShift m y) ⊆ laxOleinikActionSet L u t y := by
      rintro m y _ ⟨γ, hγ, hγx, rfl⟩
      have hd : ∀ s, deriv (fun s ↦ intShift (-m) (γ s)) s = deriv γ s := fun _ ↦ by
        simpa only [intShift_def] using deriv_add_const (intLatticeVec (-m))
      exact ⟨fun s ↦ intShift (-m) (γ s),
        by simpa only [intShift_def] using hγ.add (.of_contDiffOn contDiffOn_const),
        by simp [hγx], by simp_rw [hu_per (γ 0) (-m), hd, hL_per _ _ (-m)]⟩
    exact Subset.antisymm (hsub k x) (by simpa using hsub (-k) (intShift k x))
  · rw [not_lt] at ht
    rw [backwardLaxOleinik_of_nonpos ht, backwardLaxOleinik_of_nonpos ht]; exact hu_per x k
end PeriodicPredicates

/-! ### Smooth test-function gradients and uniform Lipschitz regularity -/

section TestGradients
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_comp_norm_sub_sq {g : ℝ → ℝ} {g' : ℝ} (x₀ x : E)
    (hg : HasDerivAt g g' (‖x - x₀‖ ^ 2)) :
    DifferentiableAt ℝ (fun y : E ↦ g (‖y - x₀‖ ^ 2)) x ∧
      gradient (fun y : E ↦ g (‖y - x₀‖ ^ 2)) x = (2 * g') • (x - x₀) := by
  have hsq : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2) (2 • innerSL ℝ (x - x₀)) x := by
    simpa [Function.comp_def] using
      (hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
  have hfull : HasFDerivAt (fun y : E ↦ g (‖y - x₀‖ ^ 2)) (toDual ℝ E ((2 * g') • (x - x₀))) x :=
    (hg.comp_hasFDerivAt x hsq).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply, toDual_apply_apply,
        inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; ring)
  exact ⟨hfull.differentiableAt, by simpa using hfull.hasGradientAt.gradient⟩

private lemma hasGradientAt_mul_sqrt_norm_sub_sq (c : ℝ) {η : ℝ} (hη : 0 < η) (x₀ x : E) :
    DifferentiableAt ℝ (fun y : E ↦ c * Real.sqrt (‖y - x₀‖ ^ 2 + η ^ 2)) x ∧
      gradient (fun y : E ↦ c * Real.sqrt (‖y - x₀‖ ^ 2 + η ^ 2)) x =
        (c / Real.sqrt (‖x - x₀‖ ^ 2 + η ^ 2)) • (x - x₀) := by
  have hs : 0 < ‖x - x₀‖ ^ 2 + η ^ 2 := by positivity
  have h := hasGradientAt_comp_norm_sub_sq x₀ x (((Real.hasStrictDerivAt_sqrt hs.ne').hasDerivAt
    |>.comp (‖x - x₀‖ ^ 2) ((hasDerivAt_id _).add_const (η ^ 2))).const_mul c)
  exact ⟨h.1, h.2.trans <| congrArg (· • (x - x₀))
    (by have hne := (Real.sqrt_pos.mpr hs).ne'; field_simp [hne])⟩

private lemma hasGradientAt_const_add_half_norm_sq (c₀ α : ℝ) (y x : E) :
    DifferentiableAt ℝ (fun z : E ↦ c₀ + (α / 2) * ‖z - y‖ ^ 2) x ∧
      gradient (fun z : E ↦ c₀ + (α / 2) * ‖z - y‖ ^ 2) x = α • (x - y) := by
  simpa [mul_div_cancel₀] using hasGradientAt_comp_norm_sub_sq y x
    (((hasDerivAt_id (‖x - y‖ ^ 2)).const_mul (α / 2)).const_add c₀)

private lemma hasGradientAt_const_sub_half_norm_sq (c₀ α : ℝ) (x y : E) :
    DifferentiableAt ℝ (fun z : E ↦ c₀ - (α / 2) * ‖x - z‖ ^ 2) y ∧
      gradient (fun z : E ↦ c₀ - (α / 2) * ‖x - z‖ ^ 2) y = α • (x - y) := by
  rw [show (fun z : E ↦ c₀ - (α / 2) * ‖x - z‖ ^ 2) = fun z ↦ c₀ + (-α / 2) * ‖z - x‖ ^ 2 from
      funext fun z ↦ by rw [norm_sub_rev x z]; ring,
    show α • (x - y) = (-α) • (y - x) by rw [neg_smul, ← smul_neg, neg_sub]]
  exact hasGradientAt_const_add_half_norm_sq c₀ (-α) x y
end TestGradients

section LipschitzFiniteDim
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Uniform Lipschitz regularity of viscosity subsolutions.** -/
theorem lipschitz_of_isHJViscositySubsolution {H : E × E → ℝ} {u : E → ℝ} {c K : ℝ}
    (hu_cont : Continuous u) (hu_bdd : ∃ B : ℝ, ∀ x : E, |u x| ≤ B) (hK : 0 < K)
    (hcoerc : ∀ x p : E, K ≤ ‖p‖ → c < H (x, p))
    (hsub : IsHJViscositySubsolution (hamToDual H) Set.univ u c) (x y : E) :
    |u x - u y| ≤ K * ‖x - y‖ := by
  obtain ⟨B, hB⟩ := hu_bdd; have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hstep : ∀ x₀ z : E, u z - u x₀ ≤ K * ‖z - x₀‖ := fun x₀ z ↦ by
    suffices hstrict : ∀ K' : ℝ, K < K' → u z - u x₀ ≤ K' * ‖z - x₀‖ by
      rcases eq_or_ne z x₀ with rfl | hz; · simp
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hpos : 0 < ‖z - x₀‖ := norm_sub_pos_iff.mpr hz
      simpa [add_mul, div_mul_cancel₀ _ hpos.ne'] using
        hstrict (K + ε / ‖z - x₀‖) (by linarith [div_pos hε hpos])
    intro K' hK'; have hK'0 : 0 < K' := hK.trans hK'; have hd : 0 < K' ^ 2 - K ^ 2 := by nlinarith
    set C : ℝ := K / Real.sqrt (K' ^ 2 - K ^ 2); have hC0 : 0 < C := by positivity
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, huδ⟩ := Metric.continuousAt_iff.mp (hu_cont.continuousAt (x := x₀)) (ε / 2)
      (by positivity)
    set η : ℝ := min (δ / (2 * C)) (ε / (2 * K')); have hη : 0 < η := by positivity
    let φ : E → ℝ := fun q ↦ K' * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2)
    set R : ℝ := (2 * B + K' * η + 1) / K'; have hR : 0 < R := by positivity
    obtain ⟨x_s, _, hx_max⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hR.le⟩ (by fun_prop : Continuous fun q ↦ u q - φ q).continuousOn
    have hglobal : ∀ q : E, u q - φ q ≤ u x_s - φ x_s := fun q ↦ by
      by_cases hq : q ∈ closedBall x₀ R; · exact hx_max hq
      have hwx₀ : u x₀ - φ x₀ ≤ u x_s - φ x_s := hx_max (mem_closedBall_self hR.le)
      have hφq : 2 * B + K' * η + 1 < φ q := by
        rw [← mul_div_cancel₀ (2 * B + K' * η + 1) hK'0.ne']
        exact (mul_lt_mul_of_pos_left (by simpa only [mem_closedBall, dist_eq_norm, not_le]
          using hq : R < ‖q - x₀‖) hK'0).trans_le (mul_le_mul_of_nonneg_left
            (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg η])) hK'0.le)
      linarith [(abs_le.mp (hB q)).2, (abs_le.mp (hB x₀)).1,
        show φ x₀ = K' * η by simp [φ, Real.sqrt_sq hη.le]]
    have hgrad := hasGradientAt_mul_sqrt_norm_sub_sq K' hη x₀ x_s
    have hs_pos : 0 < Real.sqrt (‖x_s - x₀‖ ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hgn : ‖gradient φ x_s‖ < K := by
      by_contra hge; exact (hcoerc x_s _ (not_lt.mp hge)).not_ge
        (isHJViscositySubsolution_hamToDual_iff.mp hsub x_s (mem_univ _) φ hgrad.1
          (Eventually.of_forall hglobal))
    rw [hgrad.2, norm_smul, Real.norm_of_nonneg (div_nonneg hK'0.le hs_pos.le),
      div_mul_eq_mul_div, div_lt_iff₀ hs_pos] at hgn
    have hsq := pow_lt_pow_left₀ hgn (by positivity) two_ne_zero
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have hx_dist : ‖x_s - x₀‖ ≤ C * η := by
      have : ‖x_s - x₀‖ ^ 2 ≤ (C * η) ^ 2 := by
        rw [show (C * η) ^ 2 = K ^ 2 * η ^ 2 / (K' ^ 2 - K ^ 2) by
          dsimp only [C]; rw [mul_pow, div_pow, Real.sq_sqrt hd.le]; ring, le_div_iff₀ hd]; linarith
      nlinarith [norm_nonneg (x_s - x₀), mul_nonneg hC0.le hη.le]
    have h1 : C * η ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hC0.le).trans_eq (by field_simp [hC0.ne'])
    have hKη : K' * η ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hK'0.le).trans_eq (by field_simp [hK'0.ne'])
    linarith [hglobal z, show 0 ≤ φ x_s by positivity,
      (abs_lt.mp (by simpa only [Real.dist_eq] using huδ (by rw [dist_eq_norm]; linarith) :
        |u x_s - u x₀| < ε / 2)).2,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith [norm_nonneg (z - x₀), hη.le]⟩ :
        Real.sqrt (‖z - x₀‖ ^ 2 + η ^ 2) ≤ ‖z - x₀‖ + η) hK'0.le]
  exact abs_sub_le_iff.mpr ⟨hstep y x, by simpa only [norm_sub_rev] using hstep x y⟩

/-- Under uniform coercivity of `H`, every bounded continuous viscosity subsolution is Lipschitz. -/
theorem exists_lipschitz_of_isHJViscositySubsolution {H : E × E → ℝ} {u : E → ℝ} {c : ℝ}
    (hu_cont : Continuous u) (hu_bdd : ∃ B : ℝ, ∀ x : E, |u x| ≤ B)
    (hH_coerc : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x p : E, R ≤ ‖p‖ → M ≤ H (x, p))
    (hsub : IsHJViscositySubsolution (hamToDual H) Set.univ u c) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : E, |u x - u y| ≤ K * ‖x - y‖ := by
  obtain ⟨K, hK, ht⟩ := hH_coerc (c + 1)
  exact ⟨K, hK, lipschitz_of_isHJViscositySubsolution hu_cont hu_bdd hK
    (fun x p hp ↦ by linarith [ht x p hp]) hsub⟩

/-- **Uniform Lipschitz regularity for discounted viscosity subsolutions.** -/
theorem lipschitz_of_isDiscountedHJSubsolution {H : E × E → ℝ} {δ B K : ℝ} {u : E → ℝ}
    (hu_cont : Continuous u) (hu_bdd : ∀ x : E, |u x| ≤ B) (hK : 0 < K)
    (hcoerc : ∀ x p : E, K ≤ ‖p‖ → |δ| * B < H (x, p))
    (hsub : IsDiscountedHJSubsolution H δ 0 u) (x y : E) : |u x - u y| ≤ K * ‖x - y‖ :=
  lipschitz_of_isHJViscositySubsolution hu_cont ⟨B, hu_bdd⟩ hK hcoerc (fun x₀ _ φ hφ hmax ↦ by
    have hle := hsub x₀ φ hφ hmax; simp only [Pi.zero_apply] at hle
    have habs : |δ * u x₀| ≤ |δ| * B :=
      (abs_mul δ (u x₀)).trans_le (mul_le_mul_of_nonneg_left (hu_bdd x₀) (abs_nonneg δ))
    change H (x₀, gradient φ x₀) ≤ |δ| * B; linarith [(abs_le.mp habs).1]) x y
end LipschitzFiniteDim

/-! ### Mollification subsolution estimates and action bounds along AC curves -/

section Mollification
variable {d : ℕ} {H L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {u g : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma lipschitzWith_of_abs_sub_le {K : ℝ} (hu_lip : ∀ x y, |u x - u y| ≤ K * ‖x - y‖) :
    LipschitzWith ⟨max K 0, le_max_right K 0⟩ u := LipschitzWith.of_dist_le_mul fun x y ↦ by
  rw [Real.dist_eq, dist_eq_norm]
  exact (hu_lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _))

private lemma abs_sub_lt_of_strip_uc {R δ ε : ℝ} {x y p : EuclideanSpace ℝ (Fin d)}
    (hH_uc : ∀ a ∈ Set.univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
      ∀ b ∈ Set.univ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        dist a b < δ → dist (H a) (H b) < ε)
    (hp : ‖p‖ ≤ R) (hxy : ‖x - y‖ < δ) : |H (x, p) - H (y, p)| < ε := by
  have hm : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by simpa [mem_closedBall] using hp
  simpa only [Real.dist_eq] using hH_uc (x, p) ⟨mem_univ _, hm⟩ (y, p) ⟨mem_univ _, hm⟩
    (by rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm])

private lemma exists_smooth_approx_of_ae_subsolution {K c ε : ℝ}
    (hH_cont : Continuous H) (hH_per : IsPhaseLatticePeriodic H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (fun p ↦ H (x, p)))
    (hu_per : IsLatticePeriodic u) (hu_lip : ∀ x y, |u x - u y| ≤ K * ‖x - y‖)
    (hg_cont : Continuous g) (hg_per : IsLatticePeriodic g)
    (hae : ∀ᵐ z : EuclideanSpace ℝ (Fin d) ∂volume, g z + H (z, gradient u z) ≤ c) (hε : 0 < ε) :
    ∃ (ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))),
      let v : EuclideanSpace ℝ (Fin d) → ℝ := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u
      ContDiff ℝ 1 v ∧ IsLatticePeriodic v ∧ (∀ x, |v x - u x| ≤ ε) ∧
        ∀ x, (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x + H (x, gradient v x) ≤ c + ε := by
  let E := EuclideanSpace ℝ (Fin d); let K' : ℝ≥0 := ⟨max K 0, le_max_right K 0⟩
  have hK'_lip : LipschitzWith K' u := lipschitzWith_of_abs_sub_le hu_lip
  obtain ⟨δ, hδ, hHδ⟩ :=
    Metric.uniformContinuousOn_iff.mp (hH_per.uniformContinuousOn_closedBall hH_cont (K' : ℝ)) ε hε
  set r : ℝ := min (δ / 2) (ε / (K' + 1)); have hr : 0 < r := lt_min (by positivity) (by positivity)
  let ρ : ContDiffBump (0 : E) := ContDiffBump.shrinking hr 0
  have hrOut : ρ.rOut = r := by simp [ρ]
  let v : E → ℝ := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u
  refine ⟨ρ, ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ρ.contDiff_normed hK'_lip.continuous.locallyIntegrable, fun x k ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [convolution_def, lsmul_apply]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only; rw [show intShift k x - y = intShift k (x - y) by ext i; simp; ring, hu_per])
  · rw [← Real.dist_eq]
    have hd : dist (v x) (u x) ≤ K' * r := ρ.dist_normed_convolution_le (μ := (volume : Measure E))
      hK'_lip.continuous.aestronglyMeasurable fun y hy ↦ by
        rw [mem_ball, hrOut] at hy
        exact (hK'_lip.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy.le K'.coe_nonneg)
    exact (hd.trans ((mul_le_mul_of_nonneg_right (by linarith : (K' : ℝ) ≤ K' + 1) hr.le).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)))).trans_eq
      (mul_div_cancel₀ ε (by positivity))
  · have hae_diff : ∀ᵐ z : E ∂volume, DifferentiableAt ℝ u z := hK'_lip.ae_differentiableAt
    have hnorm_grad : ∀ᵐ z : E ∂volume, ‖gradient u z‖ ≤ (K' : ℝ) := hae_diff.mono fun z _ ↦ by
      simpa only [gradient, LinearIsometryEquiv.norm_map] using
        norm_fderiv_le_of_lipschitz ℝ hK'_lip (x₀ := z)
    have hgrad_meas : AEStronglyMeasurable (gradient u) volume := by
      let b := EuclideanSpace.basisFun (Fin d) ℝ
      have hae_sum : gradient u =ᵐ[volume] fun z ↦ ∑ i : Fin d, lineDeriv ℝ u z (b i) • b i :=
        hae_diff.mono fun z hz ↦ ext_inner_right ℝ fun w ↦ by
          rw [inner_gradient_left, sum_inner]; conv_lhs => rw [← b.sum_repr' w, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, real_inner_smul_left, hz.lineDeriv_eq_fderiv, smul_eq_mul, mul_comm]
      exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (measurable_lineDeriv hK'_lip.continuous).aestronglyMeasurable.smul
          aestronglyMeasurable_const).congr hae_sum.symm
    let ν : Measure E := volume.withDensity (fun y ↦ ENNReal.ofReal (ρ.normed volume y))
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal ρ.integrable_normed
          (Eventually.of_forall ρ.nonneg_normed), ρ.integral_normed, ENNReal.ofReal_one]⟩
    have hmp := Measure.measurePreserving_sub_left (volume : Measure E) x
    have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous _ _
    have hsn := hmp.quasiMeasurePreserving.ae hnorm_grad
    have hgm := hgrad_meas.comp_measurePreserving hmp
    have hsn_ν := hsn.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hν_ac)
    have hdm : Measurable (fun y : E ↦ ENNReal.ofReal (ρ.normed volume y)) :=
      ENNReal.measurable_ofReal.comp ρ.continuous_normed.measurable
    have hν_int : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F),
        ∫ y, f y ∂ν = ∫ y, ρ.normed volume y • f y ∂volume := fun f ↦ by
      dsimp only [ν]; rw [integral_withDensity_eq_integral_toReal_smul hdm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (ρ.nonneg_normed y)])
    have hint : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (M : ℝ),
        AEStronglyMeasurable f volume → (∀ᵐ y : E ∂volume, ‖f y‖ ≤ M) →
        Integrable (fun y : E ↦ ρ.normed volume y • f y) volume := fun f M hf hM ↦
      (ρ.integrable_normed.mul_const M).mono' (ρ.continuous_normed.aestronglyMeasurable.smul hf)
        (hM.mono fun y hy ↦ by
          rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed y)]
          exact mul_le_mul_of_nonneg_left hy (ρ.nonneg_normed y))
    have hgv : gradient v x = ∫ y, gradient u (x - y) ∂ν := by
      rw [hν_int (fun y ↦ gradient u (x - y))]; refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, hK'_lip.fderiv_normed_convolution_apply ρ x w, convolution_def,
        real_inner_comm, ← toDual_apply_apply (𝕜 := ℝ) (E := E),
        ← (toDual ℝ E w).integral_comp_comm (hint (fun y ↦ gradient u (x - y)) (K' : ℝ) hgm hsn)]
      exact integral_congr_ae ((hmp.quasiMeasurePreserving.ae hae_diff).mono fun y hy ↦ by
        simp only [lsmul_apply, smul_eq_mul, toDual_apply_apply, inner_smul_right,
          hy.lineDeriv_eq_fderiv]; rw [real_inner_comm, inner_gradient_left])
    obtain ⟨M_H, _, hMH⟩ := hH_per.exists_bound_on_ball hH_cont K'.coe_nonneg
    obtain ⟨B_g, _, hBg⟩ := hg_per.exists_abs_le hg_cont
    have hHs : Continuous (fun p : E ↦ H (x, p)) :=
      hH_cont.comp (continuous_const.prodMk continuous_id)
    have h1 := (hH_conv x).map_integral_le hHs.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _)
      ((integrable_const (K' : ℝ)).mono' (hgm.mono_ac hν_ac) hsn_ν)
      ((integrable_const M_H).mono' (hHs.comp_aestronglyMeasurable (hgm.mono_ac hν_ac))
        (hsn_ν.mono fun y hy ↦ hMH x _ hy))
    dsimp only [Function.comp_def] at h1; rw [← hgv, hν_int] at h1; simp only [smul_eq_mul] at h1
    have hH_int := hint (fun y ↦ H (x, gradient u (x - y))) M_H
      (hHs.comp_aestronglyMeasurable hgm) (hsn.mono fun y hy ↦ hMH x _ hy)
    have hg_int := hint (fun y ↦ g (x - y)) B_g
      (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hBg (x - y))
    simp only [smul_eq_mul] at hH_int hg_int
    have hmono := integral_mono_ae (hg_int.add hH_int) (ρ.integrable_normed.mul_const (c + ε))
      (by filter_upwards [hsn, hmp.quasiMeasurePreserving.ae hae] with y hy_n hy_p
          by_cases hy_s : y ∈ Function.support (ρ.normed volume)
          · have hy_b : ‖y‖ < r := by
              simpa only [mem_ball, dist_zero_right, hrOut] using ρ.support_normed_eq.subset hy_s
            have hHc := abs_sub_lt_of_strip_uc (x := x) (y := x - y) hHδ hy_n (by
              rw [sub_sub_cancel]; exact (hy_b.trans_le (min_le_left _ _)).trans (half_lt_self hδ))
            dsimp only [Pi.add_apply]
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hHc).2]) (ρ.nonneg_normed y)
          · simp [Function.notMem_support.mp hy_s])
    dsimp only [Pi.add_apply] at hmono
    rw [integral_add hg_int hH_int, integral_mul_const, ρ.integral_normed, one_mul] at hmono
    simp only [convolution_def, lsmul_apply, smul_eq_mul]; linarith

/-- **Smooth periodic mollification of a viscosity subsolution.** -/
theorem exists_smooth_approx_subsolution {K c ε : ℝ}
    (hH_cont : Continuous H) (hH_per : IsPhaseLatticePeriodic H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (fun p ↦ H (x, p)))
    (hu_per : IsLatticePeriodic u) (hu_lip : ∀ x y, |u x - u y| ≤ K * ‖x - y‖)
    (hsub : IsHJViscositySubsolution (hamToDual H) Set.univ u c) (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 v ∧ IsLatticePeriodic v ∧
      (∀ x, |v x - u x| ≤ ε) ∧ ∀ x, H (x, gradient v x) ≤ c + ε := by
  obtain ⟨ρ, hcd, hper, hclose, hpde⟩ := exists_smooth_approx_of_ae_subsolution hH_cont hH_per
    hH_conv hu_per hu_lip continuous_const (isLatticePeriodic_const 0)
    ((lipschitzWith_of_abs_sub_le hu_lip).ae_differentiableAt.mono fun z hz ↦ by
      rw [zero_add]; exact isHJViscositySubsolution_hamToDual_iff.mp hsub z (mem_univ _) u hz
        (Eventually.of_forall fun _ ↦ by simp)) hε
  exact ⟨_, hcd, hper, hclose, fun x ↦ by simpa [convolution_def] using hpde x⟩

/-- **Smooth periodic mollification of a discounted viscosity subsolution.** -/
theorem exists_smooth_approx_discounted_subsolution {δ K ε : ℝ}
    (hH_cont : Continuous H) (hH_per : IsPhaseLatticePeriodic H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (fun p ↦ H (x, p)))
    (hu_per : IsLatticePeriodic u) (hu_lip : ∀ x y, |u x - u y| ≤ K * ‖x - y‖)
    (hsub : IsDiscountedHJSubsolution H δ 0 u) (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 v ∧ IsLatticePeriodic v ∧
      (∀ x, |v x - u x| ≤ ε) ∧ ∀ x, δ * v x + H (x, gradient v x) ≤ ε := by
  have hK := lipschitzWith_of_abs_sub_le hu_lip
  obtain ⟨ρ, hcd, hper, hclose, hpde⟩ := exists_smooth_approx_of_ae_subsolution
    (g := fun y ↦ δ * u y) (c := (0 : ℝ)) hH_cont hH_per hH_conv hu_per hu_lip
    (continuous_const.mul hK.continuous) (hu_per.smul δ)
    (hK.ae_differentiableAt.mono fun z hz ↦ hsub z u hz (Eventually.of_forall fun _ ↦ by simp)) hε
  refine ⟨_, hcd, hper, hclose, fun x ↦ ?_⟩
  have hx := hpde x; rw [show (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] (fun y ↦ δ * u y)) x =
      δ * (ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x by
    simp only [convolution_def, lsmul_apply, smul_eq_mul, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring), zero_add] at hx; exact hx

/-- **Subsolution action inequality along absolutely continuous curves.** -/
theorem sub_le_action_of_isHJViscositySubsolution {c : ℝ}
    (hH_cont : Continuous H) (hH_per : IsPhaseLatticePeriodic H)
    (hH_conv : ∀ x, ConvexOn ℝ Set.univ (fun p ↦ H (x, p)))
    (hH_coerc : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ x p : EuclideanSpace ℝ (Fin d), R ≤ ‖p‖ → M ≤ H (x, p))
    (hYF : ∀ x v p : EuclideanSpace ℝ (Fin d), ⟪p, v⟫_ℝ ≤ L (x, v) + H (x, p))
    (hu_cont : Continuous u) (hu_per : IsLatticePeriodic u)
    (hsub : IsHJViscositySubsolution (hamToDual H) Set.univ u c)
    {t : ℝ} (ht : 0 ≤ t) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hγ : AbsolutelyContinuousOnInterval γ 0 t)
    (hL_int : IntervalIntegrable (fun s ↦ L (γ s, deriv γ s)) volume 0 t) :
    u (γ t) - u (γ 0) ≤ (∫ s in (0 : ℝ)..t, L (γ s, deriv γ s)) + c * t := by
  obtain ⟨B, _, hB⟩ := hu_per.exists_abs_le hu_cont
  obtain ⟨K, _, hlip⟩ := exists_lipschitz_of_isHJViscositySubsolution hu_cont ⟨B, hB⟩ hH_coerc hsub
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; set η : ℝ := ε / (2 + t)
  obtain ⟨v, hv_cd, _, hv_close, hv_pde⟩ := exists_smooth_approx_subsolution hH_cont hH_per hH_conv
    hu_per hlip hsub (div_pos hε (by linarith) : 0 < η)
  have hV : ∀ᵐ s : ℝ, s ∈ uIoc 0 t → HasDerivAt γ (deriv γ s) s :=
    hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc.mono fun s hs hm ↦
      (hs (uIoc_subset_uIcc hm)).hasDerivAt
  have hfd_int : IntervalIntegrable (fun s ↦ fderiv ℝ v (γ s) (deriv γ s)) volume 0 t :=
    (hγ.comp_of_contDiffAt fun _ _ ↦ hv_cd.contDiffAt).intervalIntegrable_deriv.congr_ae
      (by rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
          exact hV.mono fun s hs hm ↦ (HasFDerivAt.comp_hasDerivAt s
            (hv_cd.differentiable one_ne_zero (γ s)).hasFDerivAt (hs hm)).deriv)
  have hint_le := intervalIntegral.integral_mono_on ht hfd_int
    (hL_int.add (intervalIntegrable_const (c := c + η))) fun s _ ↦ by
      rw [← inner_gradient_left]; linarith [hYF (γ s) (deriv γ s) (gradient v (γ s)), hv_pde (γ s)]
  rw [hγ.integral_fderiv_apply_eq_sub hV hv_cd, intervalIntegral.integral_add hL_int
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  linarith [(abs_sub_le_iff.mp (hv_close (γ t))).2, (abs_sub_le_iff.mp (hv_close (γ 0))).1,
    show η * (2 + t) = ε from div_mul_cancel₀ ε (by linarith)]
end Mollification

/-! ### Crandall–Ishii–Lions doubling comparison for discounted Hamilton–Jacobi equations -/

section DiscountedComparison
variable {d : ℕ} {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {f u₁ u₂ : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma norm_sub_lt_of_doubling {B η a b : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hη : 0 < η) (hB : 0 ≤ B) (hab : a - b ≤ 2 * B)
    (hdiag : 0 ≤ a - b - ((4 * B + 1) / η ^ 2 / 2) * ‖x - y‖ ^ 2) : ‖x - y‖ < η := by
  set α : ℝ := (4 * B + 1) / η ^ 2
  have h2 : α * η ^ 2 = 4 * B + 1 := div_mul_cancel₀ _ (pow_ne_zero 2 hη.ne')
  have hsq : ‖x - y‖ ^ 2 < η ^ 2 := lt_of_mul_lt_mul_left (by linarith) (by positivity : 0 ≤ α)
  nlinarith [norm_nonneg (x - y), hη.le]

private lemma exists_max_periodic_doubling {ι : Type*} [TopologicalSpace ι] {K : Set ι}
    (hK : IsCompact K) {t₀ : ι} (ht₀ : t₀ ∈ K)
    {F : ι → EuclideanSpace ℝ (Fin d) → ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {α B : ℝ} (hα : 0 < α) (hB0 : 0 ≤ B)
    (hF_per : ∀ t ∈ K, IsLatticePeriodic (F t)) (hG_per : IsLatticePeriodic G)
    (hFG_bdd : ∀ t ∈ K, ∀ a b, F t a - G b ≤ B) (hFG_low : -B ≤ F t₀ 0 - G 0)
    (husc : UpperSemicontinuousOn
      (fun z : ι × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F z.1 z.2.1 - G z.2.2 - (α / 2) * ‖z.2.1 - z.2.2‖ ^ 2) (K ×ˢ (Set.univ ×ˢ Set.univ))) :
    ∃ t_s ∈ K, ∃ x_s y_s : EuclideanSpace ℝ (Fin d),
      ∀ t ∈ K, ∀ a b : EuclideanSpace ℝ (Fin d),
        F t a - G b - (α / 2) * ‖a - b‖ ^ 2 ≤ F t_s x_s - G y_s - (α / 2) * ‖x_s - y_s‖ ^ 2 := by
  set D : ℝ := Real.sqrt (4 * (B + 1) / α); set R : ℝ := Real.sqrt d + D + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨⟨t_s, x_s, y_s⟩, hmem_s, hmax_S⟩ := UpperSemicontinuousOn.exists_isMaxOn
    (s := K ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin d)) R))
    ⟨(t₀, 0, 0), ht₀, mem_closedBall_self hR, mem_closedBall_self hR⟩
    (hK.prod ((isCompact_closedBall _ R).prod (isCompact_closedBall _ R)))
    (husc.mono (prod_mono Subset.rfl (prod_mono (subset_univ _) (subset_univ _))))
  refine ⟨t_s, hmem_s.1, x_s, y_s, fun t ht a b ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_intShift_mem_fundamentalCube a
  rw [← hF_per t ht a k, ← hG_per b k, ← norm_intShift_sub_intShift k a b]
  by_cases hdist : ‖intShift k a - intShift k b‖ ≤ D
  · exact @hmax_S (t, intShift k a, intShift k b) ⟨ht,
      by rw [mem_closedBall, dist_zero_right]
         linarith [norm_le_sqrt_of_mem_fundamentalCube hk, Real.sqrt_nonneg (4 * (B + 1) / α)],
      by rw [mem_closedBall, dist_zero_right]
         linarith [norm_le_sqrt_of_mem_fundamentalCube hk,
           (by simpa only [add_sub_cancel, norm_sub_rev (intShift k b)] using
             norm_add_le (intShift k a) (intShift k b - intShift k a) :
             ‖intShift k b‖ ≤ ‖intShift k a‖ + ‖intShift k a - intShift k b‖)]⟩
  · have hsq : 4 * (B + 1) / α < ‖intShift k a - intShift k b‖ ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 4 * (B + 1) / α)]
      exact pow_lt_pow_left₀ (not_le.mp hdist) (Real.sqrt_nonneg _) two_ne_zero
    have h0 : F t₀ 0 - G 0 - (α / 2) * ‖(0 : EuclideanSpace ℝ (Fin d)) - 0‖ ^ 2 ≤
        F t_s x_s - G y_s - (α / 2) * ‖x_s - y_s‖ ^ 2 :=
      @hmax_S (t₀, 0, 0) ⟨ht₀, mem_closedBall_self hR, mem_closedBall_self hR⟩
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h0
    linarith [hFG_bdd t ht (intShift k a) (intShift k b),
      mul_lt_mul_of_pos_left hsq (by positivity : 0 < α / 2),
      show α / 2 * (4 * (B + 1) / α) = 2 * (B + 1) by field_simp [hα.ne']; ring]

/-- **Crandall–Ishii–Lions comparison for periodic discounted Hamilton–Jacobi equations.** -/
theorem le_of_isDiscountedHJSubsolution_supersolution {δ : ℝ}
    (hH_cont : Continuous H) (hH_per : IsPhaseLatticePeriodic H)
    (hH_coerc : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ x p : EuclideanSpace ℝ (Fin d), R ≤ ‖p‖ → M ≤ H (x, p))
    (hδ : 0 < δ) (hf_cont : Continuous f) (hf_per : IsLatticePeriodic f)
    (hu₁_cont : Continuous u₁) (hu₁_per : IsLatticePeriodic u₁)
    (hu₂_cont : Continuous u₂) (hu₂_per : IsLatticePeriodic u₂)
    (hsub : IsDiscountedHJSubsolution H δ f u₁) (hsup : IsDiscountedHJSupersolution H δ f u₂)
    (x : EuclideanSpace ℝ (Fin d)) : u₁ x ≤ u₂ x := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨B₁, hB₁0, hB₁⟩ := hu₁_per.exists_abs_le hu₁_cont
  obtain ⟨B₂, hB₂0, hB₂⟩ := hu₂_per.exists_abs_le hu₂_cont
  obtain ⟨Bf, _, hBf⟩ := hf_per.exists_abs_le hf_cont
  set B : ℝ := B₁ + B₂; obtain ⟨R₀, _, hcoerc_R₀⟩ := hH_coerc (Bf + δ * B₁ + 1)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨η₁, hη₁, hf_uc⟩ := Metric.uniformContinuous_iff.mp
    (hf_per.uniformContinuous_of_continuous hf_cont) (δ * ε / 2) (by positivity)
  obtain ⟨η₂, hη₂, hH_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hH_per.uniformContinuousOn_closedBall hH_cont R₀) (δ * ε / 2) (by positivity)
  set η : ℝ := min η₁ η₂; have hη : 0 < η := lt_min hη₁ hη₂
  set α : ℝ := (4 * B + 1) / η ^ 2
  obtain ⟨_, -, x_α, y_α, hmax⟩ := exists_max_periodic_doubling (K := (Set.univ : Set Unit))
    isCompact_univ (mem_univ ()) (F := fun _ ↦ u₁) (G := u₂) (by positivity : 0 < α)
    (add_nonneg hB₁0 hB₂0) (fun _ _ ↦ hu₁_per) hu₂_per
    (fun _ _ a b ↦ by linarith [(abs_le.mp (hB₁ a)).2, (abs_le.mp (hB₂ b)).1])
    (by linarith [(abs_le.mp (hB₁ 0)).1, (abs_le.mp (hB₂ 0)).2])
    (by fun_prop : Continuous fun z : Unit × E × E ↦
      u₁ z.2.1 - u₂ z.2.2 - (α / 2) * ‖z.2.1 - z.2.2‖ ^ 2).continuousOn.upperSemicontinuousOn
  have hsep : ‖x_α - y_α‖ < η := norm_sub_lt_of_doubling hη (add_nonneg hB₁0 hB₂0)
    (by linarith [(abs_le.mp (hB₂ x_α)).2, (abs_le.mp (hB₂ y_α)).1] : u₂ x_α - u₂ y_α ≤ 2 * B)
    (by have h := hmax () (mem_univ ()) x_α x_α; simp at h; linarith)
  set p_α := α • (x_α - y_α)
  have hsub_at : δ * u₁ x_α + H (x_α, p_α) ≤ f x_α := by
    have hg := hasGradientAt_const_add_half_norm_sq (u₂ y_α) α y_α x_α
    simpa only [hg.2] using
      hsub x_α _ hg.1 (Eventually.of_forall fun z ↦ by linarith [hmax () (mem_univ ()) z y_α])
  have hsup_at : f y_α ≤ δ * u₂ y_α + H (y_α, p_α) := by
    have hg := hasGradientAt_const_sub_half_norm_sq (u₁ x_α) α x_α y_α
    simpa only [hg.2] using
      hsup y_α _ hg.1 (Eventually.of_forall fun z ↦ by linarith [hmax () (mem_univ ()) x_α z])
  have hp_le : ‖p_α‖ ≤ R₀ := by
    by_contra hgt; nlinarith [hcoerc_R₀ x_α p_α (le_of_not_ge hgt),
      (abs_le.mp (hBf x_α)).2, (abs_le.mp (hB₁ x_α)).1]
  have hdiag_x := hmax () (mem_univ ()) x x
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at hdiag_x
  have hf_diff : |f x_α - f y_α| < δ * ε / 2 := by
    simpa only [Real.dist_eq] using
      hf_uc (by rw [dist_eq_norm]; exact hsep.trans_le (min_le_left _ _))
  have hu_diff : u₁ x_α - u₂ y_α < ε := lt_of_mul_lt_mul_left (by
    linarith [(abs_lt.mp hf_diff).2, (abs_lt.mp (abs_sub_lt_of_strip_uc hH_uc hp_le
      (by rw [norm_sub_rev]; exact hsep.trans_le (min_le_right _ _)))).2]) hδ.le
  linarith [show 0 ≤ (α / 2) * ‖x_α - y_α‖ ^ 2 by positivity]

/-- **Uniqueness of periodic discounted viscosity solutions.** -/
theorem eq_of_isPeriodicDiscountedViscositySolution {δ : ℝ}
    (hH_cont : Continuous H) (hH_per : IsPhaseLatticePeriodic H)
    (hH_coerc : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ x p : EuclideanSpace ℝ (Fin d), R ≤ ‖p‖ → M ≤ H (x, p))
    (hδ : 0 < δ) (h₁ : IsPeriodicDiscountedViscositySolution H δ u₁)
    (h₂ : IsPeriodicDiscountedViscositySolution H δ u₂) : u₁ = u₂ :=
  funext fun x ↦ le_antisymm
    (le_of_isDiscountedHJSubsolution_supersolution hH_cont hH_per hH_coerc hδ
      continuous_const (isLatticePeriodic_const 0) h₁.1 h₁.2.1 h₂.1 h₂.2.1 h₁.2.2.1 h₂.2.2.2 x)
    (le_of_isDiscountedHJSubsolution_supersolution hH_cont hH_per hH_coerc hδ
      continuous_const (isLatticePeriodic_const 0) h₂.1 h₂.2.1 h₁.1 h₁.2.1 h₂.2.2.1 h₁.2.2.2 x)
end DiscountedComparison

/-! ### Stability under uniform convergence and vanishing-discount limit -/

section UniformStability
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isHJViscositySubsolution_of_tendstoUniformly_rhs
    {H : E × E → ℝ} {u : E → ℝ} {u_n f_n : ℕ → E → ℝ} {c : ℝ}
    (hH_cont : Continuous H) (hu_cont : ∀ n, Continuous (u_n n))
    (hu_tendsto : TendstoUniformly u_n u atTop)
    (hf_tendsto : TendstoUniformly f_n (fun _ ↦ c) atTop)
    (hsub : ∀ n x₀ φ, DifferentiableAt ℝ φ x₀ → IsLocalMax (fun x ↦ u_n n x - φ x) x₀ →
      H (x₀, gradient φ x₀) ≤ f_n n x₀) :
    IsHJViscositySubsolution (hamToDual H) Set.univ u c := by
  rw [isHJViscositySubsolution_hamToDual_iff]; intro x₀ _ φ hφ hmax
  set p : E := gradient φ x₀; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨r₀, hr₀, hHr₀⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (x := (x₀, p)))
    (ε / 2) (by positivity)
  set η : ℝ := r₀ / 2; have hη : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁, hφδ₁⟩ := Metric.eventually_nhds_iff.mp
    ((by simpa only [p, toDual_gradient] using hφ.hasFDerivAt :
      HasFDerivAt φ (toDual ℝ E p) x₀).isLittleO.bound (by positivity : 0 < η / 2))
  obtain ⟨δ₂, hδ₂, hmaxδ₂⟩ := Metric.eventually_nhds_iff.mp hmax
  set δ : ℝ := min (min (r₀ / 2) (δ₁ / 2)) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  set α : ℝ := δ / 8; have hα : 0 < α := by positivity
  let ψ : E → ℝ := fun x ↦ ⟪p, x - x₀⟫_ℝ + η * Real.sqrt (‖x - x₀‖ ^ 2 + α ^ 2)
  obtain ⟨n, hn_u, hn_f⟩ := ((Metric.tendstoUniformly_iff.mp hu_tendsto (η * δ / 8)
    (by positivity)).and (Metric.tendstoUniformly_iff.mp hf_tendsto (ε / 2) (by positivity))).exists
  obtain ⟨x_n, hx_n_mem, hx_n_max⟩ := (isCompact_closedBall x₀ δ).exists_isMaxOn
    ⟨x₀, mem_closedBall_self hδ.le⟩ (by fun_prop : Continuous fun x ↦ u_n n x - ψ x).continuousOn
  have hx_n_in : x_n ∈ ball x₀ δ := by
    rw [mem_ball]; refine lt_of_le_of_ne (mem_closedBall.mp hx_n_mem) fun heq ↦ ?_
    have hnorm : ‖x_n - x₀‖ = δ := by simpa only [dist_eq_norm] using heq
    have hφ_err : |φ x_n - φ x₀ - ⟪p, x_n - x₀⟫_ℝ| ≤ η / 2 * ‖x_n - x₀‖ := by
      simpa only [Real.norm_eq_abs, toDual_apply_apply] using hφδ₁ (by
        rw [heq]; exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₁)))
    have hmax0 : u_n n x₀ - ψ x₀ ≤ u_n n x_n - ψ x_n := hx_n_max (mem_closedBall_self hδ.le)
    have hψ_xn : ⟪p, x_n - x₀⟫_ℝ + η * δ ≤ ψ x_n := by
      dsimp only [ψ]; linarith [mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
        (by rw [hnorm]; linarith [sq_nonneg α] : δ ^ 2 ≤ ‖x_n - x₀‖ ^ 2 + α ^ 2)) hη.le]
    have hφ_sub : φ x_n - φ x₀ - ⟪p, x_n - x₀⟫_ℝ ≤ η * δ / 2 := by
      rw [← div_mul_eq_mul_div, ← hnorm]; exact (abs_le.mp hφ_err).2
    linarith [(hmaxδ₂ (by rw [heq]; exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)) :
        u x_n - φ x_n ≤ u x₀ - φ x₀),
      (abs_lt.mp (by simpa only [Real.dist_eq] using hn_u x_n : |u x_n - u_n n x_n| < η * δ / 8)).1,
      (abs_lt.mp (by simpa only [Real.dist_eq] using hn_u x₀ : |u x₀ - u_n n x₀| < η * δ / 8)).2,
      show ψ x₀ = η * δ / 8 by simp [ψ, α, Real.sqrt_sq hα.le]; ring, mul_pos hη hδ]
  have hloc : IsLocalMax (fun x ↦ u_n n x - ψ x) x_n := Filter.mem_of_superset
    (isOpen_ball.mem_nhds hx_n_in) fun _ hx ↦ hx_n_max (ball_subset_closedBall hx)
  have hlin_fd : HasFDerivAt (fun x : E ↦ ⟪p, x - x₀⟫_ℝ) (toDual ℝ E p) x_n := by
    simpa [Function.comp_def, toDual_apply_apply] using
      (toDual ℝ E p).hasFDerivAt.comp x_n ((hasFDerivAt_id x_n).sub_const x₀)
  have hrt := hasGradientAt_mul_sqrt_norm_sub_sq η hα x₀ x_n
  have hψ_grad : gradient ψ x_n = p + (η / Real.sqrt (‖x_n - x₀‖ ^ 2 + α ^ 2)) • (x_n - x₀) := by
    have hfd : fderiv ℝ ψ x_n =
        toDual ℝ E p + fderiv ℝ (fun y : E ↦ η * Real.sqrt (‖y - x₀‖ ^ 2 + α ^ 2)) x_n :=
      (hlin_fd.add hrt.1.hasFDerivAt).fderiv
    rw [gradient, hfd, map_add, LinearIsometryEquiv.symm_apply_apply]; exact congrArg (p + ·) hrt.2
  have hgnorm : ‖gradient ψ x_n - p‖ < r₀ := by
    rw [hψ_grad, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hη.le (Real.sqrt_nonneg _)), div_mul_eq_mul_div]
    have hle : η * ‖x_n - x₀‖ / Real.sqrt (‖x_n - x₀‖ ^ 2 + α ^ 2) ≤ η :=
      (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
        (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg α])) hη.le)
    dsimp only [η] at hle; linarith
  linarith [hsub n x_n ψ (hlin_fd.differentiableAt.add hrt.1) hloc,
    (abs_lt.mp (by simpa only [Real.dist_eq] using hHr₀ (by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨(mem_ball.mp hx_n_in).trans_le
        ((min_le_left _ _).trans ((min_le_left _ _).trans (half_lt_self hr₀).le)),
        by simpa only [dist_eq_norm] using hgnorm⟩) :
      |H (x_n, gradient ψ x_n) - H (x₀, p)| < ε / 2)).1,
    (abs_lt.mp (by simpa only [Real.dist_eq] using hn_f x_n : |c - f_n n x_n| < ε / 2)).1]

private lemma isHJViscositySupersolution_of_tendstoUniformly_rhs
    {H : E × E → ℝ} {u : E → ℝ} {u_n f_n : ℕ → E → ℝ} {c : ℝ}
    (hH_cont : Continuous H) (hu_cont : ∀ n, Continuous (u_n n))
    (hu_tendsto : TendstoUniformly u_n u atTop)
    (hf_tendsto : TendstoUniformly f_n (fun _ ↦ c) atTop)
    (hsup : ∀ n x₀ ψ, DifferentiableAt ℝ ψ x₀ → IsLocalMin (fun x ↦ u_n n x - ψ x) x₀ →
      f_n n x₀ ≤ H (x₀, gradient ψ x₀)) :
    IsHJViscositySupersolution (hamToDual H) Set.univ u c := by
  have hg_neg : ∀ {f : E → ℝ} {x : E}, DifferentiableAt ℝ f x → gradient (-f) x = -gradient f x :=
    fun hf ↦ by rw [gradient, hf.hasFDerivAt.neg.fderiv, map_neg]; rfl
  have hneg : ∀ {g : ℕ → E → ℝ} {g₀ : E → ℝ}, TendstoUniformly g g₀ atTop →
      TendstoUniformly (fun n x ↦ -g n x) (fun x ↦ -g₀ x) atTop := fun hg ↦
    Metric.tendstoUniformly_iff.mpr fun ε hε ↦ (Metric.tendstoUniformly_iff.mp hg ε hε).mono
      fun _ hn x ↦ by simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hn x
  have hsub := isHJViscositySubsolution_of_tendstoUniformly_rhs
    (H := fun xp ↦ -H (xp.1, -xp.2)) (u := fun x ↦ -u x)
    (u_n := fun n x ↦ -u_n n x) (f_n := fun n x ↦ -f_n n x) (c := -c)
    ((hH_cont.comp (continuous_fst.prodMk continuous_snd.neg)).neg) (fun n ↦ (hu_cont n).neg)
    (hneg hu_tendsto) (hneg hf_tendsto) fun n x₀ φ hφ hmax ↦ by
      have hle := hsup n x₀ (-φ) hφ.neg (hmax.mono fun x hx ↦ by
        change -u_n n x - φ x ≤ -u_n n x₀ - φ x₀ at hx; dsimp only [Pi.neg_apply]; linarith)
      rw [hg_neg hφ] at hle; linarith
  rw [isHJViscositySupersolution_hamToDual_iff]; intro x₀ _ ψ hψ hmin
  have hle := isHJViscositySubsolution_hamToDual_iff.mp hsub x₀ (mem_univ _) (-ψ) hψ.neg
    (hmin.mono fun x hx ↦ by
      change u x₀ - ψ x₀ ≤ u x - ψ x at hx; dsimp only [Pi.neg_apply]; linarith)
  simp only [hg_neg hψ, neg_neg] at hle; linarith

private lemma tendstoUniformly_const_of_tendsto {α : Type*} {c_n : ℕ → ℝ} {c : ℝ}
    (hc : Tendsto c_n atTop (𝓝 c)) :
    TendstoUniformly (fun n (_ : α) ↦ c_n n) (fun _ ↦ c) atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε ↦ (hc.eventually (ball_mem_nhds c hε)).mono
    fun _ hn _ ↦ by simpa only [mem_ball, dist_comm] using hn

/-- **Stability of viscosity subsolutions under uniform convergence.** -/
theorem isHJViscositySubsolution_of_tendstoUniformly
    {H : E × E → ℝ} {u : E → ℝ} {u_n : ℕ → E → ℝ} {c_n : ℕ → ℝ} {c : ℝ}
    (hH_cont : Continuous H) (hu_cont : ∀ n, Continuous (u_n n))
    (hu_tendsto : TendstoUniformly u_n u atTop) (hc_tendsto : Tendsto c_n atTop (𝓝 c))
    (hsub : ∀ n, IsHJViscositySubsolution (hamToDual H) Set.univ (u_n n) (c_n n)) :
    IsHJViscositySubsolution (hamToDual H) Set.univ u c :=
  isHJViscositySubsolution_of_tendstoUniformly_rhs hH_cont hu_cont hu_tendsto
    (tendstoUniformly_const_of_tendsto hc_tendsto) fun n x₀ φ hφ hmax ↦
      isHJViscositySubsolution_hamToDual_iff.mp (hsub n) x₀ (mem_univ _) φ hφ hmax

/-- **Stability of viscosity supersolutions under uniform convergence.** -/
theorem isHJViscositySupersolution_of_tendstoUniformly
    {H : E × E → ℝ} {u : E → ℝ} {u_n : ℕ → E → ℝ} {c_n : ℕ → ℝ} {c : ℝ}
    (hH_cont : Continuous H) (hu_cont : ∀ n, Continuous (u_n n))
    (hu_tendsto : TendstoUniformly u_n u atTop) (hc_tendsto : Tendsto c_n atTop (𝓝 c))
    (hsup : ∀ n, IsHJViscositySupersolution (hamToDual H) Set.univ (u_n n) (c_n n)) :
    IsHJViscositySupersolution (hamToDual H) Set.univ u c :=
  isHJViscositySupersolution_of_tendstoUniformly_rhs hH_cont hu_cont hu_tendsto
    (tendstoUniformly_const_of_tendsto hc_tendsto) fun n x₀ ψ hψ hmin ↦
      isHJViscositySupersolution_hamToDual_iff.mp (hsup n) x₀ (mem_univ _) ψ hψ hmin

/-- **Vanishing-discount limit yields a periodic viscosity cell solution.** -/
theorem isPeriodicViscosityCellSolution_of_tendstoUniformly_discounted {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {δ_n : ℕ → ℝ} {u_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hH_cont : Continuous H) (hδ_ne : ∀ n, δ_n n ≠ 0) (hδ_tendsto : Tendsto δ_n atTop (𝓝 0))
    (hsol : ∀ n, IsPeriodicDiscountedViscositySolution H (δ_n n) (u_n n))
    (hunif : TendstoUniformly (fun n x ↦ u_n n x + c / δ_n n) u atTop) :
    IsPeriodicViscosityCellSolution H u c := by
  let v_n : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n x ↦ u_n n x + c / δ_n n
  have hv_cont : ∀ n, Continuous (v_n n) := fun n ↦ (hsol n).1.add continuous_const
  have hu_cont : Continuous u := hunif.continuous (Eventually.of_forall hv_cont).frequently
  have hu_per : IsLatticePeriodic u := fun x k ↦ by
    have h1 := hunif.tendsto_at (intShift k x)
    rw [show (fun n ↦ u_n n (intShift k x) + c / δ_n n) = fun n ↦ u_n n x + c / δ_n n from
      funext fun n ↦ ((hsol n).2.1.add (isLatticePeriodic_const _)) x k] at h1
    exact tendsto_nhds_unique h1 (hunif.tendsto_at x)
  obtain ⟨B, hB0, hB⟩ := hu_per.exists_abs_le hu_cont
  have hf_tendsto : TendstoUniformly (fun n x ↦ c - δ_n n * v_n n x) (fun _ ↦ c) atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hunif 1 one_pos,
      hδ_tendsto.eventually (ball_mem_nhds 0 (by positivity : 0 < ε / (B + 2)))]
      with n hn_v hn_δ x
    have h1 : |u x - v_n n x| < 1 := by simpa only [Real.dist_eq] using hn_v x
    have hv_bdd : |v_n n x| ≤ B + 2 := abs_le.mpr
      ⟨by linarith [(abs_le.mp (hB x)).1, (abs_lt.mp h1).2],
       by linarith [(abs_le.mp (hB x)).2, (abs_lt.mp h1).1]⟩
    rw [Real.dist_eq, show c - (c - δ_n n * v_n n x) = δ_n n * v_n n x by ring, abs_mul]
    exact ((mul_le_mul_of_nonneg_left hv_bdd (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (by simpa only [mem_ball, Real.dist_eq, sub_zero] using hn_δ)
        (by positivity))).trans_eq (div_mul_cancel₀ ε (by positivity))
  have hmul : ∀ n x₀, δ_n n * v_n n x₀ = δ_n n * u_n n x₀ + c := fun n x₀ ↦ by
    dsimp only [v_n]; rw [mul_add, mul_div_cancel₀ c (hδ_ne n)]
  refine ⟨hu_cont, hu_per,
    isHJViscositySubsolution_of_tendstoUniformly_rhs hH_cont hv_cont hunif hf_tendsto
      fun n x₀ φ hφ hmax ↦ by
        have hle := (hsol n).2.2.1 x₀ φ hφ
          (hmax.mono fun x hx ↦ by dsimp only [v_n] at hx; linarith)
        simp only [Pi.zero_apply] at hle; linarith [hmul n x₀],
    isHJViscositySupersolution_of_tendstoUniformly_rhs hH_cont hv_cont hunif hf_tendsto
      fun n x₀ ψ hψ hmin ↦ by
        have hle := (hsol n).2.2.2 x₀ ψ hψ
          (hmin.mono fun x hx ↦ by dsimp only [v_n] at hx; linarith)
        simp only [Pi.zero_apply] at hle; linarith [hmul n x₀]⟩
end UniformStability

/-! ### Upper semicontinuity and evolutive doubling comparison for backward Lax–Oleinik -/

section EvolutiveComparison

private lemma isPiecewiseC1On_comp_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) (hγ : TauCeti.IsPiecewiseC1On γ 0 t₀) :
    TauCeti.IsPiecewiseC1On (fun s ↦ γ ((t₀ / t) * s)) 0 t := by
  set lam : ℝ := t₀ / t; have hlam : 0 < lam := div_pos ht₀ ht
  have hlamt : lam * t = t₀ := by dsimp only [lam]; field_simp [ht.ne']
  obtain ⟨p, hp_sub, hp_C1⟩ := hγ.exists_breakpoints
  rw [min_eq_left ht₀.le, max_eq_right ht₀.le] at hp_sub
  refine TauCeti.IsPiecewiseC1On.of_breakpoints
    (hγ.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun s hs ↦ by
      rw [uIcc_of_le ht.le] at hs; rw [uIcc_of_le ht₀.le]
      exact ⟨mul_nonneg hlam.le hs.1, (mul_le_mul_of_nonneg_left hs.2 hlam.le).trans_eq hlamt⟩)
    (p.image (fun τ ↦ lam⁻¹ * τ)) (by
      rw [min_eq_left ht.le, max_eq_right ht.le]; rintro _ hs
      rcases Finset.mem_image.mp hs with ⟨τ, hτp, rfl⟩; have hτ := hp_sub (Finset.mem_coe.mpr hτp)
      exact ⟨mul_pos (inv_pos.mpr hlam) hτ.1, (mul_lt_mul_of_pos_left hτ.2
        (inv_pos.mpr hlam)).trans_eq (by dsimp only [lam]; field_simp [ht₀.ne', ht.ne'])⟩)
    fun c d hcd hdisj ↦ (hp_C1 _ _ (fun τ hτ ↦ by
      have h0t : lam⁻¹ * τ ∈ Icc 0 t := by
        rw [← uIcc_of_le ht.le]
        exact hcd ⟨(le_inv_mul_iff₀ hlam).mpr hτ.1, (inv_mul_le_iff₀ hlam).mpr hτ.2⟩
      rw [uIcc_of_le ht₀.le]
      exact ⟨by simpa [mul_inv_cancel_left₀ hlam.ne'] using mul_nonneg hlam.le h0t.1,
        by simpa [mul_inv_cancel_left₀ hlam.ne', hlamt] using
          mul_le_mul_of_nonneg_left h0t.2 hlam.le⟩)
      (Set.disjoint_left.mpr fun τ hτp hτIoo ↦ Set.disjoint_left.mp hdisj
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨τ, Finset.mem_coe.mp hτp, rfl⟩))
        ⟨(lt_inv_mul_iff₀ hlam).mpr hτIoo.1, (inv_mul_lt_iff₀ hlam).mpr hτIoo.2⟩)).comp
      (contDiff_const.mul contDiff_id).contDiffOn
      fun s hs ↦ ⟨mul_le_mul_of_nonneg_left hs.1 hlam.le, mul_le_mul_of_nonneg_left hs.2 hlam.le⟩

/-- **Upper semicontinuity of the backward Lax–Oleinik semigroup** on `[0, ∞) × E`. -/
theorem upperSemicontinuousOn_backwardLaxOleinik {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {L : E × E → ℝ} {u : E → ℝ}
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : E, m₀ ≤ L (q, v))
    (hu_cont : Continuous u) (hu_bdd : BddBelow (Set.range u)) :
    UpperSemicontinuousOn (fun tx : ℝ × E ↦ backwardLaxOleinik L tx.1 u tx.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩ y hy; dsimp only at ht₀ hy
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · rw [backwardLaxOleinik_zero] at hy
    filter_upwards [nhdsWithin_le_nhds ((by fun_prop : Continuous fun tx : ℝ × E ↦
        u tx.2 + tx.1 * L (tx.2, 0)).continuousAt.eventually (Iio_mem_nhds (by simpa using hy))),
      self_mem_nhdsWithin] with tx htx hmem
    exact (backwardLaxOleinik_le_add_mul_zero hL_cont hL_bdd hu_bdd hmem.1 tx.2).trans_lt htx
  · rw [backwardLaxOleinik_of_pos ht₀_pos] at hy
    obtain ⟨_, ⟨γ, hγ, hγ_end, rfl⟩, hr_lt⟩ :=
      (csInf_lt_iff (bddBelow_laxOleinikActionSet hL_cont hL_bdd hu_bdd ht₀_pos.le x₀)
        (nonempty_laxOleinikActionSet L u t₀ x₀)).mp hy
    obtain ⟨R₁, hR₁⟩ :=
      (isCompact_uIcc.image_of_continuousOn hγ.continuousOn).isBounded.subset_closedBall 0
    obtain ⟨R₂, hR₂⟩ := hγ.isBounded_image_deriv.subset_closedBall 0
    obtain ⟨z_m, _, hz_m⟩ := ((isCompact_closedBall (0 : E) (max R₁ 0 + 1)).prod
      (isCompact_closedBall (0 : E) (2 * max R₂ 0 + 1))).exists_isMaxOn
      ⟨(0, 0), mem_closedBall_self (by positivity), mem_closedBall_self (by positivity)⟩
      hL_cont.norm.continuousOn
    let F : ℝ × E → ℝ → ℝ := fun tx τ ↦ L (γ τ + (tx.2 - x₀), (t₀ / tx.1) • deriv γ τ)
    have hF_tendsto : Tendsto (fun tx : ℝ × E ↦ ∫ τ in (0 : ℝ)..t₀, F tx τ) (𝓝 (t₀, x₀))
        (𝓝 (∫ τ in (0 : ℝ)..t₀, L (γ τ, deriv γ τ))) := by
      simp_rw [intervalIntegral.integral_of_le ht₀_pos.le]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖L z_m‖)
        (Eventually.of_forall fun _ ↦ hL_cont.comp_aestronglyMeasurable
          ((((hγ.continuousOn.aestronglyMeasurable measurableSet_uIcc).mono_set (by
            rw [uIcc_of_le ht₀_pos.le]; exact Ioc_subset_Icc_self)).add
            aestronglyMeasurable_const).prodMk
            (hγ.intervalIntegrable_deriv.1.aestronglyMeasurable.const_smul _)))
        ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      · filter_upwards [((isOpen_Ioo (a := t₀ / 2) (b := t₀ + 1)).prod
            (isOpen_ball (x := x₀) (ε := 1))).mem_nhds
          ⟨⟨by linarith, by linarith⟩, mem_ball_self one_pos⟩] with ⟨t, x⟩ ⟨ht_ioo, hx_ball⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
        have hτ_u : τ ∈ uIcc 0 t₀ := by rw [uIcc_of_le ht₀_pos.le]; exact Ioc_subset_Icc_self hτ
        have ht_pos : 0 < t := lt_trans (by positivity) ht_ioo.1
        refine hz_m ⟨?_, ?_⟩
        · rw [mem_closedBall, dist_zero_right]
          have h1 : ‖γ τ‖ ≤ max R₁ 0 := (by simpa [mem_closedBall] using hR₁ ⟨τ, hτ_u, rfl⟩ :
            ‖γ τ‖ ≤ R₁).trans (le_max_left R₁ 0)
          exact (norm_add_le _ _).trans (by
            linarith [(by simpa [mem_ball, dist_eq_norm] using hx_ball : ‖x - x₀‖ < 1)])
        · rw [mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (div_nonneg ht₀_pos.le ht_pos.le)]
          have h2 : ‖deriv γ τ‖ ≤ max R₂ 0 := by
            have h2' : ‖deriv γ τ‖ ≤ R₂ := by simpa [mem_closedBall] using hR₂ ⟨τ, hτ_u, rfl⟩
            exact h2'.trans (le_max_left R₂ 0)
          nlinarith [(div_le_iff₀ ht_pos).mpr (by linarith [ht_ioo.1] : t₀ ≤ 2 * t),
            div_nonneg ht₀_pos.le ht_pos.le, norm_nonneg (deriv γ τ), le_max_right R₂ 0]
      · filter_upwards with τ
        have hc : ContinuousAt (fun tx : ℝ × E ↦ F tx τ) (t₀, x₀) := hL_cont.continuousAt.comp
          ((continuousAt_const.add (continuous_snd.continuousAt.sub continuousAt_const)).prodMk
            ((continuousAt_const.div continuous_fst.continuousAt ht₀_pos.ne').smul
              continuousAt_const))
        simpa [F, div_self ht₀_pos.ne'] using hc.tendsto
    have htotal : Tendsto (fun tx : ℝ × E ↦
        u (γ 0 + (tx.2 - x₀)) + (tx.1 / t₀) * ∫ τ in (0 : ℝ)..t₀, F tx τ) (𝓝 (t₀, x₀))
        (𝓝 (u (γ 0) + ∫ τ in (0 : ℝ)..t₀, L (γ τ, deriv γ τ))) := by
      simpa [div_self ht₀_pos.ne'] using
        ((by fun_prop : Continuous fun tx : ℝ × E ↦ u (γ 0 + (tx.2 - x₀))).tendsto (t₀, x₀)).add
          (((by fun_prop : Continuous fun tx : ℝ × E ↦ tx.1 / t₀).tendsto (t₀, x₀)).mul hF_tendsto)
    obtain ⟨p_fin, hp_diff⟩ := hγ.exists_finset_differentiableAt
    rw [min_eq_left ht₀_pos.le, max_eq_right ht₀_pos.le] at hp_diff
    filter_upwards [nhdsWithin_le_nhds (htotal.eventually (Iio_mem_nhds hr_lt)),
      nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds ht₀_pos)]
      with ⟨t, x⟩ hlt ht_pos
    set lam : ℝ := t₀ / t; have hlam : 0 < lam := div_pos ht₀_pos ht_pos
    have hlamt : lam * t = t₀ := by dsimp only [lam]; field_simp [ht_pos.ne']
    set γ' : ℝ → E := fun s ↦ γ (lam * s) + (x - x₀)
    have hact_le : backwardLaxOleinik L t u x ≤
        u (γ' 0) + ∫ s in (0 : ℝ)..t, L (γ' s, deriv γ' s) := by
      rw [backwardLaxOleinik_of_pos ht_pos]
      exact csInf_le (bddBelow_laxOleinikActionSet hL_cont hL_bdd hu_bdd ht_pos.le x)
        ⟨γ', (isPiecewiseC1On_comp_mul_left ht₀_pos ht_pos hγ).add
          (.of_contDiffOn contDiffOn_const), by simp [γ', hlamt, hγ_end], rfl⟩
    have hint_eq : ∫ s in (0 : ℝ)..t, L (γ' s, deriv γ' s) =
        (t / t₀) * ∫ τ in (0 : ℝ)..t₀, F (t, x) τ := by
      rw [intervalIntegral.integral_congr_ae (f := fun s ↦ L (γ' s, deriv γ' s))
        (g := fun s ↦ F (t, x) (lam * s)) (by
          filter_upwards [(by simp [ae_iff] : ∀ᵐ s : ℝ ∂volume, s ≠ t),
            (p_fin.finite_toSet.preimage
              (mul_right_injective₀ hlam.ne').injOn).countable.ae_notMem volume]
            with s hst hsp hsIoc
          rw [uIoc_of_le ht_pos.le] at hsIoc
          have hd : HasDerivAt γ' (lam • deriv γ (lam * s)) s := by
            simpa only [γ', Function.comp_def] using
              ((hp_diff _ ⟨⟨mul_pos hlam hsIoc.1, (mul_lt_mul_of_pos_left (hsIoc.2.lt_of_ne hst)
                hlam).trans_eq hlamt⟩, hsp⟩).hasDerivAt.scomp
                s (by simpa using (hasDerivAt_id s).const_mul lam)).add_const (x - x₀)
          rw [hd.deriv])]
      have hc := intervalIntegral.integral_comp_mul_left (F (t, x)) hlam.ne' (a := (0 : ℝ)) (b := t)
      simp only [mul_zero, hlamt, smul_eq_mul] at hc; rw [hc]; dsimp only [lam]; rw [inv_div]
    rw [show γ' 0 = γ 0 + (x - x₀) by simp [γ'], hint_eq] at hact_le; exact hact_le.trans_lt hlt

variable {d : ℕ} {H L : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
  {u : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma tonelliDualHamiltonian_le_of_doubling_max {c ε α T t_s : ℝ}
    {x_s y_s : EuclideanSpace ℝ (Fin d)} (hL_cont : Continuous L)
    (hL_bdd : ∃ m₀ : ℝ, ∀ q v : EuclideanSpace ℝ (Fin d), m₀ ≤ L (q, v))
    (hu_bdd : BddBelow (Set.range u)) (ht_s_pos : 0 < t_s) (ht_s_le : t_s ≤ T)
    (hmax : ∀ t ∈ Icc (0 : ℝ) T, ∀ a : EuclideanSpace ℝ (Fin d),
      backwardLaxOleinik L t u a + c * t - ε * t - u y_s - (α / 2) * ‖a - y_s‖ ^ 2 ≤
        backwardLaxOleinik L t_s u x_s + c * t_s - ε * t_s - u y_s - (α / 2) * ‖x_s - y_s‖ ^ 2) :
    tonelliDualHamiltonian L x_s (toDual ℝ (EuclideanSpace ℝ (Fin d)) (α • (x_s - y_s))) ≤
      c - ε := by
  set p_s := α • (x_s - y_s); rw [tonelliDualHamiltonian_apply]
  refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_; rintro _ ⟨v₀, rfl⟩
  change ⟪p_s, v₀⟫_ℝ - L (x_s, v₀) ≤ c - ε; set g : ℝ → ℝ := fun τ ↦ L (x_s - τ • v₀, v₀)
  have hI_slope :
      Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ τ in (0 : ℝ)..h, g τ) (𝓝[>] 0) (𝓝 (L (x_s, v₀))) := by
    simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp (by
      simpa [g] using ((by fun_prop : Continuous g).integral_hasStrictDerivAt 0 0).hasDerivAt :
        HasDerivAt (fun h : ℝ ↦ ∫ τ in (0 : ℝ)..h, g τ) (L (x_s, v₀)) 0)).mono_left
      (nhdsGT_le_nhdsNE 0)
  have hlin : Tendsto (fun h : ℝ ↦ (α / 2) * h * ‖v₀‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun h : ℝ ↦
      (α / 2) * h * ‖v₀‖ ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
  have hquad : Tendsto (fun h : ℝ ↦ ε + ⟪p_s, v₀⟫_ℝ - (α / 2) * h * ‖v₀‖ ^ 2 -
      h⁻¹ * ∫ τ in (0 : ℝ)..h, g τ) (𝓝[>] 0) (𝓝 (ε + ⟪p_s, v₀⟫_ℝ - L (x_s, v₀))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hlin).sub hI_slope
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0,
      ε + ⟪p_s, v₀⟫_ℝ - (α / 2) * h * ‖v₀‖ ^ 2 - h⁻¹ * ∫ τ in (0 : ℝ)..h, g τ ≤ c := by
    filter_upwards [Ioo_mem_nhdsGT ht_s_pos] with h ⟨hh_pos, hh_lt⟩
    have hadd := backwardLaxOleinik_add hL_cont hL_bdd hu_bdd
      hh_pos.le (sub_nonneg.mpr hh_lt.le) x_s
    rw [add_sub_cancel] at hadd; set γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ x_s + (s - h) • v₀
    have hlo_le : backwardLaxOleinik L t_s u x_s ≤
        backwardLaxOleinik L (t_s - h) u (x_s - h • v₀) + ∫ τ in (0 : ℝ)..h, g τ := by
      have hint_eq : ∫ s in (0 : ℝ)..h, L (γ s, v₀) = ∫ τ in (0 : ℝ)..h, g τ := by
        simp_rw [show ∀ s : ℝ, L (γ s, v₀) = g (h - s) from fun s ↦ by
          congr 1; ext1; · dsimp only [γ, g]; rw [sub_smul, sub_smul]; abel
          · rfl]
        rw [intervalIntegral.integral_comp_sub_left g h, sub_self, sub_zero]
      have hγd : ∀ s : ℝ, deriv γ s = v₀ := fun s ↦ (by simpa only [γ, one_smul] using
        (((hasDerivAt_id' s).sub_const h).smul_const v₀).const_add x_s : HasDerivAt γ v₀ s).deriv
      rw [← hint_eq, hadd, backwardLaxOleinik_of_pos hh_pos]
      simpa only [γ, zero_sub, neg_smul, ← sub_eq_add_neg, hγd] using csInf_le
        (bddBelow_laxOleinikActionSet hL_cont hL_bdd
          (bddBelow_range_backwardLaxOleinik (t_s - h) hL_cont hL_bdd hu_bdd) hh_pos.le x_s)
        ⟨γ, .of_contDiffOn (contDiff_const.add
          ((contDiff_id.sub contDiff_const).smul contDiff_const)).contDiffOn, by simp [γ], rfl⟩
    have hnorm_exp : ‖(x_s - h • v₀) - y_s‖ ^ 2 =
        ‖x_s - y_s‖ ^ 2 - 2 * h * ⟪x_s - y_s, v₀⟫_ℝ + h ^ 2 * ‖v₀‖ ^ 2 := by
      rw [show (x_s - h • v₀) - y_s = (x_s - y_s) - h • v₀ by abel, norm_sub_sq_real,
        inner_smul_right, norm_smul, Real.norm_of_nonneg hh_pos.le]; ring
    have hcomb : h * (ε + ⟪p_s, v₀⟫_ℝ - (α / 2) * h * ‖v₀‖ ^ 2) - ∫ τ in (0 : ℝ)..h, g τ ≤ c * h :=
      by linarith [hmax (t_s - h) ⟨sub_nonneg.mpr hh_lt.le, by linarith⟩ (x_s - h • v₀),
        show (α / 2) * ‖x_s - y_s‖ ^ 2 - (α / 2) * ‖(x_s - h • v₀) - y_s‖ ^ 2 =
          h * ⟪p_s, v₀⟫_ℝ - (α / 2) * h ^ 2 * ‖v₀‖ ^ 2 by
          rw [hnorm_exp, show ⟪p_s, v₀⟫_ℝ = α * ⟪x_s - y_s, v₀⟫_ℝ by
            simp only [p_s, inner_smul_left, RCLike.conj_to_real]]; ring,
        show h * (ε + ⟪p_s, v₀⟫_ℝ - (α / 2) * h * ‖v₀‖ ^ 2) =
          ε * h + (h * ⟪p_s, v₀⟫_ℝ - (α / 2) * h ^ 2 * ‖v₀‖ ^ 2) by ring]
    simpa only [show h⁻¹ * (h * (ε + ⟪p_s, v₀⟫_ℝ - (α / 2) * h * ‖v₀‖ ^ 2) -
        ∫ τ in (0 : ℝ)..h, g τ) = ε + ⟪p_s, v₀⟫_ℝ - (α / 2) * h * ‖v₀‖ ^ 2 -
        h⁻¹ * ∫ τ in (0 : ℝ)..h, g τ by field_simp [hh_pos.ne'],
      show h⁻¹ * (c * h) = c by field_simp [hh_pos.ne']] using
      mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hh_pos.le)
  linarith [le_of_tendsto hquad hev]

/-- **Evolutive doubling comparison for periodic viscosity supersolutions.** -/
theorem backwardLaxOleinik_add_mul_le_of_isHJViscositySupersolution {c : ℝ}
    (hH_cont : Continuous H) (hH_per : IsPhaseLatticePeriodic H)
    (hH_coerc : ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ x p : EuclideanSpace ℝ (Fin d), R ≤ ‖p‖ → M ≤ H (x, p))
    (hL_cont : Continuous L) (hL_bdd : ∃ m₀ : ℝ, ∀ q v : EuclideanSpace ℝ (Fin d), m₀ ≤ L (q, v))
    (hL_per : IsPhaseLatticePeriodic L)
    (hHL : ∀ x p : EuclideanSpace ℝ (Fin d),
      H (x, p) = tonelliDualHamiltonian L x (toDual ℝ (EuclideanSpace ℝ (Fin d)) p))
    (hu_cont : Continuous u) (hu_per : IsLatticePeriodic u)
    (hsup : IsHJViscositySupersolution (hamToDual H) Set.univ u c)
    {T : ℝ} (hT : 0 ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    backwardLaxOleinik L T u x + c * T ≤ u x := by
  rcases hT.eq_or_lt with rfl | hT_pos; · simp
  let E := EuclideanSpace ℝ (Fin d)
  let v : ℝ → E → ℝ := fun t q ↦ backwardLaxOleinik L t u q + c * t
  have hu_bdd : BddBelow (Set.range u) := hu_per.bddBelow_range hu_cont
  obtain ⟨Bu, hBu0, hBu⟩ := hu_per.exists_abs_le hu_cont
  obtain ⟨ML0, hML0, hL0⟩ := hL_per.exists_bound_on_ball hL_cont le_rfl
  obtain ⟨R₀, _, hcoerc_R₀⟩ := hH_coerc (c + 1)
  have hv_upper : ∀ t ∈ Icc (0 : ℝ) T, ∀ q, v t q ≤ Bu + T * (ML0 + |c|) := fun t ht q ↦ by
    have h4 : c * t ≤ |c| * T := (le_abs_self _).trans
      (by rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c))
    dsimp only [v]; linarith [backwardLaxOleinik_le_add_mul_zero hL_cont hL_bdd hu_bdd ht.1 q,
      (abs_le.mp (hBu q)).2,
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (by simpa only [Real.norm_eq_abs] using hL0 q 0 (by simp) : |L (q, 0)| ≤ ML0)) ht.1).trans
        (mul_le_mul_of_nonneg_right ht.2 hML0)]
  suffices hε_bound : ∀ ε : ℝ, 0 < ε → v T x - u x ≤ ε * T by
    have hle : v T x - u x ≤ 0 := le_of_forall_pos_le_add fun δ hδ ↦ by
      simpa [div_mul_cancel₀ _ hT_pos.ne'] using hε_bound (δ / T) (div_pos hδ hT_pos)
    dsimp only [v] at hle; linarith
  intro ε hε; refine le_of_forall_pos_le_add fun σ hσ ↦ ?_
  obtain ⟨η_H, hη_H, hH_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (hH_per.uniformContinuousOn_closedBall hH_cont R₀) ε hε
  obtain ⟨η_u, hη_u, hu_uc⟩ := Metric.uniformContinuous_iff.mp
    (hu_per.uniformContinuous_of_continuous hu_cont) σ hσ
  set η : ℝ := min η_H η_u; have hη : 0 < η := lt_min hη_H hη_u
  set α : ℝ := (4 * Bu + 1) / η ^ 2; let F : ℝ → E → ℝ := fun t q ↦ v t q - ε * t
  obtain ⟨t_s, ht_s_mem, x_s, y_s, hmax⟩ := exists_max_periodic_doubling (K := Icc (0 : ℝ) T)
    isCompact_Icc ⟨le_rfl, hT_pos.le⟩ (F := F) (G := u) (by positivity : 0 < α)
    (by positivity : 0 ≤ Bu + T * (ML0 + |c|) + Bu + 1)
    (fun t _ ↦ ((hu_per.backwardLaxOleinik hL_per t).add (isLatticePeriodic_const _)).sub
      (isLatticePeriodic_const _)) hu_per
    (fun t ht a b ↦ by
      dsimp only [F]; linarith [hv_upper t ht a, (abs_le.mp (hBu b)).1, mul_nonneg hε.le ht.1])
    (by simp only [F, v, backwardLaxOleinik_zero, mul_zero, add_zero, sub_zero, sub_self]
        linarith [show 0 ≤ T * (ML0 + |c|) by positivity])
    (by rw [show (fun z : ℝ × E × E ↦ F z.1 z.2.1 - u z.2.2 - (α / 2) * ‖z.2.1 - z.2.2‖ ^ 2) =
          fun z ↦ backwardLaxOleinik L z.1 u z.2.1 +
            (c * z.1 - ε * z.1 - u z.2.2 - (α / 2) * ‖z.2.1 - z.2.2‖ ^ 2) from
          funext fun _ ↦ by dsimp only [F, v]; ring]
        exact ((upperSemicontinuousOn_backwardLaxOleinik hL_cont hL_bdd hu_cont hu_bdd).comp
          (by fun_prop : Continuous fun z : ℝ × E × E ↦ (z.1, z.2.1)).continuousOn
          (fun z (hz : z ∈ Icc (0 : ℝ) T ×ˢ (Set.univ ×ˢ Set.univ)) ↦ ⟨hz.1.1, mem_univ _⟩)).add
          (by fun_prop : Continuous fun z : ℝ × E × E ↦ c * z.1 - ε * z.1 - u z.2.2 -
            (α / 2) * ‖z.2.1 - z.2.2‖ ^ 2).continuousOn.upperSemicontinuousOn)
  have hsep : ‖x_s - y_s‖ < η := norm_sub_lt_of_doubling hη hBu0
    (by linarith [(abs_le.mp (hBu x_s)).2, (abs_le.mp (hBu y_s)).1] : u x_s - u y_s ≤ 2 * Bu)
    (by have h := hmax t_s ht_s_mem x_s x_s
        simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero] at h; linarith)
  have ht_s_eq_zero : t_s = 0 := by
    by_contra ht_s_ne; set p_s := α • (x_s - y_s)
    have hsup_at : c ≤ H (y_s, p_s) := by
      have hg := hasGradientAt_const_sub_half_norm_sq (F t_s x_s) α x_s y_s
      simpa only [hg.2] using isHJViscositySupersolution_hamToDual_iff.mp hsup y_s (mem_univ _)
        _ hg.1 (Eventually.of_forall fun z ↦ by linarith [hmax t_s ht_s_mem x_s z])
    have hH_le : H (x_s, p_s) ≤ c - ε := by
      rw [hHL]; exact tonelliDualHamiltonian_le_of_doubling_max hL_cont hL_bdd hu_bdd
        (lt_of_le_of_ne ht_s_mem.1 (Ne.symm ht_s_ne)) ht_s_mem.2 (fun t ht a ↦ hmax t ht a y_s)
    have hp_le : ‖p_s‖ ≤ R₀ := by by_contra hgt; linarith [hcoerc_R₀ x_s p_s (le_of_not_ge hgt)]
    linarith [(abs_lt.mp (abs_sub_lt_of_strip_uc hH_uc hp_le
      (by rw [norm_sub_rev]; exact hsep.trans_le (min_le_left _ _)))).2]
  have hdiag_T := hmax T ⟨hT_pos.le, le_rfl⟩ x x; rw [ht_s_eq_zero] at hdiag_T
  simp only [F, v, backwardLaxOleinik_zero, mul_zero, add_zero, sub_self, norm_zero,
    zero_pow two_ne_zero, sub_zero] at hdiag_T
  have hu_diff : |u x_s - u y_s| < σ := by
    simpa only [Real.dist_eq] using
      hu_uc (by rw [dist_eq_norm]; exact hsep.trans_le (min_le_right _ _))
  dsimp only [v]
  linarith [show 0 ≤ (α / 2) * ‖x_s - y_s‖ ^ 2 by positivity, (abs_lt.mp hu_diff).2]
end EvolutiveComparison

end Dynamics
