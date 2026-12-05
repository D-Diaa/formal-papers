/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann

/-!
# Abstract Mixed Boundary-Value Duality, Weak Normal Derivatives, and Boundary Energy Spaces

Unbundled Hilbert-space variational theory for mixed Dirichlet--Neumann boundary-value problems,
weak normal derivatives, normal-flux duality, and energy-induced Hilbert structures extending
`PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann`:
1. `gradForm` gradient energy, zero-trace coercivity descent, and `HasWeakLaplacian`;
2. `IsMixedWeakSolution`, `mixedWeakSolver`, unique solvability, and a priori continuity;
3. `weakNormalDeriv`, `weakNormalDerivOn`, mixed BVP characterization, and Green's vanishing-flux
   identity;
4. `InducedHilbertSpace` pullbacks and two-sided norm equivalences for three boundary spaces;
5. concrete nontrivial planar witness on `WithLp 2 (ℝ × ℝ)`.

## Main declarations

* `ContinuousLinearMap.gradForm`, `ContinuousLinearMap.isCoercive_zeroTraceForm_of_comp`,
  `ContinuousLinearMap.HasWeakLaplacian`, `ContinuousLinearMap.meanAugmentedGradForm`.
* `ContinuousLinearMap.IsMixedWeakSolution`, `ContinuousLinearMap.mixedZeroDirichletSolver`,
  `ContinuousLinearMap.mixedHarmonicLift`, `ContinuousLinearMap.mixedWeakSolver`,
  `ContinuousLinearMap.existsUnique_isMixedWeakSolution`,
  `ContinuousLinearMap.exists_norm_mixedWeakSolver_le`.
* `ContinuousLinearMap.weakNormalDeriv`, `ContinuousLinearMap.weakNormalDerivOn`,
  `ContinuousLinearMap.isMixedWeakSolution_iff_hasWeakLaplacian_and_weakNormalDerivOn`,
  `ContinuousLinearMap.inner_grad_eq_apply_of_weakNormalDerivOn_eq_zero`.
* `ContinuousLinearMap.InducedHilbertSpace`, `ContinuousLinearMap.InducedHilbertSpace.toEnergy`,
  `ContinuousLinearMap.neumannHarmonicLift`, `ContinuousLinearMap.h00HarmonicLift`,
  `ContinuousLinearMap.norm_grad_neumannHarmonicLift_equiv`,
  `ContinuousLinearMap.norm_grad_h00HarmonicLift_equiv`,
  `ContinuousLinearMap.norm_mixedHarmonicLift_equiv`.
* `ContinuousLinearMap.planeDiffGrad`, `ContinuousLinearMap.planeSndTrace`,
  `ContinuousLinearMap.exists_nontrivial_mixedWeakSolution_planeL2`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace
open LinearMap (ker range)

namespace ContinuousLinearMap

/-! ### Gradient energy form, zero-trace coercivity descent, and weak Laplacian -/

section GradientForm
variable {E G T TC : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup G] [InnerProductSpace ℝ G]
  [SeminormedAddCommGroup T] [NormedSpace ℝ T]
  [SeminormedAddCommGroup TC] [NormedSpace ℝ TC]

/-- Continuous symmetric bilinear gradient energy form `(u, v) ↦ ⟪grad u, grad v⟫_ℝ`. -/
def gradForm (grad : E →L[ℝ] G) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E G ℝ).flip grad).comp ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).comp grad)

theorem gradForm_def (grad : E →L[ℝ] G) : gradForm grad =
    ((compL ℝ E G ℝ).flip grad).comp
      ((innerSL ℝ : G →L[ℝ] G →L[ℝ] ℝ).comp grad) := rfl

@[simp, grind =] theorem gradForm_apply (grad : E →L[ℝ] G) (u v : E) :
    gradForm grad u v = ⟪grad u, grad v⟫_ℝ := rfl

theorem gradForm_symm (grad : E →L[ℝ] G) (u v : E) : gradForm grad u v = gradForm grad v u :=
  real_inner_comm (grad v) (grad u)

theorem gradForm_self (grad : E →L[ℝ] G) (u : E) : gradForm grad u u = ‖grad u‖ ^ 2 :=
  real_inner_self_eq_norm_sq (grad u)

theorem gradForm_self_nonneg (grad : E →L[ℝ] G) (u : E) : 0 ≤ gradForm grad u u :=
  real_inner_self_nonneg

/-- Operator-norm bound `‖gradForm grad‖ ≤ ‖grad‖ ^ 2`. -/
theorem opNorm_gradForm_le (grad : E →L[ℝ] G) : ‖gradForm grad‖ ≤ ‖grad‖ ^ 2 :=
  opNorm_le_bound _ (sq_nonneg _) fun u ↦ opNorm_le_bound _ (by positivity) fun v ↦
    (abs_real_inner_le_norm (grad u) (grad v)).trans <|
      (mul_le_mul (grad.le_opNorm u) (grad.le_opNorm v) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)

private lemma ker_le_ker_comp (r : T →L[ℝ] TC) (γ : E →L[ℝ] T) :
    γ.ker ≤ (r.comp γ).ker := fun _ hv ↦ by
  rw [LinearMap.mem_ker, coe_coe, comp_apply,
    show γ _ = 0 from LinearMap.mem_ker.mp hv, map_zero]

/-- Zero-trace coercivity on `(r.comp γ).ker` descends to `γ.ker` with the same constant. -/
theorem isCoercive_zeroTraceForm_of_comp {a : E →L[ℝ] E →L[ℝ] ℝ} {γ : E →L[ℝ] T}
    {r : T →L[ℝ] TC} (h : IsCoercive (zeroTraceForm a (r.comp γ))) :
    IsCoercive (zeroTraceForm a γ) := by
  rcases h with ⟨c, hc, hle⟩
  exact ⟨c, hc, fun u₀ ↦ hle ⟨(u₀ : E), ker_le_ker_comp r γ u₀.2⟩⟩

/-- Boundary trace restriction `(r.comp γ).ker →L[ℝ] r.ker` sending `v ↦ ⟨γ v, hv⟩`. -/
def compKerTrace (r : T →L[ℝ] TC) (γ : E →L[ℝ] T) : (r.comp γ).ker →L[ℝ] r.ker :=
  (γ.comp (r.comp γ).ker.subtypeL).codRestrict r.ker fun v ↦ v.2

theorem compKerTrace_def (r : T →L[ℝ] TC) (γ : E →L[ℝ] T) :
    compKerTrace r γ = (γ.comp (r.comp γ).ker.subtypeL).codRestrict r.ker fun v ↦ v.2 := rfl

@[grind =] theorem coe_compKerTrace_apply (r : T →L[ℝ] TC) (γ : E →L[ℝ] T)
    (v : (r.comp γ).ker) : ((compKerTrace r γ v : r.ker) : T) = γ v := rfl

/-- Operator-norm bound `‖compKerTrace r γ‖ ≤ ‖γ‖`. -/
theorem opNorm_compKerTrace_le (r : T →L[ℝ] TC) (γ : E →L[ℝ] T) :
    ‖compKerTrace r γ‖ ≤ ‖γ‖ :=
  opNorm_le_bound _ (norm_nonneg γ) fun v ↦ γ.le_opNorm (v : E)

/-- Mean-augmented energy `(u, v) ↦ ⟪grad u, grad v⟫_ℝ + m (r (γ u)) * m (r (γ v))`. -/
def meanAugmentedGradForm (grad : E →L[ℝ] G) (γ : E →L[ℝ] T) (r : T →L[ℝ] TC)
    (m : TC →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  gradForm grad + (m.comp (r.comp γ)).smulRight (m.comp (r.comp γ))

theorem meanAugmentedGradForm_def (grad : E →L[ℝ] G) (γ : E →L[ℝ] T) (r : T →L[ℝ] TC)
    (m : TC →L[ℝ] ℝ) : meanAugmentedGradForm grad γ r m =
      gradForm grad + (m.comp (r.comp γ)).smulRight (m.comp (r.comp γ)) := rfl

@[simp, grind =] theorem meanAugmentedGradForm_apply (grad : E →L[ℝ] G) (γ : E →L[ℝ] T)
    (r : T →L[ℝ] TC) (m : TC →L[ℝ] ℝ) (u v : E) : meanAugmentedGradForm grad γ r m u v =
      ⟪grad u, grad v⟫_ℝ + m (r (γ u)) * m (r (γ v)) := by simp [meanAugmentedGradForm_def]

/-- Weak interior variational Poisson equation `-Δ u = f` on `γ.ker`. -/
def HasWeakLaplacian (grad : E →L[ℝ] G) (γ : E →L[ℝ] T) (u : E)
    (f : StrongDual ℝ E) : Prop :=
  ∀ v ∈ γ.ker, ⟪grad u, grad v⟫_ℝ = f v

@[grind =] theorem hasWeakLaplacian_iff (grad : E →L[ℝ] G) (γ : E →L[ℝ] T) (u : E)
    (f : StrongDual ℝ E) :
    HasWeakLaplacian grad γ u f ↔ ∀ v ∈ γ.ker, ⟪grad u, grad v⟫_ℝ = f v := Iff.rfl

theorem hasWeakLaplacian_zero (grad : E →L[ℝ] G) (γ : E →L[ℝ] T) :
    HasWeakLaplacian grad γ 0 0 := fun _ _ ↦ by simp

section
variable {grad : E →L[ℝ] G} {γ : E →L[ℝ] T}
theorem HasWeakLaplacian.add {u₁ u₂ : E} {f₁ f₂ : StrongDual ℝ E}
    (h₁ : HasWeakLaplacian grad γ u₁ f₁) (h₂ : HasWeakLaplacian grad γ u₂ f₂) :
    HasWeakLaplacian grad γ (u₁ + u₂) (f₁ + f₂) :=
  fun v hv ↦ by simp only [map_add, inner_add_left, _root_.add_apply, h₁ v hv, h₂ v hv]

theorem HasWeakLaplacian.neg {u : E} {f : StrongDual ℝ E} (h : HasWeakLaplacian grad γ u f) :
    HasWeakLaplacian grad γ (-u) (-f) :=
  fun v hv ↦ by simp only [map_neg, inner_neg_left, _root_.neg_apply, h v hv]

theorem HasWeakLaplacian.sub {u₁ u₂ : E} {f₁ f₂ : StrongDual ℝ E}
    (h₁ : HasWeakLaplacian grad γ u₁ f₁) (h₂ : HasWeakLaplacian grad γ u₂ f₂) :
    HasWeakLaplacian grad γ (u₁ - u₂) (f₁ - f₂) :=
  fun v hv ↦ by simp only [map_sub, inner_sub_left, _root_.sub_apply, h₁ v hv, h₂ v hv]

theorem HasWeakLaplacian.smul (c : ℝ) {u : E} {f : StrongDual ℝ E}
    (h : HasWeakLaplacian grad γ u f) : HasWeakLaplacian grad γ (c • u) (c • f) :=
  fun v hv ↦ by simp only [map_smul, real_inner_smul_left, _root_.smul_apply, smul_eq_mul, h v hv]
end

/-- Equivalence between `HasWeakLaplacian grad γ u 0` and `u ∈ harmonicSubspace`. -/
theorem hasWeakLaplacian_zero_iff_mem_harmonicSubspace (grad : E →L[ℝ] G) (γ : E →L[ℝ] T)
    (u : E) : HasWeakLaplacian grad γ u 0 ↔ u ∈ harmonicSubspace (gradForm grad) γ := by
  simp [hasWeakLaplacian_iff, mem_harmonicSubspace_iff]
end GradientForm

/-! ### Mixed BVP weak solution, Lax–Milgram solver, and a priori continuity -/

section MixedWeakDef
variable {E G T TS : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup G] [InnerProductSpace ℝ G]
  [SeminormedAddCommGroup T] [NormedSpace ℝ T]
  [SeminormedAddCommGroup TS] [NormedSpace ℝ TS]

/-- Weak solution predicate for the mixed BVP with data `(f, φ, ψ)`. -/
def IsMixedWeakSolution (grad : E →L[ℝ] G) (γ : E →L[ℝ] T) (rS : T →L[ℝ] TS)
    (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker) (u : E) : Prop :=
  rS (γ u) = φ ∧
    ∀ v (hv : v ∈ (rS.comp γ).ker), ⟪grad u, grad v⟫_ℝ = f v + ψ ⟨γ v, hv⟩

@[grind =] theorem isMixedWeakSolution_iff (grad : E →L[ℝ] G) (γ : E →L[ℝ] T)
    (rS : T →L[ℝ] TS) (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker) (u : E) :
    IsMixedWeakSolution grad γ rS f φ ψ u ↔ rS (γ u) = φ ∧
      ∀ v (hv : v ∈ (rS.comp γ).ker), ⟪grad u, grad v⟫_ℝ = f v + ψ ⟨γ v, hv⟩ := Iff.rfl

theorem isMixedWeakSolution_iff_forall_ker (grad : E →L[ℝ] G) (γ : E →L[ℝ] T)
    (rS : T →L[ℝ] TS) (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker) (u : E) :
    IsMixedWeakSolution grad γ rS f φ ψ u ↔ rS (γ u) = φ ∧
      ∀ v : (rS.comp γ).ker, ⟪grad u, grad (v : E)⟫_ℝ = f v + ψ ⟨γ v, v.2⟩ :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun v ↦ h2 v v.2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun v hv ↦ h2 ⟨v, hv⟩⟩⟩

theorem isMixedWeakSolution_zero (grad : E →L[ℝ] G) (γ : E →L[ℝ] T) (rS : T →L[ℝ] TS) :
    IsMixedWeakSolution grad γ rS 0 0 0 0 := ⟨by simp, fun _ _ ↦ by simp⟩

section
variable {grad : E →L[ℝ] G} {γ : E →L[ℝ] T} {rS : T →L[ℝ] TS}
theorem IsMixedWeakSolution.add {f₁ f₂ : StrongDual ℝ E} {φ₁ φ₂ : TS}
    {ψ₁ ψ₂ : StrongDual ℝ rS.ker} {u₁ u₂ : E}
    (h₁ : IsMixedWeakSolution grad γ rS f₁ φ₁ ψ₁ u₁)
    (h₂ : IsMixedWeakSolution grad γ rS f₂ φ₂ ψ₂ u₂) :
    IsMixedWeakSolution grad γ rS (f₁ + f₂) (φ₁ + φ₂) (ψ₁ + ψ₂) (u₁ + u₂) :=
  ⟨by simp [map_add, h₁.1, h₂.1], fun v hv ↦ by
    simp only [map_add, inner_add_left, _root_.add_apply, h₁.2 v hv, h₂.2 v hv]; ring⟩

theorem IsMixedWeakSolution.sub {f₁ f₂ : StrongDual ℝ E} {φ₁ φ₂ : TS}
    {ψ₁ ψ₂ : StrongDual ℝ rS.ker} {u₁ u₂ : E}
    (h₁ : IsMixedWeakSolution grad γ rS f₁ φ₁ ψ₁ u₁)
    (h₂ : IsMixedWeakSolution grad γ rS f₂ φ₂ ψ₂ u₂) :
    IsMixedWeakSolution grad γ rS (f₁ - f₂) (φ₁ - φ₂) (ψ₁ - ψ₂) (u₁ - u₂) :=
  ⟨by simp [map_sub, h₁.1, h₂.1], fun v hv ↦ by
    simp only [map_sub, inner_sub_left, _root_.sub_apply, h₁.2 v hv, h₂.2 v hv]; ring⟩

theorem IsMixedWeakSolution.smul (c : ℝ) {f : StrongDual ℝ E} {φ : TS}
    {ψ : StrongDual ℝ rS.ker} {u : E} (h : IsMixedWeakSolution grad γ rS f φ ψ u) :
    IsMixedWeakSolution grad γ rS (c • f) (c • φ) (c • ψ) (c • u) :=
  ⟨by simp [map_smul, h.1], fun v hv ↦ by
    simp only [map_smul, real_inner_smul_left, _root_.smul_apply, smul_eq_mul, h.2 v hv]; ring⟩

/-- A mixed weak solution satisfies the interior weak Laplacian equation on `γ.ker`. -/
theorem IsMixedWeakSolution.hasWeakLaplacian {f : StrongDual ℝ E} {φ : TS}
    {ψ : StrongDual ℝ rS.ker} {u : E} (h : IsMixedWeakSolution grad γ rS f φ ψ u) :
    HasWeakLaplacian grad γ u f := fun v hv ↦ by
  have hvc := ker_le_ker_comp rS γ hv
  simpa [show (⟨γ v, hvc⟩ : rS.ker) = 0 from Subtype.ext (LinearMap.mem_ker.mp hv)] using
    h.2 v hvc
end
end MixedWeakDef

section MixedSolver
variable {E G T TS : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup TS] [NormedSpace ℝ TS] {grad : E →L[ℝ] G} {γ : E →L[ℝ] T}
  {rS : T →L[ℝ] TS} (hS : IsCoercive (zeroTraceForm (gradForm grad) (rS.comp γ)))

/-- Continuous linear Lax--Milgram solver `(f, ψ) ↦ u₀ ∈ (rS.comp γ).ker`. -/
def mixedZeroDirichletSolver :
    (StrongDual ℝ E × StrongDual ℝ rS.ker) →L[ℝ] (rS.comp γ).ker :=
  hS.solutionOfFunctional.comp
    ((((compL ℝ (rS.comp γ).ker E ℝ).flip (rS.comp γ).ker.subtypeL).comp (fst ℝ _ _)) +
      (((compL ℝ (rS.comp γ).ker rS.ker ℝ).flip (compKerTrace rS γ)).comp (snd ℝ _ _)))

theorem mixedZeroDirichletSolver_def : mixedZeroDirichletSolver hS =
    hS.solutionOfFunctional.comp
      ((((compL ℝ (rS.comp γ).ker E ℝ).flip (rS.comp γ).ker.subtypeL).comp (fst ℝ _ _)) +
        (((compL ℝ (rS.comp γ).ker rS.ker ℝ).flip (compKerTrace rS γ)).comp (snd ℝ _ _))) :=
  rfl

/-- Variational identity satisfied by `mixedZeroDirichletSolver hS (f, ψ)`. -/
@[grind =] theorem apply_mixedZeroDirichletSolver (f : StrongDual ℝ E)
    (ψ : StrongDual ℝ rS.ker) (v : E) (hv : v ∈ (rS.comp γ).ker) :
    ⟪grad (mixedZeroDirichletSolver hS (f, ψ) : E), grad v⟫_ℝ = f v + ψ ⟨γ v, hv⟩ := by
  change zeroTraceForm (gradForm grad) (rS.comp γ)
    (mixedZeroDirichletSolver hS (f, ψ)) ⟨v, hv⟩ = f v + ψ ⟨γ v, hv⟩
  rw [mixedZeroDirichletSolver_def, ContinuousLinearMap.comp_apply,
    hS.apply_solutionOfFunctional_eq]; rfl

theorem eq_mixedZeroDirichletSolver_iff {f : StrongDual ℝ E} {ψ : StrongDual ℝ rS.ker}
    {u₀ : (rS.comp γ).ker} : u₀ = mixedZeroDirichletSolver hS (f, ψ) ↔
      ∀ v (hv : v ∈ (rS.comp γ).ker),
        ⟪grad (u₀ : E), grad v⟫_ℝ = f v + ψ ⟨γ v, hv⟩ := by
  refine ⟨fun h v hv ↦ h ▸ apply_mixedZeroDirichletSolver hS f ψ v hv, fun h ↦ ?_⟩
  rw [mixedZeroDirichletSolver_def, ContinuousLinearMap.comp_apply]
  exact hS.eq_solutionOfFunctional fun v ↦ by
    rw [zeroTraceForm_apply, gradForm_apply]; exact h v v.2

section CompletePartialTrace
variable [CompleteSpace TS] (hrS : Function.Surjective rS) (hγ : Function.Surjective γ)

/-- Continuous linear `gradForm grad`-harmonic extension `TS →L[ℝ] E` along `rS.comp γ`. -/
def mixedHarmonicLift : TS →L[ℝ] E := hS.harmonicLift (hrS.comp hγ)

theorem mixedHarmonicLift_def :
    mixedHarmonicLift hS hrS hγ = hS.harmonicLift (hrS.comp hγ) := rfl

@[simp, grind =] theorem trace_mixedHarmonicLift (φ : TS) :
    rS (γ (mixedHarmonicLift hS hrS hγ φ)) = φ := hS.trace_harmonicLift (hrS.comp hγ) φ

@[simp] theorem apply_mixedHarmonicLift_zeroTrace (φ : TS) (v : (rS.comp γ).ker) :
    ⟪grad (mixedHarmonicLift hS hrS hγ φ), grad v⟫_ℝ = 0 :=
  hS.apply_harmonicLift_zeroTrace (hrS.comp hγ) φ v

/-- Bundled continuous linear mixed BVP solver `(f, φ, ψ) ↦ u : E`. -/
def mixedWeakSolverL : (StrongDual ℝ E × TS × StrongDual ℝ rS.ker) →L[ℝ] E :=
  (mixedHarmonicLift hS hrS hγ).comp ((fst ℝ _ _).comp (snd ℝ _ _)) +
    (rS.comp γ).ker.subtypeL.comp ((mixedZeroDirichletSolver hS).comp
      ((fst ℝ _ _).prod ((snd ℝ _ _).comp (snd ℝ _ _))))

/-- Mixed BVP solver `(f, φ, ψ) ↦ mixedHarmonicLift φ + mixedZeroDirichletSolver (f, ψ)`. -/
def mixedWeakSolver (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker) : E :=
  mixedHarmonicLift hS hrS hγ φ + (mixedZeroDirichletSolver hS (f, ψ) : E)

theorem mixedWeakSolver_def (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker) :
    mixedWeakSolver hS hrS hγ f φ ψ =
      mixedHarmonicLift hS hrS hγ φ + (mixedZeroDirichletSolver hS (f, ψ) : E) := rfl

@[simp, grind =] theorem mixedWeakSolverL_apply (f : StrongDual ℝ E) (φ : TS)
    (ψ : StrongDual ℝ rS.ker) :
    mixedWeakSolverL hS hrS hγ (f, φ, ψ) = mixedWeakSolver hS hrS hγ f φ ψ := rfl

/-- `mixedWeakSolver` yields an `IsMixedWeakSolution` for `(f, φ, ψ)`. -/
theorem isMixedWeakSolution_mixedWeakSolver (f : StrongDual ℝ E) (φ : TS)
    (ψ : StrongDual ℝ rS.ker) :
    IsMixedWeakSolution grad γ rS f φ ψ (mixedWeakSolver hS hrS hγ f φ ψ) :=
  ⟨by have hu0 : rS (γ (mixedZeroDirichletSolver hS (f, ψ) : E)) = 0 :=
        (mixedZeroDirichletSolver hS (f, ψ)).2
      rw [mixedWeakSolver_def, map_add, map_add, trace_mixedHarmonicLift, hu0, add_zero],
    fun v hv ↦ by
      rw [mixedWeakSolver_def, map_add, inner_add_left,
        apply_mixedHarmonicLift_zeroTrace hS hrS hγ φ ⟨v, hv⟩, zero_add,
        apply_mixedZeroDirichletSolver]⟩

/-- Any `IsMixedWeakSolution` coincides with `mixedWeakSolver`. -/
theorem eq_mixedWeakSolver_of_isMixedWeakSolution {f : StrongDual ℝ E} {φ : TS}
    {ψ : StrongDual ℝ rS.ker} {u : E} (hu : IsMixedWeakSolution grad γ rS f φ ψ u) :
    u = mixedWeakSolver hS hrS hγ f φ ψ := by
  have hker : u - mixedHarmonicLift hS hrS hγ φ ∈ (rS.comp γ).ker := by
    simp only [LinearMap.mem_ker, coe_coe, comp_apply, map_sub, hu.1,
      trace_mixedHarmonicLift, sub_self]
  refine eq_add_of_sub_eq' (congrArg Subtype.val ((eq_mixedZeroDirichletSolver_iff hS).mpr
    fun v hv ↦ ?_ : (⟨u - mixedHarmonicLift hS hrS hγ φ, hker⟩ : (rS.comp γ).ker) = _))
  change ⟪grad (u - mixedHarmonicLift hS hrS hγ φ), grad v⟫_ℝ = f v + ψ ⟨γ v, hv⟩
  rw [map_sub, inner_sub_left, hu.2 v hv,
    apply_mixedHarmonicLift_zeroTrace hS hrS hγ φ ⟨v, hv⟩, sub_zero]

theorem isMixedWeakSolution_iff_eq_mixedWeakSolver {f : StrongDual ℝ E} {φ : TS}
    {ψ : StrongDual ℝ rS.ker} {u : E} :
    IsMixedWeakSolution grad γ rS f φ ψ u ↔ u = mixedWeakSolver hS hrS hγ f φ ψ :=
  ⟨eq_mixedWeakSolver_of_isMixedWeakSolution hS hrS hγ,
    fun h ↦ h ▸ isMixedWeakSolution_mixedWeakSolver hS hrS hγ f φ ψ⟩

include hS hrS hγ in
/-- **Existence and uniqueness** of the mixed BVP weak solution for every `(f, φ, ψ)`. -/
theorem existsUnique_isMixedWeakSolution (f : StrongDual ℝ E) (φ : TS)
    (ψ : StrongDual ℝ rS.ker) : ∃! u : E, IsMixedWeakSolution grad γ rS f φ ψ u :=
  ⟨mixedWeakSolver hS hrS hγ f φ ψ, isMixedWeakSolution_mixedWeakSolver hS hrS hγ f φ ψ,
    fun _ hu ↦ eq_mixedWeakSolver_of_isMixedWeakSolution hS hrS hγ hu⟩

@[simp] theorem mixedWeakSolver_zero : mixedWeakSolver hS hrS hγ 0 0 0 = 0 := by
  rw [← mixedWeakSolverL_apply]; exact map_zero _

theorem mixedWeakSolver_add (f₁ f₂ : StrongDual ℝ E) (φ₁ φ₂ : TS)
    (ψ₁ ψ₂ : StrongDual ℝ rS.ker) :
    mixedWeakSolver hS hrS hγ (f₁ + f₂) (φ₁ + φ₂) (ψ₁ + ψ₂) =
      mixedWeakSolver hS hrS hγ f₁ φ₁ ψ₁ +
        mixedWeakSolver hS hrS hγ f₂ φ₂ ψ₂ := by
  rw [mixedWeakSolver_def, ← Prod.mk_add_mk, map_add, map_add, Submodule.coe_add]
  simp only [mixedWeakSolver_def]; abel

theorem mixedWeakSolver_sub (f₁ f₂ : StrongDual ℝ E) (φ₁ φ₂ : TS)
    (ψ₁ ψ₂ : StrongDual ℝ rS.ker) :
    mixedWeakSolver hS hrS hγ (f₁ - f₂) (φ₁ - φ₂) (ψ₁ - ψ₂) =
      mixedWeakSolver hS hrS hγ f₁ φ₁ ψ₁ -
        mixedWeakSolver hS hrS hγ f₂ φ₂ ψ₂ := by
  rw [mixedWeakSolver_def, ← Prod.mk_sub_mk, map_sub, map_sub, Submodule.coe_sub]
  simp only [mixedWeakSolver_def]; abel

theorem mixedWeakSolver_smul (c : ℝ) (f : StrongDual ℝ E) (φ : TS)
    (ψ : StrongDual ℝ rS.ker) : mixedWeakSolver hS hrS hγ (c • f) (c • φ) (c • ψ) =
      c • mixedWeakSolver hS hrS hγ f φ ψ := by
  simp only [mixedWeakSolver_def, ← Prod.smul_mk, map_smul, SetLike.val_smul, smul_add]

/-- Affine superposition decomposition of `mixedWeakSolver`. -/
theorem mixedWeakSolver_decomp (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker) :
    mixedWeakSolver hS hrS hγ f φ ψ = mixedWeakSolver hS hrS hγ f 0 0 +
      mixedWeakSolver hS hrS hγ 0 φ 0 + mixedWeakSolver hS hrS hγ 0 0 ψ := by
  have h12 := mixedWeakSolver_add hS hrS hγ f 0 0 φ 0 0
  simpa using (mixedWeakSolver_add hS hrS hγ f 0 φ 0 0 ψ).trans (by rw [← h12]; simp)

/-- Operator-norm bound on `mixedWeakSolver` separating Dirichlet and interior/Neumann norms. -/
theorem norm_mixedWeakSolver_le (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker) :
    ‖mixedWeakSolver hS hrS hγ f φ ψ‖ ≤ ‖mixedHarmonicLift hS hrS hγ‖ * ‖φ‖ +
      ‖mixedZeroDirichletSolver hS‖ * (‖f‖ + ‖ψ‖) :=
  (norm_add_le _ _).trans <| add_le_add ((mixedHarmonicLift hS hrS hγ).le_opNorm φ) <|
    ((mixedZeroDirichletSolver hS).le_opNorm (f, ψ)).trans <| mul_le_mul_of_nonneg_left
      (max_le (by linarith [norm_nonneg ψ]) (by linarith [norm_nonneg f])) (norm_nonneg _)

/-- A priori continuous dependence `‖u‖ ≤ C * (‖f‖ + ‖φ‖ + ‖ψ‖)`. -/
theorem exists_norm_mixedWeakSolver_le :
    ∃ C > 0, ∀ (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker),
      ‖mixedWeakSolver hS hrS hγ f φ ψ‖ ≤ C * (‖f‖ + ‖φ‖ + ‖ψ‖) :=
  ⟨‖mixedHarmonicLift hS hrS hγ‖ + ‖mixedZeroDirichletSolver hS‖ + 1, by positivity,
    fun f φ ψ ↦ (norm_mixedWeakSolver_le hS hrS hγ f φ ψ).trans <| by
      nlinarith [norm_nonneg f, norm_nonneg φ, norm_nonneg ψ,
        norm_nonneg (mixedHarmonicLift hS hrS hγ), norm_nonneg (mixedZeroDirichletSolver hS)]⟩
end CompletePartialTrace
end MixedSolver

/-! ### Weak normal derivative, boundary restrictions, and Green's vanishing-flux identity -/

section WeakNormalDeriv
variable {E G T TC TS : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [CompleteSpace T] [NormedAddCommGroup TC] [NormedSpace ℝ TC]
  [NormedAddCommGroup TS] [NormedSpace ℝ TS] {grad : E →L[ℝ] G} {γ : E →L[ℝ] T}

section
variable (h0 : IsCoercive (zeroTraceForm (gradForm grad) γ)) (hγ : Function.Surjective γ)

/-- Weak Green normal derivative `∂_n u ∈ StrongDual ℝ T` associated to `(u, f)`. -/
def weakNormalDeriv (u : E) (f : StrongDual ℝ E) : StrongDual ℝ T :=
  (gradForm grad u - f).comp (h0.harmonicLift hγ)

theorem weakNormalDeriv_def (u : E) (f : StrongDual ℝ E) :
    weakNormalDeriv h0 hγ u f = (gradForm grad u - f).comp (h0.harmonicLift hγ) := rfl

@[simp, grind =] theorem weakNormalDeriv_apply (u : E) (f : StrongDual ℝ E) (φ : T) :
    weakNormalDeriv h0 hγ u f φ =
      ⟪grad u, grad (h0.harmonicLift hγ φ)⟫_ℝ - f (h0.harmonicLift hγ φ) := rfl

/-- Lift-independence of `weakNormalDeriv` when `HasWeakLaplacian grad γ u f`. -/
theorem weakNormalDeriv_apply_trace {u : E} {f : StrongDual ℝ E}
    (hu : HasWeakLaplacian grad γ u f) (v : E) :
    weakNormalDeriv h0 hγ u f (γ v) = ⟪grad u, grad v⟫_ℝ - f v := by
  have hv := hu (v - h0.harmonicLift hγ (γ v)) <| by
    rw [LinearMap.mem_ker, coe_coe, map_sub, h0.trace_harmonicLift hγ (γ v), sub_self]
  simp only [map_sub, inner_sub_right] at hv; rw [weakNormalDeriv_apply]; linarith

@[simp] theorem weakNormalDeriv_zero : weakNormalDeriv h0 hγ 0 0 = 0 := by ext φ; simp

theorem weakNormalDeriv_add (u₁ u₂ : E) (f₁ f₂ : StrongDual ℝ E) :
    weakNormalDeriv h0 hγ (u₁ + u₂) (f₁ + f₂) =
      weakNormalDeriv h0 hγ u₁ f₁ + weakNormalDeriv h0 hγ u₂ f₂ := by
  ext φ; simp only [weakNormalDeriv_apply, map_add, inner_add_left, _root_.add_apply]; ring

theorem weakNormalDeriv_sub (u₁ u₂ : E) (f₁ f₂ : StrongDual ℝ E) :
    weakNormalDeriv h0 hγ (u₁ - u₂) (f₁ - f₂) =
      weakNormalDeriv h0 hγ u₁ f₁ - weakNormalDeriv h0 hγ u₂ f₂ := by
  ext φ; simp only [weakNormalDeriv_apply, map_sub, inner_sub_left, _root_.sub_apply]; ring

theorem weakNormalDeriv_smul (c : ℝ) (u : E) (f : StrongDual ℝ E) :
    weakNormalDeriv h0 hγ (c • u) (c • f) = c • weakNormalDeriv h0 hγ u f := by
  ext φ; simp only [weakNormalDeriv_apply, map_smul, real_inner_smul_left,
    _root_.smul_apply, smul_eq_mul]; ring

/-- Dual norm bound on `weakNormalDeriv h0 hγ u f`. -/
theorem opNorm_weakNormalDeriv_le (u : E) (f : StrongDual ℝ E) :
    ‖weakNormalDeriv h0 hγ u f‖ ≤
      (‖grad‖ ^ 2 * ‖u‖ + ‖f‖) * ‖h0.harmonicLift hγ‖ := by
  have hg : ‖gradForm grad u‖ ≤ ‖grad‖ ^ 2 * ‖u‖ :=
    ((gradForm grad).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (opNorm_gradForm_le grad) (norm_nonneg u))
  exact (opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by gcongr)) (norm_nonneg _))

/-- Dual norm bound on `weakNormalDeriv h0 hγ u 0` for harmonic functions. -/
theorem opNorm_weakNormalDeriv_zero_le (u : E) :
    ‖weakNormalDeriv h0 hγ u 0‖ ≤ ‖grad‖ ^ 2 * ‖h0.harmonicLift hγ‖ * ‖u‖ := by
  simpa [mul_assoc, mul_left_comm, mul_comm] using opNorm_weakNormalDeriv_le h0 hγ u 0
end

section
variable (rCompl : T →L[ℝ] TC) (h0 : IsCoercive (zeroTraceForm (gradForm grad) γ))
  (hγ : Function.Surjective γ)

/-- Restriction of `weakNormalDeriv h0 hγ u f` to `rCompl.ker`. -/
def weakNormalDerivOn (u : E) (f : StrongDual ℝ E) : StrongDual ℝ rCompl.ker :=
  (weakNormalDeriv h0 hγ u f).comp rCompl.ker.subtypeL

theorem weakNormalDerivOn_def (u : E) (f : StrongDual ℝ E) :
    weakNormalDerivOn rCompl h0 hγ u f =
      (weakNormalDeriv h0 hγ u f).comp rCompl.ker.subtypeL := rfl

@[simp, grind =] theorem weakNormalDerivOn_apply (u : E) (f : StrongDual ℝ E) (φ : rCompl.ker) :
    weakNormalDerivOn rCompl h0 hγ u f φ = weakNormalDeriv h0 hγ u f φ := rfl

@[simp] theorem weakNormalDerivOn_zero :
    weakNormalDerivOn rCompl h0 hγ 0 0 = 0 := by ext φ; simp

theorem weakNormalDerivOn_add (u₁ u₂ : E) (f₁ f₂ : StrongDual ℝ E) :
    weakNormalDerivOn rCompl h0 hγ (u₁ + u₂) (f₁ + f₂) =
      weakNormalDerivOn rCompl h0 hγ u₁ f₁ + weakNormalDerivOn rCompl h0 hγ u₂ f₂ := by
  ext φ; simp [weakNormalDeriv_add]

theorem weakNormalDerivOn_sub (u₁ u₂ : E) (f₁ f₂ : StrongDual ℝ E) :
    weakNormalDerivOn rCompl h0 hγ (u₁ - u₂) (f₁ - f₂) =
      weakNormalDerivOn rCompl h0 hγ u₁ f₁ - weakNormalDerivOn rCompl h0 hγ u₂ f₂ := by
  ext φ; simp [weakNormalDeriv_sub]

theorem weakNormalDerivOn_smul (c : ℝ) (u : E) (f : StrongDual ℝ E) :
    weakNormalDerivOn rCompl h0 hγ (c • u) (c • f) =
      c • weakNormalDerivOn rCompl h0 hγ u f := by ext φ; simp [weakNormalDeriv_smul]

/-- Dual norm bound on the restricted normal derivative `weakNormalDerivOn`. -/
theorem opNorm_weakNormalDerivOn_le (u : E) (f : StrongDual ℝ E) :
    ‖weakNormalDerivOn rCompl h0 hγ u f‖ ≤ ‖weakNormalDeriv h0 hγ u f‖ :=
  (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
    (Submodule.norm_subtypeL_le rCompl.ker) (norm_nonneg _)).trans_eq (mul_one _))
end

section
variable (h0 : IsCoercive (zeroTraceForm (gradForm grad) γ)) (hγ : Function.Surjective γ)
  (rS : T →L[ℝ] TS)

/-- Characterization of `IsMixedWeakSolution` via `HasWeakLaplacian` and `weakNormalDerivOn`. -/
theorem isMixedWeakSolution_iff_hasWeakLaplacian_and_weakNormalDerivOn
    (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker) (u : E) :
    IsMixedWeakSolution grad γ rS f φ ψ u ↔
      HasWeakLaplacian grad γ u f ∧ rS (γ u) = φ ∧ weakNormalDerivOn rS h0 hγ u f = ψ := by
  constructor
  · intro hu; have hL := hu.hasWeakLaplacian
    refine ⟨hL, hu.1, ContinuousLinearMap.ext fun η ↦ ?_⟩; obtain ⟨v, hv⟩ := hγ (η : T)
    have hvk : v ∈ (rS.comp γ).ker := by
      rw [LinearMap.mem_ker, coe_coe, comp_apply, hv]; exact LinearMap.mem_ker.mp η.2
    rw [weakNormalDerivOn_apply, ← hv, weakNormalDeriv_apply_trace h0 hγ hL v, hu.2 v hvk,
      show (⟨γ v, hvk⟩ : rS.ker) = η from Subtype.ext hv]; ring
  · rintro ⟨hL, htr, hnd⟩; refine ⟨htr, fun v hv ↦ ?_⟩
    have hnd_v : weakNormalDeriv h0 hγ u f (γ v) = ψ ⟨γ v, hv⟩ := by
      simpa using DFunLike.congr_fun hnd ⟨γ v, hv⟩
    linarith [weakNormalDeriv_apply_trace h0 hγ hL v]

/-- If `weakNormalDerivOn rS h0 hγ w f = 0` and `rS (γ v) = 0`, `weakNormalDeriv` kills `γ v`. -/
theorem weakNormalDeriv_apply_trace_eq_zero_of_weakNormalDerivOn_eq_zero {w : E}
    {f : StrongDual ℝ E} {v : E} (hv : rS (γ v) = 0)
    (hnd : weakNormalDerivOn rS h0 hγ w f = 0) : weakNormalDeriv h0 hγ w f (γ v) = 0 := by
  simpa using DFunLike.congr_fun hnd ⟨γ v, hv⟩

/-- **Green vanishing-flux identity**: if `HasWeakLaplacian grad γ w f`, `rS (γ v) = 0`, and
`weakNormalDerivOn rS h0 hγ w f = 0`, then `⟪grad w, grad v⟫_ℝ = f v`. -/
theorem inner_grad_eq_apply_of_weakNormalDerivOn_eq_zero {w : E} {f : StrongDual ℝ E} {v : E}
    (hw : HasWeakLaplacian grad γ w f) (hv : rS (γ v) = 0)
    (hnd : weakNormalDerivOn rS h0 hγ w f = 0) : ⟪grad w, grad v⟫_ℝ = f v := by
  linarith [weakNormalDeriv_apply_trace h0 hγ hw v,
    weakNormalDeriv_apply_trace_eq_zero_of_weakNormalDerivOn_eq_zero h0 hγ rS hv hnd]
end

/-- The weak normal derivative restriction of `mixedWeakSolver hS hrS hγ f φ ψ` equals `ψ`. -/
theorem weakNormalDerivOn_mixedWeakSolver [CompleteSpace TS] {rS : T →L[ℝ] TS}
    (hS : IsCoercive (zeroTraceForm (gradForm grad) (rS.comp γ))) (hγ : Function.Surjective γ)
    (hrS : Function.Surjective rS) (f : StrongDual ℝ E) (φ : TS) (ψ : StrongDual ℝ rS.ker) :
    weakNormalDerivOn rS (isCoercive_zeroTraceForm_of_comp hS) hγ
      (mixedWeakSolver hS hrS hγ f φ ψ) f = ψ :=
  ((isMixedWeakSolution_iff_hasWeakLaplacian_and_weakNormalDerivOn
    (isCoercive_zeroTraceForm_of_comp hS) hγ rS f φ ψ _).mp
      (isMixedWeakSolution_mixedWeakSolver hS hrS hγ f φ ψ)).2.2

end WeakNormalDeriv

/-! ### Generic induced Hilbert space utility and boundary energy inner products -/

section InducedHilbert
/-- Type wrapper equipping a normed space `X` with the complete Hilbert structure pulled back
along a bounded-below continuous linear map `Φ : X →L[ℝ] H`. -/
@[ext]
structure InducedHilbertSpace {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Φ : X →L[ℝ] H) (hΦ : ∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖Φ x‖) where
  /-- Underlying element of `X`. -/
  val : X

namespace InducedHilbertSpace
variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Induced `AddCommGroup` structure transported from `X`. -/
instance {Φ : X →L[ℝ] H} {hΦ : ∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖Φ x‖} :
    AddCommGroup (InducedHilbertSpace Φ hΦ) :=
  Equiv.addCommGroup
    { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Induced real `Module` structure transported from `X`. -/
instance {Φ : X →L[ℝ] H} {hΦ : ∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖Φ x‖} :
    Module ℝ (InducedHilbertSpace Φ hΦ) :=
  AddEquiv.module ℝ
    { toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl }

/-- Underlying linear map `InducedHilbertSpace Φ hΦ →ₗ[ℝ] H` sending `u ↦ Φ u.val`. -/
def toAmbientLinear (Φ : X →L[ℝ] H) (hΦ : ∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖Φ x‖) :
    InducedHilbertSpace Φ hΦ →ₗ[ℝ] H where
  toFun u := Φ u.val; map_add' u v := map_add Φ u.val v.val; map_smul' c u := map_smul Φ c u.val

section InducedInstances
variable {Φ : X →L[ℝ] H} {hΦ : ∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖Φ x‖}

@[simp] theorem val_zero : ((0 : InducedHilbertSpace Φ hΦ).val) = 0 := rfl

@[simp] theorem val_add (u v : InducedHilbertSpace Φ hΦ) : (u + v).val = u.val + v.val := rfl

@[simp] theorem val_neg (u : InducedHilbertSpace Φ hΦ) : (-u).val = -u.val := rfl

@[simp] theorem val_sub (u v : InducedHilbertSpace Φ hΦ) : (u - v).val = u.val - v.val := rfl

@[simp] theorem val_smul (c : ℝ) (u : InducedHilbertSpace Φ hΦ) :
    (c • u).val = c • u.val := rfl

@[simp] theorem toAmbientLinear_apply (u : InducedHilbertSpace Φ hΦ) :
    toAmbientLinear Φ hΦ u = Φ u.val := rfl

/-- Injectivity of `toAmbientLinear Φ hΦ` from the lower bound `hΦ`. -/
theorem toAmbientLinear_injective : Function.Injective (toAmbientLinear Φ hΦ) := by
  intro u v huv; rcases hΦ with ⟨c, hc, hle⟩
  have h1 := hle (u.val - v.val)
  rw [show Φ (u.val - v.val) = 0 from by rw [map_sub]; exact sub_eq_zero.mpr huv, norm_zero] at h1
  exact InducedHilbertSpace.ext
    (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u.val - v.val)])))

/-- Induced `NormedAddCommGroup` structure pulled back along `toAmbientLinear Φ hΦ`. -/
instance : NormedAddCommGroup (InducedHilbertSpace Φ hΦ) :=
  fast_instance% NormedAddCommGroup.induced (InducedHilbertSpace Φ hΦ) H
    (toAmbientLinear Φ hΦ) toAmbientLinear_injective

/-- Induced real `InnerProductSpace` structure pulled back along `toAmbientLinear Φ hΦ`. -/
instance : InnerProductSpace ℝ (InducedHilbertSpace Φ hΦ) :=
  fast_instance% InnerProductSpace.induced (toAmbientLinear Φ hΦ)

@[simp] theorem norm_eq (u : InducedHilbertSpace Φ hΦ) : ‖u‖ = ‖Φ u.val‖ := rfl

@[simp] theorem inner_eq (u v : InducedHilbertSpace Φ hΦ) :
    ⟪u, v⟫_ℝ = ⟪Φ u.val, Φ v.val⟫_ℝ := rfl
end InducedInstances

/-- Canonical continuous linear equivalence `X ≃L[ℝ] InducedHilbertSpace Φ hΦ`. -/
def toEnergy (Φ : X →L[ℝ] H) (hΦ : ∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖Φ x‖) :
    X ≃L[ℝ] InducedHilbertSpace Φ hΦ where
  toFun x := ⟨x⟩; invFun := val; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  continuous_toFun :=
    (({ toFun := fun x ↦ ⟨x⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      X →ₗ[ℝ] InducedHilbertSpace Φ hΦ).mkContinuous ‖Φ‖ fun x ↦ Φ.le_opNorm x).continuous
  continuous_invFun := have ⟨c, hc, hle⟩ := hΦ
    (({ toFun := val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      InducedHilbertSpace Φ hΦ →ₗ[ℝ] X).mkContinuous c⁻¹
        fun u ↦ (le_inv_mul_iff₀ hc).mpr (hle u.val)).continuous

/-- Linear isometry `InducedHilbertSpace Φ hΦ →ₗᵢ[ℝ] H`. -/
def toAmbientIsometry (Φ : X →L[ℝ] H)
    (hΦ : ∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖Φ x‖) :
    InducedHilbertSpace Φ hΦ →ₗᵢ[ℝ] H where
  toLinearMap := toAmbientLinear Φ hΦ; norm_map' _ := rfl

section InducedAPI
variable {Φ : X →L[ℝ] H} {hΦ : ∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖Φ x‖}

@[simp] theorem toEnergy_apply_val (x : X) : (toEnergy Φ hΦ x).val = x := rfl

@[simp] theorem toEnergy_symm_apply (u : InducedHilbertSpace Φ hΦ) :
    (toEnergy Φ hΦ).symm u = u.val := rfl

theorem norm_toEnergy (x : X) : ‖toEnergy Φ hΦ x‖ = ‖Φ x‖ := rfl

theorem inner_toEnergy (x y : X) :
    ⟪toEnergy Φ hΦ x, toEnergy Φ hΦ y⟫_ℝ = ⟪Φ x, Φ y⟫_ℝ := rfl

@[simp] theorem toAmbientIsometry_apply (u : InducedHilbertSpace Φ hΦ) :
    toAmbientIsometry Φ hΦ u = Φ u.val := rfl

/-- Completeness of `InducedHilbertSpace Φ hΦ` transferred from a complete base space `X`. -/
instance [CompleteSpace X] : CompleteSpace (InducedHilbertSpace Φ hΦ) :=
  ({ toEquiv := (toEnergy Φ hΦ).toEquiv,
     uniformContinuous_toFun := (toEnergy Φ hΦ).toContinuousLinearMap.uniformContinuous,
     uniformContinuous_invFun := (toEnergy Φ hΦ).symm.toContinuousLinearMap.uniformContinuous } :
    X ≃ᵤ InducedHilbertSpace Φ hΦ).completeSpace_iff.mp inferInstance
end InducedAPI
end InducedHilbertSpace
end InducedHilbert

/-! ### Three canonical boundary harmonic lifts and two-sided energy equivalences -/

section EnergyEquivalences
variable {E G T TS TC : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup TS] [NormedSpace ℝ TS] [NormedAddCommGroup TC] [NormedSpace ℝ TC]
  {grad : E →L[ℝ] G} {γ : E →L[ℝ] T} {rS : T →L[ℝ] TS}

private lemma sq_lower_of_op_le {c C nφ nu esq : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hφ : 0 ≤ nφ)
    (hnu : 0 ≤ nu) (hle : nφ ≤ C * nu) (hcoer : c * nu * nu ≤ esq) :
    (Real.sqrt c / (C + 1) * nφ) ^ 2 ≤ esq := by
  have h1 : (nφ / (C + 1)) ^ 2 ≤ nu ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by nlinarith)) 2
  have h2 : (Real.sqrt c / (C + 1) * nφ) ^ 2 = c * (nφ / (C + 1)) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hc.le, div_pow]; ring
  nlinarith

private lemma equiv_of_isBoundedBelow {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (Φ : X →L[ℝ] H)
    (hlo : ∃ c > 0, ∀ x : X, c * ‖x‖ ≤ ‖Φ x‖) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ x : X, c₁ * ‖x‖ ≤ ‖Φ x‖ ∧ ‖Φ x‖ ≤ c₂ * ‖x‖ :=
  let ⟨c₁, hc₁, h⟩ := hlo
  ⟨c₁, hc₁, ‖Φ‖ + 1, by positivity, fun x ↦ ⟨h x,
    (Φ.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))⟩⟩

section NeumannLift
variable (hS : IsCoercive (zeroTraceForm (gradForm grad) (rS.comp γ)))

/-- Neumann harmonic lift `StrongDual ℝ rS.ker →L[ℝ] E`. -/
def neumannHarmonicLift : StrongDual ℝ rS.ker →L[ℝ] E :=
  (rS.comp γ).ker.subtypeL.comp
    ((mixedZeroDirichletSolver hS).comp (inr ℝ (StrongDual ℝ E) (StrongDual ℝ rS.ker)))

theorem neumannHarmonicLift_def : neumannHarmonicLift hS = (rS.comp γ).ker.subtypeL.comp
    ((mixedZeroDirichletSolver hS).comp (inr ℝ (StrongDual ℝ E) (StrongDual ℝ rS.ker))) := rfl

theorem neumannHarmonicLift_mem_ker (ψ : StrongDual ℝ rS.ker) :
    neumannHarmonicLift hS ψ ∈ (rS.comp γ).ker := (mixedZeroDirichletSolver hS (0, ψ)).2

@[simp] theorem trace_neumannHarmonicLift (ψ : StrongDual ℝ rS.ker) :
    rS (γ (neumannHarmonicLift hS ψ)) = 0 := neumannHarmonicLift_mem_ker hS ψ

theorem neumannHarmonicLift_eq_mixedWeakSolver [CompleteSpace TS] (hrS : Function.Surjective rS)
    (hγ : Function.Surjective γ) (ψ : StrongDual ℝ rS.ker) :
    neumannHarmonicLift hS ψ = mixedWeakSolver hS hrS hγ 0 0 ψ := by
  rw [neumannHarmonicLift_def, mixedWeakSolver_def, map_zero, zero_add]; rfl

/-- Variational flux identity for `neumannHarmonicLift hS ψ` against `(rS.comp γ).ker`. -/
@[grind =] theorem neumannHarmonicLift_inner (ψ : StrongDual ℝ rS.ker) {v : E}
    (hv : v ∈ (rS.comp γ).ker) :
    ⟪grad (neumannHarmonicLift hS ψ), grad v⟫_ℝ = ψ ⟨γ v, hv⟩ := by
  change ⟪grad (mixedZeroDirichletSolver hS (0, ψ) : E), grad v⟫_ℝ = _
  simpa using apply_mixedZeroDirichletSolver hS 0 ψ v hv

/-- Energy embedding `StrongDual ℝ rS.ker →L[ℝ] G` via `grad ∘ neumannHarmonicLift`. -/
def neumannEnergyMap : StrongDual ℝ rS.ker →L[ℝ] G := grad.comp (neumannHarmonicLift hS)

@[simp, grind =] theorem neumannEnergyMap_apply (ψ : StrongDual ℝ rS.ker) :
    neumannEnergyMap hS ψ = grad (neumannHarmonicLift hS ψ) := rfl

/-- Quantitative upper bound on `‖grad (neumannHarmonicLift hS ψ)‖` from coercivity. -/
theorem norm_grad_neumannHarmonicLift_le {cS : ℝ} (hcS : 0 < cS)
    (hcoer : ∀ z ∈ (rS.comp γ).ker, cS * ‖z‖ ^ 2 ≤ ‖grad z‖ ^ 2)
    (ψ : StrongDual ℝ rS.ker) :
    ‖grad (neumannHarmonicLift hS ψ)‖ ≤ (‖γ‖ / Real.sqrt cS) * ‖ψ‖ := by
  let u := neumannHarmonicLift hS ψ; have hu_mem := neumannHarmonicLift_mem_ker hS ψ
  have hu_le : ‖grad u‖ ^ 2 ≤ ‖ψ‖ * ‖γ‖ * ‖u‖ :=
    ((real_inner_self_eq_norm_sq _).symm.trans (neumannHarmonicLift_inner hS ψ hu_mem)).trans_le <|
      ((le_abs_self _).trans (ψ.le_opNorm _)).trans <|
        (mul_le_mul_of_nonneg_left (γ.le_opNorm u) (norm_nonneg ψ)).trans_eq (by ring)
  have hnorm_u : cS * ‖u‖ ≤ ‖ψ‖ * ‖γ‖ := by
    by_cases hu0 : ‖u‖ = 0
    · rw [hu0, mul_zero]; positivity
    · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0))).mp
        (by nlinarith [hcoer u hu_mem, hu_le])
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, div_pow, Real.sq_sqrt hcS.le, div_mul_eq_mul_div, le_div_iff₀ hcS]
  nlinarith [hcS.le, hu_le, hnorm_u, mul_nonneg (norm_nonneg ψ) (norm_nonneg γ)]

/-- Lower energy bound for `neumannEnergyMap hS` when `γ` is surjective onto complete `T`. -/
theorem isBoundedBelow_neumannEnergyMap [CompleteSpace T] (hγ : Function.Surjective γ) :
    ∃ c > 0, ∀ ψ : StrongDual ℝ rS.ker, c * ‖ψ‖ ≤ ‖neumannEnergyMap hS ψ‖ := by
  let h0 := isCoercive_zeroTraceForm_of_comp hS; let H₀ := h0.harmonicLift hγ
  let K := ‖grad.comp H₀‖ + 1; have hK : 0 < K := by positivity
  refine ⟨K⁻¹, inv_pos.mpr hK, fun ψ ↦ (inv_mul_le_iff₀ hK).mpr
    (opNorm_le_bound _ (mul_nonneg hK.le (norm_nonneg _)) fun η ↦ ?_)⟩
  let v := H₀ (η : T); have hv_tr := h0.trace_harmonicLift hγ (η : T)
  have hv_mem : v ∈ (rS.comp γ).ker := by
    rw [LinearMap.mem_ker, coe_coe, comp_apply, hv_tr]; exact LinearMap.mem_ker.mp η.2
  have hη_eq : ψ η = ⟪grad (neumannHarmonicLift hS ψ), grad v⟫_ℝ := by
    have hinner := neumannHarmonicLift_inner hS ψ hv_mem
    rw [show (⟨γ v, hv_mem⟩ : rS.ker) = η from Subtype.ext hv_tr] at hinner; exact hinner.symm
  have hgv : ‖grad v‖ ≤ K * ‖η‖ := ((grad.comp H₀).le_opNorm (η : T)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (η : T)))
  have h1 : ‖ψ η‖ ≤ ‖grad (neumannHarmonicLift hS ψ)‖ * ‖grad v‖ :=
    hη_eq ▸ abs_real_inner_le_norm _ _
  have h2 := mul_le_mul_of_nonneg_left hgv (norm_nonneg (grad (neumannHarmonicLift hS ψ)))
  rw [neumannEnergyMap_apply]; linarith

/-- Two-sided norm equivalence between `‖grad (neumannHarmonicLift hS ψ)‖` and `‖ψ‖`. -/
theorem norm_grad_neumannHarmonicLift_equiv [CompleteSpace T] (hγ : Function.Surjective γ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ ψ : StrongDual ℝ rS.ker,
      c₁ * ‖ψ‖ ≤ ‖grad (neumannHarmonicLift hS ψ)‖ ∧
        ‖grad (neumannHarmonicLift hS ψ)‖ ≤ c₂ * ‖ψ‖ :=
  equiv_of_isBoundedBelow (neumannEnergyMap hS) (isBoundedBelow_neumannEnergyMap hS hγ)
end NeumannLift

section CompleteFullTrace
variable [CompleteSpace T] (h0 : IsCoercive (zeroTraceForm (gradForm grad) γ))
  (hγ : Function.Surjective γ) (rCompl : T →L[ℝ] TC)

/-- Harmonic extension `rCompl.ker →L[ℝ] E` of zero-extension traces (`H^{1/2}_{00}`). -/
def h00HarmonicLift : rCompl.ker →L[ℝ] E := (h0.harmonicLift hγ).comp rCompl.ker.subtypeL

theorem h00HarmonicLift_def :
    h00HarmonicLift h0 hγ rCompl = (h0.harmonicLift hγ).comp rCompl.ker.subtypeL := rfl

@[simp, grind =] theorem h00HarmonicLift_apply (φ : rCompl.ker) :
    h00HarmonicLift h0 hγ rCompl φ = h0.harmonicLift hγ φ := rfl

@[grind =] theorem trace_h00HarmonicLift (φ : rCompl.ker) :
    γ (h00HarmonicLift h0 hγ rCompl φ) = φ := h0.trace_harmonicLift hγ (φ : T)

theorem h00HarmonicLift_mem_ker (φ : rCompl.ker) :
    h00HarmonicLift h0 hγ rCompl φ ∈ (rCompl.comp γ).ker := by
  rw [LinearMap.mem_ker, coe_coe, comp_apply, trace_h00HarmonicLift]
  exact LinearMap.mem_ker.mp φ.2

/-- Energy embedding `rCompl.ker →L[ℝ] G` given by `grad ∘ h00HarmonicLift`. -/
def h00EnergyMap : rCompl.ker →L[ℝ] G := grad.comp (h00HarmonicLift h0 hγ rCompl)

@[simp, grind =] theorem h00EnergyMap_apply (φ : rCompl.ker) :
    h00EnergyMap h0 hγ rCompl φ = grad (h00HarmonicLift h0 hγ rCompl φ) := rfl

/-- Lower energy bound for `h00EnergyMap` from zero-trace coercivity on `(rCompl.comp γ).ker`. -/
theorem isBoundedBelow_h00EnergyMap
    (hCompl : IsCoercive (zeroTraceForm (gradForm grad) (rCompl.comp γ))) :
    ∃ c > 0, ∀ φ : rCompl.ker, c * ‖φ‖ ≤ ‖h00EnergyMap h0 hγ rCompl φ‖ := by
  rcases hCompl with ⟨c, hc, hcoer⟩
  refine ⟨Real.sqrt c / (‖γ‖ + 1), by positivity, fun φ ↦ ?_⟩
  let u := h00HarmonicLift h0 hγ rCompl φ
  have h1 := hcoer ⟨u, h00HarmonicLift_mem_ker h0 hγ rCompl φ⟩
  rw [zeroTraceForm_apply, gradForm_self] at h1
  have hφ_le : ‖φ‖ ≤ ‖γ‖ * ‖u‖ := by
    change ‖(φ : T)‖ ≤ ‖γ‖ * ‖u‖
    rw [← trace_h00HarmonicLift h0 hγ rCompl φ]; exact γ.le_opNorm u
  exact le_of_sq_le_sq
    (sq_lower_of_op_le hc (norm_nonneg γ) (norm_nonneg φ) (norm_nonneg u) hφ_le h1)
    (norm_nonneg _)

/-- Two-sided norm equivalence between `‖grad (h00HarmonicLift φ)‖` and `‖φ‖`. -/
theorem norm_grad_h00HarmonicLift_equiv
    (hCompl : IsCoercive (zeroTraceForm (gradForm grad) (rCompl.comp γ))) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ φ : rCompl.ker,
      c₁ * ‖φ‖ ≤ ‖grad (h00HarmonicLift h0 hγ rCompl φ)‖ ∧
        ‖grad (h00HarmonicLift h0 hγ rCompl φ)‖ ≤ c₂ * ‖φ‖ :=
  equiv_of_isBoundedBelow (h00EnergyMap h0 hγ rCompl)
    (isBoundedBelow_h00EnergyMap h0 hγ rCompl hCompl)
end CompleteFullTrace

section CompletePartialTraceEnergy
variable [CompleteSpace TS] (hS : IsCoercive (zeroTraceForm (gradForm grad) (rS.comp γ)))
  (hrS : Function.Surjective rS) (hγ : Function.Surjective γ) (mS : TS →L[ℝ] ℝ)

/-- Energy map `TS →L[ℝ] WithLp 2 (G × ℝ)` given by `(grad ∘ mixedHarmonicLift, mS)`. -/
def mixedEnergyMap : TS →L[ℝ] WithLp 2 (G × ℝ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ G ℝ).symm.toContinuousLinearMap.comp
    ((grad.comp (mixedHarmonicLift hS hrS hγ)).prod mS)

@[simp, grind =] theorem mixedEnergyMap_apply (φ : TS) : mixedEnergyMap hS hrS hγ mS φ =
    WithLp.toLp 2 (grad (mixedHarmonicLift hS hrS hγ φ), mS φ) := rfl

theorem mixedEnergyMap_norm (φ : TS) : ‖mixedEnergyMap hS hrS hγ mS φ‖ =
    Real.sqrt (‖grad (mixedHarmonicLift hS hrS hγ φ)‖ ^ 2 + (mS φ) ^ 2) := by
  rw [mixedEnergyMap_apply, ← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

theorem mixedEnergyMap_inner (φ₁ φ₂ : TS) :
    ⟪mixedEnergyMap hS hrS hγ mS φ₁, mixedEnergyMap hS hrS hγ mS φ₂⟫_ℝ =
      ⟪grad (mixedHarmonicLift hS hrS hγ φ₁),
        grad (mixedHarmonicLift hS hrS hγ φ₂)⟫_ℝ + mS φ₁ * mS φ₂ := by
  simp [mixedEnergyMap_apply, WithLp.prod_inner_apply, mul_comm]

/-- Lower energy bound for `mixedEnergyMap` from mean-augmented coercivity on `E`. -/
theorem isBoundedBelow_mixedEnergyMap (hm : IsCoercive (meanAugmentedGradForm grad γ rS mS)) :
    ∃ c > 0, ∀ φ : TS, c * ‖φ‖ ≤ ‖mixedEnergyMap hS hrS hγ mS φ‖ := by
  rcases hm with ⟨c, hc, hcoer⟩
  refine ⟨Real.sqrt c / (‖rS.comp γ‖ + 1), by positivity, fun φ ↦ ?_⟩
  let u := mixedHarmonicLift hS hrS hγ φ; have htr := trace_mixedHarmonicLift hS hrS hγ φ
  have h1 := hcoer u
  rw [meanAugmentedGradForm_apply, real_inner_self_eq_norm_sq, htr, ← sq] at h1
  have hφ_le : ‖φ‖ ≤ ‖rS.comp γ‖ * ‖u‖ := by
    rw [← htr]; exact (rS.comp γ).le_opNorm u
  have hsq := sq_lower_of_op_le hc (norm_nonneg (rS.comp γ)) (norm_nonneg φ) (norm_nonneg u)
    hφ_le h1
  dsimp only [u] at hsq; rw [mixedEnergyMap_norm]
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _); rwa [Real.sq_sqrt (by positivity)]

/-- Two-sided equivalence between the mean-augmented energy norm of `mixedHarmonicLift` and
`‖φ‖`. -/
theorem norm_mixedHarmonicLift_equiv (hm : IsCoercive (meanAugmentedGradForm grad γ rS mS)) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ φ : TS,
      c₁ * ‖φ‖ ≤
          Real.sqrt (‖grad (mixedHarmonicLift hS hrS hγ φ)‖ ^ 2 + (mS φ) ^ 2) ∧
        Real.sqrt (‖grad (mixedHarmonicLift hS hrS hγ φ)‖ ^ 2 + (mS φ) ^ 2) ≤
          c₂ * ‖φ‖ := by
  simpa only [mixedEnergyMap_norm] using equiv_of_isBoundedBelow (mixedEnergyMap hS hrS hγ mS)
    (isBoundedBelow_mixedEnergyMap hS hrS hγ mS hm)
end CompletePartialTraceEnergy
end EnergyEquivalences

/-! ### Concrete nontrivial planar witness on `WithLp 2 (ℝ × ℝ)` -/

section PlanarWitness
/-- Two-node difference gradient `(x₁, x₂) ↦ x₁ - x₂` on `WithLp 2 (ℝ × ℝ)`. -/
def planeDiffGrad : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  WithLp.fstL 2 ℝ ℝ ℝ - WithLp.sndL 2 ℝ ℝ ℝ

theorem planeDiffGrad_def :
    planeDiffGrad = WithLp.fstL 2 ℝ ℝ ℝ - WithLp.sndL 2 ℝ ℝ ℝ := rfl

@[simp, grind =] theorem planeDiffGrad_apply (u : WithLp 2 (ℝ × ℝ)) :
    planeDiffGrad u = u.fst - u.snd := rfl

/-- Second-coordinate trace map `(x₁, x₂) ↦ x₂` on `WithLp 2 (ℝ × ℝ)`. -/
def planeSndTrace : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ

theorem planeSndTrace_def : planeSndTrace = WithLp.sndL 2 ℝ ℝ ℝ := rfl

@[simp, grind =] theorem planeSndTrace_apply (u : WithLp 2 (ℝ × ℝ)) :
    planeSndTrace u = u.snd := rfl

/-- Surjectivity of `planeSndTrace`. -/
theorem planeSndTrace_surjective : Function.Surjective planeSndTrace := fun r ↦
  ⟨WithLp.toLp 2 (0, r), rfl⟩

/-- Non-coercivity of `gradForm planeDiffGrad` on the full space `WithLp 2 (ℝ × ℝ)`. -/
theorem not_isCoercive_gradForm_planeDiffGrad : ¬ IsCoercive (gradForm planeDiffGrad) := by
  rintro ⟨c, hc, hle⟩; let w : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 1)
  have hnorm : ‖w‖ ^ 2 = 2 := by rw [WithLp.prod_norm_sq_eq_of_L2]; simp [w]; norm_num
  have hc2 : c * 2 ≤ 0 :=
    (show c * 2 = c * ‖w‖ * ‖w‖ by nlinarith [hnorm]) ▸ (hle w).trans (by simp [w])
  linarith

/-- Coercivity of `zeroTraceForm (gradForm planeDiffGrad)` on the kernel of `planeFstTrace`. -/
theorem isCoercive_zeroTraceForm_gradForm_planeFst :
    IsCoercive (zeroTraceForm (gradForm planeDiffGrad)
      (planeFstTrace.comp (ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))))) := by
  refine ⟨1, one_pos, fun u₀ ↦ ?_⟩
  have hu0 : (u₀ : WithLp 2 (ℝ × ℝ)).fst = 0 := u₀.2
  have hnorm : ‖u₀‖ ^ 2 = (u₀ : WithLp 2 (ℝ × ℝ)).snd ^ 2 := by
    change ‖(u₀ : WithLp 2 (ℝ × ℝ))‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [hu0]
  rw [show 1 * ‖u₀‖ * ‖u₀‖ = (u₀ : WithLp 2 (ℝ × ℝ)).snd ^ 2 by nlinarith [hnorm],
    zeroTraceForm_apply, gradForm_apply]
  simp [hu0, sq]

/-- Coercivity of `zeroTraceForm (gradForm planeDiffGrad)` on the kernel of `planeSndTrace`. -/
theorem isCoercive_zeroTraceForm_gradForm_planeSnd :
    IsCoercive (zeroTraceForm (gradForm planeDiffGrad)
      (planeSndTrace.comp (ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))))) := by
  refine ⟨1, one_pos, fun u₀ ↦ ?_⟩
  have hu0 : (u₀ : WithLp 2 (ℝ × ℝ)).snd = 0 := u₀.2
  have hnorm : ‖u₀‖ ^ 2 = (u₀ : WithLp 2 (ℝ × ℝ)).fst ^ 2 := by
    change ‖(u₀ : WithLp 2 (ℝ × ℝ))‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [hu0]
  rw [show 1 * ‖u₀‖ * ‖u₀‖ = (u₀ : WithLp 2 (ℝ × ℝ)).fst ^ 2 by nlinarith [hnorm],
    zeroTraceForm_apply, gradForm_apply]
  simp [hu0, sq]

/-- Global coercivity of `meanAugmentedGradForm` for `planeDiffGrad` with first-node mean. -/
theorem isCoercive_meanAugmentedGradForm_planeDiffGrad :
    IsCoercive (meanAugmentedGradForm planeDiffGrad
      (ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))) planeFstTrace
      (ContinuousLinearMap.id ℝ ℝ)) := by
  refine ⟨1 / 3, by norm_num, fun u ↦ ?_⟩
  have hnorm : ‖u‖ ^ 2 = u.fst ^ 2 + u.snd ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  calc 1 / 3 * ‖u‖ * ‖u‖ = 1 / 3 * (u.fst ^ 2 + u.snd ^ 2) := by rw [← hnorm]; ring
    _ ≤ (u.fst - u.snd) ^ 2 + u.fst ^ 2 := by
      nlinarith [sq_nonneg u.fst, sq_nonneg (3 * u.fst - 2 * u.snd)]
    _ = meanAugmentedGradForm planeDiffGrad (ContinuousLinearMap.id ℝ _)
        planeFstTrace (ContinuousLinearMap.id ℝ ℝ) u u := by simp; ring

/-- Concrete nontrivial mixed BVP, weak normal derivative, and Hilbert energy-space witness on
`WithLp 2 (ℝ × ℝ)`. -/
theorem exists_nontrivial_mixedWeakSolution_planeL2 :
    let γ := ContinuousLinearMap.id ℝ (WithLp 2 (ℝ × ℝ))
    let hS := isCoercive_zeroTraceForm_gradForm_planeFst
    let hB := isCoercive_zeroTraceForm_gradForm_planeSnd
    let h0 := isCoercive_zeroTraceForm_of_comp hS
    let f : StrongDual ℝ (WithLp 2 (ℝ × ℝ)) := planeSndTrace
    let ψ : StrongDual ℝ planeFstTrace.ker :=
      (3 : ℝ) • (planeSndTrace.comp planeFstTrace.ker.subtypeL)
    let u : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (2, 6)
    u ≠ 0 ∧ IsMixedWeakSolution planeDiffGrad γ planeFstTrace f 2 ψ u ∧
      ¬ IsMixedWeakSolution planeDiffGrad γ planeFstTrace f 2 ψ 0 ∧
      u = mixedWeakSolver hS planeFstTrace_surjective Function.surjective_id f 2 ψ ∧
      HasWeakLaplacian planeDiffGrad γ u f ∧
      weakNormalDerivOn planeFstTrace h0 Function.surjective_id u f = ψ ∧
      (∀ η : WithLp 2 (ℝ × ℝ),
        weakNormalDeriv h0 Function.surjective_id u f η = -4 * η.fst + 3 * η.snd) ∧
      Nontrivial (InducedHilbertSpace (neumannEnergyMap hB)
        (isBoundedBelow_neumannEnergyMap hB Function.surjective_id)) ∧
      Nontrivial (InducedHilbertSpace (h00EnergyMap h0 Function.surjective_id planeSndTrace)
        (isBoundedBelow_h00EnergyMap h0 Function.surjective_id planeSndTrace hB)) ∧
      Nontrivial (InducedHilbertSpace
        (mixedEnergyMap hS planeFstTrace_surjective Function.surjective_id
          (ContinuousLinearMap.id ℝ ℝ))
        (isBoundedBelow_mixedEnergyMap hS planeFstTrace_surjective Function.surjective_id
          (ContinuousLinearMap.id ℝ ℝ) isCoercive_meanAugmentedGradForm_planeDiffGrad)) := by
  intro γ hS hB h0 f ψ u
  have hu_sol : IsMixedWeakSolution planeDiffGrad γ planeFstTrace f 2 ψ u :=
    ⟨rfl, fun v hv ↦ by have hv1 : v.fst = 0 := hv; simp [u, f, ψ, γ, hv1]; ring⟩
  have hu_lap := hu_sol.hasWeakLaplacian
  refine ⟨fun h ↦ by have h1 := congrArg (WithLp.fstL 2 ℝ ℝ ℝ) h; norm_num [u] at h1,
    hu_sol, fun ⟨h, _⟩ ↦ by change (0 : ℝ) = 2 at h; norm_num at h,
    eq_mixedWeakSolver_of_isMixedWeakSolution hS planeFstTrace_surjective
      Function.surjective_id hu_sol, hu_lap,
    ((isMixedWeakSolution_iff_hasWeakLaplacian_and_weakNormalDerivOn h0 Function.surjective_id
      planeFstTrace f 2 ψ u).mp hu_sol).2.2,
    fun η ↦ by
      have htr := weakNormalDeriv_apply_trace h0 Function.surjective_id hu_lap η
      change weakNormalDeriv h0 Function.surjective_id u f η =
        ⟪planeDiffGrad u, planeDiffGrad η⟫_ℝ - f η at htr; rw [htr]; simp [u, f]; ring,
    ⟨⟨⟨planeFstTrace.comp planeSndTrace.ker.subtypeL⟩, 0, fun h ↦ by
      have h1 := DFunLike.congr_fun (congrArg InducedHilbertSpace.val h)
        ⟨WithLp.toLp 2 (1, 0), rfl⟩; norm_num at h1⟩⟩,
    ⟨⟨⟨⟨WithLp.toLp 2 (1, 0), rfl⟩⟩, 0, fun h ↦ by
      have h1 := congrArg (fun z : planeSndTrace.ker ↦ (z : WithLp 2 (ℝ × ℝ)).fst)
        (congrArg InducedHilbertSpace.val h); norm_num at h1⟩⟩,
    ⟨⟨⟨1⟩, 0, fun h ↦ by
      have hv := congrArg InducedHilbertSpace.val h; norm_num at hv⟩⟩⟩
end PlanarWitness

end ContinuousLinearMap
