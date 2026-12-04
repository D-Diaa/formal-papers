module

public import PaperLib.Analysis.PDE.EulerAlignment.TorusConv

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Euler-Alignment Operators, Effective Fluxes, and Solution Predicates

Alignment forces, periodic and whole-line effective fluxes, the whole-line bounded-velocity
strict-subcriticality obstruction, classical `C¹` and smooth `C^∞` periodic and whole-line
Euler-alignment solution predicates, and the uniform smooth Beale–Kato–Majda continuation bound
under standard Lean axioms.

## Main declarations

* `PDE.EulerAlignment.torusAlignForce`, `PDE.EulerAlignment.torusAlignForce_def`,
  `PDE.EulerAlignment.torusAlignForce_apply`, `PDE.EulerAlignment.periodic_torusAlignForce`
* `PDE.EulerAlignment.torusEffectiveFlux`, `PDE.EulerAlignment.torusEffectiveFlux_def`,
  `PDE.EulerAlignment.torusEffectiveFlux_apply`, `PDE.EulerAlignment.periodic_torusEffectiveFlux`
* `PDE.EulerAlignment.lineEffectiveFlux`, `PDE.EulerAlignment.lineEffectiveFlux_def`,
  `PDE.EulerAlignment.lineEffectiveFlux_apply`,
  `PDE.EulerAlignment.inf_lineEffectiveFlux_nonpos_of_bdd`
* `PDE.EulerAlignment.IsClassicalPeriodicAlignmentSolOn`,
  `PDE.EulerAlignment.IsSmoothPeriodicAlignmentSolOn`,
  `PDE.EulerAlignment.IsSmoothPeriodicAlignmentSolOn.isClassicalPeriodicAlignmentSolOn`,
  `PDE.EulerAlignment.IsSmoothPeriodicAlignmentSolOn.mono_time`,
  `PDE.EulerAlignment.IsGlobalSmoothPeriodicAlignmentSol`,
  `PDE.EulerAlignment.IsGlobalSmoothPeriodicAlignmentSol.restrict_Icc`
* `PDE.EulerAlignment.IsClassicalPeriodicEffectiveSolOn`,
  `PDE.EulerAlignment.IsSmoothPeriodicEffectiveSolOn`,
  `PDE.EulerAlignment.IsSmoothPeriodicEffectiveSolOn.isClassicalPeriodicEffectiveSolOn`,
  `PDE.EulerAlignment.IsGlobalSmoothPeriodicEffectiveSol`,
  `PDE.EulerAlignment.IsGlobalSmoothPeriodicEffectiveSol.restrict_Icc`,
  `PDE.EulerAlignment.IsGlobalSmoothPeriodicEffectiveSol.isClassicalPeriodicEffectiveSolOn`,
  `PDE.EulerAlignment.IsClassicalLineEffectiveSolOn`,
  `PDE.EulerAlignment.HasUniformSmoothAlignmentBKMBound`
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PDE.EulerAlignment

section AlignmentOperators

/-- Periodic Cucker–Smale alignment force
`torusAlignForce ψ ρ u x = (ψ * (ρ u))(x) - u(x) (ψ * ρ)(x)`. -/
noncomputable def torusAlignForce (ψ : UnitAddCircle → ℝ) (ρ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  torusConv ψ (fun y ↦ ρ y * u y) x - u x * torusConv ψ ρ x

theorem torusAlignForce_def (ψ : UnitAddCircle → ℝ) (ρ u : ℝ → ℝ) :
    torusAlignForce ψ ρ u =
      fun x ↦ torusConv ψ (fun y ↦ ρ y * u y) x - u x * torusConv ψ ρ x := by rfl

@[simp, grind =]
theorem torusAlignForce_apply (ψ : UnitAddCircle → ℝ) (ρ u : ℝ → ℝ) (x : ℝ) :
    torusAlignForce ψ ρ u x = torusConv ψ (fun y ↦ ρ y * u y) x - u x * torusConv ψ ρ x := by rfl

/-- Periodicity of `torusAlignForce ψ ρ u` when `ρ` and `u` are `1`-periodic. -/
theorem periodic_torusAlignForce (ψ : UnitAddCircle → ℝ) {ρ u : ℝ → ℝ}
    (hρ : Periodic ρ 1) (hu : Periodic u 1) : Periodic (torusAlignForce ψ ρ u) 1 := by
  intro x
  have hρu : Periodic (fun y ↦ ρ y * u y) 1 := fun y ↦ by dsimp only; rw [hρ y, hu y]
  simp only [torusAlignForce_apply, periodic_torusConv ψ hρu x, hu x,
    periodic_torusConv ψ hρ x]

/-- Periodic effective flux `G = u_x + ψ * ρ` on the unit torus. -/
noncomputable def torusEffectiveFlux (ψ : UnitAddCircle → ℝ) (ρ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x + torusConv ψ ρ x

theorem torusEffectiveFlux_def (ψ : UnitAddCircle → ℝ) (ρ u : ℝ → ℝ) :
    torusEffectiveFlux ψ ρ u = fun x ↦ deriv u x + torusConv ψ ρ x := by rfl

@[simp, grind =]
theorem torusEffectiveFlux_apply (ψ : UnitAddCircle → ℝ) (ρ u : ℝ → ℝ) (x : ℝ) :
    torusEffectiveFlux ψ ρ u x = deriv u x + torusConv ψ ρ x := by rfl

/-- Periodicity of `torusEffectiveFlux ψ ρ u` when `ρ` and `u` are `1`-periodic. -/
theorem periodic_torusEffectiveFlux (ψ : UnitAddCircle → ℝ) {ρ u : ℝ → ℝ}
    (hρ : Periodic ρ 1) (hu : Periodic u 1) : Periodic (torusEffectiveFlux ψ ρ u) 1 := by
  intro x
  simp only [torusEffectiveFlux_apply, periodic_deriv_of_periodic hu x, periodic_torusConv ψ hρ x]

/-- Whole-line effective flux `G = u_x + ψ * ρ` on `ℝ` with respect to Lebesgue measure. -/
noncomputable def lineEffectiveFlux (ψ ρ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv u x + MeasureTheory.scalarConv (volume : Measure ℝ) ψ ρ x

theorem lineEffectiveFlux_def (ψ ρ u : ℝ → ℝ) :
    lineEffectiveFlux ψ ρ u =
      fun x ↦ deriv u x + MeasureTheory.scalarConv (volume : Measure ℝ) ψ ρ x := by rfl

@[simp, grind =]
theorem lineEffectiveFlux_apply (ψ ρ u : ℝ → ℝ) (x : ℝ) :
    lineEffectiveFlux ψ ρ u x =
      deriv u x + MeasureTheory.scalarConv (volume : Measure ℝ) ψ ρ x := by rfl

/-- Whole-line bounded-velocity obstruction: for nonnegative integrable `ψ, ρ₀ ∈ L¹(ℝ)` and a
bounded `C¹` initial velocity `u₀ : ℝ → ℝ`, `lineEffectiveFlux ψ ρ₀ u₀` cannot be bounded below on
all of `ℝ` by any strictly positive constant `δ > 0`. -/
theorem inf_lineEffectiveFlux_nonpos_of_bdd {ψ ρ₀ u₀ : ℝ → ℝ}
    (hψ_int : Integrable ψ (volume : Measure ℝ)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ_int : Integrable ρ₀ (volume : Measure ℝ)) (hρ_nn : 0 ≤ᵐ[volume] ρ₀)
    (hu₀ : ContDiff ℝ 1 u₀) (hu₀_bdd : ∃ U, ∀ x, |u₀ x| ≤ U) :
    ¬ ∃ δ > 0, ∀ x : ℝ, δ ≤ lineEffectiveFlux ψ ρ₀ u₀ x := by
  rintro ⟨δ, hδ_pos, hδ_le⟩
  obtain ⟨U, hU⟩ := hu₀_bdd
  have hU_nn : 0 ≤ U := (abs_nonneg (u₀ 0)).trans (hU 0)
  let g : ℝ → ℝ := MeasureTheory.scalarConv (volume : Measure ℝ) ψ ρ₀
  have hg_int : Integrable g (volume : Measure ℝ) := by
    dsimp only [g]; rw [MeasureTheory.scalarConv_eq_convolution]
    exact hψ_int.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hρ_int
  have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ MeasureTheory.scalarConv_nonneg hψ_nn hρ_nn x
  let C : ℝ := (∫ x, ψ x) * (∫ x, ρ₀ x)
  have hC_nn : 0 ≤ C := mul_nonneg (integral_nonneg_of_ae hψ_nn) (integral_nonneg_of_ae hρ_nn)
  let R : ℝ := (2 * U + C + 1) / (2 * δ)
  have hR_pos : 0 < R := div_pos (by linarith) (by positivity)
  have hnegR_le : -R ≤ R := by linarith
  have hdu_int : IntervalIntegrable (deriv u₀) volume (-R) R :=
    hu₀.continuous_deriv_one.intervalIntegrable (-R) R
  have hg_iint : IntervalIntegrable g volume (-R) R := hg_int.intervalIntegrable
  have hftc : ∫ x in (-R)..R, deriv u₀ x = u₀ R - u₀ (-R) :=
    intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ (hu₀.differentiable one_ne_zero) x) hdu_int
  have hu_diff_le : u₀ R - u₀ (-R) ≤ 2 * U := by
    linarith [(le_abs_self _).trans (hU R), neg_le.mp ((neg_le_abs _).trans (hU (-R)))]
  have hg_bound : ∫ x in (-R)..R, g x ≤ C := by
    rw [intervalIntegral.integral_of_le hnegR_le]
    exact (setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nn)).trans_eq
      (MeasureTheory.integral_scalarConv hψ_int hρ_int)
  have hlower : 2 * R * δ ≤ ∫ x in (-R)..R, lineEffectiveFlux ψ ρ₀ u₀ x := by
    have hconst : ∫ _x in (-R)..R, δ = 2 * R * δ := by
      simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hnegR_le intervalIntegrable_const
      (hdu_int.add hg_iint) fun x _ ↦ (lineEffectiveFlux_apply ψ ρ₀ u₀ x) ▸ hδ_le x
  have hupper : ∫ x in (-R)..R, lineEffectiveFlux ψ ρ₀ u₀ x ≤ 2 * U + C := by
    simp_rw [lineEffectiveFlux_apply]
    rw [intervalIntegral.integral_add hdu_int hg_iint, hftc]; linarith
  have hR_val : 2 * R * δ = 2 * U + C + 1 := by dsimp [R]; field_simp [hδ_pos.ne']
  linarith

end AlignmentOperators

section SolutionPredicates

/-- Classical `C¹` `1`-periodic solution `(ρ, u)` of the 1D Euler-alignment system on `[0, T] × ℝ`
with initial data `(ρ₀, u₀)`. -/
def IsClassicalPeriodicAlignmentSolOn (ψ : UnitAddCircle → ℝ) (ρ₀ u₀ : ℝ → ℝ) (T : ℝ)
    (ρ u : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) ∧ ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
    (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x) (Icc 0 T) t ∧
      HasDerivWithinAt (fun τ ↦ u (τ, x)) (-u (t, x) * deriv (fun y ↦ u (t, y)) x +
        torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) (Icc 0 T) t)

theorem isClassicalPeriodicAlignmentSolOn_def (ψ : UnitAddCircle → ℝ) (ρ₀ u₀ : ℝ → ℝ) (T : ℝ)
    (ρ u : ℝ × ℝ → ℝ) :
    IsClassicalPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u =
      (0 < T ∧ ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) ∧ ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x)
            (Icc 0 T) t ∧
          HasDerivWithinAt (fun τ ↦ u (τ, x)) (-u (t, x) * deriv (fun y ↦ u (t, y)) x +
            torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) (Icc 0 T) t)) := by rfl

@[simp, grind =]
theorem isClassicalPeriodicAlignmentSolOn_iff {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ} {T : ℝ}
    {ρ u : ℝ × ℝ → ℝ} :
    IsClassicalPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u ↔
      0 < T ∧ ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) ∧ ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x)
            (Icc 0 T) t ∧
          HasDerivWithinAt (fun τ ↦ u (τ, x)) (-u (t, x) * deriv (fun y ↦ u (t, y)) x +
            torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) (Icc 0 T) t) := Iff.rfl

/-- Smooth `C^∞` `1`-periodic solution `(ρ, u)` of the 1D Euler-alignment system on `[0, T] × ℝ`
with initial data `(ρ₀, u₀)`. -/
def IsSmoothPeriodicAlignmentSolOn (ψ : UnitAddCircle → ℝ) (ρ₀ u₀ : ℝ → ℝ) (T : ℝ)
    (ρ u : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
    (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
    (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ,
      deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
      deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
        torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x)

theorem isSmoothPeriodicAlignmentSolOn_def (ψ : UnitAddCircle → ℝ) (ρ₀ u₀ : ℝ → ℝ) (T : ℝ)
    (ρ u : ℝ × ℝ → ℝ) :
    IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u =
      (0 < T ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
            torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x)) := by rfl

@[simp, grind =]
theorem isSmoothPeriodicAlignmentSolOn_iff {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ} {T : ℝ}
    {ρ u : ℝ × ℝ → ℝ} :
    IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u ↔
      0 < T ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
            torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) := Iff.rfl

/-- Every smooth periodic alignment solution on `[0, T]` is in particular a classical `C¹` periodic
alignment solution on `[0, T]`. -/
theorem IsSmoothPeriodicAlignmentSolOn.isClassicalPeriodicAlignmentSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ} {T : ℝ} {ρ u : ℝ × ℝ → ℝ}
    (h : IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u) :
    IsClassicalPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u := by
  rcases h with ⟨hT, hρ_smooth, hu_smooth, hper, hinit, hpde⟩
  refine ⟨hT, (hρ_smooth.of_le (by simp)).contDiffOn, (hu_smooth.of_le (by simp)).contDiffOn,
    fun t _ ↦ hper t, hinit, fun t ht x ↦ ?_⟩
  obtain ⟨hmass, hmom⟩ := hpde t ht x
  have hρ_diff : DifferentiableAt ℝ (fun τ ↦ ρ (τ, x)) t :=
    ((hρ_smooth.differentiable (by simp)) (t, x)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hu_diff : DifferentiableAt ℝ (fun τ ↦ u (τ, x)) t :=
    ((hu_smooth.differentiable (by simp)) (t, x)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hmass' : deriv (fun τ ↦ ρ (τ, x)) t = -deriv (fun y ↦ ρ (t, y) * u (t, y)) x := by linarith
  have hmom' : deriv (fun τ ↦ u (τ, x)) t = -u (t, x) * deriv (fun y ↦ u (t, y)) x +
      torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x := by linarith
  exact ⟨hmass' ▸ hρ_diff.hasDerivAt.hasDerivWithinAt,
    hmom' ▸ hu_diff.hasDerivAt.hasDerivWithinAt⟩

/-- Time-interval restriction of a smooth periodic Euler-alignment solution from `[0, T₂]` to
`[0, T₁]` for `0 < T₁ ≤ T₂`. -/
theorem IsSmoothPeriodicAlignmentSolOn.mono_time
    {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ} {T₁ T₂ : ℝ} {ρ u : ℝ × ℝ → ℝ}
    (h : IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T₂ ρ u) (hT₁ : 0 < T₁) (hT₁₂ : T₁ ≤ T₂) :
    IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T₁ ρ u := by
  rcases h with ⟨_, hρ, hu, hper, hinit, hpde⟩
  exact ⟨hT₁, hρ, hu, hper, hinit, fun t ht ↦ hpde t (Icc_subset_Icc_right hT₁₂ ht)⟩

/-- Global-in-time `C^∞` `1`-periodic solution `(ρ, u)` of the 1D Euler-alignment system on
`[0, +∞) × ℝ` with initial data `(ρ₀, u₀)`. -/
def IsGlobalSmoothPeriodicAlignmentSol (ψ : UnitAddCircle → ℝ) (ρ₀ u₀ : ℝ → ℝ)
    (ρ u : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
    (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
    (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
      deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
      deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
        torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x)

theorem isGlobalSmoothPeriodicAlignmentSol_def (ψ : UnitAddCircle → ℝ) (ρ₀ u₀ : ℝ → ℝ)
    (ρ u : ℝ × ℝ → ℝ) :
    IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u =
      (ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
            torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x)) := by rfl

@[simp, grind =]
theorem isGlobalSmoothPeriodicAlignmentSol_iff {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ}
    {ρ u : ℝ × ℝ → ℝ} :
    IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u ↔
      ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ u (0, x) = u₀ x) ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ u (τ, x)) t + u (t, x) * deriv (fun y ↦ u (t, y)) x =
            torusAlignForce ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x) := Iff.rfl

/-- Restriction of a global smooth periodic Euler-alignment solution on `[0, +∞)` to `[0, T]` for
any `T > 0`. -/
theorem IsGlobalSmoothPeriodicAlignmentSol.restrict_Icc
    {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ} {ρ u : ℝ × ℝ → ℝ}
    (h : IsGlobalSmoothPeriodicAlignmentSol ψ ρ₀ u₀ ρ u) {T : ℝ} (hT : 0 < T) :
    IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T ρ u := by
  rcases h with ⟨hρ, hu, hper, hinit, hpde⟩
  exact ⟨hT, hρ, hu, hper, hinit, fun t ht ↦ hpde t ht.1⟩

/-- Classical `C¹` `1`-periodic solution `(ρ, u, G)` of the effective-flux Euler-alignment system
`ρ_t + (ρ u)_x = 0`, `G_t + (u G)_x = 0`, `u_x = G - ψ * ρ` on `[0, T] × ℝ`. -/
def IsClassicalPeriodicEffectiveSolOn (ψ : UnitAddCircle → ℝ) (ρ₀ G₀ : ℝ → ℝ) (T : ℝ)
    (ρ u G : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) ∧ ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 ∧
      Periodic (fun x ↦ G (t, x)) 1) ∧
    (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x) (Icc 0 T) t ∧
      HasDerivWithinAt (fun τ ↦ G (τ, x)) (-deriv (fun y ↦ u (t, y) * G (t, y)) x) (Icc 0 T) t ∧
      deriv (fun y ↦ u (t, y)) x = G (t, x) - torusConv ψ (fun y ↦ ρ (t, y)) x)

theorem isClassicalPeriodicEffectiveSolOn_def (ψ : UnitAddCircle → ℝ) (ρ₀ G₀ : ℝ → ℝ) (T : ℝ)
    (ρ u G : ℝ × ℝ → ℝ) :
    IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G =
      (0 < T ∧ ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) ∧ ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) ∧
        ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 ∧
          Periodic (fun x ↦ G (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x)
            (Icc 0 T) t ∧
          HasDerivWithinAt (fun τ ↦ G (τ, x)) (-deriv (fun y ↦ u (t, y) * G (t, y)) x)
            (Icc 0 T) t ∧
          deriv (fun y ↦ u (t, y)) x = G (t, x) - torusConv ψ (fun y ↦ ρ (t, y)) x)) := by rfl

@[simp, grind =]
theorem isClassicalPeriodicEffectiveSolOn_iff {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} :
    IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G ↔
      0 < T ∧ ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) ∧ ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) ∧
        ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ) ∧
        (∀ t ∈ Icc 0 T, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 ∧
          Periodic (fun x ↦ G (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x)
            (Icc 0 T) t ∧
          HasDerivWithinAt (fun τ ↦ G (τ, x)) (-deriv (fun y ↦ u (t, y) * G (t, y)) x)
            (Icc 0 T) t ∧
          deriv (fun y ↦ u (t, y)) x = G (t, x) - torusConv ψ (fun y ↦ ρ (t, y)) x) := Iff.rfl

/-- Smooth `C^∞` `1`-periodic solution `(ρ, u, G)` of the effective-flux Euler-alignment system on
`[0, T] × ℝ` with initial data `(ρ₀, G₀)`. -/
def IsSmoothPeriodicEffectiveSolOn (ψ : UnitAddCircle → ℝ) (ρ₀ G₀ : ℝ → ℝ) (T : ℝ)
    (ρ u G : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ G ∧
    (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 ∧
      Periodic (fun x ↦ G (t, x)) 1) ∧
    (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ,
      deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
      deriv (fun τ ↦ G (τ, x)) t + deriv (fun y ↦ u (t, y) * G (t, y)) x = 0 ∧
      deriv (fun y ↦ u (t, y)) x = G (t, x) - torusConv ψ (fun y ↦ ρ (t, y)) x)

theorem isSmoothPeriodicEffectiveSolOn_def (ψ : UnitAddCircle → ℝ) (ρ₀ G₀ : ℝ → ℝ) (T : ℝ)
    (ρ u G : ℝ × ℝ → ℝ) :
    IsSmoothPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G =
      (0 < T ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ G ∧
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 ∧
          Periodic (fun x ↦ G (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ G (τ, x)) t + deriv (fun y ↦ u (t, y) * G (t, y)) x = 0 ∧
          deriv (fun y ↦ u (t, y)) x = G (t, x) - torusConv ψ (fun y ↦ ρ (t, y)) x)) := by rfl

@[simp, grind =]
theorem isSmoothPeriodicEffectiveSolOn_iff {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ}
    {ρ u G : ℝ × ℝ → ℝ} :
    IsSmoothPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G ↔
      0 < T ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ G ∧
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 ∧
          Periodic (fun x ↦ G (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ G (τ, x)) t + deriv (fun y ↦ u (t, y) * G (t, y)) x = 0 ∧
          deriv (fun y ↦ u (t, y)) x = G (t, x) - torusConv ψ (fun y ↦ ρ (t, y)) x) := Iff.rfl

/-- Every smooth periodic effective-flux solution on `[0, T]` is a classical `C¹` periodic
effective-flux solution on `[0, T]`. -/
theorem IsSmoothPeriodicEffectiveSolOn.isClassicalPeriodicEffectiveSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (h : IsSmoothPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G) :
    IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G := by
  rcases h with ⟨hT, hρ, hu, hG, hper, hinit, hpde⟩
  refine ⟨hT, (hρ.of_le (by simp)).contDiffOn, (hu.of_le (by simp)).contDiffOn,
    (hG.of_le (by simp)).contDiffOn, fun t _ ↦ hper t, hinit, fun t ht x ↦ ?_⟩
  obtain ⟨hmass, hflux, hux⟩ := hpde t ht x
  have hρ_diff : DifferentiableAt ℝ (fun τ ↦ ρ (τ, x)) t :=
    ((hρ.differentiable (by simp)) (t, x)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hG_diff : DifferentiableAt ℝ (fun τ ↦ G (τ, x)) t :=
    ((hG.differentiable (by simp)) (t, x)).comp t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hmass' : deriv (fun τ ↦ ρ (τ, x)) t = -deriv (fun y ↦ ρ (t, y) * u (t, y)) x := by linarith
  have hflux' : deriv (fun τ ↦ G (τ, x)) t = -deriv (fun y ↦ u (t, y) * G (t, y)) x := by linarith
  exact ⟨hmass' ▸ hρ_diff.hasDerivAt.hasDerivWithinAt,
    hflux' ▸ hG_diff.hasDerivAt.hasDerivWithinAt, hux⟩

/-- Global-in-time `C^∞` `1`-periodic solution `(ρ, u, G)` of the effective-flux Euler-alignment
system on `[0, +∞) × ℝ` with initial data `(ρ₀, G₀)`. -/
def IsGlobalSmoothPeriodicEffectiveSol (ψ : UnitAddCircle → ℝ) (ρ₀ G₀ : ℝ → ℝ)
    (ρ u G : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ G ∧
    (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 ∧
      Periodic (fun x ↦ G (t, x)) 1) ∧
    (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
    (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
      deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
      deriv (fun τ ↦ G (τ, x)) t + deriv (fun y ↦ u (t, y) * G (t, y)) x = 0 ∧
      deriv (fun y ↦ u (t, y)) x = G (t, x) - torusConv ψ (fun y ↦ ρ (t, y)) x)

theorem isGlobalSmoothPeriodicEffectiveSol_def (ψ : UnitAddCircle → ℝ) (ρ₀ G₀ : ℝ → ℝ)
    (ρ u G : ℝ × ℝ → ℝ) :
    IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u G =
      (ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ G ∧
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 ∧
          Periodic (fun x ↦ G (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ G (τ, x)) t + deriv (fun y ↦ u (t, y) * G (t, y)) x = 0 ∧
          deriv (fun y ↦ u (t, y)) x = G (t, x) - torusConv ψ (fun y ↦ ρ (t, y)) x)) := by rfl

@[simp, grind =]
theorem isGlobalSmoothPeriodicEffectiveSol_iff {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ}
    {ρ u G : ℝ × ℝ → ℝ} :
    IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u G ↔
      ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ G ∧
        (∀ t : ℝ, Periodic (fun x ↦ ρ (t, x)) 1 ∧ Periodic (fun x ↦ u (t, x)) 1 ∧
          Periodic (fun x ↦ G (t, x)) 1) ∧
        (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
        (∀ t ∈ Ici (0 : ℝ), ∀ x : ℝ,
          deriv (fun τ ↦ ρ (τ, x)) t + deriv (fun y ↦ ρ (t, y) * u (t, y)) x = 0 ∧
          deriv (fun τ ↦ G (τ, x)) t + deriv (fun y ↦ u (t, y) * G (t, y)) x = 0 ∧
          deriv (fun y ↦ u (t, y)) x = G (t, x) - torusConv ψ (fun y ↦ ρ (t, y)) x) := Iff.rfl

/-- Restriction of a global smooth periodic effective-flux solution on `[0, +∞)` to `[0, T]` for
any `T > 0`. -/
theorem IsGlobalSmoothPeriodicEffectiveSol.restrict_Icc
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (h : IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u G) {T : ℝ} (hT : 0 < T) :
    IsSmoothPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G := by
  rcases h with ⟨hρ, hu, hG, hper, hinit, hpde⟩
  exact ⟨hT, hρ, hu, hG, hper, hinit, fun t ht ↦ hpde t ht.1⟩

/-- Restriction of a global smooth periodic effective-flux solution on `[0, +∞)` to a classical
`C¹` effective-flux solution on `[0, T]` for any `T > 0`. -/
theorem IsGlobalSmoothPeriodicEffectiveSol.isClassicalPeriodicEffectiveSolOn
    {ψ : UnitAddCircle → ℝ} {ρ₀ G₀ : ℝ → ℝ} {ρ u G : ℝ × ℝ → ℝ}
    (h : IsGlobalSmoothPeriodicEffectiveSol ψ ρ₀ G₀ ρ u G) {T : ℝ} (hT : 0 < T) :
    IsClassicalPeriodicEffectiveSolOn ψ ρ₀ G₀ T ρ u G :=
  (h.restrict_Icc hT).isClassicalPeriodicEffectiveSolOn

/-- Whole-line classical `C¹` solution `(ρ, u, G)` of the 1D effective-flux Euler-alignment system
on `[0, T] × ℝ` with `ρ(t, ·) ∈ L¹(ℝ) ∩ L^∞(ℝ)`, `G(t, ·) ∈ L^∞(ℝ)`, and uniformly Lipschitz
spatial velocity `u(t, ·)`. -/
def IsClassicalLineEffectiveSolOn (ψ ρ₀ G₀ : ℝ → ℝ) (T : ℝ) (ρ u G : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) ∧ ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ) ∧ (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ,
      HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x) (Icc 0 T) t ∧
      HasDerivWithinAt (fun τ ↦ G (τ, x)) (-deriv (fun y ↦ u (t, y) * G (t, y)) x) (Icc 0 T) t ∧
      deriv (fun y ↦ u (t, y)) x =
        G (t, x) - MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y)) x) ∧
    (∀ t ∈ Icc 0 T, Integrable (fun x ↦ ρ (t, x)) volume ∧
      MemLp (fun x ↦ ρ (t, x)) ∞ volume ∧ MemLp (fun x ↦ G (t, x)) ∞ volume) ∧
    (∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y|)

theorem isClassicalLineEffectiveSolOn_def (ψ ρ₀ G₀ : ℝ → ℝ) (T : ℝ) (ρ u G : ℝ × ℝ → ℝ) :
    IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G =
      (0 < T ∧ ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) ∧ ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) ∧
        ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ) ∧ (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x)
            (Icc 0 T) t ∧
          HasDerivWithinAt (fun τ ↦ G (τ, x)) (-deriv (fun y ↦ u (t, y) * G (t, y)) x)
            (Icc 0 T) t ∧
          deriv (fun y ↦ u (t, y)) x =
            G (t, x) - MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y)) x) ∧
        (∀ t ∈ Icc 0 T, Integrable (fun x ↦ ρ (t, x)) volume ∧
          MemLp (fun x ↦ ρ (t, x)) ∞ volume ∧ MemLp (fun x ↦ G (t, x)) ∞ volume) ∧
        (∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y|)) := by rfl

@[simp, grind =]
theorem isClassicalLineEffectiveSolOn_iff {ψ ρ₀ G₀ : ℝ → ℝ} {T : ℝ} {ρ u G : ℝ × ℝ → ℝ} :
    IsClassicalLineEffectiveSolOn ψ ρ₀ G₀ T ρ u G ↔
      0 < T ∧ ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ univ) ∧ ContDiffOn ℝ 1 u (Icc 0 T ×ˢ univ) ∧
        ContDiffOn ℝ 1 G (Icc 0 T ×ˢ univ) ∧ (∀ x : ℝ, ρ (0, x) = ρ₀ x ∧ G (0, x) = G₀ x) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ,
          HasDerivWithinAt (fun τ ↦ ρ (τ, x)) (-deriv (fun y ↦ ρ (t, y) * u (t, y)) x)
            (Icc 0 T) t ∧
          HasDerivWithinAt (fun τ ↦ G (τ, x)) (-deriv (fun y ↦ u (t, y) * G (t, y)) x)
            (Icc 0 T) t ∧
          deriv (fun y ↦ u (t, y)) x =
            G (t, x) - MeasureTheory.scalarConv (volume : Measure ℝ) ψ (fun y ↦ ρ (t, y)) x) ∧
        (∀ t ∈ Icc 0 T, Integrable (fun x ↦ ρ (t, x)) volume ∧
          MemLp (fun x ↦ ρ (t, x)) ∞ volume ∧ MemLp (fun x ↦ G (t, x)) ∞ volume) ∧
        (∃ L ≥ 0, ∀ t ∈ Icc 0 T, ∀ x y : ℝ, |u (t, x) - u (t, y)| ≤ L * |x - y|) := Iff.rfl

/-- Uniform Beale–Kato–Majda integral bound `B` on `∫_0^{T₁} (‖ρ(t)‖_∞ + ‖G(t)‖_∞) dt` across all
smooth periodic alignment solutions on subintervals `[0, T₁]` with `T₁ ∈ (0, T]`. -/
def HasUniformSmoothAlignmentBKMBound (ψ : UnitAddCircle → ℝ) (ρ₀ u₀ : ℝ → ℝ) (T B : ℝ) : Prop :=
  ∀ T₁ ∈ Ioc 0 T, ∀ ρ u : ℝ × ℝ → ℝ, IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T₁ ρ u →
    (∫ t in (0 : ℝ)..T₁, ((⨆ x : ℝ, |ρ (t, x)|) +
      (⨆ x : ℝ, |torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x|))) ≤ B

theorem hasUniformSmoothAlignmentBKMBound_def (ψ : UnitAddCircle → ℝ) (ρ₀ u₀ : ℝ → ℝ)
    (T B : ℝ) :
    HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T B =
      (∀ T₁ ∈ Ioc 0 T, ∀ ρ u : ℝ × ℝ → ℝ, IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T₁ ρ u →
        (∫ t in (0 : ℝ)..T₁, ((⨆ x : ℝ, |ρ (t, x)|) +
          (⨆ x : ℝ, |torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x|))) ≤ B) := by rfl

@[simp, grind =]
theorem hasUniformSmoothAlignmentBKMBound_iff {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ}
    {T B : ℝ} :
    HasUniformSmoothAlignmentBKMBound ψ ρ₀ u₀ T B ↔
      ∀ T₁ ∈ Ioc 0 T, ∀ ρ u : ℝ × ℝ → ℝ, IsSmoothPeriodicAlignmentSolOn ψ ρ₀ u₀ T₁ ρ u →
        (∫ t in (0 : ℝ)..T₁, ((⨆ x : ℝ, |ρ (t, x)|) +
          (⨆ x : ℝ, |torusEffectiveFlux ψ (fun y ↦ ρ (t, y)) (fun y ↦ u (t, y)) x|))) ≤ B :=
  Iff.rfl

end SolutionPredicates

end PDE.EulerAlignment
