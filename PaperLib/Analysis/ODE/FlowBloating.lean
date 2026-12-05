module

public import PaperLib.Analysis.ODE.PeanoDissipative
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Continuous-Time ODE Flow Bloating and Pullback Enclosures

Continuous-time ODE flow bloating bounds in pullback seminorm closed balls
`B_A(x₀, r) = {x | ‖A (x₀ - x)‖ ≤ r}` induced by `A : E →L[ℝ] F`:
1. Pullback seminorms, distances, closed balls, convexity, nested inclusion, and compactness.
2. Cauchy IVP solutions `ODE.IsCauchySolutionOn`, shifted Picard operator `ODE.shiftedPicardOp`,
   FTC equivalence, and pullback Bochner integral norm bounds.
3. Scaled vector-field norm suprema `ODE.scaledFieldNormSet` / `ODE.maxScaledFieldNorm`, compact
   attainment, and time reversal `ODE.timeReversedTrajectory` / `ODE.timeReversedField`.
4. Unconditional Mean Value Theorem first-exit-time flow bloating in arbitrary normed spaces,
   Cauchy–Peano pullback-ball existence, Lipschitz boundary invariance at `Δ = 0` and `δ₀ = Δ₀`,
   and `[Nontrivial]` / `Δ = 0` sharpness witnesses.

## Main declarations

* Pullback seminorm geometry: `ODE.pullbackNorm`, `ODE.pullbackDist`, `ODE.pullbackClosedBall`,
  `ODE.pullbackClosedBall_subset_of_mem`, `ODE.isCompact_pullbackClosedBall`.
* Cauchy IVP & Picard: `ODE.IsCauchySolutionOn`, `ODE.isCauchySolutionOn_timeDependentFlow`,
  `ODE.exists_isCauchySolutionOn_Icc_of_continuousOn`, `ODE.shiftedPicardOp`,
  `ODE.eq_shiftedPicardOp_of_isCauchySolutionOn`, `ODE.shiftedPicardOp_mem_pullbackClosedBall`.
* Suprema & time reversal: `ODE.scaledFieldNormSet`, `ODE.maxScaledFieldNorm`,
  `ODE.maxScaledFieldNorm_le_iff`, `ODE.bddAbove_scaledFieldNormSet_of_continuousOn`,
  `ODE.exists_mem_maxScaledFieldNorm_eq`, `ODE.timeReversedTrajectory`, `ODE.timeReversedField`,
  `ODE.isCauchySolutionOn_timeReversed`.
* Flow bloating, existence, and Lipschitz boundary invariance:
  `ODE.pullbackDist_le_mul_of_hasDerivWithinAt`, `ODE.mem_pullbackClosedBall_of_bloating_bound`,
  `ODE.mem_pullbackClosedBall_of_forward_bloating`,
  `ODE.mem_pullbackClosedBall_timeDependentFlow_forward`,
  `ODE.mem_pullbackClosedBall_of_backward_bloating`,
  `ODE.mem_pullbackClosedBall_of_autonomous_bloating`,
  `ODE.exists_isCauchySolutionOn_pullbackClosedBall`,
  `ODE.exists_isCauchySolutionOn_pullbackClosedBall_forward`,
  `ODE.eqOn_const_of_isCauchySolutionOn_of_lipschitzOnWith`,
  `ODE.mem_pullbackClosedBall_of_bloating_bound_of_lipschitz`,
  `ODE.mem_pullbackClosedBall_of_forward_bloating_of_lipschitz`.
* `[Nontrivial]` witnesses: `ODE.exists_linear_isCauchySolutionOn_mem_pullbackClosedBall`,
  `ODE.exists_not_isCauchySolutionOn_and_exit_half_pullbackClosedBall`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped NNReal Topology

namespace ODE

/-! ## Pullback Seminorms, Distances, and Closed Balls -/

section PullbackSeminorm

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pullback seminorm `x ↦ ‖A x‖` on `E` induced by `A : E →L[ℝ] F`. -/
def pullbackNorm (A : E →L[ℝ] F) (x : E) : ℝ := ‖A x‖

/-- Pullback pseudometric distance `(x, y) ↦ ‖A (x - y)‖` induced by `A : E →L[ℝ] F`. -/
def pullbackDist (A : E →L[ℝ] F) (x y : E) : ℝ := ‖A (x - y)‖

/-- Closed ball `{x | pullbackDist A x₀ x ≤ r}` in the pullback seminorm induced by `A`. -/
def pullbackClosedBall (A : E →L[ℝ] F) (x₀ : E) (r : ℝ) : Set E := {x | pullbackDist A x₀ x ≤ r}

section PullbackSeminormAPI
variable (A : E →L[ℝ] F)

/-- Defining equality for `ODE.pullbackNorm`. -/
theorem pullbackNorm_def (x : E) : pullbackNorm A x = ‖A x‖ := rfl

/-- The pullback seminorm of `0` is `0`. -/
@[simp, grind =] theorem pullbackNorm_zero : pullbackNorm A 0 = 0 := by simp [pullbackNorm_def]

/-- The pullback seminorm is invariant under negation. -/
@[simp, grind =] theorem pullbackNorm_neg (x : E) : pullbackNorm A (-x) = pullbackNorm A x := by
  simp [pullbackNorm_def]

/-- Absolute homogeneity of `ODE.pullbackNorm` under real scalar multiplication. -/
@[simp, grind =] theorem pullbackNorm_smul (c : ℝ) (x : E) :
    pullbackNorm A (c • x) = |c| * pullbackNorm A x := by simp [pullbackNorm_def, norm_smul]

/-- Nonnegativity of `ODE.pullbackNorm`. -/
theorem pullbackNorm_nonneg (x : E) : 0 ≤ pullbackNorm A x := norm_nonneg _

/-- Subadditivity (triangle inequality) for `ODE.pullbackNorm`. -/
theorem pullbackNorm_add_le (x y : E) :
    pullbackNorm A (x + y) ≤ pullbackNorm A x + pullbackNorm A y := by
  simpa only [pullbackNorm_def, map_add] using norm_add_le (A x) (A y)

/-- Operator-norm upper bound `ODE.pullbackNorm A x ≤ ‖A‖ * ‖x‖`. -/
theorem pullbackNorm_le_opNorm_mul (x : E) : pullbackNorm A x ≤ ‖A‖ * ‖x‖ := A.le_opNorm x

/-- Continuity of the pullback seminorm `ODE.pullbackNorm A`. -/
@[continuity, fun_prop] theorem continuous_pullbackNorm : Continuous (pullbackNorm A) :=
  continuous_norm.comp A.continuous

/-- Defining equality for `ODE.pullbackDist`. -/
theorem pullbackDist_def (x y : E) : pullbackDist A x y = ‖A (x - y)‖ := rfl

/-- Rewrites `ODE.pullbackDist A x y` as `ODE.pullbackNorm A (x - y)`. -/
theorem pullbackDist_eq_pullbackNorm_sub (x y : E) :
    pullbackDist A x y = pullbackNorm A (x - y) := rfl

/-- The pullback distance from any point to itself is `0`. -/
@[simp, grind =] theorem pullbackDist_self (x : E) : pullbackDist A x x = 0 := by
  simp [pullbackDist_def]

/-- Nonnegativity of `ODE.pullbackDist`. -/
theorem pullbackDist_nonneg (x y : E) : 0 ≤ pullbackDist A x y := norm_nonneg _

/-- Symmetry of `ODE.pullbackDist`. -/
theorem pullbackDist_comm (x y : E) : pullbackDist A x y = pullbackDist A y x := by
  rw [pullbackDist_def, pullbackDist_def, ← neg_sub y x, map_neg, norm_neg]

/-- Triangle inequality for `ODE.pullbackDist`. -/
theorem pullbackDist_triangle (x y z : E) :
    pullbackDist A x z ≤ pullbackDist A x y + pullbackDist A y z := by
  have h : A (x - z) = A (x - y) + A (y - z) := by rw [← map_add, sub_add_sub_cancel]
  simpa only [pullbackDist_def, h] using norm_add_le (A (x - y)) (A (y - z))

/-- Continuity of `y ↦ ODE.pullbackDist A x y` in its second argument. -/
@[continuity, fun_prop] theorem continuous_pullbackDist_right (x : E) :
    Continuous (pullbackDist A x) :=
  continuous_norm.comp (A.continuous.comp (continuous_const.sub continuous_id))

/-- Defining equality for `ODE.pullbackClosedBall`. -/
theorem pullbackClosedBall_def (x₀ : E) (r : ℝ) :
    pullbackClosedBall A x₀ r = {x | pullbackDist A x₀ x ≤ r} := rfl

/-- Characterization of `ODE.pullbackClosedBall A x₀ r` as the preimage of `closedBall (A x₀) r`
under `A`. -/
theorem pullbackClosedBall_eq_preimage (x₀ : E) (r : ℝ) :
    pullbackClosedBall A x₀ r = A ⁻¹' closedBall (A x₀) r := by
  ext x; simp only [pullbackClosedBall_def, mem_ofPred_eq, pullbackDist_def, mem_preimage,
    mem_closedBall, dist_eq_norm, ← map_sub]; rw [← neg_sub x₀ x, map_neg, norm_neg]

/-- Nonemptiness of `ODE.pullbackClosedBall A x₀ r` for nonnegative radius `0 ≤ r`. -/
theorem pullbackClosedBall_nonempty (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    (pullbackClosedBall A x₀ r).Nonempty := ⟨x₀, by simp [pullbackClosedBall_def, hr]⟩

/-- Convexity over `ℝ` of `ODE.pullbackClosedBall A x₀ r`. -/
theorem convex_pullbackClosedBall (x₀ : E) (r : ℝ) : Convex ℝ (pullbackClosedBall A x₀ r) := by
  rw [pullbackClosedBall_eq_preimage]
  exact (convex_closedBall (A x₀) r).linear_preimage A.toLinearMap
end PullbackSeminormAPI

/-- Membership characterization for `ODE.pullbackClosedBall`. -/
@[simp, grind =] theorem mem_pullbackClosedBall_iff {A : E →L[ℝ] F} {x₀ x : E} {r : ℝ} :
    x ∈ pullbackClosedBall A x₀ r ↔ pullbackDist A x₀ x ≤ r := Iff.rfl

/-- The center `x₀` lies in `ODE.pullbackClosedBall A x₀ r` whenever `0 ≤ r`. -/
theorem center_mem_pullbackClosedBall {A : E →L[ℝ] F} {x₀ : E} {r : ℝ} (hr : 0 ≤ r) :
    x₀ ∈ pullbackClosedBall A x₀ r := by
  simpa only [mem_pullbackClosedBall_iff, pullbackDist_self] using hr

/-- Monotonicity of `ODE.pullbackClosedBall` in its radius. -/
theorem pullbackClosedBall_mono {A : E →L[ℝ] F} {x₀ : E} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    pullbackClosedBall A x₀ r₁ ⊆ pullbackClosedBall A x₀ r₂ := fun _ hx ↦ hx.trans h

/-- Neighborhood property: `ODE.pullbackClosedBall A x₀ r` belongs to `𝓝 x` whenever
`ODE.pullbackDist A x₀ x < r`. -/
theorem pullbackClosedBall_mem_nhds {A : E →L[ℝ] F} {x₀ x : E} {r : ℝ}
    (hx : pullbackDist A x₀ x < r) : pullbackClosedBall A x₀ r ∈ 𝓝 x :=
  mem_of_superset ((isOpen_lt (continuous_pullbackDist_right A x₀) continuous_const).mem_nhds hx)
    fun _ hy ↦ hy.le

/-- Nested ball inclusion: `x₁ ∈ B_A(x₀, r₁)` implies `B_A(x₁, r₂ - r₁) ⊆ B_A(x₀, r₂)`. -/
theorem pullbackClosedBall_subset_of_mem {A : E →L[ℝ] F} {x₀ x₁ : E} {r₁ r₂ : ℝ}
    (hx₁ : x₁ ∈ pullbackClosedBall A x₀ r₁) :
    pullbackClosedBall A x₁ (r₂ - r₁) ⊆ pullbackClosedBall A x₀ r₂ := fun y hy ↦ by
  rw [mem_pullbackClosedBall_iff] at hx₁ hy ⊢
  exact (pullbackDist_triangle A x₀ x₁ y).trans ((add_le_add hx₁ hy).trans_eq (add_sub_cancel _ _))

/-- Pullback closed balls under `e : E ≃L[ℝ] F` into a proper space `F` are compact. -/
theorem isCompact_pullbackClosedBall (e : E ≃L[ℝ] F) [ProperSpace F] (x₀ : E) (r : ℝ) :
    IsCompact (pullbackClosedBall (e : E →L[ℝ] F) x₀ r) := by
  have heq : pullbackClosedBall (e : E →L[ℝ] F) x₀ r = e.symm '' closedBall (e x₀) r := by
    rw [pullbackClosedBall_eq_preimage]
    ext x; simp only [mem_preimage, ContinuousLinearEquiv.coe_coe, mem_image]
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by simpa only [← hyx, e.apply_symm_apply] using hy⟩
  rw [heq]; exact (isCompact_closedBall (e x₀) r).image e.symm.continuous

end PullbackSeminorm

section PullbackSeminormId
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pullback seminorm induced by the identity map equals the ambient norm. -/
@[simp, grind =] theorem pullbackNorm_id (x : E) :
    pullbackNorm (ContinuousLinearMap.id ℝ E) x = ‖x‖ := rfl

/-- The pullback distance induced by the identity map equals the ambient metric distance. -/
@[simp, grind =] theorem pullbackDist_id (x y : E) :
    pullbackDist (ContinuousLinearMap.id ℝ E) x y = dist x y := by
  simp [pullbackDist, dist_eq_norm]

/-- The pullback closed ball induced by the identity map equals the ambient closed ball. -/
@[simp, grind =] theorem pullbackClosedBall_id (x₀ : E) (r : ℝ) :
    pullbackClosedBall (ContinuousLinearMap.id ℝ E) x₀ r = closedBall x₀ r := by
  ext x; simp [pullbackClosedBall, mem_closedBall, dist_comm]
end PullbackSeminormId

/-! ## Cauchy IVP Solutions and Shifted Picard Operator -/

section CauchyPicard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` solves the Cauchy IVP for `f` at `(t₀, x₀)` on `I`. -/
def IsCauchySolutionOn (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (I : Set ℝ) (γ : ℝ → E) : Prop :=
  γ t₀ = x₀ ∧ ContinuousOn γ I ∧ ∀ t ∈ I, HasDerivWithinAt γ (f t (γ t)) I t

/-- Defining equality for `ODE.IsCauchySolutionOn`. -/
theorem isCauchySolutionOn_def (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (I : Set ℝ) (γ : ℝ → E) :
    IsCauchySolutionOn f t₀ x₀ I γ =
      (γ t₀ = x₀ ∧ ContinuousOn γ I ∧ ∀ t ∈ I, HasDerivWithinAt γ (f t (γ t)) I t) := rfl

section IsCauchySolutionOnAPI
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {I J : Set ℝ} {γ : ℝ → E}

/-- Equivalence unfolding `ODE.IsCauchySolutionOn` into initial condition, continuity, and
within-derivative conditions. -/
theorem isCauchySolutionOn_iff : IsCauchySolutionOn f t₀ x₀ I γ ↔
    γ t₀ = x₀ ∧ ContinuousOn γ I ∧ ∀ t ∈ I, HasDerivWithinAt γ (f t (γ t)) I t := Iff.rfl

/-- Extracts the initial-value equality `γ t₀ = x₀` from `ODE.IsCauchySolutionOn`. -/
theorem IsCauchySolutionOn.init_eq (hγ : IsCauchySolutionOn f t₀ x₀ I γ) : γ t₀ = x₀ := hγ.1

/-- Extracts continuity of `γ` on `I` from `ODE.IsCauchySolutionOn`. -/
theorem IsCauchySolutionOn.continuousOn (hγ : IsCauchySolutionOn f t₀ x₀ I γ) :
    ContinuousOn γ I := hγ.2.1

/-- Extracts the within-derivative `HasDerivWithinAt γ (f t (γ t)) I t` at `t ∈ I` from
`ODE.IsCauchySolutionOn`. -/
theorem IsCauchySolutionOn.hasDerivWithinAt (hγ : IsCauchySolutionOn f t₀ x₀ I γ) {t : ℝ}
    (ht : t ∈ I) : HasDerivWithinAt γ (f t (γ t)) I t := hγ.2.2 t ht

/-- Equivalence between `ODE.IsCauchySolutionOn` and the conjunction of `γ t₀ = x₀` and
`IsIntegralCurveOn γ f I`. -/
theorem isCauchySolutionOn_iff_eq_and_isIntegralCurveOn :
    IsCauchySolutionOn f t₀ x₀ I γ ↔ γ t₀ = x₀ ∧ IsIntegralCurveOn γ f I :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨h0, hd⟩ ↦ ⟨h0, hd.continuousOn, hd⟩⟩

/-- Restriction of `ODE.IsCauchySolutionOn` to a subset `J ⊆ I`. -/
theorem isCauchySolutionOn_mono (hγ : IsCauchySolutionOn f t₀ x₀ I γ) (hJI : J ⊆ I) :
    IsCauchySolutionOn f t₀ x₀ J γ :=
  ⟨hγ.1, hγ.2.1.mono hJI, fun t ht ↦ (hγ.2.2 t (hJI ht)).mono hJI⟩
end IsCauchySolutionOnAPI

/-- Constant vector field affine solution `t ↦ x₀ + (t - t₀) • c`. -/
theorem isCauchySolutionOn_constField_affine (c x₀ : E) (t₀ : ℝ) (I : Set ℝ) :
    IsCauchySolutionOn (fun _ _ ↦ c) t₀ x₀ I (fun t ↦ x₀ + (t - t₀) • c) := by
  refine ⟨by simp, (continuous_const.add ((continuous_id.sub continuous_const).smul
    continuous_const)).continuousOn, fun t _ ↦ ?_⟩
  have hd : HasDerivAt (fun s : ℝ ↦ x₀ + (s - t₀) • c) ((1 : ℝ) • c) t :=
    (((hasDerivAt_id t).sub_const t₀).smul_const c).const_add x₀
  rw [one_smul] at hd; exact hd.hasDerivWithinAt

/-- Bridge from `TauCeti.timeDependentFlow` to `ODE.IsCauchySolutionOn`. -/
theorem isCauchySolutionOn_timeDependentFlow [CompleteSpace E] (v : ℝ → E → E) {K : ℝ≥0}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) (t₀ : ℝ) (x₀ : E) (I : Set ℝ) :
    IsCauchySolutionOn v t₀ x₀ I (fun t ↦ TauCeti.timeDependentFlow v hv t₀ t x₀) := by
  refine ⟨TauCeti.timeDependentFlow_self v hv t₀ x₀, ?_, fun t _ ↦
    (TauCeti.hasDerivAt_timeDependentFlow v hv t₀ t x₀).hasDerivWithinAt⟩
  exact (TauCeti.continuous_timeDependentFlow v hv).continuousOn.comp
    ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
    (fun _ _ ↦ mem_univ _)

/-- Bridge from Cauchy–Peano local existence to `ODE.IsCauchySolutionOn` on `Icc tmin tmax`. -/
theorem exists_isCauchySolutionOn_Icc_of_continuousOn [ProperSpace E]
    {f : ℝ → E → E} {tmin tmax t₀ a L : ℝ} {x₀ : E} (ht₀ : t₀ ∈ Icc tmin tmax) (ha : 0 ≤ a)
    (hL : 0 ≤ L) (hmul : L * max (tmax - t₀) (t₀ - tmin) ≤ a)
    (hf_cont : ContinuousOn (uncurry f) (Icc tmin tmax ×ˢ closedBall x₀ a))
    (hf_bound : ∀ t ∈ Icc tmin tmax, ∀ x ∈ closedBall x₀ a, ‖f t x‖ ≤ L) :
    ∃ γ : ℝ → E, IsCauchySolutionOn f t₀ x₀ (Icc tmin tmax) γ ∧
      ∀ t ∈ Icc tmin tmax, γ t ∈ closedBall x₀ a := by
  obtain ⟨γ, hcont, hinit, hball, hderiv⟩ :=
    exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn ht₀ ha hL hmul hf_cont hf_bound
  exact ⟨γ, ⟨hinit, hcont.continuousOn, hderiv⟩, hball⟩

/-- Non-vacuity and non-tautology witnesses for `ODE.IsCauchySolutionOn`. -/
theorem exists_isCauchySolutionOn_and_not [Nontrivial E] (t₀ : ℝ) (x₀ : E) :
    ∃ (f : ℝ → E → E) (γ₁ γ₂ : ℝ → E),
      IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + 1)) γ₁ ∧
      ¬ IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + 1)) γ₂ := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  refine ⟨fun _ _ ↦ c, fun t ↦ x₀ + (t - t₀) • c, fun _ ↦ x₀,
    isCauchySolutionOn_constField_affine c x₀ t₀ _, fun h ↦ hc ?_⟩
  have h0 : t₀ ∈ Icc t₀ (t₀ + 1) := ⟨le_rfl, by linarith⟩
  have huniq := (uniqueDiffOn_Icc (by linarith : t₀ < t₀ + 1)).uniqueDiffWithinAt h0
  exact ((h.hasDerivWithinAt h0).derivWithin huniq).symm.trans
    ((hasDerivWithinAt_const t₀ _ x₀).derivWithin huniq)

/-- Shifted Picard operator `x₀ + ∫ s in 0..h', f (t₀ + s) (γ (t₀ + s))`. -/
noncomputable def shiftedPicardOp (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (γ : ℝ → E) (h' : ℝ) : E :=
  x₀ + ∫ s in (0 : ℝ)..h', f (t₀ + s) (γ (t₀ + s))

/-- Defining equality for `ODE.shiftedPicardOp`. -/
theorem shiftedPicardOp_def (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (γ : ℝ → E) (h' : ℝ) :
    shiftedPicardOp f t₀ x₀ γ h' = x₀ + ∫ s in (0 : ℝ)..h', f (t₀ + s) (γ (t₀ + s)) := rfl

/-- Evaluating `ODE.shiftedPicardOp` at step `0` returns the initial state `x₀`. -/
@[simp, grind =] theorem shiftedPicardOp_zero (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (γ : ℝ → E) :
    shiftedPicardOp f t₀ x₀ γ 0 = x₀ := by simp [shiftedPicardOp_def]

/-- Expresses `ODE.shiftedPicardOp f t₀ x₀ γ h'` as `picard f t₀ x₀ γ (t₀ + h')`. -/
theorem shiftedPicardOp_eq_picard (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (γ : ℝ → E) (h' : ℝ) :
    shiftedPicardOp f t₀ x₀ γ h' = picard f t₀ x₀ γ (t₀ + h') := by
  rw [shiftedPicardOp_def, picard_apply,
    intervalIntegral.integral_comp_add_left (fun τ ↦ f τ (γ τ)) t₀, add_zero]

/-- FTC equivalence: any Cauchy solution on `[t₀, t₀ + h]` with continuous composite velocity on
`[0, h]` satisfies `γ (t₀ + h') = shiftedPicardOp f t₀ x₀ γ h'` for `h' ∈ [0, h]`. -/
theorem eq_shiftedPicardOp_of_isCauchySolutionOn [CompleteSpace E]
    {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {h : ℝ} {γ : ℝ → E}
    (hγ : IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + h)) γ)
    (hf_cont : ContinuousOn (fun s ↦ f (t₀ + s) (γ (t₀ + s))) (Icc 0 h))
    {h' : ℝ} (hh' : h' ∈ Icc 0 h) : γ (t₀ + h') = shiftedPicardOp f t₀ x₀ γ h' := by
  rcases eq_or_lt_of_le hh'.1 with rfl | hh'_pos
  · simp [hγ.init_eq]
  · have hmaps : MapsTo (fun s : ℝ ↦ t₀ + s) (Icc 0 h') (Icc t₀ (t₀ + h)) :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hh'.2]⟩
    have hg_cont : ContinuousOn (fun s ↦ γ (t₀ + s)) (Icc 0 h') :=
      hγ.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmaps
    have hg_deriv : ∀ s ∈ Ioo 0 h',
        HasDerivWithinAt (fun u ↦ γ (t₀ + u)) (f (t₀ + s) (γ (t₀ + s))) (Ioi s) s := fun s hs ↦ by
      have hts : t₀ + s ∈ Ioo t₀ (t₀ + h) := ⟨by linarith [hs.1], by linarith [hs.2, hh'.2]⟩
      exact (((hγ.hasDerivWithinAt (Ioo_subset_Icc_self hts)).hasDerivAt
        (Icc_mem_nhds hts.1 hts.2)).comp_const_add t₀ s).hasDerivWithinAt
    have hint : IntervalIntegrable (fun s ↦ f (t₀ + s) (γ (t₀ + s))) volume 0 h' :=
      (hf_cont.mono (Icc_subset_Icc_right hh'.2)).intervalIntegrable_of_Icc hh'.1
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hh'.1 hg_cont hg_deriv hint
    rw [add_zero, hγ.init_eq] at hftc
    rw [shiftedPicardOp_def, hftc, add_sub_cancel]

/-- Pullback norm Bochner integral inequality `‖A (∫ 0..h', g)‖ ≤ ∫ 0..h', ‖A (g s)‖`,
via Hahn–Banach. -/
theorem pullbackNorm_integral_le_integral_pullbackNorm [CompleteSpace E]
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {g : ℝ → E}
    {h' : ℝ} (hh' : 0 ≤ h') (hg : IntervalIntegrable g volume 0 h') :
    pullbackNorm A (∫ s in (0 : ℝ)..h', g s) ≤ ∫ s in (0 : ℝ)..h', pullbackNorm A (g s) := by
  obtain ⟨φ, hφ_norm, hφ_eq⟩ := exists_dual_vector'' ℝ (A (∫ s in (0 : ℝ)..h', g s))
  have hφ_eq' : φ (A (∫ s in (0 : ℝ)..h', g s)) = ‖A (∫ s in (0 : ℝ)..h', g s)‖ := by
    simpa using hφ_eq
  rw [pullbackNorm_def, ← hφ_eq']
  have hcomp : φ (A (∫ s in (0 : ℝ)..h', g s)) = ∫ s in (0 : ℝ)..h', (φ.comp A) (g s) := by
    simpa only [ContinuousLinearMap.comp_apply] using
      ((φ.comp A).intervalIntegral_comp_comm hg).symm
  have hnorm_le : ‖φ (A (∫ s in (0 : ℝ)..h', g s))‖ ≤
      ∫ s in (0 : ℝ)..h', ‖(φ.comp A) (g s)‖ := by
    rw [hcomp]; exact intervalIntegral.norm_integral_le_integral_norm hh'
  have hint_φ : IntervalIntegrable (fun s ↦ ‖(φ.comp A) (g s)‖) volume 0 h' :=
    (intervalIntegrable_iff.2 ((φ.comp A).integrable_comp hg.def')).norm
  have hint_A : IntervalIntegrable (fun s ↦ pullbackNorm A (g s)) volume 0 h' := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh']
    refine (hg.1.norm.const_mul ‖A‖).mono'
      ((continuous_pullbackNorm A).comp_aestronglyMeasurable hg.1.aestronglyMeasurable)
      (ae_of_all _ fun s ↦ ?_)
    rw [Real.norm_of_nonneg (pullbackNorm_nonneg A _)]
    exact pullbackNorm_le_opNorm_mul A (g s)
  have hmono : (∫ s in (0 : ℝ)..h', ‖(φ.comp A) (g s)‖) ≤
      ∫ s in (0 : ℝ)..h', pullbackNorm A (g s) :=
    intervalIntegral.integral_mono_on hh' hint_φ hint_A fun s _ ↦ (φ.le_opNorm (A (g s))).trans
      (by simpa only [one_mul, pullbackNorm_def] using
        mul_le_mul_of_nonneg_right hφ_norm (norm_nonneg (A (g s))))
  exact (le_norm_self _).trans (hnorm_le.trans hmono)

/-- Picard operator self-mapping lemma in pullback closed ball `B_A(x₀, Δ)`. -/
theorem shiftedPicardOp_mem_pullbackClosedBall [CompleteSpace E]
    {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] F} {f : ℝ → E → E}
    {t₀ : ℝ} {x₀ : E} {h Δ : ℝ} {γ : ℝ → E} (hΔ : 0 ≤ Δ)
    (hγ_ball : ∀ s ∈ Icc 0 h, γ (t₀ + s) ∈ pullbackClosedBall A x₀ Δ)
    (hf_cont : ContinuousOn (fun s ↦ f (t₀ + s) (γ (t₀ + s))) (Icc 0 h))
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ, ∀ s ∈ Icc 0 h, ‖A (h • f (t₀ + s) x)‖ ≤ Δ)
    {h' : ℝ} (hh' : h' ∈ Icc 0 h) :
    shiftedPicardOp f t₀ x₀ γ h' ∈ pullbackClosedBall A x₀ Δ := by
  rw [mem_pullbackClosedBall_iff, pullbackDist_comm, pullbackDist_eq_pullbackNorm_sub,
    shiftedPicardOp_def, add_sub_cancel_left]
  have hf_h' := hf_cont.mono (Icc_subset_Icc_right hh'.2)
  have hint_vec : IntervalIntegrable (fun s ↦ f (t₀ + s) (γ (t₀ + s))) volume 0 h' :=
    hf_h'.intervalIntegrable_of_Icc hh'.1
  have hint_norm : IntervalIntegrable
      (fun s ↦ pullbackNorm A (f (t₀ + s) (γ (t₀ + s)))) volume 0 h' :=
    ((continuous_pullbackNorm A).continuousOn.comp hf_h'
      (fun _ _ ↦ mem_univ _)).intervalIntegrable_of_Icc hh'.1
  refine (pullbackNorm_integral_le_integral_pullbackNorm A hh'.1 hint_vec).trans ?_
  rcases eq_or_lt_of_le (hh'.1.trans hh'.2) with hh0 | hh_pos
  · have hh'0 : h' = 0 := le_antisymm (hh'.2.trans hh0.symm.le) hh'.1
    subst hh'0; simpa only [intervalIntegral.integral_same] using hΔ
  · have h_div : ∀ s ∈ Icc 0 h', pullbackNorm A (f (t₀ + s) (γ (t₀ + s))) ≤ Δ / h := fun s hs ↦ by
      have hm := hbound _ (hγ_ball s ⟨hs.1, hs.2.trans hh'.2⟩) s ⟨hs.1, hs.2.trans hh'.2⟩
      rw [map_smul, norm_smul, Real.norm_of_nonneg hh_pos.le] at hm
      exact (le_div_iff₀ hh_pos).mpr (by simpa only [mul_comm, pullbackNorm_def] using hm)
    calc (∫ s in (0 : ℝ)..h', pullbackNorm A (f (t₀ + s) (γ (t₀ + s))))
      _ ≤ h' * (Δ / h) := by
          simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_div_assoc] using
            intervalIntegral.integral_mono_on hh'.1 hint_norm intervalIntegrable_const h_div
      _ ≤ h * (Δ / h) := mul_le_mul_of_nonneg_right hh'.2 (div_nonneg hΔ hh_pos.le)
      _ = Δ := mul_div_cancel₀ Δ hh_pos.ne'

end CauchyPicard

/-! ## Scaled Vector-Field Norm Supremum, Compact Attainment, and Time Reversal -/

section ScaledFieldSupremum

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Image set `{‖A (h • f (t₀ + s) x)‖ | (x, s) ∈ B ×ˢ [0, h]}`. -/
def scaledFieldNormSet (A : E →L[ℝ] F) (f : ℝ → E → E) (t₀ h : ℝ) (B : Set E) : Set ℝ :=
  (fun p : E × ℝ ↦ ‖A (h • f (t₀ + p.2) p.1)‖) '' (B ×ˢ Icc 0 h)

/-- Supremum `sSup (scaledFieldNormSet A f t₀ h B)` over `B ×ˢ [0, h]`. -/
noncomputable def maxScaledFieldNorm (A : E →L[ℝ] F) (f : ℝ → E → E) (t₀ h : ℝ) (B : Set E) : ℝ :=
  sSup (scaledFieldNormSet A f t₀ h B)

/-- Membership characterization for `ODE.scaledFieldNormSet`. -/
theorem mem_scaledFieldNormSet_iff {A : E →L[ℝ] F} {f : ℝ → E → E} {t₀ h : ℝ}
    {B : Set E} {r : ℝ} : r ∈ scaledFieldNormSet A f t₀ h B ↔
      ∃ x ∈ B, ∃ s ∈ Icc 0 h, ‖A (h • f (t₀ + s) x)‖ = r := by
  simp only [scaledFieldNormSet, mem_image, mem_prod, Prod.exists]
  exact ⟨fun ⟨x, s, ⟨hx, hs⟩, hr⟩ ↦ ⟨x, hx, s, hs, hr⟩,
    fun ⟨x, hx, s, hs, hr⟩ ↦ ⟨x, s, ⟨hx, hs⟩, hr⟩⟩

section ScaledFieldSupremumAPI
variable (A : E →L[ℝ] F) (f : ℝ → E → E) (t₀ : ℝ)

/-- Defining equality for `ODE.scaledFieldNormSet`. -/
theorem scaledFieldNormSet_def (h : ℝ) (B : Set E) : scaledFieldNormSet A f t₀ h B =
    (fun p : E × ℝ ↦ ‖A (h • f (t₀ + p.2) p.1)‖) '' (B ×ˢ Icc 0 h) := rfl

/-- Nonemptiness of `ODE.scaledFieldNormSet A f t₀ h B` when `0 ≤ h` and `B` is nonempty. -/
theorem scaledFieldNormSet_nonempty {h : ℝ} (hh : 0 ≤ h) {B : Set E} (hB : B.Nonempty) :
    (scaledFieldNormSet A f t₀ h B).Nonempty := (hB.prod (nonempty_Icc.mpr hh)).image _

/-- Defining equality for `ODE.maxScaledFieldNorm`. -/
theorem maxScaledFieldNorm_def (h : ℝ) (B : Set E) :
    maxScaledFieldNorm A f t₀ h B = sSup (scaledFieldNormSet A f t₀ h B) := rfl

/-- Nonnegativity of `ODE.maxScaledFieldNorm`. -/
theorem maxScaledFieldNorm_nonneg (h : ℝ) (B : Set E) : 0 ≤ maxScaledFieldNorm A f t₀ h B :=
  Real.sSup_nonneg fun _ hr ↦ by
    obtain ⟨_, _, _, _, rfl⟩ := mem_scaledFieldNormSet_iff.mp hr; exact norm_nonneg _

/-- At step size `0`, `ODE.maxScaledFieldNorm` equals `0`. -/
@[simp, grind =] theorem maxScaledFieldNorm_zero_step (B : Set E) :
    maxScaledFieldNorm A f t₀ 0 B = 0 := by
  refine le_antisymm (Real.sSup_le (fun _ hr ↦ ?_) le_rfl) (maxScaledFieldNorm_nonneg A f t₀ 0 B)
  obtain ⟨_, _, _, _, rfl⟩ := mem_scaledFieldNormSet_iff.mp hr; simp

/-- Pointwise upper bound `‖A (h • f (t₀ + s) x)‖ ≤ ODE.maxScaledFieldNorm A f t₀ h B` under
upper boundedness of `ODE.scaledFieldNormSet`. -/
theorem le_maxScaledFieldNorm (h : ℝ) {B : Set E}
    (hbdd : BddAbove (scaledFieldNormSet A f t₀ h B)) {x : E} (hx : x ∈ B) {s : ℝ}
    (hs : s ∈ Icc 0 h) : ‖A (h • f (t₀ + s) x)‖ ≤ maxScaledFieldNorm A f t₀ h B :=
  le_csSup hbdd (mem_scaledFieldNormSet_iff.mpr ⟨x, hx, s, hs, rfl⟩)

/-- Upper bound `ODE.maxScaledFieldNorm A f t₀ h B ≤ c` from a uniform pointwise bound on
`B ×ˢ [0, h]` when `0 ≤ h` and `B` is nonempty. -/
theorem maxScaledFieldNorm_le_of_forall_le {h : ℝ} (hh : 0 ≤ h) {B : Set E} (hB : B.Nonempty)
    {c : ℝ} (hc : ∀ x ∈ B, ∀ s ∈ Icc 0 h, ‖A (h • f (t₀ + s) x)‖ ≤ c) :
    maxScaledFieldNorm A f t₀ h B ≤ c := by
  refine csSup_le (scaledFieldNormSet_nonempty A f t₀ hh hB) fun r hr ↦ ?_
  obtain ⟨x, hx, s, hs, rfl⟩ := mem_scaledFieldNormSet_iff.mp hr; exact hc x hx s hs

/-- Guarded supremum characterization `maxScaledFieldNorm A f t₀ h B ≤ c` over `B ×ˢ [0, h]`. -/
theorem maxScaledFieldNorm_le_iff {h : ℝ} (hh : 0 ≤ h) {B : Set E} (hB : B.Nonempty)
    (hbdd : BddAbove (scaledFieldNormSet A f t₀ h B)) {c : ℝ} :
    maxScaledFieldNorm A f t₀ h B ≤ c ↔ ∀ x ∈ B, ∀ s ∈ Icc 0 h, ‖A (h • f (t₀ + s) x)‖ ≤ c :=
  ⟨fun hle _ hx _ hs ↦ (le_maxScaledFieldNorm A f t₀ h hbdd hx hs).trans hle,
    maxScaledFieldNorm_le_of_forall_le A f t₀ hh hB⟩
end ScaledFieldSupremumAPI

private lemma continuousOn_scaledFieldNorm (A : E →L[ℝ] F) {f : ℝ → E → E} {t₀ h : ℝ} {B : Set E}
    (hf : ContinuousOn (uncurry f) (Icc t₀ (t₀ + h) ×ˢ B)) :
    ContinuousOn (fun p : E × ℝ ↦ ‖A (h • f (t₀ + p.2) p.1)‖) (B ×ˢ Icc 0 h) := by
  have hmaps : MapsTo (fun p : E × ℝ ↦ (t₀ + p.2, p.1)) (B ×ˢ Icc 0 h) (Icc t₀ (t₀ + h) ×ˢ B) :=
    fun p hp ↦ ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, hp.1⟩
  exact (continuous_norm.comp (A.continuous.comp (continuous_const_smul h))).continuousOn.comp
    (hf.comp ((continuous_const.add continuous_snd).prodMk continuous_fst).continuousOn hmaps)
    (fun _ _ ↦ mem_univ _)

/-- Automatic upper boundedness of `ODE.scaledFieldNormSet` from `IsCompact B` and joint
continuity on `[t₀, t₀ + h] ×ˢ B`. -/
theorem bddAbove_scaledFieldNormSet_of_continuousOn (A : E →L[ℝ] F) {f : ℝ → E → E} {t₀ h : ℝ}
    {B : Set E} (hB : IsCompact B) (hf : ContinuousOn (uncurry f) (Icc t₀ (t₀ + h) ×ˢ B)) :
    BddAbove (scaledFieldNormSet A f t₀ h B) :=
  ((hB.prod isCompact_Icc).image_of_continuousOn (continuousOn_scaledFieldNorm A hf)).bddAbove

/-- Automatic compact attainment of `ODE.maxScaledFieldNorm` on compact nonempty `B` with `0 ≤ h`
and continuous `uncurry f` on `[t₀, t₀ + h] ×ˢ B`. -/
theorem exists_mem_maxScaledFieldNorm_eq (A : E →L[ℝ] F) {f : ℝ → E → E} {t₀ h : ℝ} (hh : 0 ≤ h)
    {B : Set E} (hB_ne : B.Nonempty) (hB : IsCompact B)
    (hf : ContinuousOn (uncurry f) (Icc t₀ (t₀ + h) ×ˢ B)) :
    ∃ x ∈ B, ∃ s ∈ Icc 0 h, ‖A (h • f (t₀ + s) x)‖ = maxScaledFieldNorm A f t₀ h B :=
  mem_scaledFieldNormSet_iff.mp <|
    ((hB.prod isCompact_Icc).image_of_continuousOn (continuousOn_scaledFieldNorm A hf)).sSup_mem
      (scaledFieldNormSet_nonempty A f t₀ hh hB_ne)

end ScaledFieldSupremum

section TimeReversal

variable {E : Type*}

/-- Time-reversed trajectory `τ ↦ γ (2 * t₀ - τ)` reflecting `[t₀ - h, t₀]` to `[t₀, t₀ + h]`. -/
def timeReversedTrajectory (γ : ℝ → E) (t₀ τ : ℝ) : E := γ (2 * t₀ - τ)

/-- Defining equality for `ODE.timeReversedTrajectory`. -/
theorem timeReversedTrajectory_def (γ : ℝ → E) (t₀ τ : ℝ) :
    timeReversedTrajectory γ t₀ τ = γ (2 * t₀ - τ) := rfl

/-- The time-reversed trajectory agrees with `γ` at the reflection center `t₀`. -/
@[simp, grind =] theorem timeReversedTrajectory_self (γ : ℝ → E) (t₀ : ℝ) :
    timeReversedTrajectory γ t₀ t₀ = γ t₀ := by simp [timeReversedTrajectory_def, two_mul]

/-- Time reversal of trajectories around `t₀` is an involution. -/
@[simp, grind =] theorem timeReversedTrajectory_involutive (γ : ℝ → E) (t₀ τ : ℝ) :
    timeReversedTrajectory (timeReversedTrajectory γ t₀) t₀ τ = γ τ := by
  simp [timeReversedTrajectory_def]

/-- Time-reversed vector field `(τ, x) ↦ -f (2 * t₀ - τ) x`. -/
def timeReversedField [Neg E] (f : ℝ → E → E) (t₀ τ : ℝ) (x : E) : E := -f (2 * t₀ - τ) x

/-- Defining equality for `ODE.timeReversedField`. -/
theorem timeReversedField_def [Neg E] (f : ℝ → E → E) (t₀ τ : ℝ) (x : E) :
    timeReversedField f t₀ τ x = -f (2 * t₀ - τ) x := rfl

/-- Evaluating `ODE.timeReversedField` at the reflection center `t₀` negates `f t₀ x`. -/
@[simp, grind =] theorem timeReversedField_self [Neg E] (f : ℝ → E → E) (t₀ : ℝ) (x : E) :
    timeReversedField f t₀ t₀ x = -f t₀ x := by simp [timeReversedField_def, two_mul]

/-- Time reversal of vector fields around `t₀` is an involution. -/
@[simp, grind =] theorem timeReversedField_involutive [InvolutiveNeg E] (f : ℝ → E → E)
    (t₀ τ : ℝ) (x : E) : timeReversedField (timeReversedField f t₀) t₀ τ x = f τ x := by
  simp [timeReversedField_def]

/-- Joint continuity of `ODE.timeReversedField f t₀` on `[t₀, t₀ + h] ×ˢ B` from joint continuity
of `f` on `[t₀ - h, t₀] ×ˢ B`. -/
theorem continuousOn_uncurry_timeReversedField [TopologicalSpace E] [Neg E] [ContinuousNeg E]
    {f : ℝ → E → E} {t₀ h : ℝ} {B : Set E}
    (hf : ContinuousOn (uncurry f) (Icc (t₀ - h) t₀ ×ˢ B)) :
    ContinuousOn (uncurry (timeReversedField f t₀)) (Icc t₀ (t₀ + h) ×ˢ B) := by
  have hmaps : MapsTo (fun p : ℝ × E ↦ (2 * t₀ - p.1, p.2))
      (Icc t₀ (t₀ + h) ×ˢ B) (Icc (t₀ - h) t₀ ×ˢ B) :=
    fun p hp ↦ ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩
  exact (hf.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    hmaps).neg

/-- Equality of scaled pullback norms for `ODE.timeReversedField` at `t₀ + s` and `f` at
`t₀ - s`. -/
@[grind =] theorem norm_map_smul_timeReversedField {F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (f : ℝ → E → E)
    (t₀ h s : ℝ) (x : E) :
    ‖A (h • timeReversedField f t₀ (t₀ + s) x)‖ = ‖A (h • f (t₀ - s) x)‖ := by
  rw [timeReversedField_def, show 2 * t₀ - (t₀ + s) = t₀ - s by ring, smul_neg, map_neg, norm_neg]

end TimeReversal

/-! ## Continuous-Time Flow Bloating Theorems -/

section FlowBloating

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- First-exit-time lemma: a continuous profile `φ` on `[a, b]` with `φ a < R` that exceeds `R`
somewhere in `[a, b]` attains `R` at some `tStar ∈ (a, b)` with `φ ≤ R` on `[a, tStar]`. -/
private lemma exists_firstExitTime {φ : ℝ → ℝ} {a b R : ℝ}
    (hφ_cont : ContinuousOn φ (Icc a b)) (hφa : φ a < R) (hex : ∃ t ∈ Icc a b, R < φ t) :
    ∃ tStar ∈ Ioo a b, φ tStar = R ∧ ∀ t ∈ Icc a tStar, φ t ≤ R := by
  let S : Set ℝ := {t ∈ Icc a b | R < φ t}
  obtain ⟨t_ex, ht_ex_mem, ht_ex_gt⟩ := hex
  have hS_ne : S.Nonempty := ⟨t_ex, ht_ex_mem, ht_ex_gt⟩
  have hS_bdd : BddBelow S := ⟨a, fun _ ht ↦ ht.1.1⟩
  let tStar : ℝ := sInf S
  have htStar_ge : a ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have htStar_le : tStar ≤ b := (csInf_le hS_bdd ⟨ht_ex_mem, ht_ex_gt⟩).trans ht_ex_mem.2
  have hR_le : R ≤ φ tStar := by
    by_contra hlt; rw [not_le] at hlt
    obtain ⟨δ, _, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp
      (hφ_cont tStar ⟨htStar_ge, htStar_le⟩) (R - φ tStar) (sub_pos.mpr hlt)
    obtain ⟨t, ht_S, ht_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : tStar < tStar + δ)
    have hφt := hδ_lt ht_S.1 (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hS_bdd ht_S))]; linarith)
    rw [Real.dist_eq, abs_lt] at hφt; linarith [ht_S.2]
  have htStar_pos : a < tStar := lt_of_le_of_ne htStar_ge fun h0 ↦ by linarith [h0 ▸ hR_le]
  have hIco : ∀ t ∈ Ico a tStar, φ t ≤ R := fun t ht ↦ by
    by_contra hgt; rw [not_le] at hgt
    linarith [ht.2, csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans htStar_le⟩, hgt⟩]
  have hφ_le : φ tStar ≤ R := by
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨δ, _, hδ_gt⟩ := Metric.continuousWithinAt_iff.mp
      (hφ_cont tStar ⟨htStar_ge, htStar_le⟩) (φ tStar - R) (sub_pos.mpr hgt)
    let t : ℝ := max a (tStar - δ / 2)
    have ht_Ico : t ∈ Ico a tStar := ⟨le_max_left _ _, max_lt htStar_pos (by linarith)⟩
    have hφt := hδ_gt ⟨ht_Ico.1, ht_Ico.2.le.trans htStar_le⟩ (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_Ico.2.le)]
      linarith [le_max_right a (tStar - δ / 2)])
    rw [Real.dist_eq, abs_lt] at hφt; linarith [hIco t ht_Ico]
  have htStar_lt : tStar < b := lt_of_le_of_ne htStar_le fun heq ↦ by
    have ht_eq : t_ex = tStar :=
      le_antisymm (ht_ex_mem.2.trans_eq heq.symm) (csInf_le hS_bdd ⟨ht_ex_mem, ht_ex_gt⟩)
    linarith [ht_ex_gt, ht_eq ▸ hφ_le]
  exact ⟨tStar, ⟨htStar_pos, htStar_lt⟩, le_antisymm hφ_le hR_le, fun t ht ↦
    (eq_or_lt_of_le ht.2).elim (fun heq ↦ heq ▸ hφ_le) (fun hlt ↦ hIco t ⟨ht.1, hlt⟩)⟩

/-- Mean Value Theorem displacement bound in pullback seminorm `A`: if `γ : ℝ → E` has
derivative `γ' s` within `[a, b]` and `‖A (γ' s)‖ ≤ C` on `[a, b]` with `a ≤ b`, then
`pullbackDist A (γ a) (γ b) ≤ C * (b - a)` for any seminormed target space `F`. -/
theorem pullbackDist_le_mul_of_hasDerivWithinAt
    {A : E →L[ℝ] F} {γ γ' : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hγ : ∀ s ∈ Icc a b, HasDerivWithinAt γ (γ' s) (Icc a b) s)
    (hbound : ∀ s ∈ Icc a b, ‖A (γ' s)‖ ≤ C) : pullbackDist A (γ a) (γ b) ≤ C * (b - a) := by
  let y : F := A (γ b) - A (γ a)
  obtain ⟨ψ, hψ_norm, hψ_eq⟩ := exists_dual_vector'' ℝ y
  have hψ_eq' : ψ y = ‖y‖ := by simpa using hψ_eq
  let ℓ : E →L[ℝ] ℝ := ψ.comp A
  have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ ℓ.hasFDerivAt.comp_hasDerivWithinAt s (hγ s hs))
    (fun s hs ↦ (ψ.le_opNorm (A (γ' s))).trans <|
      (mul_le_mul hψ_norm (hbound s hs) (norm_nonneg _) zero_le_one).trans_eq (one_mul C))
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
  have hsub_eq : (⇑ℓ ∘ γ) b - (⇑ℓ ∘ γ) a = ‖y‖ := by
    change ψ (A (γ b)) - ψ (A (γ a)) = ‖y‖; rw [← map_sub]; exact hψ_eq'
  have hy_norm : ‖y‖ = pullbackDist A (γ a) (γ b) := by
    rw [pullbackDist_comm, pullbackDist_def, map_sub]
  rwa [hsub_eq, hy_norm, Real.norm_of_nonneg (pullbackDist_nonneg A _ _),
    Real.norm_of_nonneg (sub_nonneg.mpr hab)] at hmvt

variable {A : E →L[ℝ] F} {f : ℝ → E → E} {g : E → E} {t₀ : ℝ} {x₀ xBar : E}
  {h Δ δ₀ Δ₀ t : ℝ} {γ : ℝ → E}

/-- Basic continuous-time flow bloating lemma (first-exit-time MVT bootstrap) on `[t₀, t₀ + h]`,
holding for any `IsCauchySolutionOn` without completeness of `E` or continuity of `f`. -/
theorem mem_pullbackClosedBall_of_bloating_bound
    (hh : 0 ≤ h) (hΔ : 0 < Δ) (hγ : IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + h)) γ)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ, ∀ s ∈ Icc 0 h, ‖A (h • f (t₀ + s) x)‖ ≤ Δ)
    (ht : t ∈ Icc t₀ (t₀ + h)) : γ t ∈ pullbackClosedBall A x₀ Δ := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · rw [le_antisymm (by linarith [ht.2]) ht.1, hγ.init_eq]
    exact center_mem_pullbackClosedBall hΔ.le
  · by_contra hnot
    rw [mem_pullbackClosedBall_iff, not_le] at hnot
    let φ : ℝ → ℝ := fun s ↦ pullbackDist A x₀ (γ (t₀ + s))
    have hφ_cont : ContinuousOn φ (Icc 0 h) :=
      (continuous_pullbackDist_right A x₀).continuousOn.comp
        (hγ.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (fun _ _ ↦ mem_univ _)
    obtain ⟨sStar, hsStar_Ioo, hφ_eq, hball_Icc⟩ := exists_firstExitTime hφ_cont
      (by simpa only [φ, add_zero, hγ.init_eq, pullbackDist_self] using hΔ)
      ⟨t - t₀, ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩,
        by simpa only [φ, add_sub_cancel] using hnot⟩
    have hderiv : ∀ s ∈ Icc 0 sStar,
        HasDerivWithinAt (fun u ↦ γ (t₀ + u)) (f (t₀ + s) (γ (t₀ + s))) (Icc 0 sStar) s := by
      intro s hs
      have hmaps : MapsTo (fun u : ℝ ↦ t₀ + u) (Icc 0 sStar) (Icc t₀ (t₀ + h)) :=
        fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2, hsStar_Ioo.2]⟩
      simpa only [one_smul, Function.comp_def] using
        (hγ.hasDerivWithinAt (hmaps hs)).scomp s
          ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt hmaps
    have hvel : ∀ s ∈ Icc 0 sStar, ‖A (f (t₀ + s) (γ (t₀ + s)))‖ ≤ Δ / h := fun s hs ↦ by
      have hb := hbound _ (mem_pullbackClosedBall_iff.mpr (hball_Icc s hs)) s
        ⟨hs.1, hs.2.trans hsStar_Ioo.2.le⟩
      rw [map_smul, norm_smul, Real.norm_of_nonneg hh_pos.le] at hb
      exact (le_div_iff₀ hh_pos).mpr (by rwa [mul_comm])
    have hmvt := pullbackDist_le_mul_of_hasDerivWithinAt hsStar_Ioo.1.le hderiv hvel
    rw [add_zero, hγ.init_eq, sub_zero] at hmvt
    have hmul_lt : (Δ / h) * sStar < Δ :=
      (mul_lt_mul_of_pos_left hsStar_Ioo.2 (div_pos hΔ hh_pos)).trans_eq
        (div_mul_cancel₀ Δ hh_pos.ne')
    linarith [hφ_eq, hmvt, hmul_lt]

/-- Supremum form of the basic continuous-time flow bloating lemma on `[t₀, t₀ + h]`. -/
theorem mem_pullbackClosedBall_of_maxScaledFieldNorm_le
    (hh : 0 ≤ h) (hΔ : 0 < Δ) (hγ : IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + h)) γ)
    (hbdd : BddAbove (scaledFieldNormSet A f t₀ h (pullbackClosedBall A x₀ Δ)))
    (hmax : maxScaledFieldNorm A f t₀ h (pullbackClosedBall A x₀ Δ) ≤ Δ)
    (ht : t ∈ Icc t₀ (t₀ + h)) : γ t ∈ pullbackClosedBall A x₀ Δ :=
  mem_pullbackClosedBall_of_bloating_bound hh hΔ hγ
    ((maxScaledFieldNorm_le_iff A f t₀ hh (pullbackClosedBall_nonempty A x₀ hΔ.le) hbdd).mp hmax)
    ht

/-- Compact-continuous form of the basic continuous-time flow bloating lemma for `e : E ≃L[ℝ] F`
and `[ProperSpace F]`. -/
theorem mem_pullbackClosedBall_of_isCompact_continuousOn {e : E ≃L[ℝ] F} [ProperSpace F]
    (hh : 0 ≤ h) (hΔ : 0 < Δ) (hγ : IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + h)) γ)
    (hf_cont : ContinuousOn (uncurry f)
      (Icc t₀ (t₀ + h) ×ˢ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ))
    (hmax : maxScaledFieldNorm (e : E →L[ℝ] F) f t₀ h
      (pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ) ≤ Δ)
    (ht : t ∈ Icc t₀ (t₀ + h)) : γ t ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ :=
  mem_pullbackClosedBall_of_maxScaledFieldNorm_le hh hΔ hγ
    (bddAbove_scaledFieldNormSet_of_continuousOn (e : E →L[ℝ] F)
      (isCompact_pullbackClosedBall e x₀ Δ) hf_cont) hmax ht

/-- Forward flow bloating theorem (relative ball) on `[t₀, t₀ + h]`. -/
theorem mem_pullbackClosedBall_sub_of_forward_bloating
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc t₀ (t₀ + h)) γ)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ₀, ∀ s ∈ Icc 0 h, δ₀ + ‖A (h • f (t₀ + s) x)‖ ≤ Δ₀)
    (ht : t ∈ Icc t₀ (t₀ + h)) : γ t ∈ pullbackClosedBall A xBar (Δ₀ - δ₀) :=
  mem_pullbackClosedBall_of_bloating_bound hh (sub_pos.mpr hδΔ) hγ
    (fun x hx s hs ↦ by linarith [hbound x (pullbackClosedBall_subset_of_mem hxBar hx) s hs]) ht

/-- Forward flow bloating theorem (outer ball) on `[t₀, t₀ + h]`. -/
theorem mem_pullbackClosedBall_of_forward_bloating
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc t₀ (t₀ + h)) γ)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ₀, ∀ s ∈ Icc 0 h, δ₀ + ‖A (h • f (t₀ + s) x)‖ ≤ Δ₀)
    (ht : t ∈ Icc t₀ (t₀ + h)) : γ t ∈ pullbackClosedBall A x₀ Δ₀ :=
  pullbackClosedBall_subset_of_mem hxBar
    (mem_pullbackClosedBall_sub_of_forward_bloating hh hδΔ hxBar hγ hbound ht)

/-- Supremum form of forward flow bloating into `B_A(x₀, Δ₀)`. -/
theorem mem_pullbackClosedBall_of_maxScaledFieldNorm_forward
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc t₀ (t₀ + h)) γ)
    (hbdd : BddAbove (scaledFieldNormSet A f t₀ h (pullbackClosedBall A x₀ Δ₀)))
    (hmax : maxScaledFieldNorm A f t₀ h (pullbackClosedBall A x₀ Δ₀) ≤ Δ₀ - δ₀)
    (ht : t ∈ Icc t₀ (t₀ + h)) : γ t ∈ pullbackClosedBall A x₀ Δ₀ := by
  have hΔ₀ : 0 ≤ Δ₀ := ((pullbackDist_nonneg A x₀ xBar).trans hxBar).trans hδΔ.le
  have hbound := (maxScaledFieldNorm_le_iff A f t₀ hh
    (pullbackClosedBall_nonempty A x₀ hΔ₀) hbdd).mp hmax
  exact mem_pullbackClosedBall_of_forward_bloating hh hδΔ hxBar hγ
    (fun x hx s hs ↦ by linarith [hbound x hx s hs]) ht

/-- Compact-continuous form of forward flow bloating for `e : E ≃L[ℝ] F` and `[ProperSpace F]`. -/
theorem mem_pullbackClosedBall_of_forward_bloating_compact {e : E ≃L[ℝ] F} [ProperSpace F]
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ δ₀)
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc t₀ (t₀ + h)) γ)
    (hf_cont : ContinuousOn (uncurry f)
      (Icc t₀ (t₀ + h) ×ˢ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀))
    (hmax : maxScaledFieldNorm (e : E →L[ℝ] F) f t₀ h
      (pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀) ≤ Δ₀ - δ₀)
    (ht : t ∈ Icc t₀ (t₀ + h)) :
    γ t ∈ pullbackClosedBall (e : E →L[ℝ] F) xBar (Δ₀ - δ₀) ∧
      γ t ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀ := by
  have hΔ₀ : 0 ≤ Δ₀ := ((pullbackDist_nonneg (e : E →L[ℝ] F) x₀ xBar).trans hxBar).trans hδΔ.le
  have hbound := (maxScaledFieldNorm_le_iff (e : E →L[ℝ] F) f t₀ hh
    (pullbackClosedBall_nonempty (e : E →L[ℝ] F) x₀ hΔ₀)
    (bddAbove_scaledFieldNormSet_of_continuousOn (e : E →L[ℝ] F)
      (isCompact_pullbackClosedBall e x₀ Δ₀) hf_cont)).mp hmax
  have hsub := mem_pullbackClosedBall_sub_of_forward_bloating hh hδΔ hxBar hγ
    (fun x hx s hs ↦ by linarith [hbound x hx s hs]) ht
  exact ⟨hsub, pullbackClosedBall_subset_of_mem hxBar hsub⟩

/-- Forward pullback-ball flow bloating for `TauCeti.timeDependentFlow` on `[t₀, t₀ + h]`. -/
theorem mem_pullbackClosedBall_timeDependentFlow_forward [CompleteSpace E]
    (v : ℝ → E → E) {K : ℝ≥0} (hv : LipschitzWith K (TauCeti.timeDependentSuspension v))
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ₀, ∀ s ∈ Icc 0 h, δ₀ + ‖A (h • v (t₀ + s) x)‖ ≤ Δ₀)
    (ht : t ∈ Icc t₀ (t₀ + h)) :
    TauCeti.timeDependentFlow v hv t₀ t xBar ∈ pullbackClosedBall A xBar (Δ₀ - δ₀) ∧
      TauCeti.timeDependentFlow v hv t₀ t xBar ∈ pullbackClosedBall A x₀ Δ₀ := by
  have hsub := mem_pullbackClosedBall_sub_of_forward_bloating hh hδΔ hxBar
    (isCauchySolutionOn_timeDependentFlow v hv t₀ xBar (Icc t₀ (t₀ + h))) hbound ht
  exact ⟨hsub, pullbackClosedBall_subset_of_mem hxBar hsub⟩

/-- Time-reversal symmetry of `ODE.IsCauchySolutionOn` via `HasDerivWithinAt.scomp`. -/
theorem isCauchySolutionOn_timeReversed
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc (t₀ - h) t₀) γ) :
    IsCauchySolutionOn (timeReversedField f t₀) t₀ xBar (Icc t₀ (t₀ + h))
      (timeReversedTrajectory γ t₀) := by
  have hmaps : MapsTo (fun τ : ℝ ↦ 2 * t₀ - τ) (Icc t₀ (t₀ + h)) (Icc (t₀ - h) t₀) :=
    fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  refine ⟨by rw [timeReversedTrajectory_def, show 2 * t₀ - t₀ = t₀ by ring, hγ.init_eq],
    hγ.continuousOn.comp (continuous_const.sub continuous_id).continuousOn hmaps, fun τ hτ ↦ ?_⟩
  have hd := (hγ.hasDerivWithinAt (hmaps hτ)).scomp τ
    ((hasDerivWithinAt_id τ (Icc t₀ (t₀ + h))).const_sub (2 * t₀)) hmaps
  rwa [neg_one_smul] at hd

/-- Backward flow bloating theorem (relative ball) on `[t₀ - h, t₀]`. -/
theorem mem_pullbackClosedBall_sub_of_backward_bloating
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc (t₀ - h) t₀) γ)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ₀, ∀ s ∈ Icc 0 h, δ₀ + ‖A (h • f (t₀ - s) x)‖ ≤ Δ₀)
    (ht : t ∈ Icc (t₀ - h) t₀) : γ t ∈ pullbackClosedBall A xBar (Δ₀ - δ₀) := by
  have hres := mem_pullbackClosedBall_sub_of_forward_bloating hh hδΔ hxBar
    (isCauchySolutionOn_timeReversed hγ)
    (fun x hx s hs ↦ by rw [norm_map_smul_timeReversedField]; exact hbound x hx s hs)
    (t := 2 * t₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa only [timeReversedTrajectory_def, show 2 * t₀ - (2 * t₀ - t) = t by ring] using hres

/-- Backward flow bloating theorem (outer ball) on `[t₀ - h, t₀]`. -/
theorem mem_pullbackClosedBall_of_backward_bloating
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc (t₀ - h) t₀) γ)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ₀, ∀ s ∈ Icc 0 h, δ₀ + ‖A (h • f (t₀ - s) x)‖ ≤ Δ₀)
    (ht : t ∈ Icc (t₀ - h) t₀) : γ t ∈ pullbackClosedBall A x₀ Δ₀ :=
  pullbackClosedBall_subset_of_mem hxBar
    (mem_pullbackClosedBall_sub_of_backward_bloating hh hδΔ hxBar hγ hbound ht)

/-- Supremum form of backward flow bloating on `[t₀ - h, t₀]`. -/
theorem mem_pullbackClosedBall_of_maxScaledFieldNorm_backward
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc (t₀ - h) t₀) γ)
    (hbdd : BddAbove (scaledFieldNormSet A (timeReversedField f t₀) t₀ h
      (pullbackClosedBall A x₀ Δ₀)))
    (hmax : maxScaledFieldNorm A (timeReversedField f t₀) t₀ h
      (pullbackClosedBall A x₀ Δ₀) ≤ Δ₀ - δ₀)
    (ht : t ∈ Icc (t₀ - h) t₀) : γ t ∈ pullbackClosedBall A x₀ Δ₀ := by
  have hΔ₀ : 0 ≤ Δ₀ := ((pullbackDist_nonneg A x₀ xBar).trans hxBar).trans hδΔ.le
  have hbound := (maxScaledFieldNorm_le_iff A (timeReversedField f t₀) t₀ hh
    (pullbackClosedBall_nonempty A x₀ hΔ₀) hbdd).mp hmax
  refine mem_pullbackClosedBall_of_backward_bloating hh hδΔ hxBar hγ (fun x hx s hs ↦ ?_) ht
  have hpt := hbound x hx s hs; rw [norm_map_smul_timeReversedField] at hpt; linarith

/-- Compact-continuous form of backward flow bloating for `e : E ≃L[ℝ] F` and `[ProperSpace F]`. -/
theorem mem_pullbackClosedBall_of_backward_bloating_compact {e : E ≃L[ℝ] F} [ProperSpace F]
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ δ₀)
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc (t₀ - h) t₀) γ)
    (hf_cont : ContinuousOn (uncurry f)
      (Icc (t₀ - h) t₀ ×ˢ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀))
    (hmax : maxScaledFieldNorm (e : E →L[ℝ] F) (timeReversedField f t₀) t₀ h
      (pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀) ≤ Δ₀ - δ₀)
    (ht : t ∈ Icc (t₀ - h) t₀) : γ t ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀ :=
  mem_pullbackClosedBall_of_maxScaledFieldNorm_backward hh hδΔ hxBar hγ
    (bddAbove_scaledFieldNormSet_of_continuousOn (e : E →L[ℝ] F)
      (isCompact_pullbackClosedBall e x₀ Δ₀) (continuousOn_uncurry_timeReversedField hf_cont))
    hmax ht

/-- Bilateral autonomous flow bloating theorem (relative ball) on `[t₀ - h, t₀ + h]`. -/
theorem mem_pullbackClosedBall_sub_of_autonomous_bloating
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hγ : IsCauchySolutionOn (fun _ ↦ g) t₀ xBar (Icc (t₀ - h) (t₀ + h)) γ)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ₀, δ₀ + ‖A (h • g x)‖ ≤ Δ₀)
    (ht : t ∈ Icc (t₀ - h) (t₀ + h)) : γ t ∈ pullbackClosedBall A xBar (Δ₀ - δ₀) := by
  rcases le_total t t₀ with ht_le | ht_ge
  · exact mem_pullbackClosedBall_sub_of_backward_bloating hh hδΔ hxBar
      (isCauchySolutionOn_mono hγ (Icc_subset_Icc_right (le_add_of_nonneg_right hh)))
      (fun x hx _ _ ↦ hbound x hx) ⟨ht.1, ht_le⟩
  · exact mem_pullbackClosedBall_sub_of_forward_bloating hh hδΔ hxBar
      (isCauchySolutionOn_mono hγ (Icc_subset_Icc_left (sub_le_self t₀ hh)))
      (fun x hx _ _ ↦ hbound x hx) ⟨ht_ge, ht.2⟩

/-- Bilateral autonomous flow bloating theorem (outer ball) on `[t₀ - h, t₀ + h]`. -/
theorem mem_pullbackClosedBall_of_autonomous_bloating
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hγ : IsCauchySolutionOn (fun _ ↦ g) t₀ xBar (Icc (t₀ - h) (t₀ + h)) γ)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ₀, δ₀ + ‖A (h • g x)‖ ≤ Δ₀)
    (ht : t ∈ Icc (t₀ - h) (t₀ + h)) : γ t ∈ pullbackClosedBall A x₀ Δ₀ :=
  pullbackClosedBall_subset_of_mem hxBar
    (mem_pullbackClosedBall_sub_of_autonomous_bloating hh hδΔ hxBar hγ hbound ht)

/-- Supremum form of bilateral autonomous flow bloating on `[t₀ - h, t₀ + h]`. -/
theorem mem_pullbackClosedBall_of_maxScaledFieldNorm_autonomous
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀)
    (hγ : IsCauchySolutionOn (fun _ ↦ g) t₀ xBar (Icc (t₀ - h) (t₀ + h)) γ)
    (hbdd : BddAbove (scaledFieldNormSet A (fun _ ↦ g) t₀ h (pullbackClosedBall A x₀ Δ₀)))
    (hmax : maxScaledFieldNorm A (fun _ ↦ g) t₀ h (pullbackClosedBall A x₀ Δ₀) ≤ Δ₀ - δ₀)
    (ht : t ∈ Icc (t₀ - h) (t₀ + h)) : γ t ∈ pullbackClosedBall A x₀ Δ₀ := by
  have hΔ₀ : 0 ≤ Δ₀ := ((pullbackDist_nonneg A x₀ xBar).trans hxBar).trans hδΔ.le
  have hbound := (maxScaledFieldNorm_le_iff A (fun _ ↦ g) t₀ hh
    (pullbackClosedBall_nonempty A x₀ hΔ₀) hbdd).mp hmax
  exact mem_pullbackClosedBall_of_autonomous_bloating hh hδΔ hxBar hγ
    (fun x hx ↦ by linarith [hbound x hx 0 ⟨le_rfl, hh⟩]) ht

/-- Compact-continuous form of bilateral autonomous flow bloating. -/
theorem mem_pullbackClosedBall_of_autonomous_bloating_compact {e : E ≃L[ℝ] F} [ProperSpace F]
    (hh : 0 ≤ h) (hδΔ : δ₀ < Δ₀) (hxBar : xBar ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ δ₀)
    (hγ : IsCauchySolutionOn (fun _ ↦ g) t₀ xBar (Icc (t₀ - h) (t₀ + h)) γ)
    (hg_cont : ContinuousOn g (pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀))
    (hmax : maxScaledFieldNorm (e : E →L[ℝ] F) (fun _ ↦ g) t₀ h
      (pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀) ≤ Δ₀ - δ₀)
    (ht : t ∈ Icc (t₀ - h) (t₀ + h)) : γ t ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀ :=
  mem_pullbackClosedBall_of_maxScaledFieldNorm_autonomous hh hδΔ hxBar hγ
    (bddAbove_scaledFieldNormSet_of_continuousOn (e : E →L[ℝ] F)
      (isCompact_pullbackClosedBall e x₀ Δ₀) (hg_cont.comp continuousOn_snd fun _ hp ↦ hp.2))
    hmax ht

/-- Non-vacuity and sharpness witnesses for autonomous bloating on any nontrivial space. -/
theorem exists_pullbackClosedBall_autonomous_bloating_and_exit [Nontrivial E] (t₀ : ℝ) (x₀ : E) :
    ∃ (g₁ g₂ : E → E) (xBar : E) (γ₁ γ₂ : ℝ → E),
      xBar ∈ pullbackClosedBall (ContinuousLinearMap.id ℝ E) x₀ 1 ∧
      IsCauchySolutionOn (fun _ ↦ g₁) t₀ xBar (Icc (t₀ - 1) (t₀ + 1)) γ₁ ∧
      (∀ t ∈ Icc (t₀ - 1) (t₀ + 1),
        γ₁ t ∈ pullbackClosedBall (ContinuousLinearMap.id ℝ E) xBar 2 ∧
        γ₁ t ∈ pullbackClosedBall (ContinuousLinearMap.id ℝ E) x₀ 3) ∧
      IsCauchySolutionOn (fun _ ↦ g₂) t₀ x₀ (Icc t₀ (t₀ + 1)) γ₂ ∧
      γ₂ (t₀ + 1) ∉ pullbackClosedBall (ContinuousLinearMap.id ℝ E) x₀ 2 := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let u : E := (1 / ‖e‖) • e
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr he]
  let xBar : E := x₀ + u
  have hxBar : xBar ∈ pullbackClosedBall (ContinuousLinearMap.id ℝ E) x₀ 1 := by
    rw [mem_pullbackClosedBall_iff, pullbackDist_id, dist_eq_norm]; simp [xBar, hu_norm]
  have hγ₁ := isCauchySolutionOn_constField_affine u xBar t₀ (Icc (t₀ - 1) (t₀ + 1))
  have hγ₂ := isCauchySolutionOn_constField_affine ((3 : ℝ) • u) x₀ t₀ (Icc t₀ (t₀ + 1))
  refine ⟨fun _ ↦ u, fun _ ↦ (3 : ℝ) • u, xBar, _, _, hxBar, hγ₁, fun t ht ↦ ?_, hγ₂, ?_⟩
  · have hsub := mem_pullbackClosedBall_sub_of_autonomous_bloating zero_le_one
      (by norm_num : (1 : ℝ) < 3) hxBar hγ₁ (fun _ _ ↦ by
        simp only [ContinuousLinearMap.id_apply, one_smul]; linarith [hu_norm]) ht
    exact ⟨by rwa [show (3 : ℝ) - 1 = 2 by norm_num] at hsub,
      pullbackClosedBall_subset_of_mem hxBar hsub⟩
  · rw [mem_pullbackClosedBall_iff, pullbackDist_id, dist_eq_norm, not_le,
      add_sub_cancel_left, one_smul, sub_add_cancel_left, norm_neg, norm_smul, hu_norm]
    norm_num

/-- Sharpness of `0 < Δ` in `ODE.mem_pullbackClosedBall_of_bloating_bound` (and of the Lipschitz
assumption in `ODE.mem_pullbackClosedBall_of_bloating_bound_of_lipschitz`) at `Δ = 0`. -/
theorem exists_zero_radius_bloating_exit :
    ∃ (f : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      IsCauchySolutionOn f 0 0 (Icc 0 1) γ ∧
      (∀ x ∈ pullbackClosedBall (ContinuousLinearMap.id ℝ ℝ) 0 0, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖ContinuousLinearMap.id ℝ ℝ ((1 : ℝ) • f (0 + s) x)‖ ≤ 0) ∧
      γ 1 ∉ pullbackClosedBall (ContinuousLinearMap.id ℝ ℝ) 0 0 := by
  let f : ℝ → ℝ → ℝ := fun _ x ↦ 2 * Real.sqrt (max x 0)
  refine ⟨f, fun t ↦ t ^ 2, ⟨by simp, (continuous_pow 2).continuousOn, fun t ht ↦ ?_⟩, ?_, ?_⟩
  · dsimp only [f]; rw [max_eq_left (sq_nonneg t), Real.sqrt_sq ht.1]
    simpa using (hasDerivAt_pow 2 t).hasDerivWithinAt (s := Icc 0 1)
  · intro x hx s _
    rw [mem_pullbackClosedBall_iff, pullbackDist_id, Real.dist_eq, zero_sub, abs_neg] at hx
    simp [f, abs_nonpos_iff.mp hx]
  · simp [pullbackClosedBall_id]

end FlowBloating

/-! ## Cauchy–Peano Pullback-Ball Existence and Lipschitz Boundary Invariance -/

section FlowBloatingLipschitzAndExistence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {t₀ : ℝ} {x₀ xBar : E} {h Δ δ₀ Δ₀ t : ℝ} {K : ℝ≥0} {u : Set E} {γ : ℝ → E}

/-- Equilibrium invariance on `[t₀, t₀ + h]` for locally Lipschitz vector fields: if `f t` is
`K`-Lipschitz on `u ∈ 𝓝 x₀` and vanishes at `x₀` on `[t₀, t₀ + h)`, then any
`IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + h)) γ` equals `x₀` on `[t₀, t₀ + h]`. -/
theorem eqOn_const_of_isCauchySolutionOn_of_lipschitzOnWith (hh : 0 ≤ h) (hu : u ∈ 𝓝 x₀)
    (hf_lip : ∀ t ∈ Ico t₀ (t₀ + h), LipschitzOnWith K (f t) u)
    (hf_zero : ∀ t ∈ Ico t₀ (t₀ + h), f t x₀ = 0)
    (hγ : IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + h)) γ) :
    EqOn γ (fun _ ↦ x₀) (Icc t₀ (t₀ + h)) := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · intro t ht; rw [le_antisymm (by linarith [ht.2]) ht.1, hγ.init_eq]
  · obtain ⟨ε, hε, hball_u⟩ := Metric.mem_nhds_iff.mp hu
    let r : ℝ := ε / 2
    have hr : 0 < r := half_pos hε
    have hclosed_u : closedBall x₀ r ⊆ u := (closedBall_subset_ball (half_lt_self hε)).trans hball_u
    have huniq_on : ∀ b ≤ t₀ + h, (∀ t ∈ Icc t₀ b, γ t ∈ closedBall x₀ r) →
        EqOn γ (fun _ ↦ x₀) (Icc t₀ b) := fun b hb_le hb_ball ↦
      ODE_solution_unique_of_mem_Icc_right (K := K) (s := fun _ ↦ u)
        (fun t ht ↦ hf_lip t (Ico_subset_Ico_right hb_le ht))
        (hγ.continuousOn.mono (Icc_subset_Icc_right hb_le))
        (fun t ht ↦ ((hγ.hasDerivWithinAt
          (Icc_subset_Icc_right hb_le (Ico_subset_Icc_self ht))).mono
            (Icc_subset_Icc_right hb_le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
        (fun t ht ↦ hclosed_u (hb_ball t (Ico_subset_Icc_self ht))) continuousOn_const
        (fun t ht ↦ (hf_zero t (Ico_subset_Ico_right hb_le ht)).symm ▸
          hasDerivWithinAt_const t (Ici t) x₀)
        (fun _ _ ↦ hclosed_u (mem_closedBall_self hr.le)) hγ.init_eq
    by_cases hex : ∃ t ∈ Icc t₀ (t₀ + h), r < dist (γ t) x₀
    · have hφ_cont : ContinuousOn (fun t ↦ dist (γ t) x₀) (Icc t₀ (t₀ + h)) :=
        continuous_dist.comp_continuousOn (hγ.continuousOn.prodMk continuousOn_const)
      obtain ⟨tStar, htStar_Ioo, hdist_eq, hle_Icc⟩ := exists_firstExitTime hφ_cont
        (by simpa only [hγ.init_eq, dist_self] using hr) hex
      have hcontr := huniq_on tStar htStar_Ioo.2.le
        (fun t ht ↦ mem_closedBall.mpr (hle_Icc t ht)) ⟨htStar_Ioo.1.le, le_rfl⟩
      rw [hcontr, dist_self] at hdist_eq; linarith [hr, hdist_eq]
    · push Not at hex
      exact huniq_on (t₀ + h) le_rfl fun t ht ↦ mem_closedBall.mpr (hex t ht)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Cauchy–Peano local existence in a pullback closed ball**: given `e : E ≃L[ℝ] F` with
`[ProperSpace F]`, `0 ≤ h`, `0 ≤ Δ`, joint continuity of `uncurry f` on
`[t₀, t₀ + h] ×ˢ B_e(x₀, Δ)`, and `‖e (h • f (t₀ + s) x)‖ ≤ Δ`, there exists a Cauchy
solution `γ` on `[t₀, t₀ + h]` remaining in `B_e(x₀, Δ)`. -/
theorem exists_isCauchySolutionOn_pullbackClosedBall [ProperSpace F] (e : E ≃L[ℝ] F)
    (hh : 0 ≤ h) (hΔ : 0 ≤ Δ)
    (hf_cont : ContinuousOn (uncurry f)
      (Icc t₀ (t₀ + h) ×ˢ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ))
    (hbound : ∀ x ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ, ∀ s ∈ Icc 0 h,
      ‖e (h • f (t₀ + s) x)‖ ≤ Δ) :
    ∃ γ : ℝ → E, IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + h)) γ ∧
      ∀ t ∈ Icc t₀ (t₀ + h), γ t ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · refine ⟨fun _ ↦ x₀, ⟨rfl, continuousOn_const, fun t ht ↦ ?_⟩,
      fun _ _ ↦ center_mem_pullbackClosedBall hΔ⟩
    rw [le_antisymm (by linarith [ht.2]) ht.1, add_zero, Icc_self]
    exact HasFDerivWithinAt.of_not_accPt
      (by rw [accPt_iff_clusterPt, inf_principal]; simp [ClusterPt])
  · let g : ℝ → F → F := fun t y ↦ e (f t (e.symm y))
    have hmem_e : ∀ y ∈ closedBall (e x₀) Δ,
        e.symm y ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ := fun y hy ↦ by
      rw [mem_pullbackClosedBall_iff, pullbackDist_def, ContinuousLinearEquiv.coe_coe,
        map_sub, e.apply_symm_apply, ← dist_eq_norm, dist_comm]
      exact mem_closedBall.mp hy
    have hg_cont : ContinuousOn (uncurry g) (Icc t₀ (t₀ + h) ×ˢ closedBall (e x₀) Δ) :=
      e.continuous.comp_continuousOn <| hf_cont.comp
        (continuousOn_fst.prodMk (e.symm.continuous.comp_continuousOn continuousOn_snd))
        fun _ hp ↦ ⟨hp.1, hmem_e _ hp.2⟩
    have hg_bound : ∀ t ∈ Icc t₀ (t₀ + h), ∀ y ∈ closedBall (e x₀) Δ, ‖g t y‖ ≤ Δ / h := by
      intro t ht y hy
      have hb := hbound (e.symm y) (hmem_e y hy) (t - t₀)
        ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
      rw [add_sub_cancel, map_smul, norm_smul, Real.norm_of_nonneg hh_pos.le] at hb
      exact (le_div_iff₀ hh_pos).mpr (by rwa [mul_comm])
    have hmul : (Δ / h) * max (t₀ + h - t₀) (t₀ - t₀) ≤ Δ := by
      rw [add_sub_cancel_left, sub_self, max_eq_left hh_pos.le, div_mul_cancel₀ Δ hh_pos.ne']
    obtain ⟨β, hβ_cont, hβ_init, hβ_ball, hβ_deriv⟩ :=
      exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn ⟨le_rfl, by linarith⟩ hΔ
        (div_nonneg hΔ hh_pos.le) hmul hg_cont hg_bound
    refine ⟨fun t ↦ e.symm (β t), ⟨by dsimp; rw [hβ_init, e.symm_apply_apply],
      e.symm.continuous.comp_continuousOn hβ_cont.continuousOn, fun t ht ↦ ?_⟩,
      fun t ht ↦ hmem_e (β t) (hβ_ball t ht)⟩
    simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, g, e.symm_apply_apply] using
      (e.symm : F →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt t (hβ_deriv t ht)

/-- Forward Cauchy–Peano local existence in pullback closed balls for `δ₀ ≤ Δ₀`. -/
theorem exists_isCauchySolutionOn_pullbackClosedBall_forward [ProperSpace F] (e : E ≃L[ℝ] F)
    (hh : 0 ≤ h) (hδΔ : δ₀ ≤ Δ₀) (hxBar : xBar ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ δ₀)
    (hf_cont : ContinuousOn (uncurry f)
      (Icc t₀ (t₀ + h) ×ˢ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀))
    (hbound : ∀ x ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀, ∀ s ∈ Icc 0 h,
      δ₀ + ‖e (h • f (t₀ + s) x)‖ ≤ Δ₀) :
    ∃ γ : ℝ → E, IsCauchySolutionOn f t₀ xBar (Icc t₀ (t₀ + h)) γ ∧
      ∀ t ∈ Icc t₀ (t₀ + h),
        γ t ∈ pullbackClosedBall (e : E →L[ℝ] F) xBar (Δ₀ - δ₀) ∧
        γ t ∈ pullbackClosedBall (e : E →L[ℝ] F) x₀ Δ₀ := by
  have hsub := pullbackClosedBall_subset_of_mem hxBar (r₂ := Δ₀)
  obtain ⟨γ, hγ, hγ_ball⟩ := exists_isCauchySolutionOn_pullbackClosedBall e hh (sub_nonneg.mpr hδΔ)
    (hf_cont.mono (prod_subset_prod_right hsub))
    (fun x hx s hs ↦ by linarith [hbound x (hsub hx) s hs])
  exact ⟨γ, hγ, fun t ht ↦ ⟨hγ_ball t ht, hsub (hγ_ball t ht)⟩⟩

/-- Basic flow bloating for `0 ≤ Δ`, extending `ODE.mem_pullbackClosedBall_of_bloating_bound` to
the `Δ = 0` boundary when `A` is injective and `f t` is locally spatially Lipschitz near `x₀`. -/
theorem mem_pullbackClosedBall_of_bloating_bound_of_lipschitz
    {A : E →L[ℝ] F} (hA : Function.Injective A) (hh : 0 ≤ h) (hΔ : 0 ≤ Δ) (hu : u ∈ 𝓝 x₀)
    (hf_lip : ∀ t ∈ Ico t₀ (t₀ + h), LipschitzOnWith K (f t) u)
    (hγ : IsCauchySolutionOn f t₀ x₀ (Icc t₀ (t₀ + h)) γ)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ, ∀ s ∈ Icc 0 h, ‖A (h • f (t₀ + s) x)‖ ≤ Δ)
    (ht : t ∈ Icc t₀ (t₀ + h)) : γ t ∈ pullbackClosedBall A x₀ Δ := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔ_pos
  · rcases eq_or_lt_of_le hh with rfl | hh_pos
    · rw [le_antisymm (by linarith [ht.2]) ht.1, hγ.init_eq]
      exact center_mem_pullbackClosedBall le_rfl
    · have hf_zero : ∀ τ ∈ Ico t₀ (t₀ + h), f τ x₀ = 0 := fun τ hτ ↦ by
        have hb := hbound x₀ (center_mem_pullbackClosedBall le_rfl) (τ - t₀)
          ⟨sub_nonneg.mpr hτ.1, sub_le_iff_le_add'.mpr hτ.2.le⟩
        rw [add_sub_cancel, map_smul, norm_smul, Real.norm_of_nonneg hh_pos.le] at hb
        have hnorm0 : ‖A (f τ x₀)‖ = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right hb hh_pos) (norm_nonneg _)
        exact hA ((norm_eq_zero.mp hnorm0).trans A.map_zero.symm)
      rw [eqOn_const_of_isCauchySolutionOn_of_lipschitzOnWith hh hu hf_lip hf_zero hγ ht]
      exact center_mem_pullbackClosedBall le_rfl
  · exact mem_pullbackClosedBall_of_bloating_bound hh hΔ_pos hγ hbound ht

/-- Forward flow bloating for `δ₀ ≤ Δ₀`, extending forward pullback-ball invariance to
`δ₀ = Δ₀` when `A` is injective and `f t` is locally spatially Lipschitz near `xBar`. -/
theorem mem_pullbackClosedBall_of_forward_bloating_of_lipschitz
    {A : E →L[ℝ] F} (hA : Function.Injective A) (hh : 0 ≤ h) (hδΔ : δ₀ ≤ Δ₀)
    (hxBar : xBar ∈ pullbackClosedBall A x₀ δ₀) (hu : u ∈ 𝓝 xBar)
    (hf_lip : ∀ t ∈ Ico t₀ (t₀ + h), LipschitzOnWith K (f t) u)
    (hγ : IsCauchySolutionOn f t₀ xBar (Icc t₀ (t₀ + h)) γ)
    (hbound : ∀ x ∈ pullbackClosedBall A x₀ Δ₀, ∀ s ∈ Icc 0 h, δ₀ + ‖A (h • f (t₀ + s) x)‖ ≤ Δ₀)
    (ht : t ∈ Icc t₀ (t₀ + h)) :
    γ t ∈ pullbackClosedBall A xBar (Δ₀ - δ₀) ∧ γ t ∈ pullbackClosedBall A x₀ Δ₀ := by
  have hsub := mem_pullbackClosedBall_of_bloating_bound_of_lipschitz hA hh (sub_nonneg.mpr hδΔ) hu
    hf_lip hγ
    (fun x hx s hs ↦ by linarith [hbound x (pullbackClosedBall_subset_of_mem hxBar hx) s hs]) ht
  exact ⟨hsub, pullbackClosedBall_subset_of_mem hxBar hsub⟩

end FlowBloatingLipschitzAndExistence

/-! ## `[Nontrivial]` Active and Non-Tautology Witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- Positive `[Nontrivial]` flow-bloating witness: there exists a nonzero vector `v : E` such that
the linear trajectory `t ↦ t • v` solves the Cauchy IVP for `fun _ _ ↦ v` at `(0, 0)` on `[0, 1]`
and remains inside `ODE.pullbackClosedBall (ContinuousLinearMap.id ℝ E) 0 ‖v‖` on `[0, 1]`. -/
theorem exists_linear_isCauchySolutionOn_mem_pullbackClosedBall :
    ∃ v : E, v ≠ 0 ∧
      IsCauchySolutionOn (fun _ _ ↦ v) 0 0 (Icc (0 : ℝ) 1) (fun t ↦ t • v) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        t • v ∈ pullbackClosedBall (ContinuousLinearMap.id ℝ E) 0 ‖v‖ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hγ : IsCauchySolutionOn (fun _ _ ↦ v) 0 0 (Icc (0 : ℝ) 1) (fun t ↦ t • v) := by
    simpa only [zero_add, sub_zero] using
      isCauchySolutionOn_constField_affine v 0 0 (Icc (0 : ℝ) 1)
  refine ⟨v, hv, hγ, fun t ht ↦ ?_⟩
  exact mem_pullbackClosedBall_of_bloating_bound (A := ContinuousLinearMap.id ℝ E) (t₀ := 0)
    (h := 1) zero_le_one (norm_pos_iff.mpr hv) (by simpa only [zero_add] using hγ)
    (fun _ _ _ _ ↦ by simp) (by simpa only [zero_add] using ht)

/-- Negative `[Nontrivial]` non-tautology witness for `ODE.IsCauchySolutionOn` and bloating radius
sharpness: there exist a nonzero vector `v : E`, a curve failing
`ODE.IsCauchySolutionOn (fun _ _ ↦ v) 0 0 (Icc 0 1)`, and a time `t ∈ [0, 1]` where `t • v` exits
`ODE.pullbackClosedBall (ContinuousLinearMap.id ℝ E) 0 (‖v‖ / 2)`. -/
theorem exists_not_isCauchySolutionOn_and_exit_half_pullbackClosedBall :
    ∃ (v : E) (γBad : ℝ → E), v ≠ 0 ∧
      ¬ IsCauchySolutionOn (fun _ _ ↦ v) 0 0 (Icc (0 : ℝ) 1) γBad ∧
      ∃ t ∈ Icc (0 : ℝ) 1,
        t • v ∉ pullbackClosedBall (ContinuousLinearMap.id ℝ E) 0 (‖v‖ / 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, fun _ ↦ 0, hv, fun h ↦ hv ?_, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have huniq := (uniqueDiffOn_Icc zero_lt_one).uniqueDiffWithinAt h0
    exact ((h.hasDerivWithinAt h0).derivWithin huniq).symm.trans
      ((hasDerivWithinAt_const (0 : ℝ) _ (0 : E)).derivWithin huniq)
  · rw [mem_pullbackClosedBall_iff, pullbackDist_id, dist_eq_norm, zero_sub, norm_neg, one_smul,
      not_le]
    linarith [norm_pos_iff.mpr hv]

end Witnesses

end ODE
