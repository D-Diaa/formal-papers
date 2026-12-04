module

public import PaperLib.Analysis.ParabolicDirichlet.Defs
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Global Drift-Potential Regularity and Levi's Backward Volterra Seed Kernel

Global coefficient predicate `IsGlobalDriftPot`, shifted Euclidean heat-kernel and Euler Beta
integral helpers, and Levi's backward Volterra seed kernel `leviSeed` (`Z_1`) for penalized
parabolic drift-diffusion operators `∂_t + (1 / 2) Δ_x + ⟨b(t, x), ∇_x⟩ - V(t, x)` on
`ℝ × EuclideanSpace ℝ ι`.

## Main declarations

* `TauCeti.PDE.IsGlobalDriftPot`, `TauCeti.PDE.isGlobalDriftPot_iff`.
* `TauCeti.PDE.heatKernel_convolution_eq_integral_sub`,
  `TauCeti.PDE.integral_heatKernel_mul_heatKernel`,
  `TauCeti.PDE.exists_heatKernel_le_mul_of_norm_ge`,
  `TauCeti.PDE.integral_Ioo_sub_rpow_mul_sub_rpow`,
  `TauCeti.PDE.integral_Ioo_sub_rpow_neg_half`.
* `TauCeti.PDE.leviSeed`, `TauCeti.PDE.leviSeed_of_le`, `TauCeti.PDE.leviSeed_of_lt`,
  `TauCeti.PDE.exists_abs_leviSeed_zero_le`, `TauCeti.PDE.exists_abs_leviSeed_le`,
  `TauCeti.PDE.continuousOn_leviSeed`, `TauCeti.PDE.measurable_leviSeed`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module ProbabilityTheory Real Set
  Topology
open scoped Convolution ContDiff ENNReal NNReal Nat

namespace TauCeti.PDE

/-! ### 1. Global Drift-Potential Regularity Predicate -/

section GlobalDriftPot

/-- Global regularity predicate for a bounded, spatially Lipschitz, temporally `α`-Hölder drift `b`
and a bounded, nonnegative, spatially Lipschitz, temporally `α`-Hölder potential `V` on
`ℝ × EuclideanSpace ℝ ι`. -/
def IsGlobalDriftPot {ι : Type*} [Fintype ι]
    (α M L K_V : ℝ)
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ L ∧ 0 ≤ K_V ∧
    (∀ t x, ‖b t x‖ ≤ M) ∧
    (∀ t x y, ‖b t x - b t y‖ ≤ L * ‖x - y‖) ∧
    (∀ t s x, ‖b t x - b s x‖ ≤ L * |t - s| ^ α) ∧
    (∀ t x, 0 ≤ V t x ∧ V t x ≤ K_V) ∧
    (∀ t x y, |V t x - V t y| ≤ L * ‖x - y‖) ∧
    (∀ t s x, |V t x - V s x| ≤ L * |t - s| ^ α)

/-- Definitional unfolding of `IsGlobalDriftPot`. -/
theorem isGlobalDriftPot_def {ι : Type*} [Fintype ι]
    (α M L K_V : ℝ)
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ) :
    IsGlobalDriftPot α M L K_V b V ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ L ∧ 0 ≤ K_V ∧
        (∀ t x, ‖b t x‖ ≤ M) ∧ (∀ t x y, ‖b t x - b t y‖ ≤ L * ‖x - y‖) ∧
        (∀ t s x, ‖b t x - b s x‖ ≤ L * |t - s| ^ α) ∧ (∀ t x, 0 ≤ V t x ∧ V t x ≤ K_V) ∧
        (∀ t x y, |V t x - V t y| ≤ L * ‖x - y‖) ∧
        (∀ t s x, |V t x - V s x| ≤ L * |t - s| ^ α) :=
  Iff.rfl

/-- Simp characterization of `IsGlobalDriftPot`. -/
@[simp]
theorem isGlobalDriftPot_iff {ι : Type*} [Fintype ι]
    {α M L K_V : ℝ}
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ} :
    IsGlobalDriftPot α M L K_V b V ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ 0 ≤ L ∧ 0 ≤ K_V ∧
        (∀ t x, ‖b t x‖ ≤ M) ∧ (∀ t x y, ‖b t x - b t y‖ ≤ L * ‖x - y‖) ∧
        (∀ t s x, ‖b t x - b s x‖ ≤ L * |t - s| ^ α) ∧ (∀ t x, 0 ≤ V t x ∧ V t x ≤ K_V) ∧
        (∀ t x y, |V t x - V t y| ≤ L * ‖x - y‖) ∧
        (∀ t s x, |V t x - V s x| ≤ L * |t - s| ^ α) :=
  Iff.rfl

section Projections

variable {ι : Type*} [Fintype ι] {α M L K_V : ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {V : ℝ → EuclideanSpace ℝ ι → ℝ}

/-- Positivity `0 < α` from `IsGlobalDriftPot`. -/
theorem IsGlobalDriftPot.alpha_pos (h : IsGlobalDriftPot α M L K_V b V) : 0 < α := h.1

/-- Upper bound `α ≤ 1` from `IsGlobalDriftPot`. -/
theorem IsGlobalDriftPot.alpha_le_one (h : IsGlobalDriftPot α M L K_V b V) : α ≤ 1 := h.2.1

/-- Nonnegativity `0 ≤ M` from `IsGlobalDriftPot`. -/
theorem IsGlobalDriftPot.drift_bound_nonneg (h : IsGlobalDriftPot α M L K_V b V) : 0 ≤ M :=
  h.2.2.1

/-- Nonnegativity `0 ≤ L` from `IsGlobalDriftPot`. -/
theorem IsGlobalDriftPot.lip_nonneg (h : IsGlobalDriftPot α M L K_V b V) : 0 ≤ L := h.2.2.2.1

/-- Nonnegativity `0 ≤ K_V` from `IsGlobalDriftPot`. -/
theorem IsGlobalDriftPot.pot_bound_nonneg (h : IsGlobalDriftPot α M L K_V b V) : 0 ≤ K_V :=
  h.2.2.2.2.1

/-- Uniform drift bound `‖b t x‖ ≤ M`. -/
theorem IsGlobalDriftPot.norm_drift_le (h : IsGlobalDriftPot α M L K_V b V)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : ‖b t x‖ ≤ M := h.2.2.2.2.2.1 t x

/-- Spatial Lipschitz bound on `b`. -/
theorem IsGlobalDriftPot.norm_drift_sub_space_le (h : IsGlobalDriftPot α M L K_V b V)
    (t : ℝ) (x y : EuclideanSpace ℝ ι) : ‖b t x - b t y‖ ≤ L * ‖x - y‖ :=
  h.2.2.2.2.2.2.1 t x y

/-- Temporal `α`-Hölder bound on `b`. -/
theorem IsGlobalDriftPot.norm_drift_sub_time_le (h : IsGlobalDriftPot α M L K_V b V)
    (t s : ℝ) (x : EuclideanSpace ℝ ι) : ‖b t x - b s x‖ ≤ L * |t - s| ^ α :=
  h.2.2.2.2.2.2.2.1 t s x

/-- Pointwise nonnegativity `0 ≤ V t x`. -/
theorem IsGlobalDriftPot.pot_nonneg (h : IsGlobalDriftPot α M L K_V b V)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : 0 ≤ V t x := (h.2.2.2.2.2.2.2.2.1 t x).1

/-- Pointwise upper bound `V t x ≤ K_V`. -/
theorem IsGlobalDriftPot.pot_le (h : IsGlobalDriftPot α M L K_V b V)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : V t x ≤ K_V := (h.2.2.2.2.2.2.2.2.1 t x).2

/-- Pointwise absolute-value bound `|V t x| ≤ K_V`. -/
theorem IsGlobalDriftPot.abs_pot_le (h : IsGlobalDriftPot α M L K_V b V)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : |V t x| ≤ K_V := by
  rw [abs_of_nonneg (h.pot_nonneg t x)]
  exact h.pot_le t x

/-- Spatial Lipschitz bound on `V`. -/
theorem IsGlobalDriftPot.abs_pot_sub_space_le (h : IsGlobalDriftPot α M L K_V b V)
    (t : ℝ) (x y : EuclideanSpace ℝ ι) : |V t x - V t y| ≤ L * ‖x - y‖ :=
  h.2.2.2.2.2.2.2.2.2.1 t x y

/-- Temporal `α`-Hölder bound on `V`. -/
theorem IsGlobalDriftPot.abs_pot_sub_time_le (h : IsGlobalDriftPot α M L K_V b V)
    (t s : ℝ) (x : EuclideanSpace ℝ ι) : |V t x - V s x| ≤ L * |t - s| ^ α :=
  h.2.2.2.2.2.2.2.2.2.2 t s x

/-- Restricting a global drift-potential pair to any domain `Q` yields `IsParabolicDriftOn`. -/
theorem IsGlobalDriftPot.isParabolicDriftOn (h : IsGlobalDriftPot α M L K_V b V)
    (Q : Set (ℝ × EuclideanSpace ℝ ι)) : IsParabolicDriftOn Q α M L b := by
  rw [isParabolicDriftOn_iff]
  exact ⟨h.alpha_pos, h.alpha_le_one, h.drift_bound_nonneg, h.lip_nonneg,
    fun _ _ _ ↦ h.norm_drift_le _ _,
    fun _ _ _ _ _ ↦ h.norm_drift_sub_space_le _ _ _,
    fun _ _ _ _ _ ↦ h.norm_drift_sub_time_le _ _ _⟩

private theorem continuous_uncurry_of_lip_holder {F : Type*} [SeminormedAddCommGroup F]
    (hα : 0 < α) (hL : 0 ≤ L) {f : ℝ → EuclideanSpace ℝ ι → F}
    (hsp : ∀ t x y, ‖f t x - f t y‖ ≤ L * ‖x - y‖)
    (htm : ∀ t s x, ‖f t x - f s x‖ ≤ L * |t - s| ^ α) :
    Continuous (Function.uncurry f) := by
  rw [Metric.continuous_iff]
  intro ⟨t₀, x₀⟩ ε hε
  have hL1 : 0 < L + 1 := by linarith
  set η : ℝ := ε / (2 * (L + 1))
  have hη : 0 < η := div_pos hε (by positivity)
  refine ⟨min η (η ^ (1 / α)), lt_min hη (rpow_pos_of_pos hη _), fun ⟨t, x⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have ht : |t - t₀| < η ^ (1 / α) := hdist.1.trans_le (min_le_right _ _)
  have hx : ‖x - x₀‖ < η := by
    rw [← dist_eq_norm]
    exact hdist.2.trans_le (min_le_left _ _)
  have ht_pow : |t - t₀| ^ α ≤ η := by
    calc |t - t₀| ^ α ≤ (η ^ (1 / α)) ^ α := rpow_le_rpow (abs_nonneg _) ht.le hα.le
      _ = η := by rw [← rpow_mul hη.le, one_div_mul_cancel hα.ne', rpow_one]
  have h1 : L * ‖x - x₀‖ < (L + 1) * η := by nlinarith [norm_nonneg (x - x₀), hη, hx, hL]
  have h2 : L * |t - t₀| ^ α ≤ (L + 1) * η := by
    nlinarith [rpow_nonneg (abs_nonneg (t - t₀)) α, ht_pow, hL]
  rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, dist_eq_norm]
  calc ‖f t x - f t₀ x₀‖
      ≤ ‖f t x - f t x₀‖ + ‖f t x₀ - f t₀ x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * ‖x - x₀‖ + L * |t - t₀| ^ α := add_le_add (hsp t x x₀) (htm t t₀ x₀)
    _ < (L + 1) * η + (L + 1) * η := by linarith
    _ = ε := by
        simp only [η]
        field_simp [hL1.ne']
        ring

/-- Joint continuity of `(t, x) ↦ b t x` under `IsGlobalDriftPot`. -/
theorem IsGlobalDriftPot.continuous_drift (h : IsGlobalDriftPot α M L K_V b V) :
    Continuous (Function.uncurry b) :=
  continuous_uncurry_of_lip_holder h.alpha_pos h.lip_nonneg
    h.norm_drift_sub_space_le h.norm_drift_sub_time_le

/-- Joint continuity of `(t, x) ↦ V t x` under `IsGlobalDriftPot`. -/
theorem IsGlobalDriftPot.continuous_pot (h : IsGlobalDriftPot α M L K_V b V) :
    Continuous (Function.uncurry V) :=
  continuous_uncurry_of_lip_holder h.alpha_pos h.lip_nonneg
    (fun t x y ↦ by simpa only [Real.norm_eq_abs] using h.abs_pot_sub_space_le t x y)
    (fun t s x ↦ by simpa only [Real.norm_eq_abs] using h.abs_pot_sub_time_le t s x)

end Projections

end GlobalDriftPot

/-! ### 2. Heat Kernel Helpers, Beta Integrals, and Off-Diagonal Decay -/

section HeatAndBetaHelpers

/-- Expresses `(heatKernel τ ⋆ g) x` as `∫ z, heatKernel τ (z - x) * g z` via symmetry of the
Euclidean heat kernel. -/
theorem heatKernel_convolution_eq_integral_sub {ι : Type*} [Fintype ι]
    (τ : ℝ) (g : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    (TauCeti.heatKernel τ ⋆ g) x =
      ∫ z : EuclideanSpace ℝ ι, TauCeti.heatKernel τ (z - x) * g z := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun w : EuclideanSpace ℝ ι ↦
    TauCeti.heatKernel τ w * g (x - w)) volume x]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [sub_sub_cancel, ← TauCeti.heatKernel_neg τ (x - z), neg_sub]

/-- Semigroup convolution identity in shifted coordinates:
`∫ z, K_{τ₁}(z - x) * K_{τ₂}(y - z) = K_{τ₁ + τ₂}(y - x)` for `0 < τ₁` and `0 < τ₂`. -/
theorem integral_heatKernel_mul_heatKernel {ι : Type*} [Fintype ι]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x y : EuclideanSpace ℝ ι) :
    (∫ z : EuclideanSpace ℝ ι,
      TauCeti.heatKernel τ₁ (z - x) * TauCeti.heatKernel τ₂ (y - z)) =
      TauCeti.heatKernel (τ₁ + τ₂) (y - x) := by
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel
    (E := EuclideanSpace ℝ ι) hτ₁ hτ₂) (y - x)
  rw [convolution_def] at hconv
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] at hconv
  rw [← hconv, ← integral_sub_right_eq_self (fun w : EuclideanSpace ℝ ι ↦
    TauCeti.heatKernel τ₁ w * TauCeti.heatKernel τ₂ (y - x - w)) x]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [show y - x - (z - x) = y - z by abel]

/-- Integrability of the product `z ↦ K_{τ₁}(z - x) * K_{τ₂}(y - z)` for `0 < τ₁` and `0 < τ₂`. -/
theorem integrable_heatKernel_mul_heatKernel {ι : Type*} [Fintype ι]
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x y : EuclideanSpace ℝ ι) :
    Integrable (fun z : EuclideanSpace ℝ ι ↦
      TauCeti.heatKernel τ₁ (z - x) * TauCeti.heatKernel τ₂ (y - z)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_heatKernel_mul_heatKernel hτ₁ hτ₂ x y]
  exact (TauCeti.heatKernel_pos (add_pos hτ₁ hτ₂) (y - x)).ne'

/-- Spatial Fréchet derivative of `w ↦ heatKernel τ (z - w)` at `x`. -/
theorem fderiv_heatKernel_sub_eq {ι : Type*} [Fintype ι]
    (τ : ℝ) (x z : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (z - w)) x =
      fderiv ℝ (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) (x - z) := by
  have heq : (fun w : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (z - w)) =
      (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) ∘ fun w ↦ w - z := by
    ext w
    dsimp only [Function.comp_apply]
    rw [← TauCeti.heatKernel_neg τ (z - w), neg_sub]
  rw [heq]
  have hdK : DifferentiableAt ℝ (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) (x - z) :=
    (TauCeti.contDiff_heatKernel τ (k := 1)).differentiable one_ne_zero (x - z)
  exact (hdK.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const z)).fderiv.trans
    (ContinuousLinearMap.comp_id _)

private theorem fderiv_heatKernel_sub_apply {ι : Type*} [Fintype ι]
    {τ : ℝ} (hτ : τ ≠ 0) (x z v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fun w : EuclideanSpace ℝ ι ↦ TauCeti.heatKernel τ (z - w)) x v =
      (@inner ℝ (EuclideanSpace ℝ ι) _ (z - x) v / (2 * τ)) * TauCeti.heatKernel τ (z - x) := by
  rw [fderiv_heatKernel_sub_eq]
  set y : EuclideanSpace ℝ ι := x - z
  set c : ℝ := (4 * π * τ) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2)
  set ρ : ℝ → ℝ := fun r ↦ c * exp (-r / (4 * τ))
  have hρ : HasDerivAt ρ (-(4 * τ)⁻¹ * ρ (‖y‖ ^ 2)) (‖y‖ ^ 2) := by
    refine ((((hasDerivAt_id (‖y‖ ^ 2)).neg.div_const (4 * τ)).exp).const_mul c).congr_deriv ?_
    simp only [ρ, Pi.neg_apply, id_eq]
    ring
  have hK_eq : (TauCeti.heatKernel τ : EuclideanSpace ℝ ι → ℝ) = ρ ∘ fun w ↦ ‖w‖ ^ 2 :=
    funext fun w ↦ TauCeti.heatKernel_apply τ w
  conv_lhs => rw [hK_eq, (hρ.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv]
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hρ_val : ρ (‖y‖ ^ 2) = TauCeti.heatKernel τ (z - x) := by
    rw [← TauCeti.heatKernel_neg τ (z - x), neg_sub]
    exact (TauCeti.heatKernel_apply τ y).symm
  rw [hρ_val]
  have hinner :
      @inner ℝ (EuclideanSpace ℝ ι) _ y v = -@inner ℝ (EuclideanSpace ℝ ι) _ (z - x) v := by
    dsimp only [y]
    rw [← inner_neg_left, neg_sub]
  rw [hinner]
  field_simp [hτ]
  ring

/-- Off-diagonal short-time linear bound on the heat kernel: for `ρ > 0`, there is `C > 0` such
that `heatKernel τ ξ ≤ C * τ` whenever `0 < τ ≤ 1` and `ρ ≤ ‖ξ‖`. -/
theorem exists_heatKernel_le_mul_of_norm_ge (ι : Type*) [Fintype ι] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C > 0, ∀ ⦃τ : ℝ⦄, 0 < τ → τ ≤ 1 → ∀ ⦃ξ : EuclideanSpace ℝ ι⦄,
      ρ ≤ ‖ξ‖ → TauCeti.heatKernel τ ξ ≤ C * τ := by
  set d : ℕ := Fintype.card ι
  set k : ℕ := d + 1
  set C : ℝ := (4 * π) ^ (-(d : ℝ) / 2) * (k ! : ℝ) * (4 / ρ ^ 2) ^ k
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun τ hτ hτ1 ξ hξ ↦ ?_⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = d := finrank_euclideanSpace
  set X : ℝ := ρ ^ 2 / (4 * τ)
  have hX : 0 < X := by positivity
  have hsq : ρ ^ 2 ≤ ‖ξ‖ ^ 2 := sq_le_sq' (by linarith) hξ
  have hexp_le : exp (-‖ξ‖ ^ 2 / (4 * τ)) ≤ (k ! : ℝ) * (4 / ρ ^ 2) ^ k * τ ^ k := by
    have h1 : -‖ξ‖ ^ 2 / (4 * τ) ≤ -X := by
      simp only [X]
      rw [neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity))
    have h3 : (exp X)⁻¹ ≤ (k ! : ℝ) / X ^ k := by
      rw [inv_eq_one_div]
      exact (one_div_le_one_div (exp_pos X)
        (div_pos (pow_pos hX k) (Nat.cast_pos.mpr k.factorial_pos))).mpr
          (pow_div_factorial_le_exp X hX.le k) |>.trans_eq (one_div_div _ _)
    calc exp (-‖ξ‖ ^ 2 / (4 * τ))
        ≤ exp (-X) := exp_le_exp.mpr h1
      _ = (exp X)⁻¹ := exp_neg X
      _ ≤ (k ! : ℝ) / X ^ k := h3
      _ = (k ! : ℝ) * (4 / ρ ^ 2) ^ k * τ ^ k := by
          simp only [X, div_pow, mul_pow]
          field_simp [hρ.ne', hτ.ne']
  have hpow_le : τ ^ (-(d : ℝ) / 2) * τ ^ k ≤ τ := by
    rw [← rpow_natCast τ k, ← rpow_add hτ]
    have hexp_ge : (1 : ℝ) ≤ -(d : ℝ) / 2 + (k : ℝ) := by
      simp only [k, Nat.cast_add, Nat.cast_one]
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    exact (rpow_le_rpow_of_exponent_ge hτ hτ1 hexp_ge).trans_eq (rpow_one τ)
  rw [TauCeti.heatKernel_apply, hfin, mul_rpow (by positivity) hτ.le]
  calc (4 * π) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) * exp (-‖ξ‖ ^ 2 / (4 * τ))
      ≤ (4 * π) ^ (-(d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) *
          ((k ! : ℝ) * (4 / ρ ^ 2) ^ k * τ ^ k) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = C * (τ ^ (-(d : ℝ) / 2) * τ ^ k) := by
        simp only [C]
        ring
    _ ≤ C * τ := mul_le_mul_of_nonneg_left hpow_le hC.le

/-- Rescaled Euler Beta integral on `Ioo t u`: for `t < u`, `0 < a`, and `0 < b`,
`∫ s in Ioo t u, (s - t) ^ (a - 1) * (u - s) ^ (b - 1) = (u - t) ^ (a + b - 1) * beta a b`. -/
theorem integral_Ioo_sub_rpow_mul_sub_rpow {t u a b : ℝ} (htu : t < u)
    (ha : 0 < a) (hb : 0 < b) :
    (∫ s in Ioo t u, (s - t) ^ (a - 1) * (u - s) ^ (b - 1)) =
      (u - t) ^ (a + b - 1) * beta a b := by
  set L : ℝ := u - t
  have hL : 0 < L := sub_pos.mpr htu
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htu.le]
  have hcomp := intervalIntegral.smul_integral_comp_add_mul
    (a := (0 : ℝ)) (b := 1) (f := fun s ↦ (s - t) ^ (a - 1) * (u - s) ^ (b - 1)) L t
  rw [show t + L * 0 = t by ring, show t + L * 1 = u by simp only [L, mul_one, add_sub_cancel],
    smul_eq_mul] at hcomp
  rw [← hcomp]
  have hcongr : (∫ θ in (0 : ℝ)..1,
      (t + L * θ - t) ^ (a - 1) * (u - (t + L * θ)) ^ (b - 1)) =
      L ^ (a - 1) * L ^ (b - 1) * ∫ θ in (0 : ℝ)..1, θ ^ (a - 1) * (1 - θ) ^ (b - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun θ hθ ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hθ
    have h2 : u - (t + L * θ) = L * (1 - θ) := by
      simp only [L]
      ring
    rw [show t + L * θ - t = L * θ by ring, h2,
      mul_rpow hL.le hθ.1.le, mul_rpow hL.le (sub_nonneg.mpr hθ.2)]
    ring
  rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow ha hb]
  have hpow : L * (L ^ (a - 1) * L ^ (b - 1)) = L ^ (a + b - 1) := by
    rw [← rpow_add hL]
    calc L * L ^ (a - 1 + (b - 1))
        = L ^ (1 : ℝ) * L ^ (a - 1 + (b - 1)) := by rw [rpow_one]
      _ = L ^ (a + b - 1) := by
          rw [← rpow_add hL]
          congr 1
          ring
  calc L * (L ^ (a - 1) * L ^ (b - 1) * beta a b)
      = (L * (L ^ (a - 1) * L ^ (b - 1))) * beta a b := by ring
    _ = L ^ (a + b - 1) * beta a b := by rw [hpow]

/-- Integrability of `(s - t) ^ (a - 1) * (u - s) ^ (b - 1)` on `Ioo t u` for `t < u`, `0 < a`,
`0 < b`. -/
theorem integrableOn_Ioo_sub_rpow_mul_sub_rpow {t u a b : ℝ} (htu : t < u)
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun s : ℝ ↦ (s - t) ^ (a - 1) * (u - s) ^ (b - 1)) (Ioo t u) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_Ioo_sub_rpow_mul_sub_rpow htu ha hb]
  exact (mul_pos (rpow_pos_of_pos (sub_pos.mpr htu) _) (beta_pos ha hb)).ne'

/-- Integrability and exact evaluation `∫ s in Ioo t u, (u - s) ^ (-1 / 2) = 2 * √(u - t)` for
`t < u`. -/
theorem integral_Ioo_sub_rpow_neg_half {t u : ℝ} (htu : t < u) :
    IntegrableOn (fun s : ℝ ↦ (u - s) ^ (-1 / 2 : ℝ)) (Ioo t u) ∧
      (∫ s in Ioo t u, (u - s) ^ (-1 / 2 : ℝ)) = 2 * √(u - t) := by
  have heq : (fun s : ℝ ↦ (u - s) ^ (-1 / 2 : ℝ)) =
      fun s : ℝ ↦ (s - t) ^ ((1 : ℝ) - 1) * (u - s) ^ (1 / 2 - 1 : ℝ) := by
    ext s
    rw [sub_self, rpow_zero, one_mul, show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num]
  have hint : IntegrableOn (fun s : ℝ ↦ (u - s) ^ (-1 / 2 : ℝ)) (Ioo t u) := by
    rw [heq]
    exact integrableOn_Ioo_sub_rpow_mul_sub_rpow htu zero_lt_one (by norm_num)
  refine ⟨hint, ?_⟩
  rw [heq, integral_Ioo_sub_rpow_mul_sub_rpow htu zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)]
  have hb : beta 1 (1 / 2) = 2 := by
    rw [beta, Real.Gamma_one, one_mul, add_comm (1 : ℝ) (1 / 2),
      Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0)]
    field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
  rw [hb, show (1 : ℝ) + 1 / 2 - 1 = 1 / 2 by norm_num, ← sqrt_eq_rpow, mul_comm]

/-- Elementary inequality `1 ≤ exp τ * τ ^ (-1 / 2)` for every `0 < τ`. -/
theorem one_le_exp_mul_rpow_neg_half {τ : ℝ} (hτ : 0 < τ) :
    1 ≤ exp τ * τ ^ (-1 / 2 : ℝ) := by
  have hsqrt : √τ ≤ exp τ := by
    rcases le_or_gt τ 1 with hle | hgt
    · exact (sqrt_le_sqrt hle).trans (sqrt_one.le.trans (one_le_exp hτ.le))
    · exact ((sqrt_le_sqrt (by nlinarith : τ ≤ τ ^ 2)).trans_eq (sqrt_sq hτ.le)).trans
        ((by linarith : τ ≤ τ + 1).trans (add_one_le_exp τ))
  have hcancel : √τ * τ ^ (-1 / 2 : ℝ) = 1 := by
    rw [sqrt_eq_rpow, ← rpow_add hτ]
    norm_num
  exact hcancel.symm.trans_le (mul_le_mul_of_nonneg_right hsqrt (rpow_nonneg hτ.le _))

/-- A function on a topological space that is `ContinuousOn` an open set `S` and vanishes outside
`S` is Borel measurable. -/
theorem measurable_of_continuousOn_open_of_eq_zero {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {S : Set X} (hS : IsOpen S) {f : X → ℝ}
    (hcont : ContinuousOn f S) (hzero : ∀ x ∉ S, f x = 0) :
    Measurable f := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  have hdecomp : f ⁻¹' U = (S ∩ f ⁻¹' U) ∪ (Sᶜ ∩ f ⁻¹' U) := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx]
  rw [hdecomp]
  refine MeasurableSet.union (hcont.isOpen_inter_preimage hS hU).measurableSet ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · have hcompl : Sᶜ ∩ f ⁻¹' U = Sᶜ := by
      ext x
      refine ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, ?_⟩⟩
      rw [mem_preimage, hzero x hx]
      exact h0
    rw [hcompl]
    exact hS.measurableSet.compl
  · have hcompl : Sᶜ ∩ f ⁻¹' U = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_empty_iff_false, iff_false,
        not_and]
      intro hx
      rw [hzero x hx]
      exact h0
    rw [hcompl]
    exact MeasurableSet.empty

end HeatAndBetaHelpers

/-! ### 3. Levi Seed Kernel `leviSeed` and Its Bounds -/

section LeviSeed

/-- Levi's backward Volterra seed kernel `Z_1(t, x, s, z)` for `t < s` (and `0` for `s ≤ t`):
`fderiv ℝ (fun w ↦ heatKernel ((s - t) / 2) (z - w)) x (b t x) -
V t x * heatKernel ((s - t) / 2) (z - x)`. -/
def leviSeed {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  if t < s then
    fderiv ℝ (fun w ↦ TauCeti.heatKernel ((s - t) / 2) (z - w)) x (b t x) -
      V t x * TauCeti.heatKernel ((s - t) / 2) (z - x)
  else 0

/-- Definitional unfolding of `leviSeed`. -/
theorem leviSeed_def {ι : Type*} [Fintype ι]
    (b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (V : ℝ → EuclideanSpace ℝ ι → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) (s : ℝ) (z : EuclideanSpace ℝ ι) :
    leviSeed b V t x s z =
      if t < s then
        fderiv ℝ (fun w ↦ TauCeti.heatKernel ((s - t) / 2) (z - w)) x (b t x) -
          V t x * TauCeti.heatKernel ((s - t) / 2) (z - x)
      else 0 :=
  rfl

/-- `leviSeed` vanishes whenever `s ≤ t`. -/
@[simp]
theorem leviSeed_of_le {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t s : ℝ} {x z : EuclideanSpace ℝ ι} (hst : s ≤ t) :
    leviSeed b V t x s z = 0 := by
  simp [leviSeed_def, not_lt.mpr hst]

/-- Unfolding of `leviSeed` for `t < s`. -/
theorem leviSeed_of_lt {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t s : ℝ} {x z : EuclideanSpace ℝ ι} (hts : t < s) :
    leviSeed b V t x s z =
      fderiv ℝ (fun w ↦ TauCeti.heatKernel ((s - t) / 2) (z - w)) x (b t x) -
        V t x * TauCeti.heatKernel ((s - t) / 2) (z - x) := by
  simp [leviSeed_def, hts]

/-- Congruence of `leviSeed` when `(b₁, V₁)` and `(b₂, V₂)` agree at `(t, x)`. -/
theorem leviSeed_congr_left {ι : Type*} [Fintype ι]
    {b₁ b₂ : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V₁ V₂ : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ ι}
    (hb : b₁ t x = b₂ t x) (hV : V₁ t x = V₂ t x) (s : ℝ) (z : EuclideanSpace ℝ ι) :
    leviSeed b₁ V₁ t x s z = leviSeed b₂ V₂ t x s z := by
  simp [leviSeed_def, hb, hV]

private theorem leviSeed_eq_inner_mul_heatKernel {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    {t s : ℝ} (hts : t < s) (x z : EuclideanSpace ℝ ι) :
    leviSeed b V t x s z =
      (@inner ℝ (EuclideanSpace ℝ ι) _ (z - x) (b t x) / (s - t) - V t x) *
        TauCeti.heatKernel ((s - t) / 2) (z - x) := by
  have hτ : (s - t) / 2 ≠ 0 := (half_pos (sub_pos.mpr hts)).ne'
  rw [leviSeed_of_lt hts, fderiv_heatKernel_sub_apply hτ x z (b t x),
    show 2 * ((s - t) / 2) = s - t by ring]
  ring

/-- Scale-invariant Gaussian upper bound on `leviSeed b 0` (`V = 0`), with constant depending
only on `ι` and `M` (independent of `α` and `L`). -/
theorem exists_abs_leviSeed_zero_le (ι : Type*) [Fintype ι] (M : ℝ) (hM : 0 ≤ M) :
    ∃ A > 0, ∀ {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι},
      (∀ t x, ‖b t x‖ ≤ M) →
      ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
        |leviSeed b 0 t x s z| ≤
          A * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel
      (E := EuclideanSpace ℝ ι) 1
  set A : ℝ := C₁ * √2 * M + 1
  refine ⟨A, by positivity, fun {b} hb t s hts x z ↦ ?_⟩
  have hst : 0 < s - t := sub_pos.mpr hts
  have hτ : 0 < (s - t) / 2 := half_pos hst
  rw [leviSeed_of_lt hts]
  simp only [Pi.zero_apply, zero_mul, sub_zero]
  rw [fderiv_heatKernel_sub_eq]
  have hnorm1 := hC₁ ((s - t) / 2) hτ (x - z)
  rw [norm_iteratedFDeriv_one] at hnorm1
  have hop := (fderiv ℝ (TauCeti.heatKernel ((s - t) / 2) : EuclideanSpace ℝ ι → ℝ)
    (x - z)).le_of_opNorm_le hnorm1 (b t x)
  rw [Real.norm_eq_abs, show 2 * ((s - t) / 2) = s - t by ring,
    ← TauCeti.heatKernel_neg (s - t) (x - z), neg_sub] at hop
  have hpow : ((s - t) / 2) ^ (-(1 : ℕ) / 2 : ℝ) = √2 * (s - t) ^ (-1 / 2 : ℝ) := by
    rw [Nat.cast_one, div_eq_mul_inv, mul_rpow hst.le (by positivity),
      inv_rpow (by norm_num), ← rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow]
    ring
  rw [hpow] at hop
  have hK0 : 0 ≤ TauCeti.heatKernel (s - t) (z - x) := (TauCeti.heatKernel_pos hst (z - x)).le
  calc |fderiv ℝ (TauCeti.heatKernel ((s - t) / 2)) (x - z) (b t x)|
      ≤ C₁ * (√2 * (s - t) ^ (-1 / 2 : ℝ)) * TauCeti.heatKernel (s - t) (z - x) * M :=
        hop.trans (mul_le_mul_of_nonneg_left (hb t x) (by positivity))
    _ ≤ A * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) := by
        simp only [A]
        have hpos_pow : 0 ≤ (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) := by
          positivity
        nlinarith

/-- Gaussian upper bound on `leviSeed b V` for general bounded `(b, V)`:
`|leviSeed b V t x s z| ≤ A * exp (s - t) * (s - t) ^ (-1 / 2) * heatKernel (s - t) (z - x)`. -/
theorem exists_abs_leviSeed_le (ι : Type*) [Fintype ι] (M K_V : ℝ) (hM : 0 ≤ M) (hKV : 0 ≤ K_V) :
    ∃ A > 0, ∀ {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {V : ℝ → EuclideanSpace ℝ ι → ℝ},
      (∀ t x, ‖b t x‖ ≤ M) → (∀ t x, |V t x| ≤ K_V) →
      ∀ ⦃t s : ℝ⦄, t < s → ∀ x z,
        |leviSeed b V t x s z| ≤
          A * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) := by
  obtain ⟨A₀, hA₀, hseed0⟩ := exists_abs_leviSeed_zero_le ι M hM
  set d : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)
  set A : ℝ := A₀ + 2 ^ (d / 2) * K_V
  refine ⟨A, by positivity, fun {b V} hb hV t s hts x z ↦ ?_⟩
  have hst : 0 < s - t := sub_pos.mpr hts
  have hτ : 0 < (s - t) / 2 := half_pos hst
  have hK0 : 0 ≤ TauCeti.heatKernel (s - t) (z - x) := (TauCeti.heatKernel_pos hst (z - x)).le
  have hsplit : leviSeed b V t x s z =
      leviSeed b 0 t x s z - V t x * TauCeti.heatKernel ((s - t) / 2) (z - x) := by
    simp [leviSeed_of_lt hts]
  rw [hsplit]
  have h1' : |leviSeed b 0 t x s z| ≤
      A₀ * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) := by
    refine (hseed0 hb hts x z).trans ?_
    calc A₀ * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x)
        = (A₀ * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x)) * 1 :=
          (mul_one _).symm
      _ ≤ (A₀ * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x)) * exp (s - t) :=
          mul_le_mul_of_nonneg_left (one_le_exp hst.le) (by positivity)
      _ = A₀ * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) * TauCeti.heatKernel (s - t) (z - x) := by
          ring
  have hKcomp : TauCeti.heatKernel ((s - t) / 2) (z - x) ≤
      2 ^ (d / 2) * TauCeti.heatKernel (s - t) (z - x) := by
    have hcomp := TauCeti.heatKernel_le_mul_heatKernel hτ
      (by linarith : (s - t) / 2 ≤ s - t) (z - x)
    rwa [show (s - t) / ((s - t) / 2) = 2 by field_simp [hst.ne']] at hcomp
  have h2 : |V t x * TauCeti.heatKernel ((s - t) / 2) (z - x)| ≤
      (2 ^ (d / 2) * K_V) * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) *
        TauCeti.heatKernel (s - t) (z - x) := by
    rw [abs_mul, abs_of_pos (TauCeti.heatKernel_pos hτ (z - x))]
    calc |V t x| * TauCeti.heatKernel ((s - t) / 2) (z - x)
        ≤ K_V * (2 ^ (d / 2) * TauCeti.heatKernel (s - t) (z - x)) :=
          mul_le_mul (hV t x) hKcomp (TauCeti.heatKernel_pos hτ _).le hKV
      _ = (2 ^ (d / 2) * K_V * TauCeti.heatKernel (s - t) (z - x)) * 1 := by ring
      _ ≤ (2 ^ (d / 2) * K_V * TauCeti.heatKernel (s - t) (z - x)) *
            (exp (s - t) * (s - t) ^ (-1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_le_exp_mul_rpow_neg_half hst) (by positivity)
      _ = (2 ^ (d / 2) * K_V) * exp (s - t) * (s - t) ^ (-1 / 2 : ℝ) *
            TauCeti.heatKernel (s - t) (z - x) := by ring
  refine (abs_sub _ _).trans ((add_le_add h1' h2).trans_eq ?_)
  simp only [A]
  ring

/-- Joint continuity of `leviSeed` on `{q | q.1.1 < q.2.1}` when `b` and `V` are jointly
continuous. -/
theorem continuousOn_leviSeed {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hb : Continuous (Function.uncurry b)) (hV : Continuous (Function.uncurry V)) :
    ContinuousOn
      (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
        leviSeed b V q.1.1 q.1.2 q.2.1 q.2.2)
      {q | q.1.1 < q.2.1} := by
  let S : Set ((ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι)) := {q | q.1.1 < q.2.1}
  have hc_sub : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      q.2.1 - q.1.1) := continuous_snd.fst.sub continuous_fst.fst
  have hc_inner : Continuous (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      @inner ℝ (EuclideanSpace ℝ ι) _ (q.2.2 - q.1.2) (b q.1.1 q.1.2)) :=
    Continuous.inner (continuous_snd.snd.sub continuous_fst.snd) (hb.comp continuous_fst)
  have hdiv : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      @inner ℝ (EuclideanSpace ℝ ι) _ (q.2.2 - q.1.2) (b q.1.1 q.1.2) / (q.2.1 - q.1.1) -
        V q.1.1 q.1.2) S :=
    (hc_inner.continuousOn.div hc_sub.continuousOn fun q hq ↦
      (sub_pos.mpr (show q.1.1 < q.2.1 from hq)).ne').sub
      (hV.comp continuous_fst).continuousOn
  have hrpow : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      (4 * π * ((q.2.1 - q.1.1) / 2)) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / 2)) S :=
    (continuous_const.mul (hc_sub.div_const 2)).continuousOn.rpow_const fun q hq ↦ Or.inl (by
      have hpos : (0 : ℝ) < q.2.1 - q.1.1 := sub_pos.mpr hq
      exact (by positivity : (0 : ℝ) < 4 * π * ((q.2.1 - q.1.1) / 2)).ne')
  have hexp : ContinuousOn (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      exp (-‖q.2.2 - q.1.2‖ ^ 2 / (4 * ((q.2.1 - q.1.1) / 2)))) S :=
    Real.continuous_exp.comp_continuousOn
      ((((continuous_snd.snd.sub continuous_fst.snd).norm.pow 2).neg).continuousOn.div
        (continuous_const.mul (hc_sub.div_const 2)).continuousOn fun q hq ↦ by
          have hpos : (0 : ℝ) < q.2.1 - q.1.1 := sub_pos.mpr hq
          exact (by positivity : (0 : ℝ) < 4 * ((q.2.1 - q.1.1) / 2)).ne')
  refine (hdiv.mul (hrpow.mul hexp)).congr fun q hq ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [leviSeed_eq_inner_mul_heatKernel (show q.1.1 < q.2.1 from hq), TauCeti.heatKernel_apply]

/-- Joint Borel measurability of `leviSeed` when `b` and `V` are jointly continuous. -/
theorem measurable_leviSeed {ι : Type*} [Fintype ι]
    {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {V : ℝ → EuclideanSpace ℝ ι → ℝ}
    (hb : Continuous (Function.uncurry b)) (hV : Continuous (Function.uncurry V)) :
    Measurable (fun q : (ℝ × EuclideanSpace ℝ ι) × (ℝ × EuclideanSpace ℝ ι) ↦
      leviSeed b V q.1.1 q.1.2 q.2.1 q.2.2) :=
  measurable_of_continuousOn_open_of_eq_zero
    (isOpen_lt continuous_fst.fst continuous_snd.fst)
    (continuousOn_leviSeed hb hV)
    fun _ hq ↦ leviSeed_of_le (not_lt.mp hq)

end LeviSeed

end TauCeti.PDE
