/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Optimization.Minimax.MinimaxValueDifferentiability.Basic
public import PaperLib.Optimization.Minimax.MinimaxValueDifferentiability.LagrangeMultipliers

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Bonnans–Shapiro Hadamard Directional Differentiability of the Minimax Value Function

First-order optimality conditions, general two-sided directional derivative bounds, and the
Bonnans–Shapiro Hadamard directional differentiability theorem for the parametric minimax value
function `V(φ) = inf_{γ ∈ Γ} sup_{ξ ∈ Ξ} φ(γ, ξ)` on `C(↥Γ × ↥Ξ, ℝ)`, proved under standard Lean
axioms:

1. Continuous partial `γ`-differentiability near `Γ*_f` (`IsContGammaDiffAt`, `IsContGammaDiffNear`,
   `activeDiscreteMultipliers`, `activeBoundedMultipliers`).
2. Uniform tube-lemma estimates (`tube_grad_estimate_and_mean_value`, `tube_continuousMap_close`).
3. Existence of finite discrete Lagrange multiplier measures at every optimal solution
   `γ* ∈ Γ*_f` (`nonempty_activeBoundedMultipliers_and_zero_mem_convexHull`).
4. General two-sided Hadamard directional derivative bounds (`two_sided_bounds_minimaxValue`).
5. Bonnans–Shapiro Hadamard directional differentiability theorem under unique multipliers, with
   continuity and attainment over `Γ*_f` (`hasHadamardDeriv_minimaxValue_of_unique`).

## Main definitions

* `PaperLib.Optimization.Minimax.IsContGammaDiffAt`,
  `PaperLib.Optimization.Minimax.IsContGammaDiffNear`,
  `PaperLib.Optimization.Minimax.activeDiscreteMultipliers`,
  `PaperLib.Optimization.Minimax.activeBoundedMultipliers`.

## Main results

* `PaperLib.Optimization.Minimax.tube_grad_estimate_and_mean_value`,
  `PaperLib.Optimization.Minimax.tube_continuousMap_close`.
* `PaperLib.Optimization.Minimax.nonempty_activeBoundedMultipliers_and_zero_mem_convexHull`.
* `PaperLib.Optimization.Minimax.two_sided_bounds_minimaxValue`.
* `PaperLib.Optimization.Minimax.hasHadamardDeriv_minimaxValue_of_unique`.

## References

* J. Frédéric Bonnans and Alexander Shapiro, *Perturbation Analysis of Optimization Problems*,
  Springer, 2000, Theorem 4.26 and Section 5.4.4, https://doi.org/10.1007/978-1-4612-1394-9.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace PaperLib.Optimization.Minimax

section MinimaxDiffDefs

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace F]

/-- Continuous partial `γ`-differentiability of `f ∈ C(↥Γ × ↥Ξ, ℝ)` on an open neighborhood
`U` with `Γ*_f ⊆ U ⊆ interior Γ` and gradient map `gradf : E → F → E`. -/
@[expose] def IsContGammaDiffAt (Γ : Set E) (Ξ : Set F) (f : C(↥Γ × ↥Ξ, ℝ))
    (U : Set E) (gradf : E → F → E) : Prop :=
  IsOpen U ∧ outerMinSet Γ Ξ f ⊆ U ∧ U ⊆ interior Γ ∧
    Continuous (fun p : ↥U × ↥Ξ ↦ gradf p.1.1 p.2.1) ∧
    ∀ (γ : ↥U) (ξ : ↥Ξ),
      HasGradientAt (Function.extend (Subtype.val : ↥Γ → E) (fun x : ↥Γ ↦ f (x, ξ))
        (fun _ ↦ (0 : ℝ))) (gradf γ.1 ξ.1) γ.1

/-- `f ∈ C(↥Γ × ↥Ξ, ℝ)` is continuously `γ`-differentiable near `Γ*_f`. -/
@[expose] def IsContGammaDiffNear (Γ : Set E) (Ξ : Set F) (f : C(↥Γ × ↥Ξ, ℝ)) : Prop :=
  outerMinSet Γ Ξ f ⊆ interior Γ ∧
    ∃ (U : Set E) (gradf : E → F → E), IsContGammaDiffAt Γ Ξ f U gradf

omit [CompleteSpace E] in
/-- Finite discrete Lagrange multiplier measures `Λ_disc(γ*)` at `γ* : ↥Γ`. -/
@[expose] def activeDiscreteMultipliers (Γ : Set E) (Ξ : Set F) (f : C(↥Γ × ↥Ξ, ℝ))
    (gradf : E → F → E) (γStar : ↥Γ) : Set (F →₀ ℝ) :=
  discreteLagrangeMultipliers (activeMaxSet Γ Ξ f γStar) (gradf γStar.1)

omit [CompleteSpace E] in
lemma activeDiscreteMultipliers_def (Γ : Set E) (Ξ : Set F) (f : C(↥Γ × ↥Ξ, ℝ))
    (gradf : E → F → E) (γStar : ↥Γ) :
    activeDiscreteMultipliers Γ Ξ f gradf γStar =
      discreteLagrangeMultipliers (activeMaxSet Γ Ξ f γStar) (gradf γStar.1) := rfl

omit [CompleteSpace E] in
/-- Bounded-support discrete Lagrange multiplier measures `Λ_{≤ n+1}(γ*)` at `γ* : ↥Γ`. -/
@[expose] def activeBoundedMultipliers (Γ : Set E) (Ξ : Set F) (f : C(↥Γ × ↥Ξ, ℝ))
    (gradf : E → F → E) (γStar : ↥Γ) : Set (F →₀ ℝ) :=
  boundedLagrangeMultipliers (activeMaxSet Γ Ξ f γStar) (gradf γStar.1)

omit [CompleteSpace E] in
lemma activeBoundedMultipliers_def (Γ : Set E) (Ξ : Set F) (f : C(↥Γ × ↥Ξ, ℝ))
    (gradf : E → F → E) (γStar : ↥Γ) :
    activeBoundedMultipliers Γ Ξ f gradf γStar =
      boundedLagrangeMultipliers (activeMaxSet Γ Ξ f γStar) (gradf γStar.1) := rfl

omit [CompleteSpace E] in
/-- A constant nonzero gradient has no active finite discrete Lagrange multiplier measures. -/
@[simp]
lemma activeDiscreteMultipliers_const_ne_zero (Γ : Set E) (Ξ : Set F) (f : C(↥Γ × ↥Ξ, ℝ))
    {c : E} (hc : c ≠ 0) (γStar : ↥Γ) :
    activeDiscreteMultipliers Γ Ξ f (fun _ _ ↦ c) γStar = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro μ hμ
  rw [activeDiscreteMultipliers_def, mem_discreteLagrangeMultipliers_iff] at hμ
  rcases hμ with ⟨_, _, hsum, hgrad⟩
  have h1 : (∑ ξ ∈ μ.support, μ ξ • c) = c := by
    rw [← Finset.sum_smul, hsum, one_smul]
  exact hc (h1.symm.trans hgrad)

end MinimaxDiffDefs

section TubeEstimates

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace F]

/-- **Lemma (Uniform Tube-Lemma Estimates), Part (1)**: uniform gradient oscillation and
first-order mean-value estimate on segments inside `B(γ*, r) ⊆ U`. -/
theorem tube_grad_estimate_and_mean_value {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    {f : C(↥Γ × ↥Ξ, ℝ)} {U : Set E} {gradf : E → F → E}
    (hdiff : IsContGammaDiffAt Γ Ξ f U gradf) {γStar : ↥Γ} (hγStar : γStar.1 ∈ outerMinSet Γ Ξ f)
    {δ : ℝ} (hδ : 0 < δ) (d : E) :
    ∃ r > 0, Metric.ball γStar.1 r ⊆ U ∧
      (∀ γ ∈ Metric.ball γStar.1 r, ∀ ξ : ↥Ξ, ‖gradf γ ξ.1 - gradf γStar.1 ξ.1‖ * ‖d‖ < δ) ∧
      (∀ (γ : E) (t : ℝ), 0 < t →
        (∀ s ∈ Set.Icc (0 : ℝ) 1, γ + (s * t) • d ∈ Metric.ball γStar.1 r) →
        ∀ (ξ : ↥Ξ) (hγt : γ + t • d ∈ Γ) (hγ : γ ∈ Γ),
          |f (⟨γ + t • d, hγt⟩, ξ) - f (⟨γ, hγ⟩, ξ) - t * ⟪gradf γStar.1 ξ.1, d⟫_ℝ| ≤ t * δ) := by
  rcases hdiff with ⟨hU_open, hsubU, hU_int, hgrad_cont, hhasGrad⟩
  have hγStar_U : γStar.1 ∈ U := hsubU hγStar
  set M : ℝ := ‖d‖ + 1
  have hM_pos : 0 < M := by positivity
  have hcover : ∀ ξ : ↥Ξ, ∃ (rξ : ℝ) (O : Set ↥Ξ),
      0 < rξ ∧ Metric.ball γStar.1 rξ ⊆ U ∧ IsOpen O ∧ ξ ∈ O ∧
      ∀ γ ∈ Metric.ball γStar.1 rξ, ∀ ξ' ∈ O, ‖gradf γ ξ'.1 - gradf γStar.1 ξ'.1‖ < δ / M := by
    intro ξ
    have hpt : ContinuousAt (fun p : ↥U × ↥Ξ ↦ gradf p.1.1 p.2.1) (⟨γStar.1, hγStar_U⟩, ξ) :=
      hgrad_cont.continuousAt
    have hball : ∀ᶠ p : ↥U × ↥Ξ in 𝓝 ⟨γStar.1, hγStar_U⟩ ×ˢ 𝓝 ξ,
        ‖gradf p.1.1 p.2.1 - gradf γStar.1 ξ.1‖ < δ / (2 * M) := by
      rw [← nhds_prod_eq]
      simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hpt (δ / (2 * M)) (by positivity)
    rw [Filter.eventually_prod_iff] at hball
    rcases hball with ⟨pU, hpU, pO, hpO, hsub⟩
    change {x : ↥U | pU x} ∈ 𝓝 ⟨γStar.1, hγStar_U⟩ at hpU
    rw [mem_nhds_subtype] at hpU
    rcases hpU with ⟨V₀, hV₀_nhds, hV₀_sub⟩
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp hV₀_nhds
    obtain ⟨rU, hrU_pos, hrU_ball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hγStar_U)
    obtain ⟨O, hO_sub, hO_open, hξO⟩ := mem_nhds_iff.mp hpO
    refine ⟨min r₀ rU, O, lt_min hr₀_pos hrU_pos,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hrU_ball, hO_open, hξO,
      fun γ hγ ξ' hξ' ↦ ?_⟩
    have hγU : γ ∈ U := hrU_ball (Metric.ball_subset_ball (min_le_right _ _) hγ)
    have hγV : (⟨γ, hγU⟩ : ↥U) ∈ Subtype.val ⁻¹' V₀ :=
      hr₀_ball (Metric.ball_subset_ball (min_le_left _ _) hγ)
    have hγStarV : (⟨γStar.1, hγStar_U⟩ : ↥U) ∈ Subtype.val ⁻¹' V₀ :=
      hr₀_ball (Metric.mem_ball_self hr₀_pos)
    have h1 := hsub (hV₀_sub hγV) (hO_sub hξ')
    have h2 := hsub (hV₀_sub hγStarV) (hO_sub hξ')
    have htri := norm_sub_le_norm_sub_add_norm_sub (gradf γ ξ'.1) (gradf γStar.1 ξ.1)
      (gradf γStar.1 ξ'.1)
    rw [norm_sub_rev (gradf γStar.1 ξ.1) (gradf γStar.1 ξ'.1)] at htri
    have hdiv : δ / (2 * M) + δ / (2 * M) = δ / M := by ring
    linarith
  choose rξ O hrξ_pos hrξU hO_open hξO hbound using hcover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO_open
    fun ξ _ ↦ Set.mem_iUnion.mpr ⟨ξ, hξO ξ⟩
  let r : ℝ := if hs_ne : s.Nonempty then s.inf' hs_ne rξ else
    Classical.choose (Metric.mem_nhds_iff.mp (hU_open.mem_nhds hγStar_U))
  have hr_pos : 0 < r := by
    dsimp [r]
    split_ifs with hs_ne
    · rw [Finset.lt_inf'_iff]
      exact fun ξ hξ ↦ hrξ_pos ξ
    · exact (Classical.choose_spec (Metric.mem_nhds_iff.mp (hU_open.mem_nhds hγStar_U))).1
  have hr_subU : Metric.ball γStar.1 r ⊆ U := by
    dsimp [r]
    split_ifs with hs_ne
    · obtain ⟨ξ, hξs, _⟩ := Finset.exists_mem_eq_inf' hs_ne rξ
      exact (Metric.ball_subset_ball (Finset.inf'_le rξ hξs)).trans (hrξU ξ)
    · exact (Classical.choose_spec (Metric.mem_nhds_iff.mp (hU_open.mem_nhds hγStar_U))).2
  have hgrad_close : ∀ γ ∈ Metric.ball γStar.1 r, ∀ ξ : ↥Ξ,
      ‖gradf γ ξ.1 - gradf γStar.1 ξ.1‖ * ‖d‖ < δ := by
    intro γ hγ ξ'
    have hmem : ξ' ∈ ⋃ ξ ∈ s, O ξ := hs (Set.mem_univ ξ')
    obtain ⟨ξ, hξs, hξ'O⟩ := Set.mem_iUnion₂.mp hmem
    have hs_ne : s.Nonempty := ⟨ξ, hξs⟩
    have hr_le : r ≤ rξ ξ := by
      dsimp [r]
      rw [dite_eq_left_of_eq_true (eq_true hs_ne)]
      exact Finset.inf'_le rξ hξs
    have hγ_mem : γ ∈ Metric.ball γStar.1 (rξ ξ) := Metric.ball_subset_ball hr_le hγ
    have hn := hbound ξ γ hγ_mem ξ' hξ'O
    have hlt_mul : ‖gradf γ ξ'.1 - gradf γStar.1 ξ'.1‖ * ‖d‖ ≤ (δ / M) * ‖d‖ :=
      mul_le_mul_of_nonneg_right hn.le (norm_nonneg d)
    have hstrict : (δ / M) * ‖d‖ < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
      dsimp [M]
      nlinarith
    exact hlt_mul.trans_lt hstrict
  refine ⟨r, hr_pos, hr_subU, hgrad_close, fun γ t ht hseg ξ hγt hγ ↦ ?_⟩
  let F_ext : E → ℝ := Function.extend (Subtype.val : ↥Γ → E) (fun x : ↥Γ ↦ f (x, ξ))
    (fun _ ↦ (0 : ℝ))
  have hF_eq : ∀ (x : E) (hx : x ∈ Γ), F_ext x = f (⟨x, hx⟩, ξ) := fun x hx ↦
    Subtype.val_injective.extend_apply (fun x : ↥Γ ↦ f (x, ξ)) (fun _ ↦ 0) ⟨x, hx⟩
  let φ : ℝ → ℝ := fun s ↦ F_ext (γ + (s * t) • d)
  let φ' : ℝ → ℝ := fun s ↦ t * ⟪gradf (γ + (s * t) • d) ξ.1, d⟫_ℝ
  have hderiv_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := by
    intro s hsI
    have hsU : γ + (s * t) • d ∈ U := hr_subU (hseg s hsI)
    have hg := hhasGrad ⟨γ + (s * t) • d, hsU⟩ ξ
    have hfderiv : HasFDerivAt F_ext (InnerProductSpace.toDual ℝ E (gradf (γ + (s * t) • d) ξ.1))
        (γ + (s * t) • d) := hg.hasFDerivAt
    have hpath : HasDerivAt (fun s : ℝ ↦ γ + (s * t) • d) (t • d) s := by
      have heq : (fun s : ℝ ↦ γ + (s * t) • d) = fun s : ℝ ↦ γ + s • (t • d) := by
        ext u; rw [smul_smul]
      rw [heq]
      simpa using ((hasDerivAt_id s).smul_const (t • d)).const_add γ
    have hcomp := hfderiv.comp_hasDerivAt s hpath
    have heval : (InnerProductSpace.toDual ℝ E (gradf (γ + (s * t) • d) ξ.1)) (t • d) = φ' s := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_right]
    rw [heval] at hcomp
    exact hcomp
  have hcont : ContinuousOn φ (Set.Icc 0 1) := fun s hsI ↦
    (hderiv_seg s hsI).continuousAt.continuousWithinAt
  have hderiv_oo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s hsO ↦
    hderiv_seg s (Set.Ioo_subset_Icc_self hsO)
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one hcont hderiv_oo
  have hslope : φ' θ = f (⟨γ + t • d, hγt⟩, ξ) - f (⟨γ, hγ⟩, ξ) := by
    rw [hθ_eq, sub_zero, div_one]
    simp only [φ, one_mul, zero_mul, zero_smul, add_zero, hF_eq _ hγt, hF_eq _ hγ]
  have hθ_ball : γ + (θ * t) • d ∈ Metric.ball γStar.1 r :=
    hseg θ (Set.Ioo_subset_Icc_self hθ_mem)
  have hclose := hgrad_close (γ + (θ * t) • d) hθ_ball ξ
  calc |f (⟨γ + t • d, hγt⟩, ξ) - f (⟨γ, hγ⟩, ξ) - t * ⟪gradf γStar.1 ξ.1, d⟫_ℝ|
      = |t * ⟪gradf (γ + (θ * t) • d) ξ.1 - gradf γStar.1 ξ.1, d⟫_ℝ| := by
        rw [← hslope]
        dsimp [φ']
        rw [inner_sub_left, mul_sub]
    _ = t * |⟪gradf (γ + (θ * t) • d) ξ.1 - gradf γStar.1 ξ.1, d⟫_ℝ| := by
        rw [abs_mul, abs_of_pos ht]
    _ ≤ t * (‖gradf (γ + (θ * t) • d) ξ.1 - gradf γStar.1 ξ.1‖ * ‖d‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) ht.le
    _ ≤ t * δ := mul_le_mul_of_nonneg_left hclose.le ht.le

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
/-- **Lemma (Uniform Tube-Lemma Estimates), Part (2)**: uniform modulus of continuity for
`η ∈ C(↥Γ × ↥Ξ, ℝ)` on `{γ*} × ↥Ξ`. -/
theorem tube_continuousMap_close {Γ : Set E} {Ξ : Set F} [CompactSpace ↥Ξ]
    (η : C(↥Γ × ↥Ξ, ℝ)) (γStar : ↥Γ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r' > 0, ∀ (γ : ↥Γ), γ.1 ∈ Metric.ball γStar.1 r' →
      ∀ (ξ : ↥Ξ), |η (γ, ξ) - η (γStar, ξ)| < δ := by
  have hcover : ∀ ξ : ↥Ξ, ∃ (rξ : ℝ) (O : Set ↥Ξ),
      0 < rξ ∧ IsOpen O ∧ ξ ∈ O ∧
      ∀ (γ : ↥Γ), γ.1 ∈ Metric.ball γStar.1 rξ → ∀ ξ' ∈ O, |η (γ, ξ') - η (γStar, ξ)| < δ / 2 := by
    intro ξ
    have hpt : Tendsto (fun p : ↥Γ × ↥Ξ ↦ η p) (𝓝 (γStar, ξ)) (𝓝 (η (γStar, ξ))) :=
      η.continuous.continuousAt
    have hball : ∀ᶠ p : ↥Γ × ↥Ξ in 𝓝 γStar ×ˢ 𝓝 ξ, |η p - η (γStar, ξ)| < δ / 2 := by
      rw [← nhds_prod_eq]
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hpt (δ / 2) (by positivity)
    rw [Filter.eventually_prod_iff] at hball
    rcases hball with ⟨pU, hpU, pO, hpO, hsub⟩
    change {x : ↥Γ | pU x} ∈ 𝓝 γStar at hpU
    rw [mem_nhds_subtype] at hpU
    rcases hpU with ⟨V₀, hV₀_nhds, hV₀_sub⟩
    obtain ⟨rξ, hrξ_pos, hrξ_ball⟩ := Metric.mem_nhds_iff.mp hV₀_nhds
    obtain ⟨O, hO_sub, hO_open, hξO⟩ := mem_nhds_iff.mp hpO
    exact ⟨rξ, O, hrξ_pos, hO_open, hξO, fun γ hγ ξ' hξ' ↦
      hsub (hV₀_sub (hrξ_ball hγ)) (hO_sub hξ')⟩
  choose rξ O hrξ_pos hO_open hξO hbound using hcover
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hO_open
    fun ξ _ ↦ Set.mem_iUnion.mpr ⟨ξ, hξO ξ⟩
  let r' : ℝ := if hs_ne : s.Nonempty then s.inf' hs_ne rξ else 1
  have hr'_pos : 0 < r' := by
    dsimp [r']
    split_ifs with hs_ne
    · rw [Finset.lt_inf'_iff]; exact fun ξ _ ↦ hrξ_pos ξ
    · exact one_pos
  refine ⟨r', hr'_pos, fun γ hγ ξ' ↦ ?_⟩
  have hmem : ξ' ∈ ⋃ ξ ∈ s, O ξ := hs (Set.mem_univ ξ')
  obtain ⟨ξ, hξs, hξ'O⟩ := Set.mem_iUnion₂.mp hmem
  have hs_ne : s.Nonempty := ⟨ξ, hξs⟩
  have hr'_le : r' ≤ rξ ξ := by
    dsimp [r']
    rw [dite_eq_left_of_eq_true (eq_true hs_ne)]
    exact Finset.inf'_le rξ hξs
  have h1 := hbound ξ γ (Metric.ball_subset_ball hr'_le hγ) ξ' hξ'O
  have h2 := hbound ξ γStar (Metric.mem_ball_self (hrξ_pos ξ)) ξ' hξ'O
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

end TubeEstimates

section KKTAndBounds

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace F]

omit [FiniteDimensional ℝ E] in
private lemma exists_inner_pos_of_zero_notMem_compact_convex' {C : Set E}
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) (h0 : (0 : E) ∉ C) :
    ∃ pStar ∈ C, 0 < ‖pStar‖ ^ 2 ∧ ∀ p ∈ C, ‖pStar‖ ^ 2 ≤ ⟪pStar, p⟫_ℝ := by
  have hdist_cont : ContinuousOn (fun p : E ↦ dist (0 : E) p) C :=
    (continuous_dist.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨pStar, hpStarC, hpStar_min⟩ := hC_comp.exists_isMinOn hC_ne hdist_cont
  have hpStar_ne : pStar ≠ 0 := fun h ↦ h0 (h ▸ hpStarC)
  have hnorm_pos : 0 < ‖pStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpStar_ne)
  refine ⟨pStar, hpStarC, hnorm_pos, fun p hpC ↦ ?_⟩
  have hball : ∀ t : ℝ, 0 < t → t ≤ 1 →
      2 * ⟪pStar, pStar - p⟫_ℝ ≤ t * ‖p - pStar‖ ^ 2 := by
    intro t ht0 ht1
    have hconv_mem : pStar + t • (p - pStar) ∈ C := by
      have heq : pStar + t • (p - pStar) = (1 - t) • pStar + t • p := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact hC_conv hpStarC hpC (by linarith) ht0.le (by ring)
    have hmin := hpStar_min hconv_mem
    change dist (0 : E) pStar ≤ dist (0 : E) (pStar + t • (p - pStar)) at hmin
    have hsq : ‖pStar‖ ^ 2 ≤ ‖pStar + t • (p - pStar)‖ ^ 2 := by
      simpa [dist_zero_left] using pow_le_pow_left₀ dist_nonneg hmin 2
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht0.le, real_inner_smul_right] at hsq
    have hcomm : ⟪pStar, p - pStar⟫_ℝ = -⟪pStar, pStar - p⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]; ring
    have hdiv : 0 ≤ -2 * ⟪pStar, pStar - p⟫_ℝ + t * ‖p - pStar‖ ^ 2 := by nlinarith [ht0]
    linarith
  have hproj : ⟪pStar, pStar - p⟫_ℝ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set t : ℝ := min 1 (⟪pStar, pStar - p⟫_ℝ / (‖p - pStar‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hle := hball t ht0 (min_le_left _ _)
    have ht_le : t * ‖p - pStar‖ ^ 2 ≤ ⟪pStar, pStar - p⟫_ℝ := by
      have hmin_r : t ≤ ⟪pStar, pStar - p⟫_ℝ / (‖p - pStar‖ ^ 2 + 1) := min_le_right _ _
      calc t * ‖p - pStar‖ ^ 2
          ≤ (⟪pStar, pStar - p⟫_ℝ / (‖p - pStar‖ ^ 2 + 1)) * ‖p - pStar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmin_r (sq_nonneg _)
        _ ≤ (⟪pStar, pStar - p⟫_ℝ / (‖p - pStar‖ ^ 2 + 1)) * (‖p - pStar‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hpos.le (by positivity))
        _ = ⟪pStar, pStar - p⟫_ℝ := div_mul_cancel₀ _ (by positivity)
    linarith
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hproj
  linarith

private lemma continuousOn_gradf_activeMaxSet {Γ : Set E} {Ξ : Set F} {f : C(↥Γ × ↥Ξ, ℝ)}
    {U : Set E} {gradf : E → F → E} (hdiff : IsContGammaDiffAt Γ Ξ f U gradf)
    {γStar : ↥Γ} (hγStar : γStar.1 ∈ outerMinSet Γ Ξ f) :
    ContinuousOn (gradf γStar.1) (activeMaxSet Γ Ξ f γStar) := by
  have hγStar_U : γStar.1 ∈ U := hdiff.2.1 hγStar
  have hcont_sub : Continuous fun ξ : ↥Ξ ↦ gradf γStar.1 ξ.1 :=
    hdiff.2.2.2.1.comp ((continuous_const (y := (⟨γStar.1, hγStar_U⟩ : ↥U))).prodMk continuous_id)
  have hcont_on : ContinuousOn (gradf γStar.1) Ξ :=
    continuousOn_iff_continuous_domRestrict.mpr hcont_sub
  exact hcont_on.mono (activeMaxSet_subset Γ Ξ f γStar)

/-- **Proposition (Existence of Finite Discrete Lagrange Multiplier Measures)**:
for every `γ* ∈ Γ*_f`, `Λ_{≤ n+1}(γ*)` is nonempty and `0 ∈ conv{∇_γ f(γ*, ξ) | ξ ∈ Ξ*_f(γ*)}`. -/
theorem nonempty_activeBoundedMultipliers_and_zero_mem_convexHull {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΞ_ne : Ξ.Nonempty)
    {f : C(↥Γ × ↥Ξ, ℝ)} {U : Set E} {gradf : E → F → E}
    (hdiff : IsContGammaDiffAt Γ Ξ f U gradf) {γStar : ↥Γ} (hγStar : γStar.1 ∈ outerMinSet Γ Ξ f) :
    (activeBoundedMultipliers Γ Ξ f gradf γStar).Nonempty ∧
    (0 : E) ∈ convexHull ℝ (gradf γStar.1 '' activeMaxSet Γ Ξ f γStar) := by
  have hK_ne : (activeMaxSet Γ Ξ f γStar).Nonempty := nonempty_activeMaxSet hΞ_ne f γStar
  have hK_comp : IsCompact (activeMaxSet Γ Ξ f γStar) := isCompact_activeMaxSet f γStar
  have hg_cont : ContinuousOn (gradf γStar.1) (activeMaxSet Γ Ξ f γStar) :=
    continuousOn_gradf_activeMaxSet hdiff hγStar
  obtain ⟨hC_ne, hC_comp, hC_conv⟩ := isCompact_convexHull_image hK_ne hK_comp hg_cont
  have h0_mem : (0 : E) ∈ convexHull ℝ (gradf γStar.1 '' activeMaxSet Γ Ξ f γStar) := by
    by_contra h0_not
    obtain ⟨pStar, _, hκ_pos, hpStar_le⟩ :=
      exists_inner_pos_of_zero_notMem_compact_convex' hC_ne hC_comp hC_conv h0_not
    set κ : ℝ := ‖pStar‖ ^ 2
    let d : E := -pStar
    have hd_act : ∀ ξ ∈ activeMaxSet Γ Ξ f γStar, ⟪gradf γStar.1 ξ, d⟫_ℝ ≤ -κ := by
      intro ξ hξ
      have h1 := hpStar_le (gradf γStar.1 ξ)
        (subset_convexHull ℝ _ (Set.mem_image_of_mem (gradf γStar.1) hξ))
      have hcomm : ⟪gradf γStar.1 ξ, d⟫_ℝ = -⟪pStar, gradf γStar.1 ξ⟫_ℝ := by
        dsimp [d]; rw [inner_neg_right, real_inner_comm]
      linarith
    have hγStar_U : γStar.1 ∈ U := hdiff.2.1 hγStar
    have hcont_grad : Continuous fun ξ : ↥Ξ ↦ ⟪gradf γStar.1 ξ.1, d⟫_ℝ :=
      (hdiff.2.2.2.1.comp
        ((continuous_const (y := (⟨γStar.1, hγStar_U⟩ : ↥U))).prodMk continuous_id)).inner
        continuous_const
    let W_sub : Set ↥Ξ := {ξ : ↥Ξ | ⟪gradf γStar.1 ξ.1, d⟫_ℝ < -κ / 2}
    have hW_open : IsOpen W_sub := isOpen_lt hcont_grad continuous_const
    obtain ⟨r₁, hr₁_pos, hr₁_subU, _, hmean⟩ :=
      tube_grad_estimate_and_mean_value hdiff hγStar (δ := κ / 4) (by positivity) d
    have hV_eq : minimaxValue Γ Ξ f = innerSupVal Γ Ξ f γStar :=
      minimaxValue_eq_innerSupVal hγStar
    have hr₀_exists : ∃ r₀ > 0, ∀ (γ : ↥Γ), γ.1 ∈ Metric.ball γStar.1 r₀ →
        ∀ (ξ : ↥Ξ), ξ ∉ W_sub → f (γ, ξ) < minimaxValue Γ Ξ f := by
      by_cases hKW : (W_subᶜ : Set ↥Ξ).Nonempty
      · have hKW_closed : IsClosed (W_subᶜ : Set ↥Ξ) := hW_open.isClosed_compl
        have hKW_comp : IsCompact (W_subᶜ : Set ↥Ξ) := hKW_closed.isCompact
        have hcont_f : ContinuousOn (fun ξ : ↥Ξ ↦ f (γStar, ξ)) (W_subᶜ) :=
          (f.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        obtain ⟨ξm, hξmKW, hmax⟩ := hKW_comp.exists_isMaxOn hKW hcont_f
        set m : ℝ := f (γStar, ξm)
        have hm_lt : m < minimaxValue Γ Ξ f := by
          rw [hV_eq]
          refine lt_of_le_of_ne (le_innerSupVal f γStar ξm) fun heq ↦ ?_
          have hact : ξm.1 ∈ activeMaxSet Γ Ξ f γStar := ⟨ξm.2, heq⟩
          have hle_k := hd_act ξm.1 hact
          have hnot : ¬ (⟪gradf γStar.1 ξm.1, d⟫_ℝ < -κ / 2) := hξmKW
          linarith
        obtain ⟨r₀, hr₀_pos, hr₀_close⟩ :=
          tube_continuousMap_close f γStar (δ := (minimaxValue Γ Ξ f - m) / 2) (by linarith)
        refine ⟨r₀, hr₀_pos, fun γ hγ ξ hξW ↦ ?_⟩
        have hm_le : f (γStar, ξ) ≤ m := hmax hξW
        have hlt := (abs_lt.mp (hr₀_close γ hγ ξ)).2
        linarith
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hKW
        exact ⟨1, one_pos, fun _ _ ξ hξW ↦ False.elim (hξW (hKW.symm ▸ Set.mem_univ ξ))⟩
    obtain ⟨r₀, hr₀_pos, hr₀_bound⟩ := hr₀_exists
    set t : ℝ := min r₁ r₀ / (2 * (‖d‖ + 1))
    have ht_pos : 0 < t := by positivity
    have hball_r₁ : ∀ s ∈ Set.Icc (0 : ℝ) 1, γStar.1 + (s * t) • d ∈ Metric.ball γStar.1 r₁ := by
      intro s hsI
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        (mul_nonneg hsI.1 ht_pos.le)]
      calc s * t * ‖d‖
          ≤ 1 * (t * ‖d‖) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hsI.2 (mul_nonneg ht_pos.le (norm_nonneg d))
        _ = (min r₁ r₀ / 2) * (‖d‖ / (‖d‖ + 1)) := by dsimp [t]; field_simp
        _ < r₁ := by
            have hdiv_lt : ‖d‖ / (‖d‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            have hle_min : min r₁ r₀ / 2 ≤ r₁ / 2 := by linarith [min_le_left r₁ r₀]
            have hdiv_nn : 0 ≤ ‖d‖ / (‖d‖ + 1) := by positivity
            have hmin_nn : 0 ≤ min r₁ r₀ / 2 := by positivity
            nlinarith [hr₁_pos]
    have hball_r₀ : γStar.1 + t • d ∈ Metric.ball γStar.1 r₀ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc t * ‖d‖
          = (min r₁ r₀ / 2) * (‖d‖ / (‖d‖ + 1)) := by dsimp [t]; field_simp
        _ < r₀ := by
            have hdiv_lt : ‖d‖ / (‖d‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
            have hle_min : min r₁ r₀ / 2 ≤ r₀ / 2 := by linarith [min_le_right r₁ r₀]
            have hdiv_nn : 0 ≤ ‖d‖ / (‖d‖ + 1) := by positivity
            have hmin_nn : 0 ≤ min r₁ r₀ / 2 := by positivity
            nlinarith [hr₀_pos]
    have hγt_U : γStar.1 + t • d ∈ U := hr₁_subU (by simpa using hball_r₁ 1 ⟨zero_le_one, le_rfl⟩)
    have hγt_Γ : γStar.1 + t • d ∈ Γ := interior_subset (hdiff.2.2.1 hγt_U)
    have hpt_lt : ∀ ξ : ↥Ξ, f (⟨γStar.1 + t • d, hγt_Γ⟩, ξ) < minimaxValue Γ Ξ f := by
      intro ξ
      by_cases hξW : ξ ∈ W_sub
      · have hmv := hmean γStar.1 t ht_pos hball_r₁ ξ hγt_Γ γStar.2
        have hlt_mv := (abs_le.mp hmv).2
        have hf_le : f (γStar, ξ) ≤ minimaxValue Γ Ξ f := by
          rw [hV_eq]; exact le_innerSupVal f γStar ξ
        have hg_lt : ⟪gradf γStar.1 ξ.1, d⟫_ℝ < -κ / 2 := hξW
        nlinarith [ht_pos]
      · exact hr₀_bound ⟨γStar.1 + t • d, hγt_Γ⟩ hball_r₀ ξ hξW
    have : Nonempty ↥Ξ := hΞ_ne.to_subtype
    obtain ⟨ξ₁, hξ₁_act⟩ := nonempty_activeMaxSet hΞ_ne f ⟨γStar.1 + t • d, hγt_Γ⟩
    have hM_lt : innerSupVal Γ Ξ f ⟨γStar.1 + t • d, hγt_Γ⟩ < minimaxValue Γ Ξ f := by
      rw [← hξ₁_act.2]
      exact hpt_lt ⟨ξ₁, hξ₁_act.1⟩
    linarith [minimaxValue_le hΞ_ne f ⟨γStar.1 + t • d, hγt_Γ⟩]
  obtain ⟨k, hk1, hk2, lam, ξ, hlam, hsum, hξK, hgsum⟩ :=
    mem_convexHull_image_eq_sum_card_le h0_mem
  let μ : F →₀ ℝ := ∑ i : Fin k, Finsupp.single (ξ i) (lam i)
  have hμ : μ ∈ activeBoundedMultipliers Γ Ξ f gradf γStar :=
    mem_boundedLagrangeMultipliers_iff_exists_sum.mpr
      ⟨k, hk1, hk2, lam, ξ, hlam, hsum, hξK, hgsum, rfl⟩
  exact ⟨⟨μ, hμ⟩, h0_mem⟩

omit [FiniteDimensional ℝ E] in
private lemma bddBelow_activeMultiplier_eval {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ]
    (f η : C(↥Γ × ↥Ξ, ℝ)) (gradf : E → F → E) :
    BddBelow {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      ∃ μ ∈ activeBoundedMultipliers Γ Ξ f gradf γStar,
        r = ∑ ξ ∈ μ.support, μ ξ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ} := by
  classical
  refine ⟨-‖η‖, ?_⟩
  rintro r ⟨γStar, _, μ, hμ, rfl⟩
  have hnn := hμ.1.1
  have hsupp := hμ.1.2.1
  have hsum := hμ.1.2.2.1
  calc -‖η‖
      = ∑ ξ ∈ μ.support, μ ξ * (-‖η‖) := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ ξ ∈ μ.support, μ ξ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ))
            (fun _ ↦ 0) ξ := by
        refine Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_left ?_ (hnn ξ)
        have hξΞ : ξ ∈ Ξ := activeMaxSet_subset Γ Ξ f γStar (hsupp hξ)
        rw [Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ⟨ξ, hξΞ⟩]
        exact (abs_le.mp (η.norm_coe_le_norm (γStar, ⟨ξ, hξΞ⟩))).1

private lemma bddBelow_sup_activeMultiplier_eval {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΞ_ne : Ξ.Nonempty)
    {f : C(↥Γ × ↥Ξ, ℝ)} {U : Set E} {gradf : E → F → E}
    (hdiff : IsContGammaDiffAt Γ Ξ f U gradf) (η : C(↥Γ × ↥Ξ, ℝ)) :
    BddBelow {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      r = sSup ((fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ *
        Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ) ''
        activeBoundedMultipliers Γ Ξ f gradf γStar)} := by
  refine ⟨-‖η‖, ?_⟩
  rintro r ⟨γStar, hγStar, rfl⟩
  obtain ⟨μ, hμ⟩ := (nonempty_activeBoundedMultipliers_and_zero_mem_convexHull hΞ_ne hdiff hγStar).1
  have hnn := hμ.1.1
  have hsupp := hμ.1.2.1
  have hsum := hμ.1.2.2.1
  have hle_μ : -‖η‖ ≤ ∑ ξ ∈ μ.support, μ ξ *
      Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ := by
    calc -‖η‖
        = ∑ ξ ∈ μ.support, μ ξ * (-‖η‖) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ ξ ∈ μ.support, μ ξ *
            Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ))
              (fun _ ↦ 0) ξ := by
          refine Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_left ?_ (hnn ξ)
          have hξΞ : ξ ∈ Ξ := activeMaxSet_subset Γ Ξ f γStar (hsupp hξ)
          rw [Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γStar, ζ))
            (fun _ ↦ 0) ⟨ξ, hξΞ⟩]
          exact (abs_le.mp (η.norm_coe_le_norm (γStar, ⟨ξ, hξΞ⟩))).1
  have hbdd : BddAbove ((fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ *
      Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ) ''
      activeBoundedMultipliers Γ Ξ f gradf γStar) := by
    refine ⟨‖η‖, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    calc ∑ ξ ∈ ν.support, ν ξ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ
        ≤ ∑ ξ ∈ ν.support, ν ξ * ‖η‖ := by
          refine Finset.sum_le_sum fun ξ hξ ↦ mul_le_mul_of_nonneg_left ?_ (hν.1.1 ξ)
          have hξΞ : ξ ∈ Ξ := activeMaxSet_subset Γ Ξ f γStar (hν.1.2.1 hξ)
          rw [Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γStar, ζ))
            (fun _ ↦ 0) ⟨ξ, hξΞ⟩]
          exact (abs_le.mp (η.norm_coe_le_norm (γStar, ⟨ξ, hξΞ⟩))).2
      _ = ‖η‖ := by rw [← Finset.sum_mul, hν.1.2.2.1, one_mul]
  exact hle_μ.trans (le_csSup hbdd (Set.mem_image_of_mem _ hμ))

/-- **Theorem (Bonnans–Shapiro Two-Sided Directional Derivative Bounds)**:
without assuming uniqueness of multipliers, the Hadamard lower and upper directional derivatives
of `V` at `f` along `η` satisfy the two-sided multiplier minimax bounds over `γ* ∈ Γ*_f` and
`μ ∈ Λ_{≤ n+1}(γ*)`. -/
theorem two_sided_bounds_minimaxValue {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΓ_ne : Γ.Nonempty) (hΞ_ne : Ξ.Nonempty)
    {f : C(↥Γ × ↥Ξ, ℝ)} {U : Set E} {gradf : E → F → E}
    (hdiff : IsContGammaDiffAt Γ Ξ f U gradf) (η : C(↥Γ × ↥Ξ, ℝ)) :
    sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      ∃ μ ∈ activeBoundedMultipliers Γ Ξ f gradf γStar,
        r = ∑ ξ ∈ μ.support, μ ξ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ} ≤
      Filter.liminf (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) ∧
    Filter.liminf (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) ≤
      Filter.limsup (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) ∧
    Filter.limsup (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) ≤
      sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
        r = sSup ((fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ) ''
          activeBoundedMultipliers Γ Ξ f gradf γStar)} := by
  let qH : ℝ × C(↥Γ × ↥Ξ, ℝ) → ℝ := fun p ↦
    (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1
  let qD : ℝ → ℝ := fun t ↦ (minimaxValue Γ Ξ (f + t • η) - minimaxValue Γ Ξ f) / t
  have hB_H_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) qH := by
    refine ⟨‖η‖ + 1, ?_⟩
    rw [Filter.eventually_map]
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hball : ∀ᶠ η' : C(↥Γ × ↥Ξ, ℝ) in 𝓝 η, ‖η'‖ ≤ ‖η‖ + 1 := by
      filter_upwards [Metric.ball_mem_nhds η one_pos] with η' hη'
      rw [Metric.mem_ball, dist_eq_norm] at hη'
      linarith [norm_sub_norm_le η' η]
    filter_upwards [Filter.Eventually.prod_mk hpos hball] with p ⟨ht, hη'⟩
    have hlip := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + p.1 • p.2) f
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    have hle := (abs_le.mp hlip).2
    rw [div_le_iff₀ ht]
    nlinarith
  have hB_H_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) qH := by
    refine ⟨-(‖η‖ + 1), ?_⟩
    rw [Filter.eventually_map]
    have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hball : ∀ᶠ η' : C(↥Γ × ↥Ξ, ℝ) in 𝓝 η, ‖η'‖ ≤ ‖η‖ + 1 := by
      filter_upwards [Metric.ball_mem_nhds η one_pos] with η' hη'
      rw [Metric.mem_ball, dist_eq_norm] at hη'
      linarith [norm_sub_norm_le η' η]
    filter_upwards [Filter.Eventually.prod_mk hpos hball] with p ⟨ht, hη'⟩
    have hlip := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + p.1 • p.2) f
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    have hge := (abs_le.mp hlip).1
    change -(‖η‖ + 1) ≤ qH p
    dsimp [qH]
    rw [le_div_iff₀ ht]
    nlinarith
  have hB_D_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) qD := by
    refine ⟨‖η‖, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hlip := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + t • η) f
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    rw [div_le_iff₀ ht]
    linarith [(abs_le.mp hlip).2]
  have hB_D_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) qD := by
    refine ⟨-‖η‖, ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hlip := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + t • η) f
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
    change -‖η‖ ≤ qD t
    dsimp [qD]
    rw [le_div_iff₀ ht]
    linarith [(abs_le.mp hlip).1]
  have hmid : Filter.liminf qH (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) ≤
      Filter.limsup qH (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) :=
    Filter.liminf_le_limsup hB_H_le hB_H_ge
  have hlower : sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      ∃ μ ∈ activeBoundedMultipliers Γ Ξ f gradf γStar,
        r = ∑ ξ ∈ μ.support, μ ξ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ} ≤
      Filter.liminf qH (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) := by
    rw [liminf_hadamard_minimaxValue_eq_dini hΓ_ne hΞ_ne f η]
    set L_low : ℝ := sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      ∃ μ ∈ activeBoundedMultipliers Γ Ξ f gradf γStar,
        r = ∑ ξ ∈ μ.support, μ ξ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ}
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (L_low - Filter.liminf qD (𝓝[>] (0 : ℝ))) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlt_b : Filter.liminf qD (𝓝[>] (0 : ℝ)) < L_low - 3 * δ := by
      dsimp [δ]; linarith
    have hfreq : ∃ᶠ t : ℝ in 𝓝[>] (0 : ℝ), qD t < L_low - 3 * δ := by
      by_contra hnot
      have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), L_low - 3 * δ ≤ qD t := by
        rw [Filter.not_frequently] at hnot
        exact hnot.mono fun t ht ↦ le_of_not_gt ht
      have hle := Filter.le_liminf_of_le (f := 𝓝[>] (0 : ℝ)) hB_D_le.isCoboundedUnder_ge hev
      linarith
    have hseq_ex : ∀ j : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / (j + 1 : ℝ) ∧ qD t < L_low - 3 * δ := by
      intro j
      have hmem : Set.Ioo (0 : ℝ) (1 / (j + 1 : ℝ)) ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT (one_div_pos.mpr (by positivity))
      obtain ⟨t, ht_lt, ht_mem⟩ := (hfreq.and_eventually hmem).exists
      exact ⟨t, ht_mem.1, ht_mem.2, ht_lt⟩
    choose t ht_pos ht_ub ht_q using hseq_ex
    have ht_zero : Tendsto t atTop (𝓝 (0 : ℝ)) := by
      refine squeeze_zero (fun j ↦ (ht_pos j).le) (fun j ↦ (ht_ub j).le) ?_
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hγj_ex : ∀ j : ℕ, ∃ γ : ↥Γ, γ.1 ∈ outerMinSet Γ Ξ (f + t j • η) := fun j ↦
      let ⟨γ, hγ, heq⟩ := nonempty_outerMinSet hΓ_ne hΞ_ne (f + t j • η)
      ⟨⟨γ, hγ⟩, ⟨hγ, heq⟩⟩
    choose γ_seq hγ_seq using hγj_ex
    have hcomp_Γ : IsCompact (Set.univ : Set ↥Γ) := isCompact_univ
    obtain ⟨γStar, -, φ, hφ_mono, hγ_tendsto⟩ :=
      hcomp_Γ.tendsto_subseq (fun j ↦ Set.mem_univ (γ_seq j))
    have hM_tendsto : Tendsto (fun j ↦ innerSupVal Γ Ξ f (γ_seq (φ j))) atTop
        (𝓝 (innerSupVal Γ Ξ f γStar)) :=
      (continuous_innerSupVal hΞ_ne f).continuousAt.tendsto.comp hγ_tendsto
    have hV_tendsto : Tendsto (fun j ↦ minimaxValue Γ Ξ (f + t (φ j) • η)) atTop
        (𝓝 (minimaxValue Γ Ξ f)) := by
      have hcont_V : Continuous (minimaxValue Γ Ξ) := by
        rw [Metric.continuous_iff]
        intro φ₀ ε hε
        refine ⟨ε, hε, fun ψ hψ ↦ ?_⟩
        rw [Real.dist_eq]
        rw [dist_eq_norm] at hψ
        exact (abs_minimaxValue_sub_le hΓ_ne hΞ_ne ψ φ₀).trans_lt hψ
      have hfn_tendsto : Tendsto (fun j ↦ f + t (φ j) • η) atTop (𝓝 f) := by
        have ht_sub : Tendsto (fun j ↦ t (φ j)) atTop (𝓝 (0 : ℝ)) :=
          ht_zero.comp hφ_mono.tendsto_atTop
        simpa using (tendsto_const_nhds (x := f)).add
          (ht_sub.smul (tendsto_const_nhds (x := η)))
      exact hcont_V.continuousAt.tendsto.comp hfn_tendsto
    have hdiff_zero : Tendsto (fun j ↦
        minimaxValue Γ Ξ (f + t (φ j) • η) - innerSupVal Γ Ξ f (γ_seq (φ j))) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have ht_sub : Tendsto (fun j ↦ t (φ j)) atTop (𝓝 (0 : ℝ)) :=
        ht_zero.comp hφ_mono.tendsto_atTop
      have hsmall : ∀ᶠ j in atTop, t (φ j) * (‖η‖ + 1) < ε := by
        have hmul := ht_sub.mul_const (‖η‖ + 1)
        rw [zero_mul] at hmul
        refine (Metric.tendsto_nhds.mp hmul ε hε).mono fun j hj ↦ ?_
        have hn : 0 ≤ t (φ j) * (‖η‖ + 1) := mul_nonneg (ht_pos (φ j)).le (by positivity)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hn] at hj
        exact hj
      filter_upwards [hsmall] with j hj
      have heq_M : minimaxValue Γ Ξ (f + t (φ j) • η) =
          innerSupVal Γ Ξ (f + t (φ j) • η) (γ_seq (φ j)) :=
        minimaxValue_eq_innerSupVal (hγ_seq (φ j))
      rw [heq_M, Real.dist_eq, sub_zero]
      have hlip_M : |innerSupVal Γ Ξ (f + t (φ j) • η) (γ_seq (φ j)) -
          innerSupVal Γ Ξ f (γ_seq (φ j))| ≤ t (φ j) * ‖η‖ := by
        have : Nonempty ↥Ξ := hΞ_ne.to_subtype
        rw [abs_sub_le_iff]
        have hpair : ∀ (a b : C(↥Γ × ↥Ξ, ℝ)),
            innerSupVal Γ Ξ a (γ_seq (φ j)) - innerSupVal Γ Ξ b (γ_seq (φ j)) ≤ ‖a - b‖ := by
          intro a b
          have hsup : innerSupVal Γ Ξ a (γ_seq (φ j)) ≤
              innerSupVal Γ Ξ b (γ_seq (φ j)) + ‖a - b‖ := by
            refine ciSup_le fun ξ ↦ ?_
            have hpt : a (γ_seq (φ j), ξ) - b (γ_seq (φ j), ξ) ≤ ‖a - b‖ :=
              (le_abs_self _).trans
                (by simpa [ContinuousMap.sub_apply] using (a - b).norm_coe_le_norm _)
            linarith [le_innerSupVal b (γ_seq (φ j)) ξ]
          linarith
        have h1 := hpair (f + t (φ j) • η) f
        have h2 := hpair f (f + t (φ j) • η)
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (ht_pos (φ j)).le] at h1
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (ht_pos (φ j)).le] at h2
        exact ⟨h1, h2⟩
      calc |innerSupVal Γ Ξ (f + t (φ j) • η) (γ_seq (φ j)) -
            innerSupVal Γ Ξ f (γ_seq (φ j))|
          ≤ t (φ j) * ‖η‖ := hlip_M
        _ ≤ t (φ j) * (‖η‖ + 1) := by nlinarith [(ht_pos (φ j)).le]
        _ < ε := hj
    have hM_eq_V : innerSupVal Γ Ξ f γStar = minimaxValue Γ Ξ f := by
      have h1 : Tendsto (fun j ↦ innerSupVal Γ Ξ f (γ_seq (φ j))) atTop
          (𝓝 (minimaxValue Γ Ξ f)) := by
        have heq : (fun j ↦ innerSupVal Γ Ξ f (γ_seq (φ j))) =
            fun j ↦ minimaxValue Γ Ξ (f + t (φ j) • η) -
              (minimaxValue Γ Ξ (f + t (φ j) • η) - innerSupVal Γ Ξ f (γ_seq (φ j))) := by
          ext j; ring
        rw [heq]
        simpa using hV_tendsto.sub hdiff_zero
      exact tendsto_nhds_unique hM_tendsto h1
    have hγStar_opt : γStar.1 ∈ outerMinSet Γ Ξ f := ⟨γStar.2, hM_eq_V⟩
    have hK_ne := nonempty_activeMaxSet hΞ_ne f γStar
    have hK_comp := isCompact_activeMaxSet f γStar
    have hg_cont := continuousOn_gradf_activeMaxSet hdiff hγStar_opt
    have hΛ_ne :
        (discreteLagrangeMultipliers (activeMaxSet Γ Ξ f γStar) (gradf γStar.1)).Nonempty :=
      let ⟨μ, hμ⟩ := (nonempty_activeBoundedMultipliers_and_zero_mem_convexHull
        hΞ_ne hdiff hγStar_opt).1
      ⟨μ, hμ.1⟩
    let evalH : F → ℝ :=
      Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0)
    have hevalH_cont : ContinuousOn (-evalH) (activeMaxSet Γ Ξ f γStar) := by
      have hcont_η : Continuous fun ξ : ↥Ξ ↦ -η (γStar, ξ) :=
        (η.continuous.comp (continuous_const.prodMk continuous_id)).neg
      have hcont_on : ContinuousOn (-evalH) Ξ := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcont_η.congr fun ξ ↦ ?_
        dsimp [evalH]
        congr 1
        exact (Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γStar, ζ))
          (fun _ ↦ 0) ξ).symm
      exact hcont_on.mono (activeMaxSet_subset Γ Ξ f γStar)
    have hα_le : lagrangeMultiplierSup (activeMaxSet Γ Ξ f γStar) (gradf γStar.1) (-evalH) ≤
        -L_low := by
      rw [(lagrangeMultiplierSup_props hK_ne hK_comp hg_cont hevalH_cont hΛ_ne).1]
      refine csSup_le ?_ ?_
      · obtain ⟨μ, hμ⟩ := (nonempty_activeBoundedMultipliers_and_zero_mem_convexHull
          hΞ_ne hdiff hγStar_opt).1
        exact ⟨_, μ, hμ, rfl⟩
      · rintro _ ⟨μ, hμ, rfl⟩
        have hlow : L_low ≤ ∑ ξ ∈ μ.support, μ ξ * evalH ξ :=
          csInf_le (bddBelow_activeMultiplier_eval f η gradf) ⟨γStar, hγStar_opt, μ, hμ, rfl⟩
        have heq_neg : ∑ ξ ∈ μ.support, μ ξ * (-evalH) ξ =
            -(∑ ξ ∈ μ.support, μ ξ * evalH ξ) := by
          simp [mul_neg, Finset.sum_neg_distrib]
        linarith
    obtain ⟨d, hd⟩ := exists_inner_add_lt_lagrangeMultiplierSup_add hK_ne hK_comp hg_cont
      hevalH_cont hΛ_ne hδ
    have hd_act : ∀ ξ ∈ activeMaxSet Γ Ξ f γStar,
        ⟪gradf γStar.1 ξ, d⟫_ℝ - evalH ξ < -L_low + δ := fun ξ hξ ↦ by
      have h1 := hd ξ hξ
      change ⟪gradf γStar.1 ξ, d⟫_ℝ + (-evalH ξ) < _ at h1
      linarith
    have hγStar_U : γStar.1 ∈ U := hdiff.2.1 hγStar_opt
    have hcont_W : Continuous fun ξ : ↥Ξ ↦ ⟪gradf γStar.1 ξ.1, d⟫_ℝ - η (γStar, ξ) :=
      ((hdiff.2.2.2.1.comp
        ((continuous_const (y := (⟨γStar.1, hγStar_U⟩ : ↥U))).prodMk continuous_id)).inner
        continuous_const).sub
        (η.continuous.comp (continuous_const.prodMk continuous_id))
    let W_sub : Set ↥Ξ := {ξ : ↥Ξ | ⟪gradf γStar.1 ξ.1, d⟫_ℝ - η (γStar, ξ) < -L_low + δ}
    have hW_open : IsOpen W_sub := isOpen_lt hcont_W continuous_const
    obtain ⟨r₁, hr₁_pos, hr₁_subU, _, hmean⟩ :=
      tube_grad_estimate_and_mean_value hdiff hγStar_opt hδ d
    obtain ⟨r₂, hr₂_pos, hr₂_close⟩ := tube_continuousMap_close η γStar hδ
    have hr₀_ex : ∃ r₀ > 0, ∀ (γ : ↥Γ), γ.1 ∈ Metric.ball γStar.1 r₀ →
        ∀ (ξ : ↥Ξ), ξ ∉ W_sub → f (γ, ξ) < minimaxValue Γ Ξ f := by
      by_cases hKW : (W_subᶜ : Set ↥Ξ).Nonempty
      · have hKW_comp : IsCompact (W_subᶜ : Set ↥Ξ) := hW_open.isClosed_compl.isCompact
        have hcont_f : ContinuousOn (fun ξ : ↥Ξ ↦ f (γStar, ξ)) (W_subᶜ) :=
          (f.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        obtain ⟨ξm, hξmKW, hmax⟩ := hKW_comp.exists_isMaxOn hKW hcont_f
        set m : ℝ := f (γStar, ξm)
        have hm_lt : m < minimaxValue Γ Ξ f := by
          rw [← hM_eq_V]
          refine lt_of_le_of_ne (le_innerSupVal f γStar ξm) fun heq ↦ ?_
          have hact : ξm.1 ∈ activeMaxSet Γ Ξ f γStar := ⟨ξm.2, heq⟩
          have h1 := hd_act ξm.1 hact
          have hdif : evalH ξm.1 = η (γStar, ξm) :=
            Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξm
          have hnot : ¬ (⟪gradf γStar.1 ξm.1, d⟫_ℝ - η (γStar, ξm) < -L_low + δ) := hξmKW
          linarith
        obtain ⟨r₀, hr₀_pos, hr₀_close⟩ :=
          tube_continuousMap_close f γStar (δ := (minimaxValue Γ Ξ f - m) / 2) (by linarith)
        refine ⟨r₀, hr₀_pos, fun γ hγ ξ hξW ↦ ?_⟩
        have hm_le : f (γStar, ξ) ≤ m := hmax hξW
        have hlt := (abs_lt.mp (hr₀_close γ hγ ξ)).2
        linarith
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hKW
        exact ⟨1, one_pos, fun _ _ ξ hξW ↦ False.elim (hξW (hKW.symm ▸ Set.mem_univ ξ))⟩
    obtain ⟨r₀, hr₀_pos, hr₀_bound⟩ := hr₀_ex
    set ρ : ℝ := min (min (r₀ / 2) (r₁ / 2)) r₂
    have hρ_pos : 0 < ρ := by positivity
    have hγ_close : ∀ᶠ j in atTop, γ_seq (φ j) ∈ Metric.ball γStar ρ :=
      Metric.tendsto_nhds.mp hγ_tendsto ρ hρ_pos
    have ht_close : ∀ᶠ j in atTop, t (φ j) * ‖d‖ < min (r₀ / 2) (r₁ / 2) := by
      have ht_sub := (ht_zero.comp hφ_mono.tendsto_atTop).mul_const ‖d‖
      rw [zero_mul] at ht_sub
      refine (Metric.tendsto_nhds.mp ht_sub (min (r₀ / 2) (r₁ / 2)) (by positivity)).mono
        fun j hj ↦ ?_
      have hn : 0 ≤ t (φ j) * ‖d‖ := mul_nonneg (ht_pos (φ j)).le (norm_nonneg d)
      rw [Real.dist_eq, sub_zero] at hj
      change |t (φ j) * ‖d‖| < _ at hj
      rwa [abs_of_nonneg hn] at hj
    obtain ⟨j, hjγ, hjt⟩ := (hγ_close.and ht_close).exists
    set γj : ↥Γ := γ_seq (φ j)
    set tj : ℝ := t (φ j)
    have hγj_dist : dist γj.1 γStar.1 < ρ := hjγ
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, γj.1 + (s * tj) • d ∈ Metric.ball γStar.1 r₁ := by
      intro s hsI
      rw [Metric.mem_ball]
      calc dist (γj.1 + (s * tj) • d) γStar.1
          ≤ dist (γj.1 + (s * tj) • d) γj.1 + dist γj.1 γStar.1 := dist_triangle _ _ _
        _ = ‖(s * tj) • d‖ + dist γj.1 γStar.1 := by
            rw [dist_eq_norm, add_sub_cancel_left]
        _ = s * (tj * ‖d‖) + dist γj.1 γStar.1 := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hsI.1 (ht_pos (φ j)).le), mul_assoc]
        _ ≤ 1 * (tj * ‖d‖) + dist γj.1 γStar.1 := by
            have hle : s * (tj * ‖d‖) ≤ 1 * (tj * ‖d‖) :=
              mul_le_mul_of_nonneg_right hsI.2 (mul_nonneg (ht_pos (φ j)).le (norm_nonneg d))
            linarith
        _ = tj * ‖d‖ + dist γj.1 γStar.1 := by rw [one_mul]
        _ < min (r₀ / 2) (r₁ / 2) + ρ := add_lt_add hjt hγj_dist
        _ ≤ r₁ / 2 + r₁ / 2 := by
            linarith [min_le_right (r₀ / 2) (r₁ / 2),
              (min_le_left (min (r₀ / 2) (r₁ / 2)) r₂).trans (min_le_right (r₀ / 2) (r₁ / 2))]
        _ = r₁ := by ring
    have hγjt_r₀ : γj.1 + tj • d ∈ Metric.ball γStar.1 r₀ := by
      rw [Metric.mem_ball]
      calc dist (γj.1 + tj • d) γStar.1
          ≤ dist (γj.1 + tj • d) γj.1 + dist γj.1 γStar.1 := dist_triangle _ _ _
        _ = tj * ‖d‖ + dist γj.1 γStar.1 := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (ht_pos (φ j)).le]
        _ < min (r₀ / 2) (r₁ / 2) + ρ := add_lt_add hjt hγj_dist
        _ ≤ r₀ / 2 + r₀ / 2 := by
            linarith [min_le_left (r₀ / 2) (r₁ / 2),
              (min_le_left (min (r₀ / 2) (r₁ / 2)) r₂).trans (min_le_left (r₀ / 2) (r₁ / 2))]
        _ = r₀ := by ring
    have hγjt_U : γj.1 + tj • d ∈ U := hr₁_subU (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)
    have hγjt_Γ : γj.1 + tj • d ∈ Γ := interior_subset (hdiff.2.2.1 hγjt_U)
    have hpt_lt : ∀ ξ : ↥Ξ, f (⟨γj.1 + tj • d, hγjt_Γ⟩, ξ) < minimaxValue Γ Ξ f := by
      intro ξ
      by_cases hξW : ξ ∈ W_sub
      · have hmv := hmean γj.1 tj (ht_pos (φ j)) hseg ξ hγjt_Γ γj.2
        have hf_mv := (abs_le.mp hmv).2
        have hη_cl := (abs_lt.mp (hr₂_close γj
          (Metric.ball_subset_ball (min_le_right _ _) hγj_dist) ξ)).1
        have hfη_le : f (γj, ξ) + tj * η (γj, ξ) ≤
            minimaxValue Γ Ξ f + tj * (L_low - 3 * δ) := by
          have h1 : f (γj, ξ) + tj * η (γj, ξ) = (f + tj • η) (γj, ξ) := rfl
          have h2 : (f + tj • η) (γj, ξ) ≤ innerSupVal Γ Ξ (f + tj • η) γj :=
            le_innerSupVal (f + tj • η) γj ξ
          have h3 : innerSupVal Γ Ξ (f + tj • η) γj = minimaxValue Γ Ξ (f + tj • η) :=
            (minimaxValue_eq_innerSupVal (hγ_seq (φ j))).symm
          have h4 : (minimaxValue Γ Ξ (f + tj • η) - minimaxValue Γ Ξ f) / tj < L_low - 3 * δ :=
            ht_q (φ j)
          rw [div_lt_iff₀ (ht_pos (φ j))] at h4
          linarith
        have hw_lt : ⟪gradf γStar.1 ξ.1, d⟫_ℝ - η (γStar, ξ) < -L_low + δ := hξW
        nlinarith [ht_pos (φ j)]
      · exact hr₀_bound ⟨γj.1 + tj • d, hγjt_Γ⟩ hγjt_r₀ ξ hξW
    have : Nonempty ↥Ξ := hΞ_ne.to_subtype
    obtain ⟨ξ₁, hξ₁_act⟩ := nonempty_activeMaxSet hΞ_ne f ⟨γj.1 + tj • d, hγjt_Γ⟩
    have hM_lt : innerSupVal Γ Ξ f ⟨γj.1 + tj • d, hγjt_Γ⟩ < minimaxValue Γ Ξ f := by
      rw [← hξ₁_act.2]
      exact hpt_lt ⟨ξ₁, hξ₁_act.1⟩
    linarith [minimaxValue_le hΞ_ne f ⟨γj.1 + tj • d, hγjt_Γ⟩]
  have hupper : Filter.limsup qH (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) ≤
      sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
        r = sSup ((fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξ) ''
          activeBoundedMultipliers Γ Ξ f gradf γStar)} := by
    rw [limsup_hadamard_minimaxValue_eq_dini hΓ_ne hΞ_ne f η]
    refine le_csInf ?_ ?_
    · obtain ⟨γ₀, hγ₀, heq₀⟩ := nonempty_outerMinSet hΓ_ne hΞ_ne f
      exact ⟨_, ⟨γ₀, hγ₀⟩, ⟨hγ₀, heq₀⟩, rfl⟩
    · rintro _ ⟨γStar, hγStar, rfl⟩
      have hK_ne := nonempty_activeMaxSet hΞ_ne f γStar
      have hK_comp := isCompact_activeMaxSet f γStar
      have hg_cont := continuousOn_gradf_activeMaxSet hdiff hγStar
      have hΛ_ne : (discreteLagrangeMultipliers (activeMaxSet Γ Ξ f γStar)
          (gradf γStar.1)).Nonempty :=
        let ⟨μ, hμ⟩ := (nonempty_activeBoundedMultipliers_and_zero_mem_convexHull
          hΞ_ne hdiff hγStar).1
        ⟨μ, hμ.1⟩
      let evalH : F → ℝ :=
        Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0)
      have hevalH_cont : ContinuousOn evalH (activeMaxSet Γ Ξ f γStar) := by
        have hcont_η : Continuous fun ξ : ↥Ξ ↦ η (γStar, ξ) :=
          η.continuous.comp (continuous_const.prodMk continuous_id)
        have hcont_on : ContinuousOn evalH Ξ := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine hcont_η.congr fun ξ ↦ ?_
          dsimp [evalH]
          exact (Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γStar, ζ))
            (fun _ ↦ 0) ξ).symm
        exact hcont_on.mono (activeMaxSet_subset Γ Ξ f γStar)
      set L_up : ℝ := sSup ((fun μ : F →₀ ℝ ↦ ∑ ξ ∈ μ.support, μ ξ * evalH ξ) ''
        activeBoundedMultipliers Γ Ξ f gradf γStar)
      have hα_eq : lagrangeMultiplierSup (activeMaxSet Γ Ξ f γStar) (gradf γStar.1) evalH = L_up :=
        (lagrangeMultiplierSup_props hK_ne hK_comp hg_cont hevalH_cont hΛ_ne).1
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have heps2 : 0 < ε / 2 := half_pos hε
      obtain ⟨d, hd⟩ := exists_inner_add_lt_lagrangeMultiplierSup_add hK_ne hK_comp hg_cont
        hevalH_cont hΛ_ne heps2
      rw [hα_eq] at hd
      have hγStar_U : γStar.1 ∈ U := hdiff.2.1 hγStar
      have hcont_W : Continuous fun ξ : ↥Ξ ↦ ⟪gradf γStar.1 ξ.1, d⟫_ℝ + η (γStar, ξ) :=
        ((hdiff.2.2.2.1.comp
          ((continuous_const (y := (⟨γStar.1, hγStar_U⟩ : ↥U))).prodMk continuous_id)).inner
          continuous_const).add
          (η.continuous.comp (continuous_const.prodMk continuous_id))
      let W_plus : Set ↥Ξ := {ξ : ↥Ξ | ⟪gradf γStar.1 ξ.1, d⟫_ℝ + η (γStar, ξ) < L_up + ε / 2}
      have hW_open : IsOpen W_plus := isOpen_lt hcont_W continuous_const
      obtain ⟨r₁, hr₁_pos, hr₁_subU, _, hmean⟩ :=
        tube_grad_estimate_and_mean_value hdiff hγStar (δ := ε / 4) (by positivity) d
      obtain ⟨r₂, hr₂_pos, hr₂_close⟩ :=
        tube_continuousMap_close η γStar (δ := ε / 4) (by positivity)
      have hV_eq : minimaxValue Γ Ξ f = innerSupVal Γ Ξ f γStar :=
        minimaxValue_eq_innerSupVal hγStar
      have hr₀_ex : ∃ r₀ > 0, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          ∀ (hγt : γStar.1 + t • d ∈ Γ) (ξ : ↥Ξ),
            γStar.1 + t • d ∈ Metric.ball γStar.1 r₀ → ξ ∉ W_plus →
            f (⟨γStar.1 + t • d, hγt⟩, ξ) + t * η (⟨γStar.1 + t • d, hγt⟩, ξ) ≤
              minimaxValue Γ Ξ f + t * (L_up + ε) := by
        by_cases hKW : (W_plusᶜ : Set ↥Ξ).Nonempty
        · have hKW_comp : IsCompact (W_plusᶜ : Set ↥Ξ) := hW_open.isClosed_compl.isCompact
          have hcont_f : ContinuousOn (fun ξ : ↥Ξ ↦ f (γStar, ξ)) (W_plusᶜ) :=
            (f.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          obtain ⟨ξm, hξmKW, hmax⟩ := hKW_comp.exists_isMaxOn hKW hcont_f
          set m : ℝ := f (γStar, ξm)
          have hm_lt : m < minimaxValue Γ Ξ f := by
            rw [hV_eq]
            refine lt_of_le_of_ne (le_innerSupVal f γStar ξm) fun heq ↦ ?_
            have hact : ξm.1 ∈ activeMaxSet Γ Ξ f γStar := ⟨ξm.2, heq⟩
            have h1 := hd ξm.1 hact
            have hdif : evalH ξm.1 = η (γStar, ξm) :=
              Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0) ξm
            have hnot : ¬ (⟪gradf γStar.1 ξm.1, d⟫_ℝ + η (γStar, ξm) < L_up + ε / 2) := hξmKW
            linarith
          obtain ⟨r₀, hr₀_pos, hr₀_close⟩ :=
            tube_continuousMap_close f γStar (δ := (minimaxValue Γ Ξ f - m) / 2) (by linarith)
          set T₀ : ℝ := (minimaxValue Γ Ξ f - m) / (2 * (‖η‖ + |L_up + ε| + 1))
          have hT₀_pos : 0 < T₀ := by positivity
          refine ⟨r₀, hr₀_pos, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT hT₀_pos] with t ht hγt ξ hball hξW
          have hm_le : f (γStar, ξ) ≤ m := hmax hξW
          have hlt := (abs_lt.mp (hr₀_close ⟨γStar.1 + t • d, hγt⟩ hball ξ)).2
          have hη_le : η (⟨γStar.1 + t • d, hγt⟩, ξ) ≤ ‖η‖ :=
            (abs_le.mp (η.norm_coe_le_norm (⟨γStar.1 + t • d, hγt⟩, ξ))).2
          have ht_mul : t * (‖η‖ + |L_up + ε| + 1) < (minimaxValue Γ Ξ f - m) / 2 := by
            have hlt_T := ht.2
            dsimp [T₀] at hlt_T
            rw [lt_div_iff₀ (by positivity)] at hlt_T
            linarith
          have habs_le : -|L_up + ε| ≤ L_up + ε := neg_abs_le (L_up + ε)
          nlinarith [ht.1]
        · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hKW
          exact ⟨1, one_pos, Filter.Eventually.of_forall fun t hγt ξ _ hξW ↦
            False.elim (hξW (hKW.symm ▸ Set.mem_univ ξ))⟩
      obtain ⟨r₀, hr₀_pos, hr₀_ev⟩ := hr₀_ex
      have hsmall_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          0 < t ∧ t * ‖d‖ < min r₁ (min r₀ r₂) := by
        have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
        have hlt_ball : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            t < min r₁ (min r₀ r₂) / (‖d‖ + 1) := by
          filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hr₁_pos (lt_min hr₀_pos hr₂_pos))
            (by positivity : (0 : ℝ) < ‖d‖ + 1))] with t ht
          exact ht.2
        filter_upwards [hpos, hlt_ball] with t ht0 ht1
        refine ⟨ht0, ?_⟩
        rw [lt_div_iff₀ (by positivity)] at ht1
        nlinarith [norm_nonneg d]
      have hev_t : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), qD t ≤ L_up + ε := by
        filter_upwards [hsmall_t, hr₀_ev] with t ⟨ht_pos, htd_lt⟩ hr₀_pt
        have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, γStar.1 + (s * t) • d ∈ Metric.ball γStar.1 r₁ := by
          intro s hsI
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (mul_nonneg hsI.1 ht_pos.le)]
          calc s * t * ‖d‖
              ≤ 1 * (t * ‖d‖) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right hsI.2 (mul_nonneg ht_pos.le (norm_nonneg d))
            _ = t * ‖d‖ := one_mul _
            _ < min r₁ (min r₀ r₂) := htd_lt
            _ ≤ r₁ := min_le_left _ _
        have hball_r₀ : γStar.1 + t • d ∈ Metric.ball γStar.1 r₀ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          exact htd_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hball_r₂ : γStar.1 + t • d ∈ Metric.ball γStar.1 r₂ := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          exact htd_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hγt_U : γStar.1 + t • d ∈ U := hr₁_subU (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)
        have hγt_Γ : γStar.1 + t • d ∈ Γ := interior_subset (hdiff.2.2.1 hγt_U)
        have hpt_le : ∀ ξ : ↥Ξ, (f + t • η) (⟨γStar.1 + t • d, hγt_Γ⟩, ξ) ≤
            minimaxValue Γ Ξ f + t * (L_up + ε) := by
          intro ξ
          by_cases hξW : ξ ∈ W_plus
          · have hmv := hmean γStar.1 t ht_pos hseg ξ hγt_Γ γStar.2
            have hf_mv := (abs_le.mp hmv).2
            have hη_cl := (abs_lt.mp (hr₂_close ⟨γStar.1 + t • d, hγt_Γ⟩ hball_r₂ ξ)).2
            have hf_le : f (γStar, ξ) ≤ minimaxValue Γ Ξ f := by
              rw [hV_eq]; exact le_innerSupVal f γStar ξ
            have hw_lt : ⟪gradf γStar.1 ξ.1, d⟫_ℝ + η (γStar, ξ) < L_up + ε / 2 := hξW
            change f (⟨γStar.1 + t • d, hγt_Γ⟩, ξ) + t * η (⟨γStar.1 + t • d, hγt_Γ⟩, ξ) ≤ _
            nlinarith [ht_pos]
          · exact hr₀_pt hγt_Γ ξ hball_r₀ hξW
        have : Nonempty ↥Ξ := hΞ_ne.to_subtype
        have hM_le : innerSupVal Γ Ξ (f + t • η) ⟨γStar.1 + t • d, hγt_Γ⟩ ≤
            minimaxValue Γ Ξ f + t * (L_up + ε) := ciSup_le hpt_le
        have hV_le : minimaxValue Γ Ξ (f + t • η) ≤ minimaxValue Γ Ξ f + t * (L_up + ε) :=
          (minimaxValue_le hΞ_ne (f + t • η) ⟨γStar.1 + t • d, hγt_Γ⟩).trans hM_le
        dsimp [qD]
        rw [div_le_iff₀ ht_pos]
        linarith
      exact Filter.limsup_le_of_le (f := 𝓝[>] (0 : ℝ)) hB_D_ge.isCoboundedUnder_le hev_t
  exact ⟨hlower, hmid, hupper⟩

omit [FiniteDimensional ℝ E] in
private lemma sum_finsupp_single_mul {F : Type*} (k : ℕ) (lam : Fin k → ℝ) (ξ : Fin k → F)
    (ψ : F → ℝ) :
    let μ : F →₀ ℝ := ∑ i : Fin k, Finsupp.single (ξ i) (lam i)
    ∑ ζ ∈ μ.support, μ ζ * ψ ζ = ∑ i : Fin k, lam i * ψ (ξ i) := by
  classical
  intro μ
  have happly : ∀ ζ, μ ζ = ∑ i : Fin k, (Finsupp.single (ξ i) (lam i)) ζ := by
    intro ζ
    dsimp [μ]
    induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction <;> simp [*]
  have hsupp_sub : μ.support ⊆ Finset.image ξ Finset.univ := by
    intro ζ hζ
    rw [Finsupp.mem_support_iff, happly ζ] at hζ
    by_contra hnot
    apply hζ
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : ξ i ≠ ζ := fun heq ↦ hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩)
    simp [hne]
  calc ∑ ζ ∈ μ.support, μ ζ * ψ ζ
      = ∑ ζ ∈ Finset.image ξ Finset.univ, μ ζ * ψ ζ := by
        refine Finset.sum_subset hsupp_sub fun ζ _ hnot ↦ ?_
        simp [Finsupp.notMem_support_iff.mp hnot]
    _ = ∑ ζ ∈ Finset.image ξ Finset.univ,
          ∑ i : Fin k, (Finsupp.single (ξ i) (lam i)) ζ * ψ ζ := by
        refine Finset.sum_congr rfl fun ζ _ ↦ ?_
        rw [happly ζ, Finset.sum_mul]
    _ = ∑ i : Fin k, ∑ ζ ∈ Finset.image ξ Finset.univ,
          (Finsupp.single (ξ i) (lam i)) ζ * ψ ζ := Finset.sum_comm
    _ = ∑ i : Fin k, lam i * ψ (ξ i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single (ξ i)]
        · simp
        · intro ζ _ hne; simp [hne.symm]
        · intro hnot
          exact False.elim (hnot (Finset.mem_image_of_mem ξ (Finset.mem_univ i)))

omit [FiniteDimensional ℝ E] in
private lemma tendsto_of_le_liminf_of_limsup_le_real {α : Type*} {l : Filter α}
    {u : α → ℝ} {a : ℝ} (hlow : a ≤ Filter.liminf u l) (hup : Filter.limsup u l ≤ a)
    (hle : Filter.IsBoundedUnder (· ≤ ·) l u) (hge : Filter.IsBoundedUnder (· ≥ ·) l u) :
    Tendsto u l (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ x in l, a - ε < u x := by
    have hlt : a - ε < Filter.liminf u l := by linarith
    rw [Filter.liminf_eq] at hlt
    obtain ⟨b, hb⟩ := hge
    have hne : {c : ℝ | ∀ᶠ x in l, c ≤ u x}.Nonempty := ⟨b, Filter.eventually_map.mp hb⟩
    obtain ⟨c, hc_ev, hc_lt⟩ := exists_lt_of_lt_csSup hne hlt
    exact hc_ev.mono fun x hx ↦ hc_lt.trans_le hx
  have h2 : ∀ᶠ x in l, u x < a + ε := by
    have hlt : Filter.limsup u l < a + ε := by linarith
    rw [Filter.limsup_eq] at hlt
    obtain ⟨b, hb⟩ := hle
    have hne : {c : ℝ | ∀ᶠ x in l, u x ≤ c}.Nonempty := ⟨b, Filter.eventually_map.mp hb⟩
    obtain ⟨c, hc_ev, hc_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact hc_ev.mono fun x hx ↦ hx.trans_lt hc_lt
  filter_upwards [h1, h2] with x hx1 hx2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Theorem (Bonnans–Shapiro Hadamard Directional Differentiability under Unique Multipliers)**:
under interior optimality `Γ*_f ⊆ interior Γ`, continuous partial `γ`-differentiability near
`Γ*_f`, and uniqueness of the finite discrete Lagrange multiplier measure `μ(γ*)` at every
`γ* ∈ Γ*_f`, `V` is Hadamard directionally differentiable at `f` with directional derivative
`V'_f(η) = inf_{γ* ∈ Γ*_f} ∑_{i=1}^{k(γ*)} λ_i(γ*) η(γ*, ξ_i(γ*))`, and the infimand is
continuous on `Γ*_f` and attains its infimum. -/
theorem hasHadamardDeriv_minimaxValue_of_unique {Γ : Set E} {Ξ : Set F}
    [CompactSpace ↥Γ] [CompactSpace ↥Ξ] (hΓ_ne : Γ.Nonempty) (hΞ_ne : Ξ.Nonempty)
    {f : C(↥Γ × ↥Ξ, ℝ)} {U : Set E} {gradf : E → F → E}
    (hdiff : IsContGammaDiffAt Γ Ξ f U gradf)
    (k : ↥Γ → ℕ) (lam : ∀ γStar : ↥Γ, Fin (k γStar) → ℝ) (ξ : ∀ γStar : ↥Γ, Fin (k γStar) → F)
    (huniq : ∀ γStar : ↥Γ, γStar.1 ∈ outerMinSet Γ Ξ f →
      1 ≤ k γStar ∧ k γStar ≤ Module.finrank ℝ E + 1 ∧
      (∀ i, 0 ≤ lam γStar i) ∧ (∑ i, lam γStar i = 1) ∧
      (∀ i, ξ γStar i ∈ activeMaxSet Γ Ξ f γStar) ∧
      (∑ i, lam γStar i • gradf γStar.1 (ξ γStar i) = 0) ∧
      activeDiscreteMultipliers Γ Ξ f gradf γStar =
        {∑ i, Finsupp.single (ξ γStar i) (lam γStar i)})
    (η : C(↥Γ × ↥Ξ, ℝ)) :
    let val : ↥Γ → ℝ := fun γStar ↦ ∑ i : Fin (k γStar), lam γStar i *
      Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η (γStar, ζ)) (fun _ ↦ 0)
        (ξ γStar i)
    let deriv : ℝ := sInf {r : ℝ | ∃ γStar : ↥Γ, γStar.1 ∈ outerMinSet Γ Ξ f ∧ r = val γStar}
    Tendsto (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
        (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) (𝓝 deriv) ∧
    ContinuousOn val {γStar : ↥Γ | γStar.1 ∈ outerMinSet Γ Ξ f} ∧
    ∃ γStar : ↥Γ, γStar.1 ∈ outerMinSet Γ Ξ f ∧ val γStar = deriv := by
  intro val deriv
  have hsingle_bnd : ∀ γStar : ↥Γ, γStar.1 ∈ outerMinSet Γ Ξ f →
      activeBoundedMultipliers Γ Ξ f gradf γStar =
        {∑ i, Finsupp.single (ξ γStar i) (lam γStar i)} := fun γStar hγStar ↦
    (discreteLagrangeMultipliers_eq_singleton_iff_bounded _).mp (huniq γStar hγStar).2.2.2.2.2.2
  have hsum_val : ∀ γStar : ↥Γ, γStar.1 ∈ outerMinSet Γ Ξ f →
      ∀ μ ∈ activeBoundedMultipliers Γ Ξ f gradf γStar,
        ∑ ζ ∈ μ.support, μ ζ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ₀ : ↥Ξ ↦ η (γStar, ζ₀))
            (fun _ ↦ 0) ζ = val γStar := by
    intro γStar hγStar μ hμ
    rw [hsingle_bnd γStar hγStar, Set.mem_singleton_iff] at hμ
    subst hμ
    exact sum_finsupp_single_mul (k γStar) (lam γStar) (ξ γStar) _
  have hlow_eq : sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      ∃ μ ∈ activeBoundedMultipliers Γ Ξ f gradf γStar,
        r = ∑ ζ ∈ μ.support, μ ζ *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ₀ : ↥Ξ ↦ η (γStar, ζ₀))
            (fun _ ↦ 0) ζ} = deriv := by
    congr 1
    ext r
    constructor
    · rintro ⟨γStar, hγStar, μ, hμ, rfl⟩
      exact ⟨γStar, hγStar, hsum_val γStar hγStar μ hμ⟩
    · rintro ⟨γStar, hγStar, rfl⟩
      obtain ⟨μ, hμ⟩ := (nonempty_activeBoundedMultipliers_and_zero_mem_convexHull
        hΞ_ne hdiff hγStar).1
      exact ⟨γStar, hγStar, μ, hμ, (hsum_val γStar hγStar μ hμ).symm⟩
  have hup_eq : sInf {r : ℝ | ∃ (γStar : ↥Γ), γStar.1 ∈ outerMinSet Γ Ξ f ∧
      r = sSup ((fun μ : F →₀ ℝ ↦ ∑ ζ ∈ μ.support, μ ζ *
        Function.extend (Subtype.val : ↥Ξ → F) (fun ζ₀ : ↥Ξ ↦ η (γStar, ζ₀))
          (fun _ ↦ 0) ζ) ''
        activeBoundedMultipliers Γ Ξ f gradf γStar)} = deriv := by
    congr 1
    ext r
    constructor
    · rintro ⟨γStar, hγStar, rfl⟩
      refine ⟨γStar, hγStar, ?_⟩
      rw [hsingle_bnd γStar hγStar, Set.image_singleton, csSup_singleton]
      exact sum_finsupp_single_mul (k γStar) (lam γStar) (ξ γStar) _
    · rintro ⟨γStar, hγStar, rfl⟩
      refine ⟨γStar, hγStar, ?_⟩
      rw [hsingle_bnd γStar hγStar, Set.image_singleton, csSup_singleton]
      exact (sum_finsupp_single_mul (k γStar) (lam γStar) (ξ γStar) _).symm
  have hbounds := two_sided_bounds_minimaxValue hΓ_ne hΞ_ne hdiff η
  rw [hlow_eq, hup_eq] at hbounds
  rcases hbounds with ⟨hlow, _, hup⟩
  have htendsto : Tendsto (fun p : ℝ × C(↥Γ × ↥Ξ, ℝ) ↦
      (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) (𝓝 deriv) := by
    let qH : ℝ × C(↥Γ × ↥Ξ, ℝ) → ℝ := fun p ↦
      (minimaxValue Γ Ξ (f + p.1 • p.2) - minimaxValue Γ Ξ f) / p.1
    change Tendsto qH (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) (𝓝 deriv)
    have hB_H_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) qH := by
      refine ⟨‖η‖ + 1, ?_⟩
      rw [Filter.eventually_map]
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have hball : ∀ᶠ η' : C(↥Γ × ↥Ξ, ℝ) in 𝓝 η, ‖η'‖ ≤ ‖η‖ + 1 := by
        filter_upwards [Metric.ball_mem_nhds η one_pos] with η' hη'
        rw [Metric.mem_ball, dist_eq_norm] at hη'
        linarith [norm_sub_norm_le η' η]
      filter_upwards [Filter.Eventually.prod_mk hpos hball] with p ⟨ht, hη'⟩
      have hlip := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + p.1 • p.2) f
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
      have hle := (abs_le.mp hlip).2
      rw [div_le_iff₀ ht]
      nlinarith
    have hB_H_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 η) qH := by
      refine ⟨-(‖η‖ + 1), ?_⟩
      rw [Filter.eventually_map]
      have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      have hball : ∀ᶠ η' : C(↥Γ × ↥Ξ, ℝ) in 𝓝 η, ‖η'‖ ≤ ‖η‖ + 1 := by
        filter_upwards [Metric.ball_mem_nhds η one_pos] with η' hη'
        rw [Metric.mem_ball, dist_eq_norm] at hη'
        linarith [norm_sub_norm_le η' η]
      filter_upwards [Filter.Eventually.prod_mk hpos hball] with p ⟨ht, hη'⟩
      have hlip := abs_minimaxValue_sub_le hΓ_ne hΞ_ne (f + p.1 • p.2) f
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at hlip
      have hge := (abs_le.mp hlip).1
      change -(‖η‖ + 1) ≤ qH p
      dsimp [qH]
      rw [le_div_iff₀ ht]
      nlinarith
    exact tendsto_of_le_liminf_of_limsup_le_real hlow hup hB_H_le hB_H_ge
  have hsemi_upper : ∀ (η₀ : C(↥Γ × ↥Ξ, ℝ)) (γ₀ : ↥Γ), γ₀.1 ∈ outerMinSet Γ Ξ f →
      ∀ {ε : ℝ}, 0 < ε → ∃ N ∈ 𝓝 γ₀, ∀ γStar ∈ N, γStar.1 ∈ outerMinSet Γ Ξ f →
        (∑ i : Fin (k γStar), lam γStar i *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η₀ (γStar, ζ)) (fun _ ↦ 0)
            (ξ γStar i)) <
        (∑ i : Fin (k γ₀), lam γ₀ i *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η₀ (γ₀, ζ)) (fun _ ↦ 0)
            (ξ γ₀ i)) + ε := by
    intro η₀ γ₀ hγ₀ ε hε
    set val₀ : ↥Γ → ℝ := fun γStar ↦ ∑ i : Fin (k γStar), lam γStar i *
      Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η₀ (γStar, ζ)) (fun _ ↦ 0)
        (ξ γStar i)
    have hK_ne := nonempty_activeMaxSet hΞ_ne f γ₀
    have hK_comp := isCompact_activeMaxSet f γ₀
    have hg_cont := continuousOn_gradf_activeMaxSet hdiff hγ₀
    have hΛ_ne : (discreteLagrangeMultipliers (activeMaxSet Γ Ξ f γ₀) (gradf γ₀.1)).Nonempty :=
      let ⟨μ, hμ⟩ := (nonempty_activeBoundedMultipliers_and_zero_mem_convexHull
        hΞ_ne hdiff hγ₀).1
      ⟨μ, hμ.1⟩
    let evalH₀ : F → ℝ :=
      Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ η₀ (γ₀, ζ)) (fun _ ↦ 0)
    have hevalH₀_cont : ContinuousOn evalH₀ (activeMaxSet Γ Ξ f γ₀) := by
      have hcont_η : Continuous fun ζ : ↥Ξ ↦ η₀ (γ₀, ζ) :=
        η₀.continuous.comp (continuous_const.prodMk continuous_id)
      have hcont_on : ContinuousOn evalH₀ Ξ := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcont_η.congr fun ζ ↦ ?_
        dsimp [evalH₀]
        exact (Subtype.val_injective.extend_apply (fun ζ₀ : ↥Ξ ↦ η₀ (γ₀, ζ₀))
          (fun _ ↦ 0) ζ).symm
      exact hcont_on.mono (activeMaxSet_subset Γ Ξ f γ₀)
    have hα_eq : lagrangeMultiplierSup (activeMaxSet Γ Ξ f γ₀) (gradf γ₀.1) evalH₀ = val₀ γ₀ := by
      rw [lagrangeMultiplierSup_def, ← activeDiscreteMultipliers_def,
        (huniq γ₀ hγ₀).2.2.2.2.2.2, Set.image_singleton, csSup_singleton]
      exact sum_finsupp_single_mul (k γ₀) (lam γ₀) (ξ γ₀) evalH₀
    obtain ⟨d, hd⟩ := exists_inner_add_lt_lagrangeMultiplierSup_add hK_ne hK_comp hg_cont
      hevalH₀_cont hΛ_ne hε
    rw [hα_eq] at hd
    rcases hdiff with ⟨hU_open, hsubU, hU_int, hgrad_cont, _⟩
    have hγ₀U : γ₀.1 ∈ U := hsubU hγ₀
    have hcover : ∀ ζ ∈ activeMaxSet Γ Ξ f γ₀, ∃ (V : Set ↥Γ) (O : Set F),
        V ∈ 𝓝 γ₀ ∧ IsOpen O ∧ ζ ∈ O ∧
        ∀ γ ∈ V, γ.1 ∈ U → ∀ ξ' ∈ O ∩ Ξ,
          ⟪gradf γ.1 ξ', d⟫_ℝ +
            Function.extend (Subtype.val : ↥Ξ → F) (fun ζ₀ : ↥Ξ ↦ η₀ (γ, ζ₀))
              (fun _ ↦ 0) ξ' < val₀ γ₀ + ε := by
      intro ζ hζ
      have hζΞ : ζ ∈ Ξ := activeMaxSet_subset Γ Ξ f γ₀ hζ
      have hpt_grad : ContinuousAt (fun p : ↥U × ↥Ξ ↦ ⟪gradf p.1.1 p.2.1, d⟫_ℝ)
          (⟨γ₀.1, hγ₀U⟩, ⟨ζ, hζΞ⟩) :=
        (hgrad_cont.inner continuous_const).continuousAt
      have hpt_η : ContinuousAt (fun p : ↥Γ × ↥Ξ ↦ η₀ p) (γ₀, ⟨ζ, hζΞ⟩) :=
        η₀.continuous.continuousAt
      have h0 : ⟪gradf γ₀.1 ζ, d⟫_ℝ + η₀ (γ₀, ⟨ζ, hζΞ⟩) < val₀ γ₀ + ε := by
        have h1 := hd ζ hζ
        have hdif : evalH₀ ζ = η₀ (γ₀, ⟨ζ, hζΞ⟩) :=
          Subtype.val_injective.extend_apply (fun ζ₀ : ↥Ξ ↦ η₀ (γ₀, ζ₀))
            (fun _ ↦ 0) ⟨ζ, hζΞ⟩
        linarith
      set δ₀ : ℝ := (val₀ γ₀ + ε - (⟪gradf γ₀.1 ζ, d⟫_ℝ + η₀ (γ₀, ⟨ζ, hζΞ⟩))) / 2
      have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
      have hball_grad : ∀ᶠ p : ↥U × ↥Ξ in 𝓝 ⟨γ₀.1, hγ₀U⟩ ×ˢ 𝓝 ⟨ζ, hζΞ⟩,
          |⟪gradf p.1.1 p.2.1, d⟫_ℝ - ⟪gradf γ₀.1 ζ, d⟫_ℝ| < δ₀ := by
        rw [← nhds_prod_eq]
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hpt_grad δ₀ hδ₀
      have hball_η : ∀ᶠ p : ↥Γ × ↥Ξ in 𝓝 γ₀ ×ˢ 𝓝 ⟨ζ, hζΞ⟩,
          |η₀ p - η₀ (γ₀, ⟨ζ, hζΞ⟩)| < δ₀ := by
        rw [← nhds_prod_eq]
        simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hpt_η δ₀ hδ₀
      rw [Filter.eventually_prod_iff] at hball_grad hball_η
      rcases hball_grad with ⟨pU, hpU, pO₁, hpO₁, hsub₁⟩
      rcases hball_η with ⟨pΓ, hpΓ, pO₂, hpO₂, hsub₂⟩
      change {x : ↥U | pU x} ∈ 𝓝 ⟨γ₀.1, hγ₀U⟩ at hpU
      change {x : ↥Ξ | pO₁ x} ∈ 𝓝 ⟨ζ, hζΞ⟩ at hpO₁
      change {x : ↥Ξ | pO₂ x} ∈ 𝓝 ⟨ζ, hζΞ⟩ at hpO₂
      rw [mem_nhds_subtype] at hpU hpO₁ hpO₂
      rcases hpU with ⟨V_E, hV_E_nhds, hV_E_sub⟩
      rcases hpO₁ with ⟨O₁_F, hO₁_nhds, hO₁_sub⟩
      rcases hpO₂ with ⟨O₂_F, hO₂_nhds, hO₂_sub⟩
      obtain ⟨O_F, hO_sub, hO_open, hζO⟩ := mem_nhds_iff.mp (Filter.inter_mem hO₁_nhds hO₂_nhds)
      have hV_nhds : (Subtype.val ⁻¹' V_E) ∩ {γ : ↥Γ | pΓ γ} ∈ 𝓝 γ₀ :=
        Filter.inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hV_E_nhds) hpΓ
      refine ⟨(Subtype.val ⁻¹' V_E) ∩ {γ : ↥Γ | pΓ γ}, O_F, hV_nhds, hO_open, hζO,
        fun γ hγ hγU ξ' hξ' ↦ ?_⟩
      have hγ_pU : (⟨γ.1, hγU⟩ : ↥U) ∈ Subtype.val ⁻¹' V_E := hγ.1
      have hξ'O₁ : (⟨ξ', hξ'.2⟩ : ↥Ξ) ∈ Subtype.val ⁻¹' O₁_F := (hO_sub hξ'.1).1
      have hξ'O₂ : (⟨ξ', hξ'.2⟩ : ↥Ξ) ∈ Subtype.val ⁻¹' O₂_F := (hO_sub hξ'.1).2
      have h1 := (abs_lt.mp (hsub₁ (hV_E_sub hγ_pU) (hO₁_sub hξ'O₁))).2
      have h2 := (abs_lt.mp (hsub₂ hγ.2 (hO₂_sub hξ'O₂))).2
      rw [Subtype.val_injective.extend_apply (fun ζ₀ : ↥Ξ ↦ η₀ (γ, ζ₀))
        (fun _ ↦ 0) ⟨ξ', hξ'.2⟩]
      dsimp [δ₀] at h1 h2
      linarith
    have hcover' : ∀ ζ : ↥(activeMaxSet Γ Ξ f γ₀), ∃ (V : Set ↥Γ) (O : Set F),
        V ∈ 𝓝 γ₀ ∧ IsOpen O ∧ ζ.1 ∈ O ∧
        ∀ γ ∈ V, γ.1 ∈ U → ∀ ξ' ∈ O ∩ Ξ,
          ⟪gradf γ.1 ξ', d⟫_ℝ +
            Function.extend (Subtype.val : ↥Ξ → F) (fun ζ₀ : ↥Ξ ↦ η₀ (γ, ζ₀))
              (fun _ ↦ 0) ξ' < val₀ γ₀ + ε :=
      fun ζ ↦ hcover ζ.1 ζ.2
    choose V O hV_nhds hO_open hζO hbound using hcover'
    obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover O hO_open fun ζ hζ ↦
      Set.mem_iUnion.mpr ⟨⟨ζ, hζ⟩, hζO ⟨ζ, hζ⟩⟩
    have hO₀_open : IsOpen (⋃ ζ ∈ s, O ζ) := isOpen_biUnion fun _ _ ↦ hO_open _
    obtain ⟨N₁, hN₁_nhds, hN₁_sub⟩ :=
      exists_nhds_activeMaxSet_subset hΞ_ne f γ₀ hO₀_open hs
    have hV₀_nhds : (⋂ ζ ∈ (s : Set ↥(activeMaxSet Γ Ξ f γ₀)), V ζ) ∈ 𝓝 γ₀ :=
      (Filter.biInter_mem s.finite_toSet).mpr fun ζ _ ↦ hV_nhds ζ
    have hU_nhds : Subtype.val ⁻¹' U ∈ 𝓝 γ₀ :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hU_open.mem_nhds hγ₀U)
    refine ⟨N₁ ∩ (⋂ ζ ∈ (s : Set ↥(activeMaxSet Γ Ξ f γ₀)), V ζ) ∩ (Subtype.val ⁻¹' U),
      Filter.inter_mem (Filter.inter_mem hN₁_nhds hV₀_nhds) hU_nhds,
      fun γStar hγStar hγStar_opt ↦ ?_⟩
    have hγStar_N₁ : γStar ∈ N₁ := hγStar.1.1
    have hγStar_V₀ : γStar ∈ ⋂ ζ ∈ (s : Set _), V ζ := hγStar.1.2
    have hγStar_U : γStar.1 ∈ U := hγStar.2
    have hact_sub : activeMaxSet Γ Ξ f γStar ⊆ ⋃ ζ ∈ s, O ζ := hN₁_sub γStar hγStar_N₁
    rcases huniq γStar hγStar_opt with ⟨hk1, _, hlam_nn, hlam_sum, hξ_act, hgrad_zero, _⟩
    have hpt_lt : ∀ i : Fin (k γStar),
        ⟪gradf γStar.1 (ξ γStar i), d⟫_ℝ +
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ₀ : ↥Ξ ↦ η₀ (γStar, ζ₀))
            (fun _ ↦ 0) (ξ γStar i) < val₀ γ₀ + ε := by
      intro i
      have hi_act : ξ γStar i ∈ activeMaxSet Γ Ξ f γStar := hξ_act i
      have hi_O₀ : ξ γStar i ∈ ⋃ ζ ∈ s, O ζ := hact_sub hi_act
      obtain ⟨ζ, hζs, hiO⟩ := Set.mem_iUnion₂.mp hi_O₀
      have hγV : γStar ∈ V ζ := Set.mem_iInter₂.mp hγStar_V₀ ζ hζs
      exact hbound ζ γStar hγV hγStar_U (ξ γStar i)
        ⟨hiO, activeMaxSet_subset Γ Ξ f γStar hi_act⟩
    have hi₀_ex : ∃ i₀ : Fin (k γStar), 0 < lam γStar i₀ := by
      by_contra hnot
      push Not at hnot
      have h0 : ∑ i : Fin (k γStar), lam γStar i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (hnot i) (hlam_nn i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hi₀_ex
    have hsum_lt : ∑ i : Fin (k γStar), lam γStar i *
        (⟪gradf γStar.1 (ξ γStar i), d⟫_ℝ +
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ₀ : ↥Ξ ↦ η₀ (γStar, ζ₀))
            (fun _ ↦ 0) (ξ γStar i)) <
        ∑ i : Fin (k γStar), lam γStar i * (val₀ γ₀ + ε) := by
      refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hpt_lt i).le (hlam_nn i))
        ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hpt_lt i₀) hi₀⟩
    have hlhs : ∑ i : Fin (k γStar), lam γStar i *
        (⟪gradf γStar.1 (ξ γStar i), d⟫_ℝ +
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ₀ : ↥Ξ ↦ η₀ (γStar, ζ₀))
            (fun _ ↦ 0) (ξ γStar i)) = val₀ γStar := by
      have hinner_zero :
          ∑ i : Fin (k γStar), lam γStar i * ⟪gradf γStar.1 (ξ γStar i), d⟫_ℝ = 0 := by
        calc ∑ i : Fin (k γStar), lam γStar i * ⟪gradf γStar.1 (ξ γStar i), d⟫_ℝ
            = ∑ i : Fin (k γStar), ⟪lam γStar i • gradf γStar.1 (ξ γStar i), d⟫_ℝ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [real_inner_smul_left]
          _ = ⟪∑ i : Fin (k γStar), lam γStar i • gradf γStar.1 (ξ γStar i), d⟫_ℝ := by
              rw [sum_inner]
          _ = 0 := by rw [hgrad_zero, inner_zero_left]
      simp only [mul_add, Finset.sum_add_distrib, hinner_zero, zero_add]
      rfl
    have hrhs : ∑ i : Fin (k γStar), lam γStar i * (val₀ γ₀ + ε) = val₀ γ₀ + ε := by
      rw [← Finset.sum_mul, hlam_sum, one_mul]
    linarith
  have hcont_on : ContinuousOn val {γStar : ↥Γ | γStar.1 ∈ outerMinSet Γ Ξ f} := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [continuous_iff_continuousAt]
    rintro ⟨γ₀, hγ₀⟩
    dsimp only [ContinuousAt]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₁, hN₁_nhds, hN₁_lt⟩ := hsemi_upper η γ₀ hγ₀ hε
    obtain ⟨N₂, hN₂_nhds, hN₂_lt⟩ := hsemi_upper (-η) γ₀ hγ₀ hε
    have hmem : Subtype.val ⁻¹' (N₁ ∩ N₂) ∈
        𝓝 (⟨γ₀, hγ₀⟩ : ↥{γStar : ↥Γ | γStar.1 ∈ outerMinSet Γ Ξ f}) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (Filter.inter_mem hN₁_nhds hN₂_nhds)
    filter_upwards [hmem] with ⟨γStar, hγStar⟩ hN
    have h1 := hN₁_lt γStar hN.1 hγStar
    have hneg_simp : ∀ (γ : ↥Γ), γ.1 ∈ outerMinSet Γ Ξ f →
        ∑ i : Fin (k γ), lam γ i *
          Function.extend (Subtype.val : ↥Ξ → F) (fun ζ : ↥Ξ ↦ (-η) (γ, ζ))
            (fun _ ↦ 0) (ξ γ i) = -val γ := fun γ hγ ↦ by
      dsimp [val]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hξΞ : ξ γ i ∈ Ξ := activeMaxSet_subset Γ Ξ f γ ((huniq γ hγ).2.2.2.2.1 i)
      have hext1 := Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ -η (γ, ζ)) (fun _ ↦ 0)
        ⟨ξ γ i, hξΞ⟩
      have hext2 := Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γ, ζ)) (fun _ ↦ 0)
        ⟨ξ γ i, hξΞ⟩
      dsimp only at hext1 hext2
      change lam γ i * Function.extend Subtype.val (fun ζ : ↥Ξ ↦ -η (γ, ζ)) (fun _ ↦ 0) (ξ γ i) =
        -(lam γ i * Function.extend Subtype.val (fun ζ : ↥Ξ ↦ η (γ, ζ)) (fun _ ↦ 0) (ξ γ i))
      rw [hext1, hext2]
      ring
    have h2' := hN₂_lt γStar hN.2 hγStar
    rw [hneg_simp γStar hγStar, hneg_simp γ₀ hγ₀] at h2'
    change dist (val γStar) (val γ₀) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcomp_set : IsCompact {γStar : ↥Γ | γStar.1 ∈ outerMinSet Γ Ξ f} := by
    have heq : {γStar : ↥Γ | γStar.1 ∈ outerMinSet Γ Ξ f} =
        {γStar : ↥Γ | innerSupVal Γ Ξ f γStar ≤ minimaxValue Γ Ξ f} := by
      ext γStar
      constructor
      · intro ⟨_, heq⟩; exact heq.le
      · intro hle; exact ⟨γStar.2, le_antisymm hle (minimaxValue_le hΞ_ne f γStar)⟩
    rw [heq]
    exact (isClosed_le (continuous_innerSupVal hΞ_ne f) continuous_const).isCompact
  have hne_set : {γStar : ↥Γ | γStar.1 ∈ outerMinSet Γ Ξ f}.Nonempty := by
    obtain ⟨γ₀, hγ₀, heq₀⟩ := nonempty_outerMinSet hΓ_ne hΞ_ne f
    exact ⟨⟨γ₀, hγ₀⟩, ⟨hγ₀, heq₀⟩⟩
  obtain ⟨γmin, hγmin_mem, hγmin_isMin⟩ := hcomp_set.exists_isMinOn hne_set hcont_on
  have hval_eq : val γmin = deriv := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ?_ ?_
      · exact ⟨val γmin, γmin, hγmin_mem, rfl⟩
      · rintro _ ⟨γStar, hγStar, rfl⟩
        exact hγmin_isMin hγStar
    · exact csInf_le (by
        refine ⟨-‖η‖, ?_⟩
        rintro _ ⟨γStar, hγStar, rfl⟩
        have hnn := (huniq γStar hγStar).2.2.1
        have hsum := (huniq γStar hγStar).2.2.2.1
        have hact := (huniq γStar hγStar).2.2.2.2.1
        calc -‖η‖
            = ∑ i : Fin (k γStar), lam γStar i * (-‖η‖) := by rw [← Finset.sum_mul, hsum, one_mul]
          _ ≤ val γStar := by
              dsimp [val]
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnn i)
              have hξΞ : ξ γStar i ∈ Ξ := activeMaxSet_subset Γ Ξ f γStar (hact i)
              rw [Subtype.val_injective.extend_apply (fun ζ : ↥Ξ ↦ η (γStar, ζ))
                (fun _ ↦ 0) ⟨ξ γStar i, hξΞ⟩]
              exact (abs_le.mp (η.norm_coe_le_norm (γStar, ⟨ξ γStar i, hξΞ⟩))).1)
        ⟨γmin, hγmin_mem, rfl⟩
  exact ⟨htendsto, hcont_on, γmin, hγmin_mem, hval_eq⟩

end KKTAndBounds

end PaperLib.Optimization.Minimax

end
