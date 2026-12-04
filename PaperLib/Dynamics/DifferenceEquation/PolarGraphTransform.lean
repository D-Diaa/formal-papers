module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue

/-!
# Contracting Graph Transform for Polar Skew-Product Maps

This module constructs the invariant `2π`-periodic Lipschitz radial graph for an abstract
polar skew-product map `(θ, ρ) ↦ (Θ θ ρ, R θ ρ)` via the Banach contraction principle on the
closed subset of bounded continuous `2π`-periodic `L`-Lipschitz functions with values in
`[r_star - δ₀ / 2, r_star + δ₀ / 2]`.

## Main declarations

- `Dynamics.exists_fixedPoint_abstract_graphTransform`: existence of a continuous,
  `2π`-periodic, `L`-Lipschitz radial graph `φ : ℝ → ℝ` taking values in
  `Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2)` and satisfying the graph-invariance identity
  `φ (Θ θ (φ θ)) = R θ (φ θ)` for all `θ : ℝ` under standard Lean axioms.
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction

namespace Dynamics

section AbstractGraphTransform

private def graphSet (r_star δ₀ L : ℝ) : Set (ℝ →ᵇ ℝ) :=
  {φ : ℝ →ᵇ ℝ |
    (∀ θ : ℝ, φ θ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2)) ∧
    (∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ) ∧
    (∀ θ₁ θ₂ : ℝ, |φ θ₁ - φ θ₂| ≤ L * |θ₁ - θ₂|)}

private lemma isClosed_graphSet (r_star δ₀ L : ℝ) :
    IsClosed (graphSet r_star δ₀ L) := by
  have h1 : IsClosed {φ : ℝ →ᵇ ℝ |
      ∀ θ : ℝ, φ θ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2)} := by
    have heq : {φ : ℝ →ᵇ ℝ |
        ∀ θ : ℝ, φ θ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2)} =
        ⋂ θ : ℝ,
          (fun φ : ℝ →ᵇ ℝ ↦ φ θ) ⁻¹' Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) := by
      ext φ
      simp
    rw [heq]
    exact isClosed_iInter fun θ ↦
      isClosed_Icc.preimage (BoundedContinuousFunction.lipschitz_eval_const θ).continuous
  have h2 : IsClosed {φ : ℝ →ᵇ ℝ | ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ} := by
    have heq : {φ : ℝ →ᵇ ℝ | ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ} =
        ⋂ θ : ℝ, {φ : ℝ →ᵇ ℝ | φ (θ + 2 * Real.pi) = φ θ} := by
      ext φ
      simp
    rw [heq]
    exact isClosed_iInter fun θ ↦ isClosed_eq
      (BoundedContinuousFunction.lipschitz_eval_const (θ + 2 * Real.pi)).continuous
      (BoundedContinuousFunction.lipschitz_eval_const θ).continuous
  have h3 : IsClosed {φ : ℝ →ᵇ ℝ | ∀ θ₁ θ₂ : ℝ, |φ θ₁ - φ θ₂| ≤ L * |θ₁ - θ₂|} := by
    have heq : {φ : ℝ →ᵇ ℝ | ∀ θ₁ θ₂ : ℝ, |φ θ₁ - φ θ₂| ≤ L * |θ₁ - θ₂|} =
        ⋂ θ₁ : ℝ, ⋂ θ₂ : ℝ, {φ : ℝ →ᵇ ℝ | |φ θ₁ - φ θ₂| ≤ L * |θ₁ - θ₂|} := by
      ext φ
      simp
    rw [heq]
    refine isClosed_iInter fun θ₁ ↦ isClosed_iInter fun θ₂ ↦ ?_
    exact isClosed_le
      (continuous_abs.comp ((BoundedContinuousFunction.lipschitz_eval_const θ₁).continuous.sub
        (BoundedContinuousFunction.lipschitz_eval_const θ₂).continuous))
      continuous_const
  have hinter : graphSet r_star δ₀ L =
      {φ : ℝ →ᵇ ℝ | ∀ θ : ℝ, φ θ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2)} ∩
      ({φ : ℝ →ᵇ ℝ | ∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ} ∩
       {φ : ℝ →ᵇ ℝ | ∀ θ₁ θ₂ : ℝ, |φ θ₁ - φ θ₂| ≤ L * |θ₁ - θ₂|}) := by
    ext φ
    simp [graphSet]
  rw [hinter]
  exact h1.inter (h2.inter h3)

private lemma exists_unique_lift_inv
    {Θ : ℝ → ℝ → ℝ} {r_star δ₀ L C_θ C_ρ ε : ℝ}
    (hδ₀ : 0 < δ₀) (hε : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hCL : C_ρ * L ≤ 1 / 4) (hθ_small : C_θ * Real.sqrt ε ≤ 1 / 4)
    (hΘ_lip : ∀ θ₁ θ₂ ρ₁ ρ₂,
      ρ₁ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) →
      ρ₂ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) →
      |(Θ θ₁ ρ₁ - θ₁) - (Θ θ₂ ρ₂ - θ₂)| ≤
        C_θ * (ε * Real.sqrt ε) * |θ₁ - θ₂| + C_ρ * ε * |ρ₁ - ρ₂|)
    {φ : ℝ →ᵇ ℝ} (hφ : φ ∈ graphSet r_star δ₀ L) :
    (∀ θ₁ θ₂ : ℝ, |(Θ θ₁ (φ θ₁) - θ₁) - (Θ θ₂ (φ θ₂) - θ₂)| ≤ (ε / 2) * |θ₁ - θ₂|) ∧
    (∀ θ₁ θ₂ : ℝ, (1 - ε / 2) * |θ₁ - θ₂| ≤ |Θ θ₁ (φ θ₁) - Θ θ₂ (φ θ₂)|) ∧
    (StrictMono fun θ ↦ Θ θ (φ θ)) ∧
    (∀ y : ℝ, ∃! θ : ℝ, Θ θ (φ θ) = y) := by
  have hdev : ∀ θ₁ θ₂ : ℝ,
      |(Θ θ₁ (φ θ₁) - θ₁) - (Θ θ₂ (φ θ₂) - θ₂)| ≤ (ε / 2) * |θ₁ - θ₂| := by
    intro θ₁ θ₂
    have h1 := hΘ_lip θ₁ θ₂ (φ θ₁) (φ θ₂) (hφ.1 θ₁) (hφ.1 θ₂)
    have h2 : |φ θ₁ - φ θ₂| ≤ L * |θ₁ - θ₂| := hφ.2.2 θ₁ θ₂
    have hCρ : 0 ≤ C_ρ := by
      have h0 := hΘ_lip 0 0 (r_star - δ₀ / 2) (r_star + δ₀ / 2)
        (by constructor <;> linarith) (by constructor <;> linarith)
      simp only [sub_zero, sub_self, abs_zero, mul_zero, zero_add] at h0
      have hpos : 0 < ε * |r_star - δ₀ / 2 - (r_star + δ₀ / 2)| := by
        rw [show r_star - δ₀ / 2 - (r_star + δ₀ / 2) = -δ₀ by ring, abs_neg,
          abs_of_pos hδ₀]
        exact mul_pos hε hδ₀
      by_contra! hneg
      have := mul_neg_of_neg_of_pos hneg hpos
      linarith [abs_nonneg (Θ 0 (r_star - δ₀ / 2) - Θ 0 (r_star + δ₀ / 2))]
    have h3 : C_θ * (ε * Real.sqrt ε) * |θ₁ - θ₂| + C_ρ * ε * |φ θ₁ - φ θ₂| ≤
        (C_θ * Real.sqrt ε + C_ρ * L) * ε * |θ₁ - θ₂| := by
      have heq : C_θ * (ε * Real.sqrt ε) * |θ₁ - θ₂| + C_ρ * ε * (L * |θ₁ - θ₂|) =
          (C_θ * Real.sqrt ε + C_ρ * L) * ε * |θ₁ - θ₂| := by ring
      rw [← heq]
      gcongr
    have h4 : (C_θ * Real.sqrt ε + C_ρ * L) * ε * |θ₁ - θ₂| ≤ (ε / 2) * |θ₁ - θ₂| := by
      have hsum : C_θ * Real.sqrt ε + C_ρ * L ≤ 1 / 2 := by linarith
      calc (C_θ * Real.sqrt ε + C_ρ * L) * ε * |θ₁ - θ₂|
          ≤ (1 / 2) * ε * |θ₁ - θ₂| := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsum hε.le) (abs_nonneg _)
        _ = (ε / 2) * |θ₁ - θ₂| := by ring
    exact h1.trans (h3.trans h4)
  have hmono_le : ∀ θ₁ θ₂ : ℝ, θ₁ ≤ θ₂ →
      (1 - ε / 2) * (θ₂ - θ₁) ≤ Θ θ₂ (φ θ₂) - Θ θ₁ (φ θ₁) ∧
      Θ θ₂ (φ θ₂) - Θ θ₁ (φ θ₁) ≤ (1 + ε / 2) * (θ₂ - θ₁) := by
    intro θ₁ θ₂ hθ
    have hd := hdev θ₂ θ₁
    rw [abs_of_nonneg (sub_nonneg.mpr hθ)] at hd
    rcases abs_le.mp hd with ⟨hdl, hdu⟩
    constructor <;> linarith
  have hlow : ∀ θ₁ θ₂ : ℝ, (1 - ε / 2) * |θ₁ - θ₂| ≤ |Θ θ₁ (φ θ₁) - Θ θ₂ (φ θ₂)| := by
    intro θ₁ θ₂
    rcases le_total θ₁ θ₂ with h | h
    · have hm := (hmono_le θ₁ θ₂ h).1
      rw [abs_sub_comm θ₁ θ₂, abs_sub_comm (Θ θ₁ (φ θ₁)) (Θ θ₂ (φ θ₂))]
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith)]
      exact hm
    · have hm := (hmono_le θ₂ θ₁ h).1
      rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith)]
      exact hm
  have hstrict : StrictMono fun θ ↦ Θ θ (φ θ) := by
    intro θ₁ θ₂ hθ
    have hm := (hmono_le θ₁ θ₂ hθ.le).1
    have hpos : 0 < (1 - ε / 2) * (θ₂ - θ₁) := mul_pos (by linarith) (sub_pos.mpr hθ)
    linarith
  have hcont : Continuous fun θ ↦ Θ θ (φ θ) := by
    refine continuous_iff_continuousAt.mpr fun θ₀ ↦ ?_
    refine Metric.continuousAt_iff.mpr fun η hη ↦ ⟨η / 2, by linarith, fun θ hθ ↦ ?_⟩
    rw [Real.dist_eq] at hθ ⊢
    rcases le_total θ θ₀ with h | h
    · have hm := hmono_le θ θ₀ h
      rw [abs_sub_comm (Θ θ (φ θ)), abs_of_nonneg (by nlinarith)]
      rw [abs_sub_comm θ θ₀, abs_of_nonneg (sub_nonneg.mpr h)] at hθ
      nlinarith
    · have hm := hmono_le θ₀ θ h
      rw [abs_of_nonneg (by nlinarith)]
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hθ
      nlinarith
  have hex_uniq : ∀ y : ℝ, ∃! θ : ℝ, Θ θ (φ θ) = y := by
    intro y
    let N : ℝ := (|y - Θ 0 (φ 0)| + 1) / (1 - ε / 2)
    have hN_mul : (1 - ε / 2) * N = |y - Θ 0 (φ 0)| + 1 := by
      have hne : 1 - ε / 2 ≠ 0 := by linarith
      simp only [N]
      exact mul_div_cancel₀ _ hne
    have hlo : Θ (-N) (φ (-N)) ≤ y := by
      have hN_nonneg : 0 ≤ N := div_nonneg (by positivity) (by linarith)
      have hm := (hmono_le (-N) 0 (by linarith)).1
      have habs : -|y - Θ 0 (φ 0)| ≤ y - Θ 0 (φ 0) := neg_abs_le _
      linarith
    have hhi : y ≤ Θ N (φ N) := by
      have hN_nonneg : 0 ≤ N := div_nonneg (by positivity) (by linarith)
      have hm := (hmono_le 0 N hN_nonneg).1
      have habs : y - Θ 0 (φ 0) ≤ |y - Θ 0 (φ 0)| := le_abs_self _
      linarith
    have hy_mem : y ∈ Set.Icc (Θ (-N) (φ (-N))) (Θ N (φ N)) := ⟨hlo, hhi⟩
    have hivt := intermediate_value_Icc
      (by have : 0 ≤ N := div_nonneg (by positivity) (by linarith); linarith : -N ≤ N)
      hcont.continuousOn hy_mem
    rcases hivt with ⟨θ, _, hθ⟩
    exact ⟨θ, hθ, fun θ' hθ' ↦ hstrict.injective (hθ'.trans hθ.symm)⟩
  exact ⟨hdev, hlow, hstrict, hex_uniq⟩

/-- Given a `2π`-periodic radial map `R` contracting radially with factor `1 - ε` and varying in
angle with Lipschitz constant `C_Rθ * ε * √ε`, together with a `2π`-equivariant angular lift
`Θ` close to `θ` on `Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2)`, the contracting graph
transform admits a continuous, `2π`-periodic, `L`-Lipschitz invariant radial graph `φ` satisfying
`φ (Θ θ (φ θ)) = R θ (φ θ)` for all `θ : ℝ`. -/
theorem exists_fixedPoint_abstract_graphTransform
    {R Θ : ℝ → ℝ → ℝ} {r_star δ₀ L C_θ C_ρ C_Rθ ε : ℝ}
    (hδ₀ : 0 < δ₀) (hL : 0 < L) (hε : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (hCρ : 0 ≤ C_ρ)
    (hCL : C_ρ * L ≤ 1 / 4) (hθ_small : C_θ * Real.sqrt ε ≤ 1 / 4)
    (hRθ_small : C_Rθ * Real.sqrt ε ≤ L / 2)
    (hR_per : ∀ θ ρ, R (θ + 2 * Real.pi) ρ = R θ ρ)
    (hΘ_per : ∀ θ ρ, Θ (θ + 2 * Real.pi) ρ = Θ θ ρ + 2 * Real.pi)
    (hR_maps : ∀ θ ρ, ρ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) →
      R θ ρ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2))
    (hR_lip_ρ : ∀ θ ρ₁ ρ₂,
      ρ₁ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) →
      ρ₂ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) →
      |R θ ρ₁ - R θ ρ₂| ≤ (1 - ε) * |ρ₁ - ρ₂|)
    (hR_lip_θ : ∀ θ₁ θ₂ ρ,
      ρ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) →
      |R θ₁ ρ - R θ₂ ρ| ≤ C_Rθ * (ε * Real.sqrt ε) * |θ₁ - θ₂|)
    (hΘ_lip : ∀ θ₁ θ₂ ρ₁ ρ₂,
      ρ₁ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) →
      ρ₂ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) →
      |(Θ θ₁ ρ₁ - θ₁) - (Θ θ₂ ρ₂ - θ₂)| ≤
        C_θ * (ε * Real.sqrt ε) * |θ₁ - θ₂| + C_ρ * ε * |ρ₁ - ρ₂|) :
    ∃ φ : ℝ → ℝ,
      Continuous φ ∧
      (∀ θ : ℝ, φ θ ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2)) ∧
      (∀ θ : ℝ, φ (θ + 2 * Real.pi) = φ θ) ∧
      (∀ θ₁ θ₂ : ℝ, |φ θ₁ - φ θ₂| ≤ L * |θ₁ - θ₂|) ∧
      (∀ θ : ℝ, φ (Θ θ (φ θ)) = R θ (φ θ)) := by
  classical
  have hInv : ∀ φ : ℝ →ᵇ ℝ, φ ∈ graphSet r_star δ₀ L →
      ∃ τ : ℝ → ℝ,
        (∀ y : ℝ, Θ (τ y) (φ (τ y)) = y) ∧
        (∀ θ : ℝ, τ (Θ θ (φ θ)) = θ) ∧
        (∀ y : ℝ, τ (y + 2 * Real.pi) = τ y + 2 * Real.pi) ∧
        (∀ y₁ y₂ : ℝ, (1 - ε / 2) * |τ y₁ - τ y₂| ≤ |y₁ - y₂|) := by
    intro φ hφ
    have hdata := exists_unique_lift_inv hδ₀ hε hε_le hCL hθ_small hΘ_lip hφ
    choose τ hτ_eq hτ_uniq using fun y ↦ hdata.2.2.2 y
    refine ⟨τ, hτ_eq, ?_, ?_, ?_⟩
    · intro θ
      exact (hτ_uniq (Θ θ (φ θ)) θ rfl).symm
    · intro y
      refine (hτ_uniq (y + 2 * Real.pi) (τ y + 2 * Real.pi) ?_).symm
      dsimp only
      rw [hφ.2.1, hΘ_per, hτ_eq y]
    · intro y₁ y₂
      have hlow := hdata.2.1 (τ y₁) (τ y₂)
      rwa [hτ_eq y₁, hτ_eq y₂] at hlow
  let S := graphSet r_star δ₀ L
  have hS_closed : IsClosed S := isClosed_graphSet r_star δ₀ L
  have hS_comp : IsComplete S := hS_closed.isComplete
  let graphMapFun : (φ : ℝ →ᵇ ℝ) → φ ∈ S → (ℝ →ᵇ ℝ) := fun φ hφ ↦
    let τ := Classical.choose (hInv φ hφ)
    have hτ := Classical.choose_spec (hInv φ hφ)
    let f : ℝ → ℝ := fun y ↦ R (τ y) (φ (τ y))
    have hf_mem : ∀ y, f y ∈ Set.Icc (r_star - δ₀ / 2) (r_star + δ₀ / 2) :=
      fun y ↦ hR_maps (τ y) (φ (τ y)) (hφ.1 (τ y))
    have hf_lip : ∀ y₁ y₂, |f y₁ - f y₂| ≤ L * |y₁ - y₂| := by
      intro y₁ y₂
      set θ₁ := τ y₁
      set θ₂ := τ y₂
      have htri : |R θ₁ (φ θ₁) - R θ₂ (φ θ₂)| ≤
          |R θ₁ (φ θ₁) - R θ₁ (φ θ₂)| + |R θ₁ (φ θ₂) - R θ₂ (φ θ₂)| :=
        abs_sub_le _ _ _
      have hrad : |R θ₁ (φ θ₁) - R θ₁ (φ θ₂)| ≤ (1 - ε) * (L * |θ₁ - θ₂|) := by
        refine (hR_lip_ρ θ₁ (φ θ₁) (φ θ₂) (hφ.1 θ₁) (hφ.1 θ₂)).trans ?_
        have hpos : 0 ≤ 1 - ε := by linarith
        exact mul_le_mul_of_nonneg_left (hφ.2.2 θ₁ θ₂) hpos
      have hang : |R θ₁ (φ θ₂) - R θ₂ (φ θ₂)| ≤ (L / 2) * ε * |θ₁ - θ₂| := by
        refine (hR_lip_θ θ₁ θ₂ (φ θ₂) (hφ.1 θ₂)).trans ?_
        calc C_Rθ * (ε * Real.sqrt ε) * |θ₁ - θ₂|
            = (C_Rθ * Real.sqrt ε) * ε * |θ₁ - θ₂| := by ring
          _ ≤ (L / 2) * ε * |θ₁ - θ₂| := by gcongr
      have hcomb : |f y₁ - f y₂| ≤ L * ((1 - ε / 2) * |θ₁ - θ₂|) := by
        have heq : (1 - ε) * (L * |θ₁ - θ₂|) + (L / 2) * ε * |θ₁ - θ₂| =
            L * ((1 - ε / 2) * |θ₁ - θ₂|) := by ring
        linarith
      exact hcomb.trans (mul_le_mul_of_nonneg_left (hτ.2.2.2 y₁ y₂) hL.le)
    have hf_cont : Continuous f := by
      refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
      refine Metric.continuousAt_iff.mpr fun η hη ↦ ⟨η / L, div_pos hη hL, fun y hy ↦ ?_⟩
      rw [Real.dist_eq] at hy ⊢
      have h1 := hf_lip y y₀
      have h2 : L * |y - y₀| < L * (η / L) := mul_lt_mul_of_pos_left hy hL
      rw [mul_div_cancel₀ _ hL.ne'] at h2
      linarith
    have hf_bdd : ∀ y₁ y₂, dist (f y₁) (f y₂) ≤ δ₀ := by
      intro y₁ y₂
      rw [Real.dist_eq, abs_le]
      have hy₁ := hf_mem y₁
      have hy₂ := hf_mem y₂
      constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2]
    BoundedContinuousFunction.mkOfBound ⟨f, hf_cont⟩ δ₀ hf_bdd
  let T_op : (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) := fun φ ↦
    if hφ : φ ∈ S then graphMapFun φ hφ else φ
  have hT_maps : Set.MapsTo T_op S S := by
    intro φ hφ
    have hτ := Classical.choose_spec (hInv φ hφ)
    set τ := Classical.choose (hInv φ hφ)
    have hval : ∀ y, (T_op φ) y = R (τ y) (φ (τ y)) := by
      intro y
      dsimp only [T_op]
      split_ifs
      rfl
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
    · rw [hval y]
      exact hR_maps (τ y) (φ (τ y)) (hφ.1 (τ y))
    · rw [hval (y + 2 * Real.pi), hval y, hτ.2.2.1 y, hφ.2.1, hR_per]
    · rw [hval y₁, hval y₂]
      set θ₁ := τ y₁
      set θ₂ := τ y₂
      have htri : |R θ₁ (φ θ₁) - R θ₂ (φ θ₂)| ≤
          |R θ₁ (φ θ₁) - R θ₁ (φ θ₂)| + |R θ₁ (φ θ₂) - R θ₂ (φ θ₂)| :=
        abs_sub_le _ _ _
      have hrad : |R θ₁ (φ θ₁) - R θ₁ (φ θ₂)| ≤ (1 - ε) * (L * |θ₁ - θ₂|) := by
        refine (hR_lip_ρ θ₁ (φ θ₁) (φ θ₂) (hφ.1 θ₁) (hφ.1 θ₂)).trans ?_
        exact mul_le_mul_of_nonneg_left (hφ.2.2 θ₁ θ₂) (by linarith)
      have hang : |R θ₁ (φ θ₂) - R θ₂ (φ θ₂)| ≤ (L / 2) * ε * |θ₁ - θ₂| := by
        refine (hR_lip_θ θ₁ θ₂ (φ θ₂) (hφ.1 θ₂)).trans ?_
        calc C_Rθ * (ε * Real.sqrt ε) * |θ₁ - θ₂|
            = (C_Rθ * Real.sqrt ε) * ε * |θ₁ - θ₂| := by ring
          _ ≤ (L / 2) * ε * |θ₁ - θ₂| := by gcongr
      have hcomb : |R θ₁ (φ θ₁) - R θ₂ (φ θ₂)| ≤ L * ((1 - ε / 2) * |θ₁ - θ₂|) := by
        have heq : (1 - ε) * (L * |θ₁ - θ₂|) + (L / 2) * ε * |θ₁ - θ₂| =
            L * ((1 - ε / 2) * |θ₁ - θ₂|) := by ring
        linarith
      exact hcomb.trans (mul_le_mul_of_nonneg_left (hτ.2.2.2 y₁ y₂) hL.le)
  let K : NNReal := ⟨1 - ε / 4, by linarith⟩
  have hK_lt : K < 1 := by
    change (1 - ε / 4 : ℝ) < 1
    linarith
  have hT_contr : ContractingWith K (hT_maps.restrict T_op S S) := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
    have h₁ : φ₁.1 ∈ S := φ₁.2
    have h₂ : φ₂.1 ∈ S := φ₂.2
    set τ₁ := Classical.choose (hInv φ₁.1 h₁)
    set τ₂ := Classical.choose (hInv φ₂.1 h₂)
    have hτ₁ := Classical.choose_spec (hInv φ₁.1 h₁)
    have hτ₂ := Classical.choose_spec (hInv φ₂.1 h₂)
    set d : ℝ := dist φ₁.1 φ₂.1
    have hd_nonneg : 0 ≤ d := dist_nonneg
    have hpt : ∀ y : ℝ, dist ((T_op φ₁.1) y) ((T_op φ₂.1) y) ≤ (1 - ε / 4) * d := by
      intro y
      have hv₁ : (T_op φ₁.1) y = R (τ₁ y) (φ₁.1 (τ₁ y)) := by
        dsimp only [T_op]
        split_ifs
        rfl
      have hv₂ : (T_op φ₂.1) y = R (τ₂ y) (φ₂.1 (τ₂ y)) := by
        dsimp only [T_op]
        split_ifs
        rfl
      rw [Real.dist_eq, hv₁, hv₂]
      set θ₁ := τ₁ y
      set θ₂ := τ₂ y
      have heq1 : Θ θ₁ (φ₁.1 θ₁) = y := hτ₁.1 y
      have heq2 : Θ θ₂ (φ₂.1 θ₂) = y := hτ₂.1 y
      have hθ_eq : θ₁ - θ₂ = (Θ θ₂ (φ₂.1 θ₂) - θ₂) - (Θ θ₁ (φ₁.1 θ₁) - θ₁) := by
        linarith
      have hφ₂_d : |φ₁.1 θ₂ - φ₂.1 θ₂| ≤ d := by
        simpa [Real.dist_eq] using
          BoundedContinuousFunction.dist_coe_le_dist (f := φ₁.1) (g := φ₂.1) θ₂
      have hφ_diff : |φ₁.1 θ₁ - φ₂.1 θ₂| ≤ L * |θ₁ - θ₂| + d := by
        calc |φ₁.1 θ₁ - φ₂.1 θ₂|
            ≤ |φ₁.1 θ₁ - φ₁.1 θ₂| + |φ₁.1 θ₂ - φ₂.1 θ₂| := abs_sub_le _ _ _
          _ ≤ L * |θ₁ - θ₂| + d := add_le_add (h₁.2.2 θ₁ θ₂) hφ₂_d
      have hθ_est1 : |θ₁ - θ₂| ≤
          C_θ * (ε * Real.sqrt ε) * |θ₁ - θ₂| + C_ρ * ε * |φ₁.1 θ₁ - φ₂.1 θ₂| := by
        nth_rw 1 [hθ_eq]
        rw [abs_sub_comm (Θ θ₂ (φ₂.1 θ₂) - θ₂) (Θ θ₁ (φ₁.1 θ₁) - θ₁)]
        exact hΘ_lip θ₁ θ₂ (φ₁.1 θ₁) (φ₂.1 θ₂) (h₁.1 θ₁) (h₂.1 θ₂)
      have hθ_est2 : |θ₁ - θ₂| ≤ (1 / 2 : ℝ) * |θ₁ - θ₂| + C_ρ * ε * d := by
        have hmul1 : C_θ * (ε * Real.sqrt ε) * |θ₁ - θ₂| ≤ (1 / 4 : ℝ) * ε * |θ₁ - θ₂| := by
          calc C_θ * (ε * Real.sqrt ε) * |θ₁ - θ₂|
              = (C_θ * Real.sqrt ε) * ε * |θ₁ - θ₂| := by ring
            _ ≤ (1 / 4 : ℝ) * ε * |θ₁ - θ₂| := by gcongr
        have hmul2 : C_ρ * ε * |φ₁.1 θ₁ - φ₂.1 θ₂| ≤
            (1 / 4 : ℝ) * ε * |θ₁ - θ₂| + C_ρ * ε * d := by
          calc C_ρ * ε * |φ₁.1 θ₁ - φ₂.1 θ₂|
              ≤ C_ρ * ε * (L * |θ₁ - θ₂| + d) := by gcongr
            _ = (C_ρ * L) * ε * |θ₁ - θ₂| + C_ρ * ε * d := by ring
            _ ≤ (1 / 4 : ℝ) * ε * |θ₁ - θ₂| + C_ρ * ε * d := by gcongr
        have hhalf : (1 / 4 : ℝ) * ε * |θ₁ - θ₂| + (1 / 4 : ℝ) * ε * |θ₁ - θ₂| ≤
            (1 / 2 : ℝ) * |θ₁ - θ₂| := by
          nlinarith [abs_nonneg (θ₁ - θ₂)]
        linarith
      have hθ_bound : |θ₁ - θ₂| ≤ 2 * C_ρ * ε * d := by linarith
      have htri : |R θ₁ (φ₁.1 θ₁) - R θ₂ (φ₂.1 θ₂)| ≤
          |R θ₁ (φ₁.1 θ₁) - R θ₁ (φ₂.1 θ₂)| + |R θ₁ (φ₂.1 θ₂) - R θ₂ (φ₂.1 θ₂)| :=
        abs_sub_le _ _ _
      have hrad : |R θ₁ (φ₁.1 θ₁) - R θ₁ (φ₂.1 θ₂)| ≤ (1 - ε) * (L * |θ₁ - θ₂| + d) := by
        refine (hR_lip_ρ θ₁ (φ₁.1 θ₁) (φ₂.1 θ₂) (h₁.1 θ₁) (h₂.1 θ₂)).trans ?_
        exact mul_le_mul_of_nonneg_left hφ_diff (by linarith)
      have hang : |R θ₁ (φ₂.1 θ₂) - R θ₂ (φ₂.1 θ₂)| ≤ (L / 2) * ε * |θ₁ - θ₂| := by
        refine (hR_lip_θ θ₁ θ₂ (φ₂.1 θ₂) (h₂.1 θ₂)).trans ?_
        calc C_Rθ * (ε * Real.sqrt ε) * |θ₁ - θ₂|
            = (C_Rθ * Real.sqrt ε) * ε * |θ₁ - θ₂| := by ring
          _ ≤ (L / 2) * ε * |θ₁ - θ₂| := by gcongr
      have hLθ : ((1 - ε) * L + (L / 2) * ε) * |θ₁ - θ₂| ≤ (1 / 2 : ℝ) * ε * d := by
        have hcoeff_le : (1 - ε) * L + (L / 2) * ε ≤ L := by nlinarith
        calc ((1 - ε) * L + (L / 2) * ε) * |θ₁ - θ₂|
            ≤ L * |θ₁ - θ₂| := mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
          _ ≤ L * (2 * C_ρ * ε * d) := mul_le_mul_of_nonneg_left hθ_bound hL.le
          _ = 2 * (C_ρ * L) * ε * d := by ring
          _ ≤ 2 * (1 / 4 : ℝ) * ε * d := by gcongr
          _ = (1 / 2 : ℝ) * ε * d := by ring
      calc |R θ₁ (φ₁.1 θ₁) - R θ₂ (φ₂.1 θ₂)|
          ≤ (1 - ε) * (L * |θ₁ - θ₂| + d) + (L / 2) * ε * |θ₁ - θ₂| := by linarith
        _ = (1 - ε) * d + ((1 - ε) * L + (L / 2) * ε) * |θ₁ - θ₂| := by ring
        _ ≤ (1 - ε) * d + (1 / 2 : ℝ) * ε * d := add_le_add le_rfl hLθ
        _ = (1 - ε / 2) * d := by ring
        _ ≤ (1 - ε / 4) * d := by nlinarith
    have hdist_le : dist (T_op φ₁.1) (T_op φ₂.1) ≤ (1 - ε / 4) * d :=
      (BoundedContinuousFunction.dist_le (mul_nonneg (by linarith) hd_nonneg)).mpr hpt
    change dist (T_op φ₁.1) (T_op φ₂.1) ≤ (K : ℝ) * dist φ₁.1 φ₂.1
    exact hdist_le
  let φ₀ : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ r_star
  have hφ₀ : φ₀ ∈ S := by
    refine ⟨fun θ ↦ ?_, fun θ ↦ rfl, fun θ₁ θ₂ ↦ ?_⟩
    · simp only [φ₀, BoundedContinuousFunction.const_apply]
      constructor <;> linarith
    · simp only [φ₀, BoundedContinuousFunction.const_apply, sub_self, abs_zero]
      exact mul_nonneg hL.le (abs_nonneg _)
  let φ_star := hT_contr.efixedPoint' T_op hS_comp hT_maps φ₀ hφ₀ (edist_ne_top _ _)
  have hφ_mem : φ_star ∈ S :=
    hT_contr.efixedPoint_mem' hS_comp hT_maps hφ₀ (edist_ne_top _ _)
  have hφ_fix : T_op φ_star = φ_star :=
    hT_contr.efixedPoint_isFixedPt' hS_comp hT_maps hφ₀ (edist_ne_top _ _)
  have hτ_star := Classical.choose_spec (hInv φ_star hφ_mem)
  set τ_star := Classical.choose (hInv φ_star hφ_mem)
  refine ⟨φ_star, φ_star.continuous, hφ_mem.1, hφ_mem.2.1, hφ_mem.2.2, fun θ ↦ ?_⟩
  have hfix_pt := DFunLike.congr_fun hφ_fix (Θ θ (φ_star θ))
  have hval : (T_op φ_star) (Θ θ (φ_star θ)) =
      R (τ_star (Θ θ (φ_star θ))) (φ_star (τ_star (Θ θ (φ_star θ)))) := by
    dsimp only [T_op]
    split_ifs
    rfl
  rw [← hfix_pt, hval, hτ_star.2.1 θ]

end AbstractGraphTransform

end Dynamics
