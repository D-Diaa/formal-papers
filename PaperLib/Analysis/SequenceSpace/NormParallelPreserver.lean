module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic

/-!
# Norm-Parallel and Triangle Equality Attaining Preservers on `ℓ_p` Sequence Spaces

Unconditional invariance theorems and open one-sided preserver conjectures on `lp (fun _ : Λ ↦ 𝕜) p`
over `𝕜 ∈ {ℝ, ℂ}` (`RCLike 𝕜`) for triangle equality attaining (TEA) pairs
(`‖x + y‖ = ‖x‖ + ‖y‖`) and norm-parallel pairs (`∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖`).

## Main declarations

- Unconditional scaled-isometry invariance (`lp`):
  `lp.smul_linearIsometryEquiv_preservesTEAPairsBothWays`,
  `lp.smul_linearIsometryEquiv_preservesNormParallelBothWays`,
  `lp.smul_linearIsometryEquiv_preservesTEAPairs_and_normParallel`.
- One-sided bijective preserver conjectures on `lp (fun _ : Λ ↦ 𝕜) ∞` (`lp`):
  `lp.OneSidedBijectiveTEAPreserverIsometryConjecture`,
  `lp.oneSidedBijectiveTEAPreserverIsometryConjecture_def`,
  `lp.oneSidedBijectiveTEAPreserverIsometryConjecture_iff`,
  `lp.OneSidedBijectiveNormParallelIsometryConjecture`,
  `lp.oneSidedBijectiveNormParallelIsometryConjecture_def`,
  `lp.oneSidedBijectiveNormParallelIsometryConjecture_iff`,
  `lp.oneSidedBijectiveNormParallelIsometryConjecture_imp_TEAPreserverConjecture`.
-/

public section

open scoped ENNReal

namespace lp

section ScaledIsometryInvariance

variable {𝕜 : Type*} {Λ : Type*} {E : Λ → Type*} [RCLike 𝕜]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- Any positive real scalar multiple of a linear isometric equivalence on `lp E p`
(`1 ≤ p ≤ ∞`) preserves TEA pairs in both directions. -/
theorem smul_linearIsometryEquiv_preservesTEAPairsBothWays {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {γ : ℝ} (hγ : 0 < γ) (S : lp E p ≃ₗᵢ[𝕜] lp E p) (x y : lp E p) :
    ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) x + (((γ : ℝ) : 𝕜) • S.toLinearMap) y‖ =
        ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) x‖ + ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) y‖ ↔
      ‖x + y‖ = ‖x‖ + ‖y‖ := by
  have hnorm (z : lp E p) : ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) z‖ = γ * ‖z‖ := by
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hγ]
    exact congrArg (γ * ·) (S.norm_map z)
  rw [← map_add, hnorm (x + y), hnorm x, hnorm y, ← mul_add]
  exact mul_left_cancel_iff_of_pos hγ

/-- Any positive real scalar multiple of a linear isometric equivalence on `lp E p`
(`1 ≤ p ≤ ∞`) preserves norm-parallel pairs in both directions. -/
theorem smul_linearIsometryEquiv_preservesNormParallelBothWays {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {γ : ℝ} (hγ : 0 < γ) (S : lp E p ≃ₗᵢ[𝕜] lp E p) (x y : lp E p) :
    (∃ μ : 𝕜, ‖μ‖ = 1 ∧
        ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) x + μ • (((γ : ℝ) : 𝕜) • S.toLinearMap) y‖ =
          ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) x‖ + ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) y‖) ↔
      ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖ := by
  have hnorm (z : lp E p) : ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) z‖ = γ * ‖z‖ := by
    rw [LinearMap.smul_apply, norm_smul, RCLike.norm_ofReal, abs_of_pos hγ]
    exact congrArg (γ * ·) (S.norm_map z)
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  rw [← map_smul, ← map_add, hnorm (x + μ • y), hnorm x, hnorm y, ← mul_add]
  exact mul_left_cancel_iff_of_pos hγ

/-- Combined unconditional invariance: a positive real scalar multiple of a surjective linear
isometry on `lp E p` (`1 ≤ p ≤ ∞`) preserves both TEA pairs and norm-parallel pairs in both
directions. -/
theorem smul_linearIsometryEquiv_preservesTEAPairs_and_normParallel {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {γ : ℝ} (hγ : 0 < γ) (S : lp E p ≃ₗᵢ[𝕜] lp E p) :
    (∀ x y : lp E p,
      ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) x + (((γ : ℝ) : 𝕜) • S.toLinearMap) y‖ =
          ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) x‖ + ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) y‖ ↔
        ‖x + y‖ = ‖x‖ + ‖y‖) ∧
    (∀ x y : lp E p,
      (∃ μ : 𝕜, ‖μ‖ = 1 ∧
          ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) x + μ • (((γ : ℝ) : 𝕜) • S.toLinearMap) y‖ =
            ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) x‖ + ‖(((γ : ℝ) : 𝕜) • S.toLinearMap) y‖) ↔
        ∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖) :=
  ⟨smul_linearIsometryEquiv_preservesTEAPairsBothWays hγ S,
    smul_linearIsometryEquiv_preservesNormParallelBothWays hγ S⟩

end ScaledIsometryInvariance

section OneSidedLInftyConjectures

universe u

/-- Open problem asking whether every bijective `𝕜`-linear map
`T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞` on an infinite index set `Λ` that sends
TEA pairs to TEA pairs in the forward direction is necessarily a positive scalar multiple of a
surjective linear isometry. -/
@[expose]
def OneSidedBijectiveTEAPreserverIsometryConjecture (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ (Λ : Type u) [Infinite Λ]
    (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
    (∀ x y : lp (fun _ : Λ ↦ 𝕜) ∞,
      ‖x + y‖ = ‖x‖ + ‖y‖ → ‖T x + T y‖ = ‖T x‖ + ‖T y‖) →
    ∃ (γ : ℝ) (S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
      0 < γ ∧ T.toLinearMap = ((γ : ℝ) : 𝕜) • S.toLinearMap

/-- Definitional equality for `lp.OneSidedBijectiveTEAPreserverIsometryConjecture`. -/
theorem oneSidedBijectiveTEAPreserverIsometryConjecture_def (𝕜 : Type*) [RCLike 𝕜] :
    OneSidedBijectiveTEAPreserverIsometryConjecture.{u} 𝕜 =
      (∀ (Λ : Type u) [Infinite Λ]
        (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
        (∀ x y : lp (fun _ : Λ ↦ 𝕜) ∞,
          ‖x + y‖ = ‖x‖ + ‖y‖ → ‖T x + T y‖ = ‖T x‖ + ‖T y‖) →
        ∃ (γ : ℝ) (S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
          0 < γ ∧ T.toLinearMap = ((γ : ℝ) : 𝕜) • S.toLinearMap) := rfl

/-- Characterization of `lp.OneSidedBijectiveTEAPreserverIsometryConjecture`. -/
@[simp, grind =]
theorem oneSidedBijectiveTEAPreserverIsometryConjecture_iff {𝕜 : Type*} [RCLike 𝕜] :
    OneSidedBijectiveTEAPreserverIsometryConjecture.{u} 𝕜 ↔
      ∀ (Λ : Type u) [Infinite Λ]
        (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
        (∀ x y : lp (fun _ : Λ ↦ 𝕜) ∞,
          ‖x + y‖ = ‖x‖ + ‖y‖ → ‖T x + T y‖ = ‖T x‖ + ‖T y‖) →
        ∃ (γ : ℝ) (S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
          0 < γ ∧ T.toLinearMap = ((γ : ℝ) : 𝕜) • S.toLinearMap := Iff.rfl

/-- Open problem asking whether every bijective `𝕜`-linear map
`T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞` on an infinite index set `Λ` that sends
norm-parallel pairs to norm-parallel pairs in the forward direction is necessarily a positive
scalar multiple of a surjective linear isometry. -/
@[expose]
def OneSidedBijectiveNormParallelIsometryConjecture (𝕜 : Type*) [RCLike 𝕜] : Prop :=
  ∀ (Λ : Type u) [Infinite Λ]
    (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
    (∀ x y : lp (fun _ : Λ ↦ 𝕜) ∞,
      (∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖) →
      ∃ ν : 𝕜, ‖ν‖ = 1 ∧ ‖T x + ν • T y‖ = ‖T x‖ + ‖T y‖) →
    ∃ (γ : ℝ) (S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
      0 < γ ∧ T.toLinearMap = ((γ : ℝ) : 𝕜) • S.toLinearMap

/-- Definitional equality for `lp.OneSidedBijectiveNormParallelIsometryConjecture`. -/
theorem oneSidedBijectiveNormParallelIsometryConjecture_def (𝕜 : Type*) [RCLike 𝕜] :
    OneSidedBijectiveNormParallelIsometryConjecture.{u} 𝕜 =
      (∀ (Λ : Type u) [Infinite Λ]
        (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
        (∀ x y : lp (fun _ : Λ ↦ 𝕜) ∞,
          (∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖) →
          ∃ ν : 𝕜, ‖ν‖ = 1 ∧ ‖T x + ν • T y‖ = ‖T x‖ + ‖T y‖) →
        ∃ (γ : ℝ) (S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
          0 < γ ∧ T.toLinearMap = ((γ : ℝ) : 𝕜) • S.toLinearMap) := rfl

/-- Characterization of `lp.OneSidedBijectiveNormParallelIsometryConjecture`. -/
theorem oneSidedBijectiveNormParallelIsometryConjecture_iff {𝕜 : Type*} [RCLike 𝕜] :
    OneSidedBijectiveNormParallelIsometryConjecture.{u} 𝕜 ↔
      ∀ (Λ : Type u) [Infinite Λ]
        (T : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
        (∀ x y : lp (fun _ : Λ ↦ 𝕜) ∞,
          (∃ μ : 𝕜, ‖μ‖ = 1 ∧ ‖x + μ • y‖ = ‖x‖ + ‖y‖) →
          ∃ ν : 𝕜, ‖ν‖ = 1 ∧ ‖T x + ν • T y‖ = ‖T x‖ + ‖T y‖) →
        ∃ (γ : ℝ) (S : lp (fun _ : Λ ↦ 𝕜) ∞ ≃ₗᵢ[𝕜] lp (fun _ : Λ ↦ 𝕜) ∞),
          0 < γ ∧ T.toLinearMap = ((γ : ℝ) : 𝕜) • S.toLinearMap := Iff.rfl

/-- An affirmative answer to `lp.OneSidedBijectiveNormParallelIsometryConjecture` implies an
affirmative answer to `lp.OneSidedBijectiveTEAPreserverIsometryConjecture`. -/
theorem oneSidedBijectiveNormParallelIsometryConjecture_imp_TEAPreserverConjecture
    {𝕜 : Type*} [RCLike 𝕜] :
    OneSidedBijectiveNormParallelIsometryConjecture.{u} 𝕜 →
      OneSidedBijectiveTEAPreserverIsometryConjecture.{u} 𝕜 := by
  intro hPar Λ _ T hTEA
  refine hPar Λ T fun x y ⟨μ, hμ, hpar⟩ ↦ ?_
  have hTpar := hTEA x (μ • y) (by simpa [norm_smul, hμ] using hpar)
  refine ⟨μ, hμ, ?_⟩
  simpa [map_smul, norm_smul, hμ] using hTpar

end OneSidedLInftyConjectures

end lp
