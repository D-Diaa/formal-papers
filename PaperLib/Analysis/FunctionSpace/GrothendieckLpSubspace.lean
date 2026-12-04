/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Closed-Graph Inclusions, Lyapunov Interpolation, and Grothendieck's $L^p \cap L^\infty$ Theorem

On a probability space `(M, μ)`, if a closed `𝕜`-subspace `S` of `Lp 𝕜 p μ` (`1 ≤ p ≤ q ≤ ∞`)
consists of functions whose `μ`-almost-everywhere classes belong to `Lp 𝕜 q μ`, the Closed Graph
Theorem upgrades `S →ₗ[𝕜] Lp 𝕜 q μ` to a continuous linear closed embedding. Combining this bound
with Lyapunov interpolation and an `L^2`–`L^∞` orthonormal Parseval estimate yields Grothendieck's
theorem: every closed subspace of `Lp 𝕜 p μ` (`1 ≤ p < ∞`) contained in `Lp 𝕜 ⊤ μ` is
finite-dimensional, with explicit `finrank` bound quadratic in its `L^2 → L^∞` constant.

All results in this module are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.Submodule.lpInclusionLinearMap`,
  `PaperLib.MeasureTheory.Submodule.lpInclusionCLM`: algebraic and continuous linear inclusions
  `S →L[𝕜] Lp 𝕜 q μ` (`1 ≤ p ≤ q`) of a closed subspace `S ≤ Lp 𝕜 p μ` contained in `Lp 𝕜 q μ`.
* `PaperLib.MeasureTheory.Submodule.lpTopL2Bound`: explicit positive `L^2 → L^∞` constant
  constructed from `‖lpInclusionCLM le_top S hClosed hSub‖` for `1 ≤ p < ∞`.
* `PaperLib.MeasureTheory.finUniformMeasure`: uniform probability measure
  `(n : ℝ≥0∞)⁻¹ • Measure.count` on `Fin n`.

## Main results

* `PaperLib.MeasureTheory.Submodule.continuous_lpInclusionLinearMap`,
  `PaperLib.MeasureTheory.Submodule.norm_le_norm_lpInclusionCLM`,
  `PaperLib.MeasureTheory.Submodule.isClosedEmbedding_lpInclusionCLM`,
  `PaperLib.MeasureTheory.Submodule.norm_lpInclusionCLM_ge_one`,
  `PaperLib.MeasureTheory.Submodule.exists_gt_one_norm_lpInclusionCLM_le`: closed-graph
  continuity, norm lower bound, closed embedding, and operator-norm bounds for `lpInclusionCLM`.
* `PaperLib.MeasureTheory.Lp.norm_ofReal_le_rpow_norm_ofReal_mul_rpow_norm_two`,
  `PaperLib.MeasureTheory.Lp.norm_ofReal_le_rpow_norm_top_mul_rpow_norm_two`,
  `PaperLib.MeasureTheory.Submodule.norm_lpInclusionCLM_le_mul_norm_two_of_le_two`,
  `PaperLib.MeasureTheory.Submodule.norm_lpInclusionCLM_ofReal_le_rpow_mul_norm_two`,
  `PaperLib.MeasureTheory.Submodule.norm_lpInclusionCLM_top_ofReal_le_rpow_mul_norm_two`:
  Lyapunov `L^2`–`L^p`–`L^q` and `L^2`–`L^p`–`L^∞` interpolation and `L^p` to `L^2` norm upgrades.
* `PaperLib.MeasureTheory.card_le_sq_of_orthonormal_norm_top_le`,
  `PaperLib.MeasureTheory.Submodule.finrank_le_sq_of_norm_top_le_norm_two`,
  `PaperLib.MeasureTheory.Submodule.finrank_le_lpTopL2Bound_sq`,
  `PaperLib.MeasureTheory.Submodule.finiteDimensional_of_isClosed_of_le_lp_top`: Grothendieck's
  `L^p ∩ L^∞` subspace theorem and quantitative quadratic dimension bounds.
* Compact continuous-function corollaries in `PaperLib.MeasureTheory.Submodule`:
  `finiteDimensional_of_isClosed_of_forall_exists_continuousMap_ae_eq`
  and `PaperLib.MeasureTheory.Submodule.finiteDimensional_of_isClosed_of_le_range_toLp`,
  `PaperLib.ContinuousMap.Submodule.finiteDimensional_of_isClosed_image_toLp`,
  `PaperLib.ContinuousMap.Submodule.finiteDimensional_of_isClosed_image_toLp_of_isOpenPosMeasure`,
  and `PaperLib.ContinuousMap.Submodule.finiteDimensional_of_isClosed_of_isEmbedding_toLp`.
* `PaperLib.MeasureTheory.Submodule.norm_lpInclusionCLM_top_finUniformMeasure`,
  `PaperLib.MeasureTheory.Submodule.lpTopL2Bound_top_finUniformMeasure`,
  `PaperLib.MeasureTheory.Submodule.finrank_eq_sq_lpTopL2Bound_top_finUniformMeasure`,
  `PaperLib.MeasureTheory.mem_lp_top_nat_count`,
  `PaperLib.MeasureTheory.not_finiteDimensional_lp_nat_count`,
  `PaperLib.MeasureTheory.Submodule.not_finiteDimensional_top_lp_nat_count`:
  sharpness witness on `(Fin n, finUniformMeasure n)` and counterexample on `(ℕ, Measure.count)`.

## References

* A. Grothendieck, *Sur certains sous-espaces vectoriels de $L^p$*,
  Canadian Journal of Mathematics **6** (1954), 158–160,
  DOI `10.4153/cjm-1954-017-x`.
* W. Rudin, *Projections on invariant subspaces*,
  Proceedings of the American Mathematical Society **13** (1962), 429–432,
  DOI `10.1090/s0002-9939-1962-0138012-4`.
* J. Lindenstrauss and A. Pełczyński, *Absolutely summing operators in $L_p$-spaces and their
  applications*, Studia Mathematica **29** (1968), 275–326,
  DOI `10.4064/sm-29-3-275-326`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics, vol. 233, Springer, 2016, DOI `10.1007/978-3-319-31557-7`.
* J. B. Conway, *A Course in Functional Analysis*, Graduate Texts in Mathematics, vol. 96,
  Springer, 1985, DOI `10.1007/978-1-4757-3828-5`.
-/

public section
noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ComplexConjugate InnerProductSpace

namespace PaperLib.MeasureTheory.Submodule

/-! ### 1. Closed-Graph Inclusion of `L^p` Subspaces into `L^q` -/

section LinearMap
variable {M 𝕜 : Type*} [MeasurableSpace M] {μ : Measure M} [RCLike 𝕜] {p q : ℝ≥0∞}

/-- Algebraic linear map `S →ₗ[𝕜] Lp 𝕜 q μ` sending each `f ∈ S` (`S : Submodule 𝕜 (Lp 𝕜 p μ)`)
to the same `μ`-almost-everywhere equivalence class in `Lp 𝕜 q μ`. -/
def lpInclusionLinearMap (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) : S →ₗ[𝕜] Lp 𝕜 q μ where
  toFun f := ⟨((f : Lp 𝕜 p μ) : M →ₘ[μ] 𝕜), hSub f.1 f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `PaperLib.MeasureTheory.Submodule.lpInclusionLinearMap`. -/
theorem lpInclusionLinearMap_def (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) (f : S) :
    lpInclusionLinearMap S hSub f = ⟨((f : Lp 𝕜 p μ) : M →ₘ[μ] 𝕜), hSub f.1 f.2⟩ := by rfl

@[simp, grind =] theorem coe_lpInclusionLinearMap (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) (f : S) :
    ((lpInclusionLinearMap S hSub f : Lp 𝕜 q μ) : M →ₘ[μ] 𝕜) = ((f : Lp 𝕜 p μ) : M →ₘ[μ] 𝕜) := by
  rfl

/-- `lpInclusionLinearMap` is injective since it preserves the underlying `AEEqFun` class. -/
theorem lpInclusionLinearMap_injective (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) :
    Function.Injective (lpInclusionLinearMap S hSub) := fun _ _ hxy ↦
  Subtype.ext <| Subtype.ext <| congr_arg (fun g : Lp 𝕜 q μ ↦ (g : M →ₘ[μ] 𝕜)) hxy
end LinearMap

section ClosedGraph
variable {M 𝕜 : Type*} [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ] [RCLike 𝕜]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- By the Closed Graph Theorem, if `S` is a closed subspace of `Lp 𝕜 p μ` (`1 ≤ p ≤ q`) on a
probability space whose elements lie in `Lp 𝕜 q μ`, then `lpInclusionLinearMap S hSub` is
continuous. -/
theorem continuous_lpInclusionLinearMap (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) :
    Continuous (lpInclusionLinearMap S hSub) := by
  have : CompleteSpace S := hClosed.completeSpace_coe
  refine (lpInclusionLinearMap S hSub).continuous_of_seq_closed_graph fun u x y hu hJu ↦ ?_
  let y_p : Lp 𝕜 p μ := ⟨(y : M →ₘ[μ] 𝕜), Lp.antitone hpq y.2⟩
  have hbound : ∀ n, ‖(u n : Lp 𝕜 p μ) - y_p‖ ≤ ‖lpInclusionLinearMap S hSub (u n) - y‖ :=
    fun n ↦ by
      rw [Lp.norm_def, Lp.norm_def, show (((u n : Lp 𝕜 p μ) - y_p : Lp 𝕜 p μ) : M → 𝕜) =
        ((lpInclusionLinearMap S hSub (u n) - y : Lp 𝕜 q μ) : M → 𝕜) from rfl]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le hpq)
  have hy_p : Tendsto (fun n ↦ (u n : Lp 𝕜 p μ)) atTop (𝓝 y_p) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) hbound (tendsto_iff_norm_sub_tendsto_zero.mp hJu)
  exact Subtype.ext <| congr_arg (fun g : Lp 𝕜 p μ ↦ (g : M →ₘ[μ] 𝕜)) <|
    tendsto_nhds_unique hy_p ((continuous_subtype_val.tendsto x).comp hu)

/-- Continuous linear inclusion `S →L[𝕜] Lp 𝕜 q μ` of a closed subspace `S ≤ Lp 𝕜 p μ`
(`1 ≤ p ≤ q`) on a probability space into `Lp 𝕜 q μ`, obtained via the Closed Graph Theorem. -/
def lpInclusionCLM (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) :
    S →L[𝕜] Lp 𝕜 q μ :=
  ⟨lpInclusionLinearMap S hSub, continuous_lpInclusionLinearMap hpq S hClosed hSub⟩

/-- Definitional unfolding of `PaperLib.MeasureTheory.Submodule.lpInclusionCLM`. -/
theorem lpInclusionCLM_def (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) :
    lpInclusionCLM hpq S hClosed hSub =
      ⟨lpInclusionLinearMap S hSub, continuous_lpInclusionLinearMap hpq S hClosed hSub⟩ := by
  rfl

@[simp, grind =] theorem toLinearMap_lpInclusionCLM (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) :
    (lpInclusionCLM hpq S hClosed hSub : S →ₗ[𝕜] Lp 𝕜 q μ) = lpInclusionLinearMap S hSub := by
  rfl

@[simp, grind =] theorem lpInclusionCLM_apply (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ)
    (x : S) : lpInclusionCLM hpq S hClosed hSub x = lpInclusionLinearMap S hSub x := by rfl

/-- `lpInclusionCLM` is injective. -/
theorem lpInclusionCLM_injective (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) :
    Function.Injective (lpInclusionCLM hpq S hClosed hSub) := lpInclusionLinearMap_injective S hSub

/-- On a probability space with `p ≤ q`, `‖x‖ ≤ ‖lpInclusionCLM hpq S hClosed hSub x‖`. -/
theorem norm_le_norm_lpInclusionCLM (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ)
    (x : S) : ‖x‖ ≤ ‖lpInclusionCLM hpq S hClosed hSub x‖ :=
  ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_le_eLpNorm_of_exponent_le hpq)

/-- `lpInclusionCLM` is a topological closed embedding of `S` into `Lp 𝕜 q μ`. -/
theorem isClosedEmbedding_lpInclusionCLM (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) :
    Topology.IsClosedEmbedding (lpInclusionCLM hpq S hClosed hSub) := by
  have : CompleteSpace S := hClosed.completeSpace_coe
  exact ((lpInclusionCLM hpq S hClosed hSub).antilipschitz_of_bound (K := 1) fun x ↦ by
      simpa using norm_le_norm_lpInclusionCLM hpq S hClosed hSub x).isClosedEmbedding
    (lpInclusionCLM hpq S hClosed hSub).uniformContinuous

/-- When `S` is nontrivial, `1 ≤ ‖lpInclusionCLM hpq S hClosed hSub‖`. -/
theorem norm_lpInclusionCLM_ge_one (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ)) [Nontrivial S]
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) :
    1 ≤ ‖lpInclusionCLM hpq S hClosed hSub‖ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hx)
  exact (one_mul ‖x‖).trans_le <| (norm_le_norm_lpInclusionCLM hpq S hClosed hSub x).trans
    ((lpInclusionCLM hpq S hClosed hSub).le_opNorm x)

/-- There exists `K > 1` with `‖lpInclusionCLM hpq S hClosed hSub x‖ ≤ K * ‖x‖` for all `x : S`. -/
theorem exists_gt_one_norm_lpInclusionCLM_le (hpq : p ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ) :
    ∃ K : ℝ, 1 < K ∧ ∀ x : S, ‖lpInclusionCLM hpq S hClosed hSub x‖ ≤ K * ‖x‖ :=
  ⟨max 2 (‖lpInclusionCLM hpq S hClosed hSub‖ + 1), lt_of_lt_of_le one_lt_two (le_max_left _ _),
    fun x ↦ ((lpInclusionCLM hpq S hClosed hSub).le_opNorm x).trans <|
      mul_le_mul_of_nonneg_right ((lt_add_one _).le.trans (le_max_right _ _)) (norm_nonneg x)⟩

end ClosedGraph
end PaperLib.MeasureTheory.Submodule

namespace PaperLib.MeasureTheory
/-! ### 2. Lyapunov `L^2`–`L^p`–`L^q` and `L^2`–`L^p`–`L^∞` Norm Upgrades -/

section LyapunovLp

variable {M 𝕜 : Type*} [MeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ] [RCLike 𝕜]

/-- **Lyapunov `L^2`–`L^p`–`L^q` interpolation** for real exponents `2 < p < q` on a finite-measure
space: `‖g|_p‖ ≤ ‖g‖_q ^ (q * (p - 2) / (p * (q - 2))) * ‖g|_2‖ ^ (2 * (q - p) / (p * (q - 2)))`. -/
theorem Lp.norm_ofReal_le_rpow_norm_ofReal_mul_rpow_norm_two {p q : ℝ} (hp2 : 2 < p)
    (hpq : p < q) (g : Lp 𝕜 (ENNReal.ofReal q) μ) :
    ‖(⟨(g : M →ₘ[μ] 𝕜), Lp.antitone (ENNReal.ofReal_le_ofReal hpq.le) g.2⟩ :
        Lp 𝕜 (ENNReal.ofReal p) μ)‖ ≤
      ‖g‖ ^ (q * (p - 2) / (p * (q - 2))) *
        ‖(⟨(g : M →ₘ[μ] 𝕜), Lp.antitone
            (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (hp2.trans hpq).le)
            g.2⟩ : Lp 𝕜 2 μ)‖ ^ (2 * (q - p) / (p * (q - 2))) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  let θ : ℝ := (p - 2) / (q - 2)
  have hθ0 : 0 < θ := div_pos (by linarith) hq2
  have h1θ_eq : 1 - θ = (q - p) / (q - 2) := by dsimp [θ]; field
  have h1θ0 : 0 < 1 - θ := h1θ_eq ▸ div_pos (by linarith) hq2
  have hgm : AEMeasurable (fun a ↦ ‖g a‖ₑ) μ := (Lp.aestronglyMeasurable g).eNorm
  have hpt : ∀ a : M, ‖g a‖ₑ ^ p =
      (fun x ↦ ‖g x‖ₑ ^ q) a ^ θ * (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) a ^ (1 - θ) := fun a ↦ by
    dsimp only; rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    rcases eq_or_ne ‖g a‖ₑ 0 with ha | ha
    · rw [ha, ENNReal.zero_rpow_of_pos hp0, ENNReal.zero_rpow_of_pos (mul_pos hq0 hθ0), zero_mul]
    · rw [← ENNReal.rpow_add _ _ ha eNorm_ne_top]; congr 1; dsimp [θ]; field
  have hlint : ∫⁻ a, ‖g a‖ₑ ^ p ∂μ ≤
      (∫⁻ a, ‖g a‖ₑ ^ q ∂μ) ^ θ * (∫⁻ a, ‖g a‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 - θ) := by
    simp_rw [hpt]
    exact ENNReal.lintegral_mul_norm_pow_le (hgm.pow_const q) (hgm.pow_const 2) hθ0.le h1θ0.le
      (add_sub_cancel θ 1)
  let g_p : Lp 𝕜 (ENNReal.ofReal p) μ :=
    ⟨(g : M →ₘ[μ] 𝕜), Lp.antitone (ENNReal.ofReal_le_ofReal hpq.le) g.2⟩
  let g_2 : Lp 𝕜 2 μ := ⟨(g : M →ₘ[μ] 𝕜),
    Lp.antitone (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (hp2.trans hpq).le)
      g.2⟩
  have hel_p : eLpNorm g_p (ENNReal.ofReal p) μ = (∫⁻ a, ‖g a‖ₑ ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable g_p), ENNReal.toReal_ofReal hp0.le]
  have hel_q : eLpNorm g (ENNReal.ofReal q) μ = (∫⁻ a, ‖g a‖ₑ ^ q ∂μ) ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable g), ENNReal.toReal_ofReal hq0.le]
  have hel_2 : eLpNorm g_2 2 μ = (∫⁻ a, ‖g a‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable g_2)]; simp [g_2]
  have heLp : eLpNorm g_p (ENNReal.ofReal p) μ ≤
      eLpNorm g (ENNReal.ofReal q) μ ^ (q * (p - 2) / (p * (q - 2))) *
        eLpNorm g_2 2 μ ^ (2 * (q - p) / (p * (q - 2))) := by
    rw [hel_p, hel_q, hel_2]
    refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 2 <;> · dsimp [θ]; field
  have hfin : eLpNorm g (ENNReal.ofReal q) μ ^ (q * (p - 2) / (p * (q - 2))) *
      eLpNorm g_2 2 μ ^ (2 * (q - p) / (p * (q - 2))) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (mul_nonneg hq0.le (by linarith))
        (mul_nonneg hp0.le hq2.le)) (Lp.eLpNorm_ne_top g)).ne
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (mul_nonneg zero_le_two (by linarith))
        (mul_nonneg hp0.le hq2.le)) (Lp.eLpNorm_ne_top g_2)).ne
  have htoReal := ENNReal.toReal_mono hfin heLp
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal

private lemma norm_le_rpow_norm_top_mul_rpow_norm_two {p : ℝ≥0∞} (hp2 : 2 < p) (hp : p ≠ ∞)
    (g : Lp 𝕜 ⊤ μ) :
    ‖(⟨(g : M →ₘ[μ] 𝕜), Lp.antitone le_top g.2⟩ : Lp 𝕜 p μ)‖ ≤
      ‖g‖ ^ ((p.toReal - 2) / p.toReal) *
        ‖(⟨(g : M →ₘ[μ] 𝕜), Lp.antitone le_top g.2⟩ : Lp 𝕜 2 μ)‖ ^ (2 / p.toReal) := by
  let r : ℝ := p.toReal
  have hr2 : 2 < r := by simpa [r] using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp).mpr hp2
  have hr0 : 0 < r := by linarith
  let g_p : Lp 𝕜 p μ := ⟨(g : M →ₘ[μ] 𝕜), Lp.antitone le_top g.2⟩
  let g_2 : Lp 𝕜 2 μ := ⟨(g : M →ₘ[μ] 𝕜), Lp.antitone le_top g.2⟩
  have hae : ∀ᵐ a ∂μ, ‖g a‖ₑ ≤ eLpNorm g ⊤ μ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]; exact eNorm_ae_le_eLpNormEssSup g μ
  have hlint : ∫⁻ a, ‖g a‖ₑ ^ r ∂μ ≤
      eLpNorm g ⊤ μ ^ (r - 2) * ∫⁻ a, ‖g a‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [← lintegral_const_mul'' _ ((Lp.aestronglyMeasurable g).eNorm.pow_const 2)]
    refine lintegral_mono_ae (hae.mono fun a ha ↦ ?_)
    rcases eq_or_ne ‖g a‖ₑ 0 with ha0 | ha0
    · rw [ha0, ENNReal.zero_rpow_of_pos hr0]; exact zero_le
    · rw [show ‖g a‖ₑ ^ r = ‖g a‖ₑ ^ (r - 2) * ‖g a‖ₑ ^ (2 : ℝ) by
        rw [← ENNReal.rpow_add _ _ ha0 eNorm_ne_top, sub_add_cancel]]
      have : 0 ≤ r - 2 := by linarith
      gcongr
  have hel_p : eLpNorm g_p p μ = (∫⁻ a, ‖g a‖ₑ ^ r ∂μ) ^ (1 / r) :=
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_two.trans hp2).ne' hp
      (Lp.aestronglyMeasurable g_p)
  have hel_2 : eLpNorm g_2 2 μ = (∫⁻ a, ‖g a‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable g_2)]; simp [g_2]
  have heLp : eLpNorm g_p p μ ≤
      eLpNorm g ⊤ μ ^ ((r - 2) / r) * eLpNorm g_2 2 μ ^ (2 / r) := by
    rw [hel_p, hel_2]
    refine (ENNReal.rpow_le_rpow hlint (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    congr 2 <;> field
  have hfin : eLpNorm g ⊤ μ ^ ((r - 2) / r) * eLpNorm g_2 2 μ ^ (2 / r) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) hr0.le) (Lp.eLpNorm_ne_top g)).ne
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) (Lp.eLpNorm_ne_top g_2)).ne
  have htoReal := ENNReal.toReal_mono hfin heLp
  rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at htoReal

/-- **Lyapunov `L^2`–`L^p`–`L^∞` interpolation** for real exponents `2 < p` on a finite-measure
space: for any `g : Lp 𝕜 ⊤ μ`, `‖g|_p‖ ≤ ‖g‖_∞ ^ ((p - 2) / p) * ‖g|_2‖ ^ (2 / p)`. -/
theorem Lp.norm_ofReal_le_rpow_norm_top_mul_rpow_norm_two {p : ℝ} (hp2 : 2 < p)
    (g : Lp 𝕜 ⊤ μ) :
    ‖(⟨(g : M →ₘ[μ] 𝕜), Lp.antitone le_top g.2⟩ : Lp 𝕜 (ENNReal.ofReal p) μ)‖ ≤
      ‖g‖ ^ ((p - 2) / p) *
        ‖(⟨(g : M →ₘ[μ] 𝕜), Lp.antitone le_top g.2⟩ : Lp 𝕜 2 μ)‖ ^ (2 / p) := by
  have hp2' : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp2
  simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using
    norm_le_rpow_norm_top_mul_rpow_norm_two hp2' ENNReal.ofReal_ne_top g

end LyapunovLp

namespace Submodule

section LyapunovUpgrade

variable {M 𝕜 : Type*} [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ] [RCLike 𝕜]

/-- When `p ≤ 2 ≤ q` on a probability space, an `L^p → L^q` norm bound `‖J_q x‖ ≤ K * ‖x‖`
(`0 ≤ K`) upgrades directly to the `L^2 → L^q` bound `‖J_q x‖ ≤ K * ‖J_2 x‖`. -/
theorem norm_lpInclusionCLM_le_mul_norm_two_of_le_two {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp2 : p ≤ 2) (h2q : 2 ≤ q) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 q μ)
    {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x : S, ‖lpInclusionCLM (hp2.trans h2q) S hClosed hSub x‖ ≤ K * ‖x‖) (x : S) :
    ‖lpInclusionCLM (hp2.trans h2q) S hClosed hSub x‖ ≤
      K * ‖lpInclusionCLM hp2 S hClosed (fun f hf ↦ Lp.antitone h2q (hSub f hf)) x‖ :=
  (hBound x).trans <| mul_le_mul_of_nonneg_left
    (norm_le_norm_lpInclusionCLM hp2 S hClosed (fun f hf ↦ Lp.antitone h2q (hSub f hf)) x) hK

private lemma rpow_self_absorbs {a b K α β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hβ : 0 < β) (hαβ : α + β = 1) (hle : a ≤ K * (a ^ α * b ^ β)) :
    a ≤ K ^ (1 / β) * b := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · positivity
  have hcancel : a ^ β ≤ K * b ^ β := by
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos ha_pos α)
    calc
      a ^ α * a ^ β = a := by rw [← Real.rpow_add ha_pos, hαβ, Real.rpow_one]
      _ ≤ K * (a ^ α * b ^ β) := hle
      _ = a ^ α * (K * b ^ β) := by ring
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg ha β) hcancel (one_div_pos.mpr hβ).le
  rwa [← Real.rpow_mul ha, mul_one_div_cancel hβ.ne', Real.rpow_one,
    Real.mul_rpow hK (Real.rpow_nonneg hb β), ← Real.rpow_mul hb,
    mul_one_div_cancel hβ.ne', Real.rpow_one] at hrpow

/-- When `2 < p < q` are real exponents on a probability space, an `L^p → L^q` norm bound
`‖J_q x‖ ≤ K * ‖x‖` (`0 < K`) upgrades via Lyapunov interpolation to
`‖J_q x‖ ≤ K ^ (((q - 2) * p) / (2 * (q - p))) * ‖J_2 x‖`. -/
theorem norm_lpInclusionCLM_ofReal_le_rpow_mul_norm_two {p q : ℝ} (hp2 : 2 < p) (hpq : p < q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (S : Submodule 𝕜 (Lp 𝕜 (ENNReal.ofReal p) μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 (ENNReal.ofReal p) μ)))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 (ENNReal.ofReal q) μ) {K : ℝ} (hK : 0 < K)
    (hBound : ∀ x : S,
      ‖lpInclusionCLM (ENNReal.ofReal_le_ofReal hpq.le) S hClosed hSub x‖ ≤ K * ‖x‖) (x : S) :
    ‖lpInclusionCLM (ENNReal.ofReal_le_ofReal hpq.le) S hClosed hSub x‖ ≤
      K ^ (((q - 2) * p) / (2 * (q - p))) *
        ‖lpInclusionLinearMap (q := 2) S
          (fun f _ ↦ Lp.antitone
            (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2.le) f.2) x‖ := by
  let Jq := lpInclusionCLM (ENNReal.ofReal_le_ofReal hpq.le) S hClosed hSub
  let J2 := lpInclusionLinearMap (q := 2) S (fun f _ ↦
    Lp.antitone (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2.le) f.2)
  have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (hp2.trans hpq).le
  have hlyap := Lp.norm_ofReal_le_rpow_norm_ofReal_mul_rpow_norm_two hp2 hpq (Jq x)
  have hx_eq : (⟨((Jq x : Lp 𝕜 (ENNReal.ofReal q) μ) : M →ₘ[μ] 𝕜),
      Lp.antitone (ENNReal.ofReal_le_ofReal hpq.le) (Jq x).2⟩ :
        Lp 𝕜 (ENNReal.ofReal p) μ) = x.1 := Subtype.ext rfl
  have hx2_eq : (⟨((Jq x : Lp 𝕜 (ENNReal.ofReal q) μ) : M →ₘ[μ] 𝕜),
      Lp.antitone h2q (Jq x).2⟩ : Lp 𝕜 2 μ) = J2 x := Subtype.ext rfl
  rw [hx_eq, hx2_eq] at hlyap
  have hp0 : p ≠ 0 := by linarith
  have hq2_ne : q - 2 ≠ 0 := by linarith
  have hqp_ne : q - p ≠ 0 := by linarith
  have hβ : 0 < 2 * (q - p) / (p * (q - 2)) :=
    div_pos (mul_pos zero_lt_two (by linarith)) (mul_pos (by linarith) (by linarith))
  have hres := rpow_self_absorbs (norm_nonneg _) (norm_nonneg _) hK.le hβ (by field)
    ((hBound x).trans (mul_le_mul_of_nonneg_left hlyap hK.le))
  rwa [show 1 / (2 * (q - p) / (p * (q - 2))) = ((q - 2) * p) / (2 * (q - p)) by field] at hres

private lemma norm_lpInclusionCLM_top_le_rpow_mul_norm_two {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 < p)
    (hp : p ≠ ∞) (S : Submodule 𝕜 (Lp 𝕜 p μ)) (hClosed : IsClosed (S : Set (Lp 𝕜 p μ)))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x : S, ‖lpInclusionCLM le_top S hClosed hSub x‖ ≤ K * ‖x‖) (x : S) :
    ‖lpInclusionCLM le_top S hClosed hSub x‖ ≤
      K ^ (p.toReal / 2) *
        ‖lpInclusionLinearMap (q := 2) S
          (fun f hf ↦ Lp.antitone (p := 2) le_top (hSub f hf)) x‖ := by
  let Jtop := lpInclusionCLM le_top S hClosed hSub
  let J2 := lpInclusionLinearMap (q := 2) S (fun f hf ↦ Lp.antitone (p := 2) le_top (hSub f hf))
  have hr2 : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp).mpr hp2
  have hlyap := norm_le_rpow_norm_top_mul_rpow_norm_two hp2 hp (Jtop x)
  have hx_eq : (⟨((Jtop x : Lp 𝕜 ⊤ μ) : M →ₘ[μ] 𝕜), Lp.antitone le_top (Jtop x).2⟩ :
      Lp 𝕜 p μ) = x.1 := Subtype.ext rfl
  have hx2_eq : (⟨((Jtop x : Lp 𝕜 ⊤ μ) : M →ₘ[μ] 𝕜),
      Lp.antitone (p := 2) le_top (Jtop x).2⟩ : Lp 𝕜 2 μ) = J2 x := Subtype.ext rfl
  rw [hx_eq, hx2_eq] at hlyap
  have hne : p.toReal ≠ 0 := by linarith
  have hres := rpow_self_absorbs (norm_nonneg _) (norm_nonneg _) hK
    (div_pos zero_lt_two (by linarith : 0 < p.toReal)) (by field)
    ((hBound x).trans (mul_le_mul_of_nonneg_left hlyap hK))
  rwa [one_div_div] at hres

/-- When `2 < p` is a real exponent on a probability space, an `L^p → L^∞` norm bound
`‖J_∞ x‖ ≤ K * ‖x‖` (`0 ≤ K`) upgrades via Lyapunov interpolation to
`‖J_∞ x‖ ≤ K ^ (p / 2) * ‖J_2 x‖`. -/
theorem norm_lpInclusionCLM_top_ofReal_le_rpow_mul_norm_two {p : ℝ} (hp2 : 2 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (S : Submodule 𝕜 (Lp 𝕜 (ENNReal.ofReal p) μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 (ENNReal.ofReal p) μ)))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ x : S, ‖lpInclusionCLM le_top S hClosed hSub x‖ ≤ K * ‖x‖) (x : S) :
    ‖lpInclusionCLM le_top S hClosed hSub x‖ ≤ K ^ (p / 2) *
      ‖lpInclusionLinearMap (q := 2) S
        (fun f hf ↦ Lp.antitone (p := 2) le_top (hSub f hf)) x‖ := by
  have hp2' : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hp2
  simpa [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using
    norm_lpInclusionCLM_top_le_rpow_mul_norm_two hp2' ENNReal.ofReal_ne_top S hClosed hSub hK
      hBound x

end LyapunovUpgrade
end Submodule

/-! ### 3. Grothendieck's `L^p ∩ L^∞` Subspace Theorem -/

section GrothendieckOrthonormal

variable {M 𝕜 ι : Type*} [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ] [RCLike 𝕜]
  [Fintype ι]

/-- **Orthonormal `L^2`–`L^∞` cardinality bound**: if `φ : ι → Lp 𝕜 2 μ` is an orthonormal family
on a probability space whose elements belong to `Lp 𝕜 ⊤ μ` and satisfy
`‖∑ i, c i • φ_∞ i‖ ≤ C * ‖c‖` for all `c : EuclideanSpace 𝕜 ι` (`0 ≤ C`), then
`(Fintype.card ι : ℝ) ≤ C ^ 2`. -/
theorem card_le_sq_of_orthonormal_norm_top_le {φ : ι → Lp 𝕜 2 μ} (hOrth : Orthonormal 𝕜 φ)
    (hφ : ∀ i, (φ i : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ c : EuclideanSpace 𝕜 ι,
      ‖∑ i, c i • (⟨(φ i : M →ₘ[μ] 𝕜), hφ i⟩ : Lp 𝕜 ⊤ μ)‖ ≤ C * ‖c‖) :
    (Fintype.card ι : ℝ) ≤ C ^ 2 := by
  let φTop : ι → Lp 𝕜 ⊤ μ := fun i ↦ ⟨(φ i : M →ₘ[μ] 𝕜), hφ i⟩
  have hae_single : ∀ c : EuclideanSpace 𝕜 ι, ∀ᵐ x ∂μ, ‖∑ i, c i * φ i x‖ ≤ C * ‖c‖ := fun c ↦ by
    let g : Lp 𝕜 ⊤ μ := ∑ i, c i • φTop i
    have hsum : (g : M → 𝕜) =ᵐ[μ] fun x ↦ ∑ i, c i * φ i x := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ c i • φTop i),
        eventually_all.mpr fun i : ι ↦ Lp.coeFn_smul (c i) (φTop i)] with x hx hsmul
      rw [hx, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hsmul i, Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ eLpNorm g ⊤ μ := by
      rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]; exact eNorm_ae_le_eLpNormEssSup g μ
    filter_upwards [hsum, h1] with x hx hnx
    rw [← hx]
    have h2 := ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) hnx
    exact (by simpa [Lp.norm_def, eNorm_eq_nnNorm] using h2 : ‖g x‖ ≤ ‖g‖).trans (hBound c)
  have : NormedSpace ℝ (EuclideanSpace 𝕜 ι) := .restrictScalars ℝ 𝕜 _
  have : FiniteDimensional ℝ (EuclideanSpace 𝕜 ι) :=
    FiniteDimensional.trans ℝ 𝕜 (EuclideanSpace 𝕜 ι)
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace 𝕜 ι)
  have : Countable D := hD_count.to_subtype
  have haeD : ∀ᵐ x ∂μ, ∀ d : D,
      ‖∑ i, (d : EuclideanSpace 𝕜 ι) i * φ i x‖ ≤ C * ‖(d : EuclideanSpace 𝕜 ι)‖ :=
    ae_all_iff.mpr fun d ↦ hae_single d.1
  have hae_sq : ∀ᵐ x ∂μ, ∑ i, ‖φ i x‖ ^ 2 ≤ C ^ 2 := by
    filter_upwards [haeD] with x hxD
    have hcont1 : Continuous (fun c : EuclideanSpace 𝕜 ι ↦ ‖∑ i, c i * φ i x‖) :=
      continuous_norm.comp <| continuous_finsetSum Finset.univ fun i _ ↦
        (PiLp.continuous_apply 2 (fun _ : ι ↦ 𝕜) i).mul continuous_const
    have hcont2 : Continuous (fun c : EuclideanSpace 𝕜 ι ↦ C * ‖c‖) :=
      continuous_const.mul continuous_norm
    have hall : ∀ c : EuclideanSpace 𝕜 ι, ‖∑ i, c i * φ i x‖ ≤ C * ‖c‖ := by
      have hcl := closure_minimal (fun c hc ↦ hxD ⟨c, hc⟩) (isClosed_le hcont1 hcont2)
      rw [hD_dense.closure_eq] at hcl
      exact fun c ↦ hcl (mem_univ c)
    let c₀ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun i : ι ↦ star (φ i x))
    set s : ℝ := ∑ i, ‖φ i x‖ ^ 2
    have hc₀_eval : ∑ i, c₀ i * φ i x = (s : 𝕜) := by
      rw [RCLike.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change star (φ i x) * φ i x = ((‖φ i x‖ ^ 2 : ℝ) : 𝕜)
      rw [← starRingEnd_apply, RCLike.conj_mul, RCLike.ofReal_pow]
    have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hs_le : s ≤ C * ‖c₀‖ := by
      have h := hall c₀; rwa [hc₀_eval, RCLike.norm_ofReal, abs_of_nonneg hs_nonneg] at h
    have hc₀_norm_sq : ‖c₀‖ ^ 2 = s := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [c₀]
    rcases hs_nonneg.eq_or_lt with h0 | hs_pos
    · rw [← h0]; exact sq_nonneg C
    · refine le_of_mul_le_mul_right ?_ hs_pos
      have hsq := (sq_le_sq₀ hs_nonneg (mul_nonneg hC (norm_nonneg c₀))).mpr hs_le
      rwa [sq s, mul_pow, hc₀_norm_sq] at hsq
  have hint : ∀ i : ι, Integrable (fun x ↦ ‖φ i x‖ ^ 2) μ := fun i ↦
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (φ i))).mp (Lp.memLp (φ i))
  have hint_one : ∀ i : ι, ∫ x, ‖φ i x‖ ^ 2 ∂μ = 1 := fun i ↦ by
    have hre : RCLike.re (inner 𝕜 (φ i) (φ i)) = ∫ x, ‖φ i x‖ ^ 2 ∂μ := by
      rw [L2.inner_def]
      simp_rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofRealCLM_apply]
      rw [(RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integral_comp_comm (hint i)]; simp
    rw [← hre, ← norm_sq_eq_re_inner (𝕜 := 𝕜), hOrth.norm_eq_one i, one_pow]
  calc
    (Fintype.card ι : ℝ) = ∫ x, ∑ i : ι, ‖φ i x‖ ^ 2 ∂μ := by
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]; simp [hint_one]
    _ ≤ ∫ _, C ^ 2 ∂μ := integral_mono_ae (integrable_finsetSum Finset.univ fun i _ ↦ hint i)
        (integrable_const _) hae_sq
    _ = C ^ 2 := by simp

end GrothendieckOrthonormal

namespace Submodule
section GrothendieckSubspace
variable {M 𝕜 : Type*} [MeasurableSpace M] {μ : Measure M} [IsProbabilityMeasure μ] [RCLike 𝕜]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma card_le_sq_of_linearIndependent_of_norm_top_le_norm_two
    (S : Submodule 𝕜 (Lp 𝕜 p μ)) (hClosed : IsClosed (S : Set (Lp 𝕜 p μ)))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ x : S, ‖lpInclusionCLM le_top S hClosed hSub x‖ ≤ C *
      ‖lpInclusionLinearMap (q := 2) S (fun f hf ↦ Lp.antitone (p := 2) le_top (hSub f hf)) x‖)
    {ι : Type*} [Fintype ι] {v : ι → S} (hv : LinearIndependent 𝕜 v) :
    (Fintype.card ι : ℝ) ≤ C ^ 2 := by
  let Jtop := lpInclusionCLM le_top S hClosed hSub
  let J2 := lpInclusionLinearMap (q := 2) S (fun f hf ↦ Lp.antitone (p := 2) le_top (hSub f hf))
  have hJ2_inj : Function.Injective J2 := lpInclusionLinearMap_injective S _
  have hv2 : LinearIndependent 𝕜 (J2 ∘ v) := hv.map' J2 (LinearMap.ker_eq_bot.mpr hJ2_inj)
  let F : Submodule 𝕜 (Lp 𝕜 2 μ) := Submodule.span 𝕜 (Set.range (J2 ∘ v))
  have : FiniteDimensional 𝕜 F := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  have hF_le : F ≤ LinearMap.range J2 := Submodule.span_le.mpr (Set.range_comp_subset_range v J2)
  have hfinrank : Module.finrank 𝕜 F = Fintype.card ι := finrank_span_eq_card hv2
  let b : OrthonormalBasis (Fin (Module.finrank 𝕜 F)) 𝕜 F := stdOrthonormalBasis 𝕜 F
  let e : S ≃ₗ[𝕜] LinearMap.range J2 := LinearEquiv.ofInjective J2 hJ2_inj
  let u : Fin (Module.finrank 𝕜 F) → S := fun i ↦ e.symm ⟨(b i).1, hF_le (b i).2⟩
  have hu : ∀ i, J2 (u i) = (b i : Lp 𝕜 2 μ) := fun i ↦
    congr_arg Subtype.val (e.apply_symm_apply ⟨(b i).1, hF_le (b i).2⟩)
  let φ : Fin (Module.finrank 𝕜 F) → Lp 𝕜 2 μ := fun i ↦ (b i : Lp 𝕜 2 μ)
  have hOrth : Orthonormal 𝕜 φ := by
    classical
    rw [orthonormal_iff_ite]; intro i j; exact orthonormal_iff_ite.mp b.orthonormal i j
  have hφ : ∀ i, (φ i : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ := fun i ↦ by
    have hcoe : (φ i : M →ₘ[μ] 𝕜) = ((u i).1 : M →ₘ[μ] 𝕜) := by dsimp only [φ]; rw [← hu i]; rfl
    exact hcoe ▸ hSub (u i).1 (u i).2
  have hBound' : ∀ c : EuclideanSpace 𝕜 (Fin (Module.finrank 𝕜 F)),
      ‖∑ i, c i • (⟨(φ i : M →ₘ[μ] 𝕜), hφ i⟩ : Lp 𝕜 ⊤ μ)‖ ≤ C * ‖c‖ := fun c ↦ by
    let x : S := ∑ i, c i • u i
    have htop_eq : (∑ i, c i • (⟨(φ i : M →ₘ[μ] 𝕜), hφ i⟩ : Lp 𝕜 ⊤ μ)) = Jtop x := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]; congr 1; apply Subtype.ext
      dsimp only [φ]; change ((b i : Lp 𝕜 2 μ) : M →ₘ[μ] 𝕜) = ((u i).1 : M →ₘ[μ] 𝕜)
      rw [← hu i]; rfl
    have h2_eq : J2 x = ((b.repr.symm c : F) : Lp 𝕜 2 μ) := by
      rw [← b.sum_repr_symm c, Submodule.coe_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hu i, Submodule.coe_smul_of_tower]
    have h2_norm : ‖J2 x‖ = ‖c‖ := by
      rw [h2_eq, Submodule.norm_coe, LinearIsometryEquiv.norm_map]
    rw [htop_eq, ← h2_norm]; exact hBound x
  simpa [hfinrank] using card_le_sq_of_orthonormal_norm_top_le hOrth hφ hC hBound'

private lemma finiteDimensional_of_norm_top_le_norm_two
    (S : Submodule 𝕜 (Lp 𝕜 p μ)) (hClosed : IsClosed (S : Set (Lp 𝕜 p μ)))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ x : S, ‖lpInclusionCLM le_top S hClosed hSub x‖ ≤ C *
      ‖lpInclusionLinearMap (q := 2) S (fun f hf ↦ Lp.antitone (p := 2) le_top (hSub f hf)) x‖) :
    FiniteDimensional 𝕜 S := by
  let B := Module.Basis.ofVectorSpace 𝕜 S
  suffices Finite (Module.Basis.ofVectorSpaceIndex 𝕜 S) from B.finiteDimensional_of_finite
  by_contra hInf
  have : Infinite (Module.Basis.ofVectorSpaceIndex 𝕜 S) := not_finite_iff_infinite.mp hInf
  let m : ℕ := Nat.floor (C ^ 2) + 1
  let emb : Fin m ↪ Module.Basis.ofVectorSpaceIndex 𝕜 S :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  have hle := card_le_sq_of_linearIndependent_of_norm_top_le_norm_two S hClosed hSub hC hBound
    (B.linearIndependent.comp emb emb.injective)
  simp only [Fintype.card_fin] at hle; push_cast [m] at hle
  exact (Nat.lt_floor_add_one (C ^ 2)).not_ge hle

/-- Quantitative `L^2`–`L^∞` dimension bound: if `S` is a closed subspace of `Lp 𝕜 p μ` (`1 ≤ p`)
on a probability space with `‖J_∞ x‖ ≤ C * ‖J_2 x‖` (`0 ≤ C`), then
`(Module.finrank 𝕜 S : ℝ) ≤ C ^ 2`. -/
theorem finrank_le_sq_of_norm_top_le_norm_two
    (S : Submodule 𝕜 (Lp 𝕜 p μ)) (hClosed : IsClosed (S : Set (Lp 𝕜 p μ)))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) {C : ℝ} (hC : 0 ≤ C)
    (hBound : ∀ x : S, ‖lpInclusionCLM le_top S hClosed hSub x‖ ≤ C *
      ‖lpInclusionLinearMap (q := 2) S (fun f hf ↦ Lp.antitone (p := 2) le_top (hSub f hf)) x‖) :
    (Module.finrank 𝕜 S : ℝ) ≤ C ^ 2 := by
  have : FiniteDimensional 𝕜 S :=
    finiteDimensional_of_norm_top_le_norm_two S hClosed hSub hC hBound
  simpa using card_le_sq_of_linearIndependent_of_norm_top_le_norm_two S hClosed hSub hC hBound
    (Module.finBasis 𝕜 S).linearIndependent

/-- Explicit positive `L^2 → L^∞` constant constructed from `‖lpInclusionCLM le_top S hClosed hSub‖`
for a closed subspace `S ≤ Lp 𝕜 p μ` (`1 ≤ p < ∞`) contained in `Lp 𝕜 ⊤ μ`. -/
def lpTopL2Bound (S : Submodule 𝕜 (Lp 𝕜 p μ)) (hClosed : IsClosed (S : Set (Lp 𝕜 p μ)))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) : ℝ :=
  max 1 ‖lpInclusionCLM le_top S hClosed hSub‖ ^ max 1 (p.toReal / 2)

/-- Definitional unfolding of `PaperLib.MeasureTheory.Submodule.lpTopL2Bound`. -/
theorem lpTopL2Bound_def (S : Submodule 𝕜 (Lp 𝕜 p μ)) (hClosed : IsClosed (S : Set (Lp 𝕜 p μ)))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) :
    lpTopL2Bound S hClosed hSub =
      max 1 ‖lpInclusionCLM le_top S hClosed hSub‖ ^ max 1 (p.toReal / 2) := by rfl

/-- `lpTopL2Bound` is strictly positive. -/
theorem lpTopL2Bound_pos (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) :
    0 < lpTopL2Bound S hClosed hSub :=
  zero_lt_one.trans_le (Real.one_le_rpow (le_max_left _ _) (zero_le_one.trans (le_max_left _ _)))

/-- For `1 ≤ p < ∞`, `lpTopL2Bound S hClosed hSub` bounds the `L^∞` norm on `S` by the `L^2`
norm. -/
theorem norm_lpInclusionCLM_top_le_lpTopL2Bound_mul_norm_two (hp : p ≠ ∞)
    (S : Submodule 𝕜 (Lp 𝕜 p μ)) (hClosed : IsClosed (S : Set (Lp 𝕜 p μ)))
    (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) (x : S) :
    ‖lpInclusionCLM le_top S hClosed hSub x‖ ≤ lpTopL2Bound S hClosed hSub *
      ‖lpInclusionLinearMap (q := 2) S (fun f hf ↦ Lp.antitone (p := 2) le_top (hSub f hf)) x‖ := by
  let N : ℝ := max 1 ‖lpInclusionCLM le_top S hClosed hSub‖
  have hN_nonneg : 0 ≤ N := zero_le_one.trans (le_max_left _ _)
  have hN_bound : ∀ y : S, ‖lpInclusionCLM le_top S hClosed hSub y‖ ≤ N * ‖y‖ := fun y ↦
    ((lpInclusionCLM le_top S hClosed hSub).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y))
  rcases le_or_gt p 2 with hp2 | hp2
  · have hpr : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp2
    rw [lpTopL2Bound_def, max_eq_left (by linarith : p.toReal / 2 ≤ 1), Real.rpow_one]
    exact norm_lpInclusionCLM_le_mul_norm_two_of_le_two hp2 le_top S hClosed hSub hN_nonneg
      hN_bound x
  · have hr2 : 2 < p.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hp).mpr hp2
    rw [lpTopL2Bound_def, max_eq_right (by linarith : 1 ≤ p.toReal / 2)]
    exact norm_lpInclusionCLM_top_le_rpow_mul_norm_two hp2 hp S hClosed hSub hN_nonneg hN_bound x

/-- **Grothendieck's `L^p ∩ L^∞` Subspace Theorem**: on a probability space, every closed subspace
`S` of `Lp 𝕜 p μ` (`1 ≤ p < ∞`) whose elements belong to `Lp 𝕜 ⊤ μ` is finite-dimensional. -/
theorem finiteDimensional_of_isClosed_of_le_lp_top (hp : p ≠ ∞) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) :
    FiniteDimensional 𝕜 S :=
  finiteDimensional_of_norm_top_le_norm_two S hClosed hSub (lpTopL2Bound_pos S hClosed hSub).le
    (norm_lpInclusionCLM_top_le_lpTopL2Bound_mul_norm_two hp S hClosed hSub)

/-- Explicit quantitative dimension bound from `lpTopL2Bound` for `1 ≤ p < ∞`:
`(Module.finrank 𝕜 S : ℝ) ≤ lpTopL2Bound S hClosed hSub ^ 2`. -/
theorem finrank_le_lpTopL2Bound_sq (hp : p ≠ ∞) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ))) (hSub : ∀ f ∈ S, (f : M →ₘ[μ] 𝕜) ∈ Lp 𝕜 ⊤ μ) :
    (Module.finrank 𝕜 S : ℝ) ≤ lpTopL2Bound S hClosed hSub ^ 2 :=
  finrank_le_sq_of_norm_top_le_norm_two S hClosed hSub (lpTopL2Bound_pos S hClosed hSub).le
    (norm_lpInclusionCLM_top_le_lpTopL2Bound_mul_norm_two hp S hClosed hSub)

end GrothendieckSubspace

/-! ### 4. Compact Continuous-Function Corollaries -/

section ContinuousCompactLp

/-- On a compact space equipped with a probability measure, any closed subspace `S ≤ Lp 𝕜 p μ`
(`1 ≤ p < ∞`) every element of which agrees `μ`-almost everywhere with a continuous function is
finite-dimensional. -/
theorem finiteDimensional_of_isClosed_of_forall_exists_continuousMap_ae_eq
    {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (S : Submodule 𝕜 (Lp 𝕜 p μ))
    (hClosed : IsClosed (S : Set (Lp 𝕜 p μ)))
    (hCont : ∀ f ∈ S, ∃ g : C(X, 𝕜), (f : X → 𝕜) =ᵐ[μ] g) :
    FiniteDimensional 𝕜 S :=
  finiteDimensional_of_isClosed_of_le_lp_top hp S hClosed fun f hf ↦
    let ⟨g, hfg⟩ := hCont f hf
    Lp.mem_Lp_of_ae_bound ‖g‖ (hfg.mono fun x hx ↦ hx.symm ▸ g.norm_coe_le_norm x)

/-- On a compact Borel probability space, any closed subspace `S ≤ Lp 𝕜 p μ` (`1 ≤ p < ∞`)
contained in `Set.range (ContinuousMap.toLp p μ 𝕜)` is finite-dimensional. -/
theorem finiteDimensional_of_isClosed_of_le_range_toLp
    {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (S : Submodule 𝕜 (Lp 𝕜 p μ)) (hClosed : IsClosed (S : Set (Lp 𝕜 p μ)))
    (hRange : (S : Set (Lp 𝕜 p μ)) ⊆ Set.range (ContinuousMap.toLp p μ 𝕜)) :
    FiniteDimensional 𝕜 S :=
  finiteDimensional_of_isClosed_of_forall_exists_continuousMap_ae_eq hp S hClosed fun _ hf ↦
    let ⟨g, hg⟩ := hRange hf; ⟨g, hg ▸ ContinuousMap.coeFn_toLp μ g⟩

end ContinuousCompactLp
end Submodule
end PaperLib.MeasureTheory

namespace PaperLib.ContinuousMap.Submodule
section CompactProbability

variable {X 𝕜 : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If `S : Submodule 𝕜 C(X, 𝕜)` on a compact Borel probability space has closed image under
`ContinuousMap.toLp p μ 𝕜` (`1 ≤ p < ∞`) and `ContinuousMap.toLp p μ 𝕜` is injective on `S`, then
`S` is finite-dimensional. -/
theorem finiteDimensional_of_isClosed_image_toLp (hp : p ≠ ∞) (S : Submodule 𝕜 C(X, 𝕜))
    (hClosed : IsClosed ((ContinuousMap.toLp p μ 𝕜) '' (S : Set C(X, 𝕜))))
    (hInj : Function.Injective (fun f : S ↦ ContinuousMap.toLp p μ 𝕜 f.1)) :
    FiniteDimensional 𝕜 S := by
  let J : C(X, 𝕜) →ₗ[𝕜] Lp 𝕜 p μ := (ContinuousMap.toLp (E := 𝕜) p μ 𝕜).toLinearMap
  let T : _root_.Submodule 𝕜 (Lp 𝕜 p μ) := S.map J
  have hT_closed : IsClosed (T : Set (Lp 𝕜 p μ)) := by rwa [_root_.Submodule.map_coe]
  have hT_range : (T : Set (Lp 𝕜 p μ)) ⊆ Set.range (ContinuousMap.toLp p μ 𝕜) := by
    rw [_root_.Submodule.map_coe]; exact Set.image_subset_range _ _
  have : FiniteDimensional 𝕜 T :=
    PaperLib.MeasureTheory.Submodule.finiteDimensional_of_isClosed_of_le_range_toLp
      hp T hT_closed hT_range
  exact FiniteDimensional.of_injective
    (LinearMap.codRestrict T (J.domRestrict S) fun f ↦ _root_.Submodule.mem_map_of_mem f.2)
    fun _ _ hxy ↦ hInj (congr_arg Subtype.val hxy)

/-- Specialization of `finiteDimensional_of_isClosed_image_toLp` under `[μ.IsOpenPosMeasure]`. -/
theorem finiteDimensional_of_isClosed_image_toLp_of_isOpenPosMeasure [μ.IsOpenPosMeasure]
    (hp : p ≠ ∞) (S : Submodule 𝕜 C(X, 𝕜))
    (hClosed : IsClosed ((ContinuousMap.toLp p μ 𝕜) '' (S : Set C(X, 𝕜)))) :
    FiniteDimensional 𝕜 S :=
  finiteDimensional_of_isClosed_image_toLp hp S hClosed
    ((ContinuousMap.toLp_injective μ).comp Subtype.val_injective)

/-- If `S : Submodule 𝕜 C(X, 𝕜)` is closed in `C(X, 𝕜)` on a compact Borel probability space and
`f ↦ ContinuousMap.toLp p μ 𝕜 f.1` (`1 ≤ p < ∞`) is a topological embedding, then `S` is
finite-dimensional. -/
theorem finiteDimensional_of_isClosed_of_isEmbedding_toLp (hp : p ≠ ∞) (S : Submodule 𝕜 C(X, 𝕜))
    (hClosed : IsClosed (S : Set C(X, 𝕜)))
    (hEmb : Topology.IsEmbedding (fun f : S ↦ ContinuousMap.toLp p μ 𝕜 f.1)) :
    FiniteDimensional 𝕜 S := by
  have : CompleteSpace S := hClosed.completeSpace_coe
  let Φ : S →L[𝕜] Lp 𝕜 p μ := (ContinuousMap.toLp p μ 𝕜).comp S.subtypeL
  have hEmbΦ : Topology.IsEmbedding Φ := hEmb
  have hnhds : Metric.ball (0 : S) 1 ∈ Filter.comap Φ (𝓝 (Φ 0)) := by
    rw [← hEmbΦ.nhds_eq_comap]; exact Metric.ball_mem_nhds 0 zero_lt_one
  obtain ⟨U, hU, hpre⟩ := Filter.mem_comap.mp hnhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (map_zero Φ ▸ hU)
  have hanti : AntilipschitzWith (Real.toNNReal (2 / δ)) Φ :=
    Φ.antilipschitz_of_bound fun x ↦ by
      rw [Real.coe_toNNReal _ (by positivity)]
      rcases eq_or_ne (Φ x) 0 with hx0 | hx0
      · simp [hEmbΦ.injective (hx0.trans (map_zero Φ).symm)]
      · have hΦx_pos : 0 < ‖Φ x‖ := norm_pos_iff.mpr hx0
        let r : ℝ := δ / (2 * ‖Φ x‖)
        have hr_pos : 0 < r := div_pos hδ (mul_pos zero_lt_two hΦx_pos)
        let y : S := (r : 𝕜) • x
        have hΦy : ‖Φ y‖ < δ := by
          have : ‖Φ y‖ = δ / 2 := by
            rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos]; dsimp [r]; field
          linarith
        have hy_lt : ‖y‖ < 1 := by simpa using hpre (hball (by simpa using hΦy))
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr_pos] at hy_lt
        have hle1 : (δ / (2 * ‖Φ x‖)) * ‖x‖ ≤ 1 := hy_lt.le
        rw [div_mul_eq_mul_div, div_le_one (mul_pos zero_lt_two hΦx_pos)] at hle1
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  have hrange_closed : IsClosed (Set.range Φ) := hanti.isClosed_range Φ.uniformContinuous
  rw [show Set.range Φ = (ContinuousMap.toLp p μ 𝕜) '' (S : Set C(X, 𝕜)) by ext g; simp [Φ]]
    at hrange_closed
  exact finiteDimensional_of_isClosed_image_toLp hp S hrange_closed hEmb.injective

end CompactProbability
end PaperLib.ContinuousMap.Submodule

namespace PaperLib.MeasureTheory
/-! ### 5. Sharpness and Infinite-Measure Witnesses -/

section FinUniformWitness

/-- Uniform measure `(n : ℝ≥0∞)⁻¹ • Measure.count` on `Fin n` (`n : ℕ`), which is a probability
measure whenever `1 ≤ n` (`[NeZero n]`). -/
def finUniformMeasure (n : ℕ) : Measure (Fin n) := (n : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `PaperLib.MeasureTheory.finUniformMeasure`. -/
theorem finUniformMeasure_def (n : ℕ) : finUniformMeasure n = (n : ℝ≥0∞)⁻¹ • Measure.count := by
  rfl

@[simp, grind =] theorem finUniformMeasure_apply (n : ℕ) (s : Set (Fin n)) :
    finUniformMeasure n s = (n : ℝ≥0∞)⁻¹ * s.encard := by
  rw [finUniformMeasure_def, smul_apply, smul_eq_mul,
    Measure.count_apply (DiscreteMeasurableSpace.forall_measurableSet s)]

@[grind =] theorem finUniformMeasure_singleton (n : ℕ) (i : Fin n) :
    finUniformMeasure n {i} = (n : ℝ≥0∞)⁻¹ := by simp [finUniformMeasure_apply]

/-- For `n ≠ 0`, `finUniformMeasure n` is a probability measure on `Fin n`. -/
instance instIsProbabilityMeasureFinUniformMeasure (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (finUniformMeasure n) where
  measure_univ := by
    rw [finUniformMeasure_def, smul_apply, smul_eq_mul, ← Finset.coe_univ,
      Measure.count_apply_finset, Finset.card_fin,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne n)) (ENNReal.natCast_ne_top n)]

private lemma ae_finUniformMeasure_iff {n : ℕ} {P : Fin n → Prop} :
    (∀ᵐ i ∂finUniformMeasure n, P i) ↔ ∀ i, P i := by
  refine ⟨fun h i ↦ ?_, ae_of_all _⟩; by_contra hi
  have hzero : finUniformMeasure n {j : Fin n | ¬P j} = 0 := h
  have hsub := measure_mono (μ := finUniformMeasure n)
    (Set.singleton_subset_iff.mpr (show i ∈ {j : Fin n | ¬P j} from hi))
  rw [hzero, nonpos_iff_eq_zero, finUniformMeasure_singleton, ENNReal.inv_eq_zero] at hsub
  exact ENNReal.natCast_ne_top n hsub

/-- Every `AEEqFun` on `(Fin n, finUniformMeasure n)` (`[NeZero n]`) belongs to
`Lp 𝕜 ⊤ (finUniformMeasure n)`. -/
theorem mem_lp_top_finUniformMeasure (n : ℕ) [NeZero n] {𝕜 : Type*} [RCLike 𝕜]
    (f : Fin n →ₘ[finUniformMeasure n] 𝕜) : f ∈ Lp 𝕜 ⊤ (finUniformMeasure n) :=
  Lp.mem_Lp_of_ae_bound (∑ j : Fin n, ‖f j‖) <| ae_of_all _ fun i ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i)

private def lpTwoFinUniformLinearEquiv (n : ℕ) [NeZero n] :
    Lp ℝ 2 (finUniformMeasure n) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofBijective
    { toFun := fun (f : Lp ℝ 2 (finUniformMeasure n)) ↦ (f : Fin n → ℝ)
      map_add' := fun (f g : Lp ℝ 2 (finUniformMeasure n)) ↦
        funext (ae_finUniformMeasure_iff.mp (Lp.coeFn_add f g))
      map_smul' := fun c (f : Lp ℝ 2 (finUniformMeasure n)) ↦ by
        ext i; simpa using ae_finUniformMeasure_iff.mp (Lp.coeFn_smul c f) i }
    ⟨fun _ _ hfg ↦ Lp.ext (ae_of_all _ (congr_fun hfg)), fun u ↦ by
      have hu : MemLp u 2 (finUniformMeasure n) :=
        MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ j : Fin n, ‖u j‖)
          (ae_of_all _ fun i ↦ Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i))
      exact ⟨hu.toLp u, funext (ae_finUniformMeasure_iff.mp (MemLp.coeFn_toLp hu))⟩⟩

namespace Submodule

/-- For `1 ≤ n`, `⊤ : Submodule ℝ (Lp ℝ 2 (finUniformMeasure n))` has dimension `n`. -/
theorem finrank_top_lp_two_finUniformMeasure {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (⊤ : Submodule ℝ (Lp ℝ 2 (finUniformMeasure n))) = n := by
  have : NeZero n := ⟨by omega⟩
  rw [_root_.Submodule.topEquiv.finrank_eq, (lpTwoFinUniformLinearEquiv n).finrank_eq,
    Module.finrank_fin_fun]

/-- Sharp `L^2 → L^∞` operator norm on `(Fin n, finUniformMeasure n)` (`[NeZero n]`):
`‖lpInclusionCLM le_top ⊤ isClosed_univ ...‖ = √n`. -/
theorem norm_lpInclusionCLM_top_finUniformMeasure (n : ℕ) [NeZero n] :
    ‖lpInclusionCLM le_top (⊤ : Submodule ℝ (Lp ℝ 2 (finUniformMeasure n))) isClosed_univ
        (fun f _ ↦ mem_lp_top_finUniformMeasure n (𝕜 := ℝ) f)‖ = √(n : ℝ) := by
  let J := lpInclusionCLM le_top (⊤ : Submodule ℝ (Lp ℝ 2 (finUniformMeasure n))) isClosed_univ
    (fun f _ ↦ mem_lp_top_finUniformMeasure n (𝕜 := ℝ) f)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  apply le_antisymm
  · refine J.opNorm_le_bound (Real.sqrt_nonneg n) fun x ↦ ?_
    let f : Lp ℝ 2 (finUniformMeasure n) := x.1
    have hpt : ∀ i : Fin n, ‖f i‖ ≤ √(n : ℝ) * ‖f‖ := fun i ↦ by
      have hel : eLpNorm f 2 (finUniformMeasure n) =
          (∫⁻ j, ‖f j‖ₑ ^ (2 : ℝ) ∂finUniformMeasure n) ^ (1 / (2 : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable f)]; simp
      have hsingle : ‖f i‖ₑ ^ (2 : ℝ) * (n : ℝ≥0∞)⁻¹ ≤
          ∫⁻ j, ‖f j‖ₑ ^ (2 : ℝ) ∂finUniformMeasure n := by
        rw [lintegral_fintype]
        simpa [finUniformMeasure_singleton] using Finset.single_le_sum
          (f := fun j : Fin n ↦ ‖f j‖ₑ ^ (2 : ℝ) * (n : ℝ≥0∞)⁻¹)
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      have hsq_enn : ‖f i‖ₑ ^ (2 : ℝ) ≤
          (n : ℝ≥0∞) * eLpNorm f 2 (finUniformMeasure n) ^ (2 : ℝ) := by
        rw [hel, ← ENNReal.rpow_mul, one_div_mul_cancel (two_ne_zero : (2 : ℝ) ≠ 0),
          ENNReal.rpow_one, show ‖f i‖ₑ ^ (2 : ℝ) =
            (n : ℝ≥0∞) * (‖f i‖ₑ ^ (2 : ℝ) * (n : ℝ≥0∞)⁻¹) by
              rw [mul_comm (‖f i‖ₑ ^ (2 : ℝ)), ← mul_assoc, ENNReal.mul_inv_cancel hn0 hntop,
                one_mul]]
        gcongr
      have hfin : (n : ℝ≥0∞) * eLpNorm f 2 (finUniformMeasure n) ^ (2 : ℝ) ≠ ∞ :=
        ENNReal.mul_ne_top hntop
          (ENNReal.rpow_lt_top_of_nonneg zero_le_two (Lp.eLpNorm_ne_top f)).ne
      have htr := ENNReal.toReal_mono hfin hsq_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← ENNReal.toReal_rpow,
        ← ENNReal.toReal_rpow, Real.rpow_two, Real.rpow_two, toReal_eNorm] at htr
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
        (by rwa [mul_pow, Real.sq_sqrt hn_real_pos.le])
    simpa [ENNReal.toReal_top] using
      Lp.norm_le_of_ae_bound (f := J x) (by positivity) (ae_of_all _ hpt)
  · let i₀ : Fin n := ⟨0, hn_pos⟩
    have hμi₀_ne_top : finUniformMeasure n {i₀} ≠ ∞ := by simp [NeZero.ne n]
    have hμi₀_ne_zero : finUniformMeasure n {i₀} ≠ 0 := by
      rw [finUniformMeasure_singleton, ENNReal.inv_ne_zero]; exact hntop
    let g2 : Lp ℝ 2 (finUniformMeasure n) :=
      indicatorConstLp 2 (measurableSet_singleton i₀) hμi₀_ne_top (1 : ℝ)
    let gtop : Lp ℝ ⊤ (finUniformMeasure n) :=
      indicatorConstLp ⊤ (measurableSet_singleton i₀) hμi₀_ne_top (1 : ℝ)
    have hgtop_eq : J ⟨g2, trivial⟩ = gtop := Subtype.ext rfl
    have hgtop_norm : ‖J ⟨g2, trivial⟩‖ = 1 := by
      rw [hgtop_eq, norm_indicatorConstLp_top hμi₀_ne_zero, norm_one]
    have htwo_toReal : (2 : ℝ≥0∞).toReal = 2 := by simp
    have hg2_norm : ‖(⟨g2, trivial⟩ : (⊤ : Submodule ℝ (Lp ℝ 2 (finUniformMeasure n))))‖ =
        (√(n : ℝ))⁻¹ := by
      change ‖g2‖ = (√(n : ℝ))⁻¹
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
        measureReal_def, finUniformMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        htwo_toReal, Real.inv_rpow hn_real_pos.le, ← Real.sqrt_eq_rpow]
    have hmul := mul_le_mul_of_nonneg_right
      (hgtop_norm ▸ hg2_norm ▸ J.le_opNorm ⟨g2, trivial⟩) (Real.sqrt_nonneg n)
    rwa [one_mul, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_real_pos).ne', mul_one] at hmul

/-- On `(Fin n, finUniformMeasure n)` (`[NeZero n]`), `lpTopL2Bound` on `⊤` equals `√n`. -/
theorem lpTopL2Bound_top_finUniformMeasure (n : ℕ) [NeZero n] :
    lpTopL2Bound (⊤ : Submodule ℝ (Lp ℝ 2 (finUniformMeasure n))) isClosed_univ
        (fun f _ ↦ mem_lp_top_finUniformMeasure n (𝕜 := ℝ) f) = √(n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have h2 : (2 : ℝ≥0∞).toReal / 2 = 1 := by norm_num
  rw [lpTopL2Bound_def, h2, max_self, Real.rpow_one, norm_lpInclusionCLM_top_finUniformMeasure n,
    max_eq_right (by simpa using Real.sqrt_le_sqrt hn1)]

/-- **Sharpness of Grothendieck's dimension bound**: on `(Fin n, finUniformMeasure n)`
(`[NeZero n]`), `S = ⊤ : Submodule ℝ (Lp ℝ 2 (finUniformMeasure n))` attains exact equality
`(Module.finrank ℝ S : ℝ) = n = (√n) ^ 2 = lpTopL2Bound S ... ^ 2`. -/
theorem finrank_eq_sq_lpTopL2Bound_top_finUniformMeasure (n : ℕ) [NeZero n] :
    (Module.finrank ℝ (⊤ : Submodule ℝ (Lp ℝ 2 (finUniformMeasure n))) : ℝ) =
      lpTopL2Bound (⊤ : Submodule ℝ (Lp ℝ 2 (finUniformMeasure n))) isClosed_univ
        (fun f _ ↦ mem_lp_top_finUniformMeasure n (𝕜 := ℝ) f) ^ 2 := by
  rw [finrank_top_lp_two_finUniformMeasure (Nat.pos_of_ne_zero (NeZero.ne n)),
    lpTopL2Bound_top_finUniformMeasure n, Real.sq_sqrt (Nat.cast_nonneg n)]

end Submodule
end FinUniformWitness

section NatCountingWitness
variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}

/-- **Infinite-measure inclusion (`ℓ^p ⊆ ℓ^∞`)**: on `(ℕ, Measure.count)` for `1 ≤ p < ∞`, every
`f : Lp 𝕜 p Measure.count` has underlying equivalence class in `Lp 𝕜 ⊤ Measure.count`. -/
theorem mem_lp_top_nat_count [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : Lp 𝕜 p (Measure.count : Measure ℕ)) :
    (f : ℕ →ₘ[Measure.count] 𝕜) ∈ Lp 𝕜 ⊤ (Measure.count : Measure ℕ) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hpt : ∀ k : ℕ, ‖f k‖ₑ ≤ eLpNorm f p (Measure.count : Measure ℕ) := fun k ↦ by
    have hsing := setLIntegral_le_lintegral ({k} : Set ℕ) (fun x : ℕ ↦ ‖f x‖ₑ ^ p.toReal)
      (μ := Measure.count)
    rw [lintegral_singleton, Measure.count_singleton, mul_one] at hsing
    have hrpow := ENNReal.rpow_le_rpow hsing (one_div_pos.mpr hpr_pos).le
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one,
      ← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (Lp.aestronglyMeasurable f)] at hrpow
  rw [Lp.mem_Lp_iff_eLpNorm_lt_top, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact (eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ hpt)).trans_lt (Lp.eLpNorm_lt_top f)

/-- **Failure of Grothendieck's theorem without finite measure**: on `(ℕ, Measure.count)`,
`Lp 𝕜 p Measure.count` is not finite-dimensional. -/
theorem not_finiteDimensional_lp_nat_count :
    ¬ FiniteDimensional 𝕜 (Lp 𝕜 p (Measure.count : Measure ℕ)) := by
  intro hfin
  let e : ℕ → Lp 𝕜 p (Measure.count : Measure ℕ) := fun k ↦
    indicatorConstLp p (measurableSet_singleton k) (by simp) (1 : 𝕜)
  have he_eval : ∀ k j : ℕ, e k j = ({k} : Set ℕ).indicator (fun _ ↦ (1 : 𝕜)) j := fun k ↦
    Measure.ae_count_iff.mp indicatorConstLp_coeFn
  have hli : LinearIndependent 𝕜 e := linearIndependent_iff.mpr fun l hl ↦ Finsupp.ext fun j ↦ by
    have h0 : (Finsupp.linearCombination 𝕜 e l : Lp 𝕜 p (Measure.count : Measure ℕ)) j = 0 := by
      have hzero := Measure.ae_count_iff.mp (Lp.coeFn_zero 𝕜 p (Measure.count : Measure ℕ)) j
      rwa [hl]
    rw [Measure.ae_count_iff.mp (Lp.coeFn_linearCombination l e) j] at h0
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, he_eval, Pi.single_apply] using h0
  let m : ℕ := Module.finrank 𝕜 (Lp 𝕜 p (Measure.count : Measure ℕ)) + 1
  have hcard := (hli.comp (Fin.val : Fin m → ℕ) Fin.val_injective).fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard; omega

/-- Submodule form of `not_finiteDimensional_lp_nat_count`: the closed submodule
`⊤ : Submodule 𝕜 (Lp 𝕜 p (Measure.count : Measure ℕ))` is contained in `Lp 𝕜 ⊤ Measure.count` for
`1 ≤ p < ∞`, yet `¬ FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 (Lp 𝕜 p Measure.count))`. -/
theorem Submodule.not_finiteDimensional_top_lp_nat_count :
    ¬ FiniteDimensional 𝕜 (⊤ : Submodule 𝕜 (Lp 𝕜 p (Measure.count : Measure ℕ))) := fun htop ↦
  let eqv : (⊤ : Submodule 𝕜 (Lp 𝕜 p (Measure.count : Measure ℕ))) ≃ₗ[𝕜]
      Lp 𝕜 p (Measure.count : Measure ℕ) := _root_.Submodule.topEquiv
  not_finiteDimensional_lp_nat_count
    (@FiniteDimensional.of_injective _ _ _ _ _ _ _ _ eqv.symm.toLinearMap eqv.symm.injective htop)

end NatCountingWitness
end PaperLib.MeasureTheory
end
