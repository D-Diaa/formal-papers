module

public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Anchor-Norm Opial Asymptotics and Inner-Product Quadratic Form Discriminants

Iterative schemes incorporating extrapolation, momentum, optimistic corrections, or non-summable
transient oscillations—as well as continuous-time dissipative trajectories `x : ℝ → H`—need not be
monotonically Fejér contracting (`Metric.IsFejerMonotone`) toward the equilibrium set `S`, yet
still admit finite asymptotic anchor distances `lim ‖x_n - z‖` or `lim_{t → +∞} ‖x(t) - z‖` for
every `z ∈ S` via Lyapunov energy identities. Simultaneously, verifying nonnegativity or
nonpositivity of coupled energy-dissipation cross terms reduces to completing the square on binary
quadratic forms `a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2` on real pre-inner-product spaces.

This module establishes:
1. **Discrete anchor-norm Opial weak and finite-dimensional strong convergence** on complete real
   inner product spaces, requiring only existence of `lim_{n → ∞} ‖x n - z‖` (or
   `lim_{n → ∞} ‖x n - z‖ ^ 2`) for each `z ∈ S` together with weak sequential cluster membership in
   `S`, without assuming step-to-step Fejér monotonicity.
2. **Continuous-time anchor-norm Opial weak and finite-dimensional strong convergence** along
   `atTop` on `ℝ` in arbitrary complete real inner product spaces (without separability), deduced
   by combining discrete Opial convergence along diverging sampling sequences `τ_n → +∞` with
   two-anchor polarization and countable generation of `atTop` on `ℝ`.
3. **Real inner-product binary quadratic form completing-the-square and discriminant sign criteria**
   on real seminormed inner product spaces, including quantitative Schur-complement bounds
   `(c - b ^ 2 / a) * ‖y‖ ^ 2` and exact discriminant equivalences `b ^ 2 ≤ a * c` on spaces with
   nontrivial seminorm topology (and on `[Nontrivial E]` normed inner product spaces).
4. **Active `[Nontrivial]` separation and hypothesis-sharpness witnesses**: an oscillating sequence
   on any nontrivial Hilbert space that violates `Metric.IsFejerMonotone {0}` yet satisfies all
   hypotheses of the anchor-norm Opial theorem and converges weakly and strongly to `0`, and
   explicit indefinite witnesses whenever `a * c < b ^ 2`.

## Main declarations

All declarations live in `namespace NormedSpace`:

- `NormedSpace.eq_of_tendsto_norm_sub_of_tendsto_subseq_toWeakSpace`: uniqueness of weak
  subsequential cluster points in `S` under anchor-norm convergence.
- `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm_sub`,
  `NormedSpace.existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm_sub_sq`: discrete
  anchor-norm Opial weak convergence theorem (and squared-norm wrapper) in complete real inner
  product spaces.
- `NormedSpace.existsUnique_mem_and_tendsto_of_tendsto_norm_sub_of_finiteDimensional`,
  `NormedSpace.existsUnique_mem_and_tendsto_of_tendsto_norm_sub_sq_of_finiteDimensional`:
  finite-dimensional strong-convergence corollaries of the discrete anchor-norm Opial theorem.
- `NormedSpace.existsUnique_mem_and_tendsto_atTop_toWeakSpace_of_tendsto_norm_sub`,
  `NormedSpace.existsUnique_mem_and_tendsto_atTop_toWeakSpace_of_tendsto_norm_sub_sq`:
  continuous-time Opial weak convergence theorem along `atTop` on `ℝ` (and squared-norm wrapper)
  in complete real inner product spaces.
- `NormedSpace.existsUnique_mem_and_tendsto_atTop_of_tendsto_norm_sub_of_finiteDimensional`,
  `NormedSpace.existsUnique_mem_and_tendsto_atTop_of_tendsto_norm_sub_sq_of_finiteDimensional`:
  finite-dimensional strong-convergence corollaries along `atTop` on `ℝ`.
- `NormedSpace.mul_quadratic_inner_eq_norm_smul_add_smul_sq_add`: exact completing-the-square
  identity on real seminormed inner product spaces.
- `NormedSpace.sub_div_mul_norm_sq_le_quadratic_inner`,
  `NormedSpace.quadratic_inner_nonneg_of_sq_le_mul`,
  `NormedSpace.quadratic_inner_nonneg_of_sub_nonpos`: quantitative Schur lower bound and
  positive-semidefinite discriminant criteria for `0 < a`.
- `NormedSpace.quadratic_inner_le_sub_div_mul_norm_sq`,
  `NormedSpace.quadratic_inner_nonpos_of_sq_le_mul`,
  `NormedSpace.quadratic_inner_nonpos_of_sub_nonpos`: quantitative Schur upper bound and
  negative-semidefinite discriminant criteria for `a < 0`.
- `NormedSpace.exists_quadratic_inner_lt_zero_of_mul_lt_sq`,
  `NormedSpace.exists_quadratic_inner_gt_zero_of_mul_lt_sq`,
  `NormedSpace.forall_quadratic_inner_nonneg_iff_of_nontrivialTopology`,
  `NormedSpace.forall_quadratic_inner_nonpos_iff_of_nontrivialTopology`,
  `NormedSpace.forall_quadratic_inner_nonneg_iff`,
  `NormedSpace.forall_quadratic_inner_nonpos_iff`: sharpness witnesses for `a * c < b ^ 2` and
  exact discriminant equivalences under `[NontrivialTopology E]` and `[Nontrivial E]`.
- `NormedSpace.not_isFejerMonotone_singleton_zero_parity_inv_smul`,
  `NormedSpace.exists_not_isFejerMonotone_and_tendsto_norm_sub_and_tendsto`: nontrivial
  non-Fejér-monotone sequence on any `[Nontrivial H]` Hilbert space satisfying anchor-norm
  convergence and converging weakly and strongly to `0`.
-/

@[expose] public section

open Bornology Filter Real Set Topology
open scoped InnerProductSpace

namespace NormedSpace

section FiniteDimensionalWeakHelper

private lemma continuous_toWeakSpace_symm_of_finiteDimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Continuous ((toWeakSpace ℝ E).symm : WeakSpace ℝ E → E) := by
  let b := Module.finBasis ℝ E
  have hcoord : ∀ j,
      Continuous (fun w : WeakSpace ℝ E ↦ b.equivFun ((toWeakSpace ℝ E).symm w) j) := fun j ↦
    continuous_iff_continuousAt.mpr fun w ↦
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (by simpa only [LinearEquiv.apply_symm_apply] using
          (continuous_id' : Continuous (fun v : WeakSpace ℝ E ↦ v)).tendsto w))
        (b.coord j).toContinuousLinearMap
  exact ((LinearMap.continuous_of_finiteDimensional b.equivFun.symm.toLinearMap).comp
    (continuous_pi hcoord)).congr fun w ↦ by simp

private lemma tendsto_of_tendsto_toWeakSpace_of_finiteDimensional_filter
    {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {l : Filter α} {u : α → E} {z : E}
    (hu : Tendsto (fun t ↦ toWeakSpace ℝ E (u t)) l (𝓝 (toWeakSpace ℝ E z))) :
    Tendsto u l (𝓝 z) := by
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
    (continuous_toWeakSpace_symm_of_finiteDimensional.tendsto (toWeakSpace ℝ E z)).comp hu

private lemma tendsto_norm_sub_of_tendsto_norm_sub_sq
    {α E : Type*} [SeminormedAddCommGroup E] {l : Filter α} {u : α → E} {z : E} {r : ℝ}
    (hr : Tendsto (fun t ↦ ‖u t - z‖ ^ 2) l (𝓝 r)) :
    Tendsto (fun t ↦ ‖u t - z‖) l (𝓝 (Real.sqrt r)) := by
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto r).comp hr

private lemma norm_sub_sq_sub_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w z₁ z₂ : E) :
    ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
  rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
  have hinner : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
    rw [← inner_sub_right, real_inner_comm]
  linarith

end FiniteDimensionalWeakHelper

section DiscreteAnchorOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniqueness of weak subsequential cluster points in `S` under anchor-norm convergence: if
`‖x n - z‖` converges for every `z ∈ S`, and two subsequences `x ∘ φ` and `x ∘ ψ` along strictly
increasing index maps `φ, ψ : ℕ → ℕ` converge weakly to `z₁ ∈ S` and `z₂ ∈ S`, then `z₁ = z₂`. -/
theorem eq_of_tendsto_norm_sub_of_tendsto_subseq_toWeakSpace
    {S : Set H} {x : ℕ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    {z₁ z₂ : H} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hw₁ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hw₂ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun n ↦ ‖x n - z₁‖ ^ 2 - ‖x n - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hφ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (φ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₁) (innerSL ℝ (z₁ - z₂))
  have hψ_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (ψ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₂) (innerSL ℝ (z₁ - z₂))
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hφ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hφ_in.const_mul 2)).congr fun k ↦
        (norm_sub_sq_sub_norm_sub_sq (x (φ k)) z₁ z₂).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hψ.tendsto_atTop)
      ((tendsto_const_nhds.sub (hψ_in.const_mul 2)).congr fun k ↦
        (norm_sub_sq_sub_norm_sub_sq (x (ψ k)) z₁ z₂).symm)
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [inner_sub_right]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Discrete anchor-norm Opial weak convergence theorem: in a complete real inner product space `H`,
if `S ⊆ H` is nonempty, `‖x n - z‖` converges as `n → ∞` for every anchor `z ∈ S`, and every weakly
convergent subsequence `x ∘ φ` (`StrictMono φ`) has its weak limit in `S`, then `x` converges weakly
to a unique point `z⋆ ∈ S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm_sub [CompleteSpace H]
    {S : Set H} {x : ℕ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! z_star : H, z_star ∈ S ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z_star)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hl₀)
  have hbdd : IsBounded (range x) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C + ‖z₀‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hcn : ‖x n - z₀‖ ≤ C := by
      simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hC ‖x n - z₀‖ (mem_range_self n)
    calc ‖x n‖ = ‖(x n - z₀) + z₀‖ := by abel_nf
      _ ≤ ‖x n - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ C + ‖z₀‖ := add_le_add_left hcn _
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨z_star, φ₀, hφ₀, hlim₀⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp fun n ↦ mem_range_self n
  have hz_star_mem : z_star ∈ S := hcluster φ₀ hφ₀ z_star hlim₀
  have hfull : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z_star)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz_mem : z ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ z hlim_z
    have hz_eq : z = z_star :=
      eq_of_tendsto_norm_sub_of_tendsto_subseq_toWeakSpace hlim hψ hφ₀ hz_mem hz_star_mem
        hlim_z hlim₀
    exact ⟨fun k ↦ σ (τ k), hz_eq ▸ hlim_z⟩
  refine ⟨z_star, ⟨hz_star_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- Squared-norm wrapper for the discrete anchor-norm Opial weak convergence theorem: if `S ⊆ H` is
nonempty, `‖x n - z‖ ^ 2` converges as `n → ∞` for every `z ∈ S`, and every weakly convergent
subsequence of `x` has its weak limit in `S`, then `x` converges weakly to a unique point in `S`. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm_sub_sq [CompleteSpace H]
    {S : Set H} {x : ℕ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖ ^ 2) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! z_star : H, z_star ∈ S ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z_star)) :=
  existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm_sub hS
    (fun z hz ↦ let ⟨l, hl⟩ := hlim z hz; ⟨Real.sqrt l, tendsto_norm_sub_of_tendsto_norm_sub_sq hl⟩)
    hcluster

/-- Finite-dimensional strong convergence corollary of the discrete anchor-norm Opial theorem: on a
finite-dimensional real inner product space `H`, if `S ⊆ H` is nonempty, `‖x n - z‖` converges for
every `z ∈ S`, and every weakly convergent subsequence has its limit in `S`, then `x` converges
strongly to a unique point in `S`. -/
theorem existsUnique_mem_and_tendsto_of_tendsto_norm_sub_of_finiteDimensional
    [FiniteDimensional ℝ H] {S : Set H} {x : ℕ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! z_star : H, z_star ∈ S ∧ Tendsto x atTop (𝓝 z_star) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  obtain ⟨z_star, ⟨hz_mem, hz_weak⟩, -⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm_sub hS hlim hcluster
  have hz_strong : Tendsto x atTop (𝓝 z_star) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional_filter hz_weak
  exact ⟨z_star, ⟨hz_mem, hz_strong⟩, fun y hy ↦ tendsto_nhds_unique hy.2 hz_strong⟩

/-- Squared-norm finite-dimensional strong convergence corollary of the discrete anchor-norm Opial
theorem. -/
theorem existsUnique_mem_and_tendsto_of_tendsto_norm_sub_sq_of_finiteDimensional
    [FiniteDimensional ℝ H] {S : Set H} {x : ℕ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖ ^ 2) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! z_star : H, z_star ∈ S ∧ Tendsto x atTop (𝓝 z_star) :=
  existsUnique_mem_and_tendsto_of_tendsto_norm_sub_of_finiteDimensional hS
    (fun z hz ↦ let ⟨l, hl⟩ := hlim z hz; ⟨Real.sqrt l, tendsto_norm_sub_of_tendsto_norm_sub_sq hl⟩)
    hcluster

end DiscreteAnchorOpial

section ContinuousTimeOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuous-time anchor-norm Opial weak convergence theorem on `atTop`: in any complete real
inner product space `H`, if `S ⊆ H` is nonempty, `t ↦ ‖x t - z‖` converges along `atTop` for every
`z ∈ S`, and every weak sequential limit along diverging times `τ_n → +∞` lies in `S`, then
`t ↦ x t` converges weakly along `atTop` to a unique point `z⋆ ∈ S`. -/
theorem existsUnique_mem_and_tendsto_atTop_toWeakSpace_of_tendsto_norm_sub [CompleteSpace H]
    {S : Set H} {x : ℝ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hcluster : ∀ τ : ℕ → ℝ, Tendsto τ atTop atTop → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! z_star : H, z_star ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H z_star)) := by
  have hsample : ∀ τ : ℕ → ℝ, Tendsto τ atTop atTop →
      ∃ z ∈ S, Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    intro τ hτ
    obtain ⟨z, ⟨hz_mem, hz_weak⟩, -⟩ :=
      existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm_sub hS
        (fun z hz ↦ let ⟨l, hl⟩ := hlim z hz; ⟨l, hl.comp hτ⟩)
        (fun φ hφ z hz ↦ hcluster (τ ∘ φ) (hτ.comp hφ.tendsto_atTop) z hz)
    exact ⟨z, hz_mem, hz_weak⟩
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨z_star, hz_star_mem, hlim_nat⟩ := hsample (fun n : ℕ ↦ (n : ℝ)) hnat
  have hfull : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H z_star)) := by
    rw [tendsto_iff_seq_tendsto]
    intro τ hτ
    obtain ⟨z', hz'_mem, hlim_τ⟩ := hsample τ hτ
    obtain ⟨l_star, hl_star⟩ := hlim z_star hz_star_mem
    obtain ⟨l', hl'⟩ := hlim z' hz'_mem
    have hdiff : Tendsto (fun t ↦ ‖x t - z'‖ ^ 2 - ‖x t - z_star‖ ^ 2)
        atTop (𝓝 (l' ^ 2 - l_star ^ 2)) :=
      (hl'.pow 2).sub (hl_star.pow 2)
    have hnat_in : Tendsto (fun n : ℕ ↦ ⟪z' - z_star, x n⟫_ℝ) atTop (𝓝 ⟪z' - z_star, z_star⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim_nat) (innerSL ℝ (z' - z_star))
    have hτ_in : Tendsto (fun n : ℕ ↦ ⟪z' - z_star, x (τ n)⟫_ℝ) atTop (𝓝 ⟪z' - z_star, z'⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim_τ) (innerSL ℝ (z' - z_star))
    have heq_nat : l' ^ 2 - l_star ^ 2 = ‖z'‖ ^ 2 - ‖z_star‖ ^ 2 - 2 * ⟪z' - z_star, z_star⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hnat)
        ((tendsto_const_nhds.sub (hnat_in.const_mul 2)).congr fun n ↦
          (norm_sub_sq_sub_norm_sub_sq (x n) z' z_star).symm)
    have heq_τ : l' ^ 2 - l_star ^ 2 = ‖z'‖ ^ 2 - ‖z_star‖ ^ 2 - 2 * ⟪z' - z_star, z'⟫_ℝ :=
      tendsto_nhds_unique (hdiff.comp hτ)
        ((tendsto_const_nhds.sub (hτ_in.const_mul 2)).congr fun n ↦
          (norm_sub_sq_sub_norm_sub_sq (x (τ n)) z' z_star).symm)
    have hzero : ⟪z' - z_star, z' - z_star⟫_ℝ = 0 := by
      rw [inner_sub_right]
      linarith
    have hz_eq : z' = z_star := sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    exact hz_eq ▸ hlim_τ
  refine ⟨z_star, ⟨hz_star_mem, hfull⟩, ?_⟩
  rintro y ⟨-, hy_lim⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy_lim hfull)

/-- Squared-norm wrapper for the continuous-time Opial weak convergence theorem on `atTop`. -/
theorem existsUnique_mem_and_tendsto_atTop_toWeakSpace_of_tendsto_norm_sub_sq [CompleteSpace H]
    {S : Set H} {x : ℝ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖ ^ 2) atTop (𝓝 l))
    (hcluster : ∀ τ : ℕ → ℝ, Tendsto τ atTop atTop → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! z_star : H, z_star ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H z_star)) :=
  existsUnique_mem_and_tendsto_atTop_toWeakSpace_of_tendsto_norm_sub hS
    (fun z hz ↦ let ⟨l, hl⟩ := hlim z hz; ⟨Real.sqrt l, tendsto_norm_sub_of_tendsto_norm_sub_sq hl⟩)
    hcluster

/-- Finite-dimensional strong convergence corollary of the continuous-time Opial theorem on
`atTop`: on a finite-dimensional real inner product space `H`, if `S ⊆ H` is nonempty,
`t ↦ ‖x t - z‖` converges along `atTop` for every `z ∈ S`, and every sequential weak cluster point
along `τ_n → +∞` lies in `S`, then `t ↦ x t` converges strongly along `atTop` to a unique point in
`S`. -/
theorem existsUnique_mem_and_tendsto_atTop_of_tendsto_norm_sub_of_finiteDimensional
    [FiniteDimensional ℝ H] {S : Set H} {x : ℝ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hcluster : ∀ τ : ℕ → ℝ, Tendsto τ atTop atTop → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! z_star : H, z_star ∈ S ∧ Tendsto x atTop (𝓝 z_star) := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  obtain ⟨z_star, ⟨hz_mem, hz_weak⟩, -⟩ :=
    existsUnique_mem_and_tendsto_atTop_toWeakSpace_of_tendsto_norm_sub hS hlim hcluster
  have hz_strong : Tendsto x atTop (𝓝 z_star) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional_filter hz_weak
  exact ⟨z_star, ⟨hz_mem, hz_strong⟩, fun y hy ↦ tendsto_nhds_unique hy.2 hz_strong⟩

/-- Squared-norm finite-dimensional strong convergence corollary of the continuous-time Opial
theorem on `atTop`. -/
theorem existsUnique_mem_and_tendsto_atTop_of_tendsto_norm_sub_sq_of_finiteDimensional
    [FiniteDimensional ℝ H] {S : Set H} {x : ℝ → H} (hS : S.Nonempty)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖ ^ 2) atTop (𝓝 l))
    (hcluster : ∀ τ : ℕ → ℝ, Tendsto τ atTop atTop → ∀ z : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (τ n))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! z_star : H, z_star ∈ S ∧ Tendsto x atTop (𝓝 z_star) :=
  existsUnique_mem_and_tendsto_atTop_of_tendsto_norm_sub_of_finiteDimensional hS
    (fun z hz ↦ let ⟨l, hl⟩ := hlim z hz; ⟨Real.sqrt l, tendsto_norm_sub_of_tendsto_norm_sub_sq hl⟩)
    hcluster

end ContinuousTimeOpial

section QuadraticFormDiscriminant

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact completing-the-square identity for a binary quadratic form on a real seminormed inner
product space:
`a * (a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) = ‖a • x + b • y‖ ^ 2 + (a * c - b ^ 2) *
‖y‖ ^ 2`. -/
theorem mul_quadratic_inner_eq_norm_smul_add_smul_sq_add (a b c : ℝ) (x y : E) :
    a * (a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) =
      ‖a • x + b • y‖ ^ 2 + (a * c - b ^ 2) * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real (a • x) (b • y), norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Quantitative Schur-complement lower bound for a binary quadratic form with `0 < a` on a real
seminormed inner product space:
`(c - b ^ 2 / a) * ‖y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2`. -/
theorem sub_div_mul_norm_sq_le_quadratic_inner {a : ℝ} (ha : 0 < a) (b c : ℝ) (x y : E) :
    (c - b ^ 2 / a) * ‖y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 := by
  have hid := mul_quadratic_inner_eq_norm_smul_add_smul_sq_add a b c x y
  have hsq : 0 ≤ ‖a • x + b • y‖ ^ 2 := sq_nonneg _
  have hmul : a * ((c - b ^ 2 / a) * ‖y‖ ^ 2) = (a * c - b ^ 2) * ‖y‖ ^ 2 := by
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
  exact le_of_mul_le_mul_left (by linarith) ha

/-- Positive-semidefinite discriminant criterion (`b ^ 2 ≤ a * c` form): if `0 < a` and
`b ^ 2 ≤ a * c`, then `0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2` for all `x, y : E`. -/
theorem quadratic_inner_nonneg_of_sq_le_mul {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ a * c)
    (x y : E) : 0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 := by
  have hschur : 0 ≤ c - b ^ 2 / a := by
    rw [sub_nonneg, div_le_iff₀ ha]
    linarith
  exact (mul_nonneg hschur (sq_nonneg ‖y‖)).trans
    (sub_div_mul_norm_sq_le_quadratic_inner ha b c x y)

/-- Positive-semidefinite discriminant criterion (`b ^ 2 - a * c ≤ 0` form): if `0 < a` and
`b ^ 2 - a * c ≤ 0`, then `0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2` for all `x, y : E`. -/
theorem quadratic_inner_nonneg_of_sub_nonpos {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 - a * c ≤ 0)
    (x y : E) : 0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 :=
  quadratic_inner_nonneg_of_sq_le_mul ha (sub_nonpos.mp hdisc) x y

/-- Quantitative Schur-complement upper bound for a binary quadratic form with `a < 0` on a real
seminormed inner product space:
`a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ (c - b ^ 2 / a) * ‖y‖ ^ 2`. -/
theorem quadratic_inner_le_sub_div_mul_norm_sq {a : ℝ} (ha : a < 0) (b c : ℝ) (x y : E) :
    a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ (c - b ^ 2 / a) * ‖y‖ ^ 2 := by
  have h := sub_div_mul_norm_sq_le_quadratic_inner (neg_pos.mpr ha) (-b) (-c) x y
  have hdiv : -c - (-b) ^ 2 / -a = -(c - b ^ 2 / a) := by
    have ha_ne : a ≠ 0 := ha.ne
    field_simp
    ring
  rw [hdiv] at h
  linarith

/-- Negative-semidefinite discriminant criterion (`b ^ 2 ≤ a * c` form): if `a < 0` and
`b ^ 2 ≤ a * c`, then `a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0` for all `x, y : E`. -/
theorem quadratic_inner_nonpos_of_sq_le_mul {a b c : ℝ} (ha : a < 0) (hdisc : b ^ 2 ≤ a * c)
    (x y : E) : a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0 := by
  have h := quadratic_inner_nonneg_of_sq_le_mul (a := -a) (b := -b) (c := -c) (neg_pos.mpr ha)
    (by linarith) x y
  linarith

/-- Negative-semidefinite discriminant criterion (`b ^ 2 - a * c ≤ 0` form): if `a < 0` and
`b ^ 2 - a * c ≤ 0`, then `a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0` for all `x, y : E`. -/
theorem quadratic_inner_nonpos_of_sub_nonpos {a b c : ℝ} (ha : a < 0) (hdisc : b ^ 2 - a * c ≤ 0)
    (x y : E) : a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0 :=
  quadratic_inner_nonpos_of_sq_le_mul ha (sub_nonpos.mp hdisc) x y

variable (E) in
/-- Sharpness witness for positive semidefiniteness under `0 < a` and `a * c < b ^ 2`: on any real
seminormed inner product space `E` with `[NontrivialTopology E]`, there exist `x, y : E` such that
`a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 < 0`. -/
theorem exists_quadratic_inner_lt_zero_of_mul_lt_sq [NontrivialTopology E]
    {a b c : ℝ} (ha : 0 < a) (hdisc : a * c < b ^ 2) :
    ∃ x y : E, a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 < 0 := by
  obtain ⟨y, hy⟩ := exists_norm_ne_zero E
  refine ⟨-(b / a) • y, y, ?_⟩
  have hid := mul_quadratic_inner_eq_norm_smul_add_smul_sq_add a b c (-(b / a) • y) y
  have hzero_vec : a • (-(b / a) • y) + b • y = 0 := by
    rw [smul_smul, ← add_smul]
    have hcoef : a * -(b / a) + b = 0 := by
      have ha_ne : a ≠ 0 := ha.ne'
      field_simp
      ring
    rw [hcoef, zero_smul]
  rw [hzero_vec, norm_zero, zero_pow two_ne_zero, zero_add] at hid
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_iff.mpr hy
  have hrhs_neg : (a * c - b ^ 2) * ‖y‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hdisc) hy_pos
  have hmul_neg : a * (a * ‖-(b / a) • y‖ ^ 2 + 2 * b * ⟪-(b / a) • y, y⟫_ℝ + c * ‖y‖ ^ 2) < 0 :=
    hid.trans_lt hrhs_neg
  exact neg_of_mul_neg_right hmul_neg ha.le

variable (E) in
/-- Sharpness witness for negative semidefiniteness under `a < 0` and `a * c < b ^ 2`: on any real
seminormed inner product space `E` with `[NontrivialTopology E]`, there exist `x, y : E` such that
`0 < a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2`. -/
theorem exists_quadratic_inner_gt_zero_of_mul_lt_sq [NontrivialTopology E]
    {a b c : ℝ} (ha : a < 0) (hdisc : a * c < b ^ 2) :
    ∃ x y : E, 0 < a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 := by
  obtain ⟨x, y, hxy⟩ := exists_quadratic_inner_lt_zero_of_mul_lt_sq E
    (a := -a) (b := -b) (c := -c) (neg_pos.mpr ha) (by linarith)
  exact ⟨x, y, by linarith⟩

variable (E) in
/-- Exact discriminant characterization of positive semidefiniteness on a real seminormed inner
product space with `[NontrivialTopology E]` when `0 < a`:
`(∀ x y : E, 0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) ↔ b ^ 2 ≤ a * c`. -/
theorem forall_quadratic_inner_nonneg_iff_of_nontrivialTopology [NontrivialTopology E]
    {a b c : ℝ} (ha : 0 < a) :
    (∀ x y : E, 0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) ↔ b ^ 2 ≤ a * c := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, fun hdisc x y ↦
    quadratic_inner_nonneg_of_sq_le_mul ha hdisc x y⟩
  obtain ⟨x, y, hxy⟩ := exists_quadratic_inner_lt_zero_of_mul_lt_sq E ha hlt
  exact (h x y).not_gt hxy

variable (E) in
/-- Exact discriminant characterization of negative semidefiniteness on a real seminormed inner
product space with `[NontrivialTopology E]` when `a < 0`:
`(∀ x y : E, a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0) ↔ b ^ 2 ≤ a * c`. -/
theorem forall_quadratic_inner_nonpos_iff_of_nontrivialTopology [NontrivialTopology E]
    {a b c : ℝ} (ha : a < 0) :
    (∀ x y : E, a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0) ↔ b ^ 2 ≤ a * c := by
  refine ⟨fun h ↦ le_of_not_gt fun hlt ↦ ?_, fun hdisc x y ↦
    quadratic_inner_nonpos_of_sq_le_mul ha hdisc x y⟩
  obtain ⟨x, y, hxy⟩ := exists_quadratic_inner_gt_zero_of_mul_lt_sq E ha hlt
  exact (h x y).not_gt hxy

end Seminormed

section Normed

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- Exact discriminant characterization of positive semidefiniteness on a nontrivial real normed
inner product space when `0 < a`:
`(∀ x y : E, 0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) ↔ b ^ 2 ≤ a * c`. -/
theorem forall_quadratic_inner_nonneg_iff {a b c : ℝ} (ha : 0 < a) :
    (∀ x y : E, 0 ≤ a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) ↔ b ^ 2 ≤ a * c :=
  forall_quadratic_inner_nonneg_iff_of_nontrivialTopology E ha

/-- Exact discriminant characterization of negative semidefiniteness on a nontrivial real normed
inner product space when `a < 0`:
`(∀ x y : E, a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0) ↔ b ^ 2 ≤ a * c`. -/
theorem forall_quadratic_inner_nonpos_iff {a b c : ℝ} (ha : a < 0) :
    (∀ x y : E, a * ‖x‖ ^ 2 + 2 * b * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2 ≤ 0) ↔ b ^ 2 ≤ a * c :=
  forall_quadratic_inner_nonpos_iff_of_nontrivialTopology E ha

end Normed

end QuadraticFormDiscriminant

section Witnesses

/-- Oscillating damped sequence `n ↦ (if Even n then 0 else 1 / (n + 1 : ℝ)) • v` along any nonzero
vector `v ≠ 0` in a real normed space is not Fejér monotone with respect to `{0}`. -/
theorem not_isFejerMonotone_singleton_zero_parity_inv_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    ¬ Metric.IsFejerMonotone ({0} : Set E)
      (fun n : ℕ ↦ (if Even n then (0 : ℝ) else 1 / ((n : ℝ) + 1)) • v) := by
  rw [Metric.isFejerMonotone_iff]
  intro h
  have h0 := h 0 (mem_singleton 0) 0
  have heven0 : Even (0 : ℕ) := ⟨0, rfl⟩
  have hnot_even1 : ¬ Even (1 : ℕ) := Nat.not_even_one
  simp only [zero_add, heven0, hnot_even1, ↓reduceIte, zero_smul, dist_zero_right, norm_zero,
    Nat.cast_one, norm_smul] at h0
  have hhalf : ‖(1 : ℝ) / (1 + 1)‖ = 1 / 2 := by norm_num
  rw [hhalf] at h0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  linarith

/-- Active non-Fejér-monotone witness on any nontrivial complete real inner product space `H`: the
oscillating sequence `x n = (if Even n then 0 else 1 / (n + 1 : ℝ)) • v` (`v ≠ 0`) violates
`Metric.IsFejerMonotone {0} x`, yet satisfies `‖x n - 0‖ → 0`, has all weak sequential cluster
points in `{0}`, and converges both weakly (via the discrete anchor-norm Opial theorem) and strongly
to the unique equilibrium `0 ∈ ({0} : Set H)`. -/
theorem exists_not_isFejerMonotone_and_tendsto_norm_sub_and_tendsto
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ x : ℕ → H,
      ¬ Metric.IsFejerMonotone ({0} : Set H) x ∧
      (∀ z ∈ ({0} : Set H), ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l)) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
          z ∈ ({0} : Set H)) ∧
      Tendsto x atTop (𝓝 0) ∧
      ∃! z_star : H, z_star ∈ ({0} : Set H) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z_star)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  set c : ℕ → ℝ := fun n ↦ if Even n then (0 : ℝ) else 1 / ((n : ℝ) + 1)
  set x : ℕ → H := fun n ↦ c n • v
  have hc_nonneg (n : ℕ) : 0 ≤ c n := by
    dsimp [c]
    split_ifs
    · exact le_rfl
    · positivity
  have hc_le (n : ℕ) : c n ≤ 1 / ((n : ℝ) + 1) := by
    dsimp [c]
    split_ifs
    · positivity
    · exact le_rfl
  have hc_zero : Tendsto c atTop (𝓝 0) :=
    squeeze_zero hc_nonneg hc_le tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_strong : Tendsto x atTop (𝓝 0) := by
    simpa only [zero_smul] using hc_zero.smul_const v
  have hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
    ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hx_strong
  have hlim : ∀ z ∈ ({0} : Set H), ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l) := by
    rintro z (rfl : z = 0)
    refine ⟨0, ?_⟩
    simpa only [sub_zero] using tendsto_zero_iff_norm_tendsto_zero.mp hx_strong
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
        z ∈ ({0} : Set H) := by
    intro φ hφ z hz
    have hsub : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H 0)) :=
      hx_weak.comp hφ.tendsto_atTop
    exact mem_singleton_iff.mpr ((toWeakSpace ℝ H).injective (tendsto_nhds_unique hz hsub))
  exact ⟨x, not_isFejerMonotone_singleton_zero_parity_inv_smul hv, hlim, hcluster, hx_strong,
    existsUnique_mem_and_tendsto_toWeakSpace_of_tendsto_norm_sub (singleton_nonempty 0)
      hlim hcluster⟩

end Witnesses

end NormedSpace
