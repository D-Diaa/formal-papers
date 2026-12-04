/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalCone

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Embedded Submanifold Normal Cones, Compact Uniformized KL, and Discrete Convergence

This module connects embedded submanifold differential geometry, Fréchet and limiting variational
analysis, Bolte–Sabach–Teboulle compact uniformized Kurdyka–Łojasiewicz (`KL`) theory, and
discrete Łojasiewicz convergence rates:

1. **Submanifold normal cones and projected gradients** (`namespace VariationalAnalysis`): every
   covector on a real normed space vanishing on `submanifoldTangentSubspace` of a `C^r` (`1 ≤ r`)
   embedded submanifold `Z ⊆ E` lies in `frechetNormalCone Z y` and `limitingNormalCone Z y`. In
   real Hilbert spaces, vectors matching `fderiv ℝ g y` on the tangent subspace give Fréchet and
   limiting subgradients of `(g · : EReal) + charIndicator Z`.
2. **Compact uniformized KL along monotone sequences** (`namespace VariationalAnalysis`): along any
   nonincreasing sequence in a compact set `K` where `φ` is finite, continuous, and locally KL,
   the `ω`-limit set `Ω = {z | MapClusterPt z atTop x}` is compact, nonempty, contained in `K`, and
   constant-valued, yielding a uniformized `SatisfiesSubdiffKLOn` neighborhood entered eventually.
3. **Global finite-length convergence and concave-exponent trichotomy** (`namespace Optimization`):
   under sufficient descent and relative subgradient error bounds on a compact set in a Banach
   space, iterates have finite length and converge to a critical point in `K`, together with the
   finite-termination, R-linear, and polynomial convergence rate trichotomy parameterized by the
   concave KL exponent `θ_SU ∈ (0, 1]`, plus a non-degenerate unit-circle witness.
-/

public section

open Filter Set
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace VariationalAnalysis

/-! ### Embedded Submanifold Normal Cones and Projected Gradients -/

section SubmanifoldNormals

/-- Every continuous linear functional on a real normed space `E` vanishing on
`Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y` of a `C^r` (`1 ≤ r`) embedded submanifold
`Z ⊆ E` at `y ∈ Z` belongs to `frechetNormalCone Z y`. -/
theorem orthogonal_mem_frechetNormalCone_of_isEmbeddedSubmanifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {Z : Set E}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z)
    {y : E} (hy : y ∈ Z) {ξ : E →L[ℝ] ℝ}
    (hξ : ∀ v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y, ξ v = 0) :
    ξ ∈ frechetNormalCone Z y := by
  have hr0 : r ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hr
  obtain ⟨U, g, hU, hyU, hg, hZU, hsurj, hker⟩ := hZ.exists_local_submersion hr hy
  let G := Fin (Module.finrank ℝ E - d) → ℝ
  have hg_at : ContDiffAt ℝ r g y :=
    contMDiffAt_iff_contDiffAt.1 (hg.contMDiffAt (hU.mem_nhds hyU))
  have hg_diff : DifferentiableAt ℝ g y := hg_at.differentiableAt hr0
  have hmf_eq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, G) g y = fderiv ℝ g y :=
    hg_diff.hasFDerivAt.hasMFDerivAt.mfderiv
  let L : E →L[ℝ] G := fderiv ℝ g y
  have hL_surj : Function.Surjective L.toLinearMap := fun w ↦ by
    obtain ⟨v, hv⟩ := hsurj w
    let v' : E := v
    refine ⟨v', ?_⟩
    exact (DFunLike.congr_fun hmf_eq.symm v).trans hv
  have hker_sub : LinearMap.ker L.toLinearMap ≤ LinearMap.ker ξ.toLinearMap := fun v hv ↦ by
    rw [LinearMap.mem_ker] at hv ⊢
    apply hξ v
    rw [← hker, hmf_eq]
    exact hv
  let η₀ : G →ₗ[ℝ] ℝ :=
    ((LinearMap.ker L.toLinearMap).liftQ ξ.toLinearMap hker_sub).comp
      (L.toLinearMap.quotKerEquivOfSurjective hL_surj).symm.toLinearMap
  let η : G →L[ℝ] ℝ := η₀.toContinuousLinearMap
  have hfac : ∀ v : E, ξ v = η (L v) := fun v ↦ by
    change ξ.toLinearMap v = η₀ (L.toLinearMap v)
    simp only [η₀, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hgy : g y = 0 := ((Set.ext_iff.1 hZU y).1 ⟨hy, hyU⟩).2
  refine mem_frechetNormalCone_iff.2 ⟨hy, fun ε hε ↦ ?_⟩
  let δ : ℝ := ε / (‖η‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hyU),
    nhdsWithin_le_nhds (hg_diff.hasFDerivAt.isLittleO.bound hδ),
    self_mem_nhdsWithin] with z hzU hzb hzZ
  have hgz : g z = 0 := ((Set.ext_iff.1 hZU z).1 ⟨hzZ, hzU⟩).2
  have hLb : ‖L (z - y)‖ ≤ δ * ‖z - y‖ := by
    change ‖fderiv ℝ g y (z - y)‖ ≤ δ * ‖z - y‖
    simpa only [hgz, hgy, sub_self, zero_sub, norm_neg] using hzb
  have hcoeff : ‖η‖ * δ ≤ ε :=
    calc ‖η‖ * (ε / (‖η‖ + 1)) = (‖η‖ / (‖η‖ + 1)) * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
          (div_le_one_of_le₀ (by linarith [norm_nonneg η]) (by positivity)) hε.le
      _ = ε := one_mul ε
  calc ξ (z - y) ≤ |ξ (z - y)| := le_abs_self _
    _ = ‖η (L (z - y))‖ := by rw [hfac, Real.norm_eq_abs]
    _ ≤ ‖η‖ * ‖L (z - y)‖ := η.le_opNorm _
    _ ≤ ‖η‖ * (δ * ‖z - y‖) := mul_le_mul_of_nonneg_left hLb (norm_nonneg η)
    _ ≤ ε * ‖z - y‖ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- Every continuous linear functional on a real normed space `E` vanishing on
`Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y` of a `C^r` (`1 ≤ r`) embedded submanifold
`Z ⊆ E` at `y ∈ Z` belongs to `limitingNormalCone Z y`. -/
theorem orthogonal_mem_limitingNormalCone_of_isEmbeddedSubmanifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {Z : Set E}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z)
    {y : E} (hy : y ∈ Z) {ξ : E →L[ℝ] ℝ}
    (hξ : ∀ v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y, ξ v = 0) :
    ξ ∈ limitingNormalCone Z y :=
  frechetNormalCone_subset_limitingNormalCone Z y
    (orthogonal_mem_frechetNormalCone_of_isEmbeddedSubmanifold hr hZ hy hξ)

/-- In a real Hilbert space `E`, if `g : E → ℝ` is differentiable at `y ∈ Z` on a `C^r` (`1 ≤ r`)
embedded submanifold `Z ⊆ E` and `gradᵥ : E` agrees with `fderiv ℝ g y` on
`Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y`, then `InnerProductSpace.toDual ℝ E gradᵥ`
lies in `frechetSubdiff (fun z ↦ charIndicator Z z + (g z : EReal)) y`. -/
theorem projGradient_mem_frechetSubdiff_charIndicator_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {Z : Set E}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z)
    {g : E → ℝ} {y : E} (hy : y ∈ Z) (hg : DifferentiableAt ℝ g y) {gradᵥ : E}
    (hproj : ∀ v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y,
      ⟪gradᵥ, v⟫ = fderiv ℝ g y v) :
    InnerProductSpace.toDual ℝ E gradᵥ ∈
      frechetSubdiff (fun z ↦ charIndicator Z z + (g z : EReal)) y := by
  have horth : ∀ v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y,
      (InnerProductSpace.toDual ℝ E gradᵥ - fderiv ℝ g y) v = 0 := fun v hv ↦ by
    let v' : E := v
    change (InnerProductSpace.toDual ℝ E gradᵥ - fderiv ℝ g y) v' = 0
    rw [sub_apply, InnerProductSpace.toDual_apply_apply]
    exact sub_eq_zero.2 (hproj v hv)
  exact (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hg.hasFDerivAt).2
    (mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone.2
      (orthogonal_mem_frechetNormalCone_of_isEmbeddedSubmanifold hr hZ hy horth))

/-- Additive-commuted form of `projGradient_mem_frechetSubdiff_charIndicator_add` for
`(g z : EReal) + charIndicator Z z`. -/
theorem projGradient_mem_frechetSubdiff_add_charIndicator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {Z : Set E}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z)
    {g : E → ℝ} {y : E} (hy : y ∈ Z) (hg : DifferentiableAt ℝ g y) {gradᵥ : E}
    (hproj : ∀ v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y,
      ⟪gradᵥ, v⟫ = fderiv ℝ g y v) :
    InnerProductSpace.toDual ℝ E gradᵥ ∈
      frechetSubdiff (fun z ↦ (g z : EReal) + charIndicator Z z) y := by
  have hfun : (fun z ↦ (g z : EReal) + charIndicator Z z) =
      fun z ↦ charIndicator Z z + (g z : EReal) := funext fun z ↦ add_comm _ _
  rw [hfun]
  exact projGradient_mem_frechetSubdiff_charIndicator_add hr hZ hy hg hproj

/-- Limiting-subdifferential form of `projGradient_mem_frechetSubdiff_charIndicator_add` for
`charIndicator Z z + (g z : EReal)`. -/
theorem projGradient_mem_limitingSubdiff_charIndicator_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {Z : Set E}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z)
    {g : E → ℝ} {y : E} (hy : y ∈ Z) (hg : DifferentiableAt ℝ g y) {gradᵥ : E}
    (hproj : ∀ v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y,
      ⟪gradᵥ, v⟫ = fderiv ℝ g y v) :
    InnerProductSpace.toDual ℝ E gradᵥ ∈
      limitingSubdiff (fun z ↦ charIndicator Z z + (g z : EReal)) y :=
  frechetSubdiff_subset_limitingSubdiff _ y
    (projGradient_mem_frechetSubdiff_charIndicator_add hr hZ hy hg hproj)

/-- In a real Hilbert space `E`, if `g : E → ℝ` is differentiable at `y ∈ Z` on a `C^r` (`1 ≤ r`)
embedded submanifold `Z ⊆ E` and `gradᵥ : E` agrees with `fderiv ℝ g y` on
`Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y`, then `InnerProductSpace.toDual ℝ E gradᵥ`
belongs to `limitingSubdiff (fun z ↦ (g z : EReal) + charIndicator Z z) y`. -/
theorem projGradient_mem_limitingSubdiff_add_charIndicator
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {r : ℕ∞ω} (hr : 1 ≤ r) {d : ℕ} {Z : Set E}
    (hZ : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) r d Z)
    {g : E → ℝ} {y : E} (hy : y ∈ Z) (hg : DifferentiableAt ℝ g y) {gradᵥ : E}
    (hproj : ∀ v ∈ Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z y,
      ⟪gradᵥ, v⟫ = fderiv ℝ g y v) :
    InnerProductSpace.toDual ℝ E gradᵥ ∈
      limitingSubdiff (fun z ↦ (g z : EReal) + charIndicator Z z) y :=
  frechetSubdiff_subset_limitingSubdiff _ y
    (projGradient_mem_frechetSubdiff_add_charIndicator hr hZ hy hg hproj)

end SubmanifoldNormals

/-! ### Compact Uniformized KL Along Monotone Sequences -/

section CompactUniformKL

/-- Any `IsSubdiffKLFun φ` satisfies `HasLocalSubdiffKLAt φ x₀` wherever `φ x₀` is finite. -/
theorem hasLocalSubdiffKLAt_of_isSubdiffKLFun
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {x₀ : E}
    (hkl : IsSubdiffKLFun φ) (hbot : φ x₀ ≠ ⊥) (htop : φ x₀ ≠ ⊤) :
    HasLocalSubdiffKLAt φ x₀ := by
  by_cases h0 : (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x₀
  · exact (isSubdiffKLFun_iff.1 hkl) x₀ ⟨0, h0⟩
  · exact hasLocalSubdiffKLAt_of_zero_notMem_limitingSubdiff hbot htop h0

/-- **Compact uniformized KL lemma along monotone sequences**: for a monotonically nonincreasing
sequence `x : ℕ → H` inside a compact set `K` where `φ` is finite (via `HasLocalSubdiffKLAt`)
and continuous in `.toReal`, the `ω`-limit set `Ω = {z | MapClusterPt z atTop x}` is compact,
nonempty, contained in `K`, and constant-valued at `c_star = lim (φ (x k)).toReal`, yielding a
uniformized `SatisfiesSubdiffKLOn` neighborhood of `Ω` that `x k` eventually enters with
`(φ (x k)).toReal < c_star + η`. -/
theorem exists_uniform_subdiffKL_of_isCompact_critical
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {K : Set H} (hK : IsCompact K) {x : ℕ → H} (hxK : ∀ k, x k ∈ K)
    {φ : H → EReal} (hcont : ContinuousOn (fun y ↦ (φ y).toReal) K)
    (hanti : ∀ k, (φ (x (k + 1))).toReal ≤ (φ (x k)).toReal)
    (hkl : ∀ y ∈ K, HasLocalSubdiffKLAt φ y) :
    let Ω : Set H := {z | MapClusterPt z atTop x}
    IsCompact Ω ∧ Ω.Nonempty ∧ Ω ⊆ K ∧
      ∃ c_star : ℝ, ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ ψ : ℝ → ℝ,
        (∀ z ∈ Ω, φ z = (c_star : EReal)) ∧
        SatisfiesSubdiffKLOn φ {y : H | Metric.infDist y Ω < ε} c_star η ψ ∧
        Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 c_star) ∧
        (∀ k, c_star ≤ (φ (x k)).toReal) ∧
        ∀ᶠ k in atTop, Metric.infDist (x k) Ω < ε ∧ (φ (x k)).toReal < c_star + η := by
  intro Ω
  have hΩ_sub : Ω ⊆ K := fun z hz ↦
    hK.isClosed.mem_of_mapClusterPt hz (Eventually.of_forall hxK)
  have hΩ_closed : IsClosed Ω := by
    have hEq : Ω = ⋂ i : ℕ, closure (x '' Set.Ici i) := by
      ext z
      simp only [Ω, Set.mem_ofPred_eq, mem_iInter, mapClusterPt_atTop_iff_forall_mem_closure]
    rw [hEq]
    exact isClosed_iInter fun _ ↦ isClosed_closure
  have hΩ_comp : IsCompact Ω := hK.of_isClosed_subset hΩ_closed hΩ_sub
  have hΩ_ne : Ω.Nonempty := by
    have htend : Tendsto x atTop (𝓟 K) :=
      Filter.tendsto_principal.2 (Eventually.of_forall hxK)
    obtain ⟨z, _, hz⟩ := hK.exists_mapClusterPt htend
    exact ⟨z, hz⟩
  have hbdd : BddBelow (Set.range (fun k ↦ (φ (x k)).toReal)) := by
    obtain ⟨m, hm⟩ := (hK.image_of_continuousOn hcont).bddBelow
    exact ⟨m, by rintro _ ⟨k, rfl⟩; exact hm ⟨x k, hxK k, rfl⟩⟩
  let c_star : ℝ := ⨅ k, (φ (x k)).toReal
  have hφ_lim : Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 c_star) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le hanti) hbdd
  have hconst : ∀ z ∈ Ω, φ z = (c_star : EReal) := by
    intro z hz
    have hzK : z ∈ K := hΩ_sub hz
    obtain ⟨U, hU_le, hUx⟩ := mapClusterPt_iff_ultrafilter.1 hz
    have hUφ₁ : Tendsto (fun k ↦ (φ (x k)).toReal) U (𝓝 (φ z).toReal) :=
      (hcont z hzK).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hUx, Eventually.of_forall hxK⟩)
    have hval_eq : (φ z).toReal = c_star := tendsto_nhds_unique hUφ₁ (hφ_lim.mono_left hU_le)
    obtain ⟨hbotz, htopz, -⟩ := hasLocalSubdiffKLAt_iff.1 (hkl z hzK)
    rw [← EReal.coe_toReal htopz hbotz, hval_eq]
  obtain ⟨ε, hε, η, ψ, hsat⟩ :=
    exists_uniform_subdiffKL_of_isCompact hΩ_comp hΩ_ne hconst fun z hz ↦ hkl z (hΩ_sub hz)
  have hη : 0 < η := (satisfiesSubdiffKLOn_iff.1 hsat).1.eta_pos
  have hev_dist : ∀ᶠ k in atTop, Metric.infDist (x k) Ω < ε := by
    have hnhds : Tendsto x atTop (𝓝ˢ Ω) :=
      hK.tendsto_nhdsSet_of_mapClusterPt (Eventually.of_forall hxK) fun _ _ hz ↦ hz
    let W : Set H := {y : H | Metric.infDist y Ω < ε}
    have hW_open : IsOpen W := isOpen_lt (Metric.continuous_infDist_pt Ω) continuous_const
    have hΩ_sub_W : Ω ⊆ W := fun z hz ↦ by
      simpa only [W, Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hz] using hε
    exact hnhds (hW_open.mem_nhdsSet.2 hΩ_sub_W)
  exact ⟨hΩ_comp, hΩ_ne, hΩ_sub, c_star, ε, hε, η, hη, ψ, hconst, hsat, hφ_lim,
    fun k ↦ ciInf_le hbdd k,
    hev_dist.and (hφ_lim (Iio_mem_nhds (lt_add_of_pos_right c_star hη)))⟩

end CompactUniformKL

end VariationalAnalysis

namespace Optimization

/-! ### Global Discrete KL Convergence and Power-Exponent Rate Trichotomy -/

section DiscreteCompactKL

/-- **Global finite-length KL convergence on compact domains**: in a Banach space `H`, if `x`
remains in a compact set `K` where `φ` is finite (via `HasLocalSubdiffKLAt`) and continuous in
`.toReal`, and satisfies `a * ‖x (k + 1) - x k‖ ^ 2 ≤ (φ (x k)).toReal - (φ (x (k + 1))).toReal`
and `‖ξ k‖ ≤ b * ‖x (k + 1) - x k‖` with `ξ k ∈ limitingSubdiff φ (x k)`, then `x` has finite
length and converges to a critical point `xBar ∈ K` satisfying `(0 : H →L[ℝ] ℝ) ∈ limitingSubdiff
φ xBar`. -/
theorem discrete_compact_kl_convergence
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hK : IsCompact K) {x : ℕ → H} (hxK : ∀ k, x k ∈ K)
    {φ : H → EReal} (hcont : ContinuousOn (fun y ↦ (φ y).toReal) K)
    (hkl : ∀ y ∈ K, VariationalAnalysis.HasLocalSubdiffKLAt φ y)
    {ξ : ℕ → H →L[ℝ] ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdec : ∀ k, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (φ (x k)).toReal - (φ (x (k + 1))).toReal)
    (hξ : ∀ k, ξ k ∈ VariationalAnalysis.limitingSubdiff φ (x k))
    (hgrad : ∀ k, ‖ξ k‖ ≤ b * ‖x (k + 1) - x k‖) :
    ∃ xBar ∈ K,
      Tendsto x atTop (𝓝 xBar) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      (0 : H →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xBar := by
  have hanti : ∀ k, (φ (x (k + 1))).toReal ≤ (φ (x k)).toReal := fun k ↦ by
    have hsq : 0 ≤ a * ‖x (k + 1) - x k‖ ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    linarith [hdec k]
  obtain ⟨_, _, _, c_star, ε, _, η, hη, ψ, _, hsat, _, hge, hev⟩ :=
    VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact_critical hK hxK hcont hanti hkl
  obtain ⟨hdes, hkl_ineq⟩ := VariationalAnalysis.satisfiesSubdiffKLOn_iff.1 hsat
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  let E : ℕ → ℝ := fun k ↦ (φ (x k)).toReal - c_star
  let Δ : ℕ → ℝ := fun k ↦ ψ (E k)
  have hE_nn : ∀ k, 0 ≤ E k := fun k ↦ sub_nonneg.2 (hge k)
  have hE_anti : ∀ k, E (k + 1) ≤ E k := fun k ↦ by dsimp [E]; linarith [hanti k]
  have hE_lt : ∀ k ≥ N, E k < η := fun k hk ↦ by dsimp [E]; linarith [(hN k hk).2]
  have hΔ_nn : ∀ k ≥ N, 0 ≤ Δ k := fun k hk ↦ hdes.nonneg ⟨hE_nn k, hE_lt k hk⟩
  have hstep : ∀ k ≥ N, ‖x (k + 1) - x k‖ ≤ (b / a) * (Δ k - Δ (k + 1)) := by
    intro k hk
    rcases eq_or_lt_of_le (norm_nonneg (x (k + 1) - x k)) with hnorm0 | hnorm_pos
    · rw [← hnorm0]
      have hΔ_anti : Δ (k + 1) ≤ Δ k := by
        rcases eq_or_lt_of_le (hE_nn (k + 1)) with h1_0 | h1_pos
        · dsimp [Δ]; rw [← h1_0, hdes.map_zero]; exact hΔ_nn k hk
        · rcases eq_or_lt_of_le (hE_anti k) with heq | hlt
          · dsimp [Δ]; rw [heq]
          · exact (hdes.strictMonoOn ⟨hE_nn (k + 1), (hE_anti k).trans_lt (hE_lt k hk)⟩
              ⟨hE_nn k, hE_lt k hk⟩ hlt).le
      exact mul_nonneg (div_pos hb ha).le (sub_nonneg.2 hΔ_anti)
    · have hEk_pos : 0 < E k := by
        by_contra hle
        push Not at hle
        have h0 : E k = 0 := le_antisymm hle (hE_nn k)
        have h1 : E (k + 1) = 0 := le_antisymm ((hE_anti k).trans_eq h0) (hE_nn (k + 1))
        have hdiff0 : (φ (x k)).toReal - (φ (x (k + 1))).toReal = 0 := by
          dsimp [E] at h0 h1; linarith
        have hsq0 : ‖x (k + 1) - x k‖ ^ 2 = 0 := by
          nlinarith [hdec k, sq_nonneg ‖x (k + 1) - x k‖]
        rw [sq_eq_zero_iff.1 hsq0] at hnorm_pos
        exact lt_irrefl 0 hnorm_pos
      have hEk_mem : E k ∈ Set.Ioo 0 η := ⟨hEk_pos, hE_lt k hk⟩
      have hconc : deriv ψ (E k) * (E k - E (k + 1)) ≤ Δ k - Δ (k + 1) :=
        hdes.mul_sub_le_sub (hE_nn (k + 1)) (hE_anti k) hEk_mem.2 hEk_pos
      have hkl_k_fin := VariationalAnalysis.hasLocalSubdiffKLAt_iff.1 (hkl (x k) (hxK k))
      have hkl_k := hkl_ineq (x k) (hN k hk).1 hkl_k_fin.1 hkl_k_fin.2.1
        ⟨by dsimp [E] at hEk_pos; linarith, by dsimp [E] at hEk_mem; linarith [hEk_mem.2]⟩
        (ξ k) (hξ k)
      rw [show (φ (x k)).toReal - c_star = E k from rfl] at hkl_k
      have h1 : 1 ≤ deriv ψ (E k) * (b * ‖x (k + 1) - x k‖) :=
        hkl_k.trans (mul_le_mul_of_nonneg_left (hgrad k) (hdes.deriv_pos hEk_mem).le)
      have hdec_k : a * ‖x (k + 1) - x k‖ ^ 2 ≤ E k - E (k + 1) := by dsimp [E]; linarith [hdec k]
      have h2 : a * ‖x (k + 1) - x k‖ ^ 2 ≤
          deriv ψ (E k) * (b * ‖x (k + 1) - x k‖) * (E k - E (k + 1)) :=
        hdec_k.trans (le_mul_of_one_le_left (sub_nonneg.2 (hE_anti k)) h1)
      have h3 : a * ‖x (k + 1) - x k‖ ^ 2 ≤ b * ‖x (k + 1) - x k‖ * (Δ k - Δ (k + 1)) :=
        calc a * ‖x (k + 1) - x k‖ ^ 2
            ≤ b * ‖x (k + 1) - x k‖ * (deriv ψ (E k) * (E k - E (k + 1))) := by linarith
          _ ≤ b * ‖x (k + 1) - x k‖ * (Δ k - Δ (k + 1)) :=
              mul_le_mul_of_nonneg_left hconc (mul_nonneg hb.le hnorm_pos.le)
      have h4 : a * ‖x (k + 1) - x k‖ ≤ b * (Δ k - Δ (k + 1)) := by
        have hmul : ‖x (k + 1) - x k‖ * (a * ‖x (k + 1) - x k‖) ≤
            ‖x (k + 1) - x k‖ * (b * (Δ k - Δ (k + 1))) := by linarith
        exact le_of_mul_le_mul_left hmul hnorm_pos
      rwa [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm _ a]
  have hsum_shift : Summable (fun m : ℕ ↦ ‖x (N + m + 1) - x (N + m)‖) := by
    refine summable_of_sum_range_le (c := (b / a) * Δ N) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ∑ m ∈ Finset.range n, ‖x (N + m + 1) - x (N + m)‖
        ≤ ∑ m ∈ Finset.range n, (b / a) * (Δ (N + m) - Δ (N + (m + 1))) :=
          Finset.sum_le_sum fun m _ ↦ by
            simpa only [Nat.add_assoc] using hstep (N + m) (Nat.le_add_right N m)
      _ = (b / a) * (Δ N - Δ (N + n)) := by
          rw [← Finset.mul_sum]; congr 1
          simpa only [add_zero] using Finset.sum_range_sub' (fun m ↦ Δ (N + m)) n
      _ ≤ (b / a) * Δ N := mul_le_mul_of_nonneg_left
          (by linarith [hΔ_nn (N + n) (Nat.le_add_right N n)]) (div_pos hb ha).le
  have hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖) :=
    (summable_nat_add_iff N).1 (by simpa only [add_comm N, Nat.add_assoc] using hsum_shift)
  have hdist : Summable (fun k ↦ dist (x k) (x (k + 1))) := by
    simpa only [dist_eq_norm, norm_sub_rev] using hsum
  obtain ⟨xBar, hx_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hdist)
  have hxBar_K : xBar ∈ K := hK.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall hxK)
  have hξ_norm : Tendsto (fun k ↦ ‖ξ k‖) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ norm_nonneg (ξ k)) hgrad
      (by simpa only [mul_zero] using hsum.tendsto_atTop_zero.const_mul b)
  have hval_lim : Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 (φ xBar).toReal) :=
    (hcont xBar hxBar_K).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx_lim, Eventually.of_forall hxK⟩)
  have hkl_bar := VariationalAnalysis.hasLocalSubdiffKLAt_iff.1 (hkl xBar hxBar_K)
  exact ⟨xBar, hxBar_K, hx_lim, hsum, VariationalAnalysis.mem_limitingSubdiff_of_tendsto
    hkl_bar.1 hkl_bar.2.1 hξ hx_lim hval_lim (tendsto_zero_iff_norm_tendsto_zero.2 hξ_norm)⟩

/-- **Concave-exponent discrete KL convergence rate trichotomy**: translates
`VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η (fun t ↦ M * t ^ θ_SU)` (`θ_SU ∈ (0, 1]`)
into `Optimization.subdiffKL_lojasiewicz_rate_trichotomy` at `θ_KL = 1 - θ_SU ∈ [0, 1)`:
finite termination for `θ_SU = 1`, R-linear convergence for `θ_SU ∈ [1 / 2, 1)`, and polynomial
rate `O(k ^ (-(θ_SU / (1 - 2 * θ_SU))))` for `θ_SU ∈ (0, 1 / 2)`. -/
theorem discrete_kl_polynomial_rate_of_exponent
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : H → EReal} {U : Set H} {x : ℕ → H} {ξ : ℕ → H →L[ℝ] ℝ} {xBar : H}
    {c_star η M θ_SU a b : ℝ} {N : ℕ}
    (hM : 0 < M) (hθ : θ_SU ∈ Set.Ioc (0 : ℝ) 1) (ha : 0 < a) (hb : 0 < b)
    (hkl : VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η (fun t ↦ M * t ^ θ_SU))
    (hx : Tendsto x atTop (𝓝 xBar))
    (hφ_lim : Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 c_star))
    (hxU : ∀ k ≥ N, x k ∈ U)
    (hbot : ∀ k ≥ N, φ (x k) ≠ ⊥)
    (htop : ∀ k ≥ N, φ (x k) ≠ ⊤)
    (hge : ∀ k ≥ N, c_star ≤ (φ (x k)).toReal)
    (hdec : ∀ k ≥ N, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (φ (x k)).toReal - (φ (x (k + 1))).toReal)
    (hξ : ∀ k ≥ N, ξ k ∈ VariationalAnalysis.limitingSubdiff φ (x k))
    (hgrad : ∀ k ≥ N, ‖ξ k‖ ≤ b * ‖x (k + 1) - x k‖) :
    (θ_SU = 1 → ∃ k₀ : ℕ, ∀ k ≥ k₀, x k = xBar) ∧
    (θ_SU ∈ Set.Ico (1 / 2 : ℝ) 1 → ConvergesRLinearlyTo x xBar) ∧
    (θ_SU ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - xBar‖ ≤ μ * (k : ℝ) ^ (-(θ_SU / (1 - 2 * θ_SU)))) := by
  have hθ_KL : 1 - θ_SU ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.2 hθ.2, by linarith [hθ.1]⟩
  have hkl' : VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η
      (fun t ↦ M * t ^ (1 - (1 - θ_SU))) := by
    simpa only [sub_sub_cancel] using hkl
  have hres := subdiffKL_lojasiewicz_rate_trichotomy hM hθ_KL ha hb hkl'
    hx hφ_lim hxU hbot htop hge hdec hξ hgrad
  refine ⟨fun h1 ↦ hres.1 (by linarith), fun hIco ↦ hres.2.1 ⟨by linarith [hIco.2],
    by linarith [hIco.1]⟩, fun hIoo ↦ ?_⟩
  have hexp : (1 - (1 - θ_SU)) / (2 * (1 - θ_SU) - 1) = θ_SU / (1 - 2 * θ_SU) := by ring
  simpa only [hexp] using hres.2.2 ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩

/-- Local Łojasiewicz exponent corollary under `VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar
(1 - θ_SU)`: R-linear convergence when `θ_SU ∈ [1 / 2, 1)` and polynomial decay
`O(k ^ (-(θ_SU / (1 - 2 * θ_SU))))` when `θ_SU ∈ (0, 1 / 2)`. -/
theorem hasSubdiffLojasiewiczAt_polynomial_rate_of_exponent
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {φ : H → EReal} {x : ℕ → H} {ξ : ℕ → H →L[ℝ] ℝ} {xBar : H}
    {θ_SU a b : ℝ} {N : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hloj : VariationalAnalysis.HasSubdiffLojasiewiczAt φ xBar (1 - θ_SU))
    (hx : Tendsto x atTop (𝓝 xBar))
    (hφ_lim : Tendsto (fun k ↦ (φ (x k)).toReal) atTop (𝓝 (φ xBar).toReal))
    (hbot : ∀ k ≥ N, φ (x k) ≠ ⊥)
    (htop : ∀ k ≥ N, φ (x k) ≠ ⊤)
    (hge : ∀ k ≥ N, (φ xBar).toReal ≤ (φ (x k)).toReal)
    (hdec : ∀ k ≥ N, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (φ (x k)).toReal - (φ (x (k + 1))).toReal)
    (hξ : ∀ k ≥ N, ξ k ∈ VariationalAnalysis.limitingSubdiff φ (x k))
    (hgrad : ∀ k ≥ N, ‖ξ k‖ ≤ b * ‖x (k + 1) - x k‖) :
    (θ_SU ∈ Set.Ico (1 / 2 : ℝ) 1 → ConvergesRLinearlyTo x xBar) ∧
    (θ_SU ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      ∃ μ > (0 : ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀,
        ‖x k - xBar‖ ≤ μ * (k : ℝ) ^ (-(θ_SU / (1 - 2 * θ_SU)))) := by
  have hres :=
    hasSubdiffLojasiewiczAt_rate_dichotomy ha hb hloj hx hφ_lim hbot htop hge hdec hξ hgrad
  refine ⟨fun hIco ↦ hres.1 ⟨by linarith [hIco.2], by linarith [hIco.1]⟩, fun hIoo ↦ ?_⟩
  have hexp : (1 - (1 - θ_SU)) / (2 * (1 - θ_SU) - 1) = θ_SU / (1 - 2 * θ_SU) := by ring
  simpa only [hexp] using hres.2 ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩

end DiscreteCompactKL

/-! ### Concrete Unit-Circle Witness -/

section Witness

/-- Concrete non-degenerate witness on the unit circle `Metric.sphere 0 1` in
`EuclideanSpace ℝ (Fin 2)` demonstrating joint satisfiability of
`Optimization.discrete_compact_kl_convergence` alongside embedded-submanifold normal cones and
projected-gradient subgradients (`x k` strictly progresses along the circle toward `(1, 0)`). -/
theorem discrete_compact_kl_convergence_witness :
    ∃ (Z : Set (EuclideanSpace ℝ (Fin 2))) (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → EReal)
      (ξ : ℕ → (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ)
      (xBar : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      Z = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ⊤ 1 Z ∧
      IsCompact Z ∧
      (∀ k, x k ∈ Z ∧ x (k + 1) ≠ x k) ∧
      0 < a ∧ 0 < b ∧
      ContinuousOn (fun y ↦ (φ y).toReal) Z ∧
      (∀ y ∈ Z, VariationalAnalysis.HasLocalSubdiffKLAt φ y) ∧
      (∀ k, a * ‖x (k + 1) - x k‖ ^ 2 ≤ (φ (x k)).toReal - (φ (x (k + 1))).toReal) ∧
      (∀ k, ξ k ∈ VariationalAnalysis.limitingSubdiff φ (x k)) ∧
      (∀ k, ‖ξ k‖ ≤ b * ‖x (k + 1) - x k‖) ∧
      xBar ∈ Z ∧
      Tendsto x atTop (𝓝 xBar) ∧
      Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      (0 : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ xBar := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Z : Set E := Metric.sphere (0 : E) 1
  let fNorm : E → ℝ := fun p ↦ ‖p‖ ^ 2
  have hfNorm_cd : ContDiff ℝ ⊤ fNorm := (contDiff_id.norm_sq ℝ)
  have hZ_pre : fNorm ⁻¹' {1} = Z := by
    ext p
    simp only [fNorm, Z, Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_sphere,
      dist_zero_right]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg p], fun h ↦ by rw [h, one_pow]⟩
  have hmf_norm : ∀ p : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) fNorm p = (2 : ℝ) • innerSL ℝ p := fun p ↦ by
    have h := (hasStrictFDerivAt_norm_sq p).hasFDerivAt.hasMFDerivAt.mfderiv
    rw [two_smul ℝ]
    simpa only [mfderiv_eq_fderiv, two_smul] using h
  have hreg : TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) fNorm (1 : ℝ) :=
    TauCeti.isRegularValue_iff.2 fun p hp ↦
      TauCeti.isRegularPoint_iff.2 fun w ↦
        let w' : ℝ := w
        ⟨(w' / 2) • p, by
          have hp' : ‖p‖ ^ 2 = 1 := hp
          have hval : ((2 : ℝ) • innerSL ℝ p) ((w' / 2) • p) = w' := by
            rw [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_right,
              real_inner_self_eq_norm_sq, hp']
            ring
          change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) fNorm p) ((w' / 2) • p) = w'
          rw [hmf_norm p]
          exact hval⟩
  have hdimE : Module.finrank ℝ E = 2 := finrank_euclideanSpace_fin
  have hZ_emb : Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, E) ⊤ 1 Z := by
    have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue
      (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ)) (r := (⊤ : ℕ∞ω)) (by simp)
      hfNorm_cd.contMDiff BoundarylessManifold.isInteriorPoint hreg
      (by rw [Module.finrank_self, hdimE]; decide)
    rw [hZ_pre, Module.finrank_self, hdimE] at hsub
    exact hsub
  have hZ_comp : IsCompact Z := isCompact_sphere (0 : E) 1
  let g : E → ℝ := fun p ↦ 1 - p 0
  let φ : E → EReal := fun p ↦ (g p : EReal) + VariationalAnalysis.charIndicator Z p
  let e : (Fin 2 → ℝ) ≃L[ℝ] E := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hφ_sa : VariationalAnalysis.IsSemialgebraicEReal (φ ∘ e) := by
    let Pg : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.X 0
    let Pz : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
    have hg_sa : VariationalAnalysis.IsSemialgebraicEReal
        (fun u : Fin 2 → ℝ ↦ (g (e u) : EReal)) := by
      have hfun : (fun u : Fin 2 → ℝ ↦ (g (e u) : EReal)) =
          fun u ↦ ((MvPolynomial.eval u Pg : ℝ) : EReal) := by
        ext u
        refine congrArg (fun r : ℝ ↦ (r : EReal)) ?_
        dsimp only [g]
        simp only [Pg, map_sub, map_one, MvPolynomial.eval_X]
        rfl
      rw [hfun]
      exact VariationalAnalysis.isSemialgebraicEReal_mvPolynomial Pg
    have hz_sa : TauCeti.IsSemialgebraic (e ⁻¹' Z) := by
      convert TauCeti.isSemialgebraic_eval_eq_zero Pz using 1
      ext u
      have hsq : ‖e u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        rfl
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Pz, map_sub, map_add, map_pow,
        MvPolynomial.eval_X, map_one, sub_eq_zero, Z, Metric.mem_sphere, dist_zero_right]
      exact ⟨fun h ↦ by rw [← hsq, h, one_pow], fun h ↦ by nlinarith [norm_nonneg (e u)]⟩
    have hcomp_eq : φ ∘ e =
        fun u ↦ (g (e u) : EReal) + VariationalAnalysis.charIndicator (e ⁻¹' Z) u := by
      ext u
      by_cases hu : e u ∈ Z
      · have hu' : u ∈ e ⁻¹' Z := hu
        simp [φ, VariationalAnalysis.charIndicator_of_mem hu,
          VariationalAnalysis.charIndicator_of_mem hu']
      · have hu' : u ∉ e ⁻¹' Z := hu
        simp [φ, VariationalAnalysis.charIndicator_of_notMem hu,
          VariationalAnalysis.charIndicator_of_notMem hu']
    rw [hcomp_eq]
    exact VariationalAnalysis.isSemialgebraicEReal_add hg_sa
      (VariationalAnalysis.isSemialgebraicEReal_charIndicator hz_sa)
  have hkl_fun : VariationalAnalysis.IsSubdiffKLFun φ :=
    VariationalAnalysis.isSubdiffKLFun_of_isSemialgebraicEReal_comp e hφ_sa
  have hg_cont : ContinuousOn g Z :=
    ((continuous_const (y := (1 : ℝ))).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).continuousOn
  have hcont : ContinuousOn (fun y ↦ (φ y).toReal) Z :=
    hg_cont.congr fun y hy ↦ by simp [φ, VariationalAnalysis.charIndicator_of_mem hy]
  have hkl_Z : ∀ y ∈ Z, VariationalAnalysis.HasLocalSubdiffKLAt φ y := fun y hy ↦ by
    have hφy : φ y = (g y : EReal) := by simp [φ, VariationalAnalysis.charIndicator_of_mem hy]
    exact VariationalAnalysis.hasLocalSubdiffKLAt_of_isSubdiffKLFun hkl_fun
      (by rw [hφy]; exact EReal.coe_ne_bot _) (by rw [hφy]; exact EReal.coe_ne_top _)
  let s : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hs_pos : ∀ k, 0 < s k := fun k ↦ by dsimp [s]; positivity
  have hs_le : ∀ k, s k ≤ 1 / 2 := fun k ↦ by
    dsimp [s]; rw [pow_succ']
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  let c : ℕ → ℝ := fun k ↦ Real.sqrt (1 - s k ^ 2)
  have hs_sq_lt : ∀ k, s k ^ 2 < 1 := fun k ↦ by nlinarith [hs_pos k, hs_le k]
  have hc_pos : ∀ k, 1 / 2 ≤ c k := fun k ↦ by
    dsimp [c]
    calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (1 - s k ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hs_pos k, hs_le k])
  let x : ℕ → E := fun k ↦ e ![c k, s k]
  have hx0 : ∀ k, x k 0 = c k := fun k ↦ rfl
  have hx1 : ∀ k, x k 1 = s k := fun k ↦ rfl
  have hxZ : ∀ k, x k ∈ Z := fun k ↦ by
    have hx_norm_sq : ‖x k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, hx0 k, hx1 k]
      dsimp [c]
      rw [Real.sq_sqrt (by linarith [hs_sq_lt k])]
      ring
    simp only [Z, Metric.mem_sphere, dist_zero_right]
    nlinarith [hx_norm_sq, norm_nonneg (x k)]
  have hx_ne : ∀ k, x (k + 1) ≠ x k := fun k h ↦ by
    have h1 : x (k + 1) 1 = x k 1 := congrArg (fun v : E ↦ v 1) h
    rw [hx1, hx1] at h1
    dsimp [s] at h1; rw [pow_succ'] at h1; linarith [hs_pos k]
  have hdec : ∀ k, (1 / 2 : ℝ) * ‖x (k + 1) - x k‖ ^ 2 ≤
      (φ (x k)).toReal - (φ (x (k + 1))).toReal := fun k ↦ by
    have hφx : ∀ m, (φ (x m)).toReal = 1 - c m := fun m ↦ by
      have h1 : φ (x m) = ((g (x m) : ℝ) : EReal) := by
        simp [φ, VariationalAnalysis.charIndicator_of_mem (hxZ m)]
      rw [h1, EReal.toReal_coe]
      exact congrArg (1 - ·) (hx0 m)
    rw [hφx k, hφx (k + 1)]
    have hs1 : s (k + 1) = (1 / 2 : ℝ) * s k := by dsimp [s]; exact pow_succ' (1 / 2 : ℝ) (k + 1)
    have hcsum_ge : 1 ≤ c (k + 1) + c k := by linarith [hc_pos (k + 1), hc_pos k]
    have hcsum_le : c (k + 1) + c k ≤ 2 := by
      have h1 : c k ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg (s k)])
      have h2 : c (k + 1) ≤ 1 := Real.sqrt_le_one.2 (by linarith [sq_nonneg (s (k + 1))])
      linarith
    have hcdiff_eq : (c (k + 1) - c k) * (c (k + 1) + c k) = (3 / 4 : ℝ) * s k ^ 2 := by
      have hcsq : c (k + 1) ^ 2 - c k ^ 2 = s k ^ 2 - s (k + 1) ^ 2 := by
        dsimp [c]
        rw [Real.sq_sqrt (by linarith [hs_sq_lt (k + 1)]), Real.sq_sqrt (by linarith [hs_sq_lt k])]
        ring
      calc (c (k + 1) - c k) * (c (k + 1) + c k) = c (k + 1) ^ 2 - c k ^ 2 := by ring
        _ = s k ^ 2 - s (k + 1) ^ 2 := hcsq
        _ = (3 / 4 : ℝ) * s k ^ 2 := by rw [hs1]; ring
    have hcdiff_nn : 0 ≤ c (k + 1) - c k := by nlinarith [sq_nonneg (s k), hcsum_ge]
    have hcdiff_le_s : c (k + 1) - c k ≤ (1 / 2 : ℝ) * s k := by
      have hcdiff_le : c (k + 1) - c k ≤ (3 / 4 : ℝ) * s k ^ 2 := by nlinarith
      nlinarith [hs_pos k, hs_le k]
    have hnorm_sq : ‖x (k + 1) - x k‖ ^ 2 = (c (k + 1) - c k) ^ 2 + (s (k + 1) - s k) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply,
        hx0 (k + 1), hx0 k, hx1 (k + 1), hx1 k]
    have hnorm_bound : ‖x (k + 1) - x k‖ ^ 2 ≤ (1 / 2 : ℝ) * s k ^ 2 := by
      rw [hnorm_sq, hs1]; nlinarith [hcdiff_nn, hcdiff_le_s]
    have hdiff_lb : (3 / 8 : ℝ) * s k ^ 2 ≤ (1 - c k) - (1 - c (k + 1)) := by
      nlinarith [hcdiff_eq, hcsum_le, hcdiff_nn]
    nlinarith [sq_nonneg (s k)]
  let gradᵥ : ℕ → E := fun k ↦ -(EuclideanSpace.single 0 (1 : ℝ)) + (x k 0) • x k
  let ξ : ℕ → E →L[ℝ] ℝ := fun k ↦ InnerProductSpace.toDual ℝ E (gradᵥ k)
  have hg_diff : ∀ y : E, DifferentiableAt ℝ g y := fun y ↦
    ((hasFDerivAt_const (1 : ℝ) y).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt).differentiableAt
  have hξ_mem : ∀ k, ξ k ∈ VariationalAnalysis.limitingSubdiff φ (x k) := fun k ↦ by
    refine VariationalAnalysis.projGradient_mem_limitingSubdiff_add_charIndicator
      (r := (⊤ : ℕ∞ω)) (by simp) hZ_emb (hxZ k) (hg_diff (x k)) fun v hv ↦ ?_
    have htan : Manifold.submanifoldTangentSubspace 𝓘(ℝ, E) Z (x k) =
        LinearMap.ker (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) fNorm (x k)).toLinearMap := by
      rw [← hZ_pre]
      exact Manifold.submanifoldTangentSubspace_preimage_regularValue
        (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ)) (r := (⊤ : ℕ∞ω)) (by simp)
        hfNorm_cd.contMDiff BoundarylessManifold.isInteriorPoint hreg
        (by rw [hZ_pre]; exact hxZ k)
    rw [htan, LinearMap.mem_ker] at hv
    let v' : E := v
    have hv' : ((2 : ℝ) • innerSL ℝ (x k)) v' = 0 :=
      (congrArg (fun L : E →L[ℝ] ℝ ↦ L v') (hmf_norm (x k))).symm.trans hv
    rw [smul_apply, innerSL_apply_apply, smul_eq_mul] at hv'
    have hinner0 : ⟪x k, v'⟫ = 0 := by linarith
    have hg_fderiv : fderiv ℝ g (x k) v' = -v' 0 := by
      have hd : HasFDerivAt (fun p : E ↦ 1 - p 0)
          (0 - EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) (x k) :=
        (hasFDerivAt_const (1 : ℝ) (x k)).sub
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
      have hf : fderiv ℝ g (x k) = 0 - EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := hd.fderiv
      rw [hf, sub_apply]
      change 0 - v' 0 = -v' 0
      ring
    change ⟪gradᵥ k, v'⟫ = fderiv ℝ g (x k) v'
    rw [hg_fderiv]
    dsimp [gradᵥ]
    rw [inner_add_left, inner_neg_left, inner_smul_left, hinner0, mul_zero, add_zero,
      EuclideanSpace.inner_single_left, map_one, one_mul]
  have hgrad : ∀ k, ‖ξ k‖ ≤ (2 : ℝ) * ‖x (k + 1) - x k‖ := fun k ↦ by
    rw [LinearIsometryEquiv.norm_map]
    have hgrad_norm : ‖gradᵥ k‖ = s k := by
      have hsq : ‖gradᵥ k‖ ^ 2 = s k ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have hgrad_at : ∀ i : Fin 2,
            gradᵥ k i = -(EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) i + (x k 0) * (x k i) :=
          fun i ↦ by
            change (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + (x k 0) • x k) i = _
            rw [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        have hsing0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
        have hsing1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0 := by simp
        have h0 : gradᵥ k 0 = c k ^ 2 - 1 := by
          rw [hgrad_at 0, hsing0, hx0 k]; ring
        have h1 : gradᵥ k 1 = c k * s k := by
          rw [hgrad_at 1, hsing1, hx0 k, hx1 k]; ring
        rw [h0, h1]
        have hcs : c k ^ 2 + s k ^ 2 = 1 := by
          dsimp [c]; rw [Real.sq_sqrt (by linarith [hs_sq_lt k])]; ring
        nlinarith
      nlinarith [norm_nonneg (gradᵥ k), hs_pos k]
    have hstep_lb : (1 / 2 : ℝ) * s k ≤ ‖x (k + 1) - x k‖ := by
      have hcoord : ‖(x (k + 1) - x k) 1‖ ≤ ‖x (k + 1) - x k‖ :=
        PiLp.norm_apply_le (x (k + 1) - x k) 1
      rw [PiLp.sub_apply, hx1, hx1, Real.norm_eq_abs] at hcoord
      have hdiff1 : s (k + 1) - s k = -((1 / 2 : ℝ) * s k) := by
        dsimp [s]; rw [pow_succ']; ring
      rw [hdiff1, abs_neg, abs_of_nonneg (by linarith [hs_pos k])] at hcoord
      exact hcoord
    linarith
  obtain ⟨xBar, hxBarZ, hx_lim, hsum, h0_mem⟩ := discrete_compact_kl_convergence
    hZ_comp hxZ hcont hkl_Z (by norm_num) (by norm_num) hdec hξ_mem hgrad
  exact ⟨Z, x, φ, ξ, xBar, 1 / 2, 2, rfl, hZ_emb, hZ_comp, fun k ↦ ⟨hxZ k, hx_ne k⟩,
    by norm_num, by norm_num, hcont, hkl_Z, hdec, hξ_mem, hgrad, hxBarZ, hx_lim, hsum, h0_mem⟩

end Witness

end Optimization
