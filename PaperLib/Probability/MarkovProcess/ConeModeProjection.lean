/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereDirichletSpectrum
public import PaperLib.Probability.JumpDirichletHeatKernel.ConeRadialMode
public import PaperLib.Probability.JumpDirichletHeatKernel.StableKilledKernel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import PaperLib.Probability.JumpDirichletHeatKernel.ConeRadialLimit
import PaperLib.Probability.JumpDirichletHeatKernel.KilledBrownianCaloric
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Cone Spectral Mode Projection and Diagonal Bessel Expansion

For Brownian motion killed upon exiting a smooth open cone
`K = openConeOfSphere Ω ⊆ EuclideanSpace ℝ (Fin d)` (`d = n + 1`, `n ≥ 1`), this module establishes
the Bessel power-series Cauchy–Schwarz inequality, spherical `L²(Ω)` integrability, the Hankel–Weber
radial projection identity against each Dirichlet Laplace–Beltrami eigenfunction `m_j`, and the
diagonal Bessel–eigenfunction expansion of `stableKilledKernel d 2 K t x x`:

1. **Modified Bessel Cauchy–Schwarz inequality**: `Real.besselI_mul_le_sqrt`, proved from the
   nonnegative power-series expansion `Real.hasSum_besselI`.
2. **Spherical `L²(Ω)` regularity**: `ProbabilityTheory.memLp_stableKilledKernel_sphere` and
   `ProbabilityTheory.memLp_sphereDirichletEigenbasis`.
3. **Spherical mode projection**: `ProbabilityTheory.integral_stableKilledKernel_mul_eigenfunction`,
   identifying `∫ θ in Ω, stableKilledKernel d 2 K s x (ρ • θ) * m_j(θ) dσ` with
   `coneRadialHeatKernel d (√(λ_j + (d - 2)² / 4)) s ‖x‖ ρ * sphereZeroHomogeneousExt (m_j) x`
   via parabolic caloric uniqueness (`eqOn_killedBrownianSemigroupFn_of_caloric`).
4. **Diagonal Bessel–eigenfunction expansion**:
   `ProbabilityTheory.hasSum_coneRadialHeatKernel_diag`, derived by applying Chapman–Kolmogorov at
   time `t / 2`, Parseval's identity in `L²(Ω)`, Tonelli's theorem on `(0, ∞)`, and radial
   Chapman–Kolmogorov (`integral_coneRadialHeatKernel_mul`).

## Main declarations

* `Real.besselI_mul_le_sqrt`.
* `ProbabilityTheory.memLp_stableKilledKernel_sphere`,
  `ProbabilityTheory.memLp_sphereDirichletEigenbasis`.
* `ProbabilityTheory.integral_stableKilledKernel_mul_eigenfunction`.
* `ProbabilityTheory.hasSum_coneRadialHeatKernel_diag`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Laplacian Manifold Nat Topology

namespace Real

/-- Modified Bessel power-series Cauchy–Schwarz inequality: for `0 ≤ beta` and `0 < a, b`,
`I_beta(a * b) ≤ √(I_beta(a²) * I_beta(b²))`. -/
theorem besselI_mul_le_sqrt {beta a b : ℝ} (hbeta : 0 ≤ beta) (ha : 0 < a) (hb : 0 < b) :
    Real.besselI beta (a * b) ≤
      Real.sqrt (Real.besselI beta (a ^ 2) * Real.besselI beta (b ^ 2)) := by
  let c : ℕ → ℝ → ℝ := fun k z ↦
    (z / 2) ^ (2 * (k : ℝ) + beta) / ((k ! : ℝ) * Real.Gamma ((k : ℝ) + beta + 1))
  have hc_nn : ∀ {z : ℝ}, 0 < z → ∀ k : ℕ, 0 ≤ c k z := fun hz k ↦ by
    have hΓ : 0 < Real.Gamma ((k : ℝ) + beta + 1) := Real.Gamma_pos_of_pos (by positivity)
    dsimp only [c]
    positivity
  have hc_gm : ∀ k : ℕ, c k (a * b) = Real.sqrt (c k (a ^ 2)) * Real.sqrt (c k (b ^ 2)) := by
    intro k
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    have hab : 0 < a * b := mul_pos ha hb
    rw [← Real.sqrt_mul (hc_nn ha2 k)]
    refine ((Real.sqrt_eq_iff_eq_sq (mul_nonneg (hc_nn ha2 k) (hc_nn hb2 k))
      (hc_nn hab k)).mpr ?_).symm
    dsimp only [c]
    have hpow : ((a * b / 2) ^ (2 * (k : ℝ) + beta)) ^ 2 =
        (a ^ 2 / 2) ^ (2 * (k : ℝ) + beta) * (b ^ 2 / 2) ^ (2 * (k : ℝ) + beta) := by
      have hsq : (a * b / 2) ^ 2 = (a ^ 2 / 2) * (b ^ 2 / 2) := by ring
      rw [← Real.rpow_natCast ((a * b / 2) ^ (2 * (k : ℝ) + beta)) 2,
        ← Real.rpow_mul (by positivity), mul_comm (2 * (k : ℝ) + beta) ((2 : ℕ) : ℝ),
        Real.rpow_mul (by positivity), Real.rpow_natCast, hsq,
        Real.mul_rpow (by positivity) (by positivity)]
    rw [div_mul_div_comm, div_pow, hpow, mul_pow]
    congr 1
    ring
  have hsa := Real.hasSum_besselI beta (a ^ 2)
  have hsb := Real.hasSum_besselI beta (b ^ 2)
  have hsab := Real.hasSum_besselI beta (a * b)
  have hfin : ∀ s : Finset ℕ, ∑ k ∈ s, c k (a * b) ≤
      Real.sqrt (Real.besselI beta (a ^ 2) * Real.besselI beta (b ^ 2)) := by
    intro s
    have hsum_nn : 0 ≤ ∑ k ∈ s, c k (a * b) :=
      Finset.sum_nonneg fun k _ ↦ hc_nn (mul_pos ha hb) k
    have hcs : (∑ k ∈ s, c k (a * b)) ^ 2 ≤
        (∑ k ∈ s, c k (a ^ 2)) * (∑ k ∈ s, c k (b ^ 2)) := by
      have heq : (∑ k ∈ s, c k (a * b)) =
          ∑ k ∈ s, Real.sqrt (c k (a ^ 2)) * Real.sqrt (c k (b ^ 2)) :=
        Finset.sum_congr rfl fun k _ ↦ hc_gm k
      rw [heq]
      refine (Finset.sum_mul_sq_le_sq_mul_sq s _ _).trans_eq ?_
      congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hc_nn (sq_pos_of_pos ha) k)
      · refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (hc_nn (sq_pos_of_pos hb) k)
    have hle_a : ∑ k ∈ s, c k (a ^ 2) ≤ Real.besselI beta (a ^ 2) :=
      sum_le_hasSum s (fun k _ ↦ hc_nn (sq_pos_of_pos ha) k) hsa
    have hle_b : ∑ k ∈ s, c k (b ^ 2) ≤ Real.besselI beta (b ^ 2) :=
      sum_le_hasSum s (fun k _ ↦ hc_nn (sq_pos_of_pos hb) k) hsb
    have hprod_le : (∑ k ∈ s, c k (a * b)) ^ 2 ≤
        Real.besselI beta (a ^ 2) * Real.besselI beta (b ^ 2) :=
      hcs.trans (mul_le_mul hle_a hle_b
        (Finset.sum_nonneg fun k _ ↦ hc_nn (sq_pos_of_pos hb) k)
        (Real.besselI_pos (by linarith) (sq_pos_of_pos ha)).le)
    rw [← Real.sqrt_sq hsum_nn]
    exact Real.sqrt_le_sqrt hprod_le
  exact le_of_tendsto hsab.tendsto_sum_nat
    (Eventually.of_forall fun n ↦ hfin (Finset.range n))

end Real

namespace ProbabilityTheory

private lemma smul_notMem_openConeOfSphere {d : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    {ρ : ℝ} (hρ : 0 < ρ) {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1} (hθ : θ ∉ Ω) :
    ρ • (θ : EuclideanSpace ℝ (Fin d)) ∉ TauCeti.Manifold.openConeOfSphere Ω := by
  intro hmem
  obtain ⟨r', p', hr', hp', heq⟩ := TauCeti.Manifold.mem_openConeOfSphere_iff.mp hmem
  have hnorm : ρ = r' := by
    have h := congrArg norm heq
    simpa [norm_smul, Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hr'.le,
      norm_eq_of_mem_sphere] using h
  subst hnorm
  exact hθ (Subtype.ext (smul_right_injective _ hρ.ne' heq) ▸ hp')

private lemma continuous_of_continuousOn_closure_eq_zero {α : Type*} [TopologicalSpace α]
    {Ω : Set α} (hΩ : IsOpen Ω) {u : α → ℝ} (hu_cont : ContinuousOn u (closure Ω))
    (hu0 : ∀ p ∉ Ω, u p = 0) : Continuous u := by
  have hu_compl : ContinuousOn u Ωᶜ :=
    (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ hu0 p hp
  have hunion : closure Ω ∪ Ωᶜ = univ := by
    ext p
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    exact by_cases (fun hp : p ∈ Ω ↦ Or.inl (subset_closure hp)) Or.inr
  exact continuousOn_univ.mp
    (hunion ▸ hu_cont.union_of_isClosed hu_compl isClosed_closure hΩ.isClosed_compl)

private lemma exists_abs_sphere_bound {d : ℕ} (hd : 1 ≤ d)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hu_cont : Continuous u) :
    ∃ M ≥ 0, ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, |u p| ≤ M := by
  have : NeZero d := ⟨by omega⟩
  have hne : (univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).Nonempty :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, mem_univ _⟩
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMaxOn hne hu_cont.abs.continuousOn
  exact ⟨|u p₀|, abs_nonneg _, fun p ↦ hp₀ (mem_univ p)⟩

private lemma continuousAt_sphereZeroHomogeneousExt_of_ne (d : ℕ)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hu_cont : Continuous u)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ≠ 0) :
    ContinuousAt (TauCeti.Manifold.sphereZeroHomogeneousExt u) x₀ := by
  classical
  let q : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := TauCeti.Manifold.sphereUnitProj hx₀
  let proj : EuclideanSpace ℝ (Fin d) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun y ↦ if hy : y = 0 then q else TauCeti.Manifold.sphereUnitProj hy
  have hproj_cont : ContinuousAt proj x₀ := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    have hev : ((↑) ∘ proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᶠ[𝓝 x₀]
        fun y ↦ ‖y‖⁻¹ • y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx₀] with y hy
      have hy0 : y ≠ 0 := hy
      simp [proj, hy0, TauCeti.Manifold.coe_sphereUnitProj]
    exact ((continuous_norm.continuousAt.inv₀
      (norm_ne_zero_iff.mpr hx₀)).smul continuousAt_id).congr hev.symm
  have hev_ext : TauCeti.Manifold.sphereZeroHomogeneousExt u =ᶠ[𝓝 x₀] u ∘ proj := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx₀] with y hy
    have hy0 : y ≠ 0 := hy
    simp [proj, hy0, TauCeti.Manifold.sphereZeroHomogeneousExt_of_ne_zero hy0]
  exact (hu_cont.continuousAt.comp hproj_cont).congr hev_ext.symm

private lemma continuous_mul_sphereZeroHomogeneousExt (d : ℕ)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hu_cont : Continuous u)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_sub : tsupport ψ ⊆ Ioi 0) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      ψ ‖z‖ * TauCeti.Manifold.sphereZeroHomogeneousExt u z) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    have hnot : (0 : ℝ) ∉ tsupport ψ := fun h ↦ lt_irrefl (0 : ℝ) (hψ_sub h)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl 0 hnot
    have hev : (fun z : EuclideanSpace ℝ (Fin d) ↦
        ψ ‖z‖ * TauCeti.Manifold.sphereZeroHomogeneousExt u z) =ᶠ[𝓝 0] 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hδ] with z hz
      have hψ0 : ψ ‖z‖ = 0 := Function.notMem_support.mp fun hsup ↦
        hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (norm_nonneg z)] using hz)
          (subset_closure hsup)
      simp [hψ0]
    exact continuousAt_const.congr hev.symm
  · exact (hψ_cont.comp continuous_norm).continuousAt.mul
      (continuousAt_sphereZeroHomogeneousExt_of_ne d hu_cont hz₀)

private lemma hasCompactSupport_mul_sphereZeroHomogeneousExt (d : ℕ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    {ψ : ℝ → ℝ} (hψ_supp : HasCompactSupport ψ) :
    HasCompactSupport (fun z : EuclideanSpace ℝ (Fin d) ↦
      ψ ‖z‖ * TauCeti.Manifold.sphereZeroHomogeneousExt u z) := by
  obtain ⟨r, hr⟩ := hψ_supp.isCompact.isBounded.subset_ball (0 : ℝ)
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (max r 0)) fun z hz ↦ ?_
  have hψ_ne : ψ ‖z‖ ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hmem : ‖z‖ ∈ Metric.ball (0 : ℝ) r := hr (subset_closure hψ_ne)
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg z)] at hmem
  exact mem_closedBall_zero_iff.mpr (hmem.le.trans (le_max_left r 0))

private lemma eqOn_Ioi_of_setIntegral_mul_eq {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Ioi 0)) (hg₂ : ContinuousOn g₂ (Ioi 0))
    (hint : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioi 0 →
      ∫ ρ in Ioi (0 : ℝ), g₁ ρ * ψ ρ = ∫ ρ in Ioi (0 : ℝ), g₂ ρ * ψ ρ) :
    Set.EqOn g₁ g₂ (Ioi 0) := by
  intro ρ₀ hρ₀
  change 0 < ρ₀ at hρ₀
  by_contra hne
  let h : ℝ → ℝ := fun ρ ↦ g₁ ρ - g₂ ρ
  have hh_cont : ContinuousAt h ρ₀ :=
    (hg₁.sub hg₂).continuousAt (isOpen_Ioi.mem_nhds hρ₀)
  let sgn : ℝ := if 0 < h ρ₀ then 1 else -1
  have hsgn_pos : 0 < sgn * h ρ₀ := by
    by_cases hp : 0 < h ρ₀
    · simp [sgn, hp]
    · have hlt : h ρ₀ < 0 := lt_of_le_of_ne (not_lt.mp hp) (sub_ne_zero.mpr hne)
      simp [sgn, hp]
      linarith
  have hev := (continuousAt_const.mul hh_cont).tendsto.eventually
    (Ioi_mem_nhds (half_lt_self hsgn_pos))
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min (δ₁ / 2) (ρ₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hρ₀)
  let ψ : ℝ → ℝ := fun ρ ↦ max 0 (1 - |ρ - ρ₀| / δ)
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ_nn : ∀ ρ, 0 ≤ ψ ρ := fun ρ ↦ le_max_left _ _
  have hψ_supp_sub : Function.support ψ ⊆ Icc (ρ₀ - δ) (ρ₀ + δ) := by
    intro ρ hρ
    have hlt : 0 < 1 - |ρ - ρ₀| / δ := by
      by_contra hle
      exact hρ (max_eq_left (not_lt.mp hle))
    have habs : |ρ - ρ₀| < δ := (div_lt_one hδ).mp (by linarith)
    exact ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
  have htsupp_sub : tsupport ψ ⊆ Icc (ρ₀ - δ) (ρ₀ + δ) :=
    isClosed_Icc.closure_subset_iff.mpr hψ_supp_sub
  have hIcc_pos : Icc (ρ₀ - δ) (ρ₀ + δ) ⊆ Ioi (0 : ℝ) := fun ρ hρ ↦ by
    have hle : δ ≤ ρ₀ / 2 := min_le_right _ _
    change 0 < ρ
    linarith [hρ.1]
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hψ_supp_sub
  have hψ_sub : tsupport ψ ⊆ Ioi 0 := htsupp_sub.trans hIcc_pos
  have hint_fn : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ioi 0) →
      IntegrableOn (fun ρ ↦ g ρ * ψ ρ) (Ioi 0) := fun {g} hg ↦ by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    have hrewrite : (Ioi (0 : ℝ)).indicator (fun ρ ↦ g ρ * ψ ρ) =
        (Icc (ρ₀ - δ) (ρ₀ + δ)).indicator (fun ρ ↦ g ρ * ψ ρ) := by
      ext ρ
      by_cases hρ_mem : ρ ∈ Icc (ρ₀ - δ) (ρ₀ + δ)
      · rw [Set.indicator_of_mem (hIcc_pos hρ_mem), Set.indicator_of_mem hρ_mem]
      · rw [Set.indicator_of_notMem hρ_mem]
        by_cases hρ0 : ρ ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hρ0,
            Function.notMem_support.mp fun hp ↦ hρ_mem (hψ_supp_sub hp), mul_zero]
        · rw [Set.indicator_of_notMem hρ0]
    rw [hrewrite]
    exact (integrable_indicator_iff measurableSet_Icc).mpr
      ((hg.mono hIcc_pos).mul hψ_cont.continuousOn).integrableOn_Icc
  have hint1 := hint_fn hg₁
  have hint2 := hint_fn hg₂
  have hzero : ∫ ρ in Ioi (0 : ℝ), sgn * h ρ * ψ ρ = 0 := by
    have hsub : (fun ρ ↦ sgn * h ρ * ψ ρ) = fun ρ ↦ sgn * (g₁ ρ * ψ ρ - g₂ ρ * ψ ρ) := by
      ext ρ; dsimp only [h]; ring
    rw [hsub, integral_const_mul, integral_sub hint1 hint2, hint ψ hψ_cont hψ_supp hψ_sub,
      sub_self, mul_zero]
  have hnn : ∀ ρ : ℝ, 0 ≤ sgn * h ρ * ψ ρ := fun ρ ↦ by
    by_cases hρ : ρ ∈ Icc (ρ₀ - δ) (ρ₀ + δ)
    · have hdist : dist ρ ρ₀ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have hle : δ ≤ δ₁ / 2 := min_le_left _ _
        exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hpos : 0 ≤ sgn * h ρ := ((hδ₁_sub hdist).trans' (half_pos hsgn_pos)).le
      exact mul_nonneg hpos (hψ_nn ρ)
    · have h0 : ψ ρ = 0 := Function.notMem_support.mp fun hp ↦ hρ (hψ_supp_sub hp)
      simp [h0]
  have hsub_core : Icc (ρ₀ - δ / 2) (ρ₀ + δ / 2) ⊆ Ioi (0 : ℝ) := fun ρ hρ ↦ by
    have hle : δ ≤ ρ₀ / 2 := min_le_right _ _
    change 0 < ρ
    linarith [hρ.1]
  have hcore_lb : ∀ ρ ∈ Icc (ρ₀ - δ / 2) (ρ₀ + δ / 2),
      (sgn * h ρ₀ / 2) * (1 / 2) ≤ sgn * h ρ * ψ ρ := fun ρ hρ ↦ by
    have hdist : dist ρ ρ₀ < δ₁ := by
      rw [Real.dist_eq, abs_lt]
      have hle : δ ≤ δ₁ / 2 := min_le_left _ _
      exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
    have hh_lb : sgn * h ρ₀ / 2 ≤ sgn * h ρ := (hδ₁_sub hdist).le
    have hψ_lb : 1 / 2 ≤ ψ ρ := by
      have habs : |ρ - ρ₀| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hdiv : |ρ - ρ₀| / δ ≤ 1 / 2 := by rw [div_le_div_iff₀ hδ zero_lt_two]; linarith
      exact le_trans (by linarith) (le_max_right 0 (1 - |ρ - ρ₀| / δ))
    exact mul_le_mul hh_lb hψ_lb (by positivity) (by linarith)
  have hint_diff : IntegrableOn (fun ρ ↦ sgn * h ρ * ψ ρ) (Ioi 0) := by
    have heq : (fun ρ ↦ sgn * h ρ * ψ ρ) = fun ρ ↦ sgn * (g₁ ρ * ψ ρ - g₂ ρ * ψ ρ) := by
      ext ρ; dsimp only [h]; ring
    rw [heq]
    exact (hint1.sub hint2).const_mul sgn
  have hcore_int : ∫ ρ in Icc (ρ₀ - δ / 2) (ρ₀ + δ / 2), sgn * h ρ * ψ ρ ≤
      ∫ ρ in Ioi (0 : ℝ), sgn * h ρ * ψ ρ :=
    setIntegral_mono_set hint_diff (ae_of_all _ hnn) (ae_of_all _ hsub_core)
  have hlb_int : ∫ ρ in Icc (ρ₀ - δ / 2) (ρ₀ + δ / 2), ((sgn * h ρ₀ / 2) * (1 / 2) : ℝ) ≤
      ∫ ρ in Icc (ρ₀ - δ / 2) (ρ₀ + δ / 2), sgn * h ρ * ψ ρ :=
    setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      (hint_diff.mono_set hsub_core) measurableSet_Icc hcore_lb
  have hconst_pos :
      0 < ∫ ρ in Icc (ρ₀ - δ / 2) (ρ₀ + δ / 2), ((sgn * h ρ₀ / 2) * (1 / 2) : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    have hlen : (ρ₀ + δ / 2) - (ρ₀ - δ / 2) = δ := by ring
    rw [hlen]
    positivity
  linarith

/-- On a smooth spherical domain `Ω ⊆ Sⁿ`, for `0 < s`, `0 < ρ`, and
`w ∈ openConeOfSphere Ω`, the radial slice `θ ↦ stableKilledKernel d 2 (openConeOfSphere Ω) s w
(ρ • θ)` lies in `L²(Ω, riemannianVolume Sⁿ)`. -/
theorem memLp_stableKilledKernel_sphere
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω)
    {s : ℝ} (hs : 0 < s) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ TauCeti.Manifold.openConeOfSphere Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    MemLp (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      stableKilledKernel d 2 (TauCeti.Manifold.openConeOfSphere Ω) s w (ρ • (θ : _))) 2
      ((TauCeti.riemannianVolume (𝓡 n)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).restrict Ω) := by
  let K := TauCeti.Manifold.openConeOfSphere Ω
  have hK_open : IsOpen K := TauCeti.Manifold.isOpen_openConeOfSphere hΩ.isOpen
  let σ := TauCeti.riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  have : IsFiniteMeasure σ := TauCeti.isFiniteMeasure_riemannianVolume_sphere
  refine MemLp.of_bound (measurable_of_continuousOn_isOpen hΩ.isOpen
    ((continuousOn_stableKilledKernel_time_right zero_lt_two le_rfl hK_open hw).comp
      (Continuous.continuousOn (by fun_prop : Continuous fun θ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ (s, ρ • (θ : EuclideanSpace ℝ (Fin d)))))
      fun θ hθ ↦ ⟨hs, TauCeti.Manifold.mem_openConeOfSphere_iff.mpr ⟨ρ, θ, hρ, hθ, rfl⟩⟩)
    (fun θ hθ ↦ stableKilledKernel_of_notMem d 2 K s
      (Or.inr (smul_notMem_openConeOfSphere hρ hθ)))).aestronglyMeasurable
    (isotropicStableKernel d 2 s 0 0) (ae_of_all _ fun θ ↦ by
      rw [Real.norm_of_nonneg (stableKilledKernel_nonneg zero_lt_two le_rfl K s w _)]
      exact (stableKilledKernel_le_ambient K s w _).trans
        (isotropicStableKernel_le_onDiag zero_lt_two le_rfl s w _))

/-- Each Dirichlet eigenfunction `m j` of `IsSphereDirichletEigenbasis n Ω lam m` belongs to
`L²(Ω, riemannianVolume Sⁿ)`. -/
theorem memLp_sphereDirichletEigenbasis
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω)
    {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (heig : TauCeti.Manifold.IsSphereDirichletEigenbasis n Ω lam m) (j : ℕ) :
    MemLp (m j) 2 ((TauCeti.riemannianVolume (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)).restrict Ω) := by
  have hd_eq : d = n + 1 := by
    simpa [finrank_euclideanSpace_fin] using
      Fact.out (p := Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)
  have hd1 : 1 ≤ d := by omega
  have hu_all : Continuous (m j) :=
    continuous_of_continuousOn_closure_eq_zero hΩ.isOpen (heig.continuousOn_closure j)
      (heig.eq_zero_of_notMem j)
  obtain ⟨M, _, hM_bd⟩ := exists_abs_sphere_bound hd1 hu_all
  have : IsFiniteMeasure (TauCeti.riemannianVolume (𝓡 n)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
    TauCeti.isFiniteMeasure_riemannianVolume_sphere
  exact MemLp.of_bound hu_all.aestronglyMeasurable M (ae_of_all _ fun θ ↦ hM_bd θ)

/-- Spherical mode projection identity: for any smooth spherical domain `Ω ⊆ Sⁿ`, Dirichlet
eigenbasis `(lam, m)`, `0 < s`, `x ∈ openConeOfSphere Ω`, and `0 < ρ`, projecting the killed
Brownian transition density `stableKilledKernel d 2 (openConeOfSphere Ω) s x (ρ • θ)` against
`m j θ` over `Ω` yields `coneRadialHeatKernel d (√(lam j + (d - 2)² / 4)) s ‖x‖ ρ *
sphereZeroHomogeneousExt (m j) x`. -/
theorem integral_stableKilledKernel_mul_eigenfunction
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω)
    {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (heig : TauCeti.Manifold.IsSphereDirichletEigenbasis n Ω lam m)
    (j : ℕ) {s : ℝ} (hs : 0 < s) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.Manifold.openConeOfSphere Ω) {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ θ in Ω,
        stableKilledKernel d 2 (TauCeti.Manifold.openConeOfSphere Ω) s x (ρ • (θ : _)) * m j θ
        ∂(TauCeti.riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))) =
      coneRadialHeatKernel d (Real.sqrt (lam j + ((d : ℝ) - 2) ^ 2 / 4)) s ‖x‖ ρ *
        TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x := by
  have hd_eq : d = n + 1 := by
    simpa [finrank_euclideanSpace_fin] using
      Fact.out (p := Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hx0 : x ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hx)
  let K := TauCeti.Manifold.openConeOfSphere Ω
  have hK_open : IsOpen K := TauCeti.Manifold.isOpen_openConeOfSphere hΩ.isOpen
  let β : ℝ := Real.sqrt (lam j + ((d : ℝ) - 2) ^ 2 / 4)
  have hβ_exp : 0 < 1 - (d : ℝ) / 2 + β := by
    have habs : |((d : ℝ) - 2) / 2| < β := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by
        linarith [heig.lam_pos j,
          show (((d : ℝ) - 2) / 2) ^ 2 = ((d : ℝ) - 2) ^ 2 / 4 by ring])
    linarith [le_abs_self (((d : ℝ) - 2) / 2)]
  have hβ_sq : β ^ 2 = lam j + ((d : ℝ) - 2) ^ 2 / 4 := by
    dsimp only [β]
    exact Real.sq_sqrt (by linarith [heig.lam_pos j, sq_nonneg ((d : ℝ) - 2)])
  have hu_all : Continuous (m j) :=
    continuous_of_continuousOn_closure_eq_zero hΩ.isOpen (heig.continuousOn_closure j)
      (heig.eq_zero_of_notMem j)
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_abs_sphere_bound hd1 hu_all
  let σ := TauCeti.riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  have : IsFiniteMeasure σ := TauCeti.isFiniteMeasure_riemannianVolume_sphere
  let g₁ : ℝ → ℝ := fun r ↦
    ∫ θ in Ω, stableKilledKernel d 2 K s x (r • (θ : EuclideanSpace ℝ (Fin d))) * m j θ ∂σ
  let g₂ : ℝ → ℝ := fun r ↦
    coneRadialHeatKernel d β s ‖x‖ r * TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x
  have hpow_g₁ : ContinuousOn (fun r : ℝ ↦ r ^ (d - 1) * g₁ r) (Ioi 0) := by
    refine (continuous_pow (d - 1)).continuousOn.mul fun r₀ hr₀ ↦ ?_
    change 0 < r₀ at hr₀
    refine ContinuousAt.continuousWithinAt ?_
    let B : ℝ := isotropicStableKernel d 2 s 0 0 * M
    refine continuousAt_of_dominated (bound := fun _ ↦ B)
      (Eventually.of_forall fun r ↦ ?_) ?_ (integrable_const B) ?_
    · have hm : Measurable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          stableKilledKernel d 2 K s x (r • (θ : EuclideanSpace ℝ (Fin d))) * m j θ) :=
        ((measurable_stableKilledKernel_right zero_lt_two le_rfl hK_open hs x).comp
          (Continuous.measurable (by fun_prop))).mul hu_all.measurable
      exact hm.aestronglyMeasurable
    · filter_upwards [isOpen_Ioi.mem_nhds hr₀] with r _
      refine ae_of_all _ fun θ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (stableKilledKernel_nonneg zero_lt_two le_rfl K s x _)]
      exact mul_le_mul ((stableKilledKernel_le_ambient K s x _).trans
          (isotropicStableKernel_le_onDiag zero_lt_two le_rfl s x _))
        (hM_bd θ) (abs_nonneg _) (isotropicStableKernel_nonneg 2 s 0 0)
    · filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with θ hθ
      have hr_cont : ContinuousOn (fun r : ℝ ↦
          stableKilledKernel d 2 K s x (r • (θ : EuclideanSpace ℝ (Fin d)))) (Ioi 0) :=
        (continuousOn_stableKilledKernel_time_right zero_lt_two le_rfl hK_open hx).comp
          (Continuous.continuousOn (by fun_prop : Continuous fun r : ℝ ↦
            (s, r • (θ : EuclideanSpace ℝ (Fin d)))))
          fun r hr ↦ ⟨hs, TauCeti.Manifold.mem_openConeOfSphere_iff.mpr ⟨r, θ, hr, hθ, rfl⟩⟩
      exact (hr_cont.continuousAt (isOpen_Ioi.mem_nhds hr₀)).mul continuousAt_const
  have hpow_g₂ : ContinuousOn (fun r : ℝ ↦ r ^ (d - 1) * g₂ r) (Ioi 0) := by
    refine (continuous_pow (d - 1)).continuousOn.mul fun r₀ hr₀ ↦ ?_
    change 0 < r₀ at hr₀
    refine ContinuousAt.continuousWithinAt ?_
    have hrad_cd := contDiffAt_coneRadialHeatKernel_radius d β hs hr₀ (norm_pos_iff.mpr hx0)
      (m := 0)
    have hrad_cont : ContinuousAt (fun r : ℝ ↦ coneRadialHeatKernel d β s ‖x‖ r) r₀ :=
      hrad_cd.continuousAt.congr (Eventually.of_forall fun r ↦
        (coneRadialHeatKernel_symm d β s ‖x‖ r).symm)
    exact hrad_cont.mul continuousAt_const
  have heq_Ioi : Set.EqOn (fun r : ℝ ↦ r ^ (d - 1) * g₁ r)
      (fun r : ℝ ↦ r ^ (d - 1) * g₂ r) (Ioi 0) := by
    refine eqOn_Ioi_of_setIntegral_mul_eq hpow_g₁ hpow_g₂ fun ψ hψ_cont hψ_supp hψ_sub ↦ ?_
    let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      ψ ‖z‖ * TauCeti.Manifold.sphereZeroHomogeneousExt (m j) z
    have hf_cont : Continuous f :=
      continuous_mul_sphereZeroHomogeneousExt d hu_all hψ_cont hψ_sub
    have hf_supp : HasCompactSupport f :=
      hasCompactSupport_mul_sphereZeroHomogeneousExt d (m j) hψ_supp
    have hf_zero : ∀ z ∉ K, f z = 0 := fun z hz ↦ by
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [f, TauCeti.Manifold.sphereZeroHomogeneousExt_zero]
      · have hp : TauCeti.Manifold.sphereUnitProj hz0 ∉ Ω := fun hm ↦
          hz (TauCeti.Manifold.mem_openConeOfSphere_iff_sphereUnitProj.mpr ⟨hz0, hm⟩)
        simp [f, TauCeti.Manifold.sphereZeroHomogeneousExt_of_ne_zero hz0,
          heig.eq_zero_of_notMem j _ hp]
    let uflow : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := coneEigenModeFlowExt d β (m j) ψ
    have hT : 0 < s + 1 := by linarith
    have hu_cont : ContinuousOn (Function.uncurry uflow) (Icc 0 (s + 1) ×ˢ closure K) :=
      (continuousOn_coneEigenModeFlowExt d hd1 hβ_exp hΩ.isOpen (heig.continuousOn_closure j)
        (heig.eq_zero_of_notMem j) hψ_cont hψ_supp hψ_sub).mono
        (Set.prod_mono Icc_subset_Ici_self (Set.subset_univ (closure K)))
    have hu_cd : ∀ ⦃t⦄, t ∈ Ioo 0 (s + 1) → ∀ ⦃y⦄, y ∈ K → ContDiffAt ℝ 2 (uflow t) y :=
      fun t ht y hy ↦
        ((contDiffOn_coneEigenModeFlow hΩ.isOpen β ((heig.contMDiffOn j).of_le (by simp))
          hψ_cont hψ_supp hψ_sub ht.1).contDiffAt (hK_open.mem_nhds hy)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by
            simpa [uflow] using coneEigenModeFlowExt_of_pos d β (m j) ψ ht.1 z)
    have hu_diff : ∀ ⦃t⦄, t ∈ Ioo 0 (s + 1) → ∀ ⦃y⦄, y ∈ K →
        DifferentiableAt ℝ (fun τ ↦ uflow τ y) t := fun t ht y hy ↦ by
      have hy0 : y ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hy)
      exact (hasDerivAt_coneEigenModeFlow d β (m j) hψ_cont hψ_supp hψ_sub ht.1
        hy0).differentiableAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht.1) fun τ hτ ↦
          coneEigenModeFlowExt_of_pos d β (m j) ψ hτ y)
    have hu_pde : ∀ ⦃t⦄, t ∈ Ioo 0 (s + 1) → ∀ ⦃y⦄, y ∈ K →
        (1 / 2 : ℝ) * Δ (uflow t) y = deriv (fun τ ↦ uflow τ y) t := fun t ht y hy ↦ by
      have hcongr_lap : Δ (uflow t) y = Δ (coneEigenModeFlow d β (m j) ψ t) y :=
        (InnerProductSpace.laplacian_congr_nhds
          (Eventually.of_forall fun z ↦ coneEigenModeFlowExt_of_pos d β (m j) ψ ht.1 z)).eq_of_nhds
      have hcongr_dt : deriv (fun τ ↦ uflow τ y) t =
          deriv (fun τ ↦ coneEigenModeFlow d β (m j) ψ τ y) t :=
        (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht.1) fun τ hτ ↦
          coneEigenModeFlowExt_of_pos d β (m j) ψ hτ y).deriv_eq
      rw [hcongr_lap, hcongr_dt]
      exact laplacian_coneEigenModeFlow_eq hΩ.isOpen hβ_sq ((heig.contMDiffOn j).of_le (by simp))
        (heig.laplaceBeltrami_eq j) hψ_cont hψ_supp hψ_sub ht.1 hy
    have hinit : EqOn (uflow 0) f (closure K) := fun y _ ↦ by
      simp [uflow, f, coneEigenModeFlowExt_of_nonpos]
    have hlat : ∀ ⦃t⦄, t ∈ Icc 0 (s + 1) → ∀ ⦃y⦄, y ∈ frontier K → uflow t y = 0 :=
      fun t _ y hy ↦ by
        rw [frontier, hK_open.interior_eq] at hy
        exact coneEigenModeFlowExt_of_notMem d β (heig.eq_zero_of_notMem j) ψ t hy.2
    have hu_inf : ∀ ε > 0, ∃ R > 0, ∀ t ∈ Icc 0 (s + 1), ∀ y : EuclideanSpace ℝ (Fin d),
        R ≤ ‖y‖ → |uflow t y| ≤ ε := fun ε hε ↦ by
      obtain ⟨R₀, hR₀, C, _, hbd⟩ := exists_abs_coneEigenModeFlowExt_le d hd1 hβ_exp
        hΩ.isOpen (heig.continuousOn_closure j) (heig.eq_zero_of_notMem j)
        hψ_cont hψ_supp hψ_sub hT.le
      refine ⟨max R₀ (C / ε + 1), lt_of_lt_of_le hR₀ (le_max_left _ _), fun t ht y hyR ↦ ?_⟩
      have hC_le : C / ‖y‖ ≤ ε := by
        have h1 : C / ε + 1 ≤ ‖y‖ := (le_max_right _ _).trans hyR
        have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) h1
        rw [div_le_iff₀ hy_pos]
        have h2 : C / ε ≤ ‖y‖ := by linarith
        exact ((div_le_iff₀ hε).mp h2).trans_eq (mul_comm ‖y‖ ε)
      exact (hbd t ht y ((le_max_left _ _).trans hyR)).trans hC_le
    have hcal := eqOn_killedBrownianSemigroupFn_of_caloric hΩ hT hf_cont hf_supp hf_zero
      hu_cont hu_cd hu_diff hu_pde hinit hlat hu_inf s ⟨hs, by linarith⟩ x hx
    have hlhs : uflow s x = ∫ r in Ioi (0 : ℝ), (r ^ (d - 1) * g₂ r) * ψ r := by
      rw [show uflow s x = coneEigenModeFlow d β (m j) ψ s x from
          coneEigenModeFlowExt_of_pos d β (m j) ψ hs x, coneEigenModeFlow_def,
        radialConeHeatFlow_def, ← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      dsimp only [g₂]
      ring
    have hrhs : killedBrownianSemigroupFn d K f s x =
        ∫ r in Ioi (0 : ℝ), (r ^ (d - 1) * g₁ r) * ψ r := by
      rw [killedBrownianSemigroupFn_of_pos hs x]
      have hfull : ∫ y in K, stableKilledKernel d 2 K s x y * f y =
          ∫ y : EuclideanSpace ℝ (Fin d), stableKilledKernel d 2 K s x y * f y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
          simp [stableKilledKernel_of_notMem d 2 K s (Or.inr hy)]
      have hker_int : Integrable (fun y ↦ stableKilledKernel d 2 K s x y * f y) volume := by
        obtain ⟨Mf, hMf⟩ := hf_supp.exists_bound_of_continuous hf_cont
        have hint_ker : Integrable (fun y ↦ stableKilledKernel d 2 K s x y) volume :=
          ((integrable_indicator_iff hK_open.measurableSet).mpr
            (integrableOn_stableKilledKernel zero_lt_two le_rfl hK_open hs x)).congr
            (Eventually.of_forall fun y ↦ by
              by_cases hy : y ∈ K
              · simp [hy]
              · simp [hy])
        refine (hint_ker.const_mul Mf).mono' ((measurable_stableKilledKernel_right zero_lt_two
          le_rfl hK_open hs x).mul hf_cont.measurable).aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (stableKilledKernel_nonneg zero_lt_two le_rfl K s x y)]
        exact (mul_le_mul_of_nonneg_left (hMf y)
          (stableKilledKernel_nonneg zero_lt_two le_rfl K s x y)).trans_eq (mul_comm _ Mf)
      rw [hfull, TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hker_int,
        finrank_euclideanSpace_fin, ← TauCeti.riemannianVolume_sphere_eq_toSphere (E := _) (n := n)]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      change 0 < r at hr
      rw [smul_eq_mul]
      have hinner : ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          stableKilledKernel d 2 K s x (r • (θ : _)) * f (r • (θ : _)) ∂σ = g₁ r * ψ r := by
        have hcomp0 : ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            stableKilledKernel d 2 K s x (r • (θ : _)) * f (r • (θ : _)) ∂σ =
            ∫ θ in Ω,
              stableKilledKernel d 2 K s x (r • (θ : _)) * f (r • (θ : _)) ∂σ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
            simp [stableKilledKernel_of_notMem d 2 K s
              (Or.inr (smul_notMem_openConeOfSphere hr hθ))]).symm
        rw [hcomp0]
        have heq_in : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            stableKilledKernel d 2 K s x (r • (θ : _)) * f (r • (θ : _)) =
              (stableKilledKernel d 2 K s x (r • (θ : _)) * m j θ) * ψ r := fun θ ↦ by
          dsimp only [f]
          rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere θ, mul_one,
            TauCeti.Manifold.sphereZeroHomogeneousExt_smul_pos hr,
            TauCeti.Manifold.sphereZeroHomogeneousExt_coe_sphere]
          ring
        simp_rw [heq_in, integral_mul_const]
        dsimp only [g₁]
      rw [hinner]
      ring
    exact hrhs.symm.trans (hcal.symm.trans hlhs)
  exact mul_left_cancel₀ (pow_ne_zero _ hρ.ne') (heq_Ioi hρ)

/-- Diagonal Bessel–eigenfunction expansion of `stableKilledKernel d 2 (openConeOfSphere Ω) t x x`
for `0 < t` and `x ∈ openConeOfSphere Ω`. -/
theorem hasSum_coneRadialHeatKernel_diag
    {d n : ℕ} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω)
    {lam : ℕ → ℝ} {m : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (heig : TauCeti.Manifold.IsSphereDirichletEigenbasis n Ω lam m)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ TauCeti.Manifold.openConeOfSphere Ω) :
    HasSum (fun j : ℕ ↦
        coneRadialHeatKernel d (Real.sqrt (lam j + ((d : ℝ) - 2) ^ 2 / 4)) t ‖x‖ ‖x‖ *
          TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2)
      (stableKilledKernel d 2 (TauCeti.Manifold.openConeOfSphere Ω) t x x) := by
  have hd_eq : d = n + 1 := by
    simpa [finrank_euclideanSpace_fin] using
      Fact.out (p := Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)
  have hd1 : 1 ≤ d := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hx0 : x ≠ 0 := fun h0 ↦ TauCeti.Manifold.zero_notMem_openConeOfSphere Ω (h0 ▸ hx)
  have hrx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let K := TauCeti.Manifold.openConeOfSphere Ω
  have hK_open : IsOpen K := TauCeti.Manifold.isOpen_openConeOfSphere hΩ.isOpen
  let s : ℝ := t / 2
  have hs : 0 < s := half_pos ht
  have hst : s + s = t := add_halves t
  let σ := TauCeti.riemannianVolume (𝓡 n) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
  have : IsFiniteMeasure σ := TauCeti.isFiniteMeasure_riemannianVolume_sphere
  let β : ℕ → ℝ := fun j ↦ Real.sqrt (lam j + ((d : ℝ) - 2) ^ 2 / 4)
  have hβ_pos : ∀ j : ℕ, 0 < β j := fun j ↦
    Real.sqrt_pos_of_pos (by linarith [heig.lam_pos j, sq_nonneg ((d : ℝ) - 2)])
  have hβ_gt : ∀ j : ℕ, -1 < β j := fun j ↦
    (show (-1 : ℝ) < 0 by norm_num).trans (hβ_pos j)
  have hck : stableKilledKernel d 2 K t x x =
      ∫ z : EuclideanSpace ℝ (Fin d), stableKilledKernel d 2 K s x z ^ 2 := by
    rw [← hst, stableKilledKernel_chapman_kolmogorov zero_lt_two le_rfl hK_open hs hs x x]
    have heq_set : ∫ z in K, stableKilledKernel d 2 K s x z * stableKilledKernel d 2 K s z x =
        ∫ z in K, stableKilledKernel d 2 K s x z ^ 2 :=
      setIntegral_congr_fun hK_open.measurableSet fun z _ ↦ by
        rw [stableKilledKernel_symm zero_lt_two le_rfl hK_open hs z x, sq]
    rw [heq_set]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [stableKilledKernel_of_notMem d 2 K s (Or.inr hz)]
  have hsq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      stableKilledKernel d 2 K s x z ^ 2) volume := by
    have hmul := integrableOn_stableKilledKernel_mul zero_lt_two le_rfl hK_open hs hs x x
    have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦
        stableKilledKernel d 2 K s x z * stableKilledKernel d 2 K s z x) =
        fun z ↦ stableKilledKernel d 2 K s x z ^ 2 := by
      ext z; rw [stableKilledKernel_symm zero_lt_two le_rfl hK_open hs z x, sq]
    rw [heq] at hmul
    exact ((integrable_indicator_iff hK_open.measurableSet).mpr hmul).congr
      (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ K
        · simp [hz]
        · simp [hz])
  have hprod := TauCeti.integrable_and_integral_eq_integral_prod_toSphere _ hsq_int
  have hint_r : Integrable (fun r : ↑(Ioi (0 : ℝ)) ↦
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        stableKilledKernel d 2 K s x ((r : ℝ) • (θ : _)) ^ 2 ∂volume.toSphere)
      (Measure.volumeIoiPow (d - 1)) := by
    simpa only [finrank_euclideanSpace_fin] using hprod.1.integral_prod_right
  have hofReal_prod : ENNReal.ofReal (stableKilledKernel d 2 K t x x) =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1) *
        ∫ θ in Ω, stableKilledKernel d 2 K s x (ρ • (θ : _)) ^ 2 ∂σ) := by
    have heq_vol : ENNReal.ofReal (stableKilledKernel d 2 K t x x) =
        ENNReal.ofReal (∫ r : ↑(Ioi (0 : ℝ)),
          (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            stableKilledKernel d 2 K s x ((r : ℝ) • (θ : _)) ^ 2 ∂volume.toSphere)
          ∂Measure.volumeIoiPow (d - 1)) := by
      rw [hck, hprod.2, finrank_euclideanSpace_fin]
      congr 1
      exact integral_prod_symm _ (by simpa only [finrank_euclideanSpace_fin] using hprod.1)
    rw [heq_vol, ofReal_integral_eq_lintegral_ofReal hint_r
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
      TauCeti.lintegral_volumeIoiPow (d - 1)
        (fun ρ : ℝ ↦ ENNReal.ofReal (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          stableKilledKernel d 2 K s x (ρ • (θ : _)) ^ 2 ∂volume.toSphere))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
    change 0 < ρ at hρ
    have hθ_eq : (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          stableKilledKernel d 2 K s x (ρ • (θ : _)) ^ 2 ∂volume.toSphere) =
        ∫ θ in Ω, stableKilledKernel d 2 K s x (ρ • (θ : _)) ^ 2 ∂σ := by
      rw [← TauCeti.riemannianVolume_sphere_eq_toSphere (E := _) (n := n)]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ ↦ by
        simp [stableKilledKernel_of_notMem d 2 K s
          (Or.inr (smul_notMem_openConeOfSphere hρ hθ))]).symm
    rw [hθ_eq, ← ENNReal.ofReal_mul (pow_nonneg hρ.le _)]
  let a : ℕ → ℝ → ℝ := fun j ρ ↦
    ρ ^ (d - 1) * (coneRadialHeatKernel d (β j) s ‖x‖ ρ *
      TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x) ^ 2
  have ha_meas : ∀ j : ℕ, Measurable (fun ρ ↦ ENNReal.ofReal (a j ρ)) := fun j ↦ by
    refine ENNReal.measurable_ofReal.comp ?_
    have hc : ContinuousOn (a j) (Ioi 0) := by
      refine (continuous_pow (d - 1)).continuousOn.mul ?_
      refine ContinuousOn.pow (ContinuousOn.mul (fun ρ₀ hρ₀ ↦ ?_) continuousOn_const) 2
      change 0 < ρ₀ at hρ₀
      exact ((contDiffAt_coneRadialHeatKernel_radius d _ hs hρ₀ hrx
        (m := 0)).continuousAt.congr (Eventually.of_forall fun ρ ↦
          (coneRadialHeatKernel_symm d _ s ‖x‖ ρ).symm)).continuousWithinAt
    have hz : ∀ ρ, ρ ∉ Ioi (0 : ℝ) → a j ρ = 0 := fun ρ hρ ↦ by
      simp [a, coneRadialHeatKernel_of_nonpos_right _ _ _ _ (not_lt.mp hρ)]
    exact measurable_of_continuousOn_isOpen isOpen_Ioi hc hz
  have htsum_eq : ∀ ρ ∈ Ioi (0 : ℝ), (∑' j : ℕ, ENNReal.ofReal (a j ρ)) =
      ENNReal.ofReal (ρ ^ (d - 1) *
        ∫ θ in Ω, stableKilledKernel d 2 K s x (ρ • (θ : _)) ^ 2 ∂σ) := fun ρ hρ ↦ by
    change 0 < ρ at hρ
    let g : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ :=
      fun θ ↦ stableKilledKernel d 2 K s x (ρ • (θ : _))
    have hparse := (heig.parseval g (memLp_stableKilledKernel_sphere hΩ hs hx hρ)).mul_left
      (ρ ^ (d - 1))
    have hcongr_term : (fun j : ℕ ↦ ρ ^ (d - 1) * (∫ θ in Ω, g θ * m j θ ∂σ) ^ 2) =
        fun j ↦ a j ρ := by
      ext j
      dsimp only [a, g]
      rw [integral_stableKilledKernel_mul_eigenfunction hΩ heig j hs hx hρ]
    rw [hcongr_term] at hparse
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (pow_nonneg hρ.le _) (sq_nonneg _))
        hparse.summable, hparse.tsum_eq]
  have hlint_sum : (∑' j : ℕ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (a j ρ)) =
      ENNReal.ofReal (stableKilledKernel d 2 K t x x) := by
    rw [← lintegral_tsum fun j ↦ (ha_meas j).aemeasurable, hofReal_prod]
    exact setLIntegral_congr_fun measurableSet_Ioi htsum_eq
  have hterm_eq : ∀ j : ℕ, (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (a j ρ)) =
      ENNReal.ofReal (coneRadialHeatKernel d (β j) t ‖x‖ ‖x‖ *
        TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2) := fun j ↦ by
    have hint_mode := (integrableOn_coneRadialHeatKernel_mul hd1 (hβ_gt j) hs hs ‖x‖ ‖x‖).const_mul
      (TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2)
    have ha_eq : Set.EqOn (a j) (fun ρ ↦
        TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2 *
          (ρ ^ (d - 1) * coneRadialHeatKernel d (β j) s ‖x‖ ρ *
            coneRadialHeatKernel d (β j) s ρ ‖x‖)) (Ioi 0) := fun ρ _ ↦ by
      dsimp only [a]
      rw [coneRadialHeatKernel_symm d (β j) s ρ ‖x‖]
      ring
    have hint_a : IntegrableOn (a j) (Ioi 0) :=
      IntegrableOn.congr_fun hint_mode ha_eq.symm measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint_a (Filter.eventually_of_mem (ae_restrict_mem
        measurableSet_Ioi) fun ρ hρ ↦ mul_nonneg (pow_nonneg hρ.le _) (sq_nonneg _))]
    congr 1
    rw [setIntegral_congr_fun measurableSet_Ioi ha_eq, integral_const_mul,
      integral_coneRadialHeatKernel_mul hd1 (hβ_gt j) hs hs ‖x‖ ‖x‖, hst, mul_comm]
  simp_rw [hterm_eq] at hlint_sum
  have hne_top : (∑' j : ℕ, ENNReal.ofReal
      (coneRadialHeatKernel d (β j) t ‖x‖ ‖x‖ *
        TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2)) ≠ ⊤ := by
    rw [hlint_sum]; exact ENNReal.ofReal_ne_top
  have hs_nnreal := ENNReal.summable_toNNReal_of_tsum_ne_top hne_top
  have hmode_nn : ∀ j : ℕ,
      0 ≤ coneRadialHeatKernel d (β j) t ‖x‖ ‖x‖ *
        TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2 := fun j ↦
    mul_nonneg (coneRadialHeatKernel_nonneg d (hβ_gt j) t ‖x‖ ‖x‖) (sq_nonneg _)
  have hsumm : Summable (fun j : ℕ ↦
      coneRadialHeatKernel d (β j) t ‖x‖ ‖x‖ *
        TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2) := by
    have hcoe := NNReal.summable_coe.mpr hs_nnreal
    refine hcoe.congr fun j ↦ ?_
    simp only [Function.comp_apply]
    exact ENNReal.toReal_ofReal (hmode_nn j)
  have htsum_real : ENNReal.ofReal (∑' j : ℕ,
      coneRadialHeatKernel d (β j) t ‖x‖ ‖x‖ *
        TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2) =
      ENNReal.ofReal (stableKilledKernel d 2 K t x x) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hmode_nn hsumm, hlint_sum]
  have heq_val : ∑' j : ℕ,
      coneRadialHeatKernel d (β j) t ‖x‖ ‖x‖ *
        TauCeti.Manifold.sphereZeroHomogeneousExt (m j) x ^ 2 =
      stableKilledKernel d 2 K t x x :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hmode_nn)
      (stableKilledKernel_nonneg zero_lt_two le_rfl K t x x)).mp htsum_real
  exact heq_val ▸ hsumm.hasSum

end ProbabilityTheory

end
