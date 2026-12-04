/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalBundle.Subdifferential
public import PaperLib.Optimization.VariationalAnalysis.LimitingCoincidence

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Convex Bundle Convergence, Approximate-Subdifferential Closedness, and Slater KKT

Foundational convex variational analysis and proximal bundle convergence theory in
finite-dimensional real Hilbert spaces `H`:

1. **Local boundedness of convex subdifferentials and sandwiched models**: uniform norm bounds on
   `TauCeti.subdifferential (innerₗ H)` over bounded sets for real-valued convex functions and
   families of sandwiched lower models `h(z_k) + ⟪s_k, · - z_k⟫ ≤ m_k ≤ h`.
2. **Closed-graph and compactness for `TauCeti.epsSubdifferential`**:
   cluster-point closure of `TauCeti.epsSubdifferential` as `e_k → 0` and
   vanishing `Metric.infDist` to the subdifferential graph for bounded sequences.
3. **Finite-sum subdifferential calculus and convex Slater KKT theorem**: exact finite-sum
   subdifferential rule with `charIndicator X` and `VariationalAnalysis.innerLimitingNormalCone X`,
   and existence of nonnegative complementary KKT multipliers under Slater's strict feasibility
   condition (`PaperLib.Optimization.exists_kkt_convex_slater`).
4. **Correa–Lemaréchal convex proximal bundle convergence**: global convergence `v_k → 0`,
   `x_{k+1} → xHat`, and global optimality `IsMinOn (f₀ + w) X xHat` for pure null-step sequences
   with general lower models majorizing exact and aggregate linearizations.

## Main results

- `PaperLib.Optimization.nonempty_subdifferential_coe_of_convexOn`,
  `PaperLib.Optimization.exists_norm_le_of_mem_subdifferential_of_isBounded`,
  `PaperLib.Optimization.exists_norm_le_of_mem_subdifferential_sandwiched`,
  `PaperLib.Optimization.exists_norm_le_of_mem_subdifferential_lipschitz_sandwiched`.
- `PaperLib.Optimization.mem_subdifferential_of_tendsto_approxSubdifferential`,
  `PaperLib.Optimization.mem_subdifferential_of_tendsto_approxSubdifferential_convexOn`,
  `PaperLib.Optimization.tendsto_infDist_subdifferential_of_approxSubdifferential`.
- `PaperLib.Optimization.subdifferential_charIndicator_eq_innerLimitingNormalCone`,
  `PaperLib.Optimization.subdifferential_smul_coe_eq_of_nonneg`,
  `PaperLib.Optimization.subdifferential_finset_sum_coe_eq`,
  `PaperLib.Optimization.subdifferential_finset_sum_coe_add_charIndicator_eq`,
  `PaperLib.Optimization.exists_kkt_convex_slater`.
- `PaperLib.Optimization.correa_lemarechal_bundle_convergence`.

## References

- R. Correa and C. Lemaréchal, *Convergence of some algorithms for convex minimization*,
  Mathematical Programming (1993), DOI: `10.1007/bf01585170`.
- W. de Oliveira, C. Sagastizábal, and C. Lemaréchal, *Convex proximal bundle methods in depth:
  a unified analysis for inexact oracles*, Mathematical Programming (2014),
  DOI: `10.1007/s10107-014-0809-6`.
- W. Hare and C. Sagastizábal, *A Redistributed Proximal Bundle Method for Nonconvex Optimization*,
  SIAM Journal on Optimization (2010), DOI: `10.1137/090754595`.
- J.-B. Hiriart-Urruty and C. Lemaréchal, *Fundamentals of Convex Analysis*, Springer (2001),
  DOI: `10.1007/978-3-642-56468-0`.
- J. F. Bonnans, J. C. Gilbert, C. Lemaréchal, and C. A. Sagastizábal, *Numerical Optimization*,
  Springer (2006), DOI: `10.1007/978-3-540-35447-5`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press (1970),
  DOI: `10.1515/9781400873173`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators NNReal Pointwise InnerProductSpace

namespace PaperLib.Optimization

/-! ### Local Boundedness of Convex Subdifferentials and Sandwiched Models -/

section LocalBoundedness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma toDual_eq_innerSL {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : E) : InnerProductSpace.toDual ℝ E g = innerSL ℝ g := by
  ext v; rfl

private lemma norm_le_of_forall_unit_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {y : E} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v : E, ‖v‖ ≤ 1 → ⟪v, y⟫_ℝ ≤ M) : ‖y‖ ≤ M := by
  by_cases hy : y = 0
  · simpa [hy] using hM
  · have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hv : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    have h1 := h (‖y‖⁻¹ • y) hv
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul] at h1
    exact h1

/-- Every real-valued convex function `g : H → ℝ` on a finite-dimensional real Hilbert space has
nonempty `TauCeti.subdifferential (innerₗ H)` at every point `x : H`. -/
theorem nonempty_subdifferential_coe_of_convexOn {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) (x : H) :
    (TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x).Nonempty := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt g x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg
      hg.locallyLipschitz.continuous.continuousAt
  rw [← VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hg]
  exact VariationalAnalysis.nonempty_innerLimitingSubdiff_of_isLocallyLipschitzAt hlip

/-- **Uniform subdifferential bound on bounded sets** for a real-valued convex function `g : H → ℝ`
in finite dimension: if `C` is bounded, then `⋃ x ∈ C, ∂g(x)` is norm-bounded. -/
theorem exists_norm_le_of_mem_subdifferential_of_isBounded {g : H → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {C : Set H} (hC : Bornology.IsBounded C) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ C, ∀ y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x, ‖y‖ ≤ M := by
  obtain ⟨R, hR⟩ := hC.subset_closedBall (0 : H)
  let R' : ℝ := max R 0
  have hC_sub : C ⊆ Metric.closedBall (0 : H) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hcont : Continuous g := hg.locallyLipschitz.continuous
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : H) (R' + 1)).bddAbove_image hcont.continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : H) R').bddBelow_image hcont.continuousOn
  refine ⟨max (M₁ - M₀) 0, le_max_right _ _, fun x hx y hy ↦ ?_⟩
  have hx_ball : x ∈ Metric.closedBall (0 : H) R' := hC_sub hx
  have hgx_ge : M₀ ≤ g x := hM₀ ⟨x, hx_ball, rfl⟩
  refine norm_le_of_forall_unit_inner_le (le_max_right _ _) fun v hv ↦ ?_
  have hxv_ball : x + v ∈ Metric.closedBall (0 : H) (R' + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx_ball ⊢
    exact (norm_add_le x v).trans (add_le_add hx_ball hv)
  have hgx_v_le : g (x + v) ≤ M₁ := hM₁ ⟨x + v, hxv_ball, rfl⟩
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) g).1 hy (x + v)
  simp only [add_sub_cancel_left, innerₗ_apply_apply] at hsub
  exact le_trans (by linarith) (le_max_left (M₁ - M₀) 0)

/-- **Uniform subgradient bound on bounded sets for sandwiched convex models**: if `h : H → ℝ` is
convex and `m k` satisfies `h (z₀ k) + ⟪s₀ k, z - z₀ k⟫_ℝ ≤ m k z ≤ h z` with `z₀` and `s₀`
norm-bounded on `ι`, then `⋃ k, ⋃ x ∈ C, ∂(m k)(x)` is norm-bounded on any bounded set `C`. -/
theorem exists_norm_le_of_mem_subdifferential_sandwiched {ι : Type*} {h : H → ℝ}
    (hh : ConvexOn ℝ Set.univ h) {m : ι → H → ℝ} {z₀ s₀ : ι → H}
    (hm_lower : ∀ k z, h (z₀ k) + ⟪s₀ k, z - z₀ k⟫_ℝ ≤ m k z)
    (hm_upper : ∀ k z, m k z ≤ h z)
    (hz_bdd : Bornology.IsBounded (Set.range z₀))
    (hs_bdd : Bornology.IsBounded (Set.range s₀))
    {C : Set H} (hC : Bornology.IsBounded C) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ k, ∀ x ∈ C, ∀ y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (m k z : EReal)) x,
        ‖y‖ ≤ M := by
  by_cases hι : IsEmpty ι
  · exact ⟨0, le_rfl, fun k ↦ (hι.false k).elim⟩
  rw [not_isEmpty_iff] at hι
  obtain ⟨Rz, hRz⟩ := hz_bdd.subset_closedBall (0 : H)
  obtain ⟨Rs, hRs⟩ := hs_bdd.subset_closedBall (0 : H)
  obtain ⟨RC, hRC⟩ := hC.subset_closedBall (0 : H)
  let Rz' : ℝ := max Rz 0
  let Rs' : ℝ := max Rs 0
  let RC' : ℝ := max RC 0
  have hz_sub : Set.range z₀ ⊆ Metric.closedBall (0 : H) Rz' :=
    hRz.trans (Metric.closedBall_subset_closedBall (le_max_left Rz 0))
  have hs_sub : Set.range s₀ ⊆ Metric.closedBall (0 : H) Rs' :=
    hRs.trans (Metric.closedBall_subset_closedBall (le_max_left Rs 0))
  have hC_sub : C ⊆ Metric.closedBall (0 : H) RC' :=
    hRC.trans (Metric.closedBall_subset_closedBall (le_max_left RC 0))
  have hcont : Continuous h := hh.locallyLipschitz.continuous
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : H) (RC' + 1)).bddAbove_image hcont.continuousOn
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : H) Rz').bddBelow_image hcont.continuousOn
  let M : ℝ := max (M₁ - M₀ + Rs' * (RC' + Rz')) 0
  refine ⟨M, le_max_right _ _, fun k x hx y hy ↦ ?_⟩
  have hx_ball : x ∈ Metric.closedBall (0 : H) RC' := hC_sub hx
  have hz_ball : z₀ k ∈ Metric.closedBall (0 : H) Rz' := hz_sub ⟨k, rfl⟩
  have hs_ball : s₀ k ∈ Metric.closedBall (0 : H) Rs' := hs_sub ⟨k, rfl⟩
  have hx_norm : ‖x‖ ≤ RC' := by simpa [Metric.mem_closedBall, dist_zero_right] using hx_ball
  have hz_norm : ‖z₀ k‖ ≤ Rz' := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
  have hs_norm : ‖s₀ k‖ ≤ Rs' := by simpa [Metric.mem_closedBall, dist_zero_right] using hs_ball
  have hhz_ge : M₀ ≤ h (z₀ k) := hM₀ ⟨z₀ k, hz_ball, rfl⟩
  refine norm_le_of_forall_unit_inner_le (le_max_right _ _) fun v hv ↦ ?_
  have hxv_ball : x + v ∈ Metric.closedBall (0 : H) (RC' + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le x v).trans (add_le_add hx_norm hv)
  have hhv_le : h (x + v) ≤ M₁ := hM₁ ⟨x + v, hxv_ball, rfl⟩
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (m k)).1 hy (x + v)
  simp only [add_sub_cancel_left, innerₗ_apply_apply] at hsub
  have hup : m k (x + v) ≤ h (x + v) := hm_upper k (x + v)
  have hlow : h (z₀ k) + ⟪s₀ k, x - z₀ k⟫_ℝ ≤ m k x := hm_lower k x
  have hcs : -⟪s₀ k, x - z₀ k⟫_ℝ ≤ Rs' * (RC' + Rz') := by
    calc -⟪s₀ k, x - z₀ k⟫_ℝ ≤ ‖s₀ k‖ * ‖x - z₀ k‖ := by
          simpa [Real.norm_eq_abs] using (neg_le_abs (⟪s₀ k, x - z₀ k⟫_ℝ)).trans
            (abs_real_inner_le_norm (s₀ k) (x - z₀ k))
      _ ≤ Rs' * (‖x‖ + ‖z₀ k‖) :=
          mul_le_mul hs_norm (norm_sub_le x (z₀ k)) (norm_nonneg _) (le_max_right Rs 0)
      _ ≤ Rs' * (RC' + Rz') :=
          mul_le_mul_of_nonneg_left (add_le_add hx_norm hz_norm) (le_max_right Rs 0)
  exact le_trans (by linarith) (le_max_left _ 0)

/-- **Uniform subgradient bound on bounded sets for sandwiched lower models** with uniform slope
bound `‖s₀ k‖ ≤ L_h` (in particular, when `h : H → ℝ` is globally `L_h`-Lipschitz and
`s₀ k ∈ ∂h(z₀ k)`). -/
theorem exists_norm_le_of_mem_subdifferential_lipschitz_sandwiched {ι : Type*} {h : H → ℝ}
    {L_h : ℝ≥0} (hh : ConvexOn ℝ Set.univ h) {m : ι → H → ℝ} {z₀ s₀ : ι → H}
    (hm_lower : ∀ k z, h (z₀ k) + ⟪s₀ k, z - z₀ k⟫_ℝ ≤ m k z)
    (hm_upper : ∀ k z, m k z ≤ h z)
    (hz_bdd : Bornology.IsBounded (Set.range z₀))
    (hs_bound : ∀ k, ‖s₀ k‖ ≤ L_h)
    {C : Set H} (hC : Bornology.IsBounded C) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ k, ∀ x ∈ C, ∀ y ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (m k z : EReal)) x,
        ‖y‖ ≤ M := by
  have hs_bdd : Bornology.IsBounded (Set.range s₀) :=
    (Metric.isBounded_closedBall (x := (0 : H)) (r := (L_h : ℝ))).subset fun y ⟨k, hk⟩ ↦ by
      rw [← hk, Metric.mem_closedBall, dist_zero_right]
      exact hs_bound k
  exact exists_norm_le_of_mem_subdifferential_sandwiched hh hm_lower hm_upper hz_bdd hs_bdd hC

end LocalBoundedness

/-! ### Closed-Graph and Compactness Lemma for `TauCeti.epsSubdifferential` -/

section ApproxSubdiffClosedGraph

/-- **Closed-graph limit for `TauCeti.epsSubdifferential`**: if `h : H → ℝ` is continuous at
`zStar` and `y k ∈ TauCeti.epsSubdifferential (innerₗ H) (fun w ↦ (h w : EReal)) (e k) (z k)`
with `z k → zStar`, `y k → yStar`, and `e k → 0` along a nontrivial filter `l`, then
`yStar ∈ ∂h(zStar)`. -/
theorem mem_subdifferential_of_tendsto_approxSubdifferential {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {l : Filter ι} [l.NeBot]
    {h : H → ℝ} {z y : ι → H} {e : ι → ℝ} {zStar yStar : H}
    (hh : ContinuousAt h zStar) (hz : Tendsto z l (𝓝 zStar)) (hy : Tendsto y l (𝓝 yStar))
    (he : Tendsto e l (𝓝 0))
    (hmem : ∀ᶠ k in l,
      y k ∈ TauCeti.epsSubdifferential (innerₗ H) (fun w ↦ (h w : EReal)) (e k) (z k)) :
    yStar ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (h w : EReal)) zStar := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro w
  rw [innerₗ_apply_apply]
  have hlim_lhs : Tendsto (fun k ↦ h (z k) + ⟪w - z k, y k⟫_ℝ - e k) l
      (𝓝 (h zStar + ⟪w - zStar, yStar⟫_ℝ - 0)) :=
    ((hh.tendsto.comp hz).add ((tendsto_const_nhds.sub hz).inner hy)).sub he
  have hle : ∀ᶠ k in l, h (z k) + ⟪w - z k, y k⟫_ℝ - e k ≤ h w :=
    hmem.mono fun k hk ↦ by
      simpa only [innerₗ_apply_apply] using
        (TauCeti.mem_epsSubdifferential_coe_iff (innerₗ H) h).1 hk w
  have hres := le_of_tendsto hlim_lhs hle
  linarith

/-- Finite-dimensional convex specialization of
`mem_subdifferential_of_tendsto_approxSubdifferential`. -/
theorem mem_subdifferential_of_tendsto_approxSubdifferential_convexOn {ι H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {l : Filter ι} [l.NeBot] {h : H → ℝ} (hh : ConvexOn ℝ Set.univ h)
    {z y : ι → H} {e : ι → ℝ} {zStar yStar : H}
    (hz : Tendsto z l (𝓝 zStar)) (hy : Tendsto y l (𝓝 yStar)) (he : Tendsto e l (𝓝 0))
    (hmem : ∀ᶠ k in l,
      y k ∈ TauCeti.epsSubdifferential (innerₗ H) (fun w ↦ (h w : EReal)) (e k) (z k)) :
    yStar ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (h w : EReal)) zStar :=
  mem_subdifferential_of_tendsto_approxSubdifferential
    hh.locallyLipschitz.continuous.continuousAt hz hy he hmem

/-- **Vanishing distance to the subdifferential graph** for bounded sequences eventually in
`TauCeti.epsSubdifferential` of a real-valued convex function `h : H → ℝ` in finite dimension
as `e_k → 0`. -/
theorem tendsto_infDist_subdifferential_of_approxSubdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {h : H → ℝ} (hh : ConvexOn ℝ Set.univ h) {z y : ℕ → H} {e : ℕ → ℝ}
    (hz_bdd : Bornology.IsBounded (Set.range z))
    (hy_bdd : Bornology.IsBounded (Set.range y))
    (he : Tendsto e atTop (𝓝 0))
    (hmem : ∀ᶠ k in atTop,
      y k ∈ TauCeti.epsSubdifferential (innerₗ H) (fun w ↦ (h w : EReal)) (e k) (z k)) :
    Tendsto (fun k ↦ Metric.infDist (z k, y k)
      {p : H × H | p.2 ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (h w : EReal)) p.1})
      atTop (𝓝 0) := by
  let S : Set (H × H) :=
    {p : H × H | p.2 ∈ TauCeti.subdifferential (innerₗ H) (fun w ↦ (h w : EReal)) p.1}
  change Tendsto (fun k ↦ Metric.infDist (z k, y k) S) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ k in atTop, ε ≤ Metric.infDist (z k, y k) S :=
    hnot.mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hk
      exact le_of_not_gt hk
  obtain ⟨φ, hφ, hφ_ge⟩ := extraction_of_frequently_atTop hfreq
  have hzy_bdd : Bornology.IsBounded (Set.range fun k ↦ (z k, y k)) :=
    (hz_bdd.prod hy_bdd).subset fun p ⟨k, hk⟩ ↦ hk ▸ ⟨⟨k, rfl⟩, ⟨k, rfl⟩⟩
  obtain ⟨R, hR⟩ := hzy_bdd.subset_closedBall ((0 : H), (0 : H))
  have hcomp : IsCompact (Metric.closedBall ((0 : H), (0 : H)) R) := isCompact_closedBall _ R
  obtain ⟨⟨zStar, yStar⟩, _, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq
    (x := fun j ↦ (z (φ j), y (φ j))) fun j ↦ hR ⟨φ j, rfl⟩
  have hsub_mem : (zStar, yStar) ∈ S :=
    mem_subdifferential_of_tendsto_approxSubdifferential_convexOn hh
      ((continuous_fst.tendsto _).comp hlim)
      ((continuous_snd.tendsto _).comp hlim)
      (he.comp (hφ.comp hψ).tendsto_atTop)
      ((hφ.comp hψ).tendsto_atTop.eventually hmem)
  have hdist_lim : Tendsto (fun j ↦ dist (z (φ (ψ j)), y (φ (ψ j))) (zStar, yStar))
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hlim
  obtain ⟨j, hj⟩ := (hdist_lim.eventually (gt_mem_nhds hε)).exists
  have hinf_le : Metric.infDist (z (φ (ψ j)), y (φ (ψ j))) S ≤
      dist (z (φ (ψ j)), y (φ (ψ j))) (zStar, yStar) :=
    Metric.infDist_le_dist_of_mem hsub_mem
  linarith [hφ_ge (ψ j)]

end ApproxSubdiffClosedGraph

/-! ### Finite-Sum Subdifferential Calculus and Convex Slater KKT Theorem -/

section FiniteSumAndSlaterKKT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a closed convex set `X ⊆ H` on a real Hilbert space, `TauCeti.subdifferential (innerₗ H)
(charIndicator X) x` coincides with `VariationalAnalysis.innerLimitingNormalCone X x`. -/
theorem subdifferential_charIndicator_eq_innerLimitingNormalCone
    {X : Set H} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X) (x : H) :
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator X) x =
      VariationalAnalysis.innerLimitingNormalCone X x := by
  ext v
  by_cases hx : x ∈ X
  · have hnorm : VariationalAnalysis.IsNormallyRegularAt X x := hX_conv.isNormallyRegularAt hx
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff, hnorm.2,
      VariationalAnalysis.mem_subdifferential_charIndicator_iff,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hX_conv hx]
    simp only [hx, true_and, innerₗ_apply_apply, innerSL_apply_apply, real_inner_comm v]
  · rw [VariationalAnalysis.subdifferential_charIndicator_of_notMem (innerₗ H) hx,
      mem_empty_iff_false, false_iff, VariationalAnalysis.mem_innerLimitingNormalCone_iff]
    intro hv
    exact hx (VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone hX_cl ⟨_, hv⟩)

/-- Nonnegative scalar multiplication of the inner-product subdifferential of a real-valued convex
function on a finite-dimensional real Hilbert space. -/
theorem subdifferential_smul_coe_eq_of_nonneg [FiniteDimensional ℝ H]
    {g : H → ℝ} (hg : ConvexOn ℝ Set.univ g) {c : ℝ} (hc : 0 ≤ c) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ ((c * g z : ℝ) : EReal)) x =
      c • TauCeti.subdifferential (innerₗ H) (fun z ↦ (g z : EReal)) x := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt g x :=
    VariationalAnalysis.isLocallyLipschitzAt_of_convexOn_of_continuousAt hg
      hg.locallyLipschitz.continuous.continuousAt
  have h1 := VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn
    (hg.smul hc) (xBar := x)
  have h2 := VariationalAnalysis.innerLimitingSubdiff_coe_eq_subdifferential_of_convexOn hg
    (xBar := x)
  have h3 := VariationalAnalysis.innerLimitingSubdiff_smul_of_nonneg hc hlip
  simpa only [smul_eq_mul] using h1.symm.trans (h3.trans (by rw [h2]))

/-- **Finite-sum convex subdifferential rule** in a finite-dimensional real Hilbert space: for any
finite family of convex real-valued functions `f i : H → ℝ`,
`∂(∑ i ∈ s, f i)(x) = ∑ i ∈ s, ∂(f i)(x)`. -/
theorem subdifferential_finset_sum_coe_eq [FiniteDimensional ℝ H]
    {ι : Type*} (s : Finset ι) {f : ι → H → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) (x : H) :
    TauCeti.subdifferential (innerₗ H) (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal)) x =
      ∑ i ∈ s, TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, EReal.coe_zero]
    ext v
    rw [TauCeti.mem_subdifferential_iff, Set.mem_zero]
    simp only [EReal.zero_ne_bot, EReal.zero_ne_top, ne_eq, not_false_eq_true, zero_add,
      innerₗ_apply_apply, EReal.coe_nonpos, true_and]
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have h1 := h (x + v)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at h1
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h1 (sq_nonneg _)))
  | @insert a s ha ih =>
    have hfa : ConvexOn ℝ Set.univ (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_conv : Convex ℝ {p : H × ℝ | ((∑ i ∈ s, f i p.1 : ℝ) : EReal) ≤ p.2} := by
      have hconv_on : ConvexOn ℝ Set.univ (fun z ↦ ∑ i ∈ s, f i z) := by
        refine ⟨convex_univ, fun z _ w _ c d hc hd hcd ↦ ?_⟩
        simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i hi ↦ (hfs i hi).2 (mem_univ z) (mem_univ w) hc hd hcd
      simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using hconv_on.convex_epigraph
    have ha_epi : Convex ℝ {q : H × ℝ | (f a q.1 : EReal) ≤ q.2} := by
      simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using hfa.convex_epigraph
    have hcont : Continuous (f a) := hfa.locallyLipschitz.continuous
    have hqual : ∃ x₀ : H, ((∑ i ∈ s, f i x₀ : ℝ) : EReal) ≠ ⊤ ∧ (f a x₀ : EReal) ≠ ⊤ ∧
        ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, (f a w : EReal) ≤ M :=
      ⟨x, EReal.coe_ne_top _, EReal.coe_ne_top _, f a x + 1,
        (hcont.continuousAt.eventually (gt_mem_nhds (lt_add_one (f a x)))).mono fun _ hw ↦
          EReal.coe_le_coe_iff.2 hw.le⟩
    have hadd_fn : (fun z ↦ ((∑ i ∈ insert a s, f i z : ℝ) : EReal)) =
        (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal)) + (fun z ↦ (f a z : EReal)) := by
      ext z; simp [Finset.sum_insert ha, EReal.coe_add, add_comm]
    rw [hadd_fn, TauCeti.subdifferential_innerₗ_add_eq hsum_conv ha_epi
      (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) hqual x,
      ih hfs, Finset.sum_insert ha, add_comm]

/-- **Finite-sum plus indicator subdifferential rule** in a finite-dimensional real Hilbert space:
for nonempty closed convex `X ⊆ H` and convex real-valued functions `f i : H → ℝ` (`i ∈ s`),
`∂((∑ i ∈ s, f i) + charIndicator X)(x) = (∑ i ∈ s, ∂(f i)(x)) + innerLimitingNormalCone X x`. -/
theorem subdifferential_finset_sum_coe_add_charIndicator_eq [FiniteDimensional ℝ H]
    {X : Set H} (hX_ne : X.Nonempty) (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {ι : Type*} (s : Finset ι) {f : ι → H → ℝ}
    (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) (x : H) :
    TauCeti.subdifferential (innerₗ H)
        (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal) + VariationalAnalysis.charIndicator X z) x =
      (∑ i ∈ s, TauCeti.subdifferential (innerₗ H) (fun z ↦ (f i z : EReal)) x) +
        VariationalAnalysis.innerLimitingNormalCone X x := by
  let S : H → ℝ := fun z ↦ ∑ i ∈ s, f i z
  have hS_conv : ConvexOn ℝ Set.univ S := by
    refine ⟨convex_univ, fun z _ w _ c d hc hd hcd ↦ ?_⟩
    simp only [S, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (mem_univ z) (mem_univ w) hc hd hcd
  have hS_epi : Convex ℝ {q : H × ℝ | (S q.1 : EReal) ≤ q.2} := by
    simpa only [Set.mem_univ, true_and, EReal.coe_le_coe_iff] using hS_conv.convex_epigraph
  have hX_epi : Convex ℝ {p : H × ℝ | VariationalAnalysis.charIndicator X p.1 ≤ p.2} :=
    VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hX_conv
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hS_cont : Continuous S := hS_conv.locallyLipschitz.continuous
  have hqual : ∃ z₀ : H, VariationalAnalysis.charIndicator X z₀ ≠ ⊤ ∧ (S z₀ : EReal) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 z₀, (S w : EReal) ≤ M :=
    ⟨x₀, by simp [hx₀], EReal.coe_ne_top _, S x₀ + 1,
      (hS_cont.continuousAt.eventually (gt_mem_nhds (lt_add_one (S x₀)))).mono fun _ hw ↦
        EReal.coe_le_coe_iff.2 hw.le⟩
  have hcomm : (fun z ↦ (S z : EReal) + VariationalAnalysis.charIndicator X z) =
      VariationalAnalysis.charIndicator X + (fun z ↦ (S z : EReal)) := by
    ext z; simp [add_comm]
  rw [show (fun z ↦ ((∑ i ∈ s, f i z : ℝ) : EReal) + VariationalAnalysis.charIndicator X z) =
      fun z ↦ (S z : EReal) + VariationalAnalysis.charIndicator X z from rfl, hcomm,
    TauCeti.subdifferential_innerₗ_add_eq hX_epi hS_epi
      (VariationalAnalysis.charIndicator_ne_bot X) (fun _ ↦ EReal.coe_ne_bot _) hqual x,
    add_comm, subdifferential_charIndicator_eq_innerLimitingNormalCone hX_cl hX_conv x,
    subdifferential_finset_sum_coe_eq s hf x]

/-- **Convex Slater KKT Theorem**: let `X ⊆ H` be closed and convex, `f : H → ℝ` convex, and
`g : Fin d → H → ℝ` convex. If `xStar ∈ X` minimizes `f` on `{x ∈ X | ∀ i, g i x ≤ 0}` and
there exists a Slater point `xSlater ∈ X` with `∀ i, g i xSlater < 0`, then there exist
nonnegative Lagrange multipliers `μ : Fin d → ℝ` satisfying complementary slackness
`μ i * g i xStar = 0`, global Lagrangian optimality on `X`, and the first-order KKT inclusion
`(0 : H) ∈ ∂f(xStar) + (∑ i, μ i • ∂(g i)(xStar)) + innerLimitingNormalCone X xStar`. -/
theorem exists_kkt_convex_slater [FiniteDimensional ℝ H]
    {X : Set H} (hX_cl : IsClosed X) (hX_conv : Convex ℝ X)
    {f : H → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {d : ℕ} {g : Fin d → H → ℝ} (hg : ∀ i : Fin d, ConvexOn ℝ Set.univ (g i))
    {xStar : H} (hxStar : xStar ∈ X) (hxStar_feas : ∀ i : Fin d, g i xStar ≤ 0)
    (hmin : IsMinOn f {x ∈ X | ∀ i : Fin d, g i x ≤ 0} xStar)
    {xSlater : H} (hxSlater : xSlater ∈ X) (hxSlater_lt : ∀ i : Fin d, g i xSlater < 0) :
    ∃ μ : Fin d → ℝ,
      (∀ i, 0 ≤ μ i) ∧
      (∀ i, μ i * g i xStar = 0) ∧
      IsMinOn (fun x ↦ f x + ∑ i, μ i * g i x) X xStar ∧
      (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) xStar +
        (∑ i : Fin d, μ i • TauCeti.subdifferential (innerₗ H) (fun x ↦ (g i x : EReal)) xStar) +
        VariationalAnalysis.innerLimitingNormalCone X xStar := by
  let A : Set (ℝ × (Fin d → ℝ)) :=
    {p | ∃ x ∈ X, f x - f xStar < p.1 ∧ ∀ i, g i x < p.2 i}
  have hA_conv : Convex ℝ A := by
    rintro ⟨r₁, u₁⟩ ⟨x₁, hx₁, hr₁, hu₁⟩ ⟨r₂, u₂⟩ ⟨x₂, hx₂, hr₂, hu₂⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab
      exact ⟨x₂, hx₂, by simpa using hr₂, fun i ↦ by simpa using hu₂ i⟩
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab
      exact ⟨x₁, hx₁, by simpa using hr₁, fun i ↦ by simpa using hu₁ i⟩
    refine ⟨a • x₁ + b • x₂, hX_conv hx₁ hx₂ ha hb hab, ?_, fun i ↦ ?_⟩
    · have hf_comb : f (a • x₁ + b • x₂) ≤ a * f x₁ + b * f x₂ :=
        hf.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      have h1 : a * (f x₁ - f xStar) < a * r₁ := mul_lt_mul_of_pos_left hr₁ ha_pos
      have h2 : b * (f x₂ - f xStar) < b * r₂ := mul_lt_mul_of_pos_left hr₂ hb_pos
      change f (a • x₁ + b • x₂) - f xStar < a * r₁ + b * r₂
      have hstar : a * f xStar + b * f xStar = f xStar := by rw [← add_mul, hab, one_mul]
      linarith
    · have hg_comb : g i (a • x₁ + b • x₂) ≤ a * g i x₁ + b * g i x₂ :=
        (hg i).2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      have h1 : a * g i x₁ < a * u₁ i := mul_lt_mul_of_pos_left (hu₁ i) ha_pos
      have h2 : b * g i x₂ < b * u₂ i := mul_lt_mul_of_pos_left (hu₂ i) hb_pos
      change g i (a • x₁ + b • x₂) < a * u₁ i + b * u₂ i
      linarith
  have hA_open : IsOpen A := by
    have hA_eq : A = ⋃ x ∈ X, (Ioi (f x - f xStar) ×ˢ Set.univ.pi fun i ↦ Ioi (g i x)) := by
      ext ⟨r, u⟩
      simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_pi,
        Set.mem_univ, forall_true_left, exists_prop]
    rw [hA_eq]
    exact isOpen_biUnion fun x _ ↦
      isOpen_Ioi.prod (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)
  have h0_notMem : ((0 : ℝ), (0 : Fin d → ℝ)) ∉ A := by
    rintro ⟨x, hxX, hfx, hgx⟩
    have hfeas : x ∈ {y ∈ X | ∀ i, g i y ≤ 0} := ⟨hxX, fun i ↦ (hgx i).le⟩
    have hmin_x := isMinOn_iff.1 hmin x hfeas
    linarith
  obtain ⟨Λ, hΛ⟩ := geometric_hahn_banach_point_open hA_conv hA_open h0_notMem
  let α : ℝ := Λ (1, 0)
  let β : Fin d → ℝ := fun i ↦ Λ (0, Pi.single i 1)
  have hΛ_eval (r : ℝ) (u : Fin d → ℝ) : Λ (r, u) = α * r + ∑ i, β i * u i := by
    have hu : u = ∑ i : Fin d, u i • Pi.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have hsplit : (r, u) = r • ((1 : ℝ), (0 : Fin d → ℝ)) +
        ∑ i : Fin d, u i • ((0 : ℝ), Pi.single i (1 : ℝ)) := by
      have h1 : (∑ i : Fin d, (u i • ((0 : ℝ), Pi.single i (1 : ℝ)))).1 = 0 := by
        simp [Prod.fst_sum]
      have h2 : (∑ i : Fin d, (u i • ((0 : ℝ), Pi.single i (1 : ℝ)))).2 = u := by
        rw [Prod.snd_sum]
        conv_rhs => rw [hu]
        rfl
      apply Prod.ext
      · rw [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, h1, add_zero]
      · rw [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, h2]
    conv_lhs => rw [hsplit, map_add, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, α, β]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hΛ_pos : ∀ {r : ℝ} {u : Fin d → ℝ}, (r, u) ∈ A → 0 < α * r + ∑ i, β i * u i := by
    intro r u hru
    have h1 := hΛ (r, u) hru
    have h0 : Λ ((0 : ℝ), (0 : Fin d → ℝ)) = 0 := map_zero Λ
    rwa [h0, hΛ_eval] at h1
  have hα_nonneg : 0 ≤ α := by
    by_contra! hα_neg
    let r : ℝ := max (1 : ℝ) (-(∑ i, β i * (g i xStar + 1) + 1) / α + 1)
    have hr_mem : (r, fun i ↦ g i xStar + 1) ∈ A :=
      ⟨xStar, hxStar, by simp only [sub_self, r]; exact lt_max_of_lt_left zero_lt_one,
        fun i ↦ lt_add_one _⟩
    have hpos := hΛ_pos hr_mem
    have hdiv : -(∑ i, β i * (g i xStar + 1) + 1) / α < r :=
      lt_max_of_lt_right (lt_add_one _)
    have hmul : α * r < -(∑ i, β i * (g i xStar + 1) + 1) := by
      have hmul' := mul_lt_mul_of_neg_left hdiv hα_neg
      rwa [mul_div_cancel₀ _ hα_neg.ne] at hmul'
    linarith
  have hβ_nonneg (i : Fin d) : 0 ≤ β i := by
    by_contra! hβ_neg
    let C : ℝ := α * 1 + ∑ j ∈ Finset.univ.erase i, β j * (g j xStar + 1)
    let u_i : ℝ := max (g i xStar + 1) (-(C + 1) / β i + 1)
    let u : Fin d → ℝ := Function.update (fun j ↦ g j xStar + 1) i u_i
    have hu_mem : (1, u) ∈ A := by
      refine ⟨xStar, hxStar, by simp, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj; simp only [u, Function.update_self, u_i]
        exact lt_max_of_lt_left (lt_add_one _)
      · simp [u, Function.update_of_ne hj]
    have hpos := hΛ_pos hu_mem
    have hsum_split : ∑ j, β j * u j =
        β i * u_i + ∑ j ∈ Finset.univ.erase i, β j * (g j xStar + 1) := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ β j * u j) (Finset.mem_univ i)]
      congr 1
      · simp [u]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [u, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hdiv : -(C + 1) / β i < u_i := lt_max_of_lt_right (lt_add_one _)
    have hmul : β i * u_i < -(C + 1) := by
      have hmul' := mul_lt_mul_of_neg_left hdiv hβ_neg
      rwa [mul_div_cancel₀ _ hβ_neg.ne] at hmul'
    linarith [hpos, hsum_split]
  have hlag_nonneg (x : H) (hx : x ∈ X) :
      0 ≤ α * (f x - f xStar) + ∑ i, β i * g i x := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (α + ∑ i, β i + 1)
    have hδ : 0 < δ := div_pos hε (by
      have hsum_nn : 0 ≤ ∑ i, β i := Finset.sum_nonneg fun i _ ↦ hβ_nonneg i
      linarith)
    have hmem : (f x - f xStar + δ, fun i ↦ g i x + δ) ∈ A :=
      ⟨x, hx, lt_add_of_pos_right _ hδ, fun i ↦ lt_add_of_pos_right _ hδ⟩
    have hpos := hΛ_pos hmem
    have hexp : α * (f x - f xStar + δ) + ∑ i, β i * (g i x + δ) =
        (α * (f x - f xStar) + ∑ i, β i * g i x) + δ * (α + ∑ i, β i) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    have hδ_le : δ * (α + ∑ i, β i) ≤ ε := by
      have hden : 0 < α + ∑ i, β i + 1 := by
        have hsum_nn : 0 ≤ ∑ i, β i := Finset.sum_nonneg fun i _ ↦ hβ_nonneg i
        linarith
      calc δ * (α + ∑ i, β i) ≤ δ * (α + ∑ i, β i + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
        _ = ε := div_mul_cancel₀ ε hden.ne'
    linarith
  have hα_pos : 0 < α := by
    refine lt_of_le_of_ne hα_nonneg fun hα0 ↦ ?_
    have hsl := hlag_nonneg xSlater hxSlater
    rw [← hα0, zero_mul, zero_add] at hsl
    have hterm_nonpos (i : Fin d) : β i * g i xSlater ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hβ_nonneg i) (hxSlater_lt i).le
    have hterm_zero (i : Fin d) : β i * g i xSlater = 0 :=
      le_antisymm (hterm_nonpos i) (by
        by_contra! hlt
        have hsum_neg : ∑ j, β j * g j xSlater < 0 :=
          (Finset.sum_lt_sum (fun j _ ↦ hterm_nonpos j)
            ⟨i, Finset.mem_univ i, hlt⟩).trans_eq (by simp)
        linarith)
    have hβ0 (i : Fin d) : β i = 0 :=
      (mul_eq_zero.1 (hterm_zero i)).resolve_right (hxSlater_lt i).ne
    have hmem0 : ((1 : ℝ), fun i ↦ g i xStar + 1) ∈ A :=
      ⟨xStar, hxStar, by simp, fun i ↦ lt_add_one _⟩
    have hpos0 := hΛ_pos hmem0
    simp [← hα0, hβ0] at hpos0
  let μ : Fin d → ℝ := fun i ↦ β i / α
  have hμ_nonneg (i : Fin d) : 0 ≤ μ i := div_nonneg (hβ_nonneg i) hα_pos.le
  have hmin_unscaled (x : H) (hx : x ∈ X) : f xStar ≤ f x + ∑ i, μ i * g i x := by
    have h1 := hlag_nonneg x hx
    have hdiv : 0 ≤ (α * (f x - f xStar) + ∑ i, β i * g i x) / α := div_nonneg h1 hα_pos.le
    rw [add_div, mul_div_cancel_left₀ _ hα_pos.ne', Finset.sum_div] at hdiv
    have hsum_eq : (∑ i, β i * g i x / α) = ∑ i, μ i * g i x :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [μ]; ring
    linarith
  have hcs (i : Fin d) : μ i * g i xStar = 0 := by
    have h0 := hmin_unscaled xStar hxStar
    have hle0 (j : Fin d) : μ j * g j xStar ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg j) (hxStar_feas j)
    exact le_antisymm (hle0 i) (by
      by_contra! hlt
      have hneg : ∑ j, μ j * g j xStar < 0 :=
        (Finset.sum_lt_sum (fun j _ ↦ hle0 j) ⟨i, Finset.mem_univ i, hlt⟩).trans_eq (by simp)
      linarith)
  have hL_min : IsMinOn (fun x ↦ f x + ∑ i, μ i * g i x) X xStar := by
    rw [isMinOn_iff]
    intro x hx
    have hsum_star : ∑ i, μ i * g i xStar = 0 := Finset.sum_eq_zero fun i _ ↦ hcs i
    linarith [hmin_unscaled x hx]
  refine ⟨μ, hμ_nonneg, hcs, hL_min, ?_⟩
  let h_fn : Fin d → H → ℝ := fun i z ↦ μ i * g i z
  have h_sum_opt : (0 : H) ∈ TauCeti.subdifferential (innerₗ H)
      (fun z ↦ ((f z + ∑ i : Fin d, μ i * g i z : ℝ) : EReal) +
        VariationalAnalysis.charIndicator X z) xStar := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨by simp [hxStar], by simp [hxStar], fun z ↦ ?_⟩
    by_cases hz : z ∈ X
    · simp only [hxStar, hz, VariationalAnalysis.charIndicator_of_mem, add_zero,
        innerₗ_apply_apply, inner_zero_right]
      exact EReal.coe_le_coe_iff.2 (by simpa using isMinOn_iff.1 hL_min z hz)
    · simp [hz]
  have hh_conv : ∀ i : Fin d, ConvexOn ℝ Set.univ (h_fn i) := fun i ↦ (hg i).smul (hμ_nonneg i)
  have hopt_sum : (0 : H) ∈ TauCeti.subdifferential (innerₗ H)
      (fun z ↦ ((∑ b : Option (Fin d), Option.elim b (f z) (fun i ↦ h_fn i z) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator X z) xStar := by
    convert h_sum_opt using 2
    ext z
    simp [Fintype.sum_option, h_fn]
  have hopt_conv : ∀ b ∈ (Finset.univ : Finset (Option (Fin d))),
      ConvexOn ℝ Set.univ (fun z ↦ Option.elim b (f z) (fun i ↦ h_fn i z)) := by
    rintro (_ | i) _
    · exact hf
    · exact hh_conv i
  rw [subdifferential_finset_sum_coe_add_charIndicator_eq ⟨xStar, hxStar⟩ hX_cl hX_conv
    Finset.univ hopt_conv xStar, Fintype.sum_option] at hopt_sum
  simp only [Option.elim_none, Option.elim_some] at hopt_sum
  have hsum_eq :
      (∑ i : Fin d, TauCeti.subdifferential (innerₗ H) (fun z ↦ (h_fn i z : EReal)) xStar) =
      ∑ i : Fin d, μ i • TauCeti.subdifferential (innerₗ H) (fun z ↦ (g i z : EReal)) xStar :=
    Finset.sum_congr rfl fun i _ ↦ subdifferential_smul_coe_eq_of_nonneg (hg i) (hμ_nonneg i) xStar
  rwa [hsum_eq] at hopt_sum

end FiniteSumAndSlaterKKT

/-! ### Standard Convex Proximal Bundle Convergence (Correa–Lemaréchal 1993) -/

section CorreaLemarechal

private lemma convexOn_tangent_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f₀ : H → ℝ} (hf₀_cd : ContDiff ℝ 1 f₀)
    (hf₀_conv : ConvexOn ℝ Set.univ f₀) (y z : H) :
    f₀ y + ⟪gradient f₀ y, z - y⟫_ℝ ≤ f₀ z := by
  have hdiff : DifferentiableAt ℝ f₀ y := (hf₀_cd.differentiable one_ne_zero).differentiableAt
  linarith [hf₀_conv.inner_gradient_sub_le hdiff z]

private lemma tendsto_zero_of_le_mul_add_tendsto_zero {v ε : ℕ → ℝ} {κ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hv : ∀ k, 0 ≤ v k)
    (hrec : ∀ k, v (k + 1) ≤ κ * v k + ε k) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let η : ℝ := (1 - κ) * δ / 2
  have hη : 0 < η := div_pos (mul_pos (sub_pos.2 hκ1) hδ) two_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hε η hη)
  have hε_bound : ∀ k ≥ N, ε k < η := fun k hk ↦ by
    have hk_abs := hN k hk
    rw [Real.dist_eq, sub_zero, abs_lt] at hk_abs
    exact hk_abs.2
  have hpow : Tendsto (fun m : ℕ ↦ κ ^ m * v N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const (v N)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hpow (δ / 2) (half_pos hδ))
  have hgeom (m : ℕ) : v (N + m) ≤ κ ^ m * v N + δ / 2 := by
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ m ih =>
      have hstep := hrec (N + m)
      have hε_m : ε (N + m) ≤ η := (hε_bound (N + m) (Nat.le_add_right N m)).le
      have hmul : κ * v (N + m) ≤ κ * (κ ^ m * v N + δ / 2) := mul_le_mul_of_nonneg_left ih hκ0
      have hpow_eq : κ * (κ ^ m * v N) = κ ^ (m + 1) * v N := by rw [pow_succ']; ring
      have htail : κ * (δ / 2) + η = δ / 2 := by dsimp [η]; ring
      rw [← Nat.add_assoc]
      linarith
  refine eventually_atTop.2 ⟨N + M, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N M) hk)
  have hm : M ≤ m := by omega
  have hkm := hM m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hκ0 m) (hv N))] at hkm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hv (N + m))]
  linarith [hgeom m]

private lemma tendsto_anti_bddBelow {t : ℕ → ℝ} (hanti : ∀ k, t (k + 1) ≤ t k)
    {t_min : ℝ} (hbd : ∀ k, t_min ≤ t k) :
    ∃ tStar : ℝ, Tendsto t atTop (𝓝 tStar) := by
  have hmono : Antitone t := antitone_nat_of_succ_le hanti
  exact ⟨sInf (Set.range t), tendsto_atTop_ciInf hmono ⟨t_min, by rintro _ ⟨k, rfl⟩; exact hbd k⟩⟩

/-- **Correa–Lemaréchal (1993) Convex Proximal Bundle Convergence Theorem**:
given convex `X ⊆ H` in a finite-dimensional real Hilbert space, `C¹` convex `f₀ : H → ℝ`,
convex `w : H → ℝ`, stability center `xHat ∈ X`, null-step parameter `κ ∈ (0, 1)`,
bounded nonincreasing step sizes `0 < t_min ≤ t (k + 1) ≤ t k ≤ t_max`, lower models
`w xHat + ⟪sHat, · - xHat⟫ ≤ m_k ≤ w` satisfying the exact-and-aggregate cut lower bound and the
proximal master optimality condition at `x (k + 1) ∈ X`, if the Armijo descent test fails at
every step `k`, then:
1. `v k ≥ (t k)⁻¹ * ‖x (k + 1) - xHat‖ ^ 2` for all `k`;
2. `v k → 0` and `x (k + 1) → xHat`;
3. `xHat` globally minimizes `f₀ + w` on `X`. -/
theorem correa_lemarechal_bundle_convergence {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {X : Set H} (hX_conv : Convex ℝ X)
    {f₀ w : H → ℝ} (hf₀_cd : ContDiff ℝ 1 f₀) (hf₀_conv : ConvexOn ℝ Set.univ f₀)
    (hw_conv : ConvexOn ℝ Set.univ w)
    {xHat sHat : H} (hxHat : xHat ∈ X)
    {κ t_min t_max : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) (ht_min : 0 < t_min)
    {x : ℕ → H} {m : ℕ → H → ℝ} {s_w s_m : ℕ → H} {t : ℕ → ℝ}
    (ht_bd : ∀ k, t_min ≤ t k ∧ t k ≤ t_max)
    (ht_anti : ∀ k, t (k + 1) ≤ t k)
    (hm_upper : ∀ k z, m k z ≤ w z)
    (hm_lower : ∀ k z, w xHat + ⟪sHat, z - xHat⟫_ℝ ≤ m k z)
    (hx_mem : ∀ k, x (k + 1) ∈ X)
    (hsw : ∀ k,
      s_w (k + 1) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (w z : EReal)) (x (k + 1)))
    (hsm : ∀ k,
      s_m (k + 1) ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (m k z : EReal)) (x (k + 1)))
    (hm_update : ∀ k z,
      max (w (x (k + 1)) + ⟪s_w (k + 1), z - x (k + 1)⟫_ℝ)
        (m k (x (k + 1)) + ⟪s_m (k + 1), z - x (k + 1)⟫_ℝ) ≤ m (k + 1) z)
    (hmaster : ∀ k, -(gradient f₀ (x (k + 1)) + s_m (k + 1) + (t k)⁻¹ • (x (k + 1) - xHat)) ∈
      VariationalAnalysis.innerLimitingNormalCone X (x (k + 1)))
    (hnull : ∀ k,
      f₀ xHat + w xHat - κ * (f₀ xHat + w xHat - (f₀ (x (k + 1)) + m k (x (k + 1)))) <
        f₀ (x (k + 1)) + w (x (k + 1))) :
    let v : ℕ → ℝ := fun k ↦ f₀ xHat + w xHat - (f₀ (x (k + 1)) + m k (x (k + 1)))
    (∀ k, (t k)⁻¹ * ‖x (k + 1) - xHat‖ ^ 2 ≤ v k) ∧
      Tendsto v atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xHat) ∧
      IsMinOn (fun z ↦ f₀ z + w z) X xHat := by
  intro v
  let y : ℕ → H := fun k ↦ x (k + 1)
  let g : ℕ → H := fun k ↦ (t k)⁻¹ • (xHat - y k)
  let e : ℕ → ℝ := fun k ↦ v k - t k * ‖g k‖ ^ 2
  have ht_pos (k : ℕ) : 0 < t k := lt_of_lt_of_le ht_min (ht_bd k).1
  have hm_exact (k : ℕ) : m k xHat = w xHat := by
    have h1 := hm_lower k xHat
    rw [sub_self, inner_zero_right, add_zero] at h1
    exact le_antisymm (hm_upper k xHat) h1
  have hg_inner (k : ℕ) : ⟪g k, xHat - y k⟫_ℝ = t k * ‖g k‖ ^ 2 := by
    dsimp [g]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le), mul_pow]
    field_simp [(ht_pos k).ne']
  have htg_sq (k : ℕ) : t k * ‖g k‖ ^ 2 = (t k)⁻¹ * ‖y k - xHat‖ ^ 2 := by
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (ht_pos k).le), mul_pow, norm_sub_rev]
    field_simp [(ht_pos k).ne']
  have hmaster_ineq (k : ℕ) {z : H} (hz : z ∈ X) :
      ⟪g k, z - y k⟫_ℝ ≤ ⟪gradient f₀ (y k) + s_m (k + 1), z - y k⟫_ℝ := by
    have hnorm := hmaster k
    rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      (hX_conv.isNormallyRegularAt (hx_mem k)).2,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hX_conv (hx_mem k)] at hnorm
    have h0 : ⟪-(gradient f₀ (y k) + s_m (k + 1) + (t k)⁻¹ • (y k - xHat)), z - y k⟫_ℝ ≤ 0 :=
      hnorm z hz
    have heq2 : -(gradient f₀ (y k) + s_m (k + 1) + (t k)⁻¹ • (y k - xHat)) =
        g k - (gradient f₀ (y k) + s_m (k + 1)) := by
      dsimp [g, y]
      rw [show xHat - x (k + 1) = -(x (k + 1) - xHat) by abel, smul_neg]
      abel
    rw [heq2, inner_sub_left] at h0
    linarith
  have hminor_m (k : ℕ) {z : H} (hz : z ∈ X) :
      f₀ (y k) + m k (y k) + ⟪g k, z - y k⟫_ℝ ≤ f₀ z + m k z := by
    have hf₀_tan := convexOn_tangent_le hf₀_cd hf₀_conv (y k) z
    have hm_tan := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) (m k)).1 (hsm k) z
    rw [innerₗ_apply_apply, real_inner_comm] at hm_tan
    have hinner := hmaster_ineq k hz
    rw [inner_add_left] at hinner
    dsimp [y] at hf₀_tan hinner ⊢
    linarith
  have he_nonneg (k : ℕ) : 0 ≤ e k := by
    have h1 := hminor_m k hxHat
    rw [hm_exact k, hg_inner k] at h1
    dsimp [e, v, y]
    linarith
  have hv_ge (k : ℕ) : (t k)⁻¹ * ‖y k - xHat‖ ^ 2 ≤ v k := by
    have he0 := he_nonneg k
    dsimp [e] at he0
    linarith [htg_sq k]
  have hminor_shifted (k : ℕ) {z : H} (hz : z ∈ X) :
      f₀ xHat + w xHat - e k + ⟪g k, z - xHat⟫_ℝ ≤ f₀ z + m k z := by
    have h1 := hminor_m k hz
    have hsplit : z - y k = (z - xHat) + (xHat - y k) := by abel
    rw [hsplit, inner_add_right, hg_inner k] at h1
    dsimp [e, v, y] at h1 ⊢
    linarith
  have hv_succ_le (k : ℕ) : v (k + 1) ≤ e k + t (k + 1) * ⟪g k, g (k + 1)⟫_ℝ := by
    have hf₀_tan := convexOn_tangent_le hf₀_cd hf₀_conv (y k) (y (k + 1))
    have hm_agg := (le_max_right _ _).trans (hm_update k (y (k + 1)))
    have hinner := hmaster_ineq k (hx_mem (k + 1))
    rw [inner_add_left] at hinner
    have h1 : f₀ (y k) + m k (y k) + ⟪g k, y (k + 1) - y k⟫_ℝ ≤
        f₀ (y (k + 1)) + m (k + 1) (y (k + 1)) := by
      dsimp [y] at hf₀_tan hm_agg hinner ⊢; linarith
    have hsplit : y (k + 1) - y k = (y (k + 1) - xHat) + (xHat - y k) := by abel
    have hnext : y (k + 1) - xHat = -(t (k + 1) • g (k + 1)) := by
      dsimp [g]; rw [smul_smul, mul_inv_cancel₀ (ht_pos (k + 1)).ne', one_smul, neg_sub]
    rw [hsplit, inner_add_right, hg_inner k, hnext, inner_neg_right, inner_smul_right] at h1
    dsimp [e, v, y] at h1 ⊢
    linarith
  let Φ : ℕ → ℝ := fun k ↦ t k * e k + (1 / 2 : ℝ) * t k ^ 2 * ‖g k‖ ^ 2
  have hΦ_nonneg (k : ℕ) : 0 ≤ Φ k :=
    add_nonneg (mul_nonneg (ht_pos k).le (he_nonneg k)) (by positivity)
  have hΦ_step (k : ℕ) :
      Φ (k + 1) ≤ Φ k - (1 / 2 : ℝ) * t (k + 1) ^ 2 * ‖g (k + 1) - g k‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hv_succ_le k) (ht_pos (k + 1)).le
    have hΦ_succ_eq : Φ (k + 1) =
        t (k + 1) * v (k + 1) - (1 / 2 : ℝ) * t (k + 1) ^ 2 * ‖g (k + 1)‖ ^ 2 := by
      dsimp [Φ, e]; ring
    have hnorm_diff : ‖g (k + 1) - g k‖ ^ 2 =
        ‖g (k + 1)‖ ^ 2 - 2 * ⟪g k, g (k + 1)⟫_ℝ + ‖g k‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    have hmono_e : t (k + 1) * e k ≤ t k * e k :=
      mul_le_mul_of_nonneg_right (ht_anti k) (he_nonneg k)
    have hmono_g : (1 / 2 : ℝ) * t (k + 1) ^ 2 * ‖g k‖ ^ 2 ≤ (1 / 2 : ℝ) * t k ^ 2 * ‖g k‖ ^ 2 := by
      have hsq : t (k + 1) ^ 2 ≤ t k ^ 2 :=
        pow_le_pow_left₀ (ht_pos (k + 1)).le (ht_anti k) 2
      have hnn : 0 ≤ (1 / 2 : ℝ) * ‖g k‖ ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right hsq hnn]
    rw [hΦ_succ_eq]
    dsimp [Φ]
    nlinarith [h1, hnorm_diff, hmono_e, hmono_g]
  have hΦ_anti (k : ℕ) : Φ (k + 1) ≤ Φ k := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * t (k + 1) ^ 2 * ‖g (k + 1) - g k‖ ^ 2 := by positivity
    linarith [hΦ_step k]
  have hΦ_le0 (k : ℕ) : Φ k ≤ Φ 0 := (antitone_nat_of_succ_le hΦ_anti) (Nat.zero_le k)
  have hg_bdd : Bornology.IsBounded (Set.range g) := by
    let R_g : ℝ := Real.sqrt (2 * Φ 0 / t_min ^ 2)
    refine (Metric.isBounded_closedBall (x := (0 : H)) (r := R_g)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq_le : ‖g k‖ ^ 2 ≤ 2 * Φ 0 / t_min ^ 2 := by
      have h1 : (1 / 2 : ℝ) * t_min ^ 2 * ‖g k‖ ^ 2 ≤ (1 / 2 : ℝ) * t k ^ 2 * ‖g k‖ ^ 2 := by
        have hsq : t_min ^ 2 ≤ t k ^ 2 := pow_le_pow_left₀ ht_min.le (ht_bd k).1 2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg _)
      have h2 : (1 / 2 : ℝ) * t k ^ 2 * ‖g k‖ ^ 2 ≤ Φ k := by
        have hnn : 0 ≤ t k * e k := mul_nonneg (ht_pos k).le (he_nonneg k)
        dsimp [Φ]; linarith
      have h3 : t_min ^ 2 * ‖g k‖ ^ 2 ≤ 2 * Φ 0 := by linarith [hΦ_le0 k]
      rwa [le_div_iff₀ (sq_pos_of_pos ht_min), mul_comm]
    exact Real.le_sqrt_of_sq_le hsq_le
  have hy_bdd : Bornology.IsBounded (Set.range y) := by
    obtain ⟨R_g, hR_g⟩ := hg_bdd.subset_closedBall (0 : H)
    refine (Metric.isBounded_closedBall (x := xHat) (r := t_max * max R_g 0)).subset ?_
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hy_eq : y k - xHat = -(t k • g k) := by
      dsimp [g]; rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, neg_sub]
    have hgk_norm : ‖g k‖ ≤ max R_g 0 := by
      have hmem := hR_g ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact hmem.trans (le_max_left R_g 0)
    rw [hy_eq, norm_neg, norm_smul, Real.norm_of_nonneg (ht_pos k).le]
    exact mul_le_mul (ht_bd k).2 hgk_norm (norm_nonneg _)
      ((le_trans ht_min.le (ht_bd k).1).trans (ht_bd k).2)
  have hgrad_cont : Continuous (gradient f₀) := by
    have hfd : Continuous (fderiv ℝ f₀) := hf₀_cd.continuous_fderiv one_ne_zero
    have heq : gradient f₀ = fun z ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f₀ z) := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp hfd
  have hC_compact : IsCompact (closure (Set.range y)) := hy_bdd.isCompact_closure
  obtain ⟨Mg, hMg⟩ := hC_compact.bddAbove_image hgrad_cont.norm.continuousOn
  obtain ⟨Mw, _, hMw⟩ := exists_norm_le_of_mem_subdifferential_of_isBounded hw_conv hy_bdd
  let M : ℝ := max Mg 0 + Mw
  have hcomb_bd (k : ℕ) : ‖gradient f₀ (y k) + s_w (k + 1)‖ ≤ M := by
    have hgrad_le : ‖gradient f₀ (y k)‖ ≤ max Mg 0 :=
      (hMg ⟨y k, subset_closure ⟨k, rfl⟩, rfl⟩).trans (le_max_left _ 0)
    have hsw_le : ‖s_w (k + 1)‖ ≤ Mw := hMw (y k) ⟨k, rfl⟩ (s_w (k + 1)) (hsw k)
    exact (norm_add_le _ _).trans (add_le_add hgrad_le hsw_le)
  have hΦ_lim : ∃ ΦStar : ℝ, Tendsto Φ atTop (𝓝 ΦStar) := tendsto_anti_bddBelow hΦ_anti hΦ_nonneg
  obtain ⟨ΦStar, hΦ_tend⟩ := hΦ_lim
  have hg_diff_lim : Tendsto (fun k ↦ ‖g (k + 1) - g k‖) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun k ↦ ‖g (k + 1) - g k‖ ^ 2) atTop (𝓝 0) := by
      have hdiff_lim : Tendsto (fun k ↦ Φ k - Φ (k + 1)) atTop (𝓝 (ΦStar - ΦStar)) :=
        hΦ_tend.sub (hΦ_tend.comp (tendsto_add_atTop_nat 1))
      rw [sub_self] at hdiff_lim
      have hmul_lim : Tendsto (fun k ↦ 2 / t_min ^ 2 * (Φ k - Φ (k + 1))) atTop (𝓝 0) := by
        simpa using hdiff_lim.const_mul (2 / t_min ^ 2)
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hmul_lim
      have hstep := hΦ_step k
      have h1 : (1 / 2 : ℝ) * t_min ^ 2 * ‖g (k + 1) - g k‖ ^ 2 ≤
          (1 / 2 : ℝ) * t (k + 1) ^ 2 * ‖g (k + 1) - g k‖ ^ 2 := by
        have hsq : t_min ^ 2 ≤ t (k + 1) ^ 2 := pow_le_pow_left₀ ht_min.le (ht_bd (k + 1)).1 2
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by norm_num)) (sq_nonneg _)
      rw [div_mul_eq_mul_div, le_div_iff₀' (sq_pos_of_pos ht_min)]
      linarith
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
  obtain ⟨tStar, ht_tend⟩ := tendsto_anti_bddBelow ht_anti (fun k ↦ (ht_bd k).1)
  have ht_diff_lim : Tendsto (fun k ↦ t k - t (k + 1)) atTop (𝓝 0) := by
    simpa [sub_self] using ht_tend.sub (ht_tend.comp (tendsto_add_atTop_nat 1))
  obtain ⟨Rg', hRg'⟩ := hg_bdd.subset_closedBall (0 : H)
  have hy_diff_lim : Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) := by
    have hbound (k : ℕ) :
        ‖y (k + 1) - y k‖ ≤ t_max * ‖g (k + 1) - g k‖ + (t k - t (k + 1)) * max Rg' 0 := by
      have hy_eq : y (k + 1) - y k =
          -(t (k + 1) • (g (k + 1) - g k)) + (t k - t (k + 1)) • g k := by
        have hy1 : y (k + 1) - xHat = -(t (k + 1) • g (k + 1)) := by
          dsimp [g]; rw [smul_smul, mul_inv_cancel₀ (ht_pos (k + 1)).ne', one_smul, neg_sub]
        have hy0 : y k - xHat = -(t k • g k) := by
          dsimp [g]; rw [smul_smul, mul_inv_cancel₀ (ht_pos k).ne', one_smul, neg_sub]
        rw [show y (k + 1) - y k = (y (k + 1) - xHat) - (y k - xHat) by abel, hy1, hy0,
          sub_smul, smul_sub]
        abel
      have hgk_le : ‖g k‖ ≤ max Rg' 0 := by
        have hm := hRg' ⟨k, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hm
        exact hm.trans (le_max_left Rg' 0)
      rw [hy_eq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg, norm_smul, Real.norm_of_nonneg (ht_pos (k + 1)).le]
        exact mul_le_mul_of_nonneg_right (ht_bd (k + 1)).2 (norm_nonneg _)
      · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (ht_anti k))]
        exact mul_le_mul_of_nonneg_left hgk_le (sub_nonneg.2 (ht_anti k))
    have hlim_rhs : Tendsto (fun k ↦ t_max * ‖g (k + 1) - g k‖ + (t k - t (k + 1)) * max Rg' 0)
        atTop (𝓝 0) := by
      simpa using (hg_diff_lim.const_mul t_max).add (ht_diff_lim.mul_const (max Rg' 0))
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim_rhs
  have hv_null_rec (k : ℕ) : v (k + 1) ≤ κ * v k + M * ‖y (k + 1) - y k‖ := by
    have hf₀_tan := convexOn_tangent_le hf₀_cd hf₀_conv (y k) (y (k + 1))
    have hm_exact_cut := (le_max_left _ _).trans (hm_update k (y (k + 1)))
    have hnull_k := hnull k
    have hinner_bd : -⟪gradient f₀ (y k) + s_w (k + 1), y (k + 1) - y k⟫_ℝ ≤
        M * ‖y (k + 1) - y k‖ :=
      calc -⟪gradient f₀ (y k) + s_w (k + 1), y (k + 1) - y k⟫_ℝ
          ≤ ‖gradient f₀ (y k) + s_w (k + 1)‖ * ‖y (k + 1) - y k‖ := by
            simpa [Real.norm_eq_abs] using
              (neg_le_abs _).trans (abs_real_inner_le_norm _ (y (k + 1) - y k))
        _ ≤ M * ‖y (k + 1) - y k‖ := mul_le_mul_of_nonneg_right (hcomb_bd k) (norm_nonneg _)
    rw [inner_add_left] at hinner_bd
    dsimp [v, y] at hnull_k hf₀_tan hm_exact_cut ⊢
    linarith
  have hv_nonneg (k : ℕ) : 0 ≤ v k :=
    le_trans (mul_nonneg (inv_nonneg.2 (ht_pos k).le) (sq_nonneg _)) (hv_ge k)
  have hv_lim : Tendsto v atTop (𝓝 0) :=
    tendsto_zero_of_le_mul_add_tendsto_zero hκ0.le hκ1 hv_nonneg hv_null_rec
      (by simpa using hy_diff_lim.const_mul M)
  have hy_lim : Tendsto y atTop (𝓝 xHat) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hsq_lim : Tendsto (fun k ↦ ‖y k - xHat‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (by simpa using hv_lim.const_mul t_max)
      have h1 := hv_ge k
      have ht_max_pos : 0 < t_max := lt_of_lt_of_le (ht_pos k) (ht_bd k).2
      have h2 : (t_max)⁻¹ * ‖y k - xHat‖ ^ 2 ≤ (t k)⁻¹ * ‖y k - xHat‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (ht_pos k) (ht_bd k).2) (sq_nonneg _)
      have hmul := mul_le_mul_of_nonneg_left (h2.trans h1) ht_max_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ ht_max_pos.ne', one_mul] at hmul
    simpa [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
  have he_lim : Tendsto e atTop (𝓝 0) :=
    squeeze_zero he_nonneg
      (fun k ↦ by dsimp [e]; linarith [mul_nonneg (ht_pos k).le (sq_nonneg ‖g k‖)]) hv_lim
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_lim : Tendsto (fun k ↦ ‖g k‖) atTop (𝓝 0) := by
      have hsq_lim : Tendsto (fun k ↦ ‖g k‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
          (by simpa using hv_lim.const_mul t_min⁻¹)
        have h1 : t_min * ‖g k‖ ^ 2 ≤ t k * ‖g k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (ht_bd k).1 (sq_nonneg _)
        have h2 : t_min * ‖g k‖ ^ 2 ≤ v k := by
          have he0 := he_nonneg k; dsimp [e] at he0; linarith
        have hmul := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ht_min.le)
        rwa [← mul_assoc, inv_mul_cancel₀ ht_min.ne', one_mul] at hmul
      simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
    simpa [sub_zero] using hnorm_lim
  have hmin : IsMinOn (fun z ↦ f₀ z + w z) X xHat := by
    rw [isMinOn_iff]
    intro z hz
    have h_ineq (k : ℕ) : f₀ xHat + w xHat - e k + ⟪g k, z - xHat⟫_ℝ ≤ f₀ z + w z :=
      (hminor_shifted k hz).trans (add_le_add_right (hm_upper k z) (f₀ z) |>.trans_eq (by ring))
    have hlim_lhs : Tendsto (fun k ↦ f₀ xHat + w xHat - e k + ⟪g k, z - xHat⟫_ℝ) atTop
        (𝓝 (f₀ xHat + w xHat - 0 + ⟪(0 : H), z - xHat⟫_ℝ)) :=
      (tendsto_const_nhds.sub he_lim).add (hg_lim.inner tendsto_const_nhds)
    have hres := le_of_tendsto hlim_lhs (Eventually.of_forall h_ineq)
    simpa using hres
  exact ⟨hv_ge, hv_lim, hy_lim, hmin⟩

end CorreaLemarechal

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma convexOn_affine (a b : ℝ) : ConvexOn ℝ Set.univ (fun z : ℝ ↦ a * z + b) :=
  ⟨convex_univ, fun _ _ _ _ c d _ _ hcd ↦ by
    simp only [smul_eq_mul]
    have hb : (c + d) * b = b := by rw [hcd, one_mul]
    linarith⟩

private lemma convexOn_ite_nonneg_sq :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ if 0 ≤ z then z ^ 2 else 0) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq_eq (z : ℝ) : (max z 0) ^ 2 = if 0 ≤ z then z ^ 2 else 0 := by
    split_ifs with hz
    · simp [max_eq_left hz]
    · push Not at hz; simp [max_eq_right hz.le]
  by_cases huv : 0 ≤ a * u + b * v
  · rw [ite_eq_left huv]
    have hl : a * u + b * v ≤ a * max u 0 + b * max v 0 :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left u 0) ha)
        (mul_le_mul_of_nonneg_left (le_max_left v 0) hb)
    have h1 : (a * u + b * v) ^ 2 ≤ (a * max u 0 + b * max v 0) ^ 2 := pow_le_pow_left₀ huv hl 2
    have h2 : (a * max u 0 + b * max v 0) ^ 2 ≤ a * (max u 0) ^ 2 + b * (max v 0) ^ 2 := by
      have hdiff : a * (max u 0) ^ 2 + b * (max v 0) ^ 2 - (a * max u 0 + b * max v 0) ^ 2 =
          a * b * (max u 0 - max v 0) ^ 2 := by
        linear_combination (a * (max u 0) ^ 2 + b * (max v 0) ^ 2) * hab.symm
      nlinarith [mul_nonneg ha hb, sq_nonneg (max u 0 - max v 0)]
    rw [← hsq_eq u, ← hsq_eq v]
    exact h1.trans h2
  · rw [ite_eq_right huv]
    exact add_nonneg (mul_nonneg ha (by split_ifs <;> positivity))
      (mul_nonneg hb (by split_ifs <;> positivity))

private lemma convexOn_ite_nonpos_sq :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ if z ≤ 0 then z ^ 2 else 0) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hconv := convexOn_ite_nonneg_sq.2 (mem_univ (-u)) (mem_univ (-v)) ha hb hab
  have heq (z : ℝ) : (if 0 ≤ -z then (-z) ^ 2 else (0 : ℝ)) = if z ≤ 0 then z ^ 2 else 0 := by
    by_cases hz : z ≤ 0 <;> simp [hz]
  have h1 : -(a * u + b * v) = a * -u + b * -v := by ring
  simpa only [smul_eq_mul, heq, ← h1] using hconv

/-- Positive Slater KKT witness on `ℝ`: minimizing `x` on `{x ∈ [ -2, ∞ ) | -x - 1 ≤ 0}` gives
minimizer `xStar = -1`, Slater point `xSlater = 0`, and unique multiplier `μ 0 = 1`. -/
private theorem exists_kkt_convex_slater_witness :
    ∃ (X : Set ℝ) (f : ℝ → ℝ) (g : Fin 1 → ℝ → ℝ) (xStar xSlater : ℝ) (μ : Fin 1 → ℝ),
      IsClosed X ∧ Convex ℝ X ∧ ConvexOn ℝ Set.univ f ∧ (∀ i, ConvexOn ℝ Set.univ (g i)) ∧
      xStar ∈ X ∧ (∀ i, g i xStar ≤ 0) ∧ IsMinOn f {x ∈ X | ∀ i, g i x ≤ 0} xStar ∧
      xSlater ∈ X ∧ (∀ i, g i xSlater < 0) ∧
      (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * g i xStar = 0) ∧
      IsMinOn (fun x ↦ f x + ∑ i, μ i * g i x) X xStar ∧ 0 < μ 0 := by
  let X : Set ℝ := Set.Ici (-2 : ℝ)
  let f : ℝ → ℝ := id
  let g : Fin 1 → ℝ → ℝ := fun _ x ↦ -x - 1
  have hX_cl : IsClosed X := isClosed_Ici
  have hX_conv : Convex ℝ X := convex_Ici (-2)
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_id convex_univ
  have hg_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (g i) := fun _ ↦ by
    simpa [g, sub_eq_add_neg] using convexOn_affine (-1) (-1)
  have hmin : IsMinOn f {x ∈ X | ∀ i, g i x ≤ 0} (-1) := by
    rw [isMinOn_iff]; intro x ⟨_, hgx⟩
    have h0 := hgx 0; dsimp [g] at h0; change (-1 : ℝ) ≤ x; linarith
  obtain ⟨μ, hμ_nn, hcs, hL_min, _⟩ := exists_kkt_convex_slater hX_cl hX_conv hf_conv hg_conv
    (xStar := -1) (by simp [X]) (fun _ ↦ by simp [g]) hmin
    (xSlater := 0) (by simp [X]) (fun _ ↦ by simp [g])
  refine ⟨X, f, g, -1, 0, μ, hX_cl, hX_conv, hf_conv, hg_conv, by simp [X],
    fun _ ↦ by simp [g], hmin, by simp [X], fun _ ↦ by simp [g], hμ_nn, hcs, hL_min, ?_⟩
  have h2 := isMinOn_iff.1 hL_min (-2) (by simp [X])
  simp only [Fin.sum_univ_one, f, g, id_eq] at h2
  linarith

/-- Sharpness witness for Slater's condition on `ℝ`: minimizing `f(x) = x` subject to
`g 0 x = x ^ 2 ≤ 0` has unique feasible minimizer `xStar = 0`, fails Slater's condition, and admits
no nonnegative KKT multiplier `μ : Fin 1 → ℝ` making `0` minimize `f(x) + μ 0 * x ^ 2`. -/
private theorem exists_not_kkt_without_slater_witness :
    ∃ (X : Set ℝ) (f : ℝ → ℝ) (g : Fin 1 → ℝ → ℝ) (xStar : ℝ),
      IsClosed X ∧ Convex ℝ X ∧ ConvexOn ℝ Set.univ f ∧ (∀ i, ConvexOn ℝ Set.univ (g i)) ∧
      xStar ∈ X ∧ (∀ i, g i xStar ≤ 0) ∧ IsMinOn f {x ∈ X | ∀ i, g i x ≤ 0} xStar ∧
      ¬ (∃ xSlater ∈ X, ∀ i, g i xSlater < 0) ∧
      ¬ ∃ μ : Fin 1 → ℝ, (∀ i, 0 ≤ μ i) ∧ IsMinOn (fun x ↦ f x + ∑ i, μ i * g i x) X xStar := by
  let f : ℝ → ℝ := id
  let g : Fin 1 → ℝ → ℝ := fun _ x ↦ x ^ 2
  have hg_conv : ∀ i : Fin 1, ConvexOn ℝ Set.univ (g i) := fun _ ↦ by
    simpa [g] using
      (Even.convexOn_pow (by decide : Even 2) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2))
  refine ⟨Set.univ, f, g, 0, isClosed_univ, convex_univ, convexOn_id convex_univ, hg_conv,
    mem_univ 0, fun _ ↦ by simp [g], ?_, ?_, ?_⟩
  · rw [isMinOn_iff]; intro x ⟨_, hgx⟩
    have hx0 : x = 0 := sq_eq_zero_iff.1 (le_antisymm (hgx 0) (sq_nonneg x))
    simp [f, hx0]
  · rintro ⟨x, _, hlt⟩; linarith [hlt 0, sq_nonneg x]
  · rintro ⟨μ, hμ, hmin⟩
    let δ : ℝ := -(1 / (2 * (μ 0 + 1)))
    have h0 := isMinOn_iff.1 hmin δ (mem_univ δ)
    simp only [Fin.sum_univ_one, f, g, id_eq, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero] at h0
    have hpos : 0 < μ 0 + 1 := by linarith [hμ 0]
    have hval : δ + μ 0 * δ ^ 2 < 0 := by
      dsimp [δ]
      have hcomb : -(1 / (2 * (μ 0 + 1))) + μ 0 * (-(1 / (2 * (μ 0 + 1)))) ^ 2 =
          (-2 * (μ 0 + 1) + μ 0) / (4 * (μ 0 + 1) ^ 2) := by field_simp; ring
      rw [hcomb]; exact div_neg_of_neg_of_pos (by linarith [hμ 0]) (by positivity)
    linarith

private noncomputable def bundleCutSeq : ℕ → ℝ
  | 0 => 1 / 2
  | k + 1 => (bundleCutSeq k) ^ 2 / (2 * bundleCutSeq k + 1)

private lemma bundleCutSeq_pos (k : ℕ) : 0 < bundleCutSeq k := by
  induction k with
  | zero => norm_num [bundleCutSeq]
  | succ k ih => rw [bundleCutSeq]; exact div_pos (sq_pos_of_pos ih) (by linarith)

private lemma bundleCutSeq_le_half (k : ℕ) : bundleCutSeq k ≤ 1 / 2 := by
  induction k with
  | zero => norm_num [bundleCutSeq]
  | succ k _ =>
    rw [bundleCutSeq]; have hpos := bundleCutSeq_pos k
    rw [div_le_iff₀ (by linarith)]; nlinarith

/-- Non-degenerate Correa–Lemaréchal null-step bundle witness on `ℝ`:
for `w(z) = if 0 ≤ z then z ^ 2 else -z`, `f₀ = 0`, `X = ℝ`, `xHat = 0`, `sHat = -1`, `t_k = 1`,
`κ = 1/2`, and two-piece models `m_k(z) = max (-z) (2 b_k z - b_k ^ 2)` with `b₀ = 1/2` and
`b_{k+1} = b_k ^ 2 / (2 b_k + 1)`, every Correa–Lemaréchal null-step hypothesis holds with
strictly positive `v_k = b_{k+1} > 0`, `x_{k+1} = b_{k+1} > 0`, `v_k → 0`, `x_{k+1} → 0`, and
global optimality `IsMinOn w ℝ 0`. -/
private theorem exists_nontrivial_correa_lemarechal_witness :
    ∃ (f₀ w : ℝ → ℝ) (x : ℕ → ℝ) (m : ℕ → ℝ → ℝ) (s_w s_m : ℕ → ℝ) (t : ℕ → ℝ),
      ContDiff ℝ 1 f₀ ∧ ConvexOn ℝ Set.univ f₀ ∧ ConvexOn ℝ Set.univ w ∧
      (∀ k, ConvexOn ℝ Set.univ (m k)) ∧
      (∀ k z, m k z ≤ w z) ∧
      (∀ k z, w 0 + ⟪(-1 : ℝ), z - 0⟫_ℝ ≤ m k z) ∧
      (∀ k, s_w (k + 1) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (w z : EReal)) (x (k + 1))) ∧
      (∀ k, s_m (k + 1) ∈
        TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (m k z : EReal)) (x (k + 1))) ∧
      (∀ k z, max (w (x (k + 1)) + ⟪s_w (k + 1), z - x (k + 1)⟫_ℝ)
        (m k (x (k + 1)) + ⟪s_m (k + 1), z - x (k + 1)⟫_ℝ) ≤ m (k + 1) z) ∧
      (∀ k, -(gradient f₀ (x (k + 1)) + s_m (k + 1) + (t k)⁻¹ • (x (k + 1) - 0)) ∈
        VariationalAnalysis.innerLimitingNormalCone Set.univ (x (k + 1))) ∧
      (∀ k, 0 < f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1)))) ∧
      (∀ k, f₀ 0 + w 0 - (1 / 2 : ℝ) * (f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1)))) <
        f₀ (x (k + 1)) + w (x (k + 1))) ∧
      Tendsto (fun k ↦ f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1)))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 0) ∧
      IsMinOn (fun z ↦ f₀ z + w z) Set.univ 0 := by
  let f₀ : ℝ → ℝ := fun _ ↦ 0
  let w : ℝ → ℝ := fun z ↦ if 0 ≤ z then z ^ 2 else -z
  let x : ℕ → ℝ := bundleCutSeq
  let m : ℕ → ℝ → ℝ := fun k z ↦ max (-z) (2 * bundleCutSeq k * z - (bundleCutSeq k) ^ 2)
  let s_w : ℕ → ℝ := fun k ↦ 2 * x k
  let s_m : ℕ → ℝ := fun k ↦ -x k
  let t : ℕ → ℝ := fun _ ↦ 1
  have hw_conv : ConvexOn ℝ Set.univ w := by
    have hw_eq : w = (fun z : ℝ ↦ if 0 ≤ z then z ^ 2 else 0) ⊔ (fun z : ℝ ↦ -z) := by
      ext z; dsimp [w]
      split_ifs with hz
      · exact (max_eq_left (by nlinarith [sq_nonneg z])).symm
      · push Not at hz; exact (max_eq_right (by linarith)).symm
    rw [hw_eq]
    exact convexOn_ite_nonneg_sq.sup (by simpa using convexOn_affine (-1) 0)
  have hm_conv (k : ℕ) : ConvexOn ℝ Set.univ (m k) := by
    have h1 : ConvexOn ℝ Set.univ (fun z : ℝ ↦ -z) := by simpa using convexOn_affine (-1) 0
    have h2 : ConvexOn ℝ Set.univ (fun z : ℝ ↦ 2 * bundleCutSeq k * z - (bundleCutSeq k) ^ 2) := by
      simpa [sub_eq_add_neg] using convexOn_affine (2 * bundleCutSeq k) (-(bundleCutSeq k) ^ 2)
    exact h1.sup h2
  have hm_upper (k : ℕ) (z : ℝ) : m k z ≤ w z := by
    dsimp [m, w]; refine max_le ?_ ?_
    · split_ifs with hz
      · nlinarith [sq_nonneg z]
      · exact le_rfl
    · have hb := bundleCutSeq_pos k
      split_ifs with hz
      · nlinarith [sq_nonneg (z - bundleCutSeq k)]
      · push Not at hz; nlinarith [sq_nonneg (bundleCutSeq k)]
  have hm_lower (k : ℕ) (z : ℝ) : w 0 + ⟪(-1 : ℝ), z - 0⟫_ℝ ≤ m k z := by
    have hw0 : w 0 = 0 := by simp [w]
    rw [hw0]; simp only [sub_zero, zero_add, RCLike.inner_apply, conj_trivial, mul_neg, mul_one]
    exact le_max_left _ _
  have hx_eq_kink (k : ℕ) :
      -(x (k + 1)) = 2 * bundleCutSeq k * x (k + 1) - (bundleCutSeq k) ^ 2 := by
    have hpos := bundleCutSeq_pos k; dsimp [x]; rw [bundleCutSeq]; field_simp; ring
  have hm_at_x (k : ℕ) : m k (x (k + 1)) = -(x (k + 1)) := by
    dsimp [m]; rw [← hx_eq_kink k, max_self]
  have hsw (k : ℕ) :
      s_w (k + 1) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (w z : EReal)) (x (k + 1)) := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    have hxpos := bundleCutSeq_pos (k + 1); dsimp [s_w, w, x]
    rw [ite_eq_left hxpos.le]; simp only [conj_trivial]
    split_ifs with hz
    · nlinarith [sq_nonneg (z - bundleCutSeq (k + 1))]
    · push Not at hz; nlinarith [sq_nonneg (bundleCutSeq (k + 1))]
  have hsm (k : ℕ) :
      s_m (k + 1) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (m k z : EReal)) (x (k + 1)) := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [hm_at_x k]; simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    dsimp [s_m, m]
    have hx_pos := bundleCutSeq_pos (k + 1); have hx_le := bundleCutSeq_le_half (k + 1)
    have hb_pos := bundleCutSeq_pos k; have hkink := hx_eq_kink k; dsimp [x] at hkink ⊢
    by_cases hz : bundleCutSeq (k + 1) ≤ z
    · refine le_trans ?_ (le_max_right _ _)
      have hnn := mul_nonneg (by linarith : 0 ≤ 2 * bundleCutSeq k + bundleCutSeq (k + 1))
        (sub_nonneg.2 hz)
      linarith
    · push Not at hz; refine le_trans ?_ (le_max_left _ _); nlinarith [hz, hx_le]
  have hm_update (k : ℕ) (z : ℝ) :
      max (w (x (k + 1)) + ⟪s_w (k + 1), z - x (k + 1)⟫_ℝ)
        (m k (x (k + 1)) + ⟪s_m (k + 1), z - x (k + 1)⟫_ℝ) ≤ m (k + 1) z := by
    have hxpos := bundleCutSeq_pos (k + 1); have hxle := bundleCutSeq_le_half (k + 1)
    have hw_cut : w (x (k + 1)) + ⟪s_w (k + 1), z - x (k + 1)⟫_ℝ =
        2 * bundleCutSeq (k + 1) * z - (bundleCutSeq (k + 1)) ^ 2 := by
      dsimp [w, s_w, x]; rw [ite_eq_left hxpos.le]; simp only [conj_trivial]; ring
    have hm_cut : m k (x (k + 1)) + ⟪s_m (k + 1), z - x (k + 1)⟫_ℝ =
        -(x (k + 1)) + (-x (k + 1)) * (z - x (k + 1)) := by
      rw [hm_at_x k]; simp only [RCLike.inner_apply, conj_trivial]; dsimp [s_m]; ring
    rw [hw_cut, hm_cut]; refine max_le (le_max_right _ _) ?_; dsimp [m, x]
    by_cases hz : z ≤ bundleCutSeq (k + 1)
    · refine le_trans ?_ (le_max_left _ _); nlinarith [hz, hxle]
    · push Not at hz; refine le_trans ?_ (le_max_right _ _); nlinarith [hz, hxpos]
  have hmaster (k : ℕ) :
      -(gradient f₀ (x (k + 1)) + s_m (k + 1) + (t k)⁻¹ • (x (k + 1) - 0)) ∈
        VariationalAnalysis.innerLimitingNormalCone Set.univ (x (k + 1)) := by
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, Set.mem_singleton_iff]
    have hgrad0 : gradient f₀ (x (k + 1)) = 0 := by simp [f₀]
    rw [hgrad0]; dsimp [s_m, t]; simp
  have hf₀_cd : ContDiff ℝ 1 f₀ := contDiff_const
  have hf₀_conv : ConvexOn ℝ Set.univ f₀ := convexOn_const 0 convex_univ
  have hv_pos (k : ℕ) : 0 < f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1))) := by
    simp only [f₀, zero_add, hm_at_x k]
    have hw0 : w 0 = 0 := by simp [w]
    rw [hw0, zero_sub, neg_neg]; exact bundleCutSeq_pos (k + 1)
  have hnull (k : ℕ) :
      f₀ 0 + w 0 - (1 / 2 : ℝ) * (f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1)))) <
        f₀ (x (k + 1)) + w (x (k + 1)) := by
    have hw0 : w 0 = 0 := by simp [w]
    have hxpos := bundleCutSeq_pos (k + 1)
    simp only [f₀, zero_add, hw0, zero_sub, hm_at_x k, neg_neg]
    dsimp [w]; rw [ite_eq_left hxpos.le]; nlinarith
  have hconv_res := correa_lemarechal_bundle_convergence (H := ℝ) convex_univ
    hf₀_cd hf₀_conv hw_conv (xHat := 0) (sHat := -1) (mem_univ 0) (κ := 1 / 2)
    (t_min := 1) (t_max := 1) (by norm_num) (by norm_num) one_pos
    (t := t) (fun _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ le_rfl) hm_upper hm_lower
    (fun _ ↦ mem_univ _) hsw hsm hm_update hmaster hnull
  exact ⟨f₀, w, x, m, s_w, s_m, t, hf₀_cd, hf₀_conv, hw_conv, hm_conv, hm_upper, hm_lower,
    hsw, hsm, hm_update, hmaster, hv_pos, hnull, hconv_res.2.1, hconv_res.2.2.1, hconv_res.2.2.2⟩

private noncomputable def shrinkNegSeq : ℕ → ℝ
  | 0 => -1 / 100
  | k + 1 => -((shrinkNegSeq k) ^ 2 / 8)

private lemma shrinkNegSeq_neg (k : ℕ) : shrinkNegSeq k < 0 := by
  induction k with
  | zero => norm_num [shrinkNegSeq]
  | succ k ih =>
    rw [shrinkNegSeq]; exact neg_lt_zero.2 (div_pos (sq_pos_of_ne_zero ih.ne) (by norm_num))

private lemma shrinkNegSeq_ge_neg_half (k : ℕ) : -1 / 2 ≤ shrinkNegSeq k := by
  induction k with
  | zero => norm_num [shrinkNegSeq]
  | succ k ih =>
    rw [shrinkNegSeq]
    have hsq : (shrinkNegSeq k) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      sq_le_sq' (by linarith) ((shrinkNegSeq_neg k).le.trans (by norm_num))
    nlinarith

/-- Sharpness counterexample for the step-size lower bound `0 < t_min ≤ t k` in the
Correa–Lemaréchal theorem: on `ℝ` with `X = ℝ`, `f₀ = 0`, `w(z) = if z ≤ 0 then z + z^2 else 3 z`,
`xHat = 0`, `sHat = 3`, `κ = 1/2`, and shrinking step sizes `t_k → 0`, every hypothesis except
`t_min ≤ t k` holds (`0 < t_{k+1} ≤ t_k`, `v_k → 0`, `x_{k+1} → 0`), yet `xHat = 0` does NOT
minimize `f₀ + w` on `ℝ`. -/
private theorem exists_not_isMinOn_bundle_without_t_min_witness :
    ∃ (f₀ w : ℝ → ℝ) (x : ℕ → ℝ) (m : ℕ → ℝ → ℝ) (s_w s_m : ℕ → ℝ) (t : ℕ → ℝ),
      ContDiff ℝ 1 f₀ ∧ ConvexOn ℝ Set.univ f₀ ∧ ConvexOn ℝ Set.univ w ∧
      (∀ k, ConvexOn ℝ Set.univ (m k)) ∧
      (∀ k, 0 < t k ∧ t (k + 1) ≤ t k) ∧
      (∀ k z, m k z ≤ w z) ∧
      (∀ k z, w 0 + ⟪(3 : ℝ), z - 0⟫_ℝ ≤ m k z) ∧
      (∀ k, s_w (k + 1) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (w z : EReal)) (x (k + 1))) ∧
      (∀ k, s_m (k + 1) ∈
        TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (m k z : EReal)) (x (k + 1))) ∧
      (∀ k z, max (w (x (k + 1)) + ⟪s_w (k + 1), z - x (k + 1)⟫_ℝ)
        (m k (x (k + 1)) + ⟪s_m (k + 1), z - x (k + 1)⟫_ℝ) ≤ m (k + 1) z) ∧
      (∀ k, -(gradient f₀ (x (k + 1)) + s_m (k + 1) + (t k)⁻¹ • (x (k + 1) - 0)) ∈
        VariationalAnalysis.innerLimitingNormalCone Set.univ (x (k + 1))) ∧
      (∀ k, f₀ 0 + w 0 - (1 / 2 : ℝ) * (f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1)))) <
        f₀ (x (k + 1)) + w (x (k + 1))) ∧
      Tendsto (fun k ↦ f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1)))) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 0) ∧
      ¬ IsMinOn (fun z ↦ f₀ z + w z) Set.univ 0 := by
  let f₀ : ℝ → ℝ := fun _ ↦ 0
  let w : ℝ → ℝ := fun z ↦ if z ≤ 0 then z + z ^ 2 else 3 * z
  let b : ℕ → ℝ
    | 0 => -1 / 2
    | k + 1 => shrinkNegSeq k
  let t : ℕ → ℝ := fun k ↦ -(shrinkNegSeq k) / 3
  let x : ℕ → ℝ := fun k ↦ match k with | 0 => 0 | j + 1 => shrinkNegSeq j
  let m : ℕ → ℝ → ℝ := fun k z ↦ max ((1 + 2 * b k) * z - (b k) ^ 2) (3 * z)
  let s_w : ℕ → ℝ := fun k ↦ 1 + 2 * x k
  let s_m : ℕ → ℝ := fun _ ↦ 3
  have hb_neg (k : ℕ) : b k < 0 := by cases k <;> [norm_num [b]; exact shrinkNegSeq_neg _]
  have ht_pos (k : ℕ) : 0 < t k := div_pos (neg_pos.2 (shrinkNegSeq_neg k)) (by norm_num)
  have ht_anti (k : ℕ) : t (k + 1) ≤ t k := by
    dsimp [t]; rw [shrinkNegSeq]
    have h1 := shrinkNegSeq_ge_neg_half k; have h2 := (shrinkNegSeq_neg k).le; nlinarith
  have hw_conv : ConvexOn ℝ Set.univ w := by
    let g₁ : ℝ → ℝ := fun z ↦ z + (if z ≤ 0 then z ^ 2 else 0)
    have hg₁_conv : ConvexOn ℝ Set.univ g₁ := (convexOn_id convex_univ).add convexOn_ite_nonpos_sq
    have h3_conv : ConvexOn ℝ Set.univ (fun z : ℝ ↦ 3 * z) := by simpa using convexOn_affine 3 0
    have hw_eq : w = g₁ ⊔ (fun z : ℝ ↦ 3 * z) := by
      ext z; dsimp [w, g₁]
      split_ifs with hz
      · exact (max_eq_left (by nlinarith [hz, sq_nonneg z])).symm
      · push Not at hz; rw [add_zero]; exact (max_eq_right (by linarith)).symm
    rw [hw_eq]; exact hg₁_conv.sup h3_conv
  have hm_conv (k : ℕ) : ConvexOn ℝ Set.univ (m k) := by
    have h1 : ConvexOn ℝ Set.univ (fun z : ℝ ↦ (1 + 2 * b k) * z - (b k) ^ 2) := by
      simpa [sub_eq_add_neg] using convexOn_affine (1 + 2 * b k) (-(b k) ^ 2)
    have h2 : ConvexOn ℝ Set.univ (fun z : ℝ ↦ 3 * z) := by simpa using convexOn_affine 3 0
    exact h1.sup h2
  have hm_upper (k : ℕ) (z : ℝ) : m k z ≤ w z := by
    dsimp [m, w]; refine max_le ?_ ?_
    · have hb_le := (hb_neg k).le
      split_ifs with hz
      · nlinarith [sq_nonneg (z - b k)]
      · push Not at hz
        have h2 : 0 ≤ z * (2 - 2 * b k) := mul_nonneg hz.le (by linarith [hb_neg k])
        nlinarith [sq_nonneg (b k)]
    · split_ifs with hz
      · nlinarith [hz, sq_nonneg z]
      · exact le_rfl
  have hm_lower (k : ℕ) (z : ℝ) : w 0 + ⟪(3 : ℝ), z - 0⟫_ℝ ≤ m k z := by
    have hw0 : w 0 = 0 := by simp [w]
    rw [hw0]; simp only [sub_zero, zero_add, RCLike.inner_apply, conj_trivial, mul_comm z 3]
    exact le_max_right _ _
  have hx_lt_zero (k : ℕ) : x (k + 1) < 0 := shrinkNegSeq_neg k
  have hx_gt_kink (k : ℕ) : (1 + 2 * b k) * x (k + 1) - (b k) ^ 2 ≤ 3 * x (k + 1) := by
    cases k with
    | zero => dsimp [b, x, shrinkNegSeq]; norm_num
    | succ k =>
      dsimp [b, x]; rw [shrinkNegSeq]
      have h1 := shrinkNegSeq_ge_neg_half k; nlinarith
  have hm_at_x (k : ℕ) : m k (x (k + 1)) = 3 * x (k + 1) := max_eq_right (hx_gt_kink k)
  have hsw (k : ℕ) :
      s_w (k + 1) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (w z : EReal)) (x (k + 1)) := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    have hx_le := (hx_lt_zero k).le; dsimp [s_w, w]
    rw [ite_eq_left hx_le]; simp only [conj_trivial]
    split_ifs with hz
    · nlinarith [sq_nonneg (z - x (k + 1))]
    · push Not at hz
      nlinarith [sq_nonneg (x (k + 1))]
  have hsm (k : ℕ) :
      s_m (k + 1) ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (m k z : EReal)) (x (k + 1)) := by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [hm_at_x k]; simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    dsimp [s_m]; refine le_trans (by linarith) (le_max_right _ _)
  have hm_update (k : ℕ) (z : ℝ) :
      max (w (x (k + 1)) + ⟪s_w (k + 1), z - x (k + 1)⟫_ℝ)
        (m k (x (k + 1)) + ⟪s_m (k + 1), z - x (k + 1)⟫_ℝ) ≤ m (k + 1) z := by
    have hx_le := (hx_lt_zero k).le
    have hw_cut : w (x (k + 1)) + ⟪s_w (k + 1), z - x (k + 1)⟫_ℝ =
        (1 + 2 * x (k + 1)) * z - (x (k + 1)) ^ 2 := by
      dsimp [w, s_w]; rw [ite_eq_left hx_le]; simp only [conj_trivial]; ring
    have hm_cut : m k (x (k + 1)) + ⟪s_m (k + 1), z - x (k + 1)⟫_ℝ = 3 * z := by
      rw [hm_at_x k]; simp only [RCLike.inner_apply, conj_trivial]; dsimp [s_m]; ring
    rw [hw_cut, hm_cut]
  have hmaster (k : ℕ) :
      -(gradient f₀ (x (k + 1)) + s_m (k + 1) + (t k)⁻¹ • (x (k + 1) - 0)) ∈
        VariationalAnalysis.innerLimitingNormalCone Set.univ (x (k + 1)) := by
    rw [VariationalAnalysis.innerLimitingNormalCone_univ, Set.mem_singleton_iff]
    have hgrad0 : gradient f₀ (x (k + 1)) = 0 := by simp [f₀]
    rw [hgrad0]; dsimp [s_m, t, x]
    have hneg : shrinkNegSeq k ≠ 0 := (shrinkNegSeq_neg k).ne
    simp only [sub_zero, zero_add]; field_simp; simp
  have hnull (k : ℕ) :
      f₀ 0 + w 0 - (1 / 2 : ℝ) * (f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1)))) <
        f₀ (x (k + 1)) + w (x (k + 1)) := by
    have hw0 : w 0 = 0 := by simp [w]
    have hx_neg := hx_lt_zero k
    simp only [f₀, zero_add, hw0, zero_sub, hm_at_x k]
    dsimp [w]; rw [ite_eq_left hx_neg.le]; nlinarith [sq_nonneg (x (k + 1))]
  have hx_bound (k : ℕ) : |shrinkNegSeq k| ≤ (1 / 4 : ℝ) ^ k * (1 / 100) := by
    induction k with
    | zero => norm_num [shrinkNegSeq]
    | succ k ih =>
      rw [shrinkNegSeq, abs_neg, abs_div, abs_sq, abs_of_pos (by norm_num)]
      have h1 : |shrinkNegSeq k| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [shrinkNegSeq_ge_neg_half k],
          (shrinkNegSeq_neg k).le.trans (by norm_num)⟩
      have h2 : |shrinkNegSeq k| ^ 2 / 8 ≤ (1 / 4) * ((1 / 4) ^ k * (1 / 100)) := by
        nlinarith [abs_nonneg (shrinkNegSeq k)]
      simpa [pow_succ', mul_assoc] using h2
  have hx_lim : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hx_bound k) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).mul_const (1 / 100 : ℝ)
  have hv_lim : Tendsto (fun k ↦ f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1)))) atTop (𝓝 0) := by
    have heq : (fun k ↦ f₀ 0 + w 0 - (f₀ (x (k + 1)) + m k (x (k + 1)))) =
        fun k ↦ -3 * x (k + 1) := by
      ext k; have hw0 : w 0 = 0 := by simp [w]
      simp only [f₀, zero_add, hw0, zero_sub, hm_at_x k]; ring
    rw [heq]; simpa using hx_lim.const_mul (-3 : ℝ)
  have hnot_min : ¬ IsMinOn (fun z ↦ f₀ z + w z) Set.univ 0 := by
    intro hmin; have h1 := isMinOn_iff.1 hmin (-1 / 2) (mem_univ _)
    simp [f₀, w] at h1; norm_num at h1
  exact ⟨f₀, w, x, m, s_w, s_m, t, contDiff_const, convexOn_const 0 convex_univ, hw_conv,
    hm_conv, fun k ↦ ⟨ht_pos k, ht_anti k⟩, hm_upper, hm_lower, hsw, hsm, hm_update, hmaster,
    hnull, hv_lim, hx_lim, hnot_min⟩

end Witnesses

end PaperLib.Optimization

end
