/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
public import PaperLib.Optimization.VariationalAnalysis.NormalConeCalculus
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Topology.Semicontinuity.Hemicontinuity

import PaperLib.Optimization.VariationalAnalysis.AsplundSumRule
import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Subsmooth Sets, Distance Subdifferential Geometry, and Weak Upper Hemicontinuity

Hilbert-space nonsmooth distance geometry for uniformly and equi-uniformly subsmooth sets and
positively $\alpha$-far sets:

1. **Norm-to-weak closed graph and upper hemicontinuity**: weak closed-graph transfer
   (`mem_clarkeGradSubdiff_of_tendsto_toWeakSpace`), weak compactness
   (`isCompact_toWeakSpace_clarkeGradSubdiff`), norm-to-weak upper hemicontinuity
   (`upperHemicontinuous_clarkeGradSubdiff_toWeakSpace`), and a weak-compact sum rule
   (`upperHemicontinuousAt_add_toWeakSpace`).
2. **Distance normal-cone representation**: Clarke tangent cone equivalence via
   `clarkeDirDeriv (infDist · S)`, Fréchet and Mordukhovich normal-cone inclusions into
   `clarkeNormalCone`, and the conic-closure representation
   `clarkeNormalCone_eq_closure_nonneg_smul_clarkeGradSubdiff_infDist`.
3. **Positively $\alpha$-far and equi-uniformly subsmooth sets**: `openTube`,
   `IsPositivelyAlphaFar`, `IsPositivelyAlphaFarFamily`, `IsUniformlySubsmooth`,
   `IsEquiUniformlySubsmooth`, proximal-to-Clarke normal approximation via Ekeland's variational
   principle and the Asplund sum rule, and the unconditional Jourani–Vilches lower bound
   (`exists_pos_isPositivelyAlphaFarFamily_of_isEquiUniformlySubsmooth`).

## Main declarations

- `VariationalAnalysis.mem_clarkeGradSubdiff_of_tendsto_toWeakSpace`,
  `VariationalAnalysis.isCompact_toWeakSpace_clarkeGradSubdiff`,
  `VariationalAnalysis.upperHemicontinuousAt_clarkeGradSubdiff_toWeakSpace`,
  `VariationalAnalysis.upperHemicontinuous_clarkeGradSubdiff_toWeakSpace`,
  `VariationalAnalysis.upperHemicontinuousAt_add_toWeakSpace`,
  `VariationalAnalysis.isClosed_add_of_isClosed_convex_isBounded`.
- `VariationalAnalysis.clarkeDirDeriv_infDist_le_zero_iff_mem_clarkeTangentCone`,
  `VariationalAnalysis.clarkeTangentCone_eq_polarCone_clarkeGradSubdiff_infDist`,
  `VariationalAnalysis.innerFrechetNormalCone_subset_clarkeNormalCone`,
  `VariationalAnalysis.mordukhovichNormalCone_subset_clarkeNormalCone`,
  `VariationalAnalysis.clarkeNormalCone_eq_closure_nonneg_smul_clarkeGradSubdiff_infDist`,
  `VariationalAnalysis.toWeakSpace_clarkeNormalCone_eq_closure`.
- `VariationalAnalysis.openTube`, `VariationalAnalysis.IsPositivelyAlphaFar`,
  `VariationalAnalysis.IsPositivelyAlphaFarFamily`, `VariationalAnalysis.IsUniformlySubsmooth`,
  `VariationalAnalysis.IsEquiUniformlySubsmooth`,
  `VariationalAnalysis.exists_mem_clarkeNormalCone_near_infDist`,
  `VariationalAnalysis.clarkeGradSubdiff_infDist_eq_clarkeNormalCone_inter_closedBall`,
  `VariationalAnalysis.exists_pos_isPositivelyAlphaFarFamily_of_isEquiUniformlySubsmooth`,
  `VariationalAnalysis.exists_pos_isPositivelyAlphaFar_of_isUniformlySubsmooth`,
  `VariationalAnalysis.exists_pos_isPositivelyAlphaFarFamily_of_sqrt_lt`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal Pointwise InnerProductSpace

namespace VariationalAnalysis

section LocalHelpers

private lemma ereal_limsup_le_of_eventually_le'' {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma isLocallyLipschitzWithAt_infDist' {E : Type*} [NormedAddCommGroup E] (S : Set E)
    (x : E) : IsLocallyLipschitzWithAt 1 (fun z : E ↦ Metric.infDist z S) x :=
  ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [one_mul, dist_eq_norm, Real.dist_eq] using
      (Metric.lipschitz_infDist_pt S).dist_le_mul y z⟩

private lemma hasStrictFDerivAt_norm_of_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x : H} (hx : x ≠ 0) :
    HasStrictFDerivAt (fun z : H ↦ ‖z‖) ((‖x‖⁻¹ : ℝ) • innerSL ℝ x) x := by
  have hsq : HasStrictFDerivAt (fun z : H ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    hasStrictFDerivAt_norm_sq x
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
  have hsqrt := Real.hasStrictDerivAt_sqrt hpos.ne'
  have hcomp := hsqrt.comp_hasStrictFDerivAt x hsq
  convert hcomp using 1
  · ext z; simp [Real.sqrt_sq (norm_nonneg z)]
  · ext v; rw [Real.sqrt_sq (norm_nonneg x)]; simp; ring

private lemma clarkeGradSubdiff_le_of_convexOn_open' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} (hS_open : IsOpen S) {φ : H → ℝ} (hφ : ConvexOn ℝ S φ)
    (hcont : ContinuousOn φ S) {x y g : H} (hx : x ∈ S) (hy : y ∈ S)
    (hg : g ∈ clarkeGradSubdiff φ x) : φ x + ⟪g, y - x⟫_ℝ ≤ φ y := by
  suffices hsub : ⟪g, y - x⟫_ℝ ≤ φ y - φ x by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hval : x + (y - x) = y := add_sub_cancel x y
  have hadd : ContinuousAt (fun z : H ↦ z + (y - x)) x :=
    (continuous_id.add continuous_const).continuousAt
  have hcont_x : ContinuousAt φ x := hcont.continuousAt (hS_open.mem_nhds hx)
  have hcont_y : ContinuousAt (fun z : H ↦ φ (z + (y - x))) x :=
    ContinuousAt.comp (g := φ) (f := fun z : H ↦ z + (y - x))
      (by rw [hval]; exact hcont.continuousAt (hS_open.mem_nhds hy)) hadd
  have hnhds : ∀ᶠ z in 𝓝 x, φ (z + (y - x)) - φ z < φ y - φ x + ε :=
    (hcont_y.sub hcont_x).tendsto.eventually
      (gt_mem_nhds (by change φ (x + (y - x)) - φ x < _; rw [hval]; linarith))
  have hzS : ∀ᶠ z in 𝓝 x, z ∈ S := hS_open.mem_nhds hx
  have hzyS : ∀ᶠ z in 𝓝 x, z + (y - x) ∈ S :=
    hadd.tendsto.eventually (hS_open.mem_nhds (by simpa [hval] using hy))
  have hdir : clarkeDirDeriv φ x (y - x) ≤ ((φ y - φ x + ε : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le'' ?_
    filter_upwards [prod_mem_prod (hnhds.and (hzS.and hzyS)) (Ioo_mem_nhdsGT zero_lt_one)] with
      p ⟨⟨hdiff, hpS, hpyS⟩, ht₀, ht₁⟩
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht₀]
    have hcomb : p.1 + p.2 • (y - x) = (1 - p.2) • p.1 + p.2 • (p.1 + (y - x)) := by
      rw [sub_smul, one_smul, smul_add]; abel
    have hcvx := hφ.2 hpS hpyS (sub_nonneg.2 ht₁.le) ht₀.le (sub_add_cancel 1 p.2)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    linarith [mul_lt_mul_of_pos_left hdiff ht₀]
  exact EReal.coe_le_coe_iff.1 ((hg (y - x)).trans hdir)

private lemma polarCone_closure' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) : Metric.polarCone (closure K) = Metric.polarCone K := by
  ext v; simp only [Metric.mem_polarCone_iff]
  refine ⟨fun h w hw ↦ h w (subset_closure hw), fun h w hw ↦ ?_⟩
  have hclosed : IsClosed {y : H | ⟪v, y⟫_ℝ ≤ 0} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  exact hclosed.closure_subset (closure_mono (fun y hy ↦ h y hy) hw)

private lemma bipolar_polarCone' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) (hcone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ K, c • u ∈ K) :
    Metric.polarCone (Metric.polarCone K) = K := by
  let P : ProperCone ℝ H :=
    { carrier := K
      zero_mem' := by obtain ⟨u, hu⟩ := hne; simpa using hcone 0 le_rfl u hu
      smul_mem' := fun c _ hu ↦ hcone c c.2 _ hu
      add_mem' := fun {u v} hu hv ↦ by
        have hmid : (2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v ∈ K :=
          hconv hu hv (by norm_num) (by norm_num) (by norm_num)
        simpa [smul_add, smul_smul] using hcone 2 (by norm_num) _ hmid
      isClosed' := hclosed }
  have h1 : Metric.polarCone K = (P.polar : Set H) := by
    ext v; simp only [Metric.mem_polarCone_iff, SetLike.mem_coe, ProperCone.mem_polar_iff, P]
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ by rw [real_inner_comm]
  have h2 : Metric.polarCone (P.polar : Set H) = (P.polar.polar : Set H) := by
    ext v; simp only [Metric.mem_polarCone_iff, SetLike.mem_coe, ProperCone.mem_polar_iff]
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ by rw [real_inner_comm]
  rw [h1, h2, ProperCone.polar_polar]; rfl

end LocalHelpers

/-! ### Part 1: Norm-to-Weak Closed Graph and Upper Hemicontinuity of `clarkeGradSubdiff` -/

section WeakUsc

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Norm-to-weak closed-graph property of `clarkeGradSubdiff`: if `f` is locally Lipschitz at
`x`, `u k → x` in norm, `toWeakSpace ℝ H (g k) → toWeakSpace ℝ H g₀` weakly along a nontrivial
filter `l`, and `g k ∈ clarkeGradSubdiff f (u k)` eventually along `l`, then
`g₀ ∈ clarkeGradSubdiff f x`. -/
theorem mem_clarkeGradSubdiff_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : H → ℝ} {u g : ι → H} {x g₀ : H} (hf : IsLocallyLipschitzAt f x)
    (hu : Tendsto u l (𝓝 x))
    (hg : Tendsto (fun k ↦ toWeakSpace ℝ H (g k)) l (𝓝 (toWeakSpace ℝ H g₀)))
    (hmem : ∀ᶠ k in l, g k ∈ clarkeGradSubdiff f (u k)) :
    g₀ ∈ clarkeGradSubdiff f x := by
  obtain ⟨K, hK⟩ := hf
  rw [mem_clarkeGradSubdiff_iff_forall_inner_le]; intro v
  rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r : ℝ := (clarkeDirDeriv f x v).toReal
  have hlt : clarkeDirDeriv f x v < ((r + ε : ℝ) : EReal) := by
    rw [← hK.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]; linarith
  have hev : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) < ((r + ε : ℝ) : EReal) :=
    eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hlt)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hP
  have hle_ev : ∀ᶠ k in l, ⟪g k, v⟫_ℝ ≤ r + ε := by
    filter_upwards [hu.eventually (Metric.ball_mem_nhds x (half_pos hδ)), hmem] with k huk hgk
    have hsub : Metric.ball (u k) (δ / 2) ⊆ Metric.ball x δ := fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢
      exact (dist_triangle y (u k) x).trans_lt ((add_lt_add hy huk).trans_eq (add_halves δ))
    have hdir_le : clarkeDirDeriv f (u k) v ≤ ((r + ε : ℝ) : EReal) := by
      rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le'' ?_
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (u k) (half_pos hδ)) hQ] with p ⟨h1, h2⟩
      exact (hPQ (hball (hsub h1)) h2).le
    exact EReal.coe_le_coe_iff.1 ((hgk v).trans hdir_le)
  have heval : Tendsto (fun k ↦ ⟪g k, v⟫_ℝ) l (𝓝 ⟪g₀, v⟫_ℝ) := by
    simpa [real_inner_comm] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hg) (innerSL ℝ v)
  exact le_of_tendsto heval hle_ev

section CompleteWeakUsc

variable [CompleteSpace H]

/-- In a real Hilbert space, `toWeakSpace ℝ H '' clarkeGradSubdiff f x` is weakly compact whenever
`IsLocallyLipschitzWithAt K f x`. -/
theorem isCompact_toWeakSpace_clarkeGradSubdiff {K : ℝ} {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzWithAt K f x) :
    IsCompact (toWeakSpace ℝ H '' clarkeGradSubdiff f x) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hsub : clarkeGradSubdiff f x ⊆ Metric.closedBall (0 : H) K := fun g hg ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hf.norm_le_of_mem_clarkeGradSubdiff hg
  have hclosed_w : IsClosed (toWeakSpace ℝ H '' clarkeGradSubdiff f x) := by
    rw [← (isClosed_clarkeGradSubdiff f x).closure_eq,
      (convex_clarkeGradSubdiff f x).toWeakSpace_closure ℝ]
    exact isClosed_closure
  have hball_w : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) K) :=
    TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 K
  exact hball_w.of_isClosed_subset hclosed_w (Set.image_mono hsub)

/-- Norm-to-weak upper hemicontinuity at a point: if `f : H → ℝ` is locally Lipschitz at `x` in
a real Hilbert space `H`, then `y ↦ toWeakSpace ℝ H '' clarkeGradSubdiff f y` is upper
hemicontinuous at `x`. -/
theorem upperHemicontinuousAt_clarkeGradSubdiff_toWeakSpace {f : H → ℝ} {x : H}
    (hf : IsLocallyLipschitzAt f x) :
    UpperHemicontinuousAt (fun y ↦ toWeakSpace ℝ H '' clarkeGradSubdiff f y) x := by
  obtain ⟨K, hK0, U, hU, hlip⟩ := hf
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  let B : Set H := Metric.ball x r
  let L : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' Metric.closedBall (0 : H) K
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hL : IsCompact L := TauCeti.isCompact_toWeakSpace_closedBall hrefl 0 K
  have hΦL : ∀ y ∈ B, toWeakSpace ℝ H '' clarkeGradSubdiff f y ⊆ L := by
    rintro y hy _ ⟨g, hg, rfl⟩
    have hy_lip : IsLocallyLipschitzWithAt K f y :=
      ⟨hK0, Metric.ball x r, Metric.isOpen_ball.mem_nhds hy,
        fun a ha b hb ↦ hlip a (hball ha) b (hball hb)⟩
    refine ⟨g, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hy_lip.norm_le_of_mem_clarkeGradSubdiff hg
  have hclosed : IsClosed {p : B × L | (p.2 : WeakSpace ℝ H) ∈
      toWeakSpace ℝ H '' clarkeGradSubdiff f (p.1 : H)} := by
    rw [isClosed_iff_clusterPt]
    intro p₀ hp₀
    let S : Set (B × L) := {p : B × L | (p.2 : WeakSpace ℝ H) ∈
      toWeakSpace ℝ H '' clarkeGradSubdiff f (p.1 : H)}
    let l : Filter (B × L) := 𝓝 p₀ ⊓ 𝓟 S
    have hl : l.NeBot := hp₀.neBot
    have hp₀_lip : IsLocallyLipschitzAt f (p₀.1 : H) :=
      ⟨K, hK0, Metric.ball x r, Metric.isOpen_ball.mem_nhds p₀.1.2,
        fun a ha b hb ↦ hlip a (hball ha) b (hball hb)⟩
    have hu : Tendsto (fun p : B × L ↦ (p.1 : H)) l (𝓝 (p₀.1 : H)) :=
      ((continuous_subtype_val.comp continuous_fst).tendsto p₀).mono_left inf_le_left
    let g0 : H := (toWeakSpace ℝ H).symm (p₀.2 : WeakSpace ℝ H)
    have hg : Tendsto (fun p : B × L ↦ toWeakSpace ℝ H ((toWeakSpace ℝ H).symm
        (p.2 : WeakSpace ℝ H))) l (𝓝 (toWeakSpace ℝ H g0)) := by
      have heq1 : (fun p : B × L ↦ toWeakSpace ℝ H ((toWeakSpace ℝ H).symm
          (p.2 : WeakSpace ℝ H))) = (fun p : B × L ↦ (p.2 : WeakSpace ℝ H)) :=
        funext fun p ↦ (toWeakSpace ℝ H).apply_symm_apply _
      have heq2 : toWeakSpace ℝ H g0 = (p₀.2 : WeakSpace ℝ H) :=
        (toWeakSpace ℝ H).apply_symm_apply _
      rw [heq1, heq2]
      exact ((continuous_subtype_val.comp continuous_snd).tendsto p₀).mono_left inf_le_left
    have hmem : ∀ᶠ p in l, (toWeakSpace ℝ H).symm (p.2 : WeakSpace ℝ H) ∈
        clarkeGradSubdiff f (p.1 : H) := by
      filter_upwards [inf_le_right (b := 𝓟 S) (mem_principal_self S)] with p hp
      rcases hp with ⟨g, hg_mem, hg_eq⟩
      rwa [← hg_eq, LinearEquiv.symm_apply_apply]
    have hg0_mem := mem_clarkeGradSubdiff_of_tendsto_toWeakSpace hp₀_lip hu hg hmem
    exact ⟨g0, hg0_mem, (toWeakSpace ℝ H).apply_symm_apply _⟩
  have huhc := upperHemicontinuousOn_of_isClosed_subspace_graph hL hΦL hclosed
  rw [upperHemicontinuousOn_iff_exists_nhds] at huhc
  rw [upperHemicontinuousAt_iff_forall_isOpen]
  intro W hW hsub
  obtain ⟨V, hV, hVW⟩ := huhc x (Metric.mem_ball_self hr) W hW hsub
  filter_upwards [Filter.inter_mem (Metric.ball_mem_nhds x hr) hV] with y ⟨hyB, hyV⟩
  exact hVW y hyB hyV

/-- Norm-to-weak upper hemicontinuity on a set `S : Set H`. -/
theorem upperHemicontinuousOn_clarkeGradSubdiff_toWeakSpace {f : H → ℝ} {S : Set H}
    (hf : ∀ x ∈ S, IsLocallyLipschitzAt f x) :
    UpperHemicontinuousOn (fun y ↦ toWeakSpace ℝ H '' clarkeGradSubdiff f y) S := by
  rw [upperHemicontinuousOn_iff_exists_nhds]
  intro x hx W hW hsub
  exact ⟨_, (upperHemicontinuousAt_iff_forall_isOpen.1
    (upperHemicontinuousAt_clarkeGradSubdiff_toWeakSpace (hf x hx))) W hW hsub,
    fun y _ hy ↦ hy⟩

/-- Global norm-to-weak upper hemicontinuity of `clarkeGradSubdiff f` for a locally Lipschitz
function `f : H → ℝ`. -/
theorem upperHemicontinuous_clarkeGradSubdiff_toWeakSpace {f : H → ℝ}
    (hf : LocallyLipschitz f) :
    UpperHemicontinuous (fun y ↦ toWeakSpace ℝ H '' clarkeGradSubdiff f y) := fun x ↦
  upperHemicontinuousAt_clarkeGradSubdiff_toWeakSpace
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x)

/-- Closedness of the Minkowski sum `A + B` in a real Hilbert space when `A` is closed, convex,
and bounded and `B` is closed and convex. -/
theorem isClosed_add_of_isClosed_convex_isBounded {A B : Set H} (hA_closed : IsClosed A)
    (hA_conv : Convex ℝ A) (hA_bdd : Bornology.IsBounded A) (hB_closed : IsClosed B)
    (hB_conv : Convex ℝ B) : IsClosed (A + B) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hA_cpt : IsCompact (toWeakSpace ℝ H '' A) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded hrefl hA_closed hA_conv hA_bdd
  have hB_closed_w : IsClosed (toWeakSpace ℝ H '' B) := by
    rw [← hB_closed.closure_eq, hB_conv.toWeakSpace_closure ℝ]; exact isClosed_closure
  have hsum_closed_w : IsClosed ((toWeakSpace ℝ H '' A) + (toWeakSpace ℝ H '' B)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    have hsub : ({z} : Set (WeakSpace ℝ H)) ×ˢ (toWeakSpace ℝ H '' A) ⊆
        (fun p : WeakSpace ℝ H × WeakSpace ℝ H ↦ p.1 - p.2) ⁻¹' (toWeakSpace ℝ H '' B)ᶜ := by
      rintro ⟨w, a⟩ ⟨rfl, ha⟩ hmem; exact hz ⟨a, ha, w - a, hmem, add_sub_cancel a w⟩
    obtain ⟨U, V, hUo, _, hzU, hAV, hUV⟩ := generalized_tube_lemma isCompact_singleton hA_cpt
      (hB_closed_w.isOpen_compl.preimage continuous_sub) hsub
    refine ⟨U, fun w hwU ⟨a, ha, b, hb, hsum⟩ ↦ ?_, hUo, hzU (Set.mem_singleton z)⟩
    have hba : w - a = b := (eq_sub_of_add_eq' hsum).symm
    exact hUV (Set.mk_mem_prod hwU (hAV ha)) (by simpa [hba] using hb)
  have hpre : A + B = toWeakSpace ℝ H ⁻¹' ((toWeakSpace ℝ H '' A) + (toWeakSpace ℝ H '' B)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_add, Set.mem_image]
    exact ⟨fun ⟨a, ha, b, hb, hsum⟩ ↦
        ⟨toWeakSpace ℝ H a, ⟨a, ha, rfl⟩, toWeakSpace ℝ H b, ⟨b, hb, rfl⟩,
          by rw [← hsum, map_add]⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hsum⟩ ↦
        ⟨a, ha, b, hb, (toWeakSpace ℝ H).injective (by simpa only [map_add] using hsum)⟩⟩
  rw [hpre]; exact hsum_closed_w.preimage (toWeakSpaceCLM ℝ H).continuous

end CompleteWeakUsc

/-- Norm-to-weak upper hemicontinuity of the Minkowski sum of two correspondences that are
norm-to-weak upper hemicontinuous at `x` and take weakly compact values at `x`. -/
theorem upperHemicontinuousAt_add_toWeakSpace {X : Type*} [TopologicalSpace X] {Φ₁ Φ₂ : X → Set H}
    {x : X} (h₁ : UpperHemicontinuousAt (fun y ↦ toWeakSpace ℝ H '' Φ₁ y) x)
    (h₂ : UpperHemicontinuousAt (fun y ↦ toWeakSpace ℝ H '' Φ₂ y) x)
    (hc₁ : IsCompact (toWeakSpace ℝ H '' Φ₁ x))
    (hc₂ : IsCompact (toWeakSpace ℝ H '' Φ₂ x)) :
    UpperHemicontinuousAt (fun y ↦ toWeakSpace ℝ H '' (Φ₁ y + Φ₂ y)) x := by
  rw [upperHemicontinuousAt_iff_forall_isOpen] at h₁ h₂ ⊢
  intro W hW hsub
  have himg_eq : ∀ y, toWeakSpace ℝ H '' (Φ₁ y + Φ₂ y) =
      (toWeakSpace ℝ H '' Φ₁ y) + (toWeakSpace ℝ H '' Φ₂ y) := fun y ↦ by
    ext w; simp only [Set.mem_image, Set.mem_add]
    exact ⟨fun ⟨_, ⟨a, ha, b, hb, rfl⟩, hyw⟩ ↦
        ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by rw [← hyw, map_add]⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hyw⟩ ↦
        ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by rw [← hyw, map_add]⟩⟩
  rw [himg_eq x] at hsub
  have hpre : (toWeakSpace ℝ H '' Φ₁ x) ×ˢ (toWeakSpace ℝ H '' Φ₂ x) ⊆
      (fun p : WeakSpace ℝ H × WeakSpace ℝ H ↦ p.1 + p.2) ⁻¹' W := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩; exact hsub (Set.add_mem_add ha hb)
  obtain ⟨U₁, U₂, hU₁, hU₂, h₁U, h₂U, hprod⟩ :=
    generalized_tube_lemma hc₁ hc₂ (hW.preimage continuous_add) hpre
  filter_upwards [h₁ U₁ hU₁ h₁U, h₂ U₂ hU₂ h₂U] with y hy₁ hy₂
  rw [himg_eq y]; rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hprod (Set.mk_mem_prod (hy₁ ha) (hy₂ hb))

end WeakUsc

/-! ### Part 2: Distance Function Normal-Cone Representation -/

section DistanceNormalCone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characterization of the Clarke tangent cone `clarkeTangentCone S x` via the Clarke
directional derivative of `infDist · S` at `x ∈ S`: `v ∈ clarkeTangentCone S x` iff
`clarkeDirDeriv (fun z ↦ Metric.infDist z S) x v ≤ 0`. -/
theorem clarkeDirDeriv_infDist_le_zero_iff_mem_clarkeTangentCone {S : Set H} {x v : H}
    (hx : x ∈ S) :
    clarkeDirDeriv (fun z ↦ Metric.infDist z S) x v ≤ 0 ↔ v ∈ clarkeTangentCone S x := by
  let d : H → ℝ := fun z ↦ Metric.infDist z S
  constructor
  · intro hle
    refine ⟨hx, fun ε hε ↦ ?_⟩
    have hlt : clarkeDirDeriv d x v < (ε : EReal) :=
      hle.trans_lt (by simpa using (EReal.coe_pos.2 hε))
    have hev : ∀ᶠ p : H × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (((d (p.1 + p.2 • v) - d p.1) / p.2 : ℝ) : EReal) < (ε : EReal) :=
      eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hlt)
    have hev_within : ∀ᶠ p : H × ℝ in 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ),
        p.1 ∈ S ∧ 0 < p.2 ∧ (d (p.1 + p.2 • v) - d p.1) / p.2 < ε := by
      have hhev : ∀ᶠ p : H × ℝ in 𝓝[S] x ×ˢ 𝓝[>] (0 : ℝ),
          (((d (p.1 + p.2 • v) - d p.1) / p.2 : ℝ) : EReal) < (ε : EReal) :=
        Filter.prod_mono nhdsWithin_le_nhds le_rfl hev
      filter_upwards [hhev, Filter.prod_mem_prod (self_mem_nhdsWithin (s := S))
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hp ⟨hpS, hp_pos⟩
      exact ⟨hpS, hp_pos, EReal.coe_lt_coe_iff.1 hp⟩
    filter_upwards [hev_within] with p ⟨hpS, hp_pos, hquot⟩
    have hdp : d p.1 = 0 := Metric.infDist_zero_of_mem hpS
    have hd_lt : Metric.infDist (p.1 + p.2 • v) S < p.2 * ε := by
      change d (p.1 + p.2 • v) < p.2 * ε
      rw [hdp, sub_zero, div_lt_iff₀ hp_pos] at hquot
      linarith
    obtain ⟨q, hqS, hqd⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1 hd_lt
    refine ⟨(p.2)⁻¹ • (q - p.1), ?_, ?_⟩
    · have hdiff : (p.2)⁻¹ • (q - p.1) - v = (p.2)⁻¹ • (q - (p.1 + p.2 • v)) := by
        rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hp_pos.ne']; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp_pos.le), inv_mul_lt_iff₀ hp_pos]
      simpa [dist_eq_norm, norm_sub_rev] using hqd
    · simpa [smul_inv_smul₀ hp_pos.ne'] using hqS
  · intro hv
    have hle_eps : ∀ δ > (0 : ℝ), clarkeDirDeriv d x v ≤ (δ : EReal) := fun δ hδ ↦ by
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (hv.2 (δ / 4) (by positivity))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hP
      obtain ⟨t₀, ht₀, hIoo⟩ := Metric.mem_nhdsWithin_iff.1 hQ
      let r' : ℝ := min (r / 4) (min t₀ (δ / 4))
      have hr' : 0 < r' := lt_min (by positivity) (lt_min ht₀ (by positivity))
      refine ereal_limsup_le_of_eventually_le'' ?_
      filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds x (by positivity : 0 < r / 4))
        (Ioo_mem_nhdsGT hr')] with p ⟨hy_ball, ht_pos, ht_lt⟩
      have ht_Q : Q p.2 := hIoo ⟨by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
        exact ht_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)), ht_pos⟩
      have hd_le : d p.1 ≤ dist p.1 x := Metric.infDist_le_dist_of_mem hx
      have htδ_pos : 0 < p.2 * (δ / 4) := mul_pos ht_pos (by positivity)
      obtain ⟨q, hqS, hqy⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
        (lt_add_of_pos_right (d p.1) (lt_min htδ_pos (by positivity) :
          0 < min (p.2 * (δ / 4)) (r / 4)))
      have hq_ball : q ∈ Metric.ball x r ∩ S := by
        refine ⟨Metric.mem_ball.2 ?_, hqS⟩
        have hyx : dist p.1 x < r / 4 := Metric.mem_ball.1 hy_ball
        have hqp : dist q p.1 < d p.1 + r / 4 := by
          rw [dist_comm]; exact hqy.trans_le (add_le_add_right (min_le_right _ _) _)
        linarith [dist_triangle q p.1 x]
      obtain ⟨w, hw_norm, hqwS⟩ := hPQ (hball hq_ball) ht_Q
      have hdist_le : d (p.1 + p.2 • v) ≤ dist (p.1 + p.2 • v) (q + p.2 • w) :=
        Metric.infDist_le_dist_of_mem hqwS
      have htri : dist (p.1 + p.2 • v) (q + p.2 • w) ≤ dist p.1 q + p.2 * ‖v - w‖ := by
        rw [dist_eq_norm, dist_eq_norm,
          show (p.1 + p.2 • v) - (q + p.2 • w) = (p.1 - q) + p.2 • (v - w) by
            rw [smul_sub]; abel]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hvw : ‖v - w‖ < δ / 4 := by rwa [norm_sub_rev]
      have hqp_lt : dist p.1 q < d p.1 + p.2 * (δ / 4) :=
        hqy.trans_le (add_le_add_right (min_le_left _ _) _)
      have hnum : d (p.1 + p.2 • v) - d p.1 ≤ δ * p.2 := by
        have hm := mul_lt_mul_of_pos_left hvw ht_pos; linarith
      rw [EReal.coe_le_coe_iff, div_le_iff₀ ht_pos]; exact hnum
    have hfin : clarkeDirDeriv d x v ≠ ⊥ := by
      rw [← (isLocallyLipschitzWithAt_infDist' S x).coe_toReal_clarkeDirDeriv v]
      exact EReal.coe_ne_bot _
    have htop : clarkeDirDeriv d x v ≠ ⊤ := by
      rw [← (isLocallyLipschitzWithAt_infDist' S x).coe_toReal_clarkeDirDeriv v]
      exact EReal.coe_ne_top _
    rw [← EReal.coe_toReal htop hfin, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hle_eps ε hε
    rw [← EReal.coe_toReal htop hfin, EReal.coe_le_coe_iff] at h1
    linarith

/-- Every Bouligand–Fréchet normal belongs to `clarkeNormalCone S x`. -/
theorem innerFrechetNormalCone_subset_clarkeNormalCone (S : Set H) (x : H) :
    innerFrechetNormalCone S x ⊆ clarkeNormalCone S x := by
  intro v hv
  have hx : x ∈ S := hv.1
  refine ⟨hx, Metric.mem_polarCone_iff.2 fun w hw ↦ ?_⟩
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hw_tan : w ∈ tangentConeAt ℝ≥0 S x := by
    have hseq : ∀ n : ℕ, ∃ (t : ℝ) (u : H),
        0 < t ∧ t < (n + 1 : ℝ)⁻¹ * (‖w‖ + 1)⁻¹ ∧ ‖u - w‖ < (n + 1 : ℝ)⁻¹ ∧
          x + t • u ∈ S := by
      intro n
      have hε : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (hw.2 (n + 1 : ℝ)⁻¹ hε)
      have hxP : P x := hP.self_of_nhdsWithin hx
      let B : ℝ := (n + 1 : ℝ)⁻¹ * (‖w‖ + 1)⁻¹
      have hB : 0 < B := by positivity
      obtain ⟨t, htQ, ht_pos, ht_lt⟩ := (hQ.and (Ioo_mem_nhdsGT hB)).exists
      obtain ⟨u, hu_norm, hxuS⟩ := hPQ hxP htQ
      exact ⟨t, u, ht_pos, ht_lt, hu_norm, hxuS⟩
    choose t u ht_pos ht_lt hu_norm hxuS using hseq
    refine mem_tangentConeAt_of_seq atTop
      (fun n ↦ (⟨(t n)⁻¹, inv_nonneg.2 (ht_pos n).le⟩ : ℝ≥0))
      (fun n ↦ t n • u n) ?_ (Eventually.of_forall hxuS) ?_
    · refine tendsto_zero_iff_norm_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hinv)
      rw [norm_smul, Real.norm_of_nonneg (ht_pos n).le]
      have hu_bd : ‖u n‖ ≤ ‖w‖ + 1 := by
        have htri : ‖u n‖ ≤ ‖u n - w‖ + ‖w‖ := by simpa using norm_add_le (u n - w) w
        have hinv_le : ((n + 1 : ℝ)⁻¹) ≤ 1 :=
          inv_le_one_of_one_le₀ (by norm_cast; exact Nat.succ_pos n)
        linarith [hu_norm n]
      calc t n * ‖u n‖ ≤ t n * (‖w‖ + 1) := mul_le_mul_of_nonneg_left hu_bd (ht_pos n).le
        _ ≤ ((n + 1 : ℝ)⁻¹ * (‖w‖ + 1)⁻¹) * (‖w‖ + 1) :=
          mul_le_mul_of_nonneg_right (ht_lt n).le (by positivity)
        _ = (n + 1 : ℝ)⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    · have hu_lim : Tendsto u atTop (𝓝 w) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hu_norm n).le) hinv
      refine hu_lim.congr fun n ↦ ?_
      symm; change ((t n)⁻¹ : ℝ) • (t n • u n) = u n
      rw [smul_smul, inv_mul_cancel₀ (ht_pos n).ne', one_smul]
  have h0 := apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt
    (mem_innerFrechetNormalCone_iff.1 hv) hw_tan
  change innerSL ℝ v w ≤ 0 at h0
  simpa only [innerSL_apply_apply] using h0

/-- Inclusion of `innerFrechetNormalCone S x ∩ Metric.closedBall 0 1` inside
`clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x` for any `x ∈ S`. -/
theorem innerFrechetNormalCone_inter_closedBall_subset_clarkeGradSubdiff_infDist {S : Set H}
    {x : H} (hx : x ∈ S) :
    innerFrechetNormalCone S x ∩ Metric.closedBall (0 : H) 1 ⊆
      clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x := by
  intro g ⟨hgN, hgB⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hgB
  have hg_frec : innerSL ℝ g ∈ frechetSubdiff (fun z ↦ (Metric.infDist z S : EReal)) x := by
    rw [mem_frechetSubdiff_coe_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      (mem_innerFrechetNormalCone_iff_exists_pos.1 hgN).2 (ε / 4) (by positivity)
    filter_upwards [Metric.ball_mem_nhds x (by positivity : 0 < δ / 3)] with y hy
    have hy_norm : ‖y - x‖ < δ / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    rw [Metric.infDist_zero_of_mem hx]
    rcases eq_or_ne y x with rfl | hyx
    · simp [Metric.infDist_nonneg]
    · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      let ε₁ : ℝ := min (ε / 4) 1
      have hε₁_pos : 0 < ε₁ := lt_min (by positivity) zero_lt_one
      have hlt_dist : Metric.infDist y S < Metric.infDist y S + min (δ / 3) (ε₁ * ‖y - x‖) :=
        lt_add_of_pos_right _ (lt_min (by positivity) (mul_pos hε₁_pos hpos))
      obtain ⟨p, hpS, hpy⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1 hlt_dist
      have hdy : Metric.infDist y S ≤ ‖y - x‖ := by
        rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hx
      have hpy_eps : ‖p - y‖ < Metric.infDist y S + ε₁ * ‖y - x‖ := by
        rw [← dist_eq_norm, dist_comm]; exact hpy.trans_le (add_le_add_right (min_le_right _ _) _)
      have hpx_le : ‖p - x‖ ≤ ‖p - y‖ + ‖y - x‖ := by
        calc ‖p - x‖ = ‖(p - y) + (y - x)‖ := by abel_nf
          _ ≤ ‖p - y‖ + ‖y - x‖ := norm_add_le _ _
      have hpx : ‖p - x‖ < δ := by
        have hpy' : ‖p - y‖ < Metric.infDist y S + δ / 3 := by
          rw [← dist_eq_norm, dist_comm]; exact hpy.trans_le (add_le_add_right (min_le_left _ _) _)
        linarith
      have hgp := hball p hpS hpx
      have hgp' : ⟪g, y - p⟫_ℝ ≤ ‖p - y‖ := by
        have hcs := real_inner_le_norm g (y - p)
        rw [norm_sub_rev] at hcs
        exact hcs.trans (mul_le_of_le_one_left (norm_nonneg _) hgB)
      have hpx_3 : ‖p - x‖ ≤ 3 * ‖y - x‖ := by
        have hε₁_le : ε₁ ≤ 1 := min_le_right _ _
        nlinarith
      have hgp3 : ⟪g, p - x⟫_ℝ ≤ (ε / 4) * (3 * ‖y - x‖) :=
        hgp.trans (mul_le_mul_of_nonneg_left hpx_3 (by positivity))
      have hε₁_eps : ε₁ * ‖y - x‖ ≤ (ε / 4) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le
      have hsplit : innerSL ℝ g (y - x) = ⟪g, y - p⟫_ℝ + ⟪g, p - x⟫_ℝ := by
        rw [innerSL_apply_apply, ← inner_add_right, sub_add_sub_cancel]
      linarith
  exact frechetSubdiff_coe_subset_clarkeSubdiff _ x hg_frec

section CompleteDistanceNormalCone

variable [CompleteSpace H]

/-- Polar-cone representation of `clarkeTangentCone S x` in a Hilbert space: for any `x ∈ S`,
`clarkeTangentCone S x = Metric.polarCone (clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x)`. -/
theorem clarkeTangentCone_eq_polarCone_clarkeGradSubdiff_infDist {S : Set H} {x : H}
    (hx : x ∈ S) :
    clarkeTangentCone S x =
      Metric.polarCone (clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x) := by
  ext v
  have hlip : IsLocallyLipschitzWithAt 1 (fun z : H ↦ Metric.infDist z S) x :=
    isLocallyLipschitzWithAt_infDist' S x
  have hbdd : BddAbove ((fun g : H ↦ ⟪g, v⟫_ℝ) ''
      clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x) := by
    refine ⟨1 * ‖v‖, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (real_inner_le_norm w v).trans
      (mul_le_mul_of_nonneg_right (hlip.norm_le_of_mem_clarkeGradSubdiff hw) (norm_nonneg v))
  rw [← clarkeDirDeriv_infDist_le_zero_iff_mem_clarkeTangentCone hx,
    Metric.mem_polarCone_iff, ← hlip.coe_toReal_clarkeDirDeriv v, ← EReal.coe_zero,
    EReal.coe_le_coe_iff, hlip.clarkeDirDeriv_eq_sSup_inner v]
  constructor
  · intro hsup g hg
    rw [real_inner_comm]
    exact (le_csSup hbdd ⟨g, hg, rfl⟩).trans hsup
  · intro hle
    obtain ⟨g₀, hg₀, heq⟩ := hlip.exists_mem_clarkeGradSubdiff_inner_eq v
    have hsup_eq : sSup ((fun g : H ↦ ⟪g, v⟫_ℝ) ''
        clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x) = ⟪g₀, v⟫_ℝ := by
      refine IsGreatest.csSup_eq ⟨⟨g₀, hg₀, rfl⟩, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      rw [← EReal.coe_le_coe_iff, heq]
      exact hg v
    rw [hsup_eq, real_inner_comm]
    exact hle g₀ hg₀

/-- Every weak-* Mordukhovich normal vector belongs to `clarkeNormalCone S x` in a Hilbert
space. -/
theorem mordukhovichNormalCone_subset_clarkeNormalCone {S : Set H} {x : H} {ξ : StrongDual ℝ H}
    (hξ : ξ ∈ mordukhovichNormalCone S x) :
    (InnerProductSpace.toDual ℝ H).symm ξ ∈ clarkeNormalCone S x := by
  rcases mem_mordukhovichNormalCone_iff.1 hξ with
    ⟨hx, u, ε, η, hε0, hε, huS, hu, hmem, hweak⟩
  refine ⟨hx, Metric.mem_polarCone_iff.2 fun h hh ↦ ?_⟩
  have hpt : ∀ v : H, ∃ C : ℝ, ∀ n : ℕ, ‖η n v‖ ≤ C := fun v ↦ by
    have heval : Tendsto (fun n ↦ η n v) atTop (𝓝 (ξ v)) :=
      ((WeakDual.eval_continuous v).tendsto (WeakDual.toStrongDual.symm ξ)).comp hweak
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 heval 1 zero_lt_one
    refine ⟨max (‖ξ v‖ + 1) ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩ fun n ↦ ‖η n v‖), fun n ↦ ?_⟩
    by_cases hn : n < N + 1
    · exact le_max_of_le_right (Finset.le_sup' (fun k ↦ ‖η k v‖) (Finset.mem_range.2 hn))
    · have hge : N ≤ n := by omega
      have hdist := hN n hge
      rw [Real.dist_eq] at hdist
      have hbd : ‖η n v‖ ≤ ‖ξ v‖ + 1 := by
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [(abs_sub_abs_le_abs_sub (η n v) (ξ v)).trans hdist.le]
      exact le_max_of_le_left hbd
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  have hC0 : 0 ≤ C := (norm_nonneg (η 0)).trans (hC 0)
  have hinner_eq : ⟪(InnerProductSpace.toDual ℝ H).symm ξ, h⟫_ℝ = ξ h := by
    have h1 := (InnerProductSpace.toDual ℝ H).apply_symm_apply ξ
    exact DFunLike.congr_fun h1 h
  rw [hinner_eq]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let τ : ℝ := min 1 (δ / (4 * (‖h‖ + C + 1)))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (by positivity)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (hh.2 τ hτ_pos)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hP
  obtain ⟨t₀, ht₀, hIoo⟩ := Metric.mem_nhdsWithin_iff.1 hQ
  have hev_u : ∀ᶠ n in atTop, u n ∈ Metric.ball x r ∩ S := by
    filter_upwards [hu.eventually (Metric.ball_mem_nhds x hr)] with n hn
    exact ⟨hn, huS n⟩
  have hev_le : ∀ᶠ n in atTop, η n h ≤ (ε n + τ) * (‖h‖ + τ) + C * τ := by
    filter_upwards [hev_u] with n hun
    obtain ⟨σn, hσn, hball_n⟩ := (mem_epsNormalSet_iff_exists_pos.1 (hmem n)).2.2 τ hτ_pos
    let tn : ℝ := min (t₀ / 2) (σn / (2 * (‖h‖ + τ + 1)))
    have htn_pos : 0 < tn := lt_min (half_pos ht₀) (div_pos hσn (by positivity))
    have htn_Q : Q tn := hIoo ⟨by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg htn_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self ht₀), htn_pos⟩
    obtain ⟨wn, hwn_norm, hwnS⟩ := hPQ (hball hun) htn_Q
    have hwn_bd : ‖wn‖ ≤ ‖h‖ + τ := by
      have htri := norm_add_le (wn - h) h; rw [sub_add_cancel] at htri; linarith
    have hstep_norm : ‖(u n + tn • wn) - u n‖ < σn := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htn_pos.le]
      calc tn * ‖wn‖ ≤ (σn / (2 * (‖h‖ + τ + 1))) * (‖h‖ + τ) :=
            mul_le_mul (min_le_right _ _) hwn_bd (norm_nonneg _) (by positivity)
        _ ≤ σn / 2 := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        _ < σn := half_lt_self hσn
    have heps := hball_n (u n + tn • wn) hwnS hstep_norm
    rw [add_sub_cancel_left, (η n).map_smul, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg htn_pos.le] at heps
    have hη_wn : η n wn ≤ (ε n + τ) * ‖wn‖ := by nlinarith [htn_pos]
    have hη_wn' : η n wn ≤ (ε n + τ) * (‖h‖ + τ) :=
      hη_wn.trans (mul_le_mul_of_nonneg_left hwn_bd (add_nonneg (hε0 n) hτ_pos.le))
    have hη_diff : η n (h - wn) ≤ C * τ := by
      have h1 := ((η n).le_opNorm (h - wn)).trans' (Real.le_norm_self _)
      have h2 := mul_le_mul (hC n) (by simpa [norm_sub_rev] using hwn_norm.le)
        (norm_nonneg _) hC0
      exact h1.trans h2
    have hsplit : η n h = η n wn + η n (h - wn) := by rw [← map_add, add_sub_cancel]
    linarith
  have heval_h : Tendsto (fun n ↦ η n h) atTop (𝓝 (ξ h)) :=
    ((WeakDual.eval_continuous h).tendsto (WeakDual.toStrongDual.symm ξ)).comp hweak
  have hrhs : Tendsto (fun n ↦ (ε n + τ) * (‖h‖ + τ) + C * τ) atTop
      (𝓝 ((0 + τ) * (‖h‖ + τ) + C * τ)) :=
    ((hε.add tendsto_const_nhds).mul_const _).add tendsto_const_nhds
  have hlim := le_of_tendsto_of_tendsto heval_h hrhs hev_le
  have hbound : (0 + τ) * (‖h‖ + τ) + C * τ ≤ δ := by
    have hτ_le1 : τ ≤ 1 := min_le_left _ _
    have hτ_le2 : τ ≤ δ / (4 * (‖h‖ + C + 1)) := min_le_right _ _
    have hmul : τ * (‖h‖ + C + 1) ≤ δ / 4 := by
      rw [le_div_iff₀ (by positivity : 0 < 4 * (‖h‖ + C + 1)), mul_comm _ (4 * _),
        mul_assoc] at hτ_le2
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hτ_le1 hτ_pos.le]
  linarith

omit [CompleteSpace H] in
private lemma convex_nonneg_smul_of_convex {C : Set H} (hC : Convex ℝ C) (h0 : (0 : H) ∈ C) :
    Convex ℝ (Set.Ici (0 : ℝ) • C) := by
  rintro _ ⟨t₁, ht₁, g₁, hg₁, rfl⟩ _ ⟨t₂, ht₂, g₂, hg₂, rfl⟩ a b ha hb _
  change t₁ ∈ Set.Ici (0 : ℝ) at ht₁
  change t₂ ∈ Set.Ici (0 : ℝ) at ht₂
  set s₁ : ℝ := a * t₁; set s₂ : ℝ := b * t₂; set s : ℝ := s₁ + s₂
  have hs₁ : 0 ≤ s₁ := mul_nonneg ha ht₁
  have hs₂ : 0 ≤ s₂ := mul_nonneg hb ht₂
  rcases eq_or_lt_of_le (add_nonneg hs₁ hs₂ : 0 ≤ s) with hs0 | hs_pos
  · have hs₁0 : s₁ = 0 := by linarith
    have hs₂0 : s₂ = 0 := by linarith
    refine ⟨0, le_rfl, 0, h0, ?_⟩
    change (0 : ℝ) • (0 : H) = a • (t₁ • g₁) + b • (t₂ • g₂)
    rw [zero_smul, smul_smul, smul_smul, show a * t₁ = 0 from hs₁0,
      show b * t₂ = 0 from hs₂0, zero_smul, zero_smul, add_zero]
  · refine ⟨s, hs_pos.le, (s₁ / s) • g₁ + (s₂ / s) • g₂,
      hC hg₁ hg₂ (div_nonneg hs₁ hs_pos.le) (div_nonneg hs₂ hs_pos.le)
        (by dsimp [s]; rw [← add_div, div_self hs_pos.ne']), ?_⟩
    change s • ((s₁ / s) • g₁ + (s₂ / s) • g₂) = a • (t₁ • g₁) + b • (t₂ • g₂)
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
      mul_div_cancel₀ _ hs_pos.ne', smul_smul, smul_smul]

omit [CompleteSpace H] in
private lemma zero_mem_clarkeGradSubdiff_infDist {S : Set H} {x : H} (hx : x ∈ S) :
    (0 : H) ∈ clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x := by
  refine zero_mem_clarkeGradSubdiff_of_isLocalMin ?_
  rw [IsLocalMin, IsMinFilter]
  exact Eventually.of_forall fun z ↦ by
    change Metric.infDist x S ≤ Metric.infDist z S
    rw [Metric.infDist_zero_of_mem hx]
    exact Metric.infDist_nonneg

/-- Conic-closure representation of the Clarke normal cone `\eqref{eq:subsmooth_clarke_cone}`: in
any real Hilbert space `H`, for every `x ∈ S`, `clarkeNormalCone S x` equals
`closure (Set.Ici (0 : ℝ) • clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x)`. -/
theorem clarkeNormalCone_eq_closure_nonneg_smul_clarkeGradSubdiff_infDist {S : Set H} {x : H}
    (hx : x ∈ S) :
    clarkeNormalCone S x =
      closure (Set.Ici (0 : ℝ) • clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x) := by
  let C : Set H := clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x
  let K : Set H := Set.Ici (0 : ℝ) • C
  have h0C : (0 : H) ∈ C := zero_mem_clarkeGradSubdiff_infDist hx
  have hK_conv : Convex ℝ K := convex_nonneg_smul_of_convex (convex_clarkeGradSubdiff _ x) h0C
  have hK_ne : (closure K).Nonempty := ⟨0, subset_closure ⟨0, le_rfl, 0, h0C, zero_smul ℝ 0⟩⟩
  have hK_cone : ∀ c : ℝ, 0 ≤ c → ∀ u ∈ closure K, c • u ∈ closure K := fun c hc u hu ↦ by
    rcases eq_or_lt_of_le hc with rfl | _
    · rw [zero_smul]; exact subset_closure ⟨0, le_rfl, 0, h0C, zero_smul ℝ 0⟩
    · have himg : (fun w : H ↦ c • w) '' K ⊆ K := by
        rintro _ ⟨_, ⟨t, ht, g, hg, rfl⟩, rfl⟩
        exact ⟨c * t, mul_nonneg hc ht, g, hg, by change (c * t) • g = c • (t • g); rw [smul_smul]⟩
      exact closure_mono himg (image_closure_subset_closure_image (continuous_const_smul c)
        ⟨u, hu, rfl⟩)
  have hpolar_eq : Metric.polarCone (closure K) = Metric.polarCone C := by
    rw [polarCone_closure']
    ext v; simp only [Metric.mem_polarCone_iff]
    constructor
    · intro h w hw; exact h w ⟨1, zero_le_one, w, hw, one_smul ℝ w⟩
    · rintro h _ ⟨t, ht, g, hg, rfl⟩
      change ⟪v, t • g⟫_ℝ ≤ 0
      rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos ht (h g hg)
  rw [clarkeNormalCone_of_mem hx, clarkeTangentCone_eq_polarCone_clarkeGradSubdiff_infDist hx,
    ← hpolar_eq, bipolar_polarCone' hK_ne isClosed_closure hK_conv.closure hK_cone]

/-- Weak-closure variant of `\eqref{eq:subsmooth_clarke_cone}`: in a real Hilbert space,
`toWeakSpace ℝ H '' clarkeNormalCone S x` equals the weak closure of
`toWeakSpace ℝ H '' (Set.Ici 0 • ∂d_S(x))`. -/
theorem toWeakSpace_clarkeNormalCone_eq_closure {S : Set H} {x : H} (hx : x ∈ S) :
    toWeakSpace ℝ H '' clarkeNormalCone S x =
      closure (toWeakSpace ℝ H '' (Set.Ici (0 : ℝ) •
        clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x)) := by
  have hK_conv : Convex ℝ (Set.Ici (0 : ℝ) •
      clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x) :=
    convex_nonneg_smul_of_convex (convex_clarkeGradSubdiff _ x)
      (zero_mem_clarkeGradSubdiff_infDist hx)
  rw [clarkeNormalCone_eq_closure_nonneg_smul_clarkeGradSubdiff_infDist hx,
    hK_conv.toWeakSpace_closure ℝ]

/-- For every `x ∈ S`, `clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x` is contained in
`clarkeNormalCone S x ∩ Metric.closedBall 0 1`. -/
theorem clarkeGradSubdiff_infDist_subset_clarkeNormalCone_inter_closedBall {S : Set H} {x : H}
    (hx : x ∈ S) :
    clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x ⊆
      clarkeNormalCone S x ∩ Metric.closedBall (0 : H) 1 := by
  intro g hg
  refine ⟨?_, ?_⟩
  · rw [clarkeNormalCone_eq_closure_nonneg_smul_clarkeGradSubdiff_infDist hx]
    exact subset_closure ⟨1, zero_le_one, g, hg, one_smul ℝ g⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using
      (isLocallyLipschitzWithAt_infDist' S x).norm_le_of_mem_clarkeGradSubdiff hg

end CompleteDistanceNormalCone

end DistanceNormalCone

/-! ### Part 3: Positively $\alpha$-Far and Equi-Uniformly Subsmooth Sets -/

section OpenTube

variable {H : Type*} [NormedAddCommGroup H]

/-- The open `ρ`-tube around `S : Set H`, consisting of points `x : H` with
`0 < Metric.infDist x S` and `ENNReal.ofReal (Metric.infDist x S) < ρ`. -/
def openTube (S : Set H) (ρ : ℝ≥0∞) : Set H :=
  {x : H | 0 < Metric.infDist x S ∧ ENNReal.ofReal (Metric.infDist x S) < ρ}

/-- Definitional unfolding of `VariationalAnalysis.openTube`. -/
theorem openTube_def (S : Set H) (ρ : ℝ≥0∞) :
    openTube S ρ = {x : H | 0 < Metric.infDist x S ∧ ENNReal.ofReal (Metric.infDist x S) < ρ} :=
  rfl

/-- Membership characterization for `VariationalAnalysis.openTube`. -/
@[simp, grind =]
theorem mem_openTube_iff {S : Set H} {ρ : ℝ≥0∞} {x : H} :
    x ∈ openTube S ρ ↔ 0 < Metric.infDist x S ∧ ENNReal.ofReal (Metric.infDist x S) < ρ :=
  Iff.rfl

/-- Real-radius characterization of `openTube S (ENNReal.ofReal ρ)` for `0 < ρ`. -/
theorem mem_openTube_ofReal_iff {S : Set H} {ρ : ℝ} (hρ : 0 < ρ) {x : H} :
    x ∈ openTube S (ENNReal.ofReal ρ) ↔ 0 < Metric.infDist x S ∧ Metric.infDist x S < ρ := by
  rw [mem_openTube_iff, ENNReal.ofReal_lt_ofReal_iff hρ]

/-- Characterization of `openTube S ⊤`: points at strictly positive distance from `S`. -/
theorem mem_openTube_top_iff {S : Set H} {x : H} :
    x ∈ openTube S ⊤ ↔ 0 < Metric.infDist x S := by
  simp [openTube_def, ENNReal.ofReal_lt_top]

end OpenTube

section AlphaFarAndSubsmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Whenever `S` is nonempty, closed, and proper (`S ≠ Set.univ`) and `0 < ρ`, `openTube S ρ`
is nonempty. -/
theorem nonempty_openTube {S : Set H} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_proper : S ≠ Set.univ) {ρ : ℝ≥0∞} (hρ : 0 < ρ) : (openTube S ρ).Nonempty := by
  obtain ⟨x₁, hx₁⟩ := hS_ne
  have hcompl : (Sᶜ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact hS_proper h
  obtain ⟨x₂, hx₂⟩ := hcompl
  have hd₂ : 0 < Metric.infDist x₂ S :=
    lt_of_le_of_ne Metric.infDist_nonneg fun h ↦
      hx₂ ((hS_closed.mem_iff_infDist_zero ⟨x₁, hx₁⟩).2 h.symm)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < Metric.infDist x₂ S ∧ ENNReal.ofReal δ < ρ := by
    rcases eq_or_ne ρ ⊤ with rfl | hρ_top
    · exact ⟨Metric.infDist x₂ S / 2, half_pos hd₂, half_lt_self hd₂, ENNReal.ofReal_lt_top⟩
    · have hr : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' hρ_top
      let δ : ℝ := min (Metric.infDist x₂ S / 2) (ρ.toReal / 2)
      refine ⟨δ, lt_min (half_pos hd₂) (half_pos hr),
        (min_le_left _ _).trans_lt (half_lt_self hd₂), ?_⟩
      rw [← ENNReal.ofReal_toReal hρ_top, ENNReal.ofReal_lt_ofReal_iff hr]
      exact (min_le_right _ _).trans_lt (half_lt_self hr)
  let γ : ℝ → H := fun t ↦ (1 - t) • x₁ + t • x₂
  let φ : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) S
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    ((Metric.continuous_infDist_pt S).comp
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).continuousOn
  have hφ0 : φ 0 = 0 := by simp [φ, γ, Metric.infDist_zero_of_mem hx₁]
  have hφ1 : φ 1 = Metric.infDist x₂ S := by simp [φ, γ]
  obtain ⟨t, _, hft⟩ := intermediate_value_Icc zero_le_one hφ_cont
    ⟨hφ0.le.trans hδ_pos.le, hδ_lt.1.le.trans_eq hφ1.symm⟩
  exact ⟨γ t, by dsimp [φ] at hft; rw [hft]; exact hδ_pos,
    by dsimp [φ] at hft; rw [hft]; exact hδ_lt.2⟩

/-- A nonempty closed proper subset `S ⊂ H` is positively `α`-far on `openTube S ρ` if `0 < α ≤ 1`,
`0 < ρ`, and `α ≤ Metric.infDist 0 (clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x)` for all
`x ∈ openTube S ρ`. -/
def IsPositivelyAlphaFar (α : ℝ) (ρ : ℝ≥0∞) (S : Set H) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 < ρ ∧ S.Nonempty ∧ IsClosed S ∧ S ≠ Set.univ ∧
    ∀ x ∈ openTube S ρ, α ≤ Metric.infDist 0 (clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x)

/-- Definitional unfolding of `VariationalAnalysis.IsPositivelyAlphaFar`. -/
theorem isPositivelyAlphaFar_def (α : ℝ) (ρ : ℝ≥0∞) (S : Set H) :
    IsPositivelyAlphaFar α ρ S = (0 < α ∧ α ≤ 1 ∧ 0 < ρ ∧ S.Nonempty ∧ IsClosed S ∧
      S ≠ Set.univ ∧ ∀ x ∈ openTube S ρ,
        α ≤ Metric.infDist 0 (clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x)) := rfl

/-- Logical characterization of `VariationalAnalysis.IsPositivelyAlphaFar`. -/
@[simp, grind =]
theorem isPositivelyAlphaFar_iff {α : ℝ} {ρ : ℝ≥0∞} {S : Set H} :
    IsPositivelyAlphaFar α ρ S ↔ 0 < α ∧ α ≤ 1 ∧ 0 < ρ ∧ S.Nonempty ∧ IsClosed S ∧
      S ≠ Set.univ ∧ ∀ x ∈ openTube S ρ,
        α ≤ Metric.infDist 0 (clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x) := Iff.rfl

/-- Elementwise norm lower bound on `clarkeGradSubdiff (infDist · S) x` for `x ∈ openTube S ρ`. -/
theorem IsPositivelyAlphaFar.alpha_le_norm {α : ℝ} {ρ : ℝ≥0∞} {S : Set H}
    (hS : IsPositivelyAlphaFar α ρ S) {x g : H} (hx : x ∈ openTube S ρ)
    (hg : g ∈ clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x) : α ≤ ‖g‖ :=
  (hS.2.2.2.2.2.2 x hx).trans
    (by simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hg)

/-- Infimum form of `IsPositivelyAlphaFar` matching `\inf_{x ∈ U_ρ(S)} d(0, ∂d_S(x)) ≥ α`. -/
theorem IsPositivelyAlphaFar.alpha_le_sInf {α : ℝ} {ρ : ℝ≥0∞} {S : Set H}
    (hS : IsPositivelyAlphaFar α ρ S) :
    α ≤ sInf ((fun x ↦ Metric.infDist 0 (clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x)) ''
      openTube S ρ) := by
  refine le_csInf ?_ ?_
  · obtain ⟨x, hx⟩ := nonempty_openTube hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.1
    exact ⟨_, x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩; exact hS.2.2.2.2.2.2 x hx

/-- Uniform positively `α`-far condition for an indexed family `S : ι → Set H` of nonempty closed
subsets of `H` (allowing `S i = Set.univ`, where `openTube Set.univ ρ = ∅`). -/
def IsPositivelyAlphaFarFamily {ι : Type*} (α : ℝ) (ρ : ℝ≥0∞) (S : ι → Set H) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 < ρ ∧ (∀ i, (S i).Nonempty ∧ IsClosed (S i)) ∧
    ∀ i, ∀ x ∈ openTube (S i) ρ,
      α ≤ Metric.infDist 0 (clarkeGradSubdiff (fun z ↦ Metric.infDist z (S i)) x)

/-- Definitional unfolding of `VariationalAnalysis.IsPositivelyAlphaFarFamily`. -/
theorem isPositivelyAlphaFarFamily_def {ι : Type*} (α : ℝ) (ρ : ℝ≥0∞) (S : ι → Set H) :
    IsPositivelyAlphaFarFamily α ρ S = (0 < α ∧ α ≤ 1 ∧ 0 < ρ ∧
      (∀ i, (S i).Nonempty ∧ IsClosed (S i)) ∧ ∀ i, ∀ x ∈ openTube (S i) ρ,
        α ≤ Metric.infDist 0 (clarkeGradSubdiff (fun z ↦ Metric.infDist z (S i)) x)) := rfl

/-- Logical characterization of `VariationalAnalysis.IsPositivelyAlphaFarFamily`. -/
@[simp, grind =]
theorem isPositivelyAlphaFarFamily_iff {ι : Type*} {α : ℝ} {ρ : ℝ≥0∞} {S : ι → Set H} :
    IsPositivelyAlphaFarFamily α ρ S ↔ 0 < α ∧ α ≤ 1 ∧ 0 < ρ ∧
      (∀ i, (S i).Nonempty ∧ IsClosed (S i)) ∧ ∀ i, ∀ x ∈ openTube (S i) ρ,
        α ≤ Metric.infDist 0 (clarkeGradSubdiff (fun z ↦ Metric.infDist z (S i)) x) := Iff.rfl

/-- Elementwise norm lower bound from `IsPositivelyAlphaFarFamily`. -/
theorem IsPositivelyAlphaFarFamily.alpha_le_norm {ι : Type*} {α : ℝ} {ρ : ℝ≥0∞} {S : ι → Set H}
    (hS : IsPositivelyAlphaFarFamily α ρ S) {i : ι} {x g : H} (hx : x ∈ openTube (S i) ρ)
    (hg : g ∈ clarkeGradSubdiff (fun z ↦ Metric.infDist z (S i)) x) : α ≤ ‖g‖ :=
  (hS.2.2.2.2 i x hx).trans
    (by simpa [dist_zero_left] using Metric.infDist_le_dist_of_mem (x := (0 : H)) hg)

/-- Uniform subsmoothness of a closed set `S : Set H`: for every `ε > 0`, there exists `δ > 0`
such that for all `x₁, x₂ ∈ S` with `‖x₁ - x₂‖ < δ` and all `x₁' ∈ clarkeNormalCone S x₁ ∩ 𝔹`,
`x₂' ∈ clarkeNormalCone S x₂ ∩ 𝔹`, `-(ε * ‖x₁ - x₂‖) ≤ ⟪x₁' - x₂', x₁ - x₂⟫_ℝ`. -/
def IsUniformlySubsmooth (S : Set H) : Prop :=
  IsClosed S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ < δ →
      ∀ x₁' ∈ clarkeNormalCone S x₁ ∩ Metric.closedBall (0 : H) 1,
      ∀ x₂' ∈ clarkeNormalCone S x₂ ∩ Metric.closedBall (0 : H) 1,
        -(ε * ‖x₁ - x₂‖) ≤ ⟪x₁' - x₂', x₁ - x₂⟫_ℝ

/-- Definitional unfolding of `VariationalAnalysis.IsUniformlySubsmooth`. -/
theorem isUniformlySubsmooth_def (S : Set H) :
    IsUniformlySubsmooth S = (IsClosed S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ < δ →
        ∀ x₁' ∈ clarkeNormalCone S x₁ ∩ Metric.closedBall (0 : H) 1,
        ∀ x₂' ∈ clarkeNormalCone S x₂ ∩ Metric.closedBall (0 : H) 1,
          -(ε * ‖x₁ - x₂‖) ≤ ⟪x₁' - x₂', x₁ - x₂⟫_ℝ) := rfl

/-- Logical characterization of `VariationalAnalysis.IsUniformlySubsmooth`. -/
@[simp, grind =]
theorem isUniformlySubsmooth_iff {S : Set H} :
    IsUniformlySubsmooth S ↔ IsClosed S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ < δ →
        ∀ x₁' ∈ clarkeNormalCone S x₁ ∩ Metric.closedBall (0 : H) 1,
        ∀ x₂' ∈ clarkeNormalCone S x₂ ∩ Metric.closedBall (0 : H) 1,
          -(ε * ‖x₁ - x₂‖) ≤ ⟪x₁' - x₂', x₁ - x₂⟫_ℝ := Iff.rfl

/-- Equi-uniform subsmoothness of an indexed family `S : ι → Set H` of closed subsets of `H`. -/
def IsEquiUniformlySubsmooth {ι : Type*} (S : ι → Set H) : Prop :=
  (∀ i, IsClosed (S i)) ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ i : ι, ∀ x₁ ∈ S i, ∀ x₂ ∈ S i, ‖x₁ - x₂‖ < δ →
      ∀ x₁' ∈ clarkeNormalCone (S i) x₁ ∩ Metric.closedBall (0 : H) 1,
      ∀ x₂' ∈ clarkeNormalCone (S i) x₂ ∩ Metric.closedBall (0 : H) 1,
        -(ε * ‖x₁ - x₂‖) ≤ ⟪x₁' - x₂', x₁ - x₂⟫_ℝ

/-- Definitional unfolding of `VariationalAnalysis.IsEquiUniformlySubsmooth`. -/
theorem isEquiUniformlySubsmooth_def {ι : Type*} (S : ι → Set H) :
    IsEquiUniformlySubsmooth S = ((∀ i, IsClosed (S i)) ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ i : ι, ∀ x₁ ∈ S i, ∀ x₂ ∈ S i, ‖x₁ - x₂‖ < δ →
        ∀ x₁' ∈ clarkeNormalCone (S i) x₁ ∩ Metric.closedBall (0 : H) 1,
        ∀ x₂' ∈ clarkeNormalCone (S i) x₂ ∩ Metric.closedBall (0 : H) 1,
          -(ε * ‖x₁ - x₂‖) ≤ ⟪x₁' - x₂', x₁ - x₂⟫_ℝ) := rfl

/-- Logical characterization of `VariationalAnalysis.IsEquiUniformlySubsmooth`. -/
@[simp, grind =]
theorem isEquiUniformlySubsmooth_iff {ι : Type*} {S : ι → Set H} :
    IsEquiUniformlySubsmooth S ↔ (∀ i, IsClosed (S i)) ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ i : ι, ∀ x₁ ∈ S i, ∀ x₂ ∈ S i, ‖x₁ - x₂‖ < δ →
        ∀ x₁' ∈ clarkeNormalCone (S i) x₁ ∩ Metric.closedBall (0 : H) 1,
        ∀ x₂' ∈ clarkeNormalCone (S i) x₂ ∩ Metric.closedBall (0 : H) 1,
          -(ε * ‖x₁ - x₂‖) ≤ ⟪x₁' - x₂', x₁ - x₂⟫_ℝ := Iff.rfl

/-- Every member of an equi-uniformly subsmooth family is uniformly subsmooth. -/
theorem IsEquiUniformlySubsmooth.isUniformlySubsmooth {ι : Type*} {S : ι → Set H}
    (hS : IsEquiUniformlySubsmooth S) (i : ι) : IsUniformlySubsmooth (S i) :=
  ⟨hS.1 i, fun ε hε ↦ let ⟨δ, hδ, h⟩ := hS.2 ε hε; ⟨δ, hδ, h i⟩⟩

section CompleteAlphaFar

variable [CompleteSpace H]

omit [CompleteSpace H] in
private lemma norm_sub_le_of_mem_mordukhovichSubdiffReal_dist_add {y x₁ : H} {η : ℝ}
    (hy : y ≠ x₁) (hη : 0 ≤ η) {ξ : StrongDual ℝ H}
    (hξ : ξ ∈ mordukhovichSubdiffReal (fun w : H ↦ ‖y - w‖ + η * ‖w - x₁‖) x₁) :
    ‖ξ - (-((‖y - x₁‖⁻¹ : ℝ) • innerSL ℝ (y - x₁)))‖ ≤ η := by
  let f : H → ℝ := fun w ↦ ‖y - w‖ + η * ‖w - x₁‖
  let L : H → StrongDual ℝ H := fun u ↦ -((‖y - u‖⁻¹ : ℝ) • innerSL ℝ (y - u))
  have hL_deriv : ∀ u : H, u ≠ y → HasFDerivAt (fun w : H ↦ ‖y - w‖) (L u) u := fun u huy ↦ by
    have hsub : y - u ≠ 0 := sub_ne_zero.2 huy.symm
    have hnorm := (hasStrictFDerivAt_norm_of_ne_zero hsub).hasFDerivAt
    have heq : ((‖y - u‖⁻¹ : ℝ) • innerSL ℝ (y - u)).comp (-ContinuousLinearMap.id ℝ H) = L u := by
      ext v; simp [L]
    exact heq ▸ hnorm.comp u ((hasFDerivAt_id u).const_sub y)
  have hL_cont : ContinuousAt L x₁ := by
    have h1 : ContinuousAt (fun u : H ↦ y - u) x₁ :=
      (continuous_const.sub continuous_id).continuousAt
    have h2 : ContinuousAt (fun u : H ↦ (‖y - u‖⁻¹ : ℝ)) x₁ :=
      (continuous_norm.continuousAt.comp h1).inv₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
    exact (h2.smul ((innerSL ℝ).continuous.continuousAt.comp h1)).neg
  rcases mem_mordukhovichSubdiffReal_iff.1 hξ with
    ⟨u, ε, ζ, hε0, hε, hu, _, hmem, hweak⟩
  have hev_ne : ∀ᶠ n in atTop, u n ≠ y :=
    hu.eventually (isClosed_singleton.isOpen_compl.mem_nhds hy.symm)
  have hev_bd : ∀ᶠ n in atTop, ‖ζ n - L (u n)‖ ≤ η + ε n := by
    filter_upwards [hev_ne] with n hun
    refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hη (hε0 n)) fun v ↦ ?_
    have hdir_le : ∀ w : H, (ζ n - L (u n)) w ≤ (η + ε n) * ‖w‖ := fun w ↦ by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rcases eq_or_ne w 0 with rfl | hw
      · rw [map_zero, norm_zero, mul_zero]; positivity
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
      let δ' : ℝ := δ / (3 * ‖w‖)
      have hδ' : 0 < δ' := by positivity
      have hd := (hL_deriv (u n) hun).isLittleO.bound hδ'
      have hsub := (mem_analyticEpsSubdiff_coe_iff.1 (hmem n)).2 δ' hδ'
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hd.and hsub)
      let t : ℝ := r / (2 * ‖w‖)
      have ht_pos : 0 < t := div_pos hr (by positivity)
      have hdist_r : dist (u n + t • w) (u n) < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
          show t * ‖w‖ = r / 2 by dsimp [t]; field_simp]
        exact half_lt_self hr
      obtain ⟨hd_pt, hsub_pt⟩ := hball hdist_r
      have hd_upper : ‖y - (u n + t • w)‖ - ‖y - u n‖ - L (u n) (t • w) ≤ δ' * (t * ‖w‖) := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hd_pt
        exact (Real.le_norm_self _).trans hd_pt
      have htri : η * ‖(u n + t • w) - x₁‖ - η * ‖u n - x₁‖ ≤ η * (t * ‖w‖) := by
        have h1 := norm_sub_norm_le ((u n + t • w) - x₁) (u n - x₁)
        rw [sub_sub_sub_cancel_right, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht_pos.le] at h1
        rw [← mul_sub]; exact mul_le_mul_of_nonneg_left h1 hη
      change f (u n) + ζ n (u n + t • w - u n) - (ε n + δ') * ‖u n + t • w - u n‖ ≤
        f (u n + t • w) at hsub_pt
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le] at hsub_pt
      have hlin : (ζ n - L (u n)) (t • w) ≤ (η + ε n + 2 * δ') * (t * ‖w‖) := by
        change ζ n (t • w) - L (u n) (t • w) ≤ _; dsimp [f] at hsub_pt; linarith
      rw [map_smul, smul_eq_mul] at hlin
      have hmul : t * (ζ n - L (u n)) w ≤ t * ((η + ε n + 2 * δ') * ‖w‖) := by linarith
      rw [mul_le_mul_iff_right₀ ht_pos] at hmul
      have hcancel : 2 * δ' * ‖w‖ = 2 / 3 * δ := by dsimp [δ']; field_simp
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by have h := hdir_le (-v); rw [map_neg, norm_neg] at h; linarith, hdir_le v⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hη fun v ↦ ?_
  have heval_ζ : Tendsto (fun n ↦ ζ n v) atTop (𝓝 (ξ v)) :=
    ((WeakDual.eval_continuous v).tendsto (WeakDual.toStrongDual.symm ξ)).comp hweak
  have heval_L : Tendsto (fun n ↦ L (u n) v) atTop (𝓝 (L x₁ v)) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto (L x₁)).comp (hL_cont.tendsto.comp hu)
  have hnorm_ev : ∀ᶠ n in atTop, |(ζ n - L (u n)) v| ≤ (η + ε n) * ‖v‖ := by
    filter_upwards [hev_bd] with n hn
    exact (Real.norm_eq_abs _ ▸ (ζ n - L (u n)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hn (norm_nonneg v))
  have hlim : |(ξ - L x₁) v| ≤ (η + 0) * ‖v‖ := le_of_tendsto_of_tendsto
    (heval_ζ.sub heval_L).abs ((tendsto_const_nhds.add hε).mul_const _) hnorm_ev
  simpa [L] using hlim

/-- Proximal-to-Clarke normal approximation in a Hilbert space: for any closed set `S : Set H`,
`y ∉ S`, `w₀ ∈ S`, and `η > 0`, there exist `x₁ ∈ S` and `u₁ ∈ clarkeNormalCone S x₁` such that
`‖y - x₁‖ ≤ ‖y - w₀‖` and `‖u₁ - (‖y - x₁‖⁻¹ • (y - x₁))‖ ≤ η`. -/
theorem exists_mem_clarkeNormalCone_near_infDist {S : Set H} (hS : IsClosed S) {y w₀ : H}
    (hy : y ∉ S) (hw₀ : w₀ ∈ S) {η : ℝ} (hη : 0 < η) :
    ∃ x₁ ∈ S, ∃ u₁ ∈ clarkeNormalCone S x₁,
      ‖y - x₁‖ ≤ ‖y - w₀‖ ∧ ‖u₁ - ((‖y - x₁‖⁻¹ : ℝ) • (y - x₁))‖ ≤ η := by
  have : CompleteSpace S := hS.completeSpace_coe
  let φ : S → ℝ := fun p ↦ ‖y - (p : H)‖
  have hφ_cont : Continuous φ := (continuous_const.sub continuous_subtype_val).norm
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨p₁, hp₁_le, hp₁_min⟩ :=
    hφ_cont.lowerSemicontinuous.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hη ⟨w₀, hw₀⟩
  let x₁ : H := p₁.1; have hx₁ : x₁ ∈ S := p₁.2
  have hdist_le : ‖y - x₁‖ ≤ ‖y - w₀‖ := by
    have hnn : 0 ≤ η * dist p₁ ⟨w₀, hw₀⟩ := mul_nonneg hη.le dist_nonneg
    dsimp [φ] at hp₁_le; linarith
  let f : H → ℝ := fun w ↦ ‖y - w‖ + η * ‖w - x₁‖
  have hf_min : IsLocalMinOn f S x₁ := by
    refine eventually_nhdsWithin_iff.2 (Eventually.of_forall fun w hwS ↦ ?_)
    rcases eq_or_ne (⟨w, hwS⟩ : S) p₁ with hpeq | hpne
    · have : w = x₁ := congrArg Subtype.val hpeq; subst this; simp [f]
    · simpa [f, x₁, φ, Subtype.dist_eq, dist_eq_norm] using (hp₁_min ⟨w, hwS⟩ hpne).le
  let Knn : ℝ≥0 := ⟨1 + η, by positivity⟩
  have hLip : LipschitzOnWith Knn f Set.univ := by
    refine (LipschitzWith.of_dist_le_mul (K := Knn) fun a b ↦ ?_).lipschitzOnWith
    rw [Real.dist_eq, dist_eq_norm]
    have h1 : |‖y - a‖ - ‖y - b‖| ≤ ‖a - b‖ := by
      have h := abs_norm_sub_norm_le (y - a) (y - b)
      rw [sub_sub_sub_cancel_left] at h; simpa [norm_sub_rev] using h
    have h2 : |η * ‖a - x₁‖ - η * ‖b - x₁‖| ≤ η * ‖a - b‖ := by
      rw [← mul_sub, abs_mul, abs_of_pos hη]
      exact mul_le_mul_of_nonneg_left (by
        have h := abs_norm_sub_norm_le (a - x₁) (b - x₁)
        rwa [sub_sub_sub_cancel_right] at h) hη.le
    calc |(‖y - a‖ + η * ‖a - x₁‖) - (‖y - b‖ + η * ‖b - x₁‖)|
        = |(‖y - a‖ - ‖y - b‖) + (η * ‖a - x₁‖ - η * ‖b - x₁‖)| := by ring_nf
      _ ≤ |‖y - a‖ - ‖y - b‖| + |η * ‖a - x₁‖ - η * ‖b - x₁‖| := abs_add_le _ _
      _ ≤ (Knn : ℝ) * ‖a - b‖ := by change _ ≤ (1 + η) * ‖a - b‖; linarith
  obtain ⟨ξ, hξ_sub, b, hb_norm, hsum⟩ :=
    zero_mem_mordukhovichSubdiffReal_add_mordukhovichNormalCone_of_lipschitzOnWith
      isAsplundSpace_of_hilbert hx₁ hf_min Filter.univ_mem hLip
      ⟨1, zero_lt_one, hS.inter Metric.isClosed_closedBall⟩
  have hb_eq : b = -ξ := eq_neg_of_add_eq_zero_right hsum
  have hyx₁ : y ≠ x₁ := fun h ↦ hy (h ▸ hx₁)
  have hbd := norm_sub_le_of_mem_mordukhovichSubdiffReal_dist_add hyx₁ hη.le hξ_sub
  let u₁ : H := (InnerProductSpace.toDual ℝ H).symm (-ξ)
  have hu₁ : u₁ ∈ clarkeNormalCone S x₁ :=
    mordukhovichNormalCone_subset_clarkeNormalCone (hb_eq ▸ hb_norm)
  have hiso : u₁ - ((‖y - x₁‖⁻¹ : ℝ) • (y - x₁)) =
      (InnerProductSpace.toDual ℝ H).symm
        ((-ξ) - ((‖y - x₁‖⁻¹ : ℝ) • innerSL ℝ (y - x₁))) := by
    have hmap : (InnerProductSpace.toDual ℝ H).symm
        ((‖y - x₁‖⁻¹ : ℝ) • innerSL ℝ (y - x₁)) = (‖y - x₁‖⁻¹ : ℝ) • (y - x₁) := by
      rw [map_smul]; congr 1; apply (InnerProductSpace.toDual ℝ H).injective
      rw [LinearIsometryEquiv.apply_symm_apply]; ext v; simp
    rw [map_sub, hmap]
  refine ⟨x₁, hx₁, u₁, hu₁, hdist_le, ?_⟩
  rw [hiso, LinearIsometryEquiv.norm_map]
  have hneg : (-ξ) - ((‖y - x₁‖⁻¹ : ℝ) • innerSL ℝ (y - x₁)) =
      -(ξ - (-((‖y - x₁‖⁻¹ : ℝ) • innerSL ℝ (y - x₁)))) := by abel
  rw [hneg, norm_neg]; exact hbd

/-- For any uniformly subsmooth set `S : Set H` and `x ∈ S`, the Clarke normal cone is regular and
`clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x = clarkeNormalCone S x ∩ closedBall 0 1`. -/
theorem clarkeGradSubdiff_infDist_eq_clarkeNormalCone_inter_closedBall
    {S : Set H} (hS : IsUniformlySubsmooth S) {x : H} (hx : x ∈ S) :
    clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x =
      clarkeNormalCone S x ∩ Metric.closedBall (0 : H) 1 := by
  refine Subset.antisymm (clarkeGradSubdiff_infDist_subset_clarkeNormalCone_inter_closedBall hx) ?_
  refine Subset.trans ?_
    (innerFrechetNormalCone_inter_closedBall_subset_clarkeGradSubdiff_infDist hx)
  rintro v ⟨hvN, hvB⟩; refine ⟨?_, hvB⟩; rw [mem_innerFrechetNormalCone_iff_exists_pos]
  refine ⟨hx, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := hS.2 ε hε
  refine ⟨δ, hδ, fun y hy hynorm ↦ ?_⟩
  have h0N : (0 : H) ∈ clarkeNormalCone S y ∩ Metric.closedBall (0 : H) 1 :=
    ⟨⟨hy, Metric.mem_polarCone_iff.2 fun w _ ↦ by simp⟩, by simp⟩
  have hineq := hsub x hx y hy (by simpa [norm_sub_rev] using hynorm) v ⟨hvN, hvB⟩ 0 h0N
  rw [sub_zero, norm_sub_rev] at hineq
  have hneg : ⟪v, x - y⟫_ℝ = -⟪v, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  linarith

private lemma near_unit_normal_of_notMem {S : Set H} (hS_ne : S.Nonempty)
    (hS_closed : IsClosed S) {y : H} (hy : y ∉ S) {η : ℝ} (hη : 0 < η) :
    ∃ x ∈ S, ∃ x_star ∈ clarkeNormalCone S x ∩ Metric.closedBall (0 : H) 1,
      ‖y - x‖ < Metric.infDist y S + η ∧
        ‖x_star - ((‖y - x‖⁻¹ : ℝ) • (y - x))‖ ≤ 2 * η := by
  obtain ⟨w₀, hw₀S, hw₀_lt⟩ := (Metric.infDist_lt_iff hS_ne).1
    (lt_add_of_pos_right (Metric.infDist y S) hη)
  obtain ⟨x, hxS, u, huN, hx_le, hu_diff⟩ :=
    exists_mem_clarkeNormalCone_near_infDist hS_closed hy hw₀S hη
  let r : ℝ := ‖y - x‖
  have hr_pos : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hy (h ▸ hxS))
  let n : H := (r⁻¹ : ℝ) • (y - x)
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le), ← show r = ‖y - x‖ from rfl,
      inv_mul_cancel₀ hr_pos.ne']
  have hu_norm : ‖u‖ ≤ 1 + η := by
    have h1 := norm_add_le (u - n) n; rw [sub_add_cancel, hn_norm] at h1; linarith
  let x_star : H := (1 + η)⁻¹ • u
  refine ⟨x, hxS, x_star, ⟨⟨hxS, ?_⟩, ?_⟩,
    hx_le.trans_lt (by simpa [dist_eq_norm] using hw₀_lt), ?_⟩
  · rw [Metric.mem_polarCone_iff]
    intro h hh; change ⟪(1 + η)⁻¹ • u, h⟫_ℝ ≤ 0; rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (by positivity))
      ((Metric.mem_polarCone_iff.1 huN.2) h hh)
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 (by positivity)), inv_mul_le_iff₀ (by positivity)]
    linarith
  · have hsplit : x_star - n = (u - n) - (η / (1 + η)) • u := by
      dsimp [x_star]
      have hcoef : (1 : ℝ) - η / (1 + η) = (1 + η)⁻¹ := by
        have hpos : (0 : ℝ) < 1 + η := by positivity
        field_simp; ring
      rw [← hcoef, sub_smul, one_smul]; abel
    have hnorm2 : ‖(η / (1 + η)) • u‖ ≤ η := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hu_norm hη.le
    calc ‖x_star - n‖ ≤ ‖u - n‖ + ‖(η / (1 + η)) • u‖ := by rw [hsplit]; exact norm_sub_le _ _
      _ ≤ η + η := add_le_add hu_diff hnorm2
      _ = 2 * η := by ring

private lemma infDist_add_smul_sub_le_neg_alpha {S : Set H} (hS_closed : IsClosed S)
    {z : H} (hz : z ∉ S) {x₀ x₀_star n₀ : H} {r₀ ε α₀ : ℝ}
    (hx₀ : x₀ ∈ S) (hr₀ : r₀ = ‖z - x₀‖) (hn₀ : n₀ = (r₀⁻¹ : ℝ) • (z - x₀))
    (hx₀_mem : x₀_star ∈ clarkeNormalCone S x₀ ∩ Metric.closedBall (0 : H) 1)
    (hx₀_diff : ‖x₀_star - n₀‖ ≤ 2 * (ε / 16))
    (hε_pos : 0 < ε) (hε_le : ε ≤ (1 - α₀) / 8) (hα₀_pos : 0 < α₀) (hα₀ : α₀ < 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hr₀_lt : r₀ < 3 * δ / 8)
    (hsub : ∀ x₁ ∈ S, ∀ x₂ ∈ S, ‖x₁ - x₂‖ < δ →
      ∀ x₁' ∈ clarkeNormalCone S x₁ ∩ Metric.closedBall (0 : H) 1,
      ∀ x₂' ∈ clarkeNormalCone S x₂ ∩ Metric.closedBall (0 : H) 1,
        -(ε * ‖x₁ - x₂‖) ≤ ⟪x₁' - x₂', x₁ - x₂⟫_ℝ) :
    clarkeDirDeriv (fun w ↦ Metric.infDist w S) z (-n₀) ≤ ((-α₀ : ℝ) : EReal) := by
  have hd_pos : 0 < Metric.infDist z S :=
    lt_of_le_of_ne Metric.infDist_nonneg fun h ↦
      hz ((hS_closed.mem_iff_infDist_zero ⟨x₀, hx₀⟩).2 h.symm)
  have hr₀_pos : 0 < r₀ := by rw [hr₀]; exact norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hz (h ▸ hx₀))
  have hn₀_norm : ‖n₀‖ = 1 := by
    rw [hn₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₀_pos.le), ← hr₀,
      inv_mul_cancel₀ hr₀_pos.ne']
  have hε_lt1 : ε < 1 / 4 := by linarith
  let η : ℝ := min (ε / 16) (min (δ / 16) (Metric.infDist z S / 16))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_le_eps : η ≤ ε / 16 := min_le_left _ _
  have hη_le_delta : η ≤ δ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  let r_ball : ℝ := min (η * Metric.infDist z S) (min (δ / 16) (Metric.infDist z S / 4))
  have hr_ball_pos : 0 < r_ball := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let t_max : ℝ := min ε (min (Metric.infDist z S / 4) (ε * (Metric.infDist z S / 8)))
  have ht_max_pos : 0 < t_max := lt_min hε_pos (lt_min (by positivity) (by positivity))
  rw [clarkeDirDeriv_def]
  refine ereal_limsup_le_of_eventually_le'' ?_
  filter_upwards [Filter.prod_mem_prod (Metric.ball_mem_nhds z hr_ball_pos)
    (Ioo_mem_nhdsGT ht_max_pos)] with p ⟨hy_ball, ht_pos, ht_lt⟩
  have hyz_norm : ‖p.1 - z‖ < r_ball := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
  have hy_dist_lo : 3 * Metric.infDist z S / 4 < Metric.infDist p.1 S := by
    have h1 : Metric.infDist z S ≤ Metric.infDist p.1 S + dist z p.1 :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_comm, dist_eq_norm] at h1
    have h2 : ‖p.1 - z‖ < Metric.infDist z S / 4 :=
      hyz_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hy_not : p.1 ∉ S := fun hmem ↦ by
    rw [Metric.infDist_zero_of_mem hmem] at hy_dist_lo; linarith
  let ηy : ℝ := min η (p.2 ^ 2)
  have hηy_pos : 0 < ηy := lt_min hη_pos (sq_pos_of_pos ht_pos)
  obtain ⟨xy, hxyS, xy_star, hxy_star_mem, hry_hi, hxy_star_diff⟩ :=
    near_unit_normal_of_notMem ⟨x₀, hx₀⟩ hS_closed hy_not hηy_pos
  let ry : ℝ := ‖p.1 - xy‖
  have hry_lo : Metric.infDist p.1 S ≤ ry := by
    simpa [ry, dist_eq_norm] using Metric.infDist_le_dist_of_mem hxyS
  have hry_pos : 0 < ry := lt_of_lt_of_le (by linarith) hry_lo
  have hy_dist_hi : Metric.infDist p.1 S < Metric.infDist z S + δ / 16 := by
    have h1 : Metric.infDist p.1 S ≤ Metric.infDist z S + dist p.1 z :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_eq_norm] at h1
    have h2 : ‖p.1 - z‖ < δ / 16 := hyz_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hry_lt_delta : ry < Metric.infDist z S + δ / 8 := by
    have : ηy ≤ δ / 16 := (min_le_left _ _).trans hη_le_delta; linarith
  let ny : H := (ry⁻¹ : ℝ) • (p.1 - xy)
  have hny_norm : ‖ny‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hry_pos.le), ← show ry = ‖p.1 - xy‖ from rfl,
      inv_mul_cancel₀ hry_pos.ne']
  have hxx_split : x₀ - xy = (x₀ - z) + (z - p.1) + (p.1 - xy) := by abel
  have hxx_lt : ‖x₀ - xy‖ < δ := by
    have h1 : ‖x₀ - z‖ < 3 * δ / 8 := by rwa [norm_sub_rev, ← hr₀]
    have h2 : ‖z - p.1‖ < δ / 16 := by
      rw [norm_sub_rev]; exact hyz_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : ‖p.1 - xy‖ < 3 * δ / 8 + δ / 8 := by
      have : Metric.infDist z S ≤ r₀ := by
        simpa [hr₀, dist_eq_norm] using Metric.infDist_le_dist_of_mem hx₀
      linarith [hry_lt_delta]
    have htri : ‖x₀ - xy‖ ≤ ‖x₀ - z‖ + ‖z - p.1‖ + ‖p.1 - xy‖ := by
      rw [hxx_split]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hsub_ineq := hsub x₀ hx₀ xy hxyS hxx_lt x₀_star hx₀_mem xy_star hxy_star_mem
  have hxx_le : ‖x₀ - xy‖ ≤ r₀ + ry + ‖z - p.1‖ := by
    have htri : ‖x₀ - xy‖ ≤ ‖x₀ - z‖ + ‖z - p.1‖ + ‖p.1 - xy‖ := by
      rw [hxx_split]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hry : ry = ‖p.1 - xy‖ := rfl
    rw [norm_sub_rev x₀ z, ← hr₀] at htri
    linarith only [htri, hry]
  have hdiff_star : ‖(x₀_star - xy_star) - (n₀ - ny)‖ ≤ ε / 4 := by
    have h2 : ‖xy_star - ny‖ ≤ 2 * (ε / 16) := hxy_star_diff.trans
      (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hη_le_eps) zero_le_two)
    rw [show (x₀_star - xy_star) - (n₀ - ny) = (x₀_star - n₀) - (xy_star - ny) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hinner_diff : -((5 / 4 * ε) * ‖x₀ - xy‖) ≤ ⟪n₀ - ny, x₀ - xy⟫_ℝ := by
    have h1 : ⟪n₀ - ny, x₀ - xy⟫_ℝ =
        ⟪x₀_star - xy_star, x₀ - xy⟫_ℝ + ⟪n₀ - ny - (x₀_star - xy_star), x₀ - xy⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    have hcs : ⟪(x₀_star - xy_star) - (n₀ - ny), x₀ - xy⟫_ℝ ≤ (ε / 4) * ‖x₀ - xy‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdiff_star (norm_nonneg _))
    rw [show ⟪n₀ - ny - (x₀_star - xy_star), x₀ - xy⟫_ℝ =
        -⟪(x₀_star - xy_star) - (n₀ - ny), x₀ - xy⟫_ℝ by rw [← inner_neg_left, neg_sub]] at h1
    linarith
  have hvec_id : x₀ - xy = ry • ny - r₀ • n₀ + (z - p.1) := by
    have hz₀ : z - x₀ = r₀ • n₀ := by rw [hn₀, smul_smul, mul_inv_cancel₀ hr₀_pos.ne', one_smul]
    have hpy : p.1 - xy = ry • ny := by rw [smul_smul, mul_inv_cancel₀ hry_pos.ne', one_smul]
    calc x₀ - xy = (z - (z - x₀)) - (p.1 - (p.1 - xy)) := by abel
      _ = ry • ny - r₀ • n₀ + (z - p.1) := by rw [hz₀, hpy]; abel
  have hinner_id : ⟪n₀ - ny, x₀ - xy⟫_ℝ =
      -(r₀ + ry) * (1 - ⟪n₀, ny⟫_ℝ) + ⟪n₀ - ny, z - p.1⟫_ℝ := by
    have hn₀n₀ : ⟪n₀, n₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn₀_norm, one_pow]
    have hnny : ⟪ny, ny⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hny_norm, one_pow]
    have ha : ⟪n₀, ry • ny - r₀ • n₀⟫_ℝ = ry * ⟪n₀, ny⟫_ℝ - r₀ := by
      rw [inner_sub_right, real_inner_smul_right n₀ ny ry, real_inner_smul_right n₀ n₀ r₀,
        hn₀n₀, mul_one]
    have hb : ⟪ny, ry • ny - r₀ • n₀⟫_ℝ = ry - r₀ * ⟪n₀, ny⟫_ℝ := by
      rw [inner_sub_right, real_inner_smul_right ny ny ry, real_inner_smul_right ny n₀ r₀,
        hnny, mul_one, real_inner_comm ny n₀]
    rw [hvec_id, inner_add_right, inner_sub_left, ha, hb]; ring
  have hz_p_le : ‖z - p.1‖ ≤ η * (r₀ + ry) := by
    have h1 : ‖z - p.1‖ < η * Metric.infDist z S := by
      rw [norm_sub_rev]; exact hyz_norm.trans_le (min_le_left _ _)
    have h2 : Metric.infDist z S ≤ r₀ := by
      simpa [hr₀, dist_eq_norm] using Metric.infDist_le_dist_of_mem hx₀
    have h3 : η * Metric.infDist z S ≤ η * (r₀ + ry) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, hry_pos]) hη_pos.le
    linarith only [h1, h2, h3, hη_pos]
  have hinner_zp : ⟪n₀ - ny, z - p.1⟫_ℝ ≤ 2 * η * (r₀ + ry) := by
    have hn_diff : ‖n₀ - ny‖ ≤ 2 :=
      (norm_sub_le n₀ ny).trans (by rw [hn₀_norm, hny_norm]; norm_num)
    exact (real_inner_le_norm _ _).trans (by
      simpa [mul_assoc] using mul_le_mul hn_diff hz_p_le (norm_nonneg _) (by norm_num))
  have hr_sum_pos : 0 < r₀ + ry := by positivity
  have hone_sub : (1 - ⟪n₀, ny⟫_ℝ) * (r₀ + ry) ≤ (3 / 2 * ε) * (r₀ + ry) := by
    have hxx_bd : ‖x₀ - xy‖ ≤ (1 + η) * (r₀ + ry) := by linarith only [hxx_le, hz_p_le]
    have hle1 : (r₀ + ry) * (1 - ⟪n₀, ny⟫_ℝ) ≤ (5 / 4 * ε) * ‖x₀ - xy‖ + 2 * η * (r₀ + ry) := by
      rw [hinner_id] at hinner_diff; linarith only [hinner_diff, hinner_zp]
    have hle2 : (5 / 4 * ε) * ‖x₀ - xy‖ + 2 * η * (r₀ + ry) ≤
        ((5 / 4 * ε) * (1 + η) + 2 * η) * (r₀ + ry) := by
      have := mul_le_mul_of_nonneg_left hxx_bd (by positivity : 0 ≤ 5 / 4 * ε)
      linarith only [this]
    have hη_bound : (5 / 4 * ε) * (1 + η) + 2 * η ≤ 3 / 2 * ε := by
      have hη1 : η ≤ 1 / 16 := hη_le_eps.trans (by linarith only [hε_lt1])
      have h1 : (5 / 4 * ε) * (1 + η) ≤ (5 / 4 * ε) * (1 + 1 / 16) :=
        mul_le_mul_of_nonneg_left (by linarith only [hη1]) (by positivity)
      have h2 : (5 / 4 * ε) * (1 + 1 / 16) = (85 / 64) * ε := by ring
      calc (5 / 4 * ε) * (1 + η) + 2 * η
          ≤ (85 / 64) * ε + 2 * (ε / 16) :=
            add_le_add (h1.trans h2.le) (mul_le_mul_of_nonneg_left hη_le_eps zero_le_two)
        _ ≤ 3 / 2 * ε := by linarith only [hε_pos]
    rw [mul_comm (1 - ⟪n₀, ny⟫_ℝ) (r₀ + ry)]
    exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_right hη_bound hr_sum_pos.le))
  have hny_n₀ : 1 - 3 / 2 * ε ≤ ⟪ny, n₀⟫_ℝ := by
    rw [real_inner_comm]; have hdiv := (mul_le_mul_iff_left₀ hr_sum_pos).1 hone_sub
    linarith only [hdiv]
  let u : ℝ := ‖ry • ny - p.2 • n₀‖
  have ht_ry : p.2 ≤ (ε / 4) * ry := by
    have ht1 : p.2 < ε * (Metric.infDist z S / 8) :=
      ht_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h34 : Metric.infDist z S / 8 ≤ ry / 4 := by linarith only [hy_dist_lo, hry_lo, hd_pos]
    exact ht1.le.trans (by simpa [mul_div_assoc, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
      using mul_le_mul_of_nonneg_left h34 hε_pos.le)
  have hu_le : u ≤ ry + p.2 := (norm_sub_le _ _).trans (by
    rw [norm_smul, Real.norm_of_nonneg hry_pos.le, hny_norm, mul_one,
      norm_smul, Real.norm_of_nonneg ht_pos.le, hn₀_norm, mul_one])
  have hu_ry_le : u + ry ≤ (2 + ε / 4) * ry := by linarith only [hu_le, ht_ry]
  have hu_ry_pos : 0 < u + ry := by have : 0 ≤ u := norm_nonneg _; positivity
  have hu_sq : u ^ 2 - ry ^ 2 = -2 * p.2 * ry * ⟪ny, n₀⟫_ℝ + p.2 ^ 2 := by
    dsimp [u]
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hry_pos.le, hny_norm, mul_one,
      norm_smul, Real.norm_of_nonneg ht_pos.le, hn₀_norm, mul_one, real_inner_smul_left,
      real_inner_smul_right]; ring
  have hnum_le : -2 * p.2 * ry * ⟪ny, n₀⟫_ℝ + p.2 ^ 2 ≤ -(p.2 * ry * (2 - 13 / 4 * ε)) := by
    have h1 : -2 * p.2 * ry * ⟪ny, n₀⟫_ℝ ≤ -2 * p.2 * ry * (1 - 3 / 2 * ε) := by
      have hm := mul_le_mul_of_nonneg_left hny_n₀ (by positivity : 0 ≤ 2 * p.2 * ry)
      linarith only [hm]
    have h2 : p.2 ^ 2 ≤ p.2 * ((ε / 4) * ry) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left ht_ry ht_pos.le
    linarith only [h1, h2]
  have h2_13_nonneg : 0 ≤ 2 - 13 / 4 * ε := by linarith only [hε_lt1]
  have hfrac_le : (u ^ 2 - ry ^ 2) / (u + ry) ≤
      -(p.2 * ry * (2 - 13 / 4 * ε)) / ((2 + ε / 4) * ry) := by
    have h1 := div_le_div_of_nonneg_right (hu_sq ▸ hnum_le) hu_ry_pos.le
    have hpos_num : 0 ≤ p.2 * ry * (2 - 13 / 4 * ε) :=
      mul_nonneg (mul_nonneg ht_pos.le hry_pos.le) h2_13_nonneg
    have hdiv_ge := div_le_div_of_nonneg_left hpos_num hu_ry_pos hu_ry_le
    rw [neg_div] at h1 ⊢; linarith only [h1, hdiv_ge]
  have hdist_u : Metric.infDist (p.1 + p.2 • (-n₀)) S ≤ u := by
    have h1 : Metric.infDist (p.1 + p.2 • (-n₀)) S ≤ ‖(p.1 + p.2 • (-n₀)) - xy‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxyS
    have heq : (p.1 + p.2 • (-n₀)) - xy = ry • ny - p.2 • n₀ := by
      have hpy : p.1 - xy = ry • ny := by rw [smul_smul, mul_inv_cancel₀ hry_pos.ne', one_smul]
      calc (p.1 + p.2 • (-n₀)) - xy = (p.1 - xy) - p.2 • n₀ := by rw [smul_neg]; abel
        _ = ry • ny - p.2 • n₀ := by rw [hpy]
    rwa [heq] at h1
  have hdiff_ry : u - ry = (u ^ 2 - ry ^ 2) / (u + ry) := by
    rw [show u ^ 2 - ry ^ 2 = (u - ry) * (u + ry) by ring, mul_div_cancel_right₀ _ hu_ry_pos.ne']
  have hry_dist : ry - Metric.infDist p.1 S ≤ p.2 ^ 2 := by
    have : ηy ≤ p.2 ^ 2 := min_le_right _ _; linarith only [hry_hi, this]
  have hquot_split :
      (Metric.infDist (p.1 + p.2 • (-n₀)) S - Metric.infDist p.1 S) / p.2 ≤
        (u - ry) / p.2 + p.2 := by
    rw [div_le_iff₀ ht_pos]
    have h2 : ((u - ry) / p.2 + p.2) * p.2 = (u - ry) + p.2 ^ 2 := by field_simp
    have h3 : Metric.infDist (p.1 + p.2 • (-n₀)) S - Metric.infDist p.1 S ≤
        (u - ry) + p.2 ^ 2 := by linarith only [hdist_u, hry_dist]
    linarith only [h2, h3]
  have hdiv_ry : -(p.2 * ry * (2 - 13 / 4 * ε)) / ((2 + ε / 4) * ry) / p.2 =
      -(2 - 13 / 4 * ε) / (2 + ε / 4) := by
    have h2eps : 2 + ε / 4 ≠ 0 := by positivity
    field_simp [hry_pos.ne', ht_pos.ne', h2eps]
  have hratio_le : -(2 - 13 / 4 * ε) / (2 + ε / 4) ≤ -(1 - 2 * ε) := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity : 0 < 2 + ε / 4)]
    nlinarith [sq_nonneg ε]
  have ht_eps : p.2 ≤ ε := ht_lt.le.trans (min_le_left _ _)
  have hstep1 : (u - ry) / p.2 ≤ -(2 - 13 / 4 * ε) / (2 + ε / 4) := by
    rw [hdiff_ry, ← hdiv_ry]; exact div_le_div_of_nonneg_right hfrac_le ht_pos.le
  have hfinal : (Metric.infDist (p.1 + p.2 • (-n₀)) S - Metric.infDist p.1 S) / p.2 ≤ -α₀ :=
    calc (Metric.infDist (p.1 + p.2 • (-n₀)) S - Metric.infDist p.1 S) / p.2
        ≤ (u - ry) / p.2 + p.2 := hquot_split
      _ ≤ -(2 - 13 / 4 * ε) / (2 + ε / 4) + ε := add_le_add hstep1 ht_eps
      _ ≤ -(1 - 2 * ε) + ε := add_le_add hratio_le le_rfl
      _ ≤ -α₀ := by linarith only [hε_le, hα₀]
  exact EReal.coe_le_coe_iff.2 hfinal

/-- **Jourani–Vilches lower bound (`[JV-alpha]` Proposition 3.9)**: if an indexed family
`S : ι → Set H` of nonempty closed subsets of a real Hilbert space `H` is equi-uniformly
subsmooth, then for every `α₀ ∈ (0, 1)`, there exists `ρ > 0` such that `S` is positively `α₀`-far
on `openTube (S i) (ENNReal.ofReal ρ)` uniformly in `i : ι`. -/
theorem exists_pos_isPositivelyAlphaFarFamily_of_isEquiUniformlySubsmooth {ι : Type*}
    {S : ι → Set H} (hS_ne : ∀ i, (S i).Nonempty) (hS : IsEquiUniformlySubsmooth S)
    {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsPositivelyAlphaFarFamily α₀ (ENNReal.ofReal ρ) S := by
  let ε : ℝ := (1 - α₀) / 8
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ, hδ_pos, hsub⟩ := hS.2 ε hε_pos
  refine ⟨δ / 4, by positivity, hα₀_pos, hα₀_lt.le, ENNReal.ofReal_pos.2 (by positivity),
    fun i ↦ ⟨hS_ne i, hS.1 i⟩, fun i z hz ↦ ?_⟩
  rw [mem_openTube_ofReal_iff (by positivity)] at hz
  have hz_not : z ∉ S i := fun hmem ↦ by
    rw [Metric.infDist_zero_of_mem hmem] at hz; linarith [hz.1]
  let η₀ : ℝ := min (ε / 16) (δ / 16)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  obtain ⟨x₀, hx₀S, x₀_star, hx₀_star_mem, hx₀_lt, hx₀_star_diff⟩ :=
    near_unit_normal_of_notMem (hS_ne i) (hS.1 i) hz_not hη₀_pos
  let r₀ : ℝ := ‖z - x₀‖
  have hr₀_pos : 0 < r₀ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hz_not (h ▸ hx₀S))
  have hr₀_lt : r₀ < 3 * δ / 8 := by
    have : η₀ ≤ δ / 16 := min_le_right _ _; dsimp [r₀]; linarith [hx₀_lt, hz.2]
  let n₀ : H := (r₀⁻¹ : ℝ) • (z - x₀)
  have hn₀_norm : ‖n₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr₀_pos.le), ← show r₀ = ‖z - x₀‖ from rfl,
      inv_mul_cancel₀ hr₀_pos.ne']
  have hx₀_diff' : ‖x₀_star - n₀‖ ≤ 2 * (ε / 16) :=
    hx₀_star_diff.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
  have hdir := infDist_add_smul_sub_le_neg_alpha (hS.1 i) hz_not hx₀S rfl rfl
    hx₀_star_mem hx₀_diff' hε_pos le_rfl hα₀_pos hα₀_lt hδ_pos hr₀_lt (hsub i)
  refine (Metric.le_infDist
    ((isLocallyLipschitzWithAt_infDist' (S i) z).nonempty_clarkeGradSubdiff)).2 ?_
  intro g hg
  have hinner : ⟪g, -n₀⟫_ℝ ≤ -α₀ := EReal.coe_le_coe_iff.1 ((hg (-n₀)).trans hdir)
  have hcs : α₀ ≤ ‖g‖ * ‖n₀‖ := by
    have hpos_inner : α₀ ≤ ⟪g, n₀⟫_ℝ := by rw [inner_neg_right] at hinner; linarith
    exact hpos_inner.trans (real_inner_le_norm g n₀)
  rw [hn₀_norm, mul_one] at hcs
  simpa [dist_zero_left] using hcs

/-- Single-set form of `[JV-alpha]` Proposition 3.9: every uniformly subsmooth nonempty closed
proper subset `S ⊂ H` is positively `α₀`-far for every `α₀ ∈ (0, 1)` on some open tube
`openTube S (ENNReal.ofReal ρ)` (`ρ > 0`). -/
theorem exists_pos_isPositivelyAlphaFar_of_isUniformlySubsmooth {S : Set H}
    (hS_ne : S.Nonempty) (hS_proper : S ≠ Set.univ) (hS : IsUniformlySubsmooth S)
    {α₀ : ℝ} (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsPositivelyAlphaFar α₀ (ENNReal.ofReal ρ) S := by
  let fam : Unit → Set H := fun _ ↦ S
  have hfam : IsEquiUniformlySubsmooth fam := ⟨fun _ ↦ hS.1, fun ε hε ↦
    let ⟨δ, hδ, h⟩ := hS.2 ε hε; ⟨δ, hδ, fun _ ↦ h⟩⟩
  obtain ⟨ρ, hρ, hfar⟩ := exists_pos_isPositivelyAlphaFarFamily_of_isEquiUniformlySubsmooth
    (fun _ ↦ hS_ne) hfam hα₀_pos hα₀_lt
  exact ⟨ρ, hρ, hfar.1, hfar.2.1, hfar.2.2.1, hS_ne, hS.1, hS_proper, hfar.2.2.2.2 ()⟩

/-- Sweeping-process corollary of `[JV-alpha]` Proposition 3.9: if `Real.sqrt L < α₀ < 1` and
`S : ι → Set H` is equi-uniformly subsmooth with nonempty values, then there exists `ρ > 0` such
that `IsPositivelyAlphaFarFamily α₀ (ENNReal.ofReal ρ) S`. -/
theorem exists_pos_isPositivelyAlphaFarFamily_of_sqrt_lt {ι : Type*} {S : ι → Set H}
    (hS_ne : ∀ i, (S i).Nonempty) (hS : IsEquiUniformlySubsmooth S)
    {L α₀ : ℝ} (hα₀_lo : Real.sqrt L < α₀) (hα₀_lt : α₀ < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ IsPositivelyAlphaFarFamily α₀ (ENNReal.ofReal ρ) S :=
  exists_pos_isPositivelyAlphaFarFamily_of_isEquiUniformlySubsmooth hS_ne hS
    (lt_of_le_of_lt (Real.sqrt_nonneg L) hα₀_lo) hα₀_lt

end CompleteAlphaFar
end AlphaFarAndSubsmooth
end VariationalAnalysis
