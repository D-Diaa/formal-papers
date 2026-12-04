/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.Nuclear

import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import PaperLib.Analysis.LocallyConvex.OpenMapping.NonmeagreRange

/-!
# Quotient Permanence of Schwartz Spaces and Compact/Bounded Lifting in Fréchet–Schwartz Spaces

This module establishes quotient permanence for Schwartz locally convex spaces together with
the elementary Cantor-tree compact-set lifting theorem for quotients of Fréchet spaces and
Grothendieck's bounded-set lifting theorem for quotients and continuous linear surjections of
Fréchet–Schwartz and nuclear Fréchet spaces over `[RCLike 𝕜]`:

1. **Schwartz quotient permanence (`IsSchwartzSpace.quotient`)**: every quotient `E ⧸ M` of a
   polynormable Schwartz space `E` is again a Schwartz space.
2. **Fréchet compact-set lifting (`IsFrechetSpace.exists_isCompact_image_mkQ_eq`)**: every
   compact subset `K` of a quotient `E ⧸ M` of a Fréchet space `E` by a closed submodule `M`
   lifts to a compact subset `K' ⊆ E` with `M.mkQ '' K' = K`.
3. **Grothendieck's Fréchet–Schwartz and nuclear Fréchet bounded-set lifting**: every von Neumann
   bounded subset of `E ⧸ M` (or of a Fréchet codomain `Q` under a continuous linear surjection
   `q : E →L[𝕜] Q`) is contained in the image of a compact (hence von Neumann bounded) subset
   of `E`.

## Main declarations

- `IsSchwartzSpace.quotient`: every quotient `E ⧸ M` of a polynormable Schwartz space over
  `[RCLike 𝕜]` is a Schwartz space.
- `IsFrechetSpace.exists_isCompact_image_mkQ_eq`: every compact subset of `E ⧸ M` (for a Fréchet
  space `E` and closed submodule `M`) is the exact image under `M.mkQ` of a compact subset of `E`.
- `IsFrechetSpace.exists_isCompact_subset_image_mkQ_of_isVonNBounded`,
  `IsFrechetSpace.exists_isVonNBounded_subset_image_mkQ_of_isSchwartz`: Grothendieck's
  compact and bounded lifting theorems for quotients of Fréchet–Schwartz spaces.
- `IsNuclearSpace.exists_isCompact_subset_image_mkQ_of_isVonNBounded`,
  `IsNuclearSpace.exists_isVonNBounded_subset_image_mkQ`: specializations to nuclear Fréchet
  spaces.
- `ContinuousLinearMap.exists_isCompact_subset_image_of_isFrechet_isSchwartz`,
  `ContinuousLinearMap.exists_isCompact_subset_image_of_isFrechet_isNuclear`: bounded-set lifting
  along continuous linear surjections from Fréchet–Schwartz (resp. nuclear Fréchet) spaces onto
  Fréchet spaces.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Uniformity

/-! ### Quotient permanence of Schwartz spaces -/

section SchwartzQuotient

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- **Quotient permanence of Schwartz spaces**: every quotient `E ⧸ M` of a polynormable Schwartz
space `E` over `[RCLike 𝕜]` is again a Schwartz space. -/
theorem IsSchwartzSpace.quotient [PolynormableSpace 𝕜 E] [h : IsSchwartzSpace 𝕜 E]
    (M : Submodule 𝕜 E) : IsSchwartzSpace 𝕜 (E ⧸ M) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  refine ⟨fun pQ hpQ ↦ ?_⟩
  let p : Seminorm 𝕜 E := pQ.comp M.mkQ
  have hp : Continuous p := hpQ.comp M.continuous_mkQ
  obtain ⟨r, hr, hpr, hcomp⟩ := h.exists_le_isCompactOperator p hp
  let rQ : Seminorm 𝕜 (E ⧸ M) := r.quotient M
  have hrQ : Continuous rQ := Seminorm.continuous_quotient hr M
  have hpQrQ : pQ ≤ rQ := (r.quotient_le_iff M pQ).mpr hpr
  refine ⟨rQ, hrQ, hpQrQ, ?_⟩
  let Φ : p.LocalCompletion →L[𝕜] pQ.LocalCompletion :=
    p.localCompletionLift (pQ.toLocalCompletion.comp M.mkQ) 1 fun x ↦ by
      simp [p]
  have hK_compact : IsCompact (Φ '' closure (Seminorm.localLinkingOfLe hpr ''
      Metric.closedBall 0 1)) :=
    (hcomp.isCompact_closure_image_closedBall 1).image Φ.continuous
  have hsub : Seminorm.localLinkingOfLe hpQrQ '' Metric.ball 0 1 ⊆
      closure (Φ '' (Seminorm.localLinkingOfLe hpr '' Metric.closedBall 0 1)) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min ((1 - ‖z‖) / 2) ε
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hz)) hε
    obtain ⟨w, ⟨q, rfl⟩, hw_dist⟩ := Metric.mem_closure_iff.mp
      (rQ.denseRange_toLocalCompletion z) δ hδ_pos
    have hdist_lt : ‖z - rQ.toLocalCompletion q‖ < δ := by
      simpa only [dist_eq_norm] using hw_dist
    have hrQ_lt : rQ q < 1 := by
      have h1 : ‖rQ.toLocalCompletion q‖ ≤ ‖z‖ + ‖z - rQ.toLocalCompletion q‖ := by
        simpa only [norm_sub_rev] using norm_le_norm_add_norm_sub' (rQ.toLocalCompletion q) z
      rw [Seminorm.norm_toLocalCompletion] at h1
      have hδ1 : δ ≤ (1 - ‖z‖) / 2 := min_le_left _ _
      linarith
    obtain ⟨x, hx_mkQ, hrx_lt⟩ := Seminorm.exists_mkQ_eq_lt_of_quotient_lt hrQ_lt
    refine ⟨Φ (Seminorm.localLinkingOfLe hpr (r.toLocalCompletion x)),
      ⟨_, ⟨r.toLocalCompletion x, ?_, rfl⟩, rfl⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, Seminorm.norm_toLocalCompletion]
      exact hrx_lt.le
    · have hΦ_eq : Φ (Seminorm.localLinkingOfLe hpr (r.toLocalCompletion x)) =
          Seminorm.localLinkingOfLe hpQrQ (rQ.toLocalCompletion q) := by
        rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion,
          Seminorm.localLinkingOfLe_apply_toLocalCompletion]
        change p.localCompletionLift (pQ.toLocalCompletion.comp M.mkQ) 1 _
          (p.toLocalCompletion x) = pQ.toLocalCompletion q
        rw [Seminorm.localCompletionLift_apply_toLocalCompletion, LinearMap.comp_apply, hx_mkQ]
      rw [hΦ_eq, dist_eq_norm, ← map_sub]
      calc
        ‖Seminorm.localLinkingOfLe hpQrQ (z - rQ.toLocalCompletion q)‖
          ≤ ‖z - rQ.toLocalCompletion q‖ := Seminorm.norm_localLinkingOfLe_apply_le hpQrQ _
        _ < δ := hdist_lt
        _ ≤ ε := min_le_right _ _
  have hsub_K : Seminorm.localLinkingOfLe hpQrQ '' Metric.ball 0 1 ⊆
      Φ '' closure (Seminorm.localLinkingOfLe hpr '' Metric.closedBall 0 1) := by
    refine hsub.trans ?_
    exact closure_minimal (image_mono subset_closure) hK_compact.isClosed
  exact (isCompactOperator_iff_image_ball_subset_compact
    (Seminorm.localLinkingOfLe hpQrQ).toLinearMap zero_lt_one).mpr
    ⟨_, hK_compact, hsub_K⟩

end SchwartzQuotient

/-! ### Compact-set lifting for quotients of Fréchet spaces -/

section FrechetCompactLifting

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]

/-- Openness of an open seminorm ball centered at any point in a topological additive group. -/
private lemma isOpen_seminorm_ball {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] {p : Seminorm 𝕜 F} (hp : Continuous p) (x : F) (r : ℝ) :
    IsOpen (p.ball x r) := by
  have hset : p.ball x r = (fun y ↦ p (y - x)) ⁻¹' Set.Iio r := by
    ext y
    simp [Seminorm.mem_ball]
  rw [hset]
  exact isOpen_Iio.preimage (hp.comp (continuous_id.sub continuous_const))

/-- Auxiliary inductive covering step for compact-set lifting in a Fréchet quotient. -/
private lemma exists_cover_step [IsTopologicalAddGroup E] {M : Submodule 𝕜 E}
    {p : ℕ → Seminorm 𝕜 E} (hp_cont : ∀ n, Continuous (p n)) {K : Set (E ⧸ M)} (hK : IsCompact K)
    {n : ℕ} {F : Finset E}
    (hF_cover : K ⊆ ⋃ x ∈ F, ((p n).quotient M).ball (M.mkQ x) ((1 / 2 : ℝ) ^ (n + 1))) :
    ∃ G : Finset E,
      (∀ y ∈ G, M.mkQ y ∈ K) ∧
      K ⊆ ⋃ y ∈ G, ((p (n + 1)).quotient M).ball (M.mkQ y) ((1 / 2 : ℝ) ^ (n + 2)) ∧
      (∀ y ∈ G, ∃ x ∈ F, p n (y - x) < (1 / 2 : ℝ) ^ n) := by
  classical
  have hcontQ : ∀ m, Continuous ((p m).quotient M) := fun m ↦
    Seminorm.continuous_quotient (hp_cont m) M
  let r : ℝ := (1 / 2 : ℝ) ^ (n + 2)
  have hr_pos : 0 < r := by positivity
  have hopen : ∀ q : E ⧸ M, IsOpen (((p (n + 1)).quotient M).ball q r) := fun q ↦
    isOpen_seminorm_ball (hcontQ (n + 1)) q r
  have hcovK : K ⊆ ⋃ q ∈ K, ((p (n + 1)).quotient M).ball q r := fun q hq ↦
    mem_biUnion hq (Seminorm.mem_ball_self _ hr_pos)
  obtain ⟨t, htK, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image (fun q _ ↦ hopen q) hcovK
  let tFin : Finset (E ⧸ M) := ht_fin.toFinset
  have hlifts : ∀ q ∈ tFin, ∃ y : E, M.mkQ y = q ∧ ∃ x ∈ F, p n (y - x) < (1 / 2 : ℝ) ^ n := by
    intro q hqt
    have hqK : q ∈ K := htK (ht_fin.mem_toFinset.mp hqt)
    obtain ⟨x, hxF, hxq⟩ := mem_iUnion₂.mp (hF_cover hqK)
    rw [Seminorm.mem_ball] at hxq
    have hlt : (p n).quotient M (q - M.mkQ x) < (1 / 2 : ℝ) ^ n := by
      have hhalf : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
        linarith
      exact hxq.trans hhalf
    obtain ⟨d, hd_mkQ, hpd⟩ := Seminorm.exists_mkQ_eq_lt_of_quotient_lt hlt
    refine ⟨x + d, ?_, x, hxF, ?_⟩
    · rw [map_add, hd_mkQ, add_sub_cancel]
    · simpa only [add_sub_cancel_left] using hpd
  choose g hg_mkQ hg_anc using fun q : tFin ↦ hlifts q.1 q.2
  refine ⟨tFin.attach.image g, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    rw [hg_mkQ q]
    exact htK (ht_fin.mem_toFinset.mp q.2)
  · intro q hqK
    obtain ⟨q₀, hq₀t, hqq₀⟩ := mem_iUnion₂.mp (ht_cov hqK)
    have hq₀Fin : q₀ ∈ tFin := ht_fin.mem_toFinset.mpr hq₀t
    refine mem_iUnion₂.mpr
      ⟨g ⟨q₀, hq₀Fin⟩, Finset.mem_image_of_mem g (Finset.mem_attach tFin _), ?_⟩
    rwa [hg_mkQ ⟨q₀, hq₀Fin⟩]
  · intro y hy
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    exact hg_anc q

/-- **Fréchet compact-set lifting theorem**: if `E` is a Fréchet space over `[RCLike 𝕜]` and
`M : Submodule 𝕜 E` is a closed submodule, then every compact subset `K ⊆ E ⧸ M` is the exact
image under `M.mkQ` of a compact subset `K' ⊆ E`. -/
theorem IsFrechetSpace.exists_isCompact_image_mkQ_eq [hE : IsFrechetSpace 𝕜 E]
    (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E)) {K : Set (E ⧸ M)} (hK : IsCompact K) :
    ∃ K' : Set E, IsCompact K' ∧ M.mkQ '' K' = K := by
  classical
  have := hE.isUniformAddGroup
  have := hE.firstCountableTopology
  have := hE.t2Space
  have := hE.completeSpace
  have : T3Space (E ⧸ M) := Submodule.t3_quotient_of_isClosed M
  by_cases hK_empty : K = ∅
  · subst hK_empty
    exact ⟨∅, isCompact_empty, image_empty _⟩
  obtain ⟨p, hp_mono, hp⟩ := hE.exists_monotone_nat
  have hp_cont : ∀ n, Continuous (p n) := hp.continuous_seminorm
  have hcontQ : ∀ n, Continuous ((p n).quotient M) := fun n ↦
    Seminorm.continuous_quotient (hp_cont n) M
  -- Base stage `n = 0`: finite subcover of `K` by `(p 0).quotient M`-balls of radius `1 / 2`.
  have hF0_ex : ∃ F0 : Finset E, (∀ x ∈ F0, M.mkQ x ∈ K) ∧
      K ⊆ ⋃ x ∈ F0, ((p 0).quotient M).ball (M.mkQ x) ((1 / 2 : ℝ) ^ 1) := by
    have hopen0 : ∀ q : E ⧸ M, IsOpen (((p 0).quotient M).ball q ((1 / 2 : ℝ) ^ 1)) := fun q ↦
      isOpen_seminorm_ball (hcontQ 0) q ((1 / 2 : ℝ) ^ 1)
    have hcov0 : K ⊆ ⋃ q ∈ K, ((p 0).quotient M).ball q ((1 / 2 : ℝ) ^ 1) := fun q hq ↦
      mem_biUnion hq (Seminorm.mem_ball_self _ (by positivity))
    obtain ⟨t, htK, ht_fin, ht_cov⟩ := hK.elim_finite_subcover_image (fun q _ ↦ hopen0 q) hcov0
    let tFin : Finset (E ⧸ M) := ht_fin.toFinset
    choose lift hlift using fun q : tFin ↦ M.mkQ_surjective q.1
    refine ⟨tFin.attach.image lift, ?_, ?_⟩
    · intro x hx
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hx
      rw [hlift q]
      exact htK (ht_fin.mem_toFinset.mp q.2)
    · intro q hqK
      obtain ⟨q₀, hq₀t, hqq₀⟩ := mem_iUnion₂.mp (ht_cov hqK)
      have hq₀Fin : q₀ ∈ tFin := ht_fin.mem_toFinset.mpr hq₀t
      refine mem_iUnion₂.mpr
        ⟨lift ⟨q₀, hq₀Fin⟩, Finset.mem_image_of_mem lift (Finset.mem_attach tFin _), ?_⟩
      rwa [hlift ⟨q₀, hq₀Fin⟩]
  -- Inductively build the Cantor-tree stages `F : ℕ → Finset E`.
  let Stage : ℕ → Type _ := fun n ↦
    { F : Finset E // (∀ x ∈ F, M.mkQ x ∈ K) ∧
      K ⊆ ⋃ x ∈ F, ((p n).quotient M).ball (M.mkQ x) ((1 / 2 : ℝ) ^ (n + 1)) }
  let build : ∀ n : ℕ, Stage n :=
    Nat.rec ⟨hF0_ex.choose, hF0_ex.choose_spec⟩ fun n prev ↦
      let hnext := exists_cover_step hp_cont hK prev.2.2
      ⟨hnext.choose, hnext.choose_spec.1, hnext.choose_spec.2.1⟩
  let F : ℕ → Finset E := fun n ↦ (build n).1
  have hF_mem : ∀ n, ∀ x ∈ F n, M.mkQ x ∈ K := fun n ↦ (build n).2.1
  have hF_cov : ∀ n, K ⊆ ⋃ x ∈ F n, ((p n).quotient M).ball (M.mkQ x) ((1 / 2 : ℝ) ^ (n + 1)) :=
    fun n ↦ (build n).2.2
  have hF_anc : ∀ n, ∀ y ∈ F (n + 1), ∃ x ∈ F n, p n (y - x) < (1 / 2 : ℝ) ^ n := fun n ↦
    (exists_cover_step hp_cont hK (build n).2.2).choose_spec.2.2
  -- Ancestor chaining: every point of `F (m + k)` lies within `p m`-distance
  -- `≤ 2 * (1 / 2) ^ m - 2 * (1 / 2) ^ (m + k)` of a point of `F m`.
  have hchain : ∀ m k, ∀ y ∈ F (m + k),
      ∃ x ∈ F m, p m (y - x) ≤ 2 * (1 / 2 : ℝ) ^ m - 2 * (1 / 2 : ℝ) ^ (m + k) := by
    intro m k
    induction k with
    | zero =>
      intro y hy
      refine ⟨y, hy, ?_⟩
      simp
    | succ k ih =>
      intro y hy
      obtain ⟨z, hz, hyz⟩ := hF_anc (m + k) y hy
      obtain ⟨x, hx, hzx⟩ := ih z hz
      refine ⟨x, hx, ?_⟩
      have h1 : p m (y - z) ≤ p (m + k) (y - z) := hp_mono (Nat.le_add_right m k) (y - z)
      have htri : p m (y - x) ≤ p m (y - z) + p m (z - x) := by
        simpa only [sub_add_sub_cancel] using map_add_le_add (p m) (y - z) (z - x)
      have hpow : (1 / 2 : ℝ) ^ (m + k) = 2 * (1 / 2 : ℝ) ^ (m + k) -
          2 * (1 / 2 : ℝ) ^ (m + (k + 1)) := by
        rw [show m + (k + 1) = (m + k) + 1 by omega, pow_succ]
        ring
      linarith
  let S : Set E := ⋃ n : ℕ, (F n : Set E)
  let K' : Set E := closure S
  have hS_tot : TotallyBounded S := by
    have hbasis_unif : (𝓤 E).HasBasis (fun i : ℕ × ℝ ↦ 0 < i.2)
        (fun i ↦ {xy : E × E | xy.2 - xy.1 ∈ (p i.1).ball 0 i.2}) := by
      rw [uniformity_eq_comap_nhds_zero E]
      have hbasis0 : (𝓝 (0 : E)).HasBasis (fun i : ℕ × ℝ ↦ 0 < i.2)
          (fun i ↦ (p i.1).ball 0 i.2) := by
        refine ⟨fun U ↦ ?_⟩
        rw [hp.hasBasis_zero_ball.mem_iff]
        constructor
        · rintro ⟨⟨s, r⟩, hr, hsub⟩
          obtain ⟨k, hk⟩ := hp_mono.directed_le.finset_le s
          refine ⟨(k, r), hr, fun x hx ↦ hsub ?_⟩
          rw [Seminorm.mem_ball_zero] at hx ⊢
          exact Seminorm.finset_sup_apply_lt hr fun j hj ↦ (hk j hj x).trans_lt hx
        · rintro ⟨⟨k, r⟩, hr, hsub⟩
          refine ⟨({k}, r), hr, fun x hx ↦ hsub ?_⟩
          simpa [Seminorm.mem_ball_zero] using hx
      exact hbasis0.comap _
    rw [hbasis_unif.totallyBounded_iff]
    rintro ⟨N, ε⟩ hε
    obtain ⟨m, hm_ge, hm_eps⟩ : ∃ m : ℕ, N ≤ m ∧ 2 * (1 / 2 : ℝ) ^ m < ε := by
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max N k, le_max_left _ _, ?_⟩
      have hle : (1 / 2 : ℝ) ^ max N k ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_right _ _)
      linarith
    let T : Finset E := (Finset.range (m + 1)).biUnion F
    refine ⟨(T : Set E), T.finite_toSet, fun y hy ↦ ?_⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    have hn' : y ∈ F n := Finset.mem_coe.mp hn
    by_cases hnm : n ≤ m
    · refine mem_iUnion₂.mpr
        ⟨y, Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega), hn'⟩, ?_⟩
      change y - y ∈ (p N).ball 0 ε
      rw [sub_self, Seminorm.mem_ball_zero, map_zero]
      exact hε
    · have hm_le_n : m ≤ n := by omega
      have hy' : y ∈ F (m + (n - m)) := by
        simpa only [Nat.add_sub_of_le hm_le_n] using hn'
      obtain ⟨x, hxFm, hpm⟩ := hchain m (n - m) y hy'
      refine mem_iUnion₂.mpr ⟨x, Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), hxFm⟩,
        ?_⟩
      change x - y ∈ (p N).ball 0 ε
      rw [Seminorm.mem_ball_zero, ← neg_sub, map_neg_eq_map]
      have h1 : p N (y - x) ≤ p m (y - x) := hp_mono hm_ge (y - x)
      have h2 : 0 ≤ 2 * (1 / 2 : ℝ) ^ (m + (n - m)) := by positivity
      linarith
  have hK'_compact : IsCompact K' := hS_tot.closure.isCompact_of_isClosed isClosed_closure
  refine ⟨K', hK'_compact, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨x, hxK', rfl⟩
    have hS_sub : S ⊆ M.mkQ ⁻¹' K := by
      rintro y hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact hF_mem n y hn
    exact closure_minimal hS_sub (hK.isClosed.preimage M.continuous_mkQ) hxK'
  · intro q hqK
    have hq_cl : q ∈ closure (M.mkQ '' S) := by
      have hpQ : WithSeminorms (fun n : ℕ ↦ (p n).quotient M) :=
        hp.quotient hp_mono.directed_le M
      rw [mem_closure_iff_nhds]
      intro U hU
      have hU0 : (fun z ↦ q + z) ⁻¹' U ∈ 𝓝 (0 : E ⧸ M) := by
        have hcont : Continuous (fun z : E ⧸ M ↦ q + z) := continuous_const.add continuous_id
        exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
      obtain ⟨⟨s, r⟩, hr, hsr⟩ := hpQ.hasBasis_zero_ball.mem_iff.mp hU0
      obtain ⟨N, hN⟩ := hp_mono.directed_le.finset_le s
      obtain ⟨n, hn_ge, hn_r⟩ : ∃ n : ℕ, N ≤ n ∧ (1 / 2 : ℝ) ^ (n + 1) < r := by
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨max N k, le_max_left _ _, ?_⟩
        have hle : (1 / 2 : ℝ) ^ (max N k + 1) ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
        exact hle.trans_lt hk
      obtain ⟨x, hxFn, hxq⟩ := mem_iUnion₂.mp (hF_cov n hqK)
      refine ⟨M.mkQ x, ?_, ⟨x, mem_iUnion.mpr ⟨n, hxFn⟩, rfl⟩⟩
      have hdiff : M.mkQ x - q ∈ (s.sup (fun m ↦ (p m).quotient M)).ball 0 r := by
        rw [Seminorm.mem_ball_zero]
        refine Seminorm.finset_sup_apply_lt hr fun j hj ↦ ?_
        have hjm : (p j).quotient M ≤ (p n).quotient M :=
          Seminorm.quotient_mono M ((hN j hj).trans (hp_mono hn_ge))
        rw [Seminorm.mem_ball] at hxq
        calc
          (p j).quotient M (M.mkQ x - q) ≤ (p n).quotient M (M.mkQ x - q) := hjm _
          _ = (p n).quotient M (q - M.mkQ x) := by rw [← neg_sub, map_neg_eq_map]
          _ < (1 / 2 : ℝ) ^ (n + 1) := hxq
          _ < r := hn_r
      have hmemU : q + (M.mkQ x - q) ∈ U := hsr hdiff
      simpa only [add_sub_cancel] using hmemU
    have himg_closed : IsClosed (M.mkQ '' K') := (hK'_compact.image M.continuous_mkQ).isClosed
    exact closure_minimal (image_mono subset_closure) himg_closed hq_cl

end FrechetCompactLifting

/-! ### Grothendieck's bounded-set lifting for Fréchet–Schwartz and nuclear Fréchet spaces -/

section BoundedLifting

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]

/-- **Grothendieck's Fréchet–Schwartz compact lifting theorem**: if `E` is a Fréchet–Schwartz
space over `[RCLike 𝕜]` and `M : Submodule 𝕜 E` is a closed submodule, then every von Neumann
bounded subset `B` of `E ⧸ M` is contained in `M.mkQ '' K'` for some compact subset `K' ⊆ E`. -/
theorem IsFrechetSpace.exists_isCompact_subset_image_mkQ_of_isVonNBounded
    [hE : IsFrechetSpace 𝕜 E] [IsSchwartzSpace 𝕜 E]
    (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    {B : Set (E ⧸ M)} (hB : IsVonNBounded 𝕜 B) :
    ∃ K' : Set E, IsCompact K' ∧ B ⊆ M.mkQ '' K' := by
  have := hE.isUniformAddGroup
  let _ : UniformSpace (E ⧸ M) := IsTopologicalAddGroup.rightUniformSpace (E ⧸ M)
  have hQ_frechet : IsFrechetSpace 𝕜 (E ⧸ M) := hE.quotient M hM
  have := hQ_frechet.isUniformAddGroup
  have := hQ_frechet.t2Space
  have := hQ_frechet.completeSpace
  have : ContinuousSMul 𝕜 (E ⧸ M) := (PolynormableSpace.withSeminorms 𝕜 (E ⧸ M)).continuousSMul
  have : IsSchwartzSpace 𝕜 (E ⧸ M) := IsSchwartzSpace.quotient M
  have hcl_compact : IsCompact (closure B) :=
    IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded isClosed_closure hB.closure
  obtain ⟨K', hK'_compact, hK'_img⟩ := hE.exists_isCompact_image_mkQ_eq M hM hcl_compact
  exact ⟨K', hK'_compact, subset_closure.trans hK'_img.symm.subset⟩

/-- **Grothendieck's Fréchet–Schwartz bounded-set lifting theorem**: if `E` is a Fréchet–Schwartz
space over `[RCLike 𝕜]` and `M : Submodule 𝕜 E` is a closed submodule, then every von Neumann
bounded subset `B` of `E ⧸ M` is contained in `M.mkQ '' B'` for some von Neumann bounded subset
`B' ⊆ E`. -/
theorem IsFrechetSpace.exists_isVonNBounded_subset_image_mkQ_of_isSchwartz
    [hE : IsFrechetSpace 𝕜 E] [IsSchwartzSpace 𝕜 E]
    (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    {B : Set (E ⧸ M)} (hB : IsVonNBounded 𝕜 B) :
    ∃ B' : Set E, IsVonNBounded 𝕜 B' ∧ B ⊆ M.mkQ '' B' := by
  have := hE.isUniformAddGroup
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  obtain ⟨K', hK'_compact, hB_sub⟩ :=
    hE.exists_isCompact_subset_image_mkQ_of_isVonNBounded M hM hB
  exact ⟨K', hK'_compact.isVonNBounded 𝕜, hB_sub⟩

/-- **Nuclear Fréchet compact lifting theorem**: specialization of
`IsFrechetSpace.exists_isCompact_subset_image_mkQ_of_isVonNBounded` to nuclear Fréchet spaces. -/
theorem IsNuclearSpace.exists_isCompact_subset_image_mkQ_of_isVonNBounded
    [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    {B : Set (E ⧸ M)} (hB : IsVonNBounded 𝕜 B) :
    ∃ K' : Set E, IsCompact K' ∧ B ⊆ M.mkQ '' K' :=
  have _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  IsFrechetSpace.exists_isCompact_subset_image_mkQ_of_isVonNBounded M hM hB

/-- **Nuclear Fréchet bounded-set lifting theorem**: specialization of
`IsFrechetSpace.exists_isVonNBounded_subset_image_mkQ_of_isSchwartz` to nuclear Fréchet spaces. -/
theorem IsNuclearSpace.exists_isVonNBounded_subset_image_mkQ
    [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E]
    (M : Submodule 𝕜 E) (hM : IsClosed (M : Set E))
    {B : Set (E ⧸ M)} (hB : IsVonNBounded 𝕜 B) :
    ∃ B' : Set E, IsVonNBounded 𝕜 B' ∧ B ⊆ M.mkQ '' B' :=
  have _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  IsFrechetSpace.exists_isVonNBounded_subset_image_mkQ_of_isSchwartz M hM hB

end BoundedLifting

/-! ### Bounded-set lifting along continuous linear surjections between Fréchet spaces -/

section SurjectionLifting

variable {𝕜 E Q : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [AddCommGroup Q] [Module 𝕜 Q] [UniformSpace Q]

/-- **Bounded-set lifting for Fréchet–Schwartz surjections**: if `q : E →L[𝕜] Q` is a continuous
linear surjection from a Fréchet–Schwartz space `E` onto a Fréchet space `Q` over `[RCLike 𝕜]`,
then every von Neumann bounded subset `B ⊆ Q` is contained in `q '' K'` for some compact subset
`K' ⊆ E`. -/
theorem ContinuousLinearMap.exists_isCompact_subset_image_of_isFrechet_isSchwartz
    [hE : IsFrechetSpace 𝕜 E] [IsSchwartzSpace 𝕜 E] [hQ : IsFrechetSpace 𝕜 Q]
    (q : E →L[𝕜] Q) (hq : Surjective q) {B : Set Q} (hB : IsVonNBounded 𝕜 B) :
    ∃ K' : Set E, IsCompact K' ∧ B ⊆ q '' K' := by
  have := hE.isUniformAddGroup
  have := hE.firstCountableTopology
  have := hE.t2Space
  have := hE.completeSpace
  have := hQ.isUniformAddGroup
  have := hQ.firstCountableTopology
  have := hQ.t2Space
  have := hQ.completeSpace
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have : ContinuousSMul 𝕜 Q := (PolynormableSpace.withSeminorms 𝕜 Q).continuousSMul
  let _ : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  let _ : Module ℝ Q := Module.restrictScalars ℝ 𝕜 Q
  have _ : IsScalarTower ℝ 𝕜 Q := IsScalarTower.restrictScalars ℝ 𝕜 Q
  have _ : LocallyConvexSpace ℝ E := hE.locallyConvexSpace
  have _ : WebbedSpace 𝕜 E := hE.webbedSpace
  have _ : BaireSpace Q := hQ.baireSpace
  let M : Submodule 𝕜 E := LinearMap.ker q.toLinearMap
  have hM : IsClosed (M : Set E) := isClosed_singleton.preimage q.continuous
  let eLin : (E ⧸ M) ≃ₗ[𝕜] Q := LinearEquiv.ofBijective (M.liftQ q.toLinearMap le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot M q.toLinearMap le_rfl le_rfl),
     fun y ↦ let ⟨x, hx⟩ := hq y; ⟨M.mkQ x, hx⟩⟩
  have hq_open : IsOpenMap q := q.toLinearMap.isOpenMap_of_webbedSpace q.continuous hq
  have he_open : IsOpenMap eLin := fun U hU ↦ by
    have himg : eLin '' U = q '' (M.mkQ ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨z, hzU, rfl⟩
        obtain ⟨x, rfl⟩ := M.mkQ_surjective z
        exact ⟨x, hzU, rfl⟩
      · rintro ⟨x, hxU, rfl⟩
        exact ⟨M.mkQ x, hxU, rfl⟩
    rw [himg]
    exact hq_open _ (hU.preimage M.continuous_mkQ)
  have he_symm_cont : Continuous eLin.symm := by
    rw [continuous_def]
    intro U hU
    have hpre : eLin.symm ⁻¹' U = eLin '' U := by
      ext y
      constructor
      · intro hy
        exact ⟨eLin.symm y, hy, eLin.apply_symm_apply y⟩
      · rintro ⟨z, hzU, rfl⟩
        simpa only [mem_preimage, LinearEquiv.symm_apply_apply] using hzU
    rw [hpre]
    exact he_open U hU
  let eSymm : Q →L[𝕜] (E ⧸ M) := ⟨eLin.symm.toLinearMap, he_symm_cont⟩
  have hBQ : IsVonNBounded 𝕜 (eSymm '' B) := hB.image eSymm
  obtain ⟨K', hK'_compact, hsub⟩ :=
    hE.exists_isCompact_subset_image_mkQ_of_isVonNBounded M hM hBQ
  refine ⟨K', hK'_compact, fun y hyB ↦ ?_⟩
  obtain ⟨x, hxK', hxeq⟩ := hsub ⟨y, hyB, rfl⟩
  refine ⟨x, hxK', ?_⟩
  have happly : eLin (M.mkQ x) = y := by
    have h1 := congr_arg eLin hxeq
    simpa only [eSymm, ContinuousLinearMap.coe_mk', LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using h1
  exact happly

/-- **Bounded-set lifting for nuclear Fréchet surjections**: specialization of
`ContinuousLinearMap.exists_isCompact_subset_image_of_isFrechet_isSchwartz` to nuclear Fréchet
domains. -/
theorem ContinuousLinearMap.exists_isCompact_subset_image_of_isFrechet_isNuclear
    [IsFrechetSpace 𝕜 E] [IsNuclearSpace 𝕜 E] [IsFrechetSpace 𝕜 Q]
    (q : E →L[𝕜] Q) (hq : Surjective q) {B : Set Q} (hB : IsVonNBounded 𝕜 B) :
    ∃ K' : Set E, IsCompact K' ∧ B ⊆ q '' K' :=
  have _ : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  q.exists_isCompact_subset_image_of_isFrechet_isSchwartz hq hB

end SurjectionLifting
