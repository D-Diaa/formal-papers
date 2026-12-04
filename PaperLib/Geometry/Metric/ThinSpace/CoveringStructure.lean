module

public import PaperLib.Geometry.Metric.ThinSpace.UrysohnWidth
public import PaperLib.Geometry.Metric.UrysohnWidth
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Covering Dichotomy, Infinite-Order Loops, and Structure Witnesses for Thin Spaces

This module proves the covering and loop-neighborhood consequences of $(R, D)$-thinness from
Proposition `prop:thin-ends-and-coverings` of `ThinSpace.tex`, together with `[Nontrivial]`
witnesses:
- Curve and segment lifting along any $1$-Lipschitz length-preserving quotient covering map
  `p : Xtilde → X`.
- The metric covering dichotomy
  (`Metric.IsThinSpace.finite_deck_iff_compactSpace_base_or_covering` and
  `Metric.IsThinSpace.infinite_deck_iff_compactSpace_and_noncompactSpace`): for a regular isometric
  covering between nonempty proper geodesic thin spaces, the deck group $\Gamma$ is infinite if and
  only if the base $X$ is compact and the cover $\tilde{X}$ is non-compact.
- The infinite-order loop neighborhood bound
  (`Metric.IsThinSpace.dist_loop_lt_of_infinite_order`): every rectifiable loop in $X$ whose
  induced deck transformation has infinite order comes within distance
  `10 * (200 * max R Rtilde)` of every point of $X$.
- `[Nontrivial]` witnesses for `HasBoundedUrysohnWidth`, metric ends, and covering quotients.

## Main declarations

- `Metric.IsThinSpace.finite_deck_iff_compactSpace_base_or_covering`
- `Metric.IsThinSpace.infinite_deck_iff_compactSpace_and_noncompactSpace`
- `Metric.IsThinSpace.dist_loop_lt_of_infinite_order`
-/

public section

open Filter Set
open scoped Topology

namespace Metric

/-! ### Metric curve lifting along $1$-Lipschitz length-preserving quotient coverings -/

section CoveringLifting

variable {X Xtilde Γ : Type*} [MetricSpace X] [MetricSpace Xtilde]
  [Group Γ] [MulAction Γ Xtilde]

private lemma lift_ray_isMetricRay {p : Xtilde → X} (hp : IsQuotientCoveringMap p Γ)
    (hp_lip : LipschitzWith 1 p)
    (hp_len : ∀ (γLift : ℝ → Xtilde) (a b : ℝ), a ≤ b → ContinuousOn γLift (Set.Icc a b) →
      eVariationOn (p ∘ γLift) (Set.Icc a b) = eVariationOn γLift (Set.Icc a b))
    {r : ℝ → X} (hr : IsMetricRay r) {x₀ : Xtilde} (hx₀ : p x₀ = r 0) :
    ∃ rLift : ℝ → Xtilde, ContinuousOn rLift (Set.Ici 0) ∧ rLift 0 = x₀ ∧
      (∀ t ≥ 0, p (rLift t) = r t) ∧ IsMetricRay rLift := by
  let rSub : C(Set.Ici (0 : ℝ), X) := ⟨fun t ↦ r t.1, hr.continuousOn.domRestrict⟩
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts_of_convex
    (convex_Ici (0 : ℝ)) rSub ⟨0, le_rfl⟩ x₀ (by change p x₀ = r 0; exact hx₀)
  let rLift : ℝ → Xtilde := fun t ↦ if ht : 0 ≤ t then F ⟨t, ht⟩ else x₀
  have hrLift_eq : ∀ {t : ℝ} (ht : 0 ≤ t), rLift t = F ⟨t, ht⟩ :=
    fun ht ↦ by simp only [rLift, ht, ↓reduceDIte]
  have hrLift_cont : ContinuousOn rLift (Set.Ici 0) :=
    continuousOn_iff_continuous_domRestrict.2
      (F.continuous.congr fun ⟨t, ht⟩ ↦ (hrLift_eq ht).symm)
  have hrLift_0 : rLift 0 = x₀ := by rw [hrLift_eq le_rfl]; exact hF0
  have hrLift_proj : ∀ t ≥ 0, p (rLift t) = r t := fun t ht ↦ by
    rw [hrLift_eq ht]
    exact congrFun hFp ⟨t, ht⟩
  have hrLift_ray : IsMetricRay rLift := isMetricRay_iff.2 fun s hs t ht ↦ by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    have hlo : |s - t| ≤ dist (rLift s) (rLift t) := by
      rw [← hr.dist_eq hs ht, ← hrLift_proj s hs, ← hrLift_proj t ht]
      simpa using hp_lip.dist_le_mul (rLift s) (rLift t)
    have hsub : Set.Icc s t ⊆ Set.Ici (0 : ℝ) := fun _ hu ↦ le_trans hs hu.1
    have hr_lip : LipschitzOnWith 1 r (Set.Icc s t) :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        rw [hr.dist_eq (hsub hu) (hsub hv), NNReal.coe_one, one_mul, Real.dist_eq]
    have hed : edist (rLift s) (rLift t) ≤ ENNReal.ofReal (t - s) := by
      calc edist (rLift s) (rLift t)
          ≤ eVariationOn rLift (Set.Icc s t) :=
            eVariationOn.edist_le rLift (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
        _ = eVariationOn (p ∘ rLift) (Set.Icc s t) :=
            (hp_len rLift s t hst (hrLift_cont.mono hsub)).symm
        _ = eVariationOn r (Set.Icc s t) :=
            eVariationOn.eq_of_eqOn fun u hu ↦ hrLift_proj u (hsub hu)
        _ ≤ ENNReal.ofReal (t - s) := by
            have h := hr_lip.comp_eVariationOn_le (Set.mapsTo_id (Set.Icc s t))
            simpa [eVariationOn_id_Icc, hst] using h
    have hhi : dist (rLift s) (rLift t) ≤ |s - t| := by
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hst)] at hed
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    exact le_antisymm hhi hlo
  exact ⟨rLift, hrLift_cont, hrLift_0, hrLift_proj, hrLift_ray⟩

private lemma lift_isMetricSegment {p : Xtilde → X} (hp : IsQuotientCoveringMap p Γ)
    (hp_lip : LipschitzWith 1 p)
    (hp_len : ∀ (γLift : ℝ → Xtilde) (a b : ℝ), a ≤ b → ContinuousOn γLift (Set.Icc a b) →
      eVariationOn (p ∘ γLift) (Set.Icc a b) = eVariationOn γLift (Set.Icc a b))
    {L : ℝ} (hL : 0 ≤ L) {σ : ℝ → X} (hσ : IsMetricSegment σ L) {x₀ : Xtilde}
    (hx₀ : p x₀ = σ 0) :
    ∃ σLift : ℝ → Xtilde, ContinuousOn σLift (Set.Icc 0 L) ∧ σLift 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 L, p (σLift t) = σ t) ∧ IsMetricSegment σLift L := by
  let σSub : C(Set.Icc (0 : ℝ) L, X) := ⟨fun t ↦ σ t.1, hσ.continuousOn.domRestrict⟩
  obtain ⟨F, ⟨hF0, hFp⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts_of_convex
    (convex_Icc (0 : ℝ) L) σSub ⟨0, left_mem_Icc.2 hL⟩ x₀ (by change p x₀ = σ 0; exact hx₀)
  let σLift : ℝ → Xtilde := fun t ↦ if ht : t ∈ Set.Icc 0 L then F ⟨t, ht⟩ else x₀
  have hσLift_eq : ∀ {t : ℝ} (ht : t ∈ Set.Icc 0 L), σLift t = F ⟨t, ht⟩ :=
    fun ht ↦ by simp only [σLift, ht, ↓reduceDIte]
  have hσLift_cont : ContinuousOn σLift (Set.Icc 0 L) :=
    continuousOn_iff_continuous_domRestrict.2
      (F.continuous.congr fun ⟨t, ht⟩ ↦ (hσLift_eq ht).symm)
  have hσLift_0 : σLift 0 = x₀ := by rw [hσLift_eq (left_mem_Icc.2 hL)]; exact hF0
  have hσLift_proj : ∀ t ∈ Set.Icc 0 L, p (σLift t) = σ t := fun t ht ↦ by
    rw [hσLift_eq ht]
    exact congrFun hFp ⟨t, ht⟩
  have hσLift_seg : IsMetricSegment σLift L := isMetricSegment_iff.2 ⟨hL, fun s hs t ht ↦ by
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
    have hlo : |s - t| ≤ dist (σLift s) (σLift t) := by
      rw [← hσ.dist_eq hs ht, ← hσLift_proj s hs, ← hσLift_proj t ht]
      simpa using hp_lip.dist_le_mul (σLift s) (σLift t)
    have hsub : Set.Icc s t ⊆ Set.Icc 0 L := Icc_subset_Icc hs.1 ht.2
    have hσ_lip : LipschitzOnWith 1 σ (Set.Icc s t) :=
      LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
        rw [hσ.dist_eq (hsub hu) (hsub hv), NNReal.coe_one, one_mul, Real.dist_eq]
    have hed : edist (σLift s) (σLift t) ≤ ENNReal.ofReal (t - s) := by
      calc edist (σLift s) (σLift t)
          ≤ eVariationOn σLift (Set.Icc s t) :=
            eVariationOn.edist_le σLift (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
        _ = eVariationOn (p ∘ σLift) (Set.Icc s t) :=
            (hp_len σLift s t hst (hσLift_cont.mono hsub)).symm
        _ = eVariationOn σ (Set.Icc s t) :=
            eVariationOn.eq_of_eqOn fun u hu ↦ hσLift_proj u (hsub hu)
        _ ≤ ENNReal.ofReal (t - s) := by
            have h := hσ_lip.comp_eVariationOn_le (Set.mapsTo_id (Set.Icc s t))
            simpa [eVariationOn_id_Icc, hst] using h
    have hhi : dist (σLift s) (σLift t) ≤ |s - t| := by
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hst)] at hed
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    exact le_antisymm hhi hlo⟩
  exact ⟨σLift, hσLift_cont, hσLift_0, hσLift_proj, hσLift_seg⟩

private lemma not_isBounded_orbit [ProperSpace Xtilde] [ProperlyDiscontinuousSMul Γ Xtilde]
    (hinf : Infinite Γ) (x₀ : Xtilde) : ¬ Bornology.IsBounded (MulAction.orbit Γ x₀) := by
  intro hbdd
  obtain ⟨M, hM⟩ := hbdd.subset_closedBall x₀
  have hfin : {g : Γ | ((g • ·) '' Metric.closedBall x₀ M ∩
      Metric.closedBall x₀ M).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image
      (isCompact_closedBall x₀ M) (isCompact_closedBall x₀ M)
  have huniv : (Set.univ : Set Γ) ⊆ {g : Γ | ((g • ·) '' Metric.closedBall x₀ M ∩
      Metric.closedBall x₀ M).Nonempty} := fun g _ ↦
    ⟨g • x₀, ⟨x₀, Metric.mem_closedBall_self
      (le_trans dist_nonneg (Metric.mem_closedBall.1 (hM ⟨g, rfl⟩))), rfl⟩, hM ⟨g, rfl⟩⟩
  exact hinf.not_finite (Set.finite_univ_iff.1 (hfin.subset huniv))

private lemma three_reals_ordered {d : ℝ} {x y z : ℝ}
    (hxy : d ≤ |x - y|) (hxz : d ≤ |x - z|) (hyz : d ≤ |y - z|) :
    ∃ a b c : ℝ, ({a, b, c} : Set ℝ) = {x, y, z} ∧ a + d ≤ b ∧ b + d ≤ c := by
  wlog h1 : x ≤ y generalizing x y
  · obtain ⟨a, b, c, hs, hab, hbc⟩ :=
      this (by rwa [abs_sub_comm]) hyz hxz (le_of_not_ge h1)
    exact ⟨a, b, c, by rw [hs]; ext w; simp [or_left_comm], hab, hbc⟩
  rcases le_total y z with h2 | h2
  · refine ⟨x, y, z, rfl, ?_, ?_⟩
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)] at hxy; linarith
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h2)] at hyz; linarith
  · rcases le_total x z with h3 | h3
    · refine ⟨x, z, y, by ext w; simp [or_comm], ?_, ?_⟩
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h3)] at hxz; linarith
      · rw [abs_of_nonneg (sub_nonneg.2 h2)] at hyz; linarith
    · refine ⟨z, x, y, by ext w; simp [or_comm, or_left_comm], ?_, ?_⟩
      · rw [abs_of_nonneg (sub_nonneg.2 h3)] at hxz; linarith
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h1)] at hxy; linarith

end CoveringLifting

/-! ### Covering dichotomy for thin metric spaces -/

section CoveringDichotomy

variable {X Xtilde Γ : Type*} [MetricSpace X] [MetricSpace Xtilde]
  [Group Γ] [MulAction Γ Xtilde]

/-- **Covering dichotomy for thin spaces**: if $p : \tilde{X} \to X$ is a $1$-Lipschitz,
arc-length-preserving quotient covering map with properly discontinuous deck group $\Gamma$
between proper geodesic thin spaces ($\tilde{X}$ nonempty), then $\Gamma$ is finite if and only if
either $X$ is non-compact or $\tilde{X}$ is compact. -/
theorem IsThinSpace.finite_deck_iff_compactSpace_base_or_covering
    [ProperSpace X] [TauCeti.IsGeodesicSpace X]
    [ProperSpace Xtilde] [Nonempty Xtilde] [TauCeti.IsGeodesicSpace Xtilde]
    [ProperlyDiscontinuousSMul Γ Xtilde]
    {R D Rtilde Dtilde : ℝ} (hX : IsThinSpace R D X) (hXtilde : IsThinSpace Rtilde Dtilde Xtilde)
    {p : Xtilde → X} (hp : IsQuotientCoveringMap p Γ) (hp_lip : LipschitzWith 1 p)
    (hp_len : ∀ (γLift : ℝ → Xtilde) (a b : ℝ), a ≤ b → ContinuousOn γLift (Set.Icc a b) →
      eVariationOn (p ∘ γLift) (Set.Icc a b) = eVariationOn γLift (Set.Icc a b)) :
    Finite Γ ↔ NoncompactSpace X ∨ CompactSpace Xtilde := by
  have hR := hX.R_pos
  have hRtilde := hXtilde.R_pos
  have hDtilde := hXtilde.D_pos
  have h20tilde := hXtilde.twenty_mul_le
  set C : ℝ := 200 * max R Rtilde
  have hC_pos : 0 < C := by positivity
  have hRC : Rtilde ≤ C / 200 := by dsimp [C]; linarith [le_max_right R Rtilde]
  have hDC : Dtilde ≤ C / 4000 := by linarith
  constructor
  · intro hfin
    by_contra hnot
    rw [not_or, ← not_compactSpace_iff, not_not, not_compactSpace_iff] at hnot
    rcases hnot with ⟨hX_cmp, hXtilde_ncmp⟩
    have hfib : ∀ x : X, Finite (p ⁻¹' {x}) := fun x ↦ by
      obtain ⟨e, he⟩ := hp.surjective x
      exact (hp.fiberEquivGroup ⟨e, he⟩).finite_iff.2 hfin
    have hproper : IsProperMap p := hp.isCoveringMap.isProperMap hfib
    have hcmp_univ : IsCompact (Set.univ : Set Xtilde) := by
      simpa using hproper.isCompact_preimage isCompact_univ
    exact not_compactSpace_iff.2 hXtilde_ncmp ⟨hcmp_univ⟩
  · rintro (hX_ncmp | hXtilde_cmp)
    · by_contra hnot_fin
      have hinf : Infinite Γ := not_finite_iff_infinite.1 hnot_fin
      have hX_ray : ∃ r_X : ℝ → X, IsMetricRay r_X := by
        rcases hX.exists_isMetricLine_or_isMetricRay_nhd with ⟨l, hl, _⟩ | ⟨r, hr, _⟩
        · exact ⟨l, hl.isMetricRay⟩
        · exact ⟨r, hr⟩
      obtain ⟨r_X, hr_X⟩ := hX_ray
      obtain ⟨x₀, hx₀⟩ := hp.surjective (r_X 0)
      have hunb := not_isBounded_orbit (Γ := Γ) hinf x₀
      have hXtilde_ncmp : NoncompactSpace Xtilde := ⟨fun hcmp ↦ by
        have hfin : {g : Γ | ((g • ·) '' Set.univ ∩ Set.univ).Nonempty}.Finite :=
          ProperlyDiscontinuousSMul.finite_disjoint_inter_image hcmp hcmp
        have huniv : (Set.univ : Set Γ) ⊆
            {g : Γ | ((g • ·) '' Set.univ ∩ Set.univ).Nonempty} := fun g _ ↦
          ⟨g • x₀, ⟨x₀, Set.mem_univ _, rfl⟩, Set.mem_univ _⟩
        exact hinf.not_finite (Set.finite_univ_iff.1 (hfin.subset huniv))⟩
      have hcfg : ∃ (seg : ℝ → Xtilde) (L : ℝ) (g₀ g₁ g₂ : Γ) (u₀ u₁ u₂ : ℝ),
          IsMetricSegment seg L ∧ 10 * C ≤ u₀ ∧ u₀ + 100 * C ≤ u₁ ∧ u₁ + 100 * C ≤ u₂ ∧
            L = u₂ + 10 * C ∧ dist (g₀ • x₀) (seg u₀) < C ∧ dist (g₁ • x₀) (seg u₁) < C ∧
            dist (g₂ • x₀) (seg u₂) < C := by
        rcases hXtilde.exists_isMetricLine_or_isMetricRay_nhd with
            ⟨ltilde, hltilde, hnhd_tilde⟩ | ⟨rtilde, hrtilde, hnhd_tilde⟩
        · have hnear : ∀ g : Γ, ∃ s : ℝ, dist (g • x₀) (ltilde s) < C := fun g ↦ by
            have hlt : Metric.infDist (g • x₀) (Set.range ltilde) < C :=
              (hnhd_tilde (g • x₀)).trans_le (by linarith)
            obtain ⟨_, ⟨s, rfl⟩, hs⟩ :=
              (Metric.infDist_lt_iff ⟨ltilde 0, Set.mem_range_self 0⟩).1 hlt
            exact ⟨s, hs⟩
          choose s hs using hnear
          have hex_ga : ∃ ga : Γ, 100 * C ≤ |s ga - s 1| := by
            by_contra hall
            push Not at hall
            refine hunb (Metric.isBounded_iff.2 ⟨2 * C + 200 * C, fun y hy z hz ↦ ?_⟩)
            obtain ⟨ga, rfl⟩ := hy
            obtain ⟨gb, rfl⟩ := hz
            dsimp only
            have d1 : dist (ga • x₀) (ltilde (s ga)) < C := hs ga
            have d2 : dist (gb • x₀) (ltilde (s gb)) < C := hs gb
            have h12 : dist (ltilde (s ga)) (ltilde (s gb)) ≤ 200 * C := by
              rw [hltilde.isometry.dist_eq, Real.dist_eq]
              have := hall ga
              have := hall gb
              exact (abs_sub_le (s ga) (s 1) (s gb)).trans (by linarith [abs_sub_comm (s 1) (s gb)])
            linarith [dist_triangle (ga • x₀) (ltilde (s ga)) (gb • x₀),
              dist_triangle (ltilde (s ga)) (ltilde (s gb)) (gb • x₀),
              dist_comm (gb • x₀) (ltilde (s gb))]
          obtain ⟨ga, hga⟩ := hex_ga
          have hex_gb : ∃ gb : Γ, |s ga - s 1| + 100 * C ≤ |s gb - s 1| := by
            by_contra hall
            push Not at hall
            refine hunb (Metric.isBounded_iff.2
              ⟨2 * C + 2 * (|s ga - s 1| + 100 * C), fun y hy z hz ↦ ?_⟩)
            obtain ⟨g₁, rfl⟩ := hy
            obtain ⟨g₂, rfl⟩ := hz
            dsimp only
            have d1 : dist (g₁ • x₀) (ltilde (s g₁)) < C := hs g₁
            have d2 : dist (g₂ • x₀) (ltilde (s g₂)) < C := hs g₂
            have h12 : dist (ltilde (s g₁)) (ltilde (s g₂)) ≤ 2 * (|s ga - s 1| + 100 * C) := by
              rw [hltilde.isometry.dist_eq, Real.dist_eq]
              have := hall g₁
              have := hall g₂
              exact (abs_sub_le (s g₁) (s 1) (s g₂)).trans (by linarith [abs_sub_comm (s 1) (s g₂)])
            linarith [dist_triangle (g₁ • x₀) (ltilde (s g₁)) (g₂ • x₀),
              dist_triangle (ltilde (s g₁)) (ltilde (s g₂)) (g₂ • x₀),
              dist_comm (g₂ • x₀) (ltilde (s g₂))]
          obtain ⟨gb, hgb⟩ := hex_gb
          have hgab : 100 * C ≤ |s ga - s gb| := by
            have := abs_sub_le (s gb) (s ga) (s 1)
            rw [abs_sub_comm (s gb) (s ga)] at this
            linarith
          have hgb' : 100 * C ≤ |s 1 - s gb| := by
            rw [abs_sub_comm]
            linarith [abs_nonneg (s ga - s 1), hgb]
          obtain ⟨a, b, c, hset, hab, hbc⟩ := three_reals_ordered
            (by rwa [abs_sub_comm] at hga) hgb' hgab
          have hfind : ∀ t ∈ ({a, b, c} : Set ℝ), ∃ g : Γ, s g = t := fun t ht ↦ by
            rw [hset] at ht
            rcases ht with rfl | rfl | rfl
            · exact ⟨1, rfl⟩
            · exact ⟨ga, rfl⟩
            · exact ⟨gb, rfl⟩
          obtain ⟨g₀, hg₀⟩ := hfind a (by simp)
          obtain ⟨g₁, hg₁⟩ := hfind b (by simp)
          obtain ⟨g₂, hg₂⟩ := hfind c (by simp)
          set base : ℝ := a - 10 * C
          set u₀ : ℝ := 10 * C
          set u₁ : ℝ := b - base
          set u₂ : ℝ := c - base
          set L : ℝ := u₂ + 10 * C
          refine ⟨fun u ↦ ltilde (base + u), L, g₀, g₁, g₂, u₀, u₁, u₂,
            hltilde.isMetricSegment_shift base (by dsimp [L, u₂, base]; linarith),
            by simp [u₀], by dsimp [u₀, u₁, base]; linarith, by dsimp [u₁, u₂]; linarith, rfl,
            ?_, ?_, ?_⟩
          · simpa [base, u₀, ← hg₀] using hs g₀
          · simpa [base, u₁, ← hg₁] using hs g₁
          · simpa [base, u₂, ← hg₂] using hs g₂
        · have hnear : ∀ g : Γ, ∃ s ≥ 0, dist (g • x₀) (rtilde s) < C := fun g ↦ by
            have hlt : Metric.infDist (g • x₀) (rtilde '' Set.Ici 0) < C :=
              (hnhd_tilde (g • x₀)).trans_le (by linarith)
            obtain ⟨_, ⟨s, hs0, rfl⟩, hs⟩ :=
              (Metric.infDist_lt_iff ⟨rtilde 0, Set.mem_image_of_mem rtilde le_rfl⟩).1 hlt
            exact ⟨s, hs0, hs⟩
          have hex_ge : ∀ M : ℝ, ∃ g : Γ, ∃ s ≥ M, 0 ≤ s ∧ dist (g • x₀) (rtilde s) < C :=
            fun M ↦ by
              by_contra hall
              push Not at hall
              refine hunb (Metric.isBounded_iff.2 ⟨2 * (max M 0 + C), fun y hy z hz ↦ ?_⟩)
              obtain ⟨ga, rfl⟩ := hy
              obtain ⟨gb, rfl⟩ := hz
              dsimp only
              obtain ⟨sa, hsa0, hda⟩ := hnear ga
              obtain ⟨sb, hsb0, hdb⟩ := hnear gb
              have hsaM : sa < max M 0 :=
                lt_of_lt_of_le (lt_of_not_ge fun h ↦ not_le.2 hda (hall ga sa h hsa0))
                  (le_max_left _ _)
              have hsbM : sb < max M 0 :=
                lt_of_lt_of_le (lt_of_not_ge fun h ↦ not_le.2 hdb (hall gb sb h hsb0))
                  (le_max_left _ _)
              have h0a : dist (ga • x₀) (rtilde 0) ≤ max M 0 + C := by
                have := hrtilde.dist_eq hsa0 le_rfl
                rw [sub_zero, abs_of_nonneg hsa0] at this
                linarith [dist_triangle (ga • x₀) (rtilde sa) (rtilde 0)]
              have h0b : dist (gb • x₀) (rtilde 0) ≤ max M 0 + C := by
                have := hrtilde.dist_eq hsb0 le_rfl
                rw [sub_zero, abs_of_nonneg hsb0] at this
                linarith [dist_triangle (gb • x₀) (rtilde sb) (rtilde 0)]
              linarith [dist_triangle (ga • x₀) (rtilde 0) (gb • x₀),
                dist_comm (rtilde 0) (gb • x₀)]
          obtain ⟨g₀, u₀, hu₀, _, hd₀⟩ := hex_ge (10 * C)
          obtain ⟨g₁, u₁, hu₁, _, hd₁⟩ := hex_ge (u₀ + 100 * C)
          obtain ⟨g₂, u₂, hu₂, _, hd₂⟩ := hex_ge (u₁ + 100 * C)
          set L : ℝ := u₂ + 10 * C
          exact ⟨rtilde, L, g₀, g₁, g₂, u₀, u₁, u₂,
            hrtilde.isMetricSegment_of_nonneg (by dsimp [L]; linarith),
            hu₀, hu₁, hu₂, rfl, hd₀, hd₁, hd₂⟩
      obtain ⟨seg, L, g₀, g₁, g₂, u₀, u₁, u₂, hseg, hu₀, hu₁, hu₂, hL_eq, hd₀, hd₁, hd₂⟩ := hcfg
      have hx₁ : p (g₁ • x₀) = r_X 0 := (hp.map_smul g₁).trans hx₀
      obtain ⟨rLift, hrLift_cont, hrLift₀, hrLift_proj, hrLift_ray⟩ :=
        lift_ray_isMetricRay hp hp_lip hp_len hr_X hx₁
      have hL_gt : 2 * Rtilde < L := by linarith
      obtain ⟨_, hw₀⟩ := hseg.nonempty_metricProj (rLift 0)
      obtain ⟨w₀, hw₀_Icc, rfl⟩ := (mem_metricProj_iff.1 hw₀).1
      have hu₁_Icc : u₁ ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
      have hw₀_close : |w₀ - u₁| < 2 * C := by
        have hle : dist (rLift 0) (seg w₀) ≤ dist (rLift 0) (seg u₁) :=
          dist_le_of_mem_metricProj hw₀ ⟨u₁, hu₁_Icc, rfl⟩
        have hd1' : dist (rLift 0) (seg u₁) < C := by simpa [hrLift₀] using hd₁
        rw [← hseg.dist_eq hw₀_Icc hu₁_Icc]
        linarith [dist_triangle (seg w₀) (rLift 0) (seg u₁), dist_comm (seg w₀) (rLift 0)]
      set S : ℝ := dist (rLift 0) (seg 0) + L + Dtilde + 1
      have hS_pos : 0 ≤ S := by have := hseg.nonneg; positivity
      obtain ⟨_, hwS⟩ := hseg.nonempty_metricProj (rLift S)
      obtain ⟨wS, hwS_Icc, rfl⟩ := (mem_metricProj_iff.1 hwS).1
      have hinf_S : Dtilde ≤ Metric.infDist (rLift S) (seg '' Set.Icc 0 L) := by
        have hne_seg : (seg '' Set.Icc 0 L).Nonempty := ⟨seg 0, 0, ⟨le_rfl, hseg.nonneg⟩, rfl⟩
        refine (Metric.le_infDist hne_seg).2 ?_
        rintro _ ⟨u, hu, rfl⟩
        have h0S : dist (rLift S) (rLift 0) = S := by
          rw [hrLift_ray.dist_eq hS_pos le_rfl, sub_zero, abs_of_nonneg hS_pos]
        have h0u : dist (seg 0) (seg u) = u := by
          rw [hseg.dist_eq ⟨le_rfl, hseg.nonneg⟩ hu, zero_sub, abs_neg, abs_of_nonneg hu.1]
        linarith [dist_triangle (rLift S) (seg u) (seg 0),
          dist_triangle (rLift S) (seg 0) (rLift 0),
          dist_comm (seg u) (seg 0), dist_comm (rLift 0) (seg 0), hu.2]
      have hwS_collar : wS ∈ Set.Icc 0 Rtilde ∪ Set.Icc (L - Rtilde) L := by
        rcases hXtilde.metricProj_segment_subset_of_le_infDist hseg hL_gt hinf_S hwS with
          ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩
        · have hwu : wS = u := by
            have := hseg.dist_eq hwS_Icc ⟨hu.1, hu.2.trans (by linarith)⟩
            rw [heq, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at this
            exact this
          exact Or.inl (hwu ▸ hu)
        · have hwu : wS = u := by
            have := hseg.dist_eq hwS_Icc ⟨by linarith [hu.1], hu.2⟩
            rw [heq, dist_self, eq_comm, abs_eq_zero, sub_eq_zero] at this
            exact this
          exact Or.inr (hwu ▸ hu)
      have hrLift_Icc : ContinuousOn rLift (Set.Icc 0 S) := hrLift_cont.mono fun _ ht ↦ ht.1
      have hnet := hXtilde.metricProjImage_net_segment_of_boundary hseg hL_gt hS_pos hrLift_Icc
        hwS_collar hw₀ hwS
      rcases hnet with hleft | hright
      · have hu₀_in : u₀ ∈ Set.Icc Rtilde w₀ :=
          ⟨by linarith, by linarith [(abs_lt.1 hw₀_close).1]⟩
        obtain ⟨z, hz, hdz⟩ := hleft (seg u₀) ⟨u₀, hu₀_in, rfl⟩
        obtain ⟨_, ⟨s, hs, rfl⟩, hds⟩ := hXtilde.exists_dist_lt_four_mul_of_dist_lt_three_mul
          hseg hL_gt ⟨by linarith, by linarith⟩ hz hdz
        have h_low : 96 * C < s := by
          have hs_eq : dist (rLift s) (rLift 0) = s := by
            rw [hrLift_ray.dist_eq hs.1 le_rfl, sub_zero, abs_of_nonneg hs.1]
          rw [hrLift₀] at hs_eq
          have h10 : 98 * C ≤ dist (g₁ • x₀) (g₀ • x₀) := by
            have := hseg.dist_eq (⟨by linarith, by linarith⟩ : u₀ ∈ Set.Icc 0 L) hu₁_Icc
            rw [abs_sub_comm, abs_of_nonneg (by linarith)] at this
            linarith [dist_triangle (seg u₀) (g₀ • x₀) (seg u₁),
              dist_triangle (g₀ • x₀) (g₁ • x₀) (seg u₁),
              dist_comm (seg u₀) (g₀ • x₀), dist_comm (g₀ • x₀) (g₁ • x₀)]
          linarith [dist_triangle (g₁ • x₀) (rLift s) (g₀ • x₀),
            dist_triangle (rLift s) (seg u₀) (g₀ • x₀),
            dist_comm (seg u₀) (rLift s), dist_comm (g₀ • x₀) (seg u₀),
            dist_comm (g₁ • x₀) (rLift s)]
        have h_hi : s < 2 * C := by
          have hs_eq : dist (r_X 0) (r_X s) = s := by
            rw [hr_X.dist_eq le_rfl hs.1, zero_sub, abs_neg, abs_of_nonneg hs.1]
          have hp_eq : p (g₀ • x₀) = r_X 0 := (hp.map_smul g₀).trans hx₀
          have hlip : dist (r_X 0) (r_X s) ≤ dist (g₀ • x₀) (rLift s) := by
            rw [← hp_eq, ← hrLift_proj s hs.1]
            simpa using hp_lip.dist_le_mul (g₀ • x₀) (rLift s)
          linarith [dist_triangle (g₀ • x₀) (seg u₀) (rLift s)]
        linarith
      · have hu₂_in : u₂ ∈ Set.Icc w₀ (L - Rtilde) :=
          ⟨by linarith [(abs_lt.1 hw₀_close).2], by linarith⟩
        obtain ⟨z, hz, hdz⟩ := hright (seg u₂) ⟨u₂, hu₂_in, rfl⟩
        obtain ⟨_, ⟨s, hs, rfl⟩, hds⟩ := hXtilde.exists_dist_lt_four_mul_of_dist_lt_three_mul
          hseg hL_gt ⟨by linarith, by linarith⟩ hz hdz
        have h_low : 96 * C < s := by
          have hs_eq : dist (rLift s) (rLift 0) = s := by
            rw [hrLift_ray.dist_eq hs.1 le_rfl, sub_zero, abs_of_nonneg hs.1]
          rw [hrLift₀] at hs_eq
          have h12 : 98 * C ≤ dist (g₁ • x₀) (g₂ • x₀) := by
            have := hseg.dist_eq hu₁_Icc (⟨by linarith, by linarith⟩ : u₂ ∈ Set.Icc 0 L)
            rw [abs_sub_comm, abs_of_nonneg (by linarith)] at this
            linarith [dist_triangle (seg u₁) (g₁ • x₀) (seg u₂),
              dist_triangle (g₁ • x₀) (g₂ • x₀) (seg u₂),
              dist_comm (seg u₁) (g₁ • x₀)]
          linarith [dist_triangle (g₁ • x₀) (rLift s) (g₂ • x₀),
            dist_triangle (rLift s) (seg u₂) (g₂ • x₀),
            dist_comm (seg u₂) (rLift s), dist_comm (g₂ • x₀) (seg u₂),
            dist_comm (g₁ • x₀) (rLift s)]
        have h_hi : s < 2 * C := by
          have hs_eq : dist (r_X 0) (r_X s) = s := by
            rw [hr_X.dist_eq le_rfl hs.1, zero_sub, abs_neg, abs_of_nonneg hs.1]
          have hp_eq : p (g₂ • x₀) = r_X 0 := (hp.map_smul g₂).trans hx₀
          have hlip : dist (r_X 0) (r_X s) ≤ dist (g₂ • x₀) (rLift s) := by
            rw [← hp_eq, ← hrLift_proj s hs.1]
            simpa using hp_lip.dist_le_mul (g₂ • x₀) (rLift s)
          linarith [dist_triangle (g₂ • x₀) (seg u₂) (rLift s)]
        linarith
    · have hfin : {g : Γ | ((g • ·) '' (Set.univ : Set Xtilde) ∩ Set.univ).Nonempty}.Finite :=
        ProperlyDiscontinuousSMul.finite_disjoint_inter_image
          isCompact_univ isCompact_univ
      obtain ⟨x₀⟩ := ‹Nonempty Xtilde›
      have huniv : (Set.univ : Set Γ) ⊆
          {g : Γ | ((g • ·) '' (Set.univ : Set Xtilde) ∩ Set.univ).Nonempty} := fun g _ ↦
        ⟨g • x₀, ⟨x₀, Set.mem_univ _, rfl⟩, Set.mem_univ _⟩
      exact Set.finite_univ_iff.1 (hfin.subset huniv)

/-- **Covering dichotomy (infinite deck group form)**: under the hypotheses of
`Metric.IsThinSpace.finite_deck_iff_compactSpace_base_or_covering`, $\Gamma$ is infinite if and
only if $X$ is compact and $\tilde{X}$ is non-compact. -/
theorem IsThinSpace.infinite_deck_iff_compactSpace_and_noncompactSpace
    [ProperSpace X] [TauCeti.IsGeodesicSpace X]
    [ProperSpace Xtilde] [Nonempty Xtilde] [TauCeti.IsGeodesicSpace Xtilde]
    [ProperlyDiscontinuousSMul Γ Xtilde]
    {R D Rtilde Dtilde : ℝ} (hX : IsThinSpace R D X) (hXtilde : IsThinSpace Rtilde Dtilde Xtilde)
    {p : Xtilde → X} (hp : IsQuotientCoveringMap p Γ) (hp_lip : LipschitzWith 1 p)
    (hp_len : ∀ (γLift : ℝ → Xtilde) (a b : ℝ), a ≤ b → ContinuousOn γLift (Set.Icc a b) →
      eVariationOn (p ∘ γLift) (Set.Icc a b) = eVariationOn γLift (Set.Icc a b)) :
    Infinite Γ ↔ CompactSpace X ∧ NoncompactSpace Xtilde := by
  rw [← not_finite_iff_infinite,
    hX.finite_deck_iff_compactSpace_base_or_covering hXtilde hp hp_lip hp_len,
    not_or, ← not_compactSpace_iff, not_not, ← not_compactSpace_iff]

end CoveringDichotomy

/-! ### Infinite-order loops in thin metric coverings -/

section InfiniteOrderLoops

variable {X Xtilde Γ : Type*} [MetricSpace X] [MetricSpace Xtilde]
  [Group Γ] [MulAction Γ Xtilde]

private lemma exists_isMetricSegment_from_isCompact [TauCeti.IsGeodesicSpace X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) (x : X) :
    ∃ σ : ℝ → X, IsMetricSegment σ (Metric.infDist x K) ∧ σ 0 ∈ K ∧
      σ (Metric.infDist x K) = x := by
  obtain ⟨y₀, hy₀, hyd⟩ := hK.exists_infDist_eq_dist hne x
  set S : ℝ := Metric.infDist x K
  have hS : 0 ≤ S := Metric.infDist_nonneg
  have hdist : dist y₀ x = S := by rw [dist_comm, hyd]
  obtain ⟨γ₀, hγ₀⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y₀ x
  rcases eq_or_lt_of_le hS with h0 | hpos
  · refine ⟨fun _ ↦ y₀, isMetricSegment_iff.2 ⟨hS, fun s hs t ht ↦ ?_⟩, hy₀, ?_⟩
    · rw [dist_self, show s = 0 by linarith [hs.1, hs.2], show t = 0 by linarith [ht.1, ht.2],
        sub_self, abs_zero]
    · exact dist_eq_zero.1 (hdist.trans h0.symm)
  · refine ⟨fun t ↦ γ₀ (t / S), isMetricSegment_iff.2 ⟨hS, fun s hs t ht ↦ ?_⟩, ?_, ?_⟩
    · have hs' : s / S ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hS, (div_le_one hpos).2 hs.2⟩
      have ht' : t / S ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hS, (div_le_one hpos).2 ht.2⟩
      rw [hγ₀.dist_eq _ hs' _ ht', hdist, ← sub_div, abs_div, abs_of_pos hpos,
        div_mul_cancel₀ _ hpos.ne']
    · simpa [zero_div, hγ₀.source] using hy₀
    · dsimp only; rw [div_self hpos.ne', hγ₀.target]

/-- **Infinite-order loop neighborhood bound**: under the covering hypotheses of
`Metric.IsThinSpace.finite_deck_iff_compactSpace_base_or_covering`, if
$\gamma : [0, L_\gamma] \to X$ is a continuous rectifiable loop lifting to a curve
$\tilde{\gamma}_0$ with $\tilde{\gamma}_0(L_\gamma) = g \cdot \tilde{\gamma}_0(0)$ for an
infinite-order deck transformation $g \in \Gamma$, then $\gamma([0, L_\gamma])$ is $10C$-dense in
$X$, where $C = 200 \max\{R, \tilde{R}\}$. -/
theorem IsThinSpace.dist_loop_lt_of_infinite_order
    [TauCeti.IsGeodesicSpace X]
    [ProperSpace Xtilde] [TauCeti.IsGeodesicSpace Xtilde]
    [IsIsometricSMul Γ Xtilde] [ProperlyDiscontinuousSMul Γ Xtilde]
    {R D Rtilde Dtilde : ℝ} (hX : IsThinSpace R D X) (hXtilde : IsThinSpace Rtilde Dtilde Xtilde)
    {p : Xtilde → X} (hp : IsQuotientCoveringMap p Γ) (hp_lip : LipschitzWith 1 p)
    (hp_len : ∀ (γLift : ℝ → Xtilde) (a b : ℝ), a ≤ b → ContinuousOn γLift (Set.Icc a b) →
      eVariationOn (p ∘ γLift) (Set.Icc a b) = eVariationOn γLift (Set.Icc a b))
    {Lγ : ℝ} (hLγ : 0 ≤ Lγ) {γ : ℝ → X} (hγ_cont : ContinuousOn γ (Set.Icc 0 Lγ))
    (hγ_bv : BoundedVariationOn γ (Set.Icc 0 Lγ))
    {γ₀Lift : ℝ → Xtilde} (hγ₀Lift_cont : ContinuousOn γ₀Lift (Set.Icc 0 Lγ))
    (hγ₀Lift_proj : Set.EqOn (p ∘ γ₀Lift) γ (Set.Icc 0 Lγ))
    {g : Γ} (hg_lift : γ₀Lift Lγ = g • γ₀Lift 0) (hg_ord : orderOf g = 0) :
    ∀ x : X, Metric.infDist x (γ '' Set.Icc 0 Lγ) < 10 * (200 * max R Rtilde) := by
  have hR := hX.R_pos
  have hRtilde := hXtilde.R_pos
  have hDtilde := hXtilde.D_pos
  have h20tilde := hXtilde.twenty_mul_le
  set C : ℝ := 200 * max R Rtilde
  have hC_pos : 0 < C := by positivity
  have hRC : Rtilde ≤ C / 200 := by dsimp [C]; linarith [le_max_right R Rtilde]
  have hDC : Dtilde ≤ C / 4000 := by linarith
  have hg_ne : g ≠ 1 := fun h1 ↦ by simp [h1] at hg_ord
  have hγ₀Lift_ne : γ₀Lift Lγ ≠ γ₀Lift 0 := fun heq ↦ by
    have := hp.isCancelSMul
    exact hg_ne (IsCancelSMul.right_cancel g 1 (γ₀Lift 0) (by simpa [← hg_lift] using heq))
  have hvar_eq : eVariationOn γ₀Lift (Set.Icc 0 Lγ) = eVariationOn γ (Set.Icc 0 Lγ) := by
    rw [← hp_len γ₀Lift 0 Lγ hLγ hγ₀Lift_cont]
    exact eVariationOn.eq_of_eqOn hγ₀Lift_proj
  have hγ₀Lift_bv : BoundedVariationOn γ₀Lift (Set.Icc 0 Lγ) := by
    change eVariationOn γ₀Lift (Set.Icc 0 Lγ) ≠ ⊤
    rw [hvar_eq]
    exact hγ_bv
  set L : ℝ := (eVariationOn γ₀Lift (Set.Icc 0 Lγ)).toReal
  have hL_pos : 0 < L := by
    have h0_lt : 0 < edist (γ₀Lift 0) (γ₀Lift Lγ) := edist_pos.2 hγ₀Lift_ne.symm
    have hle : edist (γ₀Lift 0) (γ₀Lift Lγ) ≤ eVariationOn γ₀Lift (Set.Icc 0 Lγ) :=
      eVariationOn.edist_le γ₀Lift (left_mem_Icc.2 hLγ) (right_mem_Icc.2 hLγ)
    exact ENNReal.toReal_pos (lt_of_lt_of_le h0_lt hle).ne' hγ₀Lift_bv
  obtain ⟨α, hα_lip, hα_eq, _⟩ := hγ₀Lift_bv.exists_arclength_factorization hγ₀Lift_cont hLγ
  have hα_0 : α 0 = γ₀Lift 0 := by
    have h := hα_eq (left_mem_Icc.2 hLγ)
    simpa [variationOnFromTo.self] using h
  have hα_L : α L = g • α 0 := by
    have h := hα_eq (right_mem_Icc.2 hLγ)
    have hvar_L : variationOnFromTo γ₀Lift (Set.Icc 0 Lγ) 0 Lγ = L := by
      simp [L, variationOnFromTo.eq_of_le γ₀Lift (Set.Icc 0 Lγ) hLγ]
    rw [Function.comp_apply, hvar_L] at h
    rw [h, hg_lift, hα_0]
  have hα_img : α '' Set.Icc 0 L = γ₀Lift '' Set.Icc 0 Lγ := by
    rw [← hγ₀Lift_bv.image_variationOnFromTo_Icc hγ₀Lift_cont hLγ, Set.image_image]
    exact Set.image_congr hα_eq
  let γLift : ℝ → Xtilde := fun t ↦ (g ^ Nat.floor (t / L)) • α (t - (Nat.floor (t / L) : ℝ) * L)
  have hγLift_piece : ∀ (n : ℕ) (t : ℝ), t ∈ Set.Icc ((n : ℝ) * L) (((n + 1 : ℕ) : ℝ) * L) →
      γLift t = (g ^ n) • α (t - (n : ℝ) * L) := fun n t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · have hfl : Nat.floor (t / L) = n := by
        rw [Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hL_pos.le)]
        constructor
        · exact (le_div_iff₀ hL_pos).2 ht.1
        · exact (div_lt_iff₀ hL_pos).2 (by simpa using hlt)
      simp [γLift, hfl]
    · have hfl : Nat.floor (t / L) = n + 1 := by
        rw [heq, mul_div_cancel_right₀ _ hL_pos.ne', Nat.floor_natCast]
      have hsub : t - ((n + 1 : ℕ) : ℝ) * L = 0 := by rw [heq]; ring
      have hsub' : t - (n : ℝ) * L = L := by rw [heq]; push_cast; ring
      simp only [γLift, hfl, hsub, hsub', pow_succ, mul_smul, ← hα_L]
  have hγLift_cont : ContinuousOn γLift (Set.Ici 0) := by
    intro t ht
    obtain ⟨N, hN⟩ : ∃ N : ℕ, t < ((N + 1 : ℕ) : ℝ) * L := by
      obtain ⟨N, hN⟩ := exists_nat_gt (t / L)
      exact ⟨N, by
        have := (div_lt_iff₀ hL_pos).1 hN
        linarith [show (N : ℝ) * L < ((N + 1 : ℕ) : ℝ) * L by push_cast; linarith]⟩
    have hsub_cont : ∀ M : ℕ, ContinuousOn γLift (Set.Icc 0 (((M + 1 : ℕ) : ℝ) * L)) := by
      intro M
      induction M with
      | zero =>
        refine ((hα_lip.continuousOn.comp
          (continuous_sub_right (((0 : ℕ) : ℝ) * L)).continuousOn
          fun u hu ↦ ⟨by simp at hu ⊢; linarith, by simpa using hu.2⟩).const_smul (g ^ 0)).congr
            fun u hu ↦ hγLift_piece 0 u ⟨by simpa using hu.1, by simpa using hu.2⟩
      | succ k ih =>
        have hright : ContinuousOn γLift (Set.Icc (((k + 1 : ℕ) : ℝ) * L)
            (((k + 2 : ℕ) : ℝ) * L)) := by
          refine ((hα_lip.continuousOn.comp
            (continuous_sub_right (((k + 1 : ℕ) : ℝ) * L)).continuousOn
            fun u hu ↦ ⟨by linarith [hu.1], by push_cast at hu ⊢; linarith [hu.2]⟩).const_smul
              (g ^ (k + 1))).congr fun u hu ↦ hγLift_piece (k + 1) u hu
        have hunion : Set.Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) * L) ∪
            Set.Icc (((k + 1 : ℕ) : ℝ) * L) (((k + 2 : ℕ) : ℝ) * L) =
            Set.Icc 0 (((k + 2 : ℕ) : ℝ) * L) :=
          Set.Icc_union_Icc_eq_Icc (by have := hL_pos.le; positivity)
            (by have := hL_pos.le; push_cast; linarith)
        rw [← hunion]
        exact ContinuousOn.union_of_isClosed ih hright isClosed_Icc isClosed_Icc
    have hmem : Set.Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * L) ∈ 𝓝[Set.Ici 0] t := by
      rw [← Set.Ici_inter_Iic]
      exact inter_mem_nhdsWithin (Set.Ici 0) (Iic_mem_nhds hN)
    exact ((hsub_cont N).continuousWithinAt ⟨ht, hN.le⟩).mono_of_mem_nhdsWithin hmem
  have hγLift_proj : ∀ t ≥ 0, p (γLift t) ∈ γ '' Set.Icc 0 Lγ := fun t ht ↦ by
    set n : ℕ := Nat.floor (t / L)
    have hfl_le : (n : ℝ) ≤ t / L := Nat.floor_le (div_nonneg ht hL_pos.le)
    have hfl_lt : t / L < (n : ℝ) + 1 := Nat.lt_floor_add_one (t / L)
    have hu_Icc : t - (n : ℝ) * L ∈ Set.Icc 0 L :=
      ⟨by linarith [(le_div_iff₀ hL_pos).1 hfl_le], by linarith [(div_lt_iff₀ hL_pos).1 hfl_lt]⟩
    have hmem_α : α (t - (n : ℝ) * L) ∈ α '' Set.Icc 0 L := ⟨_, hu_Icc, rfl⟩
    rw [hα_img] at hmem_α
    obtain ⟨s, hs, hs_eq⟩ := hmem_α
    refine ⟨s, hs, ?_⟩
    have hfl : γLift t = (g ^ n) • α (t - (n : ℝ) * L) := rfl
    rw [hfl, hp.map_smul, ← hs_eq]
    exact (hγ₀Lift_proj hs).symm
  have hγLift_unb : ¬ Bornology.IsBounded (γLift '' Set.Ici 0) := by
    intro hbdd
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (α 0)
    have hfin : {h : Γ | ((h • ·) '' Metric.closedBall (α 0) M ∩
        Metric.closedBall (α 0) M).Nonempty}.Finite :=
      ProperlyDiscontinuousSMul.finite_disjoint_inter_image
        (isCompact_closedBall (α 0) M) (isCompact_closedBall (α 0) M)
    have hpow_mem : ∀ k : ℕ, g ^ k ∈ {h : Γ | ((h • ·) '' Metric.closedBall (α 0) M ∩
        Metric.closedBall (α 0) M).Nonempty} := fun k ↦ by
      have hk_mem : γLift ((k : ℝ) * L) ∈ Metric.closedBall (α 0) M :=
        hM ⟨(k : ℝ) * L, mul_nonneg (Nat.cast_nonneg k) hL_pos.le, rfl⟩
      have hk_eq : γLift ((k : ℝ) * L) = (g ^ k) • α 0 := by
        simp [γLift, mul_div_cancel_right₀ _ hL_pos.ne']
      rw [hk_eq] at hk_mem
      exact ⟨(g ^ k) • α 0, ⟨α 0, Metric.mem_closedBall_self
        (le_trans dist_nonneg (Metric.mem_closedBall.1 hk_mem)), rfl⟩, hk_mem⟩
    let S_Γ := {h : Γ | ((h • ·) '' Metric.closedBall (α 0) M ∩
        Metric.closedBall (α 0) M).Nonempty}
    have : Finite S_Γ := hfin.to_subtype
    obtain ⟨k₁, k₂, hne, heq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨g ^ k, hpow_mem k⟩ : S_Γ))
    have hpow_eq : g ^ k₁ = g ^ k₂ := congrArg Subtype.val heq
    rw [pow_eq_pow_iff_modEq, hg_ord, Nat.modEq_zero_iff] at hpow_eq
    exact hne hpow_eq
  have hXtilde_ncmp : NoncompactSpace Xtilde := ⟨fun hcmp ↦
    hγLift_unb (hcmp.isBounded.subset (Set.subset_univ _))⟩
  have hnet_ex : ∃ (seg : ℝ → Xtilde) (Lseg t₁ t₂ : ℝ),
      IsMetricSegment seg Lseg ∧ 2 * Rtilde < Lseg ∧ Rtilde ≤ t₁ ∧ t₂ ≤ Lseg - Rtilde ∧
        t₂ - t₁ = 100 * C + 100 * L ∧
        ∀ y ∈ seg '' Set.Icc t₁ t₂, ∃ T ≥ 0,
          ∃ z ∈ metricProjImage (seg '' Set.Icc 0 Lseg) (γLift '' Set.Icc 0 T),
            dist y z < 3 * Dtilde := by
    set M₀ : ℝ := 100 * C + 100 * L
    have hM₀_pos : 0 < M₀ := by positivity
    rcases hXtilde.exists_isMetricLine_or_isMetricRay_nhd with
        ⟨ltilde, hltilde, hnhd_tilde⟩ | ⟨rtilde, hrtilde, hnhd_tilde⟩
    · obtain ⟨_, hw₀⟩ := hltilde.nonempty_metricProj (γLift 0)
      obtain ⟨w₀, rfl⟩ := (mem_metricProj_iff.1 hw₀).1
      obtain ⟨_, ⟨T, hT0, rfl⟩, hT_far⟩ : ∃ y ∈ γLift '' Set.Ici 0,
          2 * M₀ + 10 * C + Dtilde < dist y (ltilde w₀) := by
        by_contra hall
        push Not at hall
        exact hγLift_unb (Metric.isBounded_iff.2 ⟨2 * (2 * M₀ + 10 * C + Dtilde),
          fun y hy z hz ↦ by
            linarith [hall y hy, hall z hz, dist_triangle y (ltilde w₀) z,
              dist_comm (ltilde w₀) z]⟩)
      obtain ⟨_, hwT⟩ := hltilde.nonempty_metricProj (γLift T)
      obtain ⟨wT, rfl⟩ := (mem_metricProj_iff.1 hwT).1
      have hwT_d : dist (γLift T) (ltilde wT) < Dtilde := by
        rw [dist_eq_infDist_of_mem_metricProj hwT]; exact hnhd_tilde (γLift T)
      have hdiff : 2 * M₀ < |wT - w₀| := by
        rw [← Real.dist_eq, ← hltilde.isometry.dist_eq]
        linarith [dist_triangle (γLift T) (ltilde wT) (ltilde w₀), dist_comm (γLift T) (ltilde wT)]
      obtain ⟨MT, hMT⟩ := (isCompact_Icc.image_of_continuousOn
        (hγLift_cont.mono fun _ ht ↦ ht.1)).isBounded.subset_closedBall (ltilde 0)
      set B : ℝ := 2 * max MT 0 + |w₀| + |wT| + M₀ + Rtilde + 1
      have hMT_nonneg : 0 ≤ max MT 0 := le_max_right MT 0
      have hB_gt : M₀ + Rtilde < B := by
        dsimp [B]; linarith [abs_nonneg w₀, abs_nonneg wT]
      set base : ℝ := min w₀ wT - B
      set Lseg : ℝ := (max w₀ wT - min w₀ wT) + 2 * B
      set seg : ℝ → Xtilde := fun u ↦ ltilde (base + u)
      have hmin_max : min w₀ wT ≤ max w₀ wT := min_le_max
      have hseg : IsMetricSegment seg Lseg :=
        hltilde.isMetricSegment_shift base (by dsimp [Lseg]; linarith)
      have hLseg_gt : 2 * Rtilde < Lseg := by dsimp [Lseg]; linarith
      have hproj_eq : ∀ s ∈ Set.Icc 0 T,
          metricProj (seg '' Set.Icc 0 Lseg) (γLift s) = metricProj (Set.range ltilde) (γLift s) :=
        fun s hs ↦ by
          refine metricProj_eq_of_subset (by rintro _ ⟨u, -, rfl⟩; exact ⟨base + u, rfl⟩)
            (hltilde.nonempty_metricProj (γLift s)) ?_
          rintro z hz
          have hd0 : dist (γLift s) z ≤ dist (γLift s) (ltilde 0) :=
            dist_le_of_mem_metricProj hz ⟨0, rfl⟩
          obtain ⟨w, rfl⟩ := (mem_metricProj_iff.1 hz).1
          have hw_le : dist (ltilde w) (ltilde 0) ≤ 2 * dist (γLift s) (ltilde 0) := by
            linarith [dist_triangle (ltilde w) (γLift s) (ltilde 0), dist_comm (ltilde w) (γLift s)]
          rw [hltilde.isometry.dist_eq, Real.dist_eq, sub_zero] at hw_le
          have hγs_le : dist (γLift s) (ltilde 0) ≤ max MT 0 :=
            (Metric.mem_closedBall.1 (hMT ⟨s, hs, rfl⟩)).trans (le_max_left _ _)
          have hw_abs : |w| ≤ 2 * max MT 0 := hw_le.trans (by linarith)
          have hlo : base ≤ w := by
            dsimp [base, B]; linarith [min_le_left w₀ wT, (abs_le.1 hw_abs).1, le_abs_self w₀,
              abs_nonneg wT]
          have hhi : w ≤ base + Lseg := by
            dsimp [base, Lseg, B]; linarith [le_max_left w₀ wT,
              (abs_le.1 hw_abs).2, neg_le_abs w₀, abs_nonneg wT]
          exact ⟨w - base, ⟨by linarith, by linarith⟩, by simp [seg]⟩
      set u₀ : ℝ := w₀ - base
      set uT : ℝ := wT - base
      have hu₀_proj : seg u₀ ∈ metricProj (seg '' Set.Icc 0 Lseg) (γLift 0) := by
        rw [hproj_eq 0 ⟨le_rfl, hT0⟩]; simpa [seg, u₀] using hw₀
      have huT_proj : seg uT ∈ metricProj (seg '' Set.Icc 0 Lseg) (γLift T) := by
        rw [hproj_eq T ⟨hT0, le_rfl⟩]; simpa [seg, uT] using hwT
      have hu₀_in : u₀ ∈ Set.Ioo Rtilde (Lseg - Rtilde) := by
        dsimp [u₀, base, Lseg]
        refine ⟨by linarith [min_le_left w₀ wT], by linarith [le_max_left w₀ wT]⟩
      have huT_in : uT ∈ Set.Ioo Rtilde (Lseg - Rtilde) := by
        dsimp [uT, base, Lseg]
        refine ⟨by linarith [min_le_right w₀ wT], by linarith [le_max_right w₀ wT]⟩
      rcases le_total w₀ wT with hwle | hwle
      · have hnet := hXtilde.metricProjImage_net_segment_of_interior hseg hLseg_gt hT0
          (hγLift_cont.mono fun _ ht ↦ ht.1) hu₀_in huT_in hu₀_proj huT_proj
        rcases hnet with hmid | hside
        · refine ⟨seg, Lseg, u₀, u₀ + M₀, hseg, hLseg_gt, hu₀_in.1.le, ?_, by ring,
            fun y hy ↦ ⟨T, hT0, ?_⟩⟩
          · have : 2 * M₀ < uT - u₀ := by
              have : |wT - w₀| = wT - w₀ := abs_of_nonneg (sub_nonneg.2 hwle)
              dsimp [uT, u₀]; linarith
            linarith [huT_in.2]
          · refine hmid y ?_
            obtain ⟨u, hu, rfl⟩ := hy
            have : 2 * M₀ < uT - u₀ := by
              have : |wT - w₀| = wT - w₀ := abs_of_nonneg (sub_nonneg.2 hwle)
              dsimp [uT, u₀]; linarith
            exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩
        · refine ⟨seg, Lseg, uT, uT + M₀, hseg, hLseg_gt, huT_in.1.le, ?_, by ring,
            fun y hy ↦ ⟨T, hT0, ?_⟩⟩
          · dsimp [uT, base, Lseg]; linarith [le_max_right w₀ wT]
          · refine hside y (Or.inr ?_)
            obtain ⟨u, hu, rfl⟩ := hy
            refine ⟨u, ⟨hu.1, ?_⟩, rfl⟩
            dsimp [uT, base, Lseg] at hu ⊢
            linarith [le_max_right w₀ wT, hu.2]
      · let γLift_rev : ℝ → Xtilde := fun s ↦ γLift (T - s)
        have hγLift_Icc : ContinuousOn γLift (Set.Icc 0 T) := hγLift_cont.mono fun _ ht ↦ ht.1
        have hγLift_rev_cont : ContinuousOn γLift_rev (Set.Icc 0 T) :=
          hγLift_Icc.comp (by fun_prop) fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hnet := hXtilde.metricProjImage_net_segment_of_interior hseg hLseg_gt hT0
          hγLift_rev_cont huT_in hu₀_in
          (by rw [show γLift_rev 0 = γLift T by simp [γLift_rev]]; exact huT_proj)
          (by rw [show γLift_rev T = γLift 0 by simp [γLift_rev]]; exact hu₀_proj)
        have himg_rev : γLift_rev '' Set.Icc 0 T = γLift '' Set.Icc 0 T := by
          ext z; exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨T - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, h⟩,
            fun ⟨s, hs, h⟩ ↦ ⟨T - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
              by simpa [γLift_rev] using h⟩⟩
        rw [himg_rev] at hnet
        rcases hnet with hmid | hside
        · refine ⟨seg, Lseg, uT, uT + M₀, hseg, hLseg_gt, huT_in.1.le, ?_, by ring,
            fun y hy ↦ ⟨T, hT0, ?_⟩⟩
          · have : 2 * M₀ < u₀ - uT := by
              have : |wT - w₀| = w₀ - wT := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hwle)]
              dsimp [uT, u₀]; linarith
            linarith [hu₀_in.2]
          · refine hmid y ?_
            obtain ⟨u, hu, rfl⟩ := hy
            have : 2 * M₀ < u₀ - uT := by
              have : |wT - w₀| = w₀ - wT := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hwle)]
              dsimp [uT, u₀]; linarith
            exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩
        · refine ⟨seg, Lseg, u₀, u₀ + M₀, hseg, hLseg_gt, hu₀_in.1.le, ?_, by ring,
            fun y hy ↦ ⟨T, hT0, ?_⟩⟩
          · dsimp [u₀, base, Lseg]; linarith [le_max_left w₀ wT]
          · refine hside y (Or.inr ?_)
            obtain ⟨u, hu, rfl⟩ := hy
            refine ⟨u, ⟨hu.1, ?_⟩, rfl⟩
            dsimp [u₀, base, Lseg] at hu ⊢
            linarith [le_max_left w₀ wT, hu.2]
    · obtain ⟨_, hw₀⟩ := hrtilde.nonempty_metricProj (γLift 0)
      obtain ⟨w₀, hw₀_nonneg, rfl⟩ := (mem_metricProj_iff.1 hw₀).1
      obtain ⟨_, ⟨T, hT0, rfl⟩, hT_far⟩ : ∃ y ∈ γLift '' Set.Ici 0,
          w₀ + 2 * M₀ + 10 * C + 10 * Rtilde < dist y (rtilde 0) := by
        by_contra hall
        push Not at hall
        exact hγLift_unb (Metric.isBounded_iff.2
          ⟨2 * (w₀ + 2 * M₀ + 10 * C + 10 * Rtilde), fun y hy z hz ↦ by
            linarith [hall y hy, hall z hz, dist_triangle y (rtilde 0) z,
              dist_comm (rtilde 0) z]⟩)
      obtain ⟨_, hwT⟩ := hrtilde.nonempty_metricProj (γLift T)
      obtain ⟨wT, hwT_nonneg, rfl⟩ := (mem_metricProj_iff.1 hwT).1
      have hwT_d : dist (γLift T) (rtilde wT) < 10 * Rtilde := by
        rw [dist_eq_infDist_of_mem_metricProj hwT]; exact hnhd_tilde (γLift T)
      have hwT_gt : w₀ + 2 * M₀ + 10 * C < wT := by
        have h0w : dist (rtilde wT) (rtilde 0) = wT := by
          rw [hrtilde.dist_eq hwT_nonneg le_rfl, sub_zero, abs_of_nonneg hwT_nonneg]
        linarith [dist_triangle (γLift T) (rtilde wT) (rtilde 0)]
      have hγLift_Icc : ContinuousOn γLift (Set.Icc 0 T) := hγLift_cont.mono fun _ ht ↦ ht.1
      obtain ⟨MT, hMT⟩ :=
        ((isCompact_Icc (a := 0) (b := T)).image_of_continuousOn
          hγLift_Icc).isBounded.subset_closedBall (rtilde 0)
      set Lseg : ℝ := 2 * max MT 0 + wT + M₀ + Rtilde + 1
      have hMT_nonneg : 0 ≤ max MT 0 := le_max_right MT 0
      have hwT_nonneg' : 0 ≤ wT := Set.mem_Ici.1 hwT_nonneg
      have hLseg_gt : 2 * Rtilde < Lseg := by dsimp [Lseg]; linarith
      have hseg : IsMetricSegment rtilde Lseg :=
        hrtilde.isMetricSegment_of_nonneg (by dsimp [Lseg]; linarith)
      have hproj_eq : ∀ s ∈ Set.Icc 0 T,
          metricProj (rtilde '' Set.Icc 0 Lseg) (γLift s) =
            metricProj (rtilde '' Set.Ici 0) (γLift s) := fun s hs ↦ by
        refine metricProj_eq_of_subset
          (Set.image_mono (show Set.Icc 0 Lseg ⊆ Set.Ici 0 from fun _ hu ↦ hu.1))
          (hrtilde.nonempty_metricProj (γLift s)) ?_
        rintro z hz
        have hd0 : dist (γLift s) z ≤ dist (γLift s) (rtilde 0) :=
          dist_le_of_mem_metricProj hz ⟨0, le_rfl, rfl⟩
        obtain ⟨w, hw0, rfl⟩ := (mem_metricProj_iff.1 hz).1
        have hw_le : dist (rtilde w) (rtilde 0) ≤ 2 * dist (γLift s) (rtilde 0) := by
          linarith [dist_triangle (rtilde w) (γLift s) (rtilde 0), dist_comm (rtilde w) (γLift s)]
        rw [hrtilde.dist_eq hw0 le_rfl, sub_zero, abs_of_nonneg hw0] at hw_le
        have hγs_le : dist (γLift s) (rtilde 0) ≤ max MT 0 :=
          (Metric.mem_closedBall.1 (hMT ⟨s, hs, rfl⟩)).trans (le_max_left _ _)
        exact ⟨w, ⟨hw0, by dsimp [Lseg]; linarith⟩, rfl⟩
      have hu₀_proj : rtilde w₀ ∈ metricProj (rtilde '' Set.Icc 0 Lseg) (γLift 0) := by
        rw [hproj_eq 0 ⟨le_rfl, hT0⟩]; exact hw₀
      have huT_proj : rtilde wT ∈ metricProj (rtilde '' Set.Icc 0 Lseg) (γLift T) := by
        rw [hproj_eq T ⟨hT0, le_rfl⟩]; exact hwT
      have hwT_in : wT ∈ Set.Ioo Rtilde (Lseg - Rtilde) :=
        ⟨by linarith [Set.mem_Ici.1 hw₀_nonneg], by dsimp [Lseg]; linarith⟩
      rcases le_or_gt w₀ Rtilde with hw₀_bd | hw₀_int
      · let γLift_rev : ℝ → Xtilde := fun s ↦ γLift (T - s)
        have hγLift_rev_cont : ContinuousOn γLift_rev (Set.Icc 0 T) :=
          hγLift_Icc.comp (by fun_prop) fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hnet := hXtilde.metricProjImage_net_segment_of_boundary hseg hLseg_gt hT0
          hγLift_rev_cont (Or.inl ⟨hw₀_nonneg, hw₀_bd⟩)
          (by rw [show γLift_rev 0 = γLift T by simp [γLift_rev]]; exact huT_proj)
          (by rw [show γLift_rev T = γLift 0 by simp [γLift_rev]]; exact hu₀_proj)
        have himg_rev : γLift_rev '' Set.Icc 0 T = γLift '' Set.Icc 0 T := by
          ext z; exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨T - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, h⟩,
            fun ⟨s, hs, h⟩ ↦ ⟨T - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
              by simpa [γLift_rev] using h⟩⟩
        rw [himg_rev] at hnet
        rcases hnet with hleft | hright
        · refine ⟨rtilde, Lseg, wT - M₀, wT, hseg, hLseg_gt,
            by linarith [Set.mem_Ici.1 hw₀_nonneg], hwT_in.2.le, by ring,
            fun y hy ↦ ⟨T, hT0, hleft y ?_⟩⟩
          obtain ⟨u, hu, rfl⟩ := hy
          exact ⟨u, ⟨by linarith [Set.mem_Ici.1 hw₀_nonneg, hu.1], hu.2⟩, rfl⟩
        · refine ⟨rtilde, Lseg, wT, wT + M₀, hseg, hLseg_gt, hwT_in.1.le,
            by dsimp [Lseg]; linarith [le_max_right MT 0], by ring,
            fun y hy ↦ ⟨T, hT0, hright y ?_⟩⟩
          obtain ⟨u, hu, rfl⟩ := hy
          exact ⟨u, ⟨hu.1, by dsimp [Lseg] at hu ⊢; linarith [le_max_right MT 0, hu.2]⟩, rfl⟩
      · have hw₀_in : w₀ ∈ Set.Ioo Rtilde (Lseg - Rtilde) :=
          ⟨hw₀_int, by linarith [hwT_in.2]⟩
        have hnet := hXtilde.metricProjImage_net_segment_of_interior hseg hLseg_gt hT0
          (hγLift_cont.mono fun _ ht ↦ ht.1) hw₀_in hwT_in hu₀_proj huT_proj
        rcases hnet with hmid | hside
        · refine ⟨rtilde, Lseg, w₀, w₀ + M₀, hseg, hLseg_gt, hw₀_in.1.le,
            by linarith [hwT_in.2], by ring, fun y hy ↦ ⟨T, hT0, hmid y ?_⟩⟩
          obtain ⟨u, hu, rfl⟩ := hy
          exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, rfl⟩
        · refine ⟨rtilde, Lseg, wT, wT + M₀, hseg, hLseg_gt, hwT_in.1.le,
            by dsimp [Lseg]; linarith [le_max_right MT 0], by ring,
            fun y hy ↦ ⟨T, hT0, hside y (Or.inr ?_)⟩⟩
          obtain ⟨u, hu, rfl⟩ := hy
          exact ⟨u, ⟨hu.1, by dsimp [Lseg] at hu ⊢; linarith [le_max_right MT 0, hu.2]⟩, rfl⟩
  obtain ⟨seg, Lseg, t₁, t₂, hseg, hLseg_gt, ht₁, ht₂, ht12, hnet⟩ := hnet_ex
  intro x
  by_contra hnot
  push Not at hnot
  set m : ℝ := (t₁ + t₂) / 2
  have hm_int : m ∈ Set.Icc (Rtilde + 3 * Dtilde) (Lseg - Rtilde - 3 * Dtilde) :=
    ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hm_mem : seg m ∈ seg '' Set.Icc t₁ t₂ :=
    ⟨m, ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩, rfl⟩
  obtain ⟨T₀, hT₀, z₀, hz₀, hdz₀⟩ := hnet (seg m) hm_mem
  obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hds₀⟩ := hXtilde.exists_dist_lt_four_mul_of_dist_lt_three_mul
    hseg hLseg_gt hm_int hz₀ hdz₀
  have hγ_cpt : IsCompact (γ '' Set.Icc 0 Lγ) := isCompact_Icc.image_of_continuousOn hγ_cont
  have hγ_ne : (γ '' Set.Icc 0 Lγ).Nonempty := ⟨γ 0, 0, left_mem_Icc.2 hLγ, rfl⟩
  obtain ⟨σ, hσ, hσ0_mem, hσ_end⟩ := exists_isMetricSegment_from_isCompact hγ_cpt hγ_ne x
  set S : ℝ := Metric.infDist x (γ '' Set.Icc 0 Lγ)
  have hS : 10 * C ≤ S := hnot
  obtain ⟨u, hu_Icc, hu_eq⟩ : ∃ u ∈ Set.Icc 0 L, p (α u) = σ 0 := by
    have hmem : σ 0 ∈ p '' (γ₀Lift '' Set.Icc 0 Lγ) := by
      obtain ⟨s, hs, hs_eq⟩ := hσ0_mem
      exact ⟨γ₀Lift s, ⟨s, hs, rfl⟩, by simpa [← hs_eq] using hγ₀Lift_proj hs⟩
    rw [← hα_img] at hmem
    obtain ⟨_, ⟨u, hu, rfl⟩, hpu⟩ := hmem
    exact ⟨u, hu, hpu⟩
  set n₀ : ℕ := Nat.floor (s₀ / L)
  set x₀Lift : Xtilde := (g ^ n₀) • α u
  have hx₀Lift_proj : p x₀Lift = σ 0 := (hp.map_smul (g ^ n₀)).trans hu_eq
  have hx₀Lift_dist : dist x₀Lift (γLift s₀) ≤ L := by
    have hfl_le : (n₀ : ℝ) ≤ s₀ / L := Nat.floor_le (div_nonneg hs₀.1 hL_pos.le)
    have hfl_lt : s₀ / L < (n₀ : ℝ) + 1 := Nat.lt_floor_add_one (s₀ / L)
    have hr_Icc : s₀ - (n₀ : ℝ) * L ∈ Set.Icc 0 L :=
      ⟨by linarith [(le_div_iff₀ hL_pos).1 hfl_le], by linarith [(div_lt_iff₀ hL_pos).1 hfl_lt]⟩
    change dist ((g ^ n₀) • α u) ((g ^ n₀) • α (s₀ - (n₀ : ℝ) * L)) ≤ L
    rw [dist_smul]
    have hlip := hα_lip.dist_le_mul u hu_Icc (s₀ - (n₀ : ℝ) * L) hr_Icc
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
    exact hlip.trans (abs_le.2 ⟨by linarith [hu_Icc.1, hr_Icc.2], by linarith [hu_Icc.2, hr_Icc.1]⟩)
  obtain ⟨σLift, _, hσLift₀, hσLift_proj, hσLift_seg⟩ :=
    lift_isMetricSegment hp hp_lip hp_len (by linarith) hσ hx₀Lift_proj
  set qLift : Xtilde := σLift (10 * C)
  have h10C_Icc : 10 * C ∈ Set.Icc 0 S := ⟨by linarith, hS⟩
  have hqLift_far : ∀ s ≥ 0, 10 * C ≤ dist qLift (γLift s) := fun s hs0 ↦ by
    have hpq_mem : p (γLift s) ∈ γ '' Set.Icc 0 Lγ := hγLift_proj s hs0
    have hS_le : S ≤ dist (σ S) (p (γLift s)) := by
      rw [hσ_end]; exact Metric.infDist_le_dist_of_mem hpq_mem
    have hσ_10S : dist (σ (10 * C)) (σ S) = S - 10 * C := by
      rw [hσ.dist_eq h10C_Icc ⟨by linarith, le_rfl⟩, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 hS)]
    have h_base : 10 * C ≤ dist (σ (10 * C)) (p (γLift s)) := by
      linarith [dist_triangle (σ S) (σ (10 * C)) (p (γLift s)), dist_comm (σ S) (σ (10 * C))]
    have h_lip : dist (σ (10 * C)) (p (γLift s)) ≤ dist qLift (γLift s) := by
      rw [← hσLift_proj (10 * C) h10C_Icc]
      simpa using hp_lip.dist_le_mul qLift (γLift s)
    exact h_base.trans h_lip
  have hqLift_m : dist qLift (seg m) < 11 * C + L := by
    have hqLift_0 : dist qLift x₀Lift = 10 * C := by
      rw [← hσLift₀, hσLift_seg.dist_eq h10C_Icc ⟨le_rfl, by linarith⟩, sub_zero,
        abs_of_nonneg (by linarith)]
    linarith [dist_triangle qLift x₀Lift (seg m), dist_triangle x₀Lift (γLift s₀) (seg m),
      dist_comm (seg m) (γLift s₀)]
  obtain ⟨_, hqw⟩ := hseg.nonempty_metricProj qLift
  obtain ⟨w, hw_Icc, rfl⟩ := (mem_metricProj_iff.1 hqw).1
  have hmw : |w - m| < 22 * C + 2 * L := by
    have hm_Icc : m ∈ Set.Icc 0 Lseg := ⟨by linarith [hm_int.1], by linarith [hm_int.2]⟩
    have hle : dist qLift (seg w) ≤ dist qLift (seg m) :=
      dist_le_of_mem_metricProj hqw ⟨m, hm_Icc, rfl⟩
    rw [← hseg.dist_eq hw_Icc hm_Icc]
    linarith [dist_triangle (seg w) qLift (seg m), dist_comm (seg w) qLift]
  have hw_strict : t₁ + 3 * Dtilde < w ∧ w < t₂ - 3 * Dtilde :=
    ⟨by dsimp [m] at hmw; linarith [(abs_lt.1 hmw).1],
     by dsimp [m] at hmw; linarith [(abs_lt.1 hmw).2]⟩
  have hw_t : w ∈ Set.Icc t₁ t₂ :=
    ⟨by linarith [hw_strict.1], by linarith [hw_strict.2]⟩
  have hw_oo : w ∈ Set.Ioo Rtilde (Lseg - Rtilde) :=
    ⟨by linarith [hw_strict.1], by linarith [hw_strict.2]⟩
  have hqLift_w : dist qLift (seg w) < Dtilde :=
    hXtilde.dist_lt_of_mem_metricProj_segment hseg hLseg_gt hw_oo hqw
  obtain ⟨T₁, hT₁, z₁, hz₁, hdz₁⟩ := hnet (seg w) ⟨w, hw_t, rfl⟩
  obtain ⟨_, ⟨s₁, hs₁, rfl⟩, hds₁⟩ := hXtilde.exists_dist_lt_four_mul_of_dist_lt_three_mul
    hseg hLseg_gt ⟨by linarith [hw_strict.1], by linarith [hw_strict.2]⟩ hz₁ hdz₁
  have hqLift_s₁ : dist qLift (γLift s₁) < 5 * Dtilde := by
    linarith [dist_triangle qLift (seg w) (γLift s₁)]
  have h_contra := hqLift_far s₁ hs₁.1
  linarith

end InfiniteOrderLoops

/-! ### `[Nontrivial]` witnesses -/

section Witnesses

/-- `[Nontrivial]` witness: the real line `ℝ` has `1`-Urysohn width at most `400000` (with
`(1, 1 / 20)`-thinness) and at most two ends. -/
theorem real_structure_witness :
    PaperLib.Metric.HasUrysohnWidthLE 1 (400000 : ℝ) ℝ ∧
      PaperLib.Metric.HasBoundedUrysohnWidth 1 ℝ ∧
      Finite (TauCeti.EndComponents ℝ) ∧ Nat.card (TauCeti.EndComponents ℝ) ≤ 2 := by
  have hthin := isThinSpace_real (R := 1) (D := 1 / 20) (by norm_num) (by norm_num)
  have hl : IsMetricLine (id : ℝ → ℝ) := isMetricLine_iff.2 fun s t ↦ Real.dist_eq s t
  have hnhd : ∀ x : ℝ, Metric.infDist x (Set.range (id : ℝ → ℝ)) < 200 * 1 := fun x ↦ by
    rw [Set.range_id, Metric.infDist_zero_of_mem (Set.mem_univ x)]; norm_num
  obtain ⟨f, hf, hdiam⟩ :=
    PaperLib.Metric.exists_continuous_real_diam_le_of_isMetricLine_nhd hl hnhd
  have hw : PaperLib.Metric.HasUrysohnWidthLE 1 (400000 : ℝ) ℝ :=
    PaperLib.Metric.hasUrysohnWidthLE_one_of_continuous_real (by norm_num) hf
      fun x₁ x₂ hx ↦ (hdiam x₁ x₂ hx).trans (by norm_num)
  have hends := PaperLib.Metric.IsThinSpace.natCard_endComponents_le_two hthin
  exact ⟨hw, ⟨400000, hw⟩, hends.1, hends.2⟩

/-- `[Nontrivial]` witness: the closed half-line `Set.Ici (0 : ℝ)` has `1`-Urysohn width at most
`400000` and is connected at infinity with at most one end. -/
theorem Ici_zero_structure_witness :
    PaperLib.Metric.HasUrysohnWidthLE 1 (400000 : ℝ) (Set.Ici (0 : ℝ)) ∧
      TauCeti.ConnectedAtInfinity (Set.Ici (0 : ℝ)) ∧
      Finite (TauCeti.EndComponents (Set.Ici (0 : ℝ))) ∧
      Nat.card (TauCeti.EndComponents (Set.Ici (0 : ℝ))) ≤ 1 := by
  have : ProperSpace (Set.Ici (0 : ℝ)) := ProperSpace.of_isClosed isClosed_Ici
  have : TauCeti.IsGeodesicSpace (Set.Ici (0 : ℝ)) := by
    refine ⟨fun x y ↦ ?_⟩
    let γ : ℝ → Set.Ici (0 : ℝ) := fun t ↦ ⟨max 0 ((1 - t) * x.1 + t * y.1), le_max_left _ _⟩
    have hval : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 = (1 - t) * x.1 + t * y.1 := fun t ht ↦
      max_eq_right (add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) x.2) (mul_nonneg ht.1 y.2))
    refine ⟨γ, Subtype.ext (by simp [hval 0 ⟨le_rfl, zero_le_one⟩]),
      Subtype.ext (by simp [hval 1 ⟨zero_le_one, le_rfl⟩]), fun s hs t ht ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, hval s hs, hval t ht, Real.dist_eq, Real.dist_eq]
    have heq : (1 - s) * x.1 + s * y.1 - ((1 - t) * x.1 + t * y.1) = -(s - t) * (x.1 - y.1) := by
      ring
    rw [heq, abs_mul, abs_neg]
  let r : ℝ → Set.Ici (0 : ℝ) := fun t ↦ ⟨max t 0, le_max_right t 0⟩
  have hr : IsMetricRay r := isMetricRay_iff.2 fun s hs t ht ↦ by
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [r, max_eq_left hs, max_eq_left ht]
  have hnhd : ∀ x : Set.Ici (0 : ℝ), Metric.infDist x (r '' Set.Ici 0) < 200 * 1 := fun x ↦ by
    have hx_mem : x ∈ r '' Set.Ici 0 := ⟨x.1, x.2, Subtype.ext (max_eq_left x.2)⟩
    rw [Metric.infDist_zero_of_mem hx_mem]; norm_num
  obtain ⟨f, hf, hdiam⟩ :=
    PaperLib.Metric.exists_continuous_real_diam_le_of_isMetricRay_nhd hr hnhd
  have hends := PaperLib.Metric.natCard_endComponents_le_one_of_isMetricRay_nhd hr hnhd
  exact ⟨PaperLib.Metric.hasUrysohnWidthLE_one_of_continuous_real (by norm_num) hf
      fun x₁ x₂ hx ↦ (hdiam x₁ x₂ hx).trans (by norm_num),
    PaperLib.Metric.connectedAtInfinity_of_isMetricRay_nhd hr hnhd, hends.1, hends.2⟩

end Witnesses

end Metric
