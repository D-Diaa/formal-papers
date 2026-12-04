module

public import PaperLib.Analysis.PDE.OverdeterminedBallDefect

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Boundary Collar Geometry, Parallel-Domain Balls, and Collar Preconnectedness

This module establishes the boundary and collar geometry needed for quantitative moving-planes
stability in both the parallel-surface problem (`Ω = G + B(0, R)`) and Serrin's classical Neumann
problem (`HasCkHolderBoundary 2 α r₀ M_bdry Ω`):

1. **Parallel-domain interior balls and collar core connectedness**: proves
   `closure G + ball 0 R = G + ball 0 R`, uniform interior tangent balls of radius `R`, exact
   identification `z - R • ν z ∈ frontier G` at outward-normal boundary points of `G + ball 0 R`,
   and existence of a single preconnected open collar core `C_*` inside `{δ < infDist · ∂Ω}`
   covering `G ∪ {2 δ < infDist · ∂Ω}`.
2. **`C²` graph-chart quadratic trapping, tangent balls, and collar retraction**: derives from
   `HasCkHolderBoundary 2 α r₀ M_bdry D` uniform quadratic boundary trapping, uniform interior and
   exterior tangent balls, canonical outward unit normal uniqueness, unique continuous nearest-point
   boundary projection on the open collar, and preconnectedness of `{x ∈ D | δ < infDist x ∂D}`.

## Main declarations

* `TauCeti.PDE.closure_add_ball_eq`
* `TauCeti.PDE.inner_orth_of_ball_subset_of_hasOutwardNormal`
* `TauCeti.PDE.parallel_frontier_shift_mem_frontier`
* `TauCeti.PDE.ball_subset_of_le_infDist_frontier`
* `TauCeti.PDE.le_infDist_frontier_of_ball_subset`
* `TauCeti.PDE.exists_preconnected_collar_core_add_ball`
* `TauCeti.PDE.ckHolderBoundary_quadratic_trap_and_balls`
* `TauCeti.PDE.isPreconnected_collar_of_hasCkHolderBoundary`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

section ParallelDomainGeometry

/-- Adding an open ball `ball 0 R` (`R > 0`) absorbs topological closure: for every `G ⊆ ℝᵈ`,
`closure G + ball 0 R = G + ball 0 R`, and every `g ∈ closure G` satisfies
`ball g R ⊆ G + ball 0 R`. -/
theorem closure_add_ball_eq {d : ℕ} (G : Set (EuclideanSpace ℝ (Fin d))) (R : ℝ) :
    closure G + ball (0 : EuclideanSpace ℝ (Fin d)) R =
      G + ball (0 : EuclideanSpace ℝ (Fin d)) R ∧
    ∀ g ∈ closure G, ball g R ⊆ G + ball (0 : EuclideanSpace ℝ (Fin d)) R := by
  have hsub : ∀ g ∈ closure G, ball g R ⊆ G + ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro g hg x hx
    rw [mem_ball, dist_eq_norm] at hx
    set ε : ℝ := (R - ‖x - g‖) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hx)
    obtain ⟨g', hg'G, hg'dist⟩ := Metric.mem_closure_iff.mp hg ε hε
    rw [dist_eq_norm] at hg'dist
    refine Set.mem_add.mpr ⟨g', hg'G, x - g', ?_, add_sub_cancel g' x⟩
    rw [mem_ball_zero_iff]
    calc ‖x - g'‖ = ‖(x - g) + (g - g')‖ := by abel_nf
      _ ≤ ‖x - g‖ + ‖g - g'‖ := norm_add_le _ _
      _ < ‖x - g‖ + ε := by linarith
      _ < R := by
          dsimp only [ε]
          linarith
  refine ⟨Subset.antisymm ?_ (add_subset_add subset_closure Subset.rfl), hsub⟩
  rintro x ⟨g, hg, b, hb, rfl⟩
  apply hsub g hg
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
  exact mem_ball_zero_iff.mp hb

/-- If an open ball `ball c R` (`R > 0`) is contained in `Ω` and touches `z ∈ frontier Ω`
(`‖z - c‖ = R`) where `Ω` admits an outward unit normal `ν`, then `z - c = R • ν`. -/
theorem inner_orth_of_ball_subset_of_hasOutwardNormal {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {c z ν : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hR : 0 < R) (hball : ball c R ⊆ Ω) (hz_norm : ‖z - c‖ = R)
    (hout : HasOutwardUnitNormalAt Ω ν z) :
    z - c = R • ν := by
  obtain ⟨hin, ε_out, hε_out, hray_out⟩ := hasOutwardUnitNormalAt_iff.mp hout
  obtain ⟨_, hν_unit_neg, -, htan⟩ := hasInwardUnitNormalAt_iff.mp hin
  have hν_unit : ‖ν‖ = 1 := by rwa [norm_neg] at hν_unit_neg
  have horth : ∀ τ : EuclideanSpace ℝ (Fin d), ⟪τ, ν⟫_ℝ = 0 → ⟪τ, z - c⟫_ℝ = 0 := by
    intro τ hτ
    have hτ_neg : ⟪τ, -ν⟫_ℝ = 0 := by rw [inner_neg_right, hτ, neg_zero]
    obtain ⟨γ, hγ0, hγd, hγev⟩ := htan τ hτ_neg
    have hhd : HasDerivAt (fun t : ℝ ↦ ‖γ t - c‖ ^ 2) (2 * ⟪z - c, τ⟫_ℝ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ γ t - c) τ 0 := hγd.sub_const c
      have h2 := h1.inner ℝ h1
      simpa [real_inner_self_eq_norm_sq, hγ0, real_inner_comm τ (z - c), two_mul] using h2
    have hmin_ev : ∀ᶠ t in 𝓝 (0 : ℝ), R ^ 2 ≤ ‖γ t - c‖ ^ 2 := by
      filter_upwards [hγev] with t ht
      have hnot : γ t ∉ ball c R := fun hm ↦ ht.2 (interior_maximal hball isOpen_ball hm)
      rw [mem_ball, dist_eq_norm, not_lt] at hnot
      exact pow_le_pow_left₀ hR.le hnot 2
    have hloc : IsLocalMin (fun t : ℝ ↦ ‖γ t - c‖ ^ 2) 0 := by
      rw [IsLocalMin]
      filter_upwards [hmin_ev] with t ht
      rwa [hγ0, hz_norm]
    have hzero : 2 * ⟪z - c, τ⟫_ℝ = 0 := hloc.hasDerivAt_eq_zero hhd
    rw [real_inner_comm]
    linarith
  let w : EuclideanSpace ℝ (Fin d) := (z - c) - ⟪z - c, ν⟫_ℝ • ν
  have hw_orth : ⟪w, ν⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_unit, one_pow, mul_one,
      sub_self]
  have hw_sq : ‖w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [w]
    rw [inner_sub_right, horth w hw_orth, real_inner_smul_right, hw_orth, mul_zero, sub_zero]
  have hw_zero : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)
  have hcol : z - c = ⟪z - c, ν⟫_ℝ • ν := sub_eq_zero.mp hw_zero
  have habs : |⟪z - c, ν⟫_ℝ| = R := by
    have hn : ‖z - c‖ = |⟪z - c, ν⟫_ℝ| := by
      conv_lhs => rw [hcol]
      rw [norm_smul, Real.norm_eq_abs, hν_unit, mul_one]
    exact hn.symm.trans hz_norm
  rcases le_or_gt 0 ⟪z - c, ν⟫_ℝ with hnn | hlt
  · have hval : ⟪z - c, ν⟫_ℝ = R := by rwa [abs_of_nonneg hnn] at habs
    rw [hcol, hval]
  · exfalso
    have hval : ⟪z - c, ν⟫_ℝ = -R := by
      have h1 := habs
      rw [abs_of_neg hlt] at h1
      linarith
    set r : ℝ := min (ε_out / 2) R
    have hr_pos : 0 < r := lt_min (half_pos hε_out) hR
    have hr_lt_ε : r < ε_out := (min_le_left _ _).trans_lt (half_lt_self hε_out)
    have hr_le_R : r ≤ R := min_le_right _ _
    have hmem_ball : z + r • ν ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]
      have hdiff : z + r • ν - c = (r - R) • ν := by
        calc z + r • ν - c = (z - c) + r • ν := by abel
          _ = (-R) • ν + r • ν := by rw [hcol, hval]
          _ = (r - R) • ν := by
              rw [← add_smul]
              congr 1
              ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, hν_unit, mul_one]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    exact hray_out r ⟨hr_pos, hr_lt_ε⟩ (subset_closure (hball hmem_ball))

/-- At any boundary point `z ∈ frontier (G + ball 0 R)` (`G` open and bounded, `R > 0`) admitting an
outward unit normal `ν`, the inward parallel point `g_z = z - R • ν` belongs to `frontier G`,
`ball g_z R ⊆ G + ball 0 R`, and `Disjoint (ball z R) G`. -/
theorem parallel_frontier_shift_mem_frontier {d : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG_open : IsOpen G) (hG_bdd : Bornology.IsBounded G)
    {R : ℝ} (hR : 0 < R) {z ν : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ frontier (G + ball (0 : EuclideanSpace ℝ (Fin d)) R))
    (hout : HasOutwardUnitNormalAt (G + ball (0 : EuclideanSpace ℝ (Fin d)) R) ν z) :
    z - R • ν ∈ frontier G ∧
      ball (z - R • ν) R ⊆ G + ball (0 : EuclideanSpace ℝ (Fin d)) R ∧
      Disjoint (ball z R) G := by
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := G + ball 0 R
  have hΩ_open : IsOpen Ω := hG_open.add_right
  have hz_not_Ω : z ∉ Ω := by
    have h := hz.2
    rwa [hΩ_open.interior_eq] at h
  have hdisj : Disjoint (ball z R) G := by
    refine Set.disjoint_left.mpr fun g hgb hgG ↦ hz_not_Ω ?_
    refine Set.mem_add.mpr ⟨g, hgG, z - g, ?_, add_sub_cancel g z⟩
    rw [mem_ball_zero_iff]
    rw [mem_ball, dist_comm, dist_eq_norm] at hgb
    exact hgb
  have hseq : ∀ k : ℕ, ∃ g ∈ G, ∃ b ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R,
      dist (g + b) z < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨w, hwΩ, hwdist⟩ := Metric.mem_closure_iff.mp hz.1 (1 / ((k : ℝ) + 1)) (by positivity)
    rcases Set.mem_add.mp hwΩ with ⟨g, hgG, b, hb, rfl⟩
    rw [dist_comm] at hwdist
    exact ⟨g, hgG, b, hb, hwdist⟩
  choose gs hgs bs hbs hdist using hseq
  obtain ⟨g₀, hg₀_cl, φ, hφ_mono, hφ_lim⟩ :=
    hG_bdd.isCompact_closure.tendsto_subseq fun k ↦ subset_closure (hgs k)
  have hinv_zero : Tendsto (fun k : ℕ ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hgb_lim : Tendsto (fun k ↦ gs (φ k) + bs (φ k)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hdist (φ k)).le) hinv_zero
  have hφ_lim' : Tendsto (fun k ↦ gs (φ k)) atTop (𝓝 g₀) := hφ_lim
  have hb_lim : Tendsto (fun k ↦ bs (φ k)) atTop (𝓝 (z - g₀)) := by
    simpa using hgb_lim.sub hφ_lim'
  have hzg₀_le : ‖z - g₀‖ ≤ R := by
    refine le_of_tendsto hb_lim.norm (Eventually.of_forall fun k ↦ ?_)
    exact (mem_ball_zero_iff.mp (hbs (φ k))).le
  have hg₀_ball : ball g₀ R ⊆ Ω := (closure_add_ball_eq G R).2 g₀ hg₀_cl
  have hzg₀_ge : R ≤ ‖z - g₀‖ := by
    by_contra hlt
    push Not at hlt
    exact hz_not_Ω (hg₀_ball (mem_ball_iff_norm.mpr hlt))
  have hzg₀_eq : ‖z - g₀‖ = R := le_antisymm hzg₀_le hzg₀_ge
  have hg₀_not_G : g₀ ∉ G := by
    intro hg₀G
    obtain ⟨δ, hδ, hδG⟩ := Metric.isOpen_iff.mp hG_open g₀ hg₀G
    set t : ℝ := min (δ / 2) R
    have ht_pos : 0 < t := lt_min (half_pos hδ) hR
    have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have ht_le_R : t ≤ R := min_le_right _ _
    let g₁ : EuclideanSpace ℝ (Fin d) := g₀ + (t / R) • (z - g₀)
    have hg₁G : g₁ ∈ G := by
      apply hδG
      rw [mem_ball, dist_eq_norm]
      have hd : g₁ - g₀ = (t / R) • (z - g₀) := add_sub_cancel_left _ _
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht_pos hR), hzg₀_eq,
        div_mul_cancel₀ _ hR.ne']
      exact ht_lt_δ
    have hz_in : z ∈ ball g₁ R := by
      rw [mem_ball, dist_eq_norm]
      have hd : z - g₁ = (1 - t / R) • (z - g₀) := by
        dsimp only [g₁]
        rw [sub_smul, one_smul]
        abel
      have h1_nn : 0 ≤ 1 - t / R := sub_nonneg.mpr ((div_le_one hR).mpr ht_le_R)
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg h1_nn, hzg₀_eq, sub_mul, one_mul,
        div_mul_cancel₀ _ hR.ne']
      linarith
    exact Set.disjoint_left.mp hdisj (by rwa [mem_ball, dist_comm] at hz_in) hg₁G
  have hg₀_fr : g₀ ∈ frontier G := by
    rw [frontier, hG_open.interior_eq]
    exact ⟨hg₀_cl, hg₀_not_G⟩
  have hvec : z - g₀ = R • ν :=
    inner_orth_of_ball_subset_of_hasOutwardNormal hR hg₀_ball hzg₀_eq hout
  have hg₀_eq : g₀ = z - R • ν := by
    calc g₀ = z - (z - g₀) := by abel
      _ = z - R • ν := by rw [hvec]
  rw [← hg₀_eq]
  exact ⟨hg₀_fr, hg₀_ball, hdisj⟩

private lemma ball_subset_of_lt_infDist_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {r : ℝ}
    (hr : r < infDist x (frontier Ω)) :
    ball x r ⊆ Ω := by
  intro y hy
  by_contra hy_not
  have hy_one : x + (1 : ℝ) • (y - x) ∉ Ω := by
    simpa only [one_smul, add_sub_cancel] using hy_not
  have hex_hit : ∃ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ frontier Ω := by
    set S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | x + t • (y - x) ∉ Ω}
    have hS_ne : S.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, hy_one⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    have hcont : Continuous (fun t : ℝ ↦ x + t • (y - x)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage hcont)
    set t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ ht₀_mem.2 ?_
      rw [← h0, zero_smul, add_zero]
      exact hx
    refine ⟨t₀, ht₀_mem.1, ?_⟩
    rw [frontier, hΩ_open.interior_eq]
    refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ht₀_mem.2⟩
    rcases eq_or_ne y x with rfl | hyx
    · exfalso
      exact hy_not hx
    · have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      set s : ℝ := max (t₀ - ε / (2 * ‖y - x‖)) (t₀ / 2)
      have hs_lt : s < t₀ := max_lt (by linarith [div_pos hε (by positivity : 0 < 2 * ‖y - x‖)])
        (half_lt_self ht₀_pos)
      have hs_ge0 : 0 ≤ s := le_trans (half_pos ht₀_pos).le (le_max_right _ _)
      have hs_le1 : s ≤ 1 := hs_lt.le.trans ht₀_mem.1.2
      have hs_in : x + s • (y - x) ∈ Ω := by
        by_contra hs_not
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs_ge0, hs_le1⟩, hs_not⟩) hs_lt
      refine ⟨x + s • (y - x), hs_in, ?_⟩
      rw [dist_eq_norm]
      have hd : (x + t₀ • (y - x)) - (x + s • (y - x)) = (t₀ - s) • (y - x) := by
        rw [sub_smul]
        abel
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hs_lt)]
      have hts : t₀ - s ≤ ε / (2 * ‖y - x‖) := by
        have h1 : t₀ - ε / (2 * ‖y - x‖) ≤ s := le_max_left _ _
        linarith
      calc (t₀ - s) * ‖y - x‖ ≤ (ε / (2 * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right hts hnorm_pos.le
        _ = ε / 2 := by field_simp [hnorm_pos.ne']
        _ < ε := half_lt_self hε
  obtain ⟨t, ht, hfr⟩ := hex_hit
  have hle_inf : infDist x (frontier Ω) ≤ dist x (x + t • (y - x)) := infDist_le_dist_of_mem hfr
  have hdist_le : dist x (x + t • (y - x)) ≤ dist y x := by
    rw [dist_eq_norm, dist_eq_norm]
    have hd : x - (x + t • (y - x)) = -(t • (y - x)) := by abel
    rw [hd, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hy_lt : dist y x < r := mem_ball.mp hy
  linarith

/-- For any open set `Ω ⊆ ℝᵈ`, `x ∈ Ω`, and `r ≤ infDist x (frontier Ω)`, `ball x r ⊆ Ω`. -/
theorem ball_subset_of_le_infDist_frontier {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) {r : ℝ}
    (hr : r ≤ infDist x (frontier Ω)) :
    ball x r ⊆ Ω := by
  intro y hy
  have hy_lt : dist y x < r := mem_ball.mp hy
  set r' : ℝ := (dist y x + r) / 2
  have hr'_lt : r' < infDist x (frontier Ω) := by
    dsimp only [r']
    linarith
  have hy_r' : y ∈ ball x r' := by
    rw [mem_ball]
    dsimp only [r']
    linarith
  exact ball_subset_of_lt_infDist_frontier hΩ_open hx hr'_lt hy_r'

/-- If `Ω ⊆ ℝᵈ` (`d ≥ 1`) is open and bounded and `ball x r ⊆ Ω` (`r > 0`), then
`r ≤ infDist x (frontier Ω)`. -/
theorem le_infDist_frontier_of_ball_subset {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr_pos : 0 < r) (hball : ball x r ⊆ Ω) :
    r ≤ infDist x (frontier Ω) := by
  have hx : x ∈ Ω := hball (mem_ball_self hr_pos)
  have hfr_ne : (frontier Ω).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcl : IsClosed Ω := by
      rw [← frontier_subset_iff_isClosed, hempty]
      exact empty_subset Ω
    have huniv : Ω = univ := IsClopen.eq_univ ⟨hcl, hΩ_open⟩ ⟨x, hx⟩
    rw [huniv] at hΩ_bdd
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hΩ_bdd
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have hle := hM ((|M| + 1) • e₀) (mem_univ _)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one] at hle
    linarith [le_abs_self M]
  exact (le_infDist hfr_ne).mpr fun z hz ↦ by
    by_contra hlt
    push Not at hlt
    rw [dist_comm] at hlt
    exact hz.2 (by
      rw [hΩ_open.interior_eq]
      exact hball (mem_ball.mpr hlt))

/-- For a nonempty bounded preconnected open domain `G ⊆ ℝᵈ` (`d ≥ 1`), `Ω = G + ball 0 R`, and
`0 < 2 * δ < R`, there exists an open preconnected set `C_* ⊆ {x ∈ Ω | δ < infDist x (frontier Ω)}`
containing both `G` and `{x ∈ Ω | 2 * δ < infDist x (frontier Ω)}`. -/
theorem exists_preconnected_collar_core_add_ball {d : ℕ} [NeZero d]
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG_open : IsOpen G) (hG_conn : IsPreconnected G)
    (hG_ne : G.Nonempty) (hG_bdd : Bornology.IsBounded G) {R δ : ℝ}
    (hδ_pos : 0 < δ) (h2δ_lt : 2 * δ < R) :
    let Ω : Set (EuclideanSpace ℝ (Fin d)) := G + ball 0 R
    ∃ C_core : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen C_core ∧ IsPreconnected C_core ∧
      C_core ⊆ {x ∈ Ω | δ < infDist x (frontier Ω)} ∧
      G ⊆ C_core ∧
      {x ∈ Ω | 2 * δ < infDist x (frontier Ω)} ⊆ C_core := by
  intro Ω
  have hR_pos : 0 < R := by linarith
  have hΩ_open : IsOpen Ω := hG_open.add_right
  have hΩ_bdd : Bornology.IsBounded Ω := hG_bdd.add isBounded_ball
  let Ω_δ : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ Ω | δ < infDist x (frontier Ω)}
  have hΩδ_open : IsOpen Ω_δ :=
    hΩ_open.inter (isOpen_lt continuous_const (continuous_infDist_pt (frontier Ω)))
  have hG_sub_Ωδ : G ⊆ Ω_δ := fun g hg ↦ by
    have hg_ball : ball g R ⊆ Ω := (closure_add_ball_eq G R).2 g (subset_closure hg)
    refine ⟨hg_ball (mem_ball_self hR_pos), ?_⟩
    have hle := le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd hR_pos hg_ball
    linarith
  obtain ⟨g₀, hg₀⟩ := hG_ne
  let C_core : Set (EuclideanSpace ℝ (Fin d)) := connectedComponentIn Ω_δ g₀
  have hC_open : IsOpen C_core := hΩδ_open.connectedComponentIn
  have hC_conn : IsPreconnected C_core := isPreconnected_connectedComponentIn
  have hC_sub : C_core ⊆ Ω_δ := connectedComponentIn_subset Ω_δ g₀
  have hG_sub_C : G ⊆ C_core :=
    hG_conn.subset_connectedComponentIn hg₀ hG_sub_Ωδ
  refine ⟨C_core, hC_open, hC_conn, hC_sub, hG_sub_C, ?_⟩
  rintro x ⟨hxΩ, hx_dist⟩
  rcases Set.mem_add.mp hxΩ with ⟨g, hgG, b, hb, rfl⟩
  rw [mem_ball_zero_iff] at hb
  set d_x : ℝ := infDist (g + b) (frontier Ω)
  have hdx_gt : 2 * δ < d_x := hx_dist
  have hball_x : ball (g + b) d_x ⊆ Ω :=
    ball_subset_of_le_infDist_frontier hΩ_open hxΩ le_rfl
  have hball_g : ball g R ⊆ Ω := (closure_add_ball_eq G R).2 g (subset_closure hgG)
  let seg : Set (EuclideanSpace ℝ (Fin d)) := (fun t : ℝ ↦ g + (1 - t) • b) '' Icc (0 : ℝ) 1
  have hseg_conn : IsPreconnected seg :=
    isPreconnected_Icc.image _ (continuous_const.add
      ((continuous_const.sub continuous_id).smul continuous_const)).continuousOn
  have hseg_sub : seg ⊆ Ω_δ := by
    rintro y ⟨t, ⟨ht0, ht1⟩, rfl⟩
    by_cases htb : t * ‖b‖ ≤ δ
    · set r₁ : ℝ := δ + (d_x - 2 * δ) / 4
      have hr₁_gt : δ < r₁ := by
        dsimp only [r₁]
        linarith
      have hr₁_pos : 0 < r₁ := hδ_pos.trans hr₁_gt
      have hsub₁ : ball (g + (1 - t) • b) r₁ ⊆ Ω := fun w hw ↦ by
        apply hball_x
        rw [mem_ball, dist_eq_norm] at hw ⊢
        have hdiff : w - (g + b) = (w - (g + (1 - t) • b)) - t • b := by
          rw [sub_smul, one_smul]
          abel
        rw [hdiff]
        calc ‖(w - (g + (1 - t) • b)) - t • b‖
            ≤ ‖w - (g + (1 - t) • b)‖ + ‖t • b‖ := norm_sub_le _ _
          _ = ‖w - (g + (1 - t) • b)‖ + t * ‖b‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
          _ < r₁ + δ := by linarith
          _ < d_x := by
              dsimp only [r₁]
              linarith
      exact ⟨hsub₁ (mem_ball_self hr₁_pos),
        hr₁_gt.trans_le (le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd hr₁_pos hsub₁)⟩
    · push Not at htb
      have h1mt : (1 - t) * ‖b‖ < R - δ := by
        have hsum : (1 - t) * ‖b‖ + t * ‖b‖ = ‖b‖ := by ring
        linarith
      set r₂ : ℝ := δ + (R - δ - (1 - t) * ‖b‖) / 2
      have hr₂_gt : δ < r₂ := by
        dsimp only [r₂]
        linarith
      have hr₂_pos : 0 < r₂ := hδ_pos.trans hr₂_gt
      have hsub₂ : ball (g + (1 - t) • b) r₂ ⊆ Ω := fun w hw ↦ by
        apply hball_g
        rw [mem_ball, dist_eq_norm] at hw ⊢
        have hdiff : w - g = (w - (g + (1 - t) • b)) + (1 - t) • b := by abel
        rw [hdiff]
        calc ‖(w - (g + (1 - t) • b)) + (1 - t) • b‖
            ≤ ‖w - (g + (1 - t) • b)‖ + ‖(1 - t) • b‖ := norm_add_le _ _
          _ = ‖w - (g + (1 - t) • b)‖ + (1 - t) * ‖b‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht1)]
          _ < r₂ + (1 - t) * ‖b‖ := by linarith
          _ < R := by
              dsimp only [r₂]
              linarith
      exact ⟨hsub₂ (mem_ball_self hr₂_pos),
        hr₂_gt.trans_le (le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd hr₂_pos hsub₂)⟩
  have hg_seg : g ∈ seg := ⟨1, right_mem_Icc.mpr zero_le_one, by simp⟩
  have hx_seg : g + b ∈ seg := ⟨0, left_mem_Icc.mpr zero_le_one, by simp⟩
  have hcomp_eq : C_core = connectedComponentIn Ω_δ g :=
    connectedComponentIn_eq (hG_sub_C hgG)
  rw [hcomp_eq]
  exact hseg_conn.subset_connectedComponentIn hg_seg hseg_sub hx_seg

end ParallelDomainGeometry

section C2ChartCollarGeometry

private def vertCLM {d : ℕ} (hd : 0 < d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

private lemma vertCLM_apply {d : ℕ} (hd : 0 < d) (y : EuclideanSpace ℝ (Fin d)) :
    vertCLM hd y = verticalCoord y := by
  rw [verticalCoord_apply_of_pos hd]
  rfl

private lemma norm_vertCLM_le {d : ℕ} (hd : 0 < d) : ‖vertCLM hd‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul, Real.norm_eq_abs]
    exact PiLp.norm_apply_le y ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩

private def tangCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) :=
  LinearMap.mkContinuous
    { toFun := tangentialCoord
      map_add' := tangentialCoord_add
      map_smul' := fun c x ↦ by
        ext i
        simp }
    1
    (fun x ↦ by
      rw [one_mul]
      exact norm_tangentialCoord_le x)

private lemma tangCLM_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    tangCLM d y = tangentialCoord y := rfl

private lemma norm_tangCLM_le (d : ℕ) : ‖tangCLM d‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Uniform `C²` quadratic trapping, interior/exterior tangent balls, and outward normal
characterization** for any domain `D ⊆ ℝᵈ` satisfying `HasCkHolderBoundary 2 α r₀ M_bdry D`. -/
theorem ckHolderBoundary_quadratic_trap_and_balls {d : ℕ}
    {α r₀ M_bdry : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : HasCkHolderBoundary 2 α r₀ M_bdry D) :
    let r_ball : ℝ := min (r₀ / 3) (1 / (2 * (M_bdry + 1)))
    0 < r_ball ∧
    ∀ z ∈ frontier D, ∃ ν_in : EuclideanSpace ℝ (Fin d),
      ‖ν_in‖ = 1 ∧
      HasOutwardUnitNormalAt D (-ν_in) z ∧
      (∀ ν_out, HasOutwardUnitNormalAt D ν_out z → ν_out = -ν_in) ∧
      (∀ x ∈ ball z r₀, x ∈ closure D → -(M_bdry * ‖x - z‖ ^ 2) ≤ ⟪x - z, ν_in⟫_ℝ) ∧
      (∀ x ∈ ball z r₀, M_bdry * ‖x - z‖ ^ 2 < ⟪x - z, ν_in⟫_ℝ → x ∈ D) ∧
      (∀ x ∈ ball z r₀, ⟪x - z, ν_in⟫_ℝ < -(M_bdry * ‖x - z‖ ^ 2) → x ∉ closure D) ∧
      (∀ r ∈ Ioc (0 : ℝ) r_ball,
        ball (z + r • ν_in) r ⊆ D ∧ Disjoint (ball (z - r • ν_in) r) (closure D)) := by
  rcases hasCkHolderBoundary_iff.mp hD with
    ⟨hd_pos, _, _, _, hr₀, hM, hD_open, hcharts⟩
  intro r_ball
  have hr_ball_pos : 0 < r_ball := lt_min (by positivity) (by positivity)
  refine ⟨hr_ball_pos, fun z hz ↦ ?_⟩
  obtain ⟨C, hcent, h0, hcd, hbd, -, hmatch⟩ := hcharts z hz
  let Φ_loc : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ vertCLM hd_pos y - C.profile (tangCLM d y)
  have hprof_diff : Differentiable ℝ C.profile := hcd.differentiable two_ne_zero
  have hprof_d1_diff : Differentiable ℝ (fderiv ℝ C.profile) :=
    (hcd.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hprof_d2_le : ∀ y', ‖fderiv ℝ (fderiv ℝ C.profile) y'‖ ≤ M_bdry := fun y' ↦ by
    rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two C.profile y',
      LinearIsometryEquiv.norm_map]
    exact hbd 2 le_rfl y'
  have hprof_lip : ∀ a b : EuclideanSpace ℝ (Fin (d - 1)),
      |C.profile a - C.profile b| ≤ M_bdry * ‖a - b‖ := fun a b ↦ by
    have hd1 : ∀ y', ‖fderiv ℝ C.profile y'‖ ≤ M_bdry := fun y' ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact hbd 1 one_le_two y'
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ ↦ hprof_diff x)
        (fun x _ ↦ hd1 x) (mem_univ b) (mem_univ a)
  have hΦ_fderiv : ∀ y : EuclideanSpace ℝ (Fin d),
      HasFDerivAt Φ_loc
        (vertCLM hd_pos - (fderiv ℝ C.profile (tangCLM d y)).comp (tangCLM d)) y := fun y ↦
    (vertCLM hd_pos).hasFDerivAt.sub ((hprof_diff (tangCLM d y)).hasFDerivAt.comp y
      (tangCLM d).hasFDerivAt)
  let L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    vertCLM hd_pos - (fderiv ℝ C.profile 0).comp (tangCLM d)
  let e_last : EuclideanSpace ℝ (Fin d) := @euclideanSplitJoin d 0 1
  have he_last_norm : ‖e_last‖ = 1 := by
    have hsq : ‖e_last‖ ^ 2 = 1 := by
      dsimp only [e_last]
      rw [norm_sq_euclideanSplitJoin hd_pos, norm_zero, zero_pow two_ne_zero, zero_add, one_pow]
    nlinarith [norm_nonneg e_last]
  have hL₀_elast : L₀ e_last = 1 := by
    dsimp only [L₀, e_last]
    rw [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
      vertCLM_apply hd_pos, verticalCoord_euclideanSplitJoin hd_pos,
      tangCLM_apply, tangentialCoord_euclideanSplitJoin, map_zero, sub_zero]
  let w₀ : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm L₀
  have hw₀_toDual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) w₀ = L₀ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).apply_symm_apply L₀
  set s₀ : ℝ := ‖w₀‖
  have hs₀_eq : s₀ = ‖L₀‖ := (InnerProductSpace.toDual ℝ _).symm.norm_map L₀
  have hs₀_ge1 : 1 ≤ s₀ := by
    rw [hs₀_eq]
    have h1 := L₀.le_opNorm e_last
    rw [hL₀_elast, Real.norm_eq_abs, abs_one, he_last_norm, mul_one] at h1
    exact h1
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans_le hs₀_ge1
  let ν_in : EuclideanSpace ℝ (Fin d) := C.rotation.symm (s₀⁻¹ • w₀)
  have hν_unit : ‖ν_in‖ = 1 := by
    dsimp only [ν_in]
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hs₀_pos), inv_mul_cancel₀ hs₀_pos.ne']
  have hL₀_inner : ∀ x : EuclideanSpace ℝ (Fin d),
      L₀ (C.toCoord x) = s₀ * ⟪x - z, ν_in⟫_ℝ := fun x ↦ by
    have h1 : L₀ (C.toCoord x) = ⟪w₀, C.toCoord x⟫_ℝ := by
      rw [← hw₀_toDual, InnerProductSpace.toDual_apply_apply]
    rw [h1, BoundaryGraphChart.toCoord_apply, hcent]
    have hw₀_eq : w₀ = s₀ • C.rotation ν_in := by
      dsimp only [ν_in]
      rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs₀_pos.ne', one_smul]
    rw [hw₀_eq, real_inner_smul_left, LinearIsometryEquiv.inner_map_map, real_inner_comm]
  have htaylor : ∀ y : EuclideanSpace ℝ (Fin d),
      |Φ_loc y - L₀ y| ≤ M_bdry * ‖y‖ ^ 2 := fun y ↦ by
    let rem : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ Φ_loc w - L₀ w
    have hrem0 : rem 0 = 0 := by
      dsimp only [rem, Φ_loc]
      rw [map_zero, map_zero, h0, sub_zero, map_zero, sub_zero]
    have hrem_fd : ∀ w ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin d)) y,
        HasFDerivWithinAt rem
          ((fderiv ℝ C.profile 0 - fderiv ℝ C.profile (tangCLM d w)).comp (tangCLM d))
          (segment ℝ 0 y) w := fun w _ ↦ by
      have hd := ((hΦ_fderiv w).sub L₀.hasFDerivAt).hasFDerivWithinAt (s := segment ℝ 0 y)
      refine hd.congr_fderiv ?_
      ext v
      dsimp only [L₀]
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply]
      ring
    have hrem_bd : ∀ w ∈ segment ℝ (0 : EuclideanSpace ℝ (Fin d)) y,
        ‖(fderiv ℝ C.profile 0 - fderiv ℝ C.profile (tangCLM d w)).comp (tangCLM d)‖ ≤
          M_bdry * ‖y‖ := fun w hw ↦ by
      have hwn : ‖w‖ ≤ ‖y‖ := by
        rcases hw with ⟨a, b, ha, hb, hab, rfl⟩
        simp only [smul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg y) (by linarith)
      have hmvt_p := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun u _ ↦ hprof_d1_diff u) (fun u _ ↦ hprof_d2_le u)
        (mem_univ 0) (mem_univ (tangCLM d w))
      rw [sub_zero, norm_sub_rev] at hmvt_p
      calc ‖(fderiv ℝ C.profile 0 - fderiv ℝ C.profile (tangCLM d w)).comp (tangCLM d)‖
          ≤ ‖fderiv ℝ C.profile 0 - fderiv ℝ C.profile (tangCLM d w)‖ * ‖tangCLM d‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M_bdry * ‖tangCLM d w‖) * 1 :=
            mul_le_mul hmvt_p (norm_tangCLM_le d) (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg _))
        _ = M_bdry * ‖tangentialCoord w‖ := by rw [mul_one, tangCLM_apply]
        _ ≤ M_bdry * ‖w‖ := mul_le_mul_of_nonneg_left (norm_tangentialCoord_le w) hM.le
        _ ≤ M_bdry * ‖y‖ := mul_le_mul_of_nonneg_left hwn hM.le
    have hmvt := (convex_segment (0 : EuclideanSpace ℝ (Fin d)) y)
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le hrem_fd hrem_bd
        (left_mem_segment ℝ 0 y) (right_mem_segment ℝ 0 y)
    rw [hrem0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    exact hmvt.trans_eq (by ring)
  have hmem_D_ball : ∀ x ∈ ball z r₀, x ∈ D ↔ 0 < Φ_loc (C.toCoord x) := fun x hx ↦ by
    have hxb : x ∈ ball C.center r₀ := by rwa [hcent]
    have hcyl := C.toCoord_mem_boundaryCylinder_of_mem_ball hr₀ hM.le hxb
    have hm : C.toCoord x ∈ C.toCoord '' D ∩ boundaryCylinder d r₀ M_bdry ↔
        C.toCoord x ∈ {v | v ∈ boundaryCylinder d r₀ M_bdry ∧
          C.profile (tangentialCoord v) < verticalCoord v} := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
    rw [mem_inter_iff, C.mem_image_toCoord, C.fromCoord_toCoord, mem_ofPred_eq] at hm
    dsimp only [Φ_loc]
    rw [vertCLM_apply hd_pos, tangCLM_apply, sub_pos]
    exact ⟨fun hxD ↦ (hm.mp ⟨hxD, hcyl⟩).2, fun hpos ↦ (hm.mpr ⟨hcyl, hpos⟩).1⟩
  have hmem_cl_ball : ∀ x ∈ ball z r₀, x ∈ closure D → 0 ≤ Φ_loc (C.toCoord x) := fun x hx hcl ↦ by
    by_contra hlt
    push Not at hlt
    have htoCoord : (C.toCoord : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        fun w ↦ C.rotation (w - C.center) := funext C.toCoord_apply
    have hΦ_cont : Continuous (fun w ↦ Φ_loc (C.toCoord w)) := by
      simp only [htoCoord]
      exact ((vertCLM hd_pos).continuous.sub
        (hprof_diff.continuous.comp (tangCLM d).continuous)).comp
        (C.rotation.continuous.comp (continuous_id.sub continuous_const))
    have hopen_neg : IsOpen (ball z r₀ ∩ {w | Φ_loc (C.toCoord w) < 0}) :=
      isOpen_ball.inter (isOpen_lt hΦ_cont continuous_const)
    obtain ⟨w, ⟨hwb, hw_neg⟩, hwD⟩ := mem_closure_iff.mp hcl _ hopen_neg ⟨hx, hlt⟩
    change Φ_loc (C.toCoord w) < 0 at hw_neg
    have hw_pos : 0 < Φ_loc (C.toCoord w) := (hmem_D_ball w hwb).mp hwD
    linarith
  have htrap_cl : ∀ x ∈ ball z r₀, x ∈ closure D →
      -(M_bdry * ‖x - z‖ ^ 2) ≤ ⟪x - z, ν_in⟫_ℝ := fun x hx hcl ↦ by
    have h0_le : 0 ≤ Φ_loc (C.toCoord x) := hmem_cl_ball x hx hcl
    have hyn : ‖C.toCoord x‖ = ‖x - z‖ := by
      rw [BoundaryGraphChart.toCoord_apply, hcent, LinearIsometryEquiv.norm_map]
    have ht := (abs_le.mp (htaylor (C.toCoord x))).2
    rw [hL₀_inner x, hyn] at ht
    have hs_in : -(M_bdry * ‖x - z‖ ^ 2) ≤ s₀ * ⟪x - z, ν_in⟫_ℝ := by linarith
    by_cases hnn : 0 ≤ ⟪x - z, ν_in⟫_ℝ
    · linarith [mul_nonneg hM.le (sq_nonneg ‖x - z‖)]
    · push Not at hnn
      have hmul : s₀ * ⟪x - z, ν_in⟫_ℝ ≤ 1 * ⟪x - z, ν_in⟫_ℝ :=
        mul_le_mul_of_nonpos_right hs₀_ge1 hnn.le
      linarith
  have htrap_in : ∀ x ∈ ball z r₀,
      M_bdry * ‖x - z‖ ^ 2 < ⟪x - z, ν_in⟫_ℝ → x ∈ D := fun x hx hgt ↦ by
    rw [hmem_D_ball x hx]
    have hyn : ‖C.toCoord x‖ = ‖x - z‖ := by
      rw [BoundaryGraphChart.toCoord_apply, hcent, LinearIsometryEquiv.norm_map]
    have ht := (abs_le.mp (htaylor (C.toCoord x))).1
    rw [hL₀_inner x, hyn] at ht
    have hpos_in : 0 < ⟪x - z, ν_in⟫_ℝ :=
      lt_of_le_of_lt (mul_nonneg hM.le (sq_nonneg _)) hgt
    have hs_gt : s₀ * ⟪x - z, ν_in⟫_ℝ ≥ 1 * ⟪x - z, ν_in⟫_ℝ :=
      mul_le_mul_of_nonneg_right hs₀_ge1 hpos_in.le
    linarith
  have htrap_out : ∀ x ∈ ball z r₀,
      ⟪x - z, ν_in⟫_ℝ < -(M_bdry * ‖x - z‖ ^ 2) → x ∉ closure D :=
    fun x hx hlt hcl ↦ not_le_of_gt hlt (htrap_cl x hx hcl)
  have hballs : ∀ r ∈ Ioc (0 : ℝ) r_ball,
      ball (z + r • ν_in) r ⊆ D ∧ Disjoint (ball (z - r • ν_in) r) (closure D) := by
    rintro r ⟨hr_pos, hr_le⟩
    have hr_le_r0 : r ≤ r₀ / 3 := hr_le.trans (min_le_left _ _)
    have hr_le_M : r ≤ 1 / (2 * (M_bdry + 1)) := hr_le.trans (min_le_right _ _)
    have h2Mr_lt1 : 2 * M_bdry * r < 1 := by
      have h1 : 2 * (M_bdry + 1) * r ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hr_le_M (by positivity : 0 ≤ 2 * (M_bdry + 1))
        rwa [mul_one_div_cancel (by positivity)] at hmul
      nlinarith
    constructor
    · intro x hx
      rw [mem_ball, dist_eq_norm] at hx
      have hxz_norm : ‖x - z‖ < 2 * r := by
        calc ‖x - z‖ = ‖(x - (z + r • ν_in)) + r • ν_in‖ := by abel_nf
          _ ≤ ‖x - (z + r • ν_in)‖ + ‖r • ν_in‖ := norm_add_le _ _
          _ < r + r := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hν_unit, mul_one]
              linarith
          _ = 2 * r := by ring
      have hxb : x ∈ ball z r₀ := by
        rw [mem_ball, dist_eq_norm]
        linarith
      apply htrap_in x hxb
      have hsq_exp : ‖x - (z + r • ν_in)‖ ^ 2 =
          ‖x - z‖ ^ 2 - 2 * r * ⟪x - z, ν_in⟫_ℝ + r ^ 2 := by
        have hd : x - (z + r • ν_in) = (x - z) - r • ν_in := by abel
        rw [hd, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr_pos, hν_unit, mul_one]
        ring
      have hlt_r2 : ‖x - (z + r • ν_in)‖ ^ 2 < r ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr_pos])
      have h2r_in : ‖x - z‖ ^ 2 < 2 * r * ⟪x - z, ν_in⟫_ℝ := by linarith
      rcases eq_or_ne (x - z) 0 with hxz0 | hxz_ne
      · exfalso
        have h0 : x = z := sub_eq_zero.mp hxz0
        subst h0
        rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
          hν_unit, mul_one] at hx
        exact lt_irrefl r hx
      · have hxz_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxz_ne)
        have h1 : (2 * M_bdry * r) * ‖x - z‖ ^ 2 < 1 * ‖x - z‖ ^ 2 :=
          mul_lt_mul_of_pos_right h2Mr_lt1 hxz_pos
        have h2 : 2 * r * (M_bdry * ‖x - z‖ ^ 2) < 2 * r * ⟪x - z, ν_in⟫_ℝ := by linarith
        exact lt_of_mul_lt_mul_left h2 (by positivity : 0 ≤ 2 * r)
    · refine Set.disjoint_left.mpr fun x hx hcl ↦ ?_
      rw [mem_ball, dist_eq_norm] at hx
      have hxz_norm : ‖x - z‖ < 2 * r := by
        calc ‖x - z‖ = ‖(x - (z - r • ν_in)) - r • ν_in‖ := by abel_nf
          _ ≤ ‖x - (z - r • ν_in)‖ + ‖r • ν_in‖ := norm_sub_le _ _
          _ < r + r := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hν_unit, mul_one]
              linarith
          _ = 2 * r := by ring
      have hxb : x ∈ ball z r₀ := by
        rw [mem_ball, dist_eq_norm]
        linarith
      have hsq_exp : ‖x - (z - r • ν_in)‖ ^ 2 =
          ‖x - z‖ ^ 2 + 2 * r * ⟪x - z, ν_in⟫_ℝ + r ^ 2 := by
        have hd : x - (z - r • ν_in) = (x - z) + r • ν_in := by abel
        rw [hd, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr_pos, hν_unit, mul_one]
        ring
      have hlt_r2 : ‖x - (z - r • ν_in)‖ ^ 2 < r ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr_pos])
      rcases eq_or_ne (x - z) 0 with hxz0 | hxz_ne
      · have h0 : x = z := sub_eq_zero.mp hxz0
        subst h0
        rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hν_unit,
          mul_one] at hx
        exact lt_irrefl r hx
      · have hxz_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxz_ne)
        have h1 : (2 * M_bdry * r) * ‖x - z‖ ^ 2 < 1 * ‖x - z‖ ^ 2 :=
          mul_lt_mul_of_pos_right h2Mr_lt1 hxz_pos
        have h2 : 2 * r * ⟪x - z, ν_in⟫_ℝ < 2 * r * (-(M_bdry * ‖x - z‖ ^ 2)) := by linarith
        have hneg_in : ⟪x - z, ν_in⟫_ℝ < -(M_bdry * ‖x - z‖ ^ 2) :=
          lt_of_mul_lt_mul_left h2 (by positivity : 0 ≤ 2 * r)
        exact htrap_out x hxb hneg_in hcl
  have hout_normal : HasOutwardUnitNormalAt D (-ν_in) z := by
    rw [hasOutwardUnitNormalAt_iff, neg_neg]
    refine ⟨hasInwardUnitNormalAt_iff.mpr ⟨hz, hν_unit, ?_, ?_⟩,
      r_ball, hr_ball_pos, fun r hr ↦ ?_⟩
    · refine ⟨r_ball, hr_ball_pos, fun r hr ↦ ?_⟩
      apply (hballs r ⟨hr.1, hr.2.le⟩).1
      exact mem_ball_self hr.1
    · intro τ hτ
      let τ_rot : EuclideanSpace ℝ (Fin d) := C.rotation τ
      have hL₀_τ : L₀ τ_rot = 0 := by
        have h1 : L₀ τ_rot = ⟪w₀, τ_rot⟫_ℝ := by
          rw [← hw₀_toDual, InnerProductSpace.toDual_apply_apply]
        have hw₀_eq : w₀ = s₀ • C.rotation ν_in := by
          dsimp only [ν_in]
          rw [LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hs₀_pos.ne',
            one_smul]
        rw [h1, hw₀_eq, real_inner_smul_left, LinearIsometryEquiv.inner_map_map, real_inner_comm,
          hτ, mul_zero]
      have hvert_eq : verticalCoord τ_rot = fderiv ℝ C.profile 0 (tangCLM d τ_rot) := by
        rw [← vertCLM_apply hd_pos]
        exact sub_eq_zero.mp hL₀_τ
      let τ' : EuclideanSpace ℝ (Fin (d - 1)) := tangCLM d τ_rot
      let splitCLM : (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        LinearMap.mkContinuous
          { toFun := fun p ↦ @euclideanSplitJoin d p.1 p.2
            map_add' := fun p q ↦ by
              ext i
              simp only [PiLp.add_apply, euclideanSplitJoin_apply]
              split_ifs
              · rfl
              · rfl
            map_smul' := fun c p ↦ by
              ext i
              simp only [PiLp.smul_apply, euclideanSplitJoin_apply, RingHom.id_apply]
              split_ifs
              · rfl
              · rfl }
          2
          (fun p ↦ by
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            have hsq := norm_sq_euclideanSplitJoin hd_pos p.1 p.2
            have hp1 : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg p.1) (norm_fst_le p) 2
            have hp2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg p.2)
                (by simpa only [Real.norm_eq_abs] using norm_snd_le p) 2
            have hle4 : ‖@euclideanSplitJoin d p.1 p.2‖ ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
              rw [hsq]
              nlinarith [sq_nonneg ‖p‖]
            exact (abs_le_of_sq_le_sq' hle4 (by positivity)).2)
      let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
        fun t ↦ z + C.rotation.symm (splitCLM (t • τ', C.profile (t • τ')))
      have hγ0 : γ 0 = z := by
        dsimp only [γ, splitCLM]
        simp only [zero_smul, h0, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have hsplit0 : @euclideanSplitJoin d 0 0 = 0 := by
          ext i
          simp [euclideanSplitJoin_apply]
        rw [hsplit0, map_zero, add_zero]
      have hγd : HasDerivAt γ τ 0 := by
        have hd_fst : HasDerivAt (fun t : ℝ ↦ t • τ') τ' 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const τ'
        have h0_τ : (0 : ℝ) • τ' = 0 := zero_smul ℝ τ'
        have hprof0 : HasFDerivAt C.profile (fderiv ℝ C.profile 0) ((0 : ℝ) • τ') :=
          h0_τ.symm ▸ (hprof_diff 0).hasFDerivAt
        have hd_snd : HasDerivAt (fun t : ℝ ↦ C.profile (t • τ'))
            (fderiv ℝ C.profile 0 τ') 0 :=
          hprof0.comp_hasDerivAt (0 : ℝ) hd_fst
        have hd_prod : HasDerivAt (fun t : ℝ ↦ (t • τ', C.profile (t • τ')))
            (τ', fderiv ℝ C.profile 0 τ') 0 := hd_fst.prodMk hd_snd
        have hd_sp := splitCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd_prod
        have hd_rot := (C.rotation.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hd_sp).const_add z
        refine hd_rot.congr_deriv ?_
        have hjoin : @euclideanSplitJoin d τ' (fderiv ℝ C.profile 0 τ') = τ_rot := by
          dsimp only [τ']
          rw [← hvert_eq, tangCLM_apply]
          exact euclideanSplitJoin_tangentialCoord_verticalCoord τ_rot
        change C.rotation.symm (splitCLM (τ', fderiv ℝ C.profile 0 τ')) = τ
        dsimp only [splitCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hjoin]
        exact C.rotation.symm_apply_apply τ
      refine ⟨γ, hγ0, hγd, ?_⟩
      have hcont_t : Continuous (fun t : ℝ ↦ ‖t • τ'‖) :=
        (continuous_id.smul continuous_const).norm
      have hmem_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • τ'‖ < r₀ :=
        hcont_t.tendsto' 0 0 (by simp) (Iio_mem_nhds hr₀)
      filter_upwards [hmem_ev] with t ht
      have hfr_pt := C.graphPoint_mem_frontier hd_pos hr₀ hM.le h0 hprof_lip hmatch ht
      simpa only [γ, BoundaryGraphChart.fromCoord_apply, hcent, splitCLM,
        LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk] using hfr_pt
    · rw [smul_neg, ← sub_eq_add_neg]
      exact Set.disjoint_left.mp (hballs r ⟨hr.1, hr.2.le⟩).2 (mem_ball_self hr.1)
  have huniq : ∀ ν_out, HasOutwardUnitNormalAt D ν_out z → ν_out = -ν_in := fun ν_out hout ↦ by
    have hb := (hballs r_ball ⟨hr_ball_pos, le_rfl⟩).1
    have hnorm_eq : ‖z - (z + r_ball • ν_in)‖ = r_ball := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hr_ball_pos,
        hν_unit, mul_one]
    have hvec := inner_orth_of_ball_subset_of_hasOutwardNormal hr_ball_pos hb hnorm_eq hout
    have hsub : z - (z + r_ball • ν_in) = -(r_ball • ν_in) := sub_add_cancel_left z _
    rw [hsub, ← smul_neg] at hvec
    exact (smul_right_inj hr_ball_pos.ne').mp hvec.symm
  exact ⟨ν_in, hν_unit, hout_normal, huniq, htrap_cl, htrap_in, htrap_out, hballs⟩

/-- For any bounded nonempty preconnected domain `D ⊆ ℝᵈ` satisfying
`HasCkHolderBoundary 2 α r₀ M_bdry D`, every point `x ∈ D` lies in an interior ball of radius
`r_ball = min (r₀ / 3) (1 / (2 * (M_bdry + 1)))`, and for every `0 < 2 * δ < r_ball` the thickened
interior `{x ∈ D | δ < infDist x (frontier D)}` is open, nonempty, and preconnected. -/
theorem isPreconnected_collar_of_hasCkHolderBoundary {d : ℕ} [NeZero d]
    {α r₀ M_bdry : ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD_conn : IsPreconnected D) (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD : HasCkHolderBoundary 2 α r₀ M_bdry D) :
    let r_ball : ℝ := min (r₀ / 3) (1 / (2 * (M_bdry + 1)))
    (∀ x ∈ D, ∃ c, x ∈ ball c r_ball ∧ ball c r_ball ⊆ D) ∧
    ∀ δ : ℝ, 0 < δ → 2 * δ < r_ball →
      IsOpen {x ∈ D | δ < infDist x (frontier D)} ∧
      {x ∈ D | δ < infDist x (frontier D)}.Nonempty ∧
      IsPreconnected {x ∈ D | δ < infDist x (frontier D)} := by
  intro r_ball
  have hD_open : IsOpen D := hD.isOpen
  obtain ⟨hr_ball, hbdry⟩ := ckHolderBoundary_quadratic_trap_and_balls hD
  have hfr_ne : (frontier D).Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hD_ne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcl : IsClosed D := by
      rw [← frontier_subset_iff_isClosed, hempty]
      exact empty_subset D
    have huniv : D = univ := IsClopen.eq_univ ⟨hcl, hD_open⟩ ⟨x₀, hx₀⟩
    rw [huniv] at hD_bdd
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hD_bdd
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
    have hle := hM ((|M| + 1) • e₀) (mem_univ _)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one] at hle
    linarith [le_abs_self M]
  have hfr_cpt : IsCompact (frontier D) :=
    hD_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  choose ν_in hν_unit hout_n _ _ _ _ hballs using fun z : frontier D ↦ hbdry z.1 z.2
  have hdist_pos : ∀ x ∈ D, 0 < infDist x (frontier D) := fun x hx ↦ by
    obtain ⟨z, hz, hdz⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne x
    rw [hdz, dist_pos]
    intro heq
    subst heq
    exact hz.2 (by rwa [hD_open.interior_eq])
  have hnear_ray : ∀ x ∈ D, ∀ z : frontier D, dist x z.1 = infDist x (frontier D) →
      x = z.1 + infDist x (frontier D) • ν_in z := by
    intro x hx z hdz
    set t : ℝ := infDist x (frontier D)
    have ht_pos : 0 < t := hdist_pos x hx
    have hball_x : ball x t ⊆ D := ball_subset_of_le_infDist_frontier hD_open hx le_rfl
    have hzx : ‖z.1 - x‖ = t := by rw [← dist_eq_norm, dist_comm, hdz]
    have hvec := inner_orth_of_ball_subset_of_hasOutwardNormal ht_pos hball_x hzx (hout_n z)
    rw [smul_neg] at hvec
    calc x = z.1 - (z.1 - x) := by abel
      _ = z.1 - (-(t • ν_in z)) := by rw [hvec]
      _ = z.1 + t • ν_in z := sub_neg_eq_add _ _
  have hunif_balls : ∀ x ∈ D, ∃ c, x ∈ ball c r_ball ∧ ball c r_ball ⊆ D := by
    intro x hx
    by_cases hge : r_ball ≤ infDist x (frontier D)
    · exact ⟨x, mem_ball_self hr_ball, ball_subset_of_le_infDist_frontier hD_open hx hge⟩
    · push Not at hge
      obtain ⟨z₀, hz₀, hdz₀⟩ := hfr_cpt.exists_infDist_eq_dist hfr_ne x
      let z : frontier D := ⟨z₀, hz₀⟩
      have hx_eq := hnear_ray x hx z hdz₀.symm
      set t : ℝ := infDist x (frontier D)
      have ht_pos : 0 < t := hdist_pos x hx
      refine ⟨z.1 + r_ball • ν_in z, ?_, (hballs z r_ball ⟨hr_ball, le_rfl⟩).1⟩
      rw [mem_ball, dist_eq_norm, hx_eq]
      have hd : (z.1 + t • ν_in z) - (z.1 + r_ball • ν_in z) = (t - r_ball) • ν_in z := by
        rw [sub_smul]
        abel
      rw [hd, norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hge), hν_unit z, mul_one]
      linarith
  have huniq_near : ∀ x ∈ D, infDist x (frontier D) < r_ball →
      ∀ z₁ z₂ : frontier D,
        dist x z₁.1 = infDist x (frontier D) →
        dist x z₂.1 = infDist x (frontier D) → z₁ = z₂ := by
    intro x hx hlt z₁ z₂ hd₁ hd₂
    set t : ℝ := infDist x (frontier D)
    have ht_pos : 0 < t := hdist_pos x hx
    have hx₁ := hnear_ray x hx z₁ hd₁
    let c₁ : EuclideanSpace ℝ (Fin d) := z₁.1 + r_ball • ν_in z₁
    have hc₁_ball : ball c₁ r_ball ⊆ D := (hballs z₁ r_ball ⟨hr_ball, le_rfl⟩).1
    have hz₂_in : interior D = D := hD_open.interior_eq
    have hz₂_not : z₂.1 ∉ ball c₁ r_ball := fun hm ↦
      z₂.2.2 (hz₂_in.symm ▸ hc₁_ball hm)
    have hz₂_ge : r_ball ≤ ‖z₂.1 - c₁‖ := by
      rw [mem_ball, dist_eq_norm, not_lt] at hz₂_not
      exact hz₂_not
    let u : EuclideanSpace ℝ (Fin d) := z₂.1 - x
    let v : EuclideanSpace ℝ (Fin d) := x - c₁
    have hu_norm : ‖u‖ = t := by rw [← dist_eq_norm, dist_comm, hd₂]
    have hv_eq : v = -(r_ball - t) • ν_in z₁ := by
      dsimp only [v, c₁]
      rw [hx₁, neg_smul, sub_smul]
      abel
    have hv_norm : ‖v‖ = r_ball - t := by
      rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (sub_pos.mpr hlt),
        hν_unit z₁, mul_one]
    have huv_sum : u + v = z₂.1 - c₁ := sub_add_sub_cancel z₂.1 x c₁
    have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    have huv_eq : ‖u + v‖ = r_ball := by linarith [huv_sum ▸ hz₂_ge]
    have hsq_sum : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by
      rw [huv_eq, hu_norm, hv_norm]
      ring
    rw [norm_add_sq_real] at hsq_sum
    have hin_eq : ⟪u, v⟫_ℝ = ‖u‖ * ‖v‖ := by nlinarith
    have hdiff_sq : ‖(r_ball - t) • u - t • v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt),
        norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, real_inner_smul_left,
        real_inner_smul_right, hin_eq, hu_norm, hv_norm]
      ring
    have hlin : (r_ball - t) • u = t • v :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    have hu_val : u = -(t • ν_in z₁) := by
      have h1 : (r_ball - t) • u = (r_ball - t) • (-(t • ν_in z₁)) := by
        rw [hlin, hv_eq, smul_neg, smul_smul, smul_smul, ← neg_smul]
        congr 1
        ring
      exact (smul_right_inj (sub_pos.mpr hlt).ne').mp h1
    apply Subtype.ext
    have hz₂_x : z₂.1 - x = -(t • ν_in z₁) := hu_val
    have hz₁_x : z₁.1 - x = -(t • ν_in z₁) := by
      rw [hx₁]
      abel
    calc z₁.1 = (z₁.1 - x) + x := (sub_add_cancel z₁.1 x).symm
      _ = (z₂.1 - x) + x := by rw [hz₁_x, hz₂_x]
      _ = z₂.1 := sub_add_cancel z₂.1 x
  refine ⟨hunif_balls, fun δ hδ h2δ ↦ ?_⟩
  let D_δ : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ D | δ < infDist x (frontier D)}
  have hDδ_open : IsOpen D_δ :=
    hD_open.inter (isOpen_lt continuous_const (continuous_infDist_pt (frontier D)))
  obtain ⟨z_base, hz_base⟩ := id hfr_ne
  let zB : frontier D := ⟨z_base, hz_base⟩
  let x_base : EuclideanSpace ℝ (Fin d) := zB.1 + r_ball • ν_in zB
  have hx_base_ball : ball x_base r_ball ⊆ D := (hballs zB r_ball ⟨hr_ball, le_rfl⟩).1
  have hx_base_Dδ : x_base ∈ D_δ := ⟨hx_base_ball (mem_ball_self hr_ball),
    (by linarith : δ < r_ball).trans_le
      (le_infDist_frontier_of_ball_subset hD_open hD_bdd hr_ball hx_base_ball)⟩
  refine ⟨hDδ_open, ⟨x_base, hx_base_Dδ⟩, ?_⟩
  have hret_conn : ∀ s : ℝ, δ < s → s < r_ball →
      IsPreconnected {x ∈ D | s ≤ infDist x (frontier D)} := by
    intro s hs_gt hs_lt
    have hs_pos : 0 < s := hδ.trans hs_gt
    choose proj_z hproj_mem hproj_dist using
      fun x : EuclideanSpace ℝ (Fin d) ↦ hfr_cpt.exists_infDist_eq_dist hfr_ne x
    let U_col : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ D | infDist x (frontier D) < r_ball}
    have hUcol_open : IsOpen U_col :=
      hD_open.inter (isOpen_lt (continuous_infDist_pt (frontier D)) continuous_const)
    have hproj_cont : ContinuousOn proj_z U_col := by
      intro x hx
      refine ContinuousAt.continuousWithinAt ?_
      by_contra hnot_cont
      rw [Metric.continuousAt_iff] at hnot_cont
      push Not at hnot_cont
      obtain ⟨ε, hε, hbad⟩ := hnot_cont
      have hseq : ∀ k : ℕ, ∃ y : EuclideanSpace ℝ (Fin d),
          dist y x < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (proj_z y) (proj_z x) := by
        intro k
        obtain ⟨y, hy1, hy2⟩ := hbad (1 / ((k : ℝ) + 1)) (by positivity)
        exact ⟨y, hy1, hy2⟩
      choose ys hys_dist hys_far using hseq
      obtain ⟨z_lim, hz_lim, φ, hφ_mono, hφ_lim⟩ :=
        hfr_cpt.tendsto_subseq fun k ↦ hproj_mem (ys k)
      have hy_lim : Tendsto (fun k ↦ ys (φ k)) atTop (𝓝 x) := by
        rw [tendsto_iff_dist_tendsto_zero]
        exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hys_dist (φ k)).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
      have hdist_lim : Tendsto (fun k ↦ dist (ys (φ k)) (proj_z (ys (φ k)))) atTop
          (𝓝 (dist x z_lim)) := hy_lim.dist hφ_lim
      have hinf_lim : Tendsto (fun k ↦ infDist (ys (φ k)) (frontier D)) atTop
          (𝓝 (infDist x (frontier D))) :=
        (continuous_infDist_pt (frontier D)).continuousAt.tendsto.comp hy_lim
      have heq_fn : (fun k ↦ dist (ys (φ k)) (proj_z (ys (φ k)))) =
          fun k ↦ infDist (ys (φ k)) (frontier D) :=
        funext fun k ↦ (hproj_dist (ys (φ k))).symm
      have hlim_eq : dist x z_lim = infDist x (frontier D) :=
        tendsto_nhds_unique hdist_lim (heq_fn ▸ hinf_lim)
      have hz_sub_eq : (⟨z_lim, hz_lim⟩ : frontier D) = ⟨proj_z x, hproj_mem x⟩ :=
        huniq_near x hx.1 hx.2 ⟨z_lim, hz_lim⟩ ⟨proj_z x, hproj_mem x⟩
          hlim_eq (hproj_dist x).symm
      have hfar_lim : ε ≤ dist z_lim (proj_z x) :=
        le_of_tendsto_of_tendsto tendsto_const_nhds (hφ_lim.dist tendsto_const_nhds)
          (Eventually.of_forall fun k ↦ hys_far (φ k))
      have hz_eq : z_lim = proj_z x := Subtype.ext_iff.mp hz_sub_eq
      rw [hz_eq, dist_self] at hfar_lim
      linarith
    let g_col : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ proj_z x + (s / infDist x (frontier D)) • (x - proj_z x)
    let Ret : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ if infDist x (frontier D) ≤ s then g_col x else x
    have hg_cont : ContinuousOn g_col U_col := by
      have hden_ne : ∀ x ∈ U_col, infDist x (frontier D) ≠ 0 :=
        fun x hx ↦ (hdist_pos x hx.1).ne'
      have hcoef : ContinuousOn (fun x ↦ s / infDist x (frontier D)) U_col :=
        continuousOn_const.div (continuous_infDist_pt (frontier D)).continuousOn hden_ne
      exact hproj_cont.add (hcoef.smul (continuousOn_id.sub hproj_cont))
    have hRet_cont : ContinuousOn Ret D := by
      have hcov : D = U_col ∪ {x ∈ D | s < infDist x (frontier D)} := by
        ext x
        simp only [U_col, mem_union, mem_sep_iff]
        exact ⟨fun hx ↦ by
          by_cases hlt : infDist x (frontier D) < r_ball
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr ⟨hx, hs_lt.trans_le (not_lt.mp hlt)⟩,
          fun h ↦ h.elim And.left And.left⟩
      have hU2_open : IsOpen {x ∈ D | s < infDist x (frontier D)} :=
        hD_open.inter (isOpen_lt continuous_const (continuous_infDist_pt (frontier D)))
      intro x hxD
      rw [hcov] at hxD
      rcases hxD with hx1 | hx2
      · refine ContinuousAt.continuousWithinAt ?_
        have hRet_Ucol : ContinuousOn Ret U_col := by
          intro y hy
          by_cases hlt_s : infDist y (frontier D) < s
          · have hopen_lt : IsOpen (U_col ∩ {w | infDist w (frontier D) < s}) :=
              hUcol_open.inter (isOpen_lt (continuous_infDist_pt (frontier D)) continuous_const)
            have heq : EqOn Ret g_col (U_col ∩ {w | infDist w (frontier D) < s}) := fun w hw ↦ by
              have hw_lt : infDist w (frontier D) < s := hw.2
              dsimp only [Ret]
              split_ifs with hws
              · rfl
              · exact absurd hw_lt.le hws
            exact ((hg_cont.mono inter_subset_left).congr heq).continuousAt
              (hopen_lt.mem_nhds ⟨hy, hlt_s⟩) |>.continuousWithinAt
          · by_cases hgt_s : s < infDist y (frontier D)
            · have hopen_gt : IsOpen (U_col ∩ {w | s < infDist w (frontier D)}) :=
                hUcol_open.inter (isOpen_lt continuous_const (continuous_infDist_pt (frontier D)))
              have heq : EqOn Ret id (U_col ∩ {w | s < infDist w (frontier D)}) := fun w hw ↦ by
                have hw_gt : s < infDist w (frontier D) := hw.2
                dsimp only [Ret, id_eq]
                split_ifs with hws
                · exact absurd hws (not_le.mpr hw_gt)
                · rfl
              exact (continuousOn_id.congr heq).continuousAt
                (hopen_gt.mem_nhds ⟨hy, hgt_s⟩) |>.continuousWithinAt
            · have heq_s : infDist y (frontier D) = s :=
                le_antisymm (not_lt.mp hgt_s) (not_lt.mp hlt_s)
              have hRet_y : Ret y = y := by
                simp only [Ret, g_col, heq_s, le_rfl, ↓reduceIte, div_self hs_pos.ne', one_smul,
                  add_sub_cancel]
              rw [ContinuousWithinAt, hRet_y]
              have hg_y : g_col y = y := by
                dsimp only [g_col]
                rw [heq_s, div_self hs_pos.ne', one_smul, add_sub_cancel]
              have h1 := hg_cont y hy
              rw [ContinuousWithinAt, hg_y] at h1
              rw [Metric.tendsto_nhdsWithin_nhds] at h1 ⊢
              intro ε hε
              obtain ⟨δ₁, hδ₁, h1_ball⟩ := h1 ε hε
              refine ⟨min δ₁ ε, lt_min hδ₁ hε, fun w hwU hw_dist ↦ ?_⟩
              dsimp only [Ret]
              split_ifs with hws
              · exact h1_ball hwU (hw_dist.trans_le (min_le_left _ _))
              · exact hw_dist.trans_le (min_le_right _ _)
        exact hRet_Ucol.continuousAt (hUcol_open.mem_nhds hx1)
      · have hev : EqOn Ret id {w ∈ D | s < infDist w (frontier D)} := fun w hw ↦ by
          dsimp only [Ret, id_eq]
          split_ifs with hws
          · exact absurd hws (not_le.mpr hw.2)
          · rfl
        exact ((continuousOn_id.congr hev).continuousAt (hU2_open.mem_nhds hx2)).continuousWithinAt
    have hRet_img : Ret '' D = {x ∈ D | s ≤ infDist x (frontier D)} := by
      refine Subset.antisymm ?_ (fun x hx ↦ ⟨x, hx.1, ?_⟩)
      · rintro y ⟨x, hxD, rfl⟩
        dsimp only [Ret]
        split_ifs with hle_s
        · let z : frontier D := ⟨proj_z x, hproj_mem x⟩
          have hx_eq := hnear_ray x hxD z (hproj_dist x).symm
          have ht_pos : 0 < infDist x (frontier D) := hdist_pos x hxD
          have hg_eq : g_col x = z.1 + s • ν_in z := by
            dsimp only [g_col]
            change z.1 + (s / infDist x (frontier D)) • (x - z.1) = z.1 + s • ν_in z
            have hsub : x - z.1 = infDist x (frontier D) • ν_in z :=
              sub_eq_iff_eq_add'.mpr hx_eq
            rw [hsub, smul_smul, div_mul_cancel₀ _ ht_pos.ne']
          rw [hg_eq]
          have hball_s : ball (z.1 + s • ν_in z) s ⊆ D := (hballs z s ⟨hs_pos, hs_lt.le⟩).1
          exact ⟨hball_s (mem_ball_self hs_pos),
            le_infDist_frontier_of_ball_subset hD_open hD_bdd hs_pos hball_s⟩
        · exact ⟨hxD, (not_le.mp hle_s).le⟩
      · dsimp only [Ret]
        split_ifs with hle_s
        · have heq_s : infDist x (frontier D) = s := le_antisymm hle_s hx.2
          dsimp only [g_col]
          rw [heq_s, div_self hs_pos.ne', one_smul, add_sub_cancel]
        · rfl
    rw [← hRet_img]
    exact hD_conn.image Ret hRet_cont
  intro U V hU hV hcov hneU hneV
  obtain ⟨x₁, hx₁D, hx₁U⟩ := hneU
  obtain ⟨x₂, hx₂D, hx₂V⟩ := hneV
  have hm_gt : δ < min (infDist x₁ (frontier D)) (infDist x₂ (frontier D)) :=
    lt_min hx₁D.2 hx₂D.2
  set s : ℝ := min ((δ + min (infDist x₁ (frontier D)) (infDist x₂ (frontier D))) / 2)
    ((δ + r_ball) / 2)
  have hs_gt : δ < s := lt_min (by linarith) (by linarith)
  have hs_lt : s < r_ball := (min_le_right _ _).trans_lt (by linarith)
  have hs_le_m : s ≤ min (infDist x₁ (frontier D)) (infDist x₂ (frontier D)) :=
    (min_le_left _ _).trans (by linarith)
  let K_s : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ D | s ≤ infDist x (frontier D)}
  have hKs_sub : K_s ⊆ D_δ := fun x hx ↦ ⟨hx.1, hs_gt.trans_le hx.2⟩
  have hx₁K : x₁ ∈ K_s := ⟨hx₁D.1, hs_le_m.trans (min_le_left _ _)⟩
  have hx₂K : x₂ ∈ K_s := ⟨hx₂D.1, hs_le_m.trans (min_le_right _ _)⟩
  obtain ⟨w, hwK, hwU, hwV⟩ := (hret_conn s hs_gt hs_lt) U V hU hV (hKs_sub.trans hcov)
    ⟨x₁, hx₁K, hx₁U⟩ ⟨x₂, hx₂K, hx₂V⟩
  exact ⟨w, hKs_sub hwK, hwU, hwV⟩

end C2ChartCollarGeometry

end TauCeti.PDE
