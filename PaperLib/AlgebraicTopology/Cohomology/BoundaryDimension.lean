module

public import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
public import PaperLib.AlgebraicTopology.Cohomology.RipsFloydProjection
public import PaperLib.AlgebraicTopology.SimplicialComplex.RipsRetraction

/-!
# Gromov Boundary Covering Dimension and Nontriviality

This module establishes the dimension-theoretic and geometric boundary ingredients needed for
Bestvina–Mess boundary cohomology (Bestvina–Mess 1991, Corollary 1.4; Gromov 1987;
Ghys–de la Harpe 1990):

1. **Finite covering dimension of Gromov boundaries of cocompact hyperbolic graphs**
   (`PaperLib.hasFiniteCoveringDim_gromovBoundary_of_cocompact`): under a cocompact isometric
   group action on a connected locally finite Gromov hyperbolic graph `X`, balls of any fixed
   radius have uniformly bounded cardinality. Using the visual metric `Metric.visualDist oX a`,
   every $r$-separated subset of an $r$-ball in `Metric.GromovBoundary oX` maps injectively into a
   graph ball of constant radius, yielding a uniform packing bound and hence finite Lebesgue
   covering dimension via maximal $r$-separated nets.
2. **Nontriviality of the Gromov boundary and $0$-dimensional reduced cohomology**
   (`PaperLib.nontrivial_gromovBoundary_of_infinite_cocompact`,
   `PaperLib.nontrivial_reducedASCohomology_zero_of_hasCoveringDimLE_zero`): an infinite connected
   locally finite cocompact graph contains a bi-infinite geodesic (by König diagonal extraction
   along a recurring vertex orbit), whose positive and negative rays define two distinct boundary
   points. In covering dimension $0$, any nontrivial Hausdorff space retracts continuously onto
   `Bool`, yielding nontrivial degree-$0$ reduced Alexander–Spanier cohomology.

## Main declarations

- `PaperLib.hasFiniteCoveringDim_gromovBoundary_of_cocompact`
- `PaperLib.nontrivial_gromovBoundary_of_infinite_cocompact`
- `PaperLib.nontrivial_reducedASCohomology_zero_of_hasCoveringDimLE_zero`

## References

- Bestvina–Mess (1991), *The boundary of negatively curved groups*, *J. Amer. Math. Soc.* 4(3),
  469–481, Corollary 1.4.
- Gromov (1987), *Hyperbolic groups*, in *Essays in Group Theory*, MSRI Publ. 8, Springer,
  75–263.
- Ghys–de la Harpe (1990), *Sur les groupes hyperboliques d'après Mikhael Gromov*,
  Progr. Math. 83, Birkhäuser.
-/

public section

open Set Filter Topology AlgebraicTopology
open scoped ENNReal NNReal

namespace PaperLib

universe u v

/-! ### 1. Finite Covering Dimension of Gromov Boundaries -/

section FiniteCoveringDim

private lemma simpleGraph_dist_triangle {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] (u v w : V) :
    X.dist u w ≤ X.dist u v + X.dist v w := by
  have h : dist (SimpleGraph.WithGraphDist.ofVert (Γ := X) u) (.ofVert w) ≤
      dist (SimpleGraph.WithGraphDist.ofVert (Γ := X) u) (.ofVert v) +
      dist (SimpleGraph.WithGraphDist.ofVert (Γ := X) v) (.ofVert w) :=
    dist_triangle _ _ _
  have h' : (X.dist u w : ℝ) ≤ (X.dist u v : ℝ) + (X.dist v w : ℝ) := h
  exact_mod_cast h'

private lemma properSpace_withGraphDist {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] : ProperSpace X.WithGraphDist := by
  refine ⟨fun x r ↦ ?_⟩
  have hfin : (Metric.closedBall x r).Finite := by
    have hsub : Metric.closedBall x r ⊆
        SimpleGraph.WithGraphDist.ofVert '' {w : V | X.dist x.toVert w ≤ ⌊max r 0⌋₊} := by
      intro y hy
      refine ⟨y.toVert, ?_, rfl⟩
      have hd : (X.dist x.toVert y.toVert : ℝ) ≤ r := by
        rw [Metric.mem_closedBall, dist_comm] at hy
        exact hy
      have hd0 : (X.dist x.toVert y.toVert : ℝ) ≤ max r 0 := hd.trans (le_max_left r 0)
      exact Nat.le_floor hd0
    exact ((hconn.out.finite_dist_le x.toVert ⌊max r 0⌋₊).image _).subset hsub
  exact hfin.isCompact

private lemma isRoughlyGeodesicFrom_withGraphDist {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] (oX : X.WithGraphDist) :
    Metric.IsRoughlyGeodesicFromWith oX (2 * 1) := by
  refine Metric.IsRoughlyGeodesicFromWith.of_rough_between (o := oX) zero_le_one
    fun x r hr hrx ↦ ?_
  obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist oX.toVert x.toVert
  let k : ℕ := min ⌊r⌋₊ (X.dist oX.toVert x.toVert)
  have hk_le : k ≤ p.length := hp.symm ▸ min_le_right _ _
  let w : V := p.getVert k
  have h1 : X.dist oX.toVert w ≤ k := by
    have hlen : (p.take k).length = k := by rw [p.take_length, min_eq_left hk_le]
    simpa [w, hlen] using SimpleGraph.dist_le (p.take k)
  have h2 : X.dist w x.toVert ≤ p.length - k := by
    have hlen : (p.drop k).length = p.length - k := p.drop_length k
    simpa [w, hlen] using SimpleGraph.dist_le (p.drop k)
  have htri := simpleGraph_dist_triangle X oX.toVert w x.toVert
  have hdw : X.dist oX.toVert w = k := by omega
  have hdw_x : X.dist w x.toVert = X.dist oX.toVert x.toVert - k := by omega
  have hrx_nat : (k : ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hr)
  have hrx_lo : r - 1 ≤ (k : ℝ) := by
    rcases le_total ⌊r⌋₊ (X.dist oX.toVert x.toVert) with hle | hle
    · rw [show k = ⌊r⌋₊ from min_eq_left hle]; linarith [Nat.lt_floor_add_one r]
    · rw [show k = X.dist oX.toVert x.toVert from min_eq_right hle]
      have : r ≤ (X.dist oX.toVert x.toVert : ℝ) := hrx
      linarith
  refine ⟨.ofVert w, ?_, ?_, ?_⟩
  · change r - 1 ≤ (X.dist oX.toVert w : ℝ); rw [hdw]; linarith
  · change (X.dist oX.toVert w : ℝ) ≤ r + 1; rw [hdw]; linarith
  · change (X.dist oX.toVert w : ℝ) + (X.dist w x.toVert : ℝ) ≤
      (X.dist oX.toVert x.toVert : ℝ) + 1
    rw [hdw, hdw_x, Nat.cast_sub (min_le_right _ _)]; linarith

private lemma exists_ball_card_le_of_cocompact {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) (R : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ v : V, {u : V | X.dist v u ≤ R}.ncard ≤ D := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient G V) := Fintype.ofFinite _
  let ballCard (q : MulAction.orbitRel.Quotient G V) : ℕ :=
    (hconn.out.finite_dist_le q.out R).toFinset.card
  let D : ℕ := max 1 (Finset.univ.sup ballCard)
  refine ⟨D, le_max_left _ _, fun v ↦ ?_⟩
  let q := Quotient.mk (MulAction.orbitRel G V) v
  obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q)
  change g • v = q.out at hg
  have himg : (fun u : V ↦ g • u) '' {u : V | X.dist v u ≤ R} =
      {w : V | X.dist q.out w ≤ R} := by
    ext w
    simp only [mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← hg, SimpleGraph.dist_smul]; exact hu
    · intro hw
      refine ⟨g⁻¹ • w, ?_, smul_inv_smul g w⟩
      have h := SimpleGraph.dist_smul (G := G) (Γ := X) g v (g⁻¹ • w)
      rw [smul_inv_smul, hg] at h
      rwa [h] at hw
  have hncard : {u : V | X.dist v u ≤ R}.ncard = {w : V | X.dist q.out w ≤ R}.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ (MulAction.injective g)]
  rw [hncard, Set.ncard_eq_toFinset_card _ (hconn.out.finite_dist_le q.out R)]
  exact (Finset.le_sup (f := ballCard) (Finset.mem_univ q)).trans (le_max_right _ _)

private lemma exists_vertex_on_geodesic_of_dist_ge {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] (o u : V) {n : ℕ} (hn : n ≤ X.dist o u) :
    ∃ w : V, X.dist o w = n ∧ X.dist w u = X.dist o u - n ∧
      Metric.gromovProduct (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
        (SimpleGraph.WithGraphDist.ofVert (Γ := X) w)
        (SimpleGraph.WithGraphDist.ofVert (Γ := X) u) = (n : ℝ) := by
  obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist o u
  have hnp : n ≤ p.length := hp.symm ▸ hn
  let w : V := p.getVert n
  have h1 : X.dist o w ≤ n := by
    have hlen : (p.take n).length = n := by rw [p.take_length, min_eq_left hnp]
    simpa [w, hlen] using SimpleGraph.dist_le (p.take n)
  have h2 : X.dist w u ≤ p.length - n := by
    have hlen : (p.drop n).length = p.length - n := p.drop_length n
    simpa [w, hlen] using SimpleGraph.dist_le (p.drop n)
  have htri := simpleGraph_dist_triangle X o w u
  have hdw : X.dist o w = n := by omega
  have hdw_u : X.dist w u = X.dist o u - n := by omega
  refine ⟨w, hdw, hdw_u, ?_⟩
  rw [Metric.gromovProduct_eq]
  change ((X.dist o w : ℝ) + (X.dist o u : ℝ) - (X.dist w u : ℝ)) / 2 = (n : ℝ)
  rw [hdw, hdw_u, Nat.cast_sub hn]; ring

private lemma exists_separated_card_le_gromovBoundary {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) (oX : X.WithGraphDist)
    {δ a : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist)
    (ha : 0 < a) (hvis : Metric.IsVisualMetricWith oX a (1 / 4) 1 (Metric.visualDist oX a)) :
    ∃ D : ℕ, ∀ (r : ℝ), 0 < r → ∀ ξ₀ : Metric.GromovBoundary oX,
      ∀ S : Finset (Metric.GromovBoundary oX),
        (∀ ξ ∈ S, Metric.visualDist oX a ξ₀ ξ < r) →
        (∀ ξ ∈ S, ∀ η ∈ S, ξ ≠ η → r ≤ Metric.visualDist oX a ξ η) →
        S.card ≤ D := by
  classical
  let R : ℕ := ⌈20 * δ + 12 + 2 * Real.log 4 / a⌉₊
  obtain ⟨D, hD1, hball⟩ := exists_ball_card_le_of_cocompact X hcoc R
  refine ⟨D, fun r hr ξ₀ S hSball hSsep ↦ ?_⟩
  by_cases hcard : S.card ≤ 1
  · exact hcard.trans hD1
  have hS_ge2 : 2 ≤ S.card := by omega
  obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hr_le_one : r ≤ 1 := by
    have h1 := hSsep ξ₁ hξ₁ ξ₂ hξ₂ hne12
    have h2 : Metric.visualDist oX a ξ₁ ξ₂ ≤ 1 := by
      have hle := (hvis.2.2.2.2.2 ξ₁ ξ₂).2
      rw [one_mul, Metric.visualPremetric_def] at hle
      exact hle.trans (Metric.expNegMulENNReal_le_one ha.le _)
    linarith
  let T : ℝ := -(Real.log r) / a
  have hT_nonneg : 0 ≤ T := by
    have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le hr_le_one
    exact div_nonneg (neg_nonneg.mpr hlog) ha.le
  have hexp_T : Real.exp (-a * T) = r := by
    have : -a * T = Real.log r := by unfold T; field_simp [ha.ne']
    rw [this, Real.exp_log hr]
  let n : ℕ := ⌈T + 4 * δ + 4⌉₊
  have hn_ge : T + 4 * δ + 4 ≤ (n : ℝ) := Nat.le_ceil _
  have hn_le : (n : ℝ) ≤ T + 4 * δ + 5 := by
    have hpos : 0 ≤ T + 4 * δ + 4 := by linarith [hδ.nonneg]
    linarith [Nat.ceil_lt_add_one hpos]
  -- For each `ξ ∈ S`, pick a vertex `w ξ` at distance `n` from `oX` toward `ξ`.
  have hw_ex : ∀ ξ : Metric.GromovBoundary oX,
      ∃ w : V, X.dist oX.toVert w = n ∧
        ENNReal.ofReal ((n : ℝ) - 2 * δ) ≤
          Metric.extGromovProduct oX (.inl oX (.ofVert w)) (.inr oX ξ) := by
    intro ξ
    obtain ⟨u, hu, huξ⟩ := Metric.GromovBoundary.exists_rep ξ
    have hlim : Tendsto (fun k ↦ Metric.extGromovProduct oX (.inl oX (u k)) (.inr oX ξ))
        atTop (𝓝 ⊤) := by
      have hconv : Tendsto (fun k ↦ Metric.GromovCompactification.inl oX (u k))
          atTop (𝓝 (.inr oX ξ)) := by
        rw [← huξ]; exact Metric.tendsto_inl_mk hu
      exact Metric.tendsto_inr_iff.mp hconv
    have hbig : ∀ᶠ k in atTop,
        ENNReal.ofReal ((n : ℝ) + 4 * δ + 2) <
          Metric.extGromovProduct oX (.inl oX (u k)) (.inr oX ξ) := by
      have hnn : 0 ≤ (n : ℝ) + 4 * δ + 2 := by linarith [hδ.nonneg]
      have h := (ENNReal.tendsto_nhds_top_iff_nnreal.mp hlim) ⟨(n : ℝ) + 4 * δ + 2, hnn⟩
      exact h.mono fun k hk ↦ by rwa [ENNReal.ofReal_eq_coe_nnreal hnn]
    obtain ⟨k, hk⟩ := hbig.exists
    have hdist_uk : (n : ℝ) ≤ dist oX (u k) := by
      have hle := Metric.extGromovProduct_inl_le_dist oX (u k) (.inr oX ξ)
      have hlt : ENNReal.ofReal ((n : ℝ) + 4 * δ + 2) < ENNReal.ofReal (dist oX (u k)) :=
        hk.trans_le hle
      have hreal : (n : ℝ) + 4 * δ + 2 < dist oX (u k) :=
        lt_of_not_ge fun h ↦ hlt.not_ge (ENNReal.ofReal_le_ofReal h)
      linarith [hδ.nonneg]
    have hdist_nat : n ≤ X.dist oX.toVert (u k).toVert := by
      have hdist_uk' : (n : ℝ) ≤ (X.dist oX.toVert (u k).toVert : ℝ) := hdist_uk
      exact_mod_cast hdist_uk'
    obtain ⟨w, hdw, _, hgp_wu⟩ :=
      exists_vertex_on_geodesic_of_dist_ge X oX.toVert (u k).toVert hdist_nat
    refine ⟨w, hdw, ?_⟩
    have htri := Metric.min_extGromovProduct_le hδ oX
      (.inl oX (.ofVert w)) (.inl oX (u k)) (.inr oX ξ)
    have h1 : ENNReal.ofReal (n : ℝ) ≤
        Metric.extGromovProduct oX (.inl oX (.ofVert w)) (.inl oX (u k)) := by
      rw [Metric.extGromovProduct_inl_inl]
      exact ENNReal.ofReal_le_ofReal (by rw [hgp_wu])
    have h2 : ENNReal.ofReal (n : ℝ) ≤
        Metric.extGromovProduct oX (.inl oX (u k)) (.inr oX ξ) :=
      (ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])).trans hk.le
    have hmin : ENNReal.ofReal (n : ℝ) ≤
        Metric.extGromovProduct oX (.inl oX (.ofVert w)) (.inr oX ξ) +
          ENNReal.ofReal (2 * δ) :=
      (le_min h1 h2).trans htri
    have hsub : ENNReal.ofReal ((n : ℝ) - 2 * δ) + ENNReal.ofReal (2 * δ) =
        ENNReal.ofReal (n : ℝ) := by
      rw [← ENNReal.ofReal_add (by linarith [hδ.nonneg]) (by linarith [hδ.nonneg])]; ring_nf
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hsub.trans_le hmin)
  choose w hw_dist hw_gp using hw_ex
  -- `w` is injective on `S`.
  have hw_inj : Set.InjOn w S := by
    intro ξ hξ η hη hweq
    by_contra hne
    have hsep := hSsep ξ hξ η hη hne
    have hpre : r ≤ Metric.expNegMulENNReal a (Metric.boundaryGromovProduct oX ξ η) := by
      have hle := (hvis.2.2.2.2.2 ξ η).2
      rw [one_mul, Metric.visualPremetric_def] at hle
      exact hsep.trans hle
    have hgp_le : Metric.boundaryGromovProduct oX ξ η ≤ ENNReal.ofReal T := by
      by_contra hgt
      push Not at hgt
      have hanti : Metric.expNegMulENNReal a (Metric.boundaryGromovProduct oX ξ η) < r := by
        by_cases htop : Metric.boundaryGromovProduct oX ξ η = ⊤
        · rw [htop, Metric.expNegMulENNReal_top]; exact hr
        · rw [Metric.expNegMulENNReal_eq_exp_of_ne_top a htop, ← hexp_T]
          apply Real.exp_lt_exp.mpr
          have hT_lt : T < (Metric.boundaryGromovProduct oX ξ η).toReal := by
            have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hgt
            rwa [ENNReal.toReal_ofReal hT_nonneg] at this
          nlinarith
      linarith
    have htri := Metric.min_extGromovProduct_le hδ oX
      (.inr oX ξ) (.inl oX (.ofVert (w ξ))) (.inr oX η)
    have h1 : ENNReal.ofReal ((n : ℝ) - 2 * δ) ≤
        Metric.extGromovProduct oX (.inr oX ξ) (.inl oX (.ofVert (w ξ))) := by
      rw [Metric.extGromovProduct_comm]; exact hw_gp ξ
    have h2 : ENNReal.ofReal ((n : ℝ) - 2 * δ) ≤
        Metric.extGromovProduct oX (.inl oX (.ofVert (w ξ))) (.inr oX η) := by
      rw [hweq]; exact hw_gp η
    have hmin : ENNReal.ofReal ((n : ℝ) - 2 * δ) ≤
        Metric.boundaryGromovProduct oX ξ η + ENNReal.ofReal (2 * δ) := by
      simpa [Metric.extGromovProduct_inr_inr] using (le_min h1 h2).trans htri
    have hle_T : ENNReal.ofReal ((n : ℝ) - 2 * δ) ≤ ENNReal.ofReal (T + 2 * δ) := by
      have hadd : ENNReal.ofReal T + ENNReal.ofReal (2 * δ) = ENNReal.ofReal (T + 2 * δ) :=
        (ENNReal.ofReal_add hT_nonneg (by linarith [hδ.nonneg])).symm
      exact hmin.trans ((add_le_add hgp_le le_rfl).trans hadd.le)
    have hreal : (n : ℝ) - 2 * δ ≤ T + 2 * δ :=
      (ENNReal.ofReal_le_ofReal_iff (by linarith [hδ.nonneg])).mp hle_T
    linarith
  -- All `w ξ` (`ξ ∈ S`) lie in the graph ball of radius `R` around `w ξ₁`.
  have hw_sub : w '' (S : Set (Metric.GromovBoundary oX)) ⊆ {u : V | X.dist (w ξ₁) u ≤ R} := by
    rintro _ ⟨ξ, hξ, rfl⟩
    have hball_lb : ∀ ζ ∈ S,
        ENNReal.ofReal (T - Real.log 4 / a) ≤ Metric.boundaryGromovProduct oX ξ₀ ζ := by
      intro ζ hζ
      have hlt := hSball ζ hζ
      have h1 := (hvis.2.2.2.2.2 ξ₀ ζ).1
      rw [Metric.visualPremetric_def] at h1
      have hexp_lt : Metric.expNegMulENNReal a (Metric.boundaryGromovProduct oX ξ₀ ζ) < 4 * r := by
        linarith
      by_cases htop : Metric.boundaryGromovProduct oX ξ₀ ζ = ⊤
      · rw [htop]; exact le_top
      · rw [Metric.expNegMulENNReal_eq_exp_of_ne_top a htop] at hexp_lt
        have h4r : 4 * r = Real.exp (-a * (T - Real.log 4 / a)) := by
          have : -a * (T - Real.log 4 / a) = Real.log r + Real.log 4 := by
            unfold T; field_simp [ha.ne']; ring
          rw [this, Real.exp_add, Real.exp_log hr, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
          ring
        rw [h4r] at hexp_lt
        have harg := Real.exp_lt_exp.mp hexp_lt
        have htoReal : T - Real.log 4 / a ≤ (Metric.boundaryGromovProduct oX ξ₀ ζ).toReal := by
          nlinarith
        rw [← ENNReal.ofReal_toReal htop]
        exact ENNReal.ofReal_le_ofReal htoReal
    have hgp_1ξ : ENNReal.ofReal (T - Real.log 4 / a - 2 * δ) ≤
        Metric.extGromovProduct oX (.inr oX ξ₁) (.inr oX ξ) := by
      have htri := Metric.min_extGromovProduct_le hδ oX (.inr oX ξ₁) (.inr oX ξ₀) (.inr oX ξ)
      have h1 : ENNReal.ofReal (T - Real.log 4 / a) ≤
          Metric.extGromovProduct oX (.inr oX ξ₁) (.inr oX ξ₀) := by
        rw [Metric.extGromovProduct_inr_inr, Metric.boundaryGromovProduct_comm]
        exact hball_lb ξ₁ hξ₁
      have h2 : ENNReal.ofReal (T - Real.log 4 / a) ≤
          Metric.extGromovProduct oX (.inr oX ξ₀) (.inr oX ξ) := by
        rw [Metric.extGromovProduct_inr_inr]; exact hball_lb ξ hξ
      have hmin := (le_min h1 h2).trans htri
      by_cases hneg : T - Real.log 4 / a - 2 * δ ≤ 0
      · rw [ENNReal.ofReal_eq_zero.mpr hneg]; exact zero_le
      · push Not at hneg
        have hadd : ENNReal.ofReal (T - Real.log 4 / a - 2 * δ) + ENNReal.ofReal (2 * δ) =
            ENNReal.ofReal (T - Real.log 4 / a) := by
          rw [← ENNReal.ofReal_add hneg.le (by linarith [hδ.nonneg])]; ring_nf
        exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hadd.trans_le hmin)
    have hgp_w1_ξ : ENNReal.ofReal (T - Real.log 4 / a - 4 * δ) ≤
        Metric.extGromovProduct oX (.inl oX (.ofVert (w ξ₁))) (.inr oX ξ) := by
      have htri := Metric.min_extGromovProduct_le hδ oX
        (.inl oX (.ofVert (w ξ₁))) (.inr oX ξ₁) (.inr oX ξ)
      have hlog4 : 0 ≤ Real.log 4 / a := div_nonneg (Real.log_nonneg (by norm_num)) ha.le
      have h1 : ENNReal.ofReal (T - Real.log 4 / a - 2 * δ) ≤
          Metric.extGromovProduct oX (.inl oX (.ofVert (w ξ₁))) (.inr oX ξ₁) :=
        (ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])).trans (hw_gp ξ₁)
      have hmin := (le_min h1 hgp_1ξ).trans htri
      by_cases hneg : T - Real.log 4 / a - 4 * δ ≤ 0
      · rw [ENNReal.ofReal_eq_zero.mpr hneg]; exact zero_le
      · push Not at hneg
        have hadd : ENNReal.ofReal (T - Real.log 4 / a - 4 * δ) + ENNReal.ofReal (2 * δ) =
            ENNReal.ofReal (T - Real.log 4 / a - 2 * δ) := by
          rw [← ENNReal.ofReal_add hneg.le (by linarith [hδ.nonneg])]; ring_nf
        exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hadd.trans_le hmin)
    have hgp_w1_w : ENNReal.ofReal (T - Real.log 4 / a - 6 * δ) ≤
        Metric.extGromovProduct oX (.inl oX (.ofVert (w ξ₁))) (.inl oX (.ofVert (w ξ))) := by
      have htri := Metric.min_extGromovProduct_le hδ oX
        (.inl oX (.ofVert (w ξ₁))) (.inr oX ξ) (.inl oX (.ofVert (w ξ)))
      have hlog4 : 0 ≤ Real.log 4 / a := div_nonneg (Real.log_nonneg (by norm_num)) ha.le
      have h2 : ENNReal.ofReal (T - Real.log 4 / a - 4 * δ) ≤
          Metric.extGromovProduct oX (.inr oX ξ) (.inl oX (.ofVert (w ξ))) := by
        rw [Metric.extGromovProduct_comm]
        exact (ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])).trans (hw_gp ξ)
      have hmin := (le_min hgp_w1_ξ h2).trans htri
      by_cases hneg : T - Real.log 4 / a - 6 * δ ≤ 0
      · rw [ENNReal.ofReal_eq_zero.mpr hneg]; exact zero_le
      · push Not at hneg
        have hadd : ENNReal.ofReal (T - Real.log 4 / a - 6 * δ) + ENNReal.ofReal (2 * δ) =
            ENNReal.ofReal (T - Real.log 4 / a - 4 * δ) := by
          rw [← ENNReal.ofReal_add hneg.le (by linarith [hδ.nonneg])]; ring_nf
        exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (hadd.trans_le hmin)
    rw [Metric.extGromovProduct_inl_inl] at hgp_w1_w
    have hgp_real : T - Real.log 4 / a - 6 * δ ≤
        Metric.gromovProduct oX (.ofVert (w ξ₁)) (.ofVert (w ξ)) := by
      by_cases hneg : T - Real.log 4 / a - 6 * δ ≤ 0
      · exact hneg.trans (Metric.gromovProduct_nonneg _ _ _)
      · push Not at hneg
        exact (ENNReal.ofReal_le_ofReal_iff (Metric.gromovProduct_nonneg _ _ _)).mp hgp_w1_w
    rw [Metric.gromovProduct_eq] at hgp_real
    have hd1 : dist oX (SimpleGraph.WithGraphDist.ofVert (Γ := X) (w ξ₁)) = (n : ℝ) := by
      change (X.dist oX.toVert (w ξ₁) : ℝ) = (n : ℝ); rw [hw_dist ξ₁]
    have hd2 : dist oX (SimpleGraph.WithGraphDist.ofVert (Γ := X) (w ξ)) = (n : ℝ) := by
      change (X.dist oX.toVert (w ξ) : ℝ) = (n : ℝ); rw [hw_dist ξ]
    have hdw12 : (X.dist (w ξ₁) (w ξ) : ℝ) ≤ 20 * δ + 12 + 2 * Real.log 4 / a := by
      change dist (SimpleGraph.WithGraphDist.ofVert (Γ := X) (w ξ₁))
        (SimpleGraph.WithGraphDist.ofVert (Γ := X) (w ξ)) ≤ _
      rw [hd1, hd2] at hgp_real
      rw [mul_div_assoc]
      linarith
    have hR : (X.dist (w ξ₁) (w ξ) : ℝ) ≤ (R : ℝ) := hdw12.trans (Nat.le_ceil _)
    exact_mod_cast hR
  calc S.card = (S.image w).card := (Finset.card_image_of_injOn hw_inj).symm
    _ = ((S.image w : Finset V) : Set V).ncard := (Set.ncard_coe_finset _).symm
    _ = (w '' (S : Set (Metric.GromovBoundary oX))).ncard := by simp
    _ ≤ {u : V | X.dist (w ξ₁) u ≤ R}.ncard :=
        Set.ncard_le_ncard hw_sub (hconn.out.finite_dist_le (w ξ₁) R)
    _ ≤ D := hball (w ξ₁)

private lemma exists_maximal_separated_finset {Z : Type u} [MetricSpace Z] [CompactSpace Z]
    {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset Z, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → r ≤ dist s t) ∧
      ∀ z : Z, ∃ s ∈ S, dist z s < r := by
  classical
  have hcov : (univ : Set Z) ⊆ ⋃ z : Z, Metric.ball z (r / 2) := fun z _ ↦
    mem_iUnion.mpr ⟨z, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun z : Z ↦ Metric.ball z (r / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have hbound : ∀ S : Finset Z, (∀ s ∈ S, ∀ t ∈ S, s ≠ t → r ≤ dist s t) → S.card ≤ F.card := by
    intro S hS
    have hpick : ∀ s ∈ S, ∃ c ∈ F, dist s c < r / 2 := fun s _ ↦ by
      have := hF (mem_univ s)
      simp only [mem_iUnion] at this
      obtain ⟨c, hc, hsc⟩ := this
      exact ⟨c, hc, hsc⟩
    choose f hfF hfd using hpick
    refine Finset.card_le_card_of_injOn (fun s ↦ if h : s ∈ S then f s h else s) ?_ ?_
    · intro s hs
      have hs' : s ∈ S := Finset.mem_coe.mp hs
      simp only [hs', ↓reduceDIte, Finset.mem_coe]
      exact hfF s hs'
    · intro s₁ hs₁ s₂ hs₂ heq
      have hs₁' : s₁ ∈ S := Finset.mem_coe.mp hs₁
      have hs₂' : s₂ ∈ S := Finset.mem_coe.mp hs₂
      simp only [hs₁', hs₂', ↓reduceDIte] at heq
      by_contra hne
      have h1 := hfd s₁ hs₁'
      have h2 := hfd s₂ hs₂'
      rw [← heq] at h2
      have htri := dist_triangle_right s₁ s₂ (f s₁ hs₁')
      have hsep := hS s₁ hs₁' s₂ hs₂' hne
      linarith
  -- Find a maximal `r`-separated finset by induction on `k = F.card - S.card`.
  have haux : ∀ k : ℕ, ∀ S : Finset Z,
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → r ≤ dist s t) → F.card - S.card ≤ k →
      ∃ T : Finset Z, (∀ s ∈ T, ∀ t ∈ T, s ≠ t → r ≤ dist s t) ∧
        ∀ z : Z, ∃ s ∈ T, dist z s < r := by
    intro k
    induction k with
    | zero =>
      intro S hS hle
      refine ⟨S, hS, fun z ↦ ?_⟩
      by_contra hno; push Not at hno
      have hzS : z ∉ S := fun hz ↦ by linarith [hno z hz, dist_self z]
      have hS' : ∀ s ∈ insert z S, ∀ t ∈ insert z S, s ≠ t → r ≤ dist s t := by
        intro s hs t ht hne
        rcases Finset.mem_insert.mp hs with rfl | hs' <;>
          rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact absurd rfl hne
        · exact hno t ht'
        · rw [dist_comm]; exact hno s hs'
        · exact hS s hs' t ht' hne
      have hb := hbound (insert z S) hS'
      rw [Finset.card_insert_of_notMem hzS] at hb
      omega
    | succ k ih =>
      intro S hS hle
      by_cases hcovS : ∀ z : Z, ∃ s ∈ S, dist z s < r
      · exact ⟨S, hS, hcovS⟩
      · push Not at hcovS
        obtain ⟨z, hz⟩ := hcovS
        have hzS : z ∉ S := fun h ↦ by linarith [hz z h, dist_self z]
        have hS' : ∀ s ∈ insert z S, ∀ t ∈ insert z S, s ≠ t → r ≤ dist s t := by
          intro s hs t ht hne
          rcases Finset.mem_insert.mp hs with rfl | hs' <;>
            rcases Finset.mem_insert.mp ht with rfl | ht'
          · exact absurd rfl hne
          · exact hz t ht'
          · rw [dist_comm]; exact hz s hs'
          · exact hS s hs' t ht' hne
        have hcard' : (insert z S).card = S.card + 1 := Finset.card_insert_of_notMem hzS
        exact ih (insert z S) hS' (by omega)
  exact haux F.card ∅ (by simp) (by simp)

private lemma hasCoveringDimLE_of_compact_separated_bound {Z : Type u} [MetricSpace Z]
    [CompactSpace Z] {D : ℕ}
    (hD : ∀ (r : ℝ), 0 < r → ∀ z₀ : Z, ∀ S : Finset Z,
      (∀ s ∈ S, dist z₀ s < r) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → r ≤ dist s t) → S.card ≤ D) :
    HasCoveringDimLE Z D := by
  classical
  intro k U hUo hUcov
  obtain ⟨δ, hδ, hleb⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hUo hUcov.symm.le
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  obtain ⟨S, hSsep, hScov⟩ := exists_maximal_separated_finset (Z := Z) hr
  have hpick : ∀ s : Z, ∃ i : Fin k, Metric.ball s r ⊆ U i := fun s ↦ by
    obtain ⟨i, hi⟩ := hleb s (mem_univ s)
    exact ⟨i, (Metric.ball_subset_ball (by unfold r; linarith)).trans hi⟩
  choose idx hidx using hpick
  let V : Fin k → Set Z := fun i ↦ ⋃ s ∈ S.filter (fun s ↦ idx s = i), Metric.ball s r
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · intro i
    exact isOpen_biUnion fun s _ ↦ Metric.isOpen_ball
  · intro i z hz
    simp only [V, mem_iUnion, Finset.mem_filter] at hz
    obtain ⟨s, ⟨_, rfl⟩, hzs⟩ := hz
    exact hidx s hzs
  · refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨s, hsS, hzs⟩ := hScov z
    refine mem_iUnion.mpr ⟨idx s, ?_⟩
    simp only [V, mem_iUnion, Finset.mem_filter]
    exact ⟨s, ⟨hsS, rfl⟩, hzs⟩
  · intro z
    let Sz : Finset Z := S.filter (fun s ↦ dist z s < r)
    have hSz_card : Sz.card ≤ D :=
      hD r hr z Sz (fun s hs ↦ (Finset.mem_filter.mp hs).2)
        (fun s hs t ht hne ↦ hSsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 hne)
    have hsub : {i : Fin k | z ∈ V i} ⊆ (Sz.image idx : Set (Fin k)) := by
      intro i hi
      simp only [mem_ofPred_eq, V, mem_iUnion, Finset.mem_filter] at hi
      obtain ⟨s, ⟨hsS, rfl⟩, hzs⟩ := hi
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hsS, hzs⟩, rfl⟩)
    calc {i : Fin k | z ∈ V i}.ncard
      _ ≤ (Sz.image idx : Set (Fin k)).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Sz.image idx).card := Set.ncard_coe_finset _
      _ ≤ Sz.card := Finset.card_image_le
      _ ≤ D := hSz_card
      _ ≤ D + 1 := Nat.le_succ D

/-- **Finite Covering Dimension of Gromov Boundaries of Cocompact Hyperbolic Graphs**
(Gromov 1987; Ghys–de la Harpe 1990): for any connected, locally finite, Gromov hyperbolic simple
graph `X` with a cocompact isometric `G`-action and any basepoint `oX : X.WithGraphDist`,
`Metric.GromovBoundary oX` has finite Lebesgue covering dimension. -/
theorem hasFiniteCoveringDim_gromovBoundary_of_cocompact {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) (oX : X.WithGraphDist) :
    HasFiniteCoveringDim (Metric.GromovBoundary oX) := by
  obtain ⟨δ, hδ⟩ :=
    Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X.WithGraphDist)
  have hden : 0 < 2 * δ + 1 := by linarith [hδ.nonneg]
  let a : ℝ := Real.log 2 / (2 * δ + 1)
  have ha : 0 < a := div_pos (Real.log_pos one_lt_two) hden
  have haδ : 2 * a * δ ≤ Real.log 2 := by
    have hmul : a * (2 * δ + 1) = Real.log 2 := div_mul_cancel₀ _ hden.ne'
    nlinarith [hδ.nonneg]
  have hvis := Metric.isVisualMetricWith_visualDist hδ oX ha haδ
  let _ : MetricSpace (Metric.GromovBoundary oX) := Metric.metricSpaceOfVisualDist hδ oX ha haδ
  let _ : ProperSpace X.WithGraphDist := properSpace_withGraphDist X
  have _ : CompactSpace (Metric.GromovBoundary oX) :=
    Metric.compactSpace_gromovBoundary (isRoughlyGeodesicFrom_withGraphDist X oX)
  obtain ⟨D, hD⟩ := exists_separated_card_le_gromovBoundary X hcoc oX hδ ha hvis
  exact ⟨D, hasCoveringDimLE_of_compact_separated_bound (Z := Metric.GromovBoundary oX) hD⟩

end FiniteCoveringDim

/-! ### 2. Nontriviality of the Gromov Boundary via Bi-Infinite Geodesics -/

section BoundaryNontriviality

private lemma exists_geodesic_segment {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Infinite V] (o : V) (N : ℕ) :
    ∃ f : Fin (2 * N + 1) → V,
      ∀ i j : Fin (2 * N + 1), (X.dist (f i) (f j) : ℤ) = |(i : ℤ) - (j : ℤ)| := by
  have hball : ({v : V | X.dist o v ≤ 2 * N}).Finite := hconn.out.finite_dist_le o (2 * N)
  have hne : ({v : V | X.dist o v ≤ 2 * N}ᶜ : Set V).Nonempty := by
    obtain ⟨v, _, hv⟩ := (Set.infinite_univ.sdiff hball).nonempty
    exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hne
  have hge : 2 * N ≤ X.dist o v := by
    simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hv; omega
  obtain ⟨p, hp⟩ := hconn.out.exists_walk_length_eq_dist o v
  refine ⟨fun i ↦ p.getVert i, fun i j ↦ ?_⟩
  wlog hij : (i : ℕ) ≤ (j : ℕ) generalizing i j
  · have h := this j i (by omega)
    rw [SimpleGraph.dist_comm, h, abs_sub_comm]
  have hjp : (j : ℕ) ≤ p.length := by omega
  have hip : (i : ℕ) ≤ p.length := by omega
  have h1 : X.dist o (p.getVert i) ≤ i := by
    have hlen : (p.take i).length = i := by rw [p.take_length, min_eq_left hip]
    simpa [hlen] using SimpleGraph.dist_le (p.take i)
  have h2 : X.dist (p.getVert j) v ≤ p.length - j := by
    have hlen : (p.drop j).length = p.length - j := p.drop_length j
    simpa [hlen] using SimpleGraph.dist_le (p.drop j)
  have h3 : X.dist (p.getVert i) (p.getVert j) ≤ (j : ℕ) - (i : ℕ) := by
    have hlen : ((p.take j).drop i).length = (j : ℕ) - (i : ℕ) := by
      rw [SimpleGraph.Walk.drop_length, p.take_length, min_eq_left hjp]
    have hw_start : (p.take j).getVert i = p.getVert i := by
      rw [p.take_getVert, min_eq_right hij]
    let hwalk : X.Walk (p.getVert i) (p.getVert j) :=
      ((p.take j).drop i).copy hw_start rfl
    have hwalk_len : hwalk.length = (j : ℕ) - (i : ℕ) := by
      dsimp only [hwalk]; rw [SimpleGraph.Walk.length_copy]; exact hlen
    exact (SimpleGraph.dist_le hwalk).trans_eq hwalk_len
  have htri1 := simpleGraph_dist_triangle X o (p.getVert i) (p.getVert j)
  have htri2 := simpleGraph_dist_triangle X o (p.getVert j) v
  have heq_nat : X.dist (p.getVert i) (p.getVert j) = (j : ℕ) - (i : ℕ) := by omega
  rw [heq_nat, abs_sub_comm, abs_of_nonneg (by omega : (0 : ℤ) ≤ (j : ℤ) - (i : ℤ))]
  omega

private lemma exists_biinfinite_geodesic {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Infinite V]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) :
    ∃ γ : ℤ → V, ∀ i j : ℤ, (X.dist (γ i) (γ j) : ℤ) = |i - j| := by
  classical
  let o : V := hconn.out.nonempty.some
  have hseg : ∀ N : ℕ, ∃ f : Fin (2 * N + 1) → V,
      ∀ i j : Fin (2 * N + 1), (X.dist (f i) (f j) : ℤ) = |(i : ℤ) - (j : ℤ)| :=
    exists_geodesic_segment X o
  choose f hf using hseg
  -- Pigeonhole on the finite set of vertex orbits for the midpoints `f N ⟨N, _⟩`.
  obtain ⟨q, hq_inf⟩ := Finite.exists_infinite_fiber
    (fun N : ℕ ↦ Quotient.mk (MulAction.orbitRel G V) (f N ⟨N, by omega⟩))
  let S : Set ℕ := (fun N : ℕ ↦ Quotient.mk (MulAction.orbitRel G V) (f N ⟨N, by omega⟩)) ⁻¹' {q}
  have hS_inf : S.Infinite := Set.infinite_coe_iff.mp hq_inf
  -- Translate each segment `N ∈ S` so its midpoint is `q.out`.
  have hg_ex : ∀ N : ℕ, ∃ h : ℤ → V,
      N ∈ S → h 0 = q.out ∧
        ∀ i j : ℤ, |i| ≤ N → |j| ≤ N → (X.dist (h i) (h j) : ℤ) = |i - j| := by
    intro N
    by_cases hN : N ∈ S
    · obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq q |>.trans (Set.mem_preimage.mp hN).symm)
      have hmid : g • f N ⟨N, by omega⟩ = q.out := hg
      refine ⟨fun z ↦ if hz : |z| ≤ N then
          g • f N ⟨(z + N).toNat, by have := abs_le.mp hz; omega⟩ else q.out, fun _ ↦ ⟨?_, ?_⟩⟩
      · simp only [abs_zero, Nat.cast_nonneg, ↓reduceDIte, zero_add, Int.toNat_natCast]
        exact hmid
      · intro i j hi hj
        have hi_le := abs_le.mp hi
        have hj_le := abs_le.mp hj
        simp only [hi, hj, ↓reduceDIte, SimpleGraph.dist_smul]
        rw [hf N ⟨(i + N).toNat, by omega⟩ ⟨(j + N).toNat, by omega⟩]
        have hi' : ((i + N).toNat : ℤ) = i + N := Int.toNat_of_nonneg (by omega)
        have hj' : ((j + N).toNat : ℤ) = j + N := Int.toNat_of_nonneg (by omega)
        simp only [hi', hj']
        ring_nf
    · exact ⟨fun _ ↦ q.out, fun h ↦ absurd h hN⟩
  choose h hh using hg_ex
  -- Recursive König extraction of nested infinite subsets `T k ⊆ S` agreeing on `[-k, k]`.
  let State (k : ℕ) :=
    { p : (Fin (2 * k + 1) → V) × Set ℕ //
      p.2 ⊆ S ∧ p.2.Infinite ∧ (∀ N ∈ p.2, k ≤ N) ∧
      ∀ N ∈ p.2, ∀ i : Fin (2 * k + 1), h N ((i : ℤ) - k) = p.1 i }
  have hstep_ex : ∀ k : ℕ, ∀ st : State k,
      ∃ st' : State (k + 1), st'.1.2 ⊆ st.1.2 := by
    intro k st
    let T' : Set ℕ := st.1.2 \ Finset.range (k + 1)
    have hT'_inf : T'.Infinite := st.2.2.1.sdiff (Finset.finite_toSet _)
    have hT'_sub : T' ⊆ st.1.2 := Set.sdiff_subset
    have hT'_ge : ∀ N ∈ T', k + 1 ≤ N := fun N hN ↦ by
      have hnot : N ∉ Finset.range (k + 1) := hN.2
      rw [Finset.mem_range] at hnot; omega
    let B : Finset V := (hconn.out.finite_dist_le q.out (k + 1)).toFinset
    have hmemB : ∀ N ∈ T', ∀ i : Fin (2 * (k + 1) + 1), h N ((i : ℤ) - (k + 1)) ∈ B := by
      intro N hN i
      have hNS : N ∈ S := st.2.1 (hT'_sub hN)
      have hNk : k + 1 ≤ N := hT'_ge N hN
      obtain ⟨h0, hdist⟩ := hh N hNS
      have hidx_abs : |(i : ℤ) - ((k + 1 : ℕ) : ℤ)| ≤ (N : ℤ) := by
        rw [abs_le]; omega
      have hdi : (X.dist q.out (h N ((i : ℤ) - (k + 1))) : ℤ) =
          |(0 : ℤ) - ((i : ℤ) - (k + 1))| := by
        rw [← h0]; exact hdist 0 ((i : ℤ) - (k + 1)) (by simp) (by simpa using hidx_abs)
      refine (hconn.out.finite_dist_le q.out (k + 1)).mem_toFinset.mpr ?_
      change X.dist q.out (h N ((i : ℤ) - (k + 1))) ≤ k + 1
      have habs_le : |(0 : ℤ) - ((i : ℤ) - (k + 1))| ≤ (k + 1 : ℤ) := by
        rw [abs_le]; omega
      omega
    let _ : Infinite T' := Set.infinite_coe_iff.mpr hT'_inf
    let encode : T' → (Fin (2 * (k + 1) + 1) → B) :=
      fun N i ↦ ⟨h N.1 ((i : ℤ) - (k + 1)), hmemB N.1 N.2 i⟩
    obtain ⟨segB, hseg_inf⟩ := Finite.exists_infinite_fiber encode
    let Tnext : Set ℕ := Subtype.val '' (encode ⁻¹' {segB})
    have hTnext_inf : Tnext.Infinite :=
      (Set.infinite_coe_iff.mp hseg_inf).image (Subtype.val_injective.injOn)
    refine ⟨⟨(fun i ↦ (segB i).1, Tnext), ?_, hTnext_inf, ?_, ?_⟩, ?_⟩
    · rintro N ⟨⟨N', hN'⟩, _, rfl⟩; exact st.2.1 (hT'_sub hN')
    · rintro N ⟨⟨N', hN'⟩, _, rfl⟩; exact hT'_ge N' hN'
    · rintro N ⟨⟨N', hN'⟩, hfib, rfl⟩ i
      have heq : encode ⟨N', hN'⟩ = segB := hfib
      exact congrArg (fun fn : Fin (2 * (k + 1) + 1) → B ↦ (fn i).1) heq
    · rintro N ⟨⟨N', hN'⟩, _, rfl⟩; exact hT'_sub hN'
  let base : State 0 :=
    ⟨(fun _ ↦ q.out, S), Subset.rfl, hS_inf, fun _ _ ↦ Nat.zero_le _, fun N hN i ↦ by
      have hi0 : (i : ℕ) = 0 := by omega
      simp only [hi0, Nat.cast_zero, sub_zero]
      exact (hh N hN).1⟩
  let seq : ∀ k : ℕ, State k := fun k ↦ Nat.rec base (fun n st ↦ (hstep_ex n st).choose) k
  have hnest : ∀ k : ℕ, (seq (k + 1)).1.2 ⊆ (seq k).1.2 := fun k ↦
    (hstep_ex k (seq k)).choose_spec
  have hnest_le : ∀ {a b : ℕ}, a ≤ b → (seq b).1.2 ⊆ (seq a).1.2 := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step m _ ih => exact (hnest m).trans ih
  let γ : ℤ → V := fun z ↦ (seq z.natAbs).1.1 ⟨(z + z.natAbs).toNat, by omega⟩
  refine ⟨γ, fun i j ↦ ?_⟩
  let M : ℕ := max i.natAbs j.natAbs
  obtain ⟨N, hNM⟩ := (seq M).2.2.1.nonempty
  have hNi : N ∈ (seq i.natAbs).1.2 := hnest_le (le_max_left _ _) hNM
  have hNj : N ∈ (seq j.natAbs).1.2 := hnest_le (le_max_right _ _) hNM
  have hγi : h N i = γ i := by
    have hidx : ((((⟨(i + i.natAbs).toNat, by omega⟩ : Fin (2 * i.natAbs + 1)) : ℕ) : ℤ) -
        (i.natAbs : ℤ)) = i := by
      have hnn : 0 ≤ i + (i.natAbs : ℤ) := by omega
      dsimp only
      rw [Int.toNat_of_nonneg hnn]; ring
    have heq := (seq i.natAbs).2.2.2.2 N hNi ⟨(i + i.natAbs).toNat, by omega⟩
    rw [hidx] at heq
    exact heq
  have hγj : h N j = γ j := by
    have hidx : ((((⟨(j + j.natAbs).toNat, by omega⟩ : Fin (2 * j.natAbs + 1)) : ℕ) : ℤ) -
        (j.natAbs : ℤ)) = j := by
      have hnn : 0 ≤ j + (j.natAbs : ℤ) := by omega
      dsimp only
      rw [Int.toNat_of_nonneg hnn]; ring
    have heq := (seq j.natAbs).2.2.2.2 N hNj ⟨(j + j.natAbs).toNat, by omega⟩
    rw [hidx] at heq
    exact heq
  have hNS : N ∈ S := (seq M).2.1 hNM
  have hNM_le : M ≤ N := (seq M).2.2.2.1 N hNM
  have hiN : |i| ≤ (N : ℤ) := by rw [abs_le]; omega
  have hjN : |j| ≤ (N : ℤ) := by rw [abs_le]; omega
  rw [← hγi, ← hγj]
  exact (hh N hNS).2 i j hiN hjN

/-- **Nontriviality of the Gromov Boundary of Infinite Cocompact Hyperbolic Graphs**: every
infinite, connected, locally finite, Gromov hyperbolic simple graph with a cocompact isometric
group action contains a bi-infinite geodesic and therefore has at least two distinct boundary
points. -/
theorem nontrivial_gromovBoundary_of_infinite_cocompact {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Infinite V]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    {G : Type v} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (hcoc : Finite (MulAction.orbitRel.Quotient G V)) (oX : X.WithGraphDist) :
    Nontrivial (Metric.GromovBoundary oX) := by
  obtain ⟨γ, hγ⟩ := exists_biinfinite_geodesic X hcoc
  let o₀ : X.WithGraphDist := .ofVert (γ 0)
  let uPos : ℕ → X.WithGraphDist := fun n ↦ .ofVert (γ n)
  let uNeg : ℕ → X.WithGraphDist := fun n ↦ .ofVert (γ (-n))
  have hgp_pos : ∀ m n : ℕ, Metric.gromovProduct o₀ (uPos m) (uPos n) = (min m n : ℝ) := by
    intro m n
    rw [Metric.gromovProduct_eq]
    have h1 : (X.dist (γ 0) (γ m) : ℤ) = |(0 : ℤ) - m| := hγ 0 m
    have h2 : (X.dist (γ 0) (γ n) : ℤ) = |(0 : ℤ) - n| := hγ 0 n
    have h3 : (X.dist (γ m) (γ n) : ℤ) = |(m : ℤ) - n| := hγ m n
    change ((X.dist (γ 0) (γ m) : ℝ) + (X.dist (γ 0) (γ n) : ℝ) -
      (X.dist (γ m) (γ n) : ℝ)) / 2 = (min m n : ℝ)
    have h1' : (X.dist (γ 0) (γ m) : ℝ) = (m : ℝ) := by
      have : (X.dist (γ 0) (γ m) : ℤ) = (m : ℤ) := by rw [h1]; simp
      exact_mod_cast this
    have h2' : (X.dist (γ 0) (γ n) : ℝ) = (n : ℝ) := by
      have : (X.dist (γ 0) (γ n) : ℤ) = (n : ℤ) := by rw [h2]; simp
      exact_mod_cast this
    rw [h1', h2']
    rcases le_total m n with hmn | hnm
    · have h3' : (X.dist (γ m) (γ n) : ℝ) = (n : ℝ) - (m : ℝ) := by
        have : (X.dist (γ m) (γ n) : ℤ) = (n : ℤ) - (m : ℤ) := by
          rw [h3, abs_sub_comm, abs_of_nonneg (by omega)]
        exact_mod_cast this
      rw [h3', min_eq_left (Nat.cast_le.mpr hmn)]; ring
    · have h3' : (X.dist (γ m) (γ n) : ℝ) = (m : ℝ) - (n : ℝ) := by
        have : (X.dist (γ m) (γ n) : ℤ) = (m : ℤ) - (n : ℤ) := by
          rw [h3, abs_of_nonneg (by omega)]
        exact_mod_cast this
      rw [h3', min_eq_right (Nat.cast_le.mpr hnm)]; ring
  have hgp_neg : ∀ m n : ℕ, Metric.gromovProduct o₀ (uNeg m) (uNeg n) = (min m n : ℝ) := by
    intro m n
    rw [Metric.gromovProduct_eq]
    have h1 : (X.dist (γ 0) (γ (-m)) : ℤ) = |(0 : ℤ) - (-m)| := hγ 0 (-m)
    have h2 : (X.dist (γ 0) (γ (-n)) : ℤ) = |(0 : ℤ) - (-n)| := hγ 0 (-n)
    have h3 : (X.dist (γ (-m)) (γ (-n)) : ℤ) = |(-(m : ℤ)) - (-n)| := hγ (-m) (-n)
    change ((X.dist (γ 0) (γ (-m)) : ℝ) + (X.dist (γ 0) (γ (-n)) : ℝ) -
      (X.dist (γ (-m)) (γ (-n)) : ℝ)) / 2 = (min m n : ℝ)
    have h1' : (X.dist (γ 0) (γ (-m)) : ℝ) = (m : ℝ) := by
      have : (X.dist (γ 0) (γ (-m)) : ℤ) = (m : ℤ) := by rw [h1]; simp
      exact_mod_cast this
    have h2' : (X.dist (γ 0) (γ (-n)) : ℝ) = (n : ℝ) := by
      have : (X.dist (γ 0) (γ (-n)) : ℤ) = (n : ℤ) := by rw [h2]; simp
      exact_mod_cast this
    rw [h1', h2']
    rcases le_total m n with hmn | hnm
    · have h3' : (X.dist (γ (-m)) (γ (-n)) : ℝ) = (n : ℝ) - (m : ℝ) := by
        have : (X.dist (γ (-m)) (γ (-n)) : ℤ) = (n : ℤ) - (m : ℤ) := by
          rw [h3]; simp only [sub_neg_eq_add]; rw [abs_of_nonneg (by omega)]; ring
        exact_mod_cast this
      rw [h3', min_eq_left (Nat.cast_le.mpr hmn)]; ring
    · have h3' : (X.dist (γ (-m)) (γ (-n)) : ℝ) = (m : ℝ) - (n : ℝ) := by
        have : (X.dist (γ (-m)) (γ (-n)) : ℤ) = (m : ℤ) - (n : ℤ) := by
          rw [h3]; simp only [sub_neg_eq_add]
          rw [show (-(m : ℤ) + n) = -((m : ℤ) - n) by ring, abs_neg, abs_of_nonneg (by omega)]
        exact_mod_cast this
      rw [h3', min_eq_right (Nat.cast_le.mpr hnm)]; ring
  have hgp_pn : ∀ m n : ℕ, Metric.gromovProduct o₀ (uPos m) (uNeg n) = 0 := by
    intro m n
    rw [Metric.gromovProduct_eq]
    have h1 : (X.dist (γ 0) (γ m) : ℤ) = (m : ℤ) := by rw [hγ 0 m]; simp
    have h2 : (X.dist (γ 0) (γ (-n)) : ℤ) = (n : ℤ) := by rw [hγ 0 (-n)]; simp
    have h3 : (X.dist (γ m) (γ (-n)) : ℤ) = (m : ℤ) + n := by
      rw [hγ m (-n), sub_neg_eq_add, abs_of_nonneg (by omega)]
    change ((X.dist (γ 0) (γ m) : ℝ) + (X.dist (γ 0) (γ (-n)) : ℝ) -
      (X.dist (γ m) (γ (-n)) : ℝ)) / 2 = 0
    have h1' : (X.dist (γ 0) (γ m) : ℝ) = (m : ℝ) := by exact_mod_cast h1
    have h2' : (X.dist (γ 0) (γ (-n)) : ℝ) = (n : ℝ) := by exact_mod_cast h2
    have h3' : (X.dist (γ m) (γ (-n)) : ℝ) = (m : ℝ) + (n : ℝ) := by exact_mod_cast h3
    rw [h1', h2', h3']; ring
  have huPos : Metric.IsGromovSeq o₀ uPos := fun M ↦
    ⟨⌈max M 0⌉₊ + 1, fun m hm n hn ↦ by
      rw [hgp_pos m n]
      have h1 : M < (m : ℝ) := lt_of_le_of_lt ((le_max_left M 0).trans (Nat.le_ceil _))
        (by exact_mod_cast Nat.lt_of_succ_le hm)
      have h2 : M < (n : ℝ) := lt_of_le_of_lt ((le_max_left M 0).trans (Nat.le_ceil _))
        (by exact_mod_cast Nat.lt_of_succ_le hn)
      exact (lt_min h1 h2).le⟩
  have huNeg : Metric.IsGromovSeq o₀ uNeg := fun M ↦
    ⟨⌈max M 0⌉₊ + 1, fun m hm n hn ↦ by
      rw [hgp_neg m n]
      have h1 : M < (m : ℝ) := lt_of_le_of_lt ((le_max_left M 0).trans (Nat.le_ceil _))
        (by exact_mod_cast Nat.lt_of_succ_le hm)
      have h2 : M < (n : ℝ) := lt_of_le_of_lt ((le_max_left M 0).trans (Nat.le_ceil _))
        (by exact_mod_cast Nat.lt_of_succ_le hn)
      exact (lt_min h1 h2).le⟩
  have hne : Metric.GromovBoundary.mk uPos huPos ≠ Metric.GromovBoundary.mk uNeg huNeg := by
    intro heq
    have hequiv := (Metric.GromovBoundary.mk_eq_mk_iff huPos huNeg).mp heq
    obtain ⟨N, hN⟩ := hequiv 1
    have h0 := hN N le_rfl N le_rfl
    rw [hgp_pn N N] at h0
    linarith
  have _ : Nontrivial (Metric.GromovBoundary o₀) := ⟨⟨_, _, hne⟩⟩
  exact (Metric.gromovBoundaryChangeBasepoint o₀ oX).injective.nontrivial

/-- In covering dimension $0$, any nontrivial Hausdorff space has nontrivial degree-$0$ reduced
Alexander–Spanier cohomology (obtained by retracting continuously onto `Bool`). -/
theorem nontrivial_reducedASCohomology_zero_of_hasCoveringDimLE_zero
    {Z : Type u} [TopologicalSpace Z] [T2Space Z] [Nontrivial Z]
    (hdim : HasCoveringDimLE Z 0) :
    Nontrivial (ReducedASCohomology Z 0) := by
  classical
  obtain ⟨z₁, z₂, hne⟩ := exists_pair_ne Z
  let U : Fin 2 → Set Z := ![({z₂}ᶜ : Set Z), ({z₁}ᶜ : Set Z)]
  have hUo : ∀ i : Fin 2, IsOpen (U i) := by
    intro i; fin_cases i
    · exact isClosed_singleton.isOpen_compl
    · exact isClosed_singleton.isOpen_compl
  have hUcov : (⋃ i : Fin 2, U i) = univ := by
    refine eq_univ_of_forall fun z ↦ mem_iUnion.mpr ?_
    by_cases hz : z = z₂
    · exact ⟨1, by simp [U, hz, hne.symm]⟩
    · exact ⟨0, by simp [U, hz]⟩
  obtain ⟨V, hVo, hVsub, hVcov, hVcard⟩ := hdim 2 U hUo hUcov
  have hdisj : Disjoint (V 0) (V 1) := by
    rw [Set.disjoint_left]
    intro z hz0 hz1
    have hpair : ({(0 : Fin 2), (1 : Fin 2)} : Set (Fin 2)) ⊆ {i : Fin 2 | z ∈ V i} := by
      intro i hi; rcases hi with rfl | rfl <;> assumption
    have h2 : 2 ≤ {i : Fin 2 | z ∈ V i}.ncard :=
      calc 2 = ({(0 : Fin 2), (1 : Fin 2)} : Set (Fin 2)).ncard :=
            (Set.ncard_pair (by decide)).symm
        _ ≤ {i : Fin 2 | z ∈ V i}.ncard := Set.ncard_le_ncard hpair (Set.toFinite _)
    have h1 := hVcard z
    omega
  have hz₁ : z₁ ∈ V 0 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov ▸ mem_univ z₁)
    fin_cases i
    · exact hi
    · exfalso; exact (hVsub 1 hi) rfl
  have hz₂ : z₂ ∈ V 1 := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov ▸ mem_univ z₂)
    fin_cases i
    · exfalso; exact (hVsub 0 hi) rfl
    · exact hi
  let rFun : Z → Bool := fun z ↦ decide (z ∈ V 0)
  have hr_cont : Continuous rFun := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have heq : rFun ⁻¹' {false} = V 1 := by
        ext z; simp only [mem_preimage, mem_singleton_iff, rFun, decide_eq_false_iff_not]
        constructor
        · intro hz0
          obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov ▸ mem_univ z)
          fin_cases i
          · exact absurd hi hz0
          · exact hi
        · intro hz1 hz0; exact Set.disjoint_left.mp hdisj hz0 hz1
      rw [heq]; exact hVo 1
    · have heq : rFun ⁻¹' {true} = V 0 := by
        ext z; simp [rFun]
      rw [heq]; exact hVo 0
  let sFun : Bool → Z := fun b ↦ if b then z₁ else z₂
  have hs_cont : Continuous sFun := continuous_of_discreteTopology
  have hrs : ∀ b : Bool, rFun (sFun b) = b := by
    intro b; cases b
    · simp only [sFun, Bool.false_eq_true, ↓reduceIte, rFun, decide_eq_false_iff_not]
      intro hz0; exact Set.disjoint_left.mp hdisj hz0 hz₂
    · simp only [sFun, ↓reduceIte, rFun, decide_eq_true_eq]; exact hz₁
  have _ : Nontrivial (ReducedASCohomology Bool 0) := nontrivial_reducedASCohomology_bool_zero
  exact (reducedASCohomologyMap_injective_of_retraction
    (ι := ⟨sFun, hs_cont⟩) (r := ⟨rFun, hr_cont⟩) (ContinuousMap.ext hrs) 0).nontrivial

end BoundaryNontriviality

end PaperLib
