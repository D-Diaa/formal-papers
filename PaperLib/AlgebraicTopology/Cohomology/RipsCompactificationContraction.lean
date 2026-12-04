module

public import PaperLib.AlgebraicTopology.Cohomology.GromovBoundaryCohomology
public import PaperLib.AlgebraicTopology.Cohomology.RipsFloydProjection
public import PaperLib.AlgebraicTopology.SimplicialComplex.RipsRetraction

/-!
# Explicit Floyd-Metric $\mathcal{Z}$-Set Contraction of Rips Compactifications

This module constructs an explicit global $\mathcal{Z}$-set contraction of the Gromov
compactification `Metric.GromovCompactification oR` of the Vietoris–Rips complex `X.ripsComplex d`
for any connected, locally finite, Gromov hyperbolic simple graph `X` and all sufficiently large
scale thresholds `d ≥ d₀ ≥ 1` (Bestvina–Mess 1991, *J. Amer. Math. Soc.* 4(3), 469–481,
Theorem 1.2).

## Main declarations

- `PaperLib.exists_zSetContraction_gromovCompactification_ripsComplex`: explicit continuous
  $\mathcal{Z}$-set contraction homotopy `H` on `Metric.GromovCompactification oR` pushing the
  entire compactification into `Set.range (Metric.GromovCompactification.inl oR)` for all `t > 0`
  and to `Metric.GromovCompactification.inl oR oR` at `t = 1`.
- `PaperLib.exists_contractibleSpace_gromovCompactification_ripsComplex`: contractibility of
  `Metric.GromovCompactification oR` for all `d ≥ d₀ ≥ 1` and all `oR`.

## References

- Bestvina–Mess (1991), *The boundary of negatively curved groups*, *J. Amer. Math. Soc.* 4(3),
  469–481, Theorem 1.2.
-/

public section

open Filter Set Topology Metric TauCeti TauCeti.SetLike
open scoped unitInterval

namespace PaperLib

universe u

section RipsCompactificationContraction

/-- The quasi-isometric vertex inclusion `X.WithGraphDist → (X.ripsComplex d).SimplicialMetric`
induces a homeomorphism `GromovBoundary oR ≃ₜ GromovBoundary oX`. -/
private noncomputable def ripsBoundaryToGraph {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] {d : ℕ} (hd : 1 ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (o : V) (oR : (X.ripsComplex d).SimplicialMetric) :
    Metric.GromovBoundary oR ≃ₜ
      Metric.GromovBoundary (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) :=
  (Metric.gromovBoundaryHomeomorph (SimpleGraph.isQuasiIsometry_withGraphDist_ripsComplex X hd)
    (.ofVert o) oR).symm

/-- Neighborhoods of `inr oR ξ₀` in `GromovCompactification oR` map to points whose vertex supports
and boundary projections have arbitrarily large extended Gromov product with `e ξ₀` in `X`. -/
private lemma extGromovProduct_vertex_to_graph_large {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] {d : ℕ} (hd : 1 ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic X.WithGraphDist]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (o : V) (oR : (X.ripsComplex d).SimplicialMetric)
    (ξ₀ : Metric.GromovBoundary oR) :
    ∀ L : ℝ, ∀ᶠ z in 𝓝 (Metric.GromovCompactification.inr oR ξ₀),
      (∀ x : (X.ripsComplex d).SimplicialMetric,
        z = .inl oR x → ∀ v ∈ x.toRealization.1.support,
          ENNReal.ofReal L < Metric.extGromovProduct
            (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
            (.inl _ (.ofVert v)) (.inr _ (ripsBoundaryToGraph X hd o oR ξ₀))) ∧
      (∀ ξ : Metric.GromovBoundary oR,
        z = .inr oR ξ →
          ENNReal.ofReal L < Metric.extGromovProduct
            (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
            (.inr _ (ripsBoundaryToGraph X hd o oR ξ))
            (.inr _ (ripsBoundaryToGraph X hd o oR ξ₀))) := by
  intro L
  let oX : X.WithGraphDist := .ofVert o
  let R := X.ripsComplex d
  let e := ripsBoundaryToGraph X hd o oR
  let ι : X.WithGraphDist → R.SimplicialMetric :=
    fun w ↦ AbstractSimplicialComplex.SimplicialMetric.vertex R w.toVert
  have hιQI : Metric.IsQuasiIsometry (d : ℝ) 3 ι :=
    SimpleGraph.isQuasiIsometry_withGraphDist_ripsComplex X hd
  let _ : Metric.IsUnitGeodesicSpace X.WithGraphDist := instIsUnitGeodesicSpace_withGraphDist X
  obtain ⟨δR, hδR⟩ :=
    Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := R.SimplicialMetric)
  obtain ⟨δX, hδX⟩ :=
    Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X.WithGraphDist)
  let g : R.SimplicialMetric → X.WithGraphDist :=
    fun x ↦ SimpleGraph.WithGraphDist.ofVert (R.toWithGraphDist x).toVert
  have hg_vert : ∀ w : X.WithGraphDist, g (ι w) = w := fun w ↦ by
    simp only [g, ι, AbstractSimplicialComplex.toWithGraphDist_vertex,
      SimpleGraph.WithGraphDist.toVert_ofVert, SimpleGraph.WithGraphDist.ofVert_toVert]
  have hdist_ιg : ∀ x : R.SimplicialMetric, dist (ι (g x)) x ≤ 1 := fun x ↦ by
    rw [dist_comm]
    exact AbstractSimplicialComplex.dist_vertex_toWithGraphDist_le_one R x
  have hgQI : Metric.IsQuasiIsometry (d : ℝ) (3 + 5 * (d : ℝ)) g := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    refine ⟨⟨hd1, by positivity, fun x y ↦ ?_⟩,
      fun w ↦ ⟨ι w, by rw [hg_vert, dist_self]; positivity⟩⟩
    have h1 := hιQI.isQuasiIsometricEmbedding.dist_le (g x) (g y)
    have h2 := hιQI.isQuasiIsometricEmbedding.le_dist (g x) (g y)
    have hx := hdist_ιg x; have hy := hdist_ιg y
    have htri1 : dist (ι (g x)) (ι (g y)) ≤ dist x y + 2 := by
      have := dist_triangle4 (ι (g x)) x y (ι (g y))
      rw [dist_comm y (ι (g y))] at this; linarith
    have htri2 : dist x y ≤ dist (ι (g x)) (ι (g y)) + 2 := by
      have := dist_triangle4 x (ι (g x)) (ι (g y)) y
      rw [dist_comm x (ι (g x))] at this; linarith
    constructor
    · have hmul : dist x y - 5 ≤ (d : ℝ) * dist (g x) (g y) := by linarith
      have hdiv := div_le_div_of_nonneg_right hmul hd_pos.le
      rw [mul_div_cancel_left₀ _ hd_pos.ne'] at hdiv
      have h5 : (5 : ℝ) / (d : ℝ) ≤ 5 :=
        div_le_self (by norm_num) hd1
      have hsplit : (dist x y - 5) / (d : ℝ) = (d : ℝ)⁻¹ * dist x y - 5 / (d : ℝ) := by
        rw [sub_div, div_eq_inv_mul]
      linarith
    · have h3 : (d : ℝ)⁻¹ * dist (g x) (g y) ≤ dist x y + 5 := by linarith
      have hmul := mul_le_mul_of_nonneg_left h3 hd_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
      linarith
  have hg_bdry : ∀ ξ : Metric.GromovBoundary oR,
      Metric.gromovBoundaryMap hgQI.isQuasiIsometricEmbedding oR oX ξ = e ξ := by
    intro ξ
    have hcomp := Metric.gromovBoundaryMap_comp_eq_id
      hιQI.isQuasiIsometricEmbedding hgQI.isQuasiIsometricEmbedding oX oR (K := 0) (by
        intro w; rw [hg_vert, dist_self])
    have he_inv : Metric.gromovBoundaryMap hιQI.isQuasiIsometricEmbedding oX oR (e ξ) = ξ :=
      (Metric.gromovBoundaryHomeomorph hιQI oX oR).apply_symm_apply ξ
    have hfun := congrFun hcomp (e ξ)
    simp only [Function.comp_apply, id_eq, he_inv] at hfun
    exact hfun
  obtain ⟨Ag, Bg, hAg, hBg, hlin_g⟩ :=
    hgQI.isQuasiIsometricEmbedding.exists_gromovProduct_linear_lower_bound_at oR oX
  let M : ℝ := max 0 (Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2)) + 2 * δR + 4
  have hnbhd : Metric.gromovNbhd oR ξ₀ M ∈ 𝓝 (Metric.GromovCompactification.inr oR ξ₀) :=
    Metric.gromovNbhd_mem_nhds oR ξ₀ M
  obtain ⟨u, hu, huξ⟩ := Metric.GromovBoundary.exists_rep ξ₀
  have hgu_rep : Metric.GromovCompactification.IsRep oX (.inr oX (e ξ₀)) (g ∘ u) := by
    refine ⟨hgQI.isQuasiIsometricEmbedding.isGromovSeq_comp oR oX hu, ?_⟩
    rw [← hg_bdry ξ₀, ← huξ]
    exact (Metric.gromovBoundaryMap_mk hgQI.isQuasiIsometricEmbedding oR oX hu).symm
  filter_upwards [hnbhd] with z hz
  rw [Metric.mem_gromovNbhd_iff] at hz
  constructor
  · intro x hzx v hv
    subst hzx
    have hdist_xv : dist x (ι (.ofVert v)) ≤ 1 :=
      AbstractSimplicialComplex.dist_vertex_le_of_mem_support R x hv
    have hgp_v : ENNReal.ofReal (M - 1) <
        Metric.extGromovProduct oR (.inl oR (ι (.ofVert v))) (.inr oR ξ₀) := by
      have hle := Metric.extGromovProduct_inl_le_add_dist oR x (ι (.ofVert v)) (.inr oR ξ₀)
      have hadd : ENNReal.ofReal (M - 1) + ENNReal.ofReal 1 = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_add (by
          unfold M; linarith [hδR.nonneg,
            le_max_left (0 : ℝ) (Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2))]) zero_le_one]
        ring_nf
      have hlt : ENNReal.ofReal (M - 1) + ENNReal.ofReal 1 <
          Metric.extGromovProduct oR (.inl oR (ι (.ofVert v))) (.inr oR ξ₀) + ENNReal.ofReal 1 := by
        rw [hadd]
        exact hz.trans_le (hle.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hdist_xv)))
      exact lt_of_add_lt_add_right hlt
    have hseq : Metric.extGromovProduct oR (.inl oR (ι (.ofVert v))) (.inr oR ξ₀) ≤
        Metric.seqPairLiminf oR (fun _ ↦ ι (.ofVert v)) u + ENNReal.ofReal (2 * δR) := by
      rw [← huξ]
      exact (Metric.extGromovProduct_inl_inr_le_seqPairLiminf_add hδR (ι (.ofVert v)) hu).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith [hδR.nonneg])))
    have hlim : ENNReal.ofReal (M - 1 - 2 * δR) <
        Metric.seqPairLiminf oR (fun _ ↦ ι (.ofVert v)) u := by
      have hpos_m : 0 ≤ M - 1 - 2 * δR := by
        unfold M; linarith [hδR.nonneg, le_max_left (0 : ℝ) (Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2))]
      have hadd2 : ENNReal.ofReal (M - 1 - 2 * δR) + ENNReal.ofReal (2 * δR) =
          ENNReal.ofReal (M - 1) := by
        rw [← ENNReal.ofReal_add hpos_m (by linarith [hδR.nonneg])]; ring_nf
      have hlt : ENNReal.ofReal (M - 1 - 2 * δR) + ENNReal.ofReal (2 * δR) <
          Metric.seqPairLiminf oR (fun _ ↦ ι (.ofVert v)) u + ENNReal.ofReal (2 * δR) := by
        rw [hadd2]; exact hgp_v.trans_le hseq
      exact lt_of_add_lt_add_right hlt
    rw [Metric.seqPairLiminf_def, lt_iSup_iff] at hlim
    obtain ⟨N, hN⟩ := hlim
    have hle_liminf : ENNReal.ofReal (max L 0 + 1) ≤
        Metric.seqPairLiminf oX (fun _ ↦ .ofVert v) (g ∘ u) := by
      refine le_iSup_of_le N (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun n ↦ le_iInf fun hn ↦ ?_)
      have hlt_n : ENNReal.ofReal (M - 1 - 2 * δR) <
          ENNReal.ofReal (Metric.gromovProduct oR (ι (.ofVert v)) (u n)) :=
        hN.trans_le (iInf_le_of_le N (iInf_le_of_le le_rfl (iInf_le_of_le n (iInf_le _ hn))))
      have hreal : M - 1 - 2 * δR < Metric.gromovProduct oR (ι (.ofVert v)) (u n) :=
        lt_of_not_ge fun hle ↦ hlt_n.not_ge (ENNReal.ofReal_le_ofReal hle)
      have hlb := hlin_g (ι (.ofVert v)) (u n)
      rw [hg_vert] at hlb
      refine ENNReal.ofReal_le_ofReal ?_
      have hM_ge : Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2) ≤ M - 1 - 2 * δR := by
        unfold M; linarith [le_max_right (0 : ℝ) (Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2))]
      have hmul : max L 0 + Bg + 2 * δX + 2 ≤
          Ag * Metric.gromovProduct oR (ι (.ofVert v)) (u n) := by
        have h1 : Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2) ≤
            Metric.gromovProduct oR (ι (.ofVert v)) (u n) := hM_ge.trans hreal.le
        have h2 := mul_le_mul_of_nonneg_left h1 hAg.le
        rwa [← mul_assoc, mul_inv_cancel₀ hAg.ne', one_mul] at h2
      change max L 0 + 1 ≤ Metric.gromovProduct oX (.ofVert v) (g (u n))
      linarith [hδX.nonneg]
    have hrep_v : Metric.GromovCompactification.IsRep oX (.inl oX (.ofVert v))
        (fun _ ↦ .ofVert v) :=
      (Metric.GromovCompactification.isRep_inl_iff _ _).mpr rfl
    have hlt_L : ENNReal.ofReal L < ENNReal.ofReal (max L 0 + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith [le_max_left L 0])
    exact hlt_L.trans_le
      (hle_liminf.trans (Metric.seqPairLiminf_le_extGromovProduct hrep_v hgu_rep))
  · intro ξ hzξ
    subst hzξ
    obtain ⟨w, hw, hwξ⟩ := Metric.GromovBoundary.exists_rep ξ
    have hgw_rep : Metric.GromovCompactification.IsRep oX (.inr oX (e ξ)) (g ∘ w) := by
      refine ⟨hgQI.isQuasiIsometricEmbedding.isGromovSeq_comp oR oX hw, ?_⟩
      rw [← hg_bdry ξ, ← hwξ]
      exact (Metric.gromovBoundaryMap_mk hgQI.isQuasiIsometricEmbedding oR oX hw).symm
    have hseq_w : Metric.extGromovProduct oR (.inr oR ξ) (.inr oR ξ₀) ≤
        Metric.seqPairLiminf oR w u + ENNReal.ofReal (2 * δR) := by
      rw [Metric.extGromovProduct_inr_inr, ← hwξ, ← huξ]
      exact Metric.boundaryGromovProduct_le_seqPairLiminf_add hδR hw hu
    have hlim_w : ENNReal.ofReal (M - 2 * δR) < Metric.seqPairLiminf oR w u := by
      have hpos_m : 0 ≤ M - 2 * δR := by
        unfold M; linarith [hδR.nonneg, le_max_left (0 : ℝ) (Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2))]
      have hadd2 : ENNReal.ofReal (M - 2 * δR) + ENNReal.ofReal (2 * δR) = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_add hpos_m (by linarith [hδR.nonneg])]; ring_nf
      have hlt : ENNReal.ofReal (M - 2 * δR) + ENNReal.ofReal (2 * δR) <
          Metric.seqPairLiminf oR w u + ENNReal.ofReal (2 * δR) := by
        rw [hadd2]; exact hz.trans_le hseq_w
      exact lt_of_add_lt_add_right hlt
    rw [Metric.seqPairLiminf_def, lt_iSup_iff] at hlim_w
    obtain ⟨N, hN⟩ := hlim_w
    have hle_liminf : ENNReal.ofReal (max L 0 + 1) ≤
        Metric.seqPairLiminf oX (g ∘ w) (g ∘ u) := by
      refine le_iSup_of_le N (le_iInf fun m ↦ le_iInf fun hm ↦ le_iInf fun n ↦ le_iInf fun hn ↦ ?_)
      have hlt_mn : ENNReal.ofReal (M - 2 * δR) <
          ENNReal.ofReal (Metric.gromovProduct oR (w m) (u n)) :=
        hN.trans_le (iInf_le_of_le m (iInf_le_of_le hm (iInf_le_of_le n (iInf_le _ hn))))
      have hreal : M - 2 * δR < Metric.gromovProduct oR (w m) (u n) :=
        lt_of_not_ge fun hle ↦ hlt_mn.not_ge (ENNReal.ofReal_le_ofReal hle)
      have hlb := hlin_g (w m) (u n)
      refine ENNReal.ofReal_le_ofReal ?_
      have hM_ge : Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2) ≤ M - 2 * δR := by
        unfold M; linarith [le_max_right (0 : ℝ) (Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2))]
      have hmul : max L 0 + Bg + 2 * δX + 2 ≤ Ag * Metric.gromovProduct oR (w m) (u n) := by
        have h1 : Ag⁻¹ * (max L 0 + Bg + 2 * δX + 2) ≤
            Metric.gromovProduct oR (w m) (u n) := hM_ge.trans hreal.le
        have h2 := mul_le_mul_of_nonneg_left h1 hAg.le
        rwa [← mul_assoc, mul_inv_cancel₀ hAg.ne', one_mul] at h2
      change max L 0 + 1 ≤ Metric.gromovProduct oX (g (w m)) (g (u n))
      linarith [hδX.nonneg]
    have hlt_L : ENNReal.ofReal L < ENNReal.ofReal (max L 0 + 1) := by
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
      linarith [le_max_left L 0]
    exact hlt_L.trans_le
      (hle_liminf.trans (Metric.seqPairLiminf_le_extGromovProduct hgw_rep hgu_rep))

/-- Local finiteness of the 1-skeleton of `X.ripsComplex d` when `X` is connected and locally
finite. -/
@[instance_reducible]
private noncomputable def locallyFinite_oneSkeleton_ripsComplex {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] (d : ℕ) :
    (X.ripsComplex d).oneSkeleton.LocallyFinite := fun u ↦ by
  classical
  have hsub : (X.ripsComplex d).oneSkeleton.neighborSet u ⊆ {v : V | X.dist u v ≤ d} := by
    intro v hv
    have hadj : (X.ripsComplex d).oneSkeleton.Adj u v := hv
    have hpair : ({u, v} : Finset V) ∈ X.ripsComplex d :=
      (AbstractSimplicialComplex.oneSkeleton_adj.mp hadj).2
    exact ((SimpleGraph.mem_ripsComplex_iff X d {u, v}).mp hpair).2 u (by simp) v (by simp) |>.2
  exact ((hconn.out.finite_dist_le u d).subset hsub).fintype

/-- Coordinate evaluation `x ↦ x.toRealization.1 v` is continuous on
`(X.ripsComplex d).SimplicialMetric`. -/
private lemma continuous_rips_coord {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] {d : ℕ}
    [Fact (X.ripsComplex d).oneSkeleton.Connected] (v : V) :
    Continuous (fun x : (X.ripsComplex d).SimplicialMetric ↦ x.toRealization.1 v) := by
  classical
  let R := X.ripsComplex d
  let _ : R.oneSkeleton.LocallyFinite := locallyFinite_oneSkeleton_ripsComplex X d
  let eWeak : R.Realization ≃ₜ R.SimplicialMetric :=
    R.simplicialMetricHomeomorph
      (AbstractSimplicialComplex.finite_faces_closedStar_of_locallyFinite R)
  have htoReal : Continuous (fun x : R.SimplicialMetric ↦ x.toRealization) := eWeak.symm.continuous
  exact ((continuous_apply v).comp (AbstractSimplicialComplex.continuous_realization_coe R)).comp
    htoReal

/-- The global Floyd contraction map `Φ_r` from `GromovCompactification oR` into
`(X.ripsComplex d).SimplicialMetric` at radius `r ∈ ℝ`. -/
private noncomputable def floydPhiRips {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : floydD0 δ ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (oR : (X.ripsComplex d).SimplicialMetric) (r : ℝ)
    (z : Metric.GromovCompactification oR) : (X.ripsComplex d).SimplicialMetric :=
  let o : V := ((X.ripsComplex d).toWithGraphDist oR).toVert
  let hd1 : 1 ≤ d := (one_le_floydD0 δ).trans hd
  Sum.elim
    (fun x ↦ AbstractSimplicialComplex.SimplicialMetric.ofRealization
      ⟨floydPhiRealFinsupp X hδ o r x.toRealization,
        floydPhiRealFinsupp_mem_realization X hδ o hd r x.toRealization⟩)
    (fun ξ ↦ AbstractSimplicialComplex.SimplicialMetric.ofRealization
      ⟨floydPsi X hδ o (r - floydK δ) (.inr _ (ripsBoundaryToGraph X hd1 o oR ξ)),
        floydPsi_inr_mem_realization X hδ o hd (r - floydK δ)
          (ripsBoundaryToGraph X hd1 o oR ξ)⟩)
    (Metric.GromovCompactification.equivSum oR z)

private lemma floydPhiRips_inl {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : floydD0 δ ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (oR : (X.ripsComplex d).SimplicialMetric) (r : ℝ)
    (x : (X.ripsComplex d).SimplicialMetric) :
    (floydPhiRips X hδ hd oR r (.inl oR x)).toRealization.1 =
      floydPhiRealFinsupp X hδ ((X.ripsComplex d).toWithGraphDist oR).toVert r x.toRealization :=
  rfl

private lemma floydPhiRips_inr {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : floydD0 δ ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (oR : (X.ripsComplex d).SimplicialMetric) (r : ℝ)
    (ξ : Metric.GromovBoundary oR) :
    (floydPhiRips X hδ hd oR r (.inr oR ξ)).toRealization.1 =
      floydPsi X hδ ((X.ripsComplex d).toWithGraphDist oR).toVert (r - floydK δ)
        (.inr _ (ripsBoundaryToGraph X ((one_le_floydD0 δ).trans hd)
          ((X.ripsComplex d).toWithGraphDist oR).toVert oR ξ)) :=
  rfl

/-- Unshifted Floyd $\mathcal{Z}$-set homotopy `H₀` contracting `GromovCompactification oR` to
`inl oR (vertex R o)` as `t` goes from `0` to `1`. -/
private noncomputable def floydHomotopy0 {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : floydD0 δ ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (oR : (X.ripsComplex d).SimplicialMetric) :
    I × Metric.GromovCompactification oR → Metric.GromovCompactification oR :=
  fun p ↦ if p.1 = 0 then p.2
    else Metric.GromovCompactification.inl oR
      (floydPhiRips X hδ hd oR ((1 - (p.1 : ℝ)) / (p.1 : ℝ)) p.2)

/-- Support vertices of points within distance `1` of `x₀` in `(X.ripsComplex d).SimplicialMetric`
stay inside a fixed finite graph ball around `o`. -/
private lemma support_subset_ball_of_dist_lt_one {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] {d : ℕ}
    [Fact (X.ripsComplex d).oneSkeleton.Connected] (o : V)
    (x₀ : (X.ripsComplex d).SimplicialMetric) :
    ∃ M : ℕ, ∀ x : (X.ripsComplex d).SimplicialMetric, dist x x₀ < 1 →
      x.toRealization.1.support ⊆ floydBallFinset X o M := by
  classical
  let R := X.ripsComplex d
  let v₀ : V := (R.toWithGraphDist x₀).toVert
  let M : ℕ := X.dist o v₀ + 3 * d
  refine ⟨M, fun x hdist v hv ↦ ?_⟩
  rw [mem_floydBallFinset]
  have hvx : dist x (AbstractSimplicialComplex.SimplicialMetric.vertex R v) ≤ 1 :=
    AbstractSimplicialComplex.dist_vertex_le_of_mem_support R x hv
  have hx₀v₀ : dist x₀ (AbstractSimplicialComplex.SimplicialMetric.vertex R v₀) ≤ 1 :=
    AbstractSimplicialComplex.dist_vertex_toWithGraphDist_le_one R x₀
  have htri : dist (AbstractSimplicialComplex.SimplicialMetric.vertex R v)
      (AbstractSimplicialComplex.SimplicialMetric.vertex R v₀) ≤ 3 := by
    have h4 := dist_triangle4 (AbstractSimplicialComplex.SimplicialMetric.vertex R v) x x₀
      (AbstractSimplicialComplex.SimplicialMetric.vertex R v₀)
    rw [dist_comm (AbstractSimplicialComplex.SimplicialMetric.vertex R v) x] at h4
    linarith
  have hR_le : R.oneSkeleton.dist v v₀ ≤ 3 := by
    rw [AbstractSimplicialComplex.dist_vertex] at htri
    exact_mod_cast htri
  have hX_le : X.dist v v₀ ≤ d * R.oneSkeleton.dist v v₀ := by
    obtain ⟨p, hp⟩ := (Fact.out : R.oneSkeleton.Connected).exists_walk_length_eq_dist v v₀
    have hwalk : ∀ {a b : V} (q : R.oneSkeleton.Walk a b), X.dist a b ≤ d * q.length := by
      intro a b q
      induction q with
      | nil => simp
      | @cons a b c hab q ih =>
        have hpair : ({a, b} : Finset V) ∈ R :=
          (AbstractSimplicialComplex.oneSkeleton_adj.mp hab).2
        have hd_ab : X.dist a b ≤ d :=
          ((SimpleGraph.mem_ripsComplex_iff X d {a, b}).mp hpair).2 a (by simp) b (by simp) |>.2
        have htri_X : X.dist a c ≤ X.dist a b + X.dist b c := by
          have ht := dist_triangle (SimpleGraph.WithGraphDist.ofVert (Γ := X) a)
            (.ofVert b) (.ofVert c)
          simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at ht
          exact_mod_cast ht
        simp only [SimpleGraph.Walk.length_cons]
        nlinarith
    exact (hwalk p).trans (by rw [hp])
  have htri_o : X.dist o v ≤ X.dist o v₀ + X.dist v₀ v := by
    have ht := dist_triangle (SimpleGraph.WithGraphDist.ofVert (Γ := X) o)
      (.ofVert v₀) (.ofVert v)
    simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] at ht
    exact_mod_cast ht
  have hcomm : X.dist v₀ v = X.dist v v₀ := SimpleGraph.dist_comm
  have : X.dist v v₀ ≤ 3 * d := hX_le.trans (by nlinarith)
  omega

/-- Support of `floydPhiVert X hδ o r v` stays inside a finite ball when `v ∈ B(o, M)` and
`r < rMax`. -/
private lemma support_floydPhiVert_subset_ball {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) (o : V)
    {M : ℕ} {r rMax : ℝ} (hr : r ≤ rMax) {v w : V} (hv : X.dist o v ≤ M)
    (hw : w ∈ (floydPhiVert X hδ o r v).support) :
    w ∈ floydBallFinset X o (max M (⌈max 0 (rMax - floydK δ)⌉₊ + 2)) := by
  rw [mem_floydBallFinset]
  rcases mem_support_floydPhiVert_cases X hδ o r hw with ⟨rfl, _⟩ | ⟨hgt, hpsi⟩
  · exact hv.trans (le_max_left _ _)
  · have hz : ∀ u : V, Metric.GromovCompactification.inl
        (SimpleGraph.WithGraphDist.ofVert (Γ := X) o) (.ofVert v) = .inl _ (.ofVert u) →
        max 0 (r - floydK δ) ≤ (X.dist o u : ℝ) := by
      intro u hu
      have hvu : v = u :=
        congrArg SimpleGraph.WithGraphDist.toVert (Metric.GromovCompactification.inl_injective _ hu)
      subst hvu
      refine max_le (Nat.cast_nonneg _) ?_
      rw [floydK_eq]; linarith [hδ.nonneg]
    have habs := (mem_support_floydPsi_imp X hδ o (r - floydK δ) (.inl _ (.ofVert v)) hz hpsi).1
    have hlt : (X.dist o w : ℝ) < max 0 (rMax - floydK δ) + 1 := by
      have h1 := (abs_lt.mp habs).2
      have hmax : max 0 (r - floydK δ) ≤ max 0 (rMax - floydK δ) :=
        max_le (le_max_left _ _) ((by linarith : r - floydK δ ≤ rMax - floydK δ).trans
          (le_max_right _ _))
      linarith
    have hnat : X.dist o w ≤ ⌈max 0 (rMax - floydK δ)⌉₊ + 2 := by
      have : (X.dist o w : ℝ) ≤ ((⌈max 0 (rMax - floydK δ)⌉₊ + 2 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil (max 0 (rMax - floydK δ))]
      exact_mod_cast this
    exact hnat.trans (le_max_right _ _)

/-- Continuity of `floydHomotopy0` in Case 1: `t₀ > 0` and `z₀ = inl oR x₀`. -/
private lemma continuousAt_floydHomotopy0_pos_inl {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : floydD0 δ ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (oR : (X.ripsComplex d).SimplicialMetric)
    (t₀ : I) (ht₀ : t₀ ≠ 0) (x₀ : (X.ripsComplex d).SimplicialMetric) :
    ContinuousAt (floydHomotopy0 X hδ hd oR) (t₀, .inl oR x₀) := by
  let R := X.ripsComplex d
  let o : V := (R.toWithGraphDist oR).toVert
  let hd1 : 1 ≤ d := (one_le_floydD0 δ).trans hd
  let rFun : I → ℝ := fun t ↦ (1 - (t : ℝ)) / (t : ℝ)
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr ht₀))
  have hr_cont : ContinuousAt rFun t₀ :=
    (continuousAt_const.sub continuous_subtype_val.continuousAt).div
      continuous_subtype_val.continuousAt ht₀_pos.ne'
  obtain ⟨M, hM⟩ := support_subset_ball_of_dist_lt_one X o x₀
  let S_in := floydBallFinset X o M
  let S_out := floydBallFinset X o (max M (⌈max 0 (rFun t₀ + 1 - floydK δ)⌉₊ + 2))
  -- Work inside the open image `inl oR '' Metric.ball x₀ 1` and `t > 0, rFun t < rFun t₀ + 1`.
  have hopen_t : {t : I | (0 : ℝ) < (t : ℝ) ∧ rFun t < rFun t₀ + 1} ∈ 𝓝 t₀ := by
    have h1 : {t : I | (0 : ℝ) < (t : ℝ)} ∈ 𝓝 t₀ :=
      (isOpen_lt continuous_const continuous_subtype_val).mem_nhds ht₀_pos
    have h2 : {t : I | rFun t < rFun t₀ + 1} ∈ 𝓝 t₀ :=
      hr_cont.preimage_mem_nhds (Iio_mem_nhds (by linarith))
    exact Filter.inter_mem h1 h2
  have hphi_tendsto : Tendsto (fun p : I × R.SimplicialMetric ↦
      floydPhiRips X hδ hd oR (rFun p.1) (.inl oR p.2)) (𝓝 (t₀, x₀))
      (𝓝 (floydPhiRips X hδ hd oR (rFun t₀) (.inl oR x₀))) := by
    refine tendsto_simplicialMetric_of_finite_support R S_out ?_ ?_ ?_
    · rw [nhds_prod_eq]
      filter_upwards [Filter.prod_mem_prod hopen_t (Metric.ball_mem_nhds x₀ zero_lt_one)] with p hp
      intro w hw
      rw [floydPhiRips_inl] at hw
      obtain ⟨v, hv, hvw⟩ := mem_support_floydPhiRealFinsupp X hδ o _ _ hw
      have hvM : X.dist o v ≤ M := (mem_floydBallFinset X o M).mp (hM p.2 hp.2 hv)
      exact support_floydPhiVert_subset_ball X hδ o hp.1.2.le hvM hvw
    · intro w hw
      rw [floydPhiRips_inl] at hw
      obtain ⟨v, hv, hvw⟩ := mem_support_floydPhiRealFinsupp X hδ o _ _ hw
      have hvM : X.dist o v ≤ M :=
        (mem_floydBallFinset X o M).mp (hM x₀ (by simp) hv)
      exact support_floydPhiVert_subset_ball X hδ o (by linarith) hvM hvw
    · intro w _
      have heq_f : ∀ᶠ p : I × R.SimplicialMetric in 𝓝 (t₀, x₀),
          (floydPhiRips X hδ hd oR (rFun p.1) (.inl oR p.2)).toRealization.1 w =
            ∑ v ∈ S_in, p.2.toRealization.1 v * floydPhiVert X hδ o (rFun p.1) v w := by
        rw [nhds_prod_eq]
        filter_upwards [Filter.prod_mem_prod Filter.univ_mem (Metric.ball_mem_nhds x₀ zero_lt_one)]
          with p hp
        rw [floydPhiRips_inl, floydPhiRealFinsupp_apply]
        refine Finset.sum_subset (hM p.2 hp.2) fun v _ hvnot ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hvnot, zero_mul]
      have hval₀ : (floydPhiRips X hδ hd oR (rFun t₀) (.inl oR x₀)).toRealization.1 w =
          ∑ v ∈ S_in, x₀.toRealization.1 v * floydPhiVert X hδ o (rFun t₀) v w := by
        rw [floydPhiRips_inl, floydPhiRealFinsupp_apply]
        refine Finset.sum_subset (hM x₀ (by simp)) fun v _ hvnot ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hvnot, zero_mul]
      rw [hval₀]
      refine Tendsto.congr' (heq_f.mono fun _ h ↦ h.symm) ?_
      have hterm : ∀ v ∈ S_in, ContinuousAt (fun p : I × R.SimplicialMetric ↦
          p.2.toRealization.1 v * floydPhiVert X hδ o (rFun p.1) v w) (t₀, x₀) := fun v _ ↦ by
        have h1 : ContinuousAt (fun p : I × R.SimplicialMetric ↦ p.2.toRealization.1 v) (t₀, x₀) :=
          (continuous_rips_coord X v).continuousAt.comp continuous_snd.continuousAt
        have hr_fst : ContinuousAt (fun p : I × R.SimplicialMetric ↦ rFun p.1) (t₀, x₀) :=
          ContinuousAt.comp (g := rFun) (f := Prod.fst) hr_cont continuous_fst.continuousAt
        have h2 : ContinuousAt (fun p : I × R.SimplicialMetric ↦
            floydPhiVert X hδ o (rFun p.1) v w) (t₀, x₀) :=
          ContinuousAt.comp (g := fun r : ℝ ↦ floydPhiVert X hδ o r v w)
            (f := fun p : I × R.SimplicialMetric ↦ rFun p.1)
            (continuous_floydPhiVert_apply X hδ o v w).continuousAt hr_fst
        exact h1.mul h2
      classical
      have hsum : ContinuousAt (fun p : I × R.SimplicialMetric ↦
          ∑ v ∈ S_in, p.2.toRealization.1 v * floydPhiVert X hδ o (rFun p.1) v w) (t₀, x₀) := by
        refine Finset.induction_on S_in (by simpa using continuousAt_const)
          (fun a s ha ih hsub ↦ ?_) hterm
        · simp_rw [Finset.sum_insert ha]
          exact (hsub a (Finset.mem_insert_self a s)).add
            (ih fun v hv ↦ hsub v (Finset.mem_insert_of_mem hv))
      exact hsum.tendsto
  -- Pull back along `(id × inl oR)` which is an open embedding.
  have hcomp_cont : ContinuousAt (fun p : I × R.SimplicialMetric ↦
      floydHomotopy0 X hδ hd oR (p.1, .inl oR p.2)) (t₀, x₀) := by
    have hinl_t : Tendsto (fun p : I × R.SimplicialMetric ↦
        Metric.GromovCompactification.inl oR (floydPhiRips X hδ hd oR (rFun p.1) (.inl oR p.2)))
        (𝓝 (t₀, x₀))
        (𝓝 (Metric.GromovCompactification.inl oR
          (floydPhiRips X hδ hd oR (rFun t₀) (.inl oR x₀)))) :=
      ((Metric.isOpenEmbedding_inl oR).continuous.tendsto _).comp hphi_tendsto
    have heq₀ : floydHomotopy0 X hδ hd oR (t₀, .inl oR x₀) =
        Metric.GromovCompactification.inl oR
          (floydPhiRips X hδ hd oR (rFun t₀) (.inl oR x₀)) := by
      unfold floydHomotopy0; simp [ht₀, rFun]
    rw [ContinuousAt, heq₀]
    refine hinl_t.congr' ?_
    rw [nhds_prod_eq]
    filter_upwards [Filter.prod_mem_prod hopen_t Filter.univ_mem] with p hp
    have hne : p.1 ≠ 0 := Subtype.coe_ne_coe.mp hp.1.1.ne'
    unfold floydHomotopy0; simp [hne, rFun]
  have hopen_emb : Topology.IsOpenEmbedding
      (fun p : I × R.SimplicialMetric ↦ (p.1, Metric.GromovCompactification.inl oR p.2)) :=
    Topology.IsOpenEmbedding.id.prodMap (Metric.isOpenEmbedding_inl oR)
  exact (hopen_emb.continuousAt_iff (x := (t₀, x₀))).mp hcomp_cont

/-- Continuity of `floydHomotopy0` in Case 2: `t₀ > 0` and `z₀ = inr oR ξ₀`. -/
private lemma continuousAt_floydHomotopy0_pos_inr {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : floydD0 δ ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (oR : (X.ripsComplex d).SimplicialMetric)
    (t₀ : I) (ht₀ : t₀ ≠ 0) (ξ₀ : Metric.GromovBoundary oR) :
    ContinuousAt (floydHomotopy0 X hδ hd oR) (t₀, .inr oR ξ₀) := by
  let R := X.ripsComplex d
  let o : V := (R.toWithGraphDist oR).toVert
  let oX : X.WithGraphDist := .ofVert o
  let hd1 : 1 ≤ d := (one_le_floydD0 δ).trans hd
  let e := ripsBoundaryToGraph X hd1 o oR
  let rFun : I → ℝ := fun t ↦ (1 - (t : ℝ)) / (t : ℝ)
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := lt_of_le_of_ne t₀.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr ht₀))
  have hr_cont : ContinuousAt rFun t₀ :=
    (continuousAt_const.sub continuous_subtype_val.continuousAt).div
      continuous_subtype_val.continuousAt ht₀_pos.ne'
  let S_out := floydBallFinset X o (⌈max 0 (rFun t₀ + 1 - floydK δ)⌉₊ + 2)
  have hopen_t : {t : I | (0 : ℝ) < (t : ℝ) ∧ rFun t < rFun t₀ + 1} ∈ 𝓝 t₀ := by
    have h1 : {t : I | (0 : ℝ) < (t : ℝ)} ∈ 𝓝 t₀ :=
      (isOpen_lt continuous_const continuous_subtype_val).mem_nhds ht₀_pos
    have h2 : {t : I | rFun t < rFun t₀ + 1} ∈ 𝓝 t₀ :=
      hr_cont.preimage_mem_nhds (Iio_mem_nhds (by linarith))
    exact Filter.inter_mem h1 h2
  have hdist_large : ∀ L : ℝ, ∀ x : R.SimplicialMetric, ∀ v ∈ x.toRealization.1.support,
      ENNReal.ofReal L < Metric.extGromovProduct oX (.inl oX (.ofVert v)) (.inr oX (e ξ₀)) →
      L < (X.dist o v : ℝ) := fun L _ v _ hlt ↦ by
    have hle := Metric.extGromovProduct_inl_le_dist oX (.ofVert v) (.inr oX (e ξ₀))
    have hlt2 : ENNReal.ofReal L < ENNReal.ofReal (X.dist o v : ℝ) := by
      refine hlt.trans_le ?_
      simpa [oX, SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def] using hle
    exact lt_of_not_ge fun hge ↦ hlt2.not_ge (ENNReal.ofReal_le_ofReal hge)
  have hphi_tendsto : Tendsto (fun p : I × Metric.GromovCompactification oR ↦
      floydPhiRips X hδ hd oR (rFun p.1) p.2) (𝓝 (t₀, .inr oR ξ₀))
      (𝓝 (floydPhiRips X hδ hd oR (rFun t₀) (.inr oR ξ₀))) := by
    refine tendsto_simplicialMetric_of_finite_support R S_out ?_ ?_ ?_
    · rw [nhds_prod_eq]
      filter_upwards [Filter.prod_mem_prod hopen_t
        (extGromovProduct_vertex_to_graph_large X hd1 o oR ξ₀ (max 0 (rFun t₀ + 1) + 1))]
        with p hp
      intro w hw
      rw [mem_floydBallFinset]
      have hmax_le : max 0 (rFun p.1 - floydK δ) ≤ max 0 (rFun t₀ + 1 - floydK δ) :=
        max_le (le_max_left _ _) ((by linarith [hp.1.2] :
          rFun p.1 - floydK δ ≤ rFun t₀ + 1 - floydK δ).trans (le_max_right _ _))
      rcases p.2.eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ξ, hξ⟩
      · rw [hx, floydPhiRips_inl] at hw
        obtain ⟨v, hv, hvw⟩ := mem_support_floydPhiRealFinsupp X hδ o _ _ hw
        have hv_gt : max 0 (rFun t₀ + 1) + 1 < (X.dist o v : ℝ) :=
          hdist_large _ x v hv (hp.2.1 x hx v hv)
        have hrv : rFun p.1 ≤ (X.dist o v : ℝ) := by
          linarith [hp.1.2, le_max_right 0 (rFun t₀ + 1)]
        rw [floydPhiVert_eq_psi_of_ge X hδ o hrv] at hvw
        have hz : ∀ u : V, Metric.GromovCompactification.inl oX (.ofVert v) = .inl _ (.ofVert u) →
            max 0 (rFun p.1 - floydK δ) ≤ (X.dist o u : ℝ) := by
          intro u hu
          have hvu : v = u := congrArg SimpleGraph.WithGraphDist.toVert
            (Metric.GromovCompactification.inl_injective _ hu)
          subst hvu
          refine max_le (Nat.cast_nonneg _) ?_
          rw [floydK_eq]; linarith [hδ.nonneg]
        have habs := (mem_support_floydPsi_imp X hδ o (rFun p.1 - floydK δ)
          (.inl oX (.ofVert v)) hz hvw).1
        have hlt : (X.dist o w : ℝ) ≤ ((⌈max 0 (rFun t₀ + 1 - floydK δ)⌉₊ + 2 : ℕ) : ℝ) := by
          push_cast; linarith [(abs_lt.mp habs).2, Nat.le_ceil (max 0 (rFun t₀ + 1 - floydK δ))]
        exact_mod_cast hlt
      · rw [hξ, floydPhiRips_inr] at hw
        have hz : ∀ u : V, Metric.GromovCompactification.inr oX (e ξ) = .inl _ (.ofVert u) →
            max 0 (rFun p.1 - floydK δ) ≤ (X.dist o u : ℝ) :=
          fun _ h ↦ absurd h (Metric.GromovCompactification.inr_ne_inl _ _)
        have habs := (mem_support_floydPsi_imp X hδ o (rFun p.1 - floydK δ)
          (.inr oX (e ξ)) hz hw).1
        have hlt : (X.dist o w : ℝ) ≤ ((⌈max 0 (rFun t₀ + 1 - floydK δ)⌉₊ + 2 : ℕ) : ℝ) := by
          push_cast; linarith [(abs_lt.mp habs).2, Nat.le_ceil (max 0 (rFun t₀ + 1 - floydK δ))]
        exact_mod_cast hlt
    · intro w hw
      rw [floydPhiRips_inr] at hw
      rw [mem_floydBallFinset]
      have hz : ∀ u : V, Metric.GromovCompactification.inr oX (e ξ₀) = .inl _ (.ofVert u) →
          max 0 (rFun t₀ - floydK δ) ≤ (X.dist o u : ℝ) :=
        fun _ h ↦ absurd h (Metric.GromovCompactification.inr_ne_inl _ _)
      have habs := (mem_support_floydPsi_imp X hδ o (rFun t₀ - floydK δ)
        (.inr oX (e ξ₀)) hz hw).1
      have hmax_le : max 0 (rFun t₀ - floydK δ) ≤ max 0 (rFun t₀ + 1 - floydK δ) :=
        max_le (le_max_left _ _) ((by linarith :
          rFun t₀ - floydK δ ≤ rFun t₀ + 1 - floydK δ).trans (le_max_right _ _))
      have hlt : (X.dist o w : ℝ) ≤ ((⌈max 0 (rFun t₀ + 1 - floydK δ)⌉₊ + 2 : ℕ) : ℝ) := by
        push_cast; linarith [(abs_lt.mp habs).2, Nat.le_ceil (max 0 (rFun t₀ + 1 - floydK δ))]
      exact_mod_cast hlt
    · intro w _
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hpsi_cont : ContinuousAt (fun q : ℝ × Metric.GromovCompactification oX ↦
          floydPsi X hδ o q.1 q.2 w) (rFun t₀ - floydK δ, .inr oX (e ξ₀)) :=
        continuousAt_floydPsi_coord_of_ge X hδ o w
          (fun _ h ↦ absurd h (Metric.GromovCompactification.inr_ne_inl _ _))
      have hpre := hpsi_cont.preimage_mem_nhds
        (Metric.ball_mem_nhds (floydPsi X hδ o (rFun t₀ - floydK δ) (.inr oX (e ξ₀)) w) hε)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨U₁, hU₁, U₂, hU₂, hUsub⟩ := hpre
      obtain ⟨V₂, hV₂sub, hV₂open, hV₂mem⟩ := mem_nhds_iff.mp hU₂
      obtain ⟨L_ε, hL_ε⟩ := hV₂open.2 (e ξ₀) hV₂mem
      have ht_U₁ : {t : I | rFun t - floydK δ ∈ U₁} ∈ 𝓝 t₀ :=
        (hr_cont.sub continuousAt_const).preimage_mem_nhds hU₁
      rw [nhds_prod_eq]
      filter_upwards [Filter.prod_mem_prod (Filter.inter_mem hopen_t ht_U₁)
        (extGromovProduct_vertex_to_graph_large X hd1 o oR ξ₀
          (max L_ε (max 0 (rFun t₀ + 1) + 1)))] with p hp
      have hU₁p : rFun p.1 - floydK δ ∈ U₁ := hp.1.2
      have hLt_r : rFun p.1 < rFun t₀ + 1 := hp.1.1.2
      rw [floydPhiRips_inr]
      rcases p.2.eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ξ, hξ⟩
      · rw [hx, floydPhiRips_inl, floydPhiRealFinsupp_apply]
        set lim := floydPsi X hδ o (rFun t₀ - floydK δ) (.inr oX (e ξ₀)) w
        have hsum1 : ∑ v ∈ x.toRealization.1.support, x.toRealization.1 v = 1 :=
          AbstractSimplicialComplex.Realization.sum_eq_one R x.toRealization
        have hdiff : (∑ v ∈ x.toRealization.1.support,
            x.toRealization.1 v * floydPhiVert X hδ o (rFun p.1) v w) - lim =
            ∑ v ∈ x.toRealization.1.support,
              x.toRealization.1 v * (floydPhiVert X hδ o (rFun p.1) v w - lim) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul]
        rw [Real.dist_eq, hdiff]
        have hterm_lt : ∀ v ∈ x.toRealization.1.support,
            |floydPhiVert X hδ o (rFun p.1) v w - lim| < ε := fun v hv ↦ by
          have hgp := hp.2.1 x hx v hv
          have hv_gt : max L_ε (max 0 (rFun t₀ + 1) + 1) < (X.dist o v : ℝ) :=
            hdist_large _ x v hv hgp
          have hrv : rFun p.1 ≤ (X.dist o v : ℝ) := by
            linarith [le_max_right L_ε (max 0 (rFun t₀ + 1) + 1), le_max_right 0 (rFun t₀ + 1)]
          rw [floydPhiVert_eq_psi_of_ge X hδ o hrv]
          have hv_mem : Metric.GromovCompactification.inl oX (.ofVert v) ∈ U₂ := by
            refine hV₂sub (hL_ε ?_)
            rw [Metric.mem_gromovNbhd_iff]
            exact (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans_lt hgp
          have hball := hUsub (Set.mk_mem_prod hU₁p hv_mem)
          simpa [Metric.mem_ball, Real.dist_eq, lim] using hball
        have hne_supp : x.toRealization.1.support.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sum_empty] at hsum1
          exact zero_ne_one hsum1
        have habs_le : |∑ v ∈ x.toRealization.1.support,
            x.toRealization.1 v * (floydPhiVert X hδ o (rFun p.1) v w - lim)| ≤
            ∑ v ∈ x.toRealization.1.support,
              x.toRealization.1 v * |floydPhiVert X hδ o (rFun p.1) v w - lim| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun v _ ↦ ?_)
          rw [abs_mul,
            abs_of_nonneg (AbstractSimplicialComplex.Realization.nonneg R x.toRealization v)]
        have hsum_lt : ∑ v ∈ x.toRealization.1.support,
            x.toRealization.1 v * |floydPhiVert X hδ o (rFun p.1) v w - lim| <
            ∑ v ∈ x.toRealization.1.support, x.toRealization.1 v * ε := by
          refine Finset.sum_lt_sum (fun v hv ↦ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (hterm_lt v hv).le
              (AbstractSimplicialComplex.Realization.nonneg R x.toRealization v)
          · obtain ⟨v, hv⟩ := hne_supp
            have hvpos : 0 < x.toRealization.1 v := lt_of_le_of_ne
              (AbstractSimplicialComplex.Realization.nonneg R x.toRealization v)
              (Ne.symm (Finsupp.mem_support_iff.mp hv))
            exact ⟨v, hv, mul_lt_mul_of_pos_left (hterm_lt v hv) hvpos⟩
        rw [← Finset.sum_mul, hsum1, one_mul] at hsum_lt
        exact habs_le.trans_lt hsum_lt
      · rw [hξ, floydPhiRips_inr]
        have hξ_mem : Metric.GromovCompactification.inr oX (e ξ) ∈ U₂ := by
          refine hV₂sub (hL_ε ?_)
          rw [Metric.mem_gromovNbhd_iff]
          exact (ENNReal.ofReal_le_ofReal (le_max_left _ _)).trans_lt (hp.2.2 ξ hξ)
        have hball := hUsub (Set.mk_mem_prod hU₁p hξ_mem)
        simpa [Metric.mem_ball] using hball
  have hinl_t : Tendsto (fun p : I × Metric.GromovCompactification oR ↦
      Metric.GromovCompactification.inl oR (floydPhiRips X hδ hd oR (rFun p.1) p.2))
      (𝓝 (t₀, .inr oR ξ₀))
      (𝓝 (Metric.GromovCompactification.inl oR (floydPhiRips X hδ hd oR (rFun t₀) (.inr oR ξ₀)))) :=
    ((Metric.isOpenEmbedding_inl oR).continuous.tendsto _).comp hphi_tendsto
  have heq₀ : floydHomotopy0 X hδ hd oR (t₀, .inr oR ξ₀) =
      Metric.GromovCompactification.inl oR (floydPhiRips X hδ hd oR (rFun t₀) (.inr oR ξ₀)) := by
    unfold floydHomotopy0; simp [ht₀, rFun]
  rw [ContinuousAt, heq₀]
  refine hinl_t.congr' ?_
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hopen_t Filter.univ_mem] with p hp
  have hne : p.1 ≠ 0 := Subtype.coe_ne_coe.mp hp.1.1.ne'
  unfold floydHomotopy0; simp [hne, rFun]

/-- Continuity of `floydHomotopy0` in Case 3: `t₀ = 0` and `z₀ = inl oR x₀`. -/
private lemma continuousAt_floydHomotopy0_zero_inl {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : floydD0 δ ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (oR : (X.ripsComplex d).SimplicialMetric)
    (x₀ : (X.ripsComplex d).SimplicialMetric) :
    ContinuousAt (floydHomotopy0 X hδ hd oR) (0, .inl oR x₀) := by
  let R := X.ripsComplex d
  let o : V := (R.toWithGraphDist oR).toVert
  obtain ⟨M, hM⟩ := support_subset_ball_of_dist_lt_one X o x₀
  have ht_nhds : {t : I | (t : ℝ) < (1 : ℝ) / ((M : ℝ) + 3)} ∈ 𝓝 (0 : I) :=
    (isOpen_lt continuous_subtype_val continuous_const).mem_nhds
      (show ((0 : I) : ℝ) < (1 : ℝ) / ((M : ℝ) + 3) by positivity)
  have hz_nhds : Metric.GromovCompactification.inl oR '' Metric.ball x₀ 1 ∈
      𝓝 (Metric.GromovCompactification.inl oR x₀) :=
    ((Metric.isOpenEmbedding_inl oR).isOpen_iff_image_isOpen.mp Metric.isOpen_ball).mem_nhds
      ⟨x₀, Metric.mem_ball_self zero_lt_one, rfl⟩
  refine continuous_snd.continuousAt.congr ?_
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod ht_nhds hz_nhds] with p hp
  rcases hp.2 with ⟨x, hx, hzx⟩
  unfold floydHomotopy0
  by_cases ht0 : p.1 = 0
  · simp [ht0]
  · simp only [ht0, ↓reduceIte, ← hzx]
    congr 1
    apply AbstractSimplicialComplex.SimplicialMetric.toRealization_injective
    apply Subtype.ext
    rw [floydPhiRips_inl]
    refine (floydPhiRealFinsupp_eq_self_of_forall_le X hδ o fun v hv ↦ ?_).symm
    have hvM : (X.dist o v : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (mem_floydBallFinset X o M).mp (hM x hx hv)
    have ht_pos : (0 : ℝ) < (p.1 : ℝ) :=
      lt_of_le_of_ne p.1.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr ht0))
    have ht_lt : (p.1 : ℝ) < 1 / ((M : ℝ) + 3) := hp.1
    have hmul : (p.1 : ℝ) * ((M : ℝ) + 3) < 1 := by
      have := mul_lt_mul_of_pos_right ht_lt (show (0 : ℝ) < (M : ℝ) + 3 by positivity)
      rwa [one_div_mul_cancel (show (M : ℝ) + 3 ≠ 0 by positivity)] at this
    have hdiv : (M : ℝ) + 2 < (1 - (p.1 : ℝ)) / (p.1 : ℝ) := by
      rw [lt_div_iff₀ ht_pos]; nlinarith [p.1.2.1]
    linarith

/-- Continuity of `floydHomotopy0` in Case 4: `t₀ = 0` and `z₀ = inr oR ξ₀`. -/
private lemma continuousAt_floydHomotopy0_zero_inr {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : floydD0 δ ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (oR : (X.ripsComplex d).SimplicialMetric)
    (ξ₀ : Metric.GromovBoundary oR) :
    ContinuousAt (floydHomotopy0 X hδ hd oR) (0, .inr oR ξ₀) := by
  let R := X.ripsComplex d
  let o : V := (R.toWithGraphDist oR).toVert
  let oX : X.WithGraphDist := .ofVert o
  let hd1 : 1 ≤ d := (one_le_floydD0 δ).trans hd
  let e := ripsBoundaryToGraph X hd1 o oR
  let ι : X.WithGraphDist → R.SimplicialMetric :=
    fun w ↦ AbstractSimplicialComplex.SimplicialMetric.vertex R w.toVert
  have hιQI : Metric.IsQuasiIsometry (d : ℝ) 3 ι :=
    SimpleGraph.isQuasiIsometry_withGraphDist_ripsComplex X hd1
  let _ : Metric.IsUnitGeodesicSpace X.WithGraphDist := instIsUnitGeodesicSpace_withGraphDist X
  obtain ⟨δR, hδR⟩ :=
    Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := R.SimplicialMetric)
  obtain ⟨Aι, Bι, hAι, hBι, hlin_ι⟩ :=
    hιQI.isQuasiIsometricEmbedding.exists_gromovProduct_linear_lower_bound_at oX oR
  obtain ⟨u, hu, huξ⟩ := Metric.GromovBoundary.exists_rep (e ξ₀)
  have hιu_rep : Metric.GromovCompactification.IsRep oR (.inr oR ξ₀) (ι ∘ u) := by
    refine ⟨hιQI.isQuasiIsometricEmbedding.isGromovSeq_comp oX oR hu, ?_⟩
    have he_inv : Metric.gromovBoundaryMap hιQI.isQuasiIsometricEmbedding oX oR (e ξ₀) = ξ₀ :=
      (Metric.gromovBoundaryHomeomorph hιQI oX oR).apply_symm_apply ξ₀
    rw [← he_inv, ← huξ]
    exact (Metric.gromovBoundaryMap_mk hιQI.isQuasiIsometricEmbedding oX oR hu).symm
  have heq₀ : floydHomotopy0 X hδ hd oR (0, .inr oR ξ₀) = .inr oR ξ₀ := by
    unfold floydHomotopy0; simp
  rw [ContinuousAt, heq₀, Metric.tendsto_inr_iff, ENNReal.tendsto_nhds_top_iff_nnreal]
  intro M_nn
  let M : ℝ := (M_nn : ℝ)
  let LX : ℝ := max 0 (Aι⁻¹ * (M + Bι + 2 * δR + 4)) + 2 * δ + 2
  let rCut : ℝ := max 0 (LX + max 0 (floydM δ) + floydK δ + 4 * δ + 4) + 2
  let L : ℝ := LX + max 0 (floydM δ) + floydK δ + 4 * δ + 6
  -- Helper: if `y ∈ R.SimplicialMetric` has a support vertex `w` with
  -- `extGromovProduct_X(w, e ξ₀) > LX + 2δ`, then `extGromovProduct_R(y, ξ₀) > M`.
  have hlift : ∀ y : R.SimplicialMetric, ∀ w ∈ y.toRealization.1.support,
      ENNReal.ofReal (LX + 2 * δ) <
        Metric.extGromovProduct oX (.inl oX (.ofVert w)) (.inr oX (e ξ₀)) →
      (M_nn : ENNReal) < Metric.extGromovProduct oR (.inl oR y) (.inr oR ξ₀) := by
    intro y w hw hgp_w
    have hseq : Metric.extGromovProduct oX (.inl oX (.ofVert w)) (.inr oX (e ξ₀)) ≤
        Metric.seqPairLiminf oX (fun _ ↦ .ofVert w) u + ENNReal.ofReal (2 * δ) := by
      rw [← huξ]
      exact (Metric.extGromovProduct_inl_inr_le_seqPairLiminf_add hδ (.ofVert w) hu).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith [hδ.nonneg])))
    have hlim : ENNReal.ofReal LX < Metric.seqPairLiminf oX (fun _ ↦ .ofVert w) u := by
      have hposLX : 0 ≤ LX := by
        unfold LX; linarith [hδ.nonneg, le_max_left (0 : ℝ) (Aι⁻¹ * (M + Bι + 2 * δR + 4))]
      have hadd : ENNReal.ofReal LX + ENNReal.ofReal (2 * δ) = ENNReal.ofReal (LX + 2 * δ) :=
        (ENNReal.ofReal_add hposLX (by linarith [hδ.nonneg])).symm
      exact lt_of_add_lt_add_right (by rw [hadd]; exact hgp_w.trans_le hseq)
    rw [Metric.seqPairLiminf_def, lt_iSup_iff] at hlim
    obtain ⟨N, hN⟩ := hlim
    have hdy : dist y (ι (.ofVert w)) ≤ 1 :=
      AbstractSimplicialComplex.dist_vertex_le_of_mem_support R y hw
    have hle_liminf : ENNReal.ofReal (M + 1) ≤
        Metric.seqPairLiminf oR (fun _ ↦ y) (ι ∘ u) := by
      refine le_iSup_of_le N (le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun n ↦ le_iInf fun hn ↦ ?_)
      have hlt_n : ENNReal.ofReal LX < ENNReal.ofReal (Metric.gromovProduct oX (.ofVert w) (u n)) :=
        hN.trans_le (iInf_le_of_le N (iInf_le_of_le le_rfl (iInf_le_of_le n (iInf_le _ hn))))
      have hreal : LX < Metric.gromovProduct oX (.ofVert w) (u n) :=
        lt_of_not_ge fun hle ↦ hlt_n.not_ge (ENNReal.ofReal_le_ofReal hle)
      have hlb := hlin_ι (.ofVert w) (u n)
      have hsub := Metric.gromovProduct_sub_le_dist oR (ι (.ofVert w)) y (ι (u n))
      rw [dist_comm] at hsub
      have hLX_ge : Aι⁻¹ * (M + Bι + 2 * δR + 4) ≤ LX := by
        unfold LX; linarith [hδ.nonneg, le_max_right (0 : ℝ) (Aι⁻¹ * (M + Bι + 2 * δR + 4))]
      have hmul : M + Bι + 2 * δR + 4 ≤ Aι * Metric.gromovProduct oX (.ofVert w) (u n) := by
        have h1 : Aι⁻¹ * (M + Bι + 2 * δR + 4) ≤
            Metric.gromovProduct oX (.ofVert w) (u n) := hLX_ge.trans hreal.le
        have h2 := mul_le_mul_of_nonneg_left h1 hAι.le
        rwa [← mul_assoc, mul_inv_cancel₀ hAι.ne', one_mul] at h2
      refine ENNReal.ofReal_le_ofReal ?_
      change M + 1 ≤ Metric.gromovProduct oR y (ι (u n))
      linarith [hδR.nonneg]
    have hrep_y : Metric.GromovCompactification.IsRep oR (.inl oR y) (fun _ ↦ y) :=
      (Metric.GromovCompactification.isRep_inl_iff _ _).mpr rfl
    have hM_lt : (M_nn : ENNReal) < ENNReal.ofReal (M + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by unfold M; linarith)
    exact hM_lt.trans_le
      (hle_liminf.trans (Metric.seqPairLiminf_le_extGromovProduct hrep_y hιu_rep))
  have ht_nhds : {t : I | (t : ℝ) < 1 / (rCut + 2)} ∈ 𝓝 (0 : I) :=
    (isOpen_lt continuous_subtype_val continuous_const).mem_nhds
      (show ((0 : I) : ℝ) < 1 / (rCut + 2) by
        unfold rCut; positivity)
  have hz_nbhd : Metric.gromovNbhd oR ξ₀ M ∈ 𝓝 (Metric.GromovCompactification.inr oR ξ₀) :=
    Metric.gromovNbhd_mem_nhds oR ξ₀ M
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod ht_nhds
    (Filter.inter_mem hz_nbhd (extGromovProduct_vertex_to_graph_large X hd1 o oR ξ₀ L))] with p hp
  unfold floydHomotopy0
  by_cases ht0 : p.1 = 0
  · simp only [ht0, ↓reduceIte]
    have hzm := hp.2.1
    rw [Metric.mem_gromovNbhd_iff, ENNReal.ofReal_coe_nnreal] at hzm
    exact hzm
  · simp only [ht0, ↓reduceIte]
    set r : ℝ := (1 - (p.1 : ℝ)) / (p.1 : ℝ)
    have ht_pos : (0 : ℝ) < (p.1 : ℝ) :=
      lt_of_le_of_ne p.1.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr ht0))
    have hr_gt : rCut < r := by
      have hrCut_pos : 0 < rCut + 2 := by unfold rCut; positivity
      have hmul : (p.1 : ℝ) * (rCut + 2) < 1 := by
        have := mul_lt_mul_of_pos_right hp.1 hrCut_pos
        rwa [one_div_mul_cancel hrCut_pos.ne'] at this
      change rCut < (1 - (p.1 : ℝ)) / (p.1 : ℝ)
      rw [lt_div_iff₀ ht_pos]; nlinarith [p.1.2.1]
    have hLX_nonneg : 0 ≤ LX := by
      unfold LX; linarith [hδ.nonneg, le_max_left (0 : ℝ) (Aι⁻¹ * (M + Bι + 2 * δR + 4))]
    have hrK_gt : LX + max 0 (floydM δ) + 4 * δ + 4 < r - floydK δ := by
      have h1 : LX + max 0 (floydM δ) + floydK δ + 4 * δ + 4 + 2 ≤ rCut := by
        unfold rCut; linarith [le_max_right 0 (LX + max 0 (floydM δ) + floydK δ + 4 * δ + 4)]
      linarith
    set y := floydPhiRips X hδ hd oR r p.2
    obtain ⟨w, hw, _⟩ := AbstractSimplicialComplex.exists_vertex_dist_le_one R y
    refine hlift y w hw ?_
    rcases p.2.eq_inl_or_eq_inr with ⟨x, hx⟩ | ⟨ξ, hξ⟩
    · have hw' : w ∈ (floydPhiRealFinsupp X hδ o r x.toRealization).support := by
        simpa [y, hx, floydPhiRips_inl] using hw
      obtain ⟨v, hv, hvw⟩ := mem_support_floydPhiRealFinsupp X hδ o r x.toRealization hw'
      have hgp_v := hp.2.2.1 x hx v hv
      rcases mem_support_floydPhiVert_cases X hδ o r hvw with ⟨rfl, _⟩ | ⟨hgt_v, hpsi⟩
      · have hL_ge : LX + 2 * δ ≤ L := by
          unfold L; rw [floydK_eq]
          linarith [hδ.nonneg, le_max_left (0 : ℝ) (floydM δ)]
        exact (ENNReal.ofReal_le_ofReal hL_ge).trans_lt hgp_v
      · have hz_v : ∀ u : V, Metric.GromovCompactification.inl oX (.ofVert v) = .inl _ (.ofVert u) →
            max 0 (r - floydK δ) ≤ (X.dist o u : ℝ) := by
          intro u hu
          have hvu : v = u := congrArg SimpleGraph.WithGraphDist.toVert
            (Metric.GromovCompactification.inl_injective _ hu)
          subst hvu
          refine max_le (Nat.cast_nonneg _) ?_
          rw [floydK_eq]; linarith [hδ.nonneg]
        obtain ⟨habs, hgp_wv⟩ :=
          mem_support_floydPsi_imp X hδ o (r - floydK δ) (.inl oX (.ofVert v)) hz_v hpsi
        have htri := Metric.min_extGromovProduct_le hδ oX
          (.inl oX (.ofVert w)) (.inl oX (.ofVert v)) (.inr oX (e ξ₀))
        have hw_lo : LX + 4 * δ + 2 < (X.dist o w : ℝ) - floydM δ := by
          have h1 := (abs_lt.mp habs).1
          have hmax : r - floydK δ ≤ max 0 (r - floydK δ) := le_max_right _ _
          linarith [hδ.nonneg, le_max_right (0 : ℝ) (floydM δ)]
        have h1 : ENNReal.ofReal (LX + 4 * δ + 2) <
            Metric.extGromovProduct oX (.inl oX (.ofVert w)) (.inl oX (.ofVert v)) :=
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ.nonneg])).mpr hw_lo).trans_le hgp_wv
        have h2 : ENNReal.ofReal (LX + 4 * δ + 2) <
            Metric.extGromovProduct oX (.inl oX (.ofVert v)) (.inr oX (e ξ₀)) := by
          have hle : LX + 4 * δ + 2 ≤ L := by
            unfold L; rw [floydK_eq]
            linarith [hδ.nonneg, le_max_left (0 : ℝ) (floydM δ)]
          exact (ENNReal.ofReal_le_ofReal hle).trans_lt hgp_v
        have hmin : ENNReal.ofReal (LX + 4 * δ + 2) <
            Metric.extGromovProduct oX (.inl oX (.ofVert w)) (.inr oX (e ξ₀)) +
              ENNReal.ofReal (2 * δ) :=
          (lt_min h1 h2).trans_le htri
        have hadd : ENNReal.ofReal (LX + 2 * δ) + ENNReal.ofReal (2 * δ) =
            ENNReal.ofReal (LX + 4 * δ) := by
          rw [← ENNReal.ofReal_add (by linarith [hδ.nonneg]) (by linarith [hδ.nonneg])]; ring_nf
        refine lt_of_add_lt_add_right (a := ENNReal.ofReal (2 * δ)) ?_
        rw [hadd]
        exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hmin
    · have hw' : w ∈ (floydPsi X hδ o (r - floydK δ) (.inr oX (e ξ))).support := by
        simpa [y, hξ, floydPhiRips_inr] using hw
      have hz_ξ : ∀ u : V, Metric.GromovCompactification.inr oX (e ξ) = .inl _ (.ofVert u) →
          max 0 (r - floydK δ) ≤ (X.dist o u : ℝ) :=
        fun _ h ↦ absurd h (Metric.GromovCompactification.inr_ne_inl _ _)
      obtain ⟨habs, hgp_wξ⟩ :=
        mem_support_floydPsi_imp X hδ o (r - floydK δ) (.inr oX (e ξ)) hz_ξ hw'
      have hgp_ξ := hp.2.2.2 ξ hξ
      have htri := Metric.min_extGromovProduct_le hδ oX
        (.inl oX (.ofVert w)) (.inr oX (e ξ)) (.inr oX (e ξ₀))
      have hw_lo : LX + 4 * δ + 2 < (X.dist o w : ℝ) - floydM δ := by
        have h1 := (abs_lt.mp habs).1
        have hmax : r - floydK δ ≤ max 0 (r - floydK δ) := le_max_right _ _
        linarith [hδ.nonneg, le_max_right (0 : ℝ) (floydM δ)]
      have h1 : ENNReal.ofReal (LX + 4 * δ + 2) <
          Metric.extGromovProduct oX (.inl oX (.ofVert w)) (.inr oX (e ξ)) :=
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ.nonneg])).mpr hw_lo).trans_le hgp_wξ
      have h2 : ENNReal.ofReal (LX + 4 * δ + 2) <
          Metric.extGromovProduct oX (.inr oX (e ξ)) (.inr oX (e ξ₀)) := by
        have hle : LX + 4 * δ + 2 ≤ L := by
          unfold L; rw [floydK_eq]
          linarith [hδ.nonneg, le_max_left (0 : ℝ) (floydM δ)]
        exact (ENNReal.ofReal_le_ofReal hle).trans_lt hgp_ξ
      have hmin : ENNReal.ofReal (LX + 4 * δ + 2) <
          Metric.extGromovProduct oX (.inl oX (.ofVert w)) (.inr oX (e ξ₀)) +
            ENNReal.ofReal (2 * δ) :=
        (lt_min h1 h2).trans_le htri
      have hadd : ENNReal.ofReal (LX + 2 * δ) + ENNReal.ofReal (2 * δ) =
          ENNReal.ofReal (LX + 4 * δ) := by
        rw [← ENNReal.ofReal_add (by linarith [hδ.nonneg]) (by linarith [hδ.nonneg])]; ring_nf
      refine lt_of_add_lt_add_right (a := ENNReal.ofReal (2 * δ)) ?_
      rw [hadd]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hmin

/-- Global continuity of `floydHomotopy0` across all four boundary/interior/time regimes. -/
private lemma continuous_floydHomotopy0 {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist]
    {δ : ℝ} (hδ : Metric.IsGromovHyperbolicWith δ X.WithGraphDist) {d : ℕ}
    (hd : floydD0 δ ≤ d)
    [Fact (X.ripsComplex d).oneSkeleton.Connected]
    [Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist]
    (oR : (X.ripsComplex d).SimplicialMetric) :
    Continuous (floydHomotopy0 X hδ hd oR) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  by_cases ht₀ : t₀ = 0
  · subst ht₀
    rcases z₀.eq_inl_or_eq_inr with ⟨x₀, rfl⟩ | ⟨ξ₀, rfl⟩
    · exact continuousAt_floydHomotopy0_zero_inl X hδ hd oR x₀
    · exact continuousAt_floydHomotopy0_zero_inr X hδ hd oR ξ₀
  · rcases z₀.eq_inl_or_eq_inr with ⟨x₀, rfl⟩ | ⟨ξ₀, rfl⟩
    · exact continuousAt_floydHomotopy0_pos_inl X hδ hd oR t₀ ht₀ x₀
    · exact continuousAt_floydHomotopy0_pos_inr X hδ hd oR t₀ ht₀ ξ₀

/-- Linear path inside the closed simplex supporting `oR`, connecting `vertex R o` to `oR`. -/
private lemma exists_path_vertex_to_point {V : Type u} (K : AbstractSimplicialComplex V)
    [Fact K.oneSkeleton.Connected] (oR : K.SimplicialMetric) :
    ∃ γ : C(I, K.SimplicialMetric),
      γ 0 = AbstractSimplicialComplex.SimplicialMetric.vertex K (K.toWithGraphDist oR).toVert ∧
      γ 1 = oR := by
  classical
  let o : V := (K.toWithGraphDist oR).toVert
  have ho_mem : o ∈ oR.toRealization.1.support :=
    AbstractSimplicialComplex.toWithGraphDist_mem_support K oR
  let f : I → (V →₀ ℝ) := fun t ↦ (1 - (t : ℝ)) • Finsupp.single o (1 : ℝ) +
    (t : ℝ) • oR.toRealization.1
  have hf_mem : ∀ t : I, f t ∈ (AbstractSimplicialComplex.standardGeometricComplex K).space := by
    intro t
    rw [AbstractSimplicialComplex.mem_realization_iff]
    refine ⟨oR.toRealization.1.support,
      AbstractSimplicialComplex.support_mem K oR.toRealization, ?_⟩
    rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
    refine ⟨fun w ↦ ?_, ?_, ?_⟩
    · simp only [f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      refine add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) ?_)
        (mul_nonneg t.2.1 (AbstractSimplicialComplex.Realization.nonneg K oR.toRealization w))
      by_cases hwo : o = w <;> simp [hwo]
    · have h1 : ((1 - (t : ℝ)) • Finsupp.single o (1 : ℝ)).sum (fun _ s ↦ s) = 1 - (t : ℝ) := by
        rw [Finsupp.sum_smul_index (by simp)]
        simp [Finsupp.sum_single_index]
      have h2 : ((t : ℝ) • oR.toRealization.1).sum (fun _ s ↦ s) = (t : ℝ) := by
        rw [Finsupp.sum_smul_index (by simp)]
        simp only [← Finsupp.mul_sum]
        rw [AbstractSimplicialComplex.Realization.sum_eq_one K oR.toRealization, mul_one]
      have hadd : (f t).sum (fun _ s ↦ s) =
          ((1 - (t : ℝ)) • Finsupp.single o (1 : ℝ)).sum (fun _ s ↦ s) +
          ((t : ℝ) • oR.toRealization.1).sum (fun _ s ↦ s) :=
        Finsupp.sum_add_index (by simp) (by intros; simp)
      rw [hadd, h1, h2]; ring
    · intro w hw
      have hne : f t w ≠ 0 := Finsupp.mem_support_iff.mp hw
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hne
      by_cases hwo : o = w
      · exact hwo ▸ ho_mem
      · rw [Finsupp.single_eq_of_ne (Ne.symm hwo), mul_zero, zero_add] at hne
        exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
  let γR : I → K.SimplicialMetric := fun t ↦
    AbstractSimplicialComplex.SimplicialMetric.ofRealization ⟨f t, hf_mem t⟩
  have hγ_cont : Continuous γR := by
    rw [continuous_iff_continuousAt]
    intro t₀
    refine tendsto_simplicialMetric_of_finite_support K oR.toRealization.1.support
      (Filter.Eventually.of_forall fun t ↦ ?_) ?_ fun w _ ↦ ?_
    · intro w hw
      have hne : f t w ≠ 0 := Finsupp.mem_support_iff.mp hw
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hne
      by_cases hwo : o = w
      · exact hwo ▸ ho_mem
      · rw [Finsupp.single_eq_of_ne (Ne.symm hwo), mul_zero, zero_add] at hne
        exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    · intro w hw
      have hne : f t₀ w ≠ 0 := Finsupp.mem_support_iff.mp hw
      simp only [f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hne
      by_cases hwo : o = w
      · exact hwo ▸ ho_mem
      · rw [Finsupp.single_eq_of_ne (Ne.symm hwo), mul_zero, zero_add] at hne
        exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    · have hcont_w : Continuous (fun t : I ↦ (γR t).toRealization.1 w) := by
        have heq : (fun t : I ↦ (γR t).toRealization.1 w) = fun (t : I) ↦
            (1 - (t : ℝ)) * Finsupp.single o (1 : ℝ) w + (t : ℝ) * oR.toRealization.1 w := by
          ext t
          simp only [γR, f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        rw [heq]
        exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      exact hcont_w.continuousAt.tendsto
  refine ⟨⟨γR, hγ_cont⟩, ?_, ?_⟩
  · apply AbstractSimplicialComplex.SimplicialMetric.toRealization_injective
    apply Subtype.ext
    simp [γR, f, AbstractSimplicialComplex.SimplicialMetric.toRealization_vertex, o]
  · apply AbstractSimplicialComplex.SimplicialMetric.toRealization_injective
    apply Subtype.ext
    simp [γR, f]

/-- **Explicit $\mathcal{Z}$-Set Contraction of Rips Compactifications** (Bestvina–Mess 1991,
Theorem 1.2): for any connected, locally finite, Gromov hyperbolic simple graph `X`, there exists a
scale threshold `d₀ ≥ 1` such that for every `d ≥ d₀` and every basepoint
`oR : (X.ripsComplex d).SimplicialMetric`, there is a continuous homotopy `H` on
`Metric.GromovCompactification oR` with `H (0, z) = z`, `H (1, z) = inl oR oR`, and
`H (t, z) ∈ range (inl oR)` for all `t > 0` and all `z`. -/
theorem exists_zSetContraction_gromovCompactification_ripsComplex {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist] :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ (d : ℕ) (hd : 1 ≤ d), d₀ ≤ d →
      have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
        ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
      have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
        SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
      ∀ oR : (X.ripsComplex d).SimplicialMetric,
        ∃ H : C(I × Metric.GromovCompactification oR, Metric.GromovCompactification oR),
          (∀ z, H (0, z) = z) ∧
          (∀ z, H (1, z) = Metric.GromovCompactification.inl oR oR) ∧
          (∀ (t : I) (z : Metric.GromovCompactification oR),
            t ≠ 0 → H (t, z) ∈ Set.range (Metric.GromovCompactification.inl oR)) := by
  obtain ⟨δ, hδ⟩ :=
    Metric.IsGromovHyperbolic.exists_isGromovHyperbolicWith (X := X.WithGraphDist)
  refine ⟨floydD0 δ, one_le_floydD0 δ, fun d hd hle oR ↦ ?_⟩
  have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
    ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
  have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
    SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
  let R := X.ripsComplex d
  let o : V := (R.toWithGraphDist oR).toVert
  obtain ⟨γ, hγ0, hγ1⟩ := exists_path_vertex_to_point R oR
  let H₀ := floydHomotopy0 X hδ hle oR
  have hH₀_cont : Continuous H₀ := continuous_floydHomotopy0 X hδ hle oR
  have hH₀_one : ∀ z : Metric.GromovCompactification oR,
      H₀ (1, z) = Metric.GromovCompactification.inl oR
        (AbstractSimplicialComplex.SimplicialMetric.vertex R o) := fun z ↦ by
    unfold H₀ floydHomotopy0
    have h1ne : (1 : I) ≠ 0 := one_ne_zero
    simp only [h1ne, ↓reduceIte, Set.Icc.coe_one, sub_self, zero_div]
    congr 1
    apply AbstractSimplicialComplex.SimplicialMetric.toRealization_injective
    apply Subtype.ext
    rcases z.eq_inl_or_eq_inr with ⟨x, rfl⟩ | ⟨ξ, rfl⟩
    · rw [floydPhiRips_inl, floydPhiRealFinsupp_eq_single_o_of_nonpos X hδ o le_rfl]
      simp [AbstractSimplicialComplex.SimplicialMetric.toRealization_vertex, o]
    · rw [floydPhiRips_inr, floydPsi_of_nonpos X hδ o (by rw [floydK_eq]; linarith [hδ.nonneg])]
      simp [AbstractSimplicialComplex.SimplicialMetric.toRealization_vertex, o]
  let clamp1 : I → I := fun t ↦
    ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩
  let clamp2 : I → I := fun t ↦
    ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩
  have hclamp1_cont : Continuous clamp1 :=
    (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hclamp2_cont : Continuous clamp2 :=
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub
      continuous_const)).subtype_mk _
  let Hfun : I × Metric.GromovCompactification oR → Metric.GromovCompactification oR :=
    fun p ↦ if (p.1 : ℝ) ≤ 1 / 2 then H₀ (clamp1 p.1, p.2)
      else Metric.GromovCompactification.inl oR (γ (clamp2 p.1))
  have hH_cont : Continuous Hfun := by
    let F₁ : Set (I × Metric.GromovCompactification oR) := {p | (p.1 : ℝ) ≤ 1 / 2}
    let F₂ : Set (I × Metric.GromovCompactification oR) := {p | 1 / 2 ≤ (p.1 : ℝ)}
    have hF₁ : IsClosed F₁ :=
      isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hF₂ : IsClosed F₂ :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    have hcov : F₁ ∪ F₂ = Set.univ := by
      ext p; simp only [F₁, F₂, Set.mem_union, Set.mem_univ, iff_true]
      exact le_total (p.1 : ℝ) (1 / 2)
    have hcont1 : ContinuousOn (fun p : I × Metric.GromovCompactification oR ↦
        H₀ (clamp1 p.1, p.2)) F₁ :=
      (hH₀_cont.comp ((hclamp1_cont.comp continuous_fst).prodMk continuous_snd)).continuousOn
    have hcont2 : ContinuousOn (fun p : I × Metric.GromovCompactification oR ↦
        Metric.GromovCompactification.inl oR (γ (clamp2 p.1))) F₂ :=
      ((Metric.isOpenEmbedding_inl oR).continuous.comp
        (γ.continuous.comp (hclamp2_cont.comp continuous_fst))).continuousOn
    have hagree : ∀ p ∈ F₁ ∩ F₂, H₀ (clamp1 p.1, p.2) =
        Metric.GromovCompactification.inl oR (γ (clamp2 p.1)) := by
      rintro ⟨t, z⟩ ⟨h1, h2⟩
      have hhalf : (t : ℝ) = 1 / 2 := le_antisymm h1 h2
      have hc1 : clamp1 t = 1 := Subtype.ext (by simp [clamp1, hhalf])
      have hc2 : clamp2 t = 0 := Subtype.ext (by simp [clamp2, hhalf])
      rw [hc1, hc2, hH₀_one z, hγ0]
    have hH_on_F₁ : Set.EqOn Hfun (fun p ↦ H₀ (clamp1 p.1, p.2)) F₁ := by
      intro p hp
      have hp' : (p.1 : ℝ) ≤ 1 / 2 := hp
      simp only [Hfun, hp', ↓reduceIte]
    have hH_on_F₂ : Set.EqOn Hfun (fun p ↦ Metric.GromovCompactification.inl oR (γ (clamp2 p.1)))
        F₂ := by
      intro p hp
      unfold Hfun
      split_ifs with hle
      · exact hagree p ⟨hle, hp⟩
      · rfl
    rw [← continuousOn_univ, ← hcov]
    exact ContinuousOn.union_of_isClosed (hcont1.congr hH_on_F₁) (hcont2.congr hH_on_F₂) hF₁ hF₂
  refine ⟨⟨Hfun, hH_cont⟩, fun z ↦ ?_, fun z ↦ ?_, fun t z ht ↦ ?_⟩
  · have hle : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have hc1 : clamp1 0 = 0 := Subtype.ext (by simp [clamp1])
    simp only [ContinuousMap.coe_mk, Hfun, hle, ↓reduceIte, hc1]
    unfold H₀ floydHomotopy0; simp
  · have hnot : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have hc2 : clamp2 1 = 1 := Subtype.ext (by simp [clamp2]; norm_num)
    simp only [ContinuousMap.coe_mk, Hfun, hnot, ↓reduceIte, hc2, hγ1]
  · simp only [ContinuousMap.coe_mk, Hfun]
    split_ifs with hle
    · have ht_pos : (0 : ℝ) < (t : ℝ) :=
        lt_of_le_of_ne t.2.1 (Ne.symm (Subtype.coe_ne_coe.mpr ht))
      have hc1_ne : clamp1 t ≠ 0 := by
        intro h0
        have hval : min 1 (2 * (t : ℝ)) = 0 := congrArg Subtype.val h0
        have hpos : (0 : ℝ) < min 1 (2 * (t : ℝ)) := lt_min zero_lt_one (by linarith)
        linarith
      unfold H₀ floydHomotopy0
      simp only [hc1_ne, ↓reduceIte]
      exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- **Rips Compactification Contractibility** (Bestvina–Mess 1991, Theorem 1.2): for any connected,
locally finite, Gromov hyperbolic simple graph `X`, there exists `d₀ ≥ 1` such that for all
`d ≥ d₀` and every basepoint `oR : (X.ripsComplex d).SimplicialMetric`,
`Metric.GromovCompactification oR` is contractible. -/
theorem exists_contractibleSpace_gromovCompactification_ripsComplex {V : Type u} (X : SimpleGraph V)
    [hconn : Fact X.Connected] [X.LocallyFinite] [Metric.IsGromovHyperbolic X.WithGraphDist] :
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ ∀ (d : ℕ) (hd : 1 ≤ d), d₀ ≤ d →
      have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
        ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
      have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
        SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
      ∀ oR : (X.ripsComplex d).SimplicialMetric,
        ContractibleSpace (Metric.GromovCompactification oR) := by
  obtain ⟨d₀, hd₀, hZ⟩ := exists_zSetContraction_gromovCompactification_ripsComplex X
  refine ⟨d₀, hd₀, fun d hd hle oR ↦ ?_⟩
  have _ : Fact (X.ripsComplex d).oneSkeleton.Connected :=
    ⟨SimpleGraph.oneSkeleton_ripsComplex_connected X hconn.out hd⟩
  have _ : Metric.IsGromovHyperbolic (X.ripsComplex d).oneSkeleton.WithGraphDist :=
    SimpleGraph.isGromovHyperbolic_oneSkeleton_ripsComplex X hd
  obtain ⟨H, h0, h1, _⟩ := hZ d hd hle oR
  exact (contractible_iff_id_nullhomotopic _).mpr
    ⟨Metric.GromovCompactification.inl oR oR,
      ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }⟩⟩

end RipsCompactificationContraction

end PaperLib
