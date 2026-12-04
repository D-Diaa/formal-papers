module

public import PaperLib.Analysis.MetricGraph.Metric
public import PaperLib.Probability.Diffusion.ScaleSpeed
public import PaperLib.Probability.MetricGraphSkewDiffusion.KirchhoffOperator

/-!
# Natural-Scale Straightening of Metric-Graph Skew Diffusions

One-dimensional Feller natural-scale monotonicity on bounded intervals, the natural-scale
straightened metric multigraph `scaleStraightenedGraph`, the straightening bijection and
homeomorphism `scaleStraighteningEquiv` / `scaleStraighteningHomeomorph`, drift elimination under
natural-scale coordinate changes, and the vertex Kirchhoff flux rescaling law.

## Main declarations

- `MetricGraph.strictMonoOn_scaleFunction_Icc`, `MetricGraph.scaleFunction_pos_of_pos`,
  `MetricGraph.scaleFunction_mem_Ioo`, `MetricGraph.surjOn_scaleFunction_Ioo`
- `MetricGraph.scaleStraightenedGraph`, `MetricGraph.scaleOpenIntervalEquiv`,
  `MetricGraph.isPreconnected_scaleStraightenedGraph_iff`,
  `MetricGraph.isConnected_scaleStraightenedGraph_iff`, `MetricGraph.scaleStraighteningEquiv`,
  `MetricGraph.scaleStraighteningEquiv_edgeMap`,
  `MetricGraph.image_closedEdgeSet_scaleStraighteningEquiv`,
  `MetricGraph.continuous_scaleStraighteningEquiv`, `MetricGraph.scaleStraighteningHomeomorph`
- `MetricGraph.diffusionGenerator_profile_comp_scaleFunction`,
  `MetricGraph.diffusionGenerator_comp_scaleStraightening`,
  `MetricGraph.harmonic_comp_scaleStraightening_iff`,
  `MetricGraph.outwardDeriv_comp_scaleStraighteningEquiv_outEdge`,
  `MetricGraph.outwardDeriv_comp_scaleStraighteningEquiv_inEdge`,
  `MetricGraph.scaleRescaledWeight`, `MetricGraph.kirchhoffFlux_comp_scaleStraighteningEquiv`
-/

@[expose] public section

open Set Filter Topology ProbabilityTheory Real
open scoped ContDiff

namespace MetricGraph

variable {V BEdge Ray : Type*}

private lemma exists_pos_extension_on_Icc (b : ℝ → ℝ) {a : ℝ → ℝ} (ha : Continuous a) {L : ℝ}
    (hL : 0 ≤ L) (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) : ∃ (a' : ℝ → ℝ) (l r : ℝ), Continuous a' ∧
    (∀ s, 0 < a' s) ∧ l < 0 ∧ L < r ∧ (∀ s ∈ Ioo l r, a' s = a s) ∧ (∀ s ∈ Ioo l r, scaleDeriv b
    a' 0 s = scaleDeriv b a 0 s) ∧ ∀ s ∈ Ioo l r, scaleFunction b a' 0 s = scaleFunction b a 0 s :=
    by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL) ha.continuousOn
  have hca : ∀ s ∈ Icc 0 L, a t₀ / 2 < a s := fun s hs ↦
    (half_lt_self (ha_pos t₀ ht₀)).trans_le (isMinOn_iff.mp hmin s hs)
  have hU : IsOpen {s | a t₀ / 2 < a s} := isOpen_lt continuous_const ha
  obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.mp hU 0 (hca 0 ⟨le_rfl, hL⟩)
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp hU L (hca L ⟨hL, le_rfl⟩)
  have ha'_eq : ∀ s ∈ Ioo (-ε₀) (L + ε₁), max (a t₀ / 2) (a s) = a s := fun s hs ↦ max_eq_right <|
    if hs0 : s < 0 then (hb₀ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith
      [hs.1], by linarith⟩)).le
    else if hsL : s ≤ L then (hca s ⟨not_lt.mp hs0, hsL⟩).le
    else (hb₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith
      [hs.2]⟩)).le
  have huJ {s u : ℝ} (hs : s ∈ Ioo (-ε₀) (L + ε₁)) (hu : u ∈ uIcc 0 s) : u ∈ Ioo (-ε₀) (L + ε₁) :=
    ⟨(lt_min (neg_lt_zero.mpr hε₀) hs.1).trans_le hu.1,
      hu.2.trans_lt (max_lt (hL.trans_lt (lt_add_of_pos_right L hε₁)) hs.2)⟩
  have hsd : ∀ s ∈ Ioo (-ε₀) (L + ε₁), scaleDeriv b (fun z ↦ max (a t₀ / 2) (a z)) 0 s =
      scaleDeriv b a 0 s := fun s hs ↦ by
    rw [scaleDeriv_apply, scaleDeriv_apply]; exact congrArg (fun z ↦ Real.exp (-z)) <|
      intervalIntegral.integral_congr fun u hu ↦ by rw [ha'_eq u (huJ hs hu)]
  refine ⟨fun z ↦ max (a t₀ / 2) (a z), -ε₀, L + ε₁, continuous_const.max ha, fun _ ↦ (half_pos
    (ha_pos t₀ ht₀)).trans_le (le_max_left _ _), neg_lt_zero.mpr hε₀, lt_add_of_pos_right L hε₁,
    ha'_eq, hsd, fun s hs ↦ ?_⟩
  rw [scaleFunction_apply, scaleFunction_apply]
  exact intervalIntegral.integral_congr fun y hy ↦ hsd y (huJ hs hy)

/-- Strict monotonicity of the Feller scale function $S_{b, a, 0}$ on $[0, L]$ when $a > 0$ on
$[0, L]$. -/
lemma strictMonoOn_scaleFunction_Icc {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a) {L : ℝ}
    (hL : 0 ≤ L) (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) : StrictMonoOn (scaleFunction b a 0) (Icc 0 L)
    := by
  obtain ⟨a', l, r, ha', ha'_pos, hl, hr, _, _, hS⟩ := exists_pos_extension_on_Icc b ha hL ha_pos
  exact fun x hx y hy hxy ↦ by
    rw [← hS x ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩, ← hS y ⟨hl.trans_le hy.1, hy.2.trans_lt hr⟩]
    exact strictMono_scaleFunction hb ha' ha'_pos 0 hxy

/-- Strict positivity $S_{b, a, 0}(L) > 0$ for $L > 0$ when $a > 0$ on $[0, L]$. -/
lemma scaleFunction_pos_of_pos {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a) {L : ℝ}
    (hL : 0 < L) (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) : 0 < scaleFunction b a 0 L := by
  simpa [scaleFunction_self] using
    strictMonoOn_scaleFunction_Icc hb ha hL.le ha_pos ⟨le_rfl, hL.le⟩ ⟨hL.le, le_rfl⟩ hL

/-- The Feller scale function maps the open interval $(0, L)$ into $(0, S_{b, a, 0}(L))$. -/
lemma scaleFunction_mem_Ioo {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a) {L : ℝ}
    (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) {t : ℝ} (ht : t ∈ Ioo 0 L) :
    scaleFunction b a 0 t ∈ Ioo 0 (scaleFunction b a 0 L) := by
  have hL : 0 ≤ L := (ht.1.trans ht.2).le
  have hsm := strictMonoOn_scaleFunction_Icc hb ha hL ha_pos
  refine ⟨?_, hsm ⟨ht.1.le, ht.2.le⟩ ⟨hL, le_rfl⟩ ht.2⟩
  simpa [scaleFunction_self] using hsm ⟨le_rfl, hL⟩ ⟨ht.1.le, ht.2.le⟩ ht.1

private lemma scaleFunction_mem_Icc {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a) {L : ℝ}
    (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) {t : ℝ} (ht : t ∈ Icc 0 L) :
    scaleFunction b a 0 t ∈ Icc 0 (scaleFunction b a 0 L) := by
  have hL : 0 ≤ L := ht.1.trans ht.2
  have hmo := (strictMonoOn_scaleFunction_Icc hb ha hL ha_pos).monotoneOn
  exact ⟨by simpa [scaleFunction_self] using hmo ⟨le_rfl, hL⟩ ht ht.1, hmo ht ⟨hL, le_rfl⟩ ht.2⟩

private lemma hasDerivAt_scaleFunction_of_mem_Icc {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) {L : ℝ} (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) {t : ℝ} (ht : t ∈ Icc 0 L) :
    HasDerivAt (scaleFunction b a 0) (scaleDeriv b a 0 t) t := by
  obtain ⟨a', l, r, ha', ha'_pos, hl, hr, _, hsd, hS⟩ :=
    exists_pos_extension_on_Icc b ha (ht.1.trans ht.2) ha_pos
  have htJ : t ∈ Ioo l r := ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩; rw [← hsd t htJ]
  exact (hasDerivAt_scaleFunction hb ha' ha'_pos 0 t).congr_of_eventuallyEq
    (eventuallyEq_of_mem (Ioo_mem_nhds htJ.1 htJ.2) fun z hz ↦ (hS z hz).symm)

private lemma continuousOn_scaleDeriv_Icc {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    {L : ℝ} (hL : 0 ≤ L) (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) :
    ContinuousOn (scaleDeriv b a 0) (Icc 0 L) := by
  obtain ⟨a', l, r, ha', ha'_pos, hl, hr, _, hsd, _⟩ := exists_pos_extension_on_Icc b ha hL ha_pos
  exact (continuous_scaleDeriv hb ha' ha'_pos 0).continuousOn.congr fun t ht ↦
    (hsd t ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩).symm

section ScaleStraightening

variable (G : MetricGraph V BEdge Ray)

/-- Natural-scale straightened metric graph $\widetilde{\mathcal{G}}_{b,a}$ on $(V, BEdge,
\emptyset)$ with edge lengths $\widetilde{\ell}_e = S_{b_e, a_e, 0}(\ell_e) > 0$. -/
noncomputable def scaleStraightenedGraph (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha :
    ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) : MetricGraph V
    BEdge Empty := ofEdgeLen G.src G.tgt (fun e ↦ scaleFunction (bE e) (aE e) 0 (G.edgeLen e))
    (fun e ↦ scaleFunction_pos_of_pos (hb e) (ha e) (G.edgeLen_pos e) (ha_pos e)) Empty.elim

/-- Definitional unfolding of `scaleStraightenedGraph`. -/
lemma scaleStraightenedGraph_def (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀ e,
    Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) :
    G.scaleStraightenedGraph bE aE hb ha ha_pos = ofEdgeLen G.src G.tgt
      (fun e ↦ scaleFunction (bE e) (aE e) 0 (G.edgeLen e))
      (fun e ↦ scaleFunction_pos_of_pos (hb e) (ha e) (G.edgeLen_pos e) (ha_pos e))
      Empty.elim := rfl

/-- `scaleStraightenedGraph` has the same edge-source map as `G`. -/
@[simp, grind =] lemma scaleStraightenedGraph_src (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE
    e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) :
    (G.scaleStraightenedGraph bE aE hb ha ha_pos).src = G.src := rfl

/-- `scaleStraightenedGraph` has the same edge-target map as `G`. -/
@[simp, grind =] lemma scaleStraightenedGraph_tgt (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE
    e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) :
    (G.scaleStraightenedGraph bE aE hb ha ha_pos).tgt = G.tgt := rfl

/-- Edge length of `e` in `scaleStraightenedGraph` equals $S_{b_e, a_e, 0}(\ell_e)$. -/
@[simp, grind =] lemma scaleStraightenedGraph_edgeLen (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous
    (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) (e :
    BEdge) : (G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeLen e = scaleFunction (bE e) (aE e) 0
    (G.edgeLen e) := rfl

/-- Surjectivity of $S_{b, a, 0}$ from $(0, L)$ onto $(0, S_{b, a, 0}(L))$. -/
lemma surjOn_scaleFunction_Ioo {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a) {L : ℝ} (hL : 0
    ≤ L) (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) : SurjOn (scaleFunction b a 0) (Ioo 0 L) (Ioo 0
    (scaleFunction b a 0 L)) := by
  have himg : scaleFunction b a 0 '' Ioo 0 L = Ioo 0 (scaleFunction b a 0 L) := by
    simpa [scaleFunction_self] using ContinuousOn.image_Ioo_of_strictMonoOn hL (fun t ht ↦
      (hasDerivAt_scaleFunction_of_mem_Icc hb ha ha_pos ht).continuousAt.continuousWithinAt)
      (strictMonoOn_scaleFunction_Icc hb ha hL ha_pos)
  exact himg ▸ surjOn_image (scaleFunction b a 0) (Ioo 0 L)

/-- Feller natural-scale bijection between $(0, L)$ and $(0, S_{b,a,0}(L))$. -/
noncomputable def scaleOpenIntervalEquiv {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a) {L :
    ℝ} (hL : 0 ≤ L) (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) : Ioo (0 : ℝ) L ≃ Ioo (0 : ℝ) (scaleFunction b
    a 0 L) where
  toFun t := ⟨scaleFunction b a 0 t.1, scaleFunction_mem_Ioo hb ha ha_pos t.2⟩
  invFun s := ⟨Classical.choose (surjOn_scaleFunction_Ioo hb ha hL ha_pos s.2),
    (Classical.choose_spec (surjOn_scaleFunction_Ioo hb ha hL ha_pos s.2)).1⟩
  left_inv t := by
    let h := Classical.choose_spec (surjOn_scaleFunction_Ioo hb ha hL ha_pos
      (scaleFunction_mem_Ioo hb ha ha_pos t.2))
    exact Subtype.ext <| (strictMonoOn_scaleFunction_Icc hb ha hL ha_pos).injOn
      ⟨h.1.1.le, h.1.2.le⟩ ⟨t.2.1.le, t.2.2.le⟩ h.2
  right_inv s :=
    Subtype.ext (Classical.choose_spec (surjOn_scaleFunction_Ioo hb ha hL ha_pos s.2)).2

/-- Underlying real coordinate of `scaleOpenIntervalEquiv` is `scaleFunction b a 0`. -/
@[simp] lemma scaleOpenIntervalEquiv_apply_coe {b a : ℝ → ℝ} (hb : Continuous b) (ha : Continuous a)
    {L : ℝ} (hL : 0 ≤ L) (ha_pos : ∀ t ∈ Icc 0 L, 0 < a t) (t : Ioo (0 : ℝ) L) :
    (scaleOpenIntervalEquiv hb ha hL ha_pos t).1 = scaleFunction b a 0 t.1 := rfl

private def walkMapSrcTgtEq {Ray₁ Ray₂ : Type*} {G₁ : MetricGraph V BEdge Ray₁}
    {G₂ : MetricGraph V BEdge Ray₂} (hs_eq : G₂.src = G₁.src) (ht_eq : G₂.tgt = G₁.tgt) :
    ∀ {u v : V}, G₁.Walk u v → G₂.Walk u v
  | _, _, .nil u => .nil u
  | _, _, .consFwd e hs ht p => .consFwd e ((congrFun hs_eq e).trans hs)
      ((congrFun ht_eq e).trans ht) (walkMapSrcTgtEq hs_eq ht_eq p)
  | _, _, .consBwd e ht hs p => .consBwd e ((congrFun ht_eq e).trans ht)
      ((congrFun hs_eq e).trans hs) (walkMapSrcTgtEq hs_eq ht_eq p)

/-- Walk-preconnectedness of `scaleStraightenedGraph` is equivalent to that of `G`. -/
lemma isPreconnected_scaleStraightenedGraph_iff (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE
    e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) :
    (G.scaleStraightenedGraph bE aE hb ha ha_pos).IsPreconnected ↔ G.IsPreconnected :=
  ⟨fun h u v ↦ let ⟨p⟩ := h u v;
    ⟨walkMapSrcTgtEq (G₁ := G.scaleStraightenedGraph bE aE hb ha ha_pos) (G₂ := G) rfl rfl p⟩,
   fun h u v ↦ let ⟨p⟩ := h u v;
    ⟨walkMapSrcTgtEq (G₁ := G) (G₂ := G.scaleStraightenedGraph bE aE hb ha ha_pos) rfl rfl p⟩⟩

/-- Connectedness of `scaleStraightenedGraph` is equivalent to connectedness of `G`. -/
lemma isConnected_scaleStraightenedGraph_iff (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e))
    (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) :
    (G.scaleStraightenedGraph bE aE hb ha ha_pos).IsConnected ↔ G.IsConnected := and_congr Iff.rfl
    (G.isPreconnected_scaleStraightenedGraph_iff bE aE hb ha ha_pos)

/-- Scoped `Fact IsPreconnected` on `G.scaleStraightenedGraph`. -/
scoped instance instFactIsPreconnectedScaleStraightenedGraph [Fact G.IsPreconnected] (bE aE : BEdge
    → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0
    (G.edgeLen e), 0 < aE e t) :
    Fact (G.scaleStraightenedGraph bE aE hb ha ha_pos).IsPreconnected :=
  ⟨(G.isPreconnected_scaleStraightenedGraph_iff bE aE hb ha ha_pos).mpr Fact.out⟩

/-- Scoped `Fact IsConnected` on `G.scaleStraightenedGraph`. -/
scoped instance instFactIsConnectedScaleStraightenedGraph [Fact G.IsConnected] (bE aE : BEdge → ℝ →
    ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e))
    (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) :
    Fact (G.scaleStraightenedGraph bE aE hb ha ha_pos).IsConnected :=
  ⟨(G.isConnected_scaleStraightenedGraph_iff bE aE hb ha ha_pos).mpr Fact.out⟩

/-- Natural-scale point bijection $\Sigma_{b,a} : G.\mathrm{Point} \simeq
\widetilde{\mathcal{G}}_{b,a}.\mathrm{Point}$ fixing vertices and mapping $(e,t)$ to $(e,
S_{b_e,a_e,0}(t))$. -/
noncomputable def scaleStraighteningEquiv [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e,
    Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 <
    aE e t) : G.Point ≃ (G.scaleStraightenedGraph bE aE hb ha ha_pos).Point where
  toFun | .vertex v => .vertex v | .ray r _ => False.elim (IsEmpty.false r)
        | .edge e t => .edge e (scaleOpenIntervalEquiv (hb e) (ha e) (G.edgeLen_nonneg e) (ha_pos e)
            t)
  invFun | .vertex v => .vertex v | .ray r _ => Empty.elim r
         | .edge e s => .edge e
             ((scaleOpenIntervalEquiv (hb e) (ha e) (G.edgeLen_nonneg e) (ha_pos e)).symm s)
  left_inv | .vertex _ => rfl | .ray r _ => False.elim (IsEmpty.false r)
           | .edge e t => congrArg (Point.edge e) ((scaleOpenIntervalEquiv (hb e) (ha e)
               (G.edgeLen_nonneg e) (ha_pos e)).symm_apply_apply t)
  right_inv | .vertex _ => rfl | .ray r _ => Empty.elim r
            | .edge e s => congrArg (Point.edge e) ((scaleOpenIntervalEquiv (hb e) (ha e)
                (G.edgeLen_nonneg e) (ha_pos e)).apply_symm_apply s)

/-- Casewise formula for `scaleStraighteningEquiv` on vertices and open edges. -/
lemma scaleStraighteningEquiv_def [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE
    e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) (x :
    G.Point) : G.scaleStraighteningEquiv bE aE hb ha ha_pos x = match x with
      | .vertex v => .vertex v | .ray r _ => False.elim (IsEmpty.false r)
      | .edge e t => .edge e
          ⟨scaleFunction (bE e) (aE e) 0 t.1, scaleFunction_mem_Ioo (hb e) (ha e) (ha_pos e) t.2⟩ :=
  by cases x with | vertex _ | edge _ _ => rfl | ray r _ => exact False.elim (IsEmpty.false r)

/-- `scaleStraighteningEquiv` fixes every vertex. -/
@[simp, grind =] lemma scaleStraighteningEquiv_vertex [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb : ∀
    e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0
    < aE e t) (v : V) : G.scaleStraighteningEquiv bE aE hb ha ha_pos (.vertex v) = .vertex v := rfl

/-- The inverse of `scaleStraighteningEquiv` fixes every vertex. -/
@[simp, grind =] lemma scaleStraighteningEquiv_symm_vertex [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb
    : ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen
    e), 0 < aE e t) (v : V) : (G.scaleStraighteningEquiv bE aE hb ha ha_pos).symm (.vertex v) =
    .vertex v := rfl

/-- Action of `scaleStraighteningEquiv` on an interior edge point `.edge e t`. -/
@[simp, grind =] lemma scaleStraighteningEquiv_edge [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e,
    Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 <
    aE e t) (e : BEdge) (t : Ioo (0 : ℝ) (G.edgeLen e)) : G.scaleStraighteningEquiv bE aE hb ha
    ha_pos (.edge e t) = .edge e ⟨scaleFunction (bE e) (aE e) 0 t.1, scaleFunction_mem_Ioo (hb e)
    (ha e) (ha_pos e) t.2⟩ := rfl

/-- Closed-edge action of `scaleStraighteningEquiv` on $[0, \ell_e]$. -/
@[simp, grind =] theorem scaleStraighteningEquiv_edgeMap [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb :
    ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e),
    0 < aE e t) (e : BEdge) {t : ℝ} (ht : t ∈ Icc 0 (G.edgeLen e)) : G.scaleStraighteningEquiv bE aE
    hb ha ha_pos (G.edgeMap e t) = (G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeMap e
    (scaleFunction (bE e) (aE e) 0 t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [scaleFunction_self]
  · rcases eq_or_lt_of_le ht.2 with rfl | htl
    · rw [G.edgeMap_edgeLen, scaleStraighteningEquiv_vertex]
      exact ((G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeMap_edgeLen e).symm
    · rw [G.edgeMap_of_mem_Ioo e ⟨ht0, htl⟩, scaleStraighteningEquiv_edge, (G.scaleStraightenedGraph
        bE aE hb ha ha_pos).edgeMap_of_mem_Ioo e (scaleFunction_mem_Ioo (hb e) (ha e) (ha_pos e)
        ⟨ht0, htl⟩)]

/-- Image of each closed edge under `scaleStraighteningEquiv` is the straightened closed edge. -/
theorem image_closedEdgeSet_scaleStraighteningEquiv [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e,
    Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 <
    aE e t) (e : BEdge) : G.scaleStraighteningEquiv bE aE hb ha ha_pos '' G.closedEdgeSet e =
    (G.scaleStraightenedGraph bE aE hb ha ha_pos).closedEdgeSet e := by
  have himg : scaleFunction (bE e) (aE e) 0 '' Icc 0 (G.edgeLen e) =
      Icc 0 (scaleFunction (bE e) (aE e) 0 (G.edgeLen e)) := by
    simpa [scaleFunction_self] using ContinuousOn.image_Icc_of_monotoneOn (G.edgeLen_nonneg e) (fun
      t ht ↦ (hasDerivAt_scaleFunction_of_mem_Icc (hb e) (ha e) (ha_pos e)
      ht).continuousAt.continuousWithinAt) (strictMonoOn_scaleFunction_Icc (hb e) (ha e)
      (G.edgeLen_nonneg e) (ha_pos e)).monotoneOn
  ext y; simp only [mem_image, mem_closedEdgeSet_iff, scaleStraightenedGraph_edgeLen]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨scaleFunction (bE e) (aE e) 0 t, himg ▸ mem_image_of_mem _
      ht, (G.scaleStraighteningEquiv_edgeMap bE aE hb ha ha_pos e ht).symm⟩
  · rintro ⟨_, hs, rfl⟩; obtain ⟨t, ht, rfl⟩ := himg ▸ hs
    exact ⟨G.edgeMap e t, ⟨t, ht, rfl⟩, G.scaleStraighteningEquiv_edgeMap bE aE hb ha ha_pos e ht⟩

/-- Continuity of `scaleStraighteningEquiv` on a finite connected ray-free metric multigraph. -/
theorem continuous_scaleStraighteningEquiv [Finite BEdge] [IsEmpty Ray] [Fact G.IsConnected] (bE aE
    : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t
    ∈ Icc 0 (G.edgeLen e), 0 < aE e t) : Continuous (G.scaleStraighteningEquiv bE aE hb ha ha_pos)
    := by
  classical
  cases nonempty_fintype BEdge; have hconn : G.IsConnected := Fact.out
  let G' := G.scaleStraightenedGraph bE aE hb ha ha_pos
  by_cases hE : Nonempty BEdge
  · obtain ⟨e₀⟩ := hE
    let K (e : BEdge) : ℝ := sSup (scaleDeriv (bE e) (aE e) 0 '' Icc 0 (G.edgeLen e))
    have hbdd (e : BEdge) : BddAbove (scaleDeriv (bE e) (aE e) 0 '' Icc 0 (G.edgeLen e)) :=
      (isCompact_Icc.image_of_continuousOn (continuousOn_scaleDeriv_Icc (hb e) (ha e)
        (G.edgeLen_nonneg e) (ha_pos e))).bddAbove
    have hK0 (e : BEdge) : 0 ≤ K e := (scaleDeriv_pos (bE e) (aE e) 0 0).le.trans <| le_csSup
      (hbdd e) (mem_image_of_mem _ ⟨le_rfl, G.edgeLen_nonneg e⟩)
    let M : ℝ := Finset.univ.sup' ⟨e₀, Finset.mem_univ e₀⟩ K
    have hM0 : 0 ≤ M := (hK0 e₀).trans (Finset.le_sup' K (Finset.mem_univ e₀))
    have hedge (e : BEdge) {s t : ℝ} (hs : s ∈ Icc 0 (G.edgeLen e)) (ht : t ∈ Icc 0 (G.edgeLen e)) :
        dist (G.scaleStraighteningEquiv bE aE hb ha ha_pos (G.edgeMap e t))
          (G.scaleStraighteningEquiv bE aE hb ha ha_pos (G.edgeMap e s)) ≤ M * |t - s| := by
      rw [G.scaleStraighteningEquiv_edgeMap bE aE hb ha ha_pos e ht,
        G.scaleStraighteningEquiv_edgeMap bE aE hb ha ha_pos e hs]
      have h1 := G'.dist_edgeMap_le e (scaleFunction (bE e) (aE e) 0 t)
        (scaleFunction (bE e) (aE e) 0 s); rw [abs_sub_comm] at h1
      have hmvt : ‖scaleFunction (bE e) (aE e) 0 t - scaleFunction (bE e) (aE e) 0 s‖ ≤
          K e * ‖t - s‖ := Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz ↦
        (hasDerivAt_scaleFunction_of_mem_Icc (hb e) (ha e) (ha_pos e) hz).differentiableAt)
        (fun z hz ↦ by
          rw [(hasDerivAt_scaleFunction_of_mem_Icc (hb e) (ha e) (ha_pos e) hz).deriv,
            Real.norm_of_nonneg (scaleDeriv_pos (bE e) (aE e) 0 z).le]
          exact le_csSup (hbdd e) (mem_image_of_mem _ hz)) (convex_Icc 0 (G.edgeLen e)) hs ht
      simp only [Real.norm_eq_abs] at hmvt
      exact h1.trans (hmvt.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' K (Finset.mem_univ e))
        (abs_nonneg _)))
    have hseg {x y : G.Point} (γ : G.SegWalk x y) : dist (G.scaleStraighteningEquiv bE aE hb ha
        ha_pos x) (G.scaleStraighteningEquiv bE aE hb ha ha_pos y) ≤ M * γ.length := by
      induction γ with
      | nil _ => simp
      | edgeSeg e s t hs ht _ ih => exact (dist_triangle _ (G.scaleStraighteningEquiv bE aE hb ha
          ha_pos (G.edgeMap e t)) _).trans ((add_le_add (by rw [dist_comm]; exact hedge e hs ht)
          ih).trans_eq (mul_add M _ _).symm)
      | raySeg r _ _ _ _ _ _ => exact False.elim (IsEmpty.false r)
    refine (LipschitzWith.of_dist_le_mul (K := ⟨M, hM0⟩) fun x y ↦ ?_).continuous
    by_cases hMz : M = 0
    · obtain ⟨γ⟩ := exists_segWalk hconn.isPreconnected x y
      exact (hseg γ).trans_eq (by change M * γ.length = M * dist x y; simp [hMz])
    · have hMp : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hMz)
      exact (div_le_iff₀' hMp).mp <| G.le_dist_iff_segWalk.mpr fun γ ↦ (div_le_iff₀' hMp).mpr
        (hseg γ)
  · rw [not_nonempty_iff] at hE; obtain ⟨v₀⟩ := hconn.1
    have : Subsingleton G.Point := ⟨by
      rintro (v₁ | ⟨e, _⟩ | ⟨r, _⟩) (v₂ | ⟨e, _⟩ | ⟨r, _⟩)
      · obtain ⟨p₁⟩ := hconn.2 v₀ v₁; obtain ⟨p₂⟩ := hconn.2 v₀ v₂
        rcases p₁ with _ | ⟨e, _⟩ | ⟨e, _⟩ <;> rcases p₂ with _ | ⟨e', _⟩ | ⟨e', _⟩ <;>
          first | rfl | exact False.elim (IsEmpty.false e) | exact False.elim (IsEmpty.false e')
      all_goals first | exact False.elim (IsEmpty.false e) | exact False.elim (IsEmpty.false r)⟩
    exact continuous_of_discreteTopology

/-- Natural-scale homeomorphism $\Sigma_{b,a} : G.\mathrm{Point} \simeq_t
\widetilde{\mathcal{G}}_{b,a}.\mathrm{Point}$ on a finite connected compact metric multigraph. -/
noncomputable def scaleStraighteningHomeomorph [Finite BEdge] [IsEmpty Ray] [Fact G.IsConnected] (bE
    aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀
    t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) : G.Point ≃ₜ (G.scaleStraightenedGraph bE aE hb ha
    ha_pos).Point := by
  have : Fact G.IsCompactGraph := ⟨⟨inferInstance, inferInstance⟩⟩
  have : CompactSpace G.Point := G.compactSpace_of_isCompactGraph
  exact Continuous.homeoOfEquivCompactToT2 (f := G.scaleStraighteningEquiv bE aE hb ha ha_pos)
    (G.continuous_scaleStraighteningEquiv bE aE hb ha ha_pos)

/-- Underlying equivalence of `scaleStraighteningHomeomorph` is `scaleStraighteningEquiv`. -/
@[simp] lemma scaleStraighteningHomeomorph_toEquiv [Finite BEdge] [IsEmpty Ray] [Fact G.IsConnected]
    (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀
    e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) : (G.scaleStraighteningHomeomorph bE aE hb ha
    ha_pos).toEquiv = G.scaleStraighteningEquiv bE aE hb ha ha_pos := rfl

/-- `scaleStraighteningHomeomorph` fixes every vertex. -/
@[simp, grind =] lemma scaleStraighteningHomeomorph_vertex [Finite BEdge] [IsEmpty Ray] [Fact
    G.IsConnected] (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE
    e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) (v : V) :
    G.scaleStraighteningHomeomorph bE aE hb ha ha_pos (.vertex v) = .vertex v := rfl

/-- Closed-edge action of `scaleStraighteningHomeomorph` on $[0, \ell_e]$. -/
@[simp, grind =] lemma scaleStraighteningHomeomorph_edgeMap [Finite BEdge] [IsEmpty Ray] [Fact
    G.IsConnected] (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE
    e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) (e : BEdge) {t : ℝ} (ht : t ∈ Icc 0
    (G.edgeLen e)) : G.scaleStraighteningHomeomorph bE aE hb ha ha_pos (G.edgeMap e t) =
    (G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeMap e (scaleFunction (bE e) (aE e) 0 t) :=
  G.scaleStraighteningEquiv_edgeMap bE aE hb ha ha_pos e ht

end ScaleStraightening

section ScaleTransformations

variable (G : MetricGraph V BEdge Ray)

private lemma diffusionGenerator_eq_of_eqOn_Ioo (b : ℝ → ℝ) {a₁ a₂ f₁ f₂ : ℝ → ℝ} {l r t : ℝ}
    (ht : t ∈ Ioo l r) (ha : a₁ t = a₂ t) (hf : ∀ z ∈ Ioo l r, f₁ z = f₂ z) :
    diffusionGenerator b a₁ f₁ t = diffusionGenerator b a₂ f₂ t := by
  have hev : f₁ =ᶠ[𝓝 t] f₂ := eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hf
  have hevd : deriv f₁ =ᶠ[𝓝 t] deriv f₂ := eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun y hy ↦
    (eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) hf).deriv_eq
  rw [diffusionGenerator_apply, diffusionGenerator_apply, ha, hev.deriv_eq, hevd.deriv_eq]

/-- Closed-edge Feller drift elimination for $U_e = \widetilde{U} \circ S_{b, a, 0}$ on
$[0, \ell_e]$: $(L_{b, a} U_e)(t) = \frac{1}{2} a(t)\,s'(t)^2\,\widetilde{U}''(S_{b, a, 0}(t))$. -/
theorem diffusionGenerator_profile_comp_scaleFunction (e : BEdge) {b a : ℝ → ℝ} (hb : Continuous b)
    (ha : Continuous a) (ha_pos : ∀ s ∈ Icc 0 (G.edgeLen e), 0 < a s) {UTilde : ℝ → ℝ} (hUT2 :
    ContDiff ℝ 2 UTilde) {t : ℝ} (ht : t ∈ Icc 0 (G.edgeLen e)) : diffusionGenerator b a (UTilde ∘
    scaleFunction b a 0) t = (1 / 2 : ℝ) * a t * scaleDeriv b a 0 t ^ 2 * deriv (deriv UTilde)
    (scaleFunction b a 0 t) := by
  obtain ⟨a', l, r, ha', ha'_pos, hl, hr, ha'_eq, hsd, hS⟩ :=
    exists_pos_extension_on_Icc b ha (G.edgeLen_nonneg e) ha_pos
  have htJ : t ∈ Ioo l r := ⟨hl.trans_le ht.1, ht.2.trans_lt hr⟩
  refine (diffusionGenerator_eq_of_eqOn_Ioo b (f₁ := UTilde ∘ scaleFunction b a 0)
    (f₂ := UTilde ∘ scaleFunction b a' 0) htJ (ha'_eq t htJ).symm
    (fun z hz ↦ congrArg UTilde (hS z hz).symm)).trans ?_
  rw [diffusionGenerator_comp_scaleFunction hb ha' ha'_pos 0 hUT2 t,
    ha'_eq t htJ, hsd t htJ, hS t htJ]

/-- Interior Feller drift elimination under `scaleStraighteningEquiv`: $(L_{b_e, a_e} (u \circ
\iota_e))(t) = \frac{1}{2} a_e(t)\,s_e'(t)^2\,\widetilde{U}_e''(S_e(t))$. -/
theorem diffusionGenerator_comp_scaleStraightening [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e,
    Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 <
    aE e t) {uTilde : (G.scaleStraightenedGraph bE aE hb ha ha_pos).Point → ℝ} {UTilde : BEdge → ℝ →
    ℝ} (hUT2 : ∀ e, ContDiff ℝ 2 (UTilde e)) (hUT : ∀ e, ∀ s ∈ Icc 0 ((G.scaleStraightenedGraph bE
    aE hb ha ha_pos).edgeLen e), uTilde ((G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeMap e s)
    = UTilde e s) (e : BEdge) {t : ℝ} (ht : t ∈ Ioo 0 (G.edgeLen e)) : diffusionGenerator (bE e) (aE
    e) (fun z ↦ uTilde (G.scaleStraighteningEquiv bE aE hb ha ha_pos (G.edgeMap e z))) t = (1 / 2 :
    ℝ) * aE e t * scaleDeriv (bE e) (aE e) 0 t ^ 2 * deriv (deriv (UTilde e)) (scaleFunction (bE e)
    (aE e) 0 t) := by
  exact (diffusionGenerator_eq_of_eqOn_Ioo (bE e) (f₂ := UTilde e ∘ scaleFunction (bE e) (aE e) 0)
    ht rfl (fun z hz ↦ (congrArg uTilde (G.scaleStraighteningEquiv_edgeMap bE aE hb ha ha_pos e
      ⟨hz.1.le, hz.2.le⟩)).trans (hUT e _ (scaleFunction_mem_Icc (hb e) (ha e) (ha_pos e)
      ⟨hz.1.le, hz.2.le⟩)))).trans
    (G.diffusionGenerator_profile_comp_scaleFunction e (hb e) (ha e) (ha_pos e) (hUT2 e)
      ⟨ht.1.le, ht.2.le⟩)

/-- Edgewise $L_{b_e, a_e}$-harmonicity of $u = \tilde{u} \circ \Sigma_{b,a}$ on $(0, \ell_e)$ holds
iff $\widetilde{U}_e$ is affine in natural-scale coordinate on $[0, \widetilde{\ell}_e]$. -/
theorem harmonic_comp_scaleStraightening_iff [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e,
    Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 <
    aE e t) {uTilde : (G.scaleStraightenedGraph bE aE hb ha ha_pos).Point → ℝ} {UTilde : BEdge → ℝ →
    ℝ} (hUT2 : ∀ e, ContDiff ℝ 2 (UTilde e)) (hUT : ∀ e, ∀ s ∈ Icc 0 ((G.scaleStraightenedGraph bE
    aE hb ha ha_pos).edgeLen e), uTilde ((G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeMap e s)
    = UTilde e s) (e : BEdge) : (∀ t ∈ Ioo 0 (G.edgeLen e), diffusionGenerator (bE e) (aE e) (fun z
    ↦ uTilde (G.scaleStraighteningEquiv bE aE hb ha ha_pos (G.edgeMap e z))) t = 0) ↔ ∀ s ∈ Icc 0
    ((G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeLen e), UTilde e s = UTilde e 0 + (s /
    (G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeLen e) * (UTilde e ((G.scaleStraightenedGraph
    bE aE hb ha ha_pos).edgeLen e) - UTilde e 0) := by
  let L' := (G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeLen e
  refine ⟨fun hharm s hs ↦ ?_, fun haff t ht ↦ ?_⟩
  · refine (eq_affine_on_Icc_of_second_deriv_eq_zero
      ((G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeLen_pos e)
      (hUT2 e).continuous.continuousOn ((hUT2 e).differentiable two_ne_zero).differentiableOn
      (hUT2 e).differentiable_deriv_two.differentiableOn (fun u hu ↦ ?_) s hs).trans (by ring)
    obtain ⟨t, ht, rfl⟩ := surjOn_scaleFunction_Ioo (hb e) (ha e) (G.edgeLen_nonneg e) (ha_pos e) hu
    have h0 := hharm t ht
    rw [G.diffusionGenerator_comp_scaleStraightening bE aE hb ha ha_pos hUT2 hUT e ht] at h0
    have hpos : 0 < (1 / 2 : ℝ) * aE e t * scaleDeriv (bE e) (aE e) 0 t ^ 2 := mul_pos (mul_pos (by
      norm_num) (ha_pos e t ⟨ht.1.le, ht.2.le⟩)) (sq_pos_of_pos (scaleDeriv_pos _ _ 0 t))
    exact (mul_eq_zero.mp h0).resolve_left hpos.ne'
  · rw [G.diffusionGenerator_comp_scaleStraightening bE aE hb ha ha_pos hUT2 hUT e ht]
    have hSt := scaleFunction_mem_Ioo (hb e) (ha e) (ha_pos e) ht
    have hevd : deriv (UTilde e) =ᶠ[𝓝 (scaleFunction (bE e) (aE e) 0 t)]
        deriv (fun s ↦ UTilde e 0 + (s / L') * (UTilde e L' - UTilde e 0)) :=
      eventuallyEq_of_mem (Ioo_mem_nhds hSt.1 hSt.2) fun y hy ↦
        (eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun s hs ↦ haff s ⟨hs.1.le, hs.2.le⟩).deriv_eq
    have hdaff : deriv (fun s : ℝ ↦ UTilde e 0 + (s / L') * (UTilde e L' - UTilde e 0)) =
        fun _ ↦ (UTilde e L' - UTilde e 0) / L' := funext fun s ↦
      (((hasDerivAt_const s (UTilde e 0)).add
        (((hasDerivAt_id s).div_const L').mul_const (UTilde e L' - UTilde e 0))).congr_deriv
        (by ring)).deriv
    rw [hevd.deriv_eq, hdaff, deriv_const, mul_zero]

/-- Outward derivative along an outgoing half-edge is invariant under `scaleStraighteningEquiv`. -/
theorem outwardDeriv_comp_scaleStraighteningEquiv_outEdge [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb
    : ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen
    e), 0 < aE e t) {uTilde : (G.scaleStraightenedGraph bE aE hb ha ha_pos).Point → ℝ} {UTilde :
    BEdge → ℝ → ℝ} (hUT1 : ∀ e, ContDiff ℝ 1 (UTilde e)) (hUT : ∀ e, ∀ s ∈ Icc 0
    ((G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeLen e), uTilde ((G.scaleStraightenedGraph bE
    aE hb ha ha_pos).edgeMap e s) = UTilde e s) {v : V} (e : BEdge) (he : G.src e = v) :
    G.outwardDeriv (uTilde ∘ G.scaleStraighteningEquiv bE aE hb ha ha_pos) (.outEdge e he) =
    (G.scaleStraightenedGraph bE aE hb ha ha_pos).outwardDeriv uTilde (.outEdge e he) := by
  have hu_comp : ∀ t ∈ Icc 0 (G.edgeLen e), (uTilde ∘ G.scaleStraighteningEquiv bE aE hb ha ha_pos)
      (G.edgeMap e t) = UTilde e (scaleFunction (bE e) (aE e) 0 t) := fun t ht ↦ by
    dsimp only [Function.comp_apply]; rw [G.scaleStraighteningEquiv_edgeMap bE aE hb ha ha_pos e ht]
    exact hUT e _ (scaleFunction_mem_Icc (hb e) (ha e) (ha_pos e) ht)
  have hS0 : HasDerivAt (scaleFunction (bE e) (aE e) 0) 1 0 := by
    simpa [scaleDeriv_self] using
      hasDerivAt_scaleFunction_of_mem_Icc (hb e) (ha e) (ha_pos e) ⟨le_rfl, G.edgeLen_nonneg e⟩
  have hUT0 : HasDerivAt (UTilde e) (deriv (UTilde e) 0) (scaleFunction (bE e) (aE e) 0 0) := by
    simpa [scaleFunction_self] using ((hUT1 e).differentiable one_ne_zero 0).hasDerivAt
  exact ((G.hasDerivWithinAt_halfEdgeProfile_outEdge he ((hUT0.comp 0 hS0).congr_deriv (mul_one _))
    hu_comp).derivWithin (uniqueDiffWithinAt_Ici 0)).trans ((G.scaleStraightenedGraph bE aE hb ha
    ha_pos).outwardDeriv_outEdge_eq he ((hUT1 e).differentiable one_ne_zero 0) (hUT e)).symm

/-- Outward derivative along an incoming half-edge rescales by $s_e'(\ell_e)$ under
`scaleStraighteningEquiv`. -/
theorem outwardDeriv_comp_scaleStraighteningEquiv_inEdge [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb :
    ∀ e, Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e),
    0 < aE e t) {uTilde : (G.scaleStraightenedGraph bE aE hb ha ha_pos).Point → ℝ} {UTilde : BEdge →
    ℝ → ℝ} (hUT1 : ∀ e, ContDiff ℝ 1 (UTilde e)) (hUT : ∀ e, ∀ s ∈ Icc 0 ((G.scaleStraightenedGraph
    bE aE hb ha ha_pos).edgeLen e), uTilde ((G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeMap e
    s) = UTilde e s) {v : V} (e : BEdge) (he : G.tgt e = v) : G.outwardDeriv (uTilde ∘
    G.scaleStraighteningEquiv bE aE hb ha ha_pos) (.inEdge e he) = scaleDeriv (bE e) (aE e) 0
    (G.edgeLen e) * (G.scaleStraightenedGraph bE aE hb ha ha_pos).outwardDeriv uTilde (.inEdge e he)
    := by
  have hu_comp : ∀ t ∈ Icc 0 (G.edgeLen e), (uTilde ∘ G.scaleStraighteningEquiv bE aE hb ha ha_pos)
      (G.edgeMap e t) = UTilde e (scaleFunction (bE e) (aE e) 0 t) := fun t ht ↦ by
    dsimp only [Function.comp_apply]; rw [G.scaleStraighteningEquiv_edgeMap bE aE hb ha ha_pos e ht]
    exact hUT e _ (scaleFunction_mem_Icc (hb e) (ha e) (ha_pos e) ht)
  let L' := (G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeLen e
  have hchain := (((hUT1 e).differentiable one_ne_zero L').hasDerivAt).comp (G.edgeLen e)
    (hasDerivAt_scaleFunction_of_mem_Icc (hb e) (ha e) (ha_pos e) ⟨G.edgeLen_nonneg e, le_rfl⟩)
  have h1 : G.outwardDeriv (uTilde ∘ G.scaleStraighteningEquiv bE aE hb ha ha_pos) (.inEdge e he) =
      -(deriv (UTilde e) L' * scaleDeriv (bE e) (aE e) 0 (G.edgeLen e)) :=
    (G.hasDerivWithinAt_halfEdgeProfile_inEdge he hchain hu_comp).derivWithin
      (uniqueDiffWithinAt_Ici 0)
  have h2 : (G.scaleStraightenedGraph bE aE hb ha ha_pos).outwardDeriv uTilde (.inEdge e he) =
      -deriv (UTilde e) L' := (G.scaleStraightenedGraph bE aE hb ha ha_pos).outwardDeriv_inEdge_eq
    he ((hUT1 e).differentiable one_ne_zero L') (hUT e)
  rw [h1, h2]; ring

/-- Natural-scale rescaled half-edge weight $\tilde\alpha_v$ on `G.scaleStraightenedGraph`. -/
noncomputable def scaleRescaledWeight (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀
    e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) {v : V} (α :
    G.IncidHalfEdge v → ℝ) : (G.scaleStraightenedGraph bE aE hb ha ha_pos).IncidHalfEdge v → ℝ
  | .outEdge e hs => α (.outEdge e hs) | .ray r _ => Empty.elim r
  | .inEdge e ht => scaleDeriv (bE e) (aE e) 0 (G.edgeLen e) * α (.inEdge e ht)

/-- Casewise unfolding of `scaleRescaledWeight`. -/
lemma scaleRescaledWeight_def (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE e)) (ha : ∀ e,
    Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) {v : V} (α :
    G.IncidHalfEdge v → ℝ) (h : (G.scaleStraightenedGraph bE aE hb ha ha_pos).IncidHalfEdge v) :
    G.scaleRescaledWeight bE aE hb ha ha_pos α h = match h with
      | .outEdge e hs => α (.outEdge e hs) | .ray r _ => Empty.elim r
      | .inEdge e ht => scaleDeriv (bE e) (aE e) 0 (G.edgeLen e) * α (.inEdge e ht) := by
  cases h with | outEdge _ _ | inEdge _ _ => rfl | ray r _ => exact Empty.elim r

/-- On an outgoing half-edge, `scaleRescaledWeight` leaves the weight unchanged. -/
@[simp, grind =] lemma scaleRescaledWeight_outEdge (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE
    e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) {v : V}
    (α : G.IncidHalfEdge v → ℝ) (e : BEdge) (hs : (G.scaleStraightenedGraph bE aE hb ha ha_pos).src
    e = v) : G.scaleRescaledWeight bE aE hb ha ha_pos α (.outEdge e hs) = α (.outEdge e hs) := rfl

/-- On an incoming half-edge, `scaleRescaledWeight` multiplies the weight by $s_e'(\ell_e)$. -/
@[simp, grind =] lemma scaleRescaledWeight_inEdge (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e, Continuous (bE
    e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 < aE e t) {v : V}
    (α : G.IncidHalfEdge v → ℝ) (e : BEdge) (ht : (G.scaleStraightenedGraph bE aE hb ha ha_pos).tgt
    e = v) : G.scaleRescaledWeight bE aE hb ha ha_pos α (.inEdge e ht) = scaleDeriv (bE e) (aE e) 0
    (G.edgeLen e) * α (.inEdge e ht) := rfl

/-- Vertex Kirchhoff flux identity $\mathcal{K}_{\alpha_v}(\tilde{u} \circ \Sigma_{b,a}) =
\mathcal{K}_{\tilde\alpha_v}(\tilde{u})$ under Feller scale straightening. -/
theorem kirchhoffFlux_comp_scaleStraighteningEquiv [IsEmpty Ray] (bE aE : BEdge → ℝ → ℝ) (hb : ∀ e,
    Continuous (bE e)) (ha : ∀ e, Continuous (aE e)) (ha_pos : ∀ e, ∀ t ∈ Icc 0 (G.edgeLen e), 0 <
    aE e t) {v : V} (α : G.IncidHalfEdge v → ℝ) {uTilde : (G.scaleStraightenedGraph bE aE hb ha
    ha_pos).Point → ℝ} {UTilde : BEdge → ℝ → ℝ} (hUT1 : ∀ e, ContDiff ℝ 1 (UTilde e)) (hUT : ∀ e, ∀
    s ∈ Icc 0 ((G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeLen e), uTilde
    ((G.scaleStraightenedGraph bE aE hb ha ha_pos).edgeMap e s) = UTilde e s) : G.kirchhoffFlux α
    (uTilde ∘ G.scaleStraighteningEquiv bE aE hb ha ha_pos) = (G.scaleStraightenedGraph bE aE hb ha
    ha_pos).kirchhoffFlux (G.scaleRescaledWeight bE aE hb ha ha_pos α) uTilde := by
  let G' := G.scaleStraightenedGraph bE aE hb ha ha_pos
  let heqv : G.IncidHalfEdge v ≃ G'.IncidHalfEdge v :=
    { toFun := fun | .outEdge e hs => .outEdge e hs | .inEdge e ht => .inEdge e ht
                   | .ray r _ => False.elim (IsEmpty.false r)
      invFun := fun | .outEdge e hs => .outEdge e hs | .inEdge e ht => .inEdge e ht
                    | .ray r _ => Empty.elim r
      left_inv := fun | .outEdge _ _ | .inEdge _ _ => rfl | .ray r _ => False.elim (IsEmpty.false r)
      right_inv := fun | .outEdge _ _ | .inEdge _ _ => rfl | .ray r _ => Empty.elim r }
  rw [kirchhoffFlux_def, kirchhoffFlux_def, ← finsum_comp_equiv heqv]
  refine finsum_congr fun h ↦ ?_
  rcases h with ⟨e, hs⟩ | ⟨e, ht⟩ | ⟨r, _⟩
  · have h1 := G.outwardDeriv_comp_scaleStraighteningEquiv_outEdge bE aE hb ha ha_pos hUT1 hUT e hs
    have h2 : G.scaleRescaledWeight bE aE hb ha ha_pos α (heqv (.outEdge e hs)) = α (.outEdge e hs)
      := rfl
    change α (.outEdge e hs) * G.outwardDeriv _ (.outEdge e hs) = G.scaleRescaledWeight bE aE hb ha
      ha_pos α (heqv (.outEdge e hs)) * G'.outwardDeriv uTilde (.outEdge e hs); rw [h1, h2]
  · have h1 := G.outwardDeriv_comp_scaleStraighteningEquiv_inEdge bE aE hb ha ha_pos hUT1 hUT e ht
    have h2 : G.scaleRescaledWeight bE aE hb ha ha_pos α (heqv (.inEdge e ht)) = scaleDeriv (bE e)
      (aE e) 0 (G.edgeLen e) * α (.inEdge e ht) := rfl
    change α (.inEdge e ht) * G.outwardDeriv _ (.inEdge e ht) = G.scaleRescaledWeight bE aE hb ha
      ha_pos α (heqv (.inEdge e ht)) * G'.outwardDeriv uTilde (.inEdge e ht); rw [h1, h2]; ring
  · exact False.elim (IsEmpty.false r)

end ScaleTransformations

end MetricGraph
