module

public import PaperLib.Geometry.Horofunction.Compactification
public import PaperLib.Geometry.Horofunction.Visual

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Busemann Map, Optimal Geodesics, Visual Projection, and Horoboundary Connectedness

This module develops the relation between `HorofunctionCompactification b` and
`VisualCompactification b` on a proper, uniquely geodesic, straight metric space $(X, d)$ based at
$b \in X$: the injective Busemann map, unique optimal bi-infinite geodesics, the continuous visual
projection $\Pi_b : \overline{X}_b^h \to \overline{X}_b^v$ with dominance
`visualCompactification b ≤ horofunctionCompactification b`, monotonicity on $[0, \infty)$ with the
$\mathbb{R}^2$ sharpness counterexample on $(-\infty, 0]$, upper/lower fiber bounds and the local
continuity criterion for `busemannMap b`, path-connectedness of fibers `horoFiber b γ`, and the
connectedness equivalences for `Horoboundary b`.

## Main declarations

- `Metric.busemannMap`, `Metric.busemannMap_visualEmb`, `Metric.busemannMap_visualBoundaryEmb`,
  `Metric.busemannMap_comp_visualEmb`, `Metric.injective_busemannMap`,
  `Metric.nonempty_visual_hom_horofunction_iff_continuous_busemannMap`.
- `Metric.IsOptimalGeodesic`, `Metric.isOptimalGeodesic_def`, `Metric.isOptimalGeodesic_iff`,
  `Metric.eq_neg_on_Icc_of_apply_eq_neg`, `Metric.isOptimalGeodesic_of_tendsto_visualEmb`,
  `Metric.existsUnique_isOptimalGeodesic`, `Metric.existsUnique_isOptimalGeodesic_through`,
  `Metric.optimalRay`, `Metric.isOptimalGeodesic_optimalRay`, `Metric.optimalRay_unique`,
  `Metric.tendsto_visualEmb_optimalRay_of_tendsto_horofunctionEmb`.
- `Metric.horoVisualProj`, `Metric.horoVisualProj_horofunctionEmb`,
  `Metric.horoVisualProj_of_mem_horoboundary`, `Metric.horoVisualProj_busemannMap`,
  `Metric.continuous_horoVisualProj`, `Metric.horofunctionToVisualHom`,
  `Metric.tendsto_visualEmb_of_isIsometricRay`,
  `Metric.visualCompactification_le_horofunctionCompactification`,
  `Metric.nonempty_horofunction_equiv_visual_iff_continuous_busemannMap`,
  `Metric.nonempty_horofunction_equiv_visual_iff_forall_horoFiber_eq_singleton`.
- `Metric.antitoneOn_horofunctionEmb_line`, `Metric.horofunctionEmb_line_lt_of_notMem_backwardRay`,
  `Metric.strictAntiOn_horofunctionEmb_line`,
  `Metric.not_strictAnti_horofunctionEmb_line_euclideanTwo`,
  `Metric.horoFiber`, `Metric.isClosed_horoFiber`, `Metric.isCompact_horoFiber`,
  `Metric.busemannMap_mem_horoFiber`, `Metric.horoFiber_subset_horoboundary`,
  `Metric.exists_seq_ray_tendsto_of_mem_horoFiber`,
  `Metric.le_busemannRayPoint_of_mem_horoFiber`, `Metric.liminf_busemannMap_le_of_tendsto`,
  `Metric.continuousAt_busemannMap_tfae`.
- `Metric.exists_path_horoFiber_of_tendsto_ray`, `Metric.joinedIn_horoFiber_busemannMap`,
  `Metric.isPathConnected_horoFiber`, `Metric.isConnected_horoFiber`,
  `Metric.isConnected_horoboundary_iff_isConnected_geodesicRay`,
  `Metric.isConnected_horoboundary_iff_isConnected_sphere`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped RealInnerProductSpace

namespace Metric

/-! ### Auxiliary metric, topological, and straightness lemmas -/

section Aux
variable {X : Type*} [PseudoMetricSpace X]

private lemma abs_horofunctionEmb_sub_le (b u v p : X) :
    |(horofunctionEmb b u).1 p - (horofunctionEmb b v).1 p| ≤ 2 * dist u v := by
  simp only [horofunctionEmb_apply]
  rw [show dist p u - dist b u - (dist p v - dist b v) =
    (dist p u - dist p v) - (dist b u - dist b v) by ring]
  have h1 : |dist p u - dist p v| ≤ dist u v := by
    rw [dist_comm p u, dist_comm p v]; exact abs_dist_sub_le u v p
  have h2 : |dist b u - dist b v| ≤ dist u v := by
    rw [dist_comm b u, dist_comm b v]; exact abs_dist_sub_le u v b
  linarith [abs_sub (dist p u - dist p v) (dist b u - dist b v)]

private lemma neBot_inf_comap_of_clusterPt {α β : Type*} [TopologicalSpace β] {l : Filter α}
    {g : α → β} {z : β} (hz : MapClusterPt z l g) : (l ⊓ Filter.comap g (𝓝 z)).NeBot :=
  Filter.inf_neBot_iff.mpr fun s hs t ht ↦ by
    rcases Filter.mem_comap.mp ht with ⟨U, hU_nhds, hUt⟩
    rcases (ClusterPt.neBot hz).nonempty_of_mem (Filter.inter_mem (Filter.mem_inf_of_left hU_nhds)
      (Filter.mem_inf_of_right (Filter.image_mem_map hs))) with ⟨_, hyU, x, hxs, rfl⟩
    exact ⟨x, hxs, hUt hyU⟩

end Aux

section StraightAux
variable {X : Type*} [MetricSpace X] [IsStraightSpace X]

private lemma dist_line_base {b : X} (γ : GeodesicRay b) (t : ℝ) : dist (γ.line t) b = |t| := by
  simpa only [γ.line_zero, sub_zero] using isIsometricLine_iff.mp γ.isIsometricLine_line t 0

private lemma dist_base_line {b : X} (γ : GeodesicRay b) (t : ℝ) : dist b (γ.line t) = |t| := by
  rw [dist_comm, dist_line_base]

/-- Gluing lemma for straight spaces: if two isometric lines `ℓ₁, ℓ₂` meet at `ℓ₁ c = ℓ₂ c` and
satisfy `dist (ℓ₁ a) (ℓ₂ d) = d - a` with `a < c < d`, then `ℓ₁ = ℓ₂`. -/
private lemma eq_of_isIsometricLine_dist_eq {ℓ₁ ℓ₂ : ℝ → X} (h₁ : IsIsometricLine ℓ₁)
    (h₂ : IsIsometricLine ℓ₂) {a c d : ℝ} (hac : a < c) (hcd : c < d)
    (hc : ℓ₁ c = ℓ₂ c) (heq : dist (ℓ₁ a) (ℓ₂ d) = d - a) : ℓ₁ = ℓ₂ := by
  let σ : ℝ → X := fun u ↦ if u ≤ c then ℓ₁ u else ℓ₂ u
  have hσ_iso : ∀ u ∈ Icc a d, ∀ v ∈ Icc a d, dist (σ u) (σ v) = |u - v| := by
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, abs_sub_comm]; exact this v hv u hu (le_of_not_ge huv)
    by_cases hv0 : v ≤ c
    · simp only [σ, huv.trans hv0, hv0, ite_true]; exact isIsometricLine_iff.mp h₁ u v
    · by_cases hu0 : u ≤ c
      · simp only [σ, hu0, hv0, ite_true, ite_false]
        have d1 := isIsometricLine_iff.mp h₁ u c; have d2 := isIsometricLine_iff.mp h₂ c v
        have d3 := isIsometricLine_iff.mp h₁ a u; have d4 := isIsometricLine_iff.mp h₂ v d
        rw [abs_of_nonpos (sub_nonpos.mpr hu0), neg_sub] at d1
        rw [← hc, abs_of_nonpos (by linarith), neg_sub] at d2
        rw [abs_of_nonpos (sub_nonpos.mpr hu.1), neg_sub] at d3
        rw [abs_of_nonpos (sub_nonpos.mpr hv.2), neg_sub] at d4
        rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
        linarith [dist_triangle (ℓ₁ u) (ℓ₁ c) (ℓ₂ v), dist_triangle4 (ℓ₁ a) (ℓ₁ u) (ℓ₂ v) (ℓ₂ d)]
      · simp only [σ, hu0, hv0, ite_false]; exact isIsometricLine_iff.mp h₂ u v
  have had : 0 < d - a := sub_pos.mpr (hac.trans hcd); have had' : a ≤ d := (hac.trans hcd).le
  have hseg : TauCeti.IsGeodesicSegment (fun w ↦ σ (AffineMap.lineMap a d w)) (ℓ₁ a) (ℓ₂ d) := by
    refine ⟨by simp [σ, hac.le], by simp [σ, not_le.mpr hcd], fun u hu v hv ↦ ?_⟩
    rw [hσ_iso _ ((convex_Icc a d).lineMap_mem (left_mem_Icc.mpr had') (right_mem_Icc.mpr had') hu)
      _ ((convex_Icc a d).lineMap_mem (left_mem_Icc.mpr had') (right_mem_Icc.mpr had') hv), heq,
      ← Real.dist_eq, dist_lineMap_lineMap, Real.dist_eq, Real.dist_eq,
      abs_of_nonpos (by linarith : a - d ≤ 0)]; ring_nf
  have hne : ℓ₁ a ≠ ℓ₂ d := fun h ↦ by rw [h, dist_self] at heq; linarith
  let ℓ := IsStraightSpace.geodesicLine (ℓ₁ a) (ℓ₂ d) hne
  have hℓ_iso : IsIsometricLine ℓ := IsStraightSpace.isIsometricLine_geodesicLine _ _ hne
  have hℓ_seg : TauCeti.IsGeodesicSegment (fun w ↦ ℓ (AffineMap.lineMap 0 (d - a) w))
      (ℓ₁ a) (ℓ₂ d) := by
    have h0 : ℓ 0 = ℓ₁ a := IsStraightSpace.geodesicLine_zero _ _ hne
    have hd : ℓ (d - a) = ℓ₂ d := by rw [← heq]; exact IsStraightSpace.geodesicLine_dist _ _ hne
    simpa only [h0, hd] using hℓ_iso.isGeodesicSegment_comp_lineMap 0 (d - a)
  have hagree : ∀ u ∈ Icc a d, σ u = ℓ (u - a) := fun u hu ↦ by
    set w : ℝ := (u - a) / (d - a)
    have h1 := IsUniquelyGeodesicSpace.unique_geodesic hseg hℓ_seg w
      ⟨div_nonneg (sub_nonneg.mpr hu.1) had.le, (div_le_one had).mpr (sub_le_sub_right hu.2 a)⟩
    have hlm1 : AffineMap.lineMap a d w = u := by
      rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; dsimp [w]
      field_simp [had.ne']; ring
    have hlm2 : AffineMap.lineMap (0 : ℝ) (d - a) w = u - a := by
      rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]; dsimp [w]
      field_simp [had.ne']; ring
    rwa [hlm1, hlm2] at h1
  let ℓ' : ℝ → X := fun u ↦ ℓ (u - a)
  have hℓ'_iso : IsIsometricLine ℓ' := isIsometricLine_iff.mpr fun u v ↦ by
    rw [isIsometricLine_iff.mp hℓ_iso (u - a) (v - a), sub_sub_sub_cancel_right]
  exact (IsStraightSpace.isIsometricLine_unique_of_eq_of_eq hac.ne h₁ hℓ'_iso
    (by simpa [σ, ℓ', hac.le] using hagree a ⟨le_rfl, had'⟩)
    (by simpa [σ, ℓ'] using hagree c ⟨hac.le, hcd.le⟩)).trans
    (IsStraightSpace.isIsometricLine_unique_of_eq_of_eq hcd.ne h₂ hℓ'_iso
      (by rw [← hc]; simpa [σ, ℓ'] using hagree c ⟨hac.le, hcd.le⟩)
      (by simpa [σ, ℓ', not_le.mpr hcd] using hagree d ⟨had', le_rfl⟩)).symm

private lemma dist_line_neg_lt_add {b : X} {γ₁ γ₂ : GeodesicRay b} (hne : γ₁ ≠ γ₂)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : dist (γ₁.line (-s)) (γ₂.line t) < s + t := by
  have hle : dist (γ₁.line (-s)) (γ₂.line t) ≤ s + t := by
    have h1 := dist_triangle (γ₁.line (-s)) b (γ₂.line t)
    rwa [dist_line_base, dist_base_line, abs_neg, abs_of_pos hs, abs_of_pos ht] at h1
  refine lt_of_le_of_ne hle fun heq ↦ hne (GeodesicRay.ext_line
    (eq_of_isIsometricLine_dist_eq (a := -s) (c := 0) (d := t) γ₁.isIsometricLine_line
      γ₂.isIsometricLine_line (by linarith) ht (γ₁.line_zero.trans γ₂.line_zero.symm)
      (by linarith)))

end StraightAux

/-! ### Busemann map (`\label{def:busemann-map-optimal}`, `\label{prop:busemann-map-basic}`) -/

section BusemannMap
variable {X : Type*} [MetricSpace X] [IsStraightSpace X]

/-- The *Busemann map* $B_b : \overline{X}_b^v \to \overline{X}_b^h$ extending
`visualEmb b x ↦ horofunctionEmb b x` on $X$ and sending each visual boundary ray $\gamma$ to
its Busemann point `busemannRayPoint b γ.line`. -/
noncomputable def busemannMap (b : X) :
    VisualCompactification b → HorofunctionCompactification b :=
  Quotient.lift
    (Sum.elim (fun _ ↦ horofunctionEmb b b) fun p : GeodesicRay b × Icc (0 : ℝ) 1 ↦ by
      classical
      exact if (p.2 : ℝ) = 1 then
        busemannRayPoint b p.1.line p.1.isIsometricRay_line p.1.line_zero
      else horofunctionEmb b (p.1.line ((p.2 : ℝ) / (1 - (p.2 : ℝ)))))
    fun p q h ↦ h.elim (fun h ↦ by subst h; rfl) fun ⟨hp, hq⟩ ↦ by
      classical
      have hval : ∀ w : GeodesicRay b × Icc (0 : ℝ) 1, (w.2 : ℝ) = 0 →
          (if (w.2 : ℝ) = 1 then busemannRayPoint b w.1.line w.1.isIsometricRay_line w.1.line_zero
            else horofunctionEmb b (w.1.line ((w.2 : ℝ) / (1 - (w.2 : ℝ))))) =
          horofunctionEmb b b := fun w hw ↦ by
        rw [ite_eq_right (by rw [hw]; exact zero_ne_one), hw, zero_div, w.1.line_zero]
      cases p with
      | inl _ => cases q with | inl _ => rfl | inr w => exact (hval w hq).symm
      | inr v => cases q with
        | inl _ => exact hval v hp
        | inr w => exact (hval v hp).trans (hval w hq).symm

@[simp, grind =] theorem busemannMap_visualBase (b : X) :
    busemannMap b (visualBase b) = horofunctionEmb b b := rfl

@[simp, grind =] theorem busemannMap_visualBoundaryEmb (b : X) (γ : GeodesicRay b) :
    busemannMap b (visualBoundaryEmb b γ) =
      busemannRayPoint b γ.line γ.isIsometricRay_line γ.line_zero := by
  classical exact ite_eq_left rfl

@[simp, grind =] theorem busemannMap_visualEmb (b : X) (x : X) :
    busemannMap b (visualEmb b x) = horofunctionEmb b x := by
  classical
  by_cases hxb : x = b
  · subst hxb; rw [visualEmb_base, busemannMap_visualBase]
  · rw [visualEmb_of_ne b hxb]
    set t : ℝ := dist b x; have ht : 0 ≤ t := dist_nonneg
    have hlt : (visualRadialParam t ht : ℝ) < 1 := visualRadialParam_lt_one t ht
    have hcalc : (visualRadialParam t ht : ℝ) / (1 - (visualRadialParam t ht : ℝ)) = t := by
      simp only [visualRadialParam_val]
      have h1t : (0 : ℝ) < 1 + t := by linarith
      field_simp [h1t.ne', (show 1 - t / (1 + t) ≠ 0 by
        rw [ne_eq, sub_eq_zero]; exact hlt.ne')]; ring
    change (if (visualRadialParam t ht : ℝ) = 1 then _ else
      horofunctionEmb b ((GeodesicRay.ofPoint b x hxb).line
        ((visualRadialParam t ht : ℝ) / (1 - (visualRadialParam t ht : ℝ))))) = _
    rw [ite_eq_right hlt.ne, hcalc, (GeodesicRay.ofPoint b x hxb).line_of_nonneg ht]
    exact congrArg (horofunctionEmb b) (GeodesicRay.ofPoint_apply_dist b x hxb)

@[simp] theorem busemannMap_comp_visualEmb (b : X) :
    busemannMap b ∘ visualEmb b = horofunctionEmb b := funext (busemannMap_visualEmb b)

/-- Evaluation of `busemannMap b (visualBoundaryEmb b γ)` along the bi-infinite line `γ.line`. -/
theorem busemannMap_visualBoundaryEmb_apply_line (b : X) (γ : GeodesicRay b) (t : ℝ) :
    (busemannMap b (visualBoundaryEmb b γ)).1 (γ.line t) = -t := by
  rw [busemannMap_visualBoundaryEmb, busemannRayPoint_apply, ← busemannPos_def]
  exact busemannPos_apply_line γ.isIsometricLine_line t

/-- The Busemann map `busemannMap b : VisualCompactification b → HorofunctionCompactification b`
is injective. -/
theorem injective_busemannMap (b : X) : Function.Injective (busemannMap b) := by
  intro z₁ z₂ heq
  by_cases hz₁ : z₁ ∈ Set.range (visualEmb b)
  · rcases hz₁ with ⟨x₁, rfl⟩
    by_cases hz₂ : z₂ ∈ Set.range (visualEmb b)
    · rcases hz₂ with ⟨x₂, rfl⟩
      rw [busemannMap_visualEmb, busemannMap_visualEmb] at heq
      rw [injective_horofunctionEmb b heq]
    · rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hz₂ with ⟨γ₂, rfl⟩
      rw [busemannMap_visualEmb, busemannMap_visualBoundaryEmb] at heq
      exact absurd (heq ▸ busemannRayPoint_mem_horoboundary b γ₂.line γ₂.isIsometricRay_line
        γ₂.line_zero) (horofunctionEmb_notMem_horoboundary b x₁)
  · rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hz₁ with ⟨γ₁, rfl⟩
    by_cases hz₂ : z₂ ∈ Set.range (visualEmb b)
    · rcases hz₂ with ⟨x₂, rfl⟩
      rw [busemannMap_visualBoundaryEmb, busemannMap_visualEmb] at heq
      exact absurd (heq.symm ▸ busemannRayPoint_mem_horoboundary b γ₁.line γ₁.isIsometricRay_line
        γ₁.line_zero) (horofunctionEmb_notMem_horoboundary b x₂)
    · rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hz₂ with ⟨γ₂, rfl⟩
      congr 1; by_contra hne
      set δ : ℝ := 1 + 1 - dist (γ₁.line (-1)) (γ₂.line 1)
      have hδ : 0 < δ := sub_pos.mpr (dist_line_neg_lt_add hne one_pos one_pos)
      have hlim : Tendsto (fun T : ℝ ↦ dist (γ₂.line 1) (γ₁.line T) - T) atTop (𝓝 (-1 : ℝ)) := by
        have h1 := tendsto_dist_sub_busemannRay γ₁.isIsometricRay_line (γ₂.line 1)
        have h2 := congrArg (fun ξ : HorofunctionCompactification b ↦ ξ.1 (γ₂.line 1)) heq
        rw [busemannMap_visualBoundaryEmb_apply_line b γ₂ 1,
          busemannMap_visualBoundaryEmb, busemannRayPoint_apply] at h2
        rwa [h2] at h1
      obtain ⟨T, hTpos, hTlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        (hlim (Iio_mem_nhds (show (-1 : ℝ) < -1 + δ by linarith)))).exists
      have hdist : dist (γ₁.line (-1)) (γ₁.line T) = T + 1 := by
        rw [isIsometricLine_iff.mp γ₁.isIsometricLine_line (-1) T, abs_of_nonpos (by linarith)]
        ring
      have hTlt' : dist (γ₂.line 1) (γ₁.line T) - T < -1 + δ := hTlt
      linarith [dist_triangle (γ₁.line (-1)) (γ₂.line 1) (γ₁.line T)]

/-- There exists a compactification morphism from `visualCompactification b` to
`horofunctionCompactification b` if and only if `busemannMap b` is continuous. -/
theorem nonempty_visual_hom_horofunction_iff_continuous_busemannMap [ProperSpace X] (b : X) :
    Nonempty ((visualCompactification b).Hom (horofunctionCompactification b)) ↔
      Continuous (busemannMap b) := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun hcont ↦ ⟨⟨⟨busemannMap b, hcont⟩, busemannMap_visualEmb b⟩⟩⟩
  have hfeq : (f : VisualCompactification b → HorofunctionCompactification b) = busemannMap b := by
    funext z
    by_cases hz : z ∈ Set.range (visualEmb b)
    · rcases hz with ⟨x, rfl⟩; rw [busemannMap_visualEmb]; exact f.map_emb x
    · rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hz with ⟨γ, rfl⟩
      refine tendsto_nhds_unique ((f.continuous.tendsto _).comp (tendsto_visualEmb_line b γ)) ?_
      rw [busemannMap_visualBoundaryEmb]
      exact (tendsto_horofunctionEmb_busemannRayPoint b γ.line γ.isIsometricRay_line
        γ.line_zero).congr fun t ↦ (f.map_emb (γ.line t)).symm
  rw [← hfeq]; exact f.continuous

end BusemannMap

/-! ### Optimal geodesics and visual projection -/

section OptimalGeodesic
variable {X : Type*} [MetricSpace X] [IsStraightSpace X]

/-- A geodesic ray $\gamma \in D_b$ is an *optimal geodesic* for a horofunction
$\xi \in \overline{X}_b^h$ if its bi-infinite extension satisfies $\xi(\gamma(t)) = -t$ for all
$t \in \mathbb{R}$. -/
def IsOptimalGeodesic (b : X) (ξ : HorofunctionCompactification b) (γ : GeodesicRay b) : Prop :=
  ∀ t : ℝ, ξ.1 (γ.line t) = -t

theorem isOptimalGeodesic_def (b : X) (ξ : HorofunctionCompactification b) (γ : GeodesicRay b) :
    IsOptimalGeodesic b ξ γ = (∀ t : ℝ, ξ.1 (γ.line t) = -t) := rfl

@[grind =] theorem isOptimalGeodesic_iff {b : X} {ξ : HorofunctionCompactification b}
    {γ : GeodesicRay b} : IsOptimalGeodesic b ξ γ ↔ ∀ t : ℝ, ξ.1 (γ.line t) = -t := Iff.rfl

/-- If $\xi(\gamma(T)) = -T$ for some $T \in \mathbb{R}$, then $\xi(\gamma(t)) = -t$ on
$[0, T]$. -/
theorem eq_neg_on_Icc_of_apply_eq_neg {b : X} {ξ : HorofunctionCompactification b}
    {γ : GeodesicRay b} {T : ℝ} (hξT : ξ.1 (γ.line T) = -T) :
    ∀ t ∈ Icc 0 T, ξ.1 (γ.line t) = -t := fun t ht ↦ by
  have h1 : |ξ.1 (γ.line t)| ≤ t := by
    simpa only [dist_line_base, abs_of_nonneg ht.1] using ξ.abs_val_le (γ.line t)
  have h2 : |ξ.1 (γ.line T) - ξ.1 (γ.line t)| ≤ T - t := by
    have h := ξ.lipschitzWith_one_val.dist_le_mul (γ.line T) (γ.line t)
    rwa [Real.dist_eq, NNReal.coe_one, one_mul,
      isIsometricLine_iff.mp γ.isIsometricLine_line T t, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  rw [hξT] at h2; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]

/-- Every Busemann point `busemannMap b (visualBoundaryEmb b γ)` has `γ` as an optimal geodesic. -/
theorem isOptimalGeodesic_busemannMap (b : X) (γ : GeodesicRay b) :
    IsOptimalGeodesic b (busemannMap b (visualBoundaryEmb b γ)) γ :=
  busemannMap_visualBoundaryEmb_apply_line b γ

/-- No embedded interior point `horofunctionEmb b x` admits an optimal geodesic. -/
theorem not_isOptimalGeodesic_horofunctionEmb (b x : X) (γ : GeodesicRay b) :
    ¬ IsOptimalGeodesic b (horofunctionEmb b x) γ := fun h ↦ by
  have hval := h (dist b x + 1); simp only [horofunctionEmb_apply] at hval
  linarith [dist_nonneg (x := γ.line (dist b x + 1)) (y := x)]

private lemma notMem_range_visualEmb_of_tendsto_dist_atTop {ι : Type*} {l : Filter ι} [l.NeBot]
    {b : X} {f : ι → X} {z : VisualCompactification b}
    (hdist : Tendsto (fun i ↦ dist b (f i)) l atTop)
    (hvis : Tendsto (visualEmb b ∘ f) l (𝓝 z)) : z ∉ Set.range (visualEmb b) := by
  rintro ⟨y, rfl⟩
  have hrad : Tendsto (fun i ↦ dist b (f i) / (1 + dist b (f i))) l
      (𝓝 (dist b y / (1 + dist b y))) := by
    simpa [Function.comp_def] using
      ((continuous_subtype_val.comp (continuous_visualRadius b)).tendsto _).comp hvis
  have hrad1 : Tendsto (fun i ↦ dist b (f i) / (1 + dist b (f i))) l (𝓝 (1 : ℝ)) := by
    have hinv : Tendsto (fun i ↦ (1 + dist b (f i))⁻¹) l (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left l 1 hdist)
    have hsub : Tendsto (fun i ↦ 1 - (1 + dist b (f i))⁻¹) l (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    refine hsub.congr fun i ↦ ?_
    have hpos : (0 : ℝ) < 1 + dist b (f i) := by linarith [dist_nonneg (x := b) (y := f i)]
    field_simp [hpos.ne']; ring
  exact (visualRadialParam_lt_one (dist b y) dist_nonneg).ne (tendsto_nhds_unique hrad hrad1)

variable [ProperSpace X]

/-- If a filter in $X$ converges to $\xi$ in `HorofunctionCompactification b` and to
`visualBoundaryEmb b γ` in `VisualCompactification b`, then `γ` is an optimal geodesic for `ξ`. -/
theorem isOptimalGeodesic_of_tendsto_visualEmb {ι : Type*} {l : Filter ι} [l.NeBot]
    {b : X} {f : ι → X} {ξ : HorofunctionCompactification b} {γ : GeodesicRay b}
    (hhoro : Tendsto (horofunctionEmb b ∘ f) l (𝓝 ξ))
    (hvis : Tendsto (visualEmb b ∘ f) l (𝓝 (visualBoundaryEmb b γ))) :
    IsOptimalGeodesic b ξ γ := by
  obtain ⟨hdist, hdir⟩ := tendsto_visualEmb_boundary_iff.mp hvis
  intro t
  have hpt : Tendsto (fun i ↦ dist (γ.line t) (f i) - dist b (f i)) l (𝓝 (ξ.1 (γ.line t))) :=
    (((continuous_eval_const (γ.line t)).comp continuous_subtype_val).tendsto _).comp hhoro
  refine tendsto_nhds_unique hpt (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_)
  have hU := ((continuous_line_eval b).comp
    (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
    (ball_mem_nhds (γ.line t) hε)
  filter_upwards [hdist (Ioi_mem_atTop t), hdir _ hU] with i hdi ⟨hfb, hray⟩
  let δ := GeodesicRay.ofPoint b (f i) hfb
  have hfi : δ.line (dist b (f i)) = f i := by
    rw [δ.line_of_nonneg dist_nonneg]; exact GeodesicRay.ofPoint_apply_dist b (f i) hfb
  have hdist_δ : dist (δ.line t) (f i) = dist b (f i) - t := by
    calc dist (δ.line t) (f i) = dist (δ.line t) (δ.line (dist b (f i))) := by rw [hfi]
      _ = |t - dist b (f i)| := isIsometricLine_iff.mp δ.isIsometricLine_line t (dist b (f i))
      _ = dist b (f i) - t := by rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hdi)), neg_sub]
  rw [Real.dist_eq, show |dist (γ.line t) (f i) - dist b (f i) - -t| =
    |dist (γ.line t) (f i) - dist (δ.line t) (f i)| by rw [hdist_δ]; ring_nf]
  exact (abs_dist_sub_le (γ.line t) (δ.line t) (f i)).trans_lt (by
    rw [dist_comm]; exact mem_ball.mp hray)

private theorem isOptimalGeodesic_unique_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {b : X} {f : ι → X} {ξ : HorofunctionCompactification b} {γ γ' : GeodesicRay b}
    (hhoro : Tendsto (horofunctionEmb b ∘ f) l (𝓝 ξ))
    (hvis : Tendsto (visualEmb b ∘ f) l (𝓝 (visualBoundaryEmb b γ)))
    (hopt' : IsOptimalGeodesic b ξ γ') : γ' = γ := by
  by_contra hne
  obtain ⟨hdist, hdir⟩ := tendsto_visualEmb_boundary_iff.mp hvis
  set δ : ℝ := 1 + 1 - dist (γ.line (-1)) (γ'.line 1)
  have hδ : 0 < δ := sub_pos.mpr (dist_line_neg_lt_add (Ne.symm hne) one_pos one_pos)
  have hU := ((continuous_line_eval b).comp
    (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds
    (ball_mem_nhds (γ.line (-1)) (half_pos hδ))
  have hpt : Tendsto (fun i ↦ dist (γ'.line 1) (f i) - dist b (f i)) l (𝓝 (-1 : ℝ)) := by
    have h : Tendsto (fun i ↦ dist (γ'.line 1) (f i) - dist b (f i)) l (𝓝 (ξ.1 (γ'.line 1))) :=
      (((continuous_eval_const (γ'.line 1)).comp continuous_subtype_val).tendsto _).comp hhoro
    rwa [hopt' 1] at h
  have hev : ∀ᶠ i in l, 0 < dist b (f i) ∧
      (∃ h : f i ≠ b, GeodesicRay.ofPoint b (f i) h ∈
        (fun η : GeodesicRay b ↦ η.line (-1)) ⁻¹' ball (γ.line (-1)) (δ / 2)) ∧
      dist (γ'.line 1) (f i) - dist b (f i) < -1 + δ / 2 := by
    filter_upwards [hdist (Ioi_mem_atTop (0 : ℝ)), hdir _ hU,
      hpt (Iio_mem_nhds (show (-1 : ℝ) < -1 + δ / 2 by linarith))] with i h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨i, hdi, ⟨hfb, hray⟩, hlt_i⟩ := hev.exists
  let η := GeodesicRay.ofPoint b (f i) hfb
  have hfi : η.line (dist b (f i)) = f i := by
    rw [η.line_of_nonneg dist_nonneg]; exact GeodesicRay.ofPoint_apply_dist b (f i) hfb
  have hη_dist : dist (η.line (-1)) (f i) = dist b (f i) + 1 := by
    calc dist (η.line (-1)) (f i) = dist (η.line (-1)) (η.line (dist b (f i))) := by rw [hfi]
      _ = |(-1 : ℝ) - dist b (f i)| :=
        isIsometricLine_iff.mp η.isIsometricLine_line (-1) (dist b (f i))
      _ = dist b (f i) + 1 := by rw [abs_of_nonpos (by linarith)]; ring
  have hη_close : dist (η.line (-1)) (γ.line (-1)) < δ / 2 := mem_ball.mp hray
  linarith [dist_triangle (η.line (-1)) (γ.line (-1)) (γ'.line 1),
    dist_triangle (η.line (-1)) (γ'.line 1) (f i)]

/-- Every boundary horofunction $\xi \in \partial_h X_b$ admits a unique optimal geodesic ray
$\gamma \in D_b$. -/
theorem existsUnique_isOptimalGeodesic {b : X} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ Horoboundary b) : ∃! γ : GeodesicRay b, IsOptimalGeodesic b ξ γ := by
  let l : Filter X := Filter.comap (horofunctionEmb b) (𝓝 ξ)
  have hl_ne : l.NeBot := Filter.comap_neBot_iff.mpr fun s hs ↦ by
    rcases _root_.mem_nhds_iff.mp hs with ⟨U, hUs, hUopen, hξU⟩
    obtain ⟨_, hmemU, x, rfl⟩ := (denseRange_horofunctionEmb b).inter_open_nonempty U hUopen
      ⟨ξ, hξU⟩
    exact ⟨x, hUs hmemU⟩
  obtain ⟨z, -, hz_cl⟩ := (isCompact_univ : IsCompact (univ : Set (VisualCompactification b)))
    |>.exists_clusterPt (f := Filter.map (visualEmb b) l) (by simp)
  let l' : Filter X := l ⊓ Filter.comap (visualEmb b) (𝓝 z)
  have hl'_ne : l'.NeBot := neBot_inf_comap_of_clusterPt hz_cl
  have hhoro' : Tendsto (horofunctionEmb b ∘ id) l' (𝓝 ξ) :=
    Filter.tendsto_comap.mono_left inf_le_left
  have hvis' : Tendsto (visualEmb b ∘ id) l' (𝓝 z) := Filter.tendsto_comap.mono_left inf_le_right
  have hz_not := notMem_range_visualEmb_of_tendsto_dist_atTop
    (tendsto_dist_atTop_of_tendsto_horoboundary hhoro' hξ) hvis'
  rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hz_not with ⟨γ, rfl⟩
  exact ⟨γ, isOptimalGeodesic_of_tendsto_visualEmb hhoro' hvis',
    fun γ' hγ' ↦ isOptimalGeodesic_unique_of_tendsto hhoro' hvis' hγ'⟩

/-- Existence and uniqueness of an optimal geodesic passing through any prescribed basepoint
$p \in X$ (via basepoint change `horofunctionChangeBase b p`). -/
theorem existsUnique_isOptimalGeodesic_through {b : X} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ Horoboundary b) (p : X) :
    ∃! γ : GeodesicRay p, ∀ t : ℝ, ξ.1 (γ.line t) - ξ.1 p = -t := by
  simpa only [IsOptimalGeodesic, horofunctionChangeBase_apply] using
    existsUnique_isOptimalGeodesic ((horofunctionChangeBase_mem_horoboundary_iff b p ξ).mpr hξ)

/-- The unique optimal geodesic ray from `b` associated to a boundary horofunction
`ξ ∈ Horoboundary b`. -/
noncomputable def optimalRay (b : X) (ξ : HorofunctionCompactification b)
    (hξ : ξ ∈ Horoboundary b) : GeodesicRay b :=
  (existsUnique_isOptimalGeodesic hξ).choose

/-- `optimalRay b ξ hξ` is an optimal geodesic for `ξ`. -/
theorem isOptimalGeodesic_optimalRay {b : X} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ Horoboundary b) : IsOptimalGeodesic b ξ (optimalRay b ξ hξ) :=
  (existsUnique_isOptimalGeodesic hξ).choose_spec.1

/-- Uniqueness characterization of `optimalRay b ξ hξ`. -/
theorem optimalRay_unique {b : X} {ξ : HorofunctionCompactification b} (hξ : ξ ∈ Horoboundary b)
    {γ : GeodesicRay b} (hγ : IsOptimalGeodesic b ξ γ) : γ = optimalRay b ξ hξ :=
  (existsUnique_isOptimalGeodesic hξ).choose_spec.2 γ hγ

theorem optimalRay_busemannMap (b : X) (γ : GeodesicRay b) :
    optimalRay b (busemannMap b (visualBoundaryEmb b γ))
      (busemannMap_visualBoundaryEmb b γ ▸
        busemannRayPoint_mem_horoboundary b γ.line γ.isIsometricRay_line γ.line_zero) = γ :=
  (optimalRay_unique _ (isOptimalGeodesic_busemannMap b γ)).symm

/-- Any filter in $X$ converging to $\xi \in \partial_h X_b$ in `HorofunctionCompactification b`
converges to `visualBoundaryEmb b (optimalRay b ξ hξ)` in `VisualCompactification b`. -/
theorem tendsto_visualEmb_optimalRay_of_tendsto_horofunctionEmb {ι : Type*} {l : Filter ι}
    {b : X} {f : ι → X} {ξ : HorofunctionCompactification b}
    (hhoro : Tendsto (horofunctionEmb b ∘ f) l (𝓝 ξ)) (hξ : ξ ∈ Horoboundary b) :
    Tendsto (visualEmb b ∘ f) l (𝓝 (visualBoundaryEmb b (optimalRay b ξ hξ))) := by
  refine tendsto_nhds_of_unique_mapClusterPt fun z hz ↦ ?_
  let l' : Filter ι := l ⊓ Filter.comap (visualEmb b ∘ f) (𝓝 z)
  have hl'_ne : l'.NeBot := neBot_inf_comap_of_clusterPt hz
  have hhoro' : Tendsto (horofunctionEmb b ∘ f) l' (𝓝 ξ) := hhoro.mono_left inf_le_left
  have hvis' : Tendsto (visualEmb b ∘ f) l' (𝓝 z) := Filter.tendsto_comap.mono_left inf_le_right
  have hz_not := notMem_range_visualEmb_of_tendsto_dist_atTop
    (tendsto_dist_atTop_of_tendsto_horoboundary hhoro' hξ) hvis'
  rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hz_not with ⟨γ, rfl⟩
  exact congrArg (visualBoundaryEmb b)
    (optimalRay_unique hξ (isOptimalGeodesic_of_tendsto_visualEmb hhoro' hvis'))

/-- The visual projection $\Pi_b : \overline{X}_b^h \to \overline{X}_b^v$ sending
`horofunctionEmb b x ↦ visualEmb b x` and each boundary point $\xi \in \partial_h X_b$ to
`visualBoundaryEmb b (optimalRay b ξ hξ)`. -/
noncomputable def horoVisualProj (b : X) (ξ : HorofunctionCompactification b) :
    VisualCompactification b := by
  classical
  exact if hξ : ξ ∈ Horoboundary b then
    visualBoundaryEmb b (optimalRay b ξ hξ)
  else visualEmb b (Classical.choose (not_not.mp hξ))

@[simp, grind =] theorem horoVisualProj_horofunctionEmb (b : X) (x : X) :
    horoVisualProj b (horofunctionEmb b x) = visualEmb b x := by
  classical
  have hnot := horofunctionEmb_notMem_horoboundary b x
  simp only [horoVisualProj, dite_eq_right, hnot, not_false_eq_true]
  exact congrArg (visualEmb b)
    (injective_horofunctionEmb b (Classical.choose_spec (not_not.mp hnot)))

@[simp] theorem horoVisualProj_comp_horofunctionEmb (b : X) :
    horoVisualProj b ∘ horofunctionEmb b = visualEmb b := funext (horoVisualProj_horofunctionEmb b)

theorem horoVisualProj_of_mem_horoboundary {b : X} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ Horoboundary b) :
    horoVisualProj b ξ = visualBoundaryEmb b (optimalRay b ξ hξ) := by
  classical simp [horoVisualProj, hξ]

/-- `horoVisualProj b` is a left inverse to `busemannMap b`. -/
@[simp] theorem horoVisualProj_busemannMap (b : X) (z : VisualCompactification b) :
    horoVisualProj b (busemannMap b z) = z := by
  by_cases hz : z ∈ Set.range (visualEmb b)
  · rcases hz with ⟨x, rfl⟩; rw [busemannMap_visualEmb, horoVisualProj_horofunctionEmb]
  · rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hz with ⟨γ, rfl⟩
    rw [horoVisualProj_of_mem_horoboundary (busemannMap_visualBoundaryEmb b γ ▸
      busemannRayPoint_mem_horoboundary b γ.line γ.isIsometricRay_line γ.line_zero),
      optimalRay_busemannMap]

/-- The visual projection `horoVisualProj b : HorofunctionCompactification b →
VisualCompactification b` is continuous. -/
@[continuity, fun_prop] theorem continuous_horoVisualProj (b : X) :
    Continuous (horoVisualProj b) := by
  have hlim_at : ∀ η : HorofunctionCompactification b,
      Tendsto (visualEmb b) (Filter.comap (horofunctionEmb b) (𝓝 η))
        (𝓝 (horoVisualProj b η)) := fun η ↦ by
    by_cases hη : η ∈ Horoboundary b
    · rw [horoVisualProj_of_mem_horoboundary hη]
      exact tendsto_visualEmb_optimalRay_of_tendsto_horofunctionEmb
        (f := id) Filter.tendsto_comap hη
    · rcases not_not.mp hη with ⟨x, rfl⟩
      rw [horoVisualProj_horofunctionEmb,
        ← (isEmbedding_horofunctionEmb b).isInducing.nhds_eq_comap]
      exact (isHausdorffCompactification_visualEmb b).continuous.continuousAt
  rw [continuous_iff_continuousAt]; intro ξ
  rw [ContinuousAt, (closed_nhds_basis (horoVisualProj b ξ)).tendsto_right_iff]
  rintro C ⟨hC_nhds, hC_closed⟩
  rcases Filter.mem_comap.mp (hlim_at ξ hC_nhds) with ⟨V, hV_nhds, hV_sub⟩
  obtain ⟨U, hUV, hU_open, hξU⟩ := _root_.mem_nhds_iff.mp hV_nhds
  refine mem_of_superset (hU_open.mem_nhds hξU) fun η hηU ↦ ?_
  have hl_ne : (Filter.comap (horofunctionEmb b) (𝓝 η)).NeBot :=
    Filter.comap_neBot_iff.mpr fun s hs ↦ by
      rcases _root_.mem_nhds_iff.mp hs with ⟨O, hOs, hO_open, hηO⟩
      obtain ⟨_, hmemO, x, rfl⟩ := (denseRange_horofunctionEmb b).inter_open_nonempty O hO_open
        ⟨η, hηO⟩
      exact ⟨x, hOs hmemO⟩
  exact hC_closed.mem_of_tendsto (hlim_at η)
    (Filter.eventually_comap.mpr (Filter.Eventually.mono (hU_open.mem_nhds hηU)
      fun z hz x hx ↦ hV_sub (hUV (hx.symm ▸ hz))))

/-- Bundled compactification morphism from `horofunctionCompactification b` to
`visualCompactification b`. -/
noncomputable def horofunctionToVisualHom (b : X) :
    (horofunctionCompactification b).Hom (visualCompactification b) :=
  ⟨⟨horoVisualProj b, continuous_horoVisualProj b⟩, horoVisualProj_horofunctionEmb b⟩

@[simp, grind =] theorem horofunctionToVisualHom_apply (b : X)
    (ξ : HorofunctionCompactification b) :
    horofunctionToVisualHom b ξ = horoVisualProj b ξ := rfl

/-- The horofunction compactification is finer than the visual compactification, i.e.
`visualCompactification b ≤ horofunctionCompactification b`. -/
theorem visualCompactification_le_horofunctionCompactification (b : X) :
    visualCompactification b ≤ horofunctionCompactification b := ⟨horofunctionToVisualHom b⟩

/-- Every unit-speed isometric ray $\eta : \mathbb{R} \to X$ (not necessarily starting at $b$)
converges in `VisualCompactification b` to
`horoVisualProj b (busemannPoint b η hη.isAlmostGeodesic)`. -/
theorem tendsto_visualEmb_of_isIsometricRay (b : X) {η : ℝ → X} (hη : IsIsometricRay η) :
    Tendsto (fun t : ℝ ↦ visualEmb b (η t)) atTop
      (𝓝 (horoVisualProj b (busemannPoint b η hη.isAlmostGeodesic))) :=
  (((continuous_horoVisualProj b).tendsto _).comp
    (tendsto_horofunctionEmb_busemannPoint b η hη.isAlmostGeodesic)).congr
      fun t ↦ horoVisualProj_horofunctionEmb b (η t)

/-- `horofunctionCompactification b` is isomorphic to `visualCompactification b` if and only if
`busemannMap b` is continuous. -/
theorem nonempty_horofunction_equiv_visual_iff_continuous_busemannMap (b : X) :
    Nonempty ((horofunctionCompactification b).Equiv (visualCompactification b)) ↔
      Continuous (busemannMap b) := by
  rw [← TopologicalSpace.HausdorffCompactification.le_antisymm_iff_nonempty_equiv,
    and_iff_left (visualCompactification_le_horofunctionCompactification b),
    TopologicalSpace.HausdorffCompactification.le_iff_nonempty_hom]
  exact nonempty_visual_hom_horofunction_iff_continuous_busemannMap b

end OptimalGeodesic

/-! ### Monotonicity along rays and $\mathbb{R}^2$ sharpness counterexample -/

section Monotonicity
variable {X : Type*} [MetricSpace X] [IsStraightSpace X]

/-- For any geodesic ray $\gamma \in D_b$ and any $p \in X$, $t \mapsto h_b(\gamma(t))(p)$ is
antitone on $[0, \infty)$. -/
theorem antitoneOn_horofunctionEmb_line (b : X) (γ : GeodesicRay b) (p : X) :
    AntitoneOn (fun t : ℝ ↦ (horofunctionEmb b (γ.line t)).1 p) (Ici 0) := fun s hs t ht hst ↦ by
  have hdst : dist (γ.line s) (γ.line t) = t - s := by
    rw [isIsometricLine_iff.mp γ.isIsometricLine_line s t, abs_of_nonpos (sub_nonpos.mpr hst),
      neg_sub]
  simp only [horofunctionEmb_apply, dist_base_line, abs_of_nonneg hs, abs_of_nonneg ht]
  linarith [dist_triangle p (γ.line s) (γ.line t)]

/-- For $0 \le s < t$ and any $p \in X$ not on the backward ray $\gamma((-\infty, s])$,
$h_b(\gamma(t))(p) < h_b(\gamma(s))(p)$. -/
theorem horofunctionEmb_line_lt_of_notMem_backwardRay (b : X) (γ : GeodesicRay b) {p : X}
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (hp : p ∉ γ.line '' Iic s) :
    (horofunctionEmb b (γ.line t)).1 p < (horofunctionEmb b (γ.line s)).1 p := by
  refine lt_of_le_of_ne (antitoneOn_horofunctionEmb_line b γ p hs (hs.trans hst.le) hst.le)
    fun heq ↦ hp ?_
  simp only [horofunctionEmb_apply, dist_base_line, abs_of_nonneg hs,
    abs_of_nonneg (hs.trans hst.le)] at heq
  have hdeq : dist (γ.line t) p = (t - s) + dist (γ.line s) p := by
    rw [dist_comm (γ.line t) p, dist_comm (γ.line s) p]; linarith
  by_cases hps : p = γ.line s
  · exact ⟨s, le_rfl, hps.symm⟩
  · set r : ℝ := dist (γ.line s) p; have hr : 0 < r := dist_pos.mpr (Ne.symm hps)
    let ℓp := IsStraightSpace.geodesicLine (γ.line s) p (Ne.symm hps)
    have hℓpr : ℓp r = p := IsStraightSpace.geodesicLine_dist (γ.line s) p (Ne.symm hps)
    let ℓ₂ : ℝ → X := fun u ↦ ℓp (u + s)
    have hℓ₂_iso : IsIsometricLine ℓ₂ := isIsometricLine_iff.mpr fun u v ↦ by
      rw [isIsometricLine_iff.mp (IsStraightSpace.isIsometricLine_geodesicLine _ _ _) (u + s)
        (v + s), add_sub_add_right_eq_sub]
    have hrev_eq := eq_of_isIsometricLine_dist_eq γ.isIsometricLine_line.neg hℓ₂_iso
      (a := -t) (c := -s) (d := r - s) (by linarith) (by linarith)
      (by simp [ℓ₂, ℓp]) (by simp only [ℓ₂, neg_neg, sub_add_cancel, hℓpr]; linarith)
    exact ⟨s - r, show s - r ≤ s by linarith, by
      simpa only [ℓ₂, sub_add_cancel, neg_sub, hℓpr] using congrFun hrev_eq (r - s)⟩

/-- If $p \notin \gamma(\mathbb{R})$, then $t \mapsto h_b(\gamma(t))(p)$ is strictly decreasing
on $[0, \infty)$. -/
theorem strictAntiOn_horofunctionEmb_line (b : X) (γ : GeodesicRay b) {p : X}
    (hp : p ∉ Set.range γ.line) :
    StrictAntiOn (fun t : ℝ ↦ (horofunctionEmb b (γ.line t)).1 p) (Ici 0) :=
  fun _ hs _ _ hst ↦ horofunctionEmb_line_lt_of_notMem_backwardRay b γ hs hst
    fun ⟨r, _, hr⟩ ↦ hp ⟨r, hr⟩

end Monotonicity

section SharpnessCounterexample

/-- Sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`: with basepoint $0$, ray
$\gamma(t) = (t, 0)$, and off-line point $p = (0, 1) \notin \gamma(\mathbb{R})$, one has
$h_0(\gamma(-1))(p) = \sqrt{2} - 1 < 1 = h_0(\gamma(0))(p)$, so $t \mapsto h_0(\gamma(t))(p)$
is not strictly antitone on all of $\mathbb{R}$. -/
theorem not_strictAnti_horofunctionEmb_line_euclideanTwo :
    ∃ (γ : GeodesicRay (0 : EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)),
      p ∉ Set.range γ.line ∧
      (horofunctionEmb (0 : EuclideanSpace ℝ (Fin 2)) (γ.line (-1))).1 p <
        (horofunctionEmb (0 : EuclideanSpace ℝ (Fin 2)) (γ.line 0)).1 p ∧
      ¬ StrictAnti
        (fun t : ℝ ↦ (horofunctionEmb (0 : EuclideanSpace ℝ (Fin 2)) (γ.line t)).1 p) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hℓ : IsIsometricLine (fun t : ℝ ↦ t • e₀) := isIsometricLine_iff.mpr fun s t ↦ by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, he₀, mul_one]
  let γ : GeodesicRay (0 : EuclideanSpace ℝ (Fin 2)) := GeodesicRay.ofLine hℓ (zero_smul ℝ e₀)
  have hline : γ.line = fun t : ℝ ↦ t • e₀ :=
    IsStraightSpace.isIsometricLine_unique_of_eq_of_eq zero_ne_one γ.isIsometricLine_line hℓ
      (by rw [γ.line_zero, zero_smul]) (by rw [γ.line_one, GeodesicRay.ofLine_apply, one_smul])
  have hlt_val : (horofunctionEmb (0 : EuclideanSpace ℝ (Fin 2)) (γ.line (-1))).1 e₁ <
      (horofunctionEmb (0 : EuclideanSpace ℝ (Fin 2)) (γ.line 0)).1 e₁ := by
    have hnorm_m1 : dist e₁ ((-1 : ℝ) • e₀) = Real.sqrt 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, e₀, e₁, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.single, PiLp.single_apply, Fin.isValue]; norm_num
    have hnorm_e1 : dist e₁ (0 : EuclideanSpace ℝ (Fin 2)) = 1 := by simp [e₁]
    have hnorm_0 : dist (0 : EuclideanSpace ℝ (Fin 2)) ((-1 : ℝ) • e₀) = 1 := by
      rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, he₀, mul_one]
    have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [horofunctionEmb_apply, hline, zero_smul, dist_self, sub_zero, hnorm_m1, hnorm_e1,
      hnorm_0]; linarith
  refine ⟨γ, e₁, ?_, hlt_val, fun hanti ↦ lt_asymm hlt_val (hanti (by norm_num : (-1 : ℝ) < 0))⟩
  rintro ⟨t, ht⟩; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hline ▸ ht)
  simp [e₀, e₁] at h1

end SharpnessCounterexample

/-! ### Horoboundary fibers, upper/lower bounds, and local continuity -/

section FiberBounds
variable {X : Type*} [MetricSpace X] [ProperSpace X] [IsStraightSpace X]

/-- The horoboundary fiber $\Pi_b^{-1}(\gamma)$ over a visual boundary ray $\gamma \in D_b$. -/
noncomputable def horoFiber (b : X) (γ : GeodesicRay b) : Set (HorofunctionCompactification b) :=
  horoVisualProj b ⁻¹' {visualBoundaryEmb b γ}

theorem horoFiber_def (b : X) (γ : GeodesicRay b) :
    horoFiber b γ = horoVisualProj b ⁻¹' {visualBoundaryEmb b γ} := rfl

@[simp, grind =] theorem mem_horoFiber_iff {b : X} {γ : GeodesicRay b}
    {ξ : HorofunctionCompactification b} :
    ξ ∈ horoFiber b γ ↔ horoVisualProj b ξ = visualBoundaryEmb b γ := Iff.rfl

/-- Every fiber `horoFiber b γ` is closed in `HorofunctionCompactification b`. -/
theorem isClosed_horoFiber (b : X) (γ : GeodesicRay b) : IsClosed (horoFiber b γ) :=
  isClosed_singleton.preimage (continuous_horoVisualProj b)

/-- Every fiber `horoFiber b γ` is compact. -/
theorem isCompact_horoFiber (b : X) (γ : GeodesicRay b) : IsCompact (horoFiber b γ) :=
  (isClosed_horoFiber b γ).isCompact

/-- The Busemann point `busemannMap b (visualBoundaryEmb b γ)` lies in `horoFiber b γ`. -/
theorem busemannMap_mem_horoFiber (b : X) (γ : GeodesicRay b) :
    busemannMap b (visualBoundaryEmb b γ) ∈ horoFiber b γ := by
  rw [mem_horoFiber_iff, horoVisualProj_busemannMap]

/-- Every fiber `horoFiber b γ` is contained in `Horoboundary b`. -/
theorem horoFiber_subset_horoboundary (b : X) (γ : GeodesicRay b) :
    horoFiber b γ ⊆ Horoboundary b := fun ξ hξ ⟨x, hx⟩ ↦ by
  rw [mem_horoFiber_iff, ← hx, horoVisualProj_horofunctionEmb] at hξ
  exact (range_visualBoundaryEmb_eq_compl_range_visualEmb b).subset ⟨γ, hξ.symm⟩ ⟨x, rfl⟩

/-- `horofunctionCompactification b` is isomorphic to `visualCompactification b` if and only if
every fiber `horoFiber b γ` is a singleton. -/
theorem nonempty_horofunction_equiv_visual_iff_forall_horoFiber_eq_singleton (b : X) :
    Nonempty ((horofunctionCompactification b).Equiv (visualCompactification b)) ↔
      ∀ γ : GeodesicRay b, horoFiber b γ = {busemannMap b (visualBoundaryEmb b γ)} := by
  rw [(horofunctionToVisualHom b).nonempty_equiv_iff_injective_remainderMap]
  refine ⟨fun hinj γ ↦ ?_, fun hsing ⟨ξ₁, hξ₁⟩ ⟨ξ₂, hξ₂⟩ heq ↦ ?_⟩
  · ext ξ; simp only [mem_singleton_iff]
    refine ⟨fun hξ ↦ congrArg Subtype.val (hinj (a₁ := ⟨ξ, horoFiber_subset_horoboundary b γ hξ⟩)
      (a₂ := ⟨busemannMap b (visualBoundaryEmb b γ),
        horoFiber_subset_horoboundary b γ (busemannMap_mem_horoFiber b γ)⟩) (Subtype.ext ?_)),
      fun hξ ↦ hξ ▸ busemannMap_mem_horoFiber b γ⟩
    change horoVisualProj b ξ = horoVisualProj b (busemannMap b (visualBoundaryEmb b γ))
    rw [mem_horoFiber_iff.mp hξ, horoVisualProj_busemannMap]
  · have hproj : horoVisualProj b ξ₁ = horoVisualProj b ξ₂ := congrArg Subtype.val heq
    have hnot : horoVisualProj b ξ₁ ∉ Set.range (visualEmb b) := by
      rw [horoVisualProj_of_mem_horoboundary hξ₁]
      exact (range_visualBoundaryEmb_eq_compl_range_visualEmb b).subset ⟨_, rfl⟩
    rcases (range_visualBoundaryEmb_eq_compl_range_visualEmb b).symm.subset hnot with ⟨γ, hγ⟩
    exact Subtype.ext ((mem_singleton_iff.mp ((hsing γ) ▸ (mem_horoFiber_iff.mpr hγ.symm))).trans
      (mem_singleton_iff.mp ((hsing γ) ▸ (mem_horoFiber_iff.mpr (hproj.symm.trans hγ.symm)))).symm)

/-- Every point $\xi \in \Pi_b^{-1}(\gamma)$ is approached by a sequence of interior points
$\gamma_n(u_n)$ with $u_n > 0$, $u_n \to +\infty$, and $\gamma_n \to \gamma$. -/
theorem exists_seq_ray_tendsto_of_mem_horoFiber {b : X} {γ : GeodesicRay b}
    {ξ : HorofunctionCompactification b} (hξ : ξ ∈ horoFiber b γ) :
    ∃ (γs : ℕ → GeodesicRay b) (us : ℕ → ℝ),
      (∀ n, 0 < us n) ∧ Tendsto us atTop atTop ∧ Tendsto γs atTop (𝓝 γ) ∧
      Tendsto (fun n ↦ horofunctionEmb b ((γs n).line (us n))) atTop (𝓝 ξ) := by
  obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp (denseRange_horofunctionEmb b ξ)
  choose x hx using hy_mem
  have hhoro : Tendsto (horofunctionEmb b ∘ x) atTop (𝓝 ξ) := by
    simpa only [Function.comp_def, hx] using hy_lim
  have hξb : ξ ∈ Horoboundary b := horoFiber_subset_horoboundary b γ hξ
  have hvis : Tendsto (visualEmb b ∘ x) atTop (𝓝 (visualBoundaryEmb b γ)) := by
    have hopt : optimalRay b ξ hξb = γ := injective_visualBoundaryEmb b
      ((horoVisualProj_of_mem_horoboundary hξb).symm.trans (mem_horoFiber_iff.mp hξ))
    simpa only [hopt] using tendsto_visualEmb_optimalRay_of_tendsto_horofunctionEmb hhoro hξb
  obtain ⟨hdist, hdir⟩ := tendsto_visualEmb_boundary_iff.mp hvis
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdist (Ioi_mem_atTop (0 : ℝ)))
  have hne : ∀ n, x (n + N) ≠ b := fun n h ↦ by
    have hpos : 0 < dist b (x (n + N)) := hN (n + N) (Nat.le_add_left N n)
    rw [h, dist_self] at hpos; exact lt_irrefl 0 hpos
  let γs : ℕ → GeodesicRay b := fun n ↦ GeodesicRay.ofPoint b (x (n + N)) (hne n)
  refine ⟨γs, fun n ↦ dist b (x (n + N)), fun n ↦ hN (n + N) (Nat.le_add_left N n),
    hdist.comp (tendsto_add_atTop_nat N), ?_, ?_⟩
  · rw [_root_.tendsto_nhds]; intro U hU hγU
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hdir U (hU.mem_nhds hγU))
    exact Filter.eventually_atTop.mpr
      ⟨M, fun n hn ↦ (hM (n + N) (hn.trans (Nat.le_add_right n N))).2⟩
  · refine (hhoro.comp (tendsto_add_atTop_nat N)).congr fun n ↦ ?_
    change horofunctionEmb b (x (n + N)) = horofunctionEmb b ((γs n).line (dist b (x (n + N))))
    rw [(γs n).line_of_nonneg dist_nonneg]
    exact congrArg (horofunctionEmb b) (GeodesicRay.ofPoint_apply_dist b (x (n + N)) (hne n)).symm

/-- Maximality of Busemann points in fibers: for every $\xi \in \Pi_b^{-1}(\gamma)$ and every
$p \in X$, $\xi(p) \le B_b(\gamma)(p)$. -/
theorem le_busemannRayPoint_of_mem_horoFiber {b : X} {γ : GeodesicRay b}
    {ξ : HorofunctionCompactification b} (hξ : ξ ∈ horoFiber b γ) (p : X) :
    ξ.1 p ≤ (busemannMap b (visualBoundaryEmb b γ)).1 p := by
  obtain ⟨γs, us, _, hus_top, hγs_lim, hhoro⟩ := exists_seq_ray_tendsto_of_mem_horoFiber hξ
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hB_lim : Tendsto (fun t : ℝ ↦ (horofunctionEmb b (γ.line t)).1 p) atTop
      (𝓝 ((busemannMap b (visualBoundaryEmb b γ)).1 p)) := by
    rw [busemannMap_visualBoundaryEmb]
    exact (((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp
      (tendsto_horofunctionEmb_busemannRayPoint b γ.line γ.isIsometricRay_line γ.line_zero)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (hB_lim (Iio_mem_nhds (show (busemannMap b (visualBoundaryEmb b γ)).1 p <
      (busemannMap b (visualBoundaryEmb b γ)).1 p + ε / 2 by linarith)))
  set M' : ℝ := max 0 M; have hM'_nn : 0 ≤ M' := le_max_left 0 M
  have hBM' : (horofunctionEmb b (γ.line M')).1 p <
      (busemannMap b (visualBoundaryEmb b γ)).1 p + ε / 2 := hM M' (le_max_right 0 M)
  have hclose : ∀ᶠ n in atTop, dist ((γs n).line M') (γ.line M') < ε / 4 :=
    (Metric.tendsto_nhds.mp ((((continuous_line_eval b).comp
      (continuous_id.prodMk continuous_const)).tendsto γ).comp hγs_lim)) (ε / 4) (by positivity)
  have hpt_ξ : Tendsto (fun n ↦ (horofunctionEmb b ((γs n).line (us n))).1 p) atTop (𝓝 (ξ.1 p)) :=
    (((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp hhoro
  refine le_of_tendsto hpt_ξ ?_
  filter_upwards [hus_top (Ici_mem_atTop M'), hclose] with n hun hdn
  have hanti := antitoneOn_horofunctionEmb_line b (γs n) p hM'_nn (hM'_nn.trans hun) hun
  have hpert := (abs_le.mp (abs_horofunctionEmb_sub_le b ((γs n).line M') (γ.line M') p)).2
  linarith

omit [ProperSpace X] in
/-- Lower bound from Busemann points: if $x_n = \gamma_n(t_n)$ ($t_n \ge 0$) converges to $\xi$
in `HorofunctionCompactification b`, then for every $p \in X$,
$\liminf_{n \to \infty} B_b(\gamma_n)(p) \le \xi(p)$. -/
theorem liminf_busemannMap_le_of_tendsto {b : X} {γs : ℕ → GeodesicRay b} {ts : ℕ → ℝ}
    (hts : ∀ n, 0 ≤ ts n) {ξ : HorofunctionCompactification b}
    (hhoro : Tendsto (fun n ↦ horofunctionEmb b ((γs n).line (ts n))) atTop (𝓝 ξ)) (p : X) :
    liminf (fun n ↦ (busemannMap b (visualBoundaryEmb b (γs n))).1 p) atTop ≤ ξ.1 p := by
  have hpt_ξ : Tendsto (fun n ↦ (horofunctionEmb b ((γs n).line (ts n))).1 p) atTop (𝓝 (ξ.1 p)) :=
    (((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp hhoro
  have hle_n : ∀ n, (busemannMap b (visualBoundaryEmb b (γs n))).1 p ≤
      (horofunctionEmb b ((γs n).line (ts n))).1 p := fun n ↦ by
    rw [busemannMap_visualBoundaryEmb, busemannRayPoint_apply, horofunctionEmb_apply,
      dist_base_line, abs_of_nonneg (hts n)]
    exact busemannRay_le_dist_sub (γs n).isIsometricRay_line p (hts n)
  have hu : IsBoundedUnder (· ≥ ·) atTop
      (fun n ↦ (busemannMap b (visualBoundaryEmb b (γs n))).1 p) :=
    ⟨-dist p b, Filter.eventually_map.mpr (Eventually.of_forall fun n ↦
      (abs_le.mp ((busemannMap b (visualBoundaryEmb b (γs n))).abs_val_le p)).1)⟩
  simpa only [hpt_ξ.liminf_eq] using
    Filter.liminf_le_liminf (Eventually.of_forall hle_n) hu hpt_ξ.isCoboundedUnder_ge

/-- Local continuity criterion for the Busemann map: for any geodesic ray $\gamma \in D_b$, the
following are equivalent:
1. the boundary restriction `δ ↦ busemannMap b (visualBoundaryEmb b δ)` is continuous at `γ`;
2. the fiber `horoFiber b γ` is the singleton `{busemannMap b (visualBoundaryEmb b γ)}`;
3. `busemannMap b` is continuous at `visualBoundaryEmb b γ`. -/
theorem continuousAt_busemannMap_tfae (b : X) (γ : GeodesicRay b) :
    List.TFAE
      [ ContinuousAt (fun δ : GeodesicRay b ↦ busemannMap b (visualBoundaryEmb b δ)) γ,
        horoFiber b γ = {busemannMap b (visualBoundaryEmb b γ)},
        ContinuousAt (busemannMap b) (visualBoundaryEmb b γ) ] := by
  tfae_have 1 → 2 := fun hcont ↦ by
    ext ξ; simp only [mem_singleton_iff]
    refine ⟨fun hξ ↦ Subtype.ext (ContinuousMap.ext fun p ↦ le_antisymm
      (le_busemannRayPoint_of_mem_horoFiber hξ p) ?_), fun hξ ↦ hξ ▸ busemannMap_mem_horoFiber b γ⟩
    obtain ⟨γs, us, hus_pos, _, hγs_lim, hhoro⟩ := exists_seq_ray_tendsto_of_mem_horoFiber hξ
    have hB_lim : Tendsto (fun n ↦ (busemannMap b (visualBoundaryEmb b (γs n))).1 p) atTop
        (𝓝 ((busemannMap b (visualBoundaryEmb b γ)).1 p)) :=
      (((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp
        (hcont.tendsto.comp hγs_lim)
    simpa only [hB_lim.liminf_eq] using
      liminf_busemannMap_le_of_tendsto (fun n ↦ (hus_pos n).le) hhoro p
  tfae_have 2 → 3 := fun hsing ↦ tendsto_nhds_of_unique_mapClusterPt fun η hη ↦ by
    have hproj_cl : ClusterPt (horoVisualProj b η)
        (Filter.map (horoVisualProj b ∘ busemannMap b) (𝓝 (visualBoundaryEmb b γ))) := by
      rw [← Filter.map_map]; exact hη.map (continuous_horoVisualProj b).continuousAt tendsto_map
    rw [show horoVisualProj b ∘ busemannMap b = id from funext (horoVisualProj_busemannMap b),
      Filter.map_id] at hproj_cl
    exact mem_singleton_iff.mp (hsing ▸ mem_horoFiber_iff.mpr (eq_of_nhds_neBot hproj_cl))
  tfae_have 3 → 1 := fun hcont ↦ hcont.comp (continuous_visualBoundaryEmb b).continuousAt
  tfae_finish

end FiberBounds

/-! ### Path-connectedness of fibers and horoboundary connectedness -/

section Connectedness
variable {X : Type*} [MetricSpace X] [ProperSpace X] [IsStraightSpace X]

private lemma exists_seq_interval_of_tendsto_ray {b : X} {γ : GeodesicRay b}
    {γs : ℕ → GeodesicRay b} {us : ℕ → ℝ} {ξ : HorofunctionCompactification b}
    (hus_top : Tendsto us atTop atTop) (hγs_lim : Tendsto γs atTop (𝓝 γ))
    (hhoro : Tendsto (fun n ↦ horofunctionEmb b ((γs n).line (us n))) atTop (𝓝 ξ)) :
    ∃ (N₀ : ℕ) (ls : ℕ → ℝ),
      (∀ n, 0 ≤ ls n ∧ ls n ≤ us (n + N₀)) ∧ Tendsto ls atTop atTop ∧
      Tendsto (fun n ↦ horofunctionEmb b ((γs (n + N₀)).line (ls n))) atTop
        (𝓝 (busemannMap b (visualBoundaryEmb b γ))) ∧
      Tendsto (fun n ↦ horofunctionEmb b ((γs (n + N₀)).line (us (n + N₀)))) atTop (𝓝 ξ) := by
  classical
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (k : ℝ) ≤ us n ∧ dist ((γs n).line (k : ℝ)) (γ.line (k : ℝ)) < 1 / ((k : ℝ) + 1) :=
    fun k ↦ by
      have h1 : ∀ᶠ n in atTop, (k : ℝ) ≤ us n := hus_top (Ici_mem_atTop (k : ℝ))
      have h2 : ∀ᶠ n in atTop, dist ((γs n).line (k : ℝ)) (γ.line (k : ℝ)) < 1 / ((k : ℝ) + 1) :=
        (Metric.tendsto_nhds.mp ((((continuous_line_eval b).comp
          (continuous_id.prodMk continuous_const)).tendsto γ).comp hγs_lim))
          (1 / ((k : ℝ) + 1)) (by positivity)
      exact Filter.eventually_atTop.mp (h1.and h2)
  choose N₀ hN₀ using hstep
  let N : ℕ → ℕ := Nat.rec (N₀ 0) fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hN_ge : ∀ k, N₀ k ≤ N k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ k => exact le_max_right _ _
  have hex_k : ∀ n, ∃ k, n < N (k + 1) := fun n ↦
    ⟨n, lt_of_le_of_lt (hN_strict.id_le n) (hN_strict (Nat.lt_succ_self n))⟩
  let ls : ℕ → ℝ := fun n ↦ ((Nat.find (hex_k n) : ℕ) : ℝ)
  have hls_prop : ∀ n ≥ N 0, 0 ≤ ls n ∧ ls n ≤ us n ∧
      dist ((γs n).line (ls n)) (γ.line (ls n)) < 1 / (ls n + 1) := fun n hn ↦ by
    set k := Nat.find (hex_k n) with hk_def
    have hNk_le : N k ≤ n := by
      cases hk : k with
      | zero => exact hn
      | succ j => exact le_of_not_gt (Nat.find_min (hex_k n) (hk_def ▸ hk ▸ Nat.lt_succ_self j))
    have hprop := hN₀ k n ((hN_ge k).trans hNk_le)
    exact ⟨Nat.cast_nonneg k, hprop.1, hprop.2⟩
  have hls_top : Tendsto ls atTop atTop := Filter.tendsto_atTop.mpr fun M ↦
    Filter.eventually_atTop.mpr ⟨N (Nat.ceil (max 0 M)), fun n hn ↦ by
      set K := Nat.ceil (max 0 M); set k := Nat.find (hex_k n)
      have hK_le : K ≤ k := by
        by_contra hlt
        have h1 : n < N (k + 1) := Nat.find_spec (hex_k n)
        have h2 : N (k + 1) ≤ N K := hN_strict.monotone (Nat.succ_le_of_lt (not_le.mp hlt))
        omega
      exact (le_max_right 0 M).trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hK_le))⟩
  refine ⟨N 0, fun n ↦ ls (n + N 0),
    fun n ↦ ⟨(hls_prop _ (Nat.le_add_left _ _)).1, (hls_prop _ (Nat.le_add_left _ _)).2.1⟩,
    hls_top.comp (tendsto_add_atTop_nat (N 0)), ?_, hhoro.comp (tendsto_add_atTop_nat (N 0))⟩
  rw [busemannMap_visualBoundaryEmb]
  refine tendsto_subtype_rng.mpr (tendsto_compactOpen_of_pointwise_lipschitzWith_one
    (fun n ↦ lipschitzWith_one_horofunctionMap b _)
    (lipschitzWith_one_busemannRay γ.isIsometricRay_line) fun p ↦ ?_)
  have hB_pt : Tendsto (fun n ↦ (horofunctionEmb b (γ.line (ls (n + N 0)))).1 p) atTop
      (𝓝 (busemannRay γ.line p)) := by
    simpa only [Function.comp_def, busemannRayPoint_apply] using
      (((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp
        ((tendsto_horofunctionEmb_busemannRayPoint b γ.line γ.isIsometricRay_line γ.line_zero).comp
          (hls_top.comp (tendsto_add_atTop_nat (N 0))))
  have hdiff : Tendsto (fun n ↦ (horofunctionEmb b ((γs (n + N 0)).line (ls (n + N 0)))).1 p -
      (horofunctionEmb b (γ.line (ls (n + N 0)))).1 p) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n ↦ 2 / (ls (n + N 0) + 1))
      (Eventually.of_forall fun n ↦ ?_)
      (by have hinv : Tendsto (fun n ↦ (ls (n + N 0) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
              (hls_top.comp (tendsto_add_atTop_nat (N 0))))
          simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hinv)
    rw [Real.norm_eq_abs]
    have h1 := abs_horofunctionEmb_sub_le b ((γs (n + N 0)).line (ls (n + N 0)))
      (γ.line (ls (n + N 0))) p
    have h2 := (hls_prop (n + N 0) (Nat.le_add_left _ _)).2.2
    have hmul : 2 * (1 / (ls (n + N 0) + 1)) = 2 / (ls (n + N 0) + 1) := by ring
    linarith
  rw [busemannRayPoint_apply]; simpa only [zero_add, sub_add_cancel] using hdiff.add hB_pt

omit [IsStraightSpace X] in
private lemma exists_controlFunctional (b : X) :
    ∃ I : HorofunctionCompactification b → ℝ, Continuous I ∧
      ∀ ξ η : HorofunctionCompactification b, (∀ p : X, ξ.1 p ≤ η.1 p) → ξ ≠ η → I ξ < I η := by
  have : Nonempty X := ⟨b⟩
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq X
  let w : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ i / (1 + dist (d i) b)
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by
    have : (0 : ℝ) < 1 + dist (d i) b := by linarith [dist_nonneg (x := d i) (y := b)]
    positivity
  have hterm_le : ∀ (ξ : HorofunctionCompactification b) (i : ℕ),
      ‖ξ.1 (d i) * w i‖ ≤ (1 / 2 : ℝ) ^ i := fun ξ i ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos i)]
    have h1 := ξ.abs_val_le (d i)
    have h2 : (0 : ℝ) < 1 + dist (d i) b := by linarith [dist_nonneg (x := d i) (y := b)]
    have h3 : |ξ.1 (d i)| / (1 + dist (d i) b) ≤ 1 := (div_le_one h2).mpr (by linarith)
    calc |ξ.1 (d i)| * ((1 / 2 : ℝ) ^ i / (1 + dist (d i) b))
        = (|ξ.1 (d i)| / (1 + dist (d i) b)) * (1 / 2 : ℝ) ^ i := by ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ i := by gcongr
      _ = (1 / 2 : ℝ) ^ i := one_mul _
  have hsum_half : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun ξ ↦ ∑' i : ℕ, ξ.1 (d i) * w i,
    continuous_tsum (fun i ↦ (((continuous_eval_const (d i)).comp continuous_subtype_val).mul
      continuous_const)) hsum_half (fun i ξ ↦ hterm_le ξ i), fun ξ η hle hne ↦ ?_⟩
  have hnonempty : {p : X | ξ.1 p < η.1 p}.Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne (Subtype.ext (ContinuousMap.ext fun p ↦ le_antisymm (hle p) (by
      by_contra hlt; exact Set.notMem_empty p (hempty ▸ (not_le.mp hlt : p ∈ _)))))
  obtain ⟨_, hp_lt, i₀, rfl⟩ :=
    hd_dense.inter_open_nonempty _ (isOpen_lt ξ.1.continuous η.1.continuous) hnonempty
  exact (Summable.of_norm_bounded hsum_half (hterm_le ξ)).tsum_lt_tsum (i := i₀)
    (fun i ↦ mul_le_mul_of_nonneg_right (hle (d i)) (hw_pos i).le)
    (mul_lt_mul_of_pos_right hp_lt (hw_pos i₀)) (Summable.of_norm_bounded hsum_half (hterm_le η))

/-- Given rays $\gamma_n \to \gamma$ and times $u_n \to +\infty$ with
$h_b(\gamma_n(u_n)) \to \xi \in \Pi_b^{-1}(\gamma)$, there exists a continuous path $\alpha$ in
`horoFiber b γ` from `busemannMap b (visualBoundaryEmb b γ)` to $\xi$ such that every point
$\alpha(t)$ along the path is approached along a strictly monotone subsequence $\gamma_{\psi(k)}$
and times $t_k \to +\infty$. -/
theorem exists_path_horoFiber_of_tendsto_ray {b : X} {γ : GeodesicRay b}
    {γs : ℕ → GeodesicRay b} {us : ℕ → ℝ} {ξ : HorofunctionCompactification b}
    (hξ : ξ ∈ horoFiber b γ) (hγs_lim : Tendsto γs atTop (𝓝 γ))
    (hus_top : Tendsto us atTop atTop)
    (hhoro : Tendsto (fun n ↦ horofunctionEmb b ((γs n).line (us n))) atTop (𝓝 ξ)) :
    ∃ α : Path (busemannMap b (visualBoundaryEmb b γ)) ξ,
      (∀ t : unitInterval, α t ∈ horoFiber b γ) ∧
      ∀ t : unitInterval, ∃ (ψ : ℕ → ℕ) (ts : ℕ → ℝ),
        StrictMono ψ ∧ Tendsto ts atTop atTop ∧
        Tendsto (fun k ↦ horofunctionEmb b ((γs (ψ k)).line (ts k))) atTop (𝓝 (α t)) := by
  by_cases heq : ξ = busemannMap b (visualBoundaryEmb b γ)
  · subst heq
    exact ⟨Path.refl _, fun _ ↦ busemannMap_mem_horoFiber b γ,
      fun _ ↦ ⟨id, us, strictMono_id, hus_top, hhoro⟩⟩
  obtain ⟨I, hI_cont, hI_strict⟩ := exists_controlFunctional b
  have hI_lt : I ξ < I (busemannMap b (visualBoundaryEmb b γ)) :=
    hI_strict ξ _ (le_busemannRayPoint_of_mem_horoFiber hξ) heq
  obtain ⟨N₁, ls, hlu, hls_top, hB_lim, hξ_lim⟩ :=
    exists_seq_interval_of_tendsto_ray hus_top hγs_lim hhoro
  let γs₁ : ℕ → GeodesicRay b := fun n ↦ γs (n + N₁)
  let us₁ : ℕ → ℝ := fun n ↦ us (n + N₁)
  have hγs₁_lim : Tendsto γs₁ atTop (𝓝 γ) := hγs_lim.comp (tendsto_add_atTop_nat N₁)
  let F : ℕ → ℝ → ℝ := fun n r ↦ I (horofunctionEmb b ((γs₁ n).line r))
  have hF_cont : ∀ n, Continuous (F n) := fun n ↦
    hI_cont.comp ((continuous_horofunctionEmb b).comp
      ((isIsometricLine_iff_isometry.mp (γs₁ n).isIsometricLine_line).continuous))
  have hF_anti : ∀ n, StrictAntiOn (F n) (Ici 0) := fun n r₁ hr₁ r₂ hr₂ hlt ↦
    hI_strict _ _ (fun p ↦ antitoneOn_horofunctionEmb_line b (γs₁ n) p hr₁ hr₂ hlt.le) fun h ↦ by
      have hd := isIsometricLine_iff.mp (γs₁ n).isIsometricLine_line r₂ r₁
      rw [injective_horofunctionEmb b h, dist_self] at hd; linarith [abs_of_pos (sub_pos.mpr hlt)]
  have hFl_lim := (hI_cont.tendsto _).comp hB_lim
  have hFu_lim := (hI_cont.tendsto _).comp hξ_lim
  have hdiff : ∀ᶠ n in atTop, 0 < F n (ls n) - F n (us₁ n) :=
    (hFl_lim.sub hFu_lim) (Ioi_mem_nhds (sub_pos.mpr hI_lt))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hdiff.mono fun _ hn ↦ sub_pos.mp hn)
  let γs' : ℕ → GeodesicRay b := fun n ↦ γs₁ (n + N₀)
  let ls' : ℕ → ℝ := fun n ↦ ls (n + N₀); let us' : ℕ → ℝ := fun n ↦ us₁ (n + N₀)
  let F' : ℕ → ℝ → ℝ := fun n ↦ F (n + N₀)
  have hlu' : ∀ n, 0 ≤ ls' n ∧ ls' n ≤ us' n := fun n ↦ hlu (n + N₀)
  have hFlu' : ∀ n, F' n (us' n) < F' n (ls' n) := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  let E : ℝ → ℝ := fun t ↦ (1 - t) * I (busemannMap b (visualBoundaryEmb b γ)) + t * I ξ
  have hE_cont : Continuous E := ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)
  let En : ℕ → ℝ → ℝ := fun n t ↦ (1 - t) * F' n (ls' n) + t * F' n (us' n)
  have hEn_lim : ∀ t : ℝ, Tendsto (fun n ↦ En n t) atTop (𝓝 (E t)) := fun t ↦
    (tendsto_const_nhds.mul (hFl_lim.comp (tendsto_add_atTop_nat N₀))).add
      (tendsto_const_nhds.mul (hFu_lim.comp (tendsto_add_atTop_nat N₀)))
  choose sn hsn_mem hsn_eq using fun (n : ℕ) (t : unitInterval) ↦
    show ∃ s ∈ Icc (ls' n) (us' n), F' n s = En n t from
      intermediate_value_Icc' (hlu' n).2 (hF_cont (n + N₀)).continuousOn
        ⟨by nlinarith [t.2.1, t.2.2, (hFlu' n).le], by nlinarith [t.2.1, t.2.2, (hFlu' n).le]⟩
  have hsn_mono : ∀ (n : ℕ) {t₁ t₂ : unitInterval}, (t₁ : ℝ) ≤ t₂ → sn n t₁ ≤ sn n t₂ := by
    intro n t₁ t₂ ht; by_contra hlt; push Not at hlt
    have hFlt : F' n (sn n t₁) < F' n (sn n t₂) :=
      hF_anti (n + N₀) ((hlu' n).1.trans (hsn_mem n t₂).1) ((hlu' n).1.trans (hsn_mem n t₁).1) hlt
    rw [hsn_eq n t₁, hsn_eq n t₂] at hFlt; have := hFlu' n; nlinarith
  have hsn_zero : ∀ n, sn n 0 = ls' n := fun n ↦ le_antisymm (by
    by_contra hgt; push Not at hgt
    have hFlt : F' n (sn n 0) < F' n (ls' n) :=
      hF_anti (n + N₀) (hlu' n).1 ((hlu' n).1.trans (hsn_mem n 0).1) hgt
    rw [hsn_eq n 0] at hFlt; simp [En] at hFlt) (hsn_mem n 0).1
  have hsn_one : ∀ n, sn n 1 = us' n := fun n ↦ le_antisymm (hsn_mem n 1).2 (by
    by_contra hlt; push Not at hlt
    have hFlt : F' n (us' n) < F' n (sn n 1) :=
      hF_anti (n + N₀) ((hlu' n).1.trans (hsn_mem n 1).1) ((hlu' n).1.trans (hlu' n).2) hlt
    rw [hsn_eq n 1] at hFlt; simp [En] at hFlt)
  let Q : Type := { q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1 }
  let qToI : Q → unitInterval := fun q ↦ ⟨(q.1 : ℝ), q.2⟩
  obtain ⟨αQ, -, φ, hφ_strict, hαQ_pi⟩ := isCompact_univ.tendsto_subseq
    (x := fun (n : ℕ) (q : Q) ↦ horofunctionEmb b ((γs' n).line (sn n (qToI q)))) (fun _ ↦ trivial)
  have hαQ_lim : ∀ q : Q,
      Tendsto (fun n ↦ horofunctionEmb b ((γs' (φ n)).line (sn (φ n) (qToI q)))) atTop
        (𝓝 (αQ q)) := tendsto_pi_nhds.mp hαQ_pi
  have hαQ_I : ∀ q : Q, I (αQ q) = E (q.1 : ℝ) := fun q ↦ tendsto_nhds_unique
    (((hI_cont.tendsto _).comp (hαQ_lim q)).congr fun n ↦ hsn_eq (φ n) (qToI q))
    ((hEn_lim (q.1 : ℝ)).comp hφ_strict.tendsto_atTop)
  have hαQ_fib : ∀ q : Q, αQ q ∈ horoFiber b γ := fun q ↦ by
    rw [mem_horoFiber_iff]
    refine tendsto_nhds_unique ((((continuous_horoVisualProj b).tendsto _).comp
      (hαQ_lim q)).congr fun n ↦ horoVisualProj_horofunctionEmb b _) ?_
    rw [tendsto_visualEmb_boundary_iff]
    have hsn_top := tendsto_atTop_mono (fun n ↦ (hsn_mem (φ n) (qToI q)).1)
      ((hls_top.comp (tendsto_add_atTop_nat N₀)).comp hφ_strict.tendsto_atTop)
    have hsn_nn : ∀ᶠ n in atTop, 0 ≤ sn (φ n) (qToI q) := hsn_top (Ici_mem_atTop (0 : ℝ))
    refine ⟨hsn_top.congr' (hsn_nn.mono fun n hn ↦ by
      dsimp only; rw [dist_base_line, abs_of_nonneg hn]), fun U hU ↦ ?_⟩
    filter_upwards [hsn_top (Ioi_mem_atTop (0 : ℝ)),
      ((hγs₁_lim.comp (tendsto_add_atTop_nat N₀)).comp hφ_strict.tendsto_atTop) hU] with n hn hmem
    have hpos : 0 < sn (φ n) (qToI q) := hn
    have hline : (γs' (φ n)).line (sn (φ n) (qToI q)) = (γs' (φ n)) ⟨_, hpos.le⟩ :=
      (γs' (φ n)).line_of_nonneg hpos.le
    have hne' : (γs' (φ n)).line (sn (φ n) (qToI q)) ≠ b := fun h ↦ by
      have hd := dist_base_line (γs' (φ n)) (sn (φ n) (qToI q))
      rw [h, dist_self, abs_of_pos hpos] at hd; linarith
    refine ⟨hne', ?_⟩
    have heq_ray :
        GeodesicRay.ofPoint b ((γs' (φ n)).line (sn (φ n) (qToI q))) hne' = γs' (φ n) := by
      have h := GeodesicRay.ofPoint_apply_ray (γs' (φ n)) hpos (hline ▸ hne'); convert h using 2
    rwa [heq_ray]
  have hαQ_anti : ∀ q₁ q₂ : Q, (q₁.1 : ℝ) ≤ (q₂.1 : ℝ) → ∀ p : X, (αQ q₂).1 p ≤ (αQ q₁).1 p :=
    fun q₁ q₂ hle p ↦ le_of_tendsto_of_tendsto
      ((((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp (hαQ_lim q₂))
      ((((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp (hαQ_lim q₁))
      (Eventually.of_forall fun n ↦ antitoneOn_horofunctionEmb_line b (γs' (φ n)) p
        ((hlu' (φ n)).1.trans (hsn_mem (φ n) (qToI q₁)).1)
        ((hlu' (φ n)).1.trans (hsn_mem (φ n) (qToI q₂)).1) (hsn_mono (φ n) hle))
  have hαQ_zero : αQ ⟨0, by norm_num⟩ = busemannMap b (visualBoundaryEmb b γ) :=
    tendsto_nhds_unique ((hαQ_lim ⟨0, by norm_num⟩).congr fun n ↦ by
      rw [show qToI ⟨0, by norm_num⟩ = 0 from Subtype.ext (by norm_num [qToI]), hsn_zero]; rfl)
      ((hB_lim.comp (tendsto_add_atTop_nat N₀)).comp hφ_strict.tendsto_atTop)
  have hαQ_one : αQ ⟨1, by norm_num⟩ = ξ :=
    tendsto_nhds_unique ((hαQ_lim ⟨1, by norm_num⟩).congr fun n ↦ by
      rw [show qToI ⟨1, by norm_num⟩ = 1 from Subtype.ext (by norm_num [qToI]), hsn_one]; rfl)
      ((hξ_lim.comp (tendsto_add_atTop_nat N₀)).comp hφ_strict.tendsto_atTop)
  have hex_ext : ∀ t : unitInterval, ∃ η ∈ horoFiber b γ,
      (∀ q : Q, (q.1 : ℝ) ≤ t → ∀ p : X, η.1 p ≤ (αQ q).1 p) ∧
      (∀ q : Q, (t : ℝ) ≤ (q.1 : ℝ) → ∀ p : X, (αQ q).1 p ≤ η.1 p) ∧ I η = E t := fun t ↦ by
    by_cases ht0 : (t : ℝ) = 0
    · refine ⟨busemannMap b (visualBoundaryEmb b γ), busemannMap_mem_horoFiber b γ,
        fun q hq p ↦ ?_, fun q _ p ↦ ?_, by simp [E, ht0]⟩
      · rw [ht0] at hq
        rw [show q = ⟨0, by norm_num⟩ from Subtype.ext (by exact_mod_cast le_antisymm hq q.2.1),
          hαQ_zero]
      · rw [← hαQ_zero]; exact hαQ_anti ⟨0, by norm_num⟩ q (by simpa using q.2.1) p
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      choose qk hqk_gt hqk_le using (fun k : ℕ ↦ by
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((t : ℝ) - 1 / ((k : ℝ) + 1)) < t from
          max_lt ht_pos (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]))
        exact ⟨⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans t.2.2⟩,
          (le_max_right _ _).trans_lt hq1, hq2.le⟩ :
        ∀ k : ℕ, ∃ q : Q, (t : ℝ) - 1 / ((k : ℝ) + 1) < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ t)
      have hqk_lim : Tendsto (fun k : ℕ ↦ ((qk k).1 : ℝ)) atTop (𝓝 (t : ℝ)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun k : ℕ ↦ (t : ℝ) - 1 / ((k : ℝ) + 1)) (h := fun _ : ℕ ↦ (t : ℝ))
          (by simpa only [sub_zero] using
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          tendsto_const_nhds (fun k ↦ (hqk_gt k).le) hqk_le
      obtain ⟨η, -, ψ, hψ_strict, hη_lim⟩ :=
        isCompact_univ.tendsto_subseq (x := fun k ↦ αQ (qk k)) (fun _ ↦ trivial)
      have hη_I : I η = E t := tendsto_nhds_unique
        (((hI_cont.tendsto _).comp hη_lim).congr fun k ↦ hαQ_I (qk (ψ k)))
        ((hE_cont.tendsto _).comp (hqk_lim.comp hψ_strict.tendsto_atTop))
      have hη_ge : ∀ q : Q, (t : ℝ) ≤ (q.1 : ℝ) → ∀ p : X, (αQ q).1 p ≤ η.1 p := fun q hq p ↦
        ge_of_tendsto ((((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp
          hη_lim) (Eventually.of_forall fun k ↦ hαQ_anti (qk (ψ k)) q ((hqk_le _).trans hq) p)
      have hη_le : ∀ q : Q, (q.1 : ℝ) ≤ t → ∀ p : X, η.1 p ≤ (αQ q).1 p := fun q hq p ↦ by
        by_cases hqt : (q.1 : ℝ) < t
        · have hev_q : ∀ᶠ k in atTop, (q.1 : ℝ) < ((qk (ψ k)).1 : ℝ) :=
            (hqk_lim.comp hψ_strict.tendsto_atTop) (Ioi_mem_nhds hqt)
          exact le_of_tendsto ((((continuous_eval_const p).comp continuous_subtype_val).tendsto
            _).comp hη_lim) (hev_q.mono fun k hk ↦ hαQ_anti q (qk (ψ k)) (le_of_lt hk) p)
        · have hqeq : (q.1 : ℝ) = t := le_antisymm hq (not_lt.mp hqt)
          rw [show αQ q = η from by_contra fun hne ↦ by
            have hlt := hI_strict (αQ q) η (hη_ge q hqeq.symm.le) hne
            rw [hαQ_I q, hqeq, hη_I] at hlt; exact lt_irrefl _ hlt]
      exact ⟨η, (isClosed_horoFiber b γ).mem_of_tendsto hη_lim
        (Eventually.of_forall fun k ↦ hαQ_fib _), hη_le, hη_ge, hη_I⟩
  choose α hα_fib hα_le hα_ge hα_I using hex_ext
  have hα_anti : ∀ t₁ t₂ : unitInterval, (t₁ : ℝ) ≤ t₂ → ∀ p : X, (α t₂).1 p ≤ (α t₁).1 p := by
    intro t₁ t₂ hle p; rcases eq_or_lt_of_le hle with heq | hlt
    · rw [Subtype.ext heq]
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      exact (hα_le t₂ ⟨q, t₁.2.1.trans hq1.le, hq2.le.trans t₂.2.2⟩ hq2.le p).trans
        (hα_ge t₁ ⟨q, t₁.2.1.trans hq1.le, hq2.le.trans t₂.2.2⟩ hq1.le p)
  have hα_zero : α 0 = busemannMap b (visualBoundaryEmb b γ) := by_contra fun hne ↦ by
    have hlt := hI_strict _ _ (hαQ_zero ▸ hα_ge 0 ⟨0, by norm_num⟩ (by norm_num)) (Ne.symm hne)
    rw [hα_I 0] at hlt; dsimp only [E] at hlt; norm_num at hlt
  have hα_one : α 1 = ξ := by_contra fun hne ↦ by
    have hlt := hI_strict _ _ (hαQ_one ▸ hα_le 1 ⟨1, by norm_num⟩ (by norm_num)) hne
    rw [hα_I 1] at hlt; dsimp only [E] at hlt; norm_num at hlt
  have hα_cont : Continuous α := continuous_iff_seqContinuous.mpr fun ts t hts ↦
    tendsto_nhds_of_unique_mapClusterPt fun η hη ↦ by
      obtain ⟨ψ, hψ_strict, hψ_lim⟩ := MapClusterPt.tendsto_subseq hη
      have hη_I : I η = E t := tendsto_nhds_unique
        (((hI_cont.tendsto _).comp hψ_lim).congr fun k ↦ hα_I (ts (ψ k)))
        ((hE_cont.tendsto _).comp
          ((continuous_subtype_val.tendsto _).comp (hts.comp hψ_strict.tendsto_atTop)))
      have hcases : (∃ᶠ k in atTop, (ts (ψ k) : ℝ) ≤ t) ∨ (∃ᶠ k in atTop, (t : ℝ) ≤ ts (ψ k)) := by
        by_contra hnot; push Not at hnot
        obtain ⟨k, hk1, hk2⟩ := (hnot.1.and hnot.2).exists; linarith
      rcases hcases with hfreq | hfreq
      · by_contra hne
        have hlt := hI_strict (α t) η (fun p ↦ by_contra fun hlt ↦ by
          have hpt := (((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp
            hψ_lim
          obtain ⟨k, hkle, hklt⟩ :=
            (hfreq.and_eventually (hpt (Iio_mem_nhds (not_le.mp hlt)))).exists
          exact not_lt.mpr (hα_anti (ts (ψ k)) t hkle p) hklt) (Ne.symm hne)
        rw [hα_I t, hη_I] at hlt; exact lt_irrefl _ hlt
      · by_contra hne
        have hlt := hI_strict η (α t) (fun p ↦ by_contra fun hlt ↦ by
          have hpt := (((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp
            hψ_lim
          obtain ⟨k, hkle, hkgt⟩ :=
            (hfreq.and_eventually (hpt (Ioi_mem_nhds (not_le.mp hlt)))).exists
          exact not_lt.mpr (hα_anti t (ts (ψ k)) hkle p) hkgt) hne
        rw [hα_I t, hη_I] at hlt; exact lt_irrefl _ hlt
  have hα_subseq : ∀ t : unitInterval, ∃ (ψ : ℕ → ℕ) (ts : ℕ → ℝ),
      StrictMono ψ ∧ Tendsto ts atTop atTop ∧
      Tendsto (fun k ↦ horofunctionEmb b ((γs (ψ k)).line (ts k))) atTop (𝓝 (α t)) := by
    intro t
    obtain ⟨η, -, ψ, hψ_strict, hη_lim⟩ := isCompact_univ.tendsto_subseq
      (x := fun k ↦ horofunctionEmb b ((γs' (φ k)).line (sn (φ k) t))) (fun _ ↦ trivial)
    have hη_I : I η = E t := tendsto_nhds_unique
      (((hI_cont.tendsto _).comp hη_lim).congr fun k ↦ hsn_eq (φ (ψ k)) t)
      ((hEn_lim (t : ℝ)).comp (hφ_strict.comp hψ_strict).tendsto_atTop)
    have hη_eq : η = α t := by
      by_contra hne
      have hle_α : ∀ p : X, η.1 p ≤ (α t).1 p := fun p ↦ by
        by_contra hnot; push Not at hnot
        by_cases ht0 : (t : ℝ) = 0
        · have ht_zero : t = 0 := Subtype.ext ht0
          have hη_val : η = busemannMap b (visualBoundaryEmb b γ) :=
            tendsto_nhds_unique (hη_lim.congr fun k ↦ by
              dsimp only [Function.comp_def]; rw [ht_zero, hsn_zero])
              ((hB_lim.comp (tendsto_add_atTop_nat N₀)).comp
                (hφ_strict.comp hψ_strict).tendsto_atTop)
          rw [hη_val, ht_zero, hα_zero] at hnot; exact lt_irrefl _ hnot
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
          have hcont_p : Continuous (fun u : unitInterval ↦ (α u).1 p) :=
            ((continuous_eval_const p).comp continuous_subtype_val).comp hα_cont
          have hopen : IsOpen {u : unitInterval | (α u).1 p < η.1 p} :=
            isOpen_lt hcont_p continuous_const
          obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
            Metric.isOpen_iff.mp hopen t hnot
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 ((t : ℝ) - δ) < t from
            max_lt ht_pos (by linarith))
          let qQ : Q := ⟨q, (le_max_left _ _).trans hq1.le, hq2.le.trans t.2.2⟩
          have hdist : dist (qToI qQ) t < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hq2)]
            linarith [le_max_right (0 : ℝ) ((t : ℝ) - δ)]
          have hαq_lt : (α (qToI qQ)).1 p < η.1 p := hδ_sub hdist
          have hαQ_eq : αQ qQ = α (qToI qQ) := by_contra fun hneq ↦ by
            have hlt := hI_strict (α (qToI qQ)) (αQ qQ) (hα_le (qToI qQ) qQ le_rfl) (Ne.symm hneq)
            rw [hα_I (qToI qQ), hαQ_I qQ] at hlt; exact lt_irrefl _ hlt
          have hη_le_q : η.1 p ≤ (αQ qQ).1 p := le_of_tendsto_of_tendsto
            ((((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp hη_lim)
            ((((continuous_eval_const p).comp continuous_subtype_val).tendsto _).comp
              ((hαQ_lim qQ).comp hψ_strict.tendsto_atTop))
            (Eventually.of_forall fun k ↦ antitoneOn_horofunctionEmb_line b (γs' (φ (ψ k))) p
              ((hlu' (φ (ψ k))).1.trans (hsn_mem (φ (ψ k)) (qToI qQ)).1)
              ((hlu' (φ (ψ k))).1.trans (hsn_mem (φ (ψ k)) t).1)
              (hsn_mono (φ (ψ k)) hq2.le))
          linarith [hαQ_eq ▸ hη_le_q]
      have hlt := hI_strict η (α t) hle_α hne
      rw [hη_I, hα_I t] at hlt; exact lt_irrefl _ hlt
    refine ⟨fun k ↦ φ (ψ k) + N₀ + N₁, fun k ↦ sn (φ (ψ k)) t,
      fun a b hab ↦ Nat.add_lt_add_right (Nat.add_lt_add_right (hφ_strict (hψ_strict hab)) N₀) N₁,
      tendsto_atTop_mono (fun k ↦ (hsn_mem (φ (ψ k)) t).1)
        ((hls_top.comp (tendsto_add_atTop_nat N₀)).comp (hφ_strict.comp hψ_strict).tendsto_atTop),
      hη_eq ▸ hη_lim⟩
  exact ⟨⟨⟨α, hα_cont⟩, hα_zero, hα_one⟩, hα_fib, hα_subseq⟩

/-- For every $\gamma \in D_b$ and $\xi \in \Pi_b^{-1}(\gamma)$, there exists a continuous path in
`horoFiber b γ` joining `busemannMap b (visualBoundaryEmb b γ)` to `ξ`. -/
theorem joinedIn_horoFiber_busemannMap {b : X} {γ : GeodesicRay b}
    {ξ : HorofunctionCompactification b} (hξ : ξ ∈ horoFiber b γ) :
    JoinedIn (horoFiber b γ) (busemannMap b (visualBoundaryEmb b γ)) ξ := by
  obtain ⟨γs, us, _, hus_top, hγs_lim, hhoro⟩ := exists_seq_ray_tendsto_of_mem_horoFiber hξ
  obtain ⟨α, hα_fib, _⟩ := exists_path_horoFiber_of_tendsto_ray hξ hγs_lim hus_top hhoro
  exact ⟨α, hα_fib⟩

/-- Every fiber `horoFiber b γ` is path-connected. -/
theorem isPathConnected_horoFiber (b : X) (γ : GeodesicRay b) :
    IsPathConnected (horoFiber b γ) :=
  ⟨busemannMap b (visualBoundaryEmb b γ), busemannMap_mem_horoFiber b γ,
    fun _ hξ ↦ joinedIn_horoFiber_busemannMap hξ⟩

/-- Every fiber `horoFiber b γ` is connected. -/
theorem isConnected_horoFiber (b : X) (γ : GeodesicRay b) : IsConnected (horoFiber b γ) :=
  (isPathConnected_horoFiber b γ).isConnected

/-- The horoboundary `Horoboundary b` is connected if and only if the visual boundary
`GeodesicRay b` is connected. -/
theorem isConnected_horoboundary_iff_isConnected_geodesicRay (b : X) :
    IsConnected (Horoboundary b) ↔ IsConnected (Set.univ : Set (GeodesicRay b)) := by
  let e := visualBoundaryHomeomorph b
  let q : Horoboundary b → GeodesicRay b :=
    fun ξ ↦ e.symm ((horofunctionToVisualHom b).remainderMap ξ)
  have hq_cont : Continuous q :=
    e.symm.continuous.comp (horofunctionToVisualHom b).remainderMap.continuous
  have hq_closed : IsClosedMap q :=
    e.symm.isClosedMap.comp (horofunctionToVisualHom b).isClosedMap_remainderMap
  have hq_surj : Function.Surjective q :=
    e.symm.surjective.comp (horofunctionToVisualHom b).surjective_remainderMap
  have hcoe_q : ∀ ξ : Horoboundary b, visualBoundaryEmb b (q ξ) = horoVisualProj b ξ.1 := fun ξ ↦
    congrArg Subtype.val (e.apply_symm_apply ((horofunctionToVisualHom b).remainderMap ξ))
  refine ⟨fun hconn ↦ ?_, fun hconn_ray ↦ ?_⟩
  · have : ConnectedSpace (Horoboundary b) := isConnected_iff_connectedSpace.mp hconn
    simpa only [Set.image_univ, hq_surj.range_eq] using
      isConnected_univ.image q hq_cont.continuousOn
  · have hfib : ∀ γ : GeodesicRay b, IsConnected (q ⁻¹' {γ}) := fun γ ↦ by
      have hpre : (Subtype.val : Horoboundary b → HorofunctionCompactification b) '' (q ⁻¹' {γ}) =
          horoFiber b γ := by
        ext ξ; refine ⟨?_, fun hξ ↦ ⟨⟨ξ, horoFiber_subset_horoboundary b γ hξ⟩,
          injective_visualBoundaryEmb b ((hcoe_q _).trans (mem_horoFiber_iff.mp hξ)), rfl⟩⟩
        rintro ⟨⟨ξ, hξ⟩, hqγ, rfl⟩
        rw [mem_horoFiber_iff, ← hcoe_q ⟨ξ, hξ⟩, mem_preimage, mem_singleton_iff] at *; rw [hqγ]
      have hne : (q ⁻¹' {γ}).Nonempty := by
        obtain ⟨ξ, hξ⟩ := (isConnected_horoFiber b γ).nonempty
        rw [← hpre] at hξ; obtain ⟨u, hu, _⟩ := hξ; exact ⟨u, hu⟩
      exact ⟨hne, Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        (hpre.symm ▸ (isConnected_horoFiber b γ).isPreconnected)⟩
    have hconn_sub : IsConnected (Set.univ : Set (Horoboundary b)) := by
      simpa only [Set.preimage_univ] using
        (hq_closed.isQuotientMap hq_cont hq_surj).isCoinducing.isConnected_preimage_of_isClosed
          hfib isClosed_univ hconn_ray
    rw [← Subtype.range_coe (s := Horoboundary b)]
    simpa only [Set.image_univ] using
      hconn_sub.image Subtype.val continuous_subtype_val.continuousOn

/-- **Connectedness of the horoboundary via the unit sphere**: `Horoboundary b` is connected if and
only if the unit sphere `Metric.sphere b 1` is connected. -/
theorem isConnected_horoboundary_iff_isConnected_sphere (b : X) :
    IsConnected (Horoboundary b) ↔ IsConnected (sphere b 1) := by
  rw [isConnected_horoboundary_iff_isConnected_geodesicRay b]
  let h := GeodesicRay.evalOneHomeomorph b
  refine ⟨fun hconn ↦ ?_, fun hconn ↦ ?_⟩
  · have hsub := hconn.image h h.continuous.continuousOn
    rw [Set.image_univ, h.surjective.range_eq] at hsub
    rw [← Subtype.range_coe (s := sphere b 1)]
    simpa only [Set.image_univ] using hsub.image Subtype.val continuous_subtype_val.continuousOn
  · have : ConnectedSpace (sphere b 1) := isConnected_iff_connectedSpace.mp hconn
    simpa only [Set.image_univ, h.symm.surjective.range_eq] using
      isConnected_univ.image h.symm h.symm.continuous.continuousOn

end Connectedness
end Metric
