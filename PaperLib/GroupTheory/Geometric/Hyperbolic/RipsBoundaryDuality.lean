module

public import PaperLib.GroupTheory.Geometric.Hyperbolic.RipsRadialRealization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bestvina--Mess Boundary Steenrod Duality for Infinite Word-Hyperbolic Groups

This module proves Bestvina--Mess boundary Steenrod duality for every infinite word-hyperbolic
group $(G, d_S)$ at Rips scale $t > 4\delta + 4$ over an arbitrary commutative ring $R$ under
standard Lean axioms: the reduced Steenrod homology $\widetilde{H}_i^{\mathrm{st}}(\partial_\infty
(G, d_S); R)$ is $R[G]$-linearly isomorphic to the locally finite oriented simplicial homology
$H_{i+1}^{\mathrm{LF}}(P_t(G, S); R)$ in every degree $i \in \mathbb{N}$.

The isomorphism is constructed explicitly via:
1. A $G$-equivariant forward $R$-linear map $\Phi : H_{i+1}^{\mathrm{LF}}(P_t(G, S); R) \to
   \widetilde{H}_i^{\mathrm{st}}(\partial_\infty(G, d_S); R)$ induced by an asymptotically
   $G$-equivariant regular radial boundary projection $\pi : G \to \partial_\infty(G, d_S)$.
2. A backward $R$-linear map $\Psi : \widetilde{H}_i^{\mathrm{st}}(\partial_\infty(G, d_S); R) \to
   H_{i+1}^{\mathrm{LF}}(P_t(G, S); R)$ defined by restricting each regular cycle to its countable
   non-constant components, lifting along an admissible height function to a proper radial
   simplicial map into $P_t(G, S)$, and proving well-definedness via height independence and the
   ray Eilenberg swindle.
3. The identity $\Phi \circ \Psi = \mathrm{id}$ via proper mapping cylinders and asymptotic
   closeness of $\pi \circ \varphi_h$ to the original boundary map.
4. The identity $\Psi \circ \Phi = \mathrm{id}$ via an admissible height bounded above by word
   length, a geodesic-segment telescoping homotopy inside a larger-scale Rips complex $P_T(G, S)$
   ($T = t + 22\delta + 1$), and scale-retraction boundary descent back to $P_t(G, S)$.

## Main results

- `PaperLib.Group.nonempty_bestvinaLinearEquiv_of_infinite`: $R[G]$-linear isomorphism between
  reduced Steenrod homology of the Gromov boundary with visual metric and shifted locally finite
  homology of the Rips complex $P_t(G, S)$ for every infinite word-hyperbolic group at scale
  $t > 4\delta + 4$.

## References

* M. Bestvina and G. Mess, *The boundary of negatively curved groups*, *J. Amer. Math. Soc.* **4**
  (1991), no. 3, 469--481, DOI: 10.2307/2939264, Proposition 1.2.
* M. Bestvina, *Local homology properties of boundaries of groups*, *Michigan Math. J.* **43**
  (1996), no. 1, 123--139, DOI: 10.1307/mmj/1029005393, Proposition 1.5.
* M. Gromov, *Hyperbolic groups*, in *Essays in Group Theory*, Math. Sci. Res. Inst. Publ. 8,
  Springer (1987), 75--263, DOI: 10.1007/978-1-4613-9586-7_3.
-/

public section

open Set Filter Topology
open scoped ENNReal
open _root_.Group _root_.AbstractSimplicialComplex _root_.Metric
open PaperLib.AbstractSimplicialComplex
  (IsProperVertexMap isProperVertexMap_of_injective
   locallyFiniteBoundary_properMap locallyFiniteBoundary_properPrism
   exists_boundary_eq_properMap_sub_of_telescoping
   prism_single_apply_ne_zero_imp)
open PaperLib.AbstractSimplicialComplex.LocallyFiniteChain
  (properMap properMap_comp properMap_eq_pushforward_of_injective properPrism)
open PaperLib.Metric
  (simplicialAdj simplicialAdj_iff simplicialAdj_symm sameSimplicialComponent
   nonConstComponentPred inducedSubcomplex mem_inducedSubcomplex_faces
   isLocallyFinite_inducedSubcomplex isRegularVertexMap_inducedSubcomplex
   isRegularVertexMap_comp_of_isProperVertexMap countable_nonConstComponent
   restrictChain restrictChain_apply locallyFiniteBoundary_restrictChain)
open PaperLib.Metric.RegularCycle
  (isRegularlyHomologous_add_sameComplex isRegularlyHomologous_of_asymptoticallyClose
   isRegularlyHomologous_of_properMap restrictNonConst isRegularlyHomologous_restrictNonConst)

namespace PaperLib.Group

universe u v

section Internal

variable {G : Type u} [Group G] {S : Set G}

private abbrev BdOf (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) :
    Type u :=
  @Metric.GromovBoundary G hS.wordMetricSpace.toPseudoMetricSpace (1 : G)
    (hG.isGromovHyperbolic hS)

private noncomputable abbrev mVisOf (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2) :
    MetricSpace (BdOf hS hG) :=
  @Metric.metricSpaceOfVisualDist G hS.wordMetricSpace.toPseudoMetricSpace
    (hG.isGromovHyperbolic hS) δ hδ (1 : G) a ha haδ

/-! ### 1. Shared Metric, Simplicial, and Restriction Helpers -/

section SharedHelpers

private theorem exists_geodesicSegment_wordDist (hS : IsFiniteSymmGenSet S) (x : G) :
    ∃ α : ℕ → G, α 0 = 1 ∧ α (cayleyWordLength S x) = x ∧
      ∀ i j : ℕ, i ≤ cayleyWordLength S x → j ≤ cayleyWordLength S x →
        cayleyWordDist S (α i) (α j) = Nat.dist i j := by
  let _ : MetricSpace G := hS.wordMetricSpace
  obtain ⟨N, α, h0, hN, hα⟩ := hS.isRoughlyGeodesicWith_zero.2 (1 : G) x
  have hdist_le : ∀ i j, i ≤ j → j ≤ N → cayleyWordDist S (α i) (α j) = j - i := by
    intro i j hij hjN
    have habs := hα hij hjN; rw [hS.wordMetricSpace_dist] at habs
    have hreal : (cayleyWordDist S (α i) (α j) : ℝ) = ((j - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hij]
      linarith [abs_nonneg ((j : ℝ) - (i : ℝ) - (cayleyWordDist S (α i) (α j) : ℝ)),
        abs_le.mp habs]
    exact_mod_cast hreal
  have hNeq : N = cayleyWordLength S x := by
    have h0N := hdist_le 0 N (Nat.zero_le N) le_rfl
    rw [h0, hN, cayleyWordDist_one_left, Nat.sub_zero] at h0N; exact h0N.symm
  subst hNeq
  refine ⟨α, h0, hN, fun i j hi hj ↦ ?_⟩
  rcases le_total i j with hij | hji
  · rw [hdist_le i j hij hj, Nat.dist_eq_sub_of_le hij]
  · rw [hS.cayleyWordDist_comm, hdist_le j i hji hi, Nat.dist_eq_sub_of_le_right hji]

private theorem ofReal_sub_le_of_le_add {r c : ℝ} {y : ℝ≥0∞} (hc : 0 ≤ c)
    (h : ENNReal.ofReal r ≤ y + ENNReal.ofReal c) : ENNReal.ofReal (r - c) ≤ y := by
  by_cases hrc : r ≤ c
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hrc)]; exact bot_le
  · push Not at hrc
    have hadd : ENNReal.ofReal (r - c) + ENNReal.ofReal c = ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hrc.le) hc, sub_add_cancel]
    rw [← hadd] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h

private theorem ofReal_sub_le_extGromovProduct_trans (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ r : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {z w t : @Metric.GromovCompactification G hS.wordMetricSpace.toPseudoMetricSpace
      (hG.isGromovHyperbolic hS) (1 : G)}
    (h1 : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      ENNReal.ofReal r ≤ Metric.extGromovProduct (1 : G) z w)
    (h2 : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      ENNReal.ofReal r ≤ Metric.extGromovProduct (1 : G) w t) :
    let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
    ENNReal.ofReal (r - 2 * δ) ≤ Metric.extGromovProduct (1 : G) z t := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  exact ofReal_sub_le_of_le_add (by linarith)
    ((le_min h1 h2).trans (Metric.min_extGromovProduct_le hδ (1 : G) z w t))

private theorem le_radius_of_visualDist_ge (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ a : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2) {x C ε : ℝ} (hε : 0 < ε) {ξ η : BdOf hS hG}
    (hgp : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      ENNReal.ofReal (x - C) ≤ Metric.boundaryGromovProduct (1 : G) ξ η)
    (hd : @dist _ (mVisOf hS hG hδ ha haδ).toDist ξ η ≥ ε) :
    x ≤ max C (C + (-(Real.log ε) + 1) / a) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  by_contra hgt; push Not at hgt
  have hpos : 0 ≤ x - C := by linarith [le_max_left C (C + (-(Real.log ε) + 1) / a)]
  have hdiv : (-(Real.log ε) + 1) / a < x - C := by
    linarith [le_max_right C (C + (-(Real.log ε) + 1) / a)]
  have hlog : -a * (x - C) < Real.log ε := by linarith [(div_lt_iff₀ ha).mp hdiv]
  have h1 : Metric.visualDist (1 : G) a ξ η ≤ Real.exp (-a * (x - C)) := by
    calc Metric.visualDist (1 : G) a ξ η ≤ Metric.visualPremetric (1 : G) a ξ η :=
          Metric.visualDist_le_visualPremetric (1 : G) a ξ η
      _ ≤ Metric.expNegMulENNReal a (ENNReal.ofReal (x - C)) := by
          rw [Metric.visualPremetric_def]; exact Metric.expNegMulENNReal_anti ha.le hgp
      _ = Real.exp (-a * (x - C)) := by
          rw [Metric.expNegMulENNReal_eq_exp_of_ne_top a ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal hpos]
  rw [Metric.dist_metricSpaceOfVisualDist] at hd
  have hexp : Real.exp (-a * (x - C)) < ε := by
    rw [← Real.exp_log hε]; exact Real.exp_lt_exp.mpr hlog
  linarith

private theorem nonConstComponentPred_iff_adj {V : Type u} {X : Type*}
    {K : AbstractSimplicialComplex V} {f : V → X} {u v : V} (h : simplicialAdj K u v) :
    nonConstComponentPred K f u ↔ nonConstComponentPred K f v := by
  have huv : sameSimplicialComponent K u v := Relation.ReflTransGen.single h
  have hvu : sameSimplicialComponent K v u :=
    Relation.ReflTransGen.single (simplicialAdj_symm h)
  exact ⟨fun ⟨a, b, hua, hab, hne⟩ ↦ ⟨a, b, Relation.ReflTransGen.trans hvu hua, hab, hne⟩,
    fun ⟨a, b, hva, hab, hne⟩ ↦ ⟨a, b, Relation.ReflTransGen.trans huv hva, hab, hne⟩⟩

private theorem simplicialAdj_mapInjective {V₁ V₂ : Type u}
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {ι : V₁ → V₂} (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨ι, hι⟩ s ∈ K₂.faces) {u v : V₁}
    (h : simplicialAdj K₁ u v) : simplicialAdj K₂ (ι u) (ι v) := by
  obtain ⟨s, hs, hu, hv⟩ := simplicialAdj_iff.mp h
  exact simplicialAdj_iff.mpr
    ⟨Finset.map ⟨ι, hι⟩ s, hMap s hs, Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩

private theorem nonConstComponentPred_mapInjective {V₁ V₂ : Type u} {X : Type*}
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {f₁ : V₁ → X} {f₂ : V₂ → X} {ι : V₁ → V₂} (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨ι, hι⟩ s ∈ K₂.faces) (hfg : ∀ v, f₂ (ι v) = f₁ v)
    {v : V₁} (hv : nonConstComponentPred K₁ f₁ v) :
    nonConstComponentPred K₂ f₂ (ι v) := by
  obtain ⟨u₁, u₂, h1, h2, hne⟩ := hv
  have h1' : sameSimplicialComponent K₂ (ι v) (ι u₁) := by
    clear h2 hne; induction h1 with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
        exact Relation.ReflTransGen.tail ih (simplicialAdj_mapInjective hι hMap hstep)
  exact ⟨ι u₁, ι u₂, h1', simplicialAdj_mapInjective hι hMap h2, by rw [hfg, hfg]; exact hne⟩

private theorem eq_of_not_nonConstComponentPred_adj {V : Type u} {X : Type*}
    {K : AbstractSimplicialComplex V} {f : V → X} {u v : V}
    (hnot : ¬ nonConstComponentPred K f u) (hadj : simplicialAdj K u v) :
    f u = f v := by
  by_contra hne; exact hnot ⟨u, v, Relation.ReflTransGen.refl, hadj, hne⟩

private theorem properMap_congr {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : f = g) (hf : IsProperVertexMap f) (hg : IsProperVertexMap g)
    (R : Type v) [Ring R] (p : ℕ) (c : K.LocallyFiniteChain R p) :
    properMap f hf R p c = properMap g hg R p c := by
  subst hfg; rfl

private theorem properMap_radialSimplicialMap_pushforward [LinearOrder G]
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {V₁ V₂ : Type u} [LinearOrder V₁] [LinearOrder V₂]
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {f₁ : V₁ → BdOf hS hG} {f₂ : V₂ → BdOf hS hG} {ι : V₁ → V₂} (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨ι, hι⟩ s ∈ K₂.faces) (hfg : f₂ ∘ ι = f₁)
    {h₂ : V₂ → ℕ} (hh₂ : IsAdmissibleHeight hS hG δ K₂ f₂ h₂)
    (R : Type v) [Ring R] (p : ℕ) (z : K₁.LocallyFiniteChain R p) :
    properMap (radialSimplicialMap hS hG hδ ht_scale hh₂)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₂) R p
        (LocallyFiniteChain.pushforward hι hMap R p z) =
      properMap
        (radialSimplicialMap hS hG hδ ht_scale (hh₂.comp_injective hι hMap hfg))
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale (hh₂.comp_injective hι hMap hfg))
        R p z := by
  let φι : PreAbstractSimplicialComplex.SimplicialMap
      K₁.toPreAbstractSimplicialComplex K₂.toPreAbstractSimplicialComplex :=
    ⟨ι, fun s hs ↦ by
      have heq : s.image ι = Finset.map ⟨ι, hι⟩ s := (Finset.map_eq_image ⟨ι, hι⟩ s).symm
      rw [heq]; exact hMap s hs⟩
  rw [← properMap_eq_pushforward_of_injective φι hι hMap R p z,
    ← properMap_comp (radialSimplicialMap hS hG hδ ht_scale hh₂) φι
      (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₂)
      (isProperVertexMap_of_injective hι) R p z]
  refine properMap_congr (DFunLike.ext _ _ fun v ↦ ?_) _ _ R p z
  rw [congrFun (PreAbstractSimplicialComplex.SimplicialMap.coe_comp _ φι) v]
  have hfgv : f₂ (ι v) = f₁ v := congrFun hfg v
  change boundaryGeodesicRay hS hG (f₂ (ι v)) (h₂ (ι v)) =
    boundaryGeodesicRay hS hG (f₁ v) (h₂ (ι v))
  rw [hfgv]

private theorem mapInjective_inj {V₁ V₂ : Type u}
    {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    {ι : V₁ → V₂} (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K₁.faces, Finset.map ⟨ι, hι⟩ s ∈ K₂.faces) {p : ℕ} :
    Function.Injective (OrientedSimplex.mapInjective (K₁ := K₁) (K₂ := K₂) (p := p) hι hMap) := by
  intro σ₁ σ₂ h
  obtain ⟨o₁, ho₁⟩ := σ₁.exists_ofOrdering; obtain ⟨o₂, ho₂⟩ := σ₂.exists_ofOrdering
  rw [← ho₁, ← ho₂, ofOrdering_eq_ofMap, ofOrdering_eq_ofMap] at h ⊢
  rw [mapInjective_ofMap, mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff] at h
  obtain ⟨π, hπ, hcomp⟩ := h
  rw [OrientedSimplex.ofMap_eq_ofMap_iff]
  exact ⟨π, hπ, funext fun i ↦ hι (congrFun hcomp i)⟩

private theorem induced_val_maps_faces {V : Type u} (K : AbstractSimplicialComplex V)
    (P : V → Prop) : ∀ s ∈ (inducedSubcomplex K P).faces,
      Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s ∈ K.faces :=
  fun s hs ↦ (mem_inducedSubcomplex_faces K P s).mp hs

private def inducedLift {V W : Type u} (ι : V → W) {PV : V → Prop} {PB : W → Prop}
    (himp : ∀ v, PV v → PB (ι v)) (v : {v : V // PV v}) : {w : W // PB w} := ⟨ι v.1, himp v.1 v.2⟩

private theorem inducedLift_inj {V W : Type u} {ι : V → W} (hι : Function.Injective ι)
    {PV : V → Prop} {PB : W → Prop} (himp : ∀ v, PV v → PB (ι v)) :
    Function.Injective (inducedLift ι himp) := fun _ _ h ↦ Subtype.ext (hι (congrArg Subtype.val h))

private theorem induced_lift_maps_faces {V W : Type u}
    {K : AbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}
    {ι : V → W} (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K.faces, Finset.map ⟨ι, hι⟩ s ∈ B.faces)
    {PV : V → Prop} {PB : W → Prop} (himp : ∀ v, PV v → PB (ι v)) :
    ∀ s ∈ (inducedSubcomplex K PV).faces,
      Finset.map ⟨inducedLift ι himp, inducedLift_inj hι himp⟩ s ∈
        (inducedSubcomplex B PB).faces := by
  intro s hs; rw [mem_inducedSubcomplex_faces, Finset.map_map]
  have hcomp :
      (⟨inducedLift ι himp, inducedLift_inj hι himp⟩ :
          {v : V // PV v} ↪ {w : W // PB w}).trans ⟨Subtype.val, Subtype.val_injective⟩ =
      (⟨Subtype.val, Subtype.val_injective⟩ : {v : V // PV v} ↪ V).trans ⟨ι, hι⟩ := rfl
  rw [hcomp, ← Finset.map_map]; exact hMap _ ((mem_inducedSubcomplex_faces K PV s).mp hs)

private theorem mapInjective_induced_comm {V W : Type u}
    {K : AbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}
    {ι : V → W} (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K.faces, Finset.map ⟨ι, hι⟩ s ∈ B.faces)
    {PV : V → Prop} {PB : W → Prop} (himp : ∀ v, PV v → PB (ι v)) {p : ℕ}
    (σP : (inducedSubcomplex K PV).OrientedSimplex p) :
    OrientedSimplex.mapInjective (K₁ := inducedSubcomplex B PB) (K₂ := B)
        Subtype.val_injective (induced_val_maps_faces B PB)
        (OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K PV)
          (K₂ := inducedSubcomplex B PB)
          (inducedLift_inj hι himp) (induced_lift_maps_faces hι hMap himp) σP) =
      OrientedSimplex.mapInjective (K₁ := K) (K₂ := B) hι hMap
        (OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K PV) (K₂ := K)
          Subtype.val_injective (induced_val_maps_faces K PV) σP) := by
  obtain ⟨o, ho⟩ := σP.exists_ofOrdering
  rw [← ho, ofOrdering_eq_ofMap, mapInjective_ofMap, mapInjective_ofMap, mapInjective_ofMap,
    mapInjective_ofMap, OrientedSimplex.ofMap_eq_ofMap_iff]
  exact ⟨1, Subgroup.one_mem _, rfl⟩

private theorem exists_lift_inducedSimplex {V : Type u} {K : AbstractSimplicialComplex V}
    {P : V → Prop} {p : ℕ} (σ : K.OrientedSimplex p) (hP : ∀ v ∈ σ.face.1.1, P v) :
    ∃ σP : (inducedSubcomplex K P).OrientedSimplex p,
      OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K P) (K₂ := K)
        Subtype.val_injective (induced_val_maps_faces K P) σP = σ := by
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  let gP : Fin (p + 1) ↪ {v : V // P v} :=
    ⟨fun i ↦ ⟨(o i).1, hP (o i).1 (o i).2⟩,
     fun _ _ h ↦ o.injective (Subtype.ext (congrArg (Subtype.val : {v : V // P v} → V) h))⟩
  have hgP : Finset.univ.map gP ∈ inducedSubcomplex K P := by
    change Finset.univ.map gP ∈ (inducedSubcomplex K P).faces
    rw [mem_inducedSubcomplex_faces, Finset.map_map]
    have : gP.trans ⟨Subtype.val, Subtype.val_injective⟩ = embOfOrdering o := rfl
    rw [this, univ_map_embOfOrdering]; exact σ.face.1.2
  exact ⟨OrientedSimplex.ofMap (inducedSubcomplex K P) gP hgP, by
    rw [← ho, ofOrdering_eq_ofMap, mapInjective_ofMap]; rfl⟩

private theorem restrictChain_pushforward_split {V W : Type u}
    {K : AbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}
    {ι : V → W} (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K.faces, Finset.map ⟨ι, hι⟩ s ∈ B.faces)
    {PB : W → Prop} {PV : V → Prop}
    (hPV_adj : ∀ u v, simplicialAdj K u v → (PV u ↔ PV v))
    (hPV_imp : ∀ v, PV v → PB (ι v))
    (R : Type v) [Ring R] (p : ℕ) (z : K.LocallyFiniteChain R p) :
    restrictChain (P := PB) R p (LocallyFiniteChain.pushforward hι hMap R p z) =
      LocallyFiniteChain.pushforward (inducedLift_inj hι hPV_imp)
        (induced_lift_maps_faces hι hMap hPV_imp) R p (restrictChain (P := PV) R p z) +
      LocallyFiniteChain.pushforward
        (inducedLift_inj hι (fun v (hv : PB (ι v) ∧ ¬ PV v) ↦ hv.1))
        (induced_lift_maps_faces hι hMap (fun v (hv : PB (ι v) ∧ ¬ PV v) ↦ hv.1)) R p
        (restrictChain (P := fun v ↦ PB (ι v) ∧ ¬ PV v) R p z) := by
  let B₀ := inducedSubcomplex B PB; let KP := inducedSubcomplex K PV
  let KQ := inducedSubcomplex K (fun v ↦ PB (ι v) ∧ ¬ PV v)
  let hq : ∀ v, (PB (ι v) ∧ ¬ PV v) → PB (ι v) := fun _ hv ↦ hv.1
  have hιP := inducedLift_inj hι hPV_imp; have hιQ := inducedLift_inj hι hq
  have hMapP := induced_lift_maps_faces hι hMap hPV_imp
  have hMapQ := induced_lift_maps_faces hι hMap hq
  have hMapValB := induced_val_maps_faces B PB
  ext τ; rw [LocallyFiniteChain.add_apply, restrictChain_apply]
  by_cases hexB : ∃ σ : K.OrientedSimplex p,
      OrientedSimplex.mapInjective (K₁ := K) (K₂ := B) hι hMap σ =
        OrientedSimplex.mapInjective (K₁ := B₀) (K₂ := B) Subtype.val_injective hMapValB τ
  · obtain ⟨σ, hσ⟩ := hexB
    have hPB_all : ∀ v ∈ σ.face.1.1, PB (ι v) := fun v hv ↦ by
      have hm : ι v ∈ (OrientedSimplex.mapInjective (K₁ := B₀) (K₂ := B)
          Subtype.val_injective hMapValB τ).face.1.1 := by
        rw [← hσ, mapInjective_face_val]; exact Finset.mem_map.mpr ⟨v, hv, rfl⟩
      rw [mapInjective_face_val] at hm
      obtain ⟨w, -, hw⟩ := Finset.mem_map.mp hm; have hwe : w.1 = ι v := hw; exact hwe ▸ w.2
    obtain ⟨v₀, hv₀⟩ := (K.isRelLowerSet_faces σ.face.1.2).1
    have hnot_of : ∀ {Q : V → Prop} (hQi : ∀ v, Q v → PB (ι v)), ¬ Q v₀ →
        ¬ ∃ σ' : (inducedSubcomplex K Q).OrientedSimplex p,
          OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K Q) (K₂ := B₀)
            (inducedLift_inj hι hQi) (induced_lift_maps_faces hι hMap hQi) σ' = τ := by
      rintro Q hQi hnv₀ ⟨σ', hσ'⟩
      have heq_f := mapInjective_inj hι hMap
        ((mapInjective_induced_comm hι hMap hQi σ').symm.trans (by rw [hσ', hσ]))
      have hm : v₀ ∈ (OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K Q) (K₂ := K)
          Subtype.val_injective (induced_val_maps_faces K Q) σ').face.1.1 := by
        rw [heq_f]; exact hv₀
      rw [mapInjective_face_val] at hm
      obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hm; have huv : u.1 = v₀ := hu; exact hnv₀ (huv ▸ u.2)
    by_cases hPv₀ : PV v₀
    · obtain ⟨σP, hσP_val⟩ := exists_lift_inducedSimplex σ fun v hv ↦
        (hPV_adj v₀ v (simplicialAdj_iff.mpr ⟨σ.face.1.1, σ.face.1.2, hv₀, hv⟩)).mp hPv₀
      have hτP : OrientedSimplex.mapInjective (K₁ := KP) (K₂ := B₀) hιP hMapP σP = τ :=
        mapInjective_inj Subtype.val_injective hMapValB
          ((mapInjective_induced_comm hι hMap hPV_imp σP).trans (by rw [hσP_val, hσ]))
      rw [← hσ, LocallyFiniteChain.pushforward_apply_mapInjective, ← hτP,
        LocallyFiniteChain.pushforward_apply_mapInjective, restrictChain_apply, hσP_val,
        hτP, LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _
          (hnot_of hq fun h ↦ h.2 hPv₀), add_zero]
    · obtain ⟨σQ, hσQ_val⟩ := exists_lift_inducedSimplex (P := fun v ↦ PB (ι v) ∧ ¬ PV v) σ
        fun v hv ↦ ⟨hPB_all v hv, fun hPv ↦ hPv₀
          ((hPV_adj v₀ v (simplicialAdj_iff.mpr ⟨σ.face.1.1, σ.face.1.2, hv₀, hv⟩)).mpr hPv)⟩
      have hτQ : OrientedSimplex.mapInjective (K₁ := KQ) (K₂ := B₀) hιQ hMapQ σQ = τ :=
        mapInjective_inj Subtype.val_injective hMapValB
          ((mapInjective_induced_comm hι hMap hq σQ).trans (by rw [hσQ_val, hσ]))
      rw [← hσ, LocallyFiniteChain.pushforward_apply_mapInjective,
        LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ (hnot_of hPV_imp hPv₀),
        zero_add, ← hτQ, LocallyFiniteChain.pushforward_apply_mapInjective,
        restrictChain_apply, hσQ_val]
  · have hnot : ∀ {Q : V → Prop} (hQi : ∀ v, Q v → PB (ι v)),
        ¬ ∃ σ' : (inducedSubcomplex K Q).OrientedSimplex p,
          OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K Q) (K₂ := B₀)
            (inducedLift_inj hι hQi) (induced_lift_maps_faces hι hMap hQi) σ' = τ := by
      rintro Q hQi ⟨σ', rfl⟩
      exact hexB ⟨OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K Q) (K₂ := K)
        Subtype.val_injective (induced_val_maps_faces K Q) σ',
        (mapInjective_induced_comm hι hMap hQi σ').symm⟩
    rw [LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ hexB,
      LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ (hnot hPV_imp),
      LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ (hnot hq), add_zero]

private theorem chain_eq_pushforward_restrict_add {V : Type u}
    {K : AbstractSimplicialComplex V} {P : V → Prop}
    (hPadj : ∀ u v, simplicialAdj K u v → (P u ↔ P v))
    (R : Type v) [Ring R] (p : ℕ) (z : K.LocallyFiniteChain R p) :
    z = LocallyFiniteChain.pushforward Subtype.val_injective (induced_val_maps_faces K P) R p
          (restrictChain (P := P) R p z) +
        LocallyFiniteChain.pushforward Subtype.val_injective
          (induced_val_maps_faces K (fun v ↦ ¬ P v)) R p
          (restrictChain (P := fun v ↦ ¬ P v) R p z) := by
  ext τ; rw [LocallyFiniteChain.add_apply]
  obtain ⟨v₀, hv₀⟩ := (K.isRelLowerSet_faces τ.face.1.2).1
  have hnot_of : ∀ {Q : V → Prop}, ¬ Q v₀ →
      ¬ ∃ σ' : (inducedSubcomplex K Q).OrientedSimplex p,
        OrientedSimplex.mapInjective (K₁ := inducedSubcomplex K Q) (K₂ := K)
          Subtype.val_injective (induced_val_maps_faces K Q) σ' = τ := by
    rintro Q hnv₀ ⟨σ', rfl⟩; rw [mapInjective_face_val] at hv₀
    obtain ⟨u, -, hu⟩ := Finset.mem_map.mp hv₀; have huv : u.1 = v₀ := hu; exact hnv₀ (huv ▸ u.2)
  by_cases hPv₀ : P v₀
  · obtain ⟨σP, hσP⟩ := exists_lift_inducedSimplex τ fun v hv ↦
      (hPadj v₀ v (simplicialAdj_iff.mpr ⟨τ.face.1.1, τ.face.1.2, hv₀, hv⟩)).mp hPv₀
    rw [← hσP, LocallyFiniteChain.pushforward_apply_mapInjective, restrictChain_apply, hσP,
      LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ (hnot_of (not_not.mpr hPv₀)),
      add_zero]
  · obtain ⟨σQ, hσQ⟩ := exists_lift_inducedSimplex (P := fun v ↦ ¬ P v) τ fun v hv hPv ↦ hPv₀
      ((hPadj v₀ v (simplicialAdj_iff.mpr ⟨τ.face.1.1, τ.face.1.2, hv₀, hv⟩)).mpr hPv)
    rw [LocallyFiniteChain.pushforward_apply_of_not_exists _ _ _ _ (hnot_of hPv₀), zero_add,
      ← hσQ, LocallyFiniteChain.pushforward_apply_mapInjective, restrictChain_apply]

private theorem map_single_apply_eq_zero_of_not_mem {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ} {R : Type v} [Ring R]
    {p : ℕ} (φ : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {s : K.RealizationCell p} {d : L.RealizationCell p}
    {v : ι} (hv : v ∈ s.1.1) (hnot : φ v ∉ d.1.1) :
    TauCeti.OrderedSimplicialChain.map R φ p (Finsupp.single s 1) d = 0 := by
  by_contra hne; rw [TauCeti.OrderedSimplicialChain.map_single, one_smul] at hne
  have hinj : Function.Injective (⇑φ ∘ ⇑s.vertexEmbedding) := by
    by_contra h
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_not_injective h] at hne; exact hne rfl
  have hmem : Finset.univ.image (⇑φ ∘ ⇑s.vertexEmbedding) ∈ L := by
    by_contra h
    rw [TauCeti.OrderedSimplicialChain.tupleChain_eq_zero_of_image_notMem h] at hne; exact hne rfl
  obtain ⟨c, σ, hσ⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hinj hmem
  rw [hσ, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Finsupp.smul_apply,
    Finsupp.single_apply] at hne
  have hcd : c = d := by
    by_contra h; rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, smul_zero] at hne; exact hne rfl
  subst hcd
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (by rwa [RealizationCell.image_vertexEmbedding] :
    v ∈ Finset.univ.image s.vertexEmbedding)
  have hmem_img : φ (s.vertexEmbedding k) ∈ Finset.univ.image (⇑φ ∘ ⇑s.vertexEmbedding) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  rw [hσ, Finset.image_comp, Finset.image_univ_of_surjective σ.surjective,
    RealizationCell.image_vertexEmbedding] at hmem_img
  exact hnot hmem_img

private theorem finite_cells_subset_finite {V : Type u} {K : AbstractSimplicialComplex V} {p : ℕ}
    {A : Set V} (hA : A.Finite) : {s : K.RealizationCell p | (s.1.1 : Set V) ⊆ A}.Finite := by
  classical
  have hinj : Function.Injective (fun s : K.RealizationCell p ↦ s.1.1) :=
    fun _ _ h ↦ RealizationCell.ext h
  refine (hA.toFinset.powerset.finite_toSet.preimage hinj.injOn).subset fun s hs ↦ ?_
  rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_powerset]
  exact fun v hv ↦ hA.mem_toFinset.mpr (hs hv)

end SharedHelpers

/-! ### 2. Forward Map `Φ` and `G`-Equivariance -/

section DualityCore

variable (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G)
  {δ t : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
  (ht_scale : 4 * δ + 4 < t) {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2)

section ForwardMap

private noncomputable abbrev actBdOf : MulAction G (BdOf hS hG) :=
  @MulAction.instMulActionGromovBoundary G G _ hS.wordMetricSpace.toPseudoMetricSpace _
    hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) (1 : G)

private noncomputable abbrev forwardCycle {π : G → BdOf hS hG}
    (hπ_reg : @AbstractSimplicialComplex.IsRegularVertexMap G _
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
      (ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)) π)
    (R : Type v) [Ring R] (i : ℕ)
    (c : locallyFiniteCycles (isLocallyFinite_ripsComplex hS t
      (pos_of_hyperbolic_scale hS hδ ht_scale)) R (i + 1)) :
    @Metric.RegularCycle.{u, v, u} (BdOf hS hG)
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace R _ (i + 1) :=
  let _ := (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
  { V := G, K := ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)
    locallyFinite := isLocallyFinite_ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)
    f := π, regular := hπ_reg, chain := c.1, isCycle := c.2 }

private noncomputable def forwardLinearMap {π : G → BdOf hS hG}
    (hπ_reg : @AbstractSimplicialComplex.IsRegularVertexMap G _
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
      (ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)) π)
    (R : Type v) [Ring R] (i : ℕ) :
    LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t
      (pos_of_hyperbolic_scale hS hδ ht_scale)) R (i + 1) →ₗ[R]
      @Metric.ReducedSteenrodHomology.{u, v, u} (BdOf hS hG)
        (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace R _ i := by
  let _ := (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
  let ht := pos_of_hyperbolic_scale hS hδ ht_scale; let hK := isLocallyFinite_ripsComplex hS t ht
  refine Submodule.liftQ (locallyFiniteBoundaries hK R (i + 1))
    { toFun := fun c ↦ (forwardCycle hS hG hδ ht_scale ha haδ hπ_reg R i c).homologyClass
      map_add' := fun c₁ c₂ ↦ (Metric.RegularCycle.homologyClass_eq_of_isRegularlyHomologous
        (isRegularlyHomologous_add_sameComplex hK hπ_reg c₁.1 c₂.1 c₁.2
          c₂.2)).trans (Metric.RegularCycle.homologyClass_addCycle _ _)
      map_smul' := fun r c ↦ Metric.RegularCycle.homologyClass_smulCycle r
        (forwardCycle hS hG hδ ht_scale ha haδ hπ_reg R i c) } ?_
  rintro ⟨c, hc⟩ ⟨w, hw⟩
  change (forwardCycle hS hG hδ ht_scale ha haδ hπ_reg R i ⟨c, hc⟩).homologyClass = 0
  rw [← Metric.RegularCycle.homologyClass_zeroCycle (BdOf hS hG) R (i + 1)]
  refine Metric.RegularCycle.homologyClass_eq_of_isRegularlyHomologous
    ⟨G, ripsComplex hS t ht, hK, π, hπ_reg, id, Function.injective_id, fun s hs ↦ by simpa using hs,
      PEmpty.elim, fun x ↦ x.elim, fun _ hs ↦ False.elim hs, w, fun _ ↦ rfl, fun x ↦ x.elim, ?_⟩
  change locallyFiniteBoundary hK R (i + 1) w =
    LocallyFiniteChain.pushforward Function.injective_id
      (fun s (hs : s ∈ (ripsComplex hS t ht).faces) ↦ by simpa using hs) R (i + 1) c -
    LocallyFiniteChain.pushforward (K₂ := ripsComplex hS t ht)
      (fun x : PEmpty ↦ x.elim) (fun _ hs ↦ False.elim hs) R (i + 1) 0
  rw [LocallyFiniteChain.pushforward_id, map_zero, sub_zero]; exact hw

private theorem forwardLinearMap_mk {π : G → BdOf hS hG}
    (hπ_reg : @AbstractSimplicialComplex.IsRegularVertexMap G _
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
      (ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)) π)
    (R : Type v) [Ring R] (i : ℕ)
    (c : locallyFiniteCycles (isLocallyFinite_ripsComplex hS t
      (pos_of_hyperbolic_scale hS hδ ht_scale)) R (i + 1)) :
    let _ := (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
    forwardLinearMap hS hG hδ ht_scale ha haδ hπ_reg R i (Submodule.Quotient.mk c) =
      (forwardCycle hS hG hδ ht_scale ha haδ hπ_reg R i c).homologyClass := rfl

private theorem forwardLinearMap_equivariant
    (hus : let _ := actBdOf hS hG; let mVis := mVisOf hS hG hδ ha haδ
      ∀ g : G, @UniformContinuous _ _ mVis.toUniformSpace mVis.toUniformSpace (g • ·))
    {π : G → BdOf hS hG}
    (hπ_reg : @AbstractSimplicialComplex.IsRegularVertexMap G _
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
      (ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)) π)
    (hπ_eqv : let _ := actBdOf hS hG
      ∀ (h : G) (ε : ℝ), 0 < ε →
        {g : G | @dist _ (mVisOf hS hG hδ ha haδ).toDist (h • π g) (π (h * g)) ≥ ε}.Finite)
    (R : Type v) [Ring R] (i : ℕ) (g : G)
    (x : LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t
      (pos_of_hyperbolic_scale hS hδ ht_scale)) R (i + 1)) :
    let _ := actBdOf hS hG
    let ht := pos_of_hyperbolic_scale hS hδ ht_scale; let hK := isLocallyFinite_ripsComplex hS t ht
    forwardLinearMap hS hG hδ ht_scale ha haδ hπ_reg R i
        (LocallyFiniteHomology.mapInjective (MulAction.injective g) (ripsComplex_smul_mem hS t ht g)
          hK hK R (i + 1) x) =
      @Metric.RegularCycleHomology.mapUniformContinuous.{u, v, u, u} _ _
        (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
        (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace _ (hus g) R _ (i + 1)
        (forwardLinearMap hS hG hδ ht_scale ha haδ hπ_reg R i x) := by
  let _ := actBdOf hS hG; let _ := (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
  let ht := pos_of_hyperbolic_scale hS hδ ht_scale
  let K := ripsComplex hS t ht; let hK := isLocallyFinite_ripsComplex hS t ht
  dsimp only; refine Submodule.Quotient.induction_on _ x fun c ↦ ?_
  have hpush_cyc : LocallyFiniteChain.pushforward (MulAction.injective g)
      (ripsComplex_smul_mem hS t ht g) R (i + 1) c.1 ∈ locallyFiniteCycles hK R (i + 1) := by
    change locallyFiniteBoundary hK R i _ = 0
    rw [locallyFiniteBoundary_pushforward (MulAction.injective g) (ripsComplex_smul_mem hS t ht g)
      hK hK R i c.1]
    have hc0 : locallyFiniteBoundary hK R i c.1 = 0 := c.2; rw [hc0, map_zero]
  rw [LocallyFiniteHomology.mapInjective_mk (MulAction.injective g)
      (ripsComplex_smul_mem hS t ht g) hK hK R (i + 1) c hpush_cyc,
    forwardLinearMap_mk, forwardLinearMap_mk,
    Metric.RegularCycleHomology.mapUniformContinuous_homologyClass]
  have hπg_reg : K.IsRegularVertexMap (fun x : G ↦ π (g * x)) := fun ε hε ↦ by
    have hinj : Function.Injective (Finset.map ⟨(g • · : G → G), MulAction.injective g⟩) :=
      Finset.map_injective _
    refine ((hπ_reg ε hε).preimage hinj.injOn).subset ?_
    rintro s ⟨hs, hbad⟩
    refine ⟨ripsComplex_smul_mem hS t ht g s hs, fun hgood ↦ hbad fun u hu v hv ↦ ?_⟩
    exact hgood (g * u) (Finset.mem_map.mpr ⟨u, hu, rfl⟩) (g * v) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)
  let CMid : Metric.RegularCycle.{u, v, u} (BdOf hS hG) R (i + 1) :=
    { V := G, K := K, locallyFinite := hK, f := fun x ↦ π (g * x), regular := hπg_reg,
      chain := c.1, isCycle := c.2 }
  have hhom₁ : (forwardCycle hS hG hδ ht_scale ha haδ hπ_reg R i
      ⟨LocallyFiniteChain.pushforward (MulAction.injective g)
        (ripsComplex_smul_mem hS t ht g) R (i + 1) c.1, hpush_cyc⟩).IsRegularlyHomologous CMid := by
    refine ⟨G, K, hK, π, hπ_reg, id, Function.injective_id, fun s hs ↦ by simpa using hs,
      (g • ·), MulAction.injective g, ripsComplex_smul_mem hS t ht g, 0,
      fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
    rw [map_zero, LocallyFiniteChain.pushforward_id]; exact (sub_self _).symm
  have hhom₂ : ((forwardCycle hS hG hδ ht_scale ha haδ hπ_reg R i c).mapUniform
      (hus g)).IsRegularlyHomologous CMid :=
    isRegularlyHomologous_of_asymptoticallyClose hK
      (hπ_reg.comp_uniformContinuous (hus g)) hπg_reg (hπ_eqv g) c.1 c.2
  exact (Metric.RegularCycle.homologyClass_eq_of_isRegularlyHomologous hhom₁).trans
    (Metric.RegularCycle.homologyClass_eq_of_isRegularlyHomologous hhom₂).symm

end ForwardMap

/-! ### 3. Backward Map `Ψ` via Non-Constant Restriction and Radial Realization -/

section BackwardMap

private noncomputable def radialHomologyClass [LinearOrder G] {V : Type u} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite) {f : V → BdOf hS hG}
    {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h)
    (R : Type v) [Ring R] (i : ℕ)
    (z : K.LocallyFiniteChain R (i + 1)) (hz : locallyFiniteBoundary hK R i z = 0) :
    LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t
      (pos_of_hyperbolic_scale hS hδ ht_scale)) R (i + 1) :=
  let ht := pos_of_hyperbolic_scale hS hδ ht_scale
  let φ := radialSimplicialMap hS hG hδ ht_scale hh
  let hφ := isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh
  Submodule.Quotient.mk ⟨properMap φ hφ R (i + 1) z, by
    change locallyFiniteBoundary (isLocallyFinite_ripsComplex hS t ht) R i _ = 0
    rw [locallyFiniteBoundary_properMap hK (isLocallyFinite_ripsComplex hS t ht) φ hφ R i z,
      hz, map_zero]⟩

private theorem radialHomologyClass_congr_chain [LinearOrder G] {V : Type u} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite) {f : V → BdOf hS hG}
    {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h) (R : Type v) [Ring R] (i : ℕ)
    {z₁ z₂ : K.LocallyFiniteChain R (i + 1)} (heq : z₁ = z₂)
    (hz₁ : locallyFiniteBoundary hK R i z₁ = 0) (hz₂ : locallyFiniteBoundary hK R i z₂ = 0) :
    radialHomologyClass hS hG hδ ht_scale hK hh R i z₁ hz₁ =
      radialHomologyClass hS hG hδ ht_scale hK hh R i z₂ hz₂ := by subst heq; rfl

private theorem radialHomologyClass_eq_of_height [LinearOrder G] {V : Type u} [LinearOrder V]
    {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite) {f : V → BdOf hS hG}
    {h₁ h₂ : V → ℕ} (hh₁ : IsAdmissibleHeight hS hG δ K f h₁)
    (hh₂ : IsAdmissibleHeight hS hG δ K f h₂) (R : Type v) [Ring R] (i : ℕ)
    (z : K.LocallyFiniteChain R (i + 1)) (hz : locallyFiniteBoundary hK R i z = 0) :
    radialHomologyClass hS hG hδ ht_scale hK hh₁ R i z hz =
      radialHomologyClass hS hG hδ ht_scale hK hh₂ R i z hz := by
  symm; change (Submodule.Quotient.mk _ : _ ⧸ _) = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  exact exists_boundary_eq_radialMap_sub hS hG hδ ht_scale hK hh₁ hh₂ z hz

private theorem radialHomologyClass_eq_zero_of_locallyConst [LinearOrder G]
    {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → BdOf hS hG} (hconst : ∀ u v : V, simplicialAdj K u v → f u = f v)
    {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h) (R : Type v) [Ring R] (i : ℕ)
    (z : K.LocallyFiniteChain R (i + 1)) (hz : locallyFiniteBoundary hK R i z = 0) :
    radialHomologyClass hS hG hδ ht_scale hK hh R i z hz = 0 := by
  change (Submodule.Quotient.mk _ : _ ⧸ _) = (0 : _ ⧸ _); rw [Submodule.Quotient.mk_eq_zero]
  exact exists_boundary_eq_radialMap_of_locallyConst hS hG hδ ht_scale hK hconst hh z hz

private theorem radialHomologyClass_eq_zero_of_chain_zero [LinearOrder G]
    {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → BdOf hS hG} {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h)
    (R : Type v) [Ring R] (i : ℕ) (z : K.LocallyFiniteChain R (i + 1))
    (hz : locallyFiniteBoundary hK R i z = 0) (hz0 : z = 0) :
    radialHomologyClass hS hG hδ ht_scale hK hh R i z hz = 0 := by
  change (Submodule.Quotient.mk _ : _ ⧸ _) = (0 : _ ⧸ _); rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨0, ?_⟩
  change locallyFiniteBoundary _ R (i + 1) 0 = properMap _ _ R (i + 1) z
  rw [hz0, map_zero, map_zero]

private theorem radialHomologyClass_smul [LinearOrder G]
    {V : Type u} [LinearOrder V] {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite)
    {f : V → BdOf hS hG} {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h)
    (R : Type v) [Ring R] (i : ℕ) (r : R)
    (z : K.LocallyFiniteChain R (i + 1)) (hz : locallyFiniteBoundary hK R i z = 0)
    (hrz : locallyFiniteBoundary hK R i (r • z) = 0) :
    radialHomologyClass hS hG hδ ht_scale hK hh R i (r • z) hrz =
      r • radialHomologyClass hS hG hδ ht_scale hK hh R i z hz := by
  let hRips := isLocallyFinite_ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)
  let φ := radialSimplicialMap hS hG hδ ht_scale hh
  let hφ := isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh
  let mkC : ∀ w, locallyFiniteBoundary hK R i w = 0 → locallyFiniteCycles hRips R (i + 1) :=
    fun w hw ↦ ⟨properMap φ hφ R (i + 1) w, by
      change locallyFiniteBoundary hRips R i _ = 0
      rw [locallyFiniteBoundary_properMap hK hRips φ hφ R i w, hw, map_zero]⟩
  exact (congrArg (Submodule.Quotient.mk (p := locallyFiniteBoundaries hRips R (i + 1)))
    (Subtype.ext (map_smul _ r z) : mkC (r • z) hrz = r • mkC z hz)).trans
    (Submodule.Quotient.mk_smul (locallyFiniteBoundaries hRips R (i + 1)) r (mkC z hz))

private theorem radialHomologyClass_add_eq [LinearOrder G]
    {V V₁ V₂ : Type u} [LinearOrder V] [LinearOrder V₁] [LinearOrder V₂]
    {K : AbstractSimplicialComplex V} {K₁ : AbstractSimplicialComplex V₁}
    {K₂ : AbstractSimplicialComplex V₂}
    (hK : K.IsLocallyFinite) (hK₁ : K₁.IsLocallyFinite) (hK₂ : K₂.IsLocallyFinite)
    {f : V → BdOf hS hG} {f₁ : V₁ → BdOf hS hG} {f₂ : V₂ → BdOf hS hG}
    {h : V → ℕ} {h₁ : V₁ → ℕ} {h₂ : V₂ → ℕ}
    (hh : IsAdmissibleHeight hS hG δ K f h) (hh₁ : IsAdmissibleHeight hS hG δ K₁ f₁ h₁)
    (hh₂ : IsAdmissibleHeight hS hG δ K₂ f₂ h₂) (R : Type v) [Ring R] (i : ℕ)
    {z : K.LocallyFiniteChain R (i + 1)} {z₁ : K₁.LocallyFiniteChain R (i + 1)}
    {z₂ : K₂.LocallyFiniteChain R (i + 1)}
    (hz : locallyFiniteBoundary hK R i z = 0) (hz₁ : locallyFiniteBoundary hK₁ R i z₁ = 0)
    (hz₂ : locallyFiniteBoundary hK₂ R i z₂ = 0)
    (heq : properMap (radialSimplicialMap hS hG hδ ht_scale hh)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh) R (i + 1) z =
      properMap (radialSimplicialMap hS hG hδ ht_scale hh₁)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₁) R (i + 1) z₁ +
      properMap (radialSimplicialMap hS hG hδ ht_scale hh₂)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh₂) R (i + 1) z₂) :
    radialHomologyClass hS hG hδ ht_scale hK hh R i z hz =
      radialHomologyClass hS hG hδ ht_scale hK₁ hh₁ R i z₁ hz₁ +
      radialHomologyClass hS hG hδ ht_scale hK₂ hh₂ R i z₂ hz₂ := by
  let hRips := isLocallyFinite_ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)
  let mkC {W : Type u} [LinearOrder W] {L : AbstractSimplicialComplex W} (hL : L.IsLocallyFinite)
      {g : W → BdOf hS hG} {hl : W → ℕ} (hhl : IsAdmissibleHeight hS hG δ L g hl)
      (w : L.LocallyFiniteChain R (i + 1)) (hw : locallyFiniteBoundary hL R i w = 0) :
      locallyFiniteCycles hRips R (i + 1) :=
    ⟨properMap (radialSimplicialMap hS hG hδ ht_scale hhl)
      (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hhl) R (i + 1) w, by
      change locallyFiniteBoundary hRips R i _ = 0
      rw [locallyFiniteBoundary_properMap hL hRips _ _ R i w, hw, map_zero]⟩
  exact (congrArg (Submodule.Quotient.mk (p := locallyFiniteBoundaries hRips R (i + 1)))
    (Subtype.ext heq : mkC hK hh z hz = mkC hK₁ hh₁ z₁ hz₁ + mkC hK₂ hh₂ z₂ hz₂)).trans
    (Submodule.Quotient.mk_add (p := locallyFiniteBoundaries hRips R (i + 1))
      (x := mkC hK₁ hh₁ z₁ hz₁) (y := mkC hK₂ hh₂ z₂ hz₂))

private noncomputable def radialClassOfCycle [LinearOrder G] (R : Type v) [Ring R] (i : ℕ)
    (C : @Metric.RegularCycle.{u, v, u} (BdOf hS hG)
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace R _ (i + 1)) :
    LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t
      (pos_of_hyperbolic_scale hS hδ ht_scale)) R (i + 1) :=
  let _ : MetricSpace (BdOf hS hG) := mVisOf hS hG hδ ha haδ
  let C₀ := restrictNonConst C
  let _ : Countable C₀.V := countable_nonConstComponent C.locallyFinite C.regular
  let hh := (exists_isAdmissibleHeight hS hG hδ ha haδ C₀.locallyFinite C₀.regular).choose_spec
  let _ : LinearOrder C₀.V := PreAbstractSimplicialComplex.wellOrderLinearOrder C₀.V
  radialHomologyClass hS hG hδ ht_scale C₀.locallyFinite hh R i C₀.chain C₀.isCycle

private theorem radialClassOfCycle_eq_of_admissibleHeight [LinearOrder G]
    (R : Type v) [Ring R] (i : ℕ) {V : Type u} (loV : LinearOrder V)
    {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite) {f : V → BdOf hS hG}
    (hf : @AbstractSimplicialComplex.IsRegularVertexMap V _
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace K f)
    (z : K.LocallyFiniteChain R (i + 1)) (hz : locallyFiniteBoundary hK R i z = 0)
    {h : V → ℕ} (hh : IsAdmissibleHeight hS hG δ K f h) :
    radialClassOfCycle hS hG hδ ht_scale ha haδ R i
        (let _ := (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
         { V := V, K := K, locallyFinite := hK, f := f, regular := hf, chain := z,
           isCycle := hz }) =
      @radialHomologyClass G _ S hS hG δ t hδ ht_scale _ V loV K hK f h hh R _ i z hz := by
  let _ : MetricSpace (BdOf hS hG) := mVisOf hS hG hδ ha haδ
  let P := nonConstComponentPred K f
  have hPadj : ∀ u v, simplicialAdj K u v → (P u ↔ P v) :=
    fun _ _ ↦ nonConstComponentPred_iff_adj
  let KP := inducedSubcomplex K P; let KQ := inducedSubcomplex K (fun v ↦ ¬ P v)
  have hKP := isLocallyFinite_inducedSubcomplex hK P
  have hKQ := isLocallyFinite_inducedSubcomplex hK (fun v ↦ ¬ P v)
  let zP : KP.LocallyFiniteChain R (i + 1) := restrictChain R (i + 1) z
  let zQ : KQ.LocallyFiniteChain R (i + 1) := restrictChain R (i + 1) z
  have hzP : locallyFiniteBoundary hKP R i zP = 0 := by
    rw [locallyFiniteBoundary_restrictChain hK hPadj R i z, hz, map_zero]
  have hzQ : locallyFiniteBoundary hKQ R i zQ = 0 := by
    rw [locallyFiniteBoundary_restrictChain hK (fun u v h ↦ not_congr (hPadj u v h)) R i z,
      hz, map_zero]
  let loP := PreAbstractSimplicialComplex.wellOrderLinearOrder {v : V // P v}
  let loQ := PreAbstractSimplicialComplex.wellOrderLinearOrder {v : V // ¬ P v}
  have hMapP := induced_val_maps_faces K P; have hMapQ := induced_val_maps_faces K (fun v ↦ ¬ P v)
  let hhP := hh.comp_injective Subtype.val_injective hMapP rfl
  let hhQ := hh.comp_injective Subtype.val_injective hMapQ rfl
  have hpush_eq : @properMap V G loV _ K _
        (radialSimplicialMap hS hG hδ ht_scale hh)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh) R _ (i + 1) z =
      @properMap {v : V // P v} G loP _ KP _
        (radialSimplicialMap hS hG hδ ht_scale hhP)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hhP) R _ (i + 1) zP +
      @properMap {v : V // ¬ P v} G loQ _ KQ _
        (radialSimplicialMap hS hG hδ ht_scale hhQ)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hhQ) R _ (i + 1) zQ := by
    conv_lhs => rw [chain_eq_pushforward_restrict_add hPadj R (i + 1) z]
    rw [map_add,
      @properMap_radialSimplicialMap_pushforward G _ S _ hS hG δ t hδ ht_scale {v : V // P v} V
        loP loV KP K (f ∘ Subtype.val) f Subtype.val Subtype.val_injective hMapP rfl h hh R _
        (i + 1) zP,
      @properMap_radialSimplicialMap_pushforward G _ S _ hS hG δ t hδ ht_scale
        {v : V // ¬ P v} V loQ loV KQ K (f ∘ Subtype.val) f Subtype.val Subtype.val_injective
        hMapQ rfl h hh R _ (i + 1) zQ]
  rw [@radialHomologyClass_add_eq G _ S hS hG δ t hδ ht_scale _ V {v : V // P v} {v : V // ¬ P v}
      loV loP loQ K KP KQ hK hKP hKQ f (f ∘ Subtype.val) (f ∘ Subtype.val) h _ _ hh hhP hhQ
      R _ i z zP zQ hz hzP hzQ hpush_eq,
    @radialHomologyClass_eq_zero_of_locallyConst G _ S hS hG δ t hδ ht_scale _ {v : V // ¬ P v}
      loQ KQ hKQ (f ∘ Subtype.val)
      (fun u v hadj ↦ eq_of_not_nonConstComponentPred_adj (K := K) (f := f) u.2
        (simplicialAdj_mapInjective Subtype.val_injective hMapQ hadj)) _ hhQ R _ i zQ hzQ, add_zero]
  exact @radialHomologyClass_eq_of_height G _ S hS hG δ t hδ ht_scale _ {v : V // P v} loP KP
    hKP (f ∘ Subtype.val) _ _ _ hhP R _ i zP hzP

private theorem radialHomologyClass_restrict_pushforward [LinearOrder G]
    (R : Type v) [Ring R] (i : ℕ)
    {W : Type u} {B : AbstractSimplicialComplex W} (hB : B.IsLocallyFinite) {g : W → BdOf hS hG}
    {hW : {x : W // nonConstComponentPred B g x} → ℕ}
    (hhW : IsAdmissibleHeight hS hG δ
      (inducedSubcomplex B (nonConstComponentPred B g)) (g ∘ Subtype.val) hW)
    [LinearOrder {x : W // nonConstComponentPred B g x}]
    {V : Type u} {K : AbstractSimplicialComplex V} (hK : K.IsLocallyFinite) {f : V → BdOf hS hG}
    (hf : @AbstractSimplicialComplex.IsRegularVertexMap V _
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace K f)
    (z : K.LocallyFiniteChain R (i + 1)) (hz : locallyFiniteBoundary hK R i z = 0)
    (ι : V → W) (hι : Function.Injective ι)
    (hMap : ∀ s ∈ K.faces, Finset.map ⟨ι, hι⟩ s ∈ B.faces) (hfg : ∀ v, g (ι v) = f v) :
    let PB := nonConstComponentPred B g
    let hB₀ := isLocallyFinite_inducedSubcomplex hB PB
    let zB := restrictChain (P := PB) R (i + 1)
      (LocallyFiniteChain.pushforward hι hMap R (i + 1) z)
    have hzB : locallyFiniteBoundary hB₀ R i zB = 0 := by
      rw [locallyFiniteBoundary_restrictChain hB (fun _ _ ↦ nonConstComponentPred_iff_adj)
        R i, locallyFiniteBoundary_pushforward hι hMap hK hB R i z, hz, map_zero, map_zero]
    radialHomologyClass hS hG hδ ht_scale hB₀ hhW R i zB hzB =
      radialClassOfCycle hS hG hδ ht_scale ha haδ R i
        (let _ := (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
         { V := V, K := K, locallyFinite := hK, f := f, regular := hf, chain := z,
           isCycle := hz }) := by
  let _ : MetricSpace (BdOf hS hG) := mVisOf hS hG hδ ha haδ
  intro PB hB₀ zB hzB
  let PV := nonConstComponentPred K f
  have hPB_adj : ∀ u v, simplicialAdj B u v → (PB u ↔ PB v) :=
    fun _ _ ↦ nonConstComponentPred_iff_adj
  have hPV_adj : ∀ u v, simplicialAdj K u v → (PV u ↔ PV v) :=
    fun _ _ ↦ nonConstComponentPred_iff_adj
  have hPV_imp : ∀ v, PV v → PB (ι v) :=
    fun _ hv ↦ nonConstComponentPred_mapInjective hι hMap hfg hv
  let hq : ∀ v, (PB (ι v) ∧ ¬ PV v) → PB (ι v) := fun _ hv ↦ hv.1
  let KP := inducedSubcomplex K PV
  let KQ := inducedSubcomplex K (fun v ↦ PB (ι v) ∧ ¬ PV v)
  have hKP := isLocallyFinite_inducedSubcomplex hK PV
  have hKQ := isLocallyFinite_inducedSubcomplex hK (fun v ↦ PB (ι v) ∧ ¬ PV v)
  let zP : KP.LocallyFiniteChain R (i + 1) := restrictChain R (i + 1) z
  let zQ : KQ.LocallyFiniteChain R (i + 1) := restrictChain R (i + 1) z
  have hzP : locallyFiniteBoundary hKP R i zP = 0 := by
    rw [locallyFiniteBoundary_restrictChain hK hPV_adj R i z, hz, map_zero]
  have hzQ : locallyFiniteBoundary hKQ R i zQ = 0 := by
    rw [locallyFiniteBoundary_restrictChain hK (fun u v hadj ↦
      and_congr (hPB_adj _ _ (simplicialAdj_mapInjective hι hMap hadj))
        (not_congr (hPV_adj u v hadj))) R i z, hz, map_zero]
  have hιP := inducedLift_inj hι hPV_imp; have hιQ := inducedLift_inj hι hq
  have hMapP := induced_lift_maps_faces hι hMap hPV_imp
  have hMapQ := induced_lift_maps_faces hι hMap hq
  let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder {v : V // PV v}
  let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder {v : V // PB (ι v) ∧ ¬ PV v}
  have hfgP : (g ∘ Subtype.val) ∘ inducedLift ι hPV_imp = f ∘ Subtype.val := funext fun v ↦ hfg v.1
  have hfgQ : (g ∘ Subtype.val) ∘ inducedLift ι hq = f ∘ Subtype.val := funext fun v ↦ hfg v.1
  let hhP := hhW.comp_injective hιP hMapP hfgP; let hhQ := hhW.comp_injective hιQ hMapQ hfgQ
  have hpush_eq : properMap (radialSimplicialMap hS hG hδ ht_scale hhW)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hhW) R (i + 1) zB =
      properMap (radialSimplicialMap hS hG hδ ht_scale hhP)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hhP) R (i + 1) zP +
      properMap (radialSimplicialMap hS hG hδ ht_scale hhQ)
        (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hhQ) R (i + 1) zQ := by
    dsimp only [zB]; rw [restrictChain_pushforward_split hι hMap hPV_adj hPV_imp R (i +
      1) z, map_add]
    exact congrArg₂ (· + ·)
      (properMap_radialSimplicialMap_pushforward hS hG hδ ht_scale hιP hMapP hfgP hhW R (i + 1) zP)
      (properMap_radialSimplicialMap_pushforward hS hG hδ ht_scale hιQ hMapQ hfgQ hhW R (i + 1) zQ)
  rw [radialHomologyClass_add_eq hS hG hδ ht_scale hB₀ hKP hKQ hhW hhP hhQ R i hzB hzP hzQ hpush_eq,
    radialHomologyClass_eq_zero_of_locallyConst hS hG hδ ht_scale hKQ
      (fun u v hadj ↦ eq_of_not_nonConstComponentPred_adj (K := K) (f := f) u.2.2
        (simplicialAdj_mapInjective Subtype.val_injective (induced_val_maps_faces K _) hadj))
      hhQ R i zQ hzQ, add_zero]
  exact radialHomologyClass_eq_of_height hS hG hδ ht_scale hKP hhP _ R i zP hzP

private theorem radialClassOfCycle_eq_of_isRegularlyHomologous [LinearOrder G]
    (R : Type v) [Ring R] (i : ℕ)
    {C₁ C₂ : @Metric.RegularCycle.{u, v, u} (BdOf hS hG)
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace R _ (i + 1)}
    (hhom : let _ := (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace; C₁.IsRegularlyHomologous C₂) :
    radialClassOfCycle hS hG hδ ht_scale ha haδ R i C₁ =
      radialClassOfCycle hS hG hδ ht_scale ha haδ R i C₂ := by
  let _ : MetricSpace (BdOf hS hG) := mVisOf hS hG hδ ha haδ
  let hK := isLocallyFinite_ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)
  obtain ⟨W, B, hB, g, hg, ι₁, hι₁, hMap₁, ι₂, hι₂, hMap₂, w, hg₁, hg₂, hdw⟩ := hhom
  let PB := nonConstComponentPred B g
  have hB₀ := isLocallyFinite_inducedSubcomplex hB PB
  have _ : Countable {x : W // PB x} := countable_nonConstComponent hB hg
  obtain ⟨hW, hhW⟩ := exists_isAdmissibleHeight hS hG hδ ha haδ hB₀
    (isRegularVertexMap_inducedSubcomplex hg PB)
  let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder {x : W // PB x}
  rw [← radialHomologyClass_restrict_pushforward hS hG hδ ht_scale ha haδ R i hB hhW
      C₁.locallyFinite C₁.regular C₁.chain C₁.isCycle ι₁ hι₁ hMap₁ hg₁,
    ← radialHomologyClass_restrict_pushforward hS hG hδ ht_scale ha haδ R i hB hhW
      C₂.locallyFinite C₂.regular C₂.chain C₂.isCycle ι₂ hι₂ hMap₂ hg₂]
  change (Submodule.Quotient.mk _ : _ ⧸ _) = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  refine ⟨properMap (radialSimplicialMap hS hG hδ ht_scale hhW)
    (isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hhW) R (i + 2)
    (restrictChain (P := PB) R (i + 2) w), ?_⟩
  rw [locallyFiniteBoundary_properMap hB₀ hK _ _ R (i + 1),
    locallyFiniteBoundary_restrictChain hB (fun _ _ ↦ nonConstComponentPred_iff_adj)
      R (i + 1) w, hdw, map_sub, map_sub]; rfl

private theorem radialClassOfCycle_addCycle [LinearOrder G] (R : Type v) [Ring R] (i : ℕ)
    (C₁ C₂ : @Metric.RegularCycle.{u, v, u} (BdOf hS hG)
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace R _ (i + 1)) :
    let _ := (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
    radialClassOfCycle hS hG hδ ht_scale ha haδ R i (C₁.addCycle C₂) =
      radialClassOfCycle hS hG hδ ht_scale ha haδ R i C₁ +
      radialClassOfCycle hS hG hδ ht_scale ha haδ R i C₂ := by
  let _ : MetricSpace (BdOf hS hG) := mVisOf hS hG hδ ha haδ
  let Ksum := Metric.disjointUnionComplex C₁.K C₂.K
  have hKsum := Metric.isLocallyFinite_disjointUnionComplex C₁.locallyFinite C₂.locallyFinite
  have hInl : ∀ s ∈ C₁.K.faces, Finset.map ⟨Sum.inl, Sum.inl_injective⟩ s ∈ Ksum.faces :=
    fun s hs ↦ Or.inl ⟨s, hs, rfl⟩
  have hInr : ∀ s ∈ C₂.K.faces, Finset.map ⟨Sum.inr, Sum.inr_injective⟩ s ∈ Ksum.faces :=
    fun s hs ↦ Or.inr ⟨s, hs, rfl⟩
  let PB := nonConstComponentPred Ksum (Sum.elim C₁.f C₂.f)
  have hB₀ := isLocallyFinite_inducedSubcomplex hKsum PB
  have hregSum := Metric.isRegularVertexMap_disjointUnionComplex C₁.regular C₂.regular
  have _ : Countable {x : C₁.V ⊕ C₂.V // PB x} := countable_nonConstComponent hKsum hregSum
  let hh₀ := (exists_isAdmissibleHeight hS hG hδ ha haδ hB₀
    (isRegularVertexMap_inducedSubcomplex hregSum PB)).choose_spec
  let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder {x : C₁.V ⊕ C₂.V // PB x}
  let z₁ := LocallyFiniteChain.pushforward Sum.inl_injective hInl R (i + 1) C₁.chain
  let z₂ := LocallyFiniteChain.pushforward Sum.inr_injective hInr R (i + 1) C₂.chain
  have hz₁ : locallyFiniteBoundary hB₀ R i (restrictChain (P := PB) R (i + 1) z₁) = 0 := by
    rw [locallyFiniteBoundary_restrictChain hKsum (fun _ _ ↦ nonConstComponentPred_iff_adj)
      R i, locallyFiniteBoundary_pushforward Sum.inl_injective hInl C₁.locallyFinite hKsum R i]
    have hc : locallyFiniteBoundary C₁.locallyFinite R i C₁.chain = 0 := C₁.isCycle
    rw [hc, map_zero, map_zero]
  have hz₂ : locallyFiniteBoundary hB₀ R i (restrictChain (P := PB) R (i + 1) z₂) = 0 := by
    rw [locallyFiniteBoundary_restrictChain hKsum (fun _ _ ↦ nonConstComponentPred_iff_adj)
      R i, locallyFiniteBoundary_pushforward Sum.inr_injective hInr C₂.locallyFinite hKsum R i]
    have hc : locallyFiniteBoundary C₂.locallyFinite R i C₂.chain = 0 := C₂.isCycle
    rw [hc, map_zero, map_zero]
  exact (radialHomologyClass_add_eq hS hG hδ ht_scale hB₀ hB₀ hB₀ hh₀ hh₀ hh₀ R i
    (z := restrictChain (P := PB) R (i + 1) (z₁ + z₂))
    (restrictNonConst (C₁.addCycle C₂)).isCycle hz₁ hz₂
      (by rw [map_add, map_add])).trans
    (congrArg₂ (· + ·)
      (radialHomologyClass_restrict_pushforward hS hG hδ ht_scale ha haδ R i hKsum hh₀
        C₁.locallyFinite C₁.regular C₁.chain C₁.isCycle Sum.inl Sum.inl_injective hInl fun _ ↦ rfl)
      (radialHomologyClass_restrict_pushforward hS hG hδ ht_scale ha haδ R i hKsum hh₀
        C₂.locallyFinite C₂.regular C₂.chain C₂.isCycle Sum.inr Sum.inr_injective hInr fun _ ↦ rfl))

private noncomputable def backwardLinearMap [LinearOrder G] (R : Type v) [Ring R] (i : ℕ) :
    @Metric.ReducedSteenrodHomology.{u, v, u} (BdOf hS hG)
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace R _ i →ₗ[R]
      LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t
        (pos_of_hyperbolic_scale hS hδ ht_scale)) R (i + 1) := by
  let _ : MetricSpace (BdOf hS hG) := mVisOf hS hG hδ ha haδ
  refine Submodule.liftQ (Metric.regularCycleRelations (BdOf hS hG) R (i + 1))
    (Finsupp.linearCombination R (radialClassOfCycle hS hG hδ ht_scale ha haδ R i)) ?_
  refine Submodule.span_le.mpr ?_
  rintro _ (((⟨C₁, C₂, hhom, rfl⟩ | rfl) | ⟨r, C, rfl⟩) | ⟨C₁, C₂, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul,
      radialClassOfCycle_eq_of_isRegularlyHomologous hS hG hδ ht_scale ha haδ R i hhom, sub_self]
  · rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
    let Z := Metric.RegularCycle.zeroCycle.{u, v, u} (BdOf hS hG) R (i + 1)
    let Z₀ := restrictNonConst Z
    let _ : Countable Z₀.V := countable_nonConstComponent Z.locallyFinite Z.regular
    let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder Z₀.V
    exact radialHomologyClass_eq_zero_of_chain_zero hS hG hδ ht_scale
      Z₀.locallyFinite _ R i Z₀.chain Z₀.isCycle
      (by ext σ; exact ((Z₀.K.isRelLowerSet_faces σ.face.1.2).1.choose).1.elim)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul]
    refine sub_eq_zero.mpr ?_
    let C₀ := restrictNonConst C
    let _ : Countable C₀.V := countable_nonConstComponent C.locallyFinite C.regular
    let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder C₀.V
    let hh := (exists_isAdmissibleHeight hS hG hδ ha haδ C₀.locallyFinite C₀.regular).choose_spec
    have hrz : locallyFiniteBoundary C₀.locallyFinite R i (r • C₀.chain) = 0 := by
      rw [map_smul]; have hc : locallyFiniteBoundary C₀.locallyFinite R i C₀.chain = 0 := C₀.isCycle
      rw [hc, smul_zero]
    exact (radialHomologyClass_congr_chain hS hG hδ ht_scale C₀.locallyFinite hh R i
      (map_smul _ r C.chain)
      (restrictNonConst (C.smulCycle r)).isCycle hrz).trans
      (radialHomologyClass_smul hS hG hδ ht_scale C₀.locallyFinite hh R i r C₀.chain C₀.isCycle hrz)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
      one_smul, radialClassOfCycle_addCycle hS hG hδ ht_scale ha haδ R i C₁ C₂, sub_self]

private theorem backwardLinearMap_homologyClass [LinearOrder G] (R : Type v) [Ring R] (i : ℕ)
    (C : @Metric.RegularCycle.{u, v, u} (BdOf hS hG)
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace R _ (i + 1)) :
    let _ := (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
    backwardLinearMap hS hG hδ ht_scale ha haδ R i C.homologyClass =
      radialClassOfCycle hS hG hδ ht_scale ha haδ R i C := by
  let _ : MetricSpace (BdOf hS hG) := mVisOf hS hG hδ ha haδ
  change Finsupp.linearCombination R _ (Finsupp.single C 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

end BackwardMap

/-! ### 4. Right Inverse `Φ ∘ Ψ = id` -/

section RightInverse

private theorem forward_comp_backward [LinearOrder G] {π : G → BdOf hS hG}
    (hπ_gp : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      ∀ g : G, ENNReal.ofReal ((cayleyWordLength S g : ℝ) - 6 * δ) ≤
        Metric.extGromovProduct (1 : G) (.inl 1 g) (.inr 1 (π g)))
    (hπ_reg : @AbstractSimplicialComplex.IsRegularVertexMap G _
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
      (ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)) π)
    (R : Type v) [Ring R] (i : ℕ)
    (x : @Metric.ReducedSteenrodHomology.{u, v, u} (BdOf hS hG)
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace R _ i) :
    forwardLinearMap hS hG hδ ht_scale ha haδ hπ_reg R i
      (backwardLinearMap hS hG hδ ht_scale ha haδ R i x) = x := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  let _ : MetricSpace (BdOf hS hG) := mVisOf hS hG hδ ha haδ
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  obtain ⟨C, rfl⟩ := Metric.RegularCycle.exists_homologyClass_eq x
  rw [backwardLinearMap_homologyClass]
  let C₀ := restrictNonConst C
  have _ : Countable C₀.V := countable_nonConstComponent C.locallyFinite C.regular
  let h := (exists_isAdmissibleHeight hS hG hδ ha haδ C₀.locallyFinite C₀.regular).choose
  let hh := (exists_isAdmissibleHeight hS hG hδ ha haδ C₀.locallyFinite C₀.regular).choose_spec
  let _ := PreAbstractSimplicialComplex.wellOrderLinearOrder C₀.V
  let φ := radialSimplicialMap hS hG hδ ht_scale hh
  let hφ := isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh
  let hK := isLocallyFinite_ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)
  have hpush_cyc : properMap φ hφ R (i + 1) C₀.chain ∈
      locallyFiniteCycles hK R (i + 1) := by
    change locallyFiniteBoundary hK R i _ = 0
    rw [locallyFiniteBoundary_properMap C₀.locallyFinite hK φ hφ R i C₀.chain]
    have hc : locallyFiniteBoundary C₀.locallyFinite R i C₀.chain = 0 := C₀.isCycle
    rw [hc, map_zero]
  change forwardLinearMap hS hG hδ ht_scale ha haδ hπ_reg R i
      (Submodule.Quotient.mk ⟨properMap φ hφ R (i + 1) C₀.chain, hpush_cyc⟩) =
    C.homologyClass
  rw [forwardLinearMap_mk]
  have hclose : ∀ ε : ℝ, 0 < ε → {v : C₀.V | ε ≤ dist (C₀.f v) (π (φ v))}.Finite := fun ε hε ↦ by
    refine (hh.1 ⌊max (8 * δ) (8 * δ + (-(Real.log ε) + 1) / a)⌋₊).subset fun v hv ↦ ?_
    have h1 : ENNReal.ofReal ((h v : ℝ) - 6 * δ) ≤
        Metric.extGromovProduct (1 : G) (.inr 1 (C₀.f v)) (.inl 1 (φ v)) := by
      rw [Metric.extGromovProduct_comm]
      exact (ENNReal.ofReal_le_ofReal (by linarith)).trans
        (extGromovProduct_boundaryGeodesicRay_ge hS hG (C₀.f v) (h v))
    have h2 : ENNReal.ofReal ((h v : ℝ) - 6 * δ) ≤
        Metric.extGromovProduct (1 : G) (.inl 1 (φ v)) (.inr 1 (π (φ v))) := by
      have hlen : cayleyWordLength S (φ v) = h v := boundaryGeodesicRay_wordLength hS hG (C₀.f v) _
      simpa only [hlen] using hπ_gp (φ v)
    have hgp : ENNReal.ofReal ((h v : ℝ) - 8 * δ) ≤
        Metric.boundaryGromovProduct (1 : G) (C₀.f v) (π (φ v)) := by
      have htr := ofReal_sub_le_extGromovProduct_trans hS hG hδ h1 h2
      rw [Metric.extGromovProduct_inr_inr] at htr
      rwa [show ((h v : ℝ) - 6 * δ) - 2 * δ = (h v : ℝ) - 8 * δ by ring] at htr
    exact Nat.le_floor (le_radius_of_visualDist_ge hS hG hδ ha haδ hε hgp hv)
  have hhom₁ := isRegularlyHomologous_of_properMap C₀.locallyFinite hK
    φ hφ hπ_reg C₀.chain C₀.isCycle
  have hhom₂ := isRegularlyHomologous_of_asymptoticallyClose C₀.locallyFinite
    C₀.regular (isRegularVertexMap_comp_of_isProperVertexMap φ hφ hπ_reg) hclose
    C₀.chain C₀.isCycle
  exact (Metric.RegularCycle.homologyClass_eq_of_isRegularlyHomologous hhom₁).symm.trans
    ((Metric.RegularCycle.homologyClass_eq_of_isRegularlyHomologous hhom₂).symm.trans
      (Metric.RegularCycle.homologyClass_eq_of_isRegularlyHomologous
        (isRegularlyHomologous_restrictNonConst C)).symm)

end RightInverse

/-! ### 5. Left Inverse `Ψ ∘ Φ = id` -/

section LeftInverse

private theorem cayleyWordDist_geodesicSeg_le (hS : IsFiniteSymmGenSet S) {δ t : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {u v : G} (huv : (cayleyWordDist S u v : ℝ) < t) {αu αv : ℕ → G}
    (hu0 : αu 0 = 1) (huEnd : αu (cayleyWordLength S u) = u)
    (hud : ∀ m n, m ≤ cayleyWordLength S u → n ≤ cayleyWordLength S u →
      cayleyWordDist S (αu m) (αu n) = Nat.dist m n)
    (hv0 : αv 0 = 1) (hvEnd : αv (cayleyWordLength S v) = v)
    (hvd : ∀ m n, m ≤ cayleyWordLength S v → n ≤ cayleyWordLength S v →
      cayleyWordDist S (αv m) (αv n) = Nat.dist m n)
    {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ cayleyWordLength S u) (hk₂ : k₂ ≤ cayleyWordLength S v)
    (hkdiff : |(k₁ : ℝ) - (k₂ : ℝ)| < t) :
    (cayleyWordDist S (αu k₁) (αv k₂) : ℝ) < t + 4 * δ := by
  let _ : MetricSpace G := hS.wordMetricSpace
  have hδ_prod := (Metric.isGromovHyperbolicWith_iff.mp hδ).2
  have hlen1 : cayleyWordLength S (αu k₁) = k₁ := by
    rw [← cayleyWordDist_one_left, ← hu0, hud 0 k₁ (Nat.zero_le _) hk₁, Nat.dist_zero_left]
  have hlen2 : cayleyWordLength S (αv k₂) = k₂ := by
    rw [← cayleyWordDist_one_left, ← hv0, hvd 0 k₂ (Nat.zero_le _) hk₂, Nat.dist_zero_left]
  have hgp_u : Metric.gromovProduct (1 : G) (αu k₁) u = (k₁ : ℝ) := by
    rw [Metric.gromovProduct_eq]; simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left,
      hlen1]
    have hdu : cayleyWordDist S (αu k₁) u = cayleyWordLength S u - k₁ := by
      conv_lhs => rw [← huEnd]
      rw [hud k₁ _ hk₁ le_rfl, Nat.dist_eq_sub_of_le hk₁]
    rw [hdu, Nat.cast_sub hk₁]; ring
  have hgp_v : Metric.gromovProduct (1 : G) v (αv k₂) = (k₂ : ℝ) := by
    rw [Metric.gromovProduct_comm, Metric.gromovProduct_eq]
    simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left, hlen2]
    have hdv : cayleyWordDist S (αv k₂) v = cayleyWordLength S v - k₂ := by
      conv_lhs => rw [← hvEnd]
      rw [hvd k₂ _ hk₂ le_rfl, Nat.dist_eq_sub_of_le hk₂]
    rw [hdv, Nat.cast_sub hk₂]; ring
  have hgp_uv : ((k₁ : ℝ) + (k₂ : ℝ) - (cayleyWordDist S u v : ℝ)) / 2 ≤
      Metric.gromovProduct (1 : G) u v := by
    rw [Metric.gromovProduct_eq]; simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left]
    linarith [show (k₁ : ℝ) ≤ cayleyWordLength S u by exact_mod_cast hk₁,
      show (k₂ : ℝ) ≤ cayleyWordLength S v by exact_mod_cast hk₂]
  have htri1 := hδ_prod (1 : G) (αu k₁) u v; have htri2 := hδ_prod (1 : G) (αu k₁) v (αv k₂)
  rw [hgp_u] at htri1; rw [hgp_v] at htri2
  have hdist_eq : (cayleyWordDist S (αu k₁) (αv k₂) : ℝ) =
      (k₁ : ℝ) + (k₂ : ℝ) - 2 * Metric.gromovProduct (1 : G) (αu k₁) (αv k₂) := by
    rw [Metric.gromovProduct_eq]
    simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left, hlen1, hlen2]; ring
  have hgp_all : min (min (k₁ : ℝ) (k₂ : ℝ)) (Metric.gromovProduct (1 : G) u v) - 2 * δ ≤
      Metric.gromovProduct (1 : G) (αu k₁) (αv k₂) := by
    have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
    have hmin1 : min (min (k₁ : ℝ) (Metric.gromovProduct (1 : G) u v)) (k₂ : ℝ) ≤
        Metric.gromovProduct (1 : G) (αu k₁) (αv k₂) + 2 * δ := by
      rcases le_total (min (k₁ : ℝ) (Metric.gromovProduct (1 : G) u v) - δ) (k₂ : ℝ) with h | h
      · have : min (Metric.gromovProduct (1 : G) (αu k₁) v) (k₂ : ℝ) ≥
            min (k₁ : ℝ) (Metric.gromovProduct (1 : G) u v) - δ := le_min (by linarith) h
        linarith [min_le_left (min (k₁ : ℝ) (Metric.gromovProduct (1 : G) u v)) (k₂ : ℝ)]
      · have : min (Metric.gromovProduct (1 : G) (αu k₁) v) (k₂ : ℝ) ≥ (k₂ : ℝ) - δ :=
          le_min (by linarith) (by linarith)
        linarith [min_le_right (min (k₁ : ℝ) (Metric.gromovProduct (1 : G) u v)) (k₂ : ℝ)]
    rw [min_assoc, min_comm (k₂ : ℝ), ← min_assoc]; linarith
  have h12 : (k₁ : ℝ) + (k₂ : ℝ) - 2 * min (k₁ : ℝ) (k₂ : ℝ) < t := by
    rcases le_total (k₁ : ℝ) (k₂ : ℝ) with h | h
    · rw [min_eq_left h]; linarith [(abs_lt.mp hkdiff).1]
    · rw [min_eq_right h]; linarith [(abs_lt.mp hkdiff).2]
  rcases le_total (min (k₁ : ℝ) (k₂ : ℝ)) (Metric.gromovProduct (1 : G) u v) with h | h
  · rw [min_eq_left h] at hgp_all; linarith
  · rw [min_eq_right h] at hgp_all; linarith

private theorem cayleyWordDist_ray_geodesicSeg_le (hS : IsFiniteSymmGenSet S)
    (hG : TauCeti.IsWordHyperbolicGroup G) {δ : ℝ}
    (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    {u : G} {ξ : BdOf hS hG}
    (hπ_u : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      ENNReal.ofReal ((cayleyWordLength S u : ℝ) - 6 * δ) ≤
        Metric.extGromovProduct (1 : G) (.inl 1 u) (.inr 1 ξ))
    {αu : ℕ → G} (hu0 : αu 0 = 1) (huEnd : αu (cayleyWordLength S u) = u)
    (hud : ∀ m n, m ≤ cayleyWordLength S u → n ≤ cayleyWordLength S u →
      cayleyWordDist S (αu m) (αu n) = Nat.dist m n)
    {m : ℕ} (hm : m ≤ cayleyWordLength S u) :
    (cayleyWordDist S (boundaryGeodesicRay hS hG ξ m) (αu m) : ℝ) ≤ 18 * δ := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  let r := boundaryGeodesicRay hS hG ξ m
  have h1 : ENNReal.ofReal ((m : ℝ) - 6 * δ) ≤
      Metric.extGromovProduct (1 : G) (.inl 1 r) (.inr 1 ξ) :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans
      (extGromovProduct_boundaryGeodesicRay_ge hS hG ξ m)
  have h2 : ENNReal.ofReal ((m : ℝ) - 6 * δ) ≤
      Metric.extGromovProduct (1 : G) (.inr 1 ξ) (.inl 1 u) := by
    rw [Metric.extGromovProduct_comm]
    exact (ENNReal.ofReal_le_ofReal
      (by linarith [show (m : ℝ) ≤ cayleyWordLength S u by exact_mod_cast hm])).trans hπ_u
  have htr := ofReal_sub_le_extGromovProduct_trans hS hG hδ h1 h2
  rw [Metric.extGromovProduct_inl_inl] at htr
  have hgp_ru : (m : ℝ) - 8 * δ ≤ Metric.gromovProduct (1 : G) r u := by
    by_cases hpos : (m : ℝ) - 8 * δ ≤ 0
    · exact hpos.trans (Metric.gromovProduct_nonneg (1 : G) r u)
    · push Not at hpos
      rw [show (m : ℝ) - 6 * δ - 2 * δ = (m : ℝ) - 8 * δ by ring] at htr
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top htr
      rwa [ENNReal.toReal_ofReal hpos.le,
        ENNReal.toReal_ofReal (Metric.gromovProduct_nonneg (1 : G) r u)] at hle
  have hlen_α : cayleyWordLength S (αu m) = m := by
    rw [← cayleyWordDist_one_left, ← hu0, hud 0 m (Nat.zero_le _) hm, Nat.dist_zero_left]
  have hgp_uα : Metric.gromovProduct (1 : G) u (αu m) = (m : ℝ) := by
    rw [Metric.gromovProduct_comm, Metric.gromovProduct_eq]
    simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left, hlen_α]
    have hdu : cayleyWordDist S (αu m) u = cayleyWordLength S u - m := by
      conv_lhs => rw [← huEnd]
      rw [hud m _ hm le_rfl, Nat.dist_eq_sub_of_le hm]
    rw [hdu, Nat.cast_sub hm]; ring
  have htri := (Metric.isGromovHyperbolicWith_iff.mp hδ).2 (1 : G) r u (αu m)
  rw [hgp_uα] at htri
  have hgp_rα : (m : ℝ) - 9 * δ ≤ Metric.gromovProduct (1 : G) r (αu m) := by
    linarith [le_min hgp_ru (by linarith : (m : ℝ) - 8 * δ ≤ (m : ℝ))]
  have hlen_r : cayleyWordLength S r = m := boundaryGeodesicRay_wordLength hS hG ξ m
  have hdist_eq : (cayleyWordDist S r (αu m) : ℝ) =
      (m : ℝ) + (m : ℝ) - 2 * Metric.gromovProduct (1 : G) r (αu m) := by
    rw [Metric.gromovProduct_eq]
    simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left, hlen_r, hlen_α]; ring
  linarith

private theorem abs_min_sub_min_le (x₁ y₁ x₂ y₂ : ℝ) :
    |min x₁ y₁ - min x₂ y₂| ≤ max |x₁ - x₂| |y₁ - y₂| := by
  rw [abs_le]; constructor
  · have hx := (abs_le.mp (le_max_left |x₁ - x₂| |y₁ - y₂|)).1
    have hy := (abs_le.mp (le_max_right |x₁ - x₂| |y₁ - y₂|)).1
    rcases le_total x₁ y₁ with h1 | h1
    · rw [min_eq_left h1]; linarith [min_le_left x₂ y₂]
    · rw [min_eq_right h1]; linarith [min_le_right x₂ y₂]
  · have hx := (abs_le.mp (le_max_left |x₁ - x₂| |y₁ - y₂|)).2
    have hy := (abs_le.mp (le_max_right |x₁ - x₂| |y₁ - y₂|)).2
    rcases le_total x₂ y₂ with h2 | h2
    · rw [min_eq_left h2]; linarith [min_le_left x₁ y₁]
    · rw [min_eq_right h2]; linarith [min_le_right x₁ y₁]

private theorem backward_comp_forward [LinearOrder G] {π : G → BdOf hS hG}
    (hπ_gp : let _ := hS.wordMetricSpace; let _ := hG.isGromovHyperbolic hS
      ∀ g : G, ENNReal.ofReal ((cayleyWordLength S g : ℝ) - 6 * δ) ≤
        Metric.extGromovProduct (1 : G) (.inl 1 g) (.inr 1 (π g)))
    (hπ_reg : @AbstractSimplicialComplex.IsRegularVertexMap G _
      (mVisOf hS hG hδ ha haδ).toPseudoMetricSpace
      (ripsComplex hS t (pos_of_hyperbolic_scale hS hδ ht_scale)) π)
    (R : Type v) [Ring R] (i : ℕ)
    (y : LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t
      (pos_of_hyperbolic_scale hS hδ ht_scale)) R (i + 1)) :
    backwardLinearMap hS hG hδ ht_scale ha haδ R i
      (forwardLinearMap hS hG hδ ht_scale ha haδ hπ_reg R i y) = y := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  let _ : MetricSpace (BdOf hS hG) := mVisOf hS hG hδ ha haδ
  have hδ0 : 0 ≤ δ := (Metric.isGromovHyperbolicWith_iff.mp hδ).1
  let ht := pos_of_hyperbolic_scale hS hδ ht_scale
  let K := ripsComplex hS t ht; let hK := isLocallyFinite_ripsComplex hS t ht
  obtain ⟨h, hh, hh_le⟩ := exists_isAdmissibleHeight_le hS hG hδ ha haδ hK hπ_reg
    (cayleyWordLength S) fun N ↦
      (hS.finite_closedBall_wordMetricSpace (1 : G) N).subset fun g hg ↦ by
        change @dist G hS.wordMetricSpace.toDist g 1 ≤ (N : ℝ)
        rw [hS.wordMetricSpace_dist, hS.cayleyWordDist_comm, cayleyWordDist_one_left]
        exact_mod_cast hg
  let φh := radialSimplicialMap hS hG hδ ht_scale hh
  let hφh := isProperVertexMap_radialSimplicialMap hS hG hδ ht_scale hh
  let T : ℝ := t + 22 * δ + 1
  have htT : t ≤ T := by dsimp only [T]; linarith
  have hT : 0 < T := lt_of_lt_of_le ht htT
  let KT := ripsComplex hS T hT; let hKT := isLocallyFinite_ripsComplex hS T hT
  let incl : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex KT.toPreAbstractSimplicialComplex :=
    ⟨id, fun s hs ↦ by
      rw [show s.image id = Finset.map ⟨id, Function.injective_id⟩ s by simp]
      exact ripsScaleIncl_maps_faces hS ht hT htT s hs⟩
  have hincl_p : IsProperVertexMap incl := isProperVertexMap_of_injective Function.injective_id
  choose α hα0 hαEnd hαd using fun g : G ↦ exists_geodesicSegment_wordDist hS g
  let stepLen : ℕ → G → ℕ := fun n g ↦ min (cayleyWordLength S g) (h g + n)
  have hstep_le : ∀ n g, stepLen n g ≤ cayleyWordLength S g := fun _ _ ↦ min_le_left _ _
  have hstep_ge : ∀ n g, h g ≤ stepLen n g := fun n g ↦ le_min (hh_le g) (Nat.le_add_right _ _)
  have hψ_len : ∀ n g, cayleyWordLength S (α g (stepLen n g)) = stepLen n g := fun n g ↦ by
    rw [← cayleyWordDist_one_left, ← hα0 g, hαd g 0 (stepLen n g) (Nat.zero_le _) (hstep_le n g),
      Nat.dist_zero_left]
  have hψ_pair : ∀ (n a b : ℕ) {s : Finset G}, s ∈ K.faces → (a = n ∨ a = n + 1) →
      (b = n ∨ b = n + 1) → ∀ {u v : G}, u ∈ s → v ∈ s →
      (cayleyWordDist S (α u (stepLen a u)) (α v (stepLen b v)) : ℝ) < t + 4 * δ := by
    intro n a b s hs ha hb u v hu hv
    have huv : (cayleyWordDist S u v : ℝ) < t := ((mem_ripsComplex_iff hS).mp hs).2 u hu v hv
    have hh_diff := hh.2.1 u v (simplicialAdj_iff.mpr ⟨s, hs, hu, hv⟩)
    have htri1 : (cayleyWordLength S u : ℝ) - (cayleyWordLength S v : ℝ) ≤
      cayleyWordDist S u v := by
      have htri := dist_triangle (1 : G) v u
      simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left] at htri
      rw [hS.cayleyWordDist_comm] at htri; linarith
    have htri2 : (cayleyWordLength S v : ℝ) - (cayleyWordLength S u : ℝ) ≤
      cayleyWordDist S u v := by
      have htri := dist_triangle (1 : G) u v
      simp only [hS.wordMetricSpace_dist, cayleyWordDist_one_left] at htri; linarith
    have hhn_diff : |((h u + a : ℕ) : ℝ) - ((h v + b : ℕ) : ℝ)| ≤ 2 :=
      abs_le.mpr ⟨by exact_mod_cast (by omega : (-2 : ℤ) ≤ (h u + a : ℤ) - (h v + b : ℤ)),
        by exact_mod_cast (by omega : (h u + a : ℤ) - (h v + b : ℤ) ≤ 2)⟩
    have hkdiff : |(stepLen a u : ℝ) - (stepLen b v : ℝ)| < t := by
      rw [show (stepLen a u : ℝ) = min (cayleyWordLength S u : ℝ) ((h u + a : ℕ) : ℝ) by
            dsimp only [stepLen]; push_cast; rfl,
          show (stepLen b v : ℝ) = min (cayleyWordLength S v : ℝ) ((h v + b : ℕ) : ℝ) by
            dsimp only [stepLen]; push_cast; rfl]
      exact lt_of_le_of_lt (abs_min_sub_min_le _ _ _ _)
        (max_lt (lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) huv) (by linarith))
    exact cayleyWordDist_geodesicSeg_le hS hδ huv (hα0 u) (hαEnd u) (hαd u)
      (hα0 v) (hαEnd v) (hαd v) (hstep_le a u) (hstep_le b v) hkdiff
  let ψ : ℕ → PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex KT.toPreAbstractSimplicialComplex := fun n ↦
    ⟨fun g ↦ α g (stepLen n g), fun s hs ↦ by
      change s.image _ ∈ ripsComplex hS T hT; rw [mem_ripsComplex_iff]
      refine ⟨(K.isRelLowerSet_faces hs).1.image _, fun x hx y hy ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have hlt := hψ_pair n n n hs (Or.inl rfl) (Or.inl rfl) hu hv; dsimp only [T]; linarith⟩
  have hψ_p : ∀ n, IsProperVertexMap (ψ n) := fun n g ↦
    (hh.1 (cayleyWordLength S g)).subset fun u hu ↦ by
      have hlen : cayleyWordLength S (α u (stepLen n u)) = cayleyWordLength S g :=
        congrArg (cayleyWordLength S) (hu : α u (stepLen n u) = g)
      rw [hψ_len n u] at hlen; exact (hstep_ge n u).trans hlen.le
  have hψ_contig : ∀ n, PreAbstractSimplicialComplex.AreContiguous (ψ n) (ψ (n + 1)) := by
    intro n s hs
    change s.image (ψ n) ∪ s.image (ψ (n + 1)) ∈ ripsComplex hS T hT; rw [mem_ripsComplex_iff]
    refine ⟨((K.isRelLowerSet_faces hs).1.image _).mono Finset.subset_union_left,
      fun x hx y hy ↦ ?_⟩
    have hmem : ∀ z ∈ s.image (ψ n) ∪ s.image (ψ (n + 1)),
        ∃ k u, (k = n ∨ k = n + 1) ∧ u ∈ s ∧ α u (stepLen k u) = z := fun z hz ↦ by
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz; exact ⟨n, u, Or.inl rfl, hu, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz; exact ⟨n + 1, u, Or.inr rfl, hu, rfl⟩
    obtain ⟨k₁, u, hk₁, hu, rfl⟩ := hmem x hx; obtain ⟨k₂, v, hk₂, hv, rfl⟩ := hmem y hy
    have hlt := hψ_pair n k₁ k₂ hs hk₁ hk₂ hu hv; dsimp only [T]; linarith
  have hfin_prism : ∀ e : KT.RealizationCell (i + 2),
      {x : ℕ × K.RealizationCell (i + 1) |
        prism R (ψ x.1) (ψ (x.1 + 1)) (i + 1) (Finsupp.single x.2 1) e ≠ 0}.Finite := fun e ↦ by
    let M : ℕ := e.1.1.sup (cayleyWordLength S)
    refine ((Finset.range (M + 1)).finite_toSet.prod
      (finite_cells_subset_finite (K := K) (p := i + 1) (hh.1 M))).subset fun ⟨n, s⟩ hne ↦ ?_
    obtain ⟨hall, v, _, hv_ne, hv_mem, _⟩ := prism_single_apply_ne_zero_imp (ψ n) (ψ (n + 1)) hne
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range]
      have hstep_ne : stepLen n v ≠ stepLen (n + 1) v := fun heq ↦ hv_ne (by
        change α v (stepLen n v) = α v (stepLen (n + 1) v); rw [heq])
      have hlen_le : cayleyWordLength S (α v (stepLen n v)) ≤ M := Finset.le_sup hv_mem
      rw [hψ_len n v] at hlen_le; dsimp only [stepLen] at hstep_ne hlen_le; omega
    · rcases hall u hu with hmem | hmem
      · have hlen : cayleyWordLength S (α u (stepLen n u)) ≤ M := Finset.le_sup hmem
        rw [hψ_len n u] at hlen; exact (hstep_ge n u).trans hlen
      · have hlen : cayleyWordLength S (α u (stepLen (n + 1) u)) ≤ M := Finset.le_sup hmem
        rw [hψ_len (n + 1) u] at hlen; exact (hstep_ge (n + 1) u).trans hlen
  have hstab : ∀ d : KT.RealizationCell (i + 1), ∃ N : ℕ, ∀ n ≥ N,
      ∀ s : K.RealizationCell (i + 1),
        TauCeti.OrderedSimplicialChain.map R (ψ n) (i + 1) (Finsupp.single s 1) d =
          TauCeti.OrderedSimplicialChain.map R incl (i + 1) (Finsupp.single s 1) d := fun d ↦ by
    let M : ℕ := d.1.1.sup (cayleyWordLength S); let FM : Finset G := (hh.1 M).toFinset
    refine ⟨FM.sup (cayleyWordLength S), fun n hn s ↦ ?_⟩
    by_cases hsub : ∀ v ∈ s.1.1, h v ≤ M
    · have hcomp : ⇑(ψ n) ∘ ⇑s.vertexEmbedding = ⇑incl ∘ ⇑s.vertexEmbedding := funext fun k ↦ by
        have hle_n : cayleyWordLength S (s.vertexEmbedding k) ≤ n :=
          (Finset.le_sup ((hh.1 M).mem_toFinset.mpr (hsub _ (s.vertexEmbedding_mem k)))).trans hn
        change α (s.vertexEmbedding k) (stepLen n (s.vertexEmbedding k)) = s.vertexEmbedding k
        dsimp only [stepLen]; rw [min_eq_left (hle_n.trans (Nat.le_add_left n _)), hαEnd]
      rw [TauCeti.OrderedSimplicialChain.map_single, TauCeti.OrderedSimplicialChain.map_single,
        hcomp]
    · push Not at hsub; obtain ⟨v, hv_s, hv_gt⟩ := hsub
      have hnot_n : ψ n v ∉ d.1.1 := fun hmem ↦ by
        have hlen : cayleyWordLength S (α v (stepLen n v)) ≤ M := Finset.le_sup hmem
        rw [hψ_len n v] at hlen; have := hstep_ge n v; omega
      have hnot_incl : incl v ∉ d.1.1 := fun hmem ↦ by
        have hlen : cayleyWordLength S v ≤ M := Finset.le_sup hmem; have := hh_le v; omega
      rw [map_single_apply_eq_zero_of_not_mem (ψ n) hv_s hnot_n,
        map_single_apply_eq_zero_of_not_mem incl hv_s hnot_incl]
  let φhT := incl.comp φh; have hφhT_p : IsProperVertexMap φhT := hincl_p.simplicialMap_comp hφh
  have hφhT_apply : ∀ u : G, φhT u = boundaryGeodesicRay hS hG (π u) (h u) := fun u ↦ by
    rw [congrFun (PreAbstractSimplicialComplex.SimplicialMap.coe_comp incl φh) u]; rfl
  have hcontig0 : PreAbstractSimplicialComplex.AreContiguous φhT (ψ 0) := by
    intro s hs
    change s.image φhT ∪ s.image (ψ 0) ∈ ripsComplex hS T hT; rw [mem_ripsComplex_iff]
    refine ⟨((K.isRelLowerSet_faces hs).1.image _).mono Finset.subset_union_left,
      fun x hx y hy ↦ ?_⟩
    have hcross : ∀ u ∈ s, ∀ v ∈ s, (cayleyWordDist S (φhT u) (ψ 0 v) : ℝ) < T := fun u hu v hv ↦ by
      have h1 : (cayleyWordDist S (φhT u) (ψ 0 u) : ℝ) ≤ 18 * δ := by
        rw [hφhT_apply u]
        change (cayleyWordDist S (boundaryGeodesicRay hS hG (π u) (h u))
          (α u (stepLen 0 u)) : ℝ) ≤ 18 * δ
        rw [show stepLen 0 u = h u by dsimp only [stepLen]; rw [add_zero, min_eq_right (hh_le u)]]
        exact cayleyWordDist_ray_geodesicSeg_le hS hG hδ (hπ_gp u) (hα0 u) (hαEnd u) (hαd u)
          (hh_le u)
      have h2 : (cayleyWordDist S (ψ 0 u) (ψ 0 v) : ℝ) < t + 4 * δ :=
        hψ_pair 0 0 0 hs (Or.inl rfl) (Or.inl rfl) hu hv
      have htri := dist_triangle (φhT u) (ψ 0 u) (ψ 0 v)
      simp only [hS.wordMetricSpace_dist] at htri; dsimp only [T]; linarith
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have hlt : (cayleyWordDist S (φh u) (φh v) : ℝ) < t :=
        ((mem_ripsComplex_iff hS).mp (φh.map_face hs)).2 _ (Finset.mem_image_of_mem _ hu)
          _ (Finset.mem_image_of_mem _ hv)
      rw [hφhT_apply u, hφhT_apply v]
      change (cayleyWordDist S (φh u) (φh v) : ℝ) < T; dsimp only [T]; linarith
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact hcross u hu v hv
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      rw [hS.cayleyWordDist_comm]; exact hcross v hv u hu
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have hlt := hψ_pair 0 0 0 hs (Or.inl rfl) (Or.inl rfl) hu hv
      change (cayleyWordDist S (α u (stepLen 0 u)) (α v (stepLen 0 v)) : ℝ) < T
      dsimp only [T]; linarith
  refine Submodule.Quotient.induction_on _ y fun c ↦ ?_
  rw [forwardLinearMap_mk, backwardLinearMap_homologyClass,
    radialClassOfCycle_eq_of_admissibleHeight hS hG hδ ht_scale ha haδ R i
      (inferInstance : LinearOrder G) hK hπ_reg c.1 c.2 hh]
  change (Submodule.Quotient.mk _ : _ ⧸ _) = Submodule.Quotient.mk c; rw [Submodule.Quotient.eq]
  obtain ⟨w₂, hw₂⟩ := exists_boundary_eq_properMap_sub_of_telescoping hK hKT ψ hψ_p hψ_contig
    incl hincl_p hfin_prism hstab c.1 c.2
  let w₁ := properPrism φhT (ψ 0) hφhT_p (hψ_p 0) hcontig0 R (i + 1) c.1
  have hw₁ :=
    locallyFiniteBoundary_properPrism hK hKT φhT (ψ 0) hφhT_p (hψ_p 0) hcontig0 R i c.1 c.2
  have hwT : locallyFiniteBoundary hKT R (i + 1) (-(w₁ + w₂)) =
      LocallyFiniteChain.pushforward Function.injective_id
        (ripsScaleIncl_maps_faces hS ht hT htT) R (i + 1)
        (properMap φh hφh R (i + 1) c.1 - c.1) := by
    rw [map_neg, map_add, hw₁, hw₂, map_sub,
      ← properMap_eq_pushforward_of_injective incl Function.injective_id
        (ripsScaleIncl_maps_faces hS ht hT htT) R (i + 1),
      ← properMap_eq_pushforward_of_injective incl Function.injective_id
        (ripsScaleIncl_maps_faces hS ht hT htT) R (i + 1),
      ← properMap_comp incl φh hincl_p hφh R (i + 1) c.1]
    abel
  exact exists_ripsComplex_boundary_of_largerScale_boundary hS hδ ht_scale htT R (i + 1)
    (properMap φh hφh R (i + 1) c.1 - c.1) ⟨-(w₁ + w₂), hwT⟩

end LeftInverse

end DualityCore

end Internal

/-! ### 6. Main Theorem: Infinite-Group Bestvina--Mess Boundary Duality -/

section MainTheorem

/-- **Bestvina--Mess Boundary Steenrod Duality (Infinite Group Case)**: for any infinite
word-hyperbolic group `G` with finite symmetric generating set `S ∋ 1`, `δ`-hyperbolic word metric
`d_S`, Rips scale `t > 4δ + 4`, visual parameter `0 < a` with `2aδ ≤ log 2`, uniform continuity of
left `G`-translations on `(∂_∞(G, d_S), visualDist 1 a)`, commutative ring `R`, and degree `i`,
reduced Steenrod homology `H̃_i^{st}(∂_∞(G, d_S); R)` is `R[G]`-linearly isomorphic to locally
finite Rips homology `H_{i+1}^{LF}(P_t(G, S); R)`. -/
theorem nonempty_bestvinaLinearEquiv_of_infinite {G : Type u} [Group G] [Infinite G] {S : Set G}
    (hS : IsFiniteSymmGenSet S) (hG : TauCeti.IsWordHyperbolicGroup G)
    {δ t : ℝ} (hδ : @Metric.IsGromovHyperbolicWith δ G hS.wordMetricSpace.toPseudoMetricSpace)
    (ht_scale : 4 * δ + 4 < t) {a : ℝ} (ha : 0 < a) (haδ : 2 * a * δ ≤ Real.log 2)
    (hus : ∀ g : G,
      let _ : MetricSpace G := hS.wordMetricSpace
      let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
      let _ : MulAction G (Metric.GromovBoundary (1 : G)) :=
        @MulAction.instMulActionGromovBoundary G G _ hS.wordMetricSpace.toPseudoMetricSpace _
          hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) (1 : G)
      let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
      @UniformContinuous _ _ mVis.toUniformSpace mVis.toUniformSpace (g • ·))
    (R : Type v) [CommRing R] (i : ℕ) :
    let _ : MetricSpace G := hS.wordMetricSpace
    let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
    let _ : MulAction G (Metric.GromovBoundary (1 : G)) :=
      @MulAction.instMulActionGromovBoundary G G _ hS.wordMetricSpace.toPseudoMetricSpace _
        hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) (1 : G)
    let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
    let modBd : Module (MonoidAlgebra R G)
        (@Metric.ReducedSteenrodHomology.{u, v, u} (Metric.GromovBoundary (1 : G))
          mVis.toPseudoMetricSpace R _ i) :=
      @Metric.reducedSteenrodHomologyModuleOfUniformSMul.{u, v, u} G _
        (Metric.GromovBoundary (1 : G)) mVis.toPseudoMetricSpace _ hus R _ i
    let ht : 0 < t := pos_of_hyperbolic_scale hS hδ ht_scale
    let modRips : Module (MonoidAlgebra R G)
        (LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1)) :=
      locallyFiniteHomologyModuleMonoidAlgebra (ripsComplex_smul_mem hS t ht)
        (isLocallyFinite_ripsComplex hS t ht) R (i + 1)
    Nonempty (@LinearEquiv (MonoidAlgebra R G) (MonoidAlgebra R G) _ _ (RingHom.id _) (RingHom.id _)
      _ _ (@Metric.ReducedSteenrodHomology.{u, v, u} (Metric.GromovBoundary (1 : G))
        mVis.toPseudoMetricSpace R _ i)
      (LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1))
      _ _ modBd modRips) := by
  let _ : MetricSpace G := hS.wordMetricSpace
  let _ : Metric.IsGromovHyperbolic G := hG.isGromovHyperbolic hS
  let _ : MulAction G (Metric.GromovBoundary (1 : G)) :=
    @MulAction.instMulActionGromovBoundary G G _ hS.wordMetricSpace.toPseudoMetricSpace _
      hS.isIsometricSMul_wordMetricSpace (hG.isGromovHyperbolic hS) (1 : G)
  let mVis := Metric.metricSpaceOfVisualDist hδ (1 : G) ha haδ
  let ht : 0 < t := pos_of_hyperbolic_scale hS hδ ht_scale
  let modBd : Module (MonoidAlgebra R G)
      (@Metric.ReducedSteenrodHomology.{u, v, u} (Metric.GromovBoundary (1 : G))
        mVis.toPseudoMetricSpace R _ i) :=
    @Metric.reducedSteenrodHomologyModuleOfUniformSMul.{u, v, u} G _
      (Metric.GromovBoundary (1 : G)) mVis.toPseudoMetricSpace _ hus R _ i
  let modRips : Module (MonoidAlgebra R G)
      (LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1)) :=
    locallyFiniteHomologyModuleMonoidAlgebra (ripsComplex_smul_mem hS t ht)
      (isLocallyFinite_ripsComplex hS t ht) R (i + 1)
  let _ : LinearOrder G := PreAbstractSimplicialComplex.wellOrderLinearOrder G
  obtain ⟨π, hπ_gp, hπ_reg, hπ_eqv, _⟩ :=
    exists_radialBoundaryProj_of_infinite hS hG hδ ht ha haδ
  let Φ := forwardLinearMap hS hG hδ ht_scale ha haδ hπ_reg R i
  let Ψ := backwardLinearMap hS hG hδ ht_scale ha haδ R i
  let _ := modRips
  let _ := modBd
  have hΦ_smul : ∀ (m : MonoidAlgebra R G)
      (y : LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1)),
      Φ (m • y) = m • Φ y := by
    intro m y
    refine MonoidAlgebra.induction_linear m ?_ ?_ ?_
    · rw [zero_smul, map_zero, zero_smul]
    · intro a₁ a₂ h₁ h₂
      rw [add_smul, map_add, h₁, h₂, add_smul]
    · intro g r
      rw [locallyFiniteHomologyModuleMonoidAlgebra_single_smul,
        @Metric.reducedSteenrodHomologyModuleOfUniformSMul_single_smul.{u, v, u} G _
          (Metric.GromovBoundary (1 : G)) mVis.toPseudoMetricSpace _ hus R _ i,
        Φ.map_smul, forwardLinearMap_equivariant hS hG hδ ht_scale ha haδ hus hπ_reg hπ_eqv R i g y]
  let eΦ : @LinearEquiv (MonoidAlgebra R G) (MonoidAlgebra R G) _ _ (RingHom.id _) (RingHom.id _)
      _ _ (LocallyFiniteHomology (isLocallyFinite_ripsComplex hS t ht) R (i + 1))
      (@Metric.ReducedSteenrodHomology.{u, v, u} (Metric.GromovBoundary (1 : G))
        mVis.toPseudoMetricSpace R _ i) _ _ modRips modBd :=
    { toFun := Φ
      invFun := Ψ
      left_inv := backward_comp_forward hS hG hδ ht_scale ha haδ hπ_gp hπ_reg R i
      right_inv := forward_comp_backward hS hG hδ ht_scale ha haδ hπ_gp hπ_reg R i
      map_add' := Φ.map_add
      map_smul' := fun m y ↦ hΦ_smul m y }
  exact ⟨eΦ.symm⟩

end MainTheorem

end PaperLib.Group
