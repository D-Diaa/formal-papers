module

public import PaperLib.Geometry.StrebelDessinModuli.CriticalGraphIso
public import PaperLib.Geometry.StrebelDessinModuli.RibbonModuli.CanonicalModels
public import PaperLib.Geometry.StrebelDessinModuli.StrebelPredicate.ThreePole

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Sphere Critical Metric Ribbon Graph and Conjugation Mirror

This module defines the canonical critical metric ribbon graph assignment
`(sphereCriticalGraph, sphereCriticalLength)` for Strebel quadratic differentials on `OnePoint ℂ`
with at least three poles, and establishes conjuncts **(C1)** and **(C4)** of
`IsSphereStrebelRibbonCorrespondence`:

1. **Genus-`0` Euler characteristic and canonical assignment (C1)**:
   Using `QuadraticDifferential.degree_divisor_sphere` (`deg div(q) = -4`), every `CriticalAtlas`
   on `OnePoint ℂ` has Euler characteristic `2` and combinatorial genus `0`. Choosing a canonical
   `StrebelWitness` and `CriticalAtlas` on `V = q.zeroFinset` yields `sphereCriticalGraph` and
   `sphereCriticalLength` satisfying connectedness, `genus = 0`, positivity, vertex-degree
   identification `ord_z q + 2`, and face-perimeter identification `L(p)`.
2. **Complex conjugation and mirror reflection (C4)**:
   For any Strebel differential `q` on `(P, L)` over `OnePoint ℂ`, `q.conj` is Strebel on
   `(P.map sphereConj, L ∘ sphereConj)` via conjugated ring domains `sphereConj ⁻¹' W.U p` and
   conjugated flat charts. The conjugated critical atlas is canonically metric-isomorphic to the
   orientation-reversed mirror `(M q).mirror`.

## Main declarations

* `TauCeti.RiemannSurface.CriticalAtlas.eulerChar_eq_two`,
  `TauCeti.RiemannSurface.CriticalAtlas.genus_eq_zero`.
* `TauCeti.RiemannSurface.IsSphereStrebel`, `TauCeti.RiemannSurface.sphereCriticalGraph`,
  `TauCeti.RiemannSurface.sphereCriticalLength`,
  `TauCeti.RiemannSurface.sphereCriticalGraph_areMetricIso_atlas`,
  `TauCeti.RiemannSurface.sphereCriticalGraph_spec`.
* `TauCeti.RiemannSurface.QuadraticDifferential.IsStrebelOn.conj`,
  `TauCeti.RiemannSurface.sphereCriticalGraph_conj`.
-/

@[expose] public noncomputable section

open Filter Function IsManifold OnePoint Set Topology Metric
open scoped Manifold

namespace TauCeti.RiemannSurface

open AlgebraicGeometry WeilDivisor

/-! ### 1. Genus-0 Euler Characteristic for `CriticalAtlas` on `OnePoint ℂ` -/

section GenusZero

variable {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)}
  {L : OnePoint ℂ → ℝ} {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card}
  {W : StrebelWitness q P L} {V : Finset (OnePoint ℂ)} (A : CriticalAtlas hq hP W V)

/-- Every `CriticalAtlas` of a Strebel quadratic differential on `OnePoint ℂ` has Euler
characteristic `2`. -/
theorem CriticalAtlas.eulerChar_eq_two : A.toRibbonGraph.eulerChar = 2 := by
  classical
  have hm := hq.meromorphicAt
  have hnt := hq.order_ne_top
  have hPeq : q.poleFinset = P := hq.poleFinset_eq
  have hV : A.toRibbonGraph.vertexCount = V.card := by
    rw [PaperLib.RibbonGraph.vertexCount_def, Fintype.card_congr A.vertexEquiv, Fintype.card_coe]
  have hF : A.toRibbonGraph.faceCount = P.card := by
    rw [PaperLib.RibbonGraph.faceCount_def, Fintype.card_congr A.faceEquiv, Fintype.card_coe]
  have hdisj : Disjoint q.poleFinset q.zeroFinset := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    have h1 := (QuadraticDifferential.mem_poleFinset_iff hm hnt).mp hp1
    have h2 := (QuadraticDifferential.mem_zeroFinset_iff hm hnt).mp hp2
    exact not_lt.mpr h1.le h2
  have hunion : q.divisor.support = q.poleFinset ∪ q.zeroFinset := by
    ext x
    rw [Finset.mem_union, QuadraticDifferential.mem_poleFinset_iff hm hnt,
      QuadraticDifferential.mem_zeroFinset_iff hm hnt, Finsupp.mem_support_iff]
    have hcoeff : q.divisor x = (q.order x).untop₀ := QuadraticDifferential.coeff_divisor hm x
    have hcoe : ((q.order x).untop₀ : WithTop ℤ) = q.order x := WithTop.coe_untop₀_of_ne_top (hnt x)
    rw [hcoeff, ← hcoe]
    constructor
    · intro h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact Or.inl (WithTop.coe_lt_coe.mpr hlt)
      · exact Or.inr (WithTop.coe_lt_coe.mpr hgt)
    · rintro (hlt | hgt)
      · exact ne_of_lt (WithTop.coe_lt_coe.mp hlt)
      · exact ne_of_gt (WithTop.coe_lt_coe.mp hgt)
  have hdeg := QuadraticDifferential.degree_divisor_sphere hm hnt
  have hdeg_sum : WeilDivisor.degree q.divisor =
      ∑ x ∈ q.divisor.support, WeilDivisor.coeff q.divisor x := rfl
  rw [hdeg_sum, hunion, Finset.sum_union hdisj] at hdeg
  have hsumP : ∑ p ∈ q.poleFinset, WeilDivisor.coeff q.divisor p = -2 * (P.card : ℤ) := by
    have h2 : ∀ p ∈ q.poleFinset, WeilDivisor.coeff q.divisor p = -2 := fun p hp ↦ by
      rw [QuadraticDifferential.coeff_divisor hm,
        (hq.isStrebelRingPole (hPeq ▸ hp)).2.2.1]; rfl
    rw [Finset.sum_congr rfl h2, Finset.sum_const, hPeq, nsmul_eq_mul]; ring
  have hsumZ : ∑ x ∈ q.zeroFinset, WeilDivisor.coeff q.divisor x = 2 * (P.card : ℤ) - 4 := by
    omega
  have hsumV_Z : ∑ x ∈ V, ((q.order x).untop₀.toNat : ℤ) =
      ∑ x ∈ q.zeroFinset, WeilDivisor.coeff q.divisor x := by
    rw [← Finset.sum_subset A.hV_zero]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [QuadraticDifferential.coeff_divisor hm]
      have hxpos : (0 : WithTop ℤ) < q.order x :=
        (QuadraticDifferential.mem_zeroFinset_iff hm hnt).mp hx
      have hnn : (0 : ℤ) ≤ (q.order x).untop₀ := by
        have hcoe := WithTop.coe_untop₀_of_ne_top (hnt x)
        rw [← hcoe] at hxpos
        exact le_of_lt (WithTop.coe_lt_coe.mp hxpos)
      exact Int.toNat_of_nonneg hnn
    · intro x hxV hxnotZ
      have hxnotP : x ∉ P := W.notMem_poles_of_mem_criticalSet (A.hV_crit hxV)
      have hxhol : q.HolomorphicAt x := hq.holomorphicAt_of_notMem hxnotP
      have hnn : (0 : WithTop ℤ) ≤ q.order x := by
        rw [QuadraticDifferential.order_def]; exact hxhol.meromorphicOrderAt_nonneg
      have hle : ¬ ((0 : WithTop ℤ) < q.order x) := fun hgt ↦
        hxnotZ ((QuadraticDifferential.mem_zeroFinset_iff hm hnt).mpr hgt)
      have hzero : q.order x = 0 := le_antisymm (not_lt.mp hle) hnn
      simp [hzero]
  have hcardD : Fintype.card A.toRibbonGraph.D = ∑ x ∈ V, ((q.order x).untop₀.toNat + 2) := by
    change Fintype.card A.Dart = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    simp only [CriticalAtlas.deg_def, CriticalAtlas.ord_def]
    exact Finset.sum_coe_sort V fun x ↦ (q.order x).untop₀.toNat + 2
  have h2E : 2 * (A.toRibbonGraph.edgeCount : ℤ) =
      (2 * (P.card : ℤ) - 4) + 2 * (V.card : ℤ) := by
    have h2E_nat : 2 * A.toRibbonGraph.edgeCount = Fintype.card A.toRibbonGraph.D :=
      A.toRibbonGraph.two_mul_edgeCount
    have hcast : (2 * A.toRibbonGraph.edgeCount : ℤ) =
        ∑ x ∈ V, (((q.order x).untop₀.toNat : ℤ) + 2) := by
      exact_mod_cast (h2E_nat.trans hcardD)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hsumV_Z, hsumZ] at hcast
    linarith
  rw [PaperLib.RibbonGraph.eulerChar_def, hV, hF]
  omega

/-- Every `CriticalAtlas` of a Strebel quadratic differential on `OnePoint ℂ` has genus `0`. -/
theorem CriticalAtlas.genus_eq_zero : A.toRibbonGraph.genus = 0 := by
  rw [PaperLib.RibbonGraph.genus_def, A.eulerChar_eq_two]; rfl

end GenusZero

/-! ### 2. Canonical Sphere Critical Metric Ribbon Graph Assignment and (C1) -/

section CanonicalAssignment

/-- Predicate stating that `q` is a Strebel quadratic differential on `OnePoint ℂ` with at least
`3` poles. -/
def IsSphereStrebel (q : QuadraticDifferential (OnePoint ℂ)) : Prop :=
  ∃ (P : Finset (OnePoint ℂ)) (L : OnePoint ℂ → ℝ), 3 ≤ P.card ∧ q.IsStrebelOn P L

/-- Definitional characterization of `IsSphereStrebel`. -/
@[simp]
theorem isSphereStrebel_iff (q : QuadraticDifferential (OnePoint ℂ)) :
    IsSphereStrebel q ↔
      ∃ (P : Finset (OnePoint ℂ)) (L : OnePoint ℂ → ℝ), 3 ≤ P.card ∧ q.IsStrebelOn P L :=
  Iff.rfl

/-- Canonical `CriticalAtlas` chosen on `V = q.zeroFinset` for `q` satisfying
`IsSphereStrebel q`. -/
def canonicalSphereAtlas {q : QuadraticDifferential (OnePoint ℂ)} (h : IsSphereStrebel q) :
    CriticalAtlas h.choose_spec.choose_spec.2 h.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.2.nonempty_witness.some q.zeroFinset :=
  let hq := h.choose_spec.choose_spec.2
  let hP := h.choose_spec.choose_spec.1
  let W := hq.nonempty_witness.some
  have hcrit : (q.zeroFinset : Set (OnePoint ℂ)) ⊆ W.criticalSet := fun _ hz ↦
    W.zero_mem_criticalSet hq
      ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mp hz)
  (CriticalAtlas.nonempty hq hP W (Finset.Subset.refl _) hcrit).some

/-- Canonical `(graph, length)` sigma pair assigned to a quadratic differential on `OnePoint ℂ`. -/
def sphereCriticalPair (q : QuadraticDifferential (OnePoint ℂ)) :
    Σ G : PaperLib.RibbonGraph.{0}, G.Edge → ℝ := by
  classical
  exact if h : IsSphereStrebel q then
    ⟨(canonicalSphereAtlas h).toRibbonGraph, (canonicalSphereAtlas h).edgeLen⟩
  else ⟨fourBananaRibbonGraph, fun _ ↦ 1⟩

/-- Canonical critical ribbon graph assigned to a quadratic differential on `OnePoint ℂ`
(defaulting to `fourBananaRibbonGraph` outside the Strebel locus). -/
def sphereCriticalGraph (q : QuadraticDifferential (OnePoint ℂ)) : PaperLib.RibbonGraph.{0} :=
  (sphereCriticalPair q).1

/-- Canonical critical edge-length metric assigned to `sphereCriticalGraph q`. -/
def sphereCriticalLength (q : QuadraticDifferential (OnePoint ℂ)) :
    (sphereCriticalGraph q).Edge → ℝ :=
  (sphereCriticalPair q).2

/-- For any Strebel witness `W` and `CriticalAtlas A` on `q.zeroFinset`, the canonical critical
metric ribbon graph `(sphereCriticalGraph q, sphereCriticalLength q)` is metric-isomorphic to
`(A.toRibbonGraph, A.edgeLen)`. -/
theorem sphereCriticalGraph_areMetricIso_atlas
    {q : QuadraticDifferential (OnePoint ℂ)} {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ}
    {hq : q.IsStrebelOn P L} {hP : 3 ≤ P.card} {W : StrebelWitness q P L}
    (A : CriticalAtlas hq hP W q.zeroFinset) :
    PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q) (sphereCriticalLength q)
      A.toRibbonGraph A.edgeLen := by
  classical
  have h : IsSphereStrebel q := ⟨P, L, hP, hq⟩
  have hmet_eq : PaperLib.RibbonGraph.AreMetricIso
      (sphereCriticalGraph q) (sphereCriticalLength q)
      (canonicalSphereAtlas h).toRibbonGraph (canonicalSphereAtlas h).edgeLen := by
    have hpair : sphereCriticalPair q =
        ⟨(canonicalSphereAtlas h).toRibbonGraph, (canonicalSphereAtlas h).edgeLen⟩ := by
      dsimp only [sphereCriticalPair]
      simp only [h, ↓reduceDIte]
    change PaperLib.RibbonGraph.AreMetricIso (sphereCriticalPair q).1 (sphereCriticalPair q).2
      (canonicalSphereAtlas h).toRibbonGraph (canonicalSphereAtlas h).edgeLen
    rw [hpair]
    exact PaperLib.RibbonGraph.AreMetricIso.refl _ _
  exact hmet_eq.trans ((canonicalSphereAtlas h).areMetricIso_of_isStrebelOn A)

/-- **Conjunct (C1)** of `IsSphereStrebelRibbonCorrespondence`: topological, metric, vertex-degree,
and face-perimeter invariants of `(sphereCriticalGraph q, sphereCriticalLength q)`. -/
theorem sphereCriticalGraph_spec (q : QuadraticDifferential (OnePoint ℂ))
    (P : Finset (OnePoint ℂ)) (L : OnePoint ℂ → ℝ)
    (hP : 3 ≤ P.card) (hq : q.IsStrebelOn P L) :
    (sphereCriticalGraph q).IsConnected ∧
      (sphereCriticalGraph q).genus = 0 ∧
      (sphereCriticalGraph q).IsMetric (sphereCriticalLength q) ∧
      (∃ vZero : (sphereCriticalGraph q).Vertex ≃ {z : OnePoint ℂ // z ∈ q.zeroFinset},
        ∀ v : (sphereCriticalGraph q).Vertex,
          ((sphereCriticalGraph q).vertexDegree v : WithTop ℤ) = q.order (vZero v).1 + 2) ∧
      (∃ fPole : (sphereCriticalGraph q).Face ≃ {p : OnePoint ℂ // p ∈ P},
        ∀ f : (sphereCriticalGraph q).Face,
          (sphereCriticalGraph q).facePerimeterLinearMap (sphereCriticalLength q) f =
            L (fPole f).1) := by
  let W : StrebelWitness q P L := hq.nonempty_witness.some
  have hcrit : (q.zeroFinset : Set (OnePoint ℂ)) ⊆ W.criticalSet := fun _ hz ↦
    W.zero_mem_criticalSet hq
      ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mp hz)
  let A : CriticalAtlas hq hP W q.zeroFinset :=
    (CriticalAtlas.nonempty hq hP W (Finset.Subset.refl _) hcrit).some
  obtain ⟨φ, hφ⟩ :=
    (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp (sphereCriticalGraph_areMetricIso_atlas A)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (PaperLib.RibbonGraph.Iso.isConnected_iff φ).mpr A.isConnected
  · rw [φ.genus_eq]; exact A.genus_eq_zero
  · rw [PaperLib.RibbonGraph.isMetric_iff]
    intro ed
    rw [← (PaperLib.RibbonGraph.Iso.isMetricIso_iff _ _ _).mp hφ ed]
    exact (PaperLib.RibbonGraph.isMetric_iff _ _).mp A.isMetric_edgeLen _
  · refine ⟨φ.vertexEquiv.trans A.vertexEquiv, fun v ↦ ?_⟩
    rw [← φ.vertexDegree_eq v]
    exact A.vertexDegree_eq_order_add_two (φ.vertexEquiv v)
  · refine ⟨φ.faceEquiv.trans A.faceEquiv, fun f ↦ ?_⟩
    rw [← hφ.facePerimeterLinearMap_eq f]
    exact A.facePerimeter_eq_L_faceEquiv (φ.faceEquiv f)

end CanonicalAssignment

/-! ### 3. Complex Conjugation and Mirror Reflection (C4) -/

section ConjugationMirror

private theorem tendsto_conj_nhdsNE' (w₀ : ℂ) :
    Tendsto (starRingEnd ℂ) (𝓝[≠] w₀) (𝓝[≠] (starRingEnd ℂ w₀)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hz ↦ by
      simpa [mem_compl_iff, mem_singleton_iff] using (starRingEnd ℂ).injective.ne hz)

private theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {w₀ d : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ w₀)) :
    HasDerivAt (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ d) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hf ⊢
  refine ((Complex.continuous_conj.continuousAt.tendsto.comp
    (hf.comp (tendsto_conj_nhdsNE' w₀)))).congr fun z ↦ ?_
  simp [slope_def_field, map_div₀, map_sub]

private theorem differentiableAt_conj_comp_conj {f : ℂ → ℂ} {w₀ : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ w₀)) :
    DifferentiableAt ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) w₀ :=
  (hasDerivAt_conj_comp_conj hf.hasDerivAt).differentiableAt

private theorem deriv_conj_comp_conj {f : ℂ → ℂ} {w₀ : ℂ}
    (hf : DifferentiableAt ℂ f (starRingEnd ℂ w₀)) :
    deriv (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) w₀ =
      starRingEnd ℂ (deriv f (starRingEnd ℂ w₀)) :=
  (hasDerivAt_conj_comp_conj hf.hasDerivAt).deriv

private theorem analyticAt_conj_comp_conj' {f : ℂ → ℂ} {w₀ : ℂ}
    (hf : AnalyticAt ℂ f (starRingEnd ℂ w₀)) :
    AnalyticAt ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) w₀ := by
  obtain ⟨U, hU, hUo, hwU⟩ := _root_.mem_nhds_iff.mp hf.eventually_analyticAt
  refine DifferentiableOn.analyticAt (s := (starRingEnd ℂ) ⁻¹' U) (fun w hw ↦ ?_)
    ((hUo.preimage Complex.continuous_conj).mem_nhds hwU)
  exact (differentiableAt_conj_comp_conj (hU hw).differentiableAt).differentiableWithinAt

private theorem invChart_sphereConj {x : OnePoint ℂ} (hx : x ∈ invChart.source) :
    invChart (sphereConj x) = starRingEnd ℂ (invChart x) := by
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    simp [OnePoint.invChart_coe]

private theorem affineChart_sphereConj {x : OnePoint ℂ} (hx : x ∈ affineChart.source) :
    affineChart (sphereConj x) = starRingEnd ℂ (affineChart x) := by
  induction x using OnePoint.rec with
  | infty => simp at hx
  | coe z => simp

private theorem sphereConj_mem_invChart_source {x : OnePoint ℂ} :
    sphereConj x ∈ invChart.source ↔ x ∈ invChart.source := by
  induction x using OnePoint.rec <;> simp

private theorem sphereConj_mem_affineChart_source {x : OnePoint ℂ} :
    sphereConj x ∈ affineChart.source ↔ x ∈ affineChart.source := by
  induction x using OnePoint.rec <;> simp

private theorem mdifferentiableAt_sphereConj_comp {f : ℂ → OnePoint ℂ} {w₀ : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (starRingEnd ℂ w₀)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ sphereConj (f (starRingEnd ℂ w))) w₀ := by
  set y₀ : OnePoint ℂ := f (starRingEnd ℂ w₀) with hy₀
  induction hy : y₀ using OnePoint.rec with
  | infty =>
    have hcont : ContinuousAt f (starRingEnd ℂ w₀) := hf.continuousAt
    have hsrc0 : f (starRingEnd ℂ w₀) ∈ invChart.source := by rw [← hy₀, hy]; simp
    have hdiff_c : DifferentiableAt ℂ (invChart ∘ f) (starRingEnd ℂ w₀) := by
      have hmd := (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := invChart)
        (Or.inr rfl) hsrc0).comp (starRingEnd ℂ w₀) hf
      exact hmd.differentiableAt
    have hdiff_conj := differentiableAt_conj_comp_conj hdiff_c
    have hsrc : ∀ᶠ w in 𝓝 w₀, f (starRingEnd ℂ w) ∈ invChart.source :=
      (Complex.continuous_conj.continuousAt.tendsto).eventually
        (hcont.eventually (invChart.open_source.mem_nhds hsrc0))
    have hcomp_eq : (fun w ↦ sphereConj (f (starRingEnd ℂ w))) =ᶠ[𝓝 w₀]
        fun w ↦ invChart.symm (starRingEnd ℂ (invChart (f (starRingEnd ℂ w)))) := by
      filter_upwards [hsrc] with w hw
      rw [← invChart_sphereConj hw,
        invChart.left_inv (sphereConj_mem_invChart_source.mpr hw)]
    have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) invChart.symm
        (starRingEnd ℂ (invChart (f (starRingEnd ℂ w₀)))) :=
      OnePoint.contMDiff_invChart_symm.mdifferentiable (by simp) _
    exact (hsymm.comp w₀ hdiff_conj.mdifferentiableAt).congr_of_eventuallyEq hcomp_eq
  | coe z₀ =>
    have hcont : ContinuousAt f (starRingEnd ℂ w₀) := hf.continuousAt
    have hsrc0 : f (starRingEnd ℂ w₀) ∈ affineChart.source := by rw [← hy₀, hy]; simp
    have hdiff_c : DifferentiableAt ℂ (affineChart ∘ f) (starRingEnd ℂ w₀) := by
      have hmd := (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := affineChart)
        (Or.inl rfl) hsrc0).comp (starRingEnd ℂ w₀) hf
      exact hmd.differentiableAt
    have hdiff_conj := differentiableAt_conj_comp_conj hdiff_c
    have hsrc : ∀ᶠ w in 𝓝 w₀, f (starRingEnd ℂ w) ∈ affineChart.source :=
      (Complex.continuous_conj.continuousAt.tendsto).eventually
        (hcont.eventually (affineChart.open_source.mem_nhds hsrc0))
    have hcomp_eq : (fun w ↦ sphereConj (f (starRingEnd ℂ w))) =ᶠ[𝓝 w₀]
        fun w ↦ affineChart.symm (starRingEnd ℂ (affineChart (f (starRingEnd ℂ w)))) := by
      filter_upwards [hsrc] with w hw
      rw [← affineChart_sphereConj hw,
        affineChart.left_inv (sphereConj_mem_affineChart_source.mpr hw)]
    have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) affineChart.symm
        (starRingEnd ℂ (affineChart (f (starRingEnd ℂ w₀)))) :=
      mdifferentiableAt_symm_of_mem_maximalAtlas affineChart_mem_maxAtlas (by simp)
    exact (hsymm.comp w₀ hdiff_conj.mdifferentiableAt).congr_of_eventuallyEq hcomp_eq

private theorem mdifferentiableAt_conj_comp_sphereConj {g : OnePoint ℂ → ℂ} {x₀ : OnePoint ℂ}
    (hg : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (sphereConj x₀)) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x ↦ starRingEnd ℂ (g (sphereConj x))) x₀ := by
  induction x₀ using OnePoint.rec with
  | infty =>
    have hg0 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (invChart.symm (0 : ℂ)) := by simpa using hg
    have hdiff_c : DifferentiableAt ℂ (g ∘ invChart.symm) (starRingEnd ℂ (0 : ℂ)) := by
      simp only [map_zero]
      exact (hg0.comp (0 : ℂ) (OnePoint.contMDiff_invChart_symm.mdifferentiable
        (by simp) 0)).differentiableAt
    have hdiff_conj := differentiableAt_conj_comp_conj hdiff_c
    have hinv_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (invChart : OnePoint ℂ → ℂ) (∞ : OnePoint ℂ) :=
      mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := invChart) (Or.inr rfl) (by simp)
    have hcomp_eq : (fun x ↦ starRingEnd ℂ (g (sphereConj x))) =ᶠ[𝓝 (∞ : OnePoint ℂ)]
        fun x ↦ starRingEnd ℂ (g (invChart.symm (starRingEnd ℂ (invChart x)))) := by
      filter_upwards [invChart.open_source.mem_nhds (by simp : (∞ : OnePoint ℂ) ∈ invChart.source)]
        with x hx
      rw [← invChart_sphereConj hx,
        invChart.left_inv (sphereConj_mem_invChart_source.mpr hx)]
    have hmd_conj : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun z ↦ starRingEnd ℂ ((g ∘ invChart.symm) (starRingEnd ℂ z)))
        (invChart (∞ : OnePoint ℂ)) := by
      simpa [OnePoint.invChart_infty] using hdiff_conj.mdifferentiableAt
    exact (hmd_conj.comp (∞ : OnePoint ℂ) hinv_md).congr_of_eventuallyEq hcomp_eq
  | coe z₀ =>
    have hgz : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (affineChart.symm (starRingEnd ℂ z₀)) := by
      simpa using hg
    have hdiff_c : DifferentiableAt ℂ (g ∘ affineChart.symm) (starRingEnd ℂ z₀) :=
      (hgz.comp (starRingEnd ℂ z₀)
        (mdifferentiableAt_symm_of_mem_maximalAtlas affineChart_mem_maxAtlas
          (by simp))).differentiableAt
    have hdiff_conj := differentiableAt_conj_comp_conj hdiff_c
    have haff_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (affineChart : OnePoint ℂ → ℂ)
        (z₀ : OnePoint ℂ) :=
      mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := affineChart) (Or.inl rfl) (by simp)
    have hcomp_eq : (fun x ↦ starRingEnd ℂ (g (sphereConj x))) =ᶠ[𝓝 (z₀ : OnePoint ℂ)]
        fun x ↦ starRingEnd ℂ (g (affineChart.symm (starRingEnd ℂ (affineChart x)))) := by
      filter_upwards [affineChart.open_source.mem_nhds
        (by simp : (z₀ : OnePoint ℂ) ∈ affineChart.source)] with x hx
      rw [← affineChart_sphereConj hx,
        affineChart.left_inv (sphereConj_mem_affineChart_source.mpr hx)]
    have hmd_conj : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun z ↦ starRingEnd ℂ ((g ∘ affineChart.symm) (starRingEnd ℂ z)))
        (affineChart (z₀ : OnePoint ℂ)) := by
      simpa [OnePoint.affineChart_coe] using hdiff_conj.mdifferentiableAt
    exact (hmd_conj.comp (z₀ : OnePoint ℂ) haff_md).congr_of_eventuallyEq hcomp_eq

private theorem refl_mem_maximalAtlas_complex :
    OpenPartialHomeomorph.refl ℂ ∈ maximalAtlas 𝓘(ℂ) 1 ℂ :=
  IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) (0 : ℂ)

private theorem coeff_pullback_symm_refl {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (q : QuadraticDifferential X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 X)
    {w : ℂ} (hw : w ∈ e.target) :
    (q.pullback e.symm).coeff (OpenPartialHomeomorph.refl ℂ) w = q.coeff e w := by
  have h1 := q.coeff_pullback (φ := e.symm) (x := w)
    (e := OpenPartialHomeomorph.refl ℂ) (d := e)
    refl_mem_maximalAtlas_complex he (by simp) (e.map_target hw)
    (mdifferentiableAt_symm_of_mem_maximalAtlas he hw)
  simp only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    id_eq, Function.comp_id, e.right_inv hw] at h1
  have hev : (e ∘ e.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [e.open_target.mem_nhds hw] with u hu
    exact e.right_inv hu
  rw [h1, hev.deriv_eq, deriv_id', one_pow, mul_one]

private theorem coeff_pullback_sphereConj_comp (q : QuadraticDifferential (OnePoint ℂ))
    {f : ℂ → OnePoint ℂ} {w₀ : ℂ}
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (starRingEnd ℂ w₀)) :
    (q.conj.pullback (fun w ↦ sphereConj (f (starRingEnd ℂ w)))).coeff
        (OpenPartialHomeomorph.refl ℂ) w₀ =
      starRingEnd ℂ ((q.pullback f).coeff (OpenPartialHomeomorph.refl ℂ) (starRingEnd ℂ w₀)) := by
  let f' : ℂ → OnePoint ℂ := fun w ↦ sphereConj (f (starRingEnd ℂ w))
  have hf' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f' w₀ := mdifferentiableAt_sphereConj_comp hf
  have hcont : ContinuousAt f (starRingEnd ℂ w₀) := hf.continuousAt
  set y₀ : OnePoint ℂ := f (starRingEnd ℂ w₀) with hy₀
  induction hy : y₀ using OnePoint.rec with
  | infty =>
    have hsrc0 : f (starRingEnd ℂ w₀) ∈ invChart.source := by rw [← hy₀, hy]; simp
    have hsrc0' : f' w₀ ∈ invChart.source := sphereConj_mem_invChart_source.mpr hsrc0
    have h1 := q.conj.coeff_pullback (e := OpenPartialHomeomorph.refl ℂ) (d := invChart)
      refl_mem_maximalAtlas_complex invChart_mem_maxAtlas (by simp) hsrc0' hf'
    have h2 := q.coeff_pullback (e := OpenPartialHomeomorph.refl ℂ) (d := invChart)
      refl_mem_maximalAtlas_complex invChart_mem_maxAtlas (by simp) hsrc0 hf
    simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      id_eq, Function.comp_id] at h1 h2
    have hsrc : ∀ᶠ w in 𝓝 w₀, f (starRingEnd ℂ w) ∈ invChart.source :=
      (Complex.continuous_conj.continuousAt.tendsto).eventually
        (hcont.eventually (invChart.open_source.mem_nhds hsrc0))
    have hev : (invChart ∘ f') =ᶠ[𝓝 w₀]
        fun w ↦ starRingEnd ℂ ((invChart ∘ f) (starRingEnd ℂ w)) := by
      filter_upwards [hsrc] with w hw
      exact invChart_sphereConj hw
    have hdiff_c : DifferentiableAt ℂ (invChart ∘ f) (starRingEnd ℂ w₀) :=
      ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := invChart)
        (Or.inr rfl) hsrc0).comp (starRingEnd ℂ w₀) hf).differentiableAt
    have hder : deriv (invChart ∘ f') w₀ =
        starRingEnd ℂ (deriv (invChart ∘ f) (starRingEnd ℂ w₀)) := by
      rw [hev.deriv_eq, deriv_conj_comp_conj hdiff_c]
    change (q.conj.pullback f').coeff (OpenPartialHomeomorph.refl ℂ) w₀ = _
    rw [h1, h2, hder]
    have hfc : invChart (f' w₀) = starRingEnd ℂ (invChart (f (starRingEnd ℂ w₀))) :=
      invChart_sphereConj hsrc0
    rw [hfc, q.coeff_conj_invChart, map_mul, map_pow]
    simp
  | coe z₀ =>
    have hsrc0 : f (starRingEnd ℂ w₀) ∈ affineChart.source := by rw [← hy₀, hy]; simp
    have hsrc0' : f' w₀ ∈ affineChart.source := sphereConj_mem_affineChart_source.mpr hsrc0
    have h1 := q.conj.coeff_pullback (e := OpenPartialHomeomorph.refl ℂ) (d := affineChart)
      refl_mem_maximalAtlas_complex affineChart_mem_maxAtlas (by simp) hsrc0' hf'
    have h2 := q.coeff_pullback (e := OpenPartialHomeomorph.refl ℂ) (d := affineChart)
      refl_mem_maximalAtlas_complex affineChart_mem_maxAtlas (by simp) hsrc0 hf
    simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
      id_eq, Function.comp_id] at h1 h2
    have hsrc : ∀ᶠ w in 𝓝 w₀, f (starRingEnd ℂ w) ∈ affineChart.source :=
      (Complex.continuous_conj.continuousAt.tendsto).eventually
        (hcont.eventually (affineChart.open_source.mem_nhds hsrc0))
    have hev : (affineChart ∘ f') =ᶠ[𝓝 w₀]
        fun w ↦ starRingEnd ℂ ((affineChart ∘ f) (starRingEnd ℂ w)) := by
      filter_upwards [hsrc] with w hw
      exact affineChart_sphereConj hw
    have hdiff_c : DifferentiableAt ℂ (affineChart ∘ f) (starRingEnd ℂ w₀) :=
      ((mdifferentiableAt_atlas (I := 𝓘(ℂ)) (e := affineChart)
        (Or.inl rfl) hsrc0).comp (starRingEnd ℂ w₀) hf).differentiableAt
    have hder : deriv (affineChart ∘ f') w₀ =
        starRingEnd ℂ (deriv (affineChart ∘ f) (starRingEnd ℂ w₀)) := by
      rw [hev.deriv_eq, deriv_conj_comp_conj hdiff_c]
    change (q.conj.pullback f').coeff (OpenPartialHomeomorph.refl ℂ) w₀ = _
    rw [h1, h2, hder]
    have hfc : affineChart (f' w₀) = starRingEnd ℂ (affineChart (f (starRingEnd ℂ w₀))) :=
      affineChart_sphereConj hsrc0
    rw [hfc, q.coeff_conj_affineChart, map_mul, map_pow]
    simp

/-- Complex conjugation of a holomorphic chart `e ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ)` yields a
holomorphic chart `conjChart e ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ)`. -/
private def conjChart (e : OpenPartialHomeomorph (OnePoint ℂ) ℂ) :
    OpenPartialHomeomorph (OnePoint ℂ) ℂ where
  toFun x := starRingEnd ℂ (e (sphereConj x))
  invFun w := sphereConj (e.symm (starRingEnd ℂ w))
  source := sphereConj ⁻¹' e.source
  target := (starRingEnd ℂ) ⁻¹' e.target
  map_source' x hx := by simp [e.map_source hx]
  map_target' w hw := by simp [e.map_target hw]
  left_inv' x hx := by simp [e.left_inv hx]
  right_inv' w hw := by simp [e.right_inv hw]
  open_source := e.open_source.preimage sphereConj.continuous
  open_target := e.open_target.preimage Complex.continuous_conj
  continuousOn_toFun :=
    (Complex.continuous_conj.comp_continuousOn
      (e.continuousOn.comp sphereConj.continuous.continuousOn (mapsTo_preimage _ _)))
  continuousOn_invFun :=
    (sphereConj.continuous.comp_continuousOn
      (e.continuousOn_symm.comp Complex.continuous_conj.continuousOn (mapsTo_preimage _ _)))

private theorem conjChart_mem_maximalAtlas {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ)) :
    conjChart e ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) := by
  refine mem_maximalAtlas_one_of_mdifferentiableOn (fun x hx ↦ ?_) (fun w hw ↦ ?_)
  · exact (mdifferentiableAt_conj_comp_sphereConj
      (mdifferentiableAt_of_mem_maximalAtlas he hx)).mdifferentiableWithinAt
  · exact (mdifferentiableAt_sphereConj_comp
      (mdifferentiableAt_symm_of_mem_maximalAtlas he hw)).mdifferentiableWithinAt

private theorem coeff_conj_conjChart (q : QuadraticDifferential (OnePoint ℂ))
    {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ} (he : e ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ))
    {w : ℂ} (hw : starRingEnd ℂ w ∈ e.target) :
    q.conj.coeff (conjChart e) w = starRingEnd ℂ (q.coeff e (starRingEnd ℂ w)) := by
  have h1 := coeff_pullback_sphereConj_comp q (f := e.symm) (w₀ := w)
    (mdifferentiableAt_symm_of_mem_maximalAtlas he hw)
  rw [← coeff_pullback_symm_refl q.conj (conjChart_mem_maximalAtlas he) hw,
    ← coeff_pullback_symm_refl q he hw]
  exact h1

private theorem QuadraticDifferential.holomorphicAt_conj
    {q : QuadraticDifferential (OnePoint ℂ)} {x : OnePoint ℂ}
    (hq : q.HolomorphicAt (sphereConj x)) : q.conj.HolomorphicAt x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
      show q.conj.coeff invChart = fun w ↦ starRingEnd ℂ (q.coeff invChart (starRingEnd ℂ w)) from
        funext q.coeff_conj_invChart]
    exact analyticAt_conj_comp_conj' (by simpa [QuadraticDifferential.holomorphicAt_def] using hq)
  | coe z =>
    rw [QuadraticDifferential.holomorphicAt_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      show q.conj.coeff affineChart =
        fun w ↦ starRingEnd ℂ (q.coeff affineChart (starRingEnd ℂ w)) from
        funext q.coeff_conj_affineChart]
    exact analyticAt_conj_comp_conj' (by simpa [QuadraticDifferential.holomorphicAt_def] using hq)

/-- **Conjugation preserves the Strebel property** on `OnePoint ℂ`: if `q` is Strebel on `(P, L)`,
then `q.conj` is Strebel on `(P.map sphereConj, L ∘ sphereConj)`. -/
theorem QuadraticDifferential.IsStrebelOn.conj {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (hq : q.IsStrebelOn P L) :
    q.conj.IsStrebelOn (P.map sphereConj.toEquiv.toEmbedding) (L ∘ sphereConj) := by
  let P' := P.map sphereConj.toEquiv.toEmbedding
  let W : StrebelWitness q P L := hq.nonempty_witness.some
  let pOf : P' → P := fun p' ↦ ⟨sphereConj p'.1, by
    obtain ⟨p, hpP, hpp'⟩ := Finset.mem_map.mp p'.2
    have heq : sphereConj p'.1 = p := by rw [← hpp']; simp
    rwa [heq]⟩
  let U' : P' → Set (OnePoint ℂ) := fun p' ↦ sphereConj ⁻¹' (W.U (pOf p'))
  let φ' : P' → ℂ → OnePoint ℂ := fun p' w ↦ sphereConj (W.φ (pOf p') (starRingEnd ℂ w))
  let ψ' : P' → OnePoint ℂ → ℂ := fun p' x ↦ starRingEnd ℂ (W.ψ (pOf p') (sphereConj x))
  have hmem_ball : ∀ {w : ℂ}, starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 ↔
      w ∈ Metric.ball (0 : ℂ) 1 := fun {w} ↦ by simp [Metric.mem_ball]
  have hU_open : ∀ p' : P', IsOpen (U' p') ∧ p'.1 ∈ U' p' := fun p' ↦
    ⟨(W.isOpen_U (pOf p')).preimage sphereConj.continuous, W.mem_U (pOf p')⟩
  have hdisj : Pairwise fun p₁ p₂ : P' ↦ Disjoint (U' p₁) (U' p₂) := by
    intro p₁ p₂ hne
    have hne' : pOf p₁ ≠ pOf p₂ := fun h ↦ hne <| Subtype.ext <| by
      have := congrArg (fun u : P ↦ sphereConj u.1) h
      simpa [pOf] using this
    exact (W.pairwise_disjoint hne').preimage sphereConj
  have hdense : Dense (⋃ p' : P', U' p') := by
    have hunion : (⋃ p' : P', U' p') = sphereConj ⁻¹' (⋃ p : P, W.U p) := by
      ext x; simp only [mem_iUnion, mem_preimage, U']
      constructor
      · rintro ⟨p', hx⟩; exact ⟨pOf p', hx⟩
      · rintro ⟨p, hx⟩
        refine ⟨⟨sphereConj p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩, ?_⟩
        simpa [pOf] using hx
    rw [hunion]
    rw [dense_iff_inter_open]
    intro U hUo ⟨x₀, hx₀⟩
    obtain ⟨y, hyU, hy⟩ := W.dense_iUnion.inter_open_nonempty (sphereConj '' U)
      (sphereConj.isOpenMap U hUo) ⟨sphereConj x₀, mem_image_of_mem sphereConj hx₀⟩
    obtain ⟨x, hxU, rfl⟩ := hyU
    exact ⟨x, hxU, hy⟩
  have hchart : ∀ p' : P',
      MapsTo (φ' p') (Metric.ball 0 1) (U' p') ∧
      MapsTo (ψ' p') (U' p') (Metric.ball 0 1) ∧
      LeftInvOn (ψ' p') (φ' p') (Metric.ball 0 1) ∧
      RightInvOn (ψ' p') (φ' p') (U' p') ∧
      φ' p' 0 = p'.1 ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (φ' p') (Metric.ball 0 1) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ' p') (U' p') ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
        (q.conj.pullback (φ' p')).coeff (OpenPartialHomeomorph.refl ℂ) z =
          -((((L ∘ sphereConj) p'.1 : ℂ) / (2 * Real.pi)) ^ 2) / z ^ 2 := by
    intro p'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw; change sphereConj (φ' p' w) ∈ W.U (pOf p')
      simpa [φ'] using W.mapsTo_φ (pOf p') (hmem_ball.mpr hw)
    · intro x hx; exact hmem_ball.mp (by simpa [ψ'] using W.mapsTo_ψ (pOf p') hx)
    · intro w hw
      simp only [ψ', φ', sphereConj_sphereConj, W.leftInvOn (pOf p') (hmem_ball.mpr hw),
        Complex.conj_conj]
    · intro x hx
      simp only [φ', ψ', Complex.conj_conj, W.rightInvOn (pOf p') hx, sphereConj_sphereConj]
    · simp [φ', W.φ_zero, pOf]
    · intro w hw
      have hmd := (W.mdiff_φ (pOf p') (starRingEnd ℂ w) (hmem_ball.mpr hw)).mdifferentiableAt
        (Metric.isOpen_ball.mem_nhds (hmem_ball.mpr hw))
      exact (mdifferentiableAt_sphereConj_comp hmd).mdifferentiableWithinAt
    · intro x hx
      have hmd := (W.mdiff_ψ (pOf p') (sphereConj x) hx).mdifferentiableAt
        ((W.isOpen_U (pOf p')).mem_nhds hx)
      exact (mdifferentiableAt_conj_comp_sphereConj hmd).mdifferentiableWithinAt
    · intro z hz
      have hcz : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
        ⟨hmem_ball.mpr hz.1, by simpa using hz.2⟩
      have hmd := (W.mdiff_φ (pOf p') (starRingEnd ℂ z) hcz.1).mdifferentiableAt
        (Metric.isOpen_ball.mem_nhds hcz.1)
      rw [coeff_pullback_sphereConj_comp q hmd, W.coeff_pullback_φ (pOf p') (starRingEnd ℂ z) hcz]
      simp [pOf, map_div₀, map_neg, map_pow, map_ofNat]
  have hmer : ∀ x : OnePoint ℂ, q.conj.MeromorphicAt x := fun x ↦
    q.meromorphicAt_conj (hq.meromorphicAt (sphereConj x))
  have hhol : ∀ x : OnePoint ℂ, x ∉ P' → q.conj.HolomorphicAt x := fun x hx ↦ by
    refine q.holomorphicAt_conj (hq.holomorphicAt_of_notMem fun hmem ↦ hx ?_)
    exact Finset.mem_map.mpr ⟨sphereConj x, hmem, by simp⟩
  have hring : ∀ p' ∈ P', q.conj.IsStrebelRingPole p' ((L ∘ sphereConj) p') := by
    intro p' hp'
    let pp : P' := ⟨p', hp'⟩
    have hsp : sphereConj p' ∈ P := (pOf pp).2
    have hring_p := hq.isStrebelRingPole hsp
    have hord : q.conj.order p' = (-2 : ℤ) := by
      rw [q.order_conj]; exact hring_p.2.2.1
    refine ⟨hring_p.1, hmer p', hord, ?_⟩
    let c : OpenPartialHomeomorph (OnePoint ℂ) ℂ := conjChart (W.chart (pOf pp))
    have hc_max : c ∈ maximalAtlas 𝓘(ℂ) 1 (OnePoint ℂ) :=
      conjChart_mem_maximalAtlas (W.chart_mem_maximalAtlas (pOf pp))
    have hc_src : p' ∈ c.source := W.mem_U (pOf pp)
    have hc_val : c p' = 0 := by
      change starRingEnd ℂ (W.ψ (pOf pp) (pOf pp).1) = 0
      rw [← W.φ_zero (pOf pp), W.leftInvOn (pOf pp) (Metric.mem_ball_self zero_lt_one), map_zero]
    have hres_chart := q.conj.quadResidue_eq_of_mem_maximalAtlas hc_max hc_src (hmer p')
      (by rw [hord]; exact le_rfl)
    rw [← hres_chart, hc_val]
    set coeffC : ℂ := -((((L ∘ sphereConj) p' : ℂ) / (2 * Real.pi)) ^ 2)
    have hev : (fun w : ℂ ↦ (w - 0) * q.conj.coeff c w) =ᶠ[𝓝[≠] (0 : ℂ)]
        fun w : ℂ ↦ coeffC * (w - 0)⁻¹ := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self zero_lt_one)), self_mem_nhdsWithin] with w hw hne
      have hcw_ball : starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
        ⟨hmem_ball.mpr hw, by simpa using hne⟩
      have hcoeff_c : q.conj.coeff c w = coeffC / w ^ 2 := by
        rw [coeff_conj_conjChart q (W.chart_mem_maximalAtlas (pOf pp)) hcw_ball.1,
          ← coeff_pullback_symm_refl q (W.chart_mem_maximalAtlas (pOf pp)) hcw_ball.1]
        have hpb := W.coeff_pullback_φ (pOf pp) (starRingEnd ℂ w) hcw_ball
        change starRingEnd ℂ ((q.pullback (W.φ (pOf pp))).coeff (OpenPartialHomeomorph.refl ℂ)
          (starRingEnd ℂ w)) = _
        rw [hpb]
        simp [coeffC, pOf, pp, map_div₀, map_neg, map_pow, map_ofNat]
      rw [hcoeff_c, sub_zero]
      have hw0 : w ≠ 0 := hne
      field_simp [hw0]
    rw [Contour.residue_congr_nhdsNE hev]
    simpa using Contour.residue_const_mul_sub_inv coeffC (0 : ℂ)
  have hzero : ∀ p' ∈ P', q.conj p' = 0 := by
    intro p' hp'
    have hsp : sphereConj p' ∈ P := (pOf ⟨p', hp'⟩).2
    induction p' using OnePoint.rec with
    | infty =>
      have hq0 : q (∞ : OnePoint ℂ) = 0 := hq.apply_eq_zero (by simpa using hsp)
      have hc0 : q.coeff invChart 0 = 0 := by
        simpa [OnePoint.invChart_infty] using
          (q.coeff_eq_iff (e := invChart) invChart_mem_maxAtlas
            (y := (∞ : OnePoint ℂ)) (by simp)).mpr (by simp [hq0])
      change starRingEnd ℂ (q.coeff invChart 0) • OneForm.sq (mvfderiv 𝓘(ℂ) invChart) ∞ = 0
      simp [hc0]
    | coe z =>
      have hq0 : q ((starRingEnd ℂ z : ℂ) : OnePoint ℂ) = 0 :=
        hq.apply_eq_zero (by simpa using hsp)
      have hc0 : q.coeff affineChart (starRingEnd ℂ z) = 0 := by
        simpa [OnePoint.affineChart_coe] using
          (q.coeff_eq_iff (e := affineChart) affineChart_mem_maxAtlas
            (y := ((starRingEnd ℂ z : ℂ) : OnePoint ℂ)) (by simp)).mpr (by simp [hq0])
      change starRingEnd ℂ (q.coeff affineChart (starRingEnd ℂ z)) •
        OneForm.sq (mvfderiv 𝓘(ℂ) affineChart) (z : OnePoint ℂ) = 0
      simp [hc0]
  exact ⟨hmer, hhol, hring, hzero, U', φ', ψ', hU_open, hdisj, hdense, hchart⟩

/-- Explicit conjugated `StrebelWitness` on `OnePoint ℂ`. -/
private def StrebelWitness.conj {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (W : StrebelWitness q P L) :
    StrebelWitness q.conj (P.map sphereConj.toEquiv.toEmbedding) (L ∘ sphereConj) :=
  let P' := P.map sphereConj.toEquiv.toEmbedding
  let pOf : P' → P := fun p' ↦ ⟨sphereConj p'.1, by
    obtain ⟨p, hpP, hpp'⟩ := Finset.mem_map.mp p'.2
    have heq : sphereConj p'.1 = p := by rw [← hpp']; simp
    rwa [heq]⟩
  have hmem_ball : ∀ {w : ℂ}, starRingEnd ℂ w ∈ Metric.ball (0 : ℂ) 1 ↔
      w ∈ Metric.ball (0 : ℂ) 1 := fun {w} ↦ by simp [Metric.mem_ball]
  { U := fun p' ↦ sphereConj ⁻¹' (W.U (pOf p'))
    φ := fun p' w ↦ sphereConj (W.φ (pOf p') (starRingEnd ℂ w))
    ψ := fun p' x ↦ starRingEnd ℂ (W.ψ (pOf p') (sphereConj x))
    isOpen_U := fun p' ↦ (W.isOpen_U (pOf p')).preimage sphereConj.continuous
    mem_U := fun p' ↦ W.mem_U (pOf p')
    pairwise_disjoint := fun p₁ p₂ hne ↦ by
      have hne' : pOf p₁ ≠ pOf p₂ := fun h ↦ hne <| Subtype.ext <| by
        have := congrArg (fun u : P ↦ sphereConj u.1) h
        simpa [pOf] using this
      exact (W.pairwise_disjoint hne').preimage sphereConj
    dense_iUnion := by
      have hunion : (⋃ p' : P', sphereConj ⁻¹' (W.U (pOf p'))) =
          sphereConj ⁻¹' (⋃ p : P, W.U p) := by
        ext x; simp only [mem_iUnion, mem_preimage]
        constructor
        · rintro ⟨p', hx⟩; exact ⟨pOf p', hx⟩
        · rintro ⟨p, hx⟩
          refine ⟨⟨sphereConj p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩, ?_⟩
          simpa [pOf] using hx
      rw [hunion, dense_iff_inter_open]
      intro U hUo ⟨x₀, hx₀⟩
      obtain ⟨y, hyU, hy⟩ := W.dense_iUnion.inter_open_nonempty (sphereConj '' U)
        (sphereConj.isOpenMap U hUo) ⟨sphereConj x₀, mem_image_of_mem sphereConj hx₀⟩
      obtain ⟨x, hxU, rfl⟩ := hyU
      exact ⟨x, hxU, hy⟩
    mapsTo_φ := fun p' w hw ↦ by
      change sphereConj (sphereConj (W.φ (pOf p') (starRingEnd ℂ w))) ∈ W.U (pOf p')
      simpa using W.mapsTo_φ (pOf p') (hmem_ball.mpr hw)
    mapsTo_ψ := fun p' x hx ↦ hmem_ball.mp (by simpa using W.mapsTo_ψ (pOf p') hx)
    leftInvOn := fun p' w hw ↦ by
      simp [W.leftInvOn (pOf p') (hmem_ball.mpr hw)]
    rightInvOn := fun p' x hx ↦ by
      simp [W.rightInvOn (pOf p') hx]
    φ_zero := fun p' ↦ by simp [W.φ_zero, pOf]
    mdiff_φ := fun p' w hw ↦ by
      have hmd := (W.mdiff_φ (pOf p') (starRingEnd ℂ w) (hmem_ball.mpr hw)).mdifferentiableAt
        (Metric.isOpen_ball.mem_nhds (hmem_ball.mpr hw))
      exact (mdifferentiableAt_sphereConj_comp hmd).mdifferentiableWithinAt
    mdiff_ψ := fun p' x hx ↦ by
      have hmd := (W.mdiff_ψ (pOf p') (sphereConj x) hx).mdifferentiableAt
        ((W.isOpen_U (pOf p')).mem_nhds hx)
      exact (mdifferentiableAt_conj_comp_sphereConj hmd).mdifferentiableWithinAt
    coeff_pullback_φ := fun p' z hz ↦ by
      have hcz : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
        ⟨hmem_ball.mpr hz.1, by simpa using hz.2⟩
      have hmd := (W.mdiff_φ (pOf p') (starRingEnd ℂ z) hcz.1).mdifferentiableAt
        (Metric.isOpen_ball.mem_nhds hcz.1)
      rw [coeff_pullback_sphereConj_comp q hmd, W.coeff_pullback_φ (pOf p') (starRingEnd ℂ z) hcz]
      simp [pOf, map_div₀, map_neg, map_pow, map_ofNat] }

private theorem criticalSet_conj {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (W : StrebelWitness q P L) :
    W.conj.criticalSet = sphereConj ⁻¹' W.criticalSet := by
  ext x
  simp only [StrebelWitness.mem_criticalSet_iff, mem_preimage]
  constructor
  · intro hx p hxp
    refine hx ⟨sphereConj p.1, Finset.mem_map.mpr ⟨p.1, p.2, rfl⟩⟩ ?_
    simpa [StrebelWitness.conj] using hxp
  · intro hx p' hxp'
    exact hx ⟨sphereConj p'.1, by
      obtain ⟨p, hpP, hpp'⟩ := Finset.mem_map.mp p'.2
      have heq : sphereConj p'.1 = p := by rw [← hpp']; simp
      rwa [heq]⟩ hxp'

private theorem isRegularTraj_conj_iff {q : QuadraticDifferential (OnePoint ℂ)}
    {P : Finset (OnePoint ℂ)} {L : OnePoint ℂ → ℝ} (W : StrebelWitness q P L)
    (V : Finset (OnePoint ℂ)) {a b : ℝ} {γ : ℝ → OnePoint ℂ} :
    IsRegularTraj W.conj (V.map sphereConj.toEquiv.toEmbedding) a b γ ↔
      IsRegularTraj W V a b (sphereConj ∘ γ) := by
  let V' := V.map sphereConj.toEquiv.toEmbedding
  have hmemV : ∀ x, x ∈ (V' : Set (OnePoint ℂ)) ↔ sphereConj x ∈ (V : Set (OnePoint ℂ)) := by
    intro x; simp only [V', Finset.mem_coe, Finset.mem_map, Homeomorph.coe_toEquiv,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy,
      fun hx ↦ ⟨sphereConj x, hx, by simp⟩⟩
  have hdir : ∀ {q₀ : QuadraticDifferential (OnePoint ℂ)} {P₀ : Finset (OnePoint ℂ)}
      {L₀ : OnePoint ℂ → ℝ} {W₀ : StrebelWitness q₀ P₀ L₀} {V₀ : Finset (OnePoint ℂ)}
      {γ₀ : ℝ → OnePoint ℂ},
      IsRegularTraj W₀ V₀ a b γ₀ →
      IsRegularTraj W₀.conj (V₀.map sphereConj.toEquiv.toEmbedding) a b (sphereConj ∘ γ₀) := by
    intro q₀ P₀ L₀ W₀ V₀ γ₀ hreg t ht
    obtain ⟨hcrit, hnotV, r, e, hr, hmax, hsrc, he0, htgt, hP, hcoeff, hloc⟩ := hreg t ht
    refine ⟨?_, ?_, r, conjChart e, hr, conjChart_mem_maximalAtlas hmax, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [criticalSet_conj]; simpa using hcrit
    · intro hmem
      obtain ⟨y, hyV, hyx⟩ := Finset.mem_map.mp hmem
      have hy_eq : y = γ₀ t := by
        have := congrArg sphereConj hyx; simpa using this
      exact hnotV (hy_eq ▸ hyV)
    · simpa [conjChart] using hsrc
    · simp [conjChart, he0]
    · ext w; simp [conjChart, htgt, Metric.mem_ball]
    · intro y hy hyP
      obtain ⟨p, hpP, hpy⟩ := Finset.mem_map.mp hyP
      have hsp : sphereConj y = p := by rw [← hpy]; simp
      exact hP hy (hsp ▸ hpP)
    · intro w hw
      rw [coeff_conj_conjChart q₀ hmax (by rw [htgt]; simpa [Metric.mem_ball] using hw),
        hcoeff (starRingEnd ℂ w) (by simpa [Metric.mem_ball] using hw), map_one]
    · intro s hs hts
      have := hloc s hs hts
      simpa [conjChart, Complex.conj_ofReal] using congrArg sphereConj this
  constructor
  · intro h
    have hqeq : q.conj.conj = q := q.conj_conj
    intro t ht
    obtain ⟨hcrit, hnotV, r, e, hr, hmax, hsrc, he0, htgt, hP, hcoeff, hloc⟩ := h t ht
    refine ⟨?_, (hmemV (γ t)).not.mp hnotV, r, conjChart e, hr,
      conjChart_mem_maximalAtlas hmax, by simpa [conjChart] using hsrc,
      by simp [conjChart, he0], by ext w; simp [conjChart, htgt, Metric.mem_ball], ?_, ?_, ?_⟩
    · rw [criticalSet_conj] at hcrit; exact hcrit
    · intro y hy hyP
      exact hP hy (Finset.mem_map.mpr ⟨y, hyP, rfl⟩)
    · intro w hw
      have hcc := coeff_conj_conjChart q.conj hmax
        (by rw [htgt]; simpa [Metric.mem_ball] using hw)
      rw [hqeq, hcoeff (starRingEnd ℂ w) (by simpa [Metric.mem_ball] using hw), map_one] at hcc
      exact hcc
    · intro s hs hts
      simpa [conjChart, Complex.conj_ofReal] using congrArg sphereConj (hloc s hs hts)
  · intro h
    simpa [Function.comp_def] using hdir h

/-- Modular negation `j ↦ -j mod k` on `Fin k`, intertwining `finRotate k` with
`(finRotate k)⁻¹`. -/
private def finNeg (k : ℕ) (hk : 0 < k) : Fin k ≃ Fin k where
  toFun j := ⟨(k - j.1) % k, Nat.mod_lt _ hk⟩
  invFun j := ⟨(k - j.1) % k, Nat.mod_lt _ hk⟩
  left_inv j := Fin.ext <| by
    dsimp only
    by_cases hj : j.1 = 0
    · simp [hj]
    · have hlt : k - j.1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h2 : k - (k - j.1) = j.1 := by omega
      rw [h2, Nat.mod_eq_of_lt j.2]
  right_inv j := Fin.ext <| by
    dsimp only
    by_cases hj : j.1 = 0
    · simp [hj]
    · have hlt : k - j.1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h2 : k - (k - j.1) = j.1 := by omega
      rw [h2, Nat.mod_eq_of_lt j.2]

private theorem finNeg_finRotate {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    finNeg k (by omega) (finRotate k j) = (finRotate k)⁻¹ (finNeg k (by omega) j) := by
  apply (finRotate k).injective
  rw [show (finRotate k) ((finRotate k)⁻¹ (finNeg k (by omega) j)) =
      finNeg k (by omega) j from Equiv.apply_symm_apply (finRotate k) _]
  have hrot : ∀ x : Fin k, (finRotate k x).1 = (x.1 + 1) % k := fun x ↦ by
    cases k with
    | zero => omega
    | succ n =>
      by_cases hx : x = Fin.last n
      · subst hx; simp [Fin.val_last]
      · have hlt : x.1 + 1 < n + 1 := by
          have hne : x.1 ≠ n := fun h ↦ hx (Fin.ext h)
          omega
        rw [coe_finRotate_of_ne_last hx, Nat.mod_eq_of_lt hlt]
  apply Fin.ext
  rw [hrot]
  change ((k - (finRotate k j).1) % k + 1) % k = (k - j.1) % k
  rw [hrot j]
  by_cases hj0 : j.1 = 0
  · rw [hj0]; simp only [zero_add, Nat.sub_zero, Nat.mod_self]
    have h1 : 1 < k := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : k - 1 < k),
      show k - 1 + 1 = k by omega, Nat.mod_self]
  · by_cases hjlast : j.1 + 1 = k
    · rw [hjlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self, zero_add,
        show k - j.1 = 1 by omega]
    · have hlt : j.1 + 1 < k := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : k - (j.1 + 1) < k),
        Nat.mod_eq_of_lt (by omega : k - j.1 < k),
        show k - (j.1 + 1) + 1 = k - j.1 by omega,
        Nat.mod_eq_of_lt (by omega : k - j.1 < k)]

private theorem conj_sectorCoord_ofReal {k : ℕ} (hk : 0 < k) (j : Fin k) {t : ℝ} (ht : 0 < t) :
    starRingEnd ℂ (sectorCoord k j (t : ℂ)) = sectorCoord k (finNeg k hk j) (t : ℂ) := by
  rw [sectorCoord_def, sectorCoord_def, map_mul, ← Complex.exp_conj, ← Complex.exp_conj]
  congr 1
  · have harg_c : starRingEnd ℂ (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) =
        -(Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) := by
      simp [map_ofNat]
    rw [harg_c]
    by_cases hj0 : j.1 = 0
    · have hfn : (finNeg k hk j).1 = 0 := by simp [finNeg, hj0]
      simp [hj0, hfn]
    · have hfn : (finNeg k hk j).1 = k - j.1 := by
        change (k - j.1) % k = k - j.1
        exact Nat.mod_eq_of_lt (by omega)
      have hdiff : Complex.I * ((2 * Real.pi * ((finNeg k hk j).1 : ℝ) / (k : ℝ) : ℝ) : ℂ) =
          -(Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (k : ℝ) : ℝ) : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I := by
        rw [hfn, Nat.cast_sub (le_of_lt j.2)]
        have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        push_cast; field_simp [hkC]; ring
      rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · congr 1
    rw [← Complex.ofReal_log ht.le]
    simp [map_mul, map_div₀, map_ofNat]

/-- **Conjunct (C4)** of `IsSphereStrebelRibbonCorrespondence`: complex conjugation `q.conj`
preserves the Strebel property and corresponds to ribbon-graph mirror reflection. -/
theorem sphereCriticalGraph_conj (q : QuadraticDifferential (OnePoint ℂ))
    (P : Finset (OnePoint ℂ)) (L : OnePoint ℂ → ℝ)
    (hP : 3 ≤ P.card) (hq : q.IsStrebelOn P L) :
    q.conj.IsStrebelOn (P.map sphereConj.toEquiv.toEmbedding) (L ∘ sphereConj) ∧
      PaperLib.RibbonGraph.AreMetricIso
        (sphereCriticalGraph q.conj) (sphereCriticalLength q.conj)
        (PaperLib.RibbonGraph.mirror (sphereCriticalGraph q))
        (sphereCriticalLength q ∘
          PaperLib.RibbonGraph.mirrorEdgeEquiv (sphereCriticalGraph q)) := by
  have hqc : q.conj.IsStrebelOn (P.map sphereConj.toEquiv.toEmbedding) (L ∘ sphereConj) := hq.conj
  refine ⟨hqc, ?_⟩
  let W : StrebelWitness q P L := hq.nonempty_witness.some
  have hcrit : (q.zeroFinset : Set (OnePoint ℂ)) ⊆ W.criticalSet := fun _ hz ↦
    W.zero_mem_criticalSet hq
      ((QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mp hz)
  let A : CriticalAtlas hq hP W q.zeroFinset :=
    (CriticalAtlas.nonempty hq hP W (Finset.Subset.refl _) hcrit).some
  have hPc : 3 ≤ (P.map sphereConj.toEquiv.toEmbedding).card := by simpa using hP
  have hZeq : q.conj.zeroFinset = q.zeroFinset.map sphereConj.toEquiv.toEmbedding := by
    ext x
    rw [QuadraticDifferential.mem_zeroFinset_iff hqc.meromorphicAt hqc.order_ne_top,
      q.order_conj, Finset.mem_map]
    simp only [Homeomorph.coe_toEquiv, Function.Embedding.coeFn_mk]
    constructor
    · intro hord
      exact ⟨sphereConj x,
        (QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mpr hord,
        by simp⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using (QuadraticDifferential.mem_zeroFinset_iff hq.meromorphicAt hq.order_ne_top).mp hy
  let vEquiv : q.conj.zeroFinset ≃ q.zeroFinset :=
    { toFun := fun z' ↦ ⟨sphereConj z'.1, by
        have hz' : z'.1 ∈ q.zeroFinset.map sphereConj.toEquiv.toEmbedding := hZeq ▸ z'.2
        obtain ⟨x, hx, hxz⟩ := Finset.mem_map.mp hz'
        have : sphereConj z'.1 = x := by rw [← hxz]; simp
        rwa [this]⟩
      invFun := fun z ↦ ⟨sphereConj z.1,
        hZeq.symm ▸ Finset.mem_map.mpr ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun z' ↦ Subtype.ext (sphereConj_sphereConj z'.1)
      right_inv := fun z ↦ Subtype.ext (sphereConj_sphereConj z.1) }
  let A' : CriticalAtlas hqc hPc W.conj q.conj.zeroFinset :=
    { hV_zero := Finset.Subset.refl _
      hV_crit := fun y hy ↦ by
        rw [criticalSet_conj]
        exact A.hV_crit (vEquiv ⟨y, hy⟩).2
      rOf := fun z' ↦ A.rOf (vEquiv z')
      eOf := fun z' ↦ conjChart (A.eOf (vEquiv z'))
      hr_pos := fun z' ↦ A.hr_pos (vEquiv z')
      he_max := fun z' ↦ conjChart_mem_maximalAtlas (A.he_max (vEquiv z'))
      hz_src := fun z' ↦ A.hz_src (vEquiv z')
      he_zero := fun z' ↦ by
        change starRingEnd ℂ (A.eOf (vEquiv z') (vEquiv z').1) = 0
        rw [A.he_zero (vEquiv z'), map_zero]
      he_tgt := fun z' ↦ by
        ext w; simp [conjChart, A.he_tgt (vEquiv z'), Metric.mem_ball]
      he_poles := fun z' y hy hyP ↦ by
        obtain ⟨p, hpP, hpy⟩ := Finset.mem_map.mp hyP
        have hsp : sphereConj y = p := by rw [← hpy]; simp
        exact A.he_poles (vEquiv z') hy (hsp ▸ hpP)
      he_verts := fun z' ↦ by
        ext y; simp only [mem_inter_iff, mem_singleton_iff, Finset.mem_coe]
        constructor
        · rintro ⟨hy_src, hyV'⟩
          have hy_v : sphereConj y ∈
              (A.eOf (vEquiv z')).source ∩ (q.zeroFinset : Set (OnePoint ℂ)) :=
            ⟨hy_src, (vEquiv ⟨y, hyV'⟩).2⟩
          rw [A.he_verts (vEquiv z'), mem_singleton_iff] at hy_v
          have := congrArg sphereConj hy_v
          simpa [vEquiv] using this
        · rintro rfl
          exact ⟨A.hz_src (vEquiv z'), z'.2⟩
      he_coeff := fun z' w hw ↦ by
        have hcw : starRingEnd ℂ w ∈ (A.eOf (vEquiv z')).target := by
          rw [A.he_tgt (vEquiv z')]; simpa [Metric.mem_ball] using hw
        rw [coeff_conj_conjChart q (A.he_max (vEquiv z')) hcw,
          A.he_coeff (vEquiv z') (starRingEnd ℂ w) (by simpa [Metric.mem_ball] using hw),
          q.order_conj]
        simp [vEquiv, map_mul, map_pow, map_div₀, map_ofNat] }
  have hdeg : ∀ z' : q.conj.zeroFinset, A'.deg z' = A.deg (vEquiv z') := fun z' ↦ by
    simp only [CriticalAtlas.deg_def, CriticalAtlas.ord_def, q.order_conj]; rfl
  let dEquiv : A'.Dart ≃ A.Dart :=
    Equiv.sigmaCongr vEquiv (fun z' ↦ (finCongr (hdeg z')).trans
      (finNeg (A.deg (vEquiv z')) (A.deg_pos (vEquiv z'))))
  have hrad : ∀ z' : q.conj.zeroFinset, A'.rad z' = A.rad (vEquiv z') := fun z' ↦ by
    rw [A'.rad_def, A.rad_def, hdeg z']
  have hsec : ∀ {m n : ℕ} (h : m = n) (i : Fin m) (w : ℂ),
      sectorCoord m i w = sectorCoord n (finCongr h i) w := by
    intro m n h i w; subst h; rfl
  have hray : ∀ (d' : A'.Dart) {t : ℝ}, 0 < t →
      sphereConj (A'.rayMap d' t) = A.rayMap (dEquiv d') t := by
    rintro ⟨z', j'⟩ t ht
    change sphereConj (sphereConj ((A.eOf (vEquiv z')).symm
        (starRingEnd ℂ (sectorCoord (A'.deg z') j' (t : ℂ))))) =
      (A.eOf (vEquiv z')).symm
        (sectorCoord (A.deg (vEquiv z'))
          (finNeg (A.deg (vEquiv z')) (A.deg_pos (vEquiv z')) (finCongr (hdeg z') j')) (t : ℂ))
    rw [sphereConj_sphereConj]
    congr 1
    rw [hsec (hdeg z') j' (t : ℂ),
      conj_sectorCoord_ofReal (A.deg_pos (vEquiv z')) (finCongr (hdeg z') j') ht]
  have hreg_iff : ∀ {a b : ℝ} {γ : ℝ → OnePoint ℂ},
      IsRegularTraj W.conj q.conj.zeroFinset a b γ ↔
        IsRegularTraj W q.zeroFinset a b (sphereConj ∘ γ) := by
    intro a b γ
    rw [hZeq]
    exact isRegularTraj_conj_iff W q.zeroFinset
  have hgood : ∀ d' : A'.Dart, A'.GoodSet d' = A.GoodSet (dEquiv d') := fun d' ↦ by
    ext b; constructor
    · rintro ⟨hb, γ, hγ, hEq⟩
      refine ⟨hrad d'.1 ▸ hb, sphereConj ∘ γ, hreg_iff.mp hγ, fun t ht ↦ ?_⟩
      change sphereConj (γ t) = A.rayMap (dEquiv d') t
      rw [hEq (hrad d'.1 ▸ ht), hray d' ht.1]
    · rintro ⟨hb, γ, hγ, hEq⟩
      refine ⟨(hrad d'.1).symm ▸ hb, sphereConj ∘ γ,
        hreg_iff.mpr (by simpa [Function.comp_def] using hγ), fun t ht ↦ ?_⟩
      apply sphereConj.injective
      change sphereConj (sphereConj (γ t)) = sphereConj (A'.rayMap d' t)
      rw [sphereConj_sphereConj, hray d' ht.1, hEq (hrad d'.1 ▸ ht)]
  have hlen : ∀ d' : A'.Dart, A'.dartLen d' = A.dartLen (dEquiv d') := fun d' ↦ by
    change sSup (A'.GoodSet d') = sSup (A.GoodSet (dEquiv d'))
    rw [hgood d']
  have htraj : ∀ (d' : A'.Dart) {t : ℝ}, t ∈ Set.Ioo 0 (A'.dartLen d') →
      sphereConj (A'.dartTraj d' t) = A.dartTraj (dEquiv d') t := by
    intro d' t ht
    have hreg : IsRegularTraj W q.zeroFinset 0 (A'.dartLen d') (sphereConj ∘ A'.dartTraj d') :=
      hreg_iff.mp (A'.dartTraj_isRegularTraj d')
    have hEq_ray : Set.EqOn (sphereConj ∘ A'.dartTraj d') (A.rayMap (dEquiv d'))
        (Set.Ioo 0 (A.rad (dEquiv d').1)) := fun s hs ↦ by
      change sphereConj (A'.dartTraj d' s) = A.rayMap (dEquiv d') s
      rw [A'.dartTraj_eqOn_rayMap d' (hrad d'.1 ▸ hs), hray d' hs.1]
    exact (A.dartTraj_unique (A.rad_pos (dEquiv d').1)
      (hrad d'.1 ▸ A'.rad_le_dartLen d') (le_refl _) hreg hEq_ray).2 ht
  have hfinRot : ∀ {m n : ℕ} (h : m = n) (i : Fin m),
      finCongr h (finRotate m i) = finRotate n (finCongr h i) := by
    intro m n h i; subst h; rfl
  have hrot : ∀ d' : A'.Dart, dEquiv (A'.rotPerm d') = A.rotPerm⁻¹ (dEquiv d') := by
    rintro ⟨z', j'⟩
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    change finNeg (A.deg (vEquiv z')) (A.deg_pos (vEquiv z'))
        (finCongr (hdeg z') (finRotate (A'.deg z') j')) =
      (finRotate (A.deg (vEquiv z')))⁻¹
        (finNeg (A.deg (vEquiv z')) (A.deg_pos (vEquiv z')) (finCongr (hdeg z') j'))
    rw [hfinRot (hdeg z') j', finNeg_finRotate (A.two_le_deg (vEquiv z'))]
  have hrev : ∀ d' : A'.Dart, dEquiv (A'.dartRev d') = A.dartRev (dEquiv d') := fun d' ↦ by
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hterm₁⟩ := A'.dartTraj_terminal d'
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hterm₂⟩ := A.dartTraj_terminal (dEquiv d')
    refine A.dart_eq_of_rayMap_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₁_pos hδ₂_pos)] with s hs
    have hs₁ : s ∈ Set.Ioo 0 δ₁ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hs₂ : s ∈ Set.Ioo 0 δ₂ := ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩
    have hsub : A'.dartLen d' - s ∈ Set.Ioo 0 (A'.dartLen d') :=
      ⟨sub_pos.mpr (lt_of_lt_of_le hs₁.2 (le_trans hδ₁_le (min_le_left _ _))), sub_lt_self _ hs.1⟩
    calc A.rayMap (dEquiv (A'.dartRev d')) s
        = sphereConj (A'.rayMap (A'.dartRev d') s) := (hray _ hs.1).symm
      _ = sphereConj (A'.dartTraj d' (A'.dartLen d' - s)) := congrArg sphereConj (hterm₁ s hs₁).symm
      _ = A.dartTraj (dEquiv d') (A.dartLen (dEquiv d') - s) := by
          rw [← hlen d']; exact htraj d' hsub
      _ = A.rayMap (A.dartRev (dEquiv d')) s := hterm₂ s hs₂
  let ψ : A'.toRibbonGraph.Iso (PaperLib.RibbonGraph.mirror A.toRibbonGraph) :=
    { dart := dEquiv
      map_rot := fun d ↦ hrot (A'.ofD d)
      map_edgeRev := fun d ↦ hrev (A'.ofD d) }
  have hψ_met : PaperLib.RibbonGraph.Iso.IsMetricIso ψ A'.edgeLen
      (A.edgeLen ∘ PaperLib.RibbonGraph.mirrorEdgeEquiv A.toRibbonGraph) := by
    rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff]
    intro ed
    obtain ⟨d, rfl⟩ := A'.toRibbonGraph.edgeOf_surjective ed
    rw [PaperLib.RibbonGraph.Iso.edgeEquiv_edgeOf, Function.comp_apply]
    change A.edgeLen (A.toRibbonGraph.edgeOf (dEquiv (A'.ofD d))) =
      A'.edgeLen (A'.toRibbonGraph.edgeOf d)
    exact (hlen (A'.ofD d)).symm
  have hA'_iso : PaperLib.RibbonGraph.AreMetricIso A'.toRibbonGraph A'.edgeLen
      (PaperLib.RibbonGraph.mirror A.toRibbonGraph)
      (A.edgeLen ∘ PaperLib.RibbonGraph.mirrorEdgeEquiv A.toRibbonGraph) :=
    (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr ⟨ψ, hψ_met⟩
  have hA'_canon : PaperLib.RibbonGraph.AreMetricIso (sphereCriticalGraph q.conj)
      (sphereCriticalLength q.conj) A'.toRibbonGraph A'.edgeLen :=
    sphereCriticalGraph_areMetricIso_atlas A'
  have hA_mirror : PaperLib.RibbonGraph.AreMetricIso
      (PaperLib.RibbonGraph.mirror A.toRibbonGraph)
      (A.edgeLen ∘ PaperLib.RibbonGraph.mirrorEdgeEquiv A.toRibbonGraph)
      (PaperLib.RibbonGraph.mirror (sphereCriticalGraph q))
      (sphereCriticalLength q ∘
        PaperLib.RibbonGraph.mirrorEdgeEquiv (sphereCriticalGraph q)) := by
    obtain ⟨φ, hφ⟩ :=
      (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mp
        (sphereCriticalGraph_areMetricIso_atlas A).symm
    let φm : (PaperLib.RibbonGraph.mirror A.toRibbonGraph).Iso
        (PaperLib.RibbonGraph.mirror (sphereCriticalGraph q)) :=
      { dart := φ.dart
        map_rot := fun d ↦ by
          change φ.dart (A.toRibbonGraph.rot⁻¹ d) = (sphereCriticalGraph q).rot⁻¹ (φ.dart d)
          apply (sphereCriticalGraph q).rot.injective
          rw [← φ.map_rot]
          have h1 : A.toRibbonGraph.rot (A.toRibbonGraph.rot⁻¹ d) = d :=
            Equiv.apply_symm_apply A.toRibbonGraph.rot d
          have h2 : (sphereCriticalGraph q).rot ((sphereCriticalGraph q).rot⁻¹ (φ.dart d)) =
              φ.dart d :=
            Equiv.apply_symm_apply (sphereCriticalGraph q).rot (φ.dart d)
          rw [h1, h2]
        map_edgeRev := φ.map_edgeRev }
    refine (PaperLib.RibbonGraph.areMetricIso_iff _ _ _ _).mpr ⟨φm, ?_⟩
    rw [PaperLib.RibbonGraph.Iso.isMetricIso_iff]
    intro ed
    obtain ⟨d, rfl⟩ := (PaperLib.RibbonGraph.mirror A.toRibbonGraph).edgeOf_surjective ed
    rw [φm.edgeEquiv_edgeOf, Function.comp_apply, Function.comp_apply]
    let d' : A.toRibbonGraph.D := d
    change sphereCriticalLength q ((sphereCriticalGraph q).edgeOf (φ.dart d')) =
      A.edgeLen (A.toRibbonGraph.edgeOf d')
    have hφd :=
      (PaperLib.RibbonGraph.Iso.isMetricIso_iff _ _ _).mp hφ (A.toRibbonGraph.edgeOf d')
    rwa [φ.edgeEquiv_edgeOf] at hφd
  exact (hA'_canon.trans hA'_iso).trans hA_mirror

end ConjugationMirror

end TauCeti.RiemannSurface
