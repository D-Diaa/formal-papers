module

public import PaperLib.Geometry.StrebelDessinModuli.BelyiGluedPair

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Degree and Monodromy Triple of the Canonical Glued Belyi Pair

Computes the exact fiber over `1 / 2`, the degree `Fintype.card Γ.E`, and the monodromy triple of
`belyiGluedPair Γ hconn hdeg`, proving that under the analytic Grothendieck--Belyi bijection
`AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph`, the isomorphism class of
`belyiGluedPair Γ hconn hdeg` corresponds to `⟦Γ⟧`.

## Main declarations

* `TauCeti.RiemannSurface.degree_belyiGluedPair`: the degree of `(belyiGluedPair Γ hconn hdeg).β`
  equals `Fintype.card Γ.E`.
* `TauCeti.RiemannSurface.isoClassEquivBipartiteRibbonGraph_belyiGluedPair`: under
  `AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph`, the isomorphism class of
  `belyiGluedPair Γ hconn hdeg` maps to `⟦Γ⟧`.
-/

public noncomputable section

open scoped ContDiff Manifold Real Topology unitInterval
open Complex Equiv Filter IsManifold Metric OnePoint Set Topology

namespace TauCeti.RiemannSurface

open TauCeti.ThricePuncturedSphere

/-! ### 1. Exact Fiber Over `1 / 2` and Degree Computation -/

private def belyiMidpoint (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (e : Γ.E) : GluedSurface (belyiGluedRibbon Γ hconn hdeg) :=
  GluedSurface.edge ((belyiGluedRibbon Γ hconn hdeg).G.edgeOf (true, e)) (1 / 4) (by norm_num)

private theorem belyiGluedMap_midpoint (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (e : Γ.E) :
    belyiGluedMap Γ hconn hdeg (belyiMidpoint Γ hconn hdeg e) = toOnePoint basePt := by
  have hcos : Complex.cos (2 * Real.pi * ((1 / 4 : ℝ) : ℂ)) = 0 := by
    have h : 2 * Real.pi * ((1 / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
  rw [belyiMidpoint, belyiGluedMap_edge, hcos, toOnePoint_apply, coe_basePt]
  split_ifs <;> norm_num

private theorem edge_congr {D : GluedRibbon} {e₁ e₂ : D.G.Edge} {t₁ t₂ : ℝ}
    {h₁ : 0 < t₁ ∧ t₁ < D.w e₁} {h₂ : 0 < t₂ ∧ t₂ < D.w e₂}
    (he : e₁ = e₂) (ht : t₁ = t₂) :
    GluedSurface.edge e₁ t₁ h₁ = GluedSurface.edge e₂ t₂ h₂ := by
  subst he; subst ht; rfl

private theorem belyiGluedMap_eq_basePt_iff (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (x : GluedSurface (belyiGluedRibbon Γ hconn hdeg)) :
    belyiGluedMap Γ hconn hdeg x = toOnePoint basePt ↔
      ∃ e : Γ.E, x = belyiMidpoint Γ hconn hdeg e := by
  let D := belyiGluedRibbon Γ hconn hdeg
  constructor
  · intro hx
    cases x with
    | vertex v =>
      rw [belyiGluedMap_vertex, toOnePoint_apply, coe_basePt] at hx
      split_ifs at hx
      · have h0 := OnePoint.coe_injective hx; norm_num at h0
      · have h1 := OnePoint.coe_injective hx; norm_num at h1
    | face f w hw =>
      rw [belyiGluedMap_face, toOnePoint_apply, coe_basePt] at hx
      by_cases hw0 : w = 0
      · simp only [hw0, ↓reduceIte] at hx
        exact absurd hx (OnePoint.infty_ne_coe _)
      · simp only [hw0, ↓reduceIte] at hx
        have heq := OnePoint.coe_injective hx
        set u := faceSign Γ hconn hdeg f * w ^ faceHalfDeg Γ f
        have hu_ne : u ≠ 0 := mul_ne_zero (faceSign_ne_zero Γ hconn hdeg f) (pow_ne_zero _ hw0)
        have hu_norm : ‖u‖ < 1 := by
          dsimp only [u]; rw [norm_mul, norm_faceSign, one_mul, norm_pow]
          exact pow_lt_one₀ (norm_nonneg w) hw (faceHalfDeg_pos Γ f).ne'
        have hu2 : u ^ 2 = -1 := by
          rw [mpFace_def] at heq
          field_simp [hu_ne] at heq
          linear_combination -heq / 2
        have hnorm1 : ‖u‖ ^ 2 = 1 := by rw [← norm_pow, hu2, norm_neg, norm_one]
        nlinarith [norm_nonneg u]
    | edge ed t ht =>
      rw [belyiGluedMap_edge, toOnePoint_apply, coe_basePt] at hx
      have heq := OnePoint.coe_injective hx
      have hcos0 : Complex.cos (2 * Real.pi * (t : ℂ)) = 0 := by
        split_ifs at heq
        · linear_combination -2 * heq
        · linear_combination 2 * heq
      have hrcos : Real.cos (2 * Real.pi * t) = 0 := by
        have h1 : Complex.cos (2 * Real.pi * (t : ℂ)) =
            ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cos]; push_cast; rfl
        rw [h1] at hcos0
        exact Complex.ofReal_eq_zero.mp hcos0
      have ht_eq : t = 1 / 4 := by
        have ht1 : 0 < t := ht.1
        have hlt : t < 1 / 2 := ht.2
        have hpos : 0 < 2 * Real.pi * t := by nlinarith [Real.pi_pos]
        have hlt_pi : 2 * Real.pi * t < Real.pi := by nlinarith [Real.pi_pos]
        have h2pi : 2 * Real.pi * t = Real.pi / 2 :=
          Real.strictAntiOn_cos.injOn ⟨hpos.le, hlt_pi.le⟩
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            (by rw [hrcos, Real.cos_pi_div_two])
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        nlinarith
      obtain ⟨⟨b, e⟩, rfl⟩ := D.G.edgeOf_surjective ed
      refine ⟨e, ?_⟩
      have hed : D.G.edgeOf (b, e) = D.G.edgeOf (true, e) := by
        cases b
        · exact D.G.edgeOf_edgeRev (true, e)
        · rfl
      exact edge_congr hed ht_eq
  · rintro ⟨e, rfl⟩
    exact belyiGluedMap_midpoint Γ hconn hdeg e

private theorem belyiMidpoint_injective (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    Function.Injective (belyiMidpoint Γ hconn hdeg) := by
  intro e₁ e₂ h
  have hed : (PaperLib.RibbonGraph.ofBipartite Γ).edgeOf (true, e₁) =
      (PaperLib.RibbonGraph.ofBipartite Γ).edgeOf (true, e₂) := (GluedSurface.edge.inj h).1
  rcases (PaperLib.RibbonGraph.ofBipartite Γ).edgeOf_eq_edgeOf_iff.mp hed with h1 | h2
  · exact congrArg Prod.snd h1
  · exfalso
    have : true = false := congrArg Prod.fst h2
    exact Bool.noConfusion this

private def belyiGluedFiberEquiv (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    ((belyiGluedPair Γ hconn hdeg).restrict ⁻¹' {basePt}) ≃ Γ.E :=
  let P := belyiGluedPair Γ hconn hdeg
  let f : Γ.E → (P.restrict ⁻¹' {basePt}) := fun e ↦
    ⟨⟨belyiMidpoint Γ hconn hdeg e,
      ⟨basePt, (belyiGluedMap_midpoint Γ hconn hdeg e).symm.trans
        (congrFun (coe_β_belyiGluedPair Γ hconn hdeg).symm _)⟩⟩,
      by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        apply isOpenEmbedding_toOnePoint.injective
        rw [toOnePoint_apply, P.coe_restrict_apply]
        exact (congrFun (coe_β_belyiGluedPair Γ hconn hdeg) _).trans
          (belyiGluedMap_midpoint Γ hconn hdeg e)⟩
  (Equiv.ofBijective f ⟨
    fun e₁ e₂ h ↦ belyiMidpoint_injective Γ hconn hdeg
      (congrArg (fun z : P.restrict ⁻¹' {basePt} ↦ z.1.1) h),
    fun y ↦ by
      have hy : belyiGluedMap Γ hconn hdeg y.1.1 = toOnePoint basePt := by
        have h1 : P.restrict y.1 = basePt := y.2
        have h2 := congrArg toOnePoint h1
        rw [toOnePoint_apply, P.coe_restrict_apply] at h2
        exact (congrFun (coe_β_belyiGluedPair Γ hconn hdeg) y.1.1).symm.trans h2
      obtain ⟨e, he⟩ := (belyiGluedMap_eq_basePt_iff Γ hconn hdeg y.1.1).mp hy
      exact ⟨e, Subtype.ext (Subtype.ext he.symm)⟩⟩).symm

/-- The degree of `(belyiGluedPair Γ hconn hdeg).β` equals `Fintype.card Γ.E`. -/
theorem degree_belyiGluedPair (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    RiemannSurface.degree (belyiGluedPair Γ hconn hdeg).β = Fintype.card Γ.E :=
  (belyiGluedPair Γ hconn hdeg).degree_β_eq_of_restrict_preimage_singleton_equiv
    ((belyiGluedFiberEquiv Γ hconn hdeg).trans (Fintype.equivFin Γ.E))

/-! ### 2. Explicit Homotopy of the Small Peripheral Loop to `γ0` -/

private def smallRadius : ℝ := (1 - Real.cos (Real.pi / 8)) / 2

private theorem smallRadius_pos : 0 < smallRadius := by
  rw [smallRadius]
  have h1 : Real.cos (Real.pi / 8) < 1 := by
    have hlt : Real.cos (Real.pi / 8) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by positivity)
    simpa using hlt
  linarith

private theorem smallRadius_lt_quarter : smallRadius < 1 / 4 := by
  rw [smallRadius]
  have h1 : Real.cos (Real.pi / 3) < Real.cos (Real.pi / 8) :=
    Real.strictAntiOn_cos ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three] at h1
  linarith

private theorem pi_div_eight_sq_lt : (Real.pi / 8) ^ 2 < 1 / 4 := by
  have hpi : Real.pi < 4 := Real.pi_lt_four
  nlinarith [Real.pi_pos]

private theorem norm_smallLoop_sub_circle_lt (s : ℝ) :
    ‖(1 - cosSqrt (((Real.pi / 8 : ℂ) ^ 2) * Complex.exp (2 * Real.pi * Complex.I * s))) / 2 -
        (smallRadius : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s)‖ < smallRadius := by
  set a : ℝ := (Real.pi / 8) ^ 2
  set e : ℂ := Complex.exp (2 * Real.pi * Complex.I * s)
  have he_norm : ‖e‖ = 1 := by
    have h : 2 * Real.pi * Complex.I * (s : ℂ) = ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    change ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℂ))‖ = 1
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < 1 / 4 := pi_div_eight_sq_lt
  have hnorm_ae : ‖(a : ℂ) * e‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, he_norm, mul_one]
    linarith
  have h1 : ‖cosSqrt ((a : ℂ) * e) - (1 - ((a : ℂ) * e) / 2)‖ ≤ a ^ 2 / 12 := by
    have h := norm_cosSqrt_sub_le hnorm_ae
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, he_norm, mul_one] at h
  have h2 : ‖cosSqrt (a : ℂ) - (1 - (a : ℂ) / 2)‖ ≤ a ^ 2 / 12 := by
    have h := norm_cosSqrt_sub_le (s := (a : ℂ)) (by
      rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]; linarith)
    rwa [Complex.norm_real, Real.norm_of_nonneg ha_pos.le] at h
  have hcos_eq : cosSqrt (a : ℂ) = (Real.cos (Real.pi / 8) : ℂ) := by
    have ha_sq : (a : ℂ) = (((Real.pi / 8 : ℝ) : ℂ) ^ 2) := by dsimp only [a]; push_cast; rfl
    rw [ha_sq, cosSqrt_sq, ← Complex.ofReal_cos]
  have hrad_est : ‖(smallRadius : ℂ) - (a : ℂ) / 4‖ ≤ a ^ 2 / 24 := by
    have hrewrite : (smallRadius : ℂ) - (a : ℂ) / 4 =
        -(cosSqrt (a : ℂ) - (1 - (a : ℂ) / 2)) / 2 := by
      rw [hcos_eq, smallRadius]; push_cast; ring
    rw [hrewrite, norm_div, norm_neg, Complex.norm_ofNat]
    linarith
  have hw_est : ‖(1 - cosSqrt ((a : ℂ) * e)) / 2 - ((a : ℂ) / 4) * e‖ ≤ a ^ 2 / 24 := by
    have hrewrite : (1 - cosSqrt ((a : ℂ) * e)) / 2 - ((a : ℂ) / 4) * e =
        -(cosSqrt ((a : ℂ) * e) - (1 - ((a : ℂ) * e) / 2)) / 2 := by ring
    rw [hrewrite, norm_div, norm_neg, Complex.norm_ofNat]
    linarith
  have hdiff : ‖(1 - cosSqrt ((a : ℂ) * e)) / 2 - (smallRadius : ℂ) * e‖ ≤ a ^ 2 / 12 := by
    have htr : (1 - cosSqrt ((a : ℂ) * e)) / 2 - (smallRadius : ℂ) * e =
        ((1 - cosSqrt ((a : ℂ) * e)) / 2 - ((a : ℂ) / 4) * e) -
          ((smallRadius : ℂ) - (a : ℂ) / 4) * e := by ring
    calc ‖(1 - cosSqrt ((a : ℂ) * e)) / 2 - (smallRadius : ℂ) * e‖
        = ‖((1 - cosSqrt ((a : ℂ) * e)) / 2 - ((a : ℂ) / 4) * e) -
            ((smallRadius : ℂ) - (a : ℂ) / 4) * e‖ := by rw [htr]
      _ ≤ ‖(1 - cosSqrt ((a : ℂ) * e)) / 2 - ((a : ℂ) / 4) * e‖ +
            ‖((smallRadius : ℂ) - (a : ℂ) / 4) * e‖ := norm_sub_le _ _
      _ ≤ a ^ 2 / 24 + a ^ 2 / 24 := by
          rw [norm_mul, he_norm, mul_one]; linarith
      _ = a ^ 2 / 12 := by ring
  have hrad_lb : a / 4 - a ^ 2 / 24 ≤ smallRadius := by
    have hsub := norm_sub_norm_le ((a : ℂ) / 4) (smallRadius : ℂ)
    rw [norm_sub_rev, Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg smallRadius_pos.le] at hsub
    linarith
  have ha_cast : ((Real.pi / 8 : ℂ) ^ 2) = (a : ℂ) := by dsimp only [a]; push_cast; rfl
  rw [ha_cast]
  nlinarith

private def smallBasePt : ThricePuncturedSphere :=
  ⟨(smallRadius : ℂ),
    ⟨Complex.ofReal_ne_zero.mpr smallRadius_pos.ne',
     fun h ↦ by
       have : smallRadius = 1 := Complex.ofReal_injective (by simpa using h)
       linarith [smallRadius_lt_quarter]⟩⟩

private def radialSegPath : Path basePt smallBasePt where
  toFun s :=
    ⟨(((1 - Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (s : ℝ)))) / 2 : ℝ) : ℂ), by
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
      have hs1 : (s : ℝ) ≤ 1 := s.2.2
      have harg_pos : 0 < 2 * Real.pi * (1 / 4 - 3 / 16 * (s : ℝ)) := by
        nlinarith [Real.pi_pos]
      have harg_le : 2 * Real.pi * (1 / 4 - 3 / 16 * (s : ℝ)) ≤ Real.pi / 2 := by
        nlinarith [Real.pi_pos]
      have hcos_lt1 : Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (s : ℝ))) < 1 := by
        have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨harg_pos.le, by linarith [Real.pi_pos]⟩ harg_pos
        simpa using this
      have hcos_nn : 0 ≤ Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (s : ℝ))) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], harg_le⟩
      constructor
      · rw [Complex.ofReal_ne_zero]; linarith
      · intro h
        have h1 : (1 - Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (s : ℝ)))) / 2 = 1 :=
          Complex.ofReal_injective (by simpa using h)
        linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := Subtype.ext (by
    simp only [Set.Icc.coe_zero, mul_zero, sub_zero, coe_basePt]
    have : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]; norm_num)
  target' := Subtype.ext (by
    simp only [Set.Icc.coe_one, mul_one, smallBasePt, smallRadius]
    have : 2 * Real.pi * (1 / 4 - 3 / 16 : ℝ) = Real.pi / 8 := by ring
    rw [this])

private def smallCosSqrtLoop : Path smallBasePt smallBasePt where
  toFun s :=
    ⟨(1 - cosSqrt (((Real.pi / 8 : ℂ) ^ 2) *
        Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))) / 2, by
      have hlt := norm_smallLoop_sub_circle_lt (s : ℝ)
      have he_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((s : ℝ) : ℂ))‖ = 1 := by
        have h : 2 * Real.pi * Complex.I * ((s : ℝ) : ℂ) =
            ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
      have hcirc_norm :
          ‖(smallRadius : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))‖ = smallRadius := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg smallRadius_pos.le, he_norm, mul_one]
      constructor
      · intro h0
        rw [h0, zero_sub, norm_neg, hcirc_norm] at hlt
        exact lt_irrefl _ hlt
      · intro h1
        have htri := norm_sub_norm_le
          ((1 - cosSqrt (((Real.pi / 8 : ℂ) ^ 2) *
            Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))) / 2)
          ((smallRadius : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))
        rw [h1, norm_one, hcirc_norm] at htri
        rw [h1] at hlt
        linarith [smallRadius_lt_quarter]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcs_cont : Continuous cosSqrt :=
      continuous_iff_continuousAt.mpr fun x ↦
        (analyticOnNhd_cosSqrt x (Set.mem_univ x)).continuousAt
    have hcomp : Continuous (fun s : I ↦
        cosSqrt (((Real.pi / 8 : ℂ) ^ 2) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))) :=
      hcs_cont.comp (by fun_prop)
    exact (continuous_const.sub hcomp).div_const 2
  source' := Subtype.ext (by
    simp only [Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      smallBasePt, smallRadius]
    have hpi8 : (Real.pi : ℂ) / 8 = ((Real.pi / 8 : ℝ) : ℂ) := by push_cast; rfl
    rw [cosSqrt_sq, hpi8, ← Complex.ofReal_cos]; push_cast; rfl)
  target' := Subtype.ext (by
    simp only [Set.Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, mul_one,
      smallBasePt, smallRadius]
    have hpi8 : (Real.pi : ℂ) / 8 = ((Real.pi / 8 : ℝ) : ℂ) := by push_cast; rfl
    rw [cosSqrt_sq, hpi8, ← Complex.ofReal_cos]; push_cast; rfl)

private def smallCircleLoop : Path smallBasePt smallBasePt where
  toFun s :=
    ⟨(smallRadius : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)), by
      have he_norm : ‖Complex.exp (2 * Real.pi * Complex.I * ((s : ℝ) : ℂ))‖ = 1 := by
        have h : 2 * Real.pi * Complex.I * ((s : ℝ) : ℂ) =
            ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
      have hnorm : ‖(smallRadius : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))‖ =
          smallRadius := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg smallRadius_pos.le, he_norm, mul_one]
      constructor
      · intro h0; rw [h0, norm_zero] at hnorm; linarith [smallRadius_pos]
      · intro h1; rw [h1, norm_one] at hnorm; linarith [smallRadius_lt_quarter]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _; fun_prop
  source' := Subtype.ext (by simp [smallBasePt])
  target' := Subtype.ext (by simp [smallBasePt, Complex.exp_two_pi_mul_I])

private theorem homotopic_smallCosSqrtLoop_smallCircleLoop :
    smallCosSqrtLoop.Homotopic smallCircleLoop := by
  refine ⟨{
    toFun := fun p ↦
      ⟨(1 - (p.1 : ℝ) : ℂ) * (smallCosSqrtLoop p.2 : ℂ) + (p.1 : ℂ) * (smallCircleLoop p.2 : ℂ), by
        set w : ℂ := (smallCosSqrtLoop p.2 : ℂ)
        set c : ℂ := (smallCircleLoop p.2 : ℂ)
        set τ : ℝ := (p.1 : ℝ)
        have hτ0 : 0 ≤ τ := p.1.2.1
        have hτ1 : τ ≤ 1 := p.1.2.2
        have hlt : ‖w - c‖ < smallRadius := norm_smallLoop_sub_circle_lt (p.2 : ℝ)
        have hc_norm : ‖c‖ = smallRadius := by
          change ‖(smallRadius : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℝ) : ℂ))‖ = _
          have he : ‖Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℝ) : ℂ))‖ = 1 := by
            have h : 2 * Real.pi * Complex.I * ((p.2 : ℝ) : ℂ) =
                ((2 * Real.pi * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [h, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg smallRadius_pos.le, he, mul_one]
        have hrew : (1 - (τ : ℂ)) * w + (τ : ℂ) * c = c + ((1 - τ : ℝ) : ℂ) * (w - c) := by
          push_cast; ring
        have hdist : ‖((1 - τ : ℝ) : ℂ) * (w - c)‖ < smallRadius := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          calc (1 - τ) * ‖w - c‖ ≤ 1 * ‖w - c‖ := by gcongr; linarith
            _ = ‖w - c‖ := one_mul _
            _ < smallRadius := hlt
        rw [hrew]
        constructor
        · intro h0
          have heq : ((1 - τ : ℝ) : ℂ) * (w - c) = -c := eq_neg_of_add_eq_zero_right h0
          rw [heq, norm_neg, hc_norm] at hdist
          exact lt_irrefl _ hdist
        · intro h1
          have htri := norm_add_le c (((1 - τ : ℝ) : ℂ) * (w - c))
          rw [h1, norm_one, hc_norm] at htri
          linarith [smallRadius_lt_quarter]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun p : I × I ↦ (smallCosSqrtLoop p.2 : ℂ)) :=
        continuous_subtype_val.comp (smallCosSqrtLoop.continuous.comp continuous_snd)
      have h2 : Continuous (fun p : I × I ↦ (smallCircleLoop p.2 : ℂ)) :=
        continuous_subtype_val.comp (smallCircleLoop.continuous.comp continuous_snd)
      have ht : Continuous (fun p : I × I ↦ ((p.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      exact ((continuous_const.sub ht).mul h1).add (ht.mul h2)
    map_zero_left := fun s ↦ Subtype.ext (by simp)
    map_one_left := fun s ↦ Subtype.ext (by simp)
    prop' := fun τ s hs ↦ by
      rcases hs with rfl | rfl
      · apply Subtype.ext
        have h1 : (smallCosSqrtLoop 0 : ℂ) = (smallBasePt : ℂ) :=
          congrArg Subtype.val smallCosSqrtLoop.source
        have h2 : (smallCircleLoop 0 : ℂ) = (smallBasePt : ℂ) :=
          congrArg Subtype.val smallCircleLoop.source
        change (1 - ((τ : ℝ) : ℂ)) * (smallCosSqrtLoop 0 : ℂ) +
          ((τ : ℝ) : ℂ) * (smallCircleLoop 0 : ℂ) = (smallCosSqrtLoop 0 : ℂ)
        rw [h1, h2]; ring
      · apply Subtype.ext
        have h1 : (smallCosSqrtLoop 1 : ℂ) = (smallBasePt : ℂ) :=
          congrArg Subtype.val smallCosSqrtLoop.target
        have h2 : (smallCircleLoop 1 : ℂ) = (smallBasePt : ℂ) :=
          congrArg Subtype.val smallCircleLoop.target
        change (1 - ((τ : ℝ) : ℂ)) * (smallCosSqrtLoop 1 : ℂ) +
          ((τ : ℝ) : ℂ) * (smallCircleLoop 1 : ℂ) = (smallCosSqrtLoop 1 : ℂ)
        rw [h1, h2]; ring }⟩

private def radLin (τ : I) : ℝ :=
  (1 - (τ : ℝ)) * smallRadius + (τ : ℝ) * (1 / 2)

private theorem radLin_pos (τ : I) : 0 < radLin τ := by
  dsimp only [radLin]
  have h0 := τ.2.1; have h1 := τ.2.2; have hsr := smallRadius_pos
  have hmin : 0 < min smallRadius (1 / 2 : ℝ) := lt_min hsr (by norm_num)
  nlinarith [min_le_left smallRadius (1 / 2 : ℝ), min_le_right smallRadius (1 / 2 : ℝ)]

private theorem radLin_le (τ : I) : radLin τ ≤ 1 / 2 := by
  dsimp only [radLin]
  have := τ.2.1; have := τ.2.2; have := smallRadius_lt_quarter; nlinarith

private def radPt (τ : I) : ThricePuncturedSphere :=
  ⟨(radLin τ : ℂ), ⟨Complex.ofReal_ne_zero.mpr (radLin_pos τ).ne', fun h ↦ by
    have : radLin τ = 1 := Complex.ofReal_injective (by simpa using h)
    linarith [radLin_le τ]⟩⟩

private def radSeg (τ : I) : Path basePt (radPt τ) where
  toFun s :=
    ⟨(((1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * radLin τ : ℝ) : ℂ), by
      have h1 := s.2.1; have h2 := s.2.2; have h3 := radLin_pos τ; have h4 := radLin_le τ
      have hpos : 0 < (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * radLin τ := by
        have hmin : 0 < min (radLin τ) (1 / 2 : ℝ) := lt_min h3 (by norm_num)
        nlinarith [min_le_left (radLin τ) (1 / 2 : ℝ), min_le_right (radLin τ) (1 / 2 : ℝ)]
      have hlt : (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * radLin τ < 1 := by nlinarith
      constructor
      · exact Complex.ofReal_ne_zero.mpr hpos.ne'
      · intro h
        have : (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * radLin τ = 1 :=
          Complex.ofReal_injective (by simpa using h)
        linarith⟩
  continuous_toFun := by refine Continuous.subtype_mk ?_ _; fun_prop
  source' := Subtype.ext (by simp [coe_basePt])
  target' := Subtype.ext (by simp [radPt])

private def radCirc (τ : I) : Path (radPt τ) (radPt τ) where
  toFun s :=
    ⟨(radLin τ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)), by
      have he : ‖Complex.exp (2 * Real.pi * Complex.I * ((s : ℝ) : ℂ))‖ = 1 := by
        have h : 2 * Real.pi * Complex.I * ((s : ℝ) : ℂ) =
            ((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [h, Complex.norm_exp_ofReal_mul_I]
      have hn : ‖(radLin τ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ))‖ = radLin τ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radLin_pos τ).le, he, mul_one]
      constructor
      · intro h0; rw [h0, norm_zero] at hn; linarith [radLin_pos τ]
      · intro h1; rw [h1, norm_one] at hn; linarith [radLin_le τ]⟩
  continuous_toFun := by refine Continuous.subtype_mk ?_ _; fun_prop
  source' := Subtype.ext (by simp [radPt])
  target' := Subtype.ext (by simp [radPt, Complex.exp_two_pi_mul_I])

private def radLoop (τ : I) : Path basePt basePt :=
  ((radSeg τ).trans (radCirc τ)).trans (radSeg τ).symm

private theorem radLoop_coe_apply (τ s : I) :
    (radLoop τ s : ℂ) =
      if (s : ℝ) ≤ 1 / 2 then
        if (s : ℝ) ≤ 1 / 4 then
          (((1 - 4 * (s : ℝ)) * (1 / 2) + (4 * (s : ℝ)) * radLin τ : ℝ) : ℂ)
        else
          (radLin τ : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((4 * (s : ℝ) - 1 : ℝ) : ℂ))
      else
        (((1 - (2 - 2 * (s : ℝ))) * (1 / 2) + (2 - 2 * (s : ℝ)) * radLin τ : ℝ) : ℂ) := by
  rw [radLoop, Path.trans_apply]
  by_cases hhalf : (s : ℝ) ≤ 1 / 2
  · simp only [hhalf, ↓reduceIte, ↓reduceDIte, Path.trans_apply]
    by_cases hq : (s : ℝ) ≤ 1 / 4
    · have hq' : (2 * (s : ℝ)) ≤ 1 / 2 := by linarith
      simp only [hq, hq', ↓reduceIte, ↓reduceDIte]
      change (((1 - 2 * (2 * (s : ℝ))) * (1 / 2) + (2 * (2 * (s : ℝ))) * radLin τ : ℝ) : ℂ) = _
      push_cast; ring
    · have hq' : ¬ ((2 * (s : ℝ)) ≤ 1 / 2) := by linarith
      simp only [hq, hq', ↓reduceIte, ↓reduceDIte]
      change (radLin τ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((2 * (2 * (s : ℝ)) - 1 : ℝ) : ℂ)) = _
      congr 2; push_cast; ring
  · simp only [hhalf, ↓reduceIte, ↓reduceDIte, Path.symm_apply]
    have h2s : (2 * (s : ℝ) - 1) ∈ I := ⟨by linarith, by linarith [s.2.2]⟩
    change (((1 - ((unitInterval.symm ⟨2 * (s : ℝ) - 1, h2s⟩ : I) : ℝ)) * (1 / 2) +
      ((unitInterval.symm ⟨2 * (s : ℝ) - 1, h2s⟩ : I) : ℝ) * radLin τ : ℝ) : ℂ) = _
    rw [unitInterval.coe_symm_eq]; push_cast; ring

private theorem homotopic_radialSegPath_radSeg0 :
    radialSegPath.Homotopic
      ((radSeg 0).cast rfl (Subtype.ext (by simp [radPt, radLin, smallBasePt]))) := by
  let segLin : Path basePt smallBasePt :=
    (radSeg 0).cast rfl (Subtype.ext (by simp [radPt, radLin, smallBasePt]))
  have hseg_re : ∀ s : I, (segLin s : ℂ).re = (1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * smallRadius :=
    fun s ↦ by
      change ((1 - (s : ℝ)) * (1 / 2) + (s : ℝ) * radLin 0) = _
      simp [radLin]
  have hsr_pos : 0 < smallRadius := smallRadius_pos
  have hsr_lt : smallRadius < 1 / 4 := smallRadius_lt_quarter
  refine ⟨{
    toFun := fun p ↦
      ⟨((1 - (p.1 : ℝ)) * ((radialSegPath p.2 : ℂ).re) +
          (p.1 : ℝ) * ((segLin p.2 : ℂ).re) : ℝ), by
        have hτ0 : (0 : ℝ) ≤ (p.1 : ℝ) := p.1.2.1
        have hτ1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
        have hs0 : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.2.1
        have hs1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
        have hr_pos : 0 < (radialSegPath p.2 : ℂ).re := by
          change 0 < (1 - Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (p.2 : ℝ)))) / 2
          have harg_pos : 0 < 2 * Real.pi * (1 / 4 - 3 / 16 * (p.2 : ℝ)) := by
            nlinarith [Real.pi_pos]
          have harg_le : 2 * Real.pi * (1 / 4 - 3 / 16 * (p.2 : ℝ)) ≤ Real.pi := by
            nlinarith [Real.pi_pos]
          have hcos_lt : Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (p.2 : ℝ))) < 1 := by
            have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
              ⟨harg_pos.le, harg_le⟩ harg_pos
            simpa using this
          linarith
        have hr_lt : (radialSegPath p.2 : ℂ).re < 1 := by
          change (1 - Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (p.2 : ℝ)))) / 2 < 1
          have harg_le : 2 * Real.pi * (1 / 4 - 3 / 16 * (p.2 : ℝ)) ≤ Real.pi / 2 := by
            nlinarith [Real.pi_pos]
          have hcos_nn := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], harg_le⟩
          linarith
        have hl_pos : 0 < (segLin p.2 : ℂ).re := by rw [hseg_re]; nlinarith
        have hl_lt : (segLin p.2 : ℂ).re < 1 := by rw [hseg_re]; nlinarith
        have hpos : 0 < (1 - (p.1 : ℝ)) * (radialSegPath p.2 : ℂ).re +
            (p.1 : ℝ) * (segLin p.2 : ℂ).re := by
          have hmin : 0 < min (radialSegPath p.2 : ℂ).re (segLin p.2 : ℂ).re :=
            lt_min hr_pos hl_pos
          nlinarith [min_le_left (radialSegPath p.2 : ℂ).re (segLin p.2 : ℂ).re,
            min_le_right (radialSegPath p.2 : ℂ).re (segLin p.2 : ℂ).re]
        have hlt : (1 - (p.1 : ℝ)) * (radialSegPath p.2 : ℂ).re +
            (p.1 : ℝ) * (segLin p.2 : ℂ).re < 1 := by
          have hmax : max (radialSegPath p.2 : ℂ).re (segLin p.2 : ℂ).re < 1 :=
            max_lt hr_lt hl_lt
          nlinarith [le_max_left (radialSegPath p.2 : ℂ).re (segLin p.2 : ℂ).re,
            le_max_right (radialSegPath p.2 : ℂ).re (segLin p.2 : ℂ).re]
        constructor
        · exact Complex.ofReal_ne_zero.mpr hpos.ne'
        · intro h
          have h1 : (1 - (p.1 : ℝ)) * (radialSegPath p.2 : ℂ).re +
              (p.1 : ℝ) * (segLin p.2 : ℂ).re = 1 :=
            Complex.ofReal_injective (by simpa using h)
          linarith⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      have h1 : Continuous (fun p : I × I ↦ (radialSegPath p.2 : ℂ).re) :=
        Complex.continuous_re.comp
          (continuous_subtype_val.comp (radialSegPath.continuous.comp continuous_snd))
      have h2 : Continuous (fun p : I × I ↦ (segLin p.2 : ℂ).re) :=
        Complex.continuous_re.comp
          (continuous_subtype_val.comp (segLin.continuous.comp continuous_snd))
      have ht : Continuous (fun p : I × I ↦ (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact Complex.continuous_ofReal.comp (((continuous_const.sub ht).mul h1).add (ht.mul h2))
    map_zero_left := fun s ↦ Subtype.ext (by
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      have him : (radialSegPath s : ℂ).im = 0 := Complex.ofReal_im _
      exact Complex.ext rfl him.symm)
    map_one_left := fun s ↦ Subtype.ext (by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      have him : (segLin s : ℂ).im = 0 := Complex.ofReal_im _
      exact Complex.ext rfl him.symm)
    prop' := fun τ s hs ↦ by
      rcases hs with rfl | rfl
      · apply Subtype.ext
        change (((1 - (τ : ℝ)) * (radialSegPath 0 : ℂ).re +
          (τ : ℝ) * (segLin 0 : ℂ).re : ℝ) : ℂ) = (radialSegPath 0 : ℂ)
        rw [radialSegPath.source, segLin.source]
        simp only [coe_basePt, Complex.div_ofNat_re, Complex.one_re]
        push_cast; ring
      · apply Subtype.ext
        change (((1 - (τ : ℝ)) * (radialSegPath 1 : ℂ).re +
          (τ : ℝ) * (segLin 1 : ℂ).re : ℝ) : ℂ) = (radialSegPath 1 : ℂ)
        rw [radialSegPath.target, segLin.target]
        simp only [smallBasePt, Complex.ofReal_re]
        push_cast; ring }⟩

private theorem homotopic_radLoop_zero_one : (radLoop 0).Homotopic (radLoop 1) := by
  have hcont_loop : Continuous (fun p : I × I ↦ radLoop p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    let f1 : I × I → ℂ := fun p ↦
      (((1 - 4 * (p.2 : ℝ)) * (1 / 2) + (4 * (p.2 : ℝ)) * radLin p.1 : ℝ) : ℂ)
    let f2 : I × I → ℂ := fun p ↦
      (radLin p.1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((4 * (p.2 : ℝ) - 1 : ℝ) : ℂ))
    let f3 : I × I → ℂ := fun p ↦
      (((1 - (2 - 2 * (p.2 : ℝ))) * (1 / 2) + (2 - 2 * (p.2 : ℝ)) * radLin p.1 : ℝ) : ℂ)
    have hf1 : Continuous f1 := by dsimp only [f1, radLin]; fun_prop
    have hf2 : Continuous f2 := by dsimp only [f2, radLin]; fun_prop
    have hf3 : Continuous f3 := by dsimp only [f3, radLin]; fun_prop
    have h12 : ∀ p : I × I, (p.2 : ℝ) = 1 / 4 → f1 p = f2 p := fun p hp ↦ by
      simp [f1, f2, hp]
    have h23 : ∀ p : I × I, (p.2 : ℝ) = 1 / 2 → f2 p = f3 p := fun p hp ↦ by
      dsimp only [f2, f3]
      rw [hp]
      have harg : (4 * (1 / 2 : ℝ) - 1 : ℝ) = 1 := by norm_num
      rw [harg, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, mul_one]
      norm_num
    let g12 : I × I → ℂ := fun p ↦ if (p.2 : ℝ) ≤ 1 / 4 then f1 p else f2 p
    have hg12 : Continuous g12 := Continuous.if_le hf1 hf2
      (continuous_subtype_val.comp continuous_snd) continuous_const h12
    let g123 : I × I → ℂ := fun p ↦ if (p.2 : ℝ) ≤ 1 / 2 then g12 p else f3 p
    have hg123 : Continuous g123 := Continuous.if_le hg12 hf3
      (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp ↦ by
        have hnot : ¬ ((p.2 : ℝ) ≤ 1 / 4) := by linarith
        simp only [g12, hnot, ↓reduceIte]
        exact h23 p hp
    exact hg123.congr fun p ↦ (radLoop_coe_apply p.1 p.2).symm
  exact ⟨{
    toFun := fun p ↦ radLoop p.1 p.2
    continuous_toFun := hcont_loop
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl
    prop' := fun τ s hs ↦ by
      rcases hs with rfl | rfl
      · exact (radLoop τ).source.trans (radLoop 0).source.symm
      · exact (radLoop τ).target.trans (radLoop 0).target.symm }⟩

private theorem homotopic_conjugate_smallCircleLoop_γ0 :
    ((radialSegPath.trans smallCircleLoop).trans radialSegPath.symm).Homotopic γ0 := by
  let hpt : smallBasePt = radPt 0 := Subtype.ext (by simp [radPt, radLin, smallBasePt])
  let segLin : Path basePt smallBasePt := (radSeg 0).cast rfl hpt
  have hseg : radialSegPath.Homotopic segLin := homotopic_radialSegPath_radSeg0
  have h0_eq : radLoop 0 = (segLin.trans smallCircleLoop).trans segLin.symm := by
    refine Path.ext (funext fun s ↦ Subtype.ext ?_)
    rw [radLoop_coe_apply 0 s]
    have hrad0 : radLin 0 = smallRadius := by simp [radLin]
    rw [hrad0, Path.trans_apply]
    by_cases hhalf : (s : ℝ) ≤ 1 / 2
    · simp only [hhalf, ↓reduceIte, ↓reduceDIte, Path.trans_apply]
      by_cases hq : (s : ℝ) ≤ 1 / 4
      · have hq' : (2 * (s : ℝ)) ≤ 1 / 2 := by linarith
        simp only [hq, hq', ↓reduceIte, ↓reduceDIte]
        change _ = (((1 - 2 * (2 * (s : ℝ))) * (1 / 2) +
          (2 * (2 * (s : ℝ))) * radLin 0 : ℝ) : ℂ)
        rw [hrad0]; push_cast; ring
      · have hq' : ¬ ((2 * (s : ℝ)) ≤ 1 / 2) := by linarith
        simp only [hq, hq', ↓reduceIte, ↓reduceDIte]
        change _ = (smallRadius : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((2 * (2 * (s : ℝ)) - 1 : ℝ) : ℂ))
        congr 2; push_cast; ring
    · simp only [hhalf, ↓reduceIte, ↓reduceDIte, Path.symm_apply]
      have h2s : (2 * (s : ℝ) - 1) ∈ I := ⟨by linarith, by linarith [s.2.2]⟩
      change _ = (((1 - ((unitInterval.symm ⟨2 * (s : ℝ) - 1, h2s⟩ : I) : ℝ)) * (1 / 2) +
        ((unitInterval.symm ⟨2 * (s : ℝ) - 1, h2s⟩ : I) : ℝ) * radLin 0 : ℝ) : ℂ)
      rw [hrad0, unitInterval.coe_symm_eq]; push_cast; ring
  have h1_eq : radLoop 1 = ((Path.refl basePt).trans γ0).trans (Path.refl basePt).symm := by
    refine Path.ext (funext fun s ↦ Subtype.ext ?_)
    rw [radLoop_coe_apply 1 s]
    have hrad1 : radLin 1 = 1 / 2 := by simp [radLin]
    rw [hrad1, Path.trans_apply]
    by_cases hhalf : (s : ℝ) ≤ 1 / 2
    · simp only [hhalf, ↓reduceIte, ↓reduceDIte, Path.trans_apply]
      by_cases hq : (s : ℝ) ≤ 1 / 4
      · have hq' : (2 * (s : ℝ)) ≤ 1 / 2 := by linarith
        simp only [hq, hq', ↓reduceIte, ↓reduceDIte, Path.refl_apply, coe_basePt]
        push_cast; ring
      · have hq' : ¬ ((2 * (s : ℝ)) ≤ 1 / 2) := by linarith
        simp only [hq, hq', ↓reduceIte, ↓reduceDIte, coe_γ0_eq_exp]
        congr 1
        · push_cast; ring
        · congr 1; push_cast; ring
    · simp only [hhalf, ↓reduceIte, ↓reduceDIte, Path.symm_apply, Function.comp_apply,
        Path.refl_apply, coe_basePt]
      push_cast; ring
  have hstep1 : ((radialSegPath.trans smallCircleLoop).trans radialSegPath.symm).Homotopic
      ((segLin.trans smallCircleLoop).trans segLin.symm) :=
    (hseg.hcomp (Path.Homotopic.refl smallCircleLoop)).hcomp hseg.symm₂
  have hstep2 : ((segLin.trans smallCircleLoop).trans segLin.symm).Homotopic
      (((Path.refl basePt).trans γ0).trans (Path.refl basePt).symm) := by
    rw [← h0_eq, ← h1_eq]; exact homotopic_radLoop_zero_one
  have hstep3 : (((Path.refl basePt).trans γ0).trans (Path.refl basePt).symm).Homotopic γ0 := by
    have ha : ((Path.refl basePt).trans γ0).Homotopic γ0 := Path.Homotopic.refl_trans γ0
    have hb : (Path.refl basePt).symm = Path.refl basePt := by ext; rfl
    rw [hb]
    exact (ha.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_refl γ0)
  exact hstep1.trans (hstep2.trans hstep3)

private theorem homotopic_belyiBlackLoop_γ0 :
    ((radialSegPath.trans smallCosSqrtLoop).trans radialSegPath.symm).Homotopic γ0 :=
  (((Path.Homotopic.refl radialSegPath).hcomp homotopic_smallCosSqrtLoop_smallCircleLoop).hcomp
    (Path.Homotopic.refl radialSegPath.symm)).trans homotopic_conjugate_smallCircleLoop_γ0

/-! ### 3. Path Lifts on `GluedSurface` and Monodromy Triple Identification -/

private theorem finRotate_val {k : ℕ} (hk : 0 < k) (j : Fin k) :
    (finRotate k j).1 = if j.1 + 1 < k then j.1 + 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  by_cases hlt : j.1 + 1 < m + 1
  · simp only [hlt, ↓reduceIte]
    have hlt' : j.1 < m := by omega
    have h1 := finRotate_of_lt (k := j) hlt'
    rw [h1]
  · simp only [hlt, ↓reduceIte]
    have hj : j = Fin.last m := Fin.ext (show j.1 = m by omega)
    rw [hj, finRotate_last]; rfl

private theorem monodromy_belyiGluedPair_periph (Γ : BipartiteRibbonGraph.{0})
    (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v)
    (b : Bool) (e : Γ.E) :
    (belyiGluedPair Γ hconn hdeg).isCoveringMap_restrict.monodromyPerm basePt
        (if b then periph0 else periph1)
        ((belyiGluedFiberEquiv Γ hconn hdeg).symm e) =
      (belyiGluedFiberEquiv Γ hconn hdeg).symm (if b then Γ.rotB e else Γ.rotW e) := by
  let D := belyiGluedRibbon Γ hconn hdeg
  let P := belyiGluedPair Γ hconn hdeg
  set d : D.G.D := (b, e)
  set d' : D.G.D := D.G.rot d
  have hd'_eq : d' = (b, if b then Γ.rotB e else Γ.rotW e) := by cases b <;> rfl
  set v : D.G.Vertex := D.G.vertexOf d
  set k : ℕ := D.G.vertexDegree v
  have hk_pos : 0 < k := D.G.vertexDegree_pos v
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  obtain ⟨j, hj, _⟩ := D.existsUnique_vertDart d
  have hj_rot : D.vertDart v (finRotate k j) = d' := by
    rw [← D.rot_vertDart v j, hj]
  have hv_col : belyiVertColor Γ v = b := belyiVertColor_vertexOf Γ b e
  have hflat : D.flatRad = 1 / 8 := belyiGluedRibbon_flatRad Γ hconn hdeg
  have ht0_lt : (1 / 16 : ℝ) < D.flatRad := by rw [hflat]; norm_num
  have hr_lt : (1 / 16 : ℝ) ^ ((2 : ℝ) / (k : ℝ)) < D.vertRad v := by
    rw [GluedSurface.vertRad_eq]
    exact Real.rpow_lt_rpow (by norm_num) ht0_lt (by positivity)
  let xStart : GluedSurface D := belyiMidpoint Γ hconn hdeg e
  let xEnd : GluedSurface D := belyiMidpoint Γ hconn hdeg (if b then Γ.rotB e else Γ.rotW e)
  let xMid1 : GluedSurface D :=
    GluedSurface.dartEdgePoint D d (t := 1 / 16) (by rw [belyiGluedRibbon_w]; norm_num)
  let xMid2 : GluedSurface D :=
    GluedSurface.dartEdgePoint D d' (t := 1 / 16) (by rw [belyiGluedRibbon_w]; norm_num)
  have hseg_cont : ∀ (d₀ : D.G.D) (f : I → ℝ) (hf : Continuous f)
      (hfb : ∀ s : I, 0 < f s ∧ f s < D.w (D.G.edgeOf d₀)),
      Continuous (fun s : I ↦ GluedSurface.dartEdgePoint D d₀ (hfb s)) := by
    intro d₀ f hf hfb
    let e₀ := D.G.edgeOf d₀
    have hcont_emb : Continuous (GluedSurface.edgeEmbed D e₀) :=
      (GluedSurface.gluedChart D (.edge e₀)).continuousOn_symm.comp_continuous
        continuous_subtype_val (fun z ↦ by
          rw [GluedSurface.gluedChart_target]; exact z.2) |>.congr fun z ↦ by
        dsimp only [Function.comp_apply]
        rw [GluedSurface.gluedChart_symm_apply D (.edge e₀) z.2, GluedSurface.gluedEmbed_edge]
    by_cases hc : d₀ = D.edgeCanonDart e₀
    · refine (hcont_emb.comp (Continuous.subtype_mk (Complex.continuous_ofReal.comp hf)
        fun s ↦ (GluedSurface.mem_chartDom_edge D e₀ _).mpr
          ⟨by dsimp only [Function.comp_apply]; rw [Complex.ofReal_re]; exact (hfb s).1,
           by dsimp only [Function.comp_apply]; rw [Complex.ofReal_re]; exact (hfb s).2⟩)).congr
        fun s ↦ ?_
      dsimp only [Function.comp_apply]
      rw [GluedSurface.dartEdgePoint_of_eq D hc,
        GluedSurface.edgeEmbed_of_im_zero D e₀ _ (by simp)]
      exact edge_congr rfl (by simp)
    · refine (hcont_emb.comp (Continuous.subtype_mk
        (Complex.continuous_ofReal.comp (continuous_const (y := D.w e₀) |>.sub hf))
        fun s ↦ (GluedSurface.mem_chartDom_edge D e₀ _).mpr
          ⟨by dsimp only [Function.comp_apply, Pi.sub_apply]
              rw [Complex.ofReal_re]; linarith [(hfb s).2],
           by dsimp only [Function.comp_apply, Pi.sub_apply]
              rw [Complex.ofReal_re]; linarith [(hfb s).1]⟩)).congr fun s ↦ ?_
      dsimp only [Function.comp_apply, Pi.sub_apply]
      rw [GluedSurface.dartEdgePoint_of_ne D hc,
        GluedSurface.edgeEmbed_of_im_zero D e₀ _ (by simp)]
      exact edge_congr rfl (by simp [e₀])
  let p1 : Path xStart xMid1 :=
    { toFun := fun s ↦ GluedSurface.dartEdgePoint D d (t := 1 / 4 - 3 / 16 * (s : ℝ))
        ⟨by have := s.2.1; have := s.2.2; nlinarith,
         by rw [belyiGluedRibbon_w]; have := s.2.1; have := s.2.2; nlinarith⟩
      continuous_toFun := hseg_cont d _ (by fun_prop) _
      source' := by
        simp only [Set.Icc.coe_zero, mul_zero, sub_zero, xStart, belyiMidpoint]
        have hed : D.G.edgeOf d = D.G.edgeOf (true, e) := by
          cases b
          · exact D.G.edgeOf_edgeRev (true, e)
          · rfl
        by_cases hc : d = D.edgeCanonDart (D.G.edgeOf d)
        · rw [GluedSurface.dartEdgePoint_of_eq D hc]; exact edge_congr hed rfl
        · rw [GluedSurface.dartEdgePoint_of_ne D hc]
          have hw : D.w (D.G.edgeOf d) - 1 / 4 = 1 / 4 := by rw [belyiGluedRibbon_w]; norm_num
          exact edge_congr hed hw
      target' := by
        simp only [Set.Icc.coe_one, mul_one, xMid1]; norm_num }
  let r : ℝ := (1 / 16 : ℝ) ^ ((2 : ℝ) / (k : ℝ))
  let zArc : I → ℂ := fun s ↦
    (r : ℂ) * Complex.exp (Complex.I * ((2 * Real.pi * ((j : ℝ) + (s : ℝ)) / (k : ℝ) : ℝ) : ℂ))
  have hzArc_dom : ∀ s : I, zArc s ∈ GluedSurface.chartDom D (.vert v) := fun s ↦ by
    rw [GluedSurface.mem_chartDom_vert, mem_ball_zero_iff]
    have hexp : ‖Complex.exp (Complex.I *
        ((2 * Real.pi * ((j : ℝ) + (s : ℝ)) / (k : ℝ) : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hexp, mul_one]
    exact hr_lt
  have hcont_vert : Continuous (GluedSurface.vertEmbed D v) :=
    (GluedSurface.gluedChart D (.vert v)).continuousOn_symm.comp_continuous
      continuous_subtype_val (fun z ↦ by rw [GluedSurface.gluedChart_target]; exact z.2)
      |>.congr fun z ↦ by
        dsimp only [Function.comp_apply]
        rw [GluedSurface.gluedChart_symm_apply D (.vert v) z.2, GluedSurface.gluedEmbed_vert]
  have hr_eq : (r : ℂ) = Complex.exp (2 / (k : ℂ) * Complex.log ((1 / 16 : ℝ) : ℂ)) := by
    dsimp only [r]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 16), Complex.ofReal_exp,
      Complex.ofReal_mul, ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 16)]
    congr 1; push_cast; ring
  have hzArc0 : zArc 0 = sectorCoord k j ((1 / 16 : ℝ) : ℂ) := by
    rw [sectorCoord_def]
    simp only [zArc, Set.Icc.coe_zero, add_zero]
    rw [mul_comm, hr_eq]
  have hzArc1 : zArc 1 = sectorCoord k (finRotate k j) ((1 / 16 : ℝ) : ℂ) := by
    rw [sectorCoord_def]
    simp only [zArc, Set.Icc.coe_one]
    rw [mul_comm, hr_eq]
    congr 1
    rw [finRotate_val hk_pos]
    split_ifs with hlt
    · congr 1; push_cast; ring
    · have hjlast : (j : ℕ) + 1 = k := by omega
      have h1 : Complex.I * ((2 * Real.pi * ((j : ℝ) + 1) / (k : ℝ) : ℝ) : ℂ) =
          2 * Real.pi * Complex.I := by
        have hjR : (j : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hjlast
        rw [hjR]; push_cast; field_simp [hkC]
      rw [h1, Complex.exp_two_pi_mul_I]
      simp
  let p2 : Path xMid1 xMid2 :=
    { toFun := fun s ↦ GluedSurface.vertEmbed D v ⟨zArc s, hzArc_dom s⟩
      continuous_toFun := hcont_vert.comp (Continuous.subtype_mk (by dsimp only [zArc]; fun_prop) _)
      source' := by
        rw [GluedSurface.vertEmbed_eq_ray_of_val D j ⟨by norm_num, ht0_lt⟩ hzArc0]
        exact GluedSurface.dartEdgePoint_congr D hj rfl
      target' := by
        rw [GluedSurface.vertEmbed_eq_ray_of_val D (finRotate k j) ⟨by norm_num, ht0_lt⟩ hzArc1]
        exact GluedSurface.dartEdgePoint_congr D hj_rot rfl }
  let p3 : Path xMid2 xEnd :=
    { toFun := fun s ↦ GluedSurface.dartEdgePoint D d' (t := 1 / 16 + 3 / 16 * (s : ℝ))
        ⟨by have := s.2.1; have := s.2.2; nlinarith,
         by rw [belyiGluedRibbon_w]; have := s.2.1; have := s.2.2; nlinarith⟩
      continuous_toFun := hseg_cont d' _ (by fun_prop) _
      source' := by simp only [Set.Icc.coe_zero, mul_zero, add_zero, xMid2]
      target' := by
        have hval : (1 / 16 : ℝ) + 3 / 16 * 1 = 1 / 4 := by norm_num
        simp only [Set.Icc.coe_one, hval, xEnd, belyiMidpoint]
        have hed : D.G.edgeOf d' = D.G.edgeOf (true, if b then Γ.rotB e else Γ.rotW e) := by
          rw [hd'_eq]
          cases b
          · exact D.G.edgeOf_edgeRev (true, Γ.rotW e)
          · rfl
        by_cases hc : d' = D.edgeCanonDart (D.G.edgeOf d')
        · rw [GluedSurface.dartEdgePoint_of_eq D hc]; exact edge_congr hed rfl
        · rw [GluedSurface.dartEdgePoint_of_ne D hc]
          have hw : D.w (D.G.edgeOf d') - 1 / 4 = 1 / 4 := by rw [belyiGluedRibbon_w]; norm_num
          exact edge_congr hed hw }
  let pAll : Path xStart xEnd := (p1.trans p2).trans p3
  let baseLoop : Path basePt basePt :=
    (radialSegPath.trans smallCosSqrtLoop).trans radialSegPath.symm
  let targetLoop : Path basePt basePt :=
    if b then baseLoop
    else (baseLoop.map mob01.continuous).cast mob01_basePt.symm mob01_basePt.symm
  have hp1_map : ∀ s : I, belyiGluedMap Γ hconn hdeg (p1 s) =
      toOnePoint (if b then radialSegPath s else mob01 (radialSegPath s)) := fun s ↦ by
    change belyiGluedMap Γ hconn hdeg (GluedSurface.dartEdgePoint D d _) = _
    rw [belyiGluedMap_dartEdgePoint]
    have hd_fst : d.1 = b := rfl
    have hcos_eq : Complex.cos (2 * Real.pi * ((1 / 4 - 3 / 16 * (s : ℝ) : ℝ) : ℂ)) =
        ((Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (s : ℝ))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos]; push_cast; rfl
    rw [hd_fst, hcos_eq]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, toOnePoint_apply, coe_mob01]
      change ((_ : ℂ) : OnePoint ℂ) =
        ((1 - ((1 - Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (s : ℝ)))) / 2 : ℝ) : ℂ) :
          OnePoint ℂ)
      congr 1; push_cast; ring
    · simp only [↓reduceIte, toOnePoint_apply]
      change ((_ : ℂ) : OnePoint ℂ) =
        ((((1 - Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (s : ℝ)))) / 2 : ℝ) : ℂ) :
          OnePoint ℂ)
      congr 1; push_cast; ring
  have hp2_map : ∀ s : I, belyiGluedMap Γ hconn hdeg (p2 s) =
      toOnePoint (if b then smallCosSqrtLoop s else mob01 (smallCosSqrtLoop s)) := fun s ↦ by
    change belyiGluedMap Γ hconn hdeg (GluedSurface.vertEmbed D v ⟨zArc s, hzArc_dom s⟩) = _
    rw [belyiGluedMap_vertEmbed, hv_col]
    have hz_pow : zArc s ^ k =
        ((1 / 16 : ℂ) ^ 2) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) := by
      dsimp only [zArc, r]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hrk : (((1 / 16 : ℝ) ^ ((2 : ℝ) / (k : ℝ)) : ℝ) : ℂ) ^ k = (1 / 16 : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have hexp : (2 : ℝ) / (k : ℝ) * (k : ℝ) = 2 := by
          have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
          field_simp [hkR]
        rw [hexp, Real.rpow_two]; push_cast; rfl
      have harg : (k : ℂ) *
          (Complex.I * ((2 * Real.pi * ((j : ℝ) + (s : ℝ)) / (k : ℝ) : ℝ) : ℂ)) =
          (j : ℕ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I * (s : ℝ) := by
        push_cast; field_simp [hkC]
      rw [hrk, harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow,
        one_mul]
    have hcoeff : (2 * Real.pi : ℂ) ^ 2 * zArc s ^ k =
        ((Real.pi / 8 : ℂ) ^ 2) * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) := by
      rw [hz_pow]; ring
    change ((if b then (1 - cosSqrt ((2 * Real.pi : ℂ) ^ 2 * zArc s ^ k)) / 2
      else (1 + cosSqrt ((2 * Real.pi : ℂ) ^ 2 * zArc s ^ k)) / 2 : ℂ) : OnePoint ℂ) = _
    rw [hcoeff]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, toOnePoint_apply, coe_mob01]
      change ((_ : ℂ) : OnePoint ℂ) =
        ((1 - (1 - cosSqrt (((Real.pi / 8 : ℂ) ^ 2) *
          Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)))) / 2 : ℂ) : OnePoint ℂ)
      congr 1; ring
    · simp only [↓reduceIte, toOnePoint_apply]; rfl
  have hp3_map : ∀ s : I, belyiGluedMap Γ hconn hdeg (p3 s) =
      toOnePoint (if b then radialSegPath.symm s else mob01 (radialSegPath.symm s)) := fun s ↦ by
    change belyiGluedMap Γ hconn hdeg (GluedSurface.dartEdgePoint D d' _) = _
    rw [belyiGluedMap_dartEdgePoint]
    have hd'_fst : d'.1 = b := by rw [hd'_eq]
    have harg : (1 / 16 : ℝ) + 3 / 16 * (s : ℝ) = 1 / 4 - 3 / 16 * (1 - (s : ℝ)) := by ring
    have hcos_eq : Complex.cos (2 * Real.pi * ((1 / 16 + 3 / 16 * (s : ℝ) : ℝ) : ℂ)) =
        ((Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (1 - (s : ℝ)))) : ℝ) : ℂ) := by
      rw [harg, Complex.ofReal_cos]; push_cast; rfl
    rw [hd'_fst, hcos_eq]
    have hsym_val : ((radialSegPath.symm s : ThricePuncturedSphere) : ℂ) =
        (((1 - Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * (1 - (s : ℝ))))) / 2 : ℝ) : ℂ) := by
      rw [Path.symm_apply]
      change (((1 - Real.cos (2 * Real.pi * (1 / 4 - 3 / 16 * ((unitInterval.symm s : I) : ℝ)))) /
        2 : ℝ) : ℂ) = _
      rw [unitInterval.coe_symm_eq]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, toOnePoint_apply, coe_mob01, hsym_val]
      congr 1; push_cast; ring
    · simp only [↓reduceIte, toOnePoint_apply, hsym_val]
      congr 1; push_cast; ring
  have hpAll_map : ∀ s : I, belyiGluedMap Γ hconn hdeg (pAll s) = toOnePoint (targetLoop s) := by
    intro s
    dsimp only [pAll, targetLoop, baseLoop]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Path.cast_coe, Path.map_coe, Function.comp_apply,
        Path.trans_apply]
      split_ifs with h1 h2
      · exact hp1_map _
      · exact hp2_map _
      · exact hp3_map _
    · simp only [↓reduceIte, Path.trans_apply]
      split_ifs with h1 h2
      · exact hp1_map _
      · exact hp2_map _
      · exact hp3_map _
  let ex : P.restrict ⁻¹' {basePt} := (belyiGluedFiberEquiv Γ hconn hdeg).symm e
  let ey : P.restrict ⁻¹' {basePt} :=
    (belyiGluedFiberEquiv Γ hconn hdeg).symm (if b then Γ.rotB e else Γ.rotW e)
  have hex_val : ex.1.1 = xStart := rfl
  have hey_val : ey.1.1 = xEnd := rfl
  let pLift : Path ex.1 ey.1 :=
    { toFun := fun s ↦ ⟨pAll s, ⟨targetLoop s, by
        rw [coe_β_belyiGluedPair, hpAll_map]⟩⟩
      continuous_toFun := Continuous.subtype_mk pAll.continuous _
      source' := Subtype.ext (pAll.source.trans hex_val.symm)
      target' := Subtype.ext (pAll.target.trans hey_val.symm) }
  have hex : P.restrict ex.1 = basePt := ex.2
  have hey : P.restrict ey.1 = basePt := ey.2
  have hpLift_proj : pLift.map P.isCoveringMap_restrict.continuous =
      targetLoop.cast hex hey := by
    refine Path.ext (funext fun s ↦ isOpenEmbedding_toOnePoint.injective ?_)
    change toOnePoint (P.restrict (pLift s)) = toOnePoint (targetLoop s)
    rw [toOnePoint_apply, P.coe_restrict_apply]
    exact (congrFun (coe_β_belyiGluedPair Γ hconn hdeg) _).trans (hpAll_map s)
  have htarget_hom : targetLoop.Homotopic (if b then γ0 else γ1) := by
    dsimp only [targetLoop]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨H⟩ := homotopic_belyiBlackLoop_γ0
      refine ⟨{
        toFun := fun p ↦ mob01 (H p)
        continuous_toFun := mob01.continuous.comp H.continuous
        map_zero_left := fun s ↦ congrArg mob01 (H.map_zero_left s)
        map_one_left := fun s ↦ (congrArg mob01 (H.map_one_left s)).trans (mob01_γ0 s)
        prop' := fun τ s hs ↦ by
          rcases hs with rfl | rfl
          · exact congrArg mob01 (H.prop' τ 0 (Or.inl rfl))
          · exact congrArg mob01 (H.prop' τ 1 (Or.inr rfl)) }⟩
    · simpa using homotopic_belyiBlackLoop_γ0
  have hmono_eq : P.isCoveringMap_restrict.monodromy ⟦if b then γ0 else γ1⟧ ex = ey := by
    refine P.isCoveringMap_restrict.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk pLift) ?_
    change (Path.Homotopic.Quotient.mk pLift).map
        ⟨P.restrict, P.isCoveringMap_restrict.continuous⟩ =
      (Path.Homotopic.Quotient.mk (if b then γ0 else γ1)).cast hex hey
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast, hpLift_proj]
    obtain ⟨H⟩ := htarget_hom
    exact Quotient.sound ⟨{
      toFun := fun p ↦ H p
      continuous_toFun := H.continuous
      map_zero_left := fun s ↦ H.map_zero_left s
      map_one_left := fun s ↦ H.map_one_left s
      prop' := fun τ s hs ↦ H.prop' τ s hs }⟩
  change P.isCoveringMap_restrict.monodromyPerm basePt (if b then periph0 else periph1) ex = ey
  rw [IsCoveringMap.coe_monodromyPerm]
  have hperiph_hom : (if b then periph0 else periph1).asHom = ⟦if b then γ0 else γ1⟧ := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, periph1_def]; rfl
    · simp only [↓reduceIte, periph0_def]; rfl
  rw [hperiph_hom]
  exact hmono_eq

/-- **Grothendieck--Belyi identification of `belyiGluedPair`**: under
`AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph`, the isomorphism class of
`belyiGluedPair Γ hconn hdeg` corresponds to the isomorphism class of `Γ`. -/
theorem isoClassEquivBipartiteRibbonGraph_belyiGluedPair
    (Γ : BipartiteRibbonGraph.{0}) (hconn : Γ.IsConnected)
    (hdeg : ∀ v : (PaperLib.RibbonGraph.ofBipartite Γ).Vertex,
      2 ≤ (PaperLib.RibbonGraph.ofBipartite Γ).vertexDegree v) :
    AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph (Fintype.card Γ.E)
        ⟦⟨belyiGluedPair Γ hconn hdeg, degree_belyiGluedPair Γ hconn hdeg⟩⟧ =
      Quotient.mk (BipartiteRibbonGraph.connectedIsoSetoid (Fintype.card Γ.E))
        ⟨⟨Γ, rfl⟩, hconn⟩ := by
  let P := belyiGluedPair Γ hconn hdeg
  let νΓ : Γ.E ≃ Fin (Fintype.card Γ.E) := Fintype.equivFin Γ.E
  let νP : P.restrict ⁻¹' {basePt} ≃ Fin (Fintype.card Γ.E) :=
    (belyiGluedFiberEquiv Γ hconn hdeg).trans νΓ
  apply (BipartiteRibbonGraph.connectedIsoClassEquiv (Fintype.card Γ.E)).injective
  rw [AnalyticBelyiPair.isoClassEquivBipartiteRibbonGraph_def, Equiv.trans_apply,
    Equiv.apply_symm_apply,
    AnalyticBelyiPair.isoClassEquivConnectedIsoClass_mk ⟨P, degree_belyiGluedPair Γ hconn hdeg⟩ νP,
    BipartiteRibbonGraph.connectedIsoClassEquiv_mk ⟨⟨Γ, rfl⟩, hconn⟩ νΓ]
  congr 1
  apply Subtype.ext
  apply PermutationTriple.ext_of_two
  · rw [IsCoveringMap.monodromyTriple_σ0, BipartiteRibbonGraph.toPermutationTriple_σ0]
    ext i
    simp only [Equiv.permCongr_apply, νP, Equiv.trans_apply, Equiv.symm_trans_apply]
    have h0 := monodromy_belyiGluedPair_periph Γ hconn hdeg true (νΓ.symm i)
    simp only [↓reduceIte] at h0
    rw [h0, (belyiGluedFiberEquiv Γ hconn hdeg).apply_symm_apply]
  · rw [IsCoveringMap.monodromyTriple_σ1, BipartiteRibbonGraph.toPermutationTriple_σ1]
    ext i
    simp only [Equiv.permCongr_apply, νP, Equiv.trans_apply, Equiv.symm_trans_apply]
    have h1 := monodromy_belyiGluedPair_periph Γ hconn hdeg false (νΓ.symm i)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rw [h1, (belyiGluedFiberEquiv Γ hconn hdeg).apply_symm_apply]

end TauCeti.RiemannSurface
