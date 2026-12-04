/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.BoundaryOscillation
public import PaperLib.Analysis.PolyhedralSteklovRegularity.PolyhedralShift
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SectorMode
public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceSpectrum
public import PaperLib.Analysis.PolyhedralSteklovRegularity.VariableSteklov
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.PolyhedralSteklovRegularity.LipschitzTrace
import PaperLib.Analysis.PolyhedralSteklovRegularity.CostabelTraceProof
import PaperLib.Analysis.PolyhedralSteklovRegularity.BoundaryContinuity
import PaperLib.Analysis.PolyhedralSteklovRegularity.ConvexSteklovShift
import PaperLib.Analysis.PolyhedralSteklovRegularity.SavareRobinProof
import PaperLib.Analysis.PolyhedralSteklovRegularity.SavareShift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Gagliardo Trace-Extension, Dauge--Grisvard Polyhedral Shift, and Savar\'e--Costabel Regularity

Four canonical proved elliptic boundary-regularity pillar `megatheorem`s on bounded Lipschitz and
polyhedral domains in `WithLp 2 (ℝ × E)` (`\dim E \ge 1`), with unmarked (under standard Lean
axioms)
base-case
witnesses, hypothesis-sharpness counterexamples, and `@[megatheorem_corollary]` consequences.

## Main declarations
* Base cases and sharpness witnesses (under standard Lean axioms) (`*_pureZFC`, unmarked):
  Gagliardo,
  DGJK, Savar\'e
  (including the non-constant smooth `\cosh(x)` witness on `unitSquareOpens`), and Costabel.
* Pillar `megatheorem`s: `TauCeti.gagliardo_lipschitz_trace_extension`,
  `TauCeti.daugeGrisvardJerisonKenig_polyhedral_steklov_regularity`,
  `TauCeti.savare_variable_robin_regularity`, `TauCeti.costabel_lipschitz_fractional_trace`.
* `@[megatheorem_corollary]` consequences: `H^{1/2}` trace characterization, convex `H^2` and
  `C^0(\overline{\Omega})` Steklov regularity, polyhedral & variable-coefficient eigenbasis
  regularity, and the Garau--Morin boundary-face oscillation bound.
-/

public section
noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

open PaperLib

namespace TauCeti

/-! ### Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples -/

section StandardAxiomsGeneric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

private lemma frontierTrace_const_ae
    [IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (c : ℝ) :
    (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
      (W1p.const (mu := volume) (Omega := Ω) (p := 2) c) : WithLp 2 (ℝ × E) → ℝ)
      =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))] fun _ ↦ c :=
  W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb continuousOn_const <| by
    rw [W1p.value_const]; exact Lp.coeFn_const 2 _ c

/-- standard Lean axioms Gagliardo base case: on any bounded Lipschitz domain `\Omega`,
`W1p.const c` has
`H^{1/2}(\partial\Omega)` trace with zero seminorm and norm `\le \|\gamma_\Omega\| \|u\|`. -/
theorem gagliardo_const_base_case_pureZFC
    [IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (c : ℝ) :
    let u : W1p volume Ω 2 := W1p.const (mu := volume) (Omega := Ω) (p := 2) c
    let g := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u
    MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num) g ∧
      boundaryHsScaleSeminorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
        (by norm_num) (by norm_num) g = 0 ∧
      boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
        (by norm_num) (by norm_num) g = ‖g‖ ∧
      boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
        (by norm_num) (by norm_num) g ≤
        ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ * ‖u‖ := by
  intro u g; have htr := frontierTrace_const_ae hΩ hb c
  have hnorm := boundaryHsScaleNorm_eq_norm_of_ae_eq_const (σ := 1 / 2)
    (hσ0 := by norm_num) (hσ1 := by norm_num) htr
  exact ⟨memBoundaryHsScale_of_ae_eq_const htr,
    boundaryHsScaleSeminorm_eq_zero_of_ae_eq_const htr, hnorm,
    hnorm.trans_le ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).le_opNorm u)⟩

/-- standard Lean axioms DGJK base case: on any nonempty bounded preconnected Lipschitz domain
`\Omega`, every
`\sigma = 0` Steklov eigenfunction satisfies all three DGJK conclusions (`H^{1+s}`, `H^2`, `C^0`)
with constant `1`. -/
theorem dgjk_groundState_base_case_pureZFC
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) {u : W1p volume Ω 2}
    (hu : IsSteklovEigenfunction hΩ hb 0 u) :
    (∀ s (hs : s ∈ Ioo (0 : ℝ) 1),
      MemDomainHsScale Ω s hs.1.le hs.2.le u ∧
        domainHsScaleNorm Ω s hs.1.le hs.2.le u ≤ 1 * (1 + 0) * ‖u‖) ∧
    (MemDomainHsScale Ω 1 zero_le_one le_rfl u ∧
      domainHsScaleNorm Ω 1 zero_le_one le_rfl u ≤ 1 * (1 + 0) * ‖u‖) ∧
    (∃ U : WithLp 2 (ℝ × E) → ℝ,
      ContinuousOn U (closure (Ω : Set (WithLp 2 (ℝ × E)))) ∧
      W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] U ∧
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))] U) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  obtain ⟨c, _, hc_ae⟩ :=
    (isSteklovEigenfunction_zero_iff hΩ hb hconn hne u).1 hu
  have hu_const : u = W1p.const (mu := volume) (Omega := Ω) (p := 2) c :=
    W1p.ext_value <| by rw [W1p.value_const]; exact Lp.ext (hc_ae.trans (Lp.coeFn_const 2 _ c).symm)
  have hscale : ∀ {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1),
      MemDomainHsScale Ω s hs0 hs1 u ∧ domainHsScaleNorm Ω s hs0 hs1 u ≤ 1 * (1 + 0) * ‖u‖ :=
    fun hs0 hs1 ↦ hu_const ▸
      ⟨memDomainHsScale_const hs0 hs1 c, by rw [domainHsScaleNorm_const]; linarith⟩
  exact ⟨fun _ hs ↦ hscale hs.1.le hs.2.le, hscale zero_le_one le_rfl, fun _ ↦ c,
    continuousOn_const, hc_ae,
    W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb continuousOn_const hc_ae⟩

/-- standard Lean axioms Savar\'e zero-source base case: `S_{\alpha,\beta}(0) = 0` has zero
`H^{1+r}` norm (`0 \le r \le 1`). -/
theorem savare_zero_source_base_case_pureZFC
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    MemDomainHsScale Ω r hr0 hr1 (varSteklovSourceSol hΩ hb hcoeff 0) ∧
      domainHsScaleNorm Ω r hr0 hr1 (varSteklovSourceSol hΩ hb hcoeff 0) = 0 := by
  rw [map_zero]
  exact ⟨memDomainHsScale_zero_fun Ω hr0 hr1, domainHsScaleNorm_zero_fun Ω hr0 hr1⟩

/-- standard Lean axioms Savar\'e sharpness: `\alpha = \beta = 0` destroys coercivity on
nonempty `\Omega`. -/
theorem savare_sharpness_degenerate_coeff_pureZFC (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) :
    ¬ IsCoercive (varSteklovFormL Ω (memLp_top_const (0 : ℝ)) (memLp_top_const (0 : ℝ))) :=
  not_isCoercive_varSteklovFormL_zero hne

/-- standard Lean axioms Costabel base case: `W1p.const c` satisfies the `H^{1+r} \to
H^{1/2+r}` trace bound
with constant `\|\gamma_\Omega\|` for all `0 \le r < 1/2` and `c \in \mathbb{R}`. -/
theorem costabel_const_base_case_pureZFC
    [IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r < 1 / 2) (c : ℝ) :
    let u : W1p volume Ω 2 := W1p.const (mu := volume) (Omega := Ω) (p := 2) c
    let g := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u
    MemDomainHsScale Ω r hr0 (by linarith) u ∧
      MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
        (by linarith) (by linarith) g ∧
      boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
        (by linarith) (by linarith) g ≤
        ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ *
          domainHsScaleNorm Ω r hr0 (by linarith) u := by
  intro u g; have htr := frontierTrace_const_ae hΩ hb c
  refine ⟨memDomainHsScale_const hr0 (by linarith) c, memBoundaryHsScale_of_ae_eq_const htr, ?_⟩
  rw [boundaryHsScaleNorm_eq_norm_of_ae_eq_const htr, domainHsScaleNorm_const hr0 (by linarith) c]
  exact (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).le_opNorm u

private lemma isSteklovEigenfunction_const_one
    [IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) :
    IsSteklovEigenfunction hΩ hb 0 (W1p.const (mu := volume) (Omega := Ω) (p := 2) (1 : ℝ)) :=
  (isSteklovEigenfunction_zero_iff hΩ hb hconn hne _).2
    ⟨1, one_ne_zero, by rw [W1p.value_const]; exact Lp.coeFn_const 2 _ 1⟩
end StandardAxiomsGeneric

section StandardAxiomsConcrete
/-- Under standard Lean axioms, concrete nonzero Gagliardo base case on `unitSquareOpens`. -/
theorem gagliardo_unitSquare_const_base_case_pureZFC :
    ∃ (L : ℝ≥0) (hΩ : (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
      (u : W1p volume unitSquareOpens 2), u ≠ 0 ∧
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
        isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u ≠ 0 ∧
      MemBoundaryHsScale (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) (1 / 2)
        (by norm_num) (by norm_num)
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
          isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u) ∧
      boundaryHsScaleNorm (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) (1 / 2)
        (by norm_num) (by norm_num)
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
          isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u) ≤
        ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
          isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded‖ * ‖u‖ := by
  have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  obtain ⟨L, hΩ⟩ := hsq.exists_isLipschitzDomainWith
  have : IsFiniteMeasure (volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) :=
    isFiniteMeasure_restrict.2 hsq.isBounded.measure_lt_top.ne
  have hu := isSteklovEigenfunction_const_one hΩ hsq.isBounded hsq.isPreconnected hsq.nonempty
  have hbase := gagliardo_const_base_case_pureZFC hΩ hsq.isBounded (1 : ℝ)
  exact ⟨L, hΩ, W1p.const 1, ((isSteklovEigenfunction_iff hΩ hsq.isBounded 0 _).1 hu).1,
    hu.frontierTrace_ne_zero, hbase.1, hbase.2.2.2⟩

/-- standard Lean axioms Gagliardo sharpness: `L^2(\partial\mathbb{R}_+^2) \setminus H^{1/2}`
is nonempty. -/
theorem gagliardo_sharpness_step_not_mem_half_pureZFC :
    ∃ g : Lp ℝ 2 (frontierSurfaceMeasure halfSpace2D),
      ¬ MemBoundaryHsScale halfSpace2D (1 / 2) (by norm_num) (by norm_num) g :=
  exists_not_memBoundaryHsScale_half_halfSpace2D

/-- standard Lean axioms Gagliardo boundedness sharpness: `univ` is unbounded and has empty
frontier. -/
theorem gagliardo_sharpness_univ_unbounded_pureZFC
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ¬ IsBounded (univ : Set (WithLp 2 (ℝ × E))) ∧
      frontier (univ : Set (WithLp 2 (ℝ × E))) = ∅ := by
  have : Nontrivial (WithLp 2 (ℝ × E)) := ⟨⟨WithLp.toLp 2 (1, 0), 0, fun h0 ↦ by
    have h1 := congrArg (fun x : WithLp 2 (ℝ × E) ↦ x.fst) h0; simp at h1⟩⟩
  exact ⟨NormedSpace.unbounded_univ ℝ (WithLp 2 (ℝ × E)), frontier_univ⟩

/-- Under standard Lean axioms, concrete nonzero `\sigma = 0` DGJK witness on `unitSquareOpens`.
-/
theorem dgjk_unitSquare_groundState_base_case_pureZFC :
    ∃ (L : ℝ≥0) (hΩ : (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
      (u : W1p volume unitSquareOpens 2), u ≠ 0 ∧
      IsSteklovEigenfunction hΩ isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded 0 u ∧
      (∀ s (hs : s ∈ Ioo (0 : ℝ) 1),
        MemDomainHsScale unitSquareOpens s hs.1.le hs.2.le u ∧
          domainHsScaleNorm unitSquareOpens s hs.1.le hs.2.le u ≤ 1 * (1 + 0) * ‖u‖) ∧
      (MemDomainHsScale unitSquareOpens 1 zero_le_one le_rfl u ∧
        domainHsScaleNorm unitSquareOpens 1 zero_le_one le_rfl u ≤ 1 * (1 + 0) * ‖u‖) ∧
      (∃ U : WithLp 2 (ℝ × ℝ) → ℝ,
        ContinuousOn U (closure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) ∧
        W1p.value u =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))] U ∧
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
          isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u : WithLp 2 (ℝ × ℝ) → ℝ)
          =ᵐ[frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))] U) := by
  have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  obtain ⟨L, hΩ⟩ := hsq.exists_isLipschitzDomainWith
  have h0 := isSteklovEigenvalue_zero hΩ hsq.isBounded hsq.nonempty
  rw [isSteklovEigenvalue_def] at h0; obtain ⟨u, hu⟩ := h0
  obtain ⟨hfrac, hh2, hcont⟩ :=
    dgjk_groundState_base_case_pureZFC hΩ hsq.isBounded hsq.isPreconnected hsq.nonempty hu
  exact ⟨L, hΩ, u, ((isSteklovEigenfunction_iff hΩ hsq.isBounded 0 u).1 hu).1, hu,
    hfrac, hh2, hcont⟩

/-- standard Lean axioms DGJK convexity sharpness: `lShapedPolygon` is non-convex and its
`\omega = 3\pi/2`
corner Neumann mode lies in `H^1` on every `S_{3\pi/2, R}` (`R > 0`) yet fails `H^2`. -/
theorem dgjk_sharpness_lShaped_nonconvex_pureZFC :
    IsBoundedLipschitzPolyhedron lShapedPolygon ∧ ¬ Convex ℝ lShapedPolygon ∧
      ∀ R : ℝ, 0 < R →
        IntegrableOn
          (MeasureTheory.planarGradSq (MeasureTheory.cornerNeumannMode 1 (3 * Real.pi / 2)))
          (MeasureTheory.planarTruncatedSector (3 * Real.pi / 2) R) volume ∧
        ¬ IntegrableOn
          (MeasureTheory.planarHessianFrobSq (MeasureTheory.cornerNeumannMode 1 (3 * Real.pi / 2)))
          (MeasureTheory.planarTruncatedSector (3 * Real.pi / 2) R) volume := by
  refine ⟨isBoundedLipschitzPolyhedron_lShapedPolygon, not_convex_lShapedPolygon, fun R hR ↦
    ⟨(MeasureTheory.lShaped_cornerNeumannMode_obstruction hR).1, ?_⟩⟩
  rw [MeasureTheory.integrableOn_planarHessianFrobSq_cornerNeumannMode_one_iff
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hR]
  linarith [Real.pi_pos]

private lemma ae_false_absurd {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hpos : μ s ≠ 0) (h : ∀ᵐ _ ∂μ.restrict s, False) : False :=
  hpos <| (Measure.restrict_apply_univ s).symm.trans
    (measure_mono_null (fun _ _ ↦ not_false) (ae_iff.1 h))

private lemma volume_preserving_toLp_unitSquare :
    MeasurePreserving (@WithLp.toLp 2 (ℝ × ℝ))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1)))
      (volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) := by
  have hmp := (WithLp.volume_preserving_toLp ℝ ℝ).restrict_preimage
    unitSquareOpens.isOpen.measurableSet
  rwa [show (@WithLp.toLp 2 (ℝ × ℝ)) ⁻¹' (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) =
      Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 by
    ext ⟨a, b⟩; simp [unitSquareOpens_coe, mem_openRect_iff, and_assoc],
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hmp

private lemma lintegral_abs_sub_rpow_Ioo_ne_top {r : ℝ} (hrhalf : r < 1 / 2) :
    (∫⁻ x in Ioo (0 : ℝ) 1,
      ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (|x - y| ^ (-2 * r))) ≠ ⊤ := by
  have hI01_ne : (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-2 * r))) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ Real.rpow_nonneg ht.1.le _)]
    exact ENNReal.ofReal_ne_top
  have hIneg : (∫⁻ t in Ioo (-1 : ℝ) 0, ENNReal.ofReal (|t| ^ (-2 * r))) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-2 * r)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    rw [show (fun t : ℝ ↦ -t) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 by
      ext t; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;> exact
        ⟨by linarith, by linarith⟩] at hmp
    rw [← hmp.lintegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-2 * r)))]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_neg ht.2]
  have hI11_ne : (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal (|t| ^ (-2 * r))) ≠ ⊤ := by
    have hsub : Ioo (-1 : ℝ) 1 ⊆ (Ioo (-1 : ℝ) 0 ∪ {0}) ∪ Ioo (0 : ℝ) 1 := fun t ⟨h1, h2⟩ ↦ by
      rcases lt_trichotomy t 0 with h | rfl | h
      exacts [Or.inl (Or.inl ⟨h1, h⟩), Or.inl (Or.inr rfl), Or.inr ⟨h, h2⟩]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hI01_ne, hI01_ne⟩) <|
      (lintegral_mono_set hsub).trans <| (lintegral_union_le _ _ _).trans <|
        (add_le_add (lintegral_union_le _ _ _) le_rfl).trans_eq ?_
    rw [hIneg, setLIntegral_measure_zero {0} _ Real.volume_singleton, add_zero]
    congr 1; exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_pos ht.1]
  refine ne_top_of_le_ne_top hI11_ne <|
    (setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_).trans_eq
      (by rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, mul_one])
  have hsub : Ioo (0 : ℝ) 1 ⊆ Ioo (x - 1) (x + 1) := fun y hy ↦
    ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
  refine (lintegral_mono_set hsub).trans_eq ?_
  have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).restrict_preimage
    (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))
  rw [show (fun y : ℝ ↦ x - y) ⁻¹' Ioo (-1 : ℝ) 1 = Ioo (x - 1) (x + 1) by
    ext y; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;> exact
      ⟨by linarith, by linarith⟩] at hmp
  exact hmp.lintegral_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding
    (fun t : ℝ ↦ ENNReal.ofReal (|t| ^ (-2 * r)))

private lemma cosh_gradient_on_unitSquare (x : WithLp 2 (ℝ × ℝ)) :
    ∇ (fun z : WithLp 2 (ℝ × ℝ) ↦ Real.cosh z.fst) x = WithLp.toLp 2 (Real.sinh x.fst, 0) := by
  let Lfst : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  have hfd : HasFDerivAt (fun z : WithLp 2 (ℝ × ℝ) ↦ Real.cosh z.fst)
      (Real.sinh x.fst • Lfst) x :=
    (Real.hasDerivAt_cosh x.fst).comp_hasFDerivAt x Lfst.hasFDerivAt
  apply (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × ℝ))).injective; ext v
  simp [gradient, hfd.fderiv, Lfst, WithLp.prod_inner_apply, RCLike.inner_apply, mul_comm]

private lemma cosh_memDomainHsScale_of_pos_of_lt_half {u : W1p volume unitSquareOpens 2}
    (hu_grad : W1p.gradient u =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))]
      fun x ↦ WithLp.toLp 2 (Real.sinh x.fst, 0))
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    MemDomainHsScale unitSquareOpens r hr0.le (by linarith) u := by
  rw [memDomainHsScale_iff_of_pos_of_lt_one hr0 (by linarith), domainH1PlusSEnergy_def]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ?_⟩
  have hfinrank : (Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) = 2 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self]; norm_num
  have hlip : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      |Real.sinh a - Real.sinh b| ≤ Real.cosh 1 * |a - b| := fun a ha b hb ↦ by
    simpa only [Real.norm_eq_abs] using (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ (Real.hasDerivAt_sinh t).differentiableAt) (fun t ht ↦ by
        rw [(Real.hasDerivAt_sinh t).deriv, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t),
          Real.cosh_le_cosh, abs_of_nonneg ht.1, abs_one]; exact ht.2) hb ha
  have hcongr : (∫⁻ x in (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))),
      ∫⁻ y in (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))),
        ENNReal.ofReal (‖W1p.gradient u x - W1p.gradient u y‖ ^ 2 /
          ‖x - y‖ ^ ((Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) : ℝ) + 2 * r))) ≤
      ENNReal.ofReal (Real.cosh 1 ^ 2) * ∫⁻ x in (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))),
        ∫⁻ y in (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))),
          ENNReal.ofReal (|x.fst - y.fst| ^ (-2 * r)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono_ae ?_
    filter_upwards [hu_grad, ae_restrict_mem unitSquareOpens.isOpen.measurableSet] with x hgx hx
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono_ae ?_
    filter_upwards [hu_grad, ae_restrict_mem unitSquareOpens.isOpen.measurableSet] with y hgy hy
    rw [unitSquareOpens_coe, mem_openRect_iff] at hx hy
    rw [hgx, hgy, hfinrank, ← ENNReal.ofReal_mul (sq_nonneg _)]; refine ENNReal.ofReal_le_ofReal ?_
    rw [show ‖(WithLp.toLp 2 (Real.sinh x.fst, 0) : WithLp 2 (ℝ × ℝ)) -
        WithLp.toLp 2 (Real.sinh y.fst, 0)‖ ^ 2 = (Real.sinh x.fst - Real.sinh y.fst) ^ 2 by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]]
    by_cases hxy : x.fst = y.fst
    · rw [hxy, sub_self, zero_pow two_ne_zero, zero_div]
      exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    · have hd : 0 < |x.fst - y.fst| := abs_pos.2 (sub_ne_zero.2 hxy)
      have hd_le : |x.fst - y.fst| ≤ ‖x - y‖ := le_of_sq_le_sq
        (by rw [sq_abs, WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_nonneg])
        (norm_nonneg _)
      have hnum : (Real.sinh x.fst - Real.sinh y.fst) ^ 2 ≤
          Real.cosh 1 ^ 2 * |x.fst - y.fst| ^ 2 := by
        rw [← mul_pow, ← sq_abs (Real.sinh x.fst - Real.sinh y.fst)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hlip x.fst ⟨hx.1.le, hx.2.1.le⟩ y.fst ⟨hy.1.le, hy.2.1.le⟩) 2
      refine (div_le_div₀ (by positivity) hnum (Real.rpow_pos_of_pos hd _)
        (Real.rpow_le_rpow hd.le hd_le (by linarith))).trans_eq ?_
      rw [mul_div_assoc, Real.rpow_add hd, Real.rpow_two, div_mul_eq_div_div,
        div_self (sq_pos_of_pos hd).ne', one_div, ← Real.rpow_neg hd.le, neg_mul]
  have hemb := (WithLp.homeomorphProd 2 ℝ ℝ).symm.toMeasurableEquiv.measurableEmbedding
  have hprod : (∫⁻ x in (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))),
      ∫⁻ y in (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))),
        ENNReal.ofReal (|x.fst - y.fst| ^ (-2 * r))) =
      ∫⁻ x in Ioo (0 : ℝ) 1, ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (|x - y| ^ (-2 * r)) := by
    have hinner : ∀ p : ℝ × ℝ, (∫⁻ y in (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))),
        ENNReal.ofReal (|(WithLp.toLp 2 p).fst - y.fst| ^ (-2 * r))) =
        ∫⁻ y₁ in Ioo (0 : ℝ) 1, ENNReal.ofReal (|p.1 - y₁| ^ (-2 * r)) := fun p ↦ by
      rw [← volume_preserving_toLp_unitSquare.lintegral_comp_emb hemb,
        lintegral_prod _ (by fun_prop)]
      simp [Real.volume_Ioo]
    rw [← volume_preserving_toLp_unitSquare.lintegral_comp_emb hemb]
    simp_rw [hinner]; rw [lintegral_prod _ (by fun_prop)]; simp [Real.volume_Ioo]
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_abs_sub_rpow_Ioo_ne_top hrhalf))
    (hprod ▸ hcongr)

private lemma rightEdge_unitSquareOpens_map :
    let eR : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (1, t)
    Isometry eR ∧ MeasurableSet (eR '' Ioo (0 : ℝ) 1) ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).map eR =
        (frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))).restrict
          (eR '' Ioo (0 : ℝ) 1) := by
  let eR : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (1, t)
  have heR_iso : Isometry eR := Isometry.of_dist_eq fun _ _ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2]; simp [eR]
  have heR_emb := heR_iso.isClosedEmbedding.measurableEmbedding
  have hmeas := heR_emb.measurableSet_image.2 (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have hsub : eR '' Ioo (0 : ℝ) 1 ⊆ frontier (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [unitSquareOpens_coe, (isOpen_openRect 0 1 0 1).frontier_eq,
      closure_openRect zero_lt_one zero_lt_one]
    exact ⟨⟨zero_le_one, le_rfl, ht.1.le, ht.2.le⟩, by simp [eR, mem_openRect_iff]⟩
  refine ⟨heR_iso, hmeas, ?_⟩
  nth_rw 1 [← heR_iso.injective.preimage_image (Ioo (0 : ℝ) 1)]
  rw [← heR_emb.restrict_map, ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ),
    heR_iso.map_euclideanHausdorffMeasure, Measure.restrict_restrict hmeas,
    inter_eq_left.2 (image_subset_range eR _), Measure.restrict_restrict hmeas,
    inter_eq_left.2 hsub]

private lemma cosh_weak_form_eq_rightEdge_testFunction
    {L : ℝ≥0} (hΩ : (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
    {u : W1p volume unitSquareOpens 2}
    (hu_val : W1p.value u =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))]
      fun x ↦ Real.cosh x.fst)
    (hu_grad : W1p.gradient u =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))]
      fun x ↦ WithLp.toLp 2 (Real.sinh x.fst, 0))
    {f : Lp ℝ 2 (frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))))}
    (hf_ae : (f : WithLp 2 (ℝ × ℝ) → ℝ)
      =ᵐ[frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))]
      ((fun t : ℝ ↦ WithLp.toLp 2 (1, t)) '' Ioo (0 : ℝ) 1).indicator (fun _ ↦ Real.sinh 1))
    (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × ℝ))), ℝ)) :
    let v := W1p.restrictL (le_top : unitSquareOpens ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    varSteklovFormL unitSquareOpens
        (isEllipticSteklovCoeff_one unitSquareOpens).memLp_alpha_top
        (isEllipticSteklovCoeff_one unitSquareOpens).memLp_beta_top u v =
      ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
        isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded v⟫_ℝ := by
  intro v; have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  let eR : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (1, t)
  obtain ⟨heR_iso, hmeas_eR, hmap_eR⟩ := rightEdge_unitSquareOpens_map
  have hv_val : W1p.value v =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))] φ :=
    W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) (le_top : unitSquareOpens ≤ ⊤) φ
  have hv_grad : W1p.gradient v =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))]
      fun x ↦ ∇ (φ : WithLp 2 (ℝ × ℝ) → ℝ) x :=
    (W1p.gradient_restrictL_ae (le_top : unitSquareOpens ≤ ⊤) _).trans <| by
      rw [W1p.gradient_ofTestFunctionₗ]
      have hφ := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := ⊤) 2 φ
      simp only [Opens.coe_top, Measure.restrict_univ] at hφ; exact ae_restrict_of_ae hφ
  let F : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦
    Real.sinh x.fst * fderiv ℝ (φ : WithLp 2 (ℝ × ℝ) → ℝ) x (WithLp.toLp 2 (1, 0)) +
      Real.cosh x.fst * φ x
  have hF_cont : Continuous F :=
    ((Real.continuous_sinh.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst).mul
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)).add
      ((Real.continuous_cosh.comp (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst).mul φ.continuous)
  have hlhs : varSteklovFormL unitSquareOpens
        (isEllipticSteklovCoeff_one unitSquareOpens).memLp_alpha_top
        (isEllipticSteklovCoeff_one unitSquareOpens).memLp_beta_top u v =
      ∫ x in (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))), F x := by
    rw [varSteklovFormL_apply]; refine integral_congr_ae ?_
    filter_upwards [hu_val, hu_grad, hv_val, hv_grad] with x hux hgux hvx hgvx
    simp only [hux, hgux, hvx, hgvx, one_mul, F]; congr 1
    rw [real_inner_comm, inner_gradient_left,
      show (WithLp.toLp 2 (Real.sinh x.fst, 0) : WithLp 2 (ℝ × ℝ)) =
        Real.sinh x.fst • WithLp.toLp 2 (1, 0) by apply WithLp.ofLp_injective 2; ext <;> simp,
      map_smul, smul_eq_mul]
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ F (WithLp.toLp 2 p))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact ((hF_cont.comp (WithLp.homeomorphProd 2 ℝ ℝ).symm.continuous).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hftc : ∀ y : ℝ, (∫ x in Ioo (0 : ℝ) 1, F (WithLp.toLp 2 (x, y))) =
      Real.sinh 1 * φ (eR y) := fun y ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ ↦ Real.sinh s * φ (WithLp.toLp 2 (s, y))) (F (WithLp.toLp 2 (x, y))) x :=
      fun x _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, 0)) x := by
          rw [show (fun s : ℝ ↦ WithLp.toLp 2 (s, y)) = fun s ↦
              s • (WithLp.toLp 2 (1, 0) : WithLp 2 (ℝ × ℝ)) + WithLp.toLp 2 (0, y) by
            funext s; apply WithLp.ofLp_injective 2; ext <;> simp]
          simpa using ((hasDerivAt_id x).smul_const (WithLp.toLp 2 (1, 0) : WithLp 2 (ℝ × ℝ)))
            |>.add_const (WithLp.toLp 2 (0, y))
        have hprod_d : HasDerivAt (fun s : ℝ ↦ Real.sinh s * φ (WithLp.toLp 2 (s, y)))
            (Real.cosh x * φ (WithLp.toLp 2 (x, y)) + Real.sinh x * fderiv ℝ
              (φ : WithLp 2 (ℝ × ℝ) → ℝ) (WithLp.toLp 2 (x, y)) (WithLp.toLp 2 (1, 0))) x :=
          (Real.hasDerivAt_sinh x).mul
            ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x hline)
        simpa only [F, WithLp.toLp_fst, add_comm] using hprod_d
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hF_cont.comp ((WithLp.homeomorphProd 2 ℝ ℝ).symm.continuous.comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable 0 1),
      Real.sinh_zero, zero_mul, sub_zero]
  have hrhs : ⟪f, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hsq.isBounded v⟫_ℝ =
      ∫ y in Ioo (0 : ℝ) 1, Real.sinh 1 * φ (eR y) := by
    have hv_tr := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hsq.isBounded
      φ.continuous.continuousOn hv_val
    rw [L2.inner_def, show (∫ x, ⟪f x,
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hsq.isBounded v x⟫_ℝ
        ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) =
        ∫ x, (eR '' Ioo (0 : ℝ) 1).indicator (fun z ↦ Real.sinh 1 * φ z) x
          ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) from
      integral_congr_ae <| by
        filter_upwards [hf_ae, hv_tr] with x hfx htx
        rw [hfx, htx, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
        by_cases hx : x ∈ eR '' Ioo (0 : ℝ) 1 <;> simp [hx, eR],
      integral_indicator hmeas_eR, ← hmap_eR,
      heR_iso.isClosedEmbedding.measurableEmbedding.integral_map]
  rw [hlhs, ← volume_preserving_toLp_unitSquare.integral_comp
      (WithLp.homeomorphProd 2 ℝ ℝ).symm.toMeasurableEquiv.measurableEmbedding,
    integral_prod_symm _ hF_int, hrhs]
  exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ hftc y

/-- Under standard Lean axioms, nontrivial non-constant smooth base case for Savar\'e regularity
on `unitSquareOpens`
with `(\alpha, \beta) = (1, 1)`: the nonzero boundary flux `f = \sinh(1)\,\mathbf{1}_{\{1\} \times
(0, 1)}` has nonzero weak solution `\varphi = S_{1, 1}(f)` representing `(x, y) \mapsto \cosh(x)`
a.e., lying in `H^{1+r}((0, 1)²)` for all `r \in (0, 1/2)` and `H^2((0, 1)²)`. -/
theorem savare_unitSquare_cosh_base_case_pureZFC :
    ∃ (L : ℝ≥0) (hΩ : (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
      (f : Lp ℝ 2 (frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))))), f ≠ 0 ∧
      let φ := varSteklovSourceSol hΩ isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded
        (isEllipticSteklovCoeff_one unitSquareOpens) f
      φ ≠ 0 ∧
      (W1p.value φ =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))]
        fun x ↦ Real.cosh x.fst) ∧
      (∀ (r : ℝ) (hr0 : 0 < r) (hrhalf : r < 1 / 2),
        MemDomainHsScale unitSquareOpens r hr0.le (by linarith) φ) ∧
      MemDomainHsScale unitSquareOpens 1 zero_le_one le_rfl φ := by
  have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  obtain ⟨L, hΩ⟩ := hsq.exists_isLipschitzDomainWith
  have hcont : ContDiffOn ℝ 2 (fun x : WithLp 2 (ℝ × ℝ) ↦ Real.cosh x.fst) univ :=
    ((Real.contDiff_cosh (n := 2)).comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).contDiff).contDiffOn
  obtain ⟨w, hw_val⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := unitSquareOpens) (p := 2) 2 isOpen_univ hcont
    hsq.isCompactPolyhedronUnion_closure.isCompact subset_closure (subset_univ _)
  let u : W1p volume unitSquareOpens 2 := Wkp.firstOrder 1 w
  have hu_val : W1p.value u =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))]
      fun x ↦ Real.cosh x.fst := by simpa [u] using hw_val
  have hu_grad : W1p.gradient u =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))]
      fun x ↦ WithLp.toLp 2 (Real.sinh x.fst, 0) := by
    have h1 := Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 w)
      ((hcont.mono (subset_univ _)).of_le (by norm_num)) (by simpa using hw_val)
    rw [Wkp.iteratedGradient_zero, ← Wkp.firstOrder_one] at h1
    exact h1.trans (.of_forall fun x ↦ by
      rw [iteratedGradientChain_zero, cosh_gradient_on_unitSquare])
  let eR : ℝ → WithLp 2 (ℝ × ℝ) := fun t ↦ WithLp.toLp 2 (1, t)
  obtain ⟨heR_iso, hmeas_eR, hmap_eR⟩ := rightEdge_unitSquareOpens_map
  have hvol_eR : frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))
      (eR '' Ioo (0 : ℝ) 1) = 1 := by
    have h1 := congrArg (fun m : Measure (WithLp 2 (ℝ × ℝ)) ↦ m univ) hmap_eR
    rw [Measure.map_apply heR_iso.isClosedEmbedding.measurableEmbedding.measurable
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at h1; exact h1.symm
  have hf_mem : MemLp ((eR '' Ioo (0 : ℝ) 1).indicator (fun _ ↦ Real.sinh 1)) 2
      (frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) :=
    memLp_indicator_const 2 hmeas_eR.nullMeasurableSet (Real.sinh 1)
      (Or.inr (hvol_eR ▸ ENNReal.one_ne_top))
  let f := hf_mem.toLp _
  have hf_ne : f ≠ 0 := fun h0 ↦ ae_false_absurd (hvol_eR ▸ one_ne_zero) <| by
    have hf0 : (f : WithLp 2 (ℝ × ℝ) → ℝ)
        =ᵐ[frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))] 0 := by
      rw [h0]; exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [ae_restrict_of_ae (hf_mem.coeFn_toLp.symm.trans hf0),
      ae_restrict_mem hmeas_eR] with x hx hxmem
    rw [indicator_of_mem hxmem] at hx; exact (Real.sinh_pos_iff.2 zero_lt_one).ne' hx
  have hu_sol : u = varSteklovSourceSol hΩ hsq.isBounded
      (isEllipticSteklovCoeff_one unitSquareOpens) f :=
    eq_varSteklovSourceSol hΩ hsq.isBounded (isEllipticSteklovCoeff_one unitSquareOpens) fun v ↦
      (W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top hΩ
        hsq.isBounded).induction_on v
        (isClosed_eq (varSteklovFormL unitSquareOpens
            (isEllipticSteklovCoeff_one unitSquareOpens).memLp_alpha_top
            (isEllipticSteklovCoeff_one unitSquareOpens).memLp_beta_top u).continuous
          ((innerSL ℝ f).continuous.comp
            (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hsq.isBounded).continuous))
        fun φ ↦ cosh_weak_form_eq_rightEdge_testFunction hΩ hu_val hu_grad hf_mem.coeFn_toLp φ
  have hu_ne : u ≠ 0 := fun h0 ↦
    ae_false_absurd (unitSquareOpens.isOpen.measure_pos volume hsq.nonempty).ne' <| by
      have hv0 : (W1p.value u : WithLp 2 (ℝ × ℝ) → ℝ)
          =ᵐ[volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))] 0 := by
        rw [show W1p.value u = 0 by rw [h0, ← W1p.valueL_apply, map_zero]]
        exact Lp.coeFn_zero ℝ 2 _
      filter_upwards [hu_val, hv0] with x h1 h2; exact (Real.cosh_pos x.fst).ne' (h1.symm.trans h2)
  exact ⟨L, hΩ, f, hf_ne, by rwa [← hu_sol], by rwa [← hu_sol], fun r hr0 hrhalf ↦ by
      rw [← hu_sol]; exact cosh_memDomainHsScale_of_pos_of_lt_half hu_grad hr0 hrhalf,
    by rw [← hu_sol]; exact (memDomainHsScale_one_iff _ _).2 ⟨w, rfl⟩⟩

/-- Under standard Lean axioms, concrete nonzero Costabel base case on `unitSquareOpens`. -/
theorem costabel_unitSquare_const_base_case_pureZFC :
    ∃ (L : ℝ≥0) (hΩ : (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
      (u : W1p volume unitSquareOpens 2), u ≠ 0 ∧
      ∀ {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r < 1 / 2),
        MemDomainHsScale unitSquareOpens r hr0 (by linarith) u ∧
        MemBoundaryHsScale (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) (1 / 2 + r)
          (by linarith) (by linarith)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
            isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u) ∧
        boundaryHsScaleNorm (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))) (1 / 2 + r)
          (by linarith) (by linarith)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
            isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u) ≤
          ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
            isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded‖ *
            domainHsScaleNorm unitSquareOpens r hr0 (by linarith) u := by
  have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  obtain ⟨L, hΩ⟩ := hsq.exists_isLipschitzDomainWith
  have : IsFiniteMeasure (volume.restrict (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) :=
    isFiniteMeasure_restrict.2 hsq.isBounded.measure_lt_top.ne
  have hu := isSteklovEigenfunction_const_one hΩ hsq.isBounded hsq.isPreconnected hsq.nonempty
  exact ⟨L, hΩ, W1p.const 1, ((isSteklovEigenfunction_iff hΩ hsq.isBounded 0 _).1 hu).1,
    fun hr0 hrhalf ↦ costabel_const_base_case_pureZFC hΩ hsq.isBounded hr0 hrhalf 1⟩

/-- standard Lean axioms Costabel sharpness (`r < 1/2`): `x \mapsto x.fst` lies in
`H^{1+s}((0,1)²)` for all `0 \le s \le 1`, while the first-difference Slobodeckij integral of its
frontier trace diverges for every `r \ge 1/2`. -/
theorem costabel_sharpness_endpoint_half_pureZFC :
    ∃ (L : ℝ≥0) (hΩ : (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))).IsLipschitzDomainWith L)
      (u : W1p volume unitSquareOpens 2),
      (∀ {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1), MemDomainHsScale unitSquareOpens s hs0 hs1 u) ∧
      ∀ r : ℝ, 1 / 2 ≤ r →
        let g := W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ
          isBoundedLipschitzPolyhedron_unitSquareOpens.isBounded u
        (∫⁻ x, (∫⁻ y, ENNReal.ofReal ((g x - g y) ^ 2 /
            ‖x - y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * (1 / 2 + r)))
          ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ))))
          ∂frontierSurfaceMeasure (unitSquareOpens : Set (WithLp 2 (ℝ × ℝ)))) = ⊤ := by
  obtain ⟨L, hΩ⟩ := isBoundedLipschitzPolyhedron_unitSquareOpens.exists_isLipschitzDomainWith
  obtain ⟨u, hu_all, hu_fail⟩ := exists_memDomainHsScale_slobodeckijIntegral_eq_top_unitSquareOpens
  exact ⟨L, hΩ, u, hu_all, fun r hr ↦ hu_fail L hΩ (by linarith)⟩
end StandardAxiomsConcrete

/-! ### Four canonical proved pillar megatheorems -/

section Megatheorems
/-- **Gagliardo `H^{1/2}(\partial\Omega)` trace-extension theorem** (Gagliardo 1957; Ne\v{c}as
2012, \S 2.5; Grisvard 1985, Thm. 1.5.1.3; Ding 1996): bounded trace `H^1 \to H^{1/2}` with a
bounded linear right inverse `E_\Omega` on bounded Lipschitz domains (`\dim E \ge 1`). -/
theorem gagliardo_lipschitz_trace_extension
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ (EΩ : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) →ₗ[ℝ]
          W1p volume Ω 2) (Ctr Cext : ℝ),
      0 < Ctr ∧ 0 < Cext ∧
      (∀ u : W1p volume Ω 2,
        MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ∧
        boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ≤ Ctr * ‖u‖) ∧
      (∀ g : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))),
        MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num) g →
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (EΩ g) = g ∧
          ‖EΩ g‖ ≤ Cext *
            boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2)
              (by norm_num) (by norm_num) g) :=
  gagliardo_lipschitz_trace_extension_proof hΩ hb

/-- **Dauge--Grisvard--Jerison--Kenig polyhedral Steklov regularity** (Grisvard 1985, Chs. 3–5, 8;
Dauge 1988, *LNM* 1341; Jerison--Kenig 1995; Nittka 2011, Thm. 3.14): `H^{1+s}` shift (`0 < s <
s_0`, `s_0 = 1` and `H^2` on convex polyhedra) and `C^0(\overline{\Omega})` regularity. -/
theorem daugeGrisvardJerisonKenig_polyhedral_steklov_regularity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hpoly : IsBoundedLipschitzPolyhedron (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧
      (Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))) → s₀ = 1) ∧
      (∀ (s : ℝ) (hs0 : 0 < s) (_hss₀ : s < s₀) (hs1 : s ≤ 1), ∃ Cs : ℝ, 0 < Cs ∧
        ∀ (σ : ℝ) (u : W1p volume Ω 2),
          IsSteklovEigenfunction hΩ hpoly.isBounded σ u →
            MemDomainHsScale Ω s hs0.le hs1 u ∧
            domainHsScaleNorm Ω s hs0.le hs1 u ≤ Cs * (1 + σ) * ‖u‖) ∧
      (Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))) → ∃ C₁ : ℝ, 0 < C₁ ∧
        ∀ (σ : ℝ) (u : W1p volume Ω 2),
          IsSteklovEigenfunction hΩ hpoly.isBounded σ u →
            MemDomainHsScale Ω 1 zero_le_one le_rfl u ∧
            domainHsScaleNorm Ω 1 zero_le_one le_rfl u ≤ C₁ * (1 + σ) * ‖u‖) ∧
      (∀ (σ : ℝ) (u : W1p volume Ω 2),
        IsSteklovEigenfunction hΩ hpoly.isBounded σ u →
          ∃ U : WithLp 2 (ℝ × E) → ℝ,
            ContinuousOn U (closure (Ω : Set (WithLp 2 (ℝ × E)))) ∧
            W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] U ∧
            (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hpoly.isBounded u :
              WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))] U)
    := by
  by_cases hconv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E)))
  · refine ⟨1, zero_lt_one, le_rfl, fun _ ↦ rfl,
      fun s hs0 hs1 _ ↦ exists_convex_steklov_shift hΩ hpoly.isBounded hconv hs0 hs1,
      fun _ ↦ exists_convex_steklov_h2_bound hΩ hpoly.isBounded hconv,
      fun _ _ hu ↦ exists_continuousOn_closure_of_isSteklovEigenfunction hΩ hpoly.isBounded
        hpoly.isPreconnected hpoly.nonempty hu⟩
  · refine ⟨1 / 4, by norm_num, by norm_num, fun hc ↦ absurd hc hconv,
      fun s hs0 hs4 _ ↦ exists_savare_steklov_shift hΩ hpoly.isBounded hs0 hs4,
      fun hc ↦ absurd hc hconv,
      fun _ _ hu ↦ exists_continuousOn_closure_of_isSteklovEigenfunction hΩ hpoly.isBounded
        hpoly.isPreconnected hpoly.nonempty hu⟩

/-- **Savar\'e--Garau--Morin variable-coefficient Robin/Steklov `H^{1+r}` regularity** (Savar\'e
1998, Thms. 2 & 4; Garau--Morin 2011, Rem. 2.1): `S_{\alpha,\beta} : L^2(\partial\Omega) \to
H^{1+r}(\Omega)` is bounded for every `r \in (0, 1/2)` on bounded Lipschitz domains. -/
theorem savare_variable_robin_regularity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ Creg : ℝ, 0 < Creg ∧
      ∀ f : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))),
        MemDomainHsScale Ω r hr0.le (by linarith) (varSteklovSourceSol hΩ hb hcoeff f) ∧
        domainHsScaleNorm Ω r hr0.le (by linarith) (varSteklovSourceSol hΩ hb hcoeff f) ≤
          Creg * ‖f‖ :=
  Exists.elim (exists_pair_ne E) fun _ ⟨_, _⟩ ↦
    savare_variable_robin_regularity_proof hΩ hb hcoeff hr0 hrhalf

/-- **Costabel--Grisvard fractional boundary trace continuity** (Costabel 1988, Lem. 3.6; Grisvard
1985, Thm. 1.5.2.1; Ding 1996, Thm. 1): `\gamma_\Omega : H^{1+r}(\Omega) \to
H^{1/2+r}(\partial\Omega)` is bounded for `r \in (0, 1/2)` on bounded Lipschitz domains. -/
theorem costabel_lipschitz_fractional_trace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ Ctr : ℝ, 0 < Ctr ∧
      ∀ w : W1p volume Ω 2,
        MemDomainHsScale Ω r hr0.le (by linarith) w →
          MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
            (by linarith) (by linarith)
            (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb w) ∧
          boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
            (by linarith) (by linarith)
            (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb w) ≤
              Ctr * domainHsScaleNorm Ω r hr0.le (by linarith) w :=
  costabel_lipschitz_fractional_trace_proof hΩ hb hr0 hrhalf
end Megatheorems

/-! ### Standard `@[megatheorem_corollary]` corollaries -/

section MegatheoremCorollaries
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- By Gagliardo trace-extension, `\gamma_\Omega u \in H^{1/2}(\partial\Omega)` for every
`u \in H^1(\Omega)` on a bounded Lipschitz domain (`\dim E \ge 1`). -/
theorem memBoundaryHsScale_half_frontierTrace
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω 2) :
    MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num)
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) := by
  obtain ⟨_, _, _, _, _, htr, _⟩ := gagliardo_lipschitz_trace_extension hΩ hb; exact (htr u).1

/-- Exact range of the Sobolev frontier trace on bounded Lipschitz domains (`\dim E \ge 1`):
`g \in \mathrm{ran}(\gamma_\Omega) \iff g \in H^{1/2}(\partial\Omega)`. -/
theorem mem_range_frontierTrace_iff
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (g : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))))) :
    g ∈ Set.range (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb) ↔
      MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2) (by norm_num) (by norm_num) g := by
  obtain ⟨EΩ, _, _, _, _, htr, hext⟩ := gagliardo_lipschitz_trace_extension hΩ hb
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ (htr u).1, fun hg ↦ ⟨EΩ g, (hext g hg).1⟩⟩

/-- On any convex bounded Lipschitz polyhedron (`\dim E \ge 1`), every Steklov eigenfunction lies
in `H^2(\Omega)` with `\|u\|_{H^2(\Omega)} \le C_1 (1 + \sigma) \|u\|`. -/
theorem convex_polyhedral_steklov_eigenfunction_h2
    (hpoly : IsBoundedLipschitzPolyhedron (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hconv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (σ : ℝ) (u : W1p volume Ω 2),
      IsSteklovEigenfunction hΩ hpoly.isBounded σ u →
        MemDomainHsScale Ω 1 zero_le_one le_rfl u ∧
        domainHsScaleNorm Ω 1 zero_le_one le_rfl u ≤ C₁ * (1 + σ) * ‖u‖ :=
  (daugeGrisvardJerisonKenig_polyhedral_steklov_regularity hpoly hΩ).elim fun _ h ↦
    h.2.2.2.2.1 hconv

/-- Every Steklov eigenfunction on a bounded Lipschitz polyhedron (`\dim E \ge 1`) admits a
`C^0(\overline{\Omega})` representative agreeing a.e. on `\Omega` and `\partial\Omega`. -/
theorem polyhedral_steklov_eigenfunction_continuousOn
    (hpoly : IsBoundedLipschitzPolyhedron (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    {σ : ℝ} {u : W1p volume Ω 2} (hu : IsSteklovEigenfunction hΩ hpoly.isBounded σ u) :
    ∃ U : WithLp 2 (ℝ × E) → ℝ,
      ContinuousOn U (closure (Ω : Set (WithLp 2 (ℝ × E)))) ∧
      W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] U ∧
      (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hpoly.isBounded u :
        WithLp 2 (ℝ × E) → ℝ) =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))] U :=
  (daugeGrisvardJerisonKenig_polyhedral_steklov_regularity hpoly hΩ).elim fun _ h ↦
    h.2.2.2.2.2 σ u hu

/-- Discrete Steklov spectral resolution with polyhedral shift regularity (`\dim E \ge 1`). -/
theorem exists_steklov_eigenbasis_and_polyhedral_regularity
    (hpoly : IsBoundedLipschitzPolyhedron (Ω : Set (WithLp 2 (ℝ × E))))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))))))
      (σ : ℕ → ℝ) (u : ℕ → W1p volume Ω 2) (s₀ : ℝ),
      σ 0 = 0 ∧ 0 < σ 1 ∧ Monotone σ ∧ Tendsto σ atTop atTop ∧
      (∀ k, IsWeaklyHarmonicH1 (u k)) ∧
      (∀ k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hpoly.isBounded (u k) = basis k) ∧
      (∀ (k : ℕ) (v : W1p volume Ω 2), ⟪W1p.gradient (u k), W1p.gradient v⟫_ℝ =
        σ k * ⟪basis k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hpoly.isBounded v⟫_ℝ) ∧
      (∀ s : ℝ, IsSteklovEigenvalue hΩ hpoly.isBounded s ↔ ∃ k, σ k = s) ∧
      (∀ v : W1p volume Ω 2, ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hpoly.isBounded v x
          ∂μHE[finrank ℝ E] = 0 →
        σ 1 * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hpoly.isBounded v‖ ^ 2 ≤
          ‖W1p.gradient v‖ ^ 2) ∧
      0 < s₀ ∧ s₀ ≤ 1 ∧ (Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))) → s₀ = 1) ∧
      (∀ (s : ℝ) (hs0 : 0 < s) (_hss₀ : s < s₀) (hs1 : s ≤ 1), ∃ Cs : ℝ, 0 < Cs ∧ ∀ k : ℕ,
        MemDomainHsScale Ω s hs0.le hs1 (u k) ∧
        domainHsScaleNorm Ω s hs0.le hs1 (u k) ≤ Cs * (1 + σ k) * ‖u k‖) ∧
      (Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))) → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k : ℕ,
        MemDomainHsScale Ω 1 zero_le_one le_rfl (u k) ∧
        domainHsScaleNorm Ω 1 zero_le_one le_rfl (u k) ≤ C₁ * (1 + σ k) * ‖u k‖) ∧
      (∀ k : ℕ, ∃ U : WithLp 2 (ℝ × E) → ℝ,
        ContinuousOn U (closure (Ω : Set (WithLp 2 (ℝ × E)))) ∧
        W1p.value (u k) =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] U ∧
        (basis k : WithLp 2 (ℝ × E) → ℝ)
          =ᵐ[frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))] U) := by
  refine (exists_hilbertBasis_nat_isSteklovEigenvalue hΩ hpoly.isBounded hpoly.isPreconnected
    hpoly.nonempty).elim fun basis h ↦ h.elim fun σ h ↦ h.elim fun u h ↦ ?_
  rcases h with ⟨hσ0, hσ1, hmono, htend, hharm, htr, heq, hiff, hpoinc⟩
  obtain ⟨s₀, hs₀0, hs₀1, hconv_s₀, hshift, hh2, hcont⟩ :=
    daugeGrisvardJerisonKenig_polyhedral_steklov_regularity hpoly hΩ
  have heig : ∀ k : ℕ, IsSteklovEigenfunction hΩ hpoly.isBounded (σ k) (u k) := fun k ↦
    (isSteklovEigenfunction_iff hΩ hpoly.isBounded (σ k) (u k)).2 ⟨fun h0 ↦ by
      have hb1 := basis.orthonormal.1 k; rw [← htr k, h0, map_zero, norm_zero] at hb1
      exact zero_ne_one hb1, fun v ↦ by rw [heq k v, htr k]⟩
  exact ⟨basis, σ, u, s₀, hσ0, hσ1, hmono, htend, hharm, htr, heq, hiff, hpoinc,
    hs₀0, hs₀1, hconv_s₀,
    fun s hs0 hss₀ hs1 ↦
      let ⟨Cs, hCs, hbd⟩ := hshift s hs0 hss₀ hs1; ⟨Cs, hCs, fun k ↦ hbd _ _ (heig k)⟩,
    fun hconv ↦ let ⟨C₁, hC₁, hbd⟩ := hh2 hconv; ⟨C₁, hC₁, fun k ↦ hbd _ _ (heig k)⟩,
    fun k ↦ let ⟨U, hUc, hUv, hUt⟩ := hcont (σ k) (u k) (heig k); ⟨U, hUc, hUv, htr k ▸ hUt⟩⟩

/-- Variable-coefficient Steklov eigenmode `H^{1+r}(\Omega)` regularity (`0 < r < 1/2`). -/
theorem varSteklovEigenfunction_domain_regularity
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ Creg : ℝ, 0 < Creg ∧ ∀ (lam : ℝ) (u : W1p volume Ω 2),
      IsNormalizedVarSteklovEigenpair hΩ hb hcoeff.memLp_alpha_top hcoeff.memLp_beta_top lam u →
        MemDomainHsScale Ω r hr0.le (by linarith) u ∧
        domainHsScaleNorm Ω r hr0.le (by linarith) u ≤ Creg * lam := by
  obtain ⟨Creg, hCreg, hreg⟩ := savare_variable_robin_regularity hΩ hb hcoeff hr0 hrhalf
  refine ⟨Creg, hCreg, fun lam u hu ↦ ?_⟩
  have hnorm_f : ‖lam • W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ = lam := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hu.pos_eigenvalue hcoeff),
      ((isNormalizedVarSteklovEigenpair_iff hΩ hb hcoeff.memLp_alpha_top hcoeff.memLp_beta_top
        lam u).1 hu).1, mul_one]
  simpa only [← hu.eq_varSteklovSourceSol hcoeff, hnorm_f] using
    hreg (lam • W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u)

/-- Joint variable-coefficient Steklov eigenmode `H^{1+r}` and `H^{1/2+r}` regularity. -/
@[megatheorem_corollary]
theorem varSteklovEigenfunction_domain_and_boundary_regularity
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ (Creg Ctr : ℝ), 0 < Creg ∧ 0 < Ctr ∧ ∀ (lam : ℝ) (u : W1p volume Ω 2),
      IsNormalizedVarSteklovEigenpair hΩ hb hcoeff.memLp_alpha_top hcoeff.memLp_beta_top lam u →
        MemDomainHsScale Ω r hr0.le (by linarith) u ∧
        domainHsScaleNorm Ω r hr0.le (by linarith) u ≤ Creg * lam ∧
        MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
          (by linarith) (by linarith)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ∧
        boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
          (by linarith) (by linarith)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ≤ Ctr * Creg * lam := by
  obtain ⟨Creg, hCreg, hdom⟩ :=
    varSteklovEigenfunction_domain_regularity hΩ hb hcoeff hr0 hrhalf
  obtain ⟨Ctr, hCtr, htr⟩ := costabel_lipschitz_fractional_trace hΩ hb hr0 hrhalf
  refine ⟨Creg, Ctr, hCreg, hCtr, fun lam u hu ↦ ?_⟩
  obtain ⟨hd, hnd⟩ := hdom lam u hu; obtain ⟨hb', hnb⟩ := htr u hd
  exact ⟨hd, hnd, hb', hnb.trans ((mul_le_mul_of_nonneg_left hnd hCtr.le).trans_eq
    (mul_assoc _ _ _).symm)⟩

/-- Variable-coefficient Steklov eigenmode `H^{1/2+r}(\partial\Omega)` boundary regularity. -/
@[megatheorem_corollary]
theorem varSteklovEigenfunction_boundary_regularity
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ Cbd : ℝ, 0 < Cbd ∧ ∀ (lam : ℝ) (u : W1p volume Ω 2),
      IsNormalizedVarSteklovEigenpair hΩ hb hcoeff.memLp_alpha_top hcoeff.memLp_beta_top lam u →
        MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
          (by linarith) (by linarith)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ∧
        boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
          (by linarith) (by linarith)
          (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) ≤ Cbd * lam := by
  obtain ⟨Creg, Ctr, hCreg, hCtr, hboth⟩ :=
    varSteklovEigenfunction_domain_and_boundary_regularity hΩ hb hcoeff hr0 hrhalf
  exact ⟨Ctr * Creg, mul_pos hCtr hCreg, fun lam u hu ↦
    ⟨(hboth lam u hu).2.2.1, (hboth lam u hu).2.2.2⟩⟩

/-- Combined discrete variable-coefficient Steklov eigenbasis and Savar\'e--Costabel regularity. -/
@[megatheorem_corollary]
theorem exists_varSteklov_eigenbasis_and_regularity
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))))))
      (lam : ℕ → ℝ) (u : ℕ → W1p volume Ω 2),
      (∀ j, 0 < lam j) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ j, IsNormalizedVarSteklovEigenpair hΩ hb hcoeff.memLp_alpha_top hcoeff.memLp_beta_top
        (lam j) (u j)) ∧
      (∀ j, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (u j) = basis j) ∧
      (∀ j k, varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top (u j) (u k) =
        if j = k then lam j else 0) ∧
      (∀ (j : ℕ) (v : W1p volume Ω 2),
        varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top (u j) v =
          lam j * ⟪basis j, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ) ∧
      (∀ s : ℝ, IsVarSteklovEigenvalue hΩ hb hcoeff.memLp_alpha_top hcoeff.memLp_beta_top s ↔
        ∃ j, lam j = s) ∧
      (∀ (n : ℕ) (v : W1p volume Ω 2),
        (∀ i < n, ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v, basis i⟫_ℝ = 0) →
        lam n * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v‖ ^ 2 ≤
          varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top v v) ∧
      (∀ (r : ℝ) (hr0 : 0 < r) (hrhalf : r < 1 / 2),
        ∃ (Creg Ctr : ℝ), 0 < Creg ∧ 0 < Ctr ∧ ∀ j : ℕ,
          MemDomainHsScale Ω r hr0.le (by linarith) (u j) ∧
          domainHsScaleNorm Ω r hr0.le (by linarith) (u j) ≤ Creg * lam j ∧
          MemBoundaryHsScale (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
            (by linarith) (by linarith) (basis j) ∧
          boundaryHsScaleNorm (Ω : Set (WithLp 2 (ℝ × E))) (1 / 2 + r)
            (by linarith) (by linarith) (basis j) ≤
            Ctr * Creg * lam j) := by
  refine (exists_hilbertBasis_nat_isVarSteklovEigenvalue hΩ hb hne hcoeff).elim
    fun basis h ↦ h.elim fun lam h ↦ h.elim fun u h ↦ ?_
  rcases h with ⟨hpos, hmono, htend, hnorm, htr, heq, hiff, hray⟩
  refine ⟨basis, lam, u, hpos, hmono, htend, hnorm, htr, fun j k ↦ ?_, heq, hiff, hray,
    fun r hr0 hrhalf ↦ ?_⟩
  · rw [heq j (u k), htr k]
    by_cases hjk : j = k
    · subst hjk; simp [basis.orthonormal.1 j]
    · simp [hjk, basis.orthonormal.inner_eq_zero hjk]
  · obtain ⟨Creg, Ctr, hCreg, hCtr, hreg⟩ :=
      varSteklovEigenfunction_domain_and_boundary_regularity hΩ hb hcoeff hr0 hrhalf
    exact ⟨Creg, Ctr, hCreg, hCtr, fun j ↦ by simpa only [htr j] using hreg (lam j) (u j) (hnorm j)⟩

/-- Garau--Morin shape-regular boundary-face oscillation bound (`O(h_{\mathrm{mesh}}^{1/2 + r}
\lambda)`) for normalized variable-coefficient Steklov eigenpairs (`0 < r < 1/2`). -/
@[megatheorem_corollary]
theorem varSteklov_eigenfunction_face_oscillation_bound
    {ι : Type*} (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {r : ℝ} (hr0 : 0 < r) (hrhalf : r < 1 / 2) :
    ∃ (Creg Ctr : ℝ), 0 < Creg ∧ 0 < Ctr ∧
      ∀ {Cshape hmesh : ℝ}, 0 ≤ Cshape → 0 ≤ hmesh →
        ∀ (F : Finset ι) {e : ι → Set (WithLp 2 (ℝ × E))} {h : ι → ℝ},
        (∀ j ∈ F, ∀ k ∈ F, j ≠ k →
          frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) (e j ∩ e k) = 0) →
        (∀ k ∈ F, MeasurableSet (e k)) →
        (∀ k ∈ F, 0 < frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) (e k)) →
        (∀ k ∈ F, frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) (e k) ≠ ⊤) →
        (∀ k ∈ F, 0 ≤ h k ∧ h k ≤ hmesh) →
        (∀ k ∈ F, ∀ x ∈ e k, ∀ y ∈ e k, ‖x - y‖ ≤ h k) →
        (∀ k ∈ F, h k ^ (Module.finrank ℝ E : ℝ) ≤
          Cshape * (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E))) (e k)).toReal) →
        ∀ {lam : ℝ} {u : W1p volume Ω 2},
          IsNormalizedVarSteklovEigenpair hΩ hb hcoeff.memLp_alpha_top
            hcoeff.memLp_beta_top lam u →
          Real.sqrt (∫ x in ⋃ k ∈ F, e k,
              (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u x -
                piecewiseBoundaryConst (Ω : Set (WithLp 2 (ℝ × E))) F e
                  (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) x) ^ 2
              ∂frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))) ≤
            Real.sqrt (Cshape / 2) * (Ctr * Creg) * hmesh ^ (1 / 2 + r) * lam := by
  obtain ⟨Creg, Ctr, hCreg, hCtr, hreg⟩ :=
    varSteklovEigenfunction_domain_and_boundary_regularity hΩ hb hcoeff hr0 hrhalf
  refine ⟨Creg, Ctr, hCreg, hCtr, fun hCshape hhmesh F e h hdisj hm hp hf hh hd hs lam u hu ↦ ?_⟩
  obtain ⟨_, _, hmem_bd, hnorm_bd⟩ := hreg lam u hu
  refine (sqrt_setIntegral_sub_piecewiseBoundaryConst_sq_le (by linarith : (0 : ℝ) < 1 / 2 + r)
    (by linarith : 1 / 2 + r < 1) hCshape hhmesh hmem_bd F hdisj hm hp hf hh hd hs).trans <|
      (mul_le_mul_of_nonneg_left hnorm_bd
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hhmesh _))).trans_eq (by ring)
end MegatheoremCorollaries

end TauCeti

end
