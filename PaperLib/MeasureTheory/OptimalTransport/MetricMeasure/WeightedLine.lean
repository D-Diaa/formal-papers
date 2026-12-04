/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureCondition
public import PaperLib.MeasureTheory.OptimalTransport.MetricMeasure.Isomorphism
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weighted Euclidean Lines and Weighted-Line Splitting

Develops the one-dimensional weighted Euclidean metric-measure spaces
`weightedLineMetricMeasure K a` modeling `(ℝ, |·|, exp (-((K / 2) x^2 + a x)) dx)` together with
the metric-measure weighted-line splitting predicate `SplitsOffWeightedLine` at curvature `K : ℝ`.
Requiring both `Nonempty Y` and `IsRCDInfinity MY K` on the transverse factor excludes degenerate
empty or zero-measure splittings. All definitions and theorems are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.MeasureTheory.OptimalTransport.weightedLineMetricMeasure`: the weighted Euclidean
  line `(ℝ, |·|, exp (-((K / 2) x^2 + a x)) dx)`.
- `PaperLib.MeasureTheory.OptimalTransport.SplitsOffWeightedLine`: predicate asserting that a
  metric-measure space is isomorphic to `prodMetricMeasure (weightedLineMetricMeasure K a) MY`
  for some nonempty `RCD(K, ∞)` space `MY` and drift parameter `a : ℝ`.

## Main results

- `PaperLib.MeasureTheory.OptimalTransport.weightedLineMetricMeasure_reference_def`: reference
  measure formula for `weightedLineMetricMeasure`.
- `PaperLib.MeasureTheory.OptimalTransport.weightedLineMetricMeasure_zero_zero_reference`:
  simplification of `(weightedLineMetricMeasure 0 0).reference` to Lebesgue `volume`.
- `PaperLib.MeasureTheory.OptimalTransport.weightedLineMetricMeasure_reference_ne_zero`:
  nonvanishing of `(weightedLineMetricMeasure K a).reference` for all `K, a : ℝ`.
- `PaperLib.MeasureTheory.OptimalTransport.splitsOffWeightedLine_def`: definitional
  characterization of `SplitsOffWeightedLine`.
- `PaperLib.MeasureTheory.OptimalTransport.SplitsOffWeightedLine.nonempty`: nonemptiness of any
  space splitting off a weighted line.
- `PaperLib.MeasureTheory.OptimalTransport.SplitsOffWeightedLine.reference_ne_zero`: nonvanishing
  of the reference measure for any space splitting off a weighted line.
- `PaperLib.MeasureTheory.OptimalTransport.SplitsOffWeightedLine.of_iso`: invariance of
  `SplitsOffWeightedLine` under `MetricMeasureIso`.
- `PaperLib.MeasureTheory.OptimalTransport.splitsOffWeightedLine_weightedLineMetricMeasure`: every
  weighted Euclidean line splits off a weighted line at curvature `K`.
- `PaperLib.MeasureTheory.OptimalTransport.not_splitsOffWeightedLine_zero`: the zero-measure
  space `(ℝ, |·|, 0)` does not split off a weighted line.

## References

* D. Bakry and M. Émery, *Diffusions hypercontractives*, Séminaire de Probabilités XIX 1983/84,
  Lecture Notes in Math. 1123, Springer, 1985, doi:10.1007/bfb0075847.
* D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*,
  Grundlehren der mathematischen Wissenschaften 348, Springer, 2013,
  doi:10.1007/978-3-319-00227-9.
* L. Ambrosio, N. Gigli, and G. Savaré, *Metric measure spaces with Riemannian Ricci curvature
  bounded from below*, Duke Math. J. **163** (2014), 1405–1490, doi:10.1215/00127094-2681605.
* K.-T. Sturm, *On the geometry of metric measure spaces*, Acta Math. **196** (2006), 65–131,
  doi:10.1007/s11511-006-0002-8.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften 338,
  Springer-Verlag, Berlin–Heidelberg, 2009, doi:10.1007/978-3-540-71050-9.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace PaperLib.MeasureTheory.OptimalTransport

universe u

section WeightedLine

/-- The **weighted Euclidean line** `(ℝ, |·|, exp (-((K / 2) x^2 + a x)) dx)`. -/
def weightedLineMetricMeasure (K a : ℝ) : TauCeti.MetricMeasureSpace ℝ where
  reference :=
    volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-((K / 2) * x ^ 2 + a * x))))
  finite_bounded s hs := by
    obtain ⟨R, hR⟩ := hs.subset_closedBall (0 : ℝ)
    let R' : ℝ := max R 0
    have hsub : s ⊆ Set.Icc (-R') R' := fun x hx ↦ abs_le.1
      ((by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx : |x| ≤ R).trans
        (le_max_left R 0))
    let B : ℝ := (|K| / 2) * R' ^ 2 + |a| * R'
    have hle (x : ℝ) (hx : x ∈ Set.Icc (-R') R') :
        Real.exp (-((K / 2) * x ^ 2 + a * x)) ≤ Real.exp B := by
      have hxabs : |x| ≤ R' := abs_le.2 hx
      have hsq : x ^ 2 ≤ R' ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) hxabs 2
      have h1 : -((K / 2) * x ^ 2) ≤ (|K| / 2) * R' ^ 2 := (neg_le_abs _).trans <| by
        rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          abs_of_nonneg (sq_nonneg x)]
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : -(a * x) ≤ |a| * R' := (neg_le_abs _).trans <| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hxabs (abs_nonneg a)
      exact Real.exp_le_exp.2 (by dsimp [B]; linarith)
    calc
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-((K / 2) * x ^ 2 + a * x)))) s
          ≤ ∫⁻ x in Set.Icc (-R') R',
              ENNReal.ofReal (Real.exp (-((K / 2) * x ^ 2 + a * x))) :=
            (measure_mono hsub).trans_eq (withDensity_apply _ measurableSet_Icc)
      _ ≤ ∫⁻ _ in Set.Icc (-R') R', ENNReal.ofReal (Real.exp B) :=
            setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal (hle x hx)
      _ < ∞ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top

/-- Reference measure formula for `weightedLineMetricMeasure`. -/
theorem weightedLineMetricMeasure_reference_def (K a : ℝ) :
    (weightedLineMetricMeasure K a).reference =
      volume.withDensity
        (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-((K / 2) * x ^ 2 + a * x)))) := by
  rfl

/-- At `K = 0` and `a = 0`, the reference measure of `weightedLineMetricMeasure 0 0` is Lebesgue
`volume`. -/
@[simp]
theorem weightedLineMetricMeasure_zero_zero_reference :
    (weightedLineMetricMeasure 0 0).reference = volume := by
  rw [weightedLineMetricMeasure_reference_def]
  simp

/-- For every `K, a : ℝ`, the weighted Euclidean line has nonvanishing reference measure. -/
theorem weightedLineMetricMeasure_reference_ne_zero (K a : ℝ) :
    (weightedLineMetricMeasure K a).reference ≠ 0 := by
  intro hzero
  have huniv : (weightedLineMetricMeasure K a).reference Set.univ = 0 := by
    rw [hzero]
    rfl
  rw [weightedLineMetricMeasure_reference_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at huniv
  have hmeas :
      Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-((K / 2) * x ^ 2 + a * x)))) := by
    fun_prop
  rw [lintegral_eq_zero_iff hmeas] at huniv
  have hne : ∀ x : ℝ, ENNReal.ofReal (Real.exp (-((K / 2) * x ^ 2 + a * x))) ≠ 0 :=
    fun x ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hall :
      (Set.univ : Set ℝ) =
        {x : ℝ | ENNReal.ofReal (Real.exp (-((K / 2) * x ^ 2 + a * x))) ≠ 0} :=
    (Set.eq_univ_iff_forall.mpr hne).symm
  have hnull : (volume : Measure ℝ) Set.univ = 0 := by
    rw [hall]
    exact ae_iff.mp huniv
  simp at hnull

end WeightedLine

section Splitting

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X]

/-- A metric-measure space `M` **splits off a weighted line** at curvature `K` if there exist a
nonempty `RCD(K, ∞)` metric-measure space `MY` and a drift parameter `a : ℝ` such that `M` is
isomorphic to `prodMetricMeasure (weightedLineMetricMeasure K a) MY`. -/
def SplitsOffWeightedLine (M : TauCeti.MetricMeasureSpace X) (K : ℝ) : Prop :=
  ∃ (Y : Type u) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : CompleteSpace Y)
    (_ : SecondCountableTopology Y) (_ : BorelSpace Y) (MY : TauCeti.MetricMeasureSpace Y)
    (a : ℝ),
    Nonempty Y ∧ IsRCDInfinity MY K ∧
      Nonempty (MetricMeasureIso M (prodMetricMeasure (weightedLineMetricMeasure K a) MY))

/-- Definitional characterization of `SplitsOffWeightedLine`. -/
theorem splitsOffWeightedLine_def (M : TauCeti.MetricMeasureSpace X) (K : ℝ) :
    SplitsOffWeightedLine M K ↔
      ∃ (Y : Type u) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : CompleteSpace Y)
        (_ : SecondCountableTopology Y) (_ : BorelSpace Y) (MY : TauCeti.MetricMeasureSpace Y)
        (a : ℝ),
        Nonempty Y ∧ IsRCDInfinity MY K ∧
          Nonempty (MetricMeasureIso M (prodMetricMeasure (weightedLineMetricMeasure K a) MY)) :=
  Iff.rfl

/-- Any space splitting off a weighted line has a nonempty underlying type. -/
theorem SplitsOffWeightedLine.nonempty {M : TauCeti.MetricMeasureSpace X} {K : ℝ}
    (h : SplitsOffWeightedLine M K) : Nonempty X := by
  obtain ⟨Y, _, _, _, _, _, MY, a, ⟨y₀⟩, _, ⟨iso⟩⟩ := h
  exact ⟨iso.invHom (WithLp.toLp 2 ((0 : ℝ), y₀))⟩

/-- Any space splitting off a weighted line has nonvanishing reference measure. -/
theorem SplitsOffWeightedLine.reference_ne_zero {M : TauCeti.MetricMeasureSpace X} {K : ℝ}
    (h : SplitsOffWeightedLine M K) : M.reference ≠ 0 := by
  obtain ⟨Y, _, _, _, _, _, MY, a, hne, hMY, ⟨iso⟩⟩ := h
  intro hzero
  have : Nonempty Y := hne
  have hprodZero : (prodMetricMeasure (weightedLineMetricMeasure K a) MY).reference = 0 := by
    rw [← iso.measurePreserving.map_eq, hzero, Measure.map_zero]
  have huniv :
      (prodMetricMeasure (weightedLineMetricMeasure K a) MY).reference Set.univ = 0 := by
    rw [hprodZero]
    rfl
  rw [prodMetricMeasure_reference,
    Measure.map_apply (WithLp.measurable_toLp 2 (ℝ × Y)) MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero,
    Measure.measure_univ_eq_zero, Measure.measure_univ_eq_zero] at huniv
  rcases huniv with hline | hMYzero
  · exact weightedLineMetricMeasure_reference_ne_zero K a hline
  · exact hMY.reference_ne_zero hMYzero

/-- `SplitsOffWeightedLine` transfers across metric-measure isomorphisms. -/
theorem SplitsOffWeightedLine.of_iso {X' : Type u} [MetricSpace X'] [MeasurableSpace X']
    [CompleteSpace X'] [SecondCountableTopology X'] [BorelSpace X']
    {M : TauCeti.MetricMeasureSpace X} {M' : TauCeti.MetricMeasureSpace X'} {K : ℝ}
    (e : MetricMeasureIso M' M) (h : SplitsOffWeightedLine M K) :
    SplitsOffWeightedLine M' K := by
  obtain ⟨Y, _, _, _, _, _, MY, a, hne, hMY, ⟨iso⟩⟩ := h
  exact ⟨Y, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, MY, a,
    hne, hMY, ⟨e.trans iso⟩⟩

end Splitting

section SplittingTheorems

/-- Every weighted line `weightedLineMetricMeasure K a` splits off a weighted line at curvature `K`
via the one-point Dirac `RCD(K, ∞)` factor `Unit`. -/
theorem splitsOffWeightedLine_weightedLineMetricMeasure (K a : ℝ) :
    SplitsOffWeightedLine (weightedLineMetricMeasure K a) K := by
  let MY : TauCeti.MetricMeasureSpace Unit := TauCeti.MetricMeasureSpace.ofFinite (Measure.dirac ())
  refine ⟨Unit, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, MY, a,
    Nonempty.intro (), isRCDInfinity_dirac_unit K, ⟨?_⟩⟩
  let toF : ℝ → WithLp 2 (ℝ × Unit) := fun x ↦ WithLp.toLp 2 (x, ())
  let invF : WithLp 2 (ℝ × Unit) → ℝ := fun z ↦ (WithLp.ofLp z).fst
  have hed (z₁ z₂ : WithLp 2 (ℝ × Unit)) :
      edist z₁ z₂ = edist (WithLp.ofLp z₁).fst (WithLp.ofLp z₂).fst := by
    rw [WithLp.prod_edist_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Subsingleton.elim z₁.snd z₂.snd, edist_self,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2), add_zero, one_div]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hm_pair : Measurable (fun x : ℝ ↦ (x, ())) := by fun_prop
  have hto_meas : Measurable toF := (WithLp.measurable_toLp 2 (ℝ × Unit)).comp hm_pair
  have hinv_meas : Measurable invF := measurable_fst.comp (WithLp.measurable_ofLp 2 (ℝ × Unit))
  have hprod_map : ((weightedLineMetricMeasure K a).reference).map toF =
      (prodMetricMeasure (weightedLineMetricMeasure K a) MY).reference := by
    rw [prodMetricMeasure_reference, TauCeti.MetricMeasureSpace.reference_ofFinite]
    have h1 : (weightedLineMetricMeasure K a).reference.prod (Measure.dirac ()) =
        ((weightedLineMetricMeasure K a).reference).map (fun x : ℝ ↦ (x, ())) := by
      ext s hs
      rw [Measure.prod_apply hs, Measure.map_apply hm_pair hs]
      have hind : (fun x : ℝ ↦ (Measure.dirac ()) (Prod.mk x ⁻¹' s)) =
          ((fun x : ℝ ↦ (x, ())) ⁻¹' s).indicator 1 := by
        ext x
        by_cases hx : (x, ()) ∈ s <;> simp [Set.indicator, hx]
      rw [hind, lintegral_indicator_one (hm_pair hs)]
    rw [h1, Measure.map_map (WithLp.measurable_toLp 2 (ℝ × Unit)) hm_pair]
    rfl
  have hinv_map : (prodMetricMeasure (weightedLineMetricMeasure K a) MY).reference.map invF =
      (weightedLineMetricMeasure K a).reference := by
    rw [← hprod_map, Measure.map_map hinv_meas hto_meas]
    simp [invF, toF, Function.comp_def]
  exact ⟨⟨toF, fun x₁ x₂ ↦ by simpa [toF] using hed (toF x₁) (toF x₂), ⟨hto_meas, hprod_map⟩⟩,
    ⟨invF, fun z₁ z₂ ↦ (hed z₁ z₂).symm, ⟨hinv_meas, hinv_map⟩⟩,
    fun _ ↦ rfl, fun z ↦ WithLp.ofLp_injective 2 (Prod.ext rfl (Subsingleton.elim _ _))⟩

/-- The zero-measure space `(ℝ, |·|, 0)` does not split off a weighted line for any `K : ℝ`. -/
theorem not_splitsOffWeightedLine_zero (K : ℝ) :
    ¬ SplitsOffWeightedLine (TauCeti.MetricMeasureSpace.ofFinite (0 : Measure ℝ)) K := by
  intro h
  have hne := h.reference_ne_zero
  rw [TauCeti.MetricMeasureSpace.reference_ofFinite] at hne
  exact hne rfl

end SplittingTheorems

section Witnesses

-- Non-vacuity witness for nontrivial parameters: `(ℝ, |·|, exp (-(x^2 / 2 - 2 x)) dx)` splits
-- off a weighted line at curvature `1`, whereas `(ℝ, |·|, 0)` does not.
example :
    SplitsOffWeightedLine (weightedLineMetricMeasure 1 (-2)) 1 ∧
      (weightedLineMetricMeasure 1 (-2)).reference ≠ 0 ∧
      ¬ SplitsOffWeightedLine (TauCeti.MetricMeasureSpace.ofFinite (0 : Measure ℝ)) 1 :=
  ⟨splitsOffWeightedLine_weightedLineMetricMeasure 1 (-2),
    weightedLineMetricMeasure_reference_ne_zero 1 (-2),
    not_splitsOffWeightedLine_zero 1⟩

end Witnesses

end PaperLib.MeasureTheory.OptimalTransport
