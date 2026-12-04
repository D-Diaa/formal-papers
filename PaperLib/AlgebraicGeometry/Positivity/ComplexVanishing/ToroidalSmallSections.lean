module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.SeveralComplexVariables.OhsawaTakegoshi.SharpExtension
public import PaperLib.Analysis.SeveralComplexVariables.ToroidalCompactification.CuspIntegrability
public import PaperLib.AlgebraicGeometry.Arakelov.SubharmonicSupDistortion
public import PaperLib.AlgebraicGeometry.Arakelov.SupSiuVolume.BernsteinMarkov
public import PaperLib.AlgebraicGeometry.Arithmetic.Arakelov.MoriwakiSmallSections
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NormalCrossing
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.SurfacePrincipalization

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Toroidal Small Sections, Ideal Principalization, and $L^2$-to-Supremum Norm Comparisons

This module develops four standalone components proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. **Ideal principalization** (`HasIdealPrincipalization`): bridges from principalizations, log
   resolutions, effective Cartier divisors, strong resolutions, Zariski surface principalization,
   and the zero-ideal obstruction.
2. **Archimedean $L^2$-to-supremum comparisons & Ohsawa–Takegoshi extension**: data-only
   `ToroidalSectionMetric` / `ToroidalSectionMetricDatum` (zero `: Prop` fields), Bernstein–Markov
   persistence of `toroidalSupComparisonConst`, Lipschitz Gromov and continuous Zhang–Yuan
   chart-atlas comparisons, first-principles Poincaré logarithmic cusp bounds on punctured
   polydiscs (deriving `(1 + log (k + 2)) ^ (α * d / 2)` from `PolydiscCauchy` and
   `poincareCuspDensity`), and Ohsawa–Takegoshi $L^2$ extension with shrunk-polydisc supremum
   control.
3. **Minimal-$L^2$ nonvanishing lifts & graded section rings**: unique orthogonal minimal-$L^2$
   nonvanishing lifts under vanishing restriction cokernel (`Subsingleton (Q ⧸ range ev)`) coupled
   linearly and $L^2$-isometrically to Lipschitz Hermitian chart atlases, plus two-sided bounds and
   positive-volume small-section existence on `GradedHermitianSectionRing`.
4. **Closed ground realizations & sharpness counterexamples**: four closed `0`-binder witnesses
   (2D $H^0(\mathbb{P}^1, \mathcal{O}(1))$ Fubini–Study evaluation with nontrivial kernel, complex
   two-ball Ohsawa–Takegoshi extension, punctured-bidisc Poincaré cusp comparison coupled with
   `specZGradedSectionRing 1`, and scheme principalization on $\mathbb{A}^2_{\mathbb{Q}}$ and
   $\mathrm{Spec}\,\mathbb{Z}$) plus four sharpness counterexamples.

## References
* T. Ohsawa & K. Takegoshi, Math. Z. **195** (1987), DOI `10.1007/bf01166457`.
* Z. Błocki, Invent. Math. **193** (2013), DOI `10.1007/s00222-012-0423-2`.
* J. Włodarczyk, J. Amer. Math. Soc. **18** (2005), DOI `10.1090/s0894-0347-05-00493-5`.
* O. Zariski, Ann. of Math. **40** (1939), DOI `10.2307/1968949`.
* J. Kollár & S. Mori, *Birational Geometry of Algebraic Varieties* (1998),
  DOI `10.1017/cbo9780511662560`.
* S. Zhang, J. Amer. Math. Soc. **8** (1995), DOI `10.1090/s0894-0347-1995-1254133-7`.
* X. Yuan, Invent. Math. **173** (2008), DOI `10.1007/s00222-008-0127-9`.
* A. Moriwaki, J. Algebraic Geom. **18** (2009), DOI `10.1090/S1056-3911-08-00500-6`.
* A. Ash, D. Mumford, M. Rapoport, Y.-S. Tai, *Smooth Compactifications* (2010),
  DOI `10.1017/cbo9780511674693`.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Metric Module NumberField Real Set
open Submodule TopologicalSpace TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Arakelov
open PaperLib.AlgebraicGeometry.Arithmetic.Arakelov
open scoped ENNReal NNReal Pointwise Topology

namespace PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing

/-! ## Section 1: Ideal Principalization and Resolution Bridges -/

section IdealPrincipalization

/-- A quasi-coherent ideal sheaf `I` on a scheme `X` admits an *ideal principalization*
(Hironaka 1964; Włodarczyk 2005; Kollár 2007) if there exist a scheme `Y` and a morphism
`f : Y ⟶ X` satisfying `AlgebraicGeometry.IsPrincipalization I f`. -/
@[expose] def HasIdealPrincipalization {X : Scheme.{u}} (I : X.IdealSheafData) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.IsPrincipalization I f

/-- Characterization of `HasIdealPrincipalization` as existence of a principalizing morphism. -/
theorem hasIdealPrincipalization_iff {X : Scheme.{u}} (I : X.IdealSheafData) :
    HasIdealPrincipalization I ↔
      ∃ (Y : Scheme.{u}) (f : Y ⟶ X), AlgebraicGeometry.IsPrincipalization I f :=
  Iff.rfl

/-- Any concrete principalization `f : Y ⟶ X` witnesses `HasIdealPrincipalization I`. -/
theorem hasIdealPrincipalization_of_isPrincipalization {Y X : Scheme.{u}}
    {I : X.IdealSheafData} (f : Y ⟶ X) [hf : AlgebraicGeometry.IsPrincipalization I f] :
    HasIdealPrincipalization I :=
  ⟨Y, f, hf⟩

/-- Any log resolution `f : Y ⟶ X` of `(X, I)` over a field `K` witnesses
`HasIdealPrincipalization I`. -/
theorem hasIdealPrincipalization_of_isLogResolution (K : Type u) [Field K] {Y X : Scheme.{u}}
    [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
    {I : X.IdealSheafData} (f : Y ⟶ X) [f.IsOver (Spec (.of K))]
    [hf : AlgebraicGeometry.IsLogResolution K I f] :
    HasIdealPrincipalization I :=
  ⟨Y, f, hf.toIsPrincipalization⟩

/-- On a regular scheme `X`, every effective Cartier ideal sheaf `I` satisfies
`HasIdealPrincipalization I`, witnessed by `𝟙 X`. -/
theorem hasIdealPrincipalization_of_isEffectiveCartier {X : Scheme.{u}} [IsRegular X]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) :
    HasIdealPrincipalization I :=
  ⟨X, 𝟙 X,
    { toIsDesingularization := (AlgebraicGeometry.isDesingularization_id_iff X).mpr inferInstance
      isEffectiveCartier_comap := by simpa using hI
      isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun _ _ ↦ inferInstance }⟩

/-- Ideal principalization of the unit ideal sheaf `⊤` is equivalent to admitting a strong
resolution of singularities (`AlgebraicGeometry.AdmitsStrongResolution X`). -/
theorem hasIdealPrincipalization_top_iff_admitsStrongResolution (X : Scheme.{u}) :
    HasIdealPrincipalization (⊤ : X.IdealSheafData) ↔
      AlgebraicGeometry.AdmitsStrongResolution X := by
  rw [hasIdealPrincipalization_iff, AlgebraicGeometry.admitsStrongResolution_iff]
  exact ⟨fun ⟨Y, f, hf⟩ ↦ ⟨Y, f, (AlgebraicGeometry.isPrincipalization_top_iff f).mp hf⟩,
    fun ⟨Y, f, hf⟩ ↦ ⟨Y, f, (AlgebraicGeometry.isPrincipalization_top_iff f).mpr hf⟩⟩

/-- Pulling back along a strong resolution `f : Y ⟶ X` descends `HasIdealPrincipalization` from
`I.comap f` to `I`. -/
theorem hasIdealPrincipalization_of_strongResolution_pullback {Y X : Scheme.{u}} (f : Y ⟶ X)
    [AlgebraicGeometry.IsStrongResolution f] {I : X.IdealSheafData}
    (hI : HasIdealPrincipalization (I.comap f)) :
    HasIdealPrincipalization I := by
  rcases hI with ⟨Z, g, hg⟩
  exact ⟨Z, g ≫ f, AlgebraicGeometry.IsPrincipalization.comp_of_isStrongResolution I f g⟩

private lemma comap_open_eq_top_of_disjoint_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens) (hU : (U : Set X) ⊆ (I.support : Set X)ᶜ) : I.comap U.ι = ⊤ := by
  rw [Scheme.IdealSheafData.comap_eq_top_iff, eq_top_iff]
  exact fun x _ ↦ hU x.2

/-- **Zariski Surface Ideal Principalization Bridge**: on any regular Noetherian scheme `Y` of
topological Krull dimension at most `2`, every ideal sheaf `I` with dense support complement
satisfies `HasIdealPrincipalization I`. -/
theorem hasIdealPrincipalization_of_regularSurface_dense {Y : Scheme.{u}} [IsRegular Y]
    [IsNoetherian Y] (hdim : topologicalKrullDim Y ≤ 2) (I : Y.IdealSheafData)
    (hI : Dense (I.support.compl : Set Y)) :
    HasIdealPrincipalization I := by
  obtain ⟨_, Z, h, htower, hCartier, hIso⟩ :=
    AlgebraicGeometry.exists_pointBlowupTower_principalization hdim I hI
  refine ⟨Z, h,
    { toIsDesingularization :=
        { toIsModification := htower.isModification
          isRegular_source := (htower.isRegular_and_dim hdim).1 }
      isEffectiveCartier_comap := hCartier
      isIso_morphismRestrict_of_subset_regularLocus_diff_support := fun U hU ↦
        hIso U ((comap_open_eq_top_of_disjoint_support I U fun _ hx ↦ (hU hx).2) ▸
          Scheme.IdealSheafData.isEffectiveCartier_top _) }⟩

/-- **Zero-Ideal Obstruction**: on any nonempty scheme `X`, the zero ideal sheaf `⊥` does not admit
an ideal principalization. -/
theorem not_hasIdealPrincipalization_bot_of_nonempty {X : Scheme.{u}} [Nonempty X] :
    ¬ HasIdealPrincipalization (⊥ : X.IdealSheafData) := by
  rintro ⟨Y, f, hf⟩
  obtain ⟨U, hU_dense, _, hU_iso⟩ :=
    hf.toIsDesingularization.toIsModification.exists_isIso_morphismRestrict
  obtain ⟨u, hu⟩ := hU_dense.nonempty
  let y : Y := ((@asIso _ _ _ _ (f ∣_ U) hU_iso).inv ⟨u, hu⟩).1
  have hcart : (⊥ : Y.IdealSheafData).IsEffectiveCartier := by
    simpa [Scheme.IdealSheafData.comap_bot] using hf.isEffectiveCartier_comap
  let i := Y.affineCover.idx y
  let V : Y.affineOpens :=
    ⟨(Y.affineCover.f i).opensRange, AlgebraicGeometry.isAffineOpen_opensRange (Y.affineCover.f i)⟩
  obtain ⟨a, ha_reg, ha_eq⟩ := hcart.exists_map_germ_eq_span_singleton V (Y.affineCover.covers y)
  have hbotV : ((⊥ : Y.IdealSheafData).ideal V) = ⊥ := rfl
  rw [hbotV, Ideal.map_bot] at ha_eq
  have ha0 : a = 0 := Ideal.mem_bot.mp (ha_eq ▸ Ideal.mem_span_singleton_self a)
  exact one_ne_zero (ha_reg (by simp [ha0]))

end IdealPrincipalization

/-! ## Section 2: `ToroidalSectionMetricDatum`, Atlas & Poincaré Cusp Comparisons, and
Ohsawa–Takegoshi Supremum Extension -/

section ToroidalMetricAndComparisons

/-- Data-only archimedean metric and norm record for a holomorphic or algebraic section of weight
`k` in complex dimension `d`. Contains strictly mathematical data (zero `: Prop` fields). -/
@[ext]
structure ToroidalSectionMetric where
  /-- Complex dimension `d` of the ambient space or toroidal chart. -/
  dim : ℕ
  /-- Algebraic tensor-power weight `k` of the section. -/
  weight : ℕ
  /-- Archimedean `L²`-norm `‖s‖_{L²}` of the section. -/
  l2Norm : ℝ
  /-- Archimedean supremum norm `‖s‖_{sup}` of the section. -/
  supNorm : ℝ
  /-- Bergman/subharmonic distortion constant `B` on the compact core or chart. -/
  bergmanDistortionConst : ℝ
  /-- Logarithmic boundary/cusp growth parameter `β` along the toroidal divisor. -/
  logBoundaryGrowth : ℝ

/-- Public data-only toroidal section metric datum (zero `: Prop` fields), encoding `L²` norm,
supremum norm, Bergman/subharmonic distortion constant, logarithmic boundary growth parameter,
complex dimension `d`, and algebraic section weight `k`. -/
abbrev ToroidalSectionMetricDatum := ToroidalSectionMetric

/-- Explicit archimedean $L^2$-to-supremum comparison constant at weight `k`, dimension `d`,
Bergman constant `B`, and logarithmic boundary growth parameter `β`:
`B * (k + 1) ^ d * (1 + Real.log (k + 2)) ^ β`. -/
@[expose] noncomputable def toroidalSupComparisonConst
    (bergmanConst logGrowth : ℝ) (k d : ℕ) : ℝ :=
  bergmanConst * ((k : ℝ) + 1) ^ d * (1 + Real.log ((k : ℝ) + 2)) ^ logGrowth

/-- Comparison constant evaluated on a `ToroidalSectionMetricDatum`. -/
@[expose] noncomputable def ToroidalSectionMetric.supComparisonConst
    (datum : ToroidalSectionMetricDatum) : ℝ :=
  toroidalSupComparisonConst datum.bergmanDistortionConst datum.logBoundaryGrowth
    datum.weight datum.dim

private lemma one_lt_one_add_log_add_two (k : ℕ) : 1 < 1 + Real.log ((k : ℝ) + 2) := by
  linarith [Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) < (k : ℝ) + 2)]

private lemma one_le_logBoundaryFactor {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) :
    1 ≤ (1 + Real.log ((k : ℝ) + 2)) ^ β :=
  Real.one_le_rpow (one_lt_one_add_log_add_two k).le hβ

private lemma one_add_log_add_two_le_two_mul_succ (k : ℕ) :
    1 + Real.log ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) := by
  linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2),
    Nat.cast_nonneg (α := ℝ) k]

/-- **Polynomial Distortion Persistence Under Logarithmic Boundary Growth**: for `1 ≤ B` and
`0 ≤ β`, `k ↦ toroidalSupComparisonConst B β k d` satisfies `HasPolySupDistortion` with constant
`B * 2 ^ Nat.ceil β` and exponent `d + Nat.ceil β`. -/
theorem hasPolySupDistortion_toroidalSupComparisonConst {B β : ℝ} (hB : 1 ≤ B) (hβ : 0 ≤ β)
    (d : ℕ) :
    BernsteinMarkov.HasPolySupDistortion (fun k : ℕ ↦ toroidalSupComparisonConst B β k d)
      (B * (2 : ℝ) ^ Nat.ceil β) (d + Nat.ceil β) := by
  have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ Nat.ceil β := one_le_pow₀ (by norm_num)
  refine ⟨by nlinarith, fun k ↦ ⟨?_, ?_⟩⟩
  · unfold toroidalSupComparisonConst
    have hpow : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ d :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hlog := one_le_logBoundaryFactor hβ k
    nlinarith [show (1 : ℝ) ≤ B * ((k : ℝ) + 1) ^ d by nlinarith]
  · unfold toroidalSupComparisonConst
    have hbase : (1 : ℝ) ≤ 1 + Real.log ((k : ℝ) + 2) := (one_lt_one_add_log_add_two k).le
    have hrpow : (1 + Real.log ((k : ℝ) + 2)) ^ β ≤ (2 * ((k : ℝ) + 1)) ^ Nat.ceil β :=
      (Real.rpow_le_rpow_of_exponent_le hbase (Nat.le_ceil β)).trans <| by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by linarith) (one_add_log_add_two_le_two_mul_succ k) _
    calc B * ((k : ℝ) + 1) ^ d * (1 + Real.log ((k : ℝ) + 2)) ^ β
        ≤ B * ((k : ℝ) + 1) ^ d * (2 * ((k : ℝ) + 1)) ^ Nat.ceil β :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = B * (2 : ℝ) ^ Nat.ceil β * ((k : ℝ) + 1) ^ (d + Nat.ceil β) := by
          rw [mul_pow, pow_add]; ring

/-- **Bernstein–Markov Persistence (Polynomial + Logarithmic Boundary Regime)**: for `1 ≤ B` and
`0 ≤ β`, `k ↦ toroidalSupComparisonConst B β k d` satisfies `HasBernsteinMarkovProperty`. -/
theorem hasBernsteinMarkovProperty_toroidalSupComparisonConst {B β : ℝ} (hB : 1 ≤ B) (hβ : 0 ≤ β)
    (d : ℕ) :
    BernsteinMarkov.HasBernsteinMarkovProperty (fun k : ℕ ↦ toroidalSupComparisonConst B β k d) :=
  (hasPolySupDistortion_toroidalSupComparisonConst hB hβ d).hasBernsteinMarkovProperty

/-- **Bernstein–Markov Persistence Under General Logarithmic Boundary Factors**: multiplying any
Bernstein–Markov distortion sequence `D` by `(1 + Real.log (k + 2)) ^ β` (`0 ≤ β`) preserves
`HasBernsteinMarkovProperty`. -/
theorem hasBernsteinMarkovProperty_mul_logBoundaryFactor {D : ℕ → ℝ}
    (hD : BernsteinMarkov.HasBernsteinMarkovProperty D) {β : ℝ} (hβ : 0 ≤ β) :
    BernsteinMarkov.HasBernsteinMarkovProperty
      (fun k : ℕ ↦ D k * (1 + Real.log ((k : ℝ) + 2)) ^ β) := by
  refine ⟨fun k ↦ by nlinarith [hD.one_le k, one_le_logBoundaryFactor hβ k], ?_⟩
  have hlog_tendsto :
      Tendsto (fun k : ℕ ↦ Real.log ((1 + Real.log ((k : ℝ) + 2)) ^ β) / (k : ℝ)) atTop (𝓝 0) := by
    simpa [toroidalSupComparisonConst] using
      (hasBernsteinMarkovProperty_toroidalSupComparisonConst le_rfl hβ 0).tendsto_log_div
  have hsum := hD.tendsto_log_div.add hlog_tendsto
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [Real.log_mul (zero_lt_one.trans_le (hD.one_le k)).ne'
    (zero_lt_one.trans_le (one_le_logBoundaryFactor hβ k)).ne', add_div]

/-- Canonical constructor assembling a data-only `ToroidalSectionMetricDatum` from a Hermitian
polydisc chart atlas `A`, Lipschitz constant `L`, and holomorphic section `s`, using the actual
analytic supremum norm `√(s.sectionSupSq)` and `L²` norm `√(s.sectionL2Sq)` (`β = 0`). -/
@[expose] noncomputable def toroidalSectionMetricDatumOfAtlas
    {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {d k : ℕ}
    (A : ChartSupAtlas.HermitianChartAtlas ι X μ d) (L : ℝ)
    (s : ChartSupAtlas.HolomorphicChartSection A k) : ToroidalSectionMetricDatum where
  dim := d
  weight := k
  l2Norm := Real.sqrt s.sectionL2Sq
  supNorm := Real.sqrt s.sectionSupSq
  bergmanDistortionConst := ChartSupAtlas.gromovAtlasConst A L
  logBoundaryGrowth := 0

/-- **Archimedean Chart-Atlas $L^2$-to-Supremum Section Comparison** (Lipschitz Bergman–Gromov
regime): on any `HermitianChartAtlas` with Lipschitz potentials, the canonical
`ToroidalSectionMetricDatum` attached to `s` satisfies nonnegativity of both norms,
`datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm`, and `HasBernsteinMarkovProperty` for its
comparison sequence. -/
theorem gaga_l2_to_sup_section_comparison
    {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {d k : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ d} {L : ℝ}
    (hLip : ChartSupAtlas.HasLipschitzPotentials A L)
    (s : ChartSupAtlas.HolomorphicChartSection A k) :
    let datum := toroidalSectionMetricDatumOfAtlas A L s
    0 ≤ datum.supNorm ∧
      0 ≤ datum.l2Norm ∧
      datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm ∧
      BernsteinMarkov.HasBernsteinMarkovProperty
        (fun m : ℕ ↦ toroidalSupComparisonConst datum.bergmanDistortionConst
          datum.logBoundaryGrowth m datum.dim) := by
  intro datum
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_,
    hasBernsteinMarkovProperty_toroidalSupComparisonConst
      (ChartSupAtlas.one_le_gromovAtlasConst A L) le_rfl d⟩
  calc datum.supNorm
      = Real.sqrt s.sectionSupSq := rfl
    _ ≤ ChartSupAtlas.gromovPolyDistortion A L k * Real.sqrt s.sectionL2Sq :=
        ChartSupAtlas.sqrt_sectionSupSq_le_gromovPolyDistortion hLip s
    _ = datum.supComparisonConst * datum.l2Norm := by
        rw [ChartSupAtlas.gromovPolyDistortion_apply]
        simp only [datum, toroidalSectionMetricDatumOfAtlas,
          ToroidalSectionMetric.supComparisonConst, toroidalSupComparisonConst, Real.rpow_zero,
          mul_one]

/-- **Continuous-Metric Chart-Atlas $L^2$-to-Supremum Comparison** (Zhang–Yuan Bernstein–Markov
regime, requiring only `[Finite ι]` and `HasContinuousPotentials A` without Lipschitz
hypotheses). -/
theorem gaga_l2_to_sup_section_comparison_continuous
    {ι X : Type*} [Finite ι] [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} {d k : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X μ d}
    (hCont : ChartSupAtlas.HasContinuousPotentials A)
    (s : ChartSupAtlas.HolomorphicChartSection A k) :
    0 ≤ Real.sqrt s.sectionSupSq ∧
      Real.sqrt s.sectionSupSq ≤ ChartSupAtlas.atlasSupDistortion A k * Real.sqrt s.sectionL2Sq ∧
      BernsteinMarkov.HasBernsteinMarkovProperty (ChartSupAtlas.atlasSupDistortion A) :=
  ⟨Real.sqrt_nonneg _,
    SubharmonicSupDistortion.sqrt_sectionSupSq_le_atlasSupDistortion hCont s,
    SubharmonicSupDistortion.hasBernsteinMarkovProperty_atlasSupDistortion hCont⟩

/-- **Two-Sided Finite-Measure Chart-Atlas $L^2$-vs-Supremum Sandwich**: combines the finite-measure
lower bound `datum.l2Norm ≤ √(μ univ) * datum.supNorm` with `gaga_l2_to_sup_section_comparison`. -/
theorem gaga_l2_sup_two_sided_sandwich
    {ι X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {d k : ℕ} {A : ChartSupAtlas.HermitianChartAtlas ι X μ d} {L : ℝ}
    (hLip : ChartSupAtlas.HasLipschitzPotentials A L)
    (s : ChartSupAtlas.HolomorphicChartSection A k) :
    let datum := toroidalSectionMetricDatumOfAtlas A L s
    datum.l2Norm ≤ Real.sqrt (μ Set.univ).toReal * datum.supNorm ∧
      datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm := by
  intro datum
  refine ⟨?_, (gaga_l2_to_sup_section_comparison hLip s).2.2.1⟩
  rw [show datum.l2Norm = Real.sqrt s.sectionL2Sq from rfl,
    show datum.supNorm = Real.sqrt s.sectionSupSq from rfl,
    ← Real.sqrt_mul ENNReal.toReal_nonneg]
  exact Real.sqrt_le_sqrt (ChartSupAtlas.two_sided_gromov_sandwich hLip s).1

/-- Truncated punctured-polydisc cusp domain at radius `R / 2` with boundary cutoff
`exp (-1) * (k + 2)⁻¹ ≤ ‖z j‖` so that `-log ‖z j‖ ≤ 1 + log (k + 2)` on every coordinate. -/
@[expose] def truncatedCuspPolydisc (d : ℕ) (R : ℝ) (k : ℕ) : Set (Fin d → ℂ) :=
  {z : Fin d → ℂ | ∀ j : Fin d, Real.exp (-1) * ((k : ℝ) + 2)⁻¹ ≤ ‖z j‖ ∧ ‖z j‖ < R / 2}

/-- Poincaré-weighted $L^2$ energy of `f` on the punctured polydisc `(D^*(R))^d` against the
product Poincaré cusp density `∏ j, PaperLib.Toric.poincareCuspDensity α (w j)`. -/
@[expose] noncomputable def poincareCuspL2Sq (d : ℕ) (R α : ℝ) (f : (Fin d → ℂ) → ℂ) : ℝ :=
  ∫ w in PaperLib.Toric.puncturedPolydisc (fun _ : Fin d ↦ R),
    ‖f w‖ ^ 2 * ∏ j : Fin d, PaperLib.Toric.poincareCuspDensity α (w j)

/-- Data-only `ToroidalSectionMetricDatum` attached to a holomorphic function `f` on a punctured
polydisc cusp chart `(D^*(R))^d` with Poincaré cusp exponent `α` and truncation weight `k`,
recording the genuine truncated supremum norm and derived logarithmic growth exponent `α * d / 2`.
-/
@[expose] noncomputable def toroidalSectionMetricDatumOfCuspChart (d k : ℕ) (R α : ℝ)
    (f : (Fin d → ℂ) → ℂ) : ToroidalSectionMetricDatum where
  dim := d
  weight := k
  l2Norm := Real.sqrt (poincareCuspL2Sq d R α f)
  supNorm := Real.sqrt (sSup ((fun z ↦ ‖f z‖ ^ 2) '' truncatedCuspPolydisc d R k))
  bergmanDistortionConst := (3 * (2 : ℝ) ^ (α / 2) / Real.sqrt Real.pi) ^ d
  logBoundaryGrowth := α * (d : ℝ) / 2

private lemma one_le_poincareCuspBergmanConst {α : ℝ} (hα : 0 ≤ α) (d : ℕ) :
    (1 : ℝ) ≤ (3 * (2 : ℝ) ^ (α / 2) / Real.sqrt Real.pi) ^ d := by
  have hpi_le : Real.sqrt Real.pi ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (α / 2) := Real.one_le_rpow one_le_two (by linarith)
  exact one_le_pow₀ ((one_le_div (Real.sqrt_pos.mpr Real.pi_pos)).mpr (by nlinarith))

private lemma sq_poincareCuspBergmanConst (α : ℝ) (d : ℕ) :
    ((3 * (2 : ℝ) ^ (α / 2) / Real.sqrt Real.pi) ^ d) ^ 2 =
      (9 * (2 : ℝ) ^ α / Real.pi) ^ d := by
  rw [← pow_mul, mul_comm d 2, pow_mul]
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
    ← Real.rpow_natCast ((2 : ℝ) ^ (α / 2)) 2, ← Real.rpow_mul zero_le_two]
  norm_num

private lemma poincareCuspDensity_coord_lower_bound {R α : ℝ} (hR₁ : R < 1) (hα : 0 ≤ α)
    {z₀ w : ℂ} (hz_pos : 0 < ‖z₀‖) (hz_lt : ‖z₀‖ < R / 2) (hdist : ‖w - z₀‖ < ‖z₀‖ / 2) :
    (1 : ℝ) ≤ (9 * (2 : ℝ) ^ α / 4) * ‖z₀‖ ^ 2 * (-Real.log ‖z₀‖) ^ α *
      PaperLib.Toric.poincareCuspDensity α w := by
  have hw_lb : ‖z₀‖ / 2 < ‖w‖ := by
    have htri := norm_sub_norm_le z₀ w; rw [norm_sub_rev] at htri; linarith
  have hw_ub : ‖w‖ < (3 / 2 : ℝ) * ‖z₀‖ := by
    have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
    linarith
  have hw_pos : 0 < ‖w‖ := (half_pos hz_pos).trans hw_lb
  have hlog_z_pos : 0 < -Real.log ‖z₀‖ := neg_pos.mpr (Real.log_neg hz_pos (by linarith))
  have hlog_w_pos : 0 < -Real.log ‖w‖ := neg_pos.mpr (Real.log_neg hw_pos (by linarith))
  have hnorm_inv : (4 / 9 : ℝ) * ‖z₀‖ ^ (-2 : ℝ) ≤ ‖w‖ ^ (-2 : ℝ) := by
    have hrp := Real.rpow_le_rpow_of_nonpos hw_pos hw_ub.le (by norm_num : (-2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num) hz_pos.le] at hrp
    exact (by norm_num : (4 / 9 : ℝ) * ‖z₀‖ ^ (-2 : ℝ) = (3 / 2 : ℝ) ^ (-2 : ℝ) * _).trans_le hrp
  have hlog_w_le : -Real.log ‖w‖ ≤ 2 * (-Real.log ‖z₀‖) := by
    have h1 := Real.log_le_log (half_pos hz_pos) hw_lb.le
    rw [Real.log_div hz_pos.ne' two_ne_zero] at h1
    have h2 := Real.log_lt_log hz_pos (by linarith : ‖z₀‖ < 1 / 2)
    rw [one_div, Real.log_inv] at h2
    linarith
  have hlog_inv : (2 : ℝ) ^ (-α) * (-Real.log ‖z₀‖) ^ (-α) ≤ (-Real.log ‖w‖) ^ (-α) := by
    have hrp := Real.rpow_le_rpow_of_nonpos hlog_w_pos hlog_w_le (neg_nonpos.mpr hα)
    rwa [Real.mul_rpow zero_le_two hlog_z_pos.le] at hrp
  have hpoin_lb : (4 / 9 : ℝ) * ‖z₀‖ ^ (-2 : ℝ) * ((2 : ℝ) ^ (-α) * (-Real.log ‖z₀‖) ^ (-α)) ≤
      PaperLib.Toric.poincareCuspDensity α w := by
    rw [PaperLib.Toric.poincareCuspDensity_apply]
    exact mul_le_mul hnorm_inv hlog_inv (by positivity) (Real.rpow_nonneg hw_pos.le _)
  have hcancel : (9 * (2 : ℝ) ^ α / 4) * ‖z₀‖ ^ 2 * (-Real.log ‖z₀‖) ^ α *
      ((4 / 9 : ℝ) * ‖z₀‖ ^ (-2 : ℝ) * ((2 : ℝ) ^ (-α) * (-Real.log ‖z₀‖) ^ (-α))) = 1 := by
    have hz_inv : ‖z₀‖ ^ 2 * ‖z₀‖ ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast ‖z₀‖ 2, ← Real.rpow_add hz_pos]; norm_num
    have h2_inv : (2 : ℝ) ^ α * (2 : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero]
    have hl_inv : (-Real.log ‖z₀‖) ^ α * (-Real.log ‖z₀‖) ^ (-α) = 1 := by
      rw [← Real.rpow_add hlog_z_pos, add_neg_cancel, Real.rpow_zero]
    calc _ = ((9 / 4 : ℝ) * (4 / 9 : ℝ)) * ((2 : ℝ) ^ α * (2 : ℝ) ^ (-α)) *
              (‖z₀‖ ^ 2 * ‖z₀‖ ^ (-2 : ℝ)) * ((-Real.log ‖z₀‖) ^ α * (-Real.log ‖z₀‖) ^ (-α)) := by
            ring
      _ = 1 := by rw [h2_inv, hz_inv, hl_inv]; norm_num
  have hpre_nn : 0 ≤ (9 * (2 : ℝ) ^ α / 4) * ‖z₀‖ ^ 2 * (-Real.log ‖z₀‖) ^ α :=
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (Real.rpow_nonneg hlog_z_pos.le _)
  exact hcancel.symm.trans_le (mul_le_mul_of_nonneg_left hpoin_lb hpre_nn)

/-- **First-Principles Poincaré Logarithmic Cusp Pointwise-to-$L^2$ Bound**: on `(D^*(R))^d`
(`0 < R < 1`, `0 ≤ α`), every holomorphic function `f` that is $L^2$-integrable against the
Poincaré cusp weight `∏ j, poincareCuspDensity α (w j)` satisfies
`‖f z₀‖² ≤ (9 * 2^α / π)^d * (∏ j, (-log ‖z₀ j‖)^α) * poincareCuspL2Sq d R α f` at every point
`z₀` with `0 < ‖z₀ j‖ < R / 2`. The radial factors `‖z₀ j‖²` and `‖w j‖⁻²` cancel exactly via the
polydisc Bergman–Cauchy inequality on `openPolydisc z₀ (fun j ↦ ‖z₀ j‖ / 2)`. -/
theorem poincareCusp_pointwise_norm_sq_le_l2 {d : ℕ} {R α : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1)
    (hα : 0 ≤ α) {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (PaperLib.Toric.puncturedPolydisc (fun _ : Fin d ↦ R)))
    (hint : IntegrableOn
      (fun w ↦ ‖f w‖ ^ 2 * ∏ j : Fin d, PaperLib.Toric.poincareCuspDensity α (w j))
      (PaperLib.Toric.puncturedPolydisc (fun _ : Fin d ↦ R)) volume)
    {z₀ : Fin d → ℂ} (hz₀ : ∀ j : Fin d, 0 < ‖z₀ j‖ ∧ ‖z₀ j‖ < R / 2) :
    ‖f z₀‖ ^ 2 ≤
      (9 * (2 : ℝ) ^ α / Real.pi) ^ d * (∏ j : Fin d, (-Real.log ‖z₀ j‖) ^ α) *
        poincareCuspL2Sq d R α f := by
  let r : Fin d → ℝ := fun j ↦ ‖z₀ j‖ / 2
  have hr_pos : ∀ j : Fin d, 0 < r j := fun j ↦ half_pos (hz₀ j).1
  let P := PolydiscCauchy.openPolydisc z₀ r
  have hsub : P ⊆ PaperLib.Toric.puncturedPolydisc (fun _ : Fin d ↦ R) := by
    intro w hw
    rw [PaperLib.Toric.mem_puncturedPolydisc_iff]
    intro j
    have hdist : ‖w j - z₀ j‖ < ‖z₀ j‖ / 2 := by simpa [P, r, dist_eq_norm] using hw j
    have hlb : ‖z₀ j‖ / 2 < ‖w j‖ := by
      have htri := norm_sub_norm_le (z₀ j) (w j); rw [norm_sub_rev] at htri; linarith
    have hub : ‖w j‖ < R := by
      have htri : ‖w j‖ ≤ ‖w j - z₀ j‖ + ‖z₀ j‖ := by simpa using norm_add_le (w j - z₀ j) (z₀ j)
      linarith [(hz₀ j).2]
    exact PaperLib.Toric.mem_puncturedDisc_iff.mpr ⟨hub, norm_pos_iff.mp ((hr_pos j).trans hlb)⟩
  let Cfac : ℝ := ∏ j : Fin d, (9 * (2 : ℝ) ^ α / 4) * ‖z₀ j‖ ^ 2 * (-Real.log ‖z₀ j‖) ^ α
  have hlog_pos : ∀ j : Fin d, 0 < -Real.log ‖z₀ j‖ := fun j ↦
    neg_pos.mpr (Real.log_neg (hz₀ j).1 (by linarith [(hz₀ j).2]))
  have hCfac_nn : 0 ≤ Cfac := Finset.prod_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (Real.rpow_nonneg (hlog_pos j).le _)
  have hpt : ∀ w ∈ P,
      ‖f w‖ ^ 2 ≤ Cfac * (‖f w‖ ^ 2 * ∏ j : Fin d, PaperLib.Toric.poincareCuspDensity α (w j)) := by
    intro w hw
    have hprod_ge : 1 ≤ Cfac * ∏ j : Fin d, PaperLib.Toric.poincareCuspDensity α (w j) := by
      rw [show Cfac * ∏ j : Fin d, PaperLib.Toric.poincareCuspDensity α (w j) =
          ∏ j : Fin d, ((9 * (2 : ℝ) ^ α / 4) * ‖z₀ j‖ ^ 2 * (-Real.log ‖z₀ j‖) ^ α *
            PaperLib.Toric.poincareCuspDensity α (w j)) by rw [← Finset.prod_mul_distrib],
        show (1 : ℝ) = ∏ _j : Fin d, (1 : ℝ) by simp]
      gcongr with j _
      exact poincareCuspDensity_coord_lower_bound hR₁ hα (hz₀ j).1 (hz₀ j).2
        (by simpa [P, r, dist_eq_norm] using hw j)
    calc ‖f w‖ ^ 2 = ‖f w‖ ^ 2 * 1 := (mul_one _).symm
      _ ≤ ‖f w‖ ^ 2 * (Cfac * ∏ j, PaperLib.Toric.poincareCuspDensity α (w j)) :=
          mul_le_mul_of_nonneg_left hprod_ge (sq_nonneg _)
      _ = Cfac * (‖f w‖ ^ 2 * ∏ j, PaperLib.Toric.poincareCuspDensity α (w j)) := by ring
  have hP_open : IsOpen P := PolydiscCauchy.isOpen_openPolydisc z₀ r
  have hdom : IntegrableOn
      (fun w ↦ Cfac * (‖f w‖ ^ 2 * ∏ j : Fin d, PaperLib.Toric.poincareCuspDensity α (w j)))
      P volume := (hint.mono_set hsub).const_mul Cfac
  have hint_P : IntegrableOn (fun w ↦ ‖f w‖ ^ 2) P volume :=
    hdom.mono'
      (((hf.mono hsub).continuousOn.norm.pow 2).aestronglyMeasurable hP_open.measurableSet) <|
      (ae_restrict_iff' hP_open.measurableSet).2 <| Eventually.of_forall fun w hw ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt w hw
  have hint_mono : ∫ w in P, ‖f w‖ ^ 2 ≤ Cfac * poincareCuspL2Sq d R α f := by
    have h1 := setIntegral_mono_on hint_P hdom hP_open.measurableSet hpt
    rw [integral_const_mul] at h1
    have h2 : ∫ w in P, ‖f w‖ ^ 2 * ∏ j, PaperLib.Toric.poincareCuspDensity α (w j) ≤
        poincareCuspL2Sq d R α f :=
      setIntegral_mono_set hint
        (ae_restrict_of_forall_mem (PaperLib.Toric.measurableSet_puncturedPolydisc _) fun w hw ↦
          mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦
            PaperLib.Toric.poincareCuspDensity_nonneg hR₁.le
              (PaperLib.Toric.mem_puncturedPolydisc_iff.mp hw j)))
        (Eventually.of_forall hsub)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hCfac_nn)
  have halg : (Real.pi ^ d * ∏ j : Fin d, (r j) ^ 2)⁻¹ * Cfac =
      (9 * (2 : ℝ) ^ α / Real.pi) ^ d * ∏ j : Fin d, (-Real.log ‖z₀ j‖) ^ α := by
    have hlhs : (Real.pi ^ d * ∏ j : Fin d, (r j) ^ 2)⁻¹ * Cfac =
        ∏ j : Fin d, (Real.pi⁻¹ * ((r j) ^ 2)⁻¹ *
          ((9 * (2 : ℝ) ^ α / 4) * ‖z₀ j‖ ^ 2 * (-Real.log ‖z₀ j‖) ^ α)) := by
      rw [mul_inv, ← inv_pow, ← Finset.prod_inv_distrib, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hrhs : (9 * (2 : ℝ) ^ α / Real.pi) ^ d * ∏ j : Fin d, (-Real.log ‖z₀ j‖) ^ α =
        ∏ j : Fin d, ((9 * (2 : ℝ) ^ α / Real.pi) * (-Real.log ‖z₀ j‖) ^ α) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hlhs, hrhs]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [r]; field_simp [Real.pi_pos.ne', (hz₀ j).1.ne']; ring
  calc ‖f z₀‖ ^ 2
      ≤ (Real.pi ^ d * ∏ j : Fin d, (r j) ^ 2)⁻¹ * ∫ w in P, ‖f w‖ ^ 2 :=
        PolydiscCauchy.norm_sq_le_polydisc_average_of_differentiableOn hr_pos (hf.mono hsub) hint_P
    _ ≤ (Real.pi ^ d * ∏ j : Fin d, (r j) ^ 2)⁻¹ * (Cfac * poincareCuspL2Sq d R α f) :=
        mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ = ((Real.pi ^ d * ∏ j : Fin d, (r j) ^ 2)⁻¹ * Cfac) * poincareCuspL2Sq d R α f := by ring
    _ = (9 * (2 : ℝ) ^ α / Real.pi) ^ d * (∏ j : Fin d, (-Real.log ‖z₀ j‖) ^ α) *
          poincareCuspL2Sq d R α f := by rw [halg]

/-- **Derived Toroidal Cusp Logarithmic $L^2$-to-Supremum Comparison**: on the truncated cusp
domain `truncatedCuspPolydisc d R k` (`0 < R < 1`, `0 ≤ α`), the attached
`ToroidalSectionMetricDatum` derives the logarithmic boundary factor
`(1 + Real.log (k + 2)) ^ (α * d / 2)` directly from `poincareCusp_pointwise_norm_sq_le_l2`,
satisfying `0 ≤ datum.supNorm`, `0 ≤ datum.l2Norm`,
`datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm`, and `HasBernsteinMarkovProperty`. -/
theorem toroidalCusp_truncatedSup_l2_comparison {d k : ℕ} {R α : ℝ} (hR₀ : 0 < R) (hR₁ : R < 1)
    (hα : 0 ≤ α) {f : (Fin d → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (PaperLib.Toric.puncturedPolydisc (fun _ : Fin d ↦ R)))
    (hint : IntegrableOn
      (fun w ↦ ‖f w‖ ^ 2 * ∏ j : Fin d, PaperLib.Toric.poincareCuspDensity α (w j))
      (PaperLib.Toric.puncturedPolydisc (fun _ : Fin d ↦ R)) volume) :
    let datum := toroidalSectionMetricDatumOfCuspChart d k R α f
    0 ≤ datum.supNorm ∧
      0 ≤ datum.l2Norm ∧
      datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm ∧
      BernsteinMarkov.HasBernsteinMarkovProperty
        (fun m : ℕ ↦ toroidalSupComparisonConst datum.bergmanDistortionConst
          datum.logBoundaryGrowth m datum.dim) := by
  intro datum
  have hB_ge : (1 : ℝ) ≤ datum.bergmanDistortionConst := one_le_poincareCuspBergmanConst hα d
  have hβ_nn : (0 : ℝ) ≤ datum.logBoundaryGrowth := by
    dsimp only [datum, toroidalSectionMetricDatumOfCuspChart]; positivity
  have hlog_nn : 0 ≤ 1 + Real.log ((k : ℝ) + 2) :=
    zero_le_one.trans (one_lt_one_add_log_add_two k).le
  have hE_nn : 0 ≤ poincareCuspL2Sq d R α f :=
    setIntegral_nonneg (PaperLib.Toric.measurableSet_puncturedPolydisc _) fun w hw ↦
      mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦
        PaperLib.Toric.poincareCuspDensity_nonneg hR₁.le
          (PaperLib.Toric.mem_puncturedPolydisc_iff.mp hw j))
  have hsup_sq :
      sSup ((fun z ↦ ‖f z‖ ^ 2) '' truncatedCuspPolydisc d R k) ≤
        (9 * (2 : ℝ) ^ α / Real.pi) ^ d * (1 + Real.log ((k : ℝ) + 2)) ^ (α * (d : ℝ)) *
          poincareCuspL2Sq d R α f := by
    by_cases hne : ((fun z ↦ ‖f z‖ ^ 2) '' truncatedCuspPolydisc d R k).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨z₀, hz₀, rfl⟩
      have hz₀_b : ∀ j : Fin d, 0 < ‖z₀ j‖ ∧ ‖z₀ j‖ < R / 2 := fun j ↦
        ⟨lt_of_lt_of_le (by positivity) (hz₀ j).1, (hz₀ j).2⟩
      have hprod_le : ∏ j : Fin d, (-Real.log ‖z₀ j‖) ^ α ≤
          (1 + Real.log ((k : ℝ) + 2)) ^ (α * (d : ℝ)) := by
        calc ∏ j : Fin d, (-Real.log ‖z₀ j‖) ^ α
            ≤ ∏ _j : Fin d, (1 + Real.log ((k : ℝ) + 2)) ^ α := by
              gcongr with j _
              · exact fun j _ ↦ Real.rpow_nonneg
                  (neg_pos.mpr (Real.log_neg (hz₀_b j).1 (by linarith [(hz₀_b j).2]))).le α
              · exact (neg_pos.mpr (Real.log_neg (hz₀_b j).1 (by linarith [(hz₀_b j).2]))).le
              · have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
                have h1 := Real.log_le_log (by positivity) (hz₀ j).1
                rw [Real.log_mul (Real.exp_pos _).ne' (inv_pos.mpr hk_pos).ne', Real.log_exp,
                  Real.log_inv] at h1
                linarith
          _ = ((1 + Real.log ((k : ℝ) + 2)) ^ α) ^ d := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = (1 + Real.log ((k : ℝ) + 2)) ^ (α * (d : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_nn]
      exact (poincareCusp_pointwise_norm_sq_le_l2 hR₀ hR₁ hα hf hint hz₀_b).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by positivity)) hE_nn)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hlog_nn _)) hE_nn
  have hsq_eq : (9 * (2 : ℝ) ^ α / Real.pi) ^ d * (1 + Real.log ((k : ℝ) + 2)) ^ (α * (d : ℝ)) =
      (datum.bergmanDistortionConst *
        (1 + Real.log ((k : ℝ) + 2)) ^ datum.logBoundaryGrowth) ^ 2 := by
    dsimp only [datum, toroidalSectionMetricDatumOfCuspChart]
    rw [mul_pow, sq_poincareCuspBergmanConst α d,
      ← Real.rpow_natCast ((1 + Real.log ((k : ℝ) + 2)) ^ (α * (d : ℝ) / 2)) 2,
      ← Real.rpow_mul hlog_nn]
    congr 2; ring
  have hbase_nn : 0 ≤ datum.bergmanDistortionConst *
      (1 + Real.log ((k : ℝ) + 2)) ^ datum.logBoundaryGrowth :=
    mul_nonneg (zero_le_one.trans hB_ge) (zero_le_one.trans (one_le_logBoundaryFactor hβ_nn k))
  have hsqrt_le : datum.supNorm ≤
      datum.bergmanDistortionConst * (1 + Real.log ((k : ℝ) + 2)) ^ datum.logBoundaryGrowth *
        datum.l2Norm := by
    rw [hsq_eq] at hsup_sq
    exact (Real.sqrt_le_sqrt hsup_sq).trans_eq <| by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hbase_nn]; rfl
  have hk_pow : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ d :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_,
    hasBernsteinMarkovProperty_toroidalSupComparisonConst hB_ge hβ_nn d⟩
  refine hsqrt_le.trans ?_
  calc datum.bergmanDistortionConst * (1 + Real.log ((k : ℝ) + 2)) ^ datum.logBoundaryGrowth *
          datum.l2Norm
      = datum.bergmanDistortionConst * 1 *
          (1 + Real.log ((k : ℝ) + 2)) ^ datum.logBoundaryGrowth * datum.l2Norm := by ring
    _ ≤ datum.supComparisonConst * datum.l2Norm :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_pow (zero_le_one.trans hB_ge))
            (zero_le_one.trans (one_le_logBoundaryFactor hβ_nn k)))
          (Real.sqrt_nonneg _)

/-- **Ohsawa–Takegoshi $L^2$-Extension with Shrunk-Polydisc Supremum Control**: couples
`PaperLib.SeveralComplexVariables.exists_l2_extension_fin_unit` (`SharpExtension` /
`SubdomainExtension`) directly with `SubharmonicSupDistortion.shrunkPolydisc_holomorphic_sup_le`
to produce a holomorphic extension `F` on `U ⊆ Fin (d + 1) → ℂ` with explicit `L²` energy and
explicit shrunk-polydisc supremum bound `(exp M / (π ^ d * δ ^ (2 * (d + 1)))) * E_slice`. -/
theorem ohsawa_takegoshi_extension_shrunkPolydisc_sup_le {d : ℕ}
    {U : Set (Fin (d + 1) → ℂ)} (hU : Complex.IsPseudoconvex U)
    (hU_slice : ∀ z ∈ U, ‖z 0‖ < 1)
    {φ : (Fin (d + 1) → ℂ) → ℝ} (hφ_cont : ContinuousOn φ U)
    (hφ_psh : Complex.IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) U)
    {r₀ δ M : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r₀)
    (hpoly_sub : PolydiscCauchy.uniformPolydisc (0 : Fin (d + 1) → ℂ) r₀ ⊆ U)
    (hφ_le : ∀ z ∈ PolydiscCauchy.uniformPolydisc (0 : Fin (d + 1) → ℂ) r₀, φ z ≤ M)
    {f : (Fin d → ℂ) → ℂ}
    (hf_holo : DifferentiableOn ℂ f {z' : Fin d → ℂ | Fin.cons (0 : ℂ) z' ∈ U})
    (hf_int : IntegrableOn (fun z' ↦ ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')))
      {z' : Fin d → ℂ | Fin.cons (0 : ℂ) z' ∈ U} volume) :
    ∃ F : (Fin (d + 1) → ℂ) → ℂ,
      DifferentiableOn ℂ F U ∧
      (∀ z' : Fin d → ℂ, Fin.cons (0 : ℂ) z' ∈ U → F (Fin.cons 0 z') = f z') ∧
      IntegrableOn (fun z ↦ ‖F z‖ ^ 2 * Real.exp (-φ z)) U volume ∧
      (∫ z in U, ‖F z‖ ^ 2 * Real.exp (-φ z) ∂volume ≤
        Real.pi * ∫ z' in {z' : Fin d → ℂ | Fin.cons (0 : ℂ) z' ∈ U},
          ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')) ∂volume) ∧
      sSup ((fun z ↦ ‖F z‖ ^ 2) ''
          PolydiscCauchy.closedPolydisc (0 : Fin (d + 1) → ℂ) (fun _ ↦ r₀ - δ)) ≤
        Real.exp M / (Real.pi ^ d * δ ^ (2 * (d + 1))) *
          ∫ z' in {z' : Fin d → ℂ | Fin.cons (0 : ℂ) z' ∈ U},
            ‖f z'‖ ^ 2 * Real.exp (-φ (Fin.cons 0 z')) ∂volume := by
  obtain ⟨F, hF_holo, hF_ext, hF_int, hF_l2⟩ :=
    PaperLib.SeveralComplexVariables.exists_l2_extension_fin_unit
      hU hU_slice hφ_cont hφ_psh hf_holo hf_int
  let Δ := PolydiscCauchy.uniformPolydisc (0 : Fin (d + 1) → ℂ) r₀
  have hΔ_open : IsOpen Δ := PolydiscCauchy.isOpen_uniformPolydisc 0 r₀
  have hdom : IntegrableOn (fun w ↦ Real.exp M * (‖F w‖ ^ 2 * Real.exp (-φ w))) Δ volume :=
    (hF_int.mono_set hpoly_sub).const_mul (Real.exp M)
  have hpt : ∀ w ∈ Δ, ‖F w‖ ^ 2 ≤ Real.exp M * (‖F w‖ ^ 2 * Real.exp (-φ w)) := fun w hw ↦ by
    have hexp : 1 ≤ Real.exp M * Real.exp (-φ w) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [hφ_le w hw])
    nlinarith [mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖F w‖)]
  have hF_sq_int : IntegrableOn (fun w ↦ ‖F w‖ ^ 2) Δ volume :=
    hdom.mono' (((hF_holo.mono hpoly_sub).continuousOn.norm.pow 2).aestronglyMeasurable
      hΔ_open.measurableSet) <| (ae_restrict_iff' hΔ_open.measurableSet).2 <|
      Eventually.of_forall fun w hw ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt w hw
  have hint_Δ_le : ∫ w in Δ, ‖F w‖ ^ 2 ∂volume ≤
      Real.exp M * ∫ w in U, ‖F w‖ ^ 2 * Real.exp (-φ w) ∂volume := by
    have h1 := setIntegral_mono_on hF_sq_int hdom hΔ_open.measurableSet hpt
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hF_int
      (Eventually.of_forall fun w ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (Eventually.of_forall fun _ hz ↦ hpoly_sub hz)) (Real.exp_pos _).le)
  refine ⟨F, hF_holo, hF_ext, hF_int, hF_l2, ?_⟩
  have hsup := SubharmonicSupDistortion.shrunkPolydisc_holomorphic_sup_le hδ hδr
    (hF_holo.mono hpoly_sub) hF_sq_int
  calc sSup ((fun z ↦ ‖F z‖ ^ 2) ''
          PolydiscCauchy.closedPolydisc (0 : Fin (d + 1) → ℂ) (fun _ ↦ r₀ - δ))
      ≤ (Real.pi ^ (d + 1) * δ ^ (2 * (d + 1)))⁻¹ * ∫ w in Δ, ‖F w‖ ^ 2 ∂volume := hsup
    _ ≤ (Real.pi ^ (d + 1) * δ ^ (2 * (d + 1)))⁻¹ * (Real.exp M * (Real.pi * _)) :=
        mul_le_mul_of_nonneg_left
          (hint_Δ_le.trans (mul_le_mul_of_nonneg_left hF_l2 (Real.exp_pos _).le)) (by positivity)
    _ = _ := by rw [pow_succ]; field_simp [Real.pi_pos.ne', hδ.ne']

end ToroidalMetricAndComparisons

/-! ## Section 3: Minimal-$L^2$-Norm Nonvanishing Lifts and Graded Section Rings -/

section NonvanishingToroidalSections

private lemma sectionSupSq_pos_of_sectionL2Sq_pos
    {ι X_an : Type*} [TopologicalSpace X_an] [MeasurableSpace X_an] {μ : Measure X_an} {d k : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X_an μ d} {L : ℝ}
    (hLip : ChartSupAtlas.HasLipschitzPotentials A L)
    {s : ChartSupAtlas.HolomorphicChartSection A k} (hl2 : 0 < s.sectionL2Sq) :
    0 < s.sectionSupSq := by
  by_contra hle
  push Not at hle
  have hbdd := ChartSupAtlas.bddAbove_range_normSq_of_lipschitz hLip s
  have hzero : ∀ x : X_an, s.normSq x = 0 := fun x ↦
    le_antisymm ((le_csSup hbdd (Set.mem_range_self x)).trans hle) (s.normSq_nonneg x)
  have hint0 : s.sectionL2Sq = 0 := by
    rw [ChartSupAtlas.HolomorphicChartSection.sectionL2Sq_apply]; simp [hzero]
  linarith

private lemma sqrt_sectionSupSq_smul_eq
    {ι X_an : Type*} [TopologicalSpace X_an] [MeasurableSpace X_an] {μ : Measure X_an} {d k : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X_an μ d}
    {H0 : Type*} [SMul ℂ H0] (gaga : H0 → ChartSupAtlas.HolomorphicChartSection A k)
    (hgaga_smul : ∀ (c : ℂ) (s : H0) (i : ι) (z : Fin d → ℂ),
      (gaga (c • s)).triv i z = c * (gaga s).triv i z)
    (c : ℂ) (s : H0) :
    Real.sqrt (gaga (c • s)).sectionSupSq = ‖c‖ * Real.sqrt (gaga s).sectionSupSq := by
  have hpt : ∀ x : X_an, (gaga (c • s)).normSq x = ‖c‖ ^ 2 * (gaga s).normSq x := fun x ↦ by
    obtain ⟨i, z₀, hz₀, hchart⟩ := A.cover_half x
    have hz_op : z₀ ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀ :=
      fun j ↦ (hz₀ j).trans_lt (half_lt_self A.hr₀)
    rw [← hchart, (gaga (c • s)).normSq_chart_eq i z₀ hz_op, (gaga s).normSq_chart_eq i z₀ hz_op,
      hgaga_smul c s i z₀, norm_mul, mul_pow]; ring
  have hset : Set.range (gaga (c • s)).normSq = ‖c‖ ^ 2 • Set.range (gaga s).normSq := by
    ext r; simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨x, rfl⟩, hx ▸ (hpt x).symm⟩,
      fun ⟨_, ⟨x, rfl⟩, hr⟩ ↦ ⟨x, hr ▸ hpt x⟩⟩
  rw [ChartSupAtlas.HolomorphicChartSection.sectionSupSq_apply,
    ChartSupAtlas.HolomorphicChartSection.sectionSupSq_apply, hset,
    Real.sSup_smul_of_nonneg (sq_nonneg ‖c‖), smul_eq_mul, Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c)]

private lemma sqrt_sectionSupSq_add_le
    {ι X_an : Type*} [TopologicalSpace X_an] [MeasurableSpace X_an] {μ : Measure X_an} {d k : ℕ}
    {A : ChartSupAtlas.HermitianChartAtlas ι X_an μ d} {L : ℝ}
    (hLip : ChartSupAtlas.HasLipschitzPotentials A L)
    {H0 : Type*} [Add H0] (gaga : H0 → ChartSupAtlas.HolomorphicChartSection A k)
    (hgaga_add : ∀ (s₁ s₂ : H0) (i : ι) (z : Fin d → ℂ),
      (gaga (s₁ + s₂)).triv i z = (gaga s₁).triv i z + (gaga s₂).triv i z)
    (s₁ s₂ : H0) :
    Real.sqrt (gaga (s₁ + s₂)).sectionSupSq ≤
      Real.sqrt (gaga s₁).sectionSupSq + Real.sqrt (gaga s₂).sectionSupSq := by
  have hbdd₁ := ChartSupAtlas.bddAbove_range_normSq_of_lipschitz hLip (gaga s₁)
  have hbdd₂ := ChartSupAtlas.bddAbove_range_normSq_of_lipschitz hLip (gaga s₂)
  have hrhs_nn : 0 ≤ Real.sqrt (gaga s₁).sectionSupSq + Real.sqrt (gaga s₂).sectionSupSq :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (gaga (s₁ + s₂)).sectionSupSq ≤
      (Real.sqrt (gaga s₁).sectionSupSq + Real.sqrt (gaga s₂).sectionSupSq) ^ 2 := by
    rw [ChartSupAtlas.HolomorphicChartSection.sectionSupSq_apply]
    by_cases hne : (Set.range (gaga (s₁ + s₂)).normSq).Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨i, z₀, hz₀, hchart⟩ := A.cover_half x
      have hz_op : z₀ ∈ PolydiscCauchy.uniformPolydisc 0 A.r₀ :=
        fun j ↦ (hz₀ j).trans_lt (half_lt_self A.hr₀)
      have hroot : Real.sqrt ((gaga (s₁ + s₂)).normSq x) ≤
          Real.sqrt ((gaga s₁).normSq x) + Real.sqrt ((gaga s₂).normSq x) := by
        rw [← hchart, (gaga (s₁ + s₂)).normSq_chart_eq i z₀ hz_op,
          (gaga s₁).normSq_chart_eq i z₀ hz_op, (gaga s₂).normSq_chart_eq i z₀ hz_op,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
          ← add_mul, hgaga_add s₁ s₂ i z₀]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)
      have hsum : Real.sqrt ((gaga (s₁ + s₂)).normSq x) ≤
          Real.sqrt (gaga s₁).sectionSupSq + Real.sqrt (gaga s₂).sectionSupSq :=
        hroot.trans (add_le_add (Real.sqrt_le_sqrt (le_csSup hbdd₁ (Set.mem_range_self x)))
          (Real.sqrt_le_sqrt (le_csSup hbdd₂ (Set.mem_range_self x))))
      simpa [Real.sq_sqrt ((gaga (s₁ + s₂)).normSq_nonneg x)] using
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hsum 2
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact sq_nonneg _
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hrhs_nn)

/-- **Minimal-$L^2$-Norm Nonvanishing Section Lifting Under Cokernel Vanishing**:
given a finite-dimensional complex Hilbert space `H0`, a linear restriction map `ev : H0 →ₗ[ℂ] Q`
whose cokernel `Q ⧸ LinearMap.range ev` vanishes (`Subsingleton`), a nonzero target `q₀ ≠ 0`, and
a local-trivialization-linear $L^2$-isometric chart embedding `gaga` into a Lipschitz
`HermitianChartAtlas A`, there exists a unique orthogonal minimal-$L^2$-norm nonvanishing lift
`s : H0` of `q₀`. Its canonical `ToroidalSectionMetricDatum` (using the actual analytic supremum
norm `√(sectionSupSq)`) satisfies strict positivity `0 < datum.supNorm`, strict minimality against
every competing lift `t ≠ s`, unit-$L^2$ normalized supremum control, and affine-fiber supremum
stability. -/
theorem toroidal_nonvanishing_smallSection_exists_of_vanishing
    {H0 : Type*} [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [FiniteDimensional ℂ H0]
    {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    (ev : H0 →ₗ[ℂ] Q) {q₀ : Q} (hq₀ : q₀ ≠ 0)
    (hvanish : Subsingleton (Q ⧸ LinearMap.range ev))
    {ι X_an : Type*} [TopologicalSpace X_an] [MeasurableSpace X_an] {μ : Measure X_an} {d k : ℕ}
    (A : ChartSupAtlas.HermitianChartAtlas ι X_an μ d) {L : ℝ}
    (hLip : ChartSupAtlas.HasLipschitzPotentials A L)
    (gaga : H0 → ChartSupAtlas.HolomorphicChartSection A k)
    (hgaga_add : ∀ (s₁ s₂ : H0) (i : ι) (z : Fin d → ℂ),
      (gaga (s₁ + s₂)).triv i z = (gaga s₁).triv i z + (gaga s₂).triv i z)
    (hgaga_smul : ∀ (c : ℂ) (s : H0) (i : ι) (z : Fin d → ℂ),
      (gaga (c • s)).triv i z = c * (gaga s).triv i z)
    (hgaga_l2 : ∀ s : H0, Real.sqrt (gaga s).sectionL2Sq = ‖s‖) :
    ∃ s : H0,
      ev s = q₀ ∧
      s ≠ 0 ∧
      s ∈ (LinearMap.ker ev)ᗮ ∧
      (∀ s' : H0, ev s' = q₀ → s' ∈ (LinearMap.ker ev)ᗮ → s' = s) ∧
      (∀ t : H0, ev t = q₀ → ‖s‖ ≤ ‖t‖) ∧
      (∀ t : H0, ev t = q₀ → t ≠ s → ‖s‖ < ‖t‖) ∧
      let datum := toroidalSectionMetricDatumOfAtlas A L (gaga s)
      datum.l2Norm = ‖s‖ ∧
        0 < datum.l2Norm ∧
        0 < datum.supNorm ∧
        datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm ∧
        (∀ t : H0, ev t = q₀ → datum.supNorm ≤ datum.supComparisonConst * ‖t‖) ∧
        Real.sqrt (gaga (((‖s‖ : ℂ)⁻¹) • s)).sectionSupSq ≤ datum.supComparisonConst ∧
        ∀ t : H0, ev t = q₀ →
          Real.sqrt (gaga t).sectionSupSq ≤
            datum.supNorm + datum.supComparisonConst * ‖t - s‖ := by
  have hmem_range : q₀ ∈ LinearMap.range ev := by
    rw [← Submodule.Quotient.mk_eq_zero]; exact Subsingleton.elim _ _
  obtain ⟨s₀, hs₀⟩ := hmem_range
  let K : Submodule ℂ H0 := LinearMap.ker ev
  let s : H0 := s₀ - K.starProjection s₀
  have hev_s : ev s = q₀ := by
    have hker : ev (s₀ - s) = 0 := by
      have : s₀ - s = K.starProjection s₀ := by simp [s]
      rw [this]; exact Submodule.starProjection_apply_mem K s₀
    rw [map_sub, sub_eq_zero] at hker; exact hker.symm.trans hs₀
  have hs_ne : s ≠ 0 := fun hs0 ↦ hq₀ (by rw [← hev_s, hs0, map_zero])
  have hs_orth : s ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal s₀
  have hs_uniq : ∀ s' : H0, ev s' = q₀ → s' ∈ Kᗮ → s' = s := fun s' hs'_ev hs'_orth ↦ by
    have hdiff_ker : s' - s ∈ K := by change ev (s' - s) = 0; rw [map_sub, hs'_ev, hev_s, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal K (s' - s)).mp (Kᗮ.sub_mem hs'_orth hs_orth) (s' - s) hdiff_ker))
  have hpyth_lift : ∀ t : H0, ev t = q₀ → ‖t‖ * ‖t‖ = ‖t - s‖ * ‖t - s‖ + ‖s‖ * ‖s‖ :=
    fun t ht ↦ by
      have hker : t - s ∈ K := by change ev (t - s) = 0; rw [map_sub, ht, hev_s, sub_self]
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (t - s) s
        ((Submodule.mem_orthogonal K s).mp hs_orth (t - s) hker)
      rwa [sub_add_cancel] at h
  have hs_min : ∀ t : H0, ev t = q₀ → ‖s‖ ≤ ‖t‖ := fun t ht ↦ by
    nlinarith [hpyth_lift t ht, mul_self_nonneg ‖t - s‖, norm_nonneg s, norm_nonneg t]
  have hs_strict : ∀ t : H0, ev t = q₀ → t ≠ s → ‖s‖ < ‖t‖ := fun t ht hne ↦ by
    have hpos : 0 < ‖t - s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith [hpyth_lift t ht, mul_pos hpos hpos, norm_nonneg s, norm_nonneg t]
  have hgaga := (gaga_l2_to_sup_section_comparison hLip (gaga s)).2.2.1
  have hl2_eq : (toroidalSectionMetricDatumOfAtlas A L (gaga s)).l2Norm = ‖s‖ := hgaga_l2 s
  have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  have hl2Sq_pos : 0 < (gaga s).sectionL2Sq := by
    by_contra hle; push Not at hle
    linarith [Real.sqrt_eq_zero_of_nonpos hle, hgaga_l2 s]
  have hconst_nn :
      0 ≤ (toroidalSectionMetricDatumOfAtlas A L (gaga s)).supComparisonConst :=
    zero_le_one.trans ((hasPolySupDistortion_toroidalSupComparisonConst
      (ChartSupAtlas.one_le_gromovAtlasConst A L) le_rfl d).one_le k)
  have hunit_sup :
      Real.sqrt (gaga (((‖s‖ : ℂ)⁻¹) • s)).sectionSupSq ≤
        (toroidalSectionMetricDatumOfAtlas A L (gaga s)).supComparisonConst := by
    rw [sqrt_sectionSupSq_smul_eq gaga hgaga_smul ((‖s‖ : ℂ)⁻¹) s,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg s)]
    calc ‖s‖⁻¹ * (toroidalSectionMetricDatumOfAtlas A L (gaga s)).supNorm
        ≤ ‖s‖⁻¹ * ((toroidalSectionMetricDatumOfAtlas A L (gaga s)).supComparisonConst * ‖s‖) :=
          mul_le_mul_of_nonneg_left (by rwa [hl2_eq] at hgaga) (inv_nonneg.mpr (norm_nonneg s))
      _ = _ := by field_simp [hnorm_pos.ne']
  have hfiber : ∀ t : H0, ev t = q₀ →
      Real.sqrt (gaga t).sectionSupSq ≤
        (toroidalSectionMetricDatumOfAtlas A L (gaga s)).supNorm +
          (toroidalSectionMetricDatumOfAtlas A L (gaga s)).supComparisonConst * ‖t - s‖ :=
    fun t _ ↦ by
      have htri : Real.sqrt (gaga t).sectionSupSq ≤
          Real.sqrt (gaga s).sectionSupSq + Real.sqrt (gaga (t - s)).sectionSupSq := by
        conv_lhs => rw [← add_sub_cancel s t]
        exact sqrt_sectionSupSq_add_le hLip gaga hgaga_add s (t - s)
      have hdiff_sup : Real.sqrt (gaga (t - s)).sectionSupSq ≤
          (toroidalSectionMetricDatumOfAtlas A L (gaga s)).supComparisonConst * ‖t - s‖ := by
        have hcomp := (gaga_l2_to_sup_section_comparison hLip (gaga (t - s))).2.2.1
        change Real.sqrt (gaga (t - s)).sectionSupSq ≤
          (toroidalSectionMetricDatumOfAtlas A L (gaga s)).supComparisonConst *
            Real.sqrt (gaga (t - s)).sectionL2Sq at hcomp
        rwa [hgaga_l2 (t - s)] at hcomp
      exact htri.trans (add_le_add le_rfl hdiff_sup)
  refine ⟨s, hev_s, hs_ne, hs_orth, hs_uniq, hs_min, hs_strict, hl2_eq, hl2_eq ▸ hnorm_pos,
    Real.sqrt_pos.mpr (sectionSupSq_pos_of_sectionL2Sq_pos hLip hl2Sq_pos), hgaga, fun t ht ↦ ?_,
    hunit_sup, hfiber⟩
  exact hgaga.trans (hl2_eq ▸ mul_le_mul_of_nonneg_left (hs_min t ht) hconst_nn)

/-- Uniform archimedean place `L²`-norm `max_{w | ∞} placeNorm w x` of a degree-`k` section in a
`GradedHermitianSectionRing` over a number field `E`. -/
@[expose] noncomputable def gradedRingMaxPlaceNorm {E : Type*} [Field E] [NumberField E] {d : ℕ}
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module E (V n)]
    [∀ n, Module (𝓞 E) (V n)] [∀ n, IsScalarTower (𝓞 E) E (V n)]
    (G : GradedHermitianSectionRing E d V) (k : ℕ) (x : V k) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w : InfinitePlace E ↦ (G.H0 k).placeNorm w x)

/-- Data-only `ToroidalSectionMetricDatum` attached to a degree-`k` section of a
`GradedHermitianSectionRing`. -/
@[expose] noncomputable def toroidalSectionMetricDatumOfGradedRing
    {E : Type*} [Field E] [NumberField E] {d : ℕ}
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module E (V n)]
    [∀ n, Module (𝓞 E) (V n)] [∀ n, IsScalarTower (𝓞 E) E (V n)]
    (G : GradedHermitianSectionRing E d V) (B β : ℝ) (k : ℕ) (x : V k) :
    ToroidalSectionMetricDatum where
  dim := d
  weight := k
  l2Norm := gradedRingMaxPlaceNorm G k x
  supNorm := G.supNorm k x
  bergmanDistortionConst := B
  logBoundaryGrowth := β

/-- **Graded Section-Ring Two-Sided $L^2$-to-Supremum Comparison**: whenever `G.distort k` is
bounded by `toroidalSupComparisonConst B β k d`, every degree-`k` section `x` satisfies
nonnegativity of both norms together with both `datum.supNorm ≤ datum.supComparisonConst *
datum.l2Norm` and `datum.l2Norm ≤ datum.supComparisonConst * datum.supNorm`. -/
theorem gradedRing_gaga_l2_to_sup_comparison {E : Type*} [Field E] [NumberField E] {d : ℕ}
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module E (V n)]
    [∀ n, Module (𝓞 E) (V n)] [∀ n, IsScalarTower (𝓞 E) E (V n)]
    (G : GradedHermitianSectionRing E d V) {B β : ℝ} {k : ℕ}
    (hdist : G.distort k ≤ toroidalSupComparisonConst B β k d) (x : V k) :
    let datum := toroidalSectionMetricDatumOfGradedRing G B β k x
    0 ≤ datum.supNorm ∧
      0 ≤ datum.l2Norm ∧
      datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm ∧
      datum.l2Norm ≤ datum.supComparisonConst * datum.supNorm := by
  intro datum
  have hR : ∀ w : InfinitePlace E, (G.H0 k).placeNorm w x ≤ gradedRingMaxPlaceNorm G k x :=
    fun w ↦ Finset.le_sup' (f := fun v : InfinitePlace E ↦ (G.H0 k).placeNorm v x)
      (Finset.mem_univ w)
  have hl2_nn : 0 ≤ gradedRingMaxPlaceNorm G k x := by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace E))
    exact (PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.placeNorm_nonneg _ w₀ x).trans
      (hR w₀)
  have hsup_nn : 0 ≤ G.supNorm k x := G.supNorm_nonneg k x
  have hl2_le : gradedRingMaxPlaceNorm G k x ≤
      toroidalSupComparisonConst B β k d * G.supNorm k x :=
    Finset.sup'_le Finset.univ_nonempty _ fun w _ ↦
      (G.placeNorm_le_distort_supNorm k w x).trans (mul_le_mul_of_nonneg_right hdist hsup_nn)
  exact ⟨hsup_nn, hl2_nn, (G.supNorm_le_distort k x _ hR).trans
    (mul_le_mul_of_nonneg_right hdist hl2_nn), hl2_le⟩

/-- **Positive-Volume Graded Section-Ring Small Sections with Two-Sided Metric Comparison**: on any
`GradedHermitianSectionRing E d V` whose distortion is bounded by
`toroidalSupComparisonConst B β k d` (`1 ≤ B`, `0 ≤ β`) and whose Arakelov degree satisfies an
asymptotic positive-volume lower bound (`v₀ > 0`), `log (G.distort k) / k → 0` and eventually every
degree `k ≥ k₀` admits a nonzero integral algebraic section `s` with `supNorm ≤ 1` and two-sided
`ToroidalSectionMetricDatum` comparison bounds. -/
theorem gradedSectionRing_nonvanishing_smallSection_of_positive_volume
    {E : Type*} [Field E] [NumberField E] {d : ℕ}
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module E (V n)]
    [∀ n, Module (𝓞 E) (V n)] [∀ n, IsScalarTower (𝓞 E) E (V n)]
    (G : GradedHermitianSectionRing E d V) {B β v₀ C_err : ℝ}
    (hB : 1 ≤ B) (hβ : 0 ≤ β) (hv₀ : 0 < v₀)
    (hdist : ∀ k : ℕ, G.distort k ≤ toroidalSupComparisonConst B β k d)
    (hdeg : ∀ᶠ k : ℕ in atTop,
      (v₀ / ((d + 1).factorial : ℝ)) * (k : ℝ) ^ (d + 1) -
          C_err * (k : ℝ) ^ d * Real.log ((k : ℝ) + 2) ≤ (G.H0 k).arakelovDeg) :
    Tendsto (fun k : ℕ ↦ Real.log (G.distort k) / (k : ℝ)) atTop (𝓝 0) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ s : (G.H0 k).lattice,
        (s : V k) ≠ 0 ∧
        G.supNorm k (s : V k) ≤ 1 ∧
        let datum := toroidalSectionMetricDatumOfGradedRing G B β k (s : V k)
        0 ≤ datum.supNorm ∧
          0 ≤ datum.l2Norm ∧
          datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm ∧
          datum.l2Norm ≤ datum.supComparisonConst * datum.supNorm := by
  have hbm := hasBernsteinMarkovProperty_toroidalSupComparisonConst hB hβ d
  have hdist_tendsto : Tendsto (fun k : ℕ ↦ Real.log (G.distort k) / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbm.tendsto_log_div
      (Eventually.of_forall fun k ↦
        div_nonneg (Real.log_nonneg (G.one_le_distort k)) (Nat.cast_nonneg k))
      (Eventually.of_forall fun k ↦
        div_le_div_of_nonneg_right
          (Real.log_le_log (zero_lt_one.trans_le (G.one_le_distort k)) (hdist k))
          (Nat.cast_nonneg k))
  obtain ⟨k₀, hk₀⟩ := G.eventually_exists_nonzero_supSmallSection_of_pos hv₀ hdist_tendsto hdeg
  refine ⟨hdist_tendsto, k₀, fun k hk ↦ ?_⟩
  obtain ⟨s, hs_ne, hs_sup⟩ := hk₀ k hk
  exact ⟨s, hs_ne, hs_sup, gradedRing_gaga_l2_to_sup_comparison G (hdist k) (s : V k)⟩

end NonvanishingToroidalSections

/-! ## Section 4: Concrete Closed Ground Realizations and Sharpness Counterexamples -/

section GroundRealizationsAndSharpness

private lemma natDegree_fsLinear_le_one (a b : ℂ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    (Polynomial.natDegree_mul_le.trans (by simp)))

private lemma fubiniStudyReciprocal_add (m : ℕ) (p q : Polynomial ℂ) :
    FubiniStudySup.fubiniStudyReciprocal m (p + q) =
      FubiniStudySup.fubiniStudyReciprocal m p + FubiniStudySup.fubiniStudyReciprocal m q := by
  ext k; simp only [Polynomial.coeff_add, FubiniStudySup.coeff_fubiniStudyReciprocal]
  split_ifs <;> simp

private lemma fubiniStudyReciprocal_C_mul (m : ℕ) (c : ℂ) (p : Polynomial ℂ) :
    FubiniStudySup.fubiniStudyReciprocal m (Polynomial.C c * p) =
      Polynomial.C c * FubiniStudySup.fubiniStudyReciprocal m p := by
  ext k; simp only [Polynomial.coeff_C_mul, FubiniStudySup.coeff_fubiniStudyReciprocal]
  split_ifs <;> simp

/-- **Closed Ground Realization 1 (2D Fubini–Study $H^0(\mathbb{P}^1(\mathbb{C}), \mathcal{O}(1))$
with Nontrivial Kernel)**: realizes `gaga_l2_to_sup_section_comparison` and
`toroidal_nonvanishing_smallSection_exists_of_vanishing` on `EuclideanSpace ℂ (Fin 2)` via the
exact Fubini–Study $L^2$-orthonormal basis `√2 • 1, √2 • X` and evaluation `v ↦ v 0 + v 1` at
`z = 1 ∈ ℙ¹(ℂ)`, where `ker ev ≠ ⊥`, cokernel vanishes, and the unique orthogonal lift `s = (1, 1)`
of `q₀ = 2` satisfies `‖s‖ = √2 < 2 = ‖(2, 0)‖` and explicit supremum control. -/
theorem toroidalSmallSection_ground_realization_fubiniStudy :
    let A := ChartSupAtlas.fubiniStudyProjLineAtlas
    let ev : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ v 0 + v 1
        map_add' := fun _ _ ↦ by simp only [PiLp.add_apply]; ring
        map_smul' := fun _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    LinearMap.ker ev ≠ ⊥ ∧
      Subsingleton (ℂ ⧸ LinearMap.range ev) ∧
      (∃ s : EuclideanSpace ℂ (Fin 2),
        ev s = 2 ∧ s ≠ 0 ∧ s ∈ (LinearMap.ker ev)ᗮ ∧ ‖s‖ = Real.sqrt 2 ∧
        (∃ t : EuclideanSpace ℂ (Fin 2), ev t = 2 ∧ ‖s‖ < ‖t‖) ∧
        let p := Polynomial.C ((Real.sqrt 2 : ℂ) * s 0) +
          Polynomial.C ((Real.sqrt 2 : ℂ) * s 1) * Polynomial.X
        let datum := toroidalSectionMetricDatumOfAtlas A (1 / 2)
          (ChartSupAtlas.fubiniStudyChartSection (m := 1) p
            ((Polynomial.natDegree_add_le _ _).trans
              (max_le (by simp only [Polynomial.natDegree_C, zero_le])
                (Polynomial.natDegree_mul_le.trans
                  (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X, zero_add,
                    le_refl])))))
        datum.dim = 1 ∧ datum.weight = 1 ∧ datum.l2Norm = Real.sqrt 2 ∧
        0 < datum.supNorm ∧ datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm) ∧
      BernsteinMarkov.HasBernsteinMarkovProperty
        (fun m : ℕ ↦ toroidalSupComparisonConst
          (ChartSupAtlas.gromovAtlasConst A (1 / 2)) 0 m 1) := by
  intro A ev
  let poly : EuclideanSpace ℂ (Fin 2) → Polynomial ℂ := fun v ↦
    Polynomial.C ((Real.sqrt 2 : ℂ) * v 0) + Polynomial.C ((Real.sqrt 2 : ℂ) * v 1) * Polynomial.X
  let gaga : EuclideanSpace ℂ (Fin 2) → ChartSupAtlas.HolomorphicChartSection A 1 :=
    fun v ↦ ChartSupAtlas.fubiniStudyChartSection (poly v) (natDegree_fsLinear_le_one _ _)
  have hLip := ChartSupAtlas.hasLipschitzPotentials_fubiniStudyProjLineAtlas
  have hker_ne : LinearMap.ker ev ≠ ⊥ := by
    intro hbot
    let u : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, -1]
    have hu_mem : u ∈ LinearMap.ker ev := by simp [ev, u]
    rw [hbot, Submodule.mem_bot] at hu_mem
    have h0 : u 0 = 0 := by rw [hu_mem]; rfl
    simp [u] at h0
  have hsurj : LinearMap.range ev = ⊤ :=
    eq_top_iff.mpr fun q _ ↦ ⟨(WithLp.equiv 2 (Fin 2 → ℂ)).symm ![q, 0], by simp [ev]⟩
  have hvanish : Subsingleton (ℂ ⧸ LinearMap.range ev) := ⟨fun a b ↦ by
    induction a using Submodule.Quotient.induction_on with | H x =>
    induction b using Submodule.Quotient.induction_on with | H y =>
    rw [Submodule.Quotient.eq, hsurj]; trivial⟩
  have hpoly_add : ∀ v₁ v₂, poly (v₁ + v₂) = poly v₁ + poly v₂ := fun _ _ ↦ by
    simp only [poly, PiLp.add_apply, mul_add, map_add, add_mul]; ring
  have hpoly_smul : ∀ (c : ℂ) v, poly (c • v) = Polynomial.C c * poly v := fun _ _ ↦ by
    simp only [poly, PiLp.smul_apply, smul_eq_mul, map_mul, mul_add]; ring
  have hgaga_add : ∀ v₁ v₂ i z,
      (gaga (v₁ + v₂)).triv i z = (gaga v₁).triv i z + (gaga v₂).triv i z := fun _ _ i _ ↦ by
    fin_cases i
    · change (poly _).eval _ = (poly _).eval _ + (poly _).eval _
      rw [hpoly_add, Polynomial.eval_add]
    · change (FubiniStudySup.fubiniStudyReciprocal 1 (poly _)).eval _ = _ + _
      rw [hpoly_add, fubiniStudyReciprocal_add, Polynomial.eval_add]; rfl
  have hgaga_smul : ∀ (c : ℂ) v i z, (gaga (c • v)).triv i z = c * (gaga v).triv i z :=
    fun _ _ i _ ↦ by
      fin_cases i
      · change (poly _).eval _ = _ * (poly _).eval _
        rw [hpoly_smul, Polynomial.eval_mul, Polynomial.eval_C]
      · change (FubiniStudySup.fubiniStudyReciprocal 1 (poly _)).eval _ = _ * _
        rw [hpoly_smul, fubiniStudyReciprocal_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; rfl
  have hgaga_l2 : ∀ v : EuclideanSpace ℂ (Fin 2), Real.sqrt (gaga v).sectionL2Sq = ‖v‖ := fun v ↦ by
    have hsq : (gaga v).sectionL2Sq = ‖v‖ ^ 2 := by
      rw [ChartSupAtlas.fubiniStudyChartSection_sectionL2Sq,
        FubiniStudySup.fubiniStudyL2Sq_eq_sum (natDegree_fsLinear_le_one _ _),
        Finset.sum_range_succ, Finset.sum_range_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        show (poly v).coeff 0 = (Real.sqrt 2 : ℂ) * v 0 by simp [poly],
        show (poly v).coeff 1 = (Real.sqrt 2 : ℂ) * v 1 by simp [poly]]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, div_one, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    rw [hsq, Real.sqrt_sq (norm_nonneg v)]
  rcases toroidal_nonvanishing_smallSection_exists_of_vanishing ev (two_ne_zero : (2 : ℂ) ≠ 0)
      hvanish A hLip gaga hgaga_add hgaga_smul hgaga_l2 with
    ⟨s, hs_ev, hs_ne, hs_orth, hs_uniq, _, hs_strict, hl2_eq, _, hsup_pos, hsup_le, _, _, _⟩
  let s₁ : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![1, 1]
  have hs₁_ev : ev s₁ = 2 := by simp [ev, s₁]; norm_num
  have hs₁_orth : s₁ ∈ (LinearMap.ker ev)ᗮ := Submodule.mem_orthogonal _ _ |>.mpr fun u hu ↦ by
    have hu_sum : u 0 + u 1 = 0 := hu
    have hs0 : s₁ 0 = 1 := rfl
    have hs1 : s₁ 1 = 1 := rfl
    rw [PiLp.inner_apply, Fin.sum_univ_two, hs0, hs1, RCLike.inner_apply, RCLike.inner_apply,
      one_mul, one_mul, ← map_add, hu_sum, map_zero]
  have hs_eq_s₁ : s = s₁ := (hs_uniq s₁ hs₁_ev hs₁_orth).symm
  have hs_norm : ‖s‖ = Real.sqrt 2 := by
    rw [hs_eq_s₁, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [s₁]; norm_num
  let t₀ : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![2, 0]
  have ht₀_ev : ev t₀ = 2 := by simp [ev, t₀]
  have ht₀_ne : t₀ ≠ s := fun hEq ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hEq
    rw [hs_eq_s₁] at h1; simp [t₀, s₁] at h1
  refine ⟨hker_ne, hvanish,
    ⟨s, hs_ev, hs_ne, hs_orth, hs_norm, ⟨t₀, ht₀_ev, hs_strict t₀ ht₀_ev ht₀_ne⟩,
      rfl, rfl, hl2_eq.trans hs_norm, hsup_pos, hsup_le⟩,
    (gaga_l2_to_sup_section_comparison hLip (gaga s)).2.2.2⟩

/-- **Closed Ground Realization 2 (Ohsawa–Takegoshi Extension with Shrunk-Polydisc Supremum
Control on the Complex Two-Ball)**: fires `ohsawa_takegoshi_extension_shrunkPolydisc_sup_le` on
`B₂ = {z : Fin 2 → ℂ | ∑ j, ‖z j‖ ^ 2 < 1}` with `φ = 0`, `f = 1`, `r₀ = 1/2`, `δ = 1/4`,
yielding a holomorphic extension `F` with `F 0 = 1`, `∫_{B₂} ‖F‖² ≤ π²`, and
`sSup_{Δ̄(0, 1/4)} ‖F‖² ≤ 256`. -/
theorem toroidalSmallSection_ground_realization_ohsawaTakegoshi :
    let B₂ : Set (Fin 2 → ℂ) := {z : Fin 2 → ℂ | ∑ j : Fin 2, ‖z j‖ ^ 2 < 1}
    ∃ F : (Fin 2 → ℂ) → ℂ, DifferentiableOn ℂ F B₂ ∧ F 0 = 1 ∧
      (∫ z in B₂, ‖F z‖ ^ 2 ∂volume ≤ Real.pi ^ 2) ∧
      sSup ((fun z ↦ ‖F z‖ ^ 2) ''
        PolydiscCauchy.closedPolydisc (0 : Fin 2 → ℂ) (fun _ ↦ 1 / 4)) ≤ 256 := by
  intro B₂
  have hpsh_sum : Complex.IsPlurisubharmonicOn
      (fun z : Fin 2 → ℂ ↦ ((∑ j : Fin 2, ‖z j‖ ^ 2 : ℝ) : EReal)) Set.univ := by
    have hcoord : ∀ j : Fin 2, Complex.IsPlurisubharmonicOn
        (fun z : Fin 2 → ℂ ↦ ((‖z j‖ ^ 2 : ℝ) : EReal)) Set.univ := fun j ↦
      (Complex.isPlurisubharmonicOn_norm_rpow isOpen_univ
        (ContinuousLinearMap.proj (R := ℂ) j).differentiableOn two_pos).congr fun _ _ ↦ by simp
    exact ((hcoord 0).add (hcoord 1)).congr fun _ _ ↦ by simp [Fin.sum_univ_two, EReal.coe_add]
  have hB₂_psc : Complex.IsPseudoconvex B₂ := by
    rw [show B₂ = {z : Fin 2 → ℂ | ((∑ j : Fin 2, ‖z j‖ ^ 2 : ℝ) : EReal) < (1 : ℝ)} from
      Set.ext fun _ ↦ EReal.coe_lt_coe_iff.symm]
    exact Complex.isPseudoconvex_sublevel_of_isPlurisubharmonicOn hpsh_sum 1
  have hB₂_slice : ∀ z ∈ B₂, ‖z 0‖ < 1 := fun z hz ↦ by
    have : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 < 1 := by simpa [B₂, Fin.sum_univ_two] using hz
    nlinarith [sq_nonneg ‖z 1‖, norm_nonneg (z 0)]
  have hpoly_sub : PolydiscCauchy.uniformPolydisc (0 : Fin 2 → ℂ) (1 / 2) ⊆ B₂ := fun z hz ↦ by
    have hmem := PolydiscCauchy.mem_uniformPolydisc_iff.mp hz
    have h0 : ‖z 0‖ < 1 / 2 := by simpa [dist_zero_right] using hmem 0
    have h1 : ‖z 1‖ < 1 / 2 := by simpa [dist_zero_right] using hmem 1
    simp only [B₂, Set.mem_ofPred_eq, Fin.sum_univ_two]
    nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)]
  have hslice_eq : {z' : Fin 1 → ℂ | Fin.cons (0 : ℂ) z' ∈ B₂} =
      PolydiscCauchy.uniformPolydisc (0 : Fin 1 → ℂ) 1 := by
    ext z'; rw [PolydiscCauchy.mem_uniformPolydisc_iff]
    simp only [B₂, Set.mem_ofPred_eq, Fin.sum_univ_two, Fin.cons_zero, Fin.cons_one,
      norm_zero, zero_pow two_ne_zero, zero_add, Fin.forall_fin_one, Pi.zero_apply, dist_zero_right]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg (z' 0)], fun h ↦ by nlinarith [norm_nonneg (z' 0)]⟩
  have hf_int : IntegrableOn (fun _ : Fin 1 → ℂ ↦ ‖(1 : ℂ)‖ ^ 2 * Real.exp (-(0 : ℝ)))
      {z' : Fin 1 → ℂ | Fin.cons (0 : ℂ) z' ∈ B₂} volume := by
    rw [hslice_eq, PolydiscCauchy.uniformPolydisc_def]
    exact integrableOn_const ((PolydiscCauchy.isCompact_closedPolydisc 0 _).measure_lt_top.trans_le'
      (measure_mono (PolydiscCauchy.openPolydisc_subset_closedPolydisc 0 _))).ne
  have hslice_val : ∫ _ in {z' : Fin 1 → ℂ | Fin.cons (0 : ℂ) z' ∈ B₂},
      ‖(1 : ℂ)‖ ^ 2 * Real.exp (-(0 : ℝ)) ∂volume = Real.pi := by
    rw [hslice_eq]; simp only [neg_zero, Real.exp_zero, mul_one]
    have hconst := PolydiscCauchy.setIntegral_openPolydisc_const (n := 1)
      (0 : Fin 1 → ℂ) (r := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) (1 : ℂ)
    rw [← PolydiscCauchy.uniformPolydisc_def] at hconst; simpa using hconst
  obtain ⟨F, hF_holo, hF_ext, _, hF_l2, hF_sup⟩ :=
    ohsawa_takegoshi_extension_shrunkPolydisc_sup_le hB₂_psc hB₂_slice continuousOn_const
      (Complex.isPlurisubharmonicOn_coe_const 0 B₂) (r₀ := 1 / 2) (δ := 1 / 4) (M := 0)
      (by norm_num) (by norm_num) hpoly_sub (fun _ _ ↦ le_rfl) (differentiableOn_const 1) hf_int
  have hF0 : F 0 = 1 := by
    have hcons0 : Fin.cons (0 : ℂ) (0 : Fin 1 → ℂ) = (0 : Fin 2 → ℂ) := by
      ext i; fin_cases i <;> rfl
    simpa [hcons0] using hF_ext 0 (by simp [B₂, Fin.sum_univ_two])
  refine ⟨F, hF_holo, hF0, ?_, ?_⟩
  · calc ∫ z in B₂, ‖F z‖ ^ 2 ∂volume = ∫ z in B₂, ‖F z‖ ^ 2 * Real.exp (-(0 : ℝ)) ∂volume := by
          simp
      _ ≤ Real.pi * _ := hF_l2
      _ = Real.pi ^ 2 := by rw [hslice_val, sq]
  · rw [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num, hslice_val] at hF_sup
    have hval : Real.exp 0 / (Real.pi ^ 1 * (1 / 4 : ℝ) ^ (2 * (1 + 1))) * Real.pi = 256 := by
      rw [Real.exp_zero]; field_simp [Real.pi_pos.ne']; norm_num
    rwa [hval] at hF_sup

private lemma sum_mult_rat : ∑ w : InfinitePlace ℚ, (w.mult : ℝ) = 1 := by
  classical
  have hsum := InfinitePlace.card_add_two_mul_card_eq_rank (K := ℚ)
  rw [Module.finrank_self] at hsum
  have hc0 : Fintype.card {w : InfinitePlace ℚ // w.IsComplex} = 0 := by
    convert (by omega : InfinitePlace.nrComplexPlaces ℚ = 0)
  have hr1 : Fintype.card {w : InfinitePlace ℚ // w.IsReal} = 1 := by
    convert (by omega : InfinitePlace.nrRealPlaces ℚ = 1)
  have hc0' : Fintype.card {w : InfinitePlace ℚ // ¬ w.IsReal} = 0 :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun (w : InfinitePlace ℚ) ↦
      InfinitePlace.not_isReal_iff_isComplex (w := w))).trans hc0
  have hcard : Fintype.card (InfinitePlace ℚ) = 1 := by
    have := Fintype.card_subtype_compl (fun w : InfinitePlace ℚ ↦ w.IsReal)
    have := Fintype.card_subtype_le (fun w : InfinitePlace ℚ ↦ w.IsReal); omega
  obtain ⟨w₀, hw₀⟩ := Fintype.card_eq_one_iff.mp hcard
  rw [Finset.sum_eq_single w₀ (fun w _ hne ↦ absurd (hw₀ w) hne)
    (fun h ↦ absurd (Finset.mem_univ w₀) h)]
  have hreal : w₀.IsReal := by
    by_contra hnr
    have hpos : 0 < Fintype.card {w : InfinitePlace ℚ // w.IsComplex} :=
      Fintype.card_pos_iff.mpr ⟨⟨w₀, InfinitePlace.not_isReal_iff_isComplex.mp hnr⟩⟩
    omega
  rw [InfinitePlace.mult_isReal ⟨w₀, hreal⟩]; norm_num

/-- **Closed Ground Realization 3 (Punctured-Bidisc Poincaré Cusp Comparison and Graded Section
Ring over $\mathrm{Spec}\,\mathbb{Z}$)**: unconditionally fires
`toroidalCusp_truncatedSup_l2_comparison` on `(D^*(1/2))^2` (`d = 2, α = 2, k = 0, f = 1`) with
exact `datum.supNorm = 1` and `datum.l2Norm = 2π / log 2`, and fires
`gradedSectionRing_nonvanishing_smallSection_of_positive_volume` on `specZGradedSectionRing 1`. -/
theorem toroidalSmallSection_ground_realization_arithmeticCusp :
    let G := specZGradedSectionRing 1
    let cuspDatum := toroidalSectionMetricDatumOfCuspChart 2 0 (1 / 2) 2 (fun _ ↦ 1)
    (cuspDatum.supNorm = 1 ∧
      cuspDatum.l2Norm = 2 * Real.pi / Real.log 2 ∧
      cuspDatum.logBoundaryGrowth = 2 ∧
      cuspDatum.supNorm ≤ cuspDatum.supComparisonConst * cuspDatum.l2Norm) ∧
    (∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ s : (G.H0 k).lattice,
      (s : ℚ) ≠ 0 ∧
      G.supNorm k (s : ℚ) ≤ 1 ∧
      let datum := toroidalSectionMetricDatumOfGradedRing G 1 1 k (s : ℚ)
      datum.supNorm ≤ datum.supComparisonConst * datum.l2Norm ∧
        datum.l2Norm ≤ datum.supComparisonConst * datum.supNorm) := by
  intro G cuspDatum
  have hint_cusp : IntegrableOn
      (fun w : Fin 2 → ℂ ↦ ‖(1 : ℂ)‖ ^ 2 * ∏ j, PaperLib.Toric.poincareCuspDensity 2 (w j))
      (PaperLib.Toric.puncturedPolydisc (fun _ : Fin 2 ↦ (1 / 2 : ℝ))) volume := by
    simpa only [norm_one, one_pow, one_mul] using
      PaperLib.Toric.integrableOn_fin_two_poincareCuspDensity_two_and_not_zero.2.1
  have hcusp_comp := toroidalCusp_truncatedSup_l2_comparison (d := 2) (k := 0)
    (R := 1 / 2) (α := 2) (by norm_num) (by norm_num) (by norm_num)
    (differentiableOn_const (1 : ℂ)) hint_cusp
  have hne_trunc : (truncatedCuspPolydisc 2 (1 / 2) 0).Nonempty := by
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ zero_lt_two
        (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
    refine ⟨fun _ ↦ ((Real.exp (-1) * ((0 : ℕ) + 2 : ℝ)⁻¹ : ℝ) : ℂ), fun _ ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact ⟨le_rfl, by norm_num; linarith⟩
  have hsup_eq : cuspDatum.supNorm = 1 := by
    have himg : ((fun _ : Fin 2 → ℂ ↦ ‖(1 : ℂ)‖ ^ 2) '' truncatedCuspPolydisc 2 (1 / 2) 0) =
        {1} := Set.ext fun r ↦ by
      simp only [Set.mem_image, norm_one, one_pow, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ let ⟨z, hz⟩ := hne_trunc; ⟨z, hz, h.symm⟩⟩
    dsimp only [cuspDatum, toroidalSectionMetricDatumOfCuspChart]
    rw [himg, csSup_singleton, Real.sqrt_one]
  have hl2_eq : cuspDatum.l2Norm = 2 * Real.pi / Real.log 2 := by
    have hvol : poincareCuspL2Sq 2 (1 / 2) 2 (fun _ ↦ 1) = (2 * Real.pi / Real.log 2) ^ 2 := by
      dsimp only [poincareCuspL2Sq]
      simpa only [norm_one, one_pow, one_mul] using
        PaperLib.Toric.setIntegral_fin_two_poincareCuspDensity_two
    dsimp only [cuspDatum, toroidalSectionMetricDatumOfCuspChart]
    rw [hvol, Real.sqrt_sq (div_nonneg (by positivity) (Real.log_pos one_lt_two).le)]
  have hdist : ∀ k : ℕ, G.distort k ≤ toroidalSupComparisonConst 1 1 k 0 := fun k ↦
    (hasPolySupDistortion_toroidalSupComparisonConst le_rfl zero_le_one 0).one_le k
  have hdeg : ∀ᶠ k : ℕ in atTop,
      ((1 : ℝ) / (((0 + 1 : ℕ).factorial : ℝ))) * (k : ℝ) ^ (0 + 1) -
          (0 : ℝ) * (k : ℝ) ^ 0 * Real.log ((k : ℝ) + 2) ≤ (G.H0 k).arakelovDeg :=
    Eventually.of_forall fun k ↦ by
      have hscale : (G.H0 k).arakelovDeg = (k : ℝ) := by
        change ((PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.trivial ℚ).scaleMetric
          (fun _ ↦ Real.exp (-(k : ℝ) * 1)) (fun _ ↦ Real.exp_pos _)).arakelovDeg = (k : ℝ)
        rw [PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_scaleMetric,
          PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.arakelovDeg_trivial ℚ,
          PaperLib.AlgebraicGeometry.Hermitian.HermitianLattice.rank_def, Module.finrank_self]
        simp only [Nat.cast_one, one_mul, Real.log_exp, mul_one, zero_sub]
        rw [← Finset.sum_mul, sum_mult_rat, one_mul, neg_neg]
      rw [hscale]; simp
  obtain ⟨k₀, hk₀⟩ := (gradedSectionRing_nonvanishing_smallSection_of_positive_volume G
    le_rfl zero_le_one zero_lt_one hdist hdeg).2
  refine ⟨⟨hsup_eq, hl2_eq, by dsimp [cuspDatum, toroidalSectionMetricDatumOfCuspChart]; norm_num,
    hcusp_comp.2.2.1⟩, k₀, fun k hk ↦
      let ⟨s, hs_ne, hs_sup, _, _, h1, h2⟩ := hk₀ k hk; ⟨s, hs_ne, hs_sup, h1, h2⟩⟩

/-- **Closed Ground Realization 4 (Ideal Principalization on $\mathbb{A}^2_{\mathbb{Q}}$ and
$\mathrm{Spec}\,\mathbb{Z}$ with Zero-Ideal Obstruction on $\mathrm{Spec}\,\mathbb{Q}$)**:
unconditionally witnesses `HasIdealPrincipalization` for the normal-crossings coordinate cross
`(x₀ x₁)` on `𝔸²_ℚ` and the prime divisor `(2)` on `Spec ℤ`, and witnesses its failure for the
zero ideal sheaf `⊥` on `Spec ℚ`. -/
theorem idealPrincipalization_ground_realization :
    HasIdealPrincipalization
        (AlgebraicGeometry.affinePlanePrincipalIdealSheafRat
          (MvPolynomial.X 0 * MvPolynomial.X 1)) ∧
      HasIdealPrincipalization
        (AlgebraicGeometry.Scheme.IdealSheafData.specIntPrincipalIdealSheaf 2) ∧
      ¬ HasIdealPrincipalization (⊥ : (Spec (.of ℚ)).IdealSheafData) := by
  have hnc := AlgebraicGeometry.isNormalCrossings_coordCross_affinePlaneRat
  have hcart2 :=
    AlgebraicGeometry.Scheme.IdealSheafData.isEffectiveCartier_specIntPrincipalIdealSheaf
      (by decide : (2 : ℤ) ≠ 0)
  exact ⟨@hasIdealPrincipalization_of_isEffectiveCartier _ hnc.isRegular _ hnc.isEffectiveCartier,
    hasIdealPrincipalization_of_isEffectiveCartier hcart2,
    not_hasIdealPrincipalization_bot_of_nonempty⟩

/-- **Sharpness Counterexample 1 (Necessity of Cokernel Vanishing)**: on
`EuclideanSpace ℂ (Fin 2)` with the zero restriction map `ev = 0 : H0 →ₗ[ℂ] ℂ`, the restriction
cokernel `ℂ ⧸ LinearMap.range ev` fails `Subsingleton` and `q₀ = 1 ≠ 0` admits no lift under `ev`.
-/
theorem not_exists_lift_without_cokernel_vanishing :
    let ev : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] ℂ := 0
    ¬ Subsingleton (ℂ ⧸ LinearMap.range ev) ∧
      (1 : ℂ) ≠ 0 ∧
      ¬ ∃ s : EuclideanSpace ℂ (Fin 2), ev s = 1 := by
  intro ev
  refine ⟨fun hsub ↦ ?_, one_ne_zero, fun ⟨s, hs⟩ ↦ by simp [ev] at hs⟩
  have h01 : (Submodule.Quotient.mk (1 : ℂ) : ℂ ⧸ LinearMap.range ev) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at h01
  rcases h01 with ⟨s, hs⟩; simp [ev] at hs

/-- **Sharpness Counterexample 2 (Necessity of Tensor-Weight Growth in $L^2$-to-Supremum
Comparison)**: on `fubiniStudyProjLineAtlas`, no weight-independent constant `C` bounds
`sectionSupSq` by `C * sectionL2Sq` across all `k : ℕ`, and every sub-optimal constant `C < k + 1`
fails at weight `k`. -/
theorem not_exists_weight_independent_l2_to_sup_bound :
    (¬ ∃ C : ℝ, ∀ (k : ℕ)
      (s : ChartSupAtlas.HolomorphicChartSection ChartSupAtlas.fubiniStudyProjLineAtlas k),
        s.sectionSupSq ≤ C * s.sectionL2Sq) ∧
    (∀ (k : ℕ) {C : ℝ}, C < (k : ℝ) + 1 →
      ¬ ∀ s : ChartSupAtlas.HolomorphicChartSection ChartSupAtlas.fubiniStudyProjLineAtlas k,
        s.sectionSupSq ≤ C * s.sectionL2Sq) :=
  ⟨SubharmonicSupDistortion.not_exists_uniform_bound_fubiniStudyProjLineAtlas,
    fun k {_} hC ↦ SubharmonicSupDistortion.not_forall_fubiniStudyChartSection_le_of_lt k hC⟩

/-- **Sharpness Counterexample 3 (Necessity of Subexponential Logarithmic Boundary Growth)**:
for `c > 0`, exponential boundary blowup `m ↦ exp (c * m)` fails `HasBernsteinMarkovProperty` and
shifts any rescaled arithmetic volume limit `V` to `V + c ≠ V`. -/
theorem not_hasBernsteinMarkovProperty_exponential_boundary_blowup (c V : ℝ) (hc : 0 < c)
    (d : ℕ) {hSup hL2 : ℕ → ℝ}
    (hshift : ∀ m : ℕ,
      hSup m = hL2 m + ((m : ℝ) + 1) ^ d * Real.log (BernsteinMarkov.expSupDistortion c m))
    (hL2_lim : Tendsto (fun m : ℕ ↦ hL2 m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 V)) :
    ¬ BernsteinMarkov.HasBernsteinMarkovProperty (BernsteinMarkov.expSupDistortion c) ∧
      Tendsto (fun m : ℕ ↦ hSup m / ((m : ℝ) ^ (d + 1))) atTop (𝓝 (V + c)) ∧
      V + c ≠ V :=
  SubharmonicSupDistortion.exponential_distortion_shifts_rescaled_volume c V hc d hshift hL2_lim

/-- **Sharpness Counterexample 4 (Necessity of Positive Arithmetic Height Slope and Poincaré
Cusp Exponent)**: a negative Fubini–Study twist (`c = 2` on `ℙ¹`) collapses every unit-ball
small-section set at `k ≥ 1` to `{0}`, while dropping the Poincaré cusp exponent (`α = 0`) breaks
integrability on the punctured bidisc `(D^*(1/2))^2`. -/
theorem negative_slope_collapse_and_cusp_exponent_sharpness :
    (∀ k : ℕ, 1 ≤ k → ampleSupSmallSections 1 k (-2 : ℝ) = {0}) ∧
      ¬ MeasureTheory.IntegrableOn
        (fun z : Fin 2 → ℂ ↦ ∏ j, PaperLib.Toric.poincareCuspDensity 0 (z j))
        (PaperLib.Toric.puncturedPolydisc fun _ : Fin 2 ↦ (1 / 2 : ℝ))
        MeasureTheory.volume := by
  have hneg := fubiniStudy_negTwist_zero_nonzero_smallSections 1 (c := 2) (by
    have hlog : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num)
    have hfs : AmpleAsymptotics.fsHeightSlope 1 = 1 / 4 := by
      rw [AmpleAsymptotics.fsHeightSlope_def]; norm_num
    rw [hfs]; push_cast; norm_num; linarith)
  exact ⟨hneg.2.1, PaperLib.Toric.integrableOn_fin_two_poincareCuspDensity_two_and_not_zero.2.2⟩

end GroundRealizationsAndSharpness

end PaperLib.AlgebraicGeometry.Positivity.ComplexVanishing
