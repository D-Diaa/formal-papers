/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Support
public import PaperLib.MeasureTheory.Geometric.TangentMeasure

import PaperLib.MeasureTheory.Measure.KantorovichLocal
import PaperLib.Probability.RandomMeasure.VagueConvergence

/-!
# Vague Convergence, Preiss Local Flat Convergence, and Geometric Blow-Ups

This module establishes the bridge between vague convergence of locally finite Borel measures
(convergence of integrals against all compactly supported continuous real functions `C_c(X, ℝ)`)
and David Preiss's local flat convergence (`MeasureTheory.TendstoLocalFlat`), together with exact
geometric scaling formulas for affine blow-ups of Hausdorff measures and measure supports, proved
unconditionally under standard Lean axioms:

1. **Vague uniqueness and compactness**: uniqueness of locally finite Borel measures determined by
   integrals against `C_c(X, ℝ)` and the Mattila–Prokhorov vague sequential compactness theorem for
   sequences uniformly bounded on compact sets.
2. **Local flat vs. vague convergence equivalence**: on proper nontrivial real normed Borel spaces,
   `MeasureTheory.TendstoLocalFlat` is equivalent to vague convergence along sequences of locally
   finite Borel measures, proved via Bate's localized Kantorovich–Rubinstein metric bridge. On
   arbitrary proper real normed Borel spaces (including the zero-dimensional case), Preiss's
   tangent measure cone admits an exact vague-convergence characterization.
3. **Affine blow-ups of Hausdorff measures and supports**: exact $s$-dimensional scaling of
   Hausdorff measure under affine blow-ups and equivariance of measure supports.
4. **Euclidean and sharpness results**: concrete closed-ball Hausdorff blow-up and restricted
   Lebesgue vague tangent results on `EuclideanSpace ℝ (Fin n)`, plus a zero-dimensional sharpness
   counterexample showing that `[Nontrivial E]` cannot be omitted from the local flat–vague
   equivalence.

## Main results

* `PaperLib.MeasureTheory.eq_of_forall_integral_compactlySupported_eq`,
  `PaperLib.MeasureTheory.eq_of_forall_integral_compactlySupported_tendsto`,
  `PaperLib.MeasureTheory.exists_subseq_vague_tendsto_of_bdd_compacts`: vague uniqueness and
  Mattila–Prokhorov sequential compactness on LCSC Hausdorff Borel spaces.
* `PaperLib.MeasureTheory.tendstoLocalFlat_iff_forall_integral_compactlySupported`,
  `PaperLib.MeasureTheory.mem_tangentMeasureCone_iff_forall_integral_compactlySupported`:
  equivalence of Preiss local flat convergence and vague convergence, and vague characterization of
  `MeasureTheory.tangentMeasureCone`.
* `PaperLib.MeasureTheory.hausdorffMeasure_image_affineBlowUp`,
  `PaperLib.MeasureTheory.blowUpMeasure_hausdorffMeasure_restrict`,
  `PaperLib.MeasureTheory.support_blowUpMeasure`: $s$-dimensional Hausdorff scaling and support
  equivariance under affine blow-ups.
* `PaperLib.MeasureTheory.blowUpMeasure_hausdorffMeasure_closedBall_euclideanSpace`,
  `PaperLib.MeasureTheory.vague_tangent_volume_restrict_closedBall_euclideanSpace`,
  `PaperLib.MeasureTheory.support_blowUpMeasure_volume_restrict_closedBall_euclideanSpace`,
  `PaperLib.MeasureTheory.exists_vague_tendsto_not_tendstoLocalFlat_finZero`: Euclidean blow-up
  identities and zero-dimensional counterexample.

## References

* B. Basrak and H. Planinić, *A note on vague convergence of measures*, Statist. Probab. Lett.
  **153** (2019), 180–186, doi:10.1016/j.spl.2019.06.004.
* V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer, 2021, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Studies in Advanced
  Mathematics **44**, Cambridge University Press, Cambridge, 1995,
  doi:10.1017/CBO9780511623813, ISBN 0-521-46576-1.
* D. Preiss, *Geometry of measures in $\mathbb{R}^n$: distribution, rectifiability, and
  densities*, Ann. of Math. (2) **125** (1987), no. 3, 537–643, doi:10.2307/1971410.

## Tags

vague convergence, local flat convergence, tangent measure, Hausdorff measure, affine blow-up
-/

open Filter Function MeasureTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise Topology

public section

namespace PaperLib.MeasureTheory

/-! ### Vague uniqueness and sequential compactness on LCSC Hausdorff Borel spaces -/

section VagueUniquenessCompactness

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
  [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Two locally finite Borel measures on a locally compact second-countable Hausdorff space
coincide if they have the same integral against every compactly supported continuous real
function. -/
theorem eq_of_forall_integral_compactlySupported_eq {μ ν : Measure X}
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ f : C_c(X, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  obtain ⟨G, hG⟩ := LocallyFiniteMeasure.exists_isEmbedding_pi_nat_prod (X := X)
  exact congrArg LocallyFiniteMeasure.toMeasure <|
    hG.injective (a₁ := ⟨μ, inferInstance⟩) (a₂ := ⟨ν, inferInstance⟩)
      (funext fun p ↦ h (G p.1 p.2))

/-- Uniqueness of vague limits: if integrals against every `f : C_c(X, ℝ)` along a `NeBot` filter
converge to the integrals against two locally finite Borel measures `μ` and `ν`, then `μ = ν`. -/
theorem eq_of_forall_integral_compactlySupported_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {μs : ι → Measure X} {μ ν : Measure X} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hμ : ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂μ)))
    (hν : ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) l (𝓝 (∫ x, f x ∂ν))) :
    μ = ν :=
  eq_of_forall_integral_compactlySupported_eq fun f ↦ tendsto_nhds_unique (hμ f) (hν f)

/-- **Vague sequential compactness (Mattila–Prokhorov)**: on a locally compact second-countable
Hausdorff Borel space, any sequence of locally finite measures uniformly bounded on every compact
set admits a strictly increasing subsequence converging vaguely to a locally finite Borel
measure. -/
theorem exists_subseq_vague_tendsto_of_bdd_compacts {μs : ℕ → Measure X}
    (hloc : ∀ i, IsLocallyFiniteMeasure (μs i))
    (hbdd : ∀ K : Set X, IsCompact K → ∃ M : ℝ≥0, ∀ i, μs i K ≤ M) :
    ∃ (ν : Measure X) (φ : ℕ → ℕ), IsLocallyFiniteMeasure ν ∧ StrictMono φ ∧
      ∀ f : C_c(X, ℝ),
        Tendsto (fun k ↦ ∫ x, f x ∂(μs (φ k))) atTop (𝓝 (∫ x, f x ∂ν)) := by
  let K : CompactExhaustion X := CompactExhaustion.choice X
  choose M hM using fun m ↦ hbdd (K m) (K.isCompact m)
  let νs : ℕ → LocallyFiniteMeasure X := fun i ↦ ⟨μs i, hloc i⟩
  have hcomp := LocallyFiniteMeasure.isCompact_closure_setOf_forall_measure_le K M
  obtain ⟨ν, -, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.isSeqCompact (x := νs) fun i ↦ subset_closure fun m ↦ hM m i
  exact ⟨(ν : Measure X), φ, ν.prop, hφ_mono,
    LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim⟩

end VagueUniquenessCompactness

/-! ### Equivalence of Preiss local flat convergence and vague convergence -/

section LocalFlatVagueBridge

private lemma isBoundedlyFinite_of_isLocallyFiniteMeasure {X : Type*} [PseudoMetricSpace X]
    [ProperSpace X] [MeasurableSpace X] {μ : Measure X} [IsLocallyFiniteMeasure μ] :
    IsBoundedlyFinite μ := fun _ hs ↦ (measure_mono subset_closure).trans_lt
  (Metric.isCompact_of_isClosed_isBounded isClosed_closure hs.closure).measure_lt_top

private lemma tendstoLocalWeak_iff_forall_integral_compactlySupported {X : Type*}
    [PseudoMetricSpace X] [ProperSpace X] [MeasurableSpace X]
    {μs : ℕ → Measure X} {ν : Measure X} :
    TendstoLocalWeak μs ν ↔
      ∀ f : C_c(X, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) atTop (𝓝 (∫ x, f x ∂ν)) :=
  ⟨fun hw f ↦ hw f f.continuous f.toBoundedContinuousFunction.isBounded_range
      f.hasCompactSupport.isBounded,
   fun hv g hg _ hsupp ↦
     hv ⟨⟨g, hg⟩, Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport g) hsupp⟩⟩

private lemma preissBallFlatSeminorm_le_ofReal_localKRBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} (hr : 0 < r) {μ ν : Measure E}
    (hμ : μ (Metric.closedBall 0 r) ≠ ⊤) (hν : ν (Metric.closedBall 0 r) ≠ ⊤) :
    preissBallFlatSeminorm r μ ν ≤
      ENNReal.ofReal (max r 1 * localKRBounded 0 1 r μ ν) := by
  let M : ℝ := max r 1
  have hM1 : 1 ≤ M := le_max_right r 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  rw [preissBallFlatSeminorm_def,
    preissFlatSeminorm_eq_iSup_ofReal_abs_integral_sub_of_subset_closedBall Subset.rfl hμ hν]
  refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
  let g : E → ℝ := fun x ↦ M⁻¹ * f x
  have hg : localKRTest (0 : E) 1 r g := by
    refine ⟨fun x ↦ ⟨by linarith [mul_nonneg (inv_nonneg.mpr hMpos.le) (hf.1 x)],
      (inv_mul_le_iff₀ hMpos).mpr <| by
        have hfx : f x ≤ M :=
          ((hf.le_radialTent x).trans (radialTent_le 0 hr.le x)).trans (le_max_left r 1)
        simpa only [mul_one] using hfx⟩,
      LipschitzWith.of_dist_le_mul fun x y ↦ ?_,
      closure_minimal (fun x hx ↦
          hf.2.2 (mem_support.mpr (right_ne_zero_of_mul (mem_support.mp hx))))
        Metric.isClosed_closedBall⟩
    rw [NNReal.coe_one, one_mul, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hMpos), ← Real.dist_eq]
    have hlip := hf.2.1.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at hlip
    exact (mul_le_mul (inv_le_one_of_one_le₀ hM1) hlip dist_nonneg zero_le_one).trans_eq (one_mul _)
  have hbd := abs_integral_sub_le_localKRBounded hμ hν hg
  simp only [g, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hMpos)] at hbd
  rwa [inv_mul_le_iff₀ hMpos] at hbd

private lemma localKRBounded_le_two_mul_toReal_preissBallFlatSeminorm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {r : ℝ} {μ ν : Measure E}
    (hμ : μ (Metric.closedBall 0 r) ≠ ⊤) (hν : ν (Metric.closedBall 0 r) ≠ ⊤) :
    localKRBounded 0 1 r μ ν ≤ 2 * (preissBallFlatSeminorm r μ ν).toReal := by
  have hFfin : preissBallFlatSeminorm r μ ν ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr
      ⟨(preissFlatMass_closedBall_lt_top hμ).ne, (preissFlatMass_closedBall_lt_top hν).ne⟩)
    ((preissFlatSeminorm_triangle _ μ 0 ν).trans_eq (by rw [preissFlatSeminorm_comm _ 0 ν]; rfl))
  have hpart : ∀ h : E → ℝ, localKRTest (0 : E) 1 r h → (∀ x, 0 ≤ h x) →
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ (preissBallFlatSeminorm r μ ν).toReal := fun h hh h0 ↦ by
    have hle : ENNReal.ofReal |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ preissBallFlatSeminorm r μ ν := by
      rw [preissBallFlatSeminorm_def,
        preissFlatSeminorm_eq_iSup_ofReal_abs_integral_sub_of_subset_closedBall Subset.rfl hμ hν]
      exact le_iSup₂_of_le h ⟨h0, hh.2.1, subset_closure.trans hh.2.2⟩ le_rfl
    exact (ENNReal.toReal_ofReal (abs_nonneg _)).symm.trans_le (ENNReal.toReal_mono hFfin hle)
  have hposKR : ∀ h : E → ℝ, localKRTest (0 : E) 1 r h →
      localKRTest (0 : E) 1 r (fun x ↦ max (h x) 0) := fun h hh ↦
    ⟨fun x ↦ ⟨by linarith [le_max_right (h x) 0], max_le (hh.1 x).2 zero_le_one⟩,
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq]
        have hlip := hh.2.1.dist_le_mul x y
        rw [NNReal.coe_one, one_mul, Real.dist_eq] at hlip
        exact (abs_max_sub_max_le_abs (h x) (h y) 0).trans hlip,
      closure_minimal (fun x hx ↦ hh.2.2 (subset_closure
        (mem_support.mpr fun h0 ↦ mem_support.mp hx (by simp [h0])))) Metric.isClosed_closedBall⟩
  refine localKRBounded_le fun g hg ↦ ?_
  let gp : E → ℝ := fun x ↦ max (g x) 0
  let gm : E → ℝ := fun x ↦ max (-g x) 0
  have hgp : localKRTest (0 : E) 1 r gp := hposKR g hg
  have hgm : localKRTest (0 : E) 1 r gm := hposKR (-g) hg.neg
  have hsplit : g = fun x ↦ gp x - gm x := funext fun x ↦ by
    dsimp only [gp, gm]
    rcases le_total (g x) 0 with hle | hge
    · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle), zero_sub, neg_neg]
    · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge), sub_zero]
  have hdiff : ∫ x, g x ∂μ - ∫ x, g x ∂ν =
      (∫ x, gp x ∂μ - ∫ x, gp x ∂ν) - (∫ x, gm x ∂μ - ∫ x, gm x ∂ν) := by
    conv_lhs => rw [hsplit]
    dsimp only
    rw [integral_sub (hgp.integrable hμ) (hgm.integrable hμ),
      integral_sub (hgp.integrable hν) (hgm.integrable hν)]
    ring
  rw [hdiff]
  calc
    |(∫ x, gp x ∂μ - ∫ x, gp x ∂ν) - (∫ x, gm x ∂μ - ∫ x, gm x ∂ν)|
      ≤ |∫ x, gp x ∂μ - ∫ x, gp x ∂ν| + |∫ x, gm x ∂μ - ∫ x, gm x ∂ν| := abs_sub _ _
    _ ≤ (preissBallFlatSeminorm r μ ν).toReal + (preissBallFlatSeminorm r μ ν).toReal :=
        add_le_add (hpart gp hgp fun _ ↦ le_max_right _ _) (hpart gm hgm fun _ ↦ le_max_right _ _)
    _ = 2 * (preissBallFlatSeminorm r μ ν).toReal := (two_mul _).symm

private lemma tendstoLocalFlat_iff_tendsto_localKRLip {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μs : ℕ → Measure E} {ν : Measure E}
    (hμs : ∀ i, IsLocallyFiniteMeasure (μs i)) [IsLocallyFiniteMeasure ν] :
    TendstoLocalFlat μs ν ↔ Tendsto (fun i ↦ localKRLip (0 : E) 1 (μs i) ν) atTop (𝓝 0) := by
  have hbf_μs : ∀ i, IsBoundedlyFinite (μs i) := fun i ↦
    have : IsLocallyFiniteMeasure (μs i) := hμs i; isBoundedlyFinite_of_isLocallyFiniteMeasure
  have hbf_ν : IsBoundedlyFinite ν := isBoundedlyFinite_of_isLocallyFiniteMeasure
  refine ⟨fun hflat ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
    fun hkr ↦ tendstoLocalFlat_iff.mpr fun r hr ↦ ?_⟩
  · let δ : ℝ := min (ε / 2) (1 / 4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδh : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.mp <|
      (tendstoLocalFlat_iff.mp hflat (1 / δ) (div_pos one_pos hδ)).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ)))
    refine ⟨N, fun i hi ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (localKRLip_nonneg ..)]
    have hlt_real : (preissBallFlatSeminorm (1 / δ) (μs i) ν).toReal < δ / 2 :=
      (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hN i hi)).trans_eq
        (ENNReal.toReal_ofReal (half_pos hδ).le)
    have hbd := localKRBounded_le_two_mul_toReal_preissBallFlatSeminorm
      ((hbf_μs i).measure_closedBall_lt_top 0 (1 / δ)).ne
      (hbf_ν.measure_closedBall_lt_top 0 (1 / δ)).ne
    exact (localKRLip_le_of_lt hδ hδh (by linarith)).trans_lt
      (by linarith [min_le_left (ε / 2) (1 / 4 : ℝ)])
  · have hkr_bd : Tendsto (fun i ↦ localKRBounded (0 : E) 1 r (μs i) ν) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop] at hkr ⊢; intro ε hε
      let δ : ℝ := min (ε / 2) (min (1 / (r + 1)) (1 / 4))
      have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (by positivity) (by norm_num))
      have hδh : δ ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
      have hrδ : r ≤ 1 / δ := by
        have h1 : δ ≤ 1 / (r + 1) := (min_le_right _ _).trans (min_le_left _ _)
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < r + 1), ← le_div_iff₀' hδ] at h1; linarith
      obtain ⟨N, hN⟩ := hkr δ hδ; refine ⟨N, fun i hi ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (localKRBounded_nonneg ..)]
      have hlt : localKRLip (0 : E) 1 (μs i) ν < δ := by
        simpa [Real.dist_eq, abs_of_nonneg (localKRLip_nonneg ..)] using hN i hi
      have hmono := localKRBounded_mono (x := (0 : E))
        ((hbf_μs i).measure_closedBall_lt_top 0 (1 / δ)).ne
        (hbf_ν.measure_closedBall_lt_top 0 (1 / δ)).ne (L₁ := 1) le_rfl hrδ
      have hlt' : localKRBounded (0 : E) 1 r (μs i) ν < δ :=
        hmono.trans_lt (localKRBounded_lt_of_localKRLip_lt (hbf_μs i) hbf_ν hδh hlt)
      linarith [min_le_left (ε / 2) (min (1 / (r + 1)) (1 / 4))]
    have htop : Tendsto (fun i ↦ ENNReal.ofReal (max r 1 * localKRBounded (0 : E) 1 r (μs i) ν))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hkr_bd.const_mul (max r 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun i ↦ ?_)
    exact preissBallFlatSeminorm_le_ofReal_localKRBounded hr
      ((hbf_μs i).measure_closedBall_lt_top 0 r).ne (hbf_ν.measure_closedBall_lt_top 0 r).ne

/-- **Equivalence of Preiss local flat convergence and vague convergence**: on a proper nontrivial
real normed Borel space, a sequence of locally finite measures converges in Preiss's local flat
topology (`MeasureTheory.TendstoLocalFlat`) to a locally finite measure `ν` if and only if
integrals converge against every compactly supported continuous real function `f : C_c(E, ℝ)`. -/
theorem tendstoLocalFlat_iff_forall_integral_compactlySupported {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {μs : ℕ → Measure E} {ν : Measure E}
    (hμs : ∀ i, IsLocallyFiniteMeasure (μs i)) [IsLocallyFiniteMeasure ν] :
    TendstoLocalFlat μs ν ↔
      ∀ f : C_c(E, ℝ), Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hbf_μs : ∀ i, IsBoundedlyFinite (μs i) := fun i ↦
    have : IsLocallyFiniteMeasure (μs i) := hμs i; isBoundedlyFinite_of_isLocallyFiniteMeasure
  exact (tendstoLocalFlat_iff_tendsto_localKRLip hμs).trans <|
    (tendsto_localKRLip_iff_tendstoLocalWeak (x := (0 : E)) one_pos hbf_μs
      isBoundedlyFinite_of_isLocallyFiniteMeasure).trans
      tendstoLocalWeak_iff_forall_integral_compactlySupported

private lemma eq_of_preissBallFlatSeminorm_lt_top_subsingleton {E : Type*}
    [NormedAddCommGroup E] [Subsingleton E] [MeasurableSpace E]
    {σ₁ σ₂ : Measure E} (h : preissBallFlatSeminorm 1 σ₁ σ₂ < ⊤) : σ₁ = σ₂ := by
  by_contra hne
  have huniv : σ₁ univ ≠ σ₂ univ := fun heq ↦ hne <| Measure.ext fun S _ ↦ by
    rcases Set.eq_empty_or_nonempty S with rfl | ⟨y, hy⟩
    · simp
    · have hSu : S = univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim y z ▸ hy
      rw [hSu, heq]
  have hd : edist (σ₁ univ) (σ₂ univ) ≠ 0 := edist_eq_zero.not.mpr huniv
  have hmul : ∀ C : ℝ≥0, (C : ℝ≥0∞) * edist (σ₁ univ) (σ₂ univ) ≤
      preissBallFlatSeminorm 1 σ₁ σ₂ := fun C ↦ by
    have hg : IsPreissTestFun (Metric.closedBall (0 : E) 1) (fun _ ↦ (C : ℝ)) :=
      ⟨fun _ ↦ C.2, (LipschitzWith.const _).weaken zero_le_one, fun z _ ↦ by
        rw [Metric.mem_closedBall, Subsingleton.elim z 0, dist_self]; exact zero_le_one⟩
    simpa [preissBallFlatSeminorm_def, lintegral_const, ENNReal.ofReal_coe_nnreal,
      ENNReal.edist_mul_left _ _ ENNReal.coe_ne_top] using
      edist_lintegral_le_preissFlatSeminorm hg σ₁ σ₂
  by_cases hdt : edist (σ₁ univ) (σ₂ univ) = ⊤
  · have h1 := hmul 1; rw [ENNReal.coe_one, one_mul, hdt] at h1; exact lt_irrefl ⊤ (h.trans_le' h1)
  · have hdpos : 0 < (edist (σ₁ univ) (σ₂ univ)).toReal := ENNReal.toReal_pos hd hdt
    let r₀ : ℝ := (preissBallFlatSeminorm 1 σ₁ σ₂).toReal / (edist (σ₁ univ) (σ₂ univ)).toReal + 1
    have hle := ENNReal.toReal_mono h.ne (hmul r₀.toNNReal)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hle
    have h1 := mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal r₀) hdpos.le
    dsimp only [r₀] at h1; rw [add_mul, div_mul_cancel₀ _ hdpos.ne', one_mul] at h1; linarith

/-- **Vague-convergence characterization of Preiss's tangent measure cone**: on any proper real
normed Borel space, a measure `ν` belongs to `tangentMeasureCone μ x` for a locally finite measure
`μ` if and only if `ν` is nonzero, locally finite, and is the vague limit of positive rescalings
`cs i • blowUpMeasure x (rs i) μ` along positive scales `rs i → 0`. -/
theorem mem_tangentMeasureCone_iff_forall_integral_compactlySupported {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {x : E} {ν : Measure E} :
    ν ∈ tangentMeasureCone μ x ↔
      ν ≠ 0 ∧ IsLocallyFiniteMeasure ν ∧
        ∃ rs : ℕ → ℝ, (∀ i, 0 < rs i) ∧ Tendsto rs atTop (𝓝 0) ∧
          ∃ cs : ℕ → ℝ≥0, (∀ i, 0 < cs i) ∧
            ∀ f : C_c(E, ℝ),
              Tendsto (fun i ↦ ∫ y, f y ∂(cs i • blowUpMeasure x (rs i) μ))
                atTop (𝓝 (∫ y, f y ∂ν)) := by
  rw [mem_tangentMeasureCone_iff]
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine and_congr_right fun hν_ne ↦ and_congr_right fun hν_loc ↦ ⟨?_, ?_⟩
    · rintro ⟨rs, hrs_pos, hrs_lim, cs, hcs_pos, hflat⟩
      refine ⟨rs, hrs_pos, hrs_lim, cs, hcs_pos, fun f ↦ ?_⟩
      have hev : ∀ᶠ i in atTop, cs i • blowUpMeasure x (rs i) μ = ν := by
        filter_upwards [(tendstoLocalFlat_iff.mp hflat 1 zero_lt_one).eventually
          (gt_mem_nhds ENNReal.zero_lt_top)] with i hi
        exact eq_of_preissBallFlatSeminorm_lt_top_subsingleton hi
      exact tendsto_const_nhds.congr' (hev.mono fun i hi ↦ by dsimp only; rw [hi])
    · rintro ⟨rs, hrs_pos, hrs_lim, cs, -, hvague⟩
      have : IsLocallyFiniteMeasure ν := hν_loc
      have hμ_fin : μ univ < ⊤ := isCompact_univ.measure_lt_top
      have hν_fin : ν univ < ⊤ := isCompact_univ.measure_lt_top
      have hμ_ne : μ ≠ 0 := by
        intro hμ0
        let f₁ : C_c(E, ℝ) := ⟨ContinuousMap.const E (1 : ℝ), HasCompactSupport.of_compactSpace _⟩
        have hlim := hvague f₁
        have h0 : ∀ i, ∫ y, f₁ y ∂(cs i • blowUpMeasure x (rs i) μ) = 0 := fun i ↦ by simp [hμ0]
        simp_rw [h0] at hlim
        have hνreal : ν.real univ = 0 := by
          simpa [f₁] using tendsto_nhds_unique hlim tendsto_const_nhds
        have hνu : ν univ = 0 := by
          by_contra h0'
          have hpos := ENNReal.toReal_pos h0' hν_fin.ne
          rw [← Measure.real_def] at hpos
          linarith
        exact hν_ne (Measure.measure_univ_eq_zero.mp hνu)
      have hμu_pos : 0 < μ univ := pos_iff_ne_zero.mpr (Measure.measure_univ_eq_zero.not.mpr hμ_ne)
      have hνu_pos : 0 < ν univ := pos_iff_ne_zero.mpr (Measure.measure_univ_eq_zero.not.mpr hν_ne)
      let c₀ : ℝ≥0 := (ν univ / μ univ).toNNReal
      have hc₀_coe : (c₀ : ℝ≥0∞) = ν univ / μ univ :=
        ENNReal.coe_toNNReal (ENNReal.div_lt_top hν_fin.ne hμu_pos.ne').ne
      have hc₀_pos : 0 < c₀ := ENNReal.coe_pos.mp <| by
        rw [hc₀_coe]; exact ENNReal.div_pos hνu_pos.ne' hμ_fin.ne
      refine ⟨rs, hrs_pos, hrs_lim, fun _ ↦ c₀, fun _ ↦ hc₀_pos, ?_⟩
      have heq : ∀ i, c₀ • blowUpMeasure x (rs i) μ = ν := fun i ↦ by
        have hbu : blowUpMeasure x (rs i) μ = μ := by
          rw [blowUpMeasure_def, show affineBlowUp x (rs i) = id from
            funext fun _ ↦ Subsingleton.elim _ _, Measure.map_id]
        rw [hbu]
        ext S _
        rcases Set.eq_empty_or_nonempty S with rfl | ⟨y, hy⟩
        · simp
        · have hSu : S = univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim y z ▸ hy
          rw [hSu, smul_apply, ENNReal.smul_def, smul_eq_mul, hc₀_coe,
            ENNReal.div_mul_cancel hμu_pos.ne' hμ_fin.ne]
      simpa only [heq] using TendstoLocalFlat.const ν
  · refine and_congr_right fun _ ↦ and_congr_right fun hν_loc ↦
      exists_congr fun rs ↦ and_congr_right fun hrs_pos ↦ and_congr_right fun _ ↦
        exists_congr fun cs ↦ and_congr_right fun _ ↦ ?_
    have : IsLocallyFiniteMeasure ν := hν_loc
    have hloc_seq : ∀ i, IsLocallyFiniteMeasure (cs i • blowUpMeasure x (rs i) μ) := fun i ↦ by
      have : IsLocallyFiniteMeasure (blowUpMeasure x (rs i) μ) :=
        isLocallyFiniteMeasure_blowUpMeasure x (hrs_pos i).ne' μ
      infer_instance
    exact tendstoLocalFlat_iff_forall_integral_compactlySupported hloc_seq

end LocalFlatVagueBridge

/-! ### Affine blow-ups of Hausdorff measures and measure supports -/

section BlowUpHausdorffAndSupport

private noncomputable def affineBlowUpHomeomorph {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) {r : ℝ} (hr : r ≠ 0) : E ≃ₜ E where
  toFun := affineBlowUp x r
  invFun w := x + r • w
  left_inv z := by simp [affineBlowUp_apply, smul_inv_smul₀ hr]
  right_inv w := by simp [affineBlowUp_apply, inv_smul_smul₀ hr]
  continuous_toFun := continuous_affineBlowUp x r
  continuous_invFun := continuous_const.add (continuous_const.smul continuous_id)

private lemma affineBlowUp_image_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    affineBlowUp x r '' Metric.closedBall x (R * r) = Metric.closedBall 0 R := by
  let e := affineBlowUpHomeomorph x hr.ne'
  ext y
  change y ∈ e '' Metric.closedBall x (R * r) ↔ y ∈ Metric.closedBall 0 R
  rw [e.image_eq_preimage_symm, mem_preimage, Metric.mem_closedBall, Metric.mem_closedBall,
    dist_eq_norm, dist_eq_norm, sub_zero]
  change ‖x + r • y - x‖ ≤ R * r ↔ ‖y‖ ≤ R
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_comm R r,
    mul_le_mul_iff_right₀ hr]

/-- Scaling of $s$-dimensional Hausdorff measure under an affine blow-up map: for $r > 0$ and
$s \ge 0$, $\mathcal{H}^s(T_{x, r}(U)) = \mathrm{ofReal}(r^s)^{-1} \mathcal{H}^s(U)$. -/
theorem hausdorffMeasure_image_affineBlowUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (x : E) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s)
    (U : Set E) :
    (μH[s] : Measure E) (affineBlowUp x r '' U) =
      (ENNReal.ofReal (r ^ s))⁻¹ * (μH[s] : Measure E) U := by
  have him : affineBlowUp x r '' U = r⁻¹ • ((fun z : E ↦ z - x) '' U) := by
    ext y; simp [Set.mem_smul_set, affineBlowUp_apply]
  have hisom : Isometry (fun z : E ↦ z - x) := Isometry.of_dist_eq fun a b ↦ dist_sub_right a b x
  rw [him, Measure.hausdorffMeasure_smul₀ hs (inv_ne_zero hr.ne'),
    hisom.hausdorffMeasure_image (Or.inl hs), ENNReal.smul_def, smul_eq_mul]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hr s), ← Real.inv_rpow hr.le,
    ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg (inv_nonneg.mpr hr.le) s)]
  congr 1; ext; simp [abs_of_pos hr]

/-- **Blow-up scaling of restricted Hausdorff measure**: for $r > 0$, $s \ge 0$, and any subset
$C \subseteq E$ (not necessarily measurable),
$\mathrm{ofReal}(r^s)^{-1} \cdot T_{x, r\#}(\mathcal{H}^s \llcorner C) =
\mathcal{H}^s \llcorner (T_{x, r}(C))$. -/
theorem blowUpMeasure_hausdorffMeasure_restrict {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : E) {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s) (C : Set E) :
    (ENNReal.ofReal (r ^ s))⁻¹ • blowUpMeasure x r ((μH[s] : Measure E).restrict C) =
      (μH[s] : Measure E).restrict (affineBlowUp x r '' C) := by
  ext A hA
  have hpre : MeasurableSet (affineBlowUp x r ⁻¹' A) := (continuous_affineBlowUp x r).measurable hA
  have him : affineBlowUp x r '' (affineBlowUp x r ⁻¹' A ∩ C) = A ∩ affineBlowUp x r '' C := by
    ext y
    exact ⟨by rintro ⟨z, ⟨hzA, hzC⟩, rfl⟩; exact ⟨hzA, z, hzC, rfl⟩,
      by rintro ⟨hyA, z, hzC, rfl⟩; exact ⟨z, ⟨hyA, hzC⟩, rfl⟩⟩
  rw [smul_apply, smul_eq_mul, blowUpMeasure_apply _ hA, Measure.restrict_apply hpre,
    Measure.restrict_apply hA, ← him, hausdorffMeasure_image_affineBlowUp x hr hs]

/-- **Support equivariance under affine blow-ups**: for every nonzero scale $r \ne 0$ and Borel
measure $\mu$, $\mathrm{supp}(T_{x, r\#}\mu) = T_{x, r}(\mathrm{supp}(\mu))$. -/
theorem support_blowUpMeasure {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (x : E) {r : ℝ} (hr : r ≠ 0) (μ : Measure E) :
    (blowUpMeasure x r μ).support = affineBlowUp x r '' μ.support := by
  let e : E ≃ₜ E := affineBlowUpHomeomorph x hr
  ext y; change y ∈ (blowUpMeasure x r μ).support ↔ y ∈ e '' μ.support
  rw [e.image_eq_preimage_symm, mem_preimage, Measure.support_eq_forall_isOpen,
    Measure.support_eq_forall_isOpen]
  simp only [mem_ofPred_eq]
  refine ⟨fun hy V hV hVopen ↦ ?_, fun hy U hU hUopen ↦ ?_⟩
  · have hUopen : IsOpen (e.symm ⁻¹' V) := hVopen.preimage e.continuous_invFun
    have hpos := hy (e.symm ⁻¹' V) hV hUopen
    rw [blowUpMeasure_apply μ hUopen.measurableSet] at hpos
    have hpre : affineBlowUp x r ⁻¹' (e.symm ⁻¹' V) = V := by
      ext z; exact show e.symm (e z) ∈ V ↔ z ∈ V by rw [e.symm_apply_apply]
    rwa [hpre] at hpos
  · rw [blowUpMeasure_apply μ hUopen.measurableSet]
    exact hy (e ⁻¹' U) (by change e (e.symm y) ∈ U; rwa [e.apply_symm_apply])
      (hUopen.preimage e.continuous_toFun)

end BlowUpHausdorffAndSupport

/-! ### Euclidean and dimension-zero sharpness witnesses -/

section EuclideanAndSharpnessWitnesses

/-- Concrete Euclidean Hausdorff blow-up witness: on $\mathbb{R}^n$, scaling the affine blow-up of
$\mathcal{H}^s \llcorner \overline{B}(x, R r)$ by $r^{-s}$ recovers
$\mathcal{H}^s \llcorner \overline{B}(0, R)$. -/
theorem blowUpMeasure_hausdorffMeasure_closedBall_euclideanSpace (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) (R : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (ENNReal.ofReal (r ^ s))⁻¹ •
        blowUpMeasure x r
          ((μH[s] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.closedBall x (R * r))) =
      (μH[s] : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.closedBall 0 R) := by
  rw [blowUpMeasure_hausdorffMeasure_restrict x hr hs, affineBlowUp_image_closedBall x hr R]

/-- Concrete vague-tangent witness on $\mathbb{R}^n$ ($n \ge 1$): positive rescalings of blow-ups
of the finite measure $\mathcal{L}^n \llcorner \overline{B}(x, 1)$ converge vaguely against every
`f : C_c(ℝ^n, ℝ)` to the infinite Lebesgue measure $\mathcal{L}^n$. -/
theorem vague_tangent_volume_restrict_closedBall_euclideanSpace {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    ∃ rs : ℕ → ℝ, (∀ i, 0 < rs i) ∧ Tendsto rs atTop (𝓝 0) ∧
      ∃ cs : ℕ → ℝ≥0, (∀ i, 0 < cs i) ∧
        ∀ f : C_c(EuclideanSpace ℝ (Fin n), ℝ),
          Tendsto
            (fun i ↦ ∫ y, f y ∂(cs i •
              blowUpMeasure x (rs i) (volume.restrict (Metric.closedBall x 1))))
            atTop (𝓝 (∫ y, f y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))))) := by
  have hloc : tangentMeasureCone
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.closedBall x 1)) x =
      tangentMeasureCone (volume : Measure (EuclideanSpace ℝ (Fin n))) x :=
    tangentMeasureCone_congr_of_restrict_eq (Metric.ball_mem_nhds x zero_lt_one)
      (by rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
        inter_eq_left.mpr Metric.ball_subset_closedBall])
  have hmem : (volume : Measure (EuclideanSpace ℝ (Fin n))) ∈
      tangentMeasureCone
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.closedBall x 1)) x := by
    rw [hloc, tangentMeasureCone_volume_euclideanSpace]
    exact ⟨1, zero_lt_one, (one_smul _ _).symm⟩
  exact (mem_tangentMeasureCone_iff_forall_integral_compactlySupported.mp hmem).2.2

/-- Concrete support blow-up witness on $\mathbb{R}^n$: for $r > 0$, the support of
$T_{x, r\#}(\mathcal{L}^n \llcorner \overline{B}(x, r))$ is the closed unit ball
$\overline{B}(0, 1)$. -/
theorem support_blowUpMeasure_volume_restrict_closedBall_euclideanSpace (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (blowUpMeasure x r
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.closedBall x r))).support =
      Metric.closedBall 0 1 := by
  have hsupp : ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      (Metric.closedBall x r)).support = Metric.closedBall x r := by
    ext y
    rw [Measure.support_eq_forall_isOpen]
    simp only [mem_ofPred_eq]
    refine ⟨fun hy ↦ ?_, fun hy U hyU hUopen ↦ ?_⟩
    · by_contra hnot
      have hpos := hy (Metric.closedBall x r)ᶜ hnot Metric.isClosed_closedBall.isOpen_compl
      rw [Measure.restrict_apply Metric.isClosed_closedBall.isOpen_compl.measurableSet,
        compl_inter_self, measure_empty] at hpos
      exact lt_irrefl 0 hpos
    · rw [Measure.restrict_apply hUopen.measurableSet]
      have hne : (U ∩ Metric.ball x r).Nonempty :=
        mem_closure_iff.mp (closure_ball x hr.ne' ▸ hy) U hUopen hyU
      have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))) (U ∩ Metric.ball x r) :=
        (hUopen.inter Metric.isOpen_ball).measure_pos volume hne
      exact hpos.trans_le (measure_mono (inter_subset_inter_right U Metric.ball_subset_closedBall))
  rw [support_blowUpMeasure x hr.ne', hsupp]
  simpa using affineBlowUp_image_closedBall x hr 1

/-- **Zero-dimensional sharpness witness**: on `EuclideanSpace ℝ (Fin 0)`, `[Nontrivial E]` cannot
be dropped from `PaperLib.MeasureTheory.tendstoLocalFlat_iff_forall_integral_compactlySupported`.
The measures `(1 + (i + 1)⁻¹) • δ₀` converge vaguely to `δ₀`, yet fail
`MeasureTheory.TendstoLocalFlat` because every nonnegative constant function is an admissible
Preiss test function on the closed unit ball of a subsingleton space. -/
theorem exists_vague_tendsto_not_tendstoLocalFlat_finZero :
    ∃ (μs : ℕ → Measure (EuclideanSpace ℝ (Fin 0))) (ν : Measure (EuclideanSpace ℝ (Fin 0))),
      (∀ i, IsLocallyFiniteMeasure (μs i)) ∧ IsLocallyFiniteMeasure ν ∧
        (∀ f : C_c(EuclideanSpace ℝ (Fin 0), ℝ),
          Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) atTop (𝓝 (∫ x, f x ∂ν))) ∧
        ¬ TendstoLocalFlat μs ν := by
  let E := EuclideanSpace ℝ (Fin 0)
  let cs : ℕ → ℝ≥0 := fun i ↦ 1 + ((i : ℝ≥0) + 1)⁻¹
  let μs : ℕ → Measure E := fun i ↦ cs i • Measure.dirac 0
  let ν : Measure E := Measure.dirac 0
  refine ⟨μs, ν, fun _ ↦ inferInstance, inferInstance, fun f ↦ ?_, fun hflat ↦ ?_⟩
  · have hcs : Tendsto (fun i : ℕ ↦ (cs i : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      have hinv : Tendsto (fun i : ℕ ↦ ((i : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [cs] using tendsto_const_nhds.add hinv
    have hmul : Tendsto (fun i : ℕ ↦ (cs i : ℝ) * f 0) atTop (𝓝 (f 0)) := by
      have h := hcs.mul_const (f 0); rwa [one_mul] at h
    refine hmul.congr' (Eventually.of_forall fun i ↦ ?_) |>.trans ?_
    · simp [μs, integral_smul_nnreal_measure, NNReal.smul_def]
    · simp [ν]
  · obtain ⟨i, hi⟩ := ((tendstoLocalFlat_iff.mp hflat 1 zero_lt_one).eventually
      (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have hu := congrArg (fun m : Measure E ↦ m univ)
      (eq_of_preissBallFlatSeminorm_lt_top_subsingleton hi)
    simp only [μs, ν, smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one] at hu
    have h1 : cs i = 1 := ENNReal.coe_inj.mp hu
    exact (lt_add_of_pos_right (1 : ℝ≥0) (by positivity : (0 : ℝ≥0) < ((i : ℝ≥0) + 1)⁻¹)).ne' h1

end EuclideanAndSharpnessWitnesses

end PaperLib.MeasureTheory
