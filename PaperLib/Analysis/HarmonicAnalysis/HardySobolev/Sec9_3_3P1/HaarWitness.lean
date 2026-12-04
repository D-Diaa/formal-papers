/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_3_3P1.ModulatedGroup
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact

/-!
# Multiplicative Haar Measure on $\mathbb{R}_{>0}$, Witnesses, and Non-Compactness Obstruction

This module constructs concrete domain-authentic measure-theoretic witnesses for
$\mathbb{R}_{>0}$-modulated groups and establishes the fundamental non-compactness obstruction
explaining why truncation is necessary before taking traces:

1. **Canonical multiplicative Haar measure `nnrealUnitsExpHaar`** on
   $\mathbb{R}_{>0} = \mathbb{R}_{\ge 0}^\times$,
   defined as the pushforward of Lebesgue measure on $\mathbb{R}$ along `expToNNRealUnits`, with
   exact shell measure `nnrealUnitsExpHaar (G_{[1/Λ, Λ]}) = 2 log Λ` and pushforward identity to
   `TauCeti.multHaar`.
2. **Smooth compactly supported bumps and positive cutoff integrals** on $\mathbb{R}_{>0}$, giving
   strictly positive self-convolution at $1$ and strictly positive real cutoff integrals.
3. **Nontrivial compact-fiber witness** `Circle × ℝ≥0ˣ` (`circleModulatedGroup`) with nontrivial
   compact kernel $G^1 \simeq S^1$ and explicit smooth $(4, 1/4)$-cutoff.
4. **Non-compactness obstruction (`not_isHilbertSchmidt_of_commute_leftTranslation`)**: on any
   noncompact Hausdorff locally compact group $G$ with regular Haar measure $\mu$ (in particular,
   every $\mathbb{R}_{>0}$-modulated group), no nonzero bounded operator on $L^2(G, \mu)$ commuting
   with left translation is Hilbert–Schmidt or trace-class.

## Main declarations

- `MeasureTheory.instBorelSpaceNNRealUnitsLog`, `MeasureTheory.nnrealUnitsExpHaar`,
  `MeasureTheory.isMulLeftInvariant_nnrealUnitsHaar`, `MeasureTheory.isHaarMeasure_nnrealUnitsHaar`,
  `MeasureTheory.nnrealUnitsHaar_symmShell`, `MeasureTheory.integral_nnrealUnitsHaar`,
  `MeasureTheory.integrable_nnrealUnitsExpHaar_iff`,
  `MeasureTheory.map_nnrealUnitsToReal_nnrealUnitsHaar`.
- `MeasureTheory.nnrealUnitsBump`, `MeasureTheory.continuous_nnrealUnitsBump`,
  `MeasureTheory.hasCompactSupport_nnrealUnitsBump`, `MeasureTheory.integral_nnrealUnitsBump_pos`,
  `MeasureTheory.integral_mul_inv_nnrealUnitsBump_pos`,
  `MeasureTheory.integral_re_pos_of_isCutoff_nnrealUnits`,
  `MeasureTheory.integral_ne_zero_of_isCutoff_nnrealUnits`.
- `MeasureTheory.circleModulatedGroup`, `MeasureTheory.nontrivial_kernel_circleModulatedGroup`,
  `MeasureTheory.exists_isSmoothCutoff_circleModulatedGroup`.
- `MeasureTheory.exists_pairwise_disjoint_smul_isCompact`,
  `MeasureTheory.not_isHilbertSchmidt_of_commute_leftTranslation`,
  `MeasureTheory.not_mem_traceClass_of_commute_leftTranslation`,
  `MeasureTheory.ModulatedGroup.not_isHilbertSchmidt_of_commute_leftTranslation`,
  `MeasureTheory.ModulatedGroup.not_mem_traceClass_of_commute_leftTranslation`.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal ComplexInnerProductSpace InnerProduct

namespace MeasureTheory

/-! ### Canonical multiplicative Haar measure on `ℝ≥0ˣ` -/

section NNRealUnitsHaar

/-- `ℝ≥0ˣ` with Mathlib's `Units.instMeasurableSpace` (comap of `Units.val : ℝ≥0ˣ → ℝ≥0`) is a
Borel space, because `Units.val : ℝ≥0ˣ → ℝ≥0` is a topological embedding (its left inverse on the
positive locus is continuous via `exp ∘ log`). -/
instance instBorelSpaceNNRealUnitsLog : BorelSpace ℝ≥0ˣ := by
  have hind : Topology.IsInducing (Units.val : ℝ≥0ˣ → ℝ≥0) := by
    have hcomp : Topology.IsInducing nnrealUnitsToReal := by
      have hlog : Topology.IsInducing (Real.log ∘ nnrealUnitsToReal) := by
        have heq : (nnrealUnitsLogHomeomorph : ℝ≥0ˣ → ℝ) = Real.log ∘ nnrealUnitsToReal :=
          funext fun u ↦ nnrealUnitsLogHomeomorph_apply u
        rw [← heq]
        exact nnrealUnitsLogHomeomorph.isInducing
      refine ⟨le_antisymm continuous_nnrealUnitsToReal.le_induced ?_⟩
      change TopologicalSpace.induced nnrealUnitsToReal _ ≤ (inferInstance : TopologicalSpace ℝ≥0ˣ)
      rw [hlog.eq_induced]
      intro s hs
      rw [isOpen_induced_iff] at hs
      obtain ⟨U, hU, rfl⟩ := hs
      refine isOpen_induced_iff.mpr ⟨Ioi 0 ∩ Real.log ⁻¹' U, ?_, ?_⟩
      · have hlog_on : ContinuousOn Real.log (Ioi (0 : ℝ)) :=
          Real.continuousOn_log.mono fun x hx ↦ ne_of_gt hx
        exact hlog_on.isOpen_inter_preimage isOpen_Ioi hU
      · ext u
        simp [nnrealUnitsToReal_pos u]
    have hcoe : Topology.IsInducing (NNReal.toReal : ℝ≥0 → ℝ) := ⟨rfl⟩
    exact hcoe.of_comp_iff.mp hcomp
  refine ⟨?_⟩
  have hborel : borel ℝ≥0ˣ = MeasurableSpace.comap (Units.val : ℝ≥0ˣ → ℝ≥0) (borel ℝ≥0) := by
    rw [← borel_comap]
    exact congrArg (fun t ↦ @borel ℝ≥0ˣ t) hind.eq_induced
  rw [hborel, ← BorelSpace.measurable_eq (α := ℝ≥0)]
  rfl

/-- Measurable equivalence `ℝ≥0ˣ ≃ᵐ ℝ` given by the logarithmic homeomorphism. -/
private def nnrealUnitsLogMeasurableEquiv : ℝ≥0ˣ ≃ᵐ ℝ :=
  nnrealUnitsLogHomeomorph.toMeasurableEquiv

/-- The canonical multiplicative Haar measure on `ℝ≥0ˣ`, pushed forward from Lebesgue measure on
`ℝ` along `x ↦ exp x`. -/
def nnrealUnitsExpHaar : Measure ℝ≥0ˣ :=
  Measure.map nnrealUnitsLogHomeomorph.symm (volume : Measure ℝ)

/-- Definitional formula for `MeasureTheory.nnrealUnitsExpHaar`. -/
theorem nnrealUnitsExpHaar_def :
    nnrealUnitsExpHaar = Measure.map nnrealUnitsLogHomeomorph.symm (volume : Measure ℝ) := by rfl

/-- `nnrealUnitsExpHaar` is left-invariant under multiplication on `ℝ≥0ˣ`. -/
instance isMulLeftInvariant_nnrealUnitsHaar : nnrealUnitsExpHaar.IsMulLeftInvariant := by
  refine ⟨fun u ↦ ?_⟩
  have hcomp : (u * ·) ∘ (nnrealUnitsLogHomeomorph.symm : ℝ → ℝ≥0ˣ) =
      (nnrealUnitsLogHomeomorph.symm : ℝ → ℝ≥0ˣ) ∘ (Real.log (nnrealUnitsToReal u) + ·) := by
    funext x
    simp only [Function.comp_apply, nnrealUnitsLogHomeomorph_symm_apply]
    rw [expToNNRealUnits_add]
    congr 1
    simpa only [nnrealUnitsLogHomeomorph_symm_apply, nnrealUnitsLogHomeomorph_apply] using
      (nnrealUnitsLogHomeomorph.symm_apply_apply u).symm
  rw [nnrealUnitsExpHaar_def,
    Measure.map_map (continuous_const_mul u).measurable
      nnrealUnitsLogHomeomorph.symm.continuous.measurable,
    hcomp,
    ← Measure.map_map nnrealUnitsLogHomeomorph.symm.continuous.measurable
      (measurable_const_add _),
    Measure.IsAddLeftInvariant.map_add_left_eq_self]

/-- `nnrealUnitsExpHaar` is finite on compact subsets of `ℝ≥0ˣ`. -/
instance isFiniteMeasureOnCompacts_nnrealUnitsHaar :
    IsFiniteMeasureOnCompacts nnrealUnitsExpHaar := by
  refine ⟨fun K hK ↦ ?_⟩
  have hpre : nnrealUnitsLogHomeomorph.symm ⁻¹' K = nnrealUnitsLogHomeomorph '' K := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · intro hx; exact ⟨nnrealUnitsLogHomeomorph.symm x, hx, nnrealUnitsLogHomeomorph.right_inv x⟩
    · rintro ⟨u, hu, rfl⟩
      rwa [Homeomorph.symm_apply_apply]
  rw [nnrealUnitsExpHaar_def, Measure.map_apply_of_aemeasurable
    nnrealUnitsLogHomeomorph.symm.continuous.measurable.aemeasurable hK.measurableSet, hpre]
  exact (hK.image nnrealUnitsLogHomeomorph.continuous).measure_lt_top

/-- `nnrealUnitsExpHaar` assigns positive measure to every nonempty open subset of `ℝ≥0ˣ`. -/
instance isOpenPosMeasure_nnrealUnitsHaar : nnrealUnitsExpHaar.IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  rw [nnrealUnitsExpHaar_def, Measure.map_apply nnrealUnitsLogHomeomorph.symm.continuous.measurable
    hU.measurableSet]
  have hopen : IsOpen (nnrealUnitsLogHomeomorph.symm ⁻¹' U) :=
    hU.preimage nnrealUnitsLogHomeomorph.symm.continuous
  obtain ⟨u, hu⟩ := hne
  have hne' : (nnrealUnitsLogHomeomorph.symm ⁻¹' U).Nonempty :=
    ⟨nnrealUnitsLogHomeomorph u, by simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hu⟩
  exact hopen.measure_ne_zero volume hne'

/-- `nnrealUnitsExpHaar` is a Haar measure on `ℝ≥0ˣ`. -/
instance isHaarMeasure_nnrealUnitsHaar : nnrealUnitsExpHaar.IsHaarMeasure :=
  ⟨⟩

/-- `nnrealUnitsExpHaar` is $\sigma$-finite. -/
instance sigmaFinite_nnrealUnitsHaar : SigmaFinite nnrealUnitsExpHaar := by
  have : SigmaCompactSpace ℝ≥0ˣ := ModulatedGroup.nnrealUnits.sigmaCompactSpace
  infer_instance

/-- `nnrealUnitsExpHaar` is regular. -/
instance regular_nnrealUnitsHaar : nnrealUnitsExpHaar.Regular := by
  have : SecondCountableTopology ℝ≥0ˣ :=
    nnrealUnitsLogHomeomorph.isInducing.secondCountableTopology
  infer_instance

/-- Exact Haar measure of the symmetric shell `G_{[1/Λ, Λ]}` in `ℝ≥0ˣ`: for `1 ≤ Λ`,
`nnrealUnitsExpHaar (G_{[1/Λ, Λ]}) = 2 * log Λ`. -/
theorem nnrealUnitsHaar_symmShell {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    nnrealUnitsExpHaar (ModulatedGroup.nnrealUnits.symmShell Λ) =
      ENNReal.ofReal (2 * Real.log Λ) := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hpre : nnrealUnitsLogHomeomorph.symm ⁻¹' ModulatedGroup.nnrealUnits.symmShell Λ =
      Icc (-Real.log Λ) (Real.log Λ) := by
    ext x
    simp only [mem_preimage, ModulatedGroup.mem_symmShell_iff, ModulatedGroup.nnrealUnits_normReal,
      nnrealUnitsLogHomeomorph_symm_apply, nnrealUnitsToReal_expToNNRealUnits, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, (Real.le_log_iff_exp_le hΛ_pos).mpr h2⟩
      have h1' : Real.exp (-Real.log Λ) ≤ Real.exp x := by
        rwa [Real.exp_neg, Real.exp_log hΛ_pos]
      exact Real.exp_le_exp.mp h1'
    · rintro ⟨h1, h2⟩
      refine ⟨?_, (Real.le_log_iff_exp_le hΛ_pos).mp h2⟩
      have h1' := Real.exp_le_exp.mpr h1
      rwa [Real.exp_neg, Real.exp_log hΛ_pos] at h1'
  rw [nnrealUnitsExpHaar_def,
    Measure.map_apply nnrealUnitsLogHomeomorph.symm.continuous.measurable
      (ModulatedGroup.nnrealUnits.measurableSet_symmShell Λ),
    hpre, Real.volume_Icc]
  congr 1; ring

/-- Integration against `nnrealUnitsExpHaar` pulls back to Lebesgue integration on `ℝ` via `exp`. -/
theorem integral_nnrealUnitsHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0ˣ → E) :
    ∫ u, f u ∂nnrealUnitsExpHaar = ∫ x : ℝ, f (expToNNRealUnits x) := by
  have hmap : nnrealUnitsExpHaar =
      Measure.map nnrealUnitsLogMeasurableEquiv.symm (volume : Measure ℝ) := rfl
  rw [hmap, integral_map_equiv nnrealUnitsLogMeasurableEquiv.symm f]
  simp [nnrealUnitsLogMeasurableEquiv]

/-- Integrability against `nnrealUnitsExpHaar` is equivalent to Lebesgue integrability of
`x ↦ f (expToNNRealUnits x)` on `ℝ`. -/
theorem integrable_nnrealUnitsExpHaar_iff {E : Type*} [NormedAddCommGroup E] (f : ℝ≥0ˣ → E) :
    Integrable f nnrealUnitsExpHaar ↔ Integrable (fun x : ℝ ↦ f (expToNNRealUnits x)) volume := by
  have hmap : nnrealUnitsExpHaar =
      Measure.map nnrealUnitsLogMeasurableEquiv.symm (volume : Measure ℝ) := rfl
  rw [hmap, integrable_map_equiv nnrealUnitsLogMeasurableEquiv.symm f]
  simp [nnrealUnitsLogMeasurableEquiv, Function.comp_def]

/-- Pushing `nnrealUnitsExpHaar` forward along `nnrealUnitsToReal : ℝ≥0ˣ → ℝ` recovers
`TauCeti.multHaar`. -/
theorem map_nnrealUnitsToReal_nnrealUnitsHaar :
    nnrealUnitsExpHaar.map nnrealUnitsToReal = TauCeti.multHaar := by
  rw [nnrealUnitsExpHaar_def,
    Measure.map_map continuous_nnrealUnitsToReal.measurable
      nnrealUnitsLogHomeomorph.symm.continuous.measurable]
  have hcomp : nnrealUnitsToReal ∘ (nnrealUnitsLogHomeomorph.symm : ℝ → ℝ≥0ˣ) = Real.exp := by
    ext x; simp
  rw [hcomp, TauCeti.map_volume_exp]

end NNRealUnitsHaar

/-! ### Smooth compactly supported bump functions and positive cutoff integrals on `ℝ≥0ˣ` -/

section BumpWitness

/-- Smooth compactly supported symmetric bump function on `ℝ≥0ˣ` pulled back from a
`ContDiffBump (0 : ℝ)` with radii `(rIn, rOut)` along `log`. -/
def nnrealUnitsBump (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut) (u : ℝ≥0ˣ) : ℂ :=
  ((({ rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hlt } : ContDiffBump (0 : ℝ))
    (Real.log (nnrealUnitsToReal u))) : ℂ)

private abbrev realBump (rIn rOut : ℝ) (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    ContDiffBump (0 : ℝ) :=
  { rIn := rIn, rOut := rOut, rIn_pos := hrIn, rIn_lt_rOut := hlt }

/-- `nnrealUnitsBump` is continuous on `ℝ≥0ˣ`. -/
theorem continuous_nnrealUnitsBump {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    Continuous (nnrealUnitsBump rIn rOut hrIn hlt) :=
  Complex.continuous_ofReal.comp
    ((realBump rIn rOut hrIn hlt).continuous.comp
      (continuous_nnrealUnitsToReal.log nnrealUnitsToReal_ne_zero))

/-- `tsupport (nnrealUnitsBump rIn rOut)` lies inside the compact symmetric shell
`G_{[exp(-rOut), exp(rOut)]}`. -/
theorem tsupport_nnrealUnitsBump_subset {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    tsupport (nnrealUnitsBump rIn rOut hrIn hlt) ⊆
      ModulatedGroup.nnrealUnits.symmShell (Real.exp rOut) := by
  refine closure_minimal (fun u hu ↦ ?_) (ModulatedGroup.nnrealUnits.isClosed_symmShell _)
  have hne : (realBump rIn rOut hrIn hlt) (Real.log (nnrealUnitsToReal u)) ≠ 0 := by
    intro h0
    exact hu (by simp [nnrealUnitsBump, h0])
  have hmem : Real.log (nnrealUnitsToReal u) ∈ Metric.ball (0 : ℝ) rOut := by
    rw [← (realBump rIn rOut hrIn hlt).support_eq]; exact hne
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hmem
  rw [ModulatedGroup.mem_symmShell_iff, ModulatedGroup.nnrealUnits_normReal]
  constructor
  · have h1 := Real.exp_le_exp.mpr hmem.1.le
    rwa [Real.exp_neg, Real.exp_log (nnrealUnitsToReal_pos u)] at h1
  · have h2 := Real.exp_le_exp.mpr hmem.2.le
    rwa [Real.exp_log (nnrealUnitsToReal_pos u)] at h2

/-- `nnrealUnitsBump` has compact support in `ℝ≥0ˣ`. -/
theorem hasCompactSupport_nnrealUnitsBump {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    HasCompactSupport (nnrealUnitsBump rIn rOut hrIn hlt) :=
  (ModulatedGroup.nnrealUnits.isCompact_symmShell (Real.exp_pos rOut)).of_isClosed_subset
    isClosed_closure (tsupport_nnrealUnitsBump_subset hrIn hlt)

@[simp]
theorem nnrealUnitsBump_one {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    nnrealUnitsBump rIn rOut hrIn hlt 1 = 1 := by
  have hb0 : (realBump rIn rOut hrIn hlt) 0 = 1 :=
    (realBump rIn rOut hrIn hlt).one_of_mem_closedBall (Metric.mem_closedBall_self hrIn.le)
  unfold nnrealUnitsBump
  rw [nnrealUnitsToReal_one, Real.log_one]
  exact_mod_cast hb0

/-- `nnrealUnitsBump` is multiplicatively symmetric (`f u⁻¹ = f u`). -/
theorem nnrealUnitsBump_inv {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (u : ℝ≥0ˣ) :
    nnrealUnitsBump rIn rOut hrIn hlt u⁻¹ = nnrealUnitsBump rIn rOut hrIn hlt u := by
  simp only [nnrealUnitsBump, nnrealUnitsToReal_inv, Real.log_inv]
  congr 1
  exact (realBump rIn rOut hrIn hlt).neg _

/-- `nnrealUnitsBump` has nonnegative real part everywhere. -/
theorem nnrealUnitsBump_re_nonneg {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (u : ℝ≥0ˣ) :
    0 ≤ (nnrealUnitsBump rIn rOut hrIn hlt u).re := by
  simp only [nnrealUnitsBump, Complex.ofReal_re]
  exact (realBump rIn rOut hrIn hlt).nonneg

/-- `nnrealUnitsBump` is real-valued everywhere. -/
theorem nnrealUnitsBump_im_eq_zero {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) (u : ℝ≥0ˣ) :
    (nnrealUnitsBump rIn rOut hrIn hlt u).im = 0 := by
  simp [nnrealUnitsBump]

/-- `nnrealUnitsBump` is uniformly bounded by `1`. -/
theorem norm_nnrealUnitsBump_le_one {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut)
    (u : ℝ≥0ˣ) : ‖nnrealUnitsBump rIn rOut hrIn hlt u‖ ≤ 1 := by
  simp only [nnrealUnitsBump, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (realBump rIn rOut hrIn hlt).nonneg]
  exact (realBump rIn rOut hrIn hlt).le_one

/-- The real part of the Haar integral of `nnrealUnitsBump` is strictly positive (at least
`2 * rIn`). -/
theorem integral_nnrealUnitsBump_pos {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    0 < (∫ u, nnrealUnitsBump rIn rOut hrIn hlt u ∂nnrealUnitsExpHaar).re := by
  rw [integral_nnrealUnitsHaar]
  have hcomp : (fun x : ℝ ↦ nnrealUnitsBump rIn rOut hrIn hlt (expToNNRealUnits x)) =
      fun x : ℝ ↦ (((realBump rIn rOut hrIn hlt) x : ℝ) : ℂ) := by
    ext x; simp [nnrealUnitsBump, realBump]
  rw [hcomp, _root_.integral_complex_ofReal, Complex.ofReal_re]
  have hint_b : Integrable (fun x : ℝ ↦ (realBump rIn rOut hrIn hlt) x) volume :=
    (realBump rIn rOut hrIn hlt).continuous.integrable_of_hasCompactSupport
      (realBump rIn rOut hrIn hlt).hasCompactSupport
  have hvol_ne : volume (Icc (-rIn) rIn) ≠ ⊤ := by simp [Real.volume_Icc]
  have hint_ind : Integrable ((Icc (-rIn) rIn).indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (integrableOn_const hvol_ne).integrable_indicator measurableSet_Icc
  have hmono : ∫ x : ℝ, (Icc (-rIn) rIn).indicator (fun _ ↦ (1 : ℝ)) x ≤
      ∫ x : ℝ, (realBump rIn rOut hrIn hlt) x := by
    refine integral_mono hint_ind hint_b fun x ↦ ?_
    by_cases hx : x ∈ Icc (-rIn) rIn
    · rw [Set.indicator_of_mem hx]
      have hball : x ∈ Metric.closedBall (0 : ℝ) rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact hx
      rw [(realBump rIn rOut hrIn hlt).one_of_mem_closedBall hball]
    · rw [Set.indicator_of_notMem hx]
      exact (realBump rIn rOut hrIn hlt).nonneg
  have hind_val : ∫ x : ℝ, (Icc (-rIn) rIn).indicator (fun _ ↦ (1 : ℝ)) x = 2 * rIn := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith

/-- The self-convolution of `nnrealUnitsBump` at `1` has strictly positive real part. -/
theorem integral_mul_inv_nnrealUnitsBump_pos {rIn rOut : ℝ} (hrIn : 0 < rIn) (hlt : rIn < rOut) :
    0 < (∫ u, nnrealUnitsBump rIn rOut hrIn hlt u *
        nnrealUnitsBump rIn rOut hrIn hlt u⁻¹ ∂nnrealUnitsExpHaar).re := by
  rw [integral_nnrealUnitsHaar]
  have hcomp : (fun x : ℝ ↦ nnrealUnitsBump rIn rOut hrIn hlt (expToNNRealUnits x) *
        nnrealUnitsBump rIn rOut hrIn hlt (expToNNRealUnits x)⁻¹) =
      fun x : ℝ ↦ ((((realBump rIn rOut hrIn hlt) x) ^ 2 : ℝ) : ℂ) := by
    ext x
    rw [nnrealUnitsBump_inv hrIn hlt]
    simp only [nnrealUnitsBump, realBump, nnrealUnitsToReal_expToNNRealUnits, Real.log_exp, sq,
      Complex.ofReal_mul]
  rw [hcomp, _root_.integral_complex_ofReal, Complex.ofReal_re]
  have hsq_cont : Continuous fun x : ℝ ↦ ((realBump rIn rOut hrIn hlt) x) ^ 2 :=
    (realBump rIn rOut hrIn hlt).continuous.pow 2
  have hsq_supp : HasCompactSupport fun x : ℝ ↦ ((realBump rIn rOut hrIn hlt) x) ^ 2 := by
    have hmul : HasCompactSupport fun x : ℝ ↦
        (realBump rIn rOut hrIn hlt) x * (realBump rIn rOut hrIn hlt) x :=
      (realBump rIn rOut hrIn hlt).hasCompactSupport.mul_right
    simpa [sq] using hmul
  have hint_sq : Integrable (fun x : ℝ ↦ ((realBump rIn rOut hrIn hlt) x) ^ 2) volume :=
    hsq_cont.integrable_of_hasCompactSupport hsq_supp
  have hvol_ne : volume (Icc (-rIn) rIn) ≠ ⊤ := by simp [Real.volume_Icc]
  have hint_ind : Integrable ((Icc (-rIn) rIn).indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (integrableOn_const hvol_ne).integrable_indicator measurableSet_Icc
  have hmono : ∫ x : ℝ, (Icc (-rIn) rIn).indicator (fun _ ↦ (1 : ℝ)) x ≤
      ∫ x : ℝ, ((realBump rIn rOut hrIn hlt) x) ^ 2 := by
    refine integral_mono hint_ind hint_sq fun x ↦ ?_
    by_cases hx : x ∈ Icc (-rIn) rIn
    · rw [Set.indicator_of_mem hx]
      have hball : x ∈ Metric.closedBall (0 : ℝ) rIn := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        exact hx
      rw [(realBump rIn rOut hrIn hlt).one_of_mem_closedBall hball, one_pow]
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg _
  have hind_val : ∫ x : ℝ, (Icc (-rIn) rIn).indicator (fun _ ↦ (1 : ℝ)) x = 2 * rIn := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith

/-- Any `(Λ, ε)`-cutoff on `ℝ≥0ˣ` with `1 < Λ`, `0 < ε`, and `Λ⁻¹ + ε < Λ - ε` has strictly
positive real Haar integral. -/
theorem integral_re_pos_of_isCutoff_nnrealUnits {Λ ε : ℝ} (hΛ : 1 < Λ) (hε : 0 < ε)
    (hgap : Λ⁻¹ + ε < Λ - ε) {ρ : ℝ≥0ˣ → ℂ} (hρ : ModulatedGroup.nnrealUnits.IsCutoff Λ ε ρ) :
    0 < (∫ u, ρ u ∂nnrealUnitsExpHaar).re := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hlo_pos : 0 < Λ⁻¹ + ε := by positivity
  have hhi_pos : 0 < Λ - ε := hlo_pos.trans hgap
  have hρ_int : Integrable ρ nnrealUnitsExpHaar := hρ.integrable nnrealUnitsExpHaar hΛ_pos
  have hρ_re : Integrable (fun u ↦ (ρ u).re) nnrealUnitsExpHaar :=
    Complex.reCLM.integrable_comp hρ_int
  have hre_eq : (∫ u, ρ u ∂nnrealUnitsExpHaar).re = ∫ u, (ρ u).re ∂nnrealUnitsExpHaar := by
    exact (Complex.reCLM.integral_comp_comm hρ_int).symm
  rw [hre_eq]
  set S : Set ℝ≥0ˣ := ModulatedGroup.nnrealUnits.shell (Icc (Λ⁻¹ + ε) (Λ - ε))
  have hS_meas : MeasurableSet S := ModulatedGroup.nnrealUnits.measurableSet_shell measurableSet_Icc
  have hS_comp : IsCompact S :=
    ModulatedGroup.nnrealUnits.isCompact_shell isCompact_Icc fun _ ht ↦ hlo_pos.trans_le ht.1
  have hint_ind : Integrable (S.indicator fun _ : ℝ≥0ˣ ↦ (1 : ℝ)) nnrealUnitsExpHaar :=
    (integrableOn_const hS_comp.measure_lt_top.ne).integrable_indicator hS_meas
  have hmono : ∫ u, S.indicator (fun _ : ℝ≥0ˣ ↦ (1 : ℝ)) u ∂nnrealUnitsExpHaar ≤
      ∫ u, (ρ u).re ∂nnrealUnitsExpHaar := by
    refine integral_mono hint_ind hρ_re fun u ↦ ?_
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu, hρ.eq_one_on_inner hu, Complex.one_re]
    · rw [Set.indicator_of_notMem hu]
      exact hρ.re_nonneg u
  have hind_pos : 0 < ∫ u, S.indicator (fun _ : ℝ≥0ˣ ↦ (1 : ℝ)) u ∂nnrealUnitsExpHaar := by
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hpre : nnrealUnitsLogHomeomorph.symm ⁻¹' S =
        Icc (Real.log (Λ⁻¹ + ε)) (Real.log (Λ - ε)) := by
      ext x
      simp only [S, mem_preimage, ModulatedGroup.mem_shell_iff, ModulatedGroup.nnrealUnits_normReal,
        nnrealUnitsLogHomeomorph_symm_apply, nnrealUnitsToReal_expToNNRealUnits, mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(Real.log_le_iff_le_exp hlo_pos).mpr h1,
          (Real.le_log_iff_exp_le hhi_pos).mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(Real.log_le_iff_le_exp hlo_pos).mp h1,
          (Real.le_log_iff_exp_le hhi_pos).mp h2⟩⟩
    rw [nnrealUnitsExpHaar_def,
      Measure.map_apply nnrealUnitsLogHomeomorph.symm.continuous.measurable hS_meas,
      hpre, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.log_le_log hlo_pos hgap.le))]
    exact sub_pos.mpr (Real.log_lt_log hlo_pos hgap)
  exact hind_pos.trans_le hmono

/-- Any `(Λ, ε)`-cutoff on `ℝ≥0ˣ` has real Haar integral (`im = 0`). -/
theorem integral_im_eq_zero_of_isCutoff_nnrealUnits {Λ ε : ℝ} (hΛ : 0 < Λ)
    {ρ : ℝ≥0ˣ → ℂ} (hρ : ModulatedGroup.nnrealUnits.IsCutoff Λ ε ρ) :
    (∫ u, ρ u ∂nnrealUnitsExpHaar).im = 0 := by
  have hρ_int : Integrable ρ nnrealUnitsExpHaar := hρ.integrable nnrealUnitsExpHaar hΛ
  have him : (∫ u, ρ u ∂nnrealUnitsExpHaar).im = ∫ u, (ρ u).im ∂nnrealUnitsExpHaar :=
    (Complex.imCLM.integral_comp_comm hρ_int).symm
  rw [him]
  simp_rw [hρ.im_eq_zero]
  simp

/-- Any `(Λ, ε)`-cutoff on `ℝ≥0ˣ` with `1 < Λ`, `0 < ε`, and `Λ⁻¹ + ε < Λ - ε` has nonzero Haar
integral. -/
theorem integral_ne_zero_of_isCutoff_nnrealUnits {Λ ε : ℝ} (hΛ : 1 < Λ) (hε : 0 < ε)
    (hgap : Λ⁻¹ + ε < Λ - ε) {ρ : ℝ≥0ˣ → ℂ} (hρ : ModulatedGroup.nnrealUnits.IsCutoff Λ ε ρ) :
    ∫ u, ρ u ∂nnrealUnitsExpHaar ≠ 0 := by
  intro h0
  have hpos := integral_re_pos_of_isCutoff_nnrealUnits hΛ hε hgap hρ
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

end BumpWitness

/-! ### Nontrivial compact-fiber witness `Circle × ℝ≥0ˣ` -/

section CircleWitness

/-- The $\mathbb{R}_{>0}$-modulated group `Circle × ℝ≥0ˣ` with compact fiber `S¹ = Circle`. -/
def circleModulatedGroup : ModulatedGroup (Circle × ℝ≥0ˣ) :=
  ModulatedGroup.prodCompact Circle

/-- The compact kernel of `circleModulatedGroup` is nontrivial (isomorphic to `S¹`). -/
theorem nontrivial_kernel_circleModulatedGroup : Nontrivial circleModulatedGroup.kernel := by
  have : Nontrivial Circle := ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩
  exact ModulatedGroup.nontrivial_kernel_prodCompact Circle

/-- Existence of a smooth `(4, 1/4)`-cutoff on `Circle × ℝ≥0ˣ`. -/
theorem exists_isSmoothCutoff_circleModulatedGroup :
    ∃ ρ : Circle × ℝ≥0ˣ → ℂ, circleModulatedGroup.IsSmoothCutoff 4 (1 / 4) ρ :=
  circleModulatedGroup.exists_isSmoothCutoff (by norm_num) (by norm_num) (by norm_num)

end CircleWitness

/-! ### Non-compactness obstruction to Hilbert–Schmidt and trace-class convolution operators -/

section NoncompactObstruction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

omit [LocallyCompactSpace G] [T2Space G] in
/-- In a noncompact locally compact group `G`, any compact subset `K` admits a sequence of left
translates `g_n • K` that are pairwise disjoint. -/
theorem exists_pairwise_disjoint_smul_isCompact [NoncompactSpace G] {K : Set G} (hK : IsCompact K) :
    ∃ g : ℕ → G, Pairwise fun m n ↦
      Disjoint ((fun x ↦ g m * x) '' K) ((fun x ↦ g n * x) '' K) := by
  classical
  have hstep : ∀ (n : ℕ) (xs : Fin n → G), ∃ y : G,
      ∀ i : Fin n, Disjoint ((fun x ↦ xs i * x) '' K) ((fun x ↦ y * x) '' K) := by
    intro n xs
    let F : Set G := ⋃ i : Fin n, (fun p : G × G ↦ xs i * p.1 * p.2⁻¹) '' (K ×ˢ K)
    have hF_comp : IsCompact F := isCompact_iUnion fun i ↦
      (hK.prod hK).image (((continuous_const.mul continuous_fst).mul continuous_snd.inv))
    have hF_ne_univ : F ≠ univ := fun h ↦
      not_compactSpace_iff.mpr inferInstance (isCompact_univ_iff.mp (h ▸ hF_comp))
    obtain ⟨y, hy⟩ : ∃ y : G, y ∉ F := by
      by_contra hall
      push Not at hall
      exact hF_ne_univ (eq_univ_of_forall hall)
    refine ⟨y, fun i ↦ Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, heq⟩
    apply hy
    refine mem_iUnion.mpr ⟨i, (k₁, k₂), ⟨hk₁, hk₂⟩, ?_⟩
    have heq' : y * k₂ = xs i * k₁ := heq
    calc xs i * k₁ * k₂⁻¹ = y * k₂ * k₂⁻¹ := by rw [← heq']
      _ = y := mul_inv_cancel_right y k₂
  let next : (n : ℕ) → (Fin n → G) → G := fun n xs ↦ (hstep n xs).choose
  let seq : (n : ℕ) → Fin n → G := Nat.rec (fun i ↦ i.elim0)
    (fun n prev ↦ Fin.snoc (α := fun _ ↦ G) prev (next n prev))
  have hseq_init : ∀ (n : ℕ) (i : Fin n), seq (n + 1) i.castSucc = seq n i := fun n i ↦ by
    change Fin.snoc (α := fun _ ↦ G) (seq n) (next n (seq n)) i.castSucc = seq n i
    exact Fin.snoc_castSucc (α := fun _ ↦ G) (next n (seq n)) (seq n) i
  have hseq_last : ∀ n : ℕ, seq (n + 1) (Fin.last n) = next n (seq n) := fun n ↦ by
    change Fin.snoc (α := fun _ ↦ G) (seq n) (next n (seq n)) (Fin.last n) = next n (seq n)
    exact Fin.snoc_last (α := fun _ ↦ G) (next n (seq n)) (seq n)
  have hseq_agree : ∀ {m n : ℕ} (hmn : m ≤ n) (i : Fin m),
      seq n (Fin.castLE hmn i) = seq m i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; rfl
    | @step k hmk ih =>
      intro i
      have hcast : Fin.castLE (Nat.le_succ_of_le hmk) i = (Fin.castLE hmk i).castSucc := rfl
      rw [hcast, hseq_init, ih]
  let g : ℕ → G := fun n ↦ seq (n + 1) (Fin.last n)
  have hg_lt : ∀ {m n : ℕ} (hmn : m < n), g m = seq n ⟨m, hmn⟩ := fun {m n} hmn ↦ by
    have h := hseq_agree (Nat.succ_le_of_lt hmn) (Fin.last m)
    exact h.symm
  refine ⟨g, fun m n hmn ↦ ?_⟩
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · rw [hg_lt hlt]
    change Disjoint ((fun x ↦ seq n ⟨m, hlt⟩ * x) '' K)
      ((fun x ↦ seq (n + 1) (Fin.last n) * x) '' K)
    rw [hseq_last]
    exact (hstep n (seq n)).choose_spec ⟨m, hlt⟩
  · rw [hg_lt hgt]
    change Disjoint ((fun x ↦ seq (m + 1) (Fin.last m) * x) '' K)
      ((fun x ↦ seq m ⟨n, hgt⟩ * x) '' K)
    rw [hseq_last]
    exact ((hstep m (seq m)).choose_spec ⟨n, hgt⟩).symm

omit [T2Space G] in
/-- **Non-compactness obstruction**: on any noncompact Hausdorff locally compact group `G` with a
regular Haar measure `μ`, no nonzero bounded operator `T : L²(G, μ) →L[ℂ] L²(G, μ)` commuting with
left translation is Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_of_commute_leftTranslation [NoncompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT_ne : T ≠ 0)
    (hcomm : ∀ g : G,
      T ∘L (Lp.leftTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap =
        (Lp.leftTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap ∘L T) :
    ¬ T.IsHilbertSchmidt := by
  intro hHS
  -- Step 1: Pick a compactly supported continuous function `f` with `T (toLp f) ≠ 0`.
  have hex_cc : ∃ (f : G → ℂ) (hf : MemLp f 2 μ), HasCompactSupport f ∧ T (hf.toLp f) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hdense := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := μ) (p := 2)
      ENNReal.ofNat_ne_top
    have hT0 : T = 0 := by
      ext1 u
      have hzero_on : ∀ v ∈ {v : Lp ℂ 2 μ | ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
          v =ᵐ[μ] f}, T v = 0 := by
        rintro v ⟨f, hfc, hfs, hvf⟩
        have hf_mem : MemLp f 2 μ := hfc.memLp_of_hasCompactSupport hfs
        have hv_eq : v = hf_mem.toLp f := Lp.ext (hvf.trans hf_mem.coeFn_toLp.symm)
        rw [hv_eq]
        exact hall f hf_mem hfs
      exact congrFun (Continuous.ext_on hdense T.continuous continuous_const
        fun v hv ↦ hzero_on v hv) u
    exact hT_ne hT0
  obtain ⟨f, hf_mem, hfs, hTf_ne⟩ := hex_cc
  set u0 : Lp ℂ 2 μ := hf_mem.toLp f
  have hu0_ne : u0 ≠ 0 := fun h ↦ hTf_ne (by rw [h, map_zero])
  have hu0_norm_pos : 0 < ‖u0‖ := norm_pos_iff.mpr hu0_ne
  set v : Lp ℂ 2 μ := ((‖u0‖⁻¹ : ℝ) : ℂ) • u0
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u0)),
      inv_mul_cancel₀ hu0_norm_pos.ne']
  have hTv_pos : 0 < ‖T v‖ := by
    rw [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u0))]
    exact mul_pos (inv_pos.mpr hu0_norm_pos) (norm_pos_iff.mpr hTf_ne)
  have hv_supp : ∀ᵐ x ∂μ, x ∉ tsupport f → v x = 0 := by
    filter_upwards [Lp.coeFn_smul ((‖u0‖⁻¹ : ℝ) : ℂ) u0, hf_mem.coeFn_toLp] with x h1 h2 hx
    rw [h1, Pi.smul_apply, h2, image_eq_zero_of_notMem_tsupport hx, smul_zero]
  -- Step 2: Build an infinite orthonormal sequence `e n = L_{g n} v` of disjointly supported
  -- translates.
  obtain ⟨g, hg_disj⟩ := exists_pairwise_disjoint_smul_isCompact hfs
  let e : ℕ → Lp ℂ 2 μ := fun n ↦ Lp.leftTranslation μ 2 ℂ (g n) v
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro m n
    by_cases hmn : m = n
    · subst hmn
      simp only [↓reduceIte, e, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, hv_norm]
      simp
    · rw [ite_eq_right fun h ↦ absurd h hmn, L2.inner_def]
      have hzero : (fun x ↦ ⟪e m x, e n x⟫) =ᵐ[μ] fun _ ↦ (0 : ℂ) := by
        have hm := (measurePreserving_mul_left μ (g m)⁻¹).quasiMeasurePreserving.ae hv_supp
        have hn := (measurePreserving_mul_left μ (g n)⁻¹).quasiMeasurePreserving.ae hv_supp
        filter_upwards [Lp.coeFn_leftTranslation (𝕜 := ℂ) (g m) v,
          Lp.coeFn_leftTranslation (𝕜 := ℂ) (g n) v, hm, hn] with x h1 h2 h3 h4
        rw [h1, h2]
        by_cases hxm : (g m)⁻¹ * x ∈ tsupport f
        · have hxn : (g n)⁻¹ * x ∉ tsupport f := by
            intro hmem
            have h1' : x ∈ (fun y ↦ g m * y) '' tsupport f :=
              ⟨(g m)⁻¹ * x, hxm, mul_inv_cancel_left _ _⟩
            have h2' : x ∈ (fun y ↦ g n * y) '' tsupport f :=
              ⟨(g n)⁻¹ * x, hmem, mul_inv_cancel_left _ _⟩
            exact Set.disjoint_left.mp (hg_disj hmn) h1' h2'
          rw [h4 hxn, inner_zero_right]
        · rw [h3 hxm, inner_zero_left]
      rw [integral_congr_ae hzero, integral_zero]
  -- Step 3: Every `e n` has `‖T (e n)‖ = ‖T v‖ > 0`.
  have hTe_norm : ∀ n : ℕ, ‖T (e n)‖ = ‖T v‖ := fun n ↦ by
    have hc := DFunLike.congr_fun (hcomm (g n)) v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] at hc
    change ‖T (Lp.leftTranslation μ 2 ℂ (g n) v)‖ = ‖T v‖
    rw [hc, LinearIsometryEquiv.norm_map]
  -- Step 4: Parseval on a Hilbert basis `b` + Bessel on `e` gives `N * ‖T v‖^2 ≤ ‖T†‖_HS^2`.
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  have hAdj_HS : (ContinuousLinearMap.adjoint T).IsHilbertSchmidt := hHS.adjoint
  have hAdj_sum : Summable fun i : ι ↦ ‖ContinuousLinearMap.adjoint T (b i)‖ ^ 2 :=
    hAdj_HS.summable_norm_sq_apply b
  have hbound_N : ∀ N : ℕ, (N : ℝ) * ‖T v‖ ^ 2 ≤
      ∑' i : ι, ‖ContinuousLinearMap.adjoint T (b i)‖ ^ 2 := by
    intro N
    have hparseval : ∀ k : ℕ, ‖T (e k)‖ ^ 2 =
        ∑' i : ι, ‖⟪ContinuousLinearMap.adjoint T (b i), e k⟫‖ ^ 2 := fun k ↦ by
      have hp : ∑' i : ι, ‖⟪b i, T (e k)⟫‖ ^ 2 = ‖T (e k)‖ ^ 2 := by
        have hsum := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (b.repr (T (e k)))).tsum_eq
        simpa [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map] using hsum
      rw [← hp]
      refine tsum_congr fun i ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
    have hsumm_k : ∀ k : ℕ, Summable fun i : ι ↦
        ‖⟪ContinuousLinearMap.adjoint T (b i), e k⟫‖ ^ 2 := fun k ↦ by
      refine hAdj_sum.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ ?_
      have hcs : ‖⟪ContinuousLinearMap.adjoint T (b i), e k⟫‖ ≤
          ‖ContinuousLinearMap.adjoint T (b i)‖ := by
        have h := norm_inner_le_norm (𝕜 := ℂ) (ContinuousLinearMap.adjoint T (b i)) (e k)
        rwa [he_ortho.1 k, mul_one] at h
      exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
    have hsum_eq : (N : ℝ) * ‖T v‖ ^ 2 =
        ∑' i : ι, ∑ k ∈ Finset.range N, ‖⟪ContinuousLinearMap.adjoint T (b i), e k⟫‖ ^ 2 := by
      calc (N : ℝ) * ‖T v‖ ^ 2
          = ∑ k ∈ Finset.range N, ‖T (e k)‖ ^ 2 := by simp [hTe_norm]
        _ = ∑ k ∈ Finset.range N, ∑' i : ι, ‖⟪ContinuousLinearMap.adjoint T (b i), e k⟫‖ ^ 2 :=
            Finset.sum_congr rfl fun k _ ↦ hparseval k
        _ = ∑' i : ι, ∑ k ∈ Finset.range N, ‖⟪ContinuousLinearMap.adjoint T (b i), e k⟫‖ ^ 2 :=
            (Summable.tsum_finsetSum fun k _ ↦ hsumm_k k).symm
    rw [hsum_eq]
    have hsumm_fin : Summable fun i : ι ↦
        ∑ k ∈ Finset.range N, ‖⟪ContinuousLinearMap.adjoint T (b i), e k⟫‖ ^ 2 :=
      summable_sum fun k _ ↦ hsumm_k k
    refine hsumm_fin.tsum_le_tsum (fun i ↦ ?_) hAdj_sum
    have hbessel := he_ortho.sum_inner_products_le (s := Finset.range N)
      (ContinuousLinearMap.adjoint T (b i))
    refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans_le hbessel
    rw [norm_inner_symm]
  -- Step 5: Pick `N` exceeding `(∑' i, ‖T† (b i)‖^2) / ‖T v‖^2`.
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((∑' i : ι, ‖ContinuousLinearMap.adjoint T (b i)‖ ^ 2) / ‖T v‖ ^ 2)
  have hlt : ∑' i : ι, ‖ContinuousLinearMap.adjoint T (b i)‖ ^ 2 < (N : ℝ) * ‖T v‖ ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hTv_pos)).mp hN
  exact not_lt_of_ge (hbound_N N) hlt

omit [T2Space G] in
/-- **Non-compactness trace-class obstruction**: no nonzero left-translation-commuting operator on
`L²(G, μ)` of a noncompact locally compact group is trace-class. -/
theorem not_mem_traceClass_of_commute_leftTranslation [NoncompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT_ne : T ≠ 0)
    (hcomm : ∀ g : G,
      T ∘L (Lp.leftTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap =
        (Lp.leftTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap ∘L T) :
    T ∉ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule := by
  intro hTC
  obtain ⟨S₁, S₂, hS₁, _, hfac, -, -, -⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hTC
  have hHS : T.IsHilbertSchmidt := hfac ▸ hS₁.comp_left (ContinuousLinearMap.adjoint S₂)
  exact not_isHilbertSchmidt_of_commute_leftTranslation μ hT_ne hcomm hHS

/-- Modulated-group specialization: no nonzero left-translation-commuting operator on `L²(G, μ)` is
Hilbert–Schmidt (using `M.noncompactSpace`). -/
theorem ModulatedGroup.not_isHilbertSchmidt_of_commute_leftTranslation
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] (M : ModulatedGroup H)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [μ.Regular]
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT_ne : T ≠ 0)
    (hcomm : ∀ g : H,
      T ∘L (Lp.leftTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap =
        (Lp.leftTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap ∘L T) :
    ¬ T.IsHilbertSchmidt := by
  have : NoncompactSpace H := M.noncompactSpace
  exact MeasureTheory.not_isHilbertSchmidt_of_commute_leftTranslation μ hT_ne hcomm

/-- Modulated-group specialization: no nonzero left-translation-commuting operator on `L²(G, μ)` is
trace-class (using `M.noncompactSpace`). -/
theorem ModulatedGroup.not_mem_traceClass_of_commute_leftTranslation
    {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [T2Space H] (M : ModulatedGroup H)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [μ.Regular]
    {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hT_ne : T ≠ 0)
    (hcomm : ∀ g : H,
      T ∘L (Lp.leftTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap =
        (Lp.leftTranslation μ 2 ℂ g).toLinearIsometry.toContinuousLinearMap ∘L T) :
    T ∉ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (Lp ℂ 2 μ) (Lp ℂ 2 μ)).finiteSubmodule := by
  have : NoncompactSpace H := M.noncompactSpace
  exact MeasureTheory.not_mem_traceClass_of_commute_leftTranslation μ hT_ne hcomm

end NoncompactObstruction

end MeasureTheory
