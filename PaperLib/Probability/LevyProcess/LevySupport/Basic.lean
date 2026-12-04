module

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.LevyKhintchine

import PaperLib.Analysis.Distribution.SchwartzSpace.FourierContourShift
import PaperLib.Probability.SkorokhodSpace.HalfLine
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.Distribution.Constancy.Line
import TauCeti.Analysis.Distribution.Support

/-!
# Càdlàg Half-Line Distributions, Temperedness, and Pruitt Growth Index

This module develops three foundational ingredients for the distributional support theory of real
Lévy processes:

1. **Half-line distributions of càdlàg paths**
   (`PaperLib.ProbabilityTheory.cadlagHalfLineDistribution`):
   every path `f : ℝ → ℝ` that is càdlàg on `[0, ∞)` is locally integrable when extended by `0` on
   `(-∞, 0)`, yielding a distribution in `𝓓'((⊤ : Opens ℝ), ℝ)` supported in `[0, ∞)`.
2. **Temperedness and derivative invariance**
   (`PaperLib.ProbabilityTheory.IsTemperedDistribution`):
   characterization of classical distributions on `ℝ` extending continuously to real Schwartz space
   `𝓢(ℝ, ℝ)` (`isTemperedDistribution_iff_exists_schwartz_clm`,
   `isTemperedDistribution_iff_seminorm_bound`), polynomial-growth sufficiency
   (`isTemperedDistribution_of_locallyIntegrable_poly_bound`), and invariance under distributional
   differentiation (`isTemperedDistribution_lineDerivOp_iff`).
3. **Pruitt's growth function and upper growth index**
   (`PaperLib.ProbabilityTheory.pruittGrowthFunction`,
   `PaperLib.ProbabilityTheory.pruittUpperIndex`): the Pruitt concentration functional and upper
   growth index `β̄ ∈ [0, ∞]`, together with logarithmic lower-bound vanishing
   (`pruittUpperIndex_eq_zero_of_log_lower_bound`,
   `pruittUpperIndex_eq_zero_of_tail_log_lower_bound`).

## Main definitions

* `PaperLib.ProbabilityTheory.cadlagHalfLineDistribution`,
  `PaperLib.ProbabilityTheory.IsTemperedDistribution`,
  `PaperLib.ProbabilityTheory.pruittGrowthFunction`,
  `PaperLib.ProbabilityTheory.pruittUpperIndex`.

## Main results

* `PaperLib.ProbabilityTheory.locallyIntegrable_zero_ite_of_isCadlag`,
  `PaperLib.ProbabilityTheory.cadlagHalfLineDistribution_apply`,
  `PaperLib.ProbabilityTheory.dsupport_cadlagHalfLineDistribution_subset_Ici`,
  `PaperLib.ProbabilityTheory.cadlagHalfLineDistribution_add`,
  `PaperLib.ProbabilityTheory.cadlagHalfLineDistribution_smul`.
* `PaperLib.ProbabilityTheory.isTemperedDistribution_iff_exists_schwartz_clm`,
  `PaperLib.ProbabilityTheory.isTemperedDistribution_iff_seminorm_bound`,
  `PaperLib.ProbabilityTheory.isTemperedDistribution_of_locallyIntegrable_poly_bound`,
  `PaperLib.ProbabilityTheory.isTemperedDistribution_cadlagHalfLineDistribution_of_poly_bound`,
  `PaperLib.ProbabilityTheory.isTemperedDistribution_lineDerivOp_iff`.
* `PaperLib.ProbabilityTheory.pruittUpperIndex_eq_zero_of_log_lower_bound`,
  `PaperLib.ProbabilityTheory.pruittUpperIndex_eq_zero_of_tail_log_lower_bound`.

## References

* R. C. Dalang and T. Humeau, *Lévy processes and Lévy white noise as tempered distributions*,
  Ann. Probab. **45** (2017), 4389–4418, DOI: `10.1214/16-AOP1168`.
* W. E. Pruitt, *The growth of random walks and Lévy processes*,
  Ann. Probab. **9** (1981), 948–956, DOI: `10.1214/aop/1176994266`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv NNReal ProbabilityTheory SchwartzMap Topology

namespace PaperLib.ProbabilityTheory

/-! ### Part 1: Half-line distributions of càdlàg paths -/

section CadlagHalfLine

/-- Classical distribution on `ℝ` induced by a path `f : ℝ → ℝ` extended by `0` on `(-∞, 0)`. -/
def cadlagHalfLineDistribution (f : ℝ → ℝ) : 𝓓'((⊤ : Opens ℝ), ℝ) :=
  Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ if 0 ≤ t then f t else 0) volume ⊤

/-- Defining equation for `PaperLib.ProbabilityTheory.cadlagHalfLineDistribution`. -/
theorem cadlagHalfLineDistribution_def (f : ℝ → ℝ) :
    cadlagHalfLineDistribution f =
      Distribution.ofFun (⊤ : Opens ℝ) (fun t ↦ if 0 ≤ t then f t else 0) volume ⊤ := by rfl

/-- Any path `f : ℝ → ℝ` that is càdlàg on `[0, ∞)` is locally integrable on `ℝ` when extended by
`0` on `(-∞, 0)`. -/
theorem locallyIntegrable_zero_ite_of_isCadlag {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) :
    LocallyIntegrable (fun t : ℝ ↦ if 0 ≤ t then f t else 0) volume := by
  have hsm : StronglyMeasurable (fun t : ℝ≥0 ↦ f (t : ℝ)) :=
    stronglyMeasurable_of_isRightContinuous hf.isRightContinuous
  have hg_eq : (fun t : ℝ ↦ if 0 ≤ t then f t else 0) =
      (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ f ((Real.toNNReal t : ℝ≥0) : ℝ)) := by
    ext t
    by_cases ht : 0 ≤ t
    · simp [ht]
    · simp [ht]
  have hgm : StronglyMeasurable (fun t : ℝ ↦ if 0 ≤ t then f t else 0) := by
    rw [hg_eq]
    exact (hsm.comp_measurable continuous_real_toNNReal.measurable).indicator measurableSet_Ici
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  let R₀ : ℝ≥0 := ⟨max R 0, le_max_right R 0⟩
  obtain ⟨C, hC⟩ := (isBounded_image_Iic_of_isCadlag hf R₀).exists_norm_le
  let C₀ : ℝ := max C 0
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  refine Integrable.of_bound hgm.aestronglyMeasurable.restrict C₀ ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
  by_cases ht0 : 0 ≤ t
  · have htR : (⟨t, ht0⟩ : ℝ≥0) ≤ R₀ := by
      have hdist : |t| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR ht
      change t ≤ max R 0
      exact (le_abs_self t).trans (hdist.trans (le_max_left R 0))
    simpa [ht0, C₀] using (hC (f t) ⟨⟨t, ht0⟩, htR, rfl⟩).trans (le_max_left C 0)
  · simp [ht0, C₀, le_max_right C 0]

/-- Pairing `cadlagHalfLineDistribution f` with a real test function `φ` integrates `f * φ` over
`(0, ∞)`. -/
@[simp, grind =]
theorem cadlagHalfLineDistribution_apply {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    cadlagHalfLineDistribution f φ = ∫ t in Ioi (0 : ℝ), f t * φ t := by
  have hloc := (locallyIntegrable_zero_ite_of_isCadlag hf).locallyIntegrableOn (⊤ : Opens ℝ)
  rw [cadlagHalfLineDistribution_def, Distribution.ofFun_apply hloc]
  have heq : (fun t : ℝ ↦ φ t • (if 0 ≤ t then f t else 0)) =
      (Ici (0 : ℝ)).indicator (fun t : ℝ ↦ f t * φ t) := by
    ext t
    by_cases ht : 0 ≤ t
    · simp [ht, smul_eq_mul, mul_comm]
    · simp [ht]
  rw [heq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

/-- Integral representation of `cadlagHalfLineDistribution f φ` over all of `ℝ`. -/
theorem cadlagHalfLineDistribution_apply_eq_integral {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    cadlagHalfLineDistribution f φ = ∫ t : ℝ, (if 0 ≤ t then f t else 0) * φ t := by
  have hloc := (locallyIntegrable_zero_ite_of_isCadlag hf).locallyIntegrableOn (⊤ : Opens ℝ)
  rw [cadlagHalfLineDistribution_def, Distribution.ofFun_apply hloc]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [smul_eq_mul, mul_comm])

/-- Every half-line distribution `cadlagHalfLineDistribution f` has distributional support in
`[0, ∞)`. -/
theorem dsupport_cadlagHalfLineDistribution_subset_Ici (f : ℝ → ℝ) :
    Distribution.dsupport (cadlagHalfLineDistribution f) ⊆ Ici (0 : ℝ) := by
  intro t ht
  by_contra ht0
  have hvan : Distribution.IsVanishingOn (cadlagHalfLineDistribution f) (Iio (0 : ℝ)) := by
    intro φ hφ
    rw [cadlagHalfLineDistribution_def, Distribution.ofFun_apply_eq_ite]
    have hzero : (fun x : ℝ ↦ φ x • (if 0 ≤ x then f x else 0)) = 0 := by
      ext x
      by_cases hx : 0 ≤ x
      · have hnot : x ∉ tsupport (φ : ℝ → ℝ) := fun hmem ↦ not_lt_of_ge hx (hφ hmem)
        simp [hx, image_eq_zero_of_notMem_tsupport hnot]
      · simp [hx]
    split_ifs
    · rw [hzero]; simp
    · rfl
  exact ((Distribution.notMem_dsupport_iff t).mpr
    ⟨Iio 0, hvan, isOpen_Iio, not_le.mp ht0⟩) ht

/-- Additivity of `cadlagHalfLineDistribution` on càdlàg paths on `[0, ∞)`. -/
theorem cadlagHalfLineDistribution_add {f g : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) (hg : IsCadlag (fun t : ℝ≥0 ↦ g (t : ℝ))) :
    cadlagHalfLineDistribution (f + g) =
      cadlagHalfLineDistribution f + cadlagHalfLineDistribution g := by
  have hsum : (fun t : ℝ ↦ if 0 ≤ t then (f + g) t else 0) =
      (fun t : ℝ ↦ if 0 ≤ t then f t else 0) + (fun t : ℝ ↦ if 0 ≤ t then g t else 0) := by
    ext t
    by_cases ht : 0 ≤ t <;> simp [ht]
  rw [cadlagHalfLineDistribution_def, cadlagHalfLineDistribution_def,
    cadlagHalfLineDistribution_def, hsum]
  exact Distribution.ofFun_add
    ((locallyIntegrable_zero_ite_of_isCadlag hf).locallyIntegrableOn (⊤ : Opens ℝ))
    ((locallyIntegrable_zero_ite_of_isCadlag hg).locallyIntegrableOn (⊤ : Opens ℝ))

/-- Real homogeneity of `cadlagHalfLineDistribution`. -/
theorem cadlagHalfLineDistribution_smul (c : ℝ) (f : ℝ → ℝ) :
    cadlagHalfLineDistribution (c • f) = c • cadlagHalfLineDistribution f := by
  have hsm : (fun t : ℝ ↦ if 0 ≤ t then (c • f) t else 0) =
      c • (fun t : ℝ ↦ if 0 ≤ t then f t else 0) := by
    ext t
    by_cases ht : 0 ≤ t <;> simp [ht]
  rw [cadlagHalfLineDistribution_def, cadlagHalfLineDistribution_def, hsm]
  exact Distribution.ofFun_smul c

end CadlagHalfLine

/-! ### Part 2: Temperedness of real classical distributions and derivative invariance -/

section Temperedness

/-- A real distribution `T : 𝓓'((⊤ : Opens ℝ), ℝ)` is **tempered** if its complexification
`Distribution.mapCLM Complex.ofRealCLM T` lies in the image of
`TemperedDistribution.toDistributionLM`. -/
def IsTemperedDistribution (T : 𝓓'((⊤ : Opens ℝ), ℝ)) : Prop :=
  Distribution.mapCLM Complex.ofRealCLM T ∈
    Set.range (TemperedDistribution.toDistributionLM (E := ℝ) (F := ℂ))

/-- Defining equation for `PaperLib.ProbabilityTheory.IsTemperedDistribution`. -/
theorem isTemperedDistribution_def (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsTemperedDistribution T =
      (Distribution.mapCLM Complex.ofRealCLM T ∈
        Set.range (TemperedDistribution.toDistributionLM (E := ℝ) (F := ℂ))) := by rfl

theorem isTemperedDistribution_iff (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsTemperedDistribution T ↔
      ∃ U : 𝓢'(ℝ, ℂ),
        TemperedDistribution.toDistributionLM U = Distribution.mapCLM Complex.ofRealCLM T := by
  exact Set.mem_range

/-- The zero distribution is tempered. -/
theorem isTemperedDistribution_zero : IsTemperedDistribution (0 : 𝓓'((⊤ : Opens ℝ), ℝ)) := by
  rw [isTemperedDistribution_iff]
  exact ⟨0, by simp⟩

/-- Sums of tempered distributions are tempered. -/
theorem IsTemperedDistribution.add {T₁ T₂ : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (h₁ : IsTemperedDistribution T₁) (h₂ : IsTemperedDistribution T₂) :
    IsTemperedDistribution (T₁ + T₂) := by
  rw [isTemperedDistribution_iff] at h₁ h₂ ⊢
  obtain ⟨U₁, hU₁⟩ := h₁
  obtain ⟨U₂, hU₂⟩ := h₂
  exact ⟨U₁ + U₂, by simp [map_add, hU₁, hU₂]⟩

/-- Scalar multiples of tempered distributions are tempered. -/
theorem IsTemperedDistribution.smul {T : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (h : IsTemperedDistribution T) (c : ℝ) : IsTemperedDistribution (c • T) := by
  rw [isTemperedDistribution_iff] at h ⊢
  obtain ⟨U, hU⟩ := h
  refine ⟨(c : ℂ) • U, ?_⟩
  ext φ
  have hval := congrArg (fun D : 𝓓'((⊤ : Opens ℝ), ℂ) ↦ D φ) hU
  rw [TemperedDistribution.toDistributionLM_apply, Distribution.mapCLM_apply] at hval
  rw [TemperedDistribution.toDistributionLM_apply, smul_apply, smul_eq_mul,
    Distribution.mapCLM_apply, smul_apply, smul_eq_mul, Complex.ofRealCLM_apply,
    Complex.ofReal_mul, hval, Complex.ofRealCLM_apply]

/-- Negations of tempered distributions are tempered. -/
theorem IsTemperedDistribution.neg {T : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (h : IsTemperedDistribution T) : IsTemperedDistribution (-T) := by
  simpa using h.smul (-1 : ℝ)

/-- Differences of tempered distributions are tempered. -/
theorem IsTemperedDistribution.sub {T₁ T₂ : 𝓓'((⊤ : Opens ℝ), ℝ)}
    (h₁ : IsTemperedDistribution T₁) (h₂ : IsTemperedDistribution T₂) :
    IsTemperedDistribution (T₁ - T₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- A real distribution on `ℝ` is tempered if and only if it extends to a continuous `ℝ`-linear
functional on the real Schwartz space `𝓢(ℝ, ℝ)`. -/
theorem isTemperedDistribution_iff_exists_schwartz_clm (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsTemperedDistribution T ↔
      ∃ S : 𝓢(ℝ, ℝ) →L[ℝ] ℝ,
        ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), S (TestFunction.toSchwartzMapCLMOneDimDistribution φ) = T φ := by
  rw [isTemperedDistribution_iff]
  constructor
  · rintro ⟨U, hU⟩
    let Uclm : 𝓢(ℝ, ℂ) →L[ℝ] ℂ :=
      { toFun := fun ψ ↦ U ψ
        map_add' := fun ψ₁ ψ₂ ↦ map_add U ψ₁ ψ₂
        map_smul' := fun r ψ ↦ by
          change U (r • ψ) = r • U ψ
          rw [← algebraMap_smul ℂ r ψ, map_smul, algebraMap_smul]
        cont := U.continuous }
    refine ⟨Complex.reCLM.comp (Uclm.comp (SchwartzMap.postcompCLM Complex.ofRealCLM)),
      fun φ ↦ ?_⟩
    have harg : SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
        (TestFunction.toSchwartzMapCLMOneDimDistribution φ) = TestFunction.toSchwartzCLM φ := rfl
    have hval := congrArg (fun D : 𝓓'((⊤ : Opens ℝ), ℂ) ↦ D φ) hU
    rw [TemperedDistribution.toDistributionLM_apply, Distribution.mapCLM_apply] at hval
    change Complex.re (U (SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM
      (TestFunction.toSchwartzMapCLMOneDimDistribution φ))) = T φ
    rw [harg, hval, Complex.ofRealCLM_apply, Complex.ofReal_re]
  · rintro ⟨S, hS⟩
    let L : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
      { toFun := fun ψ ↦ (S (ψ.postcompCLM Complex.reCLM) : ℂ) +
          Complex.I * (S (ψ.postcompCLM Complex.imCLM) : ℂ)
        map_add' := fun ψ₁ ψ₂ ↦ by
          simp only [map_add, Complex.ofReal_add]
          ring
        map_smul' := fun c ψ ↦ by
          have hre : (c • ψ).postcompCLM (𝕜 := ℝ) Complex.reCLM =
              c.re • ψ.postcompCLM (𝕜 := ℝ) Complex.reCLM -
                c.im • ψ.postcompCLM (𝕜 := ℝ) Complex.imCLM := by
            ext t; simp
          have him : (c • ψ).postcompCLM (𝕜 := ℝ) Complex.imCLM =
              c.re • ψ.postcompCLM (𝕜 := ℝ) Complex.imCLM +
                c.im • ψ.postcompCLM (𝕜 := ℝ) Complex.reCLM := by
            ext t; simp
          simp only [hre, him, map_sub, map_add, map_smul, smul_eq_mul, RingHom.id_apply]
          push_cast
          conv_rhs => rw [← Complex.re_add_im c]
          ring_nf
          rw [Complex.I_sq]
          ring
        cont := by
          have hc1 : Continuous fun ψ : 𝓢(ℝ, ℂ) ↦
              (S (ψ.postcompCLM (𝕜 := ℝ) Complex.reCLM) : ℂ) :=
            Complex.continuous_ofReal.comp
              (S.continuous.comp (SchwartzMap.postcompCLM Complex.reCLM).continuous)
          have hc2 : Continuous fun ψ : 𝓢(ℝ, ℂ) ↦
              Complex.I * (S (ψ.postcompCLM (𝕜 := ℝ) Complex.imCLM) : ℂ) :=
            continuous_const.mul (Complex.continuous_ofReal.comp
              (S.continuous.comp (SchwartzMap.postcompCLM Complex.imCLM).continuous))
          exact hc1.add hc2 }
    refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ L, ?_⟩
    ext φ
    rw [TemperedDistribution.toDistributionLM_apply, Distribution.mapCLM_apply]
    have hre : (TestFunction.toSchwartzCLM φ).postcompCLM (𝕜 := ℝ) Complex.reCLM =
        TestFunction.toSchwartzMapCLMOneDimDistribution φ := by ext t; simp
    have him : (TestFunction.toSchwartzCLM φ).postcompCLM (𝕜 := ℝ) Complex.imCLM = 0 := by
      ext t; simp
    change (S ((TestFunction.toSchwartzCLM φ).postcompCLM (𝕜 := ℝ) Complex.reCLM) : ℂ) +
        Complex.I * (S ((TestFunction.toSchwartzCLM φ).postcompCLM (𝕜 := ℝ) Complex.imCLM) : ℂ) =
      (T φ : ℂ)
    rw [hre, him, hS φ, map_zero, Complex.ofReal_zero, mul_zero, add_zero]

/-- A real distribution on `ℝ` is tempered if and only if it is bounded by finitely many Schwartz
seminorms on test functions. -/
theorem isTemperedDistribution_iff_seminorm_bound (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsTemperedDistribution T ↔
      ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
        ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ), |T φ| ≤
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℝ)
            (TestFunction.toSchwartzMapCLMOneDimDistribution φ) := by
  rw [isTemperedDistribution_iff_exists_schwartz_clm]
  constructor
  · rintro ⟨S, hS⟩
    let q : Seminorm ℝ 𝓢(ℝ, ℝ) := (normSeminorm ℝ ℝ).comp S.toLinearMap
    have hq : Continuous q := continuous_norm.comp S.continuous
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℝ ℝ ℝ) q hq
    refine ⟨s, (C : ℝ), C.2, fun φ ↦ ?_⟩
    have hle := hC (TestFunction.toSchwartzMapCLMOneDimDistribution φ)
    rw [smul_apply, NNReal.smul_def, smul_eq_mul] at hle
    rw [← hS φ]
    simpa [q, Real.norm_eq_abs] using hle
  · rintro ⟨s, C, _, hbound⟩
    let D₀ : Submodule ℝ 𝓢(ℝ, ℝ) :=
      { carrier := {ψ : 𝓢(ℝ, ℝ) | HasCompactSupport (ψ : ℝ → ℝ)}
        zero_mem' := HasCompactSupport.zero
        add_mem' := fun hf hg ↦ hf.add hg
        smul_mem' := fun c _ hf ↦ hf.smul_left }
    let toTest (ψ : D₀) : 𝓓((⊤ : Opens ℝ), ℝ) :=
      ⟨(ψ : 𝓢(ℝ, ℝ)), (ψ : 𝓢(ℝ, ℝ)).smooth ⊤, ψ.2, fun _ _ ↦ trivial⟩
    have htoTest_add (ψ₁ ψ₂ : D₀) : toTest (ψ₁ + ψ₂) = toTest ψ₁ + toTest ψ₂ := by
      ext t; rfl
    have htoTest_smul (c : ℝ) (ψ : D₀) : toTest (c • ψ) = c • toTest ψ := by
      ext t; rfl
    have htoTest_sch (ψ : D₀) :
        TestFunction.toSchwartzMapCLMOneDimDistribution (toTest ψ) = (ψ : 𝓢(ℝ, ℝ)) := by
      ext t; rfl
    let f₀_lin : D₀ →ₗ[ℝ] ℝ :=
      { toFun := fun ψ ↦ T (toTest ψ)
        map_add' := fun ψ₁ ψ₂ ↦ by rw [htoTest_add, map_add]
        map_smul' := fun c ψ ↦ by rw [htoTest_smul, map_smul, RingHom.id_apply] }
    have hsup_cont : Continuous (fun ψ : D₀ ↦
        C * s.sup (schwartzSeminormFamily ℝ ℝ ℝ) (ψ : 𝓢(ℝ, ℝ))) := by
      have hsup : Continuous (fun ψ : 𝓢(ℝ, ℝ) ↦ s.sup (schwartzSeminormFamily ℝ ℝ ℝ) ψ) := by
        classical
        refine Finset.induction_on s continuous_const fun a s' _ ih ↦ ?_
        simp only [Finset.sup_insert, Seminorm.sup_apply]
        exact ((schwartz_withSeminorms ℝ ℝ ℝ).continuous_seminorm a).sup ih
      exact continuous_const.mul (hsup.comp continuous_subtype_val)
    have hf₀_zero : ContinuousAt f₀_lin.toAddMonoidHom 0 := by
      rw [ContinuousAt, map_zero]
      refine squeeze_zero_norm (a := fun ψ : D₀ ↦
          C * s.sup (schwartzSeminormFamily ℝ ℝ ℝ) (ψ : 𝓢(ℝ, ℝ))) (fun ψ ↦ ?_) ?_
      · simpa [f₀_lin, Real.norm_eq_abs, htoTest_sch] using hbound (toTest ψ)
      · have h0 : C * s.sup (schwartzSeminormFamily ℝ ℝ ℝ) ((0 : D₀) : 𝓢(ℝ, ℝ)) = 0 := by
          simp [map_zero]
        simpa [h0] using (hsup_cont.continuousAt (x := (0 : D₀))).tendsto
    let f₀ : D₀ →L[ℝ] ℝ :=
      { toLinearMap := f₀_lin
        cont := continuous_of_continuousAt_zero f₀_lin.toAddMonoidHom hf₀_zero }
    let _ : IsUniformAddGroup D₀ := D₀.toAddSubgroup.isUniformAddGroup
    have hdense : DenseRange D₀.subtypeL := by
      simpa [D₀, Submodule.subtypeL] using
        (SchwartzMap.dense_hasCompactSupport (E := ℝ) (F := ℝ))
    have hunif : IsUniformInducing D₀.subtypeL := isUniformEmbedding_subtype_val.isUniformInducing
    refine ⟨f₀.extend D₀.subtypeL, fun φ ↦ ?_⟩
    have hmem : TestFunction.toSchwartzMapCLMOneDimDistribution φ ∈ D₀ := by
      change HasCompactSupport (TestFunction.toSchwartzMapCLMOneDimDistribution φ : ℝ → ℝ)
      have heq : (TestFunction.toSchwartzMapCLMOneDimDistribution φ : ℝ → ℝ) = (φ : ℝ → ℝ) := by
        ext t; simp
      rw [heq]; exact φ.hasCompactSupport
    let ψφ : D₀ := ⟨TestFunction.toSchwartzMapCLMOneDimDistribution φ, hmem⟩
    have hsub : D₀.subtypeL ψφ = TestFunction.toSchwartzMapCLMOneDimDistribution φ := rfl
    rw [← hsub, ContinuousLinearMap.extend_eq f₀ hdense hunif ψφ]
    have htest : toTest ψφ = φ := by ext t; rfl
    change T (toTest ψφ) = T φ
    rw [htest]

/-- Any locally integrable real function of polynomial growth induces a tempered distribution on
`ℝ`. -/
theorem isTemperedDistribution_of_locallyIntegrable_poly_bound {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) {C : ℝ} {p : ℕ}
    (hbound : ∀ t : ℝ, |f t| ≤ C * (1 + |t|) ^ p) :
    IsTemperedDistribution (Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤) := by
  rw [isTemperedDistribution_iff_exists_schwartz_clm]
  have hC0 : 0 ≤ C := by
    have h0 := hbound 0
    simpa using (abs_nonneg (f 0)).trans h0
  let s : Finset (ℕ × ℕ) := Finset.Iic (p + 2, 0)
  let I₀ : ℝ := ∫ t : ℝ, (1 + t ^ 2)⁻¹
  have hI₀_nonneg : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  let K : ℝ := I₀ * (C * 2 ^ (p + 2))
  have hpt_bound (φ : 𝓢(ℝ, ℝ)) (t : ℝ) :
      ‖φ t * f t‖ ≤ (C * (2 ^ (p + 2) * s.sup (schwartzSeminormFamily ℝ ℝ ℝ) φ)) *
        (1 + t ^ 2)⁻¹ := by
    let M : ℝ := 2 ^ (p + 2) * s.sup (schwartzSeminormFamily ℝ ℝ ℝ) φ
    have hM0 : 0 ≤ M := mul_nonneg (by positivity) (apply_nonneg _ _)
    have hφ_le := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p + 2, 0))
      le_rfl le_rfl φ t
    have hsup_fn : (fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) =
        schwartzSeminormFamily ℝ ℝ ℝ :=
      funext fun ⟨k, n⟩ ↦ (SchwartzMap.schwartzSeminormFamily_apply ℝ ℝ ℝ k n).symm
    have hsup_eq : ((Finset.Iic (p + 2, 0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ =
        s.sup (schwartzSeminormFamily ℝ ℝ ℝ) φ := by
      rw [hsup_fn]
    have hφ_norm : (1 + |t|) ^ (p + 2) * |φ t| ≤ M := by
      simpa [M, hsup_eq, Real.norm_eq_abs, norm_iteratedFDeriv_zero] using hφ_le
    have h1t_pos : 0 < (1 + |t|) ^ (p + 2) := by positivity
    have hφ_div : |φ t| ≤ M / (1 + |t|) ^ (p + 2) := (le_div_iff₀' h1t_pos).mpr hφ_norm
    have hsq_le : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    have hpow_le : (1 + |t|) ^ p / (1 + |t|) ^ (p + 2) ≤ (1 + t ^ 2)⁻¹ := by
      rw [pow_add, div_mul_eq_div_div, div_self (by positivity : (1 + |t|) ^ p ≠ 0), one_div]
      exact inv_anti₀ (by positivity) hsq_le
    rw [Real.norm_eq_abs, abs_mul]
    calc |φ t| * |f t|
        ≤ (M / (1 + |t|) ^ (p + 2)) * (C * (1 + |t|) ^ p) :=
          mul_le_mul hφ_div (hbound t) (abs_nonneg _) (by positivity)
      _ = (C * M) * ((1 + |t|) ^ p / (1 + |t|) ^ (p + 2)) := by ring
      _ ≤ (C * M) * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hC0 hM0)
  have hint : ∀ φ : 𝓢(ℝ, ℝ), Integrable (fun t : ℝ ↦ φ t * f t) volume := by
    intro φ
    let M : ℝ := 2 ^ (p + 2) * s.sup (schwartzSeminormFamily ℝ ℝ ℝ) φ
    have hM0 : 0 ≤ M := mul_nonneg (by positivity) (apply_nonneg _ _)
    refine (integrable_inv_one_add_sq.const_mul (C * M)).mono'
      (φ.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    exact hpt_bound φ t
  let S : 𝓢(ℝ, ℝ) →L[ℝ] ℝ :=
    SchwartzMap.mkCLMtoNormedSpace (fun φ ↦ ∫ t : ℝ, φ t * f t)
      (fun φ₁ φ₂ ↦ by
        simp only [add_apply, add_mul]
        exact integral_add (hint φ₁) (hint φ₂))
      (fun c φ ↦ by
        simp only [smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, RingHom.id_apply])
      ⟨s, K, by positivity, fun φ ↦ by
        let M : ℝ := 2 ^ (p + 2) * s.sup (schwartzSeminormFamily ℝ ℝ ℝ) φ
        have hM0 : 0 ≤ M := mul_nonneg (by positivity) (apply_nonneg _ _)
        calc ‖∫ t : ℝ, φ t * f t‖
            ≤ ∫ t : ℝ, ‖φ t * f t‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (C * M) * (1 + t ^ 2)⁻¹ :=
              integral_mono (hint φ).norm (integrable_inv_one_add_sq.const_mul (C * M))
                (hpt_bound φ)
          _ = K * s.sup (schwartzSeminormFamily ℝ ℝ ℝ) φ := by
              rw [integral_const_mul]; dsimp [I₀, K, M]; ring⟩
  refine ⟨S, fun φ ↦ ?_⟩
  change ∫ t : ℝ, (TestFunction.toSchwartzMapCLMOneDimDistribution φ) t * f t =
    Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤ φ
  rw [Distribution.ofFun_apply (hf.locallyIntegrableOn (⊤ : Opens ℝ))]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [smul_eq_mul])

/-- A half-line distribution of a càdlàg path on `[0, ∞)` with polynomial growth is tempered. -/
theorem isTemperedDistribution_cadlagHalfLineDistribution_of_poly_bound {f : ℝ → ℝ}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {C : ℝ} {p : ℕ}
    (hbound : ∀ t : ℝ, 0 ≤ t → |f t| ≤ C * (1 + t) ^ p) :
    IsTemperedDistribution (cadlagHalfLineDistribution f) := by
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg (f 0)).trans (hbound 0 le_rfl)
  rw [cadlagHalfLineDistribution_def]
  refine isTemperedDistribution_of_locallyIntegrable_poly_bound
    (locallyIntegrable_zero_ite_of_isCadlag hf) (C := C) (p := p) fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · simpa [ht, abs_of_nonneg ht] using hbound t ht
  · simp only [ht, ↓reduceIte, abs_zero]; positivity

/-- **Derivative invariance of temperedness on `ℝ`**: a classical distribution `T` on `ℝ` is
tempered if and only if its distributional derivative `∂_{(1 : ℝ)} T` is tempered. -/
theorem isTemperedDistribution_lineDerivOp_iff (T : 𝓓'((⊤ : Opens ℝ), ℝ)) :
    IsTemperedDistribution (∂_{(1 : ℝ)} T) ↔ IsTemperedDistribution T := by
  have hmap_deriv : Distribution.mapCLM Complex.ofRealCLM (∂_{(1 : ℝ)} T) =
      ∂_{(1 : ℝ)} (Distribution.mapCLM Complex.ofRealCLM T) := by
    ext φ
    simp [Distribution.mapCLM_apply, Distribution.lineDerivOp_apply_apply]
  constructor
  · intro hderiv
    rw [isTemperedDistribution_iff] at hderiv ⊢
    obtain ⟨U, hU⟩ := hderiv
    obtain ⟨V₁, hV₁⟩ := TemperedDistribution.surjective_coordPartialDerivCLM (d := 1) (0 : Fin 1)
      (TemperedDistribution.realToFin1CLE U)
    let V : 𝓢'(ℝ, ℂ) := TemperedDistribution.realToFin1CLE.symm V₁
    have hV_deriv : ∂_{(1 : ℝ)} V = U := by
      apply TemperedDistribution.realToFin1CLE.injective
      rw [← TemperedDistribution.lineDerivOp_realToFin1CLE V]
      simpa [V, TemperedDistribution.coordPartialDerivCLM_apply] using hV₁
    have hderiv_eq : ∂_{(1 : ℝ)} (Distribution.mapCLM Complex.ofRealCLM T) =
        ∂_{(1 : ℝ)} (TemperedDistribution.toDistributionLM V) := by
      rw [← hmap_deriv, ← hU, ← TemperedDistribution.toDistributionLM_lineDerivOp, hV_deriv]
    obtain ⟨c, hc, -⟩ := Distribution.existsUnique_sub_eq_ofFun_const_of_lineDerivOp_eq
      (Distribution.mapCLM Complex.ofRealCLM T) (TemperedDistribution.toDistributionLM V)
      isConnected_univ hderiv_eq
    have hconst_mem : Distribution.ofFun (⊤ : Opens ℝ) (fun _ ↦ c) volume ⊤ =
        TemperedDistribution.toDistributionLM
          (c • (volume : Measure ℝ).toTemperedDistribution) := by
      ext φ
      rw [Distribution.ofFun_apply (locallyIntegrableOn_const c),
        TemperedDistribution.toDistributionLM_apply, smul_apply,
        (volume : Measure ℝ).toTemperedDistribution_apply, smul_eq_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [Complex.real_smul, mul_comm]
    refine ⟨V + c • (volume : Measure ℝ).toTemperedDistribution, ?_⟩
    rw [map_add, ← hconst_mem, ← hc, add_sub_cancel]
  · intro hT
    rw [isTemperedDistribution_iff] at hT ⊢
    obtain ⟨U, hU⟩ := hT
    refine ⟨∂_{(1 : ℝ)} U, ?_⟩
    rw [TemperedDistribution.toDistributionLM_lineDerivOp, hU, hmap_deriv]

end Temperedness

/-! ### Part 3: Pruitt's growth function and upper growth index -/

section PruittIndex

/-- **Pruitt's concentration growth function** `h̄(r)` for a real Lévy triplet `(σ², γ, ν)`. -/
def pruittGrowthFunction (σSq γ : ℝ) (ν : Measure ℝ) (r : ℝ) : ℝ :=
  ν.real {x : ℝ | r < |x|} +
    r ^ (-2 : ℤ) * (σSq + ∫ x in {x : ℝ | |x| ≤ r}, x ^ 2 ∂ν) +
    r ^ (-1 : ℤ) * |γ + ∫ x in {x : ℝ | 1 < |x| ∧ |x| ≤ r}, x ∂ν|

/-- Defining equation for `PaperLib.ProbabilityTheory.pruittGrowthFunction`. -/
theorem pruittGrowthFunction_def (σSq γ : ℝ) (ν : Measure ℝ) (r : ℝ) :
    pruittGrowthFunction σSq γ ν r =
      ν.real {x : ℝ | r < |x|} +
        r ^ (-2 : ℤ) * (σSq + ∫ x in {x : ℝ | |x| ≤ r}, x ^ 2 ∂ν) +
        r ^ (-1 : ℤ) * |γ + ∫ x in {x : ℝ | 1 < |x| ∧ |x| ≤ r}, x ∂ν| := by rfl

/-- Every real Lévy measure assigns finite mass to `{x | r < |x|}` for `r > 0`. -/
theorem IsLevyMeasure.measure_abs_gt_lt_top {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    {r : ℝ} (hr : 0 < r) : ν {x : ℝ | r < |x|} < (⊤ : ℝ≥0∞) :=
  (measure_mono (show {x : ℝ | r < |x|} ⊆ {x : ℝ | r ≤ ‖x‖} from fun _ hx ↦
    (by simpa [Real.norm_eq_abs] using le_of_lt hx))).trans_lt (hν.measure_norm_ge_lt_top hr)

/-- Every real Lévy measure integrates `x ^ 2` on `{x | |x| ≤ r}` for `r ≥ 0`. -/
theorem IsLevyMeasure.integrableOn_sq_abs_le {ν : Measure ℝ} (hν : IsLevyMeasure ν) (r : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2) {x : ℝ | |x| ≤ r} ν := by
  refine (hν.integrable_min_one_norm_sq.integrableOn.const_mul (max (r ^ 2) 1)).mono'
    (continuous_pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_le continuous_abs.measurable measurable_const)]
    with x (hx : |x| ≤ r)
  rw [Real.norm_of_nonneg (sq_nonneg x)]
  by_cases hx1 : |x| ≤ 1
  · have hsq : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
    have hmin : min (1 : ℝ) (‖x‖ ^ 2) = x ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, min_eq_right (by rwa [← sq_abs])]
    rw [hmin]
    exact le_mul_of_one_le_left (sq_nonneg x) (le_max_right _ _)
  · have hx1' : 1 < |x| := not_le.mp hx1
    have hsq : 1 ≤ |x| ^ 2 := by nlinarith
    have hmin : min (1 : ℝ) (‖x‖ ^ 2) = 1 := by
      rw [Real.norm_eq_abs, sq_abs, min_eq_left (by rwa [← sq_abs])]
    rw [hmin, mul_one]
    calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
      _ ≤ max (r ^ 2) 1 := le_max_left _ _

/-- Every real Lévy measure integrates `id` on `{x | 1 < |x| ∧ |x| ≤ r}`. -/
theorem IsLevyMeasure.integrableOn_id_one_lt_abs_le {ν : Measure ℝ} (hν : IsLevyMeasure ν)
    (r : ℝ) : IntegrableOn id {x : ℝ | 1 < |x| ∧ |x| ≤ r} ν := by
  let S : Set ℝ := {x : ℝ | 1 < |x| ∧ |x| ≤ r}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hfin : ν S < (⊤ : ℝ≥0∞) :=
    (measure_mono (show S ⊆ {x : ℝ | (1 : ℝ) ≤ ‖x‖} from fun _ hx ↦
      by simpa [Real.norm_eq_abs] using le_of_lt hx.1)).trans_lt
      (hν.measure_norm_ge_lt_top one_pos)
  have : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hfin⟩
  refine Integrable.of_bound aestronglyMeasurable_id (max r 0) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  simpa [Real.norm_eq_abs] using hx.2.trans (le_max_left r 0)

/-- Nonnegativity of `pruittGrowthFunction σSq γ ν r` when `0 ≤ σSq` and `0 ≤ r`. -/
theorem pruittGrowthFunction_nonneg {σSq γ : ℝ} {ν : Measure ℝ} {r : ℝ}
    (hσ : 0 ≤ σSq) (hr : 0 ≤ r) : 0 ≤ pruittGrowthFunction σSq γ ν r := by
  rw [pruittGrowthFunction_def]
  have h1 : 0 ≤ ν.real {x : ℝ | r < |x|} := ENNReal.toReal_nonneg
  have h2 : 0 ≤ r ^ (-2 : ℤ) * (σSq + ∫ x in {x : ℝ | |x| ≤ r}, x ^ 2 ∂ν) :=
    mul_nonneg (zpow_nonneg hr _) (add_nonneg hσ (setIntegral_nonneg
      (measurableSet_le continuous_abs.measurable measurable_const) fun _ _ ↦ sq_nonneg _))
  have h3 : 0 ≤ r ^ (-1 : ℤ) * |γ + ∫ x in {x : ℝ | 1 < |x| ∧ |x| ≤ r}, x ∂ν| :=
    mul_nonneg (zpow_nonneg hr _) (abs_nonneg _)
  linarith

/-- The tail probability term `ν.real {x | r < |x|}` is bounded above by
`pruittGrowthFunction σSq γ ν r` whenever `0 ≤ σSq` and `0 ≤ r`. -/
theorem real_tail_le_pruittGrowthFunction {σSq γ : ℝ} {ν : Measure ℝ} {r : ℝ}
    (hσ : 0 ≤ σSq) (hr : 0 ≤ r) :
    ν.real {x : ℝ | r < |x|} ≤ pruittGrowthFunction σSq γ ν r := by
  rw [pruittGrowthFunction_def]
  have h2 : 0 ≤ r ^ (-2 : ℤ) * (σSq + ∫ x in {x : ℝ | |x| ≤ r}, x ^ 2 ∂ν) :=
    mul_nonneg (zpow_nonneg hr _) (add_nonneg hσ (setIntegral_nonneg
      (measurableSet_le continuous_abs.measurable measurable_const) fun _ _ ↦ sq_nonneg _))
  have h3 : 0 ≤ r ^ (-1 : ℤ) * |γ + ∫ x in {x : ℝ | 1 < |x| ∧ |x| ≤ r}, x ∂ν| :=
    mul_nonneg (zpow_nonneg hr _) (abs_nonneg _)
  linarith

/-- **Pruitt's upper growth index** `β̄ ∈ [0, ∞]`, defined as the supremum of nonnegative `η₀`
such that `r ^ η₀ * pruittGrowthFunction σSq γ ν r → 0` as `r → ∞`. -/
def pruittUpperIndex (σSq γ : ℝ) (ν : Measure ℝ) : ℝ≥0∞ :=
  sSup {η : ℝ≥0∞ | ∃ η₀ : ℝ, 0 ≤ η₀ ∧ η = ENNReal.ofReal η₀ ∧
    Tendsto (fun r : ℝ ↦ r ^ η₀ * pruittGrowthFunction σSq γ ν r) atTop (𝓝 0)}

/-- Defining equation for `PaperLib.ProbabilityTheory.pruittUpperIndex`. -/
theorem pruittUpperIndex_def (σSq γ : ℝ) (ν : Measure ℝ) :
    pruittUpperIndex σSq γ ν =
      sSup {η : ℝ≥0∞ | ∃ η₀ : ℝ, 0 ≤ η₀ ∧ η = ENNReal.ofReal η₀ ∧
        Tendsto (fun r : ℝ ↦ r ^ η₀ * pruittGrowthFunction σSq γ ν r) atTop (𝓝 0)} := by rfl

/-- If `pruittGrowthFunction σSq γ ν r` is eventually bounded below by `c / (log (1 + r)) ^ α`
with `c > 0`, then `pruittUpperIndex σSq γ ν = 0`. -/
theorem pruittUpperIndex_eq_zero_of_log_lower_bound {σSq γ : ℝ} {ν : Measure ℝ} {c α : ℝ}
    (hc : 0 < c)
    (hlow : ∀ᶠ r in atTop, c / (Real.log (1 + r)) ^ α ≤ pruittGrowthFunction σSq γ ν r) :
    pruittUpperIndex σSq γ ν = 0 := by
  rw [pruittUpperIndex_def]
  refine le_antisymm (sSup_le ?_) (zero_le (a := _))
  rintro η ⟨η₀, hη₀_nonneg, rfl, htend⟩
  rcases eq_or_lt_of_le hη₀_nonneg with rfl | hη₀_pos
  · simp
  · exfalso
    have hlog : (fun r : ℝ ↦ (Real.log (1 + r)) ^ α) =o[atTop] fun r : ℝ ↦ (1 + r) ^ η₀ :=
      (isLittleO_log_rpow_rpow_atTop α hη₀_pos).comp_tendsto
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)
    have hratio : Tendsto (fun r : ℝ ↦ (Real.log (1 + r)) ^ α / r ^ η₀) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ ↦ (Real.log (1 + r)) ^ α / (1 + r) ^ η₀) atTop (𝓝 0) :=
        hlog.tendsto_div_nhds_zero
      refine squeeze_zero' (eventually_gt_atTop (0 : ℝ) |>.mono fun r hr ↦ ?_)
        ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_)
        (by simpa using h1.const_mul (2 ^ η₀))
      · exact div_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
      · have h2r : 1 + r ≤ 2 * r := by linarith
        have hr_pos : 0 < r := zero_lt_one.trans_le hr
        have hpow : (1 + r) ^ η₀ ≤ (2 * r) ^ η₀ :=
          Real.rpow_le_rpow (by linarith) h2r hη₀_nonneg
        rw [Real.mul_rpow zero_le_two hr_pos.le] at hpow
        have hle : (Real.log (1 + r)) ^ α / (2 ^ η₀ * r ^ η₀) ≤
            (Real.log (1 + r)) ^ α / (1 + r) ^ η₀ :=
          div_le_div_of_nonneg_left
            (Real.rpow_nonneg (Real.log_nonneg (by linarith : 1 ≤ 1 + r)) α)
            (Real.rpow_pos_of_pos (by linarith : 0 < 1 + r) η₀) hpow
        calc (Real.log (1 + r)) ^ α / r ^ η₀
            = 2 ^ η₀ * ((Real.log (1 + r)) ^ α / (2 ^ η₀ * r ^ η₀)) := by
              field_simp
          _ ≤ 2 ^ η₀ * ((Real.log (1 + r)) ^ α / (1 + r) ^ η₀) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
    have hev_ge1 : ∀ᶠ r in atTop, 1 ≤ r ^ η₀ * pruittGrowthFunction σSq γ ν r := by
      filter_upwards [eventually_gt_atTop (0 : ℝ), hlow, hratio.eventually (gt_mem_nhds hc)]
        with r hr hr_low hr_ratio
      have hlog_pos : 0 < (Real.log (1 + r)) ^ α :=
        Real.rpow_pos_of_pos (Real.log_pos (by linarith)) α
      have hrpow_pos : 0 < r ^ η₀ := Real.rpow_pos_of_pos hr η₀
      have hr_lt : Real.log (1 + r) ^ α < c * r ^ η₀ := (div_lt_iff₀ hrpow_pos).mp hr_ratio
      have h1 : 1 ≤ r ^ η₀ * (c / (Real.log (1 + r)) ^ α) := by
        rw [mul_div_assoc', le_div_iff₀ hlog_pos, one_mul, mul_comm]
        exact hr_lt.le
      exact h1.trans (mul_le_mul_of_nonneg_left hr_low hrpow_pos.le)
    exact not_le_of_gt zero_lt_one (ge_of_tendsto htend hev_ge1)

/-- Corollary of `pruittUpperIndex_eq_zero_of_log_lower_bound` when the logarithmic lower bound
holds for the tail measure `ν.real {x | r < |x|}` directly. -/
theorem pruittUpperIndex_eq_zero_of_tail_log_lower_bound {σSq γ : ℝ} (hσ : 0 ≤ σSq)
    {ν : Measure ℝ} {c α : ℝ} (hc : 0 < c)
    (htail : ∀ᶠ r in atTop, c / (Real.log (1 + r)) ^ α ≤ ν.real {x : ℝ | r < |x|}) :
    pruittUpperIndex σSq γ ν = 0 := by
  refine pruittUpperIndex_eq_zero_of_log_lower_bound (α := α) hc ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ), htail] with r hr htr
  exact htr.trans (real_tail_le_pruittGrowthFunction hσ hr)

end PruittIndex

end PaperLib.ProbabilityTheory
