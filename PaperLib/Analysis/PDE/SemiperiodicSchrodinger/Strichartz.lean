module

public import PaperLib.Analysis.PDE.SemiperiodicSchrodinger.Basic
public import PaperLib.Meta.Megatheorem

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Barron's Finite-Time Strichartz Estimates on $\mathbb{T}^m \times \mathbb{R}^d$

This module defines the $L^2$-based semi-periodic Sobolev norm `semiperiodicSobolevENorm`, states
Barron's `[0, 1]` Strichartz estimate `barron_semiperiodic_strichartz` (A. Barron, *Anal. PDE*
14(4), 1125–1152, 2021) as an external literature pillar, and proves two unconditional results
under standard Lean axioms: the exact $L^2$ unit-interval conservation law and the failure of
global-in-time ($t \in \mathbb{R}$) Strichartz estimates in the purely periodic case $d = 0$.

## Main declarations

* `PaperLib.SemiperiodicSchrodinger.semiperiodicSobolevENorm`,
  `PaperLib.SemiperiodicSchrodinger.semiperiodicSobolevENorm_def`,
  `PaperLib.SemiperiodicSchrodinger.semiperiodicSobolevENorm_zero`: semi-periodic Sobolev norm
  $\| (1 + |k|^2 + |\xi|^2)^{\alpha/2} \widehat{f} \|_{L^2(\mathbb{Z}^m \times \mathbb{R}^d)}$.
* `PaperLib.SemiperiodicSchrodinger.barron_semiperiodic_strichartz`: Barron's local-in-time
  Strichartz estimate on $\mathbb{T}^m \times \mathbb{R}^d \times [0, 1]$ (`megatheorem`).
* `PaperLib.SemiperiodicSchrodinger.strichartz_L2_unit_interval`: unconditional
  $L^2(\mathbb{T}^m \times \mathbb{R}^d \times [0, 1])$ base case under standard Lean axioms.
* `PaperLib.SemiperiodicSchrodinger.not_global_strichartz_pure_torus`: unconditional
  counterexample showing failure of global-in-time ($t \in \mathbb{R}$) Strichartz estimates when
  $d = 0, m \ge 1$.

## References

* A. Barron, *On global-in-time Strichartz estimates for the semiperiodic Schrödinger
  equation*, *Anal. PDE* 14(4), 2021, 1125–1152, DOI `10.2140/apde.2021.14.1125`.
* J. Bourgain, *Fourier transform restriction phenomena for certain lattice subsets and
  applications to nonlinear evolution equations*, *Geom. Funct. Anal.*, 1993,
  DOI `10.1007/bf01895688`.
* C. Demeter, *Fourier Restriction, Decoupling, and Applications*, Cambridge University Press,
  2019, DOI `10.1017/9781108584401`.
* F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer New York,
  2014, DOI `10.1007/978-1-4939-2181-2`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal NNReal

namespace PaperLib.SemiperiodicSchrodinger

/-- Extended-real semi-periodic Sobolev norm
$\|f\|_{W^{\alpha, 2}(\mathbb{T}^m \times \mathbb{R}^d)} =
\| (1 + |k|^2 + |\xi|^2)^{\alpha/2} \widehat{f}(k, \xi) \|$ in $L^2(\mathbb{Z}^m \times
\mathbb{R}^d)$. -/
def semiperiodicSobolevENorm (m d : ℕ) (α : ℝ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) : ℝ≥0∞ :=
  eLpNorm
    (fun p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) ↦
      (((1 + semiperiodicFreqSq p.1 p.2) ^ (α / 2) : ℝ) : ℂ) *
        semiperiodicFourierL2 m d f p)
    2 (semiperiodicDualMeasure m d)

/-- Definitional unfolding of `semiperiodicSobolevENorm`. -/
theorem semiperiodicSobolevENorm_def (m d : ℕ) (α : ℝ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    semiperiodicSobolevENorm m d α f =
      eLpNorm
        (fun p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) ↦
          (((1 + semiperiodicFreqSq p.1 p.2) ^ (α / 2) : ℝ) : ℂ) *
            semiperiodicFourierL2 m d f p)
        2 (semiperiodicDualMeasure m d) := by
  rfl

/-- At regularity `α = 0`, `semiperiodicSobolevENorm` equals the `L²` norm `‖f‖ₑ`. -/
@[simp]
theorem semiperiodicSobolevENorm_zero (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    semiperiodicSobolevENorm m d 0 f = ‖f‖ₑ := by
  rw [semiperiodicSobolevENorm_def]
  have hweight :
      (fun p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) ↦
        (((1 + semiperiodicFreqSq p.1 p.2) ^ ((0 : ℝ) / 2) : ℝ) : ℂ) *
          semiperiodicFourierL2 m d f p) =
      (semiperiodicFourierL2 m d f : (Fin m → ℤ) × EuclideanSpace ℝ (Fin d) → ℂ) := by
    funext p
    simp
  rw [hweight, ← Lp.eNorm_def, (semiperiodicFourierL2 m d).eNorm_map]

/-- **Barron's Semi-Periodic Strichartz Estimate** (A. Barron, *On global-in-time Strichartz
estimates for the semiperiodic Schrödinger equation*, Anal. PDE **14** (2021), no. 4, 1125–1152):
for `m + d ≥ 1`, `q ≥ 2 + 4 / (m + d)`, and `α > (m + d) * (1 / 2 - 1 / q) - 2 / q`, there
exists `C > 0` depending only on `(m, d, q, α)` such that for all `f ∈ L²(𝕋^m × ℝ^d)`,
`‖e^{itΔ} f‖_{L^q(𝕋^m × ℝ^d × [0, 1])} ≤ C ‖f‖_{W^{α, 2}(𝕋^m × ℝ^d)}`. -/
megatheorem barron_semiperiodic_strichartz
    {m d : ℕ} (hmd : 1 ≤ m + d) {q α : ℝ}
    (hq : 2 + 4 / ((m + d : ℕ) : ℝ) ≤ q)
    (hα : ((m + d : ℕ) : ℝ) * (1 / 2 - 1 / q) - 2 / q < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℂ 2 (semiperiodicSpaceMeasure m d),
        (∫⁻ t in Set.Icc (0 : ℝ) 1,
          ∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d),
            ‖(semiperiodicSchrodinger m d t f) p‖ₑ ^ q ∂(semiperiodicSpaceMeasure m d)) ^
          (1 / q) ≤
          ENNReal.ofReal C * semiperiodicSobolevENorm m d α f

/-- **Unconditional `L²` base case**: on `𝕋^m × ℝ^d × [0, 1]`, the `L²` Strichartz estimate
holds with constant `C = 1` and regularity `α = 0` under standard Lean axioms. -/
theorem strichartz_L2_unit_interval (m d : ℕ)
    (f : Lp ℂ 2 (semiperiodicSpaceMeasure m d)) :
    (∫⁻ t in Set.Icc (0 : ℝ) 1,
      ∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d),
        ‖(semiperiodicSchrodinger m d t f) p‖ₑ ^ (2 : ℝ)
          ∂(semiperiodicSpaceMeasure m d)) ^
      (1 / (2 : ℝ)) ≤
      ENNReal.ofReal 1 * semiperiodicSobolevENorm m d 0 f := by
  have hslice : ∀ t : ℝ,
      ∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin d),
        ‖(semiperiodicSchrodinger m d t f) p‖ₑ ^ (2 : ℝ) ∂(semiperiodicSpaceMeasure m d) =
      ‖f‖ₑ ^ (2 : ℝ) := by
    intro t
    have hn : ‖semiperiodicSchrodinger m d t f‖ₑ = ‖f‖ₑ :=
      (semiperiodicSchrodinger m d t).eNorm_map f
    rw [← hn, Lp.eNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, ← ENNReal.rpow_mul]
    norm_num
  simp_rw [hslice, setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul,
    mul_one]
  rw [← ENNReal.rpow_mul]
  norm_num

/-- **Sharpness of finite-time localization `[0, 1]`**: when `d = 0` and `m ≥ 1` (pure torus),
no global-in-time ($t \in \mathbb{R}$) Strichartz inequality holds for any finite `C` and any
regularity `α : ℝ`, as witnessed by the nonzero constant function `f = 1`. -/
theorem not_global_strichartz_pure_torus {m : ℕ} (_hm : 1 ≤ m) (q α : ℝ) (hq : 0 < q) :
    ¬ ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℂ 2 (semiperiodicSpaceMeasure m 0),
        (∫⁻ t : ℝ,
          ∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin 0),
            ‖(semiperiodicSchrodinger m 0 t f) p‖ₑ ^ q ∂(semiperiodicSpaceMeasure m 0)) ^
          (1 / q) ≤
          ENNReal.ofReal C * semiperiodicSobolevENorm m 0 α f := by
  rintro ⟨C, _, hbd⟩
  have hvol0 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
    have hpre := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
      (s := (Set.univ : Set (EuclideanSpace ℝ (Fin 0)))) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at hpre
    rw [← hpre]
    exact (Measure.pi_univ _).trans (by simp)
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) :=
    ⟨by rw [hvol0]; exact ENNReal.one_lt_top⟩
  let u₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 0))) :=
    (memLp_const (1 : ℂ) (p := 2)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 0))))).toLp _
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hn : ‖u₀‖ₑ = 1 := by
      dsimp only [u₀]
      rw [Lp.eNorm_toLp, eLpNorm_const' (1 : ℂ) two_ne_zero ENNReal.ofNat_ne_top]
      simp [hvol0]
    have : (‖u₀‖ₑ : ℝ≥0∞) = 0 := by rw [h0, eNorm_zero]
    rw [hn] at this
    exact one_ne_zero this
  let f : Lp ℂ 2 (semiperiodicSpaceMeasure m 0) := modeEmbed m 0 0 u₀
  have hf_ne : f ≠ 0 := by
    intro h0
    apply hu₀_ne
    have hnorm : ‖f‖ = ‖u₀‖ := (modeEmbed m 0 0).norm_map u₀
    rw [h0, norm_zero] at hnorm
    exact norm_eq_zero.mp hnorm.symm
  have hslice_zero : ∀ k : Fin m → ℤ, k ≠ 0 →
      (fun ξ : EuclideanSpace ℝ (Fin 0) ↦ (semiperiodicFourierL2 m 0 f : _ → ℂ) (k, ξ))
        =ᵐ[volume] 0 := by
    intro k hk
    refine (coeFn_semiperiodicFourierL2_slice m 0 f k).trans ?_
    have htm : torusMode m 0 k f = 0 := torusMode_modeEmbed_of_ne m 0 hk u₀
    rw [htm, map_zero]
    exact Lp.coeFn_zero ℂ 2 _
  have hae_zero :
      ∀ᵐ p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin 0) ∂semiperiodicDualMeasure m 0,
        p.1 ≠ 0 → (semiperiodicFourierL2 m 0 f : _ → ℂ) p = 0 := by
    rw [ae_iff]
    let S : Set ((Fin m → ℤ) × EuclideanSpace ℝ (Fin 0)) :=
      ⋃ k : Fin m → ℤ, ({k} : Set (Fin m → ℤ)) ×ˢ
        if hk : k = 0 then ∅ else
          toMeasurable volume {ξ : EuclideanSpace ℝ (Fin 0) |
            (semiperiodicFourierL2 m 0 f : _ → ℂ) (k, ξ) ≠ 0}
    have hsub : {p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin 0) |
          ¬(p.1 ≠ 0 → (semiperiodicFourierL2 m 0 f : _ → ℂ) p = 0)} ⊆ S := by
      rintro ⟨k, ξ⟩ hmem
      simp only [Set.mem_ofPred_eq, not_forall] at hmem
      refine Set.mem_iUnion.mpr ⟨k, rfl, ?_⟩
      simp only [hmem.1, ↓reduceDIte]
      exact subset_toMeasurable _ _ hmem.2
    have hnull : semiperiodicDualMeasure m 0 S = 0 := by
      rw [semiperiodicDualMeasure_def]
      refine measure_iUnion_null fun k ↦ ?_
      rw [Measure.prod_prod, Measure.count_singleton, one_mul]
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceDIte, measure_toMeasurable]
        simpa only [EventuallyEq, Pi.zero_apply] using ae_iff.mp (hslice_zero k hk)
    exact measure_mono_null hsub hnull
  have hfreq0 :
      ∀ (ξ : EuclideanSpace ℝ (Fin 0)), semiperiodicFreqSq (0 : Fin m → ℤ) ξ = 0 := by
    intro ξ
    have hξ : ξ = 0 := Subsingleton.elim _ _
    simp [semiperiodicFreqSq_def, hξ]
  have hschr : ∀ t : ℝ, semiperiodicSchrodinger m 0 t f = f := by
    intro t
    apply (semiperiodicFourierL2 m 0).injective
    refine Lp.ext ?_
    refine (coeFn_semiperiodicFourierL2_semiperiodicSchrodinger m 0 t f).trans ?_
    filter_upwards [hae_zero] with ⟨k, ξ⟩ hk
    by_cases hk0 : k = 0
    · subst hk0; simp [hfreq0 ξ]
    · simp [hk hk0]
  have hsob : semiperiodicSobolevENorm m 0 α f = ‖f‖ₑ := by
    rw [semiperiodicSobolevENorm_def]
    have hae : (fun p : (Fin m → ℤ) × EuclideanSpace ℝ (Fin 0) ↦
          (((1 + semiperiodicFreqSq p.1 p.2) ^ (α / 2) : ℝ) : ℂ) *
            semiperiodicFourierL2 m 0 f p)
        =ᵐ[semiperiodicDualMeasure m 0]
        (semiperiodicFourierL2 m 0 f : _ → ℂ) := by
      filter_upwards [hae_zero] with ⟨k, ξ⟩ hk
      by_cases hk0 : k = 0
      · subst hk0; simp [hfreq0 ξ]
      · simp [hk hk0]
    rw [eLpNorm_congr_ae hae, ← Lp.eNorm_def, (semiperiodicFourierL2 m 0).eNorm_map]
  have hspec := hbd f
  simp_rw [hschr] at hspec
  let c : ℝ≥0∞ :=
    ∫⁻ p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin 0), ‖f p‖ₑ ^ q
      ∂(semiperiodicSpaceMeasure m 0)
  have hc_pos : 0 < c := by
    by_contra hc0
    rw [not_lt, nonpos_iff_eq_zero] at hc0
    have hae_q : (fun p : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin 0) ↦ ‖f p‖ₑ ^ q)
        =ᵐ[semiperiodicSpaceMeasure m 0] 0 :=
      (lintegral_eq_zero_iff' ((Lp.aestronglyMeasurable f).eNorm.pow_const q)).mp hc0
    have hae_f : (f : UnitAddTorus (Fin m) × EuclideanSpace ℝ (Fin 0) → ℂ)
        =ᵐ[semiperiodicSpaceMeasure m 0] 0 := by
      filter_upwards [hae_q] with p hp
      dsimp only [Pi.zero_apply] at hp ⊢
      have h0 : ‖f p‖ₑ = 0 := by
        by_contra hne
        have hpos : 0 < ‖f p‖ₑ := pos_iff_ne_zero.mpr hne
        have : 0 < ‖f p‖ₑ ^ q := ENNReal.rpow_pos hpos (by simp)
        exact this.ne' hp
      exact eNorm_eq_zero.mp h0
    exact hf_ne (Lp.ext (hae_f.trans (Lp.coeFn_zero ℂ 2 _).symm))
  have hlhs_top :
      (∫⁻ _t : ℝ, c) ^ (1 / q) = ⊤ := by
    rw [lintegral_const, Real.volume_univ, ENNReal.mul_top hc_pos.ne',
      ENNReal.top_rpow_of_pos (one_div_pos.mpr hq)]
  have hrhs_lt : ENNReal.ofReal C * semiperiodicSobolevENorm m 0 α f < ⊤ := by
    rw [hsob]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (eNorm_lt_top (x := f))
  change (∫⁻ _t : ℝ, c) ^ (1 / q) ≤ _ at hspec
  rw [hlhs_top, top_le_iff] at hspec
  exact hrhs_lt.ne hspec

end PaperLib.SemiperiodicSchrodinger
