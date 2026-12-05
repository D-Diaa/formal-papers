/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Dirichlet
public import PaperLib.Analysis.PolydiscDirichletSpace.Basic

import PaperLib.Analysis.Complex.DiskSpace.BergmanProjection
import PaperLib.Analysis.PolydiscDirichletSpace.WeightedBergman
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Complex.PowerSeries.Polydisc

/-!
# Hardy and One-Dimensional Classical Identifications for Polydisc Dirichlet Spaces

This module establishes the $H^2(\mathbb{D}^n)$ Parseval identity, the canonical isometric
identification between `Complex.PolydiscDirichletSpace (0 : Fin n → ℝ)` and `PolydiscHardy 2 n`,
and the one-dimensional topological and isometric bridges to `Complex.DiskHardySpace 2` and
`Complex.DiskDirichletSpace 2`:

1. **Multivariate $H^2(\mathbb{D}^n)$ Parseval identity**:
   `PolydiscHardy.hasSum_norm_sq_taylorCoeffCLM`.
2. **Isometric Hardy identification $\mathcal{D}_{\vec{0}}(\mathbb{D}^n) \cong H^2(\mathbb{D}^n)$**:
   `Complex.PolydiscDirichletSpace.equivPolydiscHardyTwo`, `norm_equivPolydiscHardyTwo`, and
   `equivDiskHardySpaceTwo`.
3. **One-dimensional unweighted Dirichlet bridge $D^2(\mathbb{D}) \cong D_1(\mathbb{D})$**:
   `Complex.PolydiscDirichletSpace.equivDiskDirichletSpaceTwo`.

## Main declarations

* `PolydiscHardy.hasSum_norm_sq_taylorCoeffCLM`
* `Complex.PolydiscDirichletSpace.equivPolydiscHardyTwo`,
  `Complex.PolydiscDirichletSpace.equivPolydiscHardyTwo_apply_of_mem`,
  `Complex.PolydiscDirichletSpace.equivPolydiscHardyTwo_symm_apply_of_mem`,
  `Complex.PolydiscDirichletSpace.norm_equivPolydiscHardyTwo`
* `Complex.PolydiscDirichletSpace.equivDiskHardySpaceTwo`,
  `Complex.PolydiscDirichletSpace.equivDiskHardySpaceTwo_apply_of_mem`,
  `Complex.PolydiscDirichletSpace.equivDiskHardySpaceTwo_symm_apply_of_mem`
* `Complex.PolydiscDirichletSpace.equivDiskDirichletSpaceTwo`,
  `Complex.PolydiscDirichletSpace.equivDiskDirichletSpaceTwo_apply_of_mem`,
  `Complex.PolydiscDirichletSpace.equivDiskDirichletSpaceTwo_symm_apply_of_mem`
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex.PolydiscDirichletSpace

scoped instance instFactZeroLtTwoReal : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

scoped instance instFactOneLeTwoReal : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩

end Complex.PolydiscDirichletSpace

section PolydiscHardyParsevalAndEquiv

open scoped Complex.PolydiscDirichletSpace
open Complex

private lemma polydiscHardy_dilate_hasSum {n : ℕ} {f : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (unitPolydisc n)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : Fin n → ℕ ↦
        r ^ (2 * ∑ i, k i) * ‖Complex.holomorphicTaylorCoeff f 0 k‖ ^ 2)
      (polydiscRadialMean 2 f (fun _ ↦ r)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let ν₀ : Measure ℂ := (AddCircle.haarAddCircle (T := (1 : ℝ))).map PolydiscHardyCore.circleChar
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    (Measure.isProbabilityMeasure_map_iff PolydiscHardyCore.continuous_circleChar.aemeasurable).mpr
      inferInstance
  have hν₀_ball : ∀ᵐ z ∂ν₀, ‖z‖ ≤ 1 := by
    refine ae_iff.mpr ?_
    have hmeas_b : MeasurableSet (closedBall (0 : ℂ) 1) := measurableSet_closedBall
    have hset : {z : ℂ | ¬ ‖z‖ ≤ 1} = (closedBall (0 : ℂ) 1)ᶜ := by ext; simp
    rw [hset, Measure.map_apply PolydiscHardyCore.continuous_circleChar.measurable hmeas_b.compl]
    have hpre : PolydiscHardyCore.circleChar ⁻¹' (closedBall (0 : ℂ) 1)ᶜ = ∅ := by
      ext θ; simp [PolydiscHardyCore.norm_circleChar]
    rw [hpre, measure_empty]
  have hν₀_ortho : ∀ j k : ℕ, ∫ z : ℂ, star (z ^ j) * z ^ k ∂ν₀ = if j = k then 1 else 0 :=
    fun j k ↦ by
      rw [integral_map PolydiscHardyCore.continuous_circleChar.aemeasurable
        (by fun_prop : Continuous fun z : ℂ ↦ star (z ^ j) * z ^ k).aestronglyMeasurable]
      have heq : (fun θ : AddCircle (1 : ℝ) ↦
          star (PolydiscHardyCore.circleChar θ ^ j) * PolydiscHardyCore.circleChar θ ^ k) =
          fun θ ↦ (fourier (T := 1) ((k : ℤ) - (j : ℤ)) θ : ℂ) := funext fun θ ↦ by
        rw [PolydiscHardyCore.circleChar_pow, PolydiscHardyCore.circleChar_pow, Complex.star_def,
          ← fourier_neg, sub_eq_add_neg, fourier_add]
        exact mul_comm _ _
      rw [heq]
      by_cases hjk : j = k
      · subst hjk; simp [MeasureTheory.probReal_univ]
      · have hc := congrFun (fourierCoeff_const (T := (1 : ℝ)) (1 : ℂ)) (-((k : ℤ) - (j : ℤ)))
        rw [Pi.single_eq_of_ne (by omega)] at hc
        have h0 : ∫ θ : AddCircle (1 : ℝ), (fourier (T := 1) ((k : ℤ) - (j : ℤ)) θ : ℂ)
            ∂AddCircle.haarAddCircle = 0 := by
          simpa [fourierCoeff, fourier_neg, smul_eq_mul] using hc
        simpa [hjk] using h0
  have hpi_map : (polydiscTorusMeasure n).map (fun θ i ↦ PolydiscHardyCore.circleChar (θ i)) =
      Measure.pi (fun _ : Fin n ↦ ν₀) := by
    rw [polydiscTorusMeasure_def]
    exact Measure.pi_map_pi fun _ ↦ PolydiscHardyCore.continuous_circleChar.aemeasurable
  have hmeas_map : Measurable (fun (θ : Fin n → AddCircle (1 : ℝ)) i ↦
      PolydiscHardyCore.circleChar (θ i)) :=
    Measurable.of_eval fun i ↦
      PolydiscHardyCore.continuous_circleChar.measurable.comp (measurable_pi_apply i)
  have hmean_eq : polydiscRadialMean 2 f (fun _ ↦ r) =
      ∫ z : Fin n → ℂ, ‖f ((r : ℂ) • z)‖ ^ 2 ∂Measure.pi (fun _ : Fin n ↦ ν₀) := by
    rw [← hpi_map, integral_map hmeas_map.aemeasurable ?_]
    · simp only [polydiscRadialMean_def, Real.rpow_two]
      congr 1; funext θ
      have hpt : polydiscRadialPoint (fun _ ↦ r) θ =
          (r : ℂ) • fun i ↦ PolydiscHardyCore.circleChar (θ i) := by
        ext i; simp [polydiscRadialPoint_apply, PolydiscHardyCore.circleChar_def]
      rw [hpt]
    · have hsm : Continuous (fun z : Fin n → ℂ ↦ (r : ℂ) • z) :=
        continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
      have hS_meas : MeasurableSet (Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1) :=
        MeasurableSet.univ_pi fun _ ↦ measurableSet_closedBall
      have hf_cont : ContinuousOn (fun z : Fin n → ℂ ↦ ‖f ((r : ℂ) • z)‖ ^ 2)
          (Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1) :=
        ((hf.continuousOn.comp hsm.continuousOn fun z hz ↦
          mem_unitPolydisc_iff.mpr fun i ↦ by
            rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
            exact (mul_le_of_le_one_right hr0
              (mem_closedBall_zero_iff.mp (hz i trivial))).trans_lt hr1).norm.pow 2)
      have hpi_ae : ∀ᵐ z ∂Measure.pi (fun _ : Fin n ↦ ν₀),
          z ∈ Set.univ.pi fun _ : Fin n ↦ closedBall (0 : ℂ) 1 := by
        rw [ae_iff]
        refine (prob_compl_eq_zero_iff hS_meas).mpr ?_
        rw [Measure.pi_pi]
        refine Finset.prod_eq_one fun i _ ↦ (prob_compl_eq_zero_iff measurableSet_closedBall).mp ?_
        have hi : ν₀ {z | ¬‖z‖ ≤ 1} = 0 := ae_iff.mp hν₀_ball
        convert hi using 2; ext z; simp
      have hasm : AEStronglyMeasurable (fun z : Fin n → ℂ ↦ ‖f ((r : ℂ) • z)‖ ^ 2)
          (Measure.pi fun _ : Fin n ↦ ν₀) := by
        have h1 := hf_cont.aestronglyMeasurable (μ := Measure.pi fun _ : Fin n ↦ ν₀) hS_meas
        rwa [Measure.restrict_eq_self_of_ae_mem hpi_ae] at h1
      rwa [hpi_map]
  rw [hmean_eq]
  simpa [mul_assoc, mul_comm] using Complex.hasSum_norm_sq_dilate_pi (w := fun _ _ ↦ (1 : ℝ))
    (fun _ ↦ hν₀_prob) (fun _ ↦ hν₀_ball) (fun _ j k ↦ by simpa using hν₀_ortho j k) hf hr0 hr1

/-- **Parseval identity for `PolydiscHardy 2 n`**. -/
theorem PolydiscHardy.hasSum_norm_sq_taylorCoeffCLM {n : ℕ} (f : PolydiscHardy 2 n) :
    HasSum (fun k : Fin n → ℕ ↦ ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2) (‖f‖ ^ 2) := by
  have hdil : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      HasSum (fun k : Fin n → ℕ ↦
          r ^ (2 * ∑ i, k i) * ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2)
        (polydiscRadialMean 2 f (fun _ ↦ r)) := fun hr0 hr1 ↦ by
    simpa [PolydiscHardy.taylorCoeffCLM_apply] using
      polydiscHardy_dilate_hasSum f.differentiableOn hr0 hr1
  have hfin_le : ∀ A : Finset (Fin n → ℕ),
      ∑ k ∈ A, ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2 ≤ ‖f‖ ^ 2 := fun A ↦ by
    have hlim : Tendsto (fun r : ℝ ↦ ∑ k ∈ A,
        r ^ (2 * ∑ i, k i) * ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2) (𝓝[<] (1 : ℝ))
        (𝓝 (∑ k ∈ A, ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2)) := by
      have h1 : Tendsto (fun r : ℝ ↦ ∑ k ∈ A,
          r ^ (2 * ∑ i, k i) * ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2) (𝓝 (1 : ℝ))
          (𝓝 (∑ k ∈ A, (1 : ℝ) ^ (2 * ∑ i, k i) *
            ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2)) :=
        tendsto_finsetSum A fun k _ ↦
          ((continuous_pow (2 * ∑ i, k i)).mul continuous_const).tendsto 1
      simpa only [one_pow, one_mul] using h1.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    exact ((hdil hr0 hr1).summable.sum_le_tsum A (fun k _ ↦ by positivity)).trans
      ((hdil hr0 hr1).tsum_eq.le.trans (by
        simpa [Real.rpow_two] using
          PolydiscHardy.polydiscRadialMean_le_norm_rpow f fun _ ↦ ⟨hr0, hr1⟩))
  have hsum : Summable fun k : Fin n → ℕ ↦ ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  have htsum_le : ∑' k : Fin n → ℕ, ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    hsum.tsum_le_of_sum_le hfin_le
  have hnorm_le : ‖f‖ ^ 2 ≤ ∑' k : Fin n → ℕ, ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2 := by
    rw [show ‖f‖ ^ 2 = ‖f‖ ^ (2 : ℝ) by norm_cast, PolydiscHardy.norm_rpow_eq_iSup]
    have : Nonempty {r : Fin n → ℝ // ∀ i, r i ∈ Set.Ico (0 : ℝ) 1} :=
      ⟨⟨0, fun _ ↦ ⟨le_rfl, zero_lt_one⟩⟩⟩
    refine ciSup_le fun ⟨r, hr⟩ ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hr0 : r = fun _ ↦ (0 : ℝ) := Subsingleton.elim _ _
      simpa [hr0] using (hdil le_rfl zero_lt_one).tsum_eq.ge.trans (by simp)
    · let ρ : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r
      have hρ0 : 0 ≤ ρ := (hr ⟨0, hn⟩).1.trans (Finset.le_sup' r (Finset.mem_univ _))
      have hρ1 : ρ < 1 :=
        (Finset.sup'_lt_iff ⟨⟨0, hn⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ (hr i).2
      have hmono := PolydiscHardy.polydiscRadialMean_mono (by norm_num : (0 : ℝ) < 2)
        f.differentiableOn (fun i ↦ (hr i).1) (fun i ↦ Finset.le_sup' r (Finset.mem_univ i))
        (fun _ ↦ hρ1)
      have hle_sum : ∑' k : Fin n → ℕ, ρ ^ (2 * ∑ i, k i) *
          ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2 ≤
          ∑' k : Fin n → ℕ, ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2 :=
        (hdil hρ0 hρ1).summable.tsum_le_tsum (fun k ↦ mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ hρ0 hρ1.le)) hsum
      calc polydiscRadialMean 2 f r
          ≤ polydiscRadialMean 2 f (fun _ ↦ ρ) := hmono
        _ = ∑' k : Fin n → ℕ, ρ ^ (2 * ∑ i, k i) *
              ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2 := (hdil hρ0 hρ1).tsum_eq.symm
        _ ≤ ∑' k : Fin n → ℕ, ‖PolydiscHardy.taylorCoeffCLM 2 n k f‖ ^ 2 := hle_sum
  rw [← le_antisymm htsum_le hnorm_le]; exact hsum.hasSum

namespace Complex.PolydiscDirichletSpace

/-- Canonical linear and norm-preserving equivalence
`PolydiscDirichletSpace (0 : Fin n → ℝ) ≃ₗ[ℂ] PolydiscHardy 2 n`. -/
def equivPolydiscHardyTwo (n : ℕ) :
    PolydiscDirichletSpace (0 : Fin n → ℝ) ≃ₗ[ℂ] PolydiscHardy 2 n :=
  let toF : PolydiscDirichletSpace (0 : Fin n → ℝ) → PolydiscHardy 2 n := fun f ↦
    PolydiscHardy.mkOfDifferentiableOn f f.differentiableOn
      ((satisfiesPolydiscHardyBound_iff 2 n f).mpr ⟨‖f‖ ^ 2, fun r hr ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have hr0 : r = fun _ ↦ (0 : ℝ) := Subsingleton.elim _ _
          have h0 : polydiscRadialMean 2 f r = ‖f 0‖ ^ 2 := by
            rw [hr0]; simp [polydiscRadialMean_def, Subsingleton.elim (polydiscRadialPoint _ _) 0]
          have h0_le : ‖f 0‖ ^ 2 ≤ ‖f‖ ^ 2 := by
            rw [norm_sq_eq_tsum f, tsum_eq_single (0 : Fin 0 → ℕ) fun k hk ↦
              absurd (Subsingleton.elim k 0) hk, ← taylorCoeff_zero_mode f,
              polydiscDirichletWeight_zero_mode, one_mul]
          exact h0.trans_le h0_le
        · let ρ : ℝ := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ r
          have hρ0 : 0 ≤ ρ := (hr ⟨0, hn⟩).1.trans (Finset.le_sup' r (Finset.mem_univ _))
          have hρ1 : ρ < 1 :=
            (Finset.sup'_lt_iff ⟨⟨0, hn⟩, Finset.mem_univ _⟩).mpr fun i _ ↦ (hr i).2
          have hsum_f : Summable fun k : Fin n → ℕ ↦ ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 := by
            simpa [polydiscDirichletWeight_zero] using f.summable_weight_mul_sq
          refine (PolydiscHardy.polydiscRadialMean_mono (by norm_num : (0 : ℝ) < 2)
            f.differentiableOn (fun i ↦ (hr i).1)
            (fun i ↦ Finset.le_sup' r (Finset.mem_univ i)) (fun _ ↦ hρ1)).trans ?_
          rw [← (polydiscHardy_dilate_hasSum f.differentiableOn hρ0 hρ1).tsum_eq,
            norm_sq_eq_tsum f]
          have h1 : ∀ k : Fin n → ℕ,
              ρ ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 ≤
                ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 := fun k ↦
            mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hρ0 hρ1.le)
          have hsum_l : Summable fun k : Fin n → ℕ ↦
              ρ ^ (2 * ∑ i, k i) * ‖holomorphicTaylorCoeff f 0 k‖ ^ 2 :=
            hsum_f.of_nonneg_of_le (fun _ ↦ by positivity) h1
          exact (hsum_l.tsum_le_tsum h1 hsum_f).trans_eq (by
            refine tsum_congr fun k ↦ ?_; simp [taylorCoeff_def, polydiscDirichletWeight_zero])⟩)
  { toFun := toF
    invFun := fun g ↦ mkOfDifferentiableOn 0 g g.differentiableOn (by
      simpa [PolydiscHardy.taylorCoeffCLM_apply, polydiscDirichletWeight_zero] using
        (PolydiscHardy.hasSum_norm_sq_taylorCoeffCLM g).summable)
    map_add' := fun _ _ ↦ by ext z hz; simp [toF, hz]
    map_smul' := fun _ _ ↦ by ext z hz; simp [toF, hz]
    left_inv := fun _ ↦ by ext z hz; simp [toF, hz]
    right_inv := fun _ ↦ by
      apply PolydiscHardy.ext; intro z hz; simp [toF, hz] }

@[simp, grind =]
theorem equivPolydiscHardyTwo_apply_of_mem {n : ℕ}
    (f : PolydiscDirichletSpace (0 : Fin n → ℝ))
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    equivPolydiscHardyTwo n f z = f z := by
  dsimp [equivPolydiscHardyTwo]; simp [hz]

@[simp, grind =]
theorem equivPolydiscHardyTwo_symm_apply_of_mem {n : ℕ}
    (g : PolydiscHardy 2 n)
    {z : Fin n → ℂ} (hz : z ∈ unitPolydisc n) :
    (equivPolydiscHardyTwo n).symm g z = g z := by
  dsimp [equivPolydiscHardyTwo]; simp [hz]

theorem norm_equivPolydiscHardyTwo {n : ℕ}
    (f : PolydiscDirichletSpace (0 : Fin n → ℝ)) :
    ‖equivPolydiscHardyTwo n f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (PolydiscHardy.norm_nonneg _) (norm_nonneg _),
    ← (PolydiscHardy.hasSum_norm_sq_taylorCoeffCLM (equivPolydiscHardyTwo n f)).tsum_eq,
    norm_sq_eq_tsum f]
  congr 1; funext k
  have heq : ((equivPolydiscHardyTwo n f : PolydiscHardy 2 n) : (Fin n → ℂ) → ℂ) =ᶠ[𝓝 0] f := by
    filter_upwards [(isOpen_unitPolydisc n).mem_nhds (zero_mem_unitPolydisc n)] with z hz
    exact equivPolydiscHardyTwo_apply_of_mem f hz
  rw [PolydiscHardy.taylorCoeffCLM_apply, taylorCoeff_def, polydiscDirichletWeight_zero, one_mul]
  have htc : holomorphicTaylorCoeff ((equivPolydiscHardyTwo n f : PolydiscHardy 2 n) :
      (Fin n → ℂ) → ℂ) 0 k = holomorphicTaylorCoeff f 0 k := by
    simp only [holomorphicTaylorCoeff_def]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [(Filter.EventuallyEq.iteratedFDeriv ℂ heq (∑ j, k j)).eq_of_nhds]
  rw [htc]

/-- Canonical 1D linear isometric equivalence
`PolydiscDirichletSpace (0 : Fin 1 → ℝ) ≃ₗᵢ[ℂ] DiskHardySpace 2`. -/
def equivDiskHardySpaceTwo :
    PolydiscDirichletSpace (0 : Fin 1 → ℝ) ≃ₗᵢ[ℂ] DiskHardySpace 2 :=
  { toLinearEquiv := (equivPolydiscHardyTwo 1).trans
      { toFun := fun g ↦ ⟨g⟩, invFun := fun f ↦ f.toPolydisc
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    norm_map' := fun f ↦ by
      change ‖(⟨equivPolydiscHardyTwo 1 f⟩ : DiskHardySpace 2)‖ = ‖f‖
      exact norm_equivPolydiscHardyTwo f }

@[simp, grind =]
theorem equivDiskHardySpaceTwo_apply_of_mem (f : PolydiscDirichletSpace (0 : Fin 1 → ℝ))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    equivDiskHardySpaceTwo f w = f (fun _ ↦ w) := by
  change equivPolydiscHardyTwo 1 f (fun _ ↦ w) = f (fun _ ↦ w)
  exact equivPolydiscHardyTwo_apply_of_mem f
    (mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw)

@[simp, grind =]
theorem equivDiskHardySpaceTwo_symm_apply_of_mem (g : DiskHardySpace 2)
    {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    equivDiskHardySpaceTwo.symm g z = g (z 0) := by
  change (equivPolydiscHardyTwo 1).symm g.toPolydisc z = g.toPolydisc (fun _ ↦ z 0)
  rw [equivPolydiscHardyTwo_symm_apply_of_mem _ hz,
    show (fun _ : Fin 1 ↦ z 0) = z from funext fun i ↦ by fin_cases i; rfl]

/-- Canonical 1D `ContinuousLinearEquiv` `DiskDirichletSpace 2 ≃L[ℂ]
PolydiscDirichletSpace (1 : Fin 1 → ℝ)`. -/
def equivDiskDirichletSpaceTwo :
    DiskDirichletSpace 2 ≃L[ℂ] PolydiscDirichletSpace (1 : Fin 1 → ℝ) :=
  let eFin1 : (Fin 1 → ℕ) ≃ ℕ :=
    { toFun := fun k ↦ k 0, invFun := fun m _ ↦ m
      left_inv := fun k ↦ funext fun i ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  have h1d_coeff : ∀ {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball (0 : ℂ) 1))
      (c : ℕ → ℂ) (hc : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun m : ℕ ↦ c m * w ^ m) (h w))
      (k : Fin 1 → ℕ),
      holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ h (z 0)) 0 k = c (k 0) :=
    fun {h} hh c hc k ↦ by
      have hdiff : DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ h (z 0)) (unitPolydisc 1) :=
        hh.comp (differentiable_apply 0).differentiableOn fun _ hz ↦
          mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
      have hex := existsUnique_hasSum_monomial_of_isCompleteReinhardt ⟨0, zero_mem_unitPolydisc 1⟩
        (isOpen_unitPolydisc 1) (isCompleteReinhardt_unitPolydisc 1) hdiff
      have h1 : ∀ z ∈ unitPolydisc 1, HasSum (fun α : Fin 1 → ℕ ↦
          (∏ j, z j ^ α j) • holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ h (z 0)) 0 α)
          (h (z 0)) := fun _ hz ↦
        hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
          (isOpen_unitPolydisc 1) (isCompleteReinhardt_unitPolydisc 1) hdiff hz
      have h2 : ∀ z ∈ unitPolydisc 1, HasSum (fun α : Fin 1 → ℕ ↦
          (∏ j, z j ^ α j) • c (α 0)) (h (z 0)) := fun z hz ↦ by
        have hz0 : z 0 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
        refine (eFin1.hasSum_iff.mpr (hc (z 0) hz0)).congr_fun fun m ↦ ?_
        simp [eFin1, smul_eq_mul, mul_comm]
      exact congrFun (hex.unique h1 h2) k
  have hcoeff_f : ∀ (f : DiskDirichletSpace 2) (k : Fin 1 → ℕ),
      holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ f (z 0)) 0 k =
        DiskDirichletSpace.taylorCoeffCLM 2 (k 0) f := fun f k ↦
    h1d_coeff f.differentiableOn (fun m ↦ DiskDirichletSpace.taylorCoeffCLM 2 m f)
      (fun _ hw ↦ f.hasSum_taylorCoeffCLM_mul_pow hw) k
  have hcoeff_g : ∀ (g : PolydiscDirichletSpace (1 : Fin 1 → ℝ)) (m : ℕ),
      (m.factorial : ℂ)⁻¹ * iteratedDeriv m (fun w : ℂ ↦ g (fun _ ↦ w)) 0 =
        taylorCoeff g (fun _ ↦ m) := fun g m ↦ by
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ g (fun _ ↦ w)) (ball (0 : ℂ) 1) :=
      g.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
        fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
    have h1 := h1d_coeff hdiff
      (fun k ↦ (k.factorial : ℂ)⁻¹ * iteratedDeriv k (fun w : ℂ ↦ g (fun _ ↦ w)) 0)
      (fun w hw ↦ (Complex.hasSum_taylorSeries_on_ball hdiff hw).congr_fun fun k ↦ by
        simp only [sub_zero, smul_eq_mul]; ring) (fun _ ↦ m)
    have h2 := h1d_coeff hdiff (fun k ↦ taylorCoeff g (fun _ ↦ k))
      (fun w hw ↦ by
        have hmem1 : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
          mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
        have hg := g.hasSum_taylorCoeff_mul_prod_pow hmem1
        refine (eFin1.symm.hasSum_iff.mpr hg).congr_fun fun k ↦ ?_
        simp [eFin1, mul_comm]) (fun _ ↦ m)
    exact h1.symm.trans h2
  have htsum_d : ∀ f : DiskDirichletSpace 2,
      Summable (fun k : Fin 1 → ℕ ↦
        polydiscDirichletWeight (1 : Fin 1 → ℝ) k *
          ‖holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ f (z 0)) 0 k‖ ^ 2) ∧
      (1 / 2 : ℝ) * ∑' k : Fin 1 → ℕ,
        polydiscDirichletWeight (1 : Fin 1 → ℝ) k *
          ‖holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ f (z 0)) 0 k‖ ^ 2 ≤ ‖f‖ ^ 2 ∧
      ‖f‖ ^ 2 ≤ ∑' k : Fin 1 → ℕ,
        polydiscDirichletWeight (1 : Fin 1 → ℝ) k *
          ‖holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ f (z 0)) 0 k‖ ^ 2 := fun f ↦ by
    have hbd := DiskBergmanSpace.summable_norm_sq_taylorCoeffCLM f.derivBergman
    have hts := DiskBergmanSpace.tsum_norm_sq_taylorCoeffCLM f.derivBergman
    have hnorm : ‖f‖ ^ 2 = ‖f 0‖ ^ 2 + ‖f.derivBergman‖ ^ 2 := by
      simpa [Real.rpow_two] using f.norm_rpow_eq
    have hterm : ∀ m : ℕ, ‖DiskBergmanSpace.taylorCoeffCLM 2 m f.derivBergman‖ ^ 2 / ((m : ℝ) + 1) =
        ((m : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (m + 1) f‖ ^ 2 := fun m ↦ by
      rw [DiskDirichletSpace.taylorCoeffCLM_derivBergman, norm_mul, mul_pow,
        show ‖((m : ℂ) + 1)‖ = ‖((m + 1 : ℕ) : ℂ)‖ from by push_cast; rfl, Complex.norm_natCast]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      push_cast; field_simp [hm1.ne']
    have hshift : Summable fun m : ℕ ↦
        ((m : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (m + 1) f‖ ^ 2 := hbd.congr hterm
    have hts_eq : ‖f.derivBergman‖ ^ 2 =
        ∑' m : ℕ, ((m : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (m + 1) f‖ ^ 2 := by
      rw [← hts]; exact tsum_congr hterm
    have hshift2 : Summable fun m : ℕ ↦
        (((m + 1 : ℕ) : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (m + 1) f‖ ^ 2 := by
      refine (hshift.mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
      have hle : (((m + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) := by push_cast; linarith
      calc (((m + 1 : ℕ) : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (m + 1) f‖ ^ 2
          ≤ (2 * ((m : ℝ) + 1)) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (m + 1) f‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = 2 * (((m : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (m + 1) f‖ ^ 2) := by ring
    have hfull : Summable fun m : ℕ ↦
        ((m : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 m f‖ ^ 2 :=
      (summable_nat_add_iff 1).mp hshift2
    have hfull_fin : Summable fun k : Fin 1 → ℕ ↦
        polydiscDirichletWeight (1 : Fin 1 → ℝ) k *
          ‖holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ f (z 0)) 0 k‖ ^ 2 := by
      have h1 : Summable fun k : Fin 1 → ℕ ↦
          ((k 0 : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (k 0) f‖ ^ 2 :=
        (Equiv.summable_iff eFin1).mpr hfull
      exact h1.congr fun k ↦ by rw [hcoeff_f]; simp [polydiscDirichletWeight_def]
    have htsum_eq : ∑' k : Fin 1 → ℕ, polydiscDirichletWeight (1 : Fin 1 → ℝ) k *
        ‖holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ f (z 0)) 0 k‖ ^ 2 =
        ∑' m : ℕ, ((m : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 m f‖ ^ 2 := by
      rw [← eFin1.symm.tsum_eq]
      exact tsum_congr fun m ↦ by rw [hcoeff_f]; simp [polydiscDirichletWeight_def, eFin1]
    have hsplit := hfull.tsum_eq_zero_add
    have hc0 : ‖DiskDirichletSpace.taylorCoeffCLM 2 0 f‖ ^ 2 = ‖f 0‖ ^ 2 := by simp
    have hlow : ‖f.derivBergman‖ ^ 2 ≤
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) + 1) * ‖DiskDirichletSpace.taylorCoeffCLM 2 (m + 1) f‖ ^ 2 :=
      hts_eq ▸ hshift.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right (by push_cast; linarith)
        (sq_nonneg _)) hshift2
    have hhigh : ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) + 1) *
        ‖DiskDirichletSpace.taylorCoeffCLM 2 (m + 1) f‖ ^ 2 ≤ 2 * ‖f.derivBergman‖ ^ 2 := by
      rw [hts_eq, ← tsum_mul_left]
      exact hshift2.tsum_le_tsum (fun m ↦ by
        have hle : (((m + 1 : ℕ) : ℝ) + 1) ≤ 2 * ((m : ℝ) + 1) := by push_cast; linarith
        exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_eq (by ring)) (hshift.mul_left 2)
    refine ⟨hfull_fin, ?_, ?_⟩
    · rw [htsum_eq, hsplit, hc0]; simp only [Nat.cast_zero, zero_add, one_mul]
      linarith [hnorm, hhigh, sq_nonneg ‖f 0‖]
    · rw [htsum_eq, hsplit, hc0]; simp only [Nat.cast_zero, zero_add, one_mul]
      linarith [hnorm, hlow]
  have hmem_inv : ∀ g : PolydiscDirichletSpace (1 : Fin 1 → ℝ),
      MemLp (deriv (fun w : ℂ ↦ g (fun _ ↦ w))) (ENNReal.ofReal 2) diskAreaMeasure := fun g ↦ by
    let h_fun : ℂ → ℂ := fun w ↦ g (fun _ ↦ w)
    have hdiff : DifferentiableOn ℂ h_fun (ball (0 : ℂ) 1) :=
      g.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
        fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
    have hderiv_diff :
        DifferentiableOn ℂ (fun z : Fin 1 → ℂ ↦ deriv h_fun (z 0)) (unitPolydisc 1) :=
      (DifferentiableOn.deriv hdiff isOpen_ball).comp (differentiable_apply 0).differentiableOn
        fun _ hz ↦ mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
    have hcoeff_dh : ∀ k : Fin 1 → ℕ,
        holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ deriv h_fun (z 0)) 0 k =
          (((k 0 : ℕ) + 1 : ℕ) : ℂ) * taylorCoeff g (fun _ ↦ k 0 + 1) := fun k ↦
      h1d_coeff (DifferentiableOn.deriv hdiff isOpen_ball)
        (fun m ↦ (((m + 1 : ℕ) : ℂ) * taylorCoeff g (fun _ ↦ m + 1)))
        (fun w hw ↦ (Complex.hasSum_taylorSeries_on_ball (DifferentiableOn.deriv hdiff isOpen_ball)
          hw).congr_fun fun m ↦ by
            rw [← congrFun (iteratedDeriv_succ' (f := h_fun) (n := m)) 0]
            have heq := hcoeff_g g (m + 1)
            rw [Nat.factorial_succ] at heq
            have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
            have hfac_m : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
            calc (((m + 1 : ℕ) : ℂ) * taylorCoeff g (fun _ ↦ m + 1)) * w ^ m
                = (((m + 1 : ℕ) : ℂ) * ((((m + 1) * m.factorial : ℕ) : ℂ)⁻¹ *
                    iteratedDeriv (m + 1) h_fun 0)) * w ^ m := by rw [← heq]
              _ = (m.factorial : ℂ)⁻¹ • (w - 0) ^ m • iteratedDeriv (m + 1) h_fun 0 := by
                  simp only [smul_eq_mul, sub_zero, Nat.cast_mul]; field_simp [hm1, hfac_m]) k
    have hsum_g : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * ‖taylorCoeff g (fun _ ↦ m)‖ ^ 2 :=
      ((Equiv.summable_iff eFin1.symm).mpr g.summable_weight_mul_sq).congr fun m ↦ by
        simp [polydiscDirichletWeight_def, eFin1, taylorCoeff_def]
    have hsum_b : Summable fun k : Fin 1 → ℕ ↦
        PolydiscWeightedBergmanSpace.bergmanMonomialWeight (0 : Fin 1 → ℝ) k *
          ‖holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ deriv h_fun (z 0)) 0 k‖ ^ 2 := by
      have hsum_m : Summable fun m : ℕ ↦
          ((m : ℝ) + 1)⁻¹ * ‖((m + 1 : ℕ) : ℂ) * taylorCoeff g (fun _ ↦ m + 1)‖ ^ 2 := by
        refine ((summable_nat_add_iff 1).mpr hsum_g).of_nonneg_of_le (fun _ ↦ by positivity)
          fun m ↦ ?_
        rw [norm_mul, mul_pow, Complex.norm_natCast]
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [show ((m : ℝ) + 1)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2 * ‖taylorCoeff g (fun _ ↦ m + 1)‖ ^ 2)
          = ((m : ℝ) + 1) * ‖taylorCoeff g (fun _ ↦ m + 1)‖ ^ 2 from by
            push_cast; field_simp [hm1.ne']]
        exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (sq_nonneg _)
      have hsum_k : Summable fun k : Fin 1 → ℕ ↦
          ((k 0 : ℝ) + 1)⁻¹ * ‖((k 0 + 1 : ℕ) : ℂ) * taylorCoeff g (fun _ ↦ k 0 + 1)‖ ^ 2 :=
        (Equiv.summable_iff eFin1).mpr hsum_m
      refine hsum_k.congr fun k ↦ ?_
      rw [hcoeff_dh]
      have hbw : PolydiscWeightedBergmanSpace.bergmanMonomialWeight (0 : Fin 1 → ℝ) k =
          ((k 0 : ℝ) + 1)⁻¹ := by
        rw [PolydiscWeightedBergmanSpace.bergmanMonomialWeight_def, Fin.prod_univ_one]
        simp only [Pi.zero_apply, add_zero]
        have hkpos : (0 : ℝ) < (k 0 : ℝ) + 1 := by positivity
        rw [show (0 : ℝ) + 2 = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
          Real.Gamma_one, mul_one,
          show (k 0 : ℝ) + 2 = ((k 0 : ℝ) + 1) + 1 by ring,
          Real.Gamma_add_one hkpos.ne']
        have hg_ne : Real.Gamma ((k 0 : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos hkpos).ne'
        field_simp [hkpos.ne', hg_ne]
      rw [hbw]
    have hmem_pi := PolydiscWeightedBergmanSpace.memLp_of_summable_bergman
      (fun _ ↦ by norm_num : ∀ _ : Fin 1, (-1 : ℝ) < 0) hderiv_diff hsum_b
    have heq_m : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℂ).symm
        (weightedDiskProbMeasure 0) (polydiscWeightedAreaMeasure (0 : Fin 1 → ℝ)) := by
      rw [polydiscWeightedAreaMeasure_def]
      exact (MeasureTheory.measurePreserving_funUnique (weightedDiskProbMeasure 0) (Fin 1)).symm
    have hprob := hmem_pi.comp_measurePreserving heq_m
    have hw0 : weightedDiskProbMeasure 0 = diskAreaMeasure := by
      rw [weightedDiskProbMeasure_eq_of_gt (by norm_num), weightedDiskAreaMeasure_zero]; simp
    rw [hw0] at hprob
    rwa [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num]
  let lin : DiskDirichletSpace 2 ≃ₗ[ℂ] PolydiscDirichletSpace (1 : Fin 1 → ℝ) :=
    { toFun := fun f ↦ mkOfDifferentiableOn (1 : Fin 1 → ℝ) (fun z ↦ f (z 0))
        (f.differentiableOn.comp (differentiable_apply 0).differentiableOn fun _ hz ↦
          mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0))
        (htsum_d f).1
      invFun := fun g ↦ DiskDirichletSpace.mkOfDifferentiableOn 2 (fun w ↦ g (fun _ ↦ w))
        (g.differentiableOn.comp (differentiable_pi.mpr fun _ ↦ differentiable_id).differentiableOn
          fun _ hw ↦ mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw)
        (hmem_inv g)
      map_add' := fun _ _ ↦ by ext z hz; simp [hz]
      map_smul' := fun _ _ ↦ by ext z hz; simp [hz]
      left_inv := fun _ ↦ by
        ext w hw
        have hm1 : (fun _ : Fin 1 ↦ w) ∈ unitPolydisc 1 :=
          mem_unitPolydisc_iff.mpr fun _ ↦ mem_ball_zero_iff.mp hw
        simp [DiskDirichletSpace.mkOfDifferentiableOn_apply_of_mem, hm1, hw]
      right_inv := fun _ ↦ by
        ext z hz
        have hz0 : z 0 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hz 0)
        simp [mkOfDifferentiableOn_apply_of_mem,
          DiskDirichletSpace.mkOfDifferentiableOn_apply_of_mem,
          hz, hz0, show (fun _ : Fin 1 ↦ z 0) = z from funext fun i ↦ by fin_cases i; rfl] }
  have hnorm_bd : ∀ f : DiskDirichletSpace 2,
      (1 / 2 : ℝ) * ‖lin f‖ ^ 2 ≤ ‖f‖ ^ 2 ∧ ‖f‖ ^ 2 ≤ ‖lin f‖ ^ 2 := fun f ↦ by
    have hsq : ‖lin f‖ ^ 2 = ∑' k : Fin 1 → ℕ, polydiscDirichletWeight (1 : Fin 1 → ℝ) k *
        ‖holomorphicTaylorCoeff (fun z : Fin 1 → ℂ ↦ f (z 0)) 0 k‖ ^ 2 := by
      rw [norm_sq_eq_tsum (lin f)]
      exact tsum_congr fun k ↦ by simp [lin]
    rw [hsq]; exact ⟨(htsum_d f).2.1, (htsum_d f).2.2⟩
  let toCLM := LinearMap.mkContinuous lin.toLinearMap (Real.sqrt 2) fun f ↦ by
    change ‖lin f‖ ≤ Real.sqrt 2 * ‖f‖
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
      Real.sq_sqrt (by norm_num)]
    linarith [(hnorm_bd f).1]
  let invCLM := LinearMap.mkContinuous lin.symm.toLinearMap 1 fun g ↦ by
    change ‖lin.symm g‖ ≤ 1 * ‖g‖
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h2 := (hnorm_bd (lin.symm g)).2; rw [lin.apply_symm_apply] at h2; exact h2
  { toLinearEquiv := lin, continuous_toFun := toCLM.continuous
    continuous_invFun := invCLM.continuous }

@[simp, grind =]
theorem equivDiskDirichletSpaceTwo_apply_of_mem (f : DiskDirichletSpace 2)
    {z : Fin 1 → ℂ} (hz : z ∈ unitPolydisc 1) :
    equivDiskDirichletSpaceTwo f z = f (z 0) := by
  dsimp [equivDiskDirichletSpaceTwo]
  exact mkOfDifferentiableOn_apply_of_mem _ _ _ _ hz

@[simp, grind =]
theorem equivDiskDirichletSpaceTwo_symm_apply_of_mem
    (g : PolydiscDirichletSpace (1 : Fin 1 → ℝ)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    equivDiskDirichletSpaceTwo.symm g w = g (fun _ ↦ w) := by
  dsimp [equivDiskDirichletSpaceTwo, ContinuousLinearEquiv.symm, LinearEquiv.symm]
  exact DiskDirichletSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ hw

end Complex.PolydiscDirichletSpace

end PolydiscHardyParsevalAndEquiv
