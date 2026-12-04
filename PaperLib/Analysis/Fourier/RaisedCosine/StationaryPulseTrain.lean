module

public import PaperLib.Analysis.Fourier.RaisedCosine.Autocorrelation
public import PaperLib.Analysis.Fourier.RaisedCosine.PulseTrain
public import PaperLib.Probability.StochasticProcess.StationaryField
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Random-Epoch Stationarized Raised-Cosine Pulse Trains

This module constructs the Proakis random-epoch stationarization of a linearly modulated
raised-cosine pulse train by pairing the symbol sequence `{I_k}_{k ∈ ℤ}` on `(Ω, P)` with an
independent uniform timing epoch `Θ ~ Uniform(0, Ts]` on
`(ℝ, TauCeti.Probability.uniformMeasure 0 Ts)`.

To guarantee joint measurability in `(t, ω, θ) : ℝ × (Ω × ℝ)` across all roll-off factors
`β ∈ [0, 1]` (so that evaluating the waveform along continuous random multipath delays preserves
joint measurability), `PaperLib.Fourier.raisedCosineStationaryTrain` is defined pointwise as
`limUnder atTop` of the dyadic partial sums over `[-4^j, 4^j]` formed from Borel-measurable
representatives of the symbols `{I_k}`. Under `[IsProbabilityMeasure P]` and symbol
orthonormality, this jointly measurable process agrees `P ⊗ uniformMeasure 0 Ts`-almost everywhere
at every time `t` with the unconditional Hilbert-space orthogonal series
`PaperLib.Fourier.raisedCosineStationaryTrainLp`.

## Main declarations

* `PaperLib.Fourier.memLp_raisedCosinePulseTerm_prod`,
  `PaperLib.Fourier.memLp_raisedCosinePulseTrainPartial_prod`:
  $L^2(P \otimes \mathrm{Uniform}(0, T_s])$ membership of single pulse terms and finite partial
  sums.
* `PaperLib.Fourier.raisedCosineStationaryTrainLp`,
  `PaperLib.Fourier.raisedCosineStationaryTrainLp_def`,
  `PaperLib.Fourier.raisedCosineStationaryTrain`,
  `PaperLib.Fourier.raisedCosineStationaryTrain_def`,
  `PaperLib.Fourier.measurable_raisedCosineStationaryTrain`,
  `PaperLib.Fourier.raisedCosineStationaryTrain_ae_eq_lp`,
  `PaperLib.Fourier.memLp_raisedCosineStationaryTrain`,
  `PaperLib.Fourier.tendsto_raisedCosinePulseTrainPartial_prod_lp`: $L^2$-limit class, jointly
  measurable dyadic-limit representative, a.e. identification with the $L^2$ limit, $L^2$
  membership, and mean-square convergence of symmetric partial sums.
* `PaperLib.Fourier.integral_raisedCosineStationaryTrain_eq_zero`,
  `PaperLib.Fourier.integral_raisedCosineStationaryTrain_mul`,
  `PaperLib.Fourier.integral_raisedCosineStationaryTrain_sq`,
  `PaperLib.Fourier.isWeaklyStationaryField_raisedCosineStationaryTrain`,
  `PaperLib.Fourier.tendsto_raisedCosineStationaryTrain_meanSquare_continuous`: zero mean, Proakis
  autocorrelation identity `E[X(t₁) X(t₂)] = raisedCosineAutocorr Ts β (t₁ - t₂)`, constant
  variance `1 - β / 4`, `ProbabilityTheory.IsWeaklyStationaryField` instantiation, and
  mean-square continuity.

## References

* Vladimir I. Bogachev, *Measure Theory*, Springer, 2007,
  DOI: `10.1007/978-3-540-34514-5`.
* Loukas Grafakos, *Classical Fourier Analysis*, Springer, 2014,
  DOI: `10.1007/978-1-4939-1194-3`.
* W. A. Gardner and L. E. Franks, *Characterization of cyclostationary random signal processes*,
  IEEE Transactions on Information Theory 21(1), 4–14 (1975),
  DOI: `10.1109/tit.1975.1055338`.
* William A. Gardner, *The spectral correlation theory of cyclostationary time-series*,
  Signal Processing 11(1), 13–36 (1986), DOI: `10.1016/0165-1684(86)90092-7`.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory TauCeti.Probability
open scoped ENNReal InnerProductSpace Real Topology

namespace PaperLib.Fourier

/-! ### 1. $L^2(P \otimes \mathrm{Uniform}(0, T_s])$ Orthogonal Series -/

/-- Each pulse-train summand `(ω, θ) ↦ I k ω * raisedCosinePulse Ts β (t - k * Ts - θ)` lies in
`L²(P ⊗ uniformMeasure 0 Ts)`. -/
theorem memLp_raisedCosinePulseTerm_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (k : ℤ) (t : ℝ) :
    MemLp (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2))
      2 (P.prod (uniformMeasure 0 Ts)) := by
  have _ : IsProbabilityMeasure (uniformMeasure 0 Ts) :=
    isProbabilityMeasure_uniformMeasure hTs
  have hmeas_I : AEStronglyMeasurable (fun p : Ω × ℝ ↦ I k p.1)
      (P.prod (uniformMeasure 0 Ts)) :=
    (hImem k).aestronglyMeasurable.comp_fst
  have hcont_g : Continuous (fun θ : ℝ ↦ raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)) :=
    (continuous_raisedCosinePulse hTs hβ₀ hβ₁).comp (continuous_const.sub continuous_id)
  have hmeas_g : AEStronglyMeasurable
      (fun p : Ω × ℝ ↦ raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2))
      (P.prod (uniformMeasure 0 Ts)) :=
    (hcont_g.measurable.comp measurable_snd).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq (hmeas_I.mul hmeas_g)).mpr ?_
  have hg_int : Integrable (fun θ : ℝ ↦ raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) ^ 2)
      (uniformMeasure 0 Ts) := by
    refine (integrable_const ((π / 2) ^ 2)).mono'
      (hcont_g.pow 2).aestronglyMeasurable (.of_forall fun θ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hb := abs_raisedCosinePulse_le Ts β (t - (k : ℝ) * Ts - θ)
    gcongr
  exact ((hImem k).integrable_sq.mul_prod hg_int).congr
    (.of_forall fun p ↦ by simp only [Pi.mul_apply]; ring)

/-- Every symmetric finite partial sum `(ω, θ) ↦ raisedCosinePulseTrainPartial Ts β I N t θ ω`
belongs to `L²(P ⊗ uniformMeasure 0 Ts)`. -/
theorem memLp_raisedCosinePulseTrainPartial_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (N : ℕ) (t : ℝ) :
    MemLp (fun p : Ω × ℝ ↦ raisedCosinePulseTrainPartial Ts β I N t p.2 p.1) 2
      (P.prod (uniformMeasure 0 Ts)) := by
  have heq : (fun p : Ω × ℝ ↦ raisedCosinePulseTrainPartial Ts β I N t p.2 p.1) =
      fun p : Ω × ℝ ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2) := by
    ext p
    simp [raisedCosinePulseTrainPartial_apply]
  rw [heq]
  exact memLp_finsetSum _ fun k _ ↦ memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t

/-- $L^2(P \otimes \mathrm{Uniform}(0, T_s])$ class of the random-epoch stationarized pulse train
at time `t`. -/
def raisedCosineStationaryTrainLp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t : ℝ) :
    Lp ℝ 2 (P.prod (uniformMeasure 0 Ts)) :=
  ∑' k : ℤ, (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
    (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2))

/-- Definitional formula for `PaperLib.Fourier.raisedCosineStationaryTrainLp`. -/
theorem raisedCosineStationaryTrainLp_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t : ℝ) :
    raisedCosineStationaryTrainLp P hTs hβ₀ hβ₁ I hImem t =
      ∑' k : ℤ, (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
        (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)) := by
  rfl

/-! ### 2. Jointly Measurable Dyadic-Limit Representative -/

/-- Jointly measurable `(t, p) ↦ ℝ` representative of the random-epoch stationarized raised-cosine
pulse train, constructed via `limUnder Filter.atTop` along dyadic partial sums `[-4^j, 4^j]` of
Borel-measurable symbol representatives `(hImem k).aestronglyMeasurable.mk (I k)`. -/
def raisedCosineStationaryTrain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ts β : ℝ) (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t : ℝ) (p : Ω × ℝ) : ℝ :=
  limUnder Filter.atTop (fun j : ℕ ↦
    ∑ k ∈ Finset.Icc (-(4 ^ j : ℤ)) (4 ^ j : ℤ),
      (hImem k).aestronglyMeasurable.mk (I k) p.1 *
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2))

/-- Definitional formula for `PaperLib.Fourier.raisedCosineStationaryTrain`. -/
theorem raisedCosineStationaryTrain_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ts β : ℝ) (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t : ℝ) :
    raisedCosineStationaryTrain P Ts β I hImem t =
      fun p : Ω × ℝ ↦ limUnder Filter.atTop (fun j : ℕ ↦
        ∑ k ∈ Finset.Icc (-(4 ^ j : ℤ)) (4 ^ j : ℤ),
          (hImem k).aestronglyMeasurable.mk (I k) p.1 *
            raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)) := by
  rfl

/-- Pointwise evaluation of `PaperLib.Fourier.raisedCosineStationaryTrain`. -/
theorem raisedCosineStationaryTrain_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ts β : ℝ) (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (t : ℝ) (p : Ω × ℝ) :
    raisedCosineStationaryTrain P Ts β I hImem t p =
      limUnder Filter.atTop (fun j : ℕ ↦
        ∑ k ∈ Finset.Icc (-(4 ^ j : ℤ)) (4 ^ j : ℤ),
          (hImem k).aestronglyMeasurable.mk (I k) p.1 *
            raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)) := by
  rfl

/-- Unconditional joint Borel measurability of
`(t, p) ↦ raisedCosineStationaryTrain P Ts β I hImem t p` on `ℝ × (Ω × ℝ)` for all `Ts β : ℝ`. -/
theorem measurable_raisedCosineStationaryTrain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Ts β : ℝ) (I : ℤ → Ω → ℝ) (hImem : ∀ k : ℤ, MemLp (I k) 2 P) :
    Measurable (Function.uncurry (raisedCosineStationaryTrain P Ts β I hImem)) := by
  have hsm : ∀ j : ℕ, StronglyMeasurable (fun q : ℝ × (Ω × ℝ) ↦
      ∑ k ∈ Finset.Icc (-(4 ^ j : ℤ)) (4 ^ j : ℤ),
        (hImem k).aestronglyMeasurable.mk (I k) q.2.1 *
          raisedCosinePulse Ts β (q.1 - (k : ℝ) * Ts - q.2.2)) := by
    intro j
    refine Finset.stronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    have hm1 : Measurable (fun q : ℝ × (Ω × ℝ) ↦
        (hImem k).aestronglyMeasurable.mk (I k) q.2.1) :=
      (hImem k).aestronglyMeasurable.measurable_mk.comp (measurable_fst.comp measurable_snd)
    have hm2 : Measurable (fun q : ℝ × (Ω × ℝ) ↦
        raisedCosinePulse Ts β (q.1 - (k : ℝ) * Ts - q.2.2)) :=
      (measurable_raisedCosinePulse Ts β).comp
        ((measurable_fst.sub measurable_const).sub (measurable_snd.comp measurable_snd))
    exact (hm1.mul hm2).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := Filter.atTop) hsm).measurable

/-! ### 3. Almost-Everywhere Identification with $L^2$ Orthogonal Series and Moments -/

private lemma inner_prod_pulseTerm_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (j k : ℤ) (t₁ t₂ : ℝ) :
    ⟪(memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem j t₁).toLp
        (fun p : Ω × ℝ ↦ I j p.1 * raisedCosinePulse Ts β (t₁ - (j : ℝ) * Ts - p.2)),
      (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t₂).toLp
        (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t₂ - (k : ℝ) * Ts - p.2))⟫_ℝ =
      (∫ ω, I j ω * I k ω ∂P) *
        (Ts⁻¹ * ∫ θ in (0 : ℝ)..Ts,
          raisedCosinePulse Ts β (t₁ - (j : ℝ) * Ts - θ) *
            raisedCosinePulse Ts β (t₂ - (k : ℝ) * Ts - θ)) := by
  have _ : IsProbabilityMeasure (uniformMeasure 0 Ts) :=
    isProbabilityMeasure_uniformMeasure hTs
  rw [L2.inner_def]
  have hae : (fun p : Ω × ℝ ↦ inner ℝ
      ((memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem j t₁).toLp _ p)
      ((memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t₂).toLp _ p)) =ᵐ[
        P.prod (uniformMeasure 0 Ts)]
      fun p : Ω × ℝ ↦ (I j p.1 * I k p.1) *
        (raisedCosinePulse Ts β (t₁ - (j : ℝ) * Ts - p.2) *
          raisedCosinePulse Ts β (t₂ - (k : ℝ) * Ts - p.2)) := by
    filter_upwards [(memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem j t₁).coeFn_toLp,
      (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t₂).coeFn_toLp] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    ring
  rw [integral_congr_ae hae,
    MeasureTheory.integral_prod_mul (f := fun ω ↦ I j ω * I k ω)
      (g := fun θ ↦ raisedCosinePulse Ts β (t₁ - (j : ℝ) * Ts - θ) *
        raisedCosinePulse Ts β (t₂ - (k : ℝ) * Ts - θ)),
    integral_uniformMeasure hTs.le, sub_zero, smul_eq_mul]

private lemma pulse_interval_sum_eq {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (t₁ t₂ : ℝ) :
    HasSum
      (fun k : ℤ ↦ Ts⁻¹ * ∫ θ in (0 : ℝ)..Ts,
        raisedCosinePulse Ts β (t₁ - (k : ℝ) * Ts - θ) *
          raisedCosinePulse Ts β (t₂ - (k : ℝ) * Ts - θ))
      (raisedCosineAutocorr Ts β (t₁ - t₂)) := by
  let f : ℝ → ℝ := fun u ↦
    raisedCosinePulse Ts β u * raisedCosinePulse Ts β (u + (t₂ - t₁))
  let J : ℤ → Set ℝ := fun k ↦ Set.Ioc (t₁ - ((k + 1 : ℤ) : ℝ) * Ts) (t₁ - (k : ℝ) * Ts)
  have hm : ∀ k : ℤ, MeasurableSet (J k) := fun _ ↦ measurableSet_Ioc
  have hd : Pairwise (Function.onFun Disjoint J) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro u huj huk
    simp only [J, Set.mem_Ioc] at huj huk
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · have hk1 : ((j + 1 : ℤ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [mul_le_mul_of_nonneg_right hk1 hTs.le]
    · have hj1 : ((k + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      linarith [mul_le_mul_of_nonneg_right hj1 hTs.le]
  have hunion : (⋃ k : ℤ, J k) = Set.univ := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Int.floor ((t₁ - u) / Ts), ?_⟩
    simp only [J, Set.mem_Ioc]
    have hfl : (Int.floor ((t₁ - u) / Ts) : ℝ) ≤ (t₁ - u) / Ts := Int.floor_le _
    have hfl1 : (t₁ - u) / Ts < ((Int.floor ((t₁ - u) / Ts) + 1 : ℤ) : ℝ) := by
      push_cast; exact Int.lt_floor_add_one _
    have h1 : (Int.floor ((t₁ - u) / Ts) : ℝ) * Ts ≤ t₁ - u := (le_div_iff₀ hTs).mp hfl
    have h2 : t₁ - u < ((Int.floor ((t₁ - u) / Ts) + 1 : ℤ) : ℝ) * Ts := (div_lt_iff₀ hTs).mp hfl1
    exact ⟨by linarith, by linarith⟩
  have hfi : IntegrableOn f (⋃ k : ℤ, J k) volume := by
    rw [hunion, integrableOn_univ]
    exact integrable_raisedCosinePulse_mul_shift hTs hβ₀ hβ₁ (t₂ - t₁)
  have hhas := MeasureTheory.hasSum_integral_iUnion hm hd hfi
  rw [hunion, setIntegral_univ] at hhas
  have hint_id : Ts⁻¹ * ∫ u : ℝ, f u = raisedCosineAutocorr Ts β (t₁ - t₂) := by
    rw [← one_div, integral_raisedCosinePulse_mul_shift hTs hβ₀ hβ₁ (t₂ - t₁),
      ← raisedCosineAutocorr_neg, neg_sub]
  have hterm : ∀ k : ℤ,
      Ts⁻¹ * ∫ θ in (0 : ℝ)..Ts,
        raisedCosinePulse Ts β (t₁ - (k : ℝ) * Ts - θ) *
          raisedCosinePulse Ts β (t₂ - (k : ℝ) * Ts - θ) =
      Ts⁻¹ * ∫ u in J k, f u := by
    intro k
    congr 1
    have hcomp := intervalIntegral.integral_comp_sub_left f (t₁ - (k : ℝ) * Ts) (a := (0 : ℝ))
      (b := Ts)
    have harg : (fun θ : ℝ ↦ f (t₁ - (k : ℝ) * Ts - θ)) =
        fun θ : ℝ ↦ raisedCosinePulse Ts β (t₁ - (k : ℝ) * Ts - θ) *
          raisedCosinePulse Ts β (t₂ - (k : ℝ) * Ts - θ) := by
      ext θ
      dsimp [f]
      rw [show t₁ - (k : ℝ) * Ts - θ + (t₂ - t₁) = t₂ - (k : ℝ) * Ts - θ by ring]
    rw [harg] at hcomp
    rw [hcomp]
    have hsub : t₁ - (k : ℝ) * Ts - Ts = t₁ - ((k + 1 : ℤ) : ℝ) * Ts := by push_cast; ring
    have hle : t₁ - ((k + 1 : ℤ) : ℝ) * Ts ≤ t₁ - (k : ℝ) * Ts := by
      push_cast; linarith
    rw [sub_zero, hsub, intervalIntegral.integral_of_le hle]
  simp_rw [hterm]
  rw [← hint_id]
  exact hhas.mul_left Ts⁻¹

private lemma summable_prod_pulseTermLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t : ℝ) :
    Summable (fun k : ℤ ↦
      (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
        (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2))) := by
  let f : ℤ → Lp ℝ 2 (P.prod (uniformMeasure 0 Ts)) := fun k ↦
    (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
      (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2))
  have horth : Pairwise fun j k ↦ ⟪f j, f k⟫_ℝ = 0 := by
    intro j k hjk
    dsimp [f]
    rw [inner_prod_pulseTerm_eq hTs hβ₀ hβ₁ hImem, hIorth j k, ite_eq_right hjk, zero_mul]
  have hsq : Summable fun k : ℤ ↦ ‖f k‖ ^ 2 := by
    have hnorm_sq : ∀ k : ℤ, ‖f k‖ ^ 2 =
        Ts⁻¹ * ∫ θ in (0 : ℝ)..Ts,
          raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) *
            raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) := by
      intro k
      dsimp [f]
      rw [← real_inner_self_eq_norm_sq, inner_prod_pulseTerm_eq hTs hβ₀ hβ₁ hImem, hIorth k k,
        ite_eq_left rfl, one_mul]
    simp_rw [hnorm_sq]
    exact (pulse_interval_sum_eq hTs hβ₀ hβ₁ t t).summable
  exact ((TauCeti.orthogonalFamily_span_singleton_iff.mpr horth).summable_iff_norm_sq_summable
    fun k ↦ ⟨f k, Submodule.mem_span_singleton_self _⟩).mpr hsq

private lemma toLp_prod_pulseTrainPartial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P) (N : ℕ) (t : ℝ) :
    (memLp_raisedCosinePulseTrainPartial_prod hTs hβ₀ hβ₁ hImem N t).toLp
        (fun p : Ω × ℝ ↦ raisedCosinePulseTrainPartial Ts β I N t p.2 p.1) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
          (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)) := by
  have _ : IsProbabilityMeasure (uniformMeasure 0 Ts) :=
    isProbabilityMeasure_uniformMeasure hTs
  apply Lp.ext
  have hae1 := (memLp_raisedCosinePulseTrainPartial_prod hTs hβ₀ hβ₁ hImem N t).coeFn_toLp
  have hae2 : (⇑(∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
        (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2))) :
      Ω × ℝ → ℝ) =ᵐ[P.prod (uniformMeasure 0 Ts)]
      fun p : Ω × ℝ ↦ raisedCosinePulseTrainPartial Ts β I N t p.2 p.1 := by
    have hfin : ∀ᵐ p ∂(P.prod (uniformMeasure 0 Ts)), ∀ k : ℤ,
        ((memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
          (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)) :
          Ω × ℝ → ℝ) p =
          I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2) :=
      ae_all_iff.mpr fun k ↦
        (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).coeFn_toLp
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun k ↦ (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
        (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2))),
      hfin] with p hfs hterms
    rw [hfs]
    simp only [raisedCosinePulseTrainPartial_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hterms k
  exact hae1.trans hae2.symm

/-- Mean-square convergence of the random-epoch partial sums `S_N(t; Θ)` to
`raisedCosineStationaryTrainLp` in `L²(P ⊗ Uniform(0, Ts])`. -/
theorem tendsto_raisedCosinePulseTrainPartial_prod_lp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t : ℝ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (memLp_raisedCosinePulseTrainPartial_prod hTs hβ₀ hβ₁ hImem N t).toLp
        (fun p : Ω × ℝ ↦ raisedCosinePulseTrainPartial Ts β I N t p.2 p.1))
      Filter.atTop (nhds (raisedCosineStationaryTrainLp P hTs hβ₀ hβ₁ I hImem t)) := by
  simp_rw [toLp_prod_pulseTrainPartial hTs hβ₀ hβ₁ hImem]
  rw [raisedCosineStationaryTrainLp_def]
  refine (summable_prod_pulseTermLp hTs hβ₀ hβ₁ hImem hIorth t).hasSum.comp
    (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, ?_⟩)
  intro N hN k hk
  have hle : (k.natAbs : ℤ) ≤ N := Int.ofNat_le.mpr (le_trans (Finset.le_sup hk) hN)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

private lemma pulse_interval_tail_bound {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (t : ℝ) {k : ℤ} (hk : Nat.ceil (|t| / Ts) + 2 ≤ k.natAbs) :
    Ts⁻¹ * ∫ θ in (0 : ℝ)..Ts,
      raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) *
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) ≤
      (1 / 4) * (1 / (((k.natAbs - (Nat.ceil (|t| / Ts) + 2) : ℕ) : ℝ) + 1) ^ 2) := by
  set K : ℕ := Nat.ceil (|t| / Ts) + 2
  set d : ℝ := ((k.natAbs - K : ℕ) : ℝ) + 1
  have hd_pos : 0 < d := by positivity
  have hceil : |t| ≤ (Nat.ceil (|t| / Ts) : ℝ) * Ts :=
    (div_le_iff₀ hTs).mp (Nat.le_ceil _)
  have hk_cast : ((k.natAbs - K : ℕ) : ℝ) + 1 = (k.natAbs : ℝ) - (Nat.ceil (|t| / Ts) : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    push_cast [K]
    ring
  have hpt : ∀ θ ∈ Set.Icc (0 : ℝ) Ts,
      raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) *
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) ≤
        (1 / 4) * (1 / d ^ 2) := by
    intro θ hθ
    have hnat_abs : (k.natAbs : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hdist : d * Ts ≤ |t - (k : ℝ) * Ts - θ| := by
      have h1 : |(k : ℝ) * Ts| = (k.natAbs : ℝ) * Ts := by
        rw [abs_mul, abs_of_pos hTs, ← hnat_abs]
      have h2 : |t - θ| ≤ ((Nat.ceil (|t| / Ts) : ℝ) + 1) * Ts := by
        have habs_θ : |θ| ≤ Ts := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
        calc
          |t - θ| ≤ |t| + |θ| := abs_sub _ _
          _ ≤ (Nat.ceil (|t| / Ts) : ℝ) * Ts + Ts := add_le_add hceil habs_θ
          _ = ((Nat.ceil (|t| / Ts) : ℝ) + 1) * Ts := by ring
      have hrev : |(k : ℝ) * Ts| - |t - θ| ≤ |t - (k : ℝ) * Ts - θ| := by
        have heq : t - (k : ℝ) * Ts - θ = (t - θ) - (k : ℝ) * Ts := by ring
        rw [heq, abs_sub_comm (t - θ) ((k : ℝ) * Ts)]
        exact abs_sub_abs_le_abs_sub ((k : ℝ) * Ts) (t - θ)
      calc
        d * Ts = ((k.natAbs : ℝ) - (Nat.ceil (|t| / Ts) : ℝ) - 1) * Ts := by rw [← hk_cast]
        _ = (k.natAbs : ℝ) * Ts - ((Nat.ceil (|t| / Ts) : ℝ) + 1) * Ts := by ring
        _ ≤ |(k : ℝ) * Ts| - |t - θ| := by linarith [h1]
        _ ≤ |t - (k : ℝ) * Ts - θ| := hrev
    have harg_pos : 0 < |t - (k : ℝ) * Ts - θ| := lt_of_lt_of_le (mul_pos hd_pos hTs) hdist
    have harg_ne : t - (k : ℝ) * Ts - θ ≠ 0 := abs_pos.mp harg_pos
    have hb : |raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)| ≤ 1 / (2 * d) := by
      calc
        |raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)|
          ≤ Ts / (2 * |t - (k : ℝ) * Ts - θ|) := abs_raisedCosinePulse_le_div (β := β) hTs harg_ne
        _ ≤ Ts / (2 * (d * Ts)) :=
          div_le_div_of_nonneg_left hTs.le (by positivity) (by linarith)
        _ = 1 / (2 * d) := by field_simp [hTs.ne', hd_pos.ne']
    calc
      raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) *
          raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)
        = |raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)| ^ 2 := by rw [sq_abs, sq]
      _ ≤ (1 / (2 * d)) ^ 2 := by gcongr
      _ = (1 / 4) * (1 / d ^ 2) := by field_simp [hd_pos.ne']; ring
  have hcont : Continuous (fun θ : ℝ ↦
      raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) *
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)) := by
    have hc : Continuous (fun θ : ℝ ↦ raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)) :=
      (continuous_raisedCosinePulse hTs hβ₀ hβ₁).comp (continuous_const.sub continuous_id)
    exact hc.mul hc
  have hint_le : ∫ θ in (0 : ℝ)..Ts,
      raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) *
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) ≤
      ∫ _θ in (0 : ℝ)..Ts, ((1 / 4 : ℝ) * (1 / d ^ 2)) :=
    intervalIntegral.integral_mono_on hTs.le
      (hcont.intervalIntegrable 0 Ts) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  calc
    Ts⁻¹ * ∫ θ in (0 : ℝ)..Ts,
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) *
          raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)
      ≤ Ts⁻¹ * (Ts * ((1 / 4) * (1 / d ^ 2))) := mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (1 / 4) * (1 / d ^ 2) := by field_simp [hTs.ne']

private lemma sum_inv_sq_tail_le {K M : ℕ} (hKM : K ≤ M) (s : Finset ℤ)
    (hs : ∀ k ∈ s, M < k.natAbs) :
    ∑ k ∈ s, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2) ≤
      1 / ((M - K + 1 : ℕ) : ℝ) := by
  set L : ℕ := M - K + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  let sp := s.filter (fun k : ℤ ↦ 0 ≤ k)
  let sn := s.filter (fun k : ℤ ↦ ¬ 0 ≤ k)
  have hpart : ∑ k ∈ s, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2) =
      (∑ k ∈ sp, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2)) +
        (∑ k ∈ sn, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2)) :=
    (Finset.sum_filter_add_sum_filter_not s (fun k : ℤ ↦ 0 ≤ k) _).symm
  have hhalf : ∀ sf : Finset ℤ,
      Set.InjOn (fun k : ℤ ↦ k.natAbs - (M + 1)) sf →
      (∀ k ∈ sf, M < k.natAbs) →
      ∑ k ∈ sf, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2) ≤ 1 / (2 * (L : ℝ)) := by
    intro sf hinj hsf
    let R : ℕ := sf.sup (fun k ↦ k.natAbs - (M + 1)) + 1
    have hrew : ∀ k ∈ sf, ((k.natAbs - K : ℕ) : ℝ) + 1 =
        ((k.natAbs - (M + 1) : ℕ) : ℝ) + (L : ℝ) + 1 := by
      intro k hk
      have hkM : M + 1 ≤ k.natAbs := hsf k hk
      have hkK : K ≤ k.natAbs := le_trans hKM (Nat.le_of_lt (hsf k hk))
      rw [Nat.cast_sub hkK, Nat.cast_sub hkM]
      have hMK : ((M - K + 1 : ℕ) : ℝ) = (M : ℝ) - (K : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hKM, Nat.cast_one]
      dsimp [L]
      rw [hMK]
      push_cast
      ring
    have hsum_eq : ∑ k ∈ sf, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2) =
        ∑ k ∈ sf, (1 / 4 : ℝ) * (1 / (((k.natAbs - (M + 1) : ℕ) : ℝ) + (L : ℝ) + 1) ^ 2) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hrew k hk]
    rw [hsum_eq]
    have himg := Finset.sum_image
      (f := fun n : ℕ ↦ (1 / 4 : ℝ) * (1 / ((n : ℝ) + (L : ℝ) + 1) ^ 2))
      (g := fun k : ℤ ↦ k.natAbs - (M + 1)) hinj
    rw [← himg]
    have hsub : sf.image (fun k : ℤ ↦ k.natAbs - (M + 1)) ⊆ Finset.range R := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.le_sup (f := fun k : ℤ ↦ k.natAbs - (M + 1)) hk))
    have hle1 : ∑ n ∈ sf.image (fun k : ℤ ↦ k.natAbs - (M + 1)),
          (1 / 4 : ℝ) * (1 / ((n : ℝ) + (L : ℝ) + 1) ^ 2) ≤
        ∑ n ∈ Finset.range R, (1 / 4 : ℝ) * (1 / ((n : ℝ) + (L : ℝ) + 1) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
    have htel_step : ∀ n : ℕ,
        1 / ((n : ℝ) + (L : ℝ) + 1) ^ 2 ≤
          1 / ((n : ℝ) + (L : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) + (L : ℝ)) := by
      intro n
      have ha : 0 < (n : ℝ) + (L : ℝ) := by positivity
      have hb : 0 < (n : ℝ) + (L : ℝ) + 1 := by positivity
      have hdiff : 1 / ((n : ℝ) + (L : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) + (L : ℝ)) =
          1 / (((n : ℝ) + (L : ℝ)) * ((n : ℝ) + (L : ℝ) + 1)) := by
        push_cast
        field_simp [ha.ne', hb.ne']
        ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos ha hb) (by nlinarith)
    have hle2 : ∑ n ∈ Finset.range R, (1 / ((n : ℝ) + (L : ℝ) + 1) ^ 2) ≤ 1 / (L : ℝ) := by
      calc
        ∑ n ∈ Finset.range R, (1 / ((n : ℝ) + (L : ℝ) + 1) ^ 2)
          ≤ ∑ n ∈ Finset.range R,
              (1 / ((n : ℝ) + (L : ℝ)) - 1 / (((n + 1 : ℕ) : ℝ) + (L : ℝ))) :=
            Finset.sum_le_sum fun n _ ↦ htel_step n
        _ = 1 / ((0 : ℕ) + (L : ℝ)) - 1 / ((R : ℝ) + (L : ℝ)) :=
            Finset.sum_range_sub' (fun n : ℕ ↦ 1 / ((n : ℝ) + (L : ℝ))) R
        _ ≤ 1 / (L : ℝ) := by
            have hRL : 0 < (R : ℝ) + (L : ℝ) := by positivity
            simp only [Nat.cast_zero, zero_add]
            linarith [div_pos zero_lt_one hRL]
    calc
      ∑ n ∈ sf.image (fun k : ℤ ↦ k.natAbs - (M + 1)),
          (1 / 4 : ℝ) * (1 / ((n : ℝ) + (L : ℝ) + 1) ^ 2)
        ≤ ∑ n ∈ Finset.range R, (1 / 4 : ℝ) * (1 / ((n : ℝ) + (L : ℝ) + 1) ^ 2) := hle1
      _ = (1 / 4 : ℝ) * ∑ n ∈ Finset.range R, (1 / ((n : ℝ) + (L : ℝ) + 1) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / 4 : ℝ) * (1 / (L : ℝ)) := mul_le_mul_of_nonneg_left hle2 (by positivity)
      _ ≤ 1 / (2 * (L : ℝ)) := by
          have h42 : 1 / (4 * (L : ℝ)) ≤ 1 / (2 * (L : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith [show (1 / 4 : ℝ) * (1 / (L : ℝ)) = 1 / (4 * (L : ℝ)) by ring]
  have hsp : ∑ k ∈ sp, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2) ≤
      1 / (2 * (L : ℝ)) := by
    refine hhalf sp (fun a ha b hb hab ↦ ?_) (fun k hk ↦ hs k (Finset.mem_filter.mp hk).1)
    simp only [Finset.mem_coe, Finset.mem_filter, sp] at ha hb
    dsimp only at hab
    have haM : M < a.natAbs := hs a ha.1
    have hbM : M < b.natAbs := hs b hb.1
    have ha_eq : (a.natAbs : ℤ) = a := Int.ofNat_natAbs_of_nonneg ha.2
    have hb_eq : (b.natAbs : ℤ) = b := Int.ofNat_natAbs_of_nonneg hb.2
    omega
  have hsn : ∑ k ∈ sn, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2) ≤
      1 / (2 * (L : ℝ)) := by
    refine hhalf sn (fun a ha b hb hab ↦ ?_) (fun k hk ↦ hs k (Finset.mem_filter.mp hk).1)
    simp only [Finset.mem_coe, Finset.mem_filter, sn, not_le] at ha hb
    dsimp only at hab
    have haM : M < a.natAbs := hs a ha.1
    have hbM : M < b.natAbs := hs b hb.1
    have ha_eq : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos ha.2.le
    have hb_eq : (b.natAbs : ℤ) = -b := Int.ofNat_natAbs_of_nonpos hb.2.le
    omega
  rw [hpart]
  calc
    (∑ k ∈ sp, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2)) +
        (∑ k ∈ sn, (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2))
      ≤ 1 / (2 * (L : ℝ)) + 1 / (2 * (L : ℝ)) := add_le_add hsp hsn
    _ = 1 / (L : ℝ) := by field_simp [hL_pos.ne']; ring

private lemma lp_dist_partial_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0)
    (t : ℝ) {M : ℕ} (hM : Nat.ceil (|t| / Ts) + 2 ≤ M) :
    ‖(memLp_raisedCosinePulseTrainPartial_prod hTs hβ₀ hβ₁ hImem M t).toLp
        (fun p : Ω × ℝ ↦ raisedCosinePulseTrainPartial Ts β I M t p.2 p.1) -
      raisedCosineStationaryTrainLp P hTs hβ₀ hβ₁ I hImem t‖ ^ 2 ≤
      1 / ((M - (Nat.ceil (|t| / Ts) + 2) + 1 : ℕ) : ℝ) := by
  set K : ℕ := Nat.ceil (|t| / Ts) + 2
  let f : ℤ → Lp ℝ 2 (P.prod (uniformMeasure 0 Ts)) := fun k ↦
    (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
      (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2))
  let A : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let g : ℤ → Lp ℝ 2 (P.prod (uniformMeasure 0 Ts)) := fun k ↦ if k ∈ A then 0 else f k
  have hf_sum : Summable f := summable_prod_pulseTermLp hTs hβ₀ hβ₁ hImem hIorth t
  have hfin_sum : Summable (fun k : ℤ ↦ if k ∈ A then f k else 0) :=
    summable_of_ne_finset_zero fun k hk ↦ ite_eq_right hk
  have hg_sum : Summable g := by
    have heq : g = fun k ↦ f k - if k ∈ A then f k else 0 := by
      ext k; dsimp [g]; split_ifs <;> simp
    rw [heq]
    exact hf_sum.sub hfin_sum
  have hsub_eq : (memLp_raisedCosinePulseTrainPartial_prod hTs hβ₀ hβ₁ hImem M t).toLp
        (fun p : Ω × ℝ ↦ raisedCosinePulseTrainPartial Ts β I M t p.2 p.1) -
      raisedCosineStationaryTrainLp P hTs hβ₀ hβ₁ I hImem t =
      -(∑' k : ℤ, g k) := by
    rw [toLp_prod_pulseTrainPartial hTs hβ₀ hβ₁ hImem M t, raisedCosineStationaryTrainLp_def]
    change (∑ k ∈ A, f k) - (∑' k : ℤ, f k) = -(∑' k : ℤ, g k)
    have hfin_tsum : (∑' k : ℤ, if k ∈ A then f k else 0) = ∑ k ∈ A, f k := by
      rw [tsum_eq_sum fun k hk ↦ ite_eq_right hk]
      exact Finset.sum_congr rfl fun k hk ↦ ite_eq_left hk
    have hadd : (∑' k : ℤ, if k ∈ A then f k else 0) + (∑' k : ℤ, g k) = ∑' k : ℤ, f k := by
      rw [← hfin_sum.tsum_add hg_sum]
      refine tsum_congr fun k ↦ ?_
      dsimp [g]
      split_ifs <;> simp
    rw [← hfin_tsum, ← hadd]
    abel
  rw [hsub_eq, norm_neg, ← real_inner_self_eq_norm_sq]
  have horth_g : ∀ ⦃j k : ℤ⦄, j ≠ k → ⟪g j, g k⟫_ℝ = 0 := by
    intro j k hjk
    dsimp [g]
    split_ifs
    · simp
    · simp
    · simp
    · dsimp [f]
      rw [inner_prod_pulseTerm_eq hTs hβ₀ hβ₁ hImem, hIorth j k, ite_eq_right hjk, zero_mul]
  have hinner_sum : ⟪∑' j : ℤ, g j, ∑' k : ℤ, g k⟫_ℝ = ∑' k : ℤ, ⟪g k, g k⟫_ℝ := by
    have h1 : HasSum (fun j : ℤ ↦ ⟪g j, ∑' k : ℤ, g k⟫_ℝ) ⟪∑' j : ℤ, g j, ∑' k : ℤ, g k⟫_ℝ := by
      simpa only [innerSLFlip_apply_apply] using
        (innerSLFlip ℝ (∑' k : ℤ, g k)).hasSum hg_sum.hasSum
    have hdiag : ∀ j : ℤ, ⟪g j, ∑' k : ℤ, g k⟫_ℝ = ⟪g j, g j⟫_ℝ := by
      intro j
      have h2 : HasSum (fun k : ℤ ↦ ⟪g j, g k⟫_ℝ) ⟪g j, ∑' k : ℤ, g k⟫_ℝ := by
        simpa only [innerSL_apply_apply] using (innerSL ℝ (g j)).hasSum hg_sum.hasSum
      rw [← h2.tsum_eq, tsum_eq_single j]
      intro k hkj
      exact horth_g hkj.symm
    simp_rw [hdiag] at h1
    exact h1.tsum_eq.symm
  rw [hinner_sum]
  have hgg_sum : Summable (fun k : ℤ ↦ ⟪g k, g k⟫_ℝ) := by
    have hle : ∀ k : ℤ, ⟪g k, g k⟫_ℝ ≤ ‖f k‖ ^ 2 := by
      intro k
      rw [real_inner_self_eq_norm_sq]
      dsimp [g]
      split_ifs
      · simp
      · exact le_rfl
    refine Summable.of_nonneg_of_le (fun k ↦ real_inner_self_nonneg) hle ?_
    have hnorm_sq : ∀ k : ℤ, ‖f k‖ ^ 2 =
        Ts⁻¹ * ∫ θ in (0 : ℝ)..Ts,
          raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) *
            raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ) := by
      intro k
      dsimp [f]
      rw [← real_inner_self_eq_norm_sq, inner_prod_pulseTerm_eq hTs hβ₀ hβ₁ hImem, hIorth k k,
        ite_eq_left rfl, one_mul]
    simp_rw [hnorm_sq]
    exact (pulse_interval_sum_eq hTs hβ₀ hβ₁ t t).summable
  refine hgg_sum.tsum_le_of_sum_le fun s ↦ ?_
  let s' := s.filter (fun k : ℤ ↦ k ∉ A)
  have hs_eq : ∑ k ∈ s, ⟪g k, g k⟫_ℝ = ∑ k ∈ s', ⟪g k, g k⟫_ℝ := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ ↦ k ∉ A)]
    have h0 : ∑ k ∈ s.filter (fun k : ℤ ↦ ¬ k ∉ A), ⟪g k, g k⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkA : k ∈ A := not_not.mp (Finset.mem_filter.mp hk).2
        dsimp [g]; rw [ite_eq_left hkA, inner_zero_left]
    rw [h0, add_zero]
  rw [hs_eq]
  have hs'_gt : ∀ k ∈ s', M < k.natAbs := by
    intro k hk
    have hkA : k ∉ A := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hkA
    rcases hkA with hlt | hgt <;> omega
  have hterm_le : ∀ k ∈ s', ⟪g k, g k⟫_ℝ ≤
      (1 / 4 : ℝ) * (1 / (((k.natAbs - K : ℕ) : ℝ) + 1) ^ 2) := by
    intro k hk
    have hkA : k ∉ A := (Finset.mem_filter.mp hk).2
    have hkK : K ≤ k.natAbs := le_trans hM (Nat.le_of_lt (hs'_gt k hk))
    dsimp [g]
    rw [ite_eq_right hkA]
    dsimp [f]
    rw [inner_prod_pulseTerm_eq hTs hβ₀ hβ₁ hImem, hIorth k k, ite_eq_left rfl, one_mul]
    exact pulse_interval_tail_bound hTs hβ₀ hβ₁ t hkK
  exact (Finset.sum_le_sum hterm_le).trans (sum_inv_sq_tail_le hM s' hs'_gt)

private lemma nat_lt_four_pow (j : ℕ) : j < 4 ^ j := by
  induction j with
  | zero => norm_num
  | succ m ih =>
    have hm1 : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    calc m + 1 < 4 ^ m + 1 := Nat.add_lt_add_right ih 1
      _ ≤ 4 ^ m + 3 * 4 ^ m := by omega
      _ = 4 ^ (m + 1) := by ring

/-- Under `[IsProbabilityMeasure P]` and symbol orthonormality `E[I_j I_k] = δ_{j,k}`, the jointly
measurable process `PaperLib.Fourier.raisedCosineStationaryTrain` agrees
`P ⊗ uniformMeasure 0 Ts`-almost everywhere at every time `t` with
`⇑(PaperLib.Fourier.raisedCosineStationaryTrainLp P hTs hβ₀ hβ₁ I hImem t)`. -/
theorem raisedCosineStationaryTrain_ae_eq_lp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t : ℝ) :
    raisedCosineStationaryTrain P Ts β I hImem t =ᵐ[P.prod (uniformMeasure 0 Ts)]
      ⇑(raisedCosineStationaryTrainLp P hTs hβ₀ hβ₁ I hImem t) := by
  have _ : IsProbabilityMeasure (uniformMeasure 0 Ts) :=
    isProbabilityMeasure_uniformMeasure hTs
  set μ := P.prod (uniformMeasure 0 Ts)
  set L := raisedCosineStationaryTrainLp P hTs hβ₀ hβ₁ I hImem t
  let S : ℕ → Ω × ℝ → ℝ := fun j p ↦
    ∑ k ∈ Finset.Icc (-(4 ^ j : ℤ)) (4 ^ j : ℤ),
      (hImem k).aestronglyMeasurable.mk (I k) p.1 *
        raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)
  let SP : ℕ → Lp ℝ 2 μ := fun j ↦
    (memLp_raisedCosinePulseTrainPartial_prod hTs hβ₀ hβ₁ hImem (4 ^ j) t).toLp
      (fun p : Ω × ℝ ↦ raisedCosinePulseTrainPartial Ts β I (4 ^ j) t p.2 p.1)
  have hS_meas : ∀ j : ℕ, AEStronglyMeasurable (S j) μ := by
    intro j
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_
    have hm1 : Measurable (fun p : Ω × ℝ ↦ (hImem k).aestronglyMeasurable.mk (I k) p.1) :=
      (hImem k).aestronglyMeasurable.measurable_mk.comp measurable_fst
    have hm2 : Measurable (fun p : Ω × ℝ ↦ raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)) :=
      (continuous_raisedCosinePulse hTs hβ₀ hβ₁).measurable.comp
        (measurable_const.sub measurable_snd)
    exact (hm1.mul hm2).aestronglyMeasurable
  have hS_ae_SP : ∀ j : ℕ, S j =ᵐ[μ] ⇑(SP j) := by
    intro j
    have hmk_all : ∀ᵐ p ∂μ, ∀ k : ℤ, I k p.1 = (hImem k).aestronglyMeasurable.mk (I k) p.1 := by
      rw [ae_all_iff]
      intro k
      exact MeasureTheory.QuasiMeasurePreserving.ae_eq_comp
        MeasureTheory.Measure.quasiMeasurePreserving_fst (hImem k).aestronglyMeasurable.ae_eq_mk
    filter_upwards [hmk_all,
      (memLp_raisedCosinePulseTrainPartial_prod hTs hβ₀ hβ₁ hImem (4 ^ j) t).coeFn_toLp]
      with p hmk hsp
    dsimp [S, SP] at hsp ⊢
    rw [hsp, raisedCosinePulseTrainPartial_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hmk k]
  set K : ℕ := Nat.ceil (|t| / Ts) + 2
  let C : ℝ := 2 + ∑ m ∈ Finset.range (K + 1), (2 ^ m : ℝ) * ‖SP m - L‖
  have hC_ge_two : (2 : ℝ) ≤ C := by
    dsimp [C]
    have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (K + 1), (2 ^ m : ℝ) * ‖SP m - L‖ :=
      Finset.sum_nonneg fun m _ ↦ by positivity
    linarith
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_two hC_ge_two
  have hSP_bound : ∀ j : ℕ, ‖SP j - L‖ ≤ C * (1 / 2 : ℝ) ^ j := by
    intro j
    by_cases hj : j < K + 1
    · have hsup : (2 ^ j : ℝ) * ‖SP j - L‖ ≤ C := by
        have h1 : (2 ^ j : ℝ) * ‖SP j - L‖ ≤
            ∑ m ∈ Finset.range (K + 1), (2 ^ m : ℝ) * ‖SP m - L‖ :=
          Finset.single_le_sum (f := fun m : ℕ ↦ (2 ^ m : ℝ) * ‖SP m - L‖)
            (fun m _ ↦ by positivity) (Finset.mem_range.mpr hj)
        dsimp [C]
        linarith
      calc
        ‖SP j - L‖ = ((2 ^ j : ℝ) * ‖SP j - L‖) * (1 / 2 : ℝ) ^ j := by
          rw [one_div, inv_pow, mul_comm (2 ^ j : ℝ), mul_assoc,
            mul_inv_cancel₀ (by positivity), mul_one]
        _ ≤ C * (1 / 2 : ℝ) ^ j := mul_le_mul_of_nonneg_right hsup (by positivity)
    · have hKj : K + 1 ≤ j := Nat.not_lt.mp hj
      have hK_lt : K < 4 ^ j := lt_of_lt_of_le (Nat.lt_of_succ_le hKj) (nat_lt_four_pow j).le
      have hM : K ≤ 4 ^ j := hK_lt.le
      have hKj_pow : 2 * K ≤ 4 ^ j := by
        have h1 : 2 * (K + 1) ≤ 4 ^ (K + 1) := by
          clear hj hKj hK_lt hM
          induction K with
          | zero => norm_num
          | succ m ih =>
            calc 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by ring
              _ ≤ 4 ^ (m + 1) + 3 * 4 ^ (m + 1) := by
                linarith [ih, Nat.one_le_pow (m + 1) 4 (by norm_num)]
              _ = 4 ^ (m + 2) := by ring
        have hmono : 4 ^ (K + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hKj
        omega
      have hdiff_ge : 4 ^ j ≤ 2 * (4 ^ j - K + 1) := by omega
      have hsq_le := lp_dist_partial_le_of_tail hTs hβ₀ hβ₁ hImem hIorth t hM
      have hden_ge : (1 / 2 : ℝ) * (4 : ℝ) ^ j ≤ ((4 ^ j - K + 1 : ℕ) : ℝ) := by
        have hcast : (4 : ℝ) ^ j ≤ 2 * ((4 ^ j - K + 1 : ℕ) : ℝ) := by exact_mod_cast hdiff_ge
        linarith
      have hsq_geom : ‖SP j - L‖ ^ 2 ≤ (C * (1 / 2 : ℝ) ^ j) ^ 2 := by
        have h1 : 1 / ((4 ^ j - K + 1 : ℕ) : ℝ) ≤ 1 / ((1 / 2 : ℝ) * (4 : ℝ) ^ j) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
        have h2 : 1 / ((1 / 2 : ℝ) * (4 : ℝ) ^ j) = 2 * ((1 / 2 : ℝ) ^ j) ^ 2 := by
          have h4 : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
            rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num
          rw [h4, one_div (2 : ℝ), inv_pow]
          have h2pos : (2 : ℝ) ^ j ≠ 0 := by positivity
          field_simp [h2pos]
        have h3 : 2 * ((1 / 2 : ℝ) ^ j) ^ 2 ≤ (C * (1 / 2 : ℝ) ^ j) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (by nlinarith [hC_ge_two]) (by positivity)
        exact hsq_le.trans (h1.trans (h2.le.trans h3))
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq_geom)
  let B : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal (4 * C * (1 / 2 : ℝ) ^ N) +
    (1 / 2 : ℝ≥0∞) ^ (N + 1)
  have hB_sum : ∑' N : ℕ, B N ≠ ∞ := by
    have hgeom1 : Summable (fun N : ℕ ↦ (4 * C) * (1 / 2 : ℝ) ^ N) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (4 * C)
    have hnn1 : Summable (fun N : ℕ ↦ Real.toNNReal ((4 * C) * (1 / 2 : ℝ) ^ N)) := by
      refine NNReal.summable_coe.mp ?_
      have heq : (fun N : ℕ ↦ ((Real.toNNReal ((4 * C) * (1 / 2 : ℝ) ^ N) : NNReal) : ℝ)) =
          fun N : ℕ ↦ (4 * C) * (1 / 2 : ℝ) ^ N := by
        ext N; exact Real.coe_toNNReal _ (by positivity)
      rwa [heq]
    have henn1 : ∑' N : ℕ, ENNReal.ofReal (4 * C * (1 / 2 : ℝ) ^ N) ≠ ∞ := by
      simp_rw [ENNReal.ofReal]
      exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn1
    have henn2 : ∑' N : ℕ, (1 / 2 : ℝ≥0∞) ^ (N + 1) ≠ ∞ := by
      have hle : ∑' N : ℕ, (1 / 2 : ℝ≥0∞) ^ (N + 1) ≤ ∑' N : ℕ, (1 / 2 : ℝ≥0∞) ^ N := by
        refine tsum_le_tsum fun N ↦ ?_
        rw [pow_succ]
        exact mul_le_of_le_one_right bot_le (by norm_num)
      rw [ENNReal.tsum_geometric, show (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 by norm_num] at hle
      exact ne_top_of_le_ne_top (by norm_num) hle
    dsimp [B]
    rw [tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨henn1, henn2⟩
  have h_cau : ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (S n - S m) 2 μ < B N := by
    intro N n m hn hm
    have hae_diff : (S n - S m) =ᵐ[μ] ⇑(SP n - SP m) :=
      ((hS_ae_SP n).sub (hS_ae_SP m)).trans (Lp.coeFn_sub (SP n) (SP m)).symm
    have heLp : eLpNorm (S n - S m) 2 μ = ENNReal.ofReal ‖SP n - SP m‖ := by
      rw [eLpNorm_congr_ae hae_diff, Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (SP n - SP m))]
    have hnorm_le : ‖SP n - SP m‖ ≤ 4 * C * (1 / 2 : ℝ) ^ N := by
      have htri : ‖SP n - SP m‖ ≤ ‖SP n - L‖ + ‖SP m - L‖ := by
        rw [show SP n - SP m = (SP n - L) - (SP m - L) by abel]
        exact norm_sub_le _ _
      have hpow_n : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hn
      have hpow_m : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hm
      have h1 : ‖SP n - L‖ ≤ C * (1 / 2 : ℝ) ^ N :=
        (hSP_bound n).trans (mul_le_mul_of_nonneg_left hpow_n hC_pos.le)
      have h2 : ‖SP m - L‖ ≤ C * (1 / 2 : ℝ) ^ N :=
        (hSP_bound m).trans (mul_le_mul_of_nonneg_left hpow_m hC_pos.le)
      have hpos_pow : 0 ≤ C * (1 / 2 : ℝ) ^ N := by positivity
      linarith
    have hpos_rhs : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ (N + 1) :=
      ENNReal.pow_pos (by norm_num) (N + 1)
    rw [heLp]
    dsimp [B]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hnorm_le)
      (ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos_rhs.ne')
  have hae_ex := Lp.ae_tendsto_of_cauchy_eLpNorm hS_meas one_le_two hB_sum h_cau
  have hae_tendsto : ∀ᵐ p ∂μ, Tendsto (fun j : ℕ ↦ S j p) Filter.atTop
      (nhds (raisedCosineStationaryTrain P Ts β I hImem t p)) := by
    filter_upwards [hae_ex] with p ⟨c, hc⟩
    rw [raisedCosineStationaryTrain_apply]
    change Tendsto (fun j : ℕ ↦ S j p) Filter.atTop (nhds (limUnder Filter.atTop (fun j ↦ S j p)))
    rwa [hc.limUnder_eq]
  have heLp_tendsto : Tendsto
      (fun j : ℕ ↦ eLpNorm (S j - raisedCosineStationaryTrain P Ts β I hImem t) 2 μ)
      Filter.atTop (nhds 0) :=
    Lp.cauchy_tendsto_of_tendsto hS_meas _ hB_sum h_cau hae_tendsto
  have hmem_train : MemLp (raisedCosineStationaryTrain P Ts β I hImem t) 2 μ :=
    Lp.memLp_of_cauchy_tendsto one_le_two
      (fun j ↦ (Lp.memLp (SP j)).ae_eq (hS_ae_SP j).symm) _ heLp_tendsto
  set T_Lp : Lp ℝ 2 μ := hmem_train.toLp (raisedCosineStationaryTrain P Ts β I hImem t)
  have hSP_to_T : Tendsto SP Filter.atTop (nhds T_Lp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ j : ℕ,
        ‖SP j - T_Lp‖ = (eLpNorm (S j - raisedCosineStationaryTrain P Ts β I hImem t)
          2 μ).toReal := by
      intro j
      rw [Lp.norm_def]
      congr 1
      have hae_sub : (⇑(SP j - T_Lp) : Ω × ℝ → ℝ) =ᵐ[μ]
          (S j - raisedCosineStationaryTrain P Ts β I hImem t) := by
        filter_upwards [Lp.coeFn_sub (SP j) T_Lp, hS_ae_SP j, hmem_train.coeFn_toLp]
          with p h1 h2 h3
        rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]
      exact eLpNorm_congr_ae hae_sub
    simp_rw [hnorm_eq]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp heLp_tendsto
  have hSP_to_L : Tendsto SP Filter.atTop (nhds L) :=
    (tendsto_raisedCosinePulseTrainPartial_prod_lp hTs hβ₀ hβ₁ hImem hIorth t).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 4))
  have hTL : T_Lp = L := tendsto_nhds_unique hSP_to_T hSP_to_L
  have hcoe : (raisedCosineStationaryTrain P Ts β I hImem t : Ω × ℝ → ℝ) =ᵐ[μ] ⇑T_Lp :=
    hmem_train.coeFn_toLp.symm
  rwa [hTL] at hcoe

/-- Every time evaluation of `PaperLib.Fourier.raisedCosineStationaryTrain` belongs to
`L²(P ⊗ uniformMeasure 0 Ts)` under `[IsProbabilityMeasure P]` and symbol orthonormality. -/
theorem memLp_raisedCosineStationaryTrain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Ts β : ℝ} (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t : ℝ) :
    MemLp (raisedCosineStationaryTrain P Ts β I hImem t) 2
      (P.prod (uniformMeasure 0 Ts)) :=
  (Lp.memLp (raisedCosineStationaryTrainLp P hTs hβ₀ hβ₁ I hImem t)).ae_eq
    (raisedCosineStationaryTrain_ae_eq_lp hTs hβ₀ hβ₁ hImem hIorth t).symm

/-- Zero expectation of the random-epoch stationarized pulse train. -/
theorem integral_raisedCosineStationaryTrain_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hImean : ∀ k : ℤ, ∫ ω, I k ω ∂P = 0)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t : ℝ) :
    ∫ p, raisedCosineStationaryTrain P Ts β I hImem t p
      ∂(P.prod (uniformMeasure 0 Ts)) = 0 := by
  have _ : IsProbabilityMeasure (uniformMeasure 0 Ts) :=
    isProbabilityMeasure_uniformMeasure hTs
  let oneLp : Lp ℝ 2 (P.prod (uniformMeasure 0 Ts)) :=
    (memLp_const (p := 2) (μ := P.prod (uniformMeasure 0 Ts)) (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  have h1 : ∫ p, raisedCosineStationaryTrain P Ts β I hImem t p
        ∂(P.prod (uniformMeasure 0 Ts)) =
      ⟪raisedCosineStationaryTrainLp P hTs hβ₀ hβ₁ I hImem t, oneLp⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [raisedCosineStationaryTrain_ae_eq_lp hTs hβ₀ hβ₁ hImem hIorth t,
      (memLp_const (p := 2) (μ := P.prod (uniformMeasure 0 Ts)) (1 : ℝ)).coeFn_toLp] with
      p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, one_mul]
  rw [h1, raisedCosineStationaryTrainLp_def]
  have hsum : HasSum
      (fun k : ℤ ↦
        ⟪(memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
            (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)),
          oneLp⟫_ℝ)
      ⟪∑' k : ℤ,
          (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
            (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)),
        oneLp⟫_ℝ := by
    simpa only [innerSLFlip_apply_apply] using
      (innerSLFlip ℝ oneLp).hasSum (summable_prod_pulseTermLp hTs hβ₀ hβ₁ hImem hIorth t).hasSum
  have hzero : ∀ k : ℤ,
      ⟪(memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp
          (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2)),
        oneLp⟫_ℝ = 0 := by
    intro k
    rw [L2.inner_def]
    have hae : (fun p : Ω × ℝ ↦ inner ℝ
        ((memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).toLp _ p)
        (oneLp p)) =ᵐ[P.prod (uniformMeasure 0 Ts)]
        fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t - (k : ℝ) * Ts - p.2) := by
      filter_upwards [(memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t).coeFn_toLp,
        (memLp_const (p := 2) (μ := P.prod (uniformMeasure 0 Ts)) (1 : ℝ)).coeFn_toLp]
        with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, conj_trivial, one_mul]
    rw [integral_congr_ae hae,
      MeasureTheory.integral_prod_mul (f := I k)
        (g := fun θ ↦ raisedCosinePulse Ts β (t - (k : ℝ) * Ts - θ)),
      hImean k, zero_mul]
  have hzero_sum : HasSum (fun _ : ℤ ↦ (0 : ℝ)) 0 := hasSum_zero
  simp_rw [hzero] at hsum
  exact hsum.unique hzero_sum

/-- **Proakis Pulse-Train Autocorrelation Identity**: for uncorrelated mean-zero unit-variance
symbols `{I_k}` and uniform symbol epoch `Θ ~ Uniform(0, Ts]`, the autocovariance of
`raisedCosineStationaryTrain` equals `raisedCosineAutocorr Ts β (t₁ - t₂)`. -/
theorem integral_raisedCosineStationaryTrain_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0)
    (t₁ t₂ : ℝ) :
    ∫ p, raisedCosineStationaryTrain P Ts β I hImem t₁ p *
        raisedCosineStationaryTrain P Ts β I hImem t₂ p
      ∂(P.prod (uniformMeasure 0 Ts)) =
      raisedCosineAutocorr Ts β (t₁ - t₂) := by
  have _ : IsProbabilityMeasure (uniformMeasure 0 Ts) :=
    isProbabilityMeasure_uniformMeasure hTs
  let f := fun k : ℤ ↦ (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t₁).toLp
    (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t₁ - (k : ℝ) * Ts - p.2))
  let g := fun k : ℤ ↦ (memLp_raisedCosinePulseTerm_prod hTs hβ₀ hβ₁ hImem k t₂).toLp
    (fun p : Ω × ℝ ↦ I k p.1 * raisedCosinePulse Ts β (t₂ - (k : ℝ) * Ts - p.2))
  have hL2 : ∫ p, raisedCosineStationaryTrain P Ts β I hImem t₁ p *
        raisedCosineStationaryTrain P Ts β I hImem t₂ p
      ∂(P.prod (uniformMeasure 0 Ts)) =
      ⟪∑' j : ℤ, f j, ∑' k : ℤ, g k⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [raisedCosineStationaryTrain_ae_eq_lp hTs hβ₀ hβ₁ hImem hIorth t₁,
      raisedCosineStationaryTrain_ae_eq_lp hTs hβ₀ hβ₁ hImem hIorth t₂] with p hp1 hp2
    rw [hp1, hp2, RCLike.inner_apply, conj_trivial, mul_comm, raisedCosineStationaryTrainLp_def,
      raisedCosineStationaryTrainLp_def]
  have hf := summable_prod_pulseTermLp hTs hβ₀ hβ₁ hImem hIorth t₁
  have hg := summable_prod_pulseTermLp hTs hβ₀ hβ₁ hImem hIorth t₂
  have h1 : HasSum (fun j : ℤ ↦ ⟪f j, ∑' k : ℤ, g k⟫_ℝ) ⟪∑' j : ℤ, f j, ∑' k : ℤ, g k⟫_ℝ := by
    simpa only [innerSLFlip_apply_apply] using (innerSLFlip ℝ (∑' k : ℤ, g k)).hasSum hf.hasSum
  have hdiag : ∀ j : ℤ, ⟪f j, ∑' k : ℤ, g k⟫_ℝ =
      Ts⁻¹ * ∫ θ in (0 : ℝ)..Ts,
        raisedCosinePulse Ts β (t₁ - (j : ℝ) * Ts - θ) *
          raisedCosinePulse Ts β (t₂ - (j : ℝ) * Ts - θ) := by
    intro j
    have h2 : HasSum (fun k : ℤ ↦ ⟪f j, g k⟫_ℝ) ⟪f j, ∑' k : ℤ, g k⟫_ℝ := by
      simpa only [innerSL_apply_apply] using (innerSL ℝ (f j)).hasSum hg.hasSum
    rw [← h2.tsum_eq, tsum_eq_single j]
    · dsimp [f, g]
      rw [inner_prod_pulseTerm_eq hTs hβ₀ hβ₁ hImem, hIorth j j, ite_eq_left rfl, one_mul]
    · intro k hkj
      dsimp [f, g]
      rw [inner_prod_pulseTerm_eq hTs hβ₀ hβ₁ hImem, hIorth j k, ite_eq_right hkj.symm, zero_mul]
  rw [hL2]
  simp_rw [hdiag] at h1
  exact h1.unique (pulse_interval_sum_eq hTs hβ₀ hβ₁ t₁ t₂)

/-- Constant variance `E[X(t)^2] = 1 - β / 4` of the random-epoch stationarized pulse train. -/
theorem integral_raisedCosineStationaryTrain_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t : ℝ) :
    ∫ p, raisedCosineStationaryTrain P Ts β I hImem t p ^ 2
      ∂(P.prod (uniformMeasure 0 Ts)) = 1 - β / 4 := by
  have h := integral_raisedCosineStationaryTrain_mul hTs hβ₀ hβ₁ hImem hIorth t t
  rw [sub_self, raisedCosineAutocorr_zero hTs] at h
  simpa only [sq] using h

/-- Weak stationarity of the random-epoch raised-cosine pulse train on
`ProbabilityTheory.IsWeaklyStationaryField`. -/
theorem isWeaklyStationaryField_raisedCosineStationaryTrain {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hImean : ∀ k : ℤ, ∫ ω, I k ω ∂P = 0)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) :
    ProbabilityTheory.IsWeaklyStationaryField (P.prod (uniformMeasure 0 Ts))
      (fun (_ : Unit) (t : ℝ) (p : Ω × ℝ) ↦
        (raisedCosineStationaryTrain P Ts β I hImem t p : ℂ))
      0
      (fun τ _ _ ↦ (raisedCosineAutocorr Ts β τ : ℂ)) where
  memLp_two _ t :=
    Complex.ofRealCLM.comp_memLp'
      (memLp_raisedCosineStationaryTrain P hTs hβ₀ hβ₁ hImem hIorth t)
  integral_eq _ t := by
    rw [integral_complex_ofReal,
      integral_raisedCosineStationaryTrain_eq_zero hTs hβ₀ hβ₁ hImem hImean hIorth t]
    simp
  cov_eq _ _ s h := by
    simp only [Pi.zero_apply, sub_zero, Complex.conj_ofReal]
    have heq : (fun p : Ω × ℝ ↦
        (raisedCosineStationaryTrain P Ts β I hImem (s + h) p : ℂ) *
          (raisedCosineStationaryTrain P Ts β I hImem s p : ℂ)) =
        fun p : Ω × ℝ ↦
          ((raisedCosineStationaryTrain P Ts β I hImem (s + h) p *
            raisedCosineStationaryTrain P Ts β I hImem s p : ℝ) : ℂ) := by
      ext p; push_cast; ring
    rw [heq, integral_complex_ofReal,
      integral_raisedCosineStationaryTrain_mul hTs hβ₀ hβ₁ hImem hIorth (s + h) s,
      add_sub_cancel_left]

/-- Mean-square continuity of `raisedCosineStationaryTrain`: `E[(X(t + h) - X(t))^2] → 0` as
`h → 0`. -/
theorem tendsto_raisedCosineStationaryTrain_meanSquare_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Ts β : ℝ}
    (hTs : 0 < Ts) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    {I : ℤ → Ω → ℝ} (hImem : ∀ k : ℤ, MemLp (I k) 2 P)
    (hIorth : ∀ j k : ℤ, ∫ ω, I j ω * I k ω ∂P = if j = k then 1 else 0) (t : ℝ) :
    Filter.Tendsto
      (fun h : ℝ ↦ ∫ p, (raisedCosineStationaryTrain P Ts β I hImem (t + h) p -
        raisedCosineStationaryTrain P Ts β I hImem t p) ^ 2
        ∂(P.prod (uniformMeasure 0 Ts)))
      (nhds 0) (nhds 0) := by
  have _ : IsProbabilityMeasure (uniformMeasure 0 Ts) :=
    isProbabilityMeasure_uniformMeasure hTs
  have heq : (fun h : ℝ ↦ ∫ p,
      (raisedCosineStationaryTrain P Ts β I hImem (t + h) p -
        raisedCosineStationaryTrain P Ts β I hImem t p) ^ 2
        ∂(P.prod (uniformMeasure 0 Ts))) =
      fun h : ℝ ↦ 2 * (1 - β / 4) - 2 * raisedCosineAutocorr Ts β h := by
    ext h
    have hm1 := memLp_raisedCosineStationaryTrain P hTs hβ₀ hβ₁ hImem hIorth (t + h)
    have hm2 := memLp_raisedCosineStationaryTrain P hTs hβ₀ hβ₁ hImem hIorth t
    have hi1 : Integrable (fun p ↦ raisedCosineStationaryTrain P Ts β I hImem (t + h) p ^ 2)
        (P.prod (uniformMeasure 0 Ts)) := hm1.integrable_sq
    have hi2 : Integrable (fun p ↦ raisedCosineStationaryTrain P Ts β I hImem t p ^ 2)
        (P.prod (uniformMeasure 0 Ts)) := hm2.integrable_sq
    have him : Integrable (fun p ↦ raisedCosineStationaryTrain P Ts β I hImem (t + h) p *
        raisedCosineStationaryTrain P Ts β I hImem t p)
        (P.prod (uniformMeasure 0 Ts)) := hm1.integrable_mul hm2
    have hexp : (fun p : Ω × ℝ ↦
        (raisedCosineStationaryTrain P Ts β I hImem (t + h) p -
          raisedCosineStationaryTrain P Ts β I hImem t p) ^ 2) =
        fun p : Ω × ℝ ↦
          (raisedCosineStationaryTrain P Ts β I hImem (t + h) p ^ 2 +
            raisedCosineStationaryTrain P Ts β I hImem t p ^ 2) -
          2 * (raisedCosineStationaryTrain P Ts β I hImem (t + h) p *
            raisedCosineStationaryTrain P Ts β I hImem t p) := by
      ext p; ring
    have hi12 : Integrable (fun p : Ω × ℝ ↦
        raisedCosineStationaryTrain P Ts β I hImem (t + h) p ^ 2 +
          raisedCosineStationaryTrain P Ts β I hImem t p ^ 2)
        (P.prod (uniformMeasure 0 Ts)) := hi1.add hi2
    have him2 : Integrable (fun p : Ω × ℝ ↦
        2 * (raisedCosineStationaryTrain P Ts β I hImem (t + h) p *
          raisedCosineStationaryTrain P Ts β I hImem t p))
        (P.prod (uniformMeasure 0 Ts)) := him.const_mul 2
    rw [hexp, integral_sub hi12 him2, integral_add hi1 hi2,
      integral_const_mul, integral_raisedCosineStationaryTrain_sq hTs hβ₀ hβ₁ hImem hIorth (t + h),
      integral_raisedCosineStationaryTrain_sq hTs hβ₀ hβ₁ hImem hIorth t,
      integral_raisedCosineStationaryTrain_mul hTs hβ₀ hβ₁ hImem hIorth (t + h) t,
      add_sub_cancel_left]
    ring
  rw [heq]
  have hlim := (tendsto_raisedCosineAutocorr_zero hTs hβ₀ hβ₁).const_mul 2
  have hsub := tendsto_const_nhds (x := 2 * (1 - β / 4)).sub hlim
  simpa [sub_self] using hsub

end PaperLib.Fourier
