module

public import PaperLib.Probability.Diffusion.ScaleSpeed
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.LevyProcess.SkorokhodDifferential
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.StochasticInterval
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Probability.Process.TimeIntegral

/-!
# Time-Changed Reflected Brownian Motion for Piecewise-Continuous Diffusions

This module develops continuous-time optional sampling, compactly supported piecewise-continuous
Feller scale functions and inverses, and time-changed upper-reflected Brownian motions on an
arbitrary filtered probability space carrying a continuous Brownian motion via Lévy's martingale
characterization:

1. **Optional sampling (`PaperLib.MeasureTheory.Martingale`)**:
   `setIntegral_stoppedValue_min_eq_of_le_continuous` for `L²`-bounded continuous martingales.
2. **Piecewise-continuous Feller scale (`PaperLib.ProbabilityTheory`)**: `IsCompactPiecewiseSDE`,
   `compactScaleDeriv`, `compactScaleFunction`, `compactScaleInv`, and `timeChangedVol`.
3. **Time-changed reflected Brownian motion (`PaperLib.ProbabilityTheory`)**:
   `skorokhodUpperReflect`, `skorokhodUpperRegulator`, `timeChangeClock`, `timeChangeInv`,
   `reflectedSDEFiltration`, `timeChangedBrownian`, `isFilteredPreBrownianReal_timeChanged`, and
   the glued Wiener space instantiation `gluedWienerFiltration` /
   `isFilteredPreBrownianReal_timeChanged_glued`.

## Main declarations

* `PaperLib.MeasureTheory.Martingale.setIntegral_stoppedValue_min_eq_of_le_continuous`
* `PaperLib.ProbabilityTheory.IsCompactPiecewiseSDE`,
  `PaperLib.ProbabilityTheory.compactScaleDeriv`,
  `PaperLib.ProbabilityTheory.compactScaleFunction`,
  `PaperLib.ProbabilityTheory.compactScaleInv`,
  `PaperLib.ProbabilityTheory.timeChangedVol`
* `PaperLib.ProbabilityTheory.skorokhodUpperReflect`,
  `PaperLib.ProbabilityTheory.skorokhodUpperRegulator`,
  `PaperLib.ProbabilityTheory.timeChangeClock`, `PaperLib.ProbabilityTheory.timeChangeInv`,
  `PaperLib.ProbabilityTheory.reflectedSDEFiltration`,
  `PaperLib.ProbabilityTheory.timeChangedBrownian`,
  `PaperLib.ProbabilityTheory.isFilteredPreBrownianReal_timeChanged`,
  `PaperLib.ProbabilityTheory.gluedWienerFiltration`,
  `PaperLib.ProbabilityTheory.isFilteredPreBrownianReal_gluedWienerFiltration`,
  `PaperLib.ProbabilityTheory.isFilteredPreBrownianReal_timeChanged_glued`

## References

* [W. Feller, *Diffusion Processes in One Dimension*][feller1954] (1954), Trans. Amer. Math. Soc.
  **77**, 1–31, doi:10.1090/s0002-9947-1954-0063607-6.
* [P.-L. Lions, A.-S. Sznitman, *Stochastic differential equations with reflecting boundary
  conditions*][lionssznitman1984] (1984), Comm. Pure Appl. Math. **37**, 511–537,
  doi:10.1002/cpa.3160370408.
* [L. Kruk, J. Lehoczky, K. Ramanan, S. Shreve, *An explicit formula for the Skorokhod map on
  `[0, a]`*][kruk2007] (2007), Ann. Probab. **35**, 1740–1768, doi:10.1214/009117906000000890.
* [D. Revuz, M. Yor, *Continuous Martingales and Brownian Motion*][revuzyor1999] (1999), 3rd ed.,
  Springer, doi:10.1007/978-3-662-06400-9.
* [I. Karatzas, S. E. Shreve, *Brownian Motion and Stochastic Calculus*][karatzasshreve1998]
  (1998), 2nd ed., Springer, doi:10.1007/978-1-4612-0949-2.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal Interval NNReal Topology

namespace PaperLib

/-! ### Section 1: Continuous-time optional sampling wrapper -/

namespace MeasureTheory.Martingale
/-- Finite-horizon set-integral optional sampling for a continuous `L²`-bounded martingale `M` at
stopping times `σ ≤ τ` over an `ℱ_σ`-measurable event `A`. -/
theorem setIntegral_stoppedValue_min_eq_of_le_continuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hcont : ∀ ω, Continuous (fun t ↦ M t ω)) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) (hστ : ∀ ω, σ ω ≤ τ ω) (T : ℝ≥0)
    (hMT : MemLp (M T) 2 P) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    Integrable (stoppedValue M (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0))) (P.restrict A) ∧
      Integrable (stoppedValue M (fun ω ↦ min (σ ω) (T : WithTop ℝ≥0))) (P.restrict A) ∧
      ∫ ω in A, stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P =
        ∫ ω in A, stoppedValue M (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω ∂P :=
  _root_.ProbabilityTheory.setIntegral_stoppedValue_min_eq_of_le_of_dominated hM hcont hσ hτ hστ T
    ((hM.memLp_sSup_abs_Icc (.of_forall hcont) T hMT).integrable one_le_two)
    (.of_forall fun ω t ht ↦ le_csSup (isCompact_Icc.image (hcont ω).abs).bddAbove
      ⟨t, ⟨zero_le, ht⟩, rfl⟩) hA
end MeasureTheory.Martingale

private lemma setIntegral_stoppedValue_min_eq_of_le_of_dominated_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ P)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) {σ τ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) (hστ : ∀ ω, σ ω ≤ τ ω) (T : ℝ≥0)
    {Y : Ω → ℝ} (hY : Integrable Y P) (hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |M t ω| ≤ Y ω)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    Integrable (stoppedValue M (fun ω ↦ min (τ ω) (T : WithTop ℝ≥0))) (P.restrict A) ∧
      Integrable (stoppedValue M (fun ω ↦ min (σ ω) (T : WithTop ℝ≥0))) (P.restrict A) ∧
      ∫ ω in A, stoppedValue M (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P =
        ∫ ω in A, stoppedValue M (fun ω' ↦ min (σ ω') (T : WithTop ℝ≥0)) ω ∂P := by
  let cut (ρ : Ω → WithTop ℝ≥0) ω : WithTop ℝ≥0 := min (ρ ω) (T : WithTop ℝ≥0)
  let seq (ρ : Ω → WithTop ℝ≥0) (n : ℕ) ω := cut (dyadicCeilTime n ∘ ρ) ω
  have hst {ρ} (hρ : IsStoppingTime ℱ ρ) n := (hρ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hcnt ρ n : (range (seq ρ n)).Countable := (countable_range_dyadicCeilTime ρ n).range_min
    ((countable_singleton _).mono range_const_subset)
  have hint {ρ} (hρ : IsStoppingTime ℱ ρ) n : Integrable (stoppedValue M (seq ρ n)) P :=
    hM.integrable_stoppedValue_of_countable_range (hst hρ n) (hcnt ρ n) fun _ ↦ min_le_right _ _
  have hset_n n : ∫ ω in A, stoppedValue M (seq τ n) ω ∂P =
      ∫ ω in A, stoppedValue M (seq σ n) ω ∂P := by
    have hce := hM.stoppedValue_min_ae_eq_condExp_of_countable_range (hst hτ n)
      (hσ.dyadicCeilTime n) (hcnt τ n) (countable_range_dyadicCeilTime σ n)
      (fun _ ↦ min_le_right _ _)
    have hseq : (fun ω ↦ min (dyadicCeilTime n (σ ω)) (seq τ n ω)) = seq σ n := funext fun ω ↦ by
      dsimp only [seq, cut, Function.comp_apply]
      rw [← min_assoc, min_eq_left (monotone_dyadicCeilTime n (hστ ω))]
    change (stoppedValue M fun ω ↦ min (dyadicCeilTime n (σ ω)) (seq τ n ω)) =ᵐ[P] _ at hce
    rw [hseq] at hce
    rw [← setIntegral_condExp (hσ.dyadicCeilTime n).measurableSpace_le (hint hτ n)
      (hσ.measurableSpace_mono (hσ.dyadicCeilTime n) (fun ω ↦ le_dyadicCeilTime n (σ ω)) A hA)]
    exact setIntegral_congr_ae (hσ.measurableSpace_le A hA) (hce.symm.mono fun _ h _ ↦ h)
  have hdom_cut ρ : ∀ᵐ ω ∂(P.restrict A), ‖stoppedValue M (cut ρ) ω‖ ≤ Y ω :=
    (ae_restrict_of_ae (s := A) hdom).mono fun ω hω ↦ by
      simpa only [stoppedValue, Real.norm_eq_abs] using hω _ ((WithTop.untopA_le_iff
        (lt_of_le_of_lt (min_le_right _ _) (WithTop.coe_lt_top T)).ne).mpr (min_le_right _ _))
  have hlim_cut ρ : ∀ᵐ ω ∂(P.restrict A),
      Tendsto (fun n ↦ stoppedValue M (seq ρ n) ω) atTop (𝓝 (stoppedValue M (cut ρ) ω)) :=
    (ae_restrict_of_ae (s := A) hcont).mono fun ω hcω ↦ by
      simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), seq, cut,
        Function.comp_apply] using
        tendsto_stoppedProcess_dyadicCeilTime M ρ T ω hcω.continuousAt.continuousWithinAt
  have hae {ρ} (hρ : IsStoppingTime ℱ ρ) n :=
    ((hint hρ n).integrableOn (s := A)).aestronglyMeasurable
  have hint_cut {ρ} (hρ : IsStoppingTime ℱ ρ) :
      Integrable (stoppedValue M (cut ρ)) (P.restrict A) :=
    hY.integrableOn.mono' (aestronglyMeasurable_of_tendsto_ae atTop (hae hρ) (hlim_cut ρ))
      (hdom_cut ρ)
  have hL {ρ} (hρ : IsStoppingTime ℱ ρ) := tendsto_integral_of_dominated_convergence Y
    (hae hρ) hY.integrableOn (fun n ↦ hdom_cut (dyadicCeilTime n ∘ ρ)) (hlim_cut ρ)
  have hL_τ := hL hτ; simp_rw [hset_n] at hL_τ
  exact ⟨hint_cut hτ, hint_cut hσ, tendsto_nhds_unique hL_τ (hL hσ)⟩

/-! ### Section 2: Compactly supported piecewise-continuous Feller scale and inverse -/

namespace ProbabilityTheory
section CompactPiecewiseScale
/-- Predicate bundling a compactly supported bounded drift `μ` on `[l, r]` and a uniformly
elliptic bounded volatility `σ`, both continuous away from a finite jump set `K`. -/
structure IsCompactPiecewiseSDE (μ σ : ℝ → ℝ) (K : Finset ℝ) (l r c_σ C_σ B_μ : ℝ) : Prop where
  hlr : l ≤ r
  hc_σ : 0 < c_σ
  hμ_supp : ∀ x ∉ Set.Icc l r, μ x = 0
  hμ_bdd : ∀ x, |μ x| ≤ B_μ
  hσ_bdd : ∀ x, c_σ ≤ σ x ∧ σ x ≤ C_σ
  h_cont : ∀ x ∉ (K : Set ℝ), ContinuousAt μ x ∧ ContinuousAt σ x

/-- Equivalence unfolding `IsCompactPiecewiseSDE`. -/
@[grind =]
theorem isCompactPiecewiseSDE_iff {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ} :
    IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ ↔
      l ≤ r ∧ 0 < c_σ ∧ (∀ x ∉ Set.Icc l r, μ x = 0) ∧ (∀ x, |μ x| ≤ B_μ) ∧
        (∀ x, c_σ ≤ σ x ∧ σ x ≤ C_σ) ∧
        (∀ x ∉ (K : Set ℝ), ContinuousAt μ x ∧ ContinuousAt σ x) :=
  ⟨fun h ↦ ⟨h.hlr, h.hc_σ, h.hμ_supp, h.hμ_bdd, h.hσ_bdd, h.h_cont⟩,
    fun ⟨hlr, hc_σ, h1, h2, h3, h4⟩ ↦ ⟨hlr, hc_σ, h1, h2, h3, h4⟩⟩

private lemma measurable_of_continuousAt_compl_finset {f : ℝ → ℝ} {K : Finset ℝ}
    (hf : ∀ x ∉ (K : Set ℝ), ContinuousAt f x) : Measurable f := fun s hs ↦ by
  let U : Set ℝ := (K : Set ℝ)ᶜ
  have hc : Continuous (fun x : U ↦ f x.1) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hf x.1 x.2).comp continuousAt_subtype_val
  have hp : f ⁻¹' s = (Subtype.val '' ((fun x : U ↦ f x.1) ⁻¹' s)) ∪ (f ⁻¹' s ∩ K) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists,
      exists_and_right, exists_eq_right, Set.mem_inter_iff]
    by_cases hx : x ∈ (K : Set ℝ) <;> simp [U, hx]
  rw [hp]
  exact ((MeasurableEmbedding.subtype_coe K.finite_toSet.isClosed.isOpen_compl.measurableSet
    ).measurableSet_image.mpr (hc.measurable hs)).union
    (K.finite_toSet.inter_of_right _).measurableSet

namespace IsCompactPiecewiseSDE
variable {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
lemma B_μ_nonneg (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) : 0 ≤ B_μ :=
  (abs_nonneg (μ 0)).trans (h.hμ_bdd 0)

lemma c_σ_le_C_σ (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) : c_σ ≤ C_σ :=
  (h.hσ_bdd 0).1.trans (h.hσ_bdd 0).2

lemma C_σ_pos (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) : 0 < C_σ :=
  h.hc_σ.trans_le h.c_σ_le_C_σ

lemma σ_pos (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x : ℝ) : 0 < σ x :=
  h.hc_σ.trans_le (h.hσ_bdd x).1

lemma σ_ne_zero (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x : ℝ) : σ x ≠ 0 :=
  (h.σ_pos x).ne'

theorem measurable_μ (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) : Measurable μ :=
  measurable_of_continuousAt_compl_finset fun x hx ↦ (h.h_cont x hx).1

theorem measurable_σ (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) : Measurable σ :=
  measurable_of_continuousAt_compl_finset fun x hx ↦ (h.h_cont x hx).2
end IsCompactPiecewiseSDE

/-- Feller scale derivative `s'(x) = exp (-∫ u in 0..x, 2 μ(u) / σ(u)²)` anchored at `0`. -/
noncomputable def compactScaleDeriv (μ σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  scaleDeriv μ (fun u ↦ σ u ^ 2) 0 x

/-- Definitional expansion of `PaperLib.ProbabilityTheory.compactScaleDeriv`. -/
lemma compactScaleDeriv_def (μ σ : ℝ → ℝ) :
    compactScaleDeriv μ σ = scaleDeriv μ (fun u ↦ σ u ^ 2) 0 := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.compactScaleDeriv`. -/
@[grind =]
lemma compactScaleDeriv_apply (μ σ : ℝ → ℝ) (x : ℝ) :
    compactScaleDeriv μ σ x = scaleDeriv μ (fun u ↦ σ u ^ 2) 0 x := by rfl

/-- At `x = 0`, `compactScaleDeriv μ σ 0 = 1`. -/
@[simp]
theorem compactScaleDeriv_self (μ σ : ℝ → ℝ) : compactScaleDeriv μ σ 0 = 1 :=
  scaleDeriv_self μ _ 0

/-- `compactScaleDeriv μ σ x` is unconditionally strictly positive. -/
theorem compactScaleDeriv_pos (μ σ : ℝ → ℝ) (x : ℝ) : 0 < compactScaleDeriv μ σ x :=
  scaleDeriv_pos μ _ 0 x

/-- `compactScaleDeriv μ σ x` is unconditionally nonzero. -/
theorem compactScaleDeriv_ne_zero (μ σ : ℝ → ℝ) (x : ℝ) : compactScaleDeriv μ σ x ≠ 0 :=
  scaleDeriv_ne_zero μ _ 0 x

/-- Feller scale function `S(x) = ∫ y in 0..x, compactScaleDeriv μ σ y` anchored at `0`. -/
noncomputable def compactScaleFunction (μ σ : ℝ → ℝ) (x : ℝ) : ℝ :=
  scaleFunction μ (fun u ↦ σ u ^ 2) 0 x

/-- Definitional expansion of `PaperLib.ProbabilityTheory.compactScaleFunction`. -/
lemma compactScaleFunction_def (μ σ : ℝ → ℝ) :
    compactScaleFunction μ σ = scaleFunction μ (fun u ↦ σ u ^ 2) 0 := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.compactScaleFunction`. -/
@[grind =]
lemma compactScaleFunction_apply (μ σ : ℝ → ℝ) (x : ℝ) :
    compactScaleFunction μ σ x = scaleFunction μ (fun u ↦ σ u ^ 2) 0 x := by rfl

/-- At `x = 0`, `compactScaleFunction μ σ 0 = 0`. -/
@[simp]
theorem compactScaleFunction_self (μ σ : ℝ → ℝ) : compactScaleFunction μ σ 0 = 0 :=
  scaleFunction_self μ _ 0

/-- Global functional inverse `Q = S⁻¹` of `PaperLib.ProbabilityTheory.compactScaleFunction`. -/
noncomputable def compactScaleInv (μ σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFun (compactScaleFunction μ σ) y

/-- Definitional expansion of `PaperLib.ProbabilityTheory.compactScaleInv`. -/
lemma compactScaleInv_def (μ σ : ℝ → ℝ) :
    compactScaleInv μ σ = Function.invFun (compactScaleFunction μ σ) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.compactScaleInv`. -/
@[grind =]
lemma compactScaleInv_apply (μ σ : ℝ → ℝ) (y : ℝ) :
    compactScaleInv μ σ y = Function.invFun (compactScaleFunction μ σ) y := by rfl

/-- Time-changed volatility `s'(Q(y)) * σ(Q(y))` in natural-scale coordinates. -/
noncomputable def timeChangedVol (μ σ : ℝ → ℝ) (y : ℝ) : ℝ :=
  compactScaleDeriv μ σ (compactScaleInv μ σ y) * σ (compactScaleInv μ σ y)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.timeChangedVol`. -/
lemma timeChangedVol_def (μ σ : ℝ → ℝ) : timeChangedVol μ σ = fun y ↦
    compactScaleDeriv μ σ (compactScaleInv μ σ y) * σ (compactScaleInv μ σ y) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.timeChangedVol`. -/
@[grind =]
lemma timeChangedVol_apply (μ σ : ℝ → ℝ) (y : ℝ) : timeChangedVol μ σ y =
    compactScaleDeriv μ σ (compactScaleInv μ σ y) * σ (compactScaleInv μ σ y) := by rfl

namespace IsCompactPiecewiseSDE
variable {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
private lemma measurable_scaleIntegrand (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    Measurable (fun u ↦ 2 * μ u / σ u ^ 2) :=
  (measurable_const.mul h.measurable_μ).div (h.measurable_σ.pow_const 2)

private lemma abs_scaleIntegrand_le (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (u : ℝ) :
    |2 * μ u / σ u ^ 2| ≤ 2 * B_μ / c_σ ^ 2 := by
  rw [abs_div, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos (h.σ_pos u))]
  exact div_le_div₀ (mul_nonneg zero_le_two h.B_μ_nonneg)
    (mul_le_mul_of_nonneg_left (h.hμ_bdd u) zero_le_two) (sq_pos_of_pos h.hc_σ)
    (pow_le_pow_left₀ h.hc_σ.le (h.hσ_bdd u).1 2)

private lemma intervalIntegrable_scaleIntegrand (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    (a b : ℝ) : IntervalIntegrable (fun u ↦ 2 * μ u / σ u ^ 2) volume a b :=
  (intervalIntegrable_const (μ := volume) (c := 2 * B_μ / c_σ ^ 2)).mono_fun
    h.measurable_scaleIntegrand.aestronglyMeasurable (.of_forall fun u ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (mul_nonneg zero_le_two h.B_μ_nonneg) (sq_nonneg _))] using h.abs_scaleIntegrand_le u)

private lemma abs_integral_scaleIntegrand_le (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    (x : ℝ) : |∫ u in (0 : ℝ)..x, 2 * μ u / σ u ^ 2| ≤ (r - l) * (2 * B_μ / c_σ ^ 2) := by
  let q u := 2 * μ u / σ u ^ 2; let g := (Set.Icc l r).indicator (fun _ ↦ 2 * B_μ / c_σ ^ 2)
  have hg : Integrable g volume := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hle u : ‖q u‖ ≤ g u := by
    rw [Real.norm_eq_abs]; dsimp only [g]
    by_cases hu : u ∈ Set.Icc l r
    · rw [Set.indicator_of_mem hu]; exact h.abs_scaleIntegrand_le u
    · rw [Set.indicator_of_notMem hu]; simp [q, h.hμ_supp u hu]
  rw [← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (h.intervalIntegrable_scaleIntegrand 0 x).def'.norm hg.integrableOn
    measurableSet_uIoc fun _ _ ↦ hle _).trans ((setIntegral_le_integral hg
    (.of_forall fun _ ↦ (norm_nonneg _).trans (hle _))).trans_eq ?_))
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le h.hlr]

/-- Explicit global lower bound on `compactScaleDeriv μ σ`. -/
theorem compactScaleDeriv_ge (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x : ℝ) :
    Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) ≤ compactScaleDeriv μ σ x := by
  rw [compactScaleDeriv_apply, scaleDeriv_apply, Real.exp_le_exp]
  linarith [(abs_le.mp (h.abs_integral_scaleIntegrand_le x)).2]

/-- Explicit global upper bound on `compactScaleDeriv μ σ`. -/
theorem compactScaleDeriv_le (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (x : ℝ) :
    compactScaleDeriv μ σ x ≤ Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) := by
  rw [compactScaleDeriv_apply, scaleDeriv_apply, Real.exp_le_exp]
  linarith [(abs_le.mp (h.abs_integral_scaleIntegrand_le x)).1]

/-- Global continuity of `compactScaleDeriv μ σ` even across the jump set `K`. -/
theorem continuous_compactScaleDeriv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    Continuous (compactScaleDeriv μ σ) := by
  have hLip : LipschitzWith (2 * B_μ / c_σ ^ 2).toNNReal
      (fun x ↦ ∫ u in (0 : ℝ)..x, 2 * μ u / σ u ^ 2) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (div_nonneg
        (mul_nonneg zero_le_two h.B_μ_nonneg) (sq_nonneg _)),
        intervalIntegral.integral_interval_sub_left (h.intervalIntegrable_scaleIntegrand 0 x)
          (h.intervalIntegrable_scaleIntegrand 0 y), ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ by
        rw [Real.norm_eq_abs]; exact h.abs_scaleIntegrand_le u
  rw [show compactScaleDeriv μ σ = fun x ↦ Real.exp (-(∫ u in (0 : ℝ)..x, 2 * μ u / σ u ^ 2))
    from (funext fun x ↦ by rw [compactScaleDeriv_apply, scaleDeriv_apply])]
  exact Real.continuous_exp.comp hLip.continuous.neg

/-- Pointwise differentiability of `compactScaleDeriv μ σ` away from the jump set `K`. -/
theorem hasDerivAt_compactScaleDeriv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {x : ℝ} (hx : x ∉ (K : Set ℝ)) :
    HasDerivAt (compactScaleDeriv μ σ) (-(2 * μ x / σ x ^ 2) * compactScaleDeriv μ σ x) x := by
  have hQ := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable_scaleIntegrand 0 x)
    h.measurable_scaleIntegrand.stronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousAt_const.mul (h.h_cont x hx).1).div ((h.h_cont x hx).2.pow 2)
      (pow_ne_zero 2 (h.σ_ne_zero x)))
  rw [show compactScaleDeriv μ σ = fun z ↦ Real.exp (-(∫ u in (0 : ℝ)..z, 2 * μ u / σ u ^ 2))
    from (funext fun z ↦ by rw [compactScaleDeriv_apply, scaleDeriv_apply])]
  refine hQ.neg.exp.congr_deriv ?_; simp only [Pi.neg_apply]; ring

/-- Strict differentiability of `compactScaleFunction μ σ` everywhere on `ℝ`. -/
theorem hasStrictDerivAt_compactScaleFunction (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    (x : ℝ) : HasStrictDerivAt (compactScaleFunction μ σ) (compactScaleDeriv μ σ x) x := by
  rw [show compactScaleFunction μ σ = fun z ↦ ∫ u in (0 : ℝ)..z, compactScaleDeriv μ σ u from
    (funext fun z ↦ by rw [compactScaleFunction_apply, scaleFunction_apply, compactScaleDeriv_def])]
  exact h.continuous_compactScaleDeriv.integral_hasStrictDerivAt 0 x

/-- First derivative formula `deriv (compactScaleFunction μ σ) = compactScaleDeriv μ σ`. -/
theorem deriv_compactScaleFunction (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    deriv (compactScaleFunction μ σ) = compactScaleDeriv μ σ :=
  funext fun x ↦ (h.hasStrictDerivAt_compactScaleFunction x).hasDerivAt.deriv

/-- Global `C¹` regularity of `compactScaleFunction μ σ`. -/
theorem contDiff_compactScaleFunction (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    ContDiff ℝ 1 (compactScaleFunction μ σ) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦
    (h.hasStrictDerivAt_compactScaleFunction x).hasDerivAt.differentiableAt,
    by rw [h.deriv_compactScaleFunction]; exact h.continuous_compactScaleDeriv⟩

private lemma compactScaleFunction_sub (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    (x y : ℝ) : compactScaleFunction μ σ y - compactScaleFunction μ σ x =
      ∫ u in x..y, compactScaleDeriv μ σ u := by
  simpa only [compactScaleFunction_apply, scaleFunction_apply, ← compactScaleDeriv_def] using
    intervalIntegral.integral_interval_sub_left (h.continuous_compactScaleDeriv.intervalIntegrable
      (μ := volume) 0 y) (h.continuous_compactScaleDeriv.intervalIntegrable (μ := volume) 0 x)

/-- Lower bi-Lipschitz increment bound on `compactScaleFunction μ σ` for `x ≤ y`. -/
theorem compactScaleFunction_sub_ge (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) {x y : ℝ}
    (hxy : x ≤ y) : Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * (y - x) ≤
      compactScaleFunction μ σ y - compactScaleFunction μ σ x := by
  rw [h.compactScaleFunction_sub x y]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (y - x)] using
    intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (μ := volume))
      (h.continuous_compactScaleDeriv.intervalIntegrable (μ := volume) x y)
      fun _ _ ↦ h.compactScaleDeriv_ge _

/-- Upper bi-Lipschitz increment bound on `compactScaleFunction μ σ` for `x ≤ y`. -/
theorem compactScaleFunction_sub_le (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) {x y : ℝ}
    (hxy : x ≤ y) : compactScaleFunction μ σ y - compactScaleFunction μ σ x ≤
      Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * (y - x) := by
  rw [h.compactScaleFunction_sub x y]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (y - x)] using
    intervalIntegral.integral_mono_on hxy
      (h.continuous_compactScaleDeriv.intervalIntegrable (μ := volume) x y)
      (intervalIntegrable_const (μ := volume)) fun _ _ ↦ h.compactScaleDeriv_le _

/-- Strict monotonicity of `compactScaleFunction μ σ` on `ℝ`. -/
theorem strictMono_compactScaleFunction (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    StrictMono (compactScaleFunction μ σ) := strictMono_of_deriv_pos fun x ↦ by
  rw [h.deriv_compactScaleFunction]; exact compactScaleDeriv_pos μ σ x

/-- Surjectivity of `compactScaleFunction μ σ` onto `ℝ`. -/
theorem surjective_compactScaleFunction (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    Function.Surjective (compactScaleFunction μ σ) := fun y ↦ by
  let c : ℝ := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2)))
  have hc : 0 < c := Real.exp_pos _
  have ha : compactScaleFunction μ σ (min 0 (y / c)) ≤ y := by
    have hge := h.compactScaleFunction_sub_ge (min_le_left 0 (y / c))
    rw [compactScaleFunction_self, zero_sub] at hge
    linarith [mul_le_mul_of_nonneg_left (min_le_right 0 (y / c)) hc.le, mul_div_cancel₀ y hc.ne']
  have hb : y ≤ compactScaleFunction μ σ (max 0 (y / c)) := by
    have hge := h.compactScaleFunction_sub_ge (le_max_left 0 (y / c))
    rw [compactScaleFunction_self, sub_zero] at hge
    linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (y / c)) hc.le, mul_div_cancel₀ y hc.ne']
  exact mem_range_of_exists_le_of_exists_ge h.contDiff_compactScaleFunction.continuous
    ⟨_, ha⟩ ⟨_, hb⟩

/-- Right-inverse identity `S (Q y) = y` for `compactScaleInv`. -/
theorem compactScaleFunction_compactScaleInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    (y : ℝ) : compactScaleFunction μ σ (compactScaleInv μ σ y) = y :=
  Function.rightInverse_invFun h.surjective_compactScaleFunction y

/-- Left-inverse identity `Q (S x) = x` for `compactScaleInv`. -/
theorem compactScaleInv_compactScaleFunction (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    (x : ℝ) : compactScaleInv μ σ (compactScaleFunction μ σ x) = x :=
  Function.leftInverse_invFun h.strictMono_compactScaleFunction.injective x

/-- Strict monotonicity of `compactScaleInv μ σ` on `ℝ`. -/
theorem strictMono_compactScaleInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    StrictMono (compactScaleInv μ σ) := fun _ _ hy ↦ by
  by_contra hle; push Not at hle; have hS := h.strictMono_compactScaleFunction.monotone hle
  simp only [h.compactScaleFunction_compactScaleInv] at hS; exact not_lt_of_ge hS hy

/-- Lower bi-Lipschitz increment bound on `compactScaleInv μ σ` for `y₁ ≤ y₂`. -/
theorem compactScaleInv_sub_ge (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) {y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) : (Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)))⁻¹ * (y₂ - y₁) ≤
      compactScaleInv μ σ y₂ - compactScaleInv μ σ y₁ := by
  have hS := h.compactScaleFunction_sub_le (h.strictMono_compactScaleInv.monotone hy)
  simp only [h.compactScaleFunction_compactScaleInv] at hS
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr hS

/-- Upper bi-Lipschitz increment bound on `compactScaleInv μ σ` for `y₁ ≤ y₂`. -/
theorem compactScaleInv_sub_le (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) {y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) : compactScaleInv μ σ y₂ - compactScaleInv μ σ y₁ ≤
      (Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))))⁻¹ * (y₂ - y₁) := by
  have hS := h.compactScaleFunction_sub_ge (h.strictMono_compactScaleInv.monotone hy)
  simp only [h.compactScaleFunction_compactScaleInv] at hS
  exact (le_inv_mul_iff₀ (Real.exp_pos _)).mpr hS

/-- Global continuity (in fact Lipschitz continuity) of `compactScaleInv μ σ`. -/
theorem continuous_compactScaleInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    Continuous (compactScaleInv μ σ) :=
  (LipschitzWith.of_dist_le_mul (K := (Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))))⁻¹.toNNReal)
    fun y₁ y₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_pos.mpr (Real.exp_pos _)).le]
      wlog hy : y₁ ≤ y₂ generalizing y₁ y₂
      · rw [abs_sub_comm (compactScaleInv μ σ y₁), abs_sub_comm y₁ y₂]
        exact this y₂ y₁ (le_of_not_ge hy)
      rw [abs_sub_comm (compactScaleInv μ σ y₁), abs_sub_comm y₁ y₂,
        abs_of_nonneg (sub_nonneg.mpr (h.strictMono_compactScaleInv.monotone hy)),
        abs_of_nonneg (sub_nonneg.mpr hy)]; exact h.compactScaleInv_sub_le hy).continuous

/-- Pointwise derivative `HasDerivAt` of `compactScaleInv μ σ` everywhere on `ℝ`. -/
theorem hasDerivAt_compactScaleInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (y : ℝ) :
    HasDerivAt (compactScaleInv μ σ) (compactScaleDeriv μ σ (compactScaleInv μ σ y))⁻¹ y :=
  (h.hasStrictDerivAt_compactScaleFunction _).hasDerivAt.of_local_left_inverse
    h.continuous_compactScaleInv.continuousAt (compactScaleDeriv_ne_zero μ σ _)
    (Eventually.of_forall h.compactScaleFunction_compactScaleInv)

/-- First derivative formula `deriv (compactScaleInv μ σ) y = (s'(Q(y)))⁻¹`. -/
theorem deriv_compactScaleInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (y : ℝ) :
    deriv (compactScaleInv μ σ) y = (compactScaleDeriv μ σ (compactScaleInv μ σ y))⁻¹ :=
  (h.hasDerivAt_compactScaleInv y).deriv

/-- Global `C¹` regularity of `compactScaleInv μ σ`. -/
theorem contDiff_compactScaleInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    ContDiff ℝ 1 (compactScaleInv μ σ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun y ↦ (h.hasDerivAt_compactScaleInv y).differentiableAt, ?_⟩
  rw [show deriv (compactScaleInv μ σ) = fun y ↦
      (compactScaleDeriv μ σ (compactScaleInv μ σ y))⁻¹ from funext h.deriv_compactScaleInv]
  exact (h.continuous_compactScaleDeriv.comp h.continuous_compactScaleInv).inv₀
    fun _ ↦ compactScaleDeriv_ne_zero μ σ _

/-- Second derivative formula as `HasDerivAt (deriv Q)` whenever `Q y ∉ K`. -/
theorem hasDerivAt_deriv_compactScaleInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {y : ℝ} (hy : compactScaleInv μ σ y ∉ (K : Set ℝ)) : HasDerivAt (deriv (compactScaleInv μ σ))
      (2 * μ (compactScaleInv μ σ y) / (compactScaleDeriv μ σ (compactScaleInv μ σ y) *
        σ (compactScaleInv μ σ y)) ^ 2) y := by
  let Q := compactScaleInv μ σ; let s' := compactScaleDeriv μ σ
  have hinv := ((h.hasDerivAt_compactScaleDeriv hy).comp y
    (h.hasDerivAt_compactScaleInv y)).inv (compactScaleDeriv_ne_zero μ σ (Q y))
  change HasDerivAt (fun z ↦ (s' (Q z))⁻¹) _ y at hinv
  rw [← show deriv Q = fun z ↦ (s' (Q z))⁻¹ from funext h.deriv_compactScaleInv] at hinv
  refine hinv.congr_deriv ?_
  have hs_ne := compactScaleDeriv_ne_zero μ σ (Q y); have hσ_ne := h.σ_ne_zero (Q y)
  dsimp only [Function.comp_apply, s', Q] at *; field_simp [hs_ne, hσ_ne]

/-- Local `C²` smoothness of `compactScaleInv μ σ` at every `y` with `Q y ∉ K`. -/
theorem contDiffAt_two_compactScaleInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {y : ℝ} (hy : compactScaleInv μ σ y ∉ (K : Set ℝ)) :
    ContDiffAt ℝ 2 (compactScaleInv μ σ) y := by
  let Q := compactScaleInv μ σ; let s' := compactScaleDeriv μ σ; let U : Set ℝ := Q ⁻¹' (K : Set ℝ)ᶜ
  have hU : IsOpen U := K.finite_toSet.isClosed.isOpen_compl.preimage h.continuous_compactScaleInv
  refine ContDiffOn.contDiffAt ?_ (hU.mem_nhds hy)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
  refine ⟨(h.contDiff_compactScaleInv.differentiable one_ne_zero).differentiableOn, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU,
    contDiffOn_zero]
  refine ⟨fun z hz ↦
    (h.hasDerivAt_deriv_compactScaleInv hz).differentiableAt.differentiableWithinAt,
    by simp, continuousOn_of_forall_continuousAt fun z hz ↦ ?_⟩
  have h_ev : deriv (deriv Q) =ᶠ[𝓝 z] fun w ↦ 2 * μ (Q w) / (s' (Q w) * σ (Q w)) ^ 2 :=
    eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ (h.hasDerivAt_deriv_compactScaleInv hw).deriv
  have hQ := h.continuous_compactScaleInv.continuousAt (x := z)
  exact ContinuousAt.congr ((continuousAt_const.mul ((h.h_cont (Q z) hz).1.comp hQ)).div
    (((h.continuous_compactScaleDeriv.continuousAt.comp hQ).mul
      ((h.h_cont (Q z) hz).2.comp hQ)).pow 2)
    (pow_ne_zero 2 (mul_ne_zero (compactScaleDeriv_ne_zero μ σ _) (h.σ_ne_zero _)))) h_ev.symm

/-- Second derivative formula `deriv (deriv (compactScaleInv μ σ)) y` whenever `Q y ∉ K`. -/
theorem deriv_deriv_compactScaleInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) {y : ℝ}
    (hy : compactScaleInv μ σ y ∉ (K : Set ℝ)) : deriv (deriv (compactScaleInv μ σ)) y =
      2 * μ (compactScaleInv μ σ y) / (compactScaleDeriv μ σ (compactScaleInv μ σ y) *
        σ (compactScaleInv μ σ y)) ^ 2 := (h.hasDerivAt_deriv_compactScaleInv hy).deriv

/-- Explicit positive lower bound on `timeChangedVol μ σ`. -/
theorem timeChangedVol_ge (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (y : ℝ) :
    Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ ≤ timeChangedVol μ σ y :=
  mul_le_mul (h.compactScaleDeriv_ge _) (h.hσ_bdd _).1 h.hc_σ.le (compactScaleDeriv_pos μ σ _).le

/-- Explicit upper bound on `timeChangedVol μ σ`. -/
theorem timeChangedVol_le (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (y : ℝ) :
    timeChangedVol μ σ y ≤ Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ :=
  mul_le_mul (h.compactScaleDeriv_le _) (h.hσ_bdd _).2 (h.σ_pos _).le (Real.exp_pos _).le

/-- Strict positivity of `timeChangedVol μ σ`. -/
theorem timeChangedVol_pos (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (y : ℝ) :
    0 < timeChangedVol μ σ y :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) h.hc_σ) (h.timeChangedVol_ge y)

/-- Borel measurability of `timeChangedVol μ σ`. -/
theorem measurable_timeChangedVol (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) :
    Measurable (timeChangedVol μ σ) :=
  (h.continuous_compactScaleDeriv.measurable.comp h.continuous_compactScaleInv.measurable).mul
    (h.measurable_σ.comp h.continuous_compactScaleInv.measurable)

/-- Continuity of `timeChangedVol μ σ` at every `y` with `compactScaleInv μ σ y ∉ K`. -/
theorem continuousAt_timeChangedVol (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) {y : ℝ}
    (hy : compactScaleInv μ σ y ∉ (K : Set ℝ)) : ContinuousAt (timeChangedVol μ σ) y :=
  (h.continuous_compactScaleDeriv.continuousAt.comp
    h.continuous_compactScaleInv.continuousAt).mul
    ((h.h_cont _ hy).2.comp h.continuous_compactScaleInv.continuousAt)
end IsCompactPiecewiseSDE

example : ∃ (μ σ : ℝ → ℝ) (K : Finset ℝ),
    IsCompactPiecewiseSDE μ σ K (-1) 1 1 2 1 ∧ μ (-(1 / 2)) = 1 ∧ μ (1 / 2) = -1 ∧
      σ (-(1 / 2)) = 1 ∧ σ (1 / 2) = 2 := by
  let μ (x : ℝ) : ℝ := if x ∈ Set.Icc (-1 : ℝ) 0 then 1 else if x ∈ Set.Ioc 0 1 then -1 else 0
  let σ (x : ℝ) : ℝ := if x < 0 then 1 else 2
  have hc {s : Set ℝ} (hs : IsOpen s) {x : ℝ} (c : ℝ) (hx : x ∈ s) {f : ℝ → ℝ}
      (hf : ∀ y ∈ s, f y = c) : ContinuousAt f x := (continuousAt_const (y := c)).congr
    (eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ (hf y hy).symm)
  refine ⟨μ, σ, {-1, 0, 1}, ⟨by norm_num, zero_lt_one, fun x hx ↦ ?_,
    fun x ↦ by dsimp [μ]; split_ifs <;> norm_num,
    fun x ↦ by dsimp [σ]; split_ifs <;> norm_num, fun x hx ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · dsimp [μ]; split_ifs with h1 h2
    · exact absurd ⟨h1.1, h1.2.trans zero_le_one⟩ hx
    · exact absurd ⟨by linarith [h2.1], h2.2⟩ hx
    · rfl
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hx
    refine ⟨?_, ?_⟩
    · rcases lt_or_gt_of_ne hx.1 with h1 | h1
      · exact hc isOpen_Iio 0 h1 fun y (hy : y < -1) ↦ by
          dsimp [μ]; simp [show ¬(-1 : ℝ) ≤ y by linarith, show ¬(0 : ℝ) < y by linarith]
      · rcases lt_or_gt_of_ne hx.2.1 with h0 | h0
        · exact hc isOpen_Ioo 1 ⟨h1, h0⟩ fun y hy ↦ by dsimp [μ]; simp [hy.1.le, hy.2.le]
        · rcases lt_or_gt_of_ne hx.2.2 with h2 | h2
          · exact hc isOpen_Ioo (-1) ⟨h0, h2⟩ fun y hy ↦ by
              dsimp [μ]; simp [hy.1, hy.2.le, not_le.mpr hy.1]
          · exact hc isOpen_Ioi 0 h2 fun y (hy : 1 < y) ↦ by
              dsimp [μ]; simp [show ¬y ≤ 0 by linarith, show ¬y ≤ 1 by linarith]
    · rcases lt_or_gt_of_ne hx.2.1 with h0 | h0
      · exact hc isOpen_Iio 1 h0 fun y (hy : y < 0) ↦ by dsimp [σ]; simp [hy]
      · exact hc isOpen_Ioi 2 h0 fun y (hy : 0 < y) ↦ by dsimp [σ]; simp [hy.not_gt]
  all_goals dsimp [μ, σ]; norm_num
end CompactPiecewiseScale

/-! ### Section 3: Skorokhod reflection, clock, stopping times, and time-changed Brownian motion -/

section TimeChangedBrownian
private lemma untopA_coe_nnreal (u : ℝ≥0) : ((u : WithTop ℝ≥0)).untopA = u :=
  le_antisymm ((WithTop.untopA_le_iff WithTop.coe_ne_top).mpr le_rfl)
    ((WithTop.le_untopA_iff WithTop.coe_ne_top).mpr le_rfl)

private lemma continuous_nnreal_of_mono_sub_le {f : ℝ≥0 → ℝ≥0} (hf : Monotone f) {L : ℝ}
    (hL : 0 ≤ L) (hle : ∀ u₁ u₂, u₁ ≤ u₂ → (f u₂ : ℝ) - f u₁ ≤ L * ((u₂ : ℝ) - u₁)) :
    Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u₁ u₂ ↦ by
    rw [NNReal.dist_eq, NNReal.dist_eq, Real.coe_toNNReal L hL]
    wlog hu : u₁ ≤ u₂ generalizing u₁ u₂
    · rw [abs_sub_comm (f u₁ : ℝ), abs_sub_comm (u₁ : ℝ) u₂]; exact this u₂ u₁ (le_of_not_ge hu)
    rw [abs_sub_comm (f u₁ : ℝ), abs_sub_comm (u₁ : ℝ) u₂,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hf hu))),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu))]; exact hle u₁ u₂ hu).continuous

private lemma integral_timeMeasure_eq_intervalIntegral {f : ℝ≥0 → ℝ} (T : ℝ≥0) :
    ∫ s, f s ∂(timeMeasure T) = ∫ r in (0 : ℝ)..(T : ℝ), f r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← map_coe_timeMeasure T,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp only [Real.toNNReal_coe]

private noncomputable def negProcessMinApprox {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) :
    ℕ → Ω → ℝ
  | 0, ω => -B (t 0) ω
  | n + 1, ω => min (negProcessMinApprox B t n ω) (-B (t (n + 1)) ω)

section GeneralTimeChangedBrownian
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Upper-barrier Skorokhod reflection `Y_u = S_b - skorokhodReflect (S_b - S_0) (-B) u` of a
real-valued process `B`. -/
noncomputable def skorokhodUpperReflect (B : ℝ≥0 → Ω → ℝ) (S_b S_0 : ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  S_b - skorokhodReflect (S_b - S_0) (fun v ↦ -B v.toNNReal ω) u

/-- Definitional expansion of `PaperLib.ProbabilityTheory.skorokhodUpperReflect`. -/
lemma skorokhodUpperReflect_def (B : ℝ≥0 → Ω → ℝ) (S_b S_0 : ℝ) :
    skorokhodUpperReflect B S_b S_0 = fun (u : ℝ≥0) ω ↦
      S_b - skorokhodReflect (S_b - S_0) (fun v ↦ -B v.toNNReal ω) u := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.skorokhodUpperReflect`. -/
@[grind =]
lemma skorokhodUpperReflect_apply (B : ℝ≥0 → Ω → ℝ) (S_b S_0 : ℝ) (u : ℝ≥0) (ω : Ω) :
    skorokhodUpperReflect B S_b S_0 u ω =
      S_b - skorokhodReflect (S_b - S_0) (fun v ↦ -B v.toNNReal ω) u := by rfl

/-- Associated nondecreasing upper-reflection regulator
`L_u = skorokhodRegulator (S_b - S_0) (-B) u`. -/
noncomputable def skorokhodUpperRegulator (B : ℝ≥0 → Ω → ℝ) (S_b S_0 : ℝ) (u : ℝ≥0) (ω : Ω) :
    ℝ := skorokhodRegulator (S_b - S_0) (fun v ↦ -B v.toNNReal ω) u

/-- Definitional expansion of `PaperLib.ProbabilityTheory.skorokhodUpperRegulator`. -/
lemma skorokhodUpperRegulator_def (B : ℝ≥0 → Ω → ℝ) (S_b S_0 : ℝ) :
    skorokhodUpperRegulator B S_b S_0 = fun (u : ℝ≥0) ω ↦
      skorokhodRegulator (S_b - S_0) (fun v ↦ -B v.toNNReal ω) u := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.skorokhodUpperRegulator`. -/
@[grind =]
lemma skorokhodUpperRegulator_apply (B : ℝ≥0 → Ω → ℝ) (S_b S_0 : ℝ) (u : ℝ≥0) (ω : Ω) :
    skorokhodUpperRegulator B S_b S_0 u ω =
      skorokhodRegulator (S_b - S_0) (fun v ↦ -B v.toNNReal ω) u := by rfl

private lemma continuous_neg_process {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun v ↦ B v ω)) :
    Continuous (fun v : ℝ ↦ -B v.toNNReal ω) :=
  (hcont.comp continuous_real_toNNReal).neg

private lemma bddBelow_neg_process {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (fun v ↦ B v ω)) (T : ℝ) :
    BddBelow ((fun v : ℝ ↦ -B v.toNNReal ω) '' Set.Icc 0 T) :=
  (isCompact_Icc.image_of_continuousOn (continuous_neg_process hcont).continuousOn).bddBelow

/-- Skorokhod equation `Y_u = S_0 + B_u - L_u`. -/
theorem skorokhodUpperReflect_eq_add_sub (B : ℝ≥0 → Ω → ℝ) (S_b S_0 : ℝ) (u : ℝ≥0) (ω : Ω) :
    skorokhodUpperReflect B S_b S_0 u ω =
      S_0 + B u ω - skorokhodUpperRegulator B S_b S_0 u ω := by
  rw [skorokhodUpperReflect_apply, skorokhodUpperRegulator_apply, skorokhodReflect_apply,
    Real.toNNReal_coe]; ring

/-- Upper barrier constraint `Y_u ≤ S_b` for a continuous driving path. -/
theorem skorokhodUpperReflect_le {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) (u : ℝ≥0) {ω : Ω}
    (hcont : Continuous (fun v ↦ B v ω)) :
    skorokhodUpperReflect B S_b S_0 u ω ≤ S_b :=
  sub_le_self _ (skorokhodReflect_nonneg_of_bddBelow (S_b - S_0) u.coe_nonneg
    (bddBelow_neg_process hcont u))

/-- Nonnegativity of `skorokhodUpperRegulator`. -/
theorem skorokhodUpperRegulator_nonneg (B : ℝ≥0 → Ω → ℝ) (S_b S_0 : ℝ) (u : ℝ≥0) (ω : Ω) :
    0 ≤ skorokhodUpperRegulator B S_b S_0 u ω := skorokhodRegulator_nonneg _ _ _

/-- Initial vanishing `L_0 = 0` when `S_0 ≤ S_b` and `B 0 ω = 0`. -/
@[simp]
theorem skorokhodUpperRegulator_zero {B : ℝ≥0 → Ω → ℝ} {S_b S_0 : ℝ} (hS : S_0 ≤ S_b)
    {ω : Ω} (hB0 : B 0 ω = 0) :
    skorokhodUpperRegulator B S_b S_0 0 ω = 0 := by
  rw [skorokhodUpperRegulator_apply, NNReal.coe_zero]
  exact skorokhodRegulator_zero (sub_nonneg.mpr hS) (by simp [hB0])

/-- Initial position `Y_0 = S_0` when `S_0 ≤ S_b` and `B 0 ω = 0`. -/
@[simp]
theorem skorokhodUpperReflect_zero {B : ℝ≥0 → Ω → ℝ} {S_b S_0 : ℝ} (hS : S_0 ≤ S_b)
    {ω : Ω} (hB0 : B 0 ω = 0) :
    skorokhodUpperReflect B S_b S_0 0 ω = S_0 := by
  rw [skorokhodUpperReflect_eq_add_sub, hB0, skorokhodUpperRegulator_zero hS hB0]
  ring

/-- Pathwise monotonicity of `skorokhodUpperRegulator` in `u : ℝ≥0`. -/
theorem monotone_skorokhodUpperRegulator {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω}
    (hcont : Continuous (fun v ↦ B v ω)) :
    Monotone (fun u ↦ skorokhodUpperRegulator B S_b S_0 u ω) := fun u₁ u₂ hu ↦
  monotoneOn_skorokhodRegulator_Icc (S_b - S_0) (bddBelow_neg_process hcont u₂)
    ⟨u₁.coe_nonneg, NNReal.coe_le_coe.mpr hu⟩ ⟨u₂.coe_nonneg, le_rfl⟩ (NNReal.coe_le_coe.mpr hu)

/-- Pathwise continuity of `skorokhodUpperRegulator` on `ℝ≥0`. -/
theorem continuous_skorokhodUpperRegulator {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω}
    (hcont : Continuous (fun v ↦ B v ω)) :
    Continuous (fun u ↦ skorokhodUpperRegulator B S_b S_0 u ω) := by
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (u : ℝ)
  have hcomp : ContinuousOn (fun v : ℝ≥0 ↦ skorokhodUpperRegulator B S_b S_0 v ω)
      (Set.Iio (N : ℝ≥0)) :=
    (continuousOn_skorokhodRegulator (S_b - S_0)
      ((continuous_neg_process hcont).continuousOn (s := Set.Icc 0 (N : ℝ)))).comp
      NNReal.continuous_coe.continuousOn fun v (hv : v < (N : ℝ≥0)) ↦
        ⟨v.coe_nonneg, (NNReal.coe_lt_coe.mpr hv).le⟩
  exact hcomp.continuousAt (isOpen_Iio.mem_nhds (NNReal.coe_lt_coe.mp (by exact_mod_cast hN)))

/-- Pathwise continuity of `skorokhodUpperReflect` on `ℝ≥0`. -/
theorem continuous_skorokhodUpperReflect {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω}
    (hcont : Continuous (fun v ↦ B v ω)) :
    Continuous (fun u ↦ skorokhodUpperReflect B S_b S_0 u ω) := by
  rw [show (fun u ↦ skorokhodUpperReflect B S_b S_0 u ω) =
    fun u ↦ S_0 + B u ω - skorokhodUpperRegulator B S_b S_0 u ω from
      funext fun u ↦ skorokhodUpperReflect_eq_add_sub B S_b S_0 u ω]
  exact (continuous_const.add hcont).sub (continuous_skorokhodUpperRegulator S_b S_0 hcont)

/-- Flat-off constancy: if `Y_s < S_b` on `(a, b)`, then `L_b = L_a`. -/
theorem skorokhodUpperRegulator_eq_of_lt_Ioo {B : ℝ≥0 → Ω → ℝ} {S_b S_0 : ℝ} {a b : ℝ≥0}
    (hab : a ≤ b) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω))
    (hlt : ∀ s ∈ Set.Ioo a b, skorokhodUpperReflect B S_b S_0 s ω < S_b) :
    skorokhodUpperRegulator B S_b S_0 b ω = skorokhodUpperRegulator B S_b S_0 a ω := by
  refine skorokhodRegulator_eq_of_pos_Ioo a.coe_nonneg (NNReal.coe_le_coe.mpr hab)
    (continuous_neg_process hcont).continuousOn fun s hs ↦ ?_
  have hs0 : 0 ≤ s := a.coe_nonneg.trans hs.1.le
  have hlt_s := hlt s.toNNReal
    ⟨NNReal.coe_lt_coe.mp (by simpa [Real.coe_toNNReal s hs0] using hs.1),
     NNReal.coe_lt_coe.mp (by simpa [Real.coe_toNNReal s hs0] using hs.2)⟩
  rw [skorokhodUpperReflect_apply, Real.coe_toNNReal s hs0] at hlt_s; linarith

/-- Strong adaptedness of `skorokhodUpperRegulator B S_b S_0` to any filtration `ℱ` to which
`B` is adapted with continuous sample paths. -/
theorem stronglyAdapted_skorokhodUpperRegulator {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (had : Adapted ℱ B) (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) :
    StronglyAdapted ℱ (skorokhodUpperRegulator B S_b S_0) := fun u ↦ by
  let e : ℕ → ℚ := fun n ↦ (Encodable.decode (α := ℚ) n).getD 0
  let t (k : ℕ) : ℝ≥0 := min (Real.toNNReal (e k)) u
  have hB k : Measurable[ℱ u] (fun ω ↦ -B (t k) ω) :=
    ((had (t k)).mono (ℱ.mono (min_le_right _ _)) le_rfl).neg
  have hA n : Measurable[ℱ u] (negProcessMinApprox B t n) := by
    induction n with | zero => exact hB 0 | succ n ih => exact ih.min (hB (n + 1))
  have hA_le ω : ∀ n k, k ≤ n → negProcessMinApprox B t n ω ≤ -B (t k) ω := by
    intro n; induction n with
    | zero => intro k hk; obtain rfl := Nat.le_zero.mp hk; exact le_rfl
    | succ n ih =>
      intro k hk; rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · exact (min_le_left _ _).trans (ih k (Nat.lt_succ_iff.mp hlt))
      · exact min_le_right _ _
  have hlim ω : Tendsto (fun n ↦ negProcessMinApprox B t n ω) atTop
      (𝓝 (sInf ((fun v : ℝ ↦ -B v.toNNReal ω) '' Set.Icc 0 (u : ℝ)))) := by
    let f (v : ℝ) : ℝ := -B v.toNNReal ω; let m := sInf (f '' Set.Icc 0 (u : ℝ))
    have hbdd := bddBelow_neg_process (hcont ω) u
    have hge n : m ≤ negProcessMinApprox B t n ω := by
      have hm k : m ≤ f (t k : ℝ) := csInf_le hbdd
        ⟨(t k : ℝ), ⟨(t k).coe_nonneg, NNReal.coe_le_coe.mpr (min_le_right _ _)⟩, rfl⟩
      induction n with
      | zero => simpa [negProcessMinApprox, f] using hm 0
      | succ n ih => exact le_min ih (by simpa [f] using hm (n + 1))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_lt⟩ :=
      (csInf_lt_iff hbdd ((nonempty_Icc.mpr u.coe_nonneg).image f)).mp (lt_add_of_pos_right m hε)
    have hcont_at : ContinuousAt (fun x : ℝ ↦ -B (min x.toNNReal u) ω) v :=
      (((hcont ω).comp (continuous_real_toNNReal.min continuous_const)).neg).continuousAt
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont_at (m + ε - f v) (sub_pos.mpr hv_lt)
    obtain ⟨q, hqv1, hqv2⟩ := exists_rat_btwn (sub_lt_self v hδ)
    refine ⟨Encodable.encode q, fun n hn ↦ ?_⟩
    have hc := hclose (by rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hv.2)] at hc
    have hq_lt : -B (t (Encodable.encode q)) ω < m + ε := by
      rw [show t (Encodable.encode q) = min (Real.toNNReal (q : ℝ)) u from (by simp [t, e])]
      linarith [(abs_lt.mp hc).2]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge n))]
    linarith [(hA_le ω n (Encodable.encode q) hn).trans_lt hq_lt]
  have hinf : Measurable[ℱ u] (fun ω ↦ sInf ((fun v : ℝ ↦
      -B v.toNNReal ω) '' Set.Icc 0 (u : ℝ))) :=
    let : MeasurableSpace Ω := ℱ u
    measurable_of_tendsto_metrizable hA (tendsto_pi_nhds.mpr hlim)
  rw [show skorokhodUpperRegulator B S_b S_0 u = fun ω ↦ max 0 (-(sInf ((fun v : ℝ ↦
      -B v.toNNReal ω) '' Set.Icc 0 (u : ℝ)) + (S_b - S_0))) from
    (funext fun ω ↦ by rw [skorokhodUpperRegulator_apply, skorokhodRegulator_apply])]
  exact (measurable_const.max (hinf.add measurable_const).neg).stronglyMeasurable

/-- Strong adaptedness of `skorokhodUpperReflect B S_b S_0` to any filtration `ℱ` to which `B`
is adapted with continuous sample paths. -/
theorem stronglyAdapted_skorokhodUpperReflect {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (had : Adapted ℱ B) (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) :
    StronglyAdapted ℱ (skorokhodUpperReflect B S_b S_0) := fun u ↦ by
  rw [show skorokhodUpperReflect B S_b S_0 u = fun ω ↦ S_0 + B u ω -
      skorokhodUpperRegulator B S_b S_0 u ω from
    funext fun ω ↦ skorokhodUpperReflect_eq_add_sub B S_b S_0 u ω]
  exact (stronglyMeasurable_const.add (had u).stronglyMeasurable).sub
    (stronglyAdapted_skorokhodUpperRegulator had hcont S_b S_0 u)

/-- Quadratic-variation time-change clock
`C(u) = ∫ v in 0..u, (timeChangedVol μ σ (Y_v))⁻²`. -/
noncomputable def timeChangeClock (B : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (u : ℝ≥0)
    (ω : Ω) : ℝ≥0 := Real.toNNReal (∫ v in (0 : ℝ)..(u : ℝ),
  ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v.toNNReal ω)) ^ 2)⁻¹)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.timeChangeClock`. -/
lemma timeChangeClock_def (B : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) :
    timeChangeClock B μ σ S_b S_0 = fun (u : ℝ≥0) ω ↦ Real.toNNReal (∫ v in (0 : ℝ)..(u : ℝ),
      ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v.toNNReal ω)) ^ 2)⁻¹) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.timeChangeClock`. -/
@[grind =]
lemma timeChangeClock_apply (B : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (u : ℝ≥0)
    (ω : Ω) : timeChangeClock B μ σ S_b S_0 u ω = Real.toNNReal (∫ v in (0 : ℝ)..(u : ℝ),
      ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v.toNNReal ω)) ^ 2)⁻¹) := by rfl

/-- At `u = 0`, `timeChangeClock B μ σ S_b S_0 0 ω = 0`. -/
@[simp]
theorem timeChangeClock_zero (B : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (ω : Ω) :
    timeChangeClock B μ σ S_b S_0 0 ω = 0 := by simp [timeChangeClock_apply]

private lemma coe_timeChangeClock (B : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (u : ℝ≥0)
    (ω : Ω) : (timeChangeClock B μ σ S_b S_0 u ω : ℝ) =
      ∫ v in (0 : ℝ)..(u : ℝ),
        ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v.toNNReal ω)) ^ 2)⁻¹ :=
  Real.coe_toNNReal _ (intervalIntegral.integral_nonneg u.coe_nonneg fun _ _ ↦
    inv_nonneg.mpr (sq_nonneg _))

namespace IsCompactPiecewiseSDE
variable {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
private lemma intervalIntegrable_clockIntegrand (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) (a b : ℝ) :
    IntervalIntegrable (fun v : ℝ ↦
      ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v.toNNReal ω)) ^ 2)⁻¹) volume a b := by
  let c1 := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ
  have hc1 : 0 < c1 := mul_pos (Real.exp_pos _) h.hc_σ
  refine (intervalIntegrable_const (μ := volume) (c := (c1 ^ 2)⁻¹)).mono_fun
    ((h.measurable_timeChangedVol.comp ((continuous_skorokhodUpperReflect S_b S_0 hcont).comp
      continuous_real_toNNReal).measurable).pow_const 2).inv.aestronglyMeasurable
    (.of_forall fun _ ↦ ?_)
  simpa only [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))] using
    inv_anti₀ (sq_pos_of_pos hc1) (pow_le_pow_left₀ hc1.le (h.timeChangedVol_ge _) 2)

/-- Lower bi-Lipschitz increment bound on `timeChangeClock` for `u₁ ≤ u₂`. -/
theorem timeChangeClock_sub_ge (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω))
    {u₁ u₂ : ℝ≥0} (hu : u₁ ≤ u₂) :
    ((Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ) ^ 2)⁻¹ * ((u₂ : ℝ) - u₁) ≤
      (timeChangeClock B μ σ S_b S_0 u₂ ω : ℝ) - (timeChangeClock B μ σ S_b S_0 u₁ ω : ℝ) := by
  rw [coe_timeChangeClock, coe_timeChangeClock, intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable_clockIntegrand S_b S_0 hcont 0 u₂)
    (h.intervalIntegrable_clockIntegrand S_b S_0 hcont 0 u₁)]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm ((u₂ : ℝ) - u₁)] using
    intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hu)
      (intervalIntegrable_const (μ := volume))
      (h.intervalIntegrable_clockIntegrand S_b S_0 hcont u₁ u₂)
      fun _ _ ↦ inv_anti₀ (sq_pos_of_pos (h.timeChangedVol_pos _))
        (pow_le_pow_left₀ (h.timeChangedVol_pos _).le (h.timeChangedVol_le _) 2)

/-- Upper bi-Lipschitz increment bound on `timeChangeClock` for `u₁ ≤ u₂`. -/
theorem timeChangeClock_sub_le (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω))
    {u₁ u₂ : ℝ≥0} (hu : u₁ ≤ u₂) :
    (timeChangeClock B μ σ S_b S_0 u₂ ω : ℝ) - (timeChangeClock B μ σ S_b S_0 u₁ ω : ℝ) ≤
      ((Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ) ^ 2)⁻¹ * ((u₂ : ℝ) - u₁) := by
  have hc1 : 0 < Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ :=
    mul_pos (Real.exp_pos _) h.hc_σ
  rw [coe_timeChangeClock, coe_timeChangeClock, intervalIntegral.integral_interval_sub_left
    (h.intervalIntegrable_clockIntegrand S_b S_0 hcont 0 u₂)
    (h.intervalIntegrable_clockIntegrand S_b S_0 hcont 0 u₁)]
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm ((u₂ : ℝ) - u₁)] using
    intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hu)
      (h.intervalIntegrable_clockIntegrand S_b S_0 hcont u₁ u₂)
      (intervalIntegrable_const (μ := volume))
      fun _ _ ↦ inv_anti₀ (sq_pos_of_pos hc1) (pow_le_pow_left₀ hc1.le (h.timeChangedVol_ge _) 2)

/-- Strict monotonicity of `timeChangeClock B μ σ S_b S_0 · ω`. -/
theorem strictMono_timeChangeClock (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) :
    StrictMono (fun u ↦ timeChangeClock B μ σ S_b S_0 u ω) := fun u₁ u₂ hu ↦ by
  have hpos : 0 < ((Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ) ^ 2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_pos (mul_pos (Real.exp_pos _) h.C_σ_pos))
  rw [← NNReal.coe_lt_coe]
  linarith [h.timeChangeClock_sub_ge S_b S_0 hcont hu.le,
    mul_pos hpos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hu))]

/-- Global continuity (in fact Lipschitz continuity) of `timeChangeClock B μ σ S_b S_0 · ω`. -/
theorem continuous_timeChangeClock (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) :
    Continuous (fun u ↦ timeChangeClock B μ σ S_b S_0 u ω) :=
  continuous_nnreal_of_mono_sub_le (h.strictMono_timeChangeClock S_b S_0 hcont).monotone
    (inv_nonneg.mpr (sq_nonneg _)) fun _ _ hu ↦ h.timeChangeClock_sub_le S_b S_0 hcont hu

/-- Divergent upper growth `timeChangeClock B μ σ S_b S_0 u ω → ∞` as `u → ∞`. -/
theorem tendsto_timeChangeClock_atTop (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) :
    Tendsto (fun u ↦ timeChangeClock B μ σ S_b S_0 u ω) atTop atTop := by
  let C1 := Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ
  have hC1 : 0 < C1 := mul_pos (Real.exp_pos _) h.C_σ_pos
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨C1.toNNReal ^ 2 * b, fun u hu ↦ ?_⟩
  have hsub := h.timeChangeClock_sub_ge S_b S_0 hcont (zero_le : 0 ≤ u)
  have hbu := NNReal.coe_le_coe.mpr hu
  simp only [timeChangeClock_zero, NNReal.coe_zero, sub_zero] at hsub
  rw [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal C1 hC1.le] at hbu; rw [← NNReal.coe_le_coe]
  exact ((by field_simp [hC1.ne'] : (b : ℝ) = (C1 ^ 2)⁻¹ * (C1 ^ 2 * (b : ℝ))).trans_le
    (mul_le_mul_of_nonneg_left hbu (inv_nonneg.mpr (sq_nonneg C1)))).trans hsub

/-- Strong adaptedness of `timeChangeClock B μ σ S_b S_0` to `ℱ`. -/
theorem stronglyAdapted_timeChangeClock (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (had : Adapted ℱ B)
    (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) :
    StronglyAdapted ℱ (timeChangeClock B μ σ S_b S_0) := fun u ↦ by
  let H v ω := ((timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω)) ^ 2)⁻¹
  have hH_prog : IsStronglyProgressive ℱ H := fun T ↦
    let : MeasurableSpace (Set.Iic T × Ω) := inferInstance
    (((h.measurable_timeChangedVol.pow_const 2).inv).comp
      (((stronglyAdapted_skorokhodUpperReflect had hcont S_b S_0
        ).isStronglyPredictable_of_continuous
        (fun ω ↦ continuous_skorokhodUpperReflect S_b S_0 (hcont ω))).isStronglyProgressive T
        ).measurable).stronglyMeasurable
  have hInt := (hH_prog.integral_Ioc (timeMeasure u) 0).stronglyAdapted u
  rw [show (fun ω ↦ ∫ v in Set.Ioc 0 u, H v ω ∂(timeMeasure u)) =
      fun ω ↦ ∫ x in (0 : ℝ)..(u : ℝ), H x.toNNReal ω from (funext fun ω ↦ by
    rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc, Set.inter_self,
      ← timeMeasure_def, integral_timeMeasure_eq_intervalIntegral])] at hInt
  exact hInt.measurable.real_toNNReal.stronglyMeasurable
end IsCompactPiecewiseSDE

/-- Inverse stopping times `α_t = inf {u ≥ 0 | timeChangeClock u ≥ t}` in `WithTop ℝ≥0`. -/
noncomputable def timeChangeInv (B : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (t : ℝ≥0)
    (ω : Ω) : WithTop ℝ≥0 :=
  ((sInf {u : ℝ≥0 | t ≤ timeChangeClock B μ σ S_b S_0 u ω} : ℝ≥0) : WithTop ℝ≥0)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.timeChangeInv`. -/
lemma timeChangeInv_def (B : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (t : ℝ≥0) :
    timeChangeInv B μ σ S_b S_0 t = fun ω ↦
      ((sInf {u : ℝ≥0 | t ≤ timeChangeClock B μ σ S_b S_0 u ω} : ℝ≥0) : WithTop ℝ≥0) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.timeChangeInv`. -/
@[grind =]
lemma timeChangeInv_apply (B : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (t : ℝ≥0) (ω : Ω) :
    timeChangeInv B μ σ S_b S_0 t ω =
      ((sInf {u : ℝ≥0 | t ≤ timeChangeClock B μ σ S_b S_0 u ω} : ℝ≥0) : WithTop ℝ≥0) := by rfl

/-- `timeChangeInv` is everywhere finite (`≠ ⊤`). -/
theorem timeChangeInv_ne_top (B : ℝ≥0 → Ω → ℝ) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (t : ℝ≥0)
    (ω : Ω) : timeChangeInv B μ σ S_b S_0 t ω ≠ ⊤ := by
  rw [timeChangeInv_apply]; exact WithTop.coe_ne_top

namespace IsCompactPiecewiseSDE
variable {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
/-- Exact inversion identity `C(α_t) = t`. -/
theorem timeChangeClock_untopA_timeChangeInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) (t : ℝ≥0) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) :
    timeChangeClock B μ σ S_b S_0 (timeChangeInv B μ σ S_b S_0 t ω).untopA ω = t := by
  let S : Set ℝ≥0 := {u : ℝ≥0 | t ≤ timeChangeClock B μ σ S_b S_0 u ω}
  have hge : t ≤ timeChangeClock B μ σ S_b S_0 (sInf S) ω :=
    (isClosed_Ici.preimage (h.continuous_timeChangeClock S_b S_0 hcont)).csInf_mem
      ((h.tendsto_timeChangeClock_atTop S_b S_0 hcont).eventually_ge_atTop t).exists
      (OrderBot.bddBelow S)
  rw [timeChangeInv_apply, untopA_coe_nnreal]
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | ht0
  · rw [le_antisymm (csInf_le (OrderBot.bddBelow S) (by simp [S])) zero_le, timeChangeClock_zero]
  have hs_pos : 0 < sInf S := pos_iff_ne_zero.mpr fun h0 ↦ by
    rw [h0, timeChangeClock_zero] at hge; exact not_lt_of_ge hge ht0
  refine le_antisymm ?_ hge; by_contra hnot; push Not at hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioi.preimage (h.continuous_timeChangeClock S_b S_0 hcont)) (sInf S) hnot
  let η : ℝ≥0 := min (δ / 2).toNNReal (sInf S / 2)
  exact not_le_of_gt (tsub_lt_self hs_pos
    (lt_min (Real.toNNReal_pos.mpr (half_pos hδ)) (half_pos hs_pos)))
    (csInf_le (OrderBot.bddBelow S) (hball (by
      rw [Metric.mem_ball, NNReal.dist_eq,
        NNReal.coe_sub ((min_le_right _ _).trans (half_le_self bot_le)),
        sub_sub_cancel_left, abs_neg, abs_of_nonneg η.coe_nonneg]
      exact (NNReal.coe_le_coe.mpr (min_le_left _ _)).trans_lt
        (by rw [Real.coe_toNNReal _ (half_pos hδ).le]; exact half_lt_self hδ))).le)

/-- Equivalence `α_t ≤ u ↔ t ≤ C(u)` characterizing the stopping-time sublevel events. -/
theorem timeChangeInv_le_coe_iff (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) (t u : ℝ≥0) {ω : Ω}
    (hcont : Continuous (fun v ↦ B v ω)) :
    timeChangeInv B μ σ S_b S_0 t ω ≤ (u : WithTop ℝ≥0) ↔
      t ≤ timeChangeClock B μ σ S_b S_0 u ω := by
  rw [← WithTop.untopA_le_iff (timeChangeInv_ne_top B μ σ S_b S_0 t ω)]
  exact ⟨fun hu ↦ (h.timeChangeClock_untopA_timeChangeInv S_b S_0 t hcont).symm.trans_le
      ((h.strictMono_timeChangeClock S_b S_0 hcont).monotone hu),
    fun htu ↦ by
      rw [timeChangeInv_apply, untopA_coe_nnreal]; exact csInf_le (OrderBot.bddBelow _) htu⟩

/-- At `t = 0`, `timeChangeInv B μ σ S_b S_0 0 ω = 0`. -/
theorem timeChangeInv_zero (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) :
    timeChangeInv B μ σ S_b S_0 0 ω = 0 :=
  le_antisymm
    (by rw [← WithTop.coe_zero, h.timeChangeInv_le_coe_iff S_b S_0 0 0 hcont]; exact zero_le)
    bot_le

/-- Explicit deterministic linear upper bound on `timeChangeInv`. -/
theorem timeChangeInv_le (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) (t : ℝ≥0) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) :
    timeChangeInv B μ σ S_b S_0 t ω ≤
      (((Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ).toNNReal ^ 2 * t : ℝ≥0) :
        WithTop ℝ≥0) := by
  rw [h.timeChangeInv_le_coe_iff S_b S_0 t _ hcont]
  let C1 := Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ
  have hC1 : 0 < C1 := mul_pos (Real.exp_pos _) h.C_σ_pos
  have hsub := h.timeChangeClock_sub_ge S_b S_0 hcont (zero_le : 0 ≤ C1.toNNReal ^ 2 * t)
  simp only [timeChangeClock_zero, NNReal.coe_zero, sub_zero, NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal C1 hC1.le] at hsub; rw [← NNReal.coe_le_coe]
  exact ((by field_simp [hC1.ne'] : (t : ℝ) = (C1 ^ 2)⁻¹ * (C1 ^ 2 * (t : ℝ)))).trans_le hsub

/-- Pathwise monotonicity of `timeChangeInv`. -/
theorem monotone_timeChangeInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) :
    Monotone (fun t ↦ timeChangeInv B μ σ S_b S_0 t ω) := fun _ t₂ ht ↦
  WithTop.coe_le_coe.mpr (csInf_le_csInf (OrderBot.bddBelow _)
    ((h.tendsto_timeChangeClock_atTop S_b S_0 hcont).eventually_ge_atTop t₂).exists
    fun _ hu ↦ ht.trans hu)

/-- Pathwise strict monotonicity of `(timeChangeInv B μ σ S_b S_0 · ω).untopA`. -/
theorem strictMono_untopA_timeChangeInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) :
    StrictMono (fun t ↦ (timeChangeInv B μ σ S_b S_0 t ω).untopA) := fun _ _ ht ↦ by
  by_contra hle; push Not at hle
  have hC := (h.strictMono_timeChangeClock S_b S_0 hcont).monotone hle
  simp only [h.timeChangeClock_untopA_timeChangeInv S_b S_0 _ hcont] at hC
  exact not_lt_of_ge hC ht

/-- Pathwise continuity of `(timeChangeInv B μ σ S_b S_0 · ω).untopA`. -/
theorem continuous_untopA_timeChangeInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {B : ℝ≥0 → Ω → ℝ} (S_b S_0 : ℝ) {ω : Ω} (hcont : Continuous (fun v ↦ B v ω)) :
    Continuous (fun t ↦ (timeChangeInv B μ σ S_b S_0 t ω).untopA) :=
  continuous_nnreal_of_mono_sub_le (h.strictMono_untopA_timeChangeInv S_b S_0 hcont).monotone
    (sq_nonneg _) fun _ _ ht ↦ by
    have hsub := h.timeChangeClock_sub_ge S_b S_0 hcont
      ((h.strictMono_untopA_timeChangeInv S_b S_0 hcont).monotone ht)
    simp only [h.timeChangeClock_untopA_timeChangeInv S_b S_0 _ hcont] at hsub
    exact (inv_mul_le_iff₀ (sq_pos_of_pos (mul_pos (Real.exp_pos _) h.C_σ_pos))).mp hsub

/-- Stopping-time property of `timeChangeInv B μ σ S_b S_0 t` relative to `ℱ`. -/
theorem isStoppingTime_timeChangeInv (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (had : Adapted ℱ B)
    (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ) (t : ℝ≥0) :
    IsStoppingTime ℱ (timeChangeInv B μ σ S_b S_0 t) := fun u ↦ by
  rw [show {ω | timeChangeInv B μ σ S_b S_0 t ω ≤ (u : WithTop ℝ≥0)} =
      {ω | t ≤ timeChangeClock B μ σ S_b S_0 u ω} from
    Set.ext fun ω ↦ h.timeChangeInv_le_coe_iff S_b S_0 t u (hcont ω)]
  exact (h.stronglyAdapted_timeChangeClock had hcont S_b S_0 u).measurable measurableSet_Ici
end IsCompactPiecewiseSDE

/-- Time-changed filtration `𝒢_t = ℱ_{α_t}` associated with `timeChangeInv`. -/
noncomputable def reflectedSDEFiltration {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (had : Adapted ℱ B) (hcont : ∀ ω, Continuous (fun v ↦ B v ω))
    (S_b S_0 : ℝ) : Filtration ℝ≥0 mΩ where
  seq t := (h.isStoppingTime_timeChangeInv had hcont S_b S_0 t).measurableSpace
  mono' _ _ hst := (h.isStoppingTime_timeChangeInv had hcont S_b S_0 _).measurableSpace_mono
    (h.isStoppingTime_timeChangeInv had hcont S_b S_0 _)
    (fun ω ↦ h.monotone_timeChangeInv S_b S_0 (hcont ω) hst)
  le' t := (h.isStoppingTime_timeChangeInv had hcont S_b S_0 t).measurableSpace_le

/-- Definitional expansion of `PaperLib.ProbabilityTheory.reflectedSDEFiltration`. -/
lemma reflectedSDEFiltration_apply {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (ℱ : Filtration ℝ≥0 mΩ)
    {B : ℝ≥0 → Ω → ℝ} (had : Adapted ℱ B) (hcont : ∀ ω, Continuous (fun v ↦ B v ω))
    (S_b S_0 : ℝ) (t : ℝ≥0) :
    reflectedSDEFiltration h ℱ had hcont S_b S_0 t =
      (h.isStoppingTime_timeChangeInv had hcont S_b S_0 t).measurableSpace := by rfl

/-- Time-changed Brownian motion `W^b_t = N_{α_t}` obtained by evaluating the auxiliary Itô
integral `N_u = ∫₀^u (timeChangedVol μ σ (Y_v))⁻¹ dB_v` at `timeChangeInv`. -/
noncomputable def timeChangedBrownian {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ := stoppedValue
  (hB.itoIntegral (fun v ω' ↦ (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω'))⁻¹))
  (timeChangeInv B μ σ S_b S_0 t) ω

/-- Definitional expansion of `PaperLib.ProbabilityTheory.timeChangedBrownian`. -/
lemma timeChangedBrownian_def {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) :
    timeChangedBrownian hB μ σ S_b S_0 = fun t ω ↦ stoppedValue
      (hB.itoIntegral (fun v ω' ↦ (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω'))⁻¹))
      (timeChangeInv B μ σ S_b S_0 t) ω := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.timeChangedBrownian`. -/
@[grind =]
lemma timeChangedBrownian_apply {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (μ σ : ℝ → ℝ) (S_b S_0 : ℝ) (t : ℝ≥0) (ω : Ω) :
    timeChangedBrownian hB μ σ S_b S_0 t ω = stoppedValue
      (hB.itoIntegral (fun v ω' ↦ (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω'))⁻¹))
      (timeChangeInv B μ σ S_b S_0 t) ω := by rfl

section TimeChangedLevyProof
variable {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
  (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
  (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (fun v ↦ B v ω)) (S_b S_0 : ℝ)
include h hB hcont
private lemma brownianIntegrable_tcIntegrand :
    BrownianIntegrable ℱ P
      (fun v ω ↦ (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω))⁻¹) := by
  have hp : IsStronglyPredictable ℱ
      (fun v ω ↦ (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω))⁻¹) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact (h.measurable_timeChangedVol.inv.comp
      ((stronglyAdapted_skorokhodUpperReflect hB.adapted hcont S_b S_0
        ).isStronglyPredictable_of_continuous
        (fun ω ↦ continuous_skorokhodUpperReflect S_b S_0 (hcont ω))).measurable
      ).stronglyMeasurable
  refine ⟨hp, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  refine MemLp.of_bound (hp.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ)⁻¹ (.of_forall fun p ↦ ?_)
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (h.timeChangedVol_pos _).le)]
  exact inv_anti₀ (mul_pos (Real.exp_pos _) h.hc_σ) (h.timeChangedVol_ge _)

private lemma martingale_tcAux_sq_sub_clock :
    Martingale (fun t ω ↦ (hB.itoIntegral
      (fun v ω' ↦ (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω'))⁻¹) t ω) ^ 2 -
      (timeChangeClock B μ σ S_b S_0 t ω : ℝ)) ℱ P := by
  let c1 := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ
  let H v ω := (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω))⁻¹
  let N := hB.itoIntegral H; let G2 s ω := 2 * N s ω * H s ω
  have hc : ∀ᵐ ω ∂P, Continuous (B · ω) := .of_forall hcont
  have hH_bi := brownianIntegrable_tcIntegrand h hB hcont S_b S_0
  have hN_pred := hB.isStronglyPredictable_itoIntegral hc hH_bi
  have hN_cont := hB.ae_continuous_itoIntegral hc hH_bi
  have hN0 := hB.itoIntegral_zero_ae_eq hc hH_bi
  have hG2_pred := (hN_pred.const_mul 2).mul hH_bi.isStronglyPredictable
  have hG2_bi : BrownianIntegrable ℱ P G2 := by
    refine ⟨hG2_pred, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    let Z ω := sSup ((fun u ↦ |N u ω|) '' Set.Icc 0 T)
    refine (((hB.memLp_sSup_abs_itoIntegral hc hH_bi T).const_mul (2 * c1⁻¹)).comp_snd
      (timeMeasure T)).mono (hG2_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
    filter_upwards [compl_mem_ae_iff.mpr (by rw [Measure.prod_prod, timeMeasure_def,
        Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty,
        zero_mul] : ((timeMeasure T).prod P) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set _)) = 0),
      Measure.quasiMeasurePreserving_snd.ae hN_cont] with p hpT hcp
    simp only [Set.mem_compl_iff, Set.mem_prod, Set.mem_univ, and_true, not_not] at hpT
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, Real.norm_eq_abs]
    have hNp : |N p.1 p.2| ≤ Z p.2 :=
      le_csSup (isCompact_Icc.image hcp.abs).bddAbove ⟨p.1, ⟨zero_le, hpT.2⟩, rfl⟩
    have hHp : |H p.1 p.2| ≤ c1⁻¹ := by
      rw [abs_of_nonneg (inv_nonneg.mpr (h.timeChangedVol_pos _).le)]
      exact inv_anti₀ (mul_pos (Real.exp_pos _) h.hc_σ) (h.timeChangedVol_ge _)
    dsimp only [G2]; rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact ((mul_le_mul (mul_le_mul_of_nonneg_left hNp zero_le_two) hHp (abs_nonneg _)
      (mul_nonneg zero_le_two ((abs_nonneg _).trans hNp))).trans_eq (by ring)).trans
      (le_abs_self _)
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := funext fun x ↦ by simp
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ ↦ 2 := by rw [hd1]; ext; simp
  have hM_sa : StronglyAdapted ℱ
      (fun t ω ↦ N t ω ^ 2 - (timeChangeClock B μ σ S_b S_0 t ω : ℝ)) := fun t ↦
    ((hN_pred.stronglyAdapted t).pow 2).sub
      ((h.stronglyAdapted_timeChangeClock hB.adapted hcont S_b S_0 t
        ).measurable.coe_nnreal_real.stronglyMeasurable)
  refine (hB.martingale_itoIntegral hc hG2_bi).congr hM_sa fun t ↦ ?_
  have hito := hB.ito_formula_contDiff_predictable hc (by simpa using contDiff_id.pow 2) hN_pred
    hN_cont hH_bi.locallyBrownianIntegrable (T := t) (b := 0) (.of_forall fun _ ↦ integrableOn_zero)
    (by filter_upwards [hB.localItoIntegral_eq_itoIntegral_indist hc hH_bi, hN0] with ω hω h0 u _
        simp [hω u, h0])
  have hG2_eq : hB.localItoIntegral (fun s ω' ↦ deriv (fun x : ℝ ↦ x ^ 2) (N s ω') * H s ω')
      ≡ᵐ[P] hB.itoIntegral G2 := by
    rw [hd1]; exact hB.localItoIntegral_eq_itoIntegral_indist hc hG2_bi
  filter_upwards [hito, hG2_eq.ae_eq_eval t, hN0] with ω hitoω hlocω hN0ω
  have h0' : hB.itoIntegral H 0 ω = 0 := hN0ω; have h_eq := hitoω t le_rfl
  simp only [Pi.zero_apply, mul_zero, zero_add, hd2, one_div, mul_assoc] at h_eq
  have h_set : (Set.Iic t : Set ℝ≥0) =ᵐ[nnvolume] Set.Ioc 0 t := ae_eq_set.mpr ⟨measure_mono_null
    (fun _ hx ↦ Set.mem_singleton_iff.mpr (by
      by_contra h0; exact hx.2 ⟨pos_iff_ne_zero.mpr h0, hx.1⟩))
    (by rw [nnvolume_def, NNReal.isClosedEmbedding_coe.measurableEmbedding.comap_apply,
      Set.image_singleton, Real.volume_singleton]),
    by rw [show Set.Ioc (0 : ℝ≥0) t \ Set.Iic t = ∅ by ext; simp, measure_empty]⟩
  have hint_clock : ∫ s in Set.Iic t, (2 : ℝ)⁻¹ * (2 * H s ω ^ 2) ∂nnvolume =
      (timeChangeClock B μ σ S_b S_0 t ω : ℝ) := by
    rw [show (fun s ↦ (2 : ℝ)⁻¹ * (2 * H s ω ^ 2)) = fun s ↦ H s ω ^ 2 by ext s; ring,
      setIntegral_congr_set h_set, show nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t) = timeMeasure t
        from (by rw [timeMeasure_def, nnvolume_def]), coe_timeChangeClock]
    simp_rw [H, inv_pow]; exact integral_timeMeasure_eq_intervalIntegral t
  dsimp only [H, N] at *; rw [h0', zero_pow two_ne_zero, sub_zero] at h_eq
  rw [h_eq, hlocω, hint_clock, add_sub_cancel_right]

private lemma martingale_stopped_of_bounded {M X : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ M u ω))
    (hX_sa : StronglyAdapted (reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0) X)
    (hX_int : ∀ t : ℝ≥0, Integrable (X t) P) (boundT : ℝ≥0 → ℝ≥0)
    (hα_le : ∀ t ω, timeChangeInv B μ σ S_b S_0 t ω ≤ (boundT t : WithTop ℝ≥0))
    (hdom_bd : ∀ t : ℝ≥0, ∃ Y : Ω → ℝ, Integrable Y P ∧
      ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ boundT t → |M u ω| ≤ Y ω)
    (h_val : ∀ t ω, M (timeChangeInv B μ σ S_b S_0 t ω).untopA ω = X t ω) :
    Martingale X (reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0) P := by
  refine ⟨hX_sa, fun s t hst ↦ ?_⟩; obtain ⟨Y, hY_int, hdom⟩ := hdom_bd t
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    ((reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0).le s)
    (hX_int t) (fun _ _ _ ↦ (hX_int s).integrableOn) (fun A hA _ ↦ ?_)
    (hX_sa s).aestronglyMeasurable).symm
  have hopt := setIntegral_stoppedValue_min_eq_of_le_of_dominated_ae hM hM_cont
    (h.isStoppingTime_timeChangeInv hB.adapted hcont S_b S_0 s)
    (h.isStoppingTime_timeChangeInv hB.adapted hcont S_b S_0 t)
    (fun ω ↦ h.monotone_timeChangeInv S_b S_0 (hcont ω) hst) (boundT t) hY_int hdom hA
  have hsub r (hr : r ≤ t) : stoppedValue M (fun ω ↦ min (timeChangeInv B μ σ S_b S_0 r ω)
      (boundT t : WithTop ℝ≥0)) = X r := funext fun ω ↦ by
    rw [stoppedValue,
      min_eq_left ((h.monotone_timeChangeInv S_b S_0 (hcont ω) hr).trans (hα_le t ω))]
    exact h_val r ω
  rw [hsub t le_rfl, hsub s hst] at hopt; exact hopt.2.2.symm
end TimeChangedLevyProof

/-- Almost-sure sample-path continuity of `timeChangedBrownian`. -/
theorem ae_continuous_timeChangedBrownian {μ σ : ℝ → ℝ} {K : Finset ℝ}
    {l r c_σ C_σ B_μ : ℝ} (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (fun v ↦ B v ω))
    (S_b S_0 : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ timeChangedBrownian hB μ σ S_b S_0 t ω) :=
  (hB.ae_continuous_itoIntegral (.of_forall hcont)
    (brownianIntegrable_tcIntegrand h hB hcont S_b S_0)).mono
    fun ω hcω ↦ hcω.comp (h.continuous_untopA_timeChangeInv S_b S_0 (hcont ω))

/-- Almost-sure initial vanishing `W^b_0 =ᵐ[P] 0` of `timeChangedBrownian`. -/
theorem timeChangedBrownian_zero_ae_eq {μ σ : ℝ → ℝ} {K : Finset ℝ}
    {l r c_σ C_σ B_μ : ℝ} (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (fun v ↦ B v ω))
    (S_b S_0 : ℝ) :
    timeChangedBrownian hB μ σ S_b S_0 0 =ᵐ[P] 0 :=
  (hB.itoIntegral_zero_ae_eq (.of_forall hcont)
    (brownianIntegrable_tcIntegrand h hB hcont S_b S_0)).mono
    fun ω hω ↦ by rw [timeChangedBrownian_apply,
      stoppedValue_of_eq (h.timeChangeInv_zero S_b S_0 (hcont ω))]; exact hω

/-- **Lévy characterization of the time-changed Brownian motion**: `timeChangedBrownian` is a
filtered pre-Brownian motion relative to `reflectedSDEFiltration` and `P`. -/
theorem isFilteredPreBrownianReal_timeChanged {μ σ : ℝ → ℝ} {K : Finset ℝ} {l r c_σ C_σ B_μ : ℝ}
    (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ)
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (fun v ↦ B v ω))
    (S_b S_0 : ℝ) : IsFilteredPreBrownianReal
      (reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0)
      (timeChangedBrownian hB μ σ S_b S_0) P := by
  let 𝒢 := reflectedSDEFiltration h ℱ hB.adapted hcont S_b S_0
  let Wb := timeChangedBrownian hB μ σ S_b S_0
  let H v ω := (timeChangedVol μ σ (skorokhodUpperReflect B S_b S_0 v ω))⁻¹
  let N := hB.itoIntegral H; let C1 := Real.exp ((r - l) * (2 * B_μ / c_σ ^ 2)) * C_σ
  let c1 := Real.exp (-((r - l) * (2 * B_μ / c_σ ^ 2))) * c_σ; let boundT t := C1.toNNReal ^ 2 * t
  let Z (T : ℝ≥0) ω := sSup ((fun u ↦ |N u ω|) '' Set.Icc 0 T)
  have hc : ∀ᵐ ω ∂P, Continuous (B · ω) := .of_forall hcont
  have hH_bi := brownianIntegrable_tcIntegrand h hB hcont S_b S_0
  have hN_cont := hB.ae_continuous_itoIntegral hc hH_bi
  have hWb_ad : StronglyAdapted 𝒢 Wb := fun t ↦ (_root_.MeasureTheory.measurable_stoppedValue
    (hB.isStronglyPredictable_itoIntegral hc hH_bi).isStronglyProgressive
    (h.isStoppingTime_timeChangeInv hB.adapted hcont S_b S_0 t)).stronglyMeasurable
  have hZ_mem (T : ℝ≥0) := hB.memLp_sSup_abs_itoIntegral hc hH_bi T
  have hZ_bd (T : ℝ≥0) : ∀ᵐ ω ∂P, ∀ u ≤ T, |N u ω| ≤ Z T ω := hN_cont.mono fun ω hcp u hu ↦
    le_csSup (isCompact_Icc.image hcp.abs).bddAbove ⟨u, ⟨zero_le, hu⟩, rfl⟩
  have hWb_L2 (t : ℝ≥0) : MemLp (Wb t) 2 P := (hZ_mem (boundT t)).mono
    (hWb_ad t |>.mono (𝒢.le t)).aestronglyMeasurable ((hZ_bd (boundT t)).mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact (hω _ ((WithTop.untopA_le_iff (timeChangeInv_ne_top B μ σ S_b S_0 t ω)).mpr
        (h.timeChangeInv_le S_b S_0 t (hcont ω)))).trans (le_abs_self _))
  refine (isFilteredPreBrownianReal_iff_martingale_and_sq_sub
    (fun t ↦ (hWb_ad t).measurable) (ae_continuous_timeChangedBrownian h hB hcont S_b S_0)
    (timeChangedBrownian_zero_ae_eq h hB hcont S_b S_0)).mpr ⟨martingale_stopped_of_bounded
      h hB hcont S_b S_0 (hB.martingale_itoIntegral hc hH_bi) hN_cont hWb_ad
      (fun t ↦ (hWb_L2 t).integrable one_le_two) boundT
      (fun t ω ↦ h.timeChangeInv_le S_b S_0 t (hcont ω))
      (fun t ↦ ⟨Z (boundT t), (hZ_mem (boundT t)).integrable one_le_two, hZ_bd (boundT t)⟩)
      (fun _ _ ↦ rfl), hWb_L2, ?_⟩
  refine martingale_stopped_of_bounded h hB hcont S_b S_0
    (martingale_tcAux_sq_sub_clock h hB hcont S_b S_0) (hN_cont.mono fun ω hcp ↦
      (hcp.pow 2).sub (NNReal.continuous_coe.comp (h.continuous_timeChangeClock S_b S_0 (hcont ω))))
    (fun t ↦ ((hWb_ad t).pow 2).sub stronglyMeasurable_const)
    (fun t ↦ (hWb_L2 t).integrable_sq.sub (integrable_const _)) boundT
    (fun t ω ↦ h.timeChangeInv_le S_b S_0 t (hcont ω)) (fun t ↦ ⟨_,
      (hZ_mem (boundT t)).integrable_sq.add (integrable_const ((c1 ^ 2)⁻¹ * (boundT t : ℝ))),
      (hZ_bd (boundT t)).mono fun ω hω u hu ↦ ?_⟩)
    (fun t ω ↦ by rw [h.timeChangeClock_untopA_timeChangeInv S_b S_0 t (hcont ω)]; rfl)
  have hCu := h.timeChangeClock_sub_le S_b S_0 (hcont ω) (zero_le : 0 ≤ u)
  rw [timeChangeClock_zero, NNReal.coe_zero, sub_zero, sub_zero] at hCu
  exact ((abs_sub (N u ω ^ 2) _).trans_eq (by
    rw [abs_pow, abs_of_nonneg (NNReal.coe_nonneg _)])).trans (add_le_add
      (pow_le_pow_left₀ (abs_nonneg _) (hω u hu) 2) (hCu.trans
        (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hu) (inv_nonneg.mpr (sq_nonneg c1)))))
end GeneralTimeChangedBrownian

section GluedWienerInstantiation

/-- Natural filtration of `gluedWienerProcess` on `ℕ → C(unitInterval, ℝ)`. -/
noncomputable def gluedWienerFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → C(unitInterval, ℝ))) :=
  Filtration.natural gluedWienerProcess fun t ↦
    (measurable_gluedWienerProcess t).stronglyMeasurable

/-- Definitional expansion of `PaperLib.ProbabilityTheory.gluedWienerFiltration`. -/
lemma gluedWienerFiltration_def : gluedWienerFiltration = Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable) := by rfl

/-- `gluedWienerProcess` is a filtered pre-Brownian motion relative to `gluedWienerFiltration`
and `stdWienerInfinitePi`. -/
theorem isFilteredPreBrownianReal_gluedWienerFiltration :
    IsFilteredPreBrownianReal gluedWienerFiltration gluedWienerProcess stdWienerInfinitePi :=
  gluedWienerFiltration_def ▸
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural _

/-- Instantiation of `isFilteredPreBrownianReal_timeChanged` on the glued Wiener space
`(ℕ → C(unitInterval, ℝ), gluedWienerFiltration, stdWienerInfinitePi)`. -/
theorem isFilteredPreBrownianReal_timeChanged_glued {μ σ : ℝ → ℝ} {K : Finset ℝ}
    {l r c_σ C_σ B_μ : ℝ} (h : IsCompactPiecewiseSDE μ σ K l r c_σ C_σ B_μ) (S_b S_0 : ℝ) :
    IsFilteredPreBrownianReal
      (reflectedSDEFiltration h gluedWienerFiltration
        isFilteredPreBrownianReal_gluedWienerFiltration.adapted continuous_gluedWienerProcess
        S_b S_0)
      (timeChangedBrownian isFilteredPreBrownianReal_gluedWienerFiltration μ σ S_b S_0)
      stdWienerInfinitePi :=
  isFilteredPreBrownianReal_timeChanged h isFilteredPreBrownianReal_gluedWienerFiltration
    continuous_gluedWienerProcess S_b S_0

end GluedWienerInstantiation
end TimeChangedBrownian
end ProbabilityTheory
end PaperLib
end
