module

public import PaperLib.Analysis.BesovHarmonic.TriebelLizorkin
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Fourier.L2Multiplier

import PaperLib.Analysis.FunctionalSpaces.Basic
import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.LpEmbedding
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Littlewood–Paley–Lizorkin Theorem, Dyadic Mihlin Multipliers, and Bessel Lifting

For a finite-dimensional real inner product space `E` and complex Hilbert space `F`, we establish
under standard Lean axioms:

1. **Disjoint dyadic Mihlin multipliers on `ℓ²`-valued Hilbert spaces:**
   - `HarmonicAnalysis.eLpNorm_tsum_sq_eq_iSup`: monotone exhaustion of countable `ℓ²`-valued
     square-function `eLpNorm` norms by finite partial sums;
   - `HarmonicAnalysis.exists_mihlin_residue_lp`: residue-class summation of dyadically localized
     Schwartz symbols with `M`-step disjoint supports and Mihlin derivative bounds yields uniform
     `L^p` Fourier multipliers (`1 < p < ∞`);
   - `HarmonicAnalysis.eLpNorm_square_le_of_mihlin_residue`: square-function transfer inequality
     for families of `L^2` Fourier multipliers factored through residue-class `ℓ²`-valued Mihlin
     multipliers.
2. **Littlewood–Paley–Lizorkin theorem (`F^s_{p, 2}(E; F) ≃L[ℂ] H^{s, p}(E; F)`) and Bessel
   lifting:**
   for `[Nontrivial E]`, `1 < p < ∞`, `s : ℝ`, and complex Hilbert `F`, we prove
   `HarmonicAnalysis.TriebelLizorkinSpace.equivBesselPotentialSpace`, the zero-order identification
   `HarmonicAnalysis.TriebelLizorkinSpace.equivLpZero : F^0_{p, 2}(E; F) ≃L[ℂ] L^p(E; F)`,
   the `q = 2` Bessel-potential lifting isomorphism
   `HarmonicAnalysis.TriebelLizorkinSpace.besselPotentialTwoEquiv`, and the inverse distributional
   action `HarmonicAnalysis.TriebelLizorkinSpace.toDistr_besselPotentialDiagEquiv_symm`.

Homogeneous Riesz-potential Sobolev spaces `\dot{H}^{s, p}_φ(E; F)`, their Littlewood–Paley
square-function characterization, and simultaneous non-vacuity witnesses live in the companion
leaf `PaperLib.Analysis.BesovHarmonic.HomSobolevLp`.

## Main declarations

* `HarmonicAnalysis.eLpNorm_tsum_sq_eq_iSup`,
  `HarmonicAnalysis.exists_mihlin_residue_lp`,
  `HarmonicAnalysis.eLpNorm_square_le_of_mihlin_residue`.
* `HarmonicAnalysis.TriebelLizorkinSpace.equivBesselPotentialSpace`,
  `HarmonicAnalysis.TriebelLizorkinSpace.equivLpZero`,
  `HarmonicAnalysis.TriebelLizorkinSpace.besselPotentialTwoEquiv`,
  `HarmonicAnalysis.TriebelLizorkinSpace.toDistr_besselPotentialDiagEquiv_symm`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric Module Set
  TemperedDistribution Topology
open scoped BesselPotentialSpace ComplexInnerProductSpace ENNReal InnerProductSpace
  NNReal Real SchwartzMap

/-! ### 1. Disjoint Dyadic Mihlin Multipliers on `ℓ²`-Valued Hilbert Spaces -/

namespace HarmonicAnalysis

section MihlinSquareFunction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem add_le_of_lt_of_emod_eq {M : ℕ} {j₁ j₂ : ℤ} (hlt : j₁ < j₂)
    (hmod : j₁ % (M : ℤ) = j₂ % (M : ℤ)) : j₁ + (M : ℤ) ≤ j₂ := by
  obtain ⟨q, hq⟩ := Int.dvd_iff_emod_eq_zero.2
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 hmod.symm)
  have : 1 ≤ q := by nlinarith
  nlinarith

omit [InnerProductSpace ℝ E] in
private theorem dyadic_disjoint_lt (φ : ContDiffBump (0 : E)) {L n₀ : ℕ}
    (hn₀ : φ.rOut < (2 : ℝ) ^ n₀ * φ.rIn) {j₁ j₂ : ℤ}
    (hgap : j₁ + ((2 * L + n₀ + 3 : ℕ) : ℤ) ≤ j₂) :
    ((2 : ℝ) ^ L * φ.rOut) * (2 : ℝ) ^ j₁ < ((2 : ℝ) ^ (-(L : ℤ) - 1) * φ.rIn) * (2 : ℝ) ^ j₂ := by
  calc ((2 : ℝ) ^ L * φ.rOut) * (2 : ℝ) ^ j₁
      = (2 : ℝ) ^ (j₁ + (L : ℤ)) * φ.rOut := by rw [zpow_add₀ two_ne_zero, zpow_natCast]; ring
    _ < (2 : ℝ) ^ (j₁ + (L : ℤ)) * ((2 : ℝ) ^ n₀ * φ.rIn) :=
        mul_lt_mul_of_pos_left hn₀ (zpow_pos two_pos _)
    _ = (2 : ℝ) ^ (j₁ + (L : ℤ) + (n₀ : ℤ)) * φ.rIn := by
        rw [zpow_add₀ two_ne_zero (j₁ + (L : ℤ)) (n₀ : ℤ), zpow_natCast]; ring
    _ ≤ (2 : ℝ) ^ (j₂ - (L : ℤ) - 1) * φ.rIn :=
        mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le
    _ = ((2 : ℝ) ^ (-(L : ℤ) - 1) * φ.rIn) * (2 : ℝ) ^ j₂ := by
        rw [mul_right_comm, ← zpow_add₀ two_ne_zero]; congr 2; omega

private theorem exists_mihlin_tsum_of_dyadic (a : ℤ → 𝓢(E, ℂ)) {N : ℕ} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (J₀ : ℤ)
    (hhi : ∀ (j : ℤ) (ξ : E), ξ ∈ tsupport (a j : E → ℂ) → ‖ξ‖ ≤ R * (2 : ℝ) ^ j)
    (hlo : ∀ (j : ℤ), J₀ ≤ j → ∀ ξ ∈ tsupport (a j : E → ℂ), r * (2 : ℝ) ^ j ≤ ‖ξ‖)
    (hdisj : ∀ j₁ j₂ : ℤ, j₁ ≠ j₂ → Disjoint (tsupport (a j₁ : E → ℂ)) (tsupport (a j₂ : E → ℂ)))
    (hderiv : ∀ k ≤ N, ∃ B ≥ 0, ∀ (j : ℤ) (ξ : E),
      ‖iteratedFDeriv ℝ k (a j : E → ℂ) ξ‖ ≤ B / ((2 : ℝ) ^ j) ^ k) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ξ ↦ ∑' j : ℤ, a j ξ) {0}ᶜ ∧
    ∃ A : ℝ≥0, ∀ k ≤ N, ∀ ξ ≠ 0,
      ‖iteratedFDeriv ℝ k (fun ξ ↦ ∑' j : ℤ, a j ξ) ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k := by
  choose B hB0 hB using fun k : ℕ ↦ show ∃ B ≥ 0, k ≤ N → ∀ (j : ℤ) (ξ : E),
      ‖iteratedFDeriv ℝ k (a j : E → ℂ) ξ‖ ≤ B / ((2 : ℝ) ^ j) ^ k from
    if hk : k ≤ N then let ⟨B, h0, h⟩ := hderiv k hk; ⟨B, h0, fun _ ↦ h⟩
    else ⟨0, le_rfl, fun h ↦ absurd h hk⟩
  have hloc (ξ : E) (hξ : ξ ≠ 0) : ∃ s : Finset ℤ,
      (fun y : E ↦ ∑' j : ℤ, a j y) =ᶠ[𝓝 ξ] fun y ↦ ∑ j ∈ s, a j y := by
    have hξp : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    obtain ⟨n₁, hn₁⟩ := pow_unbounded_of_one_lt (2 * R / ‖ξ‖) (one_lt_two (α := ℝ))
    obtain ⟨n₂, hn₂⟩ := pow_unbounded_of_one_lt (3 / 2 * ‖ξ‖ / r) (one_lt_two (α := ℝ))
    refine ⟨Finset.Icc (-(n₁ : ℤ)) (max (n₂ : ℤ) J₀), ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hξp))] with y hy
    have hdist : ‖y - ξ‖ < ‖ξ‖ / 2 := by simpa [mem_ball, dist_eq_norm] using hy
    have hylo : ‖ξ‖ / 2 < ‖y‖ := by
      have := norm_sub_norm_le ξ y; rw [norm_sub_rev] at this; linarith
    have hyhi : ‖y‖ < 3 / 2 * ‖ξ‖ := by have := norm_sub_norm_le y ξ; linarith
    refine tsum_eq_sum fun j hj ↦ by_contra fun hne ↦ ?_
    have hmem : y ∈ tsupport (a j : E → ℂ) := subset_tsupport _ hne
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
    rcases hj with hlt | hgt
    · have h1 := (hhi j y hmem).trans
        (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two hlt.le) hR.le)
      have h2 : R * (2 : ℝ) ^ (-(n₁ : ℤ)) < ‖ξ‖ / 2 := by
        rw [zpow_neg, zpow_natCast, mul_inv_lt_iff₀ (by positivity)]
        linarith [(div_lt_iff₀ hξp).1 hn₁]
      linarith
    · have h1 := (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two
        (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hgt))) hr.le).trans
        (hlo j (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hgt)) y hmem)
      have h2 : 3 / 2 * ‖ξ‖ < r * (2 : ℝ) ^ (n₂ : ℤ) := by
        rw [zpow_natCast]; linarith [(div_lt_iff₀ hr).1 hn₂]
      linarith
  have hcd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun ξ ↦ ∑' j : ℤ, a j ξ) {0}ᶜ :=
    fun ξ hξ ↦ let ⟨s, hs⟩ := hloc ξ (Set.mem_compl_singleton_iff.1 hξ)
      ((ContDiff.sum fun j _ ↦ (a j).smooth ⊤).contDiffAt.congr_of_eventuallyEq hs).contDiffWithinAt
  set A : ℝ := ∑ k ∈ Finset.range (N + 1), B k * R ^ k
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hB0 k) (pow_nonneg hR.le k)
  refine ⟨hcd, ⟨A, hA0⟩, fun k hk ξ hξ ↦ ?_⟩
  obtain ⟨s, hs⟩ := hloc ξ hξ
  rw [(hs.iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_fun_sum_apply fun j _ ↦ ((a j).smooth ⊤).contDiffAt.of_le (mod_cast le_top)]
  by_cases hex : ∃ j₀ ∈ s, ξ ∈ tsupport (a j₀ : E → ℂ)
  · obtain ⟨j₀, hj₀s, hj₀mem⟩ := hex
    rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by
      rw [((notMem_tsupport_iff_eventuallyEq.1 fun hm ↦
        Set.disjoint_left.1 (hdisj j₀ j hne.symm) hj₀mem hm).iteratedFDeriv ℝ k).eq_of_nhds]; simp)
      (fun h ↦ absurd hj₀s h)]
    refine (hB k hk j₀ ξ).trans <| (show B k / ((2 : ℝ) ^ j₀) ^ k ≤ B k * R ^ k / ‖ξ‖ ^ k by
      rw [div_le_div_iff₀ (by positivity) (pow_pos (norm_pos_iff.2 hξ) k)]
      have hpow : ‖ξ‖ ^ k ≤ R ^ k * ((2 : ℝ) ^ j₀) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hhi j₀ ξ hj₀mem) k
      nlinarith [mul_le_mul_of_nonneg_left hpow (hB0 k)]).trans (div_le_div_of_nonneg_right
        (Finset.single_le_sum (f := fun k ↦ B k * R ^ k)
          (fun k _ ↦ mul_nonneg (hB0 k) (pow_nonneg hR.le k)) (Finset.mem_range.2 (by omega)))
        (by positivity))
  · push Not at hex
    rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [((notMem_tsupport_iff_eventuallyEq.1 (hex j hj)).iteratedFDeriv ℝ k).eq_of_nhds]; simp,
      norm_zero]
    exact div_nonneg hA0 (by positivity)

private theorem ennreal_tsum_split (f : ℕ → ℝ≥0∞) (n : ℕ) :
    ∑' j : ℕ, f j = (∑ j ∈ Finset.range n, f j) + ∑' k : ℕ, f (k + n) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun m ↦ ?_) (iSup_le fun m ↦ ?_)
  · refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left m n))).trans ?_
    rw [Finset.sum_range_add]; simp_rw [add_comm n _]
    exact le_iSup (fun m ↦ (∑ j ∈ Finset.range n, f j) + ∑ k ∈ Finset.range m, f (k + n)) m
  · rw [show (∑ j ∈ Finset.range n, f j) + ∑ k ∈ Finset.range m, f (k + n) =
        ∑ j ∈ Finset.range (n + m), f j by rw [Finset.sum_range_add]; simp_rw [add_comm n _]]
    exact le_iSup (fun k ↦ ∑ j ∈ Finset.range k, f j) (n + m)

private theorem ennreal_sum_rpow_half_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    (∑ i ∈ s, a i) ^ (2⁻¹ : ℝ) ≤ ∑ i ∈ s, a i ^ (2⁻¹ : ℝ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans
      (add_le_add le_rfl ih)

section HilbertHelpers

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

private theorem lp_eq_of_distr_eq [NormedSpace ℂ F] [CompleteSpace F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f g : Lp F p (volume : Measure E)} (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h

private theorem denseRange_toLpCLM_complex [NormedSpace ℂ F] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hptop : p ≠ ∞) :
    DenseRange (SchwartzMap.toLpCLM (E := E) ℂ F p (volume : Measure E)) :=
  SchwartzMap.denseRange_toLpCLM hptop

/-- Monotone exhaustion of the `eLpNorm` of a countable `ℓ²`-square function
`(∑' j, ‖A j x‖ₑ²)^{1/2}` by any monotone exhaustive sequence of finite index sets
`I : ℕ → Finset ι`. -/
theorem eLpNorm_tsum_sq_eq_iSup {ι : Type*} {p q : ℝ≥0∞}
    (I : ℕ → Finset ι) (hImono : Monotone I) (hIcov : ∀ j : ι, ∃ n : ℕ, j ∈ I n)
    (A : ι → Lp F q (volume : Measure E)) :
    eLpNorm (fun x ↦ (∑' j, ‖A j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume =
      ⨆ n, eLpNorm (fun x ↦ (∑ j ∈ I n, ‖A j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  set G : ℕ → E → ℝ≥0∞ := fun n x ↦ (∑ j ∈ I n, ‖A j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have htsum_eq (x : E) : (∑' j, ‖A j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) = ⨆ n, G n x := by
    rw [← ENNReal.iSup_rpow_of_pos (by norm_num), tsum_eq_iSup_sum]
    refine congrArg (· ^ (2⁻¹ : ℝ)) (le_antisymm (iSup_le fun s ↦ ?_)
      (iSup_le fun n ↦ le_iSup (fun t : Finset ι ↦ ∑ j ∈ t, ‖A j x‖ₑ ^ 2) (I n)))
    choose f hf using hIcov
    exact (Finset.sum_le_sum_of_subset fun j hj ↦ hImono (Finset.le_sup (f := f) hj) (hf j)).trans
      (le_iSup (fun n ↦ ∑ j ∈ I n, ‖A j x‖ₑ ^ 2) (s.sup f))
  simp_rw [htsum_eq]
  exact eLpNorm_iSup_eq_iSup_eLpNorm (f := G) (fun n ↦ (Finset.aemeasurable_fun_sum _ fun _ _ ↦
      (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _)
    (.of_forall fun x m n hmn ↦ ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (hImono hmn)) (by norm_num))

private theorem lpSMul_pair_of_mul_eq {m : Lp ℂ ∞ (volume : Measure E)} {f : E → ℂ}
    (hm : (m : E → ℂ) =ᵐ[volume] f) {ψ wPos wNeg : 𝓢(E, ℂ)} {ρ : E → ℝ}
    (hPos : ∀ ξ, wPos ξ = (ρ ξ : ℂ) * ψ ξ) (hNeg : ∀ ξ, wNeg ξ = ((ρ ξ)⁻¹ : ℂ) * ψ ξ)
    (hρ : ∀ ξ, ψ ξ ≠ 0 → ρ ξ ≠ 0) (hmul : ∀ ξ, f ξ * ψ ξ = wNeg ξ) :
    (m • ψ.toLp ∞ volume : Lp ℂ ∞ (volume : Measure E)) = wNeg.toLp ∞ volume ∧
    (m • wPos.toLp ∞ volume : Lp ℂ ∞ (volume : Measure E)) = ψ.toLp ∞ volume := by
  refine ⟨Lp.ext ?_, Lp.ext ?_⟩
  · filter_upwards [Lp.coeFn_lpSMul (r := ∞) m (ψ.toLp ∞ volume), hm, ψ.coeFn_toLp ∞ volume,
      wNeg.coeFn_toLp ∞ volume] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul, hmul ξ]
  · filter_upwards [Lp.coeFn_lpSMul (r := ∞) m (wPos.toLp ∞ volume), hm, wPos.coeFn_toLp ∞ volume,
      ψ.coeFn_toLp ∞ volume] with ξ h1 h2 h3 h4
    rw [h1, Pi.smul_apply', h2, h3, h4, smul_eq_mul, hPos ξ, mul_left_comm, hmul ξ, hNeg ξ,
      ← mul_assoc]
    by_cases hψ : ψ ξ = 0
    · simp [hψ]
    · rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ (hρ ξ hψ),
        Complex.ofReal_one, one_mul]

variable [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **Disjoint dyadic residue-class Mihlin–Hörmander multipliers:**
given a family of Schwartz symbols `a : ℤ → 𝓢(E, ℂ)` with dyadic support bounds, `M`-step
disjoint supports, and uniform Mihlin derivative bounds up to order `dim E`, summing over each
residue class `r' : Fin M` produces `L^∞` multipliers whose Fourier multiplier operators are
uniformly bounded on `L^p(E; F)` for `1 < p < ∞`, `[Nontrivial E]`, and complex Hilbert `F`. -/
theorem exists_mihlin_residue_lp [Nontrivial E] {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (M : ℕ) (a : ℤ → 𝓢(E, ℂ)) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (J₀ : ℤ)
    (hhi : ∀ (j : ℤ) (ξ : E), ξ ∈ tsupport (a j : E → ℂ) → ‖ξ‖ ≤ R * (2 : ℝ) ^ j)
    (hlo : ∀ (j : ℤ), J₀ ≤ j → ∀ ξ ∈ tsupport (a j : E → ℂ), r * (2 : ℝ) ^ j ≤ ‖ξ‖)
    (hgap : ∀ j₁ j₂ : ℤ, j₁ + (M : ℤ) ≤ j₂ →
      Disjoint (tsupport (a j₁ : E → ℂ)) (tsupport (a j₂ : E → ℂ)))
    (hderiv : ∀ k ≤ finrank ℝ E, ∃ B ≥ 0, ∀ (j : ℤ) (ξ : E),
      ‖iteratedFDeriv ℝ k (a j : E → ℂ) ξ‖ ≤ B / ((2 : ℝ) ^ j) ^ k) :
    ∃ (mLp : Fin M → Lp ℂ ∞ (volume : Measure E)) (C : ℝ≥0),
      (∀ r' : Fin M, (mLp r' : E → ℂ) =ᵐ[volume]
        fun ξ ↦ ∑' j : ℤ, if j % (M : ℤ) = (r' : ℤ) then a j ξ else 0) ∧
      (∀ (r' : Fin M) (f : Lp F 2 (volume : Measure E)),
        eLpNorm (Lp.fourierMultiplierCLM F (mLp r') f) p volume ≤ C * eLpNorm f p volume) := by
  have hN : finrank ℝ E < 2 * finrank ℝ E := by have := finrank_pos (R := ℝ) (M := E); omega
  obtain ⟨C_MH, hC_MH⟩ :=
    TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le (V := E) (F := F)
      hN hp1 hptop
  let aR : Fin M → ℤ → 𝓢(E, ℂ) := fun r' j ↦ if j % (M : ℤ) = (r' : ℤ) then a j else 0
  have hmihlin (r' : Fin M) := exists_mihlin_tsum_of_dyadic (aR r') hr hR J₀
    (fun j ξ hξ ↦ by
      by_cases h : j % (M : ℤ) = (r' : ℤ)
      · simp only [aR, h, ↓reduceIte] at hξ; exact hhi j ξ hξ
      · simp [aR, h] at hξ)
    (fun j hj ξ hξ ↦ by
      by_cases h : j % (M : ℤ) = (r' : ℤ)
      · simp only [aR, h, ↓reduceIte] at hξ; exact hlo j hj ξ hξ
      · simp [aR, h] at hξ)
    (fun j₁ j₂ hne ↦ Set.disjoint_left.2 fun ξ h₁ h₂ ↦ by
      have hm₁ : j₁ % (M : ℤ) = (r' : ℤ) := by by_contra h; simp [aR, h] at h₁
      have hm₂ : j₂ % (M : ℤ) = (r' : ℤ) := by by_contra h; simp [aR, h] at h₂
      simp only [aR, hm₁, hm₂, ↓reduceIte] at h₁ h₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Set.disjoint_left.1 (hgap j₁ j₂ (add_le_of_lt_of_emod_eq hlt (hm₁.trans hm₂.symm)))
          h₁ h₂
      · exact Set.disjoint_left.1 (hgap j₂ j₁ (add_le_of_lt_of_emod_eq hgt (hm₂.trans hm₁.symm)))
          h₂ h₁)
    (fun k hk ↦ let ⟨B, hB0, hB⟩ := hderiv k hk; ⟨B, hB0, fun j ξ ↦ by
      by_cases h : j % (M : ℤ) = (r' : ℤ)
      · simpa [aR, h] using hB j ξ
      · simp only [aR, h, ↓reduceIte]; change ‖iteratedFDeriv ℝ k (fun _ : E ↦ (0 : ℂ)) ξ‖ ≤ _
        cases k with
        | zero =>
            simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, pow_zero, div_one]
            exact hB0
        | succ k =>
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
            positivity⟩)
  choose A hA using fun r' : Fin M ↦ (hmihlin r').2
  have hm_mem (r' : Fin M) : MemLp (fun ξ : E ↦ ∑' j : ℤ, aR r' j ξ) ∞ volume := by
    have hmeas : AEStronglyMeasurable (fun ξ : E ↦ ∑' j : ℤ, aR r' j ξ) volume := by
      have h1 : AEStronglyMeasurable (fun ξ : E ↦ ∑' j : ℤ, aR r' j ξ)
          ((volume : Measure E).restrict ({0}ᶜ : Set E)) :=
        (hmihlin r').1.continuousOn.aestronglyMeasurable isOpen_compl_singleton.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem (Measure.ae_ne (volume : Measure E) (0 : E))] at h1
    refine memLp_top_of_bound hmeas (A r') ?_
    filter_upwards [Measure.ae_ne (volume : Measure E) (0 : E)] with ξ hξ
    simpa using hA r' 0 (Nat.zero_le _) ξ hξ
  refine ⟨fun r' ↦ (hm_mem r').toLp _, C_MH * ∑ r' : Fin M, A r', fun r' ↦
    ((hm_mem r').coeFn_toLp).mono fun ξ hξ ↦ by
      rw [hξ]; exact tsum_congr fun j ↦ by by_cases h : j % (M : ℤ) = (r' : ℤ) <;> simp [aR, h],
    fun r' f ↦ (hC_MH (hmihlin r').1 (hA r') ((hm_mem r').toLp _) (hm_mem r').coeFn_toLp f).trans
      ?_⟩
  have hle : A r' ≤ ∑ i : Fin M, A i := Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ r')
  rw [ENNReal.coe_mul]; gcongr

private theorem fourier_compLpL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : F →L[ℂ] H) (g : Lp F 2 (volume : Measure E)) :
    𝓕 (L.compLpL 2 volume g) = L.compLpL 2 volume (𝓕 g) := by
  refine congrFun ((denseRange_toLpCLM_complex (E := E) (F := F) (p := 2)
      ENNReal.ofNat_ne_top).equalizer
    ((Lp.fourierTransformₗᵢ E H).continuous.comp (L.compLpL 2 volume).continuous)
    ((L.compLpL 2 volume).continuous.comp (Lp.fourierTransformₗᵢ E F).continuous)
    (funext fun ψ ↦ ?_)) g
  change 𝓕 (L.compLpL 2 volume (ψ.toLp 2 volume)) = L.compLpL 2 volume (𝓕 (ψ.toLp 2 volume))
  have hLψ_mem : MemLp (fun x ↦ L (ψ x)) 2 volume := L.comp_memLp' (ψ.memLp 2 volume)
  have hLψ_eq : L.compLpL 2 volume (ψ.toLp 2 volume) = hLψ_mem.toLp (fun x ↦ L (ψ x)) :=
    Lp.ext <| by
      filter_upwards [L.coeFn_compLpL (ψ.toLp 2 volume), ψ.coeFn_toLp 2 volume, hLψ_mem.coeFn_toLp]
        with x h1 h2 h3; rw [h1, h2, h3]
  rw [hLψ_eq]; apply Lp.ext
  filter_upwards [(L.integrable_comp ψ.integrable).coeFn_fourier_toLp hLψ_mem,
    L.coeFn_compLpL (𝓕 (ψ.toLp 2 volume)),
    ψ.integrable.coeFn_fourier_toLp (ψ.memLp 2 volume)] with ξ h1 h2 h3
  change ⇑(𝓕 (ψ.toLp 2 volume) : Lp F 2 volume) ξ = 𝓕 (ψ : E → F) ξ at h3
  rw [h1, h2, h3, Real.fourier_eq, Real.fourier_eq]
  simpa only [Circle.smul_def, ← L.map_smul] using
    L.integral_comp_comm
      ((Real.fourierIntegral_convergent_iff (μ := (volume : Measure E)) (f := ψ) ξ).2
        (ψ.integrable (μ := volume)))

private theorem fourierMultiplierCLM_compLpL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (L : F →L[ℂ] H)
    (m : Lp ℂ ∞ (volume : Measure E)) (g : Lp F 2 (volume : Measure E)) :
    Lp.fourierMultiplierCLM H m (L.compLpL 2 volume g) =
      L.compLpL 2 volume (Lp.fourierMultiplierCLM F m g) := by
  apply (Lp.fourierTransformₗᵢ E H).injective
  change 𝓕 (Lp.fourierMultiplierCLM H m (L.compLpL 2 volume g)) =
    𝓕 (L.compLpL 2 volume (Lp.fourierMultiplierCLM F m g))
  rw [Lp.fourier_fourierMultiplierCLM, fourier_compLpL, fourier_compLpL,
    Lp.fourier_fourierMultiplierCLM]
  apply Lp.ext
  filter_upwards [Lp.coeFn_lpSMul (r := 2) m (L.compLpL 2 volume (𝓕 g)), L.coeFn_compLpL (𝓕 g),
    L.coeFn_compLpL (m • 𝓕 g : Lp F 2 volume), Lp.coeFn_lpSMul (r := 2) m (𝓕 g)] with ξ h1 h2 h3 h4
  rw [h1, Pi.smul_apply', h2, h3, h4, Pi.smul_apply', L.map_smul]

/-- **Square-function transfer for residue-class `ℓ²`-valued Mihlin multipliers:**
if `A j = T_{m_{idx j}} (B j)` in `L²(E; F)` for each `j : ι` and each `T_{m_r}` is bounded on
`L^p(E; ℓ²(ι; F))` with constant `C`, then the `L^p` norm of `(∑' j, ‖A j‖²)^{1/2}` is bounded by
`M * C` times that of `(∑' j, ‖B j‖²)^{1/2}`. -/
theorem eLpNorm_square_le_of_mihlin_residue {ι : Type*} [Countable ι]
    {M : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (I : ℕ → Finset ι) (hImono : Monotone I)
    (hIcov : ∀ j : ι, ∃ n : ℕ, j ∈ I n) (mLp : Fin M → Lp ℂ ∞ (volume : Measure E)) {C : ℝ≥0}
    (hm_bd : ∀ (r : Fin M) (G : Lp (lp (fun _ : ι ↦ F) 2) 2 (volume : Measure E)),
      eLpNorm (Lp.fourierMultiplierCLM (lp (fun _ : ι ↦ F) 2) (mLp r) G) p volume ≤
        C * eLpNorm G p volume)
    (A B : ι → Lp F 2 (volume : Measure E)) (idx : ι → Fin M)
    (heq : ∀ j, A j = Lp.fourierMultiplierCLM F (mLp (idx j)) (B j)) :
    eLpNorm (fun x ↦ (∑' j, ‖A j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤
      (M * C : ℝ≥0) * eLpNorm (fun x ↦ (∑' j, ‖B j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  classical
  rw [eLpNorm_tsum_sq_eq_iSup I hImono hIcov A]
  refine iSup_le fun n ↦ ?_
  let sr (r : Fin M) : Finset ι := (I n).filter (fun j ↦ idx j = r)
  let eCLM (j : ι) : Lp F 2 (volume : Measure E) →L[ℂ]
      Lp (lp (fun _ : ι ↦ F) 2) 2 (volume : Measure E) :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ F) 2 j).compLpL 2 volume
  let Gr (r : Fin M) : Lp (lp (fun _ : ι ↦ F) 2) 2 (volume : Measure E) := ∑ j ∈ sr r, eCLM j (B j)
  have hsum_coe (r : Fin M) (X : ι → Lp F 2 (volume : Measure E)) :
      ((∑ j ∈ sr r, eCLM j (X j) : Lp (lp (fun _ : ι ↦ F) 2) 2 (volume : Measure E)) :
        E → lp (fun _ : ι ↦ F) 2) =ᵐ[volume] fun x ↦ ∑ j ∈ sr r, lp.single 2 j (X j x) := by
    filter_upwards [Lp.coeFn_fun_finsetSum (sr r) fun j ↦ eCLM j (X j),
      ae_all_iff.2 fun j : ι ↦ (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ F) 2 j).coeFn_compLpL
        (X j)] with x h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hTGr_eq (r : Fin M) : Lp.fourierMultiplierCLM (lp (fun _ : ι ↦ F) 2) (mLp r) (Gr r) =
      ∑ j ∈ sr r, eCLM j (A j) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [fourierMultiplierCLM_compLpL, heq j, (Finset.mem_filter.1 hj).2]
  have hpt : (fun x ↦ (∑ j ∈ I n, ‖A j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) ≤ᵐ[volume]
      fun x ↦ ∑ r : Fin M, ‖Lp.fourierMultiplierCLM (lp (fun _ : ι ↦ F) 2) (mLp r) (Gr r) x‖ₑ := by
    filter_upwards [ae_all_iff.2 fun r ↦ hTGr_eq r ▸ hsum_coe r A] with x hx
    have hsplit : ∑ j ∈ I n, ‖A j x‖ₑ ^ 2 = ∑ r : Fin M, ∑ j ∈ sr r, ‖A j x‖ₑ ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    change (∑ j ∈ I n, ‖A j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤ _
    rw [hsplit]
    exact (ennreal_sum_rpow_half_le_sum _ _).trans_eq <| Finset.sum_congr rfl fun r _ ↦ by
      rw [hx r, lp.enorm_sum_single]
  calc eLpNorm (fun x ↦ (∑ j ∈ I n, ‖A j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume
      ≤ eLpNorm (fun x ↦ ∑ r : Fin M,
          ‖Lp.fourierMultiplierCLM (lp (fun _ : ι ↦ F) 2) (mLp r) (Gr r) x‖ₑ) p volume :=
        eLpNorm_mono_eNorm_ae ((Finset.aemeasurable_fun_sum _ fun _ _ ↦
            (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
          (hpt.mono fun _ hx ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact hx)
    _ ≤ ∑ r : Fin M, eLpNorm (Lp.fourierMultiplierCLM (lp (fun _ : ι ↦ F) 2) (mLp r) (Gr r)) p
          volume := by
        rw [show (fun x ↦ ∑ r : Fin M,
            ‖Lp.fourierMultiplierCLM (lp (fun _ : ι ↦ F) 2) (mLp r) (Gr r) x‖ₑ) =
          ∑ r : Fin M, fun x ↦
            ‖Lp.fourierMultiplierCLM (lp (fun _ : ι ↦ F) 2) (mLp r) (Gr r) x‖ₑ by ext; simp]
        exact (eLpNorm_sum_le hp).trans_eq <| Finset.sum_congr rfl fun r _ ↦
          eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)
    _ ≤ ∑ _r : Fin M, (C : ℝ≥0∞) * eLpNorm (fun x ↦ (∑' j, ‖B j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
        Finset.sum_le_sum fun r _ ↦ (hm_bd r (Gr r)).trans <| mul_le_mul_right
          (eLpNorm_mono_eNorm_ae (Lp.aestronglyMeasurable _) <| (hsum_coe r B).mono fun x hx ↦ by
            rw [hx, lp.enorm_sum_single, eNorm_eq_self]
            exact ENNReal.rpow_le_rpow (sum_le_tsum _) (by norm_num)) _
    _ = ↑(M * C) * eLpNorm (fun x ↦ (∑' j, ‖B j x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end HilbertHelpers

end MihlinSquareFunction

/-! ### 2. Littlewood–Paley–Lizorkin Theorem (`F^s_{p, 2} ≃L[ℂ] H^{s, p}`) and Bessel Lifting -/

namespace TriebelLizorkinSpace

open TauCeti

section LittlewoodPaleyLizorkin

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def inhomBesselWeightSymNat (φ : ContDiffBump (0 : E)) (s : ℝ) (L j : ℕ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport_enlargedLittlewoodPaley L j).mul_left.mul_left.comp_left
    Complex.ofReal_zero : HasCompactSupport (fun ξ : E ↦
      (((2 : ℝ) ^ (-s * j) * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
        φ.enlargedLittlewoodPaley L j ξ) : ℝ) : ℂ))).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      (((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity).mul
        (φ.contDiff_enlargedLittlewoodPaley L j))))

private theorem inhomBesselWeightSymNat_apply (φ : ContDiffBump (0 : E)) (s : ℝ) (L j : ℕ)
    (ξ : E) :
    inhomBesselWeightSymNat φ s L j ξ =
      (((2 : ℝ) ^ (-s * j) * ((1 + ‖ξ‖ ^ 2) ^ (s / 2) *
        φ.enlargedLittlewoodPaley L j ξ) : ℝ) : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

private theorem exists_norm_iteratedFDeriv_inhomBesselWeightSymNat_le (φ : ContDiffBump (0 : E))
    (s : ℝ) (L : ℕ) :
    ∃ K₀ ≥ 0, ∀ k ≤ finrank ℝ E, ∀ (n : ℕ) (ξ : E),
      ‖iteratedFDeriv ℝ k (inhomBesselWeightSymNat φ s L n : E → ℂ) ξ‖ ≤
        K₀ / ((2 : ℝ) ^ n) ^ k := by
  obtain ⟨_, b, ha, hab⟩ := φ.exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley L
  choose B _ hB using fun k : ℕ ↦ φ.exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le L k
  obtain ⟨K₀, hK₀, hK⟩ := TauCeti.exists_norm_iteratedFDeriv_cutoff_smul_le
    (N := finrank ℝ E) (TauCeti.contDiff_ofReal_one_add_norm_sq_rpow (E := E) (s / 2))
    (fun i _ ↦ TauCeti.exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le s i)
    (b := b) ha B
  refine ⟨K₀, hK₀, fun k hk n ξ ↦ ?_⟩
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun y : E ↦
      φ.enlargedLittlewoodPaley L n y • (((1 + ‖y‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) :=
    (φ.contDiff_enlargedLittlewoodPaley L n).smul
      (TauCeti.contDiff_ofReal_one_add_norm_sq_rpow (s / 2))
  have hfun : (inhomBesselWeightSymNat φ s L n : E → ℂ) =
      fun y ↦ (((2 : ℝ) ^ (-s * n) : ℝ) : ℂ) •
        (φ.enlargedLittlewoodPaley L n y • (((1 + ‖y‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) := by
    ext y; simp only [inhomBesselWeightSymNat_apply, Complex.real_smul, smul_eq_mul]
    push_cast; ring
  rw [hfun, iteratedFDeriv_const_smul_apply' (hcd.contDiffAt.of_le (mod_cast le_top)),
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := hK ((2 : ℝ) ^ n) (φ.enlargedLittlewoodPaley L n) (by positivity)
    ((φ.contDiff_enlargedLittlewoodPaley L n).of_le (mod_cast le_top)) (hab n)
    (fun i _ y ↦ hB i n y) k hk ξ
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  have hpow : (2 : ℝ) ^ (-s * n) * ((2 : ℝ) ^ n) ^ s = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos,
      show -s * (n : ℝ) + (n : ℝ) * s = 0 by ring, Real.rpow_zero]
  calc _ = K₀ * ((2 : ℝ) ^ (-s * n) * ((2 : ℝ) ^ n) ^ s) / ((2 : ℝ) ^ n) ^ k := by ring
    _ = K₀ / ((2 : ℝ) ^ n) ^ k := by rw [hpow, mul_one]

private def inhomLPSym (φ : ContDiffBump (0 : E)) (n : ℕ) : 𝓢(E, ℂ) :=
  ((φ.hasCompactSupport_inhomogeneousLittlewoodPaley n).comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (φ.contDiff_inhomogeneousLittlewoodPaley n))

private theorem inhomLPSym_apply (φ : ContDiffBump (0 : E)) (n : ℕ) (ξ : E) :
    inhomLPSym φ n ξ = (φ.inhomogeneousLittlewoodPaley n ξ : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ ξ

variable [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private theorem inhomLPSym_ae (φ : ContDiffBump (0 : E)) (n : ℕ) :
    ((inhomLPSym φ n).toLp ∞ (volume : Measure E) : E → ℂ) =ᵐ[volume]
      fun ξ ↦ (φ.inhomogeneousLittlewoodPaley n ξ : ℂ) :=
  ((inhomLPSym φ n).coeFn_toLp ∞ volume).mono fun ξ hξ ↦ by
    rw [hξ, inhomLPSym_apply]

private theorem exists_inhomBessel_residue_mult [Nontrivial E] (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ (M : ℕ) (_ : 0 < M) (mLp : Fin M → Lp ℂ ∞ (volume : Measure E)) (C : ℝ≥0),
      (∀ (r : Fin M) (G : Lp (lp (fun _ : ℕ ↦ F) 2) 2 (volume : Measure E)),
        eLpNorm (Lp.fourierMultiplierCLM (lp (fun _ : ℕ ↦ F) 2) (mLp r) G) p volume ≤
          C * eLpNorm G p volume) ∧
      (∀ (r : Fin M) (n : ℕ), n % M = r →
        (mLp r • (inhomLPSym φ n).toLp ∞ volume : Lp ℂ ∞ (volume : Measure E)) =
          (inhomBesselWeightSymNat φ (-s) 1 n).toLp ∞ volume ∧
        (mLp r • (inhomBesselWeightSymNat φ s 1 n).toLp ∞ volume : Lp ℂ ∞ (volume : Measure E)) =
          (inhomLPSym φ n).toLp ∞ volume) := by
  obtain ⟨L₀, hL₀⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  set L : ℕ := max L₀ 1
  have hL : ∀ j k : ℕ, j + L ≤ k → ∀ ξ : E,
      φ.inhomogeneousLittlewoodPaley j ξ * φ.inhomogeneousLittlewoodPaley k ξ = 0 := fun j k hjk ↦
    hL₀ j k ((Nat.add_le_add_left (le_max_left _ _) j).trans hjk)
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  have hn₀' : φ.rOut < (2 : ℝ) ^ n₀ * φ.rIn := (div_lt_iff₀ φ.rIn_pos).1 hn₀
  let M : ℕ := 2 * L + n₀ + 3
  have hM : 0 < M := by omega
  obtain ⟨K₀, hK₀, hderiv_nat⟩ := exists_norm_iteratedFDeriv_inhomBesselWeightSymNat_le φ (-s) L
  let a : ℤ → 𝓢(E, ℂ) := fun j ↦ if 0 ≤ j then inhomBesselWeightSymNat φ (-s) L j.toNat else 0
  set R : ℝ := (2 : ℝ) ^ L * φ.rOut
  set rlo : ℝ := (2 : ℝ) ^ (-(L : ℤ) - 1) * φ.rIn
  have henl1 (n : ℕ) (ξ : E) :
      φ.enlargedLittlewoodPaley 1 n ξ = φ.inhomogeneousLittlewoodPaley n ξ := by
    simp [ContDiffBump.enlargedLittlewoodPaley_apply]
  have ha_hi (j : ℤ) (ξ : E) (hξ : ξ ∈ tsupport (a j : E → ℂ)) : ‖ξ‖ ≤ R * (2 : ℝ) ^ j := by
    by_cases hj : 0 ≤ j
    · have hsub : tsupport (a j : E → ℂ) ⊆ tsupport (φ.enlargedLittlewoodPaley L j.toNat) :=
        closure_mono fun y hy h0 ↦ hy (by
          simp [a, hj, inhomBesselWeightSymNat_apply, h0])
      have hle := mem_closedBall_zero_iff.1
        (φ.tsupport_enlargedLittlewoodPaley_subset L _ (hsub hξ))
      rw [show (2 : ℝ) ^ j = (2 : ℝ) ^ j.toNat by rw [← zpow_natCast, Int.toNat_of_nonneg hj]]
      rw [pow_add] at hle; simpa [R, mul_comm, mul_left_comm, mul_assoc] using hle
    · simp [a, hj] at hξ
  have ha_lo (j : ℤ) (hjL : (L : ℤ) + 1 ≤ j) (ξ : E) (hξ : ξ ∈ tsupport (a j : E → ℂ)) :
      rlo * (2 : ℝ) ^ j ≤ ‖ξ‖ := by
    by_cases hj : 0 ≤ j
    · by_contra hlt; push Not at hlt
      exact (notMem_tsupport_iff_eventuallyEq.2 (Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)) fun y hy ↦ by
          simp only [a, hj, ↓reduceIte, inhomBesselWeightSymNat_apply]
          suffices φ.enlargedLittlewoodPaley L j.toNat y = 0 by simp [this]
          rw [φ.enlargedLittlewoodPaley_apply]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hk' := Finset.mem_Ico.1 hk
          rw [φ.inhomogeneousLittlewoodPaley_of_ne_zero (by omega)]
          refine φ.littlewoodPaley_eq_zero_of_norm_le ((mem_ball_zero_iff.1 hy).le.trans ?_)
          rw [show rlo * (2 : ℝ) ^ j = (2 : ℝ) ^ (j - (L : ℤ) - 1) * φ.rIn by
            simp only [rlo]; rw [mul_right_comm, ← zpow_add₀ two_ne_zero]; congr 2; omega]
          exact mul_le_mul_of_nonneg_right
            (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le)) hξ
    · simp [a, hj] at hξ
  obtain ⟨mLp, C_MH, hm_ae, hm_bd⟩ := exists_mihlin_residue_lp (F := lp (fun _ : ℕ ↦ F) 2)
    hp1 hptop M a (mul_pos (zpow_pos two_pos _) φ.rIn_pos) (mul_pos (by positivity) φ.rOut_pos)
    ((L : ℤ) + 1) ha_hi ha_lo (fun j₁ j₂ hgap ↦ Set.disjoint_left.2 fun ξ h₁ h₂ ↦ by
      have hj₁ : 0 ≤ j₁ := by by_contra h; simp [a, h] at h₁
      linarith [ha_hi j₁ ξ h₁, ha_lo j₂ (by omega) ξ h₂, dyadic_disjoint_lt φ hn₀' hgap])
    fun k hk ↦ ⟨K₀, hK₀, fun j ξ ↦ by
      by_cases hj : 0 ≤ j
      · simp only [a, hj, ↓reduceIte]
        rw [show (2 : ℝ) ^ j = (2 : ℝ) ^ j.toNat by rw [← zpow_natCast, Int.toNat_of_nonneg hj]]
        exact hderiv_nat k hk j.toNat ξ
      · simp only [a, hj, ↓reduceIte]; change ‖iteratedFDeriv ℝ k (fun _ : E ↦ (0 : ℂ)) ξ‖ ≤ _
        cases k with
        | zero =>
            simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, pow_zero, div_one]
            exact hK₀
        | succ k =>
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, norm_zero]
            positivity⟩
  refine ⟨M, hM, mLp, C_MH, hm_bd, fun r n hrn ↦ lpSMul_pair_of_mul_eq (hm_ae r)
    (ρ := fun ξ ↦ (2 : ℝ) ^ (-s * n) * (1 + ‖ξ‖ ^ 2) ^ (s / 2))
    (fun ξ ↦ by
      simp only [inhomBesselWeightSymNat_apply, inhomLPSym_apply, henl1, ← Complex.ofReal_mul]
      congr 1; ring)
    (fun ξ ↦ by
      simp only [inhomBesselWeightSymNat_apply, inhomLPSym_apply, henl1, neg_neg,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1; rw [mul_inv, ← Real.rpow_neg zero_le_two, neg_mul, neg_neg,
        ← Real.rpow_neg (by positivity), neg_div]; ring)
    (fun _ _ ↦ by positivity) fun ξ ↦ ?_⟩
  rw [inhomLPSym_apply, ← tsum_mul_right]
  have hmod_n : (n : ℤ) % (M : ℤ) = (r : ℤ) := by omega
  rw [tsum_eq_single (n : ℤ) fun j hne ↦ by
    by_cases hj : j % (M : ℤ) = (r : ℤ)
    · simp only [hj, ↓reduceIte]
      by_cases hj0 : 0 ≤ j
      · simp only [a, hj0, ↓reduceIte, inhomBesselWeightSymNat_apply, ← Complex.ofReal_mul]
        suffices φ.enlargedLittlewoodPaley L j.toNat ξ * φ.inhomogeneousLittlewoodPaley n ξ = 0 by
          rw [Complex.ofReal_eq_zero, mul_assoc, mul_assoc, this, mul_zero, mul_zero]
        rw [φ.enlargedLittlewoodPaley_apply, Finset.sum_mul]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' := Finset.mem_Ico.1 hk
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := add_le_of_lt_of_emod_eq hlt (hj.trans hmod_n.symm); exact hL k n (by omega) ξ
        · have := add_le_of_lt_of_emod_eq hgt (hmod_n.trans hj.symm)
          rw [mul_comm]; exact hL n k (by omega) ξ
      · simp [a, hj0]
    · simp [hj]]
  simp only [hmod_n, ↓reduceIte, a, Int.natCast_nonneg, Int.toNat_natCast,
    inhomBesselWeightSymNat_apply, henl1, ← Complex.ofReal_mul]
  congr 1; rw [mul_assoc, mul_assoc, φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL]

private theorem exists_inhomBessel_square_bounds [Nontrivial E] (φ : ContDiffBump (0 : E))
    (s : ℝ) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ C₁ C₂ : ℝ≥0, ∀ f : Lp F 2 (volume : Measure E),
      eLpNorm (fun x ↦ (∑' j : ℕ,
        ‖Lp.fourierMultiplierCLM F ((inhomBesselWeightSymNat φ (-s) 1 j).toLp ∞ volume)
          f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume ≤ C₁ * eLpNorm f p volume ∧
      eLpNorm f p volume ≤ C₂ * eLpNorm (fun x ↦ (∑' j : ℕ,
        ‖Lp.fourierMultiplierCLM F ((inhomBesselWeightSymNat φ (-s) 1 j).toLp ∞ volume)
          f x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  obtain ⟨M₁, hM₁, m₁, Cm₁, hm₁_bd, hm₁_eq⟩ :=
    exists_inhomBessel_residue_mult (F := F) φ s hp1 hptop
  obtain ⟨M₂, hM₂, m₂, Cm₂, hm₂_bd, hm₂_eq⟩ :=
    exists_inhomBessel_residue_mult (F := F) φ (-s) hp1 hptop
  obtain ⟨C_LP, hC_LP⟩ :=
    TauCeti.exists_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow_le (V := E) (F := F) φ hp1 hptop
  obtain ⟨C_LP', hC_LP'⟩ :=
    TauCeti.exists_eLpNorm_le_mul_eLpNorm_tsum_enorm_fourierMultiplierCLM_sq_rpow (V := E) (F := F)
      φ hp1 hptop
  refine ⟨M₁ * Cm₁ * C_LP, C_LP' * (M₂ * Cm₂), fun f ↦ ⟨?_, ?_⟩⟩
  · have h1 := eLpNorm_square_le_of_mihlin_residue hp1.le (fun n ↦ Finset.range (n + 1))
      (fun _ _ h ↦ Finset.range_mono (by omega)) (fun j ↦ ⟨j, Finset.mem_range.2 (by omega)⟩)
      m₁ hm₁_bd
      (fun j ↦ Lp.fourierMultiplierCLM F ((inhomBesselWeightSymNat φ (-s) 1 j).toLp ∞ volume) f)
      (fun j ↦ Lp.fourierMultiplierCLM F ((inhomLPSym φ j).toLp ∞ volume) f)
      (fun j ↦ ⟨j % M₁, Nat.mod_lt j hM₁⟩) fun j ↦ by
        rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
          (hm₁_eq ⟨j % M₁, Nat.mod_lt j hM₁⟩ j rfl).1]
    exact (h1.trans (mul_le_mul_right (hC_LP _ (inhomLPSym_ae φ) f) _)).trans_eq
      (by push_cast; ring)
  · have h2 := eLpNorm_square_le_of_mihlin_residue hp1.le (fun n ↦ Finset.range (n + 1))
      (fun _ _ h ↦ Finset.range_mono (by omega)) (fun j ↦ ⟨j, Finset.mem_range.2 (by omega)⟩)
      m₂ hm₂_bd
      (fun j ↦ Lp.fourierMultiplierCLM F ((inhomLPSym φ j).toLp ∞ volume) f)
      (fun j ↦ Lp.fourierMultiplierCLM F ((inhomBesselWeightSymNat φ (-s) 1 j).toLp ∞ volume) f)
      (fun j ↦ ⟨j % M₂, Nat.mod_lt j hM₂⟩) fun j ↦ by
        rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
          (hm₂_eq ⟨j % M₂, Nat.mod_lt j hM₂⟩ j rfl).2]
    exact ((hC_LP' _ (inhomLPSym_ae φ) f).trans (mul_le_mul_right h2 _)).trans_eq
      (by push_cast; ring)

private def schwartzToTriebelTwoLM (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hptop : p ≠ ∞) :
    𝓢(E, F) →ₗ[ℂ] TriebelLizorkinSpace F φ s p 2 :=
  have _ : Fact (1 ≤ min p 2) := ⟨le_min Fact.out one_le_two⟩
  (TauCeti.BesovSpace.toTriebelLizorkinOfMinCLM (F := F) (φ := φ) (s := s) (p := p) (q := 2)
    hptop ∘L
    SchwartzMap.toBesovSpaceCLM F φ s p (min p 2) ∘L
    SchwartzMap.fourierMultiplierCLM F
      (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ))).toLinearMap

private theorem norm_schwartzToTriebelTwoLM_bounds [Nontrivial E] (φ : ContDiffBump (0 : E))
    (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ g : 𝓢(E, F),
        ‖schwartzToTriebelTwoLM φ s p hptop g‖ ≤ C₁ * ‖g.toLp p volume‖ ∧
        ‖g.toLp p volume‖ ≤ C₂ * ‖schwartzToTriebelTwoLM φ s p hptop g‖ := by
  obtain ⟨C₁, C₂, hC⟩ := exists_inhomBessel_square_bounds (E := E) (F := F) φ s hp1 hptop
  refine ⟨C₁, C₂, C₁.coe_nonneg, C₂.coe_nonneg, fun g ↦ ?_⟩
  let u := schwartzToTriebelTwoLM φ s p hptop g
  set Jneg : 𝓢(E, F) := SchwartzMap.fourierMultiplierCLM F
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)) g
  have hwb_ae (j : ℕ) : (u.weightedBlocks j : E → F) =ᵐ[volume]
      Lp.fourierMultiplierCLM F ((inhomBesselWeightSymNat φ (-s) 1 j).toLp ∞ volume)
        (g.toLp 2 volume) := by
    set Mj : 𝓢(E, F) := SchwartzMap.fourierMultiplierCLM F
      (inhomBesselWeightSymNat φ (-s) 1 j : E → ℂ) g
    have hwb_eq : u.weightedBlocks j = Mj.toLp p volume := lp_eq_of_distr_eq <| by
      rw [u.coe_weightedBlocks_apply j,
        show u.toDistr = (Jneg : 𝓢'(E, F)) by simp [u, schwartzToTriebelTwoLM, Jneg],
        Lp.toTemperedDistribution_toLp_eq, littlewoodPaleyBlock_apply,
        fourierMultiplierCLM_toTemperedDistributionCLM_eq
          (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) Jneg, ← map_smul]
      congr 1; dsimp only [Mj, Jneg]
      rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) (by fun_prop),
        ← smul_apply, ← SchwartzMap.fourierMultiplierCLM_smul
          ((φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j).mul (by fun_prop))]
      congr 2; ext ξ
      have henl : φ.enlargedLittlewoodPaley 1 j ξ = φ.inhomogeneousLittlewoodPaley j ξ := by
        simp [ContDiffBump.enlargedLittlewoodPaley_apply]
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, inhomBesselWeightSymNat_apply,
        henl, neg_neg, Complex.ofReal_mul]; ring
    have hMj2 : Lp.fourierMultiplierCLM F ((inhomBesselWeightSymNat φ (-s) 1 j).toLp ∞ volume)
        (g.toLp 2 volume) = Mj.toLp 2 volume :=
      SchwartzMap.toLp_fourierMultiplierCLM_eq
        (inhomBesselWeightSymNat φ (-s) 1 j).hasTemperateGrowth
        ((inhomBesselWeightSymNat φ (-s) 1 j).memLp ∞ volume) g
    rw [hwb_eq, hMj2]; exact (Mj.coeFn_toLp p volume).trans (Mj.coeFn_toLp 2 volume).symm
  have hS_ae : triebelMixedSeq 2 u.weightedBlocks =ᵐ[volume] fun x ↦
      (∑' j : ℕ, ‖Lp.fourierMultiplierCLM F ((inhomBesselWeightSymNat φ (-s) 1 j).toLp ∞ volume)
        (g.toLp 2 volume) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
    filter_upwards [ae_all_iff.2 hwb_ae] with x hx
    rw [triebelMixedSeq_of_ne (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
    exact congrArg (· ^ (2⁻¹ : ℝ)) (tsum_congr fun j ↦ by rw [hx j])
  obtain ⟨h1, h2⟩ := hC (g.toLp 2 volume)
  rw [← eLpNorm_congr_ae hS_ae,
    eLpNorm_congr_ae ((g.coeFn_toLp 2 volume).trans (g.coeFn_toLp p volume).symm)] at h1 h2
  exact ⟨(ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (Lp.eLpNorm_lt_top _).ne) h1).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl),
    (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      u.eLpNorm_lt_top.ne) h2).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl)⟩

private def besselToTriebelCLM (φ : ContDiffBump (0 : E)) (s : ℝ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hptop : p ≠ ∞) :
    H^{s, p}(E, F) →L[ℂ] TriebelLizorkinSpace F φ s p 2 :=
  ((schwartzToTriebelTwoLM φ s p hptop).extendOfNorm
    (SchwartzMap.toLpCLM ℂ F p volume).toLinearMap).comp
    (BesselPotentialSpace.toLpₗᵢ E F s p).toLinearIsometry.toContinuousLinearMap

private theorem besselToTriebelCLM_apply (φ : ContDiffBump (0 : E)) (s : ℝ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hptop : p ≠ ∞) (v : H^{s, p}(E, F)) :
    besselToTriebelCLM φ s hptop v =
      (schwartzToTriebelTwoLM φ s p hptop).extendOfNorm
        (SchwartzMap.toLpCLM ℂ F p volume).toLinearMap v.toLp := by
  simp only [besselToTriebelCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
    BesselPotentialSpace.toLpₗᵢ_apply]

private theorem toDistr_besselToTriebelCLM [Nontrivial E] (φ : ContDiffBump (0 : E)) (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) (v : H^{s, p}(E, F)) :
    (besselToTriebelCLM φ s hptop v).toDistr = v.toDistr := by
  obtain ⟨C₁, _, _, _, hC⟩ := norm_schwartzToTriebelTwoLM_bounds (F := F) φ s hp1 hptop
  let e : 𝓢(E, F) →ₗ[ℂ] Lp F p (volume : Measure E) :=
    (SchwartzMap.toLpCLM ℂ F p volume).toLinearMap
  have he_dense : DenseRange e := denseRange_toLpCLM_complex (E := E) (F := F) hptop
  have he_norm : ∃ C, ∀ h : 𝓢(E, F), ‖schwartzToTriebelTwoLM φ s p hptop h‖ ≤ C * ‖e h‖ :=
    ⟨C₁, fun h ↦ by simpa only [e, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply] using
      (hC h).1⟩
  let Φ : Lp F p (volume : Measure E) →L[ℂ] TriebelLizorkinSpace F φ s p 2 :=
    (schwartzToTriebelTwoLM (F := F) φ s p hptop).extendOfNorm e
  have hΦ_eq := congrFun (he_dense.equalizer
    ((toDistrCLM F φ s p 2).continuous.comp Φ.continuous)
    ((besselPotential E F (-s)).continuous.comp
      (Lp.toTemperedDistributionCLM F volume p).continuous) (funext fun g ↦ by
    have hext : Φ (e g) = schwartzToTriebelTwoLM φ s p hptop g :=
      LinearMap.extendOfNorm_eq he_dense he_norm g
    simp only [Function.comp_apply, toDistrCLM_apply, Lp.toTemperedDistributionCLM_apply]
    rw [hext]
    simp only [schwartzToTriebelTwoLM, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      TauCeti.BesovSpace.toDistr_toTriebelLizorkinOfMinCLM, SchwartzMap.toDistr_toBesovSpaceCLM,
      e, SchwartzMap.toLpCLM_apply, Lp.toTemperedDistribution_toLp_eq]
    have hb := (SchwartzMap.toBesselPotentialSpaceCLM (-s) p g).bessel_toDistr_eq_toLp
    rw [SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      SchwartzMap.toLp_toBesselPotentialSpaceCLM, Lp.toTemperedDistribution_toLp_eq] at hb
    exact hb.symm)) v.toLp
  rw [besselToTriebelCLM_apply]
  have hv : besselPotential E F (-s) (v.toLp : 𝓢'(E, F)) = v.toDistr := by
    rw [← v.bessel_toDistr_eq_toLp, besselPotential_besselPotential_apply, add_neg_cancel,
      besselPotential_zero, ContinuousLinearMap.id_apply]
  simpa only [Function.comp_apply, toDistrCLM_apply, Lp.toTemperedDistributionCLM_apply,
    hv, Φ, e] using hΦ_eq

private theorem exists_norm_le_besselToTriebelCLM [Nontrivial E] (φ : ContDiffBump (0 : E))
    (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ v : H^{s, p}(E, F), ‖v‖ ≤ C₂ * ‖besselToTriebelCLM φ s hptop v‖ := by
  obtain ⟨C₁, C₂, _, hC₂, hC⟩ := norm_schwartzToTriebelTwoLM_bounds (F := F) φ s hp1 hptop
  let e : 𝓢(E, F) →ₗ[ℂ] Lp F p (volume : Measure E) :=
    (SchwartzMap.toLpCLM ℂ F p volume).toLinearMap
  have he_dense : DenseRange e := denseRange_toLpCLM_complex (E := E) (F := F) hptop
  have he_norm : ∃ C, ∀ h : 𝓢(E, F), ‖schwartzToTriebelTwoLM φ s p hptop h‖ ≤ C * ‖e h‖ :=
    ⟨C₁, fun h ↦ by simpa only [e, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply] using
      (hC h).1⟩
  let Φ : Lp F p (volume : Measure E) →L[ℂ] TriebelLizorkinSpace F φ s p 2 :=
    (schwartzToTriebelTwoLM (F := F) φ s p hptop).extendOfNorm e
  refine ⟨C₂, hC₂, fun v ↦ ?_⟩
  rw [← BesselPotentialSpace.norm_toLp_eq v, besselToTriebelCLM_apply]
  change ‖v.toLp‖ ≤ C₂ * ‖Φ v.toLp‖
  refine DenseRange.induction_on he_dense
    v.toLp (isClosed_le continuous_norm (continuous_const.mul (continuous_norm.comp Φ.continuous)))
    fun g ↦ ?_
  have hext : Φ (e g) = schwartzToTriebelTwoLM φ s p hptop g :=
    LinearMap.extendOfNorm_eq he_dense he_norm g
  rw [hext]
  simpa only [e, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply] using (hC g).2

private theorem tendsto_eLpNorm_triebelTail {φ : ContDiffBump (0 : E)} {s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) (u : TriebelLizorkinSpace F φ s p 2) :
    Tendsto (fun M : ℕ ↦ eLpNorm (fun x ↦
      (∑' j : ℕ, ‖u.weightedBlocks (j + M) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  set tail : ℕ → E → ℝ≥0∞ := fun M x ↦
    (∑' j : ℕ, ‖u.weightedBlocks (j + M) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have htail_meas (M : ℕ) : AEMeasurable (tail M) :=
    (AEMeasurable.tsum fun _ ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
  have htail_le (M : ℕ) (x : E) : tail M x ≤ triebelMixedSeq 2 u.weightedBlocks x := by
    rw [triebelMixedSeq_of_ne (by norm_num) ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
    exact ENNReal.rpow_le_rpow (tsum_comp_le_tsum_of_injective (add_left_injective M)
      (fun j ↦ ‖u.weightedBlocks j x‖ₑ ^ 2)) (by norm_num)
  have hdom_fin : ∫⁻ x, (triebelMixedSeq 2 u.weightedBlocks x) ^ p.toReal ≠ ∞ := by
    have h := u.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (aemeasurable_triebelMixedSeq 2 _).aestronglyMeasurable] at h
    have h2 := ENNReal.rpow_lt_top_of_nonneg hpr.le h.ne
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at h2
    simpa only [eNorm_eq_self] using h2.ne
  have hae_zero : ∀ᵐ x ∂(volume : Measure E),
      Tendsto (fun M ↦ (tail M x) ^ p.toReal) atTop (𝓝 0) := by
    filter_upwards [ae_lt_top' ((aemeasurable_triebelMixedSeq 2 _).pow_const p.toReal) hdom_fin]
      with x hx
    have hsum_fin : (∑' j : ℕ, ‖u.weightedBlocks j x‖ₑ ^ 2) ≠ ∞ := fun htop ↦ hx.ne <| by
      rw [triebelMixedSeq_of_ne (by norm_num) ENNReal.ofNat_ne_top]
      simp [htop, ENNReal.top_rpow_of_pos hpr]
    have htail_enn : Tendsto (fun M ↦ ∑' j : ℕ, ‖u.weightedBlocks (j + M) x‖ₑ ^ 2) atTop (𝓝 0) := by
      have hsub (M : ℕ) : (∑' j : ℕ, ‖u.weightedBlocks (j + M) x‖ₑ ^ 2) =
          (∑' j : ℕ, ‖u.weightedBlocks j x‖ₑ ^ 2) -
            ∑ j ∈ Finset.range M, ‖u.weightedBlocks j x‖ₑ ^ 2 :=
        ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top hsum_fin (sum_le_tsum (Finset.range M)))
          ((add_comm _ _).trans (ennreal_tsum_split (fun j ↦ ‖u.weightedBlocks j x‖ₑ ^ 2) M).symm)
      simp_rw [hsub]
      have hlim := ENNReal.Tendsto.sub (tendsto_const_nhds (x := ∑' j : ℕ,
        ‖u.weightedBlocks j x‖ₑ ^ 2))
        (CompleteLattice.summable (f := fun j ↦ ‖u.weightedBlocks j x‖ₑ ^ 2)).hasSum.tendsto_sum_nat
        (Or.inl hsum_fin)
      rwa [tsub_self] at hlim
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
      ENNReal.zero_rpow_of_pos hpr] using (htail_enn.ennrpow_const (2⁻¹ : ℝ)).ennrpow_const p.toReal
  have hlint : Tendsto (fun M ↦ ∫⁻ x, (tail M x) ^ p.toReal) atTop (𝓝 0) := by
    simpa only [lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence'
      (F := fun M x ↦ (tail M x) ^ p.toReal) (f := fun _ ↦ 0)
      (fun x ↦ (triebelMixedSeq 2 u.weightedBlocks x) ^ p.toReal)
      (Eventually.of_forall fun M ↦ (htail_meas M).pow_const p.toReal)
      (Eventually.of_forall fun M ↦ Eventually.of_forall fun x ↦
        ENNReal.rpow_le_rpow (htail_le M x) hpr.le) hdom_fin hae_zero
  refine Tendsto.congr (fun M ↦ ?_) (by
    simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.2 hpr)] using
      hlint.ennrpow_const (1 / p.toReal))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (htail_meas M).aestronglyMeasurable]
  simp only [eNorm_eq_self]

private theorem surjective_besselToTriebelCLM [Nontrivial E] (φ : ContDiffBump (0 : E))
    (s : ℝ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    Function.Surjective (besselToTriebelCLM (E := E) (F := F) (p := p) φ s hptop) := by
  obtain ⟨C₂, _, hlow⟩ := exists_norm_le_besselToTriebelCLM (F := F) φ s hp1 hptop
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_compL_eq_zero (F := F) φ φ
  obtain ⟨CS, _, hCS⟩ := exists_homLowFreqCutoff_eq_and_norm_le (E := E) (F := F) φ
  obtain ⟨_, -, hJ⟩ := exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ s
  intro u
  choose hk hhk _ using fun k : ℕ ↦ hJ (p := p) k u.toDistr (u.block k) (coe_block u k).symm
  let v : ℕ → H^{s, p}(E, F) := fun N ↦
    BesselPotentialSpace.ofLp s (∑ k ∈ Finset.range (N + 1), hk k)
  have hΨ_distr (N : ℕ) : (besselToTriebelCLM φ s hptop (v N)).toDistr =
      ∑ k ∈ Finset.range (N + 1), littlewoodPaleyBlock F φ k u.toDistr := by
    rw [toDistr_besselToTriebelCLM φ s hp1 hptop (v N)]
    simp only [v, BesselPotentialSpace.toDistr_ofLp, Lp.toTemperedDistribution_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hhk k, besselPotential_besselPotential_apply, add_neg_cancel, besselPotential_zero,
      ContinuousLinearMap.id_apply]
  have hΨ_low (N : ℕ) : (besselToTriebelCLM φ s hptop (v N)).toDistr =
      homLowFreqCutoff F φ N u.toDistr := by
    rw [hΨ_distr N, homLowFreqCutoff_apply]
    simp_rw [littlewoodPaleyBlock_apply, ← sum_apply, ← fourierMultiplierCLM_sum F fun k _ ↦
      φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley k]
    congr 2; ext ξ
    rw [← Complex.ofReal_sum, φ.sum_inhomogeneousLittlewoodPaley_range, zpow_natCast]
  let e : ℕ → TriebelLizorkinSpace F φ s p 2 := fun N ↦ besselToTriebelCLM φ s hptop (v N) - u
  have he_zero_lo (N j : ℕ) (hN : j + L ≤ N) : (e N).weightedBlocks j = 0 := by
    rw [weightedBlocks_eq_smul_block]
    suffices (e N).block j = 0 by rw [this, smul_zero]
    refine lp_eq_of_distr_eq ?_
    simp only [e, Lp.toTemperedDistribution_zero, coe_block, toDistr_sub, hΨ_distr N, map_sub,
      map_sum, sub_eq_zero]
    refine (tendsto_nhds_unique (((littlewoodPaleyBlock F φ j).continuous.tendsto u.toDistr).comp
      (tendsto_sum_littlewoodPaleyBlock φ u.toDistr)) (tendsto_const_nhds.congr' ?_)).symm
    filter_upwards [eventually_ge_atTop (N + 1)] with M hM
    simp only [Function.comp_apply, map_sum]
    exact Finset.sum_subset (Finset.range_mono hM) fun k _ hkN ↦
      congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr)
        (hL j k (by have := Finset.mem_range.not.1 hkN; omega)).1
  have he_neg_hi (N j : ℕ) (hN : N + 1 + L ≤ j) :
      (e N).weightedBlocks j = -u.weightedBlocks j := lp_eq_of_distr_eq <| by
    simp only [e, Lp.toTemperedDistribution_neg,
      (besselToTriebelCLM φ s hptop (v N) - u).coe_weightedBlocks_apply j,
      u.coe_weightedBlocks_apply j, toDistr_sub, hΨ_distr N, map_sub, map_sum]
    have h0 : ∑ k ∈ Finset.range (N + 1),
        littlewoodPaleyBlock F φ j (littlewoodPaleyBlock F φ k u.toDistr) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ congrArg (fun T : 𝓢'(E, F) →L[ℂ] 𝓢'(E, F) ↦ T u.toDistr)
        (hL k j (by have := Finset.mem_range.1 hk; omega)).2
    rw [h0, zero_sub, smul_neg]
  have he_mid_norm (N j : ℕ) : ‖(e N).weightedBlocks j‖ₑ ≤
      ENNReal.ofReal (CS + 1) * ‖u.weightedBlocks j‖ₑ := by
    obtain ⟨g, hg, hgn⟩ := hCS (p := p) (N : ℤ) (u.block j)
    have htg_low : (fun ξ : E ↦ (φ (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
      (((φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero (N : ℤ) two_ne_zero))).comp_left
        Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp
          (φ.contDiff.comp (contDiff_const_smul _)))).hasTemperateGrowth
    have hblk : (besselToTriebelCLM φ s hptop (v N)).block j = g := lp_eq_of_distr_eq <| by
      rw [coe_block, hΨ_low N, ← hg, coe_block u j, littlewoodPaleyBlock_apply,
        littlewoodPaleyBlock_apply, homLowFreqCutoff_apply, homLowFreqCutoff_apply,
        fourierMultiplierCLM_fourierMultiplierCLM_apply htg_low
          (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j),
        fourierMultiplierCLM_fourierMultiplierCLM_apply
          (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) htg_low, mul_comm]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [weightedBlocks_sub, Pi.sub_apply, weightedBlocks_eq_smul_block,
      weightedBlocks_eq_smul_block, ← smul_sub, norm_smul, norm_smul, hblk]
    nlinarith [norm_sub_le g (u.block j), norm_nonneg (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)]
  set tail : ℕ → E → ℝ≥0∞ := fun M x ↦
    (∑' j : ℕ, ‖u.weightedBlocks (j + M) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
  have he_le (N : ℕ) : eLpNorm (triebelMixedSeq 2 (e N).weightedBlocks) p volume ≤
      ((2 * L + 1) * ENNReal.ofReal (CS + 1) + 1) * eLpNorm (tail (N - L)) p volume := by
    have hae_lo (j : ℕ) : ∀ᵐ x ∂(volume : Measure E), j + L ≤ N → (e N).weightedBlocks j x = 0 :=
      if h : j + L ≤ N then (he_zero_lo N j h ▸ Lp.coeFn_zero F p volume).mono fun _ hx _ ↦ hx
      else Eventually.of_forall fun _ h' ↦ absurd h' h
    have hae_hi (j : ℕ) : ∀ᵐ x ∂(volume : Measure E), N + 1 + L ≤ j →
        (e N).weightedBlocks j x = -(u.weightedBlocks j x) :=
      if h : N + 1 + L ≤ j then (he_neg_hi N j h ▸ Lp.coeFn_neg _).mono fun _ hx _ ↦ hx
      else Eventually.of_forall fun _ h' ↦ absurd h' h
    set W := Finset.Ico (N - L) (N + 1 + L)
    have hpt : triebelMixedSeq 2 (e N).weightedBlocks ≤ᵐ[volume]
        fun x ↦ (∑ j ∈ W, ‖(e N).weightedBlocks j x‖ₑ) + tail (N - L) x := by
      filter_upwards [ae_all_iff.2 hae_lo, ae_all_iff.2 hae_hi] with x hxlo hxhi
      rw [triebelMixedSeq_of_ne (by norm_num) ENNReal.ofNat_ne_top]
      simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
      rw [ennreal_tsum_split (fun j ↦ ‖(e N).weightedBlocks j x‖ₑ ^ 2) (N + 1 + L)]
      refine (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans (add_le_add ?_ ?_)
      · rw [(Finset.sum_subset (s₁ := W) (fun j hj ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
          fun j hj hnot ↦ by
            have hj' := Finset.mem_range.1 hj
            simp only [W, Finset.mem_Ico, not_and_or, not_le, not_lt] at hnot
            rcases hnot with h1 | h2
            · rw [hxlo j (by omega)]; simp
            · omega).symm]
        exact (ennreal_sum_rpow_half_le_sum _ _).trans_eq <| Finset.sum_congr rfl fun j _ ↦ by
          rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
      · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        have hterm (k : ℕ) : ‖(e N).weightedBlocks (k + (N + 1 + L)) x‖ₑ ^ 2 =
            ‖u.weightedBlocks ((k + (N + 1 + L - (N - L))) + (N - L)) x‖ₑ ^ 2 := by
          rw [hxhi _ (Nat.le_add_left _ _), eNorm_neg,
            show k + (N + 1 + L - (N - L)) + (N - L) = k + (N + 1 + L) by omega]
        simp_rw [hterm]
        exact tsum_comp_le_tsum_of_injective (add_left_injective _)
          (fun k ↦ ‖u.weightedBlocks (k + (N - L)) x‖ₑ ^ 2)
    have hmid_le (j : ℕ) (hj : j ∈ W) :
        ‖(e N).weightedBlocks j‖ₑ ≤ ENNReal.ofReal (CS + 1) * eLpNorm (tail (N - L)) p volume := by
      refine (he_mid_norm N j).trans (mul_le_mul_right ?_ _)
      rw [Lp.eNorm_def]
      refine eLpNorm_mono_eNorm (Lp.aestronglyMeasurable _) fun x ↦ ?_
      rw [eNorm_eq_self]
      calc ‖u.weightedBlocks j x‖ₑ
          = (‖u.weightedBlocks ((j - (N - L)) + (N - L)) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
            rw [Nat.sub_add_cancel (Finset.mem_Ico.1 hj).1, ← ENNReal.rpow_two, ← ENNReal.rpow_mul,
              mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
        _ ≤ tail (N - L) x := ENNReal.rpow_le_rpow
            (le_tsum (fun k ↦ ‖u.weightedBlocks (k + (N - L)) x‖ₑ ^ 2) (j - (N - L))) (by norm_num)
    calc eLpNorm (triebelMixedSeq 2 (e N).weightedBlocks) p volume
        ≤ (∑ j ∈ W, eLpNorm (fun x ↦ ‖(e N).weightedBlocks j x‖ₑ) p volume) +
            eLpNorm (tail (N - L)) p volume :=
          (eLpNorm_mono_eNorm_ae (aemeasurable_triebelMixedSeq 2 _).aestronglyMeasurable
            (hpt.mono fun _ hx ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact hx)).trans <|
          (eLpNorm_add_le Fact.out).trans (add_le_add (by
            rw [show (fun x ↦ ∑ j ∈ W, ‖(e N).weightedBlocks j x‖ₑ) =
              ∑ j ∈ W, fun x ↦ ‖(e N).weightedBlocks j x‖ₑ by ext x; simp]
            exact eLpNorm_sum_le Fact.out) le_rfl)
      _ ≤ (∑ _j ∈ W, ENNReal.ofReal (CS + 1) * eLpNorm (tail (N - L)) p volume) +
            eLpNorm (tail (N - L)) p volume :=
          add_le_add (Finset.sum_le_sum fun j hj ↦ by
            rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable _), ← Lp.eNorm_def]; exact hmid_le j hj)
            le_rfl
      _ ≤ ((2 * L + 1) * ENNReal.ofReal (CS + 1) + 1) * eLpNorm (tail (N - L)) p volume := by
          rw [Finset.sum_const, nsmul_eq_mul, add_mul, one_mul, ← mul_assoc]; gcongr
          exact_mod_cast (by rw [Nat.card_Ico]; omega : W.card ≤ 2 * L + 1)
  have he_tendsto : Tendsto (fun N ↦ besselToTriebelCLM φ s hptop (v N)) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hshift : Tendsto (fun N ↦ N - L) atTop atTop :=
      tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + L, fun N hN ↦ by omega⟩
    have htop := ENNReal.Tendsto.const_mul ((tendsto_eLpNorm_triebelTail hp1 hptop u).comp hshift)
      (Or.inr (by finiteness : ((2 * L + 1) * ENNReal.ofReal (CS + 1) + 1 : ℝ≥0∞) ≠ ∞))
    rw [mul_zero] at htop
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← TriebelLizorkinSpace.norm_def, e] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ ↦ zero_le) he_le)
  have hv_cauchy : CauchySeq v := Metric.cauchySeq_iff.2 fun ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 he_tendsto.cauchySeq (ε / (C₂ + 1))
      (div_pos hε (by positivity))
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖v m - v n‖ ≤ C₂ * ‖besselToTriebelCLM φ s hptop (v m - v n)‖ := hlow (v m - v n)
      _ ≤ (C₂ + 1) * dist (besselToTriebelCLM φ s hptop (v m))
            (besselToTriebelCLM φ s hptop (v n)) := by
          rw [map_sub, ← dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (C₂ + 1) * (ε / (C₂ + 1)) := mul_lt_mul_of_pos_left (hN₀ m hm n hn) (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨v₀, hv₀⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  exact ⟨v₀, tendsto_nhds_unique
    (((besselToTriebelCLM φ s hptop).continuous.tendsto v₀).comp hv₀) he_tendsto⟩

variable (F) in
/-- **Littlewood–Paley–Lizorkin theorem (`F^s_{p, 2}(E; F) ≃L[ℂ] H^{s, p}(E; F)`):**
for `[Nontrivial E]`, `1 < p < ∞`, `s : ℝ`, and complex Hilbert `F`, `F^s_{p, 2}(E; F)` is
topologically `ℂ`-linearly isomorphic to `H^{s, p}(E, F)`, preserving tempered distributions. -/
def equivBesselPotentialSpace [Nontrivial E] (φ : ContDiffBump (0 : E)) (s : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    TriebelLizorkinSpace F φ s p 2 ≃L[ℂ] H^{s, p}(E, F) :=
  let Ψ := besselToTriebelCLM (E := E) (F := F) (p := p) φ s hptop
  have hinj : Function.Injective Ψ := fun _ _ h ↦ BesselPotentialSpace.ext <| by
    simpa only [Ψ, toDistr_besselToTriebelCLM φ s hp1 hptop] using congrArg toDistr h
  let e :=
    LinearEquiv.ofBijective Ψ.toLinearMap ⟨hinj, surjective_besselToTriebelCLM φ s hp1 hptop⟩
  let h := exists_norm_le_besselToTriebelCLM (E := E) (F := F) (p := p) φ s hp1 hptop
  (ContinuousLinearEquiv.equivOfInverse Ψ
    (e.symm.mkContinuous h.choose fun u ↦ by
      have hu := h.choose_spec.2 (e.symm u)
      rwa [show Ψ (e.symm u) = u from e.apply_symm_apply u] at hu)
    e.left_inv e.right_inv).symm

/-- The inverse of `equivBesselPotentialSpace` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_equivBesselPotentialSpace_symm [Nontrivial E] {φ : ContDiffBump (0 : E)} {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) (v : H^{s, p}(E, F)) :
    ((equivBesselPotentialSpace F φ s p hp1 hptop).symm v).toDistr = v.toDistr :=
  toDistr_besselToTriebelCLM φ s hp1 hptop v

/-- `equivBesselPotentialSpace` preserves the underlying tempered distribution. -/
@[simp, grind =]
theorem toDistr_equivBesselPotentialSpace [Nontrivial E] {φ : ContDiffBump (0 : E)} {s : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞)
    (u : TriebelLizorkinSpace F φ s p 2) :
    (equivBesselPotentialSpace F φ s p hp1 hptop u).toDistr = u.toDistr := by
  have h := congrArg toDistr ((equivBesselPotentialSpace F φ s p hp1 hptop).symm_apply_apply u)
  rwa [toDistr_equivBesselPotentialSpace_symm] at h

variable (F) in
/-- **Zero-order Littlewood–Paley identification (`F^0_{p, 2}(E; F) ≃L[ℂ] L^p(E; F)`):**
for `[Nontrivial E]`, `1 < p < ∞`, and complex Hilbert `F`. -/
def equivLpZero [Nontrivial E] (φ : ContDiffBump (0 : E)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hptop : p ≠ ∞) :
    TriebelLizorkinSpace F φ 0 p 2 ≃L[ℂ] Lp F p (volume : Measure E) :=
  (equivBesselPotentialSpace F φ 0 p hp1 hptop).trans
    (BesselPotentialSpace.toLpₗᵢ E F 0 p).toContinuousLinearEquiv

/-- Definitional factorization of `equivLpZero`. -/
theorem equivLpZero_def [Nontrivial E] {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hptop : p ≠ ∞) :
    equivLpZero F φ p hp1 hptop =
      (equivBesselPotentialSpace F φ 0 p hp1 hptop).trans
        (BesselPotentialSpace.toLpₗᵢ E F 0 p).toContinuousLinearEquiv := by rfl

/-- `equivLpZero` preserves underlying tempered distributions. -/
@[simp, grind =]
theorem toTemperedDistribution_equivLpZero [Nontrivial E] {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) (u : TriebelLizorkinSpace F φ 0 p 2) :
    (equivLpZero F φ p hp1 hptop u : 𝓢'(E, F)) = u.toDistr := by
  simp only [equivLpZero, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply]
  have h := (equivBesselPotentialSpace F φ 0 p hp1 hptop u).bessel_toDistr_eq_toLp
  rw [besselPotential_zero, ContinuousLinearMap.id_apply, toDistr_equivBesselPotentialSpace] at h
  exact h.symm

/-- The inverse of `equivLpZero` preserves underlying tempered distributions. -/
@[simp, grind =]
theorem toDistr_equivLpZero_symm [Nontrivial E] {φ : ContDiffBump (0 : E)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) (f : Lp F p (volume : Measure E)) :
    ((equivLpZero F φ p hp1 hptop).symm f).toDistr = (f : 𝓢'(E, F)) := by
  simp only [equivLpZero, ContinuousLinearEquiv.symm_trans_apply,
    toDistr_equivBesselPotentialSpace_symm]
  exact BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply f

variable (F) in
/-- **Bessel-potential lifting isomorphism on `F^s_{p, 2}`** (`1 < p < ∞`, `[Nontrivial E]`,
complex Hilbert `F`): `J^t` induces `F^s_{p, 2}(E; F) ≃L[ℂ] F^{s - t}_{p, 2}(E; F)`. -/
def besselPotentialTwoEquiv [Nontrivial E] (φ : ContDiffBump (0 : E)) (s t : ℝ) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    TriebelLizorkinSpace F φ s p 2 ≃L[ℂ] TriebelLizorkinSpace F φ (s - t) p 2 :=
  (equivBesselPotentialSpace F φ s p hp1 hptop).trans
    (((BesselPotentialSpace.toLpₗᵢ E F s p).trans
      (BesselPotentialSpace.toLpₗᵢ E F (s - t) p).symm).toContinuousLinearEquiv.trans
      (equivBesselPotentialSpace F φ (s - t) p hp1 hptop).symm)

/-- Definitional factorization of `besselPotentialTwoEquiv`. -/
theorem besselPotentialTwoEquiv_def [Nontrivial E] {φ : ContDiffBump (0 : E)} (s t : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞) :
    besselPotentialTwoEquiv F φ s t hp1 hptop =
      (equivBesselPotentialSpace F φ s p hp1 hptop).trans
        (((BesselPotentialSpace.toLpₗᵢ E F s p).trans
          (BesselPotentialSpace.toLpₗᵢ E F (s - t) p).symm).toContinuousLinearEquiv.trans
          (equivBesselPotentialSpace F φ (s - t) p hp1 hptop).symm) := by rfl

/-- On underlying tempered distributions, `besselPotentialTwoEquiv` acts by `J^t`. -/
@[simp, grind =]
theorem toDistr_besselPotentialTwoEquiv [Nontrivial E] {φ : ContDiffBump (0 : E)} {s t : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞)
    (u : TriebelLizorkinSpace F φ s p 2) :
    (besselPotentialTwoEquiv F φ s t hp1 hptop u).toDistr = besselPotential E F t u.toDistr := by
  simp only [besselPotentialTwoEquiv, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.trans_apply,
    BesselPotentialSpace.toLpₗᵢ_apply, toDistr_equivBesselPotentialSpace_symm,
    BesselPotentialSpace.toLpₗᵢ_symm_apply]
  rw [← (equivBesselPotentialSpace F φ s p hp1 hptop u).bessel_toDistr_eq_toLp,
    toDistr_equivBesselPotentialSpace, besselPotential_besselPotential_apply,
    show s + -(s - t) = t by ring]

/-- On underlying tempered distributions, `(besselPotentialTwoEquiv).symm` acts by `J^{-t}`. -/
@[simp, grind =]
theorem toDistr_besselPotentialTwoEquiv_symm [Nontrivial E] {φ : ContDiffBump (0 : E)} {s t : ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ ∞)
    (v : TriebelLizorkinSpace F φ (s - t) p 2) :
    ((besselPotentialTwoEquiv F φ s t hp1 hptop).symm v).toDistr =
      besselPotential E F (-t) v.toDistr := by
  have h := congrArg toDistr ((besselPotentialTwoEquiv F φ s t hp1 hptop).apply_symm_apply v)
  rw [toDistr_besselPotentialTwoEquiv] at h
  exact ((besselPotential_neg_apply_eq_iff t v.toDistr _).2 h).symm

end LittlewoodPaleyLizorkin

/-- On underlying tempered distributions, `(besselPotentialDiagEquiv).symm` acts by `J^{-t}`. -/
@[simp, grind =]
theorem toDistr_besselPotentialDiagEquiv_symm {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {φ : ContDiffBump (0 : E)}
    {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ∞)
    (v : TriebelLizorkinSpace F φ (s - t) p p) :
    ((besselPotentialDiagEquiv (F := F) (φ := φ) (s := s) (p := p) hptop t).symm v).toDistr =
      besselPotential E F (-t) v.toDistr := by
  have h := congrArg toDistr ((besselPotentialDiagEquiv hptop t).apply_symm_apply v)
  rw [toDistr_besselPotentialDiagEquiv] at h
  exact ((besselPotential_neg_apply_eq_iff t v.toDistr _).2 h).symm

end TriebelLizorkinSpace

end HarmonicAnalysis
