module

public import PaperLib.Analysis.FunctionalSpaces.HomogeneousBesov.Realization
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Hilbert-Space Homogeneous Littlewood–Paley Calculus, Bridge to $\mathcal{S}'$, and $\dot H^s$

Let `E` be a finite-dimensional real inner product space with Lebesgue measure `volume` and `F` a
complex Hilbert space. Given `φ : ContDiffBump (0 : E)`, this module develops the `L²`-based
homogeneous Littlewood–Paley multipliers, unifies them via exact bridge theorems with the general
distributional theory of `HomogeneousBesov.Basic` and `HomogeneousBesov.Realization`, and
establishes the distributional homogeneous Sobolev space `\dot H^s(E; F)`:

* `L^∞` multiplier symbols and `L²(E, F)` operators `homogBlock F φ j`, `homogLowPass F φ j₀`, and
  `homogHighPass F φ j₀` (self-adjointness, uniform `L²` contraction, telescoping, strong `L²`
  reconstruction for `[Nontrivial E]`, and finite-overlap almost-orthogonality);
* weighted dyadic sequence `homogBesovSeq φ s f`, homogeneous Besov seminorms
  `homogBesovENorm` / `homogBesovNorm`, predicate `MemHomogBesov`, and Fourier-weighted homogeneous
  Sobolev seminorms `homogSobolevENorm` / `homogSobolevNorm`, with exponent monotonicity in `r` and
  Plancherel–Littlewood–Paley equivalence `\dot B^s_{2,2} ≃ \dot H^s`;
* **exact bridge to `𝓢'(E, F)`**:
  `(homogBlock F φ j f : 𝓢'(E, F)) = homLittlewoodPaleyBlock F φ j f`,
  `(homogLowPass F φ j₀ f : 𝓢'(E, F)) = homLowFreqCutoff F φ j₀ f`,
  `MemHomogBesov φ s r f ↔ (f : 𝓢'(E, F)).MemHomBesov φ s 2 r` (`r ≠ 0`), and the unconditional
  norm identity `homogBesovNorm φ s r f = homBesovSeminorm φ s 2 r (f : 𝓢'(E, F))` (`1 ≤ r`);
* **distributional homogeneous Sobolev space** `TemperedDistribution.MemHomSobolev` and
  `TemperedDistribution.homSobolevSeminorm` (`\dot H^s = \dot B^s_{2,2}` on `𝓢'(E, F)`), with
  seminorm algebra, bump-independence, Plancherel equivalence to `Lp.homogSobolevNorm`, and weak-*
  Fatou lower semicontinuity + `\mathcal{S}'_h` preservation;
* **homogeneous Riesz potential / fractional derivative** `MeasureTheory.Lp.homogRieszPotential`
  (`Λ^σ = 𝓕⁻ (‖·‖^σ 𝓕 ·)` on `L²(E, F)`), with Plancherel norm identity
  `‖Λ^σ f‖₂ = homogSobolevNorm σ f`, Sobolev shift `‖Λ^σ f‖_{\dot H^s} = ‖f‖_{\dot H^{s+σ}}`, and
  exact inverse `Λ^{-σ}` (dyadic block commutation and Besov isomorphism in `HilbertEstimates`).

## Main declarations

* `MeasureTheory.Lp.littlewoodPaleySymbol`, `MeasureTheory.Lp.lowPassSymbol`,
  `MeasureTheory.Lp.highPassSymbol`, `MeasureTheory.Lp.homogBlock`,
  `MeasureTheory.Lp.homogLowPass`, `MeasureTheory.Lp.homogHighPass`
* `MeasureTheory.Lp.adjoint_homogBlock`, `MeasureTheory.Lp.norm_homogBlock_le`,
  `MeasureTheory.Lp.sum_homogBlock_Ioc`, `MeasureTheory.Lp.tendsto_sum_homogBlock_Ioc`,
  `MeasureTheory.Lp.exists_homogBlock_comp_eq_zero`,
  `MeasureTheory.Lp.homogBlock_comp_eq_zero_of_rOut_lt_two_mul_rIn`,
  `MeasureTheory.Lp.sum_homogBlock_comp_eq_self`,
  `MeasureTheory.Lp.exists_homogBlock_comp_homogLowPass_eq_zero`,
  `MeasureTheory.Lp.exists_homogBlock_comp_homogHighPass_eq_zero`
* `MeasureTheory.Lp.homogBesovSeq`, `MeasureTheory.Lp.homogBesovENorm`,
  `MeasureTheory.Lp.homogBesovNorm`, `MeasureTheory.Lp.MemHomogBesov`,
  `MeasureTheory.Lp.homogSobolevENorm`, `MeasureTheory.Lp.homogSobolevNorm`
* `MeasureTheory.Lp.homogBesovENorm_anti_exponent`,
  `MeasureTheory.Lp.homogBesovNorm_anti_exponent`,
  `MeasureTheory.Lp.exists_homogBesovENorm_two_equiv_homogSobolevENorm`,
  `MeasureTheory.Lp.exists_homogBesovNorm_two_equiv_homogSobolevNorm`
* `MeasureTheory.Lp.toTemperedDistribution_homogBlock`,
  `MeasureTheory.Lp.toTemperedDistribution_homogLowPass`,
  `MeasureTheory.Lp.toTemperedDistribution_homogHighPass`,
  `MeasureTheory.Lp.memHomogBesov_iff_memHomBesov`,
  `MeasureTheory.Lp.homogBesovNorm_eq_homBesovSeminorm`
* `TemperedDistribution.MemHomSobolev`, `TemperedDistribution.homSobolevSeminorm`,
  `TemperedDistribution.memHomSobolev_toTemperedDistribution_iff`,
  `TemperedDistribution.exists_homSobolevSeminorm_toTemperedDistribution_equiv`,
  `TemperedDistribution.memHomSobolev_and_seminorm_le_of_tendsto`,
  `TemperedDistribution.isHomRealized_of_tendsto_of_homSobolevSeminorm_le`
* `MeasureTheory.Lp.homogRieszPotential`, `MeasureTheory.Lp.norm_homogRieszPotential`,
  `MeasureTheory.Lp.homogSobolevENorm_homogRieszPotential`,
  `MeasureTheory.Lp.homogRieszPotential_neg_apply`
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform ComplexInnerProductSpace InnerProduct Topology
  SchwartzMap
open Filter FourierTransform MeasureTheory ContinuousLinearMap Metric

namespace MeasureTheory.Lp

section CutoffLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Each homogeneous Littlewood–Paley cutoff lies in `[-1, 1]`. -/
theorem abs_littlewoodPaley_le_one (φ : ContDiffBump (0 : E)) (j : ℤ) (ξ : E) :
    |φ.littlewoodPaley j ξ| ≤ 1 := by
  rw [ContDiffBump.littlewoodPaley_apply]
  exact abs_sub_le_iff.2
    ⟨by linarith [φ.le_one (x := ((2 : ℝ) ^ j)⁻¹ • ξ), φ.nonneg (x := ((2 : ℝ) ^ (j - 1))⁻¹ • ξ)],
     by linarith [φ.nonneg (x := ((2 : ℝ) ^ j)⁻¹ • ξ), φ.le_one (x := ((2 : ℝ) ^ (j - 1))⁻¹ • ξ)]⟩

/-- Disjointness of homogeneous Littlewood–Paley cutoffs when indices are separated by `L`. -/
theorem exists_littlewoodPaley_mul_eq_zero (φ : ContDiffBump (0 : E)) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ j k : ℤ, (L : ℤ) ≤ |j - k| → ∀ ξ : E,
      φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0 := by
  obtain ⟨L, hL⟩ := φ.exists_littlewoodPaley_mul_eq_zero φ
  refine ⟨L + 1, by omega, fun j k hjk ξ ↦ ?_⟩
  rcases le_total j k with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hjk; exact hL j k (by omega) ξ
  · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hjk; rw [mul_comm]; exact hL k j (by omega) ξ

/-- Exact threshold for standard dyadic annuli `φ.rOut < 2 * φ.rIn`: blocks separated by at least
`2` have disjoint supports. -/
theorem littlewoodPaley_mul_eq_zero_of_rOut_lt_two_mul_rIn (φ : ContDiffBump (0 : E))
    (hφ : φ.rOut < 2 * φ.rIn) {j k : ℤ} (hjk : 2 ≤ |j - k|) (ξ : E) :
    φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0 := by
  have hcase : ∀ a b : ℤ, a + 2 ≤ b → φ.littlewoodPaley a ξ * φ.littlewoodPaley b ξ = 0 :=
    fun a b hab ↦ by
      rcases le_or_gt ‖ξ‖ (2 ^ (b - 1) * φ.rIn) with hξ | hξ
      · rw [φ.littlewoodPaley_eq_zero_of_norm_le hξ, mul_zero]
      · refine mul_eq_zero_of_left (φ.littlewoodPaley_eq_zero_of_le_norm (le_trans ?_ hξ.le)) _
        calc (2 : ℝ) ^ a * φ.rOut ≤ 2 ^ a * (2 * φ.rIn) := by gcongr
          _ = 2 ^ (a + 1) * φ.rIn := by rw [zpow_add_one₀ two_ne_zero, mul_assoc]
          _ ≤ 2 ^ (b - 1) * φ.rIn :=
              mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le
  rcases le_total j k with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.2 hle), neg_sub] at hjk; exact hcase j k (by omega)
  · rw [abs_of_nonneg (sub_nonneg.2 hle)] at hjk; rw [mul_comm]; exact hcase k j (by omega)

/-- On a nonzero vector `ξ`, `j ↦ φ.littlewoodPaley j ξ` has support of cardinality at most `L`,
giving `1 / L ≤ ∑' j, (ψ_j ξ)² ≤ L`. -/
private lemma littlewoodPaley_sum_sq_bounds (φ : ContDiffBump (0 : E)) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ ξ : E, ξ ≠ 0 →
      Summable (fun j : ℤ ↦ (φ.littlewoodPaley j ξ) ^ 2) ∧
      (1 : ℝ) / (L : ℝ) ≤ ∑' j : ℤ, (φ.littlewoodPaley j ξ) ^ 2 ∧
      ∑' j : ℤ, (φ.littlewoodPaley j ξ) ^ 2 ≤ (L : ℝ) := by
  obtain ⟨L, hL1, hL⟩ := exists_littlewoodPaley_mul_eq_zero φ
  refine ⟨L, hL1, fun ξ hξ ↦ ?_⟩
  have hsum := φ.hasSum_littlewoodPaley hξ
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℤ, φ.littlewoodPaley j₀ ξ ≠ 0 := by
    by_contra h; push Not at h
    exact one_ne_zero (hsum.unique
      (by convert hasSum_zero (α := ℝ) (β := ℤ) using 1; ext j; exact h j))
  have hsupp_fin : (Function.support fun j : ℤ ↦ φ.littlewoodPaley j ξ).Finite := by
    refine (Finset.Ioo (j₀ - (L : ℤ)) (j₀ + (L : ℤ))).finite_toSet.subset fun j hj ↦ ?_
    rw [Finset.mem_coe, Finset.mem_Ioo]; by_contra hnot
    rw [not_and_or, not_lt, not_lt] at hnot
    exact mul_ne_zero hj₀ hj (hL j₀ j (by rcases hnot with h | h <;>
      [rw [abs_of_nonneg (by omega)]; rw [abs_of_nonpos (by omega)]] <;> omega) ξ)
  set t : Finset ℤ := hsupp_fin.toFinset
  have ht_ne : t.Nonempty := ⟨j₀, hsupp_fin.mem_toFinset.2 hj₀⟩
  have ht_card : t.card ≤ L := by
    set m := t.min' ht_ne
    have hsub : t ⊆ Finset.Ico m (m + (L : ℤ)) := fun j hj ↦ Finset.mem_Ico.2 ⟨t.min'_le j hj, by
      by_contra hge; rw [not_lt] at hge
      exact mul_ne_zero (hsupp_fin.mem_toFinset.1 (t.min'_mem ht_ne))
        (hsupp_fin.mem_toFinset.1 hj) (hL m j (by rw [abs_of_nonpos (by omega)]; omega) ξ)⟩
    exact (Finset.card_le_card hsub).trans_eq (by rw [Int.card_Ico]; omega)
  have hzero : ∀ j ∉ t, φ.littlewoodPaley j ξ = 0 := fun j hj ↦ by
    by_contra hne; exact hj (hsupp_fin.mem_toFinset.2 hne)
  have htsum : ∑' j : ℤ, (φ.littlewoodPaley j ξ) ^ 2 = ∑ j ∈ t, (φ.littlewoodPaley j ξ) ^ 2 :=
    tsum_eq_sum fun j hj ↦ by rw [hzero j hj, zero_pow two_ne_zero]
  have hsum1 : ∑ j ∈ t, φ.littlewoodPaley j ξ = 1 :=
    (hasSum_sum_of_ne_finset_zero hzero).unique hsum
  refine ⟨summable_of_ne_finset_zero (s := t) fun j hj ↦ by rw [hzero j hj, zero_pow two_ne_zero],
    ?_, ?_⟩ <;> rw [htsum]
  · have hcs := sq_sum_le_card_mul_sum_sq (s := t) (f := fun j ↦ φ.littlewoodPaley j ξ)
    rw [hsum1, one_pow] at hcs; rw [div_le_iff₀ (Nat.cast_pos.2 (by omega)), mul_comm]
    exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht_card)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · exact (Finset.sum_le_sum fun j _ ↦
      (sq_le_one_iff_abs_le_one _).2 (abs_littlewoodPaley_le_one φ j ξ)).trans
      (by simpa using (Nat.cast_le (α := ℝ)).2 ht_card)

/-- On the support of `φ.littlewoodPaley j`, `2^{s j}` is comparable to `‖ξ‖^s`. -/
private lemma rpow_norm_equiv_two_rpow_on_support (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ (j : ℤ) (ξ : E), φ.littlewoodPaley j ξ ≠ 0 →
      c₁ * ‖ξ‖ ^ s ≤ (2 : ℝ) ^ (s * (j : ℝ)) ∧ (2 : ℝ) ^ (s * (j : ℝ)) ≤ c₂ * ‖ξ‖ ^ s := by
  have ha : 0 < φ.rIn / 2 := half_pos φ.rIn_pos
  refine ⟨min ((φ.rIn / 2) ^ (-s)) (φ.rOut ^ (-s)), max ((φ.rIn / 2) ^ (-s)) (φ.rOut ^ (-s)),
    lt_min (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos φ.rOut_pos _),
    lt_max_of_lt_left (Real.rpow_pos_of_pos ha _), fun j ξ hξ ↦ ?_⟩
  have hmem := φ.tsupport_littlewoodPaley_subset j (subset_tsupport _ hξ)
  have hlo : (2 : ℝ) ^ j * (φ.rIn / 2) ≤ ‖ξ‖ := by
    have h1 := hmem.1; rw [zpow_sub_one₀ two_ne_zero] at h1; linarith
  have hξ_pos : 0 < ‖ξ‖ := lt_of_lt_of_le (mul_pos (zpow_pos two_pos j) ha) hlo
  have hlo_r : φ.rIn / 2 ≤ ‖ξ‖ / (2 : ℝ) ^ j := (le_div_iff₀ (zpow_pos two_pos j)).2 (by linarith)
  have hhi_r : ‖ξ‖ / (2 : ℝ) ^ j ≤ φ.rOut :=
    (div_le_iff₀ (zpow_pos two_pos j)).2 (by linarith [hmem.2])
  have hquot : (2 : ℝ) ^ (s * (j : ℝ)) / ‖ξ‖ ^ s = (‖ξ‖ / (2 : ℝ) ^ j) ^ (-s) := by
    rw [show (2 : ℝ) ^ (s * (j : ℝ)) = ((2 : ℝ) ^ j) ^ s by
        rw [← Real.rpow_intCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two, mul_comm],
      Real.rpow_neg (div_nonneg hξ_pos.le (zpow_pos two_pos j).le),
      Real.div_rpow hξ_pos.le (zpow_pos two_pos j).le, inv_div]
  have hξs : 0 < ‖ξ‖ ^ s := Real.rpow_pos_of_pos hξ_pos s
  refine ⟨(le_div_iff₀ hξs).1 ?_, (div_le_iff₀ hξs).1 ?_⟩ <;> rw [hquot]
  · rcases le_total 0 (-s) with hs | hs
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hlo_r hs)
    · exact (min_le_right _ _).trans
        (Real.rpow_le_rpow_of_nonpos (div_pos hξ_pos (zpow_pos two_pos j)) hhi_r hs)
  · rcases le_total 0 (-s) with hs | hs
    · exact (Real.rpow_le_rpow (div_nonneg hξ_pos.le (zpow_pos two_pos j).le) hhi_r hs).trans
        (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha hlo_r hs).trans (le_max_left _ _)

end CutoffLemmas

section SymbolsAndBlocks

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Homogeneous Littlewood–Paley Symbols and Blocks -/

private lemma lp_coeFn_sum {ι α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp G p μ) :
    (∑ i ∈ s, f i : Lp G p μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → G) x := by
  classical
  induction s using Finset.induction with
  | empty => filter_upwards [Lp.coeFn_zero G p μ] with x hx; simpa using hx
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [Finset.sum_insert ha, h1, Pi.add_apply, h2, Finset.sum_insert ha]

private lemma lp_top_norm_le {f : Lp ℂ ∞ (volume : Measure E)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ᵐ ξ ∂(volume : Measure E), ‖f ξ‖ ≤ C) : ‖f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_le_of_le_ofReal hC (eLpNormEssSup_le_of_ae_bound hf)

/-- The `L^∞` Fourier multiplier symbol of the `j`-th homogeneous Littlewood–Paley block,
`ξ ↦ (φ.littlewoodPaley j ξ : ℂ)`. -/
def littlewoodPaleySymbol (φ : ContDiffBump (0 : E)) (j : ℤ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_of_bound (f := fun ξ : E ↦ (φ.littlewoodPaley j ξ : ℂ))
    (Complex.continuous_ofReal.comp
      (φ.contDiff_littlewoodPaley (n := 0) j).continuous).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_littlewoodPaley_le_one φ j ξ)).toLp _

/-- The `L^∞` Fourier multiplier symbol of the low-pass cutoff `ξ ↦ (φ (2^{-j₀} ξ) : ℂ)`. -/
def lowPassSymbol (φ : ContDiffBump (0 : E)) (j₀ : ℤ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_of_bound (f := fun ξ : E ↦ (φ (((2 : ℝ) ^ j₀)⁻¹ • ξ) : ℂ))
    (Complex.continuous_ofReal.comp
      (φ.continuous.comp (continuous_const_smul _))).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one)).toLp _

/-- The `L^∞` Fourier multiplier symbol of the high-pass cutoff `1 - φ (2^{-j₀} ·)`. -/
def highPassSymbol (φ : ContDiffBump (0 : E)) (j₀ : ℤ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_top_const (1 : ℂ) (μ := (volume : Measure E))).toLp _ - lowPassSymbol φ j₀

theorem littlewoodPaleySymbol_coeFn (φ : ContDiffBump (0 : E)) (j : ℤ) :
    littlewoodPaleySymbol φ j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
  MemLp.coeFn_toLp _

theorem lowPassSymbol_coeFn (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    lowPassSymbol φ j₀ =ᵐ[volume] fun ξ ↦ (φ (((2 : ℝ) ^ j₀)⁻¹ • ξ) : ℂ) := MemLp.coeFn_toLp _

theorem highPassSymbol_coeFn (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    highPassSymbol φ j₀ =ᵐ[volume] fun ξ ↦ (1 : ℂ) - (φ (((2 : ℝ) ^ j₀)⁻¹ • ξ) : ℂ) := by
  filter_upwards [Lp.coeFn_sub ((memLp_top_const (1 : ℂ) (μ := (volume : Measure E))).toLp _)
      (lowPassSymbol φ j₀), (memLp_top_const (1 : ℂ) (μ := (volume : Measure E))).coeFn_toLp,
    lowPassSymbol_coeFn φ j₀] with ξ h1 h2 h3
  rw [highPassSymbol, h1, Pi.sub_apply, h2, h3]

theorem norm_littlewoodPaleySymbol_le_one (φ : ContDiffBump (0 : E)) (j : ℤ) :
    ‖littlewoodPaleySymbol φ j‖ ≤ 1 := lp_top_norm_le zero_le_one <| by
  filter_upwards [littlewoodPaleySymbol_coeFn φ j] with ξ hξ
  rw [hξ, Complex.norm_real, Real.norm_eq_abs]; exact abs_littlewoodPaley_le_one φ j ξ

theorem norm_lowPassSymbol_le_one (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    ‖lowPassSymbol φ j₀‖ ≤ 1 := lp_top_norm_le zero_le_one <| by
  filter_upwards [lowPassSymbol_coeFn φ j₀] with ξ hξ
  rw [hξ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one

theorem norm_highPassSymbol_le_one (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    ‖highPassSymbol φ j₀‖ ≤ 1 := lp_top_norm_le zero_le_one <| by
  filter_upwards [highPassSymbol_coeFn φ j₀] with ξ hξ
  rw [hξ, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 φ.le_one)]; linarith [φ.nonneg (x := ((2 : ℝ) ^ j₀)⁻¹ • ξ)]

theorem star_littlewoodPaleySymbol (φ : ContDiffBump (0 : E)) (j : ℤ) :
    star (littlewoodPaleySymbol φ j) = littlewoodPaleySymbol φ j := Lp.ext <| by
  filter_upwards [Lp.coeFn_star (littlewoodPaleySymbol φ j),
    littlewoodPaleySymbol_coeFn φ j] with ξ h1 h2; simp [h1, h2]

theorem star_lowPassSymbol (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    star (lowPassSymbol φ j₀) = lowPassSymbol φ j₀ := Lp.ext <| by
  filter_upwards [Lp.coeFn_star (lowPassSymbol φ j₀), lowPassSymbol_coeFn φ j₀] with ξ h1 h2
  simp [h1, h2]

theorem sum_littlewoodPaleySymbol_Ioc (φ : ContDiffBump (0 : E)) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, littlewoodPaleySymbol φ j = lowPassSymbol φ b - lowPassSymbol φ a := by
  apply Lp.ext
  filter_upwards [lp_coeFn_sum (Finset.Ioc a b) (littlewoodPaleySymbol φ),
    ae_all_iff.2 fun j ↦ littlewoodPaleySymbol_coeFn φ j,
    Lp.coeFn_sub (lowPassSymbol φ b) (lowPassSymbol φ a),
    lowPassSymbol_coeFn φ b, lowPassSymbol_coeFn φ a] with ξ h1 h2 h3 h4 h5
  rw [h1, h3, Pi.sub_apply, h4, h5]; simp_rw [h2]
  rw [← Complex.ofReal_sum, φ.sum_littlewoodPaley_Ioc hab, Complex.ofReal_sub]

variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

variable (F) in
/-- The `j`-th homogeneous Littlewood–Paley frequency block `\dot\Delta_j` on `L²(E, F)`. -/
def homogBlock (φ : ContDiffBump (0 : E)) (j : ℤ) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  Lp.fourierMultiplierCLM F (littlewoodPaleySymbol φ j)

variable (F) in
/-- The homogeneous low-pass frequency cutoff `\dot S_{j₀}` at scale `2^{j₀}` on `L²(E, F)`. -/
def homogLowPass (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  Lp.fourierMultiplierCLM F (lowPassSymbol φ j₀)

variable (F) in
/-- The homogeneous high-pass remainder `I - \dot S_{j₀}` at scale `2^{j₀}` on `L²(E, F)`. -/
def homogHighPass (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
  ContinuousLinearMap.id ℂ _ - homogLowPass F φ j₀

theorem homogBlock_def (φ : ContDiffBump (0 : E)) (j : ℤ) :
    homogBlock F φ j = Lp.fourierMultiplierCLM F (littlewoodPaleySymbol φ j) := by rfl

theorem homogLowPass_def (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    homogLowPass F φ j₀ = Lp.fourierMultiplierCLM F (lowPassSymbol φ j₀) := by rfl

theorem homogHighPass_def (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    homogHighPass F φ j₀ = ContinuousLinearMap.id ℂ _ - homogLowPass F φ j₀ := by rfl

private lemma fourierMultiplierCLM_sub (m₁ m₂ : Lp ℂ ∞ (volume : Measure E)) :
    Lp.fourierMultiplierCLM F (m₁ - m₂) =
      Lp.fourierMultiplierCLM F m₁ - Lp.fourierMultiplierCLM F m₂ := by
  rw [sub_eq_add_neg, Lp.fourierMultiplierCLM_add, ← neg_one_smul ℂ m₂,
    Lp.fourierMultiplierCLM_smul, neg_one_smul ℂ (Lp.fourierMultiplierCLM F m₂), ← sub_eq_add_neg]

theorem homogHighPass_eq_fourierMultiplierCLM (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    homogHighPass F φ j₀ = Lp.fourierMultiplierCLM F (highPassSymbol φ j₀) := by
  have h1 : Lp.fourierMultiplierCLM (E := E) F
      ((memLp_top_const (1 : ℂ) (μ := (volume : Measure E))).toLp _) =
      ContinuousLinearMap.id ℂ _ := by
    simpa using Lp.fourierMultiplierCLM_of_ae_eq_const (F := F) (c := 1)
      ((memLp_top_const (1 : ℂ) (μ := (volume : Measure E))).coeFn_toLp)
  rw [highPassSymbol, fourierMultiplierCLM_sub, h1, homogHighPass_def, homogLowPass_def]

@[simp] theorem fourier_homogBlock (φ : ContDiffBump (0 : E)) (j : ℤ)
    (f : Lp F 2 (volume : Measure E)) :
    𝓕 (homogBlock F φ j f) = (littlewoodPaleySymbol φ j • 𝓕 f : Lp F 2 volume) :=
  Lp.fourier_fourierMultiplierCLM _ f

@[simp] theorem fourier_homogLowPass (φ : ContDiffBump (0 : E)) (j₀ : ℤ)
    (f : Lp F 2 (volume : Measure E)) :
    𝓕 (homogLowPass F φ j₀ f) = (lowPassSymbol φ j₀ • 𝓕 f : Lp F 2 volume) :=
  Lp.fourier_fourierMultiplierCLM _ f

@[simp] theorem fourier_homogHighPass (φ : ContDiffBump (0 : E)) (j₀ : ℤ)
    (f : Lp F 2 (volume : Measure E)) :
    𝓕 (homogHighPass F φ j₀ f) = (highPassSymbol φ j₀ • 𝓕 f : Lp F 2 volume) := by
  rw [homogHighPass_eq_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM]

@[simp] theorem homogLowPass_add_homogHighPass_apply (φ : ContDiffBump (0 : E)) (j₀ : ℤ)
    (f : Lp F 2 (volume : Measure E)) :
    homogLowPass F φ j₀ f + homogHighPass F φ j₀ f = f := by simp [homogHighPass_def]

/-- Each homogeneous Littlewood–Paley block is self-adjoint on `L²(E, F)`. -/
@[simp] theorem adjoint_homogBlock (φ : ContDiffBump (0 : E)) (j : ℤ) :
    (homogBlock (E := E) F φ j)† = homogBlock F φ j := by
  rw [homogBlock_def, Lp.adjoint_fourierMultiplierCLM, star_littlewoodPaleySymbol]

/-- Each homogeneous low-pass cutoff is self-adjoint on `L²(E, F)`. -/
@[simp] theorem adjoint_homogLowPass (φ : ContDiffBump (0 : E)) (j₀ : ℤ) :
    (homogLowPass (E := E) F φ j₀)† = homogLowPass F φ j₀ := by
  rw [homogLowPass_def, Lp.adjoint_fourierMultiplierCLM, star_lowPassSymbol]

/-- Uniform `L²` operator norm bound `‖\dot\Delta_j‖ ≤ 1`. -/
theorem norm_homogBlock_le (φ : ContDiffBump (0 : E)) (j : ℤ) :
    ‖homogBlock (E := E) F φ j‖ ≤ 1 :=
  (Lp.norm_fourierMultiplierCLM_le _).trans (norm_littlewoodPaleySymbol_le_one φ j)

theorem norm_homogBlock_apply_le (φ : ContDiffBump (0 : E)) (j : ℤ)
    (f : Lp F 2 (volume : Measure E)) : ‖homogBlock F φ j f‖ ≤ ‖f‖ :=
  (Lp.norm_fourierMultiplierCLM_apply_le _ f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_littlewoodPaleySymbol_le_one φ j))

/-- Telescoping of homogeneous Littlewood–Paley blocks over any integer interval `(a, b]`. -/
theorem sum_homogBlock_Ioc (φ : ContDiffBump (0 : E)) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ioc a b, homogBlock F φ j = homogLowPass F φ b - homogLowPass F φ a := by
  simp_rw [homogBlock_def]; rw [← Lp.fourierMultiplierCLM_sum, sum_littlewoodPaleySymbol_Ioc φ hab,
    fourierMultiplierCLM_sub, homogLowPass_def, homogLowPass_def]

/-- **Strong `L²` reconstruction.** On a nontrivial space `E`, `∑_{-N < j ≤ N} \dot\Delta_j f → f`
in `L²(E, F)` as `N → ∞`. -/
theorem tendsto_sum_homogBlock_Ioc [Nontrivial E] (φ : ContDiffBump (0 : E))
    (f : Lp F 2 (volume : Measure E)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ), homogBlock F φ j f) atTop (𝓝 f) := by
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.Ioc (-(N : ℤ)) (N : ℤ), homogBlock F φ j f =
      Lp.fourierMultiplierCLM F
        (lowPassSymbol φ (N : ℤ) - lowPassSymbol φ (-(N : ℤ))) f := fun N ↦ by
    rw [← sum_apply, sum_homogBlock_Ioc φ (by omega), homogLowPass_def, homogLowPass_def,
      ← fourierMultiplierCLM_sub]
  simp_rw [hsum]
  have hid : f = Lp.fourierMultiplierCLM F
      ((memLp_top_const (1 : ℂ) (μ := (volume : Measure E))).toLp _) f := by
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (E := E) (F := F) (c := 1)
      ((memLp_top_const (1 : ℂ) (μ := (volume : Measure E))).coeFn_toLp)]; simp
  conv_rhs => rw [hid]
  refine Lp.tendsto_fourierMultiplierCLM_apply (C := 2) (Eventually.of_forall fun N ↦
    (norm_sub_le _ _).trans (by
      linarith [norm_lowPassSymbol_le_one φ (N : ℤ), norm_lowPassSymbol_le_one φ (-(N : ℤ))])) ?_ f
  filter_upwards [ae_all_iff.2 fun N : ℕ ↦
        Lp.coeFn_sub (lowPassSymbol φ (N : ℤ)) (lowPassSymbol φ (-(N : ℤ))),
      ae_all_iff.2 fun N : ℕ ↦ lowPassSymbol_coeFn φ (N : ℤ),
      ae_all_iff.2 fun N : ℕ ↦ lowPassSymbol_coeFn φ (-(N : ℤ)),
      (memLp_top_const (1 : ℂ) (μ := (volume : Measure E))).coeFn_toLp,
      Measure.ae_ne (volume : Measure E) 0] with ξ hsub hhi hlo hone hξ
  rw [hone]
  have hpt : ∀ N : ℕ, (lowPassSymbol φ (N : ℤ) - lowPassSymbol φ (-(N : ℤ))) ξ =
      (φ (((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ) : ℂ) - (φ (((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ) : ℂ) :=
    fun N ↦ by rw [hsub N, Pi.sub_apply, hhi N, hlo N]
  simp_rw [hpt]
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (‖ξ‖ / φ.rIn) (one_lt_two (α := ℝ))
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (φ.rOut / ‖ξ‖) (one_lt_two (α := ℝ))
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨max N₁ N₂, fun N hN ↦ ?_⟩)
  have h1 : ‖((2 : ℝ) ^ (N : ℤ))⁻¹ • ξ‖ ≤ φ.rIn := by
    rw [zpow_natCast, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ N₁ ≤ 2 ^ N := pow_le_pow_right₀ one_le_two (le_of_max_le_left hN)
    have := ((div_lt_iff₀ φ.rIn_pos).1 hN₁).le; nlinarith [φ.rIn_pos]
  have h2 : φ.rOut ≤ ‖((2 : ℝ) ^ (-(N : ℤ)))⁻¹ • ξ‖ := by
    rw [zpow_neg, zpow_natCast, inv_inv, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : (2 : ℝ) ^ N₂ ≤ 2 ^ N := pow_le_pow_right₀ one_le_two (le_of_max_le_right hN)
    have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hlt := ((div_lt_iff₀ hξ_pos).1 hN₂).le
    exact hlt.trans (mul_le_mul_of_nonneg_right hpow hξ_pos.le)
  dsimp only
  rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h1),
    φ.zero_of_le_dist (by rwa [dist_zero_right])]; simp

/-- Composition of two `L²` Fourier multipliers vanishes when the pointwise product of their
symbols vanishes almost everywhere. -/
theorem fourierMultiplierCLM_comp_eq_zero_of_ae_mul_eq_zero
    {m₁ m₂ : Lp ℂ ∞ (volume : Measure E)}
    (h : ∀ᵐ ξ ∂(volume : Measure E), m₁ ξ * m₂ ξ = 0) :
    Lp.fourierMultiplierCLM F m₁ ∘L Lp.fourierMultiplierCLM F m₂ = 0 := by
  rw [Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  have hzero : (m₁ • m₂ : Lp ℂ ∞ volume) = 0 := Lp.ext <| by
    filter_upwards [coeFn_lpSMul (r := ∞) m₁ m₂, h,
      Lp.coeFn_zero ℂ ∞ (volume : Measure E)] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', smul_eq_mul, h2, h3, Pi.zero_apply]
  rw [hzero, Lp.fourierMultiplierCLM_zero]

/-- **Almost-orthogonality of homogeneous blocks**: `∃ L ≥ 1`, `\dot\Delta_j ∘ \dot\Delta_k = 0`
whenever `|j - k| ≥ L`. -/
theorem exists_homogBlock_comp_eq_zero (φ : ContDiffBump (0 : E)) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ j k : ℤ, (L : ℤ) ≤ |j - k| →
      homogBlock (E := E) F φ j ∘L homogBlock F φ k = 0 := by
  obtain ⟨L, hL1, hL⟩ := exists_littlewoodPaley_mul_eq_zero φ
  refine ⟨L, hL1, fun j k hjk ↦ fourierMultiplierCLM_comp_eq_zero_of_ae_mul_eq_zero ?_⟩
  filter_upwards [littlewoodPaleySymbol_coeFn φ j, littlewoodPaleySymbol_coeFn φ k] with ξ h1 h2
  rw [h1, h2, ← Complex.ofReal_mul, hL j k hjk ξ, Complex.ofReal_zero]

/-- **Sharp almost-orthogonality** for `φ.rOut < 2 * φ.rIn`: `\dot\Delta_j ∘ \dot\Delta_k = 0`
whenever `|j - k| ≥ 2`. -/
theorem homogBlock_comp_eq_zero_of_rOut_lt_two_mul_rIn (φ : ContDiffBump (0 : E))
    (hφ : φ.rOut < 2 * φ.rIn) {j k : ℤ} (hjk : 2 ≤ |j - k|) :
    homogBlock (E := E) F φ j ∘L homogBlock F φ k = 0 :=
  fourierMultiplierCLM_comp_eq_zero_of_ae_mul_eq_zero <| by
    filter_upwards [littlewoodPaleySymbol_coeFn φ j, littlewoodPaleySymbol_coeFn φ k] with ξ h1 h2
    rw [h1, h2, ← Complex.ofReal_mul,
      littlewoodPaley_mul_eq_zero_of_rOut_lt_two_mul_rIn φ hφ hjk ξ, Complex.ofReal_zero]

/-- **Reproducing band identity**: `∑_{|k - j| < L} \dot\Delta_k ∘ \dot\Delta_j = \dot\Delta_j`. -/
theorem sum_homogBlock_comp_eq_self (φ : ContDiffBump (0 : E)) {L : ℕ}
    (hL : ∀ j k : ℤ, (L : ℤ) ≤ |j - k| → ∀ ξ : E,
      φ.littlewoodPaley j ξ * φ.littlewoodPaley k ξ = 0) (j : ℤ) :
    (∑ k ∈ Finset.Ioo (j - L) (j + L), homogBlock (E := E) F φ k) ∘L homogBlock F φ j =
      homogBlock F φ j := by
  simp_rw [homogBlock_def]
  rw [← Lp.fourierMultiplierCLM_sum, Lp.fourierMultiplierCLM_compL_fourierMultiplierCLM]
  congr 1; apply Lp.ext
  filter_upwards [coeFn_lpSMul (r := ∞)
      (∑ k ∈ Finset.Ioo (j - L) (j + L), littlewoodPaleySymbol φ k) (littlewoodPaleySymbol φ j),
    lp_coeFn_sum (Finset.Ioo (j - L) (j + L)) (littlewoodPaleySymbol φ),
    ae_all_iff.2 fun k ↦ littlewoodPaleySymbol_coeFn φ k,
    littlewoodPaleySymbol_coeFn φ j] with ξ h1 h2 h3 h4
  rw [h1, Pi.smul_apply', smul_eq_mul, h2, h4]; simp_rw [h3]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul]; congr 1
  by_cases hξ : ξ = 0
  · subst hξ
    rw [φ.littlewoodPaley_eq_zero_of_norm_le
        (by simp [mul_nonneg (zpow_nonneg zero_le_two _) φ.rIn_pos.le]), mul_zero]
  · have hsum := (φ.hasSum_littlewoodPaley hξ).mul_right (φ.littlewoodPaley j ξ)
    rw [one_mul] at hsum; rw [Finset.sum_mul]
    refine (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_).unique hsum
    rw [Finset.mem_Ioo, not_and_or, not_lt, not_lt] at hk; rw [mul_comm]
    exact hL j k (by rcases hk with hk | hk <;> [rw [abs_of_nonneg (by omega)];
      rw [abs_of_nonpos (by omega)]] <;> omega) ξ

/-- A homogeneous block `\dot\Delta_j` annihilates `\dot S_{j₀}` whenever `j > j₀ + K`. -/
theorem exists_homogBlock_comp_homogLowPass_eq_zero (φ : ContDiffBump (0 : E)) :
    ∃ K : ℕ, ∀ (j₀ j : ℤ), j₀ + (K : ℤ) < j →
      homogBlock (E := E) F φ j ∘L homogLowPass F φ j₀ = 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  have hn' : φ.rOut ≤ 2 ^ n * φ.rIn := ((div_lt_iff₀ φ.rIn_pos).1 hn).le
  refine ⟨n, fun j₀ j hj ↦ ?_⟩
  rw [homogBlock_def, homogLowPass_def]
  refine fourierMultiplierCLM_comp_eq_zero_of_ae_mul_eq_zero ?_
  filter_upwards [littlewoodPaleySymbol_coeFn φ j, lowPassSymbol_coeFn φ j₀] with ξ h1 h2
  rw [h1, h2, ← Complex.ofReal_mul]
  suffices φ.littlewoodPaley j ξ * φ (((2 : ℝ) ^ j₀)⁻¹ • ξ) = 0 by rw [this, Complex.ofReal_zero]
  rcases le_or_gt ‖ξ‖ (2 ^ (j - 1) * φ.rIn) with hξ | hξ
  · rw [φ.littlewoodPaley_eq_zero_of_norm_le hξ, zero_mul]
  · refine mul_eq_zero_of_right _ (φ.zero_of_le_dist ?_)
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (zpow_nonneg zero_le_two _),
      le_inv_mul_iff₀ (zpow_pos two_pos j₀)]
    calc (2 : ℝ) ^ j₀ * φ.rOut ≤ 2 ^ j₀ * (2 ^ n * φ.rIn) := by gcongr
      _ = 2 ^ (j₀ + (n : ℤ)) * φ.rIn := by rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]
      _ ≤ 2 ^ (j - 1) * φ.rIn :=
          mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le
      _ ≤ ‖ξ‖ := hξ.le

/-- A homogeneous block `\dot\Delta_j` annihilates `(I - \dot S_{j₀})` whenever `j < j₀ - K`. -/
theorem exists_homogBlock_comp_homogHighPass_eq_zero (φ : ContDiffBump (0 : E)) :
    ∃ K : ℕ, ∀ (j₀ j : ℤ), j < j₀ - (K : ℤ) →
      homogBlock (E := E) F φ j ∘L homogHighPass F φ j₀ = 0 := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (φ.rOut / φ.rIn) (one_lt_two (α := ℝ))
  have hn' : φ.rOut ≤ 2 ^ n * φ.rIn := ((div_lt_iff₀ φ.rIn_pos).1 hn).le
  refine ⟨n, fun j₀ j hj ↦ ?_⟩
  rw [homogBlock_def, homogHighPass_eq_fourierMultiplierCLM]
  refine fourierMultiplierCLM_comp_eq_zero_of_ae_mul_eq_zero ?_
  filter_upwards [littlewoodPaleySymbol_coeFn φ j, highPassSymbol_coeFn φ j₀] with ξ h1 h2
  rw [h1, h2, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
  suffices φ.littlewoodPaley j ξ * (1 - φ (((2 : ℝ) ^ j₀)⁻¹ • ξ)) = 0 by
    rw [this, Complex.ofReal_zero]
  rcases le_or_gt (2 ^ j * φ.rOut) ‖ξ‖ with hξ | hξ
  · rw [φ.littlewoodPaley_eq_zero_of_le_norm hξ, zero_mul]
  · have hball : ‖((2 : ℝ) ^ j₀)⁻¹ • ξ‖ ≤ φ.rIn := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (zpow_nonneg zero_le_two _),
        inv_mul_le_iff₀ (zpow_pos two_pos j₀)]
      calc ‖ξ‖ ≤ 2 ^ j * φ.rOut := hξ.le
        _ ≤ 2 ^ j * (2 ^ n * φ.rIn) := by gcongr
        _ = 2 ^ (j + (n : ℤ)) * φ.rIn := by rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_assoc]
        _ ≤ 2 ^ j₀ * φ.rIn :=
            mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ one_le_two (by omega)) φ.rIn_pos.le
    rw [φ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hball), sub_self, mul_zero]

end SymbolsAndBlocks

section BesovAndSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-! ### 2. Homogeneous Besov and Sobolev Seminorms -/

/-- The weighted dyadic norm sequence `j ↦ 2^{s j} ‖\dot\Delta_j f‖₂` for `f ∈ L²(E, F)`. -/
def homogBesovSeq (φ : ContDiffBump (0 : E)) (s : ℝ) (f : Lp F 2 (volume : Measure E)) : ℤ → ℝ :=
  fun j ↦ (2 : ℝ) ^ (s * (j : ℝ)) * ‖homogBlock F φ j f‖

/-- The extended homogeneous Besov seminorm `‖f‖_{\dot B^s_{2,r}} ∈ [0, ∞]`. -/
def homogBesovENorm (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    (f : Lp F 2 (volume : Measure E)) : ℝ≥0∞ := eLpNorm (homogBesovSeq φ s f) r Measure.count

/-- The real-valued homogeneous Besov seminorm `‖f‖_{\dot B^s_{2,r}} ∈ [0, ∞)`. -/
def homogBesovNorm (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    (f : Lp F 2 (volume : Measure E)) : ℝ := (homogBesovENorm φ s r f).toReal

/-- Membership predicate `f ∈ \dot B^s_{2,r}` on `L²(E, F)`. -/
def MemHomogBesov (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    (f : Lp F 2 (volume : Measure E)) : Prop := homogBesovENorm φ s r f ≠ ⊤

/-- The extended Fourier-weighted homogeneous Sobolev seminorm `‖f‖_{\dot H^s} ∈ [0, ∞]`. -/
def homogSobolevENorm (s : ℝ) (f : Lp F 2 (volume : Measure E)) : ℝ≥0∞ :=
  eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) 2 volume

/-- The real-valued Fourier-weighted homogeneous Sobolev seminorm `‖f‖_{\dot H^s} ∈ [0, ∞)`. -/
def homogSobolevNorm (s : ℝ) (f : Lp F 2 (volume : Measure E)) : ℝ := (homogSobolevENorm s f).toReal

@[simp] theorem homogBesovSeq_apply (φ : ContDiffBump (0 : E)) (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) (j : ℤ) :
    homogBesovSeq φ s f j = (2 : ℝ) ^ (s * (j : ℝ)) * ‖homogBlock F φ j f‖ := by rfl

theorem homogBesovSeq_nonneg (φ : ContDiffBump (0 : E)) (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) (j : ℤ) : 0 ≤ homogBesovSeq φ s f j :=
  mul_nonneg (by positivity) (norm_nonneg _)

theorem homogBesovENorm_def (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    (f : Lp F 2 (volume : Measure E)) :
    homogBesovENorm φ s r f = eLpNorm (homogBesovSeq φ s f) r Measure.count := by rfl

theorem homogBesovNorm_def (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    (f : Lp F 2 (volume : Measure E)) :
    homogBesovNorm φ s r f = (homogBesovENorm φ s r f).toReal := by rfl

theorem memHomogBesov_iff (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    (f : Lp F 2 (volume : Measure E)) : MemHomogBesov φ s r f ↔ homogBesovENorm φ s r f ≠ ⊤ :=
  Iff.rfl

theorem homogSobolevENorm_def (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    homogSobolevENorm s f =
      eLpNorm (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) 2 volume := by rfl

theorem homogSobolevNorm_def (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    homogSobolevNorm s f = (homogSobolevENorm s f).toReal := by rfl

theorem homogBesovNorm_nonneg (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    (f : Lp F 2 (volume : Measure E)) : 0 ≤ homogBesovNorm φ s r f := ENNReal.toReal_nonneg

theorem homogSobolevNorm_nonneg (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    0 ≤ homogSobolevNorm s f := ENNReal.toReal_nonneg

@[simp] theorem homogBesovSeq_zero (φ : ContDiffBump (0 : E)) (s : ℝ) :
    homogBesovSeq φ s (0 : Lp F 2 (volume : Measure E)) = 0 := by ext j; simp [homogBesovSeq]

@[simp] theorem homogBesovENorm_zero (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞) :
    homogBesovENorm φ s r (0 : Lp F 2 (volume : Measure E)) = 0 := by simp [homogBesovENorm_def]

@[simp] theorem homogBesovNorm_zero (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞) :
    homogBesovNorm φ s r (0 : Lp F 2 (volume : Measure E)) = 0 := by simp [homogBesovNorm_def]

@[simp] theorem homogSobolevENorm_zero (s : ℝ) :
    homogSobolevENorm s (0 : Lp F 2 (volume : Measure E)) = 0 := by
  rw [homogSobolevENorm_def]
  have hae : (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) •
      (𝓕 (0 : Lp F 2 (volume : Measure E)) : Lp F 2 volume) ξ) =ᵐ[volume] 0 := by
    rw [show 𝓕 (0 : Lp F 2 (volume : Measure E)) = 0 from (Lp.fourierTransformₗᵢ E F).map_zero]
    filter_upwards [Lp.coeFn_zero F 2 (volume : Measure E)] with ξ hξ
    rw [hξ, Pi.zero_apply, smul_zero]
  rw [eLpNorm_congr_ae hae]; simp

@[simp] theorem homogSobolevNorm_zero (s : ℝ) :
    homogSobolevNorm s (0 : Lp F 2 (volume : Measure E)) = 0 := by simp [homogSobolevNorm_def]

@[simp] theorem homogBesovSeq_smul (φ : ContDiffBump (0 : E)) (s : ℝ) (c : ℂ)
    (f : Lp F 2 (volume : Measure E)) :
    homogBesovSeq φ s (c • f) = fun j ↦ ‖c‖ * homogBesovSeq φ s f j := by
  ext j; simp only [homogBesovSeq_apply, map_smul, norm_smul]; ring

@[simp] theorem homogBesovENorm_smul (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞) (c : ℂ)
    (f : Lp F 2 (volume : Measure E)) :
    homogBesovENorm φ s r (c • f) = ‖c‖ₑ * homogBesovENorm φ s r f := by
  rw [homogBesovENorm_def, homogBesovENorm_def, homogBesovSeq_smul,
    show (fun j ↦ ‖c‖ * homogBesovSeq φ s f j) = ‖c‖ • homogBesovSeq φ s f from rfl,
    eLpNorm_const_smul]; simp [eNorm_eq_nnNorm]

@[simp] theorem homogBesovNorm_smul (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞) (c : ℂ)
    (f : Lp F 2 (volume : Measure E)) :
    homogBesovNorm φ s r (c • f) = ‖c‖ * homogBesovNorm φ s r f := by
  rw [homogBesovNorm_def, homogBesovNorm_def, homogBesovENorm_smul, ENNReal.toReal_mul,
    eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]

@[simp] theorem homogSobolevENorm_smul (s : ℝ) (c : ℂ) (f : Lp F 2 (volume : Measure E)) :
    homogSobolevENorm s (c • f) = ‖c‖ₑ * homogSobolevENorm s f := by
  rw [homogSobolevENorm_def, homogSobolevENorm_def]
  have hae : (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) • (𝓕 (c • f) : Lp F 2 volume) ξ) =ᵐ[volume]
      c • fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ := by
    rw [show 𝓕 (c • f) = c • 𝓕 f from (Lp.fourierTransformₗᵢ E F).map_smul c f]
    filter_upwards [Lp.coeFn_smul c (𝓕 f)] with ξ hξ
    rw [hξ, Pi.smul_apply, Pi.smul_apply, smul_comm]
  rw [eLpNorm_congr_ae hae, eLpNorm_const_smul]

@[simp] theorem homogSobolevNorm_smul (s : ℝ) (c : ℂ) (f : Lp F 2 (volume : Measure E)) :
    homogSobolevNorm s (c • f) = ‖c‖ * homogSobolevNorm s f := by
  rw [homogSobolevNorm_def, homogSobolevNorm_def, homogSobolevENorm_smul, ENNReal.toReal_mul,
    toReal_eNorm]

@[simp] theorem homogBesovENorm_neg (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    (f : Lp F 2 (volume : Measure E)) : homogBesovENorm φ s r (-f) = homogBesovENorm φ s r f := by
  simpa using homogBesovENorm_smul φ s r (-1 : ℂ) f

@[simp] theorem homogBesovNorm_neg (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    (f : Lp F 2 (volume : Measure E)) : homogBesovNorm φ s r (-f) = homogBesovNorm φ s r f := by
  simp [homogBesovNorm_def]

@[simp] theorem homogSobolevENorm_neg (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    homogSobolevENorm s (-f) = homogSobolevENorm s f := by
  simpa using homogSobolevENorm_smul s (-1 : ℂ) f

@[simp] theorem homogSobolevNorm_neg (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    homogSobolevNorm s (-f) = homogSobolevNorm s f := by simp [homogSobolevNorm_def]

/-- Triangle inequality for the extended homogeneous Besov seminorm (`1 ≤ r`). -/
theorem homogBesovENorm_add_le (φ : ContDiffBump (0 : E)) (s : ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (f g : Lp F 2 (volume : Measure E)) :
    homogBesovENorm φ s r (f + g) ≤ homogBesovENorm φ s r f + homogBesovENorm φ s r g := by
  rw [homogBesovENorm_def, homogBesovENorm_def, homogBesovENorm_def]
  refine (eLpNorm_mono_real Measurable.of_discrete.aestronglyMeasurable fun j ↦ ?_).trans
    (eLpNorm_add_le hr)
  rw [Real.norm_of_nonneg (homogBesovSeq_nonneg ..)]
  simp only [Pi.add_apply, homogBesovSeq_apply, map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

/-- Triangle inequality for the real homogeneous Besov seminorm (`1 ≤ r`) on `MemHomogBesov`. -/
theorem homogBesovNorm_add_le (φ : ContDiffBump (0 : E)) (s : ℝ) {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f g : Lp F 2 (volume : Measure E)} (hf : MemHomogBesov φ s r f)
    (hg : MemHomogBesov φ s r g) :
    homogBesovNorm φ s r (f + g) ≤ homogBesovNorm φ s r f + homogBesovNorm φ s r g := by
  rw [homogBesovNorm_def, homogBesovNorm_def, homogBesovNorm_def, ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (homogBesovENorm_add_le φ s hr f g)

theorem MemHomogBesov.zero (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞) :
    MemHomogBesov φ s r (0 : Lp F 2 (volume : Measure E)) := by simp [MemHomogBesov]

theorem MemHomogBesov.smul {φ : ContDiffBump (0 : E)} {s : ℝ} {r : ℝ≥0∞}
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomogBesov φ s r f) (c : ℂ) :
    MemHomogBesov φ s r (c • f) := by
  rw [memHomogBesov_iff, homogBesovENorm_smul]; exact ENNReal.mul_ne_top (by simp) hf

theorem MemHomogBesov.neg {φ : ContDiffBump (0 : E)} {s : ℝ} {r : ℝ≥0∞}
    {f : Lp F 2 (volume : Measure E)} (hf : MemHomogBesov φ s r f) :
    MemHomogBesov φ s r (-f) := by simpa using hf.smul (-1 : ℂ)

theorem MemHomogBesov.add {φ : ContDiffBump (0 : E)} {s : ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f g : Lp F 2 (volume : Measure E)} (hf : MemHomogBesov φ s r f)
    (hg : MemHomogBesov φ s r g) : MemHomogBesov φ s r (f + g) := by
  rw [memHomogBesov_iff, ← lt_top_iff_ne_top] at hf hg ⊢
  exact (homogBesovENorm_add_le φ s hr f g).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)

theorem MemHomogBesov.sub {φ : ContDiffBump (0 : E)} {s : ℝ} {r : ℝ≥0∞} (hr : 1 ≤ r)
    {f g : Lp F 2 (volume : Measure E)} (hf : MemHomogBesov φ s r f)
    (hg : MemHomogBesov φ s r g) : MemHomogBesov φ s r (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hr hg.neg

theorem homogBesovENorm_top_eq_iSup (φ : ContDiffBump (0 : E)) (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    homogBesovENorm φ s ∞ f = ⨆ j : ℤ, ‖homogBesovSeq φ s f j‖ₑ := by
  rw [homogBesovENorm_def, eLpNorm_exponent_top Measurable.of_discrete.aestronglyMeasurable,
    eLpNormEssSup_count]

theorem homogBesovENorm_one_eq_tsum (φ : ContDiffBump (0 : E)) (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    homogBesovENorm φ s 1 f = ∑' j : ℤ, ‖homogBesovSeq φ s f j‖ₑ := by
  rw [homogBesovENorm_def,
    eLpNorm_one_eq_lintegral_eNorm Measurable.of_discrete.aestronglyMeasurable, lintegral_count]

theorem homogBesovENorm_two_eq_tsum (φ : ContDiffBump (0 : E)) (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    homogBesovENorm φ s 2 f = (∑' j : ℤ, ‖homogBesovSeq φ s f j‖ₑ ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  rw [homogBesovENorm_def,
    eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) Measurable.of_discrete.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, lintegral_count]; simp

theorem enorm_homogBesovSeq_le (φ : ContDiffBump (0 : E)) (s : ℝ) {r : ℝ≥0∞} (hr : r ≠ 0)
    (f : Lp F 2 (volume : Measure E)) (j : ℤ) :
    ‖homogBesovSeq φ s f j‖ₑ ≤ homogBesovENorm φ s r f :=
  eNorm_le_eLpNorm_count (homogBesovSeq φ s f) j hr

theorem homogBesovSeq_le_homogBesovNorm (φ : ContDiffBump (0 : E)) (s : ℝ) {r : ℝ≥0∞}
    (hr : r ≠ 0) {f : Lp F 2 (volume : Measure E)} (hf : MemHomogBesov φ s r f) (j : ℤ) :
    homogBesovSeq φ s f j ≤ homogBesovNorm φ s r f := by
  have h := ENNReal.toReal_mono hf (enorm_homogBesovSeq_le φ s hr f j)
  rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm,
    Real.norm_of_nonneg (homogBesovSeq_nonneg ..)] at h

/-- Monotonicity of `eLpNorm · r Measure.count` on `ℤ → ℝ` in the exponent `r` (`0 < r₁ ≤ r₂`). -/
theorem eLpNorm_count_anti_exponent (a : ℤ → ℝ) {r₁ r₂ : ℝ≥0∞} (hr₁ : r₁ ≠ 0) (hr : r₁ ≤ r₂) :
    eLpNorm a r₂ Measure.count ≤ eLpNorm a r₁ Measure.count := by
  have ha : AEStronglyMeasurable a Measure.count := Measurable.of_discrete.aestronglyMeasurable
  rcases eq_or_ne r₂ ∞ with rfl | hr₂_top
  · rw [eLpNorm_exponent_top ha, eLpNormEssSup_count]
    exact iSup_le fun i ↦ eNorm_le_eLpNorm_count a i hr₁
  have hr₁_top : r₁ ≠ ∞ := ne_top_of_le_ne_top hr₂_top hr
  have hr₂_ne0 : r₂ ≠ 0 := (pos_iff_ne_zero.2 hr₁ |>.trans_le hr).ne'
  have h1pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁ hr₁_top
  have h12 : r₁.toReal ≤ r₂.toReal := ENNReal.toReal_mono hr₂_top hr
  have h2pos : 0 < r₂.toReal := h1pos.trans_le h12
  rw [eLpNorm_eq_eLpNorm' hr₂_ne0 hr₂_top ha, eLpNorm_eq_eLpNorm' hr₁ hr₁_top ha,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, lintegral_count, lintegral_count]
  set M : ℝ≥0∞ := (∑' i, ‖a i‖ₑ ^ r₁.toReal) ^ (1 / r₁.toReal)
  have hle_M : ∀ i, ‖a i‖ₑ ≤ M := fun i ↦ by
    have := eNorm_le_eLpNorm_count a i hr₁
    rwa [eLpNorm_eq_eLpNorm' hr₁ hr₁_top ha, eLpNorm'_eq_lintegral_eNorm, lintegral_count] at this
  rcases eq_or_ne M 0 with hM0 | hM0
  · have hzero : ∀ i, ‖a i‖ₑ = 0 := fun i ↦ le_antisymm ((hle_M i).trans_eq hM0) bot_le
    rw [show (∑' i, ‖a i‖ₑ ^ r₂.toReal) = 0 by simp [hzero, ENNReal.zero_rpow_of_pos h2pos],
      ENNReal.zero_rpow_of_pos (by positivity)]; exact bot_le
  rcases eq_or_ne M ∞ with hMtop | hMtop
  · rw [hMtop]; exact le_top
  have hsum : ∑' i, ‖a i‖ₑ ^ r₂.toReal ≤ M ^ r₂.toReal := by
    calc ∑' i, ‖a i‖ₑ ^ r₂.toReal
        ≤ ∑' i, M ^ (r₂.toReal - r₁.toReal) * ‖a i‖ₑ ^ r₁.toReal := tsum_le_tsum fun i ↦ by
            have hadd : r₂.toReal = (r₂.toReal - r₁.toReal) + r₁.toReal :=
              (sub_add_cancel r₂.toReal r₁.toReal).symm
            conv_lhs => rw [hadd]
            rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 h12) h1pos.le]
            exact mul_le_mul_of_nonneg_right
              (ENNReal.rpow_le_rpow (hle_M i) (sub_nonneg.2 h12)) bot_le
      _ = M ^ (r₂.toReal - r₁.toReal) * M ^ r₁.toReal := by
            rw [ENNReal.tsum_mul_left]; congr 1; dsimp only [M]
            rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ h1pos.ne', ENNReal.rpow_one]
      _ = M ^ r₂.toReal := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 h12) h1pos.le, sub_add_cancel]
  exact (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ h2pos.ne', ENNReal.rpow_one])

/-- Translation invariance of `eLpNorm · r Measure.count` on `ℤ → ℝ`. -/
theorem eLpNorm_comp_add_count (g : ℤ → ℝ) (r : ℝ≥0∞) (m : ℤ) :
    eLpNorm (fun j : ℤ ↦ g (j + m)) r Measure.count = eLpNorm g r Measure.count := by
  have ha : AEStronglyMeasurable (fun j : ℤ ↦ g (j + m)) Measure.count :=
    Measurable.of_discrete.aestronglyMeasurable
  have hg : AEStronglyMeasurable g Measure.count := Measurable.of_discrete.aestronglyMeasurable
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [eLpNorm_exponent_zero ha, eLpNorm_exponent_zero hg]
  rcases eq_or_ne r ∞ with rfl | hrtop
  · rw [eLpNorm_exponent_top ha, eLpNorm_exponent_top hg, eLpNormEssSup_count, eLpNormEssSup_count]
    exact Equiv.iSup_comp (Equiv.addRight m) (g := fun j ↦ ‖g j‖ₑ)
  rw [eLpNorm_eq_eLpNorm' hr0 hrtop ha, eLpNorm_eq_eLpNorm' hr0 hrtop hg,
    eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm, lintegral_count, lintegral_count]
  congr 1; exact (Equiv.addRight m).tsum_eq fun j ↦ ‖g j‖ₑ ^ r.toReal

/-- **Monotonicity in the fine summability exponent `r`** (`0 < r₁ ≤ r₂ ≤ ∞`). -/
theorem homogBesovENorm_anti_exponent (φ : ContDiffBump (0 : E)) (s : ℝ) {r₁ r₂ : ℝ≥0∞}
    (hr₁ : r₁ ≠ 0) (hr : r₁ ≤ r₂) (f : Lp F 2 (volume : Measure E)) :
    homogBesovENorm φ s r₂ f ≤ homogBesovENorm φ s r₁ f := by
  rw [homogBesovENorm_def, homogBesovENorm_def]
  exact eLpNorm_count_anti_exponent (homogBesovSeq φ s f) hr₁ hr

theorem MemHomogBesov.mono_exponent {φ : ContDiffBump (0 : E)} {s : ℝ} {r₁ r₂ : ℝ≥0∞}
    (hr₁ : r₁ ≠ 0) (hr : r₁ ≤ r₂) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomogBesov φ s r₁ f) : MemHomogBesov φ s r₂ f :=
  ne_top_of_le_ne_top hf (homogBesovENorm_anti_exponent φ s hr₁ hr f)

/-- **Monotonicity of real homogeneous Besov seminorms in `r`**. -/
theorem homogBesovNorm_anti_exponent (φ : ContDiffBump (0 : E)) (s : ℝ) {r₁ r₂ : ℝ≥0∞}
    (hr₁ : r₁ ≠ 0) (hr : r₁ ≤ r₂) {f : Lp F 2 (volume : Measure E)}
    (hf : MemHomogBesov φ s r₁ f) : homogBesovNorm φ s r₂ f ≤ homogBesovNorm φ s r₁ f :=
  ENNReal.toReal_mono hf (homogBesovENorm_anti_exponent φ s hr₁ hr f)

/-! ### 3. Plancherel–Littlewood–Paley Equivalence `\dot B^s_{2,2} ≃ \dot H^s` -/

/-- The weighted Fourier transform `ξ ↦ ‖ξ‖^s • (𝓕 f) ξ` is a.e. strongly measurable. -/
theorem aestronglyMeasurable_rpow_smul_fourier (s : ℝ) (f : Lp F 2 (volume : Measure E)) :
    AEStronglyMeasurable (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) volume :=
  (Complex.continuous_ofReal.measurable.comp
    (continuous_norm.measurable.pow_const s)).aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable (𝓕 f))

/-- Triangle inequality for the extended homogeneous Sobolev seminorm. -/
theorem homogSobolevENorm_add_le (s : ℝ) (f g : Lp F 2 (volume : Measure E)) :
    homogSobolevENorm s (f + g) ≤ homogSobolevENorm s f + homogSobolevENorm s g := by
  rw [homogSobolevENorm_def, homogSobolevENorm_def, homogSobolevENorm_def]
  have hae : (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) • (𝓕 (f + g) : Lp F 2 volume) ξ) =ᵐ[volume]
      (fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) +
        fun ξ : E ↦ ((‖ξ‖ ^ s : ℝ) : ℂ) • (𝓕 g : Lp F 2 volume) ξ := by
    rw [show 𝓕 (f + g) = 𝓕 f + 𝓕 g from (Lp.fourierTransformₗᵢ E F).map_add f g]
    filter_upwards [Lp.coeFn_add (𝓕 f) (𝓕 g)] with ξ hξ
    rw [hξ, Pi.add_apply, Pi.add_apply, smul_add]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_add_le one_le_two

/-- **Plancherel–Littlewood–Paley equivalence (`\dot B^s_{2,2} ≃ \dot H^s`)** in extended form. -/
theorem exists_homogBesovENorm_two_equiv_homogSobolevENorm [Nontrivial E]
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ c₁ c₂ : ℝ≥0, 0 < c₁ ∧ 0 < c₂ ∧ ∀ f : Lp F 2 (volume : Measure E),
      (c₁ : ℝ≥0∞) * homogSobolevENorm s f ≤ homogBesovENorm φ s 2 f ∧
      homogBesovENorm φ s 2 f ≤ (c₂ : ℝ≥0∞) * homogSobolevENorm s f := by
  obtain ⟨L, hL1, hL⟩ := littlewoodPaley_sum_sq_bounds φ
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := rpow_norm_equiv_two_rpow_on_support φ s
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
  set c₁ : ℝ≥0 := ⟨a₁ / Real.sqrt L, by positivity⟩
  set c₂ : ℝ≥0 := ⟨a₂ * Real.sqrt L, by positivity⟩
  refine ⟨c₁, c₂, by change (0 : ℝ) < a₁ / Real.sqrt L; positivity,
    by change (0 : ℝ) < a₂ * Real.sqrt L; positivity, fun f ↦ ?_⟩
  have hsob_sq : homogSobolevENorm s f =
      (∫⁻ ξ : E, ENNReal.ofReal (‖ξ‖ ^ (2 * s)) * ‖(𝓕 f : Lp F 2 volume) ξ‖ₑ ^ (2 : ℝ) ∂volume) ^
        ((1 : ℝ) / 2) := by
    rw [homogSobolevENorm_def,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (aestronglyMeasurable_rpow_smul_fourier s f),
      eLpNorm'_eq_lintegral_eNorm]; simp only [ENNReal.toReal_ofNat]
    refine congrArg (· ^ ((1 : ℝ) / 2)) (lintegral_congr fun ξ ↦ ?_)
    have hξ0 : 0 ≤ ‖ξ‖ ^ s := Real.rpow_nonneg (norm_nonneg ξ) s
    rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      show ‖((‖ξ‖ ^ s : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (‖ξ‖ ^ s) by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hξ0],
      ENNReal.ofReal_rpow_of_nonneg hξ0 (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (norm_nonneg ξ), mul_comm s 2]
  have hblock_sq : ∀ j : ℤ, ‖homogBesovSeq φ s f j‖ₑ ^ (2 : ℝ) =
      ∫⁻ ξ : E, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ)) * (φ.littlewoodPaley j ξ) ^ 2) *
        ‖(𝓕 f : Lp F 2 volume) ξ‖ₑ ^ (2 : ℝ) ∂volume := fun j ↦ by
    have hnorm : ‖homogBlock F φ j f‖ₑ =
        eLpNorm (𝓕 (homogBlock F φ j f) : Lp F 2 volume) 2 volume := by
      rw [← Lp.eNorm_def, eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      congr 1; ext; exact (Lp.norm_fourier_eq _).symm
    have hseq : ‖homogBesovSeq φ s f j‖ₑ =
        ENNReal.ofReal ((2 : ℝ) ^ (s * (j : ℝ))) * ‖homogBlock F φ j f‖ₑ := by
      rw [homogBesovSeq_apply, ← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)),
        ENNReal.ofReal_mul (by positivity), ofReal_norm]
    rw [hseq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hnorm,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _),
      eLpNorm'_eq_lintegral_eNorm]; simp only [ENNReal.toReal_ofNat]
    have h2pow : ENNReal.ofReal ((2 : ℝ) ^ (s * (j : ℝ))) ^ (2 : ℝ) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ))) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul zero_le_two]; congr 2; ring
    rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
      h2pow, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_lpSMul (r := 2) (littlewoodPaleySymbol φ j) (𝓕 f),
      littlewoodPaleySymbol_coeFn φ j] with ξ h1 h2
    rw [fourier_homogBlock, h1, Pi.smul_apply', h2, eNorm_smul,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      show ‖(φ.littlewoodPaley j ξ : ℂ)‖ₑ = ENNReal.ofReal |φ.littlewoodPaley j ξ| by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs],
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
      sq_abs, ← ENNReal.ofReal_mul (by positivity)]
  have hbesov_eq : homogBesovENorm φ s 2 f =
      (∫⁻ ξ : E, (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ)) *
        (φ.littlewoodPaley j ξ) ^ 2)) * ‖(𝓕 f : Lp F 2 volume) ξ‖ₑ ^ (2 : ℝ) ∂volume) ^
        ((1 : ℝ) / 2) := by
    rw [homogBesovENorm_two_eq_tsum]; congr 1; simp_rw [hblock_sq]
    have hmeas_j : ∀ j : ℤ, AEMeasurable (fun ξ : E ↦
        ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ)) * (φ.littlewoodPaley j ξ) ^ 2) *
          ‖(𝓕 f : Lp F 2 volume) ξ‖ₑ ^ (2 : ℝ)) volume := fun j ↦
      (ENNReal.continuous_ofReal.comp (continuous_const.mul
        ((φ.contDiff_littlewoodPaley (n := 0) j).continuous.pow 2))).measurable.aemeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 f)).eNorm.pow_const (2 : ℝ))
    rw [← lintegral_tsum hmeas_j]
    exact lintegral_congr fun ξ ↦ ENNReal.tsum_mul_right
  have hpt : ∀ᵐ ξ ∂(volume : Measure E),
      ENNReal.ofReal ((c₁ : ℝ) ^ 2) * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) ≤
        ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ)) * (φ.littlewoodPaley j ξ) ^ 2) ∧
      ∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ (2 * s * (j : ℝ)) * (φ.littlewoodPaley j ξ) ^ 2) ≤
        ENNReal.ofReal ((c₂ : ℝ) ^ 2) * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) := by
    filter_upwards [Measure.ae_ne (volume : Measure E) 0] with ξ hξ
    obtain ⟨hsumm, hLlo, hLhi⟩ := hL ξ hξ
    have hsq_ξ : (‖ξ‖ ^ s) ^ 2 = ‖ξ‖ ^ (2 * s) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ξ), mul_comm s 2]
    have hsq_2 : ∀ j : ℤ, ((2 : ℝ) ^ (s * (j : ℝ))) ^ 2 = (2 : ℝ) ^ (2 * s * (j : ℝ)) := fun j ↦ by
      rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]; ring_nf
    have hsum_mul : ∀ b : ℝ, 0 ≤ b →
        ∑' j : ℤ, ENNReal.ofReal (b * ‖ξ‖ ^ (2 * s) * (φ.littlewoodPaley j ξ) ^ 2) =
        ENNReal.ofReal (b * ‖ξ‖ ^ (2 * s)) *
          ENNReal.ofReal (∑' j : ℤ, (φ.littlewoodPaley j ξ) ^ 2) := fun b hb ↦ by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ sq_nonneg _) hsumm, ← ENNReal.tsum_mul_left]
      congr 1; ext j; rw [← ENNReal.ofReal_mul (mul_nonneg hb (Real.rpow_nonneg (norm_nonneg ξ) _))]
    constructor
    · calc ENNReal.ofReal ((c₁ : ℝ) ^ 2) * ENNReal.ofReal (‖ξ‖ ^ (2 * s))
          = ENNReal.ofReal (a₁ ^ 2 * ‖ξ‖ ^ (2 * s)) * ENNReal.ofReal ((1 : ℝ) / L) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            change (a₁ / Real.sqrt L) ^ 2 * _ = _
            rw [div_pow, Real.sq_sqrt hLpos.le]; ring
        _ ≤ ENNReal.ofReal (a₁ ^ 2 * ‖ξ‖ ^ (2 * s)) *
              ENNReal.ofReal (∑' j : ℤ, (φ.littlewoodPaley j ξ) ^ 2) := by gcongr
        _ = ∑' j : ℤ, ENNReal.ofReal (a₁ ^ 2 * ‖ξ‖ ^ (2 * s) * (φ.littlewoodPaley j ξ) ^ 2) :=
            (hsum_mul _ (sq_nonneg _)).symm
        _ ≤ _ := tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal <| by
            by_cases hj : φ.littlewoodPaley j ξ = 0
            · rw [hj]; simp
            · have hsq := pow_le_pow_left₀
                (mul_nonneg ha₁.le (Real.rpow_nonneg (norm_nonneg ξ) s)) (ha j ξ hj).1 2
              rw [mul_pow, hsq_ξ, hsq_2] at hsq
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · calc _ ≤ ∑' j : ℤ, ENNReal.ofReal (a₂ ^ 2 * ‖ξ‖ ^ (2 * s) * (φ.littlewoodPaley j ξ) ^ 2) :=
            tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal <| by
              by_cases hj : φ.littlewoodPaley j ξ = 0
              · rw [hj]; simp
              · have hsq := pow_le_pow_left₀ (by positivity) (ha j ξ hj).2 2
                rw [mul_pow, hsq_ξ, hsq_2] at hsq
                exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        _ = ENNReal.ofReal (a₂ ^ 2 * ‖ξ‖ ^ (2 * s)) *
              ENNReal.ofReal (∑' j : ℤ, (φ.littlewoodPaley j ξ) ^ 2) := hsum_mul _ (sq_nonneg _)
        _ ≤ ENNReal.ofReal (a₂ ^ 2 * ‖ξ‖ ^ (2 * s)) * ENNReal.ofReal (L : ℝ) := by gcongr
        _ = ENNReal.ofReal ((c₂ : ℝ) ^ 2) * ENNReal.ofReal (‖ξ‖ ^ (2 * s)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            change _ = (a₂ * Real.sqrt L) ^ 2 * _
            rw [mul_pow, Real.sq_sqrt hLpos.le]; ring
  have hfactor : ∀ (c : ℝ≥0) (I : ℝ≥0∞),
      ((ENNReal.ofReal ((c : ℝ) ^ 2) * I) ^ ((1 : ℝ) / 2)) = (c : ℝ≥0∞) * I ^ ((1 : ℝ) / 2) :=
    fun c I ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (sq_nonneg (c : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        Real.rpow_div_two_eq_sqrt _ (sq_nonneg _), Real.rpow_one,
        Real.sqrt_sq c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [hsob_sq, hbesov_eq]
  refine ⟨?_, ?_⟩
  · rw [← hfactor c₁, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    filter_upwards [hpt] with ξ hξ; rw [← mul_assoc]; gcongr; exact hξ.1
  · rw [← hfactor c₂, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
    filter_upwards [hpt] with ξ hξ; rw [← mul_assoc]; gcongr; exact hξ.2

/-- **Plancherel–Littlewood–Paley equivalence (`\dot B^s_{2,2} ≃ \dot H^s`)** in real form. -/
theorem exists_homogBesovNorm_two_equiv_homogSobolevNorm [Nontrivial E]
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ f : Lp F 2 (volume : Measure E),
      (MemHomogBesov φ s 2 f ↔ homogSobolevENorm s f ≠ ⊤) ∧
      c₁ * homogSobolevNorm s f ≤ homogBesovNorm φ s 2 f ∧
      homogBesovNorm φ s 2 f ≤ c₂ * homogSobolevNorm s f := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := exists_homogBesovENorm_two_equiv_homogSobolevENorm (F := F) φ s
  refine ⟨c₁, c₂, hc₁, hc₂, fun f ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h f
  have hiff : MemHomogBesov φ s 2 f ↔ homogSobolevENorm s f ≠ ⊤ := by
    refine ⟨fun hb htop ↦ ?_,
      fun hs ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hs) hhi⟩
    rw [htop, ENNReal.mul_top (by exact_mod_cast hc₁.ne')] at hlo; exact hb (top_unique hlo)
  refine ⟨hiff, ?_, ?_⟩
  · by_cases hs : homogSobolevENorm s f = ⊤
    · simp [homogSobolevNorm_def, hs, homogBesovNorm_nonneg]
    · simpa [homogBesovNorm_def, homogSobolevNorm_def, ENNReal.toReal_mul] using
        ENNReal.toReal_mono (hiff.2 hs) hlo
  · by_cases hs : homogSobolevENorm s f = ⊤
    · have hb : homogBesovENorm φ s 2 f = ⊤ := by by_contra hne; exact (hiff.1 hne) hs
      simp [homogBesovNorm_def, homogSobolevNorm_def, hs, hb]
    · simpa [homogBesovNorm_def, homogSobolevNorm_def, ENNReal.toReal_mul] using
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hs) hhi

/-! ### 4. Exact Bridge Between `L²(E, F)` and `𝓢'(E, F)` -/

/-- **Bridge for homogeneous Littlewood–Paley blocks:** the `L²` block `homogBlock F φ j f`
coincides in `𝓢'(E, F)` with `TemperedDistribution.homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F))`. -/
@[simp] theorem toTemperedDistribution_homogBlock (φ : ContDiffBump (0 : E)) (j : ℤ)
    (f : Lp F 2 (volume : Measure E)) :
    (homogBlock F φ j f : 𝓢'(E, F)) =
      TemperedDistribution.homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) := by
  rw [homogBlock_def, TemperedDistribution.homLittlewoodPaleyBlock_apply]
  exact (Lp.fourierMultiplierCLM_toTemperedDistribution_eq f
    (φ.hasTemperateGrowth_ofReal_littlewoodPaley j) _).symm

/-- **Bridge for homogeneous low-pass cutoffs:** the `L²` low-pass operator `homogLowPass F φ j₀ f`
coincides in `𝓢'(E, F)` with `TemperedDistribution.homLowFreqCutoff F φ j₀ (f : 𝓢'(E, F))`. -/
@[simp] theorem toTemperedDistribution_homogLowPass (φ : ContDiffBump (0 : E)) (j₀ : ℤ)
    (f : Lp F 2 (volume : Measure E)) :
    (homogLowPass F φ j₀ f : 𝓢'(E, F)) =
      TemperedDistribution.homLowFreqCutoff F φ j₀ (f : 𝓢'(E, F)) := by
  have htg : (fun ξ : E ↦ (φ (((2 : ℝ) ^ j₀)⁻¹ • ξ) : ℂ)).HasTemperateGrowth :=
    ((φ.hasCompactSupport.comp_smul (inv_ne_zero (zpow_ne_zero j₀ two_ne_zero))).comp_left
      Complex.ofReal_zero).hasTemperateGrowth
      (Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (contDiff_const_smul _)))
  rw [homogLowPass_def, TemperedDistribution.homLowFreqCutoff_apply]
  exact (Lp.fourierMultiplierCLM_toTemperedDistribution_eq f htg _).symm

/-- **Bridge for homogeneous high-pass remainders:** `homogHighPass F φ j₀ f` coincides in
`𝓢'(E, F)` with `(f : 𝓢'(E, F)) - TemperedDistribution.homLowFreqCutoff F φ j₀ (f : 𝓢'(E, F))`. -/
@[simp] theorem toTemperedDistribution_homogHighPass (φ : ContDiffBump (0 : E)) (j₀ : ℤ)
    (f : Lp F 2 (volume : Measure E)) :
    (homogHighPass F φ j₀ f : 𝓢'(E, F)) =
      (f : 𝓢'(E, F)) - TemperedDistribution.homLowFreqCutoff F φ j₀ (f : 𝓢'(E, F)) := by
  rw [homogHighPass_def, sub_apply, ContinuousLinearMap.id_apply, Lp.toTemperedDistribution_sub,
    toTemperedDistribution_homogLowPass]

/-- Equivalence between `Memℓp a r` and `eLpNorm a r Measure.count ≠ ⊤` (`r ≠ 0`). -/
theorem memℓp_iff_eLpNorm_count_ne_top {a : ℤ → ℝ} {r : ℝ≥0∞} (hr : r ≠ 0) :
    Memℓp a r ↔ eLpNorm a r Measure.count ≠ ⊤ := by
  have hmeas : AEStronglyMeasurable a Measure.count := Measurable.of_discrete.aestronglyMeasurable
  rcases eq_or_ne r ∞ with rfl | hr_top
  · rw [memℓp_infty_iff, eLpNorm_exponent_top hmeas, eLpNormEssSup_count]
    refine ⟨fun ⟨B, hB⟩ ↦ ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top
      (iSup_le fun j ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB ⟨j, rfl⟩)),
      fun hfin ↦ ⟨(⨆ j : ℤ, ‖a j‖ₑ).toReal, ?_⟩⟩
    rintro _ ⟨j, rfl⟩; dsimp only; rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hfin (le_iSup (fun i : ℤ ↦ ‖a i‖ₑ) j)
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr hr_top
    rw [memℓp_gen_iff hr_pos, eLpNorm_eq_eLpNorm' hr hr_top hmeas,
      eLpNorm'_eq_lintegral_eNorm, lintegral_count]
    refine ⟨fun hsum ↦ ?_, fun hfin ↦ ?_⟩
    · have heq : (∑' j : ℤ, ‖a j‖ₑ ^ r.toReal) = ENNReal.ofReal (∑' j : ℤ, ‖a j‖ ^ r.toReal) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
        exact tsum_congr fun j ↦ by
          rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
      rw [heq]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
    · have htsum_ne : (∑' j : ℤ, ‖a j‖ₑ ^ r.toReal) ≠ ⊤ := fun htop ↦
        hfin (by rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.2 hr_pos)])
      refine summable_of_sum_le (fun _ ↦ by positivity) (c := (∑' j : ℤ, ‖a j‖ₑ ^ r.toReal).toReal)
        fun S ↦ (le_of_eq ?_).trans (ENNReal.toReal_mono htsum_ne (sum_le_tsum S))
      rw [ENNReal.toReal_sum fun _ _ ↦ ENNReal.rpow_ne_top_of_nonneg hr_pos.le eNorm_ne_top]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← ENNReal.toReal_rpow, toReal_eNorm]

/-- **Bridge for homogeneous Besov membership (`r ≠ 0`):** for every `f ∈ L²(E, F)`, `s : ℝ`, and
`r ≠ 0`, `MemHomogBesov φ s r f` holds if and only if `(f : 𝓢'(E, F)).MemHomBesov φ s 2 r`. -/
theorem memHomogBesov_iff_memHomBesov (φ : ContDiffBump (0 : E)) (s : ℝ) {r : ℝ≥0∞} (hr : r ≠ 0)
    (f : Lp F 2 (volume : Measure E)) :
    MemHomogBesov φ s r f ↔ (f : 𝓢'(E, F)).MemHomBesov φ s 2 r := by
  rw [memHomogBesov_iff, homogBesovENorm_def, ← memℓp_iff_eLpNorm_count_ne_top hr,
    TemperedDistribution.memHomBesov_iff]
  refine ⟨fun hmem ↦ ⟨fun j ↦ homogBlock F φ j f,
    fun j ↦ (toTemperedDistribution_homogBlock φ j f).symm, hmem⟩, fun ⟨g, hg, hmem⟩ ↦ ?_⟩
  have hfg (j : ℤ) : homogBlock F φ j f = g j :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        toTemperedDistribution_homogBlock] using hg j
  exact hmem.mono fun j ↦ by rw [homogBesovSeq_apply, hfg j, Real.norm_of_nonneg (by positivity)]

/-- Count-measure `eLpNorm` identity for the dyadic block norm sequence of `u ∈ \dot B^s_{2,r}`. -/
theorem _root_.TemperedDistribution.eLpNorm_count_eq_ofReal_homBesovSeminorm
    (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] {u : 𝓢'(E, F)}
    {f : ℤ → Lp F 2 (volume : Measure E)}
    (hf : ∀ j : ℤ, TemperedDistribution.homLittlewoodPaleyBlock F φ j u = f j)
    (hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * (j : ℝ)) * ‖f j‖) r) :
    eLpNorm (fun j : ℤ ↦ (2 : ℝ) ^ (s * (j : ℝ)) * ‖f j‖) r Measure.count =
      ENNReal.ofReal (TemperedDistribution.homBesovSeminorm φ s 2 r u) := by
  set a : ℤ → ℝ := fun j ↦ (2 : ℝ) ^ (s * (j : ℝ)) * ‖f j‖
  have ha_nn (j : ℤ) : 0 ≤ a j := by positivity
  have hmeas : AEStronglyMeasurable a Measure.count := Measurable.of_discrete.aestronglyMeasurable
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne r ∞ with rfl | hr_top
  · rw [TemperedDistribution.homBesovSeminorm_eq_ciSup hf hmem, eLpNorm_exponent_top hmeas,
      eLpNormEssSup_count]
    obtain ⟨B, hB⟩ := memℓp_infty_iff.1 hmem
    have hb : BddAbove (Set.range a) :=
      ⟨B, by rintro _ ⟨j, rfl⟩; exact (Real.le_norm_self _).trans (hB ⟨j, rfl⟩)⟩
    have hfin : (⨆ i : ℤ, ‖a i‖ₑ) ≠ ⊤ :=
      ne_top_of_le_ne_top (b := ENNReal.ofReal B) ENNReal.ofReal_ne_top
        (iSup_le fun i ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB ⟨i, rfl⟩))
    refine le_antisymm (iSup_le fun j ↦ ?_) ((ENNReal.ofReal_le_iff_le_toReal hfin).2 ?_)
    · rw [← ofReal_norm, Real.norm_of_nonneg (ha_nn j)]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hb j)
    · refine ciSup_le fun j ↦ ?_
      have h := ENNReal.toReal_mono hfin (le_iSup (fun i : ℤ ↦ ‖a i‖ₑ) j)
      rwa [toReal_eNorm, Real.norm_of_nonneg (ha_nn j)] at h
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    rw [TemperedDistribution.homBesovSeminorm_eq_tsum_rpow hr_top hf hmem,
      eLpNorm_eq_eLpNorm' hr0 hr_top hmeas, eLpNorm'_eq_lintegral_eNorm, lintegral_count]
    have hsum : Summable fun j : ℤ ↦ (a j) ^ r.toReal :=
      ((memℓp_gen_iff hr_pos).1 hmem).congr fun j ↦ by rw [Real.norm_of_nonneg (ha_nn j)]
    have htsum : (∑' j : ℤ, ‖a j‖ₑ ^ r.toReal) = ENNReal.ofReal (∑' j : ℤ, (a j) ^ r.toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.rpow_nonneg (ha_nn j) _) hsum]
      exact tsum_congr fun j ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (ha_nn j),
          ← ENNReal.ofReal_rpow_of_nonneg (ha_nn j) hr_pos.le]
    rw [htsum, ← ENNReal.ofReal_rpow_of_nonneg
      (tsum_nonneg fun j ↦ Real.rpow_nonneg (ha_nn j) _) (by positivity)]

/-- Criterion for `u ∈ \dot B^s_{2,r}` and `homBesovSeminorm φ s 2 r u ≤ M` from a count-measure
`eLpNorm` bound on its `L²` block norms. -/
theorem _root_.TemperedDistribution.memHomBesov_and_seminorm_le_of_eLpNorm_le
    (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] {u : 𝓢'(E, F)}
    {f : ℤ → Lp F 2 (volume : Measure E)}
    (hf : ∀ j : ℤ, TemperedDistribution.homLittlewoodPaleyBlock F φ j u = f j) {M : ℝ}
    (hM : 0 ≤ M) (hle : eLpNorm (fun j : ℤ ↦ (2 : ℝ) ^ (s * (j : ℝ)) * ‖f j‖) r Measure.count ≤
      ENNReal.ofReal M) :
    u.MemHomBesov φ s 2 r ∧ TemperedDistribution.homBesovSeminorm φ s 2 r u ≤ M := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hmem : Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * (j : ℝ)) * ‖f j‖) r :=
    (memℓp_iff_eLpNorm_count_ne_top hr0).2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
  exact ⟨TemperedDistribution.memHomBesov_iff.2 ⟨f, hf, hmem⟩, (ENNReal.ofReal_le_ofReal_iff hM).1
    ((TemperedDistribution.eLpNorm_count_eq_ofReal_homBesovSeminorm φ s r hf hmem).symm.trans_le
      hle)⟩

/-- **Monotonicity of `homBesovSeminorm` in the fine exponent `r`** (`1 ≤ r₁ ≤ r₂ ≤ ∞`). -/
theorem _root_.TemperedDistribution.homBesovSeminorm_anti_exponent (φ : ContDiffBump (0 : E))
    (s : ℝ) {r₁ r₂ : ℝ≥0∞} [Fact (1 ≤ r₁)] [Fact (1 ≤ r₂)] (hr : r₁ ≤ r₂) {u : 𝓢'(E, F)}
    (hu : u.MemHomBesov φ s 2 r₁) :
    u.MemHomBesov φ s 2 r₂ ∧
      TemperedDistribution.homBesovSeminorm φ s 2 r₂ u ≤
        TemperedDistribution.homBesovSeminorm φ s 2 r₁ u := by
  obtain ⟨f, hf, hmem₁⟩ := TemperedDistribution.memHomBesov_iff.1 hu
  refine TemperedDistribution.memHomBesov_and_seminorm_le_of_eLpNorm_le φ s r₂ hf
    (TemperedDistribution.homBesovSeminorm_nonneg u) ?_
  exact (eLpNorm_count_anti_exponent _ (zero_lt_one.trans_le Fact.out).ne' hr).trans_eq
    (TemperedDistribution.eLpNorm_count_eq_ofReal_homBesovSeminorm φ s r₁ hf hmem₁)

/-- **Exact bridge for homogeneous Besov seminorms (`1 ≤ r`):** for every `f ∈ L²(E, F)` and
`1 ≤ r ≤ ∞`, `homogBesovNorm φ s r f = TemperedDistribution.homBesovSeminorm φ s 2 r (f : 𝓢'(E, F))`
(including when `f ∉ \dot B^s_{2,r}`, where both totalized seminorms equal `0`). -/
theorem homogBesovNorm_eq_homBesovSeminorm (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] (f : Lp F 2 (volume : Measure E)) :
    homogBesovNorm φ s r f = TemperedDistribution.homBesovSeminorm φ s 2 r (f : 𝓢'(E, F)) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  by_cases hf : MemHomogBesov φ s r f
  · have hmem : Memℓp (homogBesovSeq φ s f) r := (memℓp_iff_eLpNorm_count_ne_top hr0).2 hf
    have hblk (j : ℤ) :
        TemperedDistribution.homLittlewoodPaleyBlock F φ j (f : 𝓢'(E, F)) = homogBlock F φ j f :=
      (toTemperedDistribution_homogBlock φ j f).symm
    rw [homogBesovNorm_def, homogBesovENorm_def]
    change (eLpNorm (fun j : ℤ ↦ (2 : ℝ) ^ (s * (j : ℝ)) * ‖homogBlock F φ j f‖) r
      Measure.count).toReal = _
    rw [TemperedDistribution.eLpNorm_count_eq_ofReal_homBesovSeminorm φ s r hblk hmem,
      ENNReal.toReal_ofReal (TemperedDistribution.homBesovSeminorm_nonneg _)]
  · have htop : homogBesovENorm φ s r f = ⊤ := by by_contra hne; exact hf hne
    rw [homogBesovNorm_def, htop, ENNReal.toReal_top,
      TemperedDistribution.homBesovSeminorm_of_not_mem
        (mt (memHomogBesov_iff_memHomBesov φ s hr0 f).2 hf)]

/-- When `MemHomogBesov φ s r f` (`1 ≤ r`), the extended Besov seminorm is `ENNReal.ofReal` of the
distributional Besov seminorm. -/
theorem homogBesovENorm_eq_ofReal_homBesovSeminorm (φ : ContDiffBump (0 : E)) (s : ℝ) (r : ℝ≥0∞)
    [Fact (1 ≤ r)] {f : Lp F 2 (volume : Measure E)} (hf : MemHomogBesov φ s r f) :
    homogBesovENorm φ s r f =
      ENNReal.ofReal (TemperedDistribution.homBesovSeminorm φ s 2 r (f : 𝓢'(E, F))) := by
  rw [← homogBesovNorm_eq_homBesovSeminorm, homogBesovNorm_def, ENNReal.ofReal_toReal hf]

end BesovAndSobolev

end MeasureTheory.Lp

/-! ### 5. Distributional Homogeneous Sobolev Space `\dot H^s` on `𝓢'(E, F)` -/

namespace TemperedDistribution

section HomSobolev

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- Membership in the **distributional `L²`-based homogeneous Sobolev space** `\dot H^s(E; F)`,
defined on `𝓢'(E, F)` via `u.MemHomBesov φ s 2 2` (independent of `φ` by `MemHomSobolev.of_bump`,
and equivalent on `L²(E, F)` to `Lp.homogSobolevENorm s f ≠ ⊤` by Plancherel). -/
def MemHomSobolev (φ : ContDiffBump (0 : E)) (s : ℝ) (u : 𝓢'(E, F)) : Prop :=
  u.MemHomBesov φ s 2 2

/-- The **distributional homogeneous Sobolev seminorm** `‖u‖_{\dot H^s}` on `𝓢'(E, F)`, equal to
`homBesovSeminorm φ s 2 2 u` (`0` outside `\dot H^s`). -/
def homSobolevSeminorm (φ : ContDiffBump (0 : E)) (s : ℝ) (u : 𝓢'(E, F)) : ℝ :=
  homBesovSeminorm φ s 2 2 u

theorem memHomSobolev_def (φ : ContDiffBump (0 : E)) (s : ℝ) (u : 𝓢'(E, F)) :
    u.MemHomSobolev φ s ↔ u.MemHomBesov φ s 2 2 := by rfl

theorem homSobolevSeminorm_def (φ : ContDiffBump (0 : E)) (s : ℝ) (u : 𝓢'(E, F)) :
    homSobolevSeminorm φ s u = homBesovSeminorm φ s 2 2 u := by rfl

@[simp, grind =] theorem memHomSobolev_iff {φ : ContDiffBump (0 : E)} {s : ℝ} {u : 𝓢'(E, F)} :
    u.MemHomSobolev φ s ↔ ∃ f : ℤ → Lp F 2 (volume : Measure E),
      (∀ j : ℤ, homLittlewoodPaleyBlock F φ j u = f j) ∧
        Memℓp (fun j : ℤ ↦ (2 : ℝ) ^ (s * j) * ‖f j‖) 2 := memHomBesov_iff

theorem MemHomSobolev.zero {φ : ContDiffBump (0 : E)} {s : ℝ} :
    (0 : 𝓢'(E, F)).MemHomSobolev φ s := MemHomBesov.zero

theorem MemHomSobolev.add {φ : ContDiffBump (0 : E)} {s : ℝ} {u v : 𝓢'(E, F)}
    (hu : u.MemHomSobolev φ s) (hv : v.MemHomSobolev φ s) : (u + v).MemHomSobolev φ s :=
  MemHomBesov.add hu hv

theorem MemHomSobolev.smul {φ : ContDiffBump (0 : E)} {s : ℝ} {u : 𝓢'(E, F)}
    (hu : u.MemHomSobolev φ s) (c : ℂ) : (c • u).MemHomSobolev φ s := MemHomBesov.smul hu c

theorem MemHomSobolev.neg {φ : ContDiffBump (0 : E)} {s : ℝ} {u : 𝓢'(E, F)}
    (hu : u.MemHomSobolev φ s) : (-u).MemHomSobolev φ s := MemHomBesov.neg hu

theorem MemHomSobolev.sub {φ : ContDiffBump (0 : E)} {s : ℝ} {u v : 𝓢'(E, F)}
    (hu : u.MemHomSobolev φ s) (hv : v.MemHomSobolev φ s) : (u - v).MemHomSobolev φ s :=
  MemHomBesov.sub hu hv

theorem homSobolevSeminorm_nonneg (φ : ContDiffBump (0 : E)) (s : ℝ) (u : 𝓢'(E, F)) :
    0 ≤ homSobolevSeminorm φ s u := homBesovSeminorm_nonneg u

@[simp] theorem homSobolevSeminorm_zero (φ : ContDiffBump (0 : E)) (s : ℝ) :
    homSobolevSeminorm φ s (0 : 𝓢'(E, F)) = 0 := homBesovSeminorm_zero

@[simp] theorem homSobolevSeminorm_smul (φ : ContDiffBump (0 : E)) (s : ℝ) (c : ℂ) (u : 𝓢'(E, F)) :
    homSobolevSeminorm φ s (c • u) = ‖c‖ * homSobolevSeminorm φ s u := homBesovSeminorm_smul c u

@[simp] theorem homSobolevSeminorm_neg (φ : ContDiffBump (0 : E)) (s : ℝ) (u : 𝓢'(E, F)) :
    homSobolevSeminorm φ s (-u) = homSobolevSeminorm φ s u := homBesovSeminorm_neg u

theorem homSobolevSeminorm_of_not_mem {φ : ContDiffBump (0 : E)} {s : ℝ} {u : 𝓢'(E, F)}
    (hu : ¬ u.MemHomSobolev φ s) : homSobolevSeminorm φ s u = 0 := homBesovSeminorm_of_not_mem hu

theorem homSobolevSeminorm_add_le {φ : ContDiffBump (0 : E)} {s : ℝ} {u v : 𝓢'(E, F)}
    (hu : u.MemHomSobolev φ s) (hv : v.MemHomSobolev φ s) :
    homSobolevSeminorm φ s (u + v) ≤ homSobolevSeminorm φ s u + homSobolevSeminorm φ s v :=
  homBesovSeminorm_add_le hu hv

theorem homSobolevSeminorm_sub_le {φ : ContDiffBump (0 : E)} {s : ℝ} {u v : 𝓢'(E, F)}
    (hu : u.MemHomSobolev φ s) (hv : v.MemHomSobolev φ s) :
    homSobolevSeminorm φ s (u - v) ≤ homSobolevSeminorm φ s u + homSobolevSeminorm φ s v :=
  homBesovSeminorm_sub_le hu hv

/-- **Independence of the bump function** for `MemHomSobolev`. -/
theorem MemHomSobolev.of_bump {φ : ContDiffBump (0 : E)} {s : ℝ} {u : 𝓢'(E, F)}
    (hu : u.MemHomSobolev φ s) (φ' : ContDiffBump (0 : E)) : u.MemHomSobolev φ' s :=
  MemHomBesov.of_bump hu φ'

/-- **Quantitative bump-equivalence** for `homSobolevSeminorm`. -/
theorem exists_homSobolevSeminorm_le_of_bump (φ φ' : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : 𝓢'(E, F)}, u.MemHomSobolev φ s →
      u.MemHomSobolev φ' s ∧ homSobolevSeminorm φ' s u ≤ C * homSobolevSeminorm φ s u :=
  let ⟨C, hC, h⟩ := exists_homBesovSeminorm_le_of_bump (F := F) φ φ' s; ⟨C, hC, fun hu ↦ h hu⟩

/-- **Plancherel membership bridge on `L²(E, F)`:** `(f : 𝓢'(E, F)).MemHomSobolev φ s` holds if and
only if `Lp.homogSobolevENorm s f ≠ ⊤`. -/
theorem memHomSobolev_toTemperedDistribution_iff [Nontrivial E] (φ : ContDiffBump (0 : E)) (s : ℝ)
    (f : Lp F 2 (volume : Measure E)) :
    (f : 𝓢'(E, F)).MemHomSobolev φ s ↔ Lp.homogSobolevENorm s f ≠ ⊤ := by
  obtain ⟨_, _, _, _, hpl⟩ := Lp.exists_homogBesovNorm_two_equiv_homogSobolevNorm (F := F) φ s
  rw [memHomSobolev_def, ← Lp.memHomogBesov_iff_memHomBesov φ s two_ne_zero f]; exact (hpl f).1

/-- **Plancherel seminorm equivalence on `L²(E, F)`:** `homSobolevSeminorm φ s (f : 𝓢'(E, F))` is
two-sidedly equivalent to `Lp.homogSobolevNorm s f`. -/
theorem exists_homSobolevSeminorm_toTemperedDistribution_equiv [Nontrivial E]
    (φ : ContDiffBump (0 : E)) (s : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ f : Lp F 2 (volume : Measure E),
      ((f : 𝓢'(E, F)).MemHomSobolev φ s ↔ Lp.homogSobolevENorm s f ≠ ⊤) ∧
      c₁ * Lp.homogSobolevNorm s f ≤ homSobolevSeminorm φ s (f : 𝓢'(E, F)) ∧
      homSobolevSeminorm φ s (f : 𝓢'(E, F)) ≤ c₂ * Lp.homogSobolevNorm s f := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hpl⟩ := Lp.exists_homogBesovNorm_two_equiv_homogSobolevNorm (F := F) φ s
  refine ⟨c₁, c₂, hc₁, hc₂, fun f ↦ ?_⟩
  obtain ⟨_, hlo, hhi⟩ := hpl f; rw [Lp.homogBesovNorm_eq_homBesovSeminorm] at hlo hhi
  exact ⟨memHomSobolev_toTemperedDistribution_iff φ s f, hlo, hhi⟩

/-- **Distributional Fatou lower semicontinuity for `\dot H^s`:** if `uₖ → u₀` pointwise on
`𝓢(E, ℂ)` with `homSobolevSeminorm φ s (uₖ) ≤ M`, then `u₀ ∈ \dot H^s` and
`homSobolevSeminorm φ s u₀ ≤ M`. -/
theorem memHomSobolev_and_seminorm_le_of_tendsto (φ : ContDiffBump (0 : E)) {s : ℝ}
    {u : ℕ → 𝓢'(E, F)} {u₀ : 𝓢'(E, F)}
    (hu : ∀ ψ : 𝓢(E, ℂ), Tendsto (fun k ↦ u k ψ) atTop (𝓝 (u₀ ψ)))
    (hmem : ∀ k, (u k).MemHomSobolev φ s) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ k, homSobolevSeminorm φ s (u k) ≤ M) :
    u₀.MemHomSobolev φ s ∧ homSobolevSeminorm φ s u₀ ≤ M :=
  memHomBesov_and_seminorm_le_of_tendsto φ hu hmem hM hbound

/-- **Automatic `\mathcal{S}'_h` preservation under weak-* limits in `\dot H^s` (`s < dim E / 2`):**
if `uₖ → u₀` pointwise on `𝓢(E, ℂ)` with `IsHomRealized φ (uₖ)` and uniform `\dot H^s` bound, then
`IsHomRealized φ u₀`. -/
theorem isHomRealized_of_tendsto_of_homSobolevSeminorm_le (φ : ContDiffBump (0 : E)) {s : ℝ}
    (hs : s < (Module.finrank ℝ E : ℝ) / 2) {u : ℕ → 𝓢'(E, F)} {u₀ : 𝓢'(E, F)}
    (hu : ∀ ψ : 𝓢(E, ℂ), Tendsto (fun k ↦ u k ψ) atTop (𝓝 (u₀ ψ)))
    (hreal : ∀ k, IsHomRealized φ (u k)) (hmem : ∀ k, (u k).MemHomSobolev φ s)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ k, homSobolevSeminorm φ s (u k) ≤ M) :
    IsHomRealized φ u₀ :=
  isHomRealized_of_tendsto_of_homBesovSeminorm_le φ (p := 2) (q := 2)
    (by simpa [div_eq_mul_inv] using hs) hu hreal hmem hM hbound

end HomSobolev

end TemperedDistribution

/-! ### 6. Homogeneous Riesz Potential / Fractional Derivative `Λ^σ` on `L²(E, F)` -/

namespace MeasureTheory.Lp

section RieszPotential

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

private lemma memLp_rpow_smul_fourier_iff (σ : ℝ) (f : Lp F 2 (volume : Measure E)) :
    MemLp (fun ξ : E ↦ ((‖ξ‖ ^ σ : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) 2 volume ↔
      homogSobolevENorm σ f ≠ ⊤ := by
  rw [memLp_iff, homogSobolevENorm_def, lt_top_iff_ne_top]

/-- The **homogeneous Riesz potential / fractional derivative** `Λ^σ f = 𝓕⁻ (‖·‖^σ • 𝓕 f)` on
`L²(E, F)` when `homogSobolevENorm σ f ≠ ⊤`, and `0` otherwise. -/
def homogRieszPotential (σ : ℝ) (f : Lp F 2 (volume : Measure E)) : Lp F 2 (volume : Measure E) :=
  @dite _ (MemLp (fun ξ : E ↦ ((‖ξ‖ ^ σ : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) 2 volume)
    (Classical.propDecidable _) (fun h ↦ 𝓕⁻ (h.toLp _)) (fun _ ↦ 0)

theorem homogRieszPotential_def (σ : ℝ) (f : Lp F 2 (volume : Measure E)) :
    homogRieszPotential σ f =
      @dite _ (MemLp (fun ξ : E ↦ ((‖ξ‖ ^ σ : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) 2 volume)
        (Classical.propDecidable _) (fun h ↦ 𝓕⁻ (h.toLp _)) (fun _ ↦ 0) := by rfl

theorem homogRieszPotential_of_eq_top {σ : ℝ} {f : Lp F 2 (volume : Measure E)}
    (hf : homogSobolevENorm σ f = ⊤) : homogRieszPotential σ f = 0 := by
  have hnot : ¬ MemLp (fun ξ : E ↦ ((‖ξ‖ ^ σ : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) 2 volume :=
    fun h ↦ ((memLp_rpow_smul_fourier_iff σ f).1 h) hf
  rw [homogRieszPotential_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- On `{f | homogSobolevENorm σ f ≠ ⊤}`, `𝓕 (homogRieszPotential σ f)` equals `ξ ↦ ‖ξ‖^σ • (𝓕 f) ξ`
almost everywhere. -/
theorem fourier_homogRieszPotential_coeFn {σ : ℝ} {f : Lp F 2 (volume : Measure E)}
    (hf : homogSobolevENorm σ f ≠ ⊤) :
    (𝓕 (homogRieszPotential σ f) : Lp F 2 volume) =ᵐ[volume]
      fun ξ : E ↦ ((‖ξ‖ ^ σ : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ := by
  have hm : MemLp (fun ξ : E ↦ ((‖ξ‖ ^ σ : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) 2 volume :=
    (memLp_rpow_smul_fourier_iff σ f).2 hf
  rw [homogRieszPotential_def, dite_eq_left_of_eq_true (eq_true hm),
    FourierInvPair.fourier_fourierInv_eq]
  exact hm.coeFn_toLp

/-- **Plancherel norm identity for `Λ^σ`:** `‖homogRieszPotential σ f‖ = homogSobolevNorm σ f`
unconditionally (both equal `0` when `homogSobolevENorm σ f = ⊤`). -/
@[simp] theorem norm_homogRieszPotential (σ : ℝ) (f : Lp F 2 (volume : Measure E)) :
    ‖homogRieszPotential σ f‖ = homogSobolevNorm σ f := by
  by_cases hf : homogSobolevENorm σ f = ⊤
  · rw [homogRieszPotential_of_eq_top hf, norm_zero, homogSobolevNorm_def, hf, ENNReal.toReal_top]
  · rw [← Lp.norm_fourier_eq, Lp.norm_def,
      eLpNorm_congr_ae (fourier_homogRieszPotential_coeFn hf), ← homogSobolevENorm_def,
      ← homogSobolevNorm_def]

@[simp] theorem homogRieszPotential_zero (σ : ℝ) :
    homogRieszPotential σ (0 : Lp F 2 (volume : Measure E)) = 0 := by
  rw [← norm_eq_zero, norm_homogRieszPotential, homogSobolevNorm_zero]

@[simp] theorem homogRieszPotential_smul (σ : ℝ) (c : ℂ) (f : Lp F 2 (volume : Measure E)) :
    homogRieszPotential σ (c • f) = c • homogRieszPotential σ f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hf : homogSobolevENorm σ f = ⊤
    · have hcf : homogSobolevENorm σ (c • f) = ⊤ := by
        rw [homogSobolevENorm_smul, hf, ENNReal.mul_top (eNorm_ne_zero.2 hc)]
      rw [homogRieszPotential_of_eq_top hcf, homogRieszPotential_of_eq_top hf, smul_zero]
    · have hcf : homogSobolevENorm σ (c • f) ≠ ⊤ := by
        rw [homogSobolevENorm_smul]; exact ENNReal.mul_ne_top eNorm_ne_top hf
      apply (Lp.fourierTransformₗᵢ E F).injective; apply Lp.ext
      filter_upwards [fourier_homogRieszPotential_coeFn hcf,
        Lp.coeFn_smul c (𝓕 (homogRieszPotential σ f)),
        fourier_homogRieszPotential_coeFn hf, Lp.coeFn_smul c (𝓕 f)] with ξ h1 h2 h3 h4
      change (𝓕 (homogRieszPotential σ (c • f)) : Lp F 2 volume) ξ =
        (𝓕 (c • homogRieszPotential σ f) : Lp F 2 volume) ξ
      rw [show 𝓕 (c • homogRieszPotential σ f) = c • 𝓕 (homogRieszPotential σ f) from
          (Lp.fourierTransformₗᵢ E F).map_smul c _,
        show 𝓕 (c • f) = c • 𝓕 f from (Lp.fourierTransformₗᵢ E F).map_smul c f] at *
      rw [h1, h4, Pi.smul_apply, smul_comm, h2, Pi.smul_apply, h3]

theorem homogRieszPotential_add {σ : ℝ} {f g : Lp F 2 (volume : Measure E)}
    (hf : homogSobolevENorm σ f ≠ ⊤) (hg : homogSobolevENorm σ g ≠ ⊤) :
    homogRieszPotential σ (f + g) = homogRieszPotential σ f + homogRieszPotential σ g := by
  have hfg : homogSobolevENorm σ (f + g) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hf, hg⟩) (homogSobolevENorm_add_le σ f g)
  apply (Lp.fourierTransformₗᵢ E F).injective; apply Lp.ext
  filter_upwards [fourier_homogRieszPotential_coeFn hfg,
    Lp.coeFn_add (𝓕 (homogRieszPotential σ f)) (𝓕 (homogRieszPotential σ g)),
    fourier_homogRieszPotential_coeFn hf, fourier_homogRieszPotential_coeFn hg,
    Lp.coeFn_add (𝓕 f) (𝓕 g)] with ξ h1 h2 h3 h4 h5
  change (𝓕 (homogRieszPotential σ (f + g)) : Lp F 2 volume) ξ =
    (𝓕 (homogRieszPotential σ f + homogRieszPotential σ g) : Lp F 2 volume) ξ
  rw [show 𝓕 (homogRieszPotential σ f + homogRieszPotential σ g) =
      𝓕 (homogRieszPotential σ f) + 𝓕 (homogRieszPotential σ g) from
        (Lp.fourierTransformₗᵢ E F).map_add _ _,
    show 𝓕 (f + g) = 𝓕 f + 𝓕 g from (Lp.fourierTransformₗᵢ E F).map_add f g] at *
  rw [h1, h5, Pi.add_apply, smul_add, h2, Pi.add_apply, h3, h4]

/-- **Sobolev index shift under `Λ^σ`:** when `homogSobolevENorm σ f ≠ ⊤` on `[Nontrivial E]`,
`homogSobolevENorm s (homogRieszPotential σ f) = homogSobolevENorm (s + σ) f`. -/
theorem homogSobolevENorm_homogRieszPotential [Nontrivial E] (s : ℝ) {σ : ℝ}
    {f : Lp F 2 (volume : Measure E)} (hf : homogSobolevENorm σ f ≠ ⊤) :
    homogSobolevENorm s (homogRieszPotential σ f) = homogSobolevENorm (s + σ) f := by
  rw [homogSobolevENorm_def, homogSobolevENorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [fourier_homogRieszPotential_coeFn hf,
    Measure.ae_ne (volume : Measure E) 0] with ξ h1 hξ
  rw [h1, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.2 hξ)]

/-- **Exact inverse on `L²(E, F)`:** when `homogSobolevENorm σ f ≠ ⊤` on `[Nontrivial E]`,
`homogRieszPotential (-σ) (homogRieszPotential σ f) = f`. -/
theorem homogRieszPotential_neg_apply [Nontrivial E] {σ : ℝ} {f : Lp F 2 (volume : Measure E)}
    (hf : homogSobolevENorm σ f ≠ ⊤) :
    homogRieszPotential (-σ) (homogRieszPotential σ f) = f := by
  have hneg : homogSobolevENorm (-σ) (homogRieszPotential σ f) ≠ ⊤ := by
    rw [homogSobolevENorm_homogRieszPotential (-σ) hf, neg_add_cancel, homogSobolevENorm_def]
    have hae : (fun ξ : E ↦ ((‖ξ‖ ^ (0 : ℝ) : ℝ) : ℂ) • (𝓕 f : Lp F 2 volume) ξ) =ᵐ[volume]
        (𝓕 f : Lp F 2 volume) := Eventually.of_forall fun ξ ↦ by simp
    rw [eLpNorm_congr_ae hae]; exact Lp.eLpNorm_ne_top (𝓕 f)
  apply (Lp.fourierTransformₗᵢ E F).injective; apply Lp.ext
  filter_upwards [fourier_homogRieszPotential_coeFn hneg, fourier_homogRieszPotential_coeFn hf,
    Measure.ae_ne (volume : Measure E) 0] with ξ h1 h2 hξ
  change (𝓕 (homogRieszPotential (-σ) (homogRieszPotential σ f)) : Lp F 2 volume) ξ =
    (𝓕 f : Lp F 2 volume) ξ
  rw [h1, h2, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (norm_pos_iff.2 hξ),
    neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_smul]

end RieszPotential

end MeasureTheory.Lp

