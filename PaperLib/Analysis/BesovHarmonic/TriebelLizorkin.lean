module

public import PaperLib.Analysis.FunctionalSpaces.Basic
public import PaperLib.Analysis.FunctionalSpaces.BesselLift

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.Analysis.Distribution.TemperedDistribution.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Inhomogeneous Triebel–Lizorkin Spaces, Completeness, Diagonal Isometry, and Jaw Embeddings

Let `E` be a finite-dimensional real inner product space equipped with Lebesgue measure and let `F`
be a complex Banach space. Relative to a smooth radial bump `φ : ContDiffBump (0 : E)` generating
the inhomogeneous Littlewood–Paley blocks `(Δⱼ)_{j ≥ 0}`, this module develops inhomogeneous
Triebel–Lizorkin spaces under standard Lean axioms:

1. **Pointwise `ℓ^q` mixed norms and Banach space `F^s_{p, q}(E; F)`** (`1 ≤ p ≤ ∞`, `1 ≤ q ≤ ∞`):
   mixed sequence `TemperedDistribution.triebelMixedSeq`, membership
   `TemperedDistribution.MemTriebelMixedLp`, bundled Banach space
   `HarmonicAnalysis.TriebelLizorkinSpace F φ s p q` equipped with the mixed `L^p(ℓ^q_s)` norm
   (agreeing with `F^s_{p, q}(E; F)` from `PaperLib.Analysis.TriebelLizorkin.Basic` for
   `1 ≤ p < ∞`, and forming the mixed `L^∞(ℓ^q_s)` Banach space at `p = ∞`), continuous
   injective embeddings into `B^s_{p, ∞}(E; F)` and `𝓢'(E, F)`, Banach completeness
   `instCompleteSpace`, and continuous scale inclusions across `s' ≤ s`, `q ≤ q'` and `s' < s` for
   arbitrary fine indices `1 ≤ q, q' ≤ ∞`.
2. **Diagonal Besov isometry, diagonal Bessel lifting, and Minkowski jaw embeddings**
   (`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`):
   - linear isometry `HarmonicAnalysis.TriebelLizorkinSpace.equivBesovSpaceDiag :
     TriebelLizorkinSpace F φ s p p ≃ₗᵢ[ℂ] BesovSpace F φ s p p`;
   - diagonal Bessel-potential lifting isomorphism
     `HarmonicAnalysis.TriebelLizorkinSpace.besselPotentialDiagEquiv :
     TriebelLizorkinSpace F φ s p p ≃L[ℂ] TriebelLizorkinSpace F φ (s - t) p p`;
   - norm-`≤ 1` Minkowski jaw embeddings
     `BesovSpace F φ s p (min p q) →L[ℂ] TriebelLizorkinSpace F φ s p q →L[ℂ]
     BesovSpace F φ s p (max p q)` and nontriviality `nontrivial_of_lt_top` for nontrivial `F`.

The Littlewood–Paley–Lizorkin isomorphism `F^s_{p, 2} ≃L[ℂ] H^{s, p}`, `q = 2` Bessel lifting, and
homogeneous Riesz-potential Sobolev spaces `\dot{H}^{s, p}` with their square-function equivalence
live in the companion leaf `PaperLib.Analysis.BesovHarmonic.TriebelSobolev`.

## Main declarations

* `TemperedDistribution.triebelMixedSeq`, `TemperedDistribution.MemTriebelMixedLp`,
  `TemperedDistribution.MemTriebelMixedLp.toTriebelLizorkinSpace`.
* `HarmonicAnalysis.TriebelLizorkinSpace`,
  `HarmonicAnalysis.TriebelLizorkinSpace.instCompleteSpace`,
  `HarmonicAnalysis.TriebelLizorkinSpace.toBesovTopCLM`,
  `HarmonicAnalysis.TriebelLizorkinSpace.toDistrCLM`,
  `HarmonicAnalysis.TriebelLizorkinSpace.inclusionOfLE`,
  `HarmonicAnalysis.TriebelLizorkinSpace.inclusionOfLT`.
* `HarmonicAnalysis.TriebelLizorkinSpace.equivBesovSpaceDiag`,
  `HarmonicAnalysis.TriebelLizorkinSpace.besselPotentialDiagEquiv`,
  `TauCeti.BesovSpace.toTriebelLizorkinOfMinCLM`,
  `HarmonicAnalysis.TriebelLizorkinSpace.toBesovOfMaxCLM`,
  `HarmonicAnalysis.TriebelLizorkinSpace.nontrivial_of_lt_top`.
-/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Metric Module Set TemperedDistribution Topology
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal SchwartzMap

/-! ### 1. Pointwise `ℓ^q` Mixed Norms and Inhomogeneous Triebel–Lizorkin Membership -/

namespace TemperedDistribution

section TriebelMixedNorm

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

/-- Pointwise `ℓ^q(ℕ)` value (in `ℝ≥0∞`) of a sequence of `L^p(E; F)` functions `w : ℕ → Lp F p`:
at `q = ∞` this is `⨆ j, ‖w j x‖ₑ`, for `0 < q < ∞` it is
`(∑' j, ‖w j x‖ₑ ^ q.toReal) ^ (1 / q.toReal)`, and at `q = 0` it is `0`. -/
def triebelMixedSeq {p : ℝ≥0∞} (q : ℝ≥0∞) (w : ℕ → Lp F p (volume : Measure E)) (x : E) : ℝ≥0∞ :=
  if q = 0 then 0
  else if q = ∞ then ⨆ j : ℕ, ‖w j x‖ₑ
  else (∑' j : ℕ, ‖w j x‖ₑ ^ q.toReal) ^ (1 / q.toReal)

/-- Definitional formula for `TemperedDistribution.triebelMixedSeq`. -/
theorem triebelMixedSeq_def {p : ℝ≥0∞} (q : ℝ≥0∞) (w : ℕ → Lp F p (volume : Measure E)) (x : E) :
    triebelMixedSeq q w x =
      if q = 0 then 0
      else if q = ∞ then ⨆ j : ℕ, ‖w j x‖ₑ
      else (∑' j : ℕ, ‖w j x‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
  rfl

@[simp, grind =]
theorem triebelMixedSeq_top {p : ℝ≥0∞} (w : ℕ → Lp F p (volume : Measure E)) (x : E) :
    triebelMixedSeq ∞ w x = ⨆ j : ℕ, ‖w j x‖ₑ := by
  simp [triebelMixedSeq_def]

theorem triebelMixedSeq_of_ne {p q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ∞)
    (w : ℕ → Lp F p (volume : Measure E)) (x : E) :
    triebelMixedSeq q w x = (∑' j : ℕ, ‖w j x‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
  simp [triebelMixedSeq_def, hq0, hqt]

theorem aemeasurable_triebelMixedSeq {p : ℝ≥0∞} (q : ℝ≥0∞)
    (w : ℕ → Lp F p (volume : Measure E)) :
    AEMeasurable (triebelMixedSeq q w) (volume : Measure E) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [show triebelMixedSeq 0 w = 0 by ext x; simp [triebelMixedSeq_def]]
    exact aemeasurable_const
  rcases eq_or_ne q ∞ with rfl | hqt
  · have htop : triebelMixedSeq ∞ w = fun x ↦ ⨆ j : ℕ, ‖w j x‖ₑ :=
      funext (triebelMixedSeq_top w)
    rw [htop]
    exact AEMeasurable.iSup fun j ↦ (Lp.aestronglyMeasurable (w j)).eNorm
  · have hne : triebelMixedSeq q w = fun x ↦ (∑' j : ℕ, ‖w j x‖ₑ ^ q.toReal) ^ (1 / q.toReal) :=
      funext (triebelMixedSeq_of_ne hq0 hqt w)
    rw [hne]
    exact (AEMeasurable.tsum fun j ↦
      (Lp.aestronglyMeasurable (w j)).eNorm.pow_const q.toReal).pow_const (1 / q.toReal)

theorem le_triebelMixedSeq {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    (w : ℕ → Lp F p (volume : Measure E)) (j : ℕ) (x : E) :
    ‖w j x‖ₑ ≤ triebelMixedSeq q w x := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [triebelMixedSeq_top]
    exact le_iSup (fun k : ℕ ↦ ‖w k x‖ₑ) j
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    rw [triebelMixedSeq_of_ne hq0 hqt]
    calc ‖w j x‖ₑ = (‖w j x‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hqr.ne', ENNReal.rpow_one]
      _ ≤ (∑' k : ℕ, ‖w k x‖ₑ ^ q.toReal) ^ (1 / q.toReal) :=
          ENNReal.rpow_le_rpow
            (le_tsum (fun k : ℕ ↦ ‖w k x‖ₑ ^ q.toReal) j)
            (by positivity)

theorem triebelMixedSeq_zero_ae {p : ℝ≥0∞} (q : ℝ≥0∞) :
    triebelMixedSeq q (0 : ℕ → Lp F p (volume : Measure E)) =ᵐ[volume] 0 := by
  filter_upwards [Lp.coeFn_zero F p (volume : Measure E)] with x hx
  have hx0 : ((0 : Lp F p (volume : Measure E)) : E → F) x = 0 := hx
  rw [Pi.zero_apply]
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [triebelMixedSeq_def]
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [triebelMixedSeq_top]
    have hterm (j : ℕ) : ‖((0 : ℕ → Lp F p (volume : Measure E)) j : E → F) x‖ₑ = 0 := by
      rw [Pi.zero_apply, hx0, eNorm_zero]
    simp_rw [hterm]
    exact iSup_const
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    rw [triebelMixedSeq_of_ne hq0 hqt]
    have hterm (j : ℕ) : ‖((0 : ℕ → Lp F p (volume : Measure E)) j : E → F) x‖ₑ ^ q.toReal = 0 := by
      rw [Pi.zero_apply, hx0, eNorm_zero, ENNReal.zero_rpow_of_pos hqr]
    simp_rw [hterm]
    rw [tsum_zero, ENNReal.zero_rpow_of_pos (one_div_pos.2 hqr)]

theorem triebelMixedSeq_add_le_ae {p : ℝ≥0∞} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (w₁ w₂ : ℕ → Lp F p (volume : Measure E)) :
    triebelMixedSeq q (w₁ + w₂) ≤ᵐ[volume] triebelMixedSeq q w₁ + triebelMixedSeq q w₂ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  filter_upwards [ae_all_iff.2 fun j : ℕ ↦ Lp.coeFn_add (w₁ j) (w₂ j)] with x hx
  rw [Pi.add_apply]
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [triebelMixedSeq_top, triebelMixedSeq_top, triebelMixedSeq_top]
    refine iSup_le fun j ↦ ?_
    rw [Pi.add_apply, hx j, Pi.add_apply]
    exact (eNorm_add_le _ _).trans
      (add_le_add (le_iSup (fun k ↦ ‖w₁ k x‖ₑ) j) (le_iSup (fun k ↦ ‖w₂ k x‖ₑ) j))
  · have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt (Fact.out : 1 ≤ q)
    have hqr : 0 < q.toReal := zero_lt_one.trans_le hq1
    rw [triebelMixedSeq_of_ne hq0 hqt, triebelMixedSeq_of_ne hq0 hqt, triebelMixedSeq_of_ne hq0 hqt]
    calc (∑' j : ℕ, ‖(w₁ + w₂) j x‖ₑ ^ q.toReal) ^ (1 / q.toReal)
        ≤ (∑' j : ℕ, (‖w₁ j x‖ₑ + ‖w₂ j x‖ₑ) ^ q.toReal) ^ (1 / q.toReal) := by
          refine ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow ?_ hqr.le)
            (one_div_pos.2 hqr).le
          rw [Pi.add_apply, hx j, Pi.add_apply]
          exact eNorm_add_le _ _
      _ ≤ (∑' j : ℕ, ‖w₁ j x‖ₑ ^ q.toReal) ^ (1 / q.toReal) +
            (∑' j : ℕ, ‖w₂ j x‖ₑ ^ q.toReal) ^ (1 / q.toReal) :=
          ENNReal.Lp_add_le_tsum (fun j ↦ ‖w₁ j x‖ₑ) (fun j ↦ ‖w₂ j x‖ₑ) hq1

theorem triebelMixedSeq_mono_exponent {p q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] (hq : q₁ ≤ q₂)
    (w : ℕ → Lp F p (volume : Measure E)) (x : E) :
    triebelMixedSeq q₂ w x ≤ triebelMixedSeq q₁ w x := by
  have hq₁0 : q₁ ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq₂0 : q₂ ≠ 0 := (zero_lt_one.trans_le ((Fact.out : 1 ≤ q₁).trans hq)).ne'
  rcases eq_or_ne q₁ ∞ with rfl | hq₁t
  · obtain rfl : q₂ = ∞ := top_unique hq
    exact le_rfl
  have hq₁r : 0 < q₁.toReal := ENNReal.toReal_pos hq₁0 hq₁t
  rcases eq_or_ne q₂ ∞ with rfl | hq₂t
  · rw [triebelMixedSeq_top]
    exact iSup_le fun j ↦ le_triebelMixedSeq w j x
  · have hq₁₂ : q₁.toReal ≤ q₂.toReal := ENNReal.toReal_mono hq₂t hq
    rw [triebelMixedSeq_of_ne hq₂0 hq₂t, triebelMixedSeq_of_ne hq₁0 hq₁t]
    exact ENNReal.Lq_le_Lp_tsum (fun j ↦ ‖w j x‖ₑ) hq₁r hq₁₂

theorem eLpNorm_triebelMixedSeq_add_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (w₁ w₂ : ℕ → Lp F p (volume : Measure E)) :
    eLpNorm (triebelMixedSeq q (w₁ + w₂)) p (volume : Measure E) ≤
      eLpNorm (triebelMixedSeq q w₁) p (volume : Measure E) +
        eLpNorm (triebelMixedSeq q w₂) p (volume : Measure E) := by
  have hmono : eLpNorm (triebelMixedSeq q (w₁ + w₂)) p (volume : Measure E) ≤
      eLpNorm (triebelMixedSeq q w₁ + triebelMixedSeq q w₂) p (volume : Measure E) :=
    eLpNorm_mono_eNorm_ae (aemeasurable_triebelMixedSeq q _).aestronglyMeasurable
      ((triebelMixedSeq_add_le_ae q w₁ w₂).mono fun x hx ↦ by
        rw [eNorm_eq_self, eNorm_eq_self]
        exact hx)
  exact hmono.trans (eLpNorm_add_le Fact.out)

private theorem tsum_enorm_rpow_eq_ofReal {α : Type*} [NormedAddCommGroup α] {r : ℝ}
    (hr : 0 ≤ r) {f : ℕ → α} (hsum : Summable fun j : ℕ ↦ ‖f j‖ ^ r) :
    (∑' j : ℕ, ‖f j‖ₑ ^ r) = ENNReal.ofReal (∑' j : ℕ, ‖f j‖ ^ r) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact tsum_congr fun j ↦ by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr]

private theorem tsum_enorm_ne_top_of_summable {α : Type*} [NormedAddCommGroup α] {f : ℕ → α}
    (hsum : Summable fun n : ℕ ↦ ‖f n‖) : ∑' n : ℕ, ‖f n‖ₑ ≠ ∞ := by
  have heq : (∑' n : ℕ, ‖f n‖ₑ) = ENNReal.ofReal (∑' n : ℕ, ‖f n‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
    exact tsum_congr fun n ↦ (ofReal_norm (f n)).symm
  rw [heq]
  exact ENNReal.ofReal_ne_top

private theorem eLpNorm_tsum_le {r : ℝ≥0∞} (hr : 1 ≤ r) {g : ℕ → E → ℝ≥0∞}
    (hg : ∀ n, AEMeasurable (g n) (volume : Measure E)) :
    eLpNorm (fun x ↦ ∑' n : ℕ, g n x) r (volume : Measure E) ≤
      ∑' n : ℕ, eLpNorm (g n) r (volume : Measure E) := by
  let P : ℕ → E → ℝ≥0∞ := fun N x ↦ ∑ n ∈ Finset.range N, g n x
  have hP_sup (x : E) : (∑' n : ℕ, g n x) = ⨆ N : ℕ, P N x := ENNReal.tsum_eq_iSup_nat
  simp_rw [hP_sup]
  rw [eLpNorm_iSup_eq_iSup_eLpNorm (fun N ↦ Finset.aemeasurable_fun_sum _ fun n _ ↦ hg n)
    (.of_forall fun x N M hNM ↦ Finset.sum_le_sum_of_subset (Finset.range_mono hNM))]
  refine iSup_le fun N ↦ ?_
  rw [show (fun x ↦ ∑ n ∈ Finset.range N, g n x) = ∑ n ∈ Finset.range N, g n by ext x; simp]
  exact (eLpNorm_sum_le hr).trans (sum_le_tsum (Finset.range N))

private theorem eLpNorm_tsum_triebelMixedSeq_le {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {g : ℕ → ℕ → Lp F p (volume : Measure E)}
    (hg_sum :
      Summable fun n : ℕ ↦ (eLpNorm (triebelMixedSeq q (g n)) p (volume : Measure E)).toReal)
    (hg_fin : ∀ n : ℕ, eLpNorm (triebelMixedSeq q (g n)) p (volume : Measure E) < ∞) :
    eLpNorm (fun x ↦ ∑' n : ℕ, triebelMixedSeq q (g n) x) p (volume : Measure E) ≤
      ENNReal.ofReal (∑' n : ℕ, (eLpNorm (triebelMixedSeq q (g n)) p volume).toReal) := by
  refine (eLpNorm_tsum_le Fact.out fun n ↦ aemeasurable_triebelMixedSeq q (g n)).trans_eq ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hg_sum]
  exact tsum_congr fun n ↦ (ENNReal.ofReal_toReal (hg_fin n).ne).symm

private theorem triebelMixedSeq_tsum_le_ae [CompleteSpace F] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℕ → ℕ → Lp F p (volume : Measure E)}
    (hg_enorm : ∀ j : ℕ, ∑' n : ℕ, ‖g n j‖ₑ ≠ ∞) :
    ∀ᵐ x ∂(volume : Measure E),
      triebelMixedSeq q (fun j ↦ ∑' n : ℕ, g n j) x ≤
        ∑' n : ℕ, triebelMixedSeq q (g n) x := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  filter_upwards [ae_all_iff.2 fun j : ℕ ↦ Lp.hasSum_coeFn_tsum (hg_enorm j)] with x hx
  have hpt (j : ℕ) : ‖(∑' n : ℕ, g n j : Lp F p (volume : Measure E)) x‖ₑ ≤
      ∑' n : ℕ, ‖g n j x‖ₑ := by
    have hlim : Tendsto (fun N : ℕ ↦ ‖∑ n ∈ Finset.range N, g n j x‖ₑ) atTop
        (𝓝 ‖(∑' n : ℕ, g n j : Lp F p (volume : Measure E)) x‖ₑ) :=
      (continuous_eNorm.tendsto _).comp (hx j).tendsto_sum_nat
    exact le_of_tendsto' hlim fun N ↦
      (eNorm_sum_le _ _).trans (sum_le_tsum (Finset.range N))
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [triebelMixedSeq_top]
    refine iSup_le fun j ↦ (hpt j).trans (tsum_le_tsum fun n ↦ ?_)
    rw [triebelMixedSeq_top]
    exact le_iSup (fun k ↦ ‖g n k x‖ₑ) j
  · have hq1 : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt (Fact.out : 1 ≤ q)
    have hqr : 0 < q.toReal := zero_lt_one.trans_le hq1
    rw [triebelMixedSeq_of_ne hq0 hqt]
    have hstep1 :
        (∑' j : ℕ, ‖(∑' n : ℕ, g n j : Lp F p (volume : Measure E)) x‖ₑ ^ q.toReal) ^
            (1 / q.toReal) ≤
          (∑' j : ℕ, (∑' n : ℕ, ‖g n j x‖ₑ) ^ q.toReal) ^ (1 / q.toReal) :=
      ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow (hpt j) hqr.le)
        (one_div_pos.2 hqr).le
    have hstep2 :
        (∑' j : ℕ, (∑' n : ℕ, ‖g n j x‖ₑ) ^ q.toReal) ^ (1 / q.toReal) ≤
          ∑' n : ℕ, triebelMixedSeq q (g n) x := by
      have hfinN (N : ℕ) :
          (∑' j : ℕ, (∑ n ∈ Finset.range N, ‖g n j x‖ₑ) ^ q.toReal) ^ (1 / q.toReal) ≤
            ∑ n ∈ Finset.range N, triebelMixedSeq q (g n) x := by
        induction N with
        | zero =>
          have h0_sum : (∑' _j : ℕ, (0 : ℝ≥0∞) ^ q.toReal) = 0 := by
            simp [ENNReal.zero_rpow_of_pos hqr]
          simp only [Finset.range_zero, Finset.sum_empty, h0_sum,
            ENNReal.zero_rpow_of_pos (one_div_pos.2 hqr), le_rfl]
        | succ N ih =>
          simp_rw [Finset.sum_range_succ]
          calc (∑' j : ℕ, (∑ n ∈ Finset.range N, ‖g n j x‖ₑ + ‖g N j x‖ₑ) ^ q.toReal) ^
                (1 / q.toReal)
              ≤ (∑' j : ℕ, (∑ n ∈ Finset.range N, ‖g n j x‖ₑ) ^ q.toReal) ^ (1 / q.toReal) +
                  (∑' j : ℕ, ‖g N j x‖ₑ ^ q.toReal) ^ (1 / q.toReal) :=
                ENNReal.Lp_add_le_tsum _ _ hq1
            _ ≤ ∑ n ∈ Finset.range N, triebelMixedSeq q (g n) x + triebelMixedSeq q (g N) x := by
                rw [← triebelMixedSeq_of_ne hq0 hqt]
                exact add_le_add ih le_rfl
      have htsum_sup :
          ∑' j : ℕ, (∑' n : ℕ, ‖g n j x‖ₑ) ^ q.toReal =
            ⨆ N : ℕ, ∑' j : ℕ, (∑ n ∈ Finset.range N, ‖g n j x‖ₑ) ^ q.toReal := by
        have h_count : ∑' j : ℕ, (∑' n : ℕ, ‖g n j x‖ₑ) ^ q.toReal =
            ∫⁻ j : ℕ, (⨆ N : ℕ, (∑ n ∈ Finset.range N, ‖g n j x‖ₑ) ^ q.toReal) ∂Measure.count := by
          rw [lintegral_count]
          refine tsum_congr fun j ↦ ?_
          rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hqr]
        rw [h_count, lintegral_iSup
          (fun N ↦ Measurable.of_discrete)
          (fun N₁ N₂ hN j ↦ ENNReal.rpow_le_rpow
            (Finset.sum_le_sum_of_subset (Finset.range_mono hN)) hqr.le)]
        simp_rw [lintegral_count]
      rw [htsum_sup, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hqr)]
      exact iSup_le fun N ↦ (hfinN N).trans (sum_le_tsum (Finset.range N))
    exact hstep1.trans hstep2

private theorem eLpNorm_triebelMixedSeq_tsum_le [CompleteSpace F] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] {g : ℕ → ℕ → Lp F p (volume : Measure E)}
    (hg_enorm : ∀ j : ℕ, ∑' n : ℕ, ‖g n j‖ₑ ≠ ∞)
    (hg_sum :
      Summable fun n : ℕ ↦ (eLpNorm (triebelMixedSeq q (g n)) p (volume : Measure E)).toReal)
    (hg_fin : ∀ n : ℕ, eLpNorm (triebelMixedSeq q (g n)) p (volume : Measure E) < ∞) :
    eLpNorm (triebelMixedSeq q (fun j ↦ ∑' n : ℕ, g n j)) p (volume : Measure E) ≤
      ENNReal.ofReal (∑' n : ℕ, (eLpNorm (triebelMixedSeq q (g n)) p volume).toReal) :=
  (eLpNorm_mono_eNorm_ae (aemeasurable_triebelMixedSeq q _).aestronglyMeasurable
    ((triebelMixedSeq_tsum_le_ae hg_enorm).mono fun _ hx ↦ by
      rw [eNorm_eq_self, eNorm_eq_self]; exact hx)).trans
    (eLpNorm_tsum_triebelMixedSeq_le hg_sum hg_fin)

private theorem eLpNorm_triebelMixedSeq_diag {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_ne_top : p ≠ ∞)
    (w : ℕ → Lp F p (volume : Measure E)) :
    eLpNorm (triebelMixedSeq p w) p (volume : Measure E) =
      (∑' j : ℕ, ‖w j‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top
    (aemeasurable_triebelMixedSeq p w).aestronglyMeasurable]
  have hbody : (fun x : E ↦ ‖triebelMixedSeq p w x‖ₑ ^ p.toReal) =
      fun x : E ↦ ∑' j : ℕ, ‖w j x‖ₑ ^ p.toReal := by
    ext x
    rw [eNorm_eq_self, triebelMixedSeq_of_ne hp0 hp_ne_top, ← ENNReal.rpow_mul,
      one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
  rw [hbody, lintegral_tsum fun j ↦ (Lp.aestronglyMeasurable (w j)).eNorm.pow_const p.toReal]
  congr 1
  refine tsum_congr fun j ↦ ?_
  rw [Lp.eNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top (Lp.aestronglyMeasurable (w j)),
    ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]

private theorem eLpNorm_triebelMixedSeq_le_of_le {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp_ne_top : p ≠ ∞) (hqp : q ≤ p) (w : ℕ → Lp F p (volume : Measure E)) :
    eLpNorm (triebelMixedSeq q w) p (volume : Measure E) ≤
      (∑' j : ℕ, ‖w j‖ₑ ^ q.toReal) ^ (1 / q.toReal) := by
  have hqt : q ≠ ∞ := (hqp.trans_lt hp_ne_top.lt_top).ne
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
  have hq_le_p : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_ne_top hqp
  set r : ℝ≥0∞ := ENNReal.ofReal (p.toReal / q.toReal)
  have hr1 : 1 ≤ r := ENNReal.one_le_ofReal.2 ((one_le_div hqr).2 hq_le_p)
  have hrt : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hrr : r.toReal = p.toReal / q.toReal := ENNReal.toReal_ofReal (div_nonneg hpr.le hqr.le)
  let g : ℕ → E → ℝ≥0∞ := fun j x ↦ ‖w j x‖ₑ ^ q.toReal
  have hg_meas (j : ℕ) : AEMeasurable (g j) (volume : Measure E) :=
    (Lp.aestronglyMeasurable (w j)).eNorm.pow_const q.toReal
  have hg_eLp (j : ℕ) : eLpNorm (g j) r (volume : Measure E) = ‖w j‖ₑ ^ q.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt (hg_meas j).aestronglyMeasurable,
      Lp.eNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top (Lp.aestronglyMeasurable (w j))]
    have hbody : (fun x : E ↦ ‖g j x‖ₑ ^ r.toReal) = fun x : E ↦ ‖w j x‖ₑ ^ p.toReal := by
      ext x
      rw [eNorm_eq_self, ← ENNReal.rpow_mul, hrr, mul_div_cancel₀ _ hqr.ne']
    rw [hbody, ← ENNReal.rpow_mul, hrr]
    congr 1
    field_simp
  have htsum_eLp : eLpNorm (fun x ↦ ∑' j : ℕ, g j x) r (volume : Measure E) ≤
      ∑' j : ℕ, ‖w j‖ₑ ^ q.toReal :=
    (eLpNorm_tsum_le hr1 hg_meas).trans_eq (tsum_congr hg_eLp)
  have hlhs : eLpNorm (triebelMixedSeq q w) p volume =
      (eLpNorm (fun x ↦ ∑' j : ℕ, g j x) r volume) ^ (1 / q.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top
        (aemeasurable_triebelMixedSeq q w).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt
        (AEMeasurable.tsum hg_meas).aestronglyMeasurable]
    have hbody : (fun x : E ↦ ‖triebelMixedSeq q w x‖ₑ ^ p.toReal) =
        fun x : E ↦ ‖∑' j : ℕ, g j x‖ₑ ^ r.toReal := by
      ext x
      rw [eNorm_eq_self, eNorm_eq_self, triebelMixedSeq_of_ne hq0 hqt, ← ENNReal.rpow_mul, hrr,
        one_div_mul_eq_div]
    rw [hbody, ← ENNReal.rpow_mul, hrr]
    congr 1
    field_simp
  rw [hlhs]
  exact ENNReal.rpow_le_rpow htsum_eLp (one_div_pos.2 hqr).le

private theorem tsum_enorm_rpow_le_eLpNorm_triebelMixedSeq {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp_ne_top : p ≠ ∞) (hq_ne_top : q ≠ ∞) (hpq : p ≤ q)
    (w : ℕ → Lp F p (volume : Measure E)) :
    (∑' j : ℕ, ‖w j‖ₑ ^ q.toReal) ^ (1 / q.toReal) ≤
      eLpNorm (triebelMixedSeq q w) p (volume : Measure E) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne_top
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_ne_top
  have hp_le_q : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_ne_top hpq
  set r : ℝ := q.toReal / p.toReal
  have hr1 : 1 ≤ r := (one_le_div hpr).2 hp_le_q
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hfin_mink (N : ℕ) :
      (∑ j ∈ Finset.range N, (∫⁻ x : E, ‖w j x‖ₑ ^ p.toReal) ^ r) ^ (1 / r) ≤
        ∫⁻ x : E, (∑ j ∈ Finset.range N, (‖w j x‖ₑ ^ p.toReal) ^ r) ^ (1 / r) := by
    rcases eq_or_lt_of_le hr1 with hr_eq | hr_gt
    · rw [← hr_eq]
      simp only [ENNReal.rpow_one, div_one]
      rw [lintegral_finsetSum' _ fun j _ ↦
        (Lp.aestronglyMeasurable (w j)).eNorm.pow_const p.toReal]
    · set r' : ℝ := r / (r - 1)
      have hconj : r.HolderConjugate r' := Real.HolderConjugate.conjExponent hr_gt
      have hr'_pos : 0 < r' := hconj.symm.pos
      set S_N : ℝ≥0∞ := ∑ j ∈ Finset.range N, (∫⁻ x : E, ‖w j x‖ₑ ^ p.toReal) ^ r
      have hS_ne_top : S_N ≠ ∞ := ENNReal.sum_ne_top.2 fun j _ ↦ by
        refine ENNReal.rpow_ne_top_of_nonneg hr_pos.le ?_
        exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_ne_top
          (Lp.eLpNorm_lt_top (w j))).ne
      rcases eq_or_ne S_N 0 with hS0 | hS_pos
      · change S_N ^ (1 / r) ≤ _
        rw [hS0, ENNReal.zero_rpow_of_pos (one_div_pos.2 hr_pos)]
        exact bot_le
      · let b : ℕ → ℝ≥0∞ := fun j ↦ ((∫⁻ x : E, ‖w j x‖ₑ ^ p.toReal) ^ (r - 1))
        have hSN_eq : S_N = ∫⁻ x : E, ∑ j ∈ Finset.range N, ‖w j x‖ₑ ^ p.toReal * b j := by
          rw [lintegral_finsetSum' _ fun j _ ↦
            ((Lp.aestronglyMeasurable (w j)).eNorm.pow_const p.toReal).mul_const (b j)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [lintegral_mul_const'' _ ((Lp.aestronglyMeasurable (w j)).eNorm.pow_const p.toReal)]
          set A : ℝ≥0∞ := ∫⁻ x : E, ‖w j x‖ₑ ^ p.toReal
          have hA_top : A ≠ ∞ :=
            (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_ne_top
              (Lp.eLpNorm_lt_top (w j))).ne
          rcases eq_or_ne A 0 with hA0 | hA_pos
          · dsimp only [b]
            rw [show (∫⁻ x : E, ‖w j x‖ₑ ^ p.toReal) = A from rfl, hA0,
              ENNReal.zero_rpow_of_pos hr_pos, zero_mul]
          · dsimp only [b]
            rw [show (∫⁻ x : E, ‖w j x‖ₑ ^ p.toReal) = A from rfl]
            have hadd := ENNReal.rpow_add 1 (r - 1) hA_pos hA_top
            rwa [ENNReal.rpow_one, show 1 + (r - 1) = r by ring] at hadd
        have hpt_holder (x : E) :
            ∑ j ∈ Finset.range N, ‖w j x‖ₑ ^ p.toReal * b j ≤
              (∑ j ∈ Finset.range N, (‖w j x‖ₑ ^ p.toReal) ^ r) ^ (1 / r) *
                (∑ j ∈ Finset.range N, b j ^ r') ^ (1 / r') :=
          ENNReal.inner_le_Lp_mul_Lq (Finset.range N) _ b hconj
        have hb_sum : (∑ j ∈ Finset.range N, b j ^ r') ^ (1 / r') = S_N ^ (1 / r') := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [b]
          rw [← ENNReal.rpow_mul, show (r - 1) * r' = r by
            dsimp only [r']; rw [mul_div_cancel₀ _ (by linarith)]]
        have hbound : S_N ≤
            (∫⁻ x : E, (∑ j ∈ Finset.range N, (‖w j x‖ₑ ^ p.toReal) ^ r) ^ (1 / r)) *
              S_N ^ (1 / r') := by
          calc S_N = ∫⁻ x : E, ∑ j ∈ Finset.range N, ‖w j x‖ₑ ^ p.toReal * b j := hSN_eq
            _ ≤ ∫⁻ x : E, (∑ j ∈ Finset.range N, (‖w j x‖ₑ ^ p.toReal) ^ r) ^ (1 / r) *
                  S_N ^ (1 / r') :=
                lintegral_mono fun x ↦ (hpt_holder x).trans_eq (by rw [hb_sum])
            _ = (∫⁻ x : E, (∑ j ∈ Finset.range N, (‖w j x‖ₑ ^ p.toReal) ^ r) ^ (1 / r)) *
                  S_N ^ (1 / r') :=
                lintegral_mul_const'' _ ((Finset.aemeasurable_fun_sum _ fun j _ ↦
                  ((Lp.aestronglyMeasurable (w j)).eNorm.pow_const p.toReal).pow_const r).pow_const
                  (1 / r))
        have hSr'_ne_zero : S_N ^ (1 / r') ≠ 0 :=
          (ENNReal.rpow_pos (pos_iff_ne_zero.2 hS_pos) hS_ne_top).ne'
        have hSr'_ne_top : S_N ^ (1 / r') ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hr'_pos).le hS_ne_top
        have hSN_split : S_N = S_N ^ (1 / r) * S_N ^ (1 / r') := by
          rw [← ENNReal.rpow_add _ _ hS_pos hS_ne_top, one_div, one_div,
            hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
        exact (ENNReal.mul_le_mul_iff_left hSr'_ne_zero hSr'_ne_top).1
          (hSN_split.symm.trans_le hbound)
  have htsum_le :
      (∑' j : ℕ, ‖w j‖ₑ ^ q.toReal) ^ (1 / r) ≤
        (eLpNorm (triebelMixedSeq q w) p volume) ^ p.toReal := by
    have hlhs : (∑' j : ℕ, ‖w j‖ₑ ^ q.toReal) ^ (1 / r) =
        ⨆ N : ℕ, (∑ j ∈ Finset.range N, (∫⁻ x : E, ‖w j x‖ₑ ^ p.toReal) ^ r) ^ (1 / r) := by
      rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos (one_div_pos.2 hr_pos)]
      refine iSup_congr fun N ↦ congrArg (· ^ (1 / r)) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Lp.eNorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top (Lp.aestronglyMeasurable (w j)),
        ← ENNReal.rpow_mul, show 1 / p.toReal * q.toReal = r by dsimp only [r]; ring]
    rw [hlhs, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_ne_top
        (aemeasurable_triebelMixedSeq q w).aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one]
    refine iSup_le fun N ↦ (hfin_mink N).trans (lintegral_mono fun x ↦ ?_)
    rw [eNorm_eq_self, triebelMixedSeq_of_ne hq0 hq_ne_top, ← ENNReal.rpow_mul]
    have hexp : 1 / q.toReal * p.toReal = 1 / r := by dsimp only [r]; field_simp
    rw [hexp]
    refine ENNReal.rpow_le_rpow ?_ (one_div_pos.2 hr_pos).le
    calc ∑ j ∈ Finset.range N, (‖w j x‖ₑ ^ p.toReal) ^ r
        = ∑ j ∈ Finset.range N, ‖w j x‖ₑ ^ q.toReal := Finset.sum_congr rfl fun j _ ↦ by
          rw [← ENNReal.rpow_mul, show p.toReal * r = q.toReal by
            dsimp only [r]; exact mul_div_cancel₀ _ hpr.ne']
      _ ≤ ∑' j : ℕ, ‖w j x‖ₑ ^ q.toReal := sum_le_tsum (Finset.range N)
  calc (∑' j : ℕ, ‖w j‖ₑ ^ q.toReal) ^ (1 / q.toReal)
      = ((∑' j : ℕ, ‖w j‖ₑ ^ q.toReal) ^ (1 / r)) ^ (1 / p.toReal) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        dsimp only [r]
        field_simp
    _ ≤ ((eLpNorm (triebelMixedSeq q w) p volume) ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow htsum_le (one_div_pos.2 hpr).le
    _ = eLpNorm (triebelMixedSeq q w) p volume := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

section ComplexSpace

variable [NormedSpace ℂ F]

theorem triebelMixedSeq_smul_ae {p : ℝ≥0∞} (q : ℝ≥0∞) [Fact (1 ≤ q)] (c : ℂ)
    (w : ℕ → Lp F p (volume : Measure E)) :
    triebelMixedSeq q (c • w) =ᵐ[volume] fun x ↦ ‖c‖ₑ * triebelMixedSeq q w x := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  filter_upwards [ae_all_iff.2 fun j : ℕ ↦ Lp.coeFn_smul c (w j)] with x hx
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [triebelMixedSeq_top, triebelMixedSeq_top, ENNReal.mul_iSup]
    refine iSup_congr fun j ↦ ?_
    rw [Pi.smul_apply, hx j, Pi.smul_apply, eNorm_smul]
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    rw [triebelMixedSeq_of_ne hq0 hqt, triebelMixedSeq_of_ne hq0 hqt]
    have hterm (j : ℕ) : ‖(c • w) j x‖ₑ ^ q.toReal = ‖c‖ₑ ^ q.toReal * ‖w j x‖ₑ ^ q.toReal := by
      rw [Pi.smul_apply, hx j, Pi.smul_apply, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hqr.le]
    simp_rw [hterm, ENNReal.tsum_mul_left,
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hqr).le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hqr.ne', ENNReal.rpow_one]

theorem eLpNorm_triebelMixedSeq_smul {p q : ℝ≥0∞} [Fact (1 ≤ q)] (c : ℂ)
    (w : ℕ → Lp F p (volume : Measure E)) :
    eLpNorm (triebelMixedSeq q (c • w)) p (volume : Measure E) =
      ‖c‖ₑ * eLpNorm (triebelMixedSeq q w) p (volume : Measure E) := by
  rw [eLpNorm_congr_ae (triebelMixedSeq_smul_ae q c w)]
  have heq : (fun x ↦ ‖c‖ₑ * triebelMixedSeq q w x) = ‖c‖₊ • triebelMixedSeq q w := by
    ext x; rw [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, eNorm_eq_nnNorm]
  rw [heq, eLpNorm_const_smul_nnreal]
  simp [eNorm_eq_nnNorm]

theorem triebelMixedSeq_neg_ae {p : ℝ≥0∞} (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (w : ℕ → Lp F p (volume : Measure E)) :
    triebelMixedSeq q (-w) =ᵐ[volume] triebelMixedSeq q w := by
  have hsmul : (-w : ℕ → Lp F p (volume : Measure E)) = (-1 : ℂ) • w := by ext j; simp
  rw [hsmul]
  filter_upwards [triebelMixedSeq_smul_ae q (-1 : ℂ) w] with x hx
  simpa using hx

variable [CompleteSpace F]

/-- Mixed `L^p(ℓ^q_s)` membership of a tempered distribution `u ∈ 𝓢'(E, F)`: there exists a
sequence `w : ℕ → Lp F p volume` representing the weighted Littlewood–Paley blocks `2^{j s} Δⱼ u`
such that `triebelMixedSeq q w` has finite `L^p` seminorm on `E` (for `1 ≤ p < ∞`, this gives the
inhomogeneous Triebel–Lizorkin space `F^s_{p, q}(E; F)`). -/
def MemTriebelMixedLp (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, F)) : Prop :=
  ∃ w : ℕ → Lp F p (volume : Measure E),
    (∀ j : ℕ, (w j : 𝓢'(E, F)) =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j u) ∧
    eLpNorm (triebelMixedSeq q w) p (volume : Measure E) < ∞

/-- Definitional unfolding of `TemperedDistribution.MemTriebelMixedLp`. -/
theorem memTriebelMixedLp_def (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : 𝓢'(E, F)) :
    u.MemTriebelMixedLp φ s p q ↔
      ∃ w : ℕ → Lp F p (volume : Measure E),
        (∀ j : ℕ, (w j : 𝓢'(E, F)) =
          (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j u) ∧
        eLpNorm (triebelMixedSeq q w) p (volume : Measure E) < ∞ := by
  rfl

/-- Characterization of `MemTriebelMixedLp` via unweighted Littlewood–Paley block representatives
`f : ℕ → Lp F p volume` (`Δⱼ u = f j`). -/
theorem memTriebelMixedLp_iff (φ : ContDiffBump (0 : E)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : 𝓢'(E, F)} :
    u.MemTriebelMixedLp φ s p q ↔
      ∃ f : ℕ → Lp F p (volume : Measure E),
        (∀ j : ℕ, (f j : 𝓢'(E, F)) = littlewoodPaleyBlock F φ j u) ∧
        eLpNorm (triebelMixedSeq q (fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j)) p
          (volume : Measure E) < ∞ := by
  constructor
  · rintro ⟨w, hw, hfin⟩
    refine ⟨fun j ↦ (((2 : ℝ) ^ (-s * j) : ℝ) : ℂ) • w j, fun j ↦ ?_, ?_⟩
    · rw [Lp.toTemperedDistribution_smul, hw j, smul_smul, ← Complex.ofReal_mul,
        ← Real.rpow_add two_pos, show -s * (j : ℝ) + s * j = 0 by ring, Real.rpow_zero,
        Complex.ofReal_one, one_smul]
    · convert hfin using 3
      ext j : 1
      rw [smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
        show s * (j : ℝ) + -s * j = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul]
  · rintro ⟨f, hf, hfin⟩
    exact ⟨fun j ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • f j,
      fun j ↦ by rw [Lp.toTemperedDistribution_smul, hf j], hfin⟩

end ComplexSpace

end TriebelMixedNorm

end TemperedDistribution

/-! ### 2. Bundled Banach Space `HarmonicAnalysis.TriebelLizorkinSpace` and Scale Inclusions -/

namespace HarmonicAnalysis

open TauCeti

/-- **Mixed `L^p(ℓ^q_s)` Triebel–Lizorkin Banach space `F^s_{p, q}(E; F)`**
(`\label{def:bh-triebel-lizorkin}`, agreeing with `F^s_{p, q}` for `1 ≤ p < ∞` and giving the
mixed `L^∞(ℓ^q_s)` space at `p = ∞`). An element consists of an underlying tempered distribution
`toDistr : 𝓢'(E, F)`, its `2^{j s}`-weighted Littlewood–Paley block sequence
`weightedBlocks : ℕ → Lp F p volume`, the distributional compatibility
`(weightedBlocks j : 𝓢'(E, F)) = 2^{j s} • Δⱼ toDistr`, and finiteness of the mixed `L^p(ℓ^q)`
seminorm `eLpNorm (triebelMixedSeq q weightedBlocks) p volume < ∞`. -/
structure TriebelLizorkinSpace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (φ : ContDiffBump (0 : E)) (s : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] where
  /-- Underlying tempered distribution in `𝓢'(E, F)`. -/
  toDistr : 𝓢'(E, F)
  /-- Sequence `(2^{j s} Δⱼ u)_{j ≥ 0}` of weighted Littlewood–Paley blocks in `L^p(E; F)`. -/
  weightedBlocks : ℕ → Lp F p (volume : Measure E)
  /-- Compatibility of `weightedBlocks` with `littlewoodPaleyBlock`. -/
  coe_weightedBlocks_apply :
    ∀ j : ℕ, (weightedBlocks j : 𝓢'(E, F)) =
      (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j toDistr
  /-- Finiteness of the mixed `L^p(ℓ^q)` norm. -/
  eLpNorm_lt_top : eLpNorm (triebelMixedSeq q weightedBlocks) p (volume : Measure E) < ∞

namespace TriebelLizorkinSpace

section BasicStructure

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem lp_eq_of_distr_eq {f g : Lp F p (volume : Measure E)}
    (h : (f : 𝓢'(E, F)) = (g : 𝓢'(E, F))) : f = g :=
  LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using h

/-- Two elements of `TriebelLizorkinSpace` are equal iff their underlying tempered distributions
coincide. -/
@[ext]
theorem ext {u v : TriebelLizorkinSpace F φ s p q} (h : u.toDistr = v.toDistr) : u = v := by
  cases u with | mk uD uw hu hufin =>
  cases v with | mk vD vw hv hvfin =>
  dsimp only at h
  subst h
  have hw : uw = vw := funext fun j ↦ lp_eq_of_distr_eq ((hu j).trans (hv j).symm)
  subst hw
  rfl

/-- Unweighted `j`-th Littlewood–Paley block `Δⱼ u` in `L^p(E; F)`. -/
def block (u : TriebelLizorkinSpace F φ s p q) (j : ℕ) : Lp F p (volume : Measure E) :=
  (((2 : ℝ) ^ (-s * j) : ℝ) : ℂ) • u.weightedBlocks j

@[simp, grind =]
theorem coe_block (u : TriebelLizorkinSpace F φ s p q) (j : ℕ) :
    (u.block j : 𝓢'(E, F)) = littlewoodPaleyBlock F φ j u.toDistr := by
  rw [block, Lp.toTemperedDistribution_smul, u.coe_weightedBlocks_apply j, smul_smul,
    ← Complex.ofReal_mul, ← Real.rpow_add two_pos, show -s * (j : ℝ) + s * j = 0 by ring,
    Real.rpow_zero, Complex.ofReal_one, one_smul]

theorem weightedBlocks_eq_smul_block (u : TriebelLizorkinSpace F φ s p q) (j : ℕ) :
    u.weightedBlocks j = (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • u.block j := by
  rw [block, smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
    show s * (j : ℝ) + -s * j = 0 by ring, Real.rpow_zero, Complex.ofReal_one, one_smul]

theorem block_eq_of_toDistr_eq {s' : ℝ} {q' : ℝ≥0∞} {u : TriebelLizorkinSpace F φ s p q}
    {v : TriebelLizorkinSpace F φ s' p q'} (h : u.toDistr = v.toDistr) (j : ℕ) :
    u.block j = v.block j :=
  lp_eq_of_distr_eq <| by rw [coe_block, coe_block, h]

/-- Every `u : TriebelLizorkinSpace F φ s p q` satisfies
`u.toDistr.MemTriebelMixedLp φ s p q`. -/
theorem memTriebelMixedLp (u : TriebelLizorkinSpace F φ s p q) :
    u.toDistr.MemTriebelMixedLp φ s p q :=
  ⟨u.weightedBlocks, u.coe_weightedBlocks_apply, u.eLpNorm_lt_top⟩

instance : Norm (TriebelLizorkinSpace F φ s p q) where
  norm u := (eLpNorm (triebelMixedSeq q u.weightedBlocks) p (volume : Measure E)).toReal

/-- Explicit formula for the mixed `L^p(ℓ^q_s)` norm on `TriebelLizorkinSpace F φ s p q`. -/
theorem norm_def (u : TriebelLizorkinSpace F φ s p q) :
    ‖u‖ = (eLpNorm (triebelMixedSeq q u.weightedBlocks) p (volume : Measure E)).toReal := by
  rfl

instance : Zero (TriebelLizorkinSpace F φ s p q) where
  zero :=
    { toDistr := 0
      weightedBlocks := 0
      coe_weightedBlocks_apply := by intro j; simp
      eLpNorm_lt_top := by
        rw [eLpNorm_congr_ae (triebelMixedSeq_zero_ae q), eLpNorm_zero]
        exact ENNReal.zero_lt_top }

@[simp, grind =]
theorem toDistr_zero : (0 : TriebelLizorkinSpace F φ s p q).toDistr = 0 := by rfl

@[simp, grind =]
theorem weightedBlocks_zero : (0 : TriebelLizorkinSpace F φ s p q).weightedBlocks = 0 := by rfl

section NormedSpace

variable [Fact (1 ≤ q)]

instance : Add (TriebelLizorkinSpace F φ s p q) where
  add u v :=
    { toDistr := u.toDistr + v.toDistr
      weightedBlocks := u.weightedBlocks + v.weightedBlocks
      coe_weightedBlocks_apply := by
        intro j
        rw [Pi.add_apply, Lp.toTemperedDistribution_add, u.coe_weightedBlocks_apply j,
          v.coe_weightedBlocks_apply j, map_add, smul_add]
      eLpNorm_lt_top :=
        (eLpNorm_triebelMixedSeq_add_le u.weightedBlocks v.weightedBlocks).trans_lt
          (ENNReal.add_lt_top.2 ⟨u.eLpNorm_lt_top, v.eLpNorm_lt_top⟩) }

@[simp, grind =]
theorem toDistr_add (u v : TriebelLizorkinSpace F φ s p q) :
    (u + v).toDistr = u.toDistr + v.toDistr := by rfl

@[simp, grind =]
theorem weightedBlocks_add (u v : TriebelLizorkinSpace F φ s p q) :
    (u + v).weightedBlocks = u.weightedBlocks + v.weightedBlocks := by rfl

instance : Neg (TriebelLizorkinSpace F φ s p q) where
  neg u :=
    { toDistr := -u.toDistr
      weightedBlocks := -u.weightedBlocks
      coe_weightedBlocks_apply := by
        intro j
        rw [Pi.neg_apply, Lp.toTemperedDistribution_neg, u.coe_weightedBlocks_apply j,
          map_neg, smul_neg]
      eLpNorm_lt_top := by
        rw [eLpNorm_congr_ae (triebelMixedSeq_neg_ae q u.weightedBlocks)]
        exact u.eLpNorm_lt_top }

@[simp, grind =]
theorem toDistr_neg (u : TriebelLizorkinSpace F φ s p q) : (-u).toDistr = -u.toDistr := by rfl

@[simp, grind =]
theorem weightedBlocks_neg (u : TriebelLizorkinSpace F φ s p q) :
    (-u).weightedBlocks = -u.weightedBlocks := by rfl

instance : Sub (TriebelLizorkinSpace F φ s p q) where
  sub u v :=
    { toDistr := u.toDistr - v.toDistr
      weightedBlocks := u.weightedBlocks - v.weightedBlocks
      coe_weightedBlocks_apply := by
        intro j
        rw [Pi.sub_apply, Lp.toTemperedDistribution_sub, u.coe_weightedBlocks_apply j,
          v.coe_weightedBlocks_apply j, map_sub, smul_sub]
      eLpNorm_lt_top := by
        rw [sub_eq_add_neg]
        have hle := eLpNorm_triebelMixedSeq_add_le (q := q) u.weightedBlocks (-v.weightedBlocks)
        rw [eLpNorm_congr_ae (triebelMixedSeq_neg_ae q v.weightedBlocks)] at hle
        exact hle.trans_lt (ENNReal.add_lt_top.2 ⟨u.eLpNorm_lt_top, v.eLpNorm_lt_top⟩) }

@[simp, grind =]
theorem toDistr_sub (u v : TriebelLizorkinSpace F φ s p q) :
    (u - v).toDistr = u.toDistr - v.toDistr := by rfl

@[simp, grind =]
theorem weightedBlocks_sub (u v : TriebelLizorkinSpace F φ s p q) :
    (u - v).weightedBlocks = u.weightedBlocks - v.weightedBlocks := by rfl

instance : SMul ℂ (TriebelLizorkinSpace F φ s p q) where
  smul c u :=
    { toDistr := c • u.toDistr
      weightedBlocks := c • u.weightedBlocks
      coe_weightedBlocks_apply := by
        intro j
        rw [Pi.smul_apply, Lp.toTemperedDistribution_smul, u.coe_weightedBlocks_apply j,
          map_smul, smul_comm]
      eLpNorm_lt_top := by
        rw [eLpNorm_triebelMixedSeq_smul]
        exact ENNReal.mul_lt_top eNorm_lt_top u.eLpNorm_lt_top }

@[simp, grind =]
theorem toDistr_smul (c : ℂ) (u : TriebelLizorkinSpace F φ s p q) :
    (c • u).toDistr = c • u.toDistr := by rfl

@[simp, grind =]
theorem weightedBlocks_smul (c : ℂ) (u : TriebelLizorkinSpace F φ s p q) :
    (c • u).weightedBlocks = c • u.weightedBlocks := by rfl

instance : AddCommGroup (TriebelLizorkinSpace F φ s p q) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc u v w := ext (by rw [toDistr_add, toDistr_add, toDistr_add, toDistr_add, add_assoc])
  zero_add u := ext (by rw [toDistr_add, toDistr_zero, zero_add])
  add_zero u := ext (by rw [toDistr_add, toDistr_zero, add_zero])
  neg_add_cancel u := ext (by rw [toDistr_add, toDistr_neg, toDistr_zero, neg_add_cancel])
  sub_eq_add_neg u v := ext (by rw [toDistr_sub, toDistr_add, toDistr_neg, sub_eq_add_neg])
  add_comm u v := ext (by rw [toDistr_add, toDistr_add, add_comm])

instance : Module ℂ (TriebelLizorkinSpace F φ s p q) where
  one_smul u := ext (by rw [toDistr_smul, one_smul])
  mul_smul c₁ c₂ u := ext (by rw [toDistr_smul, toDistr_smul, toDistr_smul, mul_smul])
  smul_zero c := ext (by rw [toDistr_smul, toDistr_zero, smul_zero])
  smul_add c u v := ext (by rw [toDistr_smul, toDistr_add, toDistr_add, toDistr_smul,
    toDistr_smul, smul_add])
  add_smul c₁ c₂ u := ext (by rw [toDistr_smul, toDistr_add, toDistr_smul, toDistr_smul, add_smul])
  zero_smul u := ext (by rw [toDistr_smul, toDistr_zero, zero_smul])

/-- Every weighted block `2^{j s} Δⱼ u` has `L^p` norm bounded by `‖u‖_{F^s_{p, q}}`. -/
theorem norm_weightedBlocks_le (u : TriebelLizorkinSpace F φ s p q) (j : ℕ) :
    ‖u.weightedBlocks j‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, norm_def]
  refine ENNReal.toReal_mono u.eLpNorm_lt_top.ne ?_
  exact eLpNorm_mono_eNorm (Lp.aestronglyMeasurable (u.weightedBlocks j)) fun x ↦ by
    rw [eNorm_eq_self]
    exact le_triebelMixedSeq u.weightedBlocks j x

theorem rpow_mul_norm_block_le (u : TriebelLizorkinSpace F φ s p q) (j : ℕ) :
    (2 : ℝ) ^ (s * j) * ‖u.block j‖ ≤ ‖u‖ := by
  have h := norm_weightedBlocks_le u j
  rwa [weightedBlocks_eq_smul_block, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at h

/-- `NormedSpace.Core` witness equipping `TriebelLizorkinSpace F φ s p q` with its mixed
`L^p(ℓ^q_s)` norm. -/
theorem normedCore : NormedSpace.Core ℂ (TriebelLizorkinSpace F φ s p q) where
  norm_nonneg u := by rw [norm_def]; exact ENNReal.toReal_nonneg
  norm_eq_zero_iff u := by
    constructor
    · intro h0
      have hw0 (j : ℕ) : u.weightedBlocks j = 0 :=
        norm_le_zero_iff.1 ((norm_weightedBlocks_le u j).trans_eq h0)
      have hblk0 (j : ℕ) : littlewoodPaleyBlock F φ j u.toDistr = 0 := by
        have h1 := u.coe_weightedBlocks_apply j
        rw [hw0 j, Lp.toTemperedDistribution_zero] at h1
        have hc : (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
        exact (smul_eq_zero.1 h1.symm).resolve_left hc
      refine ext ?_
      rw [toDistr_zero]
      exact tendsto_nhds_unique (tendsto_sum_littlewoodPaleyBlock φ u.toDistr)
        (by simp [hblk0])
    · rintro rfl
      rw [norm_def, weightedBlocks_zero, eLpNorm_congr_ae (triebelMixedSeq_zero_ae q),
        eLpNorm_zero, ENNReal.toReal_zero]
  norm_smul c u := by
    rw [norm_def, norm_def, weightedBlocks_smul, eLpNorm_triebelMixedSeq_smul,
      ENNReal.toReal_mul, toReal_eNorm]
  norm_triangle u v := by
    rw [norm_def, norm_def, norm_def,
      ← ENNReal.toReal_add u.eLpNorm_lt_top.ne v.eLpNorm_lt_top.ne]
    refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨u.eLpNorm_lt_top.ne, v.eLpNorm_lt_top.ne⟩) ?_
    rw [weightedBlocks_add]
    exact eLpNorm_triebelMixedSeq_add_le u.weightedBlocks v.weightedBlocks

instance : NormedAddCommGroup (TriebelLizorkinSpace F φ s p q) :=
  NormedAddCommGroup.ofCore normedCore

instance : NormedSpace ℂ (TriebelLizorkinSpace F φ s p q) :=
  NormedSpace.ofCore normedCore

/-- Continuous `ℂ`-linear inclusion `F^s_{p, q}(E; F) →L[ℂ] B^s_{p, ∞}(E; F)` of norm at most `1`.
-/
def toBesovTopCLM : TriebelLizorkinSpace F φ s p q →L[ℂ] BesovSpace F φ s p ∞ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { toDistr := u.toDistr
          weightedBlocks :=
            ⟨u.weightedBlocks, memℓp_infty (E := fun _ : ℕ ↦ Lp F p (volume : Measure E))
              ⟨‖u‖, by rintro _ ⟨j, rfl⟩; exact norm_weightedBlocks_le u j⟩⟩
          coe_weightedBlocks_apply := u.coe_weightedBlocks_apply }
      map_add' := fun u v ↦ BesovSpace.ext (toDistr_add u v)
      map_smul' := fun c u ↦ BesovSpace.ext (toDistr_smul c u) }
    1 fun u ↦ by
      change ‖({ toDistr := u.toDistr
                 weightedBlocks :=
                   ⟨u.weightedBlocks, memℓp_infty (E := fun _ : ℕ ↦ Lp F p (volume : Measure E))
                     ⟨‖u‖, by rintro _ ⟨j, rfl⟩; exact norm_weightedBlocks_le u j⟩⟩
                 coe_weightedBlocks_apply := u.coe_weightedBlocks_apply } :
                 BesovSpace F φ s p ∞)‖ ≤ 1 * ‖u‖
      rw [one_mul, ← BesovSpace.norm_weightedBlocks]
      exact lp.norm_le_of_forall_le (norm_nonneg u) (norm_weightedBlocks_le u)

@[simp, grind =]
theorem toDistr_toBesovTopCLM (u : TriebelLizorkinSpace F φ s p q) :
    (toBesovTopCLM u).toDistr = u.toDistr := by
  rfl

theorem norm_toBesovTopCLM_apply_le (u : TriebelLizorkinSpace F φ s p q) :
    ‖toBesovTopCLM u‖ ≤ ‖u‖ := by
  have hop : ‖(toBesovTopCLM : TriebelLizorkinSpace F φ s p q →L[ℂ] BesovSpace F φ s p ∞)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  simpa only [one_mul] using toBesovTopCLM.le_of_opNorm_le hop u

variable (F φ s p q) in
/-- Continuous `ℂ`-linear forgetful embedding `F^s_{p, q}(E; F) →L[ℂ] 𝓢'(E, F)`. -/
def toDistrCLM : TriebelLizorkinSpace F φ s p q →L[ℂ] 𝓢'(E, F) :=
  (BesovSpace.toDistrCLM F φ s p ∞).comp toBesovTopCLM

@[simp, grind =]
theorem toDistrCLM_apply (u : TriebelLizorkinSpace F φ s p q) :
    toDistrCLM F φ s p q u = u.toDistr := by
  rw [toDistrCLM, ContinuousLinearMap.comp_apply, BesovSpace.toDistrCLM_apply,
    toDistr_toBesovTopCLM]

variable (F φ s p q) in
/-- Injectivity of `toDistrCLM : F^s_{p, q}(E; F) →L[ℂ] 𝓢'(E, F)`. -/
theorem toDistrCLM_injective : Function.Injective (toDistrCLM F φ s p q) :=
  fun u v h ↦ ext ((toDistrCLM_apply u).symm.trans (h.trans (toDistrCLM_apply v)))

/-! #### Banach completeness (`\label{thm:bh-triebel-lizorkin-basic}`(i)) -/

/-- **Banach completeness of `TriebelLizorkinSpace F φ s p q` (`1 ≤ p ≤ ∞`, `1 ≤ q ≤ ∞`).** -/
instance instCompleteSpace : CompleteSpace (TriebelLizorkinSpace F φ s p q) := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu_sum ↦ ?_
  have hw_enorm (j : ℕ) : ∑' n : ℕ, ‖(u n).weightedBlocks j‖ₑ ≠ ∞ :=
    tsum_enorm_ne_top_of_summable
      (hu_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ norm_weightedBlocks_le (u n) j)
  have hw_sum (j : ℕ) : Summable (fun n : ℕ ↦ (u n).weightedBlocks j) :=
    Summable.of_norm_bounded hu_sum fun n ↦ norm_weightedBlocks_le (u n) j
  let w : ℕ → Lp F p (volume : Measure E) := fun j ↦ ∑' n : ℕ, (u n).weightedBlocks j
  have hBesov_sum : Summable (fun n : ℕ ↦ toBesovTopCLM (u n)) :=
    Summable.of_norm_bounded hu_sum fun n ↦ norm_toBesovTopCLM_apply_le (u n)
  let U_B : BesovSpace F φ s p ∞ := ∑' n : ℕ, toBesovTopCLM (u n)
  have hw_distr (j : ℕ) :
      (w j : 𝓢'(E, F)) =
        (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j U_B.toDistr := by
    have h1 : HasSum (fun n : ℕ ↦ ((u n).weightedBlocks j : 𝓢'(E, F))) (w j : 𝓢'(E, F)) :=
      ((hw_sum j).hasSum.map (Lp.toTemperedDistributionCLM F volume p)
        (Lp.toTemperedDistributionCLM F volume p).continuous)
    have h2 : HasSum (fun n : ℕ ↦ (((2 : ℝ) ^ (s * j) : ℝ) : ℂ) •
        littlewoodPaleyBlock F φ j (u n).toDistr)
        ((((2 : ℝ) ^ (s * j) : ℝ) : ℂ) • littlewoodPaleyBlock F φ j U_B.toDistr) := by
      have hdistr_sum : HasSum (fun n : ℕ ↦ (u n).toDistr) U_B.toDistr := by
        have hm := hBesov_sum.hasSum.map (BesovSpace.toDistrCLM F φ s p ∞)
          (BesovSpace.toDistrCLM F φ s p ∞).continuous
        simpa only [Function.comp_def, BesovSpace.toDistrCLM_apply, toDistr_toBesovTopCLM, U_B]
          using hm
      exact (hdistr_sum.map (littlewoodPaleyBlock F φ j)
        (littlewoodPaleyBlock F φ j).continuous).const_smul (((2 : ℝ) ^ (s * j) : ℝ) : ℂ)
    simp_rw [← (u _).coe_weightedBlocks_apply j] at h2
    exact h1.unique h2
  have hw_eLp : eLpNorm (triebelMixedSeq q w) p (volume : Measure E) < ∞ :=
    (eLpNorm_triebelMixedSeq_tsum_le (g := fun n j ↦ (u n).weightedBlocks j)
      hw_enorm hu_sum fun n ↦ (u n).eLpNorm_lt_top).trans_lt ENNReal.ofReal_lt_top
  let U : TriebelLizorkinSpace F φ s p q :=
    { toDistr := U_B.toDistr
      weightedBlocks := w
      coe_weightedBlocks_apply := hw_distr
      eLpNorm_lt_top := hw_eLp }
  refine ⟨U, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  have hrem_zero : Tendsto (fun M : ℕ ↦ ∑' n : ℕ, ‖u (n + M)‖) atTop (𝓝 0) := by
    have h2 : ∀ M : ℕ, ∑' n : ℕ, ‖u (n + M)‖ = (∑' n : ℕ, ‖u n‖) - ∑ n ∈ Finset.range M, ‖u n‖ :=
      fun M ↦ eq_sub_of_add_eq' (hu_sum.sum_add_tsum_nat_add M)
    simp_rw [h2]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' n : ℕ, ‖u n‖)).sub hu_sum.hasSum.tendsto_sum_nat
  obtain ⟨M₀, hM₀⟩ := ((tendsto_order.1 hrem_zero).2 ε hε).exists_forall_of_atTop
  have hsum_wb_all (K j : ℕ) :
      (∑ n ∈ Finset.range K, u n).weightedBlocks j =
        ∑ n ∈ Finset.range K, (u n).weightedBlocks j := by
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, weightedBlocks_add, Pi.add_apply, ih, Finset.sum_range_succ]
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [dist_eq_norm]
  have hdiff_eq : (∑ n ∈ Finset.range M, u n - U).weightedBlocks =
      -(fun j ↦ ∑' m : ℕ, (u (m + M)).weightedBlocks j) := by
    ext j : 1
    rw [weightedBlocks_sub, Pi.sub_apply, Pi.neg_apply, hsum_wb_all M j]
    change ∑ n ∈ Finset.range M, (u n).weightedBlocks j - w j = _
    dsimp only [w]
    rw [((hw_sum j).sum_add_tsum_nat_add M).symm]
    abel
  have htail_sum : Summable (fun m : ℕ ↦ ‖u (m + M)‖) :=
    hu_sum.comp_injective (add_left_injective M)
  have htail_enorm (j : ℕ) : ∑' m : ℕ, ‖(u (m + M)).weightedBlocks j‖ₑ ≠ ∞ :=
    tsum_enorm_ne_top_of_summable
      (htail_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦
        norm_weightedBlocks_le (u (m + M)) j)
  have heLp_le : eLpNorm (triebelMixedSeq q (∑ n ∈ Finset.range M, u n - U).weightedBlocks)
      p volume ≤ ENNReal.ofReal (∑' m : ℕ, ‖u (m + M)‖) := by
    rw [hdiff_eq, eLpNorm_congr_ae (triebelMixedSeq_neg_ae q _)]
    exact eLpNorm_triebelMixedSeq_tsum_le (g := fun m j ↦ (u (m + M)).weightedBlocks j)
      htail_enorm htail_sum fun m ↦ (u (m + M)).eLpNorm_lt_top
  calc ‖∑ n ∈ Finset.range M, u n - U‖
      ≤ (ENNReal.ofReal (∑' m : ℕ, ‖u (m + M)‖)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
    _ = ∑' m : ℕ, ‖u (m + M)‖ := ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ norm_nonneg _)
    _ < ε := hM₀ M hM

/-! #### Scale inclusions (`\label{thm:bh-triebel-lizorkin-basic}`(ii)) -/

section ScaleInclusions

variable (F φ p) {s' : ℝ} {q' : ℝ≥0∞} [Fact (1 ≤ q')]

omit [Fact (1 ≤ q')] in
private theorem triebelMixedSeq_inclusion_le_ae (hs : s' ≤ s) (hq : q ≤ q')
    (u : TriebelLizorkinSpace F φ s p q) :
    ∀ᵐ x ∂(volume : Measure E),
      triebelMixedSeq q' (fun j ↦ (((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ) • u.weightedBlocks j) x ≤
        triebelMixedSeq q u.weightedBlocks x := by
  filter_upwards [ae_all_iff.2 fun j : ℕ ↦
    Lp.coeFn_smul ((((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ)) (u.weightedBlocks j)] with x hx
  refine (triebelMixedSeq_mono_exponent hq _ x).trans ?_
  have hle_j (j : ℕ) :
      ‖((((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ) • u.weightedBlocks j :
          Lp F p (volume : Measure E)) x‖ₑ ≤ ‖u.weightedBlocks j x‖ₑ := by
    rw [hx j, Pi.smul_apply, eNorm_smul]
    have hc : ‖(((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact ENNReal.ofReal_le_one.2
        (Real.rpow_le_one_of_one_le_of_nonpos one_le_two
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hs) (Nat.cast_nonneg j)))
    exact mul_le_of_le_one_left bot_le hc
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [triebelMixedSeq_top, triebelMixedSeq_top]
    exact iSup_mono hle_j
  · have hqr : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
    rw [triebelMixedSeq_of_ne hq0 hqt, triebelMixedSeq_of_ne hq0 hqt]
    exact ENNReal.rpow_le_rpow (tsum_le_tsum fun j ↦ ENNReal.rpow_le_rpow (hle_j j) hqr.le)
      (one_div_pos.2 hqr).le

/-- Continuous `ℂ`-linear scale inclusion `F^s_{p, q}(E; F) →L[ℂ] F^{s'}_{p, q'}(E; F)` when
`s' ≤ s` and `q ≤ q'` (`\label{thm:bh-triebel-lizorkin-basic}`(ii)). -/
def inclusionOfLE (hs : s' ≤ s) (hq : q ≤ q') :
    TriebelLizorkinSpace F φ s p q →L[ℂ] TriebelLizorkinSpace F φ s' p q' :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        { toDistr := u.toDistr
          weightedBlocks := fun j ↦ (((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ) • u.weightedBlocks j
          coe_weightedBlocks_apply := fun j ↦ by
            rw [Lp.toTemperedDistribution_smul, u.coe_weightedBlocks_apply j, smul_smul,
              ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
              show (s' - s) * (j : ℝ) + s * j = s' * j by ring]
          eLpNorm_lt_top :=
            (eLpNorm_mono_eNorm_ae (aemeasurable_triebelMixedSeq q' _).aestronglyMeasurable
              ((triebelMixedSeq_inclusion_le_ae F φ p hs hq u).mono fun _ hx ↦ by
                rw [eNorm_eq_self, eNorm_eq_self]; exact hx)).trans_lt u.eLpNorm_lt_top }
      map_add' := fun u v ↦ ext (toDistr_add u v)
      map_smul' := fun c u ↦ ext (toDistr_smul c u) }
    1 fun u ↦ by
      rw [one_mul]
      exact ENNReal.toReal_mono u.eLpNorm_lt_top.ne
        (eLpNorm_mono_eNorm_ae (aemeasurable_triebelMixedSeq q' _).aestronglyMeasurable
          ((triebelMixedSeq_inclusion_le_ae F φ p hs hq u).mono fun _ hx ↦ by
            rw [eNorm_eq_self, eNorm_eq_self]; exact hx))

@[simp, grind =]
theorem toDistr_inclusionOfLE (hs : s' ≤ s) (hq : q ≤ q') (u : TriebelLizorkinSpace F φ s p q) :
    (inclusionOfLE F φ p hs hq u).toDistr = u.toDistr := by rfl

theorem norm_inclusionOfLE_apply_le (hs : s' ≤ s) (hq : q ≤ q')
    (u : TriebelLizorkinSpace F φ s p q) :
    ‖inclusionOfLE F φ p hs hq u‖ ≤ ‖u‖ := by
  have hop : ‖inclusionOfLE F φ p hs hq‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  simpa only [one_mul] using (inclusionOfLE F φ p hs hq).le_of_opNorm_le hop u

private theorem triebelMixedSeq_inclusionOfLT_le_ae (hs : s' < s)
    (u : TriebelLizorkinSpace F φ s p q) :
    ∀ᵐ x ∂(volume : Measure E),
      triebelMixedSeq 1 (fun j ↦ (((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ) • u.weightedBlocks j) x ≤
        ENNReal.ofReal ((1 - (2 : ℝ) ^ (s' - s))⁻¹) * triebelMixedSeq q u.weightedBlocks x := by
  filter_upwards [ae_all_iff.2 fun j : ℕ ↦
    Lp.coeFn_smul ((((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ)) (u.weightedBlocks j)] with x hx
  rw [triebelMixedSeq_of_ne one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
  have hr_lt : (2 : ℝ) ^ (s' - s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hs)
  have hgeom_sum : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (s' - s)) ^ j) :=
    summable_geometric_of_lt_one (by positivity) hr_lt
  calc ∑' j : ℕ, ‖((((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ) • u.weightedBlocks j :
          Lp F p (volume : Measure E)) x‖ₑ
      ≤ ∑' j : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (s' - s)) ^ j) *
          triebelMixedSeq q u.weightedBlocks x := by
        refine tsum_le_tsum fun j ↦ ?_
        rw [hx j, Pi.smul_apply, eNorm_smul, ← ofReal_norm, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.rpow_mul_natCast zero_le_two]
        exact mul_le_mul_right (le_triebelMixedSeq u.weightedBlocks j x) _
    _ = (∑' j : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (s' - s)) ^ j)) *
          triebelMixedSeq q u.weightedBlocks x := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (s' - s))⁻¹) * triebelMixedSeq q u.weightedBlocks x := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_sum,
          tsum_geometric_of_lt_one (by positivity) hr_lt]

private theorem eLpNorm_inclusionOfLT_le (hs : s' < s) (u : TriebelLizorkinSpace F φ s p q) :
    eLpNorm (triebelMixedSeq 1 (fun j ↦ (((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ) • u.weightedBlocks j))
      p (volume : Measure E) ≤ ENNReal.ofReal ((1 - (2 : ℝ) ^ (s' - s))⁻¹) *
        eLpNorm (triebelMixedSeq q u.weightedBlocks) p (volume : Measure E) := by
  let c₀ : ℝ≥0 := ⟨(1 - (2 : ℝ) ^ (s' - s))⁻¹,
    inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hs)).le)⟩
  have hc₀_eq : ENNReal.ofReal ((1 - (2 : ℝ) ^ (s' - s))⁻¹) = (c₀ : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal c₀.2
  have hle : eLpNorm (triebelMixedSeq 1 (fun j ↦
        (((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ) • u.weightedBlocks j)) p volume ≤
      eLpNorm (c₀ • triebelMixedSeq q u.weightedBlocks) p volume :=
    eLpNorm_mono_eNorm_ae (aemeasurable_triebelMixedSeq 1 _).aestronglyMeasurable
      ((triebelMixedSeq_inclusionOfLT_le_ae F φ p hs u).mono fun _ hx ↦ by
        simpa [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ← hc₀_eq] using hx)
  rw [eLpNorm_const_smul_nnreal] at hle
  simpa [hc₀_eq, eNorm_eq_nnNorm] using hle

variable (q q') in
/-- Continuous `ℂ`-linear scale inclusion `F^s_{p, q}(E; F) →L[ℂ] F^{s'}_{p, q'}(E; F)` when
`s' < s`, for arbitrary fine indices `1 ≤ q, q' ≤ ∞` (`\label{thm:bh-triebel-lizorkin-basic}`(ii)).
-/
def inclusionOfLT (hs : s' < s) :
    TriebelLizorkinSpace F φ s p q →L[ℂ] TriebelLizorkinSpace F φ s' p q' :=
  have hc_nn : 0 ≤ (1 - (2 : ℝ) ^ (s' - s))⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hs)).le)
  let step1 : TriebelLizorkinSpace F φ s p q →L[ℂ] TriebelLizorkinSpace F φ s' p 1 :=
    LinearMap.mkContinuous
      { toFun := fun u ↦
          { toDistr := u.toDistr
            weightedBlocks := fun j ↦ (((2 : ℝ) ^ ((s' - s) * j) : ℝ) : ℂ) • u.weightedBlocks j
            coe_weightedBlocks_apply := fun j ↦ by
              rw [Lp.toTemperedDistribution_smul, u.coe_weightedBlocks_apply j, smul_smul,
                ← Complex.ofReal_mul, ← Real.rpow_add two_pos,
                show (s' - s) * (j : ℝ) + s * j = s' * j by ring]
            eLpNorm_lt_top := (eLpNorm_inclusionOfLT_le F φ p hs u).trans_lt
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.eLpNorm_lt_top) }
        map_add' := fun u v ↦ ext (toDistr_add u v)
        map_smul' := fun c u ↦ ext (toDistr_smul c u) }
      ((1 - (2 : ℝ) ^ (s' - s))⁻¹) fun u ↦ by
        calc (eLpNorm (triebelMixedSeq 1 _) p volume).toReal
            ≤ (ENNReal.ofReal ((1 - (2 : ℝ) ^ (s' - s))⁻¹) *
                eLpNorm (triebelMixedSeq q u.weightedBlocks) p volume).toReal :=
              ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top u.eLpNorm_lt_top.ne)
                (eLpNorm_inclusionOfLT_le F φ p hs u)
          _ = (1 - (2 : ℝ) ^ (s' - s))⁻¹ * ‖u‖ := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn]; rfl
  (inclusionOfLE F φ p le_rfl (Fact.out : 1 ≤ q')).comp step1

@[simp, grind =]
theorem toDistr_inclusionOfLT (hs : s' < s) (u : TriebelLizorkinSpace F φ s p q) :
    (inclusionOfLT F φ p q q' hs u).toDistr = u.toDistr := by rfl

variable (q q') in
/-- Factorization of `inclusionOfLT` through `F^{s'}_{p, 1}(E; F)`. -/
theorem inclusionOfLT_eq_inclusionOfLE_comp (hs : s' < s) :
    inclusionOfLT F φ p q q' hs =
      (inclusionOfLE F φ p le_rfl (Fact.out : 1 ≤ q')).comp (inclusionOfLT F φ p q 1 hs) :=
  ContinuousLinearMap.ext fun _ ↦ ext rfl

variable (q q') in
/-- Operator norm bound `‖inclusionOfLT‖ ≤ (1 - 2 ^ (s' - s))⁻¹`
(`\label{thm:bh-triebel-lizorkin-basic}`(ii)). -/
theorem norm_inclusionOfLT_le (hs : s' < s) :
    ‖inclusionOfLT F φ p q q' hs‖ ≤ (1 - (2 : ℝ) ^ (s' - s))⁻¹ := by
  have hc : 0 ≤ (1 - (2 : ℝ) ^ (s' - s))⁻¹ :=
    inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hs)).le)
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun u ↦ ?_
  rw [inclusionOfLT, ContinuousLinearMap.comp_apply]
  exact (norm_inclusionOfLE_apply_le F φ p le_rfl (Fact.out : 1 ≤ q') _).trans
    (ContinuousLinearMap.le_of_opNorm_le _ (LinearMap.mkContinuous_norm_le _ hc _) u)

/-- Pointwise norm bound `‖inclusionOfLT u‖ ≤ (1 - 2 ^ (s' - s))⁻¹ * ‖u‖`
(`\label{thm:bh-triebel-lizorkin-basic}`(ii)). -/
theorem norm_inclusionOfLT_apply_le (hs : s' < s) (u : TriebelLizorkinSpace F φ s p q) :
    ‖inclusionOfLT F φ p q q' hs u‖ ≤ (1 - (2 : ℝ) ^ (s' - s))⁻¹ * ‖u‖ :=
  (inclusionOfLT F φ p q q' hs).le_of_opNorm_le (norm_inclusionOfLT_le F φ p q q' hs) u

end ScaleInclusions

/-! #### Diagonal Besov isometry and upper Minkowski jaw embedding
(`\label{thm:bh-triebel-besov-jaw}`) -/

section BesovComparison

/-- **Diagonal Besov linear isometry (`\label{thm:bh-triebel-besov-jaw}`(i)):** for every
`1 ≤ p < ∞`, `F^s_{p, p}(E; F)` is `ℂ`-linearly isometric to `B^s_{p, p}(E; F)`. -/
def equivBesovSpaceDiag (hptop : p ≠ ∞) :
    TriebelLizorkinSpace F φ s p p ≃ₗᵢ[ℂ] BesovSpace F φ s p p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hmem_of_tl (u : TriebelLizorkinSpace F φ s p p) : Memℓp u.weightedBlocks p := by
    rw [memℓp_gen_iff hpr]
    have hlt : ∑' j : ℕ, ‖u.weightedBlocks j‖ₑ ^ p.toReal < ∞ := by
      have heLp := u.eLpNorm_lt_top
      rw [eLpNorm_triebelMixedSeq_diag hptop] at heLp
      have := ENNReal.rpow_lt_top_of_nonneg hpr.le heLp.ne
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at this
    exact ENNReal.summable_toReal hlt.ne |>.congr fun j ↦ by
      rw [← ENNReal.toReal_rpow, toReal_eNorm]
  have hfin_of_besov (v : BesovSpace F φ s p p) :
      eLpNorm (triebelMixedSeq p (v.weightedBlocks : ℕ → Lp F p (volume : Measure E))) p volume <
        ∞ := by
    rw [eLpNorm_triebelMixedSeq_diag hptop]
    have hsum : Summable fun j : ℕ ↦ ‖v.weightedBlocks j‖ ^ p.toReal :=
      (memℓp_gen_iff hpr).1 (lp.memℓp v.weightedBlocks)
    rw [tsum_enorm_rpow_eq_ofReal hpr.le hsum]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  exact
    { toFun := fun u ↦
        { toDistr := u.toDistr
          weightedBlocks := ⟨u.weightedBlocks, hmem_of_tl u⟩
          coe_weightedBlocks_apply := u.coe_weightedBlocks_apply }
      invFun := fun v ↦
        { toDistr := v.toDistr
          weightedBlocks := v.weightedBlocks
          coe_weightedBlocks_apply := v.coe_weightedBlocks_apply
          eLpNorm_lt_top := hfin_of_besov v }
      map_add' := fun u v ↦ BesovSpace.ext (toDistr_add u v)
      map_smul' := fun c u ↦ BesovSpace.ext (toDistr_smul c u)
      left_inv := fun u ↦ ext rfl
      right_inv := fun v ↦ BesovSpace.ext rfl
      norm_map' := fun u ↦ by
        let w_lp : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) p :=
          ⟨u.weightedBlocks, hmem_of_tl u⟩
        change ‖(⟨u.toDistr, w_lp, u.coe_weightedBlocks_apply⟩ : BesovSpace F φ s p p)‖ = ‖u‖
        rw [← BesovSpace.norm_weightedBlocks]
        change ‖w_lp‖ = ‖u‖
        rw [lp.norm_eq_tsum_rpow hpr, norm_def, eLpNorm_triebelMixedSeq_diag hptop,
          tsum_enorm_rpow_eq_ofReal hpr.le ((memℓp_gen_iff hpr).1 (hmem_of_tl u)),
          ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)] }

@[simp, grind =]
theorem toDistr_equivBesovSpaceDiag (hptop : p ≠ ∞) (u : TriebelLizorkinSpace F φ s p p) :
    (equivBesovSpaceDiag hptop u).toDistr = u.toDistr := by rfl

@[simp, grind =]
theorem toDistr_equivBesovSpaceDiag_symm (hptop : p ≠ ∞) (v : BesovSpace F φ s p p) :
    ((equivBesovSpaceDiag hptop).symm v).toDistr = v.toDistr := by rfl

/-- **Bessel-potential lifting isomorphism on the diagonal `F^s_{p, p}`** (`1 ≤ p < ∞`,
`\label{thm:bh-triebel-lizorkin-basic}`(iii)): `J^t` induces a topological `ℂ`-linear isomorphism
`F^s_{p, p}(E; F) ≃L[ℂ] F^{s - t}_{p, p}(E; F)`. -/
def besselPotentialDiagEquiv (hptop : p ≠ ∞) (t : ℝ) :
    TriebelLizorkinSpace F φ s p p ≃L[ℂ] TriebelLizorkinSpace F φ (s - t) p p :=
  (equivBesovSpaceDiag hptop).toContinuousLinearEquiv.trans
    ((BesovSpace.besselPotentialEquiv F φ p p t rfl).trans
      (equivBesovSpaceDiag hptop).symm.toContinuousLinearEquiv)

@[simp, grind =]
theorem toDistr_besselPotentialDiagEquiv (hptop : p ≠ ∞) (t : ℝ)
    (u : TriebelLizorkinSpace F φ s p p) :
    (besselPotentialDiagEquiv hptop t u).toDistr = besselPotential E F t u.toDistr := by
  simp [besselPotentialDiagEquiv]

private theorem memℓp_and_norm_le_of_max_ne_top (hptop : p ≠ ∞)
    (hrt : max p q ≠ ∞) (u : TriebelLizorkinSpace F φ s p q) :
    Memℓp u.weightedBlocks (max p q) ∧
      (∑' j : ℕ, ‖u.weightedBlocks j‖ ^ (max p q).toReal) ^ (1 / (max p q).toReal) ≤ ‖u‖ := by
  have hpr : p ≤ max p q := le_max_left p q
  have hqr : q ≤ max p q := le_max_right p q
  have hr1 : 1 ≤ max p q := le_max_of_le_left Fact.out
  have : Fact (1 ≤ max p q) := ⟨hr1⟩
  have hr0 : max p q ≠ 0 := (zero_lt_one.trans_le hr1).ne'
  have hrr : 0 < (max p q).toReal := ENNReal.toReal_pos hr0 hrt
  have h1 : (∑' j : ℕ, ‖u.weightedBlocks j‖ₑ ^ (max p q).toReal) ^ (1 / (max p q).toReal) ≤
      eLpNorm (triebelMixedSeq q u.weightedBlocks) p volume :=
    (tsum_enorm_rpow_le_eLpNorm_triebelMixedSeq hptop hrt hpr u.weightedBlocks).trans
      (eLpNorm_mono_eNorm (aemeasurable_triebelMixedSeq (max p q) _).aestronglyMeasurable
        fun x ↦ by
          rw [eNorm_eq_self]
          exact triebelMixedSeq_mono_exponent hqr _ x)
  have hlt : ∑' j : ℕ, ‖u.weightedBlocks j‖ₑ ^ (max p q).toReal < ∞ := by
    have h2 := h1.trans_lt u.eLpNorm_lt_top
    have h3 := ENNReal.rpow_lt_top_of_nonneg hrr.le h2.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hrr.ne', ENNReal.rpow_one] at h3
  have hsum : Summable fun j : ℕ ↦ ‖u.weightedBlocks j‖ ^ (max p q).toReal :=
    (ENNReal.summable_toReal hlt.ne).congr fun j ↦ by
      rw [← ENNReal.toReal_rpow, toReal_eNorm]
  refine ⟨(memℓp_gen_iff hrr).2 hsum, ?_⟩
  have htoR := ENNReal.toReal_mono u.eLpNorm_lt_top.ne h1
  rw [tsum_enorm_rpow_eq_ofReal hrr.le hsum, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)] at htoR
  exact htoR

/-- **Upper Minkowski jaw embedding (`\label{thm:bh-triebel-besov-jaw}`(ii)):** for every
`1 ≤ p < ∞` and `1 ≤ q ≤ ∞`, `F^s_{p, q}(E; F)` embeds continuously into
`B^s_{p, max p q}(E; F)` with norm at most `1`. -/
def toBesovOfMaxCLM (hptop : p ≠ ∞) [Fact (1 ≤ max p q)] :
    TriebelLizorkinSpace F φ s p q →L[ℂ] BesovSpace F φ s p (max p q) :=
  if hrt : max p q = ∞ then
    (BesovSpace.inclusion F φ p (le_rfl : s ≤ s) (by rw [hrt] : ∞ ≤ max p q)).comp toBesovTopCLM
  else
    LinearMap.mkContinuous
      { toFun := fun u ↦
          { toDistr := u.toDistr
            weightedBlocks := ⟨u.weightedBlocks, (memℓp_and_norm_le_of_max_ne_top hptop hrt u).1⟩
            coe_weightedBlocks_apply := u.coe_weightedBlocks_apply }
        map_add' := fun u v ↦ BesovSpace.ext (toDistr_add u v)
        map_smul' := fun c u ↦ BesovSpace.ext (toDistr_smul c u) }
      1 fun u ↦ by
        have hr0 : max p q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ max p q)).ne'
        have hrr : 0 < (max p q).toReal := ENNReal.toReal_pos hr0 hrt
        let w_lp : lp (fun _ : ℕ ↦ Lp F p (volume : Measure E)) (max p q) :=
          ⟨u.weightedBlocks, (memℓp_and_norm_le_of_max_ne_top hptop hrt u).1⟩
        change ‖({ toDistr := u.toDistr
                   weightedBlocks := w_lp
                   coe_weightedBlocks_apply := u.coe_weightedBlocks_apply } :
                   BesovSpace F φ s p (max p q))‖ ≤ 1 * ‖u‖
        rw [one_mul, ← BesovSpace.norm_weightedBlocks, lp.norm_eq_tsum_rpow hrr]
        exact (memℓp_and_norm_le_of_max_ne_top hptop hrt u).2

@[simp, grind =]
theorem toDistr_toBesovOfMaxCLM (hptop : p ≠ ∞) [Fact (1 ≤ max p q)]
    (u : TriebelLizorkinSpace F φ s p q) :
    (toBesovOfMaxCLM hptop u).toDistr = u.toDistr := by
  unfold toBesovOfMaxCLM
  split_ifs with hrt
  · simp
  · rfl

/-- Norm bound `‖toBesovOfMaxCLM hptop u‖ ≤ ‖u‖`. -/
theorem norm_toBesovOfMaxCLM_le (hptop : p ≠ ∞) [Fact (1 ≤ max p q)]
    (u : TriebelLizorkinSpace F φ s p q) :
    ‖toBesovOfMaxCLM hptop u‖ ≤ ‖u‖ := by
  have hop : ‖(toBesovOfMaxCLM hptop :
      TriebelLizorkinSpace F φ s p q →L[ℂ] BesovSpace F φ s p (max p q))‖ ≤ 1 := by
    unfold toBesovOfMaxCLM
    split_ifs with hrt
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, ContinuousLinearMap.comp_apply]
      exact (BesovSpace.norm_inclusion_le _ _ _).trans (norm_toBesovTopCLM_apply_le v)
    · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  simpa only [one_mul] using (toBesovOfMaxCLM hptop).le_of_opNorm_le hop u

end BesovComparison

end NormedSpace

end BasicStructure

end TriebelLizorkinSpace

end HarmonicAnalysis

/-! ### 3. Membership Constructor and Lower Minkowski Jaw Embedding from `TauCeti.BesovSpace` -/

namespace TemperedDistribution.MemTriebelMixedLp

open HarmonicAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Construct an element of `TriebelLizorkinSpace` from a proof of `MemTriebelMixedLp`. -/
def toTriebelLizorkinSpace {u : 𝓢'(E, F)}
    (hu : u.MemTriebelMixedLp φ s p q) : TriebelLizorkinSpace F φ s p q where
  toDistr := u
  weightedBlocks := hu.choose
  coe_weightedBlocks_apply := hu.choose_spec.1
  eLpNorm_lt_top := hu.choose_spec.2

@[simp, grind =]
theorem toDistr_toTriebelLizorkinSpace {u : 𝓢'(E, F)}
    (hu : u.MemTriebelMixedLp φ s p q) :
    hu.toTriebelLizorkinSpace.toDistr = u := by
  rfl

end TemperedDistribution.MemTriebelMixedLp

namespace TauCeti.BesovSpace

open HarmonicAnalysis

section LowerJaw

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {φ : ContDiffBump (0 : E)} {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem eLpNorm_weightedBlocks_min_le (hptop : p ≠ ∞) [Fact (1 ≤ min p q)]
    (v : BesovSpace F φ s p (min p q)) :
    eLpNorm (triebelMixedSeq q (v.weightedBlocks : ℕ → Lp F p (volume : Measure E))) p volume ≤
      ENNReal.ofReal ‖v‖ := by
  have hrp : min p q ≤ p := min_le_left p q
  have hrq : min p q ≤ q := min_le_right p q
  have hrt : min p q ≠ ∞ := (hrp.trans_lt hptop.lt_top).ne
  have hr0 : min p q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ min p q)).ne'
  have hrr : 0 < (min p q).toReal := ENNReal.toReal_pos hr0 hrt
  have hsum : Summable fun j : ℕ ↦ ‖v.weightedBlocks j‖ ^ (min p q).toReal :=
    (memℓp_gen_iff hrr).1 (lp.memℓp v.weightedBlocks)
  calc eLpNorm (triebelMixedSeq q (v.weightedBlocks : ℕ → Lp F p volume)) p volume
      ≤ eLpNorm (triebelMixedSeq (min p q) (v.weightedBlocks : ℕ → Lp F p volume)) p volume :=
        eLpNorm_mono_eNorm (aemeasurable_triebelMixedSeq q _).aestronglyMeasurable fun x ↦ by
          rw [eNorm_eq_self]
          exact triebelMixedSeq_mono_exponent hrq _ x
    _ ≤ (∑' j : ℕ, ‖v.weightedBlocks j‖ₑ ^ (min p q).toReal) ^ (1 / (min p q).toReal) :=
        eLpNorm_triebelMixedSeq_le_of_le hptop hrp _
    _ = ENNReal.ofReal ‖v‖ := by
        rw [tsum_enorm_rpow_eq_ofReal hrr.le hsum, ← BesovSpace.norm_weightedBlocks,
          lp.norm_eq_tsum_rpow hrr,
          ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (one_div_pos.2 hrr).le]

variable [Fact (1 ≤ q)]

/-- **Lower Minkowski jaw embedding (`\label{thm:bh-triebel-besov-jaw}`(ii)):** for every
`1 ≤ p < ∞` and `1 ≤ q ≤ ∞`, `B^s_{p, min p q}(E; F)` embeds continuously into
`F^s_{p, q}(E; F)` with norm at most `1`. -/
def toTriebelLizorkinOfMinCLM (hptop : p ≠ ∞) [Fact (1 ≤ min p q)] :
    BesovSpace F φ s p (min p q) →L[ℂ] TriebelLizorkinSpace F φ s p q :=
  LinearMap.mkContinuous
    { toFun := fun v ↦
        { toDistr := v.toDistr
          weightedBlocks := v.weightedBlocks
          coe_weightedBlocks_apply := v.coe_weightedBlocks_apply
          eLpNorm_lt_top := (eLpNorm_weightedBlocks_min_le hptop v).trans_lt ENNReal.ofReal_lt_top }
      map_add' := fun u v ↦ TriebelLizorkinSpace.ext (BesovSpace.toDistr_add u v)
      map_smul' := fun c u ↦ TriebelLizorkinSpace.ext (BesovSpace.toDistr_smul c u) }
    1 fun v ↦ by
      rw [one_mul]
      calc (eLpNorm (triebelMixedSeq q (v.weightedBlocks : ℕ → Lp F p volume)) p volume).toReal
          ≤ (ENNReal.ofReal ‖v‖).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNorm_weightedBlocks_min_le hptop v)
        _ = ‖v‖ := ENNReal.toReal_ofReal (norm_nonneg v)

@[simp, grind =]
theorem toDistr_toTriebelLizorkinOfMinCLM (hptop : p ≠ ∞) [Fact (1 ≤ min p q)]
    (v : BesovSpace F φ s p (min p q)) :
    (toTriebelLizorkinOfMinCLM hptop v).toDistr = v.toDistr := by
  rfl

/-- Norm bound `‖toTriebelLizorkinOfMinCLM hptop v‖ ≤ ‖v‖`. -/
theorem norm_toTriebelLizorkinOfMinCLM_le (hptop : p ≠ ∞) [Fact (1 ≤ min p q)]
    (v : BesovSpace F φ s p (min p q)) :
    ‖toTriebelLizorkinOfMinCLM hptop v‖ ≤ ‖v‖ := by
  have hop : ‖(toTriebelLizorkinOfMinCLM hptop :
      BesovSpace F φ s p (min p q) →L[ℂ] TriebelLizorkinSpace F φ s p q)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  simpa only [one_mul] using (toTriebelLizorkinOfMinCLM hptop).le_of_opNorm_le hop v

end LowerJaw

end TauCeti.BesovSpace

namespace HarmonicAnalysis.TriebelLizorkinSpace

open TauCeti

/-- **Non-vacuity witness (`\label{thm:bh-triebel-besov-jaw}`):** whenever `F` is nontrivial and
`1 ≤ p < ∞`, `1 ≤ q ≤ ∞`, the inhomogeneous Triebel–Lizorkin space `F^s_{p, q}(E; F)` is
nontrivial. -/
theorem nontrivial_of_lt_top {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] [Nontrivial F] {φ : ContDiffBump (0 : E)} {s : ℝ}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p < ∞) :
    Nontrivial (TriebelLizorkinSpace F φ s p q) := by
  have : Fact (1 ≤ min p q) := ⟨le_min Fact.out Fact.out⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : BesovSpace F φ s p (min p q))
  exact ⟨⟨BesovSpace.toTriebelLizorkinOfMinCLM hp.ne v, 0, fun h0 ↦
    hv (BesovSpace.ext (by simpa using congrArg TriebelLizorkinSpace.toDistr h0))⟩⟩

end HarmonicAnalysis.TriebelLizorkinSpace

end
