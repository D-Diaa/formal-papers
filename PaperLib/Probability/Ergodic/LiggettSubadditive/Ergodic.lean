module

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.Ergodic.LiggettSubadditive.Tiling

import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
import PaperLib.Probability.Ergodic.SublinearTracking

/-!
# Liggett's Improved Superadditive and Subadditive Ergodic Theorems

This module develops Liggett's improved superadditive ergodic theorem and its dual subadditive
theorem on probability spaces under Liggett's four minimal hypotheses (zero-anchored
superadditivity/subadditivity only, block ergodicity via `ProbabilityTheory.IsErgodicProcess`,
stationary increment laws via `IdentDistrib`, and one-step negative-part or positive-part
integrability):

- **Superadditive interface and asymptotic slope**:
  `PaperLib.ProbabilityTheory.IsLiggettSuperadditive`,
  `PaperLib.ProbabilityTheory.superadditiveGamma`,
  `PaperLib.ProbabilityTheory.superadditiveGammaReal`, finiteness characterization
  (`PaperLib.ProbabilityTheory.superadditiveGamma_ne_top_iff`), Fekete expectation convergence
  (`PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_integral_div`), almost-sure
  extended-real convergence (`PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_ereal`),
  almost-sure `+∞` divergence when `γ = ⊤`
  (`PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_atTop`), and almost-sure and
  $L^1(\mu)$ convergence when `γ < ⊤`
  (`PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_real`).
- **Dual subadditive interface and asymptotic slope**:
  `PaperLib.ProbabilityTheory.IsLiggettSubadditive`,
  `PaperLib.ProbabilityTheory.subadditiveGamma`,
  `PaperLib.ProbabilityTheory.subadditiveGammaReal`, negation duality
  (`PaperLib.ProbabilityTheory.isLiggettSubadditive_neg_iff`,
  `PaperLib.ProbabilityTheory.subadditiveGamma_neg`), finiteness characterization
  (`PaperLib.ProbabilityTheory.subadditiveGamma_ne_bot_iff`), Fekete expectation convergence
  (`PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_integral_div`), almost-sure `EReal`
  convergence (`PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_ereal`), almost-sure `-∞`
  divergence when `γ = ⊥` (`PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_atBot`), and
  almost-sure and $L^1(\mu)$ convergence when `⊥ < γ`
  (`PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_real`).
- **Nonnegative i.i.d.-block specialization**:
  `PaperLib.ProbabilityTheory.isLiggettSuperadditive_of_nonneg_iid` and
  `PaperLib.ProbabilityTheory.liggett_superadditive_of_nonneg_iid`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsLiggettSuperadditive`,
  `PaperLib.ProbabilityTheory.isLiggettSuperadditive_iff`,
  `PaperLib.ProbabilityTheory.IsLiggettSuperadditive.of_ae_pairwise`,
  `PaperLib.ProbabilityTheory.superadditiveGamma`,
  `PaperLib.ProbabilityTheory.superadditiveGammaReal`: superadditive Liggett hypotheses and
  canonical asymptotic slope.
- `PaperLib.ProbabilityTheory.liggett_superadditive_gamma_ne_bot`,
  `PaperLib.ProbabilityTheory.superadditiveGamma_ne_top_iff`,
  `PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_integral_div`,
  `PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_ereal`,
  `PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_atTop`,
  `PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_ae_real`,
  `PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_L1`,
  `PaperLib.ProbabilityTheory.liggett_superadditive_tendsto_real`: Liggett's superadditive ergodic
  theorem.
- `PaperLib.ProbabilityTheory.IsLiggettSubadditive`,
  `PaperLib.ProbabilityTheory.isLiggettSubadditive_iff`,
  `PaperLib.ProbabilityTheory.IsLiggettSubadditive.of_ae_pairwise`,
  `PaperLib.ProbabilityTheory.subadditiveGamma`,
  `PaperLib.ProbabilityTheory.subadditiveGammaReal`,
  `PaperLib.ProbabilityTheory.liggett_subadditive_gamma_ne_top`,
  `PaperLib.ProbabilityTheory.subadditiveGamma_ne_bot_iff`,
  `PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_integral_div`,
  `PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_ereal`,
  `PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_atBot`,
  `PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_ae_real`,
  `PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_L1`,
  `PaperLib.ProbabilityTheory.liggett_subadditive_tendsto_real`: dual subadditive ergodic theorem.
- `PaperLib.ProbabilityTheory.isLiggettSuperadditive_of_nonneg_iid`,
  `PaperLib.ProbabilityTheory.superadditiveGamma_nonneg_of_nonneg`,
  `PaperLib.ProbabilityTheory.liggett_superadditive_of_nonneg_iid`: nonnegative i.i.d.-block
  specialization.

## References

- T. M. Liggett, *An Improved Subadditive Ergodic Theorem*, Ann. Probab. 13 (1985), 1279-1285,
  `doi:10.1214/aop/1176992811`.
- T. M. Liggett, *Interacting Particle Systems*, Springer, 1985,
  `doi:10.1007/978-1-4613-8542-4`.
- J. F. C. Kingman, *Subadditive Ergodic Theory*, Ann. Probab. 1 (1973), 883-899,
  `doi:10.1214/aop/1176996798`.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
-/

public section

open Filter Finset Function MeasureTheory _root_.ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.ProbabilityTheory

section Interface

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Hypotheses of Liggett's improved superadditive ergodic theorem on `(Ω, μ)`:
1. `X m n` is measurable for all `m ≤ n`;
2. `X 0 0 = 0` and `X 0 m + X m n ≤ X 0 n` for all `m ≤ n`, `μ`-almost everywhere;
3. for every `k ≥ 1`, the `k`-block process `n ↦ X (n * k) ((n + 1) * k)` is ergodic
   (`IsErgodicProcess`) with respect to `μ`;
4. the increment sequence `k ↦ X m (m + k)` is stationary in law (`IdentDistrib`) across `m : ℕ`;
5. the one-step negative part `max (-X 0 1) 0` is `μ`-integrable. -/
class IsLiggettSuperadditive (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) : Prop where
  measurable : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n)
  ae_superadditive : ∀ᵐ ω ∂μ, IsZeroSuperadditiveArray (fun m n ↦ X m n ω)
  ergodic_blocks : ∀ ⦃k : ℕ⦄, 1 ≤ k →
    IsErgodicProcess (fun n ω ↦ X (n * k) ((n + 1) * k) ω) μ
  stationary_increments : ∀ m : ℕ,
    IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω) (fun ω (k : ℕ) ↦ X (m + 1) (m + k + 1) ω) μ μ
  integrable_negPart : Integrable (fun ω ↦ max (-X 0 1 ω) 0) μ

@[grind =]
lemma isLiggettSuperadditive_iff {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} :
    IsLiggettSuperadditive μ X ↔ (∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n)) ∧
      (∀ᵐ ω ∂μ, IsZeroSuperadditiveArray (fun m n ↦ X m n ω)) ∧
      (∀ ⦃k : ℕ⦄, 1 ≤ k → IsErgodicProcess (fun n ω ↦ X (n * k) ((n + 1) * k) ω) μ) ∧
      (∀ m : ℕ, IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω)
        (fun ω (k : ℕ) ↦ X (m + 1) (m + k + 1) ω) μ μ) ∧
      Integrable (fun ω ↦ max (-X 0 1 ω) 0) μ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Constructor from pairwise almost-sure superadditivity (combining countably many null sets). -/
theorem IsLiggettSuperadditive.of_ae_pairwise {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hmeas : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n)) (h0 : ∀ᵐ ω ∂μ, X 0 0 ω = 0)
    (hsup : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ᵐ ω ∂μ, X 0 m ω + X m n ω ≤ X 0 n ω)
    (herg : ∀ ⦃k : ℕ⦄, 1 ≤ k → IsErgodicProcess (fun n ω ↦ X (n * k) ((n + 1) * k) ω) μ)
    (hstat : ∀ m : ℕ, IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω)
      (fun ω (k : ℕ) ↦ X (m + 1) (m + k + 1) ω) μ μ)
    (hneg : Integrable (fun ω ↦ max (-X 0 1 ω) 0) μ) : IsLiggettSuperadditive μ X := by
  have h_all : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂μ, p.1 ≤ p.2 → X 0 p.1 ω + X p.1 p.2 ω ≤ X 0 p.2 ω :=
    fun p ↦ if h : p.1 ≤ p.2 then (hsup h).mono fun _ hω _ ↦ hω
      else Eventually.of_forall fun _ hp ↦ absurd hp h
  exact ⟨hmeas, (h0.and (ae_all_iff.mpr h_all)).mono
    fun _ ⟨hω0, hωs⟩ ↦ isZeroSuperadditiveArray_iff.mpr ⟨hω0, fun m n hmn ↦ hωs (m, n) hmn⟩,
    herg, hstat, hneg⟩

/-- Hypotheses of Liggett's subadditive ergodic theorem on `(Ω, μ)`:
1. `X m n` is measurable for all `m ≤ n`;
2. `X 0 0 = 0` and `X 0 n ≤ X 0 m + X m n` for all `m ≤ n`, `μ`-almost everywhere;
3. for every `k ≥ 1`, the `k`-block process `n ↦ X (n * k) ((n + 1) * k)` is ergodic
   (`IsErgodicProcess`) with respect to `μ`;
4. the increment sequence `k ↦ X m (m + k)` is stationary in law (`IdentDistrib`) across `m : ℕ`;
5. the one-step positive part `max (X 0 1) 0` is `μ`-integrable. -/
class IsLiggettSubadditive (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) : Prop where
  measurable : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n)
  ae_subadditive : ∀ᵐ ω ∂μ, IsZeroSubadditiveArray (fun m n ↦ X m n ω)
  ergodic_blocks : ∀ ⦃k : ℕ⦄, 1 ≤ k →
    IsErgodicProcess (fun n ω ↦ X (n * k) ((n + 1) * k) ω) μ
  stationary_increments : ∀ m : ℕ,
    IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω) (fun ω (k : ℕ) ↦ X (m + 1) (m + k + 1) ω) μ μ
  integrable_posPart : Integrable (fun ω ↦ max (X 0 1 ω) 0) μ

@[grind =]
lemma isLiggettSubadditive_iff {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} :
    IsLiggettSubadditive μ X ↔ (∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n)) ∧
      (∀ᵐ ω ∂μ, IsZeroSubadditiveArray (fun m n ↦ X m n ω)) ∧
      (∀ ⦃k : ℕ⦄, 1 ≤ k → IsErgodicProcess (fun n ω ↦ X (n * k) ((n + 1) * k) ω) μ) ∧
      (∀ m : ℕ, IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω)
        (fun ω (k : ℕ) ↦ X (m + 1) (m + k + 1) ω) μ μ) ∧
      Integrable (fun ω ↦ max (X 0 1 ω) 0) μ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Constructor from pairwise almost-sure subadditivity (combining countably many null sets). -/
theorem IsLiggettSubadditive.of_ae_pairwise {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hmeas : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n)) (h0 : ∀ᵐ ω ∂μ, X 0 0 ω = 0)
    (hsub : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ᵐ ω ∂μ, X 0 n ω ≤ X 0 m ω + X m n ω)
    (herg : ∀ ⦃k : ℕ⦄, 1 ≤ k → IsErgodicProcess (fun n ω ↦ X (n * k) ((n + 1) * k) ω) μ)
    (hstat : ∀ m : ℕ, IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω)
      (fun ω (k : ℕ) ↦ X (m + 1) (m + k + 1) ω) μ μ)
    (hpos : Integrable (fun ω ↦ max (X 0 1 ω) 0) μ) : IsLiggettSubadditive μ X := by
  have h_all : ∀ p : ℕ × ℕ, ∀ᵐ ω ∂μ, p.1 ≤ p.2 → X 0 p.2 ω ≤ X 0 p.1 ω + X p.1 p.2 ω :=
    fun p ↦ if h : p.1 ≤ p.2 then (hsub h).mono fun _ hω _ ↦ hω
      else Eventually.of_forall fun _ hp ↦ absurd hp h
  exact ⟨hmeas, (h0.and (ae_all_iff.mpr h_all)).mono
    fun _ ⟨hω0, hωs⟩ ↦ isZeroSubadditiveArray_iff.mpr ⟨hω0, fun m n hmn ↦ hωs (m, n) hmn⟩,
    herg, hstat, hpos⟩

private lemma isErgodicProcess_neg_iff {μ : Measure Ω} {Y : ℕ → Ω → ℝ} :
    IsErgodicProcess (fun n ω ↦ -Y n ω) μ ↔ IsErgodicProcess Y μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_measurable measurable_neg⟩
  have h2 := h.comp_measurable (measurable_neg : Measurable (fun t : ℝ ↦ -t))
  simpa only [neg_neg] using h2

/-- Negating a two-index array swaps Liggett superadditivity and Liggett subadditivity. -/
theorem isLiggettSuperadditive_neg_iff {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} :
    IsLiggettSuperadditive μ (-X) ↔ IsLiggettSubadditive μ X := by
  simp only [isLiggettSuperadditive_iff, isLiggettSubadditive_iff, Pi.neg_apply]
  refine and_congr ⟨fun h m n hmn ↦ by simpa using (h hmn).neg, fun h m n hmn ↦ (h hmn).neg⟩ ?_
  refine and_congr (eventually_congr (Eventually.of_forall fun ω ↦ by
    change IsZeroSuperadditiveArray (-fun m n ↦ X m n ω) ↔
      IsZeroSubadditiveArray (fun m n ↦ X m n ω)
    exact isZeroSuperadditiveArray_neg_iff)) ?_
  refine and_congr (forall₂_congr fun k _ ↦ isErgodicProcess_neg_iff) ?_
  refine and_congr (forall_congr' fun m ↦ ?_) (by simp)
  have h_neg : Measurable (fun u : ℕ → ℝ ↦ fun k ↦ -u k) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).neg
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp h_neg⟩
  simpa only [Function.comp_def, neg_neg] using h.comp h_neg

/-- Negating a two-index array swaps Liggett subadditivity and Liggett superadditivity. -/
theorem isLiggettSubadditive_neg_iff {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} :
    IsLiggettSubadditive μ (-X) ↔ IsLiggettSuperadditive μ X := by
  rw [← isLiggettSuperadditive_neg_iff, neg_neg]

lemma identDistrib_increments_zero_of_stat {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hstat : ∀ m : ℕ, IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω)
      (fun ω (k : ℕ) ↦ X (m + 1) (m + k + 1) ω) μ μ) (m : ℕ) :
    IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω) (fun ω (k : ℕ) ↦ X 0 k ω) μ μ := by
  induction m with
  | zero =>
    have h_eq : (fun ω (k : ℕ) ↦ X 0 (0 + k) ω) = fun ω k ↦ X 0 k ω := by
      ext ω k; simp
    rw [h_eq]
    exact IdentDistrib.refl (by simpa using (hstat 0).aemeasurable_fst)
  | succ m ih =>
    have h_eq : (fun ω (k : ℕ) ↦ X (m + 1) (m + 1 + k) ω) =
        fun ω k ↦ X (m + 1) (m + k + 1) ω := by
      ext ω k; rw [Nat.add_right_comm m 1 k]
    rw [h_eq]
    exact (hstat m).symm.trans ih

namespace IsLiggettSuperadditive

variable {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

lemma identDistrib_increments_zero (hX : IsLiggettSuperadditive μ X) (m : ℕ) :
    IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω) (fun ω (k : ℕ) ↦ X 0 k ω) μ μ :=
  identDistrib_increments_zero_of_stat hX.stationary_increments m

lemma identDistrib_step (hX : IsLiggettSuperadditive μ X) (m k : ℕ) :
    IdentDistrib (X m (m + k)) (X 0 k) μ μ :=
  (hX.identDistrib_increments_zero m).comp (measurable_pi_apply k)

lemma identDistrib_negPart_step (hX : IsLiggettSuperadditive μ X) (m : ℕ) :
    IdentDistrib (fun ω ↦ max (-X m (m + 1) ω) 0) (fun ω ↦ max (-X 0 1 ω) 0) μ μ :=
  (hX.identDistrib_step m 1).comp (measurable_id.neg.max measurable_const)

lemma integrable_negPart_step (hX : IsLiggettSuperadditive μ X) (m : ℕ) :
    Integrable (fun ω ↦ max (-X m (m + 1) ω) 0) μ :=
  (hX.identDistrib_negPart_step m).symm.integrable_snd hX.integrable_negPart

lemma integrable_negPart_zero (hX : IsLiggettSuperadditive μ X) (n : ℕ) :
    Integrable (fun ω ↦ max (-X 0 n ω) 0) μ := by
  have hsum : Integrable (fun ω ↦ ∑ i ∈ range n, max (-X i (i + 1) ω) 0) μ :=
    integrable_finsetSum (range n) fun i _ ↦ hX.integrable_negPart_step i
  refine hsum.mono' ((hX.measurable (Nat.zero_le n)).neg.max measurable_const).aestronglyMeasurable
    (hX.ae_superadditive.mono fun ω hω ↦ ?_)
  rw [isZeroSuperadditiveArray_iff] at hω
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  have h_sub := superadditive_sub_sum_negPart_le (x := fun a b ↦ X a b ω) hω.2 0 n
  simp only [hω.1, zero_add, Nat.Ico_zero_eq_range] at h_sub
  exact max_le (by linarith) (sum_nonneg fun _ _ ↦ le_max_right _ _)

lemma negExpectation_zero_lt_top (hX : IsLiggettSuperadditive μ X) (n : ℕ) :
    negExpectation μ (X 0 n) < ⊤ :=
  negExpectation_lt_top_of_integrable_negPart (hX.integrable_negPart_zero n)

lemma ae_superadditiveBlockAvg_le_div (hX : IsLiggettSuperadditive μ X) :
    ∀ᵐ ω ∂μ, ∀ k n : ℕ, superadditiveBlockAvg (fun a b ↦ X a b ω) k n ≤ X 0 n ω / (n : ℝ) :=
  hX.ae_superadditive.mono fun _ hω k n ↦ by
    rw [isZeroSuperadditiveArray_iff] at hω
    exact superadditiveBlockAvg_le_div hω.1 hω.2 k n

end IsLiggettSuperadditive

namespace IsLiggettSubadditive

variable {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

lemma neg_superadditive (hX : IsLiggettSubadditive μ X) :
    IsLiggettSuperadditive μ (-X) :=
  isLiggettSuperadditive_neg_iff.mpr hX

lemma identDistrib_increments_zero (hX : IsLiggettSubadditive μ X) (m : ℕ) :
    IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω) (fun ω (k : ℕ) ↦ X 0 k ω) μ μ :=
  identDistrib_increments_zero_of_stat hX.stationary_increments m

lemma identDistrib_step (hX : IsLiggettSubadditive μ X) (m k : ℕ) :
    IdentDistrib (X m (m + k)) (X 0 k) μ μ :=
  (hX.identDistrib_increments_zero m).comp (measurable_pi_apply k)

lemma integrable_posPart_step (hX : IsLiggettSubadditive μ X) (m : ℕ) :
    Integrable (fun ω ↦ max (X m (m + 1) ω) 0) μ := by
  simpa using hX.neg_superadditive.integrable_negPart_step m

lemma integrable_posPart_zero (hX : IsLiggettSubadditive μ X) (n : ℕ) :
    Integrable (fun ω ↦ max (X 0 n ω) 0) μ := by
  simpa using hX.neg_superadditive.integrable_negPart_zero n

lemma posExpectation_zero_lt_top (hX : IsLiggettSubadditive μ X) (n : ℕ) :
    posExpectation μ (X 0 n) < ⊤ := by
  simpa using hX.neg_superadditive.negExpectation_zero_lt_top n

end IsLiggettSubadditive

end Interface

section AsymptoticSlope

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Canonical extended-real superadditive asymptotic slope
`⨆ n ≥ 1, erealIntegral μ (X 0 n) / n ∈ [-∞, ∞]`. -/
noncomputable def superadditiveGamma (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) : EReal :=
  ⨆ n : {n : ℕ // 1 ≤ n}, erealIntegral μ (X 0 n.1) / (n.1 : EReal)

lemma superadditiveGamma_def (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) :
    superadditiveGamma μ X =
      ⨆ n : {n : ℕ // 1 ≤ n}, erealIntegral μ (X 0 n.1) / (n.1 : EReal) := by
  rw [superadditiveGamma]

/-- Real-valued projection `(superadditiveGamma μ X).toReal` of the asymptotic slope. -/
noncomputable def superadditiveGammaReal (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) : ℝ :=
  (superadditiveGamma μ X).toReal

lemma superadditiveGammaReal_def (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) :
    superadditiveGammaReal μ X = (superadditiveGamma μ X).toReal := by
  rw [superadditiveGammaReal]

/-- Canonical extended-real subadditive asymptotic slope
`⨅ n ≥ 1, erealIntegral μ (X 0 n) / n ∈ [-∞, ∞]`. -/
noncomputable def subadditiveGamma (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) : EReal :=
  ⨅ n : {n : ℕ // 1 ≤ n}, erealIntegral μ (X 0 n.1) / (n.1 : EReal)

lemma subadditiveGamma_def (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) :
    subadditiveGamma μ X =
      ⨅ n : {n : ℕ // 1 ≤ n}, erealIntegral μ (X 0 n.1) / (n.1 : EReal) := by
  rw [subadditiveGamma]

/-- Real-valued projection `(subadditiveGamma μ X).toReal` of the subadditive asymptotic slope. -/
noncomputable def subadditiveGammaReal (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) : ℝ :=
  (subadditiveGamma μ X).toReal

lemma subadditiveGammaReal_def (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ) :
    subadditiveGammaReal μ X = (subadditiveGamma μ X).toReal := by
  rw [subadditiveGammaReal]

lemma erealIntegral_div_le_superadditiveGamma (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) : erealIntegral μ (X 0 k) / (k : EReal) ≤ superadditiveGamma μ X :=
  le_iSup (fun n : {n : ℕ // 1 ≤ n} ↦ erealIntegral μ (X 0 n.1) / (n.1 : EReal)) ⟨k, hk⟩

lemma subadditiveGamma_le_erealIntegral_div (μ : Measure Ω) (X : ℕ → ℕ → Ω → ℝ)
    {k : ℕ} (hk : 1 ≤ k) : subadditiveGamma μ X ≤ erealIntegral μ (X 0 k) / (k : EReal) :=
  iInf_le (fun n : {n : ℕ // 1 ≤ n} ↦ erealIntegral μ (X 0 n.1) / (n.1 : EReal)) ⟨k, hk⟩

private lemma ereal_neg_div_nat {z : EReal} {n : ℕ} : (-z) / (n : EReal) = -(z / (n : EReal)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_pos : (0 : EReal) < (n : EReal) := by exact_mod_cast hn
  have hn_top : (n : EReal) ≠ ⊤ := EReal.coe_ne_top n
  induction z with
  | bot =>
    rw [EReal.neg_bot, EReal.top_div_of_pos_ne_top hn_pos hn_top,
      EReal.bot_div_of_pos_ne_top hn_pos hn_top, EReal.neg_bot]
  | coe r =>
    rw [← EReal.coe_neg, ← EReal.coe_natCast, ← EReal.coe_div, ← EReal.coe_div, neg_div,
      EReal.coe_neg]
  | top =>
    rw [EReal.neg_top, EReal.bot_div_of_pos_ne_top hn_pos hn_top,
      EReal.top_div_of_pos_ne_top hn_pos hn_top, EReal.neg_top]

/-- Negation duality for asymptotic slopes when every `X 0 n` has guarded extended expectation. -/
theorem superadditiveGamma_neg {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hguard : ∀ n : ℕ, 1 ≤ n →
      posExpectation μ (X 0 n) < ⊤ ∨ negExpectation μ (X 0 n) < ⊤) :
    superadditiveGamma μ (-X) = -subadditiveGamma μ X := by
  rw [superadditiveGamma_def, subadditiveGamma_def]
  have hterm : ∀ n : {n : ℕ // 1 ≤ n},
      erealIntegral μ ((-X) 0 n.1) / (n.1 : EReal) =
        -(erealIntegral μ (X 0 n.1) / (n.1 : EReal)) := fun n ↦ by
    change erealIntegral μ (-(X 0 n.1)) / (n.1 : EReal) = _
    rw [erealIntegral_neg (hguard n.1 n.2), ereal_neg_div_nat]
  simp_rw [hterm]
  refine le_antisymm (iSup_le fun n ↦ EReal.neg_le_neg_iff.mpr (iInf_le _ n)) ?_
  rw [← EReal.neg_le_neg_iff, neg_neg]
  exact le_iInf fun n ↦ by
    rw [← EReal.neg_le_neg_iff, neg_neg]
    exact le_iSup (fun m : {m : ℕ // 1 ≤ m} ↦ -(erealIntegral μ (X 0 m.1) / (m.1 : EReal))) n

/-- Negation duality: `subadditiveGamma μ (-X) = -superadditiveGamma μ X`. -/
theorem subadditiveGamma_neg {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hguard : ∀ n : ℕ, 1 ≤ n →
      posExpectation μ (X 0 n) < ⊤ ∨ negExpectation μ (X 0 n) < ⊤) :
    subadditiveGamma μ (-X) = -superadditiveGamma μ X := by
  have hguard_neg : ∀ n : ℕ, 1 ≤ n →
      posExpectation μ ((-X) 0 n) < ⊤ ∨ negExpectation μ ((-X) 0 n) < ⊤ := fun n hn ↦ by
    simpa [or_comm] using hguard n hn
  have h := superadditiveGamma_neg (μ := μ) (X := -X) hguard_neg
  rw [neg_neg] at h
  rw [← neg_inj, h, neg_neg]

/-- Under `IsLiggettSuperadditive μ X`, `superadditiveGamma μ X ≠ ⊥` (`-∞ < γ ≤ ∞`). -/
theorem liggett_superadditive_gamma_ne_bot {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSuperadditive μ X) : superadditiveGamma μ X ≠ ⊥ := fun hbot ↦ by
  have h1 := erealIntegral_div_le_superadditiveGamma μ X le_rfl
  rw [hbot, Nat.cast_one, div_one, le_bot_iff] at h1
  exact erealIntegral_ne_bot_of_negExpectation_lt_top (hX.negExpectation_zero_lt_top 1) h1

/-- Under `IsLiggettSubadditive μ X`, `subadditiveGamma μ X ≠ ⊤` (`-∞ ≤ γ < ∞`). -/
theorem liggett_subadditive_gamma_ne_top {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSubadditive μ X) : subadditiveGamma μ X ≠ ⊤ := fun htop ↦ by
  have h1 := subadditiveGamma_le_erealIntegral_div μ X le_rfl
  rw [htop, Nat.cast_one, div_one, top_le_iff] at h1
  exact erealIntegral_ne_top_of_posExpectation_lt_top (hX.posExpectation_zero_lt_top 1) h1

lemma coe_superadditiveGammaReal {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) :
    ((superadditiveGammaReal μ X : ℝ) : EReal) = superadditiveGamma μ X :=
  EReal.coe_toReal h_fin (liggett_superadditive_gamma_ne_bot hX)

lemma coe_subadditiveGammaReal {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSubadditive μ X) (h_fin : subadditiveGamma μ X ≠ ⊥) :
    ((subadditiveGammaReal μ X : ℝ) : EReal) = subadditiveGamma μ X :=
  EReal.coe_toReal (liggett_subadditive_gamma_ne_top hX) h_fin

lemma IsLiggettSuperadditive.integrable_zero_of_gamma_ne_top {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) (n : ℕ) :
    Integrable (X 0 n) μ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (integrable_zero Ω ℝ μ).congr (hX.ae_superadditive.mono fun _ h ↦ h.1.symm)
  · rw [← erealIntegral_lt_top_iff_integrable (hX.measurable (Nat.zero_le n)).aemeasurable
      (hX.negExpectation_zero_lt_top n)]
    by_contra h_nlt
    rw [not_lt, top_le_iff] at h_nlt
    have hle := erealIntegral_div_le_superadditiveGamma μ X hn
    have hn_pos : (0 : EReal) < (n : EReal) := by exact_mod_cast hn
    rw [h_nlt, EReal.top_div_of_pos_ne_top hn_pos (EReal.coe_ne_top n), top_le_iff] at hle
    exact h_fin hle

lemma IsLiggettSuperadditive.integrable_step_of_gamma_ne_top {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) (m k : ℕ) :
    Integrable (X m (m + k)) μ :=
  (hX.identDistrib_step m k).symm.integrable_snd (hX.integrable_zero_of_gamma_ne_top h_fin k)

lemma IsLiggettSuperadditive.isSuperadditiveSeq_integral {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) :
    IsSuperadditiveSeq (fun n ↦ ∫ ω, X 0 n ω ∂μ) := fun m n _ _ ↦ by
  have hm := hX.integrable_zero_of_gamma_ne_top h_fin m
  have hmn := hX.integrable_step_of_gamma_ne_top h_fin m n
  have hid := (hX.identDistrib_step m n).integral_eq
  change (∫ ω, X 0 m ω ∂μ) + (∫ ω, X 0 n ω ∂μ) ≤ ∫ ω, X 0 (m + n) ω ∂μ
  rw [← hid, ← integral_add hm hmn]
  exact integral_mono_ae (hm.add hmn) (hX.integrable_zero_of_gamma_ne_top h_fin (m + n))
    (hX.ae_superadditive.mono fun _ h ↦ h.2 (Nat.le_add_right m n))

private lemma erealIntegral_div_eq_coe_of_integrable {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : Integrable Y μ) (k : ℕ) :
    erealIntegral μ Y / (k : EReal) = (((∫ ω, Y ω ∂μ) / (k : ℝ) : ℝ) : EReal) := by
  rw [erealIntegral_eq_integral_of_integrable hY, EReal.coe_div]; rfl

lemma IsLiggettSuperadditive.integral_div_le_gammaReal {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    (∫ ω, X 0 k ω ∂μ) / (k : ℝ) ≤ superadditiveGammaReal μ X := by
  rw [← EReal.coe_le_coe_iff, coe_superadditiveGammaReal hX h_fin,
    ← erealIntegral_div_eq_coe_of_integrable (hX.integrable_zero_of_gamma_ne_top h_fin k)]
  exact erealIntegral_div_le_superadditiveGamma μ X hk

/-- Characterization of finiteness: `superadditiveGamma μ X ≠ ⊤` iff every `X 0 n` is integrable
and `{(∫ X 0 n) / n : n ≥ 1}` is bounded above. -/
theorem superadditiveGamma_ne_top_iff {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSuperadditive μ X) :
    superadditiveGamma μ X ≠ ⊤ ↔ (∀ n : ℕ, Integrable (X 0 n) μ) ∧
      BddAbove ((fun n : ℕ ↦ (∫ ω, X 0 n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) := by
  refine ⟨fun hf ↦ ⟨hX.integrable_zero_of_gamma_ne_top hf, ⟨superadditiveGammaReal μ X, ?_⟩⟩,
    fun ⟨hint, ⟨M, hM⟩⟩ ↦ ne_top_of_le_ne_top (EReal.coe_ne_top M) ?_⟩
  · rintro _ ⟨n, hn, rfl⟩; exact hX.integral_div_le_gammaReal hf hn
  · rw [superadditiveGamma_def]
    exact iSup_le fun n ↦ by
      rw [erealIntegral_div_eq_coe_of_integrable (hint n.1) n.1, EReal.coe_le_coe_iff]
      exact hM ⟨n.1, n.2, rfl⟩

/-- When `superadditiveGamma μ X ≠ ⊤`, `superadditiveGammaReal μ X` equals `superadditiveSeqLim`
of expectations `fun n ↦ ∫ ω, X 0 n ω ∂μ`. -/
theorem superadditiveGammaReal_eq_iSup {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) :
    superadditiveGammaReal μ X = superadditiveSeqLim (fun n ↦ ∫ ω, X 0 n ω ∂μ) := by
  have hbdd := ((superadditiveGamma_ne_top_iff hX).mp h_fin).2
  refine le_antisymm ?_ ?_
  · rw [← EReal.coe_le_coe_iff, coe_superadditiveGammaReal hX h_fin, superadditiveGamma_def]
    exact iSup_le fun n ↦ by
      rw [erealIntegral_div_eq_coe_of_integrable (hX.integrable_zero_of_gamma_ne_top h_fin n.1),
        EReal.coe_le_coe_iff]
      exact le_superadditiveSeqLim hbdd n.2
  · rw [superadditiveSeqLim_def]
    refine csSup_le (Set.nonempty_Ici.image _) ?_
    rintro _ ⟨n, hn, rfl⟩
    exact hX.integral_div_le_gammaReal h_fin hn

/-- **Fekete convergence of expectations (superadditive)**: when `superadditiveGamma μ X ≠ ⊤`,
`(∫ ω, X 0 n ω ∂μ) / n → superadditiveGammaReal μ X` as `n → ∞`. -/
theorem liggett_superadditive_tendsto_integral_div {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ (∫ ω, X 0 n ω ∂μ) / (n : ℝ)) atTop (𝓝 (superadditiveGammaReal μ X)) := by
  rw [superadditiveGammaReal_eq_iSup hX h_fin]
  exact (hX.isSuperadditiveSeq_integral h_fin).tendsto_div_superadditiveSeqLim
    ((superadditiveGamma_ne_top_iff hX).mp h_fin).2

private lemma ereal_neg_ne_top_iff {z : EReal} : -z ≠ ⊤ ↔ z ≠ ⊥ := by
  rw [ne_eq, EReal.neg_eq_top_iff]

private lemma subadditive_guard {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSubadditive μ X) :
    ∀ n : ℕ, 1 ≤ n → posExpectation μ (X 0 n) < ⊤ ∨ negExpectation μ (X 0 n) < ⊤ :=
  fun n _ ↦ Or.inl (hX.posExpectation_zero_lt_top n)

private lemma subadditive_neg_ne_top {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSubadditive μ X) (h_fin : subadditiveGamma μ X ≠ ⊥) :
    superadditiveGamma μ (-X) ≠ ⊤ := by
  rw [superadditiveGamma_neg (subadditive_guard hX), ereal_neg_ne_top_iff]; exact h_fin

private lemma superadditiveGammaReal_neg_eq {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSubadditive μ X) :
    superadditiveGammaReal μ (-X) = -subadditiveGammaReal μ X := by
  rw [superadditiveGammaReal_def, subadditiveGammaReal_def,
    superadditiveGamma_neg (subadditive_guard hX), EReal.toReal_neg_eq]

/-- Characterization of finiteness in the subadditive case: `subadditiveGamma μ X ≠ ⊥` iff every
`X 0 n` is integrable and `{(∫ X 0 n) / n : n ≥ 1}` is bounded below. -/
theorem subadditiveGamma_ne_bot_iff {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSubadditive μ X) :
    subadditiveGamma μ X ≠ ⊥ ↔ (∀ n : ℕ, Integrable (X 0 n) μ) ∧
      BddBelow ((fun n : ℕ ↦ (∫ ω, X 0 n ω ∂μ) / (n : ℝ)) '' Set.Ici 1) := by
  have h := superadditiveGamma_ne_top_iff hX.neg_superadditive
  rw [superadditiveGamma_neg (subadditive_guard hX), ereal_neg_ne_top_iff] at h
  rw [h]
  refine and_congr (forall_congr' fun n ↦ by simp [Pi.neg_apply, integrable_neg_iff]) ?_
  rw [bddAbove_div_Ici_iff, bddBelow_div_Ici_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨-C, fun n hn ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨-c, fun n hn ↦ ?_⟩⟩
  · have hcn := hC n hn
    simp only [Pi.neg_apply, integral_neg] at hcn
    linarith
  · have hcn := hc n hn
    simp only [Pi.neg_apply, integral_neg]
    linarith

/-- When `subadditiveGamma μ X ≠ ⊥`, `subadditiveGammaReal μ X` equals `subadditiveSeqLim` of
expectations `fun n ↦ ∫ ω, X 0 n ω ∂μ`. -/
theorem subadditiveGammaReal_eq_iInf {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSubadditive μ X) (h_fin : subadditiveGamma μ X ≠ ⊥) :
    subadditiveGammaReal μ X = subadditiveSeqLim (fun n ↦ ∫ ω, X 0 n ω ∂μ) := by
  have h := superadditiveGammaReal_eq_iSup hX.neg_superadditive (subadditive_neg_ne_top hX h_fin)
  have h_rhs : superadditiveSeqLim (fun n ↦ ∫ ω, (-X) 0 n ω ∂μ) =
      -subadditiveSeqLim (fun n ↦ ∫ ω, X 0 n ω ∂μ) := by
    have h_fn : (fun n ↦ ∫ ω, (-X) 0 n ω ∂μ) = -(fun n ↦ ∫ ω, X 0 n ω ∂μ) := by
      ext n; simp [Pi.neg_apply, integral_neg]
    rw [h_fn, superadditiveSeqLim_neg]
  rw [superadditiveGammaReal_neg_eq hX, h_rhs, neg_inj] at h
  exact h

/-- **Fekete convergence of expectations (subadditive)**: when `subadditiveGamma μ X ≠ ⊥`,
`(∫ ω, X 0 n ω ∂μ) / n → subadditiveGammaReal μ X` as `n → ∞`. -/
theorem liggett_subadditive_tendsto_integral_div {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}
    (hX : IsLiggettSubadditive μ X) (h_fin : subadditiveGamma μ X ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ (∫ ω, X 0 n ω ∂μ) / (n : ℝ)) atTop (𝓝 (subadditiveGammaReal μ X)) := by
  have ht := (liggett_superadditive_tendsto_integral_div
    hX.neg_superadditive (subadditive_neg_ne_top hX h_fin)).neg
  have h_lhs : -superadditiveGammaReal μ (-X) = subadditiveGammaReal μ X := by
    rw [superadditiveGammaReal_neg_eq hX, neg_neg]
  rw [h_lhs] at ht
  exact ht.congr fun n ↦ by simp [Pi.neg_apply, integral_neg, neg_div]

end AsymptoticSlope

section LowerBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

private lemma tendsto_div_const_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ n / k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b * k, fun _ hn ↦ (Nat.le_div_iff_mul_le hk).mpr hn⟩

private lemma tendsto_natDiv_div_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlow : Tendsto (fun n : ℕ ↦ 1 / (k : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / (k : ℝ))).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have h_mod := Nat.div_add_mod' n k; have h_lt := Nat.mod_lt n hk
    rw [sub_le_iff_le_add, div_le_iff₀ hk_pos]
    have h1 : 1 ≤ (((n / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ)) / (n : ℝ) :=
      (one_le_div hn_pos).mpr (by exact_mod_cast (by omega : n ≤ n / k * k + k))
    linarith [show (((n / k : ℕ) : ℝ) / (n : ℝ) + 1 / (n : ℝ)) * (k : ℝ) =
      (((n / k : ℕ) : ℝ) * (k : ℝ) + (k : ℝ)) / (n : ℝ) by ring]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [div_le_div_iff₀ hn_pos hk_pos, one_mul]; exact_mod_cast Nat.div_mul_le_self n k

private lemma ae_and_L1_negPart_avg [IsProbabilityMeasure μ] (hX : IsLiggettSuperadditive μ X) :
    (∀ᵐ ω ∂μ, Tendsto (fun m : ℕ ↦ (∑ i ∈ range m, max (-X i (i + 1) ω) 0) / (m : ℝ))
      atTop (𝓝 (∫ ω', max (-X 0 1 ω') 0 ∂μ))) ∧
    Tendsto (fun m : ℕ ↦ ∫ ω,
      |(∑ i ∈ range m, max (-X i (i + 1) ω) 0) / (m : ℝ) - ∫ ω', max (-X 0 1 ω') 0 ∂μ| ∂μ)
      atTop (𝓝 0) := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X (n * 1) ((n + 1) * 1) ω
  let g : ℝ → ℝ := fun t ↦ max (-t) 0
  have hg : Measurable g := measurable_id.neg.max measurable_const
  have hZ : IsErgodicProcess (fun n ω ↦ g (Y n ω)) μ :=
    (hX.ergodic_blocks le_rfl).comp_measurable hg
  have hg0_int : Integrable (fun ω ↦ g (Y 0 ω)) μ := by
    simpa [Y, g] using hX.integrable_negPart
  have hg0_eq : ∫ ω', id (g (Y 0 ω')) ∂μ = ∫ ω', max (-X 0 1 ω') 0 ∂μ := by
    simp [Y, g]
  have h_eval (m : ℕ) (ω : Ω) : (m : ℝ)⁻¹ * ∑ i ∈ range m, id (g (Y i ω)) =
      (∑ i ∈ range m, max (-X i (i + 1) ω) 0) / (m : ℝ) := by
    simp [Y, g, div_eq_inv_mul]
  have h_ae := hZ.ae_tendsto_cesaro_integral measurable_id hg0_int
  have h_L1 := hZ.tendsto_l1_cesaro_integral measurable_id hg0_int
  rw [hg0_eq] at h_ae h_L1
  refine ⟨h_ae.mono fun ω hω ↦ hω.congr fun m ↦ h_eval m ω, ?_⟩
  exact h_L1.congr fun m ↦ by congr 1; ext ω; rw [h_eval m ω]

private lemma ae_tendsto_remainder_negPart_zero [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) :
    ∀ᵐ ω ∂μ, ∀ ⦃k : ℕ⦄, 1 ≤ k →
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Ico (n / k * k) n, max (-X i (i + 1) ω) 0) / (n : ℝ))
        atTop (𝓝 0) := by
  filter_upwards [(ae_and_L1_negPart_avg hX).1] with ω hS k hk
  let S : ℕ → ℝ := fun m ↦ ∑ i ∈ range m, max (-X i (i + 1) ω) 0
  have hq_top : Tendsto (fun n : ℕ ↦ n / k * k) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right (n / k) hk) (tendsto_div_const_atTop hk)
  have hq_ratio : Tendsto (fun n : ℕ ↦ ((n / k * k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hmul := (tendsto_natDiv_div_atTop hk).mul_const (k : ℝ)
    rw [one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))] at hmul
    exact hmul.congr fun n ↦ by push_cast; ring
  have h_diff : Tendsto (fun n : ℕ ↦ S n / (n : ℝ) -
      (((n / k * k : ℕ) : ℝ) / (n : ℝ)) * (S (n / k * k) / ((n / k * k : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, sub_self] using hS.sub (hq_ratio.mul (hS.comp hq_top))
  refine h_diff.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  have hq_ne : ((n / k * k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.div_pos hn hk) hk).ne'
  have h_sp : S n - S (n / k * k) = ∑ i ∈ Ico (n / k * k) n, max (-X i (i + 1) ω) 0 := by
    have h_c := sum_Ico_consecutive (fun i ↦ max (-X i (i + 1) ω) 0) (Nat.zero_le _)
      (Nat.div_mul_le_self n k)
    rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at h_c; dsimp only [S]; linarith
  rw [← h_sp, sub_div]; congr 1; field_simp [hq_ne]

private lemma ae_erealIntegral_div_le_liminf [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂μ, erealIntegral μ (X 0 k) / (k : EReal) ≤
      liminf (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop := by
  let Y : ℕ → Ω → ℝ := fun n ω ↦ X (n * k) ((n + 1) * k) ω
  have hY : IsErgodicProcess Y μ := hX.ergodic_blocks hk
  have hY0 : Y 0 = X 0 k := by ext ω; simp [Y]
  have h_rescl : ∀ s : ℕ → ℝ, (fun n : ℕ ↦ ((n / k : ℕ) : ℝ) / (n : ℝ) *
      (s (n / k) / ((n / k : ℕ) : ℝ))) =ᶠ[atTop] fun n ↦ s (n / k) / (n : ℝ) := fun s ↦ by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hnk : ((n / k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hn hk).ne'
    field_simp [hnk]
  by_cases h_int : Integrable (X 0 k) μ
  · have h_ae := hY.ae_tendsto_cesaro_integral measurable_id (hY0.symm ▸ h_int)
    rw [show ∫ ω, id (Y 0 ω) ∂μ = ∫ ω, X 0 k ω ∂μ by simp [hY0]] at h_ae
    filter_upwards [h_ae, hX.ae_superadditiveBlockAvg_le_div,
      ae_tendsto_remainder_negPart_zero hX] with ω hω h_blk h_rem
    have h_sum : Tendsto (fun m ↦ (∑ j ∈ range m, X (j * k) ((j + 1) * k) ω) / (m : ℝ))
        atTop (𝓝 (∫ ω', X 0 k ω' ∂μ)) := by
      simpa only [id_eq, Y, div_eq_inv_mul] using hω
    have h_comp : Tendsto (fun n ↦ (∑ j ∈ range (n / k), X (j * k) ((j + 1) * k) ω) / (n : ℝ))
        atTop (𝓝 ((∫ ω', X 0 k ω' ∂μ) / (k : ℝ))) := by
      have h_mul := (tendsto_natDiv_div_atTop hk).mul (h_sum.comp (tendsto_div_const_atTop hk))
      rw [show (1 / (k : ℝ)) * (∫ ω', X 0 k ω' ∂μ) = (∫ ω', X 0 k ω' ∂μ) / (k : ℝ) by ring]
        at h_mul
      exact h_mul.congr' (h_rescl fun m ↦ ∑ j ∈ range m, X (j * k) ((j + 1) * k) ω)
    have h_ba : Tendsto (fun n ↦ superadditiveBlockAvg (fun a b ↦ X a b ω) k n)
        atTop (𝓝 ((∫ ω', X 0 k ω' ∂μ) / (k : ℝ))) :=
      (show Tendsto (fun n ↦ (∑ j ∈ range (n / k), X (j * k) ((j + 1) * k) ω) / (n : ℝ) -
          (∑ i ∈ Ico (n / k * k) n, max (-X i (i + 1) ω) 0) / (n : ℝ)) atTop
          (𝓝 ((∫ ω', X 0 k ω' ∂μ) / (k : ℝ))) by
        simpa only [sub_zero] using h_comp.sub (h_rem hk)).congr fun n ↦ by
        rw [superadditiveBlockAvg_def, sub_div]
    rw [erealIntegral_div_eq_coe_of_integrable h_int k, ← (EReal.tendsto_coe.mpr h_ba).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.mpr (h_blk k n))
  · have h_pos_top : posExpectation μ (X 0 k) = ⊤ := by
      by_contra h_ne
      exact h_int ((integrable_iff_pos_negExpectation_lt_top
        (hX.measurable (Nat.zero_le k)).aemeasurable).mpr
        ⟨lt_top_iff_ne_top.mpr h_ne, hX.negExpectation_zero_lt_top k⟩)
    let W : ℕ → Ω → ℝ := fun n ω ↦ max (Y n ω) 0
    have hW_lint : ∫⁻ ω, ENNReal.ofReal (W 0 ω) ∂μ = ⊤ := by
      have h_eq : posExpectation μ (X 0 k) = ∫⁻ ω, ENNReal.ofReal (W 0 ω) ∂μ := by
        rw [posExpectation_eq_lintegral_posPart]
        refine lintegral_congr fun ω ↦ ?_
        simp [W, hY0]
      rw [← h_eq, h_pos_top]
    let φ : Ω → ℕ → ℝ := fun ω n ↦ Y n ω
    have hφ : Measurable φ := measurable_pi_iff.mpr fun n ↦
      hX.measurable (Nat.mul_le_mul_right k (Nat.le_succ n))
    have : IsProbabilityMeasure (TauCeti.Probability.pathLaw μ Y) := by
      rw [TauCeti.Probability.pathLaw_def]; infer_instance
    have h_trunc := (hY.ergodic_shift).ae_tendsto_birkhoffAverage_atTop_of_lintegral_eq_top
      (f := fun y : ℕ → ℝ ↦ max (y 0) 0)
      ((measurable_pi_apply 0).max measurable_const).aemeasurable
      (Eventually.of_forall fun _ ↦ le_max_right _ _)
      (by
        rw [TauCeti.Probability.pathLaw_def,
          lintegral_map (f := fun x : ℕ → ℝ ↦ ENNReal.ofReal (max (x 0) 0))
            (ENNReal.measurable_ofReal.comp ((measurable_pi_apply 0).max measurable_const)) hφ]
        exact hW_lint)
    have h_meas_atTop : MeasurableSet
        {y : ℕ → ℝ | Tendsto (fun m ↦ birkhoffAverage ℝ (TauCeti.Probability.shift ℝ)
          (fun z : ℕ → ℝ ↦ max (z 0) 0) m y) atTop atTop} := by
      have h_eq : {y : ℕ → ℝ | Tendsto (fun m ↦ birkhoffAverage ℝ (TauCeti.Probability.shift ℝ)
          (fun z : ℕ → ℝ ↦ max (z 0) 0) m y) atTop atTop} =
          ⋂ B : ℕ, ⋃ N : ℕ, ⋂ m ≥ N, {y : ℕ → ℝ |
            (B : ℝ) ≤ birkhoffAverage ℝ (TauCeti.Probability.shift ℝ)
              (fun z : ℕ → ℝ ↦ max (z 0) 0) m y} := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, tendsto_atTop,
          eventually_atTop]
        refine ⟨fun h B ↦ h B, fun h b ↦ ?_⟩
        obtain ⟨B, hB⟩ := exists_nat_ge b; obtain ⟨N, hN⟩ := h B
        exact ⟨N, fun m hm ↦ hB.trans (hN m hm)⟩
      rw [h_eq]
      exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.biInter (Set.to_countable _) fun m _ ↦ measurableSet_le measurable_const <|
          (Finset.measurable_sum _ fun j _ ↦
            ((measurable_pi_apply 0).max measurable_const).comp
              (TauCeti.Probability.measurable_shift_iterate j)).const_mul _
    have h_pull := (ae_map_iff hφ.aemeasurable h_meas_atTop).mp
      (by simpa only [TauCeti.Probability.pathLaw_def] using h_trunc)
    have h_neg_avg : ∀ᵐ ω ∂μ,
        Tendsto (fun m : ℕ ↦ (∑ j ∈ range m, max (-Y j ω) 0) / (m : ℝ))
          atTop (𝓝 (∫ ω', max (-X 0 k ω') 0 ∂μ)) := by
      have h_neg_erg : IsErgodicProcess (fun n ω ↦ max (-Y n ω) 0) μ :=
        hY.comp_measurable (measurable_id.neg.max measurable_const)
      have h_neg_int : Integrable (fun ω ↦ max (-Y 0 ω) 0) μ := by
        simpa [Y, hY0] using hX.integrable_negPart_zero k
      have h_neg_ae := h_neg_erg.ae_tendsto_cesaro_integral measurable_id h_neg_int
      rw [show ∫ ω', id (max (-Y 0 ω') 0) ∂μ = ∫ ω', max (-X 0 k ω') 0 ∂μ by simp [hY0]] at h_neg_ae
      exact h_neg_ae.mono fun ω hω ↦ hω.congr fun m ↦ by simp [div_eq_inv_mul]
    filter_upwards [h_pull, h_neg_avg, hX.ae_superadditiveBlockAvg_le_div,
      ae_tendsto_remainder_negPart_zero hX] with ω hω_pos hω_neg h_blk h_rem
    have h_pos_sum : Tendsto (fun m ↦ (∑ j ∈ range m, max (Y j ω) 0) / (m : ℝ)) atTop atTop := by
      refine hω_pos.congr fun m ↦ ?_
      simp [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_inv_mul,
        TauCeti.Probability.shift_iterate_apply, φ]
    have h_sum : Tendsto (fun m ↦ (∑ j ∈ range m, X (j * k) ((j + 1) * k) ω) / (m : ℝ))
        atTop atTop := by
      have h_eq : ∀ m, (∑ j ∈ range m, X (j * k) ((j + 1) * k) ω) / (m : ℝ) =
          (∑ j ∈ range m, max (Y j ω) 0) / (m : ℝ) -
            (∑ j ∈ range m, max (-Y j ω) 0) / (m : ℝ) := fun m ↦ by
        rw [← sub_div, ← sum_sub_distrib]
        congr 1; refine sum_congr rfl fun j _ ↦ ?_
        rcases le_total 0 (Y j ω) with hj | hj
        · simp [Y, hj]
        · simp [Y, hj]
      simp_rw [h_eq]
      exact h_pos_sum.atTop_add hω_neg.neg
    have h_comp : Tendsto (fun n ↦ (∑ j ∈ range (n / k), X (j * k) ((j + 1) * k) ω) / (n : ℝ))
        atTop atTop := (Tendsto.pos_mul_atTop (show (0 : ℝ) < 1 / (k : ℝ) by positivity)
      (tendsto_natDiv_div_atTop hk) (h_sum.comp (tendsto_div_const_atTop hk))).congr'
      (h_rescl fun m ↦ ∑ j ∈ range m, X (j * k) ((j + 1) * k) ω)
    have h_ba : Tendsto (fun n ↦ superadditiveBlockAvg (fun a b ↦ X a b ω) k n) atTop atTop :=
      (h_comp.atTop_add (h_rem hk).neg).congr fun n ↦ by
        rw [superadditiveBlockAvg_def, sub_div, sub_eq_add_neg]
    have h_X : Tendsto (fun n ↦ X 0 n ω / (n : ℝ)) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ h_blk k n) h_ba
    rw [(EReal.tendsto_coe_nhds_top_iff.mpr h_X).liminf_eq]
    exact le_top

/-- **Lower bound in Liggett's superadditive ergodic theorem**: almost surely,
`superadditiveGamma μ X ≤ liminf (fun n ↦ ((X 0 n ω / n : ℝ) : EReal)) atTop`. -/
theorem ae_superadditiveGamma_le_liminf [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) :
    ∀ᵐ ω ∂μ, superadditiveGamma μ X ≤
      liminf (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop := by
  filter_upwards [ae_all_iff.mpr fun k : {k : ℕ // 1 ≤ k} ↦
    ae_erealIntegral_div_le_liminf hX k.2] with ω hω
  rw [superadditiveGamma_def]
  exact iSup_le hω

private lemma ae_superadditiveGamma_le_upperGrowthRate [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) :
    ∀ᵐ ω ∂μ, superadditiveGamma μ X ≤ upperGrowthRate (fun n ↦ X 0 n ω) :=
  (ae_superadditiveGamma_le_liminf hX).mono fun ω hω ↦ by
    rw [upperGrowthRate_def]
    have h_eq : (fun k : ℕ ↦ ((X 0 k ω / (k : ℝ) : ℝ) : EReal)) =
        fun k : ℕ ↦ (X 0 k ω : EReal) / (k : EReal) :=
      funext fun k ↦ by rw [EReal.coe_div, EReal.coe_natCast]
    rw [← h_eq]
    exact hω.trans (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))

end LowerBound

section UpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

omit [MeasurableSpace Ω] in
private lemma greedyStepDefect_fun_eq (X : ℕ → ℕ → Ω → ℝ) (M : ℝ) (m : ℕ) :
    (fun ω ↦ greedyStepDefect (fun a b ↦ X a b ω) M m) =
      fun ω ↦ max (-X m (m + 1) ω) 0 + M := funext fun _ ↦ greedyStepDefect_def _ _ _

private lemma integrable_greedyStepDefect [IsFiniteMeasure μ] (hX : IsLiggettSuperadditive μ X)
    (M : ℝ) (m : ℕ) : Integrable (fun ω ↦ greedyStepDefect (fun a b ↦ X a b ω) M m) μ := by
  rw [greedyStepDefect_fun_eq]; exact (hX.integrable_negPart_step m).add (integrable_const M)

private lemma integrable_clampedUpperRate [IsFiniteMeasure μ] (hX : IsLiggettSuperadditive μ X)
    {M : ℝ} (hM : 0 ≤ M) (ε : ℝ) (m : ℕ) :
    Integrable (fun ω ↦ clampedUpperRate M ε (fun k ↦ X m (m + k) ω)) μ :=
  Integrable.of_bound (measurable_clampedUpperRate_process hX.measurable M ε m).aestronglyMeasurable
    (M + |ε|) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_clampedUpperRate_le hM ε _)

private lemma integrable_clampedUpperRate_zero [IsFiniteMeasure μ]
    (hX : IsLiggettSuperadditive μ X) {M : ℝ} (hM : 0 ≤ M) (ε : ℝ) :
    Integrable (fun ω ↦ clampedUpperRate M ε (fun k ↦ X 0 k ω)) μ := by
  simpa only [Nat.zero_add] using integrable_clampedUpperRate hX hM ε 0

private lemma ae_all_clampedUpperRate_eq_zero [IsFiniteMeasure μ]
    (hX : IsLiggettSuperadditive μ X) {M : ℝ} (hM : 0 ≤ M) (ε : ℝ) :
    ∀ᵐ ω ∂μ, ∀ m : ℕ, clampedUpperRate M ε (fun k ↦ X m (m + k) ω) =
        clampedUpperRate M ε (fun k ↦ X 0 k ω) := ae_all_iff.mpr fun m ↦ by
  have h_le : (fun ω ↦ clampedUpperRate M ε (fun k ↦ X m (m + k) ω)) ≤ᵐ[μ]
      (fun ω ↦ clampedUpperRate M ε (fun k ↦ X 0 k ω)) :=
    hX.ae_superadditive.mono fun _ hω ↦ by
      rw [isZeroSuperadditiveArray_iff] at hω
      exact clampedUpperRate_mono hM (upperGrowthRate_shift_le fun k ↦ hω.2 (Nat.le_add_right m k))
  have h0 := integrable_clampedUpperRate_zero hX hM ε
  have hm := integrable_clampedUpperRate hX hM ε m
  have h_id := ((hX.identDistrib_increments_zero m).comp
    (measurable_clampedUpperRate M ε)).integral_eq
  simp only [Function.comp_def] at h_id
  exact ((integral_eq_zero_iff_of_nonneg_ae (h_le.mono fun _ h ↦ sub_nonneg.mpr h)
    (h0.sub hm)).mp (by rw [integral_sub h0 hm, h_id, sub_self])).mono
    fun _ h ↦ (sub_eq_zero.mp h).symm

private lemma integrable_seqGreedyPenalty [IsFiniteMeasure μ] (hX : IsLiggettSuperadditive μ X)
    {M : ℝ} (hM : 0 ≤ M) (ε : ℝ) (N m : ℕ) :
    Integrable (fun ω ↦ seqGreedyPenalty M ε N (fun k ↦ X m (m + k) ω)) μ :=
  ((hX.integrable_negPart_step m).add (integrable_const M)).mono'
    (measurable_seqGreedyPenalty_process hX.measurable M ε N m).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (seqGreedyPenalty_nonneg hM ε N _)]
      exact seqGreedyPenalty_le_add hM ε N _)

private lemma integral_clampedUpperRate_sub_penalty_le [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤)
    {M ε : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (N : ℕ) :
    (∫ ω, clampedUpperRate M ε (fun k ↦ X 0 k ω) ∂μ) -
      (∫ ω, seqGreedyPenalty M ε N (fun k ↦ X 0 k ω) ∂μ) ≤ superadditiveGammaReal μ X := by
  let IZ := ∫ ω, clampedUpperRate M ε (fun k ↦ X 0 k ω) ∂μ
  let IP := ∫ ω, seqGreedyPenalty M ε N (fun k ↦ X 0 k ω) ∂μ
  let ID := ∫ ω, greedyStepDefect (fun a b ↦ X a b ω) M 0 ∂μ
  have h_lim : Tendsto (fun n : ℕ ↦ IZ - IP - (N : ℝ) * ID / (n : ℝ)) atTop (𝓝 (IZ - IP)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := IZ - IP)).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine le_of_tendsto h_lim ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by positivity
  let f₁ : Ω → ℝ := fun ω ↦ (n : ℝ) * clampedUpperRate M ε (fun k ↦ X 0 k ω)
  let f₂ : Ω → ℝ := fun ω ↦ ∑ j ∈ range n, seqGreedyPenalty M ε N (fun k ↦ X j (j + k) ω)
  let f₃ : Ω → ℝ := fun ω ↦ ∑ j ∈ Ico (n - N) n, greedyStepDefect (fun a b ↦ X a b ω) M j
  have hf₁ : Integrable f₁ μ := (integrable_clampedUpperRate_zero hX hM ε).const_mul _
  have hf₂ : Integrable f₂ μ :=
    integrable_finsetSum _ fun j _ ↦ integrable_seqGreedyPenalty hX hM ε N j
  have hf₃ : Integrable f₃ μ := integrable_finsetSum _ fun j _ ↦ integrable_greedyStepDefect hX M j
  have h_int_le := integral_mono_ae ((hf₁.sub hf₂).sub hf₃)
    (hX.integrable_zero_of_gamma_ne_top h_fin n) <| by
    filter_upwards [hX.ae_superadditive, ae_all_clampedUpperRate_eq_zero hX hM ε]
      with ω hω h_eq
    rw [isZeroSuperadditiveArray_iff] at hω
    have h_lb := superadditive_greedy_lower_bound (x := fun a b ↦ X a b ω) hω.1
      hω.2 hM ((clampedUpperRate_le hM ε (fun k ↦ X 0 k ω)).trans (by linarith)) N n
    have h_pen : ∑ j ∈ range n, greedyStepPenalty (fun a b ↦ X a b ω) M
        (clampedUpperRate M ε (fun k ↦ X 0 k ω)) N j = f₂ ω :=
      sum_congr rfl fun j _ ↦ greedyStepPenalty_eq_seqGreedyPenalty (h_eq j)
    change f₁ ω - f₂ ω - f₃ ω ≤ X 0 n ω; dsimp only [f₁, f₃]; linarith
  rw [Pi.sub_def, integral_sub (hf₁.sub hf₂) hf₃, Pi.sub_def, integral_sub hf₁ hf₂] at h_int_le
  have h_f1 : ∫ ω, f₁ ω ∂μ = (n : ℝ) * IZ := integral_const_mul _ _
  have h_f2 : ∫ ω, f₂ ω ∂μ = (n : ℝ) * IP := by
    have h_eq : ∀ j ∈ range n,
        ∫ ω, seqGreedyPenalty M ε N (fun k ↦ X j (j + k) ω) ∂μ = IP := fun j _ ↦
      ((hX.identDistrib_increments_zero j).comp (measurable_seqGreedyPenalty M ε N)).integral_eq
    rw [integral_finsetSum _ fun j _ ↦ integrable_seqGreedyPenalty hX hM ε N j,
      sum_congr rfl h_eq, sum_const, card_range, nsmul_eq_mul]
  have h_f3 : ∫ ω, f₃ ω ∂μ ≤ (N : ℝ) * ID := by
    rw [integral_finsetSum _ fun j _ ↦ integrable_greedyStepDefect hX M j,
      sum_congr rfl fun j _ ↦ show ∫ ω, greedyStepDefect (fun a b ↦ X a b ω) M j ∂μ = ID by
        dsimp only [ID]; rw [greedyStepDefect_fun_eq X M j, greedyStepDefect_fun_eq X M 0]
        exact ((hX.identDistrib_negPart_step j).comp
          (measurable_id.add measurable_const)).integral_eq,
      sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n - (n - N) ≤ N))
      (integral_nonneg fun ω ↦ greedyStepDefect_nonneg _ hM 0)
  have h_div := (div_le_div_iff_of_pos_right hn_pos).mpr
    (by linarith : (n : ℝ) * IZ - (n : ℝ) * IP - (N : ℝ) * ID ≤ ∫ ω, X 0 n ω ∂μ)
  rw [show ((n : ℝ) * IZ - (n : ℝ) * IP - (N : ℝ) * ID) / (n : ℝ) =
      IZ - IP - (N : ℝ) * ID / (n : ℝ) by field_simp [hn_pos.ne']] at h_div
  exact h_div.trans (hX.integral_div_le_gammaReal h_fin hn)

private lemma integral_clampedUpperRate_le [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤)
    {M ε : ℝ} (hM : 0 ≤ M) (hMγ : -M ≤ superadditiveGammaReal μ X) (hε : 0 < ε) :
    ∫ ω, clampedUpperRate M ε (fun k ↦ X 0 k ω) ∂μ ≤ superadditiveGammaReal μ X := by
  have h_ae_zero : ∀ᵐ ω ∂μ,
      Tendsto (fun N : ℕ ↦ seqGreedyPenalty M ε N (fun k ↦ X 0 k ω)) atTop (𝓝 0) := by
    filter_upwards [ae_superadditiveGamma_le_upperGrowthRate hX] with ω hle
    obtain ⟨k₀, hk₀, hgt⟩ := exists_gt_of_coe_neg_le_upperGrowthRate hM hε
      ((EReal.coe_le_coe_iff.mpr hMγ).trans ((coe_superadditiveGammaReal hX h_fin).symm ▸ hle))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with N hN
    exact (seqGreedyPenalty_eq_zero_of_exists_ge ⟨k₀, Finset.mem_Icc.mpr ⟨hk₀, hN⟩, hgt.le⟩).symm
  have h_meas_N : ∀ N, Measurable (fun ω ↦ seqGreedyPenalty M ε N (fun k ↦ X 0 k ω)) := fun N ↦ by
    simpa only [Nat.zero_add] using measurable_seqGreedyPenalty_process hX.measurable M ε N 0
  have h_int_zero : Tendsto (fun N : ℕ ↦ ∫ ω, seqGreedyPenalty M ε N (fun k ↦ X 0 k ω) ∂μ)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ω : Ω, (0 : ℝ) ∂μ by simp]
    exact tendsto_integral_of_dominated_convergence (fun ω ↦ max (-X 0 1 ω) 0 + M)
      (fun N ↦ (h_meas_N N).aestronglyMeasurable) (hX.integrable_negPart.add (integrable_const M))
      (fun N ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (seqGreedyPenalty_nonneg hM ε N _)]
        exact seqGreedyPenalty_le_add hM ε N _) h_ae_zero
  exact le_of_tendsto (by simpa only [sub_zero] using tendsto_const_nhds.sub h_int_zero)
    (Eventually.of_forall fun N ↦ integral_clampedUpperRate_sub_penalty_le hX h_fin hM hε N)

/-- **Upper bound in Liggett's superadditive ergodic theorem**: when `superadditiveGamma μ X ≠ ⊤`,
almost surely `upperGrowthRate (fun n ↦ X 0 n ω) ≤ superadditiveGamma μ X`. -/
theorem ae_upperGrowthRate_le_superadditiveGamma [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) :
    ∀ᵐ ω ∂μ, upperGrowthRate (fun n ↦ X 0 n ω) ≤ superadditiveGamma μ X := by
  let γ := superadditiveGammaReal μ X; let M : ℝ := |γ| + 1
  have hM : 0 ≤ M := by positivity
  have hMγ_neg : -M ≤ γ := by linarith [neg_abs_le γ]
  have hγM_lt : γ < M := by linarith [le_abs_self γ]
  let W : Ω → ℝ := fun ω ↦ clampedUpperRate M 0 (fun k ↦ X 0 k ω)
  have hW_int : Integrable W μ := integrable_clampedUpperRate_zero hX hM 0
  have hW_le : ∫ ω, W ω ∂μ ≤ γ := le_of_forall_pos_le_add fun ε hε ↦ by
    have h_eps := integral_clampedUpperRate_le hX h_fin hM hMγ_neg hε
    rw [show (fun ω ↦ clampedUpperRate M ε (fun k ↦ X 0 k ω)) = fun ω ↦ W ω - ε from
      funext fun _ ↦ clampedUpperRate_sub M ε _,
      integral_sub hW_int (integrable_const ε), integral_const, probReal_univ, one_smul] at h_eps
    linarith
  have h_nn : (0 : Ω → ℝ) ≤ᵐ[μ] fun ω ↦ W ω - γ :=
    (ae_superadditiveGamma_le_upperGrowthRate hX).mono fun _ hle ↦
      sub_nonneg.mpr (le_clampedUpperRate_zero hM hγM_lt.le
        ((coe_superadditiveGammaReal hX h_fin).symm ▸ hle))
  have h_int_eq : ∫ ω, (W ω - γ) ∂μ = 0 := le_antisymm (by
    rw [integral_sub hW_int (integrable_const γ), integral_const, probReal_univ, one_smul]
    linarith) (integral_nonneg_of_ae h_nn)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h_nn
    (hW_int.sub (integrable_const γ))).mp h_int_eq] with ω hω
  rw [← coe_superadditiveGammaReal hX h_fin]
  exact upperGrowthRate_le_of_clampedUpperRate_zero_eq hM hγM_lt (sub_eq_zero.mp hω)

end UpperBound

section MainTheorems

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

/-- **Liggett's Superadditive Ergodic Theorem (extended-real form)**: for any process satisfying
`IsLiggettSuperadditive μ X` on a probability space, `X 0 n / n → superadditiveGamma μ X` almost
surely in `EReal` (covering both finite `γ ∈ ℝ` and `γ = ⊤`). -/
theorem liggett_superadditive_tendsto_ereal [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (superadditiveGamma μ X)) := by
  by_cases h_top : superadditiveGamma μ X = ⊤
  · filter_upwards [ae_superadditiveGamma_le_liminf hX] with ω h_low
    rw [h_top] at h_low ⊢; exact tendsto_of_le_liminf_of_limsup_le h_low le_top
  · filter_upwards [ae_superadditiveGamma_le_liminf hX,
      ae_upperGrowthRate_le_superadditiveGamma hX h_top] with ω h_low h_up
    rw [upperGrowthRate_def] at h_up
    have h_eq : (fun k : ℕ ↦ ((X 0 k ω / (k : ℝ) : ℝ) : EReal)) =
        fun k : ℕ ↦ (X 0 k ω : EReal) / (k : EReal) :=
      funext fun k ↦ by rw [EReal.coe_div, EReal.coe_natCast]
    rw [← h_eq] at h_up
    exact tendsto_of_le_liminf_of_limsup_le h_low h_up

/-- **Liggett's Superadditive Ergodic Theorem (infinite branch `γ = ⊤`)**: when
`superadditiveGamma μ X = ⊤`, `X 0 n / n → +∞` almost surely in `ℝ`. -/
theorem liggett_superadditive_tendsto_atTop [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) (h_top : superadditiveGamma μ X = ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X 0 n ω / (n : ℝ)) atTop atTop :=
  (liggett_superadditive_tendsto_ereal hX).mono fun _ hω ↦
    EReal.tendsto_coe_nhds_top_iff.mp (h_top ▸ hω)

/-- **Liggett's Superadditive Ergodic Theorem (finite almost-sure branch)**: when
`superadditiveGamma μ X ≠ ⊤`, `X 0 n / n → superadditiveGammaReal μ X` almost surely in `ℝ`. -/
theorem liggett_superadditive_tendsto_ae_real [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X 0 n ω / (n : ℝ)) atTop
      (𝓝 (superadditiveGammaReal μ X)) :=
  (liggett_superadditive_tendsto_ereal hX).mono fun _ hω ↦
    EReal.tendsto_coe.mp ((coe_superadditiveGammaReal hX h_fin).symm ▸ hω)

/-- **Liggett's Superadditive Ergodic Theorem ($L^1$ convergence)**: when
`superadditiveGamma μ X ≠ ⊤`, `X 0 n / n → superadditiveGammaReal μ X` in `L^1(μ)`. -/
theorem liggett_superadditive_tendsto_L1 [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) :
    Tendsto (fun n : ℕ ↦ ∫ ω, |X 0 n ω / (n : ℝ) - superadditiveGammaReal μ X| ∂μ)
      atTop (𝓝 0) := by
  let γ := superadditiveGammaReal μ X; let c := ∫ ω, max (-X 0 1 ω) 0 ∂μ
  let Z : ℕ → Ω → ℝ := fun n ω ↦ (∑ i ∈ range n, max (-X i (i + 1) ω) 0) / (n : ℝ)
  let D : ℕ → Ω → ℝ := fun n ω ↦ max (γ + c - (X 0 n ω / (n : ℝ) + Z n ω)) 0
  obtain ⟨hZ_ae, hZ_L1⟩ := ae_and_L1_negPart_avg hX
  have hγc_nn : 0 ≤ γ + c := by
    have h1 : 0 ≤ ∫ ω, (X 0 1 ω + max (-X 0 1 ω) 0) ∂μ :=
      integral_nonneg fun ω ↦ show (0 : ℝ) ≤ X 0 1 ω + max (-X 0 1 ω) 0 by
        linarith [le_max_left (-X 0 1 ω) 0]
    rw [integral_add (hX.integrable_zero_of_gamma_ne_top h_fin 1) hX.integrable_negPart] at h1
    have hle := hX.integral_div_le_gammaReal h_fin le_rfl
    rw [Nat.cast_one, div_one] at hle; linarith
  have hD_lim : Tendsto (fun n : ℕ ↦ ∫ ω, D n ω ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ω : Ω, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ γ + c)
      (fun n ↦ ((measurable_const.sub (((hX.measurable (Nat.zero_le n)).div_const _).add
        ((Finset.measurable_sum _ fun i _ ↦
          (hX.measurable (Nat.le_succ i)).neg.max measurable_const).div_const _))).max
        measurable_const).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ hX.ae_superadditive.mono fun ω hω ↦ by
        rw [isZeroSuperadditiveArray_iff] at hω
        have h_sub := superadditive_sub_sum_negPart_le (x := fun a b ↦ X a b ω) hω.2 0 n
        simp only [hω.1, zero_add, Nat.Ico_zero_eq_range] at h_sub
        have hnn : 0 ≤ X 0 n ω / (n : ℝ) + Z n ω := by
          dsimp only [Z]; rw [← add_div]; exact div_nonneg (by linarith) (Nat.cast_nonneg n)
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith) hγc_nn) ?_
    filter_upwards [liggett_superadditive_tendsto_ae_real hX h_fin, hZ_ae] with ω hY hZ
    simpa only [sub_self, max_self, D, Z, γ, c] using
      ((tendsto_const_nhds (x := γ + c)).sub (hY.add hZ)).max (tendsto_const_nhds (x := (0 : ℝ)))
  have h_upper : Tendsto (fun n : ℕ ↦
      ((∫ ω, X 0 n ω ∂μ) / (n : ℝ) - γ) + 2 * (∫ ω, D n ω ∂μ) +
        ∫ ω, |Z n ω - c| ∂μ) atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero, add_zero, Z, γ, c] using
      (((liggett_superadditive_tendsto_integral_div hX h_fin).sub
        (tendsto_const_nhds (x := γ))).add ((tendsto_const_nhds (x := (2 : ℝ))).mul hD_lim)).add
        hZ_L1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hY_int : Integrable (fun ω ↦ X 0 n ω / (n : ℝ)) μ :=
    (hX.integrable_zero_of_gamma_ne_top h_fin n).div_const _
  have hZ_int : Integrable (Z n) μ :=
    (integrable_finsetSum _ fun i _ ↦ hX.integrable_negPart_step i).div_const _
  have hYZ_int : Integrable (fun ω ↦ X 0 n ω / (n : ℝ) + Z n ω) μ := hY_int.add hZ_int
  have h1_int : Integrable (fun ω ↦ X 0 n ω / (n : ℝ) + Z n ω - (γ + c)) μ :=
    hYZ_int.sub (integrable_const _)
  have h2_int : Integrable (fun ω ↦ 2 * D n ω) μ :=
    (((integrable_const _).sub hYZ_int).sup (integrable_zero _ _ _)).const_mul 2
  have h3_int : Integrable (fun ω ↦ |Z n ω - c|) μ := (hZ_int.sub (integrable_const c)).abs
  have h_mono := integral_mono ((hY_int.sub (integrable_const γ)).abs)
    ((h1_int.add h2_int).add h3_int) fun ω ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply, D]
      let a := X 0 n ω / (n : ℝ) + Z n ω; let b := γ + c
      have h_tr : |X 0 n ω / (n : ℝ) - γ| ≤ |a - b| + |Z n ω - c| := by
        rw [show X 0 n ω / (n : ℝ) - γ = (a - b) - (Z n ω - c) by dsimp only [a, b]; ring]
        exact abs_sub _ _
      have h_id : |a - b| = a - b + 2 * max (b - a) 0 := by
        rcases le_total a b with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
      linarith
  have hZ_mean : ∫ ω, Z n ω ∂μ = c := by
    dsimp only [Z]
    rw [integral_div, integral_finsetSum _ fun i _ ↦ hX.integrable_negPart_step i,
      sum_congr rfl fun i _ ↦ (hX.identDistrib_negPart_step i).integral_eq,
      sum_const, card_range, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  rw [Pi.add_def, integral_add (h1_int.add h2_int) h3_int, Pi.add_def, integral_add h1_int h2_int,
    integral_sub hYZ_int (integrable_const _), integral_add hY_int hZ_int,
    integral_div, hZ_mean, integral_const, probReal_univ, one_smul, integral_const_mul] at h_mono
  simpa only [Pi.sub_apply, add_sub_add_right_eq_sub] using h_mono

/-- **Liggett's Superadditive Ergodic Theorem (complete finite-slope branch)**: when
`superadditiveGamma μ X ≠ ⊤`, `X 0 n / n` converges to `γ = superadditiveGammaReal μ X` almost
surely, in expectation (Fekete limit), and in `L^1(μ)`. -/
theorem liggett_superadditive_tendsto_real [IsProbabilityMeasure μ]
    (hX : IsLiggettSuperadditive μ X) (h_fin : superadditiveGamma μ X ≠ ⊤) :
    let γ := superadditiveGammaReal μ X
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X 0 n ω / (n : ℝ)) atTop (𝓝 γ)) ∧
      Tendsto (fun n : ℕ ↦ (∫ ω, X 0 n ω ∂μ) / (n : ℝ)) atTop (𝓝 γ) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |X 0 n ω / (n : ℝ) - γ| ∂μ) atTop (𝓝 0) :=
  ⟨liggett_superadditive_tendsto_ae_real hX h_fin,
    liggett_superadditive_tendsto_integral_div hX h_fin,
    liggett_superadditive_tendsto_L1 hX h_fin⟩

/-- **Liggett's Subadditive Ergodic Theorem (extended-real form)**: for any process satisfying
`IsLiggettSubadditive μ X` on a probability space, `X 0 n / n → subadditiveGamma μ X` almost
surely in `EReal` (covering both finite `γ ∈ ℝ` and `γ = ⊥`). -/
theorem liggett_subadditive_tendsto_ereal [IsProbabilityMeasure μ]
    (hX : IsLiggettSubadditive μ X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop
      (𝓝 (subadditiveGamma μ X)) := by
  have h := (liggett_superadditive_tendsto_ereal hX.neg_superadditive).mono fun ω hω ↦ hω.neg
  rw [superadditiveGamma_neg (subadditive_guard hX), neg_neg] at h
  exact h.mono fun ω hω ↦ hω.congr fun n ↦ by simp [Pi.neg_apply, neg_div]

/-- **Liggett's Subadditive Ergodic Theorem (infinite branch `γ = ⊥`)**: when
`subadditiveGamma μ X = ⊥`, `X 0 n / n → -∞` almost surely in `ℝ`. -/
theorem liggett_subadditive_tendsto_atBot [IsProbabilityMeasure μ]
    (hX : IsLiggettSubadditive μ X) (h_bot : subadditiveGamma μ X = ⊥) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X 0 n ω / (n : ℝ)) atTop atBot := by
  have h_top : superadditiveGamma μ (-X) = ⊤ := by
    rw [superadditiveGamma_neg (subadditive_guard hX), h_bot, EReal.neg_bot]
  exact (liggett_superadditive_tendsto_atTop hX.neg_superadditive h_top).mono fun ω hω ↦
    (tendsto_neg_atTop_atBot.comp hω).congr fun n ↦ by simp [Pi.neg_apply, neg_div]

/-- **Liggett's Subadditive Ergodic Theorem (finite almost-sure branch)**: when
`subadditiveGamma μ X ≠ ⊥`, `X 0 n / n → subadditiveGammaReal μ X` almost surely in `ℝ`. -/
theorem liggett_subadditive_tendsto_ae_real [IsProbabilityMeasure μ]
    (hX : IsLiggettSubadditive μ X) (h_fin : subadditiveGamma μ X ≠ ⊥) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X 0 n ω / (n : ℝ)) atTop
      (𝓝 (subadditiveGammaReal μ X)) :=
  (liggett_subadditive_tendsto_ereal hX).mono fun _ hω ↦
    EReal.tendsto_coe.mp ((coe_subadditiveGammaReal hX h_fin).symm ▸ hω)

/-- **Liggett's Subadditive Ergodic Theorem ($L^1$ convergence)**: when
`subadditiveGamma μ X ≠ ⊥`, `X 0 n / n → subadditiveGammaReal μ X` in `L^1(μ)`. -/
theorem liggett_subadditive_tendsto_L1 [IsProbabilityMeasure μ]
    (hX : IsLiggettSubadditive μ X) (h_fin : subadditiveGamma μ X ≠ ⊥) :
    Tendsto (fun n : ℕ ↦ ∫ ω, |X 0 n ω / (n : ℝ) - subadditiveGammaReal μ X| ∂μ)
      atTop (𝓝 0) := by
  have hL1 := liggett_superadditive_tendsto_L1 hX.neg_superadditive
    (subadditive_neg_ne_top hX h_fin)
  rw [superadditiveGammaReal_neg_eq hX] at hL1
  refine hL1.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.neg_apply]
  rw [show -X 0 n ω / (n : ℝ) - -subadditiveGammaReal μ X =
      -(X 0 n ω / (n : ℝ) - subadditiveGammaReal μ X) by ring, abs_neg]

/-- **Liggett's Subadditive Ergodic Theorem (complete finite-slope branch)**: when
`subadditiveGamma μ X ≠ ⊥`, `X 0 n / n` converges to `γ = subadditiveGammaReal μ X` almost
surely, in expectation (Fekete limit), and in `L^1(μ)`. -/
theorem liggett_subadditive_tendsto_real [IsProbabilityMeasure μ]
    (hX : IsLiggettSubadditive μ X) (h_fin : subadditiveGamma μ X ≠ ⊥) :
    let γ := subadditiveGammaReal μ X
    (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X 0 n ω / (n : ℝ)) atTop (𝓝 γ)) ∧
      Tendsto (fun n : ℕ ↦ (∫ ω, X 0 n ω ∂μ) / (n : ℝ)) atTop (𝓝 γ) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |X 0 n ω / (n : ℝ) - γ| ∂μ) atTop (𝓝 0) :=
  ⟨liggett_subadditive_tendsto_ae_real hX h_fin,
    liggett_subadditive_tendsto_integral_div hX h_fin,
    liggett_subadditive_tendsto_L1 hX h_fin⟩

end MainTheorems

section NonnegIID

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ}

/-- Convenience constructor for the nonnegative i.i.d.-blocks setting:
`0 ≤ᵐ[μ] X 0 1` discharges `integrable_negPart`, and `iIndepFun` of `k`-blocks combined with
stationary increments yields `IsErgodicProcess` via `isErgodicProcess_of_iIndepFun_identDistrib`. -/
theorem isLiggettSuperadditive_of_nonneg_iid
    (hmeas : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n))
    (hsup : ∀ᵐ ω ∂μ, IsZeroSuperadditiveArray (fun m n ↦ X m n ω))
    (h_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X 0 1 ω)
    (h_indep : ∀ ⦃k : ℕ⦄, 1 ≤ k → iIndepFun (fun n ω ↦ X (n * k) ((n + 1) * k) ω) μ)
    (h_stat : ∀ m : ℕ, IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω)
      (fun ω (k : ℕ) ↦ X (m + 1) (m + k + 1) ω) μ μ) : IsLiggettSuperadditive μ X where
  measurable := hmeas
  ae_superadditive := hsup
  ergodic_blocks {k} hk := by
    have : IsProbabilityMeasure μ := (h_indep hk).isProbabilityMeasure
    refine isErgodicProcess_of_iIndepFun_identDistrib (h_indep hk) fun n ↦ ?_
    have h_id := (identDistrib_increments_zero_of_stat h_stat (n * k)).comp (measurable_pi_apply k)
    change IdentDistrib (X (n * k) ((n + 1) * k)) (X (0 * k) ((0 + 1) * k)) μ μ
    rw [show (n + 1) * k = n * k + k by ring, zero_mul, zero_add, one_mul]
    exact h_id
  stationary_increments := h_stat
  integrable_negPart := (integrable_zero Ω ℝ μ).congr <|
    h_nonneg.mono fun _ hω ↦ (max_eq_right (neg_nonpos.mpr hω)).symm

/-- When `0 ≤ᵐ[μ] X 0 1`, the asymptotic slope `superadditiveGamma μ X` is nonnegative. -/
theorem superadditiveGamma_nonneg_of_nonneg (h_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X 0 1 ω) :
    0 ≤ superadditiveGamma μ X := by
  have h0 : 0 ≤ erealIntegral μ (X 0 1) :=
    erealIntegral_zero (μ := μ) ▸ erealIntegral_mono_ae (by simp) h_nonneg
  calc (0 : EReal) = 0 / (1 : EReal) := by simp
    _ ≤ erealIntegral μ (X 0 1) / ((1 : ℕ) : EReal) := by simpa using h0
    _ ≤ superadditiveGamma μ X := erealIntegral_div_le_superadditiveGamma μ X le_rfl

/-- Bundled nonnegative i.i.d.-block specialization of Liggett's superadditive ergodic theorem. -/
theorem liggett_superadditive_of_nonneg_iid
    (hmeas : ∀ ⦃m n : ℕ⦄, m ≤ n → Measurable (X m n))
    (hsup : ∀ᵐ ω ∂μ, IsZeroSuperadditiveArray (fun m n ↦ X m n ω))
    (h_nonneg : ∀ᵐ ω ∂μ, 0 ≤ X 0 1 ω)
    (h_indep : ∀ ⦃k : ℕ⦄, 1 ≤ k → iIndepFun (fun n ω ↦ X (n * k) ((n + 1) * k) ω) μ)
    (h_stat : ∀ m : ℕ, IdentDistrib (fun ω (k : ℕ) ↦ X m (m + k) ω)
      (fun ω (k : ℕ) ↦ X (m + 1) (m + k + 1) ω) μ μ) :
    0 ≤ superadditiveGamma μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((X 0 n ω / (n : ℝ) : ℝ) : EReal)) atTop
        (𝓝 (superadditiveGamma μ X))) ∧
      (superadditiveGamma μ X ≠ ⊤ →
        let γ := superadditiveGammaReal μ X
        (∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ X 0 n ω / (n : ℝ)) atTop (𝓝 γ)) ∧
          Tendsto (fun n : ℕ ↦ (∫ ω, X 0 n ω ∂μ) / (n : ℝ)) atTop (𝓝 γ) ∧
          Tendsto (fun n : ℕ ↦ ∫ ω, |X 0 n ω / (n : ℝ) - γ| ∂μ) atTop (𝓝 0)) := by
  have : IsProbabilityMeasure μ := (h_indep le_rfl).isProbabilityMeasure
  have hX := isLiggettSuperadditive_of_nonneg_iid hmeas hsup h_nonneg h_indep h_stat
  exact ⟨superadditiveGamma_nonneg_of_nonneg h_nonneg, liggett_superadditive_tendsto_ereal hX,
    fun h_fin ↦ liggett_superadditive_tendsto_real hX h_fin⟩

end NonnegIID

end PaperLib.ProbabilityTheory
