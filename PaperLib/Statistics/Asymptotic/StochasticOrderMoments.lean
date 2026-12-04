/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.UnitInterval
public import PaperLib.Statistics.Asymptotic.StochasticOrder

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Moment Bridges, Bounded Convergence, and Localization for Stochastic Orders

This module complements `PaperLib.Statistics.Asymptotic.StochasticOrder` with
moment-to-stochastic-order bridges (Markov $L^1$ and Chebyshev $L^2$ bounds), a bounded
$L^1$-convergence theorem from $o_{\mathbb{P}}(1)$, equivalence between $o_{\mathbb{P}}(1)$ on a
fixed finite measure space and `MeasureTheory.TendstoInMeasure`, multiplicative closure of
$o_{\mathbb{P}}$, and localization of $O_{\mathbb{P}}$ and $o_{\mathbb{P}}$ onto events holding
with high probability (`ProbabilityTheory.WithHighProbabilityAt`).

All results in this module are proved under standard Lean axioms.

## Main results

- `PaperLib.ProbabilityTheory.IsLittleOInProbabilityAt.mul`: product of two $o_{\mathbb{P}}$
  families.
- `PaperLib.ProbabilityTheory.isBigOInProbabilityAt_of_withHighProbabilityAt`,
  `PaperLib.ProbabilityTheory.isLittleOInProbabilityAt_of_withHighProbabilityAt`: localization of
  $O_{\mathbb{P}}(r)$ and $o_{\mathbb{P}}(r)$ onto measurable high-probability events.
- `PaperLib.ProbabilityTheory.isLittleOInProbabilityAt_one_iff_tendstoInMeasure`: equivalence of
  $o_{\mathbb{P}}(1)$ with `MeasureTheory.TendstoInMeasure` on a fixed finite measure space.
- `PaperLib.ProbabilityTheory.isLittleOInProbabilityAt_of_tendsto_integral_abs`,
  `PaperLib.ProbabilityTheory.isBigOInProbabilityAt_of_bounded_integral_abs`,
  `PaperLib.ProbabilityTheory.isBigOInProbabilityAt_of_bounded_integral_sq`: $L^1$ and $L^2$ Markov
  and Chebyshev moment bridges.
- `PaperLib.ProbabilityTheory.tendsto_integral_abs_of_isLittleOInProbabilityAt_of_bdd`: bounded
  $L^1$ convergence from $o_{\mathbb{P}}(1)$ on probability spaces.
- Strict inclusion $o_{\mathbb{P}}(1) \subsetneq O_{\mathbb{P}}(1)$ on `(unitInterval, volume)`:
  see the separation theorem
`PaperLib.ProbabilityTheory.exists_isBigOInProbabilityAt_not_isLittleOInProbabilityAt_unitInterval`

## References

- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998),
  doi:10.1017/cbo9780511802256, ISBN 978-0-521-78450-4.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer (2021),
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999),
  doi:10.1002/9780470316962, ISBN 0-471-19745-9.

## Tags

stochastic order, convergence in measure, Markov inequality, Chebyshev inequality,
bounded convergence
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

namespace PaperLib.ProbabilityTheory

private theorem tendsto_zero_iff_eventually_le_of_nonneg {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : ∀ k, 0 ≤ f k) :
    Tendsto f l (𝓝 0) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in l, f k ≤ ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    refine (h ε hε).mono fun k hk ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf k)] at hk
    exact hk.le
  · intro h ε hε
    refine (h (ε / 2) (half_pos hε)).mono fun k hk ↦ ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf k)]
    linarith

private theorem mul_measureReal_gt_le_integral_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ)
    {t : ℝ} (ht : 0 < t) :
    t * μ.real {ω | t < f ω} ≤ ∫ ω, f ω ∂μ := by
  have hle : t * μ.real {ω | t ≤ f ω} ≤ ∫ ω, f ω ∂μ := by
    simpa only [measureReal_def] using
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf_nonneg) hf_int t
  have hmono : μ.real {ω | t < f ω} ≤ μ.real {ω | t ≤ f ω} :=
    measureReal_mono (fun _ hω ↦ le_of_lt (show t < f _ from hω))
      (hf_int.measure_ge_lt_top ht).ne
  exact (mul_le_mul_of_nonneg_left hmono ht.le).trans hle

private theorem eventually_measureReal_compl_le_of_withHighProbabilityAt
    {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    {l : Filter ι} {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {E : ∀ k, Set (Ω k)} (hEm : ∀ᶠ k in l, MeasurableSet (E k))
    (hE : WithHighProbabilityAt l μ E) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ k in l, (μ k).real (E k)ᶜ ≤ η :=
  (tendsto_zero_iff_eventually_le_of_nonneg fun _ ↦ measureReal_nonneg).mp
    ((withHighProbabilityAt_iff_compl hEm).mp hE) η hη

private theorem measureReal_gt_abs_le_of_dom_on_event {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsFiniteMeasure ν] {f g : Ω → ℝ} {E : Set Ω} {t a b : ℝ}
    (hdom : ∀ ω ∈ E, |f ω| ≤ |g ω|)
    (hg : ν.real {ω | t < |g ω|} ≤ a) (hE : ν.real Eᶜ ≤ b) :
    ν.real {ω | t < |f ω|} ≤ a + b := by
  have hsub : {ω | t < |f ω|} ⊆ {ω | t < |g ω|} ∪ Eᶜ := fun ω hω ↦ by
    by_cases hmem : ω ∈ E
    · exact Or.inl (lt_of_lt_of_le (show t < |f ω| from hω) (hdom ω hmem))
    · exact Or.inr hmem
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hg hE))

private theorem measureReal_gt_zero_le_of_integral_nonneg_le_zero {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {g f : Ω → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g ν) (hg_le : ∫ ω, g ω ∂ν ≤ 0)
    (hzero : ∀ ω, g ω = 0 → f ω = 0) :
    ν.real {ω | 0 < |f ω|} ≤ ε := by
  have hint0 : ∫ ω, g ω ∂ν = 0 := le_antisymm hg_le (integral_nonneg hg_nonneg)
  have hae0 : g =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nonneg) hg_int).mp hint0
  have hnull : ν {ω | 0 < |f ω|} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae0)
    simp only [mem_ofPred_eq, Pi.zero_apply]
    intro hg0
    have hf0 : |f ω| = 0 := by rw [hzero ω hg0, abs_zero]
    exact (show 0 < |f ω| from hω).ne' hf0
  rw [measureReal_def, hnull, ENNReal.toReal_zero]
  exact hε

/-! ### 1. Product Closure and High-Probability Localization -/

section ProductAndLocalization

variable {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
variable {l : Filter ι} {μ : ∀ k, Measure (Ω k)}
variable {X Y : ∀ k, Ω k → ℝ} {r s : ι → ℝ} {E : ∀ k, Set (Ω k)}

/-- Product of two $o_{\mathbb{P}}$ families: if $X = o_{\mathbb{P}}(r)$ and
$Y = o_{\mathbb{P}}(s)$, then $X Y = o_{\mathbb{P}}(r s)$. -/
theorem IsLittleOInProbabilityAt.mul [∀ k, IsFiniteMeasure (μ k)]
    (hX : IsLittleOInProbabilityAt l μ X r) (hY : IsLittleOInProbabilityAt l μ Y s) :
    IsLittleOInProbabilityAt l μ (fun k ω ↦ X k ω * Y k ω) (fun k ↦ r k * s k) :=
  hX.mul_isBigO hY.isBigOInProbabilityAt

/-- Localization of `ProbabilityTheory.IsBigOInProbabilityAt` to measurable high-probability
events: if $E$ holds with high probability, $Y = O_{\mathbb{P}}(r)$, and eventually
$|X_k(\omega)| \le |Y_k(\omega)|$ for all $\omega \in E_k$, then $X = O_{\mathbb{P}}(r)$. -/
theorem isBigOInProbabilityAt_of_withHighProbabilityAt [∀ k, IsProbabilityMeasure (μ k)]
    (hEm : ∀ᶠ k in l, MeasurableSet (E k))
    (hE : WithHighProbabilityAt l μ E) (hY : IsBigOInProbabilityAt l μ Y r)
    (hXY : ∀ᶠ k in l, ∀ ω ∈ E k, |X k ω| ≤ |Y k ω|) :
    IsBigOInProbabilityAt l μ X r := fun ε hε ↦ by
  have hEsmall := eventually_measureReal_compl_le_of_withHighProbabilityAt hEm hE (half_pos hε)
  obtain ⟨M, hM, htailY⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨M, hM, (hEsmall.and (htailY.and hXY)).mono fun k ⟨hkE, hkY, hdom⟩ ↦ ?_⟩
  exact (measureReal_gt_abs_le_of_dom_on_event hdom hkY hkE).trans_eq (add_halves ε)

/-- Localization of `ProbabilityTheory.IsLittleOInProbabilityAt` to measurable high-probability
events: if $E$ holds with high probability, $Y = o_{\mathbb{P}}(r)$, and eventually
$|X_k(\omega)| \le |Y_k(\omega)|$ for all $\omega \in E_k$, then $X = o_{\mathbb{P}}(r)$. -/
theorem isLittleOInProbabilityAt_of_withHighProbabilityAt [∀ k, IsProbabilityMeasure (μ k)]
    (hEm : ∀ᶠ k in l, MeasurableSet (E k))
    (hE : WithHighProbabilityAt l μ E) (hY : IsLittleOInProbabilityAt l μ Y r)
    (hXY : ∀ᶠ k in l, ∀ ω ∈ E k, |X k ω| ≤ |Y k ω|) :
    IsLittleOInProbabilityAt l μ X r := by
  rw [isLittleOInProbabilityAt_iff]
  intro δ hδ
  rw [tendsto_zero_iff_eventually_le_of_nonneg fun _ ↦ measureReal_nonneg]
  intro ε hε
  have hEsmall := eventually_measureReal_compl_le_of_withHighProbabilityAt hEm hE (half_pos hε)
  have hYsmall : ∀ᶠ k in l, (μ k).real {ω | δ * |r k| < |Y k ω|} ≤ ε / 2 :=
    (tendsto_zero_iff_eventually_le_of_nonneg fun _ ↦ measureReal_nonneg).mp
      ((isLittleOInProbabilityAt_iff.mp hY) δ hδ) (ε / 2) (half_pos hε)
  refine (hEsmall.and (hYsmall.and hXY)).mono fun k ⟨hkE, hkY, hdom⟩ ↦ ?_
  exact (measureReal_gt_abs_le_of_dom_on_event hdom hkY hkE).trans_eq (add_halves ε)

end ProductAndLocalization

/-! ### 2. `TendstoInMeasure`, Moment Bridges, and Bounded $L^1$ Convergence -/

section MomentAndMeasureBridges

/-- On a fixed finite measure space $(\Omega, \mu)$, $X = o_{\mathbb{P}}(1)$ along $l$ is
equivalent to `MeasureTheory.TendstoInMeasure μ X l 0`. -/
theorem isLittleOInProbabilityAt_one_iff_tendstoInMeasure {ι Ω : Type*} [MeasurableSpace Ω]
    {l : Filter ι} {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ} :
    IsLittleOInProbabilityAt l (fun _ ↦ μ) X (fun _ ↦ 1) ↔
      MeasureTheory.TendstoInMeasure μ X l (fun _ ↦ 0) := by
  rw [isLittleOInProbabilityAt_iff, MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  constructor
  · intro h δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) (h (δ / 2) (half_pos hδ))
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hω ⊢
    linarith
  · intro h δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) (h δ hδ)
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hω ⊢
    exact hω.le

/-- Markov $L^1$-to-$o_{\mathbb{P}}(1)$ bridge: if eventually $X_k$ is $\mu_k$-integrable and
$\int |X_k|\,\mathrm{d}\mu_k \to 0$ along $l$, then $X = o_{\mathbb{P}}(1)$ along $l$. -/
theorem isLittleOInProbabilityAt_of_tendsto_integral_abs {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {l : Filter ι} {μ : ∀ k, Measure (Ω k)} {X : ∀ k, Ω k → ℝ}
    (hInt : ∀ᶠ k in l, Integrable (X k) (μ k))
    (hL1 : Tendsto (fun k ↦ ∫ ω, |X k ω| ∂(μ k)) l (𝓝 0)) :
    IsLittleOInProbabilityAt l μ X (fun _ ↦ 1) := by
  rw [isLittleOInProbabilityAt_iff]
  intro δ hδ
  rw [tendsto_zero_iff_eventually_le_of_nonneg fun _ ↦ measureReal_nonneg]
  intro ε hε
  have hsmall := (tendsto_zero_iff_eventually_le_of_nonneg fun k ↦
    integral_nonneg fun _ ↦ abs_nonneg _).mp hL1 (δ * ε) (mul_pos hδ hε)
  refine (hInt.and hsmall).mono fun k ⟨hkInt, hkL1⟩ ↦ ?_
  have hmarkov : δ * (μ k).real {ω | δ < |X k ω|} ≤ ∫ ω, |X k ω| ∂(μ k) :=
    mul_measureReal_gt_le_integral_of_nonneg (fun _ ↦ abs_nonneg _) hkInt.abs hδ
  have hmul : δ * (μ k).real {ω | δ * |(1 : ℝ)| < |X k ω|} ≤ δ * ε := by
    simpa only [abs_one, mul_one] using hmarkov.trans hkL1
  exact le_of_mul_le_mul_left hmul hδ

/-- Markov $L^1$-to-$O_{\mathbb{P}}(r)$ bridge: if eventually $X_k$ is $\mu_k$-integrable and
$\int |X_k|\,\mathrm{d}\mu_k \le C |r_k|$, then $X = O_{\mathbb{P}}(r)$ along $l$. -/
theorem isBigOInProbabilityAt_of_bounded_integral_abs {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {l : Filter ι} {μ : ∀ k, Measure (Ω k)} {X : ∀ k, Ω k → ℝ}
    {r : ι → ℝ} {C : ℝ}
    (hInt : ∀ᶠ k in l, Integrable (X k) (μ k))
    (hL1 : ∀ᶠ k in l, ∫ ω, |X k ω| ∂(μ k) ≤ C * |r k|) :
    IsBigOInProbabilityAt l μ X r := fun ε hε ↦ by
  let C' : ℝ := max C 0
  let M : ℝ := C' / ε + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, (hInt.and hL1).mono fun k ⟨hkInt, hkL1⟩ ↦ ?_⟩
  rcases eq_or_ne (r k) 0 with hr0 | hr_ne
  · simpa only [hr0, abs_zero, mul_zero] using
      measureReal_gt_zero_le_of_integral_nonneg_le_zero hε.le (fun _ ↦ abs_nonneg _)
        hkInt.abs (by simpa [hr0] using hkL1) (fun _ ↦ abs_eq_zero.mp)
  · have hr_pos : 0 < |r k| := abs_pos.mpr hr_ne
    have ht_pos : 0 < M * |r k| := mul_pos hM_pos hr_pos
    have hmarkov :=
      mul_measureReal_gt_le_integral_of_nonneg (fun _ ↦ abs_nonneg _) hkInt.abs ht_pos
    have hC_le : C * |r k| ≤ (M * |r k|) * ε := by
      have h1 : C * |r k| ≤ C' * |r k| := mul_le_mul_of_nonneg_right (le_max_left C 0) hr_pos.le
      have h2 : C' ≤ M * ε := by
        dsimp only [M]
        rw [add_mul, div_mul_cancel₀ _ hε.ne']
        linarith
      calc C * |r k| ≤ C' * |r k| := h1
        _ ≤ (M * ε) * |r k| := mul_le_mul_of_nonneg_right h2 hr_pos.le
        _ = (M * |r k|) * ε := by ring
    exact le_of_mul_le_mul_left (hmarkov.trans (hkL1.trans hC_le)) ht_pos

/-- Markov/Chebyshev $L^2$-to-$O_{\mathbb{P}}(r)$ bridge: if eventually $X_k^2$ is
$\mu_k$-integrable and $\int X_k^2\,\mathrm{d}\mu_k \le C r_k^2$, then $X = O_{\mathbb{P}}(r)$
along $l$. -/
theorem isBigOInProbabilityAt_of_bounded_integral_sq {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {l : Filter ι} {μ : ∀ k, Measure (Ω k)} {X : ∀ k, Ω k → ℝ}
    {r : ι → ℝ} {C : ℝ}
    (hInt : ∀ᶠ k in l, Integrable (fun ω ↦ (X k ω) ^ 2) (μ k))
    (hL2 : ∀ᶠ k in l, ∫ ω, (X k ω) ^ 2 ∂(μ k) ≤ C * (r k) ^ 2) :
    IsBigOInProbabilityAt l μ X r := fun ε hε ↦ by
  let C' : ℝ := max C 0
  let M : ℝ := Real.sqrt (C' / ε) + 1
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, (hInt.and hL2).mono fun k ⟨hkInt, hkL2⟩ ↦ ?_⟩
  rcases eq_or_ne (r k) 0 with hr0 | hr_ne
  · simpa only [hr0, abs_zero, mul_zero] using
      measureReal_gt_zero_le_of_integral_nonneg_le_zero hε.le (fun _ ↦ sq_nonneg _)
        hkInt (by simpa [hr0] using hkL2) (fun _ ↦ sq_eq_zero_iff.mp)
  · have hsq_pos : 0 < (r k) ^ 2 := sq_pos_of_ne_zero hr_ne
    have ht_pos : 0 < M ^ 2 * (r k) ^ 2 := mul_pos (sq_pos_of_pos hM_pos) hsq_pos
    have hset : {ω | M * |r k| < |X k ω|} = {ω | M ^ 2 * (r k) ^ 2 < (X k ω) ^ 2} := by
      ext ω
      simp only [mem_ofPred_eq]
      rw [← sq_abs (X k ω), ← sq_abs (r k), ← mul_pow]
      exact (sq_lt_sq₀ (mul_nonneg hM_pos.le (abs_nonneg _)) (abs_nonneg _)).symm
    rw [hset]
    have hmarkov :=
      mul_measureReal_gt_le_integral_of_nonneg (fun _ ↦ sq_nonneg _) hkInt ht_pos
    have hC_le : C * (r k) ^ 2 ≤ (M ^ 2 * (r k) ^ 2) * ε := by
      have h1 : C * (r k) ^ 2 ≤ C' * (r k) ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) hsq_pos.le
      have hsqM : C' / ε ≤ M ^ 2 := by
        have hle : Real.sqrt (C' / ε) ≤ M := by dsimp only [M]; linarith
        calc C' / ε = (Real.sqrt (C' / ε)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ M ^ 2 := by gcongr
      have h2 : C' ≤ M ^ 2 * ε := (div_le_iff₀ hε).mp hsqM
      calc C * (r k) ^ 2 ≤ C' * (r k) ^ 2 := h1
        _ ≤ (M ^ 2 * ε) * (r k) ^ 2 := mul_le_mul_of_nonneg_right h2 hsq_pos.le
        _ = (M ^ 2 * (r k) ^ 2) * ε := by ring
    exact le_of_mul_le_mul_left (hmarkov.trans (hkL2.trans hC_le)) ht_pos

/-- Bounded $L^1$ convergence from $o_{\mathbb{P}}(1)$: if $\mu_k$ are probability measures,
eventually $X_k$ is $\mu_k$-integrable and $|X_k| \le C$ almost everywhere, and
$X = o_{\mathbb{P}}(1)$ along $l$, then $\int |X_k|\,\mathrm{d}\mu_k \to 0$ along $l$. -/
theorem tendsto_integral_abs_of_isLittleOInProbabilityAt_of_bdd {ι : Type*} {Ω : ι → Type*}
    [∀ k, MeasurableSpace (Ω k)] {l : Filter ι} {μ : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (μ k)] {X : ∀ k, Ω k → ℝ} {C : ℝ}
    (hInt : ∀ᶠ k in l, Integrable (X k) (μ k))
    (hBdd : ∀ᶠ k in l, ∀ᵐ ω ∂(μ k), |X k ω| ≤ C)
    (ho : IsLittleOInProbabilityAt l μ X (fun _ ↦ 1)) :
    Tendsto (fun k ↦ ∫ ω, |X k ω| ∂(μ k)) l (𝓝 0) := by
  rw [tendsto_zero_iff_eventually_le_of_nonneg fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _]
  intro ε hε
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hδ : 0 < ε / 2 := half_pos hε
  have hη : 0 < ε / (2 * C') := div_pos hε (by positivity)
  have htail : ∀ᶠ k in l, (μ k).real {ω | ε / 2 * |(1 : ℝ)| < |X k ω|} ≤ ε / (2 * C') :=
    (tendsto_zero_iff_eventually_le_of_nonneg fun _ ↦ measureReal_nonneg).mp
      ((isLittleOInProbabilityAt_iff.mp ho) (ε / 2) hδ) (ε / (2 * C')) hη
  refine (hInt.and (hBdd.and htail)).mono fun k ⟨hkInt, hkBdd, _⟩ ↦ ?_
  let f : Ω k → ℝ := hkInt.aestronglyMeasurable.mk (X k)
  have hXf : X k =ᵐ[μ k] f := hkInt.aestronglyMeasurable.ae_eq_mk
  have hf_meas : Measurable f := hkInt.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf_int : Integrable (fun ω ↦ |f ω|) (μ k) := (hkInt.congr hXf).abs
  let A : Set (Ω k) := {ω | ε / 2 < |f ω|}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hf_meas)
  have hA_eq : (μ k).real A = (μ k).real {ω | ε / 2 * |(1 : ℝ)| < |X k ω|} := by
    have hae_set : (A : Set (Ω k)) =ᵐ[μ k] {ω | ε / 2 * |(1 : ℝ)| < |X k ω|} := by
      filter_upwards [hXf] with ω hω
      simp only [A, mem_ofPred_eq, abs_one, mul_one, hω]
    rw [measureReal_def, measureReal_def, measure_congr hae_set]
  have hdom : ∀ᵐ ω ∂(μ k), |f ω| ≤ ε / 2 + A.indicator (fun _ ↦ C') ω := by
    filter_upwards [hXf, hkBdd] with ω hω hle
    have hfle : |f ω| ≤ C' := by
      rw [← hω]
      exact hle.trans (le_max_left C 1)
    by_cases hmem : ω ∈ A
    · rw [Set.indicator_of_mem hmem]
      linarith
    · rw [Set.indicator_of_notMem hmem, add_zero]
      exact not_lt.mp hmem
  have hrhs_int : Integrable (fun ω ↦ ε / 2 + A.indicator (fun _ ↦ C') ω) (μ k) :=
    (integrable_const (ε / 2)).add ((integrable_const C').indicator hA_meas)
  have hint_eq : ∫ ω, |X k ω| ∂(μ k) = ∫ ω, |f ω| ∂(μ k) :=
    integral_congr_ae (hXf.mono fun _ hω ↦ congrArg abs hω)
  rw [hint_eq]
  calc ∫ ω, |f ω| ∂(μ k)
      ≤ ∫ ω, (ε / 2 + A.indicator (fun _ ↦ C') ω) ∂(μ k) :=
        integral_mono_ae hf_int hrhs_int hdom
    _ = (∫ _, ε / 2 ∂(μ k)) + ∫ ω, A.indicator (fun _ ↦ C') ω ∂(μ k) :=
        integral_add (integrable_const _) ((integrable_const _).indicator hA_meas)
    _ = ε / 2 + (μ k).real A * C' := by
        rw [integral_const, probReal_univ, one_smul, integral_indicator_const C' hA_meas,
          smul_eq_mul]
    _ ≤ ε / 2 + (ε / (2 * C')) * C' := by
        rw [hA_eq]
        gcongr
    _ = ε := by
        field_simp [hC'_pos.ne']
        ring

end MomentAndMeasureBridges

/-! ### 3. Separation and Non-Vacuity on `(unitInterval, volume)` -/

section UnitIntervalExamples

/-- Strict inclusion $o_{\mathbb{P}}(1) \subsetneq O_{\mathbb{P}}(1)$ on
`(unitInterval, volume)`: the constant process $X_n \equiv 1$ satisfies $O_{\mathbb{P}}(1)$
but not $o_{\mathbb{P}}(1)$. -/
theorem exists_isBigOInProbabilityAt_not_isLittleOInProbabilityAt_unitInterval :
    ∃ X : ℕ → I → ℝ,
      IsBigOInProbabilityAt atTop (fun _ ↦ (volume : Measure I)) X (fun _ ↦ 1) ∧
        ¬ IsLittleOInProbabilityAt atTop (fun _ ↦ (volume : Measure I)) X (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ 1, ?_, ?_⟩
  · exact isBigOInProbabilityAt_of_eventually_le (C := 1)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ by norm_num)
  · intro ho
    have htend := (isLittleOInProbabilityAt_iff.mp ho) (1 / 2) (by norm_num)
    have hconst : (fun _ : ℕ ↦ (volume : Measure I).real
        {_ω : I | (1 / 2 : ℝ) * |(1 : ℝ)| < |(1 : ℝ)|}) = fun _ ↦ (1 : ℝ) := by
      funext _
      have huniv : {_ω : I | (1 / 2 : ℝ) * |(1 : ℝ)| < |(1 : ℝ)|} = Set.univ := by
        ext; norm_num
      rw [huniv, probReal_univ]
    rw [hconst] at htend
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at h10

private theorem exists_isLittleOInProbabilityAt_unitInterval_witness :
    ∃ X : ℕ → I → ℝ,
      (∀ n ω, 0 < X n ω) ∧
        IsLittleOInProbabilityAt atTop (fun _ ↦ (volume : Measure I)) X (fun _ ↦ 1) := by
  refine ⟨fun n _ ↦ 1 / ((n : ℝ) + 1), fun n _ ↦ by positivity, ?_⟩
  refine isLittleOInProbabilityAt_of_tendsto_integral_abs
    (Eventually.of_forall fun n ↦ integrable_const _) ?_
  have heq : (fun n : ℕ ↦ ∫ _ : I, |1 / ((n : ℝ) + 1)| ∂(volume : Measure I)) =
      fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    funext n
    rw [abs_of_pos (by positivity), integral_const, probReal_univ, one_smul]
  rw [heq]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end UnitIntervalExamples

end PaperLib.ProbabilityTheory
