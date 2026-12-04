module

public import PaperLib.Dynamics.Ergodic.MaximalLargeDeviations.TransferOperator

import PaperLib.Dynamics.Ergodic.MaximalLargeDeviations.RioInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Maximal Large Deviations for Polynomially Mixing Systems

Proves the maximal large deviation moment and tail-probability inequalities of Melbourne (2009)
for measure-preserving systems $(X, \mathcal{B}, \mu, f)$ with transfer operator $P$.

## Main definitions

- `PaperLib.Dynamics.forwardSum`, `PaperLib.Dynamics.backwardMaxSum`,
  `PaperLib.Dynamics.tailMaxNormalized`, `PaperLib.Dynamics.tailMaxBirkhoff`.

## Main results

- `PaperLib.Dynamics.forwardSum_moment_le`, `PaperLib.Dynamics.forwardSum_div_moment_le`,
  `PaperLib.Dynamics.forwardSum_div_moment_eLpNorm_le`,
  `PaperLib.Dynamics.backwardMaxSum_div_moment_le`,
  `PaperLib.Dynamics.backwardMaxSum_div_moment_eLpNorm_le`,
  `PaperLib.Dynamics.tailMaxBirkhoff_moment_eLpNorm_le`,
  `PaperLib.Dynamics.tailMaxBirkhoff_measure_eLpNorm_le`,
  `PaperLib.Dynamics.tailMaxBirkhoff_measure_of_l1_le`.

## References

- V. Baladi, *Positive Transfer Operators and Decay of Correlations*, World Scientific, 2000.
- I. Melbourne, *Large deviations for nonuniformly hyperbolic systems*, Trans. Amer. Math. Soc.
  **361** (2009), 1735–1752, doi:10.1090/s0002-9947-08-04520-0.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory PaperLib.ProbabilityTheory
open scoped ENNReal Topology

namespace PaperLib.Dynamics

section Definitions

variable {X : Type*}

/-- Forward Birkhoff partial sum $\sum_{i = a}^{b} \varphi(f^i(x))$ along the $f$-orbit of $x$. -/
def forwardSum (f : X → X) (φ : X → ℝ) (a b : ℕ) (x : X) : ℝ :=
  ∑ i ∈ Finset.Icc a b, φ (f^[i] x)

/-- Definitional formula for `PaperLib.Dynamics.forwardSum`. -/
lemma forwardSum_def (f : X → X) (φ : X → ℝ) (a b : ℕ) (x : X) :
    forwardSum f φ a b x = ∑ i ∈ Finset.Icc a b, φ (f^[i] x) := by rfl

@[simp]
lemma forwardSum_of_lt (f : X → X) (φ : X → ℝ) {a b : ℕ} (h : b < a) (x : X) :
    forwardSum f φ a b x = 0 := by simp [forwardSum, Finset.Icc_eq_empty (not_le.mpr h)]

@[simp]
lemma forwardSum_self (f : X → X) (φ : X → ℝ) (a : ℕ) (x : X) :
    forwardSum f φ a a x = φ (f^[a] x) := by simp [forwardSum]

lemma forwardSum_one_eq_birkhoffSum_comp (f : X → X) (φ : X → ℝ) (n : ℕ) (x : X) :
    forwardSum f φ 1 n x = birkhoffSum f φ n (f x) := by
  rw [forwardSum, birkhoffSum]
  refine Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by
      rw [Finset.mem_range] at hk; omega⟩, by omega⟩)
    fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hi.1]

lemma forwardSum_div_eq_birkhoffAverage_comp (f : X → X) (φ : X → ℝ) (n : ℕ) (x : X) :
    forwardSum f φ 1 n x / n = birkhoffAverage ℝ f φ n (f x) := by
  rw [forwardSum_one_eq_birkhoffSum_comp, birkhoffAverage, smul_eq_mul, inv_mul_eq_div]

lemma forwardSum_shift (f : X → X) (φ : X → ℝ) (a b k : ℕ) (x : X) :
    forwardSum f φ (a + k) (b + k) x = forwardSum f φ a b (f^[k] x) := by
  simp only [forwardSum]
  refine Finset.sum_bij (fun i _ ↦ i - k)
    (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨j + k, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_Icc] at hj; omega, by
      rw [Finset.mem_Icc] at hj; omega⟩, by omega⟩)
    fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [← Function.iterate_add_apply f (i - k) k x, Nat.sub_add_cancel (by omega)]

lemma forwardSum_split (f : X → X) (φ : X → ℝ) {a m b : ℕ} (ham : a ≤ m) (hmb : m ≤ b) (x : X) :
    forwardSum f φ a b x = forwardSum f φ a m x + forwardSum f φ (m + 1) b x := by
  simp only [forwardSum]
  rw [show Finset.Icc a b = Finset.Icc a m ∪ Finset.Icc (m + 1) b by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1 h2; omega)]

/-- Finite backward-tail maximal sum
$\max_{1 \le n \le N} |\sum_{i=n}^N \varphi(f^i(x))|$ for $N \ge 1$ (and $0$ when $N = 0$). -/
noncomputable def backwardMaxSum (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  if hN : 1 ≤ N then
    (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ fun n ↦ |forwardSum f φ n N x|
  else 0

/-- Definitional formula for `PaperLib.Dynamics.backwardMaxSum`. -/
lemma backwardMaxSum_def (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    backwardMaxSum f φ N x =
      if hN : 1 ≤ N then
        (Finset.Icc 1 N).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ fun n ↦ |forwardSum f φ n N x|
      else 0 := by rfl

@[simp]
lemma backwardMaxSum_zero (f : X → X) (φ : X → ℝ) (x : X) :
    backwardMaxSum f φ 0 x = 0 := by simp [backwardMaxSum]

lemma backwardMaxSum_nonneg (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    0 ≤ backwardMaxSum f φ N x := by
  rw [backwardMaxSum]; split_ifs with hN
  · exact (abs_nonneg _).trans (Finset.le_sup' (fun n ↦ |forwardSum f φ n N x|)
      (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
  · exact le_rfl

lemma abs_forwardSum_le_backwardMaxSum (f : X → X) (φ : X → ℝ) {n N : ℕ}
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (x : X) : |forwardSum f φ n N x| ≤ backwardMaxSum f φ N x := by
  rw [backwardMaxSum]; split_ifs with hN
  · exact Finset.le_sup' (fun k ↦ |forwardSum f φ k N x|) (Finset.mem_Icc.mpr ⟨hn1, hnN⟩)
  · exact absurd (hn1.trans hnN) hN

lemma backwardMaxSum_le_iff {f : X → X} {φ : X → ℝ} {N : ℕ} (hN : 1 ≤ N) {x : X} {C : ℝ} :
    backwardMaxSum f φ N x ≤ C ↔ ∀ n ∈ Finset.Icc 1 N, |forwardSum f φ n N x| ≤ C := by
  rw [backwardMaxSum]; split_ifs
  exact Finset.sup'_le_iff ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ (fun n ↦ |forwardSum f φ n N x|)

/-- Tail maximal normalized forward Birkhoff average
$\sup_{n \ge N} \frac{1}{n}\left|\sum_{i=1}^n \varphi(f^i(x))\right|$. -/
noncomputable def tailMaxNormalized (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  ⨆ n : {n : ℕ // N ≤ n}, |forwardSum f φ 1 n.1 x| / n.1

/-- Definitional formula for `PaperLib.Dynamics.tailMaxNormalized`. -/
lemma tailMaxNormalized_def (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    tailMaxNormalized f φ N x =
      ⨆ n : {n : ℕ // N ≤ n}, |forwardSum f φ 1 n.1 x| / n.1 := by rfl

/-- Tail maximal Birkhoff average $\sup_{n \ge N} |A_n \varphi(x)|$. -/
noncomputable def tailMaxBirkhoff (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  ⨆ n : {n : ℕ // N ≤ n}, |birkhoffAverage ℝ f φ n.1 x|

/-- Definitional formula for `PaperLib.Dynamics.tailMaxBirkhoff`. -/
lemma tailMaxBirkhoff_def (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    tailMaxBirkhoff f φ N x = ⨆ n : {n : ℕ // N ≤ n}, |birkhoffAverage ℝ f φ n.1 x| := by rfl

lemma tailMaxNormalized_eq_tailMaxBirkhoff_comp (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    tailMaxNormalized f φ N x = tailMaxBirkhoff f φ N (f x) := by
  simp only [tailMaxNormalized, tailMaxBirkhoff]; congr 1; funext n
  rw [show (n.1 : ℝ) = |(n.1 : ℝ)| from (abs_of_nonneg (Nat.cast_nonneg _)).symm, ← abs_div,
    forwardSum_div_eq_birkhoffAverage_comp]

lemma tailMaxBirkhoff_nonneg (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    0 ≤ tailMaxBirkhoff f φ N x := by
  by_cases h : BddAbove (Set.range fun n : {n : ℕ // N ≤ n} ↦ |birkhoffAverage ℝ f φ n.1 x|)
  · exact (abs_nonneg _).trans (le_ciSup h ⟨N, le_rfl⟩)
  · rw [tailMaxBirkhoff, iSup, Real.sSup_of_not_bddAbove h]

lemma tailMaxNormalized_nonneg (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    0 ≤ tailMaxNormalized f φ N x :=
  (tailMaxNormalized_eq_tailMaxBirkhoff_comp f φ N x).symm ▸ tailMaxBirkhoff_nonneg f φ N (f x)

end Definitions

section Helpers

private lemma integral_comp_measurePreserving {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} (hmp : MeasurePreserving f μ μ) {g : X → ℝ} (hg : AEStronglyMeasurable g μ) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂μ := by
  rw [← integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg), hmp.map_eq]

private lemma abs_sum_le_mul_of_le {ι : Type*} (s : Finset ι) (g : ι → ℝ) {M : ℝ}
    (hg : ∀ i ∈ s, |g i| ≤ M) : |∑ i ∈ s, g i| ≤ (s.card : ℝ) * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans <|
    (Finset.sum_le_sum hg).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])

private noncomputable def boundedRep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ) (M_φ : ℝ) (x : X) : ℝ :=
  max (-M_φ) (min M_φ (hφ.mk φ x))

private lemma measurable_boundedRep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ) (M_φ : ℝ) : Measurable (boundedRep hφ M_φ) :=
  measurable_const.max (measurable_const.min hφ.stronglyMeasurable_mk.measurable)

private lemma abs_boundedRep_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ) (x : X) :
    |boundedRep hφ M_φ x| ≤ M_φ :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma ae_eq_boundedRep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) :
    φ =ᵐ[μ] boundedRep hφ M_φ := by
  filter_upwards [hφ.ae_eq_mk, hM_φ] with x hmk hx
  rcases abs_le.mp (by simpa [hmk] using hx : |hφ.mk φ x| ≤ M_φ) with ⟨hlo, hhi⟩
  simp only [boundedRep, min_eq_right hhi, max_eq_right hlo, hmk]

private lemma ae_eq_boundedRep_iterate {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ)
    {M_φ : ℝ} (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) :
    ∀ᵐ x ∂μ, ∀ n : ℕ, φ (f^[n] x) = boundedRep hφ M_φ (f^[n] x) :=
  ae_all_iff.mpr fun n ↦
    (hmp.iterate n).quasiMeasurePreserving.ae_eq_comp (ae_eq_boundedRep hφ hM_φ)

private lemma ae_abs_le_toReal_eLpNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℝ} (hφ : MemLp φ ∞ μ) : ∀ᵐ x ∂μ, |φ x| ≤ (eLpNorm φ ∞ μ).toReal := by
  filter_upwards [ae_le_lpNorm_exponent_top hφ] with x hx
  simpa only [Real.norm_eq_abs, ← toReal_eLpNorm] using hx

private lemma memLp_top_pow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg : MemLp g ∞ μ) (k : ℕ) : MemLp (fun x ↦ g x ^ k) ∞ μ :=
  memLp_top_of_bound (hg.aestronglyMeasurable.pow k) ((eLpNorm g ∞ μ).toReal ^ k)
    (by filter_upwards [ae_le_lpNorm_exponent_top hg] with x hx
        rw [← toReal_eLpNorm] at hx; rw [Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) hx k)

private lemma aestronglyMeasurable_forwardSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) (a b : ℕ) : AEStronglyMeasurable (forwardSum f φ a b) μ :=
  Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    hφ.comp_quasiMeasurePreserving (hmp.iterate i).quasiMeasurePreserving

private lemma memLp_forwardSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ)
    (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) (a b : ℕ) (q : ℝ≥0∞) : MemLp (forwardSum f φ a b) q μ := by
  refine (memLp_top_of_bound (aestronglyMeasurable_forwardSum hmp hφ a b)
    (((Finset.Icc a b).card : ℝ) * M_φ) ?_).mono_exponent le_top
  filter_upwards [ae_eq_boundedRep_iterate hmp hφ hM_φ] with x hx
  rw [Real.norm_eq_abs, forwardSum_def]
  exact abs_sum_le_mul_of_le _ _ fun i _ ↦ by
    rw [hx i]; exact abs_boundedRep_le hφ hM_φ0 (f^[i] x)

private lemma aestronglyMeasurable_backwardMaxSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) (N : ℕ) : AEStronglyMeasurable (backwardMaxSum f φ N) μ := by
  classical
  by_cases hN : 1 ≤ N
  · have h_eq : backwardMaxSum f φ N = fun x ↦ (Finset.Icc 1 N).sup'
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩ (fun n ↦ |forwardSum f φ n N x|) := by
      ext x; rw [backwardMaxSum_def]; split_ifs; rfl
    have hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty),
        AEStronglyMeasurable (fun x ↦ s.sup' hs (fun n ↦ |forwardSum f φ n N x|)) μ := by
      intro s hs; induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simpa [Real.norm_eq_abs] using (aestronglyMeasurable_forwardSum hmp hφ a N).norm
      | cons a s ha hs' ih =>
        have h' : (fun x ↦ (Finset.cons a s ha).sup' ⟨a, Finset.mem_cons_self a s⟩
              (fun n ↦ |forwardSum f φ n N x|)) =
            fun x ↦ max |forwardSum f φ a N x| (s.sup' hs' (fun n ↦ |forwardSum f φ n N x|)) := by
          ext x; simp [Finset.cons_eq_insert, Finset.sup'_insert hs']
        have ha_sm : AEStronglyMeasurable (fun x ↦ |forwardSum f φ a N x|) μ := by
          simpa [Real.norm_eq_abs] using (aestronglyMeasurable_forwardSum hmp hφ a N).norm
        exact h' ▸ ha_sm.sup ih
    exact h_eq ▸ hsup _ _
  · exact (funext fun x ↦ by rw [backwardMaxSum_def]; split_ifs; rfl :
      backwardMaxSum f φ N = 0) ▸ aestronglyMeasurable_zero

private lemma memLp_backwardMaxSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ)
    (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) (N : ℕ) (q : ℝ≥0∞) : MemLp (backwardMaxSum f φ N) q μ := by
  refine (memLp_top_of_bound (aestronglyMeasurable_backwardMaxSum hmp hφ N) ((N : ℝ) * M_φ)
    ?_).mono_exponent le_top
  filter_upwards [ae_eq_boundedRep_iterate hmp hφ hM_φ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (backwardMaxSum_nonneg f φ N x)]
  by_cases hN : 1 ≤ N
  · rw [backwardMaxSum_le_iff hN]; intro n hn; rw [Finset.mem_Icc] at hn; rw [forwardSum_def]
    refine (abs_sum_le_mul_of_le _ _ fun i _ ↦ by
      rw [hx i]; exact abs_boundedRep_le hφ hM_φ0 (f^[i] x)).trans ?_
    gcongr; rw [Nat.card_Icc]; omega
  · rw [backwardMaxSum_def]; split_ifs; positivity

private lemma aestronglyMeasurable_tailMaxBirkhoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) (N : ℕ) :
    AEStronglyMeasurable (tailMaxBirkhoff f φ N) μ := by
  refine (AEMeasurable.iSup fun n ↦ ?_).aestronglyMeasurable
  have hsum : AEStronglyMeasurable (birkhoffSum f φ n.1) μ := Finset.aestronglyMeasurable_fun_sum
    _ fun k _ ↦ hφ.comp_quasiMeasurePreserving (hmp.iterate k).quasiMeasurePreserving
  have havg : (fun x ↦ |birkhoffAverage ℝ f φ n.1 x|) =
      fun x ↦ ‖((n.1 : ℝ)⁻¹ • birkhoffSum f φ n.1) x‖ := by
    ext x; simp [birkhoffAverage, Real.norm_eq_abs]
  exact (havg ▸ (hsum.const_smul ((n.1 : ℝ)⁻¹)).norm).aemeasurable

private lemma memLp_tailMaxBirkhoff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ)
    (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) (N : ℕ) (q : ℝ≥0∞) :
    MemLp (tailMaxBirkhoff f φ N) q μ := by
  refine (memLp_top_of_bound (aestronglyMeasurable_tailMaxBirkhoff hmp hφ N) M_φ ?_).mono_exponent
    le_top
  filter_upwards [ae_eq_boundedRep_iterate hmp hφ hM_φ] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (tailMaxBirkhoff_nonneg f φ N x), tailMaxBirkhoff_def]
  refine ciSup_le fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n.1 with hn0 | hn_pos
  · simp [hn0, hM_φ0]
  · rw [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div, abs_div,
      show |(n.1 : ℝ)| = (n.1 : ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
      div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    exact (abs_sum_le_mul_of_le _ _ fun k _ ↦ by
      rw [hx k]; exact abs_boundedRep_le hφ hM_φ0 (f^[k] x)).trans_eq (by simp [mul_comm])

private lemma memLp_tailMaxNormalized {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ)
    (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) (N : ℕ) (q : ℝ≥0∞) :
    MemLp (tailMaxNormalized f φ N) q μ :=
  (funext fun x ↦ tailMaxNormalized_eq_tailMaxBirkhoff_comp f φ N x :
    tailMaxNormalized f φ N = (tailMaxBirkhoff f φ N) ∘ f) ▸
    (memLp_tailMaxBirkhoff hmp hφ hM_φ0 hM_φ N q).comp_measurePreserving hmp

private lemma toReal_eLpNorm_nat_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : ℕ} (hq : 1 ≤ q) {u : X → ℝ} (hu : AEStronglyMeasurable u μ) :
    (eLpNorm u q μ).toReal = (∫ x, |u x| ^ q ∂μ) ^ ((1 : ℝ) / q) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal
    (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top q) hu]
  simp [Real.norm_eq_abs, Real.rpow_natCast]

private lemma integral_sum_abs_pow_rpow_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : ℕ} (hq : 1 ≤ q) (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, MemLp (g i) q μ) :
    (∫ x, |∑ i ∈ s, g i x| ^ q ∂μ) ^ ((1 : ℝ) / q) ≤
      ∑ i ∈ s, (∫ x, |g i x| ^ q ∂μ) ^ ((1 : ℝ) / q) := by
  have hsum_mem : MemLp (∑ i ∈ s, g i) q μ :=
    Finset.sum_induction g (fun f ↦ MemLp f q μ) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero hg
  have hreal : (eLpNorm (∑ i ∈ s, g i) q μ).toReal ≤ ∑ i ∈ s, (eLpNorm (g i) q μ).toReal := by
    rw [← ENNReal.toReal_sum fun i hi ↦ (hg i hi).eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i hi ↦ (hg i hi).eLpNorm_ne_top)
      (eLpNorm_sum_le (Nat.one_le_cast.mpr hq))
  rw [toReal_eLpNorm_nat_eq hq hsum_mem.aestronglyMeasurable] at hreal
  rw [show ∫ x, |∑ i ∈ s, g i x| ^ q ∂μ = ∫ x, |(∑ i ∈ s, g i) x| ^ q ∂μ from
    integral_congr_ae (.of_forall fun x ↦ by simp [Finset.sum_apply])]
  exact hreal.trans_eq (Finset.sum_congr rfl fun i hi ↦
    toReal_eLpNorm_nat_eq hq (hg i hi).aestronglyMeasurable)

private lemma integral_add_abs_pow_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {q : ℕ} (hq : 1 ≤ q) {u v : X → ℝ} (hu : MemLp u q μ) (hv : MemLp v q μ) :
    (∫ x, |u x + v x| ^ q ∂μ) ^ ((1 : ℝ) / q) ≤
      (∫ x, |u x| ^ q ∂μ) ^ ((1 : ℝ) / q) + (∫ x, |v x| ^ q ∂μ) ^ ((1 : ℝ) / q) := by
  simpa [Fin.sum_univ_two] using integral_sum_abs_pow_rpow_le hq Finset.univ
    (g := fun i : Fin 2 ↦ if i = 0 then u else v) fun i _ ↦ match i with | 0 => hu | 1 => hv

private lemma condExp_finset_sum_ae {X ι : Type*} {m₀ : MeasurableSpace X} {μ : Measure X}
    (s : Finset ι) {g : ι → X → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) (m : MeasurableSpace X) :
    μ[∑ i ∈ s, g i | m] =ᵐ[μ] ∑ i ∈ s, μ[g i | m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condExp_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs_int : Integrable (∑ i ∈ s, g i) μ := Finset.sum_induction g (fun f ↦ Integrable f μ)
      (fun _ _ h₁ h₂ ↦ h₁.add h₂) (integrable_zero _ _ _)
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    exact (condExp_add (hg a (Finset.mem_insert_self a s)) hs_int m).trans
      (.add .rfl (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private lemma measure_ge_le_ofReal_integral_pow_div {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : X → ℝ} {q : ℕ} (hq : 1 ≤ q) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_mem : MemLp u q μ) {ε B : ℝ} (hε : 0 < ε) (hB : ∫ x, u x ^ q ∂μ ≤ B) :
    μ {x | ε ≤ u x} ≤ ENNReal.ofReal (B / ε ^ q) := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hset : {x | ε ≤ u x} = {x | ENNReal.ofReal ε ≤ ‖u x‖ₑ} := by
    ext x; simp only [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (hu_nonneg x), ENNReal.ofReal_le_ofReal_iff (hu_nonneg x)]
  have hcheb := meas_ge_le_mul_pow_eLpNorm_eNorm μ hq0 (ENNReal.natCast_ne_top q) (f := u)
    (ε := ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε).ne' fun htop ↦
      absurd htop ENNReal.ofReal_ne_top
  rw [← hset, ENNReal.toReal_natCast] at hcheb
  have heLp_pow : (eLpNorm u q μ) ^ (q : ℝ) = ENNReal.ofReal (∫ x, u x ^ q ∂μ) := by
    have htoReal : (eLpNorm u q μ).toReal ^ (q : ℝ) = ∫ x, u x ^ q ∂μ := by
      rw [toReal_eLpNorm_nat_eq hq hu_mem.aestronglyMeasurable,
        ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hq_pos.ne', Real.rpow_one]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [abs_of_nonneg (hu_nonneg x)])
    rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hq_pos.le hu_mem.eLpNorm_ne_top),
      ← ENNReal.toReal_rpow, htoReal]
  have hinv_pow : (ENNReal.ofReal ε)⁻¹ ^ (q : ℝ) = ENNReal.ofReal ((ε ^ q)⁻¹) := by
    rw [← ENNReal.ofReal_inv_of_pos hε, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hε.le), inv_pow]
  rw [heLp_pow, hinv_pow, ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hε.le q))] at hcheb
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_eq_mul_inv, mul_comm B]
  exact mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr (pow_nonneg hε.le q))

end Helpers

section ForwardLargeDeviations

private lemma forwardSum_rio_term_bound {X : Type*} [m₀ : MeasurableSpace X] {f : X → X}
    {μ : Measure X} [IsProbabilityMeasure μ] (hmp : MeasurePreserving f μ μ)
    {P : (X → ℝ) → (X → ℝ)} (hP : IsTransferOperator f μ P) {φ : X → ℝ} (hφ : MemLp φ ∞ μ)
    {M_φ C_φ : ℝ} (hM_φ0 : 0 ≤ M_φ) (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) (hC_φ : 0 ≤ C_φ)
    {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβp : β < p)
    (hdecay : ∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β))
    {N : ℕ} {n j : ℕ} (hn : n ∈ Finset.Icc 1 N) (hj : j ∈ Finset.Icc 1 n) :
    let φ' := boundedRep hφ.aestronglyMeasurable M_φ
    let ℱ : ℕ → MeasurableSpace X := fun k ↦ m₀.comap (f^[k])
    let Y : ℕ → X → ℝ := fun k x ↦ φ' (f^[k] x)
    let K : ℝ := max M_φ (C_φ ^ ((1 : ℝ) / p))
    (∫ x, |Y n x * μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n] x| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤
      (2 / (1 - β / p)) * M_φ * K * (n : ℝ) ^ (1 - β / p) := by
  intro φ' ℱ Y K
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hα0 : 0 < β / p := div_pos hβ0 hp_pos
  have hα1 : β / p < 1 := (div_lt_one hp_pos).mpr hβp
  have hφ'_meas : Measurable φ' := measurable_boundedRep hφ.aestronglyMeasurable M_φ
  have hφ'_eq : φ =ᵐ[μ] φ' := ae_eq_boundedRep hφ.aestronglyMeasurable hM_φ
  have hY_mem : ∀ k, MemLp (Y k) ∞ μ := fun k ↦ memLp_top_of_bound
    (hφ'_meas.comp (hmp.measurable.iterate k)).aestronglyMeasurable M_φ
    (Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_boundedRep_le hφ.aestronglyMeasurable hM_φ0 _)
  have hφ'_int : Integrable φ' μ := (hY_mem 0).integrable le_top
  have hn' := Finset.mem_Icc.mp hn; have hj' := Finset.mem_Icc.mp hj
  have hce_sum : μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n] =ᵐ[μ]
      fun x ↦ ∑ i ∈ Finset.Icc j n, P^[n - i] φ (f^[n] x) := by
    have h1 := condExp_finset_sum_ae (Finset.Icc j n)
      (fun i _ ↦ (hY_mem i).integrable le_top) (ℱ n)
    have h2_all : ∀ᵐ x ∂μ, ∀ i ∈ Finset.Icc j n, μ[Y i | ℱ n] x = P^[n - i] φ (f^[n] x) := by
      rw [ae_all_iff]; intro i; by_cases hi : i ∈ Finset.Icc j n
      · have hi' := Finset.mem_Icc.mp hi
        exact ((hP.iterate_comp_ae_eq_condExp hmp
          ((hmp.iterate i).integrable_comp_of_integrable hφ'_int) n).symm.trans
          ((hmp.iterate n).quasiMeasurePreserving.ae_eq_comp
            ((hP.iterate_comp_ae_eq hmp hφ'_int hi'.2).trans
              ((hP.iterate hmp (n - i)).ae_eq_of_ae_eq hφ'_int hφ'_eq.symm)))).mono
          fun x hx _ ↦ hx
      · exact Eventually.of_forall fun _ h ↦ absurd h hi
    filter_upwards [h1, h2_all] with x hx1 hx2
    rw [hx1, Finset.sum_apply]; exact Finset.sum_congr rfl fun i hi ↦ hx2 i hi
  have hprod_le : ∫ x, |Y n x * μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n] x| ^ p ∂μ ≤
      M_φ ^ p * ∫ x, |∑ i ∈ Finset.Icc j n, P^[n - i] φ (f^[n] x)| ^ p ∂μ := by
    rw [← integral_const_mul]
    have hsum_mem : MemLp (fun x ↦ ∑ i ∈ Finset.Icc j n, P^[n - i] φ (f^[n] x)) p μ :=
      (Finset.sum_induction (fun i x ↦ P^[n - i] φ (f^[n] x)) (fun g ↦ MemLp g p μ)
        (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun i _ ↦
          (hP.memLp_iterate hmp hφ (n - i)).comp_measurePreserving (hmp.iterate n)).ae_eq
        (.of_forall fun x ↦ by rw [Finset.sum_apply])
    have hce_p : MemLp (μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n]) p μ :=
      (Finset.sum_induction Y (fun g ↦ MemLp g p μ) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero
        fun i _ ↦ (hY_mem i).mono_exponent le_top).condExp (Nat.one_le_cast.mpr hp)
    have hce_pow : Integrable (fun x ↦ |μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n] x| ^ p) μ := by
      simpa [Real.norm_eq_abs] using hce_p.integrable_norm_pow (by omega)
    have hprod_sm :
        AEStronglyMeasurable (fun x ↦ |Y n x * μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n] x| ^ p) μ := by
      have h1 :
          AEStronglyMeasurable (fun x ↦ |Y n x * μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n] x|) μ := by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using
          ((hY_mem n).aestronglyMeasurable.mul hce_p.aestronglyMeasurable).norm
      exact h1.pow p
    have hprod_int : Integrable (fun x ↦ |Y n x * μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n] x| ^ p) μ :=
      (hce_pow.const_mul (M_φ ^ p)).mono' hprod_sm (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) p), abs_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
          (abs_boundedRep_le hφ.aestronglyMeasurable hM_φ0 _) p) (pow_nonneg (abs_nonneg _) p))
    refine integral_mono_ae hprod_int
      (by simpa [Real.norm_eq_abs] using (hsum_mem.integrable_norm_pow (by omega)).const_mul _)
      (hce_sum.mono fun x hx ↦ by
        dsimp only; rw [hx, abs_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
          (abs_boundedRep_le hφ.aestronglyMeasurable hM_φ0 _) p) (pow_nonneg (abs_nonneg _) p))
  have hpow_le :
      (∫ x, |Y n x * μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n] x| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤
        M_φ * (∫ x, |∑ i ∈ Finset.Icc j n, P^[n - i] φ (f^[n] x)| ^ p ∂μ) ^ ((1 : ℝ) / p) := by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hprod_le
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ by positivity),
      ← Real.rpow_natCast M_φ p, ← Real.rpow_mul hM_φ0, mul_one_div_cancel hp_pos.ne',
      Real.rpow_one]
  have htri :
      (∫ x, |∑ i ∈ Finset.Icc j n, P^[n - i] φ (f^[n] x)| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤
        ∑ i ∈ Finset.Icc j n, (∫ x, |P^[n - i] φ x| ^ p ∂μ) ^ ((1 : ℝ) / p) :=
    (integral_sum_abs_pow_rpow_le hp (Finset.Icc j n)
      (g := fun i x ↦ P^[n - i] φ (f^[n] x)) fun i _ ↦
        (hP.memLp_iterate hmp hφ (n - i)).comp_measurePreserving (hmp.iterate n)).trans_eq
      (Finset.sum_congr rfl fun i _ ↦ congr_arg (· ^ ((1 : ℝ) / p))
        (integral_comp_measurePreserving (hmp.iterate n) (by
          simpa [Real.norm_eq_abs] using
            (hP.memLp_iterate hmp hφ (n - i) (p := p)).aestronglyMeasurable.norm.pow p)))
  have hsum_terms :
      ∑ i ∈ Finset.Icc j n, (∫ x, |P^[n - i] φ x| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤
        K * (1 + ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-(β / p))) := by
    have hsplit : Finset.Icc j n = insert n (Finset.Ico j n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, Function.iterate_zero_apply]
    have hφ_int_p : Integrable (fun x ↦ |φ x| ^ p) μ := by
      simpa [Real.norm_eq_abs] using (hφ.mono_exponent le_top).integrable_norm_pow
        (by omega : p ≠ 0)
    have hint0 : ∫ x, |φ x| ^ p ∂μ ≤ M_φ ^ p := (integral_mono_ae hφ_int_p
      (integrable_const (M_φ ^ p))
      (hM_φ.mono fun x hx ↦ pow_le_pow_left₀ (abs_nonneg _) hx p)).trans_eq (by simp)
    have h0 : (∫ x, |φ x| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤ K :=
      ((Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint0 (by positivity)).trans_eq
        (by rw [← Real.rpow_natCast M_φ p, ← Real.rpow_mul hM_φ0, mul_one_div_cancel hp_pos.ne',
          Real.rpow_one])).trans (le_max_left _ _)
    have hbij : ∑ i ∈ Finset.Ico j n, (∫ x, |P^[n - i] φ x| ^ p ∂μ) ^ ((1 : ℝ) / p) =
        ∑ k ∈ (Finset.Ico j n).image (fun i ↦ n - i),
          (∫ x, |P^[k] φ x| ^ p ∂μ) ^ ((1 : ℝ) / p) := by
      rw [Finset.sum_image]; intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.coe_Ico, Set.mem_Ico] at hi₁ hi₂; dsimp only at heq; omega
    have hIco : ∑ i ∈ Finset.Ico j n, (∫ x, |P^[n - i] φ x| ^ p ∂μ) ^ ((1 : ℝ) / p) ≤
        K * ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-(β / p)) := by
      rw [hbij]; refine (Finset.sum_le_sum_of_subset_of_nonneg
          (s := (Finset.Ico j n).image (fun i ↦ n - i)) (t := Finset.Ico 1 n) (fun k hk ↦ ?_)
          fun _ _ _ ↦ by positivity).trans ?_
      · rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        rw [Finset.mem_Ico] at hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_; rw [Finset.mem_Ico] at hk
        refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) (hdecay k hk.1)
          (by positivity)).trans ?_
        rw [Real.mul_rpow hC_φ (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ← Real.rpow_mul (Nat.cast_nonneg _), show (-β) * ((1 : ℝ) / p) = -(β / p) by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith [add_le_add h0 hIco]
  have hK0 : 0 ≤ K := le_trans hM_φ0 (le_max_left _ _)
  calc (∫ x, |Y n x * μ[∑ i ∈ Finset.Icc j n, Y i | ℱ n] x| ^ p ∂μ) ^ ((1 : ℝ) / p)
      ≤ M_φ * (K * (1 + ∑ k ∈ Finset.Ico 1 n, (k : ℝ) ^ (-(β / p)))) :=
        hpow_le.trans (mul_le_mul_of_nonneg_left (htri.trans hsum_terms) hM_φ0)
    _ ≤ M_φ * (K * ((2 / (1 - β / p)) * (n : ℝ) ^ (1 - β / p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sum_rpow_neg_le hα0 hα1 hn'.1) hK0) hM_φ0
    _ = (2 / (1 - β / p)) * M_φ * K * (n : ℝ) ^ (1 - β / p) := by ring

/-- Sharp forward $L^{2p}$ large-deviation moment bound (unnormalized): if $f$ preserves a
probability measure $\mu$ with transfer operator $P$, $|\varphi| \le M_\varphi$ $\mu$-a.e., and
$\int |P^n \varphi|^p\,d\mu \le C_\varphi n^{-\beta}$ for $n \ge 1$ with $1 \le p$ and
$\beta \in (0, p)$, then
$$\int \left|\sum_{i=1}^N \varphi(f^i(x))\right|^{2p}\,d\mu(x) \le
  C \max\{M_\varphi^p, C_\varphi\} M_\varphi^p N^{2p - \beta}.$$ -/
theorem forwardSum_moment_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {M_φ C_φ : ℝ}, 0 ≤ M_φ → (∀ᵐ x ∂μ, |φ x| ≤ M_φ) → 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ N ≥ 1,
        ∫ x, |forwardSum f φ 1 N x| ^ (2 * p) ∂μ ≤
          C * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (2 * (p : ℝ) - β) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have h1α : 0 < 1 - β / p := sub_pos.mpr ((div_lt_one hp_pos).mpr hβp)
  have h2p_sub_one : (1 : ℝ) ≤ 2 * (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  refine ⟨(8 * (p : ℝ) * (2 * (p : ℝ) - 1) / (1 - β / p)) ^ p, by positivity, ?_⟩
  intro X m₀ f μ _ hmp P hP φ hφ M_φ C_φ hM_φ0 hM_φ hC_φ hdecay N _hN
  let φ' := boundedRep hφ.aestronglyMeasurable M_φ
  have hφ'_meas : Measurable φ' := measurable_boundedRep hφ.aestronglyMeasurable M_φ
  let ℱ : ℕ → MeasurableSpace X := fun n ↦ m₀.comap (f^[n])
  have hℱ_le : ∀ n, ℱ n ≤ m₀ := fun n ↦ (hmp.measurable.iterate n).comap_le
  have hℱ_anti : Antitone ℱ := fun n₁ n₂ hn ↦ by
    have hcomp : f^[n₂] = f^[n₂ - n₁] ∘ f^[n₁] := by
      rw [← Function.iterate_add, Nat.sub_add_cancel hn]
    simp only [ℱ]; rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hmp.measurable.iterate (n₂ - n₁)).comap_le
  let Y : ℕ → X → ℝ := fun n x ↦ φ' (f^[n] x)
  have hY_meas : ∀ n ∈ Finset.Icc 1 N, StronglyMeasurable[ℱ n] (Y n) := fun n _ ↦
    (hφ'_meas.comp (comap_measurable (f^[n]))).stronglyMeasurable
  have hY_mem : ∀ n ∈ Finset.Icc 1 N, MemLp (Y n) ((2 * p : ℕ) : ℝ≥0∞) μ := fun n hn ↦
    (memLp_top_of_bound ((hY_meas n hn).mono (hℱ_le n)).aestronglyMeasurable M_φ
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_boundedRep_le hφ.aestronglyMeasurable hM_φ0 _))
      |>.mono_exponent le_top
  let K : ℝ := max M_φ (C_φ ^ ((1 : ℝ) / p))
  let b : ℕ → ℝ := fun n ↦ (2 / (1 - β / p)) * M_φ * K * (n : ℝ) ^ (1 - β / p)
  have hb_nonneg : ∀ n ∈ Finset.Icc 1 N, 0 ≤ b n := fun n _ ↦ by
    dsimp [b]; have : 0 ≤ K := le_trans hM_φ0 (le_max_left _ _); positivity
  have hrio := rio_moment_inequality_antitone hℱ_le hℱ_anti hp hY_meas hY_mem
    hb_nonneg fun n hn j hj ↦
      forwardSum_rio_term_bound hmp hP hφ hM_φ0 hM_φ hC_φ hp hβ0 hβp hdecay hn hj
  have hsum_eq : ∫ x, |forwardSum f φ 1 N x| ^ (2 * p) ∂μ =
      ∫ x, |∑ i ∈ Finset.Icc 1 N, Y i x| ^ (2 * p) ∂μ := integral_congr_ae (by
    filter_upwards [ae_eq_boundedRep_iterate hmp hφ.aestronglyMeasurable hM_φ] with x hx
    simp only [forwardSum_def, Y]; rw [Finset.sum_congr rfl fun i _ ↦ hx i])
  have hb_sum : ∑ n ∈ Finset.Icc 1 N, b n ≤
      (2 / (1 - β / p)) * M_φ * K * (N : ℝ) ^ (2 - β / p) := by
    dsimp [b]; rw [← Finset.mul_sum,
      show (N : ℝ) ^ (2 - β / p) = (N : ℝ) ^ (1 - β / p + 1) by ring_nf]
    exact mul_le_mul_of_nonneg_left (sum_rpow_pos_le h1α.le N) (by positivity)
  have hKp : K ^ p = max (M_φ ^ p) C_φ := by
    have hCp : (C_φ ^ ((1 : ℝ) / p)) ^ p = C_φ := by
      rw [← Real.rpow_natCast _ p, ← Real.rpow_mul hC_φ,
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    dsimp [K]; rcases le_total M_φ (C_φ ^ ((1 : ℝ) / p)) with hle | hge
    · rw [max_eq_right hle, hCp]
      exact (max_eq_right ((pow_le_pow_left₀ hM_φ0 hle p).trans_eq hCp)).symm
    · rw [max_eq_left hge]
      exact (max_eq_left (hCp ▸ pow_le_pow_left₀ (Real.rpow_nonneg hC_φ _) hge p)).symm
  have hNp_eq : ((N : ℝ) ^ (2 - β / p)) ^ p = (N : ℝ) ^ (2 * (p : ℝ) - β) := by
    rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (Nat.cast_nonneg N)]
    congr 1; field_simp [hp_pos.ne']
  rw [hsum_eq]; refine hrio.trans ?_
  calc (4 * (p : ℝ) * (2 * (p : ℝ) - 1)) ^ p * (∑ n ∈ Finset.Icc 1 N, b n) ^ p
      ≤ (4 * (p : ℝ) * (2 * (p : ℝ) - 1)) ^ p *
          ((2 / (1 - β / p)) * M_φ * K * (N : ℝ) ^ (2 - β / p)) ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (Finset.sum_nonneg fun n hn ↦ hb_nonneg n hn) hb_sum p) (by positivity)
    _ = ((4 * (p : ℝ) * (2 * (p : ℝ) - 1)) * (2 / (1 - β / p))) ^ p *
          K ^ p * M_φ ^ p * ((N : ℝ) ^ (2 - β / p)) ^ p := by simp only [mul_pow]; ring
    _ = (8 * (p : ℝ) * (2 * (p : ℝ) - 1) / (1 - β / p)) ^ p * max (M_φ ^ p) C_φ * M_φ ^ p *
          (N : ℝ) ^ (2 * (p : ℝ) - β) := by
        rw [show (4 * (p : ℝ) * (2 * (p : ℝ) - 1)) * (2 / (1 - β / p)) =
              8 * (p : ℝ) * (2 * (p : ℝ) - 1) / (1 - β / p) by ring, hKp, hNp_eq]

/-- Sharp forward $L^{2p}$ large-deviation moment bound (normalized by $N$). -/
theorem forwardSum_div_moment_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {M_φ C_φ : ℝ}, 0 ≤ M_φ → (∀ᵐ x ∂μ, |φ x| ≤ M_φ) → 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ N ≥ 1,
        ∫ x, (|forwardSum f φ 1 N x| / N) ^ (2 * p) ∂μ ≤
          C * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (-β) := by
  obtain ⟨C, hC0, hC⟩ := forwardSum_moment_le hp hβ0 hβp
  refine ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {M_φ} {C_φ}
      hM_φ0 hM_φ hC_φ hdecay N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h_eq : ∫ x, (|forwardSum f φ 1 N x| / N) ^ (2 * p) ∂μ =
      ((N : ℝ) ^ (2 * p))⁻¹ * ∫ x, |forwardSum f φ 1 N x| ^ (2 * p) ∂μ := by
    simp_rw [div_pow, div_eq_mul_inv, mul_comm _ (((N : ℝ) ^ (2 * p))⁻¹), integral_const_mul]
  calc ∫ x, (|forwardSum f φ 1 N x| / N) ^ (2 * p) ∂μ
      ≤ ((N : ℝ) ^ (2 * p))⁻¹ *
          (C * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (2 * (p : ℝ) - β)) :=
        h_eq ▸ mul_le_mul_of_nonneg_left (hC hmp hP hφ hM_φ0 hM_φ hC_φ hdecay N hN) (by positivity)
    _ = C * max (M_φ ^ p) C_φ * M_φ ^ p *
          (((N : ℝ) ^ (2 * p))⁻¹ * (N : ℝ) ^ (2 * (p : ℝ) - β)) := by ring
    _ = C * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (-β) := by
        rw [← Real.rpow_natCast (N : ℝ) (2 * p), ← Real.rpow_neg hN_pos.le,
          ← Real.rpow_add hN_pos, Nat.cast_mul, Nat.cast_ofNat,
          show -(2 * (p : ℝ)) + (2 * (p : ℝ) - β) = -β by ring]

/-- `eLpNorm`-normed version of `PaperLib.Dynamics.forwardSum_div_moment_le`. -/
theorem forwardSum_div_moment_eLpNorm_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β)
    (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {C_φ : ℝ}, 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ N ≥ 1,
        ∫ x, (|forwardSum f φ 1 N x| / N) ^ (2 * p) ∂μ ≤
          C * max ((eLpNorm φ ∞ μ).toReal ^ p) C_φ * (eLpNorm φ ∞ μ).toReal ^ p *
            (N : ℝ) ^ (-β) := by
  obtain ⟨C, hC0, hC⟩ := forwardSum_div_moment_le hp hβ0 hβp
  exact ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {C_φ} hC_φ hdecay N hN ↦
    hC hmp hP hφ ENNReal.toReal_nonneg (ae_abs_le_toReal_eLpNorm hφ) hC_φ hdecay N hN⟩

end ForwardLargeDeviations

section BackwardMaximalInequality

private lemma max_pow_le_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : ℕ) :
    (max a b) ^ q ≤ a ^ q + b ^ q := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg ha q)
  · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg hb q)

private lemma add_pow_split {a b : ℝ} {q : ℕ} (hq : 1 ≤ q) :
    (a + b) ^ q = a ^ q + b ^ q +
      ∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ) * a ^ j * b ^ (q - j) := by
  have hrange : Finset.range (q + 1) = insert q (insert 0 (Finset.Ioo 0 q)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [add_pow a b q, hrange,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ioo]; omega),
    Finset.sum_insert (by simp)]
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
    Nat.choose_zero_right, Nat.sub_zero, one_mul]
  rw [add_comm (b ^ q) _, ← add_assoc (a ^ q) _ (b ^ q), add_comm (a ^ q + _) (b ^ q),
    ← add_assoc (b ^ q) (a ^ q), add_comm (b ^ q) (a ^ q)]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma backwardMaxSum_dyadic_pointwise {X : Type*} (f : X → X) (φ : X → ℝ)
    {N r₁ m : ℕ} (hN1 : 1 ≤ N) (hr₁ : N ≤ r₁) (hm_eq : m = N + r₁) (x : X) {q : ℕ} (hq : 1 ≤ q) :
    (backwardMaxSum f φ m x) ^ q ≤
      (backwardMaxSum f φ r₁ (f^[N] x)) ^ q + (backwardMaxSum f φ N x) ^ q +
        |forwardSum f φ 1 r₁ (f^[N] x)| ^ q +
        ∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ) * (backwardMaxSum f φ N x) ^ j *
          |forwardSum f φ 1 r₁ (f^[N] x)| ^ (q - j) := by
  have hle : backwardMaxSum f φ m x ≤
      max (backwardMaxSum f φ r₁ (f^[N] x))
        (backwardMaxSum f φ N x + |forwardSum f φ 1 r₁ (f^[N] x)|) := by
    rw [backwardMaxSum_le_iff (by omega : 1 ≤ m)]; intro n hn; rw [Finset.mem_Icc] at hn
    by_cases hgt : N + 1 ≤ n
    · have hsh : forwardSum f φ n m x = forwardSum f φ (n - N) r₁ (f^[N] x) := by
        simpa [Nat.sub_add_cancel (by omega : N ≤ n), hm_eq, add_comm N r₁] using
          forwardSum_shift f φ (n - N) r₁ N x
      rw [hsh]; exact (abs_forwardSum_le_backwardMaxSum f φ (by omega) (by omega) _).trans
        (le_max_left _ _)
    · have hsp := forwardSum_split f φ (by omega : n ≤ N) (by omega : N ≤ m) x
      have hsh : forwardSum f φ (N + 1) m x = forwardSum f φ 1 r₁ (f^[N] x) := by
        simpa [Nat.add_comm 1 N, hm_eq, add_comm N r₁] using forwardSum_shift f φ 1 r₁ N x
      rw [hsp, hsh]
      exact ((abs_add_le _ _).trans (add_le_add
        (abs_forwardSum_le_backwardMaxSum f φ hn.1 (by omega) x) le_rfl)).trans (le_max_right _ _)
  have hmax : max (backwardMaxSum f φ r₁ (f^[N] x))
        (backwardMaxSum f φ N x + |forwardSum f φ 1 r₁ (f^[N] x)|) ^ q ≤
      (backwardMaxSum f φ r₁ (f^[N] x)) ^ q +
        (backwardMaxSum f φ N x + |forwardSum f φ 1 r₁ (f^[N] x)|) ^ q :=
    max_pow_le_add_pow (backwardMaxSum_nonneg _ _ _ _)
      (add_nonneg (backwardMaxSum_nonneg _ _ _ _) (abs_nonneg _)) q
  refine ((pow_le_pow_left₀ (backwardMaxSum_nonneg _ _ _ _) hle q).trans hmax).trans_eq ?_
  rw [add_pow_split hq]; ring

private lemma backwardMaxSum_inductive_integral_step {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → X} (hmp : MeasurePreserving f μ μ)
    {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ)
    (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) {p : ℕ} (hp : 1 ≤ p) {γ B K : ℝ} (hγ0 : 0 ≤ γ)
    (hB0 : 0 ≤ B) (hK1 : 1 ≤ K) {m N r₁ : ℕ} (hN1 : 1 ≤ N) (hNr : N ≤ r₁) (hm_eq : m = N + r₁)
    (hu₁ : ∫ x, (backwardMaxSum f φ r₁ x) ^ (2 * p) ∂μ ≤ K * B * (r₁ : ℝ) ^ γ)
    (hu₂ : ∫ x, (backwardMaxSum f φ N x) ^ (2 * p) ∂μ ≤ K * B * (N : ℝ) ^ γ)
    (hv : ∫ x, |forwardSum f φ 1 r₁ x| ^ (2 * p) ∂μ ≤ B * (r₁ : ℝ) ^ γ) :
    ∫ x, (backwardMaxSum f φ m x) ^ (2 * p) ∂μ ≤
      (2 * K + 1 + (2 : ℝ) ^ (2 * p) * K ^ (((2 * p : ℝ) - 1) / (2 * p))) *
        B * (r₁ : ℝ) ^ γ := by
  let q : ℕ := 2 * p; have hq0 : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let u₁ : X → ℝ := fun x ↦ backwardMaxSum f φ r₁ (f^[N] x)
  let u₂ : X → ℝ := backwardMaxSum f φ N
  let v : X → ℝ := fun x ↦ |forwardSum f φ 1 r₁ (f^[N] x)|
  have hu₁_mem :=
    (memLp_backwardMaxSum hmp hφ hM_φ0 hM_φ r₁ ∞).comp_measurePreserving (hmp.iterate N)
  have hu₂_mem := memLp_backwardMaxSum hmp hφ hM_φ0 hM_φ N ∞
  have hv_mem : MemLp v ∞ μ := ((memLp_forwardSum hmp hφ hM_φ0 hM_φ 1 r₁ ∞).norm.ae_eq
    (.of_forall fun x ↦ Real.norm_eq_abs _)).comp_measurePreserving (hmp.iterate N)
  have hpow_int : ∀ {g : X → ℝ}, MemLp g ∞ μ → ∀ k : ℕ, Integrable (fun x ↦ g x ^ k) μ :=
    fun hg k ↦ (memLp_top_pow hg k).integrable le_top
  have hj_int : ∀ j ∈ Finset.Ioo 0 q, Integrable (fun x ↦ (Nat.choose q j : ℝ) *
      (u₂ x ^ j * v x ^ (q - j))) μ := fun j _ ↦
    (((memLp_top_pow hu₂_mem j).mul (memLp_top_pow hv_mem (q - j))).integrable le_top).const_mul _
  have hj_sum_int : Integrable (fun x ↦ ∑ j ∈ Finset.Ioo 0 q,
      (Nat.choose q j : ℝ) * (u₂ x ^ j * v x ^ (q - j))) μ :=
    (Finset.sum_induction (fun j x ↦ (Nat.choose q j : ℝ) * (u₂ x ^ j * v x ^ (q - j)))
      (fun g ↦ Integrable g μ) (fun _ _ ha hb ↦ ha.add hb) (integrable_zero _ _ _) hj_int).congr
      (.of_forall fun x ↦ by simp [Finset.sum_apply])
  have hmono := integral_mono (hpow_int (memLp_backwardMaxSum hmp hφ hM_φ0 hM_φ m ∞) q)
    ((((hpow_int hu₁_mem q).add (hpow_int hu₂_mem q)).add (hpow_int hv_mem q)).add hj_sum_int)
    fun x ↦ by simpa [u₁, u₂, v, q, mul_assoc] using
      backwardMaxSum_dyadic_pointwise f φ hN1 hNr hm_eq x (by omega : 1 ≤ 2 * p)
  have hrhs_eq : ∫ x, u₁ x ^ q + u₂ x ^ q + v x ^ q +
        ∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ) * (u₂ x ^ j * v x ^ (q - j)) ∂μ =
      ∫ x, u₁ x ^ q ∂μ + ∫ x, u₂ x ^ q ∂μ + ∫ x, v x ^ q ∂μ +
        ∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ) * ∫ x, u₂ x ^ j * v x ^ (q - j) ∂μ := by
    rw [integral_add (f := fun x ↦ u₁ x ^ q + u₂ x ^ q + v x ^ q)
        (g := fun x ↦ ∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ) * (u₂ x ^ j * v x ^ (q - j)))
        (((hpow_int hu₁_mem q).add (hpow_int hu₂_mem q)).add (hpow_int hv_mem q)) hj_sum_int,
      integral_add (f := fun x ↦ u₁ x ^ q + u₂ x ^ q) (g := fun x ↦ v x ^ q)
        ((hpow_int hu₁_mem q).add (hpow_int hu₂_mem q)) (hpow_int hv_mem q),
      integral_add (f := fun x ↦ u₁ x ^ q) (g := fun x ↦ u₂ x ^ q)
        (hpow_int hu₁_mem q) (hpow_int hu₂_mem q), integral_finsetSum _ hj_int]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hu₁_eq : ∫ x, u₁ x ^ q ∂μ = ∫ x, (backwardMaxSum f φ r₁ x) ^ q ∂μ :=
    integral_comp_measurePreserving (hmp.iterate N)
      (memLp_top_pow (memLp_backwardMaxSum hmp hφ hM_φ0 hM_φ r₁ ∞) q).aestronglyMeasurable
  have hv_eq : ∫ x, v x ^ q ∂μ = ∫ x, |forwardSum f φ 1 r₁ x| ^ q ∂μ :=
    integral_comp_measurePreserving (hmp.iterate N)
      (memLp_top_pow ((memLp_forwardSum hmp hφ hM_φ0 hM_φ 1 r₁ ∞).norm.ae_eq
        (.of_forall fun x ↦ Real.norm_eq_abs _)) q).aestronglyMeasurable
  have hu₂_r : ∫ x, u₂ x ^ q ∂μ ≤ K * B * (r₁ : ℝ) ^ γ := hu₂.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg N) (Nat.cast_le.mpr hNr) hγ0)
    (mul_nonneg (by linarith) hB0))
  have hcross : ∀ j ∈ Finset.Ioo 0 q,
      ∫ x, u₂ x ^ j * v x ^ (q - j) ∂μ ≤ K ^ (((q : ℝ) - 1) / q) * B * (r₁ : ℝ) ^ γ := by
    intro j hj; rw [Finset.mem_Ioo] at hj
    let q₁ : ℝ := (q : ℝ) / j; let q₂ : ℝ := (q : ℝ) / (q - j)
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj.1
    have hj_lt : (j : ℝ) < q := by exact_mod_cast hj.2
    have hqj_pos : (0 : ℝ) < (q : ℝ) - j := by linarith
    have hconj : Real.HolderConjugate q₁ q₂ := by
      rw [Real.holderConjugate_iff]
      refine ⟨by dsimp [q₁]; rw [one_lt_div hj_pos]; exact_mod_cast hj.2,
        by dsimp [q₁, q₂]; field_simp [hq0.ne', hj_pos.ne', hqj_pos.ne']; ring⟩
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun x ↦ pow_nonneg (backwardMaxSum_nonneg f φ N x) j)
      (Eventually.of_forall fun x ↦ pow_nonneg (abs_nonneg _) (q - j))
      ((memLp_top_pow hu₂_mem j).mono_exponent le_top)
      ((memLp_top_pow hv_mem (q - j)).mono_exponent le_top)
    have hf_pow : ∫ x, (u₂ x ^ j) ^ q₁ ∂μ = ∫ x, u₂ x ^ q ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← Real.rpow_natCast (u₂ x) j,
          ← Real.rpow_mul (backwardMaxSum_nonneg _ _ _ _),
          show (j : ℝ) * q₁ = q by dsimp [q₁]; field_simp [hj_pos.ne'], Real.rpow_natCast])
    have hg_pow : ∫ x, (v x ^ (q - j)) ^ q₂ ∂μ = ∫ x, v x ^ q ∂μ :=
      integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [← Real.rpow_natCast (v x) (q - j), ← Real.rpow_mul (abs_nonneg _),
          Nat.cast_sub hj.2.le, show ((q : ℝ) - j) * q₂ = q by dsimp [q₂]; field_simp [hqj_pos.ne'],
          Real.rpow_natCast])
    rw [hf_pow, hg_pow, hv_eq,
      show (1 : ℝ) / q₁ = j / q by dsimp [q₁]; field_simp [hq0.ne', hj_pos.ne'],
      show (1 : ℝ) / q₂ = ((q : ℝ) - j) / q by
        dsimp [q₂]; field_simp [hq0.ne', hqj_pos.ne']] at hholder
    have hBr : 0 ≤ B * (r₁ : ℝ) ^ γ := mul_nonneg hB0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hjq : (j : ℝ) + 1 ≤ q := by exact_mod_cast (hj.2 : j + 1 ≤ q)
    have hu₂_nn : 0 ≤ ∫ x, u₂ x ^ q ∂μ :=
      integral_nonneg fun x ↦ pow_nonneg (backwardMaxSum_nonneg f φ N x) q
    have hv_nn : 0 ≤ ∫ x, |forwardSum f φ 1 r₁ x| ^ q ∂μ :=
      integral_nonneg fun x ↦ pow_nonneg (abs_nonneg _) q
    have hcalc : (∫ x, u₂ x ^ q ∂μ) ^ ((j : ℝ) / q) *
          (∫ x, |forwardSum f φ 1 r₁ x| ^ q ∂μ) ^ (((q : ℝ) - j) / q) ≤
        K ^ (((q : ℝ) - 1) / q) * (B * (r₁ : ℝ) ^ γ) := by
      calc (∫ x, u₂ x ^ q ∂μ) ^ ((j : ℝ) / q) *
              (∫ x, |forwardSum f φ 1 r₁ x| ^ q ∂μ) ^ (((q : ℝ) - j) / q)
          ≤ (K * (B * (r₁ : ℝ) ^ γ)) ^ ((j : ℝ) / q) * (B * (r₁ : ℝ) ^ γ) ^ (((q : ℝ) - j) / q) :=
            mul_le_mul (Real.rpow_le_rpow hu₂_nn (by simpa [mul_assoc] using hu₂_r) (by positivity))
              (Real.rpow_le_rpow hv_nn hv (by positivity)) (by positivity) (by positivity)
        _ = K ^ ((j : ℝ) / q) * (B * (r₁ : ℝ) ^ γ) := by
            rw [Real.mul_rpow (by linarith) hBr, mul_assoc (K ^ _),
              ← Real.rpow_add_of_nonneg hBr (by positivity) (div_nonneg hqj_pos.le hq0.le),
              show (j : ℝ) / q + ((q : ℝ) - j) / q = 1 by field_simp [hq0.ne']; ring,
              Real.rpow_one]
        _ ≤ K ^ (((q : ℝ) - 1) / q) * (B * (r₁ : ℝ) ^ γ) := mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hK1
              (div_le_div_of_nonneg_right (by linarith) hq0.le)) hBr
    exact hholder.trans (hcalc.trans_eq (by ring))
  have hchoose_sum : ∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ) ≤ (2 : ℝ) ^ q :=
    (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ioo 0 q) (t := Finset.range (q + 1))
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ioo] at hj; omega))
      fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq
      (by simpa [one_add_one_eq_two] using (add_pow (1 : ℝ) 1 q).symm)
  have hsum_cross : ∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ) * ∫ x, u₂ x ^ j * v x ^ (q - j) ∂μ ≤
      (2 : ℝ) ^ q * (K ^ (((q : ℝ) - 1) / q) * B * (r₁ : ℝ) ^ γ) := by
    calc ∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ) * ∫ x, u₂ x ^ j * v x ^ (q - j) ∂μ
        ≤ ∑ j ∈ Finset.Ioo 0 q,
            (Nat.choose q j : ℝ) * (K ^ (((q : ℝ) - 1) / q) * B * (r₁ : ℝ) ^ γ) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hcross j hj) (Nat.cast_nonneg _)
      _ = (∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ)) *
            (K ^ (((q : ℝ) - 1) / q) * B * (r₁ : ℝ) ^ γ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ q * (K ^ (((q : ℝ) - 1) / q) * B * (r₁ : ℝ) ^ γ) :=
          mul_le_mul_of_nonneg_right hchoose_sum (by positivity)
  calc ∫ x, (backwardMaxSum f φ m x) ^ (2 * p) ∂μ
      ≤ ∫ x, u₁ x ^ q ∂μ + ∫ x, u₂ x ^ q ∂μ + ∫ x, v x ^ q ∂μ +
          ∑ j ∈ Finset.Ioo 0 q, (Nat.choose q j : ℝ) * ∫ x, u₂ x ^ j * v x ^ (q - j) ∂μ :=
        hmono.trans_eq hrhs_eq
    _ ≤ K * B * (r₁ : ℝ) ^ γ + K * B * (r₁ : ℝ) ^ γ + B * (r₁ : ℝ) ^ γ +
          (2 : ℝ) ^ q * (K ^ (((q : ℝ) - 1) / q) * B * (r₁ : ℝ) ^ γ) := by
        rw [hu₁_eq, hv_eq]; exact add_le_add (add_le_add (add_le_add hu₁ hu₂_r) hv) hsum_cross
    _ = (2 * K + 1 + (2 : ℝ) ^ (2 * p) * K ^ (((2 * p : ℝ) - 1) / (2 * p))) *
          B * (r₁ : ℝ) ^ γ := by simp only [q, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- Backward maximal $L^{2p}$ moment inequality. -/
theorem backwardMaxSum_div_moment_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {M_φ C_φ : ℝ}, 0 ≤ M_φ → (∀ᵐ x ∂μ, |φ x| ≤ M_φ) → 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ N ≥ 1,
        ∫ x, (backwardMaxSum f φ N x / N) ^ (2 * p) ∂μ ≤
          C * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (-β) := by
  obtain ⟨C_ld, hC_ld0, hC_ld⟩ := forwardSum_moment_le hp hβ0 hβp
  let q : ℕ := 2 * p; let γ : ℝ := 2 * (p : ℝ) - β
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1_real : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hγ1 : 1 < γ := by dsimp [γ]; linarith
  have hγ0 : 0 ≤ γ := by linarith
  have hhalf_lt : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / γ) := by
    simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1) ((div_lt_one (by linarith)).mpr hγ1)
  let u : ℝ := (1 / 2 + (1 / 2 : ℝ) ^ (1 / γ)) / 2
  have hu_gt : 1 / 2 < u := by dsimp [u]; linarith
  have hu_lt : u < (1 / 2 : ℝ) ^ (1 / γ) := by dsimp [u]; linarith
  have hu0 : 0 < u := by linarith
  have huγ : u ^ γ < 1 / 2 := (Real.rpow_lt_rpow hu0.le hu_lt (by linarith)).trans_eq (by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one])
  let θ : ℝ := 2 * u ^ γ; have h1θ_pos : 0 < 1 - θ := sub_pos.mpr (by dsimp [θ]; linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (1 / (2 * (u - 1 / 2))))
  have hN₀_1 : 1 ≤ N₀ := by exact_mod_cast (le_max_left _ _).trans hN₀
  have hN₀_pos : (0 : ℝ) < N₀ := by exact_mod_cast hN₀_1
  have hN₀_u : 1 / (2 * (N₀ : ℝ)) ≤ u - 1 / 2 := by
    have h1 := (le_max_right _ _).trans hN₀
    rw [div_le_iff₀ (by linarith [hu_gt])] at h1; rw [div_le_iff₀ (by linarith)]; linarith
  let A₀ : ℝ := (1 + (2 : ℝ) ^ q) * u ^ γ
  let K : ℝ := max 1 (max ((A₀ / (1 - θ)) ^ q) ((2 * N₀ : ℝ) ^ q / C_ld))
  have hK1 : 1 ≤ K := le_max_left _ _; have hK0 : 0 < K := by linarith
  have hK_step : (2 * K + 1 + (2 : ℝ) ^ q * K ^ (((q : ℝ) - 1) / q)) * u ^ γ ≤ K := by
    have hK1q : A₀ / (1 - θ) ≤ K ^ ((1 : ℝ) / q) := by
      have h1 := Real.rpow_le_rpow (by positivity)
        ((le_max_left _ _).trans (le_max_right _ _) : (A₀ / (1 - θ)) ^ q ≤ K)
        (by positivity : (0 : ℝ) ≤ 1 / q)
      refine le_trans ?_ h1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne',
        Real.rpow_one]
    have hA₀ : A₀ ≤ (1 - θ) * K ^ ((1 : ℝ) / q) := by
      rw [mul_comm]; exact (div_le_iff₀ h1θ_pos).mp hK1q
    have hA₀_mul : A₀ * K ^ (((q : ℝ) - 1) / q) ≤ (1 - θ) * K :=
      (mul_le_mul_of_nonneg_right hA₀ (by positivity)).trans_eq (by
        rw [mul_assoc, ← Real.rpow_add hK0,
          show (1 : ℝ) / q + ((q : ℝ) - 1) / q = 1 by field_simp [hq_pos.ne']; ring, Real.rpow_one])
    have h1_le_K : (1 : ℝ) ≤ K ^ (((q : ℝ) - 1) / q) :=
      Real.one_le_rpow hK1 (div_nonneg (by linarith) hq_pos.le)
    calc (2 * K + 1 + (2 : ℝ) ^ q * K ^ (((q : ℝ) - 1) / q)) * u ^ γ
        ≤ (2 * K + K ^ (((q : ℝ) - 1) / q) +
            (2 : ℝ) ^ q * K ^ (((q : ℝ) - 1) / q)) * u ^ γ := by gcongr
      _ = θ * K + A₀ * K ^ (((q : ℝ) - 1) / q) := by dsimp [θ, A₀]; ring
      _ ≤ K := by linarith [hA₀_mul]
  refine ⟨K * C_ld, mul_pos hK0 hC_ld0, ?_⟩
  intro X m₀ f μ _ hmp P hP φ hφ M_φ C_φ hM_φ0 hM_φ hC_φ hdecay N hN
  let B : ℝ := C_ld * max (M_φ ^ p) C_φ * M_φ ^ p
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hS : ∀ m ≥ 1, ∫ x, |forwardSum f φ 1 m x| ^ q ∂μ ≤ B * (m : ℝ) ^ γ := fun m hm ↦ by
    simpa [B, q, γ, mul_assoc] using hC_ld hmp hP hφ hM_φ0 hM_φ hC_φ hdecay m hm
  have hmain : ∀ m : ℕ, 1 ≤ m → ∫ x, (backwardMaxSum f φ m x) ^ q ∂μ ≤ K * B * (m : ℝ) ^ γ := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm; by_cases hm_small : m < 2 * N₀
      · have hbdd : ∀ᵐ x ∂μ, (backwardMaxSum f φ m x) ^ q ≤ ((2 * N₀ : ℝ) * M_φ) ^ q := by
          filter_upwards [ae_eq_boundedRep_iterate hmp hφ.aestronglyMeasurable hM_φ] with x hx
          refine pow_le_pow_left₀ (backwardMaxSum_nonneg _ _ _ _)
            ((backwardMaxSum_le_iff hm).mpr fun n hn ↦ ?_) q
          rw [Finset.mem_Icc] at hn; rw [forwardSum_def]
          refine (abs_sum_le_mul_of_le _ _ fun i _ ↦ by
            rw [hx i]; exact abs_boundedRep_le hφ.aestronglyMeasurable hM_φ0 _).trans ?_
          gcongr; rw [Nat.card_Icc]; exact_mod_cast (by omega : m + 1 - n ≤ 2 * N₀)
        have hint : ∫ x, (backwardMaxSum f φ m x) ^ q ∂μ ≤ (2 * N₀ : ℝ) ^ q * M_φ ^ q :=
          (integral_mono_ae
            ((memLp_top_pow (memLp_backwardMaxSum hmp hφ.aestronglyMeasurable hM_φ0 hM_φ m ∞)
              q).integrable le_top) (integrable_const (((2 * N₀ : ℝ) * M_φ) ^ q)) hbdd).trans_eq
            (by rw [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_pow])
        have hM2p : M_φ ^ q ≤ max (M_φ ^ p) C_φ * M_φ ^ p := by
          rw [show q = p + p by omega, pow_add]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hM_φ0 p)
        calc ∫ x, (backwardMaxSum f φ m x) ^ q ∂μ ≤ (2 * N₀ : ℝ) ^ q * M_φ ^ q := hint
          _ ≤ ((2 * N₀ : ℝ) ^ q / C_ld) * B := by
              rw [show ((2 * N₀ : ℝ) ^ q / C_ld) * B = (2 * N₀ : ℝ) ^ q *
                (max (M_φ ^ p) C_φ * M_φ ^ p) by dsimp [B]; field_simp [hC_ld0.ne']]
              exact mul_le_mul_of_nonneg_left hM2p (by positivity)
          _ ≤ K * B := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hB0
          _ ≤ K * B * (m : ℝ) ^ γ := le_mul_of_one_le_right (mul_nonneg hK0.le hB0)
              (Real.one_le_rpow (by exact_mod_cast hm) hγ0)
      · have hm_ge : 2 * N₀ ≤ m := Nat.le_of_not_lt hm_small
        have hstep_comb : ∀ (k r₁ : ℕ), 1 ≤ k → k ≤ r₁ → r₁ < m → m = k + r₁ →
            (r₁ : ℝ) ≤ u * (m : ℝ) →
            ∫ x, (backwardMaxSum f φ m x) ^ q ∂μ ≤ K * B * (m : ℝ) ^ γ := by
          intro k r₁ hk1 hkr hr_lt hm_eq hratio
          have hstep : ∫ x, (backwardMaxSum f φ m x) ^ q ∂μ ≤
              (2 * K + 1 + (2 : ℝ) ^ q * K ^ (((q : ℝ) - 1) / q)) * B * (r₁ : ℝ) ^ γ := by
            simpa [q] using backwardMaxSum_inductive_integral_step hmp hφ.aestronglyMeasurable
              hM_φ0 hM_φ hp hγ0 hB0 hK1 hk1 hkr hm_eq
              (ih r₁ hr_lt (hk1.trans hkr)) (ih k (by omega) hk1) (hS r₁ (hk1.trans hkr))
          have hpow_le : (r₁ : ℝ) ^ γ ≤ u ^ γ * (m : ℝ) ^ γ :=
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hratio hγ0).trans_eq
              (Real.mul_rpow hu0.le (Nat.cast_nonneg _))
          calc ∫ x, (backwardMaxSum f φ m x) ^ q ∂μ
              ≤ ((2 * K + 1 + (2 : ℝ) ^ q * K ^ (((q : ℝ) - 1) / q)) * u ^ γ) * B *
                  (m : ℝ) ^ γ := by
                linarith [hstep, mul_le_mul_of_nonneg_left hpow_le
                  (by positivity : 0 ≤ (2 * K + 1 + (2 : ℝ) ^ q * K ^ (((q : ℝ) - 1) / q)) * B)]
            _ ≤ K * B * (m : ℝ) ^ γ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hK_step hB0) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
        · exact hstep_comb k k (by omega) le_rfl (by omega) (by omega)
            (by push_cast; nlinarith [hu_gt])
        · have hkN₀ : N₀ ≤ k := by omega
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast (hN₀_1.trans hkN₀)
          have hkN₀' : (N₀ : ℝ) ≤ k := by exact_mod_cast hkN₀
          have hinv : 1 / (2 * (k : ℝ)) ≤ 1 / (2 * (N₀ : ℝ)) :=
            one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < 2 * N₀)) (by linarith)
          refine hstep_comb k (k + 1) (hN₀_1.trans hkN₀) (Nat.le_succ k) (by omega) (by omega) ?_
          refine (div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * k + 1))).mp ?_
          calc ((k + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)
              ≤ ((k : ℝ) + 1) / (2 * (k : ℝ)) := by
                push_cast
                exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            _ = 1 / 2 + 1 / (2 * (k : ℝ)) := by field_simp [hk_pos.ne']
            _ ≤ u := by linarith [hinv, hN₀_u]
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have h_eq : ∫ x, (backwardMaxSum f φ N x / N) ^ (2 * p) ∂μ =
      ((N : ℝ) ^ (2 * p))⁻¹ * ∫ x, (backwardMaxSum f φ N x) ^ (2 * p) ∂μ := by
    simp_rw [div_pow, div_eq_mul_inv, mul_comm _ (((N : ℝ) ^ (2 * p))⁻¹), integral_const_mul]
  calc ∫ x, (backwardMaxSum f φ N x / N) ^ (2 * p) ∂μ
      ≤ ((N : ℝ) ^ (2 * p))⁻¹ * (K * B * (N : ℝ) ^ γ) :=
        h_eq ▸ mul_le_mul_of_nonneg_left (hmain N hN) (by positivity)
    _ = K * C_ld * max (M_φ ^ p) C_φ * M_φ ^ p * (((N : ℝ) ^ (2 * p))⁻¹ * (N : ℝ) ^ γ) := by
        dsimp [B]; ring
    _ = (K * C_ld) * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (-β) := by
        rw [← Real.rpow_natCast (N : ℝ) (2 * p), ← Real.rpow_neg hN_pos.le,
          ← Real.rpow_add hN_pos, Nat.cast_mul, Nat.cast_ofNat]
        dsimp [γ]; ring_nf

/-- `eLpNorm`-normed version of `PaperLib.Dynamics.backwardMaxSum_div_moment_le`. -/
theorem backwardMaxSum_div_moment_eLpNorm_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β)
    (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {C_φ : ℝ}, 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ N ≥ 1,
        ∫ x, (backwardMaxSum f φ N x / N) ^ (2 * p) ∂μ ≤
          C * max ((eLpNorm φ ∞ μ).toReal ^ p) C_φ * (eLpNorm φ ∞ μ).toReal ^ p *
            (N : ℝ) ^ (-β) := by
  obtain ⟨C, hC0, hC⟩ := backwardMaxSum_div_moment_le hp hβ0 hβp
  exact ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {C_φ} hC_φ hdecay N hN ↦
    hC hmp hP hφ ENNReal.toReal_nonneg (ae_abs_le_toReal_eLpNorm hφ) hC_φ hdecay N hN⟩

end BackwardMaximalInequality

section MaximalLargeDeviations

private noncomputable def mldRemTerm {X : Type*} (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) : ℝ :=
  3 * (|forwardSum f φ 1 (3 * N) x| / (3 * N)) +
    2 * (backwardMaxSum f φ (2 * N) (f^[N] x) / (2 * N))

private lemma mldRemTerm_nonneg {X : Type*} (f : X → X) (φ : X → ℝ) (N : ℕ) (x : X) :
    0 ≤ mldRemTerm f φ N x :=
  add_nonneg (mul_nonneg (by positivity) (div_nonneg (abs_nonneg _) (by positivity)))
    (mul_nonneg (by positivity) (div_nonneg (backwardMaxSum_nonneg _ _ _ _) (by positivity)))

private lemma memLp_scale_abs_forwardSum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ)
    (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) (c : ℝ) (m : ℕ) (q : ℝ≥0∞) :
    MemLp (fun x ↦ c * (|forwardSum f φ 1 m x| / (m : ℝ))) q μ := by
  have ha := (memLp_forwardSum hmp hφ hM_φ0 hM_φ 1 m q).norm.ae_eq
    (.of_forall fun x ↦ Real.norm_eq_abs _)
  exact ((ha.const_mul ((m : ℝ)⁻¹)).const_mul c).ae_eq (.of_forall fun x ↦ by
    dsimp only; rw [div_eq_mul_inv]; ring)

private lemma memLp_scale_backwardMaxSum_comp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → X} (hmp : MeasurePreserving f μ μ) {φ : X → ℝ}
    (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ)
    (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) (c : ℝ) (m k : ℕ) (q : ℝ≥0∞) :
    MemLp (fun x ↦ c * (backwardMaxSum f φ m (f^[k] x) / (m : ℝ))) q μ := by
  have hb := (memLp_backwardMaxSum hmp hφ hM_φ0 hM_φ m q).comp_measurePreserving (hmp.iterate k)
  exact ((hb.const_mul ((m : ℝ)⁻¹)).const_mul c).ae_eq (.of_forall fun x ↦ by
    simp only [Function.comp_apply, div_eq_mul_inv]; ring)

private lemma tailMaxNormalized_bddAbove_of_forall_abs_le {X : Type*} {f : X → X} {φ : X → ℝ}
    {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ) {x : X} (hbd : ∀ m : ℕ, |φ (f^[m] x)| ≤ M_φ) (N : ℕ) :
    BddAbove (Set.range fun n : {n : ℕ // N ≤ n} ↦ |forwardSum f φ 1 n.1 x| / n.1) := by
  refine ⟨M_φ, ?_⟩; rintro _ ⟨n, rfl⟩
  rcases Nat.eq_zero_or_pos n.1 with hn0 | hn_pos
  · simp [hn0, hM_φ0]
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos), forwardSum_def]
    exact (abs_sum_le_mul_of_le _ _ fun i _ ↦ hbd i).trans_eq (by simp [mul_comm])

private lemma tailMaxNormalized_dyadic_iter {X : Type*} {f : X → X} {φ : X → ℝ}
    {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ) {x : X} (hbd : ∀ m : ℕ, |φ (f^[m] x)| ≤ M_φ)
    {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    tailMaxNormalized f φ N x ≤
      (∑ i ∈ Finset.range k, mldRemTerm f φ (2 ^ i * N) x) +
        tailMaxNormalized f φ (2 ^ k * N) x := by
  have hstep : ∀ K ≥ 1, tailMaxNormalized f φ K x ≤
      tailMaxNormalized f φ (2 * K) x + mldRemTerm f φ K x := by
    intro K hK; rw [tailMaxNormalized_def]; refine ciSup_le fun n ↦ ?_
    by_cases h2K : 2 * K ≤ n.1
    · exact (le_ciSup (tailMaxNormalized_bddAbove_of_forall_abs_le hM_φ0 hbd (2 * K))
        ⟨n.1, h2K⟩).trans (le_add_of_nonneg_right (mldRemTerm_nonneg f φ K x))
    · have _hn_lt : n.1 < 2 * K := Nat.lt_of_not_le h2K
      have hsub : forwardSum f φ 1 n.1 x =
          forwardSum f φ 1 (3 * K) x - forwardSum f φ (n.1 + 1) (3 * K) x := by
        linarith [forwardSum_split f φ (hK.trans n.2) (by omega : n.1 ≤ 3 * K) x]
      have hsh : forwardSum f φ (n.1 + 1) (3 * K) x =
          forwardSum f φ (n.1 + 1 - K) (2 * K) (f^[K] x) := by
        simpa [Nat.sub_add_cancel (by omega : K ≤ n.1 + 1), show 2 * K + K = 3 * K by omega] using
          forwardSum_shift f φ (n.1 + 1 - K) (2 * K) K x
      have hback : |forwardSum f φ (n.1 + 1) (3 * K) x| ≤ backwardMaxSum f φ (2 * K) (f^[K] x) :=
        hsh ▸ abs_forwardSum_le_backwardMaxSum f φ (by omega) (by omega) _
      have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
      have hdiv : |forwardSum f φ 1 n.1 x| / n.1 ≤ mldRemTerm f φ K x := by
        calc |forwardSum f φ 1 n.1 x| / (n.1 : ℝ)
            ≤ (|forwardSum f φ 1 (3 * K) x| + backwardMaxSum f φ (2 * K) (f^[K] x)) / K :=
              div_le_div₀ (add_nonneg (abs_nonneg _) (backwardMaxSum_nonneg _ _ _ _))
                (hsub ▸ (abs_sub _ _).trans (add_le_add le_rfl hback)) hK_pos
                (by exact_mod_cast n.2)
          _ = mldRemTerm f φ K x := by dsimp [mldRemTerm]; field_simp [hK_pos.ne']
      exact hdiv.trans (le_add_of_nonneg_left (tailMaxNormalized_nonneg f φ (2 * K) x))
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := hstep (2 ^ k * N) (Nat.mul_pos (pow_pos (by decide) k) hN)
    rw [show 2 * (2 ^ k * N) = 2 ^ (k + 1) * N by rw [pow_succ']; ring] at hs
    rw [Finset.sum_range_succ]; linarith

private lemma mldRemTerm_lp_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → X} (hmp : MeasurePreserving f μ μ)
    {φ : X → ℝ} (hφ : AEStronglyMeasurable φ μ) {M_φ : ℝ} (hM_φ0 : 0 ≤ M_φ)
    (hM_φ : ∀ᵐ x ∂μ, |φ x| ≤ M_φ) {p : ℕ} (hp : 1 ≤ p) {β C_ld C_max A : ℝ}
    (hC_ld0 : 0 ≤ C_ld) (hC_max0 : 0 ≤ C_max) (hA0 : 0 ≤ A) (hβ0 : 0 ≤ β)
    (hld : ∀ k ≥ 1, ∫ x, (|forwardSum f φ 1 k x| / k) ^ (2 * p) ∂μ ≤ C_ld * A * (k : ℝ) ^ (-β))
    (hmax : ∀ k ≥ 1, ∫ x, (backwardMaxSum f φ k x / k) ^ (2 * p) ∂μ ≤ C_max * A * (k : ℝ) ^ (-β))
    {m : ℕ} (hm : 1 ≤ m) :
    (∫ x, |mldRemTerm f φ m x| ^ (2 * p) ∂μ) ^ ((1 : ℝ) / (2 * p)) ≤
      (3 * C_ld ^ ((1 : ℝ) / (2 * p)) + 2 * C_max ^ ((1 : ℝ) / (2 * p))) *
        A ^ ((1 : ℝ) / (2 * p)) * (m : ℝ) ^ (-(β / (2 * p))) := by
  let q : ℕ := 2 * p
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hscale_rpow : ∀ {g : X → ℝ} (c C₁ : ℝ) (k : ℕ), 0 ≤ c → 0 ≤ C₁ → m ≤ k →
      (∀ x, 0 ≤ g x) → (∫ x, (c * g x) ^ q ∂μ = c ^ q * ∫ x, g x ^ q ∂μ) →
      ∫ x, g x ^ q ∂μ ≤ C₁ * A * (k : ℝ) ^ (-β) →
      (∫ x, |c * g x| ^ q ∂μ) ^ ((1 : ℝ) / q) ≤
        c * C₁ ^ ((1 : ℝ) / q) * A ^ ((1 : ℝ) / q) * (m : ℝ) ^ (-(β / q)) := by
    intro g c C₁ k hc hC₁ hmk hg_nonneg hcg hmom
    have hkm : (k : ℝ) ^ (-β) ≤ (m : ℝ) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos hm_pos (by exact_mod_cast hmk) (by linarith)
    have heq : ∫ x, |c * g x| ^ q ∂μ = c ^ q * ∫ x, g x ^ q ∂μ :=
      (integral_congr_ae (.of_forall fun x ↦ by
        rw [abs_of_nonneg (mul_nonneg hc (hg_nonneg x))])).trans hcg
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity)
      (heq ▸ mul_le_mul_of_nonneg_left (hmom.trans (mul_le_mul_of_nonneg_left hkm
        (mul_nonneg hC₁ hA0))) (pow_nonneg hc q)) (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (mul_nonneg hC₁ hA0) (Real.rpow_nonneg hm_pos.le _), Real.mul_rpow hC₁ hA0,
      ← Real.rpow_natCast c q, ← Real.rpow_mul hc, ← Real.rpow_mul hm_pos.le,
      mul_one_div_cancel hq0.ne', Real.rpow_one, show (-β) * ((1 : ℝ) / q) = -(β / q) by ring]
    ring
  have h1 := hscale_rpow (g := fun x ↦ |forwardSum f φ 1 (3 * m) x| / (3 * m : ℕ)) 3 C_ld (3 * m)
    (by norm_num) hC_ld0 (by omega) (fun _ ↦ by positivity)
    (by rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_pow]))
    (by simpa [q] using hld (3 * m) (by omega))
  have h0' : MemLp (fun y ↦ backwardMaxSum f φ (2 * m) y / (2 * m : ℕ)) ∞ μ := by
    simpa using memLp_scale_backwardMaxSum_comp hmp hφ hM_φ0 hM_φ 1 (2 * m) 0 ∞
  have hcomp_eq : ∫ x, (backwardMaxSum f φ (2 * m) (f^[m] x) / (2 * m : ℕ)) ^ q ∂μ =
      ∫ y, (backwardMaxSum f φ (2 * m) y / (2 * m : ℕ)) ^ q ∂μ :=
    integral_comp_measurePreserving (hmp.iterate m) (memLp_top_pow h0' q).aestronglyMeasurable
  have h2 := hscale_rpow (g := fun x ↦ backwardMaxSum f φ (2 * m) (f^[m] x) / (2 * m : ℕ))
    2 C_max (2 * m) (by norm_num) hC_max0 (by omega)
    (fun _ ↦ div_nonneg (backwardMaxSum_nonneg _ _ _ _) (by positivity))
    (by rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_pow]))
    (hcomp_eq ▸ by simpa [q] using hmax (2 * m) (by omega))
  have htri := integral_add_abs_pow_rpow_le hq1
    (memLp_scale_abs_forwardSum hmp hφ hM_φ0 hM_φ 3 (3 * m) q)
    (memLp_scale_backwardMaxSum_comp hmp hφ hM_φ0 hM_φ 2 (2 * m) m q)
  have htri' : (∫ x, |mldRemTerm f φ m x| ^ q ∂μ) ^ ((1 : ℝ) / q) ≤
      (∫ x, |3 * (|forwardSum f φ 1 (3 * m) x| / (3 * m : ℕ))| ^ q ∂μ) ^ ((1 : ℝ) / q) +
        (∫ x, |2 * (backwardMaxSum f φ (2 * m) (f^[m] x) / (2 * m : ℕ))| ^ q ∂μ) ^
          ((1 : ℝ) / q) := by
    simpa only [mldRemTerm, Nat.cast_mul, Nat.cast_ofNat] using htri
  have hgoal : (∫ x, |mldRemTerm f φ m x| ^ q ∂μ) ^ ((1 : ℝ) / q) ≤
      (3 * C_ld ^ ((1 : ℝ) / q) + 2 * C_max ^ ((1 : ℝ) / q)) *
        A ^ ((1 : ℝ) / q) * (m : ℝ) ^ (-(β / q)) :=
    htri'.trans ((add_le_add h1 h2).trans_eq (by ring))
  simpa only [q, Nat.cast_mul, Nat.cast_ofNat] using hgoal

/-- **Maximal large deviations ($L^{2p}$ moment form, forward normalized sum)**:
if $f$ preserves a probability measure $\mu$ with transfer operator $P$, $|\varphi| \le M_\varphi$
$\mu$-a.e., and $\int |P^n \varphi|^p\,d\mu \le C_\varphi n^{-\beta}$ for $n \ge 1$ with
$1 \le p$ and $\beta \in (0, p)$, then for all $N \ge 1$,
$$\int \left(\sup_{n \ge N} \frac{|\sum_{i=1}^n \varphi(f^i(x))|}{n}\right)^{2p}\,d\mu(x) \le
  C \max\{M_\varphi^p, C_\varphi\} M_\varphi^p N^{-\beta}.$$ -/
theorem tailMaxNormalized_moment_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {M_φ C_φ : ℝ}, 0 ≤ M_φ → (∀ᵐ x ∂μ, |φ x| ≤ M_φ) → 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ N ≥ 1,
        ∫ x, (tailMaxNormalized f φ N x) ^ (2 * p) ∂μ ≤
          C * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (-β) := by
  obtain ⟨C_ld, hC_ld0, hC_ld⟩ := forwardSum_div_moment_le hp hβ0 hβp
  obtain ⟨C_max, hC_max0, hC_max⟩ := backwardMaxSum_div_moment_le hp hβ0 hβp
  let q : ℕ := 2 * p; have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  let r : ℝ := (2 : ℝ) ^ (-(β / q))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr (div_pos hβ0 hq0))
  have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
  let K_mld : ℝ := (3 * C_ld ^ ((1 : ℝ) / q) + 2 * C_max ^ ((1 : ℝ) / q)) / (1 - r)
  have hK_mld0 : 0 < K_mld := by dsimp [K_mld]; positivity
  refine ⟨K_mld ^ q, pow_pos hK_mld0 q, ?_⟩
  intro X m₀ f μ _ hmp P hP φ hφ M_φ C_φ hM_φ0 hM_φ hC_φ hdecay N hN
  let A : ℝ := max (M_φ ^ p) C_φ * M_φ ^ p
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hrem_mem : ∀ m (e : ℝ≥0∞), MemLp (mldRemTerm f φ m) e μ := fun m e ↦
    ((memLp_scale_abs_forwardSum hmp hφ.aestronglyMeasurable hM_φ0 hM_φ 3 (3 * m) e).add
      (memLp_scale_backwardMaxSum_comp hmp hφ.aestronglyMeasurable
        hM_φ0 hM_φ 2 (2 * m) m e)).ae_eq (.of_forall fun x ↦ by simp [mldRemTerm])
  have hrem_bound : ∀ m ≥ 1, (∫ x, |mldRemTerm f φ m x| ^ q ∂μ) ^ ((1 : ℝ) / q) ≤
      (3 * C_ld ^ ((1 : ℝ) / q) + 2 * C_max ^ ((1 : ℝ) / q)) * A ^ ((1 : ℝ) / q) *
        (m : ℝ) ^ (-(β / q)) := fun m hm ↦ by
    simpa [q, Nat.cast_mul, Nat.cast_ofNat] using mldRemTerm_lp_bound hmp hφ.aestronglyMeasurable
      hM_φ0 hM_φ hp hC_ld0.le hC_max0.le hA0 hβ0.le
      (fun k hk ↦ by simpa [A, mul_assoc] using hC_ld hmp hP hφ hM_φ0 hM_φ hC_φ hdecay k hk)
      (fun k hk ↦ by simpa [A, mul_assoc] using hC_max hmp hP hφ hM_φ0 hM_φ hC_φ hdecay k hk) hm
  have hiter_norm : ∀ k : ℕ, (∫ x, (tailMaxNormalized f φ N x) ^ q ∂μ) ^ ((1 : ℝ) / q) ≤
      K_mld * A ^ ((1 : ℝ) / q) * (N : ℝ) ^ (-(β / q)) +
        (∫ x, (tailMaxNormalized f φ (2 ^ k * N) x) ^ q ∂μ) ^ ((1 : ℝ) / q) := by
    intro k
    have hsum_mem : MemLp (fun x ↦ ∑ i ∈ Finset.range k, mldRemTerm f φ (2 ^ i * N) x) q μ :=
      (Finset.sum_induction (s := Finset.range k) (fun i ↦ mldRemTerm f φ (2 ^ i * N))
        (fun g ↦ MemLp g q μ) (fun _ _ ha hb ↦ ha.add hb) MemLp.zero
        fun i _ ↦ hrem_mem (2 ^ i * N) q).ae_eq (.of_forall fun x ↦ Finset.sum_apply _ _ _)
    have htail_mem := memLp_tailMaxNormalized hmp hφ.aestronglyMeasurable hM_φ0 hM_φ (2 ^ k * N) q
    have hint_mono : (∫ x, (tailMaxNormalized f φ N x) ^ q ∂μ) ^ ((1 : ℝ) / q) ≤
        (∫ x, |(∑ i ∈ Finset.range k, mldRemTerm f φ (2 ^ i * N) x) +
          tailMaxNormalized f φ (2 ^ k * N) x| ^ q ∂μ) ^ ((1 : ℝ) / q) := by
      have hint1 : Integrable (fun x ↦ (tailMaxNormalized f φ N x) ^ q) μ :=
        (memLp_top_pow (memLp_tailMaxNormalized hmp hφ.aestronglyMeasurable hM_φ0 hM_φ N ∞)
          q).integrable le_top
      have hint2 : Integrable (fun x ↦ |(∑ i ∈ Finset.range k, mldRemTerm f φ (2 ^ i * N) x) +
          tailMaxNormalized f φ (2 ^ k * N) x| ^ q) μ := by
        simpa [Real.norm_eq_abs] using (hsum_mem.add htail_mem).integrable_norm_pow (by omega)
      refine Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ pow_nonneg (tailMaxNormalized_nonneg _ _ _ _) _)
        (integral_mono_ae hint1 hint2 ?_) (by positivity)
      filter_upwards [ae_eq_boundedRep_iterate hmp hφ.aestronglyMeasurable hM_φ] with x hx
      have hbd : ∀ m : ℕ, |φ (f^[m] x)| ≤ M_φ := fun m ↦ by
        rw [hx m]; exact abs_boundedRep_le hφ.aestronglyMeasurable hM_φ0 _
      exact pow_le_pow_left₀ (tailMaxNormalized_nonneg _ _ _ _)
        ((tailMaxNormalized_dyadic_iter hM_φ0 hbd hN k).trans (le_abs_self _)) q
    have hgeom_sum : ∑ i ∈ Finset.range k,
        (∫ x, |mldRemTerm f φ (2 ^ i * N) x| ^ q ∂μ) ^ ((1 : ℝ) / q) ≤
        K_mld * A ^ ((1 : ℝ) / q) * (N : ℝ) ^ (-(β / q)) := by
      calc ∑ i ∈ Finset.range k, (∫ x, |mldRemTerm f φ (2 ^ i * N) x| ^ q ∂μ) ^ ((1 : ℝ) / q)
          ≤ ∑ i ∈ Finset.range k, (3 * C_ld ^ ((1 : ℝ) / q) + 2 * C_max ^ ((1 : ℝ) / q)) *
                A ^ ((1 : ℝ) / q) * ((2 ^ i * N : ℕ) : ℝ) ^ (-(β / q)) :=
            Finset.sum_le_sum fun i _ ↦ hrem_bound _ (Nat.mul_pos (pow_pos (by decide) i) hN)
        _ = (3 * C_ld ^ ((1 : ℝ) / q) + 2 * C_max ^ ((1 : ℝ) / q)) *
              A ^ ((1 : ℝ) / q) * (N : ℝ) ^ (-(β / q)) * ∑ i ∈ Finset.range k, r ^ i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; push_cast
            rw [Real.mul_rpow (by positivity) hN_pos.le, ← Real.rpow_natCast (2 : ℝ) i,
              ← Real.rpow_mul (by positivity), mul_comm (i : ℝ), Real.rpow_mul (by positivity),
              Real.rpow_natCast]; dsimp [r]; ring
        _ ≤ ((3 * C_ld ^ ((1 : ℝ) / q) + 2 * C_max ^ ((1 : ℝ) / q)) *
              A ^ ((1 : ℝ) / q) * (N : ℝ) ^ (-(β / q))) * (1 / (1 - r)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum_eq hr_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
            exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr_pos.le _)) h1r.le
        _ = K_mld * A ^ ((1 : ℝ) / q) * (N : ℝ) ^ (-(β / q)) := by dsimp [K_mld]; ring
    have htail_abs : (∫ x, |tailMaxNormalized f φ (2 ^ k * N) x| ^ q ∂μ) ^ ((1 : ℝ) / q) =
        (∫ x, (tailMaxNormalized f φ (2 ^ k * N) x) ^ q ∂μ) ^ ((1 : ℝ) / q) := by
      congr 1; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [abs_of_nonneg (tailMaxNormalized_nonneg _ _ _ _)])
    exact hint_mono.trans ((integral_add_abs_pow_rpow_le hq1 hsum_mem htail_mem).trans
      (add_le_add ((integral_sum_abs_pow_rpow_le hq1 (Finset.range k)
        (g := fun i x ↦ mldRemTerm f φ (2 ^ i * N) x) fun i _ ↦ hrem_mem _ q).trans hgeom_sum)
        htail_abs.le))
  have htend_lp : Tendsto (fun n : ℕ ↦ ∫ x, |P^[n] φ x| ^ p ∂μ) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ by positivity)
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ hdecay n hn)
      (by simpa [Real.rpow_neg (Nat.cast_nonneg _), mul_zero] using (((tendsto_rpow_atTop hβ0).comp
        tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul C_φ)
  have hae_norm : ∀ᵐ x ∂μ, Tendsto (fun n ↦ |forwardSum f φ 1 n x| / n) atTop (𝓝 0) := by
    filter_upwards [hmp.quasiMeasurePreserving.ae
      (hP.ae_tendsto_birkhoffAverage_zero_of_tendsto_lp hmp hp hφ htend_lp)] with x hx
    have heq : (fun n : ℕ ↦ |forwardSum f φ 1 n x| / (n : ℝ)) =
        fun n ↦ |birkhoffAverage ℝ f φ n (f x)| := by
      ext n; rw [show (n : ℝ) = |(n : ℝ)| from (abs_of_nonneg (Nat.cast_nonneg _)).symm, ← abs_div,
        forwardSum_div_eq_birkhoffAverage_comp]
    exact heq ▸ (by simpa using hx.abs)
  have hae_tail_tend : ∀ᵐ x ∂μ,
      Tendsto (fun k ↦ (tailMaxNormalized f φ (2 ^ k * N) x) ^ q) atTop (𝓝 0) := by
    filter_upwards [hae_norm] with x hx
    have htail0 : Tendsto (fun k ↦ tailMaxNormalized f φ (2 ^ k * N) x) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp hx) (ε / 2) (half_pos hε)
      refine ⟨K₀, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tailMaxNormalized_nonneg _ _ _ _)]
      refine lt_of_le_of_lt (ciSup_le fun n ↦ ?_) (half_lt_self hε)
      have hdist := hK₀ n.1 (hk.trans (Nat.lt_two_pow_self.le.trans
        ((Nat.le_mul_of_pos_right (2 ^ k) hN).trans n.2)))
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))] at hdist; exact hdist.le
    simpa [zero_pow (by omega : q ≠ 0)] using htail0.pow q
  have htend_int :
      Tendsto (fun k ↦ ∫ x, (tailMaxNormalized f φ (2 ^ k * N) x) ^ q ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ M_φ ^ q)
      (fun k ↦ (memLp_top_pow (memLp_tailMaxNormalized hmp hφ.aestronglyMeasurable hM_φ0 hM_φ
        (2 ^ k * N) ∞) q).aestronglyMeasurable) (integrable_const _) (fun k ↦ by
      filter_upwards [ae_eq_boundedRep_iterate hmp hφ.aestronglyMeasurable hM_φ] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (tailMaxNormalized_nonneg _ _ _ _) _)]
      refine pow_le_pow_left₀ (tailMaxNormalized_nonneg _ _ _ _) (ciSup_le fun n ↦ ?_) q
      rcases Nat.eq_zero_or_pos n.1 with hn0 | hn_pos
      · simp [hn0, hM_φ0]
      · rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos), forwardSum_def]
        exact (abs_sum_le_mul_of_le _ _ fun i _ ↦ by
          rw [hx i]; exact abs_boundedRep_le hφ.aestronglyMeasurable hM_φ0 _).trans_eq
          (by simp [mul_comm])) hae_tail_tend
  have htend_norm : Tendsto (fun k ↦ K_mld * A ^ ((1 : ℝ) / q) * (N : ℝ) ^ (-(β / q)) +
      (∫ x, (tailMaxNormalized f φ (2 ^ k * N) x) ^ q ∂μ) ^ ((1 : ℝ) / q))
      atTop (𝓝 (K_mld * A ^ ((1 : ℝ) / q) * (N : ℝ) ^ (-(β / q)))) := by
    have hrpow := htend_int.rpow_const (p := (1 : ℝ) / q) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at hrpow; simpa only [add_zero] using hrpow.const_add _
  have hpow_bound := pow_le_pow_left₀
    (Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (tailMaxNormalized_nonneg _ _ _ _) _) _)
    (ge_of_tendsto htend_norm (Eventually.of_forall hiter_norm)) q
  rw [← Real.rpow_natCast _ q, ← Real.rpow_mul (integral_nonneg fun _ ↦
      pow_nonneg (tailMaxNormalized_nonneg _ _ _ _) _), one_div_mul_cancel hq0.ne', Real.rpow_one,
    mul_pow, mul_pow, ← Real.rpow_natCast (A ^ ((1 : ℝ) / q)) q, ← Real.rpow_mul hA0,
    one_div_mul_cancel hq0.ne', Real.rpow_one, ← Real.rpow_natCast ((N : ℝ) ^ (-(β / q))) q,
    ← Real.rpow_mul hN_pos.le, show -(β / q) * (q : ℝ) = -β by field_simp [hq0.ne']] at hpow_bound
  simpa [q, A, mul_assoc] using hpow_bound

/-- **Maximal large deviations (tail-probability form, forward normalized sum)**. -/
theorem tailMaxNormalized_measure_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {M_φ C_φ : ℝ}, 0 ≤ M_φ → (∀ᵐ x ∂μ, |φ x| ≤ M_φ) → 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ {ε : ℝ}, 0 < ε → ∀ N ≥ 1,
        μ {x | ε ≤ tailMaxNormalized f φ N x} ≤
          ENNReal.ofReal (C / ε ^ (2 * p) * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (-β)) := by
  obtain ⟨C, hC0, hC⟩ := tailMaxNormalized_moment_le hp hβ0 hβp
  refine ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {M_φ} {C_φ}
      hM_φ0 hM_φ hC_φ hdecay {ε} hε N hN ↦ ?_⟩
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    measure_ge_le_ofReal_integral_pow_div (by omega : 1 ≤ 2 * p) (tailMaxNormalized_nonneg _ _ N)
      (memLp_tailMaxNormalized hmp hφ.aestronglyMeasurable hM_φ0 hM_φ N (2 * p : ℕ)) hε
      (hC hmp hP hφ hM_φ0 hM_φ hC_φ hdecay N hN)

/-- **Maximal large deviations ($L^{2p}$ moment form, Birkhoff average)**:
$\int (\sup_{n \ge N} |A_n \varphi(x)|)^{2p}\,d\mu \le
  C \max\{M_\varphi^p, C_\varphi\} M_\varphi^p N^{-\beta}$. -/
theorem tailMaxBirkhoff_moment_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {M_φ C_φ : ℝ}, 0 ≤ M_φ → (∀ᵐ x ∂μ, |φ x| ≤ M_φ) → 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ N ≥ 1,
        ∫ x, (tailMaxBirkhoff f φ N x) ^ (2 * p) ∂μ ≤
          C * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (-β) := by
  obtain ⟨C, hC0, hC⟩ := tailMaxNormalized_moment_le hp hβ0 hβp
  refine ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {M_φ} {C_φ}
      hM_φ0 hM_φ hC_φ hdecay N hN ↦ ?_⟩
  have hcomp : ∫ x, (tailMaxNormalized f φ N x) ^ (2 * p) ∂μ =
      ∫ x, (tailMaxBirkhoff f φ N x) ^ (2 * p) ∂μ := by
    rw [show (fun x ↦ (tailMaxNormalized f φ N x) ^ (2 * p)) =
        fun x ↦ (tailMaxBirkhoff f φ N (f x)) ^ (2 * p) from
      funext fun x ↦ by rw [tailMaxNormalized_eq_tailMaxBirkhoff_comp]]
    exact integral_comp_measurePreserving hmp (memLp_top_pow
      (memLp_tailMaxBirkhoff hmp hφ.aestronglyMeasurable hM_φ0 hM_φ N ∞)
      (2 * p)).aestronglyMeasurable
  exact hcomp ▸ hC hmp hP hφ hM_φ0 hM_φ hC_φ hdecay N hN

/-- **Maximal large deviations (tail-probability form, Birkhoff average)**. -/
theorem tailMaxBirkhoff_measure_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β) (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {M_φ C_φ : ℝ}, 0 ≤ M_φ → (∀ᵐ x ∂μ, |φ x| ≤ M_φ) → 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ {ε : ℝ}, 0 < ε → ∀ N ≥ 1,
        μ {x | ε ≤ tailMaxBirkhoff f φ N x} ≤
          ENNReal.ofReal (C / ε ^ (2 * p) * max (M_φ ^ p) C_φ * M_φ ^ p * (N : ℝ) ^ (-β)) := by
  obtain ⟨C, hC0, hC⟩ := tailMaxBirkhoff_moment_le hp hβ0 hβp
  refine ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {M_φ} {C_φ}
      hM_φ0 hM_φ hC_φ hdecay {ε} hε N hN ↦ ?_⟩
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    measure_ge_le_ofReal_integral_pow_div (by omega : 1 ≤ 2 * p) (tailMaxBirkhoff_nonneg _ _ N)
      (memLp_tailMaxBirkhoff hmp hφ.aestronglyMeasurable hM_φ0 hM_φ N (2 * p : ℕ)) hε
      (hC hmp hP hφ hM_φ0 hM_φ hC_φ hdecay N hN)

/-- `eLpNorm`-normed version of `PaperLib.Dynamics.tailMaxBirkhoff_moment_le`. -/
theorem tailMaxBirkhoff_moment_eLpNorm_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β)
    (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {C_φ : ℝ}, 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ N ≥ 1,
        ∫ x, (tailMaxBirkhoff f φ N x) ^ (2 * p) ∂μ ≤
          C * max ((eLpNorm φ ∞ μ).toReal ^ p) C_φ * (eLpNorm φ ∞ μ).toReal ^ p *
            (N : ℝ) ^ (-β) := by
  obtain ⟨C, hC0, hC⟩ := tailMaxBirkhoff_moment_le hp hβ0 hβp
  exact ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {C_φ} hC_φ hdecay N hN ↦
    hC hmp hP hφ ENNReal.toReal_nonneg (ae_abs_le_toReal_eLpNorm hφ) hC_φ hdecay N hN⟩

/-- `eLpNorm`-normed version of `PaperLib.Dynamics.tailMaxBirkhoff_measure_le`. -/
theorem tailMaxBirkhoff_measure_eLpNorm_le {p : ℕ} (hp : 1 ≤ p) {β : ℝ} (hβ0 : 0 < β)
    (hβp : β < p) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {C_φ : ℝ}, 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ p ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ {ε : ℝ}, 0 < ε → ∀ N ≥ 1,
        μ {x | ε ≤ tailMaxBirkhoff f φ N x} ≤
          ENNReal.ofReal (C / ε ^ (2 * p) * max ((eLpNorm φ ∞ μ).toReal ^ p) C_φ *
            (eLpNorm φ ∞ μ).toReal ^ p * (N : ℝ) ^ (-β)) := by
  obtain ⟨C, hC0, hC⟩ := tailMaxBirkhoff_measure_le hp hβ0 hβp
  exact ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {C_φ} hC_φ hdecay {ε} hε N hN ↦
    hC hmp hP hφ ENNReal.toReal_nonneg (ae_abs_le_toReal_eLpNorm hφ) hC_φ hdecay hε N hN⟩

/-- **Maximal large deviations from $L^1$ transfer-operator decay ($L^{2p}$ moment form)** with
$p = 1 + \lceil\beta\rceil$. -/
theorem tailMaxBirkhoff_moment_of_l1_le {β : ℝ} (hβ0 : 0 < β) :
    let p := 1 + Nat.ceil β
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {M_φ C_φ : ℝ}, 0 ≤ M_φ → (∀ᵐ x ∂μ, |φ x| ≤ M_φ) → 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ N ≥ 1,
        ∫ x, (tailMaxBirkhoff f φ N x) ^ (2 * p) ∂μ ≤
          C * max M_φ C_φ * M_φ ^ (2 * p - 1) * (N : ℝ) ^ (-β) := by
  intro p; have hp : 1 ≤ p := by omega
  have hβp : β < p := by
    have : (Nat.ceil β : ℝ) < p := by exact_mod_cast (by omega : Nat.ceil β < p)
    linarith [Nat.le_ceil β]
  obtain ⟨C, hC0, hC⟩ := tailMaxBirkhoff_moment_le hp hβ0 hβp
  refine ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {M_φ} {C_φ}
      hM_φ0 hM_φ hC_φ hdecay N hN ↦ ?_⟩
  have hdecay_p : ∀ n ≥ 1,
      ∫ x, |P^[n] φ x| ^ p ∂μ ≤ (M_φ ^ (p - 1) * C_φ) * (n : ℝ) ^ (-β) := fun n hn ↦ by
    have hPn_bdd := (hP.iterate hmp n).ae_abs_le_of_ae_abs_le (hmp.iterate n)
      (hφ.integrable le_top) hM_φ
    have hpow_int : Integrable (fun x ↦ |P^[n] φ x| ^ p) μ := by
      simpa [Real.norm_eq_abs] using
        (hP.memLp_iterate hmp hφ n (p := p)).integrable_norm_pow (by omega)
    have hpt : ∀ᵐ x ∂μ, |P^[n] φ x| ^ p ≤ M_φ ^ (p - 1) * |P^[n] φ x| := hPn_bdd.mono fun x hx ↦ by
      rw [← Nat.sub_add_cancel hp, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx _) (abs_nonneg _)
    calc ∫ x, |P^[n] φ x| ^ p ∂μ
        ≤ M_φ ^ (p - 1) * ∫ x, |P^[n] φ x| ∂μ := (integral_mono_ae hpow_int
          (((hP.iterate hmp n).integrable (hφ.integrable le_top)).abs.const_mul _) hpt).trans_eq
          (integral_const_mul _ _)
      _ ≤ (M_φ ^ (p - 1) * C_φ) * (n : ℝ) ^ (-β) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hdecay n hn) (pow_nonneg hM_φ0 _)
  have hfac : max (M_φ ^ p) (M_φ ^ (p - 1) * C_φ) * M_φ ^ p = max M_φ C_φ * M_φ ^ (2 * p - 1) := by
    have hp1 : M_φ ^ p = M_φ ^ (p - 1) * M_φ := by rw [← pow_succ, Nat.sub_add_cancel hp]
    have h2p : M_φ ^ (2 * p - 1) = M_φ ^ (p - 1) * M_φ ^ p := by
      rw [← pow_add, show p - 1 + p = 2 * p - 1 by omega]
    calc max (M_φ ^ p) (M_φ ^ (p - 1) * C_φ) * M_φ ^ p
        = M_φ ^ (p - 1) * max M_φ C_φ * M_φ ^ p := by
          rw [hp1, ← mul_max_of_nonneg _ _ (pow_nonneg hM_φ0 _)]
      _ = max M_φ C_φ * (M_φ ^ (p - 1) * M_φ ^ p) := by ring
      _ = max M_φ C_φ * M_φ ^ (2 * p - 1) := by rw [← h2p]
  calc ∫ x, (tailMaxBirkhoff f φ N x) ^ (2 * p) ∂μ
      ≤ C * max (M_φ ^ p) (M_φ ^ (p - 1) * C_φ) * M_φ ^ p * (N : ℝ) ^ (-β) :=
        hC hmp hP hφ hM_φ0 hM_φ (mul_nonneg (pow_nonneg hM_φ0 _) hC_φ) hdecay_p N hN
    _ = C * max M_φ C_φ * M_φ ^ (2 * p - 1) * (N : ℝ) ^ (-β) := by
        rw [mul_assoc C _ (M_φ ^ p), hfac]; ring

/-- **Maximal large deviations from $L^1$ transfer-operator decay (tail-probability form)**. -/
theorem tailMaxBirkhoff_measure_of_l1_le {β : ℝ} (hβ0 : 0 < β) :
    let p := 1 + Nat.ceil β
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {f : X → X} {μ : Measure X}
      [IsProbabilityMeasure μ], MeasurePreserving f μ μ → ∀ {P}, IsTransferOperator f μ P →
      ∀ {φ}, MemLp φ ∞ μ → ∀ {M_φ C_φ : ℝ}, 0 ≤ M_φ → (∀ᵐ x ∂μ, |φ x| ≤ M_φ) → 0 ≤ C_φ →
      (∀ n ≥ 1, ∫ x, |P^[n] φ x| ∂μ ≤ C_φ * (n : ℝ) ^ (-β)) → ∀ {ε : ℝ}, 0 < ε → ∀ N ≥ 1,
        μ {x | ε ≤ tailMaxBirkhoff f φ N x} ≤
          ENNReal.ofReal (C / ε ^ (2 * p) * max M_φ C_φ * M_φ ^ (2 * p - 1) * (N : ℝ) ^ (-β)) := by
  intro p; obtain ⟨C, hC0, hC⟩ := tailMaxBirkhoff_moment_of_l1_le hβ0
  refine ⟨C, hC0, fun {X} _ {f} {μ} _ hmp {P} hP {φ} hφ {M_φ} {C_φ}
      hM_φ0 hM_φ hC_φ hdecay {ε} hε N hN ↦ ?_⟩
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    measure_ge_le_ofReal_integral_pow_div (by omega : 1 ≤ 2 * p) (tailMaxBirkhoff_nonneg _ _ N)
      (memLp_tailMaxBirkhoff hmp hφ.aestronglyMeasurable hM_φ0 hM_φ N (2 * p : ℕ)) hε
      (hC hmp hP hφ hM_φ0 hM_φ hC_φ hdecay N hN)

end MaximalLargeDeviations

section Witness

/-- **Active `[Nontrivial]` witness**: on Cantor space
$(\mathbb{N} \to \mathrm{Fin}\,2, \mathrm{fairBernoulliMeasure}, \mathrm{bernoulliShift})$ with
canonical transfer operator and `Dynamics.spinObservable`, all hypotheses of
`PaperLib.Dynamics.tailMaxBirkhoff_moment_le` and
`PaperLib.Dynamics.tailMaxBirkhoff_measure_le` hold with $p = 1$,
$\beta = 1/2$, $M_\varphi = C_\varphi = 1$, and strictly positive moment and tail-probability
left-hand sides at $N = 1$, $\varepsilon = 1/2$. -/
private theorem exists_nontrivial_maximalLargeDeviations_witness :
    ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (f : X → X) (P : (X → ℝ) → (X → ℝ)) (φ : X → ℝ),
      MeasurePreserving f μ μ ∧ IsTransferOperator f μ P ∧ MemLp φ ∞ μ ∧
        (∀ᵐ x ∂μ, |φ x| ≤ 1) ∧
        (∀ n ≥ 1, ∫ x, |P^[n] φ x| ^ 1 ∂μ ≤ 1 * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
        0 < ∫ x, (tailMaxBirkhoff f φ 1 x) ^ 2 ∂μ ∧
        0 < μ {x | (1 / 2 : ℝ) ≤ tailMaxBirkhoff f φ 1 x} := by
  let μ := _root_.Dynamics.fairBernoulliMeasure; let f := _root_.Dynamics.bernoulliShift
  let P := transferOperator f μ; let φ := _root_.Dynamics.spinObservable
  have : IsProbabilityMeasure μ :=
    _root_.Dynamics.instIsProbabilityMeasureFairBernoulliMeasure
  have hmp : MeasurePreserving f μ μ := _root_.Dynamics.measurePreserving_bernoulliShift
  have hP : IsTransferOperator f μ P := isTransferOperator_transferOperator hmp
  have hφ_meas : Measurable φ :=
    (measurable_of_finite (fun b : Fin 2 ↦ if b = 0 then (-1 : ℝ) else 1)).comp
      (measurable_pi_apply 0)
  have hφ_abs : ∀ ω, |φ ω| = 1 := fun ω ↦ by dsimp [φ]; split_ifs <;> norm_num
  have hφ_mem : MemLp φ ∞ μ := memLp_top_of_bound hφ_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs, hφ_abs ω])
  have hφ_bdd : ∀ᵐ ω ∂μ, |φ ω| ≤ 1 := Eventually.of_forall fun ω ↦ (hφ_abs ω).le
  have hdecay : ∀ n ≥ 1, ∫ ω, |P^[n] φ ω| ^ 1 ∂μ ≤ 1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n hn ↦ by
    have hint0 : ∫ ω, |P^[n] φ ω| ^ 1 ∂μ = 0 := by
      simp only [pow_one]
      exact integral_eq_zero_of_ae
        ((transferOperator_bernoulliShift_spinObservable_ae_zero P hP n hn).mono fun ω hω ↦ by
          dsimp only; rw [hω]; simp)
    rw [hint0]; positivity
  have htail_ge : ∀ ω, (1 : ℝ) ≤ tailMaxBirkhoff f φ 1 ω := fun ω ↦ by
    have hbdd : BddAbove (Set.range fun n : {n : ℕ // 1 ≤ n} ↦ |birkhoffAverage ℝ f φ n.1 ω|) := by
      refine ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩
      rcases Nat.eq_zero_or_pos n.1 with hn0 | hn_pos
      · simp [hn0]
      · simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div, abs_div]
        rw [show |(n.1 : ℝ)| = (n.1 : ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
          div_le_one (Nat.cast_pos.mpr hn_pos)]
        exact (abs_sum_le_mul_of_le _ _ fun i _ ↦ (hφ_abs _).le).trans_eq (by simp)
    rw [tailMaxBirkhoff_def]; simpa [birkhoffAverage_one, hφ_abs ω] using le_ciSup hbdd ⟨1, le_rfl⟩
  have htail_mem := memLp_tailMaxBirkhoff hmp hφ_mem.aestronglyMeasurable zero_le_one hφ_bdd 1 ∞
  have hmom_pos : 0 < ∫ ω, (tailMaxBirkhoff f φ 1 ω) ^ 2 ∂μ := by
    have hge1 : (1 : ℝ) ≤ ∫ ω, (tailMaxBirkhoff f φ 1 ω) ^ 2 ∂μ :=
      (by simp : (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ) ▸ integral_mono (integrable_const _)
        ((memLp_top_pow htail_mem 2).integrable le_top) fun ω ↦ by nlinarith [htail_ge ω]
    linarith
  have hmeas_pos : 0 < μ {ω | (1 / 2 : ℝ) ≤ tailMaxBirkhoff f φ 1 ω} := by
    have huniv : {ω | (1 / 2 : ℝ) ≤ tailMaxBirkhoff f φ 1 ω} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; linarith [htail_ge ω]
    rw [huniv, measure_univ]; exact zero_lt_one
  exact ⟨ℕ → Fin 2, inferInstance, μ, inferInstance, f, P, φ,
    hmp, hP, hφ_mem, hφ_bdd, hdecay, hmom_pos, hmeas_pos⟩

end Witness

end PaperLib.Dynamics

