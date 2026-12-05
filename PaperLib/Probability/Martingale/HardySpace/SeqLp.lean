module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.MeasureTheory.Function.Lp.Dual

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Function.Holder

/-!
# Sequence-Lebesgue Spaces $\mathcal{K}(L_p, \ell_r)$ and Weisz Lemma 2.9

This module constructs the Banach sequence-Lebesgue spaces $\mathcal{K}(L_p, \ell_r)(\mu)$
for $1 \le p, r \le \infty$ on a measure space $(\Omega, \mathcal{F}, \mu)$ and proves Weisz's
isometric dual identification
$\mathcal{K}(L_{p'}, \ell_{r'}) \simeq_{\mathrm{li}} (\mathcal{K}(L_p, \ell_r))^*$ for
$1 < p < \infty$ and $1 \le r < \infty$ (Weisz, *Martingale Hardy Spaces and Their Applications
in Fourier Analysis*, Lemma 2.9).

1. **Pointwise $\ell_r$ and $\mathcal{K}(L_p, \ell_r)$ norms**: `MeasureTheory.seqEllNorm` and
   `MeasureTheory.eSeqEllLpNorm`, triangle inequalities, homogeneity, measurability, and a.e.
   congruence.
2. **Banach space structure**: `MeasureTheory.SeqLp p r μ` equipped with `NormedAddCommGroup`,
   `NormedSpace ℝ`, and `CompleteSpace` for all $1 \le p, r \le \infty$, together with
   `MeasureTheory.eLpNorm_le_of_le_liminf`.
3. **Hölder pairing, norming lemmas, and dual equivalence**: `MeasureTheory.seqEllNorm_tsum_mul_le`,
   `MeasureTheory.abs_tsum_integral_mul_le_eSeqEllLpNorm`, `MeasureTheory.seqEllNorm_norming_finite`
   for both $r = 1$ ($r' = \infty$) and $1 < r < \infty$, coordinate embeddings
   `MeasureTheory.seqLpSingle`, and `MeasureTheory.seqLpDualEquiv`.

## Main declarations

* `MeasureTheory.seqEllNorm`, `MeasureTheory.eSeqEllLpNorm`, `MeasureTheory.MemSeqLp`,
  `MeasureTheory.SeqLp`.
* `MeasureTheory.seqEllNorm_tsum_mul_le`, `MeasureTheory.abs_tsum_integral_mul_le_eSeqEllLpNorm`,
  `MeasureTheory.seqEllNorm_norming_finite`, `MeasureTheory.seqLpSingle`.
* `MeasureTheory.seqLpToDual`, `MeasureTheory.seqLpToDual_surjective`,
  `MeasureTheory.seqLpDualEquiv`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal MeasureTheory Topology

namespace MeasureTheory

/-! ### 1. Shared scalar, measure, and conjugate-exponent helpers -/

section SharedHelpers

private lemma holder_toReal {p : ℝ≥0∞} (q : ℝ≥0∞) [p.HolderConjugate q]
    (hp1 : 1 < p) (hp : p ≠ ∞) :
    p.toReal.HolderConjugate q.toReal ∧ 1 < p.toReal ∧ 1 < q.toReal ∧ q ≠ ∞ :=
  have hq : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp1).ne
  have hq1 : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp.lt_top
  ⟨ENNReal.HolderConjugate.toReal_of_ne_top hp hq, by simpa using ENNReal.toReal_strict_mono hp hp1,
    by simpa using ENNReal.toReal_strict_mono hq hq1, hq⟩

private lemma lintegral_mul_le_eLpNorm_mul_eLpNorm {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {p q : ℝ≥0∞} [p.HolderConjugate q] {F G : Ω → ℝ≥0∞}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ ω, F ω * G ω ∂μ ≤ eLpNorm F p μ * eLpNorm G q μ := by
  rcases eq_or_ne p 1 with rfl | hp1
  · obtain rfl : q = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one q 1).2 rfl
    rw [eLpNorm_one_eq_lintegral_eNorm, eLpNorm_exponent_top hG.aestronglyMeasurable]
    · simp only [eNorm_eq_self]
      exact (lintegral_mono_ae ((eNorm_ae_le_eLpNormEssSup G μ).mono fun ω hω ↦
        mul_le_mul_right (by simpa using hω) _)).trans_eq (lintegral_mul_const'' _ hF)
    · exact hF.aestronglyMeasurable
  rcases eq_or_ne p ∞ with rfl | hp_top
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).1 rfl
    rw [eLpNorm_exponent_top hF.aestronglyMeasurable, eLpNorm_one_eq_lintegral_eNorm, mul_comm]
    · simp only [eNorm_eq_self]
      exact (lintegral_mono_ae ((eNorm_ae_le_eLpNormEssSup F μ).mono fun ω hω ↦
        mul_le_mul_left (by simpa using hω) _)).trans_eq
        ((lintegral_const_mul'' _ hG).trans (mul_comm _ _))
    · exact hG.aestronglyMeasurable
  have hp_gt : 1 < p := lt_of_le_of_ne (ENNReal.HolderConjugate.one_le p q) (Ne.symm hp1)
  obtain ⟨hpq, _, _, hq_top⟩ := holder_toReal q hp_gt hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp_gt).ne' hp_top
      hF.aestronglyMeasurable, eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.HolderConjugate.ne_zero q p) hq_top hG.aestronglyMeasurable]
  simp only [eNorm_eq_self]; exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hF hG

/-- Monotone convergence for $L^p$ norms of pointwise nondecreasing `ℝ≥0∞`-valued sequences. -/
theorem eLpNorm_iSup_eq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hmono : ∀ ω, Monotone (fun n ↦ f n ω))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    eLpNorm (fun ω ↦ ⨆ n : ℕ, f n ω) p μ = ⨆ n : ℕ, eLpNorm (f n) p μ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Measurable.iSup hf).aestronglyMeasurable]
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hf _).aestronglyMeasurable,
    eNorm_eq_self, ENNReal.iSup_rpow_of_nonneg hpr.le]
  rw [lintegral_iSup (fun n ↦ (hf n).pow_const p.toReal)
    (fun m n hmn ω ↦ ENNReal.rpow_le_rpow (hmono ω hmn) hpr.le),
    ENNReal.iSup_rpow_of_nonneg (one_div_nonneg.2 hpr.le)]

/-- Fatou-type $L^p$ liminf bound for extended-nonnegative functions (`1 ≤ p ≤ ∞`). -/
theorem eLpNorm_le_of_le_liminf {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : ℕ → Ω → ℝ≥0∞} {G : Ω → ℝ≥0∞}
    {C : ℝ≥0∞} (hF : ∀ m, AEStronglyMeasurable (F m) μ) (hG : AEStronglyMeasurable G μ)
    (hlim : G ≤ᵐ[μ] fun ω ↦ atTop.liminf (fun m ↦ F m ω))
    (hbd : ∀ m, eLpNorm (F m) p μ ≤ C) : eLpNorm G p μ ≤ C := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_exponent_top hG]; refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hall : ∀ᵐ ω ∂μ, ∀ m, F m ω ≤ C := ae_all_iff.2 fun m ↦
      (eNorm_ae_le_eLpNormEssSup (F m) μ).mono fun ω hω ↦ by
        have hm := hbd m
        rw [eLpNorm_exponent_top (hF m)] at hm
        simpa using hω.trans hm
    filter_upwards [hlim, hall] with ω hω1 hω2
    simpa only [eNorm_eq_self] using hω1.trans (liminf_le_of_frequently_le' (.of_forall hω2))
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hG]; simp only [eNorm_eq_self]
  have h1 : ∀ᵐ ω ∂μ, G ω ^ p.toReal ≤ atTop.liminf (fun m ↦ F m ω ^ p.toReal) :=
    hlim.mono fun ω hω ↦ (ENNReal.rpow_le_rpow hω hpr.le).trans_eq
      (((ENNReal.strictMono_rpow_of_pos hpr).orderIsoOfSurjective _
        (ENNReal.rpow_left_bijective hpr.ne').2).liminf_apply
        (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault))
  have hpow : ∫⁻ ω, G ω ^ p.toReal ∂μ ≤ C ^ p.toReal :=
    (lintegral_mono_ae h1).trans ((lintegral_liminf_le' fun m ↦
      (hF m).aemeasurable.eNorm.pow_const p.toReal).trans (liminf_le_of_frequently_le'
      (.of_forall fun m ↦ by
        have hm := ENNReal.rpow_le_rpow (hbd m) hpr.le
        rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (hF m), ← ENNReal.rpow_mul,
          one_div_mul_cancel hpr.ne', ENNReal.rpow_one] at hm)))
  calc (∫⁻ ω, G ω ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (C ^ p.toReal) ^ (1 / p.toReal) := ENNReal.rpow_le_rpow hpow (one_div_nonneg.2 hpr.le)
    _ = C := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

private def realSign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

private lemma measurable_realSign : Measurable realSign :=
  measurable_const.ite (measurableSet_lt measurable_const measurable_id)
    (measurable_const.ite (measurableSet_lt measurable_id measurable_const) measurable_const)

private lemma mul_realSign (x : ℝ) : x * realSign x = |x| := by
  unfold realSign; split_ifs with h1 h2
  · rw [mul_one, abs_of_pos h1]
  · rw [mul_neg_one, abs_of_neg h2]
  · simp [le_antisymm (not_lt.1 h1) (not_lt.1 h2)]

private lemma abs_realSign_le_one (x : ℝ) : |realSign x| ≤ 1 := by
  unfold realSign; split_ifs <;> norm_num

private lemma memLp_mul_integrable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {p q : ℝ≥0∞} [p.HolderConjugate q] {f g : Ω → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  memLp_one_iff_integrable.1 ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hf hg)

end SharedHelpers

/-! ### 2. Sequence-Lebesgue spaces $\mathcal{K}(L_p, \ell_r)$ -/

section SeqLpSpace

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Pointwise $\ell_r(\mathbb{N})$ norm of a sequence of real-valued functions:
$(\sum_{k=0}^\infty |\varepsilon_k(\omega)|^r)^{1/r}$ for $0 < r < \infty$,
$\sup_{k \in \mathbb{N}} |\varepsilon_k(\omega)|$ for $r = \infty$, and $0$ at $r = 0$. -/
def seqEllNorm (r : ℝ≥0∞) (ε : ℕ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  if r = 0 then 0 else if r = ∞ then ⨆ k : ℕ, ‖ε k ω‖ₑ
  else (∑' k : ℕ, ‖ε k ω‖ₑ ^ r.toReal) ^ (1 / r.toReal)

theorem seqEllNorm_def (r : ℝ≥0∞) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    seqEllNorm r ε ω = if r = 0 then 0 else if r = ∞ then ⨆ k : ℕ, ‖ε k ω‖ₑ
      else (∑' k : ℕ, ‖ε k ω‖ₑ ^ r.toReal) ^ (1 / r.toReal) := rfl

@[simp, grind =] theorem seqEllNorm_zero_exp (ε : ℕ → Ω → ℝ) (ω : Ω) : seqEllNorm 0 ε ω = 0 := by
  simp [seqEllNorm_def]

@[simp, grind =] theorem seqEllNorm_top (ε : ℕ → Ω → ℝ) (ω : Ω) :
    seqEllNorm ∞ ε ω = ⨆ k : ℕ, ‖ε k ω‖ₑ := by simp [seqEllNorm_def]

theorem seqEllNorm_eq_tsum_rpow {r : ℝ≥0∞} (hr0 : r ≠ 0) (hr : r ≠ ∞) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    seqEllNorm r ε ω = (∑' k : ℕ, ‖ε k ω‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
  simp [seqEllNorm_def, hr0, hr]

@[simp, grind =] theorem seqEllNorm_one (ε : ℕ → Ω → ℝ) (ω : Ω) :
    seqEllNorm 1 ε ω = ∑' k : ℕ, ‖ε k ω‖ₑ := by
  rw [seqEllNorm_eq_tsum_rpow one_ne_zero ENNReal.one_ne_top]; simp

@[simp, grind =] theorem seqEllNorm_zero (r : ℝ≥0∞) (ω : Ω) :
    seqEllNorm r (0 : ℕ → Ω → ℝ) ω = 0 := by
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  rcases eq_or_ne r ∞ with rfl | hr_top; · simp
  simp [seqEllNorm_def, hr0, hr_top, ENNReal.toReal_pos hr0 hr_top]

@[simp] theorem seqEllNorm_neg (r : ℝ≥0∞) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    seqEllNorm r (-ε) ω = seqEllNorm r ε ω := by simp only [seqEllNorm_def, Pi.neg_apply, eNorm_neg]

theorem seqEllNorm_smul (r : ℝ≥0∞) (c : ℝ) (ε : ℕ → Ω → ℝ) (ω : Ω) :
    seqEllNorm r (c • ε) ω = ‖c‖ₑ * seqEllNorm r ε ω := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  rcases eq_or_ne r ∞ with rfl | hr_top
  · simp only [seqEllNorm_top, Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_iSup]
  have hpr : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  rw [seqEllNorm_eq_tsum_rpow hr0 hr_top, seqEllNorm_eq_tsum_rpow hr0 hr_top]
  simp only [Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hpr.le,
    ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hpr.le),
    ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

theorem enorm_le_seqEllNorm {r : ℝ≥0∞} (hr : 0 < r) (ε : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ‖ε k ω‖ₑ ≤ seqEllNorm r ε ω := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · exact (seqEllNorm_top ε ω).symm ▸ le_iSup (fun j ↦ ‖ε j ω‖ₑ) k
  · have hpr : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hr_top
    rw [seqEllNorm_eq_tsum_rpow hr.ne' hr_top]
    calc ‖ε k ω‖ₑ
        = (‖ε k ω‖ₑ ^ r.toReal) ^ (1 / r.toReal) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
      _ ≤ (∑' k : ℕ, ‖ε k ω‖ₑ ^ r.toReal) ^ (1 / r.toReal) :=
          ENNReal.rpow_le_rpow (le_tsum (fun j ↦ ‖ε j ω‖ₑ ^ r.toReal) k)
            (one_div_nonneg.2 hpr.le)

theorem seqEllNorm_add_le {r : ℝ≥0∞} (hr : 1 ≤ r) (ε₁ ε₂ : ℕ → Ω → ℝ) (ω : Ω) :
    seqEllNorm r (ε₁ + ε₂) ω ≤ seqEllNorm r ε₁ ω + seqEllNorm r ε₂ ω := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · refine iSup_le fun k ↦ (eNorm_add_le _ _).trans
      (add_le_add (le_iSup (fun j ↦ ‖ε₁ j ω‖ₑ) k) (le_iSup (fun j ↦ ‖ε₂ j ω‖ₑ) k))
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hr_r : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr
  have hr_pos : 0 < r.toReal := zero_lt_one.trans_le hr_r
  rw [seqEllNorm_eq_tsum_rpow hr0 hr_top, seqEllNorm_eq_tsum_rpow hr0 hr_top,
    seqEllNorm_eq_tsum_rpow hr0 hr_top, ENNReal.tsum_eq_iSup_nat,
    ENNReal.iSup_rpow_of_nonneg (one_div_nonneg.2 hr_pos.le)]
  refine iSup_le fun N ↦ (ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ ↦
      ENNReal.rpow_le_rpow (eNorm_add_le _ _) hr_pos.le) (one_div_nonneg.2 hr_pos.le)).trans
    ((ENNReal.Lp_add_le (Finset.range N) (fun k ↦ ‖ε₁ k ω‖ₑ)
      (fun k ↦ ‖ε₂ k ω‖ₑ) hr_r).trans (add_le_add
    (ENNReal.rpow_le_rpow (sum_le_tsum (Finset.range N) (f := fun k ↦ ‖ε₁ k ω‖ₑ ^ r.toReal))
      (one_div_nonneg.2 hr_pos.le))
    (ENNReal.rpow_le_rpow (sum_le_tsum (Finset.range N) (f := fun k ↦ ‖ε₂ k ω‖ₑ ^ r.toReal))
      (one_div_nonneg.2 hr_pos.le))))

theorem seqEllNorm_congr_ae {μ : Measure Ω} (r : ℝ≥0∞) {ε₁ ε₂ : ℕ → Ω → ℝ}
    (h : ∀ k, ε₁ k =ᵐ[μ] ε₂ k) : seqEllNorm r ε₁ =ᵐ[μ] seqEllNorm r ε₂ :=
  (ae_all_iff.2 h).mono fun ω hω ↦ by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    rcases eq_or_ne r ∞ with rfl | hr_top
    · simp [hω]
    · simp [seqEllNorm_eq_tsum_rpow hr0 hr_top, hω]

theorem measurable_seqEllNorm (r : ℝ≥0∞) {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable (ε k)) :
    Measurable (seqEllNorm r ε) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [show seqEllNorm 0 ε = 0 from funext fun ω ↦ seqEllNorm_zero_exp ε ω]; exact measurable_const
  rcases eq_or_ne r ∞ with rfl | hr_top
  · rw [show seqEllNorm ∞ ε = fun ω ↦ ⨆ k : ℕ, ‖ε k ω‖ₑ from funext fun ω ↦ seqEllNorm_top ε ω]
    exact Measurable.iSup fun k ↦ (hε k).eNorm
  · rw [show seqEllNorm r ε = fun ω ↦ (∑' k : ℕ, ‖ε k ω‖ₑ ^ r.toReal) ^ (1 / r.toReal) from
      funext fun ω ↦ seqEllNorm_eq_tsum_rpow hr0 hr_top ε ω]
    exact (Measurable.tsum fun k ↦ (hε k).eNorm.pow_const r.toReal).pow_const _

theorem aestronglyMeasurable_seqEllNorm {μ : Measure Ω} (r : ℝ≥0∞) {ε : ℕ → Ω → ℝ}
    (hε : ∀ k, AEStronglyMeasurable (ε k) μ) : AEStronglyMeasurable (seqEllNorm r ε) μ :=
  (measurable_seqEllNorm r fun k ↦ (hε k).stronglyMeasurable_mk.measurable).aestronglyMeasurable
    |>.congr (seqEllNorm_congr_ae r fun k ↦ (hε k).ae_eq_mk.symm)

/-- Extended `ℝ≥0∞`-valued $\mathcal{K}(L_p, \ell_r)$ quasinorm of a sequence `ε : ℕ → Ω → ℝ`. -/
def eSeqEllLpNorm (p r : ℝ≥0∞) (μ : Measure Ω) (ε : ℕ → Ω → ℝ) : ℝ≥0∞ :=
  eLpNorm (seqEllNorm r ε) p μ

theorem eSeqEllLpNorm_def (p r : ℝ≥0∞) (μ : Measure Ω) (ε : ℕ → Ω → ℝ) :
    eSeqEllLpNorm p r μ ε = eLpNorm (seqEllNorm r ε) p μ := rfl

@[simp, grind =] theorem eSeqEllLpNorm_zero (p r : ℝ≥0∞) (μ : Measure Ω) :
    eSeqEllLpNorm p r μ (0 : ℕ → Ω → ℝ) = 0 := by
  simp [eSeqEllLpNorm_def, show seqEllNorm r (0 : ℕ → Ω → ℝ) = 0 from funext fun _ ↦
    seqEllNorm_zero _ _]

@[simp] theorem eSeqEllLpNorm_neg (p r : ℝ≥0∞) (μ : Measure Ω) (ε : ℕ → Ω → ℝ) :
    eSeqEllLpNorm p r μ (-ε) = eSeqEllLpNorm p r μ ε := by
  simp [eSeqEllLpNorm_def, show seqEllNorm r (-ε) = seqEllNorm r ε from funext fun _ ↦
    seqEllNorm_neg _ _ _]

theorem eSeqEllLpNorm_congr_ae {μ : Measure Ω} (p r : ℝ≥0∞) {ε₁ ε₂ : ℕ → Ω → ℝ}
    (h : ∀ k, ε₁ k =ᵐ[μ] ε₂ k) : eSeqEllLpNorm p r μ ε₁ = eSeqEllLpNorm p r μ ε₂ :=
  eLpNorm_congr_ae (seqEllNorm_congr_ae r h)

theorem eSeqEllLpNorm_smul {μ : Measure Ω} (p r : ℝ≥0∞) (c : ℝ) {ε : ℕ → Ω → ℝ}
    (hε : ∀ k, AEStronglyMeasurable (ε k) μ) :
    eSeqEllLpNorm p r μ (c • ε) = ‖c‖ₑ * eSeqEllLpNorm p r μ ε := by
  rw [eSeqEllLpNorm_def, eSeqEllLpNorm_def,
    show seqEllNorm r (c • ε) = fun ω ↦ ‖c‖ₑ * seqEllNorm r ε ω
      from funext fun ω ↦ seqEllNorm_smul r c ε ω]
  exact eLpNorm_const_mul_ennreal (aestronglyMeasurable_seqEllNorm r hε)

theorem eSeqEllLpNorm_add_le {μ : Measure Ω} {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    {ε₁ ε₂ : ℕ → Ω → ℝ} (hε₁ : ∀ k, AEStronglyMeasurable (ε₁ k) μ)
    (hε₂ : ∀ k, AEStronglyMeasurable (ε₂ k) μ) :
    eSeqEllLpNorm p r μ (ε₁ + ε₂) ≤ eSeqEllLpNorm p r μ ε₁ + eSeqEllLpNorm p r μ ε₂ :=
  (eLpNorm_mono_eNorm (aestronglyMeasurable_seqEllNorm r fun k ↦ (hε₁ k).add (hε₂ k))
    fun ω ↦ by rw [eNorm_eq_self, eNorm_eq_self]; exact seqEllNorm_add_le hr ε₁ ε₂ ω).trans
    (eLpNorm_add_le hp)

/-- Membership predicate for the sequence-Lebesgue space $\mathcal{K}(L_p, \ell_r)$. -/
def MemSeqLp (ε : ℕ → Ω → ℝ) (p r : ℝ≥0∞) (μ : Measure Ω) : Prop :=
  (∀ k, AEStronglyMeasurable (ε k) μ) ∧ eSeqEllLpNorm p r μ ε < ⊤

theorem memSeqLp_def (ε : ℕ → Ω → ℝ) (p r : ℝ≥0∞) (μ : Measure Ω) :
    MemSeqLp ε p r μ ↔ (∀ k, AEStronglyMeasurable (ε k) μ) ∧ eSeqEllLpNorm p r μ ε < ⊤ := Iff.rfl

theorem MemSeqLp.memLp_coord {μ : Measure Ω} {p r : ℝ≥0∞} (hr : 0 < r) {ε : ℕ → Ω → ℝ}
    (hε : MemSeqLp ε p r μ) (k : ℕ) : MemLp (ε k) p μ :=
  (eLpNorm_mono_eNorm (hε.1 k) fun ω ↦ by
    rw [eNorm_eq_self]; exact enorm_le_seqEllNorm hr ε k ω).trans_lt hε.2

/-- The sequence-Lebesgue Banach space $\mathcal{K}(L_p, \ell_r)(\mu)$ for $1 \le p, r \le \infty$,
bundled over sequences of `AEEqFun` classes `ℕ → (Ω →ₘ[μ] ℝ)`. -/
structure SeqLp (p r : ℝ≥0∞) (μ : Measure Ω) [Fact (1 ≤ p)] [Fact (1 ≤ r)] where
  /-- Underlying sequence of a.e.-equivalence classes. -/
  toFun : ℕ → (Ω →ₘ[μ] ℝ)
  /-- Finiteness of the $\mathcal{K}(L_p, \ell_r)$ norm. -/
  eSeqEllLpNorm_lt_top' : eSeqEllLpNorm p r μ (fun k ↦ ⇑(toFun k)) < ⊤

namespace SeqLp

variable {p r : ℝ≥0∞} {μ : Measure Ω} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

instance instCoeFun : CoeFun (SeqLp p r μ) (fun _ ↦ ℕ → Ω → ℝ) where coe ε k := ⇑(ε.toFun k)

@[ext] theorem ext {ε₁ ε₂ : SeqLp p r μ} (h : ∀ k, ε₁ k =ᵐ[μ] ε₂ k) : ε₁ = ε₂ := by
  cases ε₁; cases ε₂; congr 1; exact funext fun k ↦ AEEqFun.ext (h k)

theorem aestronglyMeasurable_coord (ε : SeqLp p r μ) (k : ℕ) : AEStronglyMeasurable (ε k) μ :=
  (ε.toFun k).aestronglyMeasurable

theorem memSeqLp (ε : SeqLp p r μ) : MemSeqLp ε p r μ :=
  ⟨ε.aestronglyMeasurable_coord, ε.eSeqEllLpNorm_lt_top'⟩

theorem memLp_coord (ε : SeqLp p r μ) (k : ℕ) : MemLp (ε k) p μ :=
  ε.memSeqLp.memLp_coord (zero_lt_one.trans_le Fact.out) k

noncomputable instance instSMul : SMul ℝ (SeqLp p r μ) := ⟨fun c ε ↦ ⟨fun k ↦ c • ε.toFun k, by
  have hae : ∀ k, ⇑(c • ε.toFun k) =ᵐ[μ] (c • fun k ↦ ⇑(ε.toFun k)) k :=
    fun k ↦ AEEqFun.coeFn_smul c (ε.toFun k)
  rw [eSeqEllLpNorm_congr_ae p r hae, eSeqEllLpNorm_smul p r c ε.aestronglyMeasurable_coord]
  exact ENNReal.mul_lt_top eNorm_lt_top ε.eSeqEllLpNorm_lt_top'⟩⟩

noncomputable instance instZero : Zero (SeqLp p r μ) := ⟨⟨0, by
  have heq : eSeqEllLpNorm p r μ (fun k ↦ ⇑((0 : ℕ → (Ω →ₘ[μ] ℝ)) k)) =
      eSeqEllLpNorm p r μ (0 : ℕ → Ω → ℝ) :=
    eSeqEllLpNorm_congr_ae p r fun _ ↦ AEEqFun.coeFn_zero
  rw [heq, eSeqEllLpNorm_zero]; exact ENNReal.zero_lt_top⟩⟩

noncomputable instance instAdd : Add (SeqLp p r μ) := ⟨fun ε₁ ε₂ ↦ ⟨ε₁.toFun + ε₂.toFun, by
  have heq : eSeqEllLpNorm p r μ (fun k ↦ ⇑((ε₁.toFun + ε₂.toFun) k)) =
      eSeqEllLpNorm p r μ (fun k ↦ ⇑(ε₁.toFun k) + ⇑(ε₂.toFun k)) :=
    eSeqEllLpNorm_congr_ae p r fun k ↦ AEEqFun.coeFn_add (ε₁.toFun k) (ε₂.toFun k)
  rw [heq]
  exact (eSeqEllLpNorm_add_le Fact.out Fact.out ε₁.aestronglyMeasurable_coord
    ε₂.aestronglyMeasurable_coord).trans_lt (ENNReal.add_lt_top.2
      ⟨ε₁.eSeqEllLpNorm_lt_top', ε₂.eSeqEllLpNorm_lt_top'⟩)⟩⟩

noncomputable instance instNeg : Neg (SeqLp p r μ) := ⟨fun ε ↦ ⟨-ε.toFun, by
  have heq : eSeqEllLpNorm p r μ (fun k ↦ ⇑((-ε.toFun) k)) =
      eSeqEllLpNorm p r μ (-(fun k ↦ ⇑(ε.toFun k))) :=
    eSeqEllLpNorm_congr_ae p r fun k ↦ AEEqFun.coeFn_neg (ε.toFun k)
  rw [heq, eSeqEllLpNorm_neg]; exact ε.eSeqEllLpNorm_lt_top'⟩⟩

noncomputable instance instSub : Sub (SeqLp p r μ) := ⟨fun ε₁ ε₂ ↦ ⟨ε₁.toFun - ε₂.toFun, by
  have heq : eSeqEllLpNorm p r μ (fun k ↦ ⇑((ε₁.toFun - ε₂.toFun) k)) =
      eSeqEllLpNorm p r μ ((fun k ↦ ⇑(ε₁.toFun k)) + (-(fun k ↦ ⇑(ε₂.toFun k)))) :=
    eSeqEllLpNorm_congr_ae p r fun k ↦
      (AEEqFun.coeFn_sub _ _).trans (.of_forall fun ω ↦ sub_eq_add_neg _ _)
  rw [heq]
  exact (eSeqEllLpNorm_add_le Fact.out Fact.out ε₁.aestronglyMeasurable_coord
    (fun k ↦ (ε₂.aestronglyMeasurable_coord k).neg)).trans_lt (ENNReal.add_lt_top.2
    ⟨ε₁.eSeqEllLpNorm_lt_top', (eSeqEllLpNorm_neg p r μ (fun k ↦ ⇑(ε₂.toFun k))).symm ▸
      ε₂.eSeqEllLpNorm_lt_top'⟩)⟩⟩

theorem ext_toFun {ε₁ ε₂ : SeqLp p r μ} (h : ε₁.toFun = ε₂.toFun) : ε₁ = ε₂ := by
  cases ε₁; cases ε₂; subst h; rfl

noncomputable instance instAddCommGroup : AddCommGroup (SeqLp p r μ) where
  nsmul := nsmulRec; zsmul := zsmulRec
  add_assoc a b c := ext_toFun (add_assoc a.toFun b.toFun c.toFun)
  zero_add a := ext_toFun (zero_add a.toFun)
  add_zero a := ext_toFun (add_zero a.toFun)
  add_comm a b := ext_toFun (add_comm a.toFun b.toFun)
  sub_eq_add_neg a b := ext_toFun (sub_eq_add_neg a.toFun b.toFun)
  neg_add_cancel a := ext_toFun (neg_add_cancel a.toFun)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SeqLp p r μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun ε ↦ (eSeqEllLpNorm p r μ ε).toReal
      map_zero' := by
        have heq : eSeqEllLpNorm p r μ (0 : SeqLp p r μ) = eSeqEllLpNorm p r μ (0 : ℕ → Ω → ℝ) :=
          eSeqEllLpNorm_congr_ae p r fun _ ↦ AEEqFun.coeFn_zero
        rw [heq, eSeqEllLpNorm_zero, ENNReal.toReal_zero]
      add_le' := fun ε₁ ε₂ ↦ by
        have heq : eSeqEllLpNorm p r μ (ε₁ + ε₂ : SeqLp p r μ) =
            eSeqEllLpNorm p r μ (fun k ↦ ⇑(ε₁.toFun k) + ⇑(ε₂.toFun k)) :=
          eSeqEllLpNorm_congr_ae p r fun k ↦ AEEqFun.coeFn_add (ε₁.toFun k) (ε₂.toFun k)
        rw [heq, ← ENNReal.toReal_add ε₁.eSeqEllLpNorm_lt_top'.ne ε₂.eSeqEllLpNorm_lt_top'.ne]
        exact ENNReal.toReal_mono (ENNReal.add_lt_top.2
            ⟨ε₁.eSeqEllLpNorm_lt_top', ε₂.eSeqEllLpNorm_lt_top'⟩).ne
          (eSeqEllLpNorm_add_le Fact.out Fact.out ε₁.aestronglyMeasurable_coord
            ε₂.aestronglyMeasurable_coord)
      neg' := fun ε ↦ by
        have heq : eSeqEllLpNorm p r μ (-ε : SeqLp p r μ) =
            eSeqEllLpNorm p r μ (-(fun k ↦ ⇑(ε.toFun k))) :=
          eSeqEllLpNorm_congr_ae p r fun k ↦ AEEqFun.coeFn_neg (ε.toFun k)
        rw [heq, eSeqEllLpNorm_neg]
      eq_zero_of_map_eq_zero' := fun ε hε ↦ by
        have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
        have he0 : eSeqEllLpNorm p r μ ε = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hε).resolve_right ε.eSeqEllLpNorm_lt_top'.ne
        have hae := (eLpNorm_eq_zero_iff (p := p) hp0).1 he0
        ext k; filter_upwards [hae, (AEEqFun.coeFn_zero : ⇑(0 : Ω →ₘ[μ] ℝ) =ᵐ[μ] 0)]
          with ω hω hz
        change ⇑(ε.toFun k) ω = ⇑(0 : Ω →ₘ[μ] ℝ) ω
        rw [hz]; simpa using le_antisymm
          ((enorm_le_seqEllNorm (zero_lt_one.trans_le Fact.out) ε k ω).trans_eq hω) zero_le }

theorem coeFn_zero (k : ℕ) : (0 : SeqLp p r μ) k =ᵐ[μ] 0 := AEEqFun.coeFn_zero

theorem coeFn_neg (ε : SeqLp p r μ) (k : ℕ) : (-ε) k =ᵐ[μ] -(ε k) := AEEqFun.coeFn_neg _

theorem coeFn_add (ε₁ ε₂ : SeqLp p r μ) (k : ℕ) :
    (ε₁ + ε₂) k =ᵐ[μ] ε₁ k + ε₂ k := AEEqFun.coeFn_add _ _

theorem coeFn_sub (ε₁ ε₂ : SeqLp p r μ) (k : ℕ) :
    (ε₁ - ε₂) k =ᵐ[μ] ε₁ k - ε₂ k := AEEqFun.coeFn_sub _ _

theorem coeFn_smul (c : ℝ) (ε : SeqLp p r μ) (k : ℕ) :
    (c • ε) k =ᵐ[μ] c • ε k := AEEqFun.coeFn_smul _ _

theorem norm_def (ε : SeqLp p r μ) : ‖ε‖ = (eSeqEllLpNorm p r μ ε).toReal := rfl

theorem enorm_def (ε : SeqLp p r μ) : ‖ε‖ₑ = eSeqEllLpNorm p r μ ε := by
  rw [← eNorm_norm, norm_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ε.eSeqEllLpNorm_lt_top'.ne]

noncomputable instance instNormedSpace : NormedSpace ℝ (SeqLp p r μ) where
  one_smul ε := by
    ext k; filter_upwards [coeFn_smul (1 : ℝ) ε k] with ω hω
    dsimp only [Pi.smul_apply, smul_eq_mul] at hω; rw [hω, one_mul]
  mul_smul a b ε := by
    ext k; filter_upwards [coeFn_smul (a * b) ε k, coeFn_smul a (b • ε) k,
      coeFn_smul b ε k] with ω h1 h2 h3
    dsimp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h3; rw [h1, h2, h3]; ring
  smul_zero a := by
    ext k; filter_upwards [coeFn_smul a (0 : SeqLp p r μ) k,
      coeFn_zero (p := p) (r := r) (μ := μ) k] with ω h1 h2
    dsimp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2; rw [h1, h2, mul_zero]
  smul_add a ε₁ ε₂ := by
    ext k; filter_upwards [coeFn_smul a (ε₁ + ε₂) k, coeFn_add ε₁ ε₂ k,
      coeFn_add (a • ε₁) (a • ε₂) k, coeFn_smul a ε₁ k, coeFn_smul a ε₂ k] with ω h1 h2 h3 h4 h5
    dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]; ring
  add_smul a b ε := by
    ext k; filter_upwards [coeFn_smul (a + b) ε k, coeFn_add (a • ε) (b • ε) k,
      coeFn_smul a ε k, coeFn_smul b ε k] with ω h1 h2 h3 h4
    dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]; ring
  zero_smul ε := by
    ext k; filter_upwards [coeFn_smul (0 : ℝ) ε k,
      coeFn_zero (p := p) (r := r) (μ := μ) k] with ω h1 h2
    dsimp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1 h2; rw [h1, h2, zero_mul]
  norm_smul_le c ε := by
    rw [norm_def, eSeqEllLpNorm_congr_ae p r (coeFn_smul c ε),
      show (fun k ↦ c • ε k) = c • (ε : ℕ → Ω → ℝ) from rfl,
      eSeqEllLpNorm_smul p r c ε.aestronglyMeasurable_coord, ENNReal.toReal_mul, ← norm_def]
    gcongr; simp [Real.eNorm_eq_ofReal_abs]

/-- Embed a `MemSeqLp` sequence into `SeqLp p r μ`. -/
def ofMem {ε : ℕ → Ω → ℝ} (hε : MemSeqLp ε p r μ) : SeqLp p r μ :=
  ⟨fun k ↦ AEEqFun.mk (ε k) (hε.1 k), by
    rw [eSeqEllLpNorm_congr_ae p r fun k ↦ AEEqFun.coeFn_mk (ε k) (hε.1 k)]; exact hε.2⟩

theorem coeFn_ofMem {ε : ℕ → Ω → ℝ} (hε : MemSeqLp ε p r μ) (k : ℕ) :
    ofMem hε k =ᵐ[μ] ε k := AEEqFun.coeFn_mk _ _

theorem norm_ofMem {ε : ℕ → Ω → ℝ} (hε : MemSeqLp ε p r μ) :
    ‖ofMem hε‖ = (eSeqEllLpNorm p r μ ε).toReal := by
  rw [norm_def, eSeqEllLpNorm_congr_ae p r (coeFn_ofMem hε)]

/-- Extract the `k`-th coordinate of `ε : SeqLp p r μ` in `Lp ℝ p μ`. -/
def coordLp (ε : SeqLp p r μ) (k : ℕ) : Lp ℝ p μ := (ε.memLp_coord k).toLp (ε k)

theorem coeFn_coordLp (ε : SeqLp p r μ) (k : ℕ) : ⇑(ε.coordLp k) =ᵐ[μ] ε k :=
  (ε.memLp_coord k).coeFn_toLp

private lemma seqEllNorm_sub_lim_le_liminf {η : ℕ → Ω → ℝ} {ε : ℕ → SeqLp p r μ} {ω : Ω}
    (hlim : ∀ k, Tendsto (fun m ↦ ε m k ω) atTop (𝓝 (η k ω))) (n : ℕ) :
    seqEllNorm r (fun k ω' ↦ ε n k ω' - η k ω') ω ≤
      atTop.liminf (fun m ↦ seqEllNorm r (fun k ω' ↦ ε n k ω' - ε m k ω') ω) := by
  have htend : ∀ k, Tendsto (fun m ↦ ‖ε n k ω - ε m k ω‖ₑ) atTop (𝓝 ‖ε n k ω - η k ω‖ₑ) :=
    fun k ↦ continuous_eNorm.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hlim k))
  rcases eq_or_ne r ∞ with rfl | hr_top
  · refine iSup_le fun k ↦ (htend k).liminf_eq ▸ liminf_le_liminf
      (.of_forall fun m ↦ le_iSup (fun j ↦ ‖ε n j ω - ε m j ω‖ₑ) k)
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  simp_rw [seqEllNorm_eq_tsum_rpow hr0 hr_top]
  have htsum : ∑' k : ℕ, ‖ε n k ω - η k ω‖ₑ ^ r.toReal ≤
      atTop.liminf (fun m ↦ ∑' k : ℕ, ‖ε n k ω - ε m k ω‖ₑ ^ r.toReal) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun K ↦ ?_
    have hK : Tendsto (fun m ↦ ∑ k ∈ Finset.range K, ‖ε n k ω - ε m k ω‖ₑ ^ r.toReal) atTop
        (𝓝 (∑ k ∈ Finset.range K, ‖ε n k ω - η k ω‖ₑ ^ r.toReal)) := by
      induction K with
      | zero => simp
      | succ K ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add ((ENNReal.continuous_rpow_const.tendsto _).comp (htend K))
    exact hK.liminf_eq ▸ liminf_le_liminf (.of_forall fun m ↦ sum_le_tsum _)
  exact (ENNReal.rpow_le_rpow htsum (one_div_nonneg.2 hr_pos.le)).trans_eq
    (((ENNReal.strictMono_rpow_of_pos (one_div_pos.2 hr_pos)).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective (one_div_pos.2 hr_pos).ne').2).liminf_apply
      (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault) (by isBoundedDefault))

noncomputable instance instCompleteSpace : CompleteSpace (SeqLp p r μ) := by
  let B : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  refine Metric.complete_of_convergent_controlled_sequences B
    (fun n ↦ pow_pos (by norm_num) n) fun ε hε ↦ ?_
  let B1 : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (B n)
  have hB1_ne : ∑' i : ℕ, B1 i ≠ ⊤ := by
    rw [(ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg (by norm_num) n)
      summable_geometric_two).symm]; exact ENNReal.ofReal_ne_top
  choose η hη_sm hη_lim using fun k ↦ exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun m ↦ (ε m).aestronglyMeasurable_coord k)
    (Lp.ae_tendsto_of_cauchy_eLpNorm (p := p) (fun m ↦ (ε m).aestronglyMeasurable_coord k)
      Fact.out hB1_ne fun N n m hn hm ↦ by
        have hle : eLpNorm (ε n k - ε m k) p μ ≤ eSeqEllLpNorm p r μ (ε n - ε m : SeqLp p r μ) := by
          rw [eSeqEllLpNorm_congr_ae p r (coeFn_sub (ε n) (ε m)), eSeqEllLpNorm_def]
          exact eLpNorm_mono_eNorm (((ε n).aestronglyMeasurable_coord k).sub
            ((ε m).aestronglyMeasurable_coord k)) fun ω ↦ by
            rw [eNorm_eq_self]
            exact enorm_le_seqEllNorm (zero_lt_one.trans_le (Fact.out : 1 ≤ r))
              (fun k ↦ ε n k - ε m k) k ω
        have hlt := hε N n m hn hm
        rw [dist_eq_norm, norm_def,
          ← ENNReal.lt_ofReal_iff_toReal_lt (ε n - ε m).eSeqEllLpNorm_lt_top'.ne] at hlt
        exact hle.trans_lt hlt)
  have hη_all : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun m ↦ ε m k ω) atTop (𝓝 (η k ω)) := ae_all_iff.2 hη_lim
  have hdiff : ∀ n N : ℕ, N ≤ n → eSeqEllLpNorm p r μ (fun k ω ↦ ε n k ω - η k ω) ≤ B1 N :=
    fun n N hnN ↦ eLpNorm_le_of_le_liminf
      (fun m ↦ aestronglyMeasurable_seqEllNorm r fun k ↦ ((ε n).aestronglyMeasurable_coord k).sub
        ((ε (max N m)).aestronglyMeasurable_coord k))
      (aestronglyMeasurable_seqEllNorm r fun k ↦ ((ε n).aestronglyMeasurable_coord k).sub
        (hη_sm k).aestronglyMeasurable)
      (hη_all.mono fun ω hω ↦ (seqEllNorm_sub_lim_le_liminf hω n).trans (by
        change atTop.liminf (fun m ↦ seqEllNorm r (fun k ω' ↦ ε n k ω' - ε m k ω') ω) ≤
          atTop.liminf (fun m ↦ seqEllNorm r (fun k ω' ↦ ε n k ω' - ε (max N m) k ω') ω)
        rw [← Filter.liminf_nat_add (fun m ↦ seqEllNorm r (fun k ω' ↦ ε n k ω' - ε m k ω') ω) N]
        conv_rhs =>
          rw [← Filter.liminf_nat_add
            (fun m ↦ seqEllNorm r (fun k ω' ↦ ε n k ω' - ε (max N m) k ω') ω) N]
        exact le_of_eq (congrArg (Filter.liminf · atTop) (funext fun m ↦ by
          rw [max_eq_right (Nat.le_add_left N m)]))))
      fun m ↦ by
        have hlt := (hε N n (max N m) hnN (le_max_left _ _)).le
        rw [dist_eq_norm, norm_def] at hlt
        rw [eLpNorm_congr_ae (seqEllNorm_congr_ae r fun k ↦ (coeFn_sub (ε n) (ε (max N m)) k).symm),
          ← eSeqEllLpNorm_def, ← ENNReal.ofReal_toReal (ε n - ε (max N m)).eSeqEllLpNorm_lt_top'.ne]
        exact ENNReal.ofReal_le_ofReal hlt
  have hη_mem : MemSeqLp η p r μ := ⟨fun k ↦ (hη_sm k).aestronglyMeasurable, by
    have hsplit : η = (ε 0 : ℕ → Ω → ℝ) + (fun k ω ↦ η k ω - ε 0 k ω) := by
      ext k ω; dsimp only [Pi.add_apply]; ring
    rw [hsplit]
    refine (eSeqEllLpNorm_add_le Fact.out Fact.out (ε 0).aestronglyMeasurable_coord
      (fun k ↦ (hη_sm k).aestronglyMeasurable.sub
        ((ε 0).aestronglyMeasurable_coord k))).trans_lt ?_
    have heq : (fun k ↦ η k - ε 0 k) = -(fun k ω ↦ ε 0 k ω - η k ω) := by
      ext k ω; dsimp only [Pi.sub_apply, Pi.neg_apply]; ring
    rw [heq, eSeqEllLpNorm_neg]
    exact ENNReal.add_lt_top.2 ⟨(ε 0).eSeqEllLpNorm_lt_top',
      (hdiff 0 0 le_rfl).trans_lt ENNReal.ofReal_lt_top⟩⟩
  refine ⟨ofMem hη_mem, Metric.tendsto_atTop.2 fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, norm_def, eSeqEllLpNorm_congr_ae p r fun k ↦
    (coeFn_sub (ε n) (ofMem hη_mem) k).trans (EventuallyEq.rfl.sub (coeFn_ofMem hη_mem k))]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := pow_nonneg (by norm_num) N
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdiff n N hn)).trans_lt
    (by simpa [B, B1, ENNReal.toReal_ofReal hnn] using hN)

end SeqLp

end SeqLpSpace

/-! ### 3. Pairing, finite-horizon norming lemmas, and Weisz Lemma 2.9 -/

section SeqLpDual

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

/-- Pointwise Hölder inequality for sequence norms. -/
theorem seqEllNorm_tsum_mul_le {r r' : ℝ≥0∞} [r.HolderConjugate r'] (ε η : ℕ → Ω → ℝ) (ω : Ω) :
    ∑' k : ℕ, ‖ε k ω‖ₑ * ‖η k ω‖ₑ ≤ seqEllNorm r ε ω * seqEllNorm r' η ω := by
  rcases eq_or_ne r 1 with rfl | hr1
  · obtain rfl : r' = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one r' 1).2 rfl
    rw [seqEllNorm_one, seqEllNorm_top, ← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun k ↦ by gcongr; exact le_iSup (fun j ↦ ‖η j ω‖ₑ) k
  rcases eq_or_ne r ∞ with rfl | hr_top
  · obtain rfl : r' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ r').1 rfl
    rw [seqEllNorm_top, seqEllNorm_one, ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun k ↦ by gcongr; exact le_iSup (fun j ↦ ‖ε j ω‖ₑ) k
  have hr_gt : 1 < r := lt_of_le_of_ne (ENNReal.HolderConjugate.one_le r r') (Ne.symm hr1)
  obtain ⟨hrr, _, _, hr'_top⟩ := holder_toReal r' hr_gt hr_top
  rw [seqEllNorm_eq_tsum_rpow (zero_lt_one.trans hr_gt).ne' hr_top,
    seqEllNorm_eq_tsum_rpow (ENNReal.HolderConjugate.ne_zero r' r) hr'_top,
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ (ENNReal.inner_le_Lp_mul_Lq (Finset.range N) (fun k ↦ ‖ε k ω‖ₑ)
    (fun k ↦ ‖η k ω‖ₑ) hrr).trans ?_
  gcongr
  · exact sum_le_tsum (Finset.range N) (f := fun k ↦ ‖ε k ω‖ₑ ^ r.toReal)
  · exact sum_le_tsum (Finset.range N) (f := fun k ↦ ‖η k ω‖ₑ ^ r'.toReal)

/-- Integral Hölder bound on `∑' k, ‖ε k ω‖ₑ * ‖η k ω‖ₑ`. -/
theorem lintegral_tsum_enorm_mul_le_eSeqEllLpNorm {μ : Measure Ω} {p p' r r' : ℝ≥0∞}
    [p.HolderConjugate p'] [r.HolderConjugate r'] {ε η : ℕ → Ω → ℝ}
    (hε : ∀ k, AEStronglyMeasurable (ε k) μ) (hη : ∀ k, AEStronglyMeasurable (η k) μ) :
    ∫⁻ ω, ∑' k : ℕ, ‖ε k ω‖ₑ * ‖η k ω‖ₑ ∂μ ≤ eSeqEllLpNorm p r μ ε * eSeqEllLpNorm p' r' μ η :=
  (lintegral_mono fun ω ↦ seqEllNorm_tsum_mul_le ε η ω).trans
    (lintegral_mul_le_eLpNorm_mul_eLpNorm (aestronglyMeasurable_seqEllNorm r hε).aemeasurable
      (aestronglyMeasurable_seqEllNorm r' hη).aemeasurable)

/-- Coordinatewise integrability, absolute summability, and pairing bound for `MemSeqLp` pairs. -/
theorem abs_tsum_integral_mul_le_eSeqEllLpNorm {μ : Measure Ω} {p p' r r' : ℝ≥0∞}
    [p.HolderConjugate p'] [r.HolderConjugate r'] {ε η : ℕ → Ω → ℝ}
    (hε : MemSeqLp ε p r μ) (hη : MemSeqLp η p' r' μ) :
    (∀ k, Integrable (fun ω ↦ ε k ω * η k ω) μ) ∧
    Summable (fun k ↦ ∫ ω, |ε k ω * η k ω| ∂μ) ∧
    Summable (fun k ↦ ∫ ω, ε k ω * η k ω ∂μ) ∧
    ∑' k : ℕ, ∫ ω, |ε k ω * η k ω| ∂μ ≤
      (eSeqEllLpNorm p r μ ε).toReal * (eSeqEllLpNorm p' r' μ η).toReal := by
  have hlt : ∑' k : ℕ, ∫⁻ ω, ‖ε k ω * η k ω‖ₑ ∂μ ≤
      eSeqEllLpNorm p r μ ε * eSeqEllLpNorm p' r' μ η := by
    have hlt' := lintegral_tsum_enorm_mul_le_eSeqEllLpNorm (p := p) (p' := p') (r := r) (r' := r')
      hε.1 hη.1
    rw [lintegral_tsum (f := fun k ω ↦ ‖ε k ω‖ₑ * ‖η k ω‖ₑ) fun k ↦
      (hε.1 k).aemeasurable.eNorm.mul (hη.1 k).aemeasurable.eNorm] at hlt'
    simpa only [eNorm_mul] using hlt'
  have htop : ∑' k : ℕ, ∫⁻ ω, ‖ε k ω * η k ω‖ₑ ∂μ < ⊤ :=
    hlt.trans_lt (ENNReal.mul_lt_top hε.2 hη.2)
  have hint : ∀ k, Integrable (fun ω ↦ ε k ω * η k ω) μ := fun k ↦
    ⟨(hε.1 k).mul (hη.1 k), (le_tsum _ k).trans_lt htop⟩
  have hnn : ∀ k, ∫⁻ ω, ‖ε k ω * η k ω‖ₑ ∂μ = ENNReal.ofReal (∫ ω, |ε k ω * η k ω| ∂μ) := fun k ↦ by
    simp_rw [Real.eNorm_eq_ofReal_abs]
    exact (ofReal_integral_eq_lintegral_ofReal (hint k).abs (.of_forall fun _ ↦ abs_nonneg _)).symm
  have hsum_abs : Summable (fun k ↦ ∫ ω, |ε k ω * η k ω| ∂μ) := by
    have htop_nn : ∑' k : ℕ, ((∫⁻ ω, ‖ε k ω * η k ω‖ₑ ∂μ).toNNReal : ℝ≥0∞) ≠ ⊤ := by
      simpa only [ENNReal.coe_toNNReal ((le_tsum _ _).trans_lt htop).ne] using htop.ne
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.1 htop_nn).congr fun k ↦ by
      change (∫⁻ ω, ‖ε k ω * η k ω‖ₑ ∂μ).toReal = ∫ ω, |ε k ω * η k ω| ∂μ
      rw [hnn k, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hsum := Summable.of_norm_bounded hsum_abs fun k ↦ by
    rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs
  have hle : ∑' k : ℕ, ∫ ω, |ε k ω * η k ω| ∂μ ≤
      (eSeqEllLpNorm p r μ ε).toReal * (eSeqEllLpNorm p' r' μ η).toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _) hsum_abs,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hε.2.ne,
      ENNReal.ofReal_toReal hη.2.ne]
    simpa only [hnn] using hlt
  exact ⟨hint, hsum_abs, hsum, hle⟩

private lemma seqEllNorm_single_eq {r : ℝ≥0∞} (hr : 1 ≤ r) (u : Ω → ℝ) (k : ℕ) (ω : Ω) :
    seqEllNorm r (fun j ω' ↦ if j = k then u ω' else 0) ω = ‖u ω‖ₑ := by
  rcases eq_or_ne r ∞ with rfl | hr_top
  · exact (seqEllNorm_top _ ω).trans (le_antisymm (iSup_le fun j ↦ by split_ifs <;> simp)
      (le_iSup_of_le k (by simp)))
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hpr : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
  rw [seqEllNorm_eq_tsum_rpow hr0 hr_top, tsum_eq_single k (fun j hj ↦ by simp [hj, hpr]),
    ite_eq_left_iff.2 (fun h ↦ absurd rfl h), ← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne',
    ENNReal.rpow_one]

theorem memSeqLp_single (μ : Measure Ω) (p r : ℝ≥0∞) [Fact (1 ≤ r)]
    (k : ℕ) (u : Lp ℝ p μ) : MemSeqLp (fun j ω ↦ if j = k then u ω else 0) p r μ :=
  ⟨fun j ↦ by
    by_cases hj : j = k
    · simp only [hj, ↓reduceIte]; exact Lp.aestronglyMeasurable u
    · simp only [hj, ↓reduceIte]; exact aestronglyMeasurable_const, by
    rw [eSeqEllLpNorm_def, show seqEllNorm r (fun j ω ↦ if j = k then u ω else 0) =
      fun ω ↦ ‖u ω‖ₑ from funext fun ω ↦ seqEllNorm_single_eq Fact.out (u : Ω → ℝ) k ω]
    exact (eLpNorm_congr_eNorm_ae (Lp.aestronglyMeasurable u).eNorm.aestronglyMeasurable
      (Lp.aestronglyMeasurable u) (.of_forall fun ω ↦ rfl)).trans_lt (Lp.eLpNorm_lt_top u)⟩

/-- Coordinate embedding `Lp ℝ p μ →L[ℝ] SeqLp p r μ` placing `u` in coordinate `k`. -/
def seqLpSingle (μ : Measure Ω) (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)] (k : ℕ) :
    Lp ℝ p μ →L[ℝ] SeqLp p r μ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ SeqLp.ofMem (memSeqLp_single μ p r k u)
      map_add' := fun u₁ u₂ ↦ by
        ext j
        filter_upwards [SeqLp.coeFn_ofMem (memSeqLp_single μ p r k (u₁ + u₂)) j,
          SeqLp.coeFn_ofMem (memSeqLp_single μ p r k u₁) j,
          SeqLp.coeFn_ofMem (memSeqLp_single μ p r k u₂) j,
          SeqLp.coeFn_add (SeqLp.ofMem (memSeqLp_single μ p r k u₁))
            (SeqLp.ofMem (memSeqLp_single μ p r k u₂)) j,
          Lp.coeFn_add u₁ u₂] with ω h1 h2 h3 h4 h5
        change ⇑((SeqLp.ofMem (memSeqLp_single μ p r k (u₁ + u₂))).toFun j) ω =
          ⇑((SeqLp.ofMem (memSeqLp_single μ p r k u₁) +
            SeqLp.ofMem (memSeqLp_single μ p r k u₂)).toFun j) ω
        dsimp only [Pi.add_apply] at h4 h5
        rw [h1, h4, h2, h3]
        by_cases hj : j = k
        · simp only [hj, ↓reduceIte]; exact h5
        · simp [hj]
      map_smul' := fun c u ↦ by
        ext j
        filter_upwards [SeqLp.coeFn_ofMem (memSeqLp_single μ p r k (c • u)) j,
          SeqLp.coeFn_ofMem (memSeqLp_single μ p r k u) j,
          SeqLp.coeFn_smul c (SeqLp.ofMem (memSeqLp_single μ p r k u)) j,
          Lp.coeFn_smul c u] with ω h1 h2 h3 h4
        change ⇑((SeqLp.ofMem (memSeqLp_single μ p r k (c • u))).toFun j) ω =
          ⇑((c • SeqLp.ofMem (memSeqLp_single μ p r k u)).toFun j) ω
        dsimp only [Pi.smul_apply, smul_eq_mul] at h3 h4
        rw [h1, h3, h2]
        by_cases hj : j = k
        · simp only [hj, ↓reduceIte]; exact h4
        · simp [hj] }
    1 fun u ↦ by
      change ‖SeqLp.ofMem (memSeqLp_single μ p r k u)‖ ≤ 1 * ‖u‖
      rw [one_mul, SeqLp.norm_ofMem (memSeqLp_single μ p r k u), eSeqEllLpNorm_def,
        show seqEllNorm r (fun j ω ↦ if j = k then u ω else 0) = fun ω ↦ ‖u ω‖ₑ from
          funext fun ω ↦ seqEllNorm_single_eq Fact.out (u : Ω → ℝ) k ω, Lp.norm_def]
      exact le_of_eq (congrArg ENNReal.toReal (eLpNorm_congr_eNorm_ae
        (Lp.aestronglyMeasurable u).eNorm.aestronglyMeasurable (Lp.aestronglyMeasurable u)
        (.of_forall fun ω ↦ rfl)))

theorem seqLpSingle_apply_ae {μ : Measure Ω} (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (k : ℕ) (u : Lp ℝ p μ) (j : ℕ) :
    seqLpSingle μ p r k u j =ᵐ[μ] if j = k then (u : Ω → ℝ) else 0 := by
  dsimp only [seqLpSingle]
  filter_upwards [SeqLp.coeFn_ofMem (memSeqLp_single μ p r k u) j] with ω hω
  change ⇑((SeqLp.ofMem (memSeqLp_single μ p r k u)).toFun j) ω = _
  rw [hω]; by_cases hj : j = k <;> simp [hj]

private lemma eSeqEllLpNorm_trunc_lt_top {μ : Measure Ω} {p' r' : ℝ≥0∞}
    (hp' : 1 ≤ p') (hr' : 1 ≤ r') {η : ℕ → Ω → ℝ} : ∀ N : ℕ, (∀ k < N, MemLp (η k) p' μ) →
      eSeqEllLpNorm p' r' μ (fun k ω ↦ if k < N then η k ω else 0) < ⊤
  | 0, _ => by
      rw [show (fun (k : ℕ) (_ : Ω) ↦ if k < 0 then η k _ else 0) = 0 from by ext; simp,
        eSeqEllLpNorm_zero p' r' μ]
      exact ENNReal.zero_lt_top
  | N + 1, hη => by
      have hprev := eSeqEllLpNorm_trunc_lt_top hp' hr' N fun k hk ↦
        hη k (hk.trans (Nat.lt_succ_self N))
      have hsplit : (fun k ω ↦ if k < N + 1 then η k ω else 0) =
          (fun k ω ↦ if k < N then η k ω else 0) + (fun k ω ↦ if k = N then η N ω else 0) := by
        ext k ω; rcases lt_trichotomy k N with h | rfl | h
        · simp [h, Nat.lt_succ_of_lt h, h.ne]
        · simp
        · simp [h.not_gt, Nat.not_lt_of_ge h, h.ne']
      rw [hsplit]
      refine (eSeqEllLpNorm_add_le hp' hr' (fun k ↦ by
        by_cases hk : k < N
        · simp only [hk, ↓reduceIte]
          exact (hη k (hk.trans (Nat.lt_succ_self N))).aestronglyMeasurable
        · simp only [hk, ↓reduceIte]; exact aestronglyMeasurable_const)
        (fun k ↦ by
          by_cases hk : k = N
          · simp only [hk, ↓reduceIte]; exact (hη N (Nat.lt_succ_self N)).aestronglyMeasurable
          · simp only [hk, ↓reduceIte]; exact aestronglyMeasurable_const)
        ).trans_lt (ENNReal.add_lt_top.2 ⟨hprev, ?_⟩)
      rw [eSeqEllLpNorm_def, show seqEllNorm r' (fun k ω ↦ if k = N then η N ω else 0) =
        fun ω ↦ ‖η N ω‖ₑ from funext fun ω ↦ seqEllNorm_single_eq hr' (η N) N ω]
      exact (eLpNorm_congr_eNorm_ae
        (hη N (Nat.lt_succ_self N)).aestronglyMeasurable.eNorm.aestronglyMeasurable
        (hη N (Nat.lt_succ_self N)).aestronglyMeasurable (.of_forall fun ω ↦ rfl)).trans_lt
        (hη N (Nat.lt_succ_self N)).eLpNorm_lt_top

private lemma maxAbsUpTo_aux {Ω : Type*} {m0 : MeasurableSpace Ω} :
    ∀ (M : ℕ) (f : ℕ → Ω → ℝ), (∀ k, Measurable (f k)) →
      ∃ (S : Ω → ℝ) (idx : Ω → ℕ), Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
        (∀ k ≤ M, ∀ ω, |f k ω| ≤ S ω) ∧ (∀ ω, idx ω ≤ M) ∧
        (∀ ω, |f (idx ω) ω| = S ω) ∧ (∀ k, MeasurableSet {ω | idx ω = k})
  | 0, f, hf => ⟨fun ω ↦ |f 0 ω|, fun _ ↦ 0, continuous_abs.measurable.comp (hf 0),
      fun _ ↦ abs_nonneg _, fun k hk ω ↦ by rw [Nat.le_zero.1 hk], fun _ ↦ le_rfl, fun _ ↦ rfl,
      fun k ↦ by by_cases hk : k = 0 <;> simp [hk]⟩
  | M + 1, f, hf => by
      obtain ⟨S0, i0, hS0m, hS0nn, hS0le, hi0le, hi0eq, hi0m⟩ := maxAbsUpTo_aux M f hf
      let S : Ω → ℝ := fun ω ↦ max (S0 ω) |f (M + 1) ω|
      let idx : Ω → ℕ := fun ω ↦ if S0 ω < |f (M + 1) ω| then M + 1 else i0 ω
      have hfabs : Measurable (fun ω ↦ |f (M + 1) ω|) := continuous_abs.measurable.comp (hf (M + 1))
      have hset : MeasurableSet {ω | S0 ω < |f (M + 1) ω|} := measurableSet_lt hS0m hfabs
      refine ⟨S, idx, hS0m.max hfabs, fun ω ↦ (hS0nn ω).trans (le_max_left _ _),
        fun k hk ω ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_, fun k ↦ ?_⟩
      · rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · exact le_max_right _ _
        · exact (hS0le k (Nat.lt_succ_iff.1 hlt) ω).trans (le_max_left _ _)
      · dsimp only [idx]; split_ifs; exacts [le_rfl, (hi0le ω).trans (Nat.le_succ M)]
      · dsimp only [idx, S]; split_ifs with hlt
        · exact (max_eq_right hlt.le).symm
        · rw [hi0eq ω, max_eq_left (not_lt.1 hlt)]
      · by_cases hk : k = M + 1
        · subst hk; exact (show {ω | idx ω = M + 1} = {ω | S0 ω < |f (M + 1) ω|} from by
            ext ω; simp only [idx, Set.mem_ofPred_eq]
            split_ifs; exacts [iff_of_true rfl ‹_›,
              iff_of_false (Nat.lt_succ_of_le (hi0le ω)).ne ‹_›]) ▸ hset
        · exact (show {ω | idx ω = k} = {ω | S0 ω < |f (M + 1) ω|}ᶜ ∩ {ω | i0 ω = k} from by
            ext ω; simp only [idx, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
            split_ifs with h
            · exact ⟨fun h1 ↦ absurd h1.symm hk, fun h1 ↦ absurd h h1.1⟩
            · exact ⟨fun h1 ↦ ⟨h, h1⟩, fun h1 ↦ h1.2⟩) ▸ hset.compl.inter (hi0m k)

private lemma seqLp_norming_finish {μ : Measure Ω}
    {p p' r r' : ℝ≥0∞} [p.HolderConjugate p'] [r.HolderConjugate r']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (N : ℕ) {η η' : ℕ → Ω → ℝ}
    (hη_mem : ∀ k < N, MemLp (η k) p' μ)
    (_hη'_sm : ∀ k < N, StronglyMeasurable (η' k)) (hη_eq : ∀ k < N, η k =ᵐ[μ] η' k)
    {S : Ω → ℝ} (hS_meas : Measurable S) (hS_nn : ∀ ω, 0 ≤ S ω)
    (hS_ell : seqEllNorm r' (fun k ω ↦ if k < N then η k ω else 0) =ᵐ[μ]
      fun ω ↦ ENNReal.ofReal (S ω))
    (hbuild : ∀ (C : ℝ), 0 < C → C = (eLpNorm S p' μ).toReal →
      ∃ h : ℕ → Ω → ℝ, (∀ k, StronglyMeasurable (h k)) ∧ (∀ k, N ≤ k → h k = 0) ∧
        (∀ ω, seqEllNorm r h ω ≤
          ENNReal.ofReal (S ω ^ (p'.toReal - 1) / C ^ (p'.toReal - 1))) ∧
        (∀ ω, ∑ k ∈ Finset.range N, η' k ω * h k ω = S ω ^ p'.toReal / C ^ (p'.toReal - 1))) :
    ∃ h : ℕ → Ω → ℝ, (∀ k, StronglyMeasurable (h k)) ∧ (∀ k, N ≤ k → h k = 0) ∧
      eSeqEllLpNorm p r μ h ≤ 1 ∧
      ∑ k ∈ Finset.range N, ∫ ω, η k ω * h k ω ∂μ =
        (eSeqEllLpNorm p' r' μ (fun k ω ↦ if k < N then η k ω else 0)).toReal := by
  obtain ⟨hpp, hp_r, hp'_r, hp'_top⟩ := holder_toReal p' hp1 hp_top
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp'0 : p' ≠ 0 := ENNReal.HolderConjugate.ne_zero p' p
  have hS_norm_eq :
      eSeqEllLpNorm p' r' μ (fun k ω ↦ if k < N then η k ω else 0) = eLpNorm S p' μ := by
    rw [eSeqEllLpNorm_def, eLpNorm_congr_ae hS_ell]
    exact eLpNorm_congr_eNorm_ae (ENNReal.measurable_ofReal.comp hS_meas).aestronglyMeasurable
      hS_meas.aestronglyMeasurable (.of_forall fun ω ↦ by
        rw [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hS_nn ω)])
  have hS_mem : MemLp S p' μ := by
    rw [MemLp, ← hS_norm_eq]
    exact eSeqEllLpNorm_trunc_lt_top (ENNReal.HolderConjugate.one_le p' p)
      (ENNReal.HolderConjugate.one_le r' r) N hη_mem
  set C : ℝ := (eLpNorm S p' μ).toReal
  rcases (ENNReal.toReal_nonneg : 0 ≤ C).eq_or_lt with hC0 | hCpos
  · exact ⟨0, fun _ ↦ stronglyMeasurable_zero, fun _ _ ↦ rfl, by simp, by simp [hS_norm_eq, ← hC0]⟩
  obtain ⟨h, hh_sm, hh_supp, hh_ell, hh_sum⟩ := hbuild C hCpos rfl
  have hpow_int : Integrable (fun ω ↦ S ω ^ p'.toReal) μ := by
    have h1 := (integrable_norm_rpow_iff hS_meas.aestronglyMeasurable hp'0 hp'_top).2 hS_mem
    exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hS_nn ω)])
  have hSp_eq : ∫ ω, S ω ^ p'.toReal ∂μ = C ^ p'.toReal := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := μ) hp'0 hp'_top
      hS_meas.aestronglyMeasurable
    have hpow := congrArg (· ^ p'.toReal) he
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hp'_r).ne', ENNReal.rpow_one]
      at hpow
    have hof : ENNReal.ofReal (∫ ω, S ω ^ p'.toReal ∂μ) = ENNReal.ofReal (C ^ p'.toReal) := by
      rw [ofReal_integral_eq_lintegral_ofReal hpow_int (.of_forall fun ω ↦
        Real.rpow_nonneg (hS_nn ω) _)]
      have hl : (∫⁻ ω, ENNReal.ofReal (S ω ^ p'.toReal) ∂μ) = ∫⁻ ω, ‖S ω‖ₑ ^ p'.toReal ∂μ :=
        lintegral_congr fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hS_nn ω),
            ENNReal.ofReal_rpow_of_nonneg (hS_nn ω) (zero_lt_one.trans hp'_r).le]
      rw [hl, ← hpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        (zero_lt_one.trans hp'_r).le, ENNReal.ofReal_toReal hS_mem.eLpNorm_lt_top.ne]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω ↦ Real.rpow_nonneg (hS_nn ω) _)
      (Real.rpow_nonneg hCpos.le _)).1 hof
  have hh_norm : eSeqEllLpNorm p r μ h ≤ 1 := by
    rw [eSeqEllLpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
      (aestronglyMeasurable_seqEllNorm r fun k ↦ (hh_sm k).aestronglyMeasurable)]
    simp only [eNorm_eq_self]
    rw [← ENNReal.rpow_le_rpow_iff (zero_lt_one.trans hp_r), ← ENNReal.rpow_mul,
      one_div_mul_cancel (zero_lt_one.trans hp_r).ne', ENNReal.rpow_one, ENNReal.one_rpow]
    have h1 : ∀ ω, seqEllNorm r h ω ^ p.toReal ≤ ENNReal.ofReal (S ω ^ p'.toReal / C ^ p'.toReal) :=
      fun ω ↦ (ENNReal.rpow_le_rpow (hh_ell ω) (zero_lt_one.trans hp_r).le).trans_eq (by
        rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg (Real.rpow_nonneg (hS_nn ω) _)
            (Real.rpow_nonneg hCpos.le _)) (zero_lt_one.trans hp_r).le]
        congr 1
        rw [Real.div_rpow (Real.rpow_nonneg (hS_nn ω) _) (Real.rpow_nonneg hCpos.le _),
          ← Real.rpow_mul (hS_nn ω), ← Real.rpow_mul hCpos.le, hpp.symm.sub_one_mul_conj])
    refine (lintegral_mono h1).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hpow_int.div_const _)
      (.of_forall fun ω ↦ div_nonneg (Real.rpow_nonneg (hS_nn ω) _) (Real.rpow_nonneg hCpos.le _)),
      integral_div, hSp_eq, div_self (Real.rpow_pos_of_pos hCpos _).ne', ENNReal.ofReal_one]
  refine ⟨h, hh_sm, hh_supp, hh_norm, ?_⟩
  have hint_prod : ∀ k ∈ Finset.range N, Integrable (fun ω ↦ η' k ω * h k ω) μ := fun k hk ↦ by
    have hkN : k < N := Finset.mem_range.1 hk
    have hhk : MemLp (h k) p μ := (eLpNorm_mono_eNorm (hh_sm k).aestronglyMeasurable fun ω ↦ by
      rw [eNorm_eq_self]
      exact enorm_le_seqEllNorm (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le r r')) h k ω
      ).trans_lt (hh_norm.trans_lt ENNReal.one_lt_top)
    exact memLp_mul_integrable ((hη_mem k hkN).ae_eq (hη_eq k hkN)) hhk
  rw [hS_norm_eq]
  calc ∑ k ∈ Finset.range N, ∫ ω, η k ω * h k ω ∂μ
      = ∑ k ∈ Finset.range N, ∫ ω, η' k ω * h k ω ∂μ :=
        Finset.sum_congr rfl fun k hk ↦
          integral_congr_ae ((hη_eq k (Finset.mem_range.1 hk)).mul .rfl)
    _ = ∫ ω, ∑ k ∈ Finset.range N, η' k ω * h k ω ∂μ := (integral_finsetSum _ hint_prod).symm
    _ = ∫ ω, S ω ^ p'.toReal / C ^ (p'.toReal - 1) ∂μ := integral_congr_ae (.of_forall hh_sum)
    _ = C ^ p'.toReal / C ^ (p'.toReal - 1) := by rw [integral_div, hSp_eq]
    _ = C := by rw [← Real.rpow_sub hCpos, sub_sub_cancel, Real.rpow_one]

/-- **Finite-horizon sequence norming lemma** (`1 < p < ∞`, `1 ≤ r < ∞`, including `r = 1`). -/
theorem seqEllNorm_norming_finite {μ : Measure Ω}
    {p p' r r' : ℝ≥0∞} [p.HolderConjugate p'] [r.HolderConjugate r']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hr1 : 1 ≤ r) (hr_top : r ≠ ∞)
    (N : ℕ) {η : ℕ → Ω → ℝ} (hη : ∀ k < N, MemLp (η k) p' μ) :
    ∃ h : ℕ → Ω → ℝ, (∀ k, StronglyMeasurable (h k)) ∧ (∀ k, N ≤ k → h k = 0) ∧
      eSeqEllLpNorm p r μ h ≤ 1 ∧
      ∑ k ∈ Finset.range N, ∫ ω, η k ω * h k ω ∂μ =
        (eSeqEllLpNorm p' r' μ (fun k ω ↦ if k < N then η k ω else 0)).toReal := by
  classical
  cases N with
  | zero =>
    refine ⟨0, fun _ ↦ stronglyMeasurable_zero, fun _ _ ↦ rfl, by simp, ?_⟩
    rw [show (fun (k : ℕ) (_ : Ω) ↦ if k < 0 then η k _ else 0) = 0 from by ext; simp,
      eSeqEllLpNorm_zero, ENNReal.toReal_zero, Finset.sum_range_zero]
  | succ M =>
    set N := M + 1
    obtain ⟨hpp, _, hp'_r, _⟩ := holder_toReal p' hp1 hp_top
    let η' : ℕ → Ω → ℝ := fun k ↦ if hk : k < N then (hη k hk).aestronglyMeasurable.mk (η k) else 0
    have hη'_sm : ∀ k, StronglyMeasurable (η' k) := fun k ↦ by
      dsimp only [η']; split_ifs
      · exact AEStronglyMeasurable.stronglyMeasurable_mk _
      · exact stronglyMeasurable_zero
    have hη_eq : ∀ k < N, η k =ᵐ[μ] η' k := fun k hk ↦ by
      simp only [η', hk, ↓reduceDIte]
      exact (hη k hk).aestronglyMeasurable.ae_eq_mk
    rcases eq_or_lt_of_le hr1 with rfl | hr_gt
    · obtain rfl : r' = ∞ := (ENNReal.HolderConjugate.eq_top_iff_eq_one r' 1).2 rfl
      obtain ⟨S, idx, hSm, hSnn, hSle, hidx_le, hidx_eq, hidx_m⟩ :=
        maxAbsUpTo_aux M η' fun k ↦ (hη'_sm k).measurable
      have hSell : seqEllNorm ∞ (fun k ω ↦ if k < N then η k ω else 0) =ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (S ω) :=
        (seqEllNorm_congr_ae ∞ fun k ↦ by
          by_cases hk : k < N
          · simpa [hk] using hη_eq k hk
          · filter_upwards with ω; simp [η', hk]).trans (.of_forall fun ω ↦
          (seqEllNorm_top _ ω).trans (le_antisymm (iSup_le fun k ↦ by
            by_cases hk : k < N
            · simpa [η', hk, Real.eNorm_eq_ofReal_abs] using
                ENNReal.ofReal_le_ofReal (hSle k (Nat.lt_succ_iff.1 hk) ω)
            · simp [η', hk])
            (by
              dsimp only; rw [← hidx_eq ω, ← Real.eNorm_eq_ofReal_abs]
              exact le_iSup_of_le (idx ω) (by simp))))
      refine seqLp_norming_finish hp1 hp_top N hη (fun k _ ↦ hη'_sm k) hη_eq hSm hSnn hSell
        fun C hCpos _ ↦ ?_
      let h : ℕ → Ω → ℝ := fun k ω ↦ if idx ω = k then
        realSign (η' k ω) * S ω ^ (p'.toReal - 1) / C ^ (p'.toReal - 1) else 0
      refine ⟨h, fun k ↦ ((((measurable_realSign.comp (hη'_sm k).measurable).mul
        (hSm.pow_const _)).div_const _).ite (hidx_m k) measurable_const).stronglyMeasurable,
        fun k hk ↦ funext fun ω ↦ by
          simp only [h, ((hidx_le ω).trans_lt (Nat.lt_of_succ_le hk)).ne, ↓reduceIte]; rfl,
        fun ω ↦ ?_, fun ω ↦ ?_⟩
      · rw [seqEllNorm_one, tsum_eq_single (idx ω) fun k hk ↦ by simp [h, Ne.symm hk]]
        simp only [h, ↓reduceIte, Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hSnn ω) _),
          abs_of_nonneg (Real.rpow_nonneg hCpos.le _)]
        exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (Real.rpow_nonneg (hSnn ω) _)
          (abs_realSign_le_one _)) (Real.rpow_nonneg hCpos.le _)
      · rw [Finset.sum_eq_single (idx ω) (fun k _ hne ↦ by simp [h, hne.symm])
          (fun hmem ↦ absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hidx_le ω))) hmem)]
        simp only [h, ↓reduceIte, mul_div_assoc', ← mul_assoc, mul_realSign, hidx_eq ω]
        rw [← Real.rpow_one_add' (hSnn ω) (by linarith : 1 + (p'.toReal - 1) ≠ 0), add_sub_cancel]
    · obtain ⟨hrr, hr_r, hr'_r, hr'_top⟩ := holder_toReal r' hr_gt hr_top
      have hr'0 : r' ≠ 0 := ENNReal.HolderConjugate.ne_zero r' r
      have hr0 : r ≠ 0 := (zero_lt_one.trans hr_gt).ne'
      let S : Ω → ℝ := fun ω ↦ (∑ k ∈ Finset.range N, |η' k ω| ^ r'.toReal) ^ (1 / r'.toReal)
      have hSm : Measurable S := (Finset.measurable_sum _ fun k _ ↦
        ((continuous_abs.measurable.comp (hη'_sm k).measurable).pow_const _)).pow_const _
      have hSnn : ∀ ω, 0 ≤ S ω := fun ω ↦ Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
      have hSell : seqEllNorm r' (fun k ω ↦ if k < N then η k ω else 0) =ᵐ[μ]
          fun ω ↦ ENNReal.ofReal (S ω) :=
        (seqEllNorm_congr_ae r' fun k ↦ by
          by_cases hk : k < N
          · simpa [hk] using hη_eq k hk
          · filter_upwards with ω; simp [η', hk]).trans (.of_forall fun ω ↦ by
          rw [seqEllNorm_eq_tsum_rpow hr'0 hr'_top, tsum_eq_sum (s := Finset.range N)
            fun k hk ↦ by simp [η', Finset.mem_range.not.1 hk, zero_lt_one.trans hr'_r]]
          have hsum_eq : ∑ k ∈ Finset.range N, ‖η' k ω‖ₑ ^ r'.toReal =
              ∑ k ∈ Finset.range N, ENNReal.ofReal (|η' k ω| ^ r'.toReal) :=
            Finset.sum_congr rfl fun k hk ↦ by
              simp [Real.eNorm_eq_ofReal_abs,
                ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (zero_lt_one.trans hr'_r).le]
          rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _,
            ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (abs_nonneg _) _) (one_div_nonneg.2 (zero_lt_one.trans hr'_r).le)])
      refine seqLp_norming_finish hp1 hp_top N hη (fun k _ ↦ hη'_sm k) hη_eq hSm hSnn hSell
        fun C hCpos _ ↦ ?_
      let h : ℕ → Ω → ℝ := fun k ω ↦ if k < N ∧ S ω ≠ 0 then
        realSign (η' k ω) * |η' k ω| ^ (r'.toReal - 1) * S ω ^ (p'.toReal - r'.toReal) /
          C ^ (p'.toReal - 1) else 0
      have hexp_r : r'.toReal + (p'.toReal - r'.toReal) * r.toReal =
          (p'.toReal - 1) * r.toReal := by
        have h1 : (r'.toReal - 1) * r.toReal = r'.toReal := hrr.symm.sub_one_mul_conj
        linarith
      refine ⟨h, fun k ↦ (((((measurable_realSign.comp (hη'_sm k).measurable).mul
        ((continuous_abs.measurable.comp (hη'_sm k).measurable).pow_const _)).mul
        (hSm.pow_const _)).div_const _).ite ((MeasurableSet.const (k < N)).inter
        (measurableSet_eq_fun hSm measurable_const).compl) measurable_const).stronglyMeasurable,
        fun k hk ↦ funext fun ω ↦ by simp only [h, not_lt.2 hk, false_and, ↓reduceIte]; rfl,
        fun ω ↦ ?_, fun ω ↦ ?_⟩
      · rw [seqEllNorm_eq_tsum_rpow hr0 hr_top]
        by_cases hS0 : S ω = 0
        · simp [h, hS0, zero_lt_one.trans hr_r]
        have hSpos : 0 < S ω := (hSnn ω).lt_of_ne' hS0
        rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
          simp [h, Finset.mem_range.not.1 hk, zero_lt_one.trans hr_r]]
        have hsum_le : ∑ k ∈ Finset.range N, |h k ω| ^ r.toReal ≤
            (S ω ^ (p'.toReal - 1) / C ^ (p'.toReal - 1)) ^ r.toReal := by
          calc ∑ k ∈ Finset.range N, |h k ω| ^ r.toReal
              ≤ ∑ k ∈ Finset.range N, (|η' k ω| ^ (r'.toReal - 1) * S ω ^ (p'.toReal - r'.toReal) /
                  C ^ (p'.toReal - 1)) ^ r.toReal := Finset.sum_le_sum fun k hk ↦ by
                simp only [h, Finset.mem_range.1 hk, hS0, ne_eq, not_false_eq_true, and_self,
                  ↓reduceIte]
                gcongr
                rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
                  abs_of_nonneg (Real.rpow_nonneg hSpos.le _),
                  abs_of_nonneg (Real.rpow_nonneg hCpos.le _)]
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left
                  (Real.rpow_nonneg (abs_nonneg _) _) (abs_realSign_le_one _))
                  (Real.rpow_nonneg hSpos.le _)) (Real.rpow_nonneg hCpos.le _)
            _ = (∑ k ∈ Finset.range N, |η' k ω| ^ r'.toReal) *
                  S ω ^ ((p'.toReal - r'.toReal) * r.toReal) /
                    C ^ ((p'.toReal - 1) * r.toReal) := by
                rw [Finset.sum_mul, Finset.sum_div]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
                    (Real.rpow_nonneg hSpos.le _)) (Real.rpow_nonneg hCpos.le _),
                  Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hSpos.le _),
                  ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hSpos.le,
                  ← Real.rpow_mul hCpos.le, hrr.symm.sub_one_mul_conj]
            _ = S ω ^ r'.toReal * S ω ^ ((p'.toReal - r'.toReal) * r.toReal) /
                  C ^ ((p'.toReal - 1) * r.toReal) := by
                congr 2; rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
                  Real.rpow_nonneg (abs_nonneg _) _),
                  one_div_mul_cancel (zero_lt_one.trans hr'_r).ne', Real.rpow_one]
            _ = (S ω ^ (p'.toReal - 1) / C ^ (p'.toReal - 1)) ^ r.toReal := by
                rw [← Real.rpow_add hSpos, hexp_r, Real.rpow_mul hSpos.le, Real.rpow_mul hCpos.le,
                  Real.div_rpow (Real.rpow_nonneg hSpos.le _) (Real.rpow_nonneg hCpos.le _)]
        simp_rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
          (zero_lt_one.trans hr_r).le]
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _,
          ENNReal.ofReal_rpow_of_nonneg
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
            (one_div_nonneg.2 (zero_lt_one.trans hr_r).le)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) hsum_le (one_div_nonneg.2 (zero_lt_one.trans hr_r).le)
          ).trans_eq ?_)
        rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hSpos.le _)
          (Real.rpow_nonneg hCpos.le _)), mul_one_div_cancel (zero_lt_one.trans hr_r).ne',
          Real.rpow_one]
      · by_cases hS0 : S ω = 0
        · simp [h, hS0, Real.zero_rpow (zero_lt_one.trans hp'_r).ne']
        have hSpos : 0 < S ω := (hSnn ω).lt_of_ne' hS0
        calc ∑ k ∈ Finset.range N, η' k ω * h k ω
            = (∑ k ∈ Finset.range N, |η' k ω| ^ r'.toReal) * S ω ^ (p'.toReal - r'.toReal) /
                C ^ (p'.toReal - 1) := by
              rw [Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp only [h, Finset.mem_range.1 hk, hS0, ne_eq, not_false_eq_true, and_self,
                ↓reduceIte]
              rw [mul_div_assoc', ← mul_assoc, ← mul_assoc, mul_realSign]
              congr 2
              rcases (abs_nonneg (η' k ω)).eq_or_lt with h0 | hpos
              · simp [← h0, Real.zero_rpow (zero_lt_one.trans hr'_r).ne']
              · rw [← Real.rpow_one_add' hpos.le (by linarith : 1 + (r'.toReal - 1) ≠ 0),
                  add_sub_cancel]
          _ = S ω ^ r'.toReal * S ω ^ (p'.toReal - r'.toReal) / C ^ (p'.toReal - 1) := by
              congr 2; rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
                Real.rpow_nonneg (abs_nonneg _) _),
                one_div_mul_cancel (zero_lt_one.trans hr'_r).ne', Real.rpow_one]
          _ = S ω ^ p'.toReal / C ^ (p'.toReal - 1) := by rw [← Real.rpow_add hSpos, add_sub_cancel]

private lemma eSeqEllLpNorm_trunc_le_opNorm_of_single {μ : Measure Ω}
    {p p' r r' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [r.HolderConjugate r']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hr_top : r ≠ ∞)
    (Λ : StrongDual ℝ (SeqLp p r μ)) {η : ℕ → Ω → ℝ}
    (hη_mem : ∀ k, MemLp (η k) p' μ)
    (hη_pair : ∀ (k : ℕ) (u : Lp ℝ p μ), ∫ ω, η k ω * u ω ∂μ = Λ (seqLpSingle μ p r k u))
    (N : ℕ) :
    eSeqEllLpNorm p' r' μ (fun k ω ↦ if k < N then η k ω else 0) ≤ ENNReal.ofReal ‖Λ‖ := by
  have hr1 : 1 ≤ r := Fact.out
  obtain ⟨h, hh_sm, hh_supp, hh_norm, hh_sum⟩ :=
    seqEllNorm_norming_finite (p := p) (p' := p') (r := r) (r' := r') hp1 hp_top hr1 hr_top N
      fun k _ ↦ hη_mem k
  have hh_memLp : ∀ k, MemLp (h k) p μ := fun k ↦
    (eLpNorm_mono_eNorm (hh_sm k).aestronglyMeasurable fun ω ↦ by
      rw [eNorm_eq_self]; exact enorm_le_seqEllNorm (zero_lt_one.trans_le hr1) h k ω).trans_lt
      (hh_norm.trans_lt ENNReal.one_lt_top)
  let hmem : MemSeqLp h p r μ := ⟨fun k ↦ (hh_sm k).aestronglyMeasurable,
    hh_norm.trans_lt ENNReal.one_lt_top⟩
  let h_seq : SeqLp p r μ := SeqLp.ofMem hmem
  have hh_eq : h_seq = ∑ k ∈ Finset.range N, seqLpSingle μ p r k ((hh_memLp k).toLp (h k)) := by
    ext j; refine (SeqLp.coeFn_ofMem hmem j).trans ?_
    have hsum_ae : (∑ k ∈ Finset.range N, seqLpSingle μ p r k ((hh_memLp k).toLp (h k))) j =ᵐ[μ]
        ∑ k ∈ Finset.range N, (if j = k then h k else 0) := by
      induction Finset.range N using Finset.induction_on with
      | empty =>
        filter_upwards [SeqLp.coeFn_zero (p := p) (r := r) (μ := μ) j] with ω hω
        dsimp only [Finset.sum_empty]
        change ⇑((0 : SeqLp p r μ).toFun j) ω = (0 : Ω → ℝ) ω
        exact hω
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine (SeqLp.coeFn_add _ _ j).trans ?_
        filter_upwards [seqLpSingle_apply_ae p r a ((hh_memLp a).toLp (h a)) j,
          (hh_memLp a).coeFn_toLp, ih] with ω h1 h2 h3
        dsimp only [Pi.add_apply] at h1 h3 ⊢
        rw [h1, h3]
        by_cases hj : j = a
        · subst hj; simp [h2]
        · simp [hj]
    refine EventuallyEq.trans ?_ hsum_ae.symm
    by_cases hjN : j < N
    · exact .of_forall fun ω ↦ by
        simp only [Finset.sum_apply, ite_apply]
        rw [Finset.sum_eq_single j (fun k _ hne ↦ by simp [hne.symm])
          (fun hmem' ↦ absurd (Finset.mem_range.2 hjN) hmem')]
        simp
    · exact .of_forall fun ω ↦ by
        rw [hh_supp j (Nat.le_of_not_lt hjN)]
        simp only [Pi.zero_apply, Finset.sum_apply, ite_apply]
        exact (Finset.sum_eq_zero fun k hk ↦ by
          simp only [ite_eq_right_iff]
          exact fun heq ↦ absurd (heq ▸ Finset.mem_range.1 hk) hjN).symm
  have hval : (eSeqEllLpNorm p' r' μ (fun k ω ↦ if k < N then η k ω else 0)).toReal ≤ ‖Λ‖ := by
    rw [← hh_sum]
    have h1 : ∑ k ∈ Finset.range N, ∫ ω, η k ω * h k ω ∂μ = Λ h_seq := by
      rw [hh_eq, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hη_pair k ((hh_memLp k).toLp (h k))]
      exact integral_congr_ae (((hh_memLp k).coeFn_toLp).mono fun ω hω ↦ by dsimp only; rw [← hω])
    rw [h1]
    refine (le_abs_self _).trans ((Λ.le_opNorm h_seq).trans (mul_le_of_le_one_right
      (norm_nonneg _) ?_))
    rw [show ‖h_seq‖ = (eSeqEllLpNorm p r μ h).toReal from SeqLp.norm_ofMem hmem]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hh_norm).trans_eq ENNReal.toReal_one
  rw [← ENNReal.ofReal_toReal
    (eSeqEllLpNorm_trunc_lt_top Fact.out Fact.out N fun k _ ↦ hη_mem k).ne]
  exact ENNReal.ofReal_le_ofReal hval

private lemma eSeqEllLpNorm_eq_iSup_trunc {μ : Measure Ω} {p' r' : ℝ≥0∞}
    (hp'0 : p' ≠ 0) (hp'_top : p' ≠ ∞) (hr'0 : r' ≠ 0)
    {η : ℕ → Ω → ℝ} (hη : ∀ k, StronglyMeasurable (η k)) :
    eSeqEllLpNorm p' r' μ η =
      ⨆ N : ℕ, eSeqEllLpNorm p' r' μ (fun k ω ↦ if k < N then η k ω else 0) := by
  have hiSup : (fun ω ↦ ⨆ N : ℕ, seqEllNorm r' (fun k ω' ↦ if k < N then η k ω' else 0) ω) =
      seqEllNorm r' η := funext fun ω ↦ by
    rcases eq_or_ne r' ∞ with rfl | hr'_top
    · simp only [seqEllNorm_top]
      refine le_antisymm (iSup_le fun N ↦ iSup_le fun k ↦ ?_)
        (iSup_le fun k ↦ le_iSup_of_le (k + 1) (le_iSup_of_le k (by simp)))
      by_cases hk : k < N
      · simpa [hk] using le_iSup (fun j ↦ ‖η j ω‖ₑ) k
      · simp [hk]
    have hr'_pos : 0 < r'.toReal := ENNReal.toReal_pos hr'0 hr'_top
    simp_rw [seqEllNorm_eq_tsum_rpow hr'0 hr'_top]
    rw [← ENNReal.iSup_rpow_of_nonneg (one_div_nonneg.2 hr'_pos.le), ENNReal.tsum_eq_iSup_nat]
    congr 1; refine le_antisymm (iSup_le fun N ↦ le_iSup_of_le N ?_)
      (iSup_le fun N ↦ le_iSup_of_le N ?_) <;>
      · rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
          simp [Finset.mem_range.not.1 hk, hr'_pos]]
        exact Finset.sum_le_sum fun k hk ↦ by simp [Finset.mem_range.1 hk]
  have hmono : ∀ ω, Monotone (fun N : ℕ ↦
      seqEllNorm r' (fun k ω' ↦ if k < N then η k ω' else 0) ω) := fun ω m n hmn ↦ by
    have hpt : ∀ k : ℕ, ‖if k < m then η k ω else 0‖ₑ ≤ ‖if k < n then η k ω else 0‖ₑ := fun k ↦ by
      by_cases hkm : k < m <;> by_cases hkn : k < n <;>
        simp only [hkm, hkn, ↓reduceIte, eNorm_zero, le_refl, zero_le]
      exact absurd (lt_of_lt_of_le hkm hmn) hkn
    rcases eq_or_ne r' 0 with rfl | hr'0'; · simp
    rcases eq_or_ne r' ∞ with rfl | hr'_top
    · simp only [seqEllNorm_top]; exact iSup_mono hpt
    · have hr'_pos : 0 < r'.toReal := ENNReal.toReal_pos hr'0' hr'_top
      simp only [seqEllNorm_eq_tsum_rpow hr'0' hr'_top]
      exact ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow (hpt k) hr'_pos.le)
        (one_div_nonneg.2 hr'_pos.le)
  rw [eSeqEllLpNorm_def, ← hiSup]
  exact eLpNorm_iSup_eq (fun N ↦ measurable_seqEllNorm r' fun k ↦ by
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte]; exact (hη k).measurable
    · simp only [hk, ↓reduceIte]; exact measurable_zero) hmono hp'0 hp'_top

/-- Continuous linear functional on `SeqLp p r μ` induced by `η : SeqLp p' r' μ`. -/
def seqLpDualMap {μ : Measure Ω} (p r p' r' : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    [Fact (1 ≤ p')] [Fact (1 ≤ r')] [p.HolderConjugate p'] [r.HolderConjugate r']
    (η : SeqLp p' r' μ) : StrongDual ℝ (SeqLp p r μ) :=
  LinearMap.mkContinuous
    { toFun := fun ε ↦ ∑' k : ℕ, ∫ ω, η k ω * ε k ω ∂μ
      map_add' := fun ε₁ ε₂ ↦ by
        have h1 := abs_tsum_integral_mul_le_eSeqEllLpNorm η.memSeqLp ε₁.memSeqLp
        have h2 := abs_tsum_integral_mul_le_eSeqEllLpNorm η.memSeqLp ε₂.memSeqLp
        rw [← h1.2.2.1.tsum_add h2.2.2.1]
        refine tsum_congr fun k ↦ (integral_congr_ae (by
          filter_upwards [SeqLp.coeFn_add ε₁ ε₂ k] with ω hω
          change η k ω * ⇑((ε₁ + ε₂).toFun k) ω = _
          rw [hω]; dsimp only [Pi.add_apply]; ring)).trans (integral_add (h1.1 k) (h2.1 k))
      map_smul' := fun c ε ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        refine tsum_congr fun k ↦ (integral_congr_ae (by
          filter_upwards [SeqLp.coeFn_smul c ε k] with ω hω
          change η k ω * ⇑((c • ε).toFun k) ω = _
          rw [hω]; dsimp only [Pi.smul_apply, smul_eq_mul]; ring)).trans (integral_const_mul _ _) }
    ‖η‖ fun ε ↦ by
      have h := abs_tsum_integral_mul_le_eSeqEllLpNorm η.memSeqLp ε.memSeqLp
      change |∑' k : ℕ, ∫ ω, η k ω * ε k ω ∂μ| ≤ ‖η‖ * ‖ε‖
      have hbd : ∑' k : ℕ, ‖∫ ω, η k ω * ε k ω ∂μ‖ ≤ ‖η‖ * ‖ε‖ :=
        (Summable.tsum_le_tsum (fun k ↦ by
          rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs)
          h.2.2.1.norm h.2.1).trans (by simpa only [SeqLp.norm_def] using h.2.2.2)
      exact (norm_tsum_le_tsum_norm h.2.2.1.norm).trans hbd

/-- Linear isometry `SeqLp p' r' μ →ₗᵢ[ℝ] StrongDual ℝ (SeqLp p r μ)` given by `seqLpDualMap`. -/
def seqLpToDual {μ : Measure Ω} (p r p' r' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [r.HolderConjugate r']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hr_top : r ≠ ∞) :
    SeqLp p' r' μ →ₗᵢ[ℝ] StrongDual ℝ (SeqLp p r μ) where
  toFun := seqLpDualMap p r p' r'
  map_add' η₁ η₂ := by
    ext ε
    have h1 := abs_tsum_integral_mul_le_eSeqEllLpNorm η₁.memSeqLp ε.memSeqLp
    have h2 := abs_tsum_integral_mul_le_eSeqEllLpNorm η₂.memSeqLp ε.memSeqLp
    change (∑' k : ℕ, ∫ ω, (η₁ + η₂) k ω * ε k ω ∂μ) =
      (∑' k : ℕ, ∫ ω, η₁ k ω * ε k ω ∂μ) + (∑' k : ℕ, ∫ ω, η₂ k ω * ε k ω ∂μ)
    rw [← h1.2.2.1.tsum_add h2.2.2.1]
    refine tsum_congr fun k ↦ (integral_congr_ae (by
      filter_upwards [SeqLp.coeFn_add η₁ η₂ k] with ω hω
      change ⇑((η₁ + η₂).toFun k) ω * ε k ω = _
      rw [hω]; dsimp only [Pi.add_apply]; ring)).trans (integral_add (h1.1 k) (h2.1 k))
  map_smul' c η := by
    ext ε
    change (∑' k : ℕ, ∫ ω, (c • η) k ω * ε k ω ∂μ) = c * (∑' k : ℕ, ∫ ω, η k ω * ε k ω ∂μ)
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ (integral_congr_ae (by
      filter_upwards [SeqLp.coeFn_smul c η k] with ω hω
      change ⇑((c • η).toFun k) ω * ε k ω = _
      rw [hω]; dsimp only [Pi.smul_apply, smul_eq_mul]; ring)).trans (integral_const_mul _ _)
  norm_map' η := by
    change ‖seqLpDualMap p r p' r' η‖ = ‖η‖
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg η) _) ?_
    obtain ⟨_, _, _, hp'_top⟩ := holder_toReal p' hp1 hp_top
    have hsup := eSeqEllLpNorm_eq_iSup_trunc (μ := μ) (ENNReal.HolderConjugate.ne_zero p' p) hp'_top
      (ENNReal.HolderConjugate.ne_zero r' r) (fun k ↦ (η.toFun k).stronglyMeasurable)
    have hbd : ∀ N : ℕ, eSeqEllLpNorm p' r' μ (fun k ω ↦ if k < N then η k ω else 0) ≤
        ENNReal.ofReal ‖seqLpDualMap p r p' r' η‖ := fun N ↦
      eSeqEllLpNorm_trunc_le_opNorm_of_single hp1 hp_top hr_top (seqLpDualMap p r p' r' η)
        (fun k ↦ η.memLp_coord k) (fun k u ↦ by
          change _ = ∑' j : ℕ, ∫ ω, η j ω * seqLpSingle μ p r k u j ω ∂μ
          have h1 : ∀ j, ∫ ω, η j ω * seqLpSingle μ p r k u j ω ∂μ =
              if j = k then ∫ ω, η k ω * u ω ∂μ else 0 := fun j ↦ by
            by_cases hj : j = k
            · subst hj; simp only [↓reduceIte]; apply integral_congr_ae
              filter_upwards [seqLpSingle_apply_ae p r j u j] with ω hω; simp [hω]
            · simp only [hj, ↓reduceIte]
              rw [integral_congr_ae (by
                filter_upwards [seqLpSingle_apply_ae p r k u j] with ω hω
                change η j ω * seqLpSingle μ p r k u j ω = 0; simp [hω, hj]), integral_zero]
          simp_rw [h1]; simp) N
    rw [SeqLp.norm_def, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _),
      ENNReal.ofReal_toReal η.eSeqEllLpNorm_lt_top'.ne]
    exact (hsup ▸ iSup_le hbd)

theorem seqLpToDual_surjective {μ : Measure Ω} [IsFiniteMeasure μ]
    {p p' r r' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [r.HolderConjugate r']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hr_top : r ≠ ∞) :
    Function.Surjective (seqLpToDual p r p' r' hp1 hp_top hr_top (μ := μ)) := by
  intro Λ
  obtain ⟨hpp, hp_r, hp'_r, hp'_top⟩ := holder_toReal p' hp1 hp_top
  have hr1 : (1 : ℝ≥0∞) ≤ r := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  let η : ℕ → Lp ℝ p' μ := fun k ↦
    (MeasureTheory.Lp.dualEquiv ℝ μ p' p hp1 hp_top).symm (Λ.comp (seqLpSingle μ p r k))
  have hη_pair : ∀ (k : ℕ) (u : Lp ℝ p μ), ∫ ω, η k ω * u ω ∂μ = Λ (seqLpSingle μ p r k u) :=
    fun k u ↦ MeasureTheory.Lp.integral_dualEquiv_symm_mul hp1 hp_top _ u
  have hη_mem : MemSeqLp (fun k ↦ ⇑(η k)) p' r' μ := ⟨fun k ↦ Lp.aestronglyMeasurable (η k), by
    rw [eSeqEllLpNorm_eq_iSup_trunc (ENNReal.HolderConjugate.ne_zero p' p) hp'_top
      (ENNReal.HolderConjugate.ne_zero r' r) fun k ↦ Lp.stronglyMeasurable (η k)]
    exact (iSup_le (eSeqEllLpNorm_trunc_le_opNorm_of_single hp1 hp_top hr_top Λ
      (fun k ↦ Lp.memLp (η k)) hη_pair)).trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨SeqLp.ofMem hη_mem, ContinuousLinearMap.ext fun ε ↦ ?_⟩
  let S_seq : ℕ → SeqLp p r μ := fun N ↦ ∑ k ∈ Finset.range N, seqLpSingle μ p r k (ε.coordLp k)
  have hS_tendsto : Tendsto S_seq atTop (𝓝 ε) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr1).ne'
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hr_top
    have hlint : ∫⁻ ω, seqEllNorm r ε ω ^ p.toReal ∂μ < ⊤ := by
      have hlt := ENNReal.rpow_lt_top_of_nonneg (zero_lt_one.trans hp_r).le
        ε.eSeqEllLpNorm_lt_top'.ne
      rw [eSeqEllLpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (aestronglyMeasurable_seqEllNorm r ε.aestronglyMeasurable_coord), ← ENNReal.rpow_mul,
        one_div_mul_cancel (zero_lt_one.trans hp_r).ne', ENNReal.rpow_one] at hlt
      simpa only [eNorm_eq_self] using hlt
    have hae_fin : ∀ᵐ ω ∂μ, seqEllNorm r ε ω < ⊤ :=
      (ae_lt_top ((measurable_seqEllNorm r fun k ↦ (ε.toFun k).stronglyMeasurable.measurable
        ).pow_const p.toReal) hlint.ne).mono fun ω hω ↦ by
          by_contra! htop; rw [top_le_iff.1 htop,
            ENNReal.top_rpow_of_pos (zero_lt_one.trans hp_r)] at hω; exact hω.false
    let tail : ℕ → Ω → ℝ≥0∞ := fun N ω ↦ seqEllNorm r (fun k ω' ↦ if k < N then 0 else ε k ω') ω
    let F : ℕ → Ω → ℝ := fun N ω ↦ (tail N ω).toReal ^ p.toReal
    have hF_meas : ∀ N, AEStronglyMeasurable (F N) μ := fun N ↦
      ((ENNReal.measurable_toReal.comp (measurable_seqEllNorm r fun k ↦ by
        split_ifs
        · exact measurable_zero
        · exact (ε.toFun k).stronglyMeasurable.measurable)).pow_const
        p.toReal).aestronglyMeasurable
    have hF_dom : Integrable (fun ω ↦ (seqEllNorm r ε ω).toReal ^ p.toReal) μ := by
      have hsm : AEStronglyMeasurable (fun ω ↦ (seqEllNorm r ε ω).toReal) μ :=
        (ENNReal.measurable_toReal.comp (measurable_seqEllNorm r fun k ↦
          (ε.toFun k).stronglyMeasurable.measurable)).aestronglyMeasurable
      have hlt_norm : MemLp (fun ω ↦ (seqEllNorm r ε ω).toReal) p μ :=
        (eLpNorm_mono_eNorm hsm (g := seqEllNorm r ε) fun ω ↦ by
          rw [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_toReal_le).trans_lt
          (by simpa only [eSeqEllLpNorm_def] using ε.eSeqEllLpNorm_lt_top')
      exact ((integrable_norm_rpow_iff hsm hp0 hp_top).2 hlt_norm).congr (.of_forall fun ω ↦
        by simp [Real.norm_of_nonneg ENNReal.toReal_nonneg])
    have htail_le : ∀ N ω, tail N ω ≤ seqEllNorm r ε ω := fun N ω ↦ by
      dsimp only [tail]
      rw [seqEllNorm_eq_tsum_rpow hr0 hr_top, seqEllNorm_eq_tsum_rpow hr0 hr_top]
      exact ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow
        (by split_ifs <;> simp) hr_pos.le) (one_div_nonneg.2 hr_pos.le)
    have hF_bd : ∀ N, ∀ᵐ ω ∂μ, ‖F N ω‖ ≤ (seqEllNorm r ε ω).toReal ^ p.toReal := fun N ↦
      hae_fin.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
        exact Real.rpow_le_rpow ENNReal.toReal_nonneg
          (ENNReal.toReal_mono hω.ne (htail_le N ω)) (zero_lt_one.trans hp_r).le
    have hF_lim : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ F N ω) atTop (𝓝 0) := hae_fin.mono fun ω hω ↦ by
      have hlt_sum : ∑' k : ℕ, ‖ε k ω‖ₑ ^ r.toReal < ⊤ := by
        have hpow := ENNReal.rpow_lt_top_of_nonneg hr_pos.le hω.ne
        rwa [seqEllNorm_eq_tsum_rpow hr0 hr_top, ← ENNReal.rpow_mul,
          one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
      have hsum_r : Summable (fun k ↦ |ε k ω| ^ r.toReal) := by
        have htop_nn : ∑' k : ℕ, ((‖ε k ω‖ₑ ^ r.toReal).toNNReal : ℝ≥0∞) ≠ ⊤ := by
          simpa only [ENNReal.coe_toNNReal ((le_tsum _ _).trans_lt hlt_sum).ne] using hlt_sum.ne
        exact (ENNReal.tsum_coe_ne_top_iff_summable_coe.1 htop_nn).congr fun k ↦ by
          change (‖ε k ω‖ₑ ^ r.toReal).toReal = |ε k ω| ^ r.toReal
          rw [← ENNReal.toReal_rpow, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
      have htail_sum : Tendsto (fun N ↦ ∑' k : ℕ, (if k < N then 0 else |ε k ω| ^ r.toReal))
          atTop (𝓝 0) := by
        have heq : ∀ N, (∑' k : ℕ, if k < N then 0 else |ε k ω| ^ r.toReal) =
            (∑' k : ℕ, |ε k ω| ^ r.toReal) - ∑ k ∈ Finset.range N, |ε k ω| ^ r.toReal := fun N ↦ by
          have hs1 : Summable (fun k ↦ if k < N then |ε k ω| ^ r.toReal else 0) :=
            summable_of_ne_finset_zero (s := Finset.range N) fun k hk ↦
              ite_eq_right_iff.2 fun h ↦ absurd (Finset.mem_range.2 h) hk
          have hs2 : Summable (fun k ↦ if k < N then 0 else |ε k ω| ^ r.toReal) :=
            hsum_r.of_nonneg_of_le
              (fun _ ↦ ite_nonneg le_rfl (Real.rpow_nonneg (abs_nonneg _) _))
              fun k ↦ by split_ifs <;> simp [Real.rpow_nonneg (abs_nonneg _)]
          have hadd := hs1.tsum_add hs2
          rw [tsum_congr fun k ↦ by split_ifs <;> ring,
            tsum_eq_sum (s := Finset.range N) fun k hk ↦ ite_eq_right_iff.2 fun h ↦
              absurd (Finset.mem_range.2 h) hk,
            Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.2 fun h ↦
              absurd (Finset.mem_range.1 hk) h] at hadd
          linarith
        simp_rw [heq]
        simpa only [sub_self] using (tendsto_const_nhds (x := ∑' k : ℕ, |ε k ω| ^ r.toReal)).sub
          hsum_r.hasSum.tendsto_sum_nat
      have htoReal : Tendsto (fun N ↦ (tail N ω).toReal) atTop (𝓝 0) := by
        have hEq : ∀ N, (tail N ω).toReal =
            (∑' k : ℕ, (if k < N then 0 else |ε k ω| ^ r.toReal)) ^ (1 / r.toReal) := fun N ↦ by
          dsimp only [tail]
          rw [seqEllNorm_eq_tsum_rpow hr0 hr_top, ← ENNReal.toReal_rpow]
          congr 1
          have hs2 : Summable (fun k ↦ if k < N then 0 else |ε k ω| ^ r.toReal) :=
            hsum_r.of_nonneg_of_le
              (fun _ ↦ ite_nonneg le_rfl (Real.rpow_nonneg (abs_nonneg _) _))
              fun k ↦ by split_ifs <;> simp [Real.rpow_nonneg (abs_nonneg _)]
          have hof := ENNReal.ofReal_tsum_of_nonneg
            (fun _ ↦ ite_nonneg le_rfl (Real.rpow_nonneg (abs_nonneg _) _)) hs2
          have htsum_eq : ∑' k : ℕ, ‖if k < N then 0 else ε k ω‖ₑ ^ r.toReal =
              ∑' k : ℕ, ENNReal.ofReal (if k < N then 0 else |ε k ω| ^ r.toReal) :=
            tsum_congr fun k ↦ by
              by_cases hk : k < N
              · simp [hk, hr_pos]
              · simp [hk, Real.eNorm_eq_ofReal_abs,
                  ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
          rw [htsum_eq, ← hof, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦
            ite_nonneg le_rfl (Real.rpow_nonneg (abs_nonneg _) _))]
        simpa only [Real.zero_rpow (one_div_pos.2 hr_pos).ne'] using
          (htail_sum.rpow_const (Or.inr (one_div_pos.2 hr_pos).le)).congr fun N ↦ (hEq N).symm
      simpa only [Real.zero_rpow (zero_lt_one.trans hp_r).ne'] using
        htoReal.rpow_const (Or.inr (zero_lt_one.trans hp_r).le)
    have hint_lim : Tendsto (fun N ↦ ∫ ω, F N ω ∂μ) atTop (𝓝 0) := by
      simpa only [integral_zero] using
        tendsto_integral_of_dominated_convergence _ hF_meas hF_dom hF_bd hF_lim
    have hnorm_eq : ∀ N, ‖S_seq N - ε‖ ^ p.toReal = ∫ ω, F N ω ∂μ := fun N ↦ by
      rw [norm_sub_rev (S_seq N) ε, SeqLp.norm_def]
      have hsub_ae : ∀ k, (ε - S_seq N) k =ᵐ[μ] (fun ω ↦ if k < N then 0 else ε k ω) := fun k ↦ by
        refine (SeqLp.coeFn_sub ε (S_seq N) k).trans ?_
        have hS_ae : (S_seq N) k =ᵐ[μ] (fun ω ↦ if k < N then ε k ω else 0) := by
          induction N with
          | zero =>
            filter_upwards [SeqLp.coeFn_zero (p := p) (r := r) (μ := μ) k] with ω hω
            simpa [S_seq] using hω
          | succ m ih =>
            simp only [S_seq, Finset.sum_range_succ]
            refine (SeqLp.coeFn_add _ _ k).trans ((ih.add (seqLpSingle_apply_ae p r m
              (ε.coordLp m) k)).trans ?_)
            by_cases hkm : k < m
            · filter_upwards with ω; simp [hkm, hkm.trans (Nat.lt_succ_self m), hkm.ne]
            · rcases eq_or_lt_of_le (Nat.le_of_not_lt hkm) with rfl | hmk
              · filter_upwards [ε.coeFn_coordLp m] with ω hω; simp [Nat.lt_succ_self m, hω]
              · filter_upwards with ω
                simp [Nat.not_lt_of_ge hmk.le, Nat.not_lt_of_ge (Nat.succ_le_of_lt hmk), hmk.ne']
        filter_upwards [hS_ae] with ω hω; dsimp only [Pi.sub_apply]; rw [hω]; split_ifs <;> ring
      rw [eSeqEllLpNorm_congr_ae p r hsub_ae, eSeqEllLpNorm_def, ENNReal.toReal_rpow,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (aestronglyMeasurable_seqEllNorm r fun k ↦
          by by_cases hk : k < N
             · simp only [hk, ↓reduceIte]; exact aestronglyMeasurable_const
             · simpa [hk] using ε.aestronglyMeasurable_coord k),
        ← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hp_r).ne', ENNReal.rpow_one]
      have hof : ∫⁻ ω, (tail N ω) ^ p.toReal ∂μ = ∫⁻ ω, ENNReal.ofReal (F N ω) ∂μ :=
        lintegral_congr_ae (hae_fin.mono fun ω hω ↦ by
          have hfin : tail N ω < ⊤ := (htail_le N ω).trans_lt hω
          dsimp only [F]
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (zero_lt_one.trans hp_r).le,
            ENNReal.ofReal_toReal hfin.ne])
      have hint_F : Integrable (F N) μ := hF_dom.mono (hF_meas N)
        (by filter_upwards [hF_bd N] with ω hω; exact hω.trans (le_abs_self _))
      simpa only [eNorm_eq_self] using (congrArg ENNReal.toReal hof).trans (by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_F
          (.of_forall fun ω ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _),
          ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)])
    have hinv := (hint_lim.congr fun N ↦ (hnorm_eq N).symm).rpow_const
      (Or.inr (one_div_pos.2 (zero_lt_one.trans hp_r)).le)
    refine hinv.congr (fun N ↦ ?_) |>.trans_eq (by
      simp [Real.zero_rpow (inv_ne_zero (zero_lt_one.trans hp_r).ne')])
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel (zero_lt_one.trans hp_r).ne',
      Real.rpow_one]
  have hpair_eq : ∀ N : ℕ, Λ (S_seq N) =
      seqLpToDual p r p' r' hp1 hp_top hr_top (SeqLp.ofMem hη_mem) (S_seq N) := fun N ↦ by
    simp only [S_seq, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← hη_pair k (ε.coordLp k)]
    change _ = ∑' j : ℕ, ∫ ω, (SeqLp.ofMem hη_mem) j ω * (seqLpSingle μ p r k (ε.coordLp k)) j ω ∂μ
    have hterm : ∀ j : ℕ, ∫ ω, (SeqLp.ofMem hη_mem) j ω *
        (seqLpSingle μ p r k (ε.coordLp k)) j ω ∂μ =
        if j = k then ∫ ω, η k ω * ε.coordLp k ω ∂μ else 0 := fun j ↦ by
      by_cases hj : j = k
      · subst hj; simp only [↓reduceIte]
        apply integral_congr_ae
        filter_upwards [SeqLp.coeFn_ofMem hη_mem j,
          seqLpSingle_apply_ae p r j (ε.coordLp j) j] with ω h1 h2
        rw [h1, h2]; simp
      · rw [integral_congr_ae (by
          filter_upwards [seqLpSingle_apply_ae p r k (ε.coordLp k) j] with ω hω
          change (SeqLp.ofMem hη_mem) j ω * seqLpSingle μ p r k (ε.coordLp k) j ω = 0
          simp [hω, hj]), integral_zero]
        simp [hj]
    simp_rw [hterm]; simp
  have h1 : Tendsto (fun N ↦ seqLpToDual p r p' r' hp1 hp_top hr_top (SeqLp.ofMem hη_mem)
      (S_seq N)) atTop (𝓝 (Λ ε)) :=
    ((Λ.continuous.tendsto ε).comp hS_tendsto).congr fun N ↦ hpair_eq N
  have h2 : Tendsto (fun N ↦ seqLpToDual p r p' r' hp1 hp_top hr_top (SeqLp.ofMem hη_mem)
      (S_seq N)) atTop (𝓝 (seqLpToDual p r p' r' hp1 hp_top hr_top (SeqLp.ofMem hη_mem) ε)) :=
    ((seqLpToDual p r p' r' hp1 hp_top hr_top (SeqLp.ofMem hη_mem)).continuous.tendsto ε).comp
      hS_tendsto
  exact tendsto_nhds_unique h2 h1

/-- **Weisz Lemma 2.9**: for $1 < p < \infty$ and $1 \le r < \infty$ with Hölder conjugates
$p', r'$, the pairing `(η, ε) ↦ ∑' k, ∫ ω, η k ω * ε k ω ∂μ` defines an isometric isomorphism
`SeqLp p' r' μ ≃ₗᵢ[ℝ] StrongDual ℝ (SeqLp p r μ)`. -/
def seqLpDualEquiv {μ : Measure Ω} [IsFiniteMeasure μ] (p r p' r' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [r.HolderConjugate r']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hr_top : r ≠ ∞) :
    SeqLp p' r' μ ≃ₗᵢ[ℝ] StrongDual ℝ (SeqLp p r μ) :=
  LinearIsometryEquiv.ofSurjective (seqLpToDual p r p' r' hp1 hp_top hr_top)
    (seqLpToDual_surjective hp1 hp_top hr_top)

theorem seqLpDualEquiv_apply {μ : Measure Ω} [IsFiniteMeasure μ] (p r p' r' : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ r)] [Fact (1 ≤ p')] [Fact (1 ≤ r')]
    [p.HolderConjugate p'] [r.HolderConjugate r']
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hr_top : r ≠ ∞)
    (η : SeqLp p' r' μ) (ε : SeqLp p r μ) :
    seqLpDualEquiv p r p' r' hp1 hp_top hr_top η ε = ∑' k : ℕ, ∫ ω, η k ω * ε k ω ∂μ := by
  rw [seqLpDualEquiv, LinearIsometryEquiv.coe_ofSurjective]; rfl

end SeqLpDual

end MeasureTheory
