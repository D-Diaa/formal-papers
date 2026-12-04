/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Concentration.BernoulliProcess.Defs

import PaperLib.Probability.Concentration.TalagrandCorollaries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Bernoulli Process Concentration and Independent-Copy Maximal Bounds

Talagrand concentration about the mean for countable suprema of shifted canonical Bernoulli
processes on $\ell^2(\Lambda)$, a Gaussian layer-cake union bound for finite maxima of
sub-Gaussian variables, and the resulting independent-copy maximal bound, together with
non-vacuity and sharpness witnesses on $\ell^2(\mathbb{N})$.

1. **Measurability and concentration** (`\label{thm:bp-concentration}`): for countable $\Lambda$
   and countable nonempty $B$, $S(\omega) = \sup_{t \in B} (a_t + X_{z(t)}(\omega))$ is
   measurable (`measurable_iSup_add_bernoulliRV`). Whenever $S$ is almost surely finite and
   $\|z(t)\|_2 \le \sigma$ for all $t \in B$, $S$ is integrable (`integrable_iSup_add_bernoulliRV`)
   and satisfies $\mathbb{P}_\Lambda(|S - \mathbb{E}[S]| \ge u) = 0$ when $\sigma = 0$
   (`measureReal_abs_iSup_sub_integral_ge_eq_zero`) and
   $\mathbb{P}_\Lambda(|S - \mathbb{E}[S]| \ge u) \le 2\exp(-u^2 / (C_{\mathrm{conc}}\sigma^2))$
   when $\sigma > 0$ (`measureReal_abs_iSup_sub_integral_ge_le`), with
   $C_{\mathrm{conc}} = 1024$.
2. **Layer-cake union bound** (`\label{cor:bp-concentration-copies}`(ii)):
   `integral_sup'_posPart_le_of_gaussian_tail` bounds
   $\mathbb{E}[\max_{p \in I} \max(Z_p, 0)] \le 3\sqrt{C}\,\sigma\sqrt{\log |I|}$ for
   $|I| \ge 2$.
3. **Independent-copy maximal bound** (`\label{cor:bp-concentration-copies}`(i)):
   `integral_sup'_iSup_add_bernoulliRV_le` bounds
   $\mathbb{E}[\max_{q < m} \sup_{t \in B} (H_t + X_{z(t)}^{(q)})] \le
   \mathbb{E}[\sup_{t \in B} (H_t + X_{z(t)})] + C_{\mathrm{copy}}\,\sigma\sqrt{\log m}$
   with $C_{\mathrm{copy}} = 3\sqrt{C_{\mathrm{conc}}} = 96$.
4. **Witnesses on $\ell^2(\mathbb{N})$**: private non-vacuous concentration and two-copy
   sharpness witnesses showing the strict increment $1/2 < 3/4$.

## Main declarations

* `PaperLib.ProbabilityTheory.bernoulliConcConst`, `bernoulliConcConst_def`,
  `bernoulliConcConst_pos`, `PaperLib.ProbabilityTheory.bernoulliCopyConst`,
  `bernoulliCopyConst_def`, `bernoulliCopyConst_pos`, `bernoulliCopyConst_eq`.
* `PaperLib.ProbabilityTheory.measurePreserving_rademacherSeq_restrict`,
  `PaperLib.ProbabilityTheory.measurable_iSup_add_bernoulliRV`,
  `PaperLib.ProbabilityTheory.integrable_iSup_add_bernoulliRV`,
  `PaperLib.ProbabilityTheory.measureReal_abs_iSup_sub_integral_ge_eq_zero`,
  `PaperLib.ProbabilityTheory.measureReal_abs_iSup_sub_integral_ge_le`,
  `PaperLib.ProbabilityTheory.bernoulli_iSup_concentration`.
* `PaperLib.ProbabilityTheory.integral_sup'_posPart_le_of_gaussian_tail`,
  `PaperLib.ProbabilityTheory.integral_sup'_iSup_add_bernoulliRV_le`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Universal Concentration and Copy-Bound Constants -/

section Constants

/-- Universal Gaussian-tail denominator constant `C_conc = 1024` for Bernoulli process
concentration (`\label{thm:bp-concentration}`). -/
def bernoulliConcConst : ℝ := 1024

/-- Definitional unfolding of `bernoulliConcConst`. -/
theorem bernoulliConcConst_def : bernoulliConcConst = 1024 := by
  rfl

/-- Positivity of `bernoulliConcConst`. -/
theorem bernoulliConcConst_pos : 0 < bernoulliConcConst := by
  rw [bernoulliConcConst_def]
  norm_num

/-- Universal constant `C_copy = 3 * √C_conc` (`= 96`) in the independent-copy maximal bound
(`\label{cor:bp-concentration-copies}`). -/
noncomputable def bernoulliCopyConst : ℝ := 3 * Real.sqrt bernoulliConcConst

/-- Definitional unfolding of `bernoulliCopyConst`. -/
theorem bernoulliCopyConst_def : bernoulliCopyConst = 3 * Real.sqrt bernoulliConcConst := by
  rfl

/-- Exact numerical value `bernoulliCopyConst = 96`. -/
theorem bernoulliCopyConst_eq : bernoulliCopyConst = 96 := by
  rw [bernoulliCopyConst_def, bernoulliConcConst_def,
    show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Positivity of `bernoulliCopyConst`. -/
theorem bernoulliCopyConst_pos : 0 < bernoulliCopyConst := by
  rw [bernoulliCopyConst_eq]
  norm_num

end Constants

/-! ### 2. Restriction to Finite Coordinates and Countable-Supremum Measurability -/

section MeasurabilityAndRestriction

/-- Restricting `RademacherSeq Λ` to any finite coordinate subset `I : Finset Λ` preserves measure
from `rademacherSeqMeasure Λ` to the finite product of `TauCeti.Probability.rademacherMeasure`. -/
theorem measurePreserving_rademacherSeq_restrict {Λ : Type*} (I : Finset Λ) :
    MeasurePreserving (fun ω : RademacherSeq Λ ↦ fun i : I ↦ ω i.1)
      (rademacherSeqMeasure Λ) (Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure) :=
  ⟨Finset.measurable_restrict I, by
    rw [rademacherSeqMeasure_def]
    exact Measure.infinitePi_map_restrict (fun _ : Λ ↦ TauCeti.Probability.rademacherMeasure)⟩

private lemma integral_comp_of_measurePreserving {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hmp : MeasurePreserving φ μ ν) {f : β → ℝ} (hf : Measurable f) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  have h := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

private lemma measurable_finset_sup' {α B : Type*} [MeasurableSpace α]
    (F : Finset B) (hF : F.Nonempty) (f : B → α → ℝ) (hf : ∀ t ∈ F, Measurable (f t)) :
    Measurable fun ω ↦ F.sup' hF fun t ↦ f t ω := by
  refine Finset.Nonempty.cons_induction (fun t ht ↦ ht t (Finset.mem_singleton_self t))
    (fun t s hts hs ih hmem ↦ ?_) hF hf
  have heq : (fun ω ↦ (Finset.cons t s hts).sup' (Finset.cons_nonempty hts) fun u ↦ f u ω) =
      fun ω ↦ max (f t ω) (s.sup' hs fun u ↦ f u ω) :=
    funext fun ω ↦ by rw [Finset.sup'_cons]
  rw [heq]
  exact (hmem t (Finset.mem_cons_self t s)).max (ih fun u hu ↦ hmem u (Finset.mem_cons_of_mem hu))

private lemma integrable_finset_sup' {α B : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Finset B) (hF : F.Nonempty) (f : B → α → ℝ)
    (hi : ∀ t ∈ F, Integrable (f t) μ) :
    Integrable (fun ω ↦ F.sup' hF fun t ↦ f t ω) μ := by
  refine Finset.Nonempty.cons_induction (fun t ht ↦ ht t (Finset.mem_singleton_self t))
    (fun t s hts hs ih hmem ↦ ?_) hF hi
  have heq : (fun ω ↦ (Finset.cons t s hts).sup' (Finset.cons_nonempty hts) fun u ↦ f u ω) =
      fun ω ↦ (f t ω + s.sup' hs (fun u ↦ f u ω) +
        |f t ω - s.sup' hs (fun u ↦ f u ω)|) / 2 := by
    ext ω
    rw [Finset.sup'_cons hs]
    rcases le_total (f t ω) (s.sup' hs fun u ↦ f u ω) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
  have ih' := ih fun u hu ↦ hmem u (Finset.mem_cons_of_mem hu)
  have ht' := hmem t (Finset.mem_cons_self t s)
  rw [heq]
  exact (((ht'.add ih').add (ht'.sub ih').abs)).div_const 2

private lemma measurable_iSup_countable {α B : Type*} [MeasurableSpace α]
    [Countable B] [Nonempty B] (f : B → α → ℝ) (hf : ∀ t, Measurable (f t)) :
    Measurable fun x ↦ ⨆ t : B, f t x := by
  let t₀ : B := Classical.arbitrary B
  let A : Set α := {x | BddAbove (Set.range fun t : B ↦ f t x)}
  have hA_eq : A = ⋃ M : ℕ, ⋂ t : B, {x | f t x ≤ (M : ℝ)} := by
    ext x
    simp only [A, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨C, hC⟩; obtain ⟨M, hM⟩ := exists_nat_ge C
      exact ⟨M, fun t ↦ (hC ⟨t, rfl⟩).trans hM⟩
    · rintro ⟨M, hM⟩; exact ⟨(M : ℝ), by rintro _ ⟨t, rfl⟩; exact hM t⟩
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun t ↦
      measurableSet_le (hf t) measurable_const
  let g : α → ℝ := fun x ↦ (⨆ t : B, ENNReal.ofReal (f t x - f t₀ x)).toReal + f t₀ x
  have hg_meas : Measurable g :=
    (Measurable.ennreal_toReal
      (Measurable.iSup fun t ↦ ENNReal.measurable_ofReal.comp ((hf t).sub (hf t₀)))).add (hf t₀)
  have h_eq : (fun x ↦ ⨆ t : B, f t x) = A.indicator g := by
    ext x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      have hbdd : BddAbove (Set.range fun t : B ↦ f t x) := hx
      set S : ℝ := ⨆ t : B, f t x
      set M : ℝ≥0∞ := ⨆ t : B, ENNReal.ofReal (f t x - f t₀ x)
      have hM_le : M ≤ ENNReal.ofReal (S - f t₀ x) := iSup_le fun t ↦
        ENNReal.ofReal_le_ofReal (sub_le_sub_right (le_ciSup hbdd t) _)
      have hM_ne_top : M ≠ ⊤ := (hM_le.trans_lt ENNReal.ofReal_lt_top).ne
      have h1 : M.toReal ≤ S - f t₀ x :=
        ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr (le_ciSup hbdd t₀)) hM_le
      have h2 : S - f t₀ x ≤ M.toReal := by
        refine sub_le_iff_le_add.mpr (ciSup_le fun t ↦ ?_)
        have hle := (ENNReal.ofReal_le_iff_le_toReal hM_ne_top).mp
          (le_iSup (fun s : B ↦ ENNReal.ofReal (f s x - f t₀ x)) t)
        linarith
      dsimp only [g]; linarith
    · rw [Set.indicator_of_notMem hx]
      exact Real.iSup_of_not_bddAbove hx
  rw [h_eq]
  exact hg_meas.indicator hA_meas

/-- Measurability of the countable supremum `ω ↦ ⨆ t : B, (a t + bernoulliRV (z t) ω)` on
`RademacherSeq Λ`. -/
@[fun_prop]
theorem measurable_iSup_add_bernoulliRV {Λ B : Type*} [Countable Λ] [Countable B] [Nonempty B]
    (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2) :
    Measurable fun ω : RademacherSeq Λ ↦ ⨆ t : B, (a t + bernoulliRV (z t) ω) :=
  measurable_iSup_countable (fun t ω ↦ a t + bernoulliRV (z t) ω) fun t ↦
    measurable_const.add (measurable_bernoulliRV (z t))

end MeasurabilityAndRestriction

/-! ### 3. Talagrand Concentration for Countable Suprema of Shifted Bernoulli Processes -/

section Concentration

private lemma summable_sq_lp {ι : Type*} (t : lp (fun _ : ι ↦ ℝ) 2) :
    Summable fun i ↦ t i ^ 2 := by
  simpa [Real.rpow_two] using (lp.memℓp t).summable (by norm_num)

private lemma tsum_sq_lp {ι : Type*} (t : lp (fun _ : ι ↦ ℝ) 2) :
    ∑' i, t i ^ 2 = ‖t‖ ^ 2 := by
  simpa [Real.rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) t).symm

private lemma abs_finset_sup'_sub_le {B : Type*} (F : Finset B) (hF : F.Nonempty)
    (a b : B → ℝ) :
    |F.sup' hF a - F.sup' hF b| ≤ ∑ t ∈ F, |a t - b t| := by
  have h_one : ∀ u v : B → ℝ, F.sup' hF u - F.sup' hF v ≤ ∑ t ∈ F, |u t - v t| := fun u v ↦ by
    obtain ⟨t₀, ht₀, hsup⟩ := Finset.exists_mem_eq_sup' hF u
    have hv : v t₀ ≤ F.sup' hF v := Finset.le_sup' v ht₀
    have hab : u t₀ - v t₀ ≤ ∑ t ∈ F, |u t - v t| :=
      (le_abs_self _).trans
        (Finset.single_le_sum (f := fun t ↦ |u t - v t|) (fun _ _ ↦ abs_nonneg _) ht₀)
    linarith
  refine abs_sub_le_iff.mpr ⟨h_one a b, (h_one b a).trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)⟩
  exact abs_sub_comm _ _

private lemma four_exp_256_absorb {p u σ : ℝ} (hp : p ≤ 1)
    (hbound : p ≤ 4 * Real.exp (-(u ^ 2) / (256 * σ ^ 2))) (hσ : 0 < σ) :
    p ≤ 2 * Real.exp (-(u ^ 2) / (bernoulliConcConst * σ ^ 2)) := by
  rw [bernoulliConcConst_def]
  by_cases hsmall : u ^ 2 ≤ 512 * Real.log 2 * σ ^ 2
  · have hexp_ge : -(1 / 2 : ℝ) * Real.log 2 ≤ -(u ^ 2) / (1024 * σ ^ 2) := by
      rw [show -(1 / 2 : ℝ) * Real.log 2 = -(Real.log 2 / 2) by ring, neg_div, neg_le_neg_iff,
        div_le_div_iff₀ (by positivity) zero_lt_two]
      linarith
    have hrt2 : (1 : ℝ) ≤ 2 * Real.exp (-(1 / 2 : ℝ) * Real.log 2) := by
      have hsq : (1 : ℝ) ^ 2 ≤ (2 * Real.exp (-(1 / 2 : ℝ) * Real.log 2)) ^ 2 := by
        rw [one_pow, mul_pow, ← Real.exp_nat_mul,
          show (2 : ℕ) * (-(1 / 2 : ℝ) * Real.log 2) = -Real.log 2 by push_cast; ring,
          Real.exp_neg, Real.exp_log two_pos]
        norm_num
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * Real.log 2)]
    exact hp.trans (hrt2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_ge)
      zero_le_two))
  · push Not at hsmall
    have hlog_le : Real.log 2 ≤ 3 * u ^ 2 / (1024 * σ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
      nlinarith [hlog_nn]
    have hexp_half : Real.exp (-(3 * u ^ 2 / (1024 * σ ^ 2))) ≤ 1 / 2 :=
      (Real.exp_le_exp.mpr (neg_le_neg hlog_le)).trans_eq (by
        rw [Real.exp_neg, Real.exp_log two_pos, one_div])
    have hsplit : 4 * Real.exp (-(u ^ 2) / (256 * σ ^ 2)) =
        (2 * Real.exp (-(3 * u ^ 2 / (1024 * σ ^ 2)))) *
          (2 * Real.exp (-(u ^ 2) / (1024 * σ ^ 2))) := by
      rw [show (2 * Real.exp (-(3 * u ^ 2 / (1024 * σ ^ 2)))) *
          (2 * Real.exp (-(u ^ 2) / (1024 * σ ^ 2))) =
          4 * (Real.exp (-(3 * u ^ 2 / (1024 * σ ^ 2))) *
            Real.exp (-(u ^ 2) / (1024 * σ ^ 2))) by ring, ← Real.exp_add]
      congr 2; ring
    have hmul : (2 * Real.exp (-(3 * u ^ 2 / (1024 * σ ^ 2)))) *
        (2 * Real.exp (-(u ^ 2) / (1024 * σ ^ 2))) ≤
        1 * (2 * Real.exp (-(u ^ 2) / (1024 * σ ^ 2))) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private lemma finset_rademacher_box_concentration {Λ B : Type*}
    (F : Finset B) (hF : F.Nonempty) (I : Finset Λ)
    (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2)
    {σ : ℝ} (hσ : 0 < σ) (hz : ∀ t, ‖z t‖ ≤ σ) {u : ℝ} (hu : 0 ≤ u) :
    (Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure).real
      {x : I → ℝ |
        u ≤ |(F.sup' hF fun t ↦ a t + ∑ i : I, z t i.1 * x i) -
          ∫ y : I → ℝ, (F.sup' hF fun t ↦ a t + ∑ i : I, z t i.1 * y i)
            ∂(Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure)|} ≤
      4 * Real.exp (-(u ^ 2) / (256 * σ ^ 2)) := by
  let f : (I → ℝ) → ℝ := fun x ↦ F.sup' hF fun t ↦ a t + ∑ i : I, z t i.1 * x i
  have hf_meas : Measurable f := measurable_finset_sup' F hF
    (fun t (x : I → ℝ) ↦ a t + ∑ i : I, z t i.1 * x i)
    fun t _ ↦ measurable_const.add
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  have hf_conv : ConvexOn ℝ (Set.univ.pi fun _ : I ↦ Set.Icc (-1 : ℝ) 1) f := by
    refine ⟨convex_pi fun _ _ ↦ convex_Icc _ _, fun x _ y _ c d hc hd hcd ↦ ?_⟩
    refine Finset.sup'_le hF _ fun t ht ↦ ?_
    have hsum : ∑ i : I, z t i.1 * (c • x + d • y) i =
        c * ∑ i : I, z t i.1 * x i + d * ∑ i : I, z t i.1 * y i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
        (Finset.sum_congr rfl fun i _ ↦ by ring)
    have hlin : a t + ∑ i : I, z t i.1 * (c • x + d • y) i =
        c * (a t + ∑ i : I, z t i.1 * x i) + d * (a t + ∑ i : I, z t i.1 * y i) := by
      linear_combination -(a t) * hcd + hsum
    rw [hlin]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun s ↦ a s + ∑ i : I, z s i.1 * x i) ht) hc)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun s ↦ a s + ∑ i : I, z s i.1 * y i) ht) hd)
  have hf_lip_one : ∀ t : B, ∀ x y : I → ℝ,
      ∑ i : I, z t i.1 * (x i - y i) ≤ σ * Real.sqrt (∑ i : I, (x i - y i) ^ 2) := by
    intro t x y
    have hcs : (∑ i : I, z t i.1 * (x i - y i)) ^ 2 ≤
        (∑ i : I, z t i.1 ^ 2) * (∑ i : I, (x i - y i) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ z t i.1) (fun i ↦ x i - y i)
    have hz_sum : ∑ i : I, z t i.1 ^ 2 ≤ σ ^ 2 := by
      calc ∑ i : I, z t i.1 ^ 2 = ∑ i ∈ I, z t i ^ 2 := Finset.sum_attach I fun i ↦ z t i ^ 2
        _ ≤ ∑' i, z t i ^ 2 := (summable_sq_lp (z t)).sum_le_tsum I fun _ _ ↦ sq_nonneg _
        _ = ‖z t‖ ^ 2 := tsum_sq_lp (z t)
        _ ≤ σ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hz t) 2
    have hsq_le : (∑ i : I, z t i.1 * (x i - y i)) ^ 2 ≤
        (σ * Real.sqrt (∑ i : I, (x i - y i) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hcs.trans (mul_le_mul_of_nonneg_right hz_sum (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact (le_abs_self _).trans
      ((Real.sqrt_sq_eq_abs _).symm.trans_le ((Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (by positivity))))
  have hf_lip_dir : ∀ x y : I → ℝ,
      f x - f y ≤ σ * Real.sqrt (∑ i : I, (x i - y i) ^ 2) := fun x y ↦ by
    obtain ⟨t, ht, hsup⟩ := Finset.exists_mem_eq_sup' hF fun t ↦ a t + ∑ i : I, z t i.1 * x i
    have hyt : a t + ∑ i : I, z t i.1 * y i ≤ f y :=
      Finset.le_sup' (fun s ↦ a s + ∑ i : I, z s i.1 * y i) ht
    have hdiff : f x - f y ≤ ∑ i : I, z t i.1 * (x i - y i) := by
      dsimp only [f] at hsup ⊢
      rw [hsup]
      have hsub : (a t + ∑ i : I, z t i.1 * x i) - (a t + ∑ i : I, z t i.1 * y i) =
          ∑ i : I, z t i.1 * (x i - y i) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      linarith
    exact hdiff.trans (hf_lip_one t x y)
  have hf_lip : ∀ x ∈ Set.univ.pi (fun _ : I ↦ Set.Icc (-1 : ℝ) 1),
      ∀ y ∈ Set.univ.pi (fun _ : I ↦ Set.Icc (-1 : ℝ) 1),
        |f x - f y| ≤ σ * Real.sqrt (∑ i : I, (x i - y i) ^ 2) := fun x _ y _ ↦
    abs_sub_le_iff.mpr ⟨hf_lip_dir x y, (hf_lip_dir y x).trans_eq (by
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ by ring)⟩
  have hsupp : ∀ _ : I, ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure,
      x ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ by
    have hae := TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (μ := TauCeti.Probability.rademacherMeasure) (ε := id) Measure.map_id
    filter_upwards [hae] with x hx
    rcases hx with rfl | rfl <;> constructor <;> norm_num
  have htal := talagrand_convex_lipschitz_mean_two_sided
    (fun _ : I ↦ TauCeti.Probability.rademacherMeasure) (a := fun _ ↦ -1) (b := fun _ ↦ 1)
    (D := 2) (L := σ) hsupp zero_lt_two (fun _ ↦ by norm_num) hf_meas hf_conv hf_lip hσ hu
  simpa only [show (64 : ℝ) * σ ^ 2 * 2 ^ 2 = 256 * σ ^ 2 by ring] using htal

private lemma finset_rademacher_sup'_concentration {Λ B : Type*}
    (F : Finset B) (hF : F.Nonempty) (I : Finset Λ)
    (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2)
    {σ : ℝ} (hσ : 0 < σ) (hz : ∀ t, ‖z t‖ ≤ σ) {u : ℝ} (hu : 0 ≤ u) :
    (rademacherSeqMeasure Λ).real
      {ω : RademacherSeq Λ |
        u ≤ |(F.sup' hF fun t ↦ a t + ∑ i ∈ I, z t i * ω i) -
          ∫ y : RademacherSeq Λ, (F.sup' hF fun t ↦ a t + ∑ i ∈ I, z t i * y i)
            ∂(rademacherSeqMeasure Λ)|} ≤
      2 * Real.exp (-(u ^ 2) / (bernoulliConcConst * σ ^ 2)) := by
  let φ : RademacherSeq Λ → (I → ℝ) := fun ω i ↦ ω i.1
  have hmp : MeasurePreserving φ (rademacherSeqMeasure Λ)
      (Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure) :=
    measurePreserving_rademacherSeq_restrict I
  let f : (I → ℝ) → ℝ := fun x ↦ F.sup' hF fun t ↦ a t + ∑ i : I, z t i.1 * x i
  have hf_eq : ∀ ω : RademacherSeq Λ,
      (F.sup' hF fun t ↦ a t + ∑ i ∈ I, z t i * ω i) = f (φ ω) := fun ω ↦ by
    dsimp only [f, φ]; congr 1; ext t; congr 1
    exact (Finset.sum_attach I fun i ↦ z t i * ω i).symm
  have hf_meas : Measurable f := measurable_finset_sup' F hF
    (fun t (x : I → ℝ) ↦ a t + ∑ i : I, z t i.1 * x i)
    fun t _ ↦ measurable_const.add
      (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  have hint_eq : (∫ y : RademacherSeq Λ, (F.sup' hF fun t ↦ a t + ∑ i ∈ I, z t i * y i)
      ∂(rademacherSeqMeasure Λ)) =
      ∫ y : I → ℝ, f y ∂(Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure) := by
    rw [show (fun y : RademacherSeq Λ ↦ F.sup' hF fun t ↦ a t + ∑ i ∈ I, z t i * y i) =
      fun y ↦ f (φ y) from funext hf_eq]
    exact integral_comp_of_measurePreserving hmp hf_meas
  let S_box : Set (I → ℝ) := {x : I → ℝ | u ≤ |f x -
    ∫ y : I → ℝ, f y ∂(Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure)|}
  have hpre : {ω : RademacherSeq Λ |
      u ≤ |(F.sup' hF fun t ↦ a t + ∑ i ∈ I, z t i * ω i) -
        ∫ y : RademacherSeq Λ, (F.sup' hF fun t ↦ a t + ∑ i ∈ I, z t i * y i)
          ∂(rademacherSeqMeasure Λ)|} = φ ⁻¹' S_box := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, S_box]; rw [hf_eq ω, hint_eq]
  have hms : MeasurableSet S_box :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hf_meas.sub_const _))
  have hmap_val : (rademacherSeqMeasure Λ) (φ ⁻¹' S_box) =
      (Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure) S_box := by
    rw [← Measure.map_apply hmp.measurable hms, hmp.map_eq]
  have hset_eq : (rademacherSeqMeasure Λ).real
      {ω : RademacherSeq Λ |
        u ≤ |(F.sup' hF fun t ↦ a t + ∑ i ∈ I, z t i * ω i) -
          ∫ y : RademacherSeq Λ, (F.sup' hF fun t ↦ a t + ∑ i ∈ I, z t i * y i)
            ∂(rademacherSeqMeasure Λ)|} =
      (Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure).real S_box := by
    rw [hpre, Measure.real, Measure.real, hmap_val]
  rw [hset_eq]
  have hp1 : (Measure.pi fun _ : I ↦ TauCeti.Probability.rademacherMeasure).real S_box ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  exact four_exp_256_absorb hp1 (finset_rademacher_box_concentration F hF I a z hσ hz hu) hσ

private lemma le_exp_neg_sq_div_of_forall_lt {A v t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t, 0 ≤ t → t < t₀ → A ≤ Real.exp (-(t ^ 2) / v)) :
    A ≤ Real.exp (-(t₀ ^ 2) / v) := by
  let seq : ℕ → ℝ := fun n ↦ t₀ * (1 - 1 / ((n : ℝ) + 2))
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have hrhs : Tendsto (fun n ↦ Real.exp (-(seq n ^ 2) / v)) atTop
      (𝓝 (Real.exp (-(t₀ ^ 2) / v))) :=
    ((show Continuous (fun u : ℝ ↦ Real.exp (-(u ^ 2) / v)) by fun_prop).tendsto t₀).comp
      (by simpa [seq] using tendsto_const_nhds.mul h1)
  refine ge_of_tendsto hrhs (Eventually.of_forall fun n ↦ ?_)
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hflt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hpos).mpr (by linarith)
  exact h (seq n) (mul_nonneg ht₀.le (by linarith)) (by nlinarith [div_pos zero_lt_one hpos])

private lemma measureReal_abs_sub_ge_le_of_tendsto_inMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    {m : ℕ → ℝ} {mg v : ℝ} (_hv : 0 < v)
    (h_conv : ∀ δ > 0, Tendsto (fun n ↦ μ.real {ω | δ ≤ |f n ω - g ω|}) atTop (𝓝 0))
    (h_mean : Tendsto m atTop (𝓝 mg))
    (h_tail : ∀ n, ∀ s ≥ 0, μ.real {ω | s ≤ |f n ω - m n|} ≤ 2 * Real.exp (-(s ^ 2) / v))
    {u : ℝ} (hu : 0 ≤ u) :
    μ.real {ω | u ≤ |g ω - mg|} ≤ 2 * Real.exp (-(u ^ 2) / v) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · calc μ.real {ω | 0 ≤ |g ω - mg|} ≤ 1 :=
          (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      _ ≤ 2 * Real.exp (-(0 ^ 2) / v) := by norm_num
  have hlt : ∀ t, 0 ≤ t → t < u → μ.real {ω | u ≤ |g ω - mg|} ≤ 2 * Real.exp (-(t ^ 2) / v) := by
    intro t ht htu
    let ε : ℝ := u - t
    have hε : 0 < ε := sub_pos.mpr htu
    have h_ev : ∀ᶠ n in atTop, |m n - mg| ≤ ε / 2 :=
      (h_mean.eventually (Metric.ball_mem_nhds mg (half_pos hε))).mono fun n hn ↦
        (Real.dist_eq _ _ ▸ hn).le
    have h_le_lim : ∀ᶠ n in atTop,
        μ.real {ω | u ≤ |g ω - mg|} ≤
          2 * Real.exp (-(t ^ 2) / v) + μ.real {ω | ε / 2 ≤ |f n ω - g ω|} := by
      filter_upwards [h_ev] with n hn
      have hsub : {ω | u ≤ |g ω - mg|} ⊆
          {ω | t ≤ |f n ω - m n|} ∪ {ω | ε / 2 ≤ |f n ω - g ω|} := by
        intro ω hω; by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
        have htri : |g ω - mg| ≤ |f n ω - g ω| + |f n ω - m n| + |m n - mg| := by
          have h1 := abs_sub_le (g ω) (f n ω) (m n)
          have h2 := abs_sub_le (g ω) (m n) mg
          rw [abs_sub_comm (g ω) (f n ω)] at h1; linarith
        have h_eps : u = t + ε := by dsimp only [ε]; ring
        linarith [show u ≤ |g ω - mg| from hω, hn, hnot.1, hnot.2, h_eps]
      exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add (h_tail n t ht) le_rfl))
    have h_rhs : Tendsto (fun n ↦ 2 * Real.exp (-(t ^ 2) / v) + μ.real {ω | ε / 2 ≤ |f n ω - g ω|})
        atTop (𝓝 (2 * Real.exp (-(t ^ 2) / v))) := by
      simpa using tendsto_const_nhds.add (h_conv (ε / 2) (half_pos hε))
    exact ge_of_tendsto h_rhs h_le_lim
  have hdiv : μ.real {ω | u ≤ |g ω - mg|} / 2 ≤ Real.exp (-(u ^ 2) / v) :=
    le_exp_neg_sq_div_of_forall_lt hu_pos fun t ht htu ↦
      (div_le_iff₀ zero_lt_two).mpr (by linarith [hlt t ht htu])
  linarith

private lemma integrable_sup'_add_bernoulliRV {Λ B : Type*} [Countable Λ]
    (F : Finset B) (hF : F.Nonempty) (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2) :
    Integrable (fun ω : RademacherSeq Λ ↦ F.sup' hF fun t ↦ a t + bernoulliRV (z t) ω)
      (rademacherSeqMeasure Λ) :=
  integrable_finset_sup' F hF (fun t ω ↦ a t + bernoulliRV (z t) ω)
    fun t _ ↦ (integrable_const (a t)).add (integrable_bernoulliRV (z t))

private lemma integrable_sup'_add_sum {Λ B : Type*}
    (F : Finset B) (hF : F.Nonempty) (I : Finset Λ) (a : B → ℝ) (c : B → Λ → ℝ) :
    Integrable (fun ω : RademacherSeq Λ ↦ F.sup' hF fun t ↦ a t + ∑ i ∈ I, c t i * ω i)
      (rademacherSeqMeasure Λ) := by
  refine Finset.Nonempty.cons_induction (fun t ↦ ?_) (fun t s hts hs ih ↦ ?_) hF
  · exact (integrable_const (a t)).add (integrable_finsetSum I fun i _ ↦
      (integrable_eval_rademacherSeq Λ i).const_mul (c t i))
  · have heq : (fun ω : RademacherSeq Λ ↦
        (Finset.cons t s hts).sup' (Finset.cons_nonempty hts) fun u ↦ a u + ∑ i ∈ I, c u i * ω i) =
        fun ω ↦ ((a t + ∑ i ∈ I, c t i * ω i) + (s.sup' hs fun u ↦ a u + ∑ i ∈ I, c u i * ω i) +
          |(a t + ∑ i ∈ I, c t i * ω i) - (s.sup' hs fun u ↦ a u + ∑ i ∈ I, c u i * ω i)|) / 2 := by
      ext ω; rw [Finset.sup'_cons hs]
      rcases le_total (a t + ∑ i ∈ I, c t i * ω i)
          (s.sup' hs fun u ↦ a u + ∑ i ∈ I, c u i * ω i) with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    rw [heq]
    have ht' : Integrable (fun ω : RademacherSeq Λ ↦ a t + ∑ i ∈ I, c t i * ω i)
        (rademacherSeqMeasure Λ) :=
      (integrable_const (a t)).add (integrable_finsetSum I fun i _ ↦
        (integrable_eval_rademacherSeq Λ i).const_mul (c t i))
    exact ((ht'.add ih).add (ht'.sub ih).abs).div_const 2

private lemma tendsto_finset_sum_zero {B : Type*} (F : Finset B) (u : B → ℕ → ℝ)
    (hu : ∀ t ∈ F, Tendsto (u t) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ t ∈ F, u t k) atTop (𝓝 0) := by
  classical
  induction F using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    simpa only [zero_add] using (hu x (Finset.mem_insert_self x s)).add
      (ih fun t ht ↦ hu t (Finset.mem_insert_of_mem ht))

private lemma tendsto_integral_abs_bernoulliRV_sub_exhaustion {Λ : Type*} [Countable Λ]
    (E : ℕ → Finset Λ) (hE_mono : Monotone E) (hE_cov : ⋃ n, (E n : Set Λ) = Set.univ)
    (w : lp (fun _ : Λ ↦ ℝ) 2) :
    Tendsto (fun k ↦ ∫ ω : RademacherSeq Λ,
        |bernoulliRV w ω - ∑ i ∈ E k, w i * ω i| ∂(rademacherSeqMeasure Λ)) atTop (𝓝 0) := by
  have hS_meas : ∀ k, Measurable (fun ω : RademacherSeq Λ ↦ ∑ i ∈ E k, w i * ω i) := fun k ↦
    Finset.measurable_sum (E k) fun i _ ↦ (measurable_const_mul (w i)).comp (measurable_pi_apply i)
  have htend_fin : Tendsto E atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    classical
    have hex : ∃ N, s ⊆ E N := by
      induction s using Finset.induction with
      | empty => exact ⟨0, Finset.empty_subset _⟩
      | @insert x s' _ ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        have hx : x ∈ ⋃ k, (E k : Set Λ) := hE_cov.symm ▸ Set.mem_univ x
        obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp hx
        exact ⟨max N₁ N₂, Finset.insert_subset_iff.mpr
          ⟨hE_mono (le_max_right N₁ N₂) hN₂, hN₁.trans (hE_mono (le_max_left N₁ N₂))⟩⟩
    obtain ⟨N, hN⟩ := hex
    exact ⟨N, fun k hk ↦ hN.trans (hE_mono hk)⟩
  have hL2 : Tendsto (fun k ↦ ∫ ω : RademacherSeq Λ,
      (bernoulliRV w ω - ∑ i ∈ E k, w i * ω i) ^ 2 ∂(rademacherSeqMeasure Λ)) atTop (𝓝 0) := by
    have hsub_eq : (fun k ↦ ∫ ω : RademacherSeq Λ,
        (bernoulliRV w ω - ∑ i ∈ E k, w i * ω i) ^ 2 ∂(rademacherSeqMeasure Λ)) =
        fun k ↦ ‖w‖ ^ 2 - ∑ i ∈ E k, w i ^ 2 :=
      funext fun k ↦ integral_sq_bernoulliRV_sub_sum w (E k)
    rw [hsub_eq, ← sub_self (‖w‖ ^ 2)]
    refine (tendsto_const_nhds (x := ‖w‖ ^ 2)).sub ?_
    rw [← tsum_sq_lp w]
    exact (summable_sq_lp w).hasSum.comp htend_fin
  have hle_L2 : ∀ k, ∫ ω : RademacherSeq Λ,
        |bernoulliRV w ω - ∑ i ∈ E k, w i * ω i| ∂(rademacherSeqMeasure Λ) ≤
      Real.sqrt (∫ ω : RademacherSeq Λ,
        (bernoulliRV w ω - ∑ i ∈ E k, w i * ω i) ^ 2 ∂(rademacherSeqMeasure Λ)) := fun k ↦ by
    let d : RademacherSeq Λ → ℝ := fun ω ↦ bernoulliRV w ω - ∑ i ∈ E k, w i * ω i
    have hd_int : Integrable d (rademacherSeqMeasure Λ) := (integrable_bernoulliRV w).sub
      (integrable_finsetSum (E k) fun i _ ↦ (integrable_eval_rademacherSeq Λ i).const_mul (w i))
    have hS_sq : Integrable (fun ω : RademacherSeq Λ ↦ (∑ i ∈ E k, w i * ω i) ^ 2)
        (rademacherSeqMeasure Λ) := by
      refine Integrable.mono' (integrable_const ((∑ i ∈ E k, |w i|) ^ 2))
        ((hS_meas k).pow_const 2).aestronglyMeasurable ?_
      have hae : ∀ᵐ ω ∂(rademacherSeqMeasure Λ), ∀ i ∈ E k, |ω i| = 1 :=
        (ae_ball_iff (E k).countable_toSet).mpr fun i _ ↦ ae_abs_eval_rademacherSeq_eq_one Λ i
      filter_upwards [hae] with ω hω
      rw [Real.norm_eq_abs, abs_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) 2
      exact Finset.sum_congr rfl fun i hi ↦ by rw [abs_mul, hω i hi, mul_one]
    have hd_sq : Integrable (fun ω ↦ d ω ^ 2) (rademacherSeqMeasure Λ) :=
      ((memLp_two_bernoulliRV w).sub
        ((memLp_two_iff_integrable_sq (hS_meas k).aestronglyMeasurable).mpr hS_sq)).integrable_sq
    let c : ℝ := ∫ ω, |d ω| ∂(rademacherSeqMeasure Λ)
    have hquad : 0 ≤ ∫ ω, (|d ω| - c) ^ 2 ∂(rademacherSeqMeasure Λ) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hint_mid : Integrable (fun ω ↦ 2 * c * |d ω|) (rademacherSeqMeasure Λ) :=
      hd_int.abs.const_mul (2 * c)
    have hint_sub : Integrable (fun ω ↦ d ω ^ 2 - 2 * c * |d ω|) (rademacherSeqMeasure Λ) :=
      hd_sq.sub hint_mid
    have hsplit : (∫ ω, (|d ω| - c) ^ 2 ∂(rademacherSeqMeasure Λ)) =
        ∫ ω, d ω ^ 2 ∂(rademacherSeqMeasure Λ) - 2 * c * c + c ^ 2 := by
      have hexp : (fun ω ↦ (|d ω| - c) ^ 2) = fun ω ↦ (d ω ^ 2 - 2 * c * |d ω|) + c ^ 2 := by
        ext ω; rw [sub_sq, sq_abs]; ring
      rw [hexp, integral_add hint_sub (integrable_const (c ^ 2)),
        integral_sub hd_sq hint_mid, integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul]
    rw [hsplit] at hquad
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (∫ ω : RademacherSeq Λ,
      (bernoulliRV w ω - ∑ i ∈ E k, w i * ω i) ^ 2 ∂(rademacherSeqMeasure Λ))) atTop (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).comp hL2
    rw [Real.sqrt_zero] at hc
    exact hc
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hle_L2 hsqrt

private lemma finset_bernoulliRV_sup'_concentration_of_exhaustion {Λ B : Type*} [Countable Λ]
    (E : ℕ → Finset Λ) (hE_mono : Monotone E) (hE_cov : ⋃ n, (E n : Set Λ) = Set.univ)
    (F : Finset B) (hF : F.Nonempty) (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2)
    {σ : ℝ} (hσ : 0 < σ) (hz : ∀ t, ‖z t‖ ≤ σ) {u : ℝ} (hu : 0 ≤ u) :
    (rademacherSeqMeasure Λ).real
      {ω : RademacherSeq Λ |
        u ≤ |(F.sup' hF fun t ↦ a t + bernoulliRV (z t) ω) -
          ∫ y : RademacherSeq Λ, (F.sup' hF fun t ↦ a t + bernoulliRV (z t) y)
            ∂(rademacherSeqMeasure Λ)|} ≤
      2 * Real.exp (-(u ^ 2) / (bernoulliConcConst * σ ^ 2)) := by
  have hsum_lim : Tendsto (fun k ↦ ∑ t ∈ F, ∫ ω : RademacherSeq Λ,
      |bernoulliRV (z t) ω - ∑ i ∈ E k, z t i * ω i| ∂(rademacherSeqMeasure Λ)) atTop (𝓝 0) :=
    tendsto_finset_sum_zero F _ fun t _ ↦
      tendsto_integral_abs_bernoulliRV_sub_exhaustion E hE_mono hE_cov (z t)
  have hfg_l1 : Tendsto (fun k ↦ ∫ ω : RademacherSeq Λ,
      |(F.sup' hF fun t ↦ a t + ∑ i ∈ E k, z t i * ω i) -
        (F.sup' hF fun t ↦ a t + bernoulliRV (z t) ω)| ∂(rademacherSeqMeasure Λ))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hsum_lim
    have hint_t : ∀ t ∈ F, Integrable
        (fun ω : RademacherSeq Λ ↦ |bernoulliRV (z t) ω - ∑ i ∈ E k, z t i * ω i|)
        (rademacherSeqMeasure Λ) := fun t _ ↦
      ((integrable_bernoulliRV (z t)).sub (integrable_finsetSum (E k) fun i _ ↦
        (integrable_eval_rademacherSeq Λ i).const_mul (z t i))).abs
    calc ∫ ω : RademacherSeq Λ, |(F.sup' hF fun t ↦ a t + ∑ i ∈ E k, z t i * ω i) -
          (F.sup' hF fun t ↦ a t + bernoulliRV (z t) ω)| ∂(rademacherSeqMeasure Λ)
        ≤ ∫ ω : RademacherSeq Λ, ∑ t ∈ F, |bernoulliRV (z t) ω - ∑ i ∈ E k, z t i * ω i|
            ∂(rademacherSeqMeasure Λ) := by
          refine integral_mono
            ((integrable_sup'_add_sum F hF (E k) a (fun t i ↦ z t i)).sub
              (integrable_sup'_add_bernoulliRV F hF a z)).abs
            (integrable_finsetSum F hint_t) fun ω ↦ ?_
          refine (abs_finset_sup'_sub_le F hF _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
          rw [show (a t + ∑ i ∈ E k, z t i * ω i) - (a t + bernoulliRV (z t) ω) =
            -(bernoulliRV (z t) ω - ∑ i ∈ E k, z t i * ω i) by ring, abs_neg]
      _ = ∑ t ∈ F, ∫ ω : RademacherSeq Λ, |bernoulliRV (z t) ω - ∑ i ∈ E k, z t i * ω i|
            ∂(rademacherSeqMeasure Λ) :=
          integral_finsetSum F hint_t
  have h_conv : ∀ δ > 0, Tendsto (fun k ↦ (rademacherSeqMeasure Λ).real
      {ω : RademacherSeq Λ | δ ≤ |(F.sup' hF fun t ↦ a t + ∑ i ∈ E k, z t i * ω i) -
        (F.sup' hF fun t ↦ a t + bernoulliRV (z t) ω)|}) atTop (𝓝 0) := by
    intro δ hδ
    have hmarkov : ∀ k, (rademacherSeqMeasure Λ).real
        {ω : RademacherSeq Λ | δ ≤ |(F.sup' hF fun t ↦ a t + ∑ i ∈ E k, z t i * ω i) -
          (F.sup' hF fun t ↦ a t + bernoulliRV (z t) ω)|} ≤
        (∫ ω : RademacherSeq Λ, |(F.sup' hF fun t ↦ a t + ∑ i ∈ E k, z t i * ω i) -
          (F.sup' hF fun t ↦ a t + bernoulliRV (z t) ω)| ∂(rademacherSeqMeasure Λ)) / δ :=
      fun k ↦ (le_div_iff₀ hδ).mpr (by
        rw [mul_comm]
        exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          ((integrable_sup'_add_sum F hF (E k) a (fun t i ↦ z t i)).sub
            (integrable_sup'_add_bernoulliRV F hF a z)).abs δ)
    have hdiv : Tendsto (fun k ↦ (∫ ω : RademacherSeq Λ,
        |(F.sup' hF fun t ↦ a t + ∑ i ∈ E k, z t i * ω i) -
          (F.sup' hF fun t ↦ a t + bernoulliRV (z t) ω)| ∂(rademacherSeqMeasure Λ)) / δ)
        atTop (𝓝 0) := by
      rw [← zero_div δ]; exact hfg_l1.div_const δ
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) hmarkov hdiv
  have h_mean : Tendsto (fun k ↦ ∫ y : RademacherSeq Λ,
      (F.sup' hF fun t ↦ a t + ∑ i ∈ E k, z t i * y i) ∂(rademacherSeqMeasure Λ)) atTop
      (𝓝 (∫ y : RademacherSeq Λ,
        (F.sup' hF fun t ↦ a t + bernoulliRV (z t) y) ∂(rademacherSeqMeasure Λ))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hfg_l1
    rw [← integral_sub (integrable_sup'_add_sum F hF (E k) a (fun t i ↦ z t i))
      (integrable_sup'_add_bernoulliRV F hF a z), Real.norm_eq_abs]
    exact abs_integral_le_integral_abs
  exact measureReal_abs_sub_ge_le_of_tendsto_inMeasure
    (mul_pos bernoulliConcConst_pos (sq_pos_of_pos hσ)) h_conv h_mean
    (fun k s hs ↦ finset_rademacher_sup'_concentration F hF (E k) a z hσ hz hs) hu

private lemma iSup_eq_const_of_norm_le_zero {Λ B : Type*} [Countable Λ]
    (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2) (hz : ∀ t, ‖z t‖ ≤ 0) (ω : RademacherSeq Λ) :
    (⨆ t : B, (a t + bernoulliRV (z t) ω)) = ⨆ t : B, a t := by
  have hz0 : ∀ t, z t = 0 := fun t ↦ norm_le_zero_iff.mp (hz t)
  congr 1; ext t
  rw [hz0 t, bernoulliRV_zero, add_zero]

private lemma exhaustion_of_countable_nonempty (B : Type*) [Countable B] [Nonempty B] :
    ∃ F : ℕ → Finset B, (∀ n, (F n).Nonempty) ∧ Monotone F ∧ (∀ t : B, ∃ n, t ∈ F n) := by
  classical
  obtain ⟨u, hu⟩ := exists_surjective_nat B
  refine ⟨fun n ↦ (Finset.range (n + 1)).image u, fun n ↦ ?_, fun m n hmn ↦ ?_, fun t ↦ ?_⟩
  · exact ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.zero_lt_succ n))⟩
  · exact Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))
  · obtain ⟨n, hn⟩ := hu t
    exact ⟨n, Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hn⟩⟩

private lemma integrable_and_tendsto_exhaustion_pos {Λ B : Type*}
    [Countable Λ] [Countable B] [Nonempty B]
    (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2)
    (hfin : ∀ᵐ ω ∂(rademacherSeqMeasure Λ),
      BddAbove (Set.range fun t : B ↦ a t + bernoulliRV (z t) ω))
    {σ : ℝ} (hσ : 0 < σ) (hz : ∀ t, ‖z t‖ ≤ σ) :
    Integrable (fun ω : RademacherSeq Λ ↦ ⨆ t : B, (a t + bernoulliRV (z t) ω))
      (rademacherSeqMeasure Λ) ∧
    ∃ F : ℕ → Finset B, ∃ hF : ∀ n, (F n).Nonempty,
      (∀ᵐ ω ∂(rademacherSeqMeasure Λ),
        Tendsto (fun n ↦ (F n).sup' (hF n) fun t ↦ a t + bernoulliRV (z t) ω) atTop
          (𝓝 (⨆ t : B, (a t + bernoulliRV (z t) ω)))) ∧
      Tendsto (fun n ↦ ∫ y, ((F n).sup' (hF n) fun t ↦ a t + bernoulliRV (z t) y)
        ∂(rademacherSeqMeasure Λ)) atTop
        (𝓝 (∫ y, (⨆ t : B, (a t + bernoulliRV (z t) y)) ∂(rademacherSeqMeasure Λ))) := by
  classical
  let μ := rademacherSeqMeasure Λ
  obtain ⟨F, hF, hF_mono, hF_cov⟩ := exhaustion_of_countable_nonempty B
  let S : RademacherSeq Λ → ℝ := fun ω ↦ ⨆ t : B, (a t + bernoulliRV (z t) ω)
  let Sn : ℕ → RademacherSeq Λ → ℝ := fun n ω ↦
    (F n).sup' (hF n) fun t ↦ a t + bernoulliRV (z t) ω
  have hSn_meas : ∀ n, Measurable (Sn n) := fun n ↦
    measurable_finset_sup' (F n) (hF n) (fun t ω ↦ a t + bernoulliRV (z t) ω)
      fun t _ ↦ measurable_const.add (measurable_bernoulliRV (z t))
  have hSn_int : ∀ n, Integrable (Sn n) μ := fun n ↦
    integrable_sup'_add_bernoulliRV (F n) (hF n) a z
  have hSn_mono : ∀ m n, m ≤ n → ∀ ω, Sn m ω ≤ Sn n ω := fun m n hmn ω ↦
    Finset.sup'_le (hF m) _ fun t ht ↦
      Finset.le_sup' (fun s ↦ a s + bernoulliRV (z s) ω) (hF_mono hmn ht)
  have hae_le : ∀ n, ∀ᵐ ω ∂μ, Sn n ω ≤ S ω := fun n ↦ by
    filter_upwards [hfin] with ω hbdd
    exact Finset.sup'_le (hF n) _ fun t _ ↦ le_ciSup hbdd t
  have hae_tend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Sn n ω) atTop (𝓝 (S ω)) := by
    filter_upwards [hfin] with ω hbdd
    refine tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨t, ht⟩ := (lt_ciSup_iff hbdd).mp hy
      obtain ⟨N, hN⟩ := hF_cov t
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      exact ht.trans_le (Finset.le_sup' (fun s ↦ a s + bernoulliRV (z s) ω) (hF_mono hn hN))
    · exact Eventually.of_forall fun n ↦
        (Finset.sup'_le (hF n) _ fun t _ ↦ le_ciSup hbdd t).trans_lt hy
  have hM0_ex : ∃ M₀ : ℕ, (3 / 4 : ℝ) ≤ μ.real {ω | S ω ≤ (M₀ : ℝ)} := by
    have ht : Tendsto (fun m : ℕ ↦ μ.real {ω | S ω ≤ (m : ℝ)}) atTop
        (𝓝 (μ.real (⋃ m : ℕ, {ω | S ω ≤ (m : ℝ)}))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp
        (tendsto_measure_iUnion_atTop fun m n hmn ω hω ↦
          show S ω ≤ (n : ℝ) from le_trans hω (by exact_mod_cast hmn))
    have huniv : (⋃ m : ℕ, {ω | S ω ≤ (m : ℝ)}) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge (S ω)
    rw [huniv, probReal_univ] at ht
    obtain ⟨M₀, hM₀⟩ := (ht.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1))).exists
    exact ⟨M₀, hM₀.le⟩
  obtain ⟨M₀, hM₀⟩ := hM0_ex
  have hSn_upper_prob : ∀ n, (3 / 4 : ℝ) ≤ μ.real {ω | Sn n ω ≤ (M₀ : ℝ)} := fun n ↦ by
    refine hM₀.trans ?_
    have hsub : {ω | S ω ≤ (M₀ : ℝ)} ∩ {ω | Sn n ω ≤ S ω} ⊆ {ω | Sn n ω ≤ (M₀ : ℝ)} :=
      fun ω ⟨h1, h2⟩ ↦ show Sn n ω ≤ (M₀ : ℝ) from le_trans h2 h1
    have hnull : μ {ω | Sn n ω ≤ S ω}ᶜ = 0 := ae_iff.mp (hae_le n)
    have heq_m : μ.real {ω | S ω ≤ (M₀ : ℝ)} =
        μ.real ({ω | S ω ≤ (M₀ : ℝ)} ∩ {ω | Sn n ω ≤ S ω}) := by
      have h1 : {ω | S ω ≤ (M₀ : ℝ)} ⊆
          ({ω | S ω ≤ (M₀ : ℝ)} ∩ {ω | Sn n ω ≤ S ω}) ∪ {ω | Sn n ω ≤ S ω}ᶜ := fun ω hω ↦ by
        by_cases h : Sn n ω ≤ S ω; exacts [Or.inl ⟨hω, h⟩, Or.inr h]
      simp [Measure.real, le_antisymm (measure_mono Set.inter_subset_left)
        ((measure_mono h1).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero])))]
    rw [heq_m]; exact measureReal_mono hsub
  let K : ℝ := Real.sqrt (bernoulliConcConst * σ ^ 2 * Real.log 16)
  have hK_tail : ∀ n, μ.real {ω | K ≤ |Sn n ω - ∫ y, Sn n y ∂μ|} < 1 / 4 := fun n ↦ by
    have hbd := finset_bernoulliRV_sup'_concentration_of_exhaustion (canonicalExhaustion Λ)
      (canonicalExhaustion_mono Λ) (iUnion_canonicalExhaustion Λ)
      (F n) (hF n) a z hσ hz (Real.sqrt_nonneg _ : 0 ≤ K)
    have hK_sq : K ^ 2 = bernoulliConcConst * σ ^ 2 * Real.log 16 :=
      Real.sq_sqrt (mul_pos (mul_pos bernoulliConcConst_pos (sq_pos_of_pos hσ))
        (Real.log_pos (by norm_num))).le
    rw [hK_sq, show -(bernoulliConcConst * σ ^ 2 * Real.log 16) / (bernoulliConcConst * σ ^ 2) =
      -Real.log 16 by field_simp [bernoulliConcConst_pos.ne', hσ.ne'],
      Real.exp_neg, Real.exp_log (by norm_num)] at hbd
    linarith
  have hm_upper : ∀ n, ∫ y, Sn n y ∂μ ≤ (M₀ : ℝ) + K := fun n ↦ by
    by_contra hgt; push Not at hgt
    have hsub : {ω | Sn n ω ≤ (M₀ : ℝ)} ⊆ {ω | K ≤ |Sn n ω - ∫ y, Sn n y ∂μ|} := fun ω hω ↦
      (by linarith [show Sn n ω ≤ (M₀ : ℝ) from hω] : K ≤ (∫ y, Sn n y ∂μ) - Sn n ω).trans
        (by rw [abs_sub_comm]; exact le_abs_self _)
    linarith [hSn_upper_prob n, measureReal_mono (μ := μ) hsub, hK_tail n]
  let g : ℕ → RademacherSeq Λ → ℝ := fun n ω ↦ Sn n ω - Sn 0 ω
  have hg_nn : ∀ n ω, 0 ≤ g n ω := fun n ω ↦ sub_nonneg.mpr (hSn_mono 0 n (Nat.zero_le n) ω)
  have hg_mono : Monotone fun n ω ↦ ENNReal.ofReal (g n ω) := fun m n hmn ω ↦
    ENNReal.ofReal_le_ofReal (sub_le_sub_right (hSn_mono m n hmn ω) _)
  have hg_meas : ∀ n, Measurable fun ω ↦ ENNReal.ofReal (g n ω) := fun n ↦
    ENNReal.measurable_ofReal.comp ((hSn_meas n).sub (hSn_meas 0))
  let Mlim : RademacherSeq Λ → ℝ≥0∞ := fun ω ↦ ⨆ n, ENNReal.ofReal (g n ω)
  have hMlim_meas : Measurable Mlim := Measurable.iSup hg_meas
  have hlin : ∫⁻ ω, Mlim ω ∂μ = ⨆ n, ENNReal.ofReal (∫ ω, g n ω ∂μ) := by
    rw [lintegral_iSup hg_meas hg_mono]
    exact congrArg iSup (funext fun n ↦
      (ofReal_integral_eq_lintegral_ofReal ((hSn_int n).sub (hSn_int 0))
        (ae_of_all _ (hg_nn n))).symm)
  have hlin_lt : ∫⁻ ω, Mlim ω ∂μ < ⊤ := by
    rw [hlin]
    refine lt_of_le_of_lt (iSup_le fun n ↦
      ENNReal.ofReal_le_ofReal (q := (M₀ : ℝ) + K - ∫ y, Sn 0 y ∂μ) ?_) ENNReal.ofReal_lt_top
    rw [integral_sub (hSn_int n) (hSn_int 0)]; linarith [hm_upper n]
  have hae_Mlim_eq : ∀ᵐ ω ∂μ, Mlim ω = ENNReal.ofReal (S ω - Sn 0 ω) := by
    filter_upwards [hae_tend] with ω hω
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun m n hmn ↦ hg_mono hmn ω)
      ((ENNReal.continuous_ofReal.tendsto (S ω - Sn 0 ω)).comp (hω.sub_const _))
  have hae_ne_top : ∀ᵐ ω ∂μ, Mlim ω ≠ ⊤ := (ae_lt_top hMlim_meas hlin_lt.ne).mono fun _ h ↦ h.ne
  have hae_sub_eq : (fun ω ↦ S ω - Sn 0 ω) =ᵐ[μ] fun ω ↦ (Mlim ω).toReal := by
    filter_upwards [hae_le 0, hae_Mlim_eq] with ω hle heq
    rw [heq, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  have hMlim_int : Integrable (fun ω ↦ (Mlim ω).toReal) μ :=
    ⟨hMlim_meas.ennreal_toReal.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hlin_lt
      filter_upwards [hae_ne_top] with ω hω; rw [ENNReal.ofReal_toReal hω]⟩
  have hS_sub_int : Integrable (fun ω ↦ S ω - Sn 0 ω) μ := hMlim_int.congr hae_sub_eq.symm
  have hS_int : Integrable S μ := by
    rw [show S = fun ω ↦ (S ω - Sn 0 ω) + Sn 0 ω from funext fun ω ↦ by ring]
    exact hS_sub_int.add (hSn_int 0)
  have h_enn_eq :
      ⨆ n, ENNReal.ofReal (∫ ω, g n ω ∂μ) = ENNReal.ofReal (∫ ω, (S ω - Sn 0 ω) ∂μ) := by
    rw [← hlin, lintegral_congr_ae hae_Mlim_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hS_sub_int
      ((hae_le 0).mono fun _ h ↦ sub_nonneg.mpr h)).symm
  have htend_int : Tendsto (fun n ↦ ∫ ω, Sn n ω ∂μ) atTop (𝓝 (∫ ω, S ω ∂μ)) := by
    have ht_enn : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, g n ω ∂μ)) atTop
        (𝓝 (ENNReal.ofReal (∫ ω, (S ω - Sn 0 ω) ∂μ))) := by
      rw [← h_enn_eq]
      exact tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal
        (integral_mono ((hSn_int m).sub (hSn_int 0)) ((hSn_int n).sub (hSn_int 0))
          fun ω ↦ sub_le_sub_right (hSn_mono m n hmn ω) _)
    have ht_real := ((ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto).comp ht_enn
    have hsub_tend : Tendsto (fun n ↦ ∫ ω, Sn n ω ∂μ - ∫ ω, Sn 0 ω ∂μ) atTop
        (𝓝 (∫ ω, S ω ∂μ - ∫ ω, Sn 0 ω ∂μ)) := by
      refine (ht_real.congr' (Eventually.of_forall fun n ↦ ?_)).trans_eq ?_
      · dsimp only [Function.comp_apply]
        rw [ENNReal.toReal_ofReal (integral_nonneg (hg_nn n)), integral_sub (hSn_int n) (hSn_int 0)]
      · rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae ((hae_le 0).mono fun _ h ↦
          sub_nonneg.mpr h)), integral_sub hS_int (hSn_int 0)]
    simpa only [sub_add_cancel] using hsub_tend.add_const (∫ ω, Sn 0 ω ∂μ)
  exact ⟨hS_int, F, hF, hae_tend, htend_int⟩

/-- **Integrability of countable Bernoulli suprema** (`\label{thm:bp-concentration}`):
whenever `⨆ t : B, (a t + bernoulliRV (z t) ω)` is almost surely bounded above and
`∀ t, ‖z t‖ ≤ σ`, it is integrable under `rademacherSeqMeasure Λ`. -/
theorem integrable_iSup_add_bernoulliRV
    {Λ B : Type*} [Countable Λ] [Countable B] [Nonempty B]
    (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2)
    (hfin : ∀ᵐ ω ∂(rademacherSeqMeasure Λ),
      BddAbove (Set.range fun t : B ↦ a t + bernoulliRV (z t) ω))
    {σ : ℝ} (hσ : 0 ≤ σ) (hz : ∀ t, ‖z t‖ ≤ σ) :
    Integrable (fun ω : RademacherSeq Λ ↦ ⨆ t : B, (a t + bernoulliRV (z t) ω))
      (rademacherSeqMeasure Λ) := by
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · rw [show (fun ω : RademacherSeq Λ ↦ ⨆ t : B, (a t + bernoulliRV (z t) ω)) =
      fun _ ↦ ⨆ t : B, a t from funext (iSup_eq_const_of_norm_le_zero a z hz)]
    exact integrable_const _
  · exact (integrable_and_tendsto_exhaustion_pos a z hfin hσ_pos hz).1

/-- **Degenerate (`σ = 0`) concentration** (`\label{thm:bp-concentration}`(i)):
if `‖z t‖ ≤ 0` for all `t`, then `⨆ t : B, (a t + bernoulliRV (z t) ω)` is constant and has
zero deviation probability for every `u > 0`. -/
theorem measureReal_abs_iSup_sub_integral_ge_eq_zero
    {Λ B : Type*} [Countable Λ]
    (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2)
    (hz : ∀ t, ‖z t‖ ≤ 0) {u : ℝ} (hu : 0 < u) :
    (rademacherSeqMeasure Λ).real
      {ω : RademacherSeq Λ |
        u ≤ |(⨆ t : B, (a t + bernoulliRV (z t) ω)) -
          ∫ y, (⨆ t : B, (a t + bernoulliRV (z t) y)) ∂(rademacherSeqMeasure Λ)|} = 0 := by
  have hconst : ∀ ω : RademacherSeq Λ,
      (⨆ t : B, (a t + bernoulliRV (z t) ω)) = ⨆ t : B, a t :=
    iSup_eq_const_of_norm_le_zero a z hz
  simp_rw [hconst]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, abs_zero,
    show {_ω : RademacherSeq Λ | u ≤ (0 : ℝ)} = ∅ by ext _; simp [hu], measureReal_empty]

/-- **Bernoulli supremum Gaussian-tail concentration** (`\label{thm:bp-concentration}`(ii)):
if `⨆ t : B, (a t + bernoulliRV (z t) ω)` is almost surely bounded above and `∀ t, ‖z t‖ ≤ σ` with
`0 < σ`, then for every `u ≥ 0`,
`ℙ(|S - 𝔼[S]| ≥ u) ≤ 2 * exp (-u² / (bernoulliConcConst * σ²))`. -/
theorem measureReal_abs_iSup_sub_integral_ge_le
    {Λ B : Type*} [Countable Λ] [Countable B] [Nonempty B]
    (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2)
    (hfin : ∀ᵐ ω ∂(rademacherSeqMeasure Λ),
      BddAbove (Set.range fun t : B ↦ a t + bernoulliRV (z t) ω))
    {σ : ℝ} (hσ : 0 < σ) (hz : ∀ t, ‖z t‖ ≤ σ) {u : ℝ} (hu : 0 ≤ u) :
    (rademacherSeqMeasure Λ).real
      {ω : RademacherSeq Λ |
        u ≤ |(⨆ t : B, (a t + bernoulliRV (z t) ω)) -
          ∫ y, (⨆ t : B, (a t + bernoulliRV (z t) y)) ∂(rademacherSeqMeasure Λ)|} ≤
      2 * Real.exp (-(u ^ 2) / (bernoulliConcConst * σ ^ 2)) := by
  let μ := rademacherSeqMeasure Λ
  obtain ⟨_, F, hF, hae_tend, hint_tend⟩ := integrable_and_tendsto_exhaustion_pos a z hfin hσ hz
  let Sn : ℕ → RademacherSeq Λ → ℝ := fun n ω ↦
    (F n).sup' (hF n) fun t ↦ a t + bernoulliRV (z t) ω
  let S : RademacherSeq Λ → ℝ := fun ω ↦ ⨆ t : B, (a t + bernoulliRV (z t) ω)
  have hSn_meas : ∀ n, Measurable (Sn n) := fun n ↦
    measurable_finset_sup' (F n) (hF n) (fun t ω ↦ a t + bernoulliRV (z t) ω)
      fun t _ ↦ measurable_const.add (measurable_bernoulliRV (z t))
  have h_inMeas : TendstoInMeasure μ Sn atTop S :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hSn_meas n).aestronglyMeasurable) hae_tend
  have h_conv : ∀ δ > 0, Tendsto (fun n ↦ μ.real {ω | δ ≤ |Sn n ω - S ω|}) atTop (𝓝 0) := by
    intro δ hδ
    have ht_enn := h_inMeas (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
    have h_eq : ∀ n, μ {ω | ENNReal.ofReal δ ≤ edist (Sn n ω) (S ω)} =
        μ {ω | δ ≤ |Sn n ω - S ω|} := fun n ↦ by
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
    simp_rw [h_eq] at ht_enn
    simpa [Function.comp_def, Measure.real] using
      (ENNReal.continuousAt_toReal (by simp)).tendsto.comp ht_enn
  exact measureReal_abs_sub_ge_le_of_tendsto_inMeasure
    (mul_pos bernoulliConcConst_pos (sq_pos_of_pos hσ)) h_conv hint_tend
    (fun n s hs ↦ finset_bernoulliRV_sup'_concentration_of_exhaustion (canonicalExhaustion Λ)
      (canonicalExhaustion_mono Λ) (iUnion_canonicalExhaustion Λ) (F n) (hF n) a z hσ hz hs) hu

/-- **Bernoulli Supremum Concentration (`\label{thm:bp-concentration}`)**:
bundled integrability, degenerate `σ = 0` concentration, and sub-Gaussian concentration for
`0 < σ`. -/
theorem bernoulli_iSup_concentration
    {Λ B : Type*} [Countable Λ] [Countable B] [Nonempty B]
    (a : B → ℝ) (z : B → lp (fun _ : Λ ↦ ℝ) 2)
    (hfin : ∀ᵐ ω ∂(rademacherSeqMeasure Λ),
      BddAbove (Set.range fun t : B ↦ a t + bernoulliRV (z t) ω))
    {σ : ℝ} (hσ : 0 ≤ σ) (hz : ∀ t, ‖z t‖ ≤ σ) :
    Integrable (fun ω : RademacherSeq Λ ↦ ⨆ t : B, (a t + bernoulliRV (z t) ω))
      (rademacherSeqMeasure Λ) ∧
      (σ = 0 → ∀ u > 0, (rademacherSeqMeasure Λ).real
        {ω : RademacherSeq Λ |
          u ≤ |(⨆ t : B, (a t + bernoulliRV (z t) ω)) -
            ∫ y, (⨆ t : B, (a t + bernoulliRV (z t) y)) ∂(rademacherSeqMeasure Λ)|} = 0) ∧
      (0 < σ → ∀ u ≥ 0, (rademacherSeqMeasure Λ).real
        {ω : RademacherSeq Λ |
          u ≤ |(⨆ t : B, (a t + bernoulliRV (z t) ω)) -
            ∫ y, (⨆ t : B, (a t + bernoulliRV (z t) y)) ∂(rademacherSeqMeasure Λ)|} ≤
          2 * Real.exp (-(u ^ 2) / (bernoulliConcConst * σ ^ 2))) :=
  ⟨integrable_iSup_add_bernoulliRV a z hfin hσ hz,
   fun hσ0 _ hu ↦ measureReal_abs_iSup_sub_integral_ge_eq_zero a z
     (fun t ↦ (hz t).trans_eq hσ0) hu,
   fun hσ_pos _ hu ↦ measureReal_abs_iSup_sub_integral_ge_le a z hfin hσ_pos hz hu⟩

end Concentration

/-! ### 4. Layer-Cake Union Bound and Independent-Copy Maximal Bound -/

section IndependentCopies

/-- **Gaussian layer-cake union bound** (`\label{cor:bp-concentration-copies}`(ii)):
if `2 ≤ Fintype.card I` and each `Z p` satisfies the sub-Gaussian upper tail
`P.real {ω | u ≤ Z p ω} ≤ 2 * exp (-u² / (C * σ²))` for `u > 0`, then `sup'_p max (Z p) 0` is
integrable with expectation at most `3 * √C * σ * √(log (Fintype.card I))`. -/
theorem integral_sup'_posPart_le_of_gaussian_tail
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    (hI : 2 ≤ Fintype.card I) {Z : I → Ω → ℝ} (hZ : ∀ p, Measurable (Z p))
    {C σ : ℝ} (hC : 0 < C) (hσ : 0 < σ)
    (htail : ∀ p, ∀ u > 0, P.real {ω | u ≤ Z p ω} ≤ 2 * Real.exp (-(u ^ 2) / (C * σ ^ 2))) :
    Integrable (fun ω ↦ Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hI)))
      fun p ↦ max (Z p ω) 0) P ∧
    ∫ ω, Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr
        (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hI)))
      (fun p ↦ max (Z p ω) 0) ∂P ≤
      3 * Real.sqrt C * σ * Real.sqrt (Real.log (Fintype.card I)) := by
  let hIne : (Finset.univ : Finset I).Nonempty :=
    Finset.univ_nonempty_iff.mpr
      (Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_two hI))
  let N : ℝ := (Fintype.card I : ℝ)
  have hN2 : 2 ≤ N := by dsimp only [N]; exact_mod_cast hI
  have hN_pos : 0 < N := by linarith
  let M : Ω → ℝ := fun ω ↦ Finset.univ.sup' hIne fun p ↦ max (Z p ω) 0
  have hM_meas : Measurable M := measurable_finset_sup' Finset.univ hIne
    (fun p ω ↦ max (Z p ω) 0) fun p _ ↦ (hZ p).max measurable_const
  have hM_nn : ∀ ω, 0 ≤ M ω := fun ω ↦ by
    obtain ⟨p₀, hp₀⟩ := hIne
    exact (le_max_right (Z p₀ ω) 0).trans (Finset.le_sup' (fun p ↦ max (Z p ω) 0) hp₀)
  have hM_tail : ∀ u > 0, P.real {ω | u ≤ M ω} ≤ 2 * N * Real.exp (-(u ^ 2) / (C * σ ^ 2)) := by
    intro u hu
    have hset : {ω | u ≤ M ω} = ⋃ p : I, {ω | u ≤ Z p ω} := by
      ext ω
      simp only [M, Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_univ, true_and,
        le_max_iff, Set.mem_iUnion]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp.elim id fun h ↦ absurd h (not_le.mpr hu)⟩,
        fun ⟨p, hp⟩ ↦ ⟨p, Or.inl hp⟩⟩
    rw [hset]
    have hsum_real : P.real (⋃ p : I, {ω | u ≤ Z p ω}) ≤ ∑ p : I, P.real {ω | u ≤ Z p ω} := by
      have hne_top : ∑ p : I, P {ω | u ≤ Z p ω} ≠ ⊤ :=
        (ENNReal.sum_lt_top.mpr fun p _ ↦ measure_lt_top P _).ne
      rw [Measure.real]
      exact (ENNReal.toReal_mono hne_top (measure_iUnion_fintype_le P _)).trans_eq
        (ENNReal.toReal_sum fun p _ ↦ measure_ne_top P _)
    calc P.real (⋃ p : I, {ω | u ≤ Z p ω})
        ≤ ∑ p : I, P.real {ω | u ≤ Z p ω} := hsum_real
      _ ≤ ∑ _p : I, 2 * Real.exp (-(u ^ 2) / (C * σ ^ 2)) :=
          Finset.sum_le_sum fun p _ ↦ htail p u hu
      _ = 2 * N * Real.exp (-(u ^ 2) / (C * σ ^ 2)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]; ring
  have hlog2N_pos : 0 < Real.log (2 * N) := Real.log_pos (by linarith)
  let u₀ : ℝ := σ * Real.sqrt (C * Real.log (2 * N))
  have hu₀_pos : 0 < u₀ := mul_pos hσ (Real.sqrt_pos.mpr (mul_pos hC hlog2N_pos))
  let F : ℝ → ℝ := fun u ↦ -(C * σ ^ 2 * N / u₀) * Real.exp (-(u ^ 2) / (C * σ ^ 2))
  let F' : ℝ → ℝ := fun u ↦ 2 * N * (u / u₀) * Real.exp (-(u ^ 2) / (C * σ ^ 2))
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2) / (C * σ ^ 2)) (-2 * u / (C * σ ^ 2)) u := by
      convert (hasDerivAt_pow 2 u).neg.div_const (C * σ ^ 2) using 1; ring
    convert h1.exp.const_mul (-(C * σ ^ 2 * N / u₀)) using 1
    dsimp only [F']; field_simp [hC.ne', hσ.ne', hu₀_pos.ne']
  have hF_tend : Tendsto F atTop (𝓝 0) := by
    have hneg : Tendsto (fun u : ℝ ↦ -(u ^ 2) / (C * σ ^ 2)) atTop atBot :=
      Tendsto.atBot_div_const (mul_pos hC (sq_pos_of_pos hσ))
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    simpa [F] using (Real.tendsto_exp_atBot.comp hneg).const_mul (-(C * σ ^ 2 * N / u₀))
  have hF'_nn : ∀ u ∈ Set.Ioi u₀, 0 ≤ F' u := fun u hu ↦ by
    have hu_pos : 0 < u := hu₀_pos.trans hu; dsimp only [F']; positivity
  have hF'_int : IntegrableOn F' (Set.Ioi u₀) :=
    (integrableOn_Ioi_deriv_of_nonpos' (fun u _ ↦ (hF_deriv u).neg)
      (fun u hu ↦ neg_nonpos.mpr (hF'_nn u hu)) hF_tend.neg).neg.congr_fun
      (fun _ _ ↦ by simp) measurableSet_Ioi
  have hF'_eq : ∫ u in Set.Ioi u₀, F' u = C * σ ^ 2 / (2 * u₀) := by
    have hI := integral_Ioi_of_hasDerivAt_of_nonpos' (fun u _ ↦ (hF_deriv u).neg)
      (fun u hu ↦ neg_nonpos.mpr (hF'_nn u hu)) hF_tend.neg
    rw [integral_neg, Pi.neg_apply, neg_zero, zero_sub, neg_neg] at hI
    have hu₀_sq : u₀ ^ 2 = C * σ ^ 2 * Real.log (2 * N) := by
      dsimp only [u₀]; rw [mul_pow, Real.sq_sqrt (mul_pos hC hlog2N_pos).le]; ring
    have hexp0 : Real.exp (-(u₀ ^ 2) / (C * σ ^ 2)) = (2 * N)⁻¹ := by
      rw [hu₀_sq, show -(C * σ ^ 2 * Real.log (2 * N)) / (C * σ ^ 2) = -Real.log (2 * N) by
        field_simp [hC.ne', hσ.ne'], Real.exp_neg, Real.exp_log (by positivity)]
    have h_val : F u₀ = -(C * σ ^ 2 / (2 * u₀)) := by
      dsimp only [F]; rw [hexp0]; field_simp [hu₀_pos.ne', hN_pos.ne']
    rw [h_val] at hI; linarith
  let g : ℝ → ℝ := fun u ↦
    (Set.Ioc 0 u₀).indicator (fun _ ↦ (1 : ℝ)) u + (Set.Ioi u₀).indicator F' u
  have hg1_int : Integrable ((Set.Ioc 0 u₀).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hg2_int : Integrable ((Set.Ioi u₀).indicator F') :=
    hF'_int.integrable_indicator measurableSet_Ioi
  have hg_int : Integrable g := hg1_int.add hg2_int
  have hg_int_val : ∫ u in Set.Ioi (0 : ℝ), g u = u₀ + C * σ ^ 2 / (2 * u₀) := by
    dsimp only [g]
    rw [integral_add hg1_int.integrableOn hg2_int.integrableOn,
      setIntegral_indicator measurableSet_Ioc, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hu₀_pos.le),
      setIntegral_const, Real.volume_real_Ioc_of_le hu₀_pos.le, sub_zero, smul_eq_mul, mul_one,
      hF'_eq]
  have hlin_le : ∫⁻ ω, ENNReal.ofReal (M ω) ∂P ≤
      ENNReal.ofReal (u₀ + C * σ ^ 2 / (2 * u₀)) := by
    rw [lintegral_eq_lintegral_meas_le P (ae_of_all _ hM_nn) hM_meas.aemeasurable,
      ← hg_int_val, ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦
          add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)
            (Set.indicator_nonneg hF'_nn u))]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hle : u ≤ u₀
    · have hg_eq : g u = 1 := by
        simp [g, Set.mem_Ioc.mpr ⟨hu_pos, hle⟩, Set.notMem_Ioi.mpr hle]
      rw [hg_eq]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    · have hgt : u₀ < u := lt_of_not_ge hle
      have hg_eq : g u = F' u := by
        simp [g, show u ∉ Set.Ioc 0 u₀ from fun h ↦ hle h.2, Set.mem_Ioi.mpr hgt]
      rw [hg_eq]
      have hratio : (1 : ℝ) ≤ u / u₀ := (one_le_div hu₀_pos).mpr hgt.le
      refine (hM_tail u hu_pos).trans ?_
      dsimp only [F']
      calc 2 * N * Real.exp (-(u ^ 2) / (C * σ ^ 2))
          = 2 * N * 1 * Real.exp (-(u ^ 2) / (C * σ ^ 2)) := by ring
        _ ≤ 2 * N * (u / u₀) * Real.exp (-(u ^ 2) / (C * σ ^ 2)) := by gcongr
  have hM_int : Integrable M P := ⟨hM_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hM_nn)]
    exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top⟩
  refine ⟨hM_int, ?_⟩
  have hM_int_le : ∫ ω, M ω ∂P ≤ u₀ + C * σ ^ 2 / (2 * u₀) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hM_nn) hM_meas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin_le
  have hlogN_gt : (1 / 2 : ℝ) < Real.log N :=
    lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log zero_lt_two hN2)
  have hlogN_pos : 0 < Real.log N := lt_trans (by norm_num) hlogN_gt
  have hu₀_upper : u₀ ≤ 2 * Real.sqrt C * σ * Real.sqrt (Real.log N) := by
    have hlog_le : Real.log (2 * N) ≤ 2 * Real.log N := by
      calc Real.log (2 * N) ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
    have hrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc u₀ ≤ σ * Real.sqrt (C * (2 * Real.log N)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le hC.le))
            hσ.le
      _ = Real.sqrt 2 * (Real.sqrt C * σ * Real.sqrt (Real.log N)) := by
          rw [show C * (2 * Real.log N) = 2 * (C * Real.log N) by ring,
            Real.sqrt_mul zero_le_two, Real.sqrt_mul hC.le]; ring
      _ ≤ 2 * Real.sqrt C * σ * Real.sqrt (Real.log N) := by
          calc Real.sqrt 2 * (Real.sqrt C * σ * Real.sqrt (Real.log N))
              ≤ 2 * (Real.sqrt C * σ * Real.sqrt (Real.log N)) :=
                mul_le_mul_of_nonneg_right hrt2 (by positivity)
            _ = 2 * Real.sqrt C * σ * Real.sqrt (Real.log N) := by ring
  have hu₀_lower : σ * Real.sqrt C * Real.sqrt (Real.log N) ≤ u₀ := by
    have hlog_le : Real.log N ≤ Real.log (2 * N) := Real.log_le_log hN_pos (by linarith)
    calc σ * Real.sqrt C * Real.sqrt (Real.log N)
        = σ * Real.sqrt (C * Real.log N) := by rw [Real.sqrt_mul hC.le]; ring
      _ ≤ u₀ := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlog_le hC.le)) hσ.le
  have htail_upper : C * σ ^ 2 / (2 * u₀) ≤ Real.sqrt C * σ * Real.sqrt (Real.log N) := by
    have hden_pos : 0 < 2 * (σ * Real.sqrt C * Real.sqrt (Real.log N)) := by positivity
    have hstep1 : C * σ ^ 2 / (2 * u₀) ≤
        C * σ ^ 2 / (2 * (σ * Real.sqrt C * Real.sqrt (Real.log N))) :=
      div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
    have hstep2 : C * σ ^ 2 / (2 * (σ * Real.sqrt C * Real.sqrt (Real.log N))) =
        Real.sqrt C * σ / (2 * Real.sqrt (Real.log N)) := by
      have hC_eq : C = Real.sqrt C * Real.sqrt C := (Real.mul_self_sqrt hC.le).symm
      calc C * σ ^ 2 / (2 * (σ * Real.sqrt C * Real.sqrt (Real.log N)))
          = (Real.sqrt C * Real.sqrt C) * (σ * σ) /
              (2 * (σ * Real.sqrt C * Real.sqrt (Real.log N))) := by rw [← hC_eq, sq]
        _ = Real.sqrt C * σ / (2 * Real.sqrt (Real.log N)) := by
            field_simp [hσ.ne', (Real.sqrt_pos.mpr hC).ne']
    have hstep3 : Real.sqrt C * σ / (2 * Real.sqrt (Real.log N)) ≤
        Real.sqrt C * σ * Real.sqrt (Real.log N) := by
      rw [div_le_iff₀ (mul_pos zero_lt_two (Real.sqrt_pos.mpr hlogN_pos))]
      have h2log : 1 ≤ 2 * (Real.sqrt (Real.log N)) ^ 2 := by
        rw [Real.sq_sqrt hlogN_pos.le]; linarith
      calc Real.sqrt C * σ = Real.sqrt C * σ * 1 := (mul_one _).symm
        _ ≤ Real.sqrt C * σ * (2 * (Real.sqrt (Real.log N)) ^ 2) :=
            mul_le_mul_of_nonneg_left h2log (by positivity)
        _ = Real.sqrt C * σ * Real.sqrt (Real.log N) * (2 * Real.sqrt (Real.log N)) := by ring
    exact hstep1.trans (hstep2.trans_le hstep3)
  linarith

/-- **Independent-copy maximal bound** (`\label{cor:bp-concentration-copies}`(i)):
for `m ≥ 1` independent copies `(η q)_{q : Fin m}` of `rademacherSeqMeasure Λ` and an
independent measurable family `H : B → Ω₁ → ℝ` such that `⨆ t : B, (H t ω₁ + bernoulliRV (z t) ω₂)`
is almost surely bounded above and integrable on the product `μ₁.prod (rademacherSeqMeasure Λ)`
with `∀ t, ‖z t‖ ≤ σ`, the maximum over `q : Fin m` is integrable on the `m`-copy product space and
satisfies
`𝔼[max_{q < m} sup_{t ∈ B} (H t + X_{z(t)}^{(q)})] ≤ 𝔼[sup_{t ∈ B} (H t + X_{z(t)})] +
bernoulliCopyConst * σ * √(log m)`. -/
theorem integral_sup'_iSup_add_bernoulliRV_le
    {Ω₁ Λ B : Type*} [MeasurableSpace Ω₁] [Countable Λ] [Countable B] [Nonempty B]
    (μ₁ : Measure Ω₁) [IsProbabilityMeasure μ₁]
    (H : B → Ω₁ → ℝ) (hH : ∀ t, Measurable (H t))
    (z : B → lp (fun _ : Λ ↦ ℝ) 2) {σ : ℝ} (hσ : 0 ≤ σ) (hz : ∀ t, ‖z t‖ ≤ σ)
    (m : ℕ) [NeZero m]
    (hfin : ∀ᵐ ω₁ ∂μ₁, ∀ᵐ ω₂ ∂(rademacherSeqMeasure Λ),
      BddAbove (Set.range fun t : B ↦ H t ω₁ + bernoulliRV (z t) ω₂))
    (hint : Integrable
      (fun p : Ω₁ × RademacherSeq Λ ↦ ⨆ t : B, (H t p.1 + bernoulliRV (z t) p.2))
      (μ₁.prod (rademacherSeqMeasure Λ))) :
    Integrable
      (fun p : Ω₁ × (Fin m → RademacherSeq Λ) ↦
        Finset.univ.sup' Finset.univ_nonempty fun q : Fin m ↦
          ⨆ t : B, (H t p.1 + bernoulliRV (z t) (p.2 q)))
      (μ₁.prod (Measure.pi fun _ : Fin m ↦ rademacherSeqMeasure Λ)) ∧
    ∫ p : Ω₁ × (Fin m → RademacherSeq Λ),
      (Finset.univ.sup' Finset.univ_nonempty fun q : Fin m ↦
        ⨆ t : B, (H t p.1 + bernoulliRV (z t) (p.2 q)))
      ∂(μ₁.prod (Measure.pi fun _ : Fin m ↦ rademacherSeqMeasure Λ)) ≤
      ∫ p : Ω₁ × RademacherSeq Λ, (⨆ t : B, (H t p.1 + bernoulliRV (z t) p.2))
        ∂(μ₁.prod (rademacherSeqMeasure Λ)) +
        bernoulliCopyConst * σ * Real.sqrt (Real.log m) := by
  let μ₂ := rademacherSeqMeasure Λ
  let ν : Measure (Fin m → RademacherSeq Λ) := Measure.pi fun _ : Fin m ↦ μ₂
  let P₁ := μ₁.prod μ₂
  let Pₘ := μ₁.prod ν
  let S : Ω₁ → RademacherSeq Λ → ℝ := fun ω₁ ω₂ ↦ ⨆ t : B, (H t ω₁ + bernoulliRV (z t) ω₂)
  let Smax : Ω₁ × (Fin m → RademacherSeq Λ) → ℝ := fun p ↦
    Finset.univ.sup' Finset.univ_nonempty fun q : Fin m ↦ S p.1 (p.2 q)
  have hS_meas : Measurable (fun p : Ω₁ × RademacherSeq Λ ↦ S p.1 p.2) :=
    measurable_iSup_countable (fun t (p : Ω₁ × RademacherSeq Λ) ↦ H t p.1 + bernoulliRV (z t) p.2)
      fun t ↦ ((hH t).comp measurable_fst).add ((measurable_bernoulliRV (z t)).comp measurable_snd)
  have hΦ_mp : ∀ q : Fin m,
      MeasurePreserving (fun p : Ω₁ × (Fin m → RademacherSeq Λ) ↦ (p.1, p.2 q)) Pₘ P₁ :=
    fun q ↦ (MeasurePreserving.id μ₁).prod (measurePreserving_eval (fun _ : Fin m ↦ μ₂) q)
  have hSmax_int : Integrable Smax Pₘ :=
    integrable_finset_sup' Finset.univ Finset.univ_nonempty
      (fun (q : Fin m) (p : Ω₁ × (Fin m → RademacherSeq Λ)) ↦ S p.1 (p.2 q))
      fun q _ ↦ (hΦ_mp q).integrable_comp_of_integrable hint
  refine ⟨hSmax_int, ?_⟩
  by_cases hm1 : m = 1
  · subst hm1
    have hSmax_eq : Smax = fun p : Ω₁ × (Fin 1 → RademacherSeq Λ) ↦ S p.1 (p.2 0) := by
      ext p
      refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ by rw [Fin.eq_zero q])
        (Finset.le_sup' (fun q : Fin 1 ↦ S p.1 (p.2 q)) (Finset.mem_univ 0))
    have h_int_eq : ∫ p, Smax p ∂Pₘ = ∫ p, S p.1 p.2 ∂P₁ := by
      rw [hSmax_eq]; exact integral_comp_of_measurePreserving (hΦ_mp 0) hS_meas
    simpa only [Smax, S, Pₘ, P₁, ν, μ₂, Nat.cast_one, Real.log_one, Real.sqrt_zero, mul_zero,
      add_zero] using h_int_eq.le
  have hm2 : 2 ≤ m := by have := Nat.pos_of_ne_zero (NeZero.ne m); omega
  rcases hσ.eq_or_lt with rfl | hσ_pos
  · have hS_const : ∀ ω₁ ω₂, S ω₁ ω₂ = ⨆ t : B, H t ω₁ :=
      fun ω₁ ω₂ ↦ iSup_eq_const_of_norm_le_zero (fun t ↦ H t ω₁) z hz ω₂
    have hSmax_eq : Smax = fun p : Ω₁ × (Fin m → RademacherSeq Λ) ↦ S p.1 (p.2 0) := by
      ext p; dsimp only [Smax]; simp_rw [hS_const]
      exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun _ : Fin m ↦ ⨆ t : B, H t p.1) (Finset.mem_univ 0))
    have h_int_eq : ∫ p, Smax p ∂Pₘ = ∫ p, S p.1 p.2 ∂P₁ := by
      rw [hSmax_eq]; exact integral_comp_of_measurePreserving (hΦ_mp 0) hS_meas
    simpa only [Smax, S, Pₘ, P₁, ν, μ₂, mul_zero, zero_mul, add_zero] using h_int_eq.le
  have hae_slice : ∀ᵐ ω₁ ∂μ₁,
      ∫ η, Smax (ω₁, η) ∂ν ≤ (∫ ω₂, S ω₁ ω₂ ∂μ₂) +
        bernoulliCopyConst * σ * Real.sqrt (Real.log m) := by
    filter_upwards [hfin] with ω₁ hfin₁
    let a : B → ℝ := fun t ↦ H t ω₁
    let M : ℝ := ∫ ω₂, S ω₁ ω₂ ∂μ₂
    let Z : Fin m → (Fin m → RademacherSeq Λ) → ℝ := fun q η ↦ S ω₁ (η q) - M
    have hS_meas₁ : Measurable (fun ω₂ ↦ S ω₁ ω₂) := measurable_iSup_add_bernoulliRV a z
    have hZ_meas : ∀ q : Fin m, Measurable (Z q) := fun q ↦
      (hS_meas₁.comp (measurable_pi_apply q)).sub_const M
    have hZ_tail : ∀ q : Fin m, ∀ u > 0,
        ν.real {η | u ≤ Z q η} ≤ 2 * Real.exp (-(u ^ 2) / (bernoulliConcConst * σ ^ 2)) := by
      intro q u hu
      have hmp_q : MeasurePreserving (fun η : Fin m → RademacherSeq Λ ↦ η q) ν μ₂ :=
        measurePreserving_eval (fun _ : Fin m ↦ μ₂) q
      have hsub : {η : Fin m → RademacherSeq Λ | u ≤ Z q η} ⊆
          (fun η : Fin m → RademacherSeq Λ ↦ η q) ⁻¹' {ω₂ | u ≤ |S ω₁ ω₂ - M|} := fun η hη ↦
        (show u ≤ S ω₁ (η q) - M from hη).trans (le_abs_self _)
      have hms : MeasurableSet {ω₂ : RademacherSeq Λ | u ≤ |S ω₁ ω₂ - M|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp (hS_meas₁.sub_const M))
      have hpush : ν.real ((fun η : Fin m → RademacherSeq Λ ↦ η q) ⁻¹' {ω₂ | u ≤ |S ω₁ ω₂ - M|}) =
          μ₂.real {ω₂ | u ≤ |S ω₁ ω₂ - M|} := by
        rw [Measure.real, Measure.real, ← hmp_q.map_eq, Measure.map_apply hmp_q.measurable hms]
      exact (measureReal_mono hsub).trans (hpush.le.trans
        (measureReal_abs_iSup_sub_integral_ge_le a z hfin₁ hσ_pos hz hu.le))
    have hcard : 2 ≤ Fintype.card (Fin m) := by simpa using hm2
    obtain ⟨hsup_int, hsup_le⟩ := integral_sup'_posPart_le_of_gaussian_tail hcard hZ_meas
      bernoulliConcConst_pos hσ_pos hZ_tail
    have h_pt_le : ∀ η, Smax (ω₁, η) ≤
        M + Finset.univ.sup' Finset.univ_nonempty fun q : Fin m ↦ max (Z q η) 0 := fun η ↦ by
      refine Finset.sup'_le Finset.univ_nonempty _ fun q _ ↦ ?_
      have h1 : S ω₁ (η q) - M ≤ max (Z q η) 0 := le_max_left _ _
      have h2 : max (Z q η) 0 ≤
          Finset.univ.sup' Finset.univ_nonempty fun r : Fin m ↦ max (Z r η) 0 :=
        Finset.le_sup' (fun r : Fin m ↦ max (Z r η) 0) (Finset.mem_univ q)
      linarith
    have hSmax_slice_int : Integrable (fun η ↦ Smax (ω₁, η)) ν :=
      integrable_finset_sup' Finset.univ Finset.univ_nonempty
        (fun (q : Fin m) (η : Fin m → RademacherSeq Λ) ↦ S ω₁ (η q))
        fun q _ ↦ (measurePreserving_eval (fun _ : Fin m ↦ μ₂) q).integrable_comp_of_integrable
          (integrable_iSup_add_bernoulliRV a z hfin₁ hσ_pos.le hz)
    have h_mono := integral_mono hSmax_slice_int ((integrable_const M).add hsup_int) h_pt_le
    have h_add := integral_add (integrable_const (μ := ν) M) hsup_int
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at h_add
    have h_int_mono : ∫ η, Smax (ω₁, η) ∂ν ≤
        M + ∫ η, Finset.univ.sup' Finset.univ_nonempty (fun q : Fin m ↦ max (Z q η) 0) ∂ν := by
      change ∫ η, Smax (ω₁, η) ∂ν ≤ _ at h_mono; exact h_mono.trans_eq h_add
    have hconst_eq : 3 * Real.sqrt bernoulliConcConst * σ *
        Real.sqrt (Real.log (Fintype.card (Fin m))) =
        bernoulliCopyConst * σ * Real.sqrt (Real.log m) := by
      rw [bernoulliCopyConst_def, Fintype.card_fin]
    linarith
  change ∫ p, Smax p ∂Pₘ ≤ ∫ p, S p.1 p.2 ∂P₁ + bernoulliCopyConst * σ * Real.sqrt (Real.log m)
  rw [integral_prod Smax hSmax_int, integral_prod (fun p : Ω₁ × RademacherSeq Λ ↦ S p.1 p.2) hint]
  calc ∫ ω₁, (∫ η, Smax (ω₁, η) ∂ν) ∂μ₁
      ≤ ∫ ω₁, ((∫ ω₂, S ω₁ ω₂ ∂μ₂) + bernoulliCopyConst * σ * Real.sqrt (Real.log m)) ∂μ₁ :=
        integral_mono_ae hSmax_int.integral_prod_left
          (hint.integral_prod_left.add (integrable_const _)) hae_slice
    _ = (∫ ω₁, (∫ ω₂, S ω₁ ω₂ ∂μ₂) ∂μ₁) + bernoulliCopyConst * σ * Real.sqrt (Real.log m) := by
        rw [integral_add hint.integral_prod_left (integrable_const _), integral_const,
          probReal_univ, smul_eq_mul, one_mul]

end IndependentCopies

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `ℓ²(ℕ)` -/

section Witnesses

private lemma bernoulliRV_single_zero_ae :
    bernoulliRV (lp.single 2 (0 : ℕ) (1 : ℝ)) =ᵐ[rademacherSeqMeasure ℕ] fun ω ↦ ω 0 := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  have hae_s := ae_tendsto_bernoulliRV_of_exhaustion (canonicalExhaustion_mono ℕ)
    (iUnion_canonicalExhaustion ℕ) e₀
  obtain ⟨N, hN⟩ := Set.mem_iUnion.mp
    ((iUnion_canonicalExhaustion ℕ).symm ▸ Set.mem_univ (0 : ℕ))
  filter_upwards [hae_s] with ω hω
  have hconst : Tendsto (fun n ↦ ∑ i ∈ canonicalExhaustion ℕ n, e₀ i * ω i) atTop (𝓝 (ω 0)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have h0n : (0 : ℕ) ∈ canonicalExhaustion ℕ n := canonicalExhaustion_mono ℕ hn hN
    have hsum_eq : ∑ i ∈ canonicalExhaustion ℕ n, e₀ i * ω i = e₀ 0 * ω 0 :=
      Finset.sum_eq_single (a := 0) (f := fun i ↦ e₀ i * ω i)
        (fun i _ hi0 ↦ by dsimp only [e₀]; rw [lp.single_apply_ne _ _ _ hi0, zero_mul])
        (fun hnot ↦ absurd h0n hnot)
    have he00 : e₀ 0 = 1 := by dsimp only [e₀]; exact lp.single_apply_self 2 0 1
    exact (hsum_eq.trans (by rw [he00, one_mul])).symm
  exact tendsto_nhds_unique hω hconst

/-- Positive concentration witness on `ℓ²(ℕ)`: for `B = {0, lp.single 2 0 1}`, the supremum
has strictly positive expectation `1 / 2` and satisfies the concentration inequality (`σ = 1`). -/
private theorem bernoulli_iSup_concentration_pair_witness :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
    let B := ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2))
    let S : RademacherSeq ℕ → ℝ := fun ω ↦ ⨆ t : B, (0 + bernoulliRV t.1 ω)
    ∫ ω, S ω ∂(rademacherSeqMeasure ℕ) = 1 / 2 ∧
      0 < ∫ ω, S ω ∂(rademacherSeqMeasure ℕ) ∧
      ∀ u ≥ 0, (rademacherSeqMeasure ℕ).real
        {ω | u ≤ |S ω - ∫ y, S y ∂(rademacherSeqMeasure ℕ)|} ≤
          2 * Real.exp (-(u ^ 2) / bernoulliConcConst) := by
  classical
  dsimp only
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  let B := ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2))
  let S : RademacherSeq ℕ → ℝ := fun ω ↦ ⨆ t : B, (0 + bernoulliRV t.1 ω)
  have hfin_set : ennrealBernoulliSup B ≠ ⊤ := by
    rw [show B = (({0, e₀} : Finset (lp (fun _ : ℕ ↦ ℝ) 2)) : Set (lp (fun _ : ℕ ↦ ℝ) 2)) by
      simp [B], ennrealBernoulliSup_finset]
    exact ENNReal.ofReal_ne_top
  have hS_eq : ∀ ω, S ω = ⨆ t : B, bernoulliRV t.1 ω := fun ω ↦ by
    dsimp only [S]; congr 1; ext t; rw [zero_add]
  have hsup_eq : bernoulliSup B = ∫ ω, S ω ∂(rademacherSeqMeasure ℕ) := by
    simpa only [hS_eq] using
      (bernoulliSup_eq_integral_iSup (Set.to_countable B) ⟨0, by simp [B]⟩ hfin_set).2.2
  have hint_val : ∫ ω, S ω ∂(rademacherSeqMeasure ℕ) = 1 / 2 := by
    rw [← hsup_eq]; exact bernoulliSup_zero_single_zero
  have hz_le : ∀ t : B, ‖t.1‖ ≤ 1 := by
    rintro ⟨t, ht⟩
    rcases ht with rfl | rfl <;> simp [e₀, lp.norm_single]
  have hconc (u : ℝ) (hu : 0 ≤ u) := measureReal_abs_iSup_sub_integral_ge_le (Λ := ℕ) (B := B)
    (fun _ ↦ 0) Subtype.val (ae_of_all _ fun _ ↦ (Set.finite_range _).bddAbove)
    zero_lt_one hz_le hu
  refine ⟨hint_val, by rw [hint_val]; norm_num, fun u hu ↦ ?_⟩
  simpa only [one_pow, mul_one] using hconc u hu

/-- Sharpness witness for independent copies on `ℓ²(ℕ)`: on `B = {0, lp.single 2 0 1}` with
`m = 2` independent copies (`H = 0`), the single-copy expectation is `1 / 2` whereas the two-copy
expected maximum is `3 / 4 > 1 / 2`, showing that the positive `O(σ √(log m))` copy increment
cannot be omitted. -/
private theorem bernoulli_copies_sharpness_witness :
    let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
    let B := ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2))
    let ν := Measure.pi fun _ : Fin 2 ↦ rademacherSeqMeasure ℕ
    ∫ ω : Fin 2 → RademacherSeq ℕ,
        (Finset.univ.sup' Finset.univ_nonempty fun q : Fin 2 ↦ ⨆ t : B, bernoulliRV t.1 (ω q))
        ∂ν = 3 / 4 ∧
      ∫ η : RademacherSeq ℕ, (⨆ t : B, bernoulliRV t.1 η) ∂(rademacherSeqMeasure ℕ) <
        ∫ ω : Fin 2 → RademacherSeq ℕ,
          (Finset.univ.sup' Finset.univ_nonempty fun q : Fin 2 ↦ ⨆ t : B, bernoulliRV t.1 (ω q))
          ∂ν := by
  dsimp only
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 (0 : ℕ) (1 : ℝ)
  let B := ({0, e₀} : Set (lp (fun _ : ℕ ↦ ℝ) 2))
  let ν := Measure.pi fun _ : Fin 2 ↦ rademacherSeqMeasure ℕ
  have hiSup_eq : ∀ η : RademacherSeq ℕ, (⨆ t : B, bernoulliRV t.1 η) = max 0 (bernoulliRV e₀ η) :=
    fun η ↦ by
      have hbdd : BddAbove (Set.range fun t : B ↦ bernoulliRV t.1 η) :=
        (Set.finite_range _).bddAbove
      refine le_antisymm (ciSup_le fun ⟨t, ht⟩ ↦ ?_)
        (max_le (by simpa only [bernoulliRV_zero] using le_ciSup hbdd ⟨0, by simp [B]⟩)
          (le_ciSup hbdd ⟨e₀, by simp [B]⟩))
      rcases ht with rfl | rfl
      · rw [bernoulliRV_zero]; exact le_max_left _ _
      · exact le_max_right _ _
  have hsup2_eq : ∀ ω : Fin 2 → RademacherSeq ℕ,
      (Finset.univ.sup' Finset.univ_nonempty fun q : Fin 2 ↦ ⨆ t : B, bernoulliRV t.1 (ω q)) =
        max (max 0 (bernoulliRV e₀ (ω 0))) (max 0 (bernoulliRV e₀ (ω 1))) := fun ω ↦ by
    simp_rw [hiSup_eq]
    refine le_antisymm (Finset.sup'_le _ _ fun q _ ↦ ?_)
      (max_le (Finset.le_sup' (fun q : Fin 2 ↦ max 0 (bernoulliRV e₀ (ω q))) (Finset.mem_univ 0))
        (Finset.le_sup' (fun q : Fin 2 ↦ max 0 (bernoulliRV e₀ (ω q))) (Finset.mem_univ 1)))
    fin_cases q <;> [exact le_max_left _ _; exact le_max_right _ _]
  have hae_q : ∀ q : Fin 2,
      (fun ω : Fin 2 → RademacherSeq ℕ ↦ bernoulliRV e₀ (ω q)) =ᵐ[ν] fun ω ↦ (ω q) 0 := fun q ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherSeqMeasure ℕ) q).quasiMeasurePreserving.ae
      bernoulliRV_single_zero_ae
  have hae_max :
      (fun ω : Fin 2 → RademacherSeq ℕ ↦
        Finset.univ.sup' Finset.univ_nonempty fun q : Fin 2 ↦ ⨆ t : B, bernoulliRV t.1 (ω q)) =ᵐ[ν]
      fun ω ↦ max (max 0 ((ω 0) 0)) (max 0 ((ω 1) 0)) := by
    filter_upwards [hae_q 0, hae_q 1] with ω h0 h1
    rw [hsup2_eq, h0, h1]
  let Φ : (Fin 2 → RademacherSeq ℕ) → ℝ × ℝ := fun ω ↦ ((ω 0) 0, (ω 1) 0)
  have hΦ_meas : Measurable Φ :=
    ((measurable_pi_apply 0).comp (measurable_pi_apply 0)).prodMk
      ((measurable_pi_apply 0).comp (measurable_pi_apply 1))
  have hΦ_map : ν.map Φ =
      (TauCeti.Probability.rademacherMeasure).prod TauCeti.Probability.rademacherMeasure := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hΦ_meas (hs.prod ht)]
    have hpre : Φ ⁻¹' (s ×ˢ t) =
        Set.univ.pi (fun q : Fin 2 ↦ if q = 0 then {η : RademacherSeq ℕ | η 0 ∈ s}
          else {η : RademacherSeq ℕ | η 0 ∈ t}) := by
      ext ω; simp only [Φ, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Fin.forall_fin_two,
        ↓reduceIte, Fin.isValue, one_ne_zero, Set.mem_ofPred_eq]
    rw [hpre, Measure.pi_pi, Fin.prod_univ_two]
    simp only [↓reduceIte, Fin.isValue, one_ne_zero]
    rw [← measure_map_eval_rademacherSeq ℕ 0,
      Measure.map_apply (measurable_pi_apply 0) hs, Measure.map_apply (measurable_pi_apply 0) ht]
    rfl
  have hf_meas : Measurable (fun p : ℝ × ℝ ↦ max (max 0 p.1) (max 0 p.2)) := by fun_prop
  have h2 : ∫ ω : Fin 2 → RademacherSeq ℕ,
      (Finset.univ.sup' Finset.univ_nonempty fun q : Fin 2 ↦ ⨆ t : B, bernoulliRV t.1 (ω q))
      ∂ν = 3 / 4 := by
    rw [integral_congr_ae hae_max]
    have hmap := integral_map hΦ_meas.aemeasurable
      (f := fun p : ℝ × ℝ ↦ max (max 0 p.1) (max 0 p.2))
      (by rw [hΦ_map]; exact hf_meas.aestronglyMeasurable)
    rw [hΦ_map] at hmap; rw [← hmap]
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ max (max 0 p.1) (max 0 p.2))
        ((TauCeti.Probability.rademacherMeasure).prod TauCeti.Probability.rademacherMeasure) := by
      have hdom : Integrable (fun p : ℝ × ℝ ↦ |p.1| + |p.2|)
          ((TauCeti.Probability.rademacherMeasure).prod TauCeti.Probability.rademacherMeasure) :=
        ((TauCeti.Probability.integrable_rademacherMeasure id).abs.comp_fst _).add
          ((TauCeti.Probability.integrable_rademacherMeasure id).abs.comp_snd _)
      refine hdom.mono' hf_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_of_nonneg (le_max_of_le_left (le_max_left 0 p.1))]
      exact max_le
        ((max_le (abs_nonneg _) (le_abs_self _)).trans (le_add_of_nonneg_right (abs_nonneg _)))
        ((max_le (abs_nonneg _) (le_abs_self _)).trans (le_add_of_nonneg_left (abs_nonneg _)))
    rw [integral_prod _ hint_prod]
    simp_rw [TauCeti.Probability.integral_rademacherMeasure]
    norm_num
  refine ⟨h2, ?_⟩
  rw [h2]
  have h1' :
      ∫ η : RademacherSeq ℕ, (⨆ t : B, bernoulliRV t.1 η) ∂(rademacherSeqMeasure ℕ) = 1 / 2 := by
    simpa only [zero_add] using bernoulli_iSup_concentration_pair_witness.1
  rw [h1']; norm_num

end Witnesses

end PaperLib.ProbabilityTheory
