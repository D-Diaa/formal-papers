module

public import PaperLib.Dynamics.YoungTower.LocalLDP
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Local Gärtner–Ellis Theorem for Birkhoff Sums

Proves the one-dimensional local Gärtner–Ellis large deviation principle (`HasLocalLDP`) for
centered bounded measurable observables whose normalized logarithmic moment generating functions
converge on an open interval `(-t₁, t₁)` around `0` to a `C^2` function `Λ` with `Λ 0 = 0`,
`deriv Λ 0 = 0`, and `0 < deriv (deriv Λ) 0`, under standard Lean axioms.

## Main declarations

- `Dynamics.hasLocalLDP_of_tendsto_localCGF`: one-dimensional local Gärtner–Ellis theorem producing
  an open symmetric interval `U` around `0` and strictly convex Legendre rate function `I`
  satisfying `HasLocalLDP T μ φ U I`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace Dynamics

section LocalGartnerEllis

private lemma measurable_birkhoffSum_ge {M : Type*} [MeasurableSpace M] {T : M → M} {φ : M → ℝ}
    (hT : Measurable T) (hφ : Measurable φ) (n : ℕ) :
    Measurable (birkhoffSum T φ n) := by
  induction n with
  | zero => rw [birkhoffSum_zero]; exact measurable_const
  | succ n ih => rw [birkhoffSum_succ]; exact ih.add (hφ.comp (hT.iterate n))

private lemma abs_birkhoffSum_le_mul {M : Type*} (T : M → M) {φ : M → ℝ} {Bφ : ℝ}
    (hφ : ∀ x, |φ x| ≤ Bφ) (n : ℕ) (x : M) :
    |birkhoffSum T φ n x| ≤ (n : ℝ) * Bφ := by
  induction n with
  | zero => simp [birkhoffSum_zero]
  | succ n ih =>
    rw [birkhoffSum_succ, Nat.cast_add, Nat.cast_one, add_one_mul]
    exact (abs_add_le _ _).trans (add_le_add ih (hφ (T^[n] x)))

private lemma integrable_exp_mul_birkhoffSum {M : Type*} [MeasurableSpace M]
    {T : M → M} (hT : Measurable T) {μ : Measure M} [IsFiniteMeasure μ]
    {φ : M → ℝ} (hφm : Measurable φ) {Bφ : ℝ} (_hBφ0 : 0 ≤ Bφ) (hφb : ∀ x, |φ x| ≤ Bφ)
    (t : ℝ) (n : ℕ) :
    Integrable (fun x ↦ Real.exp (t * birkhoffSum T φ n x)) μ := by
  have hm : Measurable (fun x ↦ Real.exp (t * birkhoffSum T φ n x)) :=
    Real.measurable_exp.comp ((measurable_birkhoffSum_ge hT hφm n).const_mul t)
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (|t| * ((n : ℝ) * Bφ)))
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_birkhoffSum_le_mul T hφb n x) (abs_nonneg t)

private lemma integral_exp_mul_birkhoffSum_pos {M : Type*} [MeasurableSpace M]
    {T : M → M} (hT : Measurable T) {μ : Measure M} [IsProbabilityMeasure μ]
    {φ : M → ℝ} (hφm : Measurable φ) {Bφ : ℝ} (hBφ0 : 0 ≤ Bφ) (hφb : ∀ x, |φ x| ≤ Bφ)
    (t : ℝ) (n : ℕ) :
    0 < ∫ x, Real.exp (t * birkhoffSum T φ n x) ∂μ := by
  set c : ℝ := Real.exp (-(|t| * ((n : ℝ) * Bφ)))
  have hc : 0 < c := Real.exp_pos _
  refine lt_of_lt_of_le hc ((by simp : c = ∫ _x, c ∂μ).trans_le ?_)
  refine integral_mono (integrable_const c)
    (integrable_exp_mul_birkhoffSum hT hφm hBφ0 hφb t n) fun x ↦ Real.exp_le_exp.mpr ?_
  have h1 : -|t * birkhoffSum T φ n x| ≤ t * birkhoffSum T φ n x := neg_abs_le _
  rw [abs_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (abs_birkhoffSum_le_mul T hφb n x) (abs_nonneg t)
  linarith

private lemma taylor2_bounds_of_deriv2_bounds {t₁ t₀ σ₀ M₂ : ℝ} {Λ : ℝ → ℝ}
    (_ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < t₁) (hσ₀ : 0 < σ₀) (hM₂ : 0 < M₂)
    (hΛ_C2 : ContDiffOn ℝ 2 Λ (Set.Ioo (-t₁) t₁))
    (hd2_b : ∀ t ∈ Set.Icc (-t₀) t₀, σ₀ ≤ deriv (deriv Λ) t ∧ deriv (deriv Λ) t ≤ M₂) :
    (∀ {s t : ℝ}, s ∈ Set.Icc (-t₀) t₀ → t ∈ Set.Icc (-t₀) t₀ → s < t →
      σ₀ * (t - s) ≤ deriv Λ t - deriv Λ s ∧ deriv Λ t - deriv Λ s ≤ M₂ * (t - s)) ∧
    StrictMonoOn (deriv Λ) (Set.Icc (-t₀) t₀) ∧
    (∀ {s t : ℝ}, s ∈ Set.Icc (-t₀) t₀ → t ∈ Set.Icc (-t₀) t₀ → s ≠ t →
      Λ t + deriv Λ t * (s - t) < Λ s) ∧
    (∀ {s t : ℝ}, s ∈ Set.Icc (-t₀) t₀ → t ∈ Set.Icc (-t₀) t₀ →
      Λ s - Λ t - deriv Λ t * (s - t) ≤ M₂ * (s - t) ^ 2) := by
  have hsub_open : Set.Icc (-t₀) t₀ ⊆ Set.Ioo (-t₁) t₁ :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd1_C1 : ContDiffOn ℝ 1 (deriv Λ) (Set.Ioo (-t₁) t₁) :=
    hΛ_C2.deriv_of_isOpen isOpen_Ioo (by decide)
  have hhas_d1 : ∀ x ∈ Set.Icc (-t₀) t₀, HasDerivAt Λ (deriv Λ x) x := fun x hx ↦
    ((hΛ_C2.contDiffAt (isOpen_Ioo.mem_nhds (hsub_open hx))).differentiableAt
      (by decide)).hasDerivAt
  have hhas_d2 : ∀ x ∈ Set.Icc (-t₀) t₀, HasDerivAt (deriv Λ) (deriv (deriv Λ) x) x := fun x hx ↦
    ((hd1_C1.contDiffAt (isOpen_Ioo.mem_nhds (hsub_open hx))).differentiableAt
      one_ne_zero).hasDerivAt
  have hsec : ∀ {s t : ℝ}, s ∈ Set.Icc (-t₀) t₀ → t ∈ Set.Icc (-t₀) t₀ → s < t →
      σ₀ * (t - s) ≤ deriv Λ t - deriv Λ s ∧ deriv Λ t - deriv Λ s ≤ M₂ * (t - s) := by
    intro s t hs ht hst
    have hsub_st : Set.Icc s t ⊆ Set.Icc (-t₀) t₀ :=
      fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (deriv Λ) (deriv (deriv Λ)) hst
      (fun u hu ↦ (hhas_d2 u (hsub_st hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ hhas_d2 u (hsub_st (Set.Ioo_subset_Icc_self hu)))
    have hdiff : deriv Λ t - deriv Λ s = deriv (deriv Λ) c * (t - s) :=
      (div_eq_iff (sub_ne_zero.mpr hst.ne')).mp hc_eq.symm
    rcases hd2_b c (hsub_st (Set.Ioo_subset_Icc_self hc_mem)) with ⟨hc_lo, hc_hi⟩
    rw [hdiff]
    exact ⟨mul_le_mul_of_nonneg_right hc_lo (sub_pos.mpr hst).le,
      mul_le_mul_of_nonneg_right hc_hi (sub_pos.mpr hst).le⟩
  have hmono : StrictMonoOn (deriv Λ) (Set.Icc (-t₀) t₀) := fun s hs t ht hst ↦ by
    linarith [(hsec hs ht hst).1, mul_pos hσ₀ (sub_pos.mpr hst)]
  refine ⟨hsec, hmono, ?_, ?_⟩
  · intro s t hs ht hne
    let g : ℝ → ℝ := fun u ↦ Λ u - Λ t - deriv Λ t * (u - t)
    have hg_d : ∀ u ∈ Set.Icc (-t₀) t₀, HasDerivAt g (deriv Λ u - deriv Λ t) u := fun u hu ↦ by
      have hd_lin : HasDerivAt (fun z ↦ deriv Λ t * (z - t)) (deriv Λ t) u := by
        simpa using ((hasDerivAt_id u).sub_const t).const_mul (deriv Λ t)
      exact (((hhas_d1 u hu).sub_const (Λ t)).sub hd_lin)
    have hgt : g t = 0 := by simp [g]
    rcases lt_or_gt_of_ne hne with hst | hts
    · have hsub_st : Set.Icc s t ⊆ Set.Icc (-t₀) t₀ :=
        fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun u ↦ deriv Λ u - deriv Λ t) hst
        (fun u hu ↦ (hg_d u (hsub_st hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ hg_d u (hsub_st (Set.Ioo_subset_Icc_self hu)))
      have hdiff : g t - g s = (deriv Λ c - deriv Λ t) * (t - s) :=
        (div_eq_iff (sub_ne_zero.mpr hst.ne')).mp hc_eq.symm
      have hlt_c : deriv Λ c < deriv Λ t :=
        hmono (hsub_st (Set.Ioo_subset_Icc_self hc_mem)) ht hc_mem.2
      have hneg : (deriv Λ c - deriv Λ t) * (t - s) < 0 :=
        mul_neg_of_neg_of_pos (sub_neg.mpr hlt_c) (sub_pos.mpr hst)
      rw [hgt, zero_sub] at hdiff
      dsimp only [g] at hdiff
      linarith
    · have hsub_ts : Set.Icc t s ⊆ Set.Icc (-t₀) t₀ :=
        fun u hu ↦ ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun u ↦ deriv Λ u - deriv Λ t) hts
        (fun u hu ↦ (hg_d u (hsub_ts hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ hg_d u (hsub_ts (Set.Ioo_subset_Icc_self hu)))
      have hdiff : g s - g t = (deriv Λ c - deriv Λ t) * (s - t) :=
        (div_eq_iff (sub_ne_zero.mpr hts.ne')).mp hc_eq.symm
      have hgt_c : deriv Λ t < deriv Λ c :=
        hmono ht (hsub_ts (Set.Ioo_subset_Icc_self hc_mem)) hc_mem.1
      have hpos : 0 < (deriv Λ c - deriv Λ t) * (s - t) :=
        mul_pos (sub_pos.mpr hgt_c) (sub_pos.mpr hts)
      rw [hgt, sub_zero] at hdiff
      dsimp only [g] at hdiff
      linarith
  · intro s t hs ht
    rcases lt_trichotomy s t with hst | rfl | hts
    · let g : ℝ → ℝ := fun u ↦ Λ u - Λ t - deriv Λ t * (u - t)
      have hg_d : ∀ u ∈ Set.Icc (-t₀) t₀, HasDerivAt g (deriv Λ u - deriv Λ t) u := fun u hu ↦ by
        have hd_lin : HasDerivAt (fun z ↦ deriv Λ t * (z - t)) (deriv Λ t) u := by
          simpa using ((hasDerivAt_id u).sub_const t).const_mul (deriv Λ t)
        exact (((hhas_d1 u hu).sub_const (Λ t)).sub hd_lin)
      have hsub_st : Set.Icc s t ⊆ Set.Icc (-t₀) t₀ :=
        fun u hu ↦ ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun u ↦ deriv Λ u - deriv Λ t) hst
        (fun u hu ↦ (hg_d u (hsub_st hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ hg_d u (Set.Ioo_subset_Icc_self hu |> hsub_st))
      have hdiff : g t - g s = (deriv Λ c - deriv Λ t) * (t - s) :=
        (div_eq_iff (sub_ne_zero.mpr hst.ne')).mp hc_eq.symm
      have hgt : g t = 0 := by simp [g]
      have hgs : g s = (deriv Λ t - deriv Λ c) * (t - s) := by linarith
      have hc_b := (hsec (hsub_st (Set.Ioo_subset_Icc_self hc_mem)) ht hc_mem.2).2
      have htc_le : t - c ≤ t - s := by linarith [hc_mem.1]
      calc Λ s - Λ t - deriv Λ t * (s - t)
        _ = (deriv Λ t - deriv Λ c) * (t - s) := hgs
        _ ≤ (M₂ * (t - c)) * (t - s) :=
            mul_le_mul_of_nonneg_right hc_b (sub_pos.mpr hst).le
        _ ≤ (M₂ * (t - s)) * (t - s) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htc_le hM₂.le)
              (sub_pos.mpr hst).le
        _ = M₂ * (s - t) ^ 2 := by ring
    · simp
    · let g : ℝ → ℝ := fun u ↦ Λ u - Λ t - deriv Λ t * (u - t)
      have hg_d : ∀ u ∈ Set.Icc (-t₀) t₀, HasDerivAt g (deriv Λ u - deriv Λ t) u := fun u hu ↦ by
        have hd_lin : HasDerivAt (fun z ↦ deriv Λ t * (z - t)) (deriv Λ t) u := by
          simpa using ((hasDerivAt_id u).sub_const t).const_mul (deriv Λ t)
        exact (((hhas_d1 u hu).sub_const (Λ t)).sub hd_lin)
      have hsub_ts : Set.Icc t s ⊆ Set.Icc (-t₀) t₀ :=
        fun u hu ↦ ⟨ht.1.trans hu.1, hu.2.trans hs.2⟩
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun u ↦ deriv Λ u - deriv Λ t) hts
        (fun u hu ↦ (hg_d u (hsub_ts hu)).continuousAt.continuousWithinAt)
        (fun u hu ↦ hg_d u (Set.Ioo_subset_Icc_self hu |> hsub_ts))
      have hdiff : g s - g t = (deriv Λ c - deriv Λ t) * (s - t) :=
        (div_eq_iff (sub_ne_zero.mpr hts.ne')).mp hc_eq.symm
      have hgt : g t = 0 := by simp [g]
      have hgs : g s = (deriv Λ c - deriv Λ t) * (s - t) := by linarith
      have hc_b := (hsec ht (hsub_ts (Set.Ioo_subset_Icc_self hc_mem)) hc_mem.1).2
      have hct_le : c - t ≤ s - t := by linarith [hc_mem.2]
      calc Λ s - Λ t - deriv Λ t * (s - t)
        _ = (deriv Λ c - deriv Λ t) * (s - t) := hgs
        _ ≤ (M₂ * (c - t)) * (s - t) :=
            mul_le_mul_of_nonneg_right hc_b (sub_pos.mpr hts).le
        _ ≤ (M₂ * (s - t)) * (s - t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hct_le hM₂.le)
              (sub_pos.mpr hts).le
        _ = M₂ * (s - t) ^ 2 := by ring

private lemma upper_tail_gartner_ellis_aux {M : Type*} [MeasurableSpace M]
    {T : M → M} (hT : Measurable T) {μ : Measure M} [IsProbabilityMeasure μ]
    {φ : M → ℝ} (hφm : Measurable φ) {Bφ : ℝ} (hBφ0 : 0 ≤ Bφ) (hφb : ∀ x, |φ x| ≤ Bφ)
    {t₁ t₀ σ₀ M₂ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_lt : t₀ < t₁) (hσ₀ : 0 < σ₀) (hM₂ : 0 < M₂)
    {Λ : ℝ → ℝ} (hΛ_C2 : ContDiffOn ℝ 2 Λ (Set.Ioo (-t₁) t₁))
    (hd2_b : ∀ t ∈ Set.Icc (-t₀) t₀, σ₀ ≤ deriv (deriv Λ) t ∧ deriv (deriv Λ) t ≤ M₂)
    (hcgf : ∀ t ∈ Set.Ioo (-t₁) t₁,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ x, Real.exp (t * birkhoffSum T φ n x) ∂μ))
        atTop (𝓝 (Λ t)))
    {α τ : ℝ} (_hα_pos : 0 < α) (hτ_mem : τ ∈ Set.Ioo 0 t₀) (hdτ : deriv Λ τ = α) :
    (∀ᶠ n : ℕ in atTop, 0 < μ.real { x | (n : ℝ) * α ≤ birkhoffSum T φ n x }) ∧
      Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (μ.real { x | (n : ℝ) * α ≤ birkhoffSum T φ n x }))
        atTop (𝓝 (-(α * τ - Λ τ))) := by
  rcases taylor2_bounds_of_deriv2_bounds ht₀_pos ht₀_lt hσ₀ hM₂ hΛ_C2 hd2_b with
    ⟨_, hmono, _, hquad⟩
  let A_set : ℕ → Set M := fun n ↦ { x | (n : ℝ) * α ≤ birkhoffSum T φ n x }
  have hAm : ∀ n : ℕ, MeasurableSet (A_set n) := fun n ↦
    measurableSet_le measurable_const (measurable_birkhoffSum_ge hT hφm n)
  have hτ_open : τ ∈ Set.Ioo (-t₁) t₁ := ⟨by linarith [hτ_mem.1, ht₀_lt], hτ_mem.2.trans ht₀_lt⟩
  have hlow : ∀ ε' > 0, ∀ᶠ n : ℕ in atTop,
      0 < μ.real (A_set n) ∧
        -(α * τ - Λ τ) - ε' ≤ (n : ℝ)⁻¹ * Real.log (μ.real (A_set n)) := by
    intro ε' hε'
    have hcont_leg : ContinuousAt (fun t : ℝ ↦ deriv Λ t * t - Λ t) τ := by
      have hd_cont : ContinuousAt (deriv Λ) τ :=
        (hΛ_C2.continuousOn_deriv_of_isOpen isOpen_Ioo (by decide)).continuousAt
          (isOpen_Ioo.mem_nhds hτ_open)
      have hΛ_cont : ContinuousAt Λ τ :=
        hΛ_C2.continuousOn.continuousAt (isOpen_Ioo.mem_nhds hτ_open)
      exact (hd_cont.mul continuousAt_id).sub hΛ_cont
    have hev_leg := hcont_leg.eventually
      (gt_mem_nhds (show deriv Λ τ * τ - Λ τ < (α * τ - Λ τ) + ε' / 2 by rw [hdτ]; linarith))
    obtain ⟨r_τ, hr_τ, hball_τ⟩ := Metric.mem_nhds_iff.mp hev_leg
    set τ₁ : ℝ := τ + min (r_τ / 2) ((t₀ - τ) / 2)
    have hstep_pos : 0 < min (r_τ / 2) ((t₀ - τ) / 2) :=
      lt_min (half_pos hr_τ) (half_pos (sub_pos.mpr hτ_mem.2))
    have hτ₁_gt : τ < τ₁ := lt_add_of_pos_right τ hstep_pos
    have hτ₁_lt : τ₁ < t₀ := by
      have hle : min (r_τ / 2) ((t₀ - τ) / 2) ≤ (t₀ - τ) / 2 := min_le_right _ _
      dsimp only [τ₁]; linarith [hτ_mem.2]
    have hτ₁_pos : 0 < τ₁ := hτ_mem.1.trans hτ₁_gt
    have hτ₁_ball : τ₁ ∈ Metric.ball τ r_τ := by
      rw [Metric.mem_ball, Real.dist_eq, show τ₁ - τ = min (r_τ / 2) ((t₀ - τ) / 2) by
        dsimp only [τ₁]; ring, abs_of_pos hstep_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr_τ)
    set α₁ : ℝ := deriv Λ τ₁
    have hleg_τ₁ : α₁ * τ₁ - Λ τ₁ < (α * τ - Λ τ) + ε' / 2 := hball_τ hτ₁_ball
    have hα_lt_α₁ : α < α₁ := by
      rw [← hdτ]
      exact hmono ⟨by linarith [hτ_mem.1], hτ_mem.2.le⟩ ⟨by linarith, hτ₁_lt.le⟩ hτ₁_gt
    set δ : ℝ := min ((α₁ - α) / 2) ((ε' / 4) / τ₁)
    have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hα_lt_α₁)) (div_pos (by linarith) hτ₁_pos)
    have hα_le_win : α ≤ α₁ - δ := by
      have h1 : δ ≤ (α₁ - α) / 2 := min_le_left _ _
      linarith
    have hτ₁_δ : τ₁ * δ ≤ ε' / 4 := by
      calc τ₁ * δ ≤ τ₁ * ((ε' / 4) / τ₁) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hτ₁_pos.le
        _ = ε' / 4 := mul_div_cancel₀ _ hτ₁_pos.ne'
    set η : ℝ := min (min (τ₁ / 2) ((t₀ - τ₁) / 2)) (δ / (2 * M₂))
    have hη_pos : 0 < η :=
      lt_min (lt_min (half_pos hτ₁_pos) (half_pos (sub_pos.mpr hτ₁_lt)))
        (div_pos hδ_pos (by positivity))
    have hη_M₂ : M₂ * η ≤ δ / 2 := by
      have h1 : η ≤ δ / (2 * M₂) := min_le_right _ _
      calc M₂ * η ≤ M₂ * (δ / (2 * M₂)) := mul_le_mul_of_nonneg_left h1 hM₂.le
        _ = δ / 2 := by field_simp [hM₂.ne']
    have hτm_Icc : τ₁ - η ∈ Set.Icc (-t₀) t₀ := by
      have h1 : η ≤ τ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
      exact ⟨by linarith, by linarith⟩
    have hτp_Icc : τ₁ + η ∈ Set.Icc (-t₀) t₀ := by
      have h1 : η ≤ (t₀ - τ₁) / 2 := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hτ₁_Icc : τ₁ ∈ Set.Icc (-t₀) t₀ := ⟨by linarith, hτ₁_lt.le⟩
    set γ_gap : ℝ := min (η * (δ / 4)) (ε' / 8)
    have hγ_pos : 0 < γ_gap := lt_min (by positivity) (by linarith)
    have hγ_le_ηδ : 2 * γ_gap ≤ η * (δ / 2) := by
      have h1 : γ_gap ≤ η * (δ / 4) := min_le_left _ _
      linarith
    have hq_minus : η * (α₁ - δ) + Λ (τ₁ - η) ≤ Λ τ₁ - 2 * γ_gap := by
      have hq := hquad hτm_Icc hτ₁_Icc
      rw [show τ₁ - η - τ₁ = -η by ring] at hq
      have hsq_m : M₂ * (-η) ^ 2 ≤ η * (δ / 2) := by
        rw [neg_sq, sq]
        calc M₂ * (η * η) = (M₂ * η) * η := by ring
          _ ≤ (δ / 2) * η := mul_le_mul_of_nonneg_right hη_M₂ hη_pos.le
          _ = η * (δ / 2) := by ring
      dsimp only [α₁]
      linarith
    have hq_plus : -η * (α₁ + δ) + Λ (τ₁ + η) ≤ Λ τ₁ - 2 * γ_gap := by
      have hq := hquad hτp_Icc hτ₁_Icc
      rw [show τ₁ + η - τ₁ = η by ring] at hq
      have hsq_p : M₂ * η ^ 2 ≤ η * (δ / 2) := by
        rw [sq]
        calc M₂ * (η * η) = (M₂ * η) * η := by ring
          _ ≤ (δ / 2) * η := mul_le_mul_of_nonneg_right hη_M₂ hη_pos.le
          _ = η * (δ / 2) := by ring
      dsimp only [α₁]
      linarith
    have hτ₁_open : τ₁ ∈ Set.Ioo (-t₁) t₁ := ⟨by linarith, hτ₁_lt.trans ht₀_lt⟩
    have hτm_open : τ₁ - η ∈ Set.Ioo (-t₁) t₁ :=
      ⟨by linarith [hτm_Icc.1], lt_of_le_of_lt hτm_Icc.2 ht₀_lt⟩
    have hτp_open : τ₁ + η ∈ Set.Ioo (-t₁) t₁ :=
      ⟨by linarith [hτp_Icc.1], lt_of_le_of_lt hτp_Icc.2 ht₀_lt⟩
    have hev_c := (hcgf τ₁ hτ₁_open).eventually
      (lt_mem_nhds (by linarith : Λ τ₁ - γ_gap / 2 < Λ τ₁))
    have hev_m := (hcgf (τ₁ - η) hτm_open).eventually
      (gt_mem_nhds (by linarith : Λ (τ₁ - η) < Λ (τ₁ - η) + γ_gap))
    have hev_p := (hcgf (τ₁ + η) hτp_open).eventually
      (gt_mem_nhds (by linarith : Λ (τ₁ + η) < Λ (τ₁ + η) + γ_gap))
    have htend_exp : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(n : ℝ) * (γ_gap / 2))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ -(n : ℝ) * (γ_gap / 2)) atTop atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hγ_pos))).congr
          fun n ↦ by dsimp only [Function.comp_apply]; ring
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
    have hev_small := htend_exp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have htend_log2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (1 / 2)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.mul_const
        (Real.log (1 / 2))
    have hev_log2 := htend_log2.eventually (lt_mem_nhds (by linarith : -(ε' / 8) < 0))
    filter_upwards [hev_c, hev_m, hev_p, hev_small, hev_log2, eventually_ge_atTop 1] with
      n hnc hnm hnp hnsm hnlog hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    set Mc := ∫ x, Real.exp (τ₁ * birkhoffSum T φ n x) ∂μ
    set Mm := ∫ x, Real.exp ((τ₁ - η) * birkhoffSum T φ n x) ∂μ
    set Mp := ∫ x, Real.exp ((τ₁ + η) * birkhoffSum T φ n x) ∂μ
    have hMc_pos := integral_exp_mul_birkhoffSum_pos (μ := μ) hT hφm hBφ0 hφb τ₁ n
    have hMm_pos := integral_exp_mul_birkhoffSum_pos (μ := μ) hT hφm hBφ0 hφb (τ₁ - η) n
    have hMp_pos := integral_exp_mul_birkhoffSum_pos (μ := μ) hT hφm hBφ0 hφb (τ₁ + η) n
    have hMc_lb : Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap / 2)) ≤ Mc := by
      have hm := (mul_lt_mul_iff_right₀ hn_pos).mpr hnc
      rw [mul_inv_cancel_left₀ hn_pos.ne'] at hm
      exact (Real.exp_le_exp.mpr hm.le).trans_eq (Real.exp_log hMc_pos)
    have hMm_ub : Real.exp ((n : ℝ) * η * (α₁ - δ)) * Mm ≤
        Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap)) := by
      have hm := (mul_lt_mul_iff_right₀ hn_pos).mpr hnm
      rw [mul_inv_cancel_left₀ hn_pos.ne'] at hm
      calc Real.exp ((n : ℝ) * η * (α₁ - δ)) * Mm
        _ ≤ Real.exp ((n : ℝ) * η * (α₁ - δ)) * Real.exp ((n : ℝ) * (Λ (τ₁ - η) + γ_gap)) :=
          mul_le_mul_of_nonneg_left
            ((Real.exp_log hMm_pos).symm.le.trans (Real.exp_le_exp.mpr hm.le))
            (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) * (η * (α₁ - δ) + Λ (τ₁ - η) + γ_gap)) := by
          rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
    have hMp_ub : Real.exp (-(n : ℝ) * η * (α₁ + δ)) * Mp ≤
        Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap)) := by
      have hm := (mul_lt_mul_iff_right₀ hn_pos).mpr hnp
      rw [mul_inv_cancel_left₀ hn_pos.ne'] at hm
      calc Real.exp (-(n : ℝ) * η * (α₁ + δ)) * Mp
        _ ≤ Real.exp (-(n : ℝ) * η * (α₁ + δ)) * Real.exp ((n : ℝ) * (Λ (τ₁ + η) + γ_gap)) :=
          mul_le_mul_of_nonneg_left
            ((Real.exp_log hMp_pos).symm.le.trans (Real.exp_le_exp.mpr hm.le))
            (Real.exp_pos _).le
        _ = Real.exp ((n : ℝ) * (-η * (α₁ + δ) + Λ (τ₁ + η) + γ_gap)) := by
          rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
    have hpt_split : ∀ x : M,
        Real.exp (τ₁ * birkhoffSum T φ n x) ≤
          Real.exp ((n : ℝ) * η * (α₁ - δ)) * Real.exp ((τ₁ - η) * birkhoffSum T φ n x) +
          Real.exp (-(n : ℝ) * η * (α₁ + δ)) * Real.exp ((τ₁ + η) * birkhoffSum T φ n x) +
          Real.exp ((n : ℝ) * τ₁ * (α₁ + δ)) * (A_set n).indicator (1 : M → ℝ) x := fun x ↦ by
      set s_x := birkhoffSum T φ n x
      have ht1_nn : 0 ≤ Real.exp ((n : ℝ) * η * (α₁ - δ)) * Real.exp ((τ₁ - η) * s_x) := by
        positivity
      have ht2_nn : 0 ≤ Real.exp (-(n : ℝ) * η * (α₁ + δ)) * Real.exp ((τ₁ + η) * s_x) := by
        positivity
      have ht3_nn : 0 ≤ Real.exp ((n : ℝ) * τ₁ * (α₁ + δ)) *
          (A_set n).indicator (1 : M → ℝ) x :=
        mul_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      rcases lt_or_ge s_x ((n : ℝ) * (α₁ - δ)) with hleft | hmid1
      · have hle1 : Real.exp (τ₁ * s_x) ≤
            Real.exp ((n : ℝ) * η * (α₁ - δ)) * Real.exp ((τ₁ - η) * s_x) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have hm : η * s_x ≤ η * ((n : ℝ) * (α₁ - δ)) :=
            mul_le_mul_of_nonneg_left hleft.le hη_pos.le
          linarith
        linarith
      · rcases lt_or_ge ((n : ℝ) * (α₁ + δ)) s_x with hright | hmid2
        · have hle2 : Real.exp (τ₁ * s_x) ≤
              Real.exp (-(n : ℝ) * η * (α₁ + δ)) * Real.exp ((τ₁ + η) * s_x) := by
            rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
            have hm : η * ((n : ℝ) * (α₁ + δ)) ≤ η * s_x :=
              mul_le_mul_of_nonneg_left hright.le hη_pos.le
            linarith
          linarith
        · have hxA : x ∈ A_set n :=
            (mul_le_mul_of_nonneg_left hα_le_win hn_pos.le).trans hmid1
          rw [Set.indicator_of_mem hxA, Pi.one_apply, mul_one]
          have hle3 : Real.exp (τ₁ * s_x) ≤ Real.exp ((n : ℝ) * τ₁ * (α₁ + δ)) :=
            Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hmid2 hτ₁_pos.le).trans_eq (by ring))
          linarith
    have hint_m := (integrable_exp_mul_birkhoffSum (μ := μ) hT hφm hBφ0 hφb (τ₁ - η) n).const_mul
      (Real.exp ((n : ℝ) * η * (α₁ - δ)))
    have hint_p := (integrable_exp_mul_birkhoffSum (μ := μ) hT hφm hBφ0 hφb (τ₁ + η) n).const_mul
      (Real.exp (-(n : ℝ) * η * (α₁ + δ)))
    have hint_A : Integrable
        (fun x ↦ Real.exp ((n : ℝ) * τ₁ * (α₁ + δ)) * (A_set n).indicator (1 : M → ℝ) x) μ :=
      ((integrable_const (1 : ℝ)).indicator (hAm n)).const_mul _
    have hint_bound : Mc ≤
        Real.exp ((n : ℝ) * η * (α₁ - δ)) * Mm +
        Real.exp (-(n : ℝ) * η * (α₁ + δ)) * Mp +
        Real.exp ((n : ℝ) * τ₁ * (α₁ + δ)) * μ.real (A_set n) := by
      have hint_mp : Integrable
          (fun x ↦ Real.exp ((n : ℝ) * η * (α₁ - δ)) * Real.exp ((τ₁ - η) * birkhoffSum T φ n x) +
            Real.exp (-(n : ℝ) * η * (α₁ + δ)) * Real.exp ((τ₁ + η) * birkhoffSum T φ n x)) μ :=
        hint_m.add hint_p
      have hint_all : Integrable
          (fun x ↦
            (Real.exp ((n : ℝ) * η * (α₁ - δ)) * Real.exp ((τ₁ - η) * birkhoffSum T φ n x) +
              Real.exp (-(n : ℝ) * η * (α₁ + δ)) * Real.exp ((τ₁ + η) * birkhoffSum T φ n x)) +
            Real.exp ((n : ℝ) * τ₁ * (α₁ + δ)) * (A_set n).indicator (1 : M → ℝ) x) μ :=
        hint_mp.add hint_A
      have h1 := integral_mono (integrable_exp_mul_birkhoffSum hT hφm hBφ0 hφb τ₁ n)
        hint_all hpt_split
      rwa [integral_add hint_mp hint_A, integral_add hint_m hint_p,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_indicator_one (hAm n)] at h1
    have htwo_tail : 2 * Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap)) ≤
        (1 / 2 : ℝ) * Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap / 2)) := by
      have hfactor : 2 * Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap)) =
          (2 * Real.exp (-(n : ℝ) * (γ_gap / 2))) *
            Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hfactor]
      exact mul_le_mul_of_nonneg_right hnsm.le (Real.exp_pos _).le
    have hA_mul_lb : (1 / 2 : ℝ) * Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap / 2)) ≤
        Real.exp ((n : ℝ) * τ₁ * (α₁ + δ)) * μ.real (A_set n) := by
      linarith [hMc_lb, hMm_ub, hMp_ub, hint_bound, htwo_tail]
    have hA_lb : (1 / 2 : ℝ) * Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap / 2 - τ₁ * (α₁ + δ))) ≤
        μ.real (A_set n) := calc
      (1 / 2 : ℝ) * Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap / 2 - τ₁ * (α₁ + δ)))
        = Real.exp (-(n : ℝ) * τ₁ * (α₁ + δ)) *
            ((1 / 2 : ℝ) * Real.exp ((n : ℝ) * (Λ τ₁ - γ_gap / 2))) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ Real.exp (-(n : ℝ) * τ₁ * (α₁ + δ)) *
            (Real.exp ((n : ℝ) * τ₁ * (α₁ + δ)) * μ.real (A_set n)) :=
          mul_le_mul_of_nonneg_left hA_mul_lb (Real.exp_pos _).le
      _ = (Real.exp (-(n : ℝ) * τ₁ * (α₁ + δ)) * Real.exp ((n : ℝ) * τ₁ * (α₁ + δ))) *
            μ.real (A_set n) := (mul_assoc _ _ _).symm
      _ = μ.real (A_set n) := by
          rw [← Real.exp_add,
            show -(n : ℝ) * τ₁ * (α₁ + δ) + (n : ℝ) * τ₁ * (α₁ + δ) = 0 by ring,
            Real.exp_zero, one_mul]
    have hAn_pos : 0 < μ.real (A_set n) := lt_of_lt_of_le (by positivity) hA_lb
    refine ⟨hAn_pos, ?_⟩
    have hlog_lb : Real.log (1 / 2) + (n : ℝ) * (Λ τ₁ - γ_gap / 2 - τ₁ * (α₁ + δ)) ≤
        Real.log (μ.real (A_set n)) := by
      have h1 := Real.log_le_log (by positivity) hA_lb
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hdiv := mul_le_mul_of_nonneg_left hlog_lb (inv_nonneg.mpr hn_pos.le)
    rw [mul_add, inv_mul_cancel_left₀ hn_pos.ne'] at hdiv
    have hγ_ε : γ_gap ≤ ε' / 8 := min_le_right _ _
    have hexp_ge : -(α * τ - Λ τ) - 7 * ε' / 8 ≤ Λ τ₁ - γ_gap / 2 - τ₁ * (α₁ + δ) := by
      have : τ₁ * (α₁ + δ) = α₁ * τ₁ + τ₁ * δ := by ring
      linarith [hleg_τ₁, hτ₁_δ, hγ_ε]
    linarith [hnlog, hdiv, hexp_ge]
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < μ.real (A_set n) :=
    (hlow 1 zero_lt_one).mono fun _ h ↦ h.1
  refine ⟨hev_pos, Metric.tendsto_nhds.mpr fun ε' hε' ↦ ?_⟩
  have hup : ∀ᶠ n : ℕ in atTop,
      (n : ℝ)⁻¹ * Real.log (μ.real (A_set n)) < -(α * τ - Λ τ) + ε' / 2 := by
    have hev_τ := (hcgf τ hτ_open).eventually
      (gt_mem_nhds (by linarith : Λ τ < Λ τ + ε' / 2))
    filter_upwards [hev_pos, hev_τ, eventually_ge_atTop 1] with n hn_pos hn_cgf hn1
    have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hmarkov : Real.exp ((n : ℝ) * (α * τ)) * μ.real (A_set n) ≤
        ∫ x, Real.exp (τ * birkhoffSum T φ n x) ∂μ := by
      rw [← integral_indicator_one (hAm n), ← integral_const_mul]
      refine integral_mono (((integrable_const (1 : ℝ)).indicator (hAm n)).const_mul _)
        (integrable_exp_mul_birkhoffSum hT hφm hBφ0 hφb τ n) fun x ↦ ?_
      by_cases hx : x ∈ A_set n
      · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
        exact Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left hx hτ_mem.1.le).trans_eq' (by ring))
      · rw [Set.indicator_of_notMem hx, mul_zero]; exact (Real.exp_pos _).le
    have hlog_le := Real.log_le_log (by positivity) hmarkov
    rw [Real.log_mul (Real.exp_pos _).ne' hn_pos.ne', Real.log_exp] at hlog_le
    have hmul_inv := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hn_rpos.le)
    rw [mul_add, inv_mul_cancel_left₀ hn_rpos.ne'] at hmul_inv
    linarith
  filter_upwards [hup, hlow (ε' / 2) (half_pos hε')] with n hn_u hn_l
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hn_l.2], by linarith [hn_u]⟩

/-- **One-dimensional local Gärtner–Ellis theorem**: if `φ : M → ℝ` is bounded, measurable, and
centered under a probability measure `μ`, and its normalized cumulant generating functions converge
on `(-t₁, t₁)` to a `C^2` function `Λ` with `Λ 0 = 0`, `deriv Λ 0 = 0`, and
`0 < deriv (deriv Λ) 0`, then `φ` satisfies a local large deviation principle (`HasLocalLDP`) on an
open convex neighborhood `U` of `0`. -/
theorem hasLocalLDP_of_tendsto_localCGF {M : Type*} [MeasurableSpace M]
    {T : M → M} (hT : Measurable T) {μ : Measure M} [IsProbabilityMeasure μ]
    {φ : M → ℝ} (hφm : Measurable φ) {Bφ : ℝ} (hBφ0 : 0 ≤ Bφ) (hφb : ∀ x, |φ x| ≤ Bφ)
    (hφ_mean : ∫ x, φ x ∂μ = 0)
    {t₁ : ℝ} (ht₁ : 0 < t₁) {Λ : ℝ → ℝ}
    (hΛ_C2 : ContDiffOn ℝ 2 Λ (Set.Ioo (-t₁) t₁))
    (hΛ0 : Λ 0 = 0) (hdΛ0 : deriv Λ 0 = 0) (hddΛ0 : 0 < deriv (deriv Λ) 0)
    (hcgf : ∀ t ∈ Set.Ioo (-t₁) t₁,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (∫ x, Real.exp (t * birkhoffSum T φ n x) ∂μ))
        atTop (𝓝 (Λ t))) :
    ∃ (U : Set ℝ) (I : ℝ → ℝ), HasLocalLDP T μ φ U I := by
  set σ₀ : ℝ := deriv (deriv Λ) 0 / 2
  have hσ₀ : 0 < σ₀ := half_pos hddΛ0
  have hd1_C1 : ContDiffOn ℝ 1 (deriv Λ) (Set.Ioo (-t₁) t₁) :=
    hΛ_C2.deriv_of_isOpen isOpen_Ioo (by decide)
  have hd2_cont : ContinuousOn (deriv (deriv Λ)) (Set.Ioo (-t₁) t₁) :=
    hd1_C1.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  have h0_open : (0 : ℝ) ∈ Set.Ioo (-t₁) t₁ := ⟨by linarith, ht₁⟩
  have hev_d2 : ∀ᶠ t : ℝ in 𝓝 0, σ₀ ≤ deriv (deriv Λ) t :=
    (hd2_cont.continuousAt (isOpen_Ioo.mem_nhds h0_open)).eventually
      (le_mem_nhds (by dsimp only [σ₀]; linarith))
  obtain ⟨r_d, hrd_pos, hrd_sub⟩ := Metric.mem_nhds_iff.mp hev_d2
  set t₀ : ℝ := min (r_d / 2) (t₁ / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hrd_pos) (half_pos ht₁)
  have ht₀_lt : t₀ < t₁ := (min_le_right _ _).trans_lt (half_lt_self ht₁)
  have hIcc_open : Set.Icc (-t₀) t₀ ⊆ Set.Ioo (-t₁) t₁ :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M₂_raw, hM₂_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd2_cont.mono hIcc_open)
  set M₂ : ℝ := max (M₂_raw + 1) 1
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hd2_b : ∀ t ∈ Set.Icc (-t₀) t₀, σ₀ ≤ deriv (deriv Λ) t ∧ deriv (deriv Λ) t ≤ M₂ := by
    intro t ht
    have ht_ball : t ∈ Metric.ball (0 : ℝ) r_d := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_le.mpr ht).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hrd_pos))
    have hub := hM₂_raw t ht
    rw [Real.norm_eq_abs] at hub
    exact ⟨hrd_sub ht_ball,
      (le_abs_self _).trans ((hub.trans (by linarith)).trans (le_max_left _ _))⟩
  rcases taylor2_bounds_of_deriv2_bounds ht₀_pos ht₀_lt hσ₀ hM₂_pos hΛ_C2 hd2_b with
    ⟨hsec, hmono, htan_strict, _⟩
  have h0_Icc : (0 : ℝ) ∈ Set.Icc (-t₀) t₀ := ⟨by linarith, ht₀_pos.le⟩
  have hneg_t₀ : deriv Λ (-t₀) < 0 := by
    have h1 := (hsec ⟨le_rfl, by linarith⟩ h0_Icc (by linarith)).1
    rw [hdΛ0] at h1; nlinarith
  have hpos_t₀ : 0 < deriv Λ t₀ := by
    have h1 := (hsec h0_Icc ⟨by linarith, le_rfl⟩ ht₀_pos).1
    rw [hdΛ0] at h1; nlinarith
  set δ_U : ℝ := min (-deriv Λ (-t₀)) (deriv Λ t₀)
  have hδ_U : 0 < δ_U := lt_min (neg_pos.mpr hneg_t₀) hpos_t₀
  let U : Set ℝ := Set.Ioo (-δ_U) δ_U
  have hexists_τ : ∀ α ∈ U, ∃ τ ∈ Set.Ioo (-t₀) t₀, deriv Λ τ = α := fun α hα ↦ by
    have hα_lo : deriv Λ (-t₀) < α := by
      have : δ_U ≤ -deriv Λ (-t₀) := min_le_left _ _
      linarith [hα.1]
    have hα_hi : α < deriv Λ t₀ := hα.2.trans_le (min_le_right _ _)
    have hd1_cont : ContinuousOn (deriv Λ) (Set.Icc (-t₀) t₀) :=
      (hΛ_C2.continuousOn_deriv_of_isOpen isOpen_Ioo (by decide)).mono hIcc_open
    obtain ⟨τ, hτ_Icc, hdτ⟩ := intermediate_value_Icc (by linarith : -t₀ ≤ t₀) hd1_cont
      ⟨hα_lo.le, hα_hi.le⟩
    refine ⟨τ, ⟨lt_of_le_of_ne hτ_Icc.1 fun heq ↦ ?_, lt_of_le_of_ne hτ_Icc.2 fun heq ↦ ?_⟩, hdτ⟩
    · rw [← heq] at hdτ; linarith
    · rw [heq] at hdτ; linarith
  classical
  let τFun : ℝ → ℝ := fun α ↦
    if h : ∃ τ ∈ Set.Ioo (-t₀) t₀, deriv Λ τ = α then Classical.choose h else 0
  have hτ_spec : ∀ {α : ℝ}, α ∈ U → τFun α ∈ Set.Ioo (-t₀) t₀ ∧ deriv Λ (τFun α) = α :=
      fun {α} hα ↦ by
    have hex := hexists_τ α hα
    dsimp only [τFun]; simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  let I : ℝ → ℝ := fun α ↦ α * τFun α - Λ (τFun α)
  have hI_strict_max : ∀ {α s : ℝ}, α ∈ U → s ∈ Set.Icc (-t₀) t₀ → s ≠ τFun α →
      α * s - Λ s < I α := fun {α s} hα hs hne ↦ by
    rcases hτ_spec hα with ⟨hτ_mem, hdτ⟩
    have htan := htan_strict hs (Set.Ioo_subset_Icc_self hτ_mem) hne
    have htan' : Λ (τFun α) + α * (s - τFun α) < Λ s := by rwa [hdτ] at htan
    dsimp only [I]
    linarith
  have h0_U : (0 : ℝ) ∈ U := ⟨by linarith, hδ_U⟩
  have hτ0 : τFun 0 = 0 := by
    rcases hτ_spec h0_U with ⟨hτ_mem, hdτ⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hmono (Set.Ioo_subset_Icc_self hτ_mem) h0_Icc hlt, hdτ, hdΛ0]
    · linarith [hmono h0_Icc (Set.Ioo_subset_Icc_self hτ_mem) hgt, hdτ, hdΛ0]
  have hI0 : I 0 = 0 := by dsimp only [I]; rw [hτ0, zero_mul, hΛ0, sub_zero]
  have hI_nn : ∀ α ∈ U, 0 ≤ I α := fun α hα ↦ by
    rcases eq_or_ne (0 : ℝ) (τFun α) with heq | hne
    · dsimp only [I]; rw [← heq, mul_zero, hΛ0, sub_zero]
    · have hlt := hI_strict_max hα h0_Icc hne
      rw [mul_zero, hΛ0, sub_zero] at hlt
      exact hlt.le
  have hI_sconv : StrictConvexOn ℝ U I := by
    refine ⟨convex_Ioo (-δ_U) δ_U, fun α₁ hα₁ α₂ hα₂ hne a b ha hb hab ↦ ?_⟩
    have hα_m : a • α₁ + b • α₂ ∈ U := (convex_Ioo (-δ_U) δ_U) hα₁ hα₂ ha.le hb.le hab
    set α_m : ℝ := a • α₁ + b • α₂
    set τ_m : ℝ := τFun α_m
    have hτ_m_Icc : τ_m ∈ Set.Icc (-t₀) t₀ := Set.Ioo_subset_Icc_self (hτ_spec hα_m).1
    have hle1 : α₁ * τ_m - Λ τ_m ≤ I α₁ := by
      rcases eq_or_ne τ_m (τFun α₁) with heq1 | hne1
      · dsimp only [I]; rw [← heq1]
      · exact (hI_strict_max hα₁ hτ_m_Icc hne1).le
    have hle2 : α₂ * τ_m - Λ τ_m ≤ I α₂ := by
      rcases eq_or_ne τ_m (τFun α₂) with heq2 | hne2
      · dsimp only [I]; rw [← heq2]
      · exact (hI_strict_max hα₂ hτ_m_Icc hne2).le
    have hnot_both : ¬ (τ_m = τFun α₁ ∧ τ_m = τFun α₂) := by
      rintro ⟨he1, he2⟩
      apply hne
      rw [← (hτ_spec hα₁).2, ← he1, he2, (hτ_spec hα₂).2]
    have hcomb : I α_m = a * (α₁ * τ_m - Λ τ_m) + b * (α₂ * τ_m - Λ τ_m) := by
      dsimp only [I, τ_m, α_m]
      simp only [smul_eq_mul]
      calc (a * α₁ + b * α₂) * τFun (a * α₁ + b * α₂) - Λ (τFun (a * α₁ + b * α₂))
        _ = (a * α₁ + b * α₂) * τFun (a * α₁ + b * α₂) -
              (a + b) * Λ (τFun (a * α₁ + b * α₂)) := by rw [hab, one_mul]
        _ = a * (α₁ * τFun (a * α₁ + b * α₂) - Λ (τFun (a * α₁ + b * α₂))) +
              b * (α₂ * τFun (a * α₁ + b * α₂) - Λ (τFun (a * α₁ + b * α₂))) := by ring
    change I α_m < a * I α₁ + b * I α₂
    rw [hcomb]
    by_cases he1 : τ_m = τFun α₁
    · have hne2 : τ_m ≠ τFun α₂ := fun he2 ↦ hnot_both ⟨he1, he2⟩
      have hlt2 := hI_strict_max hα₂ hτ_m_Icc hne2
      nlinarith [mul_lt_mul_of_pos_left hlt2 hb, mul_le_mul_of_nonneg_left hle1 ha.le]
    · have hlt1 := hI_strict_max hα₁ hτ_m_Icc he1
      nlinarith [mul_lt_mul_of_pos_left hlt1 ha, mul_le_mul_of_nonneg_left hle2 hb.le]
  have hpos_all : ∀ α ∈ U, 0 < α →
      (∀ᶠ n : ℕ in atTop, 0 < μ.real { x | (n : ℝ) * α ≤ birkhoffSum T φ n x }) ∧
        Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (μ.real { x | (n : ℝ) * α ≤ birkhoffSum T φ n x }))
          atTop (𝓝 (-I α)) := fun α hα hα_pos ↦ by
    rcases hτ_spec hα with ⟨hτ_mem, hdτ⟩
    have hτ_pos : 0 < τFun α := by
      by_contra hle
      have hle' : τFun α ≤ 0 := not_lt.mp hle
      rcases eq_or_lt_of_le hle' with heq | hlt
      · rw [heq, hdΛ0] at hdτ; linarith
      · linarith [hmono (Set.Ioo_subset_Icc_self hτ_mem) h0_Icc hlt, hdτ, hdΛ0]
    exact upper_tail_gartner_ellis_aux hT hφm hBφ0 hφb ht₀_pos ht₀_lt hσ₀ hM₂_pos hΛ_C2 hd2_b
      hcgf hα_pos ⟨hτ_pos, hτ_mem.2⟩ hdτ
  have hneg_all : ∀ α ∈ U, α < 0 →
      (∀ᶠ n : ℕ in atTop, 0 < μ.real { x | birkhoffSum T φ n x ≤ (n : ℝ) * α }) ∧
        Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (μ.real { x | birkhoffSum T φ n x ≤ (n : ℝ) * α }))
          atTop (𝓝 (-I α)) := fun α hα hα_neg ↦ by
    rcases hτ_spec hα with ⟨hτ_mem, hdτ⟩
    have hτ_neg : τFun α < 0 := by
      by_contra hge
      have hge' : 0 ≤ τFun α := not_lt.mp hge
      rcases eq_or_lt_of_le hge' with heq | hgt
      · rw [← heq, hdΛ0] at hdτ; linarith
      · linarith [hmono h0_Icc (Set.Ioo_subset_Icc_self hτ_mem) hgt, hdτ, hdΛ0]
    let Λ_neg : ℝ → ℝ := fun t ↦ Λ (-t)
    have hΛ_neg_C2 : ContDiffOn ℝ 2 Λ_neg (Set.Ioo (-t₁) t₁) :=
      hΛ_C2.comp contDiff_neg.contDiffOn fun t ht ↦ ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩
    have hd1_neg : ∀ t ∈ Set.Ioo (-t₁) t₁, deriv Λ_neg t = -deriv Λ (-t) := fun t ht ↦ by
      have hnt : -t ∈ Set.Ioo (-t₁) t₁ := ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩
      have hd_at : HasDerivAt Λ (deriv Λ (-t)) (-t) :=
        ((hΛ_C2.contDiffAt (isOpen_Ioo.mem_nhds hnt)).differentiableAt (by decide)).hasDerivAt
      have hc : HasDerivAt Λ_neg (-deriv Λ (-t)) t :=
        (hd_at.comp t (hasDerivAt_id t).neg).congr_deriv (by ring)
      exact hc.deriv
    have hd2_neg : ∀ t ∈ Set.Icc (-t₀) t₀,
        σ₀ ≤ deriv (deriv Λ_neg) t ∧ deriv (deriv Λ_neg) t ≤ M₂ := fun t ht ↦ by
      have ht_open : t ∈ Set.Ioo (-t₁) t₁ := hIcc_open ht
      have hnt_Icc : -t ∈ Set.Icc (-t₀) t₀ := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
      have hnt_open : -t ∈ Set.Ioo (-t₁) t₁ := hIcc_open hnt_Icc
      have hd2_at : HasDerivAt (deriv Λ) (deriv (deriv Λ) (-t)) (-t) :=
        ((hd1_C1.contDiffAt (isOpen_Ioo.mem_nhds hnt_open)).differentiableAt
          one_ne_zero).hasDerivAt
      have hc : HasDerivAt (fun s ↦ -deriv Λ (-s)) (deriv (deriv Λ) (-t)) t :=
        ((hd2_at.comp t (hasDerivAt_id t).neg).neg).congr_deriv (by ring)
      have hev_eq : deriv Λ_neg =ᶠ[𝓝 t] fun s ↦ -deriv Λ (-s) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_open] with s hs using hd1_neg s hs
      rw [(hc.congr_of_eventuallyEq hev_eq).deriv]
      exact hd2_b (-t) hnt_Icc
    have hcgf_neg : ∀ t ∈ Set.Ioo (-t₁) t₁,
        Tendsto
          (fun n : ℕ ↦
            (n : ℝ)⁻¹ * Real.log (∫ x, Real.exp (t * birkhoffSum T (-φ) n x) ∂μ))
          atTop (𝓝 (Λ_neg t)) := fun t ht ↦ by
      have hnt : -t ∈ Set.Ioo (-t₁) t₁ := ⟨neg_lt_neg ht.2, neg_lt.mp ht.1⟩
      refine (hcgf (-t) hnt).congr fun n ↦ ?_
      congr 2
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [birkhoffSum_neg_apply]; ring_nf
    have hdτ_neg : deriv Λ_neg (-τFun α) = -α := by
      rw [hd1_neg (-τFun α) (hIcc_open ⟨neg_le_neg hτ_mem.2.le, neg_le.mp hτ_mem.1.le⟩),
        neg_neg, hdτ]
    have hres := upper_tail_gartner_ellis_aux hT hφm.neg hBφ0
      (fun x ↦ by simpa using hφb x) ht₀_pos ht₀_lt hσ₀ hM₂_pos hΛ_neg_C2 hd2_neg hcgf_neg
      (neg_pos.mpr hα_neg) ⟨neg_pos.mpr hτ_neg, neg_lt.mp hτ_mem.1⟩ hdτ_neg
    have hset_eq : ∀ n : ℕ, { x | (n : ℝ) * (-α) ≤ birkhoffSum T (-φ) n x } =
        { x | birkhoffSum T φ n x ≤ (n : ℝ) * α } := fun n ↦ Set.ext fun x ↦ by
      simp only [Set.mem_ofPred_eq, birkhoffSum_neg_apply, mul_neg]
      constructor <;> intro h <;> linarith
    have hrate_eq : -((-α) * (-τFun α) - Λ_neg (-τFun α)) = -I α := by
      dsimp only [Λ_neg, I]; rw [neg_neg]; ring
    rw [hrate_eq] at hres
    exact ⟨hres.1.mono fun n hn ↦ by rwa [← hset_eq n],
      hres.2.congr fun n ↦ by rw [hset_eq n]⟩
  have hint_φ : Integrable φ μ :=
    Integrable.of_bound hφm.aestronglyMeasurable Bφ
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hφb x)
  exact ⟨U, I, isOpen_Ioo, convex_Ioo (-δ_U) δ_U, h0_U, hint_φ, hφ_mean, hI_sconv, hI0, hI_nn,
    fun α hα hpos ↦ (hpos_all α hα hpos).1,
    fun α hα hpos ↦ (hpos_all α hα hpos).2,
    fun α hα hneg ↦ (hneg_all α hα hneg).1,
    fun α hα hneg ↦ (hneg_all α hα hneg).2⟩

end LocalGartnerEllis

end Dynamics

end
