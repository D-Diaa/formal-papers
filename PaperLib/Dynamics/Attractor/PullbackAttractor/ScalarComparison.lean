module

public import PaperLib.Dynamics.Attractor.PullbackAttractor.ScalarFlow

import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuation, Monotone Blow-Up, and Comparison for Scalar Maximal Flows

This module establishes the continuation, blow-up dichotomy, order-propagation, differential
comparison, and barrier-trapping theorems for the canonical scalar maximal local flow
`PaperLib.Dynamics.scalarMaxFlow`, together with concrete Riccati blow-up and global linear
witnesses:
1. Forward and backward continuation from boundedness on $[s, b)$, $(a, s]$, $[s, \infty)$, and
   $(-\infty, s]$ (`PaperLib.Dynamics.Icc_subset_scalarMaxInterval_of_bdd_Ico`,
   `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_of_bdd_Ioc`,
   `PaperLib.Dynamics.Ici_subset_scalarMaxInterval_of_bdd`,
   `PaperLib.Dynamics.Iic_subset_scalarMaxInterval_of_bdd`).
2. Monotone blow-up dichotomy ($\lim = +\infty$ or $-\infty$) at finite endpoints
   `PaperLib.Dynamics.scalarBlowupPos` and `PaperLib.Dynamics.scalarBlowupNeg`
   (`PaperLib.Dynamics.tendsto_scalarMaxFlow_of_scalarBlowupPos_eq_coe`,
   `PaperLib.Dynamics.tendsto_scalarMaxFlow_of_scalarBlowupNeg_eq_coe`).
3. Propagation of finite-time $+\infty$ and $-\infty$ blow-up across ordered initial data in both
   forward and backward time (`PaperLib.Dynamics.exists_scalarBlowupPos_atBot_of_le`,
   `PaperLib.Dynamics.exists_scalarBlowupPos_atTop_of_le`,
   `PaperLib.Dynamics.exists_scalarBlowupNeg_atBot_of_le`,
   `PaperLib.Dynamics.exists_scalarBlowupNeg_atTop_of_le`).
4. Forward and backward subsolution/supersolution differential comparison on compact intervals and
   two-sided barrier trapping (`PaperLib.Dynamics.le_scalarMaxFlow_of_subsol_Icc`,
   `PaperLib.Dynamics.scalarMaxFlow_le_of_supersol_Icc`,
   `PaperLib.Dynamics.le_scalarMaxFlow_of_backward_Icc`,
   `PaperLib.Dynamics.scalarMaxFlow_le_of_backward_Icc`,
   `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_and_mem_Icc_of_barriers`,
   `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_and_mem_Icc_of_backward_barriers`).
5. Concrete Riccati finite-time blow-up witness $\dot{x} = x^2$, $x(0) = 1$, and global linear
   process witness $\dot{x} = -x$.

## Main declarations

- `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_of_bdd_Ico`,
  `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_of_bdd_Ioc`,
  `PaperLib.Dynamics.Ici_subset_scalarMaxInterval_of_bdd_on_Ico`,
  `PaperLib.Dynamics.Ici_subset_scalarMaxInterval_of_bdd`,
  `PaperLib.Dynamics.Iic_subset_scalarMaxInterval_of_bdd`: continuation from boundedness.
- `PaperLib.Dynamics.tendsto_scalarMaxFlow_of_scalarBlowupPos_eq_coe`,
  `PaperLib.Dynamics.tendsto_scalarMaxFlow_of_scalarBlowupNeg_eq_coe`: monotone blow-up dichotomy at
  finite interval endpoints.
- `PaperLib.Dynamics.exists_scalarBlowupPos_atBot_of_le`,
  `PaperLib.Dynamics.exists_scalarBlowupPos_atTop_of_le`,
  `PaperLib.Dynamics.exists_scalarBlowupNeg_atBot_of_le`,
  `PaperLib.Dynamics.exists_scalarBlowupNeg_atTop_of_le`: blow-up propagation under initial-state
  order.
- `PaperLib.Dynamics.le_scalarMaxFlow_of_subsol_Icc`,
  `PaperLib.Dynamics.le_scalarMaxFlow_of_subsol_within_Icc`,
  `PaperLib.Dynamics.scalarMaxFlow_le_of_supersol_Icc`,
  `PaperLib.Dynamics.scalarMaxFlow_le_of_supersol_within_Icc`,
  `PaperLib.Dynamics.le_scalarMaxFlow_of_backward_Icc`,
  `PaperLib.Dynamics.scalarMaxFlow_le_of_backward_Icc`,
  `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_and_mem_Icc_of_barriers`,
  `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_and_mem_Icc_of_backward_barriers`: forward and
  backward differential comparison and two-sided barrier trapping.
- `PaperLib.Dynamics.scalarMaxFlow_sq_zero_one`, `PaperLib.Dynamics.scalarMaxInterval_sq_zero_one`,
  `PaperLib.Dynamics.scalarBlowupPos_sq_zero_one`, `PaperLib.Dynamics.scalarMaxFlow_neg_id`,
  `PaperLib.Dynamics.isOrderPreservingProcessOn_scalarMaxFlow_neg_id`: concrete Riccati and linear
  witnesses.

- `\label{thm:pa-comp-blowup-order}`
  `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_of_bdd_Ico`,
  `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_of_bdd_Ioc`,
  `PaperLib.Dynamics.Ici_subset_scalarMaxInterval_of_bdd_on_Ico`,
  `PaperLib.Dynamics.Ici_subset_scalarMaxInterval_of_bdd`,
  `PaperLib.Dynamics.Iic_subset_scalarMaxInterval_of_bdd`,
  `PaperLib.Dynamics.tendsto_scalarMaxFlow_of_scalarBlowupPos_eq_coe`,
  `PaperLib.Dynamics.tendsto_scalarMaxFlow_of_scalarBlowupNeg_eq_coe`,
  `PaperLib.Dynamics.exists_scalarBlowupPos_atBot_of_le`,
  `PaperLib.Dynamics.exists_scalarBlowupPos_atTop_of_le`,
  `PaperLib.Dynamics.exists_scalarBlowupNeg_atBot_of_le`,
  `PaperLib.Dynamics.exists_scalarBlowupNeg_atTop_of_le`,
  `PaperLib.Dynamics.le_scalarMaxFlow_of_subsol_Icc`,
  `PaperLib.Dynamics.scalarMaxFlow_le_of_supersol_Icc`,
  `PaperLib.Dynamics.le_scalarMaxFlow_of_backward_Icc`,
  `PaperLib.Dynamics.scalarMaxFlow_le_of_backward_Icc`,
  `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_and_mem_Icc_of_barriers`,
  `PaperLib.Dynamics.Icc_subset_scalarMaxInterval_and_mem_Icc_of_backward_barriers`,
  `PaperLib.Dynamics.scalarMaxInterval_sq_zero_one`, `PaperLib.Dynamics.scalarMaxFlow_neg_id`.
-/

public section

open Filter Function Metric Real Set
open scoped NNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Continuation from boundedness -/

section Continuation

/-- **Forward continuation from boundedness**: if $s < b$, $[s, b) \subseteq I(s, x_0)$, and
$|x(t, s; x_0)|$ is bounded on $[s, b)$, then $b \in I(s, x_0)$ and $[s, b] \subseteq I(s, x_0)$. -/
theorem Icc_subset_scalarMaxInterval_of_bdd_Ico {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s b x₀ : ℝ} (hsb : s < b) (hsub : Ico s b ⊆ scalarMaxInterval F s x₀)
    (hbdd : ∃ R, ∀ t ∈ Ico s b, |scalarMaxFlow F t s x₀| ≤ R) :
    b ∈ scalarMaxInterval F s x₀ ∧ Icc s b ⊆ scalarMaxInterval F s x₀ := by
  obtain ⟨R₀, hR₀⟩ := hbdd
  have hR₀_nn : 0 ≤ R₀ := (abs_nonneg _).trans (hR₀ s ⟨le_rfl, hsb⟩)
  let R : ℝ := R₀ + 1
  have hR : 0 ≤ R := by positivity
  have hab : s - 1 ≤ b + 1 := by linarith
  obtain ⟨M, hM, L, _, hMb, hLb⟩ := clampScalarField_bounds hF hab hR
  have hG_cont := continuous_clampScalarField hF hab R
  have hG_lip : ∀ τ ∈ Icc (s - 1) (b + 1), ∀ x y,
      ‖clampScalarField F hab R τ x - clampScalarField F hab R τ y‖ ≤ L * ‖x - y‖ :=
    fun τ _ x y ↦ by simpa only [Real.norm_eq_abs] using hLb τ x y
  have hs_mem : s ∈ Icc (s - 1) (b + 1) := ⟨by linarith, by linarith⟩
  have hb_mem : b ∈ Icc (s - 1) (b + 1) := ⟨by linarith, by linarith⟩
  let w := ODE.nonautFlow (clampScalarField F hab R) (s - 1) (b + 1) s x₀
  have hw_eq : ∀ t ∈ Ico s b, w t = scalarMaxFlow F t s x₀ := fun t ht ↦ by
    have hst_sub : Icc s t ⊆ Icc (s - 1) (b + 1) :=
      fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2, ht.2]⟩
    have h1 := ODE.eq_nonautFlow_of_hasDerivWithinAt (a := s) (b := t) ⟨le_rfl, ht.1⟩
      (hG_cont.continuousOn.mono (prod_mono_left hst_sub)) (fun τ hτ ↦ hG_lip τ (hst_sub hτ))
      ((ODE.continuousOn_nonautFlow hs_mem hG_cont.continuousOn hG_lip x₀).mono hst_sub)
      (ODE.nonautFlow_init _ hs_mem x₀) (fun τ hτ ↦
        (ODE.hasDerivWithinAt_nonautFlow hs_mem hG_cont.continuousOn hG_lip x₀
          (hst_sub hτ)).mono hst_sub) ⟨ht.1, le_rfl⟩
    have h2 := ODE.eq_nonautFlow_of_hasDerivWithinAt (a := s) (b := t) ⟨le_rfl, ht.1⟩
      (hG_cont.continuousOn.mono (prod_mono_left hst_sub)) (fun τ hτ ↦ hG_lip τ (hst_sub hτ))
      ((continuousOn_scalarMaxFlow_time hF s x₀).mono
        (fun τ hτ ↦ hsub ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩))
      (scalarMaxFlow_self F s x₀) (fun τ hτ ↦ by
        have hτ_Ico : τ ∈ Ico s b := ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
        have hbR : |scalarMaxFlow F τ s x₀| ≤ R := by linarith [hR₀ τ hτ_Ico]
        rw [clampScalarField_eq_of_mem F hab (hst_sub hτ) hbR]
        exact (hasDerivAt_scalarMaxFlow hF (hsub hτ_Ico)).hasDerivWithinAt) ⟨ht.1, le_rfl⟩
    exact h1.trans h2.symm
  have hw_b : |w b| ≤ R₀ := by
    have hw_cont := ODE.continuousOn_nonautFlow hs_mem hG_cont.continuousOn hG_lip x₀ b hb_mem
    have hw_abs : ContinuousWithinAt (fun t ↦ |w t|) (Icc (s - 1) (b + 1)) b := hw_cont.abs
    have hmem_nhds : Icc (s - 1) (b + 1) ∈ 𝓝[<] b :=
      mem_of_superset (Ico_mem_nhdsLT (by linarith : s - 1 < b)) fun _ ht ↦
        ⟨ht.1, ht.2.le.trans (by linarith)⟩
    have htend : Tendsto (fun t ↦ |w t|) (𝓝[<] b) (𝓝 |w b|) :=
      hw_abs.tendsto.mono_left (nhdsWithin_le_of_mem hmem_nhds)
    exact le_of_tendsto htend (by
      filter_upwards [Ico_mem_nhdsLT hsb] with t ht
      rw [hw_eq t ht]
      exact hR₀ t ht)
  let h : ℝ := min (1 / 2) (1 / (2 * (M + 1)))
  have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
  have hJ_sub : Ioo (s - h) (b + h) ⊆ Ioo (s - 1) (b + 1) := fun t ht ↦
    ⟨by linarith [ht.1, min_le_left (1 / 2 : ℝ) (1 / (2 * (M + 1)))],
     by linarith [ht.2, min_le_left (1 / 2 : ℝ) (1 / (2 * (M + 1)))]⟩
  have hMh_le : ∀ d : ℝ, d ≤ h → 0 ≤ d → M * d ≤ 1 := fun d hd _ ↦ by
    calc M * d ≤ M * h := mul_le_mul_of_nonneg_left hd hM
      _ ≤ (M + 1) * (1 / (2 * (M + 1))) :=
        mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
      _ = 1 / 2 := by field_simp
      _ ≤ 1 := by norm_num
  have hw_sol : IsScalarIVPSolOn F s x₀ (Ioo (s - h) (b + h)) w := by
    refine ⟨⟨by linarith, by linarith⟩, ODE.nonautFlow_init _ hs_mem x₀, fun t ht ↦ ?_⟩
    have ht_Ioo := hJ_sub ht
    have ht_Icc := Ioo_subset_Icc_self ht_Ioo
    have hw_R : |w t| ≤ R := by
      rcases lt_or_ge t s with hts | hst
      · have hd := abs_nonautFlow_sub_le_bound x₀ hs_mem ht_Icc hG_cont hMb hG_lip
        have hts' : |t - s| ≤ h := abs_le.mpr ⟨by linarith [ht.1], by linarith⟩
        have hMh := hMh_le |t - s| hts' (abs_nonneg _)
        have hx₀_le : |x₀| ≤ R₀ := by simpa using hR₀ s ⟨le_rfl, hsb⟩
        linarith [abs_sub_abs_le_abs_sub (w t) x₀]
      · rcases lt_or_ge t b with htb | hbt
        · rw [hw_eq t ⟨hst, htb⟩]; linarith [hR₀ t ⟨hst, htb⟩]
        · have hcomp := ODE.nonautFlow_comp hs_mem hb_mem ht_Icc hG_cont.continuousOn hG_lip x₀
          have hd := abs_nonautFlow_sub_le_bound (w b) hb_mem ht_Icc hG_cont hMb hG_lip
          rw [hcomp] at hd
          have htb' : |t - b| ≤ h := abs_le.mpr ⟨by linarith, by linarith [ht.2]⟩
          have hMh := hMh_le |t - b| htb' (abs_nonneg _)
          linarith [abs_sub_abs_le_abs_sub (w t) (w b)]
    have hd := ODE.hasDerivAt_nonautFlow hs_mem hG_cont.continuousOn hG_lip x₀ ht_Ioo
    rw [clampScalarField_eq_of_mem F hab ht_Icc hw_R] at hd
    exact hd.hasDerivWithinAt
  have hb_in : b ∈ scalarMaxInterval F s x₀ :=
    subset_scalarMaxInterval_of_isOpen isOpen_Ioo ordConnected_Ioo hw_sol ⟨by linarith, by linarith⟩
  exact ⟨hb_in, (ordConnected_scalarMaxInterval F s x₀).out
    (mem_scalarMaxInterval_self hF s x₀) hb_in⟩

/-- **Backward continuation from boundedness**: if $a < s$, $(a, s] \subseteq I(s, x_0)$, and
$|x(t, s; x_0)|$ is bounded on $(a, s]$, then $a \in I(s, x_0)$ and $[a, s] \subseteq I(s, x_0)$. -/
theorem Icc_subset_scalarMaxInterval_of_bdd_Ioc {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {a s x₀ : ℝ} (has : a < s) (hsub : Ioc a s ⊆ scalarMaxInterval F s x₀)
    (hbdd : ∃ R, ∀ t ∈ Ioc a s, |scalarMaxFlow F t s x₀| ≤ R) :
    a ∈ scalarMaxInterval F s x₀ ∧ Icc a s ⊆ scalarMaxInterval F s x₀ := by
  obtain ⟨R, hR⟩ := hbdd
  have hsub_rev : Ico (-s) (-a) ⊆ scalarMaxInterval (fun τ y ↦ -F (-τ) y) (-s) x₀ := fun t ht ↦ by
    rw [scalarMaxInterval_timeRev, mem_preimage]
    exact hsub ⟨lt_neg.mp ht.2, neg_le.mp ht.1⟩
  have hbdd_rev : ∃ R, ∀ t ∈ Ico (-s) (-a),
      |scalarMaxFlow (fun τ y ↦ -F (-τ) y) t (-s) x₀| ≤ R := by
    refine ⟨R, fun t ht ↦ ?_⟩
    have hmt : -t ∈ Ioc a s := ⟨lt_neg.mp ht.2, neg_le.mp ht.1⟩
    have heq := scalarMaxFlow_timeRev hF (hsub hmt)
    rw [neg_neg] at heq
    rw [heq]
    exact hR (-t) hmt
  have h := Icc_subset_scalarMaxInterval_of_bdd_Ico hF.timeRev (neg_lt_neg has) hsub_rev hbdd_rev
  have ha_in : a ∈ scalarMaxInterval F s x₀ := by
    have h1 := h.1
    rw [scalarMaxInterval_timeRev, mem_preimage, neg_neg] at h1
    exact h1
  exact ⟨ha_in, (ordConnected_scalarMaxInterval F s x₀).out ha_in
    (mem_scalarMaxInterval_self hF s x₀)⟩

/-- Forward global ray continuation: if $x(\cdot, s; x_0)$ is bounded on every bounded forward
subinterval $[s, b) \subseteq I(s, x_0)$, then $[s, \infty) \subseteq I(s, x_0)$. -/
theorem Ici_subset_scalarMaxInterval_of_bdd_on_Ico {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s x₀ : ℝ}
    (hbdd : ∀ b > s, Ico s b ⊆ scalarMaxInterval F s x₀ →
      ∃ R, ∀ t ∈ Ico s b, |scalarMaxFlow F t s x₀| ≤ R) :
    Ici s ⊆ scalarMaxInterval F s x₀ := by
  intro t ht
  by_contra hnot
  have hle_top : scalarBlowupPos F s x₀ ≤ (t : EReal) := by
    rw [scalarBlowupPos_def]
    exact sSup_le fun _ ⟨r, hr, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr (by
      by_contra! htr
      exact hnot ((ordConnected_scalarMaxInterval F s x₀).out
        (mem_scalarMaxInterval_self hF s x₀) hr ⟨ht, htr.le⟩))
  have hs_lt := self_lt_scalarBlowupPos hF s x₀
  cases hpos : scalarBlowupPos F s x₀ with
  | bot => rw [hpos] at hs_lt; exact not_lt_bot hs_lt
  | top => rw [hpos] at hle_top; exact not_top_lt (lt_of_le_of_lt hle_top (EReal.coe_lt_top t))
  | coe b =>
    rw [hpos] at hs_lt
    have hsb : s < b := EReal.coe_lt_coe_iff.mp hs_lt
    have hIco : Ico s b ⊆ scalarMaxInterval F s x₀ := fun τ hτ ↦ by
      rw [scalarMaxInterval_eq_Ioo_ereal]
      exact ⟨lt_of_lt_of_le (scalarBlowupNeg_lt_self hF s x₀) (EReal.coe_le_coe_iff.mpr hτ.1),
        hpos ▸ EReal.coe_lt_coe_iff.mpr hτ.2⟩
    have hb_in := (Icc_subset_scalarMaxInterval_of_bdd_Ico hF hsb hIco (hbdd b hsb hIco)).1
    rw [scalarMaxInterval_eq_Ioo_ereal, hpos] at hb_in
    exact lt_irrefl _ hb_in.2

/-- Forward global ray continuation from a uniform bound on $[s, \infty) \cap I(s, x_0)$. -/
theorem Ici_subset_scalarMaxInterval_of_bdd {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s x₀ : ℝ} (hbdd : ∃ R, ∀ t ∈ Ici s ∩ scalarMaxInterval F s x₀, |scalarMaxFlow F t s x₀| ≤ R) :
    Ici s ⊆ scalarMaxInterval F s x₀ := by
  obtain ⟨R, hR⟩ := hbdd
  exact Ici_subset_scalarMaxInterval_of_bdd_on_Ico hF fun _ _ hsub ↦
    ⟨R, fun t ht ↦ hR t ⟨ht.1, hsub ht⟩⟩

/-- Backward global ray continuation from a uniform bound on $(-\infty, s] \cap I(s, x_0)$. -/
theorem Iic_subset_scalarMaxInterval_of_bdd {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s x₀ : ℝ} (hbdd : ∃ R, ∀ t ∈ Iic s ∩ scalarMaxInterval F s x₀, |scalarMaxFlow F t s x₀| ≤ R) :
    Iic s ⊆ scalarMaxInterval F s x₀ := by
  obtain ⟨R, hR⟩ := hbdd
  have hrev := Ici_subset_scalarMaxInterval_of_bdd hF.timeRev (s := -s) (x₀ := x₀) ⟨R, by
    rintro t ⟨ht1, ht2⟩
    rw [scalarMaxInterval_timeRev, mem_preimage] at ht2
    have heq := scalarMaxFlow_timeRev hF ht2
    rw [neg_neg] at heq
    rw [heq]
    exact hR (-t) ⟨neg_le.mp ht1, ht2⟩⟩
  intro t ht
  have h := hrev (neg_le_neg ht)
  rwa [scalarMaxInterval_timeRev, mem_preimage, neg_neg] at h

end Continuation

/-! ### 2. Monotone blow-up dichotomy and propagation under order -/

section MonotoneBlowup

/-- **Forward monotone blow-up dichotomy**: if $t^+(s, x_0) = b \in \mathbb{R}$, then $s < b$,
$[s, b) \subseteq I(s, x_0)$, $b \notin I(s, x_0)$, and $\lim_{t \uparrow b} x(t, s; x_0)$ is
either $+\infty$ or $-\infty$. -/
theorem tendsto_scalarMaxFlow_of_scalarBlowupPos_eq_coe {F : ℝ → ℝ → ℝ}
    (hF : IsLocallyStateLipschitz F) {s x₀ b : ℝ} (hb : scalarBlowupPos F s x₀ = (b : EReal)) :
    s < b ∧ Ico s b ⊆ scalarMaxInterval F s x₀ ∧ b ∉ scalarMaxInterval F s x₀ ∧
      (Tendsto (fun t ↦ scalarMaxFlow F t s x₀) (𝓝[<] b) atTop ∨
        Tendsto (fun t ↦ scalarMaxFlow F t s x₀) (𝓝[<] b) atBot) := by
  have hsb : s < b := EReal.coe_lt_coe_iff.mp (hb ▸ self_lt_scalarBlowupPos hF s x₀)
  have hIco : Ico s b ⊆ scalarMaxInterval F s x₀ := fun t ht ↦ by
    rw [scalarMaxInterval_eq_Ioo_ereal]
    exact ⟨lt_of_lt_of_le (scalarBlowupNeg_lt_self hF s x₀) (EReal.coe_le_coe_iff.mpr ht.1),
      hb ▸ EReal.coe_lt_coe_iff.mpr ht.2⟩
  have hb_not : b ∉ scalarMaxInterval F s x₀ := fun h ↦ by
    rw [scalarMaxInterval_eq_Ioo_ereal, hb] at h
    exact lt_irrefl _ h.2
  let u := fun t ↦ scalarMaxFlow F t s x₀
  have hu_cont : ContinuousOn u (Ico s b) := (continuousOn_scalarMaxFlow_time hF s x₀).mono hIco
  have hnorm_top : ∀ K : ℝ, ∃ τ ∈ Ico s b, ∀ t ∈ Ico τ b, K < |u t| := by
    intro K
    by_contra! hfreq
    let R : ℝ := max K 0 + 1
    have hR : 0 ≤ R + 1 := by positivity
    obtain ⟨M, hM, _, _, hMb, _⟩ := hF.exists_bound_and_lipschitz_on_Icc hsb.le hR
    let δ : ℝ := min ((b - s) / 2) (1 / (2 * (M + 1)))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    have hτ₀_mem : b - δ ∈ Ico s b :=
      ⟨by linarith [min_le_left ((b - s) / 2) (1 / (2 * (M + 1)))], by linarith⟩
    obtain ⟨τ₁, hτ₁, huτ₁⟩ := hfreq (b - δ) hτ₀_mem
    have huτ₁_R : |u τ₁| ≤ R - 1 := huτ₁.trans (by simp [R])
    have hτ₁_s : s ≤ τ₁ := hτ₀_mem.1.trans hτ₁.1
    have htail_bdd : ∀ t ∈ Ico τ₁ b, |u t| ≤ R := fun t ht ↦ by
      by_contra! hgt
      let S : Set ℝ := {σ ∈ Icc τ₁ t | R ≤ |u σ|}
      have hS_closed : IsClosed S := by
        have huc : ContinuousOn u (Icc τ₁ t) :=
          hu_cont.mono fun σ hσ ↦ ⟨hτ₁_s.trans hσ.1, lt_of_le_of_lt hσ.2 ht.2⟩
        exact isClosed_Icc.isClosed_le continuousOn_const huc.abs
      have hS_ne : S.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hgt.le⟩
      have hS_bdd : BddBelow S := ⟨τ₁, fun _ hσ ↦ hσ.1.1⟩
      let t₁ := sInf S
      have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
      have hτ₁_lt : τ₁ < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun hEq ↦ by
        rw [← hEq] at ht₁_mem; linarith [ht₁_mem.2]
      have hsub_t₁ : ∀ σ ∈ Ico τ₁ t₁, |u σ| ≤ R + 1 := fun σ hσ ↦ by
        have hnot_S : σ ∉ S := notMem_of_lt_csInf hσ.2 hS_bdd
        have hlt_R : |u σ| < R := by
          by_contra! hge; exact hnot_S ⟨⟨hσ.1, hσ.2.le.trans ht₁_mem.1.2⟩, hge⟩
        linarith
      have h_at_t₁ : |u t₁| ≤ R := by
        have huc : ContinuousOn u (Icc τ₁ t₁) :=
          hu_cont.mono fun σ hσ ↦ ⟨hτ₁_s.trans hσ.1,
            lt_of_le_of_lt (hσ.2.trans ht₁_mem.1.2) ht.2⟩
        have hc : ContinuousWithinAt (fun σ ↦ |u σ|) (Icc τ₁ t₁) t₁ :=
          huc.abs t₁ ⟨hτ₁_lt.le, le_rfl⟩
        exact le_of_tendsto (hc.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hτ₁_lt)))
          (by filter_upwards [Ico_mem_nhdsLT hτ₁_lt] with σ hσ
              have hnot_S : σ ∉ S := notMem_of_lt_csInf hσ.2 hS_bdd
              by_contra! hge; exact hnot_S ⟨⟨hσ.1, hσ.2.le.trans ht₁_mem.1.2⟩, hge.le⟩)
      have hsub_all : ∀ σ ∈ Icc τ₁ t₁, |u σ| ≤ R + 1 := fun σ hσ ↦ by
        rcases eq_or_lt_of_le hσ.2 with rfl | hlt
        · linarith
        · exact hsub_t₁ σ ⟨hσ.1, hlt⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := u) (f' := fun σ ↦ F σ (u σ)) (C := M) (s := Icc τ₁ t₁)
        (fun σ hσ ↦ (hasDerivAt_scalarMaxFlow hF
          (hIco ⟨hτ₁_s.trans hσ.1, lt_of_le_of_lt (hσ.2.trans ht₁_mem.1.2) ht.2⟩)).hasDerivWithinAt)
        (fun σ hσ ↦ by
          simpa only [Real.norm_eq_abs] using hMb σ
            ⟨hτ₁_s.trans hσ.1, (hσ.2.trans ht₁_mem.1.2).trans ht.2.le⟩ (u σ)
            (abs_le.mp (hsub_all σ hσ)))
        (convex_Icc τ₁ t₁) ⟨le_rfl, hτ₁_lt.le⟩ ⟨hτ₁_lt.le, le_rfl⟩
      simp only [Real.norm_eq_abs] at hmvt
      rw [abs_of_nonneg (sub_nonneg.mpr hτ₁_lt.le)] at hmvt
      have hlen : t₁ - τ₁ ≤ δ := by linarith [ht₁_mem.1.2, ht.2, hτ₁.1]
      have hMδ : M * (t₁ - τ₁) ≤ 1 / 2 := by
        calc M * (t₁ - τ₁) ≤ M * δ := mul_le_mul_of_nonneg_left hlen hM
          _ ≤ (M + 1) * (1 / (2 * (M + 1))) :=
            mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by positivity)
          _ = 1 / 2 := by field_simp
      linarith [abs_sub_abs_le_abs_sub (u t₁) (u τ₁), ht₁_mem.2]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hu_cont.mono fun σ hσ ↦ ⟨hσ.1, lt_of_le_of_lt hσ.2 hτ₁.2⟩)
    have hall : ∀ t ∈ Ico s b, |u t| ≤ max C R := fun t ht ↦ by
      rcases le_or_gt t τ₁ with hle | hgt
      · have hCt := hC t ⟨ht.1, hle⟩
        rw [Real.norm_eq_abs] at hCt
        exact hCt.trans (le_max_left _ _)
      · exact (htail_bdd t ⟨hgt.le, ht.2⟩).trans (le_max_right _ _)
    exact hb_not (Icc_subset_scalarMaxInterval_of_bdd_Ico hF hsb hIco ⟨max C R, hall⟩).1
  obtain ⟨τ₀, hτ₀, hne0⟩ := hnorm_top 0
  have hsign : (∀ t ∈ Ico τ₀ b, 0 < u t) ∨ (∀ t ∈ Ico τ₀ b, u t < 0) := by
    rcases lt_trichotomy (u τ₀) 0 with hneg | hzero | hpos
    · refine Or.inr fun t ht ↦ ?_
      by_contra! hge
      rcases eq_or_lt_of_le hge with h0 | hgt
      · linarith [hne0 t ht, show |u t| = 0 by simp [← h0]]
      · obtain ⟨c, hc, huc⟩ := intermediate_value_Icc ht.1
          (hu_cont.mono fun σ hσ ↦ ⟨hτ₀.1.trans hσ.1, lt_of_le_of_lt hσ.2 ht.2⟩)
          ⟨hneg.le, hgt.le⟩
        linarith [hne0 c ⟨hc.1, lt_of_le_of_lt hc.2 ht.2⟩, show |u c| = 0 by simp [huc]]
    · exfalso; linarith [hne0 τ₀ ⟨le_rfl, hτ₀.2⟩, show |u τ₀| = 0 by simp [hzero]]
    · refine Or.inl fun t ht ↦ ?_
      by_contra! hle
      obtain ⟨c, hc, huc⟩ := intermediate_value_Icc' ht.1
        (hu_cont.mono fun σ hσ ↦ ⟨hτ₀.1.trans hσ.1, lt_of_le_of_lt hσ.2 ht.2⟩)
        ⟨hle, hpos.le⟩
      linarith [hne0 c ⟨hc.1, lt_of_le_of_lt hc.2 ht.2⟩, show |u c| = 0 by simp [huc]]
  refine ⟨hsb, hIco, hb_not, ?_⟩
  rcases hsign with hpos | hneg
  · refine Or.inl (tendsto_atTop.mpr fun K ↦ ?_)
    obtain ⟨τK, hτK, hK⟩ := hnorm_top (max K 0)
    filter_upwards [Ico_mem_nhdsLT (max_lt hτ₀.2 hτK.2)] with t ht
    have hpos_t := hpos t ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have habs_t := hK t ⟨(le_max_right _ _).trans ht.1, ht.2⟩
    rw [abs_of_pos hpos_t] at habs_t
    exact ((le_max_left K 0).trans_lt habs_t).le
  · refine Or.inr (tendsto_atBot.mpr fun K ↦ ?_)
    obtain ⟨τK, hτK, hK⟩ := hnorm_top (max (-K) 0)
    filter_upwards [Ico_mem_nhdsLT (max_lt hτ₀.2 hτK.2)] with t ht
    have hneg_t := hneg t ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have habs_t := hK t ⟨(le_max_right _ _).trans ht.1, ht.2⟩
    rw [abs_of_neg hneg_t] at habs_t
    linarith [le_max_left (-K) 0]

/-- **Backward monotone blow-up dichotomy**: if $t^-(s, x_0) = a \in \mathbb{R}$, then $a < s$,
$(a, s] \subseteq I(s, x_0)$, $a \notin I(s, x_0)$, and $\lim_{t \downarrow a} x(t, s; x_0)$ is
either $+\infty$ or $-\infty$. -/
theorem tendsto_scalarMaxFlow_of_scalarBlowupNeg_eq_coe {F : ℝ → ℝ → ℝ}
    (hF : IsLocallyStateLipschitz F) {s x₀ a : ℝ} (ha : scalarBlowupNeg F s x₀ = (a : EReal)) :
    a < s ∧ Ioc a s ⊆ scalarMaxInterval F s x₀ ∧ a ∉ scalarMaxInterval F s x₀ ∧
      (Tendsto (fun t ↦ scalarMaxFlow F t s x₀) (𝓝[>] a) atTop ∨
        Tendsto (fun t ↦ scalarMaxFlow F t s x₀) (𝓝[>] a) atBot) := by
  have hrev_pos : scalarBlowupPos (fun τ y ↦ -F (-τ) y) (-s) x₀ = ((-a : ℝ) : EReal) := by
    rw [scalarBlowupPos_timeRev, ha]; rfl
  obtain ⟨hsb, hIco, hb_not, htend⟩ :=
    tendsto_scalarMaxFlow_of_scalarBlowupPos_eq_coe hF.timeRev hrev_pos
  have has : a < s := neg_lt_neg_iff.mp hsb
  have hIoc : Ioc a s ⊆ scalarMaxInterval F s x₀ := fun t ht ↦ by
    have h := hIco ⟨neg_le_neg ht.2, neg_lt_neg ht.1⟩
    rwa [scalarMaxInterval_timeRev, mem_preimage, neg_neg] at h
  have ha_not : a ∉ scalarMaxInterval F s x₀ := fun ha_in ↦ hb_not (by
    rw [scalarMaxInterval_timeRev, mem_preimage, neg_neg]; exact ha_in)
  have hnhds : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] a) (𝓝[<] (-a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ ht ↦ neg_lt_neg ht⟩
  have hcongr : (fun t ↦ scalarMaxFlow (fun τ y ↦ -F (-τ) y) (-t) (-s) x₀) =ᶠ[𝓝[>] a]
      (fun t ↦ scalarMaxFlow F t s x₀) := by
    filter_upwards [Ioc_mem_nhdsGT has] with t ht
    exact scalarMaxFlow_timeRev hF (hIoc ht)
  refine ⟨has, hIoc, ha_not, ?_⟩
  rcases htend with htop | hbot
  · exact Or.inl ((htop.comp hnhds).congr' hcongr)
  · exact Or.inr ((hbot.comp hnhds).congr' hcongr)

/-- **Forward $-\infty$ blow-up propagation under order**: if $x_0 \le y_0$ and $x(\cdot, s; y_0)$
blows up to $-\infty$ at a finite forward endpoint $b = t^+(s, y_0)$, then $x(\cdot, s; x_0)$ also
blows up to $-\infty$ at a finite endpoint $b' \in (s, b]$. -/
theorem exists_scalarBlowupPos_atBot_of_le {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s x₀ y₀ b : ℝ} (hxy : x₀ ≤ y₀) (hb : scalarBlowupPos F s y₀ = (b : EReal))
    (htend : Tendsto (fun t ↦ scalarMaxFlow F t s y₀) (𝓝[<] b) atBot) :
    ∃ b' ≤ b, s < b' ∧ scalarBlowupPos F s x₀ = (b' : EReal) ∧
      Tendsto (fun t ↦ scalarMaxFlow F t s x₀) (𝓝[<] b') atBot := by
  obtain ⟨hsb, hIco_y, _, _⟩ := tendsto_scalarMaxFlow_of_scalarBlowupPos_eq_coe hF hb
  have hle_b : scalarBlowupPos F s x₀ ≤ (b : EReal) := by
    by_contra! hgt
    have hb_in_x : b ∈ scalarMaxInterval F s x₀ := by
      rw [scalarMaxInterval_eq_Ioo_ereal]
      exact ⟨lt_of_lt_of_le (scalarBlowupNeg_lt_self hF s x₀) (EReal.coe_le_coe_iff.mpr hsb.le),
        hgt⟩
    have hIcc_x : Icc s b ⊆ scalarMaxInterval F s x₀ :=
      (ordConnected_scalarMaxInterval F s x₀).out (mem_scalarMaxInterval_self hF s x₀) hb_in_x
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_scalarMaxFlow_time hF s x₀).mono hIcc_x)
    have hbot_ev := (tendsto_atBot.mp htend (-C - 1)).and (Ico_mem_nhdsLT hsb)
    obtain ⟨t, ht_lt, ht_Ico⟩ := hbot_ev.exists
    have hmono := scalarMaxFlow_mono hF hxy (hIcc_x ⟨ht_Ico.1, ht_Ico.2.le⟩) (hIco_y ht_Ico)
    have hCt := hC t ⟨ht_Ico.1, ht_Ico.2.le⟩
    rw [Real.norm_eq_abs] at hCt
    have hlow : -C ≤ scalarMaxFlow F t s x₀ := neg_le_of_abs_le hCt
    linarith
  have hs_lt := self_lt_scalarBlowupPos hF s x₀
  cases hpos_x : scalarBlowupPos F s x₀ with
  | bot => rw [hpos_x] at hs_lt; exact False.elim (not_lt_bot hs_lt)
  | top =>
    rw [hpos_x] at hle_b
    exact False.elim (not_top_lt (lt_of_le_of_lt hle_b (EReal.coe_lt_top b)))
  | coe b' =>
    rw [hpos_x] at hle_b hs_lt
    have hb'b : b' ≤ b := EReal.coe_le_coe_iff.mp hle_b
    have hsb' : s < b' := EReal.coe_lt_coe_iff.mp hs_lt
    obtain ⟨_, hIco_x, _, hdich⟩ := tendsto_scalarMaxFlow_of_scalarBlowupPos_eq_coe hF hpos_x
    refine ⟨b', hb'b, hsb', rfl, ?_⟩
    rcases hdich with htop | hbot
    · exfalso
      rcases eq_or_lt_of_le hb'b with rfl | hlt_b
      · obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ :=
          (((tendsto_atTop.mp htop 1).and (tendsto_atBot.mp htend 0)).and
            (Ico_mem_nhdsLT hsb')).exists
        linarith [scalarMaxFlow_mono hF hxy (hIco_x ht3) (hIco_y ht3)]
      · have hb'_y : b' ∈ scalarMaxInterval F s y₀ := hIco_y ⟨hsb'.le, hlt_b⟩
        have hy_cont : Tendsto (fun t ↦ scalarMaxFlow F t s y₀) (𝓝[<] b')
            (𝓝 (scalarMaxFlow F b' s y₀)) :=
          (hasDerivAt_scalarMaxFlow hF hb'_y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hy_ev := hy_cont.eventually (gt_mem_nhds (lt_add_one (scalarMaxFlow F b' s y₀)))
        have hx_ev := tendsto_atTop.mp htop (scalarMaxFlow F b' s y₀ + 2)
        obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hx_ev.and hy_ev).and (Ico_mem_nhdsLT hsb')).exists
        linarith [scalarMaxFlow_mono hF hxy (hIco_x ht3) (hIco_y ⟨ht3.1, ht3.2.trans hlt_b⟩)]
    · exact hbot

/-- **Forward $+\infty$ blow-up propagation under order**: if $x_0 \le y_0$ and $x(\cdot, s; x_0)$
blows up to $+\infty$ at a finite forward endpoint $b = t^+(s, x_0)$, then $x(\cdot, s; y_0)$ also
blows up to $+\infty$ at a finite endpoint $b' \in (s, b]$. -/
theorem exists_scalarBlowupPos_atTop_of_le {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s x₀ y₀ b : ℝ} (hxy : x₀ ≤ y₀) (hb : scalarBlowupPos F s x₀ = (b : EReal))
    (htend : Tendsto (fun t ↦ scalarMaxFlow F t s x₀) (𝓝[<] b) atTop) :
    ∃ b' ≤ b, s < b' ∧ scalarBlowupPos F s y₀ = (b' : EReal) ∧
      Tendsto (fun t ↦ scalarMaxFlow F t s y₀) (𝓝[<] b') atTop := by
  obtain ⟨hsb, hIco_x, _, _⟩ := tendsto_scalarMaxFlow_of_scalarBlowupPos_eq_coe hF hb
  have hb_rev : scalarBlowupPos (fun τ y ↦ -F τ (-y)) s (-x₀) = (b : EReal) := by
    rw [scalarBlowupPos_stateRev]; exact hb
  have htend_rev : Tendsto (fun t ↦ scalarMaxFlow (fun τ y ↦ -F τ (-y)) t s (-x₀))
      (𝓝[<] b) atBot := by
    refine (tendsto_neg_atTop_atBot.comp htend).congr' ?_
    filter_upwards [Ico_mem_nhdsLT hsb] with t ht
    exact (scalarMaxFlow_stateRev hF (hIco_x ht)).symm
  obtain ⟨b', hb'b, hsb', hpos_y, hbot_y⟩ :=
    exists_scalarBlowupPos_atBot_of_le hF.stateRev (neg_le_neg hxy) hb_rev htend_rev
  rw [scalarBlowupPos_stateRev] at hpos_y
  obtain ⟨_, hIco_y, _, _⟩ := tendsto_scalarMaxFlow_of_scalarBlowupPos_eq_coe hF hpos_y
  refine ⟨b', hb'b, hsb', hpos_y, (tendsto_neg_atBot_atTop.comp hbot_y).congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT hsb'] with t ht
  simp [scalarMaxFlow_stateRev hF (hIco_y ht)]

/-- **Backward $-\infty$ blow-up propagation under order**: if $x_0 \le y_0$ and $x(\cdot, s; y_0)$
blows up to $-\infty$ as $t \downarrow a = t^-(s, y_0)$, then $x(\cdot, s; x_0)$ blows up to
$-\infty$ at some $a' \in [a, s)$. -/
theorem exists_scalarBlowupNeg_atBot_of_le {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s x₀ y₀ a : ℝ} (hxy : x₀ ≤ y₀) (ha : scalarBlowupNeg F s y₀ = (a : EReal))
    (htend : Tendsto (fun t ↦ scalarMaxFlow F t s y₀) (𝓝[>] a) atBot) :
    ∃ a' ≥ a, a' < s ∧ scalarBlowupNeg F s x₀ = (a' : EReal) ∧
      Tendsto (fun t ↦ scalarMaxFlow F t s x₀) (𝓝[>] a') atBot := by
  obtain ⟨has, hIoc_y, _, _⟩ := tendsto_scalarMaxFlow_of_scalarBlowupNeg_eq_coe hF ha
  have hrev_y : scalarBlowupPos (fun τ y ↦ -F (-τ) y) (-s) y₀ = ((-a : ℝ) : EReal) := by
    rw [scalarBlowupPos_timeRev, ha]; rfl
  have hnhds_b : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (-a)) (𝓝[>] a) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_neg] using (continuous_neg.tendsto (-a)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ lt_neg.mp (mem_Iio.mp ht)⟩
  have htend_rev : Tendsto (fun t ↦ scalarMaxFlow (fun τ y ↦ -F (-τ) y) t (-s) y₀)
      (𝓝[<] (-a)) atBot := by
    refine (htend.comp hnhds_b).congr' ?_
    filter_upwards [Ico_mem_nhdsLT (neg_lt_neg has)] with t ht
    have hmt : -t ∈ Ioc a s := ⟨lt_neg.mp ht.2, neg_le.mp ht.1⟩
    simpa only [Function.comp_def, neg_neg] using (scalarMaxFlow_timeRev hF (hIoc_y hmt)).symm
  obtain ⟨b', hb'b, _, hpos_x, hbot_x⟩ :=
    exists_scalarBlowupPos_atBot_of_le hF.timeRev hxy hrev_y htend_rev
  have hneg_x : scalarBlowupNeg F s x₀ = ((-b' : ℝ) : EReal) := by
    rw [scalarBlowupPos_timeRev] at hpos_x
    exact neg_inj.mp (by simpa using hpos_x)
  obtain ⟨has', hIoc_x, _, _⟩ := tendsto_scalarMaxFlow_of_scalarBlowupNeg_eq_coe hF hneg_x
  have hnhds_f : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (-b')) (𝓝[<] b') :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_neg] using (continuous_neg.tendsto (-b')).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ neg_lt.mp (mem_Ioi.mp ht)⟩
  refine ⟨-b', le_neg.mp hb'b, has', hneg_x, (hbot_x.comp hnhds_f).congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT has'] with t ht
  exact scalarMaxFlow_timeRev hF (hIoc_x ht)

/-- **Backward $+\infty$ blow-up propagation under order**: if $x_0 \le y_0$ and $x(\cdot, s; x_0)$
blows up to $+\infty$ as $t \downarrow a = t^-(s, x_0)$, then $x(\cdot, s; y_0)$ blows up to
$+\infty$ at some $a' \in [a, s)$. -/
theorem exists_scalarBlowupNeg_atTop_of_le {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s x₀ y₀ a : ℝ} (hxy : x₀ ≤ y₀) (ha : scalarBlowupNeg F s x₀ = (a : EReal))
    (htend : Tendsto (fun t ↦ scalarMaxFlow F t s x₀) (𝓝[>] a) atTop) :
    ∃ a' ≥ a, a' < s ∧ scalarBlowupNeg F s y₀ = (a' : EReal) ∧
      Tendsto (fun t ↦ scalarMaxFlow F t s y₀) (𝓝[>] a') atTop := by
  obtain ⟨has, hIoc_x, _, _⟩ := tendsto_scalarMaxFlow_of_scalarBlowupNeg_eq_coe hF ha
  have hrev_x : scalarBlowupPos (fun τ y ↦ -F (-τ) y) (-s) x₀ = ((-a : ℝ) : EReal) := by
    rw [scalarBlowupPos_timeRev, ha]; rfl
  have hnhds_b : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (-a)) (𝓝[>] a) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_neg] using (continuous_neg.tendsto (-a)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ lt_neg.mp (mem_Iio.mp ht)⟩
  have htend_rev : Tendsto (fun t ↦ scalarMaxFlow (fun τ y ↦ -F (-τ) y) t (-s) x₀)
      (𝓝[<] (-a)) atTop := by
    refine (htend.comp hnhds_b).congr' ?_
    filter_upwards [Ico_mem_nhdsLT (neg_lt_neg has)] with t ht
    have hmt : -t ∈ Ioc a s := ⟨lt_neg.mp ht.2, neg_le.mp ht.1⟩
    simpa only [Function.comp_def, neg_neg] using (scalarMaxFlow_timeRev hF (hIoc_x hmt)).symm
  obtain ⟨b', hb'b, _, hpos_y, htop_y⟩ :=
    exists_scalarBlowupPos_atTop_of_le hF.timeRev hxy hrev_x htend_rev
  have hneg_y : scalarBlowupNeg F s y₀ = ((-b' : ℝ) : EReal) := by
    rw [scalarBlowupPos_timeRev] at hpos_y
    exact neg_inj.mp (by simpa using hpos_y)
  obtain ⟨has', hIoc_y, _, _⟩ := tendsto_scalarMaxFlow_of_scalarBlowupNeg_eq_coe hF hneg_y
  have hnhds_f : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (-b')) (𝓝[<] b') :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_neg] using (continuous_neg.tendsto (-b')).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ ht ↦ neg_lt.mp (mem_Ioi.mp ht)⟩
  refine ⟨-b', le_neg.mp hb'b, has', hneg_y, (htop_y.comp hnhds_f).congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT has'] with t ht
  exact scalarMaxFlow_timeRev hF (hIoc_y ht)

end MonotoneBlowup

/-! ### 3. Differential comparison and two-sided barrier trapping -/

section ComparisonAndBarriers

/-- **Forward subsolution comparison on $[s, b]$**: if $[s, b] \subseteq I(s, x_0)$, $v$ is
continuous on $[s, b]$ with $v(s) \le x_0$ and $v'(t) \le F(t, v(t))$ on $(s, b)$, then
$v(t) \le x(t, s; x_0)$ for all $t \in [s, b]$. -/
theorem le_scalarMaxFlow_of_subsol_Icc {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s b x₀ : ℝ} {v v' : ℝ → ℝ} (hsub : Icc s b ⊆ scalarMaxInterval F s x₀)
    (hv_cont : ContinuousOn v (Icc s b)) (hv_deriv : ∀ t ∈ Ioo s b, HasDerivAt v (v' t) t)
    (hv_le : ∀ t ∈ Ioo s b, v' t ≤ F t (v t)) (hinit : v s ≤ x₀) :
    ∀ t ∈ Icc s b, v t ≤ scalarMaxFlow F t s x₀ := by
  intro t ht
  have hsb : s ≤ b := ht.1.trans ht.2
  let u := fun τ ↦ scalarMaxFlow F τ s x₀
  have hu_cont : ContinuousOn u (Icc s b) := (continuousOn_scalarMaxFlow_time hF s x₀).mono hsub
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  let R := max (max R₁ R₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨_, _, L, hL, _, hLb⟩ := clampScalarField_bounds hF hsb hR
  exact ODE.ode_comparison_le_of_le (F := clampScalarField F hsb R) hL hv_cont hu_cont hv_deriv
    (fun τ hτ ↦ hasDerivAt_scalarMaxFlow hF (hsub (Ioo_subset_Icc_self hτ)))
    (fun τ _ y₁ y₂ hy ↦ (le_abs_self _).trans <| by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using hLb τ y₁ y₂)
    (fun τ hτ ↦ by
      have hRτ := hR₁ τ (Ioo_subset_Icc_self hτ)
      rw [Real.norm_eq_abs] at hRτ
      have hb₁ : |v τ| ≤ R := hRτ.trans ((le_max_left _ _).trans (le_max_left _ _))
      rw [clampScalarField_eq_of_mem F hsb (Ioo_subset_Icc_self hτ) hb₁]
      exact hv_le τ hτ)
    (fun τ hτ ↦ by
      have hRτ := hR₂ τ (Ioo_subset_Icc_self hτ)
      rw [Real.norm_eq_abs] at hRτ
      have hb₂ : |u τ| ≤ R := hRτ.trans ((le_max_right _ _).trans (le_max_left _ _))
      rw [clampScalarField_eq_of_mem F hsb (Ioo_subset_Icc_self hτ) hb₂])
    (by simpa [u] using hinit) t ht

/-- Within-interval derivative form of `PaperLib.Dynamics.le_scalarMaxFlow_of_subsol_Icc`. -/
theorem le_scalarMaxFlow_of_subsol_within_Icc {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s b x₀ : ℝ} {v v' : ℝ → ℝ} (hsub : Icc s b ⊆ scalarMaxInterval F s x₀)
    (hv_deriv : ∀ t ∈ Icc s b, HasDerivWithinAt v (v' t) (Icc s b) t)
    (hv_le : ∀ t ∈ Icc s b, v' t ≤ F t (v t)) (hinit : v s ≤ x₀) :
    ∀ t ∈ Icc s b, v t ≤ scalarMaxFlow F t s x₀ :=
  le_scalarMaxFlow_of_subsol_Icc hF hsub (fun t ht ↦ (hv_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hv_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht ↦ hv_le t (Ioo_subset_Icc_self ht)) hinit

/-- **Forward supersolution comparison on $[s, b]$**: if $[s, b] \subseteq I(s, x_0)$, $v$ is
continuous on $[s, b]$ with $x_0 \le v(s)$ and $F(t, v(t)) \le v'(t)$ on $(s, b)$, then
$x(t, s; x_0) \le v(t)$ for all $t \in [s, b]$. -/
theorem scalarMaxFlow_le_of_supersol_Icc {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s b x₀ : ℝ} {v v' : ℝ → ℝ} (hsub : Icc s b ⊆ scalarMaxInterval F s x₀)
    (hv_cont : ContinuousOn v (Icc s b)) (hv_deriv : ∀ t ∈ Ioo s b, HasDerivAt v (v' t) t)
    (hv_ge : ∀ t ∈ Ioo s b, F t (v t) ≤ v' t) (hinit : x₀ ≤ v s) :
    ∀ t ∈ Icc s b, scalarMaxFlow F t s x₀ ≤ v t := by
  have hsub_rev : Icc s b ⊆ scalarMaxInterval (fun τ y ↦ -F τ (-y)) s (-x₀) := by
    rwa [scalarMaxInterval_stateRev]
  have h := le_scalarMaxFlow_of_subsol_Icc hF.stateRev hsub_rev hv_cont.neg
    (fun t ht ↦ (hv_deriv t ht).neg) (fun t ht ↦ by simp [neg_le_neg (hv_ge t ht)])
    (neg_le_neg hinit)
  intro t ht
  have ht' := h t ht
  rw [scalarMaxFlow_stateRev hF (hsub ht)] at ht'
  exact neg_le_neg_iff.mp ht'

/-- Within-interval derivative form of `PaperLib.Dynamics.scalarMaxFlow_le_of_supersol_Icc`. -/
theorem scalarMaxFlow_le_of_supersol_within_Icc {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {s b x₀ : ℝ} {v v' : ℝ → ℝ} (hsub : Icc s b ⊆ scalarMaxInterval F s x₀)
    (hv_deriv : ∀ t ∈ Icc s b, HasDerivWithinAt v (v' t) (Icc s b) t)
    (hv_ge : ∀ t ∈ Icc s b, F t (v t) ≤ v' t) (hinit : x₀ ≤ v s) :
    ∀ t ∈ Icc s b, scalarMaxFlow F t s x₀ ≤ v t :=
  scalarMaxFlow_le_of_supersol_Icc hF hsub (fun t ht ↦ (hv_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hv_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun t ht ↦ hv_ge t (Ioo_subset_Icc_self ht)) hinit

/-- **Backward lower comparison on $[a, s]$**: if $[a, s] \subseteq I(s, x_0)$, $v$ is continuous
on $[a, s]$ with $v(s) \le x_0$ and $F(t, v(t)) \le v'(t)$ on $(a, s)$, then
$v(t) \le x(t, s; x_0)$ for all $t \in [a, s]$. -/
theorem le_scalarMaxFlow_of_backward_Icc {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {a s x₀ : ℝ} {v v' : ℝ → ℝ} (hsub : Icc a s ⊆ scalarMaxInterval F s x₀)
    (hv_cont : ContinuousOn v (Icc a s)) (hv_deriv : ∀ t ∈ Ioo a s, HasDerivAt v (v' t) t)
    (hv_ge : ∀ t ∈ Ioo a s, F t (v t) ≤ v' t) (hinit : v s ≤ x₀) :
    ∀ t ∈ Icc a s, v t ≤ scalarMaxFlow F t s x₀ := by
  have hsub_rev : Icc (-s) (-a) ⊆ scalarMaxInterval (fun τ y ↦ -F (-τ) y) (-s) x₀ := fun τ hτ ↦ by
    rw [scalarMaxInterval_timeRev, mem_preimage]; exact hsub ⟨le_neg.mp hτ.2, neg_le.mp hτ.1⟩
  have h := le_scalarMaxFlow_of_subsol_Icc hF.timeRev hsub_rev
    (v := fun τ ↦ v (-τ)) (v' := fun τ ↦ -v' (-τ))
    (hv_cont.comp continuous_neg.continuousOn fun τ hτ ↦ ⟨le_neg.mp hτ.2, neg_le.mp hτ.1⟩)
    (fun τ hτ ↦ by
      have hτ' : -τ ∈ Ioo a s := ⟨lt_neg.mp (mem_Ioo.mp hτ).2, neg_lt.mp (mem_Ioo.mp hτ).1⟩
      have hd := (hv_deriv (-τ) hτ').comp τ (hasDerivAt_id τ).neg
      simpa only [Function.comp_def] using hd.congr_deriv (by ring))
    (fun τ hτ ↦ neg_le_neg (hv_ge (-τ)
      ⟨lt_neg.mp (mem_Ioo.mp hτ).2, neg_lt.mp (mem_Ioo.mp hτ).1⟩))
    (by simpa using hinit)
  intro t ht
  have ht' := h (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  simpa only [neg_neg, scalarMaxFlow_timeRev hF (hsub ht)] using ht'

/-- **Backward upper comparison on $[a, s]$**: if $[a, s] \subseteq I(s, x_0)$, $v$ is continuous
on $[a, s]$ with $x_0 \le v(s)$ and $v'(t) \le F(t, v(t))$ on $(a, s)$, then
$x(t, s; x_0) \le v(t)$ for all $t \in [a, s]$. -/
theorem scalarMaxFlow_le_of_backward_Icc {F : ℝ → ℝ → ℝ} (hF : IsLocallyStateLipschitz F)
    {a s x₀ : ℝ} {v v' : ℝ → ℝ} (hsub : Icc a s ⊆ scalarMaxInterval F s x₀)
    (hv_cont : ContinuousOn v (Icc a s)) (hv_deriv : ∀ t ∈ Ioo a s, HasDerivAt v (v' t) t)
    (hv_le : ∀ t ∈ Ioo a s, v' t ≤ F t (v t)) (hinit : x₀ ≤ v s) :
    ∀ t ∈ Icc a s, scalarMaxFlow F t s x₀ ≤ v t := by
  have hsub_rev : Icc a s ⊆ scalarMaxInterval (fun τ y ↦ -F τ (-y)) s (-x₀) := by
    rwa [scalarMaxInterval_stateRev]
  have h := le_scalarMaxFlow_of_backward_Icc hF.stateRev hsub_rev hv_cont.neg
    (fun t ht ↦ (hv_deriv t ht).neg) (fun t ht ↦ by simp [neg_le_neg (hv_le t ht)])
    (neg_le_neg hinit)
  intro t ht
  have ht' := h t ht
  rw [scalarMaxFlow_stateRev hF (hsub ht)] at ht'
  exact neg_le_neg_iff.mp ht'

/-- **Forward two-sided subsolution/supersolution barrier trapping on $[s, b]$**: if $s \le b$,
$\alpha$ is a continuous subsolution and $\beta$ is a continuous supersolution on $[s, b]$ with
$\alpha(s) \le x_0 \le \beta(s)$, then $[s, b] \subseteq I(s, x_0)$ and
$\alpha(t) \le x(t, s; x_0) \le \beta(t)$ for all $t \in [s, b]$. -/
theorem Icc_subset_scalarMaxInterval_and_mem_Icc_of_barriers {F : ℝ → ℝ → ℝ}
    (hF : IsLocallyStateLipschitz F) {s b x₀ : ℝ} {α β α' β' : ℝ → ℝ} (hsb : s ≤ b)
    (hα_cont : ContinuousOn α (Icc s b)) (hβ_cont : ContinuousOn β (Icc s b))
    (hα_deriv : ∀ t ∈ Ioo s b, HasDerivAt α (α' t) t)
    (hβ_deriv : ∀ t ∈ Ioo s b, HasDerivAt β (β' t) t)
    (hα_le : ∀ t ∈ Ioo s b, α' t ≤ F t (α t)) (hβ_ge : ∀ t ∈ Ioo s b, F t (β t) ≤ β' t)
    (hα_init : α s ≤ x₀) (hβ_init : x₀ ≤ β s) :
    Icc s b ⊆ scalarMaxInterval F s x₀ ∧
      ∀ t ∈ Icc s b, α t ≤ scalarMaxFlow F t s x₀ ∧ scalarMaxFlow F t s x₀ ≤ β t := by
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hα_cont
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ_cont
  let R := max (max R₁ R₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨_, _, L, hL, _, hLb⟩ := clampScalarField_bounds hF hsb hR
  have hG_cont := continuous_clampScalarField hF hsb R
  have hG_lip : ∀ τ ∈ Icc s b, ∀ x y,
      ‖clampScalarField F hsb R τ x - clampScalarField F hsb R τ y‖ ≤ L * ‖x - y‖ :=
    fun τ _ x y ↦ by simpa only [Real.norm_eq_abs] using hLb τ x y
  have hs_mem : s ∈ Icc s b := ⟨le_rfl, hsb⟩
  let w := ODE.nonautFlow (clampScalarField F hsb R) s b s x₀
  have hw_cont := ODE.continuousOn_nonautFlow hs_mem hG_cont.continuousOn hG_lip x₀
  have hw_deriv : ∀ t ∈ Ioo s b, HasDerivAt w (clampScalarField F hsb R t (w t)) t :=
    fun _ ht ↦ ODE.hasDerivAt_nonautFlow hs_mem hG_cont.continuousOn hG_lip x₀ ht
  have hlip_one : ∀ t ∈ Ioo s b, ∀ y₁ y₂, y₂ ≤ y₁ →
      clampScalarField F hsb R t y₁ - clampScalarField F hsb R t y₂ ≤ L * (y₁ - y₂) :=
    fun t _ y₁ y₂ hy ↦ (le_abs_self _).trans <| by
      simpa only [abs_of_nonneg (sub_nonneg.mpr hy)] using hLb t y₁ y₂
  have hα_w : ∀ t ∈ Icc s b, α t ≤ w t :=
    ODE.ode_comparison_le_of_le hL hα_cont hw_cont hα_deriv hw_deriv hlip_one
      (fun t ht ↦ by
        have hRt := hR₁ t (Ioo_subset_Icc_self ht)
        rw [Real.norm_eq_abs] at hRt
        have hb₁ : |α t| ≤ R := hRt.trans ((le_max_left _ _).trans (le_max_left _ _))
        rw [clampScalarField_eq_of_mem F hsb (Ioo_subset_Icc_self ht) hb₁]; exact hα_le t ht)
      (fun _ _ ↦ le_rfl) (by simpa [w, ODE.nonautFlow_init _ hs_mem] using hα_init)
  have hw_β : ∀ t ∈ Icc s b, w t ≤ β t :=
    ODE.ode_comparison_le_of_le hL hw_cont hβ_cont hw_deriv hβ_deriv hlip_one
      (fun _ _ ↦ le_rfl)
      (fun t ht ↦ by
        have hRt := hR₂ t (Ioo_subset_Icc_self ht)
        rw [Real.norm_eq_abs] at hRt
        have hb₂ : |β t| ≤ R := hRt.trans ((le_max_right _ _).trans (le_max_left _ _))
        rw [clampScalarField_eq_of_mem F hsb (Ioo_subset_Icc_self ht) hb₂]; exact hβ_ge t ht)
      (by simpa [w, ODE.nonautFlow_init _ hs_mem] using hβ_init)
  have hw_sol : IsScalarIVPSolOn F s x₀ (Icc s b) w := by
    refine ⟨hs_mem, ODE.nonautFlow_init _ hs_mem x₀, fun t ht ↦ ?_⟩
    have hR1t := hR₁ t ht
    have hR2t := hR₂ t ht
    rw [Real.norm_eq_abs] at hR1t hR2t
    have hαR : -R ≤ α t := neg_le_of_abs_le (hR1t.trans ((le_max_left _ _).trans (le_max_left _ _)))
    have hβR : β t ≤ R := (le_abs_self _).trans
      (hR2t.trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hwR : |w t| ≤ R := abs_le.mpr ⟨hαR.trans (hα_w t ht), (hw_β t ht).trans hβR⟩
    have hd := ODE.hasDerivWithinAt_nonautFlow hs_mem hG_cont.continuousOn hG_lip x₀ ht
    rwa [clampScalarField_eq_of_mem F hsb ht hwR] at hd
  obtain ⟨hsub, heq⟩ := Icc_subset_scalarMaxInterval_of_isScalarIVPSolOn hF hw_sol
  exact ⟨hsub, fun t ht ↦ ⟨heq t ht ▸ hα_w t ht, heq t ht ▸ hw_β t ht⟩⟩

/-- **Backward two-sided barrier trapping on $[a, s]$**: if $a \le s$, $\alpha(s) \le x_0 \le
\beta(s)$, $F(t, \alpha(t)) \le \alpha'(t)$, and $\beta'(t) \le F(t, \beta(t))$ on $(a, s)$, then
$[a, s] \subseteq I(s, x_0)$ and $\alpha(t) \le x(t, s; x_0) \le \beta(t)$ for all $t \in [a, s]$.
-/
theorem Icc_subset_scalarMaxInterval_and_mem_Icc_of_backward_barriers {F : ℝ → ℝ → ℝ}
    (hF : IsLocallyStateLipschitz F) {a s x₀ : ℝ} {α β α' β' : ℝ → ℝ} (has : a ≤ s)
    (hα_cont : ContinuousOn α (Icc a s)) (hβ_cont : ContinuousOn β (Icc a s))
    (hα_deriv : ∀ t ∈ Ioo a s, HasDerivAt α (α' t) t)
    (hβ_deriv : ∀ t ∈ Ioo a s, HasDerivAt β (β' t) t)
    (hα_ge : ∀ t ∈ Ioo a s, F t (α t) ≤ α' t) (hβ_le : ∀ t ∈ Ioo a s, β' t ≤ F t (β t))
    (hα_init : α s ≤ x₀) (hβ_init : x₀ ≤ β s) :
    Icc a s ⊆ scalarMaxInterval F s x₀ ∧
      ∀ t ∈ Icc a s, α t ≤ scalarMaxFlow F t s x₀ ∧ scalarMaxFlow F t s x₀ ≤ β t := by
  have h := Icc_subset_scalarMaxInterval_and_mem_Icc_of_barriers hF.timeRev
    (α := fun τ ↦ α (-τ)) (β := fun τ ↦ β (-τ))
    (α' := fun τ ↦ -α' (-τ)) (β' := fun τ ↦ -β' (-τ)) (neg_le_neg has)
    (hα_cont.comp continuous_neg.continuousOn fun τ hτ ↦ ⟨le_neg.mp hτ.2, neg_le.mp hτ.1⟩)
    (hβ_cont.comp continuous_neg.continuousOn fun τ hτ ↦ ⟨le_neg.mp hτ.2, neg_le.mp hτ.1⟩)
    (fun τ hτ ↦ by
      have hτ' : -τ ∈ Ioo a s := ⟨lt_neg.mp (mem_Ioo.mp hτ).2, neg_lt.mp (mem_Ioo.mp hτ).1⟩
      have hd := (hα_deriv (-τ) hτ').comp τ (hasDerivAt_id τ).neg
      simpa only [Function.comp_def] using hd.congr_deriv (by ring))
    (fun τ hτ ↦ by
      have hτ' : -τ ∈ Ioo a s := ⟨lt_neg.mp (mem_Ioo.mp hτ).2, neg_lt.mp (mem_Ioo.mp hτ).1⟩
      have hd := (hβ_deriv (-τ) hτ').comp τ (hasDerivAt_id τ).neg
      simpa only [Function.comp_def] using hd.congr_deriv (by ring))
    (fun τ hτ ↦ neg_le_neg (hα_ge (-τ)
      ⟨lt_neg.mp (mem_Ioo.mp hτ).2, neg_lt.mp (mem_Ioo.mp hτ).1⟩))
    (fun τ hτ ↦ neg_le_neg (hβ_le (-τ)
      ⟨lt_neg.mp (mem_Ioo.mp hτ).2, neg_lt.mp (mem_Ioo.mp hτ).1⟩))
    (by simpa using hα_init) (by simpa using hβ_init)
  have hsub : Icc a s ⊆ scalarMaxInterval F s x₀ := fun t ht ↦ by
    have ht' := h.1 ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
    rwa [scalarMaxInterval_timeRev, mem_preimage, neg_neg] at ht'
  refine ⟨hsub, fun t ht ↦ ?_⟩
  have hbnd := h.2 (-t) ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩
  simpa only [neg_neg, scalarMaxFlow_timeRev hF (hsub ht)] using hbnd

end ComparisonAndBarriers

/-! ### 4. Concrete benchmark witnesses: Riccati blow-up and global linear damping -/

section Witnesses

private lemma isScalarIVPSolOn_riccati :
    IsScalarIVPSolOn (fun _ x ↦ x ^ 2) 0 1 (Iio 1) (fun t ↦ (1 - t)⁻¹) := by
  refine ⟨zero_lt_one, by norm_num, fun t ht ↦ ?_⟩
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  have hd : HasDerivAt (fun τ : ℝ ↦ (1 - τ)⁻¹) (((1 - t)⁻¹) ^ 2) t := by
    have hsub : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    exact (hsub.inv hne).congr_deriv (by field_simp [hne])
  exact hd.hasDerivWithinAt

/-- For the Riccati equation $\dot{x} = x^2$ with $x(0) = 1$, $x(t, 0; 1) = (1 - t)^{-1}$ for
every $t < 1$. -/
theorem scalarMaxFlow_sq_zero_one {t : ℝ} (ht : t < 1) :
    scalarMaxFlow (fun _ x ↦ x ^ 2) t 0 1 = (1 - t)⁻¹ := by
  have hsub := subset_scalarMaxInterval_of_isOpen isOpen_Iio ordConnected_Iio
    isScalarIVPSolOn_riccati
  exact (eq_scalarMaxFlow_of_isScalarIVPSolOn (IsLocallyStateLipschitz.pow_state 2)
    ordConnected_Iio isScalarIVPSolOn_riccati t ⟨ht, hsub ht⟩).symm

/-- For the Riccati equation $\dot{x} = x^2$ with $x(0) = 1$, the maximal existence interval is
$(-\infty, 1)$. -/
theorem scalarMaxInterval_sq_zero_one :
    scalarMaxInterval (fun _ x ↦ x ^ 2) 0 1 = Iio 1 := by
  have hF := IsLocallyStateLipschitz.pow_state 2
  have hsub := subset_scalarMaxInterval_of_isOpen isOpen_Iio ordConnected_Iio
    isScalarIVPSolOn_riccati
  have h1_not : (1 : ℝ) ∉ scalarMaxInterval (fun _ x ↦ x ^ 2) 0 1 := by
    intro h1
    let f := fun t ↦ scalarMaxFlow (fun _ x ↦ x ^ 2) t 0 1
    have hf_cont : ContinuousAt f 1 := (hasDerivAt_scalarMaxFlow hF h1).continuousAt
    have hprod : Tendsto (fun t : ℝ ↦ (1 - t) * f t) (𝓝[<] 1) (𝓝 ((1 - 1) * f 1)) :=
      ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul
        (hf_cont.tendsto.mono_left nhdsWithin_le_nhds)
    have hconst : (fun t : ℝ ↦ (1 - t) * f t) =ᶠ[𝓝[<] 1] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [mem_Iio] at ht
      have hne : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
      simp [f, scalarMaxFlow_sq_zero_one ht, mul_inv_cancel₀ hne]
    have hlim : Tendsto (fun _ : ℝ ↦ (1 : ℝ)) (𝓝[<] 1) (𝓝 0) := by
      simpa using hprod.congr' hconst
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)
  refine Subset.antisymm (fun t ht ↦ ?_) hsub
  by_contra hnot
  have hge : (1 : ℝ) ≤ t := not_lt.mp hnot
  exact h1_not ((ordConnected_scalarMaxInterval _ 0 1).out
    (mem_scalarMaxInterval_self hF 0 1) ht ⟨zero_le_one, hge⟩)

/-- For $\dot{x} = x^2$ with $x(0) = 1$, the forward blow-up endpoint is $t^+(0, 1) = 1$. -/
theorem scalarBlowupPos_sq_zero_one :
    scalarBlowupPos (fun _ x ↦ x ^ 2) 0 1 = 1 := by
  have hF := IsLocallyStateLipschitz.pow_state 2
  have hle : scalarBlowupPos (fun _ x ↦ x ^ 2) 0 1 ≤ 1 := by
    rw [scalarBlowupPos_def, scalarMaxInterval_sq_zero_one]
    exact sSup_le fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ EReal.coe_le_coe_iff.mpr (le_of_lt ht)
  refine le_antisymm hle ?_
  by_contra! hlt
  have hpos := self_lt_scalarBlowupPos hF 0 1
  cases h : scalarBlowupPos (fun _ x ↦ x ^ 2) 0 1 with
  | bot => rw [h] at hpos; exact not_lt_bot hpos
  | top => rw [h] at hlt; exact not_top_lt hlt
  | coe b =>
    rw [h] at hlt
    have hb1 : b < 1 := EReal.coe_lt_coe_iff.mp hlt
    have hb_mem : b ∈ scalarMaxInterval (fun _ x ↦ x ^ 2) 0 1 := by
      rw [scalarMaxInterval_sq_zero_one]; exact hb1
    rw [scalarMaxInterval_eq_Ioo_ereal, h] at hb_mem
    exact lt_irrefl _ hb_mem.2

/-- For the linear equation $\dot{x} = -x$, $I(s, x_0) = \mathbb{R}$ and
$x(t, s; x_0) = x_0 e^{-(t - s)}$ for all $t, s, x_0 \in \mathbb{R}$. -/
theorem scalarMaxFlow_neg_id (s x₀ : ℝ) :
    scalarMaxInterval (fun _ x ↦ -x) s x₀ = univ ∧
      ∀ t, scalarMaxFlow (fun _ x ↦ -x) t s x₀ = x₀ * Real.exp (-(t - s)) := by
  let u : ℝ → ℝ := fun t ↦ x₀ * Real.exp (-(t - s))
  have hu_s : u s = x₀ := by simp [u]
  have hu_d : ∀ t, HasDerivAt u (-u t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ -(τ - s)) (-1) t :=
      ((hasDerivAt_id t).sub_const s).neg.congr_deriv (by ring)
    exact (h1.exp.const_mul x₀).congr_deriv (by simp [u])
  have h := scalarMaxFlow_of_hasDerivAt IsLocallyStateLipschitz.id_state.neg hu_d s
  rwa [hu_s] at h

/-- The global flow of $\dot{x} = -x$ defines both a two-sided process and an order-preserving
process on $\mathbb{R}$. -/
theorem isOrderPreservingProcessOn_scalarMaxFlow_neg_id :
    IsTwoSidedProcessOn (scalarMaxFlow (fun _ x ↦ -x)) univ ∧
      IsOrderPreservingProcessOn (scalarMaxFlow (fun _ x ↦ -x)) univ := by
  have hF := IsLocallyStateLipschitz.id_state.neg
  refine ⟨isTwoSidedProcessOn_scalarMaxFlow hF fun s t x _ ↦
    ⟨(scalarMaxFlow_neg_id s x).1 ▸ mem_univ t, mem_univ _⟩,
    isOrderPreservingProcessOn_scalarMaxFlow hF fun s t _ x _ ↦
      ⟨(scalarMaxFlow_neg_id s x).1 ▸ mem_univ t, mem_univ _⟩⟩

end Witnesses

end PaperLib.Dynamics
