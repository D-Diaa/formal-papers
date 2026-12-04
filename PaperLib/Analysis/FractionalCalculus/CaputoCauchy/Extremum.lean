module

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Caputo Fractional Extremum Principle

Develops the fractional extremum identity and comparison principles for the left-sided Caputo
fractional derivative of order $\alpha \in (0, 1)$ anchored at $a < t_0$:

1. **Riemann–Liouville integrability under one-sided derivative continuity**: if $g : \mathbb{R}
   \to E$ is Lebesgue integrable on $(a, t_0)$ and continuous from the left at $t_0$ (`within`
   $Iic\,t_0$), then $g$ is $(I_{a^+}^\beta)$-Riemann–Liouville integrable at $t_0$ for every
   $\beta > 0$.
2. **Caputo extremum identity and minimum principle**: if $0 < \alpha < 1$, $a < t_0$, and
   $f : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, t_0]$, differentiable on $(a, t_0]$,
   has integrable derivative on $(a, t_0)$ with $f'$ left-continuous at $t_0$, and attains a
   minimum on $[a, t_0]$ at $t_0$, then $(f(s) - f(t_0)) / (t_0 - s)^{\alpha + 1}$ is
   integrable on $(a, t_0)$, $f'$ is $(I_{a^+}^{1 - \alpha})$-Riemann–Liouville integrable at
   $t_0$, and
   $$({}^C D_{a^+}^\alpha f)(t_0) = -\frac{1}{\Gamma(1 - \alpha)} \left(
     \frac{f(a) - f(t_0)}{(t_0 - a)^\alpha}
     + \alpha \int_{(a, t_0)} \frac{f(s) - f(t_0)}{(t_0 - s)^{\alpha + 1}}\,\mathrm{d}s\right)
   \le 0.$$
3. **Maximum principle, continuous-derivative corollaries, and witnesses**: dual maximum principle
   $({}^C D_{a^+}^\alpha f)(t_0) \ge 0$, convenience corollaries assuming `ContinuousOn (deriv f)
   (Ioc a t₀)`, strict negativity witness for $(s - 1)^2$ at $(\alpha, a, t_0) = (1/2, 0, 1)$,
   non-extremal sharpness witness $s \mapsto s$, and integer-order $\alpha = 1$ collapse.

## Main declarations

- `PaperLib.MeasureTheory.riemannLiouvilleIntegrable_of_continuousWithinAt`:
  Riemann–Liouville integrability on $(a, t_0)$ under left-continuity at $t_0$.
- `PaperLib.MeasureTheory.caputoDeriv_neg`: negation law for `caputoDeriv`.
- `PaperLib.MeasureTheory.integrableOn_sub_div_rpow_of_isMinOn`: integrability of the weighted
  difference quotient $(f(s) - f(t_0)) / (t_0 - s)^{\alpha + 1}$ on $(a, t_0)$.
- `PaperLib.MeasureTheory.caputoDeriv_eq_of_isMinOn`: exact boundary-plus-integral representation
  of `caputoDeriv α a f t₀` at a minimum $t_0$ on $[a, t_0]$.
- `PaperLib.MeasureTheory.caputoDeriv_nonpos_of_isMinOn`: Caputo minimum principle
  `caputoDeriv α a f t₀ ≤ 0`.
- `PaperLib.MeasureTheory.caputoDeriv_nonneg_of_isMaxOn`: dual Caputo maximum principle
  `0 ≤ caputoDeriv α a f t₀`.
- `PaperLib.MeasureTheory.caputoDeriv_eq_of_isMinOn_of_continuousOn_deriv`,
  `PaperLib.MeasureTheory.caputoDeriv_nonpos_of_isMinOn_of_continuousOn_deriv`,
  `PaperLib.MeasureTheory.caputoDeriv_nonneg_of_isMaxOn_of_continuousOn_deriv`: corollaries under
  `ContinuousOn (deriv f) (Ioc a t₀)`.
- `PaperLib.MeasureTheory.caputoDeriv_half_sq_sub_one_lt_zero`,
  `PaperLib.MeasureTheory.caputoDeriv_half_id_pos`,
  `PaperLib.MeasureTheory.caputoDeriv_one_eq_zero`: positive and sharpness witnesses.
-/

public section

open Filter Set _root_.MeasureTheory
open scoped Topology

namespace PaperLib.MeasureTheory

private lemma integrableOn_sub_rpow_Ioo {p c d : ℝ} (hp : -1 < p) (hcd : c ≤ d) :
    IntegrableOn (fun s : ℝ ↦ (d - s) ^ p) (Ioo c d) := by
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 (d - c) :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have h1 : IntervalIntegrable (fun s : ℝ ↦ (d - s) ^ p) volume c d := by
    simpa [sub_self] using (h0.comp_sub_left d).symm
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd).mp h1

/-! ### Left-Continuity Integrability and Negation Law -/

/-- If $g : \mathbb{R} \to E$ is Lebesgue integrable on $(a, t_0)$ and continuous within
$(-\infty, t_0]$ at $t_0$, then $g$ is $(I_{a^+}^\beta)$-Riemann–Liouville integrable at $t_0$
for every $\beta > 0$. -/
theorem riemannLiouvilleIntegrable_of_continuousWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {β a t₀ : ℝ} {g : ℝ → E} (hβ : 0 < β) (hat : a < t₀)
    (hg_cont : ContinuousWithinAt g (Iic t₀) t₀) (hg_int : IntegrableOn g (Ioo a t₀)) :
    RiemannLiouvilleIntegrable β a g t₀ := by
  rw [riemannLiouvilleIntegrable_iff]
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousWithinAt_iff.mp hg_cont 1 one_pos
  let δ : ℝ := min (δ₀ / 2) ((t₀ - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr hat))
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ_sub : δ < t₀ - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hat))
  have ha_lt : a < t₀ - δ := by linarith
  have htb_lt : t₀ - δ < t₀ := by linarith
  let M : ℝ := ‖g t₀‖ + 1
  have hM_nn : 0 ≤ M := by positivity
  have hg_bd : ∀ s ∈ Icc (t₀ - δ) t₀, ‖g s‖ ≤ M := by
    intro s hs
    have hdist : dist s t₀ < δ₀ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      linarith [hs.1]
    have hgs : dist (g s) (g t₀) < 1 := hball hs.2 hdist
    calc ‖g s‖ = ‖(g s - g t₀) + g t₀‖ := by simp
      _ ≤ ‖g s - g t₀‖ + ‖g t₀‖ := norm_add_le _ _
      _ = dist (g s) (g t₀) + ‖g t₀‖ := by rw [dist_eq_norm]
      _ ≤ 1 + ‖g t₀‖ := by linarith
      _ = M := add_comm 1 ‖g t₀‖
  have hG : 0 < Real.Gamma β := Real.Gamma_pos_of_pos hβ
  have h1 : IntegrableOn (fun s ↦ ((t₀ - s) ^ (β - 1) / Real.Gamma β) • g s)
      (Ioc a (t₀ - δ)) := by
    have hg_loc : IntegrableOn g (Ioc a (t₀ - δ)) :=
      hg_int.mono_set (Ioc_subset_Ioo_right htb_lt)
    have hw_cont : ContinuousOn (fun s : ℝ ↦ (t₀ - s) ^ (β - 1) / Real.Gamma β)
        (Icc a (t₀ - δ)) :=
      (ContinuousOn.rpow_const
        ((continuousOn_const (s := Icc a (t₀ - δ))).sub continuousOn_id) fun s hs ↦
        Or.inl (show t₀ - s ≠ 0 by linarith [hs.2, hδ_pos])).div_const _
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ((t₀ - s) ^ (β - 1) / Real.Gamma β) • g s)
        (volume.restrict (Ioc a (t₀ - δ))) :=
      ((hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).smul
        hg_loc.aestronglyMeasurable
    refine (hg_loc.norm.const_mul (max K 0)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hK s (Ioc_subset_Icc_self hs)).trans (le_max_left K 0))
      (norm_nonneg _)
  have h2 : IntegrableOn (fun s ↦ ((t₀ - s) ^ (β - 1) / Real.Gamma β) • g s)
      (Ioo (t₀ - δ) t₀) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (M / Real.Gamma β) * (t₀ - s) ^ (β - 1))
        (Ioo (t₀ - δ) t₀) :=
      (integrableOn_sub_rpow_Ioo (by linarith) htb_lt.le).const_mul _
    have hg_loc : IntegrableOn g (Ioo (t₀ - δ) t₀) :=
      hg_int.mono_set (Ioo_subset_Ioo_left ha_lt.le)
    have hw_cont : ContinuousOn (fun s : ℝ ↦ (t₀ - s) ^ (β - 1) / Real.Gamma β)
        (Ioo (t₀ - δ) t₀) :=
      (ContinuousOn.rpow_const
        ((continuousOn_const (s := Ioo (t₀ - δ) t₀)).sub continuousOn_id) fun s hs ↦
        Or.inl (sub_pos.mpr hs.2).ne').div_const _
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ((t₀ - s) ^ (β - 1) / Real.Gamma β) • g s)
        (volume.restrict (Ioo (t₀ - δ) t₀)) :=
      (hw_cont.aestronglyMeasurable measurableSet_Ioo).smul hg_loc.aestronglyMeasurable
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t₀ - s := sub_pos.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hts _),
      abs_of_pos hG]
    calc (t₀ - s) ^ (β - 1) / Real.Gamma β * ‖g s‖
        ≤ (t₀ - s) ^ (β - 1) / Real.Gamma β * M :=
          mul_le_mul_of_nonneg_left (hg_bd s (Ioo_subset_Icc_self hs)) (by positivity)
      _ = M / Real.Gamma β * (t₀ - s) ^ (β - 1) := by ring
  refine (h1.union h2).mono_set fun s hs ↦ ?_
  rcases le_or_gt s (t₀ - δ) with hle | hgt
  · exact Or.inl ⟨hs.1, hle⟩
  · exact Or.inr ⟨hgt, hs.2⟩

/-- Pointwise negation commutes with `caputoDeriv`. -/
@[simp] theorem caputoDeriv_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDeriv α a (-f) x = -caputoDeriv α a f x := by
  rw [caputoDeriv_def, caputoDeriv_def]
  have hd : deriv (-f) = -deriv f := by ext s; exact deriv.neg
  rw [hd, riemannLiouvilleIntegral_neg]

/-! ### Caputo Extremum Identity, Minimum Principle, and Maximum Principle -/

private lemma exists_mem_Icc_sub_le_mul {a t₀ : ℝ} {f : ℝ → ℝ} (hat : a < t₀)
    (hf_diff : ∀ s ∈ Ioc a t₀, DifferentiableAt ℝ f s)
    (hf_deriv_cont : ContinuousWithinAt (deriv f) (Iic t₀) t₀)
    (hmin : IsMinOn f (Icc a t₀) t₀) :
    ∃ δ M : ℝ, 0 < δ ∧ a < t₀ - δ ∧ 0 ≤ M ∧
      ∀ s ∈ Icc (t₀ - δ) t₀, 0 ≤ f s - f t₀ ∧ f s - f t₀ ≤ M * (t₀ - s) := by
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.continuousWithinAt_iff.mp hf_deriv_cont 1 one_pos
  let δ : ℝ := min (δ₀ / 2) ((t₀ - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr hat))
  have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ_sub : δ < t₀ - a := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hat))
  have ha_lt : a < t₀ - δ := by linarith
  let M : ℝ := |deriv f t₀| + 1
  have hM_nn : 0 ≤ M := by positivity
  have hderiv_bd : ∀ s ∈ Icc (t₀ - δ) t₀, ‖deriv f s‖ ≤ M := by
    intro s hs
    have hdist : dist s t₀ < δ₀ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub]
      linarith [hs.1]
    have hgs : dist (deriv f s) (deriv f t₀) < 1 := hball hs.2 hdist
    calc ‖deriv f s‖ = ‖(deriv f s - deriv f t₀) + deriv f t₀‖ := by simp
      _ ≤ ‖deriv f s - deriv f t₀‖ + ‖deriv f t₀‖ := norm_add_le _ _
      _ = dist (deriv f s) (deriv f t₀) + |deriv f t₀| := by
        rw [dist_eq_norm, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 + |deriv f t₀| := by linarith
      _ = M := add_comm 1 |deriv f t₀|
  refine ⟨δ, M, hδ_pos, ha_lt, hM_nn, fun s hs ↦ ⟨?_, ?_⟩⟩
  · exact sub_nonneg.mpr (isMinOn_iff.mp hmin s ⟨ha_lt.le.trans hs.1, hs.2⟩)
  · have ht₀ : t₀ ∈ Icc (t₀ - δ) t₀ := ⟨by linarith, le_rfl⟩
    have hle := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (t₀ - δ) t₀)
      (fun x hx ↦ hf_diff x ⟨ha_lt.trans_le hx.1, hx.2⟩) hderiv_bd
      (convex_Icc (t₀ - δ) t₀) ht₀ hs
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at hle
    exact (le_abs_self _).trans hle

/-- Under the hypotheses of the Caputo minimum principle, the weighted difference quotient
$s \mapsto (f(s) - f(t_0)) / (t_0 - s)^{\alpha + 1}$ is Lebesgue integrable on $(a, t_0)$. -/
theorem integrableOn_sub_div_rpow_of_isMinOn {α a t₀ : ℝ} {f : ℝ → ℝ} (hα1 : α < 1)
    (hat : a < t₀) (hf_cont : ContinuousOn f (Icc a t₀))
    (hf_diff : ∀ s ∈ Ioc a t₀, DifferentiableAt ℝ f s)
    (hf_deriv_cont : ContinuousWithinAt (deriv f) (Iic t₀) t₀)
    (hmin : IsMinOn f (Icc a t₀) t₀) :
    IntegrableOn (fun s : ℝ ↦ (f s - f t₀) / (t₀ - s) ^ (α + 1)) (Ioo a t₀) := by
  obtain ⟨δ, M, hδ_pos, ha_lt, -, hbd⟩ :=
    exists_mem_Icc_sub_le_mul hat hf_diff hf_deriv_cont hmin
  have htb_lt : t₀ - δ < t₀ := by linarith
  have h1 : IntegrableOn (fun s : ℝ ↦ (f s - f t₀) / (t₀ - s) ^ (α + 1)) (Ioc a (t₀ - δ)) := by
    have hcont1 : ContinuousOn (fun s : ℝ ↦ (f s - f t₀) / (t₀ - s) ^ (α + 1))
        (Icc a (t₀ - δ)) := by
      refine ((hf_cont.mono (Icc_subset_Icc_right htb_lt.le)).sub continuousOn_const).div ?_ ?_
      · exact ContinuousOn.rpow_const
          ((continuousOn_const (s := Icc a (t₀ - δ))).sub continuousOn_id) fun s hs ↦
          Or.inl (show t₀ - s ≠ 0 by linarith [hs.2, hδ_pos])
      · intro s hs
        exact (Real.rpow_pos_of_pos (by linarith [hs.2, hδ_pos]) _).ne'
    exact hcont1.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun s : ℝ ↦ (f s - f t₀) / (t₀ - s) ^ (α + 1)) (Ioo (t₀ - δ) t₀) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ M * (t₀ - s) ^ (-α)) (Ioo (t₀ - δ) t₀) :=
      (integrableOn_sub_rpow_Ioo (by linarith) htb_lt.le).const_mul _
    have hcont : ContinuousOn (fun s : ℝ ↦ (f s - f t₀) / (t₀ - s) ^ (α + 1))
        (Ioo (t₀ - δ) t₀) := by
      refine ((hf_cont.mono (Ioo_subset_Icc_self.trans
        (Icc_subset_Icc_left ha_lt.le))).sub continuousOn_const).div ?_ ?_
      · exact ContinuousOn.rpow_const
          ((continuousOn_const (s := Ioo (t₀ - δ) t₀)).sub continuousOn_id) fun s hs ↦
          Or.inl (sub_pos.mpr hs.2).ne'
      · intro s hs
        exact (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).ne'
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t₀ - s := sub_pos.mpr hs.2
    obtain ⟨h0, hM⟩ := hbd s (Ioo_subset_Icc_self hs)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h0,
      abs_of_pos (Real.rpow_pos_of_pos hts (α + 1))]
    calc (f s - f t₀) / (t₀ - s) ^ (α + 1)
        ≤ (M * (t₀ - s)) / (t₀ - s) ^ (α + 1) :=
          div_le_div_of_nonneg_right hM (Real.rpow_nonneg hts.le _)
      _ = M * ((t₀ - s) ^ (1 : ℝ) / (t₀ - s) ^ (α + 1)) := by rw [Real.rpow_one]; ring
      _ = M * (t₀ - s) ^ (-α) := by
        rw [← Real.rpow_sub hts]; congr 2; ring
  refine (h1.union h2).mono_set fun s hs ↦ ?_
  rcases le_or_gt s (t₀ - δ) with hle | hgt
  · exact Or.inl ⟨hs.1, hle⟩
  · exact Or.inr ⟨hgt, hs.2⟩

/-- **Caputo fractional extremum identity**: for $0 < \alpha < 1$, $a < t_0$, and $f : \mathbb{R}
\to \mathbb{R}$ continuous on $[a, t_0]$, differentiable on $(a, t_0]$, with integrable
derivative on $(a, t_0)$ left-continuous at $t_0$, and attaining a minimum on $[a, t_0]$ at
$t_0$:
1. $s \mapsto (f(s) - f(t_0)) / (t_0 - s)^{\alpha + 1}$ is integrable on $(a, t_0)$;
2. `deriv f` is $(I_{a^+}^{1 - \alpha})$-Riemann–Liouville integrable at $t_0$;
3. `caputoDeriv α a f t₀` equals
   $$-\frac{1}{\Gamma(1 - \alpha)} \left(\frac{f(a) - f(t_0)}{(t_0 - a)^\alpha}
     + \alpha \int_{(a, t_0)} \frac{f(s) - f(t_0)}{(t_0 - s)^{\alpha + 1}}\,\mathrm{d}s
   \right).$$ -/
theorem caputoDeriv_eq_of_isMinOn {α a t₀ : ℝ} {f : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hat : a < t₀) (hf_cont : ContinuousOn f (Icc a t₀))
    (hf_diff : ∀ s ∈ Ioc a t₀, DifferentiableAt ℝ f s)
    (hf_deriv_cont : ContinuousWithinAt (deriv f) (Iic t₀) t₀)
    (hf_int : IntegrableOn (deriv f) (Ioo a t₀)) (hmin : IsMinOn f (Icc a t₀) t₀) :
    IntegrableOn (fun s : ℝ ↦ (f s - f t₀) / (t₀ - s) ^ (α + 1)) (Ioo a t₀) ∧
      RiemannLiouvilleIntegrable (1 - α) a (deriv f) t₀ ∧
      caputoDeriv α a f t₀ =
        -((Real.Gamma (1 - α))⁻¹ * ((f a - f t₀) / (t₀ - a) ^ α +
          α * ∫ s in Ioo a t₀, (f s - f t₀) / (t₀ - s) ^ (α + 1))) := by
  have hint_q : IntegrableOn (fun s : ℝ ↦ (f s - f t₀) / (t₀ - s) ^ (α + 1)) (Ioo a t₀) :=
    integrableOn_sub_div_rpow_of_isMinOn hα1 hat hf_cont hf_diff hf_deriv_cont hmin
  have hint_rl : RiemannLiouvilleIntegrable (1 - α) a (deriv f) t₀ :=
    riemannLiouvilleIntegrable_of_continuousWithinAt (by linarith) hat hf_deriv_cont hf_int
  refine ⟨hint_q, hint_rl, ?_⟩
  obtain ⟨δ, M, hδ_pos, ha_lt, hM_nn, hbd⟩ :=
    exists_mem_Icc_sub_le_mul hat hf_diff hf_deriv_cont hmin
  have hibp : ∀ b ∈ Ioo a t₀,
      (∫ s in a..b, (t₀ - s) ^ (-α) * deriv f s) =
        (t₀ - b) ^ (-α) * (f b - f t₀) - (t₀ - a) ^ (-α) * (f a - f t₀) -
          α * ∫ s in a..b, (f s - f t₀) / (t₀ - s) ^ (α + 1) := by
    intro b hb
    have hu : ContinuousOn (fun s : ℝ ↦ (t₀ - s) ^ (-α)) (uIcc a b) := by
      rw [uIcc_of_le hb.1.le]
      exact ContinuousOn.rpow_const
        ((continuousOn_const (s := Icc a b)).sub continuousOn_id)
        fun s hs ↦ Or.inl (show t₀ - s ≠ 0 by linarith [hs.2, hb.2])
    have hv : ContinuousOn (fun s : ℝ ↦ f s - f t₀) (uIcc a b) := by
      rw [uIcc_of_le hb.1.le]
      exact (hf_cont.mono (Icc_subset_Icc_right hb.2.le)).sub continuousOn_const
    have huu' : ∀ s ∈ Ioo (min a b) (max a b),
        HasDerivAt (fun s : ℝ ↦ (t₀ - s) ^ (-α)) (α * (t₀ - s) ^ (-(α + 1))) s := by
      intro s hs
      rw [min_eq_left hb.1.le, max_eq_right hb.1.le] at hs
      have hts : 0 < t₀ - s := sub_pos.mpr (hs.2.trans hb.2)
      have hd := ((hasDerivAt_id' s).const_sub t₀).rpow_const (p := -α) (Or.inl hts.ne')
      refine hd.congr_deriv ?_
      rw [show -α - 1 = -(α + 1) by ring]
      ring
    have hvv' : ∀ s ∈ Ioo (min a b) (max a b),
        HasDerivAt (fun s : ℝ ↦ f s - f t₀) (deriv f s) s := by
      intro s hs
      rw [min_eq_left hb.1.le, max_eq_right hb.1.le] at hs
      exact (hf_diff s ⟨hs.1, (hs.2.trans hb.2).le⟩).hasDerivAt.sub_const (f t₀)
    have hu' : IntervalIntegrable (fun s : ℝ ↦ α * (t₀ - s) ^ (-(α + 1))) volume a b := by
      refine ContinuousOn.intervalIntegrable_of_Icc hb.1.le ?_
      refine continuousOn_const.mul (ContinuousOn.rpow_const
        ((continuousOn_const (s := Icc a b)).sub continuousOn_id)
        fun s hs ↦ Or.inl (show t₀ - s ≠ 0 by linarith [hs.2, hb.2]))
    have hv' : IntervalIntegrable (deriv f) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.1.le).mpr
        (hf_int.mono_set (Ioo_subset_Ioo_right hb.2.le))
    have h_eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu hv huu' hvv' hu' hv'
    rw [h_eq]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hb.1.le] at hs
    have hts : 0 < t₀ - s := by linarith [hs.2, hb.2]
    rw [Real.rpow_neg hts.le, div_eq_mul_inv]
    ring
  let b : ℕ → ℝ := fun n ↦ t₀ - (t₀ - a) / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b n ∈ Ioo a t₀ := by
    intro n
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hta : 0 < t₀ - a := sub_pos.mpr hat
    have hdiv_pos : 0 < (t₀ - a) / ((n : ℝ) + 2) := div_pos hta (by linarith)
    have hdiv_lt : (t₀ - a) / ((n : ℝ) + 2) < t₀ - a :=
      (div_lt_iff₀ (by linarith)).mpr (lt_mul_of_one_lt_right hta hn2)
    exact ⟨by dsimp only [b]; linarith, by dsimp only [b]; linarith⟩
  have hb_mono : Monotone b := by
    intro m n hmn
    dsimp only [b]
    refine sub_le_sub_left ?_ t₀
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hat.le) (by positivity)
      (by gcongr)
  have hb_union : (⋃ n : ℕ, Ioo a (b n)) = Ioo a t₀ := by
    refine Subset.antisymm (iUnion_subset fun n ↦ Ioo_subset_Ioo_right (hb_mem n).2.le) ?_
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - a) / (t₀ - s))
    have hts : 0 < t₀ - s := sub_pos.mpr hs.2
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlt : (t₀ - a) / ((n : ℝ) + 2) < t₀ - s := by
      rw [div_lt_iff₀ hn2]
      have h1 := (div_lt_iff₀ hts).mp hn
      nlinarith
    exact mem_iUnion.mpr ⟨n, hs.1, by dsimp only [b]; linarith⟩
  have hb_tendsto : Tendsto b atTop (𝓝 t₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ (t₀ - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [b] using tendsto_const_nhds.sub h0
  have h_bd_tendsto : Tendsto (fun n : ℕ ↦ (t₀ - b n) ^ (-α) * (f (b n) - f t₀))
      atTop (𝓝 0) := by
    have hupper_tendsto : Tendsto (fun n : ℕ ↦ M * (t₀ - b n) ^ (1 - α)) atTop (𝓝 0) := by
      have hsub_0 : Tendsto (fun n : ℕ ↦ t₀ - b n) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := t₀)).sub hb_tendsto
      have hrpow_0 : Tendsto (fun n : ℕ ↦ (t₀ - b n) ^ (1 - α)) atTop (𝓝 ((0 : ℝ) ^ (1 - α))) :=
        hsub_0.rpow_const (Or.inr (by linarith))
      rw [Real.zero_rpow (by linarith)] at hrpow_0
      simpa using hrpow_0.const_mul M
    have hev_ge : ∀ᶠ n : ℕ in atTop, t₀ - δ ≤ b n :=
      hb_tendsto.eventually (Ici_mem_nhds (by linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
    · filter_upwards [hev_ge] with n hn
      have hts : 0 < t₀ - b n := sub_pos.mpr (hb_mem n).2
      obtain ⟨h0, -⟩ := hbd (b n) ⟨hn, (hb_mem n).2.le⟩
      exact mul_nonneg (Real.rpow_nonneg hts.le _) h0
    · filter_upwards [hev_ge] with n hn
      have hts : 0 < t₀ - b n := sub_pos.mpr (hb_mem n).2
      obtain ⟨-, hM⟩ := hbd (b n) ⟨hn, (hb_mem n).2.le⟩
      calc (t₀ - b n) ^ (-α) * (f (b n) - f t₀)
          ≤ (t₀ - b n) ^ (-α) * (M * (t₀ - b n)) :=
            mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg hts.le _)
        _ = M * ((t₀ - b n) ^ (-α) * (t₀ - b n) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = M * (t₀ - b n) ^ (1 - α) := by
          rw [← Real.rpow_add hts]; congr 2; ring
  have h_tendsto_int : ∀ (φ : ℝ → ℝ), IntegrableOn φ (Ioo a t₀) →
      Tendsto (fun n : ℕ ↦ ∫ s in a..(b n), φ s) atTop (𝓝 (∫ s in Ioo a t₀, φ s)) := by
    intro φ hφ
    have hm : ∀ n : ℕ, MeasurableSet (Ioo a (b n)) := fun _ ↦ measurableSet_Ioo
    have hmon : Monotone (fun n : ℕ ↦ Ioo a (b n)) :=
      fun m n hmn ↦ Ioo_subset_Ioo_right (hb_mono hmn)
    have hfi : IntegrableOn φ (⋃ n : ℕ, Ioo a (b n)) := by rw [hb_union]; exact hφ
    have hlim := tendsto_setIntegral_of_monotone hm hmon hfi
    rw [hb_union] at hlim
    refine hlim.congr fun n ↦ ?_
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hb_mem n).1.le]
  have hint_lhs : IntegrableOn (fun s : ℝ ↦ (t₀ - s) ^ (-α) * deriv f s) (Ioo a t₀) := by
    have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
    rw [riemannLiouvilleIntegrable_iff] at hint_rl
    have heq : (fun s : ℝ ↦ (t₀ - s) ^ (-α) * deriv f s) =
        fun s : ℝ ↦ Real.Gamma (1 - α) *
          (((t₀ - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv f s) := by
      ext s
      rw [smul_eq_mul, show (1 - α) - 1 = -α by ring]
      field_simp [hG.ne']
    rw [heq]
    exact hint_rl.const_mul (Real.Gamma (1 - α))
  have hlim_lhs := h_tendsto_int (fun s : ℝ ↦ (t₀ - s) ^ (-α) * deriv f s) hint_lhs
  have hlim_q := h_tendsto_int (fun s : ℝ ↦ (f s - f t₀) / (t₀ - s) ^ (α + 1)) hint_q
  have hlim_rhs : Tendsto (fun n : ℕ ↦ (t₀ - b n) ^ (-α) * (f (b n) - f t₀) -
        (t₀ - a) ^ (-α) * (f a - f t₀) -
        α * ∫ s in a..(b n), (f s - f t₀) / (t₀ - s) ^ (α + 1)) atTop
      (𝓝 (0 - (t₀ - a) ^ (-α) * (f a - f t₀) -
        α * ∫ s in Ioo a t₀, (f s - f t₀) / (t₀ - s) ^ (α + 1))) :=
    ((h_bd_tendsto.sub tendsto_const_nhds).sub (hlim_q.const_mul α))
  have hlim_rhs' : Tendsto (fun n : ℕ ↦ ∫ s in a..(b n), (t₀ - s) ^ (-α) * deriv f s) atTop
      (𝓝 (0 - (t₀ - a) ^ (-α) * (f a - f t₀) -
        α * ∫ s in Ioo a t₀, (f s - f t₀) / (t₀ - s) ^ (α + 1))) :=
    hlim_rhs.congr fun n ↦ (hibp (b n) (hb_mem n)).symm
  have h_eq_int : (∫ s in Ioo a t₀, (t₀ - s) ^ (-α) * deriv f s) =
      -((f a - f t₀) / (t₀ - a) ^ α +
        α * ∫ s in Ioo a t₀, (f s - f t₀) / (t₀ - s) ^ (α + 1)) := by
    have hu := tendsto_nhds_unique hlim_lhs hlim_rhs'
    rw [Real.rpow_neg (sub_pos.mpr hat).le, inv_mul_eq_div] at hu
    linarith
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
  have hpull : (∫ s in Ioo a t₀, ((t₀ - s) ^ ((1 - α) - 1) / Real.Gamma (1 - α)) • deriv f s) =
      (Real.Gamma (1 - α))⁻¹ * ∫ s in Ioo a t₀, (t₀ - s) ^ (-α) * deriv f s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul, show (1 - α) - 1 = -α by ring]
    ring
  rw [hpull, h_eq_int]
  ring

/-- **Caputo fractional minimum principle**: for $0 < \alpha < 1$, $a < t_0$, and
$f : \mathbb{R} \to \mathbb{R}$ continuous on $[a, t_0]$, differentiable on $(a, t_0]$, with
integrable derivative on $(a, t_0)$ left-continuous at $t_0$, if $f$ attains its minimum on
$[a, t_0]$ at $t_0$, then $({}^C D_{a^+}^\alpha f)(t_0) \le 0$. -/
theorem caputoDeriv_nonpos_of_isMinOn {α a t₀ : ℝ} {f : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hat : a < t₀) (hf_cont : ContinuousOn f (Icc a t₀))
    (hf_diff : ∀ s ∈ Ioc a t₀, DifferentiableAt ℝ f s)
    (hf_deriv_cont : ContinuousWithinAt (deriv f) (Iic t₀) t₀)
    (hf_int : IntegrableOn (deriv f) (Ioo a t₀)) (hmin : IsMinOn f (Icc a t₀) t₀) :
    caputoDeriv α a f t₀ ≤ 0 := by
  obtain ⟨-, -, heq⟩ :=
    caputoDeriv_eq_of_isMinOn hα0 hα1 hat hf_cont hf_diff hf_deriv_cont hf_int hmin
  rw [heq, neg_nonpos]
  have hG : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hfa : 0 ≤ f a - f t₀ := sub_nonneg.mpr (isMinOn_iff.mp hmin a ⟨le_rfl, hat.le⟩)
  have hta : 0 < (t₀ - a) ^ α := Real.rpow_pos_of_pos (sub_pos.mpr hat) α
  have hint_nn : 0 ≤ ∫ s in Ioo a t₀, (f s - f t₀) / (t₀ - s) ^ (α + 1) := by
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    have hfs : 0 ≤ f s - f t₀ := sub_nonneg.mpr (isMinOn_iff.mp hmin s (Ioo_subset_Icc_self hs))
    have hts : 0 < (t₀ - s) ^ (α + 1) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) (α + 1)
    exact div_nonneg hfs hts.le
  exact mul_nonneg (inv_nonneg.mpr hG.le)
    (add_nonneg (div_nonneg hfa hta.le) (mul_nonneg hα0.le hint_nn))

/-- **Caputo fractional maximum principle**: for $0 < \alpha < 1$, $a < t_0$, and
$f : \mathbb{R} \to \mathbb{R}$ continuous on $[a, t_0]$, differentiable on $(a, t_0]$, with
integrable derivative on $(a, t_0)$ left-continuous at $t_0$, if $f$ attains its maximum on
$[a, t_0]$ at $t_0$, then $0 \le ({}^C D_{a^+}^\alpha f)(t_0)$. -/
theorem caputoDeriv_nonneg_of_isMaxOn {α a t₀ : ℝ} {f : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hat : a < t₀) (hf_cont : ContinuousOn f (Icc a t₀))
    (hf_diff : ∀ s ∈ Ioc a t₀, DifferentiableAt ℝ f s)
    (hf_deriv_cont : ContinuousWithinAt (deriv f) (Iic t₀) t₀)
    (hf_int : IntegrableOn (deriv f) (Ioo a t₀)) (hmax : IsMaxOn f (Icc a t₀) t₀) :
    0 ≤ caputoDeriv α a f t₀ := by
  have hd_eq : deriv (-f) = -deriv f := by ext s; exact deriv.neg
  have hneg_deriv_cont : ContinuousWithinAt (deriv (-f)) (Iic t₀) t₀ := by
    rw [hd_eq]; exact hf_deriv_cont.neg
  have hneg_int : IntegrableOn (deriv (-f)) (Ioo a t₀) := by
    rw [hd_eq]; exact hf_int.neg
  have hmin : IsMinOn (-f) (Icc a t₀) t₀ := isMinOn_iff.mpr fun s hs ↦ neg_le_neg (hmax hs)
  have hle := caputoDeriv_nonpos_of_isMinOn hα0 hα1 hat hf_cont.neg
    (fun s hs ↦ (hf_diff s hs).neg) hneg_deriv_cont hneg_int hmin
  rw [caputoDeriv_neg, neg_nonpos] at hle
  exact hle

/-! ### Continuous-Derivative Corollaries -/

private lemma continuousWithinAt_Iic_of_continuousOn_Ioc {a t₀ : ℝ} {g : ℝ → ℝ}
    (hat : a < t₀) (hg : ContinuousOn g (Ioc a t₀)) : ContinuousWithinAt g (Iic t₀) t₀ := by
  have hmem : Ioc a t₀ ∈ 𝓝[Iic t₀] t₀ := by
    rw [← Ioi_inter_Iic, inter_comm]
    exact inter_mem_nhdsWithin (Iic t₀) (Ioi_mem_nhds hat)
  exact (hg t₀ ⟨hat, le_rfl⟩).mono_of_mem_nhdsWithin hmem

/-- Corollary of `caputoDeriv_eq_of_isMinOn` when `deriv f` is continuous on `Set.Ioc a t₀`. -/
theorem caputoDeriv_eq_of_isMinOn_of_continuousOn_deriv {α a t₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hat : a < t₀) (hf_cont : ContinuousOn f (Icc a t₀))
    (hf_diff : ∀ s ∈ Ioc a t₀, DifferentiableAt ℝ f s)
    (hf_deriv_cont : ContinuousOn (deriv f) (Ioc a t₀))
    (hf_int : IntegrableOn (deriv f) (Ioo a t₀)) (hmin : IsMinOn f (Icc a t₀) t₀) :
    IntegrableOn (fun s : ℝ ↦ (f s - f t₀) / (t₀ - s) ^ (α + 1)) (Ioo a t₀) ∧
      RiemannLiouvilleIntegrable (1 - α) a (deriv f) t₀ ∧
      caputoDeriv α a f t₀ =
        -((Real.Gamma (1 - α))⁻¹ * ((f a - f t₀) / (t₀ - a) ^ α +
          α * ∫ s in Ioo a t₀, (f s - f t₀) / (t₀ - s) ^ (α + 1))) :=
  caputoDeriv_eq_of_isMinOn hα0 hα1 hat hf_cont hf_diff
    (continuousWithinAt_Iic_of_continuousOn_Ioc hat hf_deriv_cont) hf_int hmin

/-- Corollary of `caputoDeriv_nonpos_of_isMinOn` when `deriv f` is continuous on `Set.Ioc a t₀`. -/
theorem caputoDeriv_nonpos_of_isMinOn_of_continuousOn_deriv {α a t₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hat : a < t₀) (hf_cont : ContinuousOn f (Icc a t₀))
    (hf_diff : ∀ s ∈ Ioc a t₀, DifferentiableAt ℝ f s)
    (hf_deriv_cont : ContinuousOn (deriv f) (Ioc a t₀))
    (hf_int : IntegrableOn (deriv f) (Ioo a t₀)) (hmin : IsMinOn f (Icc a t₀) t₀) :
    caputoDeriv α a f t₀ ≤ 0 :=
  caputoDeriv_nonpos_of_isMinOn hα0 hα1 hat hf_cont hf_diff
    (continuousWithinAt_Iic_of_continuousOn_Ioc hat hf_deriv_cont) hf_int hmin

/-- Corollary of `caputoDeriv_nonneg_of_isMaxOn` when `deriv f` is continuous on `Set.Ioc a t₀`. -/
theorem caputoDeriv_nonneg_of_isMaxOn_of_continuousOn_deriv {α a t₀ : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hat : a < t₀) (hf_cont : ContinuousOn f (Icc a t₀))
    (hf_diff : ∀ s ∈ Ioc a t₀, DifferentiableAt ℝ f s)
    (hf_deriv_cont : ContinuousOn (deriv f) (Ioc a t₀))
    (hf_int : IntegrableOn (deriv f) (Ioo a t₀)) (hmax : IsMaxOn f (Icc a t₀) t₀) :
    0 ≤ caputoDeriv α a f t₀ :=
  caputoDeriv_nonneg_of_isMaxOn hα0 hα1 hat hf_cont hf_diff
    (continuousWithinAt_Iic_of_continuousOn_Ioc hat hf_deriv_cont) hf_int hmax

/-! ### Positive and Sharpness Witnesses -/

/-- Positive non-vacuity witness: $f(s) = (s - 1)^2$ attains its minimum on $[0, 1]$ at $t_0 = 1$,
and $({}^C D_{0^+}^{1/2} f)(1) < 0$. -/
theorem caputoDeriv_half_sq_sub_one_lt_zero :
    caputoDeriv (1 / 2) 0 (fun s : ℝ ↦ (s - 1) ^ 2) 1 < 0 := by
  let f : ℝ → ℝ := fun s ↦ (s - 1) ^ 2
  have hf_diff : ∀ s : ℝ, DifferentiableAt ℝ f s :=
    fun s ↦ ((differentiableAt_id.sub_const 1).pow 2)
  have hf_deriv : deriv f = fun s ↦ 2 * (s - 1) := by
    ext s
    exact (((hasDerivAt_id' s).sub_const 1).pow 2).deriv.trans (by ring)
  have hf_deriv_cont : ContinuousWithinAt (deriv f) (Iic 1) 1 := by
    rw [hf_deriv]; fun_prop
  have hf_int : IntegrableOn (deriv f) (Ioo 0 1) := by
    rw [hf_deriv]
    exact (ContinuousOn.integrableOn_Icc (a := 0) (b := 1) (by fun_prop)).mono_set
      Ioo_subset_Icc_self
  have hmin : IsMinOn f (Icc 0 1) 1 := isMinOn_iff.mpr fun s _ ↦ by
    dsimp only [f]; norm_num; exact sq_nonneg (s - 1)
  obtain ⟨-, -, heq⟩ := caputoDeriv_eq_of_isMinOn (α := 1 / 2) (a := 0) (t₀ := 1)
    (by norm_num) (by norm_num) zero_lt_one (by fun_prop) (fun s _ ↦ hf_diff s)
    hf_deriv_cont hf_int hmin
  rw [heq, neg_lt_zero]
  have hG : 0 < Real.Gamma (1 - (1 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  have hfa : (f 0 - f 1) / (1 - 0 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
    dsimp only [f]; norm_num
  have hint_nn : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, (f s - f 1) / (1 - s) ^ ((1 / 2 : ℝ) + 1) := by
    refine setIntegral_nonneg measurableSet_Ioo fun s hs ↦ ?_
    dsimp only [f]
    have hts : 0 < 1 - s := sub_pos.mpr hs.2
    norm_num
    positivity
  rw [hfa]
  exact mul_pos (inv_pos.mpr hG) (by linarith)

/-- Sharpness witness (dropping the extremum hypothesis): $s \mapsto s$ satisfies all regularity
and integrability hypotheses on $[0, 1]$ at $\alpha = 1/2$, yet
$0 < ({}^C D_{0^+}^{1/2} \mathrm{id})(1)$. -/
theorem caputoDeriv_half_id_pos :
    0 < caputoDeriv (1 / 2) 0 id 1 := by
  have hid : (id : ℝ → ℝ) = fun t ↦ (t - 0) ^ (1 : ℝ) := by
    ext t; simp
  rw [hid, caputoDeriv_sub_rpow (by norm_num) one_pos zero_lt_one]
  have hG1 : 0 < Real.Gamma (1 + 1 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hG2 : 0 < Real.Gamma (1 + 1 - (1 / 2 : ℝ)) := Real.Gamma_pos_of_pos (by norm_num)
  norm_num
  positivity

/-- Boundary-order sharpness witness at $\alpha = 1$: `caputoDeriv 1 a f x = 0` identically
(since $\Gamma(1 - 1) = \Gamma(0) = 0$), and in particular
`caputoDeriv 1 0 id 1 = 0 ≠ deriv id 1`. -/
theorem caputoDeriv_one_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDeriv 1 a f x = 0 := by
  simp [caputoDeriv_def, riemannLiouvilleIntegral_def]

end PaperLib.MeasureTheory
