module

public import PaperLib.Analysis.ODE.SturmOscillation.Basic
public import PaperLib.Analysis.ODE.SturmOscillation.Comparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kneser, Fite–Wintner, and Hille Oscillation and Non-Oscillation Criteria

Oscillation criteria at `∞`, eventual positivity from monotonicity, Euler power solutions, Kelvin
inversion, and non-oscillation criteria at `∞` and near `0+` for second-order Sturm–Liouville
equations `u' = u₁`, `u₁' = -q * u` (`p ≡ 1`):

1. **Kneser, Fite–Wintner, and Hille oscillation criteria (`[a, ∞)`)**:
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_forall_le_lintegral`,
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_hille`,
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_forall_exists_intervalIntegral`,
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_fite`,
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_fite_tendsto`,
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_kneser_const`,
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_kneser`,
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_hille_tendsto_const`,
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_hille_tendsto`, and
   `ODE.IsSturmLiouvilleSolOn.isOscillatoryOn_of_hille_Ioi`.
2. **Positivity from monotonicity and oscillation hypotheses**:
   `ODE.eventually_pos_of_monotoneOn_of_*`, `ODE.eventually_nonneg_of_monotoneOn_of_*`, and
   `ODE.pos_of_antitoneOn_of_*`.
3. **Euler power ODE and Kelvin inversion**:
   `ODE.isSturmLiouvilleSolOn_rpow`, `ODE.isSturmLiouvilleSolOn_sqrt`, and
   `ODE.isSturmLiouvilleSolOn_kelvinInversion`.
4. **Kneser and Hille non-oscillation at `∞` (`[a, ∞)`)**:
   `ODE.finite_zeros_on_Ici_of_kneser_const`, `ODE.finite_zeros_on_Ici_of_kneser`,
   `ODE.not_isOscillatoryOn_Ici_of_kneser`, `ODE.finite_zeros_on_Ici_of_hille_const`,
   `ODE.finite_zeros_on_Ici_of_hille`, `ODE.not_isOscillatoryOn_Ici_of_hille`,
   `ODE.finite_zeros_on_Ici_of_hille_tendsto`, and `ODE.not_isOscillatoryOn_Ici_of_hille_tendsto`.
5. **Non-oscillation near `0+` (`(0, a)` and `(0, b]`)**:
   `ODE.no_zero_of_q_nonpos_of_tendsto_zero`, `ODE.no_zero_of_q_neg_of_tendsto_zero`,
   `ODE.finite_zeros_on_Ioc_of_bddAbove`, `ODE.not_isOscillatoryOn_Ioc_of_bddAbove`,
   `ODE.finite_zeros_on_Ioc_of_kneser_zero`, `ODE.not_isOscillatoryOn_Ioc_of_kneser_zero`,
   `ODE.finite_zeros_on_Ioc_of_kneser_zero_limsup`,
   `ODE.finite_zeros_on_Ioc_of_hille_zero_const`, `ODE.finite_zeros_on_Ioc_of_hille_zero`,
   `ODE.not_isOscillatoryOn_Ioc_of_hille_zero_const`, and
   `ODE.not_isOscillatoryOn_Ioc_of_hille_zero`.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal intervalIntegral

namespace ODE

/-! ### 1. Kneser, Fite–Wintner, and Hille Oscillation Criteria -/

section KneserFiteHille

private theorem riccati_nonneg_of_no_zeros {q u u₁ : ℝ → ℝ} {t₀ : ℝ}
    (hq_nonneg : ∀ t ∈ Ici t₀, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici t₀))
    (hu_pos : ∀ t ∈ Ici t₀, 0 < u t) :
    ∀ t ∈ Ici t₀, 0 ≤ u₁ t / u t := by
  set w : ℝ → ℝ := fun t ↦ u₁ t / u t
  have hw_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt w (-(q t + w t ^ 2)) (Ici t₀) t := fun t ht ↦ by
    have hut := (hu_pos t ht).ne'
    have hu' := hu.hasDerivWithinAt_left ht; rw [div_one] at hu'
    exact ((hu.hasDerivWithinAt_right ht).div hu' hut).congr_deriv
      (by dsimp [w]; field_simp [hut]; ring)
  have hw_anti : AntitoneOn w (Ici t₀) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
    (fun t ht ↦ (hw_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hw_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ neg_nonpos.2 (add_nonneg (hq_nonneg t (interior_subset ht)) (sq_nonneg _)))
  intro t₁ ht₁; by_contra hneg; push Not at hneg
  have hw_neg : ∀ t ∈ Ici t₁, w t < 0 := fun t ht ↦ (hw_anti ht₁ (ht₁.trans ht) ht).trans_lt hneg
  set g : ℝ → ℝ := fun t ↦ -(w t)⁻¹ + t
  have hg_deriv : ∀ t ∈ Ici t₁, HasDerivWithinAt g (-q t / w t ^ 2) (Ici t₁) t := fun t ht ↦ by
    have hwt := (hw_neg t ht).ne
    have hwinv := ((hw_deriv t (ht₁.trans ht)).mono (Ici_subset_Ici.2 (mem_Ici.1 ht₁))).inv hwt
    exact ((hwinv.neg).add (hasDerivWithinAt_id t (Ici t₁))).congr_deriv (by field_simp [hwt]; ring)
  have hg_anti : AntitoneOn g (Ici t₁) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₁)
    (fun t ht ↦ (hg_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.2 (hq_nonneg t (ht₁.trans (interior_subset ht)))) (sq_nonneg _))
  set t₂ : ℝ := max (t₁ + 1) (-(w t₁)⁻¹ + t₁ + 1)
  have ht₂ : t₂ ∈ Ici t₁ := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  have hle : g t₂ ≤ g t₁ := hg_anti (mem_Ici.2 le_rfl) ht₂ ht₂
  have hg_pos : 0 < -(w t₂)⁻¹ := neg_pos.2 (inv_lt_zero.2 (hw_neg t₂ ht₂))
  dsimp only [g] at hle; linarith [le_max_right (t₁ + 1) (-(w t₁)⁻¹ + t₁ + 1)]

private theorem lintegral_Ici_eq_lintegral_Ioi (f : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Ici t, f s = ∫⁻ s in Ioi t, f s := by
  refine le_antisymm ?_ (lintegral_mono_set Ioi_subset_Ici_self)
  calc ∫⁻ s in Ici t, f s ≤ ∫⁻ s in Ioi t ∪ {t}, f s := lintegral_mono_set fun s hs ↦
        (eq_or_lt_of_le (mem_Ici.1 hs)).elim (fun h ↦ Or.inr h.symm) Or.inl
    _ ≤ (∫⁻ s in Ioi t, f s) + (∫⁻ s in ({t} : Set ℝ), f s) := lintegral_union_le _ _ _
    _ = ∫⁻ s in Ioi t, f s := by simp [Measure.restrict_singleton]

private theorem lintegral_Ici_eq_iSup_Ioc {f : ℝ → ℝ≥0∞} (t : ℝ) :
    ∫⁻ s in Ici t, f s = ⨆ n : ℕ, ∫⁻ s in Ioc t (t + (n : ℝ)), f s := by
  have hIoi_eq : Ioi t = ⋃ n : ℕ, Ioc t (t + (n : ℝ)) := by
    ext s; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    exact ⟨fun hts ↦ let ⟨n, hn⟩ := exists_nat_gt (s - t); ⟨n, hts, by linarith⟩,
      fun ⟨_, hts, _⟩ ↦ hts⟩
  have hdir : Directed (· ⊆ ·) (fun n : ℕ ↦ Ioc t (t + (n : ℝ))) :=
    Monotone.directed_le fun _ _ _ _ hs ↦ ⟨hs.1, hs.2.trans (by gcongr)⟩
  rw [lintegral_Ici_eq_lintegral_Ioi, hIoi_eq, setLIntegral_iUnion_of_directed f hdir]

private theorem integral_inv_sq {a t b : ℝ} (ht : 0 < t) (htb : t ≤ b) :
    ∫ s in t..b, (a / s ^ 2) = a * (1 / t - 1 / b) := by
  have hint : IntervalIntegrable (fun x ↦ a / x ^ 2) volume t b :=
    ContinuousOn.intervalIntegrable_of_Icc htb <|
      continuousOn_const.div (continuousOn_pow 2) fun s hs ↦
        pow_ne_zero 2 (ht.trans_le hs.1).ne'
  have hderiv : ∀ s ∈ uIcc t b, HasDerivAt (fun x ↦ -a / x) (a / s ^ 2) s := by
    rw [uIcc_of_le htb]; intro s hs
    have hs_ne := (ht.trans_le hs.1).ne'
    exact (((hasDerivAt_id s).inv hs_ne).const_mul (-a) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp; ring)).congr_deriv (by dsimp; field_simp [hs_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring

private theorem hille_bootstrap_step {q u u₁ : ℝ → ℝ} {t₀ c' α : ℝ}
    (ht₀_pos : 0 < t₀) (hq_cont : ContinuousOn q (Ici t₀))
    (hq_nonneg : ∀ t ∈ Ici t₀, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici t₀))
    (hu_pos : ∀ t ∈ Ici t₀, 0 < u t) (hc'_pos : 0 < c')
    (hhille : ∀ t ≥ t₀, ENNReal.ofReal c' < ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s))
    (hα_nn : 0 ≤ α) (hα : ∀ t ≥ t₀, α ≤ t * (u₁ t / u t)) :
    ∀ t ≥ t₀, c' + α ^ 2 ≤ t * (u₁ t / u t) := by
  set w : ℝ → ℝ := fun t ↦ u₁ t / u t
  have hw_nonneg : ∀ t ∈ Ici t₀, 0 ≤ w t := riccati_nonneg_of_no_zeros hq_nonneg hu hu_pos
  have hw_deriv : ∀ t ∈ Ici t₀, HasDerivWithinAt w (-(q t + w t ^ 2)) (Ici t₀) t := fun t ht ↦ by
    have hut := (hu_pos t ht).ne'
    have hu' := hu.hasDerivWithinAt_left ht; rw [div_one] at hu'
    exact ((hu.hasDerivWithinAt_right ht).div hu' hut).congr_deriv
      (by dsimp [w]; field_simp [hut]; ring)
  intro t ht
  have ht_pos : 0 < t := ht₀_pos.trans_le ht
  have hlt_div : ENNReal.ofReal (c' / t) < ∫⁻ s in Ici t, ENNReal.ofReal (q s) := by
    rw [ENNReal.ofReal_div_of_pos ht_pos]
    exact ENNReal.div_lt_of_lt_mul (by simpa only [mul_comm (ENNReal.ofReal t)] using hhille t ht)
  rw [lintegral_Ici_eq_iSup_Ioc] at hlt_div
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 hlt_div
  set b₀ : ℝ := t + (n : ℝ)
  have hb₀_ge : t ≤ b₀ := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hlt_b₀ : c' / t < ∫ s in t..b₀, q s := by
    have hq_int₀ : IntegrableOn q (Ioc t b₀) volume :=
      ((hq_cont.mono fun _ (hs : _ ∈ Icc t b₀) ↦ ht.trans hs.1).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self
    have hlint_eq₀ : ∫⁻ s in Ioc t b₀, ENNReal.ofReal (q s) =
        ENNReal.ofReal (∫ s in t..b₀, q s) := by
      rw [intervalIntegral.integral_of_le hb₀_ge]
      exact (ofReal_integral_eq_lintegral_ofReal hq_int₀
        (ae_restrict_of_forall_mem measurableSet_Ioc
          fun _ hs ↦ hq_nonneg _ (ht.trans hs.1.le))).symm
    rwa [hlint_eq₀, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg hc'_pos.le ht_pos.le)] at hn
  set δ : ℝ := (∫ s in t..b₀, q s) - c' / t
  have hδ_pos : 0 < δ := sub_pos.2 hlt_b₀
  set b : ℝ := max (max b₀ (t + 1)) (2 * α ^ 2 / δ + 1)
  have htb₀ : b₀ ≤ b := (le_max_left _ _).trans (le_max_left _ _)
  have htb : t < b := (lt_add_one t).trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hb_pos : 0 < b := ht_pos.trans htb
  have hq_icc : ContinuousOn q (Icc t b) := hq_cont.mono fun _ hs ↦ ht.trans hs.1
  have hq_mono_int : ∫ s in t..b₀, q s ≤ ∫ s in t..b, q s := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hq_icc.mono (Icc_subset_Icc_right htb₀)).intervalIntegrable_of_Icc
        (μ := volume) hb₀_ge)
      ((hq_icc.mono (Icc_subset_Icc_left hb₀_ge)).intervalIntegrable_of_Icc
        (μ := volume) htb₀)
    have hnonneg_tail : 0 ≤ ∫ s in b₀..b, q s := intervalIntegral.integral_nonneg (μ := volume) htb₀
      fun s hs ↦ hq_nonneg s (ht.trans (hb₀_ge.trans hs.1))
    linarith
  have htail_small : α ^ 2 / b < δ := by
    have hbd := (div_lt_iff₀ hδ_pos).1
      ((lt_add_one (2 * α ^ 2 / δ)).trans_le (le_max_right (max b₀ (t + 1)) _))
    rw [div_lt_iff₀ hb_pos]; nlinarith [sq_nonneg α]
  have hw_icc : ContinuousOn w (Icc t b) := fun s hs ↦
    (hw_deriv s (ht.trans hs.1)).continuousWithinAt.mono fun _ hs' ↦ ht.trans hs'.1
  have hw_sq_icc : ContinuousOn (fun s ↦ w s ^ 2) (Icc t b) := hw_icc.pow 2
  have hftc : ∫ s in t..b, (-(q s + w s ^ 2)) = w b - w t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htb.le hw_icc
      (fun s hs ↦ (hw_deriv s (ht.trans hs.1.le)).hasDerivAt (Ici_mem_nhds (ht.trans_lt hs.1)))
      ((hq_icc.add hw_sq_icc).neg.intervalIntegrable_of_Icc htb.le)
  have hadd := intervalIntegral.integral_add (hq_icc.intervalIntegrable_of_Icc (μ := volume) htb.le)
    (hw_sq_icc.intervalIntegrable_of_Icc (μ := volume) htb.le)
  have hw_eq : (∫ s in t..b, q s) + ∫ s in t..b, w s ^ 2 = w t - w b := by
    have hneg : ∫ s in t..b, -(q s + w s ^ 2) = -(∫ s in t..b, (q s + w s ^ 2)) :=
      intervalIntegral.integral_neg
    linarith
  have hw_sq_lower : α ^ 2 * (1 / t - 1 / b) ≤ ∫ s in t..b, w s ^ 2 := by
    have hint_inv : IntervalIntegrable (fun x ↦ α ^ 2 / x ^ 2) volume t b :=
      ContinuousOn.intervalIntegrable_of_Icc htb.le <|
        continuousOn_const.div (continuousOn_pow 2) fun s hs ↦
          pow_ne_zero 2 (ht_pos.trans_le hs.1).ne'
    rw [← integral_inv_sq ht_pos htb.le]
    refine intervalIntegral.integral_mono_on htb.le hint_inv
      (hw_sq_icc.intervalIntegrable_of_Icc (μ := volume) htb.le) fun s hs ↦ ?_
    have hs_pos : 0 < s := ht_pos.trans_le hs.1
    calc α ^ 2 / s ^ 2 = (α / s) * (α / s) := by ring
      _ ≤ w s * w s := mul_self_le_mul_self (div_nonneg hα_nn hs_pos.le)
          ((div_le_iff₀' hs_pos).2 (hα s (ht.trans hs.1)))
      _ = w s ^ 2 := (sq (w s)).symm
  have hwb_nn : 0 ≤ w b := hw_nonneg b (ht.trans htb.le)
  have hwt_div : c' / t + α ^ 2 / t ≤ w t := by
    have h1 : c' / t + δ = ∫ s in t..b₀, q s := by dsimp only [δ]; ring
    have h2 : α ^ 2 * (1 / t - 1 / b) = α ^ 2 / t - α ^ 2 / b := by ring
    linarith
  calc c' + α ^ 2 = t * (c' / t + α ^ 2 / t) := by field_simp [ht_pos.ne']
    _ ≤ t * w t := (mul_le_mul_iff_right₀ ht_pos).2 hwt_div

private lemma exists_real_gt_of_lt_liminf_ereal {ι : Type*} {l : Filter ι} {f : ι → ℝ} {b : ℝ}
    (h : (b : EReal) < Filter.liminf (fun t ↦ (f t : EReal)) l) :
    ∃ c : ℝ, b < c ∧ ∀ᶠ t in l, c ≤ f t := by
  rw [Filter.liminf_eq, lt_sSup_iff] at h
  obtain ⟨cₑ, hcₑ_ev, hcₑ_gt⟩ := h
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hcₑ_gt
  refine ⟨c, EReal.coe_lt_coe_iff.1 hc1, ?_⟩
  filter_upwards [hcₑ_ev] with t ht
  exact EReal.coe_le_coe_iff.1 (hc2.le.trans ht)

private lemma exists_real_lt_of_limsup_lt_ereal {ι : Type*} {l : Filter ι} {f : ι → ℝ} {b : ℝ}
    (h : Filter.limsup (fun t ↦ (f t : EReal)) l < (b : EReal)) :
    ∃ c : ℝ, c < b ∧ ∀ᶠ t in l, f t ≤ c := by
  rw [Filter.limsup_eq, sInf_lt_iff] at h
  obtain ⟨cₑ, hcₑ_ev, hcₑ_lt⟩ := h
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 hcₑ_lt
  refine ⟨c, EReal.coe_lt_coe_iff.1 hc2, ?_⟩
  filter_upwards [hcₑ_ev] with t ht
  exact EReal.coe_le_coe_iff.1 (ht.trans hc1.le)

private lemma exists_real_gt_of_lt_liminf_ennreal {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞}
    {b : ℝ} (hb : 0 ≤ b) (h : ENNReal.ofReal b < Filter.liminf f l) :
    ∃ c : ℝ, b < c ∧ ∀ᶠ t in l, ENNReal.ofReal c ≤ f t := by
  rw [Filter.liminf_eq, lt_sSup_iff] at h
  obtain ⟨cₑ, hcₑ_ev, hcₑ_gt⟩ := h
  obtain ⟨c, _, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcₑ_gt
  refine ⟨c, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).1 hc1, ?_⟩
  filter_upwards [hcₑ_ev] with t ht
  exact hc2.le.trans ht

private lemma exists_real_lt_of_limsup_lt_ennreal {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0∞}
    {b : ℝ} (h : Filter.limsup f l < ENNReal.ofReal b) :
    ∃ c : ℝ, 0 ≤ c ∧ c < b ∧ ∀ᶠ t in l, f t ≤ ENNReal.ofReal c := by
  rw [Filter.limsup_eq, sInf_lt_iff] at h
  obtain ⟨cₑ, hcₑ_ev, hcₑ_lt⟩ := h
  obtain ⟨c, hc_nn, hc1, hc2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hcₑ_lt
  refine ⟨c, hc_nn, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc_nn).1 hc2, ?_⟩
  filter_upwards [hcₑ_ev] with t ht
  exact ht.trans hc1.le

private lemma one_div_four_coe_ereal : ((1 / 4 : ℝ) : EReal) = (1 / 4 : EReal) := by
  rw [one_div, one_div, EReal.coe_inv]; norm_cast

private lemma one_div_four_ofReal : ENNReal.ofReal (1 / 4 : ℝ) = (1 / 4 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num

/-- **Hille oscillation criterion (uniform tail-integral form).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_forall_le_lintegral {q u u₁ : ℝ → ℝ} {a c T : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0) (hc : 1 / 4 < c)
    (hhille : ∀ t ≥ T, ENNReal.ofReal c ≤ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) :
    IsOscillatoryOn u (Ici a) := by
  by_contra hnot
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ t ∈ Ici a, M < t → u t ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnot ((isOscillatoryOn_iff_forall_exists_zero hq_cont hu hne).2 hall)
  set t₀ : ℝ := max (max a T) (M + 1)
  have ht₀_a : a ≤ t₀ := (le_max_left a T).trans (le_max_left _ _)
  have ht₀_T : T ≤ t₀ := (le_max_right a T).trans (le_max_left _ _)
  have ht₀_pos : 0 < t₀ := ha.trans_le ht₀_a
  have hne_Ici : ∀ t ∈ Ici t₀, u t ≠ 0 := fun t ht ↦
    hM t (ht₀_a.trans ht) (by linarith [le_max_right (max a T) (M + 1), mem_Ici.1 ht])
  have hwlog_pos : ∀ (v v₁ : ℝ → ℝ), IsSturmLiouvilleSolOn (fun _ ↦ 1) q v v₁ (Ici t₀) →
      (∀ t ∈ Ici t₀, 0 < v t) → False := by
    intro v v₁ hv hv_pos
    set c' : ℝ := (1 / 4 + c) / 2
    have hc'_gt : 1 / 4 < c' := by dsimp only [c']; linarith
    have hc'_pos : 0 < c' := by dsimp only [c']; linarith
    have hc'_lt : c' < c := by dsimp only [c']; linarith
    have hhille' : ∀ t ≥ t₀,
        ENNReal.ofReal c' < ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s) := fun t ht ↦
      ((ENNReal.ofReal_lt_ofReal_iff (hc'_pos.trans hc'_lt)).2 hc'_lt).trans_le
        (hhille t (ht₀_T.trans ht))
    have hq_cont₀ := hq_cont.mono (Ici_subset_Ici.2 ht₀_a)
    have hq_nn₀ : ∀ t ∈ Ici t₀, 0 ≤ q t := fun t ht ↦ hq_nonneg t (ht₀_a.trans ht)
    let seq : ℕ → ℝ := Nat.rec 0 fun _ α ↦ c' + α ^ 2
    have hseq_nn : ∀ n, 0 ≤ seq n := fun n ↦ by
      induction n with
      | zero => exact le_rfl
      | succ _ _ => exact add_nonneg hc'_pos.le (sq_nonneg _)
    have hseq_bd : ∀ n, ∀ t ≥ t₀, seq n ≤ t * (v₁ t / v t) := fun n ↦ by
      induction n with
      | zero =>
        exact fun t ht ↦ mul_nonneg (ht₀_pos.trans_le ht).le
          (riccati_nonneg_of_no_zeros hq_nn₀ hv hv_pos t ht)
      | succ n ih =>
        exact hille_bootstrap_step ht₀_pos hq_cont₀ hq_nn₀ hv hv_pos hc'_pos hhille'
          (hseq_nn n) ih
    have hseq_gap : ∀ n : ℕ, (n : ℝ) * (c' - 1 / 4) ≤ seq n := fun n ↦ by
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        have h2 : seq n + (c' - 1 / 4) ≤ c' + seq n ^ 2 := by nlinarith [sq_nonneg (seq n - 1 / 2)]
        calc ((n + 1 : ℕ) : ℝ) * (c' - 1 / 4) = (n : ℝ) * (c' - 1 / 4) + (c' - 1 / 4) := by
              push_cast; ring
          _ ≤ seq (n + 1) := by linarith
    have hv₁_anti : AntitoneOn v₁ (Ici t₀) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
      (fun t ht ↦ (hv.hasDerivWithinAt_right ht).continuousWithinAt)
      (fun t ht ↦ (hv.hasDerivWithinAt_right (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ neg_nonpos.2 (mul_nonneg (hq_nn₀ t (interior_subset ht))
        (hv_pos t (interior_subset ht)).le))
    set T₁ : ℝ := 2 * t₀
    have hT₁_ge : t₀ ≤ T₁ := by dsimp only [T₁]; linarith
    have hftc_v : ∫ s in t₀..T₁, v₁ s = v T₁ - v t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT₁_ge
        (hv.continuousOn_left.mono fun _ (hs : _ ∈ Icc t₀ T₁) ↦ hs.1)
        (fun s hs ↦ by simpa only [div_one] using
          (hv.hasDerivWithinAt_left hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
        ((hv.continuousOn_right.mono fun _ (hs : _ ∈ Icc t₀ T₁) ↦ hs.1).intervalIntegrable_of_Icc
          hT₁_ge)
    have hv₁_int : (T₁ - t₀) * v₁ T₁ ≤ ∫ s in t₀..T₁, v₁ s := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using
        intervalIntegral.integral_mono_on hT₁_ge intervalIntegrable_const
          ((hv.continuousOn_right.mono fun _ (hs : _ ∈ Icc t₀ T₁) ↦
            hs.1).intervalIntegrable_of_Icc (μ := volume) hT₁_ge)
          fun s hs ↦ hv₁_anti hs.1 hT₁_ge hs.2
    have hupper : T₁ * (v₁ T₁ / v T₁) < 2 := by
      have hvT₁ : 0 < v T₁ := hv_pos T₁ hT₁_ge
      have hvt₀ : 0 < v t₀ := hv_pos t₀ (mem_Ici.2 le_rfl)
      have hupper_v : t₀ * v₁ T₁ < v T₁ := by
        rw [show T₁ - t₀ = t₀ by dsimp only [T₁]; ring] at hv₁_int; linarith
      calc T₁ * (v₁ T₁ / v T₁) = 2 * (t₀ * v₁ T₁) / v T₁ := by dsimp only [T₁]; ring
        _ < 2 * v T₁ / v T₁ := by gcongr
        _ = 2 := by field_simp [hvT₁.ne']
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (c' - 1 / 4))
    have hgt2 : 2 < seq n := ((div_lt_iff₀ (sub_pos.2 hc'_gt)).1 hn).trans_le (hseq_gap n)
    linarith [hseq_bd n T₁ hT₁_ge]
  have hcont := hu.continuousOn_left.mono (Ici_subset_Ici.2 ht₀_a)
  rcases lt_or_gt_of_ne (hne_Ici t₀ (mem_Ici.2 le_rfl)) with hneg | hpos
  · refine hwlog_pos (-u) (-u₁) (hu.neg.mono (Ici_subset_Ici.2 ht₀_a)) fun t ht ↦
      neg_pos.2 (lt_of_not_ge fun hge ↦ (eq_or_lt_of_le hge).elim (fun h ↦ hne_Ici t ht h.symm)
        fun hpos_t ↦ by
          obtain ⟨s, hs, hus⟩ := intermediate_value_Icc ht (hcont.mono fun _ hs ↦ hs.1)
            ⟨hneg.le, hpos_t.le⟩
          exact hne_Ici s hs.1 hus)
  · refine hwlog_pos u u₁ (hu.mono (Ici_subset_Ici.2 ht₀_a)) fun t ht ↦
      lt_of_not_ge fun hle ↦ (eq_or_lt_of_le hle).elim (hne_Ici t ht) fun hneg_t ↦ by
        obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' ht (hcont.mono fun _ hs ↦ hs.1)
          ⟨hneg_t.le, hpos.le⟩
        exact hne_Ici s hs.1 hus

/-- **Hille oscillation criterion (`liminf` over `ℝ≥0∞` tails).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_hille {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hhille : (1 / 4 : ℝ≥0∞) <
      Filter.liminf (fun t ↦ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) atTop) :
    IsOscillatoryOn u (Ici a) := by
  obtain ⟨c, hc_gt, hc_ev⟩ := exists_real_gt_of_lt_liminf_ennreal (by norm_num)
    (one_div_four_ofReal.symm ▸ hhille)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  exact hu.isOscillatoryOn_of_forall_le_lintegral ha hq_cont hq_nonneg hne hc_gt hT₀

/-- **Hille oscillation criterion (interval-integral form).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_forall_exists_intervalIntegral
    {q u u₁ : ℝ → ℝ} {a c T : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hc : 1 / 4 < c) (hT : a ≤ T)
    (hhille : ∀ t ≥ T, ∃ b ≥ t, c ≤ t * ∫ s in t..b, q s) :
    IsOscillatoryOn u (Ici a) := by
  refine hu.isOscillatoryOn_of_forall_le_lintegral ha hq_cont hq_nonneg hne (T := T) hc
    fun t ht ↦ ?_
  obtain ⟨b, htb, hcb⟩ := hhille t ht
  have ht_pos : 0 < t := ha.trans_le (hT.trans ht)
  have hq_int : IntegrableOn q (Ioc t b) volume :=
    ((hq_cont.mono fun _ (hs : _ ∈ Icc t b) ↦ (hT.trans ht).trans hs.1).integrableOn_Icc).mono_set
      Ioc_subset_Icc_self
  have hlint : ∫⁻ s in Ioc t b, ENNReal.ofReal (q s) = ENNReal.ofReal (∫ s in t..b, q s) := by
    rw [intervalIntegral.integral_of_le htb]
    exact (ofReal_integral_eq_lintegral_ofReal hq_int (ae_restrict_of_forall_mem measurableSet_Ioc
      fun _ hs ↦ hq_nonneg _ ((hT.trans ht).trans hs.1.le))).symm
  calc ENNReal.ofReal c ≤ ENNReal.ofReal (t * ∫ s in t..b, q s) := ENNReal.ofReal_le_ofReal hcb
    _ = ENNReal.ofReal t * ENNReal.ofReal (∫ s in t..b, q s) := ENNReal.ofReal_mul ht_pos.le
    _ ≤ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s) := by
      rw [← hlint]; gcongr; exact fun _ hs ↦ hs.1.le

/-- **Fite oscillation criterion (`ℝ≥0∞` integral form).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_fite {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hfite : ∫⁻ s in Ici a, ENNReal.ofReal (q s) = ⊤) :
    IsOscillatoryOn u (Ici a) := by
  refine hu.isOscillatoryOn_of_forall_le_lintegral ha hq_cont hq_nonneg hne
    (c := 1) (T := a) (by norm_num) fun t ht ↦ ?_
  have hhead_lt : ∫⁻ s in Icc a t, ENNReal.ofReal (q s) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hq_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
      (ae_restrict_of_forall_mem measurableSet_Icc fun _ hs ↦ hq_nonneg _ hs.1)]
    exact ENNReal.ofReal_lt_top
  have htail_top : ∫⁻ s in Ici t, ENNReal.ofReal (q s) = ⊤ := by
    by_contra hne_top
    have hle : ∫⁻ s in Ici a, ENNReal.ofReal (q s) ≤
        (∫⁻ s in Icc a t, ENNReal.ofReal (q s)) + ∫⁻ s in Ici t, ENNReal.ofReal (q s) :=
      (lintegral_mono_set fun s (hs : s ∈ Ici a) ↦
        (le_or_gt s t).elim (fun h ↦ Or.inl ⟨hs, h⟩) (fun h ↦ Or.inr h.le)).trans
        (lintegral_union_le (fun s ↦ ENNReal.ofReal (q s)) _ _)
    rw [hfite] at hle
    exact (ENNReal.add_lt_top.2 ⟨hhead_lt, lt_top_iff_ne_top.2 hne_top⟩).not_ge hle
  rw [htail_top, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 (ha.trans_le ht))]
  exact le_top

/-- **Fite oscillation criterion (divergent interval-integral form).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_fite_tendsto {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hfite : Tendsto (fun b ↦ ∫ s in a..b, q s) atTop atTop) :
    IsOscillatoryOn u (Ici a) := by
  refine hu.isOscillatoryOn_of_forall_exists_intervalIntegral ha hq_cont hq_nonneg hne
    (c := 1) (T := a) (by norm_num) le_rfl fun t ht ↦ ?_
  have ht_pos : 0 < t := ha.trans_le ht
  obtain ⟨b, hbig, hb_ge⟩ :=
    ((hfite.eventually (eventually_ge_atTop (1 / t + ∫ s in a..t, q s))).and
      (eventually_ge_atTop t)).exists
  refine ⟨b, hb_ge, ?_⟩
  have hq_icc : ContinuousOn q (Icc a b) := hq_cont.mono fun _ hs ↦ hs.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hq_icc.mono (Icc_subset_Icc_right hb_ge)).intervalIntegrable_of_Icc (μ := volume) ht)
    ((hq_icc.mono (Icc_subset_Icc_left ht)).intervalIntegrable_of_Icc (μ := volume) hb_ge)
  have h1 : 1 / t ≤ ∫ s in t..b, q s := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 ht_pos.le
  rwa [mul_one_div_cancel ht_pos.ne'] at h2

/-- **Kneser oscillation criterion (uniform quadratic lower bound).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_kneser_const {q u u₁ : ℝ → ℝ} {a c T : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hc : 1 / 4 < c) (hT : a ≤ T) (hkneser : ∀ t ≥ T, c ≤ t ^ 2 * q t) :
    IsOscillatoryOn u (Ici a) := by
  set c' : ℝ := (1 / 4 + c) / 2
  have hc'_gt : 1 / 4 < c' := by dsimp only [c']; linarith
  have hc_sub : 0 < c - c' := by dsimp only [c']; linarith
  refine hu.isOscillatoryOn_of_forall_exists_intervalIntegral ha hq_cont hq_nonneg hne hc'_gt hT
    fun t ht ↦ ?_
  have ht_pos : 0 < t := ha.trans_le (hT.trans ht)
  set b : ℝ := 2 * c * t / (c - c')
  have htb : t ≤ b := by
    have h1 : 1 ≤ 2 * c / (c - c') := (one_le_div hc_sub).2 (by dsimp only [c']; linarith)
    calc t = 1 * t := (one_mul t).symm
      _ ≤ (2 * c / (c - c')) * t := mul_le_mul_of_nonneg_right h1 ht_pos.le
      _ = b := by ring
  refine ⟨b, htb, ?_⟩
  have hint_inv : IntervalIntegrable (fun x ↦ c / x ^ 2) volume t b :=
    ContinuousOn.intervalIntegrable_of_Icc htb <|
      continuousOn_const.div (continuousOn_pow 2) fun s hs ↦
        pow_ne_zero 2 (ht_pos.trans_le hs.1).ne'
  have hmono_int : ∫ s in t..b, (c / s ^ 2) ≤ ∫ s in t..b, q s :=
    intervalIntegral.integral_mono_on htb hint_inv
      ((hq_cont.mono fun _ (hs : _ ∈ Icc t b) ↦ (hT.trans ht).trans hs.1).intervalIntegrable_of_Icc
        htb)
      fun s hs ↦ (div_le_iff₀' (sq_pos_of_pos (ht_pos.trans_le hs.1))).2
        (hkneser s (ht.trans hs.1))
  rw [integral_inv_sq ht_pos htb] at hmono_int
  have hcalc : t * (c * (1 / t - 1 / b)) = (c + c') / 2 := by
    dsimp only [b]; field_simp [ht_pos.ne', (show c ≠ 0 by linarith), hc_sub.ne']; ring
  exact (show c' ≤ (c + c') / 2 by dsimp only [c']; linarith).trans
    (hcalc ▸ mul_le_mul_of_nonneg_left hmono_int ht_pos.le)

/-- **Kneser oscillation criterion (`liminf` over `EReal`).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_kneser {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hkneser : (1 / 4 : EReal) < Filter.liminf (fun t : ℝ ↦ ((t ^ 2 * q t : ℝ) : EReal)) atTop) :
    IsOscillatoryOn u (Ici a) := by
  obtain ⟨c, hc_gt, hc_ev⟩ := exists_real_gt_of_lt_liminf_ereal (one_div_four_coe_ereal ▸ hkneser)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  exact hu.isOscillatoryOn_of_kneser_const ha hq_cont hq_nonneg hne hc_gt (le_max_left a T₀)
    fun t ht ↦ hT₀ t ((le_max_right a T₀).trans ht)

/-- **Hille oscillation criterion (uniform real improper-integral form).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_hille_tendsto_const {q u u₁ I : ℝ → ℝ}
    {a c T : ℝ} (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hc : 1 / 4 < c) (hT : a ≤ T)
    (hI : ∀ t ≥ T, Tendsto (fun b ↦ ∫ s in t..b, q s) atTop (𝓝 (I t)))
    (hhille : ∀ t ≥ T, c ≤ t * I t) :
    IsOscillatoryOn u (Ici a) := by
  set c' : ℝ := (1 / 4 + c) / 2
  have hc'_gt : 1 / 4 < c' := by dsimp only [c']; linarith
  have hc'_lt : c' < c := by dsimp only [c']; linarith
  refine hu.isOscillatoryOn_of_forall_exists_intervalIntegral ha hq_cont hq_nonneg hne
    hc'_gt hT fun t ht ↦ ?_
  have ht_pos : 0 < t := ha.trans_le (hT.trans ht)
  have hlt : c' / t < I t := (div_lt_iff₀' ht_pos).2 (hc'_lt.trans_le (hhille t ht))
  obtain ⟨b, hb_lt, hb_ge⟩ :=
    (((hI t ht).eventually (Ioi_mem_nhds hlt)).and (eventually_ge_atTop t)).exists
  exact ⟨b, hb_ge, (div_lt_iff₀' ht_pos).1 hb_lt |>.le⟩

/-- **Hille oscillation criterion (`liminf` of real improper integrals over `EReal`).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_hille_tendsto {q u u₁ I : ℝ → ℝ} {a : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hI : ∀ t ≥ a, Tendsto (fun b ↦ ∫ s in t..b, q s) atTop (𝓝 (I t)))
    (hhille : (1 / 4 : EReal) < Filter.liminf (fun t : ℝ ↦ ((t * I t : ℝ) : EReal)) atTop) :
    IsOscillatoryOn u (Ici a) := by
  obtain ⟨c, hc_gt, hc_ev⟩ := exists_real_gt_of_lt_liminf_ereal (one_div_four_coe_ereal ▸ hhille)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  exact hu.isOscillatoryOn_of_hille_tendsto_const ha hq_cont hq_nonneg hne hc_gt (le_max_left a T₀)
    (fun t ht ↦ hI t ((le_max_left a T₀).trans ht)) fun t ht ↦ hT₀ t ((le_max_right a T₀).trans ht)

/-- **Hille oscillation criterion (`liminf` of `Ioi` Bochner tails over `EReal`).** -/
theorem IsSturmLiouvilleSolOn.isOscillatoryOn_of_hille_Ioi {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hq_int : IntegrableOn q (Ioi a))
    (hhille : (1 / 4 : EReal) <
      Filter.liminf (fun t : ℝ ↦ ((t * ∫ s in Ioi t, q s : ℝ) : EReal)) atTop) :
    IsOscillatoryOn u (Ici a) :=
  hu.isOscillatoryOn_of_hille_tendsto ha hq_cont hq_nonneg hne
    (fun t ht ↦ intervalIntegral_tendsto_integral_Ioi t (hq_int.mono_set (Ioi_subset_Ioi ht))
      tendsto_id)
    hhille

end KneserFiteHille

/-! ### 2. Eventual Nonnegativity and Positivity from Monotonicity -/

section MonotoneSignCriteria

private lemma eventually_pos_of_monotoneOn_of_ex {q : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_mono : MonotoneOn q (Ioi 0)) (hex : ∃ T ≥ a, 0 < q T) :
    ∃ T ≥ a, ∀ t ≥ T, 0 < q t :=
  let ⟨T, hTa, hqT⟩ := hex
  ⟨T, hTa, fun _ ht ↦ hqT.trans_le (hq_mono (ha.trans_le hTa) (ha.trans_le (hTa.trans ht)) ht)⟩

/-- A nondecreasing potential on `(0, ∞)` satisfying Kneser's oscillation condition is eventually
strictly positive. -/
theorem eventually_pos_of_monotoneOn_of_kneser {q : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_mono : MonotoneOn q (Ioi 0))
    (hkneser : (1 / 4 : EReal) < Filter.liminf (fun t : ℝ ↦ ((t ^ 2 * q t : ℝ) : EReal)) atTop) :
    ∃ T ≥ a, ∀ t ≥ T, 0 < q t := by
  obtain ⟨c, hc_gt, hc_ev⟩ := exists_real_gt_of_lt_liminf_ereal (one_div_four_coe_ereal ▸ hkneser)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  refine eventually_pos_of_monotoneOn_of_ex ha hq_mono ⟨max a T₀, le_max_left a T₀, ?_⟩
  exact pos_of_mul_pos_right
    ((by linarith : (0 : ℝ) < c).trans_le (hT₀ _ (le_max_right a T₀))) (sq_nonneg _)

/-- A nondecreasing potential on `(0, ∞)` satisfying Fite's divergent-integral condition is
eventually strictly positive. -/
theorem eventually_pos_of_monotoneOn_of_fite_tendsto {q : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_mono : MonotoneOn q (Ioi 0))
    (hfite : Tendsto (fun b ↦ ∫ s in a..b, q s) atTop atTop) :
    ∃ T ≥ a, ∀ t ≥ T, 0 < q t := by
  refine eventually_pos_of_monotoneOn_of_ex ha hq_mono ?_
  by_contra hnonpos; push Not at hnonpos
  obtain ⟨b, hb_int, hb_ge⟩ :=
    ((hfite.eventually (eventually_ge_atTop (1 : ℝ))).and (eventually_ge_atTop a)).exists
  have hle : ∫ s in a..b, q s ≤ 0 := by
    rw [intervalIntegral.integral_of_le hb_ge]
    exact setIntegral_nonpos measurableSet_Ioc fun s hs ↦ hnonpos s hs.1.le
  linarith

/-- A nondecreasing potential on `(0, ∞)` satisfying Hille's `ℝ≥0∞` condition is eventually
strictly positive. -/
theorem eventually_pos_of_monotoneOn_of_hille {q : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_mono : MonotoneOn q (Ioi 0))
    (hhille : (1 / 4 : ℝ≥0∞) <
      Filter.liminf (fun t ↦ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) atTop) :
    ∃ T ≥ a, ∀ t ≥ T, 0 < q t := by
  obtain ⟨c, hc_gt, hc_ev⟩ := exists_real_gt_of_lt_liminf_ennreal (by norm_num)
    (one_div_four_ofReal.symm ▸ hhille)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  refine eventually_pos_of_monotoneOn_of_ex ha hq_mono ?_
  by_contra hnonpos; push Not at hnonpos
  have hzero : ∫⁻ s in Ici (max a T₀), ENNReal.ofReal (q s) = 0 :=
    setLIntegral_eq_zero measurableSet_Ici fun s hs ↦
      ENNReal.ofReal_of_nonpos (hnonpos s ((le_max_left a T₀).trans hs))
  have hbd := hT₀ (max a T₀) (le_max_right a T₀)
  rw [hzero, mul_zero] at hbd
  exact (ENNReal.ofReal_pos.2 (by linarith : 0 < c)).not_ge hbd

/-- A nondecreasing potential on `(0, ∞)` satisfying Hille's real improper-integral condition is
eventually strictly positive. -/
theorem eventually_pos_of_monotoneOn_of_hille_tendsto {q I : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_mono : MonotoneOn q (Ioi 0))
    (hI : ∀ t ≥ a, Tendsto (fun b ↦ ∫ s in t..b, q s) atTop (𝓝 (I t)))
    (hhille : (1 / 4 : EReal) < Filter.liminf (fun t : ℝ ↦ ((t * I t : ℝ) : EReal)) atTop) :
    ∃ T ≥ a, ∀ t ≥ T, 0 < q t := by
  obtain ⟨c, hc_gt, hc_ev⟩ := exists_real_gt_of_lt_liminf_ereal (one_div_four_coe_ereal ▸ hhille)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  refine eventually_pos_of_monotoneOn_of_ex ha hq_mono ?_
  by_contra hnonpos; push Not at hnonpos
  set T₁ : ℝ := max a T₀
  have hI_nonpos : I T₁ ≤ 0 := le_of_tendsto (hI T₁ (le_max_left a T₀)) <|
    Filter.eventually_atTop.2 ⟨T₁, fun b hb ↦ by
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_nonpos measurableSet_Ioc fun s hs ↦
        hnonpos s ((le_max_left a T₀).trans hs.1.le)⟩
  have hmul_nonpos : T₁ * I T₁ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (ha.trans_le (le_max_left a T₀)).le hI_nonpos
  linarith [hT₀ T₁ (le_max_right a T₀)]

/-- Eventual nonnegativity for a nondecreasing potential satisfying Kneser's condition. -/
theorem eventually_nonneg_of_monotoneOn_of_kneser {q : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hq_mono : MonotoneOn q (Ioi 0))
    (hkneser : (1 / 4 : EReal) < Filter.liminf (fun t : ℝ ↦ ((t ^ 2 * q t : ℝ) : EReal)) atTop) :
    ∃ T ≥ a, ∀ t ≥ T, 0 ≤ q t :=
  let ⟨T, hTa, hpos⟩ := eventually_pos_of_monotoneOn_of_kneser ha hq_mono hkneser
  ⟨T, hTa, fun t ht ↦ (hpos t ht).le⟩

/-- Eventual nonnegativity for a nondecreasing potential satisfying Fite's condition. -/
theorem eventually_nonneg_of_monotoneOn_of_fite_tendsto {q : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hq_mono : MonotoneOn q (Ioi 0)) (hfite : Tendsto (fun b ↦ ∫ s in a..b, q s) atTop atTop) :
    ∃ T ≥ a, ∀ t ≥ T, 0 ≤ q t :=
  let ⟨T, hTa, hpos⟩ := eventually_pos_of_monotoneOn_of_fite_tendsto ha hq_mono hfite
  ⟨T, hTa, fun t ht ↦ (hpos t ht).le⟩

/-- Eventual nonnegativity for a nondecreasing potential satisfying Hille's `ℝ≥0∞` condition. -/
theorem eventually_nonneg_of_monotoneOn_of_hille {q : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hq_mono : MonotoneOn q (Ioi 0))
    (hhille : (1 / 4 : ℝ≥0∞) <
      Filter.liminf (fun t ↦ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) atTop) :
    ∃ T ≥ a, ∀ t ≥ T, 0 ≤ q t :=
  let ⟨T, hTa, hpos⟩ := eventually_pos_of_monotoneOn_of_hille ha hq_mono hhille
  ⟨T, hTa, fun t ht ↦ (hpos t ht).le⟩

/-- Eventual nonnegativity for a nondecreasing potential satisfying Hille's real improper-integral
condition. -/
theorem eventually_nonneg_of_monotoneOn_of_hille_tendsto {q I : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hq_mono : MonotoneOn q (Ioi 0))
    (hI : ∀ t ≥ a, Tendsto (fun b ↦ ∫ s in t..b, q s) atTop (𝓝 (I t)))
    (hhille : (1 / 4 : EReal) < Filter.liminf (fun t : ℝ ↦ ((t * I t : ℝ) : EReal)) atTop) :
    ∃ T ≥ a, ∀ t ≥ T, 0 ≤ q t :=
  let ⟨T, hTa, hpos⟩ := eventually_pos_of_monotoneOn_of_hille_tendsto ha hq_mono hI hhille
  ⟨T, hTa, fun t ht ↦ (hpos t ht).le⟩

/-- A nonincreasing potential on `(0, ∞)` satisfying Kneser's oscillation condition is strictly
positive everywhere on `(0, ∞)`. -/
theorem pos_of_antitoneOn_of_kneser {q : ℝ → ℝ} (hq_anti : AntitoneOn q (Ioi 0))
    (hkneser : (1 / 4 : EReal) < Filter.liminf (fun t : ℝ ↦ ((t ^ 2 * q t : ℝ) : EReal)) atTop) :
    ∀ t ∈ Ioi 0, 0 < q t := by
  obtain ⟨c, hc_gt, hc_ev⟩ := exists_real_gt_of_lt_liminf_ereal (one_div_four_coe_ereal ▸ hkneser)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  intro t ht
  set T : ℝ := max (max t 1) T₀
  have hT_pos : 0 < T := zero_lt_one.trans_le ((le_max_right t 1).trans (le_max_left _ _))
  have hqT : 0 < q T := pos_of_mul_pos_right
    ((by linarith : (0 : ℝ) < c).trans_le (hT₀ T (le_max_right _ _))) (sq_nonneg T)
  exact hqT.trans_le (hq_anti ht hT_pos ((le_max_left t 1).trans (le_max_left _ _)))

/-- A nonincreasing potential on `(0, ∞)` satisfying Fite's divergent-integral condition is strictly
positive everywhere on `(0, ∞)`. -/
theorem pos_of_antitoneOn_of_fite_tendsto {q : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hq_anti : AntitoneOn q (Ioi 0)) (hfite : Tendsto (fun b ↦ ∫ s in a..b, q s) atTop atTop) :
    ∀ t ∈ Ioi 0, 0 < q t := by
  intro t₀ ht₀
  by_contra hnonpos; push Not at hnonpos
  set T : ℝ := max a t₀
  have haT : a ≤ T := le_max_left a t₀
  have hint_aT : IntervalIntegrable q volume a T := AntitoneOn.intervalIntegrable
    (hq_anti.mono fun _ hs ↦ by rw [uIcc_of_le haT] at hs; exact ha.trans_le hs.1)
  obtain ⟨b, hb_gt, hb_ge⟩ :=
    ((hfite.eventually (eventually_gt_atTop (∫ s in a..T, q s))).and
      (eventually_ge_atTop T)).exists
  have hint_Tb : IntervalIntegrable q volume T b := AntitoneOn.intervalIntegrable
    (hq_anti.mono fun _ hs ↦ by rw [uIcc_of_le hb_ge] at hs; exact (ha.trans_le haT).trans_le hs.1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_aT hint_Tb
  have htail : ∫ s in T..b, q s ≤ 0 := by
    rw [intervalIntegral.integral_of_le hb_ge]
    exact setIntegral_nonpos measurableSet_Ioc fun s hs ↦ (hq_anti ht₀
      (ht₀.trans_le ((le_max_right a t₀).trans hs.1.le)) ((le_max_right a t₀).trans hs.1.le)).trans
      hnonpos
  linarith

/-- A nonincreasing potential on `(0, ∞)` satisfying Hille's `ℝ≥0∞` condition is strictly positive
everywhere on `(0, ∞)`. -/
theorem pos_of_antitoneOn_of_hille {q : ℝ → ℝ} (hq_anti : AntitoneOn q (Ioi 0))
    (hhille : (1 / 4 : ℝ≥0∞) <
      Filter.liminf (fun t ↦ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) atTop) :
    ∀ t ∈ Ioi 0, 0 < q t := by
  obtain ⟨c, hc_gt, hc_ev⟩ := exists_real_gt_of_lt_liminf_ennreal (by norm_num)
    (one_div_four_ofReal.symm ▸ hhille)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  intro t₀ ht₀
  by_contra hnonpos; push Not at hnonpos
  have hzero : ∫⁻ s in Ici (max t₀ T₀), ENNReal.ofReal (q s) = 0 :=
    setLIntegral_eq_zero measurableSet_Ici fun s hs ↦
      ENNReal.ofReal_of_nonpos ((hq_anti ht₀ (ht₀.trans_le ((le_max_left t₀ T₀).trans hs))
        ((le_max_left t₀ T₀).trans hs)).trans hnonpos)
  have hbd := hT₀ (max t₀ T₀) (le_max_right t₀ T₀)
  rw [hzero, mul_zero] at hbd
  exact (ENNReal.ofReal_pos.2 (by linarith : 0 < c)).not_ge hbd

/-- A nonincreasing potential on `(0, ∞)` satisfying Hille's real improper-integral condition is
strictly positive everywhere on `(0, ∞)`. -/
theorem pos_of_antitoneOn_of_hille_tendsto {q I : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_anti : AntitoneOn q (Ioi 0))
    (hI : ∀ t ≥ a, Tendsto (fun b ↦ ∫ s in t..b, q s) atTop (𝓝 (I t)))
    (hhille : (1 / 4 : EReal) < Filter.liminf (fun t : ℝ ↦ ((t * I t : ℝ) : EReal)) atTop) :
    ∀ t ∈ Ioi 0, 0 < q t := by
  obtain ⟨c, hc_gt, hc_ev⟩ := exists_real_gt_of_lt_liminf_ereal (one_div_four_coe_ereal ▸ hhille)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  intro t₀ ht₀
  by_contra hnonpos; push Not at hnonpos
  set T : ℝ := max (max a t₀) T₀
  have haT : a ≤ T := (le_max_left a t₀).trans (le_max_left _ _)
  have ht₀T : t₀ ≤ T := (le_max_right a t₀).trans (le_max_left _ _)
  have hI_nonpos : I T ≤ 0 := le_of_tendsto (hI T haT) <|
    Filter.eventually_atTop.2 ⟨T, fun b hb ↦ by
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_nonpos measurableSet_Ioc fun s hs ↦
        (hq_anti ht₀ (ht₀.trans_le (ht₀T.trans hs.1.le)) (ht₀T.trans hs.1.le)).trans hnonpos⟩
  have hmul_nonpos : T * I T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (ha.trans_le haT).le hI_nonpos
  linarith [hT₀ T (le_max_right _ _)]

end MonotoneSignCriteria

/-! ### 3. Euler Power Solutions and Kelvin Inversion -/

section EulerAndKelvin

/-- Euler power solution: `t ^ α` solves `u'' + (α * (1 - α) / t ^ 2) u = 0` on any
`S ⊆ Ioi 0`. -/
theorem isSturmLiouvilleSolOn_rpow (α : ℝ) (S : Set ℝ) (hS : S ⊆ Ioi 0) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ α * (1 - α) / t ^ 2)
      (fun t ↦ t ^ α) (fun t ↦ α * t ^ (α - 1)) S := by
  rw [isSturmLiouvilleSolOn_iff]; intro t ht
  have ht_pos : 0 < t := hS ht
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
    Real.hasDerivAt_rpow_const (p := α) (Or.inl ht_pos.ne')
  have hd2 : HasDerivAt (fun s : ℝ ↦ α * s ^ (α - 1)) (-(α * (1 - α) / t ^ 2 * t ^ α)) t := by
    have hd := (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht_pos.ne')).const_mul α
    refine hd.congr_deriv ?_
    have hpow : t ^ (α - 1 - 1 : ℝ) = t ^ α * t ^ (-2 : ℝ) := by
      rw [← Real.rpow_add ht_pos]; ring_nf
    rw [hpow, Real.rpow_neg ht_pos.le, Real.rpow_two]; ring
  exact ⟨zero_lt_one, by simpa only [div_one] using hd1.hasDerivWithinAt, hd2.hasDerivWithinAt⟩

/-- Critical Euler reference solution `t ^ (1 / 2)` for `q(t) = 1 / (4 * t ^ 2)` on `Ioi 0`. -/
theorem isSturmLiouvilleSolOn_sqrt (S : Set ℝ) (hS : S ⊆ Ioi 0) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ 1 / (4 * t ^ 2))
      (fun t ↦ t ^ (1 / 2 : ℝ)) (fun t ↦ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) S := by
  have hrpow := isSturmLiouvilleSolOn_rpow (1 / 2 : ℝ) S hS
  have hpot : (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 - 1 / 2) / t ^ 2) = fun t ↦ 1 / (4 * t ^ 2) := by
    ext t; ring
  have hder : (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ ((1 / 2 : ℝ) - 1)) =
      fun t ↦ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) := by
    ext t; norm_num
  rwa [hpot, hder] at hrpow

/-- **Kelvin inversion** for Sturm–Liouville equations: if `(u, u₁)` solves `u'' + q u = 0` on
`S` and `(·⁻¹)` maps `T ⊆ Ioi 0` into `S`, then `v(t) = t * u (1 / t)` and
`v₁(t) = u (1 / t) - (1 / t) * u₁ (1 / t)` solve `v'' + (q (1 / t) / t ^ 4) v = 0` on `T`. -/
theorem isSturmLiouvilleSolOn_kelvinInversion {q u u₁ : ℝ → ℝ} {S T : Set ℝ}
    (hT : T ⊆ Ioi 0) (hmap : MapsTo (·⁻¹) T S)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ S) :
    IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ q (1 / t) / t ^ 4)
      (fun t ↦ t * u (1 / t)) (fun t ↦ u (1 / t) - (1 / t) * u₁ (1 / t)) T := by
  rw [isSturmLiouvilleSolOn_iff]; intro t ht
  have ht_ne : t ≠ 0 := (hT ht).ne'
  simp_rw [one_div]
  have hinv : HasDerivWithinAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) T t :=
    (hasDerivAt_inv ht_ne).hasDerivWithinAt
  have hu_left : HasDerivWithinAt (fun s : ℝ ↦ u s⁻¹) (u₁ t⁻¹ * -(t ^ 2)⁻¹) T t := by
    have h1 := hu.hasDerivWithinAt_left (hmap ht); rw [div_one] at h1
    exact h1.comp t hinv hmap
  have hu_right : HasDerivWithinAt (fun s : ℝ ↦ u₁ s⁻¹) (-(q t⁻¹ * u t⁻¹) * -(t ^ 2)⁻¹) T t :=
    (hu.hasDerivWithinAt_right (hmap ht)).comp t hinv hmap
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [div_one]
    exact ((hasDerivWithinAt_id t T).mul hu_left).congr_deriv
      (by simp only [id_eq]; field_simp [ht_ne]; ring)
  · exact (hu_left.sub (hinv.mul hu_right)).congr_deriv (by field_simp [ht_ne]; ring)

end EulerAndKelvin

/-! ### 4. Kneser and Hille Non-Oscillation at `∞` -/

section NonOscillationInfinity

private theorem exists_ne_zero_on_Icc_of_Ici {q u u₁ : ℝ → ℝ} {a z₁ z₂ : ℝ}
    (hq_cont : ContinuousOn q (Ici a))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hne : ∃ t ∈ Ici a, u t ≠ 0) (hz₁ : a ≤ z₁) (hz₁₂ : z₁ < z₂) :
    ∃ t ∈ Icc z₁ z₂, u t ≠ 0 := by
  by_contra hzero_all; push Not at hzero_all
  have hsub_icc : Icc z₁ z₂ ⊆ Ici a := fun _ hs ↦ hz₁.trans hs.1
  have ⟨huz₁, hu₁z₁⟩ := eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin (hu.mono hsub_icc)
    (left_mem_Icc.2 hz₁₂.le) Subset.rfl ((mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo hz₁₂.ne]; exact left_mem_Icc.2 hz₁₂.le)).mono
        (nhdsWithin_mono z₁ fun _ ht ↦ ⟨Ioo_subset_Icc_self ht, ht.1.ne'⟩)) hzero_all
  obtain ⟨t₀, ht₀, hut₀⟩ := hne
  have hsub2 : Icc (min z₁ t₀) (max z₂ t₀) ⊆ Ici a := fun _ hs ↦ (le_min hz₁ ht₀).trans hs.1
  exact hut₀ (eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const (hq_cont.mono hsub2)
    (hu.mono hsub2) ⟨min_le_left _ _, hz₁₂.le.trans (le_max_left _ _)⟩ huz₁ hu₁z₁ t₀
    ⟨min_le_right _ _, le_max_right _ _⟩).1

private theorem finite_zeros_on_Ici_of_pair_contr {q u u₁ : ℝ → ℝ} {a T : ℝ}
    (haT : a ≤ T) (hq_cont : ContinuousOn q (Ici a))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (h_no_pair : ∀ z₁ ∈ Ici T, ∀ z₂ ∈ Ici T, z₁ < z₂ → u z₁ = 0 → u z₂ = 0 → False) :
    {t ∈ Ici a | u t = 0}.Finite := by
  have hfin_right : {t ∈ Ici T | u t = 0}.Finite :=
    Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ ↦ by
      rcases lt_trichotomy z₁ z₂ with hlt | rfl | hgt
      · exact (h_no_pair z₁ hz₁.1 z₂ hz₂.1 hlt hz₁.2 hz₂.2).elim
      · rfl
      · exact (h_no_pair z₂ hz₂.1 z₁ hz₁.1 hgt hz₂.2 hz₁.2).elim
  have hfin_left : {t ∈ Icc a T | u t = 0}.Finite := by
    rcases eq_or_lt_of_le haT with rfl | hlt
    · exact (Set.finite_singleton a).subset fun t ht ↦ by
        simp only [mem_ofPred_eq, mem_Icc] at ht; exact le_antisymm ht.1.2 ht.1.1
    · exact finite_zeros_on_Icc_of_isSturmLiouvilleSolOn (hq_cont.mono Icc_subset_Ici_self)
        (hu.mono Icc_subset_Ici_self) (exists_ne_zero_on_Icc_of_Ici hq_cont hu hne le_rfl hlt)
  exact (hfin_left.union hfin_right).subset fun t ht ↦
    (le_or_gt t T).imp (fun hle ↦ ⟨⟨ht.1, hle⟩, ht.2⟩) (fun hgt ↦ ⟨hgt.le, ht.2⟩)

private theorem not_isOscillatoryOn_Ici_of_finite_zeros_imp {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hfin : (∃ t ∈ Ici a, u t ≠ 0) → {t ∈ Ici a | u t = 0}.Finite) :
    ¬ IsOscillatoryOn u (Ici a) := by
  by_cases hne : ∃ t ∈ Ici a, u t ≠ 0
  · exact not_isOscillatoryOn_of_finite_zeros hu.continuousOn_left ordConnected_Ici (hfin hne)
  · push Not at hne; intro hosc; obtain ⟨t, _, hmem, hsign⟩ := (isOscillatoryOn_iff.1 hosc) 1
    simp [hne _ (hmem 0)] at hsign

private lemma continuousOn_intervalIntegral_hasDerivWithinAt {f : ℝ → ℝ} {T t : ℝ}
    (hf : ContinuousOn f (Ici T)) (ht : t ∈ Ici T) :
    HasDerivWithinAt (fun x ↦ ∫ s in T..x, f s) (f t) (Ici T) t := by
  rcases eq_or_lt_of_le (mem_Ici.1 ht) with hEq | hlt
  · rw [← hEq]
    exact intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl
      ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi T)
      ((hf T le_rfl).mono Ioi_subset_Ici_self)
  · exact (intervalIntegral.integral_hasDerivAt_right
      ((hf.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hlt.le)
      ((hf.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t hlt)
      ((hf t ht).continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt

/-- **Kneser non-oscillation at `∞` (uniform upper bound, finite-zero form).** Holds without
assuming `q ≥ 0`. -/
theorem finite_zeros_on_Ici_of_kneser_const {q u u₁ : ℝ → ℝ} {a c T : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hne : ∃ t ∈ Ici a, u t ≠ 0) (hc : c ≤ 1 / 4) (hT : a ≤ T)
    (hkneser : ∀ t ≥ T, t ^ 2 * q t ≤ c) :
    {t ∈ Ici a | u t = 0}.Finite := by
  set c₀ : ℝ := max c 0
  have hdisc : 0 ≤ 1 - 4 * c₀ := by linarith [max_le hc (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  set α : ℝ := (1 + Real.sqrt (1 - 4 * c₀)) / 2
  have hα_prod : α * (1 - α) = c₀ := by
    have hsq : Real.sqrt (1 - 4 * c₀) ^ 2 = 1 - 4 * c₀ := Real.sq_sqrt hdisc
    dsimp only [α]; linarith
  refine finite_zeros_on_Ici_of_pair_contr hT hq_cont hu hne
    fun z₁ hz₁ z₂ hz₂ hz₁₂ huz₁ huz₂ ↦ ?_
  have hsub_icc : Icc z₁ z₂ ⊆ Ici a := fun _ hs ↦ hT.trans (hz₁.trans hs.1)
  have hz₁_pos : 0 < z₁ := ha.trans_le (hT.trans hz₁)
  have hq₂_cont : ContinuousOn (fun t : ℝ ↦ α * (1 - α) / t ^ 2) (Icc z₁ z₂) :=
    continuousOn_const.div (continuousOn_pow 2) fun t ht ↦
      pow_ne_zero 2 (hz₁_pos.trans_le ht.1).ne'
  have hq_le : ∀ t ∈ Icc z₁ z₂, q t ≤ α * (1 - α) / t ^ 2 := fun t ht ↦ by
    rw [hα_prod, le_div_iff₀ (sq_pos_of_pos (hz₁_pos.trans_le ht.1))]
    linarith [hkneser t (hz₁.trans ht.1), le_max_left c 0]
  have hsp := sturm_picone_comparison hz₁₂ continuousOn_const (hq_cont.mono hsub_icc)
    continuousOn_const hq₂_cont (fun _ _ ↦ le_rfl) hq_le (hu.mono hsub_icc)
    (isSturmLiouvilleSolOn_rpow α (Icc z₁ z₂) fun _ ht ↦ hz₁_pos.trans_le ht.1) huz₁ huz₂
    (exists_ne_zero_on_Icc_of_Ici hq_cont hu hne (hT.trans hz₁) hz₁₂)
  rcases hsp with ⟨t, ht, hvt⟩ | ⟨hvz₁, _, _⟩
  · exact (Real.rpow_pos_of_pos (hz₁_pos.trans ht.1) _).ne' hvt
  · exact (Real.rpow_pos_of_pos hz₁_pos _).ne' hvz₁

/-- **Kneser non-oscillation at `∞` (uniform upper bound).** -/
theorem not_isOscillatoryOn_Ici_of_kneser_const {q u u₁ : ℝ → ℝ} {a c T : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hc : c ≤ 1 / 4) (hT : a ≤ T) (hkneser : ∀ t ≥ T, t ^ 2 * q t ≤ c) :
    ¬ IsOscillatoryOn u (Ici a) :=
  not_isOscillatoryOn_Ici_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ici_of_kneser_const ha hq_cont hu hne hc hT hkneser

/-- **Kneser non-oscillation at `∞` (`limsup < 1 / 4` over `EReal`, finite-zero form).** -/
theorem finite_zeros_on_Ici_of_kneser {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hkneser : Filter.limsup (fun t : ℝ ↦ ((t ^ 2 * q t : ℝ) : EReal)) atTop < (1 / 4 : EReal)) :
    {t ∈ Ici a | u t = 0}.Finite := by
  obtain ⟨c, hc_lt, hc_ev⟩ := exists_real_lt_of_limsup_lt_ereal (one_div_four_coe_ereal ▸ hkneser)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  exact finite_zeros_on_Ici_of_kneser_const ha hq_cont hu hne hc_lt.le (le_max_left a T₀)
    fun t ht ↦ hT₀ t ((le_max_right a T₀).trans ht)

/-- **Kneser non-oscillation at `∞` (`limsup < 1 / 4` over `EReal`).** -/
theorem not_isOscillatoryOn_Ici_of_kneser {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hkneser : Filter.limsup (fun t : ℝ ↦ ((t ^ 2 * q t : ℝ) : EReal)) atTop < (1 / 4 : EReal)) :
    ¬ IsOscillatoryOn u (Ici a) :=
  not_isOscillatoryOn_Ici_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ici_of_kneser ha hq_cont hu hne hkneser

/-- **Hille non-oscillation at `∞` (uniform `ℝ≥0∞` tail bound, finite-zero form).** -/
theorem finite_zeros_on_Ici_of_hille_const {q u u₁ : ℝ → ℝ} {a c T : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a))
    (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hne : ∃ t ∈ Ici a, u t ≠ 0) (hc : c < 1 / 4) (hT : a ≤ T)
    (hhille : ∀ t ≥ T,
      ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s) ≤ ENNReal.ofReal c) :
    {t ∈ Ici a | u t = 0}.Finite := by
  set c₀ : ℝ := max c 0
  have hc₀_nn : 0 ≤ c₀ := le_max_right c 0
  have hc₀_lt : c₀ < 1 / 4 := max_lt hc (by norm_num)
  have hT_pos : 0 < T := ha.trans_le hT
  have hq_cont_T : ContinuousOn q (Ici T) := hq_cont.mono (Ici_subset_Ici.2 hT)
  have hhille_Ioi : ∀ t ≥ T,
      ∫⁻ s in Ioi t, ENNReal.ofReal (q s) ≤ ENNReal.ofReal (c₀ / t) := fun t ht ↦ by
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hle : ENNReal.ofReal t * ∫⁻ s in Ioi t, ENNReal.ofReal (q s) ≤ ENNReal.ofReal c₀ :=
      (by gcongr; exact Ioi_subset_Ici_self :
        ENNReal.ofReal t * ∫⁻ s in Ioi t, ENNReal.ofReal (q s) ≤
          ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)).trans
        ((hhille t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left c 0)))
    rw [ENNReal.ofReal_div_of_pos ht_pos]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 ht_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 (by simpa only [mul_comm] using hle)
  have hq_int : ∀ t ≥ T, IntegrableOn q (Ioi t) := fun t ht ↦ by
    refine ⟨(hq_cont.mono (Ioi_subset_Ici (hT.trans ht))).aestronglyMeasurable
      measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      Real.eNorm_eq_ofReal (hq_nonneg s (hT.trans (ht.trans hs.le)))]
    exact (hhille_Ioi t ht).trans_lt ENNReal.ofReal_lt_top
  set Q : ℝ → ℝ := fun t ↦ ∫ s in Ioi t, q s
  have hQ_nn : ∀ t ∈ Ici T, 0 ≤ Q t := fun t ht ↦
    setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hq_nonneg s (hT.trans (ht.trans hs.le))
  have hQ_bd : ∀ t ∈ Ici T, t * Q t ≤ c₀ := fun t ht ↦ by
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hof : ENNReal.ofReal (Q t) ≤ ENNReal.ofReal (c₀ / t) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hq_int t ht) (ae_restrict_of_forall_mem
        measurableSet_Ioi fun s hs ↦ hq_nonneg s (hT.trans (ht.trans hs.le)))]
      exact hhille_Ioi t ht
    exact (le_div_iff₀' ht_pos).1
      ((ENNReal.ofReal_le_ofReal_iff (div_nonneg hc₀_nn ht_pos.le)).1 hof)
  have hQ_eq : ∀ t ∈ Ici T, Q t = Q T - ∫ s in T..t, q s := fun t ht ↦ by
    have hunion : Ioi T = Ioc T t ∪ Ioi t := by
      ext s; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun hTs ↦ (le_or_gt s t).imp (fun hst ↦ ⟨hTs, hst⟩) id,
        fun h ↦ h.elim (fun h ↦ h.1) (fun h ↦ lt_of_le_of_lt ht h)⟩
    have hsplit := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((hq_int T le_rfl).mono_set Ioc_subset_Ioi_self) (hq_int t ht)
    rw [← hunion] at hsplit
    rw [intervalIntegral.integral_of_le ht]
    dsimp only [Q]; linarith
  have hQ_deriv : ∀ t ∈ Ici T, HasDerivWithinAt Q (-q t) (Ici T) t := fun t ht ↦
    ((continuousOn_intervalIntegral_hasDerivWithinAt hq_cont_T ht).const_sub (Q T)).congr
      (fun s hs ↦ hQ_eq s hs) (hQ_eq t ht)
  set α : ℝ := 1 / 2 - c₀
  set W : ℝ → ℝ := fun t ↦ Q t + α / t
  have hW_deriv : ∀ t ∈ Ici T, HasDerivWithinAt W (-q t - α / t ^ 2) (Ici T) t := fun t ht ↦ by
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hinv_d : HasDerivWithinAt (fun s : ℝ ↦ α / s) (-(α / t ^ 2)) (Ici T) t := by
      simpa only [div_eq_mul_inv] using
        (((hasDerivAt_inv ht_pos.ne').const_mul α).hasDerivWithinAt).congr_deriv (by ring)
    exact ((hQ_deriv t ht).add hinv_d).congr_deriv (by ring)
  have hW_cont : ContinuousOn W (Ici T) := fun t ht ↦ (hW_deriv t ht).continuousWithinAt
  set y : ℝ → ℝ := fun t ↦ Real.exp (∫ s in T..t, W s)
  set y₁ : ℝ → ℝ := fun t ↦ W t * y t
  set q_y : ℝ → ℝ := fun t ↦ q t + α / t ^ 2 - W t ^ 2
  have hq_y_cont : ContinuousOn q_y (Ici T) :=
    (hq_cont_T.add (continuousOn_const.div (continuousOn_pow 2) fun t ht ↦
      pow_ne_zero 2 (hT_pos.trans_le ht).ne')).sub (hW_cont.pow 2)
  have hy_sol : IsSturmLiouvilleSolOn (fun _ ↦ 1) q_y y y₁ (Ici T) := by
    rw [isSturmLiouvilleSolOn_iff]; intro t ht
    have hy_deriv : HasDerivWithinAt y (y₁ t) (Ici T) t :=
      ((Real.hasDerivAt_exp _).comp_hasDerivWithinAt t
        (continuousOn_intervalIntegral_hasDerivWithinAt hW_cont ht)).congr_deriv
        (by dsimp only [y, y₁]; ring)
    exact ⟨zero_lt_one, by simpa only [div_one] using hy_deriv,
      (((hW_deriv t ht).mul hy_deriv)).congr_deriv (by dsimp only [q_y, y₁]; ring)⟩
  have hq_le : ∀ t ∈ Ici T, q t ≤ q_y t := fun t ht ↦ by
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hsum_nn : 0 ≤ t * Q t + α :=
      add_nonneg (mul_nonneg ht_pos.le (hQ_nn t ht)) (by dsimp only [α]; linarith)
    have hsq_le : (t * Q t + α) ^ 2 ≤ 1 / 4 := by
      have hsum_le : t * Q t + α ≤ 1 / 2 := by dsimp only [α]; linarith [hQ_bd t ht]
      nlinarith
    have hnum_nn : 0 ≤ α - (t * Q t + α) ^ 2 := by dsimp only [α] at hsq_le ⊢; linarith
    have heq : q_y t - q t = (α - (t * Q t + α) ^ 2) / t ^ 2 := by
      dsimp only [q_y, W]; field_simp [ht_pos.ne']; ring
    linarith [div_nonneg hnum_nn (sq_nonneg t)]
  refine finite_zeros_on_Ici_of_pair_contr hT hq_cont hu hne
    fun z₁ hz₁ z₂ hz₂ hz₁₂ huz₁ huz₂ ↦ ?_
  have hsub_T : Icc z₁ z₂ ⊆ Ici T := fun _ hs ↦ hz₁.trans hs.1
  rcases sturm_picone_comparison hz₁₂ continuousOn_const
    (hq_cont.mono (hsub_T.trans (Ici_subset_Ici.2 hT))) continuousOn_const
    (hq_y_cont.mono hsub_T) (fun _ _ ↦ le_rfl) (fun t ht ↦ hq_le t (hsub_T ht))
    (hu.mono (hsub_T.trans (Ici_subset_Ici.2 hT))) (hy_sol.mono hsub_T) huz₁ huz₂
    (exists_ne_zero_on_Icc_of_Ici hq_cont hu hne (hT.trans hz₁) hz₁₂) with
    ⟨t, _, hyt⟩ | ⟨hyz₁, _, _⟩ <;> exact (Real.exp_pos _).ne' (by assumption)

/-- **Hille non-oscillation at `∞` (uniform `ℝ≥0∞` tail bound).** -/
theorem not_isOscillatoryOn_Ici_of_hille_const {q u u₁ : ℝ → ℝ} {a c T : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a)) (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a)) (hc : c < 1 / 4) (hT : a ≤ T)
    (hhille : ∀ t ≥ T,
      ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s) ≤ ENNReal.ofReal c) :
    ¬ IsOscillatoryOn u (Ici a) :=
  not_isOscillatoryOn_Ici_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ici_of_hille_const ha hq_cont hq_nonneg hu hne hc hT hhille

/-- **Hille non-oscillation at `∞` (`limsup < 1 / 4` over `ℝ≥0∞`, finite-zero form).** -/
theorem finite_zeros_on_Ici_of_hille {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a)) (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a)) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hhille : Filter.limsup
      (fun t ↦ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) atTop < (1 / 4 : ℝ≥0∞)) :
    {t ∈ Ici a | u t = 0}.Finite := by
  obtain ⟨c, _, hc_lt, hc_ev⟩ :=
    exists_real_lt_of_limsup_lt_ennreal (one_div_four_ofReal.symm ▸ hhille)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  exact finite_zeros_on_Ici_of_hille_const ha hq_cont hq_nonneg hu hne hc_lt (le_max_left a T₀)
    fun t ht ↦ hT₀ t ((le_max_right a T₀).trans ht)

/-- **Hille non-oscillation at `∞` (`limsup < 1 / 4` over `ℝ≥0∞`).** -/
theorem not_isOscillatoryOn_Ici_of_hille {q u u₁ : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a)) (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hhille : Filter.limsup
      (fun t ↦ ENNReal.ofReal t * ∫⁻ s in Ici t, ENNReal.ofReal (q s)) atTop < (1 / 4 : ℝ≥0∞)) :
    ¬ IsOscillatoryOn u (Ici a) :=
  not_isOscillatoryOn_Ici_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ici_of_hille ha hq_cont hq_nonneg hu hne hhille

/-- **Hille non-oscillation at `∞` (`limsup < 1 / 4` of real improper integrals over `EReal`,
finite-zero form).** -/
theorem finite_zeros_on_Ici_of_hille_tendsto {q u u₁ I : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a)) (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a)) (hne : ∃ t ∈ Ici a, u t ≠ 0)
    (hI : ∀ t ≥ a, Tendsto (fun b ↦ ∫ s in t..b, q s) atTop (𝓝 (I t)))
    (hhille : Filter.limsup (fun t : ℝ ↦ ((t * I t : ℝ) : EReal)) atTop < (1 / 4 : EReal)) :
    {t ∈ Ici a | u t = 0}.Finite := by
  obtain ⟨c, hc_lt, hc_ev⟩ := exists_real_lt_of_limsup_lt_ereal (one_div_four_coe_ereal ▸ hhille)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hc_ev
  refine finite_zeros_on_Ici_of_hille_const ha hq_cont hq_nonneg hu hne hc_lt (le_max_left a T₀)
    fun t ht ↦ ?_
  have ht_a : a ≤ t := (le_max_left a T₀).trans ht
  have ht_pos : 0 < t := ha.trans_le ht_a
  have hnorm_lim : Tendsto (fun b : ℝ ↦ ∫ s in t..b, ‖q s‖) atTop (𝓝 (I t)) := by
    refine (hI t ht_a).congr' ?_
    filter_upwards [eventually_ge_atTop t] with b hb
    rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      (Real.norm_of_nonneg (hq_nonneg s (ht_a.trans hs.1.le))).symm
  have hq_int : IntegrableOn q (Ioi t) := integrableOn_Ioi_of_intervalIntegral_norm_tendsto
    (I t) t (fun b ↦ by
      rcases le_total t b with htb | hbt
      · exact ((hq_cont.mono fun _ (hs : _ ∈ Icc t b) ↦ ht_a.trans hs.1).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      · simp [Ioc_eq_empty_of_le hbt])
    tendsto_id hnorm_lim
  have hI_eq : ∫ s in Ioi t, q s = I t :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi t hq_int tendsto_id) (hI t ht_a)
  have hlint : ∫⁻ s in Ici t, ENNReal.ofReal (q s) = ENNReal.ofReal (I t) := by
    rw [lintegral_Ici_eq_lintegral_Ioi, ← hI_eq]
    exact (ofReal_integral_eq_lintegral_ofReal hq_int (ae_restrict_of_forall_mem
      measurableSet_Ioi fun s hs ↦ hq_nonneg s (ht_a.trans hs.le))).symm
  rw [hlint, ← ENNReal.ofReal_mul ht_pos.le]
  exact ENNReal.ofReal_le_ofReal (hT₀ t ((le_max_right a T₀).trans ht))

/-- **Hille non-oscillation at `∞` (`limsup < 1 / 4` of real improper integrals over `EReal`).** -/
theorem not_isOscillatoryOn_Ici_of_hille_tendsto {q u u₁ I : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (hq_cont : ContinuousOn q (Ici a)) (hq_nonneg : ∀ t ∈ Ici a, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ici a))
    (hI : ∀ t ≥ a, Tendsto (fun b ↦ ∫ s in t..b, q s) atTop (𝓝 (I t)))
    (hhille : Filter.limsup (fun t : ℝ ↦ ((t * I t : ℝ) : EReal)) atTop < (1 / 4 : EReal)) :
    ¬ IsOscillatoryOn u (Ici a) :=
  not_isOscillatoryOn_Ici_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ici_of_hille_tendsto ha hq_cont hq_nonneg hu hne hI hhille

end NonOscillationInfinity

/-! ### 5. Non-Oscillation Near `0+` -/

section NonOscillationZero

private theorem not_isOscillatoryOn_Ioc_of_finite_zeros_imp {q u u₁ : ℝ → ℝ} {b : ℝ}
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b))
    (hfin : (∃ t ∈ Ioc 0 b, u t ≠ 0) → {t ∈ Ioc 0 b | u t = 0}.Finite) :
    ¬ IsOscillatoryOn u (Ioc 0 b) := by
  by_cases hne : ∃ t ∈ Ioc 0 b, u t ≠ 0
  · exact not_isOscillatoryOn_of_finite_zeros hu.continuousOn_left ordConnected_Ioc (hfin hne)
  · push Not at hne; intro hosc; obtain ⟨t, _, hmem, hsign⟩ := (isOscillatoryOn_iff.1 hosc) 1
    simp [hne _ (hmem 0)] at hsign

/-- **Nonvanishing on `(0, a)` for nonpositive potentials with `u(0+) = 0`.** -/
theorem no_zero_of_q_nonpos_of_tendsto_zero {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hq_cont : ContinuousOn q (Ioo 0 a)) (hq_nonpos : ∀ t ∈ Ioo 0 a, q t ≤ 0)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioo 0 a))
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 0)) (hne : ∃ t ∈ Ioo 0 a, u t ≠ 0) :
    ∀ t ∈ Ioo 0 a, u t ≠ 0 := by
  have hwlog : ∀ (v v₁ : ℝ → ℝ), IsSturmLiouvilleSolOn (fun _ ↦ 1) q v v₁ (Ioo 0 a) →
      Tendsto v (𝓝[>] 0) (𝓝 0) → ∀ z ∈ Ioo 0 a, v z = 0 → ∀ r ∈ Ioo 0 z, v r ≤ 0 := by
    intro v v₁ hv hvlim z hz hvz r hr
    by_contra hpos; push Not at hpos
    let g : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else v t
    have hg_ioc : ContinuousOn g (Ioc 0 z) :=
      (hv.continuousOn_left.mono fun _ (ht : _ ∈ Ioc 0 z) ↦ ⟨ht.1, ht.2.trans_lt hz.2⟩).congr
        fun _ (ht : _ ∈ Ioc 0 z) ↦ by dsimp [g]; split_ifs with h <;> [linarith [ht.1]; rfl]
    have hg_cont : ContinuousOn g (Icc 0 z) := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · have h0 : g 0 = 0 := by dsimp [g]; split_ifs <;> linarith
        have hgt : Tendsto g (𝓝[Ioc 0 z] 0) (𝓝 0) :=
          (hvlim.mono_left (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioc 0 z) ↦ ht.1)).congr'
            (eventually_nhdsWithin_of_forall fun _ ht ↦ by
              dsimp [g]; split_ifs with h <;> [linarith [ht.1]; rfl])
        have hsing : Tendsto g (𝓝[({0} : Set ℝ)] 0) (𝓝 0) := by
          rw [nhdsWithin_singleton, tendsto_pure_left]; intro _ hs
          simpa [h0] using mem_of_mem_nhds hs
        have hunion : Icc (0 : ℝ) z = {0} ∪ Ioc 0 z := by
          ext t; simp only [mem_Icc, mem_union, mem_singleton_iff, mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm)
              fun h ↦ Or.inr ⟨h, h2⟩,
            fun h ↦ h.elim (fun h0 ↦ ⟨h0 ▸ le_rfl, h0 ▸ hz.1.le⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
        rw [ContinuousWithinAt, h0, hunion, nhdsWithin_union]
        exact hsing.sup hgt
      · exact (hg_ioc x ⟨hx_pos, hx.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.2
          ⟨Ioi (0 : ℝ), isOpen_Ioi, hx_pos,
            fun _ ⟨(h1 : _ ∈ Ioi (0 : ℝ)), (h2 : _ ∈ Icc 0 z)⟩ ↦ ⟨h1, h2.2⟩⟩)
    obtain ⟨m, hm_icc, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.2 hz.1.le⟩ hg_cont
    have hm_pos_val : 0 < g m := by
      have hrm : g r ≤ g m := hm_max ⟨hr.1.le, hr.2.le⟩
      have hgr : g r = v r := by dsimp [g]; split_ifs <;> linarith [hr.1]
      linarith
    have hm_ne_0 : m ≠ 0 := fun hm0 ↦ by
      have hg0 : g 0 = 0 := by dsimp [g]; split_ifs <;> linarith
      rw [hm0, hg0] at hm_pos_val; exact lt_irrefl 0 hm_pos_val
    have hm_ne_z : m ≠ z := fun hmz ↦ by
      have hgz : g z = v z := by dsimp [g]; split_ifs <;> linarith [hz.1]
      rw [hmz, hgz, hvz] at hm_pos_val; exact lt_irrefl 0 hm_pos_val
    have hm_ioo : m ∈ Ioo 0 z :=
      ⟨lt_of_le_of_ne hm_icc.1 hm_ne_0.symm, lt_of_le_of_ne hm_icc.2 hm_ne_z⟩
    have hm_val_pos : 0 < v m := by
      have hgm' : g m = v m := by dsimp [g]; split_ifs <;> linarith [hm_ioo.1]
      linarith
    have hloc : IsLocalMax v m := Filter.eventually_of_mem (Ioo_mem_nhds hm_ioo.1 hm_ioo.2)
      fun t ht ↦ by
        have hgm : g t ≤ g m := hm_max ⟨ht.1.le, ht.2.le⟩
        have hgt : g t = v t := by dsimp [g]; split_ifs <;> linarith [ht.1]
        have hgm' : g m = v m := by dsimp [g]; split_ifs <;> linarith [hm_ioo.1]
        linarith
    have hv₁m : v₁ m = 0 := hloc.hasDerivAt_eq_zero <| by
      simpa only [div_one] using
        (hv.hasDerivWithinAt_left ⟨hm_ioo.1, hm_ioo.2.trans hz.2⟩).hasDerivAt
          (isOpen_Ioo.mem_nhds ⟨hm_ioo.1, hm_ioo.2.trans hz.2⟩)
    set K : Set ℝ := {s ∈ Icc m z | v s = 0}
    set z₁ : ℝ := sInf K
    have hz₁_K : z₁ ∈ K := ((hv.continuousOn_left.mono fun _ (hs : _ ∈ Icc m z) ↦
      ⟨hm_ioo.1.trans_le hs.1, hs.2.trans_lt hz.2⟩).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton).csInf_mem ⟨z, right_mem_Icc.2 hm_ioo.2.le, hvz⟩
      ⟨m, fun _ hs ↦ hs.1.1⟩
    have hmz₁ : m < z₁ := lt_of_le_of_ne hz₁_K.1.1 fun hEq ↦ hm_val_pos.ne' (hEq ▸ hz₁_K.2)
    have hv_nn : ∀ s ∈ Icc m z₁, 0 ≤ v s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact hz₁_K.2.ge
      · by_contra hneg; push Not at hneg
        have hms : m < s := lt_of_le_of_ne hs.1 fun hEq ↦ hm_val_pos.not_gt (hEq ▸ hneg)
        have hsub : Icc m s ⊆ Ioo 0 a := fun _ (ht : _ ∈ Icc m s) ↦
          ⟨hm_ioo.1.trans_le ht.1, ht.2.trans_lt (hlt.trans (hz₁_K.1.2.trans_lt hz.2))⟩
        obtain ⟨r₀, hr₀_icc, hr₀_zero⟩ := intermediate_value_Icc' hms.le
          (hv.continuousOn_left.mono hsub) ⟨hneg.le, hm_val_pos.le⟩
        exact (notMem_of_lt_csInf (hr₀_icc.2.trans_lt hlt) ⟨m, fun _ h ↦ h.1.1⟩)
          ⟨⟨hr₀_icc.1, hr₀_icc.2.trans (hlt.le.trans hz₁_K.1.2)⟩, hr₀_zero⟩
    have hv_sub : Icc m z₁ ⊆ Ioo 0 a := fun _ hs ↦
      ⟨hm_ioo.1.trans_le hs.1, (hs.2.trans hz₁_K.1.2).trans_lt hz.2⟩
    have hv₁_mono : MonotoneOn v₁ (Icc m z₁) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc m z₁)
        (fun s hs ↦ (hv.hasDerivWithinAt_right (hv_sub hs)).continuousWithinAt.mono hv_sub)
        (fun s hs ↦ (hv.hasDerivWithinAt_right (hv_sub (interior_subset hs))).mono
          (interior_subset.trans hv_sub))
        (fun s hs ↦ neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg
          (hq_nonpos s (hv_sub (interior_subset hs))) (hv_nn s (interior_subset hs))))
    have hv_mono : MonotoneOn v (Icc m z₁) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc m z₁)
        (fun s hs ↦ (hv.hasDerivWithinAt_left (hv_sub hs)).continuousWithinAt.mono hv_sub)
        (fun s hs ↦ by
          simpa only [div_one] using (hv.hasDerivWithinAt_left (hv_sub (interior_subset hs))).mono
            (interior_subset.trans hv_sub))
        (fun s hs ↦ hv₁m ▸ hv₁_mono (left_mem_Icc.2 hmz₁.le)
          (interior_subset hs) (interior_subset hs).1)
    have hcontr : v m ≤ v z₁ := hv_mono (left_mem_Icc.2 hmz₁.le) (right_mem_Icc.2 hmz₁.le) hmz₁.le
    rw [hz₁_K.2] at hcontr; linarith
  intro z hz huz
  have hzero_left : ∀ r ∈ Ioo 0 z, u r = 0 := fun r hr ↦
    le_antisymm (hwlog u u₁ hu hlim z hz huz r hr)
      (neg_nonpos.1 (hwlog (-u) (-u₁) hu.neg
        (by simpa only [Pi.neg_def, neg_zero] using hlim.neg) z hz (by simp [huz]) r hr))
  have ⟨huz', hu₁z⟩ := eq_zero_and_quasiDeriv_eq_zero_of_nhdsWithin hu hz
    (show Ioc 0 z ⊆ Ioo 0 a from fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hz.2⟩)
    ((mem_closure_iff_nhdsWithin_neBot.1
      (by rw [closure_Ioo hz.1.ne]; exact right_mem_Icc.2 hz.1.le)).mono
        (nhdsWithin_mono z fun _ (ht : _ ∈ Ioo 0 z) ↦ ⟨⟨ht.1, ht.2.le⟩, ht.2.ne⟩))
    fun r (hr : r ∈ Ioc 0 z) ↦
      (eq_or_lt_of_le hr.2).elim (· ▸ huz) (fun hlt ↦ hzero_left r ⟨hr.1, hlt⟩)
  obtain ⟨t₀, ht₀, hut₀⟩ := hne
  have hsub : Icc (min z t₀) (max z t₀) ⊆ Ioo 0 a := fun _ hs ↦
    ⟨(lt_min hz.1 ht₀.1).trans_le hs.1, hs.2.trans_lt (max_lt hz.2 ht₀.2)⟩
  exact hut₀ (eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const (hq_cont.mono hsub)
    (hu.mono hsub) (mem_Icc.2 ⟨min_le_left _ _, le_max_left _ _⟩) huz' hu₁z t₀
    ⟨min_le_right _ _, le_max_right _ _⟩).1

/-- **Nonvanishing on `(0, a)` for strictly negative potentials with `u(0+) = 0`.** -/
theorem no_zero_of_q_neg_of_tendsto_zero {q u u₁ : ℝ → ℝ} {a : ℝ}
    (hq_cont : ContinuousOn q (Ioo 0 a)) (hq_neg : ∀ t ∈ Ioo 0 a, q t < 0)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioo 0 a))
    (hlim : Tendsto u (𝓝[>] 0) (𝓝 0)) (hne : ∃ t ∈ Ioo 0 a, u t ≠ 0) :
    ∀ t ∈ Ioo 0 a, u t ≠ 0 :=
  no_zero_of_q_nonpos_of_tendsto_zero hq_cont (fun t ht ↦ (hq_neg t ht).le) hu hlim hne

/-- **Finite-zero non-oscillation on `(0, b]` for potentials bounded above.** -/
theorem finite_zeros_on_Ioc_of_bddAbove {q u u₁ : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hq_cont : ContinuousOn q (Ioc 0 b))
    (hq_bdd : ∃ M : ℝ, ∀ t ∈ Ioc 0 b, q t ≤ M)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b))
    (hne : ∃ t ∈ Ioc 0 b, u t ≠ 0) :
    {t ∈ Ioc 0 b | u t = 0}.Finite := by
  obtain ⟨M, hM⟩ := hq_bdd
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le (le_max_right M 1)
  set ω : ℝ := Real.sqrt M₀
  have hω_pos : 0 < ω := Real.sqrt_pos.2 hM₀_pos
  have hω_sq : ω ^ 2 = M₀ := Real.sq_sqrt hM₀_pos.le
  set δ : ℝ := min b (Real.pi / ω)
  refine finite_zeros_on_Ioc_of_pair_contr (lt_min hb (div_pos Real.pi_pos hω_pos))
    (min_le_left _ _) hq_cont hu hne fun z₁ hz₁ z₂ hz₂ hz₁₂ huz₁ huz₂ ↦ ?_
  have hsub_icc : Icc z₁ z₂ ⊆ Ioc 0 b := fun _ hs ↦
    ⟨hz₁.1.trans_le hs.1, hs.2.trans (hz₂.2.trans (min_le_left _ _))⟩
  let v : ℝ → ℝ := fun t ↦ Real.sin (ω * (t - z₁))
  let v₁ : ℝ → ℝ := fun t ↦ ω * Real.cos (ω * (t - z₁))
  have hv_sol : IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ M₀) v v₁ (Icc z₁ z₂) := by
    rw [isSturmLiouvilleSolOn_iff]; intro t _
    have hlin : HasDerivAt (fun s ↦ ω * (s - z₁)) ω t := by
      simpa using ((hasDerivAt_id t).sub_const z₁).const_mul ω
    refine ⟨zero_lt_one, ?_, ?_⟩
    · rw [div_one]; exact (hlin.sin.congr_deriv (by dsimp [v₁]; ring)).hasDerivWithinAt
    · exact ((hlin.cos.const_mul ω).congr_deriv (by dsimp [v]; rw [← hω_sq]; ring)).hasDerivWithinAt
  have hsp := sturm_picone_comparison hz₁₂ continuousOn_const (hq_cont.mono hsub_icc)
    continuousOn_const continuousOn_const (fun _ _ ↦ le_rfl)
    (fun t ht ↦ (hM t (hsub_icc ht)).trans (le_max_left M 1))
    (hu.mono hsub_icc) hv_sol huz₁ huz₂
    (exists_ne_zero_on_Icc_of_Ioc hq_cont hu hne hz₁.1 hz₁₂ (hz₂.2.trans (min_le_left _ _)))
  have hlt_pi : ω * (z₂ - z₁) < Real.pi :=
    (lt_div_iff₀' hω_pos).1 (by linarith [hz₁.1, hz₂.2, min_le_right b (Real.pi / ω)])
  rcases hsp with ⟨t, ht, hvt⟩ | ⟨_, hvz₂, _⟩
  · exact (Real.sin_pos_of_mem_Ioo ⟨mul_pos hω_pos (sub_pos.2 ht.1),
      (mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 z₁) hω_pos).trans hlt_pi⟩).ne' hvt
  · exact (Real.sin_pos_of_mem_Ioo ⟨mul_pos hω_pos (sub_pos.2 hz₁₂), hlt_pi⟩).ne' hvz₂

/-- Non-oscillation on `(0, b]` for potentials bounded above. -/
theorem not_isOscillatoryOn_Ioc_of_bddAbove {q u u₁ : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hq_cont : ContinuousOn q (Ioc 0 b))
    (hq_bdd : ∃ M : ℝ, ∀ t ∈ Ioc 0 b, q t ≤ M)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b)) :
    ¬ IsOscillatoryOn u (Ioc 0 b) :=
  not_isOscillatoryOn_Ioc_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ioc_of_bddAbove hb hq_cont hq_bdd hu hne

/-- **Kneser non-oscillation near `0+` (finite-zero form).** -/
theorem finite_zeros_on_Ioc_of_kneser_zero {q u u₁ : ℝ → ℝ} {b δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ b) (hq_cont : ContinuousOn q (Ioc 0 b))
    (hkneser : ∀ t ∈ Ioo 0 δ, t ^ 2 * q t ≤ 1 / 4)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b))
    (hne : ∃ t ∈ Ioc 0 b, u t ≠ 0) :
    {t ∈ Ioc 0 b | u t = 0}.Finite := by
  set δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := by dsimp only [δ']; linarith
  have hδ'_le : δ' ≤ b := (show δ' ≤ δ by dsimp only [δ']; linarith).trans hδ_le
  refine finite_zeros_on_Ioc_of_pair_contr hδ'_pos hδ'_le hq_cont hu hne
    fun z₁ hz₁ z₂ hz₂ hz₁₂ huz₁ huz₂ ↦ ?_
  have hsub_icc : Icc z₁ z₂ ⊆ Ioc 0 b := fun _ hs ↦
    ⟨hz₁.1.trans_le hs.1, hs.2.trans (hz₂.2.trans hδ'_le)⟩
  have hq₂_cont : ContinuousOn (fun t : ℝ ↦ 1 / (4 * t ^ 2)) (Icc z₁ z₂) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) fun t ht ↦
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (hz₁.1.trans_le ht.1).ne')
  have hq_le : ∀ t ∈ Icc z₁ z₂, q t ≤ 1 / (4 * t ^ 2) := fun t ht ↦ by
    have ht_pos : 0 < t := hz₁.1.trans_le ht.1
    rw [le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos ht_pos))]
    nlinarith [hkneser t ⟨ht_pos, ht.2.trans_lt (hz₂.2.trans_lt (by dsimp only [δ']; linarith))⟩]
  have hsp := sturm_picone_comparison hz₁₂ continuousOn_const (hq_cont.mono hsub_icc)
    continuousOn_const hq₂_cont (fun _ _ ↦ le_rfl) hq_le (hu.mono hsub_icc)
    (isSturmLiouvilleSolOn_sqrt (Icc z₁ z₂) fun _ ht ↦ hz₁.1.trans_le ht.1) huz₁ huz₂
    (exists_ne_zero_on_Icc_of_Ioc hq_cont hu hne hz₁.1 hz₁₂ (hz₂.2.trans hδ'_le))
  rcases hsp with ⟨t, ht, hvt⟩ | ⟨hvz₁, _, _⟩
  · exact (Real.rpow_pos_of_pos (hz₁.1.trans ht.1) _).ne' hvt
  · exact (Real.rpow_pos_of_pos hz₁.1 _).ne' hvz₁

/-- **Kneser non-oscillation near `0+`.** -/
theorem not_isOscillatoryOn_Ioc_of_kneser_zero {q u u₁ : ℝ → ℝ} {b : ℝ}
    (hq_cont : ContinuousOn q (Ioc 0 b))
    (hkneser : ∃ c < (1 / 4 : ℝ), ∃ δ > 0, δ ≤ b ∧ ∀ t ∈ Ioo 0 δ, t ^ 2 * q t ≤ c)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b)) :
    ¬ IsOscillatoryOn u (Ioc 0 b) := by
  obtain ⟨c, hc, δ, hδ_pos, hδ_le, hq_le⟩ := hkneser
  exact not_isOscillatoryOn_Ioc_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ioc_of_kneser_zero hδ_pos hδ_le hq_cont
      (fun t ht ↦ (hq_le t ht).trans hc.le) hu hne

/-- **Kneser non-oscillation near `0+` (`limsup < 1 / 4` over `EReal`, finite-zero form).** -/
theorem finite_zeros_on_Ioc_of_kneser_zero_limsup {q u u₁ : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hq_cont : ContinuousOn q (Ioc 0 b))
    (hkneser : Filter.limsup (fun t : ℝ ↦ ((t ^ 2 * q t : ℝ) : EReal)) (𝓝[>] 0) <
      (1 / 4 : EReal))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b))
    (hne : ∃ t ∈ Ioc 0 b, u t ≠ 0) :
    {t ∈ Ioc 0 b | u t = 0}.Finite := by
  obtain ⟨c, hc_lt, hc_ev⟩ := exists_real_lt_of_limsup_lt_ereal (one_div_four_coe_ereal ▸ hkneser)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hc_ev
  exact finite_zeros_on_Ioc_of_kneser_zero (lt_min hb hδ₀_pos) (min_le_left _ _) hq_cont
    (fun t ht ↦ (hδ₀_sub ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩).trans hc_lt.le) hu hne

/-- **Kneser non-oscillation near `0+` (`limsup < 1 / 4` over `EReal`).** -/
theorem not_isOscillatoryOn_Ioc_of_kneser_zero_limsup {q u u₁ : ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hq_cont : ContinuousOn q (Ioc 0 b))
    (hkneser : Filter.limsup (fun t : ℝ ↦ ((t ^ 2 * q t : ℝ) : EReal)) (𝓝[>] 0) <
      (1 / 4 : EReal))
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b)) :
    ¬ IsOscillatoryOn u (Ioc 0 b) :=
  not_isOscillatoryOn_Ioc_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ioc_of_kneser_zero_limsup hb hq_cont hkneser hu hne

/-- **Hille `(B2)` non-oscillation near `0+` (uniform tail bound, finite-zero form).** -/
theorem finite_zeros_on_Ioc_of_hille_zero_const {q u u₁ : ℝ → ℝ} {b c δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ b)
    (hq_cont : ContinuousOn q (Ioc 0 b)) (hq_nonneg : ∀ t ∈ Ioo 0 δ, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b))
    (hne : ∃ t ∈ Ioc 0 b, u t ≠ 0) (hc : c < 1 / 4)
    (hhille : ∀ t ∈ Ioo 0 δ,
      ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2 * q s) ≤ ENNReal.ofReal c) :
    {t ∈ Ioc 0 b | u t = 0}.Finite := by
  set δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hδ'_lt : δ' < δ := half_lt_self hδ_pos
  have hδ'_lt_b : δ' < b := hδ'_lt.trans_le hδ_le
  set a : ℝ := δ'⁻¹
  have ha_pos : 0 < a := inv_pos.2 hδ'_pos
  have hmap : MapsTo (·⁻¹) (Ici a) (Ioc 0 b) := fun r hr ↦
    ⟨inv_pos.2 (ha_pos.trans_le hr), (inv_le_of_inv_le₀ hδ'_pos hr).trans hδ'_lt_b.le⟩
  have hmap_ioo : ∀ r ∈ Ici a, r⁻¹ ∈ Ioo 0 δ := fun r hr ↦
    ⟨inv_pos.2 (ha_pos.trans_le hr), (inv_le_of_inv_le₀ hδ'_pos hr).trans_lt hδ'_lt⟩
  let q_tilde : ℝ → ℝ := fun r ↦ q (1 / r) / r ^ 4
  let v : ℝ → ℝ := fun r ↦ r * u (1 / r)
  let v₁ : ℝ → ℝ := fun r ↦ u (1 / r) - (1 / r) * u₁ (1 / r)
  have hq_tilde_cont : ContinuousOn q_tilde (Ici a) := by
    have hinv_cont : ContinuousOn (fun r : ℝ ↦ 1 / r) (Ici a) :=
      continuousOn_const.div continuousOn_id fun r hr ↦ (ha_pos.trans_le hr).ne'
    exact (hq_cont.comp hinv_cont fun r hr ↦ by simpa only [one_div] using hmap hr).div
      (continuousOn_pow 4) fun r hr ↦ pow_ne_zero 4 (ha_pos.trans_le hr).ne'
  have hq_tilde_nn : ∀ r ∈ Ici a, 0 ≤ q_tilde r := fun r hr ↦
    div_nonneg (hq_nonneg _ (by simpa only [one_div] using hmap_ioo r hr))
      (pow_nonneg (ha_pos.trans_le hr).le 4)
  obtain ⟨t_ne, ht_ne, hut_ne⟩ := exists_ne_zero_on_Icc_of_Ioc hq_cont hu hne
    (half_pos hδ'_pos) (half_lt_self hδ'_pos) hδ'_lt_b.le
  have hv_ne : ∃ r ∈ Ici a, v r ≠ 0 := by
    have ht_pos : 0 < t_ne := (half_pos hδ'_pos).trans_le ht_ne.1
    refine ⟨t_ne⁻¹, inv_anti₀ ht_pos ht_ne.2, ?_⟩
    dsimp only [v]; rw [one_div, inv_inv]; exact mul_ne_zero (inv_ne_zero ht_pos.ne') hut_ne
  have hhille_tilde : ∀ r ≥ a,
      ENNReal.ofReal r * ∫⁻ u in Ici r, ENNReal.ofReal (q_tilde u) ≤ ENNReal.ofReal c := by
    intro r hr
    set t : ℝ := r⁻¹
    have hr_pos : 0 < r := ha_pos.trans_le hr
    have ht_pos : 0 < t := inv_pos.2 hr_pos
    have himg : (fun s : ℝ ↦ s⁻¹) '' Ioo 0 t = Ioi r := by
      ext y; simp only [mem_image, mem_Ioo, mem_Ioi]
      constructor
      · rintro ⟨s, ⟨hs0, hst⟩, rfl⟩; exact (lt_inv_comm₀ hr_pos hs0).2 hst
      · intro hry
        have hy_pos : 0 < y := hr_pos.trans hry
        exact ⟨y⁻¹, ⟨inv_pos.2 hy_pos, (inv_lt_inv₀ hy_pos hr_pos).2 hry⟩, inv_inv y⟩
    have hsub_lint : ∫⁻ u in Ici r, ENNReal.ofReal (q_tilde u) =
        ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2 * q s) := by
      rw [lintegral_Ici_eq_lintegral_Ioi, ← himg,
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
          (fun s hs ↦ (hasDerivAt_inv hs.1.ne').hasDerivWithinAt) inv_injective.injOn]
      refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [abs_neg, abs_of_nonneg (inv_nonneg.2 (sq_nonneg s)),
        ← ENNReal.ofReal_mul (inv_nonneg.2 (sq_nonneg s))]
      congr 1; dsimp only [q_tilde]; rw [one_div, inv_inv]; field_simp [hs.1.ne']
    rw [hsub_lint, show r = t⁻¹ from (inv_inv r).symm]
    exact hhille t (hmap_ioo r hr)
  have hv_fin : {r ∈ Ici a | v r = 0}.Finite := finite_zeros_on_Ici_of_hille_const ha_pos
    hq_tilde_cont hq_tilde_nn (isSturmLiouvilleSolOn_kelvinInversion
      (fun _ hr ↦ ha_pos.trans_le hr) hmap hu) hv_ne hc le_rfl hhille_tilde
  have hfin_left : {t ∈ Ioc 0 δ' | u t = 0}.Finite := by
    refine (hv_fin.image (·⁻¹)).subset fun t ht ↦ ⟨t⁻¹, ⟨?_, ?_⟩, inv_inv t⟩
    · exact inv_anti₀ ht.1.1 ht.1.2
    · dsimp only [v]; rw [one_div, inv_inv, ht.2, mul_zero]
  have hfin_right : {t ∈ Icc δ' b | u t = 0}.Finite := by
    have hsub : Icc δ' b ⊆ Ioc 0 b := fun _ hs ↦ ⟨hδ'_pos.trans_le hs.1, hs.2⟩
    exact finite_zeros_on_Icc_of_isSturmLiouvilleSolOn (hq_cont.mono hsub) (hu.mono hsub)
      (exists_ne_zero_on_Icc_of_Ioc hq_cont hu hne hδ'_pos hδ'_lt_b le_rfl)
  exact (hfin_left.union hfin_right).subset fun t ht ↦
    (le_or_gt t δ').imp (fun hle ↦ ⟨⟨ht.1.1, hle⟩, ht.2⟩) (fun hgt ↦ ⟨⟨hgt.le, ht.1.2⟩, ht.2⟩)

/-- **Hille `(B2)` non-oscillation near `0+` (uniform tail bound).** -/
theorem not_isOscillatoryOn_Ioc_of_hille_zero_const {q u u₁ : ℝ → ℝ} {b c δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ b)
    (hq_cont : ContinuousOn q (Ioc 0 b)) (hq_nonneg : ∀ t ∈ Ioo 0 δ, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b)) (hc : c < 1 / 4)
    (hhille : ∀ t ∈ Ioo 0 δ,
      ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2 * q s) ≤ ENNReal.ofReal c) :
    ¬ IsOscillatoryOn u (Ioc 0 b) :=
  not_isOscillatoryOn_Ioc_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ioc_of_hille_zero_const hδ_pos hδ_le hq_cont hq_nonneg hu hne hc hhille

/-- **Hille `(B2)` non-oscillation near `0+` (`limsup < 1 / 4` over `ℝ≥0∞`, finite-zero form).** -/
theorem finite_zeros_on_Ioc_of_hille_zero {q u u₁ : ℝ → ℝ} {b δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ b)
    (hq_cont : ContinuousOn q (Ioc 0 b)) (hq_nonneg : ∀ t ∈ Ioo 0 δ, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b)) (hne : ∃ t ∈ Ioc 0 b, u t ≠ 0)
    (hhille : Filter.limsup
      (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2 * q s))
      (𝓝[>] 0) < (1 / 4 : ℝ≥0∞)) :
    {t ∈ Ioc 0 b | u t = 0}.Finite := by
  obtain ⟨c, _, hc_lt, hc_ev⟩ :=
    exists_real_lt_of_limsup_lt_ennreal (one_div_four_ofReal.symm ▸ hhille)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hc_ev
  refine finite_zeros_on_Ioc_of_hille_zero_const (lt_min hδ_pos hδ₀_pos)
    ((min_le_left _ _).trans hδ_le) hq_cont
    (fun t ht ↦ hq_nonneg t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩) hu hne hc_lt
    fun t ht ↦ hδ₀_sub ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩

/-- **Hille `(B2)` non-oscillation near `0+` (`limsup < 1 / 4` over `ℝ≥0∞`).** -/
theorem not_isOscillatoryOn_Ioc_of_hille_zero {q u u₁ : ℝ → ℝ} {b δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ b)
    (hq_cont : ContinuousOn q (Ioc 0 b)) (hq_nonneg : ∀ t ∈ Ioo 0 δ, 0 ≤ q t)
    (hu : IsSturmLiouvilleSolOn (fun _ ↦ 1) q u u₁ (Ioc 0 b))
    (hhille : Filter.limsup
      (fun t : ℝ ↦ ENNReal.ofReal t⁻¹ * ∫⁻ s in Ioo 0 t, ENNReal.ofReal (s ^ 2 * q s))
      (𝓝[>] 0) < (1 / 4 : ℝ≥0∞)) :
    ¬ IsOscillatoryOn u (Ioc 0 b) :=
  not_isOscillatoryOn_Ioc_of_finite_zeros_imp hu fun hne ↦
    finite_zeros_on_Ioc_of_hille_zero hδ_pos hδ_le hq_cont hq_nonneg hu hne hhille

end NonOscillationZero

end ODE

end
