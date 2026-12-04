module

public import PaperLib.Analysis.PDE.StefanProblem.Defs

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Moving-Boundary Interior Truncation and Integral Differentiation for Stefan Domains

Shared moving-domain compactness, slice-integral continuity, jump-propagation constancy, and
interior spatial-margin truncation ($\delta \to 0^+$) lemmas for $L^1$ flux and $L^2$ energy
balances on classical liquid and solid Stefan phases under standard Lean axioms.

## Main declarations

`StefanProblem.continuousOn_liquid_integral_Icc`, `StefanProblem.continuousOn_liquid_integral_Ici`,
`StefanProblem.continuousOn_solid_integral_Icc`, `StefanProblem.continuousOn_solid_integral_Ici`,
`StefanProblem.eq_const_on_Ici_of_eq_on_jumpFree_Icc`,
`StefanProblem.hasDerivAt_of_integral_sub_on_Icc`,
`StefanProblem.moving_liquid_l1_and_l2_sub`, `StefanProblem.liquid_temp_sub_melting_l1`,
`StefanProblem.solid_submelting_l1_and_l2_sub`.
-/

public section

open MeasureTheory Set Filter Topology intervalIntegral

namespace StefanProblem

section InteriorTruncation

private lemma isCompact_liquidTrapezoid {t₁ t₂ : ℝ} {s : ℝ → ℝ} (ht₁₂ : t₁ ≤ t₂)
    (hs_cont : ContinuousOn s (Icc t₁ t₂)) :
    IsCompact {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)} := by
  obtain ⟨tM, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁₂) hs_cont
  let g : ℝ → ℝ := fun t ↦ s (max t₁ (min t₂ t))
  have hg_cont : Continuous g :=
    hs_cont.comp_continuous (by fun_prop) fun _ ↦ ⟨le_max_left _ _, max_le ht₁₂ (min_le_left _ _)⟩
  have heq : {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)} =
      (Icc 0 (s tM) ×ˢ Icc t₁ t₂) ∩ {p : ℝ × ℝ | p.1 ≤ g p.2} := by
    ext p
    have hge : ∀ hp : p.2 ∈ Icc t₁ t₂, g p.2 = s p.2 := fun hp ↦ by
      simp only [g, min_eq_right hp.2, max_eq_right hp.1]
    exact ⟨fun ⟨hp2, hp1⟩ ↦ ⟨⟨⟨hp1.1, hp1.2.trans (hmax hp2)⟩, hp2⟩,
        show p.1 ≤ g p.2 by rw [hge hp2]; exact hp1.2⟩,
      fun ⟨⟨⟨hp0, _⟩, hp2⟩, hple⟩ ↦
        ⟨hp2, hp0, show p.1 ≤ s p.2 by rw [← hge hp2]; exact hple⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_fst (hg_cont.comp continuous_snd))

/-- Continuity of a moving-domain interval integral `(r(τ)..u(τ))` over `[t₁, t₂]` inside `[0, s]`.
-/
theorem continuousOn_liquid_integral_Icc {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {r u s : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc t₁ t₂)) (hs_nonneg : ∀ τ ∈ Icc t₁ t₂, 0 ≤ s τ)
    (hr_cont : ContinuousOn r (Icc t₁ t₂)) (hu_cont : ContinuousOn u (Icc t₁ t₂))
    (hr_mem : ∀ τ ∈ Icc t₁ t₂, r τ ∈ Icc 0 (s τ))
    (hu_mem : ∀ τ ∈ Icc t₁ t₂, u τ ∈ Icc 0 (s τ))
    (hF_cont : ContinuousOn (Function.uncurry F)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)}) :
    ContinuousOn (fun τ ↦ ∫ x in (r τ)..(u τ), F x τ) (Icc t₁ t₂) := by
  obtain ⟨τM, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht₁₂) hs_cont
  let sExt : ℝ → ℝ := fun τ ↦ s (max t₁ (min t₂ τ))
  have hsExt_cont : Continuous sExt :=
    hs_cont.comp_continuous (by fun_prop) fun _ ↦ ⟨le_max_left _ _, max_le ht₁₂ (min_le_left _ _)⟩
  let G : ℝ → ℝ → ℝ := fun x τ ↦ F (max 0 (min (sExt τ) x)) τ
  have hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 (s τM) ×ˢ Icc t₁ t₂) := by
    have hmap : Continuous fun p : ℝ × ℝ ↦ (max 0 (min (sExt p.2) p.1), p.2) := by
      have : Continuous fun p : ℝ × ℝ ↦ sExt p.2 := hsExt_cont.comp continuous_snd
      fun_prop
    refine hF_cont.comp hmap.continuousOn fun p hp ↦ ⟨hp.2, le_max_left _ _, ?_⟩
    have hs_eq : sExt p.2 = s p.2 := by simp only [sExt, min_eq_right hp.2.2, max_eq_right hp.2.1]
    change max 0 (min (sExt p.2) p.1) ≤ s p.2
    rw [hs_eq]; exact max_le (hs_nonneg p.2 hp.2) (min_le_left _ _)
  refine (continuousOn_integral_of_continuousOn hG_cont hr_cont hu_cont
    (fun τ hτ ↦ ⟨(hr_mem τ hτ).1, (hr_mem τ hτ).2.trans (hmax hτ)⟩)
    (fun τ hτ ↦ ⟨(hu_mem τ hτ).1, (hu_mem τ hτ).2.trans (hmax hτ)⟩)).congr
    fun τ hτ ↦ intervalIntegral.integral_congr fun x hx ↦ ?_
  have hx_mem : x ∈ Icc 0 (s τ) := uIcc_subset_Icc (hr_mem τ hτ) (hu_mem τ hτ) hx
  have hs_eq : sExt τ = s τ := by simp only [sExt, min_eq_right hτ.2, max_eq_right hτ.1]
  simp only [G, hs_eq, min_eq_right hx_mem.2, max_eq_right hx_mem.1]

/-- Global continuity on `[0, ∞)` of `τ ↦ ∫₀^{s(τ)} F(x, τ) dx` for continuous `F` on
`closedLiquidDomain s`. -/
theorem continuousOn_liquid_integral_Ici {s : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Ici 0)) (hs_nonneg : ∀ τ ≥ 0, 0 ≤ s τ)
    (hF_cont : ContinuousOn (Function.uncurry F) (closedLiquidDomain s)) :
    ContinuousOn (fun τ ↦ ∫ x in (0 : ℝ)..(s τ), F x τ) (Ici 0) := by
  intro t₀ (ht₀ : 0 ≤ t₀)
  have hs_T : ContinuousOn s (Icc 0 (t₀ + 1)) := hs_cont.mono Icc_subset_Ici_self
  have hcongr := continuousOn_liquid_integral_Icc (by linarith : (0 : ℝ) ≤ t₀ + 1) hs_T
    (fun τ hτ ↦ hs_nonneg τ hτ.1) continuousOn_const hs_T
    (fun τ hτ ↦ ⟨le_rfl, hs_nonneg τ hτ.1⟩) (fun τ hτ ↦ ⟨hs_nonneg τ hτ.1, le_rfl⟩)
    (hF_cont.mono fun _ hp ↦ ⟨hp.1.1, hp.2⟩)
  exact (hcongr t₀ ⟨ht₀, (lt_add_one t₀).le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (t₀ + 1), isOpen_Iio, lt_add_one t₀, fun _ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩)

/-- Continuity on `[t₁, t₂]` of the moving solid-phase integral `τ ↦ ∫_{s(τ)}^L F(x, τ) dx`. -/
theorem continuousOn_solid_integral_Icc {L t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {s : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc t₁ t₂)) (hs_le : ∀ τ ∈ Icc t₁ t₂, s τ ≤ L)
    (hF_cont : ContinuousOn (Function.uncurry F)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc (s p.2) L}) :
    ContinuousOn (fun τ ↦ ∫ x in (s τ)..L, F x τ) (Icc t₁ t₂) := by
  have hmap : Continuous fun p : ℝ × ℝ ↦ (L - p.1, p.2) := by fun_prop
  have hcomp : ContinuousOn (Function.uncurry fun y τ ↦ F (L - y) τ)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (L - s p.2)} :=
    hF_cont.comp hmap.continuousOn fun p hp ↦
      ⟨hp.1, by dsimp at hp ⊢; linarith [hp.2.2], by dsimp at hp ⊢; linarith [hp.2.1]⟩
  refine (continuousOn_liquid_integral_Icc ht₁₂ (continuousOn_const.sub hs_cont)
    (fun τ hτ ↦ sub_nonneg.mpr (hs_le τ hτ)) continuousOn_const (continuousOn_const.sub hs_cont)
    (fun τ hτ ↦ ⟨le_rfl, sub_nonneg.mpr (hs_le τ hτ)⟩)
    (fun τ hτ ↦ ⟨sub_nonneg.mpr (hs_le τ hτ), le_rfl⟩) hcomp).congr fun τ _ ↦ ?_
  change (∫ x in (s τ)..L, F x τ) = ∫ y in (0 : ℝ)..(L - s τ), F (L - y) τ
  have h := intervalIntegral.integral_comp_sub_left (fun x ↦ F x τ) L (a := 0) (b := L - s τ)
  simpa only [sub_sub_cancel, sub_zero] using h.symm

/-- Global continuity on `[0, ∞)` of `τ ↦ ∫_{s(τ)}^L F(x, τ) dx` for continuous `F` on
`closedSolidDomain L s`. -/
theorem continuousOn_solid_integral_Ici {L : ℝ} {s : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Ici 0)) (hs_le : ∀ τ ≥ 0, s τ ≤ L)
    (hF_cont : ContinuousOn (Function.uncurry F) (closedSolidDomain L s)) :
    ContinuousOn (fun τ ↦ ∫ x in (s τ)..L, F x τ) (Ici 0) := by
  have hmap : Continuous fun p : ℝ × ℝ ↦ (L - p.1, p.2) := by fun_prop
  have hcomp : ContinuousOn (Function.uncurry fun y τ ↦ F (L - y) τ)
      (closedLiquidDomain (fun τ ↦ L - s τ)) :=
    hF_cont.comp hmap.continuousOn fun p hp ↦
      ⟨hp.1, by dsimp at hp ⊢; linarith [hp.2.2], by dsimp at hp ⊢; linarith [hp.2.1]⟩
  refine (continuousOn_liquid_integral_Ici (continuousOn_const.sub hs_cont)
    (fun τ hτ ↦ sub_nonneg.mpr (hs_le τ hτ)) hcomp).congr fun τ _ ↦ ?_
  change (∫ x in (s τ)..L, F x τ) = ∫ y in (0 : ℝ)..(L - s τ), F (L - y) τ
  have h := intervalIntegral.integral_comp_sub_left (fun x ↦ F x τ) L (a := 0) (b := L - s τ)
  simpa only [sub_sub_cancel, sub_zero] using h.symm

private lemma propagate_across_jumps {J : Set ℝ}
    (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {P : ℝ → Prop}
    (h0 : P t₀)
    (hstep : ∀ a b : ℝ, t₀ ≤ a → a < b → Ioo a b ⊆ Ioi 0 \ J → P a → ∀ t ∈ Icc a b, P t) :
    ∀ t ≥ t₀, P t := by
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hT_gt
  · exact h0
  classical
  let F₀ : Finset ℝ := (hJ T (lt_of_le_of_lt ht₀ hT_gt)).toFinset
  let S : ℝ → Finset ℝ := fun a ↦ F₀.filter fun r ↦ a < r ∧ r < T
  have hmemS : ∀ {a r : ℝ}, t₀ ≤ a → (r ∈ S a ↔ r ∈ J ∧ a < r ∧ r < T) := fun ha ↦ by
    simp only [S, Finset.mem_filter, F₀, Finite.mem_toFinset, mem_inter_iff, mem_Ioc]
    exact ⟨fun ⟨⟨hrJ, _⟩, har, hrT⟩ ↦ ⟨hrJ, har, hrT⟩,
      fun ⟨hrJ, har, hrT⟩ ↦ ⟨⟨hrJ, lt_of_le_of_lt (ht₀.trans ha) har, hrT.le⟩, har, hrT⟩⟩
  suffices hrec : ∀ n : ℕ, ∀ a : ℝ, t₀ ≤ a → a ≤ T → P a → (S a).card = n → P T from
    hrec (S t₀).card t₀ le_rfl hT_gt.le h0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a ha₀ haT hPa hcard
    rcases eq_or_lt_of_le haT with rfl | ha_lt
    · exact hPa
    rcases (S a).eq_empty_or_nonempty with hemp | hne
    · refine hstep a T ha₀ ha_lt (fun r hr ↦ ⟨lt_of_le_of_lt (ht₀.trans ha₀) hr.1, ?_⟩) hPa T
        (right_mem_Icc.mpr ha_lt.le)
      exact fun hrJ ↦ Finset.notMem_empty r (hemp ▸ (hmemS ha₀).mpr ⟨hrJ, hr.1, hr.2⟩)
    · let tm := (S a).min' hne
      obtain ⟨_, hatm, htmT⟩ := (hmemS ha₀).mp ((S a).min'_mem hne)
      have hsub_atm : Ioo a tm ⊆ Ioi 0 \ J := fun r hr ↦
        ⟨lt_of_le_of_lt (ht₀.trans ha₀) hr.1, fun hrJ ↦
          not_le_of_gt hr.2 ((S a).min'_le r ((hmemS ha₀).mpr ⟨hrJ, hr.1, hr.2.trans htmT⟩))⟩
      have hPtm : P tm := hstep a tm ha₀ hatm hsub_atm hPa tm (right_mem_Icc.mpr hatm.le)
      have hssub : S tm ⊂ S a := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun r hr ↦ by
          obtain ⟨hrJ, htmr, hrT⟩ := (hmemS (ha₀.trans hatm.le)).mp hr
          exact (hmemS ha₀).mpr ⟨hrJ, hatm.trans htmr, hrT⟩,
        fun heq ↦ by
          have hmem : tm ∈ S tm := heq ▸ (S a).min'_mem hne
          exact lt_irrefl tm ((hmemS (ha₀.trans hatm.le)).mp hmem).2.1⟩
      exact ih (S tm).card (hcard ▸ Finset.card_lt_card hssub) tm (ha₀.trans hatm.le) htmT.le
        hPtm rfl

/-- Constancy propagation on `[0, ∞)` across a locally finite jump set `J`: a continuous function
`Φ` on `[0, ∞)` that is constant on every compact jump-free subinterval `[t₁, t₂] ⊆ (0, ∞) \ J`
satisfies `Φ t = Φ 0` for all `t ≥ 0`. -/
theorem eq_const_on_Ici_of_eq_on_jumpFree_Icc {J : Set ℝ} {Φ : ℝ → ℝ}
    (hJ : ∀ T_max > 0, (J ∩ Ioc 0 T_max).Finite) (hΦ_cont : ContinuousOn Φ (Ici 0))
    (heq : ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ → Icc t₁ t₂ ⊆ Ioi 0 \ J → Φ t₂ = Φ t₁) :
    ∀ t ≥ 0, Φ t = Φ 0 := by
  refine propagate_across_jumps hJ le_rfl rfl fun a b ha hab hsub hΦa t ht ↦ ?_
  rw [← hΦa]
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · rfl
  let c : ℝ := (a + t) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hct : c < t := by dsimp [c]; linarith
  have hne_a : (𝓝[Ioo a c] a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hac.ne]; exact left_mem_Icc.mpr hac.le)
  have hlim_a : Tendsto Φ (𝓝[Ioo a c] a) (𝓝 (Φ a)) :=
    (hΦ_cont a ha).mono fun r hr ↦ ha.trans hr.1.le
  have hconst_a : Tendsto Φ (𝓝[Ioo a c] a) (𝓝 (Φ c)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact heq r c (lt_of_le_of_lt ha hr.1) hr.2
      fun u hu ↦ hsub ⟨lt_of_lt_of_le hr.1 hu.1, hu.2.trans_lt (hct.trans_le ht.2)⟩
  have hΦac : Φ a = Φ c := tendsto_nhds_unique hlim_a hconst_a
  have hne_t : (𝓝[Ioo c t] t).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hct.ne]; exact right_mem_Icc.mpr hct.le)
  have hlim_t : Tendsto Φ (𝓝[Ioo c t] t) (𝓝 (Φ t)) :=
    (hΦ_cont t (ha.trans ht.1)).mono fun r hr ↦ ha.trans (hac.le.trans hr.1.le)
  have hconst_t : Tendsto Φ (𝓝[Ioo c t] t) (𝓝 (Φ c)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (heq c r (lt_of_le_of_lt ha hac) hr.1
      fun u hu ↦ hsub ⟨lt_of_lt_of_le hac hu.1, lt_of_le_of_lt hu.2 (hr.2.trans_le ht.2)⟩).symm
  exact (tendsto_nhds_unique hlim_t hconst_t).trans hΦac.symm

/-- Fundamental Theorem of Calculus differentiation on an open set `U` from continuous integrand
`ψ` and difference formula `Ψ t₂ - Ψ t₁ = ∫_{t₁}^{t₂} ψ`. -/
theorem hasDerivAt_of_integral_sub_on_Icc {U : Set ℝ} {Ψ ψ : ℝ → ℝ} {t : ℝ}
    (hU : IsOpen U) (ht : t ∈ U) (hψ_cont : ContinuousOn ψ U)
    (hsub : ∀ t₁ t₂ : ℝ, t₁ < t₂ → Icc t₁ t₂ ⊆ U → Ψ t₂ - Ψ t₁ = ∫ r in t₁..t₂, ψ r) :
    HasDerivAt Ψ (ψ t) t := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t ht
  have hε2 : 0 < ε / 2 := half_pos hε
  let t₁ : ℝ := t - ε / 2
  let t₂ : ℝ := t + ε / 2
  have ht₁_lt : t₁ < t := sub_lt_self t hε2
  have ht_lt₂ : t < t₂ := lt_add_of_pos_right t hε2
  have hsub_Icc : Icc t₁ t₂ ⊆ U := fun r hr ↦ hball <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [t₁] at hr; linarith [hr.1], by dsimp [t₂] at hr; linarith [hr.2]⟩
  have hint : IntervalIntegrable ψ volume t₁ t :=
    ((hψ_cont.mono hsub_Icc).mono (uIcc_subset_Icc (left_mem_Icc.mpr (ht₁_lt.trans ht_lt₂).le)
      ⟨ht₁_lt.le, ht_lt₂.le⟩)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter ψ (𝓝 t) volume :=
    ⟨U, hU.mem_nhds ht, hψ_cont.aestronglyMeasurable hU.measurableSet⟩
  refine ((intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hψ_cont.continuousAt (hU.mem_nhds ht))).const_add (Ψ t₁)).congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht₁_lt ht_lt₂] with τ hτ
  rcases eq_or_lt_of_le hτ.1 with rfl | hlt
  · rw [intervalIntegral.integral_same, add_zero]
  · linarith [hsub t₁ τ hlt (fun r hr ↦ hsub_Icc ⟨hr.1, hr.2.trans hτ.2⟩)]

private lemma hasDerivWithinAt_trunc_integral {t₁ t₂ s_min δ τ₀ : ℝ} {s : ℝ → ℝ}
    {F Ft : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Icc t₁ t₂)) (hs_min : ∀ τ ∈ Icc t₁ t₂, s_min ≤ s τ)
    (hs_diff : ∀ τ ∈ Icc t₁ t₂, DifferentiableAt ℝ s τ)
    (hF : ContinuousOn (Function.uncurry F)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s p.2)})
    (hFt : ContinuousOn (Function.uncurry Ft)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s p.2)})
    (hderiv : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ), HasDerivAt (fun r ↦ F x r) (Ft x τ) τ)
    (hδ_pos : 0 < δ) (hδ_lt : 4 * δ < s_min) (hτ₀ : τ₀ ∈ Icc t₁ t₂) :
    HasDerivWithinAt (fun τ ↦ ∫ x in δ..(s τ - δ), F x τ)
      (F (s τ₀ - δ) τ₀ * deriv s τ₀ + ∫ x in δ..(s τ₀ - δ), Ft x τ₀) (Icc t₁ t₂) τ₀ := by
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.continuousWithinAt_iff.mp (hs_cont τ₀ hτ₀) (δ / 3) (by positivity)
  let r₁ : ℝ := max t₁ (τ₀ - η / 2)
  let r₂ : ℝ := min t₂ (τ₀ + η / 2)
  have hr_sub : Icc r₁ r₂ ⊆ Icc t₁ t₂ :=
    fun _ hτ ↦ ⟨(le_max_left _ _).trans hτ.1, hτ.2.trans (min_le_left _ _)⟩
  have hs_close : ∀ τ ∈ Icc r₁ r₂, |s τ - s τ₀| < δ / 3 := fun τ hτ ↦ by
    have hd : dist τ τ₀ < η := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right t₁ (τ₀ - η / 2), hτ.1],
        by linarith [min_le_right t₂ (τ₀ + η / 2), hτ.2]⟩
    simpa only [Real.dist_eq] using hη (hr_sub hτ) hd
  let B : ℝ := s τ₀ - 2 * δ / 3
  have hδB : δ ≤ B := by dsimp [B]; linarith [hs_min τ₀ hτ₀]
  have hbox_sub : Icc δ B ×ˢ Icc r₁ r₂ ⊆
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s p.2)} := fun p hp ↦ by
    refine ⟨hr_sub hp.2, lt_of_lt_of_le hδ_pos hp.1.1, ?_⟩
    have hc := (abs_lt.mp (hs_close p.2 hp.2)).1
    dsimp [B] at hp; linarith [hp.1.2]
  have hs_mem : ∀ᶠ τ in 𝓝[Icc r₁ r₂] τ₀, s τ - δ ∈ Icc δ B := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact ⟨by linarith [hs_min τ (hr_sub hτ)],
      by dsimp [B]; linarith [(abs_lt.mp (hs_close τ hτ)).2]⟩
  have hd_loc := hasDerivWithinAt_integral_upper_of_continuousOn
    (hF.mono hbox_sub) (hFt.mono hbox_sub)
    (fun x hx τ hτ ↦
      (hderiv τ (hr_sub hτ) x
        (hbox_sub (show (x, τ) ∈ Icc δ B ×ˢ Icc r₁ r₂ from ⟨hx, hτ⟩)).2).hasDerivWithinAt)
    ⟨le_rfl, hδB⟩ ⟨max_le hτ₀.1 (by linarith), le_min hτ₀.2 (by linarith)⟩ hs_mem
    (((hs_diff τ₀ hτ₀).hasDerivAt).sub_const δ).hasDerivWithinAt
  exact hd_loc.mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Ioo (τ₀ - η / 2) (τ₀ + η / 2), isOpen_Ioo, ⟨by linarith, by linarith⟩,
      fun _ ⟨h1, h2⟩ ↦ ⟨max_le h2.1 h1.1.le, le_min h2.2 h1.2.le⟩⟩)

private lemma tendsto_trunc_slice_integral {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 b)) :
    Tendsto (fun δ ↦ ∫ x in δ..(b - δ), g x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..b, g x)) := by
  let η : ℝ := b / 3
  have hη : 0 < η := by positivity
  have hF : ContinuousOn (Function.uncurry fun x (_ : ℝ) ↦ g x) (Icc 0 b ×ˢ Icc 0 η) :=
    hg.comp continuousOn_fst fun _ hp ↦ hp.1
  have hr_maps : MapsTo (fun δ : ℝ ↦ δ) (Icc 0 η) (Icc 0 b) :=
    fun _ hδ ↦ ⟨hδ.1, hδ.2.trans (by dsimp [η]; linarith)⟩
  have hu_maps : MapsTo (fun δ : ℝ ↦ b - δ) (Icc 0 η) (Icc 0 b) :=
    fun _ hδ ↦ ⟨by have : _ ≤ b / 3 := hδ.2; linarith, by linarith [hδ.1]⟩
  have hc := continuousOn_integral_of_continuousOn hF (by fun_prop) (by fun_prop) hr_maps hu_maps
    0 ⟨le_rfl, hη.le⟩
  change Tendsto (fun δ ↦ ∫ x in δ..(b - δ), g x) (𝓝[Icc 0 η] 0) (𝓝 (∫ x in (0 : ℝ)..(b - 0), g x))
    at hc
  rw [sub_zero] at hc
  refine hc.mono_left (nhdsWithin_le_iff.mpr ?_)
  exact mem_nhdsWithin.mpr ⟨Iio η, isOpen_Iio, hη, fun _ hδ ↦ ⟨hδ.2.le, hδ.1.le⟩⟩

private lemma tendsto_trunc_integral_diff {t₁ t₂ s_min : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {s : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ} {H₀ : ℝ → ℝ}
    (hs_min_pos : 0 < s_min) (hs_pos : ∀ τ ∈ Icc t₁ t₂, 0 < s τ)
    (hG_cont : ContinuousOn (Function.uncurry G)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)})
    (hH_cont : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min → ContinuousOn (H δ) (Icc t₁ t₂))
    (hH₀_cont : ContinuousOn H₀ (Icc t₁ t₂))
    (htrunc : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min →
      (∫ x in δ..(s t₂ - δ), G x t₂) - (∫ x in δ..(s t₁ - δ), G x t₁) = ∫ τ in t₁..t₂, H δ τ)
    (hunif : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc t₁ t₂, |H δ τ - H₀ τ| ≤ ε) :
    (∫ x in (0 : ℝ)..(s t₂), G x t₂) - (∫ x in (0 : ℝ)..(s t₁), G x t₁) =
      ∫ τ in t₁..t₂, H₀ τ := by
  have hLHS : Tendsto
      (fun δ ↦ (∫ x in δ..(s t₂ - δ), G x t₂) - (∫ x in δ..(s t₁ - δ), G x t₁)) (𝓝[>] 0)
      (𝓝 ((∫ x in (0 : ℝ)..(s t₂), G x t₂) - (∫ x in (0 : ℝ)..(s t₁), G x t₁))) := by
    have hc2 : ContinuousOn (fun x ↦ G x t₂) (Icc 0 (s t₂)) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hx ↦ ⟨right_mem_Icc.mpr ht₁₂, hx⟩
    have hc1 : ContinuousOn (fun x ↦ G x t₁) (Icc 0 (s t₁)) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hx ↦ ⟨left_mem_Icc.mpr ht₁₂, hx⟩
    exact (tendsto_trunc_slice_integral (hs_pos t₂ (right_mem_Icc.mpr ht₁₂)) hc2).sub
      (tendsto_trunc_slice_integral (hs_pos t₁ (left_mem_Icc.mpr ht₁₂)) hc1)
  have hRHS : Tendsto
      (fun δ ↦ (∫ x in δ..(s t₂ - δ), G x t₂) - (∫ x in δ..(s t₁ - δ), G x t₁)) (𝓝[>] 0)
      (𝓝 (∫ τ in t₁..t₂, H₀ τ)) := by
    have hRHS_lim : Tendsto (fun δ ↦ ∫ τ in t₁..t₂, H δ τ) (𝓝[>] 0) (𝓝 (∫ τ in t₁..t₂, H₀ τ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let ε₁ : ℝ := ε / (t₂ - t₁ + 1)
      have hε₁ : 0 < ε₁ := div_pos hε (by linarith)
      filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < s_min / 5), hunif ε₁ hε₁]
        with δ hδ hδ_bd
      have hδ_int : IntervalIntegrable (H δ) volume t₁ t₂ :=
        ((hH_cont hδ.1 (by linarith [hδ.2])).mono (uIcc_of_le ht₁₂ ▸ Subset.rfl)).intervalIntegrable
      have h0_int : IntervalIntegrable H₀ volume t₁ t₂ :=
        (hH₀_cont.mono (uIcc_of_le ht₁₂ ▸ Subset.rfl)).intervalIntegrable
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hδ_int h0_int]
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂) (C := ε₁)
        fun τ hτ ↦ (Real.norm_eq_abs _).trans_le (hδ_bd τ (uIcc_of_le ht₁₂ ▸ uIoc_subset_uIcc hτ))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at hle
      calc |∫ τ in t₁..t₂, (H δ τ - H₀ τ)|
          ≤ ε₁ * (t₂ - t₁) := hle
        _ < ε₁ * (t₂ - t₁ + 1) := mul_lt_mul_of_pos_left (by linarith) hε₁
        _ = ε := by dsimp [ε₁]; field_simp [(by linarith : t₂ - t₁ + 1 ≠ 0)]
    refine hRHS_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < s_min / 5)] with δ hδ
    exact (htrunc hδ.1 (by linarith [hδ.2])).symm
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  exact tendsto_nhds_unique hLHS hRHS

/-- Moving-boundary interior truncation passage (`δ → 0+`) giving exact $L^1$ and $L^2$
integral-difference identities on `[t₁, t₂]` for any solution `w_fn` of `w_t = α w_{xx}` vanishing
at `x = s(t)` with continuous lateral spatial derivative up to `[0, s(t)]`. -/
theorem moving_liquid_l1_and_l2_sub {α t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    {s : ℝ → ℝ} {w_fn : ℝ → ℝ → ℝ}
    (hs_pos : ∀ τ ∈ Icc t₁ t₂, 0 < s τ) (hs_cont : ContinuousOn s (Icc t₁ t₂))
    (hs_diff : ∀ τ ∈ Icc t₁ t₂, DifferentiableAt ℝ s τ)
    (hs_deriv_cont : ContinuousOn (deriv s) (Icc t₁ t₂))
    (hw_cont : ContinuousOn (Function.uncurry w_fn)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)})
    (hw_int : ∀ τ ∈ Icc t₁ t₂, w_fn (s τ) τ = 0)
    (hw_dx : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ), DifferentiableAt ℝ (fun y ↦ w_fn y τ) x)
    (hw_dxx : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ), DifferentiableAt ℝ (deriv (fun y ↦ w_fn y τ)) x)
    (hw_dt : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ), DifferentiableAt ℝ (fun r ↦ w_fn x r) τ)
    (hw_dxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ w_fn y p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s p.2)})
    (hw_dt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ w_fn p.1 r) p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s p.2)})
    (hw_heat : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ),
      deriv (fun r ↦ w_fn x r) τ = α * deriv (deriv (fun y ↦ w_fn y τ)) x)
    (hw_dw : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ),
      derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) x = deriv (fun y ↦ w_fn y τ) x)
    (hw_dw_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ w_fn y p.2) (Icc 0 (s p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)}) :
    ((∫ x in (0 : ℝ)..(s t₂), w_fn x t₂) - (∫ x in (0 : ℝ)..(s t₁), w_fn x t₁) =
      α * ∫ τ in t₁..t₂,
        (derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) (s τ) -
          derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) 0)) ∧
    (0 < α → (1 / (2 * α)) *
        ((∫ x in (0 : ℝ)..(s t₂), w_fn x t₂ ^ 2) - (∫ x in (0 : ℝ)..(s t₁), w_fn x t₁ ^ 2)) =
      ∫ τ in t₁..t₂,
        (-w_fn 0 τ * derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) 0 -
          ∫ x in (0 : ℝ)..(s τ), derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) x ^ 2)) := by
  let Q := {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)}
  let Q_int := {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s p.2)}
  let wx : ℝ → ℝ → ℝ := fun x τ ↦ derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) x
  obtain ⟨τm, hτm, hs_min_le⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ht₁₂.le) hs_cont
  let s_min : ℝ := s τm
  have hs_min : ∀ τ ∈ Icc t₁ t₂, s_min ≤ s τ := fun _ hτ ↦ hs_min_le hτ
  have hs_min_pos : 0 < s_min := hs_pos τm hτm
  have hQ_cpt : IsCompact Q := isCompact_liquidTrapezoid ht₁₂.le hs_cont
  obtain ⟨S', hS'_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hs_deriv_cont
  let M_s : ℝ := max S' 0 + 1
  have hMs_pos : 0 < M_s := by positivity
  have hMs_bd : ∀ τ ∈ Icc t₁ t₂, |deriv s τ| ≤ M_s := fun τ hτ ↦ by
    have h := hS'_raw τ hτ; rw [Real.norm_eq_abs] at h; dsimp [M_s]; linarith [le_max_left S' 0]
  have hdist_s : ∀ {δ τ : ℝ}, 0 < δ → dist (s τ - δ, τ) (s τ, τ) = δ := fun hδ ↦ by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_sub_cancel_left,
      abs_neg, abs_of_pos hδ]
  have hdist_0 : ∀ {δ τ : ℝ}, 0 < δ → dist (δ, τ) ((0 : ℝ), τ) = δ := fun hδ ↦ by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero, abs_of_pos hδ]
  have hw_int_cont : ContinuousOn (Function.uncurry w_fn) Q_int :=
    hw_cont.mono fun _ hp ↦ ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  have hwx_sq_cont : ContinuousOn (Function.uncurry fun x τ ↦ wx x τ ^ 2) Q := hw_dw_cont.pow 2
  have hw_sd_c : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min →
      ContinuousOn (fun τ ↦ w_fn (s τ - δ) τ) (Icc t₁ t₂) := fun _ _ ↦
    hw_cont.comp ((hs_cont.sub continuousOn_const).prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ, by dsimp; linarith [hs_min τ hτ], by dsimp; linarith⟩
  have hwx_sd_c : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min →
      ContinuousOn (fun τ ↦ wx (s τ - δ) τ) (Icc t₁ t₂) := fun _ _ ↦
    hw_dw_cont.comp ((hs_cont.sub continuousOn_const).prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ, by dsimp; linarith [hs_min τ hτ], by dsimp; linarith⟩
  have hw_d_c : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min → ContinuousOn (fun τ ↦ w_fn δ τ) (Icc t₁ t₂) :=
    fun hδ _ ↦ hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ, by dsimp; exact hδ.le, by dsimp; linarith [hs_min τ hτ]⟩
  have hwx_d_c : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min → ContinuousOn (fun τ ↦ wx δ τ) (Icc t₁ t₂) :=
    fun hδ _ ↦ hw_dw_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ, by dsimp; exact hδ.le, by dsimp; linarith [hs_min τ hτ]⟩
  have hwx_0_c : ContinuousOn (fun τ ↦ wx 0 τ) (Icc t₁ t₂) :=
    hw_dw_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun τ hτ ↦ ⟨hτ, le_rfl, (hs_pos τ hτ).le⟩
  have hdiff_sub : ∀ (G H : ℝ → ℝ → ℝ),
      (∀ (δ : ℝ), 0 < δ → 4 * δ < s_min → ContinuousOn (H δ) (Icc t₁ t₂)) →
      (∀ (δ : ℝ), 0 < δ → 4 * δ < s_min → ∀ τ ∈ Icc t₁ t₂,
        HasDerivWithinAt (fun r ↦ ∫ x in δ..(s r - δ), G x r) (H δ τ) (Icc t₁ t₂) τ) →
      ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min →
        (∫ x in δ..(s t₂ - δ), G x t₂) - (∫ x in δ..(s t₁ - δ), G x t₁) = ∫ τ in t₁..t₂, H δ τ :=
    fun G H hH hd δ hδ hδ4 ↦ (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₁₂.le
      (fun τ hτ ↦ (hd δ hδ hδ4 τ hτ).continuousWithinAt)
      (fun τ hτ ↦ ((hd δ hδ hδ4 τ (Ioo_subset_Icc_self hτ)).hasDerivAt
        (Icc_mem_nhds hτ.1 hτ.2)).hasDerivWithinAt)
      ((hH δ hδ hδ4).mono (uIcc_of_le ht₁₂.le ▸ Subset.rfl)).intervalIntegrable).symm
  refine ⟨?_, fun hα ↦ ?_⟩
  · let H : ℝ → ℝ → ℝ := fun δ τ ↦ w_fn (s τ - δ) τ * deriv s τ + α * (wx (s τ - δ) τ - wx δ τ)
    let H₀ : ℝ → ℝ := fun τ ↦ α * (wx (s τ) τ - wx 0 τ)
    have hH_cont : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min → ContinuousOn (H δ) (Icc t₁ t₂) :=
      fun hδ hδ4 ↦ ((hw_sd_c hδ hδ4).mul hs_deriv_cont).add
        (continuousOn_const.mul ((hwx_sd_c hδ hδ4).sub (hwx_d_c hδ hδ4)))
    have hH₀_cont : ContinuousOn H₀ (Icc t₁ t₂) := continuousOn_const.mul
      ((hw_dw_cont.comp (hs_cont.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨hτ, (hs_pos τ hτ).le, le_rfl⟩).sub hwx_0_c)
    have htrunc : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min →
        (∫ x in δ..(s t₂ - δ), w_fn x t₂) - (∫ x in δ..(s t₁ - δ), w_fn x t₁) =
          ∫ τ in t₁..t₂, H δ τ :=
      hdiff_sub w_fn H (fun _ hδ hδ4 ↦ hH_cont hδ hδ4) fun δ hδ hδ4 τ hτ ↦ by
        have hd := hasDerivWithinAt_trunc_integral (F := w_fn)
          (Ft := fun x r ↦ deriv (fun u ↦ w_fn x u) r) hs_cont hs_min hs_diff hw_int_cont
          hw_dt_cont (fun r hr x hx ↦ (hw_dt r hr x hx).hasDerivAt) hδ hδ4 hτ
        have hle_sp : δ ≤ s τ - δ := by linarith [hs_min τ hτ]
        have hsub_sp : Icc δ (s τ - δ) ⊆ Ioo 0 (s τ) :=
          fun _ hx ↦ ⟨lt_of_lt_of_le hδ hx.1, by linarith [hx.2]⟩
        have hsp : (∫ x in δ..(s τ - δ), deriv (fun r ↦ w_fn x r) τ) =
            α * (wx (s τ - δ) τ - wx δ τ) := by
          have hc : (∫ x in δ..(s τ - δ), deriv (fun r ↦ w_fn x r) τ) =
              α * ∫ x in δ..(s τ - δ), deriv (deriv (fun y ↦ w_fn y τ)) x := by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun x hx ↦
              hw_heat τ hτ x (hsub_sp (uIcc_of_le hle_sp ▸ hx))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun x hx ↦ (hw_dxx τ hτ x (hsub_sp (uIcc_of_le hle_sp ▸ hx))).hasDerivAt)
            ((hw_dxx_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun _ hx ↦ ⟨hτ, hsub_sp hx⟩).mono
              (uIcc_of_le hle_sp ▸ Subset.rfl)).intervalIntegrable
          rw [hc, hftc, ← hw_dw τ hτ (s τ - δ) (hsub_sp ⟨hle_sp, le_rfl⟩),
            ← hw_dw τ hτ δ (hsub_sp ⟨le_rfl, hle_sp⟩)]
        exact hd.congr_deriv (by dsimp [H]; rw [hsp])
    have hunif : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc t₁ t₂, |H δ τ - H₀ τ| ≤ ε := by
      intro ε hε
      let εw : ℝ := ε / (3 * M_s)
      let εx : ℝ := ε / (3 * (|α| + 1))
      obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp
        (hQ_cpt.uniformContinuousOn_of_continuous hw_cont) εw (by positivity)
      obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformContinuousOn_iff.mp
        (hQ_cpt.uniformContinuousOn_of_continuous hw_dw_cont) εx (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (lt_min (div_pos hs_min_pos (by norm_num : (0 : ℝ) < 5))
        (lt_min hη₁_pos hη₂_pos))] with δ hδ τ hτ
      have hδ_min5 : δ < s_min / 5 := lt_of_lt_of_le hδ.2 (min_le_left _ _)
      have hδη₁ : δ < η₁ := lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_left _ _))
      have hδη₂ : δ < η₂ := lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_right _ _))
      have hw_lt : |w_fn (s τ - δ) τ| < εw := by
        have h := hη₁ (s τ - δ, τ) ⟨hτ, by linarith [hs_min τ hτ], by linarith [hδ.1]⟩
          (s τ, τ) ⟨hτ, (hs_pos τ hτ).le, le_rfl⟩ (by rw [hdist_s hδ.1]; exact hδη₁)
        simpa only [Function.uncurry_apply_pair, Real.dist_eq, hw_int τ hτ, sub_zero] using h
      have hwx1_lt : |wx (s τ - δ) τ - wx (s τ) τ| < εx := by
        simpa only [Function.uncurry_apply_pair, Real.dist_eq] using
          hη₂ (s τ - δ, τ) ⟨hτ, by linarith [hs_min τ hτ], by linarith [hδ.1]⟩
            (s τ, τ) ⟨hτ, (hs_pos τ hτ).le, le_rfl⟩ (by rw [hdist_s hδ.1]; exact hδη₂)
      have hwx2_lt : |wx δ τ - wx 0 τ| < εx := by
        simpa only [Function.uncurry_apply_pair, Real.dist_eq] using
          hη₂ (δ, τ) ⟨hτ, hδ.1.le, by linarith [hs_min τ hτ]⟩
            ((0 : ℝ), τ) ⟨hτ, le_rfl, (hs_pos τ hτ).le⟩ (by rw [hdist_0 hδ.1]; exact hδη₂)
      have hb1 : |w_fn (s τ - δ) τ * deriv s τ| ≤ ε / 3 := by
        rw [abs_mul]
        calc |w_fn (s τ - δ) τ| * |deriv s τ|
            ≤ εw * M_s := mul_le_mul hw_lt.le (hMs_bd τ hτ) (abs_nonneg _) (by positivity)
          _ = ε / 3 := by dsimp [εw]; field_simp [hMs_pos.ne']
      have hb2 : |α * ((wx (s τ - δ) τ - wx (s τ) τ) - (wx δ τ - wx 0 τ))| ≤ 2 * ε / 3 := by
        rw [abs_mul]
        have htri := abs_add_le (wx (s τ - δ) τ - wx (s τ) τ) (-(wx δ τ - wx 0 τ))
        rw [abs_neg, ← sub_eq_add_neg] at htri
        calc |α| * |(wx (s τ - δ) τ - wx (s τ) τ) - (wx δ τ - wx 0 τ)|
            ≤ (|α| + 1) * (2 * εx) :=
              mul_le_mul (by linarith [abs_nonneg α]) (by linarith) (abs_nonneg _) (by positivity)
          _ = 2 * ε / 3 := by dsimp [εx]; field_simp [(by positivity : |α| + 1 ≠ 0)]
      have hdiff_eq : H δ τ - H₀ τ = w_fn (s τ - δ) τ * deriv s τ +
          α * ((wx (s τ - δ) τ - wx (s τ) τ) - (wx δ τ - wx 0 τ)) := by dsimp [H, H₀]; ring
      rw [hdiff_eq]
      linarith [abs_add_le (w_fn (s τ - δ) τ * deriv s τ)
        (α * ((wx (s τ - δ) τ - wx (s τ) τ) - (wx δ τ - wx 0 τ)))]
    have hmain := tendsto_trunc_integral_diff ht₁₂.le hs_min_pos hs_pos hw_cont hH_cont hH₀_cont
      htrunc hunif
    dsimp [H₀, wx] at hmain; rw [intervalIntegral.integral_const_mul] at hmain; exact hmain
  · let K : ℝ → ℝ → ℝ := fun δ τ ↦ w_fn (s τ - δ) τ ^ 2 * deriv s τ +
      2 * α * (w_fn (s τ - δ) τ * wx (s τ - δ) τ - w_fn δ τ * wx δ τ -
        ∫ x in δ..(s τ - δ), wx x τ ^ 2)
    let K₀ : ℝ → ℝ := fun τ ↦ 2 * α * (-w_fn 0 τ * wx 0 τ - ∫ x in (0 : ℝ)..(s τ), wx x τ ^ 2)
    have hK_cont : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min → ContinuousOn (K δ) (Icc t₁ t₂) :=
      fun {δ} hδ hδ4 ↦ by
        have hint_d : ContinuousOn (fun τ ↦ ∫ x in δ..(s τ - δ), wx x τ ^ 2) (Icc t₁ t₂) :=
          continuousOn_liquid_integral_Icc ht₁₂.le hs_cont (fun τ hτ ↦ (hs_pos τ hτ).le)
            continuousOn_const (hs_cont.sub continuousOn_const)
            (fun τ hτ ↦ ⟨hδ.le, by linarith [hs_min τ hτ]⟩)
            (fun τ hτ ↦ ⟨by linarith [hs_min τ hτ], by linarith [hδ]⟩) hwx_sq_cont
        exact (((hw_sd_c hδ hδ4).pow 2).mul hs_deriv_cont).add (continuousOn_const.mul
          ((((hw_sd_c hδ hδ4).mul (hwx_sd_c hδ hδ4)).sub
            ((hw_d_c hδ hδ4).mul (hwx_d_c hδ hδ4))).sub hint_d))
    have hK₀_cont : ContinuousOn K₀ (Icc t₁ t₂) := by
      have hw_0 : ContinuousOn (fun τ ↦ w_fn 0 τ) (Icc t₁ t₂) :=
        hw_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hτ, le_rfl, (hs_pos τ hτ).le⟩
      have hint_0 : ContinuousOn (fun τ ↦ ∫ x in (0 : ℝ)..(s τ), wx x τ ^ 2) (Icc t₁ t₂) :=
        continuousOn_liquid_integral_Icc ht₁₂.le hs_cont (fun τ hτ ↦ (hs_pos τ hτ).le)
          continuousOn_const hs_cont (fun τ hτ ↦ ⟨le_rfl, (hs_pos τ hτ).le⟩)
          (fun τ hτ ↦ ⟨(hs_pos τ hτ).le, le_rfl⟩) hwx_sq_cont
      exact continuousOn_const.mul (((hw_0.neg).mul hwx_0_c).sub hint_0)
    have htrunc : ∀ {δ : ℝ}, 0 < δ → 4 * δ < s_min →
        (∫ x in δ..(s t₂ - δ), w_fn x t₂ ^ 2) - (∫ x in δ..(s t₁ - δ), w_fn x t₁ ^ 2) =
          ∫ τ in t₁..t₂, K δ τ :=
      hdiff_sub (fun x r ↦ w_fn x r ^ 2) K (fun _ hδ hδ4 ↦ hK_cont hδ hδ4) fun δ hδ hδ4 τ hτ ↦ by
        have hFt_c : ContinuousOn
            (Function.uncurry fun x r ↦ 2 * (w_fn x r * deriv (fun u ↦ w_fn x u) r)) Q_int :=
          (continuousOn_const (c := (2 : ℝ))).mul (hw_int_cont.mul hw_dt_cont)
        have hw2_int_cont : ContinuousOn (Function.uncurry fun x r ↦ w_fn x r ^ 2) Q_int :=
          (hw_int_cont.pow 2).congr fun _ _ ↦ rfl
        have hd := hasDerivWithinAt_trunc_integral (F := fun x r ↦ w_fn x r ^ 2)
          (Ft := fun x r ↦ 2 * (w_fn x r * deriv (fun u ↦ w_fn x u) r)) hs_cont hs_min hs_diff
          hw2_int_cont hFt_c
          (fun r hr x hx ↦ (((hw_dt r hr x hx).hasDerivAt.mul
            (hw_dt r hr x hx).hasDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ sq (w_fn x u))).congr_deriv (by ring)) hδ hδ4 hτ
        have hle_sp : δ ≤ s τ - δ := by linarith [hs_min τ hτ]
        have hsub_sp : Icc δ (s τ - δ) ⊆ Ioo 0 (s τ) :=
          fun _ hx ↦ ⟨lt_of_lt_of_le hδ hx.1, by linarith [hx.2]⟩
        have hc_dx : ContinuousOn (fun x ↦ deriv (fun y ↦ w_fn y τ) x) (Icc δ (s τ - δ)) :=
          (hw_dw_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hx ↦ ⟨hτ, Ioo_subset_Icc_self (hsub_sp hx)⟩).congr
            fun x hx ↦ (hw_dw τ hτ x (hsub_sp hx)).symm
        have hc_w : ContinuousOn (fun x ↦ w_fn x τ) (Icc δ (s τ - δ)) :=
          hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hx ↦ ⟨hτ, Ioo_subset_Icc_self (hsub_sp hx)⟩
        have hc_dxx : ContinuousOn (fun x ↦ deriv (deriv (fun y ↦ w_fn y τ)) x)
            (Icc δ (s τ - δ)) :=
          hw_dxx_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun _ hx ↦ ⟨hτ, hsub_sp hx⟩
        have hcongr_sp : (∫ x in δ..(s τ - δ), 2 * (w_fn x τ * deriv (fun r ↦ w_fn x r) τ)) =
            2 * α * ∫ x in δ..(s τ - δ), w_fn x τ * deriv (deriv (fun y ↦ w_fn y τ)) x := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun x hx ↦ by
            rw [hw_heat τ hτ x (hsub_sp (uIcc_of_le hle_sp ▸ hx))]; ring
        have hprod_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := δ) (b := s τ - δ) (f := fun z ↦ w_fn z τ * deriv (fun y ↦ w_fn y τ) z)
          (f' := fun x ↦ deriv (fun y ↦ w_fn y τ) x ^ 2 +
            w_fn x τ * deriv (deriv (fun y ↦ w_fn y τ)) x)
          (fun x hx ↦ ((hw_dx τ hτ x (hsub_sp (uIcc_of_le hle_sp ▸ hx))).hasDerivAt.mul
            (hw_dxx τ hτ x (hsub_sp (uIcc_of_le hle_sp ▸ hx))).hasDerivAt).congr_deriv (by ring))
          (((hc_dx.pow 2).add (hc_w.mul hc_dxx)).intervalIntegrable_of_Icc hle_sp)
        have hi_sq : IntervalIntegrable (fun x ↦ deriv (fun y ↦ w_fn y τ) x ^ 2) volume
            δ (s τ - δ) := (hc_dx.pow 2).intervalIntegrable_of_Icc hle_sp
        have hi_mul : IntervalIntegrable
            (fun x ↦ w_fn x τ * deriv (deriv (fun y ↦ w_fn y τ)) x) volume δ (s τ - δ) :=
          (hc_w.mul hc_dxx).intervalIntegrable_of_Icc hle_sp
        rw [intervalIntegral.integral_add hi_sq hi_mul] at hprod_ftc
        have hsq_congr : (∫ x in δ..(s τ - δ), deriv (fun y ↦ w_fn y τ) x ^ 2) =
            ∫ x in δ..(s τ - δ), wx x τ ^ 2 :=
          intervalIntegral.integral_congr fun x hx ↦ by
            dsimp [wx]; rw [hw_dw τ hτ x (hsub_sp (uIcc_of_le hle_sp ▸ hx))]
        rw [hsq_congr, ← hw_dw τ hτ (s τ - δ) (hsub_sp ⟨hle_sp, le_rfl⟩),
          ← hw_dw τ hτ δ (hsub_sp ⟨le_rfl, hle_sp⟩)] at hprod_ftc
        exact hd.congr_deriv (by dsimp [K]; rw [hcongr_sp, eq_sub_of_add_eq' hprod_ftc])
    obtain ⟨Mx_raw, hMx_raw⟩ := hQ_cpt.exists_bound_of_continuousOn hwx_sq_cont
    let M_wx2 : ℝ := max Mx_raw 0 + 1
    have hMwx2_pos : 0 < M_wx2 := by positivity
    have hunif : ∀ ε > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc t₁ t₂, |K δ τ - K₀ τ| ≤ ε := by
      intro ε hε
      let ε1 : ℝ := ε / (4 * M_s)
      let ε2 : ℝ := ε / (8 * α)
      let δ_int : ℝ := ε / (16 * α * M_wx2)
      obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp
        (hQ_cpt.uniformContinuousOn_of_continuous (hw_cont.pow 2)) ε1 (by positivity)
      obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.uniformContinuousOn_iff.mp
        (hQ_cpt.uniformContinuousOn_of_continuous (hw_cont.mul hw_dw_cont)) ε2 (by positivity)
      filter_upwards [Ioo_mem_nhdsGT (lt_min
        (lt_min (div_pos hs_min_pos (by norm_num : (0 : ℝ) < 5)) (by positivity : 0 < δ_int))
        (lt_min hη₁_pos hη₂_pos))] with δ hδ τ hτ
      have hδ_min5 : δ < s_min / 5 :=
        lt_of_lt_of_le hδ.2 ((min_le_left _ _).trans (min_le_left _ _))
      have hδ_int_lt : δ < δ_int :=
        lt_of_lt_of_le hδ.2 ((min_le_left _ _).trans (min_le_right _ _))
      have hδη₁ : δ < η₁ := lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_left _ _))
      have hδη₂ : δ < η₂ := lt_of_lt_of_le hδ.2 ((min_le_right _ _).trans (min_le_right _ _))
      have hw2_lt : |w_fn (s τ - δ) τ ^ 2| < ε1 := by
        have h := hη₁ (s τ - δ, τ) ⟨hτ, by linarith [hs_min τ hτ], by linarith [hδ.1]⟩
          (s τ, τ) ⟨hτ, (hs_pos τ hτ).le, le_rfl⟩ (by rw [hdist_s hδ.1]; exact hδη₁)
        simpa only [Pi.pow_apply, Function.uncurry_apply_pair, Real.dist_eq, hw_int τ hτ,
          zero_pow (by norm_num : 2 ≠ 0), sub_zero] using h
      have hwwx1_lt : |w_fn (s τ - δ) τ * wx (s τ - δ) τ| < ε2 := by
        have h := hη₂ (s τ - δ, τ) ⟨hτ, by linarith [hs_min τ hτ], by linarith [hδ.1]⟩
          (s τ, τ) ⟨hτ, (hs_pos τ hτ).le, le_rfl⟩ (by rw [hdist_s hδ.1]; exact hδη₂)
        simpa only [Pi.mul_apply, Function.uncurry_apply_pair, Real.dist_eq, hw_int τ hτ,
          zero_mul, sub_zero] using h
      have hwwx2_lt : |w_fn δ τ * wx δ τ - w_fn 0 τ * wx 0 τ| < ε2 := by
        simpa only [Pi.mul_apply, Function.uncurry_apply_pair, Real.dist_eq] using
          hη₂ (δ, τ) ⟨hτ, hδ.1.le, by linarith [hs_min τ hτ]⟩
            ((0 : ℝ), τ) ⟨hτ, le_rfl, (hs_pos τ hτ).le⟩ (by rw [hdist_0 hδ.1]; exact hδη₂)
      have hMwx2_bd : ∀ p ∈ Q, |wx p.1 p.2 ^ 2| ≤ M_wx2 := fun p hp ↦ by
        have h : |Function.uncurry (fun x τ ↦ wx x τ ^ 2) p| ≤ Mx_raw := by
          simpa only [Real.norm_eq_abs] using hMx_raw p hp
        dsimp [Function.uncurry] at h; dsimp [M_wx2]; linarith [le_max_left Mx_raw 0]
      have htail_bd : |(∫ x in (0 : ℝ)..(s τ), wx x τ ^ 2) -
          (∫ x in δ..(s τ - δ), wx x τ ^ 2)| ≤ 2 * M_wx2 * δ := by
        have hc_slice : ContinuousOn (fun x ↦ wx x τ ^ 2) (Icc 0 (s τ)) :=
          hwx_sq_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hτ, hx⟩
        have hle_mid : δ ≤ s τ - δ := by linarith [hs_min τ hτ]
        have hi1 : IntervalIntegrable (fun x ↦ wx x τ ^ 2) volume 0 δ :=
          (hc_slice.mono fun (x : ℝ) (hx : x ∈ Icc 0 δ) ↦
            ⟨hx.1, hx.2.trans (by linarith [hs_min τ hτ])⟩).intervalIntegrable_of_Icc hδ.1.le
        have hi2 : IntervalIntegrable (fun x ↦ wx x τ ^ 2) volume δ (s τ - δ) :=
          (hc_slice.mono fun (x : ℝ) (hx : x ∈ Icc δ (s τ - δ)) ↦
            ⟨hδ.1.le.trans hx.1, by linarith [hx.2, hδ.1]⟩).intervalIntegrable_of_Icc hle_mid
        have hi3 : IntervalIntegrable (fun x ↦ wx x τ ^ 2) volume (s τ - δ) (s τ) :=
          (hc_slice.mono fun (x : ℝ) (hx : x ∈ Icc (s τ - δ) (s τ)) ↦
            ⟨by linarith [hs_min τ hτ, hx.1], hx.2⟩).intervalIntegrable_of_Icc (by linarith [hδ.1])
        have hsplit : (∫ x in (0 : ℝ)..(s τ), wx x τ ^ 2) - (∫ x in δ..(s τ - δ), wx x τ ^ 2) =
            (∫ x in (0 : ℝ)..δ, wx x τ ^ 2) + (∫ x in (s τ - δ)..(s τ), wx x τ ^ 2) := by
          linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
        rw [hsplit]
        have hb_l := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ)
          (C := M_wx2) fun x hx ↦ (Real.norm_eq_abs _).trans_le <| by
            have hx' : x ∈ Icc 0 δ := uIcc_of_le hδ.1.le ▸ uIoc_subset_uIcc hx
            exact hMwx2_bd (x, τ) ⟨hτ, hx'.1, hx'.2.trans (by linarith [hs_min τ hτ])⟩
        have hb_r := intervalIntegral.norm_integral_le_of_norm_le_const (a := s τ - δ) (b := s τ)
          (C := M_wx2) fun x hx ↦ (Real.norm_eq_abs _).trans_le <| by
            have hx' : x ∈ Icc (s τ - δ) (s τ) :=
              uIcc_of_le (by linarith [hδ.1] : s τ - δ ≤ s τ) ▸ uIoc_subset_uIcc hx
            exact hMwx2_bd (x, τ) ⟨hτ, by linarith [hs_min τ hτ, hx'.1], hx'.2⟩
        simp only [Real.norm_eq_abs, sub_zero, sub_sub_cancel, abs_of_pos hδ.1] at hb_l hb_r
        linarith [abs_add_le (∫ x in (0 : ℝ)..δ, wx x τ ^ 2) (∫ x in (s τ - δ)..(s τ), wx x τ ^ 2)]
      have ht1 : |w_fn (s τ - δ) τ ^ 2 * deriv s τ| ≤ ε / 4 := by
        rw [abs_mul]
        calc |w_fn (s τ - δ) τ ^ 2| * |deriv s τ|
            ≤ ε1 * M_s := mul_le_mul hw2_lt.le (hMs_bd τ hτ) (abs_nonneg _) (by positivity)
          _ = ε / 4 := by dsimp [ε1]; field_simp [hMs_pos.ne']
      have ht2 : 2 * α * |w_fn (s τ - δ) τ * wx (s τ - δ) τ| ≤ ε / 4 := by
        calc 2 * α * |w_fn (s τ - δ) τ * wx (s τ - δ) τ|
            ≤ 2 * α * ε2 := mul_le_mul_of_nonneg_left hwwx1_lt.le (by positivity)
          _ = ε / 4 := by dsimp [ε2]; field_simp [hα.ne']; norm_num
      have ht3 : 2 * α * |w_fn δ τ * wx δ τ - w_fn 0 τ * wx 0 τ| ≤ ε / 4 := by
        calc 2 * α * |w_fn δ τ * wx δ τ - w_fn 0 τ * wx 0 τ|
            ≤ 2 * α * ε2 := mul_le_mul_of_nonneg_left hwwx2_lt.le (by positivity)
          _ = ε / 4 := by dsimp [ε2]; field_simp [hα.ne']; norm_num
      have ht4 : 2 * α * |(∫ x in (0 : ℝ)..(s τ), wx x τ ^ 2) -
          (∫ x in δ..(s τ - δ), wx x τ ^ 2)| ≤ ε / 4 := by
        calc 2 * α * |(∫ x in (0 : ℝ)..(s τ), wx x τ ^ 2) -
              (∫ x in δ..(s τ - δ), wx x τ ^ 2)|
            ≤ 2 * α * (2 * M_wx2 * δ_int) := mul_le_mul_of_nonneg_left
              (htail_bd.trans (mul_le_mul_of_nonneg_left hδ_int_lt.le (by positivity)))
              (by positivity)
          _ = ε / 4 := by dsimp [δ_int]; field_simp [hα.ne', hMwx2_pos.ne']; norm_num
      let tail := (∫ x in (0 : ℝ)..(s τ), wx x τ ^ 2) - (∫ x in δ..(s τ - δ), wx x τ ^ 2)
      have htri1 := abs_add_le
        (w_fn (s τ - δ) τ * wx (s τ - δ) τ - (w_fn δ τ * wx δ τ - w_fn 0 τ * wx 0 τ)) tail
      have htri2 := abs_add_le (w_fn (s τ - δ) τ * wx (s τ - δ) τ)
        (-(w_fn δ τ * wx δ τ - w_fn 0 τ * wx 0 τ))
      rw [abs_neg, ← sub_eq_add_neg] at htri2
      have hcomb : |2 * α * (w_fn (s τ - δ) τ * wx (s τ - δ) τ -
          (w_fn δ τ * wx δ τ - w_fn 0 τ * wx 0 τ) + tail)| ≤ 3 * ε / 4 := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * α)]; nlinarith
      have hdiff_eq : K δ τ - K₀ τ = w_fn (s τ - δ) τ ^ 2 * deriv s τ +
          2 * α * (w_fn (s τ - δ) τ * wx (s τ - δ) τ - (w_fn δ τ * wx δ τ - w_fn 0 τ * wx 0 τ) +
            tail) := by dsimp [K, K₀, tail]; ring
      rw [hdiff_eq]
      linarith [abs_add_le (w_fn (s τ - δ) τ ^ 2 * deriv s τ)
        (2 * α * (w_fn (s τ - δ) τ * wx (s τ - δ) τ - (w_fn δ τ * wx δ τ - w_fn 0 τ * wx 0 τ) +
          tail))]
    have hw2_cont : ContinuousOn (Function.uncurry fun x τ ↦ w_fn x τ ^ 2) Q :=
      (hw_cont.pow 2).congr fun _ _ ↦ rfl
    have hmain := tendsto_trunc_integral_diff (G := fun x τ ↦ w_fn x τ ^ 2) ht₁₂.le hs_min_pos
      hs_pos hw2_cont hK_cont hK₀_cont htrunc hunif
    dsimp [K₀, wx] at hmain
    have hmul : (∫ τ in t₁..t₂, 2 * α *
        (-w_fn 0 τ * derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) 0 -
          ∫ x in (0 : ℝ)..(s τ), derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) x ^ 2)) =
        2 * α * ∫ τ in t₁..t₂, (-w_fn 0 τ * derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) 0 -
          ∫ x in (0 : ℝ)..(s τ), derivWithin (fun y ↦ w_fn y τ) (Icc 0 (s τ)) x ^ 2) :=
      intervalIntegral.integral_const_mul _ _
    have h2α : (2 * α) ≠ 0 := by positivity
    rw [hmain, hmul, ← mul_assoc, one_div_mul_cancel h2α, one_mul]

/-- Specialization of the $L^1$ truncation identity to liquid-phase excess temperature `T - T_m`. -/
theorem liquid_temp_sub_melting_l1 {α t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂)
    {s : ℝ → ℝ} {T : ℝ → ℝ → ℝ} (Tm : ℝ)
    (hs_pos : ∀ τ ∈ Icc t₁ t₂, 0 < s τ) (hs_cont : ContinuousOn s (Icc t₁ t₂))
    (hs_diff : ∀ τ ∈ Icc t₁ t₂, DifferentiableAt ℝ s τ)
    (hs_deriv_cont : ContinuousOn (deriv s) (Icc t₁ t₂))
    (hT_cont : ContinuousOn (Function.uncurry T)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)})
    (hT_int : ∀ τ ∈ Icc t₁ t₂, T (s τ) τ = Tm)
    (hT_dxx : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ), DifferentiableAt ℝ (deriv (fun y ↦ T y τ)) x)
    (hT_dt : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ), DifferentiableAt ℝ (fun r ↦ T x r) τ)
    (hT_dxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun y ↦ T y p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s p.2)})
    (hT_dt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ T p.1 r) p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s p.2)})
    (hT_heat : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ),
      deriv (fun r ↦ T x r) τ = α * deriv (deriv (fun y ↦ T y τ)) x)
    (hT_dw_on : ∀ τ ∈ Icc t₁ t₂, DifferentiableOn ℝ (fun y ↦ T y τ) (Icc 0 (s τ)))
    (hT_dw : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Ioo 0 (s τ),
      derivWithin (fun y ↦ T y τ) (Icc 0 (s τ)) x = deriv (fun y ↦ T y τ) x)
    (hT_dw_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ T y p.2) (Icc 0 (s p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)}) :
    (∫ x in (0 : ℝ)..(s t₂), (T x t₂ - Tm)) - (∫ x in (0 : ℝ)..(s t₁), (T x t₁ - Tm)) =
      α * ∫ τ in t₁..t₂,
        (derivWithin (fun y ↦ T y τ) (Icc 0 (s τ)) (s τ) -
          derivWithin (fun y ↦ T y τ) (Icc 0 (s τ)) 0) := by
  let w : ℝ → ℝ → ℝ := fun x τ ↦ T x τ - Tm
  have hdw_eq : ∀ τ ∈ Icc t₁ t₂, ∀ x ∈ Icc 0 (s τ),
      derivWithin (fun y ↦ w y τ) (Icc 0 (s τ)) x =
        derivWithin (fun y ↦ T y τ) (Icc 0 (s τ)) x := fun τ hτ x hx ↦
    (((hT_dw_on τ hτ x hx).hasDerivWithinAt).sub_const Tm).derivWithin
      (uniqueDiffOn_Icc (hs_pos τ hτ) x hx)
  have hl1 := (moving_liquid_l1_and_l2_sub (w_fn := w) (α := α) ht₁₂ hs_pos hs_cont hs_diff
    hs_deriv_cont (hT_cont.sub continuousOn_const) (fun τ hτ ↦ sub_eq_zero.mpr (hT_int τ hτ))
    (fun τ hτ x hx ↦ ((hT_dw_on τ hτ x (Ioo_subset_Icc_self hx)).differentiableAt
      (Icc_mem_nhds hx.1 hx.2)).sub_const Tm)
    (fun τ hτ x hx ↦ by dsimp [w]; rw [deriv_sub_const_fun]; exact hT_dxx τ hτ x hx)
    (fun τ hτ x hx ↦ (hT_dt τ hτ x hx).sub_const Tm)
    (hT_dxx_cont.congr fun _ _ ↦ by dsimp [w]; rw [deriv_sub_const_fun])
    (hT_dt_cont.congr fun _ _ ↦ by dsimp [w]; exact deriv_sub_const Tm)
    (fun τ hτ x hx ↦ by
      dsimp [w]; rw [deriv_sub_const, deriv_sub_const_fun]; exact hT_heat τ hτ x hx)
    (fun τ hτ x hx ↦ by
      rw [hdw_eq τ hτ x (Ioo_subset_Icc_self hx)]; dsimp [w]; rw [deriv_sub_const_fun]
      exact hT_dw τ hτ x hx)
    (hT_dw_cont.congr fun p (hp : p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s p.2)) ↦
      hdw_eq p.2 hp.1 p.1 hp.2)).1
  rw [hl1]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτm : τ ∈ Icc t₁ t₂ := uIcc_of_le ht₁₂.le ▸ hτ
  rw [hdw_eq τ hτm (s τ) ⟨(hs_pos τ hτm).le, le_rfl⟩,
    hdw_eq τ hτm 0 ⟨le_rfl, (hs_pos τ hτm).le⟩]

/-- Reflected moving-boundary interior truncation passage on `[s(t), L]` giving exact solid-phase
$L^1$ sub-melting integral and $L^2$ energy balances over jump-free intervals `[t₁, t₂]`. -/
theorem solid_submelting_l1_and_l2_sub {M : TwoPhaseMaterial} {s₀ : ℝ}
    {Tl₀ Ts₀ q_c q_f : ℝ → ℝ} {J : Set ℝ} {Tl Ts : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hsol : IsTwoPhaseClassicalSol M s₀ Tl₀ Ts₀ q_c q_f J Tl Ts s)
    {t₁ t₂ : ℝ} (ht₁₂ : t₁ < t₂) (hsub : Icc t₁ t₂ ⊆ Ioi 0 \ J) :
    ((∫ x in (s t₂)..M.domainLength, (M.meltingTemp - Ts x t₂)) -
        (∫ x in (s t₁)..M.domainLength, (M.meltingTemp - Ts x t₁)) =
      M.solidDiffusivity * ∫ τ in t₁..t₂,
        (derivWithin (fun y ↦ Ts y τ) (Icc (s τ) M.domainLength) (s τ) +
          q_f τ / M.solidConductivity)) ∧
    ((1 / (2 * M.solidDiffusivity)) *
        ((∫ x in (s t₂)..M.domainLength, (M.meltingTemp - Ts x t₂) ^ 2) -
          (∫ x in (s t₁)..M.domainLength, (M.meltingTemp - Ts x t₁) ^ 2)) =
      ∫ τ in t₁..t₂,
        ((M.meltingTemp - Ts M.domainLength τ) * (q_f τ / M.solidConductivity) -
          ∫ x in (s τ)..M.domainLength,
            derivWithin (fun y ↦ Ts y τ) (Icc (s τ) M.domainLength) x ^ 2)) := by
  let L : ℝ := M.domainLength
  let s' : ℝ → ℝ := fun τ ↦ L - s τ
  let w : ℝ → ℝ → ℝ := fun y τ ↦ M.meltingTemp - Ts (L - y) τ
  have hs'_pos : ∀ τ ∈ Icc t₁ t₂, 0 < s' τ :=
    fun τ hτ ↦ sub_pos.mpr (hsol.interface_mem_Ioo τ (hsub hτ).1.le).2
  have hs'_cont : ContinuousOn s' (Icc t₁ t₂) :=
    continuousOn_const.sub (hsol.interface_continuousOn.mono fun τ hτ ↦ (hsub hτ).1.le)
  have hs'_hd : ∀ τ ∈ Icc t₁ t₂, HasDerivAt s' (-deriv s τ) τ := fun τ hτ ↦
    ((hasDerivAt_const τ L).sub
      (hsol.interface_differentiable_compl τ (hsub hτ)).hasDerivAt).congr_deriv (zero_sub _)
  have hs'_deriv_cont : ContinuousOn (deriv s') (Icc t₁ t₂) :=
    ((hsol.interface_deriv_continuousOn.mono hsub).neg).congr fun τ hτ ↦ (hs'_hd τ hτ).deriv
  have hrefl : ∀ y : ℝ, HasDerivAt (fun z ↦ L - z) (-1) y :=
    fun y ↦ ((hasDerivAt_const y L).sub (hasDerivAt_id y)).congr_deriv (zero_sub 1)
  have hrefl_cont : Continuous fun p : ℝ × ℝ ↦ (L - p.1, p.2) := by fun_prop
  have hw_cont : ContinuousOn (Function.uncurry w)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s' p.2)} :=
    continuousOn_const.sub (hsol.solid_continuousOn.comp hrefl_cont.continuousOn
      fun p (hp : p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s' p.2)) ↦
        ⟨(hsub hp.1).1.le, by dsimp [s'] at hp; linarith [hp.2.2], by linarith [hp.2.1]⟩)
  have hw_int : ∀ τ ∈ Icc t₁ t₂, w (s' τ) τ = 0 := fun τ hτ ↦ by
    dsimp [w, s']; rw [sub_sub_cancel, hsol.solid_interface τ (hsub hτ).1, sub_self]
  have hw_d1 : ∀ τ ∈ Icc t₁ t₂, ∀ y ∈ Ioo 0 (s' τ),
      HasDerivAt (fun z ↦ w z τ) (deriv (fun x ↦ Ts x τ) (L - y)) y := fun τ hτ y hy ↦ by
    have hLy : L - y ∈ Ioo (s τ) L := ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
    exact ((hasDerivAt_const y M.meltingTemp).sub
      ((hsol.solid_diff_space_interior τ (hsub hτ).1 (L - y) hLy).hasDerivAt.comp y
        (hrefl y))).congr_deriv (by ring)
  have hw_d2 : ∀ τ ∈ Icc t₁ t₂, ∀ y ∈ Ioo 0 (s' τ),
      HasDerivAt (deriv (fun z ↦ w z τ)) (-deriv (deriv (fun x ↦ Ts x τ)) (L - y)) y :=
    fun τ hτ y hy ↦ by
      have hLy : L - y ∈ Ioo (s τ) L := ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
      have heq : deriv (fun z ↦ w z τ) =ᶠ[𝓝 y] fun z ↦ deriv (fun x ↦ Ts x τ) (L - z) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz; exact (hw_d1 τ hτ z hz).deriv
      exact ((hsol.solid_diff2_space_interior τ (hsub hτ).1 (L - y) hLy).hasDerivAt.comp y
        (hrefl y)).congr_deriv (by ring) |>.congr_of_eventuallyEq heq
  have hw_dt_hd : ∀ τ ∈ Icc t₁ t₂, ∀ y ∈ Ioo 0 (s' τ),
      HasDerivAt (fun r ↦ w y r) (-deriv (fun r ↦ Ts (L - y) r) τ) τ := fun τ hτ y hy ↦ by
    have hLy : L - y ∈ Ioo (s τ) L := ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
    exact ((hasDerivAt_const τ M.meltingTemp).sub
      (hsol.solid_diff_time_interior τ (hsub hτ).1 (L - y) hLy).hasDerivAt).congr_deriv
      (zero_sub _)
  have hmap_int : MapsTo (fun p : ℝ × ℝ ↦ (L - p.1, p.2))
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s' p.2)}
      (openSolidDomain M.domainLength s) :=
    fun p hp ↦ ⟨(hsub hp.1).1, by dsimp [s', L] at hp ⊢; linarith [hp.2.2], by linarith [hp.2.1]⟩
  have hw_dxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun z ↦ w z p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s' p.2)} :=
    ((hsol.solid_deriv2_space_continuousOn_interior.comp
      hrefl_cont.continuousOn hmap_int).neg).congr
      fun p (hp : p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s' p.2)) ↦ (hw_d2 p.2 hp.1 p.1 hp.2).deriv
  have hw_dt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ w p.1 r) p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s' p.2)} :=
    ((hsol.solid_deriv_time_continuousOn_interior.comp
      hrefl_cont.continuousOn hmap_int).neg).congr
      fun p (hp : p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Ioo 0 (s' p.2)) ↦ (hw_dt_hd p.2 hp.1 p.1 hp.2).deriv
  have hw_heat : ∀ τ ∈ Icc t₁ t₂, ∀ y ∈ Ioo 0 (s' τ),
      deriv (fun r ↦ w y r) τ = M.solidDiffusivity * deriv (deriv (fun z ↦ w z τ)) y :=
    fun τ hτ y hy ↦ by
      have hLy : L - y ∈ Ioo (s τ) L := ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
      rw [(hw_dt_hd τ hτ y hy).deriv, (hw_d2 τ hτ y hy).deriv,
        hsol.solid_heat_eq τ (hsub hτ).1 (L - y) hLy]; ring
  have hw_dw_all : ∀ τ ∈ Icc t₁ t₂, ∀ y ∈ Icc 0 (s' τ),
      derivWithin (fun z ↦ w z τ) (Icc 0 (s' τ)) y =
        derivWithin (fun x ↦ Ts x τ) (Icc (s τ) L) (L - y) := fun τ hτ y hy ↦ by
    have hLy : L - y ∈ Icc (s τ) L := ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
    have hmaps : MapsTo (fun z ↦ L - z) (Icc 0 (s' τ)) (Icc (s τ) L) :=
      fun z hz ↦ ⟨by dsimp [s'] at hz; linarith [hz.2], by linarith [hz.1]⟩
    have hcomp := (hasDerivWithinAt_const y (Icc 0 (s' τ)) M.meltingTemp).sub
      ((hsol.solid_diffOn_space_compl τ (hsub hτ) (L - y) hLy).hasDerivWithinAt.comp y
        (hrefl y).hasDerivWithinAt hmaps)
    exact (hcomp.congr_deriv (by ring)).derivWithin (uniqueDiffOn_Icc (hs'_pos τ hτ) y hy)
  have hw_dw_int : ∀ τ ∈ Icc t₁ t₂, ∀ y ∈ Ioo 0 (s' τ),
      derivWithin (fun z ↦ w z τ) (Icc 0 (s' τ)) y = deriv (fun z ↦ w z τ) y :=
    fun τ hτ y hy ↦ by
      have hLy : L - y ∈ Ioo (s τ) L := ⟨by dsimp [s'] at hy; linarith [hy.2], by linarith [hy.1]⟩
      rw [hw_dw_all τ hτ y (Ioo_subset_Icc_self hy), (hw_d1 τ hτ y hy).deriv]
      exact hsol.solid_derivWithin_eq_deriv_interior (hsub hτ) hLy
  have hw_dw_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun z ↦ w z p.2) (Icc 0 (s' p.2)) p.1)
      {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s' p.2)} := by
    have hmap : MapsTo (fun p : ℝ × ℝ ↦ (L - p.1, p.2))
        {p : ℝ × ℝ | p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s' p.2)}
        {p : ℝ × ℝ | p.2 ∈ Ioi 0 \ J ∧ p.1 ∈ Icc (s p.2) M.domainLength} :=
      fun p hp ↦ ⟨hsub hp.1, by dsimp [s', L] at hp ⊢; linarith [hp.2.2], by linarith [hp.2.1]⟩
    exact (hsol.solid_derivWithin_space_continuousOn.comp hrefl_cont.continuousOn hmap).congr
      fun p (hp : p.2 ∈ Icc t₁ t₂ ∧ p.1 ∈ Icc 0 (s' p.2)) ↦
        hw_dw_all p.2 hp.1 p.1 hp.2
  have hcov_l1 : ∀ τ : ℝ, (∫ y in (0 : ℝ)..(s' τ), w y τ) =
      ∫ x in (s τ)..L, (M.meltingTemp - Ts x τ) := fun τ ↦ by
    have h := intervalIntegral.integral_comp_sub_left (fun x ↦ M.meltingTemp - Ts x τ) L
      (a := 0) (b := L - s τ)
    simpa only [s', w, sub_sub_cancel, sub_zero] using h
  have hcov_l2 : ∀ τ : ℝ, (∫ y in (0 : ℝ)..(s' τ), w y τ ^ 2) =
      ∫ x in (s τ)..L, (M.meltingTemp - Ts x τ) ^ 2 := fun τ ↦ by
    have h := intervalIntegral.integral_comp_sub_left (fun x ↦ (M.meltingTemp - Ts x τ) ^ 2) L
      (a := 0) (b := L - s τ)
    simpa only [s', w, sub_sub_cancel, sub_zero] using h
  obtain ⟨hl1, hl2_fn⟩ := moving_liquid_l1_and_l2_sub (w_fn := w) (α := M.solidDiffusivity) ht₁₂
    hs'_pos hs'_cont (fun τ hτ ↦ (hs'_hd τ hτ).differentiableAt) hs'_deriv_cont hw_cont hw_int
    (fun τ hτ y hy ↦ (hw_d1 τ hτ y hy).differentiableAt)
    (fun τ hτ y hy ↦ (hw_d2 τ hτ y hy).differentiableAt)
    (fun τ hτ y hy ↦ (hw_dt_hd τ hτ y hy).differentiableAt)
    hw_dxx_cont hw_dt_cont hw_heat hw_dw_int hw_dw_cont
  refine ⟨?_, ?_⟩
  · rw [hcov_l1 t₂, hcov_l1 t₁] at hl1; rw [hl1]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτm : τ ∈ Icc t₁ t₂ := uIcc_of_le ht₁₂.le ▸ hτ
    have hs'_nn := (hs'_pos τ hτm).le
    rw [hw_dw_all τ hτm (s' τ) ⟨hs'_nn, le_rfl⟩, hw_dw_all τ hτm 0 ⟨le_rfl, hs'_nn⟩]
    dsimp only [s', L]; rw [sub_sub_cancel, sub_zero, hsol.solid_right_neumann τ (hsub hτm)]; ring
  · have hl2 := hl2_fn M.solidDiffusivity_pos
    rw [hcov_l2 t₂, hcov_l2 t₁] at hl2; rw [hl2]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    have hτm : τ ∈ Icc t₁ t₂ := uIcc_of_le ht₁₂.le ▸ hτ
    have hs'_nn := (hs'_pos τ hτm).le
    have hdw_sq : (∫ y in (0 : ℝ)..(s' τ), derivWithin (fun z ↦ w z τ) (Icc 0 (s' τ)) y ^ 2) =
        ∫ x in (s τ)..L, derivWithin (fun u ↦ Ts u τ) (Icc (s τ) L) x ^ 2 := by
      have hcongr_y :
          (∫ y in (0 : ℝ)..(s' τ), derivWithin (fun z ↦ w z τ) (Icc 0 (s' τ)) y ^ 2) =
            ∫ y in (0 : ℝ)..(L - s τ),
              derivWithin (fun u ↦ Ts u τ) (Icc (s τ) L) (L - y) ^ 2 :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [hw_dw_all τ hτm y (uIcc_of_le hs'_nn ▸ hy)]
      rw [hcongr_y]
      have h := intervalIntegral.integral_comp_sub_left
        (fun x ↦ derivWithin (fun u ↦ Ts u τ) (Icc (s τ) L) x ^ 2) L (a := 0) (b := L - s τ)
      simpa only [sub_sub_cancel, sub_zero] using h
    rw [hdw_sq, hw_dw_all τ hτm 0 ⟨le_rfl, hs'_nn⟩]
    dsimp only [w, L]; rw [sub_zero, hsol.solid_right_neumann τ (hsub hτm)]; ring

end InteriorTruncation

end StefanProblem
