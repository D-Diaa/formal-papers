/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.DenefDriesTheory
public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion

import PaperLib.Analysis.AnalyticOMinimality.DenefDriesQE
import PaperLib.Analysis.AnalyticOMinimality.RestrictedAnalytic
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# O-Minimality of $\mathbb{R}_{\mathrm{an}}$

Proves first-order o-minimality on $\mathbb{R}$ for the extended restricted analytic language
`realExpansion Real.anDivInvFamily` and hence for `realExpansion Real.restrictedAnalyticFamily`.

Every unary term function of `Real.anDivInvFamily` is locally a quotient of real-analytic functions
on both one-sided neighborhoods of every $c \in \mathbb{R}$ as well as at $\pm\infty$ (via
$t \mapsto t^{-1}$ and $t \mapsto -t^{-1}$ on $\mathcal{N}_>(0)$). Such functions have constant sign
on one-sided neighborhoods of every point and at $\pm\infty$, so the set of points where the sign is
not locally constant is closed, bounded, and discrete, hence finite. Combined with Denef–van den
Dries quantifier elimination (`hasQuantifierElimination_realExpansionTheory_anDivInv`), every
definable subset of $\mathbb{R}$ has finite frontier and is therefore a finite union of points and
open intervals.

## Main results

* `FirstOrder.Language.isOMinimal_anDivInv_real`: `realExpansion Real.anDivInvFamily` is o-minimal
  on $\mathbb{R}$.
* `FirstOrder.Language.isOMinimal_restrictedAnalytic_real`:
  `realExpansion Real.restrictedAnalyticFamily` is o-minimal on $\mathbb{R}$.
-/

@[expose] public section

open Filter Topology

namespace FirstOrder.Language

section AnalyticOMinimality

private def IsOneSidedNhds (l : Filter ℝ) (c : ℝ) : Prop :=
  l = 𝓝[>] c ∨ l = 𝓝[<] c

private lemma IsOneSidedNhds.le_nhds {l : Filter ℝ} {c : ℝ} (hl : IsOneSidedNhds l c) :
    l ≤ 𝓝 c := by
  rcases hl with rfl | rfl <;> exact nhdsWithin_le_nhds

private lemma IsOneSidedNhds.neBot {l : Filter ℝ} {c : ℝ} (hl : IsOneSidedNhds l c) :
    l.NeBot := by
  rcases hl with rfl | rfl <;> infer_instance

private lemma IsOneSidedNhds.eventually_sub_pos_or_neg {l : Filter ℝ} {c : ℝ}
    (hl : IsOneSidedNhds l c) :
    (∀ᶠ x in l, 0 < x - c) ∨ (∀ᶠ x in l, x - c < 0) := by
  rcases hl with rfl | rfl
  · left
    exact Filter.mem_of_superset self_mem_nhdsWithin fun _ hx ↦ sub_pos.mpr hx
  · right
    exact Filter.mem_of_superset self_mem_nhdsWithin fun _ hx ↦ sub_neg.mpr hx

private lemma IsOneSidedNhds.eventually_sub_ne_zero {l : Filter ℝ} {c : ℝ}
    (hl : IsOneSidedNhds l c) :
    ∀ᶠ x in l, x - c ≠ 0 :=
  hl.eventually_sub_pos_or_neg.elim (fun h ↦ h.mono fun _ hx ↦ hx.ne')
    (fun h ↦ h.mono fun _ hx ↦ hx.ne)

private lemma IsOneSidedNhds.eventually_pow_const_sign {l : Filter ℝ} {c : ℝ}
    (hl : IsOneSidedNhds l c) (n : ℕ) :
    (∀ᶠ x in l, 0 < (x - c) ^ n) ∨ (∀ᶠ x in l, (x - c) ^ n < 0) := by
  rcases hl.eventually_sub_pos_or_neg with hpos | hneg
  · exact Or.inl (hpos.mono fun _ hx ↦ pow_pos hx n)
  · rcases Nat.even_or_odd n with hev | hodd
    · exact Or.inl (hneg.mono fun _ hx ↦ hev.pow_pos hx.ne)
    · exact Or.inr (hneg.mono fun _ hx ↦ hodd.pow_neg hx)

private lemma analyticAt_const_sign {l : Filter ℝ} {c : ℝ} (hl : IsOneSidedNhds l c)
    {u : ℝ → ℝ} (hu : AnalyticAt ℝ u c) :
    (∀ᶠ x in l, u x = 0) ∨ (∀ᶠ x in l, 0 < u x) ∨ (∀ᶠ x in l, u x < 0) := by
  by_cases h0 : ∀ᶠ x in 𝓝 c, u x = 0
  · exact Or.inl (h0.filter_mono hl.le_nhds)
  · obtain ⟨n, g, hg, hg0, hEq⟩ := hu.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr h0
    have hEq' : ∀ᶠ x in l, u x = (x - c) ^ n * g x :=
      (hEq.filter_mono hl.le_nhds).mono fun _ hx ↦ by simpa [smul_eq_mul] using hx
    have hg_sign : (∀ᶠ x in l, 0 < g x) ∨ (∀ᶠ x in l, g x < 0) := by
      rcases lt_or_gt_of_ne hg0 with hlt | hgt
      · exact Or.inr ((hg.continuousAt.eventually (Iio_mem_nhds hlt)).filter_mono hl.le_nhds)
      · exact Or.inl ((hg.continuousAt.eventually (Ioi_mem_nhds hgt)).filter_mono hl.le_nhds)
    rcases hl.eventually_pow_const_sign n with hp | hp <;> rcases hg_sign with hg' | hg'
    · exact Or.inr (Or.inl (by filter_upwards [hEq', hp, hg'] with x hx h1 h2; rw [hx]; positivity))
    · exact Or.inr (Or.inr (by
        filter_upwards [hEq', hp, hg'] with x hx h1 h2; rw [hx]; exact mul_neg_of_pos_of_neg h1 h2))
    · exact Or.inr (Or.inr (by
        filter_upwards [hEq', hp, hg'] with x hx h1 h2; rw [hx]; exact mul_neg_of_neg_of_pos h1 h2))
    · exact Or.inr (Or.inl (by
        filter_upwards [hEq', hp, hg'] with x hx h1 h2; rw [hx]; exact mul_pos_of_neg_of_neg h1 h2))

private def HasMeroGerm (l : Filter ℝ) (c : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ u v : ℝ → ℝ, AnalyticAt ℝ u c ∧ AnalyticAt ℝ v c ∧
    ∀ᶠ x in l, v x ≠ 0 ∧ f x = u x / v x

private lemma HasMeroGerm.const_sign {l : Filter ℝ} {c : ℝ} (hl : IsOneSidedNhds l c)
    {f : ℝ → ℝ} (hf : HasMeroGerm l c f) :
    (∀ᶠ x in l, f x = 0) ∨ (∀ᶠ x in l, 0 < f x) ∨ (∀ᶠ x in l, f x < 0) := by
  obtain ⟨u, v, hu, hv, huv⟩ := hf
  have hv_sign : (∀ᶠ x in l, 0 < v x) ∨ (∀ᶠ x in l, v x < 0) := by
    rcases analyticAt_const_sign hl hv with hv0 | hvp | hvn
    · exfalso
      have hbad : ∀ᶠ x in l, False := by
        filter_upwards [huv, hv0] with x hx1 hx2; exact hx1.1 hx2
      exact hl.neBot.ne (Filter.eventually_false_iff_eq_bot.mp hbad)
    · exact Or.inl hvp
    · exact Or.inr hvn
  rcases analyticAt_const_sign hl hu with hu0 | hup | hun
  · left
    filter_upwards [huv, hu0] with x hx h0
    rw [hx.2, h0, zero_div]
  · rcases hv_sign with hvp | hvn
    · exact Or.inr (Or.inl (by
        filter_upwards [huv, hup, hvp] with x hx h1 h2; rw [hx.2]; exact div_pos h1 h2))
    · exact Or.inr (Or.inr (by
        filter_upwards [huv, hup, hvn] with x hx h1 h2
        rw [hx.2]; exact div_neg_of_pos_of_neg h1 h2))
  · rcases hv_sign with hvp | hvn
    · exact Or.inr (Or.inr (by
        filter_upwards [huv, hun, hvp] with x hx h1 h2
        rw [hx.2]; exact div_neg_of_neg_of_pos h1 h2))
    · exact Or.inr (Or.inl (by
        filter_upwards [huv, hun, hvn] with x hx h1 h2
        rw [hx.2]; exact div_pos_of_neg_of_neg h1 h2))

private lemma hasMeroGerm_const (l : Filter ℝ) (c r : ℝ) :
    HasMeroGerm l c (fun _ ↦ r) :=
  ⟨fun _ ↦ r, fun _ ↦ 1, analyticAt_const, analyticAt_const,
    Eventually.of_forall fun _ ↦ ⟨one_ne_zero, (div_one r).symm⟩⟩

private lemma hasMeroGerm_of_analyticAt {l : Filter ℝ} {c : ℝ} {f : ℝ → ℝ}
    (hf : AnalyticAt ℝ f c) : HasMeroGerm l c f :=
  ⟨f, fun _ ↦ 1, hf, analyticAt_const,
    Eventually.of_forall fun x ↦ ⟨one_ne_zero, (div_one (f x)).symm⟩⟩

private lemma HasMeroGerm.add {l : Filter ℝ} {c : ℝ} {f g : ℝ → ℝ}
    (hf : HasMeroGerm l c f) (hg : HasMeroGerm l c g) :
    HasMeroGerm l c (fun x ↦ f x + g x) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, h₁⟩ := hf
  obtain ⟨u₂, v₂, hu₂, hv₂, h₂⟩ := hg
  refine ⟨fun x ↦ u₁ x * v₂ x + u₂ x * v₁ x, fun x ↦ v₁ x * v₂ x,
    (hu₁.mul hv₂).add (hu₂.mul hv₁), hv₁.mul hv₂, ?_⟩
  filter_upwards [h₁, h₂] with x ⟨hv1, hf1⟩ ⟨hv2, hg2⟩
  exact ⟨mul_ne_zero hv1 hv2, by rw [hf1, hg2, div_add_div _ _ hv1 hv2]; ring⟩

private lemma HasMeroGerm.neg {l : Filter ℝ} {c : ℝ} {f : ℝ → ℝ}
    (hf : HasMeroGerm l c f) : HasMeroGerm l c (fun x ↦ -f x) := by
  obtain ⟨u, v, hu, hv, h⟩ := hf
  refine ⟨fun x ↦ -u x, v, hu.neg, hv, ?_⟩
  filter_upwards [h] with x ⟨hv0, hfx⟩
  exact ⟨hv0, by rw [hfx, neg_div]⟩

private lemma HasMeroGerm.sub {l : Filter ℝ} {c : ℝ} {f g : ℝ → ℝ}
    (hf : HasMeroGerm l c f) (hg : HasMeroGerm l c g) :
    HasMeroGerm l c (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private lemma HasMeroGerm.mul {l : Filter ℝ} {c : ℝ} {f g : ℝ → ℝ}
    (hf : HasMeroGerm l c f) (hg : HasMeroGerm l c g) :
    HasMeroGerm l c (fun x ↦ f x * g x) := by
  obtain ⟨u₁, v₁, hu₁, hv₁, h₁⟩ := hf
  obtain ⟨u₂, v₂, hu₂, hv₂, h₂⟩ := hg
  refine ⟨fun x ↦ u₁ x * u₂ x, fun x ↦ v₁ x * v₂ x, hu₁.mul hu₂, hv₁.mul hv₂, ?_⟩
  filter_upwards [h₁, h₂] with x ⟨hv1, hf1⟩ ⟨hv2, hg2⟩
  exact ⟨mul_ne_zero hv1 hv2, by rw [hf1, hg2, div_mul_div_comm]⟩

private lemma HasMeroGerm.inv {l : Filter ℝ} {c : ℝ} (hl : IsOneSidedNhds l c)
    {f : ℝ → ℝ} (hf : HasMeroGerm l c f) :
    HasMeroGerm l c (fun x ↦ (f x)⁻¹) := by
  rcases hf.const_sign hl with h0 | hpos | hneg
  · refine ⟨fun _ ↦ 0, fun _ ↦ 1, analyticAt_const, analyticAt_const, ?_⟩
    filter_upwards [h0] with x hx
    exact ⟨one_ne_zero, by simp [hx]⟩
  · obtain ⟨u, v, hu, hv, huv⟩ := hf
    refine ⟨v, u, hv, hu, ?_⟩
    filter_upwards [huv, hpos] with x ⟨hv0, hfx⟩ hp
    have hu0 : u x ≠ 0 := by intro h; rw [h, zero_div] at hfx; linarith
    exact ⟨hu0, by rw [hfx, inv_div]⟩
  · obtain ⟨u, v, hu, hv, huv⟩ := hf
    refine ⟨v, u, hv, hu, ?_⟩
    filter_upwards [huv, hneg] with x ⟨hv0, hfx⟩ hn
    have hu0 : u x ≠ 0 := by intro h; rw [h, zero_div] at hfx; linarith
    exact ⟨hu0, by rw [hfx, inv_div]⟩

private lemma HasMeroGerm.eventually_le_or_gt {l : Filter ℝ} {c : ℝ} (hl : IsOneSidedNhds l c)
    {f g : ℝ → ℝ} (hf : HasMeroGerm l c f) (hg : HasMeroGerm l c g) :
    (∀ᶠ x in l, f x ≤ g x) ∨ (∀ᶠ x in l, g x < f x) := by
  rcases (hg.sub hf).const_sign hl with h0 | hpos | hneg
  · exact Or.inl (h0.mono fun x hx ↦ by linarith)
  · exact Or.inl (hpos.mono fun x hx ↦ by linarith)
  · exact Or.inr (hneg.mono fun x hx ↦ by linarith)

private lemma HasMeroGerm.restrictedDiv {l : Filter ℝ} {c : ℝ} (hl : IsOneSidedNhds l c)
    {f g : ℝ → ℝ} (hf : HasMeroGerm l c f) (hg : HasMeroGerm l c g) :
    HasMeroGerm l c (fun x ↦ Real.restrictedDivFun ![f x, g x]) := by
  have hcond : (∀ᶠ x in l, |f x| ≤ |g x| ∧ g x ≠ 0) ∨
      (∀ᶠ x in l, ¬ (|f x| ≤ |g x| ∧ g x ≠ 0)) := by
    rcases hg.const_sign hl with hg0 | hgp | hgn
    · exact Or.inr (hg0.mono fun x hx h ↦ h.2 hx)
    · rcases hf.eventually_le_or_gt hl hg with hhi | hhi
      · rcases hg.neg.eventually_le_or_gt hl hf with hlo | hlo
        · exact Or.inl (by
            filter_upwards [hgp, hhi, hlo] with x hgx h1 h2
            exact ⟨by rw [abs_of_pos hgx, abs_le]; exact ⟨h2, h1⟩, hgx.ne'⟩)
        · exact Or.inr (by
            filter_upwards [hgp, hlo] with x hgx h2 hbad
            have hle := hbad.1; rw [abs_of_pos hgx, abs_le] at hle; linarith)
      · exact Or.inr (by
          filter_upwards [hgp, hhi] with x hgx h1 hbad
          have hle := hbad.1; rw [abs_of_pos hgx, abs_le] at hle; linarith)
    · rcases hf.eventually_le_or_gt hl hg.neg with hhi | hhi
      · rcases hg.eventually_le_or_gt hl hf with hlo | hlo
        · exact Or.inl (by
            filter_upwards [hgn, hhi, hlo] with x hgx h1 h2
            exact ⟨by rw [abs_of_neg hgx, abs_le]; exact ⟨by linarith, h1⟩, hgx.ne⟩)
        · exact Or.inr (by
            filter_upwards [hgn, hlo] with x hgx h2 hbad
            have hle := hbad.1; rw [abs_of_neg hgx, abs_le] at hle; linarith)
      · exact Or.inr (by
          filter_upwards [hgn, hhi] with x hgx h1 hbad
          have hle := hbad.1; rw [abs_of_neg hgx, abs_le] at hle; linarith)
  rcases hcond with hin | hout
  · obtain ⟨u, v, hu, hv, huv⟩ := hf.mul (hg.inv hl)
    refine ⟨u, v, hu, hv, ?_⟩
    filter_upwards [hin, huv] with x hix ⟨hv0, hmul⟩
    refine ⟨hv0, ?_⟩
    rw [← hmul, ← div_eq_mul_inv]
    change (if |f x| ≤ |g x| ∧ g x ≠ 0 then f x / g x else 0) = f x / g x
    simp [hix]
  · refine ⟨fun _ ↦ 0, fun _ ↦ 1, analyticAt_const, analyticAt_const, ?_⟩
    filter_upwards [hout] with x hox
    refine ⟨one_ne_zero, ?_⟩
    rw [zero_div]
    change (if |f x| ≤ |g x| ∧ g x ≠ 0 then f x / g x else 0) = 0
    simp [hox]

private lemma HasMeroGerm.exists_analyticAt_of_abs_le_one {l : Filter ℝ} {c : ℝ}
    (hl : IsOneSidedNhds l c) {f : ℝ → ℝ} (hf : HasMeroGerm l c f)
    (hbdd : ∀ᶠ x in l, -1 ≤ f x ∧ f x ≤ 1) :
    ∃ h : ℝ → ℝ, AnalyticAt ℝ h c ∧ (-1 ≤ h c ∧ h c ≤ 1) ∧ ∀ᶠ x in l, f x = h x := by
  have _ := hl.neBot
  obtain ⟨u, v, hu, hv, huv⟩ := hf
  have hv_nz : ¬ ∀ᶠ x in 𝓝 c, v x = 0 := by
    intro h0
    have hbad : ∀ᶠ x in l, False := by
      filter_upwards [huv, h0.filter_mono hl.le_nhds] with x hx1 hx2; exact hx1.1 hx2
    exact hl.neBot.ne (Filter.eventually_false_iff_eq_bot.mp hbad)
  by_cases hu0 : ∀ᶠ x in 𝓝 c, u x = 0
  · refine ⟨fun _ ↦ 0, analyticAt_const, ⟨by norm_num, by norm_num⟩, ?_⟩
    filter_upwards [huv, hu0.filter_mono hl.le_nhds] with x hx h0
    rw [hx.2, h0, zero_div]
  · obtain ⟨n, gu, hgu, hgu0, hu_eq⟩ := hu.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hu0
    obtain ⟨m, gv, hgv, hgv0, hv_eq⟩ := hv.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hv_nz
    have hmn : m ≤ n := by
      by_contra hlt
      push Not at hlt
      have hsub_pos : 0 < m - n := Nat.sub_pos_of_lt hlt
      have hineq : ∀ᶠ x in l, |gu x / gv x| ≤ |x - c| ^ (m - n) := by
        filter_upwards [huv, hbdd, hu_eq.filter_mono hl.le_nhds,
          hv_eq.filter_mono hl.le_nhds, hl.eventually_sub_ne_zero] with x hx hbd hux hvx hxc
        have hfx : |f x| ≤ 1 := abs_le.mpr hbd
        have hgx : gv x ≠ 0 := by
          intro h; rw [h, smul_zero] at hvx; exact hx.1 hvx
        have hu_mul : u x = (x - c) ^ n * gu x := by simpa [smul_eq_mul] using hux
        have hv_mul : v x = (x - c) ^ m * gv x := by simpa [smul_eq_mul] using hvx
        have hpow : (x - c) ^ m = (x - c) ^ n * (x - c) ^ (m - n) := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        have hdiv : f x = (gu x / gv x) / (x - c) ^ (m - n) := by
          rw [hx.2, hu_mul, hv_mul, hpow]
          have hpn : (x - c) ^ n ≠ 0 := pow_ne_zero n hxc
          have hpmn : (x - c) ^ (m - n) ≠ 0 := pow_ne_zero (m - n) hxc
          field_simp [hpn, hpmn, hgx]
        rw [hdiv, abs_div, abs_pow, div_le_one (pow_pos (abs_pos.mpr hxc) (m - n))] at hfx
        exact hfx
      have ht1 : Tendsto (fun x ↦ |gu x / gv x|) l (𝓝 |gu c / gv c|) :=
        (((hgu.div hgv hgv0).continuousAt).abs.tendsto).mono_left hl.le_nhds
      have ht2 : Tendsto (fun x ↦ |x - c| ^ (m - n)) l (𝓝 (|c - c| ^ (m - n))) := by
        have hc : ContinuousAt (fun x : ℝ ↦ |x - c| ^ (m - n)) c := by fun_prop
        exact hc.tendsto.mono_left hl.le_nhds
      have hle0 : |gu c / gv c| ≤ 0 := by
        have hle := le_of_tendsto_of_tendsto ht1 ht2 hineq
        simpa [sub_self, abs_zero, zero_pow hsub_pos.ne'] using hle
      have hzero : gu c / gv c = 0 := abs_nonpos_iff.mp hle0
      exact div_ne_zero hgu0 hgv0 hzero
    let h : ℝ → ℝ := fun x ↦ (x - c) ^ (n - m) * (gu x / gv x)
    have hh_an : AnalyticAt ℝ h c :=
      ((analyticAt_id.sub analyticAt_const).pow (n - m)).mul (hgu.div hgv hgv0)
    have hh_eq : ∀ᶠ x in l, f x = h x := by
      filter_upwards [huv, hu_eq.filter_mono hl.le_nhds,
        hv_eq.filter_mono hl.le_nhds, hl.eventually_sub_ne_zero] with x hx hux hvx hxc
      have hgx : gv x ≠ 0 := by
        intro h0; rw [h0, smul_zero] at hvx; exact hx.1 hvx
      have hu_mul : u x = (x - c) ^ n * gu x := by simpa [smul_eq_mul] using hux
      have hv_mul : v x = (x - c) ^ m * gv x := by simpa [smul_eq_mul] using hvx
      have hpow : (x - c) ^ n = (x - c) ^ m * (x - c) ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_of_le hmn]
      rw [hx.2, hu_mul, hv_mul, hpow]
      dsimp only [h]
      have hpm : (x - c) ^ m ≠ 0 := pow_ne_zero m hxc
      field_simp [hpm, hgx]
    have hh_lim : Tendsto h l (𝓝 (h c)) := hh_an.continuousAt.tendsto.mono_left hl.le_nhds
    have hlow : -1 ≤ h c := ge_of_tendsto hh_lim (by
      filter_upwards [hbdd, hh_eq] with x hbd heq; rw [← heq]; exact hbd.1)
    have hhigh : h c ≤ 1 := le_of_tendsto hh_lim (by
      filter_upwards [hbdd, hh_eq] with x hbd heq; rw [← heq]; exact hbd.2)
    exact ⟨h, hh_an, ⟨hlow, hhigh⟩, hh_eq⟩

private lemma HasMeroGerm.comp_restrictedAnalytic {l : Filter ℝ} {c : ℝ}
    (hl : IsOneSidedNhds l c) {k : ℕ} {G : (Fin k → ℝ) → ℝ}
    (hG : AnalyticOnNhd ℝ G (Real.unitCube k))
    {fs : Fin k → ℝ → ℝ} (hfs : ∀ i, HasMeroGerm l c (fs i)) :
    HasMeroGerm l c (fun x ↦ (Real.unitCube k).indicator G (fun i ↦ fs i x)) := by
  have hcoord : ∀ i : Fin k,
      (∀ᶠ x in l, -1 ≤ fs i x ∧ fs i x ≤ 1) ∨
      (∀ᶠ x in l, ¬ (-1 ≤ fs i x ∧ fs i x ≤ 1)) := fun i ↦ by
    rcases (hfs i).eventually_le_or_gt hl (hasMeroGerm_const l c 1) with hhi | hhi
    · rcases (hasMeroGerm_const l c (-1)).eventually_le_or_gt hl (hfs i) with hlo | hlo
      · exact Or.inl (by filter_upwards [hlo, hhi] with x h1 h2; exact ⟨h1, h2⟩)
      · exact Or.inr (hlo.mono fun x hx hbad ↦ not_le.mpr hx hbad.1)
    · exact Or.inr (hhi.mono fun x hx hbad ↦ not_le.mpr hx hbad.2)
  by_cases hall : ∀ i : Fin k, ∀ᶠ x in l, -1 ≤ fs i x ∧ fs i x ≤ 1
  · have hex : ∀ i : Fin k,
        ∃ h : ℝ → ℝ, AnalyticAt ℝ h c ∧ (-1 ≤ h c ∧ h c ≤ 1) ∧ ∀ᶠ x in l, fs i x = h x :=
      fun i ↦ (hfs i).exists_analyticAt_of_abs_le_one hl (hall i)
    choose hs hhs_an hhs_bd hhs_eq using hex
    let H : ℝ → Fin k → ℝ := fun x i ↦ hs i x
    have hH_an : AnalyticAt ℝ H c := analyticAt_pi_iff.mpr hhs_an
    have hHc : H c ∈ Real.unitCube k := Real.mem_unitCube_iff.mpr hhs_bd
    have hcomp_an : AnalyticAt ℝ (G ∘ H) c := (hG (H c) hHc).comp hH_an
    refine ⟨G ∘ H, fun _ ↦ 1, hcomp_an, analyticAt_const, ?_⟩
    have hcube : ∀ᶠ x in l, (fun i ↦ fs i x) ∈ Real.unitCube k := by
      have hall' : ∀ᶠ x in l, ∀ i : Fin k, -1 ≤ fs i x ∧ fs i x ≤ 1 :=
        eventually_all.mpr hall
      exact hall'.mono fun x hx ↦ Real.mem_unitCube_iff.mpr hx
    have hHeq : ∀ᶠ x in l, (fun i ↦ fs i x) = H x := by
      have hall' : ∀ᶠ x in l, ∀ i : Fin k, fs i x = hs i x :=
        eventually_all.mpr hhs_eq
      exact hall'.mono fun x hx ↦ funext hx
    filter_upwards [hcube, hHeq] with x hxc hxeq
    refine ⟨one_ne_zero, ?_⟩
    rw [div_one, Set.indicator_of_mem hxc, hxeq, Function.comp_apply]
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp hall
    have hout : ∀ᶠ x in l, ¬ (-1 ≤ fs i₀ x ∧ fs i₀ x ≤ 1) :=
      (hcoord i₀).resolve_left hi₀
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, analyticAt_const, analyticAt_const, ?_⟩
    filter_upwards [hout] with x hox
    refine ⟨one_ne_zero, ?_⟩
    rw [zero_div]
    exact Set.indicator_of_notMem (fun hmem ↦ hox (Real.mem_unitCube_iff.mp hmem i₀)) G

private def IsPiecewiseMero (f : ℝ → ℝ) : Prop :=
  (∀ c : ℝ, HasMeroGerm (𝓝[>] c) c f ∧ HasMeroGerm (𝓝[<] c) c f) ∧
  HasMeroGerm (𝓝[>] 0) 0 (fun t ↦ f t⁻¹) ∧
  HasMeroGerm (𝓝[>] 0) 0 (fun t ↦ f (-t⁻¹))

private lemma isPiecewiseMero_id : IsPiecewiseMero id := by
  refine ⟨fun c ↦ ⟨hasMeroGerm_of_analyticAt analyticAt_id,
      hasMeroGerm_of_analyticAt analyticAt_id⟩, ?_, ?_⟩
  · refine ⟨fun _ ↦ 1, id, analyticAt_const, analyticAt_id,
      Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ ⟨ht.ne', by simp [one_div]⟩⟩
  · refine ⟨fun _ ↦ -1, id, analyticAt_const, analyticAt_id,
      Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ ⟨ht.ne', by simp [neg_div, one_div]⟩⟩

private lemma isPiecewiseMero_const (r : ℝ) : IsPiecewiseMero (fun _ ↦ r) :=
  ⟨fun c ↦ ⟨hasMeroGerm_const _ c r, hasMeroGerm_const _ c r⟩,
    hasMeroGerm_const _ 0 r, hasMeroGerm_const _ 0 r⟩

private lemma IsPiecewiseMero.add {f g : ℝ → ℝ} (hf : IsPiecewiseMero f) (hg : IsPiecewiseMero g) :
    IsPiecewiseMero (fun x ↦ f x + g x) :=
  ⟨fun c ↦ ⟨(hf.1 c).1.add (hg.1 c).1, (hf.1 c).2.add (hg.1 c).2⟩,
    hf.2.1.add hg.2.1, hf.2.2.add hg.2.2⟩

private lemma IsPiecewiseMero.sub {f g : ℝ → ℝ} (hf : IsPiecewiseMero f) (hg : IsPiecewiseMero g) :
    IsPiecewiseMero (fun x ↦ f x - g x) :=
  ⟨fun c ↦ ⟨(hf.1 c).1.sub (hg.1 c).1, (hf.1 c).2.sub (hg.1 c).2⟩,
    hf.2.1.sub hg.2.1, hf.2.2.sub hg.2.2⟩

private lemma IsPiecewiseMero.mul {f g : ℝ → ℝ} (hf : IsPiecewiseMero f) (hg : IsPiecewiseMero g) :
    IsPiecewiseMero (fun x ↦ f x * g x) :=
  ⟨fun c ↦ ⟨(hf.1 c).1.mul (hg.1 c).1, (hf.1 c).2.mul (hg.1 c).2⟩,
    hf.2.1.mul hg.2.1, hf.2.2.mul hg.2.2⟩

private lemma IsPiecewiseMero.apply_anDivInv {k : ℕ} {g : (Fin k → ℝ) → ℝ}
    (hg : g ∈ Real.anDivInvFamily k) {fs : Fin k → ℝ → ℝ} (hfs : ∀ i, IsPiecewiseMero (fs i)) :
    IsPiecewiseMero (fun x ↦ g (fun i ↦ fs i x)) := by
  have hstep : ∀ {l : Filter ℝ} {c : ℝ}, IsOneSidedNhds l c →
      ∀ (gs : Fin k → ℝ → ℝ), (∀ i, HasMeroGerm l c (gs i)) →
        HasMeroGerm l c (fun x ↦ g (fun i ↦ gs i x)) := by
    intro l c hl gs hgs
    rcases hg with hg_an | hg_ex
    · obtain ⟨G, hG, rfl⟩ := hg_an
      exact HasMeroGerm.comp_restrictedAnalytic hl hG hgs
    · rcases k with _ | _ | _ | k
      · exact hg_ex.elim
      · have hge : g = Real.invUnaryFun := hg_ex
        subst hge
        exact (hgs 0).inv hl
      · have hge : g = Real.restrictedDivFun := hg_ex
        subst hge
        have heq : (fun x ↦ Real.restrictedDivFun (fun i ↦ gs i x)) =
            (fun x ↦ Real.restrictedDivFun ![gs 0 x, gs 1 x]) := by
          funext x; congr 1; ext i; fin_cases i <;> rfl
        rw [heq]
        exact (hgs 0).restrictedDiv hl (hgs 1)
      · exact hg_ex.elim
  exact ⟨fun c ↦ ⟨hstep (Or.inl rfl) fs (fun i ↦ (hfs i).1 c |>.1),
      hstep (Or.inr rfl) fs (fun i ↦ (hfs i).1 c |>.2)⟩,
    hstep (Or.inl rfl) (fun i t ↦ fs i t⁻¹) (fun i ↦ (hfs i).2.1),
    hstep (Or.inl rfl) (fun i t ↦ fs i (-t⁻¹)) (fun i ↦ (hfs i).2.2)⟩

private lemma isPiecewiseMero_of_isTermFun {f : (Fin 1 → ℝ) → ℝ}
    (hf : IsTermFun Real.anDivInvFamily f) :
    IsPiecewiseMero (fun t : ℝ ↦ f ![t]) := by
  induction hf with
  | proj i =>
    fin_cases i
    exact isPiecewiseMero_id
  | const r => exact isPiecewiseMero_const r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | apply g hg _ _ ih => exact IsPiecewiseMero.apply_anDivInv hg ih

private def badSet (f : ℝ → ℝ) : Set ℝ :=
  {c : ℝ | ¬ ((∀ᶠ x in 𝓝 c, f x = 0) ∨ (∀ᶠ x in 𝓝 c, 0 < f x) ∨ (∀ᶠ x in 𝓝 c, f x < 0))}

private lemma isClosed_badSet (f : ℝ → ℝ) : IsClosed (badSet f) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro c hc
  change ¬ ¬ ((∀ᶠ x in 𝓝 c, f x = 0) ∨ (∀ᶠ x in 𝓝 c, 0 < f x) ∨ (∀ᶠ x in 𝓝 c, f x < 0)) at hc
  rw [not_not] at hc
  rcases hc with h | h | h
  · exact h.eventually_nhds.mono fun _ hy ↦ not_not.mpr (Or.inl hy)
  · exact h.eventually_nhds.mono fun _ hy ↦ not_not.mpr (Or.inr (Or.inl hy))
  · exact h.eventually_nhds.mono fun _ hy ↦ not_not.mpr (Or.inr (Or.inr hy))

private lemma exists_nhdsGT_pos_of_eventually {c : ℝ} {Q : ℝ → Prop}
    (hQ : ∀ᶠ t in 𝓝[>] c, Q t) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo c (c + δ), Q t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hQ
  obtain ⟨δ, hδ, hδQ⟩ := hQ
  refine ⟨δ, hδ, fun t ht ↦ hδQ ?_ ht.1⟩
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
  linarith [ht.2]

private lemma exists_nhdsLT_pos_of_eventually {c : ℝ} {Q : ℝ → Prop}
    (hQ : ∀ᶠ t in 𝓝[<] c, Q t) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (c - δ) c, Q t := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hQ
  obtain ⟨δ, hδ, hδQ⟩ := hQ
  refine ⟨δ, hδ, fun t ht ↦ hδQ ?_ ht.2⟩
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
  linarith [ht.1]

private lemma not_mem_badSet_of_open_const_sign {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hsign : (∀ x ∈ U, f x = 0) ∨ (∀ x ∈ U, 0 < f x) ∨ (∀ x ∈ U, f x < 0)) :
    ∀ x ∈ U, x ∉ badSet f := fun x hx hbad ↦ by
  rcases hsign with h | h | h
  · exact hbad (Or.inl (Filter.mem_of_superset (hU.mem_nhds hx) h))
  · exact hbad (Or.inr (Or.inl (Filter.mem_of_superset (hU.mem_nhds hx) h)))
  · exact hbad (Or.inr (Or.inr (Filter.mem_of_superset (hU.mem_nhds hx) h)))

private lemma IsPiecewiseMero.finite_badSet {f : ℝ → ℝ} (hf : IsPiecewiseMero f) :
    (badSet f).Finite := by
  have hex_top : ∃ M : ℝ, ∀ c > M, c ∉ badSet f := by
    have hfrom : ∀ (P : ℝ → Prop), (∀ᶠ t in 𝓝[>] (0 : ℝ), P (f t⁻¹)) →
        ∃ M : ℝ, ∀ x ∈ Set.Ioi M, P (f x) := fun P hP ↦ by
      obtain ⟨δ, hδ, hδP⟩ := exists_nhdsGT_pos_of_eventually hP
      refine ⟨δ⁻¹, fun x hx ↦ ?_⟩
      have hx0 : 0 < x := (inv_pos.mpr hδ).trans hx
      have hres := hδP x⁻¹ ⟨inv_pos.mpr hx0, by
        rw [zero_add]; exact (inv_lt_comm₀ hx0 hδ).mpr hx⟩
      simpa only [inv_inv] using hres
    rcases hf.2.1.const_sign (Or.inl rfl) with h | h | h
    · obtain ⟨M, hM⟩ := hfrom (· = 0) h
      exact ⟨M, not_mem_badSet_of_open_const_sign isOpen_Ioi (Or.inl hM)⟩
    · obtain ⟨M, hM⟩ := hfrom (0 < ·) h
      exact ⟨M, not_mem_badSet_of_open_const_sign isOpen_Ioi (Or.inr (Or.inl hM))⟩
    · obtain ⟨M, hM⟩ := hfrom (· < 0) h
      exact ⟨M, not_mem_badSet_of_open_const_sign isOpen_Ioi (Or.inr (Or.inr hM))⟩
  have hex_bot : ∃ M : ℝ, ∀ c < M, c ∉ badSet f := by
    have hfrom : ∀ (P : ℝ → Prop), (∀ᶠ t in 𝓝[>] (0 : ℝ), P (f (-t⁻¹))) →
        ∃ M : ℝ, ∀ x ∈ Set.Iio M, P (f x) := fun P hP ↦ by
      obtain ⟨δ, hδ, hδP⟩ := exists_nhdsGT_pos_of_eventually hP
      refine ⟨-δ⁻¹, fun x hx ↦ ?_⟩
      have hpos : 0 < -x := neg_pos.mpr (hx.trans (neg_neg_of_pos (inv_pos.mpr hδ)))
      have hres := hδP (-x)⁻¹ ⟨inv_pos.mpr hpos, by
        rw [zero_add]
        exact (inv_lt_comm₀ hpos hδ).mpr (by change x < -δ⁻¹ at hx; linarith)⟩
      simpa only [inv_inv, neg_neg] using hres
    rcases hf.2.2.const_sign (Or.inl rfl) with h | h | h
    · obtain ⟨M, hM⟩ := hfrom (· = 0) h
      exact ⟨M, not_mem_badSet_of_open_const_sign isOpen_Iio (Or.inl hM)⟩
    · obtain ⟨M, hM⟩ := hfrom (0 < ·) h
      exact ⟨M, not_mem_badSet_of_open_const_sign isOpen_Iio (Or.inr (Or.inl hM))⟩
    · obtain ⟨M, hM⟩ := hfrom (· < 0) h
      exact ⟨M, not_mem_badSet_of_open_const_sign isOpen_Iio (Or.inr (Or.inr hM))⟩
  obtain ⟨M₁, hM₁⟩ := hex_top
  obtain ⟨M₂, hM₂⟩ := hex_bot
  have hsub : badSet f ⊆ Set.Icc M₂ M₁ := fun c hc ↦
    ⟨not_lt.mp fun hlt ↦ hM₂ c hlt hc, not_lt.mp fun hgt ↦ hM₁ c hgt hc⟩
  have hcompact : IsCompact (badSet f) :=
    isCompact_Icc.of_isClosed_subset (isClosed_badSet f) hsub
  have hdisc : IsDiscrete (badSet f) := by
    rw [isDiscrete_iff_nhdsWithin]
    intro c hc
    have hR : ∃ δ₁ > 0, ∀ x ∈ Set.Ioo c (c + δ₁), x ∉ badSet f := by
      rcases (hf.1 c).1.const_sign (Or.inl rfl) with h | h | h
      · obtain ⟨δ, hδ, hP⟩ := exists_nhdsGT_pos_of_eventually h
        exact ⟨δ, hδ, not_mem_badSet_of_open_const_sign isOpen_Ioo (Or.inl hP)⟩
      · obtain ⟨δ, hδ, hP⟩ := exists_nhdsGT_pos_of_eventually h
        exact ⟨δ, hδ, not_mem_badSet_of_open_const_sign isOpen_Ioo (Or.inr (Or.inl hP))⟩
      · obtain ⟨δ, hδ, hP⟩ := exists_nhdsGT_pos_of_eventually h
        exact ⟨δ, hδ, not_mem_badSet_of_open_const_sign isOpen_Ioo (Or.inr (Or.inr hP))⟩
    have hL : ∃ δ₂ > 0, ∀ x ∈ Set.Ioo (c - δ₂) c, x ∉ badSet f := by
      rcases (hf.1 c).2.const_sign (Or.inr rfl) with h | h | h
      · obtain ⟨δ, hδ, hP⟩ := exists_nhdsLT_pos_of_eventually h
        exact ⟨δ, hδ, not_mem_badSet_of_open_const_sign isOpen_Ioo (Or.inl hP)⟩
      · obtain ⟨δ, hδ, hP⟩ := exists_nhdsLT_pos_of_eventually h
        exact ⟨δ, hδ, not_mem_badSet_of_open_const_sign isOpen_Ioo (Or.inr (Or.inl hP))⟩
      · obtain ⟨δ, hδ, hP⟩ := exists_nhdsLT_pos_of_eventually h
        exact ⟨δ, hδ, not_mem_badSet_of_open_const_sign isOpen_Ioo (Or.inr (Or.inr hP))⟩
    obtain ⟨δ₁, hδ₁, hR⟩ := hR
    obtain ⟨δ₂, hδ₂, hL⟩ := hL
    refine le_antisymm (le_pure_iff.mpr ?_) (pure_le_nhdsWithin hc)
    refine Filter.mem_of_superset (inter_mem_nhdsWithin (badSet f)
      (Ioo_mem_nhds (sub_lt_self c hδ₂) (lt_add_of_pos_right c hδ₁))) ?_
    rintro x ⟨hxbad, ⟨hx1, hx2⟩⟩
    rcases lt_trichotomy x c with hlt | rfl | hgt
    · exact (hL x ⟨hx1, hlt⟩ hxbad).elim
    · rfl
    · exact (hR x ⟨hgt, hx2⟩ hxbad).elim
  exact hcompact.finite hdisc

private lemma frontier_sublevel_subset_badSet (f g : ℝ → ℝ) :
    frontier {t : ℝ | f t ≤ g t} ⊆ badSet (fun t ↦ g t - f t) := by
  intro c hc hnot
  change (∀ᶠ x in 𝓝 c, g x - f x = 0) ∨ (∀ᶠ x in 𝓝 c, 0 < g x - f x) ∨
    (∀ᶠ x in 𝓝 c, g x - f x < 0) at hnot
  rcases hnot with h0 | hpos | hneg
  · have hint : c ∈ interior {t : ℝ | f t ≤ g t} :=
      mem_interior_iff_mem_nhds.mpr (h0.mono fun x hx ↦ by linarith)
    exact hc.2 hint
  · have hint : c ∈ interior {t : ℝ | f t ≤ g t} :=
      mem_interior_iff_mem_nhds.mpr (hpos.mono fun x hx ↦ by linarith)
    exact hc.2 hint
  · have hnotcl : c ∉ closure {t : ℝ | f t ≤ g t} := by
      rw [mem_closure_iff_frequently, Filter.not_frequently]
      exact hneg.mono fun x hx hle ↦ by change f x ≤ g x at hle; linarith
    exact hnotcl hc.1

private lemma finite_frontier_of_isQFDefinableIn_anDivInv {S : Set (Fin 1 → ℝ)}
    (hS : IsQFDefinableIn Real.anDivInvFamily S) :
    (frontier {t : ℝ | ![t] ∈ S}).Finite := by
  induction hS with
  | sublevel hf hg =>
    have hfg : IsPiecewiseMero (fun t : ℝ ↦ _ - _) :=
      (isPiecewiseMero_of_isTermFun hg).sub (isPiecewiseMero_of_isTermFun hf)
    exact hfg.finite_badSet.subset (frontier_sublevel_subset_badSet _ _)
  | empty =>
    simp [frontier_empty]
  | univ =>
    simp [frontier_univ]
  | @compl S _ ih =>
    change (frontier ({t : ℝ | ![t] ∈ S}ᶜ)).Finite
    rwa [frontier_compl]
  | @union S₁ S₂ _ _ ih₁ ih₂ =>
    change (frontier ({t : ℝ | ![t] ∈ S₁} ∪ {t : ℝ | ![t] ∈ S₂})).Finite
    exact (ih₁.union ih₂).subset ((frontier_union_subset _ _).trans
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))
  | @inter S₁ S₂ _ _ ih₁ ih₂ =>
    change (frontier ({t : ℝ | ![t] ∈ S₁} ∩ {t : ℝ | ![t] ∈ S₂})).Finite
    exact (ih₁.union ih₂).subset ((frontier_inter_subset _ _).trans
      (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right))

/-- **O-Minimality of $\mathbb{R}_{\mathrm{an}, D, {}^{-1}}$**: the extended restricted analytic
real expansion `realExpansion Real.anDivInvFamily` is first-order o-minimal on $\mathbb{R}$. -/
theorem isOMinimal_anDivInv_real :
    (realExpansion Real.anDivInvFamily).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro s hs
  have hqf : IsQFDefinableIn Real.anDivInvFamily {v : Fin 1 → ℝ | v 0 ∈ s} :=
    (isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
      hasQuantifierElimination_realExpansionTheory_anDivInv).mp hs
  rw [Set.isFiniteUnionOfPointsAndIntervals_iff_finite_frontier]
  have hs_eq : {t : ℝ | ![t] ∈ {v : Fin 1 → ℝ | v 0 ∈ s}} = s := by ext t; simp
  rw [← hs_eq]
  exact finite_frontier_of_isQFDefinableIn_anDivInv hqf

/-- **O-Minimality of $\mathbb{R}_{\mathrm{an}}$**: the restricted analytic real expansion
`realExpansion Real.restrictedAnalyticFamily` is first-order o-minimal on $\mathbb{R}$. -/
theorem isOMinimal_restrictedAnalytic_real :
    (realExpansion Real.restrictedAnalyticFamily).IsOMinimal ℝ :=
  isOMinimal_iff.mpr fun _ hs ↦
    (isOMinimal_iff.mp isOMinimal_anDivInv_real)
      (realExpansion_definable_mono Real.restrictedAnalyticFamily_subset_anDivInvFamily hs)

end AnalyticOMinimality

end FirstOrder.Language
