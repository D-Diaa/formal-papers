module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.MaximalFunction

/-!
# One-Dimensional Lusin–Lipschitz Affine Approximation in `W^{1,p}([t, T], E)`

This module establishes the classical one-dimensional Lusin–Lipschitz affine approximation theorem
for curves $y \in W^{1,p}([t, T], E)$ valued in a finite-dimensional real normed space $E$, for
every $t < T$ and $1 \le p < \infty$, together with its sequential convergence corollary and a
$W^{1,1}([0, 1], \mathbb{R})$ non-Lipschitz witness $s \mapsto (\max(s, 0))^{1/3}$.

## Main declarations

* `TauCeti.exists_lusinLipschitz_affine_approx`: given `y` absolutely continuous on `[t, T]` with
  `deriv y ∈ Lᵖ([t, T], E)` (`1 ≤ p`) and `ε > 0`, constructs a `K`-Lipschitz curve `z` on
  `[t, T]` and an open set `A ⊆ (t, T)` of measure `≤ ε` such that `z = y` on `[t, T] \ A`,
  `z' = y'` a.e. on `[t, T] \ A`, `z` is affine on each connected component of `A`, and
  `∫_A ‖z'‖ᵖ ≤ ∫_A ‖y'‖ᵖ`, `∫_A ‖z'‖ ≤ ∫_A ‖y'‖`, and
  `∫_{[t, T]} ‖z' - y'‖ᵖ ≤ 2ᵖ ∫_A ‖y'‖ᵖ`.
* `TauCeti.exists_seq_lusinLipschitz_approx`: sequential form producing `zₙ → y` uniformly on
  `[t, T]` and in `W^{1,p}([t, T], E)` as `n → ∞`.
* `TauCeti.absolutelyContinuousOnInterval_rpow_max_zero_one_third`,
  `TauCeti.memLp_deriv_rpow_max_zero_one_third`,
  `TauCeti.not_lipschitzOnWith_rpow_max_zero_one_third`,
  `TauCeti.exists_lusinLipschitz_nonempty_rpow_max_zero_one_third`: positive $W^{1,1}$ witness
  and sharpness showing the exceptional open set $A$ must be nonempty.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

/-! ### 1. Connected Components of Open Subsets of `(t, T)` -/

section OpenComponents

private def compLeft (K : Set ℝ) (s : ℝ) : ℝ := sSup (K ∩ Iic s)

private def compRight (K : Set ℝ) (s : ℝ) : ℝ := sInf (K ∩ Ici s)

private lemma endpoints_mem_sdiff {t T : ℝ} {A : Set ℝ} (hAsub : A ⊆ Ioo t T)
    {s : ℝ} (hs : s ∈ A) : t ∈ Icc t T \ A ∧ T ∈ Icc t T \ A :=
  ⟨⟨⟨le_rfl, (hAsub hs).1.le.trans (hAsub hs).2.le⟩, fun h ↦ (hAsub h).1.ne rfl⟩,
    ⟨⟨(hAsub hs).1.le.trans (hAsub hs).2.le, le_rfl⟩, fun h ↦ (hAsub h).2.ne rfl⟩⟩

private lemma compLeft_mem {t T : ℝ} {A : Set ℝ} (hA : IsOpen A) (hAsub : A ⊆ Ioo t T)
    {s : ℝ} (hs : s ∈ A) : compLeft (Icc t T \ A) s ∈ Icc t T \ A :=
  ((isClosed_Icc.sdiff hA).inter isClosed_Iic).csSup_mem
    ⟨t, (endpoints_mem_sdiff hAsub hs).1, (hAsub hs).1.le⟩ ⟨s, fun _ hx ↦ hx.2⟩ |>.1

private lemma compRight_mem {t T : ℝ} {A : Set ℝ} (hA : IsOpen A) (hAsub : A ⊆ Ioo t T)
    {s : ℝ} (hs : s ∈ A) : compRight (Icc t T \ A) s ∈ Icc t T \ A :=
  ((isClosed_Icc.sdiff hA).inter isClosed_Ici).csInf_mem
    ⟨T, (endpoints_mem_sdiff hAsub hs).2, (hAsub hs).2.le⟩ ⟨s, fun _ hx ↦ hx.2⟩ |>.1

private lemma compLeft_lt {t T : ℝ} {A : Set ℝ} (hA : IsOpen A) (hAsub : A ⊆ Ioo t T)
    {s : ℝ} (hs : s ∈ A) : compLeft (Icc t T \ A) s < s := by
  have hle : compLeft (Icc t T \ A) s ≤ s :=
    csSup_le ⟨t, (endpoints_mem_sdiff hAsub hs).1, (hAsub hs).1.le⟩ fun _ hx ↦ hx.2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem := compLeft_mem hA hAsub hs; rw [heq] at hmem; exact hmem.2 hs

private lemma lt_compRight {t T : ℝ} {A : Set ℝ} (hA : IsOpen A) (hAsub : A ⊆ Ioo t T)
    {s : ℝ} (hs : s ∈ A) : s < compRight (Icc t T \ A) s := by
  have hle : s ≤ compRight (Icc t T \ A) s :=
    le_csInf ⟨T, (endpoints_mem_sdiff hAsub hs).2, (hAsub hs).2.le⟩ fun _ hx ↦ hx.2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hmem := compRight_mem hA hAsub hs; rw [← heq] at hmem; exact hmem.2 hs

private lemma Ioo_compLeft_compRight_subset {t T : ℝ} {A : Set ℝ} (hA : IsOpen A)
    (hAsub : A ⊆ Ioo t T) {s : ℝ} (hs : s ∈ A) :
    Ioo (compLeft (Icc t T \ A) s) (compRight (Icc t T \ A) s) ⊆ A := by
  intro x hx
  have hxIcc : x ∈ Icc t T :=
    ⟨(compLeft_mem hA hAsub hs).1.1.trans hx.1.le,
      hx.2.le.trans (compRight_mem hA hAsub hs).1.2⟩
  by_contra hxA
  rcases le_total x s with hxs | hsx
  · exact hx.1.not_ge (le_csSup ⟨s, fun _ h ↦ h.2⟩ ⟨⟨hxIcc, hxA⟩, hxs⟩)
  · exact hx.2.not_ge (csInf_le ⟨s, fun _ h ↦ h.2⟩ ⟨⟨hxIcc, hxA⟩, hsx⟩)

private lemma Ioo_subset_Ioo_endpoints {t T a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo t T) :
    t ≤ a ∧ b ≤ T := by
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have hx : (a + min b t) / 2 ∈ Ioo a b :=
      ⟨by linarith [lt_min hab hlt], by linarith [min_le_left b t]⟩
    linarith [(hsub hx).1, min_le_right b t]
  · by_contra! hlt
    have hx : (max a T + b) / 2 ∈ Ioo a b :=
      ⟨by linarith [le_max_left a T], by linarith [max_lt hab hlt]⟩
    linarith [(hsub hx).2, le_max_right a T]

private lemma compLeft_eq_of_component {t T : ℝ} {A : Set ℝ} (hAsub : A ⊆ Ioo t T)
    {a b s : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ A) (ha : a ∉ A) (hb : b ∉ A)
    (hs : s ∈ Ioo a b) :
    compLeft (Icc t T \ A) s = a ∧ compRight (Icc t T \ A) s = b := by
  obtain ⟨ha_ge, hb_le⟩ := Ioo_subset_Ioo_endpoints hab (hsub.trans hAsub)
  have haK : a ∈ Icc t T \ A := ⟨⟨ha_ge, hab.le.trans hb_le⟩, ha⟩
  have hbK : b ∈ Icc t T \ A := ⟨⟨ha_ge.trans hab.le, hb_le⟩, hb⟩
  refine ⟨le_antisymm (csSup_le ⟨a, haK, hs.1.le⟩ fun x hx ↦ ?_)
      (le_csSup ⟨s, fun _ h ↦ h.2⟩ ⟨haK, hs.1.le⟩),
    le_antisymm (csInf_le ⟨s, fun _ h ↦ h.2⟩ ⟨hbK, hs.2.le⟩)
      (le_csInf ⟨b, hbK, hs.2.le⟩ fun x hx ↦ ?_)⟩
  · by_contra! hax; exact hx.1.2 (hsub ⟨hax, hx.2.trans_lt hs.2⟩)
  · by_contra! hxb; exact hx.1.2 (hsub ⟨hs.1.trans_le hx.2, hxb⟩)

private structure OpenComp (A : Set ℝ) where
  fst : ℝ
  snd : ℝ
  lt : fst < snd
  subset : Ioo fst snd ⊆ A
  fst_notMem : fst ∉ A
  snd_notMem : snd ∉ A

private lemma OpenComp.eq_of_not_disjoint {A : Set ℝ} {p q : OpenComp A}
    (h : ¬ Disjoint (Ioo p.fst p.snd) (Ioo q.fst q.snd)) : p = q := by
  obtain ⟨x, hxp, hxq⟩ := not_disjoint_iff.1 h
  have hfst : p.fst = q.fst := le_antisymm
    (by by_contra! hlt; exact p.fst_notMem (q.subset ⟨hlt, hxp.1.trans hxq.2⟩))
    (by by_contra! hlt; exact q.fst_notMem (p.subset ⟨hlt, hxq.1.trans hxp.2⟩))
  have hsnd : p.snd = q.snd := le_antisymm
    (by by_contra! hlt; exact q.snd_notMem (p.subset ⟨hxq.2.trans' hxp.1, hlt⟩))
    (by by_contra! hlt; exact p.snd_notMem (q.subset ⟨hxp.2.trans' hxq.1, hlt⟩))
  cases p; cases q; simp only at hfst hsnd; subst hfst hsnd; rfl

private lemma OpenComp.countable (A : Set ℝ) : Countable (OpenComp A) := by
  choose q hq using fun p : OpenComp A ↦ exists_rat_btwn p.lt
  refine Function.Injective.countable (f := q) fun p₁ p₂ heq ↦ OpenComp.eq_of_not_disjoint ?_
  exact not_disjoint_iff.2 ⟨(q p₁ : ℝ), hq p₁, by rw [heq]; exact hq p₂⟩

private lemma OpenComp.pairwise_disjoint (A : Set ℝ) :
    Pairwise (Function.onFun Disjoint fun p : OpenComp A ↦ Ioo p.fst p.snd) := fun _ _ hpq ↦ by
  by_contra h; exact hpq (OpenComp.eq_of_not_disjoint h)

private lemma OpenComp.iUnion_eq {t T : ℝ} {A : Set ℝ} (hA : IsOpen A) (hAsub : A ⊆ Ioo t T) :
    (⋃ p : OpenComp A, Ioo p.fst p.snd) = A := by
  ext s
  simp only [mem_iUnion]
  refine ⟨fun ⟨p, hp⟩ ↦ p.subset hp, fun hs ↦
    ⟨⟨compLeft (Icc t T \ A) s, compRight (Icc t T \ A) s,
      (compLeft_lt hA hAsub hs).trans (lt_compRight hA hAsub hs),
      Ioo_compLeft_compRight_subset hA hAsub hs,
      (compLeft_mem hA hAsub hs).2, (compRight_mem hA hAsub hs).2⟩,
      ⟨compLeft_lt hA hAsub hs, lt_compRight hA hAsub hs⟩⟩⟩

end OpenComponents

/-! ### 2. Shared Lp / Integrability Helpers -/

section Helpers

private lemma integrableOn_deriv_Icc_of_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t T : ℝ} (htT : t ≤ T) {y : ℝ → E}
    (hy_ac : AbsolutelyContinuousOnInterval y t T) :
    IntegrableOn (deriv y) (Icc t T) volume := by
  have hi := hy_ac.intervalIntegrable_deriv_of_finiteDimensional
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le htT] at hi
  change Integrable (deriv y) (volume.restrict (Ioc t T)) at hi
  rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hi

private lemma memLp_deriv_of_lipschitzOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t T p : ℝ} {S : Set ℝ} (hSIoo : S ⊆ Ioo t T)
    (hS : MeasurableSet S) {z : ℝ → E} {K : ℝ≥0} (hzK : LipschitzOnWith K z (Icc t T)) :
    MemLp (deriv z) (ENNReal.ofReal p) (volume.restrict S) := by
  have hfin : IsFiniteMeasure (volume.restrict S) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt
      ((measure_mono (hSIoo.trans Ioo_subset_Icc_self)).trans_lt measure_Icc_lt_top)⟩
  refine MemLp.of_bound (aestronglyMeasurable_deriv z _) (K : ℝ) ?_
  rw [ae_restrict_iff' hS]
  exact Eventually.of_forall fun s hs ↦
    norm_deriv_le_of_lipschitzOn (Icc_mem_nhds (hSIoo hs).1 (hSIoo hs).2) hzK

private lemma memLp_deriv_Icc_of_lipschitzOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t T p : ℝ} {z : ℝ → E} {K : ℝ≥0}
    (hzK : LipschitzOnWith K z (Icc t T)) :
    MemLp (deriv z) (ENNReal.ofReal p) (volume.restrict (Icc t T)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc t T)) :=
    ⟨(Measure.restrict_apply_univ _).trans_lt measure_Icc_lt_top⟩
  refine MemLp.of_bound (aestronglyMeasurable_deriv z _) (K : ℝ) ?_
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, ae_restrict_iff' measurableSet_Ioo]
  exact Eventually.of_forall fun s hs ↦ norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hs.1 hs.2) hzK

private lemma integrableOn_norm_rpow_of_memLp {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) {S T : Set ℝ} (hST : S ⊆ T) {f : ℝ → E}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict T)) :
    IntegrableOn (fun s ↦ ‖f s‖ ^ p) S volume := by
  have hi := (hf.mono_measure (Measure.restrict_mono hST le_rfl)).integrable_norm_rpow
    (by simp [hp]) ENNReal.ofReal_ne_top
  rw [IntegrableOn]
  simpa [ENNReal.toReal_ofReal hp.le] using hi

end Helpers

/-! ### 3. Maximal Function Construction and Lipschitz Extension -/

section MaximalAndExtension

private lemma lipschitz_on_sdiff_of_maximal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {t T : ℝ} (htT : t < T)
    {y : ℝ → E} (hy_ac : AbsolutelyContinuousOnInterval y t T)
    {lam : ℝ≥0} (hlam : 0 < lam)
    {A : Set ℝ} (hA : A = Ioo t T ∩ {s | ENNReal.ofReal lam <
      maximalFunction volume (indicator (Icc t T) (deriv y)) s})
    {w : ℝ} (hw : w ∈ Ioo t T \ A) :
    LipschitzOnWith (2 * lam) y (Icc t T \ A) := by
  set g := indicator (Icc t T) (deriv y)
  have hpair : ∀ u v, u ∈ Icc t T \ A → v ∈ Icc t T \ A → u < v →
      (u ∈ Ioo t T ∨ v ∈ Ioo t T) → ‖y v - y u‖ ≤ (2 * (lam : ℝ)) * (v - u) := by
    intro u v hu hv huv huv_int
    have hsub_uIcc : uIcc u v ⊆ uIcc t T := by
      rw [uIcc_of_le huv.le, uIcc_of_le htT.le]; exact Icc_subset_Icc hu.1.1 hv.1.2
    have hftc : y v - y u = ∫ s in u..v, deriv y s :=
      ((hy_ac.mono hsub_uIcc).integral_deriv_eq_sub_of_finiteDimensional).symm
    have hint_norm : ‖y v - y u‖ ≤ ∫ s in Ioo u v, ‖g s‖ := by
      rw [hftc]
      refine (intervalIntegral.norm_integral_le_integral_norm huv.le).trans_eq ?_
      rw [intervalIntegral.integral_of_le huv.le,
        setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsIcc : s ∈ Icc t T := ⟨hu.1.1.trans hs.1.le, hs.2.le.trans hv.1.2⟩
      simp [g, indicator_of_mem hsIcc]
    have hbound_at : ∀ c ∈ Ioo t T \ A, Ioo u v ⊆ ball c (v - u) →
        ∫⁻ s in Ioo u v, ‖g s‖ₑ ≤ ENNReal.ofReal ((2 * (lam : ℝ)) * (v - u)) := by
      intro c hc hsub_ball
      have hcM : maximalFunction volume g c ≤ ENNReal.ofReal lam := by
        by_contra! hlt; exact hc.2 (hA ▸ ⟨hc.1, hlt⟩)
      have hball_eq : volume (ball c (v - u)) = ENNReal.ofReal (2 * (v - u)) := by
        rw [Real.ball_eq_Ioo, Real.volume_Ioo]; congr 1; ring
      calc ∫⁻ s in Ioo u v, ‖g s‖ₑ
          ≤ ∫⁻ s in ball c (v - u), ‖g s‖ₑ := lintegral_mono_set hsub_ball
        _ ≤ volume (ball c (v - u)) * maximalFunction volume g c :=
            setLIntegral_ball_le_measure_mul_maximalFunction (sub_pos.2 huv)
              measure_ball_lt_top.ne
        _ ≤ ENNReal.ofReal (2 * (v - u)) * ENNReal.ofReal lam := by rw [hball_eq]; gcongr
        _ = ENNReal.ofReal ((2 * (lam : ℝ)) * (v - u)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
    have hi_eq :
        ∫⁻ s in Ioo u v, ‖g s‖ₑ = ENNReal.ofReal (∫ s in Ioo u v, ‖g s‖) := by
      have hg_int : IntegrableOn g (Ioo u v) volume := by
        have hy_int := (hy_ac.mono hsub_uIcc).intervalIntegrable_deriv_of_finiteDimensional
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv.le] at hy_int
        change Integrable (deriv y) (volume.restrict (Ioc u v)) at hy_int
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hy_int
        exact hy_int.congr ((ae_restrict_iff' measurableSet_Ioo).2
          (Eventually.of_forall fun s hs ↦ by
            have hsIcc : s ∈ Icc t T := ⟨hu.1.1.trans hs.1.le, hs.2.le.trans hv.1.2⟩
            simp [g, indicator_of_mem hsIcc]))
      rw [ofReal_integral_eq_lintegral_ofReal hg_int.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [ofReal_norm]
    have hlen : ‖y v - y u‖ₑ ≤ ENNReal.ofReal ((2 * (lam : ℝ)) * (v - u)) := by
      refine (hi_eq ▸ ofReal_norm (y v - y u) ▸ ENNReal.ofReal_le_ofReal hint_norm).trans ?_
      rcases huv_int with hu_int | hv_int
      · exact hbound_at u ⟨hu_int, hu.2⟩ fun s hs ↦ by
          rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1], hs.2.trans_eq (by ring)⟩
      · exact hbound_at v ⟨hv_int, hv.2⟩ fun s hs ↦ by
          rw [Real.ball_eq_Ioo]; exact ⟨hs.1.trans_eq' (by ring), by linarith [hs.2]⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    simpa [ofReal_norm] using hlen
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v with hsym
  · rw [dist_comm, dist_comm u v]; exact hsym v hv u hu (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | huv
  · simp
  rw [dist_comm, dist_eq_norm, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr huv)]
  by_cases hcase : u ∈ Ioo t T ∨ v ∈ Ioo t T
  · simpa [NNReal.coe_mul] using hpair u v hu hv huv hcase
  push Not at hcase
  have hut : u = t := by
    by_contra hne; exact hcase.1 ⟨lt_of_le_of_ne hu.1.1 (Ne.symm hne), huv.trans_le hv.1.2⟩
  have hvT : v = T := by
    by_contra hne; exact hcase.2 ⟨hu.1.1.trans_lt huv, lt_of_le_of_ne hv.1.2 hne⟩
  have hwK : w ∈ Icc t T \ A := ⟨Ioo_subset_Icc_self hw.1, hw.2⟩
  have h1 := hpair t w (hut ▸ hu) hwK hw.1.1 (Or.inr hw.1)
  have h2 := hpair w T hwK (hvT ▸ hv) hw.1.2 (Or.inl hw.1)
  rw [hut, hvT]
  calc ‖y T - y t‖
      ≤ ‖y T - y w‖ + ‖y w - y t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * (lam : ℝ) * (T - w) + 2 * (lam : ℝ) * (w - t) := add_le_add h2 h1
    _ = ↑(2 * lam) * (T - t) := by push_cast; ring

private lemma exists_lambda_and_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t T : ℝ} (htT : t < T)
    {y : ℝ → E} (hy_ac : AbsolutelyContinuousOnInterval y t T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (lam : ℝ≥0) (A : Set ℝ),
      0 < lam ∧ IsOpen A ∧ A ⊆ Ioo t T ∧ volume A ≤ ENNReal.ofReal ε ∧
      LipschitzOnWith (2 * lam) y (Icc t T \ A) := by
  set g := indicator (Icc t T) (deriv y)
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_deriv_Icc_of_ac htT.le hy_ac)
  set I : ℝ≥0∞ := ∫⁻ s, ‖g s‖ₑ ∂volume
  set δ : ℝ := min ε ((T - t) / 2)
  have hδ_pos : 0 < δ := lt_min hε (by linarith)
  set lam_r : ℝ := (4 * I.toReal + 1) / δ
  have hlam_pos : 0 < lam_r := by positivity
  set lam : ℝ≥0 := ⟨lam_r, hlam_pos.le⟩
  set A : Set ℝ := Ioo t T ∩ {s | ENNReal.ofReal lam < maximalFunction volume g s}
  have hA_meas : volume A ≤ ENNReal.ofReal δ := by
    have hweak := mul_measure_lt_maximalFunction_le volume g (ENNReal.ofReal lam)
    simp only [Module.finrank_self, pow_one] at hweak
    have hmul : ENNReal.ofReal lam * volume A ≤ 4 * I := calc
      ENNReal.ofReal lam * volume A
          ≤ ENNReal.ofReal lam *
            volume {s | ENNReal.ofReal lam < maximalFunction volume g s} := by
        gcongr; exact inter_subset_right
      _ ≤ 4 * I := hweak
    have h4I_lt : 4 * I < ENNReal.ofReal lam * ENNReal.ofReal δ := by
      have h4I_eq : 4 * I = ENNReal.ofReal (4 * I.toReal) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hg_int.hasFiniteIntegral.ne]
        norm_num; rfl
      rw [h4I_eq, ← ENNReal.ofReal_mul lam.coe_nonneg]
      refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hlam_pos hδ_pos)).2 ?_
      change 4 * I.toReal < lam_r * δ
      dsimp [lam_r]; rw [div_mul_cancel₀ _ hδ_pos.ne']; linarith
    exact ((ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hlam_pos).ne'
      ENNReal.ofReal_ne_top).1 (hmul.trans_lt h4I_lt)).le
  have hw_ex : (Ioo t T \ A).Nonempty := by
    by_contra! h_empty
    rw [Set.sdiff_eq_empty] at h_empty
    have h_lt : ENNReal.ofReal δ < volume (Ioo t T) := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_lt_ofReal_iff (sub_pos.2 htT)).2
        ((min_le_right _ _).trans_lt (by linarith))
    exact (h_lt.trans_le ((measure_mono h_empty).trans hA_meas)).false
  obtain ⟨w, hw⟩ := hw_ex
  exact ⟨lam, A, hlam_pos,
    isOpen_Ioo.inter ((lowerSemicontinuous_maximalFunction volume g).isOpen_preimage _),
    inter_subset_left, hA_meas.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)),
    lipschitz_on_sdiff_of_maximal htT hy_ac hlam_pos rfl hw⟩

private def lusinExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t T : ℝ) (A : Set ℝ) [∀ s, Decidable (s ∈ A)] (y : ℝ → E) (s : ℝ) : E :=
  if s ∈ A then
    let a := compLeft (Icc t T \ A) s
    let b := compRight (Icc t T \ A) s
    y a + ((s - a) / (b - a)) • (y b - y a)
  else y s

private lemma lusinExtension_eqOn {t T : ℝ} {A : Set ℝ} [∀ s, Decidable (s ∈ A)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (y : ℝ → E) :
    EqOn (lusinExtension t T A y) y (Icc t T \ A) := fun _ hs ↦ by
  simp [lusinExtension, hs.2]

private lemma lusinExtension_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t T : ℝ} {A : Set ℝ} [∀ s, Decidable (s ∈ A)] (hAsub : A ⊆ Ioo t T) (y : ℝ → E)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ A) (ha : a ∉ A) (hb : b ∉ A)
    {s : ℝ} (hs : s ∈ Icc a b) :
    lusinExtension t T A y s = y a + ((s - a) / (b - a)) • (y b - y a) := by
  rcases eq_or_lt_of_le hs.1 with rfl | has
  · simp [lusinExtension, ha]
  rcases eq_or_lt_of_le hs.2 with rfl | hsb
  · simp [lusinExtension, hb, div_self (sub_pos.2 hab).ne']
  have hcomp := compLeft_eq_of_component hAsub hab hsub ha hb ⟨has, hsb⟩
  simp [lusinExtension, hsub ⟨has, hsb⟩, hcomp.1, hcomp.2]

private lemma lusinExtension_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t T : ℝ} {A : Set ℝ} [∀ s, Decidable (s ∈ A)]
    (hA : IsOpen A) (hAsub : A ⊆ Ioo t T)
    {y : ℝ → E} {K : ℝ≥0} (hyK : LipschitzOnWith K y (Icc t T \ A)) :
    LipschitzOnWith K (lusinExtension t T A y) (Icc t T) := by
  set Kset : Set ℝ := Icc t T \ A
  set z := lusinExtension t T A y
  let lp (s : ℝ) : ℝ := if s ∈ A then compLeft Kset s else s
  let rp (s : ℝ) : ℝ := if s ∈ A then compRight Kset s else s
  have h_mem :
      ∀ s ∈ Icc t T, lp s ∈ Kset ∧ rp s ∈ Kset ∧ lp s ≤ s ∧ s ≤ rp s := by
    intro s hs; by_cases hsA : s ∈ A
    · simp only [lp, rp, hsA, ↓reduceIte]
      exact ⟨compLeft_mem hA hAsub hsA, compRight_mem hA hAsub hsA,
        (compLeft_lt hA hAsub hsA).le, (lt_compRight hA hAsub hsA).le⟩
    · simp only [lp, rp, hsA, ↓reduceIte]
      exact ⟨⟨hs, hsA⟩, ⟨hs, hsA⟩, le_rfl, le_rfl⟩
  have h_ends : ∀ s ∈ Icc t T,
      ‖z s - y (lp s)‖ ≤ (K : ℝ) * (s - lp s) ∧
      ‖y (rp s) - z s‖ ≤ (K : ℝ) * (rp s - s) := by
    intro s hs; by_cases hsA : s ∈ A
    · set a := compLeft Kset s; set b := compRight Kset s
      have has := compLeft_lt hA hAsub hsA; have hsb := lt_compRight hA hAsub hsA
      have hab : 0 < b - a := by linarith
      have hy_ab : ‖y b - y a‖ ≤ (K : ℝ) * (b - a) := by
        simpa [dist_eq_norm, Real.dist_eq, abs_of_pos hab] using
          hyK.dist_le_mul b (compRight_mem hA hAsub hsA) a (compLeft_mem hA hAsub hsA)
      have hz_s : z s = y a + ((s - a) / (b - a)) • (y b - y a) := by
        simp [z, lusinExtension, hsA, a, b, Kset]
      have h1 : z s - y a = ((s - a) / (b - a)) • (y b - y a) := by rw [hz_s]; abel
      have h2 : y b - z s = ((b - s) / (b - a)) • (y b - y a) := by
        have hcoef : (1 : ℝ) - (s - a) / (b - a) = (b - s) / (b - a) := by
          field_simp [hab.ne']; ring
        calc y b - z s = (1 : ℝ) • (y b - y a) - ((s - a) / (b - a)) • (y b - y a) := by
              rw [hz_s, one_smul]; abel
          _ = ((b - s) / (b - a)) • (y b - y a) := by rw [← hcoef, sub_smul]
      refine ⟨?_, ?_⟩
      · simp only [lp, hsA, ↓reduceIte]
        rw [h1, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 has.le) hab.le)]
        calc ((s - a) / (b - a)) * ‖y b - y a‖
            ≤ ((s - a) / (b - a)) * ((K : ℝ) * (b - a)) := by gcongr
          _ = (K : ℝ) * (s - a) := by field_simp [hab.ne']
      · simp only [rp, hsA, ↓reduceIte]
        rw [h2, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hsb.le) hab.le)]
        calc ((b - s) / (b - a)) * ‖y b - y a‖
            ≤ ((b - s) / (b - a)) * ((K : ℝ) * (b - a)) := by gcongr
          _ = (K : ℝ) * (b - s) := by field_simp [hab.ne']
    · simp [lp, rp, z, lusinExtension, hsA]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  wlog huv : u ≤ v generalizing u v with hsym
  · rw [dist_comm, dist_comm u v]; exact hsym v hv u hu (le_of_not_ge huv)
  rcases eq_or_lt_of_le huv with rfl | huv
  · simp
  rw [dist_comm, dist_eq_norm, dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr huv)]
  by_cases hsame : u ∈ A ∧ v ∈ A ∧ compLeft Kset u = compLeft Kset v ∧
      compRight Kset u = compRight Kset v
  · rcases hsame with ⟨huA, hvA, ha_eq, hb_eq⟩
    set a := compLeft Kset u; set b := compRight Kset u
    have hab : 0 < b - a := by linarith [compLeft_lt hA hAsub huA, lt_compRight hA hAsub huA]
    have hy_ab : ‖y b - y a‖ ≤ (K : ℝ) * (b - a) := by
      simpa [dist_eq_norm, Real.dist_eq, abs_of_pos hab] using
        hyK.dist_le_mul b (compRight_mem hA hAsub huA) a (compLeft_mem hA hAsub huA)
    have hdiff : z v - z u = ((v - u) / (b - a)) • (y b - y a) := by
      have hzu : z u = y a + ((u - a) / (b - a)) • (y b - y a) := by
        simp [z, lusinExtension, huA, a, b, Kset]
      have hzv : z v = y a + ((v - a) / (b - a)) • (y b - y a) := by
        simp [z, lusinExtension, hvA, ha_eq, hb_eq, a, b, Kset]
      have hcoef : (v - a) / (b - a) - (u - a) / (b - a) = (v - u) / (b - a) := by ring
      rw [hzv, hzu, ← hcoef, sub_smul]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_pos.2 huv).le hab.le)]
    calc ((v - u) / (b - a)) * ‖y b - y a‖
        ≤ ((v - u) / (b - a)) * ((K : ℝ) * (b - a)) := by gcongr
      _ = (K : ℝ) * (v - u) := by field_simp [hab.ne']
  have hsep : rp u ≤ lp v := by
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · simp only [rp, lp, huA, hvA, ↓reduceIte]
      by_contra! hlt
      have hau_eq_av : compLeft Kset u = compLeft Kset v := le_antisymm
        (le_csSup ⟨v, fun _ h ↦ h.2⟩
          ⟨compLeft_mem hA hAsub huA, (compLeft_lt hA hAsub huA).le.trans huv.le⟩)
        (by by_contra! hlt'
            exact (compLeft_mem hA hAsub hvA).2
              (Ioo_compLeft_compRight_subset hA hAsub huA ⟨hlt', hlt⟩))
      have hv_lt_bu : v < compRight Kset u := by
        by_contra! hbu_le_v
        exact hlt.not_ge
          (le_csSup ⟨v, fun _ h ↦ h.2⟩ ⟨compRight_mem hA hAsub huA, hbu_le_v⟩)
      have hcomp := compLeft_eq_of_component hAsub
        ((compLeft_lt hA hAsub huA).trans (lt_compRight hA hAsub huA))
        (Ioo_compLeft_compRight_subset hA hAsub huA)
        (compLeft_mem hA hAsub huA).2 (compRight_mem hA hAsub huA).2
        ⟨(compLeft_lt hA hAsub huA).trans huv, hv_lt_bu⟩
      exact hsame ⟨huA, hvA, hau_eq_av, hcomp.2.symm⟩
    · simp only [rp, lp, huA, hvA, ↓reduceIte]
      exact csInf_le ⟨u, fun _ h ↦ h.2⟩ ⟨⟨hv, hvA⟩, huv.le⟩
    · simp only [rp, lp, huA, hvA, ↓reduceIte]
      exact le_csSup ⟨v, fun _ h ↦ h.2⟩ ⟨⟨hu, huA⟩, huv.le⟩
    · simp only [rp, lp, huA, hvA, ↓reduceIte]; exact huv.le
  have hy_mid : ‖y (lp v) - y (rp u)‖ ≤ (K : ℝ) * (lp v - rp u) := by
    simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hsep)] using
      hyK.dist_le_mul (lp v) (h_mem v hv).1 (rp u) (h_mem u hu).2.1
  calc ‖z v - z u‖
      = ‖(z v - y (lp v)) + (y (lp v) - y (rp u)) + (y (rp u) - z u)‖ := by congr 1; abel
    _ ≤ ‖z v - y (lp v)‖ + ‖y (lp v) - y (rp u)‖ + ‖y (rp u) - z u‖ := norm_add₃_le
    _ ≤ (K : ℝ) * (v - lp v) + (K : ℝ) * (lp v - rp u) + (K : ℝ) * (rp u - u) := by
        linarith [(h_ends v hv).1, (h_ends u hu).2]
    _ = (K : ℝ) * (v - u) := by ring

private lemma ae_deriv_eq_on_sdiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t T : ℝ} (htT : t < T) {A : Set ℝ} (hA : IsOpen A) {K : ℝ≥0}
    {y z : ℝ → E} (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hzK : LipschitzOnWith K z (Icc t T)) (heq : EqOn z y (Icc t T \ A)) :
    ∀ᵐ s ∂volume.restrict (Icc t T \ A), deriv z s = deriv y s := by
  set Kset : Set ℝ := Icc t T \ A
  have hz_ac := (uIcc_of_le htT.le ▸ hzK).absolutelyContinuousOnInterval
  have hy_diff : ∀ᵐ s, s ∈ Icc t T → DifferentiableAt ℝ y s := by
    simpa [uIcc_of_le htT.le] using hy_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hz_diff : ∀ᵐ s, s ∈ Icc t T → DifferentiableAt ℝ z s := by
    simpa [uIcc_of_le htT.le] using hz_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  have hiso_ae : ∀ᵐ s, s ∉ {s ∈ Kset | 𝓝[Kset ∩ Ioi s] s = ⊥} :=
    ae_iff.2 (by simpa using (countable_setOfPred_isolated_right_within
      (s := Kset)).measure_zero volume)
  rw [ae_restrict_iff' (measurableSet_Icc.diff hA.measurableSet)]
  filter_upwards [hy_diff, hz_diff, hiso_ae] with s hsy hsz hns hsK
  have hnb : (𝓝[Kset ∩ Ioi s] s).NeBot := neBot_iff.mpr fun hbot ↦ hns ⟨hsK, hbot⟩
  have hnb' : (𝓝[Kset \ {s}] s).NeBot :=
    hnb.mono (nhdsWithin_mono s fun x hx ↦ ⟨hx.1, hx.2.ne'⟩)
  have htz := hasDerivWithinAt_iff_tendsto_slope.1
    ((hsz hsK.1).hasDerivAt.hasDerivWithinAt (s := Kset))
  have hty := hasDerivWithinAt_iff_tendsto_slope.1
    ((hsy hsK.1).hasDerivAt.hasDerivWithinAt (s := Kset))
  have htslope : Tendsto (slope z s) (𝓝[Kset \ {s}] s) (𝓝 (deriv y s)) := by
    refine hty.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [slope, vsub_eq_sub, heq hx.1, heq hsK]
  exact tendsto_nhds_unique htz htslope

end MaximalAndExtension

/-! ### 4. Componentwise Jensen Inequality and Integral Bounds -/

section ComponentIntegrals

private lemma deriv_eq_setAverage_on_component {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {t T : ℝ} {A : Set ℝ} (hAsub : A ⊆ Ioo t T)
    {y z : ℝ → E} (hy_ac : AbsolutelyContinuousOnInterval y t T)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ A)
    (haff : ∀ s ∈ Icc a b, z s = y a + ((s - a) / (b - a)) • (y b - y a))
    {s : ℝ} (hs : s ∈ Ioo a b) :
    deriv z s = ⨍ u in Ioo a b, deriv y u := by
  obtain ⟨ha_tT, hb_tT⟩ := Ioo_subset_Ioo_endpoints hab (hsub.trans hAsub)
  have hsub_uIcc : uIcc a b ⊆ uIcc t T := by
    rw [uIcc_of_le hab.le, uIcc_of_le (ha_tT.trans (hab.le.trans hb_tT))]
    exact Icc_subset_Icc ha_tT hb_tT
  have h_deriv_z : deriv z s = (b - a)⁻¹ • (y b - y a) := by
    have h_ev : z =ᶠ[𝓝 s] fun x ↦ y a + ((x - a) / (b - a)) • (y b - y a) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2)
        fun x hx ↦ haff x (Ioo_subset_Icc_self hx)
    have hd : HasDerivAt (fun x ↦ y a + ((x - a) / (b - a)) • (y b - y a))
        ((b - a)⁻¹ • (y b - y a)) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x - a) / (b - a)) (b - a)⁻¹ s := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id s).sub_const a).mul_const (b - a)⁻¹
      simpa using (h1.smul_const (y b - y a)).const_add (y a)
    exact (hd.congr_of_eventuallyEq h_ev).deriv
  have h_ftc : y b - y a = ∫ u in Ioo a b, deriv y u := by
    rw [← (hy_ac.mono hsub_uIcc).integral_deriv_eq_sub_of_finiteDimensional,
      intervalIntegral.integral_of_le hab.le,
      setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
  rw [h_deriv_z, h_ftc, setAverage_eq, Real.volume_real_Ioo, max_eq_left (sub_nonneg.2 hab.le)]

private lemma setIntegral_component_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t T p : ℝ} (hp : 1 ≤ p) {A : Set ℝ} (hAsub : A ⊆ Ioo t T)
    {y z : ℝ → E} (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hy_lp : MemLp (deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ A)
    (haff : ∀ s ∈ Icc a b, z s = y a + ((s - a) / (b - a)) • (y b - y a)) :
    (∫ s in Ioo a b, ‖deriv z s‖ ^ p) ≤ (∫ s in Ioo a b, ‖deriv y s‖ ^ p) ∧
    (∫ s in Ioo a b, ‖deriv z s‖) ≤ ∫ s in Ioo a b, ‖deriv y s‖ := by
  have hIoo_sub : Ioo a b ⊆ Icc t T := hsub.trans (hAsub.trans Ioo_subset_Icc_self)
  have hvol_pos : volume (Ioo a b) ≠ 0 := by rw [Real.volume_Ioo]; simp [hab]
  have hvol_top : volume (Ioo a b) ≠ ∞ := by rw [Real.volume_Ioo]; simp
  have hvol_real : volume.real (Ioo a b) = b - a := by
    rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.2 hab.le)]
  have hy_int_p := integrableOn_norm_rpow_of_memLp (by linarith : 0 < p) hIoo_sub hy_lp
  have hy_int_1 : IntegrableOn (deriv y) (Ioo a b) volume :=
    have : Fact (volume (Ioo a b) < ∞) := ⟨hvol_top.lt_top⟩
    (hy_lp.mono_measure (Measure.restrict_mono hIoo_sub le_rfl)).integrable (by simp [hp])
  set c : E := ⨍ u in Ioo a b, deriv y u
  have hdz : ∀ s ∈ Ioo a b, deriv z s = c := fun s hs ↦
    deriv_eq_setAverage_on_component hAsub hy_ac hab hsub haff hs
  have hc_norm : ‖c‖ ≤ ⨍ u in Ioo a b, ‖deriv y u‖ := by
    simp only [c, setAverage_eq, smul_eq_mul, norm_smul, hvol_real]
    rw [Real.norm_of_nonneg (inv_nonneg.2 (sub_pos.2 hab).le)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
      (inv_nonneg.2 (sub_pos.2 hab).le)
  have hjensen : ‖c‖ ^ p ≤ ⨍ u in Ioo a b, ‖deriv y u‖ ^ p :=
    (Real.rpow_le_rpow (norm_nonneg _) hc_norm (by linarith)).trans <|
      (convexOn_rpow hp).map_set_average_le
        (continuous_id.rpow_const fun x ↦ Or.inr (by linarith)).continuousOn
        isClosed_Ici hvol_pos hvol_top (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hy_int_1.norm hy_int_p
  refine ⟨?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ by rw [hdz s hs]),
      setIntegral_const, smul_eq_mul, hvol_real]
    have hmul := mul_le_mul_of_nonneg_left hjensen (sub_pos.2 hab).le
    rwa [setAverage_eq, smul_eq_mul, hvol_real, mul_inv_cancel_left₀ (sub_pos.2 hab).ne'] at hmul
  · rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ by rw [hdz s hs]),
      setIntegral_const, smul_eq_mul, hvol_real]
    have hmul := mul_le_mul_of_nonneg_left hc_norm (sub_pos.2 hab).le
    rwa [setAverage_eq, smul_eq_mul, hvol_real, mul_inv_cancel_left₀ (sub_pos.2 hab).ne'] at hmul

private lemma setIntegral_open_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t T p : ℝ} (hp : 1 ≤ p)
    {A : Set ℝ} (hA : IsOpen A) (hAsub : A ⊆ Ioo t T) {K : ℝ≥0}
    {y z : ℝ → E} (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hy_lp : MemLp (deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
    (hzK : LipschitzOnWith K z (Icc t T))
    (haff : ∀ a b, a < b → Ioo a b ⊆ A → a ∉ A → b ∉ A →
      ∀ s ∈ Icc a b, z s = y a + ((s - a) / (b - a)) • (y b - y a)) :
    (∫ s in A, ‖deriv z s‖ ^ p) ≤ (∫ s in A, ‖deriv y s‖ ^ p) ∧
    (∫ s in A, ‖deriv z s‖) ≤ ∫ s in A, ‖deriv y s‖ := by
  have hAIcc : A ⊆ Icc t T := hAsub.trans Ioo_subset_Icc_self
  have : Countable (OpenComp A) := OpenComp.countable A
  have hunion : (⋃ c : OpenComp A, Ioo c.fst c.snd) = A := OpenComp.iUnion_eq hA hAsub
  have hm : ∀ c : OpenComp A, MeasurableSet (Ioo c.fst c.snd) := fun _ ↦ measurableSet_Ioo
  have hd : Pairwise (Function.onFun Disjoint fun c : OpenComp A ↦ Ioo c.fst c.snd) :=
    OpenComp.pairwise_disjoint A
  have hz_mem := memLp_deriv_of_lipschitzOn (p := p) hAsub hA.measurableSet hzK
  have hz_int_p := integrableOn_norm_rpow_of_memLp (by linarith : 0 < p) Subset.rfl hz_mem
  have hz_int_1 : IntegrableOn (fun s ↦ ‖deriv z s‖) A volume :=
    have : Fact (volume A < ∞) := ⟨(measure_mono hAIcc).trans_lt measure_Icc_lt_top⟩
    (hz_mem.integrable (by simp [hp])).norm
  have hy_int_p := integrableOn_norm_rpow_of_memLp (by linarith : 0 < p) hAIcc hy_lp
  have hy_int_1 : IntegrableOn (fun s ↦ ‖deriv y s‖) A volume :=
    have : Fact (volume A < ∞) := ⟨(measure_mono hAIcc).trans_lt measure_Icc_lt_top⟩
    ((hy_lp.mono_measure (Measure.restrict_mono hAIcc le_rfl)).integrable (by simp [hp])).norm
  have hcomp : ∀ c : OpenComp A,
      (∫ s in Ioo c.fst c.snd, ‖deriv z s‖ ^ p) ≤
        (∫ s in Ioo c.fst c.snd, ‖deriv y s‖ ^ p) ∧
      (∫ s in Ioo c.fst c.snd, ‖deriv z s‖) ≤ ∫ s in Ioo c.fst c.snd, ‖deriv y s‖ :=
    fun c ↦ setIntegral_component_le hp hAsub hy_ac hy_lp c.lt c.subset
      (haff c.fst c.snd c.lt c.subset c.fst_notMem c.snd_notMem)
  refine ⟨?_, ?_⟩
  · rw [← hunion]
    exact hasSum_le (fun c ↦ (hcomp c).1)
      (hasSum_integral_iUnion hm hd (hunion.symm ▸ hz_int_p))
      (hasSum_integral_iUnion hm hd (hunion.symm ▸ hy_int_p))
  · rw [← hunion]
    exact hasSum_le (fun c ↦ (hcomp c).2)
      (hasSum_integral_iUnion hm hd (hunion.symm ▸ hz_int_1))
      (hasSum_integral_iUnion hm hd (hunion.symm ▸ hy_int_1))

end ComponentIntegrals

/-! ### 5. Main Approximation Theorems and Sharpness Witnesses -/

section MainTheorems

/-- **One-dimensional Lusin–Lipschitz affine approximation**: every absolutely continuous curve
`y : ℝ → E` on `[t, T]` (`t < T`) with `deriv y ∈ Lᵖ([t, T], E)` (`1 ≤ p`) into a
finite-dimensional real normed space `E` admits, for every `ε > 0`, a `K`-Lipschitz curve `z` on
`[t, T]` and an open set `A ⊆ (t, T)` of measure at most `ε` such that `z` agrees with `y` on
`[t, T] \ A` (with `deriv z = deriv y` a.e. there), `z` is affine on each connected component of
`A`, and the `Lᵖ` and `L¹` derivative norms satisfy `∫_A ‖z'‖ᵖ ≤ ∫_A ‖y'‖ᵖ`,
`∫_A ‖z'‖ ≤ ∫_A ‖y'‖`, and
`∫_{[t, T]} ‖z' - y'‖ᵖ ≤ 2ᵖ ∫_A ‖y'‖ᵖ`. -/
theorem exists_lusinLipschitz_affine_approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {t T : ℝ} (htT : t < T) {p : ℝ} (hp : 1 ≤ p)
    {y : ℝ → E} (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hy_lp : MemLp (deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℝ → E) (A : Set ℝ) (K : NNReal),
      IsOpen A ∧ A ⊆ Ioo t T ∧
      LipschitzOnWith K z (Icc t T) ∧
      z t = y t ∧ z T = y T ∧
      EqOn z y (Icc t T \ A) ∧
      (∀ᵐ s ∂volume.restrict (Icc t T \ A), deriv z s = deriv y s) ∧
      (∀ a b, a < b → Ioo a b ⊆ A → a ∉ A → b ∉ A →
        ∀ s ∈ Icc a b, z s = y a + ((s - a) / (b - a)) • (y b - y a)) ∧
      volume A ≤ ENNReal.ofReal ε ∧
      (∫ s in A, ‖deriv z s‖ ^ p) ≤ ∫ s in A, ‖deriv y s‖ ^ p ∧
      (∫ s in A, ‖deriv z s‖) ≤ ∫ s in A, ‖deriv y s‖ ∧
      (∫ s in Icc t T, ‖deriv z s - deriv y s‖ ^ p) ≤
        (2 : ℝ) ^ p * ∫ s in A, ‖deriv y s‖ ^ p := by
  obtain ⟨lam, A, _hlam, hA_open, hA_sub, hA_eps, hy_lip⟩ :=
    exists_lambda_and_set htT hy_ac hε
  have : ∀ s, Decidable (s ∈ A) := Classical.decPred (· ∈ A)
  set K : NNReal := 2 * lam
  set z : ℝ → E := lusinExtension t T A y
  have hz_lip := lusinExtension_lipschitzOnWith hA_open hA_sub hy_lip
  have hz_eq : EqOn z y (Icc t T \ A) := lusinExtension_eqOn y
  have hzt : z t = y t := hz_eq ⟨left_mem_Icc.2 htT.le, fun h ↦ (hA_sub h).1.ne rfl⟩
  have hzT : z T = y T := hz_eq ⟨right_mem_Icc.2 htT.le, fun h ↦ (hA_sub h).2.ne rfl⟩
  have hz_deriv_ae := ae_deriv_eq_on_sdiff htT hA_open hy_ac hz_lip hz_eq
  have hz_aff : ∀ a b, a < b → Ioo a b ⊆ A → a ∉ A → b ∉ A →
      ∀ s ∈ Icc a b, z s = y a + ((s - a) / (b - a)) • (y b - y a) :=
    fun _ _ hab hsub ha hb _ hs ↦ lusinExtension_affine hA_sub y hab hsub ha hb hs
  obtain ⟨h_int_p, h_int_1⟩ :=
    setIntegral_open_le hp hA_open hA_sub hy_ac hy_lp hz_lip hz_aff
  have h_diff_p : (∫ s in Icc t T, ‖deriv z s - deriv y s‖ ^ p) ≤
      (2 : ℝ) ^ p * ∫ s in A, ‖deriv y s‖ ^ p := by
    have hAIcc : A ⊆ Icc t T := hA_sub.trans Ioo_subset_Icc_self
    have hz_mem_Icc := memLp_deriv_Icc_of_lipschitzOn (p := p) hz_lip
    have hz_mem_A := memLp_deriv_of_lipschitzOn (p := p) hA_sub hA_open.measurableSet hz_lip
    have hz_int_pA := integrableOn_norm_rpow_of_memLp (by linarith : 0 < p) Subset.rfl hz_mem_A
    have hy_int_pA := integrableOn_norm_rpow_of_memLp (by linarith : 0 < p) hAIcc hy_lp
    have hsub_int := integrableOn_norm_rpow_of_memLp (by linarith : 0 < p) Subset.rfl
      (hz_mem_Icc.sub hy_lp)
    have hsub_int_A := integrableOn_norm_rpow_of_memLp (by linarith : 0 < p) Subset.rfl
      (hz_mem_A.sub (hy_lp.mono_measure (Measure.restrict_mono hAIcc le_rfl)))
    have h_split : ∫ s in Icc t T, ‖deriv z s - deriv y s‖ ^ p =
        (∫ s in Icc t T \ A, ‖deriv z s - deriv y s‖ ^ p) +
        ∫ s in A, ‖deriv z s - deriv y s‖ ^ p := by
      have hsdiff := setIntegral_sdiff hA_open.measurableSet hsub_int hAIcc
      simp only [Pi.sub_apply] at hsdiff; linarith
    have h_zero : ∫ s in Icc t T \ A, ‖deriv z s - deriv y s‖ ^ p = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz_deriv_ae] with s hs
      simp [z, hs, Real.zero_rpow (by linarith : p ≠ 0)]
    have h_pt : ∀ s, ‖deriv z s - deriv y s‖ ^ p ≤
        (2 : ℝ) ^ p * ((‖deriv z s‖ ^ p + ‖deriv y s‖ ^ p) / 2) := by
      intro s
      have htri := Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le (deriv z s) (deriv y s))
        (by linarith : 0 ≤ p)
      have hcvx := (convexOn_rpow hp).2 (mem_Ici.2 (norm_nonneg (deriv z s)))
        (mem_Ici.2 (norm_nonneg (deriv y s))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hcvx
      have hmul_rpow : (‖deriv z s‖ + ‖deriv y s‖) ^ p =
          (2 : ℝ) ^ p * ((1 / 2 * ‖deriv z s‖ + 1 / 2 * ‖deriv y s‖) ^ p) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]; congr 1; ring
      refine htri.trans (hmul_rpow.symm ▸ mul_le_mul_of_nonneg_left ?_ (by positivity))
      linarith
    have hrhs_int : IntegrableOn
        (fun s ↦ (2 : ℝ) ^ p * ((‖deriv z s‖ ^ p + ‖deriv y s‖ ^ p) / 2)) A volume :=
      ((hz_int_pA.add hy_int_pA).div_const 2).const_mul ((2 : ℝ) ^ p)
    have h_on_A := setIntegral_mono_on (by simpa [Pi.sub_apply] using hsub_int_A)
      hrhs_int hA_open.measurableSet fun s _ ↦ h_pt s
    rw [h_split, h_zero, zero_add]
    refine h_on_A.trans ?_
    rw [integral_const_mul, integral_div, integral_add hz_int_pA hy_int_pA]
    calc (2 : ℝ) ^ p * (((∫ s in A, ‖deriv z s‖ ^ p) + ∫ s in A, ‖deriv y s‖ ^ p) / 2)
        ≤ (2 : ℝ) ^ p * ((2 * ∫ s in A, ‖deriv y s‖ ^ p) / 2) := by gcongr; linarith
      _ = (2 : ℝ) ^ p * ∫ s in A, ‖deriv y s‖ ^ p := by ring
  exact ⟨z, A, K, hA_open, hA_sub, hz_lip, hzt, hzT, hz_eq, hz_deriv_ae, hz_aff,
    hA_eps, h_int_p, h_int_1, h_diff_p⟩

/-- **Sequential Lusin–Lipschitz approximation in `W^{1,p}([t, T], E)`**: produces a sequence
`(zₙ, Aₙ, Kₙ)` of Lipschitz affine approximations such that `|Aₙ| ≤ (T - t) / (2(n + 1))`,
`zₙ → y` uniformly on `[t, T]`, `‖zₙ' - y'‖_{Lᵖ([t, T])} → 0`, and
`‖zₙ - y‖_{Lᵖ([t, T])} → 0`. -/
theorem exists_seq_lusinLipschitz_approx
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {t T : ℝ} (htT : t < T) {p : ℝ} (hp : 1 ≤ p)
    {y : ℝ → E} (hy_ac : AbsolutelyContinuousOnInterval y t T)
    (hy_lp : MemLp (deriv y) (ENNReal.ofReal p) (volume.restrict (Icc t T))) :
    ∃ (z : ℕ → ℝ → E) (A : ℕ → Set ℝ) (K : ℕ → NNReal),
      (∀ h : ℕ, IsOpen (A h) ∧ A h ⊆ Ioo t T ∧
        LipschitzOnWith (K h) (z h) (Icc t T) ∧
        z h t = y t ∧ z h T = y T ∧
        EqOn (z h) y (Icc t T \ A h) ∧
        (∀ᵐ s ∂volume.restrict (Icc t T \ A h), deriv (z h) s = deriv y s) ∧
        (∀ a b, a < b → Ioo a b ⊆ A h → a ∉ A h → b ∉ A h →
          ∀ s ∈ Icc a b, z h s = y a + ((s - a) / (b - a)) • (y b - y a)) ∧
        volume (A h) ≤ ENNReal.ofReal ((T - t) / (2 * ((h : ℝ) + 1))) ∧
        (∫ s in A h, ‖deriv (z h) s‖ ^ p) ≤ ∫ s in A h, ‖deriv y s‖ ^ p ∧
        (∫ s in A h, ‖deriv (z h) s‖) ≤ ∫ s in A h, ‖deriv y s‖ ∧
        (∫ s in Icc t T, ‖deriv (z h) s - deriv y s‖ ^ p) ≤
          (2 : ℝ) ^ p * ∫ s in A h, ‖deriv y s‖ ^ p) ∧
      TendstoUniformlyOn z y atTop (Icc t T) ∧
      Tendsto (fun h ↦ ∫ s in Icc t T, ‖deriv (z h) s - deriv y s‖ ^ p) atTop (𝓝 0) ∧
      Tendsto (fun h ↦ eLpNorm (fun s ↦ deriv (z h) s - deriv y s)
        (ENNReal.ofReal p) (volume.restrict (Icc t T))) atTop (𝓝 0) ∧
      Tendsto (fun h ↦ eLpNorm (fun s ↦ z h s - y s)
        (ENNReal.ofReal p) (volume.restrict (Icc t T))) atTop (𝓝 0) := by
  have h_eps : ∀ h : ℕ, 0 < (T - t) / (2 * ((h : ℝ) + 1)) := fun h ↦ by positivity
  choose z A K hprop using fun h : ℕ ↦
    exists_lusinLipschitz_affine_approx htT hp hy_ac hy_lp (h_eps h)
  have hA_tend : Tendsto (fun h : ℕ ↦ volume.restrict (Icc t T) (A h)) atTop (𝓝 0) := by
    have h_eq : ∀ h : ℕ, volume.restrict (Icc t T) (A h) = volume (A h) := fun h ↦
      (Measure.restrict_apply' measurableSet_Icc).trans <|
        by rw [inter_eq_left.2 ((hprop h).2.1.trans Ioo_subset_Icc_self)]
    simp_rw [h_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ bot_le) (fun h ↦ (hprop h).2.2.2.2.2.2.2.2.1)
    have h_real : Tendsto (fun h : ℕ ↦ (T - t) / (2 * ((h : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
          (by positivity))
    simpa using ENNReal.tendsto_ofReal h_real
  have hA_tend_int : ∀ {f : ℝ → ℝ}, Integrable f (volume.restrict (Icc t T)) →
      Tendsto (fun h ↦ ∫ s in A h, f s) atTop (𝓝 0) := fun {f} hf ↦ by
    have h_eq : ∀ h, ∫ s in A h, f s =
        ∫ s in A h, f s ∂(volume.restrict (Icc t T)) := fun h ↦ by
      rw [Measure.restrict_restrict (hprop h).1.measurableSet,
        inter_eq_left.2 ((hprop h).2.1.trans Ioo_subset_Icc_self)]
    simp_rw [h_eq]; exact hf.tendsto_setIntegral_nhds_zero hA_tend
  have hA_int1_tend := hA_tend_int (integrableOn_deriv_Icc_of_ac htT.le hy_ac).norm
  have hA_intp_tend :=
    hA_tend_int (integrableOn_norm_rpow_of_memLp (by linarith : 0 < p) Subset.rfl hy_lp)
  have h_deriv_p_tend :
      Tendsto (fun h ↦ ∫ s in Icc t T, ‖deriv (z h) s - deriv y s‖ ^ p) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hA_intp_tend.const_mul ((2 : ℝ) ^ p))
      (fun _ ↦ setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun h ↦ (hprop h).2.2.2.2.2.2.2.2.2.2.2)
  have h_unif_bound : ∀ h : ℕ, ∀ s ∈ Icc t T,
      ‖z h s - y s‖ ≤ 2 * ∫ u in A h, ‖deriv y u‖ := by
    intro h s hs
    have hz_ac := (uIcc_of_le htT.le ▸ (hprop h).2.2.1).absolutelyContinuousOnInterval
    have h1 := hz_ac.norm_sub_le_integral_norm_deriv_sub hy_ac (hprop h).2.2.2.1 hs
    rw [intervalIntegral.integral_of_le htT.le,
      setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume))] at h1
    have hAIcc : A h ⊆ Icc t T := (hprop h).2.1.trans Ioo_subset_Icc_self
    have hz_int1 := integrableOn_deriv_Icc_of_ac htT.le hz_ac
    have hy_int1 := integrableOn_deriv_Icc_of_ac htT.le hy_ac
    have h_split : ∫ u in Icc t T, ‖deriv (z h) u - deriv y u‖ =
        (∫ u in Icc t T \ A h, ‖deriv (z h) u - deriv y u‖) +
        ∫ u in A h, ‖deriv (z h) u - deriv y u‖ := by
      have hsdiff := setIntegral_sdiff (hprop h).1.measurableSet (hz_int1.sub hy_int1).norm hAIcc
      simp only [Pi.sub_apply] at hsdiff; linarith
    have h_zero : ∫ u in Icc t T \ A h, ‖deriv (z h) u - deriv y u‖ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(hprop h).2.2.2.2.2.2.1] with u hu; simp [hu]
    have h_on_A : ∫ u in A h, ‖deriv (z h) u - deriv y u‖ ≤
        (∫ u in A h, ‖deriv (z h) u‖) + ∫ u in A h, ‖deriv y u‖ := by
      rw [← integral_add (hz_int1.mono_set hAIcc).norm (hy_int1.mono_set hAIcc).norm]
      refine setIntegral_mono_on (hz_int1.mono_set hAIcc |>.sub (hy_int1.mono_set hAIcc)).norm
        ((hz_int1.mono_set hAIcc).norm.add (hy_int1.mono_set hAIcc).norm)
        (hprop h).1.measurableSet fun u _ ↦ norm_sub_le _ _
    have h_1A := (hprop h).2.2.2.2.2.2.2.2.2.2.1
    linarith
  have h_unif : TendstoUniformlyOn z y atTop (Icc t T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h2 : Tendsto (fun h ↦ 2 * ∫ u in A h, ‖deriv y u‖) atTop (𝓝 0) := by
      simpa using hA_int1_tend.const_mul 2
    filter_upwards [h2.eventually (gt_mem_nhds hε)] with h hh s hs
    rw [dist_comm, dist_eq_norm]; exact (h_unif_bound h s hs).trans_lt hh
  have h_elp_deriv : Tendsto (fun h ↦ eLpNorm (fun s ↦ deriv (z h) s - deriv y s)
      (ENNReal.ofReal p) (volume.restrict (Icc t T))) atTop (𝓝 0) := by
    have h_eq : ∀ h, eLpNorm (fun s ↦ deriv (z h) s - deriv y s) (ENNReal.ofReal p)
        (volume.restrict (Icc t T)) =
        ENNReal.ofReal ((∫ s in Icc t T, ‖deriv (z h) s - deriv y s‖ ^ p) ^ (1 / p)) := by
      intro h
      have hmem_z := memLp_deriv_Icc_of_lipschitzOn (p := p) (hprop h).2.2.1
      have hp0 : ENNReal.ofReal p ≠ 0 := by simp [show 0 < p by linarith]
      have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
      simpa [Pi.sub_def, hpr, one_div] using
        (hmem_z.sub hy_lp).eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
    simp_rw [h_eq]
    have hp_pos : 0 < p⁻¹ := inv_pos.2 (by linarith)
    have h_rpow :
        Tendsto (fun h ↦ (∫ s in Icc t T, ‖deriv (z h) s - deriv y s‖ ^ p) ^ (1 / p))
          atTop (𝓝 0) := by
      simpa [one_div, Real.zero_rpow hp_pos.ne'] using h_deriv_p_tend.rpow_const (Or.inr hp_pos.le)
    simpa using ENNReal.tendsto_ofReal h_rpow
  have h_elp_val : Tendsto (fun h ↦ eLpNorm (fun s ↦ z h s - y s)
      (ENNReal.ofReal p) (volume.restrict (Icc t T))) atTop (𝓝 0) := by
    have h_le : ∀ h, eLpNorm (fun s ↦ z h s - y s) (ENNReal.ofReal p)
        (volume.restrict (Icc t T)) ≤
        (volume (Icc t T)) ^ p⁻¹ * ENNReal.ofReal (2 * ∫ u in A h, ‖deriv y u‖) := by
      intro h
      have hmeas : AEStronglyMeasurable (fun s ↦ z h s - y s) (volume.restrict (Icc t T)) :=
        (((hprop h).2.2.1.continuousOn).sub
          (uIcc_of_le htT.le ▸ hy_ac.continuousOn)).aestronglyMeasurable measurableSet_Icc
      have h_ae : ∀ᵐ s ∂volume.restrict (Icc t T),
          ‖z h s - y s‖ ≤ 2 * ∫ u in A h, ‖deriv y u‖ := by
        rw [ae_restrict_iff' measurableSet_Icc]
        exact Eventually.of_forall fun s hs ↦ h_unif_bound h s hs
      have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
      simpa [Measure.restrict_apply_univ, hpr] using
        eLpNorm_le_of_ae_bound (p := ENNReal.ofReal p) hmeas h_ae
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun _ ↦ bot_le) h_le
    have h_enn :
        Tendsto (fun h ↦ ENNReal.ofReal (2 * ∫ u in A h, ‖deriv y u‖)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hA_int1_tend.const_mul 2)
    simpa using ENNReal.Tendsto.const_mul h_enn
      (.inr (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 (by linarith : 0 ≤ p))
        (measure_Icc_lt_top (a := t) (b := T) (μ := volume)).ne))
  exact ⟨z, A, K, hprop, h_unif, h_deriv_p_tend, h_elp_deriv, h_elp_val⟩

end MainTheorems

/-! ### 6. Positive `W^{1,1}` and Non-Lipschitz Sharpness Witnesses -/

section Witness

private lemma hasDerivAt_rpow_max_zero_one_third {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun x : ℝ ↦ (max x 0) ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * s ^ (-2 / 3 : ℝ)) s := by
  have h_ev : (fun x : ℝ ↦ (max x 0) ^ (1 / 3 : ℝ)) =ᶠ[𝓝 s]
      fun x : ℝ ↦ x ^ (1 / 3 : ℝ) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun x hx ↦ by simp [max_eq_left hx.le]
  have hd := Real.hasDerivAt_rpow_const (x := s) (p := (1 / 3 : ℝ)) (Or.inl hs.ne')
  rw [show ((1 / 3 : ℝ) - 1) = (-2 / 3 : ℝ) by norm_num] at hd
  exact hd.congr_of_eventuallyEq h_ev

/-- The cube-root ramp `s ↦ (max s 0) ^ (1 / 3)` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_rpow_max_zero_one_third :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ (max s 0) ^ (1 / 3 : ℝ)) 0 1 := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (max s 0) ^ (1 / 3 : ℝ)) (uIcc 0 1) :=
    ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by norm_num)).continuousOn
  have hi : IntervalIntegrable (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ (-2 / 3 : ℝ)) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -2 / 3)).const_mul _
  refine hcont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
    (fun s hs ↦ ?_) hi
  simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, sdiff_empty] at hs
  exact hasDerivAt_rpow_max_zero_one_third hs.1

/-- The derivative of `s ↦ (max s 0) ^ (1 / 3)` belongs to `L¹([0, 1])`. -/
theorem memLp_deriv_rpow_max_zero_one_third :
    MemLp (deriv (fun s : ℝ ↦ (max s 0) ^ (1 / 3 : ℝ))) (ENNReal.ofReal 1)
      (volume.restrict (Icc 0 1)) := by
  rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
  have hi : Integrable (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ (-2 / 3 : ℝ))
      (volume.restrict (Icc 0 1)) := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := 1) (by norm_num : (-1 : ℝ) < -2 / 3)).const_mul (1 / 3 : ℝ)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h0
    change Integrable (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ (-2 / 3 : ℝ))
      (volume.restrict (Ioc 0 1)) at h0
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h0
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hi ⊢
  exact hi.congr ((ae_restrict_iff' measurableSet_Ioo).2
    (Eventually.of_forall fun s hs ↦ (hasDerivAt_rpow_max_zero_one_third hs.1).deriv.symm))

/-- The cube-root ramp `s ↦ (max s 0) ^ (1 / 3)` is not Lipschitz on `[0, 1]`. -/
theorem not_lipschitzOnWith_rpow_max_zero_one_third :
    ∀ K : NNReal, ¬ LipschitzOnWith K (fun s : ℝ ↦ (max s 0) ^ (1 / 3 : ℝ)) (Icc 0 1) := by
  intro K hK
  obtain ⟨n, hn⟩ := exists_nat_gt (K : ℝ)
  have hn1 : 1 ≤ n := by
    by_contra! hlt
    rw [Nat.lt_one_iff.1 hlt, Nat.cast_zero] at hn
    exact hn.not_ge K.coe_nonneg
  have hn_pos : (0 : ℝ) < n := by positivity
  set x : ℝ := ((n : ℝ) ^ 3)⁻¹
  have hx_mem : x ∈ Icc 0 1 :=
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (mod_cast hn1))⟩
  have hdist := hK.dist_le_mul x hx_mem 0 ⟨le_rfl, zero_le_one⟩
  have hfx : (max x 0) ^ (1 / 3 : ℝ) = (n : ℝ)⁻¹ := by
    rw [max_eq_left hx_mem.1, Real.inv_rpow (pow_nonneg hn_pos.le 3),
      ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le]
    norm_num
  rw [Real.dist_eq, hfx, max_self, Real.zero_rpow (by norm_num), sub_zero,
    abs_of_pos (inv_pos.2 hn_pos), Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist
  have hsq : (n : ℝ) ^ 2 ≤ K := by
    have hmul := mul_le_mul_of_nonneg_right hdist (pow_pos hn_pos 3).le
    have h1 : (n : ℝ)⁻¹ * (n : ℝ) ^ 3 = (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
    have h2 : (K : ℝ) * ((n : ℝ) ^ 3)⁻¹ * (n : ℝ) ^ 3 = K := by field_simp [hn_pos.ne']
    rwa [h1, h2] at hmul
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ (mod_cast hn1) (by norm_num)
  linarith

/-- Sharpness witness: applying `TauCeti.exists_lusinLipschitz_affine_approx` to the
`W^{1,1}([0, 1])` cube-root ramp `s ↦ (max s 0) ^ (1 / 3)` yields Lusin–Lipschitz approximations
whose exceptional open set `A` must be nonempty. -/
theorem exists_lusinLipschitz_nonempty_rpow_max_zero_one_third {ε : ℝ} (hε : 0 < ε) :
    ∃ (z : ℝ → ℝ) (A : Set ℝ) (K : NNReal),
      IsOpen A ∧ A ⊆ Ioo 0 1 ∧ A.Nonempty ∧
      LipschitzOnWith K z (Icc 0 1) ∧
      EqOn z (fun s : ℝ ↦ (max s 0) ^ (1 / 3 : ℝ)) (Icc 0 1 \ A) ∧
      volume A ≤ ENNReal.ofReal ε := by
  obtain ⟨z, A, K, hA_open, hA_sub, hz_lip, _, _, hz_eq, _, _, hA_eps, _⟩ :=
    exists_lusinLipschitz_affine_approx zero_lt_one le_rfl
      absolutelyContinuousOnInterval_rpow_max_zero_one_third
      memLp_deriv_rpow_max_zero_one_third hε
  have hA_ne : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hA_empty
    rw [hA_empty, sdiff_empty] at hz_eq
    refine not_lipschitzOnWith_rpow_max_zero_one_third K ?_
    rw [lipschitzOnWith_iff_dist_le_mul] at hz_lip ⊢
    exact fun x hx y hy ↦ by simpa [hz_eq hx, hz_eq hy] using hz_lip x hx y hy
  exact ⟨z, A, K, hA_open, hA_sub, hA_ne, hz_lip, hz_eq, hA_eps⟩

end Witness

end TauCeti
