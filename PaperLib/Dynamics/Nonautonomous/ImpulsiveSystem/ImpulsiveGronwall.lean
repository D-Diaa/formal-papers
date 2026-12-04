/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Nonautonomous.ImpulsiveSystem.Basic
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Dynamics.Nonautonomous.ImpulsiveSystem.CaratheodoryExistence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Simeonov–Bainov Impulsive Grönwall Inequality and Rank-1 Measurable Matrix Selection

Foundational analytical inequalities and measurable selection tools for impulsive
differential equations:

1. **Simeonov–Bainov Impulsive Grönwall Inequality**:
   If $p$ is monotone nondecreasing on $[t_0, T]$ with $p(t_0) \ge 0$, $a \in L^1([t_0, T])$ is
   a.e. nonnegative, $b(s) \ge 0$ at impulse times $s \in \sigma \cap (t_0, T]$, and $y \ge 0$ is
   piecewise continuous on $[t_0, T]$ with left limits $y_{\mathrm{left}}(s)$ satisfying
   $$y(t) \le p(t) + \int_{t_0}^t a(s) y(s)\,ds
     + \sum_{s \in \sigma \cap (t_0, t]} b(s) y_{\mathrm{left}}(s),$$
   then for all $t \in [t_0, T]$,
   $$y(t) \le p(t) \exp\left(\int_{t_0}^t a(s)\,ds\right)
     \prod_{s \in \sigma \cap (t_0, t]} (1 + b(s))
   \le p(t) \exp\left(\int_{t_0}^t a(s)\,ds + \sum_{s \in \sigma \cap (t_0, t]} b(s)\right).$$
2. **Explicit Rank-1 Measurable Matrix Selection**:
   Given measurable/a.e.-strongly-measurable curves $g, x : \mathbb{R} \to \mathbb{R}^n$ and
   scalars $N, h : \mathbb{R} \to \mathbb{R}_{\ge 0}$ satisfying $\|g(t)\| \le N(t)\|x(t)\| + h(t)$,
   the explicit rank-1 matrix selector
   $$A(t) = \frac{\min(\|g(t)\| / \|x(t)\|,\, N(t))}{\|g(t)\|\,\|x(t)\|} g(t) x(t)^{\mathsf{T}}$$
   (with $A(t) = 0$ when $\|g(t)\| = 0$ or $\|x(t)\| = 0$) satisfies
   $\|A(t)\|_{2,\mathrm{op}} \le N(t)$, $\|g(t) - A(t)x(t)\| \le h(t)$, and preserves Borel
   measurability and `AEStronglyMeasurable`.
3. **Concrete Non-Vacuity and Sharpness Witnesses**:
   Private non-vacuity and sharpness witnesses verify exact equality attainment in the
   Simeonov–Bainov impulsive Grönwall inequality, concrete $\mathbb{R}^2$ rank-1 matrix selection
   bounds, global impulsive existence for time-discontinuous Carathéodory systems, and finite-time
   Riccati blow-up.

## Main declarations

* `PaperLib.Dynamics.le_mul_exp_integral_mul_prod_of_impulsive_gronwall`,
  `PaperLib.Dynamics.le_mul_exp_integral_add_sum_of_impulsive_gronwall`: Simeonov–Bainov impulsive
  Grönwall inequalities in product and exponential-sum forms.
* `PaperLib.Dynamics.rankOneSelectionMatrix`, `PaperLib.Dynamics.rankOneSelectionMatrix_def`,
  `PaperLib.Dynamics.rankOneSelectionMatrix_of_norm_eq_zero`,
  `PaperLib.Dynamics.rankOneSelectionMatrix_of_norm_ne_zero`,
  `PaperLib.Dynamics.norm_rankOneSelectionMatrix_le`,
  `PaperLib.Dynamics.norm_sub_rankOneSelectionMatrix_mulVec_le`,
  `PaperLib.Dynamics.measurable_rankOneSelectionMatrix`,
  `PaperLib.Dynamics.aestronglyMeasurable_rankOneSelectionMatrix`,
  `PaperLib.Dynamics.exists_matrix_selection_on_Icc`,
  `PaperLib.Dynamics.exists_aestronglyMeasurable_matrix_selection_on_Icc`: explicit rank-1
  measurable matrix selection with $L^2$-operator norm and residual bounds.
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal RealInnerProductSpace

namespace PaperLib.Dynamics

/-! ### 1. Simeonov–Bainov Impulsive Grönwall Inequality -/

section ImpulsiveGronwall

private lemma integrableOn_mul_continuousOn {k u : ℝ → ℝ} {a b : ℝ}
    (hk : IntegrableOn k (Set.Icc a b)) (hu : ContinuousOn u (Set.Icc a b)) :
    IntegrableOn (fun s ↦ k s * u s) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine Integrable.mono' (hk.norm.mul_const (max M 0))
    (hk.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma integral_mul_exp_integral {k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hk : IntegrableOn k (Set.Icc a b)) :
    (∫ s in a..b, k s * Real.exp (∫ u in a..s, k u)) = Real.exp (∫ u in a..b, k u) - 1 := by
  let K : ℝ → ℝ := fun t ↦ ∫ u in a..t, k u
  have hk_i : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hk
  have hK_ac : AbsolutelyContinuousOnInterval K a b :=
    hk_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t ↦ Real.exp (K t)) a b :=
    hK_ac.comp_of_contDiffAt (fun _ _ ↦ Real.contDiff_exp.contDiffAt)
  have hV : ∀ᵐ s, s ∈ Set.uIoc a b →
      HasDerivAt (fun t ↦ Real.exp (K t)) (k s * Real.exp (K s)) s := by
    filter_upwards [hk_i.ae_hasDerivAt_integral] with s hs hst
    rw [Set.uIoc_of_le hab] at hst
    have hds := hs (Set.uIcc_of_le hab ▸ Set.Ioc_subset_Icc_self hst) a left_mem_uIcc
    exact ((Real.hasDerivAt_exp (K s)).comp s hds).congr_deriv (mul_comm _ _)
  have hftc := hexp_ac.integral_eq_sub_of_ae_hasDerivAt hV
  simpa [K, intervalIntegral.integral_same] using hftc

private lemma IsImpulseSet.impulsesIn_eq_singleton {σ : Set ℝ} (hσ : IsImpulseSet σ) {a b : ℝ}
    (hab : a < b) (hb : b ∈ σ) (hdisj : Disjoint (Set.Ioo a b) σ) :
    impulsesIn σ a b = [b] := by
  have hchain : List.IsChain (· < ·) (impulsesIn σ a b) := hσ.impulsesIn_chain_lt a b
  have hmem : ∀ r : ℝ, r ∈ impulsesIn σ a b ↔ r = b := by
    intro r
    rw [hσ.mem_impulsesIn_iff]
    refine ⟨fun ⟨hrσ, har, hrb⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hrb with rfl | hlt
      · rfl
      · exact absurd hrσ (Set.disjoint_left.mp hdisj ⟨har, hlt⟩)
    · rintro rfl; exact ⟨hb, hab, le_rfl⟩
  cases hlist : impulsesIn σ a b with
  | nil =>
    have := (hmem b).mpr rfl
    rw [hlist] at this; cases this
  | cons x xs =>
    have hx_eq : x = b := (hmem x).mp (by rw [hlist]; exact List.mem_cons_self)
    subst hx_eq
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy_eq : y = x :=
        (hmem y).mp (by rw [hlist]; exact List.mem_cons_of_mem x List.mem_cons_self)
      rw [hlist, List.isChain_iff_pairwise] at hchain
      have hxy : x < y := (List.pairwise_cons.mp hchain).1 y List.mem_cons_self
      exact absurd hy_eq hxy.ne'

private lemma IsImpulseSet.impulsesIn_cons_decomp {σ : Set ℝ} (hσ : IsImpulseSet σ)
    {a b τ₁ : ℝ} {rest : List ℝ} (hlist : impulsesIn σ a b = τ₁ :: rest) :
    τ₁ ∈ σ ∧ a < τ₁ ∧ τ₁ ≤ b ∧ Disjoint (Set.Ioo a τ₁) σ ∧
      impulsesIn σ a τ₁ = [τ₁] ∧ impulsesIn σ τ₁ b = rest := by
  have hτ₁_mem : τ₁ ∈ impulsesIn σ a b := by rw [hlist]; exact List.mem_cons_self
  obtain ⟨hτ₁_σ, haτ₁, hτ₁_b⟩ := hσ.mem_impulsesIn_iff.mp hτ₁_mem
  have hchain : List.IsChain (· < ·) (τ₁ :: rest) := by
    rw [← hlist]; exact hσ.impulsesIn_chain_lt a b
  have hrest_gt : ∀ r ∈ rest, τ₁ < r := by
    intro r hr; rw [List.isChain_iff_pairwise] at hchain
    exact (List.pairwise_cons.mp hchain).1 r hr
  have hdisj : Disjoint (Set.Ioo a τ₁) σ := by
    rw [Set.disjoint_left]
    intro r hr hrσ
    have hr_in : r ∈ τ₁ :: rest := by
      rw [← hlist]; exact hσ.mem_impulsesIn_iff.mpr ⟨hrσ, hr.1, hr.2.le.trans hτ₁_b⟩
    rcases List.mem_cons.mp hr_in with rfl | hr_rest
    · exact lt_irrefl r hr.2
    · exact (hrest_gt r hr_rest).not_gt hr.2
  have himp₁ : impulsesIn σ a τ₁ = [τ₁] := hσ.impulsesIn_eq_singleton haτ₁ hτ₁_σ hdisj
  have himp₂ : impulsesIn σ τ₁ b = rest := by
    have happ := hσ.impulsesIn_append haτ₁.le hτ₁_b
    rw [hlist, himp₁, List.singleton_append] at happ
    exact (List.cons.inj happ).2.symm
  exact ⟨hτ₁_σ, haτ₁, hτ₁_b, hdisj, himp₁, himp₂⟩

private lemma impulsesIn_eq_nil_of_disjoint_Ioc {σ : Set ℝ} {a b : ℝ}
    (hdisj : Disjoint (Set.Ioc a b) σ) : impulsesIn σ a b = [] := by
  classical
  have hemp : σ ∩ Set.Ioc a b = ∅ := hdisj.symm.inter_eq
  rw [impulsesIn_eq_sort (hemp ▸ Set.finite_empty)]
  simp [hemp]

private lemma piecewise_isBounded_and_aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    {σ : Set ℝ} (hσ : IsImpulseSet σ) {t₀ T : ℝ} (ht₀T : t₀ ≤ T) {y yLeft : ℝ → E}
    (hy_cont : ∀ u v : ℝ, u ≤ v → Set.Icc u v ⊆ Set.Icc t₀ T → Disjoint (Set.Ioo u v) σ →
      (v ∉ σ → ContinuousOn y (Set.Icc u v)) ∧ (v ∈ σ → ContinuousOn y (Set.Ico u v)))
    (hy_left : ∀ s ∈ σ ∩ Set.Ioc t₀ T,
      Filter.Tendsto y (nhdsWithin s (Set.Iio s)) (nhds (yLeft s))) :
    Bornology.IsBounded (y '' Set.Icc t₀ T) ∧
      AEStronglyMeasurable y (volume.restrict (Set.Icc t₀ T)) := by
  classical
  have hasm_y : AEStronglyMeasurable y (volume.restrict (Set.Icc t₀ T)) := by
    let S : Set ℝ := σ ∪ ({t₀, T} : Set ℝ)
    have hS_meas : MeasurableSet S :=
      hσ.isClosed.measurableSet.union
        ((measurableSet_singleton t₀).union (measurableSet_singleton T))
    have hS_null : volume S = 0 :=
      (hσ.countable.union (Set.toFinite ({t₀, T} : Set ℝ)).countable).measure_zero volume
    have hU_ae : (Set.Icc t₀ T \ S) =ᵐ[volume] Set.Icc t₀ T := by
      change ∀ᵐ x ∂volume, x ∈ Set.Icc t₀ T \ S ↔ x ∈ Set.Icc t₀ T
      rw [ae_iff]
      refine measure_mono_null (fun t ht ↦ ?_) hS_null
      by_cases ht_icc : t ∈ Set.Icc t₀ T
      · by_cases htS : t ∈ S
        · exact htS
        · exact absurd ⟨fun h ↦ h.1, fun h ↦ ⟨h, htS⟩⟩ ht
      · exact absurd ht_icc (fun h ↦ ht (by simp [h]))
    have hU_cont : ContinuousOn y (Set.Icc t₀ T \ S) := by
      intro t ht
      have ht_notσ : t ∉ σ := fun h ↦ ht.2 (Or.inl h)
      have ht₀t : t₀ < t := lt_of_le_of_ne ht.1.1 (fun h ↦ ht.2 (Or.inr (Or.inl h.symm)))
      have htT : t < T := lt_of_le_of_ne ht.1.2 (fun h ↦ ht.2 (Or.inr (Or.inr h)))
      obtain ⟨a₁, ha₁t, hdisj_l⟩ := hσ.exists_Ioo_disjoint_left t
      obtain ⟨b₁, htb₁, hdisj_r⟩ := hσ.exists_Ioo_disjoint_right t
      let a : ℝ := max t₀ a₁
      let b : ℝ := min T b₁
      have hat : a < t := max_lt ht₀t ha₁t
      have htb : t < b := lt_min htT htb₁
      have hdisj_ab : Disjoint (Set.Ioo a b) σ := by
        rw [Set.disjoint_left]
        intro r hr hrσ
        rcases lt_trichotomy r t with hrt | rfl | htr
        · exact Set.disjoint_left.mp hdisj_l ⟨(le_max_right t₀ a₁).trans_lt hr.1, hrt⟩ hrσ
        · exact ht_notσ hrσ
        · exact Set.disjoint_left.mp hdisj_r ⟨htr, hr.2.trans_le (min_le_right T b₁)⟩ hrσ
      have hsub_ab : Set.Icc a b ⊆ Set.Icc t₀ T :=
        Set.Icc_subset_Icc (le_max_left t₀ a₁) (min_le_left T b₁)
      have hcont_ab : ContinuousOn y (Set.Ico a b) := by
        by_cases hbσ : b ∈ σ
        · exact (hy_cont a b (hat.trans htb).le hsub_ab hdisj_ab).2 hbσ
        · exact ((hy_cont a b (hat.trans htb).le hsub_ab hdisj_ab).1 hbσ).mono
            Set.Ico_subset_Icc_self
      exact (hcont_ab.continuousAt (Ico_mem_nhds hat htb)).continuousWithinAt
    rw [← Measure.restrict_congr_set hU_ae]
    exact hU_cont.aestronglyMeasurable (measurableSet_Icc.diff hS_meas)
  have hbdd_aux : ∀ n : ℕ, ∀ a b : ℝ, a ≤ b →
      (∀ u v : ℝ, u ≤ v → Set.Icc u v ⊆ Set.Icc a b → Disjoint (Set.Ioo u v) σ →
        (v ∉ σ → ContinuousOn y (Set.Icc u v)) ∧ (v ∈ σ → ContinuousOn y (Set.Ico u v))) →
      (∀ s ∈ σ ∩ Set.Ioc a b,
        Filter.Tendsto y (nhdsWithin s (Set.Iio s)) (nhds (yLeft s))) →
      (impulsesIn σ a b).length = n →
      Bornology.IsBounded (y '' Set.Icc a b) := by
    intro n
    induction n with
    | zero =>
      intro a b hab hcont _ hlen
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hnil : impulsesIn σ a b = [] := List.eq_nil_of_length_eq_zero hlen
        have hb_notσ : b ∉ σ := by
          intro hbσ
          have hmem : b ∈ impulsesIn σ a b := hσ.mem_impulsesIn_iff.mpr ⟨hbσ, hlt, le_rfl⟩
          rw [hnil] at hmem; cases hmem
        have hdisj : Disjoint (Set.Ioo a b) σ := by
          rw [Set.disjoint_left]
          intro r hr hrσ
          have hmem : r ∈ impulsesIn σ a b := hσ.mem_impulsesIn_iff.mpr ⟨hrσ, hr.1, hr.2.le⟩
          rw [hnil] at hmem; cases hmem
        exact (isCompact_Icc.image_of_continuousOn
          ((hcont a b hab Set.Subset.rfl hdisj).1 hb_notσ)).isBounded
    | succ k ih =>
      intro a b _ hcont hleft hlen
      cases hlist : impulsesIn σ a b with
      | nil => rw [hlist] at hlen; simp at hlen
      | cons τ₁ rest =>
        rw [hlist, List.length_cons, Nat.add_right_cancel_iff] at hlen
        obtain ⟨hτ₁_σ, haτ₁, hτ₁_b, hdisj_aτ₁, _, himp_τ₁b⟩ := hσ.impulsesIn_cons_decomp hlist
        have hcont_ico : ContinuousOn y (Set.Ico a τ₁) :=
          (hcont a τ₁ haτ₁.le (Set.Icc_subset_Icc_right hτ₁_b) hdisj_aτ₁).2 hτ₁_σ
        have hlim : Filter.Tendsto y (nhdsWithin τ₁ (Set.Iio τ₁)) (nhds (yLeft τ₁)) :=
          hleft τ₁ ⟨hτ₁_σ, haτ₁, hτ₁_b⟩
        obtain ⟨a', ha'τ₁, ha'_ball⟩ :=
          mem_nhdsLT_iff_exists_Ioo_subset.mp (hlim (Metric.ball_mem_nhds (yLeft τ₁) zero_lt_one))
        let c : ℝ := max a a'
        have hac : a ≤ c := le_max_left a a'
        have hcτ₁ : c < τ₁ := max_lt haτ₁ ha'τ₁
        have hbdd_ac : Bornology.IsBounded (y '' Set.Icc a c) :=
          (isCompact_Icc.image_of_continuousOn
            (hcont_ico.mono (Set.Icc_subset_Ico_right hcτ₁))).isBounded
        have hbdd_cτ₁ : Bornology.IsBounded (y '' Set.Ioo c τ₁) :=
          Metric.isBounded_ball.subset (by
            rintro _ ⟨r, hr, rfl⟩
            exact ha'_ball ⟨(le_max_right a a').trans_lt hr.1, hr.2⟩)
        have hsub_τ₁b : Set.Icc τ₁ b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left haτ₁.le
        have hbdd_τ₁b : Bornology.IsBounded (y '' Set.Icc τ₁ b) :=
          ih τ₁ b hτ₁_b
            (fun u v huv hsub hdisj ↦ hcont u v huv (hsub.trans hsub_τ₁b) hdisj)
            (fun s hs ↦ hleft s ⟨hs.1, haτ₁.trans hs.2.1, hs.2.2⟩)
            (by rw [himp_τ₁b]; exact hlen)
        have hcov : Set.Icc a b = (Set.Icc a c ∪ Set.Ioo c τ₁) ∪ Set.Icc τ₁ b := by
          ext r
          simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioo]
          refine ⟨fun ⟨har, hrb⟩ ↦ ?_, ?_⟩
          · rcases le_or_gt r c with hrc | hcr
            · exact Or.inl (Or.inl ⟨har, hrc⟩)
            · rcases lt_or_ge r τ₁ with hrτ₁ | hτ₁r
              · exact Or.inl (Or.inr ⟨hcr, hrτ₁⟩)
              · exact Or.inr ⟨hτ₁r, hrb⟩
          · rintro ((⟨har, hrc⟩ | ⟨hcr, hrτ₁⟩) | ⟨hτ₁r, hrb⟩)
            · exact ⟨har, hrc.trans (hcτ₁.le.trans hτ₁_b)⟩
            · exact ⟨hac.trans hcr.le, hrτ₁.le.trans hτ₁_b⟩
            · exact ⟨haτ₁.le.trans hτ₁r, hrb⟩
        rw [hcov, Set.image_union, Set.image_union]
        exact (hbdd_ac.union hbdd_cτ₁).union hbdd_τ₁b
  exact ⟨hbdd_aux (impulsesIn σ t₀ T).length t₀ T ht₀T hy_cont hy_left rfl, hasm_y⟩

private lemma impulsive_gronwall_const {σ : Set ℝ} (hσ : IsImpulseSet σ) :
    ∀ n : ℕ, ∀ (t₀ T C : ℝ), t₀ ≤ T → 0 ≤ C → ∀ (a b y yLeft : ℝ → ℝ),
      MeasureTheory.IntegrableOn a (Set.Icc t₀ T) →
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ T), 0 ≤ a t) →
      (∀ s ∈ σ ∩ Set.Ioc t₀ T, 0 ≤ b s) →
      (∀ t ∈ Set.Icc t₀ T, 0 ≤ y t) →
      (∀ u v : ℝ, u ≤ v → Set.Icc u v ⊆ Set.Icc t₀ T → Disjoint (Set.Ioo u v) σ →
        (v ∉ σ → ContinuousOn y (Set.Icc u v)) ∧ (v ∈ σ → ContinuousOn y (Set.Ico u v))) →
      (∀ s ∈ σ ∩ Set.Ioc t₀ T,
        Filter.Tendsto y (nhdsWithin s (Set.Iio s)) (nhds (yLeft s))) →
      (∀ t ∈ Set.Icc t₀ T,
        y t ≤ C + (∫ s in t₀..t, a s * y s) +
          ((impulsesIn σ t₀ t).map (fun s ↦ b s * yLeft s)).sum) →
      (impulsesIn σ t₀ T).length = n →
      ∀ t ∈ Set.Icc t₀ T,
        y t ≤ C * Real.exp (∫ s in t₀..t, a s) *
          ((impulsesIn σ t₀ t).map (fun s ↦ 1 + b s)).prod
  | 0 => by
      intro t₀ T C _ _ a b y yLeft ha_int ha_nn _ _ hy_cont _ hgr hlen t ht
      have hnil : impulsesIn σ t₀ T = [] := List.eq_nil_of_length_eq_zero hlen
      have hdisj_Ioc : Disjoint (Set.Ioc t₀ T) σ := by
        rw [Set.disjoint_left]
        intro r hr hrσ
        have hmem : r ∈ impulsesIn σ t₀ T := hσ.mem_impulsesIn_iff.mpr ⟨hrσ, hr.1, hr.2⟩
        rw [hnil] at hmem; cases hmem
      rcases eq_or_lt_of_le ht.1 with rfl | ht₀t
      · have h0 := hgr t₀ ht
        rw [impulsesIn_eq_nil_of_disjoint_Ioc (by simp : Disjoint (Set.Ioc t₀ t₀) σ)]
        rw [impulsesIn_eq_nil_of_disjoint_Ioc (by simp : Disjoint (Set.Ioc t₀ t₀) σ)] at h0
        simpa using h0
      · have ht_notσ : t ∉ σ := fun htσ ↦
          Set.disjoint_left.mp hdisj_Ioc ⟨ht₀t, ht.2⟩ htσ
        have hdisj_t : Disjoint (Set.Ioo t₀ t) σ :=
          hdisj_Ioc.mono_left (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right ht.2))
        have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
        have hcont_t : ContinuousOn y (Set.Icc t₀ t) :=
          (hy_cont t₀ t ht₀t.le hsub hdisj_t).1 ht_notσ
        have hgr_t : ∀ r ∈ Set.Icc t₀ t, y r ≤ C + ∫ s in t₀..r, a s * y s := by
          intro r hr
          have hnil_r : impulsesIn σ t₀ r = [] := impulsesIn_eq_nil_of_disjoint_Ioc
            (hdisj_Ioc.mono_left (Set.Ioc_subset_Ioc_right (hr.2.trans ht.2)))
          have hr_gr := hgr r (hsub hr)
          rwa [hnil_r, List.map_nil, List.sum_nil, add_zero] at hr_gr
        have hres := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hcont_t
          (ha_int.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub ha_nn)
          hgr_t t (right_mem_Icc.mpr ht₀t.le)
        have hnil_t : impulsesIn σ t₀ t = [] := impulsesIn_eq_nil_of_disjoint_Ioc
          (hdisj_Ioc.mono_left (Set.Ioc_subset_Ioc_right ht.2))
        simpa only [hnil_t, List.map_nil, List.prod_nil, mul_one] using hres
  | k + 1 => by
      intro t₀ T C ht₀T hC a b y yLeft ha_int ha_nn hb_nn hy_nn hy_cont hy_left hgr hlen t ht
      cases hlist : impulsesIn σ t₀ T with
      | nil => rw [hlist] at hlen; simp at hlen
      | cons τ₁ rest =>
        rw [hlist, List.length_cons, Nat.add_right_cancel_iff] at hlen
        obtain ⟨hτ₁_σ, ht₀_τ₁, hτ₁_T, hdisj_t₀τ₁, himp_t₀τ₁, himp_τ₁T⟩ :=
          hσ.impulsesIn_cons_decomp hlist
        obtain ⟨hbdd_y, hmeas_y⟩ := piecewise_isBounded_and_aestronglyMeasurable
          hσ ht₀T hy_cont hy_left
        obtain ⟨My, hMy⟩ := hbdd_y.subset_closedBall (0 : ℝ)
        have hay_int_all : IntegrableOn (fun s ↦ a s * y s) (Set.Icc t₀ T) := by
          refine Integrable.mono' (ha_int.norm.mul_const (max My 0))
            (ha_int.aestronglyMeasurable.mul hmeas_y) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [norm_mul]
          have hs_le : ‖y s‖ ≤ My := by simpa [Metric.mem_closedBall] using hMy ⟨s, hs, rfl⟩
          exact mul_le_mul_of_nonneg_left (hs_le.trans (le_max_left My 0)) (norm_nonneg _)
        have hcont_ico : ContinuousOn y (Set.Ico t₀ τ₁) :=
          (hy_cont t₀ τ₁ ht₀_τ₁.le (Set.Icc_subset_Icc_right hτ₁_T) hdisj_t₀τ₁).2 hτ₁_σ
        have hbound_ico : ∀ r ∈ Set.Ico t₀ τ₁, y r ≤ C * Real.exp (∫ s in t₀..r, a s) := by
          intro r hr
          have hsub : Set.Icc t₀ r ⊆ Set.Icc t₀ T :=
            Set.Icc_subset_Icc_right (hr.2.le.trans hτ₁_T)
          have hgr_r : ∀ u ∈ Set.Icc t₀ r, y u ≤ C + ∫ s in t₀..u, a s * y s := by
            intro u hu
            have hdisj_u : Disjoint (Set.Ioc t₀ u) σ :=
              hdisj_t₀τ₁.mono_left (Set.Ioc_subset_Ioo_right (hu.2.trans_lt hr.2))
            have hu_gr := hgr u (hsub hu)
            rwa [impulsesIn_eq_nil_of_disjoint_Ioc hdisj_u, List.map_nil, List.sum_nil, add_zero]
              at hu_gr
          exact ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
            (hcont_ico.mono (Set.Icc_subset_Ico_right hr.2))
            (ha_int.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub ha_nn)
            hgr_r r (right_mem_Icc.mpr hr.1)
        rcases lt_or_ge t τ₁ with ht_lt | ht_ge
        · have hnil_t : impulsesIn σ t₀ t = [] := impulsesIn_eq_nil_of_disjoint_Ioc
            (hdisj_t₀τ₁.mono_left (Set.Ioc_subset_Ioo_right ht_lt))
          simpa only [hnil_t, List.map_nil, List.prod_nil, mul_one] using hbound_ico t ⟨ht.1, ht_lt⟩
        · have hsub_t₀τ₁ : Set.Icc t₀ τ₁ ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right hτ₁_T
          have ha_t₀τ₁ : IntegrableOn a (Set.Icc t₀ τ₁) := ha_int.mono_set hsub_t₀τ₁
          have hcont_exp : ContinuousOn (fun r ↦ C * Real.exp (∫ s in t₀..r, a s))
              (Set.Icc t₀ τ₁) := by
            rw [← Set.uIcc_of_le ht₀_τ₁.le]
            exact continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
              (intervalIntegral.continuousOn_primitive_interval
                (by rwa [Set.uIcc_of_le ht₀_τ₁.le] : IntegrableOn a (Set.uIcc t₀ τ₁))))
          have hleft_le : yLeft τ₁ ≤ C * Real.exp (∫ s in t₀..τ₁, a s) := by
            have htend_rhs : Filter.Tendsto (fun r ↦ C * Real.exp (∫ s in t₀..r, a s))
                (nhdsWithin τ₁ (Set.Iio τ₁)) (nhds (C * Real.exp (∫ s in t₀..τ₁, a s))) := by
              have hmem : Set.Icc t₀ τ₁ ∈ nhdsWithin τ₁ (Set.Iio τ₁) :=
                Filter.mem_of_superset (Ioo_mem_nhdsLT ht₀_τ₁) Set.Ioo_subset_Icc_self
              exact (hcont_exp τ₁ (right_mem_Icc.mpr ht₀_τ₁.le)).tendsto.mono_left
                (nhdsWithin_le_of_mem hmem)
            refine le_of_tendsto_of_tendsto (hy_left τ₁ ⟨hτ₁_σ, ht₀_τ₁, hτ₁_T⟩) htend_rhs ?_
            exact Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₀_τ₁)
              fun r hr ↦ hbound_ico r ⟨hr.1.le, hr.2⟩
          have hint_jump : (∫ s in t₀..τ₁, a s * y s) ≤
              C * (Real.exp (∫ s in t₀..τ₁, a s) - 1) := by
            have hint_lhs : IntervalIntegrable (fun s ↦ a s * y s) volume t₀ τ₁ :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_τ₁.le).mpr
                (hay_int_all.mono_set hsub_t₀τ₁)
            have hint_rhs : IntervalIntegrable
                (fun s ↦ a s * (C * Real.exp (∫ u in t₀..s, a u))) volume t₀ τ₁ :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_τ₁.le).mpr
                (integrableOn_mul_continuousOn ha_t₀τ₁ hcont_exp)
            have hne_τ₁ : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ τ₁), s ≠ τ₁ := by
              rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
              exact measure_mono_null (fun s hs ↦ by simpa using hs.1) (measure_singleton τ₁)
            have hle_int := intervalIntegral.integral_mono_ae_restrict ht₀_τ₁.le hint_lhs hint_rhs
              (by
                filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_t₀τ₁ ha_nn,
                  ae_restrict_mem measurableSet_Icc, hne_τ₁] with s has hs hne
                exact mul_le_mul_of_nonneg_left
                  (hbound_ico s ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩) has)
            refine hle_int.trans_eq ?_
            have hconst : (∫ s in t₀..τ₁, a s * (C * Real.exp (∫ u in t₀..s, a u))) =
                C * ∫ s in t₀..τ₁, a s * Real.exp (∫ u in t₀..s, a u) := by
              rw [← intervalIntegral.integral_const_mul]
              exact intervalIntegral.integral_congr fun _ _ ↦ by ring
            rw [hconst, integral_mul_exp_integral ht₀_τ₁.le ha_t₀τ₁]
          let C₁ : ℝ := C * Real.exp (∫ u in t₀..τ₁, a u) * (1 + b τ₁)
          have hbτ₁ : 0 ≤ b τ₁ := hb_nn τ₁ ⟨hτ₁_σ, ht₀_τ₁, hτ₁_T⟩
          have hC₁ : 0 ≤ C₁ := by positivity
          have hC₁_bound : C + (∫ s in t₀..τ₁, a s * y s) + b τ₁ * yLeft τ₁ ≤ C₁ := by
            have hb_mul := mul_le_mul_of_nonneg_left hleft_le hbτ₁
            dsimp only [C₁]
            linarith
          have hsub_τ₁T : Set.Icc τ₁ T ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_left ht₀_τ₁.le
          have hgr_τ₁ : ∀ r ∈ Set.Icc τ₁ T,
              y r ≤ C₁ + (∫ s in τ₁..r, a s * y s) +
                ((impulsesIn σ τ₁ r).map (fun s ↦ b s * yLeft s)).sum := by
            intro r hr
            have hr_gr := hgr r (hsub_τ₁T hr)
            have hint_t₀τ₁ : IntervalIntegrable (fun s ↦ a s * y s) volume t₀ τ₁ :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_τ₁.le).mpr
                (hay_int_all.mono_set hsub_t₀τ₁)
            have hint_τ₁r : IntervalIntegrable (fun s ↦ a s * y s) volume τ₁ r :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
                (hay_int_all.mono_set (Set.Icc_subset_Icc ht₀_τ₁.le hr.2))
            rw [← intervalIntegral.integral_add_adjacent_intervals hint_t₀τ₁ hint_τ₁r,
              hσ.impulsesIn_append ht₀_τ₁.le hr.1, himp_t₀τ₁, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton] at hr_gr
            linarith
          have hres := impulsive_gronwall_const hσ k τ₁ T C₁ hτ₁_T hC₁ a b y yLeft
            (ha_int.mono_set hsub_τ₁T) (ae_restrict_of_ae_restrict_of_subset hsub_τ₁T ha_nn)
            (fun s hs ↦ hb_nn s ⟨hs.1, ht₀_τ₁.trans hs.2.1, hs.2.2⟩)
            (fun r hr ↦ hy_nn r (hsub_τ₁T hr))
            (fun u v huv hsub hdisj ↦ hy_cont u v huv (hsub.trans hsub_τ₁T) hdisj)
            (fun s hs ↦ hy_left s ⟨hs.1, ht₀_τ₁.trans hs.2.1, hs.2.2⟩)
            hgr_τ₁ (by rw [himp_τ₁T]; exact hlen) t ⟨ht_ge, ht.2⟩
          have ha_int_t₀τ₁ : IntervalIntegrable a volume t₀ τ₁ :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀_τ₁.le).mpr ha_t₀τ₁
          have ha_int_τ₁t : IntervalIntegrable a volume τ₁ t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht_ge).mpr
              (ha_int.mono_set (Set.Icc_subset_Icc ht₀_τ₁.le ht.2))
          refine hres.trans_eq ?_
          dsimp only [C₁]
          rw [hσ.impulsesIn_append ht₀_τ₁.le ht_ge, himp_t₀τ₁, List.map_append, List.map_singleton,
            List.prod_append, List.prod_singleton,
            ← intervalIntegral.integral_add_adjacent_intervals ha_int_t₀τ₁ ha_int_τ₁t, Real.exp_add]
          ring

/-- **Simeonov–Bainov Impulsive Grönwall Inequality.**
If $p$ is monotone nondecreasing on $[t_0, T]$ with $p(t_0) \ge 0$, $a \in L^1([t_0, T])$ is
a.e. nonnegative, $b(s) \ge 0$ at impulse times $s \in \sigma \cap (t_0, T]$, and $y \ge 0$ is
piecewise continuous on $[t_0, T]$ with left limits $y_{\mathrm{left}}(s)$ on
$\sigma \cap (t_0, T]$ satisfying
$$y(t) \le p(t) + \int_{t_0}^t a(s) y(s)\,ds
  + \sum_{s \in \sigma \cap (t_0, t]} b(s) y_{\mathrm{left}}(s)$$
for all $t \in [t_0, T]$, then for all $t \in [t_0, T]$,
$$y(t) \le p(t) \exp\left(\int_{t_0}^t a(s)\,ds\right)
  \prod_{s \in \sigma \cap (t_0, t]} (1 + b(s)).$$ -/
theorem le_mul_exp_integral_mul_prod_of_impulsive_gronwall
    {σ : Set ℝ} (hσ : IsImpulseSet σ) {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {p a b y yLeft : ℝ → ℝ}
    (hp₀ : 0 ≤ p t₀) (hp_mono : MonotoneOn p (Set.Icc t₀ T))
    (ha_int : MeasureTheory.IntegrableOn a (Set.Icc t₀ T))
    (ha_nn : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ T), 0 ≤ a t)
    (hb_nn : ∀ s ∈ σ ∩ Set.Ioc t₀ T, 0 ≤ b s)
    (hy_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ y t)
    (hy_cont : ∀ u v : ℝ, u ≤ v → Set.Icc u v ⊆ Set.Icc t₀ T → Disjoint (Set.Ioo u v) σ →
      (v ∉ σ → ContinuousOn y (Set.Icc u v)) ∧ (v ∈ σ → ContinuousOn y (Set.Ico u v)))
    (hy_left : ∀ s ∈ σ ∩ Set.Ioc t₀ T,
      Filter.Tendsto y (nhdsWithin s (Set.Iio s)) (nhds (yLeft s)))
    (hgr : ∀ t ∈ Set.Icc t₀ T,
      y t ≤ p t + (∫ s in t₀..t, a s * y s) +
        ((impulsesIn σ t₀ t).map (fun s ↦ b s * yLeft s)).sum) :
    ∀ t ∈ Set.Icc t₀ T,
      y t ≤ p t * Real.exp (∫ s in t₀..t, a s) *
        ((impulsesIn σ t₀ t).map (fun s ↦ 1 + b s)).prod := by
  intro t ht
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ T := Set.Icc_subset_Icc_right ht.2
  have hpt : 0 ≤ p t := hp₀.trans (hp_mono (left_mem_Icc.mpr ht₀T) ht ht.1)
  have hgr_const : ∀ r ∈ Set.Icc t₀ t,
      y r ≤ p t + (∫ s in t₀..r, a s * y s) +
        ((impulsesIn σ t₀ r).map (fun s ↦ b s * yLeft s)).sum := by
    intro r hr
    have hpr : p r ≤ p t := hp_mono (hsub hr) ht hr.2
    linarith [hgr r (hsub hr)]
  exact impulsive_gronwall_const hσ (impulsesIn σ t₀ t).length t₀ t (p t) ht.1 hpt a b y yLeft
    (ha_int.mono_set hsub) (ae_restrict_of_ae_restrict_of_subset hsub ha_nn)
    (fun s hs ↦ hb_nn s ⟨hs.1, hs.2.1, hs.2.2.trans ht.2⟩)
    (fun r hr ↦ hy_nn r (hsub hr))
    (fun u v huv hsub_uv hdisj ↦ hy_cont u v huv (hsub_uv.trans hsub) hdisj)
    (fun s hs ↦ hy_left s ⟨hs.1, hs.2.1, hs.2.2.trans ht.2⟩)
    hgr_const rfl t (right_mem_Icc.mpr ht.1)

private lemma list_prod_one_add_le_exp_sum {b : ℝ → ℝ} :
    ∀ {l : List ℝ}, (∀ s ∈ l, 0 ≤ b s) →
      (l.map (fun s ↦ 1 + b s)).prod ≤ Real.exp ((l.map b).sum)
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    have hxs : ∀ s ∈ xs, 0 ≤ b s := fun s hs ↦ h s (List.mem_cons_of_mem x hs)
    have hprod_nn : 0 ≤ (xs.map (fun s ↦ 1 + b s)).prod :=
      List.prod_nonneg (by
        intro r hr; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr; linarith [hxs s hs])
    exact mul_le_mul (by linarith [Real.add_one_le_exp (b x)])
      (list_prod_one_add_le_exp_sum hxs) hprod_nn (Real.exp_nonneg _)

/-- **Exponential-sum form of the Simeonov–Bainov Impulsive Grönwall Inequality.**
Under the hypotheses of `PaperLib.Dynamics.le_mul_exp_integral_mul_prod_of_impulsive_gronwall`,
using $1 + b(s) \le e^{b(s)}$ yields
$$y(t) \le p(t) \exp\left(\int_{t_0}^t a(s)\,ds
  + \sum_{s \in \sigma \cap (t_0, t]} b(s)\right).$$ -/
theorem le_mul_exp_integral_add_sum_of_impulsive_gronwall
    {σ : Set ℝ} (hσ : IsImpulseSet σ) {t₀ T : ℝ} (ht₀T : t₀ ≤ T)
    {p a b y yLeft : ℝ → ℝ}
    (hp₀ : 0 ≤ p t₀) (hp_mono : MonotoneOn p (Set.Icc t₀ T))
    (ha_int : MeasureTheory.IntegrableOn a (Set.Icc t₀ T))
    (ha_nn : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc t₀ T), 0 ≤ a t)
    (hb_nn : ∀ s ∈ σ ∩ Set.Ioc t₀ T, 0 ≤ b s)
    (hy_nn : ∀ t ∈ Set.Icc t₀ T, 0 ≤ y t)
    (hy_cont : ∀ u v : ℝ, u ≤ v → Set.Icc u v ⊆ Set.Icc t₀ T → Disjoint (Set.Ioo u v) σ →
      (v ∉ σ → ContinuousOn y (Set.Icc u v)) ∧ (v ∈ σ → ContinuousOn y (Set.Ico u v)))
    (hy_left : ∀ s ∈ σ ∩ Set.Ioc t₀ T,
      Filter.Tendsto y (nhdsWithin s (Set.Iio s)) (nhds (yLeft s)))
    (hgr : ∀ t ∈ Set.Icc t₀ T,
      y t ≤ p t + (∫ s in t₀..t, a s * y s) +
        ((impulsesIn σ t₀ t).map (fun s ↦ b s * yLeft s)).sum) :
    ∀ t ∈ Set.Icc t₀ T,
      y t ≤ p t * Real.exp ((∫ s in t₀..t, a s) + ((impulsesIn σ t₀ t).map b).sum) := by
  intro t ht
  have h1 := le_mul_exp_integral_mul_prod_of_impulsive_gronwall hσ ht₀T hp₀ hp_mono
    ha_int ha_nn hb_nn hy_nn hy_cont hy_left hgr t ht
  have hpt : 0 ≤ p t := hp₀.trans (hp_mono (left_mem_Icc.mpr ht₀T) ht ht.1)
  have hprod_le : ((impulsesIn σ t₀ t).map (fun s ↦ 1 + b s)).prod ≤
      Real.exp (((impulsesIn σ t₀ t).map b).sum) := by
    refine list_prod_one_add_le_exp_sum fun s hs ↦ ?_
    obtain ⟨hsσ, ht₀s, hst⟩ := hσ.mem_impulsesIn_iff.mp hs
    exact hb_nn s ⟨hsσ, ht₀s, hst.trans ht.2⟩
  refine h1.trans ?_
  rw [mul_assoc, Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hprod_le (Real.exp_nonneg _)) hpt

end ImpulsiveGronwall

/-! ### 2. Explicit Rank-1 Measurable Matrix Selection -/

section RankOneMatrixSelection

open scoped Matrix.Norms.L2Operator

/-- Explicit rank-1 matrix selector $A(t) \in \mathbb{R}^{n \times n}$ vanishing when
$\|g(t)\| = 0$ or $\|x(t)\| = 0$, and otherwise given by
$$A(t) = \frac{\min(\|g(t)\| / \|x(t)\|,\, N(t))}{\|g(t)\|\,\|x(t)\|} g(t) x(t)^{\mathsf{T}}.$$ -/
@[expose] noncomputable def rankOneSelectionMatrix {n : ℕ} (g x : ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℝ → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if ‖g t‖ = 0 ∨ ‖x t‖ = 0 then 0
  else (min (‖g t‖ / ‖x t‖) (N t) / (‖g t‖ * ‖x t‖)) •
    Matrix.of (fun i j ↦ (g t).ofLp i * (x t).ofLp j)

/-- Definitional unfolding of `PaperLib.Dynamics.rankOneSelectionMatrix`. -/
theorem rankOneSelectionMatrix_def {n : ℕ} (g x : ℝ → EuclideanSpace ℝ (Fin n))
    (N : ℝ → ℝ) (t : ℝ) :
    rankOneSelectionMatrix g x N t =
      if ‖g t‖ = 0 ∨ ‖x t‖ = 0 then 0
      else (min (‖g t‖ / ‖x t‖) (N t) / (‖g t‖ * ‖x t‖)) •
        Matrix.of (fun i j ↦ (g t).ofLp i * (x t).ofLp j) := rfl

@[grind =]
theorem rankOneSelectionMatrix_of_norm_eq_zero {n : ℕ} {g x : ℝ → EuclideanSpace ℝ (Fin n)}
    {N : ℝ → ℝ} {t : ℝ} (h : ‖g t‖ = 0 ∨ ‖x t‖ = 0) :
    rankOneSelectionMatrix g x N t = 0 := by
  rw [rankOneSelectionMatrix_def, ite_eq_left h]

@[simp, grind =]
theorem rankOneSelectionMatrix_of_eq_zero {n : ℕ} {g x : ℝ → EuclideanSpace ℝ (Fin n)}
    {N : ℝ → ℝ} {t : ℝ} (h : g t = 0 ∨ x t = 0) :
    rankOneSelectionMatrix g x N t = 0 :=
  rankOneSelectionMatrix_of_norm_eq_zero (by rcases h with h | h <;> simp [h])

@[simp, grind =]
theorem rankOneSelectionMatrix_of_norm_ne_zero {n : ℕ} {g x : ℝ → EuclideanSpace ℝ (Fin n)}
    {N : ℝ → ℝ} {t : ℝ} (hg : ‖g t‖ ≠ 0) (hx : ‖x t‖ ≠ 0) :
    rankOneSelectionMatrix g x N t =
      (min (‖g t‖ / ‖x t‖) (N t) / (‖g t‖ * ‖x t‖)) •
        Matrix.of (fun i j ↦ (g t).ofLp i * (x t).ofLp j) := by
  rw [rankOneSelectionMatrix_def, ite_eq_right (not_or.mpr ⟨hg, hx⟩)]

private lemma toEuclideanCLM_rankOne_apply {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (Matrix.of (fun i j ↦ u.ofLp i * v.ofLp j)) w = inner ℝ v w • u := by
  ext i
  rw [Matrix.ofLp_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma norm_rankOne_matrix_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.of (fun i j ↦ u.ofLp i * v.ofLp j)‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (n := Fin n) (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    fun w ↦ ?_
  rw [toEuclideanCLM_rankOne_apply, norm_smul, Real.norm_eq_abs]
  calc |inner ℝ v w| * ‖u‖
    _ ≤ (‖v‖ * ‖w‖) * ‖u‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v w) (norm_nonneg u)
    _ = ‖u‖ * ‖v‖ * ‖w‖ := by ring

/-- The $L^2$-operator norm of `PaperLib.Dynamics.rankOneSelectionMatrix g x N t` is at most
`N t` whenever `0 ≤ N t`. -/
theorem norm_rankOneSelectionMatrix_le {n : ℕ} {g x : ℝ → EuclideanSpace ℝ (Fin n)}
    {N : ℝ → ℝ} {t : ℝ} (hN : 0 ≤ N t) :
    ‖rankOneSelectionMatrix g x N t‖ ≤ N t := by
  by_cases hzero : ‖g t‖ = 0 ∨ ‖x t‖ = 0
  · rw [rankOneSelectionMatrix_of_norm_eq_zero hzero, norm_zero]; exact hN
  · obtain ⟨hg, hx⟩ := not_or.mp hzero
    rw [rankOneSelectionMatrix_of_norm_ne_zero hg hx, norm_smul, Real.norm_eq_abs]
    have hg_pos : 0 < ‖g t‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hg)
    have hx_pos : 0 < ‖x t‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
    have hmin_nn : 0 ≤ min (‖g t‖ / ‖x t‖) (N t) := le_min (div_nonneg hg_pos.le hx_pos.le) hN
    have hprod_pos : 0 < ‖g t‖ * ‖x t‖ := mul_pos hg_pos hx_pos
    have hc_nn : 0 ≤ min (‖g t‖ / ‖x t‖) (N t) / (‖g t‖ * ‖x t‖) :=
      div_nonneg hmin_nn hprod_pos.le
    rw [abs_of_nonneg hc_nn]
    calc (min (‖g t‖ / ‖x t‖) (N t) / (‖g t‖ * ‖x t‖)) *
          ‖Matrix.of (fun i j ↦ (g t).ofLp i * (x t).ofLp j)‖
      _ ≤ (min (‖g t‖ / ‖x t‖) (N t) / (‖g t‖ * ‖x t‖)) * (‖g t‖ * ‖x t‖) :=
          mul_le_mul_of_nonneg_left (norm_rankOne_matrix_le (g t) (x t)) hc_nn
      _ = min (‖g t‖ / ‖x t‖) (N t) := div_mul_cancel₀ _ hprod_pos.ne'
      _ ≤ N t := min_le_right _ _

/-- Residual bound for `PaperLib.Dynamics.rankOneSelectionMatrix`: if `0 ≤ h t` and
`‖g t‖ ≤ N t * ‖x t‖ + h t`, then
`‖g t - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (rankOneSelectionMatrix g x N t) (x t)‖`
is at most `h t`. -/
theorem norm_sub_rankOneSelectionMatrix_mulVec_le {n : ℕ}
    {g x : ℝ → EuclideanSpace ℝ (Fin n)} {N h : ℝ → ℝ} {t : ℝ}
    (hh : 0 ≤ h t) (hbound : ‖g t‖ ≤ N t * ‖x t‖ + h t) :
    ‖g t - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (rankOneSelectionMatrix g x N t) (x t)‖ ≤ h t := by
  by_cases hg : ‖g t‖ = 0
  · rw [rankOneSelectionMatrix_of_norm_eq_zero (Or.inl hg), map_zero, zero_apply,
      sub_zero, hg]
    exact hh
  · by_cases hx : ‖x t‖ = 0
    · rw [rankOneSelectionMatrix_of_norm_eq_zero (Or.inr hx), map_zero,
        zero_apply, sub_zero]
      rw [hx, mul_zero, zero_add] at hbound
      exact hbound
    · rw [rankOneSelectionMatrix_of_norm_ne_zero hg hx, map_smul, smul_apply,
        toEuclideanCLM_rankOne_apply, real_inner_self_eq_norm_sq, smul_smul]
      have hg_pos : 0 < ‖g t‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hg)
      have hx_pos : 0 < ‖x t‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hx)
      let α : ℝ := min (‖g t‖ / ‖x t‖) (N t) / (‖g t‖ * ‖x t‖) * ‖x t‖ ^ 2
      have hα_mul_g : α * ‖g t‖ = min (‖g t‖) (N t * ‖x t‖) := by
        have h1 : α * ‖g t‖ = min (‖g t‖ / ‖x t‖) (N t) * ‖x t‖ := by
          dsimp only [α]; field_simp [hg, hx]
        rw [h1, min_mul_of_nonneg _ _ hx_pos.le, div_mul_cancel₀ _ hx]
      have hα_le_one : α ≤ 1 := by
        refine (mul_le_iff_le_one_left hg_pos).mp ?_
        rw [hα_mul_g]
        exact min_le_left _ _
      have hsub : g t - α • g t = (1 - α) • g t := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα_le_one), sub_mul, one_mul,
        hα_mul_g]
      rcases le_or_gt ‖g t‖ (N t * ‖x t‖) with hle | hgt
      · rw [min_eq_left hle, sub_self]; exact hh
      · rw [min_eq_right hgt.le]; linarith

/-- Measurability of `PaperLib.Dynamics.rankOneSelectionMatrix g x N` when `g`, `x`, and `N` are
Borel measurable. -/
theorem measurable_rankOneSelectionMatrix {n : ℕ} {g x : ℝ → EuclideanSpace ℝ (Fin n)}
    {N : ℝ → ℝ} (hg : Measurable g) (hx : Measurable x) (hN : Measurable N) :
    Measurable (rankOneSelectionMatrix g x N) := by
  rw [Matrix.measurable_iff]
  intro i j
  have h_eq : (fun t ↦ rankOneSelectionMatrix g x N t i j) =
      fun t ↦ if ‖g t‖ = 0 ∨ ‖x t‖ = 0 then 0
        else (min (‖g t‖ / ‖x t‖) (N t) / (‖g t‖ * ‖x t‖)) * ((g t).ofLp i * (x t).ofLp j) := by
    ext t
    rw [rankOneSelectionMatrix_def]
    split_ifs <;> simp
  rw [h_eq]
  have hg_norm : Measurable (fun t ↦ ‖g t‖) := hg.norm
  have hx_norm : Measurable (fun t ↦ ‖x t‖) := hx.norm
  have hpred : MeasurableSet {t : ℝ | ‖g t‖ = 0 ∨ ‖x t‖ = 0} :=
    (hg_norm (measurableSet_singleton 0)).union (hx_norm (measurableSet_singleton 0))
  have hgi : Measurable (fun t ↦ (g t).ofLp i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp hg)
  have hxj : Measurable (fun t ↦ (x t).ofLp j) :=
    (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp hx)
  exact Measurable.ite hpred measurable_const
    (((hg_norm.div hx_norm).min hN |>.div (hg_norm.mul hx_norm)).mul (hgi.mul hxj))

private lemma matrix_eq_sum_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M = ∑ i : Fin n, ∑ j : Fin n,
      M i j • (Matrix.single i j (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
  ext i' j'
  simp [Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- Almost-everywhere strong measurability of `PaperLib.Dynamics.rankOneSelectionMatrix g x N`
with respect to any measure `μ` on `ℝ` when `g`, `x`, and `N` are `AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_rankOneSelectionMatrix {n : ℕ}
    {g x : ℝ → EuclideanSpace ℝ (Fin n)} {N : ℝ → ℝ} {μ : MeasureTheory.Measure ℝ}
    (hg : MeasureTheory.AEStronglyMeasurable g μ)
    (hx : MeasureTheory.AEStronglyMeasurable x μ)
    (hN : MeasureTheory.AEStronglyMeasurable N μ) :
    MeasureTheory.AEStronglyMeasurable (rankOneSelectionMatrix g x N) μ := by
  let g' := hg.aemeasurable.mk g
  let x' := hx.aemeasurable.mk x
  let N' := hN.aemeasurable.mk N
  have hm' : Measurable (rankOneSelectionMatrix g' x' N') :=
    measurable_rankOneSelectionMatrix hg.aemeasurable.measurable_mk
      hx.aemeasurable.measurable_mk hN.aemeasurable.measurable_mk
  have hasm' : AEStronglyMeasurable (rankOneSelectionMatrix g' x' N') μ := by
    have heq : rankOneSelectionMatrix g' x' N' =
        ∑ i : Fin n, ∑ j : Fin n, fun t ↦
          rankOneSelectionMatrix g' x' N' t i j •
            (Matrix.single i j (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
      ext t : 1
      rw [matrix_eq_sum_single (rankOneSelectionMatrix g' x' N' t)]
      simp only [Finset.sum_apply]
    rw [heq]
    refine Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
    refine Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_
    have hij : Measurable (fun t ↦ rankOneSelectionMatrix g' x' N' t i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hm')
    exact hij.aestronglyMeasurable.smul_const
      (Matrix.single i j (1 : ℝ) : Matrix (Fin n) (Fin n) ℝ)
  refine hasm'.congr ?_
  filter_upwards [hg.aemeasurable.ae_eq_mk, hx.aemeasurable.ae_eq_mk,
    hN.aemeasurable.ae_eq_mk] with t hgt hxt hNt
  rw [rankOneSelectionMatrix_def, rankOneSelectionMatrix_def, hgt, hxt, hNt]

/-- Pointwise existential matrix selection on a compact interval `Set.Icc a b`. -/
theorem exists_matrix_selection_on_Icc {n : ℕ}
    {g x : ℝ → EuclideanSpace ℝ (Fin n)} {N h : ℝ → ℝ} {a b : ℝ}
    (hN : ∀ t ∈ Set.Icc a b, 0 ≤ N t) (hh : ∀ t ∈ Set.Icc a b, 0 ≤ h t)
    (hbound : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ N t * ‖x t‖ + h t) :
    ∃ A : ℝ → Matrix (Fin n) (Fin n) ℝ,
      (∀ t ∈ Set.Icc a b, ‖A t‖ ≤ N t) ∧
      ∀ t ∈ Set.Icc a b,
        ‖g t - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A t) (x t)‖ ≤ h t :=
  ⟨rankOneSelectionMatrix g x N,
    fun t ht ↦ norm_rankOneSelectionMatrix_le (hN t ht),
    fun t ht ↦ norm_sub_rankOneSelectionMatrix_mulVec_le (hh t ht) (hbound t ht)⟩

/-- `AEStronglyMeasurable` existential matrix selection on a compact interval `Set.Icc a b`. -/
theorem exists_aestronglyMeasurable_matrix_selection_on_Icc {n : ℕ}
    {g x : ℝ → EuclideanSpace ℝ (Fin n)} {N h : ℝ → ℝ} {a b : ℝ}
    (hg : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hx : MeasureTheory.AEStronglyMeasurable x (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hN_meas : MeasureTheory.AEStronglyMeasurable N (MeasureTheory.volume.restrict (Set.Icc a b)))
    (hN : ∀ t ∈ Set.Icc a b, 0 ≤ N t) (hh : ∀ t ∈ Set.Icc a b, 0 ≤ h t)
    (hbound : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ N t * ‖x t‖ + h t) :
    ∃ A : ℝ → Matrix (Fin n) (Fin n) ℝ,
      MeasureTheory.AEStronglyMeasurable A (MeasureTheory.volume.restrict (Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, ‖A t‖ ≤ N t) ∧
      ∀ t ∈ Set.Icc a b,
        ‖g t - Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A t) (x t)‖ ≤ h t :=
  ⟨rankOneSelectionMatrix g x N,
    aestronglyMeasurable_rankOneSelectionMatrix hg hx hN_meas,
    fun t ht ↦ norm_rankOneSelectionMatrix_le (hN t ht),
    fun t ht ↦ norm_sub_rankOneSelectionMatrix_mulVec_le (hh t ht) (hbound t ht)⟩

end RankOneMatrixSelection

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Equality attainment witness for the Simeonov–Bainov impulsive Grönwall inequality:** on
`[0, 2]` with unit impulse `σ = {1}`, `a = 0`, `b(1) = 1`, `p(t) = 1`, the step trajectory
`y(t) = if t < 1 then 1 else 2` attains exact equality `y(2) = 1 * exp(0) * (1 + 1) = 2`. -/
private theorem impulsive_gronwall_equality_witness :
    let σ : Set ℝ := {1}
    let y : ℝ → ℝ := fun t ↦ if t < 1 then 1 else 2
    IsImpulseSet σ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 2,
        y t ≤ 1 + (∫ s in (0 : ℝ)..t, 0 * y s) +
          ((impulsesIn σ 0 t).map (fun _ ↦ 1 * (1 : ℝ))).sum) ∧
      y 2 = 1 * Real.exp (∫ _ in (0 : ℝ)..2, (0 : ℝ)) *
        ((impulsesIn σ 0 2).map (fun _ ↦ 1 + (1 : ℝ))).prod := by
  let σ : Set ℝ := {1}
  have hσ : IsImpulseSet σ := by
    refine ⟨?_, fun T ↦ (Set.finite_singleton 1).subset Set.inter_subset_left⟩
    intro t ht
    rw [Set.mem_singleton_iff.mp ht]
    exact zero_lt_one
  have h1_mem : (1 : ℝ) ∈ σ := Set.mem_singleton 1
  have himp_01 : impulsesIn σ 0 1 = [1] := hσ.impulsesIn_eq_singleton zero_lt_one h1_mem (by
    rw [Set.disjoint_left]
    intro r hr hrσ
    rw [Set.mem_singleton_iff.mp hrσ] at hr
    exact lt_irrefl 1 hr.2)
  have himp_12 : impulsesIn σ 1 2 = [] := impulsesIn_eq_nil_of_disjoint_Ioc (by
    rw [Set.disjoint_left]
    intro r hr hrσ
    rw [Set.mem_singleton_iff.mp hrσ] at hr
    linarith [hr.1])
  have himp_02 : impulsesIn σ 0 2 = [1] := by
    rw [hσ.impulsesIn_append zero_le_one one_le_two, himp_01, himp_12, List.append_nil]
  refine ⟨hσ, fun t _ ↦ ?_, ?_⟩
  · simp only [zero_mul, intervalIntegral.integral_zero, add_zero]
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hdisj : Disjoint (Set.Ioc 0 t) σ := by
        rw [Set.disjoint_left]
        intro r hr hrσ
        rw [Set.mem_singleton_iff.mp hrσ] at hr
        linarith [hr.2]
      rw [ite_eq_left ht1, impulsesIn_eq_nil_of_disjoint_Ioc hdisj]
      simp
    · have himp_0t : impulsesIn σ 0 t = [1] := by
        have happ := hσ.impulsesIn_append zero_le_one ht1
        have hdisj : Disjoint (Set.Ioc 1 t) σ := by
          rw [Set.disjoint_left]
          intro r hr hrσ
          rw [Set.mem_singleton_iff.mp hrσ] at hr
          linarith [hr.1]
        rw [happ, himp_01, impulsesIn_eq_nil_of_disjoint_Ioc hdisj, List.append_nil]
      rw [ite_eq_right (not_lt.mpr ht1), himp_0t]
      norm_num
  · dsimp only
    rw [ite_eq_right (by norm_num : ¬ ((2 : ℝ) < 1)), himp_02]
    norm_num

open scoped Matrix.Norms.L2Operator in
/-- **Concrete rank-1 matrix selection witness on `ℝ²`:** for `g(t) = (2, 0)`, `x(t) = (1, 0)`,
`N(t) = 1`, `h(t) = 1`, the rank-1 matrix selector satisfies `‖A(t)‖ ≤ 1` and
`‖g(t) - A(t) x(t)‖ ≤ 1`. -/
private theorem rankOneSelectionMatrix_fin_two_witness :
    let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![2, 0]
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let N : ℝ → ℝ := fun _ ↦ 1
    let h : ℝ → ℝ := fun _ ↦ 1
    ‖rankOneSelectionMatrix g x N 0‖ ≤ N 0 ∧
      ‖g 0 - Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (rankOneSelectionMatrix g x N 0) (x 0)‖ ≤ h 0 := by
  intro g x N h
  have hg_norm : ‖g 0‖ = 2 := by
    change ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hx_norm : ‖x 0‖ = 1 := by
    change ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1
    rw [EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  have hN0 : 0 ≤ N 0 := zero_le_one
  have hh0 : 0 ≤ h 0 := zero_le_one
  refine ⟨norm_rankOneSelectionMatrix_le hN0,
    norm_sub_rankOneSelectionMatrix_mulVec_le hh0 ?_⟩
  rw [hg_norm, hx_norm]
  change (2 : ℝ) ≤ 1 * 1 + 1
  norm_num

/-- **Discontinuous Carathéodory global impulsive solution witness on `ℝ`:** for the
time-discontinuous vector field `F(t, ξ) = 1_{[0, 1]}(t) · ξ`, impulse times `σ = {1, 2, 3, ...}`,
and jump reset `G(t, z) = z / 2`, a global impulsive solution exists on `[0, ∞)`. -/
private theorem exists_global_impulsiveSol_discontinuous_witness (x₀ : ℝ) :
    ∃ x : ℝ → ℝ,
      IsImpulsiveSolOn (Set.range (fun n : ℕ ↦ (n + 1 : ℝ)))
        (fun t ξ ↦ (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) t * ξ)
        (fun _ z ↦ z / 2) 0 ⊤ x₀ x := by
  let k : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t ξ ↦ k t * ξ
  have hk_meas : Measurable k := measurable_const.indicator measurableSet_Icc
  have hF_meas : ∀ ξ : ℝ, AEStronglyMeasurable (fun t ↦ F t ξ) volume :=
    fun ξ ↦ (hk_meas.mul measurable_const).aestronglyMeasurable
  have hF_cont : ∀ᵐ t ∂volume, Continuous (F t) :=
    Eventually.of_forall fun t ↦ continuous_const.mul continuous_id
  have haff : ∀ a b : ℝ, a ≤ b → ∃ α β : ℝ,
      ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ ξ : ℝ, ‖F t ξ‖ ≤ α * ‖ξ‖ + β := by
    intro _ _ _
    refine ⟨1, 0, Eventually.of_forall fun t ξ ↦ ?_⟩
    have hk_le : |k t| ≤ 1 := by
      dsimp only [k]
      by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]
    calc ‖k t * ξ‖ = |k t| * ‖ξ‖ := by rw [norm_mul, Real.norm_eq_abs]
      _ ≤ 1 * ‖ξ‖ + 0 := by linarith [mul_le_mul_of_nonneg_right hk_le (norm_nonneg ξ)]
  exact exists_global_impulsiveSol_of_affine_growth isImpulseSet_nat_succ
    (IsCaratheodoryLocBounded.of_affine_growth hF_meas hF_cont haff) haff le_rfl x₀

/-- **Sharpness witness for superlinear growth (Riccati finite-time blow-up):** for `F(t, ξ) = ξ²`
and `σ = ∅` on `ℝ` with `x(0) = 1`, no global impulsive solution exists on `[0, ∞)` (the unique
solution `x(t) = 1 / (1 - t)` blows up at `T = 1`). -/
private theorem not_exists_global_impulsiveSol_riccati_witness :
    ¬ ∃ x : ℝ → ℝ, IsImpulsiveSolOn ∅ (fun _ ξ ↦ ξ ^ 2) (fun _ z ↦ z) 0 ⊤ 1 x := by
  rintro ⟨x, hx⟩
  have h1_ico : (1 : ℝ) ∈ IcoTop 0 ⊤ := by rw [icoTop_top]; exact zero_le_one
  have hint : ∀ T ∈ IcoTop (0 : ℝ) ⊤, IntegrableOn (fun s ↦ (x s) ^ 2) (Set.Icc 0 T) := by
    intro T hT
    obtain ⟨R, hR⟩ := (hx.isBounded_image_Icc hT).subset_closedBall (0 : ℝ)
    have hcont_Icc : ContinuousOn x (Set.Icc 0 T) := by
      have hac := (isImpulsiveSolOn_iff.mp hx).2.2.2.2.1 0 (T + 1)
        (by rw [icoTop_top]; exact Set.Ico_subset_Ici_self) (Set.disjoint_empty _) T
        ⟨(mem_icoTop_iff.mp hT).1, lt_add_one T⟩
      exact Set.uIcc_of_le (mem_icoTop_iff.mp hT).1 ▸ hac.continuousOn
    have hcont_sq : ContinuousOn (fun s ↦ (x s) ^ 2) (Set.Icc 0 T) := hcont_Icc.pow 2
    refine Integrable.mono' (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := (max R 0) ^ 2))
      (hcont_sq.aestronglyMeasurable measurableSet_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs_le : ‖x s‖ ≤ max R 0 :=
      (by simpa [Metric.mem_closedBall] using hR ⟨s, hs, rfl⟩ : ‖x s‖ ≤ R).trans (le_max_left R 0)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq := pow_le_pow_left₀ (norm_nonneg (x s)) hs_le 2
    rwa [Real.norm_eq_abs, sq_abs] at hsq
  have hx_pw := (isImpulsiveSolOn_iff_piecewise_integral (T_x := ⊤)
    (F := fun _ ξ ↦ ξ ^ 2) (G := fun _ z ↦ z) isImpulseSet_empty hint).mp hx
  have hac_01 : AbsolutelyContinuousOnInterval x 0 1 :=
    (isImpulsiveSolOn_iff.mp hx).2.2.2.2.1 0 2
      (by rw [icoTop_top]; exact Set.Ico_subset_Ici_self) (Set.disjoint_empty _) 1
      ⟨zero_le_one, by norm_num⟩
  have hcont_01 : ContinuousOn x (Set.Icc 0 1) :=
    Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hac_01.continuousOn
  have hx_ge_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 ≤ x t := by
    intro t ht
    have ht_ico : t ∈ IcoTop 0 ⊤ := by rw [icoTop_top]; exact ht.1
    have hxt := hx_pw.2.2 t ht_ico
    rw [impulsesIn_eq_nil_of_disjoint_Ioc (Set.disjoint_empty _), List.map_nil, List.sum_nil,
      add_zero] at hxt
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (x s) ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ ↦ sq_nonneg _)
    linarith
  have hderiv_01 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt x ((x t) ^ 2) t := by
    intro t ht
    have hint_iv : IntervalIntegrable (fun s ↦ (x s) ^ 2) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr (hint 1 h1_ico)
    have hcont_sq : ContinuousAt (fun s ↦ (x s) ^ 2) t :=
      (hcont_01.pow 2).continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hsm : StronglyMeasurableAtFilter (fun s ↦ (x s) ^ 2) (𝓝 t) volume :=
      ⟨Set.Ioo 0 1, Ioo_mem_nhds ht.1 ht.2,
        ((hcont_01.pow 2).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hd := intervalIntegral.integral_hasDerivAt_right (hint_iv.mono_set
      (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le ht.1.le]
        exact Set.Icc_subset_Icc_right ht.2.le))
      hsm hcont_sq
    have hEq : Filter.EventuallyEq (𝓝 t) (fun r ↦ 1 + ∫ s in (0 : ℝ)..r, (x s) ^ 2) x := by
      refine Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦ ?_
      have hr_ico : r ∈ IcoTop 0 ⊤ := by rw [icoTop_top]; exact hr.1.le
      have hxr := hx_pw.2.2 r hr_ico
      rw [impulsesIn_eq_nil_of_disjoint_Ioc (Set.disjoint_empty _), List.map_nil, List.sum_nil,
        add_zero] at hxr
      exact hxr.symm
    exact (hd.const_add 1).congr_of_eventuallyEq hEq.symm
  let f : ℝ → ℝ := fun t ↦ (x t)⁻¹ + t
  have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
    (hcont_01.inv₀ fun t ht ↦ (zero_lt_one.trans_le (hx_ge_one t ht)).ne').add continuousOn_id
  have hf_const_ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, f t = f (1 / 2) := by
    intro t ht
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ ?_) (fun u hu ↦ ?_) ht (by norm_num)
    · have hu_ne : x u ≠ 0 :=
        (zero_lt_one.trans_le (hx_ge_one u (Set.Ioo_subset_Icc_self hu))).ne'
      exact ((HasDerivAt.inv (hderiv_01 u hu) hu_ne).add
        (hasDerivAt_id u)).differentiableAt.differentiableWithinAt
    · have hu_ne : x u ≠ 0 :=
        (zero_lt_one.trans_le (hx_ge_one u (Set.Ioo_subset_Icc_self hu))).ne'
      have hd := (HasDerivAt.inv (hderiv_01 u hu) hu_ne).add (hasDerivAt_id u)
      have h0 : -((x u) ^ 2) / (x u) ^ 2 + 1 = 0 := by field_simp [hu_ne]; ring
      rw [h0] at hd
      exact hd.deriv
  have hf0 : f 0 = f (1 / 2) := by
    have hmem : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin 0 (Set.Ioi 0) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self
    have htend := (hf_cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem hmem)
    exact tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one)
        fun t ht ↦ (hf_const_ioo t ht).symm))
  have hf1 : f 1 = f (1 / 2) := by
    have hmem : Set.Icc (0 : ℝ) 1 ∈ nhdsWithin 1 (Set.Iio 1) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Set.Ioo_subset_Icc_self
    have htend := (hf_cont 1 (right_mem_Icc.mpr zero_le_one)).tendsto.mono_left
      (nhdsWithin_le_of_mem hmem)
    exact tendsto_nhds_unique htend
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one)
        fun t ht ↦ (hf_const_ioo t ht).symm))
  have hx0 : x 0 = 1 := (isImpulsiveSolOn_iff.mp hx).2.2.1
  have hx1_pos : 0 < x 1 := zero_lt_one.trans_le (hx_ge_one 1 (right_mem_Icc.mpr zero_le_one))
  have hconst : (x 1)⁻¹ + 1 = (x 0)⁻¹ + 0 := hf1.trans hf0.symm
  rw [hx0, inv_one, add_zero] at hconst
  have hinv0 : (x 1)⁻¹ = 0 := by linarith
  exact hx1_pos.ne' (inv_eq_zero.mp hinv0)

end Witnesses

end PaperLib.Dynamics
