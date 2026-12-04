module

public import PaperLib.Probability.Queueing.FluidVariance
public import PaperLib.Probability.Queueing.PoissonNetworkPath

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Autonomous Lipschitz Flows and Functional Strong Law for Poisson Service Networks

This module establishes global existence, Volterra integral representation, and Grönwall
uniqueness on $[0, \infty)$ for autonomous globally Lipschitz ordinary differential equations in a
real Banach space $E$, and proves the functional strong law of large numbers (FSLLN) for
time-changed Poisson-driven Markovian service networks following Ethier--Kurtz (1986),
Mandelbaum--Massey--Reiman (1998), and Pang--Talreja--Whitt (2007).

## Main declarations

- **Global autonomous Lipschitz ODEs on $[0, \infty)$**:
  `ProbabilityTheory.exists_unique_isGlobalODESolutionIci_of_lipschitzWith`,
  `ProbabilityTheory.globalAutonomousFlow`, `ProbabilityTheory.globalAutonomousFlow_zero`,
  `ProbabilityTheory.isGlobalODESolutionIci_globalAutonomousFlow`,
  `ProbabilityTheory.eqOn_globalAutonomousFlow`,
  `ProbabilityTheory.globalAutonomousFlow_eq_integral`.
- **Functional strong law of large numbers for Poisson service networks**:
  `ProbabilityTheory.tendstoUniformlyOn_poissonNetwork_fluidLimit`.
- **Positive and negative sharpness witnesses**:
  `ProbabilityTheory.exists_linearDeath_poissonNetwork_fluidLimit_witness`,
  `ProbabilityTheory.not_isGlobalODESolutionIci_const_one_linearDeath`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology Nat

namespace ProbabilityTheory

section AutonomousODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma glue_hasDerivWithinAt_Icc_autonomous {F : E → E} {t₀ t₁ t₂ : ℝ}
    (ht₀₁ : t₀ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) {α₁ α₂ : ℝ → E} (hjoin : α₂ t₁ = α₁ t₁)
    (hd₁ : ∀ t ∈ Icc t₀ t₁, HasDerivWithinAt α₁ (F (α₁ t)) (Icc t₀ t₁) t)
    (hd₂ : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt α₂ (F (α₂ t)) (Icc t₁ t₂) t) :
    let α : ℝ → E := fun t ↦ if t ≤ t₁ then α₁ t else α₂ t
    α t₀ = α₁ t₀ ∧ ∀ t ∈ Icc t₀ t₂, HasDerivWithinAt α (F (α t)) (Icc t₀ t₂) t := by
  intro α
  have heq₁ : EqOn α α₁ (Icc t₀ t₁) := fun _ hs ↦ ite_eq_left_iff.mpr fun hc ↦ absurd hs.2 hc
  have heq₂ : EqOn α α₂ (Icc t₁ t₂) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · simp [α, hjoin]
    · exact ite_eq_right_iff.mpr fun hc ↦ absurd hc hlt.not_ge
  refine ⟨ite_eq_left_iff.mpr fun hc ↦ absurd ht₀₁ hc, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₁ with hlt | rfl | hgt
  · exact ((heq₁ ⟨ht.1, hlt.le⟩).symm ▸ (hd₁ t ⟨ht.1, hlt.le⟩).congr_of_mem heq₁
      ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio t₁, Iio_mem_nhds hlt, fun _ hs ↦ ⟨hs.2.1, hs.1.le⟩⟩)
  · have m₁ : t ∈ Icc t₀ t := ⟨ht₀₁, le_rfl⟩; have m₂ : t ∈ Icc t t₂ := ⟨le_rfl, ht₁₂⟩
    have hdl := (heq₁ m₁).symm ▸ (hd₁ t m₁).congr_of_mem heq₁ m₁
    have hdr := (heq₂ m₂).symm ▸ (hd₂ t m₂).congr_of_mem heq₂ m₂
    simpa only [Icc_union_Icc_eq_Icc ht₀₁ ht₁₂] using hdl.union hdr
  · exact ((heq₂ ⟨hgt.le, ht.2⟩).symm ▸ (hd₂ t ⟨hgt.le, ht.2⟩).congr_of_mem heq₂
      ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi t₁, Ioi_mem_nhds hgt, fun _ hs ↦ ⟨hs.1.le, hs.2.2⟩⟩)

private lemma exists_hasDerivWithinAt_Icc_autonomous [CompleteSpace E] {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) {T : ℝ} (hT : 0 ≤ T) (x₀ : E) :
    ∃ α : ℝ → E, ContinuousOn α (Icc 0 T) ∧ α 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt α (F (α t)) (Icc 0 T) t := by
  set N : ℕ := Nat.ceil (2 * (K : ℝ) * T) + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  set δ : ℝ := T / N; have hδ_nn : 0 ≤ δ := div_nonneg hT hN_pos.le
  have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
    have hceil : 2 * (K : ℝ) * T ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    rw [show (K : ℝ) * δ = ((K : ℝ) * T) / N by dsimp [δ]; ring, div_le_iff₀ hN_pos]; linarith
  have hind : ∀ k : ℕ, k ≤ N → ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc 0 ((k : ℝ) * δ), HasDerivWithinAt α (F (α t)) (Icc 0 ((k : ℝ) * δ)) t := by
    intro k hk; induction k with
    | zero =>
      refine ⟨fun _ ↦ x₀, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul] at ht ⊢
      rcases le_antisymm ht.2 ht.1 with rfl
      rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]; simp
    | succ m ih =>
      obtain ⟨α₁, hα₁_0, hd₁⟩ := ih (Nat.le_of_succ_le hk)
      set t₁ : ℝ := (m : ℝ) * δ; set t₂ : ℝ := ((m + 1 : ℕ) : ℝ) * δ
      have ht₀₁ : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg m) hδ_nn
      have ht₂_eq : t₂ = t₁ + δ := by dsimp [t₁, t₂]; push_cast; ring
      have ht₁₂ : t₁ ≤ t₂ := by linarith
      set M₀ : ℝ≥0 := ⟨‖F (α₁ t₁)‖, norm_nonneg _⟩
      set a : ℝ≥0 := 2 * M₀ * Real.toNNReal (t₂ - t₁); set L : ℝ≥0 := M₀ + K * a
      have hpl : IsPicardLindelof (fun _ ↦ F) ⟨t₁, ⟨le_rfl, ht₁₂⟩⟩ (α₁ t₁) a 0 L K := by
        refine ⟨fun _ _ ↦ hF.lipschitzOnWith, fun _ _ ↦ continuousOn_const, fun _ _ x hx ↦ ?_, ?_⟩
        · exact ((norm_le_insert' (F x) (F (α₁ t₁))).trans_eq (by rw [dist_eq_norm])).trans
            ((add_le_add le_rfl ((hF.dist_le_mul x (α₁ t₁)).trans
              (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) K.coe_nonneg))).trans_eq
              (by push_cast [L]; rfl))
        · simp only [sub_self, NNReal.coe_zero, sub_zero, max_eq_left (sub_nonneg.mpr ht₁₂)]
          have ha_eq : (a : ℝ) = 2 * (M₀ : ℝ) * δ := by
            push_cast [a]; rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht₁₂), ht₂_eq,
              add_sub_cancel_left]
          have hL_eq : (L : ℝ) = (M₀ : ℝ) + (K : ℝ) * (a : ℝ) := by push_cast [L]; rfl
          rw [hL_eq, ht₂_eq, add_sub_cancel_left]; nlinarith [a.coe_nonneg, ha_eq]
      obtain ⟨α₂, hα₂_t₁, hd₂⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
      obtain ⟨h0, hd⟩ := glue_hasDerivWithinAt_Icc_autonomous ht₀₁ ht₁₂ hα₂_t₁ hd₁ hd₂
      exact ⟨fun t ↦ if t ≤ t₁ then α₁ t else α₂ t, h0.trans hα₁_0, hd⟩
  obtain ⟨α, hα0, hd⟩ := hind N le_rfl
  rw [show (N : ℝ) * δ = T from mul_div_cancel₀ T hN_pos.ne'] at hd
  exact ⟨α, HasDerivWithinAt.continuousOn hd, hα0, hd⟩

private lemma eq_add_integral_of_isGlobalODESolutionIci [CompleteSpace E] {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) {x₀ : E} {x : ℝ → E}
    (hx : IsGlobalODESolutionIci (fun _ ↦ F) x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    x t = x₀ + ∫ s in (0 : ℝ)..t, F (x s) := by
  have hpic := ODE.picard_eq_of_hasDerivAt (f := fun _ : ℝ ↦ F) (t₀ := (0 : ℝ)) (u := univ)
    (hf := (hF.continuous.comp continuous_snd).continuousOn)
    (hα := fun t' ht' ↦ by rw [uIcc_of_le ht] at ht' ⊢; exact hx.hasDerivWithinAt_Icc t ht')
    (hmap := fun _ _ ↦ mem_univ _)
  rw [ODE.picard_apply, hx.apply_zero] at hpic; exact hpic.symm

/-- Global existence, integral representation, and uniqueness on `[0, ∞)` for an autonomous
globally Lipschitz ODE `x'(t) = F(x(t))` in a real Banach space `E`. -/
theorem exists_unique_isGlobalODESolutionIci_of_lipschitzWith [CompleteSpace E]
    {F : E → E} {K : ℝ≥0} (hF : LipschitzWith K F) (x₀ : E) :
    ∃ x : ℝ → E, IsGlobalODESolutionIci (fun _ ↦ F) x₀ x ∧
      (∀ t : ℝ, 0 ≤ t → x t = x₀ + ∫ s in (0 : ℝ)..t, F (x s)) ∧
      ∀ y : ℝ → E, IsGlobalODESolutionIci (fun _ ↦ F) x₀ y → EqOn y x (Ici 0) := by
  have hloc : ∀ T : ℝ, 0 ≤ T → ∃ α : ℝ → E, ContinuousOn α (Icc 0 T) ∧ α 0 = x₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt α (F (α t)) (Icc 0 T) t :=
    fun T hT ↦ exists_hasDerivWithinAt_Icc_autonomous hF hT x₀
  choose α hα_cont hα_0 hα_deriv using hloc
  have huniq_Icc : ∀ {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (h12 : T₁ ≤ T₂),
      EqOn (α T₁ hT₁) (α T₂ hT₂) (Icc 0 T₁) := by
    intro T₁ T₂ hT₁ hT₂ h12
    refine ODE_solution_unique (fun _ ↦ hF) (hα_cont T₁ hT₁) (fun t ht ↦ ?_)
      ((hα_cont T₂ hT₂).mono (Icc_subset_Icc_right h12)) (fun t ht ↦ ?_)
      ((hα_0 T₁ hT₁).trans (hα_0 T₂ hT₂).symm)
    · exact (hα_deriv T₁ hT₁ t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    · exact ((hα_deriv T₂ hT₂ t ⟨ht.1, ht.2.le.trans h12⟩).mono
        (Icc_subset_Icc_right h12)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  let x : ℝ → E := fun t ↦ α (max t 0 + 1) (by positivity) t
  have hx_eq : ∀ {T : ℝ} (hT : 0 ≤ T), EqOn x (α T hT) (Icc 0 T) := by
    intro T hT t ht
    have ht1_nn : 0 ≤ max t 0 + 1 := by positivity
    rcases le_total (max t 0 + 1) T with hle | hle
    · exact huniq_Icc ht1_nn hT hle ⟨ht.1, by simp [max_eq_left ht.1]⟩
    · exact (huniq_Icc hT ht1_nn hle ht).symm
  have hx_sol : IsGlobalODESolutionIci (fun _ ↦ F) x₀ x := by
    refine ⟨?_, (hx_eq le_rfl ⟨le_rfl, le_rfl⟩).trans (hα_0 0 le_rfl), ?_⟩
    · intro t ht
      have ht1_nn : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
      have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
      exact (((hα_cont (t + 1) ht1_nn) t ⟨ht, by linarith⟩).congr
        (fun s hs ↦ hx_eq ht1_nn hs) (hx_eq ht1_nn ⟨ht, by linarith⟩)).mono_of_mem_nhdsWithin
          hnhds
    · intro t ht
      have ht1_nn : 0 ≤ t + 1 := by linarith [mem_Ici.mp ht]
      have hnhds : Icc 0 (t + 1) ∈ 𝓝[Ici 0] t :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Iio (t + 1), Iio_mem_nhds (by linarith), fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
      have hd := (hα_deriv (t + 1) ht1_nn t ⟨ht, by linarith⟩).congr_of_mem (hx_eq ht1_nn)
        ⟨ht, by linarith⟩
      rw [← hx_eq ht1_nn ⟨ht, by linarith⟩] at hd
      exact hd.mono_of_mem_nhdsWithin hnhds
  refine ⟨x, hx_sol, fun t ht ↦ eq_add_integral_of_isGlobalODESolutionIci hF hx_sol ht, ?_⟩
  intro y hy t ht
  exact ODE_solution_unique (fun _ ↦ hF) (hy.continuousOn_Icc t)
    (fun s hs ↦ hy.hasDerivWithinAt_Ici hs.1) (hx_sol.continuousOn_Icc t)
    (fun s hs ↦ hx_sol.hasDerivWithinAt_Ici hs.1) (hy.apply_zero.trans hx_sol.apply_zero.symm)
    ⟨ht, le_rfl⟩

/-- Canonical global solution on `[0, ∞)` of an autonomous ODE `x' = F(x)` starting at `x₀` in a
real Banach space `E` when `F` is globally Lipschitz (and constantly `x₀` otherwise). -/
noncomputable def globalAutonomousFlow [CompleteSpace E] (F : E → E) (x₀ : E) : ℝ → E := by
  classical
  exact if h : ∃ K : ℝ≥0, LipschitzWith K F then
    Classical.choose (exists_unique_isGlobalODESolutionIci_of_lipschitzWith h.choose_spec x₀)
  else fun _ ↦ x₀

/-- Initial condition `globalAutonomousFlow F x₀ 0 = x₀`. -/
@[simp, grind =] theorem globalAutonomousFlow_zero [CompleteSpace E] (F : E → E) (x₀ : E) :
    globalAutonomousFlow F x₀ 0 = x₀ := by
  classical
  unfold globalAutonomousFlow
  split_ifs with h
  · exact (Classical.choose_spec
      (exists_unique_isGlobalODESolutionIci_of_lipschitzWith h.choose_spec x₀)).1.apply_zero
  · rfl

/-- When `F` is globally Lipschitz, `globalAutonomousFlow F x₀` is a global ODE solution of
`x' = F(x)` on `[0, ∞)` starting at `x₀`. -/
theorem isGlobalODESolutionIci_globalAutonomousFlow [CompleteSpace E] {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) (x₀ : E) :
    IsGlobalODESolutionIci (fun _ ↦ F) x₀ (globalAutonomousFlow F x₀) := by
  classical
  have hex : ∃ K' : ℝ≥0, LipschitzWith K' F := ⟨K, hF⟩
  unfold globalAutonomousFlow
  split_ifs
  exact (Classical.choose_spec
    (exists_unique_isGlobalODESolutionIci_of_lipschitzWith hex.choose_spec x₀)).1

/-- Uniqueness on `[0, ∞)`: every global ODE solution of a globally Lipschitz autonomous vector
field `F` starting at `x₀` coincides with `globalAutonomousFlow F x₀` on `[0, ∞)`. -/
theorem eqOn_globalAutonomousFlow [CompleteSpace E] {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) {x₀ : E} {y : ℝ → E}
    (hy : IsGlobalODESolutionIci (fun _ ↦ F) x₀ y) :
    EqOn y (globalAutonomousFlow F x₀) (Ici 0) := by
  classical
  have hex : ∃ K' : ℝ≥0, LipschitzWith K' F := ⟨K, hF⟩
  unfold globalAutonomousFlow
  split_ifs
  exact (Classical.choose_spec
    (exists_unique_isGlobalODESolutionIci_of_lipschitzWith hex.choose_spec x₀)).2.2 y hy

/-- Integral equation satisfied by `globalAutonomousFlow F x₀` on `[0, ∞)` for globally Lipschitz
`F`. -/
theorem globalAutonomousFlow_eq_integral [CompleteSpace E] {F : E → E} {K : ℝ≥0}
    (hF : LipschitzWith K F) (x₀ : E) {t : ℝ} (ht : 0 ≤ t) :
    globalAutonomousFlow F x₀ t = x₀ + ∫ s in (0 : ℝ)..t, F (globalAutonomousFlow F x₀ s) :=
  eq_add_integral_of_isGlobalODESolutionIci hF
    (isGlobalODESolutionIci_globalAutonomousFlow hF x₀) ht

end AutonomousODE

section CadlagAndGronwall

variable {E : Type*} [NormedAddCommGroup E]

private lemma stronglyMeasurable_cadlag_max {f : ℝ → E}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) :
    StronglyMeasurable (fun t : ℝ ↦ f (max t 0)) := by
  let approx : ℕ → ℝ → E := fun k t ↦
    f ((((⌊(2 : ℝ) ^ k * max t 0⌋₊ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k)
  have hmeas_approx : ∀ k : ℕ, StronglyMeasurable (approx k) := fun k ↦
    (StronglyMeasurable.of_discrete
      (f := fun m : ℕ ↦ f (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k))).comp_measurable
      ((measurable_const.mul (measurable_id.max measurable_const)).nat_floor)
  refine stronglyMeasurable_of_tendsto atTop hmeas_approx (tendsto_pi_nhds.mpr fun t ↦ ?_)
  set s : ℝ := max t 0; have hs : 0 ≤ s := le_max_right t 0
  have hgt : ∀ k : ℕ, s < (((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k := fun k ↦ by
    rw [lt_div_iff₀ (by positivity)]; push_cast; linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ k * s)]
  have hle : ∀ k : ℕ, (((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k ≤
      s + (1 / 2 : ℝ) ^ k := fun k ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [one_div, inv_pow, div_le_iff₀ h2]; push_cast
    nlinarith [Nat.floor_le (mul_nonneg h2.le hs), mul_inv_cancel₀ h2.ne']
  have htend_real : Tendsto
      (fun k : ℕ ↦ (((⌊(2 : ℝ) ^ k * s⌋₊ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ k) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun k ↦ (hgt k).le) hle
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  exact (hf.isRightContinuous ⟨s, hs⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr htend_real,
      Filter.Eventually.of_forall fun k ↦
        show (⟨s, hs⟩ : ℝ≥0) < ⟨_, le_of_lt (hs.trans_lt (hgt k))⟩ from
          Subtype.mk_lt_mk.mpr (hgt k)⟩)

private lemma exists_norm_le_on_Icc_of_isCadlag {f : ℝ → E}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {T : ℝ} (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ‖f t‖ ≤ M := by
  have hbdd : Bornology.IsBounded ((fun t : ℝ≥0 ↦ f (t : ℝ)) '' Icc (0 : ℝ≥0) ⟨T, hT⟩) :=
    isBounded_image_of_isCadlag_of_isCompact hf isCompact_Icc
  obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : E)
  refine ⟨max C 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hmem : f t ∈ closedBall (0 : E) C :=
    hC ⟨⟨t, ht.1⟩, ⟨Subtype.mk_le_mk.mpr ht.1, Subtype.mk_le_mk.mpr ht.2⟩, rfl⟩
  exact (mem_closedBall_zero_iff.mp hmem).trans (le_max_left _ _)

private lemma intervalIntegrable_of_isCadlag {f : ℝ → E}
    (hf : IsCadlag (fun t : ℝ≥0 ↦ f (t : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable f volume 0 t := by
  obtain ⟨M, _, hM⟩ := exists_norm_le_on_Icc_of_isCadlag hf ht
  have hint : IntegrableOn f (Icc 0 t) volume :=
    (Measure.integrableOn_of_bounded measure_Icc_lt_top.ne
      (stronglyMeasurable_cadlag_max hf).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
        rw [max_eq_left hs.1]; exact hM s hs)).congr_fun
      (fun s hs ↦ by simp [max_eq_left hs.1]) measurableSet_Icc
  rw [← uIcc_of_le ht] at hint; exact hint.intervalIntegrable

private lemma integral_gronwall_le_exp {g : ℝ → ℝ} {T α β M : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hg_int : ∀ t ∈ Icc 0 T, IntervalIntegrable g volume 0 t)
    (hg_bdd : ∀ t ∈ Icc 0 T, g t ≤ M)
    (hgron : ∀ t ∈ Icc 0 T, g t ≤ α + β * ∫ s in (0 : ℝ)..t, g s) :
    ∀ t ∈ Icc 0 T, g t ≤ α * Real.exp (β * t) := by
  have hiter : ∀ k : ℕ, ∀ t ∈ Icc 0 T,
      g t ≤ α * (∑ j ∈ Finset.range k, (β * t) ^ j / (j ! : ℝ)) +
        M * ((β * t) ^ k / (k ! : ℝ)) := by
    intro k; induction k with
    | zero => intro t ht; simpa using hg_bdd t ht
    | succ k ih =>
      intro t ht
      have hmono_int : ∫ s in (0 : ℝ)..t, g s ≤
          ∫ s in (0 : ℝ)..t, (α * (∑ j ∈ Finset.range k, (β * s) ^ j / (j ! : ℝ)) +
            M * ((β * s) ^ k / (k ! : ℝ))) :=
        intervalIntegral.integral_mono_on ht.1 (hg_int t ht)
          (Continuous.intervalIntegrable (by fun_prop) 0 t)
          fun s hs ↦ ih s ⟨hs.1, hs.2.trans ht.2⟩
      have hint_pow : ∀ j : ℕ, ∫ s in (0 : ℝ)..t, (β * s) ^ j / (j ! : ℝ) =
          β ^ j * (t ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / (j ! : ℝ) := fun j ↦ by
        have hrew : (fun s : ℝ ↦ (β * s) ^ j / (j ! : ℝ)) =
            fun s : ℝ ↦ (β ^ j / (j ! : ℝ)) * s ^ j := by funext s; rw [mul_pow]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero j), sub_zero, Nat.cast_add, Nat.cast_one]; ring
      have hint_poly : ∫ s in (0 : ℝ)..t,
            (α * (∑ j ∈ Finset.range k, (β * s) ^ j / (j ! : ℝ)) +
              M * ((β * s) ^ k / (k ! : ℝ))) =
          α * (∑ j ∈ Finset.range k, β ^ j * (t ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / (j ! : ℝ)) +
            M * (β ^ k * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) / (k ! : ℝ)) := by
        rw [intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) 0 t)
            (Continuous.intervalIntegrable (by fun_prop) 0 t),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum fun j _ ↦
            Continuous.intervalIntegrable (by fun_prop) 0 t, hint_pow k]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ hint_pow j
      refine ((hgron t ht).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hmono_int.trans_eq hint_poly) hβ) α)).trans_eq ?_
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_add, mul_one,
        Finset.mul_sum]
      have hterm : ∀ j : ℕ,
          β * (β ^ j * (t ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / (j ! : ℝ)) =
          (β * t) ^ (j + 1) / (((j + 1)! : ℕ) : ℝ) := fun j ↦ by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ]
        have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : (j ! : ℝ) ≠ 0 := by positivity
        field_simp [h1, h2]; ring
      have hsum_eq : ∑ j ∈ Finset.range k,
          β * (α * (β ^ j * (t ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) / (j ! : ℝ))) =
          ∑ j ∈ Finset.range k, α * ((β * t) ^ (j + 1) / (((j + 1)! : ℕ) : ℝ)) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← hterm j]; ring
      have hrem_eq : β * (M * (β ^ k * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) / (k ! : ℝ))) =
          M * ((β * t) ^ (k + 1) / (((k + 1)! : ℕ) : ℝ)) := by rw [← hterm k]; ring
      rw [hsum_eq, hrem_eq]; ring
  intro t ht
  have hle_k : ∀ k : ℕ, g t ≤ α * Real.exp (β * t) + M * ((β * t) ^ k / (k ! : ℝ)) := fun k ↦
    (hiter k t ht).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hβ ht.1) k) hα) _)
  have htend : Tendsto (fun k : ℕ ↦ α * Real.exp (β * t) + M * ((β * t) ^ k / (k ! : ℝ)))
      atTop (𝓝 (α * Real.exp (β * t))) := by
    simpa using tendsto_const_nhds.add
      (tendsto_const_nhds.mul (FloorSemiring.tendsto_pow_div_factorial_atTop (β * t)))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hle_k)

end CadlagAndGronwall

section PoissonNetworkFluid

variable {ι E : Type*}

private lemma norm_and_clock_le_of_scaled_path [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ι → E} {r : ι → E → ℝ} {K : ι → ℝ≥0}
    (hr_nn : ∀ i x, 0 ≤ r i x) (hr_lip : ∀ i, LipschitzWith (K i) (r i))
    {N_sc : ι → ℝ → ℝ}
    (hN_nn : ∀ i u, 0 ≤ u → 0 ≤ N_sc i u)
    (hN_lin : ∀ i u, 0 ≤ u → N_sc i u ≤ 2 * u + 1)
    {x₀ : E} {Xbar : ℝ → E}
    (hXbar_cadlag : IsCadlag (fun s : ℝ≥0 ↦ Xbar (s : ℝ)))
    (hXbar_eq : ∀ s : ℝ, 0 ≤ s →
      Xbar s = Xbar 0 + ∑ i, N_sc i (∫ τ in (0 : ℝ)..s, r i (Xbar τ)) • v i)
    (hinit_le : ‖Xbar 0‖ ≤ ‖x₀‖ + 1) {T : ℝ} (hT : 0 ≤ T) :
    let β_growth : ℝ := 2 * ∑ i, (K i : ℝ) * ‖v i‖
    let α_growth : ℝ := (‖x₀‖ + 1) + ∑ i, (2 * r i 0 * T + 1) * ‖v i‖
    let M_unif : ℝ := α_growth * Real.exp (β_growth * T)
    let U_unif : ℝ := max (∑ i, (r i 0 + (K i : ℝ) * M_unif) * T + 1) 1
    (∀ s ∈ Icc 0 T, ‖Xbar s‖ ≤ M_unif) ∧
      ∀ s ∈ Icc 0 T, ∀ i, ∫ τ in (0 : ℝ)..s, r i (Xbar τ) ∈ Icc 0 U_unif := by
  intro β_growth α_growth M_unif U_unif
  have hβ_nn : 0 ≤ β_growth := mul_nonneg zero_le_two
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (K i).coe_nonneg (norm_nonneg _))
  have hα_nn : 0 ≤ α_growth := add_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by linarith [mul_nonneg (hr_nn i 0) hT]) (norm_nonneg _))
  have hM_nn : 0 ≤ M_unif := mul_nonneg hα_nn (Real.exp_pos _).le
  have hr_cont : ∀ i, Continuous (r i) := fun i ↦ (hr_lip i).continuous
  have hXbar_norm_le : ∀ s ∈ Icc 0 T, ‖Xbar s‖ ≤ M_unif := by
    obtain ⟨Mn, _, hMn⟩ := exists_norm_le_on_Icc_of_isCadlag hXbar_cadlag hT
    have hnorm_cadlag : IsCadlag (fun s : ℝ≥0 ↦ ‖Xbar (s : ℝ)‖) :=
      hXbar_cadlag.continuous_comp continuous_norm
    refine (integral_gronwall_le_exp hα_nn hβ_nn
      (fun s hs ↦ intervalIntegrable_of_isCadlag (f := fun τ ↦ ‖Xbar τ‖) hnorm_cadlag hs.1)
      hMn (fun s hs ↦ ?_)) |> fun h s hs ↦ (h s hs).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hβ_nn)) hα_nn)
    have hr_int_nn : ∀ i, 0 ≤ ∫ τ in (0 : ℝ)..s, r i (Xbar τ) := fun i ↦
      intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ hr_nn i _
    have hr_int_le : ∀ i, ∫ τ in (0 : ℝ)..s, r i (Xbar τ) ≤
        r i 0 * T + (K i : ℝ) * ∫ τ in (0 : ℝ)..s, ‖Xbar τ‖ := fun i ↦ by
      have hri_cadlag : IsCadlag (fun τ : ℝ≥0 ↦ r i (Xbar (τ : ℝ))) :=
        hXbar_cadlag.continuous_comp (hr_cont i)
      have hint_n := (intervalIntegrable_of_isCadlag (f := fun τ ↦ ‖Xbar τ‖)
        hnorm_cadlag hs.1).const_mul (K i : ℝ)
      have hmono := intervalIntegral.integral_mono_on hs.1
        (intervalIntegrable_of_isCadlag (f := fun τ ↦ r i (Xbar τ)) hri_cadlag hs.1)
        ((intervalIntegrable_const (c := r i 0)).add hint_n) fun τ _ ↦ by
        have h1 := (hr_lip i).dist_le_mul (Xbar τ) 0
        rw [Real.dist_eq, dist_zero_right] at h1
        linarith [(le_abs_self (r i (Xbar τ) - r i 0)).trans h1]
      rw [intervalIntegral.integral_add (intervalIntegrable_const (c := r i 0)) hint_n,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        intervalIntegral.integral_const_mul] at hmono
      have hT_le : s * r i 0 ≤ r i 0 * T := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs.2 (hr_nn i 0)
      exact hmono.trans (add_le_add_left hT_le _)
    rw [hXbar_eq s hs.1]
    have htri : ‖Xbar 0 + ∑ i, N_sc i (∫ τ in (0 : ℝ)..s, r i (Xbar τ)) • v i‖ ≤
        ‖Xbar 0‖ + ∑ i, N_sc i (∫ τ in (0 : ℝ)..s, r i (Xbar τ)) * ‖v i‖ := by
      refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans_eq ?_) _)
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hN_nn i _ (hr_int_nn i))]
    have hsum1 : ∑ i, N_sc i (∫ τ in (0 : ℝ)..s, r i (Xbar τ)) * ‖v i‖ ≤
        ∑ i, (2 * (r i 0 * T + (K i : ℝ) * ∫ τ in (0 : ℝ)..s, ‖Xbar τ‖) + 1) * ‖v i‖ :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
        ((hN_lin i _ (hr_int_nn i)).trans (by linarith [hr_int_le i])) (norm_nonneg _)
    have hrew_rhs : (‖x₀‖ + 1) +
        ∑ i, (2 * (r i 0 * T + (K i : ℝ) * ∫ τ in (0 : ℝ)..s, ‖Xbar τ‖) + 1) * ‖v i‖ =
        α_growth + β_growth * ∫ τ in (0 : ℝ)..s, ‖Xbar τ‖ := by
      simp only [α_growth, β_growth, Finset.mul_sum, Finset.sum_mul]
      rw [add_assoc (‖x₀‖ + 1), ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    exact (htri.trans (add_le_add hinit_le hsum1)).trans_eq hrew_rhs
  refine ⟨hXbar_norm_le, fun s hs i ↦ ⟨intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ hr_nn i _,
    ?_⟩⟩
  have hri_cadlag : IsCadlag (fun τ : ℝ≥0 ↦ r i (Xbar (τ : ℝ))) :=
    hXbar_cadlag.continuous_comp (hr_cont i)
  have hle_const : ∫ τ in (0 : ℝ)..s, r i (Xbar τ) ≤ (r i 0 + (K i : ℝ) * M_unif) * s := by
    have hmono := intervalIntegral.integral_mono_on hs.1
      (intervalIntegrable_of_isCadlag (f := fun τ ↦ r i (Xbar τ)) hri_cadlag hs.1)
      (intervalIntegrable_const (c := r i 0 + (K i : ℝ) * M_unif)) fun τ hτ ↦ by
      have h1 := (hr_lip i).dist_le_mul (Xbar τ) 0
      rw [Real.dist_eq, dist_zero_right] at h1
      have h3 :=
        mul_le_mul_of_nonneg_left (hXbar_norm_le τ ⟨hτ.1, hτ.2.trans hs.2⟩) (K i).coe_nonneg
      linarith [(le_abs_self (r i (Xbar τ) - r i 0)).trans h1]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at hmono
    exact hmono
  have hle_T : (r i 0 + (K i : ℝ) * M_unif) * s ≤ (r i 0 + (K i : ℝ) * M_unif) * T :=
    mul_le_mul_of_nonneg_left hs.2
      (add_nonneg (hr_nn i 0) (mul_nonneg (K i).coe_nonneg hM_nn))
  have hle_sum : (r i 0 + (K i : ℝ) * M_unif) * T ≤ ∑ j, (r j 0 + (K j : ℝ) * M_unif) * T :=
    Finset.single_le_sum (f := fun j ↦ (r j 0 + (K j : ℝ) * M_unif) * T)
      (fun j _ ↦ mul_nonneg (add_nonneg (hr_nn j 0) (mul_nonneg (K j).coe_nonneg hM_nn)) hT)
      (Finset.mem_univ i)
  linarith [le_max_left (∑ j, (r j 0 + (K j : ℝ) * M_unif) * T + 1) 1]

/-- **Mandelbaum--Massey--Reiman functional strong law of large numbers** for Poisson-driven
Markovian service networks in a real Banach space `E`.

If `N : ι → ℝ → Ω → ℝ` is a finite family of unit-rate Poisson processes, `r : ι → E → ℝ` are
nonnegative globally Lipschitz rate functions, `X n` almost surely satisfies the scaled
time-changed Poisson integral equation for every `n ≥ 1`, and `n⁻¹ • X n 0 → x₀` almost surely,
then almost surely for every horizon `T ≥ 0` the fluid-scaled paths `t ↦ n⁻¹ • X n t` converge
uniformly on `[0, T]` to `globalAutonomousFlow (poissonNetworkDrift v r) x₀`. -/
theorem tendstoUniformlyOn_poissonNetwork_fluidLimit {Ω : Type*} [MeasurableSpace Ω]
    [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} {N : ι → ℝ → Ω → ℝ} (hN : ∀ i, IsUnitPoissonProcess P (N i))
    {v : ι → E} {r : ι → E → ℝ} {K : ι → ℝ≥0} (hr_nn : ∀ i x, 0 ≤ r i x)
    (hr_lip : ∀ i, LipschitzWith (K i) (r i))
    {x₀ : E} {X : ℕ → ℝ → Ω → E}
    (hpath : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      IsPoissonNetworkPath v (fun i y ↦ (n : ℝ) * r i ((n : ℝ)⁻¹ • y))
        (fun i u ↦ N i u ω) (X n 0 ω) (fun t ↦ X n t ω))
    (hinit : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • X n 0 ω) atTop (𝓝 x₀)) :
    ∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T →
      TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (n : ℝ)⁻¹ • X n t ω)
        (globalAutonomousFlow (poissonNetworkDrift v r) x₀) atTop (Icc 0 T) := by
  have hae_unif : ∀ᵐ ω ∂P, ∀ i : ι, ∀ U : ℝ, 0 ≤ U →
      TendstoUniformlyOn (fun (n : ℕ) (u : ℝ) ↦ N i ((n : ℝ) * u) ω / (n : ℝ))
        id atTop (Icc 0 U) :=
    ae_all_iff.mpr fun i ↦ (hN i).ae_tendstoUniformlyOn_scaled
  have hae_div : ∀ᵐ ω ∂P, ∀ i : ι, Tendsto (fun u : ℝ ↦ N i u ω / u) atTop (𝓝 1) :=
    ae_all_iff.mpr fun i ↦ (hN i).ae_tendsto_div_atTop
  filter_upwards [hpath, hinit, hae_unif, hae_div] with ω hpathω hinitω hunifω hdivω T hT
  let x : ℝ → E := globalAutonomousFlow (poissonNetworkDrift v r) x₀
  have hF_lip : LipschitzWith (∑ i, K i * ‖v i‖₊) (poissonNetworkDrift v r) :=
    lipschitzWith_poissonNetworkDrift v hr_lip
  have hx_sol : IsGlobalODESolutionIci (fun _ ↦ poissonNetworkDrift v r) x₀ x :=
    isGlobalODESolutionIci_globalAutonomousFlow hF_lip x₀
  have hx_int : ∀ t : ℝ, 0 ≤ t → x t = x₀ + ∫ s in (0 : ℝ)..t, poissonNetworkDrift v r (x s) :=
    fun t ht ↦ globalAutonomousFlow_eq_integral hF_lip x₀ ht
  have hr_cont : ∀ i, Continuous (r i) := fun i ↦ (hr_lip i).continuous
  have hrx_int : ∀ i, ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ r i (x s)) volume 0 t :=
    fun i t ht ↦ ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ht.1]; exact (hr_cont i).comp_continuousOn (hx_sol.continuousOn_Icc t))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hinitω 1 zero_lt_one
  have hlin_scaled : ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ i : ι, ∀ u ≥ 0,
      N i ((n : ℝ) * u) ω / (n : ℝ) ≤ 2 * u + 1 := by
    have hi_bound : ∀ i : ι, ∃ R : ℝ, 0 < R ∧ ∀ y ≥ R, N i y ω ≤ 2 * y := fun i ↦ by
      obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (hdivω i) 1 zero_lt_one
      refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y hy ↦ ?_⟩
      have hy_pos : 0 < y := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hy
      have hd : |N i y ω / y - 1| < 1 := by
        simpa [Real.dist_eq] using hR y ((le_max_left _ _).trans hy)
      exact (div_le_iff₀ hy_pos).mp (by linarith [(le_abs_self _).trans hd.le])
    choose Ri hRi_pos hRi using hi_bound
    set C_max : ℝ := ∑ i, N i (Ri i) ω
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt C_max
    refine ⟨max N₁ 1, fun n hn i u hu ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hn)
    have hn_gt : C_max < (n : ℝ) := lt_of_lt_of_le hN₁ (by exact_mod_cast le_of_max_le_left hn)
    by_cases hge : Ri i ≤ (n : ℝ) * u
    · have hdiv_le : N i ((n : ℝ) * u) ω / (n : ℝ) ≤ 2 * u := by
        rw [div_le_iff₀ hn_pos]; linarith [hRi i ((n : ℝ) * u) hge]
      linarith
    · have hmono : N i ((n : ℝ) * u) ω ≤ N i (Ri i) ω :=
        (hN i).monotoneOn ω (mul_nonneg hn_pos.le hu) (hRi_pos i).le (le_of_not_ge hge)
      have hleC : N i (Ri i) ω ≤ C_max :=
        Finset.single_le_sum (f := fun j ↦ N j (Ri j) ω)
          (fun j _ ↦ (hN j).nonneg ω (hRi_pos j).le) (Finset.mem_univ i)
      have hdiv_le : N i ((n : ℝ) * u) ω / (n : ℝ) ≤ 1 :=
        (div_le_one hn_pos).mpr ((hmono.trans hleC).trans hn_gt.le)
      linarith
  obtain ⟨N₁, hN₁⟩ := hlin_scaled
  set β_growth : ℝ := 2 * ∑ i, (K i : ℝ) * ‖v i‖
  set α_growth : ℝ := (‖x₀‖ + 1) + ∑ i, (2 * r i 0 * T + 1) * ‖v i‖
  set M_unif : ℝ := α_growth * Real.exp (β_growth * T)
  set U_unif : ℝ := max (∑ i, (r i 0 + (K i : ℝ) * M_unif) * T + 1) 1
  have hU_unif_nn : 0 ≤ U_unif := le_trans zero_le_one (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set L_F : ℝ := ∑ i, (K i : ℝ) * ‖v i‖
  have hL_F_nn : 0 ≤ L_F :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (K i).coe_nonneg (norm_nonneg _)
  set S_v : ℝ := ∑ i, ‖v i‖
  have hS_v_nn : 0 ≤ S_v := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  set η : ℝ := ε / (2 * Real.exp (L_F * T)); have hη_pos : 0 < η := by positivity
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hinitω (η / 2) (by positivity)
  have hP_ev : ∀ i : ι, ∃ N0 : ℕ, ∀ n ≥ N0, ∀ u ∈ Icc 0 U_unif,
      |N i ((n : ℝ) * u) ω / (n : ℝ) - u| < η / (2 * (S_v + 1)) := fun i ↦ by
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp
      (hunifω i U_unif hU_unif_nn)) (η / (2 * (S_v + 1))) (by positivity))
    exact ⟨N0, fun n hn u hu' ↦ by simpa [Real.dist_eq, abs_sub_comm] using hN0 n hn u hu'⟩
  choose Np hNp using hP_ev
  let N_all : ℕ := max (max (max N₀ N₁) (max N₂ 1)) (Finset.univ.sup Np)
  refine eventually_atTop.mpr ⟨N_all, fun n hn t ht ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₂ 1).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn1
  have hn0 : N₀ ≤ n := (le_max_left N₀ N₁).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hn))
  have hn1' : N₁ ≤ n := (le_max_right N₀ N₁).trans ((le_max_left _ _).trans
    ((le_max_left _ _).trans hn))
  have hn2 : N₂ ≤ n := (le_max_left N₂ 1).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans hn))
  have hnp : ∀ i, Np i ≤ n := fun i ↦
    (Finset.le_sup (f := Np) (Finset.mem_univ i)).trans ((le_max_right _ _).trans hn)
  let Xbar : ℝ → E := fun s ↦ (n : ℝ)⁻¹ • X n s ω
  obtain ⟨hPn_cad, hPn_eq⟩ := isPoissonNetworkPath_iff.mp (hpathω n hn1)
  have hXbar_cadlag : IsCadlag (fun s : ℝ≥0 ↦ Xbar (s : ℝ)) := hPn_cad.const_smul (n : ℝ)⁻¹
  have hXbar_eq : ∀ s : ℝ, 0 ≤ s →
      Xbar s =
        Xbar 0 + ∑ i, (N i ((n : ℝ) * ∫ τ in (0 : ℝ)..s, r i (Xbar τ)) ω / (n : ℝ)) • v i :=
    fun s hs ↦ by
      have hint_scale : ∀ i, ∫ τ in (0 : ℝ)..s, (n : ℝ) * r i (Xbar τ) =
          (n : ℝ) * ∫ τ in (0 : ℝ)..s, r i (Xbar τ) := fun i ↦
        intervalIntegral.integral_const_mul (n : ℝ) (fun τ ↦ r i (Xbar τ))
      calc Xbar s = (n : ℝ)⁻¹ • (X n 0 ω +
              ∑ i, N i (∫ τ in (0 : ℝ)..s, (n : ℝ) * r i (Xbar τ)) ω • v i) := by
            dsimp only [Xbar]; rw [hPn_eq s hs]
        _ = Xbar 0 +
              ∑ i, (N i ((n : ℝ) * ∫ τ in (0 : ℝ)..s, r i (Xbar τ)) ω / (n : ℝ)) • v i := by
            rw [smul_add, Finset.smul_sum]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by rw [hint_scale i, smul_smul, div_eq_inv_mul]
  have hinit_le1 : ‖Xbar 0‖ ≤ ‖x₀‖ + 1 := by
    have hd : ‖Xbar 0 - x₀‖ < 1 := by simpa [Xbar, dist_eq_norm] using hN₀ n hn0
    linarith [norm_sub_norm_le (Xbar 0) x₀]
  have hclock_in_U : ∀ s ∈ Icc 0 T, ∀ i, ∫ τ in (0 : ℝ)..s, r i (Xbar τ) ∈ Icc 0 U_unif :=
    (norm_and_clock_le_of_scaled_path hr_nn hr_lip
      (fun i u hu ↦ div_nonneg ((hN i).nonneg ω (mul_nonneg hn_pos.le hu)) hn_pos.le)
      (fun i u hu ↦ hN₁ n hn1' i u hu) hXbar_cadlag hXbar_eq hinit_le1 hT).2
  let g : ℝ → ℝ := fun s ↦ ‖Xbar s - x s‖
  have hg_cadlag : IsCadlag (fun s : ℝ≥0 ↦ g (s : ℝ)) :=
    (hXbar_cadlag.sub
      (hx_sol.continuousOn.comp_continuous continuous_subtype_val
        (fun s ↦ s.2)).isCadlag).continuous_comp continuous_norm
  obtain ⟨Mg, _, hMg⟩ := exists_norm_le_on_Icc_of_isCadlag hg_cadlag hT
  have hgron_g : ∀ s ∈ Icc 0 T, g s ≤ η * Real.exp (L_F * s) := by
    refine integral_gronwall_le_exp hη_pos.le hL_F_nn
      (fun s hs ↦ intervalIntegrable_of_isCadlag hg_cadlag hs.1)
      (fun s hs ↦ by simpa [g] using hMg s hs) (fun s hs ↦ ?_)
    have hinit_err : ‖Xbar 0 - x₀‖ ≤ η / 2 :=
      le_of_lt (by simpa [Xbar, dist_eq_norm] using hN₂ n hn2)
    have hx_sum : x s = x₀ + ∑ i, (∫ τ in (0 : ℝ)..s, r i (x τ)) • v i := by
      rw [hx_int s hs.1]; congr 1
      have hrew : (fun τ ↦ poissonNetworkDrift v r (x τ)) = fun τ ↦ ∑ i, r i (x τ) • v i :=
        funext fun τ ↦ poissonNetworkDrift_apply v r (x τ)
      have hsmul_int : ∀ i, IntervalIntegrable (fun τ ↦ r i (x τ) • v i) volume 0 s := fun i ↦
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hs.1]
          exact ((hr_cont i).comp_continuousOn (hx_sol.continuousOn_Icc s)).smul
            continuousOn_const)
      rw [hrew, intervalIntegral.integral_finsetSum fun i _ ↦ hsmul_int i]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_smul_const _ (v i)
    have hdiff_eq : Xbar s - x s = (Xbar 0 - x₀) +
        ∑ i, (N i ((n : ℝ) * ∫ τ in (0 : ℝ)..s, r i (Xbar τ)) ω / (n : ℝ) -
          ∫ τ in (0 : ℝ)..s, r i (Xbar τ)) • v i +
        ∑ i, (∫ τ in (0 : ℝ)..s, (r i (Xbar τ) - r i (x τ))) • v i := by
      rw [hXbar_eq s hs.1, hx_sum]
      have hsub_int : ∀ i, ∫ τ in (0 : ℝ)..s, (r i (Xbar τ) - r i (x τ)) =
          (∫ τ in (0 : ℝ)..s, r i (Xbar τ)) - ∫ τ in (0 : ℝ)..s, r i (x τ) := fun i ↦
        intervalIntegral.integral_sub
          (intervalIntegrable_of_isCadlag (f := fun τ ↦ r i (Xbar τ))
            (hXbar_cadlag.continuous_comp (hr_cont i)) hs.1)
          (hrx_int i s hs)
      simp_rw [hsub_int, sub_smul, Finset.sum_sub_distrib]; abel
    have hpois_err : ‖∑ i, (N i ((n : ℝ) * ∫ τ in (0 : ℝ)..s, r i (Xbar τ)) ω / (n : ℝ) -
        ∫ τ in (0 : ℝ)..s, r i (Xbar τ)) • v i‖ ≤ η / 2 := by
      calc ‖∑ i, (N i ((n : ℝ) * ∫ τ in (0 : ℝ)..s, r i (Xbar τ)) ω / (n : ℝ) -
              ∫ τ in (0 : ℝ)..s, r i (Xbar τ)) • v i‖
          ≤ ∑ i, |N i ((n : ℝ) * ∫ τ in (0 : ℝ)..s, r i (Xbar τ)) ω / (n : ℝ) -
              ∫ τ in (0 : ℝ)..s, r i (Xbar τ)| * ‖v i‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ∑ i, (η / (2 * (S_v + 1))) * ‖v i‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (le_of_lt (hNp i n (hnp i) _ (hclock_in_U s hs i))) (norm_nonneg _)
        _ = (η / (2 * (S_v + 1))) * S_v := by rw [← Finset.mul_sum]
        _ ≤ η / 2 := by
            have hfrac : S_v / (S_v + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
            have hpos_S : S_v + 1 ≠ 0 := by positivity
            calc (η / (2 * (S_v + 1))) * S_v = (η / 2) * (S_v / (S_v + 1)) := by
                  field_simp [hpos_S]
              _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
              _ = η / 2 := mul_one _
    have hlip_err : ‖∑ i, (∫ τ in (0 : ℝ)..s, (r i (Xbar τ) - r i (x τ))) • v i‖ ≤
        L_F * ∫ τ in (0 : ℝ)..s, g τ := by
      calc ‖∑ i, (∫ τ in (0 : ℝ)..s, (r i (Xbar τ) - r i (x τ))) • v i‖
          ≤ ∑ i, |∫ τ in (0 : ℝ)..s, (r i (Xbar τ) - r i (x τ))| * ‖v i‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
              rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ∑ i, ((K i : ℝ) * ∫ τ in (0 : ℝ)..s, g τ) * ‖v i‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by
              have hint_d :
                  IntervalIntegrable (fun τ ↦ r i (Xbar τ) - r i (x τ)) volume 0 s :=
                (intervalIntegrable_of_isCadlag (f := fun τ ↦ r i (Xbar τ))
                  (hXbar_cadlag.continuous_comp (hr_cont i)) hs.1).sub (hrx_int i s hs)
              have hint_Kg :=
                (intervalIntegrable_of_isCadlag hg_cadlag hs.1).const_mul (K i : ℝ)
              have hpt : ∀ τ : ℝ, |r i (Xbar τ) - r i (x τ)| ≤ (K i : ℝ) * g τ := fun τ ↦ by
                simpa [g, Real.dist_eq, dist_eq_norm] using (hr_lip i).dist_le_mul (Xbar τ) (x τ)
              refine abs_le.mpr ⟨?_, ?_⟩
              · have hm := intervalIntegral.integral_mono_on hs.1 hint_Kg.neg hint_d
                  fun τ _ ↦ (abs_le.mp (hpt τ)).1
                simpa [intervalIntegral.integral_neg,
                  intervalIntegral.integral_const_mul] using hm
              · have hm := intervalIntegral.integral_mono_on hs.1 hint_d hint_Kg
                  fun τ _ ↦ (abs_le.mp (hpt τ)).2
                simpa [intervalIntegral.integral_const_mul] using hm) (norm_nonneg _)
        _ = L_F * ∫ τ in (0 : ℝ)..s, g τ := by
            simp only [L_F, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only [g]
    rw [hdiff_eq]
    refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
    linarith [hinit_err, hpois_err, hlip_err]
  rw [dist_comm, dist_eq_norm]
  calc ‖Xbar t - x t‖ ≤ η * Real.exp (L_F * t) := hgron_g t ht
    _ ≤ η * Real.exp (L_F * T) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL_F_nn))
          hη_pos.le
    _ = ε / 2 := by
        dsimp [η]
        have hexp_pos : (0 : ℝ) < Real.exp (L_F * T) := Real.exp_pos _
        field_simp [hexp_pos.ne']
    _ < ε := half_lt_self hε

end PoissonNetworkFluid

section Witnesses

/-- Concrete positive witness: a 1-channel pure linear-death Poisson network in `ℝ` with jump
vector `v = -1`, nonnegative globally `1`-Lipschitz rate `r(x) = max x 0`, and initial fluid state
`x₀ = 1` admits a probability space `(Ω, P)`, unit-rate Poisson driver `N`, and scaled network
paths `X n` whose fluid scaling converges almost surely uniformly on every `[0, T]` to the exact
exponential decay curve `t ↦ exp (-t)`. -/
theorem exists_linearDeath_poissonNetwork_fluidLimit_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (N : Unit → ℝ → Ω → ℝ)
      (X : ℕ → ℝ → Ω → ℝ),
      IsIndepUnitPoissonFamily P N ∧
      (∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
        IsPoissonNetworkPath (fun _ : Unit ↦ (-1 : ℝ)) (fun _ x ↦ max x 0)
          (fun _ u ↦ N () u ω) (n : ℝ) (fun t ↦ X n t ω)) ∧
      (∀ᵐ ω ∂P, ∀ T : ℝ, 0 ≤ T →
        TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (n : ℝ)⁻¹ * X n t ω)
          (fun t ↦ Real.exp (-t)) atTop (Icc 0 T)) := by
  classical
  obtain ⟨Ω, mΩ, P, N, hfam⟩ := exists_indepUnitPoissonFamily Unit
  have hfamN : ∀ i, IsUnitPoissonProcess P (N i) := (isIndepUnitPoissonFamily_iff.mp hfam).2
  let v : Unit → ℝ := fun _ ↦ -1
  let r : Unit → ℝ → ℝ := fun _ x ↦ max x 0
  have hr_nn : ∀ i x, 0 ≤ r i x := fun _ x ↦ le_max_right x 0
  have hr_lip : ∀ i, LipschitzWith 1 (r i) := fun _ ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, r]
      exact abs_max_sub_max_le_abs x y 0
  have hF_lip : LipschitzWith (∑ _ : Unit, (1 : ℝ≥0) * ‖(-1 : ℝ)‖₊) (poissonNetworkDrift v r) :=
    lipschitzWith_poissonNetworkDrift v hr_lip
  have hex_ae := ae_exists_isPoissonNetworkPath_scaled hfamN v hr_nn hr_lip
  let X : ℕ → ℝ → Ω → ℝ := fun n t ω ↦
    if h : ∃ Y : ℝ → ℝ, IsPoissonNetworkPath v (fun i y ↦ (n : ℝ) * r i ((n : ℝ)⁻¹ • y))
        (fun i u ↦ N i u ω) (n : ℝ) Y then
      Classical.choose h t
    else (n : ℝ)
  have hpath_raw : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      IsPoissonNetworkPath v (fun i y ↦ (n : ℝ) * r i ((n : ℝ)⁻¹ • y))
        (fun i u ↦ N i u ω) (n : ℝ) (fun t ↦ X n t ω) := by
    filter_upwards [hex_ae] with ω hω n hn
    obtain ⟨Y, hY⟩ := hω n hn (n : ℝ)
    have hex : ∃ Y' : ℝ → ℝ, IsPoissonNetworkPath v (fun i y ↦ (n : ℝ) * r i ((n : ℝ)⁻¹ • y))
        (fun i u ↦ N i u ω) (n : ℝ) Y' := ⟨Y, hY⟩
    have hX_eq : (fun t ↦ X n t ω) = Classical.choose hex := by
      funext t; dsimp only [X]; split_ifs; rfl
    rw [hX_eq]; exact Classical.choose_spec hex
  have hX0_eq : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → X n 0 ω = (n : ℝ) := by
    filter_upwards [hpath_raw] with ω hω n hn
    exact (hω n hn).apply_zero fun i ↦ (hfamN i).zero_of_nonpos ω le_rfl
  have hpath_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n →
      IsPoissonNetworkPath v (fun i y ↦ (n : ℝ) * r i ((n : ℝ)⁻¹ • y))
        (fun i u ↦ N i u ω) (X n 0 ω) (fun t ↦ X n t ω) := by
    filter_upwards [hpath_raw, hX0_eq] with ω hraw h0 n hn
    rw [h0 n hn]; exact hraw n hn
  have hinit_ae : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • X n 0 ω) atTop (𝓝 (1 : ℝ)) := by
    filter_upwards [hX0_eq] with ω h0
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
    rw [h0 n hn, smul_eq_mul, inv_mul_cancel₀ hn_pos.ne']
  have hfslln := tendstoUniformlyOn_poissonNetwork_fluidLimit hfamN hr_nn hr_lip hpath_ae hinit_ae
  have hexp_sol : IsGlobalODESolutionIci (fun _ ↦ poissonNetworkDrift v r) (1 : ℝ)
      (fun t ↦ Real.exp (-t)) := by
    refine isGlobalODESolutionIci_iff.mpr
      ⟨(Real.continuous_exp.comp continuous_neg).continuousOn, by simp, fun t _ ↦ ?_⟩
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hfield : poissonNetworkDrift v r (Real.exp (-t)) = -Real.exp (-t) := by
      simp [poissonNetworkDrift_apply, v, r, max_eq_left (Real.exp_pos _).le]
    rw [hfield]; exact hd.hasDerivWithinAt
  have heq_flow : EqOn (fun t ↦ Real.exp (-t))
      (globalAutonomousFlow (poissonNetworkDrift v r) 1) (Ici 0) :=
    eqOn_globalAutonomousFlow hF_lip hexp_sol
  refine ⟨Ω, mΩ, P, N, X, hfam, ?_, ?_⟩
  · filter_upwards [hpath_raw] with ω hω n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
    obtain ⟨hcad, heq_n⟩ := isPoissonNetworkPath_iff.mp (hω n hn)
    refine isPoissonNetworkPath_iff.mpr ⟨hcad, fun t ht ↦ ?_⟩
    have h2 := heq_n t ht
    have hrate : ∀ s : ℝ, (n : ℝ) * max ((n : ℝ)⁻¹ * X n s ω) 0 = max (X n s ω) 0 := fun s ↦ by
      rw [mul_max_of_nonneg _ _ hn_pos.le, mul_zero, mul_inv_cancel_left₀ hn_pos.ne']
    simpa [v, r, smul_eq_mul, hrate] using h2
  · filter_upwards [hfslln] with ω hω T hT
    exact (hω T hT).congr_right fun t ht ↦ (heq_flow ht.1).symm

/-- Negative sharpness witness: the stationary trajectory `t ↦ 1` is not a global fluid ODE
solution on `[0, ∞)` for the 1-channel linear-death drift `x ↦ -max x 0` starting at `1`, since
its derivative at `0` is `0 ≠ -1`. -/
theorem not_isGlobalODESolutionIci_const_one_linearDeath :
    ¬ IsGlobalODESolutionIci
        (fun _ ↦ poissonNetworkDrift (fun _ : Unit ↦ (-1 : ℝ)) (fun _ x ↦ max x 0))
        (1 : ℝ) (fun _ ↦ (1 : ℝ)) := by
  intro h
  have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv (Ici 0)
    (h.hasDerivWithinAt (self_mem_Ici : (0 : ℝ) ∈ Ici 0))
    (hasDerivWithinAt_const 0 (Ici 0) 1)
  simp [poissonNetworkDrift_apply] at heq

end Witnesses

end ProbabilityTheory
