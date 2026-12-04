module

public import PaperLib.Optimization.DynamicNetworkTransport.ContinuousTraj

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEMeasurableSequence
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid

/-!
# Weak Lower Semicontinuity of Continuous Dynamic Network Actions

Dual variational representation of the extended-real kinetic perspective functional and weak-$^*$
lower semicontinuity of single- and multi-commodity continuous-time Benamou--Brenier dynamic network
actions:

1. `Optimization.continuousNetworkAction_le_liminf`: weak lower semicontinuity of
   `Optimization.continuousNetworkAction` under pointwise a.e. convergence of uniformly bounded
   nonnegative vertex densities and weak-$^*$ convergence of edge momentum fluxes against bounded
   measurable test functions.
2. `Optimization.multiCommodityNetworkAction_le_liminf`: extension to weighted multi-commodity
   continuous-time network actions (with real weights clamped via `ENNReal.ofReal`).

## Main declarations

- `Optimization.continuousNetworkAction_le_liminf`,
  `Optimization.multiCommodityNetworkAction_le_liminf`.
-/

noncomputable section

open Filter Finset MeasureTheory Metric Set Topology
open scoped ENNReal Interval

namespace Optimization

private def dualMultiplier (n : ℕ) (θ w : ℝ) : ℝ :=
  if θ = 0 then (if 0 ≤ w then (n : ℝ) else -(n : ℝ))
  else max (-(n : ℝ)) (min (n : ℝ) (w / θ))

private lemma dualMultiplier_zero (n : ℕ) (w : ℝ) :
    dualMultiplier n 0 w = if 0 ≤ w then (n : ℝ) else -(n : ℝ) := by
  simp [dualMultiplier]

private lemma dualMultiplier_pos {n : ℕ} {θ : ℝ} (hθ : 0 < θ) (w : ℝ) :
    dualMultiplier n θ w = max (-(n : ℝ)) (min (n : ℝ) (w / θ)) := by
  simp [dualMultiplier, hθ.ne']

private lemma abs_dualMultiplier_le (n : ℕ) (θ w : ℝ) : |dualMultiplier n θ w| ≤ n := by
  by_cases hθ : θ = 0
  · subst hθ
    rw [dualMultiplier_zero]
    split_ifs <;> simp
  · simp only [dualMultiplier, hθ, ↓reduceIte, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma dualMultiplier_integrand_nonneg (n : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (w : ℝ) :
    0 ≤ dualMultiplier n θ w * w - (dualMultiplier n θ w) ^ 2 / 2 * θ := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · rw [dualMultiplier_zero]
    split_ifs with hw
    · simp only [mul_zero, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg n) hw
    · simp only [mul_zero, sub_zero]
      have hw' : w < 0 := lt_of_not_ge hw
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
  · rw [dualMultiplier_pos hθ_pos]
    set q : ℝ := max (-(n : ℝ)) (min (n : ℝ) (w / θ))
    have hq_sq : q ^ 2 ≤ q * (w / θ) := by
      rcases le_total (w / θ) (-(n : ℝ)) with h1 | h1
      · have hq : q = -(n : ℝ) := max_eq_left (le_trans (min_le_right _ _) h1)
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        rw [hq]; nlinarith
      · rcases le_total (w / θ) (n : ℝ) with h2 | h2
        · have hq : q = w / θ := by
            dsimp [q]
            rw [min_eq_right h2, max_eq_right h1]
          rw [hq, sq]
        · have hq : q = (n : ℝ) := by
            dsimp [q]
            rw [min_eq_left h2, max_eq_right (by linarith)]
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          rw [hq]; nlinarith
    have h1 : q * w - q ^ 2 / 2 * θ = θ * (q * (w / θ) - q ^ 2 / 2) := by
      field_simp [hθ_pos.ne']
    rw [h1]
    exact mul_nonneg hθ_pos.le (sub_nonneg.mpr (by linarith [sq_nonneg q]))

private lemma dualMultiplier_integrand_monotone {θ : ℝ} (hθ : 0 ≤ θ) (w : ℝ) :
    Monotone (fun n : ℕ ↦
      dualMultiplier n θ w * w - (dualMultiplier n θ w) ^ 2 / 2 * θ) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hn : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ n)
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · rw [dualMultiplier_zero, dualMultiplier_zero]
    split_ifs with hw
    · simp only [mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right hn hw
    · simp only [mul_zero, sub_zero]
      have hw' : w < 0 := lt_of_not_ge hw
      nlinarith
  · rw [dualMultiplier_pos hθ_pos, dualMultiplier_pos hθ_pos]
    set q₁ : ℝ := max (-(n : ℝ)) (min (n : ℝ) (w / θ))
    set q₂ : ℝ := max (-((n + 1 : ℕ) : ℝ)) (min ((n + 1 : ℕ) : ℝ) (w / θ))
    have hid₁ : q₁ * w - q₁ ^ 2 / 2 * θ = w ^ 2 / (2 * θ) - θ / 2 * (q₁ - w / θ) ^ 2 := by
      field_simp [hθ_pos.ne']; ring
    have hid₂ : q₂ * w - q₂ ^ 2 / 2 * θ = w ^ 2 / (2 * θ) - θ / 2 * (q₂ - w / θ) ^ 2 := by
      field_simp [hθ_pos.ne']; ring
    rw [hid₁, hid₂]
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) (by positivity)) _
    rcases le_total (w / θ) (-((n + 1 : ℕ) : ℝ)) with h1 | h1
    · have hq₂ : q₂ = -((n + 1 : ℕ) : ℝ) := max_eq_left (le_trans (min_le_right _ _) h1)
      have hq₁ : q₁ = -(n : ℝ) := max_eq_left (le_trans (min_le_right _ _) (by linarith))
      rw [hq₁, hq₂, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rcases le_total (w / θ) (-(n : ℝ)) with h2 | h2
      · have hq₂ : q₂ = w / θ := by
          dsimp [q₂]; rw [min_eq_right (by linarith), max_eq_right h1]
        rw [hq₂, sub_self, abs_zero]; exact abs_nonneg _
      · rcases le_total (w / θ) (n : ℝ) with h3 | h3
        · have hq₁ : q₁ = w / θ := by dsimp [q₁]; rw [min_eq_right h3, max_eq_right h2]
          have hq₂ : q₂ = w / θ := by
            dsimp [q₂]; rw [min_eq_right (by linarith), max_eq_right h1]
          rw [hq₁, hq₂]
        · rcases le_total (w / θ) ((n + 1 : ℕ) : ℝ) with h4 | h4
          · have hq₂ : q₂ = w / θ := by dsimp [q₂]; rw [min_eq_right h4, max_eq_right h1]
            rw [hq₂, sub_self, abs_zero]; exact abs_nonneg _
          · have hq₁ : q₁ = (n : ℝ) := by
              dsimp [q₁]; rw [min_eq_left h3, max_eq_right (by linarith)]
            have hq₂ : q₂ = ((n + 1 : ℕ) : ℝ) := by
              dsimp [q₂]; rw [min_eq_left h4, max_eq_right (by linarith)]
            rw [hq₁, hq₂, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

private lemma ennKineticTerm_eq_iSup_dualMultiplier {θ : ℝ} (hθ : 0 ≤ θ) (w : ℝ) :
    ennKineticTerm θ w = ⨆ n : ℕ, ENNReal.ofReal
      (dualMultiplier n θ w * w - (dualMultiplier n θ w) ^ 2 / 2 * θ) := by
  refine le_antisymm ?_ (iSup_le fun n ↦
    ofReal_mul_sub_sq_le_ennKineticTerm (dualMultiplier n θ w) hθ w)
  by_cases hw : w = 0
  · simp [hw]
  · rcases eq_or_lt_of_le hθ with rfl | hθ_pos
    · rw [ennKineticTerm_top_of_nonpos le_rfl hw]
      by_contra hne
      set b : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal
        (dualMultiplier n 0 w * w - (dualMultiplier n 0 w) ^ 2 / 2 * 0)
      have hb : b < ⊤ := not_le.mp hne
      obtain ⟨n, hn⟩ := exists_nat_ge ((b.toReal + 1) / |w|)
      have hnw : b.toReal + 1 ≤ (n : ℝ) * |w| := by
        have := mul_le_mul_of_nonneg_right hn (abs_nonneg w)
        rwa [div_mul_cancel₀ _ (abs_ne_zero.mpr hw)] at this
      have hterm : dualMultiplier n 0 w * w - (dualMultiplier n 0 w) ^ 2 / 2 * 0 =
          (n : ℝ) * |w| := by
        rw [dualMultiplier_zero]
        split_ifs with hw_nn
        · rw [abs_of_nonneg hw_nn]; ring
        · rw [abs_of_neg (not_le.mp hw_nn)]; ring
      have hlt : b < ENNReal.ofReal
          (dualMultiplier n 0 w * w - (dualMultiplier n 0 w) ^ 2 / 2 * 0) := by
        rw [hterm]
        conv_lhs => rw [← ENNReal.ofReal_toReal hb.ne]
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]
        linarith
      exact lt_irrefl b (lt_of_lt_of_le hlt (le_iSup
        (fun m : ℕ ↦ ENNReal.ofReal (dualMultiplier m 0 w * w - (dualMultiplier m 0 w) ^ 2 / 2 * 0))
        n))
    · rw [ennKineticTerm_of_pos hθ_pos]
      obtain ⟨n, hn⟩ := exists_nat_ge |w / θ|
      refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal ?_)
      have hbd := abs_le.mp hn
      have hq : dualMultiplier n θ w = w / θ := by
        rw [dualMultiplier_pos hθ_pos, min_eq_right hbd.2, max_eq_right hbd.1]
      rw [hq]
      have hid : w / θ * w - (w / θ) ^ 2 / 2 * θ = w ^ 2 / (2 * θ) := by
        field_simp [hθ_pos.ne']; ring
      exact le_of_eq hid.symm

private lemma measurable_dualMultiplier (n : ℕ) :
    Measurable (fun p : ℝ × ℝ ↦ dualMultiplier n p.1 p.2) := by
  have h1 : Measurable (fun p : ℝ × ℝ ↦ if (0 : ℝ) ≤ p.2 then (n : ℝ) else -(n : ℝ)) :=
    Measurable.ite (measurableSet_le measurable_const measurable_snd)
      measurable_const measurable_const
  have h2 : Measurable (fun p : ℝ × ℝ ↦ max (-(n : ℝ)) (min (n : ℝ) (p.2 / p.1))) :=
    measurable_const.max (measurable_const.min (measurable_snd.div measurable_fst))
  exact Measurable.ite ((measurableSet_singleton (0 : ℝ)).preimage measurable_fst) h1 h2

private lemma iSup_add_iSup_of_monotone {f g : ℕ → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n) + (⨆ n, g n) = ⨆ n, (f n + g n) := by
  refine le_antisymm ?_ (iSup_le fun n ↦ add_le_add (le_iSup f n) (le_iSup g n))
  rw [ENNReal.iSup_add]
  refine @iSup_le ℝ≥0∞ ℕ _ _ _ fun n₁ ↦ ?_
  rw [ENNReal.add_iSup]
  refine @iSup_le ℝ≥0∞ ℕ _ _ _ fun n₂ ↦ ?_
  exact le_iSup_of_le (max n₁ n₂) (add_le_add (hf (le_max_left n₁ n₂)) (hg (le_max_right n₁ n₂)))

private lemma iSup_sum_of_monotone {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Monotone (f i)) :
    (∑ i ∈ s, ⨆ n, f i n) = ⨆ n, ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs_mono : Monotone (fun n ↦ ∑ i ∈ s, f i n) :=
      fun m n hmn ↦ Finset.sum_le_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) hmn
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      iSup_add_iSup_of_monotone (hf a (Finset.mem_insert_self a s)) hs_mono]
    exact iSup_congr fun n ↦ (Finset.sum_insert ha (f := fun i ↦ f i n)).symm

private lemma integrable_of_lintegral_ennKineticTerm_lt_top {θ m : ℝ → ℝ}
    (hm_meas : AEStronglyMeasurable m (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hθ_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 ≤ θ t)
    {M_θ : ℝ} (hθ_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), θ t ≤ M_θ)
    (hfin : ∫⁻ t in Set.Ioc (0 : ℝ) 1, ennKineticTerm (θ t) (m t) < ⊤) :
    Integrable m (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let M : ℝ := max M_θ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M_θ 1)
  have hle : (fun t ↦ ENNReal.ofReal ((m t) ^ 2 / (2 * M))) ≤ᵐ[μ]
      fun t ↦ ennKineticTerm (θ t) (m t) := by
    filter_upwards [hθ_nn, hθ_bdd] with t ht0 htM
    by_cases hmt : m t = 0
    · simp [hmt]
    · rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
      · rw [← ht_eq, ennKineticTerm_top_of_nonpos le_rfl hmt]; exact le_top
      · rw [ennKineticTerm_of_pos ht_pos]
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by linarith [le_max_left M_θ 1]))
  have hsq_meas : AEMeasurable (fun t ↦ ENNReal.ofReal ((m t) ^ 2 / (2 * M))) μ := by
    have hdiv : (fun t ↦ (m t) ^ 2 / (2 * M)) = fun t ↦ (m t) ^ 2 * (2 * M)⁻¹ := by
      ext t; exact div_eq_mul_inv _ _
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hdiv ▸ ((hm_meas.pow 2).mul_const (2 * M)⁻¹)).aemeasurable
  have hsq_ne : ∫⁻ t, ENNReal.ofReal ((m t) ^ 2 / (2 * M)) ∂μ ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono_ae hle) hfin).ne
  have heq_toReal : (fun t ↦ (ENNReal.ofReal ((m t) ^ 2 / (2 * M))).toReal) =
      fun t ↦ (m t) ^ 2 / (2 * M) :=
    funext fun t ↦ ENNReal.toReal_ofReal (div_nonneg (sq_nonneg (m t)) (by positivity))
  have hsq_int : Integrable (fun t ↦ (m t) ^ 2 / (2 * M)) μ :=
    heq_toReal ▸ integrable_toReal_of_lintegral_ne_top hsq_meas hsq_ne
  have hm2_int : Integrable (fun t ↦ (m t) ^ 2) μ := by
    have heq : (fun t ↦ (m t) ^ 2) = fun t ↦ (2 * M) * ((m t) ^ 2 / (2 * M)) := by
      ext t; field_simp [hM_pos.ne']
    exact heq ▸ hsq_int.const_mul (2 * M)
  refine (hm2_int.add (integrable_const (1 : ℝ))).mono' hm_meas (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [abs_nonneg (m t), sq_abs (m t)]

private lemma integrable_mul_bounded_sq {θ q : ℝ → ℝ} {C_q M_θ : ℝ}
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hθ_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 ≤ θ t)
    (hθ_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), θ t ≤ M_θ)
    (hq_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), |q t| ≤ C_q) :
    Integrable (fun t ↦ θ t * (q t ^ 2 / 2)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hdiv : (fun t ↦ q t ^ 2 / 2) = fun t ↦ q t ^ 2 * (2 : ℝ)⁻¹ := by
    ext t; exact div_eq_mul_inv _ _
  refine (integrable_const ((max M_θ 0) * ((max C_q 0) ^ 2 / 2))).mono'
    (hθ_meas.mul (hdiv ▸ (hq_meas.pow 2).mul_const (2 : ℝ)⁻¹)) ?_
  filter_upwards [hθ_nn, hθ_bdd, hq_bdd] with t ht0 htM hqt
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq, ← sq_abs (q t)]
  exact mul_le_mul (htM.trans (le_max_left M_θ 0))
    (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hqt.trans (le_max_left C_q 0)) 2)
      (by norm_num))
    (by positivity) (le_max_right M_θ 0)

private lemma ofReal_sub_integral_le_lintegral {θ m q : ℝ → ℝ} {C_q M_θ : ℝ}
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hm_meas : AEStronglyMeasurable m (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hq_meas : AEStronglyMeasurable q (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hθ_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 ≤ θ t)
    (hθ_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), θ t ≤ M_θ)
    (hq_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), |q t| ≤ C_q) :
    ENNReal.ofReal ((∫ t in (0 : ℝ)..1, m t * q t) -
        (∫ t in (0 : ℝ)..1, θ t * (q t ^ 2 / 2))) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ennKineticTerm (θ t) (m t) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  by_cases hfin : ∫⁻ t, ennKineticTerm (θ t) (m t) ∂μ < ⊤
  · have hm_int := integrable_of_lintegral_ennKineticTerm_lt_top hm_meas hθ_nn hθ_bdd hfin
    have hmq_int : Integrable (fun t ↦ m t * q t) μ := by
      refine (hm_int.norm.const_mul (max C_q 0)).mono' (hm_meas.mul hq_meas) ?_
      filter_upwards [hq_bdd] with t hqt
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hqt.trans (le_max_left C_q 0)) (abs_nonneg _)
    have hθq_int := integrable_mul_bounded_sq hθ_meas hq_meas hθ_nn hθ_bdd hq_bdd
    let f : ℝ → ℝ := fun t ↦ m t * q t - θ t * (q t ^ 2 / 2)
    have hf_int : Integrable f μ := hmq_int.sub hθq_int
    have hf_pos_int : Integrable (fun t ↦ max (f t) 0) μ := hf_int.sup (integrable_const 0)
    simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    rw [← integral_sub hmq_int hθq_int]
    calc
      ENNReal.ofReal (∫ t, f t ∂μ)
          ≤ ENNReal.ofReal (∫ t, max (f t) 0 ∂μ) :=
            ENNReal.ofReal_le_ofReal (integral_mono hf_int hf_pos_int (fun t ↦ le_max_left _ 0))
      _ = ∫⁻ t, ENNReal.ofReal (max (f t) 0) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal hf_pos_int
            (Eventually.of_forall fun t ↦ le_max_right _ _)
      _ = ∫⁻ t, ENNReal.ofReal (f t) ∂μ :=
          lintegral_congr_ae (Eventually.of_forall fun t ↦ by simp [ENNReal.ofReal_max])
      _ ≤ ∫⁻ t, ennKineticTerm (θ t) (m t) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hθ_nn] with t ht0
          have hid : f t = q t * m t - q t ^ 2 / 2 * θ t := by dsimp [f]; ring
          exact hid ▸ ofReal_mul_sub_sq_le_ennKineticTerm (q t) ht0 (m t)
  · rw [not_lt_top_iff.mp hfin]
    exact le_top

private lemma ofReal_sub_integral_eq_lintegral_dual {θ m : ℝ → ℝ} (n : ℕ) {M_θ : ℝ}
    (hθ_meas : AEStronglyMeasurable θ (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hm_int : Integrable m (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hθ_nn : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 ≤ θ t)
    (hθ_bdd : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), θ t ≤ M_θ) :
    let q : ℝ → ℝ := fun t ↦ dualMultiplier n (θ t) (m t)
    ENNReal.ofReal ((∫ t in (0 : ℝ)..1, m t * q t) -
        (∫ t in (0 : ℝ)..1, θ t * (q t ^ 2 / 2))) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (q t * m t - q t ^ 2 / 2 * θ t) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let q : ℝ → ℝ := fun t ↦ dualMultiplier n (θ t) (m t)
  have hq_meas : AEStronglyMeasurable q μ :=
    ((measurable_dualMultiplier n).comp_aemeasurable
      (hθ_meas.prodMk hm_int.aestronglyMeasurable).aemeasurable).aestronglyMeasurable
  have hq_bdd : ∀ᵐ t ∂μ, |q t| ≤ n :=
    Eventually.of_forall fun t ↦ abs_dualMultiplier_le n (θ t) (m t)
  have hmq_int : Integrable (fun t ↦ m t * q t) μ := by
    refine (hm_int.norm.const_mul n).mono' (hm_int.aestronglyMeasurable.mul hq_meas) ?_
    filter_upwards [hq_bdd] with t hqt
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hqt (abs_nonneg _)
  have hθq_int := integrable_mul_bounded_sq hθ_meas hq_meas hθ_nn hθ_bdd hq_bdd
  simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  rw [← integral_sub hmq_int hθq_int]
  have hid : (fun t ↦ m t * q t - θ t * (q t ^ 2 / 2)) =
      fun t ↦ q t * m t - q t ^ 2 / 2 * θ t := by ext t; ring
  rw [hid]
  exact ofReal_integral_eq_lintegral_ofReal (hid ▸ hmq_int.sub hθq_int)
    (hθ_nn.mono fun t ht0 ↦ dualMultiplier_integrand_nonneg n ht0 (m t))

/-- Weak lower semicontinuity of `Optimization.continuousNetworkAction` under pointwise a.e.
convergence of uniformly bounded nonnegative vertex densities `ρs k → ρ` and weak-$^*$
convergence of edge momentum fluxes `ms k ⇀* m` against bounded measurable test functions. -/
public theorem continuousNetworkAction_le_liminf {V E : Type*} [Finite V] [Fintype E]
    (tail head : E → V) {ρs : ℕ → ℝ → V → ℝ} {ms : ℕ → ℝ → E → ℝ}
    {ρ : ℝ → V → ℝ} {m : ℝ → E → ℝ}
    (hρs_meas : ∀ k, AEStronglyMeasurable (ρs k) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hms_meas : ∀ k, AEStronglyMeasurable (ms k) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hρ_meas : AEStronglyMeasurable ρ (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hm_int : IntervalIntegrable m volume 0 1)
    (hρs_nonneg : ∀ k, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, 0 ≤ ρs k t v)
    (hρ_nonneg : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, 0 ≤ ρ t v)
    (hρs_bdd : ∃ M_ρ : ℝ, ∀ k, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, ρs k t v ≤ M_ρ)
    (hρ_tendsto : ∀ v, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      Tendsto (fun k ↦ ρs k t v) atTop (𝓝 (ρ t v)))
    (hm_weakStar : ∀ (e : E) (ψ : ℝ → ℝ),
      AEStronglyMeasurable ψ (volume.restrict (Set.Ioc (0 : ℝ) 1)) →
      (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), |ψ t| ≤ C) →
      Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, ms k t e * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, m t e * ψ t))) :
    continuousNetworkAction tail head ρ m ≤
      liminf (fun k ↦ continuousNetworkAction tail head (ρs k) (ms k)) atTop := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  obtain ⟨M_ρ, hM_ρ⟩ := hρs_bdd
  have hm_int' : Integrable m μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)).mp hm_int
  have hm_meas : AEStronglyMeasurable m μ := hm_int'.aestronglyMeasurable
  have hρ_bdd : ∀ᵐ t ∂μ, ∀ v, ρ t v ≤ M_ρ := by
    have : Countable V := Finite.to_countable
    rw [ae_all_iff]
    intro v
    filter_upwards [ae_all_iff.mpr hM_ρ, hρ_tendsto v] with t htk hlim
    exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ htk k v)
  let qEnd : (E → V) → ℕ → E → ℝ → ℝ := fun endpt n e t ↦
    dualMultiplier n (ρ t (endpt e)) (m t e)
  have hq_meas : ∀ endpt n e, AEStronglyMeasurable (qEnd endpt n e) μ := fun endpt n e ↦
    ((measurable_dualMultiplier n).comp_aemeasurable
      (((continuous_apply (endpt e)).comp_aestronglyMeasurable hρ_meas).prodMk
        ((continuous_apply e).comp_aestronglyMeasurable hm_meas)).aemeasurable).aestronglyMeasurable
  let termSeq : (E → V) → ℕ → E → ℕ → ℝ≥0∞ := fun endpt n e k ↦
    ENNReal.ofReal ((∫ t in (0 : ℝ)..1, ms k t e * qEnd endpt n e t) -
      (∫ t in (0 : ℝ)..1, ρs k t (endpt e) * (qEnd endpt n e t ^ 2 / 2)))
  let termLim : (E → V) → ℕ → E → ℝ≥0∞ := fun endpt n e ↦
    ENNReal.ofReal ((∫ t in (0 : ℝ)..1, m t e * qEnd endpt n e t) -
      (∫ t in (0 : ℝ)..1, ρ t (endpt e) * (qEnd endpt n e t ^ 2 / 2)))
  have hterm_tendsto : ∀ endpt n e,
      Tendsto (termSeq endpt n e) atTop (𝓝 (termLim endpt n e)) := by
    intro endpt n e
    refine ENNReal.continuous_ofReal.tendsto _ |>.comp ?_
    have hm_lim := hm_weakStar e (qEnd endpt n e) (hq_meas endpt n e)
      ⟨n, Eventually.of_forall fun t ↦ abs_dualMultiplier_le n _ _⟩
    have hρ_lim : Tendsto
        (fun k ↦ ∫ t in (0 : ℝ)..1, ρs k t (endpt e) * (qEnd endpt n e t ^ 2 / 2))
        atTop (𝓝 (∫ t in (0 : ℝ)..1, ρ t (endpt e) * (qEnd endpt n e t ^ 2 / 2))) := by
      simp_rw [intervalIntegral.integral_of_le (zero_le_one' ℝ)]
      have hdiv_q : (fun t ↦ qEnd endpt n e t ^ 2 / 2) =
          fun t ↦ qEnd endpt n e t ^ 2 * (2 : ℝ)⁻¹ := by
        ext t; exact div_eq_mul_inv _ _
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ max M_ρ 0 * ((n : ℝ) ^ 2 / 2))
        (fun k ↦ ((continuous_apply (endpt e)).comp_aestronglyMeasurable (hρs_meas k)).mul
          (hdiv_q ▸ ((hq_meas endpt n e).pow 2).mul_const (2 : ℝ)⁻¹))
        (integrable_const _) (fun k ↦ ?_) ?_
      · filter_upwards [hρs_nonneg k, hM_ρ k] with t ht0 htM
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ht0 _), abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sq, ← sq_abs (qEnd endpt n e t)]
        exact mul_le_mul ((htM _).trans (le_max_left M_ρ 0))
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
            (abs_dualMultiplier_le n _ _) 2) (by norm_num))
          (by positivity) (le_max_right M_ρ 0)
      · filter_upwards [hρ_tendsto (endpt e)] with t ht
        exact ht.mul_const _
    exact hm_lim.sub hρ_lim
  let S_seq : ℕ → ℕ → ℝ≥0∞ := fun n k ↦ ∑ e : E, (termSeq tail n e k + termSeq head n e k)
  let S_lim : ℕ → ℝ≥0∞ := fun n ↦ ∑ e : E, (termLim tail n e + termLim head n e)
  have hS_tendsto : ∀ n, Tendsto (S_seq n) atTop (𝓝 (S_lim n)) := fun n ↦
    tendsto_finsetSum Finset.univ fun e _ ↦ (hterm_tendsto tail n e).add (hterm_tendsto head n e)
  have hS_le_seq : ∀ n k, S_seq n k ≤ continuousNetworkAction tail head (ρs k) (ms k) := by
    intro n k
    have hle_end (endpt : E → V) (e : E) : termSeq endpt n e k ≤
        ∫⁻ t, ennKineticTerm (ρs k t (endpt e)) (ms k t e) ∂μ :=
      ofReal_sub_integral_le_lintegral
        ((continuous_apply (endpt e)).comp_aestronglyMeasurable (hρs_meas k))
        ((continuous_apply e).comp_aestronglyMeasurable (hms_meas k))
        (hq_meas endpt n e) ((hρs_nonneg k).mono fun t h ↦ h _) ((hM_ρ k).mono fun t h ↦ h _)
        (Eventually.of_forall fun t ↦ abs_dualMultiplier_le n _ _)
    have hsum_le : S_seq n k ≤ ∑ e : E,
        ((∫⁻ t, ennKineticTerm (ρs k t (tail e)) (ms k t e) ∂μ) +
         (∫⁻ t, ennKineticTerm (ρs k t (head e)) (ms k t e) ∂μ)) :=
      Finset.sum_le_sum fun e _ ↦ add_le_add (hle_end tail e) (hle_end head e)
    refine hsum_le.trans_eq ?_
    have hae_m : ∀ endpt : E → V, ∀ e : E,
        AEMeasurable (fun t ↦ ennKineticTerm (ρs k t (endpt e)) (ms k t e)) μ := fun endpt e ↦
      lowerSemicontinuous_ennKineticTerm.measurable.comp_aemeasurable
        (((continuous_apply (endpt e)).comp_aestronglyMeasurable (hρs_meas k)).prodMk
          ((continuous_apply e).comp_aestronglyMeasurable (hms_meas k))).aemeasurable
    have hpair (e : E) :
        (∫⁻ t, ennKineticTerm (ρs k t (tail e)) (ms k t e) ∂μ) +
          (∫⁻ t, ennKineticTerm (ρs k t (head e)) (ms k t e) ∂μ) =
        ∫⁻ t, (ennKineticTerm (ρs k t (tail e)) (ms k t e) +
          ennKineticTerm (ρs k t (head e)) (ms k t e)) ∂μ := by
      rw [← lintegral_add_left' (hae_m tail e)]
    simp_rw [hpair]
    rw [← lintegral_finsetSum'
        (f := fun e t ↦ ennKineticTerm (ρs k t (tail e)) (ms k t e) +
          ennKineticTerm (ρs k t (head e)) (ms k t e))
        Finset.univ (fun e _ ↦ (hae_m tail e).add (hae_m head e)),
      continuousNetworkAction_def]
    refine lintegral_congr fun t ↦ ?_
    rw [networkKineticEnergy_def]
  have hS_le_liminf : ∀ n, S_lim n ≤
      liminf (fun k ↦ continuousNetworkAction tail head (ρs k) (ms k)) atTop := by
    intro n
    rw [← (hS_tendsto n).liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall (hS_le_seq n))
  let gEnd : (E → V) → ℕ → E → ℝ → ℝ≥0∞ := fun endpt n e t ↦ ENNReal.ofReal
    (qEnd endpt n e t * m t e - qEnd endpt n e t ^ 2 / 2 * ρ t (endpt e))
  have hg_meas : ∀ endpt n e, AEMeasurable (gEnd endpt n e) μ := fun endpt n e ↦ by
    have hdiv_q : (fun t ↦ qEnd endpt n e t ^ 2 / 2) =
        fun t ↦ qEnd endpt n e t ^ 2 * (2 : ℝ)⁻¹ := by
      ext t; exact div_eq_mul_inv _ _
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((hq_meas endpt n e).mul ((continuous_apply e).comp_aestronglyMeasurable hm_meas)).sub
        ((hdiv_q ▸ ((hq_meas endpt n e).pow 2).mul_const (2 : ℝ)⁻¹).mul
          ((continuous_apply (endpt e)).comp_aestronglyMeasurable hρ_meas))).aemeasurable
  have hS_lim_eq : ∀ n, S_lim n =
      ∫⁻ t, ∑ e : E, (gEnd tail n e t + gEnd head n e t) ∂μ := by
    intro n
    have hpt (endpt : E → V) (e : E) : termLim endpt n e = ∫⁻ t, gEnd endpt n e t ∂μ :=
      ofReal_sub_integral_eq_lintegral_dual n
        ((continuous_apply (endpt e)).comp_aestronglyMeasurable hρ_meas)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ ℝ) e).integrable_comp hm_int')
        (hρ_nonneg.mono fun t h ↦ h _) (hρ_bdd.mono fun t h ↦ h _)
    simp_rw [S_lim, hpt, ← lintegral_add_left' (hg_meas tail n _)]
    exact (lintegral_finsetSum'
      (f := fun e t ↦ gEnd tail n e t + gEnd head n e t)
      Finset.univ (fun e _ ↦ (hg_meas tail n e).add (hg_meas head n e))).symm
  have hsup_eq : (⨆ n : ℕ, S_lim n) = continuousNetworkAction tail head ρ m := by
    simp_rw [hS_lim_eq]
    have hint_meas : ∀ n,
        AEMeasurable (fun t ↦ ∑ e : E, (gEnd tail n e t + gEnd head n e t)) μ :=
      fun n ↦ Finset.aemeasurable_fun_sum Finset.univ fun e _ ↦
        (hg_meas tail n e).add (hg_meas head n e)
    have hint_mono : ∀ᵐ t ∂μ,
        Monotone fun n ↦ ∑ e : E, (gEnd tail n e t + gEnd head n e t) := by
      filter_upwards [hρ_nonneg] with t ht0 n₁ n₂ hn
      refine Finset.sum_le_sum fun e _ ↦ add_le_add ?_ ?_ <;>
        exact ENNReal.ofReal_le_ofReal (dualMultiplier_integrand_monotone (ht0 _) (m t e) hn)
    rw [← lintegral_iSup' hint_meas hint_mono]
    refine lintegral_congr_ae ?_
    filter_upwards [hρ_nonneg] with t ht0
    have hterm_mono (endpt : E → V) (e : E) : Monotone (fun n ↦ gEnd endpt n e t) :=
      fun n₁ n₂ hn ↦ ENNReal.ofReal_le_ofReal
        (dualMultiplier_integrand_monotone (ht0 _) (m t e) hn)
    rw [← iSup_sum_of_monotone Finset.univ _
      fun e _ ↦ (hterm_mono tail e).add (hterm_mono head e)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← iSup_add_iSup_of_monotone (hterm_mono tail e) (hterm_mono head e),
      ← ennKineticTerm_eq_iSup_dualMultiplier (ht0 (tail e)) (m t e),
      ← ennKineticTerm_eq_iSup_dualMultiplier (ht0 (head e)) (m t e)]
  exact hsup_eq ▸ iSup_le hS_le_liminf

private lemma mul_liminf_le_liminf_mul_ennreal (a : ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    a * liminf f atTop ≤ liminf (fun k ↦ a * f k) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  refine iSup_le fun N : ℕ ↦ le_iSup_of_le N (le_iInf fun k : ℕ ↦ le_iInf fun hk ↦ ?_)
  exact mul_le_mul_of_nonneg_left (iInf₂_le k hk) bot_le

private lemma liminf_add_le_liminf_add_ennreal (f g : ℕ → ℝ≥0∞) :
    liminf f atTop + liminf g atTop ≤ liminf (fun k ↦ f k + g k) atTop := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat, Filter.liminf_eq_iSup_iInf_of_nat,
    Filter.liminf_eq_iSup_iInf_of_nat, ENNReal.iSup_add, iSup_le_iff]
  intro N₁
  rw [ENNReal.add_iSup, iSup_le_iff]
  intro N₂
  refine le_iSup_of_le (max N₁ N₂) (le_iInf fun k : ℕ ↦ le_iInf fun hk ↦ ?_)
  exact add_le_add (iInf₂_le k ((le_max_left N₁ N₂).trans hk))
    (iInf₂_le k ((le_max_right N₁ N₂).trans hk))

private lemma liminf_sum_le_liminf_sum_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ≥0∞) :
    (∑ i ∈ s, liminf (f i) atTop) ≤ liminf (fun k ↦ ∑ i ∈ s, f i k) atTop := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (add_le_add_right ih (liminf (f a) atTop)).trans
      ((liminf_add_le_liminf_add_ennreal (f a) (fun k ↦ ∑ i ∈ s, f i k)).trans_eq ?_)
    simp_rw [Finset.sum_insert ha]

/-- Weak lower semicontinuity of `Optimization.multiCommodityNetworkAction` for arbitrary real
commodity weights (clamped via `ENNReal.ofReal`). -/
public theorem multiCommodityNetworkAction_le_liminf {C V E : Type*}
    [Fintype C] [Finite V] [Fintype E]
    (tail head : E → V) (w : C → ℝ)
    {ρs : C → ℕ → ℝ → V → ℝ} {ms : C → ℕ → ℝ → E → ℝ}
    {ρ : C → ℝ → V → ℝ} {m : C → ℝ → E → ℝ}
    (hρs_meas : ∀ c k, AEStronglyMeasurable (ρs c k) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hms_meas : ∀ c k, AEStronglyMeasurable (ms c k) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hρ_meas : ∀ c, AEStronglyMeasurable (ρ c) (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hm_int : ∀ c, IntervalIntegrable (m c) volume 0 1)
    (hρs_nonneg : ∀ c k, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, 0 ≤ ρs c k t v)
    (hρ_nonneg : ∀ c, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, 0 ≤ ρ c t v)
    (hρs_bdd : ∀ c, ∃ M_ρ : ℝ, ∀ k,
      ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), ∀ v, ρs c k t v ≤ M_ρ)
    (hρ_tendsto : ∀ c v, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
      Tendsto (fun k ↦ ρs c k t v) atTop (𝓝 (ρ c t v)))
    (hm_weakStar : ∀ (c : C) (e : E) (ψ : ℝ → ℝ),
      AEStronglyMeasurable ψ (volume.restrict (Set.Ioc (0 : ℝ) 1)) →
      (∃ K : ℝ, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) 1), |ψ t| ≤ K) →
      Tendsto (fun k ↦ ∫ t in (0 : ℝ)..1, ms c k t e * ψ t) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, m c t e * ψ t))) :
    multiCommodityNetworkAction tail head w ρ m ≤
      liminf (fun k ↦ multiCommodityNetworkAction tail head w (fun c ↦ ρs c k) (fun c ↦ ms c k))
        atTop := by
  have hc_le : ∀ c : C, ENNReal.ofReal (w c) * continuousNetworkAction tail head (ρ c) (m c) ≤
      liminf (fun k ↦ ENNReal.ofReal (w c) *
        continuousNetworkAction tail head (ρs c k) (ms c k)) atTop := fun c ↦
    (mul_le_mul_of_nonneg_left
      (continuousNetworkAction_le_liminf tail head (hρs_meas c) (hms_meas c) (hρ_meas c)
        (hm_int c) (hρs_nonneg c) (hρ_nonneg c) (hρs_bdd c) (hρ_tendsto c) (hm_weakStar c))
      bot_le).trans (mul_liminf_le_liminf_mul_ennreal _ _)
  exact (Finset.sum_le_sum fun c _ ↦ hc_le c).trans
    (liminf_sum_le_liminf_sum_ennreal Finset.univ _)

end Optimization
