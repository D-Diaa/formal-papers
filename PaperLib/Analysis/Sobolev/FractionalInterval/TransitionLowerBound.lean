/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.FractionalInterval.Basic
public import PaperLib.Analysis.Sobolev.FractionalInterval.Rearrangement

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Fractional Phase-Transition Lower Bounds

Alberti–Bouchitté–Seppecher $H^{1/2}$ phase-transition lower bounds on bounded open intervals
`(l, r) ⊂ ℝ`:

1. **Critical-scale transition functionals**: unweighted `slobodeckijTransitionEnergy` and
   kernel-weighted `slobodeckijTransitionEnergyWeighted`, with `_def` and `a.e.` congruence.
2. **Alberti–Bouchitté–Seppecher lower bound**: explicit logarithmic lower bound on `(l, r)` for
   functions with positive-measure preimages in both wells `{u ≤ τ - 1}` and `{u ≥ 1 - τ}`
   (`0 < τ < 1 / 8`), together with kernel-weighted variants (`α ≤ k ≤ β`) for periodic or
   heterogeneous fractional models.
3. **Concrete witnesses on `(0, 1)`**: positivity of a single-step transition for `(x^2 - 1)^2`
   and vanishing on the constant `u ≡ 1`.

## Main declarations

- `MeasureTheory.slobodeckijTransitionEnergy`, `MeasureTheory.slobodeckijTransitionEnergyWeighted`:
  unweighted and kernel-weighted critical-scale $H^{1/2}$ phase-transition functionals.
- `MeasureTheory.slobodeckijTransitionEnergy_congr_ae`: `a.e.` invariance on `(l, r)`.
- `MeasureTheory.slobodeckijTransitionEnergy_lowerBound`: Alberti–Bouchitté–Seppecher
  phase-transition lower bound.
- `MeasureTheory.slobodeckijTransitionEnergyWeighted_lowerBound`,
  `MeasureTheory.slobodeckijTransitionEnergyWeighted_lowerBound_of_le`: kernel-weighted lower bounds
  under positive uniform lower and upper kernel bounds.
- `MeasureTheory.slobodeckijTransitionEnergy_singleStep_pos_witness`,
  `MeasureTheory.slobodeckijTransitionEnergy_const_one_zero`: non-vacuity and sharpness witnesses.
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology
open scoped ENNReal NNReal Interval

/-! ### Phase-transition energy functionals and lower bounds -/

section PhaseTransitionLowerBound

/-- Critical-scale phase-transition energy functional on `(l, r)` for potential `W : ℝ → ℝ` and
transition scale `ε`:
$$\bar{F}_\varepsilon(u, (l, r)) = \frac{1}{\varepsilon |\log \varepsilon|} \int_l^r W(u(t))\,dt
  + \frac{1}{|\log \varepsilon|} |u|_{H^{1/2}(l, r)}^2 \in [0, \infty].$$ -/
@[expose]
def slobodeckijTransitionEnergy (W : ℝ → ℝ) (ε l r : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u t))) +
    (ENNReal.ofReal |Real.log ε|)⁻¹ * slobodeckijHalfEnergy l r u

theorem slobodeckijTransitionEnergy_def (W : ℝ → ℝ) (ε l r : ℝ) (u : ℝ → ℝ) :
    slobodeckijTransitionEnergy W ε l r u =
      (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u t))) +
        (ENNReal.ofReal |Real.log ε|)⁻¹ * slobodeckijHalfEnergy l r u :=
  rfl

/-- Almost-everywhere congruence on `(l, r)` for `slobodeckijTransitionEnergy`. -/
theorem slobodeckijTransitionEnergy_congr_ae (W : ℝ → ℝ) (ε l r : ℝ) {u v : ℝ → ℝ}
    (h : u =ᵐ[volume.restrict (Ioo l r)] v) :
    slobodeckijTransitionEnergy W ε l r u = slobodeckijTransitionEnergy W ε l r v := by
  simp only [slobodeckijTransitionEnergy_def]
  have hW : ∫⁻ t in Ioo l r, ENNReal.ofReal (W (u t)) =
      ∫⁻ t in Ioo l r, ENNReal.ofReal (W (v t)) :=
    lintegral_congr_ae (h.mono fun _ ht ↦ by dsimp only; rw [ht])
  rw [slobodeckijHalfEnergy_congr_ae h, hW]

/-- Kernel-weighted critical-scale phase-transition energy functional on `(l, r)` with kernel
coefficient `k : ℝ → ℝ → ℝ`. -/
@[expose]
def slobodeckijTransitionEnergyWeighted (W : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (ε l r : ℝ)
    (u : ℝ → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u t))) +
    (ENNReal.ofReal |Real.log ε|)⁻¹ *
      ∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r,
        ENNReal.ofReal (k s t) * (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2))

theorem slobodeckijTransitionEnergyWeighted_def (W : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (ε l r : ℝ)
    (u : ℝ → ℝ) :
    slobodeckijTransitionEnergyWeighted W k ε l r u =
      (ENNReal.ofReal (ε * |Real.log ε|))⁻¹ * (∫⁻ t in Ioo l r, ENNReal.ofReal (W (u t))) +
        (ENNReal.ofReal |Real.log ε|)⁻¹ *
          ∫⁻ t in Ioo l r, ∫⁻ s in Ioo l r,
            ENNReal.ofReal (k s t) * (‖u t - u s‖ₑ ^ 2 / ENNReal.ofReal ((t - s) ^ 2)) :=
  rfl

private lemma prod_inv_sq_le_slobodeckij {X Y : Set ℝ} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) {u₀ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, c ≤ |u₀ x - u₀ y|) :
    ENNReal.ofReal (c ^ 2) *
        (∫⁻ x in X, ∫⁻ y in Y, (ENNReal.ofReal ((x - y) ^ 2))⁻¹) ≤
      ∫⁻ p in X ×ˢ Y,
        ‖u₀ p.1 - u₀ p.2‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂(volume.prod volume) := by
  have hm_inv : Measurable fun p : ℝ × ℝ ↦ (ENNReal.ofReal ((p.1 - p.2) ^ 2))⁻¹ :=
    (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal).inv
  rw [← setLIntegral_prod (fun p : ℝ × ℝ ↦ (ENNReal.ofReal ((p.1 - p.2) ^ 2))⁻¹)
    hm_inv.aemeasurable, ← lintegral_const_mul _ hm_inv]
  refine setLIntegral_mono' (hX.prod hY) fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_
  have hsq : ENNReal.ofReal (c ^ 2) ≤ ‖u₀ x - u₀ y‖ₑ ^ 2 := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc (hsep x hx y hy) 2)
  rw [div_eq_mul_inv]
  exact mul_le_mul' hsq le_rfl

private lemma slobodeckijTransitionEnergy_lowerBound_aux
    {W u₀ : ℝ → ℝ} {τ ε l r σ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hlr : l < r)
    (hσ : 0 < σ) (hW : ∀ x, τ ≤ |(|x| - 1)| → σ ≤ W x)
    (hu₀ : Measurable u₀)
    (hA_pos : 0 < volume {t ∈ Ioo l r | u₀ t ≤ τ - 1})
    (hB_pos : 0 < volume {t ∈ Ioo l r | 1 - τ ≤ u₀ t}) :
    let L := r - l
    let a := (volume {t ∈ Ioo l r | u₀ t ≤ τ - 1}).toReal / L
    let b := (volume {t ∈ Ioo l r | 1 - τ ≤ u₀ t}).toReal / L
    ENNReal.ofReal (8 * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (a * b) + |Real.log ε| + Real.log L + Real.log (σ / (8 * (1 - τ) ^ 2)))) ≤
      slobodeckijTransitionEnergy W ε l r u₀ := by
  intro L a b
  let A := {t ∈ Ioo l r | u₀ t ≤ τ - 1}
  let B := {t ∈ Ioo l r | 1 - τ ≤ u₀ t}
  have hA_meas : MeasurableSet A := measurableSet_Ioo.inter (hu₀ measurableSet_Iic)
  have hB_meas : MeasurableSet B := measurableSet_Ioo.inter (hu₀ measurableSet_Ici)
  have hA_sub : A ⊆ Ioo l r := fun _ ht ↦ ht.1
  have hB_sub : B ⊆ Ioo l r := fun _ ht ↦ ht.1
  have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ htA htB ↦ by
    linarith [htA.2, htB.2]
  have hL_pos : 0 < L := sub_pos.mpr hlr
  have hIoo_ne : volume (Ioo l r) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  have hmA_ne : volume A ≠ ⊤ := ne_top_of_le_ne_top hIoo_ne (measure_mono hA_sub)
  have hmB_ne : volume B ≠ ⊤ := ne_top_of_le_ne_top hIoo_ne (measure_mono hB_sub)
  have hmA_pos : 0 < (volume A).toReal := ENNReal.toReal_pos hA_pos.ne' hmA_ne
  have hmB_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hB_pos.ne' hmB_ne
  have ha_pos : 0 < a := div_pos hmA_pos hL_pos
  have hb_pos : 0 < b := div_pos hmB_pos hL_pos
  have hlogε_neg : Real.log ε < 0 := Real.log_neg hε₀ hε₁
  have hlogε_abs : |Real.log ε| = -Real.log ε := abs_of_neg hlogε_neg
  have hlogε_pos : 0 < |Real.log ε| := abs_pos.mpr hlogε_neg.ne
  have hm_sum_le : (volume A).toReal + (volume B).toReal ≤ L := by
    have hvol : volume A + volume B ≤ volume (Ioo l r) := by
      rw [← measure_union hAB_disj hB_meas]
      exact measure_mono (union_subset hA_sub hB_sub)
    rw [← ENNReal.ofReal_toReal hmA_ne, ← ENNReal.ofReal_toReal hmB_ne, Real.volume_Ioo,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg] at hvol
    exact (ENNReal.ofReal_le_ofReal_iff hL_pos.le).mp hvol
  have hab_le_one : a + b ≤ 1 := by
    dsimp [a, b, L]; rw [← add_div, div_le_one hL_pos]; exact hm_sum_le
  have hker_meas : Measurable
      fun p : ℝ × ℝ ↦ ‖u₀ p.1 - u₀ p.2‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) :=
    (((hu₀.comp measurable_fst).sub (hu₀.comp measurable_snd)).eNorm.pow_const 2).div
      (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal)
  have hnonlocal_lb :
      ENNReal.ofReal (8 * (1 - τ) ^ 2) *
          (∫⁻ s in Ioo l (l + (volume A).toReal),
            ∫⁻ t in Ioo (r - (volume B).toReal) r, (ENNReal.ofReal ((s - t) ^ 2))⁻¹) ≤
        slobodeckijHalfEnergy l r u₀ := by
    have hprod_eq : slobodeckijHalfEnergy l r u₀ =
        ∫⁻ p in Ioo l r ×ˢ Ioo l r,
          ‖u₀ p.1 - u₀ p.2‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂(volume.prod volume) := by
      rw [slobodeckijHalfEnergy_def, setLIntegral_prod _ hker_meas.aemeasurable]
    have hsep_AB : ∀ s ∈ A, ∀ t ∈ B, 2 * (1 - τ) ≤ |u₀ s - u₀ t| := fun s hs t ht ↦ by
      have h3 : 2 * (1 - τ) ≤ u₀ t - u₀ s := by linarith [hs.2, ht.2]
      exact h3.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))
    have hsep_BA : ∀ t ∈ B, ∀ s ∈ A, 2 * (1 - τ) ≤ |u₀ t - u₀ s| := fun t ht s hs ↦
      (hsep_AB s hs t ht).trans_eq (abs_sub_comm _ _)
    have hterm_AB := prod_inv_sq_le_slobodeckij hA_meas hB_meas (by linarith) hsep_AB
    have hterm_BA0 := prod_inv_sq_le_slobodeckij hB_meas hA_meas (by linarith) hsep_BA
    have hm_inv : Measurable fun p : ℝ × ℝ ↦ (ENNReal.ofReal ((p.1 - p.2) ^ 2))⁻¹ :=
      (((measurable_fst.sub measurable_snd).pow_const 2).ennreal_ofReal).inv
    have hswap_int : (∫⁻ s in A, ∫⁻ t in B, (ENNReal.ofReal ((s - t) ^ 2))⁻¹) =
        ∫⁻ t in B, ∫⁻ s in A, (ENNReal.ofReal ((t - s) ^ 2))⁻¹ := by
      rw [lintegral_lintegral_swap hm_inv.aemeasurable]
      exact lintegral_congr fun t ↦ lintegral_congr fun s ↦ by
        rw [show (t - s) ^ 2 = (s - t) ^ 2 by ring]
    rw [show (2 * (1 - τ)) ^ 2 = 4 * (1 - τ) ^ 2 by ring] at hterm_AB hterm_BA0
    rw [← hswap_int] at hterm_BA0
    have h8_eq : ENNReal.ofReal (8 * (1 - τ) ^ 2) =
        ENNReal.ofReal (4 * (1 - τ) ^ 2) + ENNReal.ofReal (4 * (1 - τ) ^ 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hrearr := lintegral_inv_sq_rearrangement_Ioo hlr hA_meas hB_meas hA_sub hB_sub hAB_disj
    have hAB_BA_disj : Disjoint (A ×ˢ B) (B ×ˢ A) :=
      Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ Set.disjoint_left.mp hAB_disj h1.1 h2.1
    calc ENNReal.ofReal (8 * (1 - τ) ^ 2) *
          (∫⁻ s in Ioo l (l + (volume A).toReal),
            ∫⁻ t in Ioo (r - (volume B).toReal) r, (ENNReal.ofReal ((s - t) ^ 2))⁻¹)
        ≤ ENNReal.ofReal (8 * (1 - τ) ^ 2) *
            (∫⁻ s in A, ∫⁻ t in B, (ENNReal.ofReal ((s - t) ^ 2))⁻¹) :=
          mul_le_mul' le_rfl hrearr
      _ = ENNReal.ofReal (4 * (1 - τ) ^ 2) *
              (∫⁻ s in A, ∫⁻ t in B, (ENNReal.ofReal ((s - t) ^ 2))⁻¹) +
            ENNReal.ofReal (4 * (1 - τ) ^ 2) *
              (∫⁻ s in A, ∫⁻ t in B, (ENNReal.ofReal ((s - t) ^ 2))⁻¹) := by
          rw [h8_eq, add_mul]
      _ ≤ (∫⁻ p in A ×ˢ B,
              ‖u₀ p.1 - u₀ p.2‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂(volume.prod volume)) +
            (∫⁻ p in B ×ˢ A,
              ‖u₀ p.1 - u₀ p.2‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂(volume.prod volume)) :=
          add_le_add hterm_AB hterm_BA0
      _ = ∫⁻ p in (A ×ˢ B) ∪ (B ×ˢ A),
              ‖u₀ p.1 - u₀ p.2‖ₑ ^ 2 / ENNReal.ofReal ((p.1 - p.2) ^ 2) ∂(volume.prod volume) :=
          (lintegral_union (hB_meas.prod hA_meas) hAB_BA_disj).symm
      _ ≤ slobodeckijHalfEnergy l r u₀ := by
          rw [hprod_eq]
          exact lintegral_mono_set
            (union_subset (prod_mono hA_sub hB_sub) (prod_mono hB_sub hA_sub))
  rcases eq_or_lt_of_le hab_le_one with hab_eq | hab_lt
  · have hsum_eq : (volume A).toReal + (volume B).toReal = L := by
      dsimp [a, b, L] at hab_eq
      rwa [← add_div, div_eq_one_iff_eq hL_pos.ne'] at hab_eq
    have htop := lintegral_Ioo_left_right_inv_sq_eq_top hmA_pos hmB_pos hsum_eq
    rw [htop] at hnonlocal_lb
    have h8_ne : ENNReal.ofReal (8 * (1 - τ) ^ 2) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; nlinarith
    have hlog_ne : (ENNReal.ofReal |Real.log ε|)⁻¹ ≠ 0 := by
      rw [ENNReal.inv_ne_zero]; exact ENNReal.ofReal_ne_top
    rw [ENNReal.mul_top h8_ne, top_le_iff] at hnonlocal_lb
    rw [slobodeckijTransitionEnergy_def, hnonlocal_lb, ENNReal.mul_top hlog_ne, add_top]
    exact le_top
  · have hsum_lt : (volume A).toReal + (volume B).toReal < L := by
      dsimp [a, b, L] at hab_lt
      rwa [← add_div, div_lt_one hL_pos] at hab_lt
    have hnonlocal_eval := lintegral_Ioo_left_right_inv_sq hmA_pos hmB_pos hsum_lt
    rw [hnonlocal_eval] at hnonlocal_lb
    set c : ℝ := 1 - a - b
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have h_ratio_eq :
        ((r - l - (volume A).toReal) * (r - l - (volume B).toReal)) /
            ((r - l) * (r - l - (volume A).toReal - (volume B).toReal)) =
          ((1 - a) * (1 - b)) / c := by
      dsimp [a, b, c, L]; field_simp [hL_pos.ne']; ring
    rw [h_ratio_eq] at hnonlocal_lb
    let C := Ioo l r \ (A ∪ B)
    have hC_meas : MeasurableSet C := measurableSet_Ioo.diff (hA_meas.union hB_meas)
    have hC_vol : volume C = ENNReal.ofReal (c * L) := by
      have hAB_sub : A ∪ B ⊆ Ioo l r := union_subset hA_sub hB_sub
      have h_eq := measure_sdiff hAB_sub (hA_meas.union hB_meas).nullMeasurableSet
        (ne_top_of_le_ne_top hIoo_ne (measure_mono hAB_sub))
      rw [measure_union hAB_disj hB_meas, Real.volume_Ioo,
        ← ENNReal.ofReal_toReal hmA_ne, ← ENNReal.ofReal_toReal hmB_ne,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_sub _ (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)] at h_eq
      rw [h_eq]; congr 1; dsimp [a, b, c, L]; field_simp [hL_pos.ne']; ring
    have hC_W : ∀ t ∈ C, σ ≤ W (u₀ t) := fun t ht ↦ by
      have hnotA : ¬ u₀ t ≤ τ - 1 := fun hle ↦ ht.2 (Or.inl ⟨ht.1, hle⟩)
      have hnotB : ¬ 1 - τ ≤ u₀ t := fun hge ↦ ht.2 (Or.inr ⟨ht.1, hge⟩)
      push Not at hnotA hnotB
      refine hW (u₀ t) ?_
      rcases le_total 0 (u₀ t) with hu0 | hu0
      · rw [abs_of_nonneg hu0, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos hu0, show |(-u₀ t - 1)| = 1 + u₀ t by
          rw [abs_of_nonpos (by linarith)]; ring]
        linarith
    have hpot_lb : ENNReal.ofReal (σ * c * L) ≤ ∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t)) := by
      calc ENNReal.ofReal (σ * c * L) = ENNReal.ofReal σ * ENNReal.ofReal (c * L) := by
            rw [mul_assoc, ENNReal.ofReal_mul hσ.le]
        _ = ∫⁻ _ in C, ENNReal.ofReal σ := by rw [setLIntegral_const, hC_vol, mul_comm]
        _ ≤ ∫⁻ t in C, ENNReal.ofReal (W (u₀ t)) :=
            setLIntegral_mono' hC_meas fun t ht ↦ ENNReal.ofReal_le_ofReal (hC_W t ht)
        _ ≤ ∫⁻ t in Ioo l r, ENNReal.ofReal (W (u₀ t)) := lintegral_mono_set sdiff_subset
    have hεlog_pos : 0 < ε * |Real.log ε| := mul_pos hε₀ hlogε_pos
    have h1ab_pos : 0 < (1 - a) * (1 - b) := mul_pos (by linarith) (by linarith)
    have h_ab_lt : a * b < (1 - a) * (1 - b) := by
      have : (1 - a) * (1 - b) - a * b = 1 - a - b := by ring
      linarith
    have hratio_gt_one : 1 < ((1 - a) * (1 - b)) / c := by
      rw [one_lt_div hc_pos]
      nlinarith [mul_pos ha_pos hb_pos]
    have hlog_ratio_pos : 0 < Real.log (((1 - a) * (1 - b)) / c) := Real.log_pos hratio_gt_one
    have h1τ : 0 < 1 - τ := by linarith
    have htot :
        ENNReal.ofReal (σ * c * L / (ε * |Real.log ε|) +
            8 * (1 - τ) ^ 2 / |Real.log ε| * Real.log (((1 - a) * (1 - b)) / c)) ≤
          slobodeckijTransitionEnergy W ε l r u₀ := by
      rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hlog_ratio_pos.le),
        slobodeckijTransitionEnergy_def]
      refine add_le_add ?_ ?_
      · rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hεlog_pos.le),
          ENNReal.ofReal_inv_of_pos hεlog_pos]
        exact mul_le_mul' le_rfl hpot_lb
      · rw [div_eq_inv_mul, mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hlogε_pos.le),
          ENNReal.ofReal_inv_of_pos hlogε_pos]
        refine mul_le_mul' le_rfl (le_trans ?_ hnonlocal_lb)
        rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) htot
    set M := σ * L / (ε * |Real.log ε|)
    set K := 8 * (1 - τ) ^ 2 / |Real.log ε|
    have hM_pos : 0 < M := by positivity
    have hK_pos : 0 < K := div_pos (mul_pos (by norm_num) (sq_pos_of_pos h1τ)) hlogε_pos
    have hlog_ineq : Real.log (M * c / K) ≤ M * c / K - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (mul_pos hM_pos hc_pos) hK_pos)
    have h_key : K * Real.log (M / K) ≤ M * c - K * Real.log c := by
      have hlog_split : Real.log (M * c / K) = Real.log (M / K) + Real.log c := by
        rw [show M * c / K = (M / K) * c by ring,
          Real.log_mul (div_pos hM_pos hK_pos).ne' hc_pos.ne']
      have h1 : K * (Real.log (M / K) + Real.log c) ≤ K * (M * c / K - 1) :=
        mul_le_mul_of_nonneg_left (hlog_split ▸ hlog_ineq) hK_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hK_pos.ne'] at h1
      linarith
    have h_ab_log :
        K * Real.log (a * b) - K * Real.log c ≤ K * Real.log (((1 - a) * (1 - b)) / c) := by
      rw [Real.log_div h1ab_pos.ne' hc_pos.ne']
      have h1 : Real.log (a * b) ≤ Real.log ((1 - a) * (1 - b)) :=
        Real.log_le_log (mul_pos ha_pos hb_pos) h_ab_lt.le
      nlinarith
    have h_MK_log :
        Real.log (M / K) = |Real.log ε| + Real.log L + Real.log (σ / (8 * (1 - τ) ^ 2)) := by
      have h1τ2_pos : 0 < 8 * (1 - τ) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos h1τ)
      have h_eq_ratio : M / K = ε⁻¹ * L * (σ / (8 * (1 - τ) ^ 2)) := by
        dsimp [M, K]
        field_simp [hε₀.ne', hlogε_pos.ne', h1τ2_pos.ne']
      rw [h_eq_ratio, Real.log_mul (mul_pos (inv_pos.mpr hε₀) hL_pos).ne'
          (div_pos hσ h1τ2_pos).ne',
        Real.log_mul (inv_pos.mpr hε₀).ne' hL_pos.ne', Real.log_inv, ← hlogε_abs]
    calc 8 * (1 - τ) ^ 2 / |Real.log ε| *
          (Real.log (a * b) + |Real.log ε| + Real.log L + Real.log (σ / (8 * (1 - τ) ^ 2)))
        = K * Real.log (a * b) + K * Real.log (M / K) := by rw [h_MK_log]; dsimp [K]; ring
      _ ≤ K * Real.log (a * b) + (M * c - K * Real.log c) := add_le_add le_rfl h_key
      _ = M * c + (K * Real.log (a * b) - K * Real.log c) := by ring
      _ ≤ M * c + K * Real.log (((1 - a) * (1 - b)) / c) := add_le_add le_rfl h_ab_log
      _ = σ * c * L / (ε * |Real.log ε|) +
            8 * (1 - τ) ^ 2 / |Real.log ε| * Real.log (((1 - a) * (1 - b)) / c) := by
          dsimp [M, K]; ring

/-- **Alberti–Bouchitté–Seppecher $H^{1/2}$ phase-transition lower bound**: on any bounded open
interval `(l, r)` and transition scale `ε ∈ (0, 1)`, if `W` satisfies `W(x) ≥ σ > 0` for
`||x| - 1| ≥ τ` with `τ ∈ (0, 1 / 8)` and both well preimages `A = {t ∈ (l, r) | u t ≤ τ - 1}`
and `B = {t ∈ (l, r) | 1 - τ ≤ u t}` have positive Lebesgue measure, then setting
`a = |A| / (r - l)` and `b = |B| / (r - l)` gives
$$\bar{F}_\varepsilon(u, (l, r)) \ge \frac{8(1 - \tau)^2}{|\log \varepsilon|}
  \left(\log(ab) + |\log \varepsilon| + \log(r - l) +
    \log\frac{\sigma}{8(1 - \tau)^2}\right).$$ -/
theorem slobodeckijTransitionEnergy_lowerBound {W u : ℝ → ℝ} {τ ε l r σ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hlr : l < r)
    (hσ : 0 < σ) (hW : ∀ x, τ ≤ |(|x| - 1)| → σ ≤ W x)
    (hu : AEMeasurable u (volume.restrict (Ioo l r)))
    (hA_pos : 0 < volume {t ∈ Ioo l r | u t ≤ τ - 1})
    (hB_pos : 0 < volume {t ∈ Ioo l r | 1 - τ ≤ u t}) :
    let L := r - l
    let a := (volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / L
    let b := (volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / L
    ENNReal.ofReal (8 * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (a * b) + |Real.log ε| + Real.log L + Real.log (σ / (8 * (1 - τ) ^ 2)))) ≤
      slobodeckijTransitionEnergy W ε l r u := by
  let u₀ := hu.mk u
  have hae : u =ᵐ[volume.restrict (Ioo l r)] u₀ := hu.ae_eq_mk
  have hae_pt : ∀ᵐ t ∂volume, t ∈ Ioo l r → u t = u₀ t :=
    (ae_restrict_iff' measurableSet_Ioo).mp hae
  have hA_eq : volume {t ∈ Ioo l r | u t ≤ τ - 1} = volume {t ∈ Ioo l r | u₀ t ≤ τ - 1} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [hae_pt] with t ht
    exact and_congr_right fun htI ↦ by rw [ht htI]
  have hB_eq : volume {t ∈ Ioo l r | 1 - τ ≤ u t} = volume {t ∈ Ioo l r | 1 - τ ≤ u₀ t} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [hae_pt] with t ht
    exact and_congr_right fun htI ↦ by rw [ht htI]
  have haux := slobodeckijTransitionEnergy_lowerBound_aux hτ₀ hτ₁ hε₀ hε₁ hlr
    hσ hW hu.measurable_mk (hA_eq ▸ hA_pos) (hB_eq ▸ hB_pos)
  dsimp only at haux ⊢
  rw [hA_eq, hB_eq, slobodeckijTransitionEnergy_congr_ae W ε l r hae]
  exact haux

/-- Kernel-weighted Alberti–Bouchitté–Seppecher $H^{1/2}$ phase-transition lower bound on `(l, r)`
when the kernel `k s t` is bounded below by `α > 0` on `(l, r) × (l, r)`. -/
theorem slobodeckijTransitionEnergyWeighted_lowerBound
    {W u : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {τ ε l r σ α : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hlr : l < r)
    (hσ : 0 < σ) (hW : ∀ x, τ ≤ |(|x| - 1)| → σ ≤ W x)
    (hα : 0 < α) (hk : ∀ s ∈ Ioo l r, ∀ t ∈ Ioo l r, α ≤ k s t)
    (hu : AEMeasurable u (volume.restrict (Ioo l r)))
    (hA_pos : 0 < volume {t ∈ Ioo l r | u t ≤ τ - 1})
    (hB_pos : 0 < volume {t ∈ Ioo l r | 1 - τ ≤ u t}) :
    let L := r - l
    let a := (volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / L
    let b := (volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / L
    ENNReal.ofReal (8 * α * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (a * b) + |Real.log ε| + Real.log L +
          Real.log (σ / (8 * α * (1 - τ) ^ 2)))) ≤
      slobodeckijTransitionEnergyWeighted W k ε l r u := by
  have hbase := slobodeckijTransitionEnergy_lowerBound (W := fun x ↦ W x / α) (σ := σ / α)
    hτ₀ hτ₁ hε₀ hε₁ hlr (div_pos hσ hα)
    (fun x hx ↦ div_le_div_of_nonneg_right (hW x hx) hα.le) hu hA_pos hB_pos
  dsimp only at hbase ⊢
  have hmul : ENNReal.ofReal α *
        ENNReal.ofReal (8 * (1 - τ) ^ 2 / |Real.log ε| *
          (Real.log (((volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / (r - l)) *
              ((volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / (r - l))) +
            |Real.log ε| + Real.log (r - l) + Real.log ((σ / α) / (8 * (1 - τ) ^ 2)))) ≤
      ENNReal.ofReal α * slobodeckijTransitionEnergy (fun x ↦ W x / α) ε l r u :=
    mul_le_mul' le_rfl hbase
  have hlhs : ENNReal.ofReal (8 * α * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (((volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / (r - l)) *
            ((volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / (r - l))) +
          |Real.log ε| + Real.log (r - l) +
          Real.log (σ / (8 * α * (1 - τ) ^ 2)))) =
      ENNReal.ofReal α * ENNReal.ofReal (8 * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (((volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / (r - l)) *
            ((volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / (r - l))) +
          |Real.log ε| + Real.log (r - l) + Real.log ((σ / α) / (8 * (1 - τ) ^ 2)))) := by
    rw [← ENNReal.ofReal_mul hα.le]
    congr 1
    rw [show (σ / α) / (8 * (1 - τ) ^ 2) = σ / (8 * α * (1 - τ) ^ 2) by rw [div_div]; ring]
    ring
  have hrhs : ENNReal.ofReal α * slobodeckijTransitionEnergy (fun x ↦ W x / α) ε l r u ≤
      slobodeckijTransitionEnergyWeighted W k ε l r u := by
    rw [slobodeckijTransitionEnergy_def, slobodeckijTransitionEnergyWeighted_def, mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul' le_rfl (lintegral_mono fun t ↦ ?_)
      rw [← ENNReal.ofReal_mul hα.le, mul_div_cancel₀ _ hα.ne']
    · rw [mul_left_comm, slobodeckijHalfEnergy_def,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine mul_le_mul' le_rfl (lintegral_mono_ae ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hk s hs t ht)) le_rfl
  exact hlhs.trans_le (hmul.trans hrhs)

/-- Kernel-weighted Alberti–Bouchitté–Seppecher $H^{1/2}$ phase-transition lower bound relaxing the
logarithmic upper-weight constant from `α` to `β ≥ α`. -/
theorem slobodeckijTransitionEnergyWeighted_lowerBound_of_le
    {W u : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {τ ε l r σ α β : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1 / 8) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hlr : l < r)
    (hσ : 0 < σ) (hW : ∀ x, τ ≤ |(|x| - 1)| → σ ≤ W x)
    (hα : 0 < α) (hαβ : α ≤ β) (hk : ∀ s ∈ Ioo l r, ∀ t ∈ Ioo l r, α ≤ k s t)
    (hu : AEMeasurable u (volume.restrict (Ioo l r)))
    (hA_pos : 0 < volume {t ∈ Ioo l r | u t ≤ τ - 1})
    (hB_pos : 0 < volume {t ∈ Ioo l r | 1 - τ ≤ u t}) :
    let L := r - l
    let a := (volume {t ∈ Ioo l r | u t ≤ τ - 1}).toReal / L
    let b := (volume {t ∈ Ioo l r | 1 - τ ≤ u t}).toReal / L
    ENNReal.ofReal (8 * α * (1 - τ) ^ 2 / |Real.log ε| *
        (Real.log (a * b) + |Real.log ε| + Real.log L +
          Real.log (σ / (8 * β * (1 - τ) ^ 2)))) ≤
      slobodeckijTransitionEnergyWeighted W k ε l r u := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (slobodeckijTransitionEnergyWeighted_lowerBound hτ₀ hτ₁ hε₀ hε₁ hlr
      hσ hW hα hk hu hA_pos hB_pos)
  have hlogε_pos : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε₀ hε₁).ne
  have h1τ : 0 < 1 - τ := by linarith
  have h1τ2 : 0 < (1 - τ) ^ 2 := sq_pos_of_pos h1τ
  have hβ : 0 < β := hα.trans_le hαβ
  gcongr

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Positive single-step transition witness on `(0, 1)` for `W x = (x ^ 2 - 1) ^ 2` at scale
`ε = Real.exp (-14)`, verifying joint satisfiability of `slobodeckijTransitionEnergy_lowerBound`
and positivity of the transition energy. -/
theorem slobodeckijTransitionEnergy_singleStep_pos_witness :
    let W : ℝ → ℝ := fun x ↦ (x ^ 2 - 1) ^ 2
    let u : ℝ → ℝ := fun t ↦ if t < 1 / 2 then -1 else 1
    (0 < slobodeckijTransitionEnergy W (Real.exp (-14)) 0 1 u) := by
  intro W u
  have hτ₀ : (0 : ℝ) < 1 / 16 := by norm_num
  have hτ₁ : (1 / 16 : ℝ) < 1 / 8 := by norm_num
  have hε₀ : 0 < Real.exp (-14) := Real.exp_pos _
  have hε₁ : Real.exp (-14) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hσ : (0 : ℝ) < 1 / 256 := by norm_num
  have hW : ∀ x, (1 / 16 : ℝ) ≤ |(|x| - 1)| → (1 / 256 : ℝ) ≤ W x := fun x hx ↦ by
    have hsq : (1 / 16 : ℝ) ^ 2 ≤ (|x| - 1) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (by norm_num) hx 2
    calc (1 / 256 : ℝ) = (1 / 16) ^ 2 * 1 ^ 2 := by norm_num
      _ ≤ (|x| - 1) ^ 2 * (|x| + 1) ^ 2 :=
          mul_le_mul hsq (by nlinarith [abs_nonneg x]) (by positivity) (sq_nonneg _)
      _ = (x ^ 2 - 1) ^ 2 := by
          rw [show (|x| - 1) ^ 2 * (|x| + 1) ^ 2 = (|x| ^ 2 - 1) ^ 2 by ring, sq_abs]
  have hu_meas : Measurable u := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hA_eq : {t ∈ Ioo (0 : ℝ) 1 | u t ≤ 1 / 16 - 1} = Ioo (0 : ℝ) (1 / 2) := by
    ext t; simp only [mem_ofPred_eq, mem_Ioo, u]
    split_ifs with h <;> constructor <;> intro ht
    · exact ⟨ht.1.1, h⟩
    · exact ⟨⟨ht.1, ht.2.trans (by norm_num)⟩, by norm_num⟩
    · exfalso; linarith [ht.2]
    · exact absurd ht.2 h
  have hB_eq : {t ∈ Ioo (0 : ℝ) 1 | 1 - (1 / 16 : ℝ) ≤ u t} = Ici (1 / 2) ∩ Ioo 0 1 := by
    ext t; simp only [mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_Ioo, u]
    split_ifs with h <;> constructor <;> intro ht
    · exfalso; linarith [ht.2]
    · exact absurd ht.1 (not_le_of_gt h)
    · exact ⟨not_lt.mp h, ht.1⟩
    · exact ⟨ht.2, by norm_num⟩
  have hA_vol : volume {t ∈ Ioo (0 : ℝ) 1 | u t ≤ 1 / 16 - 1} = ENNReal.ofReal (1 / 2) := by
    rw [hA_eq, Real.volume_Ioo]; norm_num
  have hB_vol : volume {t ∈ Ioo (0 : ℝ) 1 | 1 - (1 / 16 : ℝ) ≤ u t} = ENNReal.ofReal (1 / 2) := by
    have hset : Ici (1 / 2 : ℝ) ∩ Ioo 0 1 = Ico (1 / 2) 1 := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
    rw [hB_eq, hset, Real.volume_Ico]; norm_num
  have hlb := slobodeckijTransitionEnergy_lowerBound hτ₀ hτ₁ hε₀ hε₁ zero_lt_one
    hσ hW hu_meas.aemeasurable (by rw [hA_vol]; positivity) (by rw [hB_vol]; positivity)
  refine lt_of_lt_of_le ?_ hlb
  rw [ENNReal.ofReal_pos, hA_vol, hB_vol, ENNReal.toReal_ofReal (by norm_num)]
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  have habs_log : |Real.log (Real.exp (-14))| = 14 := by
    rw [Real.log_exp]; norm_num
  have hlog_val : Real.log ((1 / 2 / (1 - 0)) * (1 / 2 / (1 - 0))) + |Real.log (Real.exp (-14))| +
      Real.log (1 - 0) + Real.log ((1 / 256) / (8 * (1 - 1 / 16) ^ 2)) > 0 := by
    have h1 : (1 / 2 / (1 - 0 : ℝ)) * (1 / 2 / (1 - 0)) = (2 : ℝ) ^ (-2 : ℤ) := by norm_num
    have h2 : (1 / 256 : ℝ) / (8 * (1 - 1 / 16) ^ 2) ≥ (2 : ℝ) ^ (-11 : ℤ) := by norm_num
    have h3 : Real.log ((1 / 256 : ℝ) / (8 * (1 - 1 / 16) ^ 2)) ≥ -11 * Real.log 2 := by
      calc -11 * Real.log 2 = Real.log ((2 : ℝ) ^ (-11 : ℤ)) := by
            rw [Real.log_zpow]; norm_num
        _ ≤ Real.log ((1 / 256 : ℝ) / (8 * (1 - 1 / 16) ^ 2)) :=
            Real.log_le_log (by positivity) h2
    have h4 : Real.log ((1 / 2 / (1 - 0 : ℝ)) * (1 / 2 / (1 - 0))) = -2 * Real.log 2 := by
      rw [h1, Real.log_zpow]; norm_num
    rw [habs_log, h4, sub_zero, Real.log_one, add_zero]
    linarith
  rw [habs_log] at hlog_val ⊢
  exact mul_pos (by norm_num) hlog_val

/-- Zero-energy sharpness witness on `(0, 1)`: the constant function `u ≡ 1` vanishes under
`slobodeckijTransitionEnergy`, confirming necessity of positive measure on both well preimages. -/
theorem slobodeckijTransitionEnergy_const_one_zero {ε : ℝ} :
    slobodeckijTransitionEnergy (fun x ↦ (x ^ 2 - 1) ^ 2) ε 0 1 (fun _ ↦ 1) = 0 := by
  simp [slobodeckijTransitionEnergy_def, slobodeckijHalfEnergy_const]

end PhaseTransitionLowerBound

end MeasureTheory

end
