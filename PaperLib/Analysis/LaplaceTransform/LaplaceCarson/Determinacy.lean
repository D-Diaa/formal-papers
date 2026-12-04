module

public import PaperLib.Analysis.LaplaceTransform.LaplaceCarson.Basic
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Analysis.LaplaceTransform.LaplaceCarson.Identities
import PaperLib.Analysis.LaplaceTransform.MuntzUniqueness
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Multivariate Müntz Determinacy for Laplace–Stieltjes Transforms

This module extends one-dimensional Müntz–Szász Laplace uniqueness to bounded coordinatewise
right-continuous functions on $(0, \infty)^n$ and deduces multivariate Müntz determinacy for
finite Borel measures concentrated on $[0, \infty)^n$, together with one-dimensional, bivariate,
and shifted-integer-lattice specializations, an explicit exponential-distribution witness, and a
lacunary probability-measure sharpness counterexample.

## Main declarations

- `MeasureTheory.ae_eq_zero_of_laplacePi_eq_zero_of_rightContinuous`: almost-everywhere vanishing
  on $(0, \infty)^n$ for bounded measurable coordinatewise right-continuous functions whose
  multivariate Laplace transform vanishes on a product grid of Müntz sequences.
- `MeasureTheory.eq_of_forall_laplaceStieltjesPi_eq_of_strictMono`: multivariate Müntz determinacy
  for finite measures on $\mathbb{R}^n$ concentrated on $[0, \infty)^n$.
- `ProbabilityTheory.eq_of_forall_laplaceStieltjes_eq_of_strictMono`: unilateral Müntz
  determinacy for finite measures on $\mathbb{R}$ concentrated on $[0, \infty)$.
- `MeasureTheory.eq_of_forall_laplaceStieltjesBiv_eq_of_strictMono`: bivariate Müntz determinacy
  for finite measures on $\mathbb{R} \times \mathbb{R}$ concentrated on $[0, \infty)^2$.
- `MeasureTheory.eq_of_forall_laplaceStieltjesPi_nat_eq`: multivariate determinacy on
  $[0, \infty)^n$ along the shifted integer lattice $k \mapsto (k_i + 1)_{i}$.
- `ProbabilityTheory.laplaceStieltjes_expMeasure_witness`: unit-rate exponential distribution
  witness for the unilateral Laplace–Stieltjes transform, Laplace–Carson identity, and
  determinacy.
- `ProbabilityTheory.exists_probMeasure_laplaceStieltjes_eq_of_summable_inv`: sharpness
  counterexample constructing two distinct probability measures supported on $(0, \infty)$ whose
  transforms coincide along $s_j = 2^{j + 2} - 2$.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Real Set Topology
open scoped ENNReal Finset BigOperators

namespace MeasureTheory

/-! ### Multivariate Müntz Determinacy -/

private lemma eqOn_zero_of_laplacePi_eq_zero_of_rightContinuous :
    ∀ (n : ℕ) {F : (Fin n → ℝ) → ℝ}, Measurable F →
      ∀ {C : ℝ}, (∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)), |F x| ≤ C) →
      (∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)), ∀ i : Fin n,
        ContinuousWithinAt (fun t ↦ F (Function.update x i t)) (Set.Ici (x i)) (x i)) →
      ∀ {m : Fin n → ℕ → ℝ}, (∀ i, StrictMono (m i)) → (∀ i, 0 < m i 0) →
      (∀ i, ¬ Summable (fun j ↦ 1 / m i j)) →
      (∀ k : Fin n → ℕ,
        ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
          F x * Real.exp (-(∑ i : Fin n, m i (k i) * x i)) = 0) →
      Set.EqOn F 0 (Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)))
  | 0, F, _, _, _, _, m, _, _, _, hlap => by
    intro x _
    change F x = 0
    have h0 := hlap (fun i ↦ Fin.elim0 i)
    have hconst :
        (fun y : Fin 0 → ℝ ↦ F y * Real.exp (-(∑ i : Fin 0, m i (Fin.elim0 i) * y i))) =
          fun _ ↦ F x := by
      ext y
      simp [Subsingleton.elim y x]
    have hP : Set.univ.pi (fun _ : Fin 0 ↦ Set.Ioi (0 : ℝ)) = Set.univ := by ext y; simp
    rw [hP, setIntegral_univ, hconst, integral_const, smul_eq_mul, measureReal_def,
      volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one, one_mul] at h0
    exact h0
  | n + 1, F, hF_meas, C, hF_bd, hF_rc, m, hm_mono, hm_pos, hm_div, hlap => by
    let Pn : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
    let Pns : Set (Fin (n + 1) → ℝ) := Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ))
    let Vn : Measure (Fin n → ℝ) := volume.restrict Pn
    let Vns : Measure (Fin (n + 1) → ℝ) := volume.restrict Pns
    have hVn_pi : Vn = Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ))) := by
      change (volume : Measure (Fin n → ℝ)).restrict Pn = _
      rw [volume_pi]
      exact Measure.restrict_pi_pi (fun _ : Fin n ↦ volume) (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
    have hVns_pi :
        Vns = Measure.pi (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Ioi (0 : ℝ))) := by
      change (volume : Measure (Fin (n + 1) → ℝ)).restrict Pns = _
      rw [volume_pi]
      exact Measure.restrict_pi_pi (fun _ : Fin (n + 1) ↦ volume)
        (fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ))
    have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)
        Vns ((volume.restrict (Set.Ioi (0 : ℝ))).prod Vn) := by
      rw [hVns_pi, hVn_pi]
      exact measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ volume.restrict (Set.Ioi (0 : ℝ))) 0
    have hslice_int (k' : Fin n → ℕ) (k₀ : ℕ) :
        Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          F (Fin.cons p.1 p.2) *
            Real.exp (-(m 0 k₀ * p.1 + ∑ j : Fin n, m j.succ (k' j) * p.2 j)))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod Vn) := by
      have hm_cons :
          Measurable fun p : ℝ × (Fin n → ℝ) ↦ (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
        rw [measurable_pi_iff]
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using measurable_fst
        · simpa [Function.comp_def] using (measurable_pi_apply j).comp measurable_snd
      have hm_full : Measurable fun p : ℝ × (Fin n → ℝ) ↦
          F (Fin.cons p.1 p.2) *
            Real.exp (-(m 0 k₀ * p.1 + ∑ j : Fin n, m j.succ (k' j) * p.2 j)) :=
        (hF_meas.comp hm_cons).mul (by fun_prop)
      have hexp_1d : Integrable (fun t : ℝ ↦ Real.exp (-(m 0 k₀ * t)))
          (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (exp_neg_integrableOn_Ioi 0
          ((hm_pos 0).trans_le ((hm_mono 0).monotone (Nat.zero_le k₀)))).congr_fun
          (g := fun t ↦ Real.exp (-(m 0 k₀ * t)))
          (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
      have hexp_nd : Integrable (fun y : Fin n → ℝ ↦
          Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j))) Vn := by
        rw [hVn_pi]
        have hprod : (fun y : Fin n → ℝ ↦ Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j))) =
            fun y ↦ ∏ j : Fin n, Real.exp (-(m j.succ (k' j) * y j)) := by
          ext y
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
        rw [hprod]
        exact Integrable.fin_nat_prod (μ := fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ)))
          fun j ↦ (exp_neg_integrableOn_Ioi 0
            ((hm_pos j.succ).trans_le ((hm_mono j.succ).monotone (Nat.zero_le (k' j))))).congr_fun
              (g := fun t ↦ Real.exp (-(m j.succ (k' j) * t)))
              (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
      have hdom : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          max C 0 * (Real.exp (-(m 0 k₀ * p.1)) *
            Real.exp (-(∑ j : Fin n, m j.succ (k' j) * p.2 j))))
          ((volume.restrict (Set.Ioi (0 : ℝ))).prod Vn) :=
        (hexp_1d.mul_prod hexp_nd).const_mul (max C 0)
      refine hdom.mono' hm_full.aestronglyMeasurable ?_
      have hprod_ae : ∀ᵐ p ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod Vn),
          p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2 ∈ Pn :=
        (Measure.ae_prod_iff_ae_ae
          (measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi))).mpr (by
            refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
            exact (ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)).mono
              fun y hy ↦ ⟨ht, hy⟩)
      filter_upwards [hprod_ae] with p ⟨hp1, hp2⟩
      have hmem : Fin.cons p.1 p.2 ∈ Pns := fun i _ ↦
        Fin.cases hp1 (fun j ↦ hp2 j (Set.mem_univ j)) i
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← Real.exp_add, neg_add]
      exact mul_le_mul_of_nonneg_right ((hF_bd _ hmem).trans (le_max_left C 0))
        (Real.exp_pos _).le
    have hg_zero (k' : Fin n → ℕ) (t₀ : ℝ) (ht₀ : 0 < t₀) :
        ∫ y in Pn, F (Fin.cons t₀ y) * Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j)) = 0 := by
      let g : ℝ → ℝ := fun t ↦
        ∫ y in Pn, F (Fin.cons t y) * Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j))
      have hg_int (k₀ : ℕ) :
          IntegrableOn (fun t ↦ g t * Real.exp (-(m 0 k₀ * t))) (Set.Ioi 0) := by
        have hint := (hslice_int k' k₀).integral_prod_left
        refine hint.congr (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [g]
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      have hg_lap (k₀ : ℕ) :
          ∫ t in Set.Ioi (0 : ℝ), g t * Real.exp (-(m 0 k₀ * t)) = 0 := by
        have heq : (∫ t in Set.Ioi (0 : ℝ), g t * Real.exp (-(m 0 k₀ * t))) =
            ∫ p : ℝ × (Fin n → ℝ), F (Fin.cons p.1 p.2) *
              Real.exp (-(m 0 k₀ * p.1 + ∑ j : Fin n, m j.succ (k' j) * p.2 j))
              ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod Vn) := by
          rw [integral_prod _ (hslice_int k' k₀)]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          dsimp only [g]
          rw [← integral_mul_const]
          refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
            fun y _ ↦ ?_
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [heq]
        let k : Fin (n + 1) → ℕ := Fin.cons k₀ k'
        have hcomp := hmp.symm.integral_comp' (fun x : Fin (n + 1) → ℝ ↦
          F x * Real.exp (-(∑ i : Fin (n + 1), m i (k i) * x i)))
        have hsimp : (fun p : ℝ × (Fin n → ℝ) ↦
            F ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p) *
              Real.exp (-(∑ i : Fin (n + 1), m i (k i) *
                (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p i))) =
            fun p : ℝ × (Fin n → ℝ) ↦ F (Fin.cons p.1 p.2) *
              Real.exp (-(m 0 k₀ * p.1 + ∑ j : Fin n, m j.succ (k' j) * p.2 j)) := by
          ext p
          simp only [k, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
            Fin.insertNth_zero, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, cast_eq]
        rw [← hsimp, hcomp]
        exact hlap k
      have hg_ae := ae_eq_zero_of_laplace_eq_zero_of_strictMono_not_summable_inv
        (hm_mono 0) (hm_pos 0) (hm_div 0) hg_int hg_lap
      have hg_rc (t₁ : ℝ) (ht₁ : 0 < t₁) : ContinuousWithinAt g (Set.Ici t₁) t₁ := by
        have hdom_meas (t : ℝ) : AEStronglyMeasurable (fun y : Fin n → ℝ ↦
            F (Fin.cons t y) * Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j))) Vn := by
          have hm_cons : Measurable fun y : Fin n → ℝ ↦ (Fin.cons t y : Fin (n + 1) → ℝ) := by
            rw [measurable_pi_iff]
            intro i
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp
            · simpa using measurable_pi_apply j
          exact ((hF_meas.comp hm_cons).mul (by fun_prop)).aestronglyMeasurable
        have hexp0 : Integrable (fun y : Fin n → ℝ ↦
            Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j))) Vn := by
          rw [hVn_pi]
          have hprod : (fun y : Fin n → ℝ ↦ Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j))) =
              fun y ↦ ∏ j : Fin n, Real.exp (-(m j.succ (k' j) * y j)) := by
            ext y
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
          rw [hprod]
          exact Integrable.fin_nat_prod (μ := fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ)))
            fun j ↦ (exp_neg_integrableOn_Ioi 0 ((hm_pos j.succ).trans_le
              ((hm_mono j.succ).monotone (Nat.zero_le (k' j))))).congr_fun
                (g := fun u ↦ Real.exp (-(m j.succ (k' j) * u)))
                (fun u _ ↦ by simp [neg_mul]) measurableSet_Ioi
        have hexp_nd : Integrable (fun y : Fin n → ℝ ↦
            max C 0 * Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j))) Vn :=
          hexp0.const_mul (max C 0)
        have hbd_ev : ∀ᶠ t in 𝓝[≥] t₁, ∀ᵐ y ∂Vn,
            ‖F (Fin.cons t y) * Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j))‖ ≤
              max C 0 * Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j)) := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : t₁ ≤ t)
          filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
            with y hy
          have hmem : Fin.cons t y ∈ Pns := fun i _ ↦
            Fin.cases (ht₁.trans_le ht) (fun j ↦ hy j (Set.mem_univ j)) i
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right ((hF_bd _ hmem).trans (le_max_left C 0))
            (Real.exp_pos _).le
        have hlim_ev : ∀ᵐ y ∂Vn, Tendsto (fun t ↦
            F (Fin.cons t y) * Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j)))
            (𝓝[≥] t₁) (𝓝 (F (Fin.cons t₁ y) *
              Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j)))) := by
          filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
            with y hy
          have hmem : Fin.cons t₁ y ∈ Pns := fun i _ ↦
            Fin.cases ht₁ (fun j ↦ hy j (Set.mem_univ j)) i
          have hrc := hF_rc (Fin.cons t₁ y) hmem 0
          have hupd :
              (fun t ↦ F (Function.update (Fin.cons t₁ y) 0 t)) =
                fun t ↦ F (Fin.cons t y) := by
            ext t
            congr 1
            ext i
            exact Fin.cases (by simp) (fun j ↦ by simp) i
          rw [hupd, Fin.cons_zero] at hrc
          exact hrc.tendsto.mul tendsto_const_nhds
        exact tendsto_integral_filter_of_dominated_convergence
          (fun y ↦ max C 0 * Real.exp (-(∑ j : Fin n, m j.succ (k' j) * y j)))
          (Filter.Eventually.of_forall hdom_meas) hbd_ev hexp_nd hlim_ev
      by_contra hne
      have hpos_err : 0 < |g t₀| / 2 := half_pos (abs_pos.mpr hne)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hg_rc t₀ ht₀) (|g t₀| / 2)
        hpos_err
      have hsub : Set.Ico t₀ (t₀ + δ) ⊆ Set.Ioi (0 : ℝ) ∩ {t : ℝ | g t ≠ 0} := by
        intro t ⟨ht0_le, ht_lt⟩
        refine ⟨ht₀.trans_le ht0_le, ?_⟩
        have hdist : dist t t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht0_le)]
          linarith
        have hgt := hδ ht0_le hdist
        rw [Real.dist_eq] at hgt
        intro hg0
        rw [hg0, zero_sub, abs_neg] at hgt
        linarith
      have hnull : volume (Set.Ico t₀ (t₀ + δ)) = 0 := by
        refine measure_mono_null hsub ?_
        have hcompl : (volume.restrict (Set.Ioi (0 : ℝ))) {t : ℝ | g t ≠ 0} = 0 :=
          ae_iff.mp hg_ae
        rwa [Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet,
          Set.inter_comm] at hcompl
      rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hnull
      linarith
    intro x hx
    have hx0 : 0 < x 0 := hx 0 (Set.mem_univ 0)
    have hxtail : (fun j : Fin n ↦ x j.succ) ∈ Pn := fun j _ ↦ hx j.succ (Set.mem_univ _)
    let F' : (Fin n → ℝ) → ℝ := fun y ↦ F (Fin.cons (x 0) y)
    have hF'_meas : Measurable F' :=
      hF_meas.comp (measurable_pi_iff.mpr fun i ↦
        Fin.cases (by simp) (fun j ↦ by simpa using measurable_pi_apply j) i)
    have hF'_bd : ∀ y ∈ Pn, |F' y| ≤ C := fun y hy ↦ by
      refine hF_bd (Fin.cons (x 0) y) fun i _ ↦ ?_
      exact Fin.cases hx0 (fun j ↦ hy j (Set.mem_univ j)) i
    have hF'_rc : ∀ y ∈ Pn, ∀ j : Fin n,
        ContinuousWithinAt (fun t ↦ F' (Function.update y j t)) (Set.Ici (y j)) (y j) := by
      intro y hy j
      have hmem : Fin.cons (x 0) y ∈ Pns := fun i _ ↦
        Fin.cases hx0 (fun l ↦ hy l (Set.mem_univ l)) i
      have hrc := hF_rc (Fin.cons (x 0) y) hmem j.succ
      have hupd : (fun t ↦ F (Function.update (Fin.cons (x 0) y) j.succ t)) =
          fun t ↦ F' (Function.update y j t) := by
        ext t
        dsimp only [F']
        congr 1
        ext i
        refine Fin.cases ?_ (fun l ↦ ?_) i
        · simp [(Fin.succ_ne_zero j).symm]
        · by_cases hl : l = j
          · subst hl
            simp
          · simp [hl]
      rw [hupd, Fin.cons_succ] at hrc
      exact hrc
    have ih := eqOn_zero_of_laplacePi_eq_zero_of_rightContinuous n hF'_meas hF'_bd hF'_rc
      (fun j ↦ hm_mono j.succ) (fun j ↦ hm_pos j.succ) (fun j ↦ hm_div j.succ)
      (fun k' ↦ hg_zero k' (x 0) hx0)
    have h0 := ih hxtail
    have hx_eq : Fin.cons (x 0) (fun j : Fin n ↦ x j.succ) = x := Fin.cons_self_tail x
    dsimp only [F'] at h0
    rwa [hx_eq] at h0

/-- **Multivariate Müntz uniqueness for bounded coordinatewise right-continuous functions**:
if `F : (Fin n → ℝ) → ℝ` is measurable, bounded and coordinatewise right-continuous on
`(0, ∞)^n`, and its multivariate Laplace transform vanishes at every lattice point
`fun i ↦ m i (k i)` where each `m i` is strictly increasing, positive, and has divergent
reciprocals, then `F = 0` almost everywhere on `(0, ∞)^n`. -/
theorem ae_eq_zero_of_laplacePi_eq_zero_of_rightContinuous {n : ℕ}
    {F : (Fin n → ℝ) → ℝ} (hF_meas : Measurable F)
    {C : ℝ} (hF_bd : ∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)), |F x| ≤ C)
    (hF_rc : ∀ x ∈ Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)), ∀ i : Fin n,
      ContinuousWithinAt (fun t ↦ F (Function.update x i t)) (Set.Ici (x i)) (x i))
    {m : Fin n → ℕ → ℝ}
    (hm_mono : ∀ i, StrictMono (m i)) (hm_pos : ∀ i, 0 < m i 0)
    (hm_div : ∀ i, ¬ Summable (fun j ↦ 1 / m i j))
    (hlap : ∀ k : Fin n → ℕ,
      ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
        F x * Real.exp (-(∑ i : Fin n, m i (k i) * x i)) = 0) :
    F =ᵐ[volume.restrict (Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)))] 0 :=
  ae_restrict_of_forall_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
    (eqOn_zero_of_laplacePi_eq_zero_of_rightContinuous n hF_meas hF_bd hF_rc hm_mono hm_pos
      hm_div hlap)

/-- **Multivariate Müntz determinacy on `[0, ∞)^n`**: two finite measures on `Fin n → ℝ`
concentrated on `[0, ∞)^n` whose multivariate Laplace–Stieltjes transforms agree at all
grid points `fun i ↦ m i (k i)` (for strictly increasing positive Müntz sequences `m i` with
`∑ j, 1 / m i j = ∞`) are equal. -/
theorem eq_of_forall_laplaceStieltjesPi_eq_of_strictMono {n : ℕ}
    {H₁ H₂ : Measure (Fin n → ℝ)} [IsFiniteMeasure H₁] [IsFiniteMeasure H₂]
    (hH₁ : ∀ᵐ x ∂H₁, ∀ i, 0 ≤ x i) (hH₂ : ∀ᵐ x ∂H₂, ∀ i, 0 ≤ x i)
    {m : Fin n → ℕ → ℝ} (hm_mono : ∀ i, StrictMono (m i)) (hm_pos : ∀ i, 0 < m i 0)
    (hm_div : ∀ i, ¬ Summable (fun j ↦ 1 / m i j))
    (heq : ∀ k : Fin n → ℕ,
      laplaceStieltjesPi H₁ (fun i ↦ m i (k i)) = laplaceStieltjesPi H₂ (fun i ↦ m i (k i))) :
    H₁ = H₂ := by
  let P : Set (Fin n → ℝ) := Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ))
  let F : (Fin n → ℝ) → ℝ := fun x ↦ H₁.real (Set.Iic x) - H₂.real (Set.Iic x)
  have hF_meas : Measurable F :=
    (measurable_measureReal_Iic_pi H₁).sub (measurable_measureReal_Iic_pi H₂)
  have hF_bd : ∀ x ∈ P, |F x| ≤ H₁.real Set.univ + H₂.real Set.univ := fun x _ ↦ by
    dsimp only [F]
    calc |H₁.real (Set.Iic x) - H₂.real (Set.Iic x)|
        ≤ |H₁.real (Set.Iic x)| + |H₂.real (Set.Iic x)| := abs_sub _ _
      _ = H₁.real (Set.Iic x) + H₂.real (Set.Iic x) := by
          rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
      _ ≤ H₁.real Set.univ + H₂.real Set.univ :=
          add_le_add (measureReal_mono (Set.subset_univ _))
            (measureReal_mono (Set.subset_univ _))
  have hF_rc : ∀ x ∈ P, ∀ i : Fin n,
      ContinuousWithinAt (fun t ↦ F (Function.update x i t)) (Set.Ici (x i)) (x i) :=
    fun x _ i ↦ (continuousWithinAt_measureReal_Iic_update H₁ x i).sub
      (continuousWithinAt_measureReal_Iic_update H₂ x i)
  have hlap : ∀ k : Fin n → ℕ,
      ∫ x in P, F x * Real.exp (-(∑ i : Fin n, m i (k i) * x i)) = 0 := by
    intro k
    have hs : ∀ i, 0 < m i (k i) := fun i ↦
      (hm_pos i).trans_le ((hm_mono i).monotone (Nat.zero_le (k i)))
    have h1 := laplaceStieltjesPi_eq_mul_laplace hH₁ hs
    have h2 := laplaceStieltjesPi_eq_mul_laplace hH₂ hs
    have hprod_pos : 0 < ∏ i : Fin n, m i (k i) := Finset.prod_pos fun i _ ↦ hs i
    have hint_eq : (∫ x in P, H₁.real (Set.Iic x) * Real.exp (-(∑ i, m i (k i) * x i))) =
        ∫ x in P, H₂.real (Set.Iic x) * Real.exp (-(∑ i, m i (k i) * x i)) := by
      apply mul_left_cancel₀ hprod_pos.ne'
      rw [← h1, ← h2, heq k]
    have heq_sub : (fun x ↦ F x * Real.exp (-(∑ i, m i (k i) * x i))) =
        fun x ↦ H₁.real (Set.Iic x) * Real.exp (-(∑ i, m i (k i) * x i)) -
          H₂.real (Set.Iic x) * Real.exp (-(∑ i, m i (k i) * x i)) := by
      ext x
      dsimp only [F]
      ring
    rw [heq_sub, integral_sub (integrableOn_measureReal_Iic_pi_mul_exp H₁ hs)
      (integrableOn_measureReal_Iic_pi_mul_exp H₂ hs), hint_eq, sub_self]
  have h_pos : Set.EqOn F 0 P :=
    eqOn_zero_of_laplacePi_eq_zero_of_rightContinuous n hF_meas hF_bd hF_rc hm_mono hm_pos
      hm_div hlap
  have h_all : ∀ x : Fin n → ℝ, H₁.real (Set.Iic x) = H₂.real (Set.Iic x) := by
    intro x
    by_cases hx : ∀ i, 0 ≤ x i
    · let u : ℕ → Fin n → ℝ := fun k i ↦ x i + 1 / ((k : ℝ) + 1)
      have hu_mem (k : ℕ) : u k ∈ P := fun i _ ↦
        Set.mem_Ioi.mpr (add_pos_of_nonneg_of_pos (hx i) (by positivity))
      have hu_eq (k : ℕ) : H₁.real (Set.Iic (u k)) = H₂.real (Set.Iic (u k)) :=
        sub_eq_zero.mp (h_pos (hu_mem k))
      have h_anti : Antitone (fun k : ℕ ↦ Set.Iic (u k)) := fun a b hab ↦
        Set.Iic_subset_Iic.mpr fun i ↦ by
          dsimp only [u]
          gcongr
      have h_inter : (⋂ k : ℕ, Set.Iic (u k)) = Set.Iic x := by
        ext y
        simp only [Set.mem_iInter, Set.mem_Iic]
        refine ⟨fun h i ↦ ?_, fun h k i ↦ (h i).trans (by
          dsimp only [u]
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])⟩
        have ht : Tendsto (fun k : ℕ ↦ x i + 1 / ((k : ℝ) + 1)) atTop (𝓝 (x i + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at ht
        exact ge_of_tendsto ht (Filter.Eventually.of_forall fun k ↦ h k i)
      have ht1 : Tendsto (fun k : ℕ ↦ H₁.real (Set.Iic (u k))) atTop
          (𝓝 (H₁.real (Set.Iic x))) := by
        have hm : Tendsto (fun k : ℕ ↦ H₁ (Set.Iic (u k))) atTop (𝓝 (H₁ (Set.Iic x))) := by
          rw [← h_inter]
          exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
            h_anti ⟨0, measure_ne_top H₁ _⟩
        exact (ENNReal.tendsto_toReal (measure_ne_top H₁ _)).comp hm
      have ht2 : Tendsto (fun k : ℕ ↦ H₂.real (Set.Iic (u k))) atTop
          (𝓝 (H₂.real (Set.Iic x))) := by
        have hm : Tendsto (fun k : ℕ ↦ H₂ (Set.Iic (u k))) atTop (𝓝 (H₂ (Set.Iic x))) := by
          rw [← h_inter]
          exact tendsto_measure_iInter_atTop (fun _ ↦ measurableSet_Iic.nullMeasurableSet)
            h_anti ⟨0, measure_ne_top H₂ _⟩
        exact (ENNReal.tendsto_toReal (measure_ne_top H₂ _)).comp hm
      have hfun :
          (fun k : ℕ ↦ H₁.real (Set.Iic (u k))) = fun k : ℕ ↦ H₂.real (Set.Iic (u k)) :=
        funext hu_eq
      rw [hfun] at ht1
      exact tendsto_nhds_unique ht1 ht2
    · push Not at hx
      rcases hx with ⟨i₀, hi₀⟩
      have hzero (H : Measure (Fin n → ℝ)) (hH : ∀ᵐ y ∂H, ∀ i, 0 ≤ y i) :
          H.real (Set.Iic x) = 0 := by
        have hsub : Set.Iic x ⊆ {y : Fin n → ℝ | ¬ ∀ i, 0 ≤ y i} :=
          fun y hy h_all_nn ↦ not_le.mpr hi₀ ((h_all_nn i₀).trans (Set.mem_Iic.mp hy i₀))
        have hnull : H (Set.Iic x) = 0 := measure_mono_null hsub (ae_iff.mp hH)
        simp [measureReal_def, hnull]
      rw [hzero H₁ hH₁, hzero H₂ hH₂]
  exact eq_of_forall_measureReal_Iic_eq_of_isFiniteMeasure h_all

end MeasureTheory

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-- **1D Müntz determinacy on `[0, ∞)`**: two finite measures on `ℝ` concentrated on `[0, ∞)`
whose Laplace–Stieltjes transforms agree along a strictly increasing positive Müntz sequence
`m` with `∑ j, 1 / m j = ∞` are equal. -/
theorem eq_of_forall_laplaceStieltjes_eq_of_strictMono
    {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hμ₁ : ∀ᵐ x ∂μ₁, 0 ≤ x) (hμ₂ : ∀ᵐ x ∂μ₂, 0 ≤ x)
    {m : ℕ → ℝ} (hm_mono : StrictMono m) (hm_pos : 0 < m 0)
    (hm_div : ¬ Summable (fun j ↦ 1 / m j))
    (heq : ∀ j : ℕ, laplaceStieltjes μ₁ (m j) = laplaceStieltjes μ₂ (m j)) :
    μ₁ = μ₂ := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have h1 : ∀ᵐ q ∂(μ₁.map e.symm), ∀ i : Fin 1, 0 ≤ q i := by
    have hmem : ∀ᵐ q ∂(μ₁.map e.symm), q ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)) :=
      (ae_map_iff e.symm.measurable.aemeasurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mpr
        (hμ₁.mono fun x hx i _ ↦ by simpa [e] using hx)
    exact hmem.mono fun q hq i ↦ hq i (Set.mem_univ i)
  have h2 : ∀ᵐ q ∂(μ₂.map e.symm), ∀ i : Fin 1, 0 ≤ q i := by
    have hmem : ∀ᵐ q ∂(μ₂.map e.symm), q ∈ Set.univ.pi (fun _ : Fin 1 ↦ Set.Ici (0 : ℝ)) :=
      (ae_map_iff e.symm.measurable.aemeasurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mpr
        (hμ₂.mono fun x hx i _ ↦ by simpa [e] using hx)
    exact hmem.mono fun q hq i ↦ hq i (Set.mem_univ i)
  have hmap : μ₁.map e.symm = μ₂.map e.symm := by
    refine eq_of_forall_laplaceStieltjesPi_eq_of_strictMono h1 h2 (m := fun _ ↦ m)
      (fun _ ↦ hm_mono) (fun _ ↦ hm_pos) (fun _ ↦ hm_div) fun k ↦ ?_
    have hL (μ : Measure ℝ) (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
        (hμ_map : ∀ᵐ q ∂(μ.map e.symm), ∀ i : Fin 1, 0 ≤ q i) :
        laplaceStieltjesPi (μ.map e.symm) (fun i ↦ m (k i)) = laplaceStieltjes μ (m (k 0)) := by
      rw [laplaceStieltjesPi_eq_integral hμ_map, laplaceStieltjes_eq_integral hμ,
        integral_map e.symm.measurable.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
      simp [e]
    rw [hL μ₁ hμ₁ h1, hL μ₂ hμ₂ h2, heq (k 0)]
  exact e.symm.measurableEmbedding.map_injective hmap

end ProbabilityTheory

namespace MeasureTheory

/-- **2D Müntz determinacy on `[0, ∞)^2`**: two finite measures on `ℝ × ℝ` concentrated on
`[0, ∞)^2` whose bivariate Laplace–Stieltjes transforms agree at `(m j, n k)` for strictly
increasing positive Müntz sequences `m, n` with divergent reciprocals are equal. -/
theorem eq_of_forall_laplaceStieltjesBiv_eq_of_strictMono
    {H₁ H₂ : Measure (ℝ × ℝ)} [IsFiniteMeasure H₁] [IsFiniteMeasure H₂]
    (hH₁ : ∀ᵐ p ∂H₁, 0 ≤ p.1 ∧ 0 ≤ p.2) (hH₂ : ∀ᵐ p ∂H₂, 0 ≤ p.1 ∧ 0 ≤ p.2)
    {m n : ℕ → ℝ} (hm_mono : StrictMono m) (hm_pos : 0 < m 0)
    (hm_div : ¬ Summable (fun j ↦ 1 / m j))
    (hn_mono : StrictMono n) (hn_pos : 0 < n 0)
    (hn_div : ¬ Summable (fun j ↦ 1 / n j))
    (heq : ∀ j k : ℕ, laplaceStieltjesBiv H₁ (m j) (n k) = laplaceStieltjesBiv H₂ (m j) (n k)) :
    H₁ = H₂ := by
  let e : (Fin 2 → ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.finTwoArrow
  have h1 : ∀ᵐ q ∂(H₁.map e.symm), ∀ i : Fin 2, 0 ≤ q i := by
    have hmem : ∀ᵐ q ∂(H₁.map e.symm), q ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) :=
      (ae_map_iff e.symm.measurable.aemeasurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mpr
        (hH₁.mono fun p hp i _ ↦ by fin_cases i <;> simp [e, hp.1, hp.2])
    exact hmem.mono fun q hq i ↦ hq i (Set.mem_univ i)
  have h2 : ∀ᵐ q ∂(H₂.map e.symm), ∀ i : Fin 2, 0 ≤ q i := by
    have hmem : ∀ᵐ q ∂(H₂.map e.symm), q ∈ Set.univ.pi (fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) :=
      (ae_map_iff e.symm.measurable.aemeasurable
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici)).mpr
        (hH₂.mono fun p hp i _ ↦ by fin_cases i <;> simp [e, hp.1, hp.2])
    exact hmem.mono fun q hq i ↦ hq i (Set.mem_univ i)
  have hmap : H₁.map e.symm = H₂.map e.symm := by
    refine eq_of_forall_laplaceStieltjesPi_eq_of_strictMono h1 h2 (m := ![m, n])
      (Fin.forall_fin_two.mpr ⟨hm_mono, hn_mono⟩) (Fin.forall_fin_two.mpr ⟨hm_pos, hn_pos⟩)
      (Fin.forall_fin_two.mpr ⟨hm_div, hn_div⟩) fun k ↦ ?_
    have hL (H : Measure (ℝ × ℝ)) (hH : ∀ᵐ p ∂H, 0 ≤ p.1 ∧ 0 ≤ p.2)
        (hH_map : ∀ᵐ q ∂(H.map e.symm), ∀ i : Fin 2, 0 ≤ q i) :
        laplaceStieltjesPi (H.map e.symm) (fun i ↦ ![m, n] i (k i)) =
          laplaceStieltjesBiv H (m (k 0)) (n (k 1)) := by
      rw [laplaceStieltjesPi_eq_integral hH_map, laplaceStieltjesBiv_eq_integral hH,
        integral_map e.symm.measurable.aemeasurable
          (Continuous.aestronglyMeasurable (by fun_prop))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp [e, Fin.sum_univ_two]
    rw [hL H₁ hH₁ h1, hL H₂ hH₂ h2, heq (k 0) (k 1)]
  exact e.symm.measurableEmbedding.map_injective hmap

/-- **Multivariate lattice determinacy on `[0, ∞)^n`**: two finite measures on `Fin n → ℝ`
concentrated on `[0, ∞)^n` whose multivariate Laplace–Stieltjes transforms agree at all shifted
integer grid points `fun i ↦ (k i : ℝ) + 1` are equal. -/
theorem eq_of_forall_laplaceStieltjesPi_nat_eq {n : ℕ}
    {H₁ H₂ : Measure (Fin n → ℝ)} [IsFiniteMeasure H₁] [IsFiniteMeasure H₂]
    (hH₁ : ∀ᵐ x ∂H₁, ∀ i, 0 ≤ x i) (hH₂ : ∀ᵐ x ∂H₂, ∀ i, 0 ≤ x i)
    (heq : ∀ k : Fin n → ℕ,
      laplaceStieltjesPi H₁ (fun i ↦ (k i : ℝ) + 1) =
        laplaceStieltjesPi H₂ (fun i ↦ (k i : ℝ) + 1)) :
    H₁ = H₂ := by
  have hm_div : ¬ Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) := by
    have h := (summable_nat_add_iff 1 (f := fun j : ℕ ↦ 1 / (j : ℝ))).not.mpr
      Real.not_summable_one_div_natCast
    simpa [Nat.cast_add, Nat.cast_one] using h
  exact eq_of_forall_laplaceStieltjesPi_eq_of_strictMono hH₁ hH₂
    (m := fun _ j ↦ (j : ℝ) + 1) (fun _ a b hab ↦ by simpa using hab) (fun _ ↦ by norm_num)
    (fun _ ↦ hm_div) heq

end MeasureTheory

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### Exponential and Lacunary Sharpness Witnesses -/

/-- Positive non-vacuity witness: the unit-rate exponential distribution `expMeasure 1`
satisfies `laplaceStieltjes (expMeasure 1) s = (1 + s)⁻¹` for `s ≥ 0`, realizes the 1D
Laplace–Carson identity for `s > 0`, and is uniquely determined among finite measures on
`[0, ∞)` by its values at `(j : ℝ) + 1`. -/
theorem laplaceStieltjes_expMeasure_witness :
    (∀ s : ℝ, 0 ≤ s → laplaceStieltjes (expMeasure 1) s = (1 + s)⁻¹) ∧
      (∀ s : ℝ, 0 < s →
        (1 + s)⁻¹ = s * ∫ x in Set.Ioi (0 : ℝ),
          (expMeasure 1).real (Set.Iic x) * Real.exp (-(s * x))) ∧
      (∀ (μ : Measure ℝ) [IsFiniteMeasure μ], (∀ᵐ x ∂μ, 0 ≤ x) →
        (∀ j : ℕ, laplaceStieltjes μ ((j : ℝ) + 1) = ((j : ℝ) + 2)⁻¹) →
        μ = expMeasure 1) := by
  let E : Measure ℝ := expMeasure 1
  have hE_def : E = volume.withDensity (exponentialPDF 1) := rfl
  have hE_fin : IsFiniteMeasure E := by
    have : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure one_pos
    infer_instance
  have hE_nn : ∀ᵐ x ∂E, 0 ≤ x := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [hset, hE_def, withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos le_rfl
  have hE_lap (s : ℝ) (hs : 0 ≤ s) : laplaceStieltjes E s = (1 + s)⁻¹ := by
    rw [laplaceStieltjes_expMeasure one_pos (by linarith : (-1 : ℝ) < s), add_comm, one_div]
  refine ⟨hE_lap, fun s hs ↦ ?_, fun μ _ hμ heq ↦ ?_⟩
  · rw [← hE_lap s hs.le]
    exact laplaceStieltjes_eq_mul_laplace_Ioi hE_nn hs
  · have hm_div : ¬ Summable (fun j : ℕ ↦ 1 / ((j : ℝ) + 1)) := by
      have h := (summable_nat_add_iff 1 (f := fun j : ℕ ↦ 1 / (j : ℝ))).not.mpr
        Real.not_summable_one_div_natCast
      simpa [Nat.cast_add, Nat.cast_one] using h
    refine eq_of_forall_laplaceStieltjes_eq_of_strictMono hμ hE_nn (m := fun j ↦ (j : ℝ) + 1)
      (fun a b hab ↦ by simpa using hab) (by norm_num) hm_div fun j ↦ ?_
    rw [heq j, hE_lap _ (by positivity)]
    congr 1
    ring

/-- Sharpness counterexample for probability measures: the Müntz divergence condition cannot be
dropped even for distinct probability measures supported strictly on `(0, ∞)`. Along the lacunary
sequence `s j = 2 ^ (j + 2) - 2` (which satisfies `StrictMono`, `0 < s 0`, and
`Summable (fun j ↦ 1 / s j)`), there exist distinct probability measures `P₁ ≠ P₂` on `ℝ`
supported on `(0, ∞)` with `laplaceStieltjes P₁ (s j) = laplaceStieltjes P₂ (s j)` for all `j`. -/
theorem exists_probMeasure_laplaceStieltjes_eq_of_summable_inv :
    let s : ℕ → ℝ := fun j ↦ (2 : ℝ) ^ (j + 2) - 2
    StrictMono s ∧ 0 < s 0 ∧ Summable (fun j ↦ 1 / s j) ∧
      ∃ P₁ P₂ : Measure ℝ, IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
        (∀ᵐ x ∂P₁, 0 < x) ∧ (∀ᵐ x ∂P₂, 0 < x) ∧ P₁ ≠ P₂ ∧
        (∀ j : ℕ, laplaceStieltjes P₁ (s j) = laplaceStieltjes P₂ (s j)) := by
  intro s
  have hs_mono : StrictMono s := fun a b hab ↦ by
    dsimp only [s]
    exact sub_lt_sub_right (pow_lt_pow_right₀ (by norm_num) (by omega)) 2
  have hs_pos : 0 < s 0 := by simp [s]; norm_num
  have hs_sum : Summable (fun j ↦ 1 / s j) := by
    refine Summable.of_nonneg_of_le
      (fun j ↦ div_nonneg zero_le_one (sub_nonneg.mpr (by
        have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 2) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (j + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith)))
      (fun j ↦ ?_) summable_geometric_two
    have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 2) - 2 := by
      have h1 : (4 : ℝ) * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 2) := by
        rw [pow_add]
        norm_num
        ring
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      linarith
    rw [one_div, one_div]
    simpa [inv_pow] using inv_anti₀ (by positivity) h2j
  obtain ⟨_, _, _, _, h, hh_int, hh_lap, hh_ne⟩ :=
    exists_integrableOn_laplace_zero_muntz_counterexample
  let w_raw : ℝ → ℝ := fun x ↦ Real.exp (-x) * h x
  have hw_raw_int : IntegrableOn w_raw (Set.Ioi 0) := by
    have hm : AEStronglyMeasurable w_raw (volume.restrict (Set.Ioi 0)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).mul hh_int.aestronglyMeasurable
    refine hh_int.norm.mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  let w0 : ℝ → ℝ := hw_raw_int.aestronglyMeasurable.mk w_raw
  have hw0_meas : Measurable w0 :=
    hw_raw_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hw0_ae : w0 =ᵐ[volume.restrict (Set.Ioi 0)] w_raw :=
    hw_raw_int.aestronglyMeasurable.ae_eq_mk.symm
  let w : ℝ → ℝ := Set.indicator (Set.Ioi 0) w0
  have hw_meas : Measurable w := hw0_meas.indicator measurableSet_Ioi
  have hw_int : Integrable w volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact hw_raw_int.congr_fun_ae hw0_ae.symm
  have hw_zero_int : ∫ x, w x = 0 := by
    rw [integral_indicator measurableSet_Ioi, integral_congr_ae hw0_ae]
    have h0 := hh_lap 0
    have heq : (fun x ↦ h x * Real.exp (-(((2 : ℝ) ^ (0 + 1) - 1) * x))) = w_raw := by
      ext x
      dsimp only [w_raw]
      norm_num
      ring
    rwa [heq] at h0
  let wPos : ℝ → ℝ := fun x ↦ max (w x) 0
  let wNeg : ℝ → ℝ := fun x ↦ max (-w x) 0
  have hwPos_meas : Measurable wPos := hw_meas.max measurable_const
  have hwNeg_meas : Measurable wNeg := hw_meas.neg.max measurable_const
  have hwPos_int : Integrable wPos volume := hw_int.pos_part
  have hwNeg_int : Integrable wNeg volume := hw_int.neg.pos_part
  have hw_split : w = wPos - wNeg := by
    ext x
    dsimp only [Pi.sub_apply, wPos, wNeg]
    exact (max_zero_sub_max_neg_zero_eq_self (w x)).symm
  let C : ℝ := ∫ x, wPos x
  have hC_eq : C = ∫ x, wNeg x := by
    have hsub : C - ∫ x, wNeg x = 0 := by
      dsimp only [C]
      rw [← integral_sub hwPos_int hwNeg_int]
      have hw_sub : (fun a ↦ wPos a - wNeg a) = w := funext fun a ↦ (congrFun hw_split a).symm
      rw [hw_sub, hw_zero_int]
    linarith
  have hC_pos : 0 < C := by
    have hC_nn : 0 ≤ C := integral_nonneg fun x ↦ le_max_right _ _
    refine lt_of_le_of_ne hC_nn ?_
    intro h0
    have hpos_ae : wPos =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ le_max_right _ _) hwPos_int).mp h0.symm
    have hneg_ae : wNeg =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦ le_max_right _ _) hwNeg_int).mp
        (hC_eq.symm.trans h0.symm)
    have hw_ae_zero : w =ᵐ[volume] 0 := by
      filter_upwards [hpos_ae, hneg_ae] with x hx1 hx2
      have hpx := congrFun hw_split x
      dsimp only [Pi.sub_apply, Pi.zero_apply] at hpx hx1 hx2 ⊢
      linarith
    have hw_raw_ae : w_raw =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
      have hw_r := ae_restrict_of_ae (s := Set.Ioi 0) hw_ae_zero
      filter_upwards [hw_r, hw0_ae, ae_restrict_mem measurableSet_Ioi] with x hwx hw0x hx
      rw [← hw0x]
      simpa [w, Set.indicator_of_mem hx] using hwx
    apply hh_ne
    filter_upwards [hw_raw_ae] with x hx
    dsimp only [w_raw, Pi.zero_apply] at hx ⊢
    exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'
  let d₁ : ℝ → ℝ := fun x ↦ C⁻¹ * wPos x
  let d₂ : ℝ → ℝ := fun x ↦ C⁻¹ * wNeg x
  let P₁ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (d₁ x))
  let P₂ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (d₂ x))
  have hd₁_nn (x : ℝ) : 0 ≤ d₁ x := mul_nonneg (inv_pos.mpr hC_pos).le (le_max_right _ _)
  have hd₂_nn (x : ℝ) : 0 ≤ d₂ x := mul_nonneg (inv_pos.mpr hC_pos).le (le_max_right _ _)
  have hd₁_zero {x : ℝ} (hx : x ≤ 0) : d₁ x = 0 := by
    dsimp only [d₁, wPos, w]
    rw [Set.indicator_of_notMem (not_lt.mpr hx), max_self, mul_zero]
  have hd₂_zero {x : ℝ} (hx : x ≤ 0) : d₂ x = 0 := by
    dsimp only [d₂, wNeg, w]
    rw [Set.indicator_of_notMem (not_lt.mpr hx), neg_zero, max_self, mul_zero]
  have hP₁_prob : IsProbabilityMeasure P₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hwPos_int.const_mul C⁻¹)
        (Filter.Eventually.of_forall hd₁_nn),
      integral_const_mul, inv_mul_cancel₀ hC_pos.ne', ENNReal.ofReal_one]
  have hP₂_prob : IsProbabilityMeasure P₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hwNeg_int.const_mul C⁻¹)
        (Filter.Eventually.of_forall hd₂_nn),
      integral_const_mul, ← hC_eq, inv_mul_cancel₀ hC_pos.ne', ENNReal.ofReal_one]
  have hP₁_pos : ∀ᵐ x ∂P₁, 0 < x := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
    rw [hset, withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        rw [hd₁_zero hx, ENNReal.ofReal_zero],
      lintegral_zero]
  have hP₂_pos : ∀ᵐ x ∂P₂, 0 < x := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp
    rw [hset, withDensity_apply _ measurableSet_Iic,
      setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        rw [hd₂_zero hx, ENNReal.ofReal_zero],
      lintegral_zero]
  have hP_ne : P₁ ≠ P₂ := by
    intro hPeq
    have hlin : ∀ t : Set ℝ, MeasurableSet t →
        ∫⁻ x in t, ENNReal.ofReal (d₁ x) = ∫⁻ x in t, ENNReal.ofReal (d₂ x) := by
      intro t ht
      rw [← withDensity_apply _ ht, ← withDensity_apply _ ht]
      exact congrArg (fun M : Measure ℝ ↦ M t) hPeq
    have hae_enn : (fun x ↦ ENNReal.ofReal (d₁ x)) =ᵐ[volume] fun x ↦ ENNReal.ofReal (d₂ x) :=
      ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
        (hwPos_meas.const_mul C⁻¹).ennreal_ofReal (hwNeg_meas.const_mul C⁻¹).ennreal_ofReal
        fun t ht _ ↦ hlin t ht
    have hae_real : d₁ =ᵐ[volume] d₂ := by
      filter_upwards [hae_enn] with x hx
      exact (ENNReal.ofReal_eq_ofReal_iff (hd₁_nn x) (hd₂_nn x)).mp hx
    have hw_ae_zero : w =ᵐ[volume] 0 := by
      filter_upwards [hae_real] with x hx
      have hC_eq_pt : wPos x = wNeg x := mul_left_cancel₀ (inv_ne_zero hC_pos.ne') hx
      have hs := congrFun hw_split x
      simp only [Pi.sub_apply, hC_eq_pt, sub_self] at hs
      exact hs
    have hw_raw_ae : w_raw =ᵐ[volume.restrict (Set.Ioi 0)] 0 := by
      have hw_r := ae_restrict_of_ae (s := Set.Ioi 0) hw_ae_zero
      filter_upwards [hw_r, hw0_ae, ae_restrict_mem measurableSet_Ioi] with x hwx hw0x hx
      rw [← hw0x]
      simpa [w, Set.indicator_of_mem hx] using hwx
    apply hh_ne
    filter_upwards [hw_raw_ae] with x hx
    dsimp only [w_raw, Pi.zero_apply] at hx ⊢
    exact (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'
  have hP_lap (j : ℕ) : laplaceStieltjes P₁ (s j) = laplaceStieltjes P₂ (s j) := by
    rw [laplaceStieltjes_withDensity_eq
      (hwPos_meas.const_mul C⁻¹).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      laplaceStieltjes_withDensity_eq
      (hwNeg_meas.const_mul C⁻¹).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr1 : (fun x ↦ (ENNReal.ofReal (d₁ x)).toReal * Real.exp (-(s j * x))) =
        fun x ↦ d₁ x * Real.exp (-(s j * x)) := by
      ext x; rw [ENNReal.toReal_ofReal (hd₁_nn x)]
    have hcongr2 : (fun x ↦ (ENNReal.ofReal (d₂ x)).toReal * Real.exp (-(s j * x))) =
        fun x ↦ d₂ x * Real.exp (-(s j * x)) := by
      ext x; rw [ENNReal.toReal_ofReal (hd₂_nn x)]
    have hIci1 : (∫ x in Set.Ici (0 : ℝ), d₁ x * Real.exp (-(s j * x))) =
        ∫ x in Set.Ioi (0 : ℝ), d₁ x * Real.exp (-(s j * x)) :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    have hIci2 : (∫ x in Set.Ici (0 : ℝ), d₂ x * Real.exp (-(s j * x))) =
        ∫ x in Set.Ioi (0 : ℝ), d₂ x * Real.exp (-(s j * x)) :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [hcongr1, hcongr2, hIci1, hIci2]
    have hsj_nn : 0 ≤ s j := (hs_pos.trans_le (hs_mono.monotone (Nat.zero_le j))).le
    have hd1_int : IntegrableOn (fun x ↦ d₁ x * Real.exp (-(s j * x))) (Set.Ioi 0) := by
      have hm : AEStronglyMeasurable (fun x ↦ d₁ x * Real.exp (-(s j * x)))
          (volume.restrict (Set.Ioi 0)) :=
        ((hwPos_meas.const_mul C⁻¹).aestronglyMeasurable.restrict).mul
          (Continuous.aestronglyMeasurable (by fun_prop))
      refine (hwPos_int.const_mul C⁻¹).restrict.norm.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hsj_nn hx.le)))
    have hd2_int : IntegrableOn (fun x ↦ d₂ x * Real.exp (-(s j * x))) (Set.Ioi 0) := by
      have hm : AEStronglyMeasurable (fun x ↦ d₂ x * Real.exp (-(s j * x)))
          (volume.restrict (Set.Ioi 0)) :=
        ((hwNeg_meas.const_mul C⁻¹).aestronglyMeasurable.restrict).mul
          (Continuous.aestronglyMeasurable (by fun_prop))
      refine (hwNeg_int.const_mul C⁻¹).restrict.norm.mono' hm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hsj_nn hx.le)))
    have hdiff_zero :
        (∫ x in Set.Ioi (0 : ℝ), d₁ x * Real.exp (-(s j * x))) -
          ∫ x in Set.Ioi (0 : ℝ), d₂ x * Real.exp (-(s j * x)) = 0 := by
      rw [← integral_sub hd1_int hd2_int]
      have hsub_pt : (fun x ↦ d₁ x * Real.exp (-(s j * x)) - d₂ x * Real.exp (-(s j * x))) =
          fun x ↦ C⁻¹ * (w x * Real.exp (-(s j * x))) := by
        ext x
        have hs' := congrFun hw_split x
        dsimp only [d₁, d₂, Pi.sub_apply] at hs' ⊢
        rw [hs']
        ring
      rw [hsub_pt, integral_const_mul]
      have hw_lap : ∫ x in Set.Ioi (0 : ℝ), w x * Real.exp (-(s j * x)) = 0 := by
        have hae : (fun x ↦ w x * Real.exp (-(s j * x))) =ᵐ[volume.restrict (Set.Ioi 0)]
            fun x ↦ h x * Real.exp (-(((2 : ℝ) ^ (j + 1 + 1) - 1) * x)) := by
          filter_upwards [hw0_ae, ae_restrict_mem measurableSet_Ioi] with x hx0 hx
          dsimp only [w]
          rw [Set.indicator_of_mem hx, hx0]
          dsimp only [w_raw, s]
          rw [mul_comm (Real.exp (-x)) (h x), mul_assoc, ← Real.exp_add]
          congr 2
          ring
        rw [integral_congr_ae hae]
        exact hh_lap (j + 1)
      rw [hw_lap, mul_zero]
    linarith
  exact ⟨hs_mono, hs_pos, hs_sum, P₁, P₂, hP₁_prob, hP₂_prob, hP₁_pos, hP₂_pos, hP_ne, hP_lap⟩

end ProbabilityTheory

end
