/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoCrossA

/-!
# Combined Macroscopic Hypocoercive Differential Inequality

This module differentiates `macroCrossB` (`hasDerivWithinAt_macroCrossB_single`) via
`torus_korn_inequality`, combines `macroCrossC`, `macroCrossB`, and `macroCrossA` with weights
`wC = 2 / kappaC d` and `wB = d + 1` into `macroHypoFunc`, and proves both the $H^N$ macroscopic
coercivity differential inequality (`hasDerivWithinAt_macroHypoFunc_H_N`) and its tame higher-order
$H^m$ counterpart (`hasDerivWithinAt_macroHypoFunc_tame`).
-/

public section

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section MacroHypoCombineHelpers

/-- Trace-free symmetric spatial gradient of the macroscopic bulk velocity $b(\partial_x^\alpha H)$.
-/
@[expose] noncomputable def macroStrain (d : ℕ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin d) (x : UnitAddTorus (Fin d)) : ℝ :=
  macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
      (guoBasis d ⟨j.1 + 1, by omega⟩) x +
    macroPairing d (phasePartialDeriv (α + Pi.single j 1) 0 H)
      (guoBasis d ⟨i.1 + 1, by omega⟩) x -
    (if i = j then
      (2 / (d : ℝ)) * ∑ k : Fin d,
        macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
          (guoBasis d ⟨k.1 + 1, by omega⟩) x
    else 0)

@[simp]
lemma macroStrain_def (d : ℕ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (i j : Fin d) (x : UnitAddTorus (Fin d)) :
    macroStrain d α H i j x =
      macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 H)
          (guoBasis d ⟨j.1 + 1, by omega⟩) x +
        macroPairing d (phasePartialDeriv (α + Pi.single j 1) 0 H)
          (guoBasis d ⟨i.1 + 1, by omega⟩) x -
        (if i = j then
          (2 / (d : ℝ)) * ∑ k : Fin d,
            macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
              (guoBasis d ⟨k.1 + 1, by omega⟩) x
        else 0) := rfl

lemma macroCrossB_eq_macroStrain (d : ℕ) (α : Fin d → ℕ)
    (H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    macroCrossB d α H = ∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
      macroStrain d α H i j x *
        macroPairing d (phasePartialDeriv α 0 H) (dualZetaB d i j) x :=
  macroCrossB_def d α H

private lemma continuous_macroCoord_add_single {d : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : Fin d → ℕ} (hh_bdd : HasPhaseBoundedDerivs d (∑ k, α k + 2) H)
    (r : Fin d) (j : Fin (d + 2)) :
    Continuous (fun x : UnitAddTorus (Fin d) ↦
      macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 H) (guoBasis d j) x) := by
  have hord : 0 + (∑ k, (α + Pi.single r 1 : Fin d → ℕ) k +
      ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 2 := by
    simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero,
      Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    omega
  exact continuous_macroCoord_diff
    ((hh_bdd.of_le hord).phasePartialDeriv_bdd (α + Pi.single r 1) 0) j

private lemma continuous_macroStrain {d : ℕ}
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : Fin d → ℕ} (hh_bdd : HasPhaseBoundedDerivs d (∑ k, α k + 2) H)
    (i j : Fin d) : Continuous (macroStrain d α H i j) := by
  have hcoord_cont : ∀ r p : Fin d, Continuous (fun x : UnitAddTorus (Fin d) ↦
      macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 H)
        (guoBasis d ⟨p.1 + 1, by omega⟩) x) := fun r p ↦
    continuous_macroCoord_add_single hh_bdd r ⟨p.1 + 1, by omega⟩
  have hdiv_cont : Continuous (fun x : UnitAddTorus (Fin d) ↦
      if i = j then (2 / (d : ℝ)) * ∑ k : Fin d,
        macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 H)
          (guoBasis d ⟨k.1 + 1, by omega⟩) x else 0) := by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact continuous_const.mul
        (continuous_finset_sum_diff Finset.univ fun k _ ↦ hcoord_cont k k)
    · simp only [hij, ↓reduceIte]; exact continuous_const
  exact ((hcoord_cont i j).add (hcoord_cont j i)).sub hdiv_cont

private lemma integral_macroStrain_sq_le_macroGradSq {d : ℕ} (hd : 2 ≤ d)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : Fin d → ℕ} (hh_bdd : HasPhaseBoundedDerivs d (∑ k, α k + 2) H)
    (i j : Fin d) :
    (∫ x : UnitAddTorus (Fin d), (macroStrain d α H i j x) ^ 2) ≤
      12 * macroGradSq d (phasePartialDeriv α 0 H) := by
  let Hα := phasePartialDeriv α 0 H
  have hHα_ord : 1 + (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 2 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
  have hHα_bdd1 : HasPhaseBoundedDerivs d 1 Hα :=
    (hh_bdd.of_le hHα_ord).phasePartialDeriv_bdd α 0
  have hP_eq : ∀ r p : Fin d, ∀ x : UnitAddTorus (Fin d),
      macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 H)
        (guoBasis d ⟨p.1 + 1, by omega⟩) x =
      torusOnlyDeriv r (macroB d Hα p) x := fun r p x ↦ by
    obtain ⟨_, _, hbp⟩ := guoBasis_abs_le_qM d ⟨p.1 + 1, by omega⟩
    exact macroPairing_add_single_eq_torusOnlyDeriv hh_bdd
      (measurable_guoBasis d ⟨p.1 + 1, by omega⟩).aestronglyMeasurable hbp r x
  let A : Fin d → Fin d → UnitAddTorus (Fin d) → ℝ := fun r p x ↦
    torusOnlyDeriv r (macroB d Hα p) x
  have hA_cont : ∀ r p : Fin d, Continuous (A r p) := fun r p ↦ by
    have heq : A r p = fun x ↦ macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 H)
        (guoBasis d ⟨p.1 + 1, by omega⟩) x := funext fun x ↦ (hP_eq r p x).symm
    rw [heq]
    exact continuous_macroCoord_add_single hh_bdd r ⟨p.1 + 1, by omega⟩
  have hA_sq_int : ∀ r p : Fin d,
      Integrable (fun x : UnitAddTorus (Fin d) ↦ (A r p x) ^ 2) volume := fun r p ↦
    ((hA_cont r p).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA_le_grad : ∀ r p : Fin d,
      (∫ x : UnitAddTorus (Fin d), (A r p x) ^ 2) ≤ macroGradSq d Hα := fun r p ↦ by
    rw [macroGradSq_eq_split hHα_bdd1]
    have h1 : (∫ x, (A r p x) ^ 2) ≤ ∑ p' : Fin d, ∫ x, (A r p' x) ^ 2 :=
      Finset.single_le_sum (f := fun p' : Fin d ↦ ∫ x : UnitAddTorus (Fin d), (A r p' x) ^ 2)
        (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ p)
    have h2 : (∑ p' : Fin d, ∫ x, (A r p' x) ^ 2) ≤
        ∑ r' : Fin d, ∑ p' : Fin d, ∫ x, (A r' p' x) ^ 2 :=
      Finset.single_le_sum (f := fun r' : Fin d ↦
          ∑ p' : Fin d, ∫ x : UnitAddTorus (Fin d), (A r' p' x) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        (Finset.mem_univ r)
    have ha_nn : 0 ≤ ∑ r' : Fin d, ∫ x, (torusOnlyDeriv r' (macroA d Hα) x) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hc_nn : 0 ≤ ∑ r' : Fin d, ∫ x, (torusOnlyDeriv r' (macroC d Hα) x) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    change (∫ x, (A r p x) ^ 2) ≤ _
    linarith
  have hdiv_le_grad : (∫ x : UnitAddTorus (Fin d),
        ((2 / (d : ℝ)) * ∑ k : Fin d, A k k x) ^ 2) ≤ 2 * macroGradSq d Hα := by
    have hsum_cont : Continuous (fun x : UnitAddTorus (Fin d) ↦ ∑ k : Fin d, A k k x) :=
      continuous_finset_sum_diff Finset.univ fun k _ ↦ hA_cont k k
    have hlhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((2 / (d : ℝ)) * ∑ k : Fin d, A k k x) ^ 2) volume :=
      ((continuous_const.mul hsum_cont).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hrhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        (4 / (d : ℝ)) * ∑ k : Fin d, (A k k x) ^ 2) volume :=
      (integrable_finset_sum_macro Finset.univ fun k _ ↦ hA_sq_int k k).const_mul _
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hpt : ∀ x : UnitAddTorus (Fin d),
        ((2 / (d : ℝ)) * ∑ k : Fin d, A k k x) ^ 2 ≤
        (4 / (d : ℝ)) * ∑ k : Fin d, (A k k x) ^ 2 := fun x ↦ by
      have hsq := sq_sum_le_card_mul_sum_sq_diff (Finset.univ : Finset (Fin d)) fun k ↦ A k k x
      simp only [Finset.card_fin] at hsq
      rw [mul_pow]
      calc (2 / (d : ℝ)) ^ 2 * (∑ k : Fin d, A k k x) ^ 2
          ≤ (2 / (d : ℝ)) ^ 2 * ((d : ℝ) * ∑ k : Fin d, (A k k x) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (4 / (d : ℝ)) * ∑ k : Fin d, (A k k x) ^ 2 := by
            field_simp; ring
    have hmono := integral_mono hlhs_int hrhs_int hpt
    rw [integral_const_mul,
      integral_finset_sum_macro Finset.univ fun k _ ↦ hA_sq_int k k] at hmono
    have hdiag_le_grad : (∑ k : Fin d, ∫ x : UnitAddTorus (Fin d), (A k k x) ^ 2) ≤
        macroGradSq d Hα := by
      rw [macroGradSq_eq_split hHα_bdd1]
      have h1 : (∑ k : Fin d, ∫ x, (A k k x) ^ 2) ≤
          ∑ r : Fin d, ∑ p : Fin d, ∫ x, (A r p x) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦
          Finset.single_le_sum (f := fun p : Fin d ↦ ∫ x : UnitAddTorus (Fin d), (A k p x) ^ 2)
            (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ k)
      have ha_nn : 0 ≤ ∑ r : Fin d, ∫ x, (torusOnlyDeriv r (macroA d Hα) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hc_nn : 0 ≤ ∑ r : Fin d, ∫ x, (torusOnlyDeriv r (macroC d Hα) x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      change (∑ k : Fin d, ∫ x, (A k k x) ^ 2) ≤ _
      linarith
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h4d_le : 4 / (d : ℝ) ≤ 2 := by rw [div_le_iff₀ hd_pos]; linarith
    calc (∫ x : UnitAddTorus (Fin d), ((2 / (d : ℝ)) * ∑ k : Fin d, A k k x) ^ 2)
        ≤ (4 / (d : ℝ)) * ∑ k : Fin d, ∫ x : UnitAddTorus (Fin d), (A k k x) ^ 2 := hmono
      _ ≤ 2 * macroGradSq d Hα :=
          mul_le_mul h4d_le hdiag_le_grad
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) zero_le_two
  have hlhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      (macroStrain d α H i j x) ^ 2) volume :=
    ((continuous_macroStrain hh_bdd i j).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  by_cases hij : i = j
  · subst hij
    have hdiv_sq_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ((2 / (d : ℝ)) * ∑ k : Fin d, A k k x) ^ 2) volume := by
      have hc : Continuous (fun x : UnitAddTorus (Fin d) ↦
          (2 / (d : ℝ)) * ∑ k : Fin d, A k k x) :=
        continuous_const.mul (continuous_finset_sum_diff Finset.univ fun k _ ↦ hA_cont k k)
      exact (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        3 * ((A i i x) ^ 2 + (A i i x) ^ 2 +
          ((2 / (d : ℝ)) * ∑ k : Fin d, A k k x) ^ 2)) volume :=
      (((hA_sq_int i i).add (hA_sq_int i i)).add hdiv_sq_int).const_mul 3
    have hpt : ∀ x : UnitAddTorus (Fin d),
        (macroStrain d α H i i x) ^ 2 ≤
        3 * ((A i i x) ^ 2 + (A i i x) ^ 2 +
          ((2 / (d : ℝ)) * ∑ k : Fin d, A k k x) ^ 2) := fun x ↦ by
      rw [macroStrain_def]
      simp only [↓reduceIte, hP_eq]
      nlinarith [sq_nonneg (A i i x + (2 / (d : ℝ)) * ∑ k : Fin d, A k k x)]
    have hmono := integral_mono hlhs_int hrhs_int hpt
    rw [integral_const_mul,
      integral_add (f := fun x ↦ (A i i x) ^ 2 + (A i i x) ^ 2)
        ((hA_sq_int i i).add (hA_sq_int i i)) hdiv_sq_int,
      integral_add (f := fun x ↦ (A i i x) ^ 2) (hA_sq_int i i) (hA_sq_int i i)] at hmono
    have h1 := hA_le_grad i i
    linarith
  · have hrhs_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
        3 * ((A i j x) ^ 2 + (A j i x) ^ 2)) volume :=
      ((hA_sq_int i j).add (hA_sq_int j i)).const_mul 3
    have hpt : ∀ x : UnitAddTorus (Fin d),
        (macroStrain d α H i j x) ^ 2 ≤ 3 * ((A i j x) ^ 2 + (A j i x) ^ 2) := fun x ↦ by
      rw [macroStrain_def]
      simp only [hij, ↓reduceIte, sub_zero, hP_eq]
      nlinarith [sq_nonneg (A i j x - A j i x), sq_nonneg (A i j x), sq_nonneg (A j i x)]
    have hmono := integral_mono hlhs_int hrhs_int hpt
    rw [integral_const_mul,
      integral_add (f := fun x ↦ (A i j x) ^ 2) (hA_sq_int i j) (hA_sq_int j i)] at hmono
    have h1 := hA_le_grad i j
    have h2 := hA_le_grad j i
    have hgn : 0 ≤ macroGradSq d Hα := macroGradSq_nonneg d Hα
    linarith

private lemma macroStrain_sq_sum_ge_korn {d : ℕ} (hd : 2 ≤ d)
    {H : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α : Fin d → ℕ} (hh_bdd : HasPhaseBoundedDerivs d (∑ k, α k + 3) H) :
    2 * (∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
        (torusOnlyDeriv i (macroB d (phasePartialDeriv α 0 H) j) x) ^ 2) ≤
      ∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
        (macroStrain d α H i j x) ^ 2 := by
  let Hα := phasePartialDeriv α 0 H
  have hHα_ord2 : 2 + (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 3 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
  have hHα_bdd2 : HasPhaseBoundedDerivs d 2 Hα :=
    (hh_bdd.of_le hHα_ord2).phasePartialDeriv_bdd α 0
  have hb_c2 : ∀ j : Fin d, ∀ x₀ : UnitAddTorus (Fin d), ContDiff ℝ 2
      (fun u : EuclideanSpace ℝ (Fin d) ↦
        macroB d Hα j (x₀ + toUnitAddTorus u)) := fun j ↦ by
    obtain ⟨Cj, _, hbj⟩ := guoBasis_abs_le_qM d ⟨j.1 + 1, by omega⟩
    have hj_m : AEStronglyMeasurable (guoBasis d ⟨j.1 + 1, by omega⟩) volume :=
      (measurable_guoBasis d ⟨j.1 + 1, by omega⟩).aestronglyMeasurable
    exact macroPairing_contDiff_two hHα_bdd2 hj_m (integrable_abs_of_le_qM hj_m hbj)
  have hkorn := torus_korn_inequality hd (b := fun j x ↦ macroB d Hα j x) hb_c2
  have hh_bdd2 : HasPhaseBoundedDerivs d (∑ k, α k + 2) H := hh_bdd.of_le (by omega)
  have hP_eq : ∀ r p : Fin d, ∀ x : UnitAddTorus (Fin d),
      macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 H)
        (guoBasis d ⟨p.1 + 1, by omega⟩) x =
      torusOnlyDeriv r (macroB d Hα p) x := fun r p x ↦ by
    obtain ⟨_, _, hbp⟩ := guoBasis_abs_le_qM d ⟨p.1 + 1, by omega⟩
    exact macroPairing_add_single_eq_torusOnlyDeriv hh_bdd2
      (measurable_guoBasis d ⟨p.1 + 1, by omega⟩).aestronglyMeasurable hbp r x
  refine hkorn.trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [macroStrain_def]
  simp only [hP_eq]

end MacroHypoCombineHelpers

section MacroCrossBDiff

lemma hasDerivWithinAt_macroCrossB_single {d m : ℕ} (hd : 2 ≤ d) (hm1 : 1 ≤ m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) (hα : ∑ k, α k ≤ m - 1) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        ∀ {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsGuoApproxPdeSolOn d γ b θ T h →
          ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
            (∀ i j : Fin d,
              Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                phasePartialDeriv α 0
                    (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
                  (macroStrain d α (h t) i j q.1 * dualZetaB d i j q.2))
                (volume.prod volume)) →
            ∃ Db : ℝ, HasDerivWithinAt (fun s ↦ macroCrossB d α (h s)) Db
                (Set.Icc (0 : ℝ) T) t ∧
              Db ≤ -(2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
                  (torusOnlyDeriv i (macroB d (phasePartialDeriv α 0 (h t)) j) x) ^ 2) +
                K * (Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) +
                    Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
                  Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
                ∑ i : Fin d, ∑ j : Fin d,
                  ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                    phasePartialDeriv α 0
                        (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
                      (macroStrain d α (h t) i j q.1 * dualZetaB d i j q.2) := by
  have hord_succ : ∑ k, α k + 1 ≤ m := by omega
  choose K1 hK1_nn hK1 using fun (r p i j : Fin d) ↦
    abs_integral_guoPdeRhs_guoBasis_mul_orthog_le hd hγ₀ hγ₁ hb α hα hm1 r
      ⟨p.1 + 1, by omega⟩ (measurable_dualZetaB d i j).aestronglyMeasurable
      (dualZetaB_abs_le_qM d i j).choose_spec.2
      (fun l ↦ integral_guoBasis_mul_dualZetaB hd l i j)
  choose K2 hK2_nn hK2 using fun (i j : Fin d) ↦
    integral_macroPairing_guoPdeRhs_split hd hγ₀ hγ₁ hb α hord_succ
      (measurable_dualZetaB d i j).aestronglyMeasurable
      (dualZetaB_abs_le_qM d i j).choose_spec.2
  let K : ℝ := ∑ i : Fin d, ∑ j : Fin d,
    ((K1 i j i j + K1 j i i j +
        (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, K1 k k i j else 0)) +
      Real.sqrt 12 * K2 i j)
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    have h1 : 0 ≤ K1 i j i j := hK1_nn i j i j
    have h2 : 0 ≤ K1 j i i j := hK1_nn j i i j
    have h3 : 0 ≤ (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, K1 k k i j else 0) := by
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hK1_nn k k i i)
      · simp [hij]
    have h4 : 0 ≤ Real.sqrt 12 * K2 i j := mul_nonneg (Real.sqrt_nonneg _) (hK2_nn i j)
    linarith
  refine ⟨K, hK_nn, fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {T h} hs {t} ht hG_int ↦ ?_⟩
  have hfun_eq : (fun s ↦ macroCrossB d α (h s)) = fun s ↦
      ∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
        macroStrain d α (h s) i j x *
          macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x :=
    funext fun s ↦ macroCrossB_eq_macroStrain d α (h s)
  rw [hfun_eq]
  have hprod_deriv : ∀ (r p i j : Fin d),
      HasDerivWithinAt
        (fun s ↦ ∫ x : UnitAddTorus (Fin d),
          macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 (h s))
              (guoBasis d ⟨p.1 + 1, by omega⟩) x *
            macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x)
        ((∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0
                (guoPdeRhs d γ b θ (h t))) (guoBasis d ⟨p.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h t)) (dualZetaB d i j) x) +
          ∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 (h t))
                (guoBasis d ⟨p.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                (dualZetaB d i j) x)
        (Set.Icc (0 : ℝ) T) t := fun r p i j ↦
    hasDerivWithinAt_integral_macroPairing_mul hd hγ₀ hγ₁ hb hθ_m hθ_bd hs
      (measurable_guoBasis d ⟨p.1 + 1, by omega⟩).aestronglyMeasurable
      (guoBasis_abs_le_qM d ⟨p.1 + 1, by omega⟩).choose_spec.2
      (measurable_dualZetaB d i j).aestronglyMeasurable
      (dualZetaB_abs_le_qM d i j).choose_spec.2 (α + Pi.single r 1) 0 α 0 ht
  have hQ_cont_all : ∀ (i j : Fin d) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) T →
      Continuous (macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j)) := by
    intro i j s hss
    obtain ⟨_, M₀, hM₀_l2, hM₀_bd⟩ := hs.deriv_and_dom α 0
    have hc := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α 0
      ((hs.smooth s hss).of_infty)).continuous
    exact continuous_macroPairing_of_dom hc hM₀_l2 (fun x v ↦ (hM₀_bd s hss x v).1)
      (measurable_dualZetaB d i j).aestronglyMeasurable
      (dualZetaB_abs_le_qM d i j).choose_spec.2
  have hP_cont_all : ∀ (r p : Fin d) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) T →
      Continuous (macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 (h s))
        (guoBasis d ⟨p.1 + 1, by omega⟩)) := fun r p s hss ↦
    continuous_macroCoord_add_single
      (hs.hasPhaseBoundedDerivs hss (∑ k, α k + 2)) r ⟨p.1 + 1, by omega⟩
  have hQ_rhs_cont : ∀ i j : Fin d, Continuous
      (macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t))) (dualZetaB d i j)) := by
    intro i j
    obtain ⟨_, M₀, hM₀_l2, hM₀_bd⟩ := hs.deriv_and_dom α 0
    let k₀ : ℕ := ∑ k, α k + ∑ k, (0 : Fin d → ℕ) k
    have hr : IsPhaseSmooth d (k₀ : ℕ) (guoPdeRhs d γ b θ (h t)) :=
      isPhaseSmooth_guoPdeRhs hd hγ₀ hγ₁ hb hθ_m hθ_bd k₀
        ((hs.smooth t ht).of_infty) (hs.hasPhaseBoundedDerivs ht (2 * k₀))
    have hc := (IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α 0
      (hr.of_le (by exact_mod_cast by simp [k₀]))).continuous
    exact continuous_macroPairing_of_dom hc hM₀_l2 (fun x v ↦ (hM₀_bd t ht x v).2)
      (measurable_dualZetaB d i j).aestronglyMeasurable
      (dualZetaB_abs_le_qM d i j).choose_spec.2
  have hterm_eq : ∀ (i j : Fin d) {s : ℝ}, s ∈ Set.Icc (0 : ℝ) T →
      (∫ x : UnitAddTorus (Fin d), macroStrain d α (h s) i j x *
        macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x) =
      (∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h s))
            (guoBasis d ⟨j.1 + 1, by omega⟩) x *
          macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x) +
      (∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single j 1) 0 (h s))
            (guoBasis d ⟨i.1 + 1, by omega⟩) x *
          macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x) -
      (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, ∫ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h s))
            (guoBasis d ⟨k.1 + 1, by omega⟩) x *
          macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x else 0) := by
    intro i j s hss
    have hint_rp : ∀ r p : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
        macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 (h s))
            (guoBasis d ⟨p.1 + 1, by omega⟩) x *
          macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x) volume := fun r p ↦
      ((hP_cont_all r p hss).mul (hQ_cont_all i j hss)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hdiv_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
          ((2 / (d : ℝ)) * ∑ k : Fin d,
            macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h s))
              (guoBasis d ⟨k.1 + 1, by omega⟩) x) *
            macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x) volume := by
        have hc : Continuous (fun x : UnitAddTorus (Fin d) ↦
            ((2 / (d : ℝ)) * ∑ k : Fin d,
              macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h s))
                (guoBasis d ⟨k.1 + 1, by omega⟩) x) *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x) :=
          (continuous_const.mul (continuous_finset_sum_diff Finset.univ fun k _ ↦
            hP_cont_all k k hss)).mul (hQ_cont_all i i hss)
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hpt : (fun x : UnitAddTorus (Fin d) ↦ macroStrain d α (h s) i i x *
            macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x) =
          fun x ↦
            (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h s))
                (guoBasis d ⟨i.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x +
            macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h s))
                (guoBasis d ⟨i.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x) -
            ((2 / (d : ℝ)) * ∑ k : Fin d,
              macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h s))
                (guoBasis d ⟨k.1 + 1, by omega⟩) x) *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x := by
        ext x; rw [macroStrain_def]; simp only [↓reduceIte]; ring
      have hsub := integral_sub ((hint_rp i i).add (hint_rp i i)) hdiv_int
      have hadd := integral_add (hint_rp i i) (hint_rp i i)
      simp only [Pi.add_apply] at hsub hadd
      rw [hpt, hsub, hadd]
      have hdiv_eq : (∫ x : UnitAddTorus (Fin d),
            ((2 / (d : ℝ)) * ∑ k : Fin d,
              macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h s))
                (guoBasis d ⟨k.1 + 1, by omega⟩) x) *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x) =
          (2 / (d : ℝ)) * ∑ k : Fin d, ∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h s))
                (guoBasis d ⟨k.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x := by
        have heq : (fun x : UnitAddTorus (Fin d) ↦
              ((2 / (d : ℝ)) * ∑ k : Fin d,
                macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h s))
                  (guoBasis d ⟨k.1 + 1, by omega⟩) x) *
                macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x) =
            fun x ↦ (2 / (d : ℝ)) * ∑ k : Fin d,
              macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h s))
                  (guoBasis d ⟨k.1 + 1, by omega⟩) x *
                macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i i) x := by
          ext x; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [heq, integral_const_mul,
          integral_finset_sum_macro Finset.univ fun k _ ↦ hint_rp k k]
      rw [hdiv_eq]
    · simp only [hij, ↓reduceIte, sub_zero]
      have hpt : (fun x : UnitAddTorus (Fin d) ↦ macroStrain d α (h s) i j x *
            macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x) =
          fun x ↦
            macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h s))
                (guoBasis d ⟨j.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x +
            macroPairing d (phasePartialDeriv (α + Pi.single j 1) 0 (h s))
                (guoBasis d ⟨i.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x := by
        ext x; rw [macroStrain_def]; simp only [hij, ↓reduceIte, sub_zero]; ring
      rw [hpt, integral_add (hint_rp i j) (hint_rp j i)]
  have hI1_def : ∀ (i j : Fin d), ∃ I1 : ℝ,
      HasDerivWithinAt (fun s ↦ ∫ x : UnitAddTorus (Fin d), macroStrain d α (h s) i j x *
          macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x)
        (I1 + ∫ x : UnitAddTorus (Fin d), macroStrain d α (h t) i j x *
          macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
            (dualZetaB d i j) x)
        (Set.Icc (0 : ℝ) T) t ∧
      I1 ≤ (K1 i j i j + K1 j i i j +
          (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, K1 k k i j else 0)) *
        (Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) +
          Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
        Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by
    intro i j
    let L : Fin d → Fin d → ℝ := fun r p ↦ ∫ x : UnitAddTorus (Fin d),
      macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0
          (guoPdeRhs d γ b θ (h t))) (guoBasis d ⟨p.1 + 1, by omega⟩) x *
        macroPairing d (phasePartialDeriv α 0 (h t)) (dualZetaB d i j) x
    let R : Fin d → Fin d → ℝ := fun r p ↦ ∫ x : UnitAddTorus (Fin d),
      macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 (h t))
          (guoBasis d ⟨p.1 + 1, by omega⟩) x *
        macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
          (dualZetaB d i j) x
    let I1 : ℝ := L i j + L j i - (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, L k k else 0)
    have hR_eq : (∫ x : UnitAddTorus (Fin d), macroStrain d α (h t) i j x *
          macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
            (dualZetaB d i j) x) =
        R i j + R j i - (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, R k k else 0) := by
      have hint_rp : ∀ r p : Fin d, Integrable (fun x : UnitAddTorus (Fin d) ↦
          macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 (h t))
              (guoBasis d ⟨p.1 + 1, by omega⟩) x *
            macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
              (dualZetaB d i j) x) volume := fun r p ↦
        ((hP_cont_all r p ht).mul (hQ_rhs_cont i j)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hdiv_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
            ((2 / (d : ℝ)) * ∑ k : Fin d,
              macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h t))
                (guoBasis d ⟨k.1 + 1, by omega⟩) x) *
              macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                (dualZetaB d i i) x) volume :=
          ((continuous_const.mul (continuous_finset_sum_diff Finset.univ fun k _ ↦
            hP_cont_all k k ht)).mul (hQ_rhs_cont i i)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hpt : (fun x : UnitAddTorus (Fin d) ↦ macroStrain d α (h t) i i x *
              macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                (dualZetaB d i i) x) =
            fun x ↦
              (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                  (guoBasis d ⟨i.1 + 1, by omega⟩) x *
                macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                  (dualZetaB d i i) x +
              macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                  (guoBasis d ⟨i.1 + 1, by omega⟩) x *
                macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                  (dualZetaB d i i) x) -
              ((2 / (d : ℝ)) * ∑ k : Fin d,
                macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h t))
                  (guoBasis d ⟨k.1 + 1, by omega⟩) x) *
                macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                  (dualZetaB d i i) x := by
          ext x; rw [macroStrain_def]; simp only [↓reduceIte]; ring
        have hsub := integral_sub ((hint_rp i i).add (hint_rp i i)) hdiv_int
        have hadd := integral_add (hint_rp i i) (hint_rp i i)
        simp only [Pi.add_apply] at hsub hadd
        rw [hpt, hsub, hadd]
        have hdiv_eq : (∫ x : UnitAddTorus (Fin d),
              ((2 / (d : ℝ)) * ∑ k : Fin d,
                macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h t))
                  (guoBasis d ⟨k.1 + 1, by omega⟩) x) *
                macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                  (dualZetaB d i i) x) =
            (2 / (d : ℝ)) * ∑ k : Fin d, R k k := by
          have heq : (fun x : UnitAddTorus (Fin d) ↦
                ((2 / (d : ℝ)) * ∑ k : Fin d,
                  macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h t))
                    (guoBasis d ⟨k.1 + 1, by omega⟩) x) *
                  macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                    (dualZetaB d i i) x) =
              fun x ↦ (2 / (d : ℝ)) * ∑ k : Fin d,
                macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h t))
                    (guoBasis d ⟨k.1 + 1, by omega⟩) x *
                  macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                    (dualZetaB d i i) x := by
            ext x; rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          rw [heq, integral_const_mul,
            integral_finset_sum_macro Finset.univ fun k _ ↦ hint_rp k k]
        rw [hdiv_eq]
      · simp only [hij, ↓reduceIte, sub_zero]
        have hpt : (fun x : UnitAddTorus (Fin d) ↦ macroStrain d α (h t) i j x *
              macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                (dualZetaB d i j) x) =
            fun x ↦
              macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                  (guoBasis d ⟨j.1 + 1, by omega⟩) x *
                macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                  (dualZetaB d i j) x +
              macroPairing d (phasePartialDeriv (α + Pi.single j 1) 0 (h t))
                  (guoBasis d ⟨i.1 + 1, by omega⟩) x *
                macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
                  (dualZetaB d i j) x := by
          ext x; rw [macroStrain_def]; simp only [hij, ↓reduceIte, sub_zero]; ring
        rw [hpt, integral_add (hint_rp i j) (hint_rp j i)]
    have hderiv_comb : HasDerivWithinAt
        (fun s ↦
          (∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h s))
                (guoBasis d ⟨j.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x) +
          (∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single j 1) 0 (h s))
                (guoBasis d ⟨i.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x) -
          (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, ∫ x : UnitAddTorus (Fin d),
            macroPairing d (phasePartialDeriv (α + Pi.single k 1) 0 (h s))
                (guoBasis d ⟨k.1 + 1, by omega⟩) x *
              macroPairing d (phasePartialDeriv α 0 (h s)) (dualZetaB d i j) x else 0))
        ((L i j + R i j) + (L j i + R j i) -
          (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, (L k k + R k k) else 0))
        (Set.Icc (0 : ℝ) T) t := by
      have h12 := (hprod_deriv i j i j).add (hprod_deriv j i i j)
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        have hsum := (hasDerivWithinAt_finset_sum_diff Finset.univ
          fun k _ ↦ hprod_deriv k k i i).const_mul (2 / (d : ℝ))
        exact (h12.sub hsum).congr (fun _ _ ↦ rfl) rfl
      · simp only [hij, ↓reduceIte]
        exact (h12.sub (hasDerivWithinAt_const t (Set.Icc (0 : ℝ) T) 0)).congr
          (fun _ _ ↦ rfl) rfl
    have hd_eq : ((L i j + R i j) + (L j i + R j i) -
          (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, (L k k + R k k) else 0)) =
        I1 + ∫ x : UnitAddTorus (Fin d), macroStrain d α (h t) i j x *
          macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
            (dualZetaB d i j) x := by
      rw [hR_eq]
      dsimp only [I1]
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte, Finset.sum_add_distrib, mul_add]; ring
      · simp only [hij, ↓reduceIte, sub_zero]; ring
    rw [hd_eq] at hderiv_comb
    refine ⟨I1, hderiv_comb.congr (fun s hss ↦ hterm_eq i j hss) (hterm_eq i j ht), ?_⟩
    have hh_sm := hs.smooth t ht
    have hh_fin := hs.enorm_fin t ht
    have hh_nu := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht m
    have hL_bd : ∀ r p : Fin d, |L r p| ≤ K1 r p i j *
        (Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) +
          Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
        Real.sqrt (phaseZeroDissSq d γ b m (h t)) := fun r p ↦
      hK1 r p i j hθ_m hθ_bd hθ_rad hh_sm hh_fin hh_nu
    have hL1 := (abs_le.mp (hL_bd i j)).2
    have hL2 := (abs_le.mp (hL_bd j i)).2
    by_cases hij : i = j
    · subst hij
      simp only [I1, ↓reduceIte]
      have hL_neg_sum : -∑ k : Fin d, L k k ≤
          (∑ k : Fin d, K1 k k i i) *
            (Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) +
              Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
            Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by
        have hs' : -∑ k : Fin d, L k k = ∑ k : Fin d, (-L k k) := by rw [Finset.sum_neg_distrib]
        rw [hs']
        have hb := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
          neg_le_of_neg_le (abs_le.mp (hL_bd k k)).1
        refine hb.trans_eq ?_
        simp only [← Finset.sum_mul]
      have hmul : -((2 / (d : ℝ)) * ∑ k : Fin d, L k k) =
          (2 / (d : ℝ)) * (-∑ k : Fin d, L k k) := by ring
      have hdiv_bd : -((2 / (d : ℝ)) * ∑ k : Fin d, L k k) ≤
          ((2 / (d : ℝ)) * ∑ k : Fin d, K1 k k i i) *
            (Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) +
              Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
            Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by
        rw [hmul]
        exact (mul_le_mul_of_nonneg_left hL_neg_sum (by positivity)).trans_eq (by ring)
      linarith
    · simp only [I1, hij, ↓reduceIte, sub_zero, add_zero]
      linarith
  choose I1 hI1_deriv hI1_bd using hI1_def
  refine ⟨_, hasDerivWithinAt_finset_sum_diff Finset.univ (fun i _ ↦
    hasDerivWithinAt_finset_sum_diff Finset.univ (fun j _ ↦ hI1_deriv i j)), ?_⟩
  have hh_sm := hs.smooth t ht
  have hh_fin := hs.enorm_fin t ht
  have hh_nu := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht m
  let Hα := phasePartialDeriv α 0 (h t)
  have hbdd_sm3 := hs.hasPhaseBoundedDerivs ht (∑ k, α k + 3)
  have hbdd_sm2 : HasPhaseBoundedDerivs d (∑ k, α k + 2) (h t) := hbdd_sm3.of_le (by omega)
  have hHα_ord1 : 1 + (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 2 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
  have hHα_bdd1 : HasPhaseBoundedDerivs d 1 Hα :=
    (hbdd_sm2.of_le hHα_ord1).phasePartialDeriv_bdd α 0
  have hI2_bd : ∀ i j : Fin d,
      (∫ x : UnitAddTorus (Fin d), macroStrain d α (h t) i j x *
        macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
          (dualZetaB d i j) x) ≤
      -(∫ x : UnitAddTorus (Fin d), (macroStrain d α (h t) i j x) ^ 2) +
        (Real.sqrt 12 * K2 i j) *
          (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv α 0
              (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
            (macroStrain d α (h t) i j q.1 * dualZetaB d i j q.2) := by
    intro i j
    let u := macroStrain d α (h t) i j
    have hu_cont : Continuous u := continuous_macroStrain hbdd_sm2 i j
    have hsplit := hK2 i j hθ_m hθ_bd hh_sm hh_fin hh_nu hu_cont (hG_int i j)
    have hP_eq : ∀ r p : Fin d, ∀ x : UnitAddTorus (Fin d),
        macroPairing d (phasePartialDeriv (α + Pi.single r 1) 0 (h t))
          (guoBasis d ⟨p.1 + 1, by omega⟩) x =
        torusOnlyDeriv r (macroB d Hα p) x := fun r p x ↦ by
      obtain ⟨_, _, hbp⟩ := guoBasis_abs_le_qM d ⟨p.1 + 1, by omega⟩
      exact macroPairing_add_single_eq_torusOnlyDeriv hbdd_sm2
        (measurable_guoBasis d ⟨p.1 + 1, by omega⟩).aestronglyMeasurable hbp r x
    have hsplit_val : (∫ x : UnitAddTorus (Fin d), u x * ∑ k : Fin d,
          ∫ w, w k * guoMacroProj d (torusDeriv k Hα x) w * dualZetaB d i j w) =
        ∫ x : UnitAddTorus (Fin d), (u x) ^ 2 := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [sum_macroPairing_coord_guoMacroProj_dualZetaB hd hHα_bdd1 i j x]
      have hu_eq : u x = torusOnlyDeriv i (macroB d Hα j) x +
          torusOnlyDeriv j (macroB d Hα i) x -
          (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d,
            torusOnlyDeriv k (macroB d Hα k) x else 0) := by
        dsimp only [u]; rw [macroStrain_def]; simp only [hP_eq]
      rw [← hu_eq, sq]
    rw [hsplit_val] at hsplit
    have hu_sq_le : (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) ≤ 12 * macroGradSq d Hα :=
      integral_macroStrain_sq_le_macroGradSq hd hbdd_sm2 i j
    have hsqrt_u : Real.sqrt (∫ x, (u x) ^ 2) ≤
        Real.sqrt 12 * Real.sqrt (macroGradSq d Hα) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
      exact Real.sqrt_le_sqrt hu_sq_le
    have hD_nn : 0 ≤ Real.sqrt (phaseZeroDissSq d γ b m (h t)) := Real.sqrt_nonneg _
    have hK2_step : K2 i j * Real.sqrt (∫ x, (u x) ^ 2) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) ≤
        (Real.sqrt 12 * K2 i j) *
          (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by
      have h1 : Real.sqrt (∫ x, (u x) ^ 2) ≤
          Real.sqrt 12 * (Real.sqrt (macroGradSq d Hα) +
            Real.sqrt (phaseZeroDissSq d γ b m (h t))) :=
        hsqrt_u.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hD_nn)
          (Real.sqrt_nonneg _))
      calc K2 i j * Real.sqrt (∫ x, (u x) ^ 2) * Real.sqrt (phaseZeroDissSq d γ b m (h t))
          ≤ K2 i j * (Real.sqrt 12 * (Real.sqrt (macroGradSq d Hα) +
              Real.sqrt (phaseZeroDissSq d γ b m (h t)))) *
              Real.sqrt (phaseZeroDissSq d γ b m (h t)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hK2_nn i j)) hD_nn
        _ = (Real.sqrt 12 * K2 i j) * (Real.sqrt (macroGradSq d Hα) +
              Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
              Real.sqrt (phaseZeroDissSq d γ b m (h t)) := by ring
    have hup := (abs_le.mp hsplit).2
    dsimp only [u, Hα] at hup hK2_step ⊢
    linarith
  have hkorn := macroStrain_sq_sum_ge_korn hd hbdd_sm3
  have hsum_bd : (∑ i : Fin d, ∑ j : Fin d, (I1 i j +
        ∫ x : UnitAddTorus (Fin d), macroStrain d α (h t) i j x *
          macroPairing d (phasePartialDeriv α 0 (guoPdeRhs d γ b θ (h t)))
            (dualZetaB d i j) x)) ≤
      ∑ i : Fin d, ∑ j : Fin d,
        (-(∫ x : UnitAddTorus (Fin d), (macroStrain d α (h t) i j x) ^ 2) +
          ((K1 i j i j + K1 j i i j +
              (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, K1 k k i j else 0)) +
            Real.sqrt 12 * K2 i j) *
            (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
            Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α 0
                (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
              (macroStrain d α (h t) i j q.1 * dualZetaB d i j q.2)) :=
    Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ by
        have h1 := hI1_bd i j
        have h2 := hI2_bd i j
        dsimp only [Hα] at h2 ⊢
        linarith
  refine hsum_bd.trans ?_
  have hrw : (∑ i : Fin d, ∑ j : Fin d,
        (-(∫ x : UnitAddTorus (Fin d), (macroStrain d α (h t) i j x) ^ 2) +
          ((K1 i j i j + K1 j i i j +
              (if i = j then (2 / (d : ℝ)) * ∑ k : Fin d, K1 k k i j else 0)) +
            Real.sqrt 12 * K2 i j) *
            (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
            Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α 0
                (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
              (macroStrain d α (h t) i j q.1 * dualZetaB d i j q.2))) =
      -(∑ i : Fin d, ∑ j : Fin d,
          ∫ x : UnitAddTorus (Fin d), (macroStrain d α (h t) i j x) ^ 2) +
        K * (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
          Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
        ∑ i : Fin d, ∑ j : Fin d,
          ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            phasePartialDeriv α 0
                (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
              (macroStrain d α (h t) i j q.1 * dualZetaB d i j q.2) := by
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    congr 1; congr 1
    dsimp only [K]
    simp only [← Finset.sum_mul]
  rw [hrw]
  dsimp only [Hα] at hkorn ⊢
  linarith

end MacroCrossBDiff

section MacroHypoFuncDiff

private lemma hasDerivWithinAt_macroHypoSingle_gen {d m : ℕ} (hd : 2 ≤ d) (hm1 : 1 ≤ m)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (α : Fin d → ℕ) (hα : ∑ k, α k ≤ m - 1)
    (KΓC : Fin d → ℝ) (hKΓC_nn : ∀ i, 0 ≤ KΓC i)
    (KΓB : Fin d → Fin d → ℝ) (hKΓB_nn : ∀ i j, 0 ≤ KΓB i j) :
    ∃ C_diss C_Γ : ℝ, 0 ≤ C_diss ∧ 0 ≤ C_Γ ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        ∀ {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsGuoApproxPdeSolOn d γ b θ T h →
          ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
            ∀ {P_Γ : ℝ}, 0 ≤ P_Γ →
            (∀ i : Fin d,
              Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                phasePartialDeriv α 0
                    (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
                  (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                    (guoBasis d ⟨d + 1, by omega⟩) q.1 * dualZetaC d i q.2))
                (volume.prod volume) ∧
              |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                phasePartialDeriv α 0
                    (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
                  (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
                    (guoBasis d ⟨d + 1, by omega⟩) q.1 * dualZetaC d i q.2)| ≤
                KΓC i * P_Γ * Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t)))) →
            (∀ i j : Fin d,
              Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                phasePartialDeriv α 0
                    (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
                  (macroStrain d α (h t) i j q.1 * dualZetaB d i j q.2))
                (volume.prod volume) ∧
              |∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
                phasePartialDeriv α 0
                    (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
                  (macroStrain d α (h t) i j q.1 * dualZetaB d i j q.2)| ≤
                KΓB i j * P_Γ *
                  Real.sqrt (12 * macroGradSq d (phasePartialDeriv α 0 (h t)))) →
            ∃ Ds : ℝ, HasDerivWithinAt
                (fun s ↦ macroHypoSingle d (2 / kappaC d) ((d : ℝ) + 1) α (h s))
                Ds (Set.Icc (0 : ℝ) T) t ∧
              Ds ≤ -(1 / 4 : ℝ) * macroGradSq d (phasePartialDeriv α 0 (h t)) +
                C_diss * phaseZeroDissSq d γ b m (h t) + C_Γ * P_Γ ^ 2 := by
  let wC : ℝ := 2 / kappaC d
  let wB : ℝ := (d : ℝ) + 1
  have hk_pos : 0 < kappaC d := kappaC_pos hd
  have hwC_pos : 0 < wC := div_pos zero_lt_two hk_pos
  have hwB_pos : 0 < wB := by positivity
  obtain ⟨Kc, hKc_nn, hKc⟩ := hasDerivWithinAt_macroCrossC_single hd hm1 hγ₀ hγ₁ hb α hα
  obtain ⟨Kb, hKb_nn, hKb⟩ := hasDerivWithinAt_macroCrossB_single hd hm1 hγ₀ hγ₁ hb α hα
  obtain ⟨Ka, hKa_nn, hKa⟩ := hasDerivWithinAt_macroCrossA_single hd hm1 hγ₀ hγ₁ hb α hα
  let K_lin : ℝ := wC * Kc + wB * Kb + Ka
  let K_Γ : ℝ := wC * (∑ i : Fin d, KΓC i) +
    wB * Real.sqrt 12 * (∑ i : Fin d, ∑ j : Fin d, KΓB i j)
  have hK_lin_nn : 0 ≤ K_lin :=
    add_nonneg (add_nonneg (mul_nonneg hwC_pos.le hKc_nn) (mul_nonneg hwB_pos.le hKb_nn)) hKa_nn
  have hK_Γ_nn : 0 ≤ K_Γ := add_nonneg
    (mul_nonneg hwC_pos.le (Finset.sum_nonneg fun i _ ↦ hKΓC_nn i))
    (mul_nonneg (mul_nonneg hwB_pos.le (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hKΓB_nn i j))
  let C_diss : ℝ := 2 * K_lin ^ 2 + K_lin
  let C_Γ : ℝ := 2 * K_Γ ^ 2
  refine ⟨C_diss, C_Γ, by positivity, by positivity,
    fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {T h} hs {t} ht {P_Γ} hP_nn hΓC hΓB ↦ ?_⟩
  obtain ⟨Dc, hDc, hDc_le⟩ := hKc hθ_m hθ_bd hθ_rad hs ht (fun i ↦ (hΓC i).1)
  obtain ⟨Db, hDb, hDb_le⟩ := hKb hθ_m hθ_bd hθ_rad hs ht (fun i j ↦ (hΓB i j).1)
  obtain ⟨Da, hDa, hDa_le⟩ := hKa hθ_m hθ_bd hθ_rad hs ht
  have hfun_eq : (fun s ↦ macroHypoSingle d wC wB α (h s)) =
      fun s ↦ wC * macroCrossC d α (h s) + wB * macroCrossB d α (h s) +
        macroCrossA d α (h s) := funext fun s ↦ macroHypoSingle_def d wC wB α (h s)
  rw [hfun_eq]
  refine ⟨wC * Dc + wB * Db + Da,
    ((hDc.const_mul wC).add (hDb.const_mul wB)).add hDa, ?_⟩
  let Hα := phasePartialDeriv α 0 (h t)
  have hHα_ord : 1 + (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ m + 1 := by
    simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
  have hHα_bdd1 : HasPhaseBoundedDerivs d 1 Hα :=
    ((hs.hasPhaseBoundedDerivs ht (m + 1)).of_le hHα_ord).phasePartialDeriv_bdd α 0
  let gradA : ℝ := ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
    (torusOnlyDeriv i (macroA d Hα) x) ^ 2
  let gradB : ℝ := ∑ i : Fin d, ∑ j : Fin d, ∫ x : UnitAddTorus (Fin d),
    (torusOnlyDeriv i (macroB d Hα j) x) ^ 2
  let gradC : ℝ := ∑ i : Fin d, ∫ x : UnitAddTorus (Fin d),
    (torusOnlyDeriv i (macroC d Hα) x) ^ 2
  have hgradA_nn : 0 ≤ gradA :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hgradB_nn : 0 ≤ gradB := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hgradC_nn : 0 ≤ gradC :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hgrad_split : macroGradSq d Hα = gradA + gradB + gradC :=
    macroGradSq_eq_split hHα_bdd1
  have hΓC_sum : (∑ i : Fin d, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        phasePartialDeriv α 0
            (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
          (macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
            (guoBasis d ⟨d + 1, by omega⟩) q.1 * dualZetaC d i q.2)) ≤
      (∑ i : Fin d, KΓC i) * P_Γ * Real.sqrt (macroGradSq d Hα) := by
    calc (∑ i : Fin d, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), _)
        ≤ ∑ i : Fin d, KΓC i * P_Γ * Real.sqrt (macroGradSq d Hα) :=
          Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hΓC i).2
      _ = (∑ i : Fin d, KΓC i) * P_Γ * Real.sqrt (macroGradSq d Hα) := by
          simp only [← Finset.sum_mul]
  have hΓB_sum : (∑ i : Fin d, ∑ j : Fin d,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          phasePartialDeriv α 0
              (fun y w ↦ guoGammaWith d γ b θ (h t y) (h t y) w) q.1 q.2 *
            (macroStrain d α (h t) i j q.1 * dualZetaB d i j q.2)) ≤
      Real.sqrt 12 * (∑ i : Fin d, ∑ j : Fin d, KΓB i j) * P_Γ *
        Real.sqrt (macroGradSq d Hα) := by
    have hsq12 : Real.sqrt (12 * macroGradSq d Hα) =
        Real.sqrt 12 * Real.sqrt (macroGradSq d Hα) :=
      Real.sqrt_mul (by norm_num) _
    calc (∑ i : Fin d, ∑ j : Fin d,
            ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), _)
        ≤ ∑ i : Fin d, ∑ j : Fin d, KΓB i j * P_Γ *
            (Real.sqrt 12 * Real.sqrt (macroGradSq d Hα)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [← hsq12]
            exact (le_abs_self _).trans (hΓB i j).2
      _ = Real.sqrt 12 * (∑ i : Fin d, ∑ j : Fin d, KΓB i j) * P_Γ *
            Real.sqrt (macroGradSq d Hα) := by
          simp only [← Finset.sum_mul]; ring
  have hwDc : wC * Dc ≤ wC * (-kappaC d * gradC) +
      (wC * Kc) * (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
        Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
      (wC * ∑ i : Fin d, KΓC i) * P_Γ * Real.sqrt (macroGradSq d Hα) := by
    have h1 := mul_le_mul_of_nonneg_left hDc_le hwC_pos.le
    dsimp only [gradC, Hα] at h1 ⊢
    nlinarith [hΓC_sum]
  have hwDb : wB * Db ≤ wB * (-2 * gradB) +
      (wB * Kb) * (Real.sqrt (macroGradSq d Hα) + Real.sqrt (phaseZeroDissSq d γ b m (h t))) *
        Real.sqrt (phaseZeroDissSq d γ b m (h t)) +
      (wB * Real.sqrt 12 * ∑ i : Fin d, ∑ j : Fin d, KΓB i j) * P_Γ *
        Real.sqrt (macroGradSq d Hα) := by
    have h1 := mul_le_mul_of_nonneg_left hDb_le hwB_pos.le
    dsimp only [gradB, Hα] at h1 ⊢
    nlinarith [hΓB_sum]
  have hmain_coeff : wC * (-kappaC d * gradC) + wB * (-2 * gradB) +
        (-(1 / 2 : ℝ) * gradA + (1 / 2 : ℝ) * gradC + (d : ℝ) * gradB) ≤
      -(1 / 2 : ℝ) * macroGradSq d Hα := by
    have hwCk : wC * kappaC d = 2 := div_mul_cancel₀ 2 hk_pos.ne'
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlin : wC * (-kappaC d * gradC) + wB * (-2 * gradB) +
        (-(1 / 2 : ℝ) * gradA + (1 / 2 : ℝ) * gradC + (d : ℝ) * gradB) =
        -(1 / 2 : ℝ) * gradA - ((d : ℝ) + 2) * gradB - (3 / 2 : ℝ) * gradC := by
      calc wC * (-kappaC d * gradC) + wB * (-2 * gradB) +
            (-(1 / 2 : ℝ) * gradA + (1 / 2 : ℝ) * gradC + (d : ℝ) * gradB)
          = -(wC * kappaC d) * gradC + ((d : ℝ) + 1) * (-2 * gradB) +
              (-(1 / 2 : ℝ) * gradA + (1 / 2 : ℝ) * gradC + (d : ℝ) * gradB) := by
            dsimp only [wB]; ring
        _ = -2 * gradC + ((d : ℝ) + 1) * (-2 * gradB) +
              (-(1 / 2 : ℝ) * gradA + (1 / 2 : ℝ) * gradC + (d : ℝ) * gradB) := by rw [hwCk]
        _ = -(1 / 2 : ℝ) * gradA - ((d : ℝ) + 2) * gradB - (3 / 2 : ℝ) * gradC := by ring
    rw [hlin, hgrad_split]
    linarith [hgradA_nn, hgradB_nn, hgradC_nn,
      mul_le_mul_of_nonneg_right hd2 hgradB_nn]
  let G := macroGradSq d Hα
  let D := phaseZeroDissSq d γ b m (h t)
  have hG_nn : 0 ≤ G := macroGradSq_nonneg d Hα
  have hD_nn : 0 ≤ D := phaseZeroDissSq_nonneg hd hγ₀ hγ₁ hb m (h t)
  have hlin_abs : K_lin * (Real.sqrt G + Real.sqrt D) * Real.sqrt D ≤
      (1 / 8 : ℝ) * G + C_diss * D := by
    have hsq1 : (Real.sqrt G) ^ 2 = G := Real.sq_sqrt hG_nn
    have hsq2 : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD_nn
    have hyoung : 0 ≤ (Real.sqrt G - 4 * K_lin * Real.sqrt D) ^ 2 := sq_nonneg _
    have hmul : K_lin * Real.sqrt G * Real.sqrt D ≤ (1 / 8 : ℝ) * G + 2 * K_lin ^ 2 * D := by
      have hexp : (Real.sqrt G - 4 * K_lin * Real.sqrt D) ^ 2 =
          (Real.sqrt G) ^ 2 - 8 * (K_lin * Real.sqrt G * Real.sqrt D) +
            16 * K_lin ^ 2 * (Real.sqrt D) ^ 2 := by ring
      rw [hexp, hsq1, hsq2] at hyoung
      linarith
    calc K_lin * (Real.sqrt G + Real.sqrt D) * Real.sqrt D
        = K_lin * Real.sqrt G * Real.sqrt D + K_lin * (Real.sqrt D) ^ 2 := by ring
      _ ≤ ((1 / 8 : ℝ) * G + 2 * K_lin ^ 2 * D) + K_lin * D := by rw [hsq2]; linarith
      _ = (1 / 8 : ℝ) * G + C_diss * D := by dsimp only [C_diss]; ring
  have hΓ_abs : K_Γ * P_Γ * Real.sqrt G ≤ (1 / 8 : ℝ) * G + C_Γ * P_Γ ^ 2 := by
    have hsq1 : (Real.sqrt G) ^ 2 = G := Real.sq_sqrt hG_nn
    have hyoung : 0 ≤ (Real.sqrt G - 4 * K_Γ * P_Γ) ^ 2 := sq_nonneg _
    have hexp : (Real.sqrt G - 4 * K_Γ * P_Γ) ^ 2 =
        (Real.sqrt G) ^ 2 - 8 * (K_Γ * P_Γ * Real.sqrt G) + 16 * K_Γ ^ 2 * P_Γ ^ 2 := by ring
    rw [hexp, hsq1] at hyoung
    dsimp only [C_Γ]
    linarith
  have hsum_dc : wC * Dc + wB * Db + Da ≤
      (wC * (-kappaC d * gradC) + wB * (-2 * gradB) +
        (-(1 / 2 : ℝ) * gradA + (1 / 2 : ℝ) * gradC + (d : ℝ) * gradB)) +
      K_lin * (Real.sqrt G + Real.sqrt D) * Real.sqrt D + K_Γ * P_Γ * Real.sqrt G := by
    have hr1 : wC * (-kappaC d * gradC) + wB * (-2 * gradB) +
          (-(1 / 2 : ℝ) * gradA + (1 / 2 : ℝ) * gradC + (d : ℝ) * gradB) +
          K_lin * (Real.sqrt G + Real.sqrt D) * Real.sqrt D + K_Γ * P_Γ * Real.sqrt G =
        (wC * (-kappaC d * gradC) + (wC * Kc) * (Real.sqrt G + Real.sqrt D) * Real.sqrt D +
          (wC * ∑ i : Fin d, KΓC i) * P_Γ * Real.sqrt G) +
        (wB * (-2 * gradB) + (wB * Kb) * (Real.sqrt G + Real.sqrt D) * Real.sqrt D +
          (wB * Real.sqrt 12 * ∑ i : Fin d, ∑ j : Fin d, KΓB i j) * P_Γ * Real.sqrt G) +
        (-(1 / 2 : ℝ) * gradA + (1 / 2 : ℝ) * gradC + (d : ℝ) * gradB +
          Ka * (Real.sqrt G + Real.sqrt D) * Real.sqrt D) := by
      dsimp only [K_lin, K_Γ]; ring
    rw [hr1]
    have hDa' : Da ≤ -(1 / 2 : ℝ) * gradA + (1 / 2 : ℝ) * gradC + (d : ℝ) * gradB +
        Ka * (Real.sqrt G + Real.sqrt D) * Real.sqrt D := hDa_le
    linarith [hwDc, hwDb, hDa']
  calc wC * Dc + wB * Db + Da
      ≤ -(1 / 2 : ℝ) * G + ((1 / 8 : ℝ) * G + C_diss * D) +
          ((1 / 8 : ℝ) * G + C_Γ * P_Γ ^ 2) := by
        linarith [hsum_dc, hmain_coeff, hlin_abs, hΓ_abs]
    _ = -(1 / 4 : ℝ) * G + C_diss * D + C_Γ * P_Γ ^ 2 := by ring

lemma hasDerivWithinAt_macroHypoFunc_H_N {d N : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_diss C_Γ : ℝ, 0 ≤ C_diss ∧ 0 ≤ C_Γ ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        ∀ {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsGuoApproxPdeSolOn d γ b θ T h →
          ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
            ∃ D : ℝ, HasDerivWithinAt
                (fun s ↦ macroHypoFunc d N (2 / kappaC d) ((d : ℝ) + 1) (h s))
                D (Set.Icc (0 : ℝ) T) t ∧
              D ≤ -(1 / 4 : ℝ) * macroGradTotal d N (h t) +
                C_diss * phaseZeroDissSq d γ b N (h t) +
                C_Γ * (max Mθ 0) ^ 2 * phaseNormSq d N (h t) *
                  phaseNuNormSq d γ b N (h t) := by
  have hN1 : 1 ≤ N := by omega
  have hper : ∀ α ∈ torusMultiIndices d (N - 1),
      ∃ C_d C_g : ℝ, 0 ≤ C_d ∧ 0 ≤ C_g ∧
        ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
          ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
          (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
            ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
          ∀ {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
            IsGuoApproxPdeSolOn d γ b θ T h →
            ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
              ∃ Ds : ℝ, HasDerivWithinAt
                  (fun s ↦ macroHypoSingle d (2 / kappaC d) ((d : ℝ) + 1) α (h s))
                  Ds (Set.Icc (0 : ℝ) T) t ∧
                Ds ≤ -(1 / 4 : ℝ) * macroGradSq d (phasePartialDeriv α 0 (h t)) +
                  C_d * phaseZeroDissSq d γ b N (h t) +
                  C_g * (max Mθ 0) ^ 2 * phaseNormSq d N (h t) *
                    phaseNuNormSq d γ b N (h t) := by
    intro α hα
    have hα_le : ∑ k, α k ≤ N - 1 := mem_torusMultiIndices.mp hα
    have hα_N : ∑ k, α k ≤ N := by omega
    choose KΓC hKΓC_nn hKΓC using fun i : Fin d ↦
      gamma_torus_pairing_le_H_N hd hN hγ₀ hγ₁ hb α hα_N (measurable_dualZetaC d i)
        (dualZetaC_abs_le_qM d i).choose_spec.2
    choose KΓB hKΓB_nn hKΓB using fun i j : Fin d ↦
      gamma_torus_pairing_le_H_N hd hN hγ₀ hγ₁ hb α hα_N (measurable_dualZetaB d i j)
        (dualZetaB_abs_le_qM d i j).choose_spec.2
    obtain ⟨C_d, C_g, hCd_nn, hCg_nn, hsingle⟩ :=
      hasDerivWithinAt_macroHypoSingle_gen hd hN1 hγ₀ hγ₁ hb α hα_le
        KΓC hKΓC_nn KΓB hKΓB_nn
    refine ⟨C_d, C_g, hCd_nn, hCg_nn,
      fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {T h} hs {t} ht ↦ ?_⟩
    have hh_sm := hs.smooth t ht
    have hh_fin := hs.enorm_fin t ht
    have hh_nu : HasPhaseNuNorm d γ b N (h t) := hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht N
    have hbdd_N1 : HasPhaseBoundedDerivs d (∑ k, α k + 2) (h t) :=
      (hs.hasPhaseBoundedDerivs ht (N + 1)).of_le (by omega)
    have hHα_ord : 1 + (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 2 := by
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
    have hHα_bdd1 : HasPhaseBoundedDerivs d 1 (phasePartialDeriv α 0 (h t)) :=
      (hbdd_N1.of_le hHα_ord).phasePartialDeriv_bdd α 0
    let P_Γ : ℝ := max Mθ 0 * Real.sqrt (phaseNormSq d N (h t)) *
      Real.sqrt (phaseNuNormSq d γ b N (h t))
    have hP_nn : 0 ≤ P_Γ := mul_nonneg (mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
    obtain ⟨Ds, hDs, hDs_le⟩ := hsingle hθ_m hθ_bd hθ_rad hs ht hP_nn
      (fun i ↦ by
        let u := fun x : UnitAddTorus (Fin d) ↦
          macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
            (guoBasis d ⟨d + 1, by omega⟩) x
        have hu_cont : Continuous u :=
          continuous_macroCoord_add_single hbdd_N1 i ⟨d + 1, by omega⟩
        have hu_sq_int : Integrable (fun x ↦ (u x) ^ 2) volume :=
          (hu_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hu_eq : u = torusOnlyDeriv i (macroC d (phasePartialDeriv α 0 (h t))) := by
          obtain ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
          exact funext fun x ↦ macroPairing_add_single_eq_torusOnlyDeriv hbdd_N1
            (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable hbd i x
        have hu_le : (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) ≤
            macroGradSq d (phasePartialDeriv α 0 (h t)) := by
          rw [hu_eq, macroGradSq_eq_split hHα_bdd1]
          have h1 : (∫ x, (torusOnlyDeriv i (macroC d (phasePartialDeriv α 0 (h t))) x) ^ 2) ≤
              ∑ r : Fin d, ∫ x,
                (torusOnlyDeriv r (macroC d (phasePartialDeriv α 0 (h t))) x) ^ 2 :=
            Finset.single_le_sum (f := fun r : Fin d ↦
                ∫ x, (torusOnlyDeriv r (macroC d (phasePartialDeriv α 0 (h t))) x) ^ 2)
              (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
          have ha_nn : 0 ≤ ∑ r : Fin d,
              ∫ x, (torusOnlyDeriv r (macroA d (phasePartialDeriv α 0 (h t))) x) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
          have hb_nn : 0 ≤ ∑ r : Fin d, ∑ j : Fin d,
              ∫ x, (torusOnlyDeriv r (macroB d (phasePartialDeriv α 0 (h t)) j) x) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              integral_nonneg fun _ ↦ sq_nonneg _
          linarith
        obtain ⟨hInt, hBd⟩ := hKΓC i hθ_m hθ_bd hh_sm hh_fin hh_nu
          hu_cont.measurable hu_sq_int
        refine ⟨hInt, hBd.trans ?_⟩
        calc KΓC i * max Mθ 0 * Real.sqrt (phaseNormSq d _ (h t)) *
              Real.sqrt (phaseNuNormSq d γ b _ (h t)) * Real.sqrt (∫ x, (u x) ^ 2)
            = (KΓC i * P_Γ) * Real.sqrt (∫ x, (u x) ^ 2) := by
              dsimp only [P_Γ]; ring
          _ ≤ (KΓC i * P_Γ) * Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_le)
                (mul_nonneg (hKΓC_nn i) hP_nn))
      (fun i j ↦ by
        have hu_cont : Continuous (macroStrain d α (h t) i j) :=
          continuous_macroStrain hbdd_N1 i j
        have hu_sq_int : Integrable (fun x ↦ (macroStrain d α (h t) i j x) ^ 2) volume :=
          (hu_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hu_le := integral_macroStrain_sq_le_macroGradSq hd hbdd_N1 i j
        obtain ⟨hInt, hBd⟩ := hKΓB i j hθ_m hθ_bd hh_sm hh_fin hh_nu
          hu_cont.measurable hu_sq_int
        refine ⟨hInt, hBd.trans ?_⟩
        calc KΓB i j * max Mθ 0 * Real.sqrt (phaseNormSq d _ (h t)) *
              Real.sqrt (phaseNuNormSq d γ b _ (h t)) *
              Real.sqrt (∫ x, (macroStrain d α (h t) i j x) ^ 2)
            = (KΓB i j * P_Γ) *
                Real.sqrt (∫ x, (macroStrain d α (h t) i j x) ^ 2) := by
              dsimp only [P_Γ]; ring
          _ ≤ (KΓB i j * P_Γ) *
                Real.sqrt (12 * macroGradSq d (phasePartialDeriv α 0 (h t))) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_le)
                (mul_nonneg (hKΓB_nn i j) hP_nn))
    refine ⟨Ds, hDs, hDs_le.trans_eq ?_⟩
    have hP_sq : P_Γ ^ 2 = (max Mθ 0) ^ 2 * phaseNormSq d N (h t) *
        phaseNuNormSq d γ b N (h t) := by
      dsimp only [P_Γ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (phaseNormSq_nonneg d N (h t)),
        Real.sq_sqrt (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb N (h t))]
    rw [hP_sq]
    ring
  choose C_d C_g hCd_nn hCg_nn hper_spec using fun α : {a // a ∈ torusMultiIndices d (N - 1)} ↦
    hper α.1 α.2
  let C_diss : ℝ := ∑ α ∈ (torusMultiIndices d (N - 1)).attach, C_d α
  let C_Γ : ℝ := ∑ α ∈ (torusMultiIndices d (N - 1)).attach, C_g α
  refine ⟨C_diss, C_Γ, Finset.sum_nonneg fun α _ ↦ hCd_nn α,
    Finset.sum_nonneg fun α _ ↦ hCg_nn α,
    fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {T h} hs {t} ht ↦ ?_⟩
  choose Ds hDs hDs_le using fun α : {a // a ∈ torusMultiIndices d (N - 1)} ↦
    hper_spec α hθ_m hθ_bd hθ_rad hs ht
  have hfun_eq : (fun s ↦ macroHypoFunc d N (2 / kappaC d) ((d : ℝ) + 1) (h s)) =
      fun s ↦ ∑ α ∈ (torusMultiIndices d (N - 1)).attach,
        macroHypoSingle d (2 / kappaC d) ((d : ℝ) + 1) α.1 (h s) := by
    ext s
    rw [macroHypoFunc_def, Finset.sum_attach (torusMultiIndices d (N - 1))
      (fun α ↦ macroHypoSingle d (2 / kappaC d) ((d : ℝ) + 1) α (h s))]
  rw [hfun_eq]
  refine ⟨∑ α ∈ (torusMultiIndices d (N - 1)).attach, Ds α,
    hasDerivWithinAt_finset_sum_diff _ (fun α _ ↦ hDs α), ?_⟩
  have hsum := Finset.sum_le_sum (s := (torusMultiIndices d (N - 1)).attach)
    fun α _ ↦ hDs_le α
  refine hsum.trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, neg_mul,
    Finset.sum_neg_distrib]
  have hgrad_sum : (∑ x ∈ (torusMultiIndices d (N - 1)).attach,
        macroGradSq d (phasePartialDeriv x.1 0 (h t))) = macroGradTotal d N (h t) := by
    rw [macroGradTotal_def, Finset.sum_attach (torusMultiIndices d (N - 1))
      (fun α ↦ macroGradSq d (phasePartialDeriv α 0 (h t)))]
  rw [hgrad_sum]

lemma hasDerivWithinAt_macroHypoFunc_tame {d N m : ℕ} (hd : 2 ≤ d) (hN : d + 2 ≤ N)
    (hm : N + 1 ≤ m) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_diss C_Γ : ℝ, 0 ≤ C_diss ∧ 0 ≤ C_Γ ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
        ∀ {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          IsGuoApproxPdeSolOn d γ b θ T h →
          ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
            ∃ D : ℝ, HasDerivWithinAt
                (fun s ↦ macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) (h s))
                D (Set.Icc (0 : ℝ) T) t ∧
              D ≤ -(1 / 4 : ℝ) * macroGradTotal d m (h t) +
                C_diss * phaseZeroDissSq d γ b m (h t) +
                C_Γ * (max Mθ 0) ^ 2 * phaseNormSq d (m - 1) (h t) *
                  phaseNuNormSq d γ b (m - 1) (h t) := by
  have hm1 : 1 ≤ m := by omega
  have hper : ∀ α ∈ torusMultiIndices d (m - 1),
      ∃ C_d C_g : ℝ, 0 ≤ C_d ∧ 0 ≤ C_g ∧
        ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
          ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
          (∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
            ‖w₁‖ = ‖w₂‖ → θ w₁ = θ w₂) →
          ∀ {T : ℝ} {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
            IsGuoApproxPdeSolOn d γ b θ T h →
            ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) T →
              ∃ Ds : ℝ, HasDerivWithinAt
                  (fun s ↦ macroHypoSingle d (2 / kappaC d) ((d : ℝ) + 1) α (h s))
                  Ds (Set.Icc (0 : ℝ) T) t ∧
                Ds ≤ -(1 / 4 : ℝ) * macroGradSq d (phasePartialDeriv α 0 (h t)) +
                  C_d * phaseZeroDissSq d γ b m (h t) +
                  C_g * (max Mθ 0) ^ 2 * phaseNormSq d (m - 1) (h t) *
                    phaseNuNormSq d γ b (m - 1) (h t) := by
    intro α hα
    have hα_le : ∑ k, α k ≤ m - 1 := mem_torusMultiIndices.mp hα
    choose KΓC hKΓC_nn hKΓC using fun i : Fin d ↦
      gamma_torus_pairing_le_tame hd hN hm hγ₀ hγ₁ hb α hα_le (measurable_dualZetaC d i)
        (dualZetaC_abs_le_qM d i).choose_spec.2
    choose KΓB hKΓB_nn hKΓB using fun i j : Fin d ↦
      gamma_torus_pairing_le_tame hd hN hm hγ₀ hγ₁ hb α hα_le (measurable_dualZetaB d i j)
        (dualZetaB_abs_le_qM d i j).choose_spec.2
    obtain ⟨C_d, C_g, hCd_nn, hCg_nn, hsingle⟩ :=
      hasDerivWithinAt_macroHypoSingle_gen hd hm1 hγ₀ hγ₁ hb α hα_le
        KΓC hKΓC_nn KΓB hKΓB_nn
    refine ⟨C_d, C_g, hCd_nn, hCg_nn,
      fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {T h} hs {t} ht ↦ ?_⟩
    have hh_sm := hs.smooth t ht
    have hh_fin := hs.enorm_fin t ht
    have hh_nu : HasPhaseNuNorm d γ b (m - 1) (h t) :=
      hs.hasPhaseNuNorm hd hγ₀ hγ₁ hb ht (m - 1)
    have hbdd_m1 : HasPhaseBoundedDerivs d (∑ k, α k + 2) (h t) :=
      (hs.hasPhaseBoundedDerivs ht (m + 1)).of_le (by omega)
    have hHα_ord : 1 + (∑ k, α k + ∑ k, (0 : Fin d → ℕ) k) + 1 ≤ ∑ k, α k + 2 := by
      simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]; omega
    have hHα_bdd1 : HasPhaseBoundedDerivs d 1 (phasePartialDeriv α 0 (h t)) :=
      (hbdd_m1.of_le hHα_ord).phasePartialDeriv_bdd α 0
    let P_Γ : ℝ := max Mθ 0 * Real.sqrt (phaseNormSq d (m - 1) (h t)) *
      Real.sqrt (phaseNuNormSq d γ b (m - 1) (h t))
    have hP_nn : 0 ≤ P_Γ := mul_nonneg (mul_nonneg (le_max_right _ _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
    obtain ⟨Ds, hDs, hDs_le⟩ := hsingle hθ_m hθ_bd hθ_rad hs ht hP_nn
      (fun i ↦ by
        let u := fun x : UnitAddTorus (Fin d) ↦
          macroPairing d (phasePartialDeriv (α + Pi.single i 1) 0 (h t))
            (guoBasis d ⟨d + 1, by omega⟩) x
        have hu_cont : Continuous u :=
          continuous_macroCoord_add_single hbdd_m1 i ⟨d + 1, by omega⟩
        have hu_sq_int : Integrable (fun x ↦ (u x) ^ 2) volume :=
          (hu_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hu_eq : u = torusOnlyDeriv i (macroC d (phasePartialDeriv α 0 (h t))) := by
          obtain ⟨_, _, hbd⟩ := guoBasis_abs_le_qM d ⟨d + 1, by omega⟩
          exact funext fun x ↦ macroPairing_add_single_eq_torusOnlyDeriv hbdd_m1
            (measurable_guoBasis d ⟨d + 1, by omega⟩).aestronglyMeasurable hbd i x
        have hu_le : (∫ x : UnitAddTorus (Fin d), (u x) ^ 2) ≤
            macroGradSq d (phasePartialDeriv α 0 (h t)) := by
          rw [hu_eq, macroGradSq_eq_split hHα_bdd1]
          have h1 : (∫ x, (torusOnlyDeriv i (macroC d (phasePartialDeriv α 0 (h t))) x) ^ 2) ≤
              ∑ r : Fin d, ∫ x,
                (torusOnlyDeriv r (macroC d (phasePartialDeriv α 0 (h t))) x) ^ 2 :=
            Finset.single_le_sum (f := fun r : Fin d ↦
                ∫ x, (torusOnlyDeriv r (macroC d (phasePartialDeriv α 0 (h t))) x) ^ 2)
              (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (Finset.mem_univ i)
          have ha_nn : 0 ≤ ∑ r : Fin d,
              ∫ x, (torusOnlyDeriv r (macroA d (phasePartialDeriv α 0 (h t))) x) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
          have hb_nn : 0 ≤ ∑ r : Fin d, ∑ j : Fin d,
              ∫ x, (torusOnlyDeriv r (macroB d (phasePartialDeriv α 0 (h t)) j) x) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
              integral_nonneg fun _ ↦ sq_nonneg _
          linarith
        obtain ⟨hInt, hBd⟩ := hKΓC i hθ_m hθ_bd hh_sm hh_fin hh_nu
          hu_cont.measurable hu_sq_int
        refine ⟨hInt, hBd.trans ?_⟩
        calc KΓC i * max Mθ 0 * Real.sqrt (phaseNormSq d _ (h t)) *
              Real.sqrt (phaseNuNormSq d γ b _ (h t)) * Real.sqrt (∫ x, (u x) ^ 2)
            = (KΓC i * P_Γ) * Real.sqrt (∫ x, (u x) ^ 2) := by
              dsimp only [P_Γ]; ring
          _ ≤ (KΓC i * P_Γ) * Real.sqrt (macroGradSq d (phasePartialDeriv α 0 (h t))) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_le)
                (mul_nonneg (hKΓC_nn i) hP_nn))
      (fun i j ↦ by
        have hu_cont : Continuous (macroStrain d α (h t) i j) :=
          continuous_macroStrain hbdd_m1 i j
        have hu_sq_int : Integrable (fun x ↦ (macroStrain d α (h t) i j x) ^ 2) volume :=
          (hu_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hu_le := integral_macroStrain_sq_le_macroGradSq hd hbdd_m1 i j
        obtain ⟨hInt, hBd⟩ := hKΓB i j hθ_m hθ_bd hh_sm hh_fin hh_nu
          hu_cont.measurable hu_sq_int
        refine ⟨hInt, hBd.trans ?_⟩
        calc KΓB i j * max Mθ 0 * Real.sqrt (phaseNormSq d _ (h t)) *
              Real.sqrt (phaseNuNormSq d γ b _ (h t)) *
              Real.sqrt (∫ x, (macroStrain d α (h t) i j x) ^ 2)
            = (KΓB i j * P_Γ) *
                Real.sqrt (∫ x, (macroStrain d α (h t) i j x) ^ 2) := by
              dsimp only [P_Γ]; ring
          _ ≤ (KΓB i j * P_Γ) *
                Real.sqrt (12 * macroGradSq d (phasePartialDeriv α 0 (h t))) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu_le)
                (mul_nonneg (hKΓB_nn i j) hP_nn))
    refine ⟨Ds, hDs, hDs_le.trans_eq ?_⟩
    have hP_sq : P_Γ ^ 2 = (max Mθ 0) ^ 2 * phaseNormSq d (m - 1) (h t) *
        phaseNuNormSq d γ b (m - 1) (h t) := by
      dsimp only [P_Γ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (phaseNormSq_nonneg d (m - 1) (h t)),
        Real.sq_sqrt (phaseNuNormSq_nonneg hd hγ₀ hγ₁ hb (m - 1) (h t))]
    rw [hP_sq]
    ring
  choose C_d C_g hCd_nn hCg_nn hper_spec using fun α : {a // a ∈ torusMultiIndices d (m - 1)} ↦
    hper α.1 α.2
  let C_diss : ℝ := ∑ α ∈ (torusMultiIndices d (m - 1)).attach, C_d α
  let C_Γ : ℝ := ∑ α ∈ (torusMultiIndices d (m - 1)).attach, C_g α
  refine ⟨C_diss, C_Γ, Finset.sum_nonneg fun α _ ↦ hCd_nn α,
    Finset.sum_nonneg fun α _ ↦ hCg_nn α,
    fun {θ} hθ_m {Mθ} hθ_bd hθ_rad {T h} hs {t} ht ↦ ?_⟩
  choose Ds hDs hDs_le using fun α : {a // a ∈ torusMultiIndices d (m - 1)} ↦
    hper_spec α hθ_m hθ_bd hθ_rad hs ht
  have hfun_eq : (fun s ↦ macroHypoFunc d m (2 / kappaC d) ((d : ℝ) + 1) (h s)) =
      fun s ↦ ∑ α ∈ (torusMultiIndices d (m - 1)).attach,
        macroHypoSingle d (2 / kappaC d) ((d : ℝ) + 1) α.1 (h s) := by
    ext s
    rw [macroHypoFunc_def, Finset.sum_attach (torusMultiIndices d (m - 1))
      (fun α ↦ macroHypoSingle d (2 / kappaC d) ((d : ℝ) + 1) α (h s))]
  rw [hfun_eq]
  refine ⟨∑ α ∈ (torusMultiIndices d (m - 1)).attach, Ds α,
    hasDerivWithinAt_finset_sum_diff _ (fun α _ ↦ hDs α), ?_⟩
  have hsum := Finset.sum_le_sum (s := (torusMultiIndices d (m - 1)).attach)
    fun α _ ↦ hDs_le α
  refine hsum.trans_eq ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, neg_mul,
    Finset.sum_neg_distrib]
  have hgrad_sum : (∑ x ∈ (torusMultiIndices d (m - 1)).attach,
        macroGradSq d (phasePartialDeriv x.1 0 (h t))) = macroGradTotal d m (h t) := by
    rw [macroGradTotal_def, Finset.sum_attach (torusMultiIndices d (m - 1))
      (fun α ↦ macroGradSq d (phasePartialDeriv α 0 (h t)))]
  rw [hgrad_sum]

end MacroHypoFuncDiff

end MeasureTheory
