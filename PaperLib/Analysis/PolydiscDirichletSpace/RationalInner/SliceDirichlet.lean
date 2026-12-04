/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolydiscDirichletSpace.Interpolation
public import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.Basic
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.PolydiscDirichletSpace.BlaschkeDirichlet
import PaperLib.Analysis.PolydiscDirichletSpace.RationalInner.LevelSetHardy
import PaperLib.Analysis.PolydiscDirichletSpace.SliceZeroDist
import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.Abel
import PaperLib.Analysis.SeveralComplexVariables.MonomialSeries.CauchyTaylor
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyCore
import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardySpace
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Slice Parseval and Coordinate-Weight Dirichlet Membership for Rational Inner Functions

This module proves the coordinate-slice Parseval identity along one-dimensional Cauchy
integrals (`slice_parseval_rationalInner`) and deduces membership in the coordinate-weighted
polydisc Dirichlet space $\mathcal{D}_{(q; k)}(\mathbb{D}^n)$ from
$\partial_{z_k}\phi \in H^q(\mathbb{D}^n)$ for all $0 < q < \infty$, both for explicit
reduced reflections (`Complex.satisfiesPolydiscDirichletBound_coordWeight_of_partialDeriv_hardy`)
and representation-independently for any `IsRationalInner` function
(`Complex.IsRationalInner.satisfiesPolydiscDirichletBound_coordWeight_of_partialDeriv_hardy`).

## Main declarations

* `Complex.satisfiesPolydiscDirichletBound_coordWeight_of_partialDeriv_hardy`
* `Complex.IsRationalInner.satisfiesPolydiscDirichletBound_coordWeight_of_partialDeriv_hardy`
-/

public section

noncomputable section

open Filter MeasureTheory Metric MvPolynomial Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Complex

/-! ### Slice Parseval and $\mathcal{D}_{(q; k)}(\mathbb{D}^n)$ Membership -/

section SliceDirichlet

private lemma slice_coeff_cauchy_eq {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.closedBall (0 : ℂ) (1 / 2))) (ℓ : ℕ) :
    iteratedDeriv ℓ g 0 / ((ℓ.factorial : ℕ) : ℂ) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, 1 / 2), (w ^ (ℓ + 1))⁻¹ * g w := by
  have hc := hg.circleIntegral_one_div_sub_pow_smul ℓ
    (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  simp only [sub_zero, one_div, smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ from one_div 2, hc, ← mul_assoc]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfac : ((ℓ.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  field_simp [h2pi, hfac]

private lemma insertNth_monomial_split {m : ℕ} (k : Fin (m + 1)) (w : ℂ) (z' : Fin m → ℂ)
    (r_idx : ℕ) (ℓ' : Fin m → ℕ) :
    (∏ i : Fin (m + 1),
        Fin.insertNth (α := fun _ ↦ ℂ) k w z' i ^ Fin.insertNth k r_idx ℓ' i) =
      w ^ r_idx * ∏ j : Fin m, z' j ^ ℓ' j := by
  rw [Fin.prod_univ_succAbove _ k, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

private lemma slice_parseval_rationalInner {m : ℕ} (k : Fin (m + 1))
    {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) (ℓ_k : ℕ) :
    (∑' ℓ' : Fin m → ℕ,
      ‖holomorphicTaylorCoeff
        (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p) 0
        (Fin.insertNth k ℓ_k ℓ')‖ ^ 2) =
      (∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
        ENNReal.ofReal
          (‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ w in C(0, 1 / 2), (w ^ (ℓ_k + 1))⁻¹ *
              ((u : ℂ) * eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ'))
                (mvPolyReflect d p) /
                eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p)‖ ^ 2)
        ∂polydiscTorusMeasure m).toReal ∧
    Summable (fun ℓ' : Fin m → ℕ ↦
      ‖holomorphicTaylorCoeff
        (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p) 0
        (Fin.insertNth k ℓ_k ℓ')‖ ^ 2) ∧
    AEMeasurable (fun θ' : Fin m → AddCircle (1 : ℝ) ↦
      ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, 1 / 2), (w ^ (ℓ_k + 1))⁻¹ *
          ((u : ℂ) * eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ'))
            (mvPolyReflect d p) /
            eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p)‖ ^ 2)
      (polydiscTorusMeasure m) := by
  let q_poly := mvPolyReflect d p
  let φ : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ (u : ℂ) * eval z q_poly / eval z p
  have hφ_inn : IsRationalInner (m + 1) φ := isRationalInner_mvPolyReflect hd hp_nz u
  have hφ_diff : DifferentiableOn ℂ φ (unitPolydisc (m + 1)) := hφ_inn.differentiableOn
  have hφ_le : ∀ z ∈ unitPolydisc (m + 1), ‖φ z‖ ≤ 1 := fun z hz ↦ hφ_inn.norm_le_one hz
  let c_slice : (Fin m → ℕ) → ℂ := fun ℓ' ↦
    holomorphicTaylorCoeff φ 0 (Fin.insertNth k ℓ_k ℓ')
  let f_slice : (Fin m → ℂ) → ℂ := fun z' ↦
    ∑' ℓ' : Fin m → ℕ, (∏ j : Fin m, z' j ^ ℓ' j) * c_slice ℓ'
  have hc_bd : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ ℓ' : Fin m → ℕ,
      ‖(∏ j : Fin m, (r : ℂ) ^ ℓ' j) • c_slice ℓ'‖ ≤ (2 : ℝ) ^ ℓ_k := by
    intro r hr0 _ ℓ'
    let R_vec : Fin (m + 1) → ℝ := Fin.insertNth k (1 / 2 : ℝ) (fun _ ↦ r)
    have hR_pos : ∀ i, 0 < R_vec i := fun i ↦ by
      rcases eq_or_ne i k with rfl | hne
      · simp [R_vec]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp [R_vec, hr0]
    have hR_sub : (Set.univ.pi fun i ↦ Metric.closedBall (0 : ℂ) (R_vec i)) ⊆
        unitPolydisc (m + 1) := fun z hz ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
      have hi := mem_closedBall_zero_iff.mp (hz i trivial)
      rcases eq_or_ne i k with rfl | hne
      · simp only [R_vec, Fin.insertNth_apply_same] at hi; linarith
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
        simp only [R_vec, Fin.insertNth_apply_succAbove] at hi; linarith
    have hcauchy := norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc _) hφ_diff hR_pos hR_sub
      (fun ζ hζ ↦ hφ_le ζ (hR_sub fun i hi ↦ sphere_subset_closedBall (hζ i hi)))
      (Fin.insertNth k ℓ_k ℓ')
    have hR_inv : (∏ i : Fin (m + 1), (R_vec i)⁻¹ ^ (Fin.insertNth k ℓ_k ℓ' i)) =
        (2 : ℝ) ^ ℓ_k * ∏ j : Fin m, (r⁻¹) ^ ℓ' j := by
      rw [Fin.prod_univ_succAbove _ k]; simp [R_vec]
    rw [smul_eq_mul, norm_mul, norm_prod, Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_pow, Complex.norm_of_nonneg hr0.le]]
    calc (∏ j : Fin m, r ^ ℓ' j) * ‖c_slice ℓ'‖
        ≤ (∏ j : Fin m, r ^ ℓ' j) * ((1 : ℝ) * ((2 : ℝ) ^ ℓ_k * ∏ j : Fin m, (r⁻¹) ^ ℓ' j)) :=
          mul_le_mul_of_nonneg_left (hR_inv ▸ hcauchy)
            (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr0.le _)
      _ = (2 : ℝ) ^ ℓ_k * ∏ j : Fin m, (r * r⁻¹) ^ ℓ' j := by
          rw [one_mul, mul_comm ((2 : ℝ) ^ ℓ_k), ← mul_assoc, ← Finset.prod_mul_distrib]
          simp_rw [mul_pow]; ring
      _ = (2 : ℝ) ^ ℓ_k := by simp [mul_inv_cancel₀ hr0.ne']
  have hz_rad : ∀ {z' : Fin m → ℂ}, z' ∈ unitPolydisc m →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ j, ‖z' j‖ < r := fun {z'} hz' ↦ by
    rw [mem_unitPolydisc_iff] at hz'
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ⟨1 / 2, by norm_num, by norm_num, fun j ↦ Fin.elim0 j⟩
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
      let r₀ : ℝ := Finset.univ.sup' hne fun j ↦ ‖z' j‖
      have hr₀1 : r₀ < 1 := (Finset.sup'_lt_iff hne).mpr fun j _ ↦ hz' j
      have hr₀_nn : 0 ≤ r₀ := (norm_nonneg (z' ⟨0, hm_pos⟩)).trans
        (Finset.le_sup' (fun j : Fin m ↦ ‖z' j‖) (Finset.mem_univ ⟨0, hm_pos⟩))
      exact ⟨(r₀ + 1) / 2, by linarith, by linarith,
        fun j ↦ (Finset.le_sup' (fun i ↦ ‖z' i‖) (Finset.mem_univ j)).trans_lt (by linarith)⟩
  have hf_diff : DifferentiableOn ℂ f_slice (unitPolydisc m) := fun z' hz' ↦ by
    obtain ⟨r, hr0, hr1, hzr⟩ := hz_rad hz'
    refine ((differentiableOn_monomial_tsum_of_norm_smul_le (hc_bd hr0 hr1)).congr fun _ _ ↦ by
      simp [f_slice, smul_eq_mul]).differentiableAt ?_ |>.differentiableWithinAt
    exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_ball).mem_nhds fun j _ ↦ by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr0.le]; exact hzr j
  have hf_coeff : holomorphicTaylorCoeff f_slice 0 = c_slice :=
    (existsUnique_hasSum_monomial_of_isCompleteReinhardt ⟨0, zero_mem_unitPolydisc m⟩
      (isOpen_unitPolydisc m) (isCompleteReinhardt_unitPolydisc m) hf_diff).unique
      (fun _ hz' ↦ hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        (isOpen_unitPolydisc m) (isCompleteReinhardt_unitPolydisc m) hf_diff hz')
      fun z' hz' ↦ by
        obtain ⟨r, hr0, hr1, hzr⟩ := hz_rad hz'
        simpa only [f_slice, smul_eq_mul] using (summable_norm_monomial_of_norm_smul_le
          (w := fun _ : Fin m ↦ (r : ℂ)) (hc_bd hr0 hr1) fun j ↦ by
            rw [Complex.norm_of_nonneg hr0.le]; exact hzr j).of_norm.hasSum
  have hf_cauchy : ∀ z' ∈ unitPolydisc m,
      f_slice z' = (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, 1 / 2), (w ^ (ℓ_k + 1))⁻¹ * φ (Fin.insertNth k w z') := fun z' hz' ↦ by
    let g_z' : ℂ → ℂ := fun w ↦ φ (Fin.insertNth k w z')
    have hg_diff_ball : DifferentiableOn ℂ g_z' (Metric.ball (0 : ℂ) 1) :=
      hφ_diff.comp (differentiable_pi.mpr fun i ↦ by
        rcases eq_or_ne i k with rfl | hne
        · simpa only [Fin.insertNth_apply_same] using
            (differentiable_fun_id : Differentiable ℂ fun x : ℂ ↦ x)
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simpa only [Fin.insertNth_apply_succAbove] using
            differentiable_const _).differentiableOn
        fun w hw ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
          rcases eq_or_ne i k with rfl | hne
          · simpa using mem_ball_zero_iff.mp hw
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            simpa using mem_unitPolydisc_iff.mp hz' j
    suffices h_eq : iteratedDeriv ℓ_k g_z' 0 / ((ℓ_k.factorial : ℕ) : ℂ) = f_slice z' by
      rw [← h_eq, slice_coeff_cauchy_eq
        (hg_diff_ball.mono (closedBall_subset_ball (by norm_num))) ℓ_k]
    let d_seq : ℕ → ℂ := fun r_idx ↦
      ∑' ℓ' : Fin m → ℕ, (∏ j : Fin m, z' j ^ ℓ' j) *
        holomorphicTaylorCoeff φ 0 (Fin.insertNth k r_idx ℓ')
    have h_line_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun r_idx : ℕ ↦ w ^ r_idx * d_seq r_idx) (g_z' w) := fun w hw ↦ by
      have hwz : Fin.insertNth k w z' ∈ unitPolydisc (m + 1) :=
          mem_unitPolydisc_iff.mpr fun i ↦ by
        rcases eq_or_ne i k with rfl | hne
        · simpa using mem_ball_zero_iff.mp hw
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simpa using mem_unitPolydisc_iff.mp hz' j
      have hfull := hasSum_holomorphicTaylorCoeff_zero_of_isCompleteReinhardt
        (isOpen_unitPolydisc (m + 1)) (isCompleteReinhardt_unitPolydisc (m + 1)) hφ_diff hwz
      obtain ⟨r_b, hr_b0, hr_b1, hzr_b⟩ := hz_rad hz'
      let rw_b : ℝ := (‖w‖ + 1) / 2
      let R_full : Fin (m + 1) → ℝ := Fin.insertNth k rw_b (fun _ ↦ r_b)
      have hRf_pos : ∀ i, 0 < R_full i := fun i ↦ by
        rcases eq_or_ne i k with rfl | hne
        · dsimp [R_full, rw_b]; rw [Fin.insertNth_apply_same]; positivity
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne; simp [R_full, hr_b0]
      have hRf_sub : (Set.univ.pi fun i ↦ Metric.closedBall (0 : ℂ) (R_full i)) ⊆
          unitPolydisc (m + 1) := fun u_pt hu_pt ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
        have hi := mem_closedBall_zero_iff.mp (hu_pt i trivial)
        rcases eq_or_ne i k with rfl | hne
        · dsimp [R_full, rw_b] at hi; rw [Fin.insertNth_apply_same] at hi
          linarith [mem_ball_zero_iff.mp hw]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simp only [R_full, Fin.insertNth_apply_succAbove] at hi; linarith
      have hfull_abs : Summable (fun α : Fin (m + 1) → ℕ ↦
          ‖(∏ i, (Fin.insertNth (α := fun _ ↦ ℂ) k w z' i) ^ α i) •
            holomorphicTaylorCoeff φ 0 α‖) := by
        refine summable_norm_monomial_of_norm_smul_le (w := fun i ↦ (R_full i : ℂ)) (M := 1)
          (fun α ↦ ?_) (fun i ↦ ?_)
        · rw [smul_eq_mul, norm_mul, norm_prod]
          have h1 := norm_holomorphicTaylorCoeff_le (isOpen_unitPolydisc _) hφ_diff
            hRf_pos hRf_sub
            (fun ζ hζ ↦ hφ_le ζ (hRf_sub fun i hi ↦ sphere_subset_closedBall (hζ i hi))) α
          calc (∏ i, ‖(R_full i : ℂ) ^ α i‖) * ‖holomorphicTaylorCoeff φ 0 α‖
              ≤ (∏ i, R_full i ^ α i) * (1 * ∏ i, (R_full i)⁻¹ ^ α i) :=
                mul_le_mul (le_of_eq (Finset.prod_congr rfl fun i _ ↦ by
                  rw [norm_pow, Complex.norm_of_nonneg (hRf_pos i).le])) h1 (norm_nonneg _)
                  (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hRf_pos i).le _)
            _ = ∏ i, (R_full i * (R_full i)⁻¹) ^ α i := by
                rw [one_mul, ← Finset.prod_mul_distrib]; simp_rw [mul_pow]
            _ = 1 := by simp [mul_inv_cancel₀ (hRf_pos _).ne']
        · rw [Complex.norm_of_nonneg (hRf_pos i).le]
          rcases eq_or_ne i k with rfl | hne
          · dsimp [R_full, rw_b]; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
            linarith [mem_ball_zero_iff.mp hw]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            simp only [R_full, Fin.insertNth_apply_succAbove]; exact hzr_b j
      let e_idx : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
        Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ℕ) k
      have hterm_eq (p_idx : ℕ × (Fin m → ℕ)) :
          (∏ i : Fin (m + 1), Fin.insertNth (α := fun _ ↦ ℂ) k w z' i ^ e_idx p_idx i) •
            holomorphicTaylorCoeff φ 0 (e_idx p_idx) =
          w ^ p_idx.1 * ((∏ j : Fin m, z' j ^ p_idx.2 j) *
            holomorphicTaylorCoeff φ 0 (Fin.insertNth k p_idx.1 p_idx.2)) := by
        change (∏ i, Fin.insertNth (α := fun _ ↦ ℂ) k w z' i ^
          Fin.insertNth k p_idx.1 p_idx.2 i) •
          holomorphicTaylorCoeff φ 0 (Fin.insertNth k p_idx.1 p_idx.2) = _
        rw [smul_eq_mul, insertNth_monomial_split, mul_assoc]
      have hprod_sum : HasSum (fun p_idx : ℕ × (Fin m → ℕ) ↦
          w ^ p_idx.1 * ((∏ j : Fin m, z' j ^ p_idx.2 j) *
            holomorphicTaylorCoeff φ 0 (Fin.insertNth k p_idx.1 p_idx.2))) (g_z' w) :=
        (e_idx.hasSum_iff.mpr hfull).congr_fun fun p_idx ↦ (hterm_eq p_idx).symm
      have hprod_norm : Summable (fun p_idx : ℕ × (Fin m → ℕ) ↦
          ‖w ^ p_idx.1 * ((∏ j : Fin m, z' j ^ p_idx.2 j) *
            holomorphicTaylorCoeff φ 0 (Fin.insertNth k p_idx.1 p_idx.2))‖) :=
        (e_idx.summable_iff.mpr hfull_abs).congr fun p_idx ↦ congrArg norm (hterm_eq p_idx)
      exact hprod_sum.prod_fiberwise fun r_idx ↦ by
        have hfib : Summable (fun ℓ' : Fin m → ℕ ↦
            w ^ r_idx * ((∏ j : Fin m, z' j ^ ℓ' j) *
              holomorphicTaylorCoeff φ 0 (Fin.insertNth k r_idx ℓ'))) :=
          (hprod_norm.comp_injective (Prod.mk_right_injective r_idx)).of_norm
        simpa only [d_seq, tsum_mul_left] using hfib.hasSum
    let e1 : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
    have h_uniq := (existsUnique_hasSum_monomial_of_isCompleteReinhardt
      ⟨0, zero_mem_unitPolydisc 1⟩ (isOpen_unitPolydisc 1) (isCompleteReinhardt_unitPolydisc 1)
      (hg_diff_ball.comp (differentiable_apply 0).differentiableOn fun u1 hu1 ↦
        mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hu1 0))).unique
      (y₁ := fun α ↦ iteratedDeriv (α 0) g_z' 0 / (((α 0).factorial : ℕ) : ℂ))
      (y₂ := fun α ↦ d_seq (α 0))
      (fun u1 hu1 ↦ by
        have h1d := (hasSum_taylorSeries_on_ball hg_diff_ball
          (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hu1 0))).congr_fun fun r_idx ↦ by
            rw [sub_zero, smul_eq_mul, smul_eq_mul]
        exact (e1.hasSum_iff.mpr h1d).congr_fun fun α ↦ by
          dsimp only [e1]
          simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.prod_singleton,
            smul_eq_mul, Function.comp_apply, Equiv.funUnique_apply]
          rw [div_eq_mul_inv]; ring)
      (fun u1 hu1 ↦ (e1.hasSum_iff.mpr
        (h_line_sum (u1 0) (mem_ball_zero_iff.mpr (mem_unitPolydisc_iff.mp hu1 0)))).congr_fun
        fun α ↦ by simp [e1, smul_eq_mul])
    exact congrFun h_uniq (fun _ ↦ ℓ_k)
  have hf_le : ∀ z' ∈ unitPolydisc m, ‖f_slice z'‖ ≤ (2 : ℝ) ^ ℓ_k := fun z' hz' ↦ by
    rw [hf_cauchy z' hz', norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hcirc := circleIntegral.norm_integral_le_of_norm_le_const
      (f := fun w ↦ (w ^ (ℓ_k + 1))⁻¹ * φ (Fin.insertNth k w z')) (c := (0 : ℂ))
      (R := (1 / 2 : ℝ)) (by norm_num) (C := (2 : ℝ) ^ (ℓ_k + 1)) fun w hw ↦ by
        have hwn : ‖w‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hw
        have hw_mem : Fin.insertNth k w z' ∈ unitPolydisc (m + 1) :=
          mem_unitPolydisc_iff.mpr fun i ↦ by
            rcases eq_or_ne i k with rfl | hne
            · rw [Fin.insertNth_apply_same, hwn]; norm_num
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
              rw [Fin.insertNth_apply_succAbove]; exact mem_unitPolydisc_iff.mp hz' j
        rw [norm_mul, norm_inv, norm_pow, hwn,
          show ((1 / 2 : ℝ) ^ (ℓ_k + 1))⁻¹ = (2 : ℝ) ^ (ℓ_k + 1) by
            rw [one_div, inv_pow, inv_inv]]
        exact mul_le_of_le_one_right (by positivity) (hφ_le _ hw_mem)
    calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, 1 / 2), (w ^ (ℓ_k + 1))⁻¹ * φ (Fin.insertNth k w z')‖
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (1 / 2) * (2 : ℝ) ^ (ℓ_k + 1)) :=
          mul_le_mul_of_nonneg_left hcirc (by positivity)
      _ = (2 : ℝ) ^ ℓ_k := by rw [pow_succ]; field_simp [Real.pi_ne_zero]
  have hf_H2 : SatisfiesPolydiscHardyBound 2 m f_slice := by
    rw [satisfiesPolydiscHardyBound_iff]
    refine ⟨((2 : ℝ) ^ ℓ_k) ^ 2, fun r hr ↦ ?_⟩
    rw [polydiscRadialMean_def]
    calc (∫ θ' : Fin m → AddCircle (1 : ℝ),
            ‖f_slice (polydiscRadialPoint r θ')‖ ^ (2 : ℝ) ∂polydiscTorusMeasure m)
        ≤ ∫ _ : Fin m → AddCircle (1 : ℝ), ((2 : ℝ) ^ ℓ_k) ^ 2 ∂polydiscTorusMeasure m :=
          integral_mono (((hf_diff.continuousOn.comp_continuous (continuous_polydiscRadialPoint r)
            (polydiscRadialPoint_mem_unitPolydisc hr)).norm.rpow_const
            fun _ ↦ Or.inr zero_le_two).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun θ' ↦ by
              rw [Real.rpow_two]
              exact pow_le_pow_left₀ (norm_nonneg _)
                (hf_le _ (polydiscRadialPoint_mem_unitPolydisc hr θ')) 2
      _ = ((2 : ℝ) ^ ℓ_k) ^ 2 := by simp
  have hc_summ : Summable (fun ℓ' : Fin m → ℕ ↦ ‖c_slice ℓ'‖ ^ 2) := by
    have hs := (satisfiesPolydiscHardyBound_two_iff hf_diff).mp hf_H2; rwa [hf_coeff] at hs
  let g_lim : (Fin m → AddCircle (1 : ℝ)) → ℝ := fun θ' ↦
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ w in C(0, 1 / 2), (w ^ (ℓ_k + 1))⁻¹ *
        ((u : ℂ) * eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) q_poly /
          eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p)‖ ^ 2
  have hae_lim : ∀ᵐ θ' ∂polydiscTorusMeasure m,
      Tendsto (fun t : ℝ ↦ ‖f_slice (polydiscRadialPoint (fun _ ↦ t) θ')‖ ^ (2 : ℝ))
        (𝓝[<] (1 : ℝ)) (𝓝 (g_lim θ')) := by
    filter_upwards [ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u] with
      θ' ⟨u₀, A, hp_sl, _, _, hbl⟩
    have hev_eq : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        ‖f_slice (polydiscRadialPoint (fun _ ↦ t) θ')‖ ^ (2 : ℝ) =
          ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
            ∮ w in C(0, 1 / 2), (w ^ (ℓ_k + 1))⁻¹ *
              φ (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ t) θ'))‖ ^ 2 := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      rw [Real.rpow_two, hf_cauchy _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) θ')]
    rw [tendsto_congr' hev_eq]
    let ζ' := polydiscRadialPoint (fun _ ↦ 1) θ'
    let Ψ : ℝ × ℂ → ℂ := fun pair ↦
      (pair.2 ^ (ℓ_k + 1))⁻¹ *
        ((u : ℂ) * eval (Fin.insertNth k pair.2
            (polydiscRadialPoint (fun _ ↦ pair.1) θ')) q_poly /
          eval (Fin.insertNth k pair.2 (polydiscRadialPoint (fun _ ↦ pair.1) θ')) p)
    have hΨ_cont_at : ∀ w ∈ Metric.sphere (0 : ℂ) (1 / 2), ContinuousAt Ψ (1, w) := fun w hw ↦ by
      have hz_c : Continuous (fun pair : ℝ × ℂ ↦
          Fin.insertNth (α := fun _ ↦ ℂ) k pair.2
            (polydiscRadialPoint (fun _ ↦ pair.1) θ')) := continuous_pi fun i ↦ by
        rcases eq_or_ne i k with hik | hne
        · subst hik; simpa only [Fin.insertNth_apply_same] using continuous_snd
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
          simp only [Fin.insertNth_apply_succAbove, polydiscRadialPoint_apply]
          exact (Complex.continuous_ofReal.comp continuous_fst).mul continuous_const
      exact ((continuous_snd.pow (ℓ_k + 1)).continuousAt.inv₀ (pow_ne_zero _
        (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw]; norm_num)))).mul
        ((continuous_const.mul ((MvPolynomial.continuous_eval q_poly).comp hz_c)).continuousAt.div
          ((MvPolynomial.continuous_eval p).comp hz_c).continuousAt
          (hp_sl w (mem_closedBall_zero_iff.mpr (by
            rw [mem_sphere_zero_iff_norm.mp hw]; norm_num))))
    have hunif : TendstoUniformlyOn
        (fun (t : ℝ) (w : ℂ) ↦ (w ^ (ℓ_k + 1))⁻¹ *
          φ (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ t) θ')))
        (fun w : ℂ ↦ (w ^ (ℓ_k + 1))⁻¹ *
          ((u : ℂ) * eval (Fin.insertNth k w ζ') q_poly / eval (Fin.insertNth k w ζ') p))
        (𝓝[<] (1 : ℝ)) (Metric.sphere (0 : ℂ) (1 / 2)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hopen : ∀ w ∈ Metric.sphere (0 : ℂ) (1 / 2),
          ∃ δ > 0, ∀ t : ℝ, |t - 1| < δ → ∀ w' ∈ Metric.ball w δ,
            dist (Ψ (t, w')) (Ψ (1, w')) < ε := fun w hw ↦ by
        obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp (hΨ_cont_at w hw) (ε / 2) (half_pos hε)
        refine ⟨δ₁ / 2, half_pos hδ₁, fun t ht w' hw' ↦ ?_⟩
        have hd1 : dist (t, w') (1, w) < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq]
          exact max_lt (ht.trans (half_lt_self hδ₁)) ((mem_ball.mp hw').trans (half_lt_self hδ₁))
        have hd2 : dist ((1 : ℝ), w') (1, w) < δ₁ := by
          rw [Prod.dist_eq, dist_self]
          exact max_lt hδ₁ ((mem_ball.mp hw').trans (half_lt_self hδ₁))
        calc dist (Ψ (t, w')) (Ψ (1, w'))
            ≤ dist (Ψ (t, w')) (Ψ (1, w)) + dist (Ψ (1, w)) (Ψ (1, w')) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add (h1 hd1) (dist_comm (Ψ (1, w')) (Ψ (1, w)) ▸ h1 hd2)
          _ = ε := add_halves ε
      choose δ_fn hδ_pos hδ_bd using hopen
      obtain ⟨s_fin, hs_cov⟩ := (isCompact_sphere (0 : ℂ) (1 / 2)).elim_nhds_subcover'
        (fun w (hw : w ∈ Metric.sphere (0 : ℂ) (1 / 2)) ↦ Metric.ball w (δ_fn w hw))
        (fun w hw ↦ Metric.ball_mem_nhds w (hδ_pos w hw))
      by_cases hs_ne : s_fin.Nonempty
      · let δ₀ : ℝ := s_fin.inf' hs_ne fun x ↦ δ_fn x.1 x.2
        have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hs_ne).mpr fun x _ ↦ hδ_pos x.1 x.2
        filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - δ₀ < 1)] with t ht w hw
        obtain ⟨x, hx_mem, hwx⟩ := Set.mem_iUnion₂.mp (hs_cov hw)
        have htd : |t - 1| < δ_fn x.1 x.2 := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht.2)]
          exact (sub_lt_comm.mp ht.1).trans_le (Finset.inf'_le _ hx_mem)
        rw [dist_comm]; exact hδ_bd x.1 x.2 t htd w hwx
      · exfalso
        have hmem_sp : ((1 / 2 : ℝ) : ℂ) ∈ Metric.sphere (0 : ℂ) (1 / 2) := by
          rw [mem_sphere_zero_iff_norm, Complex.norm_of_nonneg (by norm_num)]
        obtain ⟨x, hx, _⟩ := Set.mem_iUnion₂.mp (hs_cov hmem_sp); exact hs_ne ⟨x, hx⟩
    have hcont_ev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        ContinuousOn (fun w : ℂ ↦ (w ^ (ℓ_k + 1))⁻¹ *
          φ (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ t) θ')))
          (Metric.sphere (0 : ℂ) (1 / 2)) := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      refine ContinuousOn.mul ((continuousOn_id.pow (ℓ_k + 1)).inv₀ fun w hw ↦ pow_ne_zero _
        (norm_ne_zero_iff.mp (by
          have := mem_sphere_zero_iff_norm.mp hw; change ‖w‖ ≠ 0; rw [this]; norm_num)))
        (hφ_diff.continuousOn.comp (continuous_pi fun i ↦ by
          rcases eq_or_ne i k with hik | hne
          · subst hik
            simpa only [Fin.insertNth_apply_same] using
              (continuous_id' : Continuous fun x : ℂ ↦ x)
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
            simpa only [Fin.insertNth_apply_succAbove] using continuous_const).continuousOn
          fun w hw ↦ mem_unitPolydisc_iff.mpr fun i ↦ by
            rcases eq_or_ne i k with hik | hne
            · subst hik; rw [Fin.insertNth_apply_same, mem_sphere_zero_iff_norm.mp hw]; norm_num
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
              rw [Fin.insertNth_apply_succAbove]
              exact mem_unitPolydisc_iff.mp
                (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) θ') j)
    exact ((hunif.tendsto_circleIntegral_of_continuousOn (by norm_num) hcont_ev).const_mul
      (2 * Real.pi * Complex.I : ℂ)⁻¹).norm.pow 2
  have htend_lhs : Tendsto (fun t : ℝ ↦ polydiscRadialMean 2 f_slice (fun _ ↦ t))
      (𝓝[<] (1 : ℝ))
      (𝓝 (∫ θ' : Fin m → AddCircle (1 : ℝ), g_lim θ' ∂polydiscTorusMeasure m)) := by
    simp_rw [polydiscRadialMean_def]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ((2 : ℝ) ^ ℓ_k) ^ 2)
      (by filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
          exact (((hf_diff.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
            (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht))).norm).rpow_const
            fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable)
      (by filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
          refine Eventually.of_forall fun θ' ↦ ?_
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.rpow_two]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hf_le _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) θ')) 2)
      (integrable_const _) hae_lim
  have htend_rhs : Tendsto (fun t : ℝ ↦ polydiscRadialMean 2 f_slice (fun _ ↦ t))
      (𝓝[<] (1 : ℝ)) (𝓝 (∑' ℓ' : Fin m → ℕ, ‖c_slice ℓ'‖ ^ 2)) := by
    have hev_tsum : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        polydiscRadialMean 2 f_slice (fun _ ↦ t) =
          ∑' ℓ' : Fin m → ℕ, (∏ j : Fin m, t ^ (2 * ℓ' j)) * ‖c_slice ℓ'‖ ^ 2 := by
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      rw [polydiscRadialMean_two_eq_tsum hf_diff (fun _ ↦ ht), hf_coeff]
    rw [tendsto_congr' hev_tsum, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨S, hS⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp hc_summ.hasSum (ε / 2) (half_pos hε))
    have hS0 := hS S le_rfl
    have hfin_cont : Continuous (fun t : ℝ ↦
        ∑ ℓ' ∈ S, (∏ j : Fin m, t ^ (2 * ℓ' j)) * ‖c_slice ℓ'‖ ^ 2) :=
      continuous_finsetSum S fun _ _ ↦
        (continuous_finsetProd Finset.univ fun _ _ ↦ continuous_pow _).mul continuous_const
    have hfin_lim : Tendsto (fun t : ℝ ↦
        ∑ ℓ' ∈ S, (∏ j : Fin m, t ^ (2 * ℓ' j)) * ‖c_slice ℓ'‖ ^ 2)
        (𝓝[<] (1 : ℝ)) (𝓝 (∑ ℓ' ∈ S, ‖c_slice ℓ'‖ ^ 2)) := by
      simpa using (hfin_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ),
      Metric.tendsto_nhds.mp hfin_lim (ε / 2) (half_pos hε)] with t ht hfin_close
    have hterm : ∀ ℓ' : Fin m → ℕ,
        (∏ j : Fin m, t ^ (2 * ℓ' j)) * ‖c_slice ℓ'‖ ^ 2 ≤ ‖c_slice ℓ'‖ ^ 2 := fun ℓ' ↦
      mul_le_of_le_one_left (sq_nonneg _)
        ((Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg ht.1 _)
          (fun _ _ ↦ pow_le_one₀ ht.1 ht.2.le)).trans_eq Finset.prod_const_one)
    have hs_t := hc_summ.of_nonneg_of_le (fun _ ↦ mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg ht.1 _) (sq_nonneg _)) hterm
    have h_le_tot := Summable.tsum_le_tsum hterm hs_t hc_summ
    have h_ge_S := hs_t.sum_le_tsum S fun _ _ ↦
      mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg ht.1 _) (sq_nonneg _)
    have hS_dist : |∑ ℓ' ∈ S, ‖c_slice ℓ'‖ ^ 2 - ∑' ℓ' : Fin m → ℕ, ‖c_slice ℓ'‖ ^ 2| < ε / 2 :=
      Real.dist_eq _ _ ▸ hS0
    rw [Real.dist_eq] at hfin_close ⊢; rw [abs_lt] at hS_dist hfin_close ⊢
    constructor <;> linarith
  have heq_int := tendsto_nhds_unique htend_rhs htend_lhs
  have hg_int : Integrable g_lim (polydiscTorusMeasure m) := by
    refine Integrable.of_bound ?_ (((2 : ℝ) ^ ℓ_k) ^ 2) ?_
    · let rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
      have hrseq_mem : ∀ n : ℕ, rseq n ∈ Set.Ico (0 : ℝ) 1 := fun n ↦ by
        dsimp [rseq]
        have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        exact ⟨by linarith, by linarith [(show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity)]⟩
      have hrseq_lim : Tendsto rseq atTop (𝓝[<] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hrseq_mem n).2⟩
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)).congr fun n ↦ by
              simp [Function.comp_apply, Nat.cast_add, add_assoc]; norm_num
        simpa [rseq] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub h0
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦
        (((hf_diff.continuousOn.comp_continuous (continuous_polydiscRadialPoint _)
          (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ hrseq_mem n))).norm).rpow_const
          fun _ ↦ Or.inr zero_le_two).aestronglyMeasurable)
        (hae_lim.mono fun _ h ↦ h.comp hrseq_lim)
    · filter_upwards [hae_lim] with θ' hlim_θ'
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine le_of_tendsto hlim_θ' ?_
      filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      rw [Real.rpow_two]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hf_le _ (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ht) θ')) 2
  refine ⟨?_, hc_summ, hg_int.aemeasurable⟩
  rw [heq_int, ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]

/-- **Slice Dirichlet membership from $H^q(\mathbb{D}^{m+1})$ partial derivatives**:
for any $q > 0$ and any reduced rational inner representation $\phi = u\,\tilde{p}_d / p$ on
$\mathbb{D}^{m+1}$, if $\partial_{z_k}\phi \in H^q(\mathbb{D}^{m+1})$, then
$\phi \in \mathcal{D}_{(q; k)}(\mathbb{D}^{m+1})$. -/
theorem satisfiesPolydiscDirichletBound_coordWeight_of_partialDeriv_hardy {m : ℕ}
    (k : Fin (m + 1)) {d : Fin (m + 1) → ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hd : ∀ j, p.degreeOf j ≤ d j) (hp_nz : ∀ z ∈ unitPolydisc (m + 1), eval z p ≠ 0)
    (hrel : IsRelPrime p (mvPolyReflect d p)) (u : Circle) {q : ℝ} (_hq : 0 < q)
    (hH : SatisfiesPolydiscHardyBound q (m + 1)
      (TauCeti.partialDeriv k (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p))) :
    PaperLib.Analysis.PolydiscDirichletSpace.SatisfiesPolydiscDirichletBound
      (Pi.single k q)
      (fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p) := by
  let q_poly := mvPolyReflect d p
  let φ : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ (u : ℂ) * eval z q_poly / eval z p
  have h1_suff : ∀ r_wt : ℝ, 1 ≤ r_wt →
      (∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
        ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - r_wt))
        ∂polydiscTorusMeasure m) < ⊤ →
      PaperLib.Analysis.PolydiscDirichletSpace.SatisfiesPolydiscDirichletBound
        (Pi.single k r_wt) φ := by
    intro r_wt hr_wt hfin_eps
    obtain ⟨C_bl, hC_pos, hC_bd⟩ := exists_const_dirichlet_blaschkeProduct_bound hr_wt (d k)
    let g_fn (ℓ_k : ℕ) (θ' : Fin m → AddCircle (1 : ℝ)) : ℝ≥0∞ :=
      ENNReal.ofReal (((ℓ_k : ℝ) + 1) ^ r_wt *
        ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
          ∮ w in C(0, 1 / 2), (w ^ (ℓ_k + 1))⁻¹ *
            ((u : ℂ) * eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) q_poly /
              eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p)‖ ^ 2)
    have hae_bl := ae_slice_blaschkeProduct_of_isRelPrime k hd hp_nz hrel u
    have hae_good := ae_mem_sliceGoodSet k hd hp_nz hrel
    have hg_meas (ℓ_k : ℕ) : AEMeasurable (g_fn ℓ_k) (polydiscTorusMeasure m) :=
      ((slice_parseval_rationalInner k hd hp_nz hrel u ℓ_k).2.2.const_mul
        (((ℓ_k : ℝ) + 1) ^ r_wt)).ennreal_ofReal
    have hae_tsum_le : ∀ᵐ θ' ∂polydiscTorusMeasure m,
        (∑' ℓ_k : ℕ, g_fn ℓ_k θ') ≤
          ENNReal.ofReal C_bl *
            ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - r_wt)) := by
      filter_upwards [hae_bl, hae_good] with θ' ⟨u₀, A, hp_sl, hA_zeros, hA_card, hbl⟩ hθ'
      have heps := blaschkeZeroDist_eq_sliceBlaschkeZeroDist_of_slice_eq k hd hp_nz hθ'
        hA_zeros hp_sl hbl
      obtain ⟨hB_summ, hB_le⟩ := hC_bd u₀ A hA_zeros hA_card
      have hg_eq (ℓ_k : ℕ) : g_fn ℓ_k θ' = ENNReal.ofReal (((ℓ_k : ℝ) + 1) ^ r_wt *
          ‖iteratedDeriv ℓ_k (blaschkeProduct u₀ A) 0 / ((ℓ_k.factorial : ℕ) : ℂ)‖ ^ 2) := by
        dsimp [g_fn]
        rw [slice_coeff_cauchy_eq ((differentiableOn_blaschkeProduct_closedBall u₀ hA_zeros).mono
          (closedBall_subset_closedBall (by norm_num))) ℓ_k]
        refine congrArg (fun val : ℂ ↦ ENNReal.ofReal (((ℓ_k : ℝ) + 1) ^ r_wt *
          ‖(2 * Real.pi * Complex.I : ℂ)⁻¹ * val‖ ^ 2)) ?_
        refine circleIntegral.integral_congr (R := (1 / 2 : ℝ)) (by norm_num) fun w hw ↦ ?_
        rw [hbl w (mem_closedBall_zero_iff.mpr
          (by rw [mem_sphere_zero_iff_norm.mp hw]; norm_num))]
      simp_rw [hg_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun ℓ_k ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) hB_summ,
        ← ENNReal.ofReal_mul hC_pos.le, ← heps]
      exact ENNReal.ofReal_le_ofReal hB_le
    have htsum_fin : (∑' ℓ_k : ℕ, ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
        g_fn ℓ_k θ' ∂polydiscTorusMeasure m) < ⊤ := by
      rw [← lintegral_tsum hg_meas]
      calc ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), (∑' ℓ_k : ℕ, g_fn ℓ_k θ') ∂polydiscTorusMeasure m
          ≤ ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), ENNReal.ofReal C_bl *
              ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - r_wt))
              ∂polydiscTorusMeasure m := lintegral_mono_ae hae_tsum_le
        _ = ENNReal.ofReal C_bl * ∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
              ENNReal.ofReal (sliceBlaschkeZeroDist k d p θ' ^ (1 - r_wt))
              ∂polydiscTorusMeasure m := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_eps
    have h_outer_eq (ℓ_k : ℕ) :
        ENNReal.ofReal (((ℓ_k : ℝ) + 1) ^ r_wt *
          ∑' ℓ' : Fin m → ℕ, ‖holomorphicTaylorCoeff φ 0 (Fin.insertNth k ℓ_k ℓ')‖ ^ 2) =
          ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), g_fn ℓ_k θ' ∂polydiscTorusMeasure m := by
      obtain ⟨h_eq, _, _⟩ := slice_parseval_rationalInner k hd hp_nz hrel u ℓ_k
      have h_lt : (∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
          ENNReal.ofReal
            (‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
              ∮ w in C(0, 1 / 2), (w ^ (ℓ_k + 1))⁻¹ *
                ((u : ℂ) * eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) q_poly /
                  eval (Fin.insertNth k w (polydiscRadialPoint (fun _ ↦ 1) θ')) p)‖ ^ 2)
          ∂polydiscTorusMeasure m) < ⊤ := by
        have hpos_wt : (0 : ℝ) < ((ℓ_k : ℝ) + 1) ^ r_wt := by positivity
        have h1 : ENNReal.ofReal (((ℓ_k : ℝ) + 1) ^ r_wt) *
            (∫⁻ θ' : Fin m → AddCircle (1 : ℝ),
              ENNReal.ofReal
                (‖(2 * Real.pi * Complex.I : ℂ)⁻¹ *
                  ∮ w in C(0, 1 / 2), (w ^ (ℓ_k + 1))⁻¹ *
                    ((u : ℂ) * eval (Fin.insertNth k w
                      (polydiscRadialPoint (fun _ ↦ 1) θ')) q_poly /
                      eval (Fin.insertNth k w
                        (polydiscRadialPoint (fun _ ↦ 1) θ')) p)‖ ^ 2)
              ∂polydiscTorusMeasure m) =
            ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), g_fn ℓ_k θ' ∂polydiscTorusMeasure m := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr_ae (Eventually.of_forall fun θ' ↦ ?_)
          dsimp [g_fn]; rw [ENNReal.ofReal_mul hpos_wt.le]
        have hle_sum : ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), g_fn ℓ_k θ' ∂polydiscTorusMeasure m ≤
            ∑' j : ℕ, ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), g_fn j θ' ∂polydiscTorusMeasure m :=
          le_tsum (fun j ↦ ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), g_fn j θ' ∂polydiscTorusMeasure m)
            ℓ_k
        rcases ENNReal.mul_lt_top_iff.mp (lt_of_le_of_lt (h1.trans_le hle_sum) htsum_fin) with
          ⟨_, h⟩ | hc0 | h0
        · exact h
        · exact absurd (ENNReal.ofReal_eq_zero.mp hc0) (not_le_of_gt hpos_wt)
        · exact h0 ▸ ENNReal.zero_lt_top
      rw [h_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal h_lt.ne,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr_ae (Eventually.of_forall fun θ' ↦ by
        dsimp [g_fn]; rw [ENNReal.ofReal_mul (by positivity)])
    let e_idx : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) :=
      Fin.insertNthEquiv (fun _ : Fin (m + 1) ↦ ℕ) k
    change Summable _
    rw [← e_idx.summable_iff]
    have hwt_eq : ∀ p_idx : ℕ × (Fin m → ℕ),
        (polydiscDirichletWeight (Pi.single k r_wt) (e_idx p_idx) *
          ‖holomorphicTaylorCoeff φ 0 (e_idx p_idx)‖ ^ 2) =
        ((p_idx.1 : ℝ) + 1) ^ r_wt *
          ‖holomorphicTaylorCoeff φ 0 (Fin.insertNth k p_idx.1 p_idx.2)‖ ^ 2 := fun p_idx ↦ by
      dsimp [e_idx]; congr 1
      rw [polydiscDirichletWeight_def, Fin.prod_univ_succAbove _ k,
        Pi.single_eq_same, Fin.insertNth_apply_same]
      have h1 : (∏ j : Fin m, ((Fin.insertNth (α := fun _ ↦ ℕ) k p_idx.1 p_idx.2
          (k.succAbove j) : ℝ) + 1) ^
          (Pi.single k r_wt : Fin (m + 1) → ℝ) (k.succAbove j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by
          rw [Pi.single_eq_of_ne (Fin.succAbove_ne k j), Real.rpow_zero]
      rw [h1, mul_one]
    refine Summable.congr ?_ fun p_idx ↦ (hwt_eq p_idx).symm
    refine (summable_prod_of_nonneg fun p_idx : ℕ × (Fin m → ℕ) ↦
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)).mpr ⟨fun ℓ_k ↦ ?_, ?_⟩
    · exact ((slice_parseval_rationalInner k hd hp_nz hrel u ℓ_k).2.1.mul_left
        (((ℓ_k : ℝ) + 1) ^ r_wt))
    · simp_rw [tsum_mul_left]
      let u_nn : ℕ → ℝ≥0 := fun ℓ_k ↦
        ⟨((ℓ_k : ℝ) + 1) ^ r_wt *
          ∑' ℓ' : Fin m → ℕ, ‖holomorphicTaylorCoeff φ 0 (Fin.insertNth k ℓ_k ℓ')‖ ^ 2,
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (tsum_nonneg fun _ ↦ sq_nonneg _)⟩
      have hcoe : (∑' ℓ_k : ℕ, (u_nn ℓ_k : ℝ≥0∞)) ≠ ⊤ := by
        have heq_u : (fun ℓ_k : ℕ ↦ (u_nn ℓ_k : ℝ≥0∞)) = fun ℓ_k ↦
            ∫⁻ θ' : Fin m → AddCircle (1 : ℝ), g_fn ℓ_k θ' ∂polydiscTorusMeasure m :=
          funext fun ℓ_k ↦ by rw [← ENNReal.ofReal_coe_nnreal]; exact h_outer_eq ℓ_k
        rw [heq_u]; exact htsum_fin.ne
      exact ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hcoe
  by_cases hq1 : q ≤ 1
  · refine PaperLib.Analysis.PolydiscDirichletSpace.satisfiesPolydiscDirichletBound_of_le
        (fun i ↦ ?_) (h1_suff 1 le_rfl (by simp))
    rcases eq_or_ne i k with rfl | hne
    · simp [Pi.single_eq_same, hq1]
    · simp [Pi.single_eq_of_ne hne]
  · push Not at hq1
    refine h1_suff q hq1.le ?_
    rw [← lintegral_sliceBlaschkeZeroDist_rpow_eq k hd hp_nz hrel hq1]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((satisfiesPolydiscHardyBound_partialDeriv_rationalInner_iff k hd hp_nz hrel u hq1.le).mp
        hH).hasFiniteIntegral, ENNReal.one_lt_top⟩

/-- Representation-independent slice Dirichlet membership: for any rational inner function
`f : (Fin n → ℂ) → ℂ` (`IsRationalInner n f`), coordinate `k : Fin n`, and `q > 0`, if
`TauCeti.partialDeriv k f` satisfies `SatisfiesPolydiscHardyBound q n`, then `f` satisfies
`PaperLib.Analysis.PolydiscDirichletSpace.SatisfiesPolydiscDirichletBound` with coordinate
weight `Pi.single k q`. -/
theorem IsRationalInner.satisfiesPolydiscDirichletBound_coordWeight_of_partialDeriv_hardy
    {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : IsRationalInner n f) (k : Fin n) {q : ℝ} (hq : 0 < q)
    (hH : SatisfiesPolydiscHardyBound q n (TauCeti.partialDeriv k f)) :
    PaperLib.Analysis.PolydiscDirichletSpace.SatisfiesPolydiscDirichletBound
      (Pi.single k q) f := by
  rcases n with _ | m
  · exact Fin.elim0 k
  · obtain ⟨p, d, u, hd, hp_nz, hrel, hfg⟩ := isRationalInner_iff_exists_reflect.mp hf
    let φ : (Fin (m + 1) → ℂ) → ℂ := fun z ↦ (u : ℂ) * eval z (mvPolyReflect d p) / eval z p
    have hev_eq : f =ᶠ[𝓝 (0 : Fin (m + 1) → ℂ)] φ :=
      Filter.eventually_of_mem ((isOpen_unitPolydisc _).mem_nhds (zero_mem_unitPolydisc _))
        fun w hw ↦ hfg w hw
    have hH_φ : SatisfiesPolydiscHardyBound q (m + 1) (TauCeti.partialDeriv k φ) := by
      rw [satisfiesPolydiscHardyBound_iff] at hH ⊢
      obtain ⟨M, hM⟩ := hH
      refine ⟨M, fun r hr ↦ ?_⟩
      have hcongr : polydiscRadialMean q (TauCeti.partialDeriv k φ) r =
          polydiscRadialMean q (TauCeti.partialDeriv k f) r := by
        rw [polydiscRadialMean_def, polydiscRadialMean_def]
        exact integral_congr_ae (Eventually.of_forall fun θ ↦ by
          dsimp only
          have hev_z : φ =ᶠ[𝓝 (polydiscRadialPoint r θ)] f := Filter.eventually_of_mem
            ((isOpen_unitPolydisc _).mem_nhds (polydiscRadialPoint_mem_unitPolydisc hr θ))
            fun w hw ↦ (hfg w hw).symm
          rw [TauCeti.partialDeriv_apply, TauCeti.partialDeriv_apply, hev_z.fderiv_eq])
      rw [hcongr]; exact hM r hr
    have hcoeff_eq : holomorphicTaylorCoeff f 0 = holomorphicTaylorCoeff φ 0 := by
      ext α
      rw [holomorphicTaylorCoeff_def, holomorphicTaylorCoeff_def,
        (hev_eq.iteratedFDeriv ℂ _).eq_of_nhds]
    change Summable _
    rw [hcoeff_eq]
    exact Complex.satisfiesPolydiscDirichletBound_coordWeight_of_partialDeriv_hardy
      k hd hp_nz hrel u hq hH_φ

end SliceDirichlet

end Complex
