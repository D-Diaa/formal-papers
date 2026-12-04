/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.AndoDilation
public import PaperLib.Analysis.Spectral.HolomorphicCalculus

import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Single-Variable Von Neumann's Inequality and Holomorphic-Calculus Adjoints

This module deduces single-variable von Neumann inequalities from Ando's bidisc theorem and proves
the adjoint symmetry of the Riesz–Dunford holomorphic functional calculus on open discs:

1. **Polynomial von Neumann's inequality**: `OperatorDilation.vonNeumann_polynomial_norm_le`
   and `OperatorDilation.vonNeumann_polynomial_norm_le_closedBall` bound `‖Polynomial.aeval T p‖`
   by the supremum of `‖p.eval z‖` on `Circle` and on `Metric.closedBall (0 : ℂ) 1` for every
   contraction `T : H →L[ℂ] H`.
2. **Holomorphic von Neumann's inequality**: `OperatorDilation.vonNeumann_holoCalc_norm_le`
   extends the bound to any function `φ` complex differentiable on `Metric.ball 0 R` (`1 < R`).
3. **Adjoint symmetry on open discs**: `OperatorDilation.differentiableOn_schwarzReflect_ball` and
   `OperatorDilation.holoCalc_adjoint_ball` show that for `‖T‖ < R`,
   `(holoCalc (Metric.ball 0 R) φ T)† =
   holoCalc (Metric.ball 0 R) (fun z ↦ starRingEnd ℂ (φ (starRingEnd ℂ z))) (T†)`.

## Main declarations

* `OperatorDilation.vonNeumann_polynomial_norm_le`,
  `OperatorDilation.vonNeumann_polynomial_norm_le_closedBall`.
* `OperatorDilation.differentiableOn_schwarzReflect_ball`,
  `OperatorDilation.holoCalc_adjoint_ball`,
  `OperatorDilation.vonNeumann_holoCalc_norm_le`.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology ContinuousLinearMap

namespace OperatorDilation

universe u

private def polyToMvPair (p : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ :=
  p.sum fun n a ↦ MvPolynomial.monomial (Finsupp.single 0 n) a

private lemma evalPair_polyToMvPair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (p : Polynomial ℂ) :
    evalPair T (1 : H →L[ℂ] H) (polyToMvPair p) = Polynomial.aeval T p := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsum : polyToMvPair (p + q) = polyToMvPair p + polyToMvPair q := by
      dsimp only [polyToMvPair]
      rw [Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])]
    rw [hsum, evalPair_add, hp, hq, map_add]
  | monomial n a =>
    by_cases ha : a = 0
    · subst ha; simp [polyToMvPair]
    · have hsum : polyToMvPair (Polynomial.monomial n a) =
          MvPolynomial.monomial (Finsupp.single 0 n) a := by
        simp [polyToMvPair, Polynomial.sum_monomial_index]
      rw [hsum, evalPair_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), pow_zero]
      ext x; simp

private lemma mvEval_polyToMvPair (z : ℂ) (p : Polynomial ℂ) (w₁ : ℂ) :
    MvPolynomial.eval (![z, w₁]) (polyToMvPair p) = p.eval z := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hsum : polyToMvPair (p + q) = polyToMvPair p + polyToMvPair q := by
      dsimp only [polyToMvPair]
      rw [Polynomial.sum_add_index _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])]
    rw [hsum, map_add, hp, hq, Polynomial.eval_add]
  | monomial n a =>
    by_cases ha : a = 0
    · subst ha; simp [polyToMvPair]
    · have hsum : polyToMvPair (Polynomial.monomial n a) =
          MvPolynomial.monomial (Finsupp.single 0 n) a := by
        simp [polyToMvPair, Polynomial.sum_monomial_index]
      rw [hsum, MvPolynomial.eval_monomial, Polynomial.eval_monomial, Finsupp.prod_single_index]
      · simp
      · simp

/-- **Von Neumann's inequality for polynomials (unit circle form).** If `T : H →L[ℂ] H` is a
contraction (`‖T‖ ≤ 1`) on a complex Hilbert space `H` and `p : Polynomial ℂ`, then
`‖Polynomial.aeval T p‖ ≤ ⨆ z : Circle, ‖p.eval (z : ℂ)‖`. -/
theorem vonNeumann_polynomial_norm_le {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (p : Polynomial ℂ) :
    ‖Polynomial.aeval T p‖ ≤ ⨆ z : Circle, ‖p.eval (z : ℂ)‖ := by
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := norm_id_le
  have hcomm : T ∘L (1 : H →L[ℂ] H) = (1 : H →L[ℂ] H) ∘L T := by ext x; simp
  have hando := ando_mvPolynomial_norm_le T 1 hT h1 hcomm (polyToMvPair p)
  rw [evalPair_polyToMvPair] at hando
  refine hando.trans (ciSup_le fun w ↦ ?_)
  have hcont : Continuous fun z : Circle ↦ ‖p.eval (z : ℂ)‖ :=
    (p.continuous.comp continuous_subtype_val).norm
  have hbdd : BddAbove (Set.range fun z : Circle ↦ ‖p.eval (z : ℂ)‖) :=
    (isCompact_range hcont).bddAbove
  have heq : (fun i : Fin 2 ↦ (w i : ℂ)) = ![((w 0 : Circle) : ℂ), ((w 1 : Circle) : ℂ)] := by
    ext i; fin_cases i <;> rfl
  rw [heq, mvEval_polyToMvPair]
  exact le_ciSup hbdd (w 0)

/-- **Von Neumann's inequality for polynomials (closed unit disc form).** For any contraction
`T : H →L[ℂ] H` on a complex Hilbert space and `p : Polynomial ℂ`,
`‖Polynomial.aeval T p‖ ≤ sSup ((fun z ↦ ‖p.eval z‖) '' Metric.closedBall (0 : ℂ) 1)`. -/
theorem vonNeumann_polynomial_norm_le_closedBall {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (p : Polynomial ℂ) :
    ‖Polynomial.aeval T p‖ ≤ sSup ((fun z ↦ ‖p.eval z‖) '' Metric.closedBall (0 : ℂ) 1) := by
  have hbdd : BddAbove ((fun z ↦ ‖p.eval z‖) '' Metric.closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image p.continuous.norm).bddAbove
  refine (vonNeumann_polynomial_norm_le hT p).trans (ciSup_le fun z ↦ ?_)
  exact le_csSup hbdd ⟨(z : ℂ), by simp, rfl⟩

private lemma spectrum_subset_closedBall_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) :
    spectrum ℂ T ⊆ Metric.closedBall (0 : ℂ) ‖T‖ := fun z hz ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (_root_.spectrum.norm_le_norm_mul_of_mem hz).trans
    (mul_le_of_le_one_right (norm_nonneg T) norm_id_le)

private lemma schwarzReflect_hasDerivAt {φ : ℂ → ℂ} {z : ℂ} {φ' : ℂ}
    (hφ : HasDerivAt φ φ' (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ ↦ starRingEnd ℂ (φ (starRingEnd ℂ w))) (starRingEnd ℂ φ') z := by
  rw [hasDerivAt_iff_tendsto] at hφ ⊢
  simp only [smul_eq_mul] at hφ ⊢
  have h1 : Tendsto (fun w : ℂ ↦ ‖starRingEnd ℂ w - starRingEnd ℂ z‖⁻¹ *
      ‖φ (starRingEnd ℂ w) - φ (starRingEnd ℂ z) - (starRingEnd ℂ w - starRingEnd ℂ z) * φ'‖)
      (𝓝 z) (𝓝 0) :=
    hφ.comp (continuous_star.continuousAt.tendsto)
  refine h1.congr fun w ↦ ?_
  have hnorm1 : ‖starRingEnd ℂ w - starRingEnd ℂ z‖ = ‖w - z‖ := by
    rw [← map_sub, Complex.norm_conj]
  have hnorm2 :
      ‖φ (starRingEnd ℂ w) - φ (starRingEnd ℂ z) - (starRingEnd ℂ w - starRingEnd ℂ z) * φ'‖ =
      ‖starRingEnd ℂ (φ (starRingEnd ℂ w)) - starRingEnd ℂ (φ (starRingEnd ℂ z)) -
        (w - z) * starRingEnd ℂ φ'‖ := by
    rw [← Complex.norm_conj (starRingEnd ℂ (φ (starRingEnd ℂ w)) -
      starRingEnd ℂ (φ (starRingEnd ℂ z)) - (w - z) * starRingEnd ℂ φ')]
    simp [map_sub, map_mul]
  rw [hnorm1, hnorm2]

/-- Schwarz reflection preserves complex differentiability on any open disc `Metric.ball 0 R`. -/
theorem differentiableOn_schwarzReflect_ball {φ : ℂ → ℂ} {R : ℝ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R)) :
    DifferentiableOn ℂ (fun z : ℂ ↦ starRingEnd ℂ (φ (starRingEnd ℂ z))) (Metric.ball 0 R) := by
  intro z hz
  have hz_conj : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) R := by simpa using hz
  have hdiff : DifferentiableAt ℂ φ (starRingEnd ℂ z) :=
    hφ.differentiableAt (isOpen_ball.mem_nhds hz_conj)
  exact (schwarzReflect_hasDerivAt hdiff.hasDerivAt).differentiableAt.differentiableWithinAt

private lemma hasSum_schwarzReflect_taylor {φ : ℂ → ℂ} {R : ℝ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    HasSum (fun n : ℕ ↦
      starRingEnd ℂ ((n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0) * z ^ n)
      (starRingEnd ℂ (φ (starRingEnd ℂ z))) := by
  have hz_conj : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) R := by simpa using hz
  have hs := Complex.hasSum_taylorSeries_on_ball hφ hz_conj
  have hs_conj := ((continuous_star (R := ℂ)).tendsto _).comp hs
  refine hs_conj.congr fun s ↦ ?_
  simp only [Function.comp_def]
  change (starRingEnd ℂ) (∑ x ∈ s, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [sub_zero, smul_eq_mul, map_mul, starRingEnd_self_apply, map_pow]
  ring

/-- **Adjoint of the Riesz–Dunford holomorphic functional calculus on an open disc.** If `‖T‖ < R`
and `φ` is complex differentiable on `Metric.ball 0 R`, then
`(holoCalc (Metric.ball 0 R) φ T)† =
holoCalc (Metric.ball 0 R) (fun z ↦ starRingEnd ℂ (φ (starRingEnd ℂ z))) (T†)`. -/
theorem holoCalc_adjoint_ball {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} {R : ℝ} (hTR : ‖T‖ < R) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R)) :
    (holoCalc (Metric.ball 0 R) φ T).adjoint =
      holoCalc (Metric.ball 0 R) (fun z ↦ starRingEnd ℂ (φ (starRingEnd ℂ z))) T.adjoint := by
  have hTspec : spectrum ℂ T ⊆ Metric.ball (0 : ℂ) R :=
    (spectrum_subset_closedBall_norm T).trans (Metric.closedBall_subset_ball hTR)
  have hTadj_spec : spectrum ℂ T.adjoint ⊆ Metric.ball (0 : ℂ) R := by
    refine (spectrum_subset_closedBall_norm T.adjoint).trans (Metric.closedBall_subset_ball ?_)
    simpa [LinearIsometryEquiv.norm_map] using hTR
  let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0
  have hsum_T : HasSum (fun n : ℕ ↦ c n • T ^ n) (holoCalc (Metric.ball 0 R) φ T) :=
    holoCalc_hasSum_pow isOpen_ball Subset.rfl hTspec hφ fun z hz ↦ by
      simpa [c, smul_eq_mul, sub_zero, mul_left_comm, mul_comm] using
        Complex.hasSum_taylorSeries_on_ball hφ hz
  have hsum_Tadj_from_adj : HasSum (fun n : ℕ ↦ starRingEnd ℂ (c n) • T.adjoint ^ n)
      (holoCalc (Metric.ball 0 R) φ T).adjoint := by
    have hadj := (ContinuousLinearMap.adjoint.continuous.tendsto _).comp hsum_T
    refine hadj.congr fun s ↦ ?_
    simp only [Function.comp_def]
    rw [map_sum]
    have hadj_pow : ∀ m : ℕ, (T ^ m).adjoint = T.adjoint ^ m := fun m ↦ by
      induction m with
      | zero => simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
      | succ k ih =>
        rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
          ih, ContinuousLinearMap.mul_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← hadj_pow n]
    ext x
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [adjoint_inner_left, smul_apply, inner_smul_right, smul_apply,
      inner_smul_left, starRingEnd_self_apply, adjoint_inner_left]
  have hsum_Tadj_from_calc : HasSum (fun n : ℕ ↦ starRingEnd ℂ (c n) • T.adjoint ^ n)
      (holoCalc (Metric.ball 0 R) (fun z ↦ starRingEnd ℂ (φ (starRingEnd ℂ z))) T.adjoint) :=
    holoCalc_hasSum_pow isOpen_ball Subset.rfl hTadj_spec
      (differentiableOn_schwarzReflect_ball hφ) fun z hz ↦ hasSum_schwarzReflect_taylor hφ hz
  exact hsum_Tadj_from_adj.unique hsum_Tadj_from_calc

/-- **Von Neumann's inequality for holomorphic functions on a neighborhood of the closed unit
disc.** If `T : H →L[ℂ] H` is a contraction (`‖T‖ ≤ 1`) and `φ` is complex differentiable on
`Metric.ball 0 R` for some `1 < R`, then
`‖holoCalc (Metric.ball 0 R) φ T‖ ≤ sSup ((fun z ↦ ‖φ z‖) '' Metric.closedBall (0 : ℂ) 1)`. -/
theorem vonNeumann_holoCalc_norm_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) {R : ℝ} (hR : 1 < R) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R)) :
    ‖holoCalc (Metric.ball 0 R) φ T‖ ≤
      sSup ((fun z ↦ ‖φ z‖) '' Metric.closedBall (0 : ℂ) 1) := by
  have hTspec : spectrum ℂ T ⊆ Metric.ball (0 : ℂ) R :=
    (spectrum_subset_closedBall_norm T).trans
      (Metric.closedBall_subset_ball (hT.trans_lt hR))
  let c : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n φ 0
  have hsum_T : HasSum (fun n : ℕ ↦ c n • T ^ n) (holoCalc (Metric.ball 0 R) φ T) :=
    holoCalc_hasSum_pow isOpen_ball Subset.rfl hTspec hφ fun z hz ↦ by
      simpa [c, smul_eq_mul, sub_zero, mul_left_comm, mul_comm] using
        Complex.hasSum_taylorSeries_on_ball hφ hz
  have hφ_cont : ContinuousOn φ (Metric.closedBall 0 1) :=
    hφ.continuousOn.mono (Metric.closedBall_subset_ball hR)
  have hbdd : BddAbove ((fun z ↦ ‖φ z‖) '' Metric.closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hφ_cont.norm).bddAbove
  set M : ℝ := sSup ((fun z ↦ ‖φ z‖) '' Metric.closedBall (0 : ℂ) 1)
  let r₀ : ℝ := (1 + R) / 2
  have hr₀_gt : 1 < r₀ := by dsimp only [r₀]; linarith
  have hr₀_lt : r₀ < R := by dsimp only [r₀]; linarith
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt
  have hr₀_mem : (r₀ : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hr₀_pos.le] using hr₀_lt
  obtain ⟨K, hK⟩ := (Complex.hasSum_taylorSeries_on_ball hφ hr₀_mem).summable.tendsto_cofinite_zero
    |>.norm.bddAbove_range_of_cofinite
  have hMb : ∀ n : ℕ, ‖c n‖ * r₀ ^ n ≤ K := fun n ↦ by
    have hkn := hK ⟨n, rfl⟩
    simp only [sub_zero, smul_eq_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le] at hkn
    simpa [c, norm_mul, norm_inv, Complex.norm_natCast, mul_assoc, mul_left_comm, mul_comm]
      using hkn
  let q : ℝ := r₀⁻¹
  have hq0 : 0 ≤ q := inv_nonneg.mpr hr₀_pos.le
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hr₀_gt
  have hgeom : Summable (fun n : ℕ ↦ K * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left K
  have htail_bound : ∀ N : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      ‖(∑ n ∈ Finset.range N, c n * z ^ n) - φ z‖ ≤ ∑' n : ℕ, K * q ^ (n + N) := by
    intro N z hz
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := Metric.closedBall_subset_ball hR hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have hsum_z : HasSum (fun n : ℕ ↦ c n * z ^ n) (φ z) := by
      simpa [c, smul_eq_mul, sub_zero, mul_left_comm, mul_comm] using
        Complex.hasSum_taylorSeries_on_ball hφ hz_ball
    have hterm_le : ∀ n : ℕ, ‖c n * z ^ n‖ ≤ K * q ^ n := fun n ↦ by
      rw [norm_mul, norm_pow]
      calc ‖c n‖ * ‖z‖ ^ n ≤ (K * q ^ n) * 1 ^ n := by
            refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg z) hz1 n)
              (pow_nonneg (norm_nonneg z) n) (mul_nonneg ?_ (pow_nonneg hq0 n))
            · simpa [q, inv_pow, ← div_eq_mul_inv] using
                (le_div_iff₀ (pow_pos hr₀_pos n)).mpr (hMb n)
            · exact (mul_nonneg (norm_nonneg (c 0)) (pow_nonneg hr₀_pos.le 0)).trans (hMb 0)
        _ = K * q ^ n := by simp
    have hsum_norm : Summable (fun n : ℕ ↦ ‖c n * z ^ n‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
    have hdiff :
        φ z - ∑ n ∈ Finset.range N, c n * z ^ n =
          ∑' n : ℕ, c (n + N) * z ^ (n + N) := by
      rw [← hsum_z.tsum_eq, ← hsum_z.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
    rw [norm_sub_rev, hdiff]
    refine (norm_tsum_le_tsum_norm (hsum_norm.comp_injective (add_left_injective N))).trans ?_
    exact (hsum_norm.comp_injective (add_left_injective N)).tsum_le_tsum
      (fun n ↦ hterm_le (n + N)) (hgeom.comp_injective (add_left_injective N))
  have hpoly_le : ∀ N : ℕ,
      ‖∑ n ∈ Finset.range N, c n • T ^ n‖ ≤ M + ∑' n : ℕ, K * q ^ (n + N) := fun N ↦ by
    let p : Polynomial ℂ := ∑ n ∈ Finset.range N, Polynomial.C (c n) * Polynomial.X ^ n
    have hpT : Polynomial.aeval T p = ∑ n ∈ Finset.range N, c n • T ^ n := by
      simp [p, map_sum, Algebra.algebraMap_eq_smul_one]
    have hpz : ∀ z : ℂ, p.eval z = ∑ n ∈ Finset.range N, c n * z ^ n := fun z ↦ by
      change (Polynomial.evalRingHom z) p = _; simp [p, map_sum]
    rw [← hpT]
    refine (vonNeumann_polynomial_norm_le_closedBall hT p).trans (csSup_le ?_ ?_)
    · exact ⟨‖p.eval 0‖, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩
    · rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [hpz z]
      have htri : ‖∑ n ∈ Finset.range N, c n * z ^ n‖ ≤
          ‖φ z‖ + ‖(∑ n ∈ Finset.range N, c n * z ^ n) - φ z‖ := by
        simpa using norm_add_le (φ z) ((∑ n ∈ Finset.range N, c n * z ^ n) - φ z)
      exact htri.trans (add_le_add (le_csSup hbdd ⟨z, hz, rfl⟩) (htail_bound N z hz))
  have htail_tend : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, K * q ^ (n + N)) atTop (𝓝 0) := by
    have hsplit : ∀ N : ℕ, (∑' n : ℕ, K * q ^ (n + N)) =
        (∑' n : ℕ, K * q ^ n) - ∑ n ∈ Finset.range N, K * q ^ n := fun N ↦
      eq_sub_of_add_eq' (hgeom.sum_add_tsum_nat_add N)
    simp_rw [hsplit]
    rw [← sub_self (∑' n : ℕ, K * q ^ n)]
    exact (tendsto_const_nhds (x := ∑' n : ℕ, K * q ^ n)).sub hgeom.hasSum.tendsto_sum_nat
  exact le_of_tendsto_of_tendsto hsum_T.tendsto_sum_nat.norm
    (by simpa using (tendsto_const_nhds (x := M)).add htail_tend)
    (Eventually.of_forall hpoly_le)

end OperatorDilation
