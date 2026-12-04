/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.RKMK

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Order-4 Magnus Integrator Convergence and Arbitrary-Order Rollout Bounds

Arbitrary-order exponential rollout convergence and Blanes–Casas–Ros fourth-order
Magnus convergence theory solving `Y'(t) = A(t) * Y(t)` in a Banach real algebra `R`:

* Arbitrary-order exponential-generator global convergence engine
  `NumericalAnalysis.norm_expGenRollout_sub_dysonSeries_le_pow` for any convergence order `p : ℕ`.
* `n`-th order Taylor chain remainder bound `NumericalAnalysis.norm_taylor_chain_le`.
* Fourth-order Blanes–Casas–Ros Magnus rollout `NumericalAnalysis.magnus4Rollout`, sharp $O(h^5)$
  Lie-algebra series defect `NumericalAnalysis.norm_magnusSum_sub_magnus4Gen_le`, $O(h^5)$ local
  truncation error `NumericalAnalysis.norm_magnus4Step_local_le`, and $O(h^4)$ global convergence
  `NumericalAnalysis.norm_magnus4Rollout_sub_dysonSeries_le`.

## Main declarations

- `NumericalAnalysis.norm_expGenRollout_sub_dysonSeries_le_pow`: arbitrary-order global convergence
  of right-incremental exponential rollouts against `LieGroup.dysonSeries`.
- `NumericalAnalysis.norm_taylor_chain_le`: `n`-th order Taylor remainder estimate on `[a, b]`.
- `NumericalAnalysis.magnus4Rollout`, `NumericalAnalysis.norm_magnusSum_sub_magnus4Gen_le`,
  `NumericalAnalysis.norm_magnus4Step_local_le`,
  `NumericalAnalysis.norm_magnus4Rollout_sub_dysonSeries_le`: fourth-order Blanes–Casas–Ros
  Magnus rollout, $O(h^5)$ generator and step defects, and $O(h^4)$ global convergence.
-/

@[expose] public section

open Filter MeasureTheory Metric Nat Set Topology
open scoped BigOperators Interval NNReal Topology

noncomputable section


namespace NumericalAnalysis

section ArbitraryOrderEngine

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- **Arbitrary-Order Exponential-Generator Convergence Engine**: if a generator rule `Ω`
satisfies `‖Ω t h‖ ≤ h * Λ` and local error
`‖exp (Ω t h) * Y - dysonSeries (A ∘ (t + ·)) h * Y‖ ≤ C_loc * h ^ (p + 1) * ‖Y‖` along `[0, T]`,
its unit-anchored rollout achieves global error `O(h ^ p)` against `dysonSeries A (k * h)`. -/
theorem norm_expGenRollout_sub_dysonSeries_le_pow {p : ℕ} {Ω : ℝ → ℝ → R}
    {A : ℝ → R} {T h M₀ Λ C_loc : ℝ} (hh : 0 ≤ h) (hC_loc : 0 ≤ C_loc) (hΛ : 0 ≤ Λ)
    (hA_cont : ContinuousOn A (Icc 0 T)) (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀)
    (hΩ_bnd : ∀ t : ℝ, 0 ≤ t → t + h ≤ T → ‖Ω t h‖ ≤ h * Λ)
    (hloc_bnd : ∀ t : ℝ, 0 ≤ t → t + h ≤ T → ∀ Y : R,
      ‖NormedSpace.exp (Ω t h) * Y -
        LieGroup.dysonSeries (fun s ↦ A (t + s)) h * Y‖ ≤ C_loc * h ^ (p + 1) * ‖Y‖)
    {k : ℕ} (hkT : (k : ℝ) * h ≤ T) :
    let rollout : ℕ → R := Nat.rec 1 (fun m cur ↦ lieGroupExpStep Ω (m * h) h cur)
    ‖rollout k - LieGroup.dysonSeries A (k * h)‖ ≤
      ‖(1 : R)‖ * Real.exp (T * max Λ M₀) * C_loc * T * h ^ p := by
  intro rollout
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg k) hh).trans hkT
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  let Γ : ℝ := max Λ M₀
  have hΓ_nn : 0 ≤ Γ := le_max_of_le_left hΛ
  have hind : ∀ n : ℕ, (n : ℝ) * h ≤ T →
      ‖rollout n - LieGroup.dysonSeries A (n * h)‖ ≤
        (n : ℝ) * (‖(1 : R)‖ * Real.exp ((n : ℝ) * h * Γ) * C_loc * h ^ (p + 1)) := by
    intro n hnT; induction n with
    | zero => simp [rollout, LieGroup.dysonSeries_zero]
    | succ m ih =>
      have hmT : (m : ℝ) * h ≤ T :=
        le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hh) hnT
      have hm0 : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh
      have hm1T : (m : ℝ) * h + h ≤ T := by
        simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using hnT
      have hcocycle : LieGroup.dysonSeries A ((m + 1 : ℕ) * h) =
          LieGroup.dysonSeries (fun s ↦ A ((m : ℝ) * h + s)) h *
            LieGroup.dysonSeries A ((m : ℝ) * h) := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact dysonSeries_add_eq_dysonSeries_shift_mul hT_nn hA_cont ⟨hm0, hmT⟩ hh hm1T
      have hsplit : rollout (m + 1) - LieGroup.dysonSeries A ((m + 1 : ℕ) * h) =
          NormedSpace.exp (Ω (m * h) h) * (rollout m - LieGroup.dysonSeries A ((m : ℝ) * h)) +
            (NormedSpace.exp (Ω (m * h) h) * LieGroup.dysonSeries A ((m : ℝ) * h) -
              LieGroup.dysonSeries A ((m + 1 : ℕ) * h)) := by
        change lieGroupExpStep Ω (m * h) h (rollout m) - _ = _
        rw [lieGroupExpStep_apply, mul_sub]; abel
      have hstab : ‖NormedSpace.exp (Ω (m * h) h) *
            (rollout m - LieGroup.dysonSeries A ((m : ℝ) * h))‖ ≤
          Real.exp (h * Γ) *
            ((m : ℝ) * (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * Γ) * C_loc * h ^ (p + 1))) :=
        (norm_exp_mul_le _ _).trans (mul_le_mul (Real.exp_le_exp.mpr
          ((hΩ_bnd _ hm0 hm1T).trans (mul_le_mul_of_nonneg_left (le_max_left Λ M₀) hh)))
          (ih hmT) (norm_nonneg _) (Real.exp_pos _).le)
      have hloc : ‖NormedSpace.exp (Ω (m * h) h) * LieGroup.dysonSeries A ((m : ℝ) * h) -
            LieGroup.dysonSeries A ((m + 1 : ℕ) * h)‖ ≤
          C_loc * h ^ (p + 1) * (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * M₀)) := by
        rw [hcocycle]; exact (hloc_bnd _ hm0 hm1T _).trans (mul_le_mul_of_nonneg_left
          (norm_dysonSeries_le hT_nn hA_cont hM₀ ⟨hm0, hmT⟩) (by positivity))
      have h_exp_add : Real.exp (h * Γ) * Real.exp ((m : ℝ) * h * Γ) =
          Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      have h_exp_le : Real.exp ((m : ℝ) * h * M₀) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) :=
        Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_max_right Λ M₀) hm0).trans
          (by push_cast; nlinarith [mul_nonneg hh hΓ_nn]))
      have hL : Real.exp (h * Γ) * ((m : ℝ) *
            (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * Γ) * C_loc * h ^ (p + 1))) =
          (m : ℝ) * (‖(1 : R)‖ * Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) * C_loc * h ^ (p + 1)) := by
        rw [← h_exp_add]; ring
      have hR : C_loc * h ^ (p + 1) * (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * M₀)) ≤
          ‖(1 : R)‖ * Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) * C_loc * h ^ (p + 1) := by
        rw [show C_loc * h ^ (p + 1) * (‖(1 : R)‖ * Real.exp ((m : ℝ) * h * M₀)) =
          (‖(1 : R)‖ * C_loc * h ^ (p + 1)) * Real.exp ((m : ℝ) * h * M₀) by ring]
        exact (mul_le_mul_of_nonneg_left h_exp_le (by positivity)).trans_eq (by ring)
      calc ‖rollout (m + 1) - LieGroup.dysonSeries A ((m + 1 : ℕ) * h)‖
          ≤ _ := by rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hstab hloc)
        _ ≤ _ := add_le_add hL.le hR
        _ = ((m + 1 : ℕ) : ℝ) *
              (‖(1 : R)‖ * Real.exp (((m + 1 : ℕ) : ℝ) * h * Γ) * C_loc * h ^ (p + 1)) := by
            push_cast; ring
  have h_exp_T : Real.exp ((k : ℝ) * h * Γ) ≤ Real.exp (T * Γ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkT hΓ_nn)
  calc ‖rollout k - LieGroup.dysonSeries A (k * h)‖
      ≤ (k : ℝ) * (‖(1 : R)‖ * Real.exp ((k : ℝ) * h * Γ) * C_loc * h ^ (p + 1)) := hind k hkT
    _ ≤ (k : ℝ) * (‖(1 : R)‖ * Real.exp (T * Γ) * C_loc * h ^ (p + 1)) := by gcongr
    _ = ((k : ℝ) * h) * (‖(1 : R)‖ * Real.exp (T * Γ) * C_loc * h ^ p) := by
          rw [_root_.pow_succ]; ring
    _ ≤ T * (‖(1 : R)‖ * Real.exp (T * Γ) * C_loc * h ^ p) := by gcongr
    _ = ‖(1 : R)‖ * Real.exp (T * Γ) * C_loc * T * h ^ p := by ring

end ArbitraryOrderEngine

section TaylorAndBracketHelpers

private lemma norm_le_of_deriv_boundary' {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {G G' : ℝ → R} {B B' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hG0 : G 0 = 0) (hB0 : B 0 = 0)
    (hG_cont : ContinuousOn G (Icc 0 b))
    (hG_deriv : ∀ t ∈ Ico 0 b, HasDerivWithinAt G (G' t) (Ici t) t)
    (hB : ∀ t : ℝ, HasDerivAt B (B' t) t) (hbound : ∀ t ∈ Ico 0 b, ‖G' t‖ ≤ B' t) :
    ‖G b‖ ≤ B b :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary hG_cont hG_deriv (by simp [hG0, hB0])
    hB hbound ⟨hb, le_rfl⟩

private lemma hasDerivWithinAt_Icc_to_Ici {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {g g' : ℝ → R} {a b t : ℝ} (ht : t ∈ Ico a b)
    (hg : ∀ u ∈ Icc a b, HasDerivWithinAt g (g' u) (Icc a b) u) :
    HasDerivWithinAt g (g' t) (Ici t) t :=
  (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio,
    ht.2, fun _ hx ↦ ⟨ht.1.trans (mem_Ici.mp hx.2), (mem_Iio.mp hx.1).le⟩⟩)

private lemma norm_taylor_forward_le {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] :
    ∀ (n : ℕ) {d : ℕ → ℝ → R} {L M : ℝ}, 0 ≤ L →
      (∀ k ≤ n, ∀ u ∈ Icc 0 L, HasDerivWithinAt (d k) (d (k + 1) u) (Icc 0 L) u) →
      (∀ u ∈ Icc 0 L, ‖d (n + 1) u‖ ≤ M) → ∀ u ∈ Icc 0 L,
        ‖d 0 u - ∑ k ∈ Finset.range (n + 1), (u ^ k / (k ! : ℝ)) • d k 0‖ ≤
          M * u ^ (n + 1) / ((n + 1)! : ℝ)
  | 0, d, L, M, hL, hd, hM, u, hu => by
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hL⟩)
    have h0_cont : ContinuousOn (d 0) (Icc 0 u) := fun v hv ↦
      (hd 0 le_rfl v ⟨hv.1, hv.2.trans hu.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right hu.2)
    simpa [Nat.factorial] using norm_le_of_deriv_boundary' hu.1 (by simp) (by simp)
      (h0_cont.sub continuousOn_const)
      (fun v hv ↦ (hasDerivWithinAt_Icc_to_Ici ⟨hv.1, hv.2.trans_le hu.2⟩ (hd 0 le_rfl)).sub_const
        (d 0 0))
      (fun v ↦ ((hasDerivAt_id v).const_mul M).congr_deriv (by ring))
      (fun v hv ↦ hM v ⟨hv.1, hv.2.le.trans hu.2⟩)
  | n + 1, d, L, M, hL, hd, hM, u, hu => by
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hL⟩)
    let P : ℝ → R := fun v ↦ ∑ k ∈ Finset.range (n + 2), (v ^ k / (k ! : ℝ)) • d k 0
    let P' : ℝ → R := fun v ↦ ∑ k ∈ Finset.range (n + 1), (v ^ k / (k ! : ℝ)) • d (k + 1) 0
    have hP_deriv : ∀ v : ℝ, HasDerivAt P (P' v) v := fun v ↦ by
      have hterm : ∀ k ∈ Finset.range (n + 2),
          HasDerivAt (fun w : ℝ ↦ (w ^ k / (k ! : ℝ)) • d k 0)
            (if k = 0 then 0 else (v ^ (k - 1) / ((k - 1)! : ℝ)) • d k 0) v := fun k _ ↦ by
        cases k with
        | zero => simp [hasDerivAt_const]
        | succ k =>
          have hd_poly : HasDerivAt (fun w : ℝ ↦ w ^ (k + 1) / ((k + 1)! : ℝ))
              (v ^ k / (k ! : ℝ)) v := by
            refine ((hasDerivAt_pow (k + 1) v).div_const _).congr_deriv ?_
            rw [Nat.factorial_succ, Nat.cast_mul, show k + 1 - 1 = k from rfl]
            have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hk0]
          simpa using hd_poly.smul_const (d (k + 1) 0)
      refine (HasDerivAt.fun_sum hterm).congr_deriv ?_; rw [Finset.sum_range_succ']; simp [P']
    have h0_cont : ContinuousOn (d 0) (Icc 0 u) := fun v hv ↦
      (hd 0 (Nat.zero_le _) v ⟨hv.1, hv.2.trans hu.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right hu.2)
    have ih := norm_taylor_forward_le n (d := fun k ↦ d (k + 1)) hL
      (fun k hk v hv ↦ hd (k + 1) (Nat.succ_le_succ hk) v hv) hM
    have hB_deriv : ∀ v : ℝ, HasDerivAt (fun w ↦ M * w ^ (n + 2) / ((n + 2)! : ℝ))
        (M * v ^ (n + 1) / ((n + 1)! : ℝ)) v := fun v ↦ by
      refine ((((hasDerivAt_pow (n + 2) v).const_mul M).div_const _)).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, show n + 2 - 1 = n + 1 from rfl]
      have hn0 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn0]
    exact norm_le_of_deriv_boundary' hu.1 (by simp [P, Finset.sum_range_succ']) (by simp)
      (h0_cont.sub (continuous_iff_continuousAt.mpr fun v ↦ (hP_deriv v).continuousAt).continuousOn)
      (fun v hv ↦ (hasDerivWithinAt_Icc_to_Ici ⟨hv.1, hv.2.trans_le hu.2⟩
        (hd 0 (Nat.zero_le _))).sub (hP_deriv v).hasDerivWithinAt)
      hB_deriv (fun v hv ↦ ih v ⟨hv.1, hv.2.le.trans hu.2⟩)

/-- `n`-th order Taylor remainder bound along a derivative chain `d k` on `[a, b]`. -/
theorem norm_taylor_chain_le {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (n : ℕ) {d : ℕ → ℝ → R} {a b M x₀ x : ℝ}
    (hd : ∀ k ≤ n, ∀ u ∈ Icc a b, HasDerivWithinAt (d k) (d (k + 1) u) (Icc a b) u)
    (hM : ∀ u ∈ Icc a b, ‖d (n + 1) u‖ ≤ M) (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) :
    ‖d 0 x - ∑ k ∈ Finset.range (n + 1), ((x - x₀) ^ k / (k ! : ℝ)) • d k x₀‖ ≤
      M * |x - x₀| ^ (n + 1) / ((n + 1)! : ℝ) := by
  rcases le_total x₀ x with hle | hle
  · have hsub : MapsTo (fun v : ℝ ↦ x₀ + v) (Icc 0 (x - x₀)) (Icc a b) := fun v hv ↦
      ⟨hx₀.1.trans (by linarith [hv.1]), (by linarith [hv.2] : x₀ + v ≤ x).trans hx.2⟩
    let d' : ℕ → ℝ → R := fun k v ↦ d k (x₀ + v)
    have hd' : ∀ k ≤ n, ∀ v ∈ Icc 0 (x - x₀),
        HasDerivWithinAt (d' k) (d' (k + 1) v) (Icc 0 (x - x₀)) v := fun k hk v hv ↦
      ((hd k hk (x₀ + v) (hsub hv)).scomp v
        ((hasDerivWithinAt_id v (Icc 0 (x - x₀))).const_add x₀) hsub).congr_deriv (one_smul _ _)
    simpa [d', abs_of_nonneg (sub_nonneg.mpr hle)] using norm_taylor_forward_le n
      (sub_nonneg.mpr hle) hd' (fun v hv ↦ hM (x₀ + v) (hsub hv)) (x - x₀)
      ⟨sub_nonneg.mpr hle, le_rfl⟩
  · have hsub : MapsTo (fun v : ℝ ↦ x₀ - v) (Icc 0 (x₀ - x)) (Icc a b) := fun v hv ↦
      ⟨hx.1.trans (by linarith [hv.2]), (by linarith [hv.1] : x₀ - v ≤ x₀).trans hx₀.2⟩
    let d' : ℕ → ℝ → R := fun k v ↦ ((-1 : ℝ) ^ k) • d k (x₀ - v)
    have hd' : ∀ k ≤ n, ∀ v ∈ Icc 0 (x₀ - x),
        HasDerivWithinAt (d' k) (d' (k + 1) v) (Icc 0 (x₀ - x)) v := fun k hk v hv ↦ by
      have h1 := (hd k hk (x₀ - v) (hsub hv)).scomp v
        ((hasDerivWithinAt_id v (Icc 0 (x₀ - x))).const_sub x₀) hsub
      refine (h1.const_smul ((-1 : ℝ) ^ k)).congr_deriv ?_
      dsimp only [d']; rw [smul_smul, _root_.pow_succ']; congr 1; ring
    have hM' : ∀ v ∈ Icc 0 (x₀ - x), ‖d' (n + 1) v‖ ≤ M := fun v hv ↦ by
      dsimp only [d']; rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow,
        one_mul]; exact hM (x₀ - v) (hsub hv)
    have hres := norm_taylor_forward_le n (sub_nonneg.mpr hle) hd' hM' (x₀ - x)
      ⟨sub_nonneg.mpr hle, le_rfl⟩
    have h_lhs : d' 0 (x₀ - x) -
        ∑ k ∈ Finset.range (n + 1), ((x₀ - x) ^ k / (k ! : ℝ)) • d' k 0 =
        d 0 x - ∑ k ∈ Finset.range (n + 1), ((x - x₀) ^ k / (k ! : ℝ)) • d k x₀ := by
      simp only [d', pow_zero, one_smul, sub_sub_cancel, sub_zero]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, div_mul_eq_mul_div, ← mul_pow, show (x₀ - x) * (-1 : ℝ) = x - x₀ by ring]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, ← h_lhs]; exact hres

private def derivChain5 {R : Type*} (f₀ f₁ f₂ f₃ f₄ : ℝ → R) : ℕ → ℝ → R
  | 0 => f₀ | 1 => f₁ | 2 => f₂ | 3 => f₃ | _ => f₄

private lemma derivChain5_hd {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f₀ f₁ f₂ f₃ f₄ : ℝ → R} {a b : ℝ}
    (hf₁ : ∀ u ∈ Icc a b, HasDerivWithinAt f₀ (f₁ u) (Icc a b) u)
    (hf₂ : ∀ u ∈ Icc a b, HasDerivWithinAt f₁ (f₂ u) (Icc a b) u)
    (hf₃ : ∀ u ∈ Icc a b, HasDerivWithinAt f₂ (f₃ u) (Icc a b) u)
    (hf₄ : ∀ u ∈ Icc a b, HasDerivWithinAt f₃ (f₄ u) (Icc a b) u) :
    ∀ k ≤ 3, ∀ u ∈ Icc a b,
      HasDerivWithinAt (derivChain5 f₀ f₁ f₂ f₃ f₄ k)
        (derivChain5 f₀ f₁ f₂ f₃ f₄ (k + 1) u) (Icc a b) u
  | 0, _, u, hu => hf₁ u hu | 1, _, u, hu => hf₂ u hu
  | 2, _, u, hu => hf₃ u hu | 3, _, u, hu => hf₄ u hu
  | _ + 4, hk, _, _ => absurd hk (by omega)

private lemma norm_comm_le_of_le {R : Type*} [NormedRing R] {a b : R} {A B : ℝ}
    (hA : 0 ≤ A) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b - b * a‖ ≤ 2 * A * B := by
  have hB : 0 ≤ B := (norm_nonneg b).trans hb
  have h1 : ‖a * b‖ ≤ A * B := (norm_mul_le a b).trans (mul_le_mul ha hb (norm_nonneg b) hA)
  have h2 : ‖b * a‖ ≤ B * A := (norm_mul_le b a).trans (mul_le_mul hb ha (norm_nonneg a) hB)
  linarith [norm_sub_le (a * b) (b * a)]

private lemma comm_add_split {R : Type*} [Ring R] (a₁ a₂ b₁ b₂ : R) :
    (a₁ + a₂) * (b₁ + b₂) - (b₁ + b₂) * (a₁ + a₂) =
      (a₁ * b₁ - b₁ * a₁) + (a₁ * b₂ - b₂ * a₁) + (a₂ * b₁ - b₁ * a₂) + (a₂ * b₂ - b₂ * a₂) := by
  noncomm_ring

private lemma comm_smul_both {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] (r s : ℝ) (a b : R) :
    (r • a) * (s • b) - (s • b) * (r • a) = (r * s) • (a * b - b * a) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    mul_comm s r, ← smul_sub]

private lemma comm_smul_left {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] (r : ℝ) (a b : R) :
    (r • a) * b - b * (r • a) = r • (a * b - b * a) := by simpa using comm_smul_both r 1 a b

private lemma comm_smul_right {R : Type*} [Ring R] [Module ℝ R] [IsScalarTower ℝ R R]
    [SMulCommClass ℝ R R] (s : ℝ) (a b : R) :
    a * (s • b) - (s • b) * a = s • (a * b - b * a) := by simpa using comm_smul_both 1 s a b

private lemma nonneg_of_bound_and_lip {R : Type*} [NormedAddCommGroup R] {f : ℝ → R}
    {h M₀ M₁ : ℝ} (hh : 0 < h) (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀)
    (hM₁ : ∀ s₁ ∈ Icc 0 h, ∀ s₂ ∈ Icc 0 h, ‖f s₁ - f s₂‖ ≤ M₁ * |s₁ - s₂|) :
    0 ≤ M₀ ∧ 0 ≤ M₁ := by
  refine ⟨(norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hh.le⟩), ?_⟩
  have h0h := hM₁ h ⟨hh.le, le_rfl⟩ 0 ⟨le_rfl, hh.le⟩
  rw [sub_zero, abs_of_pos hh] at h0h
  exact (mul_nonneg_iff_of_pos_right hh).mp ((norm_nonneg _).trans h0h)

private lemma hasDerivWithinAt_shift {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    {g g' : ℝ → R} {T t h : ℝ} (ht0 : 0 ≤ t) (htT : t + h ≤ T)
    (hg : ∀ s ∈ Icc 0 T, HasDerivWithinAt g (g' s) (Icc 0 T) s) :
    ∀ s ∈ Icc 0 h, HasDerivWithinAt (fun u ↦ g (t + u)) (g' (t + s)) (Icc 0 h) s := fun s hs ↦
  ((hg (t + s) ⟨add_nonneg ht0 hs.1, by linarith [hs.2]⟩).scomp s
    ((hasDerivWithinAt_id s (Icc 0 h)).const_add t)
    fun u hu ↦ ⟨add_nonneg ht0 hu.1, by linarith [hu.2]⟩).congr_deriv (one_smul _ _)

end TaylorAndBracketHelpers

end NumericalAnalysis

/-! ### 2. Fourth-Order Blanes–Casas–Ros Magnus Convergence -/

namespace NumericalAnalysis

section Magnus4Rollout

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- Fixed-step rollout of the fourth-order Blanes–Casas–Ros Magnus method in `R`. -/
def magnus4Rollout (A A' A'' : ℝ → R) (t₀ h : ℝ) (Y₀ : R) : ℕ → R
  | 0 => Y₀
  | k + 1 => magnus4Step A A' A'' (t₀ + k * h) h (magnus4Rollout A A' A'' t₀ h Y₀ k)

lemma magnus4Rollout_def (A A' A'' : ℝ → R) (t₀ h : ℝ) (Y₀ : R) :
    magnus4Rollout A A' A'' t₀ h Y₀ =
      Nat.rec Y₀ (fun k cur ↦ magnus4Step A A' A'' (t₀ + k * h) h cur) := by
  ext k; induction k with | zero => rfl | succ k ih => simp [magnus4Rollout, ih]

@[simp, grind =] lemma magnus4Rollout_zero (A A' A'' : ℝ → R) (t₀ h : ℝ) (Y₀ : R) :
    magnus4Rollout A A' A'' t₀ h Y₀ 0 = Y₀ := rfl

@[simp, grind =] lemma magnus4Rollout_succ (A A' A'' : ℝ → R) (t₀ h : ℝ) (Y₀ : R) (k : ℕ) :
    magnus4Rollout A A' A'' t₀ h Y₀ (k + 1) =
      magnus4Step A A' A'' (t₀ + k * h) h (magnus4Rollout A A' A'' t₀ h Y₀ k) := rfl

private lemma norm_magnus4Gen_le {A A' A'' : ℝ → R} {T t h M₀ M₁ M₂ : ℝ}
    (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀) (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂) :
    ‖magnus4Gen A A' A'' t h‖ ≤ h * M₀ + h ^ 3 * (M₂ / 24 + M₀ * M₁ / 6) := by
  have hT_nn : 0 ≤ T := by linarith
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hmid : t + h / 2 ∈ Icc 0 T := ⟨by linarith, by linarith⟩
  rw [magnus4Gen_def]
  have h1 : ‖h • A (t + h / 2)‖ ≤ h * M₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (hM₀ _ hmid) hh
  have h2 : ‖(h ^ 3 / 24 : ℝ) • A'' (t + h / 2)‖ ≤ h ^ 3 / 24 * M₂ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM₂ _ hmid) (by positivity)
  have h3 : ‖(h ^ 3 / 12 : ℝ) •
        (A (t + h / 2) * A' (t + h / 2) - A' (t + h / 2) * A (t + h / 2))‖ ≤
      h ^ 3 / 12 * (2 * M₀ * M₁) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_comm_le_of_le hM₀_nn (hM₀ _ hmid) (hM₁ _ hmid))
      (by positivity)
  linarith [(norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)]

end Magnus4Rollout

section Magnus4Convergence

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

private lemma norm_magnusTerm_one_le {f : ℝ → R} {h M₀ : ℝ} (hh : 0 ≤ h)
    (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀) : ‖LieGroup.magnusTerm f 1 h‖ ≤ M₀ * h := by
  rw [LieGroup.magnusTerm_one]
  exact (intervalIntegral.norm_integral_le_of_norm_le hh
    (ae_of_all volume fun u hu ↦ hM₀ u ⟨hu.1.le, hu.2⟩)
    (intervalIntegrable_const (c := M₀))).trans_eq (by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring)

private lemma magnusTerm_four_eq (f : ℝ → R) (h : ℝ) :
    LieGroup.magnusTerm f 4 h = ∫ s in (0 : ℝ)..h,
      ((-1 / 2 : ℝ) •
          (LieGroup.magnusTerm f 3 s * f s - f s * LieGroup.magnusTerm f 3 s) +
        (1 / 12 : ℝ) •
          ((LieGroup.magnusTerm f 1 s *
              (LieGroup.magnusTerm f 2 s * f s - f s * LieGroup.magnusTerm f 2 s) -
            (LieGroup.magnusTerm f 2 s * f s - f s * LieGroup.magnusTerm f 2 s) *
              LieGroup.magnusTerm f 1 s) +
           (LieGroup.magnusTerm f 2 s *
              (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) -
            (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) *
              LieGroup.magnusTerm f 2 s))) := by
  rw [LieGroup.magnusTerm_succ]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hB2 : bernoulli 2 = 1 / 6 := by simp [bernoulli_two]
  have hB3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide : Odd 3) (by omega)
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [LieGroup.magnusIntegrand_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, LieGroup.magnusBracket_zero_succ, smul_zero, bernoulli_one,
    Nat.factorial_one, Nat.cast_one, div_one, hB2, Nat.factorial_two, hB3, zero_div,
    Rat.cast_zero, add_zero, LieGroup.magnusBracket_succ, hIcc3,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    Finset.Icc_self, Finset.sum_singleton, LieGroup.magnusBracket_zero_zero,
    show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl, show 3 - 3 = 0 from rfl,
    mul_zero, zero_mul, sub_self, add_zero, zero_add]
  norm_num

private lemma comm_midpoint_alg (A₀ A₁ A₂ g₂ g₃ G₁ G₂ G₃ : R) (s c : ℝ)
    (hg2 : g₂ = ((s - c) ^ 2 / 2) • A₂ + g₃)
    (hG2 : G₂ = (((s - c) ^ 3 + c ^ 3) / 6) • A₂ + G₃)
    (hG1 : G₁ = (((s - c) ^ 2 - c ^ 2) / 2) • A₁ + G₂) :
    let g₁ := (s - c) • A₁ + g₂
    (A₀ + g₁) * (s • A₀ + G₁) - (s • A₀ + G₁) * (A₀ + g₁) =
      (-(s ^ 2 / 2)) • (A₀ * A₁ - A₁ * A₀) + (-s ^ 3 / 3 + c * s ^ 2 / 2) • (A₀ * A₂ - A₂ * A₀) +
        ((A₀ * G₃ - G₃ * A₀) + (g₃ * (s • A₀) - (s • A₀) * g₃) +
          (((s - c) • A₁) * G₂ - G₂ * ((s - c) • A₁)) + (g₂ * G₁ - G₁ * g₂)) := by
  intro g₁
  have h1 : A₀ * G₁ - G₁ * A₀ = (((s - c) ^ 2 - c ^ 2) / 2) • (A₀ * A₁ - A₁ * A₀) +
      (((s - c) ^ 3 + c ^ 3) / 6) • (A₀ * A₂ - A₂ * A₀) + (A₀ * G₃ - G₃ * A₀) := by
    rw [hG1, hG2]
    simp only [mul_add, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]; module
  have h2 : g₁ * (s • A₀) - (s • A₀) * g₁ = (-((s - c) * s)) • (A₀ * A₁ - A₁ * A₀) +
      (-(((s - c) ^ 2 / 2) * s)) • (A₀ * A₂ - A₂ * A₀) + (g₃ * (s • A₀) - (s • A₀) * g₃) := by
    dsimp only [g₁]; rw [hg2]
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub,
      smul_smul]; module
  have h3 : g₁ * G₁ - G₁ * g₁ = ((s - c) • A₁ * G₂ - G₂ * (s - c) • A₁) + (g₂ * G₁ - G₁ * g₂) := by
    dsimp only [g₁]
    have hsplit : ((s - c) • A₁ + g₂) * ((((s - c) ^ 2 - c ^ 2) / 2) • A₁ + G₂) -
        ((((s - c) ^ 2 - c ^ 2) / 2) • A₁ + G₂) * ((s - c) • A₁ + g₂) =
        (((s - c) • A₁) * G₂ - G₂ * ((s - c) • A₁)) +
          (g₂ * ((((s - c) ^ 2 - c ^ 2) / 2) • A₁ + G₂) -
            ((((s - c) ^ 2 - c ^ 2) / 2) • A₁ + G₂) * g₂) := by
      simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]; module
    calc ((s - c) • A₁ + g₂) * G₁ - G₁ * ((s - c) • A₁ + g₂)
        = ((s - c) • A₁ + g₂) * ((((s - c) ^ 2 - c ^ 2) / 2) • A₁ + G₂) -
            ((((s - c) ^ 2 - c ^ 2) / 2) • A₁ + G₂) * ((s - c) • A₁ + g₂) := by rw [hG1]
      _ = _ := hsplit
      _ = _ := by rw [← hG1]
  rw [comm_add_split, comm_smul_right s A₀ A₀, sub_self, smul_zero, zero_add, h1, h2, h3]
  simp only [add_smul]; module

private lemma comm_origin_alg1 (B₀ B₁ e₂ E₁ E₂ : R) (s : ℝ)
    (hE1 : E₁ = (s ^ 2 / 2) • B₁ + E₂) :
    let e₁ := s • B₁ + e₂
    (s • B₀ + E₁) * (B₀ + e₁) - (B₀ + e₁) * (s • B₀ + E₁) =
      (s ^ 2 / 2) • (B₀ * B₁ - B₁ * B₀) +
        (((s • B₀) * e₂ - e₂ * (s • B₀)) + (E₂ * B₀ - B₀ * E₂) + (E₁ * e₁ - e₁ * E₁)) := by
  intro e₁
  have hp1 : (s • B₀) * e₁ - e₁ * (s • B₀) =
      (s ^ 2) • (B₀ * B₁ - B₁ * B₀) + ((s • B₀) * e₂ - e₂ * (s • B₀)) := by
    dsimp only [e₁]
    simp only [mul_add, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub,
      smul_smul]; module
  have hp2 : E₁ * B₀ - B₀ * E₁ = (-(s ^ 2 / 2)) • (B₀ * B₁ - B₁ * B₀) + (E₂ * B₀ - B₀ * E₂) := by
    rw [hE1]
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]; module
  rw [comm_add_split, comm_smul_left s B₀ B₀, sub_self, smul_zero, zero_add, hp1, hp2]
  simp only [smul_sub]; module

private lemma magnusTerm_three_integrand_cancel (B₀ B₁ Ω₁ Ω₂ e₁ E₁ R₂ Rc : R) (s : ℝ)
    (hΩ1 : Ω₁ = s • B₀ + E₁) (hΩ2 : Ω₂ = -((s ^ 3 / 12) • (B₀ * B₁ - B₁ * B₀)) + R₂)
    (hcs : Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁ = (s ^ 2 / 2) • (B₀ * B₁ - B₁ * B₀) + Rc) :
    (-1 / 2 : ℝ) • (Ω₂ * (B₀ + e₁) - (B₀ + e₁) * Ω₂) +
      (1 / 12 : ℝ) • (Ω₁ * (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) -
        (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) * Ω₁) =
      (-1 / 2 : ℝ) • (R₂ * B₀ - B₀ * R₂) + (-1 / 2 : ℝ) • (Ω₂ * e₁ - e₁ * Ω₂) +
        (1 / 12 : ℝ) • ((s • B₀) * Rc - Rc * (s • B₀)) +
        (1 / 12 : ℝ) • (E₁ * (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) -
          (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) * E₁) := by
  set C := B₀ * B₁ - B₁ * B₀
  have hp1 : (-1 / 2 : ℝ) • (Ω₂ * (B₀ + e₁) - (B₀ + e₁) * Ω₂) =
      (s ^ 3 / 24) • (C * B₀ - B₀ * C) +
        ((-1 / 2 : ℝ) • (R₂ * B₀ - B₀ * R₂) + (-1 / 2 : ℝ) • (Ω₂ * e₁ - e₁ * Ω₂)) := by
    have ha : Ω₂ * B₀ - B₀ * Ω₂ = (-(s ^ 3 / 12)) • (C * B₀ - B₀ * C) + (R₂ * B₀ - B₀ * R₂) := by
      rw [hΩ2]; simp only [add_mul, mul_add, neg_mul, mul_neg, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, smul_sub]; module
    have hb : Ω₂ * (B₀ + e₁) - (B₀ + e₁) * Ω₂ = (Ω₂ * B₀ - B₀ * Ω₂) + (Ω₂ * e₁ - e₁ * Ω₂) := by
      noncomm_ring
    rw [hb, ha]; simp only [smul_add, smul_sub, smul_smul]; module
  have hp2 : (1 / 12 : ℝ) • (Ω₁ * (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) -
        (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) * Ω₁) =
      (s ^ 3 / 24) • (B₀ * C - C * B₀) +
        ((1 / 12 : ℝ) • ((s • B₀) * Rc - Rc * (s • B₀)) +
          (1 / 12 : ℝ) • (E₁ * (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) -
            (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) * E₁)) := by
    have ha : (s • B₀) * ((s ^ 2 / 2) • C + Rc) - ((s ^ 2 / 2) • C + Rc) * (s • B₀) =
        (s ^ 3 / 2) • (B₀ * C - C * B₀) + ((s • B₀) * Rc - Rc * (s • B₀)) := by
      simp only [mul_add, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub,
        smul_smul]; module
    have hb : Ω₁ * (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) -
          (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) * Ω₁ =
        ((s • B₀) * ((s ^ 2 / 2) • C + Rc) - ((s ^ 2 / 2) • C + Rc) * (s • B₀)) +
          (E₁ * (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) -
            (Ω₁ * (B₀ + e₁) - (B₀ + e₁) * Ω₁) * E₁) := by
      conv_lhs => arg 1; arg 1; rw [hΩ1]
      conv_lhs => arg 2; arg 2; rw [hΩ1]
      rw [← hcs]; noncomm_ring
    rw [hb, ha]; simp only [smul_add, smul_sub, smul_smul]; module
  rw [hp1, hp2]; simp only [smul_sub]; module

private lemma integral_sub_half_pow (h : ℝ) (k : ℕ) :
    (∫ s in (0 : ℝ)..h, (s - h / 2) ^ k) =
      ((h / 2) ^ (k + 1) - (-(h / 2)) ^ (k + 1)) / ((k : ℝ) + 1) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ k) (h / 2) (a := 0) (b := h),
    integral_pow]; simp only [zero_sub, show h - h / 2 = h / 2 by ring]

private lemma norm_integral_const_bnd {g : ℝ → R} {h B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 h, ‖g s‖ ≤ B) {s : ℝ} (hs : s ∈ Icc 0 h) :
    ‖∫ u in (0 : ℝ)..s, g u‖ ≤ B * h := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le hs.1
    (ae_of_all volume fun u hu ↦ hb u ⟨hu.1.le, hu.2.trans hs.2⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ B) volume 0 s)
  refine hle.trans ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hs.2 hB).trans_eq (mul_comm _ _)

variable [CompleteSpace R]

private lemma norm_integral_sub_midpoint_four_le {f f' f'' f''' f'''' : ℝ → R} {h M₄ : ℝ}
    (hh : 0 ≤ h) (hf_cont : ContinuousOn f (Icc 0 h))
    (hf' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (f' s) (Icc 0 h) s)
    (hf'' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s)
    (hf''' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f'' (f''' s) (Icc 0 h) s)
    (hf'''' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f''' (f'''' s) (Icc 0 h) s)
    (hM₄ : ∀ s ∈ Icc 0 h, ‖f'''' s‖ ≤ M₄) :
    ‖(∫ s in (0 : ℝ)..h, f s) - (h • f (h / 2) + (h ^ 3 / 24) • f'' (h / 2))‖ ≤
      M₄ / 1920 * h ^ 5 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  let d := derivChain5 f f' f'' f''' f''''
  have hc_mem : h / 2 ∈ Icc 0 h := ⟨by linarith, by linarith⟩
  let P : ℝ → R := fun s ↦ f (h / 2) + (s - h / 2) • f' (h / 2) +
    ((s - h / 2) ^ 2 / 2) • f'' (h / 2) + ((s - h / 2) ^ 3 / 6) • f''' (h / 2)
  have hP_int_eval : (∫ s in (0 : ℝ)..h, P s) = h • f (h / 2) + (h ^ 3 / 24) • f'' (h / 2) := by
    have hi0 : IntervalIntegrable (fun _ : ℝ ↦ f (h / 2)) volume 0 h := intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (s - h / 2) • f' (h / 2)) volume 0 h :=
      ((continuous_id.sub continuous_const).smul continuous_const).intervalIntegrable 0 h
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ ((s - h / 2) ^ 2 / 2) • f'' (h / 2)) volume 0 h :=
      ((((continuous_id.sub continuous_const).pow 2).div_const 2).smul
        continuous_const).intervalIntegrable 0 h
    have hi3 : IntervalIntegrable (fun s : ℝ ↦ ((s - h / 2) ^ 3 / 6) • f''' (h / 2)) volume 0 h :=
      ((((continuous_id.sub continuous_const).pow 3).div_const 6).smul
        continuous_const).intervalIntegrable 0 h
    dsimp only [P]
    rw [intervalIntegral.integral_add ((hi0.add hi1).add hi2) hi3,
      intervalIntegral.integral_add (hi0.add hi1) hi2,
      intervalIntegral.integral_add hi0 hi1, intervalIntegral.integral_const, sub_zero,
      intervalIntegral.integral_smul_const,
      show (∫ x : ℝ in (0 : ℝ)..h, ((x - h / 2) ^ 2 / 2) • f'' (h / 2)) =
        (∫ x : ℝ in (0 : ℝ)..h, ((x - h / 2) ^ 2 / 2)) • f'' (h / 2) from
        intervalIntegral.integral_smul_const _ _,
      show (∫ x : ℝ in (0 : ℝ)..h, ((x - h / 2) ^ 3 / 6) • f''' (h / 2)) =
        (∫ x : ℝ in (0 : ℝ)..h, ((x - h / 2) ^ 3 / 6)) • f''' (h / 2) from
        intervalIntegral.integral_smul_const _ _,
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      show (∫ x : ℝ in (0 : ℝ)..h, x - h / 2) = ∫ x : ℝ in (0 : ℝ)..h, (x - h / 2) ^ 1 by
        simp only [pow_one],
      integral_sub_half_pow h 1, integral_sub_half_pow h 2, integral_sub_half_pow h 3]
    norm_num [sub_eq_add_neg]; ring_nf; simp
  have hP_c : Continuous P :=
    (((continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).add
      ((((continuous_id.sub continuous_const).pow 2).div_const 2).smul continuous_const)).add
      ((((continuous_id.sub continuous_const).pow 3).div_const 6).smul continuous_const))
  rw [← hP_int_eval, ← intervalIntegral.integral_sub (hf_cont.intervalIntegrable_of_Icc hh)
    (hP_c.intervalIntegrable 0 h)]
  have hbound : ∀ s ∈ Icc 0 h, ‖f s - P s‖ ≤ M₄ / 24 * (s - h / 2) ^ 4 := fun s hs ↦ by
    have ht := norm_taylor_chain_le 3 (d := d) (derivChain5_hd hf' hf'' hf''' hf'''') hM₄ hc_mem hs
    have h3f : ((3 : ℕ)! : ℝ) = 6 := by norm_num
    have h4f : ((4 : ℕ)! : ℝ) = 24 := by norm_num
    have hP_eq : ∑ k ∈ Finset.range 4, ((s - h / 2) ^ k / (k ! : ℝ)) • d k (h / 2) = P s := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat, d, derivChain5]
      rw [h3f]
    have hpow4 : |s - h / 2| ^ 4 = (s - h / 2) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    rw [hP_eq, h4f, hpow4] at ht; exact ht.trans_eq (by ring)
  have hmaj : IntervalIntegrable (fun s : ℝ ↦ M₄ / 24 * (s - h / 2) ^ 4) volume 0 h :=
    (((continuous_id.sub continuous_const).pow 4).const_mul (M₄ / 24)).intervalIntegrable 0 h
  refine (intervalIntegral.norm_integral_le_of_norm_le hh
    (ae_of_all volume fun s hs ↦ hbound s ⟨hs.1.le, hs.2⟩) hmaj).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_sub_half_pow h 4]; ring

private lemma magnus_taylor_split_data {f f' f'' : ℝ → R} {h M₁ M₂ x₀ : ℝ} (hh : 0 ≤ h)
    (hf_cont : ContinuousOn f (Icc 0 h))
    (hf' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (f' s) (Icc 0 h) s)
    (hf'' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s)
    (hM₁ : ∀ s ∈ Icc 0 h, ‖f' s‖ ≤ M₁) (hM₂ : ∀ s ∈ Icc 0 h, ‖f'' s‖ ≤ M₂)
    (hx₀ : x₀ ∈ Icc 0 h) {r : ℝ} (hr : ∀ s ∈ Icc 0 h, |s - x₀| ≤ r) :
    let r₁ : ℝ → R := fun s ↦ f s - f x₀
    let r₂ : ℝ → R := fun s ↦ r₁ s - (s - x₀) • f' x₀
    let R₁ : ℝ → R := fun s ↦ ∫ u in (0 : ℝ)..s, r₁ u
    let R₂ : ℝ → R := fun s ↦ ∫ u in (0 : ℝ)..s, r₂ u
    (∀ s ∈ Icc 0 h, ‖r₁ s‖ ≤ M₁ * r ∧ ‖r₂ s‖ ≤ M₂ * r ^ 2 / 2) ∧
    (∀ s ∈ Icc 0 h, LieGroup.magnusTerm f 1 s = s • f x₀ + R₁ s ∧
      R₁ s = (((s - x₀) ^ 2 - x₀ ^ 2) / 2) • f' x₀ + R₂ s) := by
  intro r₁ r₂ R₁ R₂
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hh⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hh⟩)
  have hr_nn : 0 ≤ r := (abs_nonneg (0 - x₀)).trans (hr 0 ⟨le_rfl, hh⟩)
  let d := derivChain5 f f' f'' f'' f''
  have hd : ∀ k ≤ 1, ∀ u ∈ Icc 0 h, HasDerivWithinAt (d k) (d (k + 1) u) (Icc 0 h) u :=
    fun k hk u hu ↦ by interval_cases k <;> [exact hf' u hu; exact hf'' u hu]
  have hr₁_c : ContinuousOn r₁ (Icc 0 h) := hf_cont.sub continuousOn_const
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, fun s hs ↦ ⟨?_, ?_⟩⟩
  · have ht := norm_taylor_chain_le 0 (fun k hk ↦ hd k (by omega)) hM₁ hx₀ hs
    exact (by simpa [r₁, d, derivChain5] using ht : ‖r₁ s‖ ≤ M₁ * |s - x₀|).trans
      (mul_le_mul_of_nonneg_left (hr s hs) hM₁_nn)
  · have ht := norm_taylor_chain_le 1 hd hM₂ hx₀ hs
    have h2 : ‖r₂ s‖ ≤ M₂ * |s - x₀| ^ 2 / 2 := by
      simpa [r₂, r₁, d, derivChain5, Finset.sum_range_succ, sub_sub] using ht
    exact h2.trans (by gcongr; exact hr s hs)
  · rw [LieGroup.magnusTerm_one]
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hf_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
      (intervalIntegrable_const (c := f x₀))
    rw [intervalIntegral.integral_const, sub_zero] at hsub; exact eq_add_of_sub_eq' hsub.symm
  · have hi_lin : IntervalIntegrable (fun u : ℝ ↦ (u - x₀) • f' x₀) volume 0 s :=
      ((continuous_id.sub continuous_const).smul continuous_const).intervalIntegrable 0 s
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hr₁_c.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1) hi_lin
    rw [intervalIntegral.integral_smul_const,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) x₀ (a := 0) (b := s),
      integral_id, zero_sub] at hsub
    have heq : ((s - x₀) ^ 2 - (-x₀) ^ 2) / 2 = ((s - x₀) ^ 2 - x₀ ^ 2) / 2 := by ring
    rw [heq] at hsub; exact eq_add_of_sub_eq' hsub.symm

private lemma norm_magnusTerm_two_sub_comm_le {f f' f'' f''' : ℝ → R} {h M₀ M₁ M₂ M₃ : ℝ}
    (hh : 0 ≤ h) (hf_cont : ContinuousOn f (Icc 0 h))
    (hf' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (f' s) (Icc 0 h) s)
    (hf'' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s)
    (hf''' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f'' (f''' s) (Icc 0 h) s)
    (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀) (hM₁ : ∀ s ∈ Icc 0 h, ‖f' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 h, ‖f'' s‖ ≤ M₂) (hM₃ : ∀ s ∈ Icc 0 h, ‖f''' s‖ ≤ M₃) :
    ‖LieGroup.magnusTerm f 2 h -
        (-(h ^ 3 / 12) : ℝ) • (f (h / 2) * f' (h / 2) - f' (h / 2) * f (h / 2))‖ ≤
      (M₀ * M₃ / 24 + M₁ * M₂ / 8) * h ^ 5 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hh⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hh⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hh⟩)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, hh⟩)
  have hc_mem : h / 2 ∈ Icc 0 h := ⟨by linarith, by linarith⟩
  have hsc : ∀ s ∈ Icc 0 h, |s - h / 2| ≤ h / 2 := fun s hs ↦
    abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨hbnd, hsp⟩ := magnus_taylor_split_data hh hf_cont hf' hf'' hM₁ hM₂ hc_mem hsc
  let A₀ := f (h / 2); let A₁ := f' (h / 2); let A₂ := f'' (h / 2)
  let g₁ : ℝ → R := fun s ↦ f s - A₀
  let g₂ : ℝ → R := fun s ↦ g₁ s - (s - h / 2) • A₁
  let g₃ : ℝ → R := fun s ↦ g₂ s - ((s - h / 2) ^ 2 / 2) • A₂
  let G₁ : ℝ → R := fun s ↦ ∫ u in (0 : ℝ)..s, g₁ u
  let G₂ : ℝ → R := fun s ↦ ∫ u in (0 : ℝ)..s, g₂ u
  let G₃ : ℝ → R := fun s ↦ ∫ u in (0 : ℝ)..s, g₃ u
  have hg₃_bnd : ∀ s ∈ Icc 0 h, ‖g₃ s‖ ≤ M₃ * h ^ 3 / 48 := fun s hs ↦ by
    let d3 := derivChain5 f f' f'' f''' f'''
    have hd3 : ∀ k ≤ 2, ∀ u ∈ Icc 0 h, HasDerivWithinAt (d3 k) (d3 (k + 1) u) (Icc 0 h) u :=
      fun k hk u hu ↦ by interval_cases k <;> [exact hf' u hu; exact hf'' u hu; exact hf''' u hu]
    have ht := norm_taylor_chain_le 2 hd3 hM₃ hc_mem hs
    have hfac3 : ((3 : ℕ)! : ℝ) = 6 := by norm_num
    rw [hfac3] at ht
    have h3 : ‖g₃ s‖ ≤ M₃ * |s - h / 2| ^ 3 / 6 := by
      simpa [g₃, g₂, g₁, A₀, A₁, A₂, d3, derivChain5, Finset.sum_range_succ, sub_sub] using ht
    calc ‖g₃ s‖ ≤ M₃ * |s - h / 2| ^ 3 / 6 := h3
      _ ≤ M₃ * (h / 2) ^ 3 / 6 := by gcongr; exact hsc s hs
      _ = M₃ * h ^ 3 / 48 := by ring
  have hG₁_bnd : ∀ s ∈ Icc 0 h, ‖G₁ s‖ ≤ M₁ * h ^ 2 / 2 := fun s hs ↦
    (norm_integral_const_bnd (by positivity) (fun u hu ↦ (hbnd u hu).1) hs).trans_eq (by ring)
  have hG₂_bnd : ∀ s ∈ Icc 0 h, ‖G₂ s‖ ≤ M₂ * h ^ 3 / 8 := fun s hs ↦
    (norm_integral_const_bnd (by positivity) (fun u hu ↦ (hbnd u hu).2) hs).trans_eq (by ring)
  have hG₃_bnd : ∀ s ∈ Icc 0 h, ‖G₃ s‖ ≤ M₃ * h ^ 4 / 48 := fun s hs ↦
    (norm_integral_const_bnd (by positivity) hg₃_bnd hs).trans_eq (by ring)
  have hG₂_split : ∀ s ∈ Icc 0 h,
      G₂ s = (((s - h / 2) ^ 3 + (h / 2) ^ 3) / 6) • A₂ + G₃ s := fun s hs ↦ by
    have hg₂_c : ContinuousOn g₂ (Icc 0 h) :=
      (hf_cont.sub continuousOn_const).sub
        ((continuous_id.sub continuous_const).continuousOn.smul continuousOn_const)
    have hi_q : IntervalIntegrable (fun u : ℝ ↦ ((u - h / 2) ^ 2 / 2) • A₂) volume 0 s :=
      ((((continuous_id.sub continuous_const).pow 2).div_const 2).smul
        continuous_const).intervalIntegrable 0 s
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hg₂_c.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1) hi_q
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) (h / 2) (a := 0) (b := s),
      integral_pow, zero_sub] at hsub
    have heq : ((s - h / 2) ^ (2 + 1) - (-(h / 2)) ^ (2 + 1)) / ((2 : ℕ) + 1) / 2 =
        ((s - h / 2) ^ 3 + (h / 2) ^ 3) / 6 := by norm_num; ring
    rw [heq] at hsub; exact eq_add_of_sub_eq' hsub.symm
  let comm01 : R := A₀ * A₁ - A₁ * A₀
  let comm02 : R := A₀ * A₂ - A₂ * A₀
  let rem : ℝ → R := fun s ↦
    (A₀ * G₃ s - G₃ s * A₀) + (g₃ s * (s • A₀) - (s • A₀) * g₃ s) +
      (((s - h / 2) • A₁) * G₂ s - G₂ s * ((s - h / 2) • A₁)) + (g₂ s * G₁ s - G₁ s * g₂ s)
  have hcomm_split : ∀ s ∈ Icc 0 h,
      f s * LieGroup.magnusTerm f 1 s - LieGroup.magnusTerm f 1 s * f s =
        (-(s ^ 2 / 2)) • comm01 + (-s ^ 3 / 3 + (h / 2) * s ^ 2 / 2) • comm02 + rem s :=
    fun s hs ↦ by
      have halg := comm_midpoint_alg A₀ A₁ A₂ (g₂ s) (g₃ s) (G₁ s) (G₂ s) (G₃ s) s (h / 2)
        (by simp [g₂, g₃]) (hG₂_split s hs) (hsp s hs).2
      have hf1 : f s = A₀ + ((s - h / 2) • A₁ + g₂ s) := by simp [g₁, g₂]
      rw [hf1, (hsp s hs).1]; exact halg
  have hrem_bnd : ∀ s ∈ Icc 0 h, ‖rem s‖ ≤ (M₀ * M₃ / 12 + M₁ * M₂ / 4) * h ^ 4 := fun s hs ↦ by
    have ht1 : ‖A₀ * G₃ s - G₃ s * A₀‖ ≤ M₀ * M₃ / 24 * h ^ 4 :=
      (norm_comm_le_of_le hM₀_nn (hM₀ _ hc_mem) (hG₃_bnd s hs)).trans_eq (by ring)
    have hsA₀ : ‖s • A₀‖ ≤ h * M₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_mul hs.2 (hM₀ _ hc_mem) (norm_nonneg _) hh
    have ht2 : ‖g₃ s * (s • A₀) - (s • A₀) * g₃ s‖ ≤ M₀ * M₃ / 24 * h ^ 4 :=
      (norm_comm_le_of_le (by positivity) (hg₃_bnd s hs) hsA₀).trans_eq (by ring)
    have hscA₁ : ‖(s - h / 2) • A₁‖ ≤ M₁ * (h / 2) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hsc s hs) (hM₁ _ hc_mem) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have ht3 : ‖((s - h / 2) • A₁) * G₂ s - G₂ s * ((s - h / 2) • A₁)‖ ≤ M₁ * M₂ / 8 * h ^ 4 :=
      (norm_comm_le_of_le (by positivity) hscA₁ (hG₂_bnd s hs)).trans_eq (by ring)
    have ht4 : ‖g₂ s * G₁ s - G₁ s * g₂ s‖ ≤ M₁ * M₂ / 8 * h ^ 4 :=
      (norm_comm_le_of_le (by positivity) (hbnd s hs).2 (hG₁_bnd s hs)).trans_eq (by ring)
    dsimp only [rem]
    linarith [(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4)]
  have hΩ₁_cont := LieGroup.continuousOn_magnusTerm hh hf_cont 1
  have hp1_c : Continuous fun s : ℝ ↦ (-(s ^ 2 / 2)) • comm01 :=
    ((continuous_pow 2).div_const 2).neg.smul continuous_const
  have hp2_c : Continuous fun s : ℝ ↦ (-s ^ 3 / 3 + (h / 2) * s ^ 2 / 2) • comm02 :=
    ((((continuous_pow 3).neg.div_const 3).add
      (((continuous_pow 2).const_mul (h / 2)).div_const 2)).smul continuous_const)
  have hrem_c : ContinuousOn rem (Icc 0 h) :=
    (((hf_cont.mul hΩ₁_cont).sub (hΩ₁_cont.mul hf_cont)).sub
      (hp1_c.add hp2_c).continuousOn).congr fun s hs ↦ by
        change rem s = (f s * LieGroup.magnusTerm f 1 s - LieGroup.magnusTerm f 1 s * f s) -
          ((-(s ^ 2 / 2)) • comm01 + (-s ^ 3 / 3 + (h / 2) * s ^ 2 / 2) • comm02)
        rw [hcomm_split s hs]; abel
  have hp1_val : (∫ s in (0 : ℝ)..h, (-(s ^ 2 / 2)) • comm01) = (-(h ^ 3 / 6)) • comm01 := by
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_neg,
      intervalIntegral.integral_div, integral_pow]; congr 1; ring
  have hp2_val : (∫ s in (0 : ℝ)..h, (-s ^ 3 / 3 + (h / 2) * s ^ 2 / 2) • comm02) = 0 := by
    rw [intervalIntegral.integral_smul_const]
    have hint0 : (∫ s in (0 : ℝ)..h, (-s ^ 3 / 3 + (h / 2) * s ^ 2 / 2)) = 0 := by
      rw [show (fun s : ℝ ↦ -s ^ 3 / 3 + (h / 2) * s ^ 2 / 2) =
          fun s ↦ (-1 / 3 : ℝ) * s ^ 3 + (h / 4) * s ^ 2 by ext s; ring,
        intervalIntegral.integral_add
          (((continuous_pow 3).const_mul (-1 / 3 : ℝ)).intervalIntegrable 0 h)
          (((continuous_pow 2).const_mul (h / 4)).intervalIntegrable 0 h),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow]; ring
    rw [hint0, zero_smul]
  have h_int_eq : (∫ s in (0 : ℝ)..h,
        (f s * LieGroup.magnusTerm f 1 s - LieGroup.magnusTerm f 1 s * f s)) -
      (-(h ^ 3 / 6) : ℝ) • comm01 = ∫ s in (0 : ℝ)..h, rem s := by
    rw [intervalIntegral.integral_congr (a := (0 : ℝ)) (b := h) fun s hs ↦
        hcomm_split s (by rwa [uIcc_of_le hh] at hs),
      intervalIntegral.integral_add
        ((hp1_c.intervalIntegrable 0 h).add (hp2_c.intervalIntegrable 0 h))
        (hrem_c.intervalIntegrable_of_Icc hh),
      intervalIntegral.integral_add (hp1_c.intervalIntegrable 0 h) (hp2_c.intervalIntegrable 0 h),
      hp1_val, hp2_val, add_zero, add_sub_cancel_left]
  rw [LieGroup.magnusTerm_two, show (-(h ^ 3 / 12) : ℝ) • comm01 =
    (1 / 2 : ℝ) • ((-(h ^ 3 / 6) : ℝ) • comm01) by rw [smul_smul]; congr 1; ring,
    ← smul_sub, h_int_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le hh
    (ae_of_all volume fun s hs ↦ hrem_bnd s ⟨hs.1.le, hs.2⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (M₀ * M₃ / 12 + M₁ * M₂ / 4) * h ^ 4)
      volume 0 h)
  refine (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private lemma norm_comm_magnusTerm_one_le {f : ℝ → R} {h M₀ M₁ : ℝ} (hh : 0 ≤ h)
    (hf_cont : ContinuousOn f (Icc 0 h)) (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀)
    (hM₁ : ∀ s₁ ∈ Icc 0 h, ∀ s₂ ∈ Icc 0 h, ‖f s₁ - f s₂‖ ≤ M₁ * |s₁ - s₂|) :
    ‖LieGroup.magnusTerm f 1 h * f h - f h * LieGroup.magnusTerm f 1 h‖ ≤
      3 * M₀ * M₁ * h ^ 2 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  obtain ⟨hM₀_nn, hM₁_nn⟩ := nonneg_of_bound_and_lip hh_pos hM₀ hM₁
  let J : R := ∫ u in (0 : ℝ)..h, (f u - f 0)
  have h1_split : LieGroup.magnusTerm f 1 h = h • f 0 + J := by
    rw [LieGroup.magnusTerm_one]
    have hsub := intervalIntegral.integral_sub (μ := volume) (hf_cont.intervalIntegrable_of_Icc hh)
      (intervalIntegrable_const (c := f 0))
    rw [intervalIntegral.integral_const, sub_zero] at hsub; exact eq_add_of_sub_eq' hsub.symm
  have hint_diff : ‖J‖ ≤ M₁ * h ^ 2 / 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hh
      (ae_of_all volume fun u hu ↦ by
        simpa [abs_of_nonneg hu.1.le] using hM₁ u ⟨hu.1.le, hu.2⟩ 0 ⟨le_rfl, hh⟩)
      ((continuous_id.const_mul M₁).intervalIntegrable 0 h)
    refine hle.trans_eq ?_; dsimp only [id]; rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hsplit : LieGroup.magnusTerm f 1 h * f h - f h * LieGroup.magnusTerm f 1 h =
      ((h • f 0) * (f h - f 0) - (f h - f 0) * (h • f 0)) + (J * f h - f h * J) := by
    rw [h1_split, show f h = f 0 + (f h - f 0) by abel, comm_add_split,
      comm_smul_left h (f 0) (f 0), sub_self, smul_zero, zero_add]
    noncomm_ring
  have hfd : ‖f h - f 0‖ ≤ M₁ * h := by
    simpa [abs_of_nonneg hh] using hM₁ h ⟨hh, le_rfl⟩ 0 ⟨le_rfl, hh⟩
  have hh0 : ‖h • f 0‖ ≤ h * M₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh]
    exact mul_le_mul_of_nonneg_left (hM₀ 0 ⟨le_rfl, hh⟩) hh
  have ht1 : ‖(h • f 0) * (f h - f 0) - (f h - f 0) * (h • f 0)‖ ≤ 2 * M₀ * M₁ * h ^ 2 :=
    (norm_comm_le_of_le (by positivity) hh0 hfd).trans_eq (by ring)
  have ht2 : ‖J * f h - f h * J‖ ≤ M₀ * M₁ * h ^ 2 :=
    (norm_comm_le_of_le (by positivity) hint_diff (hM₀ h ⟨hh, le_rfl⟩)).trans_eq (by ring)
  rw [hsplit]; exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

private lemma norm_magnusTerm_three_bnd_le {f : ℝ → R} {h M₀ M₁ : ℝ} (hh : 0 ≤ h)
    (hf_cont : ContinuousOn f (Icc 0 h)) (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀)
    (hM₁ : ∀ s₁ ∈ Icc 0 h, ∀ s₂ ∈ Icc 0 h, ‖f s₁ - f s₂‖ ≤ M₁ * |s₁ - s₂|) :
    ‖LieGroup.magnusTerm f 3 h‖ ≤ (1 / 4 : ℝ) * M₀ ^ 2 * M₁ * h ^ 4 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  obtain ⟨hM₀_nn, hM₁_nn⟩ := nonneg_of_bound_and_lip hh_pos hM₀ hM₁
  rw [LieGroup.magnusTerm_three]
  have hle := intervalIntegral.norm_integral_le_of_norm_le hh (ae_of_all volume fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1.le; have hsIcc : s ∈ Icc 0 h := ⟨hs0, hs.2⟩
    have hc_s := hf_cont.mono (Icc_subset_Icc_right hs.2)
    have hM₀_s : ∀ u ∈ Icc 0 s, ‖f u‖ ≤ M₀ := fun u hu ↦ hM₀ u ⟨hu.1, hu.2.trans hs.2⟩
    have hM₁_s : ∀ u ∈ Icc 0 s, ∀ v ∈ Icc 0 s, ‖f u - f v‖ ≤ M₁ * |u - v| :=
      fun u hu v hv ↦ hM₁ u ⟨hu.1, hu.2.trans hs.2⟩ v ⟨hv.1, hv.2.trans hs.2⟩
    have ha : ‖(-1 / 2 : ℝ) •
          (LieGroup.magnusTerm f 2 s * f s - f s * LieGroup.magnusTerm f 2 s)‖ ≤
        (1 / 2 : ℝ) * M₀ ^ 2 * M₁ * s ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), neg_div, neg_neg]
      exact (mul_le_mul_of_nonneg_left (norm_comm_le_of_le (by positivity)
        (norm_magnusTerm_two_le hs0 hc_s hM₀_s hM₁_s) (hM₀ s hsIcc)) (by norm_num)).trans_eq
        (by ring)
    have hb : ‖(1 / 12 : ℝ) • (LieGroup.magnusTerm f 1 s *
            (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) -
          (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) *
            LieGroup.magnusTerm f 1 s)‖ ≤
        (1 / 2 : ℝ) * M₀ ^ 2 * M₁ * s ^ 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact (mul_le_mul_of_nonneg_left (norm_comm_le_of_le (by positivity)
        (norm_magnusTerm_one_le hs0 hM₀_s) (norm_comm_magnusTerm_one_le hs0 hc_s hM₀_s hM₁_s))
        (by norm_num)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring))
    (((continuous_pow 3).const_mul (M₀ ^ 2 * M₁)).intervalIntegrable 0 h)
  refine hle.trans_eq ?_; rw [intervalIntegral.integral_const_mul, integral_pow]; ring

private lemma norm_magnusTerm_three_order5_le {f f' f'' : ℝ → R} {h M₀ M₁ M₂ : ℝ} (hh : 0 ≤ h)
    (hf_cont : ContinuousOn f (Icc 0 h))
    (hf' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (f' s) (Icc 0 h) s)
    (hf'' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s)
    (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀) (hM₁ : ∀ s ∈ Icc 0 h, ‖f' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 h, ‖f'' s‖ ≤ M₂) :
    ‖LieGroup.magnusTerm f 3 h‖ ≤
      (7 / 90 * M₀ ^ 2 * M₂ + 5 / 24 * M₀ * M₁ ^ 2) * h ^ 5 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hh⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hh⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hh⟩)
  have h0_mem : (0 : ℝ) ∈ Icc 0 h := ⟨le_rfl, hh⟩
  obtain ⟨_, hsp⟩ := magnus_taylor_split_data hh hf_cont hf' hf'' hM₁ hM₂ h0_mem
    (fun s hs ↦ by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2)
  let B₀ := f 0; let B₁ := f' 0
  let e₁ : ℝ → R := fun s ↦ f s - B₀
  let e₂ : ℝ → R := fun s ↦ e₁ s - s • B₁
  let E₁ : ℝ → R := fun s ↦ ∫ u in (0 : ℝ)..s, e₁ u
  let E₂ : ℝ → R := fun s ↦ ∫ u in (0 : ℝ)..s, e₂ u
  let d2 := derivChain5 f f' f'' f'' f''
  have hd2 : ∀ k ≤ 1, ∀ u ∈ Icc 0 h, HasDerivWithinAt (d2 k) (d2 (k + 1) u) (Icc 0 h) u :=
    fun k hk u hu ↦ by interval_cases k <;> [exact hf' u hu; exact hf'' u hu]
  have he₁_bnd : ∀ s ∈ Icc 0 h, ‖e₁ s‖ ≤ M₁ * s := fun s hs ↦ by
    simpa [e₁, B₀, d2, derivChain5, abs_of_nonneg hs.1] using
      norm_taylor_chain_le 0 (fun k hk ↦ hd2 k (by omega)) hM₁ h0_mem hs
  have he₂_bnd : ∀ s ∈ Icc 0 h, ‖e₂ s‖ ≤ M₂ * s ^ 2 / 2 := fun s hs ↦ by
    simpa [e₂, e₁, B₀, B₁, d2, derivChain5, Finset.sum_range_succ, sub_sub,
      abs_of_nonneg hs.1] using norm_taylor_chain_le 1 hd2 hM₂ h0_mem hs
  have hE₁_bnd : ∀ s ∈ Icc 0 h, ‖E₁ s‖ ≤ M₁ * s ^ 2 / 2 := fun s hs ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hs.1
      (ae_of_all volume fun u hu ↦ he₁_bnd u ⟨hu.1.le, hu.2.trans hs.2⟩)
      ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
    refine hle.trans_eq ?_; rw [intervalIntegral.integral_const_mul, integral_id]; ring
  have hE₂_bnd : ∀ s ∈ Icc 0 h, ‖E₂ s‖ ≤ M₂ * s ^ 3 / 6 := fun s hs ↦ by
    have hle := intervalIntegral.norm_integral_le_of_norm_le hs.1
      (ae_of_all volume fun u hu ↦ he₂_bnd u ⟨hu.1.le, hu.2.trans hs.2⟩)
      ((((continuous_pow 2).const_mul M₂).div_const 2).intervalIntegrable 0 s)
    refine hle.trans_eq ?_
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]; ring
  have hE₁_eq : ∀ s ∈ Icc 0 h, E₁ s = (s ^ 2 / 2) • B₁ + E₂ s := fun s hs ↦ by
    simpa [E₁, E₂, e₁, e₂, B₀, B₁] using (hsp s hs).2
  have hΩ₁_eq : ∀ s ∈ Icc 0 h, LieGroup.magnusTerm f 1 s = s • B₀ + E₁ s := fun s hs ↦ by
    simpa [sub_zero, B₀, E₁, e₁] using (hsp s hs).1
  let comm01 : R := B₀ * B₁ - B₁ * B₀
  let Rc : ℝ → R := fun s ↦
    ((s • B₀) * e₂ s - e₂ s * (s • B₀)) + (E₂ s * B₀ - B₀ * E₂ s) + (E₁ s * e₁ s - e₁ s * E₁ s)
  have hcomm_split : ∀ s ∈ Icc 0 h,
      LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s =
        (s ^ 2 / 2) • comm01 + Rc s := fun s hs ↦ by
    have ha := comm_origin_alg1 B₀ B₁ (e₂ s) (E₁ s) (E₂ s) s (hE₁_eq s hs)
    dsimp only at ha
    rw [(show s • B₁ + e₂ s = e₁ s by simp [e₂])] at ha
    rw [hΩ₁_eq s hs, (show f s = B₀ + e₁ s by simp [e₁])]
    exact ha
  have hRc_bnd : ∀ s ∈ Icc 0 h, ‖Rc s‖ ≤ (4 / 3 * M₀ * M₂ + M₁ ^ 2) * s ^ 3 := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1
    have hsB₀ : ‖s • B₀‖ ≤ s * M₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left (hM₀ 0 h0_mem) hs0
    have ht1 : ‖(s • B₀) * e₂ s - e₂ s * (s • B₀)‖ ≤ M₀ * M₂ * s ^ 3 :=
      (norm_comm_le_of_le (by positivity) hsB₀ (he₂_bnd s hs)).trans_eq (by ring)
    have ht2 : ‖E₂ s * B₀ - B₀ * E₂ s‖ ≤ M₀ * M₂ / 3 * s ^ 3 :=
      (norm_comm_le_of_le (by positivity) (hE₂_bnd s hs) (hM₀ 0 h0_mem)).trans_eq (by ring)
    have ht3 : ‖E₁ s * e₁ s - e₁ s * E₁ s‖ ≤ M₁ ^ 2 * s ^ 3 :=
      (norm_comm_le_of_le (by positivity) (hE₁_bnd s hs) (he₁_bnd s hs)).trans_eq (by ring)
    dsimp only [Rc]; linarith [(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ht1 ht2)) ht3)]
  have hRc_cont : ContinuousOn Rc (Icc 0 h) := by
    have hΩ₁_c := LieGroup.continuousOn_magnusTerm hh hf_cont 1
    refine (((hΩ₁_c.mul hf_cont).sub (hf_cont.mul hΩ₁_c)).sub
      (((continuous_pow 2).div_const 2).smul continuous_const).continuousOn).congr
        fun s hs ↦ by
          change Rc s = (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) -
            (s ^ 2 / 2) • comm01
          rw [hcomm_split s hs, add_sub_cancel_left]
  let R₂ : ℝ → R := fun s ↦ LieGroup.magnusTerm f 2 s + (s ^ 3 / 12) • comm01
  have hR₂_bnd : ∀ s ∈ Icc 0 h, ‖R₂ s‖ ≤ (M₀ * M₂ / 6 + M₁ ^ 2 / 8) * s ^ 4 := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1
    have hR₂_eq : R₂ s = (-1 / 2 : ℝ) • ∫ u in (0 : ℝ)..s, Rc u := by
      dsimp only [R₂]
      rw [LieGroup.magnusTerm_two]
      have hcongr : (∫ u in (0 : ℝ)..s, (f u * LieGroup.magnusTerm f 1 u -
            LieGroup.magnusTerm f 1 u * f u)) =
          ∫ u in (0 : ℝ)..s, -((u ^ 2 / 2) • comm01 + Rc u) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hs0] at hu; rw [← hcomm_split u ⟨hu.1, hu.2.trans hs.2⟩]; abel
      have hi_c : IntervalIntegrable (fun u : ℝ ↦ (u ^ 2 / 2) • comm01) volume 0 s :=
        (((continuous_pow 2).div_const 2).smul continuous_const).intervalIntegrable 0 s
      rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_add hi_c
        ((hRc_cont.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs0),
        intervalIntegral.integral_smul_const, intervalIntegral.integral_div, integral_pow]
      rw [smul_neg, smul_add, smul_smul]; module
    rw [hR₂_eq, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), neg_div, neg_neg]
    have hle := intervalIntegral.norm_integral_le_of_norm_le hs0
      (ae_of_all volume fun u hu ↦ hRc_bnd u ⟨hu.1.le, hu.2.trans hs.2⟩)
      (((continuous_pow 3).const_mul (4 / 3 * M₀ * M₂ + M₁ ^ 2)).intervalIntegrable 0 s)
    refine (mul_le_mul_of_nonneg_left hle (by norm_num)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]; ring
  have hf_lip : ∀ s₁ ∈ Icc 0 h, ∀ s₂ ∈ Icc 0 h, ‖f s₁ - f s₂‖ ≤ M₁ * |s₁ - s₂| :=
    fun s₁ hs₁ s₂ hs₂ ↦ (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf' hM₁
      (convex_Icc 0 h) hs₂ hs₁).trans_eq (by rw [Real.norm_eq_abs])
  rw [LieGroup.magnusTerm_three]
  refine (intervalIntegral.norm_integral_le_of_norm_le hh ?_
    (((continuous_pow 4).const_mul
      (7 / 18 * M₀ ^ 2 * M₂ + 25 / 24 * M₀ * M₁ ^ 2)).intervalIntegrable
      0 h)).trans_eq (by rw [intervalIntegral.integral_const_mul, integral_pow]; ring)
  refine ae_of_all volume fun s hs ↦ ?_
  have hs0 : 0 ≤ s := hs.1.le; have hsIcc : s ∈ Icc 0 h := ⟨hs0, hs.2⟩
  have hc_s := hf_cont.mono (Icc_subset_Icc_right hs.2)
  have hΩ₂_bnd := norm_magnusTerm_two_le hs0 hc_s (fun u hu ↦ hM₀ u ⟨hu.1, hu.2.trans hs.2⟩)
    (fun u hu v hv ↦ hf_lip u ⟨hu.1, hu.2.trans hs.2⟩ v ⟨hv.1, hv.2.trans hs.2⟩)
  have hc1 := norm_comm_magnusTerm_one_le hs0 hc_s (fun u hu ↦ hM₀ u ⟨hu.1, hu.2.trans hs.2⟩)
    (fun u hu v hv ↦ hf_lip u ⟨hu.1, hu.2.trans hs.2⟩ v ⟨hv.1, hv.2.trans hs.2⟩)
  have hB₀ : ‖B₀‖ ≤ M₀ := hM₀ 0 h0_mem
  have hsum_eq := magnusTerm_three_integrand_cancel B₀ B₁ (LieGroup.magnusTerm f 1 s)
    (LieGroup.magnusTerm f 2 s) (e₁ s) (E₁ s) (R₂ s) (Rc s) s (hΩ₁_eq s hsIcc)
    (by simp [R₂, comm01]) (by simpa [e₁, B₀] using hcomm_split s hsIcc)
  have hf_sp : B₀ + e₁ s = f s := by simp [e₁]
  rw [hf_sp] at hsum_eq
  have hsB₀ : ‖s • B₀‖ ≤ s * M₀ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    exact mul_le_mul_of_nonneg_left hB₀ hs0
  have hb1 : ‖(-1 / 2 : ℝ) • (R₂ s * B₀ - B₀ * R₂ s)‖ ≤
      M₀ * (M₀ * M₂ / 6 + M₁ ^ 2 / 8) * s ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), neg_div, neg_neg]
    exact (mul_le_mul_of_nonneg_left (norm_comm_le_of_le (by positivity) (hR₂_bnd s hsIcc) hB₀)
      (by norm_num)).trans_eq (by ring)
  have hb2 : ‖(-1 / 2 : ℝ) • (LieGroup.magnusTerm f 2 s * e₁ s -
        e₁ s * LieGroup.magnusTerm f 2 s)‖ ≤ (1 / 2 : ℝ) * M₀ * M₁ ^ 2 * s ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), neg_div, neg_neg]
    exact (mul_le_mul_of_nonneg_left
      (norm_comm_le_of_le (by positivity) hΩ₂_bnd (he₁_bnd s hsIcc))
      (by norm_num)).trans_eq (by ring)
  have hb3 : ‖(1 / 12 : ℝ) • ((s • B₀) * Rc s - Rc s * (s • B₀))‖ ≤
      (1 / 6 : ℝ) * M₀ * (4 / 3 * M₀ * M₂ + M₁ ^ 2) * s ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left
      (norm_comm_le_of_le (by positivity) hsB₀ (hRc_bnd s hsIcc)) (by norm_num)).trans_eq
      (by ring)
  have hb4 : ‖(1 / 12 : ℝ) • (E₁ s *
          (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) -
        (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) *
          E₁ s)‖ ≤ (1 / 4 : ℝ) * M₀ * M₁ ^ 2 * s ^ 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact (mul_le_mul_of_nonneg_left (norm_comm_le_of_le (by positivity) (hE₁_bnd s hsIcc) hc1)
      (by norm_num)).trans_eq (by ring)
  rw [hsum_eq]; linarith [(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hb3)) hb4)]

private lemma norm_magnusTerm_four_le {f : ℝ → R} {h M₀ M₁ : ℝ} (hh : 0 ≤ h)
    (hf_cont : ContinuousOn f (Icc 0 h)) (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀)
    (hM₁ : ∀ s₁ ∈ Icc 0 h, ∀ s₂ ∈ Icc 0 h, ‖f s₁ - f s₂‖ ≤ M₁ * |s₁ - s₂|) :
    ‖LieGroup.magnusTerm f 4 h‖ ≤ (7 / 60 : ℝ) * M₀ ^ 3 * M₁ * h ^ 5 := by
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [LieGroup.magnusTerm_succ]
  obtain ⟨hM₀_nn, hM₁_nn⟩ := nonneg_of_bound_and_lip hh_pos hM₀ hM₁
  rw [magnusTerm_four_eq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le hh (ae_of_all volume fun s hs ↦ by
    have hs0 : 0 ≤ s := hs.1.le; have hsIcc : s ∈ Icc 0 h := ⟨hs0, hs.2⟩
    have hc_s := hf_cont.mono (Icc_subset_Icc_right hs.2)
    have hM₀_s : ∀ u ∈ Icc 0 s, ‖f u‖ ≤ M₀ := fun u hu ↦ hM₀ u ⟨hu.1, hu.2.trans hs.2⟩
    have hM₁_s : ∀ u ∈ Icc 0 s, ∀ v ∈ Icc 0 s, ‖f u - f v‖ ≤ M₁ * |u - v| :=
      fun u hu v hv ↦ hM₁ u ⟨hu.1, hu.2.trans hs.2⟩ v ⟨hv.1, hv.2.trans hs.2⟩
    have hΩ₁ := norm_magnusTerm_one_le hs0 hM₀_s
    have hΩ₂ := norm_magnusTerm_two_le hs0 hc_s hM₀_s hM₁_s
    have hΩ₃ := norm_magnusTerm_three_bnd_le hs0 hc_s hM₀_s hM₁_s
    have ha : ‖(-1 / 2 : ℝ) •
          (LieGroup.magnusTerm f 3 s * f s - f s * LieGroup.magnusTerm f 3 s)‖ ≤
        (1 / 4 : ℝ) * M₀ ^ 3 * M₁ * s ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), neg_div, neg_neg]
      exact (mul_le_mul_of_nonneg_left
        (norm_comm_le_of_le (by positivity) hΩ₃ (hM₀ s hsIcc)) (by norm_num)).trans_eq (by ring)
    have hb1 : ‖LieGroup.magnusTerm f 1 s *
            (LieGroup.magnusTerm f 2 s * f s - f s * LieGroup.magnusTerm f 2 s) -
          (LieGroup.magnusTerm f 2 s * f s - f s * LieGroup.magnusTerm f 2 s) *
            LieGroup.magnusTerm f 1 s‖ ≤ 2 * M₀ ^ 3 * M₁ * s ^ 4 :=
      (norm_comm_le_of_le (by positivity) hΩ₁
        (norm_comm_le_of_le (by positivity) hΩ₂ (hM₀ s hsIcc))).trans_eq (by ring)
    have hb2 : ‖LieGroup.magnusTerm f 2 s *
            (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) -
          (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) *
            LieGroup.magnusTerm f 2 s‖ ≤ 2 * M₀ ^ 3 * M₁ * s ^ 4 :=
      (norm_comm_le_of_le (by positivity) hΩ₂
        (norm_comm_le_of_le (by positivity) hΩ₁ (hM₀ s hsIcc))).trans_eq (by ring)
    have hb : ‖(1 / 12 : ℝ) •
          ((LieGroup.magnusTerm f 1 s *
              (LieGroup.magnusTerm f 2 s * f s - f s * LieGroup.magnusTerm f 2 s) -
            (LieGroup.magnusTerm f 2 s * f s - f s * LieGroup.magnusTerm f 2 s) *
              LieGroup.magnusTerm f 1 s) +
           (LieGroup.magnusTerm f 2 s *
              (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) -
            (LieGroup.magnusTerm f 1 s * f s - f s * LieGroup.magnusTerm f 1 s) *
              LieGroup.magnusTerm f 2 s))‖ ≤ (1 / 3 : ℝ) * M₀ ^ 3 * M₁ * s ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hb1 hb2))
        (by norm_num)).trans_eq (by ring)
    exact ((norm_add_le _ _).trans (add_le_add ha hb)).trans_eq (by ring))
    (((continuous_pow 4).const_mul (7 / 12 * M₀ ^ 3 * M₁)).intervalIntegrable 0 h)
  refine hle.trans_eq ?_; rw [intervalIntegral.integral_const_mul, integral_pow]; ring

private lemma magnusMajorant_three_eq : LieGroup.magnusMajorant 3 = 1 / 2 := by
  rw [LieGroup.magnusMajorant_def, LieGroup.magnusMajorantQ_succ_succ]
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hq2 : LieGroup.magnusMajorantQ 2 = 1 / 2 := by
    rw [LieGroup.magnusMajorantQ_succ_succ]; norm_num
  rw [hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num [hq2]

private lemma magnusMajorant_four_eq : LieGroup.magnusMajorant 4 = 5 / 8 := by
  rw [LieGroup.magnusMajorant_def, LieGroup.magnusMajorantQ_succ_succ]
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hq2 : LieGroup.magnusMajorantQ 2 = 1 / 2 := by
    rw [LieGroup.magnusMajorantQ_succ_succ]; norm_num
  have hq3 : LieGroup.magnusMajorantQ 3 = 1 / 2 := by
    rw [LieGroup.magnusMajorantQ_succ_succ, hIcc2, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    norm_num [hq2]
  rw [hIcc3, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]; norm_num [hq2, hq3]

private lemma tsum_magnusMajorant_add_five_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (∑' n : ℕ, LieGroup.magnusMajorant (n + 5) * x ^ (n + 5)) ≤ (35 / 4 : ℝ) * x ^ 5 := by
  have hs_half := LieGroup.summable_magnusMajorant (by norm_num) (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)
  have h_half_le := LieGroup.tsum_magnusMajorant_le (by norm_num) (le_rfl : (1 / 2 : ℝ) ≤ 1 / 2)
  have h_half_split := hs_half.sum_add_tsum_nat_add 5
  have h_sum5 :
      (∑ i ∈ Finset.range 5, LieGroup.magnusMajorant i * (1 / 2 : ℝ) ^ i) = 93 / 128 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      LieGroup.magnusMajorant_zero, zero_mul, LieGroup.magnusMajorant_one, one_mul,
      pow_one, LieGroup.magnusMajorant_two, magnusMajorant_three_eq, magnusMajorant_four_eq]
    norm_num
  have h_tail_half :
      (∑' n : ℕ, LieGroup.magnusMajorant (n + 5) * (1 / 2 : ℝ) ^ (n + 5)) ≤ 35 / 128 := by
    have hsqrt0 : Real.sqrt (1 - 2 * (1 / 2 : ℝ)) = 0 := by norm_num
    rw [hsqrt0, sub_zero] at h_half_le; linarith [h_half_split, h_sum5]
  let fhalf : ℕ → ℝ := fun n ↦ LieGroup.magnusMajorant (n + 5) * (1 / 2 : ℝ) ^ (n + 5)
  have hfhalf_sum : Summable fhalf := hs_half.comp_injective (add_left_injective 5)
  have hsum_half_n :
      Summable fun n : ℕ ↦ LieGroup.magnusMajorant (n + 5) * (1 / 2 : ℝ) ^ n := by
    refine (hfhalf_sum.mul_left 32).congr fun n ↦ ?_; simp only [fhalf, pow_add]; ring
  have hs_tail_x : Summable fun n : ℕ ↦ LieGroup.magnusMajorant (n + 5) * x ^ n :=
    hsum_half_n.of_nonneg_of_le
      (fun n ↦ mul_nonneg (LieGroup.magnusMajorant_nonneg _) (pow_nonneg hx0 _))
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx n)
        (LieGroup.magnusMajorant_nonneg _))
  have h_tail_x_bound : (∑' n : ℕ, LieGroup.magnusMajorant (n + 5) * x ^ n) ≤ 35 / 4 := by
    have h1 : (∑' n : ℕ, LieGroup.magnusMajorant (n + 5) * x ^ n) ≤
        ∑' n : ℕ, LieGroup.magnusMajorant (n + 5) * (1 / 2 : ℝ) ^ n :=
      hs_tail_x.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx n)
        (LieGroup.magnusMajorant_nonneg _)) hsum_half_n
    have h_scaled : (∑' n : ℕ, LieGroup.magnusMajorant (n + 5) * (1 / 2 : ℝ) ^ n) =
        32 * ∑' n : ℕ, fhalf n := by
      rw [← hfhalf_sum.tsum_mul_left]
      refine tsum_congr fun n ↦ ?_; simp only [fhalf, pow_add]; ring
    linarith [h_tail_half, h_scaled]
  have h_pull : (∑' n : ℕ, LieGroup.magnusMajorant (n + 5) * x ^ (n + 5)) =
      x ^ 5 * ∑' n : ℕ, LieGroup.magnusMajorant (n + 5) * x ^ n := by
    rw [← hs_tail_x.tsum_mul_left]; refine tsum_congr fun n ↦ ?_; rw [pow_add]; ring
  rw [h_pull]
  exact (mul_le_mul_of_nonneg_left h_tail_x_bound (pow_nonneg hx0 5)).trans_eq (by ring)

/-- **Fifth-Order Generator Defect of Blanes–Casas–Ros Fourth-Order Magnus**: for `0 ≤ h` with
`h * M₀ ≤ 1 / 2` and a $C^4$ curve `(f, f', f'', f''', f'''')` on `[0, h]` bounded by
`M₀, M₁, M₂, M₃, M₄`, `‖magnusSum f h - magnus4Gen f f' f'' 0 h‖ ≤ C * h ^ 5`. -/
theorem norm_magnusSum_sub_magnus4Gen_le {f f' f'' f''' f'''' : ℝ → R}
    {h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h) (hf_cont : ContinuousOn f (Icc 0 h))
    (hf' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f (f' s) (Icc 0 h) s)
    (hf'' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f' (f'' s) (Icc 0 h) s)
    (hf''' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f'' (f''' s) (Icc 0 h) s)
    (hf'''' : ∀ s ∈ Icc 0 h, HasDerivWithinAt f''' (f'''' s) (Icc 0 h) s)
    (hM₀ : ∀ s ∈ Icc 0 h, ‖f s‖ ≤ M₀) (hM₁ : ∀ s ∈ Icc 0 h, ‖f' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 h, ‖f'' s‖ ≤ M₂) (hM₃ : ∀ s ∈ Icc 0 h, ‖f''' s‖ ≤ M₃)
    (hM₄ : ∀ s ∈ Icc 0 h, ‖f'''' s‖ ≤ M₄) (hbound : h * M₀ ≤ 1 / 2) :
    ‖LieGroup.magnusSum f h - magnus4Gen f f' f'' 0 h‖ ≤
      (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
        5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5) * h ^ 5 := by
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hh⟩)
  have h_int_bnd : ∫ s in (0 : ℝ)..h, ‖f s‖ ≤ h * M₀ :=
    (intervalIntegral.integral_mono_on hh
      ((continuous_norm.comp_continuousOn hf_cont).intervalIntegrable_of_Icc hh)
      (intervalIntegrable_const (c := M₀)) fun s hs ↦ hM₀ s hs).trans_eq (by simp)
  have h_int_half : ∫ s in (0 : ℝ)..h, ‖f s‖ ≤ 1 / 2 := h_int_bnd.trans hbound
  have h_int_nn : 0 ≤ ∫ s in (0 : ℝ)..h, ‖f s‖ :=
    intervalIntegral.integral_nonneg hh fun _ _ ↦ norm_nonneg _
  have hf_lip : ∀ s₁ ∈ Icc 0 h, ∀ s₂ ∈ Icc 0 h, ‖f s₁ - f s₂‖ ≤ M₁ * |s₁ - s₂| :=
    fun s₁ hs₁ s₂ hs₂ ↦ (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf' hM₁
      (convex_Icc 0 h) hs₂ hs₁).trans_eq (by rw [Real.norm_eq_abs])
  have hsplit : LieGroup.magnusSum f h - magnus4Gen f f' f'' 0 h =
      (LieGroup.magnusSum f h - ∑ n ∈ Finset.range 5, LieGroup.magnusTerm f n h) +
        ((∫ s in (0 : ℝ)..h, f s) - (h • f (h / 2) + (h ^ 3 / 24) • f'' (h / 2))) +
        (LieGroup.magnusTerm f 2 h -
          (-(h ^ 3 / 12) : ℝ) • (f (h / 2) * f' (h / 2) - f' (h / 2) * f (h / 2))) +
        LieGroup.magnusTerm f 3 h + LieGroup.magnusTerm f 4 h := by
    have hsum5 : (∑ n ∈ Finset.range 5, LieGroup.magnusTerm f n h) =
        (∫ s in (0 : ℝ)..h, f s) + LieGroup.magnusTerm f 2 h +
          LieGroup.magnusTerm f 3 h + LieGroup.magnusTerm f 4 h := by
      simp [Finset.sum_range_succ, LieGroup.magnusTerm_one]
    rw [hsum5, magnus4Gen_def, zero_add, neg_smul]; abel
  have h_tail : ‖LieGroup.magnusSum f h - ∑ n ∈ Finset.range 5, LieGroup.magnusTerm f n h‖ ≤
      35 / 4 * M₀ ^ 5 * h ^ 5 := by
    have h1 := LieGroup.norm_magnusSum_sub_partialSum_le hh hf_cont h_int_half ⟨hh, le_rfl⟩ 5
    have h2 := tsum_magnusMajorant_add_five_le h_int_nn h_int_half
    have h3 : (35 / 4 : ℝ) * (∫ s in (0 : ℝ)..h, ‖f s‖) ^ 5 ≤ (35 / 4 : ℝ) * (h * M₀) ^ 5 := by
      gcongr
    exact (h1.trans h2).trans (h3.trans_eq (by ring))
  have h_one := norm_integral_sub_midpoint_four_le hh hf_cont hf' hf'' hf''' hf'''' hM₄
  have h_two := norm_magnusTerm_two_sub_comm_le hh hf_cont hf' hf'' hf''' hM₀ hM₁ hM₂ hM₃
  have h_three := norm_magnusTerm_three_order5_le hh hf_cont hf' hf'' hM₀ hM₁ hM₂
  have h_four := norm_magnusTerm_four_le hh hf_cont hM₀ hf_lip
  rw [hsplit]
  linarith [(norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h_tail h_one))
      h_two)) h_three)) h_four)]

/-- **Local Fifth-Order Truncation Error of Blanes–Casas–Ros Fourth-Order Magnus**:
on `[t, t + h] ⊆ [0, T]` with `0 ≤ h`, `h * (1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6) < 1`, and
`‖A^{(k)}‖ ≤ M_k` (`0 ≤ k ≤ 4`),
`‖magnus4Step A A' A'' t h Y - dysonSeries (fun s ↦ A (t + s)) h * Y‖ ≤ C_loc * h ^ 5 * ‖Y‖`. -/
theorem norm_magnus4Step_local_le {A A' A'' A''' A'''' : ℝ → R}
    {T t h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h) (ht0 : 0 ≤ t) (htT : t + h ≤ T)
    (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA'' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hA''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A'' (A''' s) (Icc 0 T) s)
    (hA'''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A''' (A'''' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀) (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂) (hM₃ : ∀ s ∈ Icc 0 T, ‖A''' s‖ ≤ M₃)
    (hM₄ : ∀ s ∈ Icc 0 T, ‖A'''' s‖ ≤ M₄)
    (hbound : h * (1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6) < 1) (Y : R) :
    ‖magnus4Step A A' A'' t h Y - LieGroup.dysonSeries (fun s ↦ A (t + s)) h * Y‖ ≤
      Real.exp 1 *
        (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
          5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5) * h ^ 5 * ‖Y‖ := by
  have hT_nn : 0 ≤ T := by linarith
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  have hM₀_bnd : h * M₀ < 1 / 2 := by
    have hpos : 0 ≤ 1 + M₂ / 24 + M₀ * M₁ / 6 := by positivity
    linarith [mul_le_mul_of_nonneg_left (show 2 * M₀ ≤ 1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6 by
      linarith) hh]
  have hh_lt_one : h < 1 := by
    have hpos : 0 ≤ 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6 := by positivity
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ 1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6 by
      linarith) hh]
  let f : ℝ → R := fun s ↦ A (t + s)
  have hsub : MapsTo (fun s : ℝ ↦ t + s) (Icc 0 h) (Icc 0 T) := fun s hs ↦
    ⟨add_nonneg ht0 hs.1, by linarith [hs.2]⟩
  have hf_cont : ContinuousOn f (Icc 0 h) :=
    hA_cont.comp (continuous_const.add continuous_id).continuousOn hsub
  have h_int_half : ∫ s in (0 : ℝ)..h, ‖f s‖ < 1 / 2 :=
    ((intervalIntegral.integral_mono_on hh
      ((continuous_norm.comp_continuousOn hf_cont).intervalIntegrable_of_Icc hh)
      (intervalIntegrable_const (c := M₀)) fun s hs ↦ hM₀ (t + s) (hsub hs)).trans_eq
      (by simp)).trans_lt hM₀_bnd
  have hgen_bnd : ‖magnus4Gen A A' A'' t h‖ ≤ 1 := by
    have h1 := norm_magnus4Gen_le hh ht0 htT hM₀ hM₁ hM₂
    have hpow : h ^ 3 ≤ h := by
      calc h ^ 3 = h * h ^ 2 := by ring
        _ ≤ h * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hh_lt_one.le 2) hh
        _ = h := by ring
    have h2 : h ^ 3 * (M₂ / 24 + M₀ * M₁ / 6) ≤ h * (M₂ / 24 + M₀ * M₁ / 6) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    have h3 : h * M₀ + h * (M₂ / 24 + M₀ * M₁ / 6) ≤
        h * (1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6) := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hh
    linarith
  have hmsum_bnd : ‖LieGroup.magnusSum f h‖ ≤ 1 :=
    (LieGroup.norm_magnusSum_le hh hf_cont h_int_half.le ⟨hh, le_rfl⟩).trans
      (sub_le_self 1 (Real.sqrt_nonneg _))
  have hdiff_gen : ‖magnus4Gen A A' A'' t h - LieGroup.magnusSum f h‖ ≤
      (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
        5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5) * h ^ 5 := by
    rw [norm_sub_rev]
    have hmag_eq : magnus4Gen (fun s ↦ A (t + s)) (fun s ↦ A' (t + s)) (fun s ↦ A'' (t + s))
        0 h = magnus4Gen A A' A'' t h := by simp [magnus4Gen_def]
    rw [← hmag_eq]
    exact norm_magnusSum_sub_magnus4Gen_le hh hf_cont
      (hasDerivWithinAt_shift ht0 htT hA') (hasDerivWithinAt_shift ht0 htT hA'')
      (hasDerivWithinAt_shift ht0 htT hA''') (hasDerivWithinAt_shift ht0 htT hA'''')
      (fun s hs ↦ hM₀ _ (hsub hs)) (fun s hs ↦ hM₁ _ (hsub hs))
      (fun s hs ↦ hM₂ _ (hsub hs)) (fun s hs ↦ hM₃ _ (hsub hs))
      (fun s hs ↦ hM₄ _ (hsub hs)) hM₀_bnd.le
  have hexp_eq : LieGroup.dysonSeries f h = NormedSpace.exp (LieGroup.magnusSum f h) :=
    (LieGroup.exp_magnusSum_eq_dysonSeries hh hf_cont h_int_half ⟨hh, le_rfl⟩).symm
  rw [magnus4Step_apply]
  change ‖NormedSpace.exp (magnus4Gen A A' A'' t h) * Y - LieGroup.dysonSeries f h * Y‖ ≤ _
  rw [hexp_eq, ← sub_mul]
  refine (norm_mul_le _ Y).trans ?_
  have h2 := (norm_exp_sub_exp_le hgen_bnd hmsum_bnd).trans
    (mul_le_mul_of_nonneg_left hdiff_gen (Real.exp_pos _).le)
  exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans_eq (by ring)

/-- **Global Order-4 Convergence of Blanes–Casas–Ros Magnus**: for `k * h ≤ T` with `0 ≤ h`,
`h * (1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6) < 1`, and `‖A^{(m)}‖ ≤ M_m` (`0 ≤ m ≤ 4`),
`‖magnus4Rollout A A' A'' 0 h 1 k - dysonSeries A (k * h)‖` is bounded by `O(h ^ 4)`. -/
theorem norm_magnus4Rollout_sub_dysonSeries_le {A A' A'' A''' A'''' : ℝ → R}
    {T h M₀ M₁ M₂ M₃ M₄ : ℝ} (hh : 0 ≤ h) (hA_cont : ContinuousOn A (Icc 0 T))
    (hA' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A (A' s) (Icc 0 T) s)
    (hA'' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A' (A'' s) (Icc 0 T) s)
    (hA''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A'' (A''' s) (Icc 0 T) s)
    (hA'''' : ∀ s ∈ Icc 0 T, HasDerivWithinAt A''' (A'''' s) (Icc 0 T) s)
    (hM₀ : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ M₀) (hM₁ : ∀ s ∈ Icc 0 T, ‖A' s‖ ≤ M₁)
    (hM₂ : ∀ s ∈ Icc 0 T, ‖A'' s‖ ≤ M₂) (hM₃ : ∀ s ∈ Icc 0 T, ‖A''' s‖ ≤ M₃)
    (hM₄ : ∀ s ∈ Icc 0 T, ‖A'''' s‖ ≤ M₄)
    (hbound : h * (1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6) < 1)
    {k : ℕ} (hkT : (k : ℝ) * h ≤ T) :
    let C_loc : ℝ := Real.exp 1 *
      (M₄ / 1920 + M₀ * M₃ / 24 + M₁ * M₂ / 8 + 7 / 90 * M₀ ^ 2 * M₂ +
        5 / 24 * M₀ * M₁ ^ 2 + 7 / 60 * M₀ ^ 3 * M₁ + 35 / 4 * M₀ ^ 5)
    ‖magnus4Rollout A A' A'' 0 h 1 k - LieGroup.dysonSeries A (k * h)‖ ≤
      ‖(1 : R)‖ * Real.exp (T * (M₀ + 1)) * C_loc * T * h ^ 4 := by
  intro C_loc
  have hT_nn : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg k) hh).trans hkT
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT_nn⟩)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, hT_nn⟩)
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hT_nn⟩)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, hT_nn⟩)
  have hM₄_nn : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ 0 ⟨le_rfl, hT_nn⟩)
  have hC_nn : 0 ≤ C_loc := by dsimp [C_loc]; positivity
  have hh_lt_one : h < 1 := by
    have hpos : 0 ≤ 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6 := by positivity
    linarith [mul_le_mul_of_nonneg_left (show 1 ≤ 1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6 by
      linarith) hh]
  have h_roll_eq : ∀ n : ℕ, magnus4Rollout A A' A'' 0 h 1 n =
      Nat.rec (1 : R) (fun m cur ↦ lieGroupExpStep (magnus4Gen A A' A'') (m * h) h cur) n := by
    intro n; induction n with
    | zero => rfl
    | succ m ih => simp [magnus4Rollout_succ, magnus4Step_apply, lieGroupExpStep_apply, ih]
  rw [h_roll_eq k]
  have hmax : max (M₀ + 1) M₀ = M₀ + 1 := max_eq_left (by linarith)
  simpa [hmax] using norm_expGenRollout_sub_dysonSeries_le_pow (p := 4) (Λ := M₀ + 1)
    hh hC_nn (by positivity) hA_cont hM₀
    (fun t ht0 htT ↦ by
      have h1 := norm_magnus4Gen_le hh ht0 htT hM₀ hM₁ hM₂
      have h2 : h ^ 2 * (M₂ / 24 + M₀ * M₁ / 6) ≤ 1 := by
        have h_hm : h * (M₂ / 24 + M₀ * M₁ / 6) < 1 := by
          have : M₂ / 24 + M₀ * M₁ / 6 ≤ 1 + 2 * M₀ + M₂ / 24 + M₀ * M₁ / 6 := by linarith
          linarith [mul_le_mul_of_nonneg_left this hh]
        have hsq : h ^ 2 ≤ h := by
          calc h ^ 2 = h * h := by ring
            _ ≤ h * 1 := mul_le_mul_of_nonneg_left hh_lt_one.le hh
            _ = h := by ring
        exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans h_hm.le
      calc ‖magnus4Gen A A' A'' t h‖ ≤ h * M₀ + h ^ 3 * (M₂ / 24 + M₀ * M₁ / 6) := h1
        _ = h * M₀ + h * (h ^ 2 * (M₂ / 24 + M₀ * M₁ / 6)) := by ring
        _ ≤ h * M₀ + h * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hh)
        _ = h * (M₀ + 1) := by ring)
    (fun t ht0 htT Y ↦ norm_magnus4Step_local_le hh ht0 htT hA_cont hA' hA'' hA''' hA''''
      hM₀ hM₁ hM₂ hM₃ hM₄ hbound Y) hkT

end Magnus4Convergence

end NumericalAnalysis

