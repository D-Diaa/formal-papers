/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.TakenakaMalmquist
public import PaperLib.Dynamics.Complex.BlaschkeProduct

/-!
# Malmquist–Takenaka Functions and Finite Blaschke Model Identity

Develops the scalar Malmquist–Takenaka rational functions `Complex.malmquistTakenaka` associated
to a finite tuple `a : Fin d → ℂ`, their holomorphy on the pole complement and on neighborhoods of
the closed unit disc, the bridge to the canonical Hardy-space disc function
`(TauCeti.takenakaMalmquistFin a ha j).diskFunction`, and the Agler–McCarthy–Young
reproducing-kernel model identity `Complex.malmquistTakenaka_model_eq`.

## Main declarations

- `Complex.malmquistTakenaka`, `Complex.malmquistTakenaka_def`, `Complex.malmquistTakenaka_zero`,
  `Complex.malmquistTakenaka_succ`, `Complex.malmquistTakenaka_apply_zero`: scalar
  Malmquist–Takenaka functions and shift recurrences.
- `Complex.analyticOnNhd_malmquistTakenaka`, `Complex.analyticOnNhd_malmquistTakenaka_closedBall`,
  `Complex.diskFunction_takenakaMalmquistFin_eq_malmquistTakenaka`: holomorphy on
  `{z : ℂ | ∀ i, 1 - starRingEnd ℂ (a i) * z ≠ 0}` and `Metric.closedBall (0 : ℂ) 1`, plus the
  disc-function bridge to `TauCeti.takenakaMalmquistFin`.
- `Complex.malmquistTakenaka_model_eq`, `Complex.malmquistTakenaka_model_eq_closedBall`,
  `Complex.malmquistTakenaka_kernel_eq`: the Agler–McCarthy–Young model identity for finite
  Blaschke products and its unit-disc reproducing-kernel specialization.
- Concrete non-vacuity witnesses for `d = 2`, `a = ![0, 1 / 2]` and sharpness witness for
  `a₀ = 2`.
-/

public section
noncomputable section

open Filter Metric Set

namespace Complex

/-! ### Section 1: Scalar Malmquist–Takenaka Functions and Holomorphy -/

section ScalarMalmquistTakenaka

/-- The $j$-th scalar Malmquist–Takenaka function associated to a finite tuple `a : Fin d → ℂ`:
$$E_{a, j}(z) = \frac{\sqrt{1 - \|a_j\|^2}}{1 - \overline{a_j} z}
  \prod_{k < j} b_{a_k}(z).$$ -/
def malmquistTakenaka {d : ℕ} (a : Fin d → ℂ) (j : Fin d) (z : ℂ) : ℂ :=
  ((√(1 - ‖a j‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ (a j) * z) *
    ∏ k : Fin j.1, blaschkeFactor (a ⟨k.1, k.2.trans j.isLt⟩) z

/-- Definitional unfolding of `Complex.malmquistTakenaka`. -/
theorem malmquistTakenaka_def {d : ℕ} (a : Fin d → ℂ) (j : Fin d) (z : ℂ) :
    malmquistTakenaka a j z =
      ((√(1 - ‖a j‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ (a j) * z) *
        ∏ k : Fin j.1, blaschkeFactor (a ⟨k.1, k.2.trans j.isLt⟩) z := by
  rfl

/-- The $0$-th Malmquist–Takenaka function has empty Blaschke prefix. -/
@[simp, grind =]
theorem malmquistTakenaka_zero {d : ℕ} (a : Fin (d + 1) → ℂ) (z : ℂ) :
    malmquistTakenaka a 0 z =
      ((√(1 - ‖a 0‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ (a 0) * z) := by
  rw [malmquistTakenaka_def,
    show (∏ k : Fin (0 : Fin (d + 1)).1,
      blaschkeFactor (a ⟨k.1, k.2.trans (0 : Fin (d + 1)).isLt⟩) z) = 1 from
      Finset.prod_eq_one fun k _ ↦ Fin.elim0 k,
    mul_one]

/-- Shifting a Malmquist–Takenaka index splits off the leading Blaschke factor `b_{a 0}`. -/
@[simp, grind =]
theorem malmquistTakenaka_succ {d : ℕ} (a : Fin (d + 1) → ℂ) (j : Fin d) (z : ℂ) :
    malmquistTakenaka a j.succ z =
      blaschkeFactor (a 0) z * malmquistTakenaka (fun i ↦ a i.succ) j z := by
  rw [malmquistTakenaka_def, malmquistTakenaka_def]
  have hprod :
      (∏ k : Fin j.succ.1, blaschkeFactor (a ⟨k.1, k.2.trans j.succ.isLt⟩) z) =
        blaschkeFactor (a 0) z *
          ∏ k : Fin j.1, blaschkeFactor (a (Fin.succ ⟨k.1, k.2.trans j.isLt⟩)) z := by
    rw [Fintype.prod_equiv (Fin.castOrderIso (Fin.val_succ j)).toEquiv
        (fun k : Fin j.succ.1 ↦ blaschkeFactor (a ⟨k.1, k.2.trans j.succ.isLt⟩) z)
        (fun k : Fin (j.1 + 1) ↦ blaschkeFactor (a ⟨k.1, by omega⟩) z)
        (fun _ ↦ rfl),
      Fin.prod_univ_succ]
    rfl
  rw [hprod]
  change ((√(1 - ‖a j.succ‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ (a j.succ) * z) *
      (blaschkeFactor (a 0) z *
        ∏ k : Fin j.1, blaschkeFactor (a (Fin.succ ⟨k.1, k.2.trans j.isLt⟩)) z) =
    blaschkeFactor (a 0) z *
      (((√(1 - ‖a j.succ‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ (a j.succ) * z) *
        ∏ k : Fin j.1, blaschkeFactor (a (Fin.succ ⟨k.1, k.2.trans j.isLt⟩)) z)
  ring

/-- Evaluation of `Complex.malmquistTakenaka` at `z = 0`. -/
@[simp, grind =]
theorem malmquistTakenaka_apply_zero {d : ℕ} (a : Fin d → ℂ) (j : Fin d) :
    malmquistTakenaka a j 0 =
      ((√(1 - ‖a j‖ ^ 2) : ℝ) : ℂ) *
        ∏ k : Fin j.1, (-a ⟨k.1, k.2.trans j.isLt⟩) := by
  rw [malmquistTakenaka_def]
  simp

/-- The pole-complement set `{z : ℂ | ∀ i, 1 - starRingEnd ℂ (a i) * z ≠ 0}` is open in `ℂ`. -/
theorem isOpen_setOf_one_sub_conj_mul_ne_zero {d : ℕ} (a : Fin d → ℂ) :
    IsOpen {z : ℂ | ∀ i, 1 - starRingEnd ℂ (a i) * z ≠ 0} := by
  have hset : {z : ℂ | ∀ i, 1 - starRingEnd ℂ (a i) * z ≠ 0} =
      ⋂ i : Fin d, {z : ℂ | 1 - starRingEnd ℂ (a i) * z ≠ 0} := by
    ext z
    simp
  rw [hset]
  exact isOpen_iInter_of_finite fun i ↦
    (isClosed_eq (continuous_const.sub (continuous_const.mul continuous_id))
      continuous_const).isOpen_compl

/-- When all parameters lie in `Metric.ball (0 : ℂ) 1`, the closed unit disc is contained in the
pole-complement set `{z : ℂ | ∀ i, 1 - starRingEnd ℂ (a i) * z ≠ 0}`. -/
theorem closedBall_subset_setOf_one_sub_conj_mul_ne_zero {d : ℕ} {a : Fin d → ℂ}
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) :
    Metric.closedBall (0 : ℂ) 1 ⊆ {z : ℂ | ∀ i, 1 - starRingEnd ℂ (a i) * z ≠ 0} :=
  fun _ hz i ↦ TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp hz) (mem_ball_zero_iff.mp (ha i))

/-- Each Malmquist–Takenaka function `malmquistTakenaka a j` is analytic on neighborhoods on the
pole complement `{z : ℂ | ∀ i, 1 - starRingEnd ℂ (a i) * z ≠ 0}`. -/
theorem analyticOnNhd_malmquistTakenaka {d : ℕ} (a : Fin d → ℂ) (j : Fin d) :
    AnalyticOnNhd ℂ (malmquistTakenaka a j)
      {z : ℂ | ∀ i, 1 - starRingEnd ℂ (a i) * z ≠ 0} := by
  intro z hz
  have hpre : AnalyticAt ℂ
      (fun w : ℂ ↦ ((√(1 - ‖a j‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ (a j) * w)) z :=
    analyticAt_const.div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (hz j)
  have hprod : AnalyticAt ℂ
      (fun w : ℂ ↦ ∏ k : Fin j.1, blaschkeFactor (a ⟨k.1, k.2.trans j.isLt⟩) w) z := by
    suffices ∀ s : Finset (Fin j.1), AnalyticAt ℂ
        (fun w : ℂ ↦ ∏ k ∈ s, blaschkeFactor (a ⟨k.1, k.2.trans j.isLt⟩) w) z from
      this Finset.univ
    intro s
    induction s using Finset.induction with
    | empty => simp [analyticAt_const]
    | insert k s hks ih =>
      have hden : starRingEnd ℂ (a ⟨k.1, k.2.trans j.isLt⟩) * z ≠ 1 := fun heq ↦
        hz ⟨k.1, k.2.trans j.isLt⟩ (by rw [heq, sub_self])
      have heq :
          (fun w : ℂ ↦ ∏ i ∈ insert k s, blaschkeFactor (a ⟨i.1, i.2.trans j.isLt⟩) w) =
            fun w : ℂ ↦ blaschkeFactor (a ⟨k.1, k.2.trans j.isLt⟩) w *
              ∏ i ∈ s, blaschkeFactor (a ⟨i.1, i.2.trans j.isLt⟩) w :=
        funext fun w ↦ Finset.prod_insert hks
      rw [heq]
      exact (analyticOnNhd_blaschkeFactor (a ⟨k.1, k.2.trans j.isLt⟩) z hden).mul ih
  have hfun : malmquistTakenaka a j = fun w : ℂ ↦
      ((√(1 - ‖a j‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ (a j) * w) *
        ∏ k : Fin j.1, blaschkeFactor (a ⟨k.1, k.2.trans j.isLt⟩) w :=
    funext (malmquistTakenaka_def a j)
  rw [hfun]
  exact hpre.mul hprod

/-- When all parameters lie in `Metric.ball (0 : ℂ) 1`, each Malmquist–Takenaka function is
analytic on neighborhoods on `Metric.closedBall (0 : ℂ) 1`. -/
theorem analyticOnNhd_malmquistTakenaka_closedBall {d : ℕ} {a : Fin d → ℂ}
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) (j : Fin d) :
    AnalyticOnNhd ℂ (malmquistTakenaka a j) (Metric.closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_malmquistTakenaka a j).mono (closedBall_subset_setOf_one_sub_conj_mul_ne_zero ha)

/-- Complex differentiability of `malmquistTakenaka a j` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem differentiableOn_malmquistTakenaka_closedBall {d : ℕ} {a : Fin d → ℂ}
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) (j : Fin d) :
    DifferentiableOn ℂ (malmquistTakenaka a j) (Metric.closedBall (0 : ℂ) 1) :=
  (analyticOnNhd_malmquistTakenaka_closedBall ha j).differentiableOn

/-- Complex differentiability of `malmquistTakenaka a j` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_malmquistTakenaka_ball {d : ℕ} {a : Fin d → ℂ}
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) (j : Fin d) :
    DifferentiableOn ℂ (malmquistTakenaka a j) (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_malmquistTakenaka_closedBall ha j).mono Metric.ball_subset_closedBall

/-- The holomorphic disk function of `TauCeti.takenakaMalmquistFin a ha j` on the open unit
disc coincides with `Complex.malmquistTakenaka a j`. -/
@[simp]
theorem diskFunction_takenakaMalmquistFin_eq_malmquistTakenaka {d : ℕ} (a : Fin d → ℂ)
    (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1) (j : Fin d) {z : ℂ} (hz : ‖z‖ < 1) :
    (TauCeti.takenakaMalmquistFin a ha j).diskFunction z = malmquistTakenaka a j z := by
  rw [TauCeti.diskFunction_takenakaMalmquistFin a ha j hz,
    Complex.finiteBlaschkeProd_apply, malmquistTakenaka_def, div_eq_mul_inv]
  ring

end ScalarMalmquistTakenaka

/-! ### Section 2: Finite Blaschke Model Identity -/

section ModelIdentity

private lemma one_sub_conj_blaschkeFactor_mul {c z w : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1)
    (hz : 1 - starRingEnd ℂ c * z ≠ 0) (hw : 1 - starRingEnd ℂ c * w ≠ 0) :
    1 - starRingEnd ℂ (blaschkeFactor c w) * blaschkeFactor c z =
      starRingEnd ℂ (((√(1 - ‖c‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ c * w)) *
        (1 - starRingEnd ℂ w * z) *
        (((√(1 - ‖c‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ c * z)) := by
  have hc_pos : 0 ≤ 1 - ‖c‖ ^ 2 :=
    (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hc)).le
  have hcw : starRingEnd ℂ (1 - starRingEnd ℂ c * w) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr hw
  have hconj_den : starRingEnd ℂ (1 - starRingEnd ℂ c * w) = 1 - c * starRingEnd ℂ w := by
    simp
  have hcw' : 1 - c * starRingEnd ℂ w ≠ 0 := hconj_den ▸ hcw
  have hsqrt : (√(1 - ‖c‖ ^ 2) : ℝ) * (√(1 - ‖c‖ ^ 2) : ℝ) = 1 - ‖c‖ ^ 2 :=
    Real.mul_self_sqrt hc_pos
  have hcc : ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) = 1 - starRingEnd ℂ c * c := by
    push_cast
    rw [Complex.conj_mul']
  rw [blaschkeFactor_def, blaschkeFactor_def, map_div₀, map_div₀, Complex.conj_ofReal]
  have hrhs :
      (((√(1 - ‖c‖ ^ 2) : ℝ) : ℂ) / starRingEnd ℂ (1 - starRingEnd ℂ c * w)) *
          (1 - starRingEnd ℂ w * z) *
          (((√(1 - ‖c‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ c * z)) =
        (1 - starRingEnd ℂ c * c) * (1 - starRingEnd ℂ w * z) /
          ((1 - c * starRingEnd ℂ w) * (1 - starRingEnd ℂ c * z)) := by
    rw [← hconj_den]
    calc (((√(1 - ‖c‖ ^ 2) : ℝ) : ℂ) / starRingEnd ℂ (1 - starRingEnd ℂ c * w)) *
          (1 - starRingEnd ℂ w * z) *
          (((√(1 - ‖c‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ c * z))
        = ((((√(1 - ‖c‖ ^ 2) : ℝ) : ℂ) * (1 - starRingEnd ℂ w * z)) /
            starRingEnd ℂ (1 - starRingEnd ℂ c * w)) *
            (((√(1 - ‖c‖ ^ 2) : ℝ) : ℂ) / (1 - starRingEnd ℂ c * z)) := by
            rw [div_mul_eq_mul_div]
      _ = (((√(1 - ‖c‖ ^ 2) * √(1 - ‖c‖ ^ 2) : ℝ) : ℂ) * (1 - starRingEnd ℂ w * z)) /
            (starRingEnd ℂ (1 - starRingEnd ℂ c * w) * (1 - starRingEnd ℂ c * z)) := by
            rw [div_mul_div_comm, Complex.ofReal_mul]
            congr 1
            ring
      _ = (1 - starRingEnd ℂ c * c) * (1 - starRingEnd ℂ w * z) /
            (starRingEnd ℂ (1 - starRingEnd ℂ c * w) * (1 - starRingEnd ℂ c * z)) := by
            rw [hsqrt, hcc]
  rw [hrhs, hconj_den, map_sub, div_mul_div_comm, one_sub_div (mul_ne_zero hcw' hz)]
  congr 1
  ring

/-- **Agler–McCarthy–Young model identity for finite Blaschke products.** If `‖u‖ = 1` and
`a : Fin d → ℂ` lies in the open unit disc, then for `B(z) = u * ∏ i, b_{a i}(z)` and any
`z, w` outside the poles of the factors,
$$1 - \overline{B(w)}\, B(z)
  = \sum_{j=0}^{d-1} \overline{E_{a, j}(w)}\, (1 - \overline{w} z)\, E_{a, j}(z).$$ -/
theorem malmquistTakenaka_model_eq {d : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    {a : Fin d → ℂ} (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1)
    {z w : ℂ} (hz : ∀ i, 1 - starRingEnd ℂ (a i) * z ≠ 0)
    (hw : ∀ i, 1 - starRingEnd ℂ (a i) * w ≠ 0) :
    1 - starRingEnd ℂ (u * ∏ i : Fin d, blaschkeFactor (a i) w) *
        (u * ∏ i : Fin d, blaschkeFactor (a i) z) =
      ∑ j : Fin d, starRingEnd ℂ (malmquistTakenaka a j w) *
        (1 - starRingEnd ℂ w * z) * malmquistTakenaka a j z := by
  induction d with
  | zero =>
    simp [Complex.conj_mul', hu]
  | succ d ih =>
    let a' : Fin d → ℂ := fun i ↦ a i.succ
    have ha' : ∀ i, a' i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ ha i.succ
    have hz' : ∀ i, 1 - starRingEnd ℂ (a' i) * z ≠ 0 := fun i ↦ hz i.succ
    have hw' : ∀ i, 1 - starRingEnd ℂ (a' i) * w ≠ 0 := fun i ↦ hw i.succ
    have hih := ih ha' hz' hw'
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    set b0w : ℂ := blaschkeFactor (a 0) w
    set b0z : ℂ := blaschkeFactor (a 0) z
    set Bw : ℂ := u * ∏ i : Fin d, blaschkeFactor (a' i) w
    set Bz : ℂ := u * ∏ i : Fin d, blaschkeFactor (a' i) z
    have hsplit :
        1 - starRingEnd ℂ (u * (b0w * ∏ i : Fin d, blaschkeFactor (a' i) w)) *
            (u * (b0z * ∏ i : Fin d, blaschkeFactor (a' i) z)) =
          (1 - starRingEnd ℂ b0w * b0z) +
            (starRingEnd ℂ b0w * b0z) * (1 - starRingEnd ℂ Bw * Bz) := by
      have hbw : u * (b0w * ∏ i : Fin d, blaschkeFactor (a' i) w) = b0w * Bw := by
        dsimp only [Bw]; ring
      have hbz : u * (b0z * ∏ i : Fin d, blaschkeFactor (a' i) z) = b0z * Bz := by
        dsimp only [Bz]; ring
      rw [hbw, hbz, map_mul, map_mul]
      ring
    rw [hsplit, hih, Finset.mul_sum]
    congr 1
    · rw [malmquistTakenaka_zero, malmquistTakenaka_zero]
      exact one_sub_conj_blaschkeFactor_mul (ha 0) (hz 0) (hw 0)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [malmquistTakenaka_succ, malmquistTakenaka_succ, map_mul]
      change (starRingEnd ℂ b0w * b0z) *
          (starRingEnd ℂ (malmquistTakenaka a' j w) * (1 - starRingEnd ℂ w * z) *
            malmquistTakenaka a' j z) =
        starRingEnd ℂ b0w * starRingEnd ℂ (malmquistTakenaka a' j w) *
          (1 - starRingEnd ℂ w * z) * (b0z * malmquistTakenaka a' j z)
      ring

/-- Closed-unit-disc specialization of `Complex.malmquistTakenaka_model_eq`. -/
theorem malmquistTakenaka_model_eq_closedBall {d : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    {a : Fin d → ℂ} (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1)
    {z w : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1)
    (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    1 - starRingEnd ℂ (u * ∏ i : Fin d, blaschkeFactor (a i) w) *
        (u * ∏ i : Fin d, blaschkeFactor (a i) z) =
      ∑ j : Fin d, starRingEnd ℂ (malmquistTakenaka a j w) *
        (1 - starRingEnd ℂ w * z) * malmquistTakenaka a j z :=
  malmquistTakenaka_model_eq hu ha
    (closedBall_subset_setOf_one_sub_conj_mul_ne_zero ha hz)
    (closedBall_subset_setOf_one_sub_conj_mul_ne_zero ha hw)

/-- Reproducing-kernel factorization on `Metric.ball (0 : ℂ) 1` induced by the finite Blaschke
model identity. -/
theorem malmquistTakenaka_kernel_eq {d : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    {a : Fin d → ℂ} (ha : ∀ i, a i ∈ Metric.ball (0 : ℂ) 1)
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (1 - starRingEnd ℂ (u * ∏ i : Fin d, blaschkeFactor (a i) w) *
        (u * ∏ i : Fin d, blaschkeFactor (a i) z)) / (1 - starRingEnd ℂ w * z) =
      ∑ j : Fin d, starRingEnd ℂ (malmquistTakenaka a j w) * malmquistTakenaka a j z := by
  have hden : 1 - starRingEnd ℂ w * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hw
  rw [div_eq_iff hden,
    malmquistTakenaka_model_eq_closedBall hu ha
      (Metric.ball_subset_closedBall hz) (Metric.ball_subset_closedBall hw),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end ModelIdentity

/-! ### Section 3: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every entry of `![0, (1 / 2 : ℂ)]` lies in `Metric.ball (0 : ℂ) 1`. -/
theorem pairZeroHalf_mem_ball :
    ∀ i : Fin 2, (![0, (1 / 2 : ℂ)] : Fin 2 → ℂ) i ∈ Metric.ball (0 : ℂ) 1 := by
  intro i
  fin_cases i
  · simp [Metric.mem_ball]
  · simp [Metric.mem_ball]; norm_num

/-- Explicit evaluation of `malmquistTakenaka ![0, 1 / 2] 0 z = 1`. -/
theorem malmquistTakenaka_pair_zero_half_zero (z : ℂ) :
    malmquistTakenaka ![0, (1 / 2 : ℂ)] 0 z = 1 := by
  rw [malmquistTakenaka_zero]
  simp

/-- Explicit evaluation of `malmquistTakenaka ![0, 1 / 2] 1 z`. -/
theorem malmquistTakenaka_pair_zero_half_one (z : ℂ) :
    malmquistTakenaka ![0, (1 / 2 : ℂ)] 1 z =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) * z / (1 - (1 / 2 : ℂ) * z) := by
  change malmquistTakenaka ![0, (1 / 2 : ℂ)] (Fin.succ 0) z = _
  rw [malmquistTakenaka_succ, malmquistTakenaka_zero]
  simp only [Matrix.cons_val_zero, blaschkeFactor_zero, Matrix.cons_val_succ]
  have hnorm : 1 - ‖(1 / 2 : ℂ)‖ ^ 2 = (3 / 4 : ℝ) := by norm_num
  have hsqrt : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
    rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hconj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [hnorm, hsqrt, hconj]
  ring

/-- Explicit evaluation of `Complex.malmquistTakenaka_model_eq` for `d = 2`, `u = 1`, and
`a = ![0, 1 / 2]` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem malmquistTakenaka_model_eq_pair_zero_half {z w : ℂ}
    (hz : z ∈ Metric.closedBall (0 : ℂ) 1) (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
    1 - starRingEnd ℂ (w * ((w - 1 / 2) / (1 - (1 / 2 : ℂ) * w))) *
        (z * ((z - 1 / 2) / (1 - (1 / 2 : ℂ) * z))) =
      (1 - starRingEnd ℂ w * z) +
        starRingEnd ℂ (((Real.sqrt 3 / 2 : ℝ) : ℂ) * w / (1 - (1 / 2 : ℂ) * w)) *
          (1 - starRingEnd ℂ w * z) *
          (((Real.sqrt 3 / 2 : ℝ) : ℂ) * z / (1 - (1 / 2 : ℂ) * z)) := by
  have hmod := malmquistTakenaka_model_eq_closedBall (u := (1 : ℂ)) norm_one
    pairZeroHalf_mem_ball hz hw
  have hconj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.sum_univ_two] at hmod
  simp only [one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    blaschkeFactor_zero, malmquistTakenaka_pair_zero_half_zero,
    malmquistTakenaka_pair_zero_half_one, map_one, mul_one] at hmod
  rw [blaschkeFactor_def, blaschkeFactor_def, hconj] at hmod
  exact hmod

/-- Concrete numerical check of `malmquistTakenaka_model_eq` for `d = 2`, `a = ![0, 1 / 2]`,
`z = 1 / 3`, and `w = -1 / 3`, where both sides equal `64 / 63`. -/
theorem malmquistTakenaka_model_eq_pair_zero_half_eval :
    (1 - starRingEnd ℂ ((-1 / 3 : ℂ) * (((-1 / 3 : ℂ) - 1 / 2) / (1 - (1 / 2 : ℂ) * (-1 / 3)))) *
        ((1 / 3 : ℂ) * (((1 / 3 : ℂ) - 1 / 2) / (1 - (1 / 2 : ℂ) * (1 / 3))))) =
      (64 / 63 : ℂ) ∧
      ((1 - starRingEnd ℂ (-1 / 3 : ℂ) * (1 / 3 : ℂ)) +
        starRingEnd ℂ (((Real.sqrt 3 / 2 : ℝ) : ℂ) * (-1 / 3 : ℂ) /
            (1 - (1 / 2 : ℂ) * (-1 / 3))) *
          (1 - starRingEnd ℂ (-1 / 3 : ℂ) * (1 / 3 : ℂ)) *
          (((Real.sqrt 3 / 2 : ℝ) : ℂ) * (1 / 3 : ℂ) / (1 - (1 / 2 : ℂ) * (1 / 3)))) =
      (64 / 63 : ℂ) := by
  have hz : (1 / 3 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; norm_num
  have hw : (-1 / 3 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; norm_num
  have hmod := malmquistTakenaka_model_eq_pair_zero_half hz hw
  have hlhs :
      (1 - starRingEnd ℂ ((-1 / 3 : ℂ) * (((-1 / 3 : ℂ) - 1 / 2) / (1 - (1 / 2 : ℂ) * (-1 / 3)))) *
          ((1 / 3 : ℂ) * (((1 / 3 : ℂ) - 1 / 2) / (1 - (1 / 2 : ℂ) * (1 / 3))))) =
        (64 / 63 : ℂ) := by
    simp only [map_mul, map_div₀, map_sub, map_neg, map_one, map_ofNat]
    norm_num
  exact ⟨hlhs, hmod.symm.trans hlhs⟩

/-- Sharpness witness: `Complex.malmquistTakenaka_model_eq` fails when a parameter lies outside
`Metric.ball (0 : ℂ) 1` (here `d = 1`, `a = ![2]`, `z = 0`, `w = 0`, `u = 1`). -/
theorem not_malmquistTakenaka_model_eq_two :
    1 - starRingEnd ℂ ((1 : ℂ) * ∏ i : Fin 1, blaschkeFactor (![(2 : ℂ)] i) 0) *
        ((1 : ℂ) * ∏ i : Fin 1, blaschkeFactor (![(2 : ℂ)] i) 0) ≠
      ∑ j : Fin 1, starRingEnd ℂ (malmquistTakenaka ![(2 : ℂ)] j 0) *
        (1 - starRingEnd ℂ (0 : ℂ) * 0) * malmquistTakenaka ![(2 : ℂ)] j 0 := by
  have hneg : (1 - ‖(2 : ℂ)‖ ^ 2 : ℝ) ≤ 0 := by norm_num
  rw [Fin.prod_univ_one, Fin.sum_univ_one, blaschkeFactor_apply_zero,
    malmquistTakenaka_zero]
  simp only [Matrix.cons_val_fin_one, Real.sqrt_eq_zero_of_nonpos hneg,
    Complex.ofReal_zero, zero_div, zero_mul, mul_zero, map_zero, one_mul, neg_mul,
    sub_zero, map_neg, map_ofNat]
  norm_num
end Witnesses

end Complex

end
