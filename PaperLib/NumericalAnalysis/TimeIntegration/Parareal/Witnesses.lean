module

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Concrete Two-Level and Three-Level Parareal Examples on `ℝ`

Concrete convergence examples and instantiations for `NumericalAnalysis.Parareal`, building on
`PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Convergence`:
1. Two-level exact-fine Parareal convergence for the scalar decay equation `u' = -u` with Forward
   Euler coarse propagation (`pararealIter_linearDecay_exactFine_le` and its concrete specialization
   `pararealIter_linearDecay_concrete_witness`).
2. A three-level example with a perturbed fine solver (`threeLevelDecayWitness_norm_sub_le`).
3. Three-level non-autonomous examples illustrating level-consistent offset indexing at both zero
   and nonzero top-level offsets (`threeLevelTimeDependentOffset_exact_witness` and
   `threeLevelTimeDependentDecayWitness_norm_sub_le`).

## Main declarations

- `NumericalAnalysis.Parareal.pararealIter_linearDecay_exactFine_le`
- `NumericalAnalysis.Parareal.pararealIter_linearDecay_concrete_witness`
- `NumericalAnalysis.Parareal.threeLevelDecayWitness_norm_sub_le`
- `NumericalAnalysis.Parareal.threeLevelTimeDependentOffset_exact_witness`
- `NumericalAnalysis.Parareal.threeLevelTimeDependentDecayWitness_norm_sub_le`
-/

namespace NumericalAnalysis.Parareal

section Witnesses

private lemma exp_neg_sub_one_sub_nonneg {t : ℝ} : 0 ≤ Real.exp (-t) - (1 - t) := by
  linarith [Real.add_one_le_exp (-t)]

private lemma exp_neg_sub_one_sub_le {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) - (1 - t) ≤ (1 / 2 : ℝ) * t ^ 2 := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · let f : ℝ → ℝ := fun x ↦ 1 - x + (1 / 2 : ℝ) * x ^ 2 - Real.exp (-x)
    have hcont : ContinuousOn f (Set.Icc 0 t) := by fun_prop
    have hderiv : ∀ x ∈ Set.Ioo 0 t, HasDerivAt f (-1 + x + Real.exp (-x)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      have h2 : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) ((1 / 2 : ℝ) * ((2 : ℕ) * x ^ 1)) x :=
        (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)
      have hneg : HasDerivAt (fun y : ℝ ↦ -y) (-1) x := (hasDerivAt_id' x).neg
      have h3 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
        (Real.hasDerivAt_exp (-x)).comp x hneg
      have htot : HasDerivAt (fun y : ℝ ↦ (1 - y + (1 / 2 : ℝ) * y ^ 2) - Real.exp (-y))
          ((0 - 1 + (1 / 2 : ℝ) * ((2 : ℕ) * x ^ 1)) - Real.exp (-x) * (-1)) x :=
        (h1.add h2).sub h3
      convert htot using 1; norm_num; ring
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun x ↦ -1 + x + Real.exp (-x))
      ht_pos hcont hderiv
    have hc_nn : 0 ≤ -1 + c + Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hc
    have hft : 0 ≤ f t := by nlinarith
    dsimp only [f] at hft; linarith

/-- Exact-fine Parareal convergence on `ℝ` for the linear decay equation `u' = -u` with Forward
Euler coarse step `x ↦ (1 - ΔT₁) * x` and exact propagator `x ↦ exp (-ΔT₁) * x`. -/
public theorem pararealIter_linearDecay_exactFine_le {ΔT₁ : ℝ} (hΔT0 : 0 ≤ ΔT₁) (hΔT1 : ΔT₁ ≤ 1)
    (u₀ : ℝ) (n k : ℕ) :
    ‖pararealIter (fun _ x ↦ (1 - ΔT₁) * x) (fun _ x ↦ Real.exp (-ΔT₁) * x) u₀
          (seqTraj (fun _ x ↦ (1 - ΔT₁) * x) u₀) k n -
        Real.exp (-(n : ℝ) * ΔT₁) * u₀‖ ≤
      ((1 / 2 : ℝ) * |u₀|) * (1 / 2 : ℝ) ^ k * (ΔT₁ * ((n : ℝ) * ΔT₁)) ^ (k + 1) /
        ((k + 1).factorial : ℝ) := by
  let G : ℕ → ℝ → ℝ := fun _ x ↦ (1 - ΔT₁) * x
  let exactStep : ℕ → ℝ → ℝ := fun _ x ↦ Real.exp (-ΔT₁) * x
  have huEx_eq : ∀ m, seqTraj exactStep u₀ m = Real.exp (-(m : ℝ) * ΔT₁) * u₀ := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [seqTraj_succ, ih]; dsimp only [exactStep]
      rw [show -((m + 1 : ℕ) : ℝ) * ΔT₁ = (-ΔT₁) + (-(m : ℝ) * ΔT₁) by push_cast; ring,
        Real.exp_add]; ring
  have hdiff_bd : |Real.exp (-ΔT₁) - (1 - ΔT₁)| ≤ (1 / 2 : ℝ) * ΔT₁ ^ 2 := by
    rw [abs_of_nonneg exp_neg_sub_one_sub_nonneg]; exact exp_neg_sub_one_sub_le hΔT0
  have hG_lip : ∀ m < n, ∀ x y : ℝ, ‖G m x - G m y‖ ≤ (1 + 0 * ΔT₁) * ‖x - y‖ := by
    intro _ _ x y; dsimp only [G]
    rw [← mul_sub, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, zero_mul, add_zero, one_mul,
      abs_of_nonneg (sub_nonneg.mpr hΔT1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hdiff_lip : ∀ m < n, ∀ x y : ℝ,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ (1 / 2 : ℝ) * ΔT₁ ^ 2 * ‖x - y‖ := by
    intro _ _ x y; dsimp only [G, exactStep]
    rw [show (Real.exp (-ΔT₁) * x - (1 - ΔT₁) * x) - (Real.exp (-ΔT₁) * y - (1 - ΔT₁) * y) =
        (Real.exp (-ΔT₁) - (1 - ΔT₁)) * (x - y) by ring, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul]
    exact mul_le_mul_of_nonneg_right hdiff_bd (abs_nonneg _)
  have hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤
        ((1 / 2 : ℝ) * |u₀|) * ΔT₁ ^ 2 := by
    intro m _; rw [huEx_eq m]; dsimp only [G, exactStep]
    rw [show Real.exp (-ΔT₁) * (Real.exp (-(m : ℝ) * ΔT₁) * u₀) -
        (1 - ΔT₁) * (Real.exp (-(m : ℝ) * ΔT₁) * u₀) =
        (Real.exp (-ΔT₁) - (1 - ΔT₁)) * (Real.exp (-(m : ℝ) * ΔT₁) * u₀) by ring,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(m : ℝ) * ΔT₁) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg m)) hΔT0)
    calc |Real.exp (-ΔT₁) - (1 - ΔT₁)| * (Real.exp (-(m : ℝ) * ΔT₁) * |u₀|)
        ≤ ((1 / 2 : ℝ) * ΔT₁ ^ 2) * (1 * |u₀|) := by gcongr
      _ = ((1 / 2 : ℝ) * |u₀|) * ΔT₁ ^ 2 := by ring
  have hres := norm_pararealIter_sub_exactFine_le G exactStep u₀ 1 n k
    (by norm_num) le_rfl (by positivity) hΔT0 hG_lip hdiff_lip hloc
  rw [huEx_eq n] at hres; simpa using hres

/-- Concrete specialization (`ΔT₁ = 1 / 4`, `n = 4`, `u₀ = 1`) of
`pararealIter_linearDecay_exactFine_le`: `k = 0` is strictly inexact at `n = 2`, `k = 2` satisfies
`‖err‖ ≤ 1 / 3072`, and `k = 4` is exact. -/
public theorem pararealIter_linearDecay_concrete_witness :
    pararealIter (fun _ (x : ℝ) ↦ (1 - 1 / 4) * x) (fun _ x ↦ Real.exp (-1 / 4) * x) 1
          (seqTraj (fun _ (x : ℝ) ↦ (1 - 1 / 4) * x) 1) 0 2 ≠
        Real.exp (-(2 : ℝ) * (1 / 4)) * 1 ∧
      ‖pararealIter (fun _ (x : ℝ) ↦ (1 - 1 / 4) * x) (fun _ x ↦ Real.exp (-1 / 4) * x) 1
            (seqTraj (fun _ (x : ℝ) ↦ (1 - 1 / 4) * x) 1) 2 4 -
          Real.exp (-(4 : ℝ) * (1 / 4)) * 1‖ ≤ (1 / 3072 : ℝ) ∧
      pararealIter (fun _ (x : ℝ) ↦ (1 - 1 / 4) * x) (fun _ x ↦ Real.exp (-1 / 4) * x) 1
          (seqTraj (fun _ (x : ℝ) ↦ (1 - 1 / 4) * x) 1) 4 4 =
        Real.exp (-(4 : ℝ) * (1 / 4)) * 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    simp only [pararealIter_zero, seqTraj_succ, seqTraj_zero] at h
    have hexp_gt : (1 - 1 / 4 : ℝ) ^ 2 < Real.exp (-1 / 2) := by
      have hsq : Real.exp (-1) = Real.exp (-1 / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]; ring_nf
      have h1_lt : (9 / 16 : ℝ) ^ 2 < Real.exp (-1) := by
        have hinv : (3 : ℝ)⁻¹ < Real.exp (-1) := by
          rw [Real.exp_neg, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
          exact Real.exp_one_lt_three
        norm_num; linarith
      rw [hsq] at h1_lt
      have hlt_abs : |(9 / 16 : ℝ)| < |Real.exp (-1 / 2)| := sq_lt_sq.mp h1_lt
      rw [abs_of_nonneg (by norm_num), abs_of_pos (Real.exp_pos _)] at hlt_abs
      linarith [show (1 - 1 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num]
    have h' : (1 - 1 / 4 : ℝ) ^ 2 = Real.exp (-1 / 2) := by
      calc (1 - 1 / 4 : ℝ) ^ 2 = (1 - 1 / 4 : ℝ) * ((1 - 1 / 4) * 1) := by ring
        _ = Real.exp (-(2 : ℝ) * (1 / 4)) * 1 := h
        _ = Real.exp (-1 / 2) := by ring_nf
    linarith
  · have h := pararealIter_linearDecay_exactFine_le (ΔT₁ := 1 / 4) (by norm_num) (by norm_num) 1 4 2
    norm_num [Nat.factorial] at h ⊢; exact h
  · have h := pararealIter_seqTraj_eq_seqTraj_of_le (fun _ (x : ℝ) ↦ (1 - 1 / 4 : ℝ) * x)
      (fun _ x ↦ Real.exp (-1 / 4) * x) (1 : ℝ) (k := 4) (n := 4) le_rfl
    refine h.trans ?_
    simp only [seqTraj_succ, seqTraj_zero, mul_one, ← Real.exp_add]; ring_nf

/-- Concrete three-level Parareal example (`l = 2`, coarsening factor `N = 2`, `iters = 1`) on `ℝ`
with non-exact fine solver `F₀ ≠ E₀` and non-exact coarse propagators `G j`, establishing a uniform
global error bound `< 1 / 100` for every initial value `u₀ : ℝ`. -/
public theorem threeLevelDecayWitness_norm_sub_le (u₀ : ℝ) :
    let E₀ : ℕ → ℝ → ℝ := fun _ x ↦ x + (1 / 64 : ℝ) ^ 2 * Real.sin x
    let F₀ : ℕ → ℝ → ℝ := fun _ x ↦ x + (1 / 64 : ℝ) ^ 2 * Real.sin x + 1 / 4096
    let G : ℕ → ℕ → ℝ → ℝ := fun _ _ x ↦ x
    F₀ ≠ E₀ ∧
      G 1 0 ≠ (fun x ↦ exactMultilevelRollout E₀ 2 0 0 x 2) ∧
      ‖multilevelParareal G F₀ 2 (fun _ ↦ 1) 2 0 u₀ 2 -
          exactMultilevelRollout E₀ 2 2 0 u₀ 2‖ < 1 / 100 := by
  intro E₀ F₀ G
  have hFne : F₀ ≠ E₀ := fun h ↦ by
    have h0 := congr_fun (congr_fun h 0) 0; dsimp only [F₀, E₀] at h0; norm_num at h0
  have hGne : G 1 0 ≠ (fun x ↦ exactMultilevelRollout E₀ 2 0 0 x 2) := fun h ↦ by
    have h1 := congr_fun h (1 / 2)
    simp only [exactMultilevelRollout_zero, seqTraj_succ, seqTraj_zero, G, E₀] at h1
    have hpos : (0 : ℝ) < Real.sin (1 / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hpos2 : (0 : ℝ) < Real.sin (1 / 2 + (1 / 64 : ℝ) ^ 2 * Real.sin (1 / 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity)
        (by have := Real.sin_le_one (1 / 2 : ℝ); linarith [Real.two_le_pi])
    linarith
  have hE0_sub_lip : ∀ x y : ℝ, |(E₀ 0 x - x) - (E₀ 0 y - y)| ≤ (1 / 64 : ℝ) ^ 2 * |x - y| := by
    intro x y; dsimp only [E₀]
    rw [show (x + (1 / 64 : ℝ) ^ 2 * Real.sin x - x) - (y + (1 / 64 : ℝ) ^ 2 * Real.sin y - y) =
      (1 / 64 : ℝ) ^ 2 * (Real.sin x - Real.sin y) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x y) (by norm_num)
  have hE0_lip : ∀ x y : ℝ, |E₀ 0 x - E₀ 0 y| ≤ (1 + (1 / 64 : ℝ) ^ 2) * |x - y| := by
    intro x y; dsimp only [E₀]
    rw [show (x + (1 / 64 : ℝ) ^ 2 * Real.sin x) - (y + (1 / 64 : ℝ) ^ 2 * Real.sin y) =
      (x - y) + (1 / 64 : ℝ) ^ 2 * (Real.sin x - Real.sin y) by ring]
    calc |(x - y) + (1 / 64 : ℝ) ^ 2 * (Real.sin x - Real.sin y)|
        ≤ |x - y| + |(1 / 64 : ℝ) ^ 2 * (Real.sin x - Real.sin y)| := abs_add_le _ _
      _ ≤ |x - y| + (1 / 64 : ℝ) ^ 2 * |x - y| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ 2)]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x y) (by norm_num))
      _ = _ := by ring
  have hE0_bd : ∀ x : ℝ, |E₀ 0 x - x| ≤ (1 / 64 : ℝ) ^ 2 := fun x ↦ by
    dsimp only [E₀]; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one x)
  have hlevel0 : ∀ offset x,
      ‖seqTraj (fun m ↦ F₀ (offset + m)) x 2 -
          seqTraj (fun m ↦ E₀ (offset + m)) x 2‖ ≤ (3 / 4096 : ℝ) := by
    intro offset x; simp only [seqTraj_succ, seqTraj_zero, F₀, Real.norm_eq_abs]
    set y1 := E₀ (offset + 0) x + 1 / 4096; set y2 := E₀ (offset + 0) x
    have hy : |y1 - y2| = (1 / 4096 : ℝ) := by dsimp [y1, y2]; norm_num
    have hsplit : E₀ (offset + 1) y1 + 1 / 4096 - E₀ (offset + 1) y2 =
        (E₀ 0 y1 - E₀ 0 y2) + 1 / 4096 := by dsimp only [E₀]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add (hE0_lip y1 y2)
      (by norm_num : |(1 / 4096 : ℝ)| ≤ 1 / 4096)).trans (by rw [hy]; norm_num))
  have hG_lip : ∀ j ∈ Finset.Icc 1 2, ∀ (m : ℕ) (x y : ℝ),
      ‖G j m x - G j m y‖ ≤ (1 + 0 * ((2 : ℝ) ^ j * (1 / 64 : ℝ))) * ‖x - y‖ :=
    fun _ _ _ _ _ ↦ by simp [G]
  have hE1_eq : ∀ m x, exactMultilevelRollout E₀ 2 0 m x 2 = E₀ 0 (E₀ 0 x) := fun _ _ ↦ rfl
  have hE2_eq : ∀ m x, exactMultilevelRollout E₀ 2 1 m x 2 = E₀ 0 (E₀ 0 (E₀ 0 (E₀ 0 x))) :=
    fun _ _ ↦ rfl
  have hdiff_lip : ∀ j ∈ Finset.Icc 1 2, ∀ (m : ℕ) (x y : ℝ),
      ‖(exactMultilevelRollout E₀ 2 (j - 1) (m * 2) x 2 - G j m x) -
          (exactMultilevelRollout E₀ 2 (j - 1) (m * 2) y 2 - G j m y)‖ ≤
        1 * ((2 : ℝ) ^ j * (1 / 64 : ℝ)) ^ (1 + 1) * ‖x - y‖ := by
    intro j hj m x y; rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [G]
    have hstep1 : ∀ u v : ℝ, |(E₀ 0 (E₀ 0 u) - u) - (E₀ 0 (E₀ 0 v) - v)| ≤
        3 * (1 / 64 : ℝ) ^ 2 * |u - v| := fun u v ↦ by
      rw [show (E₀ 0 (E₀ 0 u) - u) - (E₀ 0 (E₀ 0 v) - v) =
        ((E₀ 0 (E₀ 0 u) - E₀ 0 u) - (E₀ 0 (E₀ 0 v) - E₀ 0 v)) +
          ((E₀ 0 u - u) - (E₀ 0 v - v)) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hE0_sub_lip _ _) (hE0_sub_lip u v)).trans
        ((add_le_add (mul_le_mul_of_nonneg_left (hE0_lip u v) (by norm_num)) le_rfl).trans
          (by nlinarith [abs_nonneg (u - v)])))
    rcases (by have := Finset.mem_Icc.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl
    · rw [Nat.sub_self, hE1_eq, hE1_eq]
      exact (hstep1 x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    · rw [show (2 - 1 : ℕ) = 1 by rfl, hE2_eq, hE2_eq]
      set u1 := E₀ 0 (E₀ 0 x); set u2 := E₀ 0 (E₀ 0 y)
      have hu_lip : |u1 - u2| ≤ (1 + (1 / 64 : ℝ) ^ 2) ^ 2 * |x - y| :=
        (hE0_lip _ _).trans ((mul_le_mul_of_nonneg_left (hE0_lip x y) (by norm_num)).trans_eq
          (by ring))
      rw [show (E₀ 0 (E₀ 0 u1) - x) - (E₀ 0 (E₀ 0 u2) - y) =
        ((E₀ 0 (E₀ 0 u1) - u1) - (E₀ 0 (E₀ 0 u2) - u2)) + ((u1 - x) - (u2 - y)) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hstep1 u1 u2) (hstep1 x y)).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hu_lip (by norm_num)) le_rfl).trans
          (by nlinarith [abs_nonneg (x - y)])))
  have hloc : ∀ j ∈ Finset.Icc 1 2, ∀ (m : ℕ) (x : ℝ),
      ‖exactMultilevelRollout E₀ 2 (j - 1) (m * 2) x 2 - G j m x‖ ≤
        1 * ((2 : ℝ) ^ j * (1 / 64 : ℝ)) ^ (1 + 1) := by
    intro j hj m x; rw [Real.norm_eq_abs]; dsimp only [G]
    rcases (by have := Finset.mem_Icc.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl
    · rw [Nat.sub_self, hE1_eq, show E₀ 0 (E₀ 0 x) - x =
        (E₀ 0 (E₀ 0 x) - E₀ 0 x) + (E₀ 0 x - x) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hE0_bd _) (hE0_bd x)).trans (by norm_num))
    · rw [show (2 - 1 : ℕ) = 1 by rfl, hE2_eq]
      set a1 := E₀ 0 x; set a2 := E₀ 0 a1; set a3 := E₀ 0 a2
      rw [show E₀ 0 a3 - x = (E₀ 0 a3 - a3) + (a3 - a2) + (a2 - a1) + (a1 - x) by ring]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans
        ((add_le_add (add_le_add (add_le_add (hE0_bd a3) (hE0_bd a2)) (hE0_bd a1))
          (hE0_bd x)).trans (by norm_num))
  have hunif := multilevelParareal_norm_sub_uniform_le G F₀ E₀ 2 2 1 1 (C₁ := 1) (C₂ := 0)
    (C₃ := 1) (ΔT₀ := 1 / 64) (δ₀ := 3 / 4096) le_rfl (by omega) (Or.inl le_rfl)
    zero_le_one le_rfl zero_le_one (by norm_num) (by norm_num)
    hlevel0 hG_lip hdiff_lip hloc 0 u₀ le_rfl
  have hexp_lt : Real.exp (1 / 64 : ℝ) < 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 / 64 : ℝ) ≤ 1)).trans_lt Real.exp_one_lt_three
  refine ⟨hFne, hGne, hunif.trans_lt ?_⟩
  norm_num [Nat.factorial]
  nlinarith [hexp_lt]

/-- Time-dependent offset consistency example: for the step-index-dependent fine propagator
`E₀ m x = x + (m + 1 : ℝ)`, the 3-level solver with `iters = 2` matches the flattened 8-step
rollout `seqTraj E₀ u₀ 8` at `offset = 0, n = 2` (`u₀ + 36`) and matches the shifted 4-step block
`seqTraj (fun m ↦ E₀ (4 + m)) u₀ 4` at `offset = 1, n = 1` (`u₀ + 26`), illustrating hierarchical
`(offset + m) * N` index tracking across levels. -/
public theorem threeLevelTimeDependentOffset_exact_witness (u₀ : ℝ) :
    let E₀ : ℕ → ℝ → ℝ := fun m x ↦ x + (m + 1 : ℝ)
    let G : ℕ → ℕ → ℝ → ℝ := fun _ _ x ↦ x
    multilevelParareal G E₀ 2 (fun _ ↦ 2) 2 0 u₀ 2 = seqTraj E₀ u₀ 8 ∧
      seqTraj E₀ u₀ 8 = u₀ + 36 ∧
      multilevelParareal G E₀ 2 (fun _ ↦ 2) 2 1 u₀ 1 =
        seqTraj (fun m ↦ E₀ (4 + m)) u₀ 4 ∧
      seqTraj (fun m ↦ E₀ (4 + m)) u₀ 4 = u₀ + 26 := by
  intro E₀ G
  have h0 : multilevelParareal G E₀ 2 (fun _ ↦ 2) 2 0 u₀ 2 = seqTraj E₀ u₀ 8 := by
    rw [multilevelParareal_eq_exact_of_le G E₀ E₀ 2 (fun _ ↦ 2) 2 rfl
      (fun _ _ ↦ le_rfl) 0 u₀ le_rfl, exactMultilevelRollout_eq_seqTraj]
    simp
  have h0_val : seqTraj E₀ u₀ 8 = u₀ + 36 := by
    simp only [seqTraj_succ, seqTraj_zero, E₀]; ring
  have h1 : multilevelParareal G E₀ 2 (fun _ ↦ 2) 2 1 u₀ 1 =
      seqTraj (fun m ↦ E₀ (4 + m)) u₀ 4 := by
    rw [multilevelParareal_eq_exact_of_le G E₀ E₀ 2 (fun _ ↦ 2) 2 rfl
      (fun _ _ ↦ le_rfl) 1 u₀ (by omega), exactMultilevelRollout_eq_seqTraj]
    norm_num
  have h1_val : seqTraj (fun m ↦ E₀ (4 + m)) u₀ 4 = u₀ + 26 := by
    simp only [seqTraj_succ, seqTraj_zero, E₀]; ring
  exact ⟨h0, h0_val, h1, h1_val⟩

/-- Time-dependent non-exact 3-level convergence example: for the non-autonomous propagator
`E₀ m x = x + (1 / 64 : ℝ) ^ 2 * Real.sin (x + (m : ℝ))` and perturbed fine solver
`F₀ m x = E₀ m x + 1 / 4096`, the 3-level Parareal solver (`l = 2, N = 2, iters = 1`) agrees with
the flattened 8-step rollout `seqTraj E₀ u₀ 8` to within `1 / 100` for every `u₀ : ℝ`. -/
public theorem threeLevelTimeDependentDecayWitness_norm_sub_le (u₀ : ℝ) :
    let E₀ : ℕ → ℝ → ℝ := fun m x ↦ x + (1 / 64 : ℝ) ^ 2 * Real.sin (x + (m : ℝ))
    let F₀ : ℕ → ℝ → ℝ := fun m x ↦ E₀ m x + 1 / 4096
    let G : ℕ → ℕ → ℝ → ℝ := fun _ _ x ↦ x
    ‖multilevelParareal G F₀ 2 (fun _ ↦ 1) 2 0 u₀ 2 - seqTraj E₀ u₀ 8‖ < 1 / 100 := by
  intro E₀ F₀ G
  have hE0_sub_lip : ∀ m : ℕ, ∀ x y : ℝ,
      |(E₀ m x - x) - (E₀ m y - y)| ≤ (1 / 64 : ℝ) ^ 2 * |x - y| := by
    intro m x y; dsimp only [E₀]
    rw [show (x + (1 / 64 : ℝ) ^ 2 * Real.sin (x + m) - x) -
          (y + (1 / 64 : ℝ) ^ 2 * Real.sin (y + m) - y) =
        (1 / 64 : ℝ) ^ 2 * (Real.sin (x + m) - Real.sin (y + m)) by ring,
      abs_mul, abs_of_nonneg (by norm_num)]
    calc (1 / 64 : ℝ) ^ 2 * |Real.sin (x + m) - Real.sin (y + m)|
        ≤ (1 / 64 : ℝ) ^ 2 * |(x + m) - (y + m)| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (by norm_num)
      _ = (1 / 64 : ℝ) ^ 2 * |x - y| := by ring_nf
  have hE0_lip : ∀ m : ℕ, ∀ x y : ℝ, |E₀ m x - E₀ m y| ≤ (1 + (1 / 64 : ℝ) ^ 2) * |x - y| := by
    intro m x y; dsimp only [E₀]
    rw [show (x + (1 / 64 : ℝ) ^ 2 * Real.sin (x + m)) -
          (y + (1 / 64 : ℝ) ^ 2 * Real.sin (y + m)) =
        (x - y) + (1 / 64 : ℝ) ^ 2 * (Real.sin (x + m) - Real.sin (y + m)) by ring]
    calc |(x - y) + (1 / 64 : ℝ) ^ 2 * (Real.sin (x + m) - Real.sin (y + m))|
        ≤ |x - y| + |(1 / 64 : ℝ) ^ 2 * (Real.sin (x + m) - Real.sin (y + m))| := abs_add_le _ _
      _ ≤ |x - y| + (1 / 64 : ℝ) ^ 2 * |x - y| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 64 : ℝ) ^ 2)]
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          simpa using Real.abs_sin_sub_sin_le (x + (m : ℝ)) (y + (m : ℝ))
      _ = _ := by ring
  have hE0_bd : ∀ m : ℕ, ∀ x : ℝ, |E₀ m x - x| ≤ (1 / 64 : ℝ) ^ 2 := fun m x ↦ by
    dsimp only [E₀]; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)
  have hlevel0 : ∀ offset x,
      ‖seqTraj (fun m ↦ F₀ (offset + m)) x 2 -
          seqTraj (fun m ↦ E₀ (offset + m)) x 2‖ ≤ (3 / 4096 : ℝ) := by
    intro offset x; simp only [seqTraj_succ, seqTraj_zero, F₀, Real.norm_eq_abs]
    set y1 := E₀ (offset + 0) x + 1 / 4096; set y2 := E₀ (offset + 0) x
    have hy : |y1 - y2| = (1 / 4096 : ℝ) := by dsimp [y1, y2]; norm_num
    rw [show E₀ (offset + 1) y1 + 1 / 4096 - E₀ (offset + 1) y2 =
      (E₀ (offset + 1) y1 - E₀ (offset + 1) y2) + 1 / 4096 by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hE0_lip (offset + 1) y1 y2)
      (by norm_num : |(1 / 4096 : ℝ)| ≤ 1 / 4096)).trans (by rw [hy]; norm_num))
  have hG_lip : ∀ j ∈ Finset.Icc 1 2, ∀ (m : ℕ) (x y : ℝ),
      ‖G j m x - G j m y‖ ≤ (1 + 0 * ((2 : ℝ) ^ j * (1 / 64 : ℝ))) * ‖x - y‖ :=
    fun _ _ _ _ _ ↦ by simp [G]
  have h2step_sub : ∀ k : ℕ, ∀ u v : ℝ,
      |(E₀ (k + 1) (E₀ k u) - u) - (E₀ (k + 1) (E₀ k v) - v)| ≤
        3 * (1 / 64 : ℝ) ^ 2 * |u - v| := fun k u v ↦ by
    rw [show (E₀ (k + 1) (E₀ k u) - u) - (E₀ (k + 1) (E₀ k v) - v) =
      ((E₀ (k + 1) (E₀ k u) - E₀ k u) - (E₀ (k + 1) (E₀ k v) - E₀ k v)) +
        ((E₀ k u - u) - (E₀ k v - v)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hE0_sub_lip _ _ _) (hE0_sub_lip _ u v)).trans
      ((add_le_add (mul_le_mul_of_nonneg_left (hE0_lip k u v) (by norm_num)) le_rfl).trans
        (by nlinarith [abs_nonneg (u - v)])))
  have hdiff_lip : ∀ j ∈ Finset.Icc 1 2, ∀ (m : ℕ) (x y : ℝ),
      ‖(exactMultilevelRollout E₀ 2 (j - 1) (m * 2) x 2 - G j m x) -
          (exactMultilevelRollout E₀ 2 (j - 1) (m * 2) y 2 - G j m y)‖ ≤
        1 * ((2 : ℝ) ^ j * (1 / 64 : ℝ)) ^ (1 + 1) * ‖x - y‖ := by
    intro j hj m x y; rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [G]
    rcases (by have := Finset.mem_Icc.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl
    · rw [Nat.sub_self, exactMultilevelRollout_zero, exactMultilevelRollout_zero]
      simp only [seqTraj_succ, seqTraj_zero, add_zero]
      exact (h2step_sub (m * 2) x y).trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
    · rw [show (2 - 1 : ℕ) = 1 by rfl, exactMultilevelRollout_eq_seqTraj,
        exactMultilevelRollout_eq_seqTraj]
      simp only [pow_one, seqTraj_succ, seqTraj_zero, add_zero]
      let f₁ : ℝ → ℝ := fun z ↦ E₀ (m * 4 + 1) (E₀ (m * 4) z)
      let f₂ : ℝ → ℝ := fun z ↦ E₀ (m * 4 + 3) (E₀ (m * 4 + 2) z)
      have hf₁_lip : |f₁ x - f₁ y| ≤ (1 + (1 / 64 : ℝ) ^ 2) ^ 2 * |x - y| :=
        (hE0_lip _ _ _).trans ((mul_le_mul_of_nonneg_left (hE0_lip _ x y) (by norm_num)).trans_eq
          (by ring))
      rw [show m * 2 * 2 = m * 4 by omega]
      change |(f₂ (f₁ x) - x) - (f₂ (f₁ y) - y)| ≤ _
      have h3 : (f₂ (f₁ x) - x) - (f₂ (f₁ y) - y) =
          ((f₂ (f₁ x) - f₁ x) - (f₂ (f₁ y) - f₁ y)) + ((f₁ x - x) - (f₁ y - y)) := by ring
      rw [h3]
      have hb2 := h2step_sub (m * 4 + 2) (f₁ x) (f₁ y)
      have hb1 := h2step_sub (m * 4) x y
      exact (abs_add_le _ _).trans ((add_le_add hb2 hb1).trans
        ((add_le_add (mul_le_mul_of_nonneg_left hf₁_lip (by norm_num)) le_rfl).trans
          (by nlinarith [abs_nonneg (x - y)])))
  have hloc : ∀ j ∈ Finset.Icc 1 2, ∀ (m : ℕ) (x : ℝ),
      ‖exactMultilevelRollout E₀ 2 (j - 1) (m * 2) x 2 - G j m x‖ ≤
        1 * ((2 : ℝ) ^ j * (1 / 64 : ℝ)) ^ (1 + 1) := by
    intro j hj m x; rw [Real.norm_eq_abs]; dsimp only [G]
    rcases (by have := Finset.mem_Icc.mp hj; omega : j = 1 ∨ j = 2) with rfl | rfl
    · rw [Nat.sub_self, exactMultilevelRollout_zero]
      simp only [seqTraj_succ, seqTraj_zero, add_zero]
      rw [show E₀ (m * 2 + 1) (E₀ (m * 2) x) - x =
        (E₀ (m * 2 + 1) (E₀ (m * 2) x) - E₀ (m * 2) x) + (E₀ (m * 2) x - x) by ring]
      exact (abs_add_le _ _).trans ((add_le_add (hE0_bd _ _) (hE0_bd _ x)).trans (by norm_num))
    · rw [show (2 - 1 : ℕ) = 1 by rfl, exactMultilevelRollout_eq_seqTraj]
      simp only [pow_one, seqTraj_succ, seqTraj_zero, add_zero]
      set a1 := E₀ (m * 2 * 2) x
      set a2 := E₀ (m * 2 * 2 + 1) a1
      set a3 := E₀ (m * 2 * 2 + 2) a2
      rw [show E₀ (m * 2 * 2 + 3) a3 - x =
        (E₀ (m * 2 * 2 + 3) a3 - a3) + (a3 - a2) + (a2 - a1) + (a1 - x) by ring]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans
        ((add_le_add (add_le_add (add_le_add (hE0_bd _ a3) (hE0_bd _ a2)) (hE0_bd _ a1))
          (hE0_bd _ x)).trans (by norm_num))
  have hunif := multilevelParareal_norm_sub_uniform_le G F₀ E₀ 2 2 1 1 (C₁ := 1) (C₂ := 0)
    (C₃ := 1) (ΔT₀ := 1 / 64) (δ₀ := 3 / 4096) le_rfl (by omega) (Or.inl le_rfl)
    zero_le_one le_rfl zero_le_one (by norm_num) (by norm_num)
    hlevel0 hG_lip hdiff_lip hloc 0 u₀ le_rfl
  rw [exactMultilevelRollout_eq_seqTraj] at hunif
  simp only [Nat.zero_mul, zero_add, show 2 * 2 ^ 2 = 8 by norm_num] at hunif
  have hexp_lt : Real.exp (1 / 64 : ℝ) < 3 :=
    (Real.exp_le_exp.mpr (by norm_num : (1 / 64 : ℝ) ≤ 1)).trans_lt Real.exp_one_lt_three
  refine hunif.trans_lt ?_
  norm_num [Nat.factorial]
  nlinarith [hexp_lt]

end Witnesses

end NumericalAnalysis.Parareal
