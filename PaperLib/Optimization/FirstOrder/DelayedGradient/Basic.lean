/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ConvexProjection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Delayed Projected Online Gradient Descent (Core)

Reusable optimization infrastructure for deterministic delayed projected online gradient descent
(OGD) on real Hilbert spaces `H`, built directly on `PaperLib.Optimization.convexProj` from
`PaperLib.Optimization.FirstOrder.ConvexProjection`:

1. **Delayed projected OGD trajectory and deterministic regret**: step operator
   `Optimization.delayedOGDStep`, trajectory `Optimization.delayedOGDTraj`, `@[simp]` API
   (`Optimization.delayedOGDStep_def`, `Optimization.delayedOGDTraj_zero`,
   `Optimization.delayedOGDTraj_succ`, `Optimization.delayedOGDTraj_mem`), one-step drift bound
   `Optimization.norm_delayedOGDTraj_succ_sub_le`, and the `O(R^2 / η + η (h + 1/2) G^2 T)`
   deterministic regret bound `Optimization.sum_inner_delayedOGDTraj_sub_le` for delay `h : ℕ`.
   For stochastic biased delayed OGD expected regret and `EuclideanSpace ℝ (Fin 2)` witnesses, see
   `PaperLib.Optimization.FirstOrder.DelayedGradient.Stochastic`.

## Main declarations

- `Optimization.delayedOGDStep`, `Optimization.delayedOGDTraj`, `Optimization.delayedOGDStep_def`,
  `Optimization.delayedOGDTraj_zero`, `Optimization.delayedOGDTraj_succ`,
  `Optimization.delayedOGDTraj_mem`, `Optimization.norm_delayedOGDTraj_succ_sub_le`.
- `Optimization.sum_inner_delayedOGDTraj_sub_le`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace
open PaperLib.Optimization (convexProj convexProj_mem norm_convexProj_sub_sq_add_norm_sq_le)

namespace Optimization

/-! ### Delayed projected online gradient descent and deterministic regret -/

section ConvexProjectionHelper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_sub_convexProj_sq_le {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKconv : Convex ℝ K) (u : H) {y : H} (hy : y ∈ K) :
    ‖u - convexProj K u‖ ^ 2 ≤ ‖u - y‖ ^ 2 - ‖y - convexProj K u‖ ^ 2 := by
  have h := norm_convexProj_sub_sq_add_norm_sq_le hKne hKc hKconv u hy
  rw [norm_sub_rev (convexProj K u) y, norm_sub_rev (convexProj K u) u] at h
  linarith

private lemma norm_convexProj_sub_le {K : Set H} (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKconv : Convex ℝ K) (u : H) {y : H} (hy : y ∈ K) :
    ‖convexProj K u - y‖ ≤ ‖u - y‖ := by
  have hsq := norm_sub_convexProj_sq_le hKne hKc hKconv u hy
  have hnn : 0 ≤ ‖u - convexProj K u‖ ^ 2 := sq_nonneg _
  have hle : ‖convexProj K u - y‖ ^ 2 ≤ ‖u - y‖ ^ 2 := by
    rw [norm_sub_rev]; linarith
  exact (abs_le_of_sq_le_sq' hle (norm_nonneg _)).2

end ConvexProjectionHelper

/-! ### Delayed projected OGD trajectory and deterministic regret -/

section DelayedOGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of delayed projected online gradient descent with step size `η` and delay `h`:
applies the delayed gradient `g (t - h)` when `h ≤ t`, and `0` during the initial `h` rounds. -/
noncomputable def delayedOGDStep (K : Set H) (η : ℝ) (h : ℕ) (g : ℕ → H) (t : ℕ) (M : H) : H :=
  convexProj K (M - η • (if h ≤ t then g (t - h) else 0))

/-- Trajectory of delayed projected online gradient descent starting from `M₀` with step size
`η`, delay `h`, and gradient sequence `g`. -/
noncomputable def delayedOGDTraj (K : Set H) (M₀ : H) (η : ℝ) (h : ℕ) (g : ℕ → H) : ℕ → H :=
  Nat.rec M₀ (fun t M ↦ delayedOGDStep K η h g t M)

/-- Definitional unfolding of `Optimization.delayedOGDStep`. -/
@[simp]
theorem delayedOGDStep_def (K : Set H) (η : ℝ) (h : ℕ) (g : ℕ → H) (t : ℕ) (M : H) :
    delayedOGDStep K η h g t M =
      convexProj K (M - η • (if h ≤ t then g (t - h) else 0)) :=
  rfl

/-- Initial value of `Optimization.delayedOGDTraj` at round `0`. -/
@[simp]
theorem delayedOGDTraj_zero (K : Set H) (M₀ : H) (η : ℝ) (h : ℕ) (g : ℕ → H) :
    delayedOGDTraj K M₀ η h g 0 = M₀ :=
  rfl

/-- Recursive step relation of `Optimization.delayedOGDTraj`. -/
@[simp]
theorem delayedOGDTraj_succ (K : Set H) (M₀ : H) (η : ℝ) (h : ℕ) (g : ℕ → H) (t : ℕ) :
    delayedOGDTraj K M₀ η h g (t + 1) =
      delayedOGDStep K η h g t (delayedOGDTraj K M₀ η h g t) :=
  rfl

/-- Every iterate of `Optimization.delayedOGDTraj` remains in `K` when `M₀ ∈ K`. -/
@[simp]
theorem delayedOGDTraj_mem [CompleteSpace H] (K : Set H) (hKne : K.Nonempty) (hKc : IsClosed K)
    (hKconv : Convex ℝ K) (M₀ : H) (hM₀ : M₀ ∈ K) (η : ℝ) (h : ℕ) (g : ℕ → H) (t : ℕ) :
    delayedOGDTraj K M₀ η h g t ∈ K := by
  induction t with
  | zero => exact hM₀
  | succ k _ =>
    rw [delayedOGDTraj_succ, delayedOGDStep_def]
    exact convexProj_mem hKne hKc hKconv _

/-- One-step iterate displacement bound `‖M (t + 1) - M t‖ ≤ η * G` when `M₀ ∈ K`, `0 ≤ η`, and
`∀ s, ‖g s‖ ≤ G`. -/
theorem norm_delayedOGDTraj_succ_sub_le [CompleteSpace H] (K : Set H) (hKne : K.Nonempty)
    (hKc : IsClosed K) (hKconv : Convex ℝ K) (M₀ : H) (hM₀ : M₀ ∈ K) (η : ℝ) (hη : 0 ≤ η)
    (h : ℕ) (g : ℕ → H) {G : ℝ} (hg : ∀ s, ‖g s‖ ≤ G) (t : ℕ) :
    ‖delayedOGDTraj K M₀ η h g (t + 1) - delayedOGDTraj K M₀ η h g t‖ ≤ η * G := by
  set M := delayedOGDTraj K M₀ η h g
  dsimp only [M]
  rw [delayedOGDTraj_succ, delayedOGDStep_def]
  have hproj := norm_convexProj_sub_le hKne hKc hKconv
    (M t - η • (if h ≤ t then g (t - h) else 0))
    (delayedOGDTraj_mem K hKne hKc hKconv M₀ hM₀ η h g t)
  have hsub : M t - η • (if h ≤ t then g (t - h) else 0) - M t =
      -(η • (if h ≤ t then g (t - h) else 0)) := by abel
  rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hη] at hproj
  have hG : 0 ≤ G := (norm_nonneg (g 0)).trans (hg 0)
  have hg_le : ‖if h ≤ t then g (t - h) else 0‖ ≤ G := by
    split_ifs
    · exact hg (t - h)
    · simpa using hG
  exact hproj.trans (mul_le_mul_of_nonneg_left hg_le hη)

private lemma norm_delayedOGDTraj_sub_add_le [CompleteSpace H] (K : Set H) (hKne : K.Nonempty)
    (hKc : IsClosed K) (hKconv : Convex ℝ K) (M₀ : H) (hM₀ : M₀ ∈ K) (η : ℝ) (hη : 0 ≤ η)
    (h : ℕ) (g : ℕ → H) {G : ℝ} (hg : ∀ s, ‖g s‖ ≤ G) (t k : ℕ) :
    ‖delayedOGDTraj K M₀ η h g t - delayedOGDTraj K M₀ η h g (t + k)‖ ≤ (k : ℝ) * (η * G) := by
  set M := delayedOGDTraj K M₀ η h g
  induction k with
  | zero => simp
  | succ m ih =>
    have hvec : M t - M (t + (m + 1)) = (M t - M (t + m)) - (M (t + m + 1) - M (t + m)) := by
      rw [Nat.add_assoc]; abel
    have hstep := norm_delayedOGDTraj_succ_sub_le K hKne hKc hKconv M₀ hM₀ η hη h g hg (t + m)
    have htri : ‖M t - M (t + (m + 1))‖ ≤ ‖M t - M (t + m)‖ + ‖M (t + m + 1) - M (t + m)‖ := by
      rw [hvec]; exact norm_sub_le _ _
    push_cast; linarith

private lemma inner_convexProj_sub_le [CompleteSpace H] (K : Set H) (hKne : K.Nonempty)
    (hKc : IsClosed K) (hKconv : Convex ℝ K) {η : ℝ} (hη : 0 < η) (u v y : H) (hy : y ∈ K) :
    ⟪v, u - y⟫_ℝ ≤
      (‖u - y‖ ^ 2 - ‖convexProj K (u - η • v) - y‖ ^ 2) / (2 * η) +
        η / 2 * ‖v‖ ^ 2 := by
  set w := convexProj K (u - η • v)
  have hproj := norm_sub_convexProj_sq_le hKne hKc hKconv (u - η • v) hy
  change ‖(u - η • v) - w‖ ^ 2 ≤ ‖(u - η • v) - y‖ ^ 2 - ‖y - w‖ ^ 2 at hproj
  have hLHS : ‖(u - η • v) - w‖ ^ 2 = ‖u - w‖ ^ 2 - 2 * η * ⟪u - w, v⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 := by
    rw [show (u - η • v) - w = (u - w) - η • v by abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, inner_smul_right]; ring
  have hRHS : ‖(u - η • v) - y‖ ^ 2 = ‖u - y‖ ^ 2 - 2 * η * ⟪u - y, v⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 := by
    rw [show (u - η • v) - y = (u - y) - η • v by abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, inner_smul_right]; ring
  have hyw : ‖y - w‖ ^ 2 = ‖w - y‖ ^ 2 := by rw [norm_sub_rev]
  rw [hLHS, hRHS, hyw] at hproj
  have hyoung : 2 * η * ⟪u - w, v⟫_ℝ - ‖u - w‖ ^ 2 ≤ η ^ 2 * ‖v‖ ^ 2 := by
    have hnn : 0 ≤ ‖η • v - (u - w)‖ ^ 2 := sq_nonneg _
    have hexp : ‖η • v - (u - w)‖ ^ 2 = η ^ 2 * ‖v‖ ^ 2 - 2 * η * ⟪v, u - w⟫_ℝ + ‖u - w‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, real_inner_smul_left]; ring
    rw [real_inner_comm]; linarith
  have hmul : 2 * η * ⟪v, u - y⟫_ℝ ≤ ‖u - y‖ ^ 2 - ‖w - y‖ ^ 2 + η ^ 2 * ‖v‖ ^ 2 := by
    rw [real_inner_comm]; linarith
  have h2η : 0 < 2 * η := by positivity
  rw [← mul_le_mul_iff_right₀ h2η]
  have hrhs_eq : (2 * η) * ((‖u - y‖ ^ 2 - ‖w - y‖ ^ 2) / (2 * η) + η / 2 * ‖v‖ ^ 2) =
      ‖u - y‖ ^ 2 - ‖w - y‖ ^ 2 + η ^ 2 * ‖v‖ ^ 2 := by
    field_simp [hη.ne']
  rw [hrhs_eq]
  exact hmul

private lemma sum_range_sub_succ (a : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, (a t - a (t + 1)) = a 0 - a T := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- **Deterministic delayed OGD regret bound**: for step size `η > 0`, delay `h : ℕ`, bounded
gradients `‖g t‖ ≤ G`, domain radius `∀ x ∈ K, ‖x‖ ≤ R`, and comparator `Mstar ∈ K`,
`∑ t < T, ⟪g t, M t - Mstar⟫_ℝ ≤ 2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T`. -/
theorem sum_inner_delayedOGDTraj_sub_le [CompleteSpace H] (K : Set H) (hKne : K.Nonempty)
    (hKc : IsClosed K) (hKconv : Convex ℝ K) (M₀ : H) (hM₀ : M₀ ∈ K) (η : ℝ) (hη : 0 < η)
    (h : ℕ) (g : ℕ → H) {G : ℝ} (hg : ∀ t, ‖g t‖ ≤ G) {R : ℝ} (hR : ∀ x ∈ K, ‖x‖ ≤ R)
    (Mstar : H) (hMstar : Mstar ∈ K) (T : ℕ) :
    ∑ t ∈ Finset.range T, ⟪g t, delayedOGDTraj K M₀ η h g t - Mstar⟫_ℝ ≤
      2 * R ^ 2 / η + η * (h + 1 / 2) * G ^ 2 * T := by
  set M := delayedOGDTraj K M₀ η h g
  have hstep_shifted : ∀ t : ℕ, ⟪g t, M (t + h) - Mstar⟫_ℝ ≤
      (‖M (t + h) - Mstar‖ ^ 2 - ‖M (t + h + 1) - Mstar‖ ^ 2) / (2 * η) + η / 2 * G ^ 2 := by
    intro t
    have hMsucc : M (t + h + 1) = convexProj K (M (t + h) - η • g t) := by
      simp [M, delayedOGDTraj_succ, delayedOGDStep_def, Nat.le_add_left h t, Nat.add_sub_cancel t h]
    have hproj := inner_convexProj_sub_le K hKne hKc hKconv hη (M (t + h)) (g t) Mstar hMstar
    rw [← hMsucc] at hproj
    have hgn : ‖g t‖ ^ 2 ≤ G ^ 2 := sq_le_sq' (by linarith [norm_nonneg (g t), hg t]) (hg t)
    have hmul : η / 2 * ‖g t‖ ^ 2 ≤ η / 2 * G ^ 2 :=
      mul_le_mul_of_nonneg_left hgn (by positivity)
    linarith
  have hdrift : ∀ t : ℕ, ⟪g t, M t - M (t + h)⟫_ℝ ≤ η * h * G ^ 2 := by
    intro t
    have hcs := real_inner_le_norm (g t) (M t - M (t + h))
    have hdiff := norm_delayedOGDTraj_sub_add_le K hKne hKc hKconv M₀ hM₀ η hη.le h g hg t h
    have hG : 0 ≤ G := (norm_nonneg (g 0)).trans (hg 0)
    have hmul1 : ‖g t‖ * ‖M t - M (t + h)‖ ≤ G * ((h : ℝ) * (η * G)) :=
      mul_le_mul (hg t) hdiff (norm_nonneg _) hG
    have heq : G * ((h : ℝ) * (η * G)) = η * h * G ^ 2 := by ring
    linarith
  have hterm : ∀ t ∈ Finset.range T, ⟪g t, M t - Mstar⟫_ℝ ≤
      (‖M (t + h) - Mstar‖ ^ 2 - ‖M (t + h + 1) - Mstar‖ ^ 2) / (2 * η) +
        η * (h + 1 / 2) * G ^ 2 := by
    intro t _
    have hsplit : ⟪g t, M t - Mstar⟫_ℝ =
        ⟪g t, M (t + h) - Mstar⟫_ℝ + ⟪g t, M t - M (t + h)⟫_ℝ := by
      rw [show M t - Mstar = (M (t + h) - Mstar) + (M t - M (t + h)) by abel, inner_add_right]
    have h1 := hstep_shifted t
    have h2 := hdrift t
    have heq : η / 2 * G ^ 2 + η * h * G ^ 2 = η * (h + 1 / 2) * G ^ 2 := by ring
    linarith
  have hsum_le := Finset.sum_le_sum hterm
  have htel : ∑ t ∈ Finset.range T,
      (‖M (t + h) - Mstar‖ ^ 2 - ‖M (t + h + 1) - Mstar‖ ^ 2) / (2 * η) =
      (‖M h - Mstar‖ ^ 2 - ‖M (T + h) - Mstar‖ ^ 2) / (2 * η) := by
    simp_rw [← Finset.sum_div]; congr 1
    simpa [Nat.zero_add, Nat.add_assoc, Nat.add_comm] using
      sum_range_sub_succ (fun t ↦ ‖M (t + h) - Mstar‖ ^ 2) T
  have hMh_mem : M h ∈ K := delayedOGDTraj_mem K hKne hKc hKconv M₀ hM₀ η h g h
  have hnorm_diff : ‖M h - Mstar‖ ≤ 2 * R :=
    (norm_sub_le (M h) Mstar).trans (by linarith [hR (M h) hMh_mem, hR Mstar hMstar])
  have hR_nonneg : 0 ≤ R := (norm_nonneg Mstar).trans (hR Mstar hMstar)
  have hsq_diff : ‖M h - Mstar‖ ^ 2 ≤ (2 * R) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (M h - Mstar)]) hnorm_diff
  have htel_le : (‖M h - Mstar‖ ^ 2 - ‖M (T + h) - Mstar‖ ^ 2) / (2 * η) ≤ 2 * R ^ 2 / η := by
    have hnn : 0 ≤ ‖M (T + h) - Mstar‖ ^ 2 := sq_nonneg _
    have hnum : ‖M h - Mstar‖ ^ 2 - ‖M (T + h) - Mstar‖ ^ 2 ≤ 4 * R ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (by positivity : 0 ≤ 2 * η)
    have hsimp : (4 * R ^ 2) / (2 * η) = 2 * R ^ 2 / η := by field_simp [hη.ne']; ring
    linarith
  rw [Finset.sum_add_distrib, htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
  linarith

end DelayedOGD

end Optimization
