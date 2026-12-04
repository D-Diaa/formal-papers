/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trajectory Convergence for Constrained Nonconvex Projected and Accelerated Gradient Methods

Hilbert-space nonconvex convergence infrastructure for constrained lower-level optimization
trajectories over nonempty closed convex sets `Y : Set H`:

1. **Projected gradient residual and stationarity**: `projGradResidual`, zero-step and
   continuity APIs, variational characterization of normal-cone stationarity
   `projGradResidual_eq_zero_iff_mem_normalCone`, and Calamai–Moré residual-norm monotonicity
   `norm_projGradResidual_mono`.
2. **Variable-step nonconvex projected gradient**: `varProjGradStep`, `varProjGradIter`,
   feasibility `varProjGradIter_mem`, sufficient-decrease descent `apply_varProjGradStep_le`,
   and uniform $O(1/\sqrt{K})$ residual rates over `0 ≤ k ≤ K` and `1 ≤ k ≤ K`.
3. **Ghadimi–Lan constrained nonconvex accelerated gradient**: `nonconvexAgdSeq`,
   `nonconvexAgdU`, `nonconvexAgdV`, `nonconvexAgdY`, feasibility, one-step bound
   `apply_nonconvexAgdU_succ_sub_le`, and uniform $O(1/\sqrt{K})$ residual rates
   `exists_norm_projGradResidual_nonconvexAgdY_le` and
   `exists_norm_projGradResidual_nonconvexAgdY_le_zero`.
4. **Stationary-set fixed-point invariance**: `varProjGradIter_eq_self_of_neg_mem_normalCone` and
   `nonconvexAgd_eq_self_of_neg_mem_normalCone`.
5. **Nonconvex `ℝ` witnesses**: positive sufficient-decrease witness and constrained stationary
   non-global fixed-point witness on `Set.Icc (-2 : ℝ) 2`.

## Main declarations

* `projGradResidual`, `projGradResidual_def`, `projGradResidual_zero_step`,
  `continuous_projGradResidual`, `projGradResidual_eq_zero_iff_mem_normalCone`,
  `norm_projGradResidual_mono`.
* `varProjGradStep`, `varProjGradStep_def`, `varProjGradStep_zero_step`,
  `varProjGradIter`, `varProjGradIter_def`, `varProjGradIter_zero`, `varProjGradIter_succ`,
  `varProjGradIter_mem`, `apply_varProjGradStep_le`,
  `exists_norm_projGradResidual_varProjGradIter_le_zero`,
  `exists_norm_projGradResidual_varProjGradIter_le`.
* `nonconvexAgdSeq`, `nonconvexAgdU`, `nonconvexAgdV`, `nonconvexAgdY`,
  `nonconvexAgdY_mem`, `nonconvexAgdU_mem`, `nonconvexAgdV_mem`,
  `apply_nonconvexAgdU_succ_sub_le`, `exists_norm_projGradResidual_nonconvexAgdY_le`,
  `exists_norm_projGradResidual_nonconvexAgdY_le_zero`.
* `varProjGradIter_eq_self_of_neg_mem_normalCone`, `nonconvexAgd_eq_self_of_neg_mem_normalCone`.
* `exists_nonconvex_projGrad_decrease_witness`, `exists_stationary_nonglobal_fixedPoint_witness`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Optimization.Bilevel

/-! ### Private sum and telescoping helpers -/

private lemma sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (φ : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (φ k - φ (k + 1)) = φ a - φ b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab', ih hab']
      ring

private lemma sum_Ico_inv_succ_sq_le {K : ℕ} (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 1 := by
  have hle : ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤
      ∑ k ∈ Finset.Ico 1 K, ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hid : (1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1) =
        1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp [hk_pos.ne', hk1_pos.ne']
      ring
    rw [hid]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith
  refine hle.trans ?_
  have htel := sum_Ico_sub_succ hK (fun k ↦ (1 : ℝ) / (k : ℝ))
  simp only [Nat.cast_add, Nat.cast_one] at htel
  rw [htel]
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hdiv : 0 ≤ (1 : ℝ) / (K : ℝ) := div_nonneg zero_le_one hK_nonneg
  have hone : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
  linarith

/-! ### Projected gradient residual and normal-cone stationarity -/

section Residual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Projected gradient residual `y - Optimization.metricProj Y (y - α • g y)` on a real Hilbert
space. -/
noncomputable def projGradResidual (Y : Set H) (α : ℝ) (g : H → H) (y : H) : H :=
  y - Optimization.metricProj Y (y - α • g y)

/-- Defining formula for `Optimization.Bilevel.projGradResidual`. -/
theorem projGradResidual_def (Y : Set H) (α : ℝ) (g : H → H) (y : H) :
    projGradResidual Y α g y = y - Optimization.metricProj Y (y - α • g y) := rfl

/-- At zero stepsize, `projGradResidual Y 0 g y = 0` for any feasible point `y ∈ Y`. -/
@[simp, grind =]
theorem projGradResidual_zero_step (Y : Set H) (g : H → H) {y : H} (hy : y ∈ Y) :
    projGradResidual Y 0 g y = 0 := by
  rw [projGradResidual_def, zero_smul, sub_zero, Optimization.metricProj_eq_self hy, sub_self]

/-- Continuity of `projGradResidual Y α g` when `g` is continuous. -/
theorem continuous_projGradResidual (Y : Set H) (α : ℝ) {g : H → H} (hg : Continuous g) :
    Continuous (projGradResidual Y α g) := by
  have hfun : projGradResidual Y α g = fun y ↦ y - Optimization.metricProj Y (y - α • g y) :=
    funext (projGradResidual_def Y α g)
  rw [hfun]
  exact continuous_id.sub
    ((Optimization.continuous_metricProj Y).comp (continuous_id.sub (hg.const_smul α)))

/-- Equivalence between vanishing projected gradient residual and normal-cone stationarity
`-g y ∈ Optimization.normalCone Y y` for `0 < α` on nonempty closed convex `Y`. -/
theorem projGradResidual_eq_zero_iff_mem_normalCone {Y : Set H} (hne : Y.Nonempty)
    (hclosed : IsClosed Y) (hconv : Convex ℝ Y) {α : ℝ} (hα : 0 < α) (g : H → H) (y : H) :
    projGradResidual Y α g y = 0 ↔ -g y ∈ Optimization.normalCone Y y := by
  rw [projGradResidual_def, sub_eq_zero, Optimization.eq_metricProj_iff hne hclosed hconv,
    Optimization.mem_normalCone_iff]
  refine and_congr_right fun _hy ↦ forall_congr' fun z ↦ imp_congr_right fun _hz ↦ ?_
  rw [show (y - α • g y) - y = α • (-g y) by rw [smul_neg]; abel, real_inner_smul_left]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hα, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hα.le h⟩

/-- Monotonicity of `‖projGradResidual Y α g y‖` in the stepsize `0 < α₁ ≤ α₂` for `y ∈ Y` on
closed convex `Y`. -/
theorem norm_projGradResidual_mono {Y : Set H} (hclosed : IsClosed Y) (hconv : Convex ℝ Y)
    {g : H → H} {y : H} (hy : y ∈ Y) {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα : α₁ ≤ α₂) :
    ‖projGradResidual Y α₁ g y‖ ≤ ‖projGradResidual Y α₂ g y‖ := by
  rw [projGradResidual_def, projGradResidual_def, norm_sub_rev y, norm_sub_rev y]
  exact Optimization.norm_metricProj_sub_smul_mono hclosed hconv hy (g y) hα₁ hα

end Residual

/-! ### Variable-step nonconvex projected gradient -/

section VarProjGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single projected-gradient step `Optimization.metricProj Y (y - α • g y)`. -/
noncomputable def varProjGradStep (Y : Set H) (α : ℝ) (g : H → H) (y : H) : H :=
  Optimization.metricProj Y (y - α • g y)

/-- Defining formula for `Optimization.Bilevel.varProjGradStep`. -/
theorem varProjGradStep_def (Y : Set H) (α : ℝ) (g : H → H) (y : H) :
    varProjGradStep Y α g y = Optimization.metricProj Y (y - α • g y) := rfl

/-- At zero stepsize, `varProjGradStep Y 0 g y = y` for any feasible point `y ∈ Y`. -/
@[simp, grind =]
theorem varProjGradStep_zero_step (Y : Set H) (g : H → H) {y : H} (hy : y ∈ Y) :
    varProjGradStep Y 0 g y = y := by
  rw [varProjGradStep_def, zero_smul, sub_zero, Optimization.metricProj_eq_self hy]

/-- Every projected-gradient step lands in `Y` when `Y` is nonempty, closed, and convex. -/
theorem varProjGradStep_mem {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) (α : ℝ) (g : H → H) (y : H) :
    varProjGradStep Y α g y ∈ Y :=
  Optimization.metricProj_mem hne hclosed hconv _

/-- Displacement identity `y - varProjGradStep Y α g y = projGradResidual Y α g y`. -/
theorem sub_varProjGradStep_eq_projGradResidual (Y : Set H) (α : ℝ) (g : H → H) (y : H) :
    y - varProjGradStep Y α g y = projGradResidual Y α g y := rfl

/-- Variable-stepsize projected-gradient iterate sequence starting from `z`. -/
noncomputable def varProjGradIter (Y : Set H) (α : ℕ → ℝ) (g : H → H) (z : H) : ℕ → H
  | 0 => z
  | k + 1 => varProjGradStep Y (α k) g (varProjGradIter Y α g z k)

/-- Initial iterate `varProjGradIter Y α g z 0 = z`. -/
@[simp, grind =]
theorem varProjGradIter_zero (Y : Set H) (α : ℕ → ℝ) (g : H → H) (z : H) :
    varProjGradIter Y α g z 0 = z := rfl

/-- Recursive step `varProjGradIter Y α g z (k + 1) = varProjGradStep Y (α k) g (...)`. -/
@[simp, grind =]
theorem varProjGradIter_succ (Y : Set H) (α : ℕ → ℝ) (g : H → H) (z : H) (k : ℕ) :
    varProjGradIter Y α g z (k + 1) =
      varProjGradStep Y (α k) g (varProjGradIter Y α g z k) := rfl

/-- Defining characterization of `Optimization.Bilevel.varProjGradIter`. -/
theorem varProjGradIter_def (Y : Set H) (α : ℕ → ℝ) (g : H → H) (z : H) (k : ℕ) :
    varProjGradIter Y α g z k =
      Nat.casesOn k z fun m ↦ varProjGradStep Y (α m) g (varProjGradIter Y α g z m) := by
  cases k <;> rfl

/-- For `1 ≤ k`, `varProjGradIter Y α g z k` lies in `Y` without requiring `z ∈ Y`. -/
theorem varProjGradIter_mem_of_one_le {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) (α : ℕ → ℝ) (g : H → H) (z : H) {k : ℕ} (hk : 1 ≤ k) :
    varProjGradIter Y α g z k ∈ Y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  exact varProjGradStep_mem hne hclosed hconv _ _ _

/-- Feasibility of all iterates `varProjGradIter Y α g z k ∈ Y` when `z ∈ Y`. -/
theorem varProjGradIter_mem {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) (α : ℕ → ℝ) (g : H → H) {z : H} (hz : z ∈ Y) (k : ℕ) :
    varProjGradIter Y α g z k ∈ Y := by
  cases k with
  | zero => exact hz
  | succ m => exact varProjGradStep_mem hne hclosed hconv _ _ _

/-- Sufficient decrease of an `L`-smooth objective under a projected-gradient step of size
`0 < α` at `y ∈ Y`. -/
theorem apply_varProjGradStep_le {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {y : H} (hy : y ∈ Y) {α : ℝ} (hα : 0 < α) :
    f (varProjGradStep Y α g y) ≤ f y - (1 / α - L / 2) * ‖projGradResidual Y α g y‖ ^ 2 := by
  set p := varProjGradStep Y α g y
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv (y - α • g y) hy
  rw [← varProjGradStep_def] at hvi
  have hdesc : ⟪g y, p - y⟫_ℝ ≤ -(1 / α) * ‖p - y‖ ^ 2 := by
    rw [show (y - α • g y) - p = -(p - y) - α • g y by abel,
      show y - p = -(p - y) by abel, inner_sub_left, inner_neg_left, inner_neg_right,
      inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, real_inner_smul_left] at hvi
    calc ⟪g y, p - y⟫_ℝ = (α * ⟪g y, p - y⟫_ℝ) / α := by field_simp [hα.ne']
      _ ≤ (-(‖p - y‖ ^ 2)) / α := div_le_div_of_nonneg_right (by linarith) hα.le
      _ = -(1 / α) * ‖p - y‖ ^ 2 := by ring
  have hsmooth := hf.apply_le_add_inner_add_div_norm_sq y p
  have hnorm : ‖p - y‖ = ‖projGradResidual Y α g y‖ := by
    rw [← sub_varProjGradStep_eq_projGradResidual, norm_sub_rev]
  rw [hnorm] at hdesc hsmooth
  linarith

private lemma apply_varProjGradIter_le_init {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {α : ℕ → ℝ} {α_lo α_hi : ℝ} (hα_lo : 0 < α_lo)
    (hα : ∀ k, α_lo ≤ α k ∧ α k ≤ α_hi) (hαL : α_hi * L < 2) {z : H} (hz : z ∈ Y) (k : ℕ) :
    f (varProjGradIter Y α g z k) ≤ f z := by
  have hα_hi_pos : 0 < α_hi := hα_lo.trans_le ((hα 0).1.trans (hα 0).2)
  have hc_pos : 0 < 1 / α_hi - L / 2 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) hα_hi_pos]
    linarith
  induction k with
  | zero => exact le_rfl
  | succ m ih =>
    have hym : varProjGradIter Y α g z m ∈ Y := varProjGradIter_mem hne hclosed hconv α g hz m
    have hαm_pos : 0 < α m := hα_lo.trans_le (hα m).1
    have hdec := apply_varProjGradStep_le hf hne hclosed hconv hym hαm_pos
    have hinv : 0 ≤ 1 / α m - L / 2 := by
      have : 1 / α_hi ≤ 1 / α m := one_div_le_one_div_of_le hαm_pos (hα m).2
      linarith
    have hnonneg : 0 ≤ (1 / α m - L / 2) *
        ‖projGradResidual Y (α m) g (varProjGradIter Y α g z m)‖ ^ 2 := by positivity
    rw [varProjGradIter_succ]
    linarith

private lemma exists_norm_projGradResidual_varProjGradIter_Ico_le {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {α : ℕ → ℝ} {α_lo α_hi : ℝ} (hα_lo : 0 < α_lo)
    (hα : ∀ k, α_lo ≤ α k ∧ α k ≤ α_hi) (hαL : α_hi * L < 2) {z : H} (hz : z ∈ Y)
    {M_lo : ℝ} (hbound : ∀ y ∈ Y, M_lo ≤ f y) {a b : ℕ} (hab : a < b) :
    ∃ k ∈ Finset.Ico a b,
      ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ≤
        Real.sqrt ((f z - M_lo) / ((1 / α_hi - L / 2) * ((b - a : ℕ) : ℝ))) := by
  have hα_hi_pos : 0 < α_hi := hα_lo.trans_le ((hα 0).1.trans (hα 0).2)
  have hc_pos : 0 < 1 / α_hi - L / 2 := by
    rw [sub_pos, div_lt_div_iff₀ (by norm_num) hα_hi_pos]
    linarith
  have hstep : ∀ k : ℕ,
      (1 / α_hi - L / 2) * ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ^ 2 ≤
        f (varProjGradIter Y α g z k) - f (varProjGradIter Y α g z (k + 1)) := by
    intro k
    have hyk : varProjGradIter Y α g z k ∈ Y := varProjGradIter_mem hne hclosed hconv α g hz k
    have hαk_lo : α_lo ≤ α k := (hα k).1
    have hαk_hi : α k ≤ α_hi := (hα k).2
    have hαk_pos : 0 < α k := hα_lo.trans_le hαk_lo
    have hdec := apply_varProjGradStep_le hf hne hclosed hconv hyk hαk_pos
    have hmono : ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ≤
        ‖projGradResidual Y (α k) g (varProjGradIter Y α g z k)‖ :=
      norm_projGradResidual_mono hclosed hconv hyk hα_lo hαk_lo
    have hsq : ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ^ 2 ≤
        ‖projGradResidual Y (α k) g (varProjGradIter Y α g z k)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmono 2
    have hinv : 1 / α_hi - L / 2 ≤ 1 / α k - L / 2 := by
      have : 1 / α_hi ≤ 1 / α k := one_div_le_one_div_of_le hαk_pos hαk_hi
      linarith
    have hmul : (1 / α_hi - L / 2) *
        ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ^ 2 ≤
        (1 / α k - L / 2) *
          ‖projGradResidual Y (α k) g (varProjGradIter Y α g z k)‖ ^ 2 :=
      mul_le_mul hinv hsq (sq_nonneg _) (le_trans hc_pos.le hinv)
    rw [varProjGradIter_succ]
    linarith
  have hsum : (1 / α_hi - L / 2) *
      ∑ k ∈ Finset.Ico a b, ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ^ 2 ≤
      f z - M_lo := by
    rw [Finset.mul_sum]
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.Ico a b) ↦ hstep k
    rw [sum_Ico_sub_succ hab.le (fun k ↦ f (varProjGradIter Y α g z k))] at h1
    have hfa := apply_varProjGradIter_le_init hf hne hclosed hconv hα_lo hα hαL hz a
    have hfb := hbound _ (varProjGradIter_mem hne hclosed hconv α g hz b)
    linarith
  have hne_ico : (Finset.Ico a b).Nonempty := ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  obtain ⟨k, hk_mem, hk_min⟩ :=
    Finset.exists_min_image (Finset.Ico a b)
      (fun j ↦ ‖projGradResidual Y α_lo g (varProjGradIter Y α g z j)‖ ^ 2) hne_ico
  have hcard_le : ((b - a : ℕ) : ℝ) *
      ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ^ 2 ≤
      ∑ j ∈ Finset.Ico a b, ‖projGradResidual Y α_lo g (varProjGradIter Y α g z j)‖ ^ 2 := by
    have h1 := Finset.card_nsmul_le_sum (Finset.Ico a b)
      (fun j ↦ ‖projGradResidual Y α_lo g (varProjGradIter Y α g z j)‖ ^ 2)
      (‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ^ 2) (fun j hj ↦ hk_min j hj)
    simpa only [Nat.card_Ico, nsmul_eq_mul] using h1
  have hcard_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hab
  have hprod : ((1 / α_hi - L / 2) * ((b - a : ℕ) : ℝ)) *
      ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ^ 2 ≤ f z - M_lo := by
    have hm := mul_le_mul_of_nonneg_left hcard_le hc_pos.le
    linarith
  have hden_pos : 0 < (1 / α_hi - L / 2) * ((b - a : ℕ) : ℝ) := mul_pos hc_pos hcard_pos
  have hsq_le : ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ^ 2 ≤
      (f z - M_lo) / ((1 / α_hi - L / 2) * ((b - a : ℕ) : ℝ)) :=
    (le_div_iff₀' hden_pos).mpr hprod
  exact ⟨k, hk_mem, Real.le_sqrt_of_sq_le hsq_le⟩

/-- Uniform `O(1 / √(K + 1))` projected-gradient residual rate over `0 ≤ k ≤ K` for
variable-step nonconvex projected gradient descent. -/
theorem exists_norm_projGradResidual_varProjGradIter_le_zero {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {α : ℕ → ℝ} {α_lo α_hi : ℝ} (hα_lo : 0 < α_lo)
    (hα : ∀ k, α_lo ≤ α k ∧ α k ≤ α_hi) (hαL : α_hi * L < 2) {z : H} (hz : z ∈ Y)
    {M_lo : ℝ} (hbound : ∀ y ∈ Y, M_lo ≤ f y) (K : ℕ) :
    ∃ k ∈ Finset.range (K + 1),
      ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ≤
        Real.sqrt ((f z - M_lo) / ((1 / α_hi - L / 2) * ((K : ℝ) + 1))) := by
  have h := exists_norm_projGradResidual_varProjGradIter_Ico_le hf hne hclosed hconv hα_lo hα hαL
    hz hbound (a := 0) (b := K + 1) (Nat.succ_pos K)
  simpa only [Nat.Ico_zero_eq_range, Nat.sub_zero, Nat.cast_add, Nat.cast_one] using h

/-- Uniform `O(1 / √K)` projected-gradient residual rate over `1 ≤ k ≤ K` (`1 ≤ K`) for
variable-step nonconvex projected gradient descent. -/
theorem exists_norm_projGradResidual_varProjGradIter_le {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {α : ℕ → ℝ} {α_lo α_hi : ℝ} (hα_lo : 0 < α_lo)
    (hα : ∀ k, α_lo ≤ α k ∧ α k ≤ α_hi) (hαL : α_hi * L < 2) {z : H} (hz : z ∈ Y)
    {M_lo : ℝ} (hbound : ∀ y ∈ Y, M_lo ≤ f y) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc 1 K,
      ‖projGradResidual Y α_lo g (varProjGradIter Y α g z k)‖ ≤
        Real.sqrt ((f z - M_lo) / ((1 / α_hi - L / 2) * (K : ℝ))) := by
  have h := exists_norm_projGradResidual_varProjGradIter_Ico_le hf hne hclosed hconv hα_lo hα hαL
    hz hbound (a := 1) (b := K + 1) (Nat.lt_succ_of_le hK)
  have heq : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := by
    ext j
    simp [Finset.mem_Ico, Finset.mem_Icc]
  simpa only [heq, Nat.add_sub_cancel] using h

end VarProjGrad

/-! ### Ghadimi–Lan constrained nonconvex accelerated gradient descent -/

section NonconvexAGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Coupled state recursion `(u_k, v_k)` of Ghadimi–Lan constrained nonconvex accelerated gradient
descent starting from `(z, z)` with `α_k = 2 / (k + 1)`, `β = 1 / (2 * L)`, and
`λ_k = k * β / 2`. -/
noncomputable def nonconvexAgdSeq (Y : Set H) (L : ℝ) (g : H → H) (z : H) : ℕ → H × H
  | 0 => (z, z)
  | k + 1 =>
    let uv := nonconvexAgdSeq Y L g z k
    let α : ℝ := 2 / ((k : ℝ) + 1)
    let β : ℝ := 1 / (2 * L)
    let lam : ℝ := (k : ℝ) * β / 2
    let yNext := (1 - α) • uv.1 + α • uv.2
    (Optimization.metricProj Y (yNext - β • g yNext),
      Optimization.metricProj Y (uv.2 - lam • g yNext))

/-- Primal projection iterate `u_k` of Ghadimi–Lan constrained nonconvex AGD. -/
noncomputable def nonconvexAgdU (Y : Set H) (L : ℝ) (g : H → H) (z : H) (k : ℕ) : H :=
  (nonconvexAgdSeq Y L g z k).1

/-- Dual projection iterate `v_k` of Ghadimi–Lan constrained nonconvex AGD. -/
noncomputable def nonconvexAgdV (Y : Set H) (L : ℝ) (g : H → H) (z : H) (k : ℕ) : H :=
  (nonconvexAgdSeq Y L g z k).2

/-- Extrapolated evaluation sequence `y_k` of Ghadimi–Lan constrained nonconvex AGD, with
`y_0 = z` and `y_{k+1} = (1 - 2 / (k + 1)) • u_k + (2 / (k + 1)) • v_k`. -/
noncomputable def nonconvexAgdY (Y : Set H) (L : ℝ) (g : H → H) (z : H) : ℕ → H
  | 0 => z
  | k + 1 =>
    let α : ℝ := 2 / ((k : ℝ) + 1)
    (1 - α) • nonconvexAgdU Y L g z k + α • nonconvexAgdV Y L g z k

/-- Initial state `nonconvexAgdSeq Y L g z 0 = (z, z)`. -/
@[simp, grind =]
theorem nonconvexAgdSeq_zero (Y : Set H) (L : ℝ) (g : H → H) (z : H) :
    nonconvexAgdSeq Y L g z 0 = (z, z) := rfl

/-- Recursive characterization of `Optimization.Bilevel.nonconvexAgdSeq`. -/
theorem nonconvexAgdSeq_def (Y : Set H) (L : ℝ) (g : H → H) (z : H) (k : ℕ) :
    nonconvexAgdSeq Y L g z k =
      Nat.casesOn k (z, z) fun m ↦
        let uv := nonconvexAgdSeq Y L g z m
        let α : ℝ := 2 / ((m : ℝ) + 1)
        let β : ℝ := 1 / (2 * L)
        let lam : ℝ := (m : ℝ) * β / 2
        let yNext := (1 - α) • uv.1 + α • uv.2
        (Optimization.metricProj Y (yNext - β • g yNext),
          Optimization.metricProj Y (uv.2 - lam • g yNext)) := by
  cases k <;> rfl

/-- Defining formula for `Optimization.Bilevel.nonconvexAgdU`. -/
theorem nonconvexAgdU_def (Y : Set H) (L : ℝ) (g : H → H) (z : H) (k : ℕ) :
    nonconvexAgdU Y L g z k = (nonconvexAgdSeq Y L g z k).1 := rfl

/-- Defining formula for `Optimization.Bilevel.nonconvexAgdV`. -/
theorem nonconvexAgdV_def (Y : Set H) (L : ℝ) (g : H → H) (z : H) (k : ℕ) :
    nonconvexAgdV Y L g z k = (nonconvexAgdSeq Y L g z k).2 := rfl

/-- Defining characterization of `Optimization.Bilevel.nonconvexAgdY`. -/
theorem nonconvexAgdY_def (Y : Set H) (L : ℝ) (g : H → H) (z : H) (k : ℕ) :
    nonconvexAgdY Y L g z k =
      Nat.casesOn k z fun m ↦
        (1 - 2 / ((m : ℝ) + 1)) • nonconvexAgdU Y L g z m +
          (2 / ((m : ℝ) + 1)) • nonconvexAgdV Y L g z m := by
  cases k <;> rfl

/-- Initial iterate `nonconvexAgdU Y L g z 0 = z`. -/
@[simp, grind =]
theorem nonconvexAgdU_zero (Y : Set H) (L : ℝ) (g : H → H) (z : H) :
    nonconvexAgdU Y L g z 0 = z := rfl

/-- Initial iterate `nonconvexAgdV Y L g z 0 = z`. -/
@[simp, grind =]
theorem nonconvexAgdV_zero (Y : Set H) (L : ℝ) (g : H → H) (z : H) :
    nonconvexAgdV Y L g z 0 = z := rfl

/-- Initial iterate `nonconvexAgdY Y L g z 0 = z`. -/
@[simp, grind =]
theorem nonconvexAgdY_zero (Y : Set H) (L : ℝ) (g : H → H) (z : H) :
    nonconvexAgdY Y L g z 0 = z := rfl

/-- Successor formula for `nonconvexAgdY Y L g z (k + 1)`. -/
@[simp, grind =]
theorem nonconvexAgdY_succ (Y : Set H) (L : ℝ) (g : H → H) (z : H) (k : ℕ) :
    nonconvexAgdY Y L g z (k + 1) =
      (1 - 2 / ((k : ℝ) + 1)) • nonconvexAgdU Y L g z k +
        (2 / ((k : ℝ) + 1)) • nonconvexAgdV Y L g z k := rfl

/-- Successor formula for `nonconvexAgdU Y L g z (k + 1)`. -/
@[simp, grind =]
theorem nonconvexAgdU_succ (Y : Set H) (L : ℝ) (g : H → H) (z : H) (k : ℕ) :
    nonconvexAgdU Y L g z (k + 1) =
      Optimization.metricProj Y
        (nonconvexAgdY Y L g z (k + 1) - (1 / (2 * L)) • g (nonconvexAgdY Y L g z (k + 1))) :=
  rfl

/-- Successor formula for `nonconvexAgdV Y L g z (k + 1)`. -/
@[simp, grind =]
theorem nonconvexAgdV_succ (Y : Set H) (L : ℝ) (g : H → H) (z : H) (k : ℕ) :
    nonconvexAgdV Y L g z (k + 1) =
      Optimization.metricProj Y
        (nonconvexAgdV Y L g z k -
          ((k : ℝ) * (1 / (2 * L)) / 2) • g (nonconvexAgdY Y L g z (k + 1))) := rfl

/-- At `k = 1`, `nonconvexAgdY Y L g z 1 = z` because `u_0 = v_0 = z`. -/
theorem nonconvexAgdY_one (Y : Set H) (L : ℝ) (g : H → H) (z : H) :
    nonconvexAgdY Y L g z 1 = z := by
  rw [nonconvexAgdY_succ, nonconvexAgdU_zero, nonconvexAgdV_zero, ← add_smul]
  norm_num

/-- Feasibility of primal AGD iterates `nonconvexAgdU Y L g z k ∈ Y` when `z ∈ Y`. -/
theorem nonconvexAgdU_mem {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {L : ℝ} {g : H → H} {z : H} (hz : z ∈ Y) (k : ℕ) :
    nonconvexAgdU Y L g z k ∈ Y := by
  cases k with
  | zero => exact hz
  | succ m =>
    rw [nonconvexAgdU_succ]
    exact Optimization.metricProj_mem hne hclosed hconv _

/-- Feasibility of dual AGD iterates `nonconvexAgdV Y L g z k ∈ Y` when `z ∈ Y`. -/
theorem nonconvexAgdV_mem {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {L : ℝ} {g : H → H} {z : H} (hz : z ∈ Y) (k : ℕ) :
    nonconvexAgdV Y L g z k ∈ Y := by
  cases k with
  | zero => exact hz
  | succ m =>
    rw [nonconvexAgdV_succ]
    exact Optimization.metricProj_mem hne hclosed hconv _

/-- Feasibility of extrapolated AGD iterates `nonconvexAgdY Y L g z k ∈ Y` when `z ∈ Y`. -/
theorem nonconvexAgdY_mem {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {L : ℝ} {g : H → H} {z : H} (hz : z ∈ Y) (k : ℕ) :
    nonconvexAgdY Y L g z k ∈ Y := by
  rcases k with _ | _ | m
  · exact hz
  · rw [nonconvexAgdY_one]; exact hz
  · rw [nonconvexAgdY_succ]
    have hu := nonconvexAgdU_mem hne hclosed hconv (L := L) (g := g) hz (m + 1)
    have hv := nonconvexAgdV_mem hne hclosed hconv (L := L) (g := g) hz (m + 1)
    have hden : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast; linarith
    have hα_pos : 0 ≤ 2 / (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    have hα_le : 2 / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr hden
    exact hconv hu hv (sub_nonneg.mpr hα_le) hα_pos (sub_add_cancel _ _)

/-- One-step energy bound for Ghadimi–Lan constrained nonconvex AGD at step `k`. -/
theorem apply_nonconvexAgdU_succ_sub_le {L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {z : H} (hz : z ∈ Y) {D : ℝ} (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, ‖a - b‖ ≤ D)
    (k : ℕ) :
    f (nonconvexAgdU Y L g z (k + 1)) - f (nonconvexAgdU Y L g z k) ≤
      -(L / 2) * ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (k + 1))‖ ^ 2 +
        (3 * L / 2) * (2 / ((k : ℝ) + 1)) ^ 2 * D ^ 2 := by
  set β : ℝ := 1 / (2 * L)
  set yNext := nonconvexAgdY Y L g z (k + 1)
  set uCurr := nonconvexAgdU Y L g z k
  set uNext := nonconvexAgdU Y L g z (k + 1)
  set vCurr := nonconvexAgdV Y L g z k
  have huCurr_mem : uCurr ∈ Y := nonconvexAgdU_mem hne hclosed hconv hz k
  have hvCurr_mem : vCurr ∈ Y := nonconvexAgdV_mem hne hclosed hconv hz k
  have h1 : f uNext - f yNext ≤
      ⟪g yNext, uNext - yNext⟫_ℝ + L / 2 * ‖uNext - yNext‖ ^ 2 := by
    linarith [hf.apply_le_add_inner_add_div_norm_sq yNext uNext]
  have h2 : f yNext - f uCurr ≤
      ⟪g yNext, yNext - uCurr⟫_ℝ + L / 2 * ‖yNext - uCurr‖ ^ 2 := by
    have hlow := (abs_le.mp (hf.abs_sub_sub_inner_le yNext uCurr)).1
    rw [show ⟪g yNext, yNext - uCurr⟫_ℝ = -⟪g yNext, uCurr - yNext⟫_ℝ by
      rw [← inner_neg_right]; congr 1; abel]
    rw [norm_sub_rev yNext uCurr]
    linarith
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv
    (yNext - β • g yNext) huCurr_mem
  rw [show Optimization.metricProj Y (yNext - β • g yNext) = uNext from
    (nonconvexAgdU_succ Y L g z k).symm] at hvi
  have hvi' : ⟪g yNext, uNext - uCurr⟫_ℝ ≤ 2 * L * ⟪yNext - uNext, uNext - uCurr⟫_ℝ := by
    rw [show (yNext - β • g yNext) - uNext = (yNext - uNext) - β • g yNext by abel,
      show uCurr - uNext = -(uNext - uCurr) by abel, inner_sub_left, inner_neg_right,
      inner_neg_right, real_inner_smul_left] at hvi
    have hβ_pos : 0 < β := by positivity
    have hmul : ⟪g yNext, uNext - uCurr⟫_ℝ ≤ (1 / β) * ⟪yNext - uNext, uNext - uCurr⟫_ℝ := by
      calc ⟪g yNext, uNext - uCurr⟫_ℝ
          = (β * ⟪g yNext, uNext - uCurr⟫_ℝ) / β := by field_simp [hβ_pos.ne']
        _ ≤ ⟪yNext - uNext, uNext - uCurr⟫_ℝ / β :=
            div_le_div_of_nonneg_right (by linarith) hβ_pos.le
        _ = (1 / β) * ⟪yNext - uNext, uNext - uCurr⟫_ℝ := by ring
    rwa [show 1 / β = 2 * L by dsimp only [β]; field_simp [hL.ne']] at hmul
  have hsplit_inner : ⟪yNext - uNext, uNext - uCurr⟫_ℝ =
      -‖uNext - yNext‖ ^ 2 + ⟪yNext - uNext, yNext - uCurr⟫_ℝ := by
    rw [show uNext - uCurr = -(yNext - uNext) + (yNext - uCurr) by abel,
      inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq, norm_sub_rev]
  have hcs : 2 * ⟪yNext - uNext, yNext - uCurr⟫_ℝ ≤
      ‖uNext - yNext‖ ^ 2 + ‖yNext - uCurr‖ ^ 2 := by
    have hin := real_inner_le_norm (yNext - uNext) (yNext - uCurr)
    rw [norm_sub_rev yNext uNext] at hin
    nlinarith [sq_nonneg (‖uNext - yNext‖ - ‖yNext - uCurr‖)]
  have hcomb : f uNext - f uCurr ≤
      -(L / 2) * ‖uNext - yNext‖ ^ 2 + (3 * L / 2) * ‖yNext - uCurr‖ ^ 2 := by
    have hgin : ⟪g yNext, uNext - yNext⟫_ℝ + ⟪g yNext, yNext - uCurr⟫_ℝ =
        ⟪g yNext, uNext - uCurr⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hyoung : 2 * L * ⟪yNext - uNext, uNext - uCurr⟫_ℝ ≤
        -L * ‖uNext - yNext‖ ^ 2 + L * ‖yNext - uCurr‖ ^ 2 := by
      rw [hsplit_inner]
      nlinarith
    linarith
  have hy_diff : yNext - uCurr = (2 / ((k : ℝ) + 1)) • (vCurr - uCurr) := by
    dsimp only [yNext]
    rw [nonconvexAgdY_succ, sub_smul, one_smul, smul_sub]
    abel
  have hy_norm_sq : ‖yNext - uCurr‖ ^ 2 ≤ (2 / ((k : ℝ) + 1)) ^ 2 * D ^ 2 := by
    rw [hy_diff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    have hd : ‖vCurr - uCurr‖ ≤ D := hdiam vCurr hvCurr_mem uCurr huCurr_mem
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by positivity)
  have hres : ‖uNext - yNext‖ = ‖projGradResidual Y (1 / (2 * L)) g yNext‖ := by
    rw [projGradResidual_def, ← nonconvexAgdU_succ, norm_sub_rev]
  rw [hres] at hcomb
  nlinarith

private lemma apply_nonconvexAgdU_one_sub_zero_le {L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H}
    (hf : TauCeti.HasLipschitzGrad L f g) {Y : Set H} (hne : Y.Nonempty) (hclosed : IsClosed Y)
    (hconv : Convex ℝ Y) {z : H} (hz : z ∈ Y) :
    (L / 2) * ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z 1)‖ ^ 2 ≤
      f (nonconvexAgdU Y L g z 0) - f (nonconvexAgdU Y L g z 1) := by
  have hdec := apply_varProjGradStep_le hf hne hclosed hconv hz (α := 1 / (2 * L)) (by positivity)
  have hu1 : nonconvexAgdU Y L g z 1 = varProjGradStep Y (1 / (2 * L)) g z := by
    rw [nonconvexAgdU_succ, nonconvexAgdY_one, varProjGradStep_def]
  have hinv : 1 / (1 / (2 * L)) - L / 2 = 3 * L / 2 := by
    field_simp [hL.ne']
    ring
  rw [nonconvexAgdY_one, nonconvexAgdU_zero, hu1]
  have hsq : 0 ≤ L * ‖projGradResidual Y (1 / (2 * L)) g z‖ ^ 2 := by positivity
  linarith

/-- Explicit uniform `O(1 / √K)` projected-gradient residual rate over `1 ≤ k ≤ K` for
Ghadimi–Lan constrained nonconvex AGD on a bounded nonempty closed convex set `Y`. -/
theorem exists_norm_projGradResidual_nonconvexAgdY_le {L : ℝ} (hL : 0 < L) {f : H → ℝ}
    {g : H → H} (hf : TauCeti.HasLipschitzGrad L f g) {Y : Set H} (hne : Y.Nonempty)
    (hclosed : IsClosed Y) (hconv : Convex ℝ Y) {z : H} (hz : z ∈ Y) {M_lo D : ℝ}
    (hbound : ∀ y ∈ Y, M_lo ≤ f y) (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, ‖a - b‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc 1 K,
      ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z k)‖ ≤
        Real.sqrt (2 * (f z - M_lo) / L + 12 * D ^ 2) / Real.sqrt K := by
  let err : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 6 * L * D ^ 2 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2)
  have hstep : ∀ k ∈ Finset.range K,
      (L / 2) *
        ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (k + 1))‖ ^ 2 ≤
        (f (nonconvexAgdU Y L g z k) - f (nonconvexAgdU Y L g z (k + 1))) + err k := by
    intro k _
    by_cases hk0 : k = 0
    · subst hk0
      have h0 := apply_nonconvexAgdU_one_sub_zero_le hL hf hne hclosed hconv hz
      simpa only [err, ite_true, zero_add, add_zero] using h0
    · have h1 := apply_nonconvexAgdU_succ_sub_le hL hf hne hclosed hconv hz hdiam k
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hconst : (3 * L / 2) * (2 / ((k : ℝ) + 1)) ^ 2 * D ^ 2 =
          6 * L * D ^ 2 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
        field_simp [hk1_ne]
        ring
      have herr : err k = 6 * L * D ^ 2 * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := ite_eq_right hk0
      linarith
  have herr_sum : ∑ k ∈ Finset.range K, err k ≤ 6 * L * D ^ 2 := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hK]
    have h0 : err 0 = 0 := ite_eq_left rfl
    have hcongr : ∑ k ∈ Finset.Ico 1 K, err k =
        (6 * L * D ^ 2) * ∑ k ∈ Finset.Ico 1 K, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      exact ite_eq_right hk_ne
    rw [h0, zero_add, hcongr]
    have hinv := mul_le_mul_of_nonneg_left (sum_Ico_inv_succ_sq_le hK)
      (show 0 ≤ 6 * L * D ^ 2 by positivity)
    linarith
  have hsum_le : (L / 2) * ∑ k ∈ Finset.range K,
      ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (k + 1))‖ ^ 2 ≤
      (f z - M_lo) + 6 * L * D ^ 2 := by
    rw [Finset.mul_sum]
    have hs := Finset.sum_le_sum hstep
    rw [Finset.sum_add_distrib, ← Nat.Ico_zero_eq_range,
      sum_Ico_sub_succ (Nat.zero_le K) (fun k ↦ f (nonconvexAgdU Y L g z k)),
      Nat.Ico_zero_eq_range, nonconvexAgdU_zero] at hs
    have huK := hbound _ (nonconvexAgdU_mem (L := L) (g := g) hne hclosed hconv hz K)
    linarith
  have hsum_res : ∑ k ∈ Finset.range K,
      ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (k + 1))‖ ^ 2 ≤
      2 * (f z - M_lo) / L + 12 * D ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hsum_le (show 0 ≤ L / 2 by positivity)
    rw [mul_div_cancel_left₀ _ (show L / 2 ≠ 0 by positivity)] at hdiv
    have hid : ((f z - M_lo) + 6 * L * D ^ 2) / (L / 2) =
        2 * (f z - M_lo) / L + 12 * D ^ 2 := by
      field_simp [hL.ne']
      ring
    linarith
  have hne_rng : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr hK⟩
  obtain ⟨m, hm_mem, hm_min⟩ :=
    Finset.exists_min_image (Finset.range K)
      (fun j ↦ ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (j + 1))‖ ^ 2) hne_rng
  have hcard_le : (K : ℝ) *
      ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (m + 1))‖ ^ 2 ≤
      ∑ k ∈ Finset.range K,
        ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (k + 1))‖ ^ 2 := by
    have h1 := Finset.card_nsmul_le_sum (Finset.range K)
      (fun j ↦ ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (j + 1))‖ ^ 2)
      (‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (m + 1))‖ ^ 2)
      (fun j hj ↦ hm_min j hj)
    simpa only [Finset.card_range, nsmul_eq_mul] using h1
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hsq_le : ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z (m + 1))‖ ^ 2 ≤
      (2 * (f z - M_lo) / L + 12 * D ^ 2) / (K : ℝ) :=
    (le_div_iff₀' hK_pos).mpr (hcard_le.trans hsum_res)
  have hfz_sub : 0 ≤ f z - M_lo := sub_nonneg.mpr (hbound z hz)
  have hnum_nonneg : 0 ≤ 2 * (f z - M_lo) / L + 12 * D ^ 2 := by positivity
  have hsqrt_le := Real.le_sqrt_of_sq_le hsq_le
  rw [Real.sqrt_div hnum_nonneg] at hsqrt_le
  have hm_icc : m + 1 ∈ Finset.Icc 1 K := by
    rw [Finset.mem_range] at hm_mem
    rw [Finset.mem_Icc]
    exact ⟨by omega, hm_mem⟩
  exact ⟨m + 1, hm_icc, hsqrt_le⟩

/-- Corollary of `exists_norm_projGradResidual_nonconvexAgdY_le` over `0 ≤ k ≤ K` (`1 ≤ K`). -/
theorem exists_norm_projGradResidual_nonconvexAgdY_le_zero {L : ℝ} (hL : 0 < L) {f : H → ℝ}
    {g : H → H} (hf : TauCeti.HasLipschitzGrad L f g) {Y : Set H} (hne : Y.Nonempty)
    (hclosed : IsClosed Y) (hconv : Convex ℝ Y) {z : H} (hz : z ∈ Y) {M_lo D : ℝ}
    (hbound : ∀ y ∈ Y, M_lo ≤ f y) (hdiam : ∀ a ∈ Y, ∀ b ∈ Y, ‖a - b‖ ≤ D)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.range (K + 1),
      ‖projGradResidual Y (1 / (2 * L)) g (nonconvexAgdY Y L g z k)‖ ≤
        Real.sqrt (2 * (f z - M_lo) / L + 12 * D ^ 2) / Real.sqrt K := by
  obtain ⟨k, hk_icc, hk_le⟩ :=
    exists_norm_projGradResidual_nonconvexAgdY_le hL hf hne hclosed hconv hz hbound hdiam hK
  exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk_icc).2), hk_le⟩

end NonconvexAGD

/-! ### Fixed-point invariance on stationary sets -/

section FixedPointInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma metricProj_sub_smul_eq_self_of_neg_mem_normalCone {Y : Set H} (hne : Y.Nonempty)
    (hclosed : IsClosed Y) (hconv : Convex ℝ Y) {g : H → H} {z : H} (hz : z ∈ Y)
    (hstat : -g z ∈ Optimization.normalCone Y z) {α : ℝ} (hα : 0 ≤ α) :
    Optimization.metricProj Y (z - α • g z) = z := by
  symm
  rw [Optimization.eq_metricProj_iff hne hclosed hconv]
  refine ⟨hz, fun y hy ↦ ?_⟩
  rw [show (z - α • g z) - z = α • (-g z) by rw [smul_neg]; abel, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos hα ((Optimization.mem_normalCone_iff.mp hstat).2 y hy)

/-- Every variable-stepsize projected-gradient iterate stays fixed at a stationary point
`z ∈ Y` (`-g z ∈ Optimization.normalCone Y z`) whenever `∀ k, 0 ≤ α k`. -/
theorem varProjGradIter_eq_self_of_neg_mem_normalCone {Y : Set H} (hne : Y.Nonempty)
    (hclosed : IsClosed Y) (hconv : Convex ℝ Y) {α : ℕ → ℝ} (hα : ∀ k, 0 ≤ α k) {g : H → H}
    {z : H} (hz : z ∈ Y) (hstat : -g z ∈ Optimization.normalCone Y z) (k : ℕ) :
    varProjGradIter Y α g z k = z := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [varProjGradIter_succ, ih, varProjGradStep_def]
    exact metricProj_sub_smul_eq_self_of_neg_mem_normalCone hne hclosed hconv hz hstat (hα m)

/-- All three sequences `u_k`, `v_k`, `y_k` of Ghadimi–Lan constrained nonconvex AGD stay fixed at
a stationary point `z ∈ Y` (`-g z ∈ Optimization.normalCone Y z`) for `0 < L`. -/
theorem nonconvexAgd_eq_self_of_neg_mem_normalCone {L : ℝ} (hL : 0 < L) {Y : Set H}
    (hne : Y.Nonempty) (hclosed : IsClosed Y) (hconv : Convex ℝ Y) {g : H → H} {z : H}
    (hz : z ∈ Y) (hstat : -g z ∈ Optimization.normalCone Y z) (k : ℕ) :
    nonconvexAgdU Y L g z k = z ∧ nonconvexAgdV Y L g z k = z ∧
      nonconvexAgdY Y L g z k = z := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨ihu, ihv, _⟩
    have hy : nonconvexAgdY Y L g z (m + 1) = z := by
      rw [nonconvexAgdY_succ, ihu, ihv, ← add_smul, sub_add_cancel, one_smul]
    have hu : nonconvexAgdU Y L g z (m + 1) = z := by
      rw [nonconvexAgdU_succ, hy]
      exact metricProj_sub_smul_eq_self_of_neg_mem_normalCone hne hclosed hconv hz hstat
        (by positivity)
    have hv : nonconvexAgdV Y L g z (m + 1) = z := by
      rw [nonconvexAgdV_succ, ihv, hy]
      exact metricProj_sub_smul_eq_self_of_neg_mem_normalCone hne hclosed hconv hz hstat
        (by positivity)
    exact ⟨hu, hv, hy⟩

end FixedPointInvariance

/-! ### Nonconvex `ℝ` witnesses -/

section Witnesses

private lemma hasLipschitzGrad_sin : TauCeti.HasLipschitzGrad 1 Real.sin Real.cos := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hd : HasFDerivAt Real.sin ((1 : ℝ →L[ℝ] ℝ).smulRight (Real.cos x)) x :=
      (Real.hasDerivAt_sin x).hasFDerivAt
    refine hd.congr_fderiv ?_
    ext
    simp
  · simpa only [Real.norm_eq_abs, one_mul] using Real.abs_cos_sub_cos_le x y

private lemma not_convexOn_sin_Icc_two : ¬ ConvexOn ℝ (Set.Icc (-2 : ℝ) 2) Real.sin := by
  intro hconv
  have h0 : (0 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (-2 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hmid := hconv.2 h0 h2 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, mul_zero, zero_add, one_div] at hmid
  have h1_eq : (2 : ℝ)⁻¹ * 2 = 1 := by norm_num
  rw [h1_eq, Real.sin_zero, mul_zero, zero_add] at hmid
  have hsin1 : (1 / 2 : ℝ) < Real.sin 1 := by
    have hlt1 : Real.pi / 6 < 1 := by linarith [Real.pi_lt_four]
    have hlt2 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hmono := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], hlt1.le.trans hlt2.le⟩
      ⟨by linarith [Real.pi_pos], hlt2.le⟩ hlt1
    rwa [Real.sin_pi_div_six] at hmono
  have hsin2 : Real.sin 2 ≤ 1 := Real.sin_le_one 2
  linarith

/-- Positive sufficient-decrease witness on `Y = Set.Icc (-2 : ℝ) 2`: for `f = Real.sin`,
`f` is nonconvex on `Y` and `1`-smooth, and at `y = 0` with `α = 1`, `projGradResidual` has
norm `1` and `varProjGradStep` achieves strict sufficient decrease. -/
theorem exists_nonconvex_projGrad_decrease_witness :
    ∃ (f g : ℝ → ℝ),
      let Y : Set ℝ := Set.Icc (-2 : ℝ) 2
      TauCeti.HasLipschitzGrad 1 f g ∧
      ¬ ConvexOn ℝ Y f ∧
      (0 : ℝ) ∈ Y ∧
      ‖projGradResidual Y 1 g 0‖ = 1 ∧
      f (varProjGradStep Y 1 g 0) ≤ f 0 - (1 / 1 - 1 / 2) * ‖projGradResidual Y 1 g 0‖ ^ 2 ∧
      f (varProjGradStep Y 1 g 0) < f 0 := by
  refine ⟨Real.sin, Real.cos, hasLipschitzGrad_sin, not_convexOn_sin_Icc_two,
    ⟨by norm_num, by norm_num⟩, ?_⟩
  let Y : Set ℝ := Set.Icc (-2 : ℝ) 2
  have hm1 : (-1 : ℝ) ∈ Y := ⟨by norm_num, by norm_num⟩
  have hstep : varProjGradStep Y 1 Real.cos 0 = -1 := by
    rw [varProjGradStep_def, one_smul, Real.cos_zero, zero_sub,
      Optimization.metricProj_eq_self hm1]
  have hres : projGradResidual Y 1 Real.cos 0 = 1 := by
    rw [← sub_varProjGradStep_eq_projGradResidual, hstep]
    norm_num
  have hdec := apply_varProjGradStep_le hasLipschitzGrad_sin (Y := Y)
    ⟨0, ⟨by norm_num, by norm_num⟩⟩ isClosed_Icc (convex_Icc (-2 : ℝ) 2) (y := 0)
    ⟨by norm_num, by norm_num⟩ (α := 1) one_pos
  have hnorm : ‖projGradResidual Y 1 Real.cos 0‖ = 1 := by rw [hres, norm_one]
  have hlt : Real.sin (varProjGradStep Y 1 Real.cos 0) < Real.sin 0 := by
    rw [hnorm] at hdec
    linarith
  exact ⟨hnorm, hdec, hlt⟩

/-- Stationary non-global fixed-point witness on `Y = Set.Icc (-2 : ℝ) 2`: for `f = Real.sin`,
`z = 2` is a boundary stationary point with `g 2 ≠ 0` and `-g 2 ∈ Optimization.normalCone Y 2`
where both `varProjGradIter` and `nonconvexAgd` remain fixed for all `k`, even though `0 ∈ Y`
has strictly smaller objective value. -/
theorem exists_stationary_nonglobal_fixedPoint_witness :
    ∃ (f g : ℝ → ℝ) (z : ℝ),
      let Y : Set ℝ := Set.Icc (-2 : ℝ) 2
      TauCeti.HasLipschitzGrad 1 f g ∧
      ¬ ConvexOn ℝ Y f ∧
      z ∈ Y ∧
      g z ≠ 0 ∧
      -g z ∈ Optimization.normalCone Y z ∧
      (∀ (α : ℕ → ℝ), (∀ k, 0 ≤ α k) → ∀ k, varProjGradIter Y α g z k = z) ∧
      (∀ k, nonconvexAgdU Y 1 g z k = z ∧ nonconvexAgdV Y 1 g z k = z ∧
        nonconvexAgdY Y 1 g z k = z) ∧
      ∃ y ∈ Y, f y < f z := by
  let Y : Set ℝ := Set.Icc (-2 : ℝ) 2
  have hz : (2 : ℝ) ∈ Y := ⟨by norm_num, by norm_num⟩
  have hpi2 : Real.pi / 2 < 2 := by linarith [Real.pi_lt_four]
  have h2pi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hcos_neg : Real.cos 2 < 0 := by
    have hsin_pos : 0 < Real.sin (2 - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hcos_eq : Real.cos 2 = -Real.sin (2 - Real.pi / 2) := by
      rw [← Real.sin_pi_div_two_sub, show Real.pi / 2 - 2 = -(2 - Real.pi / 2) by ring,
        Real.sin_neg]
    linarith
  have hstat : -Real.cos 2 ∈ Optimization.normalCone Y 2 := by
    rw [Optimization.mem_normalCone_iff]
    refine ⟨hz, fun y hy ↦ ?_⟩
    rw [real_inner_eq_re_inner, RCLike.re_to_real]
    simp only [RCLike.inner_apply, conj_trivial]
    have hy2 : y - 2 ≤ 0 := sub_nonpos.mpr hy.2
    nlinarith
  have hsin2 : 0 < Real.sin 2 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) h2pi
  refine ⟨Real.sin, Real.cos, 2, hasLipschitzGrad_sin, not_convexOn_sin_Icc_two, hz,
    hcos_neg.ne, hstat,
    fun α hα k ↦ varProjGradIter_eq_self_of_neg_mem_normalCone ⟨2, hz⟩ isClosed_Icc
      (convex_Icc (-2 : ℝ) 2) hα hz hstat k,
    fun k ↦ nonconvexAgd_eq_self_of_neg_mem_normalCone one_pos ⟨2, hz⟩ isClosed_Icc
      (convex_Icc (-2 : ℝ) 2) hz hstat k,
    0, ⟨by norm_num, by norm_num⟩, by simpa only [Real.sin_zero] using hsin2⟩

end Witnesses

end Optimization.Bilevel

end
