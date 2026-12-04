/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SparseSphere.Basic

/-!
# Weighted $\ell_1 - \alpha \ell_2$ Regularizer and Proximal Operator: Foundations

Foundational definitions and algebraic properties of the weighted $\ell_1 - \alpha \ell_2$
difference-of-norms penalty `Optimization.l1SubL2`, its proximal objective
`Optimization.l1SubL2ProxObj`, its set-valued proximal map `Optimization.l1SubL2ProxSet`, and
Lou and Yan's three-regime closed-form proximal operator `Optimization.l1SubL2Prox` on
`EuclideanSpace ℝ ι` over a finite index type `ι`.

## Main declarations

- `Optimization.l1SubL2`, `Optimization.l1SubL2_def`, `Optimization.l1SubL2_zero`,
  `Optimization.l1SubL2_neg`, `Optimization.l1SubL2_smul_of_nonneg`, `Optimization.l1SubL2_single`,
  `Optimization.one_sub_mul_l1Norm_le_l1SubL2`, `Optimization.one_sub_mul_norm_le_l1SubL2`,
  `Optimization.l1SubL2_nonneg`, `Optimization.l1SubL2_eq_zero_iff_of_lt_one`,
  `Optimization.l1Norm_eq_norm_iff_l0Norm_le_one`, `Optimization.l1SubL2_one_eq_zero_iff`.
- `Optimization.l1SubL2ProxObj`, `Optimization.l1SubL2ProxObj_def`,
  `Optimization.l1SubL2ProxSet`, `Optimization.l1SubL2ProxSet_def`,
  `Optimization.mem_l1SubL2ProxSet_iff`.
- `Optimization.IsArgmaxAbsIdx`, `Optimization.argmaxAbsIdx`,
  `Optimization.abs_argmaxAbsIdx_eq_pi_norm`, `Optimization.l1SubL2ProxAt`,
  `Optimization.l1SubL2Prox`, `Optimization.l1SubL2Prox_of_beta_lt`,
  `Optimization.l1SubL2Prox_of_between`, `Optimization.l1SubL2Prox_of_le`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Optimization

section L1SubL2Penalty

variable {ι : Type*} [Fintype ι]

/-- The weighted $\ell_1 - \alpha \ell_2$ penalty functional
`y ↦ EuclideanSpace.l1Norm y - α * ‖y‖` on `EuclideanSpace ℝ ι`. -/
noncomputable def l1SubL2 (α : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  EuclideanSpace.l1Norm y - α * ‖y‖

/-- Definitional unfolding of `Optimization.l1SubL2`. -/
theorem l1SubL2_def (α : ℝ) (y : EuclideanSpace ℝ ι) :
    l1SubL2 α y = EuclideanSpace.l1Norm y - α * ‖y‖ := rfl

/-- Evaluation of `Optimization.l1SubL2` at the zero vector. -/
@[simp, grind =]
theorem l1SubL2_zero (α : ℝ) : l1SubL2 α (0 : EuclideanSpace ℝ ι) = 0 := by
  simp [l1SubL2_def]

/-- Even symmetry of `Optimization.l1SubL2` under negation. -/
@[simp, grind =]
theorem l1SubL2_neg (α : ℝ) (y : EuclideanSpace ℝ ι) : l1SubL2 α (-y) = l1SubL2 α y := by
  simp [l1SubL2_def]

/-- Evaluation of `Optimization.l1SubL2` at weight `α = 0`. -/
@[simp, grind =]
theorem l1SubL2_zero_weight (y : EuclideanSpace ℝ ι) :
    l1SubL2 0 y = EuclideanSpace.l1Norm y := by
  simp [l1SubL2_def]

/-- Positive homogeneity of `Optimization.l1SubL2` under nonnegative scalar multiplication. -/
theorem l1SubL2_smul_of_nonneg (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (y : EuclideanSpace ℝ ι) :
    l1SubL2 α (c • y) = c * l1SubL2 α y := by
  rw [l1SubL2_def, EuclideanSpace.l1Norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc,
    l1SubL2_def]
  ring

/-- Evaluation of `Optimization.l1SubL2` on a single-coordinate basis vector. -/
@[simp, grind =]
theorem l1SubL2_single [DecidableEq ι] (α : ℝ) (i : ι) (a : ℝ) :
    l1SubL2 α (EuclideanSpace.single i a) = (1 - α) * |a| := by
  rw [l1SubL2_def, EuclideanSpace.l1Norm_single, PiLp.norm_single, Real.norm_eq_abs]
  ring

/-- Upper bound `l1SubL2 α y ≤ EuclideanSpace.l1Norm y` when `0 ≤ α`. -/
theorem l1SubL2_le_l1Norm {α : ℝ} (hα : 0 ≤ α) (y : EuclideanSpace ℝ ι) :
    l1SubL2 α y ≤ EuclideanSpace.l1Norm y := by
  rw [l1SubL2_def]
  linarith [mul_nonneg hα (norm_nonneg y)]

/-- Linear $\ell_1$ lower bound `(1 - α) * EuclideanSpace.l1Norm y ≤ l1SubL2 α y` for `0 ≤ α`. -/
theorem one_sub_mul_l1Norm_le_l1SubL2 {α : ℝ} (hα : 0 ≤ α) (y : EuclideanSpace ℝ ι) :
    (1 - α) * EuclideanSpace.l1Norm y ≤ l1SubL2 α y := by
  rw [l1SubL2_def]
  have hle : α * ‖y‖ ≤ α * EuclideanSpace.l1Norm y :=
    mul_le_mul_of_nonneg_left (EuclideanSpace.norm_le_l1Norm y) hα
  linarith

/-- Euclidean $\ell_2$ lower bound `(1 - α) * ‖y‖ ≤ l1SubL2 α y` for all `α : ℝ`. -/
theorem one_sub_mul_norm_le_l1SubL2 (α : ℝ) (y : EuclideanSpace ℝ ι) :
    (1 - α) * ‖y‖ ≤ l1SubL2 α y := by
  rw [l1SubL2_def]
  linarith [EuclideanSpace.norm_le_l1Norm y]

/-- Unconditional nonnegativity of `Optimization.l1SubL2` for every weight `α ≤ 1`. -/
theorem l1SubL2_nonneg {α : ℝ} (hα : α ≤ 1) (y : EuclideanSpace ℝ ι) :
    0 ≤ l1SubL2 α y := by
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα
  exact (mul_nonneg h1 (norm_nonneg y)).trans (one_sub_mul_norm_le_l1SubL2 α y)

/-- Definiteness of `Optimization.l1SubL2` for weights `α < 1`: `l1SubL2 α y = 0 ↔ y = 0`. -/
theorem l1SubL2_eq_zero_iff_of_lt_one {α : ℝ} (hα : α < 1) (y : EuclideanSpace ℝ ι) :
    l1SubL2 α y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, l1SubL2_zero]⟩
  have hle := one_sub_mul_norm_le_l1SubL2 α y
  rw [h] at hle
  have hpos : 0 < 1 - α := sub_pos.mpr hα
  have hnorm : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg y))

/-- Exact equality `EuclideanSpace.l1Norm y = ‖y‖` holds if and only if `y` has at most one
nonzero coordinate (`EuclideanSpace.l0Norm y ≤ 1`). -/
theorem l1Norm_eq_norm_iff_l0Norm_le_one (y : EuclideanSpace ℝ ι) :
    EuclideanSpace.l1Norm y = ‖y‖ ↔ EuclideanSpace.l0Norm y ≤ 1 := by
  classical
  refine ⟨fun heq ↦ ?_, fun hl0 ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    set S : Finset ι := Finset.univ.filter (fun i : ι ↦ y i ≠ 0)
    have hcard : 1 < S.card := hgt
    obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp hcard
    have hyi : 0 < |y i| := abs_pos.mpr (Finset.mem_filter.mp hiS).2
    have hyj : 0 < |y j| := abs_pos.mpr (Finset.mem_filter.mp hjS).2
    have hsq : ‖y‖ ^ 2 < EuclideanSpace.l1Norm y ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.l1Norm_def, sq, Finset.sum_mul_sum]
      have hsplit : ∑ k : ι, ∑ l : ι, |y k| * |y l| =
          (∑ k : ι, |y k| ^ 2) +
            ∑ k : ι, ∑ l : ι, if k = l then (0 : ℝ) else |y k| * |y l| := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.add_sum_erase _ (fun l ↦ |y k| * |y l|) (Finset.mem_univ k), sq]
        congr 1
        rw [← Finset.add_sum_erase _ (fun l ↦ if k = l then (0 : ℝ) else |y k| * |y l|)
          (Finset.mem_univ k), ite_eq_left rfl, zero_add]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hl).symm]
      have hterm : 2 * (|y i| * |y j|) ≤
          ∑ k : ι, ∑ l : ι, if k = l then (0 : ℝ) else |y k| * |y l| := by
        have hij_in : (i, j) ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) :=
          Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩
        have hji_in : (j, i) ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset ι) :=
          Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩
        have hpair_ne : (i, j) ≠ (j, i) := fun h ↦ hij (Prod.ext_iff.mp h).1
        rw [← Finset.sum_product']
        have hle2 := Finset.add_le_sum (f := fun p : ι × ι ↦
            if p.1 = p.2 then (0 : ℝ) else |y p.1| * |y p.2|)
          (fun _ _ ↦ by split_ifs <;> positivity) hij_in hji_in hpair_ne
        simpa [hij, hij.symm, mul_comm, two_mul] using hle2
      have hsq_eq : ∑ k : ι, (y k) ^ 2 = ∑ k : ι, |y k| ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ (sq_abs (y k)).symm
      rw [hsplit, hsq_eq]
      linarith [mul_pos hyi hyj]
    rw [heq] at hsq
    exact lt_irrefl _ hsq
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hl0 with h0 | h1
    · obtain rfl := (EuclideanSpace.l0Norm_eq_zero_iff y).mp h0
      simp
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have hy_single : y = EuclideanSpace.single i (y i) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · have hj_not : j ∉ Finset.univ.filter (fun k : ι ↦ y k ≠ 0) := by
            rw [hi]; exact Finset.notMem_singleton.mpr hji
          have hyj0 : y j = 0 := by
            by_contra hyj
            exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hyj⟩)
          simp [hji, hyj0]
      rw [hy_single, EuclideanSpace.l1Norm_single, PiLp.norm_single, Real.norm_eq_abs]

/-- At unit weight `α = 1`, `l1SubL2 1 y = 0` holds if and only if `y` has at most one nonzero
coordinate (`EuclideanSpace.l0Norm y ≤ 1`). -/
theorem l1SubL2_one_eq_zero_iff (y : EuclideanSpace ℝ ι) :
    l1SubL2 1 y = 0 ↔ EuclideanSpace.l0Norm y ≤ 1 := by
  rw [l1SubL2_def, one_mul, sub_eq_zero, l1Norm_eq_norm_iff_l0Norm_le_one]

end L1SubL2Penalty

section ProxDefinitions

/-- Predicate stating that coordinate `i : ι` attains the maximum magnitude of `x`. -/
def IsArgmaxAbsIdx {ι : Type*} (x : EuclideanSpace ℝ ι) (i : ι) : Prop :=
  ∀ j : ι, |x j| ≤ |x i|

/-- Definitional unfolding of `Optimization.IsArgmaxAbsIdx`. -/
theorem isArgmaxAbsIdx_def {ι : Type*} (x : EuclideanSpace ℝ ι) (i : ι) :
    IsArgmaxAbsIdx x i = (∀ j : ι, |x j| ≤ |x i|) := rfl

variable {ι : Type*} [Fintype ι]

/-- The proximal objective `y ↦ l1SubL2 α y + ‖x - y‖ ^ 2 / (2 * β)` associated with the
weighted $\ell_1 - \alpha \ell_2$ penalty at center `x : EuclideanSpace ℝ ι`. -/
noncomputable def l1SubL2ProxObj (x : EuclideanSpace ℝ ι) (α β : ℝ)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  l1SubL2 α y + ‖x - y‖ ^ 2 / (2 * β)

/-- Definitional unfolding of `Optimization.l1SubL2ProxObj`. -/
theorem l1SubL2ProxObj_def (x : EuclideanSpace ℝ ι) (α β : ℝ) (y : EuclideanSpace ℝ ι) :
    l1SubL2ProxObj x α β y = l1SubL2 α y + ‖x - y‖ ^ 2 / (2 * β) := rfl

/-- Evaluation of `Optimization.l1SubL2ProxObj` at `y = 0`. -/
@[simp, grind =]
theorem l1SubL2ProxObj_zero (x : EuclideanSpace ℝ ι) (α β : ℝ) :
    l1SubL2ProxObj x α β 0 = ‖x‖ ^ 2 / (2 * β) := by
  simp [l1SubL2ProxObj_def]

/-- The set of global minimizers of `Optimization.l1SubL2ProxObj x α β` over
`EuclideanSpace ℝ ι`. -/
def l1SubL2ProxSet (x : EuclideanSpace ℝ ι) (α β : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {y | IsMinOn (l1SubL2ProxObj x α β) Set.univ y}

/-- Definitional unfolding of `Optimization.l1SubL2ProxSet`. -/
theorem l1SubL2ProxSet_def (x : EuclideanSpace ℝ ι) (α β : ℝ) :
    l1SubL2ProxSet x α β = {y | IsMinOn (l1SubL2ProxObj x α β) Set.univ y} := rfl

/-- Membership characterization for `Optimization.l1SubL2ProxSet`. -/
@[simp, grind =]
theorem mem_l1SubL2ProxSet_iff {x : EuclideanSpace ℝ ι} {α β : ℝ} {y : EuclideanSpace ℝ ι} :
    y ∈ l1SubL2ProxSet x α β ↔ IsMinOn (l1SubL2ProxObj x α β) Set.univ y := Iff.rfl

/-- Equivalence between `Optimization.IsArgmaxAbsIdx x i` and attaining `‖WithLp.ofLp x‖`. -/
theorem isArgmaxAbsIdx_iff_abs_eq_pi_norm {x : EuclideanSpace ℝ ι} {i : ι} :
    IsArgmaxAbsIdx x i ↔ |x i| = ‖WithLp.ofLp x‖ := by
  have hne : Nonempty ι := ⟨i⟩
  refine ⟨fun h ↦ le_antisymm (EuclideanSpace.abs_apply_le_pi_norm x i) ?_, fun heq j ↦ ?_⟩
  · obtain ⟨j, hj⟩ := EuclideanSpace.exists_abs_eq_pi_norm x
    exact hj ▸ h j
  · exact heq ▸ EuclideanSpace.abs_apply_le_pi_norm x j

/-- Canonical choice of an index attaining `max_j |x j|` on a nonempty finite index type `ι`. -/
noncomputable def argmaxAbsIdx [Nonempty ι] (x : EuclideanSpace ℝ ι) : ι :=
  Classical.choose (EuclideanSpace.exists_abs_eq_pi_norm x)

/-- Definitional unfolding of `Optimization.argmaxAbsIdx`. -/
theorem argmaxAbsIdx_def [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    argmaxAbsIdx x = Classical.choose (EuclideanSpace.exists_abs_eq_pi_norm x) := rfl

/-- The canonical index `Optimization.argmaxAbsIdx x` attains the $\ell_\infty$ norm of `x`. -/
@[simp, grind =]
theorem abs_argmaxAbsIdx_eq_pi_norm [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    |x (argmaxAbsIdx x)| = ‖WithLp.ofLp x‖ :=
  Classical.choose_spec (EuclideanSpace.exists_abs_eq_pi_norm x)

/-- `Optimization.argmaxAbsIdx x` satisfies `Optimization.IsArgmaxAbsIdx`. -/
theorem isArgmaxAbsIdx_argmaxAbsIdx [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    IsArgmaxAbsIdx x (argmaxAbsIdx x) :=
  isArgmaxAbsIdx_iff_abs_eq_pi_norm.mpr (abs_argmaxAbsIdx_eq_pi_norm x)

/-- Parameterized closed-form $\ell_1 - \alpha \ell_2$ proximal point using coordinate index `i` in
the intermediate threshold band `(1 - α) * β < ‖WithLp.ofLp x‖ ≤ β`. -/
noncomputable def l1SubL2ProxAt [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (α β : ℝ) (i : ι) : EuclideanSpace ℝ ι :=
  if β < ‖WithLp.ofLp x‖ then
    let ξ := EuclideanSpace.softThreshold β x
    ((‖ξ‖ + α * β) / ‖ξ‖) • ξ
  else if (1 - α) * β < ‖WithLp.ofLp x‖ then
    ((|x i| + (α - 1) * β) * Real.sign (x i)) • EuclideanSpace.single i (1 : ℝ)
  else
    0

/-- Definitional unfolding of `Optimization.l1SubL2ProxAt`. -/
theorem l1SubL2ProxAt_def [DecidableEq ι] (x : EuclideanSpace ℝ ι) (α β : ℝ) (i : ι) :
    l1SubL2ProxAt x α β i =
      if β < ‖WithLp.ofLp x‖ then
        let ξ := EuclideanSpace.softThreshold β x
        ((‖ξ‖ + α * β) / ‖ξ‖) • ξ
      else if (1 - α) * β < ‖WithLp.ofLp x‖ then
        ((|x i| + (α - 1) * β) * Real.sign (x i)) • EuclideanSpace.single i (1 : ℝ)
      else
        0 := rfl

/-- Branch 1 simplification of `Optimization.l1SubL2ProxAt` when `β < ‖WithLp.ofLp x‖`. -/
theorem l1SubL2ProxAt_of_beta_lt [DecidableEq ι] {x : EuclideanSpace ℝ ι} {α β : ℝ} (i : ι)
    (h : β < ‖WithLp.ofLp x‖) :
    l1SubL2ProxAt x α β i =
      ((‖EuclideanSpace.softThreshold β x‖ + α * β) / ‖EuclideanSpace.softThreshold β x‖) •
        EuclideanSpace.softThreshold β x := by
  rw [l1SubL2ProxAt_def, ite_eq_left h]

/-- Branch 2 simplification of `Optimization.l1SubL2ProxAt` when
`(1 - α) * β < ‖WithLp.ofLp x‖ ≤ β`. -/
theorem l1SubL2ProxAt_of_between [DecidableEq ι] {x : EuclideanSpace ℝ ι} {α β : ℝ} (i : ι)
    (h1 : (1 - α) * β < ‖WithLp.ofLp x‖) (h2 : ‖WithLp.ofLp x‖ ≤ β) :
    l1SubL2ProxAt x α β i =
      ((|x i| + (α - 1) * β) * Real.sign (x i)) • EuclideanSpace.single i (1 : ℝ) := by
  rw [l1SubL2ProxAt_def, ite_eq_right (not_lt.mpr h2), ite_eq_left h1]

/-- Branch 3 simplification of `Optimization.l1SubL2ProxAt` when
`‖WithLp.ofLp x‖ ≤ (1 - α) * β` and `0 ≤ α * β`. -/
theorem l1SubL2ProxAt_of_le [DecidableEq ι] {x : EuclideanSpace ℝ ι} {α β : ℝ} (i : ι)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ‖WithLp.ofLp x‖ ≤ (1 - α) * β) :
    l1SubL2ProxAt x α β i = 0 := by
  have hle_beta : ‖WithLp.ofLp x‖ ≤ β := by
    have : (1 - α) * β ≤ β := by nlinarith [mul_nonneg hα hβ]
    exact h.trans this
  rw [l1SubL2ProxAt_def, ite_eq_right (not_lt.mpr hle_beta), ite_eq_right (not_lt.mpr h)]

/-- Canonical closed-form $\ell_1 - \alpha \ell_2$ proximal point of Lou and Yan on
`EuclideanSpace ℝ ι`. -/
noncomputable def l1SubL2Prox [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) (α β : ℝ) : EuclideanSpace ℝ ι := by
  classical
  exact if h : Nonempty ι then l1SubL2ProxAt x α β (@argmaxAbsIdx ι _ h x) else 0

/-- Identification of `Optimization.l1SubL2Prox` with `Optimization.l1SubL2ProxAt` at
`argmaxAbsIdx x` whenever `ι` is nonempty. -/
theorem l1SubL2Prox_eq_l1SubL2ProxAt [DecidableEq ι] [Nonempty ι]
    (x : EuclideanSpace ℝ ι) (α β : ℝ) :
    l1SubL2Prox x α β = l1SubL2ProxAt x α β (argmaxAbsIdx x) := by
  classical
  rw [l1SubL2Prox, dite_eq_left ‹Nonempty ι›]

/-- Branch 1 evaluation of `Optimization.l1SubL2Prox` when `β < ‖WithLp.ofLp x‖`. -/
theorem l1SubL2Prox_of_beta_lt [DecidableEq ι] {x : EuclideanSpace ℝ ι} {α β : ℝ}
    (hβ : 0 ≤ β) (h : β < ‖WithLp.ofLp x‖) :
    l1SubL2Prox x α β =
      ((‖EuclideanSpace.softThreshold β x‖ + α * β) / ‖EuclideanSpace.softThreshold β x‖) •
        EuclideanSpace.softThreshold β x := by
  have hpos : 0 < ‖WithLp.ofLp x‖ := lt_of_le_of_lt hβ h
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hx0 : WithLp.ofLp x = 0 := Subsingleton.elim _ _
    rw [hx0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [l1SubL2Prox_eq_l1SubL2ProxAt, l1SubL2ProxAt_of_beta_lt _ h]

/-- Branch 2 evaluation of `Optimization.l1SubL2Prox` when
`(1 - α) * β < ‖WithLp.ofLp x‖ ≤ β`. -/
theorem l1SubL2Prox_of_between [DecidableEq ι] {x : EuclideanSpace ℝ ι} {α β : ℝ}
    (hα : α ≤ 1) (hβ : 0 ≤ β)
    (h1 : (1 - α) * β < ‖WithLp.ofLp x‖) (h2 : ‖WithLp.ofLp x‖ ≤ β) :
    ∃ i : ι, IsArgmaxAbsIdx x i ∧
      l1SubL2Prox x α β =
        ((|x i| + (α - 1) * β) * Real.sign (x i)) • EuclideanSpace.single i (1 : ℝ) := by
  have hnonneg : 0 ≤ (1 - α) * β := mul_nonneg (sub_nonneg.mpr hα) hβ
  have hpos : 0 < ‖WithLp.ofLp x‖ := lt_of_le_of_lt hnonneg h1
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hx0 : WithLp.ofLp x = 0 := Subsingleton.elim _ _
    rw [hx0, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨argmaxAbsIdx x, isArgmaxAbsIdx_argmaxAbsIdx x, ?_⟩
  rw [l1SubL2Prox_eq_l1SubL2ProxAt, l1SubL2ProxAt_of_between _ h1 h2]

/-- Branch 3 evaluation of `Optimization.l1SubL2Prox` when `‖WithLp.ofLp x‖ ≤ (1 - α) * β`. -/
@[simp]
theorem l1SubL2Prox_of_le [DecidableEq ι] {x : EuclideanSpace ℝ ι} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : ‖WithLp.ofLp x‖ ≤ (1 - α) * β) :
    l1SubL2Prox x α β = 0 := by
  classical
  by_cases hne : Nonempty ι
  · rw [l1SubL2Prox_eq_l1SubL2ProxAt, l1SubL2ProxAt_of_le _ hα hβ h]
  · rw [l1SubL2Prox, dite_eq_right hne]

end ProxDefinitions

end Optimization
