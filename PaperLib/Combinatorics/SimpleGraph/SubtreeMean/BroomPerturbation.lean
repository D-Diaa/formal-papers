module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeMean.LeafReattachment

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbation and Convexity Inequalities for Rooted Brooms

This module establishes the algebraic convexity inequalities, affine branch-to-root propagation
formulas, path-contraction identities, and branch-attachment evaluations used in the proof of the
Cambie--Wagner--Wang rooted broom upper bound.

## Main declarations

- `SimpleGraph.two_branch_alg_root`, `SimpleGraph.two_point_convex_step`,
  `SimpleGraph.ratio_convex_step`
- `SimpleGraph.broomCountVal`, `SimpleGraph.broomTotVal`, `SimpleGraph.alg_two_paths`,
  `SimpleGraph.alg_broom_leaf`, `SimpleGraph.alg_two_brooms_choice`, `SimpleGraph.alg_two_brooms`,
  `SimpleGraph.alg_broom_path`
- `SimpleGraph.IsTree.affine_branch_to_root`, `SimpleGraph.IsTree.path_to_branch_values`,
  `SimpleGraph.IsTree.finish_two_candidates`, `SimpleGraph.IsTree.lift_and_eval_broom_reattach`
-/

@[expose] public section

namespace SimpleGraph

section BroomPerturbation

private noncomputable def branchContrib {W : Type*} (G : SimpleGraph W) (r : W) : ℝ :=
  (G.rootedSubtreeTotalOrder r : ℝ) / (1 + (G.rootedSubtreeCount r : ℝ))

private theorem singleton_branch_values {W : Type*} [Finite W] {G : SimpleGraph W}
    (hG : G.IsTree) {r₀ v₀ : W} (hsec : hG.sector r₀ v₀ = {v₀}) :
    (hG.branchGraph r₀ v₀).rootedSubtreeCount ⟨v₀, hG.self_mem_sector r₀ v₀⟩ = 1 ∧
    (hG.branchGraph r₀ v₀).rootedSubtreeTotalOrder ⟨v₀, hG.self_mem_sector r₀ v₀⟩ = 1 := by
  let B := hG.branchGraph r₀ v₀; let hB := hG.isTree_branchGraph r₀ v₀
  let rv : hG.sector r₀ v₀ := ⟨v₀, hG.self_mem_sector r₀ v₀⟩
  have hsub : Subsingleton (hG.sector r₀ v₀) := by rw [hsec]; infer_instance
  have hC0 : (Set.toFinite (hB.children rv rv)).toFinset = ∅ := by
    ext b; simp only [Finset.notMem_empty, iff_false, Set.Finite.mem_toFinset]
    exact fun hb ↦ hb.ne_root (Subsingleton.elim b _)
  have hcnt : B.rootedSubtreeCount rv = 1 := by
    rw [hB.rootedSubtreeCount_eq_prod_children rv, hC0, Finset.prod_empty]
  refine ⟨hcnt, ?_⟩
  have hE := hB.localMeanSubtreeExcess_eq_sum_children rv
  rw [hC0, Finset.sum_empty, localMeanSubtreeExcess_def, localMeanSubtreeOrder_def, hcnt] at hE
  have htotR : (B.rootedSubtreeTotalOrder rv : ℝ) = 1 := by norm_num at hE; linarith
  exact_mod_cast htotR

/-- Merging two nontrivial root branches in at least one of the two orientations strictly increases
the root local mean subtree order. -/
theorem two_branch_alg_root {N₁ N₂ Tot₁ Tot₂ S : ℝ}
    (hN₁ : 2 ≤ N₁) (hN₂ : 1 ≤ N₂) (hTot₁ : 0 < Tot₁) (hTot₂ : 0 < Tot₂) :
    let μ := 1 + S + Tot₁ / (1 + N₁) + Tot₂ / (1 + N₂)
    let μ' := 1 + S + (Tot₁ * (1 + N₂) + N₁ * Tot₂) / (1 + N₁ * (1 + N₂))
    let μ'' := 1 + S + (Tot₂ * (1 + N₁) + N₂ * Tot₁) / (1 + N₂ * (1 + N₁))
    μ < μ' ∨ μ < μ'' := by
  intro μ μ' μ''
  have h1N₁ : 0 < 1 + N₁ := by linarith
  have h1N₂ : 0 < 1 + N₂ := by linarith
  have h1N' : 0 < 1 + N₁ * (1 + N₂) := by nlinarith
  have h1N'' : 0 < 1 + N₂ * (1 + N₁) := by nlinarith
  have hdiff₁ : μ' - μ =
      (Tot₁ * N₂ * (1 + N₂) - Tot₂ * (1 + N₁)) /
        ((1 + N₁) * (1 + N₂) * (1 + N₁ * (1 + N₂))) := by
    dsimp [μ', μ]; field_simp [h1N₁.ne', h1N₂.ne', h1N'.ne']; ring
  have hdiff₂ : μ'' - μ =
      (Tot₂ * N₁ * (1 + N₁) - Tot₁ * (1 + N₂)) /
        ((1 + N₁) * (1 + N₂) * (1 + N₂ * (1 + N₁))) := by
    dsimp [μ'', μ]; field_simp [h1N₁.ne', h1N₂.ne', h1N''.ne']; ring
  have hcomb : N₁ * (Tot₁ * N₂ * (1 + N₂) - Tot₂ * (1 + N₁)) +
      N₂ * (Tot₂ * N₁ * (1 + N₁) - Tot₁ * (1 + N₂)) =
      Tot₁ * N₂ * (N₁ - 1) * (1 + N₂) + Tot₂ * N₁ * (N₂ - 1) * (1 + N₁) := by ring
  have hcomb_pos :
      0 < Tot₁ * N₂ * (N₁ - 1) * (1 + N₂) + Tot₂ * N₁ * (N₂ - 1) * (1 + N₁) := by
    have ht1 : 0 < Tot₁ * N₂ * (N₁ - 1) * (1 + N₂) :=
      mul_pos (mul_pos (mul_pos hTot₁ (by linarith)) (by linarith)) h1N₂
    have ht2 : 0 ≤ Tot₂ * N₁ * (N₂ - 1) * (1 + N₁) :=
      mul_nonneg (mul_nonneg (mul_nonneg hTot₂.le (by linarith)) (by linarith)) (by linarith)
    linarith
  by_contra hno; push Not at hno
  have hle₁ : Tot₁ * N₂ * (1 + N₂) - Tot₂ * (1 + N₁) ≤ 0 := by
    have hden : 0 < (1 + N₁) * (1 + N₂) * (1 + N₁ * (1 + N₂)) :=
      mul_pos (mul_pos h1N₁ h1N₂) h1N'
    have hdiv : (Tot₁ * N₂ * (1 + N₂) - Tot₂ * (1 + N₁)) /
        ((1 + N₁) * (1 + N₂) * (1 + N₁ * (1 + N₂))) ≤ 0 := by linarith [hno.1]
    rwa [div_le_iff₀ hden, zero_mul] at hdiv
  have hle₂ : Tot₂ * N₁ * (1 + N₁) - Tot₁ * (1 + N₂) ≤ 0 := by
    have hden : 0 < (1 + N₁) * (1 + N₂) * (1 + N₂ * (1 + N₁)) :=
      mul_pos (mul_pos h1N₁ h1N₂) h1N''
    have hdiv : (Tot₂ * N₁ * (1 + N₁) - Tot₁ * (1 + N₂)) /
        ((1 + N₁) * (1 + N₂) * (1 + N₂ * (1 + N₁))) ≤ 0 := by linarith [hno.2]
    rwa [div_le_iff₀ hden, zero_mul] at hdiv
  nlinarith

/-- Two-point slope comparison for an affine functional `α + β * N + γ * Tot` (`γ > 0`). -/
theorem two_point_convex_step {α β γ N Tot N₁ Tot₁ N₂ Tot₂ : ℝ}
    (hγ : 0 < γ) (hN₁ : N₁ < N) (hN₂ : N < N₂)
    (hslope : (Tot - Tot₁) / (N - N₁) ≤ (Tot₂ - Tot) / (N₂ - N)) :
    α + β * N + γ * Tot < α + β * N₁ + γ * Tot₁ ∨
    α + β * N + γ * Tot < α + β * N₂ + γ * Tot₂ ∨
    (α + β * N + γ * Tot = α + β * N₁ + γ * Tot₁ ∧ N₁ < N) := by
  let s₁ := (Tot - Tot₁) / (N - N₁)
  let s₂ := (Tot₂ - Tot) / (N₂ - N)
  have hd₁ : (α + β * N₁ + γ * Tot₁) - (α + β * N + γ * Tot) = -(N - N₁) * (β + γ * s₁) := by
    dsimp [s₁]; field_simp [show N - N₁ ≠ 0 by linarith]; ring
  have hd₂ : (α + β * N₂ + γ * Tot₂) - (α + β * N + γ * Tot) = (N₂ - N) * (β + γ * s₂) := by
    dsimp [s₂]; field_simp [show N₂ - N ≠ 0 by linarith]; ring
  rcases lt_trichotomy (β + γ * s₁) 0 with hlt | heq | hgt
  · left
    have hpos : 0 < -(N - N₁) * (β + γ * s₁) := mul_pos_of_neg_of_neg (by linarith) hlt
    linarith
  · right; right
    refine ⟨?_, hN₁⟩
    have : (α + β * N₁ + γ * Tot₁) - (α + β * N + γ * Tot) = 0 := by rw [hd₁, heq, mul_zero]
    linarith
  · right; left
    have hs₂ : 0 < β + γ * s₂ := by nlinarith [show s₁ ≤ s₂ from hslope]
    have hpos : 0 < (N₂ - N) * (β + γ * s₂) := mul_pos (by linarith) hs₂
    linarith

/-- Two-point slope comparison for a fractional-linear functional
`(b₀ + b₁ * x + b₂ * y) / (a₀ + a₁ * x)` (`a₀ ≥ 0`, `a₁ > 0`, `b₂ > 0`). -/
theorem ratio_convex_step {a₀ a₁ b₀ b₁ b₂ N Tot N₁ Tot₁ N₂ Tot₂ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 < a₁) (hb₂ : 0 < b₂)
    (hN : 0 < N) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (hN₁_lt : N₁ < N) (hN₂_gt : N < N₂)
    (hslope : (Tot - Tot₁) / (N - N₁) ≤ (Tot₂ - Tot) / (N₂ - N)) :
    let Φ := fun x y : ℝ ↦ (b₀ + b₁ * x + b₂ * y) / (a₀ + a₁ * x)
    Φ N Tot < Φ N₁ Tot₁ ∨ Φ N Tot < Φ N₂ Tot₂ ∨
      (Φ N Tot = Φ N₁ Tot₁ ∧ a₀ + a₁ * N₁ < a₀ + a₁ * N) := by
  intro Φ
  let M := Φ N Tot
  have hden : 0 < a₀ + a₁ * N := by nlinarith
  have hden₁ : 0 < a₀ + a₁ * N₁ := by nlinarith
  have hden₂ : 0 < a₀ + a₁ * N₂ := by nlinarith
  have hzero : (b₀ - M * a₀) + (b₁ - M * a₁) * N + b₂ * Tot = 0 := by
    have hM : b₀ + b₁ * N + b₂ * Tot = M * (a₀ + a₁ * N) := (div_eq_iff hden.ne').mp rfl
    linarith
  rcases two_point_convex_step (α := b₀ - M * a₀) (β := b₁ - M * a₁) hb₂ hN₁_lt hN₂_gt hslope with
    h1 | h2 | ⟨heq, _⟩
  · left
    have hpos : 0 < (b₀ + b₁ * N₁ + b₂ * Tot₁) - M * (a₀ + a₁ * N₁) := by linarith
    change M < (b₀ + b₁ * N₁ + b₂ * Tot₁) / (a₀ + a₁ * N₁)
    rw [lt_div_iff₀ hden₁]; linarith
  · right; left
    have hpos : 0 < (b₀ + b₁ * N₂ + b₂ * Tot₂) - M * (a₀ + a₁ * N₂) := by linarith
    change M < (b₀ + b₁ * N₂ + b₂ * Tot₂) / (a₀ + a₁ * N₂)
    rw [lt_div_iff₀ hden₂]; linarith
  · right; right
    refine ⟨?_, by nlinarith⟩
    have heq' : b₀ + b₁ * N₁ + b₂ * Tot₁ = M * (a₀ + a₁ * N₁) := by linarith
    change M = (b₀ + b₁ * N₁ + b₂ * Tot₁) / (a₀ + a₁ * N₁)
    rw [eq_div_iff hden₁.ne']; exact heq'.symm

/-- Closed-form rooted subtree count formula `k + 2 ^ s` for `broomGraph k s`. -/
noncomputable def broomCountVal (k s : ℕ) : ℝ :=
  (k : ℝ) + (2 : ℝ) ^ s

/-- Definitional expansion of `SimpleGraph.broomCountVal`. -/
theorem broomCountVal_def (k s : ℕ) :
    broomCountVal k s = (k : ℝ) + (2 : ℝ) ^ s := rfl

/-- Closed-form rooted subtree total-order formula for `broomGraph k s`. -/
noncomputable def broomTotVal (k s : ℕ) : ℝ :=
  (k : ℝ) * (2 : ℝ) ^ s + (k : ℝ) * ((k : ℝ) + 1) / 2 + ((s : ℝ) + 2) * (2 : ℝ) ^ s / 2

/-- Definitional expansion of `SimpleGraph.broomTotVal`. -/
theorem broomTotVal_def (k s : ℕ) :
    broomTotVal k s =
      (k : ℝ) * (2 : ℝ) ^ s + (k : ℝ) * ((k : ℝ) + 1) / 2 +
        ((s : ℝ) + 2) * (2 : ℝ) ^ s / 2 := rfl

private theorem broomTotVal_div_one_add_zero (m : ℕ) :
    broomTotVal m 0 / (1 + broomCountVal m 0) = ((m : ℝ) + 1) / 2 := by
  dsimp [broomTotVal, broomCountVal]; simp only [pow_zero, Nat.cast_zero, zero_add]
  have hne : (1 : ℝ) + ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]; ring

/-- Slope inequality for the two-path leaf-shift perturbation (`(m₁, m₂)` toward `(m₁ + 1, m₂ - 1)`
and `(m₁ - 1, m₂, 0)`). -/
theorem alg_two_paths (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : m₂ ≤ m₁) {P₃ S₃ : ℝ}
    (hP₃ : 0 < P₃) :
    let N := P₃ * (1 + broomCountVal m₁ 0) * (1 + broomCountVal m₂ 0)
    let Tot := N * (1 + S₃ + broomTotVal m₁ 0 / (1 + broomCountVal m₁ 0) +
      broomTotVal m₂ 0 / (1 + broomCountVal m₂ 0))
    let N₁ := P₃ * (1 + broomCountVal (m₁ + 1) 0) *
      (if m₂ = 0 then 1 else 1 + broomCountVal (m₂ - 1) 0)
    let Tot₁ := N₁ * (1 + S₃ + broomTotVal (m₁ + 1) 0 / (1 + broomCountVal (m₁ + 1) 0) +
      if m₂ = 0 then 0 else broomTotVal (m₂ - 1) 0 / (1 + broomCountVal (m₂ - 1) 0))
    let N₂ := P₃ * 2 * (1 + broomCountVal (m₁ - 1) 0) * (1 + broomCountVal m₂ 0)
    let Tot₂ := N₂ * (1 + S₃ + 1 / 2 + broomTotVal (m₁ - 1) 0 / (1 + broomCountVal (m₁ - 1) 0) +
      broomTotVal m₂ 0 / (1 + broomCountVal m₂ 0))
    0 < N₁ ∧ N₁ < N ∧ N < N₂ ∧ (Tot - Tot₁) / (N - N₁) ≤ (Tot₂ - Tot) / (N₂ - N) := by
  intro N Tot N₁ Tot₁ N₂ Tot₂
  have hm₁R : (1 : ℝ) ≤ (m₁ : ℝ) := Nat.one_le_cast.mpr hm₁
  have hm₂R : (m₂ : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr hm₂
  have hm₁_sub : ((m₁ - 1 : ℕ) : ℝ) = (m₁ : ℝ) - 1 := by rw [Nat.cast_sub hm₁]; norm_num
  let C : ℝ := 2 + S₃ + ((m₁ : ℝ) + (m₂ : ℝ)) / 2
  have hN_eq : N = P₃ * ((m₁ : ℝ) + 2) * ((m₂ : ℝ) + 2) := by
    dsimp [N, broomCountVal]; simp only [pow_zero]; ring
  have hTot_eq : Tot = C * N := by
    dsimp [Tot]; rw [broomTotVal_div_one_add_zero, broomTotVal_div_one_add_zero]; dsimp [C]; ring
  have hN₁_eq : N₁ = P₃ * ((m₁ : ℝ) + 3) * ((m₂ : ℝ) + 1) := by
    dsimp [N₁, broomCountVal]; simp only [pow_zero]
    split_ifs with h0
    · subst h0; push_cast; ring
    · have hm₂1 : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.mpr h0
      rw [Nat.cast_sub hm₂1]; push_cast; ring
  have hTot₁_eq : Tot₁ = C * N₁ := by
    dsimp [Tot₁]; rw [broomTotVal_div_one_add_zero]
    split_ifs with h0
    · subst h0; push_cast; dsimp [C]; ring
    · have hm₂1 : 1 ≤ m₂ := Nat.one_le_iff_ne_zero.mpr h0
      rw [broomTotVal_div_one_add_zero, Nat.cast_sub hm₂1]; push_cast; dsimp [C]; ring
  have hN₂_eq : N₂ = P₃ * 2 * ((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 2) := by
    dsimp [N₂, broomCountVal]; simp only [pow_zero]; rw [hm₁_sub]; ring
  have hTot₂_eq : Tot₂ = C * N₂ := by
    dsimp [Tot₂]; rw [broomTotVal_div_one_add_zero, broomTotVal_div_one_add_zero]
    rw [hm₁_sub]; dsimp [C]; ring
  have hN₁_pos : 0 < N₁ := by rw [hN₁_eq]; positivity
  have hN₁_lt : N₁ < N := by
    rw [hN₁_eq, hN_eq, ← sub_pos]
    have : P₃ * ((m₁ : ℝ) + 2) * ((m₂ : ℝ) + 2) - P₃ * ((m₁ : ℝ) + 3) * ((m₂ : ℝ) + 1) =
        P₃ * ((m₁ : ℝ) - (m₂ : ℝ) + 1) := by ring
    rw [this]; exact mul_pos hP₃ (by linarith)
  have hN₂_gt : N < N₂ := by
    rw [hN₂_eq, hN_eq, ← sub_pos]
    have : P₃ * 2 * ((m₁ : ℝ) + 1) * ((m₂ : ℝ) + 2) - P₃ * ((m₁ : ℝ) + 2) * ((m₂ : ℝ) + 2) =
        P₃ * (m₁ : ℝ) * ((m₂ : ℝ) + 2) := by ring
    rw [this]; positivity
  refine ⟨hN₁_pos, hN₁_lt, hN₂_gt, ?_⟩
  rw [hTot_eq, hTot₁_eq, hTot₂_eq, ← mul_sub, ← mul_sub,
    mul_div_cancel_right₀ C (sub_ne_zero.mpr hN₁_lt.ne'),
    mul_div_cancel_right₀ C (sub_ne_zero.mpr hN₂_gt.ne')]

/-- Slope inequality for the broom-plus-leaf perturbation (`(a₁, b₁)` with a sibling leaf toward
`(a₁, b₁ + 1)` and `(a₁, b₁ - 1)` with two sibling leaves). -/
theorem alg_broom_leaf (a₁ b₁ : ℕ) (hb₁ : 2 ≤ b₁) {P₃ S₃ : ℝ} (hP₃ : 0 < P₃) :
    let N := P₃ * 2 * (1 + broomCountVal a₁ b₁)
    let Tot := N * (1 + S₃ + 1 / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁))
    let N₁ := P₃ * (1 + broomCountVal a₁ (b₁ + 1))
    let Tot₁ := N₁ * (1 + S₃ + broomTotVal a₁ (b₁ + 1) / (1 + broomCountVal a₁ (b₁ + 1)))
    let N₂ := P₃ * 2 * 2 * (1 + broomCountVal a₁ (b₁ - 1))
    let Tot₂ := N₂ * (1 + S₃ + 1 / 2 + 1 / 2 +
      broomTotVal a₁ (b₁ - 1) / (1 + broomCountVal a₁ (b₁ - 1)))
    0 < N₁ ∧ N₁ < N ∧ N < N₂ ∧ (Tot - Tot₁) / (N - N₁) ≤ (Tot₂ - Tot) / (N₂ - N) := by
  intro N Tot N₁ Tot₁ N₂ Tot₂
  let X : ℝ := (2 : ℝ) ^ (b₁ - 1)
  have hpow0 : (2 : ℝ) ^ b₁ = 2 * X := by
    conv_lhs => rw [show b₁ = (b₁ - 1) + 1 by omega, pow_succ]
    dsimp [X]; ring
  have hpow1 : (2 : ℝ) ^ (b₁ + 1) = 4 * X := by rw [pow_succ, hpow0]; ring
  have hb₁_sub : ((b₁ - 1 : ℕ) : ℝ) = (b₁ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hN_eq : N = P₃ * 2 * ((a₁ : ℝ) + 1 + 2 * X) := by
    dsimp [N, broomCountVal]; rw [hpow0]; ring
  have hN₁_eq : N₁ = P₃ * ((a₁ : ℝ) + 1 + 4 * X) := by
    dsimp [N₁, broomCountVal]; rw [hpow1]; ring
  have hN₂_eq : N₂ = P₃ * 4 * ((a₁ : ℝ) + 1 + X) := by
    dsimp [N₂, broomCountVal]; ring
  have hN₁_pos : 0 < N₁ := by rw [hN₁_eq]; positivity
  have hN₁_lt : N₁ < N := by
    rw [hN₁_eq, hN_eq, ← sub_pos]
    have : P₃ * 2 * ((a₁ : ℝ) + 1 + 2 * X) - P₃ * ((a₁ : ℝ) + 1 + 4 * X) =
        P₃ * ((a₁ : ℝ) + 1) := by ring
    rw [this]; positivity
  have hN₂_gt : N < N₂ := by
    rw [hN₂_eq, hN_eq, ← sub_pos]
    have : P₃ * 4 * ((a₁ : ℝ) + 1 + X) - P₃ * 2 * ((a₁ : ℝ) + 1 + 2 * X) =
        P₃ * 2 * ((a₁ : ℝ) + 1) := by ring
    rw [this]; positivity
  refine ⟨hN₁_pos, hN₁_lt, hN₂_gt, ?_⟩
  have hTot_eq :
      Tot = (1 + S₃) * N + P₃ * ((a₁ : ℝ) + 1 + 2 * X + 2 * broomTotVal a₁ b₁) := by
    have hne : 1 + broomCountVal a₁ b₁ ≠ 0 := by dsimp [broomCountVal]; positivity
    have h1 :
        N * (broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁)) = P₃ * 2 * broomTotVal a₁ b₁ := by
      calc P₃ * 2 * (1 + broomCountVal a₁ b₁) * (broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁))
          = P₃ * 2 * ((1 + broomCountVal a₁ b₁) *
              (broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁))) := by ring
        _ = P₃ * 2 * broomTotVal a₁ b₁ := by rw [mul_div_cancel₀ _ hne]
    calc Tot = (1 + S₃ + 1 / 2) * N + N * (broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁)) := by
            dsimp [Tot]; ring
      _ = (1 + S₃ + 1 / 2) * N + P₃ * 2 * broomTotVal a₁ b₁ := by rw [h1]
      _ = (1 + S₃) * N + P₃ * ((a₁ : ℝ) + 1 + 2 * X + 2 * broomTotVal a₁ b₁) := by
          rw [hN_eq]; ring
  have hTot₁_eq : Tot₁ = (1 + S₃) * N₁ + P₃ * broomTotVal a₁ (b₁ + 1) := by
    have hne : 1 + broomCountVal a₁ (b₁ + 1) ≠ 0 := by dsimp [broomCountVal]; positivity
    have h1 : N₁ * (broomTotVal a₁ (b₁ + 1) / (1 + broomCountVal a₁ (b₁ + 1))) =
        P₃ * broomTotVal a₁ (b₁ + 1) := by
      calc P₃ * (1 + broomCountVal a₁ (b₁ + 1)) *
            (broomTotVal a₁ (b₁ + 1) / (1 + broomCountVal a₁ (b₁ + 1)))
          = P₃ * ((1 + broomCountVal a₁ (b₁ + 1)) *
              (broomTotVal a₁ (b₁ + 1) / (1 + broomCountVal a₁ (b₁ + 1)))) := by ring
        _ = P₃ * broomTotVal a₁ (b₁ + 1) := by rw [mul_div_cancel₀ _ hne]
    calc Tot₁ = (1 + S₃) * N₁ +
          N₁ * (broomTotVal a₁ (b₁ + 1) / (1 + broomCountVal a₁ (b₁ + 1))) := by dsimp [Tot₁]; ring
      _ = (1 + S₃) * N₁ + P₃ * broomTotVal a₁ (b₁ + 1) := by rw [h1]
  have hTot₂_eq : Tot₂ = (1 + S₃) * N₂ +
      P₃ * (4 * ((a₁ : ℝ) + 1 + X) + 4 * broomTotVal a₁ (b₁ - 1)) := by
    have hne : 1 + broomCountVal a₁ (b₁ - 1) ≠ 0 := by dsimp [broomCountVal]; positivity
    have h1 : N₂ * (broomTotVal a₁ (b₁ - 1) / (1 + broomCountVal a₁ (b₁ - 1))) =
        P₃ * 2 * 2 * broomTotVal a₁ (b₁ - 1) := by
      calc P₃ * 2 * 2 * (1 + broomCountVal a₁ (b₁ - 1)) *
            (broomTotVal a₁ (b₁ - 1) / (1 + broomCountVal a₁ (b₁ - 1)))
          = P₃ * 2 * 2 * ((1 + broomCountVal a₁ (b₁ - 1)) *
              (broomTotVal a₁ (b₁ - 1) / (1 + broomCountVal a₁ (b₁ - 1)))) := by ring
        _ = P₃ * 2 * 2 * broomTotVal a₁ (b₁ - 1) := by rw [mul_div_cancel₀ _ hne]
    calc Tot₂ = (1 + S₃ + 1 / 2 + 1 / 2) * N₂ +
          N₂ * (broomTotVal a₁ (b₁ - 1) / (1 + broomCountVal a₁ (b₁ - 1))) := by dsimp [Tot₂]; ring
      _ = (1 + S₃ + 1) * N₂ + P₃ * 4 * broomTotVal a₁ (b₁ - 1) := by rw [h1]; ring
      _ = (1 + S₃) * N₂ + P₃ * (4 * ((a₁ : ℝ) + 1 + X) + 4 * broomTotVal a₁ (b₁ - 1)) := by
          rw [hN₂_eq]; ring
  have hsl₁ : (Tot - Tot₁) / (N - N₁) = (1 + S₃) + ((a₁ : ℝ) + 2) / 2 := by
    rw [div_eq_iff (sub_ne_zero.mpr hN₁_lt.ne'), hTot_eq, hTot₁_eq, hN_eq, hN₁_eq]
    dsimp [broomTotVal]; simp only [hpow1, hpow0]; push_cast
    field_simp [show (2 : ℝ) ≠ 0 by norm_num]; ring
  have hsl₂ : (Tot₂ - Tot) / (N₂ - N) = (1 + S₃) + ((a₁ : ℝ) + 3) / 2 := by
    rw [div_eq_iff (sub_ne_zero.mpr hN₂_gt.ne'), hTot₂_eq, hTot_eq, hN₂_eq, hN_eq]
    dsimp [broomTotVal]; simp only [show (2 : ℝ) ^ (b₁ - 1) = X from rfl, hpow0, hb₁_sub]
    field_simp [show (2 : ℝ) ≠ 0 by norm_num]; ring
  rw [hsl₁, hsl₂]; linarith

private theorem broomTotVal_lt_mul_succ (a b : ℕ) :
    broomTotVal a b < broomCountVal a b * (1 + broomCountVal a b) := by
  dsimp [broomTotVal, broomCountVal]
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  have hb : (b : ℝ) < (2 : ℝ) ^ b := by exact_mod_cast (Nat.lt_two_pow_self (n := b))
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  nlinarith

/-- Orientation choice for two nontrivial broom branches ensuring the slope inequality holds. -/
theorem alg_two_brooms_choice (a₁ b₁ a₂ b₂ : ℕ) :
    ((a₁ : ℝ) / 2 + broomTotVal a₂ b₂ / broomCountVal a₂ b₂ ≤
      ((a₂ : ℝ) + 2) / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁)) ∨
    ((a₂ : ℝ) / 2 + broomTotVal a₁ b₁ / broomCountVal a₁ b₁ ≤
      ((a₁ : ℝ) + 2) / 2 + broomTotVal a₂ b₂ / (1 + broomCountVal a₂ b₂)) := by
  have h1 : broomTotVal a₁ b₁ / broomCountVal a₁ b₁ -
      broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) ≤ 1 := by
    have hN : 0 < broomCountVal a₁ b₁ := by dsimp [broomCountVal]; positivity
    have hN1 : 0 < 1 + broomCountVal a₁ b₁ := by positivity
    rw [div_sub_div _ _ hN.ne' hN1.ne', div_le_one (mul_pos hN hN1)]
    have := broomTotVal_lt_mul_succ a₁ b₁
    linarith
  have h2 : broomTotVal a₂ b₂ / broomCountVal a₂ b₂ -
      broomTotVal a₂ b₂ / (1 + broomCountVal a₂ b₂) ≤ 1 := by
    have hN : 0 < broomCountVal a₂ b₂ := by dsimp [broomCountVal]; positivity
    have hN1 : 0 < 1 + broomCountVal a₂ b₂ := by positivity
    rw [div_sub_div _ _ hN.ne' hN1.ne', div_le_one (mul_pos hN hN1)]
    have := broomTotVal_lt_mul_succ a₂ b₂
    linarith
  by_cases hle : (a₁ : ℝ) / 2 + broomTotVal a₂ b₂ / broomCountVal a₂ b₂ ≤
      ((a₂ : ℝ) + 2) / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁)
  · exact Or.inl hle
  · right; push Not at hle; linarith

private theorem alg_two_brooms_aux (a₁ b₁ a₂ b₂ : ℕ) (hb₂ : 2 ≤ b₂) {P₃ S₃ : ℝ}
    (hP₃ : 0 < P₃)
    (hineq : (a₁ : ℝ) / 2 + broomTotVal a₂ b₂ / broomCountVal a₂ b₂ ≤
      ((a₂ : ℝ) + 2) / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁)) :
    let N := P₃ * (1 + broomCountVal a₁ b₁) * (1 + broomCountVal a₂ b₂)
    let Tot := N * (1 + S₃ + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) +
      broomTotVal a₂ b₂ / (1 + broomCountVal a₂ b₂))
    let N_A := P₃ * (1 + broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂))
    let Tot_A := N_A * (1 + S₃ +
      broomAugTotVal a₁ b₁ (broomCountVal a₂ b₂) (broomTotVal a₂ b₂) /
      (1 + broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂)))
    let N_F := P₃ * 2 * (1 + broomCountVal a₁ b₁) * (1 + broomCountVal a₂ (b₂ - 1))
    let Tot_F := N_F * (1 + S₃ + 1 / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) +
      broomTotVal a₂ (b₂ - 1) / (1 + broomCountVal a₂ (b₂ - 1)))
    0 < N_A ∧ N_A < N ∧ N < N_F ∧ (Tot - Tot_A) / (N - N_A) ≤ (Tot_F - Tot) / (N_F - N) := by
  intro N Tot N_A Tot_A N_F Tot_F
  let Y : ℝ := (2 : ℝ) ^ (b₂ - 1)
  have hY0 : (2 : ℝ) ^ b₂ = 2 * Y := by
    conv_lhs => rw [show b₂ = (b₂ - 1) + 1 by omega, pow_succ]
    dsimp [Y]; ring
  have hb₂_sub : ((b₂ - 1 : ℕ) : ℝ) = (b₂ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hd_NA : 0 < 1 + broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂) := by
    rw [broomAugCountVal_def, broomCountVal_def]; positivity
  have hd_N1 : 0 < 1 + broomCountVal a₁ b₁ := by rw [broomCountVal_def]; positivity
  have hd_N2 : 0 < 1 + broomCountVal a₂ b₂ := by rw [broomCountVal_def]; positivity
  have hd_N20 : 0 < broomCountVal a₂ b₂ := by rw [broomCountVal_def]; positivity
  have hd_N2m : 0 < 1 + broomCountVal a₂ (b₂ - 1) := by rw [broomCountVal_def]; positivity
  have hNA_pos : 0 < N_A := by dsimp [N_A]; positivity
  have hNA_lt : N_A < N := by
    rw [← sub_pos]
    have hdiff : N - N_A = P₃ * ((a₁ : ℝ) + 1) * broomCountVal a₂ b₂ := by
      dsimp [N, N_A]; rw [broomAugCountVal_def, broomCountVal_def]; ring
    rw [hdiff]; exact mul_pos (mul_pos hP₃ (by positivity)) hd_N20
  have hNF_gt : N < N_F := by
    rw [← sub_pos]
    have hdiff : N_F - N = P₃ * (1 + broomCountVal a₁ b₁) * ((a₂ : ℝ) + 1) := by
      dsimp [N_F, N]; simp only [broomCountVal_def, hY0]; ring
    rw [hdiff]; exact mul_pos (mul_pos hP₃ hd_N1) (by positivity)
  have hslA : (Tot - Tot_A) / (N - N_A) =
      1 + S₃ + (a₁ : ℝ) / 2 + broomTotVal a₂ b₂ / broomCountVal a₂ b₂ := by
    rw [div_eq_iff (sub_ne_zero.mpr hNA_lt.ne')]
    dsimp [Tot, Tot_A, N, N_A]
    rw [broomAugTotVal_def, broomAugCountVal_def, broomTotVal_def, broomTotVal_def,
      broomCountVal_def, broomCountVal_def]
    field_simp [hd_NA.ne', hd_N1.ne', hd_N2.ne', hd_N20.ne']; ring
  have hslF : (Tot_F - Tot) / (N_F - N) =
      1 + S₃ + ((a₂ : ℝ) + 2) / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) := by
    rw [div_eq_iff (sub_ne_zero.mpr hNF_gt.ne')]
    dsimp [Tot_F, Tot, N_F, N]
    simp only [broomTotVal_def, broomCountVal_def, hY0, hb₂_sub]
    have hden1 : (1 : ℝ) + (↑a₁ + 2 ^ b₁) ≠ 0 := by positivity
    have hden2 : (1 : ℝ) + (↑a₂ + 2 * Y) ≠ 0 := by positivity
    have hden3 : (1 : ℝ) + (↑a₂ + Y) ≠ 0 := by positivity
    field_simp [hden1, hden2, hden3]; ring
  refine ⟨hNA_pos, hNA_lt, hNF_gt, ?_⟩
  rw [hslA, hslF]; linarith

/-- Slope inequality in at least one orientation when combining two star-ended broom branches
`(a₁, b₁)` (`b₁ ≥ 2`) and `(a₂, b₂)` (`b₂ ≥ 2`). -/
theorem alg_two_brooms (a₁ b₁ a₂ b₂ : ℕ) (hb₁ : 2 ≤ b₁) (hb₂ : 2 ≤ b₂)
    {P₃ S₃ : ℝ} (hP₃ : 0 < P₃) :
    let N := P₃ * (1 + broomCountVal a₁ b₁) * (1 + broomCountVal a₂ b₂)
    let Tot := N * (1 + S₃ + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) +
      broomTotVal a₂ b₂ / (1 + broomCountVal a₂ b₂))
    let N_A₁ := P₃ * (1 + broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂))
    let Tot_A₁ := N_A₁ * (1 + S₃ +
      broomAugTotVal a₁ b₁ (broomCountVal a₂ b₂) (broomTotVal a₂ b₂) /
      (1 + broomAugCountVal a₁ b₁ (broomCountVal a₂ b₂)))
    let N_F₁ := P₃ * 2 * (1 + broomCountVal a₁ b₁) * (1 + broomCountVal a₂ (b₂ - 1))
    let Tot_F₁ := N_F₁ * (1 + S₃ + 1 / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) +
      broomTotVal a₂ (b₂ - 1) / (1 + broomCountVal a₂ (b₂ - 1)))
    let N_A₂ := P₃ * (1 + broomAugCountVal a₂ b₂ (broomCountVal a₁ b₁))
    let Tot_A₂ := N_A₂ * (1 + S₃ +
      broomAugTotVal a₂ b₂ (broomCountVal a₁ b₁) (broomTotVal a₁ b₁) /
      (1 + broomAugCountVal a₂ b₂ (broomCountVal a₁ b₁)))
    let N_F₂ := P₃ * 2 * (1 + broomCountVal a₂ b₂) * (1 + broomCountVal a₁ (b₁ - 1))
    let Tot_F₂ := N_F₂ * (1 + S₃ + 1 / 2 + broomTotVal a₂ b₂ / (1 + broomCountVal a₂ b₂) +
      broomTotVal a₁ (b₁ - 1) / (1 + broomCountVal a₁ (b₁ - 1)))
    (0 < N_A₁ ∧ N_A₁ < N ∧ N < N_F₁ ∧
      (Tot - Tot_A₁) / (N - N_A₁) ≤ (Tot_F₁ - Tot) / (N_F₁ - N)) ∨
    (0 < N_A₂ ∧ N_A₂ < N ∧ N < N_F₂ ∧
      (Tot - Tot_A₂) / (N - N_A₂) ≤ (Tot_F₂ - Tot) / (N_F₂ - N)) := by
  intro N Tot N_A₁ Tot_A₁ N_F₁ Tot_F₁ N_A₂ Tot_A₂ N_F₂ Tot_F₂
  rcases alg_two_brooms_choice a₁ b₁ a₂ b₂ with h1 | h2
  · exact Or.inl (alg_two_brooms_aux a₁ b₁ a₂ b₂ hb₂ hP₃ h1)
  · right
    have hsym := alg_two_brooms_aux a₂ b₂ a₁ b₁ hb₁ (S₃ := S₃) hP₃ h2
    have hN' : P₃ * (1 + broomCountVal a₂ b₂) * (1 + broomCountVal a₁ b₁) = N := by
      dsimp [N]; ring
    have hTot' : N *
        (1 + S₃ + broomTotVal a₂ b₂ / (1 + broomCountVal a₂ b₂) +
          broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁)) = Tot := by
      dsimp [Tot, N]; ring
    dsimp only at hsym ⊢
    rw [hN', hTot'] at hsym
    exact hsym

/-- Slope inequality when combining a star-ended broom `(a₁, b₁)` (`b₁ ≥ 2`) with a nontrivial
path `(a₂, 0)` (`a₂ ≥ 1`). -/
theorem alg_broom_path (a₁ b₁ a₂ : ℕ) (hb₁ : 2 ≤ b₁) (ha₂ : 1 ≤ a₂)
    {P₃ S₃ : ℝ} (hP₃ : 0 < P₃) :
    let N := P₃ * (1 + broomCountVal a₁ b₁) * (1 + broomCountVal a₂ 0)
    let Tot := N * (1 + S₃ + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) +
      broomTotVal a₂ 0 / (1 + broomCountVal a₂ 0))
    let N_A := P₃ * (1 + broomAugCountVal a₁ b₁ (broomCountVal a₂ 0))
    let Tot_A := N_A * (1 + S₃ + broomAugTotVal a₁ b₁ (broomCountVal a₂ 0) (broomTotVal a₂ 0) /
      (1 + broomAugCountVal a₁ b₁ (broomCountVal a₂ 0)))
    let N_F := P₃ * 2 * (1 + broomCountVal a₁ b₁) * (1 + broomCountVal (a₂ - 1) 0)
    let Tot_F := N_F * (1 + S₃ + 1 / 2 + broomTotVal a₁ b₁ / (1 + broomCountVal a₁ b₁) +
      broomTotVal (a₂ - 1) 0 / (1 + broomCountVal (a₂ - 1) 0))
    0 < N_A ∧ N_A < N ∧ N < N_F ∧ (Tot - Tot_A) / (N - N_A) ≤ (Tot_F - Tot) / (N_F - N) := by
  intro N Tot N_A Tot_A N_F Tot_F
  let X : ℝ := (2 : ℝ) ^ (b₁ - 1)
  have hX2 : (2 : ℝ) ≤ X := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (b₁ - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa [X] using this
  have hX0 : (2 : ℝ) ^ b₁ = 2 * X := by
    conv_lhs => rw [show b₁ = (b₁ - 1) + 1 by omega, pow_succ]
    dsimp [X]; ring
  have ha₂_sub : ((a₂ - 1 : ℕ) : ℝ) = (a₂ : ℝ) - 1 := by rw [Nat.cast_sub ha₂]; norm_num
  have hb₁R : (2 : ℝ) ≤ (b₁ : ℝ) := Nat.ofNat_le_cast.mpr hb₁
  have ha₂R : (1 : ℝ) ≤ (a₂ : ℝ) := Nat.one_le_cast.mpr ha₂
  have ha₁0 : (0 : ℝ) ≤ (a₁ : ℝ) := Nat.cast_nonneg a₁
  have hN_eq : N = P₃ * ((a₁ : ℝ) + 1 + 2 * X) * ((a₂ : ℝ) + 2) := by
    dsimp [N, broomCountVal]; simp only [pow_zero]; rw [hX0]; ring
  have hNA_eq : N_A = P₃ * ((a₁ : ℝ) + 1 + 2 * X * ((a₂ : ℝ) + 2)) := by
    dsimp [N_A]; rw [broomAugCountVal_def, broomCountVal_def]; simp only [pow_zero]; rw [hX0]; ring
  have hNF_eq : N_F = P₃ * 2 * ((a₁ : ℝ) + 1 + 2 * X) * ((a₂ : ℝ) + 1) := by
    dsimp [N_F, broomCountVal]; simp only [pow_zero]; rw [hX0, ha₂_sub]; ring
  have hN_pos : 0 < N := by rw [hN_eq]; positivity
  have hNA_pos : 0 < N_A := by rw [hNA_eq]; positivity
  have hNF_pos : 0 < N_F := by rw [hNF_eq]; positivity
  have hNA_lt : N_A < N := by
    rw [hNA_eq, hN_eq, ← sub_pos]
    have : P₃ * ((a₁ : ℝ) + 1 + 2 * X) * ((a₂ : ℝ) + 2) -
        P₃ * ((a₁ : ℝ) + 1 + 2 * X * ((a₂ : ℝ) + 2)) = P₃ * ((a₁ : ℝ) + 1) * ((a₂ : ℝ) + 1) := by
      ring
    rw [this]; positivity
  have hNF_gt : N < N_F := by
    rw [hNF_eq, hN_eq, ← sub_pos]
    have : P₃ * 2 * ((a₁ : ℝ) + 1 + 2 * X) * ((a₂ : ℝ) + 1) -
        P₃ * ((a₁ : ℝ) + 1 + 2 * X) * ((a₂ : ℝ) + 2) = P₃ * ((a₁ : ℝ) + 1 + 2 * X) * (a₂ : ℝ) := by
      ring
    rw [this]; positivity
  have hF_mean : Tot_F / N_F = Tot / N := by
    rw [mul_div_cancel_left₀ _ hNF_pos.ne', mul_div_cancel_left₀ _ hN_pos.ne']
    dsimp [broomTotVal, broomCountVal]; simp only [pow_zero]; rw [ha₂_sub]
    field_simp [show (a₂ : ℝ) + 1 ≠ 0 by positivity, show (a₂ : ℝ) + 2 ≠ 0 by positivity]; ring
  have hslF : (Tot_F - Tot) / (N_F - N) = Tot / N := by
    have h1 : Tot_F = (Tot / N) * N_F := by
      rw [← hF_mean, div_mul_cancel₀ _ hNF_pos.ne']
    rw [div_eq_iff (sub_ne_zero.mpr hNF_gt.ne'), h1]; field_simp [hN_pos.ne']
  have hA_gt : Tot / N < Tot_A / N_A := by
    rw [mul_div_cancel_left₀ _ hN_pos.ne', mul_div_cancel_left₀ _ hNA_pos.ne', ← sub_pos]
    simp only [broomAugTotVal_def, broomAugCountVal_def, broomTotVal_def, broomCountVal_def,
      pow_zero]
    rw [hX0]
    have hd1 : (0 : ℝ) < 1 + (↑a₁ + 2 * X * (1 + (↑a₂ + 1))) := by positivity
    have hd2 : (0 : ℝ) < 1 + (↑a₁ + 2 * X) := by positivity
    have hd3 : (0 : ℝ) < 1 + (↑a₂ + 1) := by positivity
    rw [← mul_pos_iff_of_pos_right (mul_pos hd1 (mul_pos hd2 hd3))]
    have hid :
        (1 + S₃ +
            (↑a₁ * (↑a₁ + 1) / 2 + ↑a₁ * (2 * X) * (1 + (↑a₂ + 1)) +
              (↑b₁ + 2) * (2 * X) / 2 * (1 + (↑a₂ + 1)) +
              2 * X * (↑a₂ * 1 + ↑a₂ * (↑a₂ + 1) / 2 + (↑(0 : ℕ) + 2) * 1 / 2)) /
              (1 + (↑a₁ + 2 * X * (1 + (↑a₂ + 1)))) -
          (1 + S₃ + (↑a₁ * (2 * X) + ↑a₁ * (↑a₁ + 1) / 2 + (↑b₁ + 2) * (2 * X) / 2) /
            (1 + (↑a₁ + 2 * X)) +
            (↑a₂ * 1 + ↑a₂ * (↑a₂ + 1) / 2 + (↑(0 : ℕ) + 2) * 1 / 2) / (1 + (↑a₂ + 1)))) *
          ((1 + (↑a₁ + 2 * X * (1 + (↑a₂ + 1)))) *
            ((1 + (↑a₁ + 2 * X)) * (1 + (↑a₂ + 1)))) * 2 =
        ((a₂ : ℝ) + 2) * ((a₁ : ℝ) + 1) * ((a₂ : ℝ) + 1) *
          ((2 * X - 1) * ((a₁ : ℝ) + 1) + 2 * (b₁ : ℝ) * X) := by
      field_simp [hd1.ne', hd2.ne', hd3.ne']; ring
    have hpos : 0 < ((a₂ : ℝ) + 2) * ((a₁ : ℝ) + 1) * ((a₂ : ℝ) + 1) *
          ((2 * X - 1) * ((a₁ : ℝ) + 1) + 2 * (b₁ : ℝ) * X) := by
      have : 0 < 2 * X - 1 := by linarith
      positivity
    linarith
  refine ⟨hNA_pos, hNA_lt, hNF_gt, ?_⟩
  rw [hslF, div_le_div_iff₀ (sub_pos.mpr hNA_lt) hN_pos]
  rw [div_lt_div_iff₀ hN_pos hNA_pos] at hA_gt
  nlinarith

/-- Rooted subtree count and total order at `r` depend affinely on the branch count and total
order at `w` when exterior sectors and child sets are held fixed. -/
theorem IsTree.affine_branch_to_root {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (r w : V) :
    ∃ a₀ a₁ b₀ b₁ b₂ : ℝ, 0 ≤ a₀ ∧ 0 < a₁ ∧ 0 < b₂ ∧
      ∀ (F : SimpleGraph V) (hF : F.IsTree),
        (∀ u : V, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
          ∃ e : hF.branchGraph r u ≃g hG.branchGraph r u,
            e ⟨u, hF.self_mem_sector r u⟩ = ⟨u, hG.self_mem_sector r u⟩) →
        (∀ u : V, u ≠ r → u ∉ hG.sector r w → hF.children r u = hG.children r u) →
        (w ≠ r → hF.children r r = hG.children r r) →
        (F.rootedSubtreeCount r : ℝ) =
          a₀ + a₁ * ((hF.branchGraph r w).rootedSubtreeCount ⟨w, hF.self_mem_sector r w⟩ : ℝ) ∧
        (F.rootedSubtreeTotalOrder r : ℝ) =
          b₀ + b₁ * ((hF.branchGraph r w).rootedSubtreeCount ⟨w, hF.self_mem_sector r w⟩ : ℝ) +
          b₂ * ((hF.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hF.self_mem_sector r w⟩ : ℝ) := by
  classical
  suffices h : ∀ (d : ℕ) (u : V), G.dist r u = d → hG.IsAncestor r u w →
      ∃ a₀ a₁ b₀ b₁ b₂ : ℝ, 0 ≤ a₀ ∧ 0 < a₁ ∧ 0 < b₂ ∧
        ∀ (F : SimpleGraph V) (hF : F.IsTree),
          (∀ x : V, x ≠ r → Disjoint (hG.sector r w) (hG.sector r x) →
            ∃ e : hF.branchGraph r x ≃g hG.branchGraph r x,
              e ⟨x, hF.self_mem_sector r x⟩ = ⟨x, hG.self_mem_sector r x⟩) →
          (∀ x : V, x ≠ r → x ∉ hG.sector r u → hF.children r x = hG.children r x) →
          (u ≠ r → hF.children r r = hG.children r r) →
          (F.rootedSubtreeCount r : ℝ) =
            a₀ + a₁ * ((hF.branchGraph r u).rootedSubtreeCount ⟨u, hF.self_mem_sector r u⟩ : ℝ) ∧
          (F.rootedSubtreeTotalOrder r : ℝ) =
            b₀ + b₁ * ((hF.branchGraph r u).rootedSubtreeCount ⟨u, hF.self_mem_sector r u⟩ : ℝ) +
            b₂ * ((hF.branchGraph r u).rootedSubtreeTotalOrder ⟨u, hF.self_mem_sector r u⟩ : ℝ) from
    h (G.dist r w) w rfl (hG.self_mem_sector r w)
  intro d; induction d with
  | zero =>
    intro u hu _
    have hur : u = r := (hG.connected.dist_eq_zero_iff.mp hu).symm
    refine ⟨0, 1, 0, 0, 1, le_rfl, zero_lt_one, zero_lt_one, fun F hF _ _ _ ↦ ?_⟩
    rw [hur]
    let er : hF.branchGraph r r ≃g F :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, hF.isAncestor_root r x⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    change (F.rootedSubtreeCount (er ⟨r, hF.self_mem_sector r r⟩) : ℝ) =
        0 + 1 * ((hF.branchGraph r r).rootedSubtreeCount ⟨r, hF.self_mem_sector r r⟩ : ℝ) ∧
      (F.rootedSubtreeTotalOrder (er ⟨r, hF.self_mem_sector r r⟩) : ℝ) =
        0 + 0 * ((hF.branchGraph r r).rootedSubtreeCount ⟨r, hF.self_mem_sector r r⟩ : ℝ) +
        1 * ((hF.branchGraph r r).rootedSubtreeTotalOrder ⟨r, hF.self_mem_sector r r⟩ : ℝ)
    rw [← er.rootedSubtreeCount_eq, ← er.rootedSubtreeTotalOrder_eq]
    simp
  | succ d ih =>
    intro u hu huw
    have hur : u ≠ r := by rintro rfl; simp at hu
    let p := hG.treeParent r u
    obtain ⟨a₀, a₁, b₀, b₁, b₂, ha₀, ha₁, hb₂, hp_prop⟩ :=
      ih p (IsTree.dist_treeParent_eq hu hur)
        (hG.isAncestor_trans (hG.treeParent_isAncestor hur) huw)
    have hpu_child : hG.IsChild r p u := hG.isChild_treeParent hur
    let Cp := (Set.toFinite (hG.children r p)).toFinset
    have hu_mem : u ∈ Cp := (Set.Finite.mem_toFinset _).mpr hpu_child
    let P_other : ℝ := ∏ c ∈ Cp.erase u,
      (1 + ((hG.branchGraph r c).rootedSubtreeCount ⟨c, hG.self_mem_sector r c⟩ : ℝ))
    let S_other : ℝ := ∑ c ∈ Cp.erase u,
      branchContrib (hG.branchGraph r c) ⟨c, hG.self_mem_sector r c⟩
    have hP_pos : 0 < P_other := Finset.prod_pos fun c _ ↦ by
      have := (hG.isTree_branchGraph r c).one_le_rootedSubtreeCount ⟨c, hG.self_mem_sector r c⟩
      positivity
    refine ⟨a₀ + a₁ * P_other, a₁ * P_other,
      b₀ + (b₁ + b₂ * (1 + S_other)) * P_other,
      (b₁ + b₂ * (1 + S_other)) * P_other,
      b₂ * P_other,
      by positivity, by positivity, by positivity, ?_⟩
    intro F hF hiso hch hchr
    have hp_not_u : p ≠ r → p ∉ hG.sector r u := fun _ hpu ↦ by
      have heq := hG.isAncestor_antisymm (o := r) hpu (hG.treeParent_isAncestor hur)
      have hadj : G.Adj p u := hG.adj_treeParent hur
      rw [← heq] at hadj; exact G.loopless.irrefl u hadj
    have hch_p_eq : hF.children r p = hG.children r p := by
      by_cases hpr : p = r
      · rw [hpr, hchr hur]
      · exact hch p hpr (hp_not_u hpr)
    have hcF_of_mem : ∀ c ∈ Cp, hF.IsChild r p c := fun c hc ↦ by
      have : c ∈ hG.children r p := (Set.Finite.mem_toFinset _).mp hc
      rwa [← hch_p_eq] at this
    have hbr_other : ∀ c ∈ Cp.erase u,
        ((hF.branchGraph r c).rootedSubtreeCount ⟨c, hF.self_mem_sector r c⟩ : ℝ) =
          ((hG.branchGraph r c).rootedSubtreeCount ⟨c, hG.self_mem_sector r c⟩ : ℝ) ∧
        branchContrib (hF.branchGraph r c) ⟨c, hF.self_mem_sector r c⟩ =
          branchContrib (hG.branchGraph r c) ⟨c, hG.self_mem_sector r c⟩ := by
      intro c hc
      have hcu : c ≠ u := Finset.ne_of_mem_erase hc
      have hpc : hG.IsChild r p c := (Set.Finite.mem_toFinset _).mp (Finset.mem_of_mem_erase hc)
      have hdisj_wc : Disjoint (hG.sector r w) (hG.sector r c) :=
        (hG.disjoint_sector_of_isChild_ne hpu_child hpc hcu.symm).mono_left
          (fun z hzw ↦ hG.isAncestor_trans huw hzw)
      obtain ⟨ec, hec0⟩ := hiso c hpc.ne_root hdisj_wc
      refine ⟨Nat.cast_inj.mpr ?_, ?_⟩
      · rw [← hec0, ← ec.rootedSubtreeCount_eq]
      · simp only [branchContrib]
        rw [← hec0, ← ec.rootedSubtreeTotalOrder_eq, ← ec.rootedSubtreeCount_eq]
    have hstep_p :
        ((hF.branchGraph r p).rootedSubtreeCount ⟨p, hF.self_mem_sector r p⟩ : ℝ) =
          P_other *
            (1 + ((hF.branchGraph r u).rootedSubtreeCount ⟨u, hF.self_mem_sector r u⟩ : ℝ)) ∧
        ((hF.branchGraph r p).rootedSubtreeTotalOrder ⟨p, hF.self_mem_sector r p⟩ : ℝ) =
          (1 + S_other) * P_other *
            (1 + ((hF.branchGraph r u).rootedSubtreeCount ⟨u, hF.self_mem_sector r u⟩ : ℝ)) +
          P_other *
            ((hF.branchGraph r u).rootedSubtreeTotalOrder ⟨u, hF.self_mem_sector r u⟩ : ℝ) := by
      let Bp := hF.branchGraph r p; let hBp := hF.isTree_branchGraph r p
      let rp : hF.sector r p := ⟨p, hF.self_mem_sector r p⟩
      let φ : Cp → hF.sector r p := fun c ↦
        ⟨c.1, hF.isAncestor_trans (o := r) (hF.self_mem_sector r p) (hcF_of_mem c.1 c.2).2⟩
      have hφ_inj : Set.InjOn φ (Cp.attach : Set Cp) :=
        fun a _ b _ h ↦ Subtype.ext (Subtype.mk.inj h)
      have hch_rp : (Set.toFinite (hBp.children rp rp)).toFinset = Cp.attach.image φ := by
        ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_attach, true_and,
          IsTree.mem_children_iff]
        refine ⟨fun hx ↦ ?_, fun ⟨c, hc_eq⟩ ↦ ?_⟩
        · have hx_ch : hF.IsChild r p x.1 := (branchGraph_isChild_iff hF r p rp x).mp hx
          have hx_mem : x.1 ∈ Cp := (Set.Finite.mem_toFinset _).mpr (hch_p_eq ▸ hx_ch)
          exact ⟨⟨x.1, hx_mem⟩, Subtype.ext rfl⟩
        · rw [← hc_eq, branchGraph_isChild_iff hF r p]
          exact hcF_of_mem c.1 c.2
      have hcnt_rp : (Bp.rootedSubtreeCount rp : ℝ) =
          P_other *
            (1 + ((hF.branchGraph r u).rootedSubtreeCount ⟨u, hF.self_mem_sector r u⟩ : ℝ)) := by
        have hprod := hBp.rootedSubtreeCount_eq_prod_children rp
        rw [hch_rp, Finset.prod_image hφ_inj] at hprod
        have hcast : (Bp.rootedSubtreeCount rp : ℝ) =
            ∏ c ∈ Cp, (1 + ((hF.branchGraph r c).rootedSubtreeCount
              ⟨c, hF.self_mem_sector r c⟩ : ℝ)) := by
          have h1 : (Bp.rootedSubtreeCount rp : ℝ) =
              ∏ c : Cp, (1 + ((hF.branchGraph r c.1).rootedSubtreeCount
                ⟨c.1, hF.self_mem_sector r c.1⟩ : ℝ)) := by
            have hprod' : Bp.rootedSubtreeCount rp =
                ∏ c : Cp, (1 + (hF.branchGraph r c.1).rootedSubtreeCount
                  ⟨c.1, hF.self_mem_sector r c.1⟩) := by
              rw [hprod]; refine Finset.prod_congr rfl fun c _ ↦ ?_
              have hanc := hF.isAncestor_trans (hF.self_mem_sector r p) (hcF_of_mem c.1 c.2).2
              congr 1
              rw [← branchGraphIso_root hF hanc,
                ← (branchGraphIso hF hanc).rootedSubtreeCount_eq]
            exact_mod_cast hprod'
          rw [h1, Finset.prod_coe_sort Cp (fun c ↦
            1 + ((hF.branchGraph r c).rootedSubtreeCount ⟨c, hF.self_mem_sector r c⟩ : ℝ))]
        rw [hcast, ← Finset.mul_prod_erase Cp _ hu_mem, mul_comm]
        congr 1; exact Finset.prod_congr rfl fun c hc ↦ by rw [(hbr_other c hc).1]
      refine ⟨hcnt_rp, ?_⟩
      have htot_rp := hBp.rootedSubtreeTotalOrder_eq_mul_children rp
      change _ = (Bp.rootedSubtreeCount rp : ℝ) * (1 + ∑ c ∈ _,
        branchContrib (hBp.branchGraph rp c) ⟨c, hBp.self_mem_sector rp c⟩) at htot_rp
      rw [hch_rp, Finset.sum_image hφ_inj, hcnt_rp] at htot_rp
      have hsum_eq : (∑ c : Cp, branchContrib (hBp.branchGraph rp (φ c))
          ⟨φ c, hBp.self_mem_sector rp (φ c)⟩) =
          S_other + branchContrib (hF.branchGraph r u) ⟨u, hF.self_mem_sector r u⟩ := by
        have h1 : (∑ c : Cp, branchContrib (hBp.branchGraph rp (φ c))
            ⟨φ c, hBp.self_mem_sector rp (φ c)⟩) =
            ∑ c ∈ Cp, branchContrib (hF.branchGraph r c) ⟨c, hF.self_mem_sector r c⟩ := by
          rw [← Finset.sum_coe_sort Cp
            (fun c ↦ branchContrib (hF.branchGraph r c) ⟨c, hF.self_mem_sector r c⟩)]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hanc := hF.isAncestor_trans (hF.self_mem_sector r p) (hcF_of_mem c.1 c.2).2
          simp only [branchContrib]
          rw [← branchGraphIso_root hF hanc,
            ← (branchGraphIso hF hanc).rootedSubtreeTotalOrder_eq,
            ← (branchGraphIso hF hanc).rootedSubtreeCount_eq]
        rw [h1, ← Finset.add_sum_erase Cp _ hu_mem, add_comm]
        congr 1; exact Finset.sum_congr rfl fun c hc ↦ (hbr_other c hc).2
      rw [← Finset.univ_eq_attach] at htot_rp
      rw [htot_rp, hsum_eq, branchContrib]
      have h1Nu : 1 + ((hF.branchGraph r u).rootedSubtreeCount
          ⟨u, hF.self_mem_sector r u⟩ : ℝ) ≠ 0 := by
        have := (hF.isTree_branchGraph r u).one_le_rootedSubtreeCount ⟨u, hF.self_mem_sector r u⟩
        positivity
      field_simp [h1Nu]; ring
    have hch_p : ∀ x : V, x ≠ r → x ∉ hG.sector r p → hF.children r x = hG.children r x :=
      fun x hxr hxp ↦ hch x hxr
        fun hxu ↦ hxp (hG.isAncestor_trans (hG.treeParent_isAncestor hur) hxu)
    obtain ⟨hcnt_r, htot_r⟩ := hp_prop F hF hiso hch_p (fun _ ↦ hchr hur)
    rw [hcnt_r, htot_r, hstep_p.1, hstep_p.2]
    exact ⟨by ring, by ring⟩

/-- Rooted subtree count and total order along an unbranched path from `r` to `w` of length `d`. -/
theorem IsTree.path_to_branch_values {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (r w : V)
    (hpath : ∀ x : V, hG.IsAncestor r x w → x ≠ w →
      ∃ c : V, hG.children r x = {c} ∧ hG.IsAncestor r c w) :
    let d := G.dist r w
    (G.rootedSubtreeCount r : ℝ) =
      (d : ℝ) + ((hG.branchGraph r w).rootedSubtreeCount ⟨w, hG.self_mem_sector r w⟩ : ℝ) ∧
    (G.rootedSubtreeTotalOrder r : ℝ) =
      (d : ℝ) * ((d : ℝ) + 1) / 2 +
      (d : ℝ) * ((hG.branchGraph r w).rootedSubtreeCount ⟨w, hG.self_mem_sector r w⟩ : ℝ) +
      ((hG.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hG.self_mem_sector r w⟩ : ℝ) := by
  classical
  suffices h : ∀ (d : ℕ) (u : V), G.dist r u = d → hG.IsAncestor r u w →
      (G.rootedSubtreeCount r : ℝ) =
        (d : ℝ) + ((hG.branchGraph r u).rootedSubtreeCount ⟨u, hG.self_mem_sector r u⟩ : ℝ) ∧
      (G.rootedSubtreeTotalOrder r : ℝ) =
        (d : ℝ) * ((d : ℝ) + 1) / 2 +
        (d : ℝ) * ((hG.branchGraph r u).rootedSubtreeCount ⟨u, hG.self_mem_sector r u⟩ : ℝ) +
        ((hG.branchGraph r u).rootedSubtreeTotalOrder ⟨u, hG.self_mem_sector r u⟩ : ℝ) from
    h (G.dist r w) w rfl (hG.self_mem_sector r w)
  intro d; induction d with
  | zero =>
    intro u hu _
    have hur : u = r := (hG.connected.dist_eq_zero_iff.mp hu).symm
    rw [hur]
    let er : hG.branchGraph r r ≃g G :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, hG.isAncestor_root r x⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    change (G.rootedSubtreeCount (er ⟨r, hG.self_mem_sector r r⟩) : ℝ) =
        ((0 : ℕ) : ℝ) + ((hG.branchGraph r r).rootedSubtreeCount ⟨r, hG.self_mem_sector r r⟩ : ℝ) ∧
      (G.rootedSubtreeTotalOrder (er ⟨r, hG.self_mem_sector r r⟩) : ℝ) =
        ((0 : ℕ) : ℝ) * (((0 : ℕ) : ℝ) + 1) / 2 +
        ((0 : ℕ) : ℝ) * ((hG.branchGraph r r).rootedSubtreeCount ⟨r, hG.self_mem_sector r r⟩ : ℝ) +
        ((hG.branchGraph r r).rootedSubtreeTotalOrder ⟨r, hG.self_mem_sector r r⟩ : ℝ)
    rw [← er.rootedSubtreeCount_eq, ← er.rootedSubtreeTotalOrder_eq]
    simp
  | succ d ih =>
    intro u hu huw
    have hur : u ≠ r := by rintro rfl; simp at hu
    let p := hG.treeParent r u
    have hpu_anc : hG.IsAncestor r p u := hG.treeParent_isAncestor hur
    have hpw_anc : hG.IsAncestor r p w := hG.isAncestor_trans hpu_anc huw
    have hpw_ne : p ≠ w := fun h ↦ by
      have heq := hG.isAncestor_antisymm (o := r) (h ▸ hpu_anc) huw
      have hadj : G.Adj p u := hG.adj_treeParent hur; rw [h] at hadj
      exact G.loopless.irrefl u (heq ▸ hadj)
    obtain ⟨c, hch_c, _⟩ := hpath p hpw_anc hpw_ne
    have hcu : c = u := by
      have : u ∈ hG.children r p := hG.isChild_treeParent hur
      rw [hch_c, Set.mem_singleton_iff] at this; exact this.symm
    have hch_u : hG.children r p = {u} := hcu ▸ hch_c
    let Bp := hG.branchGraph r p; let hBp := hG.isTree_branchGraph r p
    let rp : hG.sector r p := ⟨p, hG.self_mem_sector r p⟩
    let u' : hG.sector r p := ⟨u, hpu_anc⟩
    have hch_rp : (Set.toFinite (hBp.children rp rp)).toFinset = {u'} := by
      ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, IsTree.mem_children_iff]
      rw [branchGraph_isChild_iff hG r p, ← IsTree.mem_children_iff, hch_u, Set.mem_singleton_iff]
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    let eb : hBp.branchGraph rp u' ≃g hG.branchGraph r u := branchGraphIso hG hpu_anc
    have heb0 : eb ⟨u', hBp.self_mem_sector rp u'⟩ = ⟨u, hG.self_mem_sector r u⟩ :=
      branchGraphIso_root hG hpu_anc
    have hcnt_p : (Bp.rootedSubtreeCount rp : ℝ) =
        1 + ((hG.branchGraph r u).rootedSubtreeCount ⟨u, hG.self_mem_sector r u⟩ : ℝ) := by
      have hprod := hBp.rootedSubtreeCount_eq_prod_children rp
      rw [hch_rp, Finset.prod_singleton] at hprod
      have hcast : (Bp.rootedSubtreeCount rp : ℝ) =
          1 + ((hBp.branchGraph rp u').rootedSubtreeCount ⟨u', hBp.self_mem_sector rp u'⟩ : ℝ) := by
        exact_mod_cast hprod
      rw [hcast, ← heb0, ← eb.rootedSubtreeCount_eq]
    have htot_p : (Bp.rootedSubtreeTotalOrder rp : ℝ) =
        1 + ((hG.branchGraph r u).rootedSubtreeCount ⟨u, hG.self_mem_sector r u⟩ : ℝ) +
          ((hG.branchGraph r u).rootedSubtreeTotalOrder ⟨u, hG.self_mem_sector r u⟩ : ℝ) := by
      have htot := hBp.rootedSubtreeTotalOrder_eq_mul_children rp
      change _ = (Bp.rootedSubtreeCount rp : ℝ) * (1 + ∑ c ∈ _,
        branchContrib (hBp.branchGraph rp c) ⟨c, hBp.self_mem_sector rp c⟩) at htot
      rw [hch_rp, Finset.sum_singleton, hcnt_p, branchContrib] at htot
      rw [htot, ← heb0, ← eb.rootedSubtreeCount_eq, ← eb.rootedSubtreeTotalOrder_eq]
      have hne : 1 + ((hG.branchGraph r u).rootedSubtreeCount
          ⟨u, hG.self_mem_sector r u⟩ : ℝ) ≠ 0 := by
        have := (hG.isTree_branchGraph r u).one_le_rootedSubtreeCount ⟨u, hG.self_mem_sector r u⟩
        positivity
      field_simp [hne]
    obtain ⟨hcnt_r, htot_r⟩ := ih p (IsTree.dist_treeParent_eq hu hur) hpw_anc
    rw [hcnt_r, htot_r, hcnt_p, htot_p]; push_cast
    exact ⟨by ring, by ring⟩

/-- Combining `affine_branch_to_root` with `ratio_convex_step`: if `G` maximizes
`localMeanSubtreeOrder r` and two local perturbations `H₁, H₂` satisfy the slope inequality at
`w`, then `H₁` achieves the same local mean subtree order at `r` with strictly fewer rooted
subtrees. -/
theorem IsTree.finish_two_candidates {V : Type*} [Finite V] {G : SimpleGraph V} (hG : G.IsTree)
    (r w : V)
    (hG_max : ∀ F : SimpleGraph V, F.IsTree →
      F.localMeanSubtreeOrder r ≤ G.localMeanSubtreeOrder r)
    (H₁ H₂ : SimpleGraph V) (hH₁ : H₁.IsTree) (hH₂ : H₂.IsTree)
    {N₁ Tot₁ N₂ Tot₂ : ℝ}
    (hiso₁ : ∀ u : V, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
      ∃ e : hH₁.branchGraph r u ≃g hG.branchGraph r u,
        e ⟨u, hH₁.self_mem_sector r u⟩ = ⟨u, hG.self_mem_sector r u⟩)
    (hch₁ : ∀ u : V, u ≠ r → u ∉ hG.sector r w → hH₁.children r u = hG.children r u)
    (hchr₁ : w ≠ r → hH₁.children r r = hG.children r r)
    (hiso₂ : ∀ u : V, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
      ∃ e : hH₂.branchGraph r u ≃g hG.branchGraph r u,
        e ⟨u, hH₂.self_mem_sector r u⟩ = ⟨u, hG.self_mem_sector r u⟩)
    (hch₂ : ∀ u : V, u ≠ r → u ∉ hG.sector r w → hH₂.children r u = hG.children r u)
    (hchr₂ : w ≠ r → hH₂.children r r = hG.children r r)
    (hN₁ : ((hH₁.branchGraph r w).rootedSubtreeCount ⟨w, hH₁.self_mem_sector r w⟩ : ℝ) = N₁)
    (hT₁ : ((hH₁.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH₁.self_mem_sector r w⟩ : ℝ) = Tot₁)
    (hN₂ : ((hH₂.branchGraph r w).rootedSubtreeCount ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) = N₂)
    (hT₂ : ((hH₂.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH₂.self_mem_sector r w⟩ : ℝ) = Tot₂)
    (hN₁_pos : 0 < N₁)
    (hN₁_lt : N₁ < ((hG.branchGraph r w).rootedSubtreeCount ⟨w, hG.self_mem_sector r w⟩ : ℝ))
    (hN₂_gt : ((hG.branchGraph r w).rootedSubtreeCount ⟨w, hG.self_mem_sector r w⟩ : ℝ) < N₂)
    (hslope :
      (((hG.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hG.self_mem_sector r w⟩ : ℝ) - Tot₁) /
        (((hG.branchGraph r w).rootedSubtreeCount ⟨w, hG.self_mem_sector r w⟩ : ℝ) - N₁) ≤
      (Tot₂ - ((hG.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hG.self_mem_sector r w⟩ : ℝ)) /
        (N₂ - ((hG.branchGraph r w).rootedSubtreeCount ⟨w, hG.self_mem_sector r w⟩ : ℝ))) :
    H₁.localMeanSubtreeOrder r = G.localMeanSubtreeOrder r ∧
      H₁.rootedSubtreeCount r < G.rootedSubtreeCount r := by
  let Bw := hG.branchGraph r w; let hBw := hG.isTree_branchGraph r w
  let rw₀ : hG.sector r w := ⟨w, hG.self_mem_sector r w⟩
  obtain ⟨a₀, a₁, b₀, b₁, b₂, ha₀, ha₁, hb₂, haff⟩ := hG.affine_branch_to_root r w
  have hG_r := haff G hG (fun _ _ _ ↦ ⟨SimpleGraph.Iso.refl, rfl⟩) (fun _ _ _ ↦ rfl) (fun _ ↦ rfl)
  have hH₁_r := haff H₁ hH₁ hiso₁ hch₁ hchr₁
  have hH₂_r := haff H₂ hH₂ hiso₂ hch₂ hchr₂
  rw [hN₁, hT₁] at hH₁_r; rw [hN₂, hT₂] at hH₂_r
  have hNw_pos : (0 : ℝ) < Bw.rootedSubtreeCount rw₀ :=
    Nat.cast_pos.mpr (hBw.one_le_rootedSubtreeCount rw₀)
  have hN₂_pos : (0 : ℝ) < N₂ := lt_trans hNw_pos hN₂_gt
  rcases ratio_convex_step ha₀ ha₁ hb₂ hNw_pos hN₁_pos hN₂_pos hN₁_lt hN₂_gt hslope with
    hlt₁ | hlt₂ | ⟨heq₁, hcnt₁⟩
  · exact absurd (hG_max H₁ hH₁) (not_le_of_gt (by
      rw [localMeanSubtreeOrder_def, localMeanSubtreeOrder_def, hG_r.1, hG_r.2, hH₁_r.1, hH₁_r.2]
      exact hlt₁))
  · exact absurd (hG_max H₂ hH₂) (not_le_of_gt (by
      rw [localMeanSubtreeOrder_def, localMeanSubtreeOrder_def, hG_r.1, hG_r.2, hH₂_r.1, hH₂_r.2]
      exact hlt₂))
  · refine ⟨?_, ?_⟩
    · rw [localMeanSubtreeOrder_def, localMeanSubtreeOrder_def, hG_r.1, hG_r.2, hH₁_r.1, hH₁_r.2]
      exact heq₁.symm
    · exact Nat.cast_lt.mp (by rw [hH₁_r.1, hG_r.1]; exact hcnt₁)

/-- Lifting a branch-level reattachment inside `hG.branchGraph r w` to `G` and evaluating the
resulting rooted subtree count and total order at `w` across the three child-set cases. -/
theorem IsTree.lift_and_eval_broom_reattach {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsTree) (r w : V)
    {Cw_rest : Finset (hG.sector r w)} {P₃ S₃ : ℝ}
    (hP₃ : P₃ = ∏ c ∈ Cw_rest,
      (1 + (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ)))
    (hS₃ : S₃ = ∑ c ∈ Cw_rest,
      (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeTotalOrder
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ) /
      (1 + (((hG.isTree_branchGraph r w).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c).rootedSubtreeCount
        ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩ : ℝ)))
    (x₁ x₂ : (hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
      ⟨w, hG.self_mem_sector r w⟩)
    (hx_ne : x₁ ≠ x₂)
    (hpair : (((Set.toFinite ((hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
      ⟨w, hG.self_mem_sector r w⟩)).toFinset).erase x₁.1).erase x₂.1 = Cw_rest)
    {v₀ p₀ : hG.sector r w} (hv₀ : v₀ ≠ ⟨w, hG.self_mem_sector r w⟩)
    (hp₀ : ¬ (hG.isTree_branchGraph r w).IsAncestor ⟨w, hG.self_mem_sector r w⟩ v₀ p₀)
    {N₁' Tot₁' N₂' Tot₂' : ℝ}
    (hN₁' : (((IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ x₁.1).rootedSubtreeCount
      ⟨x₁.1, (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).self_mem_sector
        ⟨w, hG.self_mem_sector r w⟩ x₁.1⟩ : ℝ) = N₁')
    (hT₁' : (((IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ x₁.1).rootedSubtreeTotalOrder
      ⟨x₁.1, (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).self_mem_sector
        ⟨w, hG.self_mem_sector r w⟩ x₁.1⟩ : ℝ) = Tot₁')
    (hother : ∀ c ∈ Cw_rest,
      ∃ e : (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).branchGraph
        ⟨w, hG.self_mem_sector r w⟩ c ≃g
        (hG.isTree_branchGraph r w).branchGraph ⟨w, hG.self_mem_sector r w⟩ c,
        e ⟨c, (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).self_mem_sector
          ⟨w, hG.self_mem_sector r w⟩ c⟩ =
          ⟨c, (hG.isTree_branchGraph r w).self_mem_sector ⟨w, hG.self_mem_sector r w⟩ c⟩)
    (tag : Fin 3)
    (hcases :
      (tag = 0 ∧
        (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).children
          ⟨w, hG.self_mem_sector r w⟩ ⟨w, hG.self_mem_sector r w⟩ =
        ((hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
          ⟨w, hG.self_mem_sector r w⟩) \ {x₂.1} ∧
        N₂' = 0 ∧ Tot₂' = 0) ∨
      (tag = 1 ∧
        (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).children
          ⟨w, hG.self_mem_sector r w⟩ ⟨w, hG.self_mem_sector r w⟩ =
        (hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
          ⟨w, hG.self_mem_sector r w⟩ ∧
        (((IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).branchGraph
          ⟨w, hG.self_mem_sector r w⟩ x₂.1).rootedSubtreeCount
          ⟨x₂.1, (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).self_mem_sector
            ⟨w, hG.self_mem_sector r w⟩ x₂.1⟩ : ℝ) = N₂' ∧
        (((IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).branchGraph
          ⟨w, hG.self_mem_sector r w⟩ x₂.1).rootedSubtreeTotalOrder
          ⟨x₂.1, (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).self_mem_sector
            ⟨w, hG.self_mem_sector r w⟩ x₂.1⟩ : ℝ) = Tot₂') ∨
      (tag = 2 ∧
        v₀ ∉ (Set.toFinite ((hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
          ⟨w, hG.self_mem_sector r w⟩)).toFinset ∧
        (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).children
          ⟨w, hG.self_mem_sector r w⟩ ⟨w, hG.self_mem_sector r w⟩ =
          insert v₀ ((hG.isTree_branchGraph r w).children ⟨w, hG.self_mem_sector r w⟩
            ⟨w, hG.self_mem_sector r w⟩) ∧
        (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).sector
          ⟨w, hG.self_mem_sector r w⟩ v₀ = {v₀} ∧
        (((IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).branchGraph
          ⟨w, hG.self_mem_sector r w⟩ x₂.1).rootedSubtreeCount
          ⟨x₂.1, (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).self_mem_sector
            ⟨w, hG.self_mem_sector r w⟩ x₂.1⟩ : ℝ) = N₂' ∧
        (((IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).branchGraph
          ⟨w, hG.self_mem_sector r w⟩ x₂.1).rootedSubtreeTotalOrder
          ⟨x₂.1, (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).self_mem_sector
            ⟨w, hG.self_mem_sector r w⟩ x₂.1⟩ : ℝ) = Tot₂')) :
    ∃ H : SimpleGraph V, ∃ hH : H.IsTree,
      (∀ u : V, u ≠ r → Disjoint (hG.sector r w) (hG.sector r u) →
        ∃ e : hH.branchGraph r u ≃g hG.branchGraph r u,
          e ⟨u, hH.self_mem_sector r u⟩ = ⟨u, hG.self_mem_sector r u⟩) ∧
      (∀ u : V, u ≠ r → u ∉ hG.sector r w → hH.children r u = hG.children r u) ∧
      (w ≠ r → hH.children r r = hG.children r r) ∧
      ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        (if tag = 0 then P₃ * (1 + N₁')
         else if tag = 1 then P₃ * (1 + N₁') * (1 + N₂')
         else P₃ * 2 * (1 + N₁') * (1 + N₂')) ∧
      ((hH.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
        ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) *
          (1 + S₃ + Tot₁' / (1 + N₁') +
            (if tag = 0 then 0
             else if tag = 1 then Tot₂' / (1 + N₂')
             else 1 / 2 + Tot₂' / (1 + N₂'))) ∧
      (∃ e_tot : hH.branchGraph r w ≃g
          IsTree.reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀,
        e_tot ⟨w, hH.self_mem_sector r w⟩ = ⟨w, hG.self_mem_sector r w⟩) := by
  let Bw := hG.branchGraph r w; let hBw := hG.isTree_branchGraph r w
  let rw₀ : hG.sector r w := ⟨w, hG.self_mem_sector r w⟩
  let Cw := (Set.toFinite (hBw.children rw₀ rw₀)).toFinset
  have hv₀_G : v₀.1 ≠ r := fun h ↦ by
    have hw_eq : w = r := (hG.isAncestor_root_iff (o := r)).mp (by simpa [h] using (v₀.2 :
        hG.IsAncestor r w v₀.1))
    exact hv₀ (Subtype.ext (h.trans hw_eq.symm))
  have hp₀_G : ¬ hG.IsAncestor r v₀.1 p₀.1 := fun ha ↦ hp₀ (by
    have hpath : ((hBw.uniquePath rw₀ p₀).map ⟨Subtype.val, fun h ↦ h⟩) =
        hG.uniquePath w p₀.1 :=
      hG.uniquePath_eq_of_isPath (Walk.IsPath.map (fun _ _ h ↦ Subtype.ext h)
        (hBw.uniquePath_isPath _ _))
    have hmem : v₀.1 ∈ ((hG.uniquePath r w).append (hG.uniquePath w p₀.1)).support := by
      rw [hG.uniquePath_append_of_mem_support p₀.2]; exact ha
    rw [Walk.mem_support_append_iff, ← hpath, Walk.support_map, List.mem_map] at hmem
    rcases hmem with h1 | ⟨z, hz, hzv⟩
    · have hv_anc_w : hG.IsAncestor r v₀.1 w := h1
      have hw_anc_v : hG.IsAncestor r w v₀.1 := v₀.2
      exact absurd (Subtype.ext (hG.isAncestor_antisymm hv_anc_w hw_anc_v)) hv₀
    · cases Subtype.ext hzv; exact hz)
  obtain ⟨⟨e_lift, he_lift⟩, hiso_u, hch_u, hchr⟩ := hG.reattach_lift_branchGraph r w hv₀ hp₀
  let H := IsTree.reattachGraph hG hv₀_G hp₀_G
  let hH := IsTree.isTree_reattachGraph hG hv₀_G hp₀_G
  let HB := IsTree.reattachGraph hBw hv₀ hp₀; let hHB := IsTree.isTree_reattachGraph hBw hv₀ hp₀
  let er_HB : (IsTree.isTree_reattachGraph (hG.isTree_branchGraph r w) hv₀ hp₀).branchGraph
      ⟨w, hG.self_mem_sector r w⟩ ⟨w, hG.self_mem_sector r w⟩ ≃g HB :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, hHB.isAncestor_root rw₀ x⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let e_tot : hH.branchGraph r w ≃g HB := e_lift.trans er_HB
  have he0 : e_tot ⟨w, hH.self_mem_sector r w⟩ = rw₀ := by
    dsimp [e_tot]; rw [he_lift]; exact Subtype.ext rfl
  have hNw_eq : ((hH.branchGraph r w).rootedSubtreeCount ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
      (HB.rootedSubtreeCount rw₀ : ℝ) :=
    Nat.cast_inj.mpr (by rw [← he0, ← e_tot.rootedSubtreeCount_eq])
  have hTotw_eq : ((hH.branchGraph r w).rootedSubtreeTotalOrder ⟨w, hH.self_mem_sector r w⟩ : ℝ) =
      (HB.rootedSubtreeTotalOrder rw₀ : ℝ) :=
    Nat.cast_inj.mpr (by rw [← he0, ← e_tot.rootedSubtreeTotalOrder_eq])
  have hx₁_mem : x₁.1 ∈ Cw := (Set.Finite.mem_toFinset _).mpr x₁.2
  have hx₂_mem : x₂.1 ∈ Cw := (Set.Finite.mem_toFinset _).mpr x₂.2
  have hother_val : ∀ c ∈ Cw_rest,
      ((hHB.branchGraph rw₀ c).rootedSubtreeCount ⟨c, hHB.self_mem_sector rw₀ c⟩ : ℝ) =
        ((hBw.branchGraph rw₀ c).rootedSubtreeCount ⟨c, hBw.self_mem_sector rw₀ c⟩ : ℝ) ∧
      branchContrib (hHB.branchGraph rw₀ c) ⟨c, hHB.self_mem_sector rw₀ c⟩ =
        branchContrib (hBw.branchGraph rw₀ c) ⟨c, hBw.self_mem_sector rw₀ c⟩ := by
    intro c hc; obtain ⟨ec, hec0⟩ := hother c hc
    refine ⟨Nat.cast_inj.mpr (by rw [← hec0, ← ec.rootedSubtreeCount_eq]), ?_⟩
    simp only [branchContrib]
    rw [← hec0, ← ec.rootedSubtreeTotalOrder_eq, ← ec.rootedSubtreeCount_eq]
  have hN₁'_rw : ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeCount
      ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ) = N₁' := hN₁'
  have hT₁'_rw : ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeTotalOrder
      ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ) = Tot₁' := hT₁'
  refine ⟨H, hH, hiso_u, hch_u, hchr, ?_, ?_, ⟨e_tot, he0⟩⟩
  · rw [hNw_eq, hP₃]
    rcases hcases with ⟨htag, hch_eq, _, _⟩ | ⟨htag, hch_eq, hN₂, _⟩ |
      ⟨htag, hv_not, hch_eq, hsec_v, hN₂, _⟩
    · simp only [htag, ↓reduceIte]
      have hch_eq' : hHB.children rw₀ rw₀ = hBw.children rw₀ rw₀ \ {x₂.1} := hch_eq
      have hCw' : (Set.toFinite (hHB.children rw₀ rw₀)).toFinset = Cw.erase x₂.1 := by
        ext z; simp [Cw, hch_eq']; tauto
      have hx₁_in : x₁.1 ∈ Cw.erase x₂.1 :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hx_ne, hx₁_mem⟩
      have hprod := hHB.rootedSubtreeCount_eq_prod_children rw₀
      rw [hCw', ← Finset.mul_prod_erase (Cw.erase x₂.1) _ hx₁_in,
        Finset.erase_right_comm, hpair] at hprod
      have hcast : (HB.rootedSubtreeCount rw₀ : ℝ) =
          (1 + ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeCount
            ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ)) *
          ∏ c ∈ Cw_rest,
            (1 + ((hHB.branchGraph rw₀ c).rootedSubtreeCount
              ⟨c, hHB.self_mem_sector rw₀ c⟩ : ℝ)) := by
        exact_mod_cast hprod
      rw [hcast, hN₁'_rw, Finset.prod_congr rfl fun c hc ↦ by rw [(hother_val c hc).1]]
      ring
    · simp only [htag, one_ne_zero, ↓reduceIte]
      have hch_eq' : hHB.children rw₀ rw₀ = hBw.children rw₀ rw₀ := hch_eq
      have hCw' : (Set.toFinite (hHB.children rw₀ rw₀)).toFinset = Cw := by
        ext z; simp [Cw, hch_eq']
      have hx₂_in : x₂.1 ∈ Cw.erase x₁.1 :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hx_ne.symm, hx₂_mem⟩
      have hprod := hHB.rootedSubtreeCount_eq_prod_children rw₀
      rw [hCw', ← Finset.mul_prod_erase Cw _ hx₁_mem,
        ← Finset.mul_prod_erase (Cw.erase x₁.1) _ hx₂_in, hpair] at hprod
      have hN₂_rw : ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeCount
          ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = N₂' := hN₂
      have hcast : (HB.rootedSubtreeCount rw₀ : ℝ) =
          (1 + ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeCount
            ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ)) *
          ((1 + ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeCount
            ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ)) *
            ∏ c ∈ Cw_rest,
              (1 + ((hHB.branchGraph rw₀ c).rootedSubtreeCount
                ⟨c, hHB.self_mem_sector rw₀ c⟩ : ℝ))) := by
        exact_mod_cast hprod
      rw [hcast, hN₁'_rw, hN₂_rw, Finset.prod_congr rfl fun c hc ↦ by rw [(hother_val c hc).1]]
      ring
    · simp only [htag, Fin.reduceEq, ↓reduceIte]
      have hch_eq' : hHB.children rw₀ rw₀ = insert v₀ (hBw.children rw₀ rw₀) := hch_eq
      have hCw' : (Set.toFinite (hHB.children rw₀ rw₀)).toFinset = insert v₀ Cw := by
        ext z; simp [Cw, hch_eq']
      have hx₂_in : x₂.1 ∈ Cw.erase x₁.1 :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hx_ne.symm, hx₂_mem⟩
      have hprod := hHB.rootedSubtreeCount_eq_prod_children rw₀
      rw [hCw', Finset.prod_insert hv_not, ← Finset.mul_prod_erase Cw _ hx₁_mem,
        ← Finset.mul_prod_erase (Cw.erase x₁.1) _ hx₂_in, hpair] at hprod
      have hv_cnt_rw : ((hHB.branchGraph rw₀ v₀).rootedSubtreeCount
          ⟨v₀, hHB.self_mem_sector rw₀ v₀⟩ : ℝ) = 1 :=
        Nat.cast_eq_one.mpr (singleton_branch_values hHB hsec_v).1
      have hN₂_rw : ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeCount
          ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = N₂' := hN₂
      have hcast : (HB.rootedSubtreeCount rw₀ : ℝ) =
          (1 + ((hHB.branchGraph rw₀ v₀).rootedSubtreeCount
            ⟨v₀, hHB.self_mem_sector rw₀ v₀⟩ : ℝ)) *
          ((1 + ((hHB.branchGraph rw₀ x₁.1).rootedSubtreeCount
            ⟨x₁.1, hHB.self_mem_sector rw₀ x₁.1⟩ : ℝ)) *
          ((1 + ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeCount
            ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ)) *
            ∏ c ∈ Cw_rest,
              (1 + ((hHB.branchGraph rw₀ c).rootedSubtreeCount
                ⟨c, hHB.self_mem_sector rw₀ c⟩ : ℝ)))) := by
        exact_mod_cast hprod
      rw [hcast, hv_cnt_rw, hN₁'_rw, hN₂_rw,
        Finset.prod_congr rfl fun c hc ↦ by rw [(hother_val c hc).1]]
      norm_num; ring
  · rw [hTotw_eq, hNw_eq, hS₃, hHB.rootedSubtreeTotalOrder_eq_mul_children rw₀]
    change (HB.rootedSubtreeCount rw₀ : ℝ) * (1 + ∑ c ∈ _,
      branchContrib (hHB.branchGraph rw₀ c) ⟨c, hHB.self_mem_sector rw₀ c⟩) = _
    congr 1
    rcases hcases with ⟨htag, hch_eq, _, _⟩ | ⟨htag, hch_eq, hN₂, hT₂⟩ |
      ⟨htag, hv_not, hch_eq, hsec_v, hN₂, hT₂⟩
    · simp only [htag, ↓reduceIte]
      have hch_eq' : hHB.children rw₀ rw₀ = hBw.children rw₀ rw₀ \ {x₂.1} := hch_eq
      have hCw' : (Set.toFinite (hHB.children rw₀ rw₀)).toFinset = Cw.erase x₂.1 := by
        ext z; simp [Cw, hch_eq']; tauto
      have hx₁_in : x₁.1 ∈ Cw.erase x₂.1 :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hx_ne, hx₁_mem⟩
      rw [hCw', ← Finset.add_sum_erase (Cw.erase x₂.1) _ hx₁_in, Finset.erase_right_comm, hpair,
        Finset.sum_congr rfl fun c hc ↦ (hother_val c hc).2]
      simp only [branchContrib]
      rw [hN₁'_rw, hT₁'_rw]
      ring
    · simp only [htag, one_ne_zero, ↓reduceIte]
      have hch_eq' : hHB.children rw₀ rw₀ = hBw.children rw₀ rw₀ := hch_eq
      have hCw' : (Set.toFinite (hHB.children rw₀ rw₀)).toFinset = Cw := by
        ext z; simp [Cw, hch_eq']
      have hx₂_in : x₂.1 ∈ Cw.erase x₁.1 :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hx_ne.symm, hx₂_mem⟩
      have hN₂_rw : ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeCount
          ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = N₂' := hN₂
      have hT₂_rw : ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeTotalOrder
          ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = Tot₂' := hT₂
      rw [hCw', ← Finset.add_sum_erase Cw _ hx₁_mem,
        ← Finset.add_sum_erase (Cw.erase x₁.1) _ hx₂_in, hpair,
        Finset.sum_congr rfl fun c hc ↦ (hother_val c hc).2]
      simp only [branchContrib]
      rw [hN₁'_rw, hT₁'_rw, hN₂_rw, hT₂_rw]
      ring
    · simp only [htag, Fin.reduceEq, ↓reduceIte]
      have hch_eq' : hHB.children rw₀ rw₀ = insert v₀ (hBw.children rw₀ rw₀) := hch_eq
      have hCw' : (Set.toFinite (hHB.children rw₀ rw₀)).toFinset = insert v₀ Cw := by
        ext z; simp [Cw, hch_eq']
      have hx₂_in : x₂.1 ∈ Cw.erase x₁.1 :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hx_ne.symm, hx₂_mem⟩
      have hv_vals := singleton_branch_values hHB hsec_v
      have hv_cnt_rw : ((hHB.branchGraph rw₀ v₀).rootedSubtreeCount
          ⟨v₀, hHB.self_mem_sector rw₀ v₀⟩ : ℝ) = 1 := Nat.cast_eq_one.mpr hv_vals.1
      have hv_tot_rw : ((hHB.branchGraph rw₀ v₀).rootedSubtreeTotalOrder
          ⟨v₀, hHB.self_mem_sector rw₀ v₀⟩ : ℝ) = 1 := Nat.cast_eq_one.mpr hv_vals.2
      have hN₂_rw : ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeCount
          ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = N₂' := hN₂
      have hT₂_rw : ((hHB.branchGraph rw₀ x₂.1).rootedSubtreeTotalOrder
          ⟨x₂.1, hHB.self_mem_sector rw₀ x₂.1⟩ : ℝ) = Tot₂' := hT₂
      rw [hCw', Finset.sum_insert hv_not, ← Finset.add_sum_erase Cw _ hx₁_mem,
        ← Finset.add_sum_erase (Cw.erase x₁.1) _ hx₂_in, hpair,
        Finset.sum_congr rfl fun c hc ↦ (hother_val c hc).2]
      simp only [branchContrib]
      rw [hv_cnt_rw, hv_tot_rw, hN₁'_rw, hT₁'_rw, hN₂_rw, hT₂_rw]
      norm_num; ring

end BroomPerturbation

end SimpleGraph
