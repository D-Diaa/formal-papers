module

public import PaperLib.Analysis.Vilenkin.FejerKernel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform $L^1$ Bounds for Vilenkin Fejér Kernels

This module proves the uniform $L^1(G_m)$ boundedness of the Fejér kernels $K_n$ on any bounded
Vilenkin group `PaperLib.Vilenkin.Group m` (`∀ k, 2 ≤ m k` and `PaperLib.Vilenkin.IsBounded m`).

## Main declarations

- `Vilenkin.vilenkinSup`: the supremum `R_m = sSup (Set.range m)` of the defining base sequence,
  with `Vilenkin.vilenkinSup_def`, `Vilenkin.le_vilenkinSup`, `Vilenkin.two_le_vilenkinSup`,
  `Vilenkin.vilenkinSup_pos`, `Vilenkin.vilenkinSup_const`, and `Vilenkin.vilenkinSup_const_two`.
- `Vilenkin.integral_norm_sum_range_dirichletKernel_radix_le`: the radix-level $L^1$ estimate
  `∫ x, ‖∑ u ∈ Finset.range (radix m N), dirichletKernel m u x‖ ∂haarMeasure m hm ≤
    (vilenkinSup m : ℝ) * (radix m N : ℝ)`.
- `Vilenkin.integral_norm_sum_range_dirichletKernel_le`: the general $L^1$ estimate
  `∫ x, ‖∑ u ∈ Finset.range n, dirichletKernel m u x‖ ∂haarMeasure m hm ≤
    3 * (vilenkinSup m : ℝ) * (n : ℝ)` for all `n : ℕ`.
- `Vilenkin.integral_norm_fejerKernel_le`, `Vilenkin.bddAbove_integral_norm_fejerKernel`: uniform
  $L^1$ boundedness `∫ x, ‖fejerKernel m n x‖ ∂haarMeasure m hm ≤ 3 * (vilenkinSup m : ℝ)` for
  all `n : ℕ`.
- `Vilenkin.sum_Icc_one_dirichletKernel`, `Vilenkin.integral_norm_sum_Icc_dirichletKernel_le`:
  identification of the 1-indexed Fejér sum `∑ k ∈ Finset.Icc 1 n, dirichletKernel m k x` and its
  normalized $L^1$ bound `(n : ℝ)⁻¹ * ∫ x, ‖∑ k ∈ Finset.Icc 1 n, D_k(x)‖ ≤ 6 * R_m` for `n ≥ 1`.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Vilenkin

open PaperLib.Vilenkin

/-! ### Section 1: Supremum of a bounded Vilenkin base sequence -/

/-- The supremum `R_m = sup_{k ∈ ℕ} m_k` of the defining base sequence `m : ℕ → ℕ`. -/
noncomputable def vilenkinSup (m : ℕ → ℕ) : ℕ :=
  sSup (Set.range m)

/-- Definitional unfolding of `Vilenkin.vilenkinSup`. -/
theorem vilenkinSup_def (m : ℕ → ℕ) : vilenkinSup m = sSup (Set.range m) := by
  rfl

/-- Every base value `m k` is bounded above by `vilenkinSup m` when `m` is bounded. -/
theorem le_vilenkinSup {m : ℕ → ℕ} (hm : IsBounded m) (k : ℕ) : m k ≤ vilenkinSup m :=
  le_csSup hm (Set.mem_range_self k)

/-- On any bounded Vilenkin sequence with `∀ k, 2 ≤ m k`, `2 ≤ vilenkinSup m`. -/
theorem two_le_vilenkinSup {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbd : IsBounded m) :
    2 ≤ vilenkinSup m :=
  le_trans (hm 0) (le_vilenkinSup hbd 0)

/-- On any bounded Vilenkin sequence with `∀ k, 2 ≤ m k`, `0 < vilenkinSup m`. -/
theorem vilenkinSup_pos {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbd : IsBounded m) :
    0 < vilenkinSup m :=
  lt_of_lt_of_le (by omega) (two_le_vilenkinSup hm hbd)

/-- For a constant sequence `fun _ ↦ b`, `vilenkinSup (fun _ ↦ b) = b`. -/
@[simp]
theorem vilenkinSup_const (b : ℕ) : vilenkinSup (fun _ ↦ b) = b := by
  rw [vilenkinSup_def, Set.range_const, csSup_singleton]

/-- Concrete Walsh--Paley supremum value `vilenkinSup (fun _ ↦ 2) = 2`. -/
theorem vilenkinSup_const_two : vilenkinSup (fun _ ↦ 2) = 2 :=
  vilenkinSup_const 2

/-! ### Section 2: Radix-level $L^1$ bound on Dirichlet partial sums -/

private lemma two_mul_sum_range_le (n : ℕ) : 2 * ∑ b ∈ Finset.range n, b ≤ n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    nlinarith

private lemma sum_range_natCast_le (n : ℕ) : ∑ b ∈ Finset.range n, (b : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have hnat : ((2 * ∑ b ∈ Finset.range n, b : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) :=
    Nat.cast_le.2 (two_mul_sum_range_le n)
  push_cast at hnat
  linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 from (sq (n : ℝ)).symm]

private lemma norm_sum_sum_rademacher_le (m : ℕ → ℕ) (N : ℕ) (x : Group m) :
    ‖∑ b ∈ Finset.range (m N), ∑ t ∈ Finset.range b, rademacher m N x ^ t‖ ≤
      (m N : ℝ) ^ 2 / 2 := by
  calc
    ‖∑ b ∈ Finset.range (m N), ∑ t ∈ Finset.range b, rademacher m N x ^ t‖
        ≤ ∑ b ∈ Finset.range (m N), ‖∑ t ∈ Finset.range b, rademacher m N x ^ t‖ :=
      norm_sum_le _ _
    _ ≤ ∑ b ∈ Finset.range (m N), ∑ t ∈ Finset.range b, ‖rademacher m N x ^ t‖ :=
      Finset.sum_le_sum fun b _ ↦ norm_sum_le _ _
    _ = ∑ b ∈ Finset.range (m N), (b : ℝ) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [norm_rademacher]
    _ ≤ (m N : ℝ) ^ 2 / 2 := sum_range_natCast_le (m N)

private lemma norm_sum_rademacher_pow_le (m : ℕ → ℕ) (N k : ℕ) (x : Group m) :
    ‖∑ t ∈ Finset.range k, rademacher m N x ^ t‖ ≤ (k : ℝ) := by
  calc
    ‖∑ t ∈ Finset.range k, rademacher m N x ^ t‖
        ≤ ∑ t ∈ Finset.range k, ‖rademacher m N x ^ t‖ := norm_sum_le _ _
    _ = (k : ℝ) := by simp [norm_rademacher]

private lemma integrable_norm_sum_range_dirichletKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (n : ℕ) :
    Integrable (fun x ↦ ‖∑ u ∈ Finset.range n, dirichletKernel m u x‖) (haarMeasure m hm) :=
  (integrable_finsetSum _ fun u _ ↦ integrable_dirichletKernel m hm u).norm

/-- Radix-level $L^1$ bound on partial sums of Vilenkin Dirichlet kernels:
`∫ x, ‖∑ u < M_N, D_u(x)‖ dμ ≤ R_m * M_N`. -/
theorem integral_norm_sum_range_dirichletKernel_radix_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbd : IsBounded m) (N : ℕ) :
    ∫ x, ‖∑ u ∈ Finset.range (radix m N), dirichletKernel m u x‖ ∂haarMeasure m hm ≤
      (vilenkinSup m : ℝ) * (radix m N : ℝ) := by
  induction N with
  | zero =>
    simp only [radix_zero, Finset.range_one, Finset.sum_singleton, dirichletKernel_zero,
      norm_zero, integral_zero, Nat.cast_one, mul_one]
    exact Nat.cast_nonneg _
  | succ N ih =>
    have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
    let f₁ : Group m → ℂ := fun x ↦
      (radix m N : ℂ) * dirichletKernel m (radix m N) x *
        ∑ b ∈ Finset.range (m N), ∑ t ∈ Finset.range b, rademacher m N x ^ t
    let f₂ : Group m → ℂ := fun x ↦
      (∑ b ∈ Finset.range (m N), rademacher m N x ^ b) *
        ∑ r ∈ Finset.range (radix m N), dirichletKernel m r x
    have hf_eq :
        ∀ x, ∑ u ∈ Finset.range (radix m (N + 1)), dirichletKernel m u x = f₁ x + f₂ x :=
      fun x ↦ sum_dirichletKernel_radix_succ hm N x
    have hf₁_dep : DependsOn (fun x ↦ ‖f₁ x‖) (Finset.range (N + 1)) := by
      intro x y hxy
      have hxyN : ∀ k ∈ (Finset.range N : Set ℕ), x k = y k := fun k hk ↦
        hxy k (Finset.mem_coe.2 (Finset.mem_range.2
          (Nat.lt_succ_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hk)))))
      have hD : dirichletKernel m (radix m N) x = dirichletKernel m (radix m N) y :=
        dependsOn_dirichletKernel hm le_rfl hxyN
      have hr : rademacher m N x = rademacher m N y := dependsOn_rademacher m N hxy
      dsimp only [f₁]
      rw [hD, hr]
    have hf₂_dep : DependsOn (fun x ↦ ‖f₂ x‖) (Finset.range (N + 1)) := by
      intro x y hxy
      have hxyN : ∀ k ∈ (Finset.range N : Set ℕ), x k = y k := fun k hk ↦
        hxy k (Finset.mem_coe.2 (Finset.mem_range.2
          (Nat.lt_succ_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hk)))))
      have hr : rademacher m N x = rademacher m N y := dependsOn_rademacher m N hxy
      have hsum :
          (∑ r ∈ Finset.range (radix m N), dirichletKernel m r x) =
            ∑ r ∈ Finset.range (radix m N), dirichletKernel m r y :=
        Finset.sum_congr rfl fun r hrm ↦
          dependsOn_dirichletKernel hm (Finset.mem_range.1 hrm).le hxyN
      dsimp only [f₂]
      rw [hr, hsum]
    have hint₁ : Integrable (fun x ↦ ‖f₁ x‖) (haarMeasure m hm) :=
      integrable_of_dependsOn_range hm hf₁_dep
    have hint₂ : Integrable (fun x ↦ ‖f₂ x‖) (haarMeasure m hm) :=
      integrable_of_dependsOn_range hm hf₂_dep
    have hsplit :
        ∫ x, ‖∑ u ∈ Finset.range (radix m (N + 1)), dirichletKernel m u x‖ ∂haarMeasure m hm ≤
          (∫ x, ‖f₁ x‖ ∂haarMeasure m hm) + ∫ x, ‖f₂ x‖ ∂haarMeasure m hm := by
      calc
        ∫ x, ‖∑ u ∈ Finset.range (radix m (N + 1)), dirichletKernel m u x‖ ∂haarMeasure m hm
            ≤ ∫ x, ‖f₁ x‖ + ‖f₂ x‖ ∂haarMeasure m hm := by
          refine integral_mono (integrable_norm_sum_range_dirichletKernel hm _)
            (hint₁.add hint₂) fun x ↦ ?_
          rw [hf_eq x]
          exact norm_add_le _ _
        _ = (∫ x, ‖f₁ x‖ ∂haarMeasure m hm) + ∫ x, ‖f₂ x‖ ∂haarMeasure m hm :=
          integral_add hint₁ hint₂
    have hf₁_pt :
        ∀ x, ‖f₁ x‖ ≤
          (radix m N : ℝ) * ((m N : ℝ) ^ 2 / 2) * ‖dirichletKernel m (radix m N) x‖ := by
      intro x
      dsimp only [f₁]
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      calc
        (radix m N : ℝ) * ‖dirichletKernel m (radix m N) x‖ *
            ‖∑ b ∈ Finset.range (m N), ∑ t ∈ Finset.range b, rademacher m N x ^ t‖
            ≤ (radix m N : ℝ) * ‖dirichletKernel m (radix m N) x‖ * ((m N : ℝ) ^ 2 / 2) := by
          gcongr
          exact norm_sum_sum_rademacher_le m N x
        _ = (radix m N : ℝ) * ((m N : ℝ) ^ 2 / 2) * ‖dirichletKernel m (radix m N) x‖ := by
          ring
    have hf₁_int :
        ∫ x, ‖f₁ x‖ ∂haarMeasure m hm ≤
          ((vilenkinSup m : ℝ) / 2) * (radix m (N + 1) : ℝ) := by
      have hint_D :
          Integrable (fun x ↦
            (radix m N : ℝ) * ((m N : ℝ) ^ 2 / 2) * ‖dirichletKernel m (radix m N) x‖)
            (haarMeasure m hm) :=
        (integrable_dirichletKernel m hm (radix m N)).norm.const_mul _
      have hm_le : (m N : ℝ) ≤ (vilenkinSup m : ℝ) := Nat.cast_le.2 (le_vilenkinSup hbd N)
      calc
        ∫ x, ‖f₁ x‖ ∂haarMeasure m hm
            ≤ ∫ x, (radix m N : ℝ) * ((m N : ℝ) ^ 2 / 2) *
                ‖dirichletKernel m (radix m N) x‖ ∂haarMeasure m hm :=
          integral_mono hint₁ hint_D hf₁_pt
        _ = (radix m N : ℝ) * ((m N : ℝ) ^ 2 / 2) *
              ∫ x, ‖dirichletKernel m (radix m N) x‖ ∂haarMeasure m hm :=
          integral_const_mul _ _
        _ = (radix m N : ℝ) * ((m N : ℝ) ^ 2 / 2) := by
          rw [integral_norm_dirichletKernel_radix hm N, mul_one]
        _ = ((m N : ℝ) / 2) * ((m N : ℝ) * (radix m N : ℝ)) := by ring
        _ = ((m N : ℝ) / 2) * (radix m (N + 1) : ℝ) := by
          rw [radix_succ, Nat.cast_mul]
        _ ≤ ((vilenkinSup m : ℝ) / 2) * (radix m (N + 1) : ℝ) := by gcongr
    have hf₂_int_eq :
        ∫ x, ‖f₂ x‖ ∂haarMeasure m hm =
          ∫ x, ‖∑ r ∈ Finset.range (radix m N), dirichletKernel m r x‖ ∂haarMeasure m hm := by
      let _ : NeZero (m N) := ⟨Nat.ne_of_gt (hmpos N)⟩
      rw [integral_eq_sum_zmod_succ_of_dependsOn_range hm hf₂_dep, smul_eq_mul]
      have hterm_ne :
          ∀ a : ZMod (m N), a ≠ 0 →
            ∫ x, ‖f₂ (Function.update x N a)‖ ∂haarMeasure m hm = 0 := by
        intro a ha
        have hzero : ∀ x : Group m, ‖f₂ (Function.update x N a)‖ = 0 := fun x ↦ by
          have hxn : (Function.update x N a) N ≠ 0 := by
            simpa [Function.update_self] using ha
          have hsum0 := sum_range_rademacher_eq_zero_of_ne (hmpos N) hxn
          dsimp only [f₂]
          rw [hsum0, zero_mul, norm_zero]
        simp_rw [hzero, integral_zero]
      have hterm_zero :
          ∫ x, ‖f₂ (Function.update x N (0 : ZMod (m N)))‖ ∂haarMeasure m hm =
            (m N : ℝ) *
              ∫ x, ‖∑ r ∈ Finset.range (radix m N), dirichletKernel m r x‖ ∂haarMeasure m hm := by
        have hpt :
            ∀ x : Group m,
              ‖f₂ (Function.update x N (0 : ZMod (m N)))‖ =
                (m N : ℝ) * ‖∑ r ∈ Finset.range (radix m N), dirichletKernel m r x‖ := fun x ↦ by
          have hrad : rademacher m N (Function.update x N (0 : ZMod (m N))) = 1 := by
            rw [rademacher_def, Function.update_self, ZMod.val_zero]
            simp
          have hsumD :
              (∑ r ∈ Finset.range (radix m N), dirichletKernel m r (Function.update x N 0)) =
                ∑ r ∈ Finset.range (radix m N), dirichletKernel m r x := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            refine dependsOn_dirichletKernel hm (Finset.mem_range.1 hr).le fun k hk ↦ ?_
            exact Function.update_of_ne
              (Finset.mem_range.1 (Finset.mem_coe.1 hk)).ne _ x
          dsimp only [f₂]
          rw [hrad, hsumD]
          simp
        simp_rw [hpt]
        exact integral_const_mul _ _
      rw [Finset.sum_eq_single (0 : ZMod (m N)) (fun a _ ha ↦ hterm_ne a ha)
        (fun h ↦ absurd (Finset.mem_univ _) h), hterm_zero, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (hmpos N).ne'), one_mul]
    have hf₂_int :
        ∫ x, ‖f₂ x‖ ∂haarMeasure m hm ≤
          ((vilenkinSup m : ℝ) / 2) * (radix m (N + 1) : ℝ) := by
      have h2m : (2 : ℝ) * (radix m N : ℝ) ≤ (radix m (N + 1) : ℝ) := by
        have hnat : 2 * radix m N ≤ radix m (N + 1) := by
          rw [radix_succ]
          exact Nat.mul_le_mul_right _ (hm N)
        have hreal : ((2 * radix m N : ℕ) : ℝ) ≤ ((radix m (N + 1) : ℕ) : ℝ) :=
          Nat.cast_le.2 hnat
        push_cast at hreal
        exact hreal
      calc
        ∫ x, ‖f₂ x‖ ∂haarMeasure m hm
            = ∫ x, ‖∑ r ∈ Finset.range (radix m N), dirichletKernel m r x‖
                ∂haarMeasure m hm := hf₂_int_eq
        _ ≤ (vilenkinSup m : ℝ) * (radix m N : ℝ) := ih
        _ ≤ (vilenkinSup m : ℝ) * ((radix m (N + 1) : ℝ) / 2) := by
          gcongr
          linarith
        _ = ((vilenkinSup m : ℝ) / 2) * (radix m (N + 1) : ℝ) := by ring
    linarith

/-! ### Section 3: General $L^1$ bound on Dirichlet partial sums -/

private lemma sum_range_mul_blocks {α : Type*} [AddCommMonoid α] (f : ℕ → α) (q M : ℕ) :
    ∑ u ∈ Finset.range (q * M), f u =
      ∑ b ∈ Finset.range q, ∑ v ∈ Finset.range M, f (v + b * M) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [add_comm]

private lemma dirichletKernel_add_mul_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {v b N : ℕ}
    (hv : v < radix m N) (hb : b < m N) (x : Group m) :
    dirichletKernel m (v + b * radix m N) x =
      dirichletKernel m (radix m N) x * ∑ t ∈ Finset.range b, rademacher m N x ^ t +
        rademacher m N x ^ b * dirichletKernel m v x := by
  rw [add_comm v (b * radix m N), dirichletKernel_def, Finset.sum_range_add, ← dirichletKernel_def,
    dirichletKernel_mul_radix hm hb.le x]
  congr 1
  rw [dirichletKernel_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [add_comm (b * radix m N) j,
    vilenkinFun_add_mul_radix hm (lt_trans (Finset.mem_range.1 hj) hv) hb x]

private lemma sum_range_dirichletKernel_block_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {b N : ℕ}
    (hb : b < m N) (x : Group m) :
    ∑ v ∈ Finset.range (radix m N), dirichletKernel m (v + b * radix m N) x =
      (radix m N : ℂ) * dirichletKernel m (radix m N) x *
          ∑ t ∈ Finset.range b, rademacher m N x ^ t +
        rademacher m N x ^ b * ∑ v ∈ Finset.range (radix m N), dirichletKernel m v x := by
  have hpt :
      ∀ v ∈ Finset.range (radix m N),
        dirichletKernel m (v + b * radix m N) x =
          dirichletKernel m (radix m N) x * ∑ t ∈ Finset.range b, rademacher m N x ^ t +
            rademacher m N x ^ b * dirichletKernel m v x := fun v hv ↦
    dirichletKernel_add_mul_radix hm (Finset.mem_range.1 hv) hb x
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

private lemma norm_sum_range_dirichletKernel_mul_radix_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbd : IsBounded m) {q N : ℕ} (hq : q ≤ m N) (x : Group m) :
    ‖∑ u ∈ Finset.range (q * radix m N), dirichletKernel m u x‖ ≤
      (q : ℝ) * ((vilenkinSup m : ℝ) * (radix m N : ℝ) * ‖dirichletKernel m (radix m N) x‖ +
        ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖) := by
  rw [sum_range_mul_blocks _ q (radix m N)]
  calc
    ‖∑ b ∈ Finset.range q,
        ∑ v ∈ Finset.range (radix m N), dirichletKernel m (v + b * radix m N) x‖
        ≤ ∑ b ∈ Finset.range q,
            ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m (v + b * radix m N) x‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.range q,
          ((vilenkinSup m : ℝ) * (radix m N : ℝ) * ‖dirichletKernel m (radix m N) x‖ +
            ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖) := by
      refine Finset.sum_le_sum fun b hb ↦ ?_
      have hb_lt : b < m N := lt_of_lt_of_le (Finset.mem_range.1 hb) hq
      have hb_sup : (b : ℝ) ≤ (vilenkinSup m : ℝ) :=
        Nat.cast_le.2 (le_trans hb_lt.le (le_vilenkinSup hbd N))
      rw [sum_range_dirichletKernel_block_eq hm hb_lt x]
      calc
        ‖(radix m N : ℂ) * dirichletKernel m (radix m N) x *
              (∑ t ∈ Finset.range b, rademacher m N x ^ t) +
            rademacher m N x ^ b * ∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖
            ≤ ‖(radix m N : ℂ) * dirichletKernel m (radix m N) x *
                  ∑ t ∈ Finset.range b, rademacher m N x ^ t‖ +
                ‖rademacher m N x ^ b *
                  ∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖ :=
          norm_add_le _ _
        _ ≤ (radix m N : ℝ) * ‖dirichletKernel m (radix m N) x‖ * (b : ℝ) +
              ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_mul, norm_pow, norm_rademacher,
            one_pow, one_mul]
          gcongr
          exact norm_sum_rademacher_pow_le m N b x
        _ ≤ (vilenkinSup m : ℝ) * (radix m N : ℝ) * ‖dirichletKernel m (radix m N) x‖ +
              ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖ := by
          have h1 :
              (radix m N : ℝ) * ‖dirichletKernel m (radix m N) x‖ * (b : ℝ) ≤
                (radix m N : ℝ) * ‖dirichletKernel m (radix m N) x‖ * (vilenkinSup m : ℝ) := by
            gcongr
          linarith
    _ = (q : ℝ) * ((vilenkinSup m : ℝ) * (radix m N : ℝ) * ‖dirichletKernel m (radix m N) x‖ +
          ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_range_dirichletKernel_tail_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {q r N : ℕ}
    (hq : q < m N) (hr : r ≤ radix m N) (x : Group m) :
    ∑ j ∈ Finset.range r, dirichletKernel m (q * radix m N + j) x =
      (r : ℂ) * dirichletKernel m (q * radix m N) x +
        rademacher m N x ^ q * ∑ j ∈ Finset.range r, dirichletKernel m j x := by
  have hpt :
      ∀ j ∈ Finset.range r,
        dirichletKernel m (q * radix m N + j) x =
          dirichletKernel m (q * radix m N) x + rademacher m N x ^ q * dirichletKernel m j x := by
    intro j hj
    have hj_lt : j < radix m N := lt_of_lt_of_le (Finset.mem_range.1 hj) hr
    rw [add_comm (q * radix m N) j, dirichletKernel_add_mul_radix hm hj_lt hq x,
      ← dirichletKernel_mul_radix hm hq.le x]
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]

private lemma integral_norm_sum_range_dirichletKernel_lt_radix {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbd : IsBounded m) :
    ∀ N n, n < radix m N →
      ∫ x, ‖∑ u ∈ Finset.range n, dirichletKernel m u x‖ ∂haarMeasure m hm ≤
        3 * (vilenkinSup m : ℝ) * (n : ℝ)
  | 0, n, hn => by
    rw [radix_zero] at hn
    obtain rfl : n = 0 := by omega
    simp
  | N + 1, n, hn => by
    have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by omega) (hm k)
    have hMpos : 0 < radix m N := radix_pos hmpos N
    rw [radix_succ] at hn
    set q := n / radix m N
    set r := n % radix m N
    have hq : q < m N := (Nat.div_lt_iff_lt_mul hMpos).2 hn
    have hr : r < radix m N := Nat.mod_lt n hMpos
    have hqr : q * radix m N + r = n := by
      dsimp only [q, r]
      rw [mul_comm]
      exact Nat.div_add_mod n (radix m N)
    by_cases hq0 : q = 0
    · have hnr : n = r := by rw [← hqr, hq0, zero_mul, zero_add]
      rw [hnr]
      exact integral_norm_sum_range_dirichletKernel_lt_radix hm hbd N r hr
    · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
      have hsplit :
          ∀ x : Group m,
            ∑ u ∈ Finset.range n, dirichletKernel m u x =
              (∑ u ∈ Finset.range (q * radix m N), dirichletKernel m u x) +
                ∑ j ∈ Finset.range r, dirichletKernel m (q * radix m N + j) x := fun x ↦ by
        rw [← hqr, Finset.sum_range_add]
      have hblock_pt :
          ∀ x : Group m,
            ‖∑ u ∈ Finset.range (q * radix m N), dirichletKernel m u x‖ ≤
              (q : ℝ) * ((vilenkinSup m : ℝ) * (radix m N : ℝ) *
                  ‖dirichletKernel m (radix m N) x‖ +
                ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖) := fun x ↦
        norm_sum_range_dirichletKernel_mul_radix_le hm hbd hq.le x
      have hint_D : Integrable (fun x ↦ ‖dirichletKernel m (radix m N) x‖) (haarMeasure m hm) :=
        (integrable_dirichletKernel m hm (radix m N)).norm
      have hint_S :
          Integrable (fun x ↦ ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖)
            (haarMeasure m hm) :=
        integrable_norm_sum_range_dirichletKernel hm (radix m N)
      have hblock_int :
          ∫ x, ‖∑ u ∈ Finset.range (q * radix m N), dirichletKernel m u x‖ ∂haarMeasure m hm ≤
            2 * (vilenkinSup m : ℝ) * ((q : ℝ) * (radix m N : ℝ)) := by
        have hint_rhs :
            Integrable (fun x ↦
              (q : ℝ) * ((vilenkinSup m : ℝ) * (radix m N : ℝ) *
                  ‖dirichletKernel m (radix m N) x‖ +
                ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖))
              (haarMeasure m hm) :=
          ((hint_D.const_mul _).add hint_S).const_mul _
        calc
          ∫ x, ‖∑ u ∈ Finset.range (q * radix m N), dirichletKernel m u x‖ ∂haarMeasure m hm
              ≤ ∫ x, (q : ℝ) * ((vilenkinSup m : ℝ) * (radix m N : ℝ) *
                    ‖dirichletKernel m (radix m N) x‖ +
                  ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖)
                  ∂haarMeasure m hm :=
            integral_mono (integrable_norm_sum_range_dirichletKernel hm _) hint_rhs hblock_pt
          _ = (q : ℝ) * ((vilenkinSup m : ℝ) * (radix m N : ℝ) *
                  ∫ x, ‖dirichletKernel m (radix m N) x‖ ∂haarMeasure m hm +
                ∫ x, ‖∑ v ∈ Finset.range (radix m N), dirichletKernel m v x‖
                  ∂haarMeasure m hm) := by
            rw [integral_const_mul, integral_add (hint_D.const_mul _) hint_S, integral_const_mul]
          _ ≤ (q : ℝ) * ((vilenkinSup m : ℝ) * (radix m N : ℝ) * 1 +
                (vilenkinSup m : ℝ) * (radix m N : ℝ)) := by
            rw [integral_norm_dirichletKernel_radix hm N]
            gcongr
            exact integral_norm_sum_range_dirichletKernel_radix_le hm hbd N
          _ = 2 * (vilenkinSup m : ℝ) * ((q : ℝ) * (radix m N : ℝ)) := by ring
      have htail_pt :
          ∀ x : Group m,
            ‖∑ j ∈ Finset.range r, dirichletKernel m (q * radix m N + j) x‖ ≤
              (r : ℝ) * (vilenkinSup m : ℝ) * ‖dirichletKernel m (radix m N) x‖ +
                ‖∑ j ∈ Finset.range r, dirichletKernel m j x‖ := fun x ↦ by
        rw [sum_range_dirichletKernel_tail_eq hm hq hr.le x]
        have hq_sup : (q : ℝ) ≤ (vilenkinSup m : ℝ) :=
          Nat.cast_le.2 (le_trans hq.le (le_vilenkinSup hbd N))
        have hDq :
            ‖dirichletKernel m (q * radix m N) x‖ ≤
              (vilenkinSup m : ℝ) * ‖dirichletKernel m (radix m N) x‖ := by
          rw [dirichletKernel_mul_radix hm hq.le x, norm_mul]
          calc
            ‖dirichletKernel m (radix m N) x‖ * ‖∑ k ∈ Finset.range q, rademacher m N x ^ k‖
                ≤ ‖dirichletKernel m (radix m N) x‖ * (q : ℝ) := by
              gcongr
              exact norm_sum_rademacher_pow_le m N q x
            _ ≤ ‖dirichletKernel m (radix m N) x‖ * (vilenkinSup m : ℝ) := by gcongr
            _ = (vilenkinSup m : ℝ) * ‖dirichletKernel m (radix m N) x‖ := mul_comm _ _
        calc
          ‖(r : ℂ) * dirichletKernel m (q * radix m N) x +
                rademacher m N x ^ q * ∑ j ∈ Finset.range r, dirichletKernel m j x‖
              ≤ ‖(r : ℂ) * dirichletKernel m (q * radix m N) x‖ +
                  ‖rademacher m N x ^ q * ∑ j ∈ Finset.range r, dirichletKernel m j x‖ :=
            norm_add_le _ _
          _ = (r : ℝ) * ‖dirichletKernel m (q * radix m N) x‖ +
                ‖∑ j ∈ Finset.range r, dirichletKernel m j x‖ := by
            rw [norm_mul, Complex.norm_natCast, norm_mul, norm_pow, norm_rademacher, one_pow,
              one_mul]
          _ ≤ (r : ℝ) * ((vilenkinSup m : ℝ) * ‖dirichletKernel m (radix m N) x‖) +
                ‖∑ j ∈ Finset.range r, dirichletKernel m j x‖ := by gcongr
          _ = (r : ℝ) * (vilenkinSup m : ℝ) * ‖dirichletKernel m (radix m N) x‖ +
                ‖∑ j ∈ Finset.range r, dirichletKernel m j x‖ := by ring
      have hint_tail_fun :
          Integrable (fun x ↦ ‖∑ j ∈ Finset.range r, dirichletKernel m (q * radix m N + j) x‖)
            (haarMeasure m hm) :=
        (integrable_finsetSum _ fun j _ ↦ integrable_dirichletKernel m hm _).norm
      have hint_Sr :
          Integrable (fun x ↦ ‖∑ j ∈ Finset.range r, dirichletKernel m j x‖) (haarMeasure m hm) :=
        integrable_norm_sum_range_dirichletKernel hm r
      have htail_int :
          ∫ x, ‖∑ j ∈ Finset.range r, dirichletKernel m (q * radix m N + j) x‖ ∂haarMeasure m hm ≤
            (vilenkinSup m : ℝ) * (r : ℝ) + 3 * (vilenkinSup m : ℝ) * (r : ℝ) := by
        calc
          ∫ x, ‖∑ j ∈ Finset.range r, dirichletKernel m (q * radix m N + j) x‖ ∂haarMeasure m hm
              ≤ ∫ x, (r : ℝ) * (vilenkinSup m : ℝ) * ‖dirichletKernel m (radix m N) x‖ +
                  ‖∑ j ∈ Finset.range r, dirichletKernel m j x‖ ∂haarMeasure m hm :=
            integral_mono hint_tail_fun ((hint_D.const_mul _).add hint_Sr) htail_pt
          _ = (r : ℝ) * (vilenkinSup m : ℝ) *
                  ∫ x, ‖dirichletKernel m (radix m N) x‖ ∂haarMeasure m hm +
                ∫ x, ‖∑ j ∈ Finset.range r, dirichletKernel m j x‖ ∂haarMeasure m hm := by
            rw [integral_add (hint_D.const_mul _) hint_Sr, integral_const_mul]
          _ ≤ (r : ℝ) * (vilenkinSup m : ℝ) * 1 + 3 * (vilenkinSup m : ℝ) * (r : ℝ) := by
            rw [integral_norm_dirichletKernel_radix hm N]
            gcongr
            exact integral_norm_sum_range_dirichletKernel_lt_radix hm hbd N r hr
          _ = (vilenkinSup m : ℝ) * (r : ℝ) + 3 * (vilenkinSup m : ℝ) * (r : ℝ) := by ring
      have hr_le_qM : (r : ℝ) ≤ (q : ℝ) * (radix m N : ℝ) := by
        have hnat : r ≤ q * radix m N := le_trans hr.le (Nat.le_mul_of_pos_left _ hq1)
        have hreal : ((r : ℕ) : ℝ) ≤ ((q * radix m N : ℕ) : ℝ) := Nat.cast_le.2 hnat
        push_cast at hreal
        exact hreal
      have hn_real : (n : ℝ) = (q : ℝ) * (radix m N : ℝ) + (r : ℝ) := by
        have h : ((q * radix m N + r : ℕ) : ℝ) = (n : ℝ) := by rw [hqr]
        push_cast at h
        exact h.symm
      have hint_block_fun :
          Integrable (fun x ↦ ‖∑ u ∈ Finset.range (q * radix m N), dirichletKernel m u x‖)
            (haarMeasure m hm) :=
        integrable_norm_sum_range_dirichletKernel hm _
      calc
        ∫ x, ‖∑ u ∈ Finset.range n, dirichletKernel m u x‖ ∂haarMeasure m hm
            ≤ ∫ x, ‖∑ u ∈ Finset.range (q * radix m N), dirichletKernel m u x‖ +
                ‖∑ j ∈ Finset.range r, dirichletKernel m (q * radix m N + j) x‖
                ∂haarMeasure m hm := by
          refine integral_mono (integrable_norm_sum_range_dirichletKernel hm n)
            (hint_block_fun.add hint_tail_fun) fun x ↦ ?_
          rw [hsplit x]
          exact norm_add_le _ _
        _ = (∫ x, ‖∑ u ∈ Finset.range (q * radix m N), dirichletKernel m u x‖
                ∂haarMeasure m hm) +
              ∫ x, ‖∑ j ∈ Finset.range r, dirichletKernel m (q * radix m N + j) x‖
                ∂haarMeasure m hm :=
          integral_add hint_block_fun hint_tail_fun
        _ ≤ 2 * (vilenkinSup m : ℝ) * ((q : ℝ) * (radix m N : ℝ)) +
              ((vilenkinSup m : ℝ) * (r : ℝ) + 3 * (vilenkinSup m : ℝ) * (r : ℝ)) :=
          add_le_add hblock_int htail_int
        _ ≤ 2 * (vilenkinSup m : ℝ) * ((q : ℝ) * (radix m N : ℝ)) +
              ((vilenkinSup m : ℝ) * ((q : ℝ) * (radix m N : ℝ)) +
                3 * (vilenkinSup m : ℝ) * (r : ℝ)) := by
          gcongr
        _ = 3 * (vilenkinSup m : ℝ) * ((q : ℝ) * (radix m N : ℝ) + (r : ℝ)) := by ring
        _ = 3 * (vilenkinSup m : ℝ) * (n : ℝ) := by rw [hn_real]

/-- General $L^1$ bound on partial sums of Vilenkin Dirichlet kernels:
`∫ x, ‖∑ u < n, D_u(x)‖ dμ ≤ 3 * R_m * n` for all `n : ℕ`. -/
theorem integral_norm_sum_range_dirichletKernel_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbd : IsBounded m) (n : ℕ) :
    ∫ x, ‖∑ u ∈ Finset.range n, dirichletKernel m u x‖ ∂haarMeasure m hm ≤
      3 * (vilenkinSup m : ℝ) * (n : ℝ) := by
  have hn : n < radix m n :=
    lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2)) (two_pow_le_radix hm n)
  exact integral_norm_sum_range_dirichletKernel_lt_radix hm hbd n n hn

/-! ### Section 4: Uniform $L^1$ bounds for Fejér kernels -/

/-- Uniform $L^1$ bound for the Vilenkin Fejér kernels on any bounded Vilenkin group:
`∫ x, ‖fejerKernel m n x‖ ∂haarMeasure m hm ≤ 3 * (vilenkinSup m : ℝ)` for all `n : ℕ`. -/
theorem integral_norm_fejerKernel_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbd : IsBounded m)
    (n : ℕ) :
    ∫ x, ‖fejerKernel m n x‖ ∂haarMeasure m hm ≤ 3 * (vilenkinSup m : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [fejerKernel_zero, norm_zero, integral_zero]
    positivity
  · have hpt :
        ∀ x : Group m,
          ‖fejerKernel m n x‖ =
            (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.range n, dirichletKernel m k x‖ := fun x ↦ by
      rw [fejerKernel_def, norm_mul, norm_inv, Complex.norm_natCast]
    simp_rw [hpt, integral_const_mul]
    have hsum := integral_norm_sum_range_dirichletKernel_le hm hbd n
    calc
      (n : ℝ)⁻¹ * ∫ x, ‖∑ k ∈ Finset.range n, dirichletKernel m k x‖ ∂haarMeasure m hm
          ≤ (n : ℝ)⁻¹ * (3 * (vilenkinSup m : ℝ) * (n : ℝ)) := by gcongr
      _ = 3 * (vilenkinSup m : ℝ) := by
        rw [mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), mul_one]

/-- The sequence of $L^1(G_m)$ norms of `fejerKernel m n` is bounded above. -/
theorem bddAbove_integral_norm_fejerKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbd : IsBounded m) :
    BddAbove (Set.range fun n : ℕ ↦ ∫ x, ‖fejerKernel m n x‖ ∂haarMeasure m hm) :=
  ⟨3 * (vilenkinSup m : ℝ), fun _ ⟨n, hn⟩ ↦ hn ▸ integral_norm_fejerKernel_le hm hbd n⟩

/-- Equivalence between the 1-indexed Fejér sum `∑ k ∈ Finset.Icc 1 n, dirichletKernel m k x`
and `∑ k ∈ Finset.range (n + 1), dirichletKernel m k x`. -/
theorem sum_Icc_one_dirichletKernel (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    ∑ k ∈ Finset.Icc 1 n, dirichletKernel m k x =
      ∑ k ∈ Finset.range (n + 1), dirichletKernel m k x := by
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), dirichletKernel_zero, zero_add]

/-- Uniform $L^1$ bound for the normalized 1-indexed Fejér sum: for all `n ≥ 1`,
`(n : ℝ)⁻¹ * ∫ x, ‖∑ k ∈ Finset.Icc 1 n, dirichletKernel m k x‖ ∂haarMeasure m hm ≤
  6 * (vilenkinSup m : ℝ)`. -/
theorem integral_norm_sum_Icc_dirichletKernel_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbd : IsBounded m) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ)⁻¹ * ∫ x, ‖∑ k ∈ Finset.Icc 1 n, dirichletKernel m k x‖ ∂haarMeasure m hm ≤
      6 * (vilenkinSup m : ℝ) := by
  have hsum :
      ∫ x, ‖∑ k ∈ Finset.Icc 1 n, dirichletKernel m k x‖ ∂haarMeasure m hm ≤
        3 * (vilenkinSup m : ℝ) * ((n : ℝ) + 1) := by
    simp_rw [sum_Icc_one_dirichletKernel]
    simpa [Nat.cast_add, Nat.cast_one] using
      integral_norm_sum_range_dirichletKernel_le hm hbd (n + 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
  have hratio : (n : ℝ)⁻¹ * ((n : ℝ) + 1) ≤ 2 := by
    rw [inv_mul_le_iff₀ hn_pos]
    linarith
  calc
    (n : ℝ)⁻¹ * ∫ x, ‖∑ k ∈ Finset.Icc 1 n, dirichletKernel m k x‖ ∂haarMeasure m hm
        ≤ (n : ℝ)⁻¹ * (3 * (vilenkinSup m : ℝ) * ((n : ℝ) + 1)) := by gcongr
    _ = 3 * (vilenkinSup m : ℝ) * ((n : ℝ)⁻¹ * ((n : ℝ) + 1)) := by ring
    _ ≤ 3 * (vilenkinSup m : ℝ) * 2 := by gcongr
    _ = 6 * (vilenkinSup m : ℝ) := by ring

end Vilenkin
