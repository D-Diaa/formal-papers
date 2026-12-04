module

public import PaperLib.Analysis.Sobolev.BinaryTreeExtension

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Sobolev Extension Bounds on Radially Symmetric Binary Trees

This module proves the uniform $L^{1,p}$ energy and seminorm extension theorem for the
Fefferman--Klartag linear extension operator `BinaryTreeSobolev.linearExtensionOp` on radially
symmetric weighted full binary trees of finite depth `N` (Fefferman--Klartag, *Adv. Nonlinear
Stud.* 23(1), 2023, 20220075), unconditionally under standard Lean axioms for all `p > 1`.

## Main declarations

* `BinaryTreeSobolev.linearExtensionOp_energy_le`: for every `p > 1`, there exists `C > 0`
  depending only on `p` such that `energy w p (linearExtensionOp w p φ) ≤ C * energy w p Φ` for
  all `N`, all positive radial weights `w : Fin N → ℝ`, all boundary functions `φ`, and all
  extensions `Φ` agreeing with `φ` on `leafEmbedding`.
* `BinaryTreeSobolev.linearExtensionOp_seminorm_le`: corresponding uniform $L^{1,p}$ seminorm
  bound `seminorm w p (linearExtensionOp w p φ) ≤ C * seminorm w p Φ` with `C` depending only
  on `p > 1`.
* `BinaryTreeSobolev.exists_linear_extension_op`: existence of a uniformly bounded linear
  extension operator for weighted binary-tree $L^{1,p}$ spaces for all `p > 1`.
-/

@[expose] public section

namespace BinaryTreeSobolev

private theorem leafEmbedding_def {α : Type*} {N : ℕ} (z : Fin N → α) :
    leafEmbedding z = ⟨Fin.last N, z⟩ := rfl

private theorem restrictWord_def {α : Type*} {N m : ℕ} (hm : m ≤ N) (z : Fin N → α) :
    restrictWord hm z = fun i ↦ z (i.castLE hm) := rfl

private theorem appendWord_def {α : Type*} {N k : ℕ} (hk : k ≤ N) (u : Fin k → α)
    (z : Fin (N - k) → α) :
    appendWord hk u z = fun i ↦ if hi : i.1 < k then u ⟨i.1, hi⟩ else z ⟨i.1 - k, by omega⟩ := rfl

private theorem leafAverage_def {α : Type*} [Fintype α] {N k : ℕ} (hk : k ≤ N)
    (φ : (Fin N → α) → ℝ) (u : Fin k → α) :
    leafAverage hk φ u =
      (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) * ∑ z : Fin (N - k) → α, φ (appendWord hk u z) := rfl

private theorem energy_def {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (Φ : Vertex α N → ℝ) :
    energy w p Φ = ∑ k : Fin N, w k * ∑ u : Fin (k.1 + 1) → α,
      |Φ ⟨k.castSucc, parentWord u⟩ - Φ ⟨k.succ, u⟩| ^ p := rfl

private theorem seminorm_def {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (Φ : Vertex α N → ℝ) :
    seminorm w p Φ = (energy w p Φ) ^ (1 / p) := rfl

private theorem leafStepDiff_def {α : Type*} [Fintype α] {N : ℕ}
    (φ : (Fin N → α) → ℝ) {m : ℕ} (hm : m < N) (u : Fin (m + 1) → α) :
    leafStepDiff φ hm u = leafAverage hm φ u - leafAverage (Nat.le_of_lt hm) φ (parentWord u) := rfl

private theorem seriesRes_def {N : ℕ} (w : Fin N → ℝ) (p : ℝ) (k : Fin N) :
    seriesRes w p k = (w k) ^ (-dualExponent p) + effRes w p k.succ := rfl

/-! ### 1. Dyadic-Rescaled Series Resistances and Tail Bounds -/

private noncomputable def scaledResTerm {N : ℕ} (w : Fin N → ℝ) (p : ℝ) (k : Fin N) : ℝ :=
  (2 : ℝ) ^ (-((k.1 : ℕ) : ℝ) * dualExponent p) * (w k) ^ (-dualExponent p)

private noncomputable def scaledSeriesRes {N : ℕ} (w : Fin N → ℝ) (p : ℝ) (k : Fin N) : ℝ :=
  (2 : ℝ) ^ (-((k.1 : ℕ) : ℝ) * dualExponent p) * seriesRes w p k

private theorem scaledResTerm_pos {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (k : Fin N) : 0 < scaledResTerm w p k :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (hw k) _)

private theorem scaledSeriesRes_pos {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (k : Fin N) : 0 < scaledSeriesRes w p k :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (seriesRes_pos hw p k)

private theorem scaledSeriesRes_succ {N : ℕ} (w : Fin N → ℝ) (p : ℝ) {k : ℕ} (hk : k + 1 < N) :
    scaledSeriesRes w p ⟨k, by omega⟩ =
      scaledResTerm w p ⟨k, by omega⟩ + scaledSeriesRes w p ⟨k + 1, hk⟩ := by
  let k0 : Fin N := ⟨k, by omega⟩
  let k1 : Fin N := ⟨k + 1, hk⟩
  have hcast : k0.succ = k1.castSucc := rfl
  dsimp only [scaledSeriesRes, scaledResTerm]
  rw [seriesRes_def, hcast, effRes_castSucc, mul_add]
  congr 1
  rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
  congr 2; rw [Nat.cast_add, Nat.cast_one]; ring

private theorem scaledSeriesRes_anti {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b < N),
      scaledSeriesRes w p ⟨b, hb⟩ ≤ scaledSeriesRes w p ⟨a, by omega⟩
  | a, 0, hab, hb => by
    have ha0 : a = 0 := by omega
    subst ha0; exact le_rfl
  | a, b + 1, hab, hb => by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have ih := scaledSeriesRes_anti hw p a b (by omega) (by omega)
      have hstep : scaledSeriesRes w p ⟨b + 1, hb⟩ ≤ scaledSeriesRes w p ⟨b, by omega⟩ := by
        rw [scaledSeriesRes_succ w p hb]
        linarith [scaledResTerm_pos hw p ⟨b, by omega⟩]
      exact le_trans hstep ih

private theorem sum_scaledResTerm_le {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) : ∀ (d a : ℕ) (had : a + d < N),
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 ≤ a + d), scaledResTerm w p k ≤
        scaledSeriesRes w p ⟨a, by omega⟩
  | 0, a, had => by
    let aFin : Fin N := ⟨a, by omega⟩
    have hfilt : Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 ≤ a + 0) = {aFin} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, aFin]
      omega
    rw [hfilt, Finset.sum_singleton]
    dsimp only [scaledResTerm, scaledSeriesRes]
    rw [seriesRes_def]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
    linarith [effRes_nonneg hw p aFin.succ]
  | d + 1, a, had => by
    let aFin : Fin N := ⟨a, by omega⟩
    have hfilt :
        Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 ≤ a + (d + 1)) =
          insert aFin
            (Finset.univ.filter (fun k : Fin N ↦ a + 1 ≤ k.1 ∧ k.1 ≤ a + 1 + d)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, aFin]
      omega
    have hnotmem :
        aFin ∉ Finset.univ.filter (fun k : Fin N ↦ a + 1 ≤ k.1 ∧ k.1 ≤ a + 1 + d) := by
      simp [aFin]
    rw [hfilt, Finset.sum_insert hnotmem, scaledSeriesRes_succ w p (by omega)]
    exact add_le_add_right (sum_scaledResTerm_le hw p d (a + 1) (by omega)) _

private theorem scaledResTerm_rpow_p_sub_one {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    {p : ℝ} (hp : 1 < p) (k : Fin N) :
    (scaledResTerm w p k) ^ (p - 1) = (2 : ℝ) ^ (-((k.1 : ℕ) : ℝ)) * (w k)⁻¹ := by
  have hp1 : 0 ≤ p - 1 := by linarith
  dsimp only [scaledResTerm]
  rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (le_of_lt (hw k)) _),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (le_of_lt (hw k))]
  have hmul : (p - 1) * dualExponent p = 1 := mul_dualExponent hp
  have he : -dualExponent p * (p - 1) = -1 := by
    calc -dualExponent p * (p - 1) = -((p - 1) * dualExponent p) := by ring
      _ = -1 := by rw [hmul]
  have he2 : -((k.1 : ℕ) : ℝ) * dualExponent p * (p - 1) = -((k.1 : ℕ) : ℝ) := by
    calc -((k.1 : ℕ) : ℝ) * dualExponent p * (p - 1)
        = -((k.1 : ℕ) : ℝ) * ((p - 1) * dualExponent p) := by ring
      _ = -((k.1 : ℕ) : ℝ) := by rw [hmul, mul_one]
  rw [he, he2, Real.rpow_neg_one]

private def splitWordEquiv {α : Type*} {N k : ℕ} (hk : k ≤ N) :
    (Fin k → α) × (Fin (N - k) → α) ≃ (Fin N → α) where
  toFun q := appendWord hk q.1 q.2
  invFun z := (restrictWord hk z, fun i ↦ z ⟨k + i.1, by omega⟩)
  left_inv q := by
    rcases q with ⟨u, y⟩; ext i
    · simp only [restrictWord_appendWord]
    · simp only [appendWord_def]
      have hnot : ¬ (k + i.1 < k) := by omega
      simp only [hnot, ↓reduceDIte]; congr 1; ext; simp only; omega
  right_inv z := by
    ext i; simp only [appendWord_def, restrictWord_def]
    split_ifs with hi
    · rfl
    · congr 1; ext; simp only; omega

private theorem sum_restrictWord_eq {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N k : ℕ} (hk : k ≤ N) (f : (Fin k → α) → ℝ) :
    (2 : ℝ) ^ (-((k : ℕ) : ℝ)) * ∑ u : Fin k → α, f u =
      (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α, f (restrictWord hk z) := by
  have hsum : ∑ z : Fin N → α, f (restrictWord hk z) =
      (2 : ℝ) ^ ((N - k : ℕ) : ℝ) * ∑ u : Fin k → α, f u := by
    rw [← Fintype.sum_equiv (splitWordEquiv hk)
      (fun q ↦ f (restrictWord hk (splitWordEquiv hk q)))
      (fun z ↦ f (restrictWord hk z)) (fun _ ↦ rfl), Fintype.sum_prod_type]
    simp only [splitWordEquiv, Equiv.coe_fn_mk, restrictWord_appendWord, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, hα, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast, ← Finset.mul_sum]
  rw [hsum, ← mul_assoc, ← Real.rpow_add (by norm_num)]
  congr 2
  have hN : ((N : ℕ) : ℝ) = ((k : ℕ) : ℝ) + ((N - k : ℕ) : ℝ) := by
    exact_mod_cast (show N = k + (N - k) by omega)
  linarith

private theorem energy_linearExtensionOp_eq {α : Type*} [Fintype α]
    (hα : Fintype.card α = 2) {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    {p : ℝ} (hp : 1 < p) (φ : (Fin N → α) → ℝ) :
    energy w p (linearExtensionOp w p φ) =
      ∑ j : Fin N, (2 * scaledResTerm w p j) *
        ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
          |∑ m : Fin (j.1 + 1),
            (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
              leafStepDiff φ (by have := m.2; omega)
                (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p) := by
  rw [energy_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hjump : ∀ v : Fin (j.1 + 1) → α,
      |linearExtensionOp w p φ ⟨j.castSucc, parentWord v⟩ -
          linearExtensionOp w p φ ⟨j.succ, v⟩| ^ p =
        (scaledResTerm w p j) ^ p *
          |∑ m : Fin (j.1 + 1),
            (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
              leafStepDiff φ (by have := m.2; omega)
                (restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1) v)| ^ p := by
    intro v
    rw [linearExtensionOp_edge_jump_eq hw p φ j v, neg_mul, abs_neg]
    have hpull :
        ∑ m : Fin (j.1 + 1),
            (2 : ℝ) ^ (-((j.1 - m.1 : ℕ) : ℝ) * dualExponent p) *
              (seriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
              leafStepDiff φ (by have := m.2; omega)
                (restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1) v) =
          (2 : ℝ) ^ (-((j.1 : ℕ) : ℝ) * dualExponent p) *
            ∑ m : Fin (j.1 + 1),
              (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
                leafStepDiff φ (by have := m.2; omega)
                  (restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1) v) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [scaledSeriesRes]
      have hsub : ((j.1 - m.1 : ℕ) : ℝ) = ((j.1 : ℕ) : ℝ) - ((m.1 : ℕ) : ℝ) :=
        Nat.cast_sub (by have := m.2; omega)
      have h2eq : (2 : ℝ) ^ (-((j.1 - m.1 : ℕ) : ℝ) * dualExponent p) =
          (2 : ℝ) ^ (-((j.1 : ℕ) : ℝ) * dualExponent p) *
            ((2 : ℝ) ^ (-((m.1 : ℕ) : ℝ) * dualExponent p))⁻¹ := by
        rw [← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; rw [hsub]; ring
      rw [h2eq, mul_inv]; ring
    have hterm :
        (w j) ^ (-dualExponent p) * (2 : ℝ) ^ (-((j.1 : ℕ) : ℝ) * dualExponent p) =
          scaledResTerm w p j := by
      dsimp only [scaledResTerm]; ring
    rw [hpull, ← mul_assoc, hterm, abs_mul, abs_of_pos (scaledResTerm_pos hw p j),
      Real.mul_rpow (le_of_lt (scaledResTerm_pos hw p j)) (abs_nonneg _)]
  simp_rw [hjump]
  rw [← Finset.mul_sum, ← mul_assoc]
  have hlift : ∑ v : Fin (j.1 + 1) → α,
      |∑ m : Fin (j.1 + 1),
        (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
          leafStepDiff φ (by have := m.2; omega)
            (restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1) v)| ^ p =
      (2 : ℝ) ^ ((j.1 + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |∑ m : Fin (j.1 + 1),
          (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
            leafStepDiff φ (by have := m.2; omega)
              (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p) := by
    have hs := sum_restrictWord_eq hα (by have := j.2; omega : j.1 + 1 ≤ N)
      (fun v : Fin (j.1 + 1) → α ↦
        |∑ m : Fin (j.1 + 1),
          (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
            leafStepDiff φ (by have := m.2; omega)
              (restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1) v)| ^ p)
    have hmul := congrArg (fun t ↦ (2 : ℝ) ^ ((j.1 + 1 : ℕ) : ℝ) * t) hs
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    rw [hmul]
    have hres : ∀ (z : Fin N → α) (m : Fin (j.1 + 1)),
        restrictWord (by have := m.2; omega : m.1 + 1 ≤ j.1 + 1)
          (restrictWord (by have := j.2; omega : j.1 + 1 ≤ N) z) =
        restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z := fun _ _ ↦ rfl
    simp_rw [hres]
  rw [hlift, ← mul_assoc]
  refine congrArg (· * _) ?_
  have hr_ne : scaledResTerm w p j ≠ 0 := ne_of_gt (scaledResTerm_pos hw p j)
  have hsplit : (scaledResTerm w p j) ^ p =
      scaledResTerm w p j * (scaledResTerm w p j) ^ (p - 1) := by
    rw [Real.rpow_sub_one hr_ne p, mul_div_cancel₀ _ hr_ne]
  rw [hsplit, scaledResTerm_rpow_p_sub_one hw hp j]
  calc
    w j * (scaledResTerm w p j * ((2 : ℝ) ^ (-((j.1 : ℕ) : ℝ)) * (w j)⁻¹)) *
        (2 : ℝ) ^ ((j.1 + 1 : ℕ) : ℝ)
      = (w j * (w j)⁻¹) * scaledResTerm w p j *
          ((2 : ℝ) ^ ((j.1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((j.1 : ℕ) : ℝ))) := by ring
    _ = 1 * scaledResTerm w p j * 2 := by
        rw [mul_inv_cancel₀ (ne_of_gt (hw j)), ← Real.rpow_add (by norm_num), Nat.cast_add,
          Nat.cast_one, show ((j.1 : ℕ) : ℝ) + 1 + -((j.1 : ℕ) : ℝ) = 1 by ring, Real.rpow_one]
    _ = 2 * scaledResTerm w p j := by ring

/-! ### 2. Abel Summation, Prefix Jensen Bounds, and Dyadic Resistance Scales -/

private theorem abel_sum_identity (c A : ℕ → ℝ) :
    ∀ (d a : ℕ),
      ∑ m ∈ Finset.Icc a (a + d), c m * (A (m + 1) - A m) =
        c (a + d) * (A (a + d + 1) - A a) -
          ∑ m ∈ Finset.Ico a (a + d), (c (m + 1) - c m) * (A (m + 1) - A a)
  | 0, a => by simp
  | d + 1, a => by
    have hIcc : Finset.Icc a (a + (d + 1)) = insert (a + (d + 1)) (Finset.Icc a (a + d)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIco : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), abel_sum_identity c A d a,
      hIco, Finset.sum_insert (by simp), show a + (d + 1) = a + d + 1 by omega]; ring

private theorem abel_coeff_sum_le (c : ℕ → ℝ) (hc0 : ∀ m, 0 ≤ c m)
    (hc_mono : ∀ m, c m ≤ c (m + 1)) :
    ∀ (d a : ℕ),
      c (a + d) + ∑ m ∈ Finset.Ico a (a + d), (c (m + 1) - c m) ≤ 2 * c (a + d)
  | 0, a => by simp only [Finset.Ico_self, Finset.sum_empty, add_zero]; linarith [hc0 a]
  | d + 1, a => by
    have hIco : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]
    have ih := abel_coeff_sum_le c hc0 hc_mono d a
    have hmono := hc_mono (a + d)
    rw [show a + (d + 1) = a + d + 1 by omega] at *; linarith

private theorem abel_sum_abs_le {a b : ℕ} (hab : a ≤ b) {c : ℕ → ℝ}
    (hc0 : ∀ m, 0 ≤ c m) (hc_mono : ∀ m, c m ≤ c (m + 1))
    (A : ℕ → ℝ) {p M : ℝ} (hp : 1 < p) (hM : 2 * c b ≤ M) :
    |∑ m ∈ Finset.Icc a b, c m * (A (m + 1) - A m)| ^ p ≤
      M ^ (p - 1) *
        (c b * |A (b + 1) - A a| ^ p +
          ∑ m ∈ Finset.Ico a b, (c (m + 1) - c m) * |A (m + 1) - A a| ^ p) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [abel_sum_identity c A d a]
  have habs :
      |c (a + d) * (A (a + d + 1) - A a) -
          ∑ m ∈ Finset.Ico a (a + d), (c (m + 1) - c m) * (A (m + 1) - A a)| ≤
        c (a + d) * |A (a + d + 1) - A a| +
          ∑ m ∈ Finset.Ico a (a + d), (c (m + 1) - c m) * |A (m + 1) - A a| := by
    calc
      |c (a + d) * (A (a + d + 1) - A a) -
          ∑ m ∈ Finset.Ico a (a + d), (c (m + 1) - c m) * (A (m + 1) - A a)|
        ≤ |c (a + d) * (A (a + d + 1) - A a)| +
            |∑ m ∈ Finset.Ico a (a + d), (c (m + 1) - c m) * (A (m + 1) - A a)| := abs_sub _ _
      _ ≤ c (a + d) * |A (a + d + 1) - A a| +
            ∑ m ∈ Finset.Ico a (a + d), |(c (m + 1) - c m) * (A (m + 1) - A a)| := by
          rw [abs_mul, abs_of_nonneg (hc0 (a + d))]
          exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _
      _ = c (a + d) * |A (a + d + 1) - A a| +
            ∑ m ∈ Finset.Ico a (a + d), (c (m + 1) - c m) * |A (m + 1) - A a| := by
          congr 1; refine Finset.sum_congr rfl fun (m : ℕ) _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hc_mono m))]
  have hpow_le := Real.rpow_le_rpow (abs_nonneg _) habs (by linarith : (0 : ℝ) ≤ p)
  let s : Finset (Option ℕ) := insert none ((Finset.Ico a (a + d)).image some)
  let μ : Option ℕ → ℝ | none => c (a + d) | some m => c (m + 1) - c m
  let x : Option ℕ → ℝ | none => |A (a + d + 1) - A a| | some m => |A (m + 1) - A a|
  have hμ : ∀ i ∈ s, 0 ≤ μ i := fun i _ ↦ match i with
    | none => hc0 (a + d) | some m => sub_nonneg.mpr (hc_mono m)
  have hx : ∀ i ∈ s, 0 ≤ x i := fun i _ ↦ match i with | none | some _ => abs_nonneg _
  have hsum_μ : ∑ i ∈ s, μ i ≤ M := by
    dsimp only [s]
    rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    exact le_trans (abel_coeff_sum_le c hc0 hc_mono d a) hM
  have hholder := rpow_sum_mul_le_of_weights s μ x hμ hx hp hsum_μ
  dsimp only [s] at hholder
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
    Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
    at hholder
  exact le_trans hpow_le hholder

private theorem avg_prefix_minus_vertex_rpow_le {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N a k : ℕ} (ha : a ≤ N) (hk : k ≤ N) (hak : a ≤ k)
    (φ : (Fin N → α) → ℝ) (Φ : Vertex α N → ℝ)
    (hΦ : ∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) {p : ℝ} (hp : 1 < p) :
    (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |leafAverage hk φ (restrictWord hk z) -
          Φ ⟨⟨a, Nat.lt_succ_of_le ha⟩, restrictWord ha z⟩| ^ p ≤
      (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |Φ (leafEmbedding z) -
          Φ ⟨⟨a, Nat.lt_succ_of_le ha⟩, restrictWord ha z⟩| ^ p := by
  let V (z : Fin N → α) : Vertex α N := ⟨⟨a, Nat.lt_succ_of_le ha⟩, restrictWord ha z⟩
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
  have hpoint : ∀ z : Fin N → α,
      |leafAverage hk φ (restrictWord hk z) - Φ (V z)| ^ p ≤
        (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) * ∑ y : Fin (N - k) → α,
          |Φ (leafEmbedding (appendWord hk (restrictWord hk z) y)) - Φ (V z)| ^ p := by
    intro z
    have havg_eq :
        leafAverage hk φ (restrictWord hk z) - Φ (V z) =
          ∑ y : Fin (N - k) → α, (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) *
            (Φ (leafEmbedding (appendWord hk (restrictWord hk z) y)) - Φ (V z)) := by
      rw [leafAverage_def, Finset.mul_sum]; simp_rw [hΦ]
      have hconst : Φ (V z) = ∑ _y : Fin (N - k) → α, (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) * Φ (V z) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hα, Fintype.card_fin,
          nsmul_eq_mul, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
      conv_lhs => arg 2; rw [hconst]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ ↦ by ring
    have habs_le :
        |leafAverage hk φ (restrictWord hk z) - Φ (V z)| ≤
          ∑ y : Fin (N - k) → α, (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) *
            |Φ (leafEmbedding (appendWord hk (restrictWord hk z) y)) - Φ (V z)| := by
      rw [havg_eq]; refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ ↦ ?_)
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    have hsum_w : ∑ _y : Fin (N - k) → α, (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) ≤ 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, hα, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    have hholder := rpow_sum_mul_le_of_weights Finset.univ
      (fun _ : Fin (N - k) → α ↦ (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)))
      (fun y : Fin (N - k) → α ↦
        |Φ (leafEmbedding (appendWord hk (restrictWord hk z) y)) - Φ (V z)|)
      (fun _ _ ↦ Real.rpow_nonneg (by norm_num) _) (fun _ _ ↦ abs_nonneg _) hp hsum_w
    rw [Real.one_rpow, one_mul] at hholder
    refine le_trans (Real.rpow_le_rpow (abs_nonneg _) habs_le (by linarith)) (le_trans hholder ?_)
    rw [← Finset.mul_sum]
  let g (z : Fin N → α) : ℝ := |Φ (leafEmbedding z) - Φ (V z)| ^ p
  have hinner : ∀ y : Fin (N - k) → α,
      ∑ z : Fin N → α, g (appendWord hk (restrictWord hk z) y) =
        (2 : ℝ) ^ ((N - k : ℕ) : ℝ) * ∑ u : Fin k → α, g (appendWord hk u y) := by
    intro y
    have hmul := congrArg (fun t ↦ (2 : ℝ) ^ ((N : ℕ) : ℝ) * t)
      (sum_restrictWord_eq hα hk (fun u ↦ g (appendWord hk u y)))
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), ← mul_assoc, ← Real.rpow_add (by norm_num),
      add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    have hexp : ((N : ℕ) : ℝ) + -((k : ℕ) : ℝ) = ((N - k : ℕ) : ℝ) := by
      have hN : ((N : ℕ) : ℝ) = ((k : ℕ) : ℝ) + ((N - k : ℕ) : ℝ) := by
        exact_mod_cast (show N = k + (N - k) by omega)
      linarith
    rw [hexp] at hmul; exact hmul.symm
  calc
    ∑ z : Fin N → α, |leafAverage hk φ (restrictWord hk z) - Φ (V z)| ^ p
      ≤ ∑ z : Fin N → α, (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) * ∑ y : Fin (N - k) → α,
          |Φ (leafEmbedding (appendWord hk (restrictWord hk z) y)) - Φ (V z)| ^ p :=
        Finset.sum_le_sum fun z _ ↦ hpoint z
    _ = (2 : ℝ) ^ (-((N - k : ℕ) : ℝ)) *
          ∑ y : Fin (N - k) → α, ∑ z : Fin N → α, g (appendWord hk (restrictWord hk z) y) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_)
        have hres : V (appendWord hk (restrictWord hk z) y) = V z := by
          dsimp only [V]; congr 1; ext i
          have hi : i.1 < k := Nat.lt_of_lt_of_le i.2 hak
          rw [restrictWord_def, appendWord_def]
          simp only [Fin.val_castLE, hi, ↓reduceDIte]; rfl
        dsimp only [g]; rw [hres]
    _ = ∑ z : Fin N → α, g z := by
        simp_rw [hinner]
        rw [← Finset.mul_sum, ← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel,
          Real.rpow_zero, one_mul, Finset.sum_comm, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (splitWordEquiv hk) _ _ fun _ ↦ rfl

private theorem avg_prefix_diff_rpow_le {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N a r : ℕ} (ha : a ≤ N) (hr : r ≤ N) (har : a ≤ r)
    (φ : (Fin N → α) → ℝ) (Φ : Vertex α N → ℝ)
    (hΦ : ∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) {p : ℝ} (hp : 1 < p) :
    (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |leafAverage hr φ (restrictWord hr z) - leafAverage ha φ (restrictWord ha z)| ^ p ≤
      (2 : ℝ) ^ p * ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |Φ (leafEmbedding z) -
          Φ ⟨⟨a, Nat.lt_succ_of_le ha⟩, restrictWord ha z⟩| ^ p) := by
  let V (z : Fin N → α) : Vertex α N := ⟨⟨a, Nat.lt_succ_of_le ha⟩, restrictWord ha z⟩
  have htwo : ∀ x y : ℝ, |x - y| ^ p ≤ (2 : ℝ) ^ (p - 1) * (|x| ^ p + |y| ^ p) := by
    intro x y
    have hholder := rpow_sum_mul_le_of_weights (Finset.univ : Finset (Fin 2))
      (fun _ ↦ (1 : ℝ)) ![|x|, |y|] (fun _ _ ↦ zero_le_one)
      (fun i _ ↦ by fin_cases i <;> exact abs_nonneg _) hp (by rw [Fin.sum_univ_two])
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hholder
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hholder
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    rw [one_mul, one_mul, one_mul, one_mul, h11] at hholder
    exact le_trans (Real.rpow_le_rpow (abs_nonneg _) (abs_sub x y) (by linarith)) hholder
  have hsum :
      (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
          |leafAverage hr φ (restrictWord hr z) - leafAverage ha φ (restrictWord ha z)| ^ p ≤
        (2 : ℝ) ^ (p - 1) *
          (((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
              |leafAverage hr φ (restrictWord hr z) - Φ (V z)| ^ p) +
            ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
              |leafAverage ha φ (restrictWord ha z) - Φ (V z)| ^ p)) := by
    rw [← mul_add, ← Finset.sum_add_distrib,
      ← mul_assoc ((2 : ℝ) ^ (p - 1)), mul_comm ((2 : ℝ) ^ (p - 1)), mul_assoc]
    conv_rhs => arg 2; rw [Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ ?_)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((N : ℕ) : ℝ)))
    rw [show leafAverage hr φ (restrictWord hr z) - leafAverage ha φ (restrictWord ha z) =
      (leafAverage hr φ (restrictWord hr z) - Φ (V z)) -
        (leafAverage ha φ (restrictWord ha z) - Φ (V z)) by ring]
    exact htwo _ _
  have hr_le := avg_prefix_minus_vertex_rpow_le hα ha hr har φ Φ hΦ hp
  have ha_le := avg_prefix_minus_vertex_rpow_le hα ha ha le_rfl φ Φ hΦ hp
  have h2pow : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
    rw [Real.rpow_sub_one (by norm_num), div_mul_cancel₀ _ (by norm_num)]
  calc
    (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |leafAverage hr φ (restrictWord hr z) - leafAverage ha φ (restrictWord ha z)| ^ p
      ≤ (2 : ℝ) ^ (p - 1) *
          (((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α, |Φ (leafEmbedding z) - Φ (V z)| ^ p) +
            ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α, |Φ (leafEmbedding z) - Φ (V z)| ^ p)) :=
        le_trans hsum (mul_le_mul_of_nonneg_left (add_le_add hr_le ha_le)
          (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 1)))
    _ = (2 : ℝ) ^ p *
          ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α, |Φ (leafEmbedding z) - Φ (V z)| ^ p) := by
        rw [← two_mul, ← mul_assoc, h2pow]

private theorem leaf_minus_prefix_telescope {α : Type*} {N : ℕ}
    (Φ : Vertex α N → ℝ) (z : Fin N → α) :
    ∀ (d a : ℕ) (had : a + d ≤ N),
      Φ ⟨⟨a + d, Nat.lt_succ_of_le had⟩, restrictWord had z⟩ -
          Φ ⟨⟨a, Nat.lt_succ_of_le (by omega)⟩, restrictWord (by omega) z⟩ =
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < a + d),
          (Φ ⟨k.succ, restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z⟩ -
            Φ ⟨k.castSucc,
              parentWord (restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z)⟩)
  | 0, a, had => by
    have hemp : Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < a + 0) = ∅ := by ext k; simp
    rw [hemp, Finset.sum_empty]; refine sub_eq_zero.mpr (congrArg Φ ?_)
    ext; · simp
    · refine (Fin.heq_fun_iff (by simp)).mpr fun _ ↦ rfl
  | d + 1, a, had => by
    let kTop : Fin N := ⟨a + d, by omega⟩
    have hfilt : Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < a + (d + 1)) =
        insert kTop (Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < a + d)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      dsimp only [kTop]; omega
    rw [hfilt, Finset.sum_insert (by simp [kTop])]
    have ih := leaf_minus_prefix_telescope Φ z d a (by omega)
    have hsucc : (⟨kTop.succ, restrictWord (by change kTop.1 + 1 ≤ N; have := kTop.2; omega) z⟩ :
        Vertex α N) = ⟨⟨a + (d + 1), Nat.lt_succ_of_le had⟩, restrictWord had z⟩ := by
      ext; · simp [kTop]; omega
      · refine (Fin.heq_fun_iff (by simp [kTop]; omega)).mpr fun _ ↦ rfl
    have hcast : (⟨kTop.castSucc,
        parentWord (restrictWord (by change kTop.1 + 1 ≤ N; have := kTop.2; omega) z)⟩ :
        Vertex α N) = ⟨⟨a + d, Nat.lt_succ_of_le (by omega)⟩, restrictWord (by omega) z⟩ := by
      ext; · rfl
      · refine (Fin.heq_fun_iff rfl).mpr fun _ ↦ rfl
    rw [hsucc, hcast, ← ih]; ring

private noncomputable def levelEnergy {α : Type*} [Fintype α] {N : ℕ} (w : Fin N → ℝ) (p : ℝ)
    (Φ : Vertex α N → ℝ) (k : Fin N) : ℝ :=
  w k * ∑ u : Fin (k.1 + 1) → α, |Φ ⟨k.castSucc, parentWord u⟩ - Φ ⟨k.succ, u⟩| ^ p

private theorem levelEnergy_nonneg {α : Type*} [Fintype α] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, 0 < w k) (p : ℝ) (Φ : Vertex α N → ℝ) (k : Fin N) :
    0 ≤ levelEnergy w p Φ k :=
  mul_nonneg (le_of_lt (hw k)) (Finset.sum_nonneg fun _ _ ↦ by positivity)

private theorem exists_dyadicScale {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (hN : 0 < N) (m : Fin N) :
    ∃ s : ℕ,
      scaledSeriesRes w p ⟨0, hN⟩ * (2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)) < scaledSeriesRes w p m := by
  let R₀ : ℝ := scaledSeriesRes w p ⟨0, hN⟩
  have hR₀_pos : 0 < R₀ := scaledSeriesRes_pos hw p ⟨0, hN⟩
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one
    (div_pos (scaledSeriesRes_pos hw p m) hR₀_pos) (by norm_num : ((1 : ℝ) / 2) < 1)
  refine ⟨s, ?_⟩
  have hpow_le : ((1 : ℝ) / 2) ^ (s + 1) ≤ ((1 : ℝ) / 2) ^ s :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ s)
  have hpow_eq : ((1 : ℝ) / 2) ^ (s + 1) = (2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)) := by
    rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
  rw [← hpow_eq]; exact (lt_div_iff₀' hR₀_pos).mp (lt_of_le_of_lt hpow_le hs)

private noncomputable def dyadicScale {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (hN : 0 < N) (m : Fin N) : ℕ := Nat.find (exists_dyadicScale hw p hN m)

private theorem dyadicScale_lo {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (hN : 0 < N) (m : Fin N) :
    scaledSeriesRes w p ⟨0, hN⟩ * (2 : ℝ) ^ (-((dyadicScale hw p hN m + 1 : ℕ) : ℝ)) <
      scaledSeriesRes w p m := Nat.find_spec (exists_dyadicScale hw p hN m)

private theorem dyadicScale_hi {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (hN : 0 < N) (m : Fin N) :
    scaledSeriesRes w p m ≤
      scaledSeriesRes w p ⟨0, hN⟩ * (2 : ℝ) ^ (-((dyadicScale hw p hN m : ℕ) : ℝ)) := by
  rcases h : dyadicScale hw p hN m with _ | s
  · simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one]
    exact scaledSeriesRes_anti hw p 0 m.1 (Nat.zero_le m.1) m.2
  · exact le_of_not_gt
      (Nat.find_min (exists_dyadicScale hw p hN m) (by change s < dyadicScale hw p hN m; omega))

private theorem dyadicScale_mono {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k)
    (p : ℝ) (hN : 0 < N) {m₁ m₂ : Fin N} (hm : m₁.1 ≤ m₂.1) :
    dyadicScale hw p hN m₁ ≤ dyadicScale hw p hN m₂ :=
  Nat.find_le (lt_of_lt_of_le (dyadicScale_lo hw p hN m₂)
    (scaledSeriesRes_anti hw p m₁.1 m₂.1 hm m₂.2))

private theorem sum_Iic_sub_eq (S : ℕ) (g : ℕ → ℝ) :
    ∑ s ∈ Finset.Iic S, g (S - s) = ∑ d ∈ Finset.range (S + 1), g d := by
  refine Finset.sum_bij (fun s _ ↦ S - s)
    (fun s hs ↦ by rw [Finset.mem_Iic] at hs; rw [Finset.mem_range]; omega)
    (fun s₁ hs₁ s₂ hs₂ h ↦ by rw [Finset.mem_Iic] at hs₁ hs₂; omega)
    (fun d hd ↦ by
      rw [Finset.mem_range] at hd
      exact ⟨S - d, Finset.mem_Iic.mpr (by omega), by omega⟩)
    (fun _ _ ↦ rfl)

private noncomputable def halfGeomBound : ℝ := (1 - (2 : ℝ) ^ (-((1 : ℝ) / 2)))⁻¹

private theorem halfGeomBound_pos : 0 < halfGeomBound := by
  have hlt : (2 : ℝ) ^ (-((1 : ℝ) / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  exact inv_pos.mpr (by linarith)

private theorem leaf_minus_prefix_res_rpow_le {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N a : ℕ} (ha : a < N) (w : Fin N → ℝ) (hw : ∀ k : Fin N, 0 < w k)
    (Φ : Vertex α N → ℝ) {p : ℝ} (hp : 1 < p) :
    (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |Φ (leafEmbedding z) -
          Φ ⟨⟨a, Nat.lt_succ_of_le (by omega)⟩, restrictWord (by omega) z⟩| ^ p ≤
      ((1 - (2 : ℝ) ^ (-((1 : ℝ) / 2)))⁻¹ * scaledSeriesRes w p ⟨0, by omega⟩ *
        (2 : ℝ) ^ (-((dyadicScale hw p (by omega) ⟨a, ha⟩ : ℕ) : ℝ))) ^ (p - 1) *
        (((1 : ℝ) / 2) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1),
            (2 : ℝ) ^ (-((dyadicScale hw p (by omega) k -
              dyadicScale hw p (by omega) ⟨a, ha⟩ : ℕ) : ℝ) * ((p - 1) / 2)) *
              levelEnergy w p Φ k) := by
  have hN : 0 < N := by omega
  let R₀ : ℝ := scaledSeriesRes w p ⟨0, hN⟩
  have hR₀_pos : 0 < R₀ := scaledSeriesRes_pos hw p ⟨0, hN⟩
  let B₃ : ℝ := halfGeomBound
  have hB₃_pos : 0 < B₃ := halfGeomBound_pos
  let s : ℕ := dyadicScale hw p hN ⟨a, ha⟩
  let S_max : ℕ := dyadicScale hw p hN ⟨N - 1, by omega⟩
  let sK := Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1)
  let μ : Fin N → ℝ := fun k ↦
    scaledResTerm w p k * (2 : ℝ) ^ (((dyadicScale hw p hN k - s : ℕ) : ℝ) / 2)
  have hμ_pos : ∀ k : Fin N, 0 < μ k := fun k ↦
    mul_pos (scaledResTerm_pos hw p k) (Real.rpow_pos_of_pos (by norm_num) _)
  let M : ℝ := ∑ k ∈ sK, μ k
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun k _ ↦ le_of_lt (hμ_pos k)
  let eJump (k : Fin N) (z : Fin N → α) : ℝ :=
    Φ ⟨k.castSucc, parentWord (restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z)⟩ -
      Φ ⟨k.succ, restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z⟩
  have hpoint : ∀ z : Fin N → α,
      |Φ (leafEmbedding z) -
          Φ ⟨⟨a, Nat.lt_succ_of_le (by omega)⟩, restrictWord (by omega) z⟩| ^ p ≤
        M ^ (p - 1) * ∑ k ∈ sK,
          ((2 : ℝ) ^ ((k.1 : ℕ) : ℝ) * w k) *
            ((2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
              |eJump k z| ^ p) := by
    intro z
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : a ≤ N)
    have hv : (leafEmbedding z : Vertex α N) =
        ⟨⟨a + d, Nat.lt_succ_of_le (by omega)⟩, restrictWord (by omega) z⟩ := by
      ext; · rw [leafEmbedding_def]; simp; omega
      · refine (Fin.heq_fun_iff (by rw [leafEmbedding_def]; simp; omega)).mpr fun _ ↦ rfl
    have htel := leaf_minus_prefix_telescope Φ z d a (by omega)
    have hfilt_eq : Finset.univ.filter (fun k : Fin N ↦ a ≤ k.1 ∧ k.1 < a + d) = sK := by
      ext k; simp only [sK, Finset.mem_filter, Finset.mem_univ, true_and]; have := k.2; omega
    rw [hfilt_eq] at htel; rw [hv, htel]
    let x : Fin N → ℝ := fun k ↦ (μ k)⁻¹ * |eJump k z|
    have habs_le :
        |∑ k ∈ sK,
            (Φ ⟨k.succ, restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z⟩ -
              Φ ⟨k.castSucc,
                parentWord (restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z)⟩)| ≤
          ∑ k ∈ sK, μ k * x k := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
      dsimp only [x, eJump]
      rw [abs_sub_comm, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hμ_pos k)), one_mul]
    have hholder := rpow_sum_mul_le_of_weights sK μ x
      (fun k _ ↦ le_of_lt (hμ_pos k))
      (fun k _ ↦ mul_nonneg (inv_nonneg.mpr (le_of_lt (hμ_pos k))) (abs_nonneg _))
      hp le_rfl
    refine le_trans (Real.rpow_le_rpow (abs_nonneg _) habs_le (by linarith)) ?_
    refine le_trans hholder (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
      (Real.rpow_nonneg hM_nonneg _))
    dsimp only [x]
    rw [Real.mul_rpow (inv_nonneg.mpr (le_of_lt (hμ_pos k))) (abs_nonneg _),
      ← mul_assoc, Real.inv_rpow (le_of_lt (hμ_pos k))]
    have hμ_ne : μ k ≠ 0 := ne_of_gt (hμ_pos k)
    have h1 : (μ k) ^ (p - 1) = (μ k) ^ p / μ k := Real.rpow_sub_one hμ_ne p
    have hμ_pow : (μ k) ^ (p - 1) =
        ((2 : ℝ) ^ ((k.1 : ℕ) : ℝ) * w k)⁻¹ *
          (2 : ℝ) ^ (((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) := by
      dsimp only [μ]
      rw [Real.mul_rpow (le_of_lt (scaledResTerm_pos hw p k)) (Real.rpow_nonneg (by norm_num) _),
        scaledResTerm_rpow_p_sub_one hw hp k, ← Real.rpow_mul (by norm_num),
        mul_inv, Real.rpow_neg (by norm_num)]
      congr 2; ring
    rw [show μ k * ((μ k) ^ p)⁻¹ = ((μ k) ^ (p - 1))⁻¹ by
          rw [h1, inv_div, div_eq_mul_inv, mul_comm],
      hμ_pow, mul_inv, inv_inv, ← Real.rpow_neg (by norm_num), neg_mul, mul_assoc]
  have hM_bound : M ≤ B₃ * R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ)) := by
    have hpart :
        M = ∑ t ∈ Finset.Icc s S_max,
          ∑ k ∈ sK.filter (fun k : Fin N ↦ dyadicScale hw p hN k = t), μ k := by
      dsimp only [M]; rw [← Finset.sum_biUnion]
      · congr 1; ext k
        simp only [sK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_Icc]
        refine ⟨fun hak ↦ ⟨dyadicScale hw p hN k,
          ⟨dyadicScale_mono hw p hN (m₁ := ⟨a, ha⟩) (m₂ := k) hak,
            dyadicScale_mono hw p hN (m₁ := k) (m₂ := ⟨N - 1, by omega⟩)
              (by change k.1 ≤ N - 1; have := k.2; omega)⟩, hak, rfl⟩,
          fun ⟨_, _, hak, _⟩ ↦ hak⟩
      · exact fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ by
          simp only [Finset.mem_filter] at hk₁ hk₂; exact hne (hk₁.2.symm.trans hk₂.2)
    rw [hpart]
    have ht_bound : ∀ t ∈ Finset.Icc s S_max,
        ∑ k ∈ sK.filter (fun k : Fin N ↦ dyadicScale hw p hN k = t), μ k ≤
          (R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) *
            (2 : ℝ) ^ (-((t - s : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by
      intro t ht; rw [Finset.mem_Icc] at ht
      let K_t := sK.filter (fun k : Fin N ↦ dyadicScale hw p hN k = t)
      by_cases hne_t : K_t.Nonempty
      · let k_min : Fin N := K_t.min' hne_t
        have hk_min_mem : k_min ∈ K_t := Finset.min'_mem K_t hne_t
        simp only [K_t, sK, Finset.mem_filter, Finset.mem_univ, true_and] at hk_min_mem
        have hsum_res : ∑ k ∈ K_t, scaledResTerm w p k ≤ scaledSeriesRes w p k_min := by
          have hk_min_lt : k_min.1 < N := k_min.2
          have hsub : K_t ⊆ Finset.univ.filter
              (fun k : Fin N ↦ k_min.1 ≤ k.1 ∧ k.1 ≤ k_min.1 + (N - 1 - k_min.1)) := by
            intro k hk
            have hle := Finset.min'_le K_t k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := k.2; omega
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            le_of_lt (scaledResTerm_pos hw p k)) ?_
          exact sum_scaledResTerm_le hw p (N - 1 - k_min.1) k_min.1 (by omega)
        have hscale_k_min : scaledSeriesRes w p k_min ≤ R₀ * (2 : ℝ) ^ (-((t : ℕ) : ℝ)) := by
          have h := dyadicScale_hi hw p hN k_min; rwa [hk_min_mem.2] at h
        calc
          ∑ k ∈ K_t, μ k
            = (∑ k ∈ K_t, scaledResTerm w p k) * (2 : ℝ) ^ (((t - s : ℕ) : ℝ) / 2) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp only [K_t, Finset.mem_filter] at hk
              dsimp only [μ]; rw [hk.2]
          _ ≤ (R₀ * (2 : ℝ) ^ (-((t : ℕ) : ℝ))) * (2 : ℝ) ^ (((t - s : ℕ) : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (le_trans hsum_res hscale_k_min) (by positivity)
          _ = (R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) *
                (2 : ℝ) ^ (-((t - s : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by
              rw [mul_assoc, ← Real.rpow_add (by norm_num), mul_assoc,
                ← Real.rpow_add (by norm_num)]
              congr 2; rw [Nat.cast_sub ht.1]; ring
      · have hemp_t : K_t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_t
        change ∑ k ∈ K_t, μ k ≤ _
        rw [hemp_t, Finset.sum_empty]; positivity
    have hs_le : s ≤ S_max :=
      dyadicScale_mono hw p hN (m₁ := ⟨a, ha⟩) (m₂ := ⟨N - 1, by omega⟩) (by dsimp; omega)
    have hreindex :
        ∑ t ∈ Finset.Icc s S_max, (2 : ℝ) ^ (-((t - s : ℕ) : ℝ) * ((1 : ℝ) / 2)) =
          ∑ d ∈ Finset.range (S_max - s + 1), (2 : ℝ) ^ (-((d : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by
      refine Finset.sum_bij (fun t _ ↦ t - s)
        (fun t ht ↦ by rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun d hd ↦ by
          rw [Finset.mem_range] at hd
          exact ⟨s + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    calc
      ∑ t ∈ Finset.Icc s S_max,
          ∑ k ∈ sK.filter (fun k : Fin N ↦ dyadicScale hw p hN k = t), μ k
        ≤ ∑ t ∈ Finset.Icc s S_max,
            (R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) *
              (2 : ℝ) ^ (-((t - s : ℕ) : ℝ) * ((1 : ℝ) / 2)) :=
          Finset.sum_le_sum ht_bound
      _ = (R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) *
            ∑ t ∈ Finset.Icc s S_max, (2 : ℝ) ^ (-((t - s : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by
          rw [← Finset.mul_sum]
      _ ≤ (R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) * B₃ :=
          mul_le_mul_of_nonneg_left
            (by rw [hreindex]
                exact geom_two_rpow_sum_le (by norm_num : (0 : ℝ) < (1 : ℝ) / 2) (S_max - s + 1))
            (by positivity)
      _ = B₃ * R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ)) := by ring
  have hM_le : M ^ (p - 1) ≤ (B₃ * R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) ^ (p - 1) :=
    Real.rpow_le_rpow hM_nonneg hM_bound (by linarith)
  calc
    (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |Φ (leafEmbedding z) -
          Φ ⟨⟨a, Nat.lt_succ_of_le (by omega)⟩, restrictWord (by omega) z⟩| ^ p
      ≤ (2 : ℝ) ^ (-((N : ℕ) : ℝ)) *
          (M ^ (p - 1) * ∑ k ∈ sK,
            ((2 : ℝ) ^ ((k.1 : ℕ) : ℝ) * w k) *
              ((2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
                ∑ z : Fin N → α, |eJump k z| ^ p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
        refine le_trans (Finset.sum_le_sum fun z _ ↦ hpoint z) ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
          (Real.rpow_nonneg hM_nonneg _)
        simp_rw [← mul_assoc]
        rw [← Finset.mul_sum, mul_assoc]
    _ = M ^ (p - 1) *
          (((1 : ℝ) / 2) * ∑ k ∈ sK,
            (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
              levelEnergy w p Φ k) := by
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-((N : ℕ) : ℝ))) (M ^ (p - 1)), mul_assoc]
        congr 1; rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [levelEnergy, eJump]
        have hs := sum_restrictWord_eq hα (by have := k.2; omega : k.1 + 1 ≤ N)
          (fun u : Fin (k.1 + 1) → α ↦ |Φ ⟨k.castSucc, parentWord u⟩ - Φ ⟨k.succ, u⟩| ^ p)
        have h2pow :
            (2 : ℝ) ^ ((k.1 : ℕ) : ℝ) * (2 : ℝ) ^ (-((k.1 + 1 : ℕ) : ℝ)) = (1 : ℝ) / 2 := by
          rw [← Real.rpow_add (by norm_num), Nat.cast_add, Nat.cast_one,
            show ((k.1 : ℕ) : ℝ) + -(((k.1 : ℕ) : ℝ) + 1) = -1 by ring, Real.rpow_neg_one, one_div]
        calc
          (2 : ℝ) ^ (-((N : ℕ) : ℝ)) *
              (((2 : ℝ) ^ ((k.1 : ℕ) : ℝ) * w k) *
                ((2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
                  ∑ z : Fin N → α,
                    |Φ ⟨k.castSucc,
                        parentWord (restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z)⟩ -
                      Φ ⟨k.succ,
                        restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z⟩| ^ p))
            = w k * (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
                ((2 : ℝ) ^ ((k.1 : ℕ) : ℝ) *
                  ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
                    |Φ ⟨k.castSucc,
                        parentWord (restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z)⟩ -
                      Φ ⟨k.succ,
                        restrictWord (by change k.1 + 1 ≤ N; have := k.2; omega) z⟩| ^ p)) := by
              ring
          _ = w k * (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
                ((2 : ℝ) ^ ((k.1 : ℕ) : ℝ) *
                  ((2 : ℝ) ^ (-((k.1 + 1 : ℕ) : ℝ)) *
                    ∑ u : Fin (k.1 + 1) → α,
                      |Φ ⟨k.castSucc, parentWord u⟩ - Φ ⟨k.succ, u⟩| ^ p)) := by rw [← hs]
          _ = (1 : ℝ) / 2 *
                ((2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
                  (w k * ∑ u : Fin (k.1 + 1) → α,
                    |Φ ⟨k.castSucc, parentWord u⟩ - Φ ⟨k.succ, u⟩| ^ p)) := by
              rw [← mul_assoc ((2 : ℝ) ^ ((k.1 : ℕ) : ℝ)), h2pow]; ring
    _ ≤ (B₃ * R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) ^ (p - 1) *
          (((1 : ℝ) / 2) * ∑ k ∈ sK,
            (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
              levelEnergy w p Φ k) :=
        mul_le_mul_of_nonneg_right hM_le
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (Real.rpow_nonneg (by norm_num) _) (levelEnergy_nonneg hw p Φ k)))

/-! ### 3. Dyadic Block Estimates and Uniform $L^{1,p}$ Extension Bounds -/

private noncomputable def seriesBlockSum {α : Type*} [Fintype α] {N : ℕ} {w : Fin N → ℝ}
    (hw : ∀ k : Fin N, 0 < w k) (p : ℝ) (hN : 0 < N) (φ : (Fin N → α) → ℝ)
    (j : Fin N) (s : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
    |∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ j.1 ∧ dyadicScale hw p hN m = s),
      (scaledSeriesRes w p m)⁻¹ *
        leafStepDiff φ (by have := m.2; omega)
          (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p

private theorem series_scale_block_bound {α : Type*} [Fintype α] (hα : Fintype.card α = 2)
    {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k) {p : ℝ} (hp : 1 < p) (hN : 0 < N)
    (φ : (Fin N → α) → ℝ) (Φ : Vertex α N → ℝ)
    (hΦ : ∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) (j : Fin N) (s : ℕ) :
    seriesBlockSum hw p hN φ j s ≤
      ((1 : ℝ) / 2) *
        ((1 - (2 : ℝ) ^ (-((1 : ℝ) / 2)))⁻¹ ^ (p - 1) * (8 : ℝ) ^ p *
          (scaledSeriesRes w p ⟨0, hN⟩)⁻¹ * (2 : ℝ) ^ ((s : ℕ) : ℝ)) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ s ≤ dyadicScale hw p hN k),
          (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
            levelEnergy w p Φ k := by
  let R₀ : ℝ := scaledSeriesRes w p ⟨0, hN⟩
  have hR₀_pos : 0 < R₀ := scaledSeriesRes_pos hw p ⟨0, hN⟩
  let B₃ : ℝ := halfGeomBound
  have hB₃_pos : 0 < B₃ := halfGeomBound_pos
  let I_js := Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ j.1 ∧ dyadicScale hw p hN m = s)
  by_cases hne : I_js.Nonempty
  · let m_lo : Fin N := I_js.min' hne
    let m_hi : Fin N := I_js.max' hne
    have hm_lo_mem : m_lo ∈ I_js := Finset.min'_mem I_js hne
    have hm_hi_mem : m_hi ∈ I_js := Finset.max'_mem I_js hne
    have hm_lo_lt : m_lo.1 < N := m_lo.2
    have hm_hi_lt : m_hi.1 < N := m_hi.2
    simp only [I_js, Finset.mem_filter, Finset.mem_univ, true_and] at hm_lo_mem hm_hi_mem
    have hab : m_lo.1 ≤ m_hi.1 := Finset.min'_le I_js m_hi (Finset.max'_mem I_js hne)
    let c : ℕ → ℝ := fun m ↦
      if hm : m < N then (scaledSeriesRes w p ⟨m, hm⟩)⁻¹
      else (scaledSeriesRes w p ⟨N - 1, by omega⟩)⁻¹
    have hc0 : ∀ m, 0 ≤ c m := fun m ↦ by
      dsimp only [c]; split_ifs <;> exact inv_nonneg.mpr (le_of_lt (scaledSeriesRes_pos hw p _))
    have hc_mono : ∀ m, c m ≤ c (m + 1) := by
      intro m; dsimp only [c]; split_ifs with h1 h2 h2
      · exact inv_anti₀ (scaledSeriesRes_pos hw p _)
          (scaledSeriesRes_anti hw p m (m + 1) (Nat.le_succ m) h2)
      · have hmN : m = N - 1 := by omega
        subst hmN; exact le_rfl
      · omega
      · exact le_rfl
    let M : ℝ := 4 * R₀⁻¹ * (2 : ℝ) ^ ((s : ℕ) : ℝ)
    have hM_nonneg : 0 ≤ M := by positivity
    have hM : 2 * c m_hi.1 ≤ M := by
      dsimp only [c, M]; simp only [hm_hi_lt, ↓reduceDIte]
      have hlo := dyadicScale_lo hw p hN m_hi; rw [hm_hi_mem.2] at hlo
      have hinv : (scaledSeriesRes w p m_hi)⁻¹ ≤ (R₀ * (2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)))⁻¹ :=
        inv_anti₀ (mul_pos hR₀_pos (Real.rpow_pos_of_pos (by norm_num) _)) (le_of_lt hlo)
      have hinv_eq : (R₀ * (2 : ℝ) ^ (-((s + 1 : ℕ) : ℝ)))⁻¹ =
          2 * R₀⁻¹ * (2 : ℝ) ^ ((s : ℕ) : ℝ) := by
        rw [mul_inv, Real.rpow_neg (by norm_num), inv_inv, Nat.cast_add, Nat.cast_one,
          Real.rpow_add (by norm_num), Real.rpow_one]; ring
      linarith
    let U : ℝ :=
      (2 : ℝ) ^ p * ((B₃ * R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) ^ (p - 1) *
        (((1 : ℝ) / 2) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ m_lo.1 ≤ k.1),
            (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
              levelEnergy w p Φ k))
    have hU_nonneg : 0 ≤ U := by
      dsimp only [U]
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (mul_nonneg (by positivity)
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
            mul_nonneg (Real.rpow_nonneg (by norm_num) _) (levelEnergy_nonneg hw p Φ k))))
    let avgDiff (r : ℕ) (z : Fin N → α) : ℝ :=
      if hr : r ≤ N then
        |leafAverage hr φ (restrictWord hr z) -
          leafAverage (Nat.le_of_lt hm_lo_lt) φ (restrictWord (Nat.le_of_lt hm_lo_lt) z)| ^ p
      else 0
    have hpoint_z : ∀ z : Fin N → α,
        |∑ m ∈ I_js, (scaledSeriesRes w p m)⁻¹ *
            leafStepDiff φ (by have := m.2; omega)
              (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p ≤
          M ^ (p - 1) *
            (c m_hi.1 * avgDiff (m_hi.1 + 1) z +
              ∑ m ∈ Finset.Ico m_lo.1 m_hi.1, (c (m + 1) - c m) * avgDiff (m + 1) z) := by
      intro z
      let A : ℕ → ℝ := fun r ↦ if hr : r ≤ N then leafAverage hr φ (restrictWord hr z) else 0
      have hreindex :
          ∑ m ∈ I_js, (scaledSeriesRes w p m)⁻¹ *
              leafStepDiff φ (by have := m.2; omega)
                (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z) =
            ∑ m ∈ Finset.Icc m_lo.1 m_hi.1, c m * (A (m + 1) - A m) := by
        refine Finset.sum_bij (fun m _ ↦ m.1)
          (fun m hm ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le I_js m hm, Finset.le_max' I_js m hm⟩)
          (fun m₁ _ m₂ _ h ↦ Fin.ext h)
          (fun m hm ↦ by
            rw [Finset.mem_Icc] at hm
            have hmN : m < N := lt_of_le_of_lt hm.2 hm_hi_lt
            refine ⟨⟨m, hmN⟩, ?_, rfl⟩
            simp only [I_js, Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := dyadicScale_mono hw p hN (m₁ := m_lo) (m₂ := ⟨m, hmN⟩) hm.1
            have h2 := dyadicScale_mono hw p hN (m₁ := ⟨m, hmN⟩) (m₂ := m_hi) hm.2
            exact ⟨le_trans hm.2 hm_hi_mem.1, by omega⟩)
          (fun m _ ↦ by
            have hm_lt : m.1 < N := m.2
            dsimp only [c, A]; rw [leafStepDiff_def]
            simp only [hm_lt, show m.1 + 1 ≤ N by omega, Nat.le_of_lt hm_lt, ↓reduceDIte]; rfl)
      rw [hreindex]
      have habel := abel_sum_abs_le hab hc0 hc_mono A hp hM
      have hA_top : |A (m_hi.1 + 1) - A m_lo.1| ^ p = avgDiff (m_hi.1 + 1) z := by
        dsimp only [A, avgDiff]
        simp only [show m_hi.1 + 1 ≤ N by omega, Nat.le_of_lt hm_lo_lt, ↓reduceDIte]
      rw [hA_top] at habel
      refine le_trans habel (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM_nonneg _))
      refine add_le_add_right (Finset.sum_le_sum fun m hm ↦ ?_) _
      rw [Finset.mem_Ico] at hm
      dsimp only [A, avgDiff]
      simp only [show m + 1 ≤ N by omega, Nat.le_of_lt hm_lo_lt, ↓reduceDIte, le_rfl]
    have havg_bound : ∀ {r : ℕ} (hr : r ≤ N) (har : m_lo.1 ≤ r),
        (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α, avgDiff r z ≤ U := by
      intro r hr har
      have hdiff : ∀ z : Fin N → α, avgDiff r z =
          |leafAverage hr φ (restrictWord hr z) -
            leafAverage (Nat.le_of_lt hm_lo_lt) φ (restrictWord (Nat.le_of_lt hm_lo_lt) z)| ^ p :=
        fun z ↦ by dsimp only [avgDiff]; simp only [hr, ↓reduceDIte]
      simp_rw [hdiff]
      refine le_trans (avg_prefix_diff_rpow_le hα (Nat.le_of_lt hm_lo_lt) hr har φ Φ hΦ hp) ?_
      dsimp only [U]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
      have hres := leaf_minus_prefix_res_rpow_le hα hm_lo_lt w hw Φ hp
      have hs_eq : dyadicScale hw p (by omega) ⟨m_lo.1, hm_lo_lt⟩ = s := hm_lo_mem.2
      rwa [hs_eq] at hres
    have hblock_U : seriesBlockSum hw p hN φ j s ≤ M ^ p * U := by
      calc
        seriesBlockSum hw p hN φ j s
          ≤ (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
              M ^ (p - 1) *
                (c m_hi.1 * avgDiff (m_hi.1 + 1) z +
                  ∑ m ∈ Finset.Ico m_lo.1 m_hi.1, (c (m + 1) - c m) * avgDiff (m + 1) z) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hpoint_z z)
              (Real.rpow_nonneg (by norm_num) _)
        _ = M ^ (p - 1) *
              (c m_hi.1 * ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α, avgDiff (m_hi.1 + 1) z) +
                ∑ m ∈ Finset.Ico m_lo.1 m_hi.1,
                  (c (m + 1) - c m) *
                    ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α, avgDiff (m + 1) z)) := by
            rw [← Finset.mul_sum, ← mul_assoc,
              mul_comm ((2 : ℝ) ^ (-((N : ℕ) : ℝ))) (M ^ (p - 1)), mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
            simp_rw [← Finset.mul_sum]
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-((N : ℕ) : ℝ))) (c m_hi.1), mul_assoc,
              Finset.sum_comm]
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← mul_assoc (c (m + 1) - c m : ℝ)]; symm; rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z _ ↦ by ring
        _ ≤ M ^ (p - 1) *
              ((c m_hi.1 + ∑ m ∈ Finset.Ico m_lo.1 m_hi.1, (c (m + 1) - c m)) * U) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hM_nonneg _)
            rw [add_mul, Finset.sum_mul]
            refine add_le_add (mul_le_mul_of_nonneg_left (havg_bound (by omega) (by omega)) (hc0 _))
              (Finset.sum_le_sum fun m hm ↦ ?_)
            rw [Finset.mem_Ico] at hm
            exact mul_le_mul_of_nonneg_left (havg_bound (by omega) (by omega))
              (sub_nonneg.mpr (hc_mono m))
        _ ≤ M ^ (p - 1) * (M * U) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right ?_ hU_nonneg) (Real.rpow_nonneg hM_nonneg _)
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
            rw [hd] at hM ⊢; exact le_trans (abel_coeff_sum_le c hc0 hc_mono d m_lo.1) hM
        _ = M ^ p * U := by
            have hM_ne : M ≠ 0 := by positivity
            have hM_pow : M ^ (p - 1) * M = M ^ p := by
              rw [Real.rpow_sub_one hM_ne p, div_mul_cancel₀ _ hM_ne]
            rw [← mul_assoc, hM_pow]
    have hM_mul :
        M ^ p * ((2 : ℝ) ^ p * (B₃ * R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) ^ (p - 1)) =
          B₃ ^ (p - 1) * (8 : ℝ) ^ p * R₀⁻¹ * (2 : ℝ) ^ ((s : ℕ) : ℝ) := by
      dsimp only [M]
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) _),
        Real.mul_rpow (by norm_num) (inv_nonneg.mpr (le_of_lt hR₀_pos)),
        ← Real.rpow_mul (by norm_num), Real.inv_rpow (le_of_lt hR₀_pos),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) _),
        Real.mul_rpow (le_of_lt hB₃_pos) (le_of_lt hR₀_pos),
        ← Real.rpow_mul (by norm_num)]
      have h8 : (4 : ℝ) ^ p * (2 : ℝ) ^ p = (8 : ℝ) ^ p := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      have hR : R₀ ^ (-p) * R₀ ^ (p - 1) = R₀⁻¹ := by
        rw [← Real.rpow_add hR₀_pos, show -p + (p - 1) = -1 by ring, Real.rpow_neg_one]
      have h2s : (2 : ℝ) ^ (((s : ℕ) : ℝ) * p) * (2 : ℝ) ^ (-((s : ℕ) : ℝ) * (p - 1)) =
          (2 : ℝ) ^ ((s : ℕ) : ℝ) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      calc
        (4 : ℝ) ^ p * (R₀ ^ p)⁻¹ * (2 : ℝ) ^ (((s : ℕ) : ℝ) * p) *
            ((2 : ℝ) ^ p * (B₃ ^ (p - 1) * R₀ ^ (p - 1) * (2 : ℝ) ^ (-((s : ℕ) : ℝ) * (p - 1))))
          = B₃ ^ (p - 1) * ((4 : ℝ) ^ p * (2 : ℝ) ^ p) * (R₀ ^ (-p) * R₀ ^ (p - 1)) *
              ((2 : ℝ) ^ (((s : ℕ) : ℝ) * p) * (2 : ℝ) ^ (-((s : ℕ) : ℝ) * (p - 1))) := by
            rw [Real.rpow_neg (le_of_lt hR₀_pos)]; ring
        _ = B₃ ^ (p - 1) * (8 : ℝ) ^ p * R₀⁻¹ * (2 : ℝ) ^ ((s : ℕ) : ℝ) := by rw [h8, hR, h2s]
    refine le_trans hblock_U ?_
    dsimp only [U]
    have hassoc :
        M ^ p * ((2 : ℝ) ^ p * ((B₃ * R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) ^ (p - 1) *
            (((1 : ℝ) / 2) *
              ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ m_lo.1 ≤ k.1),
                (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
                  levelEnergy w p Φ k))) =
          ((1 : ℝ) / 2) *
            (M ^ p * ((2 : ℝ) ^ p * (B₃ * R₀ * (2 : ℝ) ^ (-((s : ℕ) : ℝ))) ^ (p - 1))) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ m_lo.1 ≤ k.1),
              (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
                levelEnergy w p Φ k := by ring
    rw [hassoc, hM_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ ↦
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (levelEnergy_nonneg hw p Φ k)
    intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [← hm_lo_mem.2]; exact dyadicScale_mono hw p hN hk
  · have hemp : I_js = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hzero : seriesBlockSum hw p hN φ j s = 0 := by
      dsimp only [seriesBlockSum]
      rw [show Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ j.1 ∧ dyadicScale hw p hN m = s) = I_js
        from rfl, hemp]
      simp [Real.zero_rpow (by linarith : p ≠ 0)]
    rw [hzero, show (1 - (2 : ℝ) ^ (-((1 : ℝ) / 2)))⁻¹ = halfGeomBound from rfl]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (levelEnergy_nonneg hw p Φ k)

private theorem series_level_scale_bound {α : Type*} [Fintype α]
    {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k : Fin N, 0 < w k) {p : ℝ} (hp : 1 < p) (hN : 0 < N)
    (φ : (Fin N → α) → ℝ) (j : Fin N) :
    (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |∑ m : Fin (j.1 + 1),
          (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
            leafStepDiff φ (by have := m.2; omega)
              (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p ≤
      ((1 - (2 : ℝ) ^ (-(1 / (2 * (p - 1)))))⁻¹) ^ (p - 1) *
        ∑ s ∈ Finset.Iic (dyadicScale hw p hN j),
          (2 : ℝ) ^ (((dyadicScale hw p hN j - s : ℕ) : ℝ) / 2) * seriesBlockSum hw p hN φ j s := by
  let η : ℝ := 1 / (2 * (p - 1))
  have hη_pos : 0 < η := div_pos zero_lt_one (by linarith)
  let B₂ : ℝ := (1 - (2 : ℝ) ^ (-η))⁻¹
  have hB₂_pos : 0 < B₂ := by
    have hlt : (2 : ℝ) ^ (-η) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hη_pos)
    exact inv_pos.mpr (by linarith)
  let sJ := Finset.Iic (dyadicScale hw p hN j)
  let ν : ℕ → ℝ := fun s ↦ (2 : ℝ) ^ (-((dyadicScale hw p hN j - s : ℕ) : ℝ) * η)
  have hν_sum : ∑ s ∈ sJ, ν s ≤ B₂ := by
    rw [sum_Iic_sub_eq (dyadicScale hw p hN j) (fun d ↦ (2 : ℝ) ^ (-((d : ℕ) : ℝ) * η))]
    exact geom_two_rpow_sum_le hη_pos (dyadicScale hw p hN j + 1)
  have hpoint_z : ∀ z : Fin N → α,
      |∑ m : Fin (j.1 + 1),
          (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
            leafStepDiff φ (by have := m.2; omega)
              (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p ≤
        B₂ ^ (p - 1) *
          ∑ s ∈ sJ,
            (2 : ℝ) ^ (((dyadicScale hw p hN j - s : ℕ) : ℝ) / 2) *
              |∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ j.1 ∧ dyadicScale hw p hN m = s),
                (scaledSeriesRes w p m)⁻¹ *
                  leafStepDiff φ (by have := m.2; omega)
                    (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p := by
    intro z
    let f_z : Fin N → ℝ := fun m ↦ (scaledSeriesRes w p m)⁻¹ *
      leafStepDiff φ (by have := m.2; omega) (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)
    have hpart :
        ∑ m : Fin (j.1 + 1), f_z ⟨m.1, by have := m.2; omega⟩ =
          ∑ s ∈ sJ,
            ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ j.1 ∧ dyadicScale hw p hN m = s),
              f_z m := by
      have hbij : ∑ m : Fin (j.1 + 1), f_z ⟨m.1, by have := m.2; omega⟩ =
          ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ j.1), f_z m := by
        refine Finset.sum_bij (fun m _ ↦ (⟨m.1, by have := m.2; omega⟩ : Fin N))
          (fun m _ ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := m.2; omega)
          (fun m₁ _ m₂ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun m hm ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact ⟨⟨m.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, ← Finset.sum_biUnion]
      · congr 1; ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, sJ,
          Finset.mem_Iic]
        exact ⟨fun hm ↦ ⟨dyadicScale hw p hN m, dyadicScale_mono hw p hN hm, hm, rfl⟩,
          fun ⟨_, _, hm, _⟩ ↦ hm⟩
      · exact fun s₁ _ s₂ _ hne ↦ Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by
          simp only [Finset.mem_filter] at hm₁ hm₂; exact hne (hm₁.2.2.symm.trans hm₂.2.2)
    rw [hpart]
    let x : ℕ → ℝ := fun s ↦ (ν s)⁻¹ *
      |∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ j.1 ∧ dyadicScale hw p hN m = s), f_z m|
    have habs_le :
        |∑ s ∈ sJ,
            ∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ j.1 ∧ dyadicScale hw p hN m = s),
              f_z m| ≤
          ∑ s ∈ sJ, ν s * x s := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ ↦ ?_)
      dsimp only [x, ν]
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)), one_mul]
    have hholder := rpow_sum_mul_le_of_weights sJ ν x
      (fun s _ ↦ Real.rpow_nonneg (by norm_num) _)
      (fun s _ ↦ mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _)) (abs_nonneg _))
      hp hν_sum
    refine le_trans (Real.rpow_le_rpow (abs_nonneg _) habs_le (by linarith)) ?_
    refine le_trans hholder (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_)
      (Real.rpow_nonneg (le_of_lt hB₂_pos) _))
    dsimp only [x, ν]
    rw [Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg (by norm_num) _)) (abs_nonneg _),
      ← mul_assoc, Real.inv_rpow (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num)]
    have hν_ne : (2 : ℝ) ^ (-((dyadicScale hw p hN j - s : ℕ) : ℝ) * η) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    have hsplit : (2 : ℝ) ^ (-((dyadicScale hw p hN j - s : ℕ) : ℝ) * η * p) =
        (2 : ℝ) ^ (-((dyadicScale hw p hN j - s : ℕ) : ℝ) * η) *
          (2 : ℝ) ^ (-((dyadicScale hw p hN j - s : ℕ) : ℝ) * η * (p - 1)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hexp : -((dyadicScale hw p hN j - s : ℕ) : ℝ) * η * (p - 1) =
        -(((dyadicScale hw p hN j - s : ℕ) : ℝ) / 2) := by
      dsimp only [η]; have hp_ne : p - 1 ≠ 0 := by linarith
      field_simp [hp_ne]
    rw [hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hν_ne, one_mul, hexp,
      Real.rpow_neg (by norm_num), inv_inv]
  calc
    (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
        |∑ m : Fin (j.1 + 1),
          (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
            leafStepDiff φ (by have := m.2; omega)
              (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p
      ≤ (2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
          B₂ ^ (p - 1) *
            ∑ s ∈ sJ,
              (2 : ℝ) ^ (((dyadicScale hw p hN j - s : ℕ) : ℝ) / 2) *
                |∑ m ∈ Finset.univ.filter (fun m : Fin N ↦ m.1 ≤ j.1 ∧ dyadicScale hw p hN m = s),
                  (scaledSeriesRes w p m)⁻¹ *
                    leafStepDiff φ (by have := m.2; omega)
                      (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ ↦ hpoint_z z)
          (Real.rpow_nonneg (by norm_num) _)
    _ = B₂ ^ (p - 1) *
          ∑ s ∈ sJ,
            (2 : ℝ) ^ (((dyadicScale hw p hN j - s : ℕ) : ℝ) / 2) *
              seriesBlockSum hw p hN φ j s := by
        simp_rw [← Finset.mul_sum]
        rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-((N : ℕ) : ℝ))) (B₂ ^ (p - 1)), mul_assoc]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp only [seriesBlockSum]
        symm
        rw [← mul_assoc ((2 : ℝ) ^ (((dyadicScale hw p hN j - s : ℕ) : ℝ) / 2)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ by ring

/-- Uniform `L^{1,p}` energy bound for the Fefferman--Klartag linear extension operator:
for every `p > 1`, there exists `C > 0` depending only on `p` such that for every `N`,
every positive edge weight `w : Fin N → ℝ`, every boundary function `φ : (Fin N → α) → ℝ`,
and every extension `Φ : Vertex α N → ℝ` agreeing with `φ` on the leaves,
`energy w p (linearExtensionOp w p φ) ≤ C * energy w p Φ`. -/
theorem linearExtensionOp_energy_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [Fintype α], Fintype.card α = 2 → ∀ {N : ℕ} {w : Fin N → ℝ},
        (∀ k : Fin N, 0 < w k) → ∀ (φ : (Fin N → α) → ℝ) (Φ : Vertex α N → ℝ),
          (∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) →
            energy w p (linearExtensionOp w p φ) ≤ C * energy w p Φ := by
  let B₂ : ℝ := (1 - (2 : ℝ) ^ (-(1 / (2 * (p - 1)))))⁻¹
  have hB₂_pos : 0 < B₂ := by
    have hlt : (2 : ℝ) ^ (-(1 / (2 * (p - 1)))) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (neg_lt_zero.mpr (div_pos zero_lt_one (by linarith)))
    exact inv_pos.mpr (by linarith)
  let B₃ : ℝ := halfGeomBound
  have hB₃_pos : 0 < B₃ := halfGeomBound_pos
  let B₄ : ℝ := (1 - (2 : ℝ) ^ (-((p - 1) / 2)))⁻¹
  have hB₄_pos : 0 < B₄ := by
    have hlt : (2 : ℝ) ^ (-((p - 1) / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact inv_pos.mpr (by linarith)
  let C : ℝ := max 1 (B₄ * B₃ * B₃ ^ (p - 1) * B₂ ^ (p - 1) * (8 : ℝ) ^ p)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro α _ hα N w hw φ Φ hΦ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [energy_def, energy_def]; simp
  let R₀ : ℝ := scaledSeriesRes w p ⟨0, hN⟩
  have hR₀_pos : 0 < R₀ := scaledSeriesRes_pos hw p ⟨0, hN⟩
  let S_max : ℕ := dyadicScale hw p hN ⟨N - 1, by omega⟩
  have hscale_le_max : ∀ m : Fin N, dyadicScale hw p hN m ≤ S_max := fun m ↦
    dyadicScale_mono hw p hN (by change m.1 ≤ N - 1; have := m.2; omega)
  let outerCoeff : ℝ := B₃ ^ (p - 1) * B₂ ^ (p - 1) * ((8 : ℝ) ^ p * R₀⁻¹)
  have houter_nonneg : 0 ≤ outerCoeff := by positivity
  let jTerm (j : Fin N) (s : ℕ) : ℝ :=
    scaledResTerm w p j * (2 : ℝ) ^ (((dyadicScale hw p hN j - s : ℕ) : ℝ) / 2) *
      (2 : ℝ) ^ ((s : ℕ) : ℝ)
  let kSum (s : ℕ) : ℝ :=
    ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ s ≤ dyadicScale hw p hN k),
      (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) * levelEnergy w p Φ k
  have htotal :
      energy w p (linearExtensionOp w p φ) ≤
        outerCoeff * ∑ s ∈ Finset.Iic S_max,
          (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ s ≤ dyadicScale hw p hN j), jTerm j s) *
            kSum s := by
    calc
      energy w p (linearExtensionOp w p φ)
        = ∑ j : Fin N, (2 * scaledResTerm w p j) *
            ((2 : ℝ) ^ (-((N : ℕ) : ℝ)) * ∑ z : Fin N → α,
              |∑ m : Fin (j.1 + 1),
                (scaledSeriesRes w p ⟨m.1, by have := m.2; omega⟩)⁻¹ *
                  leafStepDiff φ (by have := m.2; omega)
                    (restrictWord (by have := m.2; omega : m.1 + 1 ≤ N) z)| ^ p) :=
          energy_linearExtensionOp_eq hα hw hp φ
      _ ≤ ∑ j : Fin N, (2 * scaledResTerm w p j) *
            (B₂ ^ (p - 1) * ∑ s ∈ Finset.Iic (dyadicScale hw p hN j),
              (2 : ℝ) ^ (((dyadicScale hw p hN j - s : ℕ) : ℝ) / 2) *
                seriesBlockSum hw p hN φ j s) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (series_level_scale_bound hw hp hN φ j)
              (mul_nonneg (by norm_num) (le_of_lt (scaledResTerm_pos hw p j)))
      _ ≤ ∑ j : Fin N, (2 * scaledResTerm w p j) *
            (B₂ ^ (p - 1) * ∑ s ∈ Finset.Iic (dyadicScale hw p hN j),
              (2 : ℝ) ^ (((dyadicScale hw p hN j - s : ℕ) : ℝ) / 2) *
                (((1 : ℝ) / 2) * (B₃ ^ (p - 1) * (8 : ℝ) ^ p * R₀⁻¹ * (2 : ℝ) ^ ((s : ℕ) : ℝ)) *
                  kSum s)) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun s _ ↦
                  mul_le_mul_of_nonneg_left (series_scale_block_bound hα hw hp hN φ Φ hΦ j s)
                    (Real.rpow_nonneg (by norm_num) _))
                (Real.rpow_nonneg (le_of_lt hB₂_pos) _))
              (mul_nonneg (by norm_num) (le_of_lt (scaledResTerm_pos hw p j)))
      _ = outerCoeff * ∑ j : Fin N,
            ∑ s ∈ Finset.Iic (dyadicScale hw p hN j), jTerm j s * kSum s := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          dsimp only [outerCoeff, jTerm]; ring
      _ = outerCoeff * ∑ s ∈ Finset.Iic S_max,
            (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ s ≤ dyadicScale hw p hN j), jTerm j s) *
              kSum s := by
          congr 1
          have hswap :
              ∑ j : Fin N, ∑ s ∈ Finset.Iic (dyadicScale hw p hN j), jTerm j s * kSum s =
                ∑ j : Fin N, ∑ s ∈ Finset.Iic S_max,
                  if s ≤ dyadicScale hw p hN j then jTerm j s * kSum s else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter]; congr 1; ext s
            simp only [Finset.mem_Iic, Finset.mem_filter]
            exact ⟨fun hs ↦ ⟨le_trans hs (hscale_le_max j), hs⟩, fun hs ↦ hs.2⟩
          rw [hswap, Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_mul]
  have hj_scale_sum : ∀ s ∈ Finset.Iic S_max,
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ s ≤ dyadicScale hw p hN j), jTerm j s) ≤
        B₃ * R₀ := by
    intro s hs; rw [Finset.mem_Iic] at hs
    have hpart :
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ s ≤ dyadicScale hw p hN j), jTerm j s =
          ∑ t ∈ Finset.Icc s S_max,
            ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ dyadicScale hw p hN j = t), jTerm j s := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
        exact ⟨fun hsj ↦ ⟨dyadicScale hw p hN j, ⟨hsj, hscale_le_max j⟩, rfl⟩,
          fun ⟨_, ⟨hst, _⟩, hjt⟩ ↦ hjt ▸ hst⟩
      · exact fun t₁ _ t₂ _ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
          simp only [Finset.mem_filter] at hj₁ hj₂; exact hne (hj₁.2.symm.trans hj₂.2)
    rw [hpart]
    have ht_bound : ∀ t ∈ Finset.Icc s S_max,
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ dyadicScale hw p hN j = t), jTerm j s ≤
          R₀ * (2 : ℝ) ^ (-((t - s : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by
      intro t ht; rw [Finset.mem_Icc] at ht
      let J_t := Finset.univ.filter (fun j : Fin N ↦ dyadicScale hw p hN j = t)
      by_cases hne_t : J_t.Nonempty
      · let j_min : Fin N := J_t.min' hne_t
        have hj_min_mem : j_min ∈ J_t := Finset.min'_mem J_t hne_t
        simp only [J_t, Finset.mem_filter, Finset.mem_univ, true_and] at hj_min_mem
        have hsum_res : ∑ j ∈ J_t, scaledResTerm w p j ≤ scaledSeriesRes w p j_min := by
          have hj_min_lt : j_min.1 < N := j_min.2
          have hsub : J_t ⊆ Finset.univ.filter
              (fun j : Fin N ↦ j_min.1 ≤ j.1 ∧ j.1 ≤ j_min.1 + (N - 1 - j_min.1)) := by
            intro j hj
            have hle := Finset.min'_le J_t j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := j.2; omega
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
            le_of_lt (scaledResTerm_pos hw p j)) ?_
          exact sum_scaledResTerm_le hw p (N - 1 - j_min.1) j_min.1 (by omega)
        have hscale_j_min : scaledSeriesRes w p j_min ≤ R₀ * (2 : ℝ) ^ (-((t : ℕ) : ℝ)) := by
          have h := dyadicScale_hi hw p hN j_min; rwa [hj_min_mem] at h
        calc
          ∑ j ∈ J_t, jTerm j s
            = (∑ j ∈ J_t, scaledResTerm w p j) *
                ((2 : ℝ) ^ (((t - s : ℕ) : ℝ) / 2) * (2 : ℝ) ^ ((s : ℕ) : ℝ)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
              simp only [J_t, Finset.mem_filter, Finset.mem_univ, true_and] at hj
              dsimp only [jTerm]; rw [hj, mul_assoc]
          _ ≤ (R₀ * (2 : ℝ) ^ (-((t : ℕ) : ℝ))) *
                ((2 : ℝ) ^ (((t - s : ℕ) : ℝ) / 2) * (2 : ℝ) ^ ((s : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_trans hsum_res hscale_j_min) (by positivity)
          _ = R₀ * (2 : ℝ) ^ (-((t - s : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by
              rw [mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 2; rw [Nat.cast_sub ht.1]; ring
      · have hemp_t : J_t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne_t
        change ∑ j ∈ J_t, jTerm j s ≤ _
        rw [hemp_t, Finset.sum_empty]; positivity
    refine le_trans (Finset.sum_le_sum ht_bound) ?_
    rw [← Finset.mul_sum, mul_comm B₃ R₀]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hR₀_pos)
    have hreindex :
        ∑ t ∈ Finset.Icc s S_max, (2 : ℝ) ^ (-((t - s : ℕ) : ℝ) * ((1 : ℝ) / 2)) =
          ∑ d ∈ Finset.range (S_max - s + 1), (2 : ℝ) ^ (-((d : ℕ) : ℝ) * ((1 : ℝ) / 2)) := by
      refine Finset.sum_bij (fun t _ ↦ t - s)
        (fun t ht ↦ by rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega)
        (fun t₁ ht₁ t₂ ht₂ h ↦ by rw [Finset.mem_Icc] at ht₁ ht₂; omega)
        (fun d hd ↦ by
          rw [Finset.mem_range] at hd
          exact ⟨s + d, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    rw [hreindex]
    exact geom_two_rpow_sum_le (by norm_num : (0 : ℝ) < (1 : ℝ) / 2) (S_max - s + 1)
  have hk_scale_sum : ∀ k : Fin N,
      (∑ s ∈ Finset.Iic (dyadicScale hw p hN k),
        (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2))) ≤ B₄ := by
    intro k
    rw [sum_Iic_sub_eq (dyadicScale hw p hN k)
      (fun d ↦ (2 : ℝ) ^ (-((d : ℕ) : ℝ) * ((p - 1) / 2)))]
    exact geom_two_rpow_sum_le (by linarith) (dyadicScale hw p hN k + 1)
  calc
    energy w p (linearExtensionOp w p φ)
      ≤ outerCoeff * ∑ s ∈ Finset.Iic S_max, (B₃ * R₀) * kSum s :=
        le_trans htotal
          (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun s hs ↦
              mul_le_mul_of_nonneg_right (hj_scale_sum s hs)
                (Finset.sum_nonneg fun k _ ↦
                  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (levelEnergy_nonneg hw p Φ k)))
            houter_nonneg)
    _ = (outerCoeff * (B₃ * R₀)) *
          ∑ k : Fin N,
            (∑ s ∈ Finset.Iic (dyadicScale hw p hN k),
              (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2))) *
              levelEnergy w p Φ k := by
        rw [← Finset.mul_sum, ← mul_assoc]; congr 1
        have hswap :
            ∑ s ∈ Finset.Iic S_max, kSum s =
              ∑ s ∈ Finset.Iic S_max, ∑ k : Fin N,
                if s ≤ dyadicScale hw p hN k then
                  (2 : ℝ) ^ (-((dyadicScale hw p hN k - s : ℕ) : ℝ) * ((p - 1) / 2)) *
                    levelEnergy w p Φ k
                else 0 :=
          Finset.sum_congr rfl fun s _ ↦ by dsimp only [kSum]; rw [← Finset.sum_filter]
        rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_mul]; congr 1; ext s
        simp only [Finset.mem_Iic, Finset.mem_filter]
        exact ⟨fun hs ↦ hs.2, fun hs ↦ ⟨le_trans hs (hscale_le_max k), hs⟩⟩
    _ ≤ (outerCoeff * (B₃ * R₀)) * (B₄ * ∑ k : Fin N, levelEnergy w p Φ k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hk_scale_sum k) (levelEnergy_nonneg hw p Φ k)
    _ = (B₄ * B₃ * B₃ ^ (p - 1) * B₂ ^ (p - 1) * (8 : ℝ) ^ p) * energy w p Φ := by
        rw [energy_def]; dsimp only [outerCoeff, levelEnergy]
        have hR : R₀⁻¹ * R₀ = 1 := inv_mul_cancel₀ (ne_of_gt hR₀_pos)
        calc
          B₃ ^ (p - 1) * B₂ ^ (p - 1) * ((8 : ℝ) ^ p * R₀⁻¹) * (B₃ * R₀) *
              (B₄ * ∑ k : Fin N, w k * ∑ u : Fin (k.1 + 1) → α,
                |Φ ⟨k.castSucc, parentWord u⟩ - Φ ⟨k.succ, u⟩| ^ p)
            = (B₄ * B₃ * B₃ ^ (p - 1) * B₂ ^ (p - 1) * (8 : ℝ) ^ p) * (R₀⁻¹ * R₀) *
                ∑ k : Fin N, w k * ∑ u : Fin (k.1 + 1) → α,
                  |Φ ⟨k.castSucc, parentWord u⟩ - Φ ⟨k.succ, u⟩| ^ p := by ring
          _ = (B₄ * B₃ * B₃ ^ (p - 1) * B₂ ^ (p - 1) * (8 : ℝ) ^ p) *
                ∑ k : Fin N, w k * ∑ u : Fin (k.1 + 1) → α,
                  |Φ ⟨k.castSucc, parentWord u⟩ - Φ ⟨k.succ, u⟩| ^ p := by rw [hR, mul_one]
    _ ≤ C * energy w p Φ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (energy_nonneg hw p Φ)

/-- Uniform `L^{1,p}` seminorm bound for `linearExtensionOp`: for every `p > 1`, there exists
`C > 0` depending only on `p` such that `seminorm w p (linearExtensionOp w p φ) ≤
C * seminorm w p Φ` for every extension `Φ` of `φ` (hence `≤ C * traceSeminorm w p φ`). -/
theorem linearExtensionOp_seminorm_le {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α : Type*} [Fintype α], Fintype.card α = 2 → ∀ {N : ℕ} {w : Fin N → ℝ},
        (∀ k : Fin N, 0 < w k) → ∀ (φ : (Fin N → α) → ℝ) (Φ : Vertex α N → ℝ),
          (∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) →
            seminorm w p (linearExtensionOp w p φ) ≤ C * seminorm w p Φ := by
  obtain ⟨C₀, hC₀_pos, hE⟩ := linearExtensionOp_energy_le hp
  refine ⟨C₀ ^ (1 / p), Real.rpow_pos_of_pos hC₀_pos _, ?_⟩
  intro α _ hα N w hw φ Φ hΦ
  have hp_pos : 0 < p := by linarith
  have h1p_nonneg : 0 ≤ 1 / p := div_nonneg zero_le_one (le_of_lt hp_pos)
  rw [seminorm_def, seminorm_def, ← Real.mul_rpow (le_of_lt hC₀_pos) (energy_nonneg hw p Φ)]
  exact Real.rpow_le_rpow (energy_nonneg hw p _) (hE hα hw φ Φ hΦ) h1p_nonneg

/-- Existence of a bounded linear extension operator for weighted binary-tree `L^{1,p}` spaces
for all `p > 1`, with operator norm bounded by a constant depending only on `p`. -/
theorem exists_linear_extension_op {p : ℝ} (hp : 1 < p) :
    ∃ (C : ℝ), 0 < C ∧
      ∀ {α : Type*} [Fintype α], Fintype.card α = 2 → ∀ {N : ℕ} {w : Fin N → ℝ},
        (∀ k : Fin N, 0 < w k) →
        ∃ H : ((Fin N → α) → ℝ) →ₗ[ℝ] (Vertex α N → ℝ),
          (∀ (φ : (Fin N → α) → ℝ) (z : Fin N → α), H φ (leafEmbedding z) = φ z) ∧
          ∀ (φ : (Fin N → α) → ℝ) (Φ : Vertex α N → ℝ),
            (∀ z : Fin N → α, Φ (leafEmbedding z) = φ z) →
              seminorm w p (H φ) ≤ C * seminorm w p Φ := by
  obtain ⟨C, hC_pos, hS⟩ := linearExtensionOp_seminorm_le hp
  refine ⟨C, hC_pos, fun {α} _ hα {N} {w} hw ↦ ⟨linearExtensionOp w p,
    linearExtensionOp_leaf hw p, hS hα hw⟩⟩

end BinaryTreeSobolev

end
