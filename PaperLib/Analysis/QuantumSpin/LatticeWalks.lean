/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantumSpin.TorusLattice

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lattice Nearest-Neighbour Random Walks and Torus Crossing Geometry

Nearest-neighbour random walks on $\mathbb{Z}^d$, their periodized torus counts, cut-hyperplane
strip indices, walk reversal--reflection involutions, and half-torus embedding identities:

* `QuantumSpin.walkStep`, `QuantumSpin.walkCount`, `QuantumSpin.walkKernel`: unit steps,
  $N$-step walk counts, and the random-walk interaction kernel on $\mathbb{Z}^d$.
* `QuantumSpin.walkCount_even`, `QuantumSpin.walkCount_flip_invariant`,
  `QuantumSpin.walkCount_eq_card_walks`, `QuantumSpin.summable_walkKernel`: spatial symmetries,
  exact path counting, and summability for $0 \le \lambda < 1$.
* `QuantumSpin.walkPos`, `QuantumSpin.joinWalk`, `QuantumSpin.stripIdx`, `QuantumSpin.reflectZ`,
  `QuantumSpin.revReflectWalk`, `QuantumSpin.crossCount`: lattice trajectory positions, path
  concatenation, strip parity, integer reflections, and crossing counts.
* `QuantumSpin.liftRight`, `QuantumSpin.liftLeft`,
  `QuantumSpin.periodicCoupling_sub_torusReflect_eq`: canonical fundamental-domain lifts from the
  right half-torus and exact periodized walk representation across a torus cut hyperplane.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace QuantumSpin

/-- Unit nearest-neighbour step vector in `ℤ^d` indexed by `(j, b) : Fin d × Bool`
(`+1` in direction `j` when `b = true`, `-1` when `b = false`). -/
def walkStep (d : ℕ) (s : Fin d × Bool) : Fin d → ℤ :=
  fun j ↦ if j = s.1 then (if s.2 then 1 else -1) else 0

@[simp]
theorem walkStep_apply (d : ℕ) (s : Fin d × Bool) (j : Fin d) :
    walkStep d s j = if j = s.1 then (if s.2 then 1 else -1) else 0 :=
  rfl

/-- Number of `N`-step nearest-neighbour random walks on `ℤ^d` from `0` to `z`. -/
def walkCount (d : ℕ) : ℕ → (Fin d → ℤ) → ℕ
  | 0, z => if z = 0 then 1 else 0
  | N + 1, z => ∑ s : Fin d × Bool, walkCount d N (z - walkStep d s)

@[simp]
theorem walkCount_zero (d : ℕ) (z : Fin d → ℤ) :
    walkCount d 0 z = if z = 0 then 1 else 0 :=
  rfl

@[simp]
theorem walkCount_succ (d N : ℕ) (z : Fin d → ℤ) :
    walkCount d (N + 1) z = ∑ s : Fin d × Bool, walkCount d N (z - walkStep d s) :=
  rfl

/-- Nearest-neighbour random-walk interaction kernel on `ℤ^d` with coupling `c` and hopping
parameter `lam`. -/
def walkKernel (d : ℕ) (c lam : ℝ) (z : Fin d → ℤ) : ℝ :=
  if d = 0 then (if z = 0 then c else 0)
  else c * ∑' N : ℕ, (lam / (2 * (d : ℝ))) ^ N * (walkCount d N z : ℝ)

@[simp]
theorem walkKernel_apply (d : ℕ) (c lam : ℝ) (z : Fin d → ℤ) :
    walkKernel d c lam z =
      if d = 0 then (if z = 0 then c else 0)
      else c * ∑' N : ℕ, (lam / (2 * (d : ℝ))) ^ N * (walkCount d N z : ℝ) :=
  rfl

/-- Spatial inversion symmetry of `walkCount d N`. -/
theorem walkCount_even (d N : ℕ) (z : Fin d → ℤ) :
    walkCount d N (-z) = walkCount d N z := by
  induction N generalizing z with
  | zero => simp [neg_eq_zero]
  | succ N ih =>
    simp only [walkCount_succ]
    let e : (Fin d × Bool) ≃ (Fin d × Bool) :=
      { toFun := fun s ↦ (s.1, !s.2)
        invFun := fun s ↦ (s.1, !s.2)
        left_inv := fun ⟨j, b⟩ ↦ by cases b <;> rfl
        right_inv := fun ⟨j, b⟩ ↦ by cases b <;> rfl }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨j, b⟩ _ ↦ ?_
    have hstep : -z - walkStep d (e (j, b)) = -(z - walkStep d (j, b)) := by
      ext i; by_cases hi : i = j <;> cases b <;> simp [e, walkStep, hi] <;> ring
    rw [hstep, ih]

/-- Coordinate-hyperplane flip invariance of `walkCount d N`. -/
theorem walkCount_flip_invariant (d N : ℕ) (dir : Fin d) (z : Fin d → ℤ) :
    walkCount d N (Function.update z dir (-z dir)) = walkCount d N z := by
  induction N generalizing z with
  | zero =>
    have h0 : (Function.update z dir (-z dir) = 0) ↔ (z = 0) :=
      ⟨fun hz ↦ funext fun j ↦ by
          by_cases hj : j = dir
          · subst hj; simpa using congr_fun hz j
          · simpa [hj] using congr_fun hz j,
        fun h ↦ by subst h; ext j; by_cases hj : j = dir <;> simp [hj]⟩
    simp [h0]
  | succ N ih =>
    simp only [walkCount_succ]
    let e : (Fin d × Bool) ≃ (Fin d × Bool) :=
      { toFun := fun s ↦ (s.1, if s.1 = dir then !s.2 else s.2)
        invFun := fun s ↦ (s.1, if s.1 = dir then !s.2 else s.2)
        left_inv := fun ⟨j, b⟩ ↦ by by_cases hj : j = dir <;> cases b <;> simp [hj]
        right_inv := fun ⟨j, b⟩ ↦ by by_cases hj : j = dir <;> cases b <;> simp [hj] }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨j, b⟩ _ ↦ ?_
    have hstep : Function.update z dir (-z dir) - walkStep d (e (j, b)) =
        Function.update (z - walkStep d (j, b)) dir (-(z - walkStep d (j, b)) dir) := by
      ext i
      by_cases hid : i = dir
      · subst hid
        by_cases hdj : j = i
        · subst hdj; cases b <;> simp [e, walkStep] <;> ring
        · cases b <;> simp [e, walkStep, hdj, Ne.symm hdj]
      · by_cases hij : i = j
        · subst hij; cases b <;> simp [e, walkStep, hid, Ne.symm hid]
        · cases b <;> simp [e, walkStep, hid, hij]
    rw [hstep, ih]

/-- Combinatorial identity equating `walkCount d N z` with the cardinality of `N`-step
nearest-neighbour walks from `0` to `z`. -/
theorem walkCount_eq_card_walks (d N : ℕ) (z : Fin d → ℤ) :
    walkCount d N z =
      Fintype.card { w : Fin N → Fin d × Bool // (∑ i : Fin N, walkStep d (w i)) = z } := by
  induction N generalizing z with
  | zero =>
    simp only [walkCount_zero, Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs with hz
    · subst hz
      have : Unique { w : Fin 0 → Fin d × Bool // (0 : Fin d → ℤ) = 0 } :=
        { default := ⟨Fin.elim0, rfl⟩
          uniq := fun ⟨w, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      exact (Fintype.card_unique).symm
    · have : IsEmpty { w : Fin 0 → Fin d × Bool // (0 : Fin d → ℤ) = z } :=
        ⟨fun ⟨_, h⟩ ↦ hz h.symm⟩
      exact (Fintype.card_eq_zero).symm
  | succ N ih =>
    rw [walkCount_succ]
    let e : { w : Fin (N + 1) → Fin d × Bool // (∑ i : Fin (N + 1), walkStep d (w i)) = z } ≃
        Σ s : Fin d × Bool,
          { w : Fin N → Fin d × Bool // (∑ i : Fin N, walkStep d (w i)) = z - walkStep d s } :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨w (Fin.last N), ⟨Fin.init w, by
          rw [Fin.sum_univ_castSucc] at hw
          simp only [Fin.init_def]
          exact eq_sub_of_add_eq hw⟩⟩
        invFun := fun ⟨s, ⟨w, hw⟩⟩ ↦ ⟨Fin.snoc w s, by
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact add_eq_of_eq_sub hw⟩
        left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (Fin.snoc_init_self w)
        right_inv := fun ⟨s, ⟨w, _⟩⟩ ↦ by
          have hlast : Fin.snoc (α := fun _ ↦ Fin d × Bool) w s (Fin.last N) = s := by simp
          refine Sigma.ext hlast ((Subtype.heq_iff_coe_eq fun w' ↦ ?_).mpr (by simp))
          change ((∑ i : Fin N, walkStep d (w' i)) =
              z - walkStep d (Fin.snoc (α := fun _ ↦ Fin d × Bool) w s (Fin.last N))) ↔
            ((∑ i : Fin N, walkStep d (w' i)) = z - walkStep d s)
          rw [hlast] }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun s _ ↦ ih (z - walkStep d s)

/-- Summability and total mass `(2d)^N` of the `N`-step nearest-neighbour walk count on `ℤ^d`. -/
theorem summable_and_tsum_walkCount (d N : ℕ) :
    Summable (fun z : Fin d → ℤ ↦ (walkCount d N z : ℝ)) ∧
      ∑' z : Fin d → ℤ, (walkCount d N z : ℝ) = (2 * (d : ℝ)) ^ N := by
  induction N with
  | zero =>
    have h0 : (fun z : Fin d → ℤ ↦ (walkCount d 0 z : ℝ)) = fun z ↦ if z = 0 then 1 else 0 := by
      ext z; simp
    rw [h0]
    exact ⟨summable_of_ne_finset_zero (s := {(0 : Fin d → ℤ)})
      (fun z hz ↦ ite_eq_right fun h ↦ hz (by simp [h])), by simp⟩
  | succ N ih =>
    obtain ⟨ih_summ, ih_eq⟩ := ih
    have hterm_summ : ∀ s : Fin d × Bool,
        Summable (fun z : Fin d → ℤ ↦ (walkCount d N (z - walkStep d s) : ℝ)) := fun s ↦
      (Equiv.subRight (walkStep d s)).summable_iff.2 ih_summ
    have hsumm : Summable (fun z : Fin d → ℤ ↦ (walkCount d (N + 1) z : ℝ)) := by
      simp_rw [walkCount_succ, Nat.cast_sum]
      exact summable_sum fun s _ ↦ hterm_summ s
    refine ⟨hsumm, ?_⟩
    simp_rw [walkCount_succ, Nat.cast_sum]
    rw [Summable.tsum_finsetSum fun s _ ↦ hterm_summ s]
    have hshift : ∀ s : Fin d × Bool,
        (∑' z : Fin d → ℤ, (walkCount d N (z - walkStep d s) : ℝ)) = (2 * (d : ℝ)) ^ N := fun s ↦ by
      exact ((Equiv.subRight (walkStep d s)).tsum_eq
        (fun z ↦ (walkCount d N z : ℝ))).trans ih_eq
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast; ring

/-- Joint summability of `(z, N) ↦ (lam / (2d))^N * walkCount d N z` over `(ℤ^d) × ℕ` for
`0 < d` and `0 ≤ lam < 1`. -/
theorem summable_walkKernel_prod {d : ℕ} (hd : 0 < d) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Summable (fun p : (Fin d → ℤ) × ℕ ↦
      (lam / (2 * (d : ℝ))) ^ p.2 * (walkCount d p.2 p.1 : ℝ)) := by
  have hg_nn : ∀ p : ℕ × (Fin d → ℤ),
      0 ≤ (lam / (2 * (d : ℝ))) ^ p.1 * (walkCount d p.1 p.2 : ℝ) := fun p ↦ by positivity
  have hg_fst : ∀ N : ℕ,
      Summable (fun z : Fin d → ℤ ↦ (lam / (2 * (d : ℝ))) ^ N * (walkCount d N z : ℝ)) :=
    fun N ↦ (summable_and_tsum_walkCount d N).1.mul_left _
  have hg_snd : Summable (fun N : ℕ ↦
      ∑' z : Fin d → ℤ, (lam / (2 * (d : ℝ))) ^ N * (walkCount d N z : ℝ)) := by
    have heq : (fun N : ℕ ↦
        ∑' z : Fin d → ℤ, (lam / (2 * (d : ℝ))) ^ N * (walkCount d N z : ℝ)) =
        fun N ↦ lam ^ N := by
      ext N
      rw [tsum_mul_left, (summable_and_tsum_walkCount d N).2]
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    rw [heq]; exact summable_geometric_of_lt_one hlam0 hlam1
  exact (Equiv.prodComm (Fin d → ℤ) ℕ).summable_iff.2
    ((summable_prod_of_nonneg hg_nn).2 ⟨hg_fst, hg_snd⟩)

/-- Summability of the random-walk interaction kernel `walkKernel d c lam` for `0 ≤ lam < 1`. -/
theorem summable_walkKernel {d : ℕ} (c : ℝ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Summable (walkKernel d c lam) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact Summable.of_finite
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  exact ((summable_walkKernel_prod hd hlam0 hlam1).prod.const_smul c).congr fun z ↦ by
    rw [smul_eq_mul, walkKernel_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hd0)]

/-- Position after `k` steps of a walk `w` on `ℤ^d` starting from `p₀`. -/
def walkPos {d : ℕ} (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool)
    (k : ℕ) : Fin d → ℤ :=
  p₀ + ∑ i : Fin N, if (i : ℕ) < k then walkStep d (w i) else 0

/-- Definitional equation for `walkPos`. -/
theorem walkPos_def {d : ℕ} (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool)
    (k : ℕ) :
    walkPos p₀ w k = p₀ + ∑ i : Fin N, if (i : ℕ) < k then walkStep d (w i) else 0 :=
  rfl

@[simp]
theorem walkPos_zero {d : ℕ} (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) :
    walkPos p₀ w 0 = p₀ := by
  simp [walkPos]

/-- Step-by-step increment identity for `walkPos`. -/
theorem walkPos_step {d : ℕ} (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool)
    (k : ℕ) (hk : k < N) :
    walkPos p₀ w (k + 1) = walkPos p₀ w k + walkStep d (w ⟨k, hk⟩) := by
  dsimp only [walkPos]
  have hsplit : ∀ i : Fin N,
      (if (i : ℕ) < k + 1 then walkStep d (w i) else 0) =
        (if (i : ℕ) < k then walkStep d (w i) else 0) +
          (if i = ⟨k, hk⟩ then walkStep d (w i) else 0) := fun i ↦ by
    by_cases h1 : (i : ℕ) < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h ↦ by simp [h] at h1
      simp [h1, hne, Nat.lt_succ_of_lt h1]
    · by_cases h2 : i = ⟨k, hk⟩
      · subst h2; simp
      · have hne : (i : ℕ) ≠ k := fun h ↦ h2 (Fin.ext h)
        have hlt : ¬ ((i : ℕ) < k + 1) := by omega
        simp [h1, h2, hlt]
  rw [show (∑ i : Fin N, if (i : ℕ) < k + 1 then walkStep d (w i) else 0) =
      ∑ i : Fin N, ((if (i : ℕ) < k then walkStep d (w i) else 0) +
        (if i = ⟨k, hk⟩ then walkStep d (w i) else 0)) from Finset.sum_congr rfl fun i _ ↦ hsplit i,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨k, hk⟩ : Fin N)]
  simp [add_assoc]

/-- Endpoint formula for `walkPos` at step `N`. -/
theorem walkPos_end {d : ℕ} (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) :
    walkPos p₀ w N = p₀ + ∑ i : Fin N, walkStep d (w i) := by
  dsimp only [walkPos]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.isLt

/-- Translation equivariance of `walkPos` with respect to the starting site. -/
theorem walkPos_add {d : ℕ} (p₀ v : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool)
    (k : ℕ) :
    walkPos (p₀ + v) w k = walkPos p₀ w k + v := by
  dsimp only [walkPos]; abel

/-- Concatenation of a prefix walk `w₁`, a middle step `s`, and a suffix walk `w₂`. -/
def joinWalk {α : Type*} {n₁ n₂ : ℕ} (w₁ : Fin n₁ → α) (s : α)
    (w₂ : Fin n₂ → α) : Fin (n₁ + 1 + n₂) → α :=
  fun i ↦
    if h1 : (i : ℕ) < n₁ then w₁ ⟨i, h1⟩
    else if h2 : (i : ℕ) = n₁ then s
    else w₂ ⟨(i : ℕ) - (n₁ + 1), by omega⟩

/-- Value of `joinWalk w₁ s w₂` on the prefix indices `k < n₁`. -/
theorem joinWalk_lt {α : Type*} {n₁ n₂ : ℕ} (w₁ : Fin n₁ → α) (s : α)
    (w₂ : Fin n₂ → α) (k : ℕ) (hk : k < n₁) :
    joinWalk w₁ s w₂ ⟨k, by omega⟩ = w₁ ⟨k, hk⟩ :=
  dite_eq_left hk

/-- Value of `joinWalk w₁ s w₂` at the middle step index `n₁`. -/
theorem joinWalk_mid {α : Type*} {n₁ n₂ : ℕ} (w₁ : Fin n₁ → α) (s : α)
    (w₂ : Fin n₂ → α) :
    joinWalk w₁ s w₂ ⟨n₁, by omega⟩ = s :=
  (dite_eq_right (lt_irrefl n₁)).trans (dite_eq_left rfl)

/-- Value of `joinWalk w₁ s w₂` on the suffix indices `n₁ + 1 + k`. -/
theorem joinWalk_add {α : Type*} {n₁ n₂ : ℕ} (w₁ : Fin n₁ → α) (s : α)
    (w₂ : Fin n₂ → α) (k : ℕ) (hk : k < n₂) :
    joinWalk w₁ s w₂ ⟨n₁ + 1 + k, by omega⟩ = w₂ ⟨k, hk⟩ := by
  dsimp only [joinWalk]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  congr 1; ext; dsimp; omega

/-- Reassembly of any sequence `w : Fin N → α` at a split point `n₁ + 1 + n₂ = N`. -/
theorem joinWalk_eq_of_splits {α : Type*} {N n₁ n₂ : ℕ} (hN : n₁ + 1 + n₂ = N)
    (w : Fin N → α) (i : Fin N) :
    joinWalk (fun a : Fin n₁ ↦ w ⟨a.1, by omega⟩) (w ⟨n₁, by omega⟩)
      (fun b : Fin n₂ ↦ w ⟨n₁ + 1 + b.1, by omega⟩) ⟨i.1, by omega⟩ = w i := by
  rcases lt_trichotomy i.1 n₁ with h1 | h2 | h3
  · rw [joinWalk_lt _ _ _ i.1 h1]
  · have hi : (⟨i.1, by omega⟩ : Fin (n₁ + 1 + n₂)) = ⟨n₁, by omega⟩ := Fin.ext h2
    rw [hi, joinWalk_mid]; congr 1; exact Fin.ext h2.symm
  · have hi : (⟨i.1, by omega⟩ : Fin (n₁ + 1 + n₂)) =
        ⟨n₁ + 1 + (i.1 - (n₁ + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hi, joinWalk_add _ _ _ (i.1 - (n₁ + 1)) (by omega)]
    congr 1; exact Fin.ext (by dsimp; omega)

/-- Prefix trajectory positions of `joinWalk w₁ s w₂` agree with `walkPos p₀ w₁`. -/
theorem walkPos_joinWalk_le {d : ℕ} (p₀ : Fin d → ℤ) {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → Fin d × Bool) (s : Fin d × Bool) (w₂ : Fin n₂ → Fin d × Bool)
    {k : ℕ} (hk : k ≤ n₁) :
    walkPos p₀ (joinWalk w₁ s w₂) k = walkPos p₀ w₁ k := by
  induction k with
  | zero => simp [walkPos_zero]
  | succ k ih =>
    have hk' : k < n₁ := hk
    rw [walkPos_step p₀ (joinWalk w₁ s w₂) k (by omega), walkPos_step p₀ w₁ k hk',
      ih hk'.le, joinWalk_lt w₁ s w₂ k hk']

/-- Position of `joinWalk w₁ s w₂` immediately after the middle step `s`. -/
theorem walkPos_joinWalk_succ {d : ℕ} (p₀ : Fin d → ℤ) {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → Fin d × Bool) (s : Fin d × Bool) (w₂ : Fin n₂ → Fin d × Bool) :
    walkPos p₀ (joinWalk w₁ s w₂) (n₁ + 1) = walkPos p₀ w₁ n₁ + walkStep d s := by
  rw [walkPos_step p₀ (joinWalk w₁ s w₂) n₁ (by omega), walkPos_joinWalk_le p₀ w₁ s w₂ le_rfl,
    joinWalk_mid]

/-- Suffix trajectory positions of `joinWalk w₁ s w₂` shift to `walkPos (p₁ + step s) w₂`. -/
theorem walkPos_joinWalk_add_le {d : ℕ} (p₀ : Fin d → ℤ) {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → Fin d × Bool) (s : Fin d × Bool) (w₂ : Fin n₂ → Fin d × Bool)
    {k : ℕ} (hk : k ≤ n₂) :
    walkPos p₀ (joinWalk w₁ s w₂) (n₁ + 1 + k) =
      walkPos (walkPos p₀ w₁ n₁ + walkStep d s) w₂ k := by
  induction k with
  | zero => simpa [walkPos_zero] using walkPos_joinWalk_succ p₀ w₁ s w₂
  | succ k ih =>
    have hk' : k < n₂ := hk
    rw [show n₁ + 1 + (k + 1) = (n₁ + 1 + k) + 1 by omega,
      walkPos_step p₀ (joinWalk w₁ s w₂) (n₁ + 1 + k) (by omega),
      walkPos_step _ w₂ k hk', ih hk'.le, joinWalk_add w₁ s w₂ k hk']

/-- Congruence of `walkPos` under length equality `N = M`. -/
theorem walkPos_congr_cast {d : ℕ} (p₀ : Fin d → ℤ) {N M : ℕ} (hNM : N = M)
    (w₁ : Fin N → Fin d × Bool) (w₂ : Fin M → Fin d × Bool)
    (hw : ∀ i : Fin N, w₁ i = w₂ ⟨i.1, by omega⟩) (k : ℕ) :
    walkPos p₀ w₁ k = walkPos p₀ w₂ k := by
  subst hNM; have heq : w₁ = w₂ := funext hw; subst heq; rfl

/-- Half-space strip index `⌊(p dir - cut) / m⌋` classifying alternating copies of the
fundamental half-torus along direction `dir`. -/
def stripIdx {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m) (p : Fin d → ℤ) : ℤ :=
  (p dir - (cut : ℤ)) / (m : ℤ)

/-- Definitional equation for `stripIdx`. -/
theorem stripIdx_def {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m) (p : Fin d → ℤ) :
    stripIdx m dir cut p = (p dir - (cut : ℤ)) / (m : ℤ) :=
  rfl

/-- Reflection of an integer lattice point `p : Fin d → ℤ` across the hyperplane between
`cut - 1` and `cut` perpendicular to `dir`. -/
def reflectZ {d : ℕ} (dir : Fin d) (cut : ℤ) (p : Fin d → ℤ) : Fin d → ℤ :=
  Function.update p dir (2 * cut - 1 - p dir)

/-- Definitional equation for `reflectZ`. -/
theorem reflectZ_def {d : ℕ} (dir : Fin d) (cut : ℤ) (p : Fin d → ℤ) :
    reflectZ dir cut p = Function.update p dir (2 * cut - 1 - p dir) :=
  rfl

@[simp]
theorem reflectZ_apply_same {d : ℕ} (dir : Fin d) (cut : ℤ) (p : Fin d → ℤ) :
    reflectZ dir cut p dir = 2 * cut - 1 - p dir := by
  simp [reflectZ]

@[simp]
theorem reflectZ_apply_ne {d : ℕ} (dir : Fin d) (cut : ℤ) (p : Fin d → ℤ) {j : Fin d}
    (hj : j ≠ dir) :
    reflectZ dir cut p j = p j := by
  simp [reflectZ, hj]

/-- Integer hyperplane reflection `reflectZ dir cut` is an involution. -/
theorem reflectZ_involutive {d : ℕ} (dir : Fin d) (cut : ℤ) (p : Fin d → ℤ) :
    reflectZ dir cut (reflectZ dir cut p) = p := by
  ext j; by_cases hj : j = dir <;> simp [hj]

/-- Reflecting across `cut` maps `stripIdx` to `-stripIdx - 1`, flipping strip parity. -/
theorem stripIdx_reflectZ {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (p : Fin d → ℤ) :
    stripIdx m dir cut (reflectZ dir (cut : ℤ) p) = -stripIdx m dir cut p - 1 := by
  dsimp only [stripIdx, reflectZ]
  rw [Function.update_self]
  set a : ℤ := p dir - (cut : ℤ)
  set mZ : ℤ := (m : ℤ)
  have hmZ : 0 < mZ := Int.natCast_pos.mpr hm
  have hdiv : mZ * (a / mZ) + a % mZ = a := Int.mul_ediv_add_emod a mZ
  have hr0 : 0 ≤ a % mZ := Int.emod_nonneg a hmZ.ne'
  have hr1 : a % mZ < mZ := Int.emod_lt_of_pos a hmZ
  have hrem : (mZ - 1 - a % mZ) / mZ = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [show 2 * (cut : ℤ) - 1 - p dir - (cut : ℤ) =
    mZ * (-(a / mZ) - 1) + (mZ - 1 - a % mZ) by dsimp only [a] at hdiv ⊢; linarith,
    Int.mul_add_ediv_left _ _ hmZ.ne', hrem, add_zero]

/-- Shifting by `2 * m • q` adds `2 * q dir` to `stripIdx m dir cut`. -/
theorem stripIdx_add_two_mul {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (p q : Fin d → ℤ) :
    stripIdx m dir cut (p + (2 * (m : ℤ)) • q) = stripIdx m dir cut p + 2 * q dir := by
  dsimp only [stripIdx]
  rw [show (p + (2 * (m : ℤ)) • q) dir - (cut : ℤ) =
    (m : ℤ) * (2 * q dir) + (p dir - (cut : ℤ)) by simp; ring,
    Int.mul_add_ediv_left _ _ (by omega), add_comm]

/-- Any single nearest-neighbour step changes `stripIdx m dir cut` by `0`, `+1`, or `-1`. -/
theorem stripIdx_step_diff {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (p : Fin d → ℤ) (s : Fin d × Bool) :
    let q := stripIdx m dir cut p
    let q' := stripIdx m dir cut (p + walkStep d s)
    q' = q ∨ q' = q + 1 ∨ q' = q - 1 := by
  dsimp only [stripIdx]
  set a : ℤ := p dir - (cut : ℤ)
  set mZ : ℤ := (m : ℤ)
  have hmZ : 0 < mZ := Int.natCast_pos.mpr hm
  have hdiv : mZ * (a / mZ) + a % mZ = a := Int.mul_ediv_add_emod a mZ
  have hr0 : 0 ≤ a % mZ := Int.emod_nonneg a hmZ.ne'
  have hr1 : a % mZ < mZ := Int.emod_lt_of_pos a hmZ
  by_cases hsd : s.1 = dir
  · cases hs2 : s.2
    · rw [show (p + walkStep d s) dir - (cut : ℤ) = a - 1 by simp [a, walkStep, hsd, hs2]; ring]
      by_cases hr_pos : 0 < a % mZ
      · left
        have hrem : (a % mZ - 1) / mZ = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
        rw [show a - 1 = mZ * (a / mZ) + (a % mZ - 1) by linarith,
          Int.mul_add_ediv_left _ _ hmZ.ne', hrem, add_zero]
      · right; right
        have hrem : (mZ - 1) / mZ = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
        rw [show a - 1 = mZ * (a / mZ - 1) + (mZ - 1) by linarith,
          Int.mul_add_ediv_left _ _ hmZ.ne', hrem, add_zero]
    · rw [show (p + walkStep d s) dir - (cut : ℤ) = a + 1 by simp [a, walkStep, hsd, hs2]; ring]
      by_cases hr_lt : a % mZ + 1 < mZ
      · left
        have hrem : (a % mZ + 1) / mZ = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
        rw [show a + 1 = mZ * (a / mZ) + (a % mZ + 1) by linarith,
          Int.mul_add_ediv_left _ _ hmZ.ne', hrem, add_zero]
      · right; left
        rw [show a + 1 = mZ * (a / mZ + 1) + 0 by linarith,
          Int.mul_add_ediv_left _ _ hmZ.ne', Int.zero_ediv, add_zero]
  · left; rw [show (p + walkStep d s) dir - (cut : ℤ) = a by simp [a, walkStep, Ne.symm hsd]]

/-- Step transformation paired with path reversal under hyperplane reflection in `dir`
(reverses transverse steps and preserves step sign along `dir`). -/
def reflectStep (d : ℕ) (dir : Fin d) (s : Fin d × Bool) : Fin d × Bool :=
  (s.1, if s.1 = dir then s.2 else !s.2)

@[simp]
theorem reflectStep_apply (d : ℕ) (dir : Fin d) (s : Fin d × Bool) :
    reflectStep d dir s = (s.1, if s.1 = dir then s.2 else !s.2) :=
  rfl

/-- `reflectStep d dir` is an involution. -/
theorem reflectStep_involutive (d : ℕ) (dir : Fin d) (s : Fin d × Bool) :
    reflectStep d dir (reflectStep d dir s) = s := by
  rcases s with ⟨j, b⟩
  by_cases hj : j = dir <;> cases b <;> simp [hj]

/-- Reflection intertwines forward steps `p + walkStep d s` with backward reflected steps. -/
theorem reflectZ_add_walkStep (d : ℕ) (dir : Fin d) (cut : ℤ)
    (p : Fin d → ℤ) (s : Fin d × Bool) :
    reflectZ dir cut (p + walkStep d s) + walkStep d (reflectStep d dir s) =
      reflectZ dir cut p := by
  ext j
  by_cases hjd : j = dir
  · subst hjd
    by_cases hjs : s.1 = j
    · subst hjs; cases hs2 : s.2 <;> simp [reflectZ, reflectStep, walkStep, hs2] <;> ring
    · cases hs2 : s.2 <;> simp [reflectZ, reflectStep, walkStep, hjs, Ne.symm hjs, hs2]
  · by_cases hjs : j = s.1
    · subst hjs
      cases hs2 : s.2 <;> simp [reflectZ, reflectStep, walkStep, hjd, Ne.symm hjd, hs2]
    · simp [reflectZ, reflectStep, walkStep, hjd, hjs]

/-- Time-reversal composed with coordinate reflection of an `n`-step walk. -/
def revReflectWalk (d : ℕ) (dir : Fin d) {n : ℕ} (w : Fin n → Fin d × Bool) :
    Fin n → Fin d × Bool :=
  fun i ↦ reflectStep d dir (w (Fin.rev i))

@[simp]
theorem revReflectWalk_apply (d : ℕ) (dir : Fin d) {n : ℕ} (w : Fin n → Fin d × Bool)
    (i : Fin n) :
    revReflectWalk d dir w i = reflectStep d dir (w (Fin.rev i)) :=
  rfl

/-- `revReflectWalk d dir` is an involution on `Fin n → Fin d × Bool`. -/
theorem revReflectWalk_involutive (d : ℕ) (dir : Fin d) {n : ℕ}
    (w : Fin n → Fin d × Bool) :
    revReflectWalk d dir (revReflectWalk d dir w) = w :=
  funext fun i ↦ by
    rw [revReflectWalk_apply, revReflectWalk_apply, Fin.rev_rev, reflectStep_involutive]

/-- Trajectory of the reversed--reflected walk starts at the reflected endpoint and retraces the
reflected trajectory backwards. -/
theorem walkPos_revReflectWalk (d : ℕ) (dir : Fin d) (cut : ℤ) (p₀ : Fin d → ℤ)
    {n : ℕ} (w : Fin n → Fin d × Bool) {k : ℕ} (hk : k ≤ n) :
    walkPos (reflectZ dir cut (walkPos p₀ w n)) (revReflectWalk d dir w) k =
      reflectZ dir cut (walkPos p₀ w (n - k)) := by
  induction k with
  | zero => simp [walkPos_zero]
  | succ k ih =>
    have hk' : k < n := hk
    rw [walkPos_step _ (revReflectWalk d dir w) k hk', ih hk'.le,
      show n - k = (n - 1 - k) + 1 by omega, walkPos_step p₀ w (n - 1 - k) (by omega),
      revReflectWalk_apply]
    have hrev_eq : w (Fin.rev ⟨k, hk'⟩) = w ⟨n - 1 - k, by omega⟩ := by
      congr 1; ext; simp; omega
    rw [hrev_eq, reflectZ_add_walkStep, show n - (k + 1) = n - 1 - k by omega]

/-- Predicate asserting that step `i` of walk `w` crosses between distinct half-space strips. -/
def isCrossStep {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) (i : Fin N) : Prop :=
  stripIdx m dir cut (walkPos p₀ w (i.1 + 1)) ≠ stripIdx m dir cut (walkPos p₀ w i.1)

/-- Defining equivalence for `isCrossStep`. -/
theorem isCrossStep_iff {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) (i : Fin N) :
    isCrossStep m dir cut p₀ w i ↔
      stripIdx m dir cut (walkPos p₀ w (i.1 + 1)) ≠ stripIdx m dir cut (walkPos p₀ w i.1) :=
  Iff.rfl

instance instDecidablePredIsCrossStep {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) :
    DecidablePred (isCrossStep m dir cut p₀ w) :=
  fun i ↦ inferInstanceAs (Decidable
    (stripIdx m dir cut (walkPos p₀ w (i.1 + 1)) ≠ stripIdx m dir cut (walkPos p₀ w i.1)))

/-- Total number of strip-boundary crossings made by walk `w` starting from `p₀`. -/
def crossCount {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) : ℕ :=
  (Finset.univ.filter (isCrossStep m dir cut p₀ w)).card

/-- Definitional equation for `crossCount`. -/
theorem crossCount_def {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) :
    crossCount m dir cut p₀ w = (Finset.univ.filter (isCrossStep m dir cut p₀ w)).card :=
  rfl

/-- Congruence of `crossCount` under walk-length equality `N = M`. -/
theorem crossCount_congr_cast {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {N M : ℕ} (hNM : N = M)
    (w₁ : Fin N → Fin d × Bool) (w₂ : Fin M → Fin d × Bool)
    (hw : ∀ i : Fin N, w₁ i = w₂ ⟨i.1, by omega⟩) :
    crossCount m dir cut p₀ w₁ = crossCount m dir cut p₀ w₂ := by
  subst hNM; have heq : w₁ = w₂ := funext hw; subst heq; rfl

/-- Period invariance of `crossCount` under starting-point shifts by `2 * m • q`. -/
theorem crossCount_add_two_mul {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (p₀ q : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) :
    crossCount m dir cut (p₀ + (2 * (m : ℤ)) • q) w = crossCount m dir cut p₀ w := by
  dsimp only [crossCount]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCrossStep, walkPos_add,
    stripIdx_add_two_mul hm, ne_eq, add_left_inj]

/-- Reversal--reflection preserves the total number of strip-boundary crossings. -/
theorem crossCount_revReflectWalk {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {n : ℕ} (w : Fin n → Fin d × Bool) :
    crossCount m dir cut (reflectZ dir (cut : ℤ) (walkPos p₀ w n)) (revReflectWalk d dir w) =
      crossCount m dir cut p₀ w := by
  dsimp only [crossCount]
  refine Finset.card_bij (fun i _ ↦ Fin.rev i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun j hj ↦ ⟨Fin.rev j, ?_, Fin.rev_rev j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCrossStep] at hi ⊢
    rw [walkPos_revReflectWalk d dir (cut : ℤ) p₀ w (by omega),
      walkPos_revReflectWalk d dir (cut : ℤ) p₀ w (by omega),
      stripIdx_reflectZ hm, stripIdx_reflectZ hm] at hi
    rw [show n - (i.1 + 1) = (Fin.rev i).1 by simp [Fin.val_rev],
      show n - i.1 = (Fin.rev i).1 + 1 by simp [Fin.val_rev]; omega] at hi
    exact fun h ↦ hi (by rw [h])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCrossStep] at hj ⊢
    rw [walkPos_revReflectWalk d dir (cut : ℤ) p₀ w (by omega),
      walkPos_revReflectWalk d dir (cut : ℤ) p₀ w (by omega),
      stripIdx_reflectZ hm, stripIdx_reflectZ hm,
      show n - ((Fin.rev j).1 + 1) = j.1 by simp [Fin.val_rev]; omega,
      show n - (Fin.rev j).1 = j.1 + 1 by simp [Fin.val_rev]; omega]
    exact fun h ↦ hj (by omega)

/-- Strip parity at step `k` equals starting strip parity XOR crossing-count parity up to `k`. -/
theorem even_stripIdx_walkPos {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) {k : ℕ} (hk : k ≤ N) :
    Even (stripIdx m dir cut (walkPos p₀ w k)) ↔
      (Even (stripIdx m dir cut p₀) ↔
        Even (Finset.univ.filter
          (fun i : Fin N ↦ (i : ℕ) < k ∧ isCrossStep m dir cut p₀ w i)).card) := by
  induction k with
  | zero => simp [walkPos_zero]
  | succ k ih =>
    have hk' : k < N := hk
    have ih' := ih hk'.le
    rw [walkPos_step p₀ w k hk']
    rcases stripIdx_step_diff hm dir cut (walkPos p₀ w k) (w ⟨k, hk'⟩) with hq | hq | hq
    · have hnot : ¬ isCrossStep m dir cut p₀ w ⟨k, hk'⟩ := by
        dsimp only [isCrossStep]; rw [walkPos_step p₀ w k hk']; exact not_not.mpr hq
      have hfilt : Finset.univ.filter
            (fun i : Fin N ↦ (i : ℕ) < k + 1 ∧ isCrossStep m dir cut p₀ w i) =
          Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ isCrossStep m dir cut p₀ w i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hlt, hi⟩ ↦ ⟨?_, hi⟩, fun ⟨hlt, hi⟩ ↦ ⟨Nat.lt_succ_of_lt hlt, hi⟩⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
        · exact hlt'
        · have heq' : i = ⟨k, hk'⟩ := Fin.ext heq
          exact absurd (heq' ▸ hi) hnot
      rw [hfilt, ← ih', hq]
    · have hcross : isCrossStep m dir cut p₀ w ⟨k, hk'⟩ := by
        dsimp only [isCrossStep]; rw [walkPos_step p₀ w k hk']; omega
      have hfilt : Finset.univ.filter
            (fun i : Fin N ↦ (i : ℕ) < k + 1 ∧ isCrossStep m dir cut p₀ w i) =
          insert ⟨k, hk'⟩
            (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ isCrossStep m dir cut p₀ w i)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hi⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
          · exact Or.inr ⟨hlt', hi⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt, hi⟩)
          · exact ⟨Nat.lt_succ_self k, hcross⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hi⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp), Nat.even_add_one]
      have hev_step : Even (stripIdx m dir cut (walkPos p₀ w k + walkStep d (w ⟨k, hk'⟩))) ↔
          ¬ Even (stripIdx m dir cut (walkPos p₀ w k)) := by
        rw [hq, Int.even_add_one]
      tauto
    · have hcross : isCrossStep m dir cut p₀ w ⟨k, hk'⟩ := by
        dsimp only [isCrossStep]; rw [walkPos_step p₀ w k hk']; omega
      have hfilt : Finset.univ.filter
            (fun i : Fin N ↦ (i : ℕ) < k + 1 ∧ isCrossStep m dir cut p₀ w i) =
          insert ⟨k, hk'⟩
            (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ isCrossStep m dir cut p₀ w i)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hi⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
          · exact Or.inr ⟨hlt', hi⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt, hi⟩)
          · exact ⟨Nat.lt_succ_self k, hcross⟩
          · exact ⟨Nat.lt_succ_of_lt hlt, hi⟩
      rw [hfilt, Finset.card_insert_of_notMem (by simp), Nat.even_add_one]
      have hev_step : Even (stripIdx m dir cut (walkPos p₀ w k + walkStep d (w ⟨k, hk'⟩))) ↔
          ¬ Even (stripIdx m dir cut (walkPos p₀ w k)) := by
        rw [hq, Int.even_sub_one]
      tauto

/-- Endpoint strip-parity relation in terms of the total crossing count `crossCount`. -/
theorem even_stripIdx_walkPos_end {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {N : ℕ} (w : Fin N → Fin d × Bool) :
    Even (stripIdx m dir cut (walkPos p₀ w N)) ↔
      (Even (stripIdx m dir cut p₀) ↔ Even (crossCount m dir cut p₀ w)) := by
  simpa [crossCount] using even_stripIdx_walkPos hm dir cut p₀ w le_rfl

/-- Rank characterization of `Finset.orderEmbOfFin` on `Fin N`. -/
theorem eq_orderEmbOfFin_iff {N M : ℕ} (S : Finset (Fin N)) (hS : S.card = M)
    (r : ℕ) (hr : r < M) (k : Fin N) :
    k = S.orderEmbOfFin hS ⟨r, hr⟩ ↔ k ∈ S ∧ (S.filter (· < k)).card = r := by
  have hcard_fn : ∀ j : Fin M, (S.filter (· < S.orderEmbOfFin hS j)).card = j.1 := fun j ↦ by
    have himg : S.filter (· < S.orderEmbOfFin hS j) =
        (Finset.univ.filter (fun j' : Fin M ↦ (j' : ℕ) < j.1)).image (S.orderEmbOfFin hS) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxS, hlt⟩
        have hx_range : x ∈ Set.range (S.orderEmbOfFin hS) :=
          (Finset.range_orderEmbOfFin S hS) ▸ hxS
        obtain ⟨j', rfl⟩ := hx_range
        exact ⟨j', (S.orderEmbOfFin hS).lt_iff_lt.mp hlt, rfl⟩
      · rintro ⟨j', hj', rfl⟩
        exact ⟨S.orderEmbOfFin_mem hS j', (S.orderEmbOfFin hS).lt_iff_lt.mpr hj'⟩
    have hbij : (Finset.univ.filter (fun j' : Fin M ↦ (j' : ℕ) < j.1)).card =
        (Finset.range j.1).card :=
      Finset.card_bij (fun j' _ ↦ (j' : ℕ))
        (fun j' hj' ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj').2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ by
          have ha' : a < j.1 := Finset.mem_range.mp ha
          exact ⟨⟨a, ha'.trans j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩)
    rw [himg, Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective, hbij,
      Finset.card_range]
  constructor
  · rintro rfl; exact ⟨S.orderEmbOfFin_mem hS ⟨r, hr⟩, hcard_fn ⟨r, hr⟩⟩
  · rintro ⟨hkS, hcard⟩
    have hk_range : k ∈ Set.range (S.orderEmbOfFin hS) :=
      (Finset.range_orderEmbOfFin S hS) ▸ hkS
    obtain ⟨j, rfl⟩ := hk_range
    have hjr := hcard_fn j
    exact congrArg (S.orderEmbOfFin hS) (Fin.ext (hjr.symm.trans hcard))

/-- Decomposition of `crossCount` across a crossing split `joinWalk w₁ s w₂`. -/
theorem crossCount_joinWalk {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (p₀ : Fin d → ℤ) {n₁ n₂ : ℕ} (w₁ : Fin n₁ → Fin d × Bool) (s : Fin d × Bool)
    (w₂ : Fin n₂ → Fin d × Bool)
    (hs : stripIdx m dir cut (walkPos p₀ w₁ n₁ + walkStep d s) ≠
      stripIdx m dir cut (walkPos p₀ w₁ n₁)) :
    let w := joinWalk w₁ s w₂
    let p₁' := walkPos p₀ w₁ n₁ + walkStep d s
    crossCount m dir cut p₀ w = crossCount m dir cut p₀ w₁ + 1 + crossCount m dir cut p₁' w₂ ∧
      ((Finset.univ.filter (isCrossStep m dir cut p₀ w)).filter
        (· < ⟨n₁, by omega⟩)).card = crossCount m dir cut p₀ w₁ := by
  intro w p₁'
  let S := Finset.univ.filter (isCrossStep m dir cut p₀ w)
  let S₁ := Finset.univ.filter (isCrossStep m dir cut p₀ w₁)
  let S₂ := Finset.univ.filter (isCrossStep m dir cut p₁' w₂)
  let e₁ : Fin n₁ ↪ Fin (n₁ + 1 + n₂) :=
    { toFun := fun i ↦ ⟨i.1, by omega⟩
      inj' := fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h) }
  let e₂ : Fin n₂ ↪ Fin (n₁ + 1 + n₂) :=
    { toFun := fun j ↦ ⟨n₁ + 1 + j.1, by omega⟩
      inj' := by
        intro a b h
        have h' := congrArg Fin.val h
        exact Fin.ext (by dsimp at h'; omega) }
  let k₀ : Fin (n₁ + 1 + n₂) := ⟨n₁, by omega⟩
  have h1_iff : ∀ i : Fin n₁, isCrossStep m dir cut p₀ w (e₁ i) ↔ isCrossStep m dir cut p₀ w₁ i :=
    fun i ↦ by
      have he1 : (e₁ i : ℕ) = i.1 := rfl
      dsimp only [isCrossStep, w]
      rw [he1, walkPos_joinWalk_le p₀ w₁ s w₂ (by omega),
        walkPos_joinWalk_le p₀ w₁ s w₂ i.isLt.le]
  have hk0_mem : isCrossStep m dir cut p₀ w k₀ := by
    have hk0v : (k₀ : ℕ) = n₁ := rfl
    dsimp only [isCrossStep, w]
    rw [hk0v, walkPos_joinWalk_succ, walkPos_joinWalk_le p₀ w₁ s w₂ le_rfl]; exact hs
  have h2_iff : ∀ j : Fin n₂, isCrossStep m dir cut p₀ w (e₂ j) ↔ isCrossStep m dir cut p₁' w₂ j :=
    fun j ↦ by
      have he2 : (e₂ j : ℕ) = n₁ + 1 + j.1 := rfl
      dsimp only [isCrossStep, w, p₁']
      rw [he2, show n₁ + 1 + j.1 + 1 = n₁ + 1 + (j.1 + 1) by omega,
        walkPos_joinWalk_add_le p₀ w₁ s w₂ (by omega),
        walkPos_joinWalk_add_le p₀ w₁ s w₂ j.isLt.le]
  have hS_eq : S = insert k₀ (S₁.map e₁ ∪ S₂.map e₂) := by
    ext i
    simp only [S, S₁, S₂, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rcases lt_trichotomy i.1 n₁ with h1 | h2 | h3
    · have hi : i = e₁ ⟨i.1, h1⟩ := Fin.ext rfl
      refine ⟨fun hc ↦ Or.inr (Or.inl ⟨⟨i.1, h1⟩, (h1_iff _).mp (hi ▸ hc), hi.symm⟩), ?_⟩
      rintro (rfl | ⟨a, ha, rfl⟩ | ⟨b, _, hab⟩)
      · exact absurd h1 (lt_irrefl _)
      · exact (h1_iff a).mpr ha
      · exfalso; have hval := congrArg Fin.val hab; change n₁ + 1 + b.1 = i.1 at hval; omega
    · have hi : i = k₀ := Fin.ext h2; subst hi
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hk0_mem⟩
    · have hi : i = e₂ ⟨i.1 - (n₁ + 1), by omega⟩ :=
        Fin.ext (by change i.1 = n₁ + 1 + (i.1 - (n₁ + 1)); omega)
      refine ⟨fun hc ↦ Or.inr (Or.inr ⟨⟨i.1 - (n₁ + 1), by omega⟩,
        (h2_iff _).mp (hi ▸ hc), hi.symm⟩), ?_⟩
      rintro (rfl | ⟨a, _, ha⟩ | ⟨b, hb, rfl⟩)
      · exact absurd h3 (lt_irrefl _)
      · exfalso; have hval := congrArg Fin.val ha; change a.1 = i.1 at hval; omega
      · exact (h2_iff b).mpr hb
  have hdisj : Disjoint (S₁.map e₁) (S₂.map e₂) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨b, _, hab⟩ := Finset.mem_map.mp h2
    have hval := congrArg Fin.val hab
    change n₁ + 1 + b.1 = a.1 at hval; omega
  have hnotmem : k₀ ∉ S₁.map e₁ ∪ S₂.map e₂ := by
    simp only [Finset.mem_union, Finset.mem_map, not_or, not_exists, not_and]
    refine ⟨fun a _ h ↦ ?_, fun b _ h ↦ ?_⟩
    · have hval := congrArg Fin.val h; change a.1 = n₁ at hval; omega
    · have hval := congrArg Fin.val h; change n₁ + 1 + b.1 = n₁ at hval; omega
  have hcard : S.card = S₁.card + 1 + S₂.card := by
    rw [hS_eq, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map]; ring
  have hfilt : S.filter (· < k₀) = S₁.map e₁ := by
    ext i; rw [hS_eq]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.mem_map]
    constructor
    · rintro ⟨(rfl | ⟨a, ha, rfl⟩ | ⟨b, _, rfl⟩), hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨a, ha, rfl⟩
      · exfalso; change n₁ + 1 + b.1 < n₁ at hlt; omega
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Or.inr (Or.inl ⟨a, ha, rfl⟩), a.isLt⟩
  exact ⟨hcard, by rw [hfilt, Finset.card_map]; rfl⟩

/-- Canonical lift of a right half-torus site `x : TorusHalf d m dir cut` into strip `0` of
`ℤ^d`. -/
def liftRight {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (x : TorusHalf d m dir cut) : Fin d → ℤ :=
  Function.update (fun j ↦ ((x.1 j : ℕ) : ℤ)) dir
    ((cut : ℤ) + (torusHalfCoord dir cut x.1 : ℤ))

/-- Reflected fundamental-domain lift of `y : TorusHalf d m dir cut` into strip `-1` of `ℤ^d`. -/
def liftLeft {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (y : TorusHalf d m dir cut) : Fin d → ℤ :=
  reflectZ dir (cut : ℤ) (liftRight m dir cut y)

/-- Definitional equation for `liftLeft`. -/
theorem liftLeft_def {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (y : TorusHalf d m dir cut) :
    liftLeft m dir cut y = reflectZ dir (cut : ℤ) (liftRight m dir cut y) :=
  rfl

/-- Every lifted right half-torus site `liftRight m dir cut x` lies in strip `0`. -/
theorem stripIdx_liftRight {d m : ℕ} (dir : Fin d) (cut : Fin m)
    (x : TorusHalf d m dir cut) :
    stripIdx m dir cut (liftRight m dir cut x) = 0 := by
  dsimp only [stripIdx, liftRight]
  rw [Function.update_self, add_sub_cancel_left]
  exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Nat.cast_lt.mpr (torusHalf_lt dir cut x))

/-- Every reflected half-torus lift `liftLeft m dir cut y` lies in strip `-1`. -/
theorem stripIdx_liftLeft {d : ℕ} {m : ℕ} (hm : 0 < m) (dir : Fin d) (cut : Fin m)
    (y : TorusHalf d m dir cut) :
    stripIdx m dir cut (liftLeft m dir cut y) = -1 := by
  dsimp only [liftLeft]
  rw [stripIdx_reflectZ hm, stripIdx_liftRight dir cut y]; ring

/-- Coordinate value of `liftRight` along the reflection direction `dir`. -/
theorem liftRight_apply_same {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (x : TorusHalf d m dir cut) :
    liftRight m dir cut x dir = (cut : ℤ) + (torusHalfCoord dir cut x.1 : ℤ) := by
  simp [liftRight]

/-- Coordinate value of `liftRight` along any transverse direction `j ≠ dir`. -/
theorem liftRight_apply_ne {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (x : TorusHalf d m dir cut) {j : Fin d} (hj : j ≠ dir) :
    liftRight m dir cut x j = ((x.1 j : ℕ) : ℤ) := by
  simp [liftRight, hj]

/-- Coordinate value of `liftLeft` along the reflection direction `dir`. -/
theorem liftLeft_apply_same {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (y : TorusHalf d m dir cut) :
    liftLeft m dir cut y dir = (cut : ℤ) - 1 - (torusHalfCoord dir cut y.1 : ℤ) := by
  dsimp only [liftLeft, reflectZ]
  rw [Function.update_self, liftRight_apply_same]; ring

/-- Coordinate value of `liftLeft` along any transverse direction `j ≠ dir`. -/
theorem liftLeft_apply_ne {d : ℕ} (m : ℕ) (dir : Fin d) (cut : Fin m)
    (y : TorusHalf d m dir cut) {j : Fin d} (hj : j ≠ dir) :
    liftLeft m dir cut y j = ((y.1 j : ℕ) : ℤ) := by
  dsimp only [liftLeft, reflectZ]
  rw [Function.update_of_ne hj, liftRight_apply_ne m dir cut y hj]

/-- Rewriting the periodized cross-coupling `periodicCoupling d (2 * m) J (x.1 - torusReflect y.1)`
in terms of shifts between `liftRight m dir cut x` and `liftLeft m dir cut y`. -/
theorem periodicCoupling_sub_torusReflect_eq {d m : ℕ} (hm : 0 < m)
    {J : (Fin d → ℤ) → ℝ} (heven : ∀ z, J (-z) = J z)
    (dir : Fin d) (cut : Fin m) (x y : TorusHalf d m dir cut) :
    periodicCoupling d (2 * m) J (x.1 - torusReflect dir cut y.1) =
      ∑' z : Fin d → ℤ, J (liftLeft m dir cut y + (2 * (m : ℤ)) • z - liftRight m dir cut x) := by
  let : NeZero (2 * m) := ⟨by omega⟩
  let shift : Fin d → ℤ := fun j ↦
    if j = dir then 0 else if (y.1 j : ℕ) ≤ (x.1 j : ℕ) then 0 else -1
  rw [periodicCoupling_def, ← (Equiv.subLeft shift).tsum_eq]
  refine tsum_congr fun z ↦ ?_
  rw [← heven]; congr 1; ext j
  simp only [Equiv.subLeft_apply, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  by_cases hj : j = dir
  · subst hj
    have hdir : (((x.1 j - torusReflect j cut y.1 j : Fin (2 * m)) : ℕ) : ℤ) =
        (torusHalfCoord j cut x.1 : ℤ) + (torusHalfCoord j cut y.1 : ℤ) + 1 := by
      exact_mod_cast sub_torusReflect_dir_val j cut x y
    rw [hdir, liftRight_apply_same, liftLeft_apply_same]
    dsimp only [shift]; rw [ite_eq_left rfl]; ring
  · have hxy : ((x.1 j - torusReflect dir cut y.1 j : Fin (2 * m)) : ℕ) =
        ((x.1 j - y.1 j : Fin (2 * m)) : ℕ) := by
      simp [torusReflect_apply_ne dir cut y.1 hj]
    rw [hxy, Fin.val_sub, liftRight_apply_ne m dir cut x hj, liftLeft_apply_ne m dir cut y hj]
    have hx_lt : (x.1 j : ℕ) < 2 * m := (x.1 j).isLt
    have hy_lt : (y.1 j : ℕ) < 2 * m := (y.1 j).isLt
    dsimp only [shift]; rw [ite_eq_right hj]
    split_ifs with hyx
    · have hmod : (2 * m - (y.1 j : ℕ) + (x.1 j : ℕ)) % (2 * m) =
          (x.1 j : ℕ) - (y.1 j : ℕ) := by
        rw [show 2 * m - (y.1 j : ℕ) + (x.1 j : ℕ) = ((x.1 j : ℕ) - (y.1 j : ℕ)) + 2 * m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Int.natCast_sub hyx]; ring
    · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_add, Int.natCast_sub hy_lt.le]; push_cast; ring

end QuantumSpin
