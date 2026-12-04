/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BanachUniversality.DavieSpace

/-!
# Cauchy Trace Stability for Davie's Space

Proves the uniform Cauchy tail estimate for `davieTrace α k T` as `k → ∞` using the
Hadamard/Hoeffding discrepancy bounds `σIdx_gram_le` and `θSign_sum_le`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace NormedSpace

namespace JohnsonSzankowski

private theorem lp_norm_le_sum_support {F : ℕ → Type*} [∀ m, NormedAddCommGroup (F m)]
    (s : Finset ℕ) (z : lp F 1) (hz : ∀ m ∉ s, z m = 0) :
    ‖z‖ ≤ ∑ m ∈ s, ‖z m‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  rw [tsum_eq_sum (s := s) fun m hm ↦ by simp [hz m hm]]

/-- Trace functional `β_{α,k}(T)` on `davieZ α`. -/
noncomputable def davieTrace (α : DavieParam) (k : ℕ) (T : davieZ α →L[ℝ] davieZ α) : ℝ :=
  (∑ x : Fin (d k), daviePhi α k x (T (davieU α k x))) / (d k : ℝ)

/-- `σ`-block row average for `T` at level `k`. -/
noncomputable def sigAvg (α : DavieParam) : ℕ → (davieZ α →L[ℝ] davieZ α) → ℝ
  | 0, T => (M 0 : ℝ)⁻¹ * ∑ a : Fin (M 0), rowFun α 0 (σIdx 0 a) ((T (davieG0 α a)).1 0)
  | m + 1, T =>
      (M (m + 1) : ℝ)⁻¹ * ∑ a : Fin (M (m + 1)),
        boolSign (θSign m ((πIdx m).symm a)) *
          rowFun α (m + 1) (σIdx (m + 1) a)
            ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1))

/-- `τ`-block row average for `T` at level `k`. -/
noncomputable def tauAvg (α : DavieParam) (k : ℕ) (T : davieZ α →L[ℝ] davieZ α) : ℝ :=
  (2 * M k : ℝ)⁻¹ * ∑ j : Fin (2 * M k), rowFun α k (τIdx k j) ((T (davieGVec α k j)).1 k)

private theorem d_eq_three_mul_M (k : ℕ) : (d k : ℝ) = 3 * (M k : ℝ) := by
  dsimp [d, M]; push_cast; ring

theorem davieTrace_eq (α : DavieParam) (k : ℕ) (T : davieZ α →L[ℝ] davieZ α) :
    davieTrace α k T = (1 / 3 : ℝ) * sigAvg α k T + (2 / 3 : ℝ) * tauAvg α k T := by
  have hd_pos : (0 : ℝ) < d k := Nat.cast_pos.mpr (d_pos k)
  have hM_pos : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
  have hd3 : (d k : ℝ) = 3 * (M k : ℝ) := d_eq_three_mul_M k
  cases k with
  | zero =>
      have hterm : ∀ x : Fin (d 0), daviePhi α 0 x (T (davieU α 0 x)) =
          (d 0 : ℝ)⁻¹ *
            ((∑ a : Fin (M 0), hadamardMat 0 (σIdx 0 a) x * ((T (davieG0 α a)).1 0) x) +
              (∑ j : Fin (2 * M 0), hadamardMat 0 (τIdx 0 j) x *
                ((T (davieGVec α 0 j)).1 0) x)) := fun x ↦ by
        rw [davieU_zero]
        simp only [map_smul, map_add, map_sum, smul_eq_mul, daviePhi_apply]
      simp only [davieTrace, div_eq_inv_mul, sigAvg, tauAvg, rowFun_apply]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hswap1 : (∑ x : Fin (d 0), ∑ a : Fin (M 0),
            hadamardMat 0 (σIdx 0 a) x * ((T (davieG0 α a)).1 0) x) =
          ∑ a : Fin (M 0), ∑ x : Fin (d 0),
            hadamardMat 0 (σIdx 0 a) x * ((T (davieG0 α a)).1 0) x := Finset.sum_comm
      have hswap2 : (∑ x : Fin (d 0), ∑ j : Fin (2 * M 0),
            hadamardMat 0 (τIdx 0 j) x * ((T (davieGVec α 0 j)).1 0) x) =
          ∑ j : Fin (2 * M 0), ∑ x : Fin (d 0),
            hadamardMat 0 (τIdx 0 j) x * ((T (davieGVec α 0 j)).1 0) x := Finset.sum_comm
      rw [hswap1, hswap2]
      have h1 : (d 0 : ℝ)⁻¹ * ((d 0 : ℝ)⁻¹ *
            ∑ a : Fin (M 0), ∑ x : Fin (d 0),
              hadamardMat 0 (σIdx 0 a) x * ((T (davieG0 α a)).1 0) x) =
          (1 / 3 : ℝ) * ((M 0 : ℝ)⁻¹ * ∑ a : Fin (M 0), (d 0 : ℝ)⁻¹ *
            ∑ x : Fin (d 0), hadamardMat 0 (σIdx 0 a) x * ((T (davieG0 α a)).1 0) x) := by
        rw [← Finset.mul_sum, hd3]
        field_simp [hM_pos.ne']
      have h2 : (d 0 : ℝ)⁻¹ * ((d 0 : ℝ)⁻¹ *
            ∑ j : Fin (2 * M 0), ∑ x : Fin (d 0),
              hadamardMat 0 (τIdx 0 j) x * ((T (davieGVec α 0 j)).1 0) x) =
          (2 / 3 : ℝ) * ((2 * M 0 : ℝ)⁻¹ * ∑ j : Fin (2 * M 0), (d 0 : ℝ)⁻¹ *
            ∑ x : Fin (d 0), hadamardMat 0 (τIdx 0 j) x * ((T (davieGVec α 0 j)).1 0) x) := by
        rw [← Finset.mul_sum, hd3]
        field_simp [hM_pos.ne']
      linarith
  | succ m =>
      have hterm : ∀ x : Fin (d (m + 1)), daviePhi α (m + 1) x (T (davieU α (m + 1) x)) =
          (d (m + 1) : ℝ)⁻¹ *
            ((∑ a : Fin (M (m + 1)),
                hadamardMat (m + 1) (σIdx (m + 1) a) x *
                  boolSign (θSign m ((πIdx m).symm a)) *
                  ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) +
              (∑ j : Fin (2 * M (m + 1)), hadamardMat (m + 1) (τIdx (m + 1) j) x *
                ((T (davieGVec α (m + 1) j)).1 (m + 1)) x)) := fun x ↦ by
        rw [davieU_succ]
        simp only [map_smul, map_add, map_sum, smul_eq_mul, daviePhi_apply]
      simp only [davieTrace, div_eq_inv_mul, sigAvg, tauAvg, rowFun_apply]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hswap1 : (∑ x : Fin (d (m + 1)), ∑ a : Fin (M (m + 1)),
            hadamardMat (m + 1) (σIdx (m + 1) a) x *
              boolSign (θSign m ((πIdx m).symm a)) *
              ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) =
          ∑ a : Fin (M (m + 1)), ∑ x : Fin (d (m + 1)),
            hadamardMat (m + 1) (σIdx (m + 1) a) x *
              boolSign (θSign m ((πIdx m).symm a)) *
              ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x := Finset.sum_comm
      have hswap2 : (∑ x : Fin (d (m + 1)), ∑ j : Fin (2 * M (m + 1)),
            hadamardMat (m + 1) (τIdx (m + 1) j) x *
              ((T (davieGVec α (m + 1) j)).1 (m + 1)) x) =
          ∑ j : Fin (2 * M (m + 1)), ∑ x : Fin (d (m + 1)),
            hadamardMat (m + 1) (τIdx (m + 1) j) x *
              ((T (davieGVec α (m + 1) j)).1 (m + 1)) x := Finset.sum_comm
      rw [hswap1, hswap2]
      have hswapA : ∑ a : Fin (M (m + 1)), ∑ x : Fin (d (m + 1)),
            hadamardMat (m + 1) (σIdx (m + 1) a) x *
              boolSign (θSign m ((πIdx m).symm a)) *
              ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x =
          ∑ a : Fin (M (m + 1)), boolSign (θSign m ((πIdx m).symm a)) *
            ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (σIdx (m + 1) a) x *
              ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hswapA]
      have h1 : (d (m + 1) : ℝ)⁻¹ * ((d (m + 1) : ℝ)⁻¹ *
            ∑ a : Fin (M (m + 1)), boolSign (θSign m ((πIdx m).symm a)) *
              ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (σIdx (m + 1) a) x *
                ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) =
          (1 / 3 : ℝ) * ((M (m + 1) : ℝ)⁻¹ * ∑ a : Fin (M (m + 1)),
            boolSign (θSign m ((πIdx m).symm a)) *
              ((d (m + 1) : ℝ)⁻¹ * ∑ x : Fin (d (m + 1)),
                hadamardMat (m + 1) (σIdx (m + 1) a) x *
                  ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x)) := by
        have hmul : ∀ a : Fin (M (m + 1)),
            boolSign (θSign m ((πIdx m).symm a)) * ((d (m + 1) : ℝ)⁻¹ *
              ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (σIdx (m + 1) a) x *
                ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) =
            (d (m + 1) : ℝ)⁻¹ * (boolSign (θSign m ((πIdx m).symm a)) *
              ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (σIdx (m + 1) a) x *
                ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) := fun a ↦ by ring
        rw [Finset.sum_congr rfl fun a _ ↦ hmul a, ← Finset.mul_sum, hd3]
        field_simp [hM_pos.ne']
      have h2 : (d (m + 1) : ℝ)⁻¹ * ((d (m + 1) : ℝ)⁻¹ *
            ∑ j : Fin (2 * M (m + 1)), ∑ x : Fin (d (m + 1)),
              hadamardMat (m + 1) (τIdx (m + 1) j) x *
                ((T (davieGVec α (m + 1) j)).1 (m + 1)) x) =
          (2 / 3 : ℝ) * ((2 * M (m + 1) : ℝ)⁻¹ * ∑ j : Fin (2 * M (m + 1)),
            (d (m + 1) : ℝ)⁻¹ * ∑ x : Fin (d (m + 1)),
              hadamardMat (m + 1) (τIdx (m + 1) j) x *
                ((T (davieGVec α (m + 1) j)).1 (m + 1)) x) := by
        rw [← Finset.mul_sum, hd3]
        field_simp [hM_pos.ne']
      linarith

theorem tauAvg_eq_sigAvg_succ (α : DavieParam) (m : ℕ) (T : davieZ α →L[ℝ] davieZ α) :
    tauAvg α m T = sigAvg α (m + 1) T := by
  have hrel : ∀ j : Fin (2 * M m),
      rowFun α m (τIdx m j) ((T (davieGVec α m j)).1 m) =
        boolSign (θSign m j) * rowFun α (m + 1) (σIdx (m + 1) (πIdx m j))
          ((T (davieGVec α m j)).1 (m + 1)) := fun j ↦ by
    have hz := (mem_davieZ_iff α (T (davieGVec α m j)).1).mp (T (davieGVec α m j)).2 m j
    rw [lpOnePairing_genW] at hz
    linarith
  simp only [tauAvg, sigAvg]
  rw [Finset.sum_congr rfl fun j _ ↦ hrel j]
  rw [Fintype.sum_equiv (πIdx m)
    (fun j ↦ boolSign (θSign m j) * rowFun α (m + 1) (σIdx (m + 1) (πIdx m j))
      ((T (davieGVec α m j)).1 (m + 1)))
    (fun a ↦ boolSign (θSign m ((πIdx m).symm a)) * rowFun α (m + 1) (σIdx (m + 1) a)
      ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)))
    (fun j ↦ by simp)]
  congr 1
  congr 1
  exact_mod_cast two_mul_M m

/-- Discrepancy vector `v_{α,k,x} ∈ davieZ α` realizing `sigAvg α k T - tauAvg α k T`. -/
noncomputable def davieV (α : DavieParam) : ∀ k : ℕ, Fin (d k) → davieZ α
  | 0, x =>
      (M 0 : ℝ)⁻¹ • (∑ a : Fin (M 0), hadamardMat 0 (σIdx 0 a) x • davieG0 α a) -
        (2 * M 0 : ℝ)⁻¹ • (∑ j : Fin (2 * M 0), hadamardMat 0 (τIdx 0 j) x • davieGVec α 0 j)
  | m + 1, x =>
      (M (m + 1) : ℝ)⁻¹ • (∑ a : Fin (M (m + 1)),
        (hadamardMat (m + 1) (σIdx (m + 1) a) x * boolSign (θSign m ((πIdx m).symm a))) •
          davieGVec α m ((πIdx m).symm a)) -
      (2 * M (m + 1) : ℝ)⁻¹ •
        (∑ j : Fin (2 * M (m + 1)), hadamardMat (m + 1) (τIdx (m + 1) j) x •
          davieGVec α (m + 1) j)

theorem sigAvg_sub_tauAvg_eq (α : DavieParam) (k : ℕ) (T : davieZ α →L[ℝ] davieZ α) :
    sigAvg α k T - tauAvg α k T =
      (d k : ℝ)⁻¹ * ∑ x : Fin (d k), daviePhi α k x (T (davieV α k x)) := by
  cases k with
  | zero =>
      have hterm : ∀ x : Fin (d 0), daviePhi α 0 x (T (davieV α 0 x)) =
          (M 0 : ℝ)⁻¹ * (∑ a : Fin (M 0), hadamardMat 0 (σIdx 0 a) x *
            ((T (davieG0 α a)).1 0) x) -
          (2 * M 0 : ℝ)⁻¹ * (∑ j : Fin (2 * M 0), hadamardMat 0 (τIdx 0 j) x *
            ((T (davieGVec α 0 j)).1 0) x) := fun x ↦ by
        simp only [davieV, map_sub, map_smul, map_sum, smul_eq_mul, daviePhi_apply]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_sub_distrib, mul_sub,
        ← Finset.mul_sum, ← Finset.mul_sum]
      have hswap1 : (∑ x : Fin (d 0), ∑ a : Fin (M 0),
            hadamardMat 0 (σIdx 0 a) x * ((T (davieG0 α a)).1 0) x) =
          ∑ a : Fin (M 0), ∑ x : Fin (d 0),
            hadamardMat 0 (σIdx 0 a) x * ((T (davieG0 α a)).1 0) x := Finset.sum_comm
      have hswap2 : (∑ x : Fin (d 0), ∑ j : Fin (2 * M 0),
            hadamardMat 0 (τIdx 0 j) x * ((T (davieGVec α 0 j)).1 0) x) =
          ∑ j : Fin (2 * M 0), ∑ x : Fin (d 0),
            hadamardMat 0 (τIdx 0 j) x * ((T (davieGVec α 0 j)).1 0) x := Finset.sum_comm
      rw [hswap1, hswap2]
      simp only [sigAvg, tauAvg, rowFun_apply]
      have h1 : (d 0 : ℝ)⁻¹ * ((M 0 : ℝ)⁻¹ * ∑ a : Fin (M 0), ∑ x : Fin (d 0),
            hadamardMat 0 (σIdx 0 a) x * ((T (davieG0 α a)).1 0) x) =
          (M 0 : ℝ)⁻¹ * ∑ a : Fin (M 0), (d 0 : ℝ)⁻¹ * ∑ x : Fin (d 0),
            hadamardMat 0 (σIdx 0 a) x * ((T (davieG0 α a)).1 0) x := by
        rw [← Finset.mul_sum]; ring
      have h2 : (d 0 : ℝ)⁻¹ * ((2 * M 0 : ℝ)⁻¹ * ∑ j : Fin (2 * M 0), ∑ x : Fin (d 0),
            hadamardMat 0 (τIdx 0 j) x * ((T (davieGVec α 0 j)).1 0) x) =
          (2 * M 0 : ℝ)⁻¹ * ∑ j : Fin (2 * M 0), (d 0 : ℝ)⁻¹ * ∑ x : Fin (d 0),
            hadamardMat 0 (τIdx 0 j) x * ((T (davieGVec α 0 j)).1 0) x := by
        rw [← Finset.mul_sum]; ring
      linarith
  | succ m =>
      have hterm : ∀ x : Fin (d (m + 1)), daviePhi α (m + 1) x (T (davieV α (m + 1) x)) =
          (M (m + 1) : ℝ)⁻¹ * (∑ a : Fin (M (m + 1)),
            hadamardMat (m + 1) (σIdx (m + 1) a) x * boolSign (θSign m ((πIdx m).symm a)) *
              ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) -
          (2 * M (m + 1) : ℝ)⁻¹ * (∑ j : Fin (2 * M (m + 1)),
            hadamardMat (m + 1) (τIdx (m + 1) j) x *
              ((T (davieGVec α (m + 1) j)).1 (m + 1)) x) := fun x ↦ by
        simp only [davieV, map_sub, map_smul, map_sum, smul_eq_mul, daviePhi_apply]
      rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_sub_distrib, mul_sub,
        ← Finset.mul_sum, ← Finset.mul_sum]
      have hswap1 : (∑ x : Fin (d (m + 1)), ∑ a : Fin (M (m + 1)),
            hadamardMat (m + 1) (σIdx (m + 1) a) x *
              boolSign (θSign m ((πIdx m).symm a)) *
              ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) =
          ∑ a : Fin (M (m + 1)), ∑ x : Fin (d (m + 1)),
            hadamardMat (m + 1) (σIdx (m + 1) a) x *
              boolSign (θSign m ((πIdx m).symm a)) *
              ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x := Finset.sum_comm
      have hswap2 : (∑ x : Fin (d (m + 1)), ∑ j : Fin (2 * M (m + 1)),
            hadamardMat (m + 1) (τIdx (m + 1) j) x *
              ((T (davieGVec α (m + 1) j)).1 (m + 1)) x) =
          ∑ j : Fin (2 * M (m + 1)), ∑ x : Fin (d (m + 1)),
            hadamardMat (m + 1) (τIdx (m + 1) j) x *
              ((T (davieGVec α (m + 1) j)).1 (m + 1)) x := Finset.sum_comm
      rw [hswap1, hswap2]
      simp only [sigAvg, tauAvg, rowFun_apply]
      have hswapA : ∑ a : Fin (M (m + 1)), ∑ x : Fin (d (m + 1)),
            hadamardMat (m + 1) (σIdx (m + 1) a) x *
              boolSign (θSign m ((πIdx m).symm a)) *
              ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x =
          ∑ a : Fin (M (m + 1)), boolSign (θSign m ((πIdx m).symm a)) *
            ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (σIdx (m + 1) a) x *
              ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hswapA]
      have h1 : (d (m + 1) : ℝ)⁻¹ * ((M (m + 1) : ℝ)⁻¹ * ∑ a : Fin (M (m + 1)),
            boolSign (θSign m ((πIdx m).symm a)) * ∑ x : Fin (d (m + 1)),
              hadamardMat (m + 1) (σIdx (m + 1) a) x *
                ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) =
          (M (m + 1) : ℝ)⁻¹ * ∑ a : Fin (M (m + 1)),
            boolSign (θSign m ((πIdx m).symm a)) * ((d (m + 1) : ℝ)⁻¹ *
              ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (σIdx (m + 1) a) x *
                ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) := by
        have hmul : ∀ a : Fin (M (m + 1)),
            boolSign (θSign m ((πIdx m).symm a)) * ((d (m + 1) : ℝ)⁻¹ *
              ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (σIdx (m + 1) a) x *
                ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) =
            (d (m + 1) : ℝ)⁻¹ * (boolSign (θSign m ((πIdx m).symm a)) *
              ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (σIdx (m + 1) a) x *
                ((T (davieGVec α m ((πIdx m).symm a))).1 (m + 1)) x) := fun a ↦ by ring
        rw [Finset.sum_congr rfl fun a _ ↦ hmul a, ← Finset.mul_sum]; ring
      have h2 : (d (m + 1) : ℝ)⁻¹ * ((2 * M (m + 1) : ℝ)⁻¹ * ∑ j : Fin (2 * M (m + 1)),
            ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (τIdx (m + 1) j) x *
              ((T (davieGVec α (m + 1) j)).1 (m + 1)) x) =
          (2 * M (m + 1) : ℝ)⁻¹ * ∑ j : Fin (2 * M (m + 1)), (d (m + 1) : ℝ)⁻¹ *
            ∑ x : Fin (d (m + 1)), hadamardMat (m + 1) (τIdx (m + 1) j) x *
              ((T (davieGVec α (m + 1) j)).1 (m + 1)) x := by
        rw [← Finset.mul_sum]; ring
      linarith

private theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
  linarith

private theorem log_d_mul_le (k : ℕ) :
    Real.log (2 * ((d k * d (k + 1) : ℕ) : ℝ) + 1) ≤ 2 * ((k : ℝ) + 5) := by
  have hpow : (2 : ℝ) ^ (2 * k + 10) ≤ Real.exp (2 * ((k : ℝ) + 5)) := by
    calc (2 : ℝ) ^ (2 * k + 10)
        ≤ (Real.exp 1) ^ (2 * k + 10) := pow_le_pow_left₀ (by norm_num) two_le_exp_one _
      _ = Real.exp ((2 * k + 10 : ℕ) * (1 : ℝ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * ((k : ℝ) + 5)) := by congr 1; push_cast; ring
  have hnat : 2 * (d k * d (k + 1)) + 1 ≤ 2 ^ (2 * k + 10) := by
    rw [d_def, d_def]
    have h2 : (2 : ℕ) ^ (2 * k + 10) = 1024 * 2 ^ (2 * k) := by
      rw [pow_add]; ring
    have hmul : 2 * (12 * 2 ^ k * (12 * 2 ^ (k + 1))) + 1 = 576 * (2 ^ k * 2 ^ k) + 1 := by
      rw [pow_succ]; ring
    have hpow2 : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    have hge1 : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
    omega
  have hr : (2 * ((d k * d (k + 1) : ℕ) : ℝ) + 1) ≤ Real.exp (2 * ((k : ℝ) + 5)) := by
    exact le_trans (by exact_mod_cast hnat) hpow
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hr

private theorem log_d_sq_le (k : ℕ) :
    Real.log (2 * (d k : ℝ) ^ 2 + 1) ≤ 2 * ((k : ℝ) + 5) := by
  refine le_trans ?_ (log_d_mul_le k)
  refine Real.log_le_log (by positivity) ?_
  have hle : d k ≤ d (k + 1) := by rw [d_def, d_def]; omega
  have hsq : d k ^ 2 ≤ d k * d (k + 1) := by
    rw [sq]
    exact Nat.mul_le_mul_left _ hle
  have hsq_r : (d k : ℝ) ^ 2 ≤ ((d k * d (k + 1) : ℕ) : ℝ) := by exact_mod_cast hsq
  exact add_le_add (mul_le_mul_of_nonneg_left hsq_r (by norm_num : (0 : ℝ) ≤ 2)) (le_refl (1 : ℝ))

private theorem davieV_coord_self_eq (α : DavieParam) (k : ℕ) (x y : Fin (d k)) :
    ((davieV α k x).1 k) y =
      (M k : ℝ)⁻¹ * ∑ a : Fin (M k), hadamardMat k (σIdx k a) x * hadamardMat k (σIdx k a) y -
      (2 * M k : ℝ)⁻¹ *
        ∑ j : Fin (2 * M k), hadamardMat k (τIdx k j) x * hadamardMat k (τIdx k j) y := by
  cases k with
  | zero =>
      simp only [davieV, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, lp.coeFn_sub,
        lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        davieG0_coord_zero, davieGVec_coord_self]
  | succ m =>
      simp only [davieV, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, lp.coeFn_sub,
        lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        davieGVec_coord_succ, davieGVec_coord_self, Equiv.apply_symm_apply]
      congr 2
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      calc hadamardMat (m + 1) (σIdx (m + 1) a) x * boolSign (θSign m ((πIdx m).symm a)) *
            (boolSign (θSign m ((πIdx m).symm a)) * hadamardMat (m + 1) (σIdx (m + 1) a) y)
          = hadamardMat (m + 1) (σIdx (m + 1) a) x *
              (boolSign (θSign m ((πIdx m).symm a)) ^ 2) *
              hadamardMat (m + 1) (σIdx (m + 1) a) y := by ring
        _ = hadamardMat (m + 1) (σIdx (m + 1) a) x *
              hadamardMat (m + 1) (σIdx (m + 1) a) y := by rw [boolSign_sq, mul_one]

private theorem davieV_coord_self_abs_le (α : DavieParam) (k : ℕ) (x y : Fin (d k)) :
    |((davieV α k x).1 k) y| ≤ 4 * Real.sqrt ((k : ℝ) + 5) / Real.sqrt (M k : ℝ) := by
  rw [davieV_coord_self_eq]
  have hM_pos : (0 : ℝ) < M k := Nat.cast_pos.mpr (M_pos k)
  by_cases hxy : x = y
  · subst hxy
    have hs1 : ∑ a : Fin (M k), hadamardMat k (σIdx k a) x * hadamardMat k (σIdx k a) x =
        (M k : ℝ) := by
      have hsq : ∀ a, hadamardMat k (σIdx k a) x * hadamardMat k (σIdx k a) x = 1 := fun a ↦ by
        rw [← sq, ← sq_abs, abs_hadamardMat, one_pow]
      simp [hsq]
    have hs2 : ∑ j : Fin (2 * M k), hadamardMat k (τIdx k j) x * hadamardMat k (τIdx k j) x =
        (2 * M k : ℝ) := by
      have hsq : ∀ j, hadamardMat k (τIdx k j) x * hadamardMat k (τIdx k j) x = 1 := fun j ↦ by
        rw [← sq, ← sq_abs, abs_hadamardMat, one_pow]
      simp [hsq]
    rw [hs1, hs2, inv_mul_cancel₀ hM_pos.ne', inv_mul_cancel₀ (by positivity), sub_self, abs_zero]
    positivity
  · have hsplit := sum_split_σ_τ k (fun γ ↦ hadamardMat k γ x * hadamardMat k γ y)
    have hortho := hadamardMat_col_ortho k x y
    simp only [hxy, ↓reduceIte] at hortho
    have hτ : ∑ j : Fin (2 * M k), hadamardMat k (τIdx k j) x * hadamardMat k (τIdx k j) y =
        - ∑ a : Fin (M k), hadamardMat k (σIdx k a) x * hadamardMat k (σIdx k a) y := by
      linarith
    rw [hτ]
    have hdiff : (M k : ℝ)⁻¹ * ∑ a : Fin (M k), hadamardMat k (σIdx k a) x *
            hadamardMat k (σIdx k a) y -
          (2 * M k : ℝ)⁻¹ * (- ∑ a : Fin (M k), hadamardMat k (σIdx k a) x *
            hadamardMat k (σIdx k a) y) =
        (3 / (2 * (M k : ℝ))) *
          ∑ a : Fin (M k), hadamardMat k (σIdx k a) x * hadamardMat k (σIdx k a) y := by
      field_simp [hM_pos.ne']
      ring
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
    have hb1 := σIdx_gram_le k hxy
    have hblog : bound1 k ≤ (8 / 3 : ℝ) * Real.sqrt ((M k : ℝ) * ((k : ℝ) + 5)) := by
      rw [bound1_def]
      have hle : 32 / 9 * (M k : ℝ) * Real.log (2 * (d k : ℝ) ^ 2 + 1) ≤
          (8 / 3 : ℝ) ^ 2 * ((M k : ℝ) * ((k : ℝ) + 5)) := by
        have hlg := log_d_sq_le k
        nlinarith [hM_pos]
      calc Real.sqrt (32 / 9 * (M k : ℝ) * Real.log (2 * (d k : ℝ) ^ 2 + 1))
          ≤ Real.sqrt ((8 / 3 : ℝ) ^ 2 * ((M k : ℝ) * ((k : ℝ) + 5))) := Real.sqrt_le_sqrt hle
        _ = (8 / 3 : ℝ) * Real.sqrt ((M k : ℝ) * ((k : ℝ) + 5)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    calc (3 / (2 * (M k : ℝ))) *
          |∑ a : Fin (M k), hadamardMat k (σIdx k a) x * hadamardMat k (σIdx k a) y|
        ≤ (3 / (2 * (M k : ℝ))) * ((8 / 3 : ℝ) * Real.sqrt ((M k : ℝ) * ((k : ℝ) + 5))) :=
          mul_le_mul_of_nonneg_left (le_trans hb1 hblog) (by positivity)
      _ = 4 * Real.sqrt ((k : ℝ) + 5) / Real.sqrt (M k : ℝ) := by
          rw [Real.sqrt_mul hM_pos.le]
          have hsq : Real.sqrt (M k : ℝ) ^ 2 = (M k : ℝ) := Real.sq_sqrt hM_pos.le
          have hsqrt_pos : 0 < Real.sqrt (M k : ℝ) := Real.sqrt_pos.mpr hM_pos
          field_simp [hM_pos.ne', hsqrt_pos.ne']
          rw [hsq]
          ring

private theorem piLp_norm_le_of_entry_le {L : ℕ} {p B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    (v : PiLp (ENNReal.ofReal p) (fun _ : Fin L ↦ ℝ)) (hv : ∀ y : Fin L, |v y| ≤ B) :
    ‖v‖ ≤ (L : ℝ) ^ (1 / p) * B := by
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hp)]
  simp only [htoReal, Real.norm_eq_abs, one_div]
  have hsum : ∑ y : Fin L, |v y| ^ p ≤ (L : ℝ) * B ^ p := by
    calc ∑ y : Fin L, |v y| ^ p
        ≤ ∑ _y : Fin L, B ^ p := Finset.sum_le_sum fun y _ ↦
          Real.rpow_le_rpow (abs_nonneg _) (hv y) hp.le
      _ = (L : ℝ) * B ^ p := by simp
  calc (∑ y : Fin L, |v y| ^ p) ^ p⁻¹
      ≤ ((L : ℝ) * B ^ p) ^ p⁻¹ := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        hsum (inv_nonneg.mpr hp.le)
    _ = (L : ℝ) ^ p⁻¹ * B := by
        rw [Real.mul_rpow (Nat.cast_nonneg L) (Real.rpow_nonneg hB p),
          ← Real.rpow_mul hB, mul_inv_cancel₀ hp.ne', Real.rpow_one]

private theorem rpow_M_ratio_le (α : DavieParam) (m : ℕ) :
    (M m : ℝ) ^ (1 / α.1) / Real.sqrt (M m : ℝ) ≤ (2 ^ (-1 / 6 : ℝ)) ^ m := by
  have hα1 : (3 : ℝ) < α.1 := α.2.1
  have hM_ge1 : (1 : ℝ) ≤ (M m : ℝ) := by
    have hpos : 1 ≤ M m := M_pos m
    exact_mod_cast hpos
  have hexp : 1 / α.1 - 1 / 2 ≤ (-1 / 6 : ℝ) := by
    have hlt : 1 / α.1 < 1 / 3 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hsub : (M m : ℝ) ^ (1 / α.1) / Real.sqrt (M m : ℝ) = (M m : ℝ) ^ (1 / α.1 - 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by linarith)]
  have h2m_ge : (2 : ℝ) ^ m ≤ (M m : ℝ) := by
    dsimp [M]; push_cast
    have hnn : 0 ≤ (2 : ℝ) ^ m := by positivity
    linarith
  have h1 : (M m : ℝ) ^ (1 / α.1 - 1 / 2) ≤ (M m : ℝ) ^ (-1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hM_ge1 hexp
  have h2 : (M m : ℝ) ^ (-1 / 6 : ℝ) ≤ ((2 : ℝ) ^ m) ^ (-1 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) h2m_ge (by norm_num)
  have h3 : ((2 : ℝ) ^ m) ^ (-1 / 6 : ℝ) = (2 ^ (-1 / 6 : ℝ)) ^ m := by
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact hsub ▸ h1.trans (h2.trans h3.le)

private theorem norm_davieV_block_self_le (α : DavieParam) (k : ℕ) (x : Fin (d k)) :
    ‖(davieV α k x).1 k‖ ≤ 12 * Real.sqrt ((k : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ k := by
  have hα : 0 < α.1 := by linarith [α.2.1]
  have hinv_le : (1 / α.1 : ℝ) ≤ 1 := (div_le_one hα).mpr (by linarith [α.2.1])
  have h3rpow : (3 : ℝ) ^ (1 / α.1) ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hinv_le
  have hbound := piLp_norm_le_of_entry_le hα (by positivity) ((davieV α k x).1 k)
    (davieV_coord_self_abs_le α k x)
  have hd3 : (d k : ℝ) ^ (1 / α.1) = (3 : ℝ) ^ (1 / α.1) * (M k : ℝ) ^ (1 / α.1) := by
    rw [d_eq_three_mul_M, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  calc ‖(davieV α k x).1 k‖
      ≤ (d k : ℝ) ^ (1 / α.1) * (4 * Real.sqrt ((k : ℝ) + 5) / Real.sqrt (M k : ℝ)) := hbound
    _ = 4 * (3 : ℝ) ^ (1 / α.1) * Real.sqrt ((k : ℝ) + 5) *
          ((M k : ℝ) ^ (1 / α.1) / Real.sqrt (M k : ℝ)) := by
        rw [hd3]; ring
    _ ≤ 4 * 3 * Real.sqrt ((k : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ k := by
        gcongr
        exact rpow_M_ratio_le α k
    _ = 12 * Real.sqrt ((k : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ k := by ring

private theorem bound2_le (m : ℕ) :
    bound2 m ≤ 3 * Real.sqrt ((M m : ℝ) * ((m : ℝ) + 5)) := by
  rw [bound2_def]
  have hM_pos : (0 : ℝ) ≤ M m := Nat.cast_nonneg _
  have hle : 2 * ((2 * M m : ℕ) : ℝ) * Real.log (2 * (d m * d (m + 1) : ℕ) + 1) ≤
      3 ^ 2 * ((M m : ℝ) * ((m : ℝ) + 5)) := by
    have hlg := log_d_mul_le m
    rw [Nat.cast_mul] at hlg
    have hmul : 4 * (M m : ℝ) * Real.log (2 * ((d m : ℝ) * (d (m + 1) : ℝ)) + 1) ≤
        4 * (M m : ℝ) * (2 * ((m : ℝ) + 5)) := mul_le_mul_of_nonneg_left hlg (by positivity)
    have hnn : 0 ≤ (M m : ℝ) * ((m : ℝ) + 5) := mul_nonneg hM_pos (by positivity)
    calc 2 * ((2 * M m : ℕ) : ℝ) * Real.log (2 * (d m * d (m + 1) : ℕ) + 1)
        = 4 * (M m : ℝ) * Real.log (2 * ((d m : ℝ) * (d (m + 1) : ℝ)) + 1) := by push_cast; ring
      _ ≤ 4 * (M m : ℝ) * (2 * ((m : ℝ) + 5)) := hmul
      _ = 8 * ((M m : ℝ) * ((m : ℝ) + 5)) := by ring
      _ ≤ 3 ^ 2 * ((M m : ℝ) * ((m : ℝ) + 5)) := by linarith
  calc Real.sqrt (2 * ((2 * M m : ℕ) : ℝ) * Real.log (2 * (d m * d (m + 1) : ℕ) + 1))
      ≤ Real.sqrt (3 ^ 2 * ((M m : ℝ) * ((m : ℝ) + 5))) := Real.sqrt_le_sqrt hle
    _ = 3 * Real.sqrt ((M m : ℝ) * ((m : ℝ) + 5)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

private theorem davieV_zero_coord_one_le (α : DavieParam) (x : Fin (d 0)) :
    ‖(davieV α 0 x).1 1‖ ≤ 9 * Real.sqrt 5 := by
  have hα : 0 < α.1 := by linarith [α.2.1]
  have hentry : ∀ w : Fin (d 1), |((davieV α 0 x).1 1) w| ≤ (3 / 4 : ℝ) * Real.sqrt 5 := fun w ↦ by
    have heq : ((davieV α 0 x).1 1) w = - ((2 * M 0 : ℝ)⁻¹ * ∑ j : Fin (2 * M 0),
        boolSign (θSign 0 j) * hadamardMat 0 (τIdx 0 j) x *
          hadamardMat 1 (σIdx 1 (πIdx 0 j)) w) := by
      simp only [davieV, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, lp.coeFn_sub,
        lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
      have h0 : ∀ a : Fin (M 0), ((davieG0 α a).1 1) w = 0 := fun a ↦ by
        rw [davieG0_coord_ne α a (by omega)]
        rfl
      simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h0, mul_zero,
        Finset.sum_const_zero, zero_sub, davieGVec_coord_succ]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have hb := θSign_sum_le 0 x w
    have hb2 := bound2_le 0
    have hM0 : (M 0 : ℝ) = 4 := by rw [M_zero]; norm_num
    rw [hM0] at hb2 ⊢
    norm_num at hb2
    calc (2 * (4 : ℝ))⁻¹ * |∑ j : Fin (2 * M 0), boolSign (θSign 0 j) *
            hadamardMat 0 (τIdx 0 j) x * hadamardMat 1 (σIdx 1 (πIdx 0 j)) w|
        ≤ (2 * 4 : ℝ)⁻¹ * (3 * Real.sqrt 20) :=
          mul_le_mul_of_nonneg_left (le_trans hb hb2) (by positivity)
      _ = (3 / 4 : ℝ) * Real.sqrt 5 := by
          rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]
          ring
  have hbound := piLp_norm_le_of_entry_le hα (by positivity) ((davieV α 0 x).1 1) hentry
  have hd1_exact : (d 1 : ℝ) = 24 := by rw [d_def]; norm_num
  have h12 : (d 1 : ℝ) ^ (1 / α.1) ≤ 12 := by
    rw [hd1_exact]
    have hle : (24 : ℝ) ^ (1 / α.1) ≤ 24 ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith [α.2.1])
    have h24 : (24 : ℝ) ^ (1 / 3 : ℝ) ≤ 12 := by
      have hpow : (24 : ℝ) ≤ 12 ^ 3 := by norm_num
      have hr := Real.rpow_le_rpow (by norm_num) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast (12 : ℝ) 3, ← Real.rpow_mul (by norm_num)] at hr
      norm_num at hr
      exact hr
    exact hle.trans h24
  calc ‖(davieV α 0 x).1 1‖
      ≤ (d 1 : ℝ) ^ (1 / α.1) * ((3 / 4 : ℝ) * Real.sqrt 5) := hbound
    _ ≤ 12 * ((3 / 4 : ℝ) * Real.sqrt 5) := by gcongr
    _ = 9 * Real.sqrt 5 := by ring

private theorem davieV_succ_coord_pred_le (α : DavieParam) (m : ℕ) (x : Fin (d (m + 1))) :
    ‖(davieV α (m + 1) x).1 m‖ ≤
      10 * Real.sqrt ((m + 1 : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ (m + 1) := by
  have hα : 0 < α.1 := by linarith [α.2.1]
  have hinv_le : (1 / α.1 : ℝ) ≤ 1 := (div_le_one hα).mpr (by linarith [α.2.1])
  have h3rpow : (3 : ℝ) ^ (1 / α.1) ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hinv_le
  have hentry : ∀ w : Fin (d m), |((davieV α (m + 1) x).1 m) w| ≤
      (3 / 2 : ℝ) * Real.sqrt ((m : ℝ) + 5) / Real.sqrt (M m : ℝ) := fun w ↦ by
    have heq : ((davieV α (m + 1) x).1 m) w = (2 * M m : ℝ)⁻¹ * ∑ j : Fin (2 * M m),
        boolSign (θSign m j) * hadamardMat m (τIdx m j) w *
          hadamardMat (m + 1) (σIdx (m + 1) (πIdx m j)) x := by
      simp only [davieV, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, lp.coeFn_sub,
        lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
      have h0 : ∀ j : Fin (2 * M (m + 1)), ((davieGVec α (m + 1) j).1 m) w = 0 := fun j ↦ by
        rw [davieGVec_coord_ne α (m + 1) j (by omega) (by omega)]
        rfl
      simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h0, mul_zero,
        Finset.sum_const_zero, sub_zero, davieGVec_coord_self]
      rw [show (M (m + 1) : ℝ) = (2 * M m : ℝ) by exact_mod_cast (two_mul_M m).symm]
      congr 1
      rw [Fintype.sum_equiv (πIdx m)
        (fun j ↦ boolSign (θSign m j) * hadamardMat m (τIdx m j) w *
          hadamardMat (m + 1) (σIdx (m + 1) (πIdx m j)) x)
        (fun a ↦ hadamardMat (m + 1) (σIdx (m + 1) a) x *
          boolSign (θSign m ((πIdx m).symm a)) *
          hadamardMat m (τIdx m ((πIdx m).symm a)) w)
        (fun j ↦ by simp only [Equiv.symm_apply_apply]; ring)]
    rw [heq, abs_mul, abs_of_nonneg (by positivity)]
    have hb := θSign_sum_le m w x
    have hb2 := bound2_le m
    have hM_pos : (0 : ℝ) < M m := Nat.cast_pos.mpr (M_pos m)
    have hsqrt_pos : 0 < Real.sqrt (M m : ℝ) := Real.sqrt_pos.mpr hM_pos
    calc (2 * (M m : ℝ))⁻¹ * |∑ j : Fin (2 * M m), boolSign (θSign m j) *
            hadamardMat m (τIdx m j) w * hadamardMat (m + 1) (σIdx (m + 1) (πIdx m j)) x|
        ≤ (2 * (M m : ℝ))⁻¹ * (3 * Real.sqrt ((M m : ℝ) * ((m : ℝ) + 5))) :=
          mul_le_mul_of_nonneg_left (le_trans hb hb2) (by positivity)
      _ = (3 / 2 : ℝ) * Real.sqrt ((m : ℝ) + 5) / Real.sqrt (M m : ℝ) := by
          rw [Real.sqrt_mul hM_pos.le]
          have hsq : Real.sqrt (M m : ℝ) ^ 2 = (M m : ℝ) := Real.sq_sqrt hM_pos.le
          field_simp [hM_pos.ne', hsqrt_pos.ne']
          rw [hsq]
  have hbound := piLp_norm_le_of_entry_le hα (by positivity) ((davieV α (m + 1) x).1 m) hentry
  have hd3 : (d m : ℝ) ^ (1 / α.1) = (3 : ℝ) ^ (1 / α.1) * (M m : ℝ) ^ (1 / α.1) := by
    rw [d_eq_three_mul_M, Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
  have h2_6 : (1 : ℝ) ≤ 2 * (2 ^ (-1 / 6 : ℝ)) := by
    have hle : (1 / 2 : ℝ) ≤ 2 ^ (-1 / 6 : ℝ) := by
      have hr : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [hr]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    linarith
  have hsqrt_mono : Real.sqrt ((m : ℝ) + 5) ≤ Real.sqrt ((m + 1 : ℝ) + 5) :=
    Real.sqrt_le_sqrt (by linarith)
  calc ‖(davieV α (m + 1) x).1 m‖
      ≤ (d m : ℝ) ^ (1 / α.1) *
          ((3 / 2 : ℝ) * Real.sqrt ((m : ℝ) + 5) / Real.sqrt (M m : ℝ)) := hbound
    _ = (3 / 2 : ℝ) * (3 : ℝ) ^ (1 / α.1) * Real.sqrt ((m : ℝ) + 5) *
          ((M m : ℝ) ^ (1 / α.1) / Real.sqrt (M m : ℝ)) := by
        rw [hd3]; ring
    _ ≤ (9 / 2 : ℝ) * Real.sqrt ((m + 1 : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ m := by
        have h1 := rpow_M_ratio_le α m
        gcongr
        nlinarith [h3rpow]
    _ = (9 / 2 : ℝ) * Real.sqrt ((m + 1 : ℝ) + 5) * (1 * (2 ^ (-1 / 6 : ℝ)) ^ m) := by ring
    _ ≤ (9 / 2 : ℝ) * Real.sqrt ((m + 1 : ℝ) + 5) *
          (2 * (2 ^ (-1 / 6 : ℝ)) * (2 ^ (-1 / 6 : ℝ)) ^ m) := by
        gcongr
    _ ≤ 10 * Real.sqrt ((m + 1 : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ (m + 1) := by
        rw [pow_succ']
        have hnn : 0 ≤ Real.sqrt ((m + 1 : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ) * (2 ^ (-1 / 6 : ℝ)) ^ m) :=
          by positivity
        linarith

private theorem davieV_succ_coord_succ_le (α : DavieParam) (m : ℕ) (x : Fin (d (m + 1))) :
    ‖(davieV α (m + 1) x).1 (m + 2)‖ ≤
      9 * Real.sqrt ((m + 1 : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ (m + 1) := by
  have hα : 0 < α.1 := by linarith [α.2.1]
  have hinv_le : (1 / α.1 : ℝ) ≤ 1 := (div_le_one hα).mpr (by linarith [α.2.1])
  have h3rpow : (3 : ℝ) ^ (1 / α.1) ≤ 3 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hinv_le
  have h2rpow : (2 : ℝ) ^ (1 / α.1) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hinv_le
  have hentry : ∀ w : Fin (d (m + 2)), |((davieV α (m + 1) x).1 (m + 2)) w| ≤
      (3 / 2 : ℝ) * Real.sqrt (((m + 1 : ℕ) : ℝ) + 5) / Real.sqrt (M (m + 1) : ℝ) := fun w ↦ by
    have heq : ((davieV α (m + 1) x).1 (m + 2)) w = - ((2 * M (m + 1) : ℝ)⁻¹ *
        ∑ j : Fin (2 * M (m + 1)), boolSign (θSign (m + 1) j) *
          hadamardMat (m + 1) (τIdx (m + 1) j) x *
          hadamardMat (m + 2) (σIdx (m + 2) (πIdx (m + 1) j)) w) := by
      simp only [davieV, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, lp.coeFn_sub,
        lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply, piLp_finset_sum_apply]
      have h0 : ∀ a : Fin (M (m + 1)),
          ((davieGVec α m ((πIdx m).symm a)).1 (m + 2)) w = 0 := fun a ↦ by
        rw [davieGVec_coord_ne α m ((πIdx m).symm a) (by omega) (by omega)]
        rfl
      simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h0, mul_zero,
        Finset.sum_const_zero, zero_sub, davieGVec_coord_succ]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have hb := θSign_sum_le (m + 1) x w
    have hb2 := bound2_le (m + 1)
    have hM_pos : (0 : ℝ) < M (m + 1) := Nat.cast_pos.mpr (M_pos (m + 1))
    have hsqrt_pos : 0 < Real.sqrt (M (m + 1) : ℝ) := Real.sqrt_pos.mpr hM_pos
    calc (2 * (M (m + 1) : ℝ))⁻¹ * |∑ j : Fin (2 * M (m + 1)), boolSign (θSign (m + 1) j) *
            hadamardMat (m + 1) (τIdx (m + 1) j) x *
            hadamardMat (m + 2) (σIdx (m + 2) (πIdx (m + 1) j)) w|
        ≤ (2 * (M (m + 1) : ℝ))⁻¹ * (3 * Real.sqrt ((M (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) + 5))) :=
          mul_le_mul_of_nonneg_left (le_trans hb hb2) (by positivity)
      _ = (3 / 2 : ℝ) * Real.sqrt (((m + 1 : ℕ) : ℝ) + 5) / Real.sqrt (M (m + 1) : ℝ) := by
          rw [Real.sqrt_mul hM_pos.le]
          have hsq : Real.sqrt (M (m + 1) : ℝ) ^ 2 = (M (m + 1) : ℝ) := Real.sq_sqrt hM_pos.le
          field_simp [hM_pos.ne', hsqrt_pos.ne']
          rw [hsq]
  have hbound := piLp_norm_le_of_entry_le hα (by positivity) ((davieV α (m + 1) x).1 (m + 2)) hentry
  have hd2 : (d (m + 2) : ℝ) ^ (1 / α.1) =
      (2 : ℝ) ^ (1 / α.1) * (3 : ℝ) ^ (1 / α.1) * (M (m + 1) : ℝ) ^ (1 / α.1) := by
    have hdeq : (d (m + 2) : ℝ) = 2 * (3 * (M (m + 1) : ℝ)) := by
      rw [d_def, M_def, pow_succ]; push_cast; ring
    rw [hdeq, Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by norm_num) (Nat.cast_nonneg _), mul_assoc]
  calc ‖(davieV α (m + 1) x).1 (m + 2)‖
      ≤ (d (m + 2) : ℝ) ^ (1 / α.1) *
          ((3 / 2 : ℝ) * Real.sqrt (((m + 1 : ℕ) : ℝ) + 5) / Real.sqrt (M (m + 1) : ℝ)) := hbound
    _ = (3 / 2 : ℝ) * (2 : ℝ) ^ (1 / α.1) * (3 : ℝ) ^ (1 / α.1) *
          Real.sqrt ((m + 1 : ℝ) + 5) *
          ((M (m + 1) : ℝ) ^ (1 / α.1) / Real.sqrt (M (m + 1) : ℝ)) := by
        rw [hd2]; push_cast; ring
    _ ≤ (3 / 2 : ℝ) * 2 * 3 * Real.sqrt ((m + 1 : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ (m + 1) := by
        have h1 := rpow_M_ratio_le α (m + 1)
        gcongr
    _ = 9 * Real.sqrt ((m + 1 : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ (m + 1) := by ring

private theorem two_pow_neg_one_sixth_le : (2 : ℝ) ^ (-1 / 6 : ℝ) ≤ 9 / 10 := by
  have h6 : (1 / 2 : ℝ) ≤ (9 / 10 : ℝ) ^ 6 := by norm_num
  have hr := Real.rpow_le_rpow (by norm_num) h6 (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rw [← Real.rpow_natCast (9 / 10 : ℝ) 6, ← Real.rpow_mul (by norm_num)] at hr
  norm_num at hr
  have heq : (2 : ℝ) ^ (-1 / 6 : ℝ) = (1 / 2 : ℝ) ^ (1 / 6 : ℝ) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  exact heq ▸ hr

private theorem nat_add_five_le (k : ℕ) : (k : ℝ) + 5 ≤ 20 * (19 / 18 : ℝ) ^ k := by
  have h18 : (k : ℝ) + 18 ≤ 20 * (19 / 18 : ℝ) ^ k := by
    induction k with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ']
        have hstep : (19 / 18 : ℝ) * ((n : ℝ) + 18) ≤ (19 / 18 : ℝ) * (20 * (19 / 18 : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        push_cast
        linarith
  linarith

theorem norm_davieV_le (α : DavieParam) (k : ℕ) (x : Fin (d k)) :
    ‖davieV α k x‖ ≤ 620 * (19 / 20 : ℝ) ^ k := by
  have hsqrt_le : ∀ n : ℕ, Real.sqrt ((n : ℝ) + 5) ≤ (n : ℝ) + 5 := fun n ↦ by
    calc Real.sqrt ((n : ℝ) + 5)
        ≤ Real.sqrt (((n : ℝ) + 5) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) + 5 := Real.sqrt_sq (by positivity)
  have hbase_le : 31 * Real.sqrt ((k : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ k ≤
      620 * (19 / 20 : ℝ) ^ k := by
    have h1 := hsqrt_le k
    have h2 := nat_add_five_le k
    have h3 : (2 ^ (-1 / 6 : ℝ)) ^ k ≤ (9 / 10 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) two_pow_neg_one_sixth_le k
    calc 31 * Real.sqrt ((k : ℝ) + 5) * (2 ^ (-1 / 6 : ℝ)) ^ k
        ≤ 31 * (20 * (19 / 18 : ℝ) ^ k) * (9 / 10 : ℝ) ^ k := by
          gcongr
          exact h1.trans h2
      _ = 620 * ((19 / 18 : ℝ) * (9 / 10 : ℝ)) ^ k := by
          rw [mul_pow]; ring
      _ = 620 * (19 / 20 : ℝ) ^ k := by
          congr 2; norm_num
  refine le_trans ?_ hbase_le
  cases k with
  | zero =>
      have hsupp : ∀ r ∉ ({0, 1} : Finset ℕ), (davieV α 0 x).1 r = 0 := fun r hr ↦ by
        have hr0 : r ≠ 0 := by intro h; subst h; simp at hr
        have hr1 : r ≠ 1 := by intro h; subst h; simp at hr
        ext y
        simp only [davieV, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, lp.coeFn_sub,
          lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, PiLp.zero_apply]
        rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply,
          piLp_finset_sum_apply]
        have h1 : ∀ a : Fin (M 0), ((davieG0 α a).1 r) y = 0 := fun a ↦ by
          rw [davieG0_coord_ne α a hr0]
          rfl
        have h2 : ∀ j : Fin (2 * M 0), ((davieGVec α 0 j).1 r) y = 0 := fun j ↦ by
          rw [davieGVec_coord_ne α 0 j hr0 hr1]
          rfl
        simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h1, h2, mul_zero,
          Finset.sum_const_zero, sub_zero]
      have hsum : ‖davieV α 0 x‖ ≤ ‖(davieV α 0 x).1 0‖ + ‖(davieV α 0 x).1 1‖ := by
        simpa [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1)] using
          lp_norm_le_sum_support {0, 1} (davieV α 0 x).1 hsupp
      have h0 := norm_davieV_block_self_le α 0 x
      have h1 := davieV_zero_coord_one_le α x
      simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at h0 ⊢
      linarith [Real.sqrt_nonneg 5]
  | succ m =>
      have hsupp : ∀ r ∉ ({m, m + 1, m + 2} : Finset ℕ), (davieV α (m + 1) x).1 r = 0 :=
        fun r hr ↦ by
          have hrm : r ≠ m := by intro h; subst h; simp at hr
          have hrm1 : r ≠ m + 1 := by intro h; subst h; simp at hr
          have hrm2 : r ≠ m + 2 := by intro h; subst h; simp at hr
          ext y
          simp only [davieV, Submodule.coe_sub, SetLike.val_smul, Submodule.coe_sum, lp.coeFn_sub,
            lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.zero_apply]
          rw [lp_finset_sum_apply, lp_finset_sum_apply, piLp_finset_sum_apply,
            piLp_finset_sum_apply]
          have h1 : ∀ a : Fin (M (m + 1)),
              ((davieGVec α m ((πIdx m).symm a)).1 r) y = 0 := fun a ↦ by
            rw [davieGVec_coord_ne α m ((πIdx m).symm a) hrm hrm1]
            rfl
          have h2 : ∀ j : Fin (2 * M (m + 1)), ((davieGVec α (m + 1) j).1 r) y = 0 := fun j ↦ by
            rw [davieGVec_coord_ne α (m + 1) j hrm1 hrm2]
            rfl
          simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, h1, h2, mul_zero,
            Finset.sum_const_zero, sub_zero]
      have hsum : ‖davieV α (m + 1) x‖ ≤
          ‖(davieV α (m + 1) x).1 m‖ +
            (‖(davieV α (m + 1) x).1 (m + 1)‖ + ‖(davieV α (m + 1) x).1 (m + 2)‖) := by
        have hs := lp_norm_le_sum_support {m, m + 1, m + 2} (davieV α (m + 1) x).1 hsupp
        rw [Finset.sum_insert (by simp), Finset.sum_pair (by omega : m + 1 ≠ m + 2)] at hs
        exact hs
      have hm := davieV_succ_coord_pred_le α m x
      have hm1 := norm_davieV_block_self_le α (m + 1) x
      have hm2 := davieV_succ_coord_succ_le α m x
      push_cast at hm1 ⊢
      linarith

theorem sigAvg_sub_tauAvg_abs_le (α : DavieParam) (k : ℕ) (T : davieZ α →L[ℝ] davieZ α) :
    |sigAvg α k T - tauAvg α k T| ≤ 620 * (19 / 20 : ℝ) ^ k * ‖T‖ := by
  rw [sigAvg_sub_tauAvg_eq]
  have hdk : (0 : ℝ) < d k := Nat.cast_pos.mpr (d_pos k)
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hdk.le)]
  have hterm : ∀ x : Fin (d k), |daviePhi α k x (T (davieV α k x))| ≤
      620 * (19 / 20 : ℝ) ^ k * ‖T‖ := fun x ↦ by
    calc |daviePhi α k x (T (davieV α k x))|
        = ‖daviePhi α k x (T (davieV α k x))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖daviePhi α k x‖ * ‖T (davieV α k x)‖ := (daviePhi α k x).le_opNorm _
      _ ≤ 1 * (‖T‖ * ‖davieV α k x‖) := mul_le_mul (norm_daviePhi_le α k x) (T.le_opNorm _)
          (norm_nonneg _) zero_le_one
      _ ≤ 620 * (19 / 20 : ℝ) ^ k * ‖T‖ := by
          have hv := norm_davieV_le α k x
          have hT : 0 ≤ ‖T‖ := norm_nonneg T
          nlinarith
  calc (d k : ℝ)⁻¹ * |∑ x : Fin (d k), daviePhi α k x (T (davieV α k x))|
      ≤ (d k : ℝ)⁻¹ * ∑ x : Fin (d k), |daviePhi α k x (T (davieV α k x))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hdk.le)
    _ ≤ (d k : ℝ)⁻¹ * ∑ _x : Fin (d k), (620 * (19 / 20 : ℝ) ^ k * ‖T‖) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hterm x) (inv_nonneg.mpr hdk.le)
    _ = 620 * (19 / 20 : ℝ) ^ k * ‖T‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hdk.ne']

theorem davieTrace_succ_sub_abs_le (α : DavieParam) (k : ℕ) (T : davieZ α →L[ℝ] davieZ α) :
    |davieTrace α k T - davieTrace α (k + 1) T| ≤ 620 * (19 / 20 : ℝ) ^ k * ‖T‖ := by
  rw [davieTrace_eq, davieTrace_eq, tauAvg_eq_sigAvg_succ]
  have hid : (1 / 3 : ℝ) * sigAvg α k T + (2 / 3 : ℝ) * sigAvg α (k + 1) T -
      ((1 / 3 : ℝ) * sigAvg α (k + 1) T + (2 / 3 : ℝ) * tauAvg α (k + 1) T) =
      (1 / 3 : ℝ) * (sigAvg α k T - tauAvg α k T) +
        (2 / 3 : ℝ) * (sigAvg α (k + 1) T - tauAvg α (k + 1) T) := by
    have h1 : (1 / 3 : ℝ) * sigAvg α k T + (2 / 3 : ℝ) * sigAvg α (k + 1) T -
        ((1 / 3 : ℝ) * sigAvg α (k + 1) T + (2 / 3 : ℝ) * tauAvg α (k + 1) T) =
        (1 / 3 : ℝ) * (sigAvg α k T - sigAvg α (k + 1) T) +
          (2 / 3 : ℝ) * (sigAvg α (k + 1) T - tauAvg α (k + 1) T) := by ring
    rw [h1, ← tauAvg_eq_sigAvg_succ]
  rw [hid]
  have h1 := sigAvg_sub_tauAvg_abs_le α k T
  have h2 := sigAvg_sub_tauAvg_abs_le α (k + 1) T
  have hpow : (19 / 20 : ℝ) ^ (k + 1) ≤ (19 / 20 : ℝ) ^ k := by
    rw [pow_succ]
    have hnn : 0 ≤ (19 / 20 : ℝ) ^ k := by positivity
    linarith
  calc |(1 / 3 : ℝ) * (sigAvg α k T - tauAvg α k T) +
          (2 / 3 : ℝ) * (sigAvg α (k + 1) T - tauAvg α (k + 1) T)|
      ≤ |(1 / 3 : ℝ) * (sigAvg α k T - tauAvg α k T)| +
          |(2 / 3 : ℝ) * (sigAvg α (k + 1) T - tauAvg α (k + 1) T)| := abs_add_le _ _
    _ = (1 / 3 : ℝ) * |sigAvg α k T - tauAvg α k T| +
          (2 / 3 : ℝ) * |sigAvg α (k + 1) T - tauAvg α (k + 1) T| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
    _ ≤ (1 / 3 : ℝ) * (620 * (19 / 20 : ℝ) ^ k * ‖T‖) +
          (2 / 3 : ℝ) * (620 * (19 / 20 : ℝ) ^ (k + 1) * ‖T‖) := by gcongr
    _ ≤ (1 / 3 : ℝ) * (620 * (19 / 20 : ℝ) ^ k * ‖T‖) +
          (2 / 3 : ℝ) * (620 * (19 / 20 : ℝ) ^ k * ‖T‖) := by
        have hT : 0 ≤ ‖T‖ := norm_nonneg T
        gcongr
    _ = 620 * (19 / 20 : ℝ) ^ k * ‖T‖ := by ring

private theorem davieTrace_le_diff (α : DavieParam) {a b : ℕ} (hab : a ≤ b)
    (T : davieZ α →L[ℝ] davieZ α) :
    |davieTrace α a T - davieTrace α b T| ≤ 12400 * (19 / 20 : ℝ) ^ a * ‖T‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hsum : ∑ i ∈ Finset.range m, (19 / 20 : ℝ) ^ (a + i) ≤ 20 * (19 / 20 : ℝ) ^ a := by
    have hsplit : ∀ i, (19 / 20 : ℝ) ^ (a + i) = (19 / 20 : ℝ) ^ a * (19 / 20 : ℝ) ^ i :=
      fun i ↦ pow_add _ _ _
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, ← Finset.mul_sum]
    have hgeom : ∑ i ∈ Finset.range m, (19 / 20 : ℝ) ^ i ≤ 20 := by
      have hmul : (1 - (19 / 20 : ℝ)) * ∑ i ∈ Finset.range m, (19 / 20 : ℝ) ^ i =
          1 - (19 / 20 : ℝ) ^ m := by
        simpa [mul_comm] using geom_sum_mul_neg (19 / 20 : ℝ) m
      have hpos : 0 ≤ (19 / 20 : ℝ) ^ m := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq (mul_comm _ _)
  have hdiff : ∀ d : ℕ, |davieTrace α a T - davieTrace α (a + d) T| ≤
      ∑ i ∈ Finset.range d, 620 * (19 / 20 : ℝ) ^ (a + i) * ‖T‖ := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
        rw [Finset.sum_range_succ]
        have htri : |davieTrace α a T - davieTrace α (a + (d + 1)) T| ≤
            |davieTrace α a T - davieTrace α (a + d) T| +
              |davieTrace α (a + d) T - davieTrace α (a + d + 1) T| := by
          rw [show davieTrace α (a + (d + 1)) T = davieTrace α (a + d + 1) T by ring_nf]
          exact abs_sub_le _ _ _
        have hstep := davieTrace_succ_sub_abs_le α (a + d) T
        linarith
  have hd := hdiff m
  have hrhs : ∑ i ∈ Finset.range m, 620 * (19 / 20 : ℝ) ^ (a + i) * ‖T‖ =
      (620 * ‖T‖) * ∑ i ∈ Finset.range m, (19 / 20 : ℝ) ^ (a + i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hrhs] at hd
  calc |davieTrace α a T - davieTrace α (a + m) T|
      ≤ (620 * ‖T‖) * (20 * (19 / 20 : ℝ) ^ a) :=
        le_trans hd (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = 12400 * (19 / 20 : ℝ) ^ a * ‖T‖ := by ring

/-- Tail sequence for uniform Cauchy trace stability. -/
noncomputable def davieTail (n : ℕ) : ℝ := 12400 * (19 / 20 : ℝ) ^ n

@[simp]
theorem davieTail_zero : davieTail 0 = 12400 := by
  unfold davieTail
  norm_num

theorem tendsto_davieTail : Tendsto davieTail atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (19 / 20 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold davieTail
  simpa using hpow.const_mul 12400

theorem davie_hCauchy (α : DavieParam) (k k' : ℕ) (T : davieZ α →L[ℝ] davieZ α) :
    |(∑ x : Fin (d k), daviePhi α k x (T (davieU α k x))) / (d k : ℝ) -
      (∑ x : Fin (d k'), daviePhi α k' x (T (davieU α k' x))) / (d k' : ℝ)| ≤
      davieTail (min k k') * ‖T‖ := by
  change |davieTrace α k T - davieTrace α k' T| ≤ davieTail (min k k') * ‖T‖
  rcases le_total k k' with hle | hle
  · rw [min_eq_left hle]
    exact davieTrace_le_diff α hle T
  · rw [min_eq_right hle, abs_sub_comm]
    exact davieTrace_le_diff α hle T

end JohnsonSzankowski

end NormedSpace
