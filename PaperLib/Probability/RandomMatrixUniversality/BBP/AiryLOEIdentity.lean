module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryLOEHankel
public import PaperLib.Probability.RandomMatrixUniversality.BBP.AiryFredholm
public import PaperLib.Probability.RandomMatrixUniversality.BBP.LaguerreLOEDet

import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Airy LOE (`β = 1`) Fredholm Determinant Identity (under standard Lean axioms)

This module establishes the exact continuum Airy Hankel identity connecting the soft-edge limit of
the finite-`N` Laguerre LOE Fredholm determinant decomposition to `(tracyWidomGOECdf s) ^ 2`:

`(-(1/2) * ∫_s^∞ Ai) * bbpFredDet airyLOEQKernel s + bbpFredDet (airyLOEPKernel s) s =
  (tracyWidomGOECdf s) ^ 2`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped Matrix Topology

namespace ProbabilityTheory

/-! ### Continuum Airy LOE kernels -/

/-- Primary soft-edge Airy LOE kernel:
`airyLOEQKernel u v = (airyKernel u v).re + (1/2) * Ai(u) * (1 - ∫_v^∞ Ai)`. -/
def airyLOEQKernel (u v : ℝ) : ℝ :=
  (airyKernel u v).re + (1 / 2 : ℝ) * Real.airyAi u * (1 - ∫ w in Set.Ioi v, Real.airyAi w ∂volume)

/-- Definitional expansion of `ProbabilityTheory.airyLOEQKernel`. -/
theorem airyLOEQKernel_def (u v : ℝ) :
    airyLOEQKernel u v =
      (airyKernel u v).re +
        (1 / 2 : ℝ) * Real.airyAi u * (1 - ∫ w in Set.Ioi v, Real.airyAi w ∂volume) := (rfl)

/-- Rank-one-shifted soft-edge Airy LOE kernel:
`airyLOEPKernel s u v = airyLOEQKernel u v +
  (1/2) * (airyLOEQKernel u s - (1/2) * Ai(u)) * (∫_v^∞ Ai)`. -/
def airyLOEPKernel (s u v : ℝ) : ℝ :=
  airyLOEQKernel u v +
    (1 / 2 : ℝ) * (airyLOEQKernel u s - (1 / 2 : ℝ) * Real.airyAi u) *
      (∫ w in Set.Ioi v, Real.airyAi w ∂volume)

/-- Definitional expansion of `ProbabilityTheory.airyLOEPKernel`. -/
theorem airyLOEPKernel_def (s u v : ℝ) :
    airyLOEPKernel s u v =
      airyLOEQKernel u v +
        (1 / 2 : ℝ) * (airyLOEQKernel u s - (1 / 2 : ℝ) * Real.airyAi u) *
          (∫ w in Set.Ioi v, Real.airyAi w ∂volume) := (rfl)

/-! ### Discrete Hankel families parameterized by `z` -/

private def bDisc (s z : ℝ) (N m : ℕ) : ℝ :=
  if m < N - 1 then z * meshH N * Real.airyAi ((m : ℝ) * meshH N + s) else 0

private def BDisc (s z : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ bDisc s z N (i.val + j.val)

private def BpDisc (s z : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ bDisc s z N (i.val + j.val + 1)

private def RDisc (s z : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i _ ↦ bDisc s z N i.val

private def MQDisc (s z : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  BDisc s z N - BpDisc s z N + BpDisc s z N * BDisc s z N +
    (1 / 2 : ℝ) • (RDisc s z N * (1 - BDisc s z N))

private def uDisc (s z : ℝ) (N : ℕ) : Fin N → ℝ :=
  (BpDisc s z N).mulVec (fun i ↦ bDisc s z N i.val) -
    ((1 / 2 : ℝ) * ∑ i : Fin N, bDisc s z N i.val) • (fun i ↦ bDisc s z N i.val)

private def vDisc (s z : ℝ) (N : ℕ) : Fin N → ℝ :=
  (BDisc s z N).mulVec (fun _ ↦ 1)

private def MPDisc (s z : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  MQDisc s z N + (1 / 2 : ℝ) • Matrix.vecMulVec (uDisc s z N) (vDisc s z N)

private lemma abs_bDisc_le (s z : ℝ) (N m : ℕ) :
    let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
    |bDisc s z N m| ≤ |z| * meshH N * (C1 * Real.exp (-((m : ℝ) * meshH N + s))) := by
  intro C1
  have hC1 : 0 ≤ C1 := by positivity
  have hhN : 0 ≤ meshH N := (meshH_pos N).le
  dsimp only [bDisc]
  split_ifs
  · rw [abs_mul, abs_mul, abs_of_pos (meshH_pos N)]
    have h1 := bbp_abs_Ai_le_exp zero_lt_one ((m : ℝ) * meshH N + s)
    rw [neg_one_mul] at h1
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · rw [abs_zero]; positivity

private lemma sum_abs_bDisc_le (s z : ℝ) (N k : ℕ) :
    let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
    ∑ j : Fin N, |bDisc s z N (k + j.val)| ≤ |z| * C1 * Real.exp (1 - s) := by
  intro C1
  have hC1 : 0 ≤ C1 := by positivity
  have hhN : 0 ≤ meshH N := (meshH_pos N).le
  calc ∑ j : Fin N, |bDisc s z N (k + j.val)|
      ≤ ∑ j : Fin N, |z| * meshH N * (C1 * Real.exp (-(((k + j.val : ℕ) : ℝ) * meshH N + s))) :=
        Finset.sum_le_sum fun j _ ↦ abs_bDisc_le s z N (k + j.val)
    _ ≤ ∑ j : Fin N,
          |z| * C1 * Real.exp (-s) * (meshH N * Real.exp (-((j.val : ℝ) * meshH N))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hle : -(((k + j.val : ℕ) : ℝ) * meshH N + s) ≤ -s + -((j.val : ℝ) * meshH N) := by
          push_cast; nlinarith [meshH_pos N]
        calc |z| * meshH N * (C1 * Real.exp (-(((k + j.val : ℕ) : ℝ) * meshH N + s)))
            ≤ |z| * meshH N * (C1 * Real.exp (-s + -((j.val : ℝ) * meshH N))) := by gcongr
          _ = _ := by rw [Real.exp_add]; ring
    _ = |z| * C1 * Real.exp (-s) * ∑ j : Fin N, meshH N * Real.exp (-((j.val : ℝ) * meshH N)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ |z| * C1 * Real.exp (-s) * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (geom_sum_exp_step_le (meshH_pos N) (meshH_le_one N))
          (by positivity)
    _ = |z| * C1 * Real.exp (1 - s) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma MQDisc_row_bound (s z : ℝ) (N : ℕ)
    {x y : ℝ} (hx' : 0 < x ∧ x ≤ (N : ℝ) * meshH N ∧ cellIdx N (meshH N) x < N)
    (hy' : 0 < y ∧ y ≤ (N : ℝ) * meshH N ∧ cellIdx N (meshH N) y < N) :
    let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
    |(meshH N)⁻¹ * MQDisc s z N ⟨cellIdx N (meshH N) x, hx'.2.2⟩
        ⟨cellIdx N (meshH N) y, hy'.2.2⟩| ≤
      (2 * |z| * C1 * Real.exp (2 - s) + |z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s) +
        (1 / 2 : ℝ) * |z| * C1 * Real.exp (2 - s) * (1 + |z| * C1 * Real.exp (1 - s))) *
        Real.exp (-1 * x) := by
  intro C1
  have hC1 : 0 ≤ C1 := by positivity
  have hhN : 0 < meshH N := meshH_pos N
  set ix := cellIdx N (meshH N) x
  set iy := cellIdx N (meshH N) y
  have hmx := (mem_Ioc_of_pos_le (N := N) hhN hx'.1 hx'.2.1).2
  have hix_lo : x - 1 ≤ (ix : ℝ) * meshH N := by linarith [hmx.2, meshH_le_one N]
  have hbi_le (m : ℕ) (hm : ix ≤ m) :
      (meshH N)⁻¹ * |bDisc s z N m| ≤ |z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x) := by
    calc (meshH N)⁻¹ * |bDisc s z N m|
        ≤ (meshH N)⁻¹ * (|z| * meshH N * (C1 * Real.exp (-((m : ℝ) * meshH N + s)))) :=
          mul_le_mul_of_nonneg_left (abs_bDisc_le s z N m) (by positivity)
      _ = |z| * C1 * Real.exp (-((m : ℝ) * meshH N + s)) := by field_simp [hhN.ne']
      _ ≤ |z| * C1 * Real.exp ((2 - s) + -1 * x) := by
          gcongr
          have hm' : (ix : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
          nlinarith [hhN]
      _ = _ := by rw [Real.exp_add]; ring
  have h1 : |(meshH N)⁻¹ * BDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| ≤
      |z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hhN)]
    exact hbi_le (ix + iy) (Nat.le_add_right _ _)
  have h2 : |(meshH N)⁻¹ * BpDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| ≤
      |z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hhN)]
    exact hbi_le (ix + iy + 1) (by omega)
  have h3 : |(meshH N)⁻¹ * (BpDisc s z N * BDisc s z N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| ≤
      |z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s) * Real.exp (-1 * x) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hhN), Matrix.mul_apply]
    have habs : |∑ k : Fin N, bDisc s z N (ix + k.val + 1) * bDisc s z N (k.val + iy)| ≤
        ∑ k : Fin N, |bDisc s z N (ix + k.val + 1)| * |bDisc s z N (k.val + iy)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    calc (meshH N)⁻¹ * |∑ k : Fin N, bDisc s z N (ix + k.val + 1) * bDisc s z N (k.val + iy)|
        ≤ (meshH N)⁻¹ * ∑ k : Fin N, |bDisc s z N (ix + k.val + 1)| * |bDisc s z N (k.val + iy)| :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = ∑ k : Fin N,
            ((meshH N)⁻¹ * |bDisc s z N (ix + k.val + 1)|) * |bDisc s z N (iy + k.val)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [show k.val + iy = iy + k.val by omega]; ring
      _ ≤ ∑ k : Fin N,
            (|z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x)) * |bDisc s z N (iy + k.val)| :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_right (hbi_le (ix + k.val + 1) (by omega)) (abs_nonneg _)
      _ = (|z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x)) *
            ∑ k : Fin N, |bDisc s z N (iy + k.val)| := (Finset.mul_sum _ _ _).symm
      _ ≤ (|z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x)) * (|z| * C1 * Real.exp (1 - s)) :=
          mul_le_mul_of_nonneg_left (sum_abs_bDisc_le s z N iy) (by positivity)
      _ = _ := by
          rw [show Real.exp (3 - 2 * s) = Real.exp (2 - s) * Real.exp (1 - s) by
            rw [← Real.exp_add]; congr 1; ring]; ring
  have h4 : |(meshH N)⁻¹ * (((1 / 2 : ℝ) • (RDisc s z N * (1 - BDisc s z N)))
        ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩)| ≤
      (1 / 2 : ℝ) * |z| * C1 * Real.exp (2 - s) * (1 + |z| * C1 * Real.exp (1 - s)) *
        Real.exp (-1 * x) := by
    have hentry : (RDisc s z N * (1 - BDisc s z N)) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ =
        bDisc s z N ix * (1 - ∑ k : Fin N, bDisc s z N (iy + k.val)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply]
      simp only [RDisc, BDisc, Matrix.of_apply, ← Finset.mul_sum]
      have hcomm : ∑ k : Fin N, bDisc s z N (k.val + iy) = ∑ k : Fin N, bDisc s z N (iy + k.val) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
      rw [hcomm]; ring
    rw [Matrix.smul_apply, smul_eq_mul, hentry, abs_mul, abs_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (meshH_pos N)), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsub1 : |1 - ∑ k : Fin N, bDisc s z N (iy + k.val)| ≤ 1 + |z| * C1 * Real.exp (1 - s) := by
      calc |1 - ∑ k : Fin N, bDisc s z N (iy + k.val)|
          ≤ |1| + |∑ k : Fin N, bDisc s z N (iy + k.val)| := abs_sub _ _
        _ ≤ 1 + ∑ k : Fin N, |bDisc s z N (iy + k.val)| := by
            rw [abs_one]; exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ 1 + |z| * C1 * Real.exp (1 - s) := add_le_add le_rfl (sum_abs_bDisc_le s z N iy)
    calc (meshH N)⁻¹ * ((1 / 2 : ℝ) * (|bDisc s z N ix| *
            |1 - ∑ k : Fin N, bDisc s z N (iy + k.val)|))
        = (1 / 2 : ℝ) * ((meshH N)⁻¹ * |bDisc s z N ix|) *
            |1 - ∑ k : Fin N, bDisc s z N (iy + k.val)| := by ring
      _ ≤ (1 / 2 : ℝ) * (|z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x)) *
            (1 + |z| * C1 * Real.exp (1 - s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hbi_le ix le_rfl) (by norm_num)) hsub1
            (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hM_split :
      (meshH N)⁻¹ * MQDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ =
        (meshH N)⁻¹ * BDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ -
        (meshH N)⁻¹ * BpDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
        (meshH N)⁻¹ * (BpDisc s z N * BDisc s z N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
        (meshH N)⁻¹ * (((1 / 2 : ℝ) • (RDisc s z N * (1 - BDisc s z N)))
          ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩) := by
    dsimp only [MQDisc]; simp only [Matrix.add_apply, Matrix.sub_apply]; ring
  rw [hM_split]
  calc |(meshH N)⁻¹ * BDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ -
          (meshH N)⁻¹ * BpDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
          (meshH N)⁻¹ * (BpDisc s z N * BDisc s z N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
          (meshH N)⁻¹ * (((1 / 2 : ℝ) • (RDisc s z N * (1 - BDisc s z N)))
            ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩)|
      ≤ |(meshH N)⁻¹ * BDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ -
          (meshH N)⁻¹ * BpDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
          (meshH N)⁻¹ * (BpDisc s z N * BDisc s z N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| +
        |(meshH N)⁻¹ * (((1 / 2 : ℝ) • (RDisc s z N * (1 - BDisc s z N)))
          ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩)| := abs_add_le _ _
    _ ≤ (|(meshH N)⁻¹ * BDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ -
            (meshH N)⁻¹ * BpDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| +
          |(meshH N)⁻¹ * (BpDisc s z N * BDisc s z N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩|) +
        |(meshH N)⁻¹ * (((1 / 2 : ℝ) • (RDisc s z N * (1 - BDisc s z N)))
          ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|(meshH N)⁻¹ * BDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| +
            |(meshH N)⁻¹ * BpDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩|) +
          |(meshH N)⁻¹ * (BpDisc s z N * BDisc s z N) ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩|) +
        |(meshH N)⁻¹ * (((1 / 2 : ℝ) • (RDisc s z N * (1 - BDisc s z N)))
          ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩)| :=
        add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl
    _ ≤ _ := by linarith

private lemma tendsto_stepKernel_MQDisc (s z : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun N : ℕ ↦ stepKernel (MQDisc s z N) (meshH N) x y) atTop
      (nhds (z * ((1 / 2 : ℝ) * Real.airyAi (x + s)) +
        z ^ 2 * ((airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re -
          (1 / 2 : ℝ) * Real.airyAi (x + s) *
            ∫ w in Set.Ioi (y + s), Real.airyAi w ∂volume))) := by
  let tB : ℕ → ℝ := fun N ↦
    (meshH N)⁻¹ * (bDisc s z N (cellIdx N (meshH N) x + cellIdx N (meshH N) y) -
      bDisc s z N (cellIdx N (meshH N) x + cellIdx N (meshH N) y + 1))
  have htB_lim : Tendsto tB atTop (nhds 0) := by
    have hev : ∀ᶠ N : ℕ in atTop,
        tB N = z * (Real.airyAi ((cellIdx N (meshH N) x : ℝ) * meshH N +
            (cellIdx N (meshH N) y : ℝ) * meshH N + s) -
          Real.airyAi ((cellIdx N (meshH N) x : ℝ) * meshH N +
            (cellIdx N (meshH N) y : ℝ) * meshH N + meshH N + s)) := by
      filter_upwards [eventually_ge_atTop 2,
        tendsto_nat_mul_meshH.eventually (eventually_ge_atTop (x + y + 4))] with N hN hNh
      obtain ⟨_, hmx⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hx (by linarith)
      obtain ⟨_, hmy⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hy (by linarith)
      have hlt2 : cellIdx N (meshH N) x + cellIdx N (meshH N) y + 1 < N - 1 := by
        have h1 : ((cellIdx N (meshH N) x + cellIdx N (meshH N) y + 1 : ℕ) : ℝ) * meshH N <
            ((N - 1 : ℕ) : ℝ) * meshH N := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          push_cast; linarith [hmx.1, hmy.1, meshH_le_one N]
        exact_mod_cast lt_of_mul_lt_mul_right h1 (meshH_pos N).le
      have hlt1 : cellIdx N (meshH N) x + cellIdx N (meshH N) y < N - 1 := by omega
      dsimp only [tB, bDisc]
      simp only [hlt1, hlt2, ↓reduceIte]
      field_simp [(meshH_pos N).ne']
      congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have h0 : Tendsto (fun N ↦ z * (Real.airyAi ((cellIdx N (meshH N) x : ℝ) * meshH N +
          (cellIdx N (meshH N) y : ℝ) * meshH N + s) -
        Real.airyAi ((cellIdx N (meshH N) x : ℝ) * meshH N +
          (cellIdx N (meshH N) y : ℝ) * meshH N + meshH N + s))) atTop (nhds 0) := by
      have h1 := Real.continuous_airyAi.continuousAt.tendsto.comp
        (((tendsto_cellIdx_meshH x hx).add (tendsto_cellIdx_meshH y hy)).add
          (tendsto_const_nhds (x := s)))
      have h2 := Real.continuous_airyAi.continuousAt.tendsto.comp
        ((((tendsto_cellIdx_meshH x hx).add (tendsto_cellIdx_meshH y hy)).add tendsto_meshH).add
          (tendsto_const_nhds (x := s)))
      have hsub : Tendsto (fun N ↦ z * (Real.airyAi ((cellIdx N (meshH N) x : ℝ) * meshH N +
            (cellIdx N (meshH N) y : ℝ) * meshH N + s) -
          Real.airyAi ((cellIdx N (meshH N) x : ℝ) * meshH N +
            (cellIdx N (meshH N) y : ℝ) * meshH N + meshH N + s)))
          atTop (nhds (z * (Real.airyAi (x + y + s) - Real.airyAi (x + y + 0 + s)))) :=
        (h1.sub h2).const_mul z
      simpa using hsub
    exact h0.congr' (hev.mono fun _ h ↦ h.symm)
  have hBpB_lim :
      Tendsto (fun N : ℕ ↦ (meshH N)⁻¹ * ∑ k : Fin N,
          bDisc s z N (cellIdx N (meshH N) x + k.val + 1) *
            bDisc s z N (k.val + cellIdx N (meshH N) y))
        atTop (nhds (z ^ 2 * (airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re)) := by
    have hk1 : Tendsto (fun N ↦ (((cellIdx N (meshH N) x + 1 : ℕ) : ℝ) * meshH N))
        atTop (nhds x) := by
      have h := (tendsto_cellIdx_meshH x hx).add tendsto_meshH
      rw [add_zero] at h; exact h.congr fun N ↦ by push_cast; ring
    have hprod := (tendsto_sum_airyAi_prod_meshH s (fun N ↦ cellIdx N (meshH N) x + 1)
      (fun N ↦ cellIdx N (meshH N) y) hk1 (tendsto_cellIdx_meshH y hy)).const_mul (z ^ 2)
    refine hprod.congr fun N ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [bDisc]
    rw [show cellIdx N (meshH N) x + 1 + k.val = cellIdx N (meshH N) x + k.val + 1 by omega,
      show cellIdx N (meshH N) y + k.val = k.val + cellIdx N (meshH N) y by omega]
    by_cases ha : cellIdx N (meshH N) x + k.val + 1 < N - 1 <;>
      by_cases hb : k.val + cellIdx N (meshH N) y < N - 1 <;>
      simp [ha, hb]
    have hne : meshH N ≠ 0 := (meshH_pos N).ne'
    field_simp [hne]
  have hR1B_lim :
      Tendsto (fun N : ℕ ↦ (meshH N)⁻¹ * ((1 / 2 : ℝ) * bDisc s z N (cellIdx N (meshH N) x) *
          (1 - ∑ k : Fin N, bDisc s z N (cellIdx N (meshH N) y + k.val))))
        atTop (nhds ((z / 2) * Real.airyAi (x + s) *
          (1 - z * ∫ w in Set.Ioi (y + s), Real.airyAi w ∂volume))) := by
    have hr_lim : Tendsto (fun N ↦ (meshH N)⁻¹ * bDisc s z N (cellIdx N (meshH N) x)) atTop
        (nhds (z * Real.airyAi (x + s))) := by
      have hlim := (Real.continuous_airyAi.continuousAt.tendsto.comp
        ((tendsto_cellIdx_meshH x hx).add (tendsto_const_nhds (x := s)))).const_mul z
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop 2,
        tendsto_nat_mul_meshH.eventually (eventually_ge_atTop (x + 3))] with N hN hNh
      obtain ⟨_, hmx⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hx (by linarith)
      have hlt : cellIdx N (meshH N) x < N - 1 := by
        have h1 : (cellIdx N (meshH N) x : ℝ) * meshH N < ((N - 1 : ℕ) : ℝ) * meshH N := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; linarith [hmx.1, meshH_le_one N]
        exact_mod_cast lt_of_mul_lt_mul_right h1 (meshH_pos N).le
      dsimp only [bDisc]; simp only [hlt, ↓reduceIte]; field_simp [(meshH_pos N).ne']
      dsimp only [Function.comp_def]; congr 2; ring
    have htail_lim : Tendsto (fun N ↦ ∑ k : Fin N, bDisc s z N (cellIdx N (meshH N) y + k.val))
        atTop (nhds (z * ∫ w in Set.Ioi (y + s), Real.airyAi w ∂volume)) := by
      have h0 := (tendsto_sum_airyAi_meshH s (fun N ↦ cellIdx N (meshH N) y)
        (tendsto_cellIdx_meshH y hy)).const_mul z
      refine h0.congr fun N ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [bDisc]; split_ifs <;> ring
    have hcomb := (hr_lim.const_mul (1 / 2 : ℝ)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub htail_lim)
    refine (hcomb.congr fun N ↦ by ring).trans (by ring_nf; rfl)
  have hcomb := (htB_lim.add hBpB_lim).add hR1B_lim
  refine (hcomb.congr' ?_).trans (by ring_nf; rfl)
  filter_upwards [tendsto_nat_mul_meshH.eventually (eventually_ge_atTop (max x y + 1))] with N hNh
  have hxN : x ≤ (N : ℝ) * meshH N := le_trans (le_max_left x y) (by linarith)
  have hyN : y ≤ (N : ℝ) * meshH N := le_trans (le_max_right x y) (by linarith)
  obtain ⟨hix, _⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hx hxN
  obtain ⟨hiy, _⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hy hyN
  have hcx : 0 < x ∧ x ≤ (N : ℝ) * meshH N ∧ cellIdx N (meshH N) x < N := ⟨hx, hxN, hix⟩
  have hcy : 0 < y ∧ y ≤ (N : ℝ) * meshH N ∧ cellIdx N (meshH N) y < N := ⟨hy, hyN, hiy⟩
  rw [stepKernel_def, dite_eq_left_of_eq_true (eq_true hcx),
    dite_eq_left_of_eq_true (eq_true hcy)]
  dsimp only [MQDisc, tB]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.one_apply, BDisc, BpDisc, RDisc, Matrix.of_apply, smul_eq_mul]
  have hR1B : ∑ k : Fin N, bDisc s z N (cellIdx N (meshH N) x) *
        ((if k = ⟨cellIdx N (meshH N) y, hiy⟩ then (1 : ℝ) else 0) -
          bDisc s z N (k.val + cellIdx N (meshH N) y)) =
      bDisc s z N (cellIdx N (meshH N) x) *
        (1 - ∑ k : Fin N, bDisc s z N (cellIdx N (meshH N) y + k.val)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm]
  rw [hR1B]; ring

private lemma tendsto_fredholmDet_BDisc (s z : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 - BDisc s z N).det) atTop
      (nhds (bbpFredDet (fun u v ↦ z * Real.airyAi (u + v + s)) 0)) := by
  let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
  have hC1 : 0 ≤ C1 := by positivity
  let A₁ : ℝ := |z| * C1 * Real.exp (2 - s)
  have hstep : Tendsto (fun N : ℕ ↦ bbpFredDet (stepKernel (BDisc s z N) (meshH N)) 0) atTop
      (nhds (bbpFredDet (fun u v ↦ z * Real.airyAi (u + v + s)) 0)) := by
    refine tendsto_fredholmDet_of_row_exp_bound (l := atTop) (s := 0) (c := 1) (A := A₁)
      zero_lt_one (by positivity) (fun N ↦ measurable_stepKernel (BDisc s z N) (meshH_pos N)) ?_ ?_
    · refine Eventually.of_forall fun N x _ y _ ↦ ?_
      have hhN : 0 < meshH N := meshH_pos N
      rw [stepKernel_def]
      split_ifs with hx' hy'
      · simp only [BDisc, Matrix.of_apply]
        rw [abs_mul, abs_of_pos (inv_pos.mpr hhN)]
        have hmx := (mem_Ioc_of_pos_le (N := N) hhN hx'.1 hx'.2.1).2
        have hix_lo : x - 1 ≤ (cellIdx N (meshH N) x : ℝ) * meshH N := by
          linarith [hmx.2, meshH_le_one N]
        calc (meshH N)⁻¹ * |bDisc s z N (cellIdx N (meshH N) x + cellIdx N (meshH N) y)|
            ≤ (meshH N)⁻¹ * (|z| * meshH N * (C1 * Real.exp
                (-(((cellIdx N (meshH N) x + cellIdx N (meshH N) y : ℕ) : ℝ) * meshH N + s)))) :=
              mul_le_mul_of_nonneg_left (abs_bDisc_le s z N _) (by positivity)
          _ = |z| * C1 * Real.exp
                (-(((cellIdx N (meshH N) x + cellIdx N (meshH N) y : ℕ) : ℝ) * meshH N + s)) := by
              field_simp [hhN.ne']
          _ ≤ |z| * C1 * Real.exp ((2 - s) + -1 * x) := by
              gcongr; push_cast
              linarith [mul_nonneg (Nat.cast_nonneg (cellIdx N (meshH N) y)) hhN.le]
          _ = A₁ * Real.exp (-1 * x) := by rw [Real.exp_add]; dsimp only [A₁]; ring
      · simp only [abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · intro x hx y hy
      have hev : ∀ᶠ N : ℕ in atTop,
          stepKernel (BDisc s z N) (meshH N) x y =
            z * Real.airyAi ((cellIdx N (meshH N) x : ℝ) * meshH N +
              (cellIdx N (meshH N) y : ℝ) * meshH N + s) := by
        filter_upwards [eventually_ge_atTop 2,
          tendsto_nat_mul_meshH.eventually (eventually_ge_atTop (x + y + 3))] with N hN hNh
        obtain ⟨hix, hmx⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hx (by linarith)
        obtain ⟨hiy, hmy⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hy (by linarith)
        have hsum_lt : cellIdx N (meshH N) x + cellIdx N (meshH N) y < N - 1 := by
          have h1 : ((cellIdx N (meshH N) x + cellIdx N (meshH N) y : ℕ) : ℝ) * meshH N <
              ((N - 1 : ℕ) : ℝ) * meshH N := by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            push_cast; linarith [hmx.1, hmy.1, meshH_le_one N]
          exact_mod_cast lt_of_mul_lt_mul_right h1 (meshH_pos N).le
        have hcx : 0 < x ∧ x ≤ (N : ℝ) * meshH N ∧ cellIdx N (meshH N) x < N :=
          ⟨hx, by linarith, hix⟩
        have hcy : 0 < y ∧ y ≤ (N : ℝ) * meshH N ∧ cellIdx N (meshH N) y < N :=
          ⟨hy, by linarith, hiy⟩
        simp only [stepKernel_def, dite_eq_left_of_eq_true (eq_true hcx),
          dite_eq_left_of_eq_true (eq_true hcy), BDisc, Matrix.of_apply, bDisc,
          ite_eq_left_iff.mpr fun hc ↦ (hc hsum_lt).elim]
        field_simp [(meshH_pos N).ne']
        congr 2; push_cast; ring
      refine ((Real.continuous_airyAi.continuousAt.tendsto.comp
        (((tendsto_cellIdx_meshH x hx).add (tendsto_cellIdx_meshH y hy)).add
          tendsto_const_nhds)).const_mul z).congr' (hev.mono fun _ h ↦ h.symm)
  exact hstep.congr fun N ↦ fredholmDet_stepKernel_eq_det_one_sub (BDisc s z N) (meshH_pos N)

private lemma tendsto_fredholmDet_MQDisc (s z : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 - MQDisc s z N).det) atTop
      (nhds (bbpFredDet (fun u v ↦ z * ((1 / 2 : ℝ) * Real.airyAi u) +
        z ^ 2 * ((airyKernel u v).re -
          (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi v, Real.airyAi w ∂volume)) s)) := by
  let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
  let AQ : ℝ := 2 * |z| * C1 * Real.exp (2 - s) + |z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s) +
    (1 / 2 : ℝ) * |z| * C1 * Real.exp (2 - s) * (1 + |z| * C1 * Real.exp (1 - s))
  have hstep : Tendsto (fun N : ℕ ↦ bbpFredDet (stepKernel (MQDisc s z N) (meshH N)) 0) atTop
      (nhds (bbpFredDet (fun u v ↦ z * ((1 / 2 : ℝ) * Real.airyAi u) +
        z ^ 2 * ((airyKernel u v).re -
          (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi v, Real.airyAi w ∂volume)) s)) := by
    rw [fredholmDet_shift]
    refine tendsto_fredholmDet_of_row_exp_bound (l := atTop) (s := 0) (c := 1) (A := AQ)
      zero_lt_one (by positivity) (fun N ↦ measurable_stepKernel (MQDisc s z N) (meshH_pos N)) ?_ ?_
    · refine Eventually.of_forall fun N x _ y _ ↦ ?_
      rw [stepKernel_def]
      split_ifs with hx' hy'
      · exact MQDisc_row_bound s z N hx' hy'
      · simp only [abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · intro x hx y hy
      exact tendsto_stepKernel_MQDisc s z hx hy
  exact hstep.congr fun N ↦ fredholmDet_stepKernel_eq_det_one_sub (MQDisc s z N) (meshH_pos N)

private lemma tendsto_fredholmDet_MPDisc (s z : ℝ) :
    Tendsto (fun N : ℕ ↦ (1 - MPDisc s z N).det) atTop
      (nhds (bbpFredDet (fun u v ↦ z * ((1 / 2 : ℝ) * Real.airyAi u) +
        z ^ 2 * ((airyKernel u v).re -
          (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi v, Real.airyAi w ∂volume) +
        z ^ 3 * ((1 / 2 : ℝ) * ((airyKernel u s).re -
          (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
          ∫ w in Set.Ioi v, Real.airyAi w ∂volume)) s)) := by
  let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
  have hC1 : 0 ≤ C1 := by positivity
  let AQ : ℝ := 2 * |z| * C1 * Real.exp (2 - s) + |z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s) +
    (1 / 2 : ℝ) * |z| * C1 * Real.exp (2 - s) * (1 + |z| * C1 * Real.exp (1 - s))
  let AP : ℝ := AQ + (1 / 2 : ℝ) * (|z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s) +
    (1 / 2 : ℝ) * |z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s)) * (|z| * C1 * Real.exp (1 - s))
  have hsum_r_lim : Tendsto (fun N : ℕ ↦ ∑ i : Fin N, bDisc s z N i.val) atTop
      (nhds (z * ∫ w in Set.Ioi s, Real.airyAi w ∂volume)) := by
    have h0 := (tendsto_sum_airyAi_meshH s (fun _ ↦ 0) (v := 0) (by simp)).const_mul z
    rw [zero_add] at h0
    refine h0.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [bDisc]; rw [zero_add]; split_ifs <;> ring
  have hstep : Tendsto (fun N : ℕ ↦ bbpFredDet (stepKernel (MPDisc s z N) (meshH N)) 0) atTop
      (nhds (bbpFredDet (fun u v ↦ z * ((1 / 2 : ℝ) * Real.airyAi u) +
        z ^ 2 * ((airyKernel u v).re -
          (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi v, Real.airyAi w ∂volume) +
        z ^ 3 * ((1 / 2 : ℝ) * ((airyKernel u s).re -
          (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
          ∫ w in Set.Ioi v, Real.airyAi w ∂volume)) s)) := by
    rw [fredholmDet_shift]
    refine tendsto_fredholmDet_of_row_exp_bound (l := atTop) (s := 0) (c := 1) (A := AP)
      zero_lt_one (by positivity) (fun N ↦ measurable_stepKernel (MPDisc s z N) (meshH_pos N)) ?_ ?_
    · refine Eventually.of_forall fun N x _ y _ ↦ ?_
      have hhN : 0 < meshH N := meshH_pos N
      rw [stepKernel_def]
      split_ifs with hx' hy'
      · set ix := cellIdx N (meshH N) x
        set iy := cellIdx N (meshH N) y
        have hmx := (mem_Ioc_of_pos_le (N := N) hhN hx'.1 hx'.2.1).2
        have hix_lo : x - 1 ≤ (ix : ℝ) * meshH N := by linarith [hmx.2, meshH_le_one N]
        have hbi_le (m : ℕ) (hm : ix ≤ m) :
            (meshH N)⁻¹ * |bDisc s z N m| ≤ |z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x) := by
          calc (meshH N)⁻¹ * |bDisc s z N m|
              ≤ (meshH N)⁻¹ * (|z| * meshH N * (C1 * Real.exp (-((m : ℝ) * meshH N + s)))) :=
                mul_le_mul_of_nonneg_left (abs_bDisc_le s z N m) (by positivity)
            _ = |z| * C1 * Real.exp (-((m : ℝ) * meshH N + s)) := by field_simp [hhN.ne']
            _ ≤ |z| * C1 * Real.exp ((2 - s) + -1 * x) := by
                gcongr
                have hm' : (ix : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                nlinarith [hhN]
            _ = _ := by rw [Real.exp_add]; ring
        have hQ := MQDisc_row_bound s z N hx' hy'
        have hv_bd : |vDisc s z N ⟨iy, hy'.2.2⟩| ≤ |z| * C1 * Real.exp (1 - s) := by
          dsimp only [vDisc]; simp only [Matrix.mulVec, dotProduct, BDisc, Matrix.of_apply, mul_one]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_bDisc_le s z N iy)
        have hu_bd : (meshH N)⁻¹ * |uDisc s z N ⟨ix, hx'.2.2⟩| ≤
            (|z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s) +
              (1 / 2 : ℝ) * |z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s)) * Real.exp (-1 * x) := by
          dsimp only [uDisc]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, BpDisc,
            Matrix.of_apply]
          have hpart1 : (meshH N)⁻¹ * |∑ k : Fin N, bDisc s z N (ix + k.val + 1) *
              bDisc s z N k.val| ≤
              |z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s) * Real.exp (-1 * x) := by
            have habs : |∑ k : Fin N, bDisc s z N (ix + k.val + 1) * bDisc s z N k.val| ≤
                ∑ k : Fin N, |bDisc s z N (ix + k.val + 1)| * |bDisc s z N (0 + k.val)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq
                (Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, zero_add])
            calc (meshH N)⁻¹ * |∑ k : Fin N, bDisc s z N (ix + k.val + 1) * bDisc s z N k.val|
                ≤ (meshH N)⁻¹ * ∑ k : Fin N,
                    |bDisc s z N (ix + k.val + 1)| * |bDisc s z N (0 + k.val)| :=
                  mul_le_mul_of_nonneg_left habs (by positivity)
              _ = ∑ k : Fin N, ((meshH N)⁻¹ * |bDisc s z N (ix + k.val + 1)|) *
                    |bDisc s z N (0 + k.val)| := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
              _ ≤ ∑ k : Fin N, (|z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x)) *
                    |bDisc s z N (0 + k.val)| :=
                  Finset.sum_le_sum fun k _ ↦
                    mul_le_mul_of_nonneg_right (hbi_le (ix + k.val + 1) (by omega)) (abs_nonneg _)
              _ = (|z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x)) *
                    ∑ k : Fin N, |bDisc s z N (0 + k.val)| := (Finset.mul_sum _ _ _).symm
              _ ≤ (|z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x)) *
                    (|z| * C1 * Real.exp (1 - s)) :=
                  mul_le_mul_of_nonneg_left (sum_abs_bDisc_le s z N 0) (by positivity)
              _ = _ := by
                  rw [show Real.exp (3 - 2 * s) = Real.exp (2 - s) * Real.exp (1 - s) by
                    rw [← Real.exp_add]; congr 1; ring]; ring
          have hpart2 : (meshH N)⁻¹ * |((1 / 2 : ℝ) * ∑ k : Fin N, bDisc s z N k.val) *
              bDisc s z N ix| ≤
              (1 / 2 : ℝ) * |z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s) * Real.exp (-1 * x) := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have hsr : |∑ k : Fin N, bDisc s z N k.val| ≤ |z| * C1 * Real.exp (1 - s) := by
              have h0 := sum_abs_bDisc_le s z N 0
              simp only [zero_add] at h0
              exact (Finset.abs_sum_le_sum_abs _ _).trans h0
            calc (meshH N)⁻¹ * ((1 / 2 : ℝ) * |∑ k : Fin N, bDisc s z N k.val| *
                    |bDisc s z N ix|)
                = (1 / 2 : ℝ) * |∑ k : Fin N, bDisc s z N k.val| *
                    ((meshH N)⁻¹ * |bDisc s z N ix|) := by ring
              _ ≤ (1 / 2 : ℝ) * (|z| * C1 * Real.exp (1 - s)) *
                    (|z| * C1 * Real.exp (2 - s) * Real.exp (-1 * x)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hsr (by norm_num)) (hbi_le ix le_rfl)
                    (by positivity) (by positivity)
              _ = _ := by
                  rw [show Real.exp (3 - 2 * s) = Real.exp (1 - s) * Real.exp (2 - s) by
                    rw [← Real.exp_add]; congr 1; ring]; ring
          calc (meshH N)⁻¹ * |(∑ k : Fin N, bDisc s z N (ix + k.val + 1) * bDisc s z N k.val) -
                  (1 / 2 : ℝ) * (∑ k : Fin N, bDisc s z N k.val) * bDisc s z N ix|
              ≤ (meshH N)⁻¹ * (|∑ k : Fin N, bDisc s z N (ix + k.val + 1) * bDisc s z N k.val| +
                  |((1 / 2 : ℝ) * ∑ k : Fin N, bDisc s z N k.val) * bDisc s z N ix|) :=
                mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
            _ = (meshH N)⁻¹ * |∑ k : Fin N, bDisc s z N (ix + k.val + 1) * bDisc s z N k.val| +
                  (meshH N)⁻¹ *
                    |((1 / 2 : ℝ) * ∑ k : Fin N, bDisc s z N k.val) * bDisc s z N ix| := by
                ring
            _ ≤ _ := by linarith
        have hP_split :
            (meshH N)⁻¹ * MPDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ =
              (meshH N)⁻¹ * MQDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
                (1 / 2 : ℝ) * ((meshH N)⁻¹ * uDisc s z N ⟨ix, hx'.2.2⟩) *
                  vDisc s z N ⟨iy, hy'.2.2⟩ := by
          dsimp only [MPDisc]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
          ring
        rw [hP_split]
        calc |(meshH N)⁻¹ * MQDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩ +
                (1 / 2 : ℝ) * ((meshH N)⁻¹ * uDisc s z N ⟨ix, hx'.2.2⟩) *
                  vDisc s z N ⟨iy, hy'.2.2⟩|
            ≤ |(meshH N)⁻¹ * MQDisc s z N ⟨ix, hx'.2.2⟩ ⟨iy, hy'.2.2⟩| +
                (1 / 2 : ℝ) * ((meshH N)⁻¹ * |uDisc s z N ⟨ix, hx'.2.2⟩|) *
                  |vDisc s z N ⟨iy, hy'.2.2⟩| := by
              refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_pos (inv_pos.mpr hhN)]
          _ ≤ AQ * Real.exp (-1 * x) +
                (1 / 2 : ℝ) * ((|z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s) +
                  (1 / 2 : ℝ) * |z| ^ 2 * C1 ^ 2 * Real.exp (3 - 2 * s)) * Real.exp (-1 * x)) *
                  (|z| * C1 * Real.exp (1 - s)) :=
              add_le_add hQ (mul_le_mul (mul_le_mul_of_nonneg_left hu_bd (by norm_num)) hv_bd
                (abs_nonneg _) (by positivity))
          _ = AP * Real.exp (-1 * x) := by dsimp only [AP]; ring
      · simp only [abs_zero]; positivity
      · simp only [abs_zero]; positivity
    · intro x hx y hy
      have hu_lim :
          Tendsto (fun N : ℕ ↦ (meshH N)⁻¹ * ((∑ k : Fin N,
              bDisc s z N (cellIdx N (meshH N) x + k.val + 1) * bDisc s z N k.val) -
              (1 / 2 : ℝ) * (∑ k : Fin N, bDisc s z N k.val) *
                bDisc s z N (cellIdx N (meshH N) x)))
            atTop (nhds (z ^ 2 * ((airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re -
              (1 / 2 : ℝ) * Real.airyAi (x + s) * ∫ w in Set.Ioi s, Real.airyAi w ∂volume))) := by
        have hk1 : Tendsto (fun N ↦ (((cellIdx N (meshH N) x + 1 : ℕ) : ℝ) * meshH N)) atTop
            (nhds x) := by
          have h := (tendsto_cellIdx_meshH x hx).add tendsto_meshH
          rw [add_zero] at h; exact h.congr fun N ↦ by push_cast; ring
        have hpart1 :
            Tendsto (fun N ↦ (meshH N)⁻¹ * ∑ k : Fin N,
                bDisc s z N (cellIdx N (meshH N) x + k.val + 1) * bDisc s z N k.val)
              atTop (nhds (z ^ 2 * (airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re)) := by
          have h0 := (tendsto_sum_airyAi_prod_meshH s (fun N ↦ cellIdx N (meshH N) x + 1)
            (fun _ ↦ 0) (u₂ := 0) hk1 (by simp)).const_mul (z ^ 2)
          rw [zero_add] at h0
          refine h0.congr fun N ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [bDisc]
          rw [show cellIdx N (meshH N) x + 1 + k.val = cellIdx N (meshH N) x + k.val + 1 by omega,
            zero_add]
          by_cases ha : cellIdx N (meshH N) x + k.val + 1 < N - 1 <;>
            by_cases hb : k.val < N - 1 <;>
            simp [ha, hb]
          have hne : meshH N ≠ 0 := (meshH_pos N).ne'
          field_simp [hne]
        have hpart2 :
            Tendsto (fun N ↦ (1 / 2 : ℝ) * (∑ k : Fin N, bDisc s z N k.val) *
                ((meshH N)⁻¹ * bDisc s z N (cellIdx N (meshH N) x)))
              atTop (nhds ((1 / 2 : ℝ) * (z * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
                (z * Real.airyAi (x + s)))) := by
          have hr_lim : Tendsto (fun N ↦ (meshH N)⁻¹ * bDisc s z N (cellIdx N (meshH N) x)) atTop
              (nhds (z * Real.airyAi (x + s))) := by
            have hlim := (Real.continuous_airyAi.continuousAt.tendsto.comp
              ((tendsto_cellIdx_meshH x hx).add (tendsto_const_nhds (x := s)))).const_mul z
            refine hlim.congr' ?_
            filter_upwards [eventually_ge_atTop 2,
              tendsto_nat_mul_meshH.eventually (eventually_ge_atTop (x + 3))] with N hN hNh
            obtain ⟨_, hmx⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hx (by linarith)
            have hlt : cellIdx N (meshH N) x < N - 1 := by
              have h1 : (cellIdx N (meshH N) x : ℝ) * meshH N < ((N - 1 : ℕ) : ℝ) * meshH N := by
                rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
                linarith [hmx.1, meshH_le_one N]
              exact_mod_cast lt_of_mul_lt_mul_right h1 (meshH_pos N).le
            dsimp only [bDisc]; simp only [hlt, ↓reduceIte]; field_simp [(meshH_pos N).ne']
            dsimp only [Function.comp_def]; congr 2; ring
          exact (hsum_r_lim.const_mul (1 / 2 : ℝ)).mul hr_lim
        exact ((hpart1.sub hpart2).congr fun N ↦ by ring).trans (by ring_nf; rfl)
      have hv_lim :
          Tendsto (fun N : ℕ ↦ ∑ k : Fin N, bDisc s z N (cellIdx N (meshH N) y + k.val)) atTop
            (nhds (z * ∫ w in Set.Ioi (y + s), Real.airyAi w ∂volume)) := by
        have h0 := (tendsto_sum_airyAi_meshH s (fun N ↦ cellIdx N (meshH N) y)
          (tendsto_cellIdx_meshH y hy)).const_mul z
        refine h0.congr fun N ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [bDisc]; split_ifs <;> ring
      have hcomb := (tendsto_stepKernel_MQDisc s z hx hy).add
        ((hu_lim.const_mul (1 / 2 : ℝ)).mul hv_lim)
      have hlim_eq :
          (z * (1 / 2 * Real.airyAi (x + s)) +
              z ^ 2 * ((airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re -
                1 / 2 * Real.airyAi (x + s) * ∫ w in Set.Ioi (y + s), Real.airyAi w ∂volume)) +
            1 / 2 * (z ^ 2 * ((airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re -
              1 / 2 * Real.airyAi (x + s) * ∫ w in Set.Ioi s, Real.airyAi w ∂volume)) *
              (z * ∫ w in Set.Ioi (y + s), Real.airyAi w ∂volume) =
          z * (1 / 2 * Real.airyAi (x + s)) +
            z ^ 2 * ((airyKernel ((x + s : ℝ) : ℂ) ((y + s : ℝ) : ℂ)).re -
              1 / 2 * Real.airyAi (x + s) * ∫ w in Set.Ioi (y + s), Real.airyAi w ∂volume) +
            z ^ 3 * (1 / 2 * ((airyKernel ((x + s : ℝ) : ℂ) (s : ℂ)).re -
              1 / 2 * Real.airyAi (x + s) * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
              ∫ w in Set.Ioi (y + s), Real.airyAi w ∂volume) := by ring
      rw [hlim_eq] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [tendsto_nat_mul_meshH.eventually (eventually_ge_atTop (max x y + 1))]
        with N hNh
      have hxN : x ≤ (N : ℝ) * meshH N := le_trans (le_max_left x y) (by linarith)
      have hyN : y ≤ (N : ℝ) * meshH N := le_trans (le_max_right x y) (by linarith)
      obtain ⟨hix, _⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hx hxN
      obtain ⟨hiy, _⟩ := mem_Ioc_of_pos_le (N := N) (meshH_pos N) hy hyN
      have hcx : 0 < x ∧ x ≤ (N : ℝ) * meshH N ∧ cellIdx N (meshH N) x < N := ⟨hx, hxN, hix⟩
      have hcy : 0 < y ∧ y ≤ (N : ℝ) * meshH N ∧ cellIdx N (meshH N) y < N := ⟨hy, hyN, hiy⟩
      rw [stepKernel_def, stepKernel_def, dite_eq_left hcx, dite_eq_left hcy,
        dite_eq_left hcx, dite_eq_left hcy]
      dsimp only [MPDisc, uDisc, vDisc]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply,
        Pi.smul_apply, Matrix.mulVec, dotProduct, BpDisc, BDisc, Matrix.of_apply, smul_eq_mul,
        mul_one]
      ring
  exact hstep.congr fun N ↦ fredholmDet_stepKernel_eq_det_one_sub (MPDisc s z N) (meshH_pos N)

/-! ### Small-parameter identity and entire analytic continuation -/

private lemma airyLOE_fredholmDetZ_eq_sq (s : ℝ) :
    let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
    let z0 : ℝ := (4 * C1 * Real.exp (2 - s) + 1)⁻¹
    ∀ z : ℝ, |z| < z0 →
      (-(z / 2) * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
          bbpFredDet (fun u v ↦ z * ((1 / 2 : ℝ) * Real.airyAi u) +
            z ^ 2 * ((airyKernel u v).re -
              (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi v, Real.airyAi w ∂volume)) s +
        bbpFredDet (fun u v ↦ z * ((1 / 2 : ℝ) * Real.airyAi u) +
            z ^ 2 * ((airyKernel u v).re -
              (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi v, Real.airyAi w ∂volume) +
            z ^ 3 * ((1 / 2 : ℝ) * ((airyKernel u s).re -
              (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
              ∫ w in Set.Ioi v, Real.airyAi w ∂volume)) s =
        (bbpFredDet (fun u v ↦ z * Real.airyAi (u + v + s)) 0) ^ 2 := by
  intro C1 z0 z hz
  have hC1 : 0 ≤ C1 := by positivity
  have hAi_bound (u : ℝ) : |Real.airyAi u| ≤ C1 * Real.exp (-u) := by
    have h1 := bbp_abs_Ai_le_exp zero_lt_one u
    rw [neg_one_mul] at h1; exact h1
  have hz_small : |z| * C1 * Real.exp (2 - s) ≤ 1 / 4 := by
    have h2 : |z| * (4 * C1 * Real.exp (2 - s) + 1) ≤ 1 := by
      calc |z| * (4 * C1 * Real.exp (2 - s) + 1)
          ≤ z0 * (4 * C1 * Real.exp (2 - s) + 1) :=
            mul_le_mul_of_nonneg_right hz.le (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    nlinarith [abs_nonneg z]
  have hB_row (N : ℕ) (i : Fin N) : ∑ j : Fin N, |BDisc s z N i j| ≤ 1 / 2 := by
    have h1 := sum_abs_bDisc_le s z N i.val
    have h2 : |z| * C1 * Real.exp (1 - s) ≤ |z| * C1 * Real.exp (2 - s) := by gcongr; linarith
    exact h1.trans (h2.trans (by linarith))
  have hB_unit (N : ℕ) : IsUnit (1 - BDisc s z N).det :=
    (isUnit_det_one_sub_and_bound (hB_row N)).1
  have hA_unit (N : ℕ) :
      IsUnit ((1 : Matrix (Fin N) (Fin N) ℝ) + BpDisc s z N - (1 / 2 : ℝ) • RDisc s z N).det := by
    let E : Matrix (Fin N) (Fin N) ℝ := ((1 / 2 : ℝ) • RDisc s z N - BpDisc s z N)ᵀ
    have hE_row (j : Fin N) : ∑ i : Fin N, |E j i| ≤ 1 / 2 := by
      have hterm (i : Fin N) :
          |E j i| ≤ (1 / 2 : ℝ) * |bDisc s z N i.val| + |bDisc s z N (j.val + 1 + i.val)| := by
        simp only [E, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, RDisc, BpDisc,
          Matrix.of_apply, smul_eq_mul]
        calc |(1 / 2 : ℝ) * bDisc s z N i.val - bDisc s z N (i.val + j.val + 1)|
            ≤ |(1 / 2 : ℝ) * bDisc s z N i.val| + |bDisc s z N (i.val + j.val + 1)| := abs_sub _ _
          _ = (1 / 2 : ℝ) * |bDisc s z N i.val| + |bDisc s z N (j.val + 1 + i.val)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                show i.val + j.val + 1 = j.val + 1 + i.val by omega]
      calc ∑ i : Fin N, |E j i|
          ≤ ∑ i : Fin N, ((1 / 2 : ℝ) * |bDisc s z N i.val| +
              |bDisc s z N (j.val + 1 + i.val)|) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (1 / 2 : ℝ) * (∑ i : Fin N, |bDisc s z N (0 + i.val)|) +
              ∑ i : Fin N, |bDisc s z N (j.val + 1 + i.val)| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ ≤ (1 / 2 : ℝ) * (|z| * C1 * Real.exp (1 - s)) + |z| * C1 * Real.exp (1 - s) :=
            add_le_add (mul_le_mul_of_nonneg_left (sum_abs_bDisc_le s z N 0) (by norm_num))
              (sum_abs_bDisc_le s z N (j.val + 1))
        _ ≤ 2 * (|z| * C1 * Real.exp (2 - s)) := by
            have hle : |z| * C1 * Real.exp (1 - s) ≤ |z| * C1 * Real.exp (2 - s) := by
              gcongr; linarith
            have hnn : 0 ≤ |z| * C1 * Real.exp (2 - s) := by positivity
            linarith
        _ ≤ 1 / 2 := by linarith
    have hunit_t := (isUnit_det_one_sub_and_bound hE_row).1
    have hAt : ((1 : Matrix (Fin N) (Fin N) ℝ) + BpDisc s z N - (1 / 2 : ℝ) • RDisc s z N)ᵀ =
        1 - E := by
      dsimp only [E]
      rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_sub, Matrix.transpose_smul]
      abel
    rwa [← Matrix.det_transpose, hAt]
  let fV : (N : ℕ) → Fin N → ℝ := fun N ↦ (1 - BDisc s z N)⁻¹.mulVec (fun _ ↦ 1)
  have hf_bound (N : ℕ) (i : Fin N) : |fV N i| ≤ 2 := by
    have h1 := (isUnit_det_one_sub_and_bound (hB_row N)).2 (fV N) (fun _ ↦ 1) (by
      dsimp only [fV]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hB_unit N), Matrix.one_mulVec]) i
    have hsup1 : (Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun _ : Fin N ↦ |(1 : ℝ)|) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ abs_one.le) ?_
      exact abs_one.ge.trans (Finset.le_sup' (fun _ : Fin N ↦ |(1 : ℝ)|) (Finset.mem_univ i))
    rwa [hsup1, mul_one] at h1
  let D1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.pi) * (Real.sqrt (Real.pi * 1) + 1⁻¹)
  have hD1 : 0 ≤ D1 :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le (mul_nonneg zero_le_two Real.pi_pos.le))
      (add_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr zero_le_one))
  let Kdiff : ℝ := 2 * |z| * (D1 + C1) * Real.exp (1 - s)
  have hdiff_le (N : ℕ) (hN : 2 ≤ N) (i : Fin (N - 1)) :
      |fV N ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ -
        fV N ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩| ≤ Kdiff * meshH N := by
    have hhN : 0 < meshH N := meshH_pos N
    have hf_rec (k : Fin N) : fV N k = 1 + ((BDisc s z N).mulVec (fV N)) k := by
      have h1 : (1 - BDisc s z N).mulVec (fV N) = fun _ ↦ 1 := by
        dsimp only [fV]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hB_unit N), Matrix.one_mulVec]
      have hk := congr_fun h1 k
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply] at hk
      linarith
    have hsub : fV N ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ -
          fV N ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ =
        ∑ j : Fin N, (bDisc s z N (i.val + j.val) - bDisc s z N (i.val + j.val + 1)) * fV N j := by
      rw [hf_rec ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩,
        hf_rec ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩]
      simp only [Matrix.mulVec, dotProduct, BDisc, Matrix.of_apply]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show i.val + 1 + j.val = i.val + j.val + 1 by omega]; ring
    have hb_diff (j : Fin N) :
        |bDisc s z N (i.val + j.val) - bDisc s z N (i.val + j.val + 1)| ≤
          |z| * meshH N * (D1 * meshH N * Real.exp (-((j.val : ℝ) * meshH N + s))) +
            (if i.val + j.val + 1 = N - 1 then
              |z| * meshH N * (C1 * Real.exp (-((j.val : ℝ) * meshH N + s))) else 0) := by
      dsimp only [bDisc]
      by_cases h1 : i.val + j.val + 1 < N - 1
      · have h0 : i.val + j.val < N - 1 := by omega
        have hne : i.val + j.val + 1 ≠ N - 1 := by omega
        simp only [h0, h1, hne, ↓reduceIte, add_zero]
        have hfact : z * meshH N * Real.airyAi (((i.val + j.val : ℕ) : ℝ) * meshH N + s) -
            z * meshH N * Real.airyAi (((i.val + j.val + 1 : ℕ) : ℝ) * meshH N + s) =
            -(z * meshH N * (Real.airyAi ((((i.val + j.val : ℕ) : ℝ) * meshH N + s) + meshH N) -
              Real.airyAi (((i.val + j.val : ℕ) : ℝ) * meshH N + s))) := by
          have harg : (((i.val + j.val + 1 : ℕ) : ℝ) * meshH N + s) =
              (((i.val + j.val : ℕ) : ℝ) * meshH N + s) + meshH N := by push_cast; ring
          rw [harg]; ring
        rw [hfact, abs_neg, abs_mul, abs_mul, abs_of_pos hhN]
        have hmvt : |Real.airyAi ((((i.val + j.val : ℕ) : ℝ) * meshH N + s) + meshH N) -
            Real.airyAi (((i.val + j.val : ℕ) : ℝ) * meshH N + s)| ≤
            D1 * meshH N * Real.exp (-(((i.val + j.val : ℕ) : ℝ) * meshH N + s)) :=
          abs_airyAi_sub_le (u := ((i.val + j.val : ℕ) : ℝ) * meshH N + s) hhN.le
        have hexp : Real.exp (-(((i.val + j.val : ℕ) : ℝ) * meshH N + s)) ≤
            Real.exp (-((j.val : ℝ) * meshH N + s)) := by
          gcongr; nlinarith [hhN]
        calc |z| * meshH N * |Real.airyAi ((((i.val + j.val : ℕ) : ℝ) * meshH N + s) + meshH N) -
                Real.airyAi (((i.val + j.val : ℕ) : ℝ) * meshH N + s)|
            ≤ |z| * meshH N * (D1 * meshH N *
                Real.exp (-(((i.val + j.val : ℕ) : ℝ) * meshH N + s))) :=
              mul_le_mul_of_nonneg_left hmvt (by positivity)
          _ ≤ |z| * meshH N * (D1 * meshH N * Real.exp (-((j.val : ℝ) * meshH N + s))) := by
              gcongr
      · by_cases h0 : i.val + j.val < N - 1
        · have heq : i.val + j.val + 1 = N - 1 := by omega
          simp only [h0, heq, lt_irrefl, ↓reduceIte, sub_zero]
          rw [abs_mul, abs_mul, abs_of_pos hhN]
          have hbd := hAi_bound (((i.val + j.val : ℕ) : ℝ) * meshH N + s)
          have hexp : Real.exp (-(((i.val + j.val : ℕ) : ℝ) * meshH N + s)) ≤
              Real.exp (-((j.val : ℝ) * meshH N + s)) := by
            gcongr; nlinarith [hhN]
          have hterm1 : 0 ≤ |z| * meshH N * (D1 * meshH N *
              Real.exp (-((j.val : ℝ) * meshH N + s))) := by positivity
          calc |z| * meshH N * |Real.airyAi (((i.val + j.val : ℕ) : ℝ) * meshH N + s)|
              ≤ |z| * meshH N * (C1 * Real.exp (-(((i.val + j.val : ℕ) : ℝ) * meshH N + s))) :=
                mul_le_mul_of_nonneg_left hbd (by positivity)
            _ ≤ |z| * meshH N * (C1 * Real.exp (-((j.val : ℝ) * meshH N + s))) := by gcongr
            _ ≤ _ := by linarith
        · simp only [h0, h1, ↓reduceIte, sub_self, abs_zero]
          split_ifs <;> positivity
    rw [hsub]
    calc |∑ j : Fin N, (bDisc s z N (i.val + j.val) - bDisc s z N (i.val + j.val + 1)) * fV N j|
        ≤ ∑ j : Fin N, |(bDisc s z N (i.val + j.val) - bDisc s z N (i.val + j.val + 1)) * fV N j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, |bDisc s z N (i.val + j.val) - bDisc s z N (i.val + j.val + 1)| * 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf_bound N j) (abs_nonneg _)
      _ = 2 * ∑ j : Fin N, |bDisc s z N (i.val + j.val) - bDisc s z N (i.val + j.val + 1)| := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ 2 * (∑ j : Fin N, |z| * meshH N * (D1 * meshH N *
              Real.exp (-((j.val : ℝ) * meshH N + s))) +
            ∑ j : Fin N, if i.val + j.val + 1 = N - 1 then
              |z| * meshH N * (C1 * Real.exp (-((j.val : ℝ) * meshH N + s))) else 0) := by
          rw [← Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hb_diff j) (by norm_num)
      _ ≤ Kdiff * meshH N := by
          have hpart1 :
              ∑ j : Fin N, |z| * meshH N * (D1 * meshH N *
                  Real.exp (-((j.val : ℝ) * meshH N + s))) ≤
                |z| * D1 * Real.exp (1 - s) * meshH N := by
            have hrew :
                ∑ j : Fin N, |z| * meshH N * (D1 * meshH N *
                    Real.exp (-((j.val : ℝ) * meshH N + s))) =
                  (|z| * D1 * Real.exp (-s) * meshH N) *
                    ∑ j : Fin N, meshH N * Real.exp (-((j.val : ℝ) * meshH N)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [show -((j.val : ℝ) * meshH N + s) = -s + -((j.val : ℝ) * meshH N) by ring,
                Real.exp_add]; ring
            rw [hrew]
            calc (|z| * D1 * Real.exp (-s) * meshH N) *
                    ∑ j : Fin N, meshH N * Real.exp (-((j.val : ℝ) * meshH N))
                ≤ (|z| * D1 * Real.exp (-s) * meshH N) * Real.exp 1 :=
                  mul_le_mul_of_nonneg_left (geom_sum_exp_step_le hhN (meshH_le_one N))
                    (by positivity)
              _ = |z| * D1 * Real.exp (1 - s) * meshH N := by
                  rw [show Real.exp (1 - s) = Real.exp (-s) * Real.exp 1 by
                    rw [← Real.exp_add]; congr 1; ring]; ring
          have hpart2 :
              (∑ j : Fin N, if i.val + j.val + 1 = N - 1 then
                  |z| * meshH N * (C1 * Real.exp (-((j.val : ℝ) * meshH N + s))) else 0) ≤
                |z| * C1 * Real.exp (1 - s) * meshH N := by
            have hsingle :
                (∑ j : Fin N, if i.val + j.val + 1 = N - 1 then
                    |z| * meshH N * (C1 * Real.exp (-((j.val : ℝ) * meshH N + s))) else 0) ≤
                  |z| * meshH N * (C1 * Real.exp (-s)) := by
              by_cases hex : ∃ j : Fin N, i.val + j.val + 1 = N - 1
              · obtain ⟨j1, hj1⟩ := hex
                rw [Finset.sum_eq_single j1]
                · rw [ite_eq_left_iff.mpr fun h ↦ (h hj1).elim]
                  have hexp : Real.exp (-((j1.val : ℝ) * meshH N + s)) ≤ Real.exp (-s) := by
                    gcongr; linarith [mul_nonneg (Nat.cast_nonneg j1.val) hhN.le]
                  gcongr
                · intro j _ hne
                  have hne' : i.val + j.val + 1 ≠ N - 1 := fun h ↦ hne (Fin.ext (by omega))
                  rw [ite_eq_right_iff.mpr fun h ↦ (hne' h).elim]
                · intro h; exact absurd (Finset.mem_univ _) h
              · have hz' : ∀ j : Fin N, i.val + j.val + 1 ≠ N - 1 := fun j h ↦ hex ⟨j, h⟩
                rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ (hz' j h).elim]
                positivity
            calc _ ≤ |z| * meshH N * (C1 * Real.exp (-s)) := hsingle
              _ ≤ |z| * meshH N * (C1 * Real.exp (1 - s)) := by gcongr; linarith
              _ = |z| * C1 * Real.exp (1 - s) * meshH N := by ring
          calc 2 * _ ≤ 2 * (|z| * D1 * Real.exp (1 - s) * meshH N +
                |z| * C1 * Real.exp (1 - s) * meshH N) :=
                mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by norm_num)
            _ = Kdiff * meshH N := by dsimp only [Kdiff]; ring
  have herr_lim :
      Tendsto (fun N : ℕ ↦ 1 + (1 / 4 : ℝ) * ∑ i : Fin (N - 1),
          (if hN : 1 ≤ N then
            (fV N ⟨i.val, by omega⟩ - fV N ⟨i.val + 1, by omega⟩) ^ 2 else 0))
        atTop (nhds 1) := by
    have hsum_zero :
        Tendsto (fun N : ℕ ↦ ∑ i : Fin (N - 1),
            (if hN : 1 ≤ N then
              (fV N ⟨i.val, by omega⟩ - fV N ⟨i.val + 1, by omega⟩) ^ 2 else 0))
          atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_nat_mul_meshH_sq.const_mul (Kdiff ^ 2))
        (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity) ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN1 : 1 ≤ N := by omega
      calc ∑ i : Fin (N - 1), (if h : 1 ≤ N then
              (fV N ⟨i.val, by omega⟩ - fV N ⟨i.val + 1, by omega⟩) ^ 2 else 0)
          ≤ ∑ _i : Fin (N - 1), (Kdiff * meshH N) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              simp only [hN1, ↓reduceDIte]
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_le N hN i) 2
        _ = ((N - 1 : ℕ) : ℝ) * (Kdiff * meshH N) ^ 2 := by simp
        _ ≤ (N : ℝ) * (Kdiff * meshH N) ^ 2 := by gcongr; exact_mod_cast Nat.sub_le N 1
        _ = Kdiff ^ 2 * ((N : ℝ) * (meshH N) ^ 2) := by ring
    simpa using tendsto_const_nhds.add (hsum_zero.const_mul (1 / 4 : ℝ))
  have hsum_r_lim : Tendsto (fun N : ℕ ↦ ∑ i : Fin N, bDisc s z N i.val) atTop
      (nhds (z * ∫ w in Set.Ioi s, Real.airyAi w ∂volume)) := by
    have h0 := (tendsto_sum_airyAi_meshH s (fun _ ↦ 0) (v := 0) (by simp)).const_mul z
    rw [zero_add] at h0
    refine h0.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [bDisc]; rw [zero_add]; split_ifs <;> ring
  have hLHS_lim := ((hsum_r_lim.const_mul (-(1 / 2 : ℝ))).mul
    (tendsto_fredholmDet_MQDisc s z)).add (tendsto_fredholmDet_MPDisc s z)
  have hRHS_lim :
      Tendsto (fun N : ℕ ↦ (1 - BDisc s z N).det ^ 2 *
          (1 + (1 / 4 : ℝ) * ∑ i : Fin (N - 1),
            (if hN : 1 ≤ N then
              (fV N ⟨i.val, by omega⟩ - fV N ⟨i.val + 1, by omega⟩) ^ 2 else 0)))
        atTop (nhds ((bbpFredDet (fun u v ↦ z * Real.airyAi (u + v + s)) 0) ^ 2)) := by
    simpa using ((tendsto_fredholmDet_BDisc s z).pow 2).mul herr_lim
  have heq_ev : ∀ᶠ N : ℕ in atTop,
      (-(1 / 2 : ℝ) * ∑ i : Fin N, bDisc s z N i.val) * (1 - MQDisc s z N).det +
        (1 - MPDisc s z N).det =
      (1 - BDisc s z N).det ^ 2 *
        (1 + (1 / 4 : ℝ) * ∑ i : Fin (N - 1),
          (if hN : 1 ≤ N then
            (fV N ⟨i.val, by omega⟩ - fV N ⟨i.val + 1, by omega⟩) ^ 2 else 0)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hident := hankel_loe_matrix_det hN (bDisc s z N)
      (fun m hm ↦ by simp [bDisc, not_lt.mpr hm]) (hB_unit N) (hA_unit N)
    have hMQ_fac : 1 - MQDisc s z N =
        ((1 : Matrix (Fin N) (Fin N) ℝ) + BpDisc s z N - (1 / 2 : ℝ) • RDisc s z N) *
          (1 - BDisc s z N) := by
      dsimp only [MQDisc]
      rw [sub_mul, add_mul, one_mul, mul_sub, mul_one, mul_sub, mul_one, smul_mul_assoc,
        mul_sub, mul_one, smul_sub]
      abel
    have hMP_fac : 1 - MPDisc s z N =
        ((1 : Matrix (Fin N) (Fin N) ℝ) + BpDisc s z N - (1 / 2 : ℝ) • RDisc s z N) *
          (1 - BDisc s z N) - (1 / 2 : ℝ) • Matrix.vecMulVec (uDisc s z N) (vDisc s z N) := by
      dsimp only [MPDisc]; rw [← sub_sub, hMQ_fac]
    rw [hMQ_fac, hMP_fac]
    simp only [hN, ↓reduceDIte]
    exact hident
  have heq_lim := tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' (heq_ev.mono fun _ h ↦ h.symm))
  have hrew : -(1 / 2 : ℝ) * (z * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) =
      -(z / 2) * ∫ w in Set.Ioi s, Real.airyAi w ∂volume := by ring
  rwa [hrew] at heq_lim

/-- **standard Lean axioms Airy LOE (`β = 1`) Fredholm determinant identity**: for every `s :
ℝ`,
`(-(1/2) * ∫_s^∞ Ai) * bbpFredDet airyLOEQKernel s + bbpFredDet (airyLOEPKernel s) s =
  (tracyWidomGOECdf s) ^ 2`. -/
theorem airyLOE_fredholmDet_eq_sq (s : ℝ) :
    (-(1 / 2 : ℝ) * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
        bbpFredDet airyLOEQKernel s +
      bbpFredDet (airyLOEPKernel s) s =
      (tracyWidomGOECdf s) ^ 2 := by
  let C1 : ℝ := Real.exp ((1 : ℝ) ^ 3 / 3) / (2 * Real.sqrt (Real.pi * 1))
  let C2 : ℝ := Real.exp (2 * (1 : ℝ) ^ 3 / 3) / (8 * Real.pi * (1 : ℝ) ^ 2)
  let z0 : ℝ := (4 * C1 * Real.exp (2 - s) + 1)⁻¹
  have hz0_pos : 0 < z0 := by positivity
  let KQ1 : ℝ → ℝ → ℝ := fun u _ ↦ (1 / 2 : ℝ) * Real.airyAi u
  let KQ2 : ℝ → ℝ → ℝ := fun u v ↦
    (airyKernel u v).re - (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi v, Real.airyAi w ∂volume
  let KQ3 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let KP3 : ℝ → ℝ → ℝ := fun u v ↦
    (1 / 2 : ℝ) * ((airyKernel u s).re -
      (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
      ∫ w in Set.Ioi v, Real.airyAi w ∂volume
  let KH1 : ℝ → ℝ → ℝ := fun u v ↦ Real.airyAi (u + v + s)
  let K0 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hAi_bd (u : ℝ) : |Real.airyAi u| ≤ C1 * Real.exp (-u) := by
    simpa [C1] using bbp_abs_Ai_le_exp zero_lt_one u
  have htail_bd (v : ℝ) (hv : s ≤ v) : |∫ w in Set.Ioi v, Real.airyAi w ∂volume| ≤
      C1 * Real.exp (-s) := by
    have h1 := abs_integral_airyAi_Ioi_le zero_lt_one v
    have h2 : Real.exp (-1 * v) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by linarith)
    calc |∫ w in Set.Ioi v, Real.airyAi w ∂volume|
        ≤ C1 / 1 * Real.exp (-1 * v) := by simpa [C1] using h1
      _ ≤ C1 * Real.exp (-s) := by rw [div_one]; gcongr
  have hK_bd (u v : ℝ) (hv : s ≤ v) : |(airyKernel u v).re| ≤
      (C2 * Real.exp (-s)) * Real.exp (-1 * u) := by
    have h1 : |(airyKernel u v).re| ≤ C2 * Real.exp (-1 * (u + v)) :=
      bbp_re_AiK_le_exp zero_lt_one u v
    have h2 : Real.exp (-1 * (u + v)) ≤ Real.exp (-s) * Real.exp (-1 * u) := by
      rw [← Real.exp_add]; gcongr; linarith
    calc |(airyKernel u v).re|
        ≤ C2 * Real.exp (-1 * (u + v)) := h1
      _ ≤ C2 * (Real.exp (-s) * Real.exp (-1 * u)) := by gcongr
      _ = (C2 * Real.exp (-s)) * Real.exp (-1 * u) := by ring
  let A_big : ℝ := C1 + C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s) +
    (C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s)) * (C1 * Real.exp (-s))
  have hm_Ai : Measurable Real.airyAi := Real.continuous_airyAi.measurable
  have hm_tail : Measurable (fun v : ℝ ↦ ∫ w in Set.Ioi v, Real.airyAi w ∂volume) := by
    have hcont : Continuous (fun v : ℝ ↦ ∫ w in Set.Ioi v, Real.airyAi w ∂volume) := by
      have hprim : Continuous (fun v : ℝ ↦ ∫ w in (0 : ℝ)..v, Real.airyAi w) :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ Real.continuous_airyAi.intervalIntegrable a b) 0
      have heq : (fun v : ℝ ↦ ∫ w in Set.Ioi v, Real.airyAi w ∂volume) =
          fun v ↦ (∫ w in Set.Ioi (0 : ℝ), Real.airyAi w ∂volume) -
            ∫ w in (0 : ℝ)..v, Real.airyAi w := by
        ext v
        have h1 := intervalIntegral.integral_Ioi_sub_Ioi' (integrableOn_airyAi_Ioi 0)
          (integrableOn_airyAi_Ioi v)
        linarith
      rw [heq]; exact continuous_const.sub hprim
    exact hcont.measurable
  have hm_K : Measurable (fun p : ℝ × ℝ ↦ (airyKernel (p.1 : ℂ) (p.2 : ℂ)).re) :=
    (Complex.continuous_re.comp
      (continuous_uncurry_airyKernel.comp
        (Complex.continuous_ofReal.prodMap Complex.continuous_ofReal))).measurable
  have hm_KQ1 : Measurable (Function.uncurry KQ1) :=
    measurable_const.mul (hm_Ai.comp measurable_fst)
  have hm_KQ2 : Measurable (Function.uncurry KQ2) :=
    hm_K.sub ((measurable_const.mul (hm_Ai.comp measurable_fst)).mul (hm_tail.comp measurable_snd))
  have hm_KP3 : Measurable (Function.uncurry KP3) := by
    have hm_u : Measurable (fun u : ℝ ↦ (airyKernel (u : ℂ) (s : ℂ)).re) :=
      hm_K.comp (measurable_id.prodMk measurable_const)
    exact (measurable_const.mul
      ((hm_u.comp measurable_fst).sub
        ((measurable_const.mul (hm_Ai.comp measurable_fst)).mul measurable_const))).mul
      (hm_tail.comp measurable_snd)
  have hb_KQ1 (u : ℝ) (_ : s < u) (v : ℝ) (_ : s < v) : |KQ1 u v| ≤ A_big * Real.exp (-1 * u) := by
    dsimp only [KQ1]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Real.airyAi u|
        ≤ (1 / 2 : ℝ) * (C1 * Real.exp (-u)) := by gcongr; exact hAi_bd u
      _ ≤ A_big * Real.exp (-1 * u) := by
          rw [show -1 * u = -u by ring]
          have hnn : 0 ≤ C1 := by positivity
          have hnn2 : 0 ≤ C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s) +
              (C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s)) * (C1 * Real.exp (-s)) := by positivity
          have : (1 / 2 : ℝ) * C1 ≤ A_big := by dsimp only [A_big]; linarith
          nlinarith [Real.exp_pos (-u)]
  have hb_KQ2 (u : ℝ) (_ : s < u) (v : ℝ) (hv : s < v) : |KQ2 u v| ≤ A_big * Real.exp (-1 * u) := by
    dsimp only [KQ2]
    calc |(airyKernel u v).re - (1 / 2 : ℝ) * Real.airyAi u *
            ∫ w in Set.Ioi v, Real.airyAi w ∂volume|
        ≤ |(airyKernel u v).re| + |(1 / 2 : ℝ) * Real.airyAi u *
            ∫ w in Set.Ioi v, Real.airyAi w ∂volume| := abs_sub _ _
      _ ≤ (C2 * Real.exp (-s)) * Real.exp (-1 * u) +
            (1 / 2 : ℝ) * (C1 * Real.exp (-1 * u)) * (C1 * Real.exp (-s)) := by
          refine add_le_add (hK_bd u v hv.le) ?_
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
            show -1 * u = -u by ring]
          gcongr
          · exact hAi_bd u
          · exact htail_bd v hv.le
      _ ≤ A_big * Real.exp (-1 * u) := by
          have : C2 * Real.exp (-s) + (1 / 2 : ℝ) * C1 * (C1 * Real.exp (-s)) ≤ A_big := by
            dsimp only [A_big]
            have hnn : 0 ≤ C1 + (C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s)) *
                (C1 * Real.exp (-s)) := by positivity
            nlinarith [Real.exp_pos (-s)]
          nlinarith [Real.exp_pos (-1 * u)]
  have hb_KP3 (u : ℝ) (_ : s < u) (v : ℝ) (hv : s < v) : |KP3 u v| ≤ A_big * Real.exp (-1 * u) := by
    dsimp only [KP3]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 : |(airyKernel u s).re - (1 / 2 : ℝ) * Real.airyAi u *
        ∫ w in Set.Ioi s, Real.airyAi w ∂volume| ≤
        (C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s)) * Real.exp (-1 * u) := by
      calc _ ≤ |(airyKernel u s).re| + |(1 / 2 : ℝ) * Real.airyAi u *
              ∫ w in Set.Ioi s, Real.airyAi w ∂volume| := abs_sub _ _
        _ ≤ (C2 * Real.exp (-s)) * Real.exp (-1 * u) +
              (1 / 2 : ℝ) * (C1 * Real.exp (-1 * u)) * (C1 * Real.exp (-s)) := by
            refine add_le_add (hK_bd u s (le_refl s)) ?_
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              show -1 * u = -u by ring]
            gcongr
            · exact hAi_bd u
            · exact htail_bd s le_rfl
        _ ≤ (C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s)) * Real.exp (-1 * u) := by
            have hsq : 0 ≤ C1 ^ 2 * Real.exp (-s) * Real.exp (-1 * u) := by positivity
            linarith
    calc (1 / 2 : ℝ) * |(airyKernel u s).re - (1 / 2 : ℝ) * Real.airyAi u *
            ∫ w in Set.Ioi s, Real.airyAi w ∂volume| *
          |∫ w in Set.Ioi v, Real.airyAi w ∂volume|
        ≤ (1 / 2 : ℝ) * ((C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s)) *
            Real.exp (-1 * u)) * (C1 * Real.exp (-s)) := by
          gcongr; exact htail_bd v hv.le
      _ ≤ A_big * Real.exp (-1 * u) := by
          have : (1 / 2 : ℝ) * (C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s)) *
              (C1 * Real.exp (-s)) ≤ A_big := by
            dsimp only [A_big]
            have hnn1 : 0 ≤ (C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s)) *
                (C1 * Real.exp (-s)) := by positivity
            have hnn2 : 0 ≤ C1 + C2 * Real.exp (-s) + C1 ^ 2 * Real.exp (-s) := by positivity
            linarith
          nlinarith [Real.exp_pos (-1 * u)]
  have hb_K0 (u : ℝ) (_ : s < u) (v : ℝ) (_ : s < v) : |K0 u v| ≤ A_big * Real.exp (-1 * u) := by
    simp only [K0, abs_zero]; positivity
  have hdiff_Q : Differentiable ℂ (fredholmDetCPoly KQ1 KQ2 KQ3 s) :=
    differentiable_fredholmDetCPoly zero_lt_one (by positivity) hm_KQ1 hm_KQ2 measurable_const
      hb_KQ1 hb_KQ2 hb_K0
  have hdiff_P : Differentiable ℂ (fredholmDetCPoly KQ1 KQ2 KP3 s) :=
    differentiable_fredholmDetCPoly zero_lt_one (by positivity) hm_KQ1 hm_KQ2 hm_KP3
      hb_KQ1 hb_KQ2 hb_KP3
  have hdiff_H : Differentiable ℂ (fredholmDetCPoly KH1 K0 K0 0) := by
    refine differentiable_fredholmDetCPoly (c := 1) (A := C1 * Real.exp (-s)) zero_lt_one
      (by positivity) ?_ measurable_const measurable_const ?_
      (fun _ _ _ _ ↦ by simp only [K0, abs_zero]; positivity)
      (fun _ _ _ _ ↦ by simp only [K0, abs_zero]; positivity)
    · exact hm_Ai.comp ((measurable_fst.add measurable_snd).add measurable_const)
    · intro u _ v hv
      calc |Real.airyAi (u + v + s)|
          ≤ C1 * Real.exp (-(u + v + s)) := hAi_bd _
        _ ≤ C1 * Real.exp (-s + -1 * u) := by gcongr; linarith
        _ = C1 * Real.exp (-s) * Real.exp (-1 * u) := by rw [Real.exp_add]; ring
  let L : ℂ → ℂ := fun z ↦
    (-(z / 2) * ((∫ w in Set.Ioi s, Real.airyAi w ∂volume : ℝ) : ℂ)) *
        fredholmDetCPoly KQ1 KQ2 KQ3 s z +
      fredholmDetCPoly KQ1 KQ2 KP3 s z
  let R : ℂ → ℂ := fun z ↦ (fredholmDetCPoly KH1 K0 K0 0 z) ^ 2
  have hL_an : AnalyticOnNhd ℂ L Set.univ :=
    (((((differentiable_id.div_const 2).neg.mul (differentiable_const _)).mul hdiff_Q).add
      hdiff_P).differentiableOn.analyticOnNhd isOpen_univ)
  have hR_an : AnalyticOnNhd ℂ R Set.univ :=
    ((hdiff_H.pow 2).differentiableOn.analyticOnNhd isOpen_univ)
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, L z = R z := by
    have hseq_lim : Tendsto (fun n : ℕ ↦ ((z0 / ((n : ℝ) + 2) : ℝ) : ℂ)) atTop
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hreal : Tendsto (fun n : ℕ ↦ z0 / ((n : ℝ) + 2)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
        have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
        simpa only [Function.comp_def, Complex.ofReal_zero] using hc
      · refine Eventually.of_forall fun n ↦ ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        exact (div_pos hz0_pos (by positivity)).ne'
    refine hseq_lim.frequently (Eventually.of_forall fun n ↦ ?_).frequently
    let x : ℝ := z0 / ((n : ℝ) + 2)
    have hx_lt : |x| < z0 := by
      rw [abs_of_pos (div_pos hz0_pos (by positivity)), div_lt_iff₀ (by positivity)]
      nlinarith
    have hreal_eq := airyLOE_fredholmDetZ_eq_sq s x hx_lt
    dsimp only [L, R]
    rw [fredholmDetCPoly_ofReal, fredholmDetCPoly_ofReal, fredholmDetCPoly_ofReal]
    have hQ0 : (fun u v : ℝ ↦ x * KQ1 u v + x ^ 2 * KQ2 u v + x ^ 3 * KQ3 u v) =
        fun u v : ℝ ↦ x * ((1 / 2 : ℝ) * Real.airyAi u) +
          x ^ 2 * ((airyKernel (u : ℂ) (v : ℂ)).re -
            (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi v, Real.airyAi w ∂volume) := by
      ext u v; simp [KQ1, KQ2, KQ3]
    have hH0 : (fun u v ↦ x * KH1 u v + x ^ 2 * K0 u v + x ^ 3 * K0 u v) =
        fun u v ↦ x * Real.airyAi (u + v + s) := by
      ext u v; simp [KH1, K0]
    have hP0 : (fun u v : ℝ ↦ x * KQ1 u v + x ^ 2 * KQ2 u v + x ^ 3 * KP3 u v) =
        fun u v : ℝ ↦ x * ((1 / 2 : ℝ) * Real.airyAi u) +
          x ^ 2 * ((airyKernel (u : ℂ) (v : ℂ)).re -
            (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi v, Real.airyAi w ∂volume) +
          x ^ 3 * ((1 / 2 : ℝ) * ((airyKernel (u : ℂ) (s : ℂ)).re -
            (1 / 2 : ℝ) * Real.airyAi u * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
            ∫ w in Set.Ioi v, Real.airyAi w ∂volume) := rfl
    rw [hQ0, hP0, hH0]
    have hcast := congrArg Complex.ofReal hreal_eq
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow] at hcast
    exact hcast
  have heq_all : L = R := hL_an.eq_of_frequently_eq hR_an hfreq
  have heq_one := congr_fun heq_all (1 : ℂ)
  dsimp only [L, R] at heq_one
  rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, fredholmDetCPoly_ofReal, fredholmDetCPoly_ofReal,
    fredholmDetCPoly_ofReal] at heq_one
  have hQ1 : (fun u v ↦ (1 : ℝ) * KQ1 u v + (1 : ℝ) ^ 2 * KQ2 u v + (1 : ℝ) ^ 3 * KQ3 u v) =
      airyLOEQKernel := by
    ext u v; simp only [airyLOEQKernel_def, KQ1, KQ2, KQ3]; ring
  have hP1 : (fun u v ↦ (1 : ℝ) * KQ1 u v + (1 : ℝ) ^ 2 * KQ2 u v + (1 : ℝ) ^ 3 * KP3 u v) =
      airyLOEPKernel s := by
    ext u v; simp only [airyLOEPKernel_def, airyLOEQKernel_def, KQ1, KQ2, KP3]; ring
  have hH1 : (fun u v ↦ (1 : ℝ) * KH1 u v + (1 : ℝ) ^ 2 * K0 u v + (1 : ℝ) ^ 3 * K0 u v) =
      fun u v ↦ Real.airyAi (u + v + s) := by
    ext u v; simp [KH1, K0]
  rw [hQ1, hP1, hH1, ← tracyWidomGOECdf_eq_fredholmDet] at heq_one
  have hreal :
      (((-(1 / 2 : ℝ) * ∫ w in Set.Ioi s, Real.airyAi w ∂volume) *
          bbpFredDet airyLOEQKernel s + bbpFredDet (airyLOEPKernel s) s : ℝ) : ℂ) =
        (((tracyWidomGOECdf s) ^ 2 : ℝ) : ℂ) := by
    simpa using heq_one
  exact Complex.ofReal_injective hreal

end ProbabilityTheory
