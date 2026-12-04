/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.DiagonalNorm
public import PaperLib.Analysis.MIsometry.Basic
public import PaperLib.Analysis.MIsometry.SpectralRadius
public import PaperLib.Analysis.SubnormalOperator.Basic
public import PaperLib.Analysis.SubnormalOperator.Quasinormal

import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Unilateral Weighted Shift Operators, Subnormality, and Polynomial `3`-Isometries

Operator theory of unilateral weighted shifts `lp.weightedShift` on the sequence Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2`: coordinate, basis, power, norm, and adjoint formulas; the monotonicity
characterization of hyponormality; normaloidity and unit spectral radius of eventually-unit
contractive shifts; the unitary `PiLp` direct-sum decomposition of `n`-th powers; Stampfli's two
theorems characterizing subnormality of `1`-step and multi-step eventually-unit weighted shifts;
and Abdullah–Le's theorem that unilateral shifts with square-root degree-`1` or degree-`2`
polynomial weights are non-isometric `3`-isometries.

## Main declarations

- `lp.weightedShift`, `lp.weightedShift_def`, `lp.weightedShift_apply_zero`,
  `lp.weightedShift_apply_succ`, `lp.weightedShift_single`, `lp.weightedShift_pow_single`,
  `lp.norm_weightedShift`, `lp.adjoint_weightedShift_apply`, `lp.adjoint_weightedShift_single`:
  unilateral weighted shift operator on `lp (fun _ : ℕ ↦ ℂ) 2`, power action, operator norm, and
  Hilbert adjoint.
- `lp.isHyponormal_weightedShift_iff`, `lp.isHyponormal_weightedShift_ofReal_iff`,
  `lp.bddAbove_of_eventually_const`, `lp.isNormaloid_weightedShift_of_le_one_of_eventually_one`:
  monotonicity criterion for hyponormality, and normaloidity plus unit spectral radius of
  contractive eventually-unit shifts.
- `lp.modPiLpEquiv`, `lp.weightedShift_pow_conj_equiv`, `lp.isSubnormal_weightedShift_pow_iff`:
  unitary residue-class decomposition of `(weightedShift w hw) ^ n` (`1 ≤ n`) and equivalence of
  subnormality of `(weightedShift w hw) ^ n` with subnormality of its `n` arithmetic-progression
  shift summands.
- `lp.isSubnormal_weightedShift_head_ones_iff`, `lp.not_isSubnormal_weightedShift_tail_ones`:
  Stampfli's subnormality theorem for `(α, 1, 1, …)` (`α ≤ 1`) via explicit bilateral-shift
  normal extension and non-subnormality of `(α_0, …, α_κ, 1, 1, …)` whenever some `α_j ≠ 1` with
  `1 ≤ j ≤ κ`.
- `lp.polyShiftWeight`, `lp.bddAbove_polyShiftWeight`, `lp.isMIsometry_three_weightedShift_poly`,
  `lp.not_isometry_weightedShift_poly`, `lp.not_isNormaloid_weightedShift_poly`:
  Abdullah–Le polynomial unilateral shifts (`1 ≤ deg p ≤ 2`, `p(n) > 0` on `ℕ`) as non-isometric,
  non-normaloid `3`-isometries with spectral radius `1`.
-/

public section

noncomputable section

open Filter Polynomial Set
open scoped ENNReal NNReal InnerProduct InnerProductSpace Topology

namespace lp

/-! ### Section 1: Unilateral Weighted Shift Operators on `ℓ²(ℕ, ℂ)` -/

section BasicAPI

/-- Boundedness of the scalar multiplication operators `k ↦ w k • id` from boundedness of
`k ↦ ‖w k‖`. -/
theorem bddAbove_norm_smul_id {w : ℕ → ℂ} (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) :
    BddAbove (Set.range fun k ↦ ‖w k • ContinuousLinearMap.id ℂ ℂ‖) := by
  obtain ⟨M, hM⟩ := hw
  refine ⟨M, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
  exact hM ⟨k, rfl⟩

/-- If `w : ℕ → ℂ` is eventually constant (`∀ k ≥ κ, w k = c`), then `k ↦ ‖w k‖` is bounded
above. -/
theorem bddAbove_of_eventually_const {w : ℕ → ℂ} {c : ℂ} (h : ∃ κ : ℕ, ∀ k ≥ κ, w k = c) :
    BddAbove (Set.range fun k ↦ ‖w k‖) := by
  obtain ⟨κ, hκ⟩ := h
  refine (((Set.finite_Iio κ).image fun k ↦ ‖w k‖).insert ‖c‖).bddAbove.mono ?_
  rintro _ ⟨k, rfl⟩
  dsimp only
  rcases lt_or_ge k κ with hk | hk
  · exact Set.mem_insert_of_mem _ ⟨k, hk, rfl⟩
  · rw [hκ k hk]
    exact Set.mem_insert _ _

/-- **Unilateral weighted shift** on `lp (fun _ : ℕ ↦ ℂ) 2` with bounded weight sequence
`w : ℕ → ℂ`, sending `e_k` to `w k • e_{k+1}`. -/
def weightedShift (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) :
    lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  shiftDiagCLM (-1) (fun k ↦ w k • ContinuousLinearMap.id ℂ ℂ) (bddAbove_norm_smul_id hw)

theorem weightedShift_def (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) :
    weightedShift w hw =
      shiftDiagCLM (-1) (fun k ↦ w k • ContinuousLinearMap.id ℂ ℂ) (bddAbove_norm_smul_id hw) := by
  rfl

theorem weightedShift_congr {w₁ w₂ : ℕ → ℂ} (h : w₁ = w₂)
    (hw₁ : BddAbove (Set.range fun k ↦ ‖w₁ k‖)) (hw₂ : BddAbove (Set.range fun k ↦ ‖w₂ k‖)) :
    weightedShift w₁ hw₁ = weightedShift w₂ hw₂ := by
  subst h; rfl

@[simp, grind =]
theorem weightedShift_apply_zero (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) : weightedShift w hw x 0 = 0 := by
  rw [weightedShift_def]
  exact shiftDiagCLM_apply_of_lt_neg (by decide) _ _ x (by decide)

@[simp, grind =]
theorem weightedShift_apply_succ (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) : weightedShift w hw x (k + 1) = w k * x k := by
  have hdiag : diagIndex (-1) k = (k + 1, k) := by
    rw [diagIndex_of_neg (by decide)]
    rfl
  have happ := shiftDiagCLM_apply_diagIndex (-1) (fun j ↦ w j • ContinuousLinearMap.id ℂ ℂ)
    (bddAbove_norm_smul_id hw) x k
  rw [hdiag] at happ
  simpa [weightedShift_def, smul_eq_mul] using happ

@[simp, grind =]
theorem weightedShift_single (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (k : ℕ) (c : ℂ) :
    weightedShift w hw (lp.single 2 k c) = lp.single 2 (k + 1) (w k * c) := by
  have hdiag : diagIndex (-1) k = (k + 1, k) := by
    rw [diagIndex_of_neg (by decide)]
    rfl
  have hsingle := shiftDiagCLM_single_diagIndex (-1) (fun j ↦ w j • ContinuousLinearMap.id ℂ ℂ)
    (bddAbove_norm_smul_id hw) k c
  rw [hdiag] at hsingle
  simpa [weightedShift_def, smul_eq_mul] using hsingle

/-- Coordinate vanishing of `(weightedShift w hw ^ n) x` on indices `< n`. -/
theorem weightedShift_pow_apply_of_lt (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ∀ {n i : ℕ}, i < n → (weightedShift w hw ^ n) x i = 0
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | n + 1, 0, _ => by
      rw [pow_succ', mul_apply_eq_comp, weightedShift_apply_zero]
  | n + 1, i + 1, hi => by
      rw [pow_succ', mul_apply_eq_comp, weightedShift_apply_succ,
        weightedShift_pow_apply_of_lt w hw x (Nat.lt_of_succ_lt_succ hi), mul_zero]

/-- Shifted coordinate formula for `(weightedShift w hw ^ n) x` at `k + n`. -/
theorem weightedShift_pow_apply_add (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (n k : ℕ) :
    (weightedShift w hw ^ n) x (k + n) = (∏ j ∈ Finset.range n, w (k + j)) * x k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, pow_succ', mul_apply_eq_comp,
      weightedShift_apply_succ, ih, Finset.prod_range_succ]
    ring

/-- Action of `(weightedShift w hw) ^ n` on basis vectors `lp.single 2 k c`. -/
theorem weightedShift_pow_single (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (n k : ℕ) (c : ℂ) :
    (weightedShift w hw ^ n) (lp.single 2 k c) =
      lp.single 2 (k + n) ((∏ j ∈ Finset.range n, w (k + j)) * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, weightedShift_single,
      ← add_assoc, Finset.prod_range_succ]
    congr 1
    ring

/-- Exact operator norm of `weightedShift w hw`. -/
@[simp]
theorem norm_weightedShift (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) :
    ‖weightedShift w hw‖ = ⨆ k, ‖w k‖ := by
  rw [weightedShift_def, norm_shiftDiagCLM]
  congr 1
  ext k
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]

/-- Coordinate formula for the Hilbert adjoint `(weightedShift w hw).adjoint`. -/
@[simp, grind =]
theorem adjoint_weightedShift_apply (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (x : lp (fun _ : ℕ ↦ ℂ) 2) (k : ℕ) :
    (weightedShift w hw).adjoint x k = star (w k) * x (k + 1) := by
  have h1 : ⟪lp.single 2 k (1 : ℂ), (weightedShift w hw).adjoint x⟫_ℂ =
      (weightedShift w hw).adjoint x k := by
    rw [lp.inner_single_left]
    simp
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, weightedShift_single, mul_one,
    lp.inner_single_left]
  simp [mul_comm]

/-- Action of `(weightedShift w hw).adjoint` on single-coordinate vectors. -/
theorem adjoint_weightedShift_single (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (j : ℕ) (c : ℂ) :
    (weightedShift w hw).adjoint (lp.single 2 j c) =
      if j = 0 then 0 else lp.single 2 (j - 1) (star (w (j - 1)) * c) := by
  rcases j with _ | k
  · ext i
    simp [lp.single_apply]
  · ext i
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, adjoint_weightedShift_apply]
    rcases eq_or_ne i k with rfl | hik
    · simp
    · simp [lp.single_apply, hik]

@[simp]
theorem adjoint_weightedShift_single_zero (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (c : ℂ) : (weightedShift w hw).adjoint (lp.single 2 0 c) = 0 := by
  rw [adjoint_weightedShift_single, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

@[simp]
theorem adjoint_weightedShift_single_succ (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (k : ℕ) (c : ℂ) :
    (weightedShift w hw).adjoint (lp.single 2 (k + 1) c) =
      lp.single 2 k (star (w k) * c) := by
  rw [adjoint_weightedShift_single, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k),
    Nat.add_sub_cancel]

end BasicAPI

/-! ### Section 2: Hyponormality and Normaloidity of Unilateral Weighted Shifts -/

section HyponormalAndNormaloid

private lemma nontrivial_lp_nat : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
  ⟨⟨lp.single 2 0 1, 0, fun h ↦ by
    have h0 := congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) 2 ↦ y 0) h
    simp at h0⟩⟩

private lemma hasSum_norm_sq_lp {ι : Type*} (y : lp (fun _ : ι ↦ ℂ) 2) :
    HasSum (fun i : ι ↦ ‖y i‖ ^ 2) (‖y‖ ^ 2) := by
  have h := (RCLike.reCLM (K := ℂ)).hasSum (lp.hasSum_inner (𝕜 := ℂ) y y)
  have h' : HasSum (fun i : ι ↦ ‖y i‖ ^ 2) (RCLike.re ⟪y, y⟫_ℂ) :=
    h.congr_fun fun i ↦ norm_sq_eq_re_inner (𝕜 := ℂ) (y i)
  rwa [← norm_sq_eq_re_inner (𝕜 := ℂ) y] at h'

private lemma hasSum_weightedShift_pow_norm_sq (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (∏ j ∈ Finset.range n, ‖w (k + j)‖ ^ 2) * ‖x k‖ ^ 2)
      (‖(weightedShift w hw ^ n) x‖ ^ 2) := by
  have h0 := (hasSum_nat_add_iff' n).mpr (hasSum_norm_sq_lp ((weightedShift w hw ^ n) x))
  have hinit : ∑ i ∈ Finset.range n, ‖(weightedShift w hw ^ n) x i‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [weightedShift_pow_apply_of_lt w hw x (Finset.mem_range.mp hi), _root_.norm_zero, sq,
        zero_mul]
  rw [hinit, sub_zero] at h0
  refine h0.congr_fun fun k ↦ ?_
  rw [weightedShift_pow_apply_add, norm_mul, mul_pow, norm_prod]
  congr 1
  rw [Finset.prod_pow]

private lemma hasSum_weightedShift_norm_sq (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun k : ℕ ↦ ‖w k‖ ^ 2 * ‖x k‖ ^ 2) (‖weightedShift w hw x‖ ^ 2) := by
  simpa using hasSum_weightedShift_pow_norm_sq w hw x 1

private lemma hasSum_adjoint_weightedShift_norm_sq (w : ℕ → ℂ)
    (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    HasSum (fun k : ℕ ↦ ‖w k‖ ^ 2 * ‖x (k + 1)‖ ^ 2)
      (‖(weightedShift w hw).adjoint x‖ ^ 2) := by
  refine (hasSum_norm_sq_lp ((weightedShift w hw).adjoint x)).congr_fun fun k ↦ ?_
  rw [adjoint_weightedShift_apply, norm_mul, norm_star, mul_pow]

/-- **Hyponormality characterization of unilateral weighted shifts**: `weightedShift w hw` is
hyponormal if and only if the modulus sequence `k ↦ ‖w k‖` is nondecreasing. -/
theorem isHyponormal_weightedShift_iff (w : ℕ → ℂ) (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) :
    (weightedShift w hw).IsHyponormal ↔ Monotone (fun k ↦ ‖w k‖) := by
  rw [ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le]
  constructor
  · intro h
    refine monotone_nat_of_le_succ fun k ↦ ?_
    have hk := h (lp.single 2 (k + 1) (1 : ℂ))
    rw [adjoint_weightedShift_single_succ, weightedShift_single, mul_one, mul_one,
      lp.norm_single (by norm_num), lp.norm_single (by norm_num), norm_star] at hk
    exact hk
  · intro hmono x
    have hadj := hasSum_adjoint_weightedShift_norm_sq w hw x
    have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_weightedShift_norm_sq w hw x)
    rw [Finset.sum_range_one] at hshift
    have hle : ‖(weightedShift w hw).adjoint x‖ ^ 2 ≤
        ‖weightedShift w hw x‖ ^ 2 - ‖w 0‖ ^ 2 * ‖x 0‖ ^ 2 :=
      hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hmono (Nat.le_succ k)) 2) (sq_nonneg _)) hadj hshift
    have h0 : 0 ≤ ‖w 0‖ ^ 2 * ‖x 0‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- For a nonnegative real weight sequence `w : ℕ → ℝ`, `weightedShift` is hyponormal if and only
if `w` is monotone. -/
theorem isHyponormal_weightedShift_ofReal_iff {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k)
    (hw : BddAbove (Set.range fun k ↦ ‖(w k : ℂ)‖)) :
    (weightedShift (fun k ↦ (w k : ℂ)) hw).IsHyponormal ↔ Monotone w := by
  rw [isHyponormal_weightedShift_iff]
  have heq : (fun k ↦ ‖(w k : ℂ)‖) = w := by
    ext k
    rw [Complex.norm_real, Real.norm_of_nonneg (hw0 k)]
  rw [heq]

/-- Operator norm of an eventually-unit contractive unilateral weighted shift equals `1`. -/
theorem norm_weightedShift_eq_one_of_norm_le_one {w : ℕ → ℂ}
    (hle : ∀ k, ‖w k‖ ≤ 1) (hev : ∃ κ : ℕ, ∀ k ≥ κ, ‖w k‖ = 1)
    (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) :
    ‖weightedShift w hw‖ = 1 := by
  rw [norm_weightedShift]
  refine le_antisymm (Real.iSup_le hle zero_le_one) ?_
  obtain ⟨κ, hκ⟩ := hev
  exact (hκ κ le_rfl).symm.trans_le (le_ciSup hw κ)

/-- Every power of an eventually-unit contractive unilateral weighted shift has norm `1`. -/
theorem norm_weightedShift_pow_eq_one_of_norm_le_one {w : ℕ → ℂ}
    (hle : ∀ k, ‖w k‖ ≤ 1) (hev : ∃ κ : ℕ, ∀ k ≥ κ, ‖w k‖ = 1)
    (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) (n : ℕ) :
    ‖weightedShift w hw ^ n‖ = 1 := by
  let _ : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := nontrivial_lp_nat
  have hnorm1 : ‖weightedShift w hw‖ = 1 := norm_weightedShift_eq_one_of_norm_le_one hle hev hw
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' (weightedShift w hw) (Nat.pos_of_ne_zero hn)).trans
        (by rw [hnorm1, one_pow])
  · obtain ⟨κ, hκ⟩ := hev
    have hprod : ‖∏ j ∈ Finset.range n, w (κ + j)‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun j _ ↦ hκ (κ + j) (Nat.le_add_right κ j)
    have happ := (weightedShift w hw ^ n).le_opNorm (lp.single 2 κ 1)
    rw [weightedShift_pow_single, mul_one, lp.norm_single (by norm_num), hprod,
      lp.norm_single (by norm_num), norm_one, mul_one] at happ
    exact happ

/-- Any contractive unilateral weighted shift with eventually-unit modulus weights is normaloid
with operator norm `1`, unit power norms, and spectral radius `1`. -/
theorem isNormaloid_weightedShift_of_norm_le_one_of_eventually_one {w : ℕ → ℂ}
    (hle : ∀ k, ‖w k‖ ≤ 1) (hev : ∃ κ : ℕ, ∀ k ≥ κ, ‖w k‖ = 1)
    (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) :
    ‖weightedShift w hw‖ = 1 ∧
      (∀ n : ℕ, ‖weightedShift w hw ^ n‖ = 1) ∧
      (weightedShift w hw).IsNormaloid ∧
      spectralRadius ℂ (weightedShift w hw) = 1 := by
  have h1 := norm_weightedShift_eq_one_of_norm_le_one hle hev hw
  have hpow := norm_weightedShift_pow_eq_one_of_norm_le_one hle hev hw
  have hnorm : (weightedShift w hw).IsNormaloid := by
    rw [ContinuousLinearMap.isNormaloid_iff]
    intro k _
    rw [hpow k, h1, one_pow]
  have hrad : spectralRadius ℂ (weightedShift w hw) = 1 := by
    rw [(ContinuousLinearMap.isNormaloid_iff_spectralRadius_eq_nnnorm
      (weightedShift w hw)).mp hnorm]
    exact_mod_cast (Subtype.ext (by simp [nnNorm, h1]))
  exact ⟨h1, hpow, hnorm, hrad⟩

/-- For a nonnegative real sequence `w : ℕ → ℝ` bounded above by `1` and eventually equal to `1`,
`weightedShift` has operator norm `1`, all powers of norm `1`, is normaloid, and has spectral
radius `1`. -/
theorem isNormaloid_weightedShift_of_le_one_of_eventually_one {w : ℕ → ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1) (hev : ∃ κ : ℕ, ∀ k ≥ κ, w k = 1)
    (hw : BddAbove (Set.range fun k ↦ ‖(w k : ℂ)‖)) :
    ‖weightedShift (fun k ↦ (w k : ℂ)) hw‖ = 1 ∧
      (∀ n : ℕ, ‖weightedShift (fun k ↦ (w k : ℂ)) hw ^ n‖ = 1) ∧
      (weightedShift (fun k ↦ (w k : ℂ)) hw).IsNormaloid ∧
      spectralRadius ℂ (weightedShift (fun k ↦ (w k : ℂ)) hw) = 1 := by
  refine isNormaloid_weightedShift_of_norm_le_one_of_eventually_one (fun k ↦ ?_) ?_ hw
  · rw [Complex.norm_real, Real.norm_of_nonneg (hw0 k)]
    exact hw1 k
  · obtain ⟨κ, hκ⟩ := hev
    refine ⟨κ, fun k hk ↦ ?_⟩
    rw [hκ k hk, Complex.ofReal_one, norm_one]

end HyponormalAndNormaloid

/-! ### Section 3: Unitary Decomposition of Powers `(weightedShift w hw) ^ n` -/

section PowerDecomposition

private def residueNatEquiv {n : ℕ} (hn : 1 ≤ n) : Fin n × ℕ ≃ ℕ where
  toFun p := p.1.1 + p.2 * n
  invFun m := (⟨m % n, Nat.mod_lt m hn⟩, m / n)
  left_inv p := by
    ext
    · dsimp
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.2]
    · dsimp
      rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.1.2, zero_add]
  right_inv m := by
    dsimp
    exact Nat.mod_add_div' m n

private lemma memℓp_residueSlice {n : ℕ} (hn : 1 ≤ n) (x : lp (fun _ : ℕ ↦ ℂ) 2) (r : Fin n) :
    Memℓp (fun k : ℕ ↦ x (r.1 + k * n)) 2 := by
  have hinj : Set.InjOn (fun k : ℕ ↦ r.1 + k * n) Set.univ := fun a _ b _ h ↦ by
    have hm : a * n = b * n := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_right hn hm
  have h := (lp.memℓp x).indicator_comp hinj
  rwa [Set.indicator_univ] at h

private lemma memℓp_residueAssemble {n : ℕ} (hn : 1 ≤ n)
    (f : PiLp 2 (fun _ : Fin n ↦ lp (fun _ : ℕ ↦ ℂ) 2)) :
    Memℓp (fun m : ℕ ↦ f ⟨m % n, Nat.mod_lt m hn⟩ (m / n)) 2 := by
  refine memℓp_gen ?_
  have hsum_r : ∀ r : Fin n,
      Summable (fun p : Fin n × ℕ ↦ if p.1 = r then ‖f r p.2‖ ^ 2 else 0) := fun r ↦ by
    have hr : Summable (fun k : ℕ ↦ ‖f r k‖ ^ 2) := (hasSum_norm_sq_lp (f r)).summable
    let emb : ℕ → Fin n × ℕ := fun k ↦ (r, k)
    have hemb : Function.Injective emb := fun _ _ h ↦ congrArg Prod.snd h
    have hr' : Summable ((fun p : Fin n × ℕ ↦ if p.1 = r then ‖f r p.2‖ ^ 2 else 0) ∘ emb) :=
      hr.congr fun k ↦ by simp [emb]
    refine (hemb.summable_iff ?_).mp hr'
    rintro ⟨r', k⟩ hp
    have hne : r' ≠ r := fun h ↦ hp ⟨k, Prod.ext h.symm rfl⟩
    simp [hne]
  have hsum_prod : Summable (fun p : Fin n × ℕ ↦ ‖f p.1 p.2‖ ^ 2) := by
    have hfin := summable_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin n))) ↦ hsum_r r
    refine hfin.congr fun p ↦ ?_
    simp
  have hpull := ((residueNatEquiv hn).symm.summable_iff).mpr hsum_prod
  refine hpull.congr fun m ↦ ?_
  simp [residueNatEquiv]

/-- **Unitary residue-class decomposition** of `lp (fun _ : ℕ ↦ ℂ) 2` into the `n`-fold `ℓ²`
direct sum `PiLp 2 (fun _ : Fin n ↦ lp (fun _ : ℕ ↦ ℂ) 2)` along `m = r + k * n` (`1 ≤ n`). -/
def modPiLpEquiv {n : ℕ} (hn : 1 ≤ n) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n ↦ lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun x := WithLp.toLp 2 (fun r ↦ ⟨fun k ↦ x (r.1 + k * n), memℓp_residueSlice hn x r⟩)
  invFun f := ⟨fun m ↦ f ⟨m % n, Nat.mod_lt m hn⟩ (m / n), memℓp_residueAssemble hn f⟩
  left_inv x := by
    ext m
    change x (m % n + m / n * n) = x m
    rw [Nat.mod_add_div']
  right_inv f := by
    ext r k
    change f ⟨(r.1 + k * n) % n, _⟩ ((r.1 + k * n) / n) = f r k
    have hmod : (r.1 + k * n) % n = r.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
    have hdiv : (r.1 + k * n) / n = k := by
      rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt r.2, zero_add]
    have hfin : (⟨(r.1 + k * n) % n, Nat.mod_lt _ hn⟩ : Fin n) = r := Fin.ext hmod
    rw [hfin, hdiv]
  map_add' _ _ := by ext r k; rfl
  map_smul' _ _ := by ext r k; rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    let y : PiLp 2 (fun _ : Fin n ↦ lp (fun _ : ℕ ↦ ℂ) 2) :=
      WithLp.toLp 2 (fun r ↦ ⟨fun k ↦ x (r.1 + k * n), memℓp_residueSlice hn x r⟩)
    change ‖y‖ ^ 2 = ‖x‖ ^ 2
    have hy_norm : ‖y‖ ^ 2 = ∑ r : Fin n, ‖y r‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) y, PiLp.inner_apply, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (norm_sq_eq_re_inner (𝕜 := ℂ) (y r)).symm
    have hx_prod : HasSum (fun p : Fin n × ℕ ↦ ‖x (p.1.1 + p.2 * n)‖ ^ 2) (‖x‖ ^ 2) :=
      ((residueNatEquiv hn).hasSum_iff).mpr (hasSum_norm_sq_lp x)
    have hsum_r : ∀ r : Fin n,
        HasSum (fun p : Fin n × ℕ ↦ if p.1 = r then ‖y r p.2‖ ^ 2 else 0) (‖y r‖ ^ 2) :=
      fun r ↦ by
        have hr : HasSum (fun k : ℕ ↦ ‖y r k‖ ^ 2) (‖y r‖ ^ 2) := hasSum_norm_sq_lp (y r)
        let emb : ℕ → Fin n × ℕ := fun k ↦ (r, k)
        have hemb : Function.Injective emb := fun _ _ h ↦ congrArg Prod.snd h
        have hr' : HasSum ((fun p : Fin n × ℕ ↦ if p.1 = r then ‖y r p.2‖ ^ 2 else 0) ∘ emb)
            (‖y r‖ ^ 2) :=
          hr.congr_fun fun k ↦ by simp [emb]
        refine (hemb.hasSum_iff ?_).mp hr'
        rintro ⟨r', k⟩ hp
        have hne : r' ≠ r := fun h ↦ hp ⟨k, Prod.ext h.symm rfl⟩
        simp [hne]
    have hy_prod : HasSum (fun p : Fin n × ℕ ↦ ‖x (p.1.1 + p.2 * n)‖ ^ 2)
        (∑ r : Fin n, ‖y r‖ ^ 2) := by
      have hfin := hasSum_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin n))) ↦ hsum_r r
      refine hfin.congr_fun fun p ↦ ?_
      simp [y]
    rw [hy_norm, hy_prod.unique hx_prod]

@[simp, grind =]
theorem modPiLpEquiv_apply {n : ℕ} (hn : 1 ≤ n) (x : lp (fun _ : ℕ ↦ ℂ) 2) (r : Fin n) (k : ℕ) :
    modPiLpEquiv hn x r k = x (r.1 + k * n) := by
  rfl

@[simp, grind =]
theorem modPiLpEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n)
    (f : PiLp 2 (fun _ : Fin n ↦ lp (fun _ : ℕ ↦ ℂ) 2)) (m : ℕ) :
    (modPiLpEquiv hn).symm f m = f ⟨m % n, Nat.mod_lt m hn⟩ (m / n) := by
  rfl

/-- Boundedness of the `n`-block product weights `k ↦ ∏ j ∈ range n, w (r + k * n + j)`. -/
theorem bddAbove_prod_range_weight {w : ℕ → ℂ} (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    (n : ℕ) (r : Fin n) :
    BddAbove (Set.range fun k ↦ ‖∏ j ∈ Finset.range n, w (r.1 + k * n + j)‖) := by
  let M : ℝ := ⨆ m, ‖w m‖
  have hM0 : 0 ≤ M := (norm_nonneg (w 0)).trans (le_ciSup hw 0)
  refine ⟨M ^ n, ?_⟩
  rintro _ ⟨k, rfl⟩
  dsimp only
  rw [norm_prod]
  have hprod : ∀ m : ℕ, ∏ j ∈ Finset.range m, ‖w (r.1 + k * n + j)‖ ≤ M ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (le_ciSup hw _) (norm_nonneg _) (pow_nonneg hM0 m)
  exact hprod n

/-- **Unitary conjugation of `(weightedShift w hw) ^ n`** (`1 ≤ n`) into the `PiLp` direct sum of
`n` unilateral weighted shifts with block-product weights. -/
theorem weightedShift_pow_conj_equiv {w : ℕ → ℂ} (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    {n : ℕ} (hn : 1 ≤ n) :
    (modPiLpEquiv hn).toLinearIsometry.toContinuousLinearMap.comp
        ((weightedShift w hw ^ n).comp
          (modPiLpEquiv hn).symm.toLinearIsometry.toContinuousLinearMap) =
      (ContinuousLinearEquiv.toContinuousLinearMap
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ lp (fun _ : ℕ ↦ ℂ) 2)).symm).comp
        (ContinuousLinearMap.pi fun r : Fin n ↦
          (weightedShift (fun k ↦ ∏ j ∈ Finset.range n, w (r.1 + k * n + j))
            (bddAbove_prod_range_weight hw n r)).comp
            (PiLp.proj 2 (β := fun _ : Fin n ↦ lp (fun _ : ℕ ↦ ℂ) 2) r)) := by
  ext f r k
  let x : lp (fun _ : ℕ ↦ ℂ) 2 := (modPiLpEquiv hn).symm f
  have hfx : modPiLpEquiv hn x = f := (modPiLpEquiv hn).apply_symm_apply f
  change modPiLpEquiv hn ((weightedShift w hw ^ n) x) r k =
    weightedShift (fun m ↦ ∏ j ∈ Finset.range n, w (r.1 + m * n + j))
      (bddAbove_prod_range_weight hw n r) (f r) k
  rw [← hfx, modPiLpEquiv_apply]
  rcases k with _ | m
  · rw [Nat.zero_mul, add_zero, weightedShift_pow_apply_of_lt w hw x r.2,
      weightedShift_apply_zero]
  · rw [weightedShift_apply_succ, modPiLpEquiv_apply,
      show r.1 + (m + 1) * n = (r.1 + m * n) + n by ring,
      weightedShift_pow_apply_add]

private lemma isSubnormal_of_unitary_intertwine {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂}
    (hB : B.IsSubnormal)
    (hinter : U.toLinearIsometry.toContinuousLinearMap.comp A =
      B.comp U.toLinearIsometry.toContinuousLinearMap) :
    A.IsSubnormal := by
  obtain ⟨K, _, _, _, j, N, hN⟩ := (ContinuousLinearMap.isSubnormal_iff B).mp hB
  refine ContinuousLinearMap.IsSubnormal.of_isNormalExtension
    (ι' := j.comp U.toLinearIsometry) (N' := N) ⟨hN.isStarNormal, fun x ↦ ?_⟩
  have hx := DFunLike.congr_fun hinter x
  change U (A x) = B (U x) at hx
  change N (j (U x)) = j (U (A x))
  rw [hN.apply_isometry (U x), hx]

/-- **Subnormality of powers of unilateral weighted shifts**: for `1 ≤ n`, `(weightedShift w hw)^n`
is subnormal if and only if each of its `n` arithmetic-progression block shifts is subnormal. -/
theorem isSubnormal_weightedShift_pow_iff {w : ℕ → ℂ} (hw : BddAbove (Set.range fun k ↦ ‖w k‖))
    {n : ℕ} (hn : 1 ≤ n) :
    (weightedShift w hw ^ n).IsSubnormal ↔
      ∀ r : Fin n,
        (weightedShift (fun k ↦ ∏ j ∈ Finset.range n, w (r.1 + k * n + j))
          (bddAbove_prod_range_weight hw n r)).IsSubnormal := by
  let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
  let T_blk : Fin n → H₀ →L[ℂ] H₀ := fun r ↦
    weightedShift (fun k ↦ ∏ j ∈ Finset.range n, w (r.1 + k * n + j))
      (bddAbove_prod_range_weight hw n r)
  let D : PiLp 2 (fun _ : Fin n ↦ H₀) →L[ℂ] PiLp 2 (fun _ : Fin n ↦ H₀) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ H₀)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun r : Fin n ↦
        (T_blk r).comp (PiLp.proj 2 (β := fun _ : Fin n ↦ H₀) r))
  have hconj := weightedShift_pow_conj_equiv hw hn
  have hinter_UD : (modPiLpEquiv hn).toLinearIsometry.toContinuousLinearMap.comp
      (weightedShift w hw ^ n) =
      D.comp (modPiLpEquiv hn).toLinearIsometry.toContinuousLinearMap := by
    ext x r k
    have happ := DFunLike.congr_fun hconj (modPiLpEquiv hn x)
    have hsymm : (modPiLpEquiv hn).symm (modPiLpEquiv hn x) = x :=
      (modPiLpEquiv hn).symm_apply_apply x
    have h1 := congrArg (fun g : PiLp 2 (fun _ : Fin n ↦ H₀) ↦ (g.ofLp r : H₀) k) happ
    simpa [D, T_blk, hsymm] using h1
  constructor
  · intro hpow r₀
    have hD : D.IsSubnormal := by
      refine isSubnormal_of_unitary_intertwine (modPiLpEquiv hn).symm hpow ?_
      ext f m
      have happ := DFunLike.congr_fun hconj f
      have h1 := congrArg (fun g ↦ (modPiLpEquiv hn).symm g m) happ
      simpa [D, T_blk] using h1.symm
    obtain ⟨K, _, _, _, j, N, hN⟩ := (ContinuousLinearMap.isSubnormal_iff D).mp hD
    let ι_lin : H₀ →ₗ[ℂ] PiLp 2 (fun _ : Fin n ↦ H₀) :=
      { toFun := fun y ↦ WithLp.toLp 2 (Pi.single r₀ y)
        map_add' := fun y₁ y₂ ↦ by
          ext r; by_cases hr : r = r₀ <;> simp [hr]
        map_smul' := fun c y ↦ by
          ext r; by_cases hr : r = r₀ <;> simp [hr] }
    have hι_norm : ∀ y : H₀, ‖ι_lin y‖ = ‖y‖ := fun y ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) (ι_lin y), PiLp.inner_apply, map_sum,
        Finset.sum_eq_single r₀]
      · change RCLike.re ⟪(Pi.single r₀ y : Fin n → H₀) r₀,
          (Pi.single r₀ y : Fin n → H₀) r₀⟫_ℂ = ‖y‖ ^ 2
        rw [Pi.single_eq_same, ← norm_sq_eq_re_inner (𝕜 := ℂ) y]
      · intro r _ hr
        change RCLike.re ⟪(Pi.single r₀ y : Fin n → H₀) r,
          (Pi.single r₀ y : Fin n → H₀) r⟫_ℂ = 0
        rw [Pi.single_eq_of_ne hr, inner_zero_left, map_zero]
      · intro h; exact False.elim (h (Finset.mem_univ r₀))
    let ι : H₀ →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n ↦ H₀) := ⟨ι_lin, hι_norm⟩
    have hDι : D.comp ι.toContinuousLinearMap = ι.toContinuousLinearMap.comp (T_blk r₀) := by
      ext y r k
      by_cases hr : r = r₀
      · subst hr
        change T_blk r ((Pi.single r y : Fin n → H₀) r) k =
          (Pi.single r (T_blk r y) : Fin n → H₀) r k
        simp
      · change T_blk r ((Pi.single r₀ y : Fin n → H₀) r) k =
          (Pi.single r₀ (T_blk r₀ y) : Fin n → H₀) r k
        rw [Pi.single_eq_of_ne hr, Pi.single_eq_of_ne hr, map_zero]
    refine (ContinuousLinearMap.isSubnormal_iff _).mpr
      ⟨K, inferInstance, inferInstance, inferInstance, j.comp ι, N, hN.isStarNormal, fun y ↦ ?_⟩
    have hy := DFunLike.congr_fun hDι y
    change D (ι y) = ι (T_blk r₀ y) at hy
    change N (j (ι y)) = j (ι (T_blk r₀ y))
    rw [hN.apply_isometry (ι y), hy]
  · intro hall
    exact isSubnormal_of_unitary_intertwine (modPiLpEquiv hn)
      (ContinuousLinearMap.isSubnormal_piLp hall) hinter_UD

end PowerDecomposition

/-! ### Section 4: Stampfli's Subnormality Theorems for Eventually-Unit Weighted Shifts -/

section StampfliTheorems

private lemma memℓp_int_add_one (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun m : ℤ ↦ f (m + 1)) 2 := by
  have h := (lp.memℓp f).indicator_comp (s := Set.univ) (g := fun m : ℤ ↦ m + 1)
    fun _ _ _ _ h ↦ add_right_cancel h
  rwa [Set.indicator_univ] at h

private lemma memℓp_int_sub_one (f : lp (fun _ : ℤ ↦ ℂ) 2) :
    Memℓp (fun m : ℤ ↦ f (m - 1)) 2 := by
  have h := (lp.memℓp f).indicator_comp (s := Set.univ) (g := fun m : ℤ ↦ m - 1)
    fun _ _ _ _ h ↦ sub_left_inj.mp h
  rwa [Set.indicator_univ] at h

private def bilateralRightShift : lp (fun _ : ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun f ↦ ⟨fun m ↦ f (m - 1), memℓp_int_sub_one f⟩
      invFun := fun f ↦ ⟨fun m ↦ f (m + 1), memℓp_int_add_one f⟩
      left_inv := fun f ↦ by ext m; simp
      right_inv := fun f ↦ by ext m; simp
      map_add' := fun _ _ ↦ by ext m; rfl
      map_smul' := fun _ _ ↦ by ext m; rfl }
    (fun f ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun m : ℤ ↦ m - 1) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      fun m ↦ by simp)
    (fun f ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun m : ℤ ↦ m + 1) (fun _ _ _ _ h ↦ add_right_cancel h)
      fun m ↦ by simp)

private lemma isStarNormal_bilateralRightShift :
    IsStarNormal bilateralRightShift.toLinearIsometry.toContinuousLinearMap := by
  let S := bilateralRightShift.toLinearIsometry.toContinuousLinearMap
  let S_inv := bilateralRightShift.symm.toLinearIsometry.toContinuousLinearMap
  have hadj : S.adjoint = S_inv := by
    symm
    refine (ContinuousLinearMap.eq_adjoint_iff S_inv S).mpr fun x y ↦ ?_
    change ⟪bilateralRightShift.symm x, y⟫_ℂ = ⟪x, bilateralRightShift y⟫_ℂ
    rw [← inner_conj_symm, ← bilateralRightShift.inner_map_eq_flip y x, inner_conj_symm]
  rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint, hadj]
  intro x
  change ‖bilateralRightShift x‖ = ‖bilateralRightShift.symm x‖
  rw [bilateralRightShift.norm_map, bilateralRightShift.symm.norm_map]

private lemma memℓp_posTailExtend (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun m : ℤ ↦ if 1 ≤ m then x m.toNat else 0) 2 := by
  have hinj : Set.InjOn Int.toNat {m : ℤ | 1 ≤ m} := fun a ha b hb hab ↦ by
    simp only [Set.mem_ofPred_eq] at ha hb
    omega
  convert (lp.memℓp x).indicator_comp hinj using 1
  ext m
  simp [Set.indicator]

/-- Complex-weight version of Stampfli's head-weight criterion: the unilateral shift with weights
`(c, 1, 1, 1, …)` is subnormal if and only if `‖c‖ ≤ 1`. -/
theorem isSubnormal_weightedShift_head_ones_complex_iff (c : ℂ)
    (hw : BddAbove (Set.range fun k ↦ ‖if k = 0 then c else (1 : ℂ)‖)) :
    (weightedShift (fun k ↦ if k = 0 then c else 1) hw).IsSubnormal ↔ ‖c‖ ≤ 1 := by
  constructor
  · intro hsub
    have hmono := (isHyponormal_weightedShift_iff _ hw).mp hsub.isHyponormal
    simpa using hmono (Nat.zero_le 1)
  · intro hc
    let Lℤ := lp (fun _ : ℤ ↦ ℂ) 2
    let K := WithLp 2 (Lℤ × ℂ)
    let S : Lℤ →L[ℂ] Lℤ := bilateralRightShift.toLinearIsometry.toContinuousLinearMap
    let N : K →L[ℂ] K :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ Lℤ ℂ).symm.toContinuousLinearMap.comp
        ((S.comp (WithLp.fstL 2 ℂ Lℤ ℂ)).prod 0)
    let N_adj : K →L[ℂ] K :=
      (WithLp.prodContinuousLinearEquiv 2 ℂ Lℤ ℂ).symm.toContinuousLinearMap.comp
        ((S.adjoint.comp (WithLp.fstL 2 ℂ Lℤ ℂ)).prod 0)
    have hN_adj : N.adjoint = N_adj := by
      symm
      refine (ContinuousLinearMap.eq_adjoint_iff N_adj N).mpr fun z₁ z₂ ↦ ?_
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      change ⟪S.adjoint z₁.fst, z₂.fst⟫_ℂ + ⟪(0 : ℂ), z₂.snd⟫_ℂ =
        ⟪z₁.fst, S z₂.fst⟫_ℂ + ⟪z₁.snd, (0 : ℂ)⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, inner_zero_right]
    have hN_normal : IsStarNormal N := by
      rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint, hN_adj]
      intro z
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) (N z), norm_sq_eq_re_inner (𝕜 := ℂ) (N_adj z),
        WithLp.prod_inner_apply, WithLp.prod_inner_apply]
      change RCLike.re (⟪S z.fst, S z.fst⟫_ℂ + ⟪(0 : ℂ), (0 : ℂ)⟫_ℂ) =
        RCLike.re (⟪S.adjoint z.fst, S.adjoint z.fst⟫_ℂ + ⟪(0 : ℂ), (0 : ℂ)⟫_ℂ)
      rw [inner_zero_left, add_zero, add_zero, ← norm_sq_eq_re_inner (𝕜 := ℂ) (S z.fst),
        ← norm_sq_eq_re_inner (𝕜 := ℂ) (S.adjoint z.fst),
        ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp isStarNormal_bilateralRightShift
          z.fst]
    let g₁ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] Lℤ :=
      { toFun := fun x ↦ ⟨fun m : ℤ ↦ if 1 ≤ m then x m.toNat else 0, memℓp_posTailExtend x⟩
        map_add' := fun x y ↦ by
          ext m
          change (if 1 ≤ m then (x + y) m.toNat else 0) =
            (if 1 ≤ m then x m.toNat else 0) + (if 1 ≤ m then y m.toNat else 0)
          split_ifs <;> simp
        map_smul' := fun a x ↦ by
          ext m
          change (if 1 ≤ m then (a • x) m.toNat else 0) =
            a • (if 1 ≤ m then x m.toNat else 0)
          split_ifs <;> simp }
    let g : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] Lℤ :=
      g₁ + (lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ ℂ) 2 0).toLinearMap.comp
        ((LinearMap.mulLeft ℂ c).comp (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).toLinearMap)
    let s : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
    have hs_sq : s ^ 2 = 1 - ‖c‖ ^ 2 :=
      Real.sq_sqrt (by nlinarith [norm_nonneg c])
    let j_lin : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] K :=
      (WithLp.linearEquiv 2 ℂ (Lℤ × ℂ)).symm.toLinearMap.comp
        (g.prod ((LinearMap.mulLeft ℂ (s : ℂ)).comp
          (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).toLinearMap))
    have hg₁_norm : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, ‖g₁ x‖ ^ 2 = ‖x‖ ^ 2 - ‖x 0‖ ^ 2 := fun x ↦ by
      have hg₁_sum : HasSum (fun k : ℕ ↦ ‖x (k + 1)‖ ^ 2) (‖g₁ x‖ ^ 2) := by
        let emb : ℕ → ℤ := fun k ↦ ((k + 1 : ℕ) : ℤ)
        have hemb : Function.Injective emb := fun a b h ↦ by
          dsimp [emb] at h; omega
        have hpull : HasSum ((fun m : ℤ ↦ ‖(g₁ x) m‖ ^ 2) ∘ emb) (‖g₁ x‖ ^ 2) := by
          refine (hemb.hasSum_iff ?_).mpr (hasSum_norm_sq_lp (g₁ x))
          intro m hm
          have hlt : ¬ (1 ≤ m) := fun h1 ↦ hm ⟨(m - 1).toNat, by dsimp [emb]; omega⟩
          change ‖if 1 ≤ m then x m.toNat else 0‖ ^ 2 = 0
          simp [hlt]
        refine hpull.congr_fun fun k ↦ ?_
        change ‖x (k + 1)‖ ^ 2 =
          ‖(if (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) then x ((k + 1 : ℕ) : ℤ).toNat else 0)‖ ^ 2
        have hk1 : (1 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by omega
        have htn : ((k + 1 : ℕ) : ℤ).toNat = k + 1 := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h), htn]
      have hx_sum : HasSum (fun k : ℕ ↦ ‖x (k + 1)‖ ^ 2) (‖x‖ ^ 2 - ‖x 0‖ ^ 2) := by
        have h := (hasSum_nat_add_iff' 1).mpr (hasSum_norm_sq_lp x)
        rwa [Finset.sum_range_one] at h
      exact hg₁_sum.unique hx_sum
    have hj_norm : ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, ‖j_lin x‖ = ‖x‖ := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) (j_lin x), WithLp.prod_inner_apply]
      let g₀ : Lℤ := lp.single 2 (0 : ℤ) (c * x 0)
      have hg_eq : (j_lin x).ofLp.1 = g₁ x + g₀ := rfl
      have horth : ⟪g₁ x, g₀⟫_ℂ = 0 := by
        rw [lp.inner_single_right]
        change ⟪if (1 : ℤ) ≤ 0 then x (0 : ℤ).toNat else 0, c * x 0⟫_ℂ = 0
        simp
      have horth' : ⟪g₀, g₁ x⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
      have hg_norm : RCLike.re ⟪(j_lin x).ofLp.1, (j_lin x).ofLp.1⟫_ℂ =
          ‖g₁ x‖ ^ 2 + ‖c‖ ^ 2 * ‖x 0‖ ^ 2 := by
        rw [hg_eq, inner_add_left, inner_add_right, inner_add_right, horth, horth', add_zero,
          zero_add, map_add, ← norm_sq_eq_re_inner (𝕜 := ℂ) (g₁ x),
          ← norm_sq_eq_re_inner (𝕜 := ℂ) g₀, lp.norm_single (by norm_num), norm_mul, mul_pow]
      have hsnd_norm : RCLike.re ⟪(j_lin x).ofLp.2, (j_lin x).ofLp.2⟫_ℂ = s ^ 2 * ‖x 0‖ ^ 2 := by
        rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
        change ‖(s : ℂ) * x 0‖ ^ 2 = s ^ 2 * ‖x 0‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [map_add, hg_norm, hsnd_norm, hg₁_norm x, hs_sq]
      ring
    let j : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] K := ⟨j_lin, hj_norm⟩
    let T := weightedShift (fun k ↦ if k = 0 then c else 1) hw
    have hinter : N.comp j.toContinuousLinearMap = j.toContinuousLinearMap.comp T := by
      ext x
      apply WithLp.ofLp_injective 2
      ext1
      · ext m
        change (g x) (m - 1) = (g (T x)) m
        have hg_app : ∀ (y : lp (fun _ : ℕ ↦ ℂ) 2) (z : ℤ),
            g y z = (if 1 ≤ z then y z.toNat else 0) +
              Pi.single (M := fun _ : ℤ ↦ ℂ) 0 (c * y 0) z := fun y z ↦ by
          let g₀ : Lℤ := lp.single 2 (0 : ℤ) (c * y 0)
          have hg_def : g y = g₁ y + g₀ := rfl
          rw [hg_def, lp.coeFn_add, Pi.add_apply]
          change (if 1 ≤ z then y z.toNat else 0) + g₀ z = _
          dsimp only [g₀]
          rw [lp.single_apply]
        rw [hg_app, hg_app]
        rcases lt_trichotomy m 1 with hm | rfl | hm
        · have hm1 : ¬ (1 ≤ m - 1) := by omega
          have hm0 : m - 1 ≠ 0 := by omega
          have hnm : ¬ (1 ≤ m) := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1), Pi.single_eq_of_ne hm0,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnm), zero_add, zero_add]
          by_cases hz : m = 0
          · subst hz
            rw [Pi.single_eq_same, weightedShift_apply_zero, mul_zero]
          · rw [Pi.single_eq_of_ne hz]
        · norm_num
          rw [show (1 : ℤ).toNat = 0 + 1 by rfl, weightedShift_apply_succ]
          simp
        · have hm1 : 1 ≤ m - 1 := by omega
          have hm0 : m - 1 ≠ 0 := by omega
          have hm_ge : 1 ≤ m := by omega
          have hm_ne0 : m ≠ 0 := by omega
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm1 h), Pi.single_eq_of_ne hm0, add_zero,
            ite_eq_left_iff.mpr (fun h ↦ absurd hm_ge h), Pi.single_eq_of_ne hm_ne0, add_zero]
          have hnat : m.toNat = (m - 1).toNat + 1 := by omega
          have hk0 : (m - 1).toNat ≠ 0 := by omega
          rw [hnat, weightedShift_apply_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), one_mul]
      · change (0 : ℂ) = (s : ℂ) * T x 0
        rw [weightedShift_apply_zero, mul_zero]
    exact (ContinuousLinearMap.isSubnormal_iff _).mpr
      ⟨K, inferInstance, inferInstance, inferInstance, j, N, hN_normal,
        fun x ↦ DFunLike.congr_fun hinter x⟩

/-- **Stampfli's subnormality criterion for `1`-step shifts**: for `0 < α`, the unilateral
weighted shift with weights `(α, 1, 1, 1, …)` is subnormal if and only if `α ≤ 1`. -/
theorem isSubnormal_weightedShift_head_ones_iff {α : ℝ} (hα : 0 < α)
    (hw : BddAbove (Set.range fun k ↦ ‖if k = 0 then (α : ℂ) else (1 : ℂ)‖)) :
    (weightedShift (fun k ↦ if k = 0 then (α : ℂ) else 1) hw).IsSubnormal ↔ α ≤ 1 := by
  rw [isSubnormal_weightedShift_head_ones_complex_iff (α : ℂ) hw, Complex.norm_real,
    Real.norm_of_nonneg hα.le]

/-- **Stampfli's non-subnormality theorem for complex tail-unit shifts**: if all weights are
nonzero, `‖w k‖ = 1` for `k > κ`, and `‖w j‖ ≠ 1` for some `1 ≤ j ≤ κ`, then `weightedShift w hw`
is not subnormal. -/
theorem not_isSubnormal_weightedShift_tail_norm_one {w : ℕ → ℂ} {κ : ℕ}
    (hnz : ∀ k, w k ≠ 0) (htail : ∀ k > κ, ‖w k‖ = 1)
    (hne : ∃ j, 1 ≤ j ∧ j ≤ κ ∧ ‖w j‖ ≠ 1)
    (hw : BddAbove (Set.range fun k ↦ ‖w k‖)) :
    ¬ (weightedShift w hw).IsSubnormal := by
  classical
  intro hsub
  obtain ⟨K, _, _, _, j, N, hN, hinter⟩ := (ContinuousLinearMap.isSubnormal_iff _).mp hsub
  let S : Finset ℕ := (Finset.Icc 1 κ).filter fun i ↦ ‖w i‖ ≠ 1
  have hS_ne : S.Nonempty := by
    obtain ⟨j₀, hj1, hj2, hjne⟩ := hne
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, hjne⟩⟩
  let m : ℕ := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
  obtain ⟨hm_Icc, hm_ne1⟩ := Finset.mem_filter.mp hm_mem
  obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm_Icc
  have hm_tail : ∀ i > m, ‖w i‖ = 1 := fun i hi ↦ by
    rcases le_or_gt i κ with hiκ | hiκ
    · by_contra hne'
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hiκ⟩, hne'⟩
      exact not_lt_of_ge (Finset.le_max' S i hiS) hi
    · exact htail i hiκ
  let T := weightedShift w hw
  have hpow_inter : ∀ n : ℕ, ∀ x : lp (fun _ : ℕ ↦ ℂ) 2, (N ^ n) (j x) = j ((T ^ n) x) := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hinter ((T ^ n) x)
      rw [pow_succ', mul_apply_eq_comp, ih, h1, pow_succ', mul_apply_eq_comp]
  let e := lp.single (E := fun _ : ℕ ↦ ℂ) 2 (m - 1) 1
  let u : K := j e
  let a : ℝ := ‖w (m - 1)‖ ^ 2
  let b : ℝ := ‖w m‖ ^ 2
  have ha_pos : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr (hnz (m - 1)))
  have hnorm_Nu : ∀ n : ℕ, ‖(N ^ n) u‖ ^ 2 = ∏ i ∈ Finset.range n, ‖w (m - 1 + i)‖ ^ 2 :=
    fun n ↦ by
      rw [show (N ^ n) u = j ((T ^ n) e) from hpow_inter n e, j.norm_map,
        weightedShift_pow_single, mul_one, lp.norm_single (by norm_num), norm_prod,
        Finset.prod_pow]
  have hγ1 : ‖N u‖ ^ 2 = a := by
    simpa [a] using hnorm_Nu 1
  have hγ2 : ‖(N ^ 2) u‖ ^ 2 = a * b := by
    rw [hnorm_Nu 2, Finset.prod_range_succ, Finset.prod_range_one, add_zero,
      Nat.sub_add_cancel hm1]
  have hγ3 : ‖(N ^ 3) u‖ ^ 2 = a * b := by
    rw [hnorm_Nu 3, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      add_zero, Nat.sub_add_cancel hm1, show m - 1 + 2 = m + 1 by omega,
      hm_tail (m + 1) (by omega), one_pow, mul_one]
  have hγ4 : ‖(N ^ 4) u‖ ^ 2 = a * b := by
    rw [hnorm_Nu 4, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one, add_zero, Nat.sub_add_cancel hm1, show m - 1 + 2 = m + 1 by omega,
      show m - 1 + 3 = m + 2 by omega, hm_tail (m + 1) (by omega), hm_tail (m + 2) (by omega),
      one_pow, mul_one, mul_one]
  have hN_comm : ∀ y : K, N (N.adjoint y) = N.adjoint (N y) := fun y ↦ by
    have h := hN.star_comm_self.eq
    rw [ContinuousLinearMap.star_eq_adjoint] at h
    exact (DFunLike.congr_fun h y).symm
  let x₁ : K := N.adjoint ((N ^ 3) u)
  let x₂ : K := (N ^ 2) u
  have hNN : ∀ y : K, N (N y) = (N ^ 2) y := fun y ↦ by
    rw [sq, mul_apply_eq_comp]
  have hNN2 : ∀ y : K, N ((N ^ 2) y) = (N ^ 3) y := fun y ↦ by
    rw [pow_succ' N 2, mul_apply_eq_comp]
  have hNN3 : ∀ y : K, N ((N ^ 3) y) = (N ^ 4) y := fun y ↦ by
    rw [pow_succ' N 3, mul_apply_eq_comp]
  have hx₁_sq : ‖x₁‖ ^ 2 = a * b := by
    change ‖N.adjoint ((N ^ 3) u)‖ ^ 2 = a * b
    rw [← ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hN ((N ^ 3) u), hNN3, hγ4]
  have hre_12 : RCLike.re ⟪x₁, x₂⟫_ℂ = a * b := by
    change RCLike.re ⟪N.adjoint ((N ^ 3) u), (N ^ 2) u⟫_ℂ = a * b
    rw [ContinuousLinearMap.adjoint_inner_left, hNN2, ← norm_sq_eq_re_inner (𝕜 := ℂ), hγ3]
  have hsub_sq : ‖x₁ - x₂‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hx₁_sq, hre_12, hγ2]
    ring
  have hx12 : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))
  let z : K := N.adjoint ((N ^ 2) u) - N u
  have hNz : N z = 0 := by
    change N (N.adjoint ((N ^ 2) u) - N u) = 0
    rw [map_sub, hN_comm, hNN2, hNN]
    exact sub_eq_zero.mpr hx12
  have hNadj_z : N.adjoint z = 0 :=
    norm_eq_zero.mp ((ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hN z).symm.trans
      (by rw [hNz, _root_.norm_zero]))
  have hz_eq : z = N (N.adjoint (N u) - u) := by
    change N.adjoint ((N ^ 2) u) - N u = N (N.adjoint (N u) - u)
    rw [map_sub, hN_comm, hNN]
  have hz_sq : ‖z‖ ^ 2 = 0 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) z]
    nth_rw 2 [hz_eq]
    rw [← ContinuousLinearMap.adjoint_inner_left, hNadj_z, inner_zero_left, map_zero]
  have hz0 : z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz_sq)
  have hadj_N2 : N.adjoint ((N ^ 2) u) = N u := sub_eq_zero.mp hz0
  have hab_eq : a * b = a := by
    calc a * b = ‖(N ^ 2) u‖ ^ 2 := hγ2.symm
      _ = RCLike.re ⟪(N ^ 2) u, (N ^ 2) u⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) _
      _ = RCLike.re ⟪N.adjoint ((N ^ 2) u), N u⟫_ℂ := by
            rw [ContinuousLinearMap.adjoint_inner_left, hNN]
      _ = RCLike.re ⟪N u, N u⟫_ℂ := by rw [hadj_N2]
      _ = ‖N u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
      _ = a := hγ1
  have hb1 : b = 1 := by nlinarith
  have hnorm_wm : ‖w m‖ = 1 :=
    (sq_eq_one_iff.mp hb1).resolve_right fun hneg ↦ by linarith [norm_nonneg (w m)]
  exact hm_ne1 hnorm_wm

/-- **Stampfli's non-subnormality theorem for multi-step real tail-unit shifts**: if `0 < α k` for
all `k`, `α k = 1` for `k > κ`, and `α j ≠ 1` for some `1 ≤ j ≤ κ`, then `weightedShift` with
weights `k ↦ (α k : ℂ)` is not subnormal. -/
theorem not_isSubnormal_weightedShift_tail_ones {α : ℕ → ℝ} {κ : ℕ}
    (hpos : ∀ k, 0 < α k) (htail : ∀ k > κ, α k = 1)
    (hne : ∃ j, 1 ≤ j ∧ j ≤ κ ∧ α j ≠ 1)
    (hw : BddAbove (Set.range fun k ↦ ‖(α k : ℂ)‖)) :
    ¬ (weightedShift (fun k ↦ (α k : ℂ)) hw).IsSubnormal := by
  refine not_isSubnormal_weightedShift_tail_norm_one
    (fun k ↦ Complex.ofReal_ne_zero.mpr (hpos k).ne')
    (fun k hk ↦ by rw [htail k hk, Complex.ofReal_one, norm_one])
    ?_ hw
  obtain ⟨j, hj1, hj2, hjne⟩ := hne
  refine ⟨j, hj1, hj2, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (hpos j).le]
  exact hjne

end StampfliTheorems

/-! ### Section 5: Polynomial-Weight Unilateral Shifts and `3`-Isometries -/

section PolynomialShifts

/-- Square-root polynomial ratio weights `√(p(n + 1) / p(n))` for unilateral shifts. -/
def polyShiftWeight (p : ℝ[X]) (n : ℕ) : ℂ :=
  (Real.sqrt (p.eval ((n + 1 : ℕ) : ℝ) / p.eval (n : ℝ)) : ℂ)

theorem polyShiftWeight_def (p : ℝ[X]) (n : ℕ) :
    polyShiftWeight p n = (Real.sqrt (p.eval ((n + 1 : ℕ) : ℝ) / p.eval (n : ℝ)) : ℂ) := by
  rfl

@[simp, grind =]
theorem polyShiftWeight_apply (p : ℝ[X]) (n : ℕ) :
    polyShiftWeight p n = (Real.sqrt (p.eval ((n + 1 : ℕ) : ℝ) / p.eval (n : ℝ)) : ℂ) := by
  rfl

private lemma poly_eval_deg_le_two {p : ℝ[X]} (hp2 : p.natDegree ≤ 2) (x : ℝ) :
    p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := by
  have hsum : p = ∑ i ∈ Finset.range 3, C (p.coeff i) * X ^ i := by
    nth_rw 1 [p.as_sum_range_C_mul_X_pow]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
    rw [Finset.mem_range, not_lt] at hi
    rw [p.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  nth_rw 1 [hsum]
  simp [Finset.sum_range_succ, pow_two]

private lemma bddAbove_one_add_div_poly {p : ℝ[X]} (hp1 : 1 ≤ p.natDegree)
    (hp2 : p.natDegree ≤ 2) (hpos : ∀ n : ℕ, 0 < p.eval (n : ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, (1 + (k : ℝ)) / p.eval (k : ℝ) ≤ M := by
  let c₀ := p.coeff 0
  let c₁ := p.coeff 1
  let c₂ := p.coeff 2
  have hev : ∀ x : ℝ, p.eval x = c₀ + c₁ * x + c₂ * x ^ 2 := poly_eval_deg_le_two hp2
  have hex_tail : ∃ (K₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ k ≥ K₀, δ * (1 + (k : ℝ)) ≤ p.eval (k : ℝ) := by
    by_cases hc₂ : c₂ = 0
    · have hc₁_ne : c₁ ≠ 0 := by
        intro hc₁
        have hpC : p = C c₀ := by
          ext i
          rcases i with _ | _ | i
          · simp [c₀]
          · simp [c₁, hc₁]
          · rw [coeff_C_of_ne_zero (by omega)]
            rcases eq_or_ne i 0 with rfl | hi
            · exact hc₂
            · exact p.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hpC, natDegree_C] at hp1
        omega
      have hc₁_pos : 0 < c₁ := by
        by_contra hle
        have hlt : c₁ < 0 := lt_of_le_of_ne (not_lt.mp hle) hc₁_ne
        have hneg : 0 < -c₁ := by linarith
        obtain ⟨N, hN⟩ := exists_nat_gt (c₀ / (-c₁))
        have hmul : c₀ < (N : ℝ) * (-c₁) := (div_lt_iff₀ hneg).mp hN
        have hpN := hpos N
        rw [hev, hc₂] at hpN
        linarith
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge ((2 * |c₀| + c₁) / c₁)
      refine ⟨K₀, c₁ / 2, by positivity, fun k hk ↦ ?_⟩
      have hkR : (2 * |c₀| + c₁) / c₁ ≤ (k : ℝ) := hK₀.trans (by exact_mod_cast hk)
      have hmul : 2 * |c₀| + c₁ ≤ (k : ℝ) * c₁ := (div_le_iff₀ hc₁_pos).mp hkR
      have habs : -|c₀| ≤ c₀ := neg_abs_le c₀
      rw [hev, hc₂]
      linarith
    · have hc₂_pos : 0 < c₂ := by
        by_contra hle
        have hlt : c₂ < 0 := lt_of_le_of_ne (not_lt.mp hle) hc₂
        have hneg : 0 < -c₂ := by linarith
        obtain ⟨N, hN⟩ := exists_nat_ge (max 1 ((|c₀| + |c₁| + 1) / (-c₂)))
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (le_max_left _ _) hN
        have hNb : (|c₀| + |c₁| + 1) / (-c₂) ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
        have hmul : |c₀| + |c₁| + 1 ≤ (N : ℝ) * (-c₂) := (div_le_iff₀ hneg).mp hNb
        have h0_mul : c₀ ≤ |c₀| * (N : ℝ) :=
          (le_abs_self c₀).trans (le_mul_of_one_le_right (abs_nonneg c₀) hN1)
        have h1_mul : c₁ * (N : ℝ) ≤ |c₁| * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self c₁) (by linarith)
        have hmulN : |c₀| * (N : ℝ) + |c₁| * (N : ℝ) + (N : ℝ) ≤ -(c₂ * (N : ℝ) ^ 2) := by
          calc |c₀| * (N : ℝ) + |c₁| * (N : ℝ) + (N : ℝ)
              = (|c₀| + |c₁| + 1) * (N : ℝ) := by ring
            _ ≤ ((N : ℝ) * (-c₂)) * (N : ℝ) :=
                mul_le_mul_of_nonneg_right hmul (by linarith)
            _ = -(c₂ * (N : ℝ) ^ 2) := by ring
        have hpN := hpos N
        rw [hev] at hpN
        linarith
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (max 1 ((2 * |c₀| + 2 * |c₁| + c₂) / c₂))
      refine ⟨K₀, c₂ / 2, by positivity, fun k hk ↦ ?_⟩
      have hkR : max 1 ((2 * |c₀| + 2 * |c₁| + c₂) / c₂) ≤ (k : ℝ) :=
        hK₀.trans (by exact_mod_cast hk)
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := le_trans (le_max_left _ _) hkR
      have hkb : (2 * |c₀| + 2 * |c₁| + c₂) / c₂ ≤ (k : ℝ) := le_trans (le_max_right _ _) hkR
      have hmul : 2 * |c₀| + 2 * |c₁| + c₂ ≤ (k : ℝ) * c₂ := (div_le_iff₀ hc₂_pos).mp hkb
      have h0ge : -(|c₀| * (k : ℝ)) ≤ c₀ := by
        have h1 : |c₀| ≤ |c₀| * (k : ℝ) := le_mul_of_one_le_right (abs_nonneg c₀) hk1
        linarith [neg_abs_le c₀]
      have h1ge : -(|c₁| * (k : ℝ)) ≤ c₁ * (k : ℝ) :=
        by simpa [neg_mul] using mul_le_mul_of_nonneg_right (neg_abs_le c₁) (by linarith)
      have h0nn : 0 ≤ |c₀| * (k : ℝ) := mul_nonneg (abs_nonneg c₀) (by linarith)
      have h1nn : 0 ≤ |c₁| * (k : ℝ) := mul_nonneg (abs_nonneg c₁) (by linarith)
      have hmulk : 2 * (|c₀| * (k : ℝ)) + 2 * (|c₁| * (k : ℝ)) + c₂ * (k : ℝ) ≤
          c₂ * (k : ℝ) ^ 2 := by
        calc 2 * (|c₀| * (k : ℝ)) + 2 * (|c₁| * (k : ℝ)) + c₂ * (k : ℝ)
            = (2 * |c₀| + 2 * |c₁| + c₂) * (k : ℝ) := by ring
          _ ≤ ((k : ℝ) * c₂) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right hmul (by linarith)
          _ = c₂ * (k : ℝ) ^ 2 := by ring
      have hc₂_le : c₂ / 2 * (1 + (k : ℝ)) ≤ c₂ * (k : ℝ) := by
        calc c₂ / 2 * (1 + (k : ℝ)) ≤ c₂ / 2 * (2 * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = c₂ * (k : ℝ) := by ring
      rw [hev]
      linarith
  obtain ⟨K₀, δ, hδ, htail⟩ := hex_tail
  have hterm_nn : ∀ j : ℕ, 0 ≤ (1 + (j : ℝ)) / p.eval (j : ℝ) := fun j ↦
    div_nonneg (by positivity) (hpos j).le
  let M : ℝ := δ⁻¹ + ∑ j ∈ Finset.range K₀, (1 + (j : ℝ)) / p.eval (j : ℝ)
  have hM0 : 0 ≤ M := add_nonneg (inv_nonneg.mpr hδ.le) (Finset.sum_nonneg fun j _ ↦ hterm_nn j)
  refine ⟨M, hM0, fun k ↦ ?_⟩
  rcases lt_or_ge k K₀ with hk | hk
  · have h1 : (1 + (k : ℝ)) / p.eval (k : ℝ) ≤
        ∑ j ∈ Finset.range K₀, (1 + (j : ℝ)) / p.eval (j : ℝ) :=
      Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_range.mpr hk)
    linarith [inv_nonneg.mpr hδ.le]
  · have h1 : (1 + (k : ℝ)) / p.eval (k : ℝ) ≤ δ⁻¹ := by
      rw [div_le_iff₀ (hpos k)]
      calc 1 + (k : ℝ) = δ⁻¹ * (δ * (1 + (k : ℝ))) := by field_simp [hδ.ne']
        _ ≤ δ⁻¹ * p.eval (k : ℝ) :=
          mul_le_mul_of_nonneg_left (htail k hk) (inv_nonneg.mpr hδ.le)
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K₀, (1 + (j : ℝ)) / p.eval (j : ℝ) :=
      Finset.sum_nonneg fun j _ ↦ hterm_nn j
    linarith

private lemma norm_polyShiftWeight_sq {p : ℝ[X]} (hpos : ∀ n : ℕ, 0 < p.eval (n : ℝ)) (k : ℕ) :
    ‖polyShiftWeight p k‖ ^ 2 = p.eval ((k + 1 : ℕ) : ℝ) / p.eval (k : ℝ) := by
  rw [polyShiftWeight_apply, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (div_nonneg (hpos (k + 1)).le (hpos k).le)]

private lemma prod_norm_polyShiftWeight_sq {p : ℝ[X]} (hpos : ∀ n : ℕ, 0 < p.eval (n : ℝ))
    (k n : ℕ) :
    ∏ j ∈ Finset.range n, ‖polyShiftWeight p (k + j)‖ ^ 2 =
      p.eval ((k + n : ℕ) : ℝ) / p.eval (k : ℝ) := by
  induction n with
  | zero =>
    have hpk : p.eval (k : ℝ) ≠ 0 := (hpos k).ne'
    simp [hpk]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, norm_polyShiftWeight_sq hpos, ← add_assoc]
    have hkn : p.eval ((k + n : ℕ) : ℝ) ≠ 0 := (hpos (k + n)).ne'
    have hpk : p.eval (k : ℝ) ≠ 0 := (hpos k).ne'
    field_simp [hkn, hpk]

private lemma poly_eval_add_div {p : ℝ[X]} (hp2 : p.natDegree ≤ 2)
    (hpos : ∀ n : ℕ, 0 < p.eval (n : ℝ)) (k n : ℕ) :
    p.eval ((k + n : ℕ) : ℝ) / p.eval (k : ℝ) =
      1 + ((p.coeff 1 + 2 * p.coeff 2 * (k : ℝ)) / p.eval (k : ℝ)) * (n : ℝ) +
        (p.coeff 2 / p.eval (k : ℝ)) * (n : ℝ) ^ 2 := by
  have hpk : p.eval (k : ℝ) ≠ 0 := (hpos k).ne'
  field_simp [hpk]
  rw [poly_eval_deg_le_two hp2 ((k + n : ℕ) : ℝ), poly_eval_deg_le_two hp2 (k : ℝ)]
  push_cast
  ring

/-- For any polynomial `p : ℝ[X]` with `1 ≤ p.natDegree ≤ 2` and `p(n) > 0` for all `n : ℕ`,
the weight sequence `polyShiftWeight p` is bounded. -/
theorem bddAbove_polyShiftWeight {p : ℝ[X]} (hp1 : 1 ≤ p.natDegree) (hp2 : p.natDegree ≤ 2)
    (hpos : ∀ n : ℕ, 0 < p.eval (n : ℝ)) :
    BddAbove (Set.range fun n : ℕ ↦ ‖polyShiftWeight p n‖) := by
  obtain ⟨M, hM0, hM⟩ := bddAbove_one_add_div_poly hp1 hp2 hpos
  let B : ℝ := 1 + (|p.coeff 1| + 3 * |p.coeff 2|) * M
  have hB0 : 0 ≤ B := by positivity
  refine ⟨Real.sqrt B, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hsq : ‖polyShiftWeight p k‖ ^ 2 ≤ B := by
    rw [norm_polyShiftWeight_sq hpos, poly_eval_add_div hp2 hpos k 1]
    have hnum1 : p.coeff 1 + 2 * p.coeff 2 * (k : ℝ) ≤
        (|p.coeff 1| + 2 * |p.coeff 2|) * (1 + (k : ℝ)) := by
      have h1 : p.coeff 1 ≤ |p.coeff 1| := le_abs_self _
      have h2 : p.coeff 2 ≤ |p.coeff 2| := le_abs_self _
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [abs_nonneg (p.coeff 1), abs_nonneg (p.coeff 2)]
    have hnum2 : p.coeff 2 ≤ |p.coeff 2| * (1 + (k : ℝ)) := by
      have h2 : p.coeff 2 ≤ |p.coeff 2| := le_abs_self _
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith [abs_nonneg (p.coeff 2)]
    have hdiv1 : (p.coeff 1 + 2 * p.coeff 2 * (k : ℝ)) / p.eval (k : ℝ) ≤
        (|p.coeff 1| + 2 * |p.coeff 2|) * ((1 + (k : ℝ)) / p.eval (k : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum1 (hpos k).le
    have hdiv2 : p.coeff 2 / p.eval (k : ℝ) ≤
        |p.coeff 2| * ((1 + (k : ℝ)) / p.eval (k : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum2 (hpos k).le
    have hMk := hM k
    dsimp [B]
    nlinarith [abs_nonneg (p.coeff 1), abs_nonneg (p.coeff 2)]
  exact (Real.le_sqrt (norm_nonneg _) hB0).mpr hsq

/-- **Abdullah–Le `3`-isometry theorem for polynomial unilateral shifts**: if `p : ℝ[X]` has
`1 ≤ p.natDegree ≤ 2` and `p(n) > 0` for all `n : ℕ`, then `weightedShift (polyShiftWeight p) hw`
is a `3`-isometry. -/
theorem isMIsometry_three_weightedShift_poly {p : ℝ[X]} (hp1 : 1 ≤ p.natDegree)
    (hp2 : p.natDegree ≤ 2) (hpos : ∀ n : ℕ, 0 < p.eval (n : ℝ))
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖polyShiftWeight p n‖)) :
    ContinuousLinearMap.IsMIsometry 3 (weightedShift (polyShiftWeight p) hw) := by
  obtain ⟨M, hM0, hM⟩ := bddAbove_one_add_div_poly hp1 hp2 hpos
  refine (ContinuousLinearMap.isMIsometry_iff_exists_polynomial (by decide) _).mpr fun x ↦ ?_
  let f₁ : ℕ → ℝ := fun k ↦
    ((p.coeff 1 + 2 * p.coeff 2 * (k : ℝ)) / p.eval (k : ℝ)) * ‖x k‖ ^ 2
  let f₂ : ℕ → ℝ := fun k ↦ (p.coeff 2 / p.eval (k : ℝ)) * ‖x k‖ ^ 2
  have hx : HasSum (fun k : ℕ ↦ ‖x k‖ ^ 2) (‖x‖ ^ 2) := hasSum_norm_sq_lp x
  have hf₁ : Summable f₁ := by
    refine ((hx.summable).mul_left ((|p.coeff 1| + 2 * |p.coeff 2|) * M)).of_norm_bounded
      fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x k‖)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [abs_div, abs_of_pos (hpos k)]
    have hnum : |p.coeff 1 + 2 * p.coeff 2 * (k : ℝ)| ≤
        (|p.coeff 1| + 2 * |p.coeff 2|) * (1 + (k : ℝ)) := by
      have htri := abs_add_le (p.coeff 1) (2 * p.coeff 2 * (k : ℝ))
      have h2_abs : |(2 : ℝ)| = 2 := by norm_num
      have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
      rw [abs_mul, abs_mul, h2_abs, hk_abs] at htri
      nlinarith [abs_nonneg (p.coeff 1), abs_nonneg (p.coeff 2), Nat.cast_nonneg (α := ℝ) k]
    calc |p.coeff 1 + 2 * p.coeff 2 * (k : ℝ)| / p.eval (k : ℝ)
        ≤ ((|p.coeff 1| + 2 * |p.coeff 2|) * (1 + (k : ℝ))) / p.eval (k : ℝ) :=
          div_le_div_of_nonneg_right hnum (hpos k).le
      _ = (|p.coeff 1| + 2 * |p.coeff 2|) * ((1 + (k : ℝ)) / p.eval (k : ℝ)) :=
          mul_div_assoc _ _ _
      _ ≤ (|p.coeff 1| + 2 * |p.coeff 2|) * M :=
          mul_le_mul_of_nonneg_left (hM k) (by positivity)
  have hf₂ : Summable f₂ := by
    refine ((hx.summable).mul_left (|p.coeff 2| * M)).of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖x k‖)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [abs_div, abs_of_pos (hpos k)]
    have hnum : |p.coeff 2| ≤ |p.coeff 2| * (1 + (k : ℝ)) := by
      nlinarith [abs_nonneg (p.coeff 2), Nat.cast_nonneg (α := ℝ) k]
    calc |p.coeff 2| / p.eval (k : ℝ)
        ≤ (|p.coeff 2| * (1 + (k : ℝ))) / p.eval (k : ℝ) :=
          div_le_div_of_nonneg_right hnum (hpos k).le
      _ = |p.coeff 2| * ((1 + (k : ℝ)) / p.eval (k : ℝ)) := mul_div_assoc _ _ _
      _ ≤ |p.coeff 2| * M := mul_le_mul_of_nonneg_left (hM k) (abs_nonneg _)
  let q : ℝ[X] := C (‖x‖ ^ 2) + C (∑' k, f₁ k) * X + C (∑' k, f₂ k) * X ^ 2
  have hq_deg : q.natDegree < 3 := by
    have h12 : (C (‖x‖ ^ 2) + C (∑' k, f₁ k) * X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    have h3 : (C (∑' k, f₂ k) * X ^ 2).natDegree ≤ 2 :=
      (natDegree_C_mul_le _ _).trans (by simp)
    exact ((natDegree_add_le _ _).trans (max_le (h12.trans (by decide)) h3)).trans_lt (by decide)
  refine ⟨q, hq_deg, fun n ↦ ?_⟩
  have hTn := hasSum_weightedShift_pow_norm_sq (polyShiftWeight p) hw x n
  have hcomb := (hx.add (hf₁.hasSum.mul_left (n : ℝ))).add (hf₂.hasSum.mul_left ((n : ℝ) ^ 2))
  have hq_eval : (‖x‖ ^ 2 + (n : ℝ) * ∑' k, f₁ k) + (n : ℝ) ^ 2 * ∑' k, f₂ k =
      q.eval (n : ℝ) := by
    dsimp only [q]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
    ring
  rw [hq_eval] at hcomb
  have hcomb' : HasSum (fun k : ℕ ↦ (∏ j ∈ Finset.range n, ‖polyShiftWeight p (k + j)‖ ^ 2) *
      ‖x k‖ ^ 2) (q.eval (n : ℝ)) := by
    refine hcomb.congr_fun fun k ↦ ?_
    rw [prod_norm_polyShiftWeight_sq hpos, poly_eval_add_div hp2 hpos]
    dsimp [f₁, f₂]
    ring
  exact (hTn.unique hcomb').symm

/-- For `1 ≤ p.natDegree ≤ 2` and `p(n) > 0` on `ℕ`, `weightedShift (polyShiftWeight p) hw` is
never an isometry. -/
theorem not_isometry_weightedShift_poly {p : ℝ[X]} (hp1 : 1 ≤ p.natDegree)
    (hp2 : p.natDegree ≤ 2) (hpos : ∀ n : ℕ, 0 < p.eval (n : ℝ))
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖polyShiftWeight p n‖)) :
    ¬ Isometry (weightedShift (polyShiftWeight p) hw) := by
  intro hiso
  have heq : ∀ k : ℕ, p.eval ((k + 1 : ℕ) : ℝ) = p.eval (k : ℝ) := fun k ↦ by
    have hk := hiso.norm_map_of_map_zero (map_zero _)
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k 1)
    rw [weightedShift_single, mul_one, lp.norm_single (by norm_num),
      lp.norm_single (by norm_num), norm_one] at hk
    have hsq : ‖polyShiftWeight p k‖ ^ 2 = 1 := by rw [hk, one_pow]
    rw [norm_polyShiftWeight_sq hpos, div_eq_one_iff_eq (hpos k).ne'] at hsq
    exact hsq
  have h0 := heq 0
  have h1 := heq 1
  rw [poly_eval_deg_le_two hp2, poly_eval_deg_le_two hp2] at h0 h1
  norm_num at h0 h1
  have hc₁ : p.coeff 1 = 0 := by linarith
  have hc₂ : p.coeff 2 = 0 := by linarith
  have hpC : p = C (p.coeff 0) := by
    ext i
    rcases i with _ | _ | i
    · simp
    · simp [hc₁]
    · rw [coeff_C_of_ne_zero (by omega)]
      rcases eq_or_ne i 0 with rfl | hi
      · exact hc₂
      · exact p.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hpC, natDegree_C] at hp1
  omega

/-- Every polynomial unilateral shift (`1 ≤ deg p ≤ 2`, `p(n) > 0` on `ℕ`) fails to be
normaloid. -/
theorem not_isNormaloid_weightedShift_poly {p : ℝ[X]} (hp1 : 1 ≤ p.natDegree)
    (hp2 : p.natDegree ≤ 2) (hpos : ∀ n : ℕ, 0 < p.eval (n : ℝ))
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖polyShiftWeight p n‖)) :
    ¬ (weightedShift (polyShiftWeight p) hw).IsNormaloid :=
  (isMIsometry_three_weightedShift_poly hp1 hp2 hpos hw).not_isNormaloid_of_not_isometry
    (not_isometry_weightedShift_poly hp1 hp2 hpos hw)

/-- Every polynomial unilateral shift (`1 ≤ deg p ≤ 2`, `p(n) > 0` on `ℕ`) has spectral radius
`1`. -/
theorem spectralRadius_weightedShift_poly {p : ℝ[X]} (hp1 : 1 ≤ p.natDegree)
    (hp2 : p.natDegree ≤ 2) (hpos : ∀ n : ℕ, 0 < p.eval (n : ℝ))
    (hw : BddAbove (Set.range fun n : ℕ ↦ ‖polyShiftWeight p n‖)) :
    spectralRadius ℂ (weightedShift (polyShiftWeight p) hw) = 1 := by
  let _ : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := nontrivial_lp_nat
  exact ContinuousLinearMap.spectralRadius_eq_one_of_isMIsometry
    (isMIsometry_three_weightedShift_poly hp1 hp2 hpos hw)

end PolynomialShifts

end lp
