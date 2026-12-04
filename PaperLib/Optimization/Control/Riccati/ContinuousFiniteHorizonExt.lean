module

public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import PaperLib.Optimization.Minimax.Filter.LinearODE
import PaperLib.Optimization.Minimax.Filter.RiccatiFlow
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Horizon Continuous-Time LQR and Backward Differential Riccati Equations

Textbook finite-horizon continuous-time LQR theory via the backward matrix differential Riccati
equation (DRE) on canonical `Matrix` carriers over `ℝ` (Kirk 1970; Sage–White 1977).
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Matrix

open PaperLib.Matrix

section PrivateHelpers

private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]

private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma posSemidef_quad_nonneg {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) (x : n → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma mulVec_eq_zero_of_quad_eq_zero {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {x : n → ℝ} (hx : x ⬝ᵥ (M *ᵥ x) = 0) : M *ᵥ x = 0 :=
  hM.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hx)

private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private lemma hasDerivAt_quadForm_curve {n : Type*} [Fintype n] {z : ℝ → n → ℝ} {dz : n → ℝ}
    {P : ℝ → Matrix n n ℝ} {dP : Matrix n n ℝ} {t : ℝ} (hPsymm : (P t).IsSymm)
    (hz : HasDerivAt z dz t) (hP : HasDerivAt P dP t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P τ *ᵥ z τ))
      (2 * (dz ⬝ᵥ (P t *ᵥ z t)) + z t ⬝ᵥ (dP *ᵥ z t)) t := by
  have hPz : HasDerivAt (fun τ ↦ P τ *ᵥ z τ) (dP *ᵥ z t + P t *ᵥ dz) t :=
    hasDerivAt_pi.mpr fun i ↦ by
      simpa only [mulVec, dotProduct, Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum fun j _ ↦
          (hasDerivAt_pi.mp (hasDerivAt_pi.mp hP i) j).mul (hasDerivAt_pi.mp hz j)
  convert hasDerivAt_dotProduct hz hPz using 1
  rw [dotProduct_add, dotProduct_mulVec_symm hPsymm (z t) dz]; ring

private lemma continuousOn_matrix_of_hasDerivAt {a b : Type*} [Finite a] [Finite b]
    {M dM : ℝ → Matrix a b ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hM : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt M (dM τ) τ) : ContinuousOn M (Icc t₀ t₁) := by
  let _ := Fintype.ofFinite a; let _ := Fintype.ofFinite b
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j τ hτ ↦ ?_
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp (hM τ (uIcc_of_le ht ▸ hτ)) i)
    j).continuousAt.continuousWithinAt

private lemma continuousOn_vec_of_hasDerivAt {a : Type*} [Finite a]
    {v dv : ℝ → a → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hv : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt v (dv τ) τ) : ContinuousOn v (Icc t₀ t₁) := by
  let _ := Fintype.ofFinite a
  refine continuousOn_pi.mpr fun i τ hτ ↦ ?_
  exact (hasDerivAt_pi.mp (hv τ (uIcc_of_le ht ▸ hτ)) i).continuousAt.continuousWithinAt

private lemma eq_zero_of_continuousOn_nonneg_integral_nonpos {t₀ t₁ : ℝ} {φ : ℝ → ℝ}
    (hlt : t₀ < t₁) (hcont : ContinuousOn φ (Icc t₀ t₁)) (hnn : ∀ τ ∈ Icc t₀ t₁, 0 ≤ φ τ)
    (hint_le : ∫ τ in t₀..t₁, φ τ ≤ 0) : ∀ τ ∈ Icc t₀ t₁, φ τ = 0 := by
  intro c hc
  by_contra hne
  have hpos : 0 < φ c := lt_of_le_of_ne (hnn c hc) (Ne.symm hne)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousWithinAt_iff.mp (hcont c hc) (φ c / 2) (half_pos hpos)
  set a := max t₀ (c - δ / 2)
  set b := min t₁ (c + δ / 2)
  have ha : t₀ ≤ a := le_max_left _ _
  have hb : b ≤ t₁ := min_le_left _ _
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    exact ⟨⟨hlt, by linarith [hc.2]⟩, ⟨by linarith [hc.1], by linarith⟩⟩
  have hi : ∀ x y, x ∈ Icc t₀ t₁ → y ∈ Icc t₀ t₁ → IntervalIntegrable φ volume x y :=
    fun x y hx hy ↦ (hcont.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hi t₀ a ⟨le_rfl, hlt.le⟩ ⟨ha, hab.le.trans hb⟩)
    (hi a t₁ ⟨ha, hab.le.trans hb⟩ ⟨hlt.le, le_rfl⟩)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hi a b ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩)
    (hi b t₁ ⟨ha.trans hab.le, hb⟩ ⟨hlt.le, le_rfl⟩)
  have h1 : 0 ≤ ∫ τ in t₀..a, φ τ :=
    intervalIntegral.integral_nonneg ha fun τ hτ ↦ hnn τ ⟨hτ.1, hτ.2.trans (hab.le.trans hb)⟩
  have h3 : 0 ≤ ∫ τ in b..t₁, φ τ :=
    intervalIntegral.integral_nonneg hb fun τ hτ ↦ hnn τ ⟨(ha.trans hab.le).trans hτ.1, hτ.2⟩
  have hsub_ge : ∀ τ ∈ Icc a b, φ c / 2 ≤ φ τ := fun τ hτ ↦ by
    have hd := hball ⟨ha.trans hτ.1, hτ.2.trans hb⟩ (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hτ.1, le_max_right t₀ (c - δ / 2)],
        by linarith [hτ.2, min_le_right t₁ (c + δ / 2)]⟩)
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]
  have h2 : (b - a) * (φ c / 2) ≤ ∫ τ in a..b, φ τ := by
    have hm := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hi a b ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩) hsub_ge
    rwa [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith [mul_pos (sub_pos.mpr hab) (half_pos hpos)]

private lemma careResidual_eq_matrixRiccatiRHS {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R_inv : Matrix m m ℝ)
    (Q P : Matrix n n ℝ) :
    careResidual A B R_inv Q P = matrixRiccatiRHS Aᵀ 1 Q Bᵀ R_inv P := by
  rw [careResidual_def, matrixRiccatiRHS_def]
  simp only [transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_transpose, Matrix.mul_assoc]
  abel

private lemma mapsTo_sub_Icc (t₀ t₁ : ℝ) :
    MapsTo (fun s : ℝ ↦ t₁ - s) (Icc 0 (t₁ - t₀)) (Icc t₀ t₁) :=
  fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩

private lemma continuousOn_sub_id (c : ℝ) (S : Set ℝ) : ContinuousOn (fun s : ℝ ↦ c - s) S :=
  (continuous_const.sub continuous_id).continuousOn

private lemma hasDerivAt_matrix_comp_sub {n m : Type*} [Finite n] [Finite m]
    {P : ℝ → Matrix n m ℝ} {dP : Matrix n m ℝ} {c s : ℝ}
    (hP : HasDerivAt P dP (c - s)) : HasDerivAt (fun r ↦ P (c - r)) (-dP) s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
  have hsub : HasDerivAt (fun r : ℝ ↦ c - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub c
  exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hP i) j).scomp s hsub).congr_deriv (by simp)

private lemma hasDerivAt_rev_matrix {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A P Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R_inv : ℝ → Matrix m m ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hP : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt P (-careResidual (A τ) (B τ) (R_inv τ) (Q τ) (P τ)) τ) :
    ∀ s ∈ uIcc 0 (t₁ - t₀), HasDerivAt (fun r ↦ P (t₁ - r))
      (matrixRiccatiRHS (A (t₁ - s))ᵀ 1 (Q (t₁ - s)) (B (t₁ - s))ᵀ (R_inv (t₁ - s))
        (P (t₁ - s))) s := by
  intro s hs
  have hτ : t₁ - s ∈ uIcc t₀ t₁ :=
    uIcc_of_le ht ▸ mapsTo_sub_Icc t₀ t₁ (uIcc_of_le (sub_nonneg.mpr ht) ▸ hs)
  have heq : - -careResidual (A (t₁ - s)) (B (t₁ - s)) (R_inv (t₁ - s)) (Q (t₁ - s))
      (P (t₁ - s)) = matrixRiccatiRHS (A (t₁ - s))ᵀ 1 (Q (t₁ - s)) (B (t₁ - s))ᵀ
        (R_inv (t₁ - s)) (P (t₁ - s)) := by
    rw [neg_neg, careResidual_eq_matrixRiccatiRHS]
  exact heq ▸ hasDerivAt_matrix_comp_sub (hP (t₁ - s) hτ)

end PrivateHelpers

/-! ### 1. Finite-horizon LQR quadratic cost -/

section LqrCost

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Finite-horizon continuous-time LQR cost functional
`x(t₁)ᵀ X x(t₁) + ∫_{t₀}^{t₁} (x(τ)ᵀ Q(τ) x(τ) + u(τ)ᵀ R(τ) u(τ)) dτ`. -/
noncomputable def continuousLqrCost (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ)
    (X : Matrix n n ℝ) (t₀ t₁ : ℝ) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) : ℝ :=
  x t₁ ⬝ᵥ (X *ᵥ x t₁) +
    ∫ τ in t₀..t₁, (x τ ⬝ᵥ (Q τ *ᵥ x τ) + u τ ⬝ᵥ (R τ *ᵥ u τ))

/-- Definitional formula for `Matrix.continuousLqrCost`. -/
theorem continuousLqrCost_def (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ)
    (X : Matrix n n ℝ) (t₀ t₁ : ℝ) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    continuousLqrCost Q R X t₀ t₁ x u =
      x t₁ ⬝ᵥ (X *ᵥ x t₁) +
        ∫ τ in t₀..t₁, (x τ ⬝ᵥ (Q τ *ᵥ x τ) + u τ ⬝ᵥ (R τ *ᵥ u τ)) := by
  rfl

/-- On a zero-length horizon `[t, t]`, `Matrix.continuousLqrCost` reduces to `x(t)ᵀ X x(t)`. -/
@[simp, grind =]
theorem continuousLqrCost_self (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix m m ℝ)
    (X : Matrix n n ℝ) (t : ℝ) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    continuousLqrCost Q R X t t x u = x t ⬝ᵥ (X *ᵥ x t) := by
  simp [continuousLqrCost_def]

/-- Nonnegativity of `Matrix.continuousLqrCost` when `t₀ ≤ t₁` and `Q τ`, `R τ`, `X` are
positive semidefinite. -/
theorem continuousLqrCost_nonneg {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ}
    {X : Matrix n n ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosSemidef)
    (hX : X.PosSemidef) (x : ℝ → n → ℝ) (u : ℝ → m → ℝ) :
    0 ≤ continuousLqrCost Q R X t₀ t₁ x u := by
  rw [continuousLqrCost_def]
  exact add_nonneg (posSemidef_quad_nonneg hX (x t₁))
    (intervalIntegral.integral_nonneg ht fun τ hτ ↦
      add_nonneg (posSemidef_quad_nonneg (hQ τ hτ) (x τ))
        (posSemidef_quad_nonneg (hR τ hτ) (u τ)))

/-- Congruence of `Matrix.continuousLqrCost` under trajectory and control agreement on
`uIcc t₀ t₁`. -/
theorem continuousLqrCost_congr {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix m m ℝ}
    {X : Matrix n n ℝ} {t₀ t₁ : ℝ} {x₁ x₂ : ℝ → n → ℝ} {u₁ u₂ : ℝ → m → ℝ}
    (hx : EqOn x₁ x₂ (uIcc t₀ t₁)) (hu : EqOn u₁ u₂ (uIcc t₀ t₁)) :
    continuousLqrCost Q R X t₀ t₁ x₁ u₁ = continuousLqrCost Q R X t₀ t₁ x₂ u₂ := by
  rw [continuousLqrCost_def, continuousLqrCost_def, hx right_mem_uIcc]
  congr 1
  exact intervalIntegral.integral_congr fun τ hτ ↦ by rw [hx hτ, hu hτ]

end LqrCost

/-! ### 2. Backward differential Riccati well-posedness via time reversal -/

section BackwardRiccati

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Compact-interval uniqueness for the backward matrix differential Riccati equation.** Any two
solutions `P₁, P₂` of `P' = -careResidual A B R_inv Q P` on `uIcc t₀ t₁` (`t₀ ≤ t₁`) with
continuous `A, B, R_inv` on `Icc t₀ t₁` and `P₁ t₁ = P₂ t₁` coincide throughout `Icc t₀ t₁`. -/
theorem eqOn_of_hasDerivAt_backwardRiccati {A P₁ P₂ : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R_inv : ℝ → Matrix m m ℝ} {Q : ℝ → Matrix n n ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hB : ContinuousOn B (Icc t₀ t₁))
    (hRInv : ContinuousOn R_inv (Icc t₀ t₁)) (h₁ : P₁ t₁ = P₂ t₁)
    (hP₁ : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P₁ (-careResidual (A τ) (B τ) (R_inv τ) (Q τ) (P₁ τ)) τ)
    (hP₂ : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P₂ (-careResidual (A τ) (B τ) (R_inv τ) (Q τ) (P₂ τ)) τ) :
    EqOn P₁ P₂ (Icc t₀ t₁) := by
  let _ := Classical.decEq n
  have hrev := continuousOn_sub_id t₁ (Icc 0 (t₁ - t₀))
  have hmap := mapsTo_sub_Icc t₀ t₁
  have heq := eqOn_of_hasDerivAt_matrixRiccati
    (A := fun s ↦ (A (t₁ - s))ᵀ) (V := fun _ ↦ (1 : Matrix n n ℝ))
    (QInv := fun s ↦ Q (t₁ - s)) (H := fun s ↦ (B (t₁ - s))ᵀ)
    (RInv := fun s ↦ R_inv (t₁ - s))
    (P₁ := fun s ↦ P₁ (t₁ - s)) (P₂ := fun s ↦ P₂ (t₁ - s)) (sub_nonneg.mpr ht)
    (continuousOn_matrix_transpose (hA.comp hrev hmap))
    (continuousOn_matrix_transpose (hB.comp hrev hmap)) (hRInv.comp hrev hmap)
    (by simpa only [sub_zero] using h₁)
    (hasDerivAt_rev_matrix ht hP₁) (hasDerivAt_rev_matrix ht hP₂)
  intro τ hτ
  have hs : t₁ - τ ∈ Icc 0 (t₁ - t₀) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  simpa only [sub_sub_cancel] using heq hs

/-- **Automatic symmetry invariance of backward Riccati solutions.** Any solution `P` of
`P' = -careResidual A B R_inv Q P` on `uIcc t₀ t₁` (`t₀ ≤ t₁`) with `(P t₁).IsSymm`, symmetric
`Q τ` and `R_inv τ`, and continuous `A, B, R_inv` on `Icc t₀ t₁` remains symmetric on
`uIcc t₀ t₁`. -/
theorem isSymm_of_hasDerivAt_backwardRiccati {A P : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R_inv : ℝ → Matrix m m ℝ} {Q : ℝ → Matrix n n ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hB : ContinuousOn B (Icc t₀ t₁))
    (hRInv : ContinuousOn R_inv (Icc t₀ t₁)) (hQsymm : ∀ τ ∈ uIcc t₀ t₁, (Q τ).IsSymm)
    (hRsymm : ∀ τ ∈ uIcc t₀ t₁, (R_inv τ).IsSymm) (hPt₁ : (P t₁).IsSymm)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual (A τ) (B τ) (R_inv τ) (Q τ) (P τ)) τ) :
    ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm := by
  let _ := Classical.decEq n
  have hrev := continuousOn_sub_id t₁ (Icc 0 (t₁ - t₀))
  have hmap := mapsTo_sub_Icc t₀ t₁
  have hsymm := isSymm_of_hasDerivAt_matrixRiccati
    (A := fun s ↦ (A (t₁ - s))ᵀ) (V := fun _ ↦ (1 : Matrix n n ℝ))
    (QInv := fun s ↦ Q (t₁ - s)) (H := fun s ↦ (B (t₁ - s))ᵀ)
    (RInv := fun s ↦ R_inv (t₁ - s)) (P := fun s ↦ P (t₁ - s)) (sub_nonneg.mpr ht)
    (continuousOn_matrix_transpose (hA.comp hrev hmap))
    (continuousOn_matrix_transpose (hB.comp hrev hmap)) (hRInv.comp hrev hmap)
    (fun s hs ↦ hQsymm (t₁ - s) (uIcc_of_le ht ▸ hmap (uIcc_of_le (sub_nonneg.mpr ht) ▸ hs)))
    (fun s hs ↦ hRsymm (t₁ - s) (uIcc_of_le ht ▸ hmap (uIcc_of_le (sub_nonneg.mpr ht) ▸ hs)))
    (by simpa only [sub_zero] using hPt₁) (hasDerivAt_rev_matrix ht hP)
  intro τ hτ
  have hτ' : τ ∈ Icc t₀ t₁ := uIcc_of_le ht ▸ hτ
  have hs : t₁ - τ ∈ uIcc 0 (t₁ - t₀) :=
    uIcc_of_le (sub_nonneg.mpr ht) ▸ ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
  simpa only [sub_sub_cancel] using hsymm (t₁ - τ) hs

private lemma backwardRiccati_pos_aux [DecidableEq m] {A P Q : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hB : ContinuousOn B (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ) :
    ((P t₁).PosSemidef → ∀ τ ∈ Icc t₀ t₁, (P τ).PosSemidef) ∧
      ((P t₁).PosDef → ∀ τ ∈ Icc t₀ t₁, (P τ).PosDef) := by
  let _ := Classical.decEq n
  let V : ℝ → Matrix n n ℝ := fun _ ↦ 1
  have hrev := continuousOn_sub_id t₁ (Icc 0 (t₁ - t₀))
  have hmap := mapsTo_sub_Icc t₀ t₁
  have hA_rev : ContinuousOn (fun s ↦ (A (t₁ - s))ᵀ) (Icc 0 (t₁ - t₀)) :=
    continuousOn_matrix_transpose (hA.comp hrev hmap)
  have hV_rev : ContinuousOn V (Icc 0 (t₁ - t₀)) := continuousOn_const
  have hQ_rev : ContinuousOn (fun s ↦ Q (t₁ - s)) (Icc 0 (t₁ - t₀)) := hQ_cont.comp hrev hmap
  have hB_rev : ContinuousOn (fun s ↦ (B (t₁ - s))ᵀ) (Icc 0 (t₁ - t₀)) :=
    continuousOn_matrix_transpose (hB.comp hrev hmap)
  have hR_rev_cont : ContinuousOn (fun s ↦ R (t₁ - s)) (Icc 0 (t₁ - t₀)) := hR_cont.comp hrev hmap
  have hR_rev_pd : ∀ s ∈ Icc 0 (t₁ - t₀), (R (t₁ - s)).PosDef := fun s hs ↦ hR (t₁ - s) (hmap hs)
  have hRInv_rev : ContinuousOn (fun s ↦ (R (t₁ - s))⁻¹) (Icc 0 (t₁ - t₀)) :=
    continuousOn_posDef_inv hR_rev_cont hR_rev_pd
  have hQ_psd : ∀ s ∈ Icc 0 (t₁ - t₀), (Q (t₁ - s)).PosSemidef := fun s hs ↦ hQ (t₁ - s) (hmap hs)
  have hR_psd : ∀ s ∈ Icc 0 (t₁ - t₀), (R (t₁ - s)).PosSemidef :=
    fun s hs ↦ (hR_rev_pd s hs).posSemidef
  have hRInv_symm : ∀ s ∈ Icc 0 (t₁ - t₀), ((R (t₁ - s))⁻¹).IsSymm :=
    fun s hs ↦ isHermitian_iff_isSymm.mp (hR_rev_pd s hs).inv.isHermitian
  have hRRInv : ∀ s ∈ Icc 0 (t₁ - t₀), R (t₁ - s) * (R (t₁ - s))⁻¹ = 1 :=
    fun s hs ↦ Matrix.mul_nonsing_inv (R (t₁ - s)) (hR_rev_pd s hs).det_pos.ne'.isUnit
  have hP_rev : ∀ s ∈ uIcc 0 (t₁ - t₀), HasDerivAt (fun r ↦ P (t₁ - r))
      (matrixRiccatiRHS (A (t₁ - s))ᵀ (V s) (Q (t₁ - s)) (B (t₁ - s))ᵀ
        ((R (t₁ - s))⁻¹) (P (t₁ - s))) s := by
    intro s hs
    have hτ : t₁ - s ∈ uIcc t₀ t₁ :=
      uIcc_of_le ht ▸ hmap (uIcc_of_le (sub_nonneg.mpr ht) ▸ hs)
    have hsub : HasDerivAt (fun r : ℝ ↦ t₁ - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t₁
    have hc : HasDerivAt (fun r ↦ P (t₁ - r))
        (- -careResidual (A (t₁ - s)) (B (t₁ - s)) ((R (t₁ - s))⁻¹) (Q (t₁ - s))
          (P (t₁ - s))) s := by
      refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      exact ((hasDerivAt_pi.mp (hasDerivAt_pi.mp (hP (t₁ - s) hτ) i) j).scomp s
        hsub).congr_deriv (by simp)
    have heq : - -careResidual (A (t₁ - s)) (B (t₁ - s)) ((R (t₁ - s))⁻¹) (Q (t₁ - s))
        (P (t₁ - s)) = matrixRiccatiRHS (A (t₁ - s))ᵀ (V s) (Q (t₁ - s)) (B (t₁ - s))ᵀ
          ((R (t₁ - s))⁻¹) (P (t₁ - s)) := by
      rw [neg_neg, careResidual_def, matrixRiccatiRHS_def]
      simp only [V, transpose_one, Matrix.one_mul, Matrix.mul_one, transpose_transpose,
        Matrix.mul_assoc]
      abel
    exact heq ▸ hc
  refine ⟨fun hPt₁ τ hτ ↦ ?_, fun hPt₁ τ hτ ↦ ?_⟩
  · have hP0 : (P (t₁ - 0)).PosSemidef := by simpa only [sub_zero] using hPt₁
    have hpsd := posSemidef_of_hasDerivAt_matrixRiccati (sub_nonneg.mpr ht)
      hA_rev hV_rev hQ_rev hB_rev hRInv_rev hR_rev_cont hQ_psd hR_psd hRInv_symm hRRInv hP0 hP_rev
    simpa only [sub_sub_cancel] using hpsd (t₁ - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  · have hP0 : (P (t₁ - 0)).PosDef := by simpa only [sub_zero] using hPt₁
    have hpd := posDef_of_hasDerivAt_matrixRiccati (sub_nonneg.mpr ht)
      hA_rev hV_rev hQ_rev hB_rev hRInv_rev hR_rev_cont hQ_psd hR_psd hRInv_symm hRRInv hP0 hP_rev
    simpa only [sub_sub_cancel] using hpd (t₁ - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩

/-- **Positive-semidefinite cone invariance for backward Riccati solutions.** Along any solution
`P` of `P' = -careResidual A B R⁻¹ Q P` on `uIcc t₀ t₁` (`t₀ ≤ t₁`) with `(P t₁).PosSemidef`,
`(Q τ).PosSemidef`, `(R τ).PosDef`, and continuous `A, B, Q, R` on `Icc t₀ t₁`, `(P τ)` is
positive semidefinite for every `τ ∈ Icc t₀ t₁`. -/
theorem posSemidef_of_hasDerivAt_backwardRiccati [DecidableEq m] {A P Q : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hB : ContinuousOn B (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef)
    (hPt₁ : (P t₁).PosSemidef)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ) :
    ∀ τ ∈ Icc t₀ t₁, (P τ).PosSemidef :=
  (backwardRiccati_pos_aux ht hA hB hQ_cont hR_cont hQ hR hP).1 hPt₁

/-- **Positive-definite cone invariance for backward Riccati solutions.** Under the hypotheses of
`Matrix.posSemidef_of_hasDerivAt_backwardRiccati`, if `(P t₁).PosDef`, then `(P τ).PosDef` for
every `τ ∈ Icc t₀ t₁`. -/
theorem posDef_of_hasDerivAt_backwardRiccati [DecidableEq m] {A P Q : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hB : ContinuousOn B (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef)
    (hPt₁ : (P t₁).PosDef)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ) :
    ∀ τ ∈ Icc t₀ t₁, (P τ).PosDef :=
  (backwardRiccati_pos_aux ht hA hB hQ_cont hR_cont hQ hR hP).2 hPt₁

/-- **Global existence and uniqueness of symmetric positive-semidefinite backward Riccati
solutions.** For `t₀ ≤ t₁`, continuous `A, B, Q, R` on `Icc t₀ t₁`, positive-semidefinite `X` and
`Q τ`, and positive-definite `R τ`, there exists a unique solution `P` of
`P' = -careResidual A B R⁻¹ Q P` on `uIcc t₀ t₁` with `P t₁ = X`; moreover `P τ` is symmetric and
positive semidefinite throughout `Icc t₀ t₁`. -/
theorem exists_unique_hasDerivAt_backwardRiccati_posSemidef [DecidableEq m]
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {X : Matrix n n ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hB : ContinuousOn B (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hX : X.PosSemidef) (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef)
    (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef) :
    ∃ P : ℝ → Matrix n n ℝ, P t₁ = X ∧
      (∀ τ ∈ Icc t₀ t₁, (P τ).IsSymm ∧ (P τ).PosSemidef) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ) ∧
      ∀ P' : ℝ → Matrix n n ℝ, P' t₁ = X →
        (∀ τ ∈ uIcc t₀ t₁, HasDerivAt P' (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P' τ)) τ) →
        EqOn P' P (Icc t₀ t₁) := by
  let _ := Classical.decEq n
  have hrev := continuousOn_sub_id t₁ (Icc 0 (t₁ - t₀))
  have hmap := mapsTo_sub_Icc t₀ t₁
  have hR_rev_pd : ∀ s ∈ Icc 0 (t₁ - t₀), (R (t₁ - s)).PosDef := fun s hs ↦ hR (t₁ - s) (hmap hs)
  have hRInv_rev := continuousOn_posDef_inv (hR_cont.comp hrev hmap) hR_rev_pd
  obtain ⟨P_rev, hP_rev_init, _, hP_rev_deriv⟩ := exists_hasDerivAt_matrixRiccati
    (A := fun s ↦ (A (t₁ - s))ᵀ) (V := fun _ ↦ (1 : Matrix n n ℝ))
    (QInv := fun s ↦ Q (t₁ - s)) (H := fun s ↦ (B (t₁ - s))ᵀ)
    (RInv := fun s ↦ (R (t₁ - s))⁻¹) (sub_nonneg.mpr ht)
    (continuousOn_matrix_transpose (hA.comp hrev hmap)) continuousOn_const
    (hQ_cont.comp hrev hmap) (continuousOn_matrix_transpose (hB.comp hrev hmap)) hRInv_rev hX
    (fun s hs ↦ hQ (t₁ - s) (hmap hs)) (fun s hs ↦ (hR_rev_pd s hs).inv.posSemidef)
  let P : ℝ → Matrix n n ℝ := fun τ ↦ P_rev (t₁ - τ)
  have hPt₁ : P t₁ = X := by simp [P, hP_rev_init]
  have hP_deriv : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc t₀ t₁ := uIcc_of_le ht ▸ hτ
    have hs : t₁ - τ ∈ uIcc 0 (t₁ - t₀) :=
      uIcc_of_le (sub_nonneg.mpr ht) ▸ ⟨by linarith [hτ'.2], by linarith [hτ'.1]⟩
    have heq : -matrixRiccatiRHS (A (t₁ - (t₁ - τ)))ᵀ 1 (Q (t₁ - (t₁ - τ)))
        (B (t₁ - (t₁ - τ)))ᵀ (R (t₁ - (t₁ - τ)))⁻¹ (P_rev (t₁ - τ)) =
        -careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ) := by
      rw [sub_sub_cancel, ← careResidual_eq_matrixRiccatiRHS]
    exact heq ▸ hasDerivAt_matrix_comp_sub (hP_rev_deriv (t₁ - τ) hs)
  have hP_psd := posSemidef_of_hasDerivAt_backwardRiccati ht hA hB hQ_cont hR_cont hQ hR
    (hPt₁.symm ▸ hX) hP_deriv
  refine ⟨P, hPt₁, fun τ hτ ↦ ⟨isHermitian_iff_isSymm.mp (hP_psd τ hτ).isHermitian, hP_psd τ hτ⟩,
    hP_deriv, fun P' hP't₁ hP'_deriv ↦ eqOn_of_hasDerivAt_backwardRiccati ht hA hB
      (continuousOn_posDef_inv hR_cont hR) (hP't₁.trans hPt₁.symm) hP'_deriv hP_deriv⟩

/-- **Global existence and uniqueness of symmetric positive-definite backward Riccati solutions.**
For `t₀ ≤ t₁`, continuous `A, B, Q, R` on `Icc t₀ t₁`, positive-definite `X` and `R τ`, and
positive-semidefinite `Q τ`, there exists a unique solution `P` of
`P' = -careResidual A B R⁻¹ Q P` on `uIcc t₀ t₁` with `P t₁ = X`; moreover `P τ` is symmetric and
positive definite throughout `Icc t₀ t₁`. -/
theorem exists_unique_hasDerivAt_backwardRiccati_posDef [DecidableEq m]
    {A Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {X : Matrix n n ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hB : ContinuousOn B (Icc t₀ t₁))
    (hQ_cont : ContinuousOn Q (Icc t₀ t₁)) (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hX : X.PosDef) (hQ : ∀ τ ∈ Icc t₀ t₁, (Q τ).PosSemidef)
    (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef) :
    ∃ P : ℝ → Matrix n n ℝ, P t₁ = X ∧
      (∀ τ ∈ Icc t₀ t₁, (P τ).IsSymm ∧ (P τ).PosDef) ∧
      (∀ τ ∈ uIcc t₀ t₁, HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ) ∧
      ∀ P' : ℝ → Matrix n n ℝ, P' t₁ = X →
        (∀ τ ∈ uIcc t₀ t₁, HasDerivAt P' (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P' τ)) τ) →
        EqOn P' P (Icc t₀ t₁) := by
  obtain ⟨P, hPt₁, _, hP_deriv, huniq⟩ := exists_unique_hasDerivAt_backwardRiccati_posSemidef ht
    hA hB hQ_cont hR_cont hX.posSemidef hQ hR
  have hP_pd := posDef_of_hasDerivAt_backwardRiccati ht hA hB hQ_cont hR_cont hQ hR
    (hPt₁.symm ▸ hX) hP_deriv
  exact ⟨P, hPt₁, fun τ hτ ↦ ⟨isHermitian_iff_isSymm.mp (hP_pd τ hτ).isHermitian, hP_pd τ hτ⟩,
    hP_deriv, huniq⟩

end BackwardRiccati

/-! ### 3. Completion of squares, optimal closed-loop trajectory, and unique optimality -/

section CompletionAndOptimality

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- Action of the closed-loop drift `Matrix.careClosedLoop A B R P` on a state vector `x` equals
`A *ᵥ x + B *ᵥ (-(careGain B R P *ᵥ x))`. -/
theorem careClosedLoop_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ) (R : Matrix m m ℝ)
    (P : Matrix n n ℝ) (x : n → ℝ) :
    careClosedLoop A B R P *ᵥ x = A *ᵥ x + B *ᵥ (-(careGain B R P *ᵥ x)) := by
  rw [careClosedLoop_def, sub_mulVec, ← mulVec_mulVec, mulVec_neg, sub_eq_add_neg]

/-- **Finite-horizon LQR completion-of-squares identity.** Along any symmetric backward Riccati
solution `P` on `uIcc t₀ t₁` with `P t₁ = X`, symmetric invertible `R τ`, and controlled state
trajectory `x' = A x + B u`, the finite-horizon LQR cost equals `x(t₀)ᵀ P(t₀) x(t₀)` plus the
integrated quadratic control residual `(u + K x)ᵀ R (u + K x)` where `K = careGain B R P`. -/
theorem continuousLqrCost_eq_completion_of_squares {A P Q : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {X : Matrix n n ℝ}
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t₀ t₁ : ℝ}
    (hPsymm : ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm)
    (hRsymm : ∀ τ ∈ uIcc t₀ t₁, (R τ).IsSymm)
    (hRunit : ∀ τ ∈ uIcc t₀ t₁, R τ * (R τ)⁻¹ = 1)
    (hPt₁ : P t₁ = X)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ)
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + B τ *ᵥ u τ) τ)
    (hint_cost : IntervalIntegrable
      (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) + u τ ⬝ᵥ (R τ *ᵥ u τ)) volume t₀ t₁)
    (hint_res : IntervalIntegrable
      (fun τ ↦ (u τ + careGain (B τ) (R τ) (P τ) *ᵥ x τ) ⬝ᵥ
        (R τ *ᵥ (u τ + careGain (B τ) (R τ) (P τ) *ᵥ x τ))) volume t₀ t₁) :
    continuousLqrCost Q R X t₀ t₁ x u =
      x t₀ ⬝ᵥ (P t₀ *ᵥ x t₀) + ∫ τ in t₀..t₁,
        (u τ + careGain (B τ) (R τ) (P τ) *ᵥ x τ) ⬝ᵥ
          (R τ *ᵥ (u τ + careGain (B τ) (R τ) (P τ) *ᵥ x τ)) := by
  have hderiv : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt (fun t ↦ x t ⬝ᵥ (P t *ᵥ x t))
      ((u τ + careGain (B τ) (R τ) (P τ) *ᵥ x τ) ⬝ᵥ
        (R τ *ᵥ (u τ + careGain (B τ) (R τ) (P τ) *ᵥ x τ)) -
          (x τ ⬝ᵥ (Q τ *ᵥ x τ) + u τ ⬝ᵥ (R τ *ᵥ u τ))) τ := fun τ hτ ↦ by
    convert hasDerivAt_quadForm_curve (hPsymm τ hτ) (hx τ hτ) (hP τ hτ) using 1
    set K := careGain (B τ) (R τ) (P τ)
    have hRKx : R τ *ᵥ (K *ᵥ x τ) = (B τ)ᵀ *ᵥ (P τ *ᵥ x τ) := by
      simp only [K, careGain_def, mulVec_mulVec, ← Matrix.mul_assoc, hRunit τ hτ, Matrix.one_mul]
    have hcross : u τ ⬝ᵥ (R τ *ᵥ (K *ᵥ x τ)) = B τ *ᵥ u τ ⬝ᵥ (P τ *ᵥ x τ) := by
      rw [hRKx, dotProduct_comm (u τ), transpose_mulVec_dotProduct, dotProduct_comm]
    have hKQuad : (K *ᵥ x τ) ⬝ᵥ (R τ *ᵥ (K *ᵥ x τ)) =
        x τ ⬝ᵥ ((P τ * B τ * (R τ)⁻¹ * (B τ)ᵀ * P τ) *ᵥ x τ) := by
      rw [hRKx]
      dsimp only [K]
      rw [careGain_def, dotProduct_comm, transpose_mulVec_dotProduct,
        dotProduct_comm (P τ *ᵥ x τ), ← dotProduct_mulVec_symm (hPsymm τ hτ)]
      simp only [mulVec_mulVec, Matrix.mul_assoc]
    have hres_expand : (u τ + K *ᵥ x τ) ⬝ᵥ (R τ *ᵥ (u τ + K *ᵥ x τ)) =
        u τ ⬝ᵥ (R τ *ᵥ u τ) + 2 * (B τ *ᵥ u τ ⬝ᵥ (P τ *ᵥ x τ)) +
          x τ ⬝ᵥ ((P τ * B τ * (R τ)⁻¹ * (B τ)ᵀ * P τ) *ᵥ x τ) := by
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        dotProduct_mulVec_symm (hRsymm τ hτ) (K *ᵥ x τ) (u τ), hcross, hKQuad]
      ring
    have hAx : x τ ⬝ᵥ (((A τ)ᵀ * P τ) *ᵥ x τ) = A τ *ᵥ x τ ⬝ᵥ (P τ *ᵥ x τ) := by
      rw [← mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm]
    have hPA : x τ ⬝ᵥ ((P τ * A τ) *ᵥ x τ) = A τ *ᵥ x τ ⬝ᵥ (P τ *ᵥ x τ) := by
      rw [← mulVec_mulVec, dotProduct_mulVec_symm (hPsymm τ hτ), dotProduct_comm]
    rw [hres_expand, add_dotProduct, neg_mulVec, dotProduct_neg, careResidual_def,
      add_mulVec, sub_mulVec, add_mulVec, dotProduct_add, dotProduct_sub, dotProduct_add,
      hAx, hPA]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_res.sub hint_cost)
  rw [hPt₁, intervalIntegral.integral_sub hint_res hint_cost] at hftc
  rw [continuousLqrCost_def]
  linarith

/-- **Existence and uniqueness of the closed-loop optimal finite-horizon LQR trajectory.** Given
`t₀ ≤ t₁`, continuous `A, B, R, P` on `Icc t₀ t₁` with nonsingular `R τ`, and initial state `x₀`,
there exists a continuous trajectory `x*` with `x*(t₀) = x₀` solving both the closed-loop ODE
`x*' = careClosedLoop A B R P *ᵥ x*` and the open-loop ODE `x*' = A x* + B (-K x*)` on
`uIcc t₀ t₁`, uniquely on `Icc t₀ t₁`. -/
theorem exists_hasDerivAt_continuousLqrOptimalTrajectory {A P : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hA : ContinuousOn A (Icc t₀ t₁)) (hB : ContinuousOn B (Icc t₀ t₁))
    (hR_cont : ContinuousOn R (Icc t₀ t₁)) (hR_det : ∀ τ ∈ Icc t₀ t₁, IsUnit (R τ).det)
    (hP_cont : ContinuousOn P (Icc t₀ t₁)) (x₀ : n → ℝ) :
    ∃ xStar : ℝ → n → ℝ, Continuous xStar ∧ xStar t₀ = x₀ ∧
      (∀ τ ∈ uIcc t₀ t₁,
        HasDerivAt xStar (careClosedLoop (A τ) (B τ) (R τ) (P τ) *ᵥ xStar τ) τ) ∧
      (∀ τ ∈ uIcc t₀ t₁,
        HasDerivAt xStar
          (A τ *ᵥ xStar τ + B τ *ᵥ (-(careGain (B τ) (R τ) (P τ) *ᵥ xStar τ))) τ) ∧
      ∀ x' : ℝ → n → ℝ, x' t₀ = x₀ →
        (∀ τ ∈ uIcc t₀ t₁,
          HasDerivAt x' (careClosedLoop (A τ) (B τ) (R τ) (P τ) *ᵥ x' τ) τ) →
        EqOn x' xStar (Icc t₀ t₁) := by
  let M : ℝ → Matrix n n ℝ := fun τ ↦ careClosedLoop (A τ) (B τ) (R τ) (P τ)
  have hM_cont : ContinuousOn M (Icc t₀ t₁) := hA.sub (continuousOn_matrix_mul hB
    (continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_matrix_inv hR_cont hR_det)
      (continuousOn_matrix_transpose hB)) hP_cont))
  obtain ⟨xStar, hx_cont, hx_init, hx_deriv⟩ :=
    exists_hasDerivAt_linearODE_init ht hM_cont (f := fun _ ↦ 0) continuousOn_const x₀
  have hx_cl : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt xStar (careClosedLoop (A τ) (B τ) (R τ) (P τ) *ᵥ xStar τ) τ :=
    fun τ hτ ↦ by simpa only [M, add_zero] using hx_deriv τ hτ
  refine ⟨xStar, hx_cont, hx_init, hx_cl,
    fun τ hτ ↦ by simpa only [careClosedLoop_mulVec] using hx_cl τ hτ, fun x' hx'₀ hx' ↦
      eqOn_of_hasDerivAt_linearODE_init ht hM_cont (f := fun _ ↦ 0) (hx'₀.trans hx_init.symm)
        (fun τ hτ ↦ by simpa only [M, add_zero] using hx' τ hτ)
        (fun τ hτ ↦ by simpa only [M, add_zero] using hx_cl τ hτ)⟩

/-- **Optimal finite-horizon LQR value.** Along a closed-loop trajectory `x` driven by
`u*(τ) = -careGain (B τ) (R τ) (P τ) *ᵥ x(τ)`, the LQR cost equals `x₀ᵀ P(t₀) x₀`. -/
theorem continuousLqrCost_optimal_eq {A P Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {X : Matrix n n ℝ} {x : ℝ → n → ℝ} {x₀ : n → ℝ} {t₀ t₁ : ℝ}
    (hPsymm : ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm)
    (hRsymm : ∀ τ ∈ uIcc t₀ t₁, (R τ).IsSymm)
    (hRunit : ∀ τ ∈ uIcc t₀ t₁, R τ * (R τ)⁻¹ = 1)
    (hPt₁ : P t₁ = X)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ)
    (hx₀ : x t₀ = x₀)
    (hx : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt x (careClosedLoop (A τ) (B τ) (R τ) (P τ) *ᵥ x τ) τ)
    (hint_cost : IntervalIntegrable
      (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) +
        (-(careGain (B τ) (R τ) (P τ) *ᵥ x τ)) ⬝ᵥ
          (R τ *ᵥ (-(careGain (B τ) (R τ) (P τ) *ᵥ x τ)))) volume t₀ t₁) :
    continuousLqrCost Q R X t₀ t₁ x (fun τ ↦ -(careGain (B τ) (R τ) (P τ) *ᵥ x τ)) =
      x₀ ⬝ᵥ (P t₀ *ᵥ x₀) := by
  have hx' : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt x (A τ *ᵥ x τ + B τ *ᵥ (-(careGain (B τ) (R τ) (P τ) *ᵥ x τ))) τ :=
    fun τ hτ ↦ by simpa only [careClosedLoop_mulVec] using hx τ hτ
  have hcomp := continuousLqrCost_eq_completion_of_squares hPsymm hRsymm hRunit hPt₁ hP hx'
    hint_cost (by simp)
  simpa [hx₀] using hcomp

/-- **Global finite-horizon LQR lower bound.** For `t₀ ≤ t₁` and any admissible `(x, u)` with
`x(t₀) = x₀` and positive-semidefinite `R τ`, `x₀ᵀ P(t₀) x₀ ≤ continuousLqrCost Q R X t₀ t₁ x u`.
-/
theorem continuousLqrCost_optimal_le {A P Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {X : Matrix n n ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    {x₀ : n → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (hPsymm : ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm)
    (hRPSD : ∀ τ ∈ uIcc t₀ t₁, (R τ).PosSemidef)
    (hRunit : ∀ τ ∈ uIcc t₀ t₁, R τ * (R τ)⁻¹ = 1)
    (hPt₁ : P t₁ = X)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ)
    (hx₀ : x t₀ = x₀)
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + B τ *ᵥ u τ) τ)
    (hint_cost : IntervalIntegrable
      (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) + u τ ⬝ᵥ (R τ *ᵥ u τ)) volume t₀ t₁)
    (hint_res : IntervalIntegrable
      (fun τ ↦ (u τ + careGain (B τ) (R τ) (P τ) *ᵥ x τ) ⬝ᵥ
        (R τ *ᵥ (u τ + careGain (B τ) (R τ) (P τ) *ᵥ x τ))) volume t₀ t₁) :
    x₀ ⬝ᵥ (P t₀ *ᵥ x₀) ≤ continuousLqrCost Q R X t₀ t₁ x u := by
  have hRsymm : ∀ τ ∈ uIcc t₀ t₁, (R τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hRPSD τ hτ).isHermitian
  rw [continuousLqrCost_eq_completion_of_squares hPsymm hRsymm hRunit hPt₁ hP hx hint_cost
    hint_res, hx₀]
  exact le_add_of_nonneg_right <| intervalIntegral.integral_nonneg ht fun τ hτ ↦
    posSemidef_quad_nonneg (hRPSD τ (uIcc_of_le ht ▸ hτ)) _

/-- **Pointwise uniqueness of the optimal finite-horizon LQR control.** When `t₀ < t₁`, `B`, `R`,
and `u` are continuous on `Icc t₀ t₁`, and `(R τ).PosDef` on `Icc t₀ t₁`, a trajectory-control
pair `(x, u)` attains the optimal cost `x₀ᵀ P(t₀) x₀` if and only if
`u(τ) = -careGain (B τ) (R τ) (P τ) *ᵥ x(τ)` throughout `Icc t₀ t₁`. -/
theorem continuousLqrCost_eq_optimal_iff {A P Q : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {X : Matrix n n ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    {x₀ : n → ℝ} {t₀ t₁ : ℝ} (hlt : t₀ < t₁)
    (hB : ContinuousOn B (Icc t₀ t₁)) (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hPsymm : ∀ τ ∈ uIcc t₀ t₁, (P τ).IsSymm) (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef)
    (hPt₁ : P t₁ = X)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual (A τ) (B τ) (R τ)⁻¹ (Q τ) (P τ)) τ)
    (hx₀ : x t₀ = x₀)
    (hx : ∀ τ ∈ uIcc t₀ t₁, HasDerivAt x (A τ *ᵥ x τ + B τ *ᵥ u τ) τ)
    (hu : ContinuousOn u (Icc t₀ t₁))
    (hint_cost : IntervalIntegrable
      (fun τ ↦ x τ ⬝ᵥ (Q τ *ᵥ x τ) + u τ ⬝ᵥ (R τ *ᵥ u τ)) volume t₀ t₁) :
    continuousLqrCost Q R X t₀ t₁ x u = x₀ ⬝ᵥ (P t₀ *ᵥ x₀) ↔
      EqOn u (fun τ ↦ -(careGain (B τ) (R τ) (P τ) *ᵥ x τ)) (Icc t₀ t₁) := by
  have hKx_cont : ContinuousOn (fun τ ↦ careGain (B τ) (R τ) (P τ) *ᵥ x τ) (Icc t₀ t₁) :=
    continuousOn_matrix_mulVec (continuousOn_matrix_mul (continuousOn_matrix_mul
      (continuousOn_posDef_inv hR_cont hR) (continuousOn_matrix_transpose hB))
      (continuousOn_matrix_of_hasDerivAt hlt.le hP)) (continuousOn_vec_of_hasDerivAt hlt.le hx)
  set δ : ℝ → m → ℝ := fun τ ↦ u τ + careGain (B τ) (R τ) (P τ) *ᵥ x τ
  have hφ_cont : ContinuousOn (fun τ ↦ δ τ ⬝ᵥ (R τ *ᵥ δ τ)) (Icc t₀ t₁) :=
    continuousOn_quadForm hR_cont (hu.add hKx_cont)
  have hint_res : IntervalIntegrable (fun τ ↦ δ τ ⬝ᵥ (R τ *ᵥ δ τ)) volume t₀ t₁ :=
    (uIcc_of_le hlt.le ▸ hφ_cont).intervalIntegrable
  have hRsymm : ∀ τ ∈ uIcc t₀ t₁, (R τ).IsSymm := fun τ hτ ↦
    isHermitian_iff_isSymm.mp (hR τ (uIcc_of_le hlt.le ▸ hτ)).isHermitian
  have hRunit : ∀ τ ∈ uIcc t₀ t₁, R τ * (R τ)⁻¹ = 1 := fun τ hτ ↦
    Matrix.mul_nonsing_inv (R τ) (hR τ (uIcc_of_le hlt.le ▸ hτ)).det_pos.ne'.isUnit
  rw [continuousLqrCost_eq_completion_of_squares hPsymm hRsymm hRunit hPt₁ hP hx hint_cost
    hint_res, hx₀, add_eq_left]
  refine ⟨fun hint0 τ hτ ↦ ?_, fun heq ↦ ?_⟩
  · have hq0 := eq_zero_of_continuousOn_nonneg_integral_nonpos hlt hφ_cont
      (fun s hs ↦ posSemidef_quad_nonneg (hR s hs).posSemidef (δ s)) hint0.le τ hτ
    refine add_eq_zero_iff_eq_neg.mp ?_
    by_contra hne
    have hpos : 0 < δ τ ⬝ᵥ (R τ *ᵥ δ τ) := by
      simpa only [star_trivial] using (hR τ hτ).dotProduct_mulVec_pos hne
    linarith
  · have hcongr : ∫ τ in t₀..t₁, δ τ ⬝ᵥ (R τ *ᵥ δ τ) = ∫ _ in t₀..t₁, (0 : ℝ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        simp [δ, add_eq_zero_iff_eq_neg.mpr (heq (uIcc_of_le hlt.le ▸ hτ))]
    rw [hcongr, intervalIntegral.integral_zero]

end CompletionAndOptimality

/-! ### 4. Observability criterion for positive definiteness of backward DRE solutions -/

section ObservabilityCriterion

/-- **Observability implies positive definiteness of backward Riccati solutions for `t < t₁`.**
For constant `A`, constant positive-semidefinite `Q` with `IsObservable A Q`, continuous `B, R` on
`Icc t₀ t₁` with `(R τ).PosDef`, positive-semidefinite terminal cost `X`, and backward Riccati
solution `P` with `P t₁ = X`, `P(t)` is positive definite at every `t ∈ Set.Ico t₀ t₁`. -/
theorem posDef_of_hasDerivAt_backwardRiccati_of_isObservable
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {A Q X : Matrix n n ℝ} {P : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ} {t₀ t₁ t : ℝ}
    (hB : ContinuousOn B (Icc t₀ t₁)) (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hQ : Q.PosSemidef) (hobs : IsObservable A Q)
    (hR : ∀ τ ∈ Icc t₀ t₁, (R τ).PosDef) (hX : X.PosSemidef) (hPt₁ : P t₁ = X)
    (hP : ∀ τ ∈ uIcc t₀ t₁,
      HasDerivAt P (-careResidual A (B τ) (R τ)⁻¹ Q (P τ)) τ)
    (ht : t ∈ Ico t₀ t₁) : (P t).PosDef := by
  have ht₀₁ : t₀ ≤ t₁ := ht.1.trans ht.2.le
  have hP_psd := posSemidef_of_hasDerivAt_backwardRiccati ht₀₁ continuousOn_const hB
    continuousOn_const hR_cont (fun _ _ ↦ hQ) hR (hPt₁.symm ▸ hX) hP
  have ht_mem : t ∈ Icc t₀ t₁ := ⟨ht.1, ht.2.le⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨(hP_psd t ht_mem).isHermitian, fun x₀ hx₀ ↦ ?_⟩
  rw [star_trivial]
  refine lt_of_le_of_ne (posSemidef_quad_nonneg (hP_psd t ht_mem) x₀) fun hquad_zero ↦ ?_
  have hsub : Icc t t₁ ⊆ Icc t₀ t₁ := Icc_subset_Icc_left ht.1
  have hsub_u : uIcc t t₁ ⊆ uIcc t₀ t₁ := uIcc_of_le ht.2.le ▸ uIcc_of_le ht₀₁ ▸ hsub
  have hP_sub : ContinuousOn P (Icc t t₁) := (continuousOn_matrix_of_hasDerivAt ht₀₁ hP).mono hsub
  obtain ⟨xStar, hx_cont, hx_init, hx_cl, hx_ol, _⟩ :=
    exists_hasDerivAt_continuousLqrOptimalTrajectory ht.2.le continuousOn_const (hB.mono hsub)
      (hR_cont.mono hsub) (fun τ hτ ↦ (hR τ (hsub hτ)).det_pos.ne'.isUnit) hP_sub x₀
  let uStar : ℝ → m → ℝ := fun τ ↦ -(careGain (B τ) (R τ) (P τ) *ᵥ xStar τ)
  have hu_cont : ContinuousOn uStar (Icc t t₁) := (continuousOn_matrix_mulVec
    (continuousOn_matrix_mul (continuousOn_matrix_mul (continuousOn_posDef_inv (hR_cont.mono hsub)
      fun τ hτ ↦ hR τ (hsub hτ)) (continuousOn_matrix_transpose (hB.mono hsub))) hP_sub)
    hx_cont.continuousOn).neg
  have hstage_cont : ContinuousOn
      (fun τ ↦ xStar τ ⬝ᵥ (Q *ᵥ xStar τ) + uStar τ ⬝ᵥ (R τ *ᵥ uStar τ)) (Icc t t₁) :=
    (continuousOn_quadForm continuousOn_const hx_cont.continuousOn).add
      (continuousOn_quadForm (hR_cont.mono hsub) hu_cont)
  have hopt := continuousLqrCost_optimal_eq
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp (hP_psd τ (hsub (uIcc_of_le ht.2.le ▸ hτ))).isHermitian)
    (fun τ hτ ↦ isHermitian_iff_isSymm.mp (hR τ (hsub (uIcc_of_le ht.2.le ▸ hτ))).isHermitian)
    (fun τ hτ ↦ Matrix.mul_nonsing_inv (R τ)
      (hR τ (hsub (uIcc_of_le ht.2.le ▸ hτ))).det_pos.ne'.isUnit)
    hPt₁ (fun τ hτ ↦ hP τ (hsub_u hτ)) hx_init hx_cl
    (uIcc_of_le ht.2.le ▸ hstage_cont).intervalIntegrable
  rw [← hquad_zero, continuousLqrCost_def] at hopt
  have hX_nn : 0 ≤ xStar t₁ ⬝ᵥ (X *ᵥ xStar t₁) := posSemidef_quad_nonneg hX (xStar t₁)
  have hstage_zero := eq_zero_of_continuousOn_nonneg_integral_nonpos ht.2 hstage_cont
    (fun τ hτ ↦ add_nonneg (posSemidef_quad_nonneg hQ (xStar τ))
      (posSemidef_quad_nonneg (hR τ (hsub hτ)).posSemidef (uStar τ)))
    (by linarith)
  have hu_zero : ∀ τ ∈ Icc t t₁, uStar τ = 0 := fun τ hτ ↦ by
    have hq1 := posSemidef_quad_nonneg hQ (xStar τ)
    by_contra hne
    have hpos : 0 < uStar τ ⬝ᵥ (R τ *ᵥ uStar τ) := by
      simpa only [star_trivial] using (hR τ (hsub hτ)).dotProduct_mulVec_pos hne
    linarith [hstage_zero τ hτ]
  have hQx_zero : ∀ τ ∈ Icc t t₁, Q *ᵥ xStar τ = 0 := fun τ hτ ↦
    mulVec_eq_zero_of_quad_eq_zero hQ (by simpa [hu_zero τ hτ] using hstage_zero τ hτ)
  have hx_exp := eq_exp_smul_mulVec_of_hasDerivAt_zero ht.2.le hx_cont.continuousOn
    fun τ hτ ↦ by
      have hu0 := hu_zero τ (Ioo_subset_Icc_self hτ)
      simpa only [uStar, hu0, mulVec_zero, add_zero] using
        hx_ol τ (uIcc_of_le ht.2.le ▸ Ioo_subset_Icc_self hτ)
  have hiter : ∀ k : ℕ, ∀ τ ∈ Ioo t t₁,
      (Q * A ^ k) *ᵥ (NormedSpace.exp ((τ - t) • A) *ᵥ x₀) = 0 := fun k ↦ by
    induction k with
    | zero =>
      intro τ hτ
      simpa [hx_exp τ (Ioo_subset_Icc_self hτ), hx_init] using
        hQx_zero τ (Ioo_subset_Icc_self hτ)
    | succ k ih =>
      intro τ hτ
      have hd0 : HasDerivAt
          (fun r : ℝ ↦ (Q * A ^ k) *ᵥ (NormedSpace.exp ((r - t) • A) *ᵥ x₀)) 0 τ :=
        (hasDerivAt_const τ (0 : n → ℝ)).congr_of_eventuallyEq <| by
          filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with r hr; exact ih r hr
      have hd1 : HasDerivAt
          (fun r : ℝ ↦ (Q * A ^ k) *ᵥ (NormedSpace.exp ((r - t) • A) *ᵥ x₀))
          ((Q * A ^ (k + 1)) *ᵥ (NormedSpace.exp ((τ - t) • A) *ᵥ x₀)) τ := by
        have hsub_d : HasDerivAt (fun r : ℝ ↦ r - t) 1 τ := by
          simpa using (hasDerivAt_id τ).sub_const t
        refine ((Q * A ^ k).mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt τ
          ((hasDerivAt_exp_smul_mulVec A x₀ (τ - t)).scomp τ hsub_d)).congr_deriv ?_
        change (Q * A ^ k) *ᵥ (1 • ((A * NormedSpace.exp ((τ - t) • A)) *ᵥ x₀)) = _
        rw [one_smul, mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc,
          Matrix.mul_assoc Q (A ^ k) A, ← pow_succ]
      exact hd1.unique hd0
  have hs₀ : (t + t₁) / 2 ∈ Ioo t t₁ := ⟨by linarith [ht.2], by linarith [ht.2]⟩
  have hy0 : NormedSpace.exp (((t + t₁) / 2 - t) • A) *ᵥ x₀ = 0 :=
    isObservable_iff_forall_eq_zero.mp hobs _ fun k ↦ hiter k ((t + t₁) / 2) hs₀
  have hexp_inv :
      NormedSpace.exp ((-((t + t₁) / 2 - t)) • A) *
        NormedSpace.exp (((t + t₁) / 2 - t) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
      ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
  exact hx₀ <| by
    calc x₀ = (NormedSpace.exp ((-((t + t₁) / 2 - t)) • A) *
            NormedSpace.exp (((t + t₁) / 2 - t) • A)) *ᵥ x₀ := by rw [hexp_inv, one_mulVec]
      _ = NormedSpace.exp ((-((t + t₁) / 2 - t)) • A) *ᵥ
            (NormedSpace.exp (((t + t₁) / 2 - t) • A) *ᵥ x₀) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hy0, mulVec_zero]

end ObservabilityCriterion

/-! ### 5. Concrete `Fin 2` positive and negative witnesses -/

section Witnesses

/-- **Positive `Fin 2` harmonic-oscillator witness.** For the harmonic oscillator `A` on `Fin 2`
with `B = [[0], [1]]`, rank-1 observable `Q = [[1, 0], [0, 0]]` (`Q.PosSemidef`, `¬ Q.PosDef`),
`R = 1`, and terminal cost `X = 0` on `[0, 1]`, the backward Riccati solution satisfies
`(P 0).PosDef`, giving strictly positive optimal cost `0 < x₀ᵀ P(0) x₀` attained by the
closed-loop trajectory for `x₀ = [1, 0]`. -/
theorem continuousLqr_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    Q.PosSemidef ∧ ¬ Q.PosDef ∧ IsObservable A Q ∧
      ∃ P : ℝ → Matrix (Fin 2) (Fin 2) ℝ, P 1 = 0 ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, (P τ).IsSymm ∧ (P τ).PosSemidef) ∧
        (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt P (-careResidual A B R⁻¹ Q (P τ)) τ) ∧
        (P 0).PosDef ∧ 0 < x₀ ⬝ᵥ (P 0 *ᵥ x₀) ∧
        ∃ xStar : ℝ → Fin 2 → ℝ, Continuous xStar ∧ xStar 0 = x₀ ∧
          (∀ τ ∈ uIcc (0 : ℝ) 1,
            HasDerivAt xStar (careClosedLoop A B R (P τ) *ᵥ xStar τ) τ) ∧
          continuousLqrCost (fun _ ↦ Q) (fun _ ↦ R) 0 0 1 xStar
            (fun τ ↦ -(careGain B R (P τ) *ᵥ xStar τ)) = x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
  intro A B Q R x₀
  have hQ_psd : Q.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl), fun v ↦ ?_⟩
    have hq : v ⬝ᵥ (Q *ᵥ v) = (v 0) ^ 2 := by simp [Q, dotProduct, mulVec, Fin.sum_univ_two, sq]
    rw [star_trivial, hq]; exact sq_nonneg _
  have hQ_not_pd : ¬ Q.PosDef := fun hpd ↦ by
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have hpos : 0 < e₁ ⬝ᵥ (Q *ᵥ e₁) := by
      simpa only [star_trivial] using
        hpd.dotProduct_mulVec_pos (fun h ↦ by simpa [e₁] using congrFun h 1)
    have hzero : e₁ ⬝ᵥ (Q *ᵥ e₁) = 0 := by simp [Q, e₁, dotProduct, mulVec]
    linarith
  have hobs : IsObservable A Q := isObservable_iff_forall_eq_zero.mpr fun v hv ↦ by
    have hv0 : v 0 = 0 := by
      simpa [Q, dotProduct, mulVec, Fin.sum_univ_two] using congrFun (hv 0) 0
    have hv1 : v 1 = 0 := by
      simpa [Q, A, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two] using congrFun (hv 1) 0
    ext i; fin_cases i <;> assumption
  obtain ⟨P, hP1, hP_prop, hP_deriv, _⟩ := exists_unique_hasDerivAt_backwardRiccati_posSemidef
    (A := fun _ ↦ A) (B := fun _ ↦ B) (Q := fun _ ↦ Q) (R := fun _ ↦ R) (X := 0)
    (t₀ := 0) (t₁ := 1) zero_le_one continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const PosSemidef.zero (fun _ _ ↦ hQ_psd) (fun _ _ ↦ PosDef.one)
  have hP0_pd : (P 0).PosDef := posDef_of_hasDerivAt_backwardRiccati_of_isObservable
    (B := fun _ ↦ B) (R := fun _ ↦ R) continuousOn_const continuousOn_const hQ_psd hobs
    (fun _ _ ↦ PosDef.one) PosSemidef.zero hP1 hP_deriv ⟨le_rfl, zero_lt_one⟩
  have hcost_pos : 0 < x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
    simpa only [star_trivial] using
      hP0_pd.dotProduct_mulVec_pos (fun h ↦ by simpa [x₀] using congrFun h 0)
  have hP_cont : ContinuousOn P (Icc 0 1) :=
    continuousOn_matrix_of_hasDerivAt zero_le_one hP_deriv
  obtain ⟨xStar, hx_cont, hx_init, hx_cl, _, _⟩ :=
    exists_hasDerivAt_continuousLqrOptimalTrajectory (A := fun _ ↦ A) (B := fun _ ↦ B)
      (R := fun _ ↦ R) zero_le_one continuousOn_const continuousOn_const continuousOn_const
      (fun _ _ ↦ PosDef.one.det_pos.ne'.isUnit) hP_cont x₀
  have hu_cont : ContinuousOn (fun τ ↦ -(careGain B R (P τ) *ᵥ xStar τ)) (Icc 0 1) :=
    (continuousOn_matrix_mulVec (continuousOn_matrix_mul
      (continuousOn_matrix_mul continuousOn_const continuousOn_const) hP_cont)
      hx_cont.continuousOn).neg
  have hint_cost : IntervalIntegrable
      (fun τ ↦ xStar τ ⬝ᵥ (Q *ᵥ xStar τ) + (-(careGain B R (P τ) *ᵥ xStar τ)) ⬝ᵥ
        (R *ᵥ (-(careGain B R (P τ) *ᵥ xStar τ)))) volume 0 1 :=
    (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      ((continuousOn_quadForm continuousOn_const hx_cont.continuousOn).add
        (continuousOn_quadForm continuousOn_const hu_cont))).intervalIntegrable
  exact ⟨hQ_psd, hQ_not_pd, hobs, P, hP1, hP_prop, hP_deriv, hP0_pd, hcost_pos, xStar, hx_cont,
    hx_init, hx_cl, continuousLqrCost_optimal_eq
      (fun τ hτ ↦ (hP_prop τ (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hτ)).1)
      (fun _ _ ↦ isSymm_one) (fun _ _ ↦ Matrix.mul_nonsing_inv R PosDef.one.det_pos.ne'.isUnit)
      hP1 hP_deriv hx_init hx_cl hint_cost⟩

/-- **Negative unobservable `Fin 2` witness.** For `A = 0, B = 1, Q = 0, R = 1, X = 0` on
`[0, 1]`, the unique backward DRE solution is identically zero, so `P 0 = 0` and
`¬ (P 0).PosDef`. -/
theorem not_posDef_backwardRiccati_unobservable_fin_two_witness :
    let Z : Matrix (Fin 2) (Fin 2) ℝ := 0
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ P : ℝ → Matrix (Fin 2) (Fin 2) ℝ, P 1 = Z ∧
      (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt P (-careResidual Z I₂ I₂⁻¹ Z (P τ)) τ) ∧
      (∀ P' : ℝ → Matrix (Fin 2) (Fin 2) ℝ, P' 1 = Z →
        (∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt P' (-careResidual Z I₂ I₂⁻¹ Z (P' τ)) τ) →
        EqOn P' P (Icc (0 : ℝ) 1)) ∧
      P 0 = 0 ∧ ¬ (P 0).PosDef := by
  intro Z I₂
  let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
  have hP_deriv : ∀ τ ∈ uIcc (0 : ℝ) 1, HasDerivAt P (-careResidual Z I₂ I₂⁻¹ Z (P τ)) τ :=
    fun τ _ ↦ by
      rw [show -careResidual Z I₂ I₂⁻¹ Z (P τ) = 0 by rw [careResidual_def]; simp [P, Z]]
      exact hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const τ (0 : ℝ)
  have hnot_pd : ¬ (P 0).PosDef := fun hpd ↦ by
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have hpos : 0 < e₀ ⬝ᵥ (P 0 *ᵥ e₀) := by
      simpa only [star_trivial] using
        hpd.dotProduct_mulVec_pos (fun h ↦ by simpa [e₀] using congrFun h 0)
    simp [P] at hpos
  exact ⟨P, rfl, hP_deriv, fun P' hP'1 hP'_deriv ↦ eqOn_of_hasDerivAt_backwardRiccati zero_le_one
    continuousOn_const continuousOn_const continuousOn_const hP'1 hP'_deriv hP_deriv,
    rfl, hnot_pd⟩

end Witnesses

end Matrix
