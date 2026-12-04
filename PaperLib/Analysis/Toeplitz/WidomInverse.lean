/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Toeplitz.InfiniteMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Widom Block-Matrix Inversion and Quantitative Corner Asymptotics

Under standard Lean axioms, this module develops Widom's nine-block approximate inverse identity
for finite principal submatrices under simultaneous LU and UL factorizations (`approxInv`,
`widom_block_approx_inv_eq`) and quantitative asymptotic inversion bounds in max-row-sum operator
norm and entrywise `ℓ¹` norm (`widom_residual_bound`, `widom_asymptotic_inverse_poly`,
`widom_asymptotic_inverse`, `widom_asymptotic_upper_left`, `widom_asymptotic_lower_right`).

Both entrywise triangularity and cut-respecting block triangularity at `(a, b)` are supported, so
the same Widom theorems apply directly to scalar doubly infinite triangular factorizations as well
as `p × p` block-triangular Toeplitz factorizations.

## Main declarations

- `PaperLib.Widom.blockMul2332`, `PaperLib.Widom.blockMul2112`,
  `PaperLib.Widom.approxInv`, `PaperLib.Widom.errTerm1`,
  `PaperLib.Widom.errTerm2`, `PaperLib.Widom.widom_block_approx_inv_eq`:
  Widom's nine-block approximate inverse identity on the principal submatrix indexed by
  `[a, b - 1]`.
- `PaperLib.Widom.maxRowSumNorm`, `PaperLib.Widom.entryL1Norm`,
  `PaperLib.Widom.widom_residual_bound`,
  `PaperLib.Widom.widom_asymptotic_inverse_poly`,
  `PaperLib.Widom.widom_asymptotic_inverse`,
  `PaperLib.Widom.widom_asymptotic_upper_left`,
  `PaperLib.Widom.widom_asymptotic_lower_right`: quantitative residual bounds, eventual
  invertibility and operator-norm asymptotic inversion, and corner approximations.
-/

open scoped BigOperators
open Filter Finset Matrix

namespace PaperLib.Widom

public section

section WidomInverse

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma natAbs_sub_symm (i j : ℤ) : (i - j).natAbs = (j - i).natAbs := by
  rw [show i - j = -(j - i) by ring, Int.natAbs_neg]

/-! ### 1. Widom's nine-block approximate inverse identity -/

/-- Nine-block product `A_{23} B_{32}` restricted to `[a, b - 1] × [a, b - 1]`. -/
noncomputable def blockMul2332 (a b : ℤ) (A B : ℤ → ℤ → 𝕜) :
    Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) 𝕜 :=
  Matrix.of fun r s ↦ ∑' j : ℤ, if b ≤ j then A (midIdx a r) j * B j (midIdx a s) else 0

/-- Nine-block product `A_{21} B_{12}` restricted to `[a, b - 1] × [a, b - 1]`. -/
noncomputable def blockMul2112 (a b : ℤ) (A B : ℤ → ℤ → 𝕜) :
    Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) 𝕜 :=
  Matrix.of fun r s ↦ ∑' j : ℤ, if j < a then A (midIdx a r) j * B j (midIdx a s) else 0

/-- Widom's approximate inverse
`(G⁻¹)_{22} - Υ^{(1)}_{23} Λ^{(1)}_{32} - Λ^{(2)}_{21} Υ^{(2)}_{12}`. -/
noncomputable def approxInv (a b : ℤ) (Ginv Ups1 Lam1 Lam2 Ups2 : ℤ → ℤ → 𝕜) :
    Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) 𝕜 :=
  block22 a b Ginv - blockMul2332 a b Ups1 Lam1 - blockMul2112 a b Lam2 Ups2

/-- First Widom residual block `L^{(1)}_{21} U^{(1)}_{11} Υ^{(1)}_{13} Λ^{(1)}_{32}`. -/
noncomputable def errTerm1 (a b : ℤ) (L1 U1 Ups1 Lam1 : ℤ → ℤ → 𝕜) :
    Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) 𝕜 :=
  Matrix.of fun r s ↦ ∑' j₁ : ℤ, if j₁ < a then
      (∑' m : ℤ, if m < a then L1 (midIdx a r) m * U1 m j₁ else 0) *
      (∑' j₂ : ℤ, if b ≤ j₂ then Ups1 j₁ j₂ * Lam1 j₂ (midIdx a s) else 0) else 0

/-- Second Widom residual block `U^{(2)}_{23} L^{(2)}_{33} Λ^{(2)}_{31} Υ^{(2)}_{12}`. -/
noncomputable def errTerm2 (a b : ℤ) (U2 L2 Lam2 Ups2 : ℤ → ℤ → 𝕜) :
    Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) 𝕜 :=
  Matrix.of fun r s ↦ ∑' j₁ : ℤ, if b ≤ j₁ then
      (∑' m : ℤ, if b ≤ m then U2 (midIdx a r) m * L2 m j₁ else 0) *
      (∑' j₂ : ℤ, if j₂ < a then Lam2 j₁ j₂ * Ups2 j₂ (midIdx a s) else 0) else 0

@[simp, grind =] theorem blockMul2332_apply (a b : ℤ) (A B : ℤ → ℤ → 𝕜)
    (r s : Fin (b - a).toNat) : blockMul2332 a b A B r s =
      ∑' j : ℤ, if b ≤ j then A (a + (r.1 : ℤ)) j * B j (a + (s.1 : ℤ)) else 0 := by
  simp only [blockMul2332, Matrix.of_apply, midIdx_apply]

@[simp, grind =] theorem blockMul2112_apply (a b : ℤ) (A B : ℤ → ℤ → 𝕜)
    (r s : Fin (b - a).toNat) : blockMul2112 a b A B r s =
      ∑' j : ℤ, if j < a then A (a + (r.1 : ℤ)) j * B j (a + (s.1 : ℤ)) else 0 := by
  simp only [blockMul2112, Matrix.of_apply, midIdx_apply]

/-- Definitional expansion of `approxInv`. -/
theorem approxInv_def (a b : ℤ) (Ginv Ups1 Lam1 Lam2 Ups2 : ℤ → ℤ → 𝕜) :
    approxInv a b Ginv Ups1 Lam1 Lam2 Ups2 =
      block22 a b Ginv - blockMul2332 a b Ups1 Lam1 - blockMul2112 a b Lam2 Ups2 := by rfl

/-- Definitional expansion of `errTerm1`. -/
theorem errTerm1_def (a b : ℤ) (L1 U1 Ups1 Lam1 : ℤ → ℤ → 𝕜) (r s : Fin (b - a).toNat) :
    errTerm1 a b L1 U1 Ups1 Lam1 r s = ∑' j₁ : ℤ, if j₁ < a then
        (∑' m : ℤ, if m < a then L1 (a + (r.1 : ℤ)) m * U1 m j₁ else 0) *
        (∑' j₂ : ℤ, if b ≤ j₂ then Ups1 j₁ j₂ * Lam1 j₂ (a + (s.1 : ℤ)) else 0) else 0 := by
  simp only [errTerm1, Matrix.of_apply, midIdx_apply]

/-- Definitional expansion of `errTerm2`. -/
theorem errTerm2_def (a b : ℤ) (U2 L2 Lam2 Ups2 : ℤ → ℤ → 𝕜) (r s : Fin (b - a).toNat) :
    errTerm2 a b U2 L2 Lam2 Ups2 r s = ∑' j₁ : ℤ, if b ≤ j₁ then
        (∑' m : ℤ, if b ≤ m then U2 (a + (r.1 : ℤ)) m * L2 m j₁ else 0) *
        (∑' j₂ : ℤ, if j₂ < a then Lam2 j₁ j₂ * Ups2 j₂ (a + (s.1 : ℤ)) else 0) else 0 := by
  simp only [errTerm2, Matrix.of_apply, midIdx_apply]

private lemma summable_if_of_summable {α : Type*} {p : α → Prop} [DecidablePred p]
    {f : α → 𝕜} (hf : Summable fun x ↦ ‖f x‖) : Summable (fun x ↦ if p x then f x else 0) :=
  Summable.of_norm_bounded hf fun x ↦ by split_ifs <;> simp

private lemma summable_norm_if {α : Type*} {p : α → Prop} [DecidablePred p]
    {f : α → 𝕜} (hf : Summable fun x ↦ ‖f x‖) : Summable (fun x ↦ ‖if p x then f x else 0‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ by split_ifs <;> simp) hf

private lemma sum_fin_eq_tsum_Ico {a b : ℤ} (f : ℤ → 𝕜) :
    (∑ r : Fin (b - a).toNat, f (a + (r.1 : ℤ))) =
      ∑' x : ℤ, if a ≤ x ∧ x < b then f x else 0 := by
  symm
  rw [tsum_eq_sum (s := Finset.Ico a b)]
  · by_cases hab : a < b
    · refine Finset.sum_nbij'
        (fun x ↦ if hx : a ≤ x ∧ x < b then ⟨(x - a).toNat, by omega⟩ else ⟨0, by omega⟩)
        (fun r ↦ a + (r.1 : ℤ))
        (fun _ _ ↦ Finset.mem_univ _) (fun r _ ↦ by simp only [Finset.mem_Ico]; omega)
        (fun x hx ↦ by simp only [Finset.mem_Ico] at hx; simp only [hx.1, hx.2, and_self,
          ↓reduceDIte]; omega)
        (fun r _ ↦ by ext; simp [show a ≤ a + (r.1 : ℤ) ∧ a + (r.1 : ℤ) < b by omega])
        (fun x hx ↦ by
          simp only [Finset.mem_Ico] at hx
          simp only [hx.1, hx.2, and_self, ↓reduceDIte, ↓reduceIte]
          congr 1; omega)
    · have h0 : (b - a).toNat = 0 := by omega
      have hempty : Finset.Ico a b = ∅ := Finset.Ico_eq_empty hab
      rw [hempty, Finset.sum_empty, h0, Finset.univ_eq_empty, Finset.sum_empty]
  · intro x hx; simp only [Finset.mem_Ico] at hx; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma tsum_int_split_three {a b : ℤ} (hab : a ≤ b) {f : ℤ → 𝕜}
    (hf : Summable fun x ↦ ‖f x‖) :
    (∑' x : ℤ, f x) = (∑' x : ℤ, if x < a then f x else 0) +
      (∑ r : Fin (b - a).toNat, f (a + (r.1 : ℤ))) + (∑' x : ℤ, if b ≤ x then f x else 0) := by
  have h1 := summable_if_of_summable (p := fun x : ℤ ↦ x < a) hf
  have h2 := summable_if_of_summable (p := fun x : ℤ ↦ a ≤ x ∧ x < b) hf
  have h3 := summable_if_of_summable (p := fun x : ℤ ↦ b ≤ x) hf
  rw [sum_fin_eq_tsum_Ico, ← h1.tsum_add h2, ← (h1.add h2).tsum_add h3]
  exact tsum_congr fun x ↦ by split_ifs <;> first | omega | simp

private lemma summable_poly_mul_tsum_if_exp {A B C : ℤ → ℤ → 𝕜} {M R ρ : ℝ} {d : ℕ}
    (hA : HasPolyGrowth A M d) (hB : HasExpDecay B R ρ) (hC : HasExpDecay C R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (q : ℤ → Prop) [DecidablePred q] (i s : ℤ) :
    Summable (fun m : ℤ ↦ ‖A i m * (∑' k : ℤ, if q k then B m k * C k s else 0)‖) := by
  have hprod : Summable (fun p : ℤ × ℤ ↦ ‖A i p.1 * B p.1 p.2 * C p.2 s‖) :=
    summable_prod_poly_exp_exp hA hB hC hρ0 hρ1 i s
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hprod.prod
  have hs1 := summable_norm_if (p := q) (hB.summable_mul hC hρ0 hρ1 m s)
  calc ‖A i m * (∑' k : ℤ, if q k then B m k * C k s else 0)‖
      = ‖A i m‖ * ‖∑' k : ℤ, if q k then B m k * C k s else 0‖ := norm_mul _ _
    _ ≤ ‖A i m‖ * ∑' k : ℤ, ‖if q k then B m k * C k s else 0‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs1) (norm_nonneg _)
    _ = ∑' k : ℤ, ‖A i m‖ * ‖if q k then B m k * C k s else 0‖ := tsum_mul_left.symm
    _ ≤ ∑' k : ℤ, ‖A i m * B m k * C k s‖ :=
        (hs1.mul_left _).tsum_le_tsum (fun k ↦ by
          split_ifs
          · rw [norm_mul, norm_mul, norm_mul, mul_assoc]
          · simp only [norm_zero, mul_zero]; exact norm_nonneg _) (hprod.prod_factor m)

private lemma tsum_comm_poly_exp_exp_if {A B C : ℤ → ℤ → 𝕜} {M R ρ : ℝ} {d : ℕ}
    (hA : HasPolyGrowth A M d) (hB : HasExpDecay B R ρ) (hC : HasExpDecay C R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (p q : ℤ → Prop) [DecidablePred p] [DecidablePred q] (i s : ℤ) :
    (∑' m : ℤ, if p m then A i m * (∑' k : ℤ, if q k then B m k * C k s else 0) else 0) =
      ∑' k : ℤ, if q k then (∑' m : ℤ, if p m then A i m * B m k else 0) * C k s else 0 := by
  have hprod : Summable (Function.uncurry fun m k : ℤ ↦
      if p m ∧ q k then A i m * B m k * C k s else 0) :=
    (summable_norm_if (summable_prod_poly_exp_exp hA hB hC hρ0 hρ1 i s)).of_norm
  have hL : (∑' m : ℤ, if p m then A i m * (∑' k : ℤ, if q k then B m k * C k s else 0) else 0) =
      ∑' m : ℤ, ∑' k : ℤ, if p m ∧ q k then A i m * B m k * C k s else 0 :=
    tsum_congr fun m ↦ by
      by_cases hm : p m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), ← tsum_mul_left]
        exact tsum_congr fun k ↦ by by_cases hk : q k <;> simp [hm, hk, mul_assoc]
      · simp [hm]
  have hR : (∑' k : ℤ, if q k then (∑' m : ℤ, if p m then A i m * B m k else 0) * C k s else 0) =
      ∑' k : ℤ, ∑' m : ℤ, if p m ∧ q k then A i m * B m k * C k s else 0 :=
    tsum_congr fun k ↦ by
      by_cases hk : q k
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), ← tsum_mul_right]
        exact tsum_congr fun m ↦ by by_cases hm : p m <;> simp [hm, hk]
      · simp [hk]
  rw [hL, hR]
  exact (hprod.tsum_comm' (fun m ↦ hprod.prod_factor m)
    (fun k ↦ hprod.prod_symm.prod_factor k)).symm

private lemma widom_half_block_cancel {a b ir js : ℤ} {G Ginv A B : ℤ → ℤ → 𝕜} {M R ρ : ℝ} {d : ℕ}
    (hG_poly : HasPolyGrowth G M d) (hA_exp : HasExpDecay A R ρ) (hB_exp : HasExpDecay B R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {p q : ℤ → Prop} [DecidablePred p] [DecidablePred q]
    (hdisj : ∀ m : ℤ, ¬ (p m ∧ (a ≤ m ∧ m < b)))
    (hGinv_p : ∀ m : ℤ, p m → Ginv m js = ∑' k : ℤ, if q k then A m k * B k js else 0)
    (hGA_zero : ∀ j₂ : ℤ, q j₂ → (∑' m : ℤ, G ir m * A m j₂) = 0) :
    (∑' m : ℤ, if p m then G ir m * Ginv m js else 0) +
      (∑ t : Fin (b - a).toNat, G ir (a + (t.1 : ℤ)) *
        (∑' j₂ : ℤ, if q j₂ then A (a + (t.1 : ℤ)) j₂ * B j₂ js else 0)) =
      -(∑' j₁ : ℤ, if ¬ (p j₁ ∨ (a ≤ j₁ ∧ j₁ < b)) then
        G ir j₁ * (∑' j₂ : ℤ, if q j₂ then A j₁ j₂ * B j₂ js else 0) else 0) := by
  have hsum_p : (∑' m : ℤ, if p m then G ir m * Ginv m js else 0) =
      ∑' m : ℤ, if p m then G ir m * (∑' j₂ : ℤ, if q j₂ then A m j₂ * B j₂ js else 0) else 0 :=
    tsum_congr fun m ↦ by
      by_cases hm : p m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
          hGinv_p m hm]
      · simp [hm]
  have hpn := summable_poly_mul_tsum_if_exp hG_poly hA_exp hB_exp hρ0 hρ1 q ir js
  have hfin := sum_fin_eq_tsum_Ico (a := a) (b := b)
    (fun m ↦ G ir m * (∑' j₂ : ℤ, if q j₂ then A m j₂ * B j₂ js else 0))
  rw [hsum_p, hfin, ← (summable_if_of_summable (p := p) hpn).tsum_add
    (summable_if_of_summable (p := fun m ↦ a ≤ m ∧ m < b) hpn)]
  have hmerge :
      (∑' m : ℤ,
        ((if p m then G ir m * (∑' j₂ : ℤ, if q j₂ then A m j₂ * B j₂ js else 0) else 0) +
         (if a ≤ m ∧ m < b then
           G ir m * (∑' j₂ : ℤ, if q j₂ then A m j₂ * B j₂ js else 0) else 0))) =
      ∑' m : ℤ, if p m ∨ (a ≤ m ∧ m < b) then
        G ir m * (∑' j₂ : ℤ, if q j₂ then A m j₂ * B j₂ js else 0) else 0 :=
    tsum_congr fun m ↦ by
      have hd := hdisj m
      by_cases h1 : p m <;> by_cases h2 : a ≤ m ∧ m < b <;> simp [h1, h2] at hd ⊢
  rw [hmerge, tsum_comm_poly_exp_exp_if hG_poly hA_exp hB_exp hρ0 hρ1
    (fun m ↦ p m ∨ (a ≤ m ∧ m < b)) q ir js]
  have hneg : (∑' j₂ : ℤ, if q j₂ then
      (∑' m : ℤ, if p m ∨ (a ≤ m ∧ m < b) then G ir m * A m j₂ else 0) * B j₂ js else 0) =
      -(∑' j₂ : ℤ, if q j₂ then
        (∑' j₁ : ℤ, if ¬ (p j₁ ∨ (a ≤ j₁ ∧ j₁ < b)) then G ir j₁ * A j₁ j₂ else 0) * B j₂ js
        else 0) := by
    rw [← tsum_neg]; refine tsum_congr fun j₂ ↦ ?_
    by_cases hj₂ : q j₂
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₂ h), ite_eq_left_iff.mpr (fun h ↦ absurd hj₂ h),
        ← neg_mul]; congr 1
      have hsn := hG_poly.summable_mul_of_hasExpDecay hA_exp hρ0 hρ1 ir j₂
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← (summable_if_of_summable (p := fun m ↦ p m ∨ (a ≤ m ∧ m < b)) hsn).tsum_add
        (summable_if_of_summable (p := fun m ↦ ¬ (p m ∨ (a ≤ m ∧ m < b))) hsn)]
      exact (tsum_congr fun m ↦ by
        by_cases hm : p m ∨ (a ≤ m ∧ m < b) <;> simp [hm]).trans (hGA_zero j₂ hj₂)
    · simp [hj₂]
  rw [hneg, ← tsum_comm_poly_exp_exp_if hG_poly hA_exp hB_exp hρ0 hρ1
    (fun j₁ ↦ ¬ (p j₁ ∨ (a ≤ j₁ ∧ j₁ < b))) q ir js]

/-- Widom's nine-block approximate inverse identity on `[a, b - 1]`. -/
theorem widom_block_approx_inv_eq {a b : ℤ} (hab : a ≤ b)
    {G Ginv L1 U1 L2 U2 Ups1 Lam1 Lam2 Ups2 : ℤ → ℤ → 𝕜} {M R ρ : ℝ} {d : ℕ}
    (hL1_bl : IsBlockLowerAt a b L1) (hU1_bu : IsBlockUpperAt a b U1)
    (hL2_bl : IsBlockLowerAt a b L2) (hU2_bu : IsBlockUpperAt a b U2)
    (hUps1_bu : IsBlockUpperAt a b Ups1) (hLam2_bl : IsBlockLowerAt a b Lam2)
    (hG_LU : G = zMul L1 U1) (hG_UL : G = zMul U2 L2)
    (hGinv_1 : Ginv = zMul Ups1 Lam1) (hGinv_2 : Ginv = zMul Lam2 Ups2)
    (hGGinv : zMul G Ginv = idMat)
    (hGUps1 : zMul G Ups1 = L1) (hGLam2 : zMul G Lam2 = U2)
    (hG_poly : HasPolyGrowth G M d)
    (hLam1_exp : HasExpDecay Lam1 R ρ) (hUps1_exp : HasExpDecay Ups1 R ρ)
    (hLam2_exp : HasExpDecay Lam2 R ρ) (hUps2_exp : HasExpDecay Ups2 R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    block22 a b G * approxInv a b Ginv Ups1 Lam1 Lam2 Ups2 =
      1 + errTerm1 a b L1 U1 Ups1 Lam1 + errTerm2 a b U2 L2 Lam2 Ups2 := by
  have hGinv_exp_sum : ∀ i s : ℤ, Summable (fun m : ℤ ↦ ‖G i m * Ginv m s‖) := fun i s ↦ by
    obtain ⟨_, _, hGinv_exp⟩ := hUps1_exp.zMul_of_lt hLam1_exp hρ0
      (show ρ < (ρ + 1) / 2 by linarith) (show (ρ + 1) / 2 < 1 by linarith)
    rw [← hGinv_1] at hGinv_exp
    exact hG_poly.summable_mul_of_hasExpDecay hGinv_exp (by linarith) (by linarith) i s
  ext r s
  set ir : ℤ := a + (r.1 : ℤ); set js : ℤ := a + (s.1 : ℤ)
  have hir_a : a ≤ ir := by dsimp only [ir]; omega
  have hir_b : ir < b := by dsimp only [ir]; omega
  rw [Matrix.mul_apply, approxInv_def]
  simp only [Matrix.sub_apply, block22_apply, blockMul2332_apply, blockMul2112_apply,
    mul_sub, Finset.sum_sub_distrib]
  have hGGinv_pt : (∑' m : ℤ, G ir m * Ginv m js) = idMat ir js := by
    simpa only [zMul_def] using congrFun (congrFun hGGinv ir) js
  have hG22_Ginv22 :
      (∑ t : Fin (b - a).toNat, G ir (a + (t.1 : ℤ)) * Ginv (a + (t.1 : ℤ)) js) =
        (1 : Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) 𝕜) r s
        - (∑' m : ℤ, if m < a then G ir m * Ginv m js else 0)
        - (∑' m : ℤ, if b ≤ m then G ir m * Ginv m js else 0) := by
    have hid :
        idMat (R := 𝕜) ir js = (1 : Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) 𝕜) r s := by
      simp only [idMat_apply, Matrix.one_apply, ir, js]
      simp [show a + (r.1 : ℤ) = a + (s.1 : ℤ) ↔ r = s from
        ⟨fun h ↦ by ext; omega, fun h ↦ by rw [h]⟩]
    rw [← hid, ← hGGinv_pt, tsum_int_split_three hab (hGinv_exp_sum ir js)]; ring
  have hterm_right :
      (∑' m : ℤ, if b ≤ m then G ir m * Ginv m js else 0) +
      (∑ t : Fin (b - a).toNat, G ir (a + (t.1 : ℤ)) *
        (∑' j₂ : ℤ, if b ≤ j₂ then Ups1 (a + (t.1 : ℤ)) j₂ * Lam1 j₂ js else 0)) =
      -(errTerm1 a b L1 U1 Ups1 Lam1 r s) := by
    rw [widom_half_block_cancel (a := a) (b := b) (ir := ir) (js := js)
      (p := fun m ↦ b ≤ m) (q := fun j₂ ↦ b ≤ j₂) hG_poly hUps1_exp hLam1_exp hρ0 hρ1
      (fun m ⟨_h1, _, _h2⟩ ↦ by omega)
      (fun m hm ↦ by
        rw [hGinv_1, zMul_def]; exact tsum_congr fun k ↦ by
          by_cases hk : b ≤ k
          · simp [hk]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
              (isBlockUpperAt_iff.mp hUps1_bu).2 m k hm (not_le.mp hk), zero_mul])
      (fun j₂ hj₂ ↦ by
        rw [show (∑' m : ℤ, G ir m * Ups1 m j₂) = L1 ir j₂ from by
            simpa only [zMul_def] using congrFun (congrFun hGUps1 ir) j₂,
          (isBlockLowerAt_iff.mp hL1_bl).2 ir j₂ hir_b hj₂])]
    congr 1; rw [errTerm1_def]; refine tsum_congr fun j₁ ↦ ?_
    by_cases hj₁ : j₁ < a
    · have hcond : ¬ (b ≤ j₁ ∨ (a ≤ j₁ ∧ j₁ < b)) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h)]
      congr 1; rw [hG_LU, zMul_def]; exact tsum_congr fun m ↦ by
        by_cases hm : m < a
        · simp [hm, ir]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
            (isBlockUpperAt_iff.mp hU1_bu).1 m j₁ (not_lt.mp hm) hj₁, mul_zero]
    · have hcond : b ≤ j₁ ∨ (a ≤ j₁ ∧ j₁ < b) := by omega
      simp [hj₁, hcond]
  have hterm_left :
      (∑' m : ℤ, if m < a then G ir m * Ginv m js else 0) +
      (∑ t : Fin (b - a).toNat, G ir (a + (t.1 : ℤ)) *
        (∑' j₂ : ℤ, if j₂ < a then Lam2 (a + (t.1 : ℤ)) j₂ * Ups2 j₂ js else 0)) =
      -(errTerm2 a b U2 L2 Lam2 Ups2 r s) := by
    rw [widom_half_block_cancel (a := a) (b := b) (ir := ir) (js := js)
      (p := fun m ↦ m < a) (q := fun j₂ ↦ j₂ < a) hG_poly hLam2_exp hUps2_exp hρ0 hρ1
      (fun m ⟨_h1, _h2, _⟩ ↦ by omega)
      (fun m hm ↦ by
        rw [hGinv_2, zMul_def]; exact tsum_congr fun k ↦ by
          by_cases hk : k < a
          · simp [hk]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
              (isBlockLowerAt_iff.mp hLam2_bl).1 m k hm (not_lt.mp hk), zero_mul])
      (fun j₂ hj₂ ↦ by
        rw [show (∑' m : ℤ, G ir m * Lam2 m j₂) = U2 ir j₂ from by
            simpa only [zMul_def] using congrFun (congrFun hGLam2 ir) j₂,
          (isBlockUpperAt_iff.mp hU2_bu).1 ir j₂ hir_a hj₂])]
    congr 1; rw [errTerm2_def]; refine tsum_congr fun j₁ ↦ ?_
    by_cases hj₁ : b ≤ j₁
    · have hcond : ¬ (j₁ < a ∨ (a ≤ j₁ ∧ j₁ < b)) := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h)]
      congr 1; rw [hG_UL, zMul_def]; exact tsum_congr fun m ↦ by
        by_cases hm : b ≤ m
        · simp [hm, ir]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
            (isBlockLowerAt_iff.mp hL2_bl).2 m j₁ (not_le.mp hm) hj₁, mul_zero]
    · have hcond : j₁ < a ∨ (a ≤ j₁ ∧ j₁ < b) := by omega
      simp [hj₁, hcond]
  simp only [Matrix.add_apply]; rw [hG22_Ginv22]
  have hcomb :
      (1 : Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) 𝕜) r s
        - (∑' m : ℤ, if m < a then G ir m * Ginv m js else 0)
        - (∑' m : ℤ, if b ≤ m then G ir m * Ginv m js else 0)
        - (∑ t : Fin (b - a).toNat, G ir (a + (t.1 : ℤ)) *
            (∑' j₂ : ℤ, if b ≤ j₂ then Ups1 (a + (t.1 : ℤ)) j₂ * Lam1 j₂ js else 0))
        - (∑ t : Fin (b - a).toNat, G ir (a + (t.1 : ℤ)) *
            (∑' j₂ : ℤ, if j₂ < a then Lam2 (a + (t.1 : ℤ)) j₂ * Ups2 j₂ js else 0)) =
      (1 : Matrix (Fin (b - a).toNat) (Fin (b - a).toNat) 𝕜) r s
        - ((∑' m : ℤ, if b ≤ m then G ir m * Ginv m js else 0) +
           (∑ t : Fin (b - a).toNat, G ir (a + (t.1 : ℤ)) *
             (∑' j₂ : ℤ, if b ≤ j₂ then Ups1 (a + (t.1 : ℤ)) j₂ * Lam1 j₂ js else 0)))
        - ((∑' m : ℤ, if m < a then G ir m * Ginv m js else 0) +
           (∑ t : Fin (b - a).toNat, G ir (a + (t.1 : ℤ)) *
             (∑' j₂ : ℤ, if j₂ < a then Lam2 (a + (t.1 : ℤ)) j₂ * Ups2 j₂ js else 0))) := by ring
  rw [hcomb, hterm_right, hterm_left]; ring

/-! ### 4. Matrix norms, Widom residual bounds, and asymptotic inversion -/

/-- Entrywise `ℓ¹` matrix norm `entryL1Norm M = ∑ r, ∑ s, ‖M r s‖`. -/
noncomputable def entryL1Norm {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) : ℝ :=
  ∑ r : Fin m, ∑ s : Fin m, ‖M r s‖

/-- Maximum row-sum (`ℓ^∞` operator) matrix norm `maxRowSumNorm M = max_r ∑ s, ‖M r s‖`,
defined as `0` for `m = 0`. -/
noncomputable def maxRowSumNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) : ℝ :=
  if h : 0 < m then
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩) (fun r : Fin m ↦ ∑ s : Fin m, ‖M r s‖)
  else 0

/-- Definitional expansion of `entryL1Norm`. -/
theorem entryL1Norm_def {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) :
    entryL1Norm M = ∑ r : Fin m, ∑ s : Fin m, ‖M r s‖ := by rfl

/-- Definitional expansion of `maxRowSumNorm`. -/
theorem maxRowSumNorm_def {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) :
    maxRowSumNorm M = if h : 0 < m then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
        (fun r : Fin m ↦ ∑ s : Fin m, ‖M r s‖) else 0 := by rfl

/-- Nonnegativity of `entryL1Norm`. -/
theorem entryL1Norm_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) : 0 ≤ entryL1Norm M :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Nonnegativity of `maxRowSumNorm`. -/
theorem maxRowSumNorm_nonneg {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) : 0 ≤ maxRowSumNorm M := by
  rw [maxRowSumNorm_def]; split_ifs with h
  · exact le_trans (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.le_sup' (f := fun r : Fin m ↦ ∑ s : Fin m, ‖M r s‖) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every row `ℓ¹` sum is bounded by `maxRowSumNorm`. -/
theorem rowSum_le_maxRowSumNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) (r : Fin m) :
    (∑ s : Fin m, ‖M r s‖) ≤ maxRowSumNorm M := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 r)
  rw [maxRowSumNorm_def]; split_ifs
  exact Finset.le_sup' (f := fun i : Fin m ↦ ∑ s : Fin m, ‖M i s‖) (Finset.mem_univ r)

/-- Every matrix entry norm is bounded by `maxRowSumNorm`. -/
theorem norm_entry_le_maxRowSumNorm {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) (r s : Fin m) :
    ‖M r s‖ ≤ maxRowSumNorm M :=
  le_trans (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s))
    (rowSum_le_maxRowSumNorm M r)

/-- Characterization of upper bounds on `maxRowSumNorm` by uniform row-sum bounds. -/
theorem maxRowSumNorm_le_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) {C : ℝ} (hC : 0 ≤ C) :
    maxRowSumNorm M ≤ C ↔ ∀ r : Fin m, (∑ s : Fin m, ‖M r s‖) ≤ C :=
  ⟨fun h r ↦ le_trans (rowSum_le_maxRowSumNorm M r) h, fun h ↦ by
    rw [maxRowSumNorm_def]; split_ifs with hm
    · exact Finset.sup'_le _ _ fun r _ ↦ h r
    · exact hC⟩

/-- The `ℓ^∞` operator norm `maxRowSumNorm` is bounded by the entrywise `ℓ¹` norm. -/
theorem maxRowSumNorm_le_entryL1Norm {m : ℕ} (M : Matrix (Fin m) (Fin m) 𝕜) :
    maxRowSumNorm M ≤ entryL1Norm M :=
  (maxRowSumNorm_le_iff M (entryL1Norm_nonneg M)).mpr fun r ↦
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ r)

/-- Triangle inequality for `maxRowSumNorm`. -/
theorem maxRowSumNorm_add_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) 𝕜) :
    maxRowSumNorm (A + B) ≤ maxRowSumNorm A + maxRowSumNorm B :=
  (maxRowSumNorm_le_iff _ (add_nonneg (maxRowSumNorm_nonneg A) (maxRowSumNorm_nonneg B))).mpr
    fun r ↦ calc ∑ s : Fin m, ‖(A + B) r s‖
        ≤ ∑ s : Fin m, (‖A r s‖ + ‖B r s‖) := Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _
      _ = (∑ s : Fin m, ‖A r s‖) + (∑ s : Fin m, ‖B r s‖) := Finset.sum_add_distrib
      _ ≤ maxRowSumNorm A + maxRowSumNorm B :=
        add_le_add (rowSum_le_maxRowSumNorm A r) (rowSum_le_maxRowSumNorm B r)

/-- Negation invariance of `maxRowSumNorm`. -/
theorem maxRowSumNorm_neg {m : ℕ} (A : Matrix (Fin m) (Fin m) 𝕜) :
    maxRowSumNorm (-A) = maxRowSumNorm A := by
  simp only [maxRowSumNorm_def, Matrix.neg_apply, norm_neg]

/-- Subadditivity of `maxRowSumNorm` under subtraction. -/
theorem maxRowSumNorm_sub_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) 𝕜) :
    maxRowSumNorm (A - B) ≤ maxRowSumNorm A + maxRowSumNorm B := by
  rw [sub_eq_add_neg, ← maxRowSumNorm_neg B]; exact maxRowSumNorm_add_le A (-B)

/-- Submultiplicativity of `maxRowSumNorm`. -/
theorem maxRowSumNorm_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) 𝕜) :
    maxRowSumNorm (A * B) ≤ maxRowSumNorm A * maxRowSumNorm B :=
  (maxRowSumNorm_le_iff _ (mul_nonneg (maxRowSumNorm_nonneg A) (maxRowSumNorm_nonneg B))).mpr
    fun r ↦ calc ∑ s : Fin m, ‖(A * B) r s‖
        = ∑ s : Fin m, ‖∑ t : Fin m, A r t * B t s‖ := by simp only [Matrix.mul_apply]
      _ ≤ ∑ s : Fin m, ∑ t : Fin m, ‖A r t * B t s‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ = ∑ t : Fin m, ‖A r t‖ * (∑ s : Fin m, ‖B t s‖) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
      _ ≤ (∑ t : Fin m, ‖A r t‖) * maxRowSumNorm B := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun t _ ↦
            mul_le_mul_of_nonneg_left (rowSum_le_maxRowSumNorm B t) (norm_nonneg _)
      _ ≤ maxRowSumNorm A * maxRowSumNorm B :=
          mul_le_mul_of_nonneg_right (rowSum_le_maxRowSumNorm A r) (maxRowSumNorm_nonneg B)

/-- The identity matrix has `maxRowSumNorm` at most `1`. -/
theorem maxRowSumNorm_one_le {m : ℕ} :
    maxRowSumNorm (1 : Matrix (Fin m) (Fin m) 𝕜) ≤ 1 :=
  (maxRowSumNorm_le_iff _ zero_le_one).mpr fun r ↦ by
    rw [Finset.sum_eq_single r]; · simp
    · intro s _ hsr; simp [Matrix.one_apply_ne (Ne.symm hsr)]
    · exact fun hr ↦ absurd (Finset.mem_univ r) hr

private lemma isUnit_one_add_of_maxRowSumNorm_le_half {m : ℕ} (E : Matrix (Fin m) (Fin m) 𝕜)
    (hE : maxRowSumNorm E ≤ 1 / 2) :
    IsUnit (1 + E).det ∧ maxRowSumNorm ((1 + E)⁻¹ - 1) ≤ 2 * maxRowSumNorm E := by
  have hdet : IsUnit (1 + E).det := by
    by_cases hm : m = 0
    · subst hm; simp
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, hmpos⟩⟩
      have hinj : Function.Injective (1 + E).mulVec := fun v₁ v₂ h12 ↦ by
        set v := v₁ - v₂
        have hv : (1 + E).mulVec v = 0 := by simp only [v, Matrix.mulVec_sub, h12, sub_self]
        set Mv : ℝ := Finset.univ.sup' hne (fun r : Fin m ↦ ‖v r‖)
        have hMv_nn : 0 ≤ Mv := le_trans (norm_nonneg (v ⟨0, hmpos⟩))
          (Finset.le_sup' (f := fun i : Fin m ↦ ‖v i‖) (Finset.mem_univ ⟨0, hmpos⟩))
        have hMv_le : Mv ≤ (1 / 2) * Mv := Finset.sup'_le _ _ fun r _ ↦ by
          have hvr : v r = -(E.mulVec v r) := by
            have h0 := congrFun hv r
            simp only [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.zero_apply] at h0
            exact eq_neg_of_add_eq_zero_left h0
          rw [hvr, norm_neg]
          calc ‖∑ s : Fin m, E r s * v s‖ ≤ ∑ s : Fin m, ‖E r s * v s‖ := norm_sum_le _ _
            _ ≤ (∑ s : Fin m, ‖E r s‖) * Mv := by
                rw [Finset.sum_mul]; refine Finset.sum_le_sum fun s _ ↦ ?_
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_left
                  (Finset.le_sup' (f := fun i : Fin m ↦ ‖v i‖) (Finset.mem_univ s)) (norm_nonneg _)
            _ ≤ (1 / 2) * Mv := mul_le_mul_of_nonneg_right
                (le_trans (rowSum_le_maxRowSumNorm E r) hE) hMv_nn
        exact sub_eq_zero.mp (funext fun r ↦ norm_le_zero_iff.mp (le_trans
          (Finset.le_sup' (f := fun i : Fin m ↦ ‖v i‖) (Finset.mem_univ r)) (by linarith)))
      exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  refine ⟨hdet, ?_⟩
  set B := (1 + E)⁻¹
  have hdiff : B - 1 = -(E * B) := by
    have h1 : B + E * B = 1 := by
      simpa [add_mul, one_mul] using Matrix.mul_nonsing_inv (1 + E) hdet
    exact eq_neg_of_add_eq_zero_left (by rw [sub_add_eq_add_sub, h1, sub_self])
  have hB_norm : maxRowSumNorm B ≤ 2 := by
    have h1 : maxRowSumNorm B ≤ maxRowSumNorm (1 : Matrix (Fin m) (Fin m) 𝕜) +
        maxRowSumNorm (-(E * B)) :=
      calc maxRowSumNorm B = maxRowSumNorm (1 + (-(E * B))) :=
            congrArg maxRowSumNorm (by rw [← hdiff]; abel)
        _ ≤ maxRowSumNorm (1 : Matrix (Fin m) (Fin m) 𝕜) + maxRowSumNorm (-(E * B)) :=
            maxRowSumNorm_add_le _ _
    have h2 : maxRowSumNorm (-(E * B)) ≤ (1 / 2) * maxRowSumNorm B := by
      rw [maxRowSumNorm_neg]
      exact le_trans (maxRowSumNorm_mul_le E B)
        (mul_le_mul_of_nonneg_right hE (maxRowSumNorm_nonneg B))
    linarith [maxRowSumNorm_one_le (𝕜 := 𝕜) (m := m)]
  calc maxRowSumNorm (B - 1) = maxRowSumNorm (E * B) := by rw [hdiff, maxRowSumNorm_neg]
    _ ≤ maxRowSumNorm E * maxRowSumNorm B := maxRowSumNorm_mul_le E B
    _ ≤ 2 * maxRowSumNorm E := by nlinarith [maxRowSumNorm_nonneg E]

private lemma tsum_nat_poly_geom_bound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (d : ℕ) :
    ∃ K ≥ 0, ∀ L : ℕ, 1 ≤ L →
      (∑' n : ℕ, (1 + (L : ℝ) + (n : ℝ)) ^ d * ρ ^ n) ≤ K * (L : ℝ) ^ d := by
  have hsum := summable_one_add_pow_mul_geom hρ0 hρ1 d
  refine ⟨2 ^ d * ∑' n : ℕ, (1 + (n : ℝ)) ^ d * ρ ^ n,
    mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity), fun L hL ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hle : ∀ n : ℕ, (1 + (L : ℝ) + (n : ℝ)) ^ d * ρ ^ n ≤
      (2 ^ d * (L : ℝ) ^ d) * ((1 + (n : ℝ)) ^ d * ρ ^ n) := fun n ↦ by
    have hpow := pow_le_pow_left₀ (by positivity)
      (show 1 + (L : ℝ) + (n : ℝ) ≤ 2 * (L : ℝ) * (1 + (n : ℝ)) by nlinarith) d
    calc (1 + (L : ℝ) + (n : ℝ)) ^ d * ρ ^ n
        ≤ (2 * (L : ℝ) * (1 + (n : ℝ))) ^ d * ρ ^ n :=
          mul_le_mul_of_nonneg_right hpow (pow_nonneg hρ0 n)
      _ = (2 ^ d * (L : ℝ) ^ d) * ((1 + (n : ℝ)) ^ d * ρ ^ n) := by rw [mul_pow, mul_pow]; ring
  calc ∑' n : ℕ, (1 + (L : ℝ) + (n : ℝ)) ^ d * ρ ^ n
      ≤ ∑' n : ℕ, (2 ^ d * (L : ℝ) ^ d) * ((1 + (n : ℝ)) ^ d * ρ ^ n) :=
        (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (hsum.mul_left _)).tsum_le_tsum hle
          (hsum.mul_left _)
    _ = (2 ^ d * ∑' n : ℕ, (1 + (n : ℝ)) ^ d * ρ ^ n) * (L : ℝ) ^ d := by rw [tsum_mul_left]; ring

private lemma tsum_halfline_ge (c : ℤ) (g : ℕ → ℝ) :
    (∑' m : ℤ, if c ≤ m then g (m - c).toNat else 0) = ∑' n : ℕ, g n :=
  tsum_eq_tsum_of_ne_zero_bij (fun n : Function.support g ↦ c + (n.1 : ℤ))
    (fun ⟨n₁, _⟩ ⟨n₂, _⟩ h ↦ Subtype.ext (by
      have h1 : (n₁ : ℤ) = (n₂ : ℤ) := add_left_cancel h
      exact_mod_cast h1))
    (fun m hm ↦ by
      simp only [Function.mem_support, ne_eq] at hm
      by_cases hcm : c ≤ m
      · exact ⟨⟨(m - c).toNat, by
          simp only [Function.mem_support, ne_eq]
          rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hcm h)] at hm⟩, by simp; omega⟩
      · exact absurd (ite_eq_right_iff.mpr (fun h ↦ absurd h hcm)) hm)
    (fun n ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : c ≤ c + (n.1 : ℤ)) h),
        show (c + (n.1 : ℤ) - c).toNat = n.1 by omega])

private lemma tsum_halfline_lt (c : ℤ) (g : ℕ → ℝ) :
    (∑' m : ℤ, if m < c then g (c - 1 - m).toNat else 0) = ∑' n : ℕ, g n :=
  tsum_eq_tsum_of_ne_zero_bij (fun n : Function.support g ↦ c - 1 - (n.1 : ℤ))
    (fun ⟨n₁, _⟩ ⟨n₂, _⟩ h ↦ Subtype.ext (by
      have h1 : (n₁ : ℤ) = (n₂ : ℤ) := by dsimp only at h; omega
      exact_mod_cast h1))
    (fun m hm ↦ by
      simp only [Function.mem_support, ne_eq] at hm
      by_cases hmc : m < c
      · exact ⟨⟨(c - 1 - m).toNat, by
          simp only [Function.mem_support, ne_eq]
          rwa [ite_eq_left_iff.mpr (fun h ↦ absurd hmc h)] at hm⟩, by simp; omega⟩
      · exact absurd (ite_eq_right_iff.mpr (fun h ↦ absurd h hmc)) hm)
    (fun n ↦ by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : c - 1 - (n.1 : ℤ) < c) h),
        show (c - 1 - (c - 1 - (n.1 : ℤ))).toNat = n.1 by omega])

private lemma norm_halfline_mul_le {A B : ℤ → ℤ → 𝕜} {R ρ : ℝ}
    (hA : HasExpDecay A R ρ) (hB : HasExpDecay B R ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {p : ℤ → Prop} [DecidablePred p] {dist : ℤ → ℕ} {c u v : ℤ} {D : ℕ}
    (hdist_abs : ∀ m : ℤ, p m → dist m = (m - c).natAbs)
    (htsum_eq : ∀ g : ℕ → ℝ, (∑' m : ℤ, if p m then g (dist m) else 0) = ∑' n : ℕ, g n)
    (hdist : ∀ m : ℤ, p m → D + dist m ≤ (u - m).natAbs + (m - v).natAbs) :
    ‖∑' m : ℤ, if p m then A u m * B m v else 0‖ ≤ R ^ 2 * (1 - ρ)⁻¹ * ρ ^ D := by
  have hR := hA.nonneg
  have hsn := summable_norm_if (p := p) (hA.summable_mul hB hρ0 hρ1 u v)
  have hdom : Summable (fun m : ℤ ↦ if p m then (R ^ 2 * ρ ^ D) * ρ ^ dist m else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun m ↦ by
        split_ifs with hm
        · rw [hdist_abs m hm]
        · positivity)
      ((summable_int_geom hρ0 hρ1 c).mul_left (R ^ 2 * ρ ^ D))
  have hle := le_trans (norm_tsum_le_tsum_norm hsn) (hsn.tsum_le_tsum (fun m ↦ by
    split_ifs with hm
    · rw [norm_mul]
      calc ‖A u m‖ * ‖B m v‖ ≤ (R * ρ ^ (u - m).natAbs) * (R * ρ ^ (m - v).natAbs) :=
            mul_le_mul (hasExpDecay_iff.mp hA u m) (hasExpDecay_iff.mp hB m v) (norm_nonneg _)
              (by positivity)
        _ = R ^ 2 * ρ ^ ((u - m).natAbs + (m - v).natAbs) := by rw [pow_add]; ring
        _ ≤ R ^ 2 * ρ ^ (D + dist m) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le (hdist m hm)) (by positivity)
        _ = (R ^ 2 * ρ ^ D) * ρ ^ dist m := by rw [pow_add]; ring
    · simp) hdom)
  rw [htsum_eq (fun n ↦ (R ^ 2 * ρ ^ D) * ρ ^ n), tsum_mul_left,
    tsum_geometric_of_lt_one hρ0 hρ1] at hle
  linarith

private lemma norm_outer_poly_geom_le {a b : ℤ} (hab : a < b) {G : ℤ → ℤ → 𝕜} {M R ρ K : ℝ} {d : ℕ}
    (hG : HasPolyGrowth G M d) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hK : ∀ L : ℕ, 1 ≤ L → (∑' n : ℕ, (1 + (L : ℝ) + (n : ℝ)) ^ d * ρ ^ n) ≤ K * (L : ℝ) ^ d)
    {p : ℤ → Prop} [DecidablePred p] {dist : ℤ → ℕ} {c ir : ℤ} {f : ℤ → 𝕜}
    (hdist_abs : ∀ j₁ : ℤ, p j₁ → dist j₁ = (j₁ - c).natAbs)
    (hdist_ir : ∀ j₁ : ℤ, p j₁ → (ir - j₁).natAbs ≤ (b - a).toNat + dist j₁)
    (htsum_eq : ∀ g : ℕ → ℝ, (∑' j₁ : ℤ, if p j₁ then g (dist j₁) else 0) = ∑' n : ℕ, g n)
    (hf : ∀ j₁ : ℤ, p j₁ → ‖f j₁‖ ≤ R ^ 2 * (1 - ρ)⁻¹ * ρ ^ ((b - a).toNat + dist j₁)) :
    ‖∑' j₁ : ℤ, if p j₁ then G ir j₁ * f j₁ else 0‖ ≤
      M * R ^ 2 * K * (1 - ρ)⁻¹ * ((b - a : ℝ) ^ d) * ρ ^ (b - a).toNat := by
  have hM := hG.nonneg; have _h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set L : ℕ := (b - a).toNat; have hL1 : 1 ≤ L := by omega
  have hL1r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hL_cast : (L : ℝ) = (b - a : ℝ) := by exact_mod_cast (show (L : ℤ) = b - a by omega)
  have hmaj : Summable (fun j₁ : ℤ ↦ if p j₁ then
      M * R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L * ((1 + (L : ℝ) + (dist j₁ : ℝ)) ^ d * ρ ^ dist j₁)
      else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) (fun j₁ ↦ by
      split_ifs with hj₁
      · rw [hdist_abs j₁ hj₁]
        have hpow := pow_le_pow_left₀ (by positivity)
          (show 1 + (L : ℝ) + ((j₁ - c).natAbs : ℝ) ≤
            2 * (L : ℝ) * (1 + ((j₁ - c).natAbs : ℝ)) by nlinarith) d
        calc M * R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L *
              ((1 + (L : ℝ) + ((j₁ - c).natAbs : ℝ)) ^ d * ρ ^ (j₁ - c).natAbs)
            ≤ M * R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L *
              ((2 * (L : ℝ) * (1 + ((j₁ - c).natAbs : ℝ))) ^ d * ρ ^ (j₁ - c).natAbs) := by gcongr
          _ = (M * R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L * (2 * (L : ℝ)) ^ d) *
              ((1 + ((j₁ - c).natAbs : ℝ)) ^ d * ρ ^ (j₁ - c).natAbs) := by rw [mul_pow]; ring
      · positivity)
      ((summable_int_one_add_pow_mul_geom hρ0 hρ1 d c).mul_left _)
  have hpt : ∀ j₁ : ℤ, ‖if p j₁ then G ir j₁ * f j₁ else 0‖ ≤
      if p j₁ then M * R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L *
        ((1 + (L : ℝ) + (dist j₁ : ℝ)) ^ d * ρ ^ dist j₁) else 0 := fun j₁ ↦ by
    split_ifs with hj₁
    · rw [norm_mul]
      have hG1 : ‖G ir j₁‖ ≤ M * (1 + (L : ℝ) + (dist j₁ : ℝ)) ^ d := by
        have h1 : ((ir - j₁).natAbs : ℝ) ≤ (L : ℝ) + (dist j₁ : ℝ) := by
          exact_mod_cast hdist_ir j₁ hj₁
        exact le_trans (hasPolyGrowth_iff.mp hG ir j₁) (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) d) hM)
      have hf1 : ‖f j₁‖ ≤ R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L * ρ ^ dist j₁ := by
        simpa [pow_add, mul_assoc] using hf j₁ hj₁
      calc ‖G ir j₁‖ * ‖f j₁‖ ≤ (M * (1 + (L : ℝ) + (dist j₁ : ℝ)) ^ d) *
            (R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L * ρ ^ dist j₁) :=
            mul_le_mul hG1 hf1 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · simp
  have hsn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hmaj
  calc ‖∑' j₁ : ℤ, if p j₁ then G ir j₁ * f j₁ else 0‖
      ≤ ∑' j₁ : ℤ, if p j₁ then M * R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L *
          ((1 + (L : ℝ) + (dist j₁ : ℝ)) ^ d * ρ ^ dist j₁) else 0 :=
        le_trans (norm_tsum_le_tsum_norm hsn) (hsn.tsum_le_tsum hpt hmaj)
    _ = M * R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L * ∑' n : ℕ, (1 + (L : ℝ) + (n : ℝ)) ^ d * ρ ^ n := by
        rw [htsum_eq (fun n ↦ M * R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L *
          ((1 + (L : ℝ) + (n : ℝ)) ^ d * ρ ^ n)), tsum_mul_left]
    _ ≤ M * R ^ 2 * (1 - ρ)⁻¹ * ρ ^ L * (K * (L : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left (hK L hL1) (by positivity)
    _ = M * R ^ 2 * K * (1 - ρ)⁻¹ * ((b - a : ℝ) ^ d) * ρ ^ (b - a).toNat := by rw [hL_cast]; ring

private lemma maxRowSumNorm_approxInv_le
    {Ginv Ups1 Lam1 Lam2 Ups2 : ℤ → ℤ → 𝕜} {R ρ : ℝ}
    (hGinv_1 : Ginv = zMul Ups1 Lam1)
    (hLam1_exp : HasExpDecay Lam1 R ρ) (hUps1_exp : HasExpDecay Ups1 R ρ)
    (hLam2_exp : HasExpDecay Lam2 R ρ) (hUps2_exp : HasExpDecay Ups2 R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ B ≥ 0, ∀ a b : ℤ, maxRowSumNorm (approxInv a b Ginv Ups1 Lam1 Lam2 Ups2) ≤ B := by
  have hR := hUps1_exp.nonneg; have _h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hrow : ∀ (A B : ℤ → ℤ → 𝕜) (p : ℤ → Prop) [DecidablePred p],
      HasExpDecay A R ρ → HasExpDecay B R ρ → ∀ (a b : ℤ) (r : Fin (b - a).toNat),
        (∑ s : Fin (b - a).toNat,
          ‖∑' j : ℤ, if p j then A (a + (r.1 : ℤ)) j * B j (a + (s.1 : ℤ)) else 0‖) ≤
        R ^ 2 * (2 * (1 - ρ)⁻¹) ^ 2 := fun A B p _ hA hB a b r ↦ by
    set ir : ℤ := a + (r.1 : ℤ)
    have hsum_j : ∀ s : Fin (b - a).toNat,
        Summable (fun j : ℤ ↦ R * ρ ^ (ir - j).natAbs * (R * ρ ^ (j - (a + (s.1 : ℤ))).natAbs)) :=
      fun s ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ by
        calc R * ρ ^ (ir - j).natAbs * (R * ρ ^ (j - (a + (s.1 : ℤ))).natAbs)
            = ρ ^ (ir - j).natAbs * (R * R * ρ ^ (j - (a + (s.1 : ℤ))).natAbs) := by ring
          _ ≤ 1 * (R * R * ρ ^ (j - (a + (s.1 : ℤ))).natAbs) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hρ0 hρ1.le) (by positivity)
          _ = R * R * ρ ^ (j - (a + (s.1 : ℤ))).natAbs := one_mul _)
        ((summable_int_geom hρ0 hρ1 (a + (s.1 : ℤ))).mul_left (R * R))
    have htop : Summable (fun j : ℤ ↦ (R * ρ ^ (ir - j).natAbs) * (R * (2 * (1 - ρ)⁻¹))) :=
      (((summable_int_geom hρ0 hρ1 ir).mul_left R).mul_right _).congr fun j ↦ by
        rw [natAbs_sub_symm ir j]
    calc ∑ s : Fin (b - a).toNat,
          ‖∑' j : ℤ, if p j then A ir j * B j (a + (s.1 : ℤ)) else 0‖
        ≤ ∑ s : Fin (b - a).toNat,
            ∑' j : ℤ, R * ρ ^ (ir - j).natAbs * (R * ρ ^ (j - (a + (s.1 : ℤ))).natAbs) :=
          Finset.sum_le_sum fun s _ ↦ by
            have hsn := summable_norm_if (p := p) (hA.summable_mul hB hρ0 hρ1 ir (a + (s.1 : ℤ)))
            refine le_trans (norm_tsum_le_tsum_norm hsn) (hsn.tsum_le_tsum (fun j ↦ ?_) (hsum_j s))
            split_ifs
            · rw [norm_mul]
              exact mul_le_mul (hasExpDecay_iff.mp hA ir j) (hasExpDecay_iff.mp hB j _)
                (norm_nonneg _) (by positivity)
            · simp only [norm_zero]; positivity
      _ = ∑' j : ℤ, ∑ s : Fin (b - a).toNat,
            R * ρ ^ (ir - j).natAbs * (R * ρ ^ (j - (a + (s.1 : ℤ))).natAbs) :=
          (Summable.tsum_finsetSum fun s _ ↦ hsum_j s).symm
      _ ≤ ∑' j : ℤ, (R * ρ ^ (ir - j).natAbs) * (R * (2 * (1 - ρ)⁻¹)) :=
          (summable_sum fun s _ ↦ hsum_j s).tsum_le_tsum (fun j ↦ by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hR) (by positivity)
            have hinj : Function.Injective (fun s : Fin (b - a).toNat ↦ a + (s.1 : ℤ)) :=
              fun s₁ s₂ h ↦ Fin.ext (by
                have h1 : (s₁.1 : ℤ) = (s₂.1 : ℤ) := add_left_cancel h
                exact_mod_cast h1)
            rw [show (∑ s : Fin (b - a).toNat, ρ ^ (j - (a + (s.1 : ℤ))).natAbs) =
                ∑ k ∈ Finset.univ.image (fun s : Fin (b - a).toNat ↦ a + (s.1 : ℤ)),
                  ρ ^ (k - j).natAbs by
              rw [Finset.sum_image fun _ _ _ _ h ↦ hinj h]
              exact Finset.sum_congr rfl fun s _ ↦ by rw [natAbs_sub_symm j _]]
            exact le_trans
              ((summable_int_geom hρ0 hρ1 j).sum_le_tsum _ (fun _ _ ↦ pow_nonneg hρ0 _))
              (tsum_int_geom_le hρ0 hρ1 j)) htop
      _ = R ^ 2 * (2 * (1 - ρ)⁻¹) * ∑' j : ℤ, ρ ^ (j - ir).natAbs := by
          rw [show (fun j : ℤ ↦ (R * ρ ^ (ir - j).natAbs) * (R * (2 * (1 - ρ)⁻¹))) =
            fun j ↦ (R ^ 2 * (2 * (1 - ρ)⁻¹)) * ρ ^ (j - ir).natAbs by
              funext j; rw [natAbs_sub_symm ir j]; ring, tsum_mul_left]
      _ ≤ R ^ 2 * (2 * (1 - ρ)⁻¹) ^ 2 := by
          have := mul_le_mul_of_nonneg_left (tsum_int_geom_le hρ0 hρ1 ir)
            (show 0 ≤ R ^ 2 * (2 * (1 - ρ)⁻¹) by positivity)
          linarith [show R ^ 2 * (2 * (1 - ρ)⁻¹) * (2 * (1 - ρ)⁻¹) = R ^ 2 * (2 * (1 - ρ)⁻¹) ^ 2
            by ring]
  refine ⟨3 * (R ^ 2 * (2 * (1 - ρ)⁻¹) ^ 2), by positivity, fun a b ↦ ?_⟩
  rw [approxInv_def]
  have h1 : maxRowSumNorm (block22 a b Ginv) ≤ R ^ 2 * (2 * (1 - ρ)⁻¹) ^ 2 :=
    (maxRowSumNorm_le_iff _ (by positivity)).mpr fun r ↦ by
      simp_rw [show ∀ s : Fin (b - a).toNat, block22 a b Ginv r s =
        ∑' j : ℤ, if True then Ups1 (a + (r.1 : ℤ)) j * Lam1 j (a + (s.1 : ℤ)) else 0 from
          fun s ↦ by simp only [block22_apply, hGinv_1, zMul_def, ↓reduceIte]]
      exact hrow Ups1 Lam1 (fun _ ↦ True) hUps1_exp hLam1_exp a b r
  have h2 : maxRowSumNorm (blockMul2332 a b Ups1 Lam1) ≤ R ^ 2 * (2 * (1 - ρ)⁻¹) ^ 2 :=
    (maxRowSumNorm_le_iff _ (by positivity)).mpr fun r ↦ by
      simpa only [blockMul2332_apply] using
        hrow Ups1 Lam1 (fun j ↦ b ≤ j) hUps1_exp hLam1_exp a b r
  have h3 : maxRowSumNorm (blockMul2112 a b Lam2 Ups2) ≤ R ^ 2 * (2 * (1 - ρ)⁻¹) ^ 2 :=
    (maxRowSumNorm_le_iff _ (by positivity)).mpr fun r ↦ by
      simpa only [blockMul2112_apply] using
        hrow Lam2 Ups2 (fun j ↦ j < a) hLam2_exp hUps2_exp a b r
  linarith [maxRowSumNorm_sub_le (block22 a b Ginv - blockMul2332 a b Ups1 Lam1)
    (blockMul2112 a b Lam2 Ups2),
    maxRowSumNorm_sub_le (block22 a b Ginv) (blockMul2332 a b Ups1 Lam1)]

/-- Quantitative `ℓ¹` residual bound for Widom's approximate inverse. -/
theorem widom_residual_bound
    {G Ginv L1 U1 L2 U2 Ups1 Lam1 Lam2 Ups2 : ℤ → ℤ → 𝕜} {M R ρ : ℝ} {d : ℕ}
    (hG_LU : G = zMul L1 U1) (hG_UL : G = zMul U2 L2)
    (hGinv_1 : Ginv = zMul Ups1 Lam1) (hGinv_2 : Ginv = zMul Lam2 Ups2)
    (hGGinv : zMul G Ginv = idMat)
    (hGUps1 : zMul G Ups1 = L1) (hGLam2 : zMul G Lam2 = U2)
    (hG_poly : HasPolyGrowth G M d)
    (hLam1_exp : HasExpDecay Lam1 R ρ) (hUps1_exp : HasExpDecay Ups1 R ρ)
    (hLam2_exp : HasExpDecay Lam2 R ρ) (hUps2_exp : HasExpDecay Ups2 R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ C ≥ 0, ∀ a b : ℤ, a < b →
      IsBlockLowerAt a b L1 → IsBlockUpperAt a b U1 →
      IsBlockLowerAt a b L2 → IsBlockUpperAt a b U2 →
      IsBlockUpperAt a b Ups1 → IsBlockLowerAt a b Lam2 →
      entryL1Norm (block22 a b G * approxInv a b Ginv Ups1 Lam1 Lam2 Ups2 - 1) ≤
        C * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat := by
  have hM := hG_poly.nonneg; have _hR := hUps1_exp.nonneg
  have _h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  obtain ⟨K, hK0, hK⟩ := tsum_nat_poly_geom_bound hρ0 hρ1 d
  refine ⟨2 * (M * R ^ 2 * K * (1 - ρ)⁻¹), by positivity, ?_⟩
  intro a b hab hL1 hU1 hL2 hU2 hUps1 hLam2
  have hwid := widom_block_approx_inv_eq hab.le hL1 hU1 hL2 hU2 hUps1 hLam2
    hG_LU hG_UL hGinv_1 hGinv_2 hGGinv hGUps1 hGLam2 hG_poly hLam1_exp hUps1_exp hLam2_exp
    hUps2_exp hρ0 hρ1
  rw [show block22 a b G * approxInv a b Ginv Ups1 Lam1 Lam2 Ups2 - 1 =
    errTerm1 a b L1 U1 Ups1 Lam1 + errTerm2 a b U2 L2 Lam2 Ups2 by rw [hwid]; abel, entryL1Norm_def]
  set E0 : ℝ := M * R ^ 2 * K * (1 - ρ)⁻¹ * ((b - a : ℝ) ^ d) * ρ ^ (b - a).toNat
  have hentry : ∀ r s : Fin (b - a).toNat,
      ‖(errTerm1 a b L1 U1 Ups1 Lam1 + errTerm2 a b U2 L2 Lam2 Ups2) r s‖ ≤ 2 * E0 := fun r s ↦ by
    have h1 : errTerm1 a b L1 U1 Ups1 Lam1 r s =
        ∑' j₁ : ℤ, if j₁ < a then G (a + (r.1 : ℤ)) j₁ *
          (∑' j₂ : ℤ, if b ≤ j₂ then Ups1 j₁ j₂ * Lam1 j₂ (a + (s.1 : ℤ)) else 0) else 0 := by
      rw [errTerm1_def]; refine tsum_congr fun j₁ ↦ ?_
      by_cases hj₁ : j₁ < a
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h), ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h)]
        congr 1; rw [hG_LU, zMul_def]
        exact tsum_congr fun m ↦ by
          by_cases hm : m < a
          · simp [hm]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
              (isBlockUpperAt_iff.mp hU1).1 m j₁ (not_lt.mp hm) hj₁, mul_zero]
      · simp [hj₁]
    have h2 : errTerm2 a b U2 L2 Lam2 Ups2 r s =
        ∑' j₁ : ℤ, if b ≤ j₁ then G (a + (r.1 : ℤ)) j₁ *
          (∑' j₂ : ℤ, if j₂ < a then Lam2 j₁ j₂ * Ups2 j₂ (a + (s.1 : ℤ)) else 0) else 0 := by
      rw [errTerm2_def]; refine tsum_congr fun j₁ ↦ ?_
      by_cases hj₁ : b ≤ j₁
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h), ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h)]
        congr 1; rw [hG_UL, zMul_def]
        exact tsum_congr fun m ↦ by
          by_cases hm : b ≤ m
          · simp [hm]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
              (isBlockLowerAt_iff.mp hL2).2 m j₁ (not_le.mp hm) hj₁, mul_zero]
      · simp [hj₁]
    have hb1 := norm_outer_poly_geom_le hab hG_poly hρ0 hρ1 hK (p := fun j₁ ↦ j₁ < a)
      (dist := fun j₁ ↦ (a - 1 - j₁).toNat) (c := a - 1) (ir := a + (r.1 : ℤ))
      (f := fun j₁ ↦ ∑' j₂ : ℤ, if b ≤ j₂ then Ups1 j₁ j₂ * Lam1 j₂ (a + (s.1 : ℤ)) else 0)
      (fun j₁ hj₁ ↦ by omega) (fun j₁ hj₁ ↦ by omega) (tsum_halfline_lt a)
      (fun j₁ hj₁ ↦ norm_halfline_mul_le hUps1_exp hLam1_exp hρ0 hρ1 (p := fun m ↦ b ≤ m)
        (dist := fun m ↦ (m - b).toNat) (c := b) (u := j₁) (v := a + (s.1 : ℤ))
        (D := (b - a).toNat + (a - 1 - j₁).toNat)
        (fun m hm ↦ by omega) (tsum_halfline_ge b) (fun m hm ↦ by omega))
    have hb2 := norm_outer_poly_geom_le hab hG_poly hρ0 hρ1 hK (p := fun j₁ ↦ b ≤ j₁)
      (dist := fun j₁ ↦ (j₁ - b).toNat) (c := b) (ir := a + (r.1 : ℤ))
      (f := fun j₁ ↦ ∑' j₂ : ℤ, if j₂ < a then Lam2 j₁ j₂ * Ups2 j₂ (a + (s.1 : ℤ)) else 0)
      (fun j₁ hj₁ ↦ by omega) (fun j₁ hj₁ ↦ by omega) (tsum_halfline_ge b)
      (fun j₁ hj₁ ↦ norm_halfline_mul_le hLam2_exp hUps2_exp hρ0 hρ1 (p := fun m ↦ m < a)
        (dist := fun m ↦ (a - 1 - m).toNat) (c := a - 1) (u := j₁) (v := a + (s.1 : ℤ))
        (D := (b - a).toNat + (j₁ - b).toNat)
        (fun m hm ↦ by omega) (tsum_halfline_lt a) (fun m hm ↦ by omega))
    rw [Matrix.add_apply, h1, h2]; exact le_trans (norm_add_le _ _) (by linarith)
  have hL_cast : ((b - a).toNat : ℝ) = (b - a : ℝ) := by
    exact_mod_cast (show ((b - a).toNat : ℤ) = b - a by omega)
  calc ∑ r : Fin (b - a).toNat, ∑ s : Fin (b - a).toNat,
        ‖(errTerm1 a b L1 U1 Ups1 Lam1 + errTerm2 a b U2 L2 Lam2 Ups2) r s‖
      ≤ ∑ _r : Fin (b - a).toNat, ∑ _s : Fin (b - a).toNat, (2 * E0) :=
        Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ hentry r s
    _ = (2 * (M * R ^ 2 * K * (1 - ρ)⁻¹)) * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [E0]; rw [hL_cast, pow_add]; ring

/-- Widom's asymptotic inversion theorem with polynomial-growth degree `d`. -/
theorem widom_asymptotic_inverse_poly
    {G Ginv L1 U1 L2 U2 Ups1 Lam1 Lam2 Ups2 : ℤ → ℤ → 𝕜} {M R ρ : ℝ} {d : ℕ}
    (hG_LU : G = zMul L1 U1) (hG_UL : G = zMul U2 L2)
    (hGinv_1 : Ginv = zMul Ups1 Lam1) (hGinv_2 : Ginv = zMul Lam2 Ups2)
    (hGGinv : zMul G Ginv = idMat)
    (hGUps1 : zMul G Ups1 = L1) (hGLam2 : zMul G Lam2 = U2)
    (hG_poly : HasPolyGrowth G M d)
    (hLam1_exp : HasExpDecay Lam1 R ρ) (hUps1_exp : HasExpDecay Ups1 R ρ)
    (hLam2_exp : HasExpDecay Lam2 R ρ) (hUps2_exp : HasExpDecay Ups2 R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ L₀ : ℕ, ∃ C ≥ 0, ∀ a b : ℤ, (L₀ : ℤ) ≤ b - a →
      IsBlockLowerAt a b L1 → IsBlockUpperAt a b U1 →
      IsBlockLowerAt a b L2 → IsBlockUpperAt a b U2 →
      IsBlockUpperAt a b Ups1 → IsBlockLowerAt a b Lam2 →
      IsUnit (block22 a b G).det ∧
        maxRowSumNorm ((block22 a b G)⁻¹ - approxInv a b Ginv Ups1 Lam1 Lam2 Ups2) ≤
          C * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat := by
  obtain ⟨C₁, hC₁0, hres⟩ := widom_residual_bound hG_LU hG_UL hGinv_1 hGinv_2 hGGinv hGUps1
    hGLam2 hG_poly hLam1_exp hUps1_exp hLam2_exp hUps2_exp hρ0 hρ1
  obtain ⟨B, hB0, hB⟩ := maxRowSumNorm_approxInv_le hGinv_1 hLam1_exp hUps1_exp hLam2_exp
    hUps2_exp hρ0 hρ1
  have htend : Tendsto (fun L : ℕ ↦ C₁ * (L : ℝ) ^ (d + 2) * ρ ^ L) atTop (nhds 0) := by
    simpa [mul_assoc] using (tendsto_pow_const_mul_const_pow_of_lt_one (d + 2) hρ0 hρ1).const_mul C₁
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max L₁ 1, 2 * B * C₁, by positivity, ?_⟩
  intro a b hba hL1 hU1 hL2 hU2 hUps1 hLam2
  have hab : a < b := by omega
  set E := block22 a b G * approxInv a b Ginv Ups1 Lam1 Lam2 Ups2 - 1
  set A := approxInv a b Ginv Ups1 Lam1 Lam2 Ups2
  have hE_op : maxRowSumNorm E ≤ C₁ * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat :=
    le_trans (maxRowSumNorm_le_entryL1Norm E) (hres a b hab hL1 hU1 hL2 hU2 hUps1 hLam2)
  have hL_cast : ((b - a).toNat : ℝ) = (b - a : ℝ) := by
    exact_mod_cast (show ((b - a).toNat : ℤ) = b - a by omega)
  have hE_half : maxRowSumNorm E ≤ 1 / 2 := by
    have hlt := hL₁ (b - a).toNat (by omega); rw [hL_cast] at hlt; exact le_trans hE_op hlt.le
  obtain ⟨h1E_unit, h1E_norm⟩ := isUnit_one_add_of_maxRowSumNorm_le_half E hE_half
  have hG_right : block22 a b G * (A * (1 + E)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, show block22 a b G * A = 1 + E by dsimp only [E]; abel,
      Matrix.mul_nonsing_inv (1 + E) h1E_unit]
  have hG_unit : IsUnit (block22 a b G).det := Matrix.isUnit_det_of_right_inverse hG_right
  have hG_inv_eq : (block22 a b G)⁻¹ = A * (1 + E)⁻¹ := by
    calc (block22 a b G)⁻¹ = (block22 a b G)⁻¹ * (block22 a b G * (A * (1 + E)⁻¹)) := by
          rw [hG_right, Matrix.mul_one]
      _ = A * (1 + E)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hG_unit, Matrix.one_mul]
  refine ⟨hG_unit, ?_⟩
  calc maxRowSumNorm ((block22 a b G)⁻¹ - A)
      = maxRowSumNorm (A * ((1 + E)⁻¹ - 1)) := by rw [hG_inv_eq, Matrix.mul_sub, Matrix.mul_one]
    _ ≤ maxRowSumNorm A * maxRowSumNorm ((1 + E)⁻¹ - 1) := maxRowSumNorm_mul_le _ _
    _ ≤ B * (2 * (C₁ * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat)) :=
        mul_le_mul (hB a b) (le_trans h1E_norm (mul_le_mul_of_nonneg_left hE_op (by positivity)))
          (maxRowSumNorm_nonneg _) hB0
    _ = 2 * B * C₁ * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat := by ring

/-- Bounded-entry (`d = 0`) specialization of Widom's asymptotic inversion theorem. -/
theorem widom_asymptotic_inverse
    {G Ginv L1 U1 L2 U2 Ups1 Lam1 Lam2 Ups2 : ℤ → ℤ → 𝕜} {M R ρ : ℝ}
    (hG_LU : G = zMul L1 U1) (hG_UL : G = zMul U2 L2)
    (hGinv_1 : Ginv = zMul Ups1 Lam1) (hGinv_2 : Ginv = zMul Lam2 Ups2)
    (hGGinv : zMul G Ginv = idMat)
    (hGUps1 : zMul G Ups1 = L1) (hGLam2 : zMul G Lam2 = U2)
    (hG_bdd : ∀ i j : ℤ, ‖G i j‖ ≤ M)
    (hLam1_exp : HasExpDecay Lam1 R ρ) (hUps1_exp : HasExpDecay Ups1 R ρ)
    (hLam2_exp : HasExpDecay Lam2 R ρ) (hUps2_exp : HasExpDecay Ups2 R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ L₀ : ℕ, ∃ C ≥ 0, ∀ a b : ℤ, (L₀ : ℤ) ≤ b - a →
      IsBlockLowerAt a b L1 → IsBlockUpperAt a b U1 →
      IsBlockLowerAt a b L2 → IsBlockUpperAt a b U2 →
      IsBlockUpperAt a b Ups1 → IsBlockLowerAt a b Lam2 →
      IsUnit (block22 a b G).det ∧
        maxRowSumNorm ((block22 a b G)⁻¹ - approxInv a b Ginv Ups1 Lam1 Lam2 Ups2) ≤
          C * ((b - a : ℝ) ^ 2) * ρ ^ (b - a).toNat := by
  simpa only [zero_add] using widom_asymptotic_inverse_poly hG_LU hG_UL hGinv_1 hGinv_2 hGGinv
    hGUps1 hGLam2 (hasPolyGrowth_zero_of_bdd hG_bdd)
    hLam1_exp hUps1_exp hLam2_exp hUps2_exp hρ0 hρ1

private lemma widom_corner_combine {a b : ℤ} {C₁ R ρ : ℝ} {d : ℕ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hba1 : (1 : ℤ) ≤ b - a) {x y z : 𝕜}
    (h1 : ‖x - y‖ ≤ C₁ * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat)
    (h2 : ‖y - z‖ ≤ R ^ 2 * (1 - ρ)⁻¹ * ρ ^ (b - a).toNat) :
    ‖x - z‖ ≤ (C₁ + R ^ 2 * (1 - ρ)⁻¹) * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat := by
  have _h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hpow : (1 : ℝ) ≤ (b - a : ℝ) ^ (d + 2) := one_le_pow₀ (by exact_mod_cast hba1)
  have htri : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    rw [show x - z = (x - y) + (y - z) by ring]; exact norm_add_le _ _
  have htail2 : R ^ 2 * (1 - ρ)⁻¹ * ρ ^ (b - a).toNat ≤
      R ^ 2 * (1 - ρ)⁻¹ * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat := by
    nlinarith [mul_nonneg (show 0 ≤ R ^ 2 * (1 - ρ)⁻¹ by positivity)
      (pow_nonneg hρ0 (b - a).toNat)]
  linarith

/-- Upper-left corner asymptotic inverse formula: for fixed `i, j : ℕ`, as `b - a → ∞`,
`(G_{22}⁻¹)_{i - 1, j - 1} = (Λ^{(2)}_{22} Υ^{(2)}_{22})_{i - 1, j - 1} + O((b - a)^(d+2) ρ^(b-a))`.
-/
theorem widom_asymptotic_upper_left
    {G Ginv L1 U1 L2 U2 Ups1 Lam1 Lam2 Ups2 : ℤ → ℤ → 𝕜} {M R ρ : ℝ} {d : ℕ}
    (hG_LU : G = zMul L1 U1) (hG_UL : G = zMul U2 L2)
    (hGinv_1 : Ginv = zMul Ups1 Lam1) (hGinv_2 : Ginv = zMul Lam2 Ups2)
    (hGGinv : zMul G Ginv = idMat)
    (hGUps1 : zMul G Ups1 = L1) (hGLam2 : zMul G Lam2 = U2)
    (hG_poly : HasPolyGrowth G M d)
    (hLam1_exp : HasExpDecay Lam1 R ρ) (hUps1_exp : HasExpDecay Ups1 R ρ)
    (hLam2_exp : HasExpDecay Lam2 R ρ) (hUps2_exp : HasExpDecay Ups2 R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (i j : ℕ) :
    ∃ L₀ : ℕ, ∃ C ≥ 0, ∀ a b : ℤ, (L₀ : ℤ) ≤ b - a →
      IsBlockLowerAt a b L1 → IsBlockUpperAt a b U1 →
      IsBlockLowerAt a b L2 → IsBlockUpperAt a b U2 →
      IsBlockUpperAt a b Ups1 → IsBlockLowerAt a b Lam2 →
      ∀ (hi' : i - 1 < (b - a).toNat) (hj' : j - 1 < (b - a).toNat),
        ‖(block22 a b G)⁻¹ ⟨i - 1, hi'⟩ ⟨j - 1, hj'⟩ -
          (block22 a b Lam2 * block22 a b Ups2) ⟨i - 1, hi'⟩ ⟨j - 1, hj'⟩‖ ≤
          C * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat := by
  have _h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  obtain ⟨L₁, C₁, hC₁0, hmain⟩ := widom_asymptotic_inverse_poly hG_LU hG_UL hGinv_1 hGinv_2
    hGGinv hGUps1 hGLam2 hG_poly hLam1_exp hUps1_exp hLam2_exp hUps2_exp hρ0 hρ1
  refine ⟨max L₁ (i + j + 1), C₁ + R ^ 2 * (1 - ρ)⁻¹, by positivity, ?_⟩
  intro a b hba hL1 hU1 hL2 hU2 hUps1 hLam2 hi' hj'
  have hba1 : (L₁ : ℤ) ≤ b - a := le_trans (by exact_mod_cast le_max_left L₁ (i + j + 1)) hba
  have hbig : (i + j + 1 : ℤ) ≤ b - a :=
    le_trans (by exact_mod_cast le_max_right L₁ (i + j + 1)) hba
  have hab : a ≤ b := by omega
  have hinv := (hmain a b hba1 hL1 hU1 hL2 hU2 hUps1 hLam2).2
  set r : Fin (b - a).toNat := ⟨i - 1, hi'⟩; set s : Fin (b - a).toNat := ⟨j - 1, hj'⟩
  have hGinv_split : block22 a b Ginv r s - blockMul2112 a b Lam2 Ups2 r s =
      (block22 a b Lam2 * block22 a b Ups2) r s := by
    rw [block22_apply, blockMul2112_apply, Matrix.mul_apply, hGinv_2, zMul_def,
      tsum_int_split_three (a := a) (b := b) hab (hLam2_exp.summable_mul hUps2_exp hρ0 hρ1 _ _)]
    have h3z : (∑' m : ℤ, if b ≤ m then Lam2 (a + (r.1 : ℤ)) m * Ups2 m (a + (s.1 : ℤ))
        else 0) = 0 := by
      have hz : ∀ m : ℤ, (if b ≤ m then
          Lam2 (a + (r.1 : ℤ)) m * Ups2 m (a + (s.1 : ℤ)) else 0) = 0 :=
        fun m ↦ by
          split_ifs with hm
          · rw [(isBlockLowerAt_iff.mp hLam2).2 _ m (by omega) hm, zero_mul]
          · rfl
      rw [tsum_congr hz, tsum_zero]
    rw [h3z, add_zero]; simp only [block22_apply]; ring
  have hdiff : approxInv a b Ginv Ups1 Lam1 Lam2 Ups2 r s -
      (block22 a b Lam2 * block22 a b Ups2) r s = -(blockMul2332 a b Ups1 Lam1 r s) := by
    rw [approxInv_def]; simp only [Matrix.sub_apply]; rw [← hGinv_split]; ring
  refine widom_corner_combine hρ0 hρ1 (by omega)
    (y := approxInv a b Ginv Ups1 Lam1 Lam2 Ups2 r s)
    (by simpa only [Matrix.sub_apply] using le_trans (norm_entry_le_maxRowSumNorm _ r s) hinv) ?_
  rw [hdiff, norm_neg, blockMul2332_apply]
  exact norm_halfline_mul_le hUps1_exp hLam1_exp hρ0 hρ1 (p := fun m ↦ b ≤ m)
    (dist := fun m ↦ (m - b).toNat) (c := b) (D := (b - a).toNat)
    (fun m hm ↦ by omega) (tsum_halfline_ge b) (fun m hm ↦ by dsimp only [r, s]; omega)

/-- Lower-right corner asymptotic inverse formula: for fixed `i, j : ℕ`, as `b - a → ∞`,
`(G_{22}⁻¹)_{L - i, L - j} = (Υ^{(1)}_{22} Λ^{(1)}_{22})_{L - i, L - j} + O((b - a)^(d+2) ρ^(b-a))`
where `L = (b - a).toNat`. -/
theorem widom_asymptotic_lower_right
    {G Ginv L1 U1 L2 U2 Ups1 Lam1 Lam2 Ups2 : ℤ → ℤ → 𝕜} {M R ρ : ℝ} {d : ℕ}
    (hG_LU : G = zMul L1 U1) (hG_UL : G = zMul U2 L2)
    (hGinv_1 : Ginv = zMul Ups1 Lam1) (hGinv_2 : Ginv = zMul Lam2 Ups2)
    (hGGinv : zMul G Ginv = idMat)
    (hGUps1 : zMul G Ups1 = L1) (hGLam2 : zMul G Lam2 = U2)
    (hG_poly : HasPolyGrowth G M d)
    (hLam1_exp : HasExpDecay Lam1 R ρ) (hUps1_exp : HasExpDecay Ups1 R ρ)
    (hLam2_exp : HasExpDecay Lam2 R ρ) (hUps2_exp : HasExpDecay Ups2 R ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (i j : ℕ) :
    ∃ L₀ : ℕ, ∃ C ≥ 0, ∀ a b : ℤ, (L₀ : ℤ) ≤ b - a →
      IsBlockLowerAt a b L1 → IsBlockUpperAt a b U1 →
      IsBlockLowerAt a b L2 → IsBlockUpperAt a b U2 →
      IsBlockUpperAt a b Ups1 → IsBlockLowerAt a b Lam2 →
      ∀ (hi' : (b - a).toNat - i < (b - a).toNat) (hj' : (b - a).toNat - j < (b - a).toNat),
        ‖(block22 a b G)⁻¹ ⟨(b - a).toNat - i, hi'⟩ ⟨(b - a).toNat - j, hj'⟩ -
          (block22 a b Ups1 * block22 a b Lam1)
            ⟨(b - a).toNat - i, hi'⟩ ⟨(b - a).toNat - j, hj'⟩‖ ≤
          C * ((b - a : ℝ) ^ (d + 2)) * ρ ^ (b - a).toNat := by
  have _h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  obtain ⟨L₁, C₁, hC₁0, hmain⟩ := widom_asymptotic_inverse_poly hG_LU hG_UL hGinv_1 hGinv_2
    hGGinv hGUps1 hGLam2 hG_poly hLam1_exp hUps1_exp hLam2_exp hUps2_exp hρ0 hρ1
  refine ⟨max L₁ (i + j + 1), C₁ + R ^ 2 * (1 - ρ)⁻¹, by positivity, ?_⟩
  intro a b hba hL1 hU1 hL2 hU2 hUps1 hLam2 hi' hj'
  have hba1 : (L₁ : ℤ) ≤ b - a := le_trans (by exact_mod_cast le_max_left L₁ (i + j + 1)) hba
  have hbig : (i + j + 1 : ℤ) ≤ b - a :=
    le_trans (by exact_mod_cast le_max_right L₁ (i + j + 1)) hba
  have hab : a ≤ b := by omega
  have hinv := (hmain a b hba1 hL1 hU1 hL2 hU2 hUps1 hLam2).2
  set r : Fin (b - a).toNat := ⟨(b - a).toNat - i, hi'⟩
  set s : Fin (b - a).toNat := ⟨(b - a).toNat - j, hj'⟩
  have hGinv_split : block22 a b Ginv r s - blockMul2332 a b Ups1 Lam1 r s =
      (block22 a b Ups1 * block22 a b Lam1) r s := by
    rw [block22_apply, blockMul2332_apply, Matrix.mul_apply, hGinv_1, zMul_def,
      tsum_int_split_three (a := a) (b := b) hab (hUps1_exp.summable_mul hLam1_exp hρ0 hρ1 _ _)]
    have h1z : (∑' m : ℤ, if m < a then Ups1 (a + (r.1 : ℤ)) m * Lam1 m (a + (s.1 : ℤ))
        else 0) = 0 := by
      have hz : ∀ m : ℤ, (if m < a then
          Ups1 (a + (r.1 : ℤ)) m * Lam1 m (a + (s.1 : ℤ)) else 0) = 0 :=
        fun m ↦ by
          split_ifs with hm
          · rw [(isBlockUpperAt_iff.mp hUps1).1 _ m (by omega) hm, zero_mul]
          · rfl
      rw [tsum_congr hz, tsum_zero]
    rw [h1z, zero_add]; simp only [block22_apply]; ring
  have hdiff : approxInv a b Ginv Ups1 Lam1 Lam2 Ups2 r s -
      (block22 a b Ups1 * block22 a b Lam1) r s = -(blockMul2112 a b Lam2 Ups2 r s) := by
    rw [approxInv_def]; simp only [Matrix.sub_apply]; rw [← hGinv_split]; ring
  refine widom_corner_combine hρ0 hρ1 (by omega)
    (y := approxInv a b Ginv Ups1 Lam1 Lam2 Ups2 r s)
    (by simpa only [Matrix.sub_apply] using le_trans (norm_entry_le_maxRowSumNorm _ r s) hinv) ?_
  rw [hdiff, norm_neg, blockMul2112_apply]
  exact norm_halfline_mul_le hLam2_exp hUps2_exp hρ0 hρ1 (p := fun m ↦ m < a)
    (dist := fun m ↦ (a - 1 - m).toNat) (c := a - 1) (D := (b - a).toNat)
    (fun m hm ↦ by omega) (tsum_halfline_lt a) (fun m hm ↦ by dsimp only [r, s]; omega)

end WidomInverse

end

end PaperLib.Widom
