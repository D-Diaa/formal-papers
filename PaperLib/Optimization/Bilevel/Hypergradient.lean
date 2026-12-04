/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Parametric Contractive Fixed-Point Hypergradients (ITD and AID)

Reusable optimization infrastructure for parametric contractive fixed-point bilevel
problems `min_x E(w*(x), x)` subject to `w*(x) = Φ(w*(x), x)` on real Hilbert spaces `W` and
`X`: fixed-point contraction iterates (`lowerIter`), Iterative Differentiation (`itdDerivIter`,
`itdObj`), Neumann-series inverse (`oneSubInv`), Approximate Implicit Differentiation
(`aidAdjointIter`, `aidHypergrad`), exact implicit hypergradient formulas, Grazzi et al. ITD and
AID hypergradient error bounds, iteration-complexity thresholds, and quadratic witnesses on `ℝ × ℝ`.

## Main declarations

- **Fixed-point and ITD/AID iterates**: `lowerIter`, `lowerIter_zero`, `lowerIter_succ`,
  `lowerIter_eq_iterate`, `norm_lowerIter_sub_fixedPt_le`, `itdDerivIter`, `itdDerivIter_zero`,
  `itdDerivIter_succ`, `norm_itdDerivIter_le`, `itdObj`, `itdObj_def`, `hasFDerivAt_lowerIter`,
  `hasGradientAt_itdObj`.
- **Neumann inverse and AID solver**: `oneSubInv`, `oneSubInv_def`, `oneSubInv_eq_tsum`,
  `oneSub_comp_oneSubInv`, `oneSubInv_comp_oneSub`, `oneSubInv_eq_one_add_comp`,
  `norm_oneSubInv_le`, `adjoint_oneSubInv`, `aidAdjointIter`, `aidAdjointIter_zero`,
  `aidAdjointIter_succ`, `aidAdjointIter_eq_sum`, `aidAdjointIter_sub_exact`,
  `norm_aidAdjointIter_sub_exact_le`, `norm_aidAdjointIter_sub_exact_le_div`, `aidHypergrad`,
  `aidHypergrad_def`, `aidHypergrad_zero`.
- **Exact implicit hypergradient**: `fderiv_implicit_fixedPt_eq`,
  `norm_fderiv_implicit_fixedPt_le`, `hasGradientAt_bilevelObj`.
- **Grazzi et al. ITD/AID error bounds**: `hypergradC1`, `hypergradC1_def`, `hypergradC2`,
  `hypergradC2_def`, `hypergradC3`, `hypergradC3_def`, `norm_itdDerivIter_sub_exact_le`,
  `norm_itdHypergrad_sub_exact_le`, `norm_aidHypergrad_sub_exact_le`.
- **Complexity inversions**: `mul_rpow_le_inv_exp_one_mul_log_inv`,
  `two_mul_pow_add_mul_pow_sub_one_le`, `itd_inexact_bound_of_ge_threshold`,
  `aid_inexact_bound_of_ge_threshold`.
- **Quadratic witnesses on `ℝ × ℝ`**: `lowerIter_quad_witness`, `itdObj_quad_witness`,
  `hasGradientAt_exact_quad_witness`, `hasGradientAt_itdObj_quad_witness`,
  `aidAdjointIter_quad_witness`, `aidHypergrad_quad_witness`, `quad_witness_itd_error_eq`,
  `quad_witness_error_at_one`.
-/

@[expose] public section

open Filter
open scoped Topology InnerProduct InnerProductSpace

namespace Optimization.Bilevel

/-! ### Lower-Level Fixed-Point and ITD Iterates -/

section LowerIter

variable {W X : Type*}

/-- The `t`-step lower-level fixed-point iterate `w_t(x) = Φ(·, x)^t(w₀)`. -/
def lowerIter (Φ : W × X → W) (w₀ : W) (x : X) : ℕ → W
  | 0 => w₀
  | i + 1 => Φ (lowerIter Φ w₀ x i, x)

@[simp, grind =]
theorem lowerIter_zero (Φ : W × X → W) (w₀ : W) (x : X) :
    lowerIter Φ w₀ x 0 = w₀ := rfl

@[simp, grind =]
theorem lowerIter_succ (Φ : W × X → W) (w₀ : W) (x : X) (i : ℕ) :
    lowerIter Φ w₀ x (i + 1) = Φ (lowerIter Φ w₀ x i, x) := rfl

/-- Characterization of `lowerIter` as function iteration of `w ↦ Φ (w, x)`. -/
theorem lowerIter_eq_iterate (Φ : W × X → W) (w₀ : W) (x : X) (t : ℕ) :
    lowerIter Φ w₀ x t = (fun w ↦ Φ (w, x))^[t] w₀ := by
  induction t with
  | zero => rfl
  | succ i ih => rw [lowerIter_succ, ih, Function.iterate_succ_apply']

/-- The `t`-step ITD outer objective `f_t(x) = E(w_t(x), x)`. -/
def itdObj (E : W × X → ℝ) (Φ : W × X → W) (w₀ : W) (t : ℕ) (x : X) : ℝ :=
  E (lowerIter Φ w₀ x t, x)

/-- Definitional unfolding of `itdObj`. -/
theorem itdObj_def (E : W × X → ℝ) (Φ : W × X → W) (w₀ : W) (t : ℕ) (x : X) :
    itdObj E Φ w₀ t x = E (lowerIter Φ w₀ x t, x) := rfl

end LowerIter

section Contraction

variable {W X : Type*} [NormedAddCommGroup W]

/-- Linear convergence of `lowerIter` to a fixed point `wStar` when `Φ(·, x)` is `q`-Lipschitz. -/
theorem norm_lowerIter_sub_fixedPt_le {Φ : W × X → W} {w₀ wStar : W} {x : X} {q : ℝ}
    (hfix : Φ (wStar, x) = wStar)
    (hLip : ∀ w₁ w₂ : W, ‖Φ (w₁, x) - Φ (w₂, x)‖ ≤ q * ‖w₁ - w₂‖) (t : ℕ) :
    ‖lowerIter Φ w₀ x t - wStar‖ ≤ q ^ t * ‖w₀ - wStar‖ := by
  by_cases h0 : w₀ = wStar
  · subst h0
    have hconst : ∀ n : ℕ, lowerIter Φ w₀ x n = w₀ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ i ih => simp [ih, hfix]
    simp [hconst t]
  · have hq0 : 0 ≤ q :=
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hLip w₀ wStar)) (norm_sub_pos_iff.2 h0)
    induction t with
    | zero => simp
    | succ i ih =>
      rw [lowerIter_succ, pow_succ', mul_assoc]
      calc ‖Φ (lowerIter Φ w₀ x i, x) - wStar‖
          = ‖Φ (lowerIter Φ w₀ x i, x) - Φ (wStar, x)‖ := by rw [hfix]
        _ ≤ q * ‖lowerIter Φ w₀ x i - wStar‖ := hLip _ _
        _ ≤ q * (q ^ i * ‖w₀ - wStar‖) := mul_le_mul_of_nonneg_left ih hq0

end Contraction

section ItdDeriv

variable {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Forward-mode ITD Jacobian sequence `D₀ = 0`, `D_{i+1} = A_i ∘ D_i + B_i`. -/
def itdDerivIter (A : ℕ → (W →L[ℝ] W)) (B : ℕ → (X →L[ℝ] W)) : ℕ → (X →L[ℝ] W)
  | 0 => 0
  | i + 1 => (A i).comp (itdDerivIter A B i) + B i

@[simp, grind =]
theorem itdDerivIter_zero (A : ℕ → (W →L[ℝ] W)) (B : ℕ → (X →L[ℝ] W)) :
    itdDerivIter A B 0 = 0 := rfl

@[simp, grind =]
theorem itdDerivIter_succ (A : ℕ → (W →L[ℝ] W)) (B : ℕ → (X →L[ℝ] W)) (i : ℕ) :
    itdDerivIter A B (i + 1) = (A i).comp (itdDerivIter A B i) + B i := rfl

/-- Uniform operator-norm bound `‖itdDerivIter A B t‖ ≤ L / (1 - q)` when `‖A i‖ ≤ q < 1` and
`‖B i‖ ≤ L` for all `i < t`. -/
theorem norm_itdDerivIter_le {A : ℕ → (W →L[ℝ] W)} {B : ℕ → (X →L[ℝ] W)} {q L : ℝ}
    (hq : q < 1) (hL : 0 ≤ L) (t : ℕ) (hA : ∀ i < t, ‖A i‖ ≤ q)
    (hB : ∀ i < t, ‖B i‖ ≤ L) :
    ‖itdDerivIter A B t‖ ≤ L / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq
  induction t with
  | zero => rw [itdDerivIter_zero, norm_zero]; positivity
  | succ i ih =>
    have hq_nn : 0 ≤ q := (norm_nonneg _).trans (hA i (Nat.lt_succ_self i))
    have hi_le := ih (fun j hj ↦ hA j (hj.trans (Nat.lt_succ_self i)))
      (fun j hj ↦ hB j (hj.trans (Nat.lt_succ_self i)))
    calc ‖itdDerivIter A B (i + 1)‖
        ≤ ‖(A i).comp (itdDerivIter A B i)‖ + ‖B i‖ := norm_add_le _ _
      _ ≤ ‖A i‖ * ‖itdDerivIter A B i‖ + ‖B i‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) le_rfl
      _ ≤ q * (L / (1 - q)) + L := by
          gcongr
          · exact hA i (Nat.lt_succ_self i)
          · exact hB i (Nat.lt_succ_self i)
      _ = L / (1 - q) := by field_simp; ring

/-- Chain rule for `lowerIter`: if `Φ` has joint Fréchet derivative `(A i).coprod (B i)` at
`(lowerIter Φ w₀ x i, x)` for every `i < t`, then `y ↦ lowerIter Φ w₀ y t` has Fréchet
derivative `itdDerivIter A B t` at `x`. -/
theorem hasFDerivAt_lowerIter {Φ : W × X → W} {w₀ : W} {x : X}
    {A : ℕ → (W →L[ℝ] W)} {B : ℕ → (X →L[ℝ] W)} {t : ℕ}
    (hΦ : ∀ i < t, HasFDerivAt Φ ((A i).coprod (B i)) (lowerIter Φ w₀ x i, x)) :
    HasFDerivAt (fun y ↦ lowerIter Φ w₀ y t) (itdDerivIter A B t) x := by
  induction t with
  | zero => simpa [lowerIter_zero, itdDerivIter_zero] using hasFDerivAt_const w₀ x
  | succ i ih =>
    have hih := ih fun j hj ↦ hΦ j (hj.trans (Nat.lt_succ_self i))
    have hcomp := HasFDerivAt.comp (f := fun y ↦ (lowerIter Φ w₀ y i, y)) x
      (hΦ i (Nat.lt_succ_self i)) (hih.prodMk (hasFDerivAt_id x))
    refine hcomp.congr_fderiv ?_
    ext dx; simp [itdDerivIter_succ]

end ItdDeriv

/-! ### Neumann-Series Inverse and AID Adjoint Iteration -/

section OneSubInv

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma norm_clm_pow_apply_le (T : W →L[ℝ] W) (u : W) (k : ℕ) :
    ‖(T ^ k) u‖ ≤ ‖T‖ ^ k * ‖u‖ := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc ‖T ((T ^ j) u)‖ ≤ ‖T‖ * ‖(T ^ j) u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖T‖ * (‖T‖ ^ j * ‖u‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = ‖T‖ * ‖T‖ ^ j * ‖u‖ := by ring

variable [CompleteSpace W]

/-- Neumann-series inverse `(I - A)⁻¹` in `W →L[ℝ] W` for any contraction `‖A‖ < 1`. -/
noncomputable def oneSubInv (A : W →L[ℝ] W) (hA : ‖A‖ < 1) : W →L[ℝ] W :=
  ((Units.oneSub A hA)⁻¹ : (W →L[ℝ] W)ˣ)

/-- Definitional unfolding of `oneSubInv`. -/
theorem oneSubInv_def (A : W →L[ℝ] W) (hA : ‖A‖ < 1) :
    oneSubInv A hA = (((Units.oneSub A hA)⁻¹ : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) := rfl

/-- Neumann series expansion `oneSubInv A hA = ∑' n, A ^ n`. -/
theorem oneSubInv_eq_tsum (A : W →L[ℝ] W) (hA : ‖A‖ < 1) :
    oneSubInv A hA = ∑' n : ℕ, A ^ n := rfl

/-- Left inverse identity `(I - A) ∘ (I - A)⁻¹ = I`. -/
theorem oneSub_comp_oneSubInv (A : W →L[ℝ] W) (hA : ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ W - A).comp (oneSubInv A hA) = ContinuousLinearMap.id ℝ W :=
  (Units.oneSub A hA).val_inv

/-- Right inverse identity `(I - A)⁻¹ ∘ (I - A) = I`. -/
theorem oneSubInv_comp_oneSub (A : W →L[ℝ] W) (hA : ‖A‖ < 1) :
    (oneSubInv A hA).comp (ContinuousLinearMap.id ℝ W - A) = ContinuousLinearMap.id ℝ W :=
  (Units.oneSub A hA).inv_val

/-- Fixed-point characterization `(I - A)⁻¹ = I + A ∘ (I - A)⁻¹`. -/
theorem oneSubInv_eq_one_add_comp (A : W →L[ℝ] W) (hA : ‖A‖ < 1) :
    oneSubInv A hA = ContinuousLinearMap.id ℝ W + A.comp (oneSubInv A hA) := by
  have h := oneSub_comp_oneSubInv A hA
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, sub_eq_iff_eq_add] at h
  simpa [add_comm] using h

/-- Operator-norm bound `‖(I - A)⁻¹‖ ≤ (1 - q)⁻¹` whenever `‖A‖ ≤ q < 1`. -/
theorem norm_oneSubInv_le {A : W →L[ℝ] W} {q : ℝ} (hAq : ‖A‖ ≤ q) (hq : q < 1) :
    ‖oneSubInv A (hAq.trans_lt hq)‖ ≤ (1 - q)⁻¹ := by
  have hA := hAq.trans_lt hq
  have hle : ‖oneSubInv A hA‖ ≤ 1 + q * ‖oneSubInv A hA‖ := by
    calc ‖oneSubInv A hA‖
        = ‖ContinuousLinearMap.id ℝ W + A.comp (oneSubInv A hA)‖ := by
          rw [← oneSubInv_eq_one_add_comp]
      _ ≤ ‖ContinuousLinearMap.id ℝ W‖ + ‖A.comp (oneSubInv A hA)‖ := norm_add_le _ _
      _ ≤ 1 + ‖A‖ * ‖oneSubInv A hA‖ :=
          add_le_add ContinuousLinearMap.norm_id_le (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 + q * ‖oneSubInv A hA‖ := by gcongr
  rw [← one_div, le_div_iff₀ (sub_pos.2 hq)]
  linarith

end OneSubInv

section HilbertSingle

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Adjoint commutes with `(I - ·)⁻¹`: `((I - A)⁻¹)† = (I - A†)⁻¹`. -/
theorem adjoint_oneSubInv (A : W →L[ℝ] W) (hA : ‖A‖ < 1) :
    (oneSubInv A hA)† = oneSubInv (A†) (by simpa using hA) := by
  set S := oneSubInv A hA; set T := oneSubInv (A†) (by simpa using hA)
  have hleft : (S†).comp (ContinuousLinearMap.id ℝ W - A†) = ContinuousLinearMap.id ℝ W := by
    have hsub : (ContinuousLinearMap.id ℝ W - A)† = ContinuousLinearMap.id ℝ W - A† := by
      rw [map_sub, ContinuousLinearMap.adjoint_id]
    rw [← hsub, ← ContinuousLinearMap.adjoint_comp, oneSub_comp_oneSubInv,
      ContinuousLinearMap.adjoint_id]
  calc S† = (S†).comp (ContinuousLinearMap.id ℝ W) := by rw [ContinuousLinearMap.comp_id]
    _ = (S†).comp ((ContinuousLinearMap.id ℝ W - A†).comp T) := by rw [oneSub_comp_oneSubInv]
    _ = ((S†).comp (ContinuousLinearMap.id ℝ W - A†)).comp T :=
        (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = T := by rw [hleft, ContinuousLinearMap.id_comp]

/-- Adjoint fixed-point iteration `u₀ = 0`, `u_{j+1} = A† u_j + g₁`. -/
noncomputable def aidAdjointIter (A : W →L[ℝ] W) (g₁ : W) : ℕ → W
  | 0 => 0
  | j + 1 => (A†) (aidAdjointIter A g₁ j) + g₁

@[simp, grind =]
theorem aidAdjointIter_zero (A : W →L[ℝ] W) (g₁ : W) : aidAdjointIter A g₁ 0 = 0 := rfl

@[simp, grind =]
theorem aidAdjointIter_succ (A : W →L[ℝ] W) (g₁ : W) (j : ℕ) :
    aidAdjointIter A g₁ (j + 1) = (A†) (aidAdjointIter A g₁ j) + g₁ := rfl

/-- Finite Neumann partial-sum formula
`aidAdjointIter A g₁ k = ∑ j ∈ Finset.range k, (A† ^ j) g₁`. -/
theorem aidAdjointIter_eq_sum (A : W →L[ℝ] W) (g₁ : W) (k : ℕ) :
    aidAdjointIter A g₁ k = ∑ j ∈ Finset.range k, (A† ^ j) g₁ := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [aidAdjointIter_succ, ih, Finset.sum_range_succ', pow_zero, one_apply_eq_self, map_sum]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [pow_succ', mul_apply_eq_comp]

/-- Exact error identity `u_k - u* = -((A† ^ k) u*)` for `aidAdjointIter`. -/
theorem aidAdjointIter_sub_exact {A : W →L[ℝ] W} (hA : ‖A‖ < 1) (g₁ : W) (k : ℕ) :
    aidAdjointIter A g₁ k - oneSubInv (A†) (by simpa using hA) g₁ =
      -((A† ^ k) (oneSubInv (A†) (by simpa using hA) g₁)) := by
  set uStar := oneSubInv (A†) (by simpa using hA) g₁
  have huStar : uStar = g₁ + (A†) uStar := by
    simpa [uStar] using congr_arg (fun T : W →L[ℝ] W ↦ T g₁)
      (oneSubInv_eq_one_add_comp (A†) (by simpa using hA))
  induction k with
  | zero => simp [uStar]
  | succ j ih =>
    calc aidAdjointIter A g₁ (j + 1) - uStar
        = ((A†) (aidAdjointIter A g₁ j) + g₁) - (g₁ + (A†) uStar) := by
          rw [aidAdjointIter_succ, ← huStar]
      _ = (A†) (aidAdjointIter A g₁ j - uStar) := by rw [map_sub]; abel
      _ = (A†) (-((A† ^ j) uStar)) := by rw [ih]
      _ = -((A† ^ (j + 1)) uStar) := by rw [map_neg, pow_succ', mul_apply_eq_comp]

/-- Contractive error bound `‖u_k - u*‖ ≤ q ^ k * ‖u*‖` for `aidAdjointIter`. -/
theorem norm_aidAdjointIter_sub_exact_le {A : W →L[ℝ] W} {q : ℝ} (hA : ‖A‖ < 1) (hAq : ‖A‖ ≤ q)
    (g₁ : W) (k : ℕ) :
    ‖aidAdjointIter A g₁ k - oneSubInv (A†) (by simpa using hA) g₁‖ ≤
      q ^ k * ‖oneSubInv (A†) (by simpa using hA) g₁‖ := by
  rw [aidAdjointIter_sub_exact hA g₁ k, norm_neg]
  have hAdj : ‖A†‖ ≤ q := by simpa using hAq
  exact (norm_clm_pow_apply_le (A†) _ k).trans (by gcongr)

/-- Explicit error bound `‖u_k - u*‖ ≤ (‖g₁‖ / (1 - q)) * q ^ k` for `aidAdjointIter`. -/
theorem norm_aidAdjointIter_sub_exact_le_div {A : W →L[ℝ] W} {q : ℝ} (hAq : ‖A‖ ≤ q) (hq : q < 1)
    (g₁ : W) (k : ℕ) :
    ‖aidAdjointIter A g₁ k - oneSubInv (A†) (by simpa using hAq.trans_lt hq) g₁‖ ≤
      (‖g₁‖ / (1 - q)) * q ^ k := by
  have hA : ‖A‖ < 1 := hAq.trans_lt hq; have hAdj : ‖A†‖ ≤ q := by simpa using hAq
  have hq_nn : 0 ≤ q := (norm_nonneg A).trans hAq
  calc ‖aidAdjointIter A g₁ k - oneSubInv (A†) (by simpa using hA) g₁‖
      ≤ q ^ k * ‖oneSubInv (A†) (by simpa using hA) g₁‖ :=
        norm_aidAdjointIter_sub_exact_le hA hAq g₁ k
    _ ≤ q ^ k * (‖oneSubInv (A†) (by simpa using hA)‖ * ‖g₁‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (pow_nonneg hq_nn k)
    _ ≤ q ^ k * ((1 - q)⁻¹ * ‖g₁‖) := by gcongr; exact norm_oneSubInv_le hAdj hq
    _ = (‖g₁‖ / (1 - q)) * q ^ k := by ring

end HilbertSingle

/-! ### Exact Implicit Hypergradient and ITD/AID Gradient Formulas -/

section ImplicitGrad

variable {W X : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Implicit differentiation formula `Dw = (I - A)⁻¹ ∘ B` for a locally fixed-point map
`w y = Φ (w y, y)`. -/
theorem fderiv_implicit_fixedPt_eq {w : X → W} {Φ : W × X → W} {Dw : X →L[ℝ] W}
    {A : W →L[ℝ] W} {B : X →L[ℝ] W} {x : X}
    (hfix : ∀ᶠ y in 𝓝 x, w y = Φ (w y, y)) (hw : HasFDerivAt w Dw x)
    (hΦ : HasFDerivAt Φ (A.coprod B) (w x, x)) (hA : ‖A‖ < 1) :
    Dw = (oneSubInv A hA).comp B := by
  have hcomp := HasFDerivAt.comp (f := fun y ↦ (w y, y)) x hΦ (hw.prodMk (hasFDerivAt_id x))
  have hsum : Dw = A.comp Dw + B := by
    have heq := hw.unique (hcomp.congr_of_eventuallyEq hfix)
    ext dx; simpa using DFunLike.congr_fun heq dx
  have hsub : (ContinuousLinearMap.id ℝ W - A).comp Dw = B := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, sub_eq_iff_eq_add]
    simpa [add_comm] using hsum
  calc Dw = (ContinuousLinearMap.id ℝ W).comp Dw := (ContinuousLinearMap.id_comp Dw).symm
    _ = ((oneSubInv A hA).comp (ContinuousLinearMap.id ℝ W - A)).comp Dw := by
        rw [oneSubInv_comp_oneSub]
    _ = (oneSubInv A hA).comp ((ContinuousLinearMap.id ℝ W - A).comp Dw) :=
        ContinuousLinearMap.comp_assoc _ _ _
    _ = (oneSubInv A hA).comp B := by rw [hsub]

/-- Operator-norm bound `‖Dw‖ ≤ ‖B‖ / (1 - q)` on the implicit derivative when `‖A‖ ≤ q < 1`. -/
theorem norm_fderiv_implicit_fixedPt_le {w : X → W} {Φ : W × X → W} {Dw : X →L[ℝ] W}
    {A : W →L[ℝ] W} {B : X →L[ℝ] W} {x : X} {q : ℝ}
    (hfix : ∀ᶠ y in 𝓝 x, w y = Φ (w y, y)) (hw : HasFDerivAt w Dw x)
    (hΦ : HasFDerivAt Φ (A.coprod B) (w x, x)) (hAq : ‖A‖ ≤ q) (hq : q < 1) :
    ‖Dw‖ ≤ ‖B‖ / (1 - q) := by
  rw [fderiv_implicit_fixedPt_eq hfix hw hΦ (hAq.trans_lt hq)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul_of_nonneg_right (norm_oneSubInv_le hAq hq) (norm_nonneg _)).trans_eq
      (inv_mul_eq_div _ _)

/-- Implicit-Jacobian error bound for `itdDerivIter` relative to `(I - AStar)⁻¹ ∘ BStar` for all
`t : ℕ`. -/
theorem norm_itdDerivIter_sub_exact_le
    {Φ : W × X → W} {w₀ wStar : W} {x : X}
    {A : ℕ → (W →L[ℝ] W)} {B : ℕ → (X →L[ℝ] W)} {AStar : W →L[ℝ] W} {BStar : X →L[ℝ] W}
    {q LΦ₂ ρ₁ ρ₂ : ℝ} (hq : q < 1) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hfix : Φ (wStar, x) = wStar)
    (hΦ_lip : ∀ w₁ w₂ : W, ‖Φ (w₁, x) - Φ (w₂, x)‖ ≤ q * ‖w₁ - w₂‖) (t : ℕ)
    (hA : ∀ i < t, ‖A i‖ ≤ q) (hAStar : ‖AStar‖ ≤ q) (hBStar : ‖BStar‖ ≤ LΦ₂)
    (hA_lip : ∀ i < t, ‖A i - AStar‖ ≤ ρ₁ * ‖lowerIter Φ w₀ x i - wStar‖)
    (hB_lip : ∀ i < t, ‖B i - BStar‖ ≤ ρ₂ * ‖lowerIter Φ w₀ x i - wStar‖) :
    ‖itdDerivIter A B t - (oneSubInv AStar (hAStar.trans_lt hq)).comp BStar‖ ≤
      (LΦ₂ / (1 - q)) * q ^ t +
        (ρ₂ + ρ₁ * LΦ₂ / (1 - q)) * ‖w₀ - wStar‖ * (t : ℝ) * q ^ (t - 1) := by
  set DStar := (oneSubInv AStar (hAStar.trans_lt hq)).comp BStar
  have h1q : 0 < 1 - q := sub_pos.2 hq; have hq_nn : 0 ≤ q := (norm_nonneg AStar).trans hAStar
  have hL_nn : 0 ≤ LΦ₂ := (norm_nonneg BStar).trans hBStar
  have hDStar_norm : ‖DStar‖ ≤ LΦ₂ / (1 - q) := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul (norm_oneSubInv_le hAStar hq) hBStar (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hDStar_eq : DStar = AStar.comp DStar + BStar := by
    calc DStar = (ContinuousLinearMap.id ℝ W +
            AStar.comp (oneSubInv AStar (hAStar.trans_lt hq))).comp BStar := by
          rw [← oneSubInv_eq_one_add_comp]
      _ = AStar.comp DStar + BStar := by
          rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp,
            ContinuousLinearMap.comp_assoc, add_comm]
  set K := (ρ₂ + ρ₁ * LΦ₂ / (1 - q)) * ‖w₀ - wStar‖; have hK_nn : 0 ≤ K := by positivity
  induction t with
  | zero => simpa [itdDerivIter_zero] using hDStar_norm
  | succ i ih =>
    have hhi := ih (fun j hj ↦ hA j (hj.trans (Nat.lt_succ_self i)))
      (fun j hj ↦ hA_lip j (hj.trans (Nat.lt_succ_self i)))
      (fun j hj ↦ hB_lip j (hj.trans (Nat.lt_succ_self i)))
    have hdiff : itdDerivIter A B (i + 1) - DStar =
        (A i).comp (itdDerivIter A B i - DStar) + (A i - AStar).comp DStar + (B i - BStar) := by
      rw [itdDerivIter_succ]; nth_rw 1 [hDStar_eq]
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
    have hw_i := norm_lowerIter_sub_fixedPt_le (w₀ := w₀) hfix hΦ_lip i
    have hAi := hA i (Nat.lt_succ_self i); have hA_lip_i := hA_lip i (Nat.lt_succ_self i)
    have hB_lip_i := hB_lip i (Nat.lt_succ_self i)
    have htri : ‖itdDerivIter A B (i + 1) - DStar‖ ≤
        q * ‖itdDerivIter A B i - DStar‖ + K * q ^ i := by
      calc ‖itdDerivIter A B (i + 1) - DStar‖
          ≤ ‖(A i).comp (itdDerivIter A B i - DStar)‖ +
              ‖(A i - AStar).comp DStar‖ + ‖B i - BStar‖ := by
            rw [hdiff]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖A i‖ * ‖itdDerivIter A B i - DStar‖ + ‖A i - AStar‖ * ‖DStar‖ + ‖B i - BStar‖ := by
            gcongr <;> exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ q * ‖itdDerivIter A B i - DStar‖ +
              (ρ₁ * ‖lowerIter Φ w₀ x i - wStar‖) * (LΦ₂ / (1 - q)) +
              ρ₂ * ‖lowerIter Φ w₀ x i - wStar‖ := by gcongr
        _ = q * ‖itdDerivIter A B i - DStar‖ +
              (ρ₂ + ρ₁ * LΦ₂ / (1 - q)) * ‖lowerIter Φ w₀ x i - wStar‖ := by ring
        _ ≤ q * ‖itdDerivIter A B i - DStar‖ + K * q ^ i := by
            have hmul := mul_le_mul_of_nonneg_left hw_i
              (by positivity : 0 ≤ ρ₂ + ρ₁ * LΦ₂ / (1 - q))
            linarith [show (ρ₂ + ρ₁ * LΦ₂ / (1 - q)) * (q ^ i * ‖w₀ - wStar‖) = K * q ^ i by
              dsimp only [K]; ring]
    have hcomb : q * ((LΦ₂ / (1 - q)) * q ^ i + K * (i : ℝ) * q ^ (i - 1)) + K * q ^ i =
        (LΦ₂ / (1 - q)) * q ^ (i + 1) + K * ((i + 1 : ℕ) : ℝ) * q ^ ((i + 1) - 1) := by
      cases i with
      | zero => simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul, add_zero,
          pow_one, Nat.zero_add, Nat.cast_one, Nat.sub_self]; ring
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ' q (m + 1), pow_succ' q m]; ring
    calc ‖itdDerivIter A B (i + 1) - DStar‖
        ≤ q * ‖itdDerivIter A B i - DStar‖ + K * q ^ i := htri
      _ ≤ q * ((LΦ₂ / (1 - q)) * q ^ i + K * (i : ℝ) * q ^ (i - 1)) + K * q ^ i := by gcongr
      _ = (LΦ₂ / (1 - q)) * q ^ (i + 1) + K * ((i + 1 : ℕ) : ℝ) * q ^ ((i + 1) - 1) := hcomb

end ImplicitGrad

section HilbertHypergrad

variable {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma hasGradientAt_comp_pair {w : X → W} {E : W × X → ℝ} {Dw : X →L[ℝ] W}
    {g₁ : W} {g₂ x : X} (hw : HasFDerivAt w Dw x)
    (hE : HasFDerivAt E ((innerSL ℝ g₁).coprod (innerSL ℝ g₂)) (w x, x)) :
    HasGradientAt (fun y ↦ E (w y, y)) (g₂ + (Dw†) g₁) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := HasFDerivAt.comp (f := fun y ↦ (w y, y)) x hE (hw.prodMk (hasFDerivAt_id x))
  refine hcomp.congr_fderiv ?_
  ext dx
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply]
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, add_comm]

/-- Chain-rule gradient formula for the `t`-step ITD objective `itdObj E Φ w₀ t`. -/
theorem hasGradientAt_itdObj {E : W × X → ℝ} {Φ : W × X → W} {w₀ : W} {x : X}
    {A : ℕ → (W →L[ℝ] W)} {B : ℕ → (X →L[ℝ] W)} {g₁ : W} {g₂ : X} {t : ℕ}
    (hΦ : ∀ i < t, HasFDerivAt Φ ((A i).coprod (B i)) (lowerIter Φ w₀ x i, x))
    (hE : HasFDerivAt E ((innerSL ℝ g₁).coprod (innerSL ℝ g₂)) (lowerIter Φ w₀ x t, x)) :
    HasGradientAt (itdObj E Φ w₀ t) (g₂ + ((itdDerivIter A B t)†) g₁) x :=
  hasGradientAt_comp_pair (hasFDerivAt_lowerIter hΦ) hE

/-- The `k`-step AID hypergradient estimate `g₂ + B† (aidAdjointIter A g₁ k)`. -/
noncomputable def aidHypergrad (A : W →L[ℝ] W) (B : X →L[ℝ] W) (g₁ : W) (g₂ : X) (k : ℕ) : X :=
  g₂ + (B†) (aidAdjointIter A g₁ k)

/-- Definitional unfolding of `aidHypergrad`. -/
theorem aidHypergrad_def (A : W →L[ℝ] W) (B : X →L[ℝ] W) (g₁ : W) (g₂ : X) (k : ℕ) :
    aidHypergrad A B g₁ g₂ k = g₂ + (B†) (aidAdjointIter A g₁ k) := rfl

@[simp, grind =]
theorem aidHypergrad_zero (A : W →L[ℝ] W) (B : X →L[ℝ] W) (g₁ : W) (g₂ : X) :
    aidHypergrad A B g₁ g₂ 0 = g₂ := by simp [aidHypergrad_def]

/-- Exact implicit hypergradient formula `∇ (y ↦ E(w y, y))(x) = g₂ + B† (I - A†)⁻¹ g₁`. -/
theorem hasGradientAt_bilevelObj {w : X → W} {Φ : W × X → W} {E : W × X → ℝ} {Dw : X →L[ℝ] W}
    {A : W →L[ℝ] W} {B : X →L[ℝ] W} {g₁ : W} {g₂ x : X}
    (hfix : ∀ᶠ y in 𝓝 x, w y = Φ (w y, y)) (hw : HasFDerivAt w Dw x)
    (hΦ : HasFDerivAt Φ (A.coprod B) (w x, x)) (hA : ‖A‖ < 1)
    (hE : HasFDerivAt E ((innerSL ℝ g₁).coprod (innerSL ℝ g₂)) (w x, x)) :
    HasGradientAt (fun y ↦ E (w y, y)) (g₂ + (B†) (oneSubInv (A†) (by simpa using hA) g₁)) x := by
  have hgrad := hasGradientAt_comp_pair hw hE
  have hDw : Dw = (oneSubInv A hA).comp B := fderiv_implicit_fixedPt_eq hfix hw hΦ hA
  rwa [hDw, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
    adjoint_oneSubInv A hA] at hgrad

end HilbertHypergrad

/-! ### Grazzi et al. ITD and AID Hypergradient Error Bounds -/

section GrazziBounds

/-- Constant `c₁ = (ν₂ + ν₁ L_{Φ,2} / (1 - q)) d₀` in Grazzi et al.'s ITD/AID error bounds. -/
noncomputable def hypergradC1 (q LΦ₂ ν₁ ν₂ d₀ : ℝ) : ℝ := (ν₂ + ν₁ * LΦ₂ / (1 - q)) * d₀

/-- Definitional unfolding of `hypergradC1`. -/
theorem hypergradC1_def (q LΦ₂ ν₁ ν₂ d₀ : ℝ) :
    hypergradC1 q LΦ₂ ν₁ ν₂ d₀ = (ν₂ + ν₁ * LΦ₂ / (1 - q)) * d₀ := rfl

/-- Constant `c₂ = (ρ₂ + ρ₁ L_{Φ,2} / (1 - q)) L_{E,1} d₀` in Grazzi et al.'s bounds. -/
noncomputable def hypergradC2 (q LΦ₂ LE₁ ρ₁ ρ₂ d₀ : ℝ) : ℝ :=
  (ρ₂ + ρ₁ * LΦ₂ / (1 - q)) * LE₁ * d₀

/-- Definitional unfolding of `hypergradC2`. -/
theorem hypergradC2_def (q LΦ₂ LE₁ ρ₁ ρ₂ d₀ : ℝ) :
    hypergradC2 q LΦ₂ LE₁ ρ₁ ρ₂ d₀ = (ρ₂ + ρ₁ * LΦ₂ / (1 - q)) * LE₁ * d₀ := rfl

/-- Constant `c₃ = L_{E,1} L_{Φ,2} / (1 - q)` in Grazzi et al.'s ITD/AID error bounds. -/
noncomputable def hypergradC3 (q LΦ₂ LE₁ : ℝ) : ℝ := LE₁ * LΦ₂ / (1 - q)

/-- Definitional unfolding of `hypergradC3`. -/
theorem hypergradC3_def (q LΦ₂ LE₁ : ℝ) :
    hypergradC3 q LΦ₂ LE₁ = LE₁ * LΦ₂ / (1 - q) := rfl

variable {W X : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Grazzi et al. ITD hypergradient error bound** for every `t : ℕ`:
`‖(g₂ t + (itdDerivIter A B t)† (g₁ t)) - (g₂Star + BStar† (oneSubInv AStar† _ g₁Star))‖ ≤`
`(c₁ + c₃) * q ^ t + c₂ * (t : ℝ) * q ^ (t - 1)`. -/
theorem norm_itdHypergrad_sub_exact_le
    {Φ : W × X → W} {w₀ wStar : W} {x : X}
    {A : ℕ → (W →L[ℝ] W)} {B : ℕ → (X →L[ℝ] W)} {AStar : W →L[ℝ] W} {BStar : X →L[ℝ] W}
    {g₁ : ℕ → W} {g₂ : ℕ → X} {g₁Star : W} {g₂Star : X}
    {q LΦ₂ LE₁ ρ₁ ρ₂ ν₁ ν₂ : ℝ} (hq : q < 1)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    (hfix : Φ (wStar, x) = wStar)
    (hΦ_lip : ∀ w₁ w₂ : W, ‖Φ (w₁, x) - Φ (w₂, x)‖ ≤ q * ‖w₁ - w₂‖) (t : ℕ)
    (hA : ∀ i < t, ‖A i‖ ≤ q) (hB : ∀ i < t, ‖B i‖ ≤ LΦ₂)
    (hAStar : ‖AStar‖ ≤ q) (hBStar : ‖BStar‖ ≤ LΦ₂)
    (hA_lip : ∀ i < t, ‖A i - AStar‖ ≤ ρ₁ * ‖lowerIter Φ w₀ x i - wStar‖)
    (hB_lip : ∀ i < t, ‖B i - BStar‖ ≤ ρ₂ * ‖lowerIter Φ w₀ x i - wStar‖)
    (hg₁Star : ‖g₁Star‖ ≤ LE₁)
    (hg₁_lip : ‖g₁ t - g₁Star‖ ≤ ν₁ * ‖lowerIter Φ w₀ x t - wStar‖)
    (hg₂_lip : ‖g₂ t - g₂Star‖ ≤ ν₂ * ‖lowerIter Φ w₀ x t - wStar‖) :
    ‖(g₂ t + ((itdDerivIter A B t)†) (g₁ t)) -
        (g₂Star + (BStar†) (oneSubInv (AStar†) (by simpa using hAStar.trans_lt hq) g₁Star))‖ ≤
      (hypergradC1 q LΦ₂ ν₁ ν₂ ‖w₀ - wStar‖ + hypergradC3 q LΦ₂ LE₁) * q ^ t +
        hypergradC2 q LΦ₂ LE₁ ρ₁ ρ₂ ‖w₀ - wStar‖ * (t : ℝ) * q ^ (t - 1) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq; have hq_nn : 0 ≤ q := (norm_nonneg AStar).trans hAStar
  have hL_nn : 0 ≤ LΦ₂ := (norm_nonneg BStar).trans hBStar
  have hE_nn : 0 ≤ LE₁ := (norm_nonneg g₁Star).trans hg₁Star
  set DStar := (oneSubInv AStar (hAStar.trans_lt hq)).comp BStar
  have hDStar_adj : (DStar†) g₁Star =
      (BStar†) (oneSubInv (AStar†) (by simpa using hAStar.trans_lt hq) g₁Star) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply,
      adjoint_oneSubInv AStar (hAStar.trans_lt hq)]
  have hsplit : (g₂ t + ((itdDerivIter A B t)†) (g₁ t)) - (g₂Star + (DStar†) g₁Star) =
      (g₂ t - g₂Star) + ((itdDerivIter A B t)†) (g₁ t - g₁Star) +
        ((itdDerivIter A B t - DStar)†) g₁Star := by simp only [map_sub, sub_apply]; abel
  have hDt : ‖(itdDerivIter A B t)†‖ ≤ LΦ₂ / (1 - q) := by
    simpa using norm_itdDerivIter_le hq hL_nn t hA hB
  have hDdiff : ‖(itdDerivIter A B t - DStar)†‖ ≤ (LΦ₂ / (1 - q)) * q ^ t +
      (ρ₂ + ρ₁ * LΦ₂ / (1 - q)) * ‖w₀ - wStar‖ * (t : ℝ) * q ^ (t - 1) := by
    rw [LinearIsometryEquiv.norm_map]
    exact norm_itdDerivIter_sub_exact_le hq hρ₁ hρ₂ hfix hΦ_lip t hA hAStar hBStar hA_lip hB_lip
  have hwt := norm_lowerIter_sub_fixedPt_le (w₀ := w₀) hfix hΦ_lip t
  have hterm1 : ‖g₂ t - g₂Star‖ ≤ ν₂ * (q ^ t * ‖w₀ - wStar‖) :=
    hg₂_lip.trans (mul_le_mul_of_nonneg_left hwt hν₂)
  have hterm2 : ‖((itdDerivIter A B t)†) (g₁ t - g₁Star)‖ ≤
      (LΦ₂ / (1 - q)) * (ν₁ * (q ^ t * ‖w₀ - wStar‖)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      mul_le_mul hDt (hg₁_lip.trans (mul_le_mul_of_nonneg_left hwt hν₁))
        (norm_nonneg _) (by positivity)
  have hterm3 : ‖((itdDerivIter A B t - DStar)†) g₁Star‖ ≤
      ((LΦ₂ / (1 - q)) * q ^ t +
        (ρ₂ + ρ₁ * LΦ₂ / (1 - q)) * ‖w₀ - wStar‖ * (t : ℝ) * q ^ (t - 1)) * LE₁ :=
    (ContinuousLinearMap.le_opNorm _ _).trans <|
      mul_le_mul hDdiff hg₁Star (norm_nonneg _) (by positivity)
  rw [← hDStar_adj, hsplit]
  calc ‖(g₂ t - g₂Star) + ((itdDerivIter A B t)†) (g₁ t - g₁Star) +
          ((itdDerivIter A B t - DStar)†) g₁Star‖
      ≤ ‖g₂ t - g₂Star‖ + ‖((itdDerivIter A B t)†) (g₁ t - g₁Star)‖ +
          ‖((itdDerivIter A B t - DStar)†) g₁Star‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ν₂ * (q ^ t * ‖w₀ - wStar‖) + (LΦ₂ / (1 - q)) * (ν₁ * (q ^ t * ‖w₀ - wStar‖)) +
          ((LΦ₂ / (1 - q)) * q ^ t +
            (ρ₂ + ρ₁ * LΦ₂ / (1 - q)) * ‖w₀ - wStar‖ * (t : ℝ) * q ^ (t - 1)) * LE₁ := by gcongr
    _ = (hypergradC1 q LΦ₂ ν₁ ν₂ ‖w₀ - wStar‖ + hypergradC3 q LΦ₂ LE₁) * q ^ t +
          hypergradC2 q LΦ₂ LE₁ ρ₁ ρ₂ ‖w₀ - wStar‖ * (t : ℝ) * q ^ (t - 1) := by
        rw [hypergradC1_def, hypergradC2_def, hypergradC3_def]; ring

/-- **Grazzi et al. AID hypergradient error bound** for all `t, k : ℕ`:
`‖aidHypergrad A_t B_t g₁_t g₂_t k - (g₂Star + BStar† (oneSubInv AStar† _ g₁Star))‖ ≤`
`(c₁ + c₂ / (1 - q)) * q ^ t + c₃ * q ^ k`. -/
theorem norm_aidHypergrad_sub_exact_le
    {Φ : W × X → W} {w₀ wStar : W} {x : X}
    {A_t AStar : W →L[ℝ] W} {B_t BStar : X →L[ℝ] W}
    {g₁_t g₁Star : W} {g₂_t g₂Star : X}
    {q LΦ₂ LE₁ ρ₁ ρ₂ ν₁ ν₂ : ℝ} (hq : q < 1)
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂)
    (hfix : Φ (wStar, x) = wStar)
    (hΦ_lip : ∀ w₁ w₂ : W, ‖Φ (w₁, x) - Φ (w₂, x)‖ ≤ q * ‖w₁ - w₂‖) (t k : ℕ)
    (hAt : ‖A_t‖ ≤ q) (hBt : ‖B_t‖ ≤ LΦ₂) (hAStar : ‖AStar‖ ≤ q) (hBStar : ‖BStar‖ ≤ LΦ₂)
    (hAt_lip : ‖A_t - AStar‖ ≤ ρ₁ * ‖lowerIter Φ w₀ x t - wStar‖)
    (hBt_lip : ‖B_t - BStar‖ ≤ ρ₂ * ‖lowerIter Φ w₀ x t - wStar‖)
    (hg₁t : ‖g₁_t‖ ≤ LE₁) (hg₁Star : ‖g₁Star‖ ≤ LE₁)
    (hg₁_lip : ‖g₁_t - g₁Star‖ ≤ ν₁ * ‖lowerIter Φ w₀ x t - wStar‖)
    (hg₂_lip : ‖g₂_t - g₂Star‖ ≤ ν₂ * ‖lowerIter Φ w₀ x t - wStar‖) :
    ‖aidHypergrad A_t B_t g₁_t g₂_t k -
        (g₂Star + (BStar†) (oneSubInv (AStar†) (by simpa using hAStar.trans_lt hq) g₁Star))‖ ≤
      (hypergradC1 q LΦ₂ ν₁ ν₂ ‖w₀ - wStar‖ +
          hypergradC2 q LΦ₂ LE₁ ρ₁ ρ₂ ‖w₀ - wStar‖ / (1 - q)) * q ^ t +
        hypergradC3 q LΦ₂ LE₁ * q ^ k := by
  have h1q : 0 < 1 - q := sub_pos.2 hq; have hq_nn : 0 ≤ q := (norm_nonneg AStar).trans hAStar
  have hL_nn : 0 ≤ LΦ₂ := (norm_nonneg BStar).trans hBStar
  have hE_nn : 0 ≤ LE₁ := (norm_nonneg g₁Star).trans hg₁Star
  have hAt_adj : ‖A_t†‖ ≤ q := by simpa using hAt
  have hAStar_adj : ‖AStar†‖ ≤ q := by simpa using hAStar
  set u_t := oneSubInv (A_t†) (hAt_adj.trans_lt hq) g₁_t
  set uStar := oneSubInv (AStar†) (hAStar_adj.trans_lt hq) g₁Star
  have huStar_norm : ‖uStar‖ ≤ LE₁ / (1 - q) := (ContinuousLinearMap.le_opNorm _ _).trans <|
    (mul_le_mul (norm_oneSubInv_le hAStar_adj hq) hg₁Star (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hwt := norm_lowerIter_sub_fixedPt_le (w₀ := w₀) hfix hΦ_lip t
  have hAt_adj_lip : ‖(A_t - AStar)†‖ ≤ ρ₁ * ‖lowerIter Φ w₀ x t - wStar‖ :=
    (LinearIsometryEquiv.norm_map _ _).le.trans hAt_lip
  have hBt_adj_lip : ‖(B_t - BStar)†‖ ≤ ρ₂ * ‖lowerIter Φ w₀ x t - wStar‖ :=
    (LinearIsometryEquiv.norm_map _ _).le.trans hBt_lip
  have hudiff_eq : u_t - uStar =
      oneSubInv (A_t†) (hAt_adj.trans_lt hq) ((g₁_t - g₁Star) + ((A_t - AStar)†) uStar) := by
    have ht_id : u_t - (A_t†) u_t = g₁_t := by
      simpa [u_t] using congr_arg (fun T : W →L[ℝ] W ↦ T g₁_t)
        (oneSub_comp_oneSubInv (A_t†) (hAt_adj.trans_lt hq))
    have hs_id : uStar - (AStar†) uStar = g₁Star := by
      simpa [uStar] using congr_arg (fun T : W →L[ℝ] W ↦ T g₁Star)
        (oneSub_comp_oneSubInv (AStar†) (hAStar_adj.trans_lt hq))
    have hlin : (ContinuousLinearMap.id ℝ W - A_t†) (u_t - uStar) =
        (g₁_t - g₁Star) + ((A_t - AStar)†) uStar := by
      simp only [sub_apply, ContinuousLinearMap.id_apply, map_sub]; rw [← ht_id, ← hs_id]; abel
    have hcancel : oneSubInv (A_t†) (hAt_adj.trans_lt hq)
        ((ContinuousLinearMap.id ℝ W - A_t†) (u_t - uStar)) = u_t - uStar := by
      simpa using congr_arg (fun T : W →L[ℝ] W ↦ T (u_t - uStar))
        (oneSubInv_comp_oneSub (A_t†) (hAt_adj.trans_lt hq))
    exact hcancel ▸ congr_arg (oneSubInv (A_t†) (hAt_adj.trans_lt hq)) hlin
  have hudiff_norm : ‖u_t - uStar‖ ≤
      ((ν₁ + ρ₁ * LE₁ / (1 - q)) / (1 - q)) * (q ^ t * ‖w₀ - wStar‖) := by
    rw [hudiff_eq]
    have h2 : ‖(g₁_t - g₁Star) + ((A_t - AStar)†) uStar‖ ≤
        (ν₁ + ρ₁ * LE₁ / (1 - q)) * (q ^ t * ‖w₀ - wStar‖) := by
      calc ‖(g₁_t - g₁Star) + ((A_t - AStar)†) uStar‖
          ≤ ‖g₁_t - g₁Star‖ + ‖(A_t - AStar)†‖ * ‖uStar‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _))
        _ ≤ ν₁ * ‖lowerIter Φ w₀ x t - wStar‖ +
              (ρ₁ * ‖lowerIter Φ w₀ x t - wStar‖) * (LE₁ / (1 - q)) := by gcongr
        _ = (ν₁ + ρ₁ * LE₁ / (1 - q)) * ‖lowerIter Φ w₀ x t - wStar‖ := by ring
        _ ≤ (ν₁ + ρ₁ * LE₁ / (1 - q)) * (q ^ t * ‖w₀ - wStar‖) :=
            mul_le_mul_of_nonneg_left hwt (by positivity)
    exact ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul
      (norm_oneSubInv_le hAt_adj hq) h2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hsplit : aidHypergrad A_t B_t g₁_t g₂_t k - (g₂Star + (BStar†) uStar) =
      (g₂_t - g₂Star) + (B_t†) (aidAdjointIter A_t g₁_t k - u_t) +
        (B_t†) (u_t - uStar) + ((B_t - BStar)†) uStar := by
    simp only [aidHypergrad_def, map_sub, sub_apply]; abel
  have hBt_adj : ‖B_t†‖ ≤ LΦ₂ := by simpa using hBt
  have hterm1 : ‖g₂_t - g₂Star‖ ≤ ν₂ * (q ^ t * ‖w₀ - wStar‖) :=
    hg₂_lip.trans (mul_le_mul_of_nonneg_left hwt hν₂)
  have hterm2 : ‖(B_t†) (aidAdjointIter A_t g₁_t k - u_t)‖ ≤ hypergradC3 q LΦ₂ LE₁ * q ^ k :=
    ((ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul hBt_adj
      ((norm_aidAdjointIter_sub_exact_le_div hAt hq g₁_t k).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hg₁t h1q.le) (pow_nonneg hq_nn k)))
      (norm_nonneg _) hL_nn).trans_eq (by rw [hypergradC3_def]; ring)
  have hterm3 : ‖(B_t†) (u_t - uStar)‖ ≤
      LΦ₂ * (((ν₁ + ρ₁ * LE₁ / (1 - q)) / (1 - q)) * (q ^ t * ‖w₀ - wStar‖)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hBt_adj hudiff_norm (norm_nonneg _) hL_nn)
  have hterm4 : ‖((B_t - BStar)†) uStar‖ ≤ ρ₂ * (q ^ t * ‖w₀ - wStar‖) * (LE₁ / (1 - q)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans <| mul_le_mul
      (hBt_adj_lip.trans (mul_le_mul_of_nonneg_left hwt hρ₂)) huStar_norm (norm_nonneg _)
      (by positivity)
  rw [hsplit]
  calc ‖(g₂_t - g₂Star) + (B_t†) (aidAdjointIter A_t g₁_t k - u_t) +
          (B_t†) (u_t - uStar) + ((B_t - BStar)†) uStar‖
      ≤ ‖g₂_t - g₂Star‖ + ‖(B_t†) (aidAdjointIter A_t g₁_t k - u_t)‖ +
          ‖(B_t†) (u_t - uStar)‖ + ‖((B_t - BStar)†) uStar‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ ν₂ * (q ^ t * ‖w₀ - wStar‖) + hypergradC3 q LΦ₂ LE₁ * q ^ k +
          LΦ₂ * (((ν₁ + ρ₁ * LE₁ / (1 - q)) / (1 - q)) * (q ^ t * ‖w₀ - wStar‖)) +
          ρ₂ * (q ^ t * ‖w₀ - wStar‖) * (LE₁ / (1 - q)) := by gcongr
    _ = (hypergradC1 q LΦ₂ ν₁ ν₂ ‖w₀ - wStar‖ +
            hypergradC2 q LΦ₂ LE₁ ρ₁ ρ₂ ‖w₀ - wStar‖ / (1 - q)) * q ^ t +
          hypergradC3 q LΦ₂ LE₁ * q ^ k := by rw [hypergradC1_def, hypergradC2_def]; ring

end GrazziBounds

/-! ### Exponential-Polynomial Bound and ITD/AID Iteration Complexity Thresholds -/

section ComplexityThresholds

/-- Elementary bound `s * q ^ s ≤ (exp 1 * log q⁻¹)⁻¹` for `0 < q < 1` and `0 ≤ s`. -/
theorem mul_rpow_le_inv_exp_one_mul_log_inv {q s : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hs : 0 ≤ s) : s * q ^ s ≤ (Real.exp 1 * Real.log q⁻¹)⁻¹ := by
  have hlog_pos : 0 < Real.log q⁻¹ := Real.log_pos ((one_lt_inv₀ hq0).2 hq1)
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp only [zero_mul]; positivity
  · set a := Real.log q⁻¹; set u := a * s
    have hu_pos : 0 < u := mul_pos hlog_pos hs_pos
    have hu_mul : u * Real.exp 1 ≤ Real.exp u :=
      (mul_le_mul_of_nonneg_right (by simpa using Real.add_one_le_exp (u - 1))
        hexp_pos.le).trans_eq (by rw [← Real.exp_add, sub_add_cancel])
    have hrpow : q ^ s = (Real.exp u)⁻¹ := by
      rw [Real.rpow_def_of_pos hq0, ← Real.exp_neg]; congr 1
      have hlogq : Real.log q = -a := by dsimp only [a]; rw [Real.log_inv]; ring
      dsimp only [u]; rw [hlogq]; ring
    have hinv_exp : (Real.exp u)⁻¹ ≤ (u * Real.exp 1)⁻¹ :=
      (inv_le_inv₀ (Real.exp_pos u) (mul_pos hu_pos hexp_pos)).2 hu_mul
    calc s * q ^ s = s * (Real.exp u)⁻¹ := by rw [hrpow]
      _ ≤ s * (u * Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left hinv_exp hs_pos.le
      _ = (Real.exp 1 * a)⁻¹ := by dsimp only [u]; field_simp

/-- Exponential-polynomial absorption bound for ITD: for `0 < q < 1`, `0 < ε`, and `t : ℕ`,
`2 * q ^ t + t * q ^ (t - 1) ≤ ((1 + 2 * ε * q * log q⁻¹) / (ε * q * log q⁻¹)) * q ^ ((1 - ε) * t)`.
-/
theorem two_mul_pow_add_mul_pow_sub_one_le {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (t : ℕ) :
    2 * q ^ t + (t : ℝ) * q ^ (t - 1) ≤
      ((1 + 2 * ε * q * Real.log q⁻¹) / (ε * q * Real.log q⁻¹)) *
        q ^ ((1 - ε) * (t : ℝ)) := by
  have hlog_pos : 0 < Real.log q⁻¹ := Real.log_pos ((one_lt_inv₀ hq0).2 hq1)
  have hu_pos : 0 < ε * q * Real.log q⁻¹ := by positivity
  cases t with
  | zero =>
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero, mul_zero, Real.rpow_zero]
    rw [le_div_iff₀ hu_pos]; linarith [mul_pos (by norm_num : (0 : ℝ) < 2) hu_pos]
  | succ n =>
    have hsplit : (n + 1 : ℝ) = ε * (n + 1 : ℝ) + (1 - ε) * (n + 1 : ℝ) := by ring
    have hrpow_t : q ^ (n + 1) = q ^ (ε * (n + 1 : ℝ)) * q ^ ((1 - ε) * (n + 1 : ℝ)) := by
      rw [← Real.rpow_natCast q (n + 1), Nat.cast_add, Nat.cast_one]
      conv_lhs => rw [hsplit, Real.rpow_add hq0]
    have hpow_le_one : q ^ (ε * (n + 1 : ℝ)) ≤ 1 :=
      Real.rpow_le_one hq0.le hq1.le (by positivity)
    have hfirst : 2 * q ^ (n + 1) ≤ 2 * q ^ ((1 - ε) * ((n + 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_add, Nat.cast_one, hrpow_t]
      calc 2 * (q ^ (ε * (n + 1 : ℝ)) * q ^ ((1 - ε) * (n + 1 : ℝ)))
          ≤ 2 * (1 * q ^ ((1 - ε) * (n + 1 : ℝ))) := by gcongr
        _ = 2 * q ^ ((1 - ε) * (n + 1 : ℝ)) := by ring
    have hrpow_n : q ^ n = q⁻¹ * q ^ (n + 1) := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hq0.ne', one_mul]
    have hmul_rpow := mul_rpow_le_inv_exp_one_mul_log_inv hq0 hq1 (by positivity : 0 ≤ ε * (n + 1))
    have hinv_exp : (Real.exp 1 * Real.log q⁻¹)⁻¹ ≤ (Real.log q⁻¹)⁻¹ :=
      (inv_le_inv₀ (mul_pos (Real.exp_pos 1) hlog_pos) hlog_pos).2
        (le_mul_of_one_le_left hlog_pos.le (Real.one_le_exp zero_le_one))
    have hsecond : ((n + 1 : ℕ) : ℝ) * q ^ ((n + 1) - 1) ≤
        (ε * q * Real.log q⁻¹)⁻¹ * q ^ ((1 - ε) * ((n + 1 : ℕ) : ℝ)) := by
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [hrpow_n, hrpow_t]
      have hrew : (n + 1 : ℝ) * (q⁻¹ * (q ^ (ε * (n + 1 : ℝ)) * q ^ ((1 - ε) * (n + 1 : ℝ)))) =
          (ε * q)⁻¹ * (ε * (n + 1 : ℝ) * q ^ (ε * (n + 1 : ℝ))) *
            q ^ ((1 - ε) * (n + 1 : ℝ)) := by field_simp
      rw [hrew]
      have hcomb := mul_le_mul_of_nonneg_left (hmul_rpow.trans hinv_exp)
        (by positivity : 0 ≤ (ε * q)⁻¹)
      calc (ε * q)⁻¹ * (ε * (n + 1 : ℝ) * q ^ (ε * (n + 1 : ℝ))) * q ^ ((1 - ε) * (n + 1 : ℝ))
          ≤ (ε * q)⁻¹ * (Real.log q⁻¹)⁻¹ * q ^ ((1 - ε) * (n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hcomb (Real.rpow_pos_of_pos hq0 _).le
        _ = (ε * q * Real.log q⁻¹)⁻¹ * q ^ ((1 - ε) * (n + 1 : ℝ)) := by rw [mul_inv_rev]; ring
    set v := ε * q * Real.log q⁻¹
    have hv : v ≠ 0 := hu_pos.ne'
    have hcoef : 2 + v⁻¹ = (1 + 2 * v) / v := by rw [inv_eq_one_div]; field_simp; ring
    calc 2 * q ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * q ^ ((n + 1) - 1)
        ≤ (2 + v⁻¹) * q ^ ((1 - ε) * ((n + 1 : ℕ) : ℝ)) := by linarith [add_le_add hfirst hsecond]
      _ = ((1 + 2 * ε * q * Real.log q⁻¹) / (ε * q * Real.log q⁻¹)) *
            q ^ ((1 - ε) * ((n + 1 : ℕ) : ℝ)) := by rw [hcoef]; dsimp only [v]; ring

/-- ITD iteration-count threshold: whenever `t` exceeds the logarithmic threshold, the ITD error
bound satisfies `M * (2 * q ^ t + t * q ^ (t - 1)) * Δ ≤ (σ / (1 + σ)) * τ`. -/
theorem itd_inexact_bound_of_ge_threshold {q ε M Δ σ τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hM : 0 < M) (hΔ : 0 < Δ) (hσ : 0 < σ) (hτ : 0 < τ)
    {t : ℕ}
    (ht : (1 / (1 - ε)) * Real.logb q ((σ * τ) / ((1 + σ) * Δ * M) *
      ((ε * q * Real.log q⁻¹) / (1 + 2 * ε * q * Real.log q⁻¹))) ≤ t) :
    M * (2 * q ^ t + (t : ℝ) * q ^ (t - 1)) * Δ ≤ (σ / (1 + σ)) * τ := by
  have hlog_pos : 0 < Real.log q⁻¹ := Real.log_pos ((one_lt_inv₀ hq0).2 hq1)
  have hu_pos : 0 < ε * q * Real.log q⁻¹ := by positivity
  have hden_pos : 0 < 1 + 2 * ε * q * Real.log q⁻¹ := by positivity
  have h1ε : 0 < 1 - ε := sub_pos.2 hε1; have h1σ : 0 < 1 + σ := by positivity
  set R := (σ * τ) / ((1 + σ) * Δ * M) * ((ε * q * Real.log q⁻¹) / (1 + 2 * ε * q * Real.log q⁻¹))
  have hlogb_le : Real.logb q R ≤ (1 - ε) * (t : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left ht h1ε.le
    rwa [← mul_assoc, mul_one_div_cancel h1ε.ne', one_mul] at hmul
  have hrpow_le : q ^ ((1 - ε) * (t : ℝ)) ≤ R :=
    (Real.logb_le_iff_le_rpow_of_base_lt_one hq0 hq1 (by positivity)).1 hlogb_le
  have h2_le := two_mul_pow_add_mul_pow_sub_one_le hq0 hq1 hε0 t
  have hK_pos : 0 < (1 + 2 * ε * q * Real.log q⁻¹) / (ε * q * Real.log q⁻¹) := by positivity
  have hcancel : ((1 + 2 * ε * q * Real.log q⁻¹) / (ε * q * Real.log q⁻¹)) * R =
      (σ * τ) / ((1 + σ) * Δ * M) := by
    dsimp only [R]
    calc _ = ((σ * τ) / ((1 + σ) * Δ * M)) *
            (((1 + 2 * ε * q * Real.log q⁻¹) / (ε * q * Real.log q⁻¹)) *
              ((1 + 2 * ε * q * Real.log q⁻¹) / (ε * q * Real.log q⁻¹))⁻¹) := by
          rw [inv_div]; ring
      _ = (σ * τ) / ((1 + σ) * Δ * M) := by rw [mul_inv_cancel₀ hK_pos.ne', mul_one]
  calc M * (2 * q ^ t + (t : ℝ) * q ^ (t - 1)) * Δ
      ≤ M * (((1 + 2 * ε * q * Real.log q⁻¹) / (ε * q * Real.log q⁻¹)) *
          q ^ ((1 - ε) * (t : ℝ))) * Δ := by gcongr
    _ ≤ M * (((1 + 2 * ε * q * Real.log q⁻¹) / (ε * q * Real.log q⁻¹)) * R) * Δ := by gcongr
    _ = M * ((σ * τ) / ((1 + σ) * Δ * M)) * Δ := by rw [hcancel]
    _ = (σ / (1 + σ)) * τ := by field_simp

/-- AID iteration-count threshold: whenever `t` exceeds the logarithmic threshold (with `k = t`),
the AID error bound satisfies `((M + M / (1 - q)) * q ^ t + M * q ^ t) * Δ ≤ (σ / (1 + σ)) * τ`. -/
theorem aid_inexact_bound_of_ge_threshold {q M Δ σ τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 < M) (hΔ : 0 < Δ) (hσ : 0 < σ) (hτ : 0 < τ) {t : ℕ}
    (ht : Real.logb q ((σ * τ) / ((1 + σ) * Δ * M) * ((1 - q) / (3 - 2 * q))) ≤ t) :
    ((M + M / (1 - q)) * q ^ t + M * q ^ t) * Δ ≤ (σ / (1 + σ)) * τ := by
  have h1q : 0 < 1 - q := sub_pos.2 hq1; have h3q : 0 < 3 - 2 * q := by linarith
  have h1σ : 0 < 1 + σ := by positivity
  set R := (σ * τ) / ((1 + σ) * Δ * M) * ((1 - q) / (3 - 2 * q))
  have hrpow_le : q ^ t ≤ R := by
    rw [← Real.rpow_natCast q t]
    exact (Real.logb_le_iff_le_rpow_of_base_lt_one hq0 hq1 (by positivity)).1 ht
  have hid : ((M + M / (1 - q)) * q ^ t + M * q ^ t) * Δ =
      M * ((3 - 2 * q) / (1 - q)) * Δ * q ^ t := by field_simp; ring
  calc ((M + M / (1 - q)) * q ^ t + M * q ^ t) * Δ
      = M * ((3 - 2 * q) / (1 - q)) * Δ * q ^ t := hid
    _ ≤ M * ((3 - 2 * q) / (1 - q)) * Δ * R := by gcongr
    _ = (σ / (1 + σ)) * τ := by dsimp only [R]; field_simp

end ComplexityThresholds

/-! ### Quadratic Witnesses and Sharpness on `ℝ × ℝ` -/

section Witnesses

/-- Closed-form lower-level iterate `w_t(x) = 2 (1 - 2⁻ᵗ) x` for `Φ(w, x) = (1 / 2) w + x`. -/
theorem lowerIter_quad_witness (x : ℝ) (t : ℕ) :
    lowerIter (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) 0 x t =
      2 * (1 - (1 / 2 : ℝ) ^ t) * x := by
  induction t with
  | zero => simp
  | succ i ih => rw [lowerIter_succ, ih, pow_succ]; ring

/-- Closed-form ITD objective `f_t(x) = 2 (1 - 2⁻ᵗ)² x²` for `Φ(w, x) = (1 / 2) w + x` and
`E(w, x) = (1 / 2) w²`. -/
theorem itdObj_quad_witness (x : ℝ) (t : ℕ) :
    itdObj (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2)
        (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) 0 t x =
      2 * (1 - (1 / 2 : ℝ) ^ t) ^ 2 * x ^ 2 := by
  rw [itdObj_def, lowerIter_quad_witness]; ring

private lemma hasFDerivAt_quad_phi (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 + q.2)
      (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).coprod (ContinuousLinearMap.id ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1)
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (hasFDerivAt_fst (𝕜 := ℝ)).const_smul (1 / 2 : ℝ)
  refine (h1.add hasFDerivAt_snd).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dw, dx⟩ ↦ ?_; simp

private lemma hasFDerivAt_quad_E (w x : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) * q.1 ^ 2)
      ((innerSL ℝ w).coprod (innerSL ℝ (0 : ℝ))) (w, x) := by
  have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (w, x))).mul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (w, x)))).const_smul (1 / 2 : ℝ)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by simp [sq])).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dw, dx⟩ ↦ ?_; simp [innerSL_apply_apply]; ring

private lemma smul_id_adjoint (c : ℝ) :
    (c • ContinuousLinearMap.id ℝ ℝ)† = c • ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simpa using ContinuousLinearMap.adjoint_inner_left (c • ContinuousLinearMap.id ℝ ℝ) 1 v

/-- Exact implicit hypergradient `∇ f(x) = 4 x` for `w*(x) = 2 x` via
`hasGradientAt_bilevelObj`. -/
theorem hasGradientAt_exact_quad_witness (x : ℝ) :
    HasGradientAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (2 * y) ^ 2) (4 * x) x := by
  have hfix : ∀ᶠ y in 𝓝 x, (2 : ℝ) * y = (1 / 2 : ℝ) * (2 * y) + y :=
    Eventually.of_forall fun y ↦ by ring
  have hw : HasFDerivAt (fun y : ℝ ↦ (2 : ℝ) * y) ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x := by
    refine ((hasFDerivAt_const (2 : ℝ) x).mul (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_; simp [mul_comm]
  have hA : ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), ContinuousLinearMap.norm_id]; norm_num
  have hA_adj : ‖((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)†‖ < 1 := by
    rwa [LinearIsometryEquiv.norm_map]
  have hgrad := hasGradientAt_bilevelObj hfix hw (hasFDerivAt_quad_phi (2 * x, x)) hA
    (hasFDerivAt_quad_E (2 * x) x)
  have hval : oneSubInv (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)†) hA_adj (2 * x) = 4 * x := by
    set S := oneSubInv (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)†) hA_adj
    have hid := congr_arg (fun T : ℝ →L[ℝ] ℝ ↦ T (2 * x))
      (oneSub_comp_oneSubInv (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)†) hA_adj)
    change S (2 * x) - (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)†) (S (2 * x)) = 2 * x at hid
    rw [smul_id_adjoint, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hid
    change S (2 * x) = 4 * x; linarith
  rwa [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, zero_add, hval] at hgrad

/-- Exact ITD gradient `∇ f_t(x) = 4 (1 - 2⁻ᵗ)² x` via `hasGradientAt_itdObj`. -/
theorem hasGradientAt_itdObj_quad_witness (x : ℝ) (t : ℕ) :
    HasGradientAt (itdObj (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2)
      (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) 0 t)
      (4 * (1 - (1 / 2 : ℝ) ^ t) ^ 2 * x) x := by
  let A : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let B : ℕ → (ℝ →L[ℝ] ℝ) := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hD : ∀ n : ℕ, itdDerivIter A B n =
      (2 * (1 - (1 / 2 : ℝ) ^ n)) • ContinuousLinearMap.id ℝ ℝ := fun n ↦ by
    induction n with
    | zero => simp [itdDerivIter_zero]
    | succ i ih =>
      rw [itdDerivIter_succ, ih]; refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [A, B, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [pow_succ]; ring
  have hΦ : ∀ i < t, HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) ((A i).coprod (B i))
      (lowerIter (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) 0 x i, x) :=
    fun i _ ↦ hasFDerivAt_quad_phi _
  have hgrad := hasGradientAt_itdObj hΦ (hasFDerivAt_quad_E _ x)
  have heq : (0 : ℝ) + ((itdDerivIter A B t)†)
      (lowerIter (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) 0 x t) =
      4 * (1 - (1 / 2 : ℝ) ^ t) ^ 2 * x := by
    rw [hD t, lowerIter_quad_witness, zero_add, smul_id_adjoint]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  rwa [heq] at hgrad

/-- Closed-form AID adjoint iterate `u_{t,k}(x) = 4 (1 - 2⁻ᵗ) (1 - 2⁻ᵏ) x`. -/
theorem aidAdjointIter_quad_witness (x : ℝ) (t k : ℕ) :
    aidAdjointIter ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (lowerIter (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) 0 x t) k =
      4 * (1 - (1 / 2 : ℝ) ^ t) * (1 - (1 / 2 : ℝ) ^ k) * x := by
  rw [lowerIter_quad_witness]
  induction k with
  | zero => simp
  | succ j ih =>
    rw [aidAdjointIter_succ, smul_id_adjoint, ih]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; rw [pow_succ]; ring

/-- Closed-form AID hypergradient `4 (1 - 2⁻ᵗ) (1 - 2⁻ᵏ) x`. -/
theorem aidHypergrad_quad_witness (x : ℝ) (t k : ℕ) :
    aidHypergrad ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
      (lowerIter (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) 0 x t) 0 k =
      4 * (1 - (1 / 2 : ℝ) ^ t) * (1 - (1 / 2 : ℝ) ^ k) * x := by
  rw [aidHypergrad_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
    zero_add, aidAdjointIter_quad_witness]

/-- Exact ITD hypergradient discrepancy `|∇ f_t(x) - ∇ f(x)| = 4 (2 ⋅ 2⁻ᵗ - 4⁻ᵗ) |x|`. -/
theorem quad_witness_itd_error_eq (x : ℝ) (t : ℕ) :
    |4 * (1 - (1 / 2 : ℝ) ^ t) ^ 2 * x - 4 * x| =
      4 * (2 * (1 / 2 : ℝ) ^ t - (1 / 4 : ℝ) ^ t) * |x| := by
  have hpow : ((1 / 2 : ℝ) ^ t) ^ 2 = (1 / 4 : ℝ) ^ t := by
    rw [← pow_mul, mul_comm t 2, pow_mul]; norm_num
  have hdiff : 4 * (1 - (1 / 2 : ℝ) ^ t) ^ 2 * x - 4 * x =
      -(4 * (2 * (1 / 2 : ℝ) ^ t - (1 / 4 : ℝ) ^ t)) * x := by rw [← hpow]; ring
  have hnonneg : 0 ≤ 4 * (2 * (1 / 2 : ℝ) ^ t - (1 / 4 : ℝ) ^ t) := by
    have hp1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hp2 : ((1 / 2 : ℝ) ^ t) ^ 2 ≤ (1 / 2 : ℝ) ^ t := by
      nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t by positivity]
    linarith [hpow, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t by positivity]
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hnonneg]

/-- Nontrivial nonzero ITD and AID hypergradient error at `x = 1`, `t = k = 1`, equal to `3`. -/
theorem quad_witness_error_at_one :
    |4 * (1 - (1 / 2 : ℝ) ^ 1) ^ 2 * (1 : ℝ) - 4 * 1| = 3 ∧
      0 < |4 * (1 - (1 / 2 : ℝ) ^ 1) ^ 2 * (1 : ℝ) - 4 * 1| ∧
      |aidHypergrad ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
        (lowerIter (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) 0 (1 : ℝ) 1) 0 1 - 4 * 1| = 3 ∧
      0 < |aidHypergrad ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
        (lowerIter (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 + p.2) 0 (1 : ℝ) 1) 0 1 - 4 * 1| := by
  rw [aidHypergrad_quad_witness]; norm_num

end Witnesses

end Optimization.Bilevel
