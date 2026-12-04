/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinApprox

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Monoid

/-!
# Exact Quadratic-Form Covariance and Fourth-Moment Bounds

This file develops the higher-moment quadratic-form calculus needed for the `O(n⁻¹)` deterministic
equivalent expansion of anisotropic sample covariance resolvents:

* `ProbabilityTheory.integral_quadForm_sub_trace_mul_of_indepFun`: exact complex covariance
  `𝔼[(Xᵀ B X - tr B)(Xᵀ C X - tr C)] = 2 𝔼[tr(B C)] + ∑_i (𝔼[X_i⁴] - 3) 𝔼[B_{ii} C_{ii}]`
  for independent standardized bounded real `X` and independent symmetric `B` and matrix `C`.
* `ProbabilityTheory.integral_norm_sum_real_mul_const_pow_four_le`: sharp fourth-moment bound for
  linear combinations of independent mean-zero bounded real random variables.
* `ProbabilityTheory.integral_norm_quadForm_sub_trace_pow_four_le`: fourth-moment bound
  `O((K⁴ M₄ p + (M₄ + 1)³ p²) ‖B‖⁴)` for centered quadratic forms via martingale induction on the
  strictly upper-triangular sum (avoiding 4-cycle graph enumeration).
* `ProbabilityTheory.integral_norm_quadForm_sub_trace_pow_four_le_of_indepFun`: Fubini lift to
  independent operator-norm-bounded random complex matrices `M`.
* `ProbabilityTheory.integral_norm_cube_le_sqrt_mul_sqrt`: elementary Cauchy–Schwarz bound
  `𝔼[‖f‖³] ≤ √(𝔼[‖f‖²]) * √(𝔼[‖f‖⁴])`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix ComplexConjugate BigOperators Matrix.Norms.L2Operator

namespace ProbabilityTheory

section MomentUtilities

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma pow_four_eq_abs_pow_four (x : ℝ) : x ^ 4 = |x| ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]

private lemma integrable_pow_of_abs_le [IsProbabilityMeasure P] {f : Ω → ℝ} {C : ℝ} (k : ℕ)
    (hf : AEMeasurable f P) (_hC : 0 ≤ C) (hb : ∀ ω, |f ω| ≤ C) :
    Integrable (fun ω ↦ f ω ^ k) P :=
  Integrable.of_bound (hf.pow_const k).aestronglyMeasurable (C ^ k) (.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb ω) k)

private lemma integrable_norm_pow_of_le [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {f : Ω → E} {C : ℝ} (k : ℕ)
    (hf : AEMeasurable f P) (hb : ∀ ω, ‖f ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖f ω‖ ^ k) P :=
  Integrable.of_bound (hf.norm.pow_const k).aestronglyMeasurable (C ^ k) (.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb ω) k)

/-- Elementary cube-moment bound `∫ ‖f‖³ ≤ √(∫ ‖f‖²) * √(∫ ‖f‖⁴)` for measurable `f`. -/
lemma integral_norm_cube_le_sqrt_mul_sqrt {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} (hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P)
    (hf4 : Integrable (fun ω ↦ ‖f ω‖ ^ 4) P) :
    ∫ ω, ‖f ω‖ ^ 3 ∂P ≤ √(∫ ω, ‖f ω‖ ^ 2 ∂P) * √(∫ ω, ‖f ω‖ ^ 4 ∂P) := by
  have hrew : (fun ω ↦ ‖f ω‖ ^ 3) = fun ω ↦ ‖f ω‖ * ‖f ω‖ ^ 2 := funext fun ω ↦ by ring
  have hrew4 : (fun ω ↦ (‖f ω‖ ^ 2) ^ 2) = fun ω ↦ ‖f ω‖ ^ 4 := funext fun ω ↦ by ring
  have hsqrt : (fun ω ↦ ‖f ω‖) = fun ω ↦ √(‖f ω‖ ^ 2) :=
    funext fun ω ↦ (Real.sqrt_sq (norm_nonneg _)).symm
  have hm1 : MemLp (fun ω ↦ ‖f ω‖) 2 P :=
    (memLp_two_iff_integrable_sq
      (hsqrt ▸ Real.continuous_sqrt.comp_aestronglyMeasurable hf2.aestronglyMeasurable)).2 hf2
  have hm2 : MemLp (fun ω ↦ ‖f ω‖ ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).2 (by rwa [hrew4])
  rw [hrew]
  have hcs := integral_mul_le_sqrt_mul_sqrt hm1 hm2 (fun _ ↦ norm_nonneg _) (fun _ ↦ sq_nonneg _)
  rwa [hrew4] at hcs

private lemma norm_mulVec_single_le {p : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) (j : Fin p) :
    ‖WithLp.toLp 2 (B *ᵥ Pi.single j (1 : ℂ))‖ ≤ ‖B‖ := by
  let ej : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej_norm : ‖ej‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [ej, Pi.single_eq_of_ne hij]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [ej]
  exact (B.l2_opNorm_mulVec ej).trans
    ((mul_le_mul_of_nonneg_left hej_norm (norm_nonneg B)).trans_eq (mul_one _))

/-- Entrywise Frobenius norm squared is bounded by `p * ‖B‖²` for `B : Matrix (Fin p) (Fin p) ℂ`. -/
lemma sum_norm_entry_sq_le_card_mul_l2_opNorm_sq {p : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) :
    ∑ i : Fin p, ∑ j : Fin p, ‖B i j‖ ^ 2 ≤ (p : ℝ) * ‖B‖ ^ 2 := by
  rw [Finset.sum_comm]
  calc ∑ j : Fin p, ∑ i : Fin p, ‖B i j‖ ^ 2
      ≤ ∑ _j : Fin p, ‖B‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hcol : ∑ i : Fin p, ‖B i j‖ ^ 2 =
            ‖WithLp.toLp 2 (B *ᵥ Pi.single j (1 : ℂ))‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec_single]
        rw [hcol]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_single_le B j) 2
    _ = (p : ℝ) * ‖B‖ ^ 2 := by simp

/-- Entrywise norm bound `‖B i j‖ ≤ ‖B‖` for `B : Matrix (Fin p) (Fin p) ℂ`. -/
lemma norm_entry_le_l2_opNorm {p : ℕ} (B : Matrix (Fin p) (Fin p) ℂ) (i j : Fin p) :
    ‖B i j‖ ≤ ‖B‖ := by
  have h1 : ‖B i j‖ ^ 2 ≤ ‖WithLp.toLp 2 (B *ᵥ Pi.single j (1 : ℂ))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine (Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans_eq' ?_
    simp [Matrix.mulVec_single]
  have h2 : ‖B i j‖ ≤ ‖WithLp.toLp 2 (B *ᵥ Pi.single j (1 : ℂ))‖ := by
    nlinarith [norm_nonneg (B i j), norm_nonneg (WithLp.toLp 2 (B *ᵥ Pi.single j (1 : ℂ)))]
  exact h2.trans (norm_mulVec_single_le B j)

end MomentUtilities

/-! ### Exact complex quadratic-form covariance -/

section QuadFormCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integral_real_entry_prod_centered {p : ℕ} {K : ℝ} {X : Fin p → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) (a b c d : Fin p) :
    ∫ ω, (X a ω * X b ω - if a = b then 1 else 0) *
        (X c ω * X d ω - if c = d then 1 else 0) ∂P =
      if a = b ∧ c = d ∧ a = c then (∫ ω, X a ω ^ 4 ∂P) - 1
      else if a ≠ b ∧ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) then 1
      else 0 := by
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hK : 0 ≤ K := (abs_nonneg (X a (Classical.arbitrary Ω))).trans (hX_bdd _ a)
  have hint_sq : ∀ i : Fin p, Integrable (fun ω ↦ X i ω ^ 2) P := fun i ↦
    integrable_pow_of_abs_le 2 (hX_meas i) hK fun ω ↦ hX_bdd ω i
  have hint_four : ∀ i : Fin p, Integrable (fun ω ↦ X i ω ^ 4) P := fun i ↦
    integrable_pow_of_abs_le 4 (hX_meas i) hK fun ω ↦ hX_bdd ω i
  have hfac : ∀ (S : Finset (Fin p)) (t : Fin p), t ∉ S →
      ∀ (g : (S → ℝ) → ℝ), Measurable g →
        ∫ ω, g (fun k : S ↦ X k.1 ω) * X t ω ∂P = 0 := fun S t ht g hg ↦ by
    have hind : IndepFun (fun ω ↦ g (fun k : S ↦ X k.1 ω)) (X t) P := by
      have h1 := hX_indep.indepFun_finset₀ S {t} (Finset.disjoint_singleton_right.mpr ht) hX_meas
      exact h1.comp hg (measurable_pi_apply ⟨t, Finset.mem_singleton_self t⟩)
    rw [hind.integral_fun_mul_eq_mul_integral
      (hg.aestronglyMeasurable.comp_aemeasurable (aemeasurable_pi_iff.2 fun k ↦ hX_meas k.1))
      (hX_meas t).aestronglyMeasurable, hX_mean t, mul_zero]
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte, and_self]
        have hrew : (fun ω ↦ (X a ω * X a ω - 1) * (X a ω * X a ω - 1)) =
            fun ω ↦ (X a ω ^ 4 - 2 * X a ω ^ 2) + 1 := funext fun ω ↦ by ring
        have hsub : Integrable (fun ω ↦ X a ω ^ 4 - 2 * X a ω ^ 2) P :=
          (hint_four a).sub ((hint_sq a).const_mul 2)
        rw [hrew, integral_add hsub (integrable_const 1),
          integral_sub (hint_four a) ((hint_sq a).const_mul 2), integral_const_mul, hX_var a,
          integral_const, probReal_univ, one_smul]
        ring
      · simp only [↓reduceIte, hac, and_false, ne_eq, not_true_eq_false, false_and]
        have hind : IndepFun (fun ω ↦ X a ω * X a ω - 1) (fun ω ↦ X c ω * X c ω - 1) P :=
          (hX_indep.indepFun hac).comp
            ((measurable_id.mul measurable_id).sub measurable_const)
            ((measurable_id.mul measurable_id).sub measurable_const)
        rw [hind.integral_fun_mul_eq_mul_integral
          (((hX_meas a).mul (hX_meas a)).sub_const 1).aestronglyMeasurable
          (((hX_meas c).mul (hX_meas c)).sub_const 1).aestronglyMeasurable]
        have h0 : ∫ ω, (X a ω * X a ω - 1) ∂P = 0 := by
          have hsq : (fun ω ↦ X a ω * X a ω) = fun ω ↦ X a ω ^ 2 := funext fun ω ↦ (sq _).symm
          rw [integral_sub (by simpa only [hsq] using hint_sq a) (integrable_const 1),
            hsq, hX_var a, integral_const, probReal_univ, one_smul, sub_self]
        rw [h0, zero_mul]
    · simp only [↓reduceIte, hcd, ne_eq, not_true_eq_false, false_and, and_false, sub_zero]
      by_cases hca : c = a
      · subst hca
        refine (integral_congr_ae (.of_forall fun ω ↦ by ring)).trans
          (hfac {c} d (by simp [Ne.symm hcd])
            (fun u ↦ (u ⟨c, by simp⟩ * u ⟨c, by simp⟩ - 1) * u ⟨c, by simp⟩) (by fun_prop))
      · refine (integral_congr_ae (.of_forall fun ω ↦ by ring)).trans
          (hfac {a, d} c (by simp [hca, hcd])
            (fun u ↦ (u ⟨a, by simp⟩ * u ⟨a, by simp⟩ - 1) * u ⟨d, by simp⟩) (by fun_prop))
  · by_cases hcd : c = d
    · subst hcd
      have hne_pair : ¬((c = a ∧ c = b) ∨ (c = b ∧ c = a)) := fun h ↦
        h.elim (fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)) (fun ⟨h1, h2⟩ ↦ hab (h2.symm.trans h1))
      simp only [hab, ↓reduceIte, false_and, ne_eq, not_false_eq_true, hne_pair, and_false,
        sub_zero]
      by_cases hac : a = c
      · subst hac
        refine (integral_congr_ae (.of_forall fun ω ↦ by ring)).trans
          (hfac {a} b (by simp [Ne.symm hab])
            (fun u ↦ u ⟨a, by simp⟩ * (u ⟨a, by simp⟩ * u ⟨a, by simp⟩ - 1)) (by fun_prop))
      · refine (integral_congr_ae (.of_forall fun ω ↦ by ring)).trans
          (hfac {b, c} a (by simp [hab, hac])
            (fun u ↦ u ⟨b, by simp⟩ * (u ⟨c, by simp⟩ * u ⟨c, by simp⟩ - 1)) (by fun_prop))
    · simp only [hab, hcd, ↓reduceIte, sub_zero, false_and, ne_eq, not_false_eq_true, true_and]
      by_cases hmatch : (c = a ∧ d = b) ∨ (c = b ∧ d = a)
      · simp only [hmatch, ↓reduceIte]
        have hrew : (fun ω ↦ X a ω * X b ω * (X c ω * X d ω)) =
            fun ω ↦ X a ω ^ 2 * X b ω ^ 2 := funext fun ω ↦ by
          rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
        rw [hrew]
        have hind : IndepFun (fun ω ↦ X a ω ^ 2) (fun ω ↦ X b ω ^ 2) P :=
          (hX_indep.indepFun hab).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        rw [hind.integral_fun_mul_eq_mul_integral
          ((hX_meas a).pow_const 2).aestronglyMeasurable
          ((hX_meas b).pow_const 2).aestronglyMeasurable, hX_var a, hX_var b, mul_one]
      · simp only [hmatch, ↓reduceIte]
        have hmiss : c ∉ ({a, b} : Finset (Fin p)) ∨ d ∉ ({a, b} : Finset (Fin p)) := by
          by_contra hall; push Not at hall
          simp only [Finset.mem_insert, Finset.mem_singleton] at hall
          rcases hall.1 with rfl | rfl <;> rcases hall.2 with rfl | rfl
          · exact hcd rfl
          · exact hmatch (Or.inl ⟨rfl, rfl⟩)
          · exact hmatch (Or.inr ⟨rfl, rfl⟩)
          · exact hcd rfl
        rcases hmiss with hc_not | hd_not
        · refine (integral_congr_ae (.of_forall fun ω ↦ by ring)).trans
            (hfac {a, b, d} c (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not ⊢
              exact ⟨hc_not.1, hc_not.2, hcd⟩)
              (fun u ↦ u ⟨a, by simp⟩ * u ⟨b, by simp⟩ * u ⟨d, by simp⟩) (by fun_prop))
        · refine (integral_congr_ae (.of_forall fun ω ↦ by ring)).trans
            (hfac {a, b, c} d (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not ⊢
              exact ⟨hd_not.1, hd_not.2, Ne.symm hcd⟩)
              (fun u ↦ u ⟨a, by simp⟩ * u ⟨b, by simp⟩ * u ⟨c, by simp⟩) (by fun_prop))

/-- **Exact complex quadratic-form covariance** for an independent bounded standardized real vector
`X` and an independent bounded random pair `(B, C)` with `Bᵀ = B`:
`𝔼[(Xᵀ B X - tr B)(Xᵀ C X - tr C)] = 2 𝔼[tr(B C)] + ∑_i (𝔼[X_i⁴] - 3) 𝔼[B_{ii} C_{ii}]`. -/
theorem integral_quadForm_sub_trace_mul_of_indepFun
    {p : ℕ} {K C_B C_C : ℝ} {X : Fin p → Ω → ℝ}
    {B C : Ω → Matrix (Fin p) (Fin p) ℂ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (hB_meas : AEMeasurable B P) (hC_meas : AEMeasurable C P)
    (hindep : IndepFun (fun ω ↦ (B ω, C ω)) (fun ω i ↦ X i ω) P)
    (hB_sym : ∀ ω, (B ω)ᵀ = B ω)
    (hB_bdd : ∀ ω i k, ‖B ω i k‖ ≤ C_B) (hC_bdd : ∀ ω i k, ‖C ω i k‖ ≤ C_C) :
    ∫ ω, ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ (B ω *ᵥ fun i ↦ (X i ω : ℂ)) - (B ω).trace) *
        ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ (C ω *ᵥ fun i ↦ (X i ω : ℂ)) - (C ω).trace) ∂P =
      2 * (∫ ω, (B ω * C ω).trace ∂P) +
        ∑ i : Fin p, (((∫ ω, X i ω ^ 4 ∂P) - 3 : ℝ) : ℂ) * ∫ ω, B ω i i * C ω i i ∂P := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct, Matrix.trace]
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hK : 0 ≤ K := (abs_nonneg (X h0 (Classical.arbitrary Ω))).trans (hX_bdd _ h0)
  have hCB : 0 ≤ C_B := (norm_nonneg (B (Classical.arbitrary Ω) h0 h0)).trans (hB_bdd _ h0 h0)
  have hCC : 0 ≤ C_C := (norm_nonneg (C (Classical.arbitrary Ω) h0 h0)).trans (hC_bdd _ h0 h0)
  let Y : Fin p → Fin p → Ω → ℝ := fun a b ω ↦ X a ω * X b ω - if a = b then 1 else 0
  have hY_bdd : ∀ a b ω, |Y a b ω| ≤ K * K + 1 := fun a b ω ↦ by
    dsimp only [Y]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul (hX_bdd ω a) (hX_bdd ω b) (abs_nonneg _) hK
    · split_ifs <;> norm_num
  have hY_meas : ∀ a b, AEMeasurable (Y a b) P := fun a b ↦
    ((hX_meas a).mul (hX_meas b)).sub measurable_const.aemeasurable
  have hBC_int : ∀ a b c d : Fin p, Integrable (fun ω ↦ B ω a b * C ω c d) P := fun a b c d ↦
    Integrable.of_bound
      ((((Matrix.measurable_apply (i := a) (j := b)).comp_aemeasurable hB_meas).mul
        ((Matrix.measurable_apply (i := c) (j := d)).comp_aemeasurable
          hC_meas)).aestronglyMeasurable)
      (C_B * C_C) (.of_forall fun ω ↦ by
        rw [norm_mul]; exact mul_le_mul (hB_bdd ω a b) (hC_bdd ω c d) (norm_nonneg _) hCB)
  have hterm_int : ∀ a b c d : Fin p,
      Integrable (fun ω ↦ (B ω a b * C ω c d) * ((Y a b ω * Y c d ω : ℝ) : ℂ)) P :=
    fun a b c d ↦ by
      have hm := (((Matrix.measurable_apply (i := a) (j := b)).comp_aemeasurable hB_meas).mul
        ((Matrix.measurable_apply (i := c) (j := d)).comp_aemeasurable hC_meas)).mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable ((hY_meas a b).mul (hY_meas c d)))
      refine Integrable.of_bound hm.aestronglyMeasurable
        (C_B * C_C * ((K * K + 1) * (K * K + 1))) (.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul
        (mul_le_mul (hB_bdd ω a b) (hC_bdd ω c d) (norm_nonneg _) hCB)
        (mul_le_mul (hY_bdd a b ω) (hY_bdd c d ω) (abs_nonneg _) (by positivity))
        (by positivity) (by positivity)
  have hexp_Q : ∀ (M : Matrix (Fin p) (Fin p) ℂ) (ω : Ω),
      (fun i ↦ (X i ω : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (X i ω : ℂ)) - M.trace =
        ∑ a : Fin p, ∑ b : Fin p, M a b * (Y a b ω : ℂ) := fun M ω ↦ by
    have htr : M.trace = ∑ a : Fin p, ∑ b : Fin p, M a b * (if a = b then (1 : ℂ) else 0) := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [Matrix.diag_apply]
    have hq : (fun i ↦ (X i ω : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (X i ω : ℂ)) =
        ∑ a : Fin p, ∑ b : Fin p, M a b * ((X a ω * X b ω : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hq, htr, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [Y]
    rw [Complex.ofReal_sub, mul_sub]
    split_ifs <;> simp
  have hprod_eq : ∀ ω, ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ (B ω *ᵥ fun i ↦ (X i ω : ℂ)) - (B ω).trace) *
      ((fun i ↦ (X i ω : ℂ)) ⬝ᵥ (C ω *ᵥ fun i ↦ (X i ω : ℂ)) - (C ω).trace) =
      ∑ a : Fin p, ∑ b : Fin p, ∑ c : Fin p, ∑ d : Fin p,
        (B ω a b * C ω c d) * ((Y a b ω * Y c d ω : ℝ) : ℂ) := fun ω ↦ by
    rw [hexp_Q (B ω) ω, hexp_Q (C ω) ω, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Complex.ofReal_mul]; ring
  simp_rw [hprod_eq]
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hterm_int a b c d]
  simp_rw [integral_finsetSum _ fun b _ ↦
      integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hterm_int _ b c d,
    integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun d _ ↦ hterm_int _ _ c d,
    integral_finsetSum _ fun d _ ↦ hterm_int _ _ _ d]
  have hterm_val : ∀ a b c d : Fin p,
      ∫ ω, (B ω a b * C ω c d) * ((Y a b ω * Y c d ω : ℝ) : ℂ) ∂P =
        (∫ ω, B ω a b * C ω c d ∂P) *
          ((if a = b ∧ c = d ∧ a = c then (∫ ω, X a ω ^ 4 ∂P) - 1
            else if a ≠ b ∧ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) then 1
            else 0 : ℝ) : ℂ) := fun a b c d ↦ by
    have hmeas1 : Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × Matrix (Fin p) (Fin p) ℂ ↦
        q.1 a b * q.2 c d) :=
      ((Matrix.measurable_apply (i := a) (j := b)).comp measurable_fst).mul
        ((Matrix.measurable_apply (i := c) (j := d)).comp measurable_snd)
    have hmeas2 : Measurable (fun u : Fin p → ℝ ↦
        (((u a * u b - if a = b then 1 else 0) *
          (u c * u d - if c = d then 1 else 0) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp <|
        (((measurable_pi_apply a).mul (measurable_pi_apply b)).sub measurable_const).mul
          (((measurable_pi_apply c).mul (measurable_pi_apply d)).sub measurable_const)
    have hind : IndepFun (fun ω ↦ B ω a b * C ω c d)
        (fun ω ↦ ((Y a b ω * Y c d ω : ℝ) : ℂ)) P := hindep.comp hmeas1 hmeas2
    rw [hind.integral_fun_mul_eq_mul_integral
      (hmeas1.comp_aemeasurable (hB_meas.prodMk hC_meas)).aestronglyMeasurable
      (Complex.continuous_ofReal.measurable.comp_aemeasurable
        ((hY_meas a b).mul (hY_meas c d))).aestronglyMeasurable,
      integral_complex_ofReal]
    congr 2
    exact integral_real_entry_prod_centered hX_indep hX_meas hX_bdd hX_mean hX_var a b c d
  simp_rw [hterm_val]
  have hinner_ab : ∀ a b : Fin p,
      ∑ c : Fin p, ∑ d : Fin p, (∫ ω, B ω a b * C ω c d ∂P) *
        ((if a = b ∧ c = d ∧ a = c then (∫ ω, X a ω ^ 4 ∂P) - 1
          else if a ≠ b ∧ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) then 1
          else 0 : ℝ) : ℂ) =
      if a = b then
        (∫ ω, B ω a a * C ω a a ∂P) * (((∫ ω, X a ω ^ 4 ∂P) - 1 : ℝ) : ℂ)
      else
        (∫ ω, B ω a b * C ω a b ∂P) + (∫ ω, B ω a b * C ω b a ∂P) := fun a b ↦ by
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro d _ hda; simp [Ne.symm hda]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro c _ hca
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        simp [Ne.symm hca]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · have hpair : ∀ c : Fin p,
          ∑ d : Fin p, (∫ ω, B ω a b * C ω c d ∂P) *
            ((if a = b ∧ c = d ∧ a = c then (∫ ω, X a ω ^ 4 ∂P) - 1
              else if a ≠ b ∧ ((c = a ∧ d = b) ∨ (c = b ∧ d = a)) then 1
              else 0 : ℝ) : ℂ) =
          if c = a then ∫ ω, B ω a b * C ω a b ∂P
          else if c = b then ∫ ω, B ω a b * C ω b a ∂P
          else 0 := fun c ↦ by
        by_cases hca : c = a
        · subst hca
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single b]
          · simp [hab]
          · intro d _ hdb; simp [hab, hdb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · by_cases hcb : c = b
          · subst hcb
            simp only [hca, ↓reduceIte]
            rw [Finset.sum_eq_single a]
            · simp [hab]
            · intro d _ hda; simp [hab, hda]
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · simp only [hca, hcb, ↓reduceIte]
            exact Finset.sum_eq_zero fun d _ ↦ by simp [hab]
      rw [Finset.sum_congr rfl fun c _ ↦ hpair c]
      simp only [hab, ↓reduceIte]
      rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hab]; simp [Ne.symm hab]
      · intro c _ hc
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        simp [hc.1, hc.2]
  simp_rw [hinner_ab]
  have htr_BC : ∫ ω, (B ω * C ω).trace ∂P =
      ∑ a : Fin p, ∑ b : Fin p, ∫ ω, B ω a b * C ω b a ∂P := by
    have htr_eq : ∀ ω, (B ω * C ω).trace = ∑ a : Fin p, ∑ b : Fin p, B ω a b * C ω b a :=
      fun ω ↦ by simp [Matrix.trace, Matrix.mul_apply]
    simp_rw [htr_eq]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hBC_int a b b a]
    exact Finset.sum_congr rfl fun a _ ↦ integral_finsetSum _ fun b _ ↦ hBC_int a b b a
  have hsym_sum : ∑ a : Fin p, ∑ b : Fin p,
        (if a = b then (0 : ℂ) else ∫ ω, B ω a b * C ω a b ∂P) =
      ∑ a : Fin p, ∑ b : Fin p,
        (if a = b then (0 : ℂ) else ∫ ω, B ω a b * C ω b a ∂P) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, Ne.symm hab, ↓reduceIte]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have hs : B ω b a = B ω a b := by
        have := congrArg (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M a b) (hB_sym ω)
        simpa [Matrix.transpose_apply] using this
      dsimp only
      rw [hs]
  have hsplit_lhs :
      ∑ a : Fin p, ∑ b : Fin p,
        (if a = b then (∫ ω, B ω a a * C ω a a ∂P) * (((∫ ω, X a ω ^ 4 ∂P) - 1 : ℝ) : ℂ)
         else (∫ ω, B ω a b * C ω a b ∂P) + (∫ ω, B ω a b * C ω b a ∂P)) =
      (∑ a : Fin p, (∫ ω, B ω a a * C ω a a ∂P) * (((∫ ω, X a ω ^ 4 ∂P) - 1 : ℝ) : ℂ)) +
      (∑ a : Fin p, ∑ b : Fin p, if a = b then (0 : ℂ) else ∫ ω, B ω a b * C ω a b ∂P) +
      (∑ a : Fin p, ∑ b : Fin p, if a = b then (0 : ℂ) else ∫ ω, B ω a b * C ω b a ∂P) := by
    have hdiag_sum : ∀ a : Fin p,
        (∫ ω, B ω a a * C ω a a ∂P) * (((∫ ω, X a ω ^ 4 ∂P) - 1 : ℝ) : ℂ) =
        ∑ b : Fin p, if a = b then
          (∫ ω, B ω a a * C ω a a ∂P) * (((∫ ω, X a ω ^ 4 ∂P) - 1 : ℝ) : ℂ)
        else 0 := fun a ↦ by simp
    symm
    calc _ = (∑ a : Fin p, ∑ b : Fin p, if a = b then
              (∫ ω, B ω a a * C ω a a ∂P) * (((∫ ω, X a ω ^ 4 ∂P) - 1 : ℝ) : ℂ) else 0) +
            (∑ a : Fin p, ∑ b : Fin p, if a = b then (0 : ℂ) else ∫ ω, B ω a b * C ω a b ∂P) +
            (∑ a : Fin p, ∑ b : Fin p, if a = b then (0 : ℂ) else ∫ ω, B ω a b * C ω b a ∂P) := by
            congr 2; exact Finset.sum_congr rfl fun a _ ↦ hdiag_sum a
      _ = ∑ a : Fin p, ∑ b : Fin p,
            ((if a = b then (∫ ω, B ω a a * C ω a a ∂P) * (((∫ ω, X a ω ^ 4 ∂P) - 1 : ℝ) : ℂ)
              else 0) +
             (if a = b then (0 : ℂ) else ∫ ω, B ω a b * C ω a b ∂P) +
             (if a = b then (0 : ℂ) else ∫ ω, B ω a b * C ω b a ∂P)) := by
            simp only [← Finset.sum_add_distrib]
      _ = _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
            split_ifs <;> ring
  rw [hsplit_lhs, hsym_sum, htr_BC]
  have hoff_eq :
      ∑ a : Fin p, ∑ b : Fin p, (if a = b then (0 : ℂ) else ∫ ω, B ω a b * C ω b a ∂P) =
      (∑ a : Fin p, ∑ b : Fin p, ∫ ω, B ω a b * C ω b a ∂P) -
        ∑ a : Fin p, ∫ ω, B ω a a * C ω a a ∂P := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show ∫ ω, B ω a a * C ω a a ∂P =
        ∑ b : Fin p, if a = b then ∫ ω, B ω a a * C ω a a ∂P else 0 by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [hoff_eq]
  have hdiag_rew :
      (∑ a : Fin p, (∫ ω, B ω a a * C ω a a ∂P) * (((∫ ω, X a ω ^ 4 ∂P) - 1 : ℝ) : ℂ)) -
        2 * (∑ a : Fin p, ∫ ω, B ω a a * C ω a a ∂P) =
      ∑ a : Fin p, (((∫ ω, X a ω ^ 4 ∂P) - 3 : ℝ) : ℂ) * ∫ ω, B ω a a * C ω a a ∂P := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast; ring
  linear_combination hdiag_rew

end QuadFormCovariance

/-! ### Fourth-moment bounds for linear forms and centered quadratic forms -/

section FourthMomentBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Algebraic expansion of `‖u + x * v‖⁴` for real `x` and complex `u, v`. -/
private lemma norm_add_real_mul_pow_four (u v : ℂ) (x : ℝ) :
    ‖u + (x : ℂ) * v‖ ^ 4 =
      ‖u‖ ^ 4 + 4 * x * (‖u‖ ^ 2 * (star u * v).re) +
        x ^ 2 * (2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 + 4 * (star u * v).re ^ 2) +
        4 * x ^ 3 * (‖v‖ ^ 2 * (star u * v).re) + x ^ 4 * ‖v‖ ^ 4 := by
  have hsq : ‖u + (x : ℂ) * v‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * x * (star u * v).re + x ^ 2 * ‖v‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  calc ‖u + (x : ℂ) * v‖ ^ 4
      = (‖u + (x : ℂ) * v‖ ^ 2) ^ 2 := by ring
    _ = (‖u‖ ^ 2 + 2 * x * (star u * v).re + x ^ 2 * ‖v‖ ^ 2) ^ 2 := by rw [hsq]
    _ = _ := by ring

/-- **Sharp fourth-moment bound for independent mean-zero linear combinations**:
for independent bounded mean-zero real `y i` with `𝔼[y_i²] ≤ v_i` and `𝔼[y_i⁴] ≤ w_i`,
`𝔼[‖∑_i y_i c_i‖⁴] ≤ ∑_i w_i ‖c_i‖⁴ + 3 (∑_i v_i ‖c_i‖²)²`. -/
theorem integral_norm_sum_real_mul_const_pow_four_le
    {p : ℕ} {K : ℝ} {y : Fin p → Ω → ℝ} {v w : Fin p → ℝ}
    (hy_indep : iIndepFun y P) (hy_meas : ∀ i, AEMeasurable (y i) P)
    (hy_bdd : ∀ ω i, |y i ω| ≤ K) (hy_mean : ∀ i, ∫ ω, y i ω ∂P = 0)
    (hy_var : ∀ i, ∫ ω, y i ω ^ 2 ∂P ≤ v i) (hv : ∀ i, 0 ≤ v i)
    (hy_m4 : ∀ i, ∫ ω, y i ω ^ 4 ∂P ≤ w i) (hw : ∀ i, 0 ≤ w i)
    (c : Fin p → ℂ) :
    ∫ ω, ‖∑ i : Fin p, (y i ω : ℂ) * c i‖ ^ 4 ∂P ≤
      (∑ i : Fin p, w i * ‖c i‖ ^ 4) + 3 * (∑ i : Fin p, v i * ‖c i‖ ^ 2) ^ 2 := by
  by_cases hp : p = 0
  · subst hp; simp
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have hK : 0 ≤ K :=
    (abs_nonneg (y ⟨0, Nat.pos_of_ne_zero hp⟩ (Classical.arbitrary Ω))).trans (hy_bdd _ _)
  have hsub : ∀ s : Finset (Fin p),
      ∫ ω, ‖∑ i ∈ s, (y i ω : ℂ) * c i‖ ^ 4 ∂P ≤
        (∑ i ∈ s, w i * ‖c i‖ ^ 4) + 3 * (∑ i ∈ s, v i * ‖c i‖ ^ 2) ^ 2 ∧
      ∫ ω, ‖∑ i ∈ s, (y i ω : ℂ) * c i‖ ^ 2 ∂P ≤ ∑ i ∈ s, v i * ‖c i‖ ^ 2 ∧
      ∫ ω, (∑ i ∈ s, (y i ω : ℂ) * c i) ∂P = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert m s hm ih =>
      obtain ⟨ih4, ih2, ih0⟩ := ih
      let S : Ω → ℂ := fun ω ↦ ∑ i ∈ s, (y i ω : ℂ) * c i
      have hS_meas : AEMeasurable S P :=
        Finset.aemeasurable_fun_sum s fun i _ ↦
          (Complex.continuous_ofReal.measurable.comp_aemeasurable (hy_meas i)).mul_const (c i)
      let C_S : ℝ := ∑ i ∈ s, K * ‖c i‖
      have hCS : 0 ≤ C_S := Finset.sum_nonneg fun i _ ↦ by positivity
      have hS_bdd : ∀ ω, ‖S ω‖ ≤ C_S := fun ω ↦
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hy_bdd ω i) (norm_nonneg _)
      have hind_Sm : IndepFun S (y m) P := by
        have h1 := hy_indep.indepFun_finset₀ s {m} (Finset.disjoint_singleton_right.mpr hm) hy_meas
        let g : (s → ℝ) → ℂ := fun u ↦ ∑ i : s, (u i : ℂ) * c i.1
        have hg : Measurable g :=
          Finset.measurable_fun_sum Finset.univ fun i _ ↦
            (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)).mul_const (c i.1)
        have hrew : S = fun ω ↦ g (fun i : s ↦ y i.1 ω) := funext fun ω ↦ by
          dsimp only [S, g]; exact (Finset.sum_attach s fun i ↦ (y i ω : ℂ) * c i).symm
        rw [hrew]
        exact h1.comp hg (measurable_pi_apply ⟨m, Finset.mem_singleton_self m⟩)
      have hS_int : Integrable S P :=
        Integrable.of_bound hS_meas.aestronglyMeasurable C_S (.of_forall hS_bdd)
      have hSm_int : Integrable (fun ω ↦ (y m ω : ℂ) * c m) P :=
        Integrable.of_bound
          ((Complex.continuous_ofReal.measurable.comp_aemeasurable (hy_meas m)).mul_const
            (c m)).aestronglyMeasurable (K * ‖c m‖) (.of_forall fun ω ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hy_bdd ω m) (norm_nonneg _))
      have hmean_ins : ∫ ω, (∑ i ∈ insert m s, (y i ω : ℂ) * c i) ∂P = 0 := by
        simp_rw [Finset.sum_insert hm]
        rw [integral_add hSm_int hS_int, ih0, add_zero, integral_mul_const,
          integral_complex_ofReal, hy_mean m, Complex.ofReal_zero, zero_mul]
      have hre_le : ∀ ω, |(star (S ω) * c m).re| ≤ ‖S ω‖ * ‖c m‖ := fun ω ↦
        (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
      have hS2_int : Integrable (fun ω ↦ ‖S ω‖ ^ 2) P := integrable_norm_pow_of_le 2 hS_meas hS_bdd
      have hS4_int : Integrable (fun ω ↦ ‖S ω‖ ^ 4) P := integrable_norm_pow_of_le 4 hS_meas hS_bdd
      have hre_meas : AEMeasurable (fun ω ↦ (star (S ω) * c m).re) P :=
        Complex.continuous_re.measurable.comp_aemeasurable
          ((continuous_star.measurable.comp_aemeasurable hS_meas).mul_const (c m))
      have hre_zero : ∫ ω, (star (S ω) * c m).re ∂P = 0 := by
        have hst : Integrable (fun ω ↦ star (S ω) * c m) P :=
          (Complex.conjCLE.toContinuousLinearMap.integrable_comp hS_int).mul_const (c m)
        have hconj_int : ∫ ω, star (S ω) ∂P = 0 := by
          rw [show (fun ω ↦ star (S ω)) = fun ω ↦ Complex.conjCLE.toContinuousLinearMap (S ω) from
            rfl, Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hS_int, ih0, map_zero]
        rw [show (fun ω ↦ (star (S ω) * c m).re) = fun ω ↦ Complex.reCLM (star (S ω) * c m) from
          rfl, Complex.reCLM.integral_comp_comm hst, integral_mul_const, hconj_int, zero_mul,
          map_zero]
      have h2_ins : ∫ ω, ‖∑ i ∈ insert m s, (y i ω : ℂ) * c i‖ ^ 2 ∂P ≤
          ∑ i ∈ insert m s, v i * ‖c i‖ ^ 2 := by
        have hsq_eq : ∀ ω, ‖∑ i ∈ insert m s, (y i ω : ℂ) * c i‖ ^ 2 =
            ‖S ω‖ ^ 2 + 2 * (y m ω * (star (S ω) * c m).re) +
              y m ω ^ 2 * ‖c m‖ ^ 2 := fun ω ↦ by
          rw [Finset.sum_insert hm, add_comm, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def,
            Complex.conj_re, Complex.conj_im]
          ring
        simp_rw [hsq_eq]
        have hm1 : Integrable (fun ω ↦ y m ω * (star (S ω) * c m).re) P :=
          Integrable.of_bound ((hy_meas m).mul hre_meas).aestronglyMeasurable
            (K * (C_S * ‖c m‖)) (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul (hy_bdd ω m)
                ((hre_le ω).trans (mul_le_mul_of_nonneg_right (hS_bdd ω) (norm_nonneg _)))
                (abs_nonneg _) hK)
        have hm2 : Integrable (fun ω ↦ y m ω ^ 2 * ‖c m‖ ^ 2) P :=
          (integrable_pow_of_abs_le 2 (hy_meas m) hK fun ω ↦ hy_bdd ω m).mul_const _
        have hsum1 : Integrable (fun ω ↦ ‖S ω‖ ^ 2 + 2 * (y m ω * (star (S ω) * c m).re)) P :=
          hS2_int.add (hm1.const_mul 2)
        rw [integral_add hsum1 hm2, integral_add hS2_int (hm1.const_mul 2),
          integral_const_mul, integral_mul_const]
        have hind_re : IndepFun (y m) (fun ω ↦ (star (S ω) * c m).re) P :=
          hind_Sm.symm.comp measurable_id
            (Complex.continuous_re.measurable.comp (continuous_star.measurable.mul_const (c m)))
        rw [hind_re.integral_fun_mul_eq_mul_integral (hy_meas m).aestronglyMeasurable
          hre_meas.aestronglyMeasurable, hy_mean m, zero_mul, mul_zero, add_zero,
          Finset.sum_insert hm]
        linarith [mul_le_mul_of_nonneg_right (hy_var m) (sq_nonneg ‖c m‖)]
      have h4_ins : ∫ ω, ‖∑ i ∈ insert m s, (y i ω : ℂ) * c i‖ ^ 4 ∂P ≤
          (∑ i ∈ insert m s, w i * ‖c i‖ ^ 4) + 3 * (∑ i ∈ insert m s, v i * ‖c i‖ ^ 2) ^ 2 := by
        have hpt4 : ∀ ω, ‖∑ i ∈ insert m s, (y i ω : ℂ) * c i‖ ^ 4 =
            (((‖S ω‖ ^ 4 + 4 * (y m ω * (‖S ω‖ ^ 2 * (star (S ω) * c m).re))) +
              y m ω ^ 2 * (2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2)) +
              4 * (y m ω ^ 3 * (‖c m‖ ^ 2 * (star (S ω) * c m).re))) +
              y m ω ^ 4 * ‖c m‖ ^ 4 := fun ω ↦ by
          rw [Finset.sum_insert hm, add_comm, norm_add_real_mul_pow_four (S ω) (c m) (y m ω)]
          ring
        simp_rw [hpt4]
        have ht1 : Integrable (fun ω ↦ y m ω * (‖S ω‖ ^ 2 * (star (S ω) * c m).re)) P :=
          Integrable.of_bound
            ((hy_meas m).mul (((hS_meas.norm).pow_const 2).mul hre_meas)).aestronglyMeasurable
            (K * (C_S ^ 2 * (C_S * ‖c m‖))) (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖S ω‖)]
              exact mul_le_mul (hy_bdd ω m)
                (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hS_bdd ω) 2)
                  ((hre_le ω).trans (mul_le_mul_of_nonneg_right (hS_bdd ω) (norm_nonneg _)))
                  (abs_nonneg _) (sq_nonneg _))
                (by positivity) hK)
        have hmid_meas : AEMeasurable
            (fun ω ↦ 2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2) P :=
          ((((hS_meas.norm).pow_const 2).const_mul 2).mul_const _).add
            ((hre_meas.pow_const 2).const_mul 4)
        have hmid_le : ∀ ω, 0 ≤ 2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2 ∧
            2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2 ≤
              6 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 := fun ω ↦ by
          have hr2 : (star (S ω) * c m).re ^ 2 ≤ ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hre_le ω) 2
            rw [sq_abs, mul_pow] at this; exact this
          exact ⟨by positivity, by linarith⟩
        have ht2 : Integrable (fun ω ↦ y m ω ^ 2 *
            (2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2)) P :=
          Integrable.of_bound (((hy_meas m).pow_const 2).mul hmid_meas).aestronglyMeasurable
            (K ^ 2 * (6 * C_S ^ 2 * ‖c m‖ ^ 2)) (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hmid_le ω).1), ← sq_abs (y m ω)]
              refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hy_bdd ω m) 2)
                ((hmid_le ω).2.trans ?_) (hmid_le ω).1 (sq_nonneg _)
              have := pow_le_pow_left₀ (norm_nonneg _) (hS_bdd ω) 2
              nlinarith [sq_nonneg ‖c m‖])
        have ht3 : Integrable (fun ω ↦ y m ω ^ 3 * (‖c m‖ ^ 2 * (star (S ω) * c m).re)) P :=
          Integrable.of_bound
            (((hy_meas m).pow_const 3).mul (hre_meas.const_mul _)).aestronglyMeasurable
            (K ^ 3 * (‖c m‖ ^ 2 * (C_S * ‖c m‖))) (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖c m‖), abs_pow]
              exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hy_bdd ω m) 3)
                (mul_le_mul_of_nonneg_left
                  ((hre_le ω).trans (mul_le_mul_of_nonneg_right (hS_bdd ω) (norm_nonneg _)))
                  (sq_nonneg _)) (by positivity) (by positivity))
        have ht4 : Integrable (fun ω ↦ y m ω ^ 4 * ‖c m‖ ^ 4) P :=
          (integrable_pow_of_abs_le 4 (hy_meas m) hK fun ω ↦ hy_bdd ω m).mul_const _
        have hs1 : Integrable (fun ω ↦ ‖S ω‖ ^ 4 +
            4 * (y m ω * (‖S ω‖ ^ 2 * (star (S ω) * c m).re))) P := hS4_int.add (ht1.const_mul 4)
        have hs2 : Integrable (fun ω ↦ (‖S ω‖ ^ 4 +
            4 * (y m ω * (‖S ω‖ ^ 2 * (star (S ω) * c m).re))) +
            y m ω ^ 2 * (2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2)) P :=
          hs1.add ht2
        have hs3 : Integrable (fun ω ↦ ((‖S ω‖ ^ 4 +
            4 * (y m ω * (‖S ω‖ ^ 2 * (star (S ω) * c m).re))) +
            y m ω ^ 2 * (2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2)) +
            4 * (y m ω ^ 3 * (‖c m‖ ^ 2 * (star (S ω) * c m).re))) P :=
          hs2.add (ht3.const_mul 4)
        rw [integral_add hs3 ht4, integral_add hs2 (ht3.const_mul 4), integral_add hs1 ht2,
          integral_add hS4_int (ht1.const_mul 4),
          integral_const_mul, integral_const_mul, integral_mul_const]
        have hind1 : IndepFun (y m) (fun ω ↦ ‖S ω‖ ^ 2 * (star (S ω) * c m).re) P :=
          hind_Sm.symm.comp measurable_id
            ((continuous_norm.measurable.pow_const 2).mul
              (Complex.continuous_re.measurable.comp
                (continuous_star.measurable.mul_const (c m))))
        have hI1 : ∫ ω, y m ω * (‖S ω‖ ^ 2 * (star (S ω) * c m).re) ∂P = 0 := by
          rw [hind1.integral_fun_mul_eq_mul_integral (hy_meas m).aestronglyMeasurable
            (((hS_meas.norm).pow_const 2).mul hre_meas).aestronglyMeasurable, hy_mean m, zero_mul]
        have hind2 : IndepFun (fun ω ↦ y m ω ^ 2)
            (fun ω ↦ 2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2) P :=
          hind_Sm.symm.comp (measurable_id.pow_const 2)
            ((((continuous_norm.measurable.pow_const 2).const_mul 2).mul_const _).add
              ((Complex.continuous_re.measurable.comp
                (continuous_star.measurable.mul_const (c m))).pow_const 2 |>.const_mul 4))
        have hI2 : ∫ ω, y m ω ^ 2 *
              (2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2) ∂P ≤
            6 * (v m * ‖c m‖ ^ 2) * (∑ i ∈ s, v i * ‖c i‖ ^ 2) := by
          rw [hind2.integral_fun_mul_eq_mul_integral ((hy_meas m).pow_const 2).aestronglyMeasurable
            hmid_meas.aestronglyMeasurable]
          have hmid_int : Integrable
              (fun ω ↦ 2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2) P :=
            Integrable.of_bound hmid_meas.aestronglyMeasurable (6 * C_S ^ 2 * ‖c m‖ ^ 2)
              (.of_forall fun ω ↦ by
                rw [Real.norm_of_nonneg (hmid_le ω).1]
                exact (hmid_le ω).2.trans (by
                  have := pow_le_pow_left₀ (norm_nonneg _) (hS_bdd ω) 2
                  nlinarith [sq_nonneg ‖c m‖]))
          have hbd_mid : ∫ ω, (2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2) ∂P ≤
              6 * ‖c m‖ ^ 2 * ∑ i ∈ s, v i * ‖c i‖ ^ 2 := by
            calc ∫ ω, (2 * ‖S ω‖ ^ 2 * ‖c m‖ ^ 2 + 4 * (star (S ω) * c m).re ^ 2) ∂P
                ≤ ∫ ω, 6 * ‖c m‖ ^ 2 * ‖S ω‖ ^ 2 ∂P :=
                  integral_mono hmid_int (hS2_int.const_mul _) fun ω ↦ by linarith [(hmid_le ω).2]
              _ = 6 * ‖c m‖ ^ 2 * ∫ ω, ‖S ω‖ ^ 2 ∂P := integral_const_mul _ _
              _ ≤ 6 * ‖c m‖ ^ 2 * ∑ i ∈ s, v i * ‖c i‖ ^ 2 :=
                  mul_le_mul_of_nonneg_left ih2 (by positivity)
          have h1 := mul_le_mul (hy_var m) hbd_mid
            (integral_nonneg fun ω ↦ (hmid_le ω).1) (hv m)
          linarith
        have hind3 : IndepFun (fun ω ↦ y m ω ^ 3)
            (fun ω ↦ ‖c m‖ ^ 2 * (star (S ω) * c m).re) P :=
          hind_Sm.symm.comp (measurable_id.pow_const 3)
            ((Complex.continuous_re.measurable.comp
              (continuous_star.measurable.mul_const (c m))).const_mul _)
        have hI3 : ∫ ω, y m ω ^ 3 * (‖c m‖ ^ 2 * (star (S ω) * c m).re) ∂P = 0 := by
          rw [hind3.integral_fun_mul_eq_mul_integral ((hy_meas m).pow_const 3).aestronglyMeasurable
            (hre_meas.const_mul _).aestronglyMeasurable, integral_const_mul, hre_zero, mul_zero,
            mul_zero]
        have hI4 : (∫ ω, y m ω ^ 4 ∂P) * ‖c m‖ ^ 4 ≤ w m * ‖c m‖ ^ 4 :=
          mul_le_mul_of_nonneg_right (hy_m4 m) (by positivity)
        rw [hI1, hI3, mul_zero, add_zero, add_zero, Finset.sum_insert hm, Finset.sum_insert hm]
        have hvm_nn : 0 ≤ v m * ‖c m‖ ^ 2 := mul_nonneg (hv m) (sq_nonneg _)
        nlinarith [sq_nonneg (v m * ‖c m‖ ^ 2)]
      exact ⟨h4_ins, h2_ins, hmean_ins⟩
  exact (hsub Finset.univ).1

/-- Martingale fourth-moment bound for the strictly upper-triangular quadratic form
`∑ j : Fin p, ∑ i < j, X i * X j * C i j`. -/
private lemma integral_norm_strictUpper_quadForm_pow_four_le
    {p : ℕ} {K M₄ : ℝ} {X : Fin p → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (hX_m4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ M₄) (hM4 : 0 ≤ M₄)
    (C : Matrix (Fin p) (Fin p) ℂ) :
    ∫ ω, ‖∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j),
        ((X i ω : ℂ) * (X j ω : ℂ) * C i j)‖ ^ 4 ∂P ≤
      ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3)) *
        (∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2) ^ 2 := by
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  by_cases hp : p = 0
  · subst hp; simp
  have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hK : 0 ≤ K := (abs_nonneg (X h0 (Classical.arbitrary Ω))).trans (hX_bdd _ h0)
  let L : Fin p → Ω → ℂ := fun j ω ↦
    ∑ i ∈ Finset.univ.filter (· < j), (X i ω : ℂ) * C i j
  let S : ℕ → Ω → ℂ := fun m ω ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < m), (X j ω : ℂ) * L j ω
  have hrew_p : ∀ ω, (∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j),
      (X i ω : ℂ) * (X j ω : ℂ) * C i j) = S p ω := fun ω ↦ by
    dsimp only [S, L]
    rw [show Finset.univ.filter (fun j : Fin p ↦ j.val < p) = Finset.univ from
      Finset.filter_true_of_mem fun j _ ↦ j.isLt]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hrew_p]
  have hL_meas : ∀ j : Fin p, AEMeasurable (L j) P := fun j ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦
      (Complex.continuous_ofReal.measurable.comp_aemeasurable (hX_meas i)).mul_const (C i j)
  have hL_bdd : ∀ j : Fin p, ∃ B_L : ℝ, 0 ≤ B_L ∧ ∀ ω, ‖L j ω‖ ≤ B_L := fun j ↦
    ⟨∑ i ∈ Finset.univ.filter (· < j), K * ‖C i j‖,
      Finset.sum_nonneg fun _ _ ↦ by positivity, fun ω ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hX_bdd ω i) (norm_nonneg _)⟩
  have hS_meas : ∀ m : ℕ, AEMeasurable (S m) P := fun m ↦
    Finset.aemeasurable_fun_sum _ fun j _ ↦
      (Complex.continuous_ofReal.measurable.comp_aemeasurable (hX_meas j)).mul (hL_meas j)
  have hS_bdd : ∀ m : ℕ, ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ ω, ‖S m ω‖ ≤ B_S := fun m ↦ by
    choose BL hBL_nn hBL using hL_bdd
    refine ⟨∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < m), K * BL j,
      Finset.sum_nonneg fun j _ ↦ mul_nonneg hK (hBL_nn j), fun ω ↦
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hX_bdd ω j) (hBL j ω) (norm_nonneg _) hK
  have hL4_bd : ∀ j : Fin p, ∫ ω, ‖L j ω‖ ^ 4 ∂P ≤
      (M₄ + 3) * (∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2) ^ 2 := fun j ↦ by
    let c' : Fin p → ℂ := fun i ↦ if i < j then C i j else 0
    have hrewL : ∀ ω, L j ω = ∑ i : Fin p, (X i ω : ℂ) * c' i := fun ω ↦ by
      dsimp only [L, c']
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    simp_rw [hrewL]
    have hbd := integral_norm_sum_real_mul_const_pow_four_le hX_indep hX_meas hX_bdd hX_mean
      (fun i ↦ (hX_var i).le) (fun _ ↦ zero_le_one) hX_m4 (fun _ ↦ hM4) c'
    have hsum2 : ∑ i : Fin p, (1 : ℝ) * ‖c' i‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2 := by
      dsimp only [c']
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    have hsum4 : ∑ i : Fin p, M₄ * ‖c' i‖ ^ 4 ≤
        M₄ * (∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2) ^ 2 := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hM4
      have heq4 : ∑ i : Fin p, ‖c' i‖ ^ 4 =
          ∑ i ∈ Finset.univ.filter (· < j), (‖C i j‖ ^ 2) ^ 2 := by
        dsimp only [c']
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · ring
        · simp
      rw [heq4]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ sq_nonneg ‖C i j‖
    rw [hsum2] at hbd
    linarith
  have hstep : ∀ (m : ℕ) (hm : m < p),
      let jm : Fin p := ⟨m, hm⟩
      ∫ ω, ‖S (m + 1) ω‖ ^ 4 ∂P ≤
        (∫ ω, ‖S m ω‖ ^ 4 ∂P) +
        (7 + M₄) * √(∫ ω, ‖S m ω‖ ^ 4 ∂P) * √(∫ ω, ‖L jm ω‖ ^ 4 ∂P) +
        (1 + 2 * M₄) * ∫ ω, ‖L jm ω‖ ^ 4 ∂P := by
    intro m hm jm
    have hSm1 : ∀ ω, S (m + 1) ω = S m ω + (X jm ω : ℂ) * L jm ω := fun ω ↦ by
      dsimp only [S]
      have hfilt : Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1) =
          insert jm (Finset.univ.filter (fun j : Fin p ↦ j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jm]
        omega
      rw [hfilt, Finset.sum_insert (by simp [jm]), add_comm]
    obtain ⟨B_S, hBS_nn, hBS⟩ := hS_bdd m
    obtain ⟨B_L, hBL_nn, hBL⟩ := hL_bdd jm
    have hind_pair : IndepFun (fun ω ↦ (S m ω, L jm ω)) (X jm) P := by
      let Aset : Finset (Fin p) := Finset.univ.filter (fun j : Fin p ↦ j.val < m)
      have hdisj : Disjoint Aset {jm} := Finset.disjoint_singleton_right.mpr (by simp [Aset, jm])
      have h1 := hX_indep.indepFun_finset₀ Aset {jm} hdisj hX_meas
      let g : (Aset → ℝ) → ℂ × ℂ := fun u ↦
        (∑ j : Aset, (u j : ℂ) * ∑ i : Aset, if i.1 < j.1 then (u i : ℂ) * C i.1 j.1 else 0,
         ∑ i : Aset, (u i : ℂ) * C i.1 jm)
      have hg : Measurable g := by
        refine Measurable.prodMk ?_ ?_
        · refine Finset.measurable_fun_sum Finset.univ fun j _ ↦
            (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)).mul <|
              Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_
          by_cases hij : i.1 < j.1
          · simp only [hij, ↓reduceIte]
            exact (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)).mul_const _
          · simp only [hij, ↓reduceIte]; exact measurable_const
        · exact Finset.measurable_fun_sum Finset.univ fun i _ ↦
            (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)).mul_const _
      have hrew : (fun ω ↦ (S m ω, L jm ω)) = fun ω ↦ g (fun k : Aset ↦ X k.1 ω) := by
        funext ω
        apply Prod.ext
        · dsimp only [S, L, g, Aset]
          rw [← Finset.sum_attach (Finset.univ.filter (fun j : Fin p ↦ j.val < m))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [← Finset.sum_filter]
          have hflt : Finset.univ.filter (· < j.1) =
              (Finset.univ.filter (fun i : Aset ↦ i.1 < j.1)).map
                ⟨Subtype.val, Subtype.val_injective⟩ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right, Aset]
            have hj : j.1.val < m := (Finset.mem_filter.mp j.2).2
            exact ⟨fun hij ↦ ⟨lt_trans hij hj, hij⟩, fun ⟨_, hij⟩ ↦ hij⟩
          rw [hflt, Finset.sum_map]; rfl
        · dsimp only [L, g, Aset]
          have hflt : Finset.univ.filter (· < jm) = Aset := by
            ext i; simp [Aset, Fin.lt_def, jm]
          rw [hflt, ← Finset.sum_attach Aset]; rfl
      rw [hrew]
      exact h1.comp hg (measurable_pi_apply ⟨jm, Finset.mem_singleton_self jm⟩)
    have hre_meas : AEMeasurable (fun ω ↦ (star (S m ω) * L jm ω).re) P :=
      Complex.continuous_re.measurable.comp_aemeasurable
        ((continuous_star.measurable.comp_aemeasurable (hS_meas m)).mul (hL_meas jm))
    have hre_le : ∀ ω, |(star (S m ω) * L jm ω).re| ≤ ‖S m ω‖ * ‖L jm ω‖ := fun ω ↦
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, norm_star])
    have hS4_int : Integrable (fun ω ↦ ‖S m ω‖ ^ 4) P :=
      integrable_norm_pow_of_le 4 (hS_meas m) hBS
    have hL4_int : Integrable (fun ω ↦ ‖L jm ω‖ ^ 4) P :=
      integrable_norm_pow_of_le 4 (hL_meas jm) hBL
    have hSL2_int : Integrable (fun ω ↦ ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2) P :=
      Integrable.of_bound
        ((((hS_meas m).norm).pow_const 2).mul
          (((hL_meas jm).norm).pow_const 2)).aestronglyMeasurable
        (B_S ^ 2 * B_L ^ 2) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hBS ω) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (hBL ω) 2) (sq_nonneg _) (sq_nonneg _))
    have hpt4 : ∀ ω, ‖S (m + 1) ω‖ ^ 4 =
        (((‖S m ω‖ ^ 4 + 4 * (X jm ω * (‖S m ω‖ ^ 2 * (star (S m ω) * L jm ω).re))) +
          X jm ω ^ 2 * (2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2)) +
          4 * (X jm ω ^ 3 * (‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re))) +
          X jm ω ^ 4 * ‖L jm ω‖ ^ 4 := fun ω ↦ by
      rw [hSm1 ω, norm_add_real_mul_pow_four (S m ω) (L jm ω) (X jm ω)]; ring
    simp_rw [hpt4]
    have ht1 : Integrable (fun ω ↦ X jm ω * (‖S m ω‖ ^ 2 * (star (S m ω) * L jm ω).re)) P :=
      Integrable.of_bound
        ((hX_meas jm).mul ((((hS_meas m).norm).pow_const 2).mul hre_meas)).aestronglyMeasurable
        (K * (B_S ^ 2 * (B_S * B_L))) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖S m ω‖)]
          exact mul_le_mul (hX_bdd ω jm)
            (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hBS ω) 2)
              ((hre_le ω).trans (mul_le_mul (hBS ω) (hBL ω) (norm_nonneg _) hBS_nn))
              (abs_nonneg _) (sq_nonneg _)) (by positivity) hK)
    have hmid_meas : AEMeasurable
        (fun ω ↦ 2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2) P :=
      (((((hS_meas m).norm).pow_const 2).const_mul 2).mul
        (((hL_meas jm).norm).pow_const 2)).add ((hre_meas.pow_const 2).const_mul 4)
    have hmid_le : ∀ ω,
        0 ≤ 2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2 ∧
        2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2 ≤
          6 * (‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2) := fun ω ↦ by
      have hr2 : (star (S m ω) * L jm ω).re ^ 2 ≤ ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hre_le ω) 2
        rw [sq_abs, mul_pow] at this; exact this
      exact ⟨by positivity, by linarith⟩
    have ht2 : Integrable (fun ω ↦ X jm ω ^ 2 *
        (2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2)) P :=
      Integrable.of_bound (((hX_meas jm).pow_const 2).mul hmid_meas).aestronglyMeasurable
        (K ^ 2 * (6 * (B_S ^ 2 * B_L ^ 2))) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hmid_le ω).1), ← sq_abs (X jm ω)]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hX_bdd ω jm) 2)
            ((hmid_le ω).2.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hBS ω) 2)
                (pow_le_pow_left₀ (norm_nonneg _) (hBL ω) 2) (sq_nonneg _) (sq_nonneg _))
              (by norm_num))) (hmid_le ω).1 (sq_nonneg _))
    have ht3 : Integrable (fun ω ↦ X jm ω ^ 3 * (‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re)) P :=
      Integrable.of_bound
        (((hX_meas jm).pow_const 3).mul ((((hL_meas jm).norm).pow_const 2).mul
          hre_meas)).aestronglyMeasurable (K ^ 3 * (B_L ^ 2 * (B_S * B_L))) (.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖L jm ω‖), abs_pow]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hX_bdd ω jm) 3)
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hBL ω) 2)
                ((hre_le ω).trans (mul_le_mul (hBS ω) (hBL ω) (norm_nonneg _) hBS_nn))
                (abs_nonneg _) (sq_nonneg _)) (by positivity) (by positivity))
    have ht4 : Integrable (fun ω ↦ X jm ω ^ 4 * ‖L jm ω‖ ^ 4) P :=
      Integrable.of_bound
        (((hX_meas jm).pow_const 4).mul (((hL_meas jm).norm).pow_const 4)).aestronglyMeasurable
        (K ^ 4 * B_L ^ 4) (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (by positivity), pow_four_eq_abs_pow_four]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hX_bdd ω jm) 4)
            (pow_le_pow_left₀ (norm_nonneg _) (hBL ω) 4) (by positivity) (by positivity))
    have hs1 : Integrable (fun ω ↦ ‖S m ω‖ ^ 4 +
        4 * (X jm ω * (‖S m ω‖ ^ 2 * (star (S m ω) * L jm ω).re))) P :=
      hS4_int.add (ht1.const_mul 4)
    have hs2 : Integrable (fun ω ↦ (‖S m ω‖ ^ 4 +
        4 * (X jm ω * (‖S m ω‖ ^ 2 * (star (S m ω) * L jm ω).re))) +
        X jm ω ^ 2 * (2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2)) P :=
      hs1.add ht2
    have hs3 : Integrable (fun ω ↦ ((‖S m ω‖ ^ 4 +
        4 * (X jm ω * (‖S m ω‖ ^ 2 * (star (S m ω) * L jm ω).re))) +
        X jm ω ^ 2 * (2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2)) +
        4 * (X jm ω ^ 3 * (‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re))) P :=
      hs2.add (ht3.const_mul 4)
    rw [integral_add hs3 ht4, integral_add hs2 (ht3.const_mul 4), integral_add hs1 ht2,
      integral_add hS4_int (ht1.const_mul 4), integral_const_mul, integral_const_mul]
    have hI1 : ∫ ω, X jm ω * (‖S m ω‖ ^ 2 * (star (S m ω) * L jm ω).re) ∂P = 0 := by
      have hind1 : IndepFun (X jm) (fun ω ↦ ‖S m ω‖ ^ 2 * (star (S m ω) * L jm ω).re) P :=
        hind_pair.symm.comp measurable_id
          (((continuous_norm.measurable.comp measurable_fst).pow_const 2).mul
            (Complex.continuous_re.measurable.comp
              ((continuous_star.measurable.comp measurable_fst).mul measurable_snd)))
      rw [hind1.integral_fun_mul_eq_mul_integral (hX_meas jm).aestronglyMeasurable
        ((((hS_meas m).norm).pow_const 2).mul hre_meas).aestronglyMeasurable, hX_mean jm, zero_mul]
    have hI2 : ∫ ω, X jm ω ^ 2 *
          (2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2) ∂P ≤
        6 * ∫ ω, ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 ∂P := by
      have hind2 : IndepFun (fun ω ↦ X jm ω ^ 2)
          (fun ω ↦ 2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2) P :=
        hind_pair.symm.comp (measurable_id.pow_const 2)
          (((((continuous_norm.measurable.comp measurable_fst).pow_const 2).const_mul 2).mul
            ((continuous_norm.measurable.comp measurable_snd).pow_const 2)).add
            ((Complex.continuous_re.measurable.comp
              ((continuous_star.measurable.comp measurable_fst).mul measurable_snd)).pow_const 2
              |>.const_mul 4))
      rw [hind2.integral_fun_mul_eq_mul_integral ((hX_meas jm).pow_const 2).aestronglyMeasurable
        hmid_meas.aestronglyMeasurable, hX_var jm, one_mul]
      have hmid_int : Integrable
          (fun ω ↦ 2 * ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + 4 * (star (S m ω) * L jm ω).re ^ 2) P :=
        Integrable.of_bound hmid_meas.aestronglyMeasurable (6 * (B_S ^ 2 * B_L ^ 2))
          (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (hmid_le ω).1]
            exact (hmid_le ω).2.trans (mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hBS ω) 2)
                (pow_le_pow_left₀ (norm_nonneg _) (hBL ω) 2) (sq_nonneg _) (sq_nonneg _))
              (by norm_num)))
      calc _ ≤ ∫ ω, 6 * (‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2) ∂P :=
            integral_mono hmid_int (hSL2_int.const_mul 6) fun ω ↦ (hmid_le ω).2
        _ = 6 * ∫ ω, ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 ∂P := integral_const_mul _ _
    have hI3 : 4 * ∫ ω, X jm ω ^ 3 * (‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re) ∂P ≤
        (1 + M₄) * (∫ ω, ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 ∂P) +
        (1 + M₄) * (∫ ω, ‖L jm ω‖ ^ 4 ∂P) := by
      have hind3 : IndepFun (fun ω ↦ X jm ω ^ 3)
          (fun ω ↦ ‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re) P :=
        hind_pair.symm.comp (measurable_id.pow_const 3)
          (((continuous_norm.measurable.comp measurable_snd).pow_const 2).mul
            (Complex.continuous_re.measurable.comp
              ((continuous_star.measurable.comp measurable_fst).mul measurable_snd)))
      rw [hind3.integral_fun_mul_eq_mul_integral ((hX_meas jm).pow_const 3).aestronglyMeasurable
        ((((hL_meas jm).norm).pow_const 2).mul hre_meas).aestronglyMeasurable]
      have hX3_le : |∫ ω, X jm ω ^ 3 ∂P| ≤ (1 + M₄) / 2 := by
        have hint_x3 : Integrable (fun ω ↦ |X jm ω| ^ 3) P :=
          integrable_norm_pow_of_le 3 (hX_meas jm) fun ω ↦ by
            simpa [Real.norm_eq_abs] using hX_bdd ω jm
        have hint_x2 : Integrable (fun ω ↦ X jm ω ^ 2) P :=
          integrable_pow_of_abs_le 2 (hX_meas jm) hK fun ω ↦ hX_bdd ω jm
        have hint_x4 : Integrable (fun ω ↦ X jm ω ^ 4) P :=
          integrable_pow_of_abs_le 4 (hX_meas jm) hK fun ω ↦ hX_bdd ω jm
        have h1 : |∫ ω, X jm ω ^ 3 ∂P| ≤ ∫ ω, |X jm ω| ^ 3 ∂P := by
          have hni := norm_integral_le_integral_norm (fun ω ↦ X jm ω ^ 3) (μ := P)
          simp only [Real.norm_eq_abs, abs_pow] at hni
          exact hni
        have h2 : ∫ ω, |X jm ω| ^ 3 ∂P ≤ ∫ ω, (X jm ω ^ 2 + X jm ω ^ 4) / 2 ∂P := by
          refine integral_mono hint_x3 ((hint_x2.add hint_x4).div_const 2) fun ω ↦ ?_
          have hsq : |X jm ω| ^ 2 = X jm ω ^ 2 := sq_abs _
          have h4 : |X jm ω| ^ 4 = X jm ω ^ 4 := (pow_four_eq_abs_pow_four _).symm
          nlinarith [sq_nonneg (|X jm ω| * (|X jm ω| - 1)), hsq, h4]
        rw [integral_div, integral_add hint_x2 hint_x4, hX_var jm] at h2
        linarith [hX_m4 jm]
      have hSL3_le : |∫ ω, ‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re ∂P| ≤
          ((∫ ω, ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 ∂P) + ∫ ω, ‖L jm ω‖ ^ 4 ∂P) / 2 := by
        have hint_abs : Integrable (fun ω ↦ |‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re|) P :=
          Integrable.of_bound
            (((((hL_meas jm).norm).pow_const 2).mul hre_meas).norm).aestronglyMeasurable
            (B_L ^ 2 * (B_S * B_L)) (.of_forall fun ω ↦ by
              rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖L jm ω‖)]
              exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hBL ω) 2)
                ((hre_le ω).trans (mul_le_mul (hBS ω) (hBL ω) (norm_nonneg _) hBS_nn))
                (abs_nonneg _) (sq_nonneg _))
        have h1 : |∫ ω, ‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re ∂P| ≤
            ∫ ω, |‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re| ∂P := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun ω ↦ ‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re) (μ := P)
        have h2 : ∫ ω, |‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re| ∂P ≤
            ∫ ω, (‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 + ‖L jm ω‖ ^ 4) / 2 ∂P := by
          refine integral_mono hint_abs ((hSL2_int.add hL4_int).div_const 2) fun ω ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖L jm ω‖)]
          have hle1 : ‖L jm ω‖ ^ 2 * |(star (S m ω) * L jm ω).re| ≤
              ‖L jm ω‖ ^ 2 * (‖S m ω‖ * ‖L jm ω‖) :=
            mul_le_mul_of_nonneg_left (hre_le ω) (sq_nonneg _)
          nlinarith [sq_nonneg (‖S m ω‖ * ‖L jm ω‖ - ‖L jm ω‖ ^ 2), hle1]
        rw [integral_div, integral_add hSL2_int hL4_int] at h2
        exact h1.trans h2
      have hprod := mul_le_mul hX3_le hSL3_le (abs_nonneg _) (by positivity)
      have hle_abs := le_abs_self
        ((∫ ω, X jm ω ^ 3 ∂P) * ∫ ω, ‖L jm ω‖ ^ 2 * (star (S m ω) * L jm ω).re ∂P)
      rw [abs_mul] at hle_abs
      linarith
    have hI4 : ∫ ω, X jm ω ^ 4 * ‖L jm ω‖ ^ 4 ∂P ≤ M₄ * ∫ ω, ‖L jm ω‖ ^ 4 ∂P := by
      have hind4 : IndepFun (fun ω ↦ X jm ω ^ 4) (fun ω ↦ ‖L jm ω‖ ^ 4) P :=
        hind_pair.symm.comp (measurable_id.pow_const 4)
          ((continuous_norm.measurable.comp measurable_snd).pow_const 4)
      rw [hind4.integral_fun_mul_eq_mul_integral ((hX_meas jm).pow_const 4).aestronglyMeasurable
        (((hL_meas jm).norm).pow_const 4).aestronglyMeasurable]
      exact mul_le_mul_of_nonneg_right (hX_m4 jm) (integral_nonneg fun _ ↦ by positivity)
    have hCS : ∫ ω, ‖S m ω‖ ^ 2 * ‖L jm ω‖ ^ 2 ∂P ≤
        √(∫ ω, ‖S m ω‖ ^ 4 ∂P) * √(∫ ω, ‖L jm ω‖ ^ 4 ∂P) := by
      have h42 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x ↦ by ring
      have hmS : MemLp (fun ω ↦ ‖S m ω‖ ^ 2) 2 P :=
        (memLp_two_iff_integrable_sq (((hS_meas m).norm).pow_const 2).aestronglyMeasurable).2
          (by simpa only [h42] using hS4_int)
      have hmL : MemLp (fun ω ↦ ‖L jm ω‖ ^ 2) 2 P :=
        (memLp_two_iff_integrable_sq (((hL_meas jm).norm).pow_const 2).aestronglyMeasurable).2
          (by simpa only [h42] using hL4_int)
      have h1 := integral_mul_le_sqrt_mul_sqrt hmS hmL (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
      simpa only [h42] using h1
    rw [hI1, mul_zero, add_zero]
    have h7M : 0 ≤ 7 + M₄ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hCS h7M]
  -- Telescope from `0` to `k ≤ p` and bootstrap `M_max = max_{k ≤ p} 𝔼[‖S k‖⁴]`:
  let M_max : ℝ := (Finset.range (p + 1)).sup' ⟨0, by simp⟩ fun k ↦ ∫ ω, ‖S k ω‖ ^ 4 ∂P
  have hM_ge : ∀ k ≤ p, ∫ ω, ‖S k ω‖ ^ 4 ∂P ≤ M_max := fun k hk ↦
    Finset.le_sup' (fun k ↦ ∫ ω, ‖S k ω‖ ^ 4 ∂P) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hM_nn : 0 ≤ M_max :=
    (integral_nonneg fun _ ↦ by positivity).trans (hM_ge 0 (Nat.zero_le p))
  set F2 : ℝ := ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2
  have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htele : ∀ k ≤ p, ∫ ω, ‖S k ω‖ ^ 4 ∂P ≤
      (7 + M₄) * √M_max * (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k),
        √(∫ ω, ‖L j ω‖ ^ 4 ∂P)) +
      (1 + 2 * M₄) * (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k),
        ∫ ω, ‖L j ω‖ ^ 4 ∂P) := by
    intro k hk
    induction k with
    | zero =>
      have hS0 : ∀ ω, S 0 ω = 0 := fun ω ↦ by
        simp [S]
      simp [hS0]
    | succ m ihm =>
      have hm_lt : m < p := Nat.lt_of_succ_le hk
      let jm : Fin p := ⟨m, hm_lt⟩
      have hst := hstep m hm_lt
      have hflt : Finset.univ.filter (fun j : Fin p ↦ j.val < m + 1) =
          insert jm (Finset.univ.filter (fun j : Fin p ↦ j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jm]; omega
      rw [hflt, Finset.sum_insert (by simp [jm]), Finset.sum_insert (by simp [jm])]
      have hsq_le : √(∫ ω, ‖S m ω‖ ^ 4 ∂P) ≤ √M_max := Real.sqrt_le_sqrt (hM_ge m hm_lt.le)
      have hmul_le : (7 + M₄) * √(∫ ω, ‖S m ω‖ ^ 4 ∂P) * √(∫ ω, ‖L jm ω‖ ^ 4 ∂P) ≤
          (7 + M₄) * √M_max * √(∫ ω, ‖L jm ω‖ ^ 4 ∂P) := by
        have : 0 ≤ (7 + M₄) * √(∫ ω, ‖L jm ω‖ ^ 4 ∂P) := by positivity
        nlinarith
      linarith [ihm hm_lt.le]
  have hsum_sqrt : ∑ j : Fin p, √(∫ ω, ‖L j ω‖ ^ 4 ∂P) ≤ √(M₄ + 3) * F2 := by
    calc ∑ j : Fin p, √(∫ ω, ‖L j ω‖ ^ 4 ∂P)
        ≤ ∑ j : Fin p, √((M₄ + 3) * (∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ Real.sqrt_le_sqrt (hL4_bd j)
      _ = ∑ j : Fin p, √(M₄ + 3) * (∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Real.sqrt_mul (by linarith),
            Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      _ = √(M₄ + 3) * F2 := by rw [← Finset.mul_sum]
  have hsum_L4 : ∑ j : Fin p, ∫ ω, ‖L j ω‖ ^ 4 ∂P ≤ (M₄ + 3) * F2 ^ 2 := by
    calc ∑ j : Fin p, ∫ ω, ‖L j ω‖ ^ 4 ∂P
        ≤ ∑ j : Fin p, (M₄ + 3) * (∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ hL4_bd j
      _ = (M₄ + 3) * ∑ j : Fin p, (∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (M₄ + 3) * F2 ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by linarith)
  have hM_quad : M_max ≤ (7 + M₄) * √(M₄ + 3) * F2 * √M_max + (1 + 2 * M₄) * (M₄ + 3) * F2 ^ 2 := by
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := htele k hk_le
    have hsub1 : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), √(∫ ω, ‖L j ω‖ ^ 4 ∂P) ≤
        √(M₄ + 3) * F2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.sqrt_nonneg _).trans hsum_sqrt
    have hsub2 : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), ∫ ω, ‖L j ω‖ ^ 4 ∂P ≤
        (M₄ + 3) * F2 ^ 2 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity).trans hsum_L4
    have hmul1 : (7 + M₄) * √M_max *
        (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), √(∫ ω, ‖L j ω‖ ^ 4 ∂P)) ≤
        (7 + M₄) * √(M₄ + 3) * F2 * √M_max := by
      have := mul_le_mul_of_nonneg_left hsub1 (show 0 ≤ (7 + M₄) * √M_max by positivity)
      linarith
    have hmul2 : (1 + 2 * M₄) *
        (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < k), ∫ ω, ‖L j ω‖ ^ 4 ∂P) ≤
        (1 + 2 * M₄) * (M₄ + 3) * F2 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsub2 (show 0 ≤ 1 + 2 * M₄ by linarith)
      linarith
    linarith
  have hA_sq : ((7 + M₄) * √(M₄ + 3) * F2) ^ 2 = (7 + M₄) ^ 2 * (M₄ + 3) * F2 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
  have hM_final : M_max ≤
      ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3)) * F2 ^ 2 := by
    have hsqM : √M_max ^ 2 = M_max := Real.sq_sqrt hM_nn
    nlinarith [sq_nonneg (√M_max - (7 + M₄) * √(M₄ + 3) * F2), hA_sq, hsqM]
  exact (hM_ge p le_rfl).trans hM_final

/-- **Fourth-moment bound for centered quadratic forms of deterministic complex matrices**:
for an independent bounded standardized real vector `X` with `|X_i| ≤ K` and `𝔼[X_i⁴] ≤ M₄`,
`𝔼[‖Xᵀ B X - tr B‖⁴] ≤ C * ((K² + 1)² M₄ p + (M₄ + 1)³ p²) ‖B‖⁴`. -/
theorem integral_norm_quadForm_sub_trace_pow_four_le
    {p : ℕ} {K M₄ : ℝ} {X : Fin p → Ω → ℝ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1)
    (hX_m4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ M₄) (hM4 : 0 ≤ M₄)
    (B : Matrix (Fin p) (Fin p) ℂ) :
    ∫ ω, ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ (B *ᵥ fun i ↦ (X i ω : ℂ)) - B.trace‖ ^ 4 ∂P ≤
      8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) +
        (3 * M₄ ^ 2 + 4 * ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3))) *
          (p : ℝ) ^ 2) * ‖B‖ ^ 4 := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct, Matrix.trace]
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hK : 0 ≤ K := (abs_nonneg (X h0 (Classical.arbitrary Ω))).trans (hX_bdd _ h0)
  let D : Ω → ℂ := fun ω ↦ ∑ i : Fin p, ((X i ω ^ 2 - 1 : ℝ) : ℂ) * B i i
  let C : Matrix (Fin p) (Fin p) ℂ := fun i j ↦ B i j + B j i
  let O : Ω → ℂ := fun ω ↦ ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j),
    (X i ω : ℂ) * (X j ω : ℂ) * C i j
  have hsplit : ∀ ω, (fun i ↦ (X i ω : ℂ)) ⬝ᵥ (B *ᵥ fun i ↦ (X i ω : ℂ)) - B.trace =
      D ω + O ω := fun ω ↦ by
    have hq : (fun i ↦ (X i ω : ℂ)) ⬝ᵥ (B *ᵥ fun i ↦ (X i ω : ℂ)) =
        ∑ i : Fin p, ∑ j : Fin p, (X i ω : ℂ) * (X j ω : ℂ) * B i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hdecomp : ∑ i : Fin p, ∑ j : Fin p, (X i ω : ℂ) * (X j ω : ℂ) * B i j =
        (∑ i : Fin p, (X i ω : ℂ) ^ 2 * B i i) +
        (∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), (X i ω : ℂ) * (X j ω : ℂ) * B i j) +
        (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· < i), (X i ω : ℂ) * (X j ω : ℂ) * B i j) := by
      have htricho : ∀ i j : Fin p,
          (X i ω : ℂ) * (X j ω : ℂ) * B i j =
            (if i = j then (X i ω : ℂ) ^ 2 * B i i else 0) +
            (if i < j then (X i ω : ℂ) * (X j ω : ℂ) * B i j else 0) +
            (if j < i then (X i ω : ℂ) * (X j ω : ℂ) * B i j else 0) := fun i j ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt.ne, hlt, hlt.not_gt]
        · simp [sq]
        · simp [hgt.ne', hgt.not_gt, hgt]
      have hstep : ∑ i : Fin p, ∑ j : Fin p, (X i ω : ℂ) * (X j ω : ℂ) * B i j =
          ∑ i : Fin p, ∑ j : Fin p,
            (((if i = j then (X i ω : ℂ) ^ 2 * B i i else 0) +
              (if i < j then (X i ω : ℂ) * (X j ω : ℂ) * B i j else 0)) +
              (if j < i then (X i ω : ℂ) * (X j ω : ℂ) * B i j else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ htricho i j
      rw [hstep]
      simp only [Finset.sum_add_distrib]
      congr 1
      · congr 1
        · exact Finset.sum_congr rfl fun i _ ↦ by simp
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter]
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]
    rw [hq, hdecomp]
    have hswap : ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (· < i),
        (X i ω : ℂ) * (X j ω : ℂ) * B i j =
        ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j),
          (X i ω : ℂ) * (X j ω : ℂ) * B j i :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hO_eq : O ω =
        (∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), (X i ω : ℂ) * (X j ω : ℂ) * B i j) +
        (∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), (X i ω : ℂ) * (X j ω : ℂ) * B j i) := by
      dsimp only [O, C]; simp_rw [mul_add, Finset.sum_add_distrib]
    have hD_eq : D ω = (∑ i : Fin p, (X i ω : ℂ) ^ 2 * B i i) - B.trace := by
      dsimp only [D]
      rw [Matrix.trace, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.diag_apply, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one]; ring
    rw [hD_eq, hO_eq, ← hswap]; ring
  -- Bound `𝔼[‖D‖⁴]` using `integral_norm_sum_real_mul_const_pow_four_le`:
  let y : Fin p → Ω → ℝ := fun i ω ↦ X i ω ^ 2 - 1
  have hy_indep : iIndepFun y P :=
    hX_indep.comp (fun _ x ↦ x ^ 2 - 1) fun _ ↦ (measurable_id.pow_const 2).sub measurable_const
  have hy_meas : ∀ i, AEMeasurable (y i) P := fun i ↦
    ((hX_meas i).pow_const 2).sub measurable_const.aemeasurable
  have hy_bdd : ∀ ω i, |y i ω| ≤ K ^ 2 + 1 := fun ω i ↦ by
    dsimp only [y]
    refine (abs_sub _ _).trans (add_le_add ?_ (by norm_num))
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_bdd ω i) 2
  have hint_x2 : ∀ i, Integrable (fun ω ↦ X i ω ^ 2) P := fun i ↦
    integrable_pow_of_abs_le 2 (hX_meas i) hK fun ω ↦ hX_bdd ω i
  have hint_x4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) P := fun i ↦
    integrable_pow_of_abs_le 4 (hX_meas i) hK fun ω ↦ hX_bdd ω i
  have hy_mean : ∀ i, ∫ ω, y i ω ∂P = 0 := fun i ↦ by
    dsimp only [y]
    rw [integral_sub (hint_x2 i) (integrable_const 1), hX_var i, integral_const, probReal_univ,
      one_smul, sub_self]
  have hy_var : ∀ i, ∫ ω, y i ω ^ 2 ∂P ≤ M₄ := fun i ↦ by
    have hrew : (fun ω ↦ y i ω ^ 2) = fun ω ↦ (X i ω ^ 4 - 2 * X i ω ^ 2) + 1 :=
      funext fun ω ↦ by dsimp only [y]; ring
    have hsub : Integrable (fun ω ↦ X i ω ^ 4 - 2 * X i ω ^ 2) P :=
      (hint_x4 i).sub ((hint_x2 i).const_mul 2)
    rw [hrew, integral_add hsub (integrable_const 1),
      integral_sub (hint_x4 i) ((hint_x2 i).const_mul 2), integral_const_mul, hX_var i,
      integral_const, probReal_univ, one_smul]
    linarith [hX_m4 i]
  have hy_m4 : ∀ i, ∫ ω, y i ω ^ 4 ∂P ≤ (K ^ 2 + 1) ^ 2 * M₄ := fun i ↦ by
    have hint_y4 : Integrable (fun ω ↦ y i ω ^ 4) P :=
      integrable_pow_of_abs_le 4 (hy_meas i) (by positivity) fun ω ↦ hy_bdd ω i
    have hint_y2 : Integrable (fun ω ↦ y i ω ^ 2) P :=
      integrable_pow_of_abs_le 2 (hy_meas i) (by positivity) fun ω ↦ hy_bdd ω i
    calc ∫ ω, y i ω ^ 4 ∂P
        ≤ ∫ ω, (K ^ 2 + 1) ^ 2 * y i ω ^ 2 ∂P := by
          refine integral_mono hint_y4 (hint_y2.const_mul _) fun ω ↦ ?_
          have h1 : y i ω ^ 2 ≤ (K ^ 2 + 1) ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) (hy_bdd ω i) 2; rwa [sq_abs] at this
          calc y i ω ^ 4 = y i ω ^ 2 * y i ω ^ 2 := by ring
            _ ≤ (K ^ 2 + 1) ^ 2 * y i ω ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (K ^ 2 + 1) ^ 2 * ∫ ω, y i ω ^ 2 ∂P := integral_const_mul _ _
      _ ≤ (K ^ 2 + 1) ^ 2 * M₄ := mul_le_mul_of_nonneg_left (hy_var i) (sq_nonneg _)
  have hD4 : ∫ ω, ‖D ω‖ ^ 4 ∂P ≤
      ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) + 3 * M₄ ^ 2 * (p : ℝ) ^ 2) * ‖B‖ ^ 4 := by
    have hbd := integral_norm_sum_real_mul_const_pow_four_le hy_indep hy_meas hy_bdd hy_mean
      hy_var (fun _ ↦ hM4) hy_m4 (fun _ ↦ by positivity) (fun i ↦ B i i)
    have hsum4 : ∑ i : Fin p, ((K ^ 2 + 1) ^ 2 * M₄) * ‖B i i‖ ^ 4 ≤
        (K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) * ‖B‖ ^ 4 :=
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_l2_opNorm B i i) 4) (by positivity)).trans
        (by simp; ring_nf; rfl)
    have hsum2 : ∑ i : Fin p, M₄ * ‖B i i‖ ^ 2 ≤ M₄ * (p : ℝ) * ‖B‖ ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_l2_opNorm B i i) 2) hM4).trans
        (by simp; ring_nf; rfl)
    have hsum2_sq : (∑ i : Fin p, M₄ * ‖B i i‖ ^ 2) ^ 2 ≤ M₄ ^ 2 * (p : ℝ) ^ 2 * ‖B‖ ^ 4 :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum2 2).trans_eq (by ring)
    dsimp only [D]
    linarith
  -- Bound `𝔼[‖O‖⁴]` using `integral_norm_strictUpper_quadForm_pow_four_le`:
  have hO4 : ∫ ω, ‖O ω‖ ^ 4 ∂P ≤
      4 * ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3)) * (p : ℝ) ^ 2 * ‖B‖ ^ 4 := by
    have hbd := integral_norm_strictUpper_quadForm_pow_four_le hX_indep hX_meas hX_bdd hX_mean
      hX_var hX_m4 hM4 C
    have hF2 : ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2 ≤
        2 * (p : ℝ) * ‖B‖ ^ 2 := by
      have hC_le : ∀ i j : Fin p, ‖C i j‖ ^ 2 ≤ 2 * (‖B i j‖ ^ 2 + ‖B j i‖ ^ 2) := fun i j ↦ by
        dsimp only [C]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (B i j) (B j i)) 2
        nlinarith [sq_nonneg (‖B i j‖ - ‖B j i‖)]
      have hstep1 : ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2 ≤
          2 * ((∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖B i j‖ ^ 2) +
            (∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖B j i‖ ^ 2)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hC_le i j
      have hstep2 : (∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖B i j‖ ^ 2) +
          (∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖B j i‖ ^ 2) ≤
          ∑ i : Fin p, ∑ j : Fin p, ‖B i j‖ ^ 2 := by
        have h1 : ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖B i j‖ ^ 2 =
            ∑ i : Fin p, ∑ j : Fin p, if i < j then ‖B i j‖ ^ 2 else 0 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter]
        have h2 : ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖B j i‖ ^ 2 =
            ∑ i : Fin p, ∑ j : Fin p, if j < i then ‖B i j‖ ^ 2 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, hlt.not_gt]
        · simp
        · simp [hgt, hgt.not_gt]
      calc _ ≤ 2 * ∑ i : Fin p, ∑ j : Fin p, ‖B i j‖ ^ 2 :=
            hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by norm_num))
        _ ≤ 2 * ((p : ℝ) * ‖B‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_norm_entry_sq_le_card_mul_l2_opNorm_sq B) (by norm_num)
        _ = 2 * (p : ℝ) * ‖B‖ ^ 2 := by ring
    have hF2_sq : (∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j), ‖C i j‖ ^ 2) ^ 2 ≤
        4 * (p : ℝ) ^ 2 * ‖B‖ ^ 4 :=
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        hF2 2).trans_eq (by ring)
    exact (hbd.trans (mul_le_mul_of_nonneg_left hF2_sq (by positivity))).trans_eq (by ring)
  -- Combine `‖D + O‖⁴ ≤ 8 (‖D‖⁴ + ‖O‖⁴)`:
  have hD_meas : AEMeasurable D P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      (Complex.continuous_ofReal.measurable.comp_aemeasurable (hy_meas i)).mul_const (B i i)
  have hO_meas : AEMeasurable O P :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((Complex.continuous_ofReal.measurable.comp_aemeasurable (hX_meas i)).mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable (hX_meas j))).mul_const (C i j)
  have hD4_int : Integrable (fun ω ↦ ‖D ω‖ ^ 4) P :=
    integrable_norm_pow_of_le 4 hD_meas (C := (p : ℝ) * ((K ^ 2 + 1) * ‖B‖)) fun ω ↦
      calc ‖D ω‖
          ≤ ∑ i : Fin p, ‖(y i ω : ℂ) * B i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin p, (K ^ 2 + 1) * ‖B‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hy_bdd ω i) (norm_entry_le_l2_opNorm B i i) (norm_nonneg _)
              (by positivity)
        _ = (p : ℝ) * ((K ^ 2 + 1) * ‖B‖) := by simp
  have hO4_int : Integrable (fun ω ↦ ‖O ω‖ ^ 4) P :=
    integrable_norm_pow_of_le 4 hO_meas (C := (p : ℝ) * (p : ℝ) * (K * K * (2 * ‖B‖))) fun ω ↦
      calc ‖O ω‖
          ≤ ∑ j : Fin p, ∑ i ∈ Finset.univ.filter (· < j),
              ‖(X i ω : ℂ) * (X j ω : ℂ) * C i j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _j : Fin p, (p : ℝ) * (K * K * (2 * ‖B‖)) := Finset.sum_le_sum fun j _ ↦
            calc ∑ i ∈ Finset.univ.filter (· < j), ‖(X i ω : ℂ) * (X j ω : ℂ) * C i j‖
                ≤ ∑ _i ∈ Finset.univ.filter (· < j), (K * K * (2 * ‖B‖)) :=
                  Finset.sum_le_sum fun i _ ↦ by
                    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                      Real.norm_eq_abs]
                    have hCij : ‖C i j‖ ≤ 2 * ‖B‖ := (norm_add_le _ _).trans (by
                      linarith [norm_entry_le_l2_opNorm B i j, norm_entry_le_l2_opNorm B j i])
                    exact mul_le_mul (mul_le_mul (hX_bdd ω i) (hX_bdd ω j) (abs_nonneg _) hK) hCij
                      (norm_nonneg _) (by positivity)
              _ ≤ ∑ _i : Fin p, (K * K * (2 * ‖B‖)) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
              _ = (p : ℝ) * (K * K * (2 * ‖B‖)) := by simp
        _ = (p : ℝ) * (p : ℝ) * (K * K * (2 * ‖B‖)) := by simp [mul_assoc]
  have hpt_add4 : ∀ ω, ‖D ω + O ω‖ ^ 4 ≤ 8 * (‖D ω‖ ^ 4 + ‖O ω‖ ^ 4) := fun ω ↦ by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (D ω) (O ω)) 4
    have ha : (‖D ω‖ + ‖O ω‖) ^ 2 ≤ 2 * (‖D ω‖ ^ 2 + ‖O ω‖ ^ 2) := by
      nlinarith [sq_nonneg (‖D ω‖ - ‖O ω‖)]
    have hb : (‖D ω‖ ^ 2 + ‖O ω‖ ^ 2) ^ 2 ≤ 2 * (‖D ω‖ ^ 4 + ‖O ω‖ ^ 4) := by
      nlinarith [sq_nonneg (‖D ω‖ ^ 2 - ‖O ω‖ ^ 2)]
    exact h1.trans (by nlinarith [pow_le_pow_left₀ (by positivity) ha 2])
  have hQ4_int : Integrable (fun ω ↦ ‖D ω + O ω‖ ^ 4) P :=
    Integrable.mono' ((hD4_int.add hO4_int).const_mul 8)
      (((hD_meas.add hO_meas).norm).pow_const 4).aestronglyMeasurable
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt_add4 ω)
  simp_rw [hsplit]
  calc ∫ ω, ‖D ω + O ω‖ ^ 4 ∂P
      ≤ ∫ ω, 8 * (‖D ω‖ ^ 4 + ‖O ω‖ ^ 4) ∂P :=
        integral_mono hQ4_int ((hD4_int.add hO4_int).const_mul 8) hpt_add4
    _ = 8 * ((∫ ω, ‖D ω‖ ^ 4 ∂P) + ∫ ω, ‖O ω‖ ^ 4 ∂P) := by
        rw [integral_const_mul, integral_add hD4_int hO4_int]
    _ ≤ _ := by linarith

/-- **Fourth-moment bound for centered quadratic forms of independent operator-norm-bounded random
complex matrices `M`**: lifts `integral_norm_quadForm_sub_trace_pow_four_le` by Fubini
disintegration over the independent pair `(M, X)`. -/
theorem integral_norm_quadForm_sub_trace_pow_four_le_of_indepFun
    {p : ℕ} {K M₄ C_M : ℝ} {X : Fin p → Ω → ℝ} {M : Ω → Matrix (Fin p) (Fin p) ℂ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_bdd : ∀ ω i, |X i ω| ≤ K) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hX_var : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) (hX_m4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ M₄)
    (hM4 : 0 ≤ M₄) (hM_meas : AEMeasurable M P)
    (hMX : IndepFun M (fun ω i ↦ X i ω) P) (hCM : 0 ≤ C_M) (hM_bdd : ∀ ω, ‖M ω‖ ≤ C_M) :
    ∫ ω, ‖(fun i ↦ (X i ω : ℂ)) ⬝ᵥ (M ω *ᵥ fun i ↦ (X i ω : ℂ)) - (M ω).trace‖ ^ 4 ∂P ≤
      8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) +
        (3 * M₄ ^ 2 + 4 * ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3))) *
          (p : ℝ) ^ 2) * C_M ^ 4 := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct, Matrix.trace]
  have hne : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  have h0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have hK : 0 ≤ K := (abs_nonneg (X h0 (Classical.arbitrary Ω))).trans (hX_bdd _ h0)
  let Xvec : Ω → (Fin p → ℝ) := fun ω i ↦ X i ω
  have hXvec_meas : AEMeasurable Xvec P := aemeasurable_pi_iff.2 hX_meas
  let φ : Matrix (Fin p) (Fin p) ℂ × (Fin p → ℝ) → ℝ := fun q ↦
    ‖(fun i ↦ (q.2 i : ℂ)) ⬝ᵥ (q.1 *ᵥ fun i ↦ (q.2 i : ℂ)) - q.1.trace‖ ^ 4
  have hφ_cont : Continuous φ := by
    have h1 : Continuous (fun q : Matrix (Fin p) (Fin p) ℂ × (Fin p → ℝ) ↦
        ∑ i : Fin p, ∑ j : Fin p, (q.2 i : ℂ) * (q.1 i j * (q.2 j : ℂ))) :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        (Complex.continuous_ofReal.comp ((continuous_apply i).comp continuous_snd)).mul
          ((continuous_fst.matrix_elem i j).mul
            (Complex.continuous_ofReal.comp ((continuous_apply j).comp continuous_snd)))
    have h2 : Continuous (fun q : Matrix (Fin p) (Fin p) ℂ × (Fin p → ℝ) ↦ q.1.trace) :=
      continuous_finsetSum _ fun i _ ↦ continuous_fst.matrix_elem i i
    have hq_cont : Continuous (fun q : Matrix (Fin p) (Fin p) ℂ × (Fin p → ℝ) ↦
        (fun i ↦ (q.2 i : ℂ)) ⬝ᵥ (q.1 *ᵥ fun i ↦ (q.2 i : ℂ)) - q.1.trace) := by
      refine (h1.sub h2).congr fun q ↦ ?_
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact (continuous_norm.comp hq_cont).pow 4
  have hφ_meas : Measurable φ := hφ_cont.measurable
  have hmap_prod : P.map (fun ω ↦ (M ω, Xvec ω)) = (P.map M).prod (P.map Xvec) :=
    (indepFun_iff_map_prod_eq_prod_map_map hM_meas hXvec_meas).1 hMX
  have h_eq1 : ∫ ω, φ (M ω, Xvec ω) ∂P = ∫ q, φ q ∂((P.map M).prod (P.map Xvec)) := by
    rw [← hmap_prod, integral_map (hM_meas.prodMk hXvec_meas) hφ_meas.aestronglyMeasurable]
  have hsM_meas : MeasurableSet {B : Matrix (Fin p) (Fin p) ℂ | ‖B‖ ≤ C_M} :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hsX_meas : MeasurableSet {x : Fin p → ℝ | ∀ i, |x i| ≤ K} := by
    rw [show {x : Fin p → ℝ | ∀ i, |x i| ≤ K} = ⋂ i : Fin p, {x | |x i| ≤ K} by ext; simp]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
  have hae_M : ∀ᵐ B ∂(P.map M), ‖B‖ ≤ C_M :=
    (ae_map_iff hM_meas hsM_meas).2 (.of_forall hM_bdd)
  have hae_X : ∀ᵐ x ∂(P.map Xvec), ∀ i, |x i| ≤ K :=
    (ae_map_iff hXvec_meas hsX_meas).2 (.of_forall hX_bdd)
  have hφ_bd_prod : ∀ᵐ q ∂((P.map M).prod (P.map Xvec)),
      ‖φ q‖ ≤ ((p : ℝ) * K ^ 2 * C_M + (p : ℝ) * C_M) ^ 4 := by
    have hpair_ae : ∀ᵐ q ∂((P.map M).prod (P.map Xvec)), ‖q.1‖ ≤ C_M ∧ ∀ i, |q.2 i| ≤ K :=
      (Measure.ae_prod_iff_ae_ae (hsM_meas.prod hsX_meas)).2 <|
        hae_M.mono fun _ hB ↦ hae_X.mono fun _ hx ↦ ⟨hB, hx⟩
    refine hpair_ae.mono fun q ⟨hqM, hqX⟩ ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
    have hq1 : ‖(fun i ↦ (q.2 i : ℂ)) ⬝ᵥ (q.1 *ᵥ fun i ↦ (q.2 i : ℂ))‖ ≤
        (p : ℝ) * K ^ 2 * C_M := by
      have hnb := Matrix.norm_star_dotProduct_mulVec_le_l2_opNorm q.1 (fun i ↦ (q.2 i : ℂ))
      have hsum : ∑ i : Fin p, ‖(q.2 i : ℂ)‖ ^ 2 ≤ (p : ℝ) * K ^ 2 :=
        calc ∑ i : Fin p, ‖(q.2 i : ℂ)‖ ^ 2
            ≤ ∑ _i : Fin p, K ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hqX i) 2
          _ = (p : ℝ) * K ^ 2 := by simp
      calc ‖(fun i ↦ (q.2 i : ℂ)) ⬝ᵥ (q.1 *ᵥ fun i ↦ (q.2 i : ℂ))‖
          = ‖star (fun i ↦ (q.2 i : ℂ)) ⬝ᵥ (q.1 *ᵥ fun i ↦ (q.2 i : ℂ))‖ := by
            congr 2; ext i; simp
        _ ≤ ‖q.1‖ * ∑ i : Fin p, ‖(q.2 i : ℂ)‖ ^ 2 := hnb
        _ ≤ C_M * ((p : ℝ) * K ^ 2) := mul_le_mul hqM hsum (Finset.sum_nonneg fun _ _ ↦
              sq_nonneg _) hCM
        _ = (p : ℝ) * K ^ 2 * C_M := by ring
    have hq2 : ‖q.1.trace‖ ≤ (p : ℝ) * C_M := by
      have htr := Matrix.norm_trace_le_card_mul_l2_opNorm q.1
      simp only [Fintype.card_fin] at htr
      exact htr.trans (mul_le_mul_of_nonneg_left hqM (Nat.cast_nonneg p))
    exact (norm_sub_le _ _).trans (add_le_add hq1 hq2)
  have hφ_int : Integrable φ ((P.map M).prod (P.map Xvec)) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable
      (((p : ℝ) * K ^ 2 * C_M + (p : ℝ) * C_M) ^ 4) hφ_bd_prod
  change ∫ ω, φ (M ω, Xvec ω) ∂P ≤ _
  rw [h_eq1, integral_prod φ hφ_int]
  set C_fac : ℝ := 8 * ((K ^ 2 + 1) ^ 2 * M₄ * (p : ℝ) +
    (3 * M₄ ^ 2 + 4 * ((7 + M₄) ^ 2 * (M₄ + 3) + 2 * (1 + 2 * M₄) * (M₄ + 3))) * (p : ℝ) ^ 2)
  have hCfac_nn : 0 ≤ C_fac := by positivity
  have hae_inner : ∀ᵐ B ∂(P.map M), ∫ x, φ (B, x) ∂(P.map Xvec) ≤ C_fac * C_M ^ 4 := by
    refine hae_M.mono fun B hB ↦ ?_
    have hinner_eq : ∫ x, φ (B, x) ∂(P.map Xvec) = ∫ ω, φ (B, Xvec ω) ∂P :=
      integral_map hXvec_meas
        (hφ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [hinner_eq]
    exact (integral_norm_quadForm_sub_trace_pow_four_le hX_indep hX_meas hX_bdd hX_mean
      hX_var hX_m4 hM4 B).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg B) hB 4) hCfac_nn)
  calc ∫ B, (∫ x, φ (B, x) ∂(P.map Xvec)) ∂(P.map M)
      ≤ ∫ _B, C_fac * C_M ^ 4 ∂(P.map M) :=
        integral_mono_ae hφ_int.integral_prod_left (integrable_const _) hae_inner
    _ = C_fac * C_M ^ 4 := by simp

end FourthMomentBounds

end ProbabilityTheory
