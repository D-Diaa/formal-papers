/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscountedDynamicProgramming
public import PaperLib.Optimization.Control.HJBVerification
public import PaperLib.Optimization.Control.ViscosityBellman

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Viscosity Hamilton–Jacobi–Bellman Characterization and Uniqueness for Discounted Control

Discounted Hamilton–Jacobi–Bellman PDE operator, structural modulus and joint continuity,
viscosity subsolution/supersolution/solution characterization of the discounted value function,
whole-space comparison uniqueness, and concrete one-dimensional discounted control and eikonal
sharpness witnesses, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Optimization.Control.discountedHJBOperator`: the stationary discounted
  Hamilton–Jacobi–Bellman PDE operator `r * s + hjbHamiltonian f L Ω 0 x p`.

## Main results

* `PaperLib.Optimization.Control.isDegenerateEllipticPDE_discountedHJBOperator`,
  `PaperLib.Optimization.Control.discountedHJBOperator_proper`,
  `PaperLib.Optimization.Control.isCILStructuralModulus_discountedHJBOperator`,
  `PaperLib.Optimization.Control.continuous_discountedHJBOperator`,
  `PaperLib.Optimization.Control.uniformContinuous_p_discountedHJBOperator`: structural and
  continuity properties of the discounted HJB operator.
* `PaperLib.Optimization.Control.isViscositySubsolution_discountedValue`,
  `PaperLib.Optimization.Control.isViscositySupersolution_discountedValue`,
  `PaperLib.Optimization.Control.isViscositySolution_discountedValue`,
  `PaperLib.Optimization.Control.eq_discountedValue_of_isViscositySolution`: viscosity HJB
  characterization and whole-space comparison uniqueness.
* `PaperLib.Optimization.Control.discountedControl_witness_real`,
  `PaperLib.Optimization.Control.discountedEikonal_dirichlet_witness_real`,
  `PaperLib.Optimization.Control.discountedEikonal_sharpness_witness_real`: concrete 1D witnesses
  and sharpness.

## References

* M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton–Jacobi–Bellman Equations*, Birkhäuser, 1997, doi:10.1007/978-0-8176-4755-1.
* W. H. Fleming and H. M. Soner, *Controlled Markov Processes and Viscosity Solutions*, 2nd ed.,
  Springer, 2006, doi:10.1007/0-387-31071-1.
* M. G. Crandall, H. Ishii, and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. **27** (1992), 1–67,
  doi:10.1090/S0273-0979-1992-00266-5.
* M. G. Crandall and P.-L. Lions, *Viscosity solutions of Hamilton–Jacobi equations*, Trans. Amer.
  Math. Soc. **277** (1983), 1–42, doi:10.1090/S0002-9947-1983-0690039-8.

## Tags

optimal control, Hamilton–Jacobi–Bellman equation, viscosity solution, discounted value function
-/

public section

noncomputable section

open Dynamics Filter Function InnerProductSpace MeasureTheory Metric Optimization Set Topology
open scoped Gradient NNReal

universe u v

namespace PaperLib.Optimization.Control

section DiscountedHJB

variable {H : Type u} {U : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **discounted Hamilton–Jacobi–Bellman PDE operator** associated with dynamics `f`,
running cost `L`, control set `Ω`, and discount rate `r`. -/
def discountedHJBOperator (f : H → U → H) (L : H → U → ℝ) (Ω : Set U) (r : ℝ)
    (x : H) (s : ℝ) (p : H) (_ : H →L[ℝ] H) : ℝ :=
  r * s + Dynamics.hjbHamiltonian (fun _ ↦ f) (fun _ ↦ L) Ω 0 x p

/-- Application form of `PaperLib.Optimization.Control.discountedHJBOperator`. -/
@[simp, grind =]
theorem discountedHJBOperator_apply (f : H → U → H) (L : H → U → ℝ) (Ω : Set U) (r : ℝ)
    (x : H) (s : ℝ) (p : H) (X : H →L[ℝ] H) :
    discountedHJBOperator f L Ω r x s p X =
      r * s + Dynamics.hjbHamiltonian (fun _ ↦ f) (fun _ ↦ L) Ω 0 x p := by
  rw [discountedHJBOperator]

/-- Definitional unfolding of `PaperLib.Optimization.Control.discountedHJBOperator`. -/
theorem discountedHJBOperator_def (f : H → U → H) (L : H → U → ℝ) (Ω : Set U) (r : ℝ) :
    discountedHJBOperator f L Ω r =
      fun x s p _ ↦ r * s + Dynamics.hjbHamiltonian (fun _ ↦ f) (fun _ ↦ L) Ω 0 x p := by
  ext x s p X; rw [discountedHJBOperator_apply]

/-- Degenerate ellipticity of the first-order discounted HJB operator. -/
theorem isDegenerateEllipticPDE_discountedHJBOperator
    (f : H → U → H) (L : H → U → ℝ) (Ω : Set U) (r : ℝ) :
    IsDegenerateEllipticPDE (discountedHJBOperator f L Ω r) :=
  isDegenerateEllipticPDE_iff.mpr fun _ _ _ _ _ _ _ _ ↦ le_rfl

/-- Strict properness of `discountedHJBOperator` in the state value slot with rate `r`. -/
theorem discountedHJBOperator_proper (f : H → U → H) (L : H → U → ℝ) (Ω : Set U) (r : ℝ)
    (x : H) {s₁ s₂ : ℝ} (_ : s₁ ≤ s₂) (p : H) (X : H →L[ℝ] H) :
    r * (s₂ - s₁) ≤
      discountedHJBOperator f L Ω r x s₂ p X - discountedHJBOperator f L Ω r x s₁ p X := by
  simp only [discountedHJBOperator_apply]; ring_nf; rfl

private lemma sSup_image_sub_le {g₁ g₂ : U → ℝ} {Ω : Set U} (hΩ : Ω.Nonempty)
    (h₁ : BddAbove (g₁ '' Ω)) {D : ℝ} (hdiff : ∀ v ∈ Ω, g₂ v - g₁ v ≤ D) :
    sSup (g₂ '' Ω) - sSup (g₁ '' Ω) ≤ D := by
  rw [sub_le_iff_le_add]; refine csSup_le (hΩ.image g₂) ?_
  rintro _ ⟨v, hv, rfl⟩; linarith [le_csSup h₁ ⟨v, hv, rfl⟩, hdiff v hv]

private lemma bddAbove_hjbHamiltonian_image {f : H → U → H} {L : H → U → ℝ} {Ω : Set U}
    {L_f M_f C_L M_L : ℝ} (hf_lip : ∀ a b : H, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f)
    (hL_lip : ∀ a b : H, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    (hL_zero : ∀ v ∈ Ω, |L 0 v| ≤ M_L) (x p : H) :
    BddAbove ((fun v ↦ -inner ℝ p (f x v) - L x v) '' Ω) := by
  refine ⟨‖p‖ * (L_f * ‖x‖ + M_f) + (C_L * ‖x‖ + M_L), fun _ ⟨v, hv, h⟩ ↦ ?_⟩; subst h
  have hfx : ‖f x v‖ ≤ L_f * ‖x‖ + M_f := ((norm_add_le (f x v - f 0 v) (f 0 v)).trans'
    (by simp)).trans (by simpa using add_le_add (hf_lip x 0 v hv) (hf_zero v hv))
  have hLx : |L x v| ≤ C_L * ‖x‖ + M_L := ((abs_add_le (L x v - L 0 v) (L 0 v)).trans'
    (by simp)).trans (by simpa using add_le_add (hL_lip x 0 v hv) (hL_zero v hv))
  linarith [(neg_le_abs _).trans ((abs_real_inner_le_norm p (f x v)).trans
    (mul_le_mul_of_nonneg_left hfx (norm_nonneg _))), (abs_le.mp hLx).1]

/-- **Crandall–Ishii–Lions structural modulus** for `discountedHJBOperator` with modulus
`ω(t) = max L_f C_L * t`. -/
theorem isCILStructuralModulus_discountedHJBOperator {f : H → U → H} {L : H → U → ℝ}
    {Ω : Set U} (hΩ : Ω.Nonempty) (r : ℝ) {L_f M_f C_L M_L : ℝ}
    (hf_lip : ∀ a b : H, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f)
    (hL_lip : ∀ a b : H, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    (hL_zero : ∀ v ∈ Ω, |L 0 v| ≤ M_L) :
    IsCILStructuralModulus (discountedHJBOperator f L Ω r) Set.univ
      (fun t ↦ max L_f C_L * t) := by
  refine isCILStructuralModulus_of_firstOrder
    (isDegenerateEllipticPDE_discountedHJBOperator f L Ω r) fun α _ x y _ _ s p _ _ hp ↦ ?_
  simp only [discountedHJBOperator_apply, Dynamics.hjbHamiltonian_apply, add_sub_add_left_eq_sub]
  refine sSup_image_sub_le hΩ (bddAbove_hjbHamiltonian_image hf_lip hf_zero hL_lip hL_zero x p)
    fun v hv ↦ ?_
  have h1 := (real_inner_le_norm p (f x v - f y v)).trans
    (mul_le_mul hp (hf_lip x y v hv) (norm_nonneg _) (by positivity))
  have h2 := (abs_le.mp (hL_lip x y v hv)).2
  have h3 : (-inner ℝ p (f y v) - L y v) - (-inner ℝ p (f x v) - L x v) =
      inner ℝ p (f x v - f y v) + (L x v - L y v) := by rw [inner_sub_right]; ring
  have hsq : L_f * (α * ‖x - y‖ ^ 2) + C_L * ‖x - y‖ ≤
      max L_f C_L * (α * ‖x - y‖ ^ 2 + ‖x - y‖) := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  nlinarith

/-- Joint continuity of `discountedHJBOperator` in `(x, s, p, X)`. -/
theorem continuous_discountedHJBOperator {f : H → U → H} {L : H → U → ℝ} {Ω : Set U}
    (hΩ : Ω.Nonempty) (r : ℝ) {L_f M_f C_L M_L : ℝ}
    (hL_f : 0 ≤ L_f) (hf_lip : ∀ a b : H, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f)
    (hL_lip : ∀ a b : H, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    (hL_zero : ∀ v ∈ Ω, |L 0 v| ≤ M_L) :
    Continuous (fun q : H × ℝ × H × (H →L[ℝ] H) ↦
      discountedHJBOperator f L Ω r q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  -- Step 1: Show continuity of the Hamiltonian `(x, p) ↦ H(x, p)` via uniform pointwise bounds.
  have hH_cont : Continuous (fun q : H × H ↦
      Dynamics.hjbHamiltonian (fun _ ↦ f) (fun _ ↦ L) Ω 0 q.1 q.2) := by
    rw [continuous_iff_continuousAt]; rintro ⟨x₀, p₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
    let K_f : ℝ := L_f * ‖x₀‖ + |M_f|; let K_p : ℝ := (‖p₀‖ + 1) * L_f + C_L
    let A : ℝ := max K_f K_p + 1; have hA : 0 < A := by positivity
    refine ⟨min 1 (ε / (3 * A)), lt_min one_pos (div_pos hε (by positivity)), fun {q} hq ↦ ?_⟩
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hq
    have hx_d := (le_max_left _ _).trans_lt hq; have hp_d := (le_max_right _ _).trans_lt hq
    have hq2_bd : ‖q.2‖ ≤ ‖p₀‖ + 1 := ((norm_add_le (q.2 - p₀) p₀).trans' (by simp)).trans
      (by linarith [hp_d.trans_le (min_le_left _ _)])
    have hpt : ∀ v ∈ Ω, |(-inner ℝ q.2 (f q.1 v) - L q.1 v) - (-inner ℝ p₀ (f x₀ v) - L x₀ v)| ≤
        K_f * ‖q.2 - p₀‖ + K_p * ‖q.1 - x₀‖ := fun v hv ↦ by
      have hfx₀ : ‖f x₀ v‖ ≤ K_f := ((norm_add_le (f x₀ v - f 0 v) (f 0 v)).trans'
        (by simp)).trans ((add_le_add (hf_lip x₀ 0 v hv) (hf_zero v hv)).trans
          (by simpa [K_f] using le_abs_self M_f))
      rw [show (-inner ℝ q.2 (f q.1 v) - L q.1 v) - (-inner ℝ p₀ (f x₀ v) - L x₀ v) =
          inner ℝ (p₀ - q.2) (f x₀ v) + inner ℝ q.2 (f x₀ v - f q.1 v) + (L x₀ v - L q.1 v) by
        rw [inner_sub_left, inner_sub_right]; ring]
      have h1 : |inner ℝ (p₀ - q.2) (f x₀ v)| ≤ K_f * ‖q.2 - p₀‖ :=
        (abs_real_inner_le_norm _ _).trans
          (by rw [norm_sub_rev, mul_comm]; exact mul_le_mul_of_nonneg_right hfx₀ (norm_nonneg _))
      have h2 : |inner ℝ q.2 (f x₀ v - f q.1 v)| ≤ (‖p₀‖ + 1) * L_f * ‖q.1 - x₀‖ :=
        calc |inner ℝ q.2 (f x₀ v - f q.1 v)|
            ≤ ‖q.2‖ * ‖f x₀ v - f q.1 v‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖p₀‖ + 1) * (L_f * ‖x₀ - q.1‖) :=
              mul_le_mul hq2_bd (hf_lip x₀ q.1 v hv) (norm_nonneg _) (by positivity)
          _ = (‖p₀‖ + 1) * L_f * ‖q.1 - x₀‖ := by rw [norm_sub_rev]; ring
      have h3 : |L x₀ v - L q.1 v| ≤ C_L * ‖q.1 - x₀‖ := norm_sub_rev q.1 x₀ ▸ hL_lip x₀ q.1 v hv
      linarith [abs_add_le (inner ℝ (p₀ - q.2) (f x₀ v) + inner ℝ q.2 (f x₀ v - f q.1 v))
        (L x₀ v - L q.1 v), abs_add_le (inner ℝ (p₀ - q.2) (f x₀ v))
        (inner ℝ q.2 (f x₀ v - f q.1 v))]
    have hle₁ := sSup_image_sub_le hΩ (bddAbove_hjbHamiltonian_image hf_lip hf_zero hL_lip
      hL_zero q.1 q.2) fun v hv ↦ (abs_le.mp (by rw [abs_sub_comm]; exact hpt v hv)).2
    have hle₂ := sSup_image_sub_le hΩ (bddAbove_hjbHamiltonian_image hf_lip hf_zero hL_lip
      hL_zero x₀ p₀) fun v hv ↦ (abs_le.mp (hpt v hv)).2
    have hsum : K_f * ‖q.2 - p₀‖ + K_p * ‖q.1 - x₀‖ ≤ A * (‖q.2 - p₀‖ + ‖q.1 - x₀‖) := by
      nlinarith [le_max_left K_f K_p, le_max_right K_f K_p, norm_nonneg (q.2 - p₀),
        norm_nonneg (q.1 - x₀)]
    have hlt : A * (‖q.2 - p₀‖ + ‖q.1 - x₀‖) < 2 * ε / 3 :=
      (mul_lt_mul_of_pos_left (add_lt_add (hp_d.trans_le (min_le_right _ _))
        (hx_d.trans_le (min_le_right _ _))) hA).trans_eq (by field_simp [hA.ne']; ring)
    rw [Dynamics.hjbHamiltonian_apply, Dynamics.hjbHamiltonian_apply]
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  -- Step 2: Combine `r * s` with continuity of the Hamiltonian in `(x, p)`.
  rw [show (fun q : H × ℝ × H × (H →L[ℝ] H) ↦
      discountedHJBOperator f L Ω r q.1 q.2.1 q.2.2.1 q.2.2.2) =
      fun q ↦ r * q.2.1 + Dynamics.hjbHamiltonian (fun _ ↦ f) (fun _ ↦ L) Ω 0 q.1 q.2.2.1 from
    funext fun q ↦ discountedHJBOperator_apply f L Ω r q.1 q.2.1 q.2.2.1 q.2.2.2]
  exact (continuous_const.mul (continuous_fst.comp continuous_snd)).add (hH_cont.comp
    (continuous_fst.prodMk (continuous_fst.comp (continuous_snd.comp continuous_snd))))

/-- Uniform continuity of `discountedHJBOperator` in `(p, X)` uniformly in `x : H`, as required
by `Optimization.comparison_univ`. -/
theorem uniformContinuous_p_discountedHJBOperator {f : H → U → H} {L : H → U → ℝ} {Ω : Set U}
    (hΩ : Ω.Nonempty) (r : ℝ) {M_f M_L : ℝ}
    (hf_bdd : ∀ y : H, ∀ v ∈ Ω, ‖f y v‖ ≤ M_f) (hL_bdd : ∀ y : H, ∀ v ∈ Ω, |L y v| ≤ M_L) :
    ∀ R > 0, ∀ ε > 0, ∃ η > 0,
      ∀ (x : H) (s : ℝ) (p₁ p₂ : H) (X₁ X₂ : H →L[ℝ] H),
        |s| ≤ R → ‖p₁‖ ≤ R → ‖X₁‖ ≤ R → ‖p₁ - p₂‖ ≤ η → ‖X₁ - X₂‖ ≤ η →
        |discountedHJBOperator f L Ω r x s p₁ X₁ -
          discountedHJBOperator f L Ω r x s p₂ X₂| ≤ ε := by
  intro _ _ ε hε; obtain ⟨u₀, hu₀⟩ := id hΩ
  have hM_nn : 0 ≤ M_f := (norm_nonneg _).trans (hf_bdd 0 u₀ hu₀)
  refine ⟨ε / (M_f + 1), div_pos hε (by positivity), fun x s p₁ p₂ X₁ X₂ _ _ _ hp _ ↦ ?_⟩
  have hdiff : ∀ p q : H, Dynamics.hjbHamiltonian (fun _ ↦ f) (fun _ ↦ L) Ω 0 x p -
      Dynamics.hjbHamiltonian (fun _ ↦ f) (fun _ ↦ L) Ω 0 x q ≤ M_f * ‖p - q‖ := fun p q ↦ by
    refine sSup_image_sub_le hΩ ⟨‖q‖ * M_f + M_L, fun _ ⟨v, hv, h⟩ ↦ by
      subst h; linarith [(neg_le_abs (inner ℝ q (f x v))).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hf_bdd x v hv) (norm_nonneg _))),
        (abs_le.mp (hL_bdd x v hv)).1]⟩ fun v hv ↦ ?_
    rw [show (-inner ℝ p (f x v) - L x v) - (-inner ℝ q (f x v) - L x v) =
        inner ℝ (q - p) (f x v) by rw [inner_sub_left]; ring]
    calc inner ℝ (q - p) (f x v)
        ≤ ‖q - p‖ * ‖f x v‖ := real_inner_le_norm _ _
      _ ≤ ‖q - p‖ * M_f := mul_le_mul_of_nonneg_left (hf_bdd x v hv) (norm_nonneg _)
      _ = M_f * ‖p - q‖ := by rw [norm_sub_rev, mul_comm]
  simp only [discountedHJBOperator_apply, add_sub_add_left_eq_sub]
  have h1 := hdiff p₁ p₂; have h2 := hdiff p₂ p₁; rw [norm_sub_rev p₂ p₁] at h2
  have hbd : M_f * ‖p₁ - p₂‖ ≤ ε := (mul_le_mul_of_nonneg_left hp hM_nn).trans
    ((mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hε.le (by positivity))).trans_eq
      (mul_div_cancel₀ _ (by positivity)))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exp_mul_testFun_integral_identity [CompleteSpace H] {Ω : Set U} [TopologicalSpace U]
    {f : H → U → H} {x₀ : H} {x : ℝ → H} {u : ℝ → U}
    (hx : IsDiscountedTrajectory Ω f x₀ x u) (r : ℝ) {φ : H → ℝ} (hφ : ContDiff ℝ ⊤ φ)
    {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s ↦ Real.exp (-r * s) *
        (-r * φ (x s) + inner ℝ (∇ φ (x s)) (f (x s) (u s)))) volume 0 t ∧
      Real.exp (-r * t) * φ (x t) - φ x₀ =
        ∫ s in (0 : ℝ)..t, Real.exp (-r * s) *
          (-r * φ (x s) + inner ℝ (∇ φ (x s)) (f (x s) (u s))) := by
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-r * s)) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval
      ((Real.contDiff_exp (n := 1)).comp (contDiff_const.mul contDiff_id)).contDiffOn
  have hφx_ac : AbsolutelyContinuousOnInterval (fun s ↦ φ (x s)) 0 t :=
    (hx.absolutelyContinuousOnInterval ht).comp_of_contDiffAt fun _ _ ↦
      (hφ.of_le (by simp)).contDiffAt
  have hff' : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (fun τ ↦ Real.exp (-r * τ)) (-r * Real.exp (-r * s)) s :=
    Eventually.of_forall fun s _ ↦ by simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-r)).exp
  have hgg' : ∀ᵐ s, s ∈ uIoc 0 t →
      HasDerivAt (fun τ ↦ φ (x τ)) (inner ℝ (∇ φ (x s)) (f (x s) (u s))) s := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hx.ae_hasDerivAt ht)] with s hs hm
    have hfd : HasFDerivAt φ (toDual ℝ H (∇ φ (x s))) (x s) := by
      simpa only [toDual_gradient] using (hφ.differentiable (by simp) (x s)).hasFDerivAt
    simpa only [Function.comp_def, toDual_apply_apply] using
      hfd.comp_hasDerivAt s (hs (Ioc_subset_Icc_self (uIoc_of_le ht ▸ hm)))
  have hi₁ :=
    (hφx_ac.intervalIntegrable_of_ae_hasDerivAt hgg').continuousOn_mul hexp_ac.continuousOn
  have hi₂ :=
    (hexp_ac.intervalIntegrable_of_ae_hasDerivAt hff').mul_continuousOn hφx_ac.continuousOn
  have hibp := hexp_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hφx_ac hff' hgg'
  rw [hx.initial, mul_zero, Real.exp_zero, one_mul] at hibp
  have heq : (fun s ↦ (-r * Real.exp (-r * s)) * φ (x s) + Real.exp (-r * s) *
      inner ℝ (∇ φ (x s)) (f (x s) (u s))) = fun s ↦ Real.exp (-r * s) * (-r * φ (x s) +
      inner ℝ (∇ φ (x s)) (f (x s) (u s))) := funext fun _ ↦ by ring
  exact ⟨heq ▸ hi₂.add hi₁, by rw [← heq, intervalIntegral.integral_add hi₂ hi₁, hibp]; ring⟩

/-- **Bellman viscosity subsolution theorem**: for `0 < r`, `discountedValue Ω f L r` is a
viscosity subsolution of `discountedHJBOperator f L Ω r = 0` on any open set `Θ ⊆ H`. -/
theorem isViscositySubsolution_discountedValue [CompleteSpace H] [TopologicalSpace U]
    {Ω : Set U} (hΩ : Ω.Nonempty) {f : H → U → H} {L : H → U → ℝ} {r L_f M_f C_L M_L : ℝ}
    (hr : 0 < r) (hf_cont : Continuous (Function.uncurry f))
    (hL_cont : Continuous (Function.uncurry L)) (hL_f : 0 ≤ L_f)
    (hf_lip : ∀ a b : H, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f)
    (hL_lip : ∀ a b : H, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    (hL_bdd : ∀ y : H, ∀ v ∈ Ω, |L y v| ≤ M_L) {Θ : Set H} (hΘ : IsOpen Θ) :
    IsViscositySubsolution (discountedHJBOperator f L Ω r) Θ (discountedValue Ω f L r) := by
  have hF_cont := continuous_discountedHJBOperator hΩ r hL_f hf_lip hf_zero hL_lip
    fun v hv ↦ hL_bdd 0 v hv
  refine ((tfae_isViscositySubsolution hF_cont).out 1 2).mpr fun x₀ hx₀ φ hφ htouch ↦ ?_
  obtain ⟨_, hval, hnhds⟩ := TauCeti.PDE.touchesFromAboveOn_iff.mp htouch.touchesFromAboveOn
  rw [hΘ.nhdsWithin_eq hx₀] at hnhds
  simp only [discountedHJBOperator_apply, Dynamics.hjbHamiltonian_apply,
    ← le_neg_iff_add_nonpos_left]
  -- Step 1: Fix `u₀ ∈ Ω` and suppose for contradiction the Hamiltonian term exceeds `r * V(x₀)`.
  refine csSup_le (hΩ.image _) ?_; rintro _ ⟨u₀, hu₀, rfl⟩; by_contra hlt; push Not at hlt
  let g : H → ℝ := fun y ↦ L y u₀ - r * φ y + inner ℝ (∇ φ y) (f y u₀)
  have hg0 : g x₀ < 0 := by dsimp [g]; rw [← hval]; linarith
  have hg_cont : Continuous g := ((hL_cont.comp (continuous_id.prodMk continuous_const)).sub
    (continuous_const.mul hφ.continuous)).add ((hφ.continuous_gradient (by simp)).inner
      (hf_cont.comp (continuous_id.prodMk continuous_const)))
  -- Step 2: Follow the constant-control trajectory from `x₀` over a small horizon `[0, t]`.
  obtain ⟨x, hx, _⟩ := existsUnique_discountedTrajectory
    (IsInfiniteHorizonControl.const Ω hu₀) hf_cont hL_f hf_lip hf_zero x₀
  have hcont_x : ContinuousWithinAt x (Ici 0) 0 := hx.continuousOn_Ici 0 le_rfl
  have hx0_lim : Tendsto x (𝓝[Ici 0] 0) (𝓝 x₀) := by simpa only [hx.initial] using hcont_x.tendsto
  have hev2 : ∀ᶠ s in 𝓝[Ici (0 : ℝ)] 0, Real.exp (-r * s) * g (x s) < g x₀ / 2 :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousWithinAt).mul
      (hg_cont.continuousAt.comp_continuousWithinAt hcont_x)).tendsto
      (Iio_mem_nhds (by simp [hx.initial]; linarith : Real.exp (-r * 0) * g (x 0) < g x₀ / 2))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp ((hx0_lim.eventually hnhds).and hev2)
  set t : ℝ := min (δ / 2) 1; have ht_pos : 0 < t := lt_min (half_pos hδ) one_pos
  have hball : ∀ {s : ℝ}, 0 ≤ s → s ≤ t → s ∈ ball (0 : ℝ) δ := fun hs0 hst ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs0]
    exact hst.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have hV_xt := (hδ_sub ⟨hball ht_pos.le le_rfl, ht_pos.le⟩).1
  -- Step 3: Combine the DPP inequality with integration by parts on `exp (-r s) φ (x s)`.
  have hdpp := discountedValue_le_add_discountedValue hΩ hr ht_pos.le hf_cont hL_cont hL_f
    hf_lip hf_zero hL_bdd hx
  obtain ⟨hg_int, hid⟩ := exp_mul_testFun_integral_identity hx r hφ ht_pos.le
  have hL_int := intervalIntegrable_exp_mul_runningCost hr ht_pos.le hL_cont hL_bdd hx
  have hsum_eq : (fun s ↦ Real.exp (-r * s) * g (x s)) = fun s ↦ Real.exp (-r * s) * L (x s) u₀ +
      Real.exp (-r * s) * (-r * φ (x s) + inner ℝ (∇ φ (x s)) (f (x s) u₀)) :=
    funext fun s ↦ by dsimp [g]; ring
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-r * s) * g (x s) := by
    rw [hsum_eq, intervalIntegral.integral_add hL_int hg_int, ← hid]
    nlinarith [mul_le_mul_of_nonneg_left hV_xt (Real.exp_pos (-r * t)).le]
  have hlt_bd := intervalIntegral.integral_mono_on ht_pos.le (hsum_eq ▸ hL_int.add hg_int)
    (intervalIntegrable_const (c := g x₀ / 2)) fun s hs ↦ (hδ_sub ⟨hball hs.1 hs.2, hs.1⟩).2.le
  have hconst : (∫ _ in (0 : ℝ)..t, g x₀ / 2) = t * (g x₀ / 2) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]; ring
  nlinarith

/-- **Bellman viscosity supersolution theorem**: for `0 < r` and uniformly bounded drift
`‖f y v‖ ≤ M_f`, `discountedValue Ω f L r` is a viscosity supersolution of
`discountedHJBOperator f L Ω r = 0` on any open set `Θ ⊆ H`. -/
theorem isViscositySupersolution_discountedValue [CompleteSpace H] [TopologicalSpace U]
    {Ω : Set U} (hΩ : Ω.Nonempty) {f : H → U → H} {L : H → U → ℝ} {r L_f M_f C_L M_L : ℝ}
    (hr : 0 < r) (hf_cont : Continuous (Function.uncurry f))
    (hL_cont : Continuous (Function.uncurry L)) (hL_f : 0 ≤ L_f)
    (hf_lip : ∀ a b : H, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_bdd : ∀ y : H, ∀ v ∈ Ω, ‖f y v‖ ≤ M_f)
    (hL_lip : ∀ a b : H, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    (hL_bdd : ∀ y : H, ∀ v ∈ Ω, |L y v| ≤ M_L) {Θ : Set H} (hΘ : IsOpen Θ) :
    IsViscositySupersolution (discountedHJBOperator f L Ω r) Θ (discountedValue Ω f L r) := by
  have hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f := fun v hv ↦ hf_bdd 0 v hv
  have hF_cont := continuous_discountedHJBOperator hΩ r hL_f hf_lip hf_zero hL_lip
    fun v hv ↦ hL_bdd 0 v hv
  refine ((tfae_isViscositySupersolution hF_cont).out 1 2).mpr fun x₀ hx₀ φ hφ htouch ↦ ?_
  -- Step 1: Assume `F(x₀, V(x₀), ∇φ(x₀), D²φ(x₀)) = -2ε < 0` and localize on `ball x₀ δ`.
  by_contra hlt; push Not at hlt
  set ε : ℝ := -(discountedHJBOperator f L Ω r x₀ (discountedValue Ω f L r x₀) (∇ φ x₀)
    (TauCeti.hessianOperator φ x₀)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨_, hval, hnhds_V⟩ := TauCeti.PDE.touchesFromBelowOn_iff.mp htouch.touchesFromBelowOn
  rw [hΘ.nhdsWithin_eq hx₀] at hnhds_V; obtain ⟨u₀, hu₀⟩ := id hΩ
  have hM_nn : 0 ≤ M_f := (norm_nonneg _).trans (hf_bdd 0 u₀ hu₀)
  have hpt_bd : ∀ v ∈ Ω, 2 * ε ≤ L x₀ v - r * φ x₀ + inner ℝ (∇ φ x₀) (f x₀ v) := fun v hv ↦ by
    have hle_sup := le_csSup (bddAbove_hjbHamiltonian_image hf_lip hf_zero hL_lip
      (fun w hw ↦ hL_bdd 0 w hw) x₀ (∇ φ x₀)) ⟨v, hv, rfl⟩
    have hF_eq : discountedHJBOperator f L Ω r x₀ (discountedValue Ω f L r x₀) (∇ φ x₀)
        (TauCeti.hessianOperator φ x₀) = -2 * ε := by dsimp [ε]; ring
    simp only [discountedHJBOperator_apply, Dynamics.hjbHamiltonian_apply, hval] at hF_eq; linarith
  let err : H → ℝ := fun y ↦ r * |φ y - φ x₀| + M_f * ‖∇ φ y - ∇ φ x₀‖ +
    (C_L + ‖∇ φ x₀‖ * L_f) * ‖y - x₀‖
  have herr_ev : ∀ᶠ y in 𝓝 x₀, err y ≤ ε :=
    ((((continuous_const.mul (hφ.continuous.sub continuous_const).abs).add
      (continuous_const.mul ((hφ.continuous_gradient (by simp)).sub continuous_const).norm)).add
      (continuous_const.mul (continuous_id.sub continuous_const).norm)).continuousAt.eventually
      (Iio_mem_nhds (by simp [err, hε] : err x₀ < ε))).mono fun _ hy ↦ hy.le
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hnhds_V.and herr_ev)
  -- Step 2: Choose `t > 0` small enough that trajectories stay in `ball x₀ δ` and `e^{-r s} ≥ 1/2`,
  -- then pick a `(t * ε / 4)`-optimal trajectory for the DPP at horizon `t`.
  set t : ℝ := min (δ / (2 * (M_f + 1))) (Real.log 2 / (2 * r))
  have ht_pos : 0 < t :=
    lt_min (div_pos hδ (by positivity)) (div_pos (Real.log_pos one_lt_two) (by positivity))
  have hdpp := discountedValue_eq_dpp hΩ hr ht_pos.le hf_cont hL_cont hL_f hf_lip hf_zero hL_bdd x₀
  obtain ⟨x_ref, hx_ref, _⟩ := existsUnique_discountedTrajectory
    (IsInfiniteHorizonControl.const Ω hu₀) hf_cont hL_f hf_lip hf_zero x₀
  obtain ⟨c, ⟨x, u, hx, rfl⟩, hc_lt⟩ := exists_lt_of_csInf_lt
    (⟨_, x_ref, _, hx_ref, rfl⟩ : { c : ℝ | ∃ x u, IsDiscountedTrajectory Ω f x₀ x u ∧
      c = (∫ s in (0 : ℝ)..t, Real.exp (-r * s) * L (x s) (u s)) +
        Real.exp (-r * t) * discountedValue Ω f L r (x t) }.Nonempty)
    (b := discountedValue Ω f L r x₀ + t * ε / 4) (by rw [← hdpp]; linarith [mul_pos ht_pos hε])
  have hx_ball : ∀ s ∈ Icc (0 : ℝ) t, x s ∈ ball x₀ δ := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖x s - x₀‖ ≤ (M_f + 1) * (δ / (2 * (M_f + 1))) :=
      (norm_discountedTrajectory_sub_initial_le hx hf_bdd hs.1).trans
        ((mul_le_mul_of_nonneg_left (hs.2.trans (min_le_left _ _)) hM_nn).trans
          (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ.le (by positivity))))
    rw [show (M_f + 1) * (δ / (2 * (M_f + 1))) = δ / 2 by field_simp] at h1
    exact h1.trans_lt (half_lt_self hδ)
  -- Step 3: Compare upper and lower bounds for the discounted integral along `(x, u)` on `[0, t]`.
  obtain ⟨hg_int, hid⟩ := exp_mul_testFun_integral_identity hx r hφ ht_pos.le
  have hL_int := intervalIntegrable_exp_mul_runningCost hr ht_pos.le hL_cont hL_bdd hx
  have hsum_eq : (fun s ↦ Real.exp (-r * s) * (L (x s) (u s) - r * φ (x s) +
      inner ℝ (∇ φ (x s)) (f (x s) (u s)))) = fun s ↦ Real.exp (-r * s) * L (x s) (u s) +
      Real.exp (-r * s) * (-r * φ (x s) + inner ℝ (∇ φ (x s)) (f (x s) (u s))) :=
    funext fun s ↦ by ring
  have hint_lt : (∫ s in (0 : ℝ)..t, Real.exp (-r * s) * (L (x s) (u s) - r * φ (x s) +
      inner ℝ (∇ φ (x s)) (f (x s) (u s)))) < t * ε / 4 := by
    rw [hsum_eq, intervalIntegral.integral_add hL_int hg_int, ← hid]
    linarith [mul_le_mul_of_nonneg_left (hδ_ball (hx_ball t ⟨ht_pos.le, le_rfl⟩)).1
      (Real.exp_pos (-r * t)).le]
  have hint_lb : t * (ε / 2) ≤ ∫ s in (0 : ℝ)..t, Real.exp (-r * s) *
      (L (x s) (u s) - r * φ (x s) + inner ℝ (∇ φ (x s)) (f (x s) (u s))) := by
    rw [← show (∫ _ in (0 : ℝ)..t, (1 / 2 : ℝ) * ε) = t * (ε / 2) by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring, hsum_eq]
    refine intervalIntegral.integral_mono_on ht_pos.le intervalIntegrable_const (hL_int.add hg_int)
      fun s hs ↦ ?_
    have herr_s := (hδ_ball (hx_ball s hs)).2
    have hlb_s : ε ≤ L (x s) (u s) - r * φ (x s) + inner ℝ (∇ φ (x s)) (f (x s) (u s)) := by
      have hu := hx.isInfiniteHorizonControl.mem hs.1
      have hd1 := (abs_le.mp (norm_sub_rev (x s) x₀ ▸ hL_lip x₀ (x s) (u s) hu)).2
      have hd2 : r * φ (x s) - r * φ x₀ ≤ r * |φ (x s) - φ x₀| :=
        (abs_le.mp (by rw [← mul_sub, abs_mul, abs_of_pos hr])).2
      have hd3 : inner ℝ (∇ φ x₀) (f x₀ (u s)) - inner ℝ (∇ φ (x s)) (f (x s) (u s)) ≤
          M_f * ‖∇ φ (x s) - ∇ φ x₀‖ + ‖∇ φ x₀‖ * L_f * ‖x s - x₀‖ := by
        rw [show inner ℝ (∇ φ x₀) (f x₀ (u s)) - inner ℝ (∇ φ (x s)) (f (x s) (u s)) =
            inner ℝ (∇ φ x₀ - ∇ φ (x s)) (f (x s) (u s)) +
              inner ℝ (∇ φ x₀) (f x₀ (u s) - f (x s) (u s)) by
          rw [inner_sub_left, inner_sub_right]; ring]
        refine add_le_add ((real_inner_le_norm _ _).trans ?_) ((real_inner_le_norm _ _).trans ?_)
        · rw [norm_sub_rev, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf_bdd _ _ hu) (norm_nonneg _)
        · simpa [norm_sub_rev, mul_assoc] using
            mul_le_mul_of_nonneg_left (hf_lip _ _ _ hu) (norm_nonneg _)
      have hbase := hpt_bd (u s) hu; dsimp only [err] at herr_s; linarith
    have hexp_lb : (1 / 2 : ℝ) ≤ Real.exp (-r * s) := by
      have hrs : r * s ≤ Real.log 2 :=
        (mul_le_mul_of_nonneg_left (hs.2.trans (min_le_right _ _)) hr.le).trans_eq
          (by field_simp [hr.ne']) |>.trans (half_le_self (Real.log_pos one_lt_two).le)
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (by
        simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hrs)
    exact (mul_le_mul hexp_lb hlb_s hε.le (Real.exp_pos _).le).trans_eq (by ring)
  linarith [mul_pos ht_pos hε]

/-- **Bellman HJB viscosity characterization**: under bounded Lipschitz dynamics and running cost
and `r > 0`, `discountedValue Ω f L r` is a viscosity solution of `discountedHJBOperator f L Ω r`
on any open set `Θ ⊆ H`. -/
theorem isViscositySolution_discountedValue [CompleteSpace H] [TopologicalSpace U]
    {Ω : Set U} (hΩ : Ω.Nonempty) {f : H → U → H} {L : H → U → ℝ} {r L_f M_f C_L M_L : ℝ}
    (hr : 0 < r) (hf_cont : Continuous (Function.uncurry f))
    (hL_cont : Continuous (Function.uncurry L)) (hL_f : 0 ≤ L_f)
    (hf_lip : ∀ a b : H, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_bdd : ∀ y : H, ∀ v ∈ Ω, ‖f y v‖ ≤ M_f)
    (hL_lip : ∀ a b : H, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    (hL_bdd : ∀ y : H, ∀ v ∈ Ω, |L y v| ≤ M_L) {Θ : Set H} (hΘ : IsOpen Θ) :
    IsViscositySolution (discountedHJBOperator f L Ω r) Θ (discountedValue Ω f L r) :=
  isViscositySolution_iff.mpr
    ⟨isViscositySubsolution_discountedValue hΩ hr hf_cont hL_cont hL_f hf_lip
        (fun v hv ↦ hf_bdd 0 v hv) hL_lip hL_bdd hΘ,
      isViscositySupersolution_discountedValue hΩ hr hf_cont hL_cont hL_f hf_lip hf_bdd
        hL_lip hL_bdd hΘ⟩

/-- **Viscosity HJB uniqueness theorem**: on a finite-dimensional real inner product space `H`,
any bounded uniformly continuous viscosity solution `W` of `discountedHJBOperator f L Ω r = 0` on
all of `H` coincides identically with `discountedValue Ω f L r`. -/
theorem eq_discountedValue_of_isViscositySolution [FiniteDimensional ℝ H] [TopologicalSpace U]
    {Ω : Set U} (hΩ : Ω.Nonempty) {f : H → U → H} {L : H → U → ℝ} {r L_f M_f C_L M_L : ℝ}
    (hr : 0 < r) (hf_cont : Continuous (Function.uncurry f))
    (hL_cont : Continuous (Function.uncurry L)) (hL_f : 0 ≤ L_f)
    (hf_lip : ∀ a b : H, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ L_f * ‖a - b‖)
    (hf_bdd : ∀ y : H, ∀ v ∈ Ω, ‖f y v‖ ≤ M_f) (hC_L : 0 ≤ C_L)
    (hL_lip : ∀ a b : H, ∀ v ∈ Ω, |L a v - L b v| ≤ C_L * ‖a - b‖)
    (hL_bdd : ∀ y : H, ∀ v ∈ Ω, |L y v| ≤ M_L)
    {W : H → ℝ} (hW_unif : UniformContinuous W) (hW_bdd : ∃ M : ℝ, ∀ x : H, |W x| ≤ M)
    (hW_sol : IsViscositySolution (discountedHJBOperator f L Ω r) Set.univ W) :
    W = discountedValue Ω f L r := by
  have hf_zero : ∀ v ∈ Ω, ‖f 0 v‖ ≤ M_f := fun v hv ↦ hf_bdd 0 v hv
  have hV_unif := uniformContinuous_discountedValue hΩ hr hf_cont hL_cont hL_f hf_lip hf_zero
    hC_L hL_lip hL_bdd
  have hV_bdd : ∃ M : ℝ, ∀ x : H, |discountedValue Ω f L r x| ≤ M :=
    ⟨M_L / r, fun x ↦ abs_discountedValue_le hΩ hr hf_cont hL_cont hL_f hf_lip hf_zero hL_bdd x⟩
  have hV_sol := isViscositySolution_discountedValue hΩ hr hf_cont hL_cont hL_f hf_lip hf_bdd
    hL_lip hL_bdd isOpen_univ
  have hcmp : ∀ {W₁ W₂ : H → ℝ}, UniformContinuous W₁ → UniformContinuous W₂ →
      (∃ M : ℝ, ∀ x : H, |W₁ x| ≤ M) → (∃ M : ℝ, ∀ x : H, |W₂ x| ≤ M) →
      IsViscositySubsolution (discountedHJBOperator f L Ω r) Set.univ W₁ →
      IsViscositySupersolution (discountedHJBOperator f L Ω r) Set.univ W₂ →
      ∀ x : H, W₁ x ≤ W₂ x := fun hu₁ hu₂ hb₁ hb₂ hs₁ hs₂ ↦
    comparison_univ (continuous_discountedHJBOperator hΩ r hL_f hf_lip hf_zero hL_lip
        fun v hv ↦ hL_bdd 0 v hv)
      hr (fun x _ _ p X h ↦ discountedHJBOperator_proper f L Ω r x h p X)
      (((continuous_const.mul continuous_id).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).mono_right (by simp))
      (isCILStructuralModulus_discountedHJBOperator hΩ r hf_lip hf_zero hL_lip
        fun v hv ↦ hL_bdd 0 v hv)
      (uniformContinuous_p_discountedHJBOperator hΩ r hf_bdd hL_bdd)
      hu₁ hu₂ hb₁ hb₂ hs₁ hs₂
  exact funext fun x ↦ le_antisymm
    (hcmp hW_unif hV_unif hW_bdd hV_bdd
      (isViscositySolution_iff.mp hW_sol).1 (isViscositySolution_iff.mp hV_sol).2 x)
    (hcmp hV_unif hW_unif hV_bdd hW_bdd
      (isViscositySolution_iff.mp hV_sol).1 (isViscositySolution_iff.mp hW_sol).2 x)

end DiscountedHJB

section Witnesses

private lemma discountedHJBOperator_1d_eikonal (L : ℝ → ℝ → ℝ) (r x s p : ℝ) (X : ℝ →L[ℝ] ℝ)
    (hL : ∀ u ∈ Icc (-1 : ℝ) 1, L x u = L x 0) :
    discountedHJBOperator (fun _ u ↦ u) L (Icc (-1 : ℝ) 1) r x s p X = r * s + |p| - L x 0 := by
  rw [discountedHJBOperator_apply, Dynamics.hjbHamiltonian_apply]
  have hpt : ∀ u ∈ Icc (-1 : ℝ) 1, -inner ℝ p u - L x u ≤ |p| - L x 0 := fun u hu ↦ by
    rw [RCLike.inner_apply, conj_trivial, hL u hu]
    have hin : -(u * p) ≤ |p| := (le_abs_self _).trans <| by
      rw [abs_neg, abs_mul]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr hu) (abs_nonneg p)).trans_eq (one_mul _)
    linarith
  have him : sSup ((fun u : ℝ ↦ -inner ℝ p u - L x u) '' Icc (-1 : ℝ) 1) = |p| - L x 0 := by
    refine le_antisymm
      (csSup_le ⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ fun _ ⟨u, hu, h⟩ ↦ h ▸ hpt u hu)
      (le_csSup ⟨|p| - L x 0, fun _ ⟨u, hu, h⟩ ↦ h ▸ hpt u hu⟩
        ⟨if 0 ≤ p then (-1 : ℝ) else 1, by split_ifs <;> norm_num, ?_⟩)
    dsimp only; split_ifs with hp
    · rw [hL (-1) ⟨by norm_num, by norm_num⟩, RCLike.inner_apply, conj_trivial, abs_of_nonneg hp]
      ring
    · rw [hL 1 ⟨by norm_num, by norm_num⟩, RCLike.inner_apply, conj_trivial,
        abs_of_neg (not_le.mp hp)]; ring
  linarith

private lemma continuous_1d_eikonal_op (c r : ℝ) :
    Continuous (fun q : ℝ × ℝ × ℝ × (ℝ →L[ℝ] ℝ) ↦
      discountedHJBOperator (fun (_ u : ℝ) ↦ u) (fun _ _ ↦ c) (Icc (-1 : ℝ) 1)
        r q.1 q.2.1 q.2.2.1 q.2.2.2) :=
  continuous_discountedHJBOperator (Ω := Icc (-1 : ℝ) 1) ⟨0, by norm_num, by norm_num⟩ r
    (L_f := 0) (M_f := 1) (C_L := 0) (M_L := |c|) le_rfl
    (fun _ _ _ _ ↦ by simp) (fun v hv ↦ by simpa [Real.norm_eq_abs, abs_le] using hv)
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ le_rfl)

private lemma eikonal_abs_exp_touch_bounds {φ : ℝ → ℝ} {x₀ : ℝ} (hφ : ContDiffAt ℝ 2 φ x₀) :
    let u_sol : ℝ → ℝ := fun x ↦ 1 - Real.exp (|x| - 1)
    (u_sol x₀ = φ x₀ → (∀ᶠ y in 𝓝 x₀, u_sol y ≤ φ y) → |deriv φ x₀| ≤ Real.exp (|x₀| - 1)) ∧
    (u_sol x₀ = φ x₀ → (∀ᶠ y in 𝓝 x₀, φ y ≤ u_sol y) → Real.exp (|x₀| - 1) ≤ |deriv φ x₀|) := by
  intro u_sol
  let ur : ℝ → ℝ := fun x ↦ 1 - Real.exp (x - 1)
  let ul : ℝ → ℝ := fun x ↦ 1 - Real.exp (-x - 1)
  have hur : HasDerivAt ur (-Real.exp (x₀ - 1)) x₀ := by
    simpa using ((hasDerivAt_id x₀).sub_const 1).exp.const_sub 1
  have hul : HasDerivAt ul (Real.exp (-x₀ - 1)) x₀ := by
    simpa using ((hasDerivAt_id x₀).neg.sub_const 1).exp.const_sub 1
  have hφd : HasDerivAt φ (deriv φ x₀) x₀ := (hφ.differentiableAt (by simp)).hasDerivAt
  have hsl_r : ∀ {g₁ g₂ : ℝ → ℝ} {d₁ d₂ : ℝ}, HasDerivAt g₁ d₁ x₀ → HasDerivAt g₂ d₂ x₀ →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), g₁ (x₀ + t) - g₁ x₀ ≤ g₂ (x₀ + t) - g₂ x₀) → d₁ ≤ d₂ := by
    intro _ _ _ _ h1 h2 hev
    refine le_of_tendsto_of_tendsto h1.tendsto_slope_zero_right h2.tendsto_slope_zero_right ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht hp
    simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (mem_Ioi.mp hp).le)
  have hsl_l : ∀ {g₁ g₂ : ℝ → ℝ} {d₁ d₂ : ℝ}, HasDerivAt g₁ d₁ x₀ → HasDerivAt g₂ d₂ x₀ →
      (∀ᶠ t in 𝓝[<] (0 : ℝ), g₁ (x₀ + t) - g₁ x₀ ≤ g₂ (x₀ + t) - g₂ x₀) → d₂ ≤ d₁ := by
    intro _ _ _ _ h1 h2 hev
    refine le_of_tendsto_of_tendsto h2.tendsto_slope_zero_left h1.tendsto_slope_zero_left ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht hn
    simpa [smul_eq_mul] using mul_le_mul_of_nonpos_left ht (inv_nonpos.mpr (mem_Iio.mp hn).le)
  have hcomp : ∀ s : Set ℝ, Tendsto (fun t : ℝ ↦ x₀ + t) (𝓝[s] 0) (𝓝 x₀) := fun s ↦ by
    simpa only [add_zero] using
      ((continuous_const_add x₀).continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[s] (0 : ℝ) ≤ 𝓝 0)
  have hne0 : ∀ {d : ℝ}, HasDerivAt u_sol d x₀ →
      ((∀ᶠ y in 𝓝 x₀, u_sol y ≤ φ y) ∨ (∀ᶠ y in 𝓝 x₀, φ y ≤ u_sol y)) →
      u_sol x₀ = φ x₀ → deriv φ x₀ = d := fun hud hdir _ ↦ by
    rcases hdir with h | h
    · exact le_antisymm
        (hsl_l hud hφd (by filter_upwards [(hcomp _).eventually h] with t ht; linarith))
        (hsl_r hud hφd (by filter_upwards [(hcomp _).eventually h] with t ht; linarith))
    · exact le_antisymm
        (hsl_r hφd hud (by filter_upwards [(hcomp _).eventually h] with t ht; linarith))
        (hsl_l hφd hud (by filter_upwards [(hcomp _).eventually h] with t ht; linarith))
  have hu_neg : x₀ < 0 → HasDerivAt u_sol (Real.exp (-x₀ - 1)) x₀ := fun hx ↦
    hul.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hx)
      fun y hy ↦ by simp [u_sol, ul, abs_of_neg (mem_Iio.mp hy)])
  have hu_pos : 0 < x₀ → HasDerivAt u_sol (-Real.exp (x₀ - 1)) x₀ := fun hx ↦
    hur.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx)
      fun y hy ↦ by simp [u_sol, ur, abs_of_pos (mem_Ioi.mp hy)])
  refine ⟨fun heq hnhds ↦ ?_, fun heq hnhds ↦ ?_⟩ <;> rcases lt_trichotomy x₀ 0 with hx | rfl | hx
  · rw [hne0 (hu_neg hx) (Or.inl hnhds) heq, abs_of_pos (Real.exp_pos _), abs_of_neg hx]
  · have hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), ur (0 + t) - ur 0 ≤ φ (0 + t) - φ 0 := by
      filter_upwards [(hcomp _).eventually hnhds, self_mem_nhdsWithin] with t ht hp
      simp only [u_sol, ur, zero_add, abs_of_pos (mem_Ioi.mp hp), abs_zero] at heq ht ⊢; linarith
    have hl : ∀ᶠ t in 𝓝[<] (0 : ℝ), ul (0 + t) - ul 0 ≤ φ (0 + t) - φ 0 := by
      filter_upwards [(hcomp _).eventually hnhds, self_mem_nhdsWithin] with t ht hn
      simp only [u_sol, ul, zero_add, abs_of_neg (mem_Iio.mp hn), abs_zero, neg_zero] at heq ht ⊢
      linarith
    simpa using abs_le.mpr ⟨by simpa using hsl_r hur hφd hr, by simpa using hsl_l hul hφd hl⟩
  · rw [hne0 (hu_pos hx) (Or.inl hnhds) heq, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg hx.le]
  · rw [hne0 (hu_neg hx) (Or.inr hnhds) heq, abs_of_pos (Real.exp_pos _), abs_of_neg hx]
  · have hr : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (0 + t) - φ 0 ≤ ur (0 + t) - ur 0 := by
      filter_upwards [(hcomp _).eventually hnhds, self_mem_nhdsWithin] with t ht hp
      simp only [u_sol, ur, zero_add, abs_of_pos (mem_Ioi.mp hp), abs_zero] at heq ht ⊢; linarith
    have hl : ∀ᶠ t in 𝓝[<] (0 : ℝ), φ (0 + t) - φ 0 ≤ ul (0 + t) - ul 0 := by
      filter_upwards [(hcomp _).eventually hnhds, self_mem_nhdsWithin] with t ht hn
      simp only [u_sol, ul, zero_add, abs_of_neg (mem_Iio.mp hn), abs_zero, neg_zero] at heq ht ⊢
      linarith
    have h1 := hsl_r hφd hur hr; have h2 := hsl_l hφd hul hl
    simp only [zero_sub, neg_zero] at h1 h2; exfalso; linarith [Real.exp_pos (-1 : ℝ)]
  · rw [hne0 (hu_pos hx) (Or.inr hnhds) heq, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg hx.le]

/-- **Non-constant 1D discounted control witness**: for `Ω = [-1, 1]`, `f(x, u) = u`,
`L(x, u) = 1 - (1 + x^2)⁻¹`, and `r = 1`, `V` satisfies `V 0 = 0`, `0 < (1 - exp (-1)) / 2 ≤ V 2`,
global `1`-Lipschitz continuity, the HJB PDE on `ℝ`, and whole-space comparison uniqueness. -/
theorem discountedControl_witness_real :
    let Ω : Set ℝ := Icc (-1 : ℝ) 1
    let f : ℝ → ℝ → ℝ := fun _ u ↦ u
    let L : ℝ → ℝ → ℝ := fun x _ ↦ 1 - (1 + x ^ 2)⁻¹
    let V : ℝ → ℝ := discountedValue Ω f L 1
    V 0 = 0 ∧ (1 - Real.exp (-1)) / 2 ≤ V 2 ∧ (0 : ℝ) < V 2 ∧
      (∀ x y : ℝ, |V x - V y| ≤ ‖x - y‖) ∧
      IsViscositySolution (discountedHJBOperator f L Ω 1) Set.univ V ∧
      ∀ W : ℝ → ℝ, UniformContinuous W → (∃ M : ℝ, ∀ x : ℝ, |W x| ≤ M) →
        IsViscositySolution (discountedHJBOperator f L Ω 1) Set.univ W → W = V := by
  intro Ω f L V
  have h0_mem : (0 : ℝ) ∈ Ω := ⟨by norm_num, by norm_num⟩; have hΩ : Ω.Nonempty := ⟨0, h0_mem⟩
  have hL_cont : Continuous (Function.uncurry L) := continuous_const.sub
    ((continuous_const.add (continuous_fst.pow 2)).inv₀ fun q : ℝ × ℝ ↦
      (show (0 : ℝ) < 1 + q.1 ^ 2 by positivity).ne')
  have hf_lip : ∀ a b : ℝ, ∀ v ∈ Ω, ‖f a v - f b v‖ ≤ 0 * ‖a - b‖ := fun _ _ _ _ ↦ by simp [f]
  have hf_bdd : ∀ y : ℝ, ∀ v ∈ Ω, ‖f y v‖ ≤ 1 := fun _ _ hv ↦ by
    simpa [Real.norm_eq_abs, abs_le, Ω] using hv
  have hL_nn : ∀ x v : ℝ, 0 ≤ L x v := fun x _ ↦
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [sq_nonneg x]))
  have hL_bdd : ∀ y : ℝ, ∀ v ∈ Ω, |L y v| ≤ 1 := fun y v _ ↦
    abs_le.mpr ⟨by linarith [hL_nn y v], sub_le_self 1 (inv_nonneg.mpr (by positivity))⟩
  have hL_lip : ∀ a b : ℝ, ∀ v ∈ Ω, |L a v - L b v| ≤ 1 * ‖a - b‖ := fun a b _ _ ↦ by
    have ha : 0 < 1 + a ^ 2 := by positivity
    have hb : 0 < 1 + b ^ 2 := by positivity
    have hab : |a + b| ≤ (1 + a ^ 2) * (1 + b ^ 2) := (abs_add_le a b).trans <| by
      nlinarith [sq_nonneg (|a| - 1), sq_abs a, sq_nonneg (|b| - 1), sq_abs b]
    rw [show L a 0 - L b 0 = (a - b) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) by
        dsimp only [L]; field_simp [ha.ne', hb.ne']; ring,
      abs_div, abs_mul, abs_of_pos (mul_pos ha hb), Real.norm_eq_abs, one_mul]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab (abs_nonneg _))
      (mul_pos ha hb).le).trans_eq (mul_div_cancel_right₀ _ (mul_pos ha hb).ne')
  have hx0 : IsDiscountedTrajectory Ω f 0 (fun _ ↦ 0) (fun _ ↦ 0) :=
    isDiscountedTrajectory_iff.mpr ⟨IsInfiniteHorizonControl.const Ω h0_mem, rfl, fun T hT ↦ by
      have hc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT (x := fun _ ↦ (0 : ℝ)) (g := fun _ ↦ (0 : ℝ))
        (integrableOn_const (hs := measure_Icc_lt_top.ne))).mpr fun _ _ ↦ by simp
      exact ⟨hc.1, intervalIntegrable_const (c := (0 : ℝ)), by simpa [f] using hc.2⟩⟩
  have hV0 : V 0 = 0 := le_antisymm
    ((discountedValue_le_of_isDiscountedTrajectory zero_lt_one hL_cont hL_bdd hx0).trans_eq
      (by simp [L]))
    (show 0 ≤ V 0 from by
      rw [show V 0 = discountedValue Ω f L 1 0 from rfl, discountedValue_apply]
      exact le_csInf ⟨_, _, _, hx0, rfl⟩ fun _ ⟨x, u, _, hJ⟩ ↦
        hJ ▸ continuousDiscountedCost_apply L 1 x u ▸ setIntegral_nonneg
          measurableSet_Ici fun t _ ↦ mul_nonneg (Real.exp_pos _).le (hL_nn (x t) (u t)))
  obtain ⟨x2_ref, hx2_ref, _⟩ := existsUnique_discountedTrajectory
    (IsInfiniteHorizonControl.const Ω h0_mem) continuous_snd le_rfl hf_lip
    (fun v hv ↦ hf_bdd 0 v hv) 2
  have hV2_lb : (1 - Real.exp (-1)) / 2 ≤ V 2 := by
    dsimp only [V]; rw [discountedValue_apply]
    refine le_csInf ⟨_, x2_ref, _, hx2_ref, rfl⟩ fun _ ⟨x, u, hx, hJ⟩ ↦ ?_; subst hJ
    have hsplit := discountedCost_eq_add_tail zero_lt_one hL_cont hL_bdd hx zero_le_one
    have htail_nn :
        0 ≤ continuousDiscountedCost L 1 (fun τ ↦ x (1 + τ)) (fun τ ↦ u (1 + τ)) :=
      continuousDiscountedCost_apply L 1 _ _ ▸ setIntegral_nonneg measurableSet_Ici fun t _ ↦
        mul_nonneg (Real.exp_pos _).le (hL_nn (x (1 + t)) 0)
    have h01 : (1 - Real.exp (-1)) / 2 = ∫ s in (0 : ℝ)..1, Real.exp (-1 * s) * (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_mul_const, TauCeti.integral_exp_mul (by norm_num),
        mul_zero, Real.exp_zero]; norm_num; ring
    have h01_lb : ∫ s in (0 : ℝ)..1, Real.exp (-1 * s) * (1 / 2 : ℝ) ≤
        ∫ s in (0 : ℝ)..1, Real.exp (-1 * s) * L (x s) (u s) := by
      refine intervalIntegral.integral_mono_on zero_le_one (((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).mul continuous_const).intervalIntegrable 0 1)
        (intervalIntegrable_exp_mul_runningCost zero_lt_one zero_le_one hL_cont hL_bdd hx)
        fun s hs ↦ ?_
      have hb := norm_discountedTrajectory_sub_initial_le hx hf_bdd hs.1
      rw [Real.norm_eq_abs, abs_le] at hb; have hxs : 1 ≤ x s := by linarith [hs.2]
      have hinv : (1 + x s ^ 2)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]; norm_num; nlinarith
      exact mul_le_mul_of_nonneg_left (by dsimp only [L]; linarith) (Real.exp_pos _).le
    nlinarith [Real.exp_pos (-1 * (1 : ℝ))]
  refine ⟨hV0, hV2_lb, lt_of_lt_of_le (div_pos (sub_pos.mpr
      (Real.exp_lt_one_iff.mpr (by norm_num))) two_pos) hV2_lb, fun x y ↦ ?_,
    isViscositySolution_discountedValue hΩ zero_lt_one continuous_snd hL_cont le_rfl hf_lip hf_bdd
      hL_lip hL_bdd isOpen_univ,
    fun W hW_u hW_b hW_s ↦ eq_discountedValue_of_isViscositySolution hΩ zero_lt_one continuous_snd
      hL_cont le_rfl hf_lip hf_bdd zero_le_one hL_lip hL_bdd hW_u hW_b hW_s⟩
  simpa only [Real.norm_eq_abs] using (lipschitz_discountedValue_of_gt hΩ le_rfl zero_lt_one
    continuous_snd hL_cont hf_lip (fun v hv ↦ hf_bdd 0 v hv) zero_le_one hL_lip hL_bdd x y
    ).trans_eq (by simp)

/-- **1D discounted eikonal Dirichlet witness**: on `Θ = (-1, 1)`, `u_sol(x) = 1 - exp (|x| - 1)`
is continuous on `[-1, 1]`, vanishes on `{±1}`, is a viscosity solution of `u + |u'| - 1 = 0` on
`(-1, 1)` (including the upward peak at `0`), and is unique by `comparison_bounded`. -/
theorem discountedEikonal_dirichlet_witness_real :
    let Θ : Set ℝ := Metric.ball (0 : ℝ) 1
    let F : ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ) → ℝ :=
      discountedHJBOperator (fun (_ u : ℝ) ↦ u) (fun (_ _ : ℝ) ↦ (1 : ℝ)) (Icc (-1 : ℝ) 1) 1
    let u_sol : ℝ → ℝ := fun x ↦ 1 - Real.exp (|x| - 1)
    ContinuousOn u_sol (closure Θ) ∧ IsViscositySolution F Θ u_sol ∧
      EqOn u_sol 0 (frontier Θ) ∧ ∀ v : ℝ → ℝ, ContinuousOn v (closure Θ) →
        IsViscositySolution F Θ v → EqOn v 0 (frontier Θ) → EqOn v u_sol (closure Θ) := by
  intro Θ F u_sol
  have hF_eq : ∀ x s p X, F x s p X = s + |p| - 1 := fun x s p X ↦ by
    simpa [F] using discountedHJBOperator_1d_eikonal (fun _ _ ↦ 1) 1 x s p X fun _ _ ↦ rfl
  have hu_cont : Continuous u_sol :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_abs.sub continuous_const))
  have hbd : EqOn u_sol 0 (frontier Θ) := fun x hx ↦ by
    have hs : x ∈ sphere (0 : ℝ) 1 := by simpa [Θ, frontier_ball (0 : ℝ) one_ne_zero] using hx
    simp [u_sol, show |x| = 1 by simpa [Metric.mem_sphere, Real.dist_eq] using hs]
  have hsol : IsViscositySolution F Θ u_sol := isViscositySolution_iff.mpr
    ⟨isViscositySubsolution_iff.mpr fun x₀ hx₀ φ hφ htouch ↦ by
        obtain ⟨_, hval, hnhds⟩ := TauCeti.PDE.touchesFromAboveOn_iff.mp htouch
        have hderiv := (eikonal_abs_exp_touch_bounds hφ).1 hval
          (isOpen_ball.nhdsWithin_eq hx₀ ▸ hnhds)
        rw [hF_eq, gradient_eq_deriv']; dsimp only [u_sol]; linarith,
      isViscositySupersolution_iff.mpr fun x₀ hx₀ φ hφ htouch ↦ by
        obtain ⟨_, hval, hnhds⟩ := TauCeti.PDE.touchesFromBelowOn_iff.mp htouch
        have hderiv := (eikonal_abs_exp_touch_bounds hφ).2 hval
          (isOpen_ball.nhdsWithin_eq hx₀ ▸ hnhds)
        rw [hF_eq, gradient_eq_deriv']; dsimp only [u_sol]; linarith⟩
  have hF_cil : IsCILStructuralModulus F Θ (fun _ ↦ 0) :=
    isCILStructuralModulus_of_firstOrder (isDegenerateEllipticPDE_discountedHJBOperator _ _ _ _)
      fun _ _ _ _ _ _ _ p _ _ _ ↦ by simp only [hF_eq, sub_self, le_rfl]
  have hcmp : ∀ {w₁ w₂ : ℝ → ℝ}, ContinuousOn w₁ (closure Θ) → ContinuousOn w₂ (closure Θ) →
      IsViscositySubsolution F Θ w₁ → IsViscositySupersolution F Θ w₂ →
      EqOn w₁ w₂ (frontier Θ) → ∀ x ∈ closure Θ, w₁ x ≤ w₂ x := fun hc1 hc2 hs1 hs2 hb ↦
    comparison_bounded isOpen_ball isBounded_ball (continuous_1d_eikonal_op 1 1) one_pos
      (fun x _ _ _ p X h ↦ discountedHJBOperator_proper _ _ _ 1 x h p X)
      tendsto_const_nhds hF_cil hc1 hc2 hs1 hs2 (fun x hx ↦ (hb hx).le)
  refine ⟨hu_cont.continuousOn, hsol, hbd, fun v hvc hvs hvb x hx ↦ le_antisymm
    (hcmp hvc hu_cont.continuousOn (isViscositySolution_iff.mp hvs).1
      (isViscositySolution_iff.mp hsol).2 (fun y hy ↦ by rw [hvb hy, hbd hy]) x hx)
    (hcmp hu_cont.continuousOn hvc (isViscositySolution_iff.mp hsol).1
      (isViscositySolution_iff.mp hvs).2 (fun y hy ↦ by rw [hbd hy, hvb hy]) x hx)⟩

/-- **Discounted eikonal sharpness witnesses**: (a) when `r = 0`, constants `0` and `1` are both
bounded uniformly continuous viscosity solutions of `|u'| = 0` on `ℝ`, showing `0 < r` is sharp;
(b) on `(-1, 1)`, `w_bad(x) = 1 - exp (1 - |x|)` vanishes on `{±1}` and satisfies the PDE
classically on `(-1, 1) \ {0}`, yet fails the viscosity supersolution condition at `0`. -/
theorem discountedEikonal_sharpness_witness_real :
    (let Ω : Set ℝ := Icc (-1 : ℝ) 1
    let F₀ : ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ) → ℝ :=
      discountedHJBOperator (fun (_ u : ℝ) ↦ u) (fun (_ _ : ℝ) ↦ (0 : ℝ)) Ω 0
    let w₁ : ℝ → ℝ := fun _ ↦ 0; let w₂ : ℝ → ℝ := fun _ ↦ 1
    UniformContinuous w₁ ∧ UniformContinuous w₂ ∧
      (∃ M₁ : ℝ, ∀ x : ℝ, |w₁ x| ≤ M₁) ∧ (∃ M₂ : ℝ, ∀ x : ℝ, |w₂ x| ≤ M₂) ∧
      IsViscositySolution F₀ Set.univ w₁ ∧ IsViscositySolution F₀ Set.univ w₂ ∧ w₁ 0 ≠ w₂ 0) ∧
    (let Θ : Set ℝ := Metric.ball (0 : ℝ) 1
    let F : ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ) → ℝ :=
      discountedHJBOperator (fun (_ u : ℝ) ↦ u) (fun (_ _ : ℝ) ↦ (1 : ℝ)) (Icc (-1 : ℝ) 1) 1
    let w_bad : ℝ → ℝ := fun x ↦ 1 - Real.exp (1 - |x|)
    ContinuousOn w_bad (closure Θ) ∧ EqOn w_bad 0 (frontier Θ) ∧
      (∀ x ∈ Θ \ {0}, ∃ d : ℝ, HasDerivAt w_bad d x ∧ F x (w_bad x) d 0 = 0) ∧
      ¬ IsViscositySupersolution F Θ w_bad) := by
  refine ⟨?_, ?_⟩
  · intro Ω F₀ w₁ w₂
    have hsol : ∀ c : ℝ, IsViscositySolution F₀ Set.univ (fun _ ↦ c) := fun c ↦
      (isViscositySolution_iff_classical isOpen_univ contDiff_const.contDiffOn
        (continuous_1d_eikonal_op 0 0)
        (isDegenerateEllipticPDE_discountedHJBOperator _ _ _ _)).mpr fun x _ ↦ by
          rw [discountedHJBOperator_1d_eikonal (fun _ _ ↦ 0) 0 x c _ _ fun _ _ ↦ rfl]
          simp [gradient]
    exact ⟨uniformContinuous_const, uniformContinuous_const, ⟨0, fun _ ↦ by norm_num⟩,
      ⟨1, fun _ ↦ by norm_num⟩, hsol 0, hsol 1, by norm_num⟩
  · intro Θ F w_bad
    have hw_cont : Continuous w_bad :=
      continuous_const.sub (Real.continuous_exp.comp (continuous_const.sub continuous_abs))
    have hbd : EqOn w_bad 0 (frontier Θ) := fun x hx ↦ by
      have hs : x ∈ sphere (0 : ℝ) 1 := by simpa [Θ, frontier_ball (0 : ℝ) one_ne_zero] using hx
      simp [w_bad, show |x| = 1 by simpa [Metric.mem_sphere, Real.dist_eq] using hs]
    have hcl : ∀ x ∈ Θ \ {0}, ∃ d : ℝ, HasDerivAt w_bad d x ∧ F x (w_bad x) d 0 = 0 := by
      rintro x ⟨_, hx0⟩
      have hF_eq : ∀ y s p X, F y s p X = s + |p| - 1 := fun y s p X ↦ by
        simpa [F] using discountedHJBOperator_1d_eikonal (fun _ _ ↦ 1) 1 y s p X fun _ _ ↦ rfl
      rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
      · have hd : HasDerivAt (fun y ↦ 1 - Real.exp (1 + y)) (-Real.exp (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).exp.const_sub 1
        refine ⟨-Real.exp (1 + x), hd.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hx_neg)
            fun y hy ↦ by simp [w_bad, abs_of_neg (mem_Iio.mp hy), sub_neg_eq_add]), ?_⟩
        rw [hF_eq]; dsimp only [w_bad]
        rw [abs_of_neg hx_neg, sub_neg_eq_add, abs_neg, abs_of_pos (Real.exp_pos _)]; ring
      · have hd : HasDerivAt (fun y ↦ 1 - Real.exp (1 - y)) (Real.exp (1 - x)) x := by
          simpa using ((hasDerivAt_id x).const_sub 1).exp.const_sub 1
        refine ⟨Real.exp (1 - x), hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hx_pos)
            fun y hy ↦ by simp [w_bad, abs_of_pos (mem_Ioi.mp hy)]), ?_⟩
        rw [hF_eq]; dsimp only [w_bad]
        rw [abs_of_pos hx_pos, abs_of_pos (Real.exp_pos _)]; ring
    refine ⟨hw_cont.continuousOn, hbd, hcl, fun hsup ↦ ?_⟩
    have htouch : TauCeti.PDE.TouchesFromBelowOn Θ w_bad (fun _ ↦ 1 - Real.exp 1) 0 :=
      TauCeti.PDE.touchesFromBelowOn_iff.mpr ⟨mem_ball_self zero_lt_one, by simp [w_bad],
        Eventually.of_forall fun y ↦ by
          dsimp only [w_bad]
          linarith [Real.exp_le_exp.mpr (by linarith [abs_nonneg y] : 1 - |y| ≤ 1)]⟩
    have hge := isViscositySupersolution_iff.mp hsup 0 (mem_ball_self zero_lt_one)
      (fun _ ↦ 1 - Real.exp 1) contDiffAt_const htouch
    have hF0 : F 0 (w_bad 0) (∇ (fun _ : ℝ ↦ 1 - Real.exp 1) 0)
        (TauCeti.hessianOperator (fun _ : ℝ ↦ 1 - Real.exp 1) 0) = -Real.exp 1 := by
      dsimp only [F]; rw [discountedHJBOperator_1d_eikonal (fun _ _ ↦ 1) 1 0 _ _ _ fun _ _ ↦ rfl]
      simp [w_bad, gradient]
    linarith [Real.exp_pos 1]

end Witnesses

end PaperLib.Optimization.Control
