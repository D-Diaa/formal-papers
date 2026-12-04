/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.Helmholtz.ComplexLaxMilgram
public import PaperLib.Analysis.PDE.Helmholtz.VariationalForm

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Helmholtz--DtN and Broken-Domain Transmission Problem Well-Posedness

Paper-independent, universe-polymorphic, standard-axiom well-posedness theory for divergence-form
complex Helmholtz--DtN variational problems and broken-domain transmission problems on
`TauCeti.W12Complex volume Ω`:

1. **Real-part coercivity and Helmholtz--DtN well-posedness**:
   `isReCoerciveWith_helmholtzDtNFormCLM`, `IsHelmholtzWeakSolution`,
   `existsUnique_helmholtzWeakSolution_of_coercive`, and
   `norm_helmholtzWeakSolution_le_of_coercive`.
2. **Broken-domain transmission problems**: `IsTransmissionWeakSolution`, `transmissionFormCLM`,
   `existsUnique_transmissionWeakSolution_of_coercive`,
   `helmholtzVolumePairing_split_of_disjoint`, and
   `existsUnique_transmissionWeakSolution_of_glued_coercive`.
3. **Concrete 0-axiom positive and negative witnesses**: coercivity and unique solvability for
   unit coefficients with $k = i$ and nonpositive $\Lambda$, nontriviality of $H^1(\Omega)$ on
   nonempty open sets, and failure of coercivity for vanishing coefficients.
-/

public section

namespace EllipticHomogenization

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### 1. Coercivity and Helmholtz--DtN Weak Solutions -/

section HelmholtzWellPosedness

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

private def complexGradCoord {Ω : Opens ℝᵈ} (u : TauCeti.W12Complex volume Ω)
    (j : Fin d) (x : ℝᵈ) : ℂ :=
  (TauCeti.W12Complex.gradRe u x j : ℂ) +
    Complex.I * (TauCeti.W12Complex.gradIm u x j : ℂ)

private lemma integral_value_add_grad_sq {Ω : Opens ℝᵈ} (u : TauCeti.W12Complex volume Ω) :
    ∫ x in (Ω : Set ℝᵈ), (‖TauCeti.W12Complex.value u x‖ ^ 2 +
      ‖TauCeti.W12Complex.gradRe u x‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u x‖ ^ 2) = ‖u‖ ^ 2 := by
  have h1 := (Lp.memLp (TauCeti.W12Complex.value u)).norm.integrable_sq
  have h2 := (Lp.memLp (TauCeti.W12Complex.gradRe u)).norm.integrable_sq
  have h3 := (Lp.memLp (TauCeti.W12Complex.gradIm u)).norm.integrable_sq
  have h12 : Integrable (fun x ↦ ‖TauCeti.W12Complex.value u x‖ ^ 2 +
      ‖TauCeti.W12Complex.gradRe u x‖ ^ 2) (volume.restrict (Ω : Set ℝᵈ)) := h1.add h2
  rw [integral_add h12 h3, integral_add h1 h2, Lp.integral_norm_sq_eq_norm_sq,
    Lp.integral_norm_sq_eq_norm_sq, Lp.integral_norm_sq_eq_norm_sq,
    TauCeti.W12Complex.norm_sq_eq_value_grad]

private lemma re_helmholtzVolumePairing_self_ge (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    {α₁ α₂ : ℝ}
    (hEll : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ ξ : Fin d → ℂ,
      α₁ * (∑ j : Fin d, ‖ξ j‖ ^ 2) ≤
        (∑ i : Fin d, ∑ j : Fin d, A x i j * ξ j * starRingEnd ℂ (ξ i)).re)
    (hMass : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), α₂ ≤ (-(k ^ 2 * n x)).re)
    (u : TauCeti.W12Complex volume Ω) :
    min α₁ α₂ * ‖u‖ ^ 2 ≤ (helmholtzVolumePairing A n k u u).re := by
  have hint := integrable_helmholtzVolumePairing Ω A n k hA_meas hA_bdd hn_meas hn_bdd u u
  have hvol_re : (helmholtzVolumePairing A n k u u).re =
      ∫ x in (Ω : Set ℝᵈ), Complex.reCLM (matrixComplexGradInner A u u x -
        k ^ 2 * n x * TauCeti.W12Complex.value u x *
          starRingEnd ℂ (TauCeti.W12Complex.value u x)) := by
    rw [helmholtzVolumePairing_def]; exact (Complex.reCLM.integral_comp_comm hint).symm
  have hae_pt : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ),
      min α₁ α₂ * (‖TauCeti.W12Complex.value u x‖ ^ 2 +
        ‖TauCeti.W12Complex.gradRe u x‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u x‖ ^ 2) ≤
      Complex.reCLM (matrixComplexGradInner A u u x -
        k ^ 2 * n x * TauCeti.W12Complex.value u x *
          starRingEnd ℂ (TauCeti.W12Complex.value u x)) := by
    filter_upwards [hEll, hMass] with x hxEll hxMass
    have hgrad_sum : (∑ j : Fin d, ‖complexGradCoord u j x‖ ^ 2) =
        ‖TauCeti.W12Complex.gradRe u x‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u x‖ ^ 2 := by
      have hcoord : ∀ j : Fin d, ‖complexGradCoord u j x‖ ^ 2 =
          (TauCeti.W12Complex.gradRe u x j) ^ 2 + (TauCeti.W12Complex.gradIm u x j) ^ 2 := by
        intro j; rw [complexGradCoord, Complex.sq_norm, Complex.normSq_apply]; simp; ring
      simp_rw [hcoord, Finset.sum_add_distrib]
      have hr := EuclideanSpace.norm_sq_eq (TauCeti.W12Complex.gradRe u x)
      have hi := EuclideanSpace.norm_sq_eq (TauCeti.W12Complex.gradIm u x)
      simp only [Real.norm_eq_abs, sq_abs] at hr hi; rw [hr, hi]
    have hgrad_le : α₁ * (‖TauCeti.W12Complex.gradRe u x‖ ^ 2 +
        ‖TauCeti.W12Complex.gradIm u x‖ ^ 2) ≤ (matrixComplexGradInner A u u x).re := by
      rw [← hgrad_sum, matrixComplexGradInner_apply]; exact hxEll (fun j ↦ complexGradCoord u j x)
    have hmass_eq : (-(k ^ 2 * n x * TauCeti.W12Complex.value u x *
        starRingEnd ℂ (TauCeti.W12Complex.value u x))).re =
        (-(k ^ 2 * n x)).re * ‖TauCeti.W12Complex.value u x‖ ^ 2 := by
      rw [mul_assoc (k ^ 2 * n x), Complex.mul_conj', ← Complex.ofReal_pow, ← neg_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hmass_le : α₂ * ‖TauCeti.W12Complex.value u x‖ ^ 2 ≤
        (-(k ^ 2 * n x * TauCeti.W12Complex.value u x *
          starRingEnd ℂ (TauCeti.W12Complex.value u x))).re := by
      rw [hmass_eq]; exact mul_le_mul_of_nonneg_right hxMass (sq_nonneg _)
    change min α₁ α₂ * _ ≤ (matrixComplexGradInner A u u x -
      k ^ 2 * n x * TauCeti.W12Complex.value u x *
        starRingEnd ℂ (TauCeti.W12Complex.value u x)).re
    rw [sub_eq_add_neg, Complex.add_re]
    have hm1 := mul_le_mul_of_nonneg_right (min_le_left α₁ α₂)
      (add_nonneg (sq_nonneg ‖TauCeti.W12Complex.gradRe u x‖)
        (sq_nonneg ‖TauCeti.W12Complex.gradIm u x‖))
    have hm2 := mul_le_mul_of_nonneg_right (min_le_right α₁ α₂)
      (sq_nonneg ‖TauCeti.W12Complex.value u x‖)
    linarith
  have hint_lhs : Integrable (fun x ↦ min α₁ α₂ * (‖TauCeti.W12Complex.value u x‖ ^ 2 +
      ‖TauCeti.W12Complex.gradRe u x‖ ^ 2 + ‖TauCeti.W12Complex.gradIm u x‖ ^ 2))
      (volume.restrict (Ω : Set ℝᵈ)) :=
    ((Lp.memLp (TauCeti.W12Complex.value u)).norm.integrable_sq.add
      (Lp.memLp (TauCeti.W12Complex.gradRe u)).norm.integrable_sq).add
      (Lp.memLp (TauCeti.W12Complex.gradIm u)).norm.integrable_sq |>.const_mul _
  have hint_mono := integral_mono_ae hint_lhs (Complex.reCLM.integrable_comp hint) hae_pt
  rw [integral_const_mul, integral_value_add_grad_sq u, ← hvol_re] at hint_mono
  exact hint_mono

/-- Sufficient real-part coercivity criterion for `helmholtzDtNFormCLM`. -/
theorem isReCoerciveWith_helmholtzDtNFormCLM (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hEll : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ ξ : Fin d → ℂ,
      α₁ * (∑ j : Fin d, ‖ξ j‖ ^ 2) ≤
        (∑ i : Fin d, ∑ j : Fin d, A x i j * ξ j * starRingEnd ℂ (ξ i)).re)
    (hMass : ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), α₂ ≤ (-(k ^ 2 * n x)).re)
    (hΛ : IsNonpositiveSelfAdjointDtN Ω Λ) :
    InnerProductSpace.IsReCoerciveWith (min α₁ α₂)
      (helmholtzDtNFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ) := by
  rw [InnerProductSpace.isReCoerciveWith_iff]
  refine ⟨lt_min hα₁ hα₂, fun u ↦ ?_⟩
  rw [helmholtzDtNFormCLM_apply, Complex.sub_re]
  have hvol := re_helmholtzVolumePairing_self_ge Ω A n k hA_meas hA_bdd hn_meas hn_bdd hEll hMass u
  have hDtN := (isNonpositiveSelfAdjointDtN_iff.mp hΛ).2 (complexTraceL Ω u)
  linarith

/-- Variational weak-solution predicate for the divergence-form complex Helmholtz equation. -/
def IsHelmholtzWeakSolution (Ω : Opens ℝᵈ) (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ)
    (n : ℝᵈ → ℂ) (k : ℂ) (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    (L : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ) (u : TauCeti.W12Complex volume Ω) : Prop :=
  ∀ v, helmholtzVolumePairing A n k u v - Λ (complexTraceL Ω u) (complexTraceL Ω v) = L v

/-- Definitional unfolding of `IsHelmholtzWeakSolution`. -/
theorem isHelmholtzWeakSolution_def (Ω : Opens ℝᵈ) (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ)
    (n : ℝᵈ → ℂ) (k : ℂ) (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    (L : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ) (u : TauCeti.W12Complex volume Ω) :
    IsHelmholtzWeakSolution Ω A n k Λ L u =
      (∀ v, helmholtzVolumePairing A n k u v - Λ (complexTraceL Ω u) (complexTraceL Ω v) =
        L v) := by
  unfold IsHelmholtzWeakSolution; rfl

@[simp]
theorem isHelmholtzWeakSolution_iff {Ω : Opens ℝᵈ} {A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ}
    {n : ℝᵈ → ℂ} {k : ℂ} {Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω}
    {L : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ} {u : TauCeti.W12Complex volume Ω} :
    IsHelmholtzWeakSolution Ω A n k Λ L u ↔
      ∀ v, helmholtzVolumePairing A n k u v - Λ (complexTraceL Ω u) (complexTraceL Ω v) = L v :=
  Iff.rfl

/-- Equivalence between `IsHelmholtzWeakSolution` and `helmholtzDtNFormCLM ... u v = L v`. -/
theorem isHelmholtzWeakSolution_iff_form_eq (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    (L : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ) (u : TauCeti.W12Complex volume Ω) :
    IsHelmholtzWeakSolution Ω A n k Λ L u ↔
      ∀ v, helmholtzDtNFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ u v = L v := by
  simp_rw [isHelmholtzWeakSolution_iff, helmholtzDtNFormCLM_apply]

/-- Complex Lax--Milgram existence and uniqueness for the Helmholtz--DtN variational problem. -/
theorem existsUnique_helmholtzWeakSolution_of_coercive {Ω : Opens ℝᵈ}
    {A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ} {n : ℝᵈ → ℂ} {k : ℂ}
    {hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ))}
    {hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA}
    {hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ))}
    {hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn}
    {Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω} {α : ℝ}
    (hB : InnerProductSpace.IsSesquilinearCoerciveWith α
      (helmholtzDtNFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ))
    (L : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ) :
    ∃! u : TauCeti.W12Complex volume Ω, IsHelmholtzWeakSolution Ω A n k Λ L u := by
  simp_rw [isHelmholtzWeakSolution_iff_form_eq Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ L]
  exact hB.existsUnique_solution L

/-- A priori energy estimate `‖u‖ ≤ α⁻¹ * ‖L‖` for a coercive Helmholtz--DtN problem. -/
theorem norm_helmholtzWeakSolution_le_of_coercive {Ω : Opens ℝᵈ}
    {A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ} {n : ℝᵈ → ℂ} {k : ℂ}
    {hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ))}
    {hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA}
    {hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ))}
    {hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn}
    {Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω} {α : ℝ}
    (hB : InnerProductSpace.IsSesquilinearCoerciveWith α
      (helmholtzDtNFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ))
    {L : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ} {u : TauCeti.W12Complex volume Ω}
    (hu : IsHelmholtzWeakSolution Ω A n k Λ L u) : ‖u‖ ≤ α⁻¹ * ‖L‖ :=
  hB.norm_le_of_forall_eq
    ((isHelmholtzWeakSolution_iff_form_eq Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ L u).mp hu)

end HelmholtzWellPosedness

/-! ### 2. Broken-Domain Transmission Problems -/

section Transmission

variable {d : ℕ}

local notation "ℝᵈ" => EuclideanSpace ℝ (Fin d)

/-- Variational weak-solution predicate on `BrokenW12Complex Ω_out Ω_in` for the Helmholtz
transmission problem with Dirichlet jump `g`, Neumann flux jump `h`, and DtN operator `Λ`. -/
def IsTransmissionWeakSolution {Ω Ω_out Ω_in : Opens ℝᵈ}
    (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω)
    (A_out A_in : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n_out n_in : ℝᵈ → ℂ) (k : ℂ)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    (L_f : TauCeti.W12Complex volume Ω_in →L⋆[ℂ] ℂ)
    (g : ComplexTraceSpace Ω_in) (h : ComplexDualTraceSpace Ω_in)
    (L_bdy : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ)
    (u : BrokenW12Complex Ω_out Ω_in) : Prop :=
  ∃ w : TauCeti.W12Complex volume Ω,
    u.ofLp.1 = restrictW12ComplexL hOut w ∧
    u.ofLp.2 = restrictW12ComplexL hIn w - complexTraceLift Ω_in g ∧
    ∀ v : TauCeti.W12Complex volume Ω,
      helmholtzVolumePairing A_out n_out k u.ofLp.1 (restrictW12ComplexL hOut v) +
        helmholtzVolumePairing A_in n_in k u.ofLp.2 (restrictW12ComplexL hIn v) -
        Λ (complexTraceL Ω w) (complexTraceL Ω v) =
      L_f (restrictW12ComplexL hIn v) +
        h (complexTraceL Ω_in (restrictW12ComplexL hIn v)) + L_bdy v

/-- Definitional unfolding of `IsTransmissionWeakSolution`. -/
theorem isTransmissionWeakSolution_def {Ω Ω_out Ω_in : Opens ℝᵈ}
    (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω)
    (A_out A_in : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n_out n_in : ℝᵈ → ℂ) (k : ℂ)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    (L_f : TauCeti.W12Complex volume Ω_in →L⋆[ℂ] ℂ)
    (g : ComplexTraceSpace Ω_in) (h : ComplexDualTraceSpace Ω_in)
    (L_bdy : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ)
    (u : BrokenW12Complex Ω_out Ω_in) :
    IsTransmissionWeakSolution hOut hIn A_out A_in n_out n_in k Λ L_f g h L_bdy u =
      (∃ w : TauCeti.W12Complex volume Ω,
        u.ofLp.1 = restrictW12ComplexL hOut w ∧
        u.ofLp.2 = restrictW12ComplexL hIn w - complexTraceLift Ω_in g ∧
        ∀ v : TauCeti.W12Complex volume Ω,
          helmholtzVolumePairing A_out n_out k u.ofLp.1 (restrictW12ComplexL hOut v) +
            helmholtzVolumePairing A_in n_in k u.ofLp.2 (restrictW12ComplexL hIn v) -
            Λ (complexTraceL Ω w) (complexTraceL Ω v) =
          L_f (restrictW12ComplexL hIn v) +
            h (complexTraceL Ω_in (restrictW12ComplexL hIn v)) + L_bdy v) := by
  unfold IsTransmissionWeakSolution; rfl

@[simp]
theorem isTransmissionWeakSolution_iff {Ω Ω_out Ω_in : Opens ℝᵈ}
    {hOut : Ω_out ≤ Ω} {hIn : Ω_in ≤ Ω}
    {A_out A_in : ℝᵈ → Matrix (Fin d) (Fin d) ℂ} {n_out n_in : ℝᵈ → ℂ} {k : ℂ}
    {Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω}
    {L_f : TauCeti.W12Complex volume Ω_in →L⋆[ℂ] ℂ}
    {g : ComplexTraceSpace Ω_in} {h : ComplexDualTraceSpace Ω_in}
    {L_bdy : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ}
    {u : BrokenW12Complex Ω_out Ω_in} :
    IsTransmissionWeakSolution hOut hIn A_out A_in n_out n_in k Λ L_f g h L_bdy u ↔
      ∃ w : TauCeti.W12Complex volume Ω,
        u.ofLp.1 = restrictW12ComplexL hOut w ∧
        u.ofLp.2 = restrictW12ComplexL hIn w - complexTraceLift Ω_in g ∧
        ∀ v : TauCeti.W12Complex volume Ω,
          helmholtzVolumePairing A_out n_out k u.ofLp.1 (restrictW12ComplexL hOut v) +
            helmholtzVolumePairing A_in n_in k u.ofLp.2 (restrictW12ComplexL hIn v) -
            Λ (complexTraceL Ω w) (complexTraceL Ω v) =
          L_f (restrictW12ComplexL hIn v) +
            h (complexTraceL Ω_in (restrictW12ComplexL hIn v)) + L_bdy v :=
  Iff.rfl

/-- Continuous sesquilinear transmission form on `W^{1,2}(Ω; ℂ)`. -/
def transmissionFormCLM (Ω Ω_out Ω_in : Opens ℝᵈ) (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω)
    (A_out A_in : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n_out n_in : ℝᵈ → ℂ) (k : ℂ)
    (hA_out_meas : AEStronglyMeasurable A_out (volume.restrict (Ω_out : Set ℝᵈ)))
    (hA_out_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_out : Set ℝᵈ), ∀ i j, ‖A_out x i j‖ ≤ MA)
    (hn_out_meas : AEStronglyMeasurable n_out (volume.restrict (Ω_out : Set ℝᵈ)))
    (hn_out_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_out : Set ℝᵈ), ‖n_out x‖ ≤ Mn)
    (hA_in_meas : AEStronglyMeasurable A_in (volume.restrict (Ω_in : Set ℝᵈ)))
    (hA_in_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_in : Set ℝᵈ), ∀ i j, ‖A_in x i j‖ ≤ MA)
    (hn_in_meas : AEStronglyMeasurable n_in (volume.restrict (Ω_in : Set ℝᵈ)))
    (hn_in_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_in : Set ℝᵈ), ‖n_in x‖ ≤ Mn)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω) :
    TauCeti.W12Complex volume Ω →L[ℂ] TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ :=
  ContinuousLinearMap.bilinearComp
      (helmholtzVolumeFormCLM Ω_out A_out n_out k hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd)
      (restrictW12ComplexL hOut) (restrictW12ComplexL hOut) +
    ContinuousLinearMap.bilinearComp
      (helmholtzVolumeFormCLM Ω_in A_in n_in k hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd)
      (restrictW12ComplexL hIn) (restrictW12ComplexL hIn) -
    dtnBoundaryForm Ω Λ

/-- Definitional unfolding of `transmissionFormCLM`. -/
theorem transmissionFormCLM_def (Ω Ω_out Ω_in : Opens ℝᵈ) (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω)
    (A_out A_in : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n_out n_in : ℝᵈ → ℂ) (k : ℂ)
    (hA_out_meas : AEStronglyMeasurable A_out (volume.restrict (Ω_out : Set ℝᵈ)))
    (hA_out_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_out : Set ℝᵈ), ∀ i j, ‖A_out x i j‖ ≤ MA)
    (hn_out_meas : AEStronglyMeasurable n_out (volume.restrict (Ω_out : Set ℝᵈ)))
    (hn_out_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_out : Set ℝᵈ), ‖n_out x‖ ≤ Mn)
    (hA_in_meas : AEStronglyMeasurable A_in (volume.restrict (Ω_in : Set ℝᵈ)))
    (hA_in_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_in : Set ℝᵈ), ∀ i j, ‖A_in x i j‖ ≤ MA)
    (hn_in_meas : AEStronglyMeasurable n_in (volume.restrict (Ω_in : Set ℝᵈ)))
    (hn_in_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_in : Set ℝᵈ), ‖n_in x‖ ≤ Mn)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω) :
    transmissionFormCLM Ω Ω_out Ω_in hOut hIn A_out A_in n_out n_in k
        hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
        hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd Λ =
      ContinuousLinearMap.bilinearComp
          (helmholtzVolumeFormCLM Ω_out A_out n_out k hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd)
          (restrictW12ComplexL hOut) (restrictW12ComplexL hOut) +
        ContinuousLinearMap.bilinearComp
          (helmholtzVolumeFormCLM Ω_in A_in n_in k hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd)
          (restrictW12ComplexL hIn) (restrictW12ComplexL hIn) -
        dtnBoundaryForm Ω Λ := by
  unfold transmissionFormCLM; rfl

@[simp]
theorem transmissionFormCLM_apply (Ω Ω_out Ω_in : Opens ℝᵈ) (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω)
    (A_out A_in : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n_out n_in : ℝᵈ → ℂ) (k : ℂ)
    (hA_out_meas : AEStronglyMeasurable A_out (volume.restrict (Ω_out : Set ℝᵈ)))
    (hA_out_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_out : Set ℝᵈ), ∀ i j, ‖A_out x i j‖ ≤ MA)
    (hn_out_meas : AEStronglyMeasurable n_out (volume.restrict (Ω_out : Set ℝᵈ)))
    (hn_out_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_out : Set ℝᵈ), ‖n_out x‖ ≤ Mn)
    (hA_in_meas : AEStronglyMeasurable A_in (volume.restrict (Ω_in : Set ℝᵈ)))
    (hA_in_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_in : Set ℝᵈ), ∀ i j, ‖A_in x i j‖ ≤ MA)
    (hn_in_meas : AEStronglyMeasurable n_in (volume.restrict (Ω_in : Set ℝᵈ)))
    (hn_in_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_in : Set ℝᵈ), ‖n_in x‖ ≤ Mn)
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    (w v : TauCeti.W12Complex volume Ω) :
    transmissionFormCLM Ω Ω_out Ω_in hOut hIn A_out A_in n_out n_in k
        hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
        hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd Λ w v =
      helmholtzVolumePairing A_out n_out k
          (restrictW12ComplexL hOut w) (restrictW12ComplexL hOut v) +
        helmholtzVolumePairing A_in n_in k
          (restrictW12ComplexL hIn w) (restrictW12ComplexL hIn v) -
        Λ (complexTraceL Ω w) (complexTraceL Ω v) := by
  rw [transmissionFormCLM_def]
  change helmholtzVolumeFormCLM Ω_out A_out n_out k hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
      (restrictW12ComplexL hOut w) (restrictW12ComplexL hOut v) +
    helmholtzVolumeFormCLM Ω_in A_in n_in k hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd
      (restrictW12ComplexL hIn w) (restrictW12ComplexL hIn v) -
    dtnBoundaryForm Ω Λ w v = _
  exact congrArg₂ (· - ·)
    (congrArg₂ (· + ·)
      (helmholtzVolumeFormCLM_apply Ω_out A_out n_out k
        hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
        (restrictW12ComplexL hOut w) (restrictW12ComplexL hOut v))
      (helmholtzVolumeFormCLM_apply Ω_in A_in n_in k
        hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd
        (restrictW12ComplexL hIn w) (restrictW12ComplexL hIn v)))
    (dtnBoundaryForm_apply Ω Λ w v)

private lemma helmholtzVolumePairing_sub_left (Ω : Opens ℝᵈ)
    (A : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (u₁ u₂ v : TauCeti.W12Complex volume Ω) :
    helmholtzVolumePairing A n k (u₁ - u₂) v =
      helmholtzVolumePairing A n k u₁ v - helmholtzVolumePairing A n k u₂ v := by
  rw [sub_eq_add_neg, helmholtzVolumePairing_add_left Ω A n k hA_meas hA_bdd hn_meas hn_bdd,
    ← neg_one_smul ℂ u₂, helmholtzVolumePairing_smul_left]
  ring

private lemma transmission_pairing_iff {a b c d e : ℂ} :
    a + (b - c) - d = e ↔ a + b - d = e + c := by
  constructor <;> intro h <;> linear_combination h

private lemma transmission_char_iff {a b b_sub c d e f g : ℂ}
    (hB_tr : f = a + b - d) (hsub : b_sub = b - c) (hL : g = e + c) :
    a + b_sub - d = e ↔ f = g := by
  rw [hsub, hB_tr, hL]
  exact transmission_pairing_iff

/-- Complex Lax--Milgram existence and uniqueness for the broken-domain transmission problem. -/
theorem existsUnique_transmissionWeakSolution_of_coercive {Ω Ω_out Ω_in : Opens ℝᵈ}
    {hOut : Ω_out ≤ Ω} {hIn : Ω_in ≤ Ω}
    {A_out A_in : ℝᵈ → Matrix (Fin d) (Fin d) ℂ} {n_out n_in : ℝᵈ → ℂ} {k : ℂ}
    {hA_out_meas : AEStronglyMeasurable A_out (volume.restrict (Ω_out : Set ℝᵈ))}
    {hA_out_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_out : Set ℝᵈ), ∀ i j, ‖A_out x i j‖ ≤ MA}
    {hn_out_meas : AEStronglyMeasurable n_out (volume.restrict (Ω_out : Set ℝᵈ))}
    {hn_out_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_out : Set ℝᵈ), ‖n_out x‖ ≤ Mn}
    {hA_in_meas : AEStronglyMeasurable A_in (volume.restrict (Ω_in : Set ℝᵈ))}
    {hA_in_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_in : Set ℝᵈ), ∀ i j, ‖A_in x i j‖ ≤ MA}
    {hn_in_meas : AEStronglyMeasurable n_in (volume.restrict (Ω_in : Set ℝᵈ))}
    {hn_in_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω_in : Set ℝᵈ), ‖n_in x‖ ≤ Mn}
    {Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω} {α : ℝ}
    (hB : InnerProductSpace.IsSesquilinearCoerciveWith α
      (transmissionFormCLM Ω Ω_out Ω_in hOut hIn A_out A_in n_out n_in k
        hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
        hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd Λ))
    (L_f : TauCeti.W12Complex volume Ω_in →L⋆[ℂ] ℂ)
    (g : ComplexTraceSpace Ω_in) (h : ComplexDualTraceSpace Ω_in)
    (L_bdy : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ) :
    ∃! u : BrokenW12Complex Ω_out Ω_in,
      IsTransmissionWeakSolution hOut hIn A_out A_in n_out n_in k Λ L_f g h L_bdy u := by
  let B_in := helmholtzVolumeFormCLM Ω_in A_in n_in k hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd
  let L_tot : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ :=
    L_f.comp (restrictW12ComplexL hIn) +
      h.comp ((complexTraceL Ω_in).comp (restrictW12ComplexL hIn)) + L_bdy +
      (B_in (complexTraceLift Ω_in g)).comp (restrictW12ComplexL hIn)
  have hchar : ∀ w : TauCeti.W12Complex volume Ω,
      (∀ v : TauCeti.W12Complex volume Ω,
        helmholtzVolumePairing A_out n_out k
            (restrictW12ComplexL hOut w) (restrictW12ComplexL hOut v) +
          helmholtzVolumePairing A_in n_in k
            (restrictW12ComplexL hIn w - complexTraceLift Ω_in g) (restrictW12ComplexL hIn v) -
          Λ (complexTraceL Ω w) (complexTraceL Ω v) =
        L_f (restrictW12ComplexL hIn v) +
          h (complexTraceL Ω_in (restrictW12ComplexL hIn v)) + L_bdy v) ↔
      (∀ v : TauCeti.W12Complex volume Ω,
        transmissionFormCLM Ω Ω_out Ω_in hOut hIn A_out A_in n_out n_in k
          hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
          hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd Λ w v = L_tot v) := fun w ↦
    forall_congr' fun v ↦ transmission_char_iff
      (transmissionFormCLM_apply Ω Ω_out Ω_in hOut hIn A_out A_in n_out n_in k
        hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
        hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd Λ w v)
      (helmholtzVolumePairing_sub_left Ω_in A_in n_in k hA_in_meas hA_in_bdd
        hn_in_meas hn_in_bdd (restrictW12ComplexL hIn w) (complexTraceLift Ω_in g)
        (restrictW12ComplexL hIn v))
      (congrArg (L_f (restrictW12ComplexL hIn v) +
        h (complexTraceL Ω_in (restrictW12ComplexL hIn v)) + L_bdy v + ·)
        (helmholtzVolumeFormCLM_apply Ω_in A_in n_in k hA_in_meas hA_in_bdd
          hn_in_meas hn_in_bdd (complexTraceLift Ω_in g) (restrictW12ComplexL hIn v)))
  obtain ⟨w, hw, hw_uniq⟩ := hB.existsUnique_solution L_tot
  refine ⟨WithLp.toLp 2 (restrictW12ComplexL hOut w,
      restrictW12ComplexL hIn w - complexTraceLift Ω_in g), ?_, ?_⟩
  · exact ⟨w, rfl, rfl, (hchar w).mpr hw⟩
  · rintro u ⟨w', hu1, hu2, hw'⟩
    have hw'_eq : w' = w :=
      hw_uniq w' ((hchar w').mp (by simpa only [← hu1, ← hu2] using hw'))
    subst hw'_eq
    exact WithLp.ofLp_injective 2 (Prod.ext hu1 hu2)

private lemma setIntegral_helmholtz_restrict {Ω U : Opens ℝᵈ} (hU : U ≤ Ω)
    (A A_sub : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n n_sub : ℝᵈ → ℂ) (k : ℂ)
    (hA_sub : A =ᵐ[volume.restrict (U : Set ℝᵈ)] A_sub)
    (hn_sub : n =ᵐ[volume.restrict (U : Set ℝᵈ)] n_sub)
    (w v : TauCeti.W12Complex volume Ω) :
    ∫ x in (U : Set ℝᵈ), (matrixComplexGradInner A w v x -
      k ^ 2 * n x * TauCeti.W12Complex.value w x *
        starRingEnd ℂ (TauCeti.W12Complex.value v x)) =
      helmholtzVolumePairing A_sub n_sub k
        (restrictW12ComplexL hU w) (restrictW12ComplexL hU v) := by
  rw [helmholtzVolumePairing_def]
  refine integral_congr_ae ?_
  filter_upwards [hA_sub, hn_sub,
    value_restrictW12ComplexL_ae hU w, value_restrictW12ComplexL_ae hU v,
    gradRe_restrictW12ComplexL_ae hU w, gradRe_restrictW12ComplexL_ae hU v,
    gradIm_restrictW12ComplexL_ae hU w, gradIm_restrictW12ComplexL_ae hU v]
    with x hxA hxn hvw hvv hgrw hgrv hgiw hgiv
  have h1 : ∀ j, TauCeti.W12Complex.gradRe (restrictW12ComplexL hU w) x j =
      TauCeti.W12Complex.gradRe w x j := fun j ↦ congrArg (· j) hgrw
  have h2 : ∀ j, TauCeti.W12Complex.gradRe (restrictW12ComplexL hU v) x j =
      TauCeti.W12Complex.gradRe v x j := fun j ↦ congrArg (· j) hgrv
  have h3 : ∀ j, TauCeti.W12Complex.gradIm (restrictW12ComplexL hU w) x j =
      TauCeti.W12Complex.gradIm w x j := fun j ↦ congrArg (· j) hgiw
  have h4 : ∀ j, TauCeti.W12Complex.gradIm (restrictW12ComplexL hU v) x j =
      TauCeti.W12Complex.gradIm v x j := fun j ↦ congrArg (· j) hgiv
  simp only [matrixComplexGradInner_apply, hxA, hxn, hvw, hvv, h1, h2, h3, h4]

/-- Splitting of `helmholtzVolumePairing` over disjoint open subdomains `Ω_out, Ω_in ≤ Ω`. -/
theorem helmholtzVolumePairing_split_of_disjoint {Ω Ω_out Ω_in : Opens ℝᵈ}
    (hOut : Ω_out ≤ Ω) (hIn : Ω_in ≤ Ω)
    (hDisj : Disjoint (Ω_out : Set ℝᵈ) (Ω_in : Set ℝᵈ))
    (hNull : volume ((Ω : Set ℝᵈ) \ ((Ω_out : Set ℝᵈ) ∪ (Ω_in : Set ℝᵈ))) = 0)
    (A A_out A_in : ℝᵈ → Matrix (Fin d) (Fin d) ℂ) (n n_out n_in : ℝᵈ → ℂ) (k : ℂ)
    (hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ)))
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ)))
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (hA_out : A =ᵐ[volume.restrict (Ω_out : Set ℝᵈ)] A_out)
    (hA_in : A =ᵐ[volume.restrict (Ω_in : Set ℝᵈ)] A_in)
    (hn_out : n =ᵐ[volume.restrict (Ω_out : Set ℝᵈ)] n_out)
    (hn_in : n =ᵐ[volume.restrict (Ω_in : Set ℝᵈ)] n_in)
    (w v : TauCeti.W12Complex volume Ω) :
    helmholtzVolumePairing A n k w v =
      helmholtzVolumePairing A_out n_out k
          (restrictW12ComplexL hOut w) (restrictW12ComplexL hOut v) +
        helmholtzVolumePairing A_in n_in k
          (restrictW12ComplexL hIn w) (restrictW12ComplexL hIn v) := by
  have hf_int : IntegrableOn (fun x ↦ matrixComplexGradInner A w v x -
      k ^ 2 * n x * TauCeti.W12Complex.value w x *
        starRingEnd ℂ (TauCeti.W12Complex.value v x)) (Ω : Set ℝᵈ) volume :=
    integrable_helmholtzVolumePairing Ω A n k hA_meas hA_bdd hn_meas hn_bdd w v
  have hsub : (Ω_out : Set ℝᵈ) ∪ (Ω_in : Set ℝᵈ) ⊆ (Ω : Set ℝᵈ) := Set.union_subset hOut hIn
  have hf_union := hf_int.mono_set hsub
  have hae : (Ω : Set ℝᵈ) =ᵐ[volume] (Ω_out : Set ℝᵈ) ∪ (Ω_in : Set ℝᵈ) :=
    ae_eq_set.mpr ⟨hNull, by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩
  rw [helmholtzVolumePairing_def]
  refine (setIntegral_congr_set hae).trans ?_
  refine (setIntegral_union hDisj Ω_in.isOpen.measurableSet
    (hf_union.mono_set Set.subset_union_left) (hf_union.mono_set Set.subset_union_right)).trans ?_
  exact congr_arg₂ (· + ·)
    (setIntegral_helmholtz_restrict hOut A A_out n n_out k hA_out hn_out w v)
    (setIntegral_helmholtz_restrict hIn A A_in n n_in k hA_in hn_in w v)

private lemma exists_bound_restrict {U V : Opens ℝᵈ} (hUV : U ≤ V)
    {A A_sub : ℝᵈ → Matrix (Fin d) (Fin d) ℂ}
    (hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (V : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA)
    (hA_sub : A =ᵐ[volume.restrict (U : Set ℝᵈ)] A_sub) :
    ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (U : Set ℝᵈ), ∀ i j, ‖A_sub x i j‖ ≤ MA := by
  obtain ⟨MA, hMA0, hMA⟩ := hA_bdd
  refine ⟨MA, hMA0, ?_⟩
  filter_upwards [hMA.filter_mono (ae_mono (Measure.restrict_mono_set volume hUV)), hA_sub]
    with x hx heq i j
  rw [← heq]; exact hx i j

private lemma exists_scalar_bound_restrict {U V : Opens ℝᵈ} (hUV : U ≤ V)
    {n n_sub : ℝᵈ → ℂ}
    (hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (V : Set ℝᵈ), ‖n x‖ ≤ Mn)
    (hn_sub : n =ᵐ[volume.restrict (U : Set ℝᵈ)] n_sub) :
    ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (U : Set ℝᵈ), ‖n_sub x‖ ≤ Mn := by
  obtain ⟨Mn, hMn0, hMn⟩ := hn_bdd
  refine ⟨Mn, hMn0, ?_⟩
  filter_upwards [hMn.filter_mono (ae_mono (Measure.restrict_mono_set volume hUV)), hn_sub]
    with x hx heq
  rw [← heq]; exact hx

/-- Transmission well-posedness deduced from single-domain Helmholtz--DtN coercivity. -/
theorem existsUnique_transmissionWeakSolution_of_glued_coercive
    {Ω Ω_out Ω_in : Opens ℝᵈ} {hOut : Ω_out ≤ Ω} {hIn : Ω_in ≤ Ω}
    (hDisj : Disjoint (Ω_out : Set ℝᵈ) (Ω_in : Set ℝᵈ))
    (hNull : volume ((Ω : Set ℝᵈ) \ ((Ω_out : Set ℝᵈ) ∪ (Ω_in : Set ℝᵈ))) = 0)
    {A A_out A_in : ℝᵈ → Matrix (Fin d) (Fin d) ℂ} {n n_out n_in : ℝᵈ → ℂ} {k : ℂ}
    {hA_meas : AEStronglyMeasurable A (volume.restrict (Ω : Set ℝᵈ))}
    {hA_bdd : ∃ MA ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ∀ i j, ‖A x i j‖ ≤ MA}
    {hn_meas : AEStronglyMeasurable n (volume.restrict (Ω : Set ℝᵈ))}
    {hn_bdd : ∃ Mn ≥ 0, ∀ᵐ x ∂volume.restrict (Ω : Set ℝᵈ), ‖n x‖ ≤ Mn}
    (hA_out : A =ᵐ[volume.restrict (Ω_out : Set ℝᵈ)] A_out)
    (hA_in : A =ᵐ[volume.restrict (Ω_in : Set ℝᵈ)] A_in)
    (hn_out : n =ᵐ[volume.restrict (Ω_out : Set ℝᵈ)] n_out)
    (hn_in : n =ᵐ[volume.restrict (Ω_in : Set ℝᵈ)] n_in)
    {Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω} {α : ℝ}
    (hB : InnerProductSpace.IsSesquilinearCoerciveWith α
      (helmholtzDtNFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ))
    (L_f : TauCeti.W12Complex volume Ω_in →L⋆[ℂ] ℂ)
    (g : ComplexTraceSpace Ω_in) (h : ComplexDualTraceSpace Ω_in)
    (L_bdy : TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ) :
    ∃! u : BrokenW12Complex Ω_out Ω_in,
      IsTransmissionWeakSolution hOut hIn A_out A_in n_out n_in k Λ L_f g h L_bdy u := by
  have hA_out_meas := (hA_meas.mono_measure (Measure.restrict_mono_set volume hOut)).congr hA_out
  have hA_in_meas := (hA_meas.mono_measure (Measure.restrict_mono_set volume hIn)).congr hA_in
  have hn_out_meas := (hn_meas.mono_measure (Measure.restrict_mono_set volume hOut)).congr hn_out
  have hn_in_meas := (hn_meas.mono_measure (Measure.restrict_mono_set volume hIn)).congr hn_in
  have hA_out_bdd := exists_bound_restrict hOut hA_bdd hA_out
  have hA_in_bdd := exists_bound_restrict hIn hA_bdd hA_in
  have hn_out_bdd := exists_scalar_bound_restrict hOut hn_bdd hn_out
  have hn_in_bdd := exists_scalar_bound_restrict hIn hn_bdd hn_in
  have heq : transmissionFormCLM Ω Ω_out Ω_in hOut hIn A_out A_in n_out n_in k
      hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
      hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd Λ =
      helmholtzDtNFormCLM Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ := by
    refine ContinuousLinearMap.ext fun w ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := transmissionFormCLM_apply Ω Ω_out Ω_in hOut hIn A_out A_in n_out n_in k
      hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
      hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd Λ w v
    have h2 := helmholtzDtNFormCLM_apply Ω A n k hA_meas hA_bdd hn_meas hn_bdd Λ w v
    have h3 := helmholtzVolumePairing_split_of_disjoint hOut hIn hDisj hNull A A_out A_in
      n n_out n_in k hA_meas hA_bdd hn_meas hn_bdd hA_out hA_in hn_out hn_in w v
    exact h1.trans ((congrArg (· - Λ (complexTraceL Ω w) (complexTraceL Ω v)) h3.symm).trans
      h2.symm)
  have hB' : InnerProductSpace.IsSesquilinearCoerciveWith α
      (transmissionFormCLM Ω Ω_out Ω_in hOut hIn A_out A_in n_out n_in k
        hA_out_meas hA_out_bdd hn_out_meas hn_out_bdd
        hA_in_meas hA_in_bdd hn_in_meas hn_in_bdd Λ) := by
    rw [heq]; exact hB
  exact existsUnique_transmissionWeakSolution_of_coercive hB' L_f g h L_bdy

end Transmission

/-! ### 3. Concrete 0-Axiom Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness in arbitrary dimension `d` and arbitrary open domain `Ω` with `A ≡ I`,
`n ≡ 1`, `k = i`, and any nonpositive self-adjoint DtN operator `Λ`. -/
theorem isReCoerciveWith_helmholtzDtNFormCLM_one_I {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (Λ : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω)
    (hΛ : IsNonpositiveSelfAdjointDtN Ω Λ) :
    InnerProductSpace.IsReCoerciveWith 1
      (helmholtzDtNFormCLM Ω
        (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) (fun _ ↦ (1 : ℂ)) Complex.I
        aestronglyMeasurable_const
        ⟨1, zero_le_one, Eventually.of_forall fun _ i j ↦ by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
        aestronglyMeasurable_const
        ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩ Λ) := by
  have hcoerc := isReCoerciveWith_helmholtzDtNFormCLM Ω
    (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) (fun _ ↦ (1 : ℂ)) Complex.I
    aestronglyMeasurable_const
    ⟨1, zero_le_one, Eventually.of_forall fun _ i j ↦ by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
    aestronglyMeasurable_const
    ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩
    Λ zero_lt_one zero_lt_one
    (Eventually.of_forall fun _ ξ ↦ ?_)
    (Eventually.of_forall fun _ ↦ ?_) hΛ
  · simpa only [min_self] using hcoerc
  · have hsum : (∑ i : Fin d, ∑ j : Fin d,
        (1 : Matrix (Fin d) (Fin d) ℂ) i j * ξ j * starRingEnd ℂ (ξ i)) =
        ∑ i : Fin d, ((‖ξ i‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp [Complex.mul_conj', ← Complex.ofReal_pow]
      · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, ← Complex.ofReal_sum, Complex.ofReal_re, one_mul]
  · simp [Complex.I_sq]

/-- Concrete 1D positive witness on `Ω = ⊤` with `A = 1`, `n = 1`, `k = i`, `Λ = 0`. -/
theorem isReCoerciveWith_helmholtzDtN_witness :
    InnerProductSpace.IsReCoerciveWith 1
      (helmholtzDtNFormCLM (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ (1 : ℂ)) Complex.I
        aestronglyMeasurable_const
        ⟨1, zero_le_one, Eventually.of_forall fun _ i j ↦ by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
        aestronglyMeasurable_const
        ⟨1, zero_le_one, Eventually.of_forall fun _ ↦ by simp⟩ 0) :=
  isReCoerciveWith_helmholtzDtNFormCLM_one_I
    (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) 0 (isNonpositiveSelfAdjointDtN_zero _)

/-- Concrete 1D well-posedness witness on `Ω = ⊤` with `A = 1`, `n = 1`, `k = i`, `Λ = 0`. -/
theorem existsUnique_helmholtzWeakSolution_witness
    (L : TauCeti.W12Complex volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) →L⋆[ℂ] ℂ) :
    (∃! u : TauCeti.W12Complex volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1))),
      IsHelmholtzWeakSolution (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ (1 : ℂ)) Complex.I 0 L u) ∧
    (∀ u : TauCeti.W12Complex volume (⊤ : Opens (EuclideanSpace ℝ (Fin 1))),
      IsHelmholtzWeakSolution (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
        (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ (1 : ℂ)) Complex.I 0 L u →
      ‖u‖ ≤ ‖L‖) := by
  have hcoerc := InnerProductSpace.IsReCoerciveWith.isSesquilinearCoerciveWith
    isReCoerciveWith_helmholtzDtN_witness
  refine ⟨existsUnique_helmholtzWeakSolution_of_coercive hcoerc L, fun u hu ↦ ?_⟩
  simpa using norm_helmholtzWeakSolution_le_of_coercive hcoerc hu

/-- On any nonempty open set `Ω ⊆ ℝᵈ`, `TauCeti.W12Complex volume Ω` is nontrivial. -/
theorem nontrivial_w12Complex_of_nonempty {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    Nontrivial (TauCeti.W12Complex volume Ω) := by
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin d)))) (Omega := Ω) (p := 2) hΩ
  refine ⟨⟨TauCeti.W12Complex.mk w.1 0, 0, fun hzero ↦ ?_⟩⟩
  apply hw; apply Lp.ext
  have hval0 : TauCeti.W12Complex.value (0 : TauCeti.W12Complex volume Ω) = 0 := by
    rw [← TauCeti.W12Complex.valueL_apply, map_zero]
  have hre_val : TauCeti.W12Complex.value (TauCeti.W12Complex.mk w.1 0) = 0 := by
    rw [hzero, hval0]
  filter_upwards [TauCeti.W12Complex.re_value_apply_ae (TauCeti.W12Complex.mk w.1 0),
    Lp.ext_iff.mp hre_val,
    Lp.coeFn_zero ℂ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    with x hre hv hzC hzR
  rw [TauCeti.W12Complex.re_mk] at hre
  rw [← hre, hv, hzC, hzR]; simp

/-- Negative witness in arbitrary dimension `d` on any nonempty open set `Ω` with `A = 0`,
`n = 0`, `Λ = 0`. -/
theorem not_isSesquilinearCoercive_helmholtzDtN_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (k : ℂ) :
    ¬ InnerProductSpace.IsSesquilinearCoercive
      (helmholtzDtNFormCLM Ω
        (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) (fun _ ↦ (0 : ℂ)) k
        aestronglyMeasurable_const ⟨0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩
        aestronglyMeasurable_const ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩ 0) := by
  have : Nontrivial (TauCeti.W12Complex volume Ω) := nontrivial_w12Complex_of_nonempty hΩ
  have hzero :
      helmholtzDtNFormCLM Ω
        (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) (fun _ ↦ (0 : ℂ)) k
        aestronglyMeasurable_const ⟨0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩
        aestronglyMeasurable_const ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩ 0 = 0 := by
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    have h1 := helmholtzDtNFormCLM_apply Ω
      (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) (fun _ ↦ (0 : ℂ)) k
      aestronglyMeasurable_const ⟨0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩
      aestronglyMeasurable_const ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩ 0 u v
    have h0 : helmholtzVolumePairing (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℂ)) (fun _ ↦ (0 : ℂ)) k
        u v - (0 : ComplexTraceSpace Ω →L[ℂ] ComplexDualTraceSpace Ω) (complexTraceL Ω u)
          (complexTraceL Ω v) = 0 := by
      rw [helmholtzVolumePairing_def]
      simp [matrixComplexGradInner_apply]
    have h2 : ((0 : TauCeti.W12Complex volume Ω →L[ℂ] TauCeti.W12Complex volume Ω →L⋆[ℂ] ℂ) u) v =
        0 := rfl
    exact h1.trans (h0.trans h2.symm)
  rw [hzero]
  exact InnerProductSpace.not_isSesquilinearCoercive_zero

/-- Concrete 1D negative witness on `Ω = ⊤` with `A = 0`, `n = 0`, `Λ = 0`. -/
theorem not_isSesquilinearCoercive_helmholtzDtN_witness (k : ℂ) :
    ¬ InnerProductSpace.IsSesquilinearCoercive
      (helmholtzDtNFormCLM (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
        (fun _ ↦ (0 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ (0 : ℂ)) k
        aestronglyMeasurable_const ⟨0, le_rfl, Eventually.of_forall fun _ _ _ ↦ by simp⟩
        aestronglyMeasurable_const ⟨0, le_rfl, Eventually.of_forall fun _ ↦ by simp⟩ 0) :=
  not_isSesquilinearCoercive_helmholtzDtN_zero ⟨(0 : EuclideanSpace ℝ (Fin 1)), trivial⟩ k

end Witnesses

end

end EllipticHomogenization

end
