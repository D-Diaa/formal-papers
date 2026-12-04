/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kudla–Millson Schwartz Forms, Weil Covariance, and Special-Cycle Poincaré Pairing

Kudla–Millson rapid-decay Schwartz `(1, 1)`-forms `φ_{KM}` on signature `(d, 1)` Hermitian spaces,
exact weight-`(d + 1)` Weil-representation covariance under `U(1, 1)` / `SL_2(ℝ)`, and normal-fiber
Thom integration / Poincaré duality pairing with special divisors `Z(m)`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hermitian Space & Majorant**: `sigDiag`, `sigInner`, `sigQuad`, `IsSigUnitary`, `posProj`,
   `negProj`, `sigMajorant`; Sylvester positivity on `z^⊥`, `|sigQuad x| ≤ sigMajorant z x`, and
   `U(d, 1)`-equivariance.
2. **Kudla–Millson Form `φ_{KM}`**: `kmForm`, `kmTraceForm`; constant term `-ω_K` at `x = 0`,
   `U(1)` and `U(d, 1)` invariance, sesquilinearity, rapid Schwartz decay, and `L^1`-integrability.
3. **Weil Representation Covariance**: `weilUnipotent`, `weilDilation`, `weilUpperHalf`,
   `weilFourier`, `weilInversion`, `weilCentralPhase`; 1D/2D Hermite–Gaussian Fourier transforms
   and exact eigenfunction theorem `ω(S) φ_{KM} = (-I)^(d + 1) φ_{KM}` for all `d : ℕ`.
4. **Thom Normal Integral & Poincaré Pairing**: normal-disk pullback `kmNormalDensity`, exact
   Thom integral `exp(-π m)` (`m > 0`) and negative-norm vanishing `0`, `U(d, 1)`-invariant theta
   sums, Poincaré pairing `kmCyclePairing_eq_thom_integral`, and signature `(2, 1)` witness.

## References

* S. S. Kudla and J. J. Millson, *The theta correspondence and harmonic forms. I*, Math. Ann.
  **274** (1986), no. 3, 353–378; *Intersection numbers of cycles on locally symmetric spaces and
  Fourier coefficients of holomorphic modular forms in several complex variables*, Publ. Math.
  IHÉS **71** (1990), 121–172.
* S. S. Kudla, *Central derivatives of Eisenstein series and height pairings*, Ann. of Math. (2)
  **146** (1997), no. 3, 545–646.
* J. H. Bruinier, B. Howard, S. S. Kudla, M. Rapoport, and T. Yang, *Modularity of generating
  series of divisors on unitary Shimura varieties*, Astérisque **421** (2020), 7–125.
-/

public noncomputable section

open Complex Filter Finset Matrix MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate Matrix Real

namespace PaperLib.KudlaMillsonTheta

/-! ### Section 1: Signature `(d, 1)` Hermitian Space, Orthogonal Splitting, and Majorant -/

/-- Diagonal signature `(d, 1)` matrix `diag(1, ..., 1, -1)` on `Fin (d + 1)`. -/
@[expose] def sigDiag (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  Matrix.diagonal fun i ↦ if i = Fin.last d then (-1 : ℂ) else 1
/-- Signature `(d, 1)` Hermitian inner product `∑_{i < d} conj(x_i) y_i - conj(x_d) y_d`. -/
@[expose] def sigInner {d : ℕ} (x y : Fin (d + 1) → ℂ) : ℂ :=
  ∑ i : Fin d, conj (x i.castSucc) * y i.castSucc - conj (x (Fin.last d)) * y (Fin.last d)
/-- Signature `(d, 1)` real Hermitian quadratic form `∑_{i < d} ‖x_i‖^2 - ‖x_d‖^2`. -/
@[expose] def sigQuad {d : ℕ} (x : Fin (d + 1) → ℂ) : ℝ :=
  ∑ i : Fin d, ‖x i.castSucc‖ ^ 2 - ‖x (Fin.last d)‖ ^ 2
/-- Standard Euclidean norm squared `∑_i ‖x_i‖^2` on `ℂ^{d+1}`. -/
@[expose] def euclidNormSq {d : ℕ} (x : Fin (d + 1) → ℂ) : ℝ := ∑ i : Fin (d + 1), ‖x i‖ ^ 2
/-- Predicate `g ∈ U(d, 1)`: `gᴴ * sigDiag d * g = sigDiag d`. -/
@[expose] def IsSigUnitary (d : ℕ) (g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) : Prop :=
  gᴴ * sigDiag d * g = sigDiag d
/-- Standard negative-line base vector `e_d = (0, ..., 0, 1) ∈ ℂ^{d+1}` with `sigQuad e_d = -1`. -/
@[expose] def baseNegVec (d : ℕ) : Fin (d + 1) → ℂ := Pi.single (Fin.last d) 1
/-- Orthogonal projection of `x` onto the negative complex line `ℂ z`. -/
@[expose] def negProj {d : ℕ} (z x : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ :=
  (sigInner z x / (sigQuad z : ℂ)) • z
/-- Orthogonal projection of `x` onto the positive hyperplane `z^⊥`. -/
@[expose] def posProj {d : ℕ} (z x : Fin (d + 1) → ℂ) : Fin (d + 1) → ℂ := x - negProj z x
/-- Positive-definite Hermitian majorant `M_z(x) = Q(posProj z x) - Q(negProj z x)`. -/
@[expose] def sigMajorant {d : ℕ} (z x : Fin (d + 1) → ℂ) : ℝ :=
  sigQuad (posProj z x) - sigQuad (negProj z x)

/-- Matrix expression `sigInner x y = star x ⬝ᵥ (sigDiag d *ᵥ y)`. -/
theorem sigInner_eq_dotProduct {d : ℕ} (x y : Fin (d + 1) → ℂ) :
    sigInner x y = star x ⬝ᵥ (sigDiag d *ᵥ y) := by
  unfold sigInner sigDiag; rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Pi.star_apply, RCLike.star_def, mulVec_diagonal, Fin.castSucc_ne_last, ↓reduceIte,
    one_mul, neg_mul, mul_neg]; ring

/-- `sigInner x x` equals `(sigQuad x : ℂ)`. -/
theorem sigInner_self {d : ℕ} (x : Fin (d + 1) → ℂ) : sigInner x x = (sigQuad x : ℂ) := by
  unfold sigInner sigQuad
  simp_rw [show ∀ c : ℂ, conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) from fun c ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
  push_cast; rfl

/-- Conjugate symmetry `conj (sigInner x y) = sigInner y x`. -/
theorem sigInner_conj_symm {d : ℕ} (x y : Fin (d + 1) → ℂ) :
    conj (sigInner x y) = sigInner y x := by
  unfold sigInner
  simp only [map_sub, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  congr 1; exacts [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, mul_comm _ _]

/-- Additivity in the left argument of `sigInner`. -/
theorem sigInner_add_left {d : ℕ} (x₁ x₂ y : Fin (d + 1) → ℂ) :
    sigInner (x₁ + x₂) y = sigInner x₁ y + sigInner x₂ y := by
  unfold sigInner; simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
/-- Additivity in the right argument of `sigInner`. -/
theorem sigInner_add_right {d : ℕ} (x y₁ y₂ : Fin (d + 1) → ℂ) :
    sigInner x (y₁ + y₂) = sigInner x y₁ + sigInner x y₂ := by
  unfold sigInner; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
/-- Conjugate-linearity in the left argument of `sigInner`. -/
theorem sigInner_smul_left {d : ℕ} (c : ℂ) (x y : Fin (d + 1) → ℂ) :
    sigInner (c • x) y = conj c * sigInner x y := by
  unfold sigInner
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]; ring
/-- Linearity in the right argument of `sigInner`. -/
theorem sigInner_smul_right {d : ℕ} (c : ℂ) (x y : Fin (d + 1) → ℂ) :
    sigInner x (c • y) = c * sigInner x y := by
  unfold sigInner; simp only [Pi.smul_apply, smul_eq_mul]
  simp_rw [show ∀ i : Fin d, conj (x i.castSucc) * (c * y i.castSucc) =
    c * (conj (x i.castSucc) * y i.castSucc) from fun _ ↦ by ring, ← Finset.mul_sum]; ring
private lemma sigInner_sub_right {d : ℕ} (x y₁ y₂ : Fin (d + 1) → ℂ) :
    sigInner x (y₁ - y₂) = sigInner x y₁ - sigInner x y₂ := by
  rw [sub_eq_add_neg, sigInner_add_right, show -y₂ = (-1 : ℂ) • y₂ by simp, sigInner_smul_right]
  ring
/-- Scaling law `sigQuad (c • x) = ‖c‖^2 * sigQuad x`. -/
theorem sigQuad_smul {d : ℕ} (c : ℂ) (x : Fin (d + 1) → ℂ) :
    sigQuad (c • x) = ‖c‖ ^ 2 * sigQuad x := by
  unfold sigQuad; simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]; ring
/-- Non-negativity of `euclidNormSq`. -/
theorem euclidNormSq_nonneg {d : ℕ} (x : Fin (d + 1) → ℂ) : 0 ≤ euclidNormSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- The identity matrix belongs to `U(d, 1)`. -/
theorem isSigUnitary_one (d : ℕ) : IsSigUnitary d 1 := by simp [IsSigUnitary]

/-- `U(d, 1)` is closed under matrix multiplication. -/
theorem isSigUnitary_mul {d : ℕ} {g₁ g₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (h₁ : IsSigUnitary d g₁) (h₂ : IsSigUnitary d g₂) : IsSigUnitary d (g₁ * g₂) := by
  calc (g₁ * g₂)ᴴ * sigDiag d * (g₁ * g₂)
      = g₂ᴴ * (g₁ᴴ * sigDiag d * g₁) * g₂ := by simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = g₂ᴴ * sigDiag d * g₂ := by rw [h₁]
    _ = sigDiag d := h₂

/-- `U(d, 1)`-invariance of `sigInner`. -/
theorem sigInner_mulVec_of_isSigUnitary {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) (x y : Fin (d + 1) → ℂ) :
    sigInner (g *ᵥ x) (g *ᵥ y) = sigInner x y := by
  rw [sigInner_eq_dotProduct, sigInner_eq_dotProduct, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hg]

/-- `U(d, 1)`-invariance of `sigQuad`. -/
theorem sigQuad_mulVec_of_isSigUnitary {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) (x : Fin (d + 1) → ℂ) : sigQuad (g *ᵥ x) = sigQuad x :=
  Complex.ofReal_injective (by
    rw [← sigInner_self, ← sigInner_self, sigInner_mulVec_of_isSigUnitary hg])

/-- `sigQuad (baseNegVec d) = -1`. -/
@[simp] theorem sigQuad_baseNegVec (d : ℕ) : sigQuad (baseNegVec d) = -1 := by
  unfold sigQuad baseNegVec; simp

/-- `sigInner (baseNegVec d) x = -x (Fin.last d)`. -/
@[simp] theorem sigInner_baseNegVec_left {d : ℕ} (x : Fin (d + 1) → ℂ) :
    sigInner (baseNegVec d) x = -x (Fin.last d) := by unfold sigInner baseNegVec; simp

/-- Orthogonal splitting `posProj z x + negProj z x = x`. -/
theorem posProj_add_negProj {d : ℕ} (z x : Fin (d + 1) → ℂ) :
    posProj z x + negProj z x = x := sub_add_cancel x (negProj z x)

/-- Orthogonality `sigInner z (posProj z x) = 0` whenever `sigQuad z ≠ 0`. -/
theorem sigInner_posProj_eq_zero {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z ≠ 0)
    (x : Fin (d + 1) → ℂ) : sigInner z (posProj z x) = 0 := by
  rw [posProj, negProj, sigInner_sub_right, sigInner_smul_right, sigInner_self,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz), sub_self]

/-- Projective invariance of `negProj` under nonzero scaling of `z`. -/
theorem negProj_smul_base {d : ℕ} {c : ℂ} (hc : c ≠ 0) (z x : Fin (d + 1) → ℂ) :
    negProj (c • z) x = negProj z x := by
  unfold negProj; rw [sigInner_smul_left, sigQuad_smul, Complex.ofReal_mul, smul_smul]
  have hcc : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnc : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))
  congr 1; rw [div_mul_eq_mul_div, mul_comm _ c, ← mul_assoc, mul_comm c, hcc,
    mul_div_mul_left _ _ hnc]

/-- Projective invariance of `posProj` under nonzero scaling of `z`. -/
theorem posProj_smul_base {d : ℕ} {c : ℂ} (hc : c ≠ 0) (z x : Fin (d + 1) → ℂ) :
    posProj (c • z) x = posProj z x := by simp [posProj, negProj_smul_base hc]

/-- `U(d, 1)`-equivariance of `posProj`. -/
theorem posProj_mulVec {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) (z x : Fin (d + 1) → ℂ) :
    posProj (g *ᵥ z) (g *ᵥ x) = g *ᵥ posProj z x := by
  unfold posProj negProj
  rw [sigInner_mulVec_of_isSigUnitary hg, sigQuad_mulVec_of_isSigUnitary hg,
    ← Matrix.mulVec_smul, ← Matrix.mulVec_sub]

/-- Linearity of `posProj z` under complex scaling. -/
theorem posProj_smul {d : ℕ} (c : ℂ) (z x : Fin (d + 1) → ℂ) :
    posProj z (c • x) = c • posProj z x := by
  unfold posProj negProj; rw [sigInner_smul_right, mul_div_assoc, mul_smul, smul_sub]

/-- Quadratic norm of `negProj z x`. -/
theorem sigQuad_negProj {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z ≠ 0)
    (x : Fin (d + 1) → ℂ) : sigQuad (negProj z x) = ‖sigInner z x‖ ^ 2 / sigQuad z := by
  unfold negProj; rw [sigQuad_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  field_simp [hz]

/-- Orthogonal Pythagorean identity `sigQuad x = sigQuad (posProj z x) + sigQuad (negProj z x)`. -/
theorem sigQuad_eq_posProj_add_negProj {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z ≠ 0)
    (x : Fin (d + 1) → ℂ) : sigQuad x = sigQuad (posProj z x) + sigQuad (negProj z x) := by
  apply Complex.ofReal_injective; push_cast
  rw [← sigInner_self, ← sigInner_self, ← sigInner_self]
  conv_lhs => rw [← posProj_add_negProj z x]
  have h1 : sigInner (negProj z x) (posProj z x) = 0 := by
    rw [negProj, sigInner_smul_left, sigInner_posProj_eq_zero hz, mul_zero]
  have h2 : sigInner (posProj z x) (negProj z x) = 0 := by
    rw [← Complex.conj_conj (sigInner _ _), sigInner_conj_symm, h1, map_zero]
  rw [sigInner_add_left, sigInner_add_right, sigInner_add_right, h1, h2]; ring

/-- Explicit formula `sigMajorant z x = sigQuad x + 2 * (‖sigInner z x‖^2 / (-sigQuad z))`. -/
theorem sigMajorant_eq {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z ≠ 0) (x : Fin (d + 1) → ℂ) :
    sigMajorant z x = sigQuad x + 2 * (‖sigInner z x‖ ^ 2 / (-sigQuad z)) := by
  unfold sigMajorant; have hpy := sigQuad_eq_posProj_add_negProj hz x
  rw [sigQuad_negProj hz x] at hpy ⊢; rw [div_neg]; linarith

private lemma orth_cs_bound {d : ℕ} {z w : Fin (d + 1) → ℂ} (horth : sigInner z w = 0) :
    ‖z (Fin.last d)‖ ^ 2 * ‖w (Fin.last d)‖ ^ 2 ≤
      (∑ i : Fin d, ‖z i.castSucc‖ ^ 2) * (∑ i : Fin d, ‖w i.castSucc‖ ^ 2) := by
  have h1 : ‖∑ i : Fin d, conj (z i.castSucc) * w i.castSucc‖ ≤
      ∑ i : Fin d, ‖z i.castSucc‖ * ‖w i.castSucc‖ :=
    le_trans (norm_sum_le _ _) (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by simp))
  have hcs := le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d ↦ ‖z i.castSucc‖)
      (fun i : Fin d ↦ ‖w i.castSucc‖))
  rwa [sub_eq_zero.mp horth, norm_mul, Complex.norm_conj, mul_pow] at hcs

/-- Sylvester positivity on `z^⊥`: `sigQuad z < 0` and `sigInner z w = 0` imply `0 ≤ sigQuad w`. -/
theorem sigQuad_nonneg_of_orth {d : ℕ} {z w : Fin (d + 1) → ℂ}
    (hz : sigQuad z < 0) (horth : sigInner z w = 0) : 0 ≤ sigQuad w := by
  have hsz : ∑ i : Fin d, ‖z i.castSucc‖ ^ 2 < ‖z (Fin.last d)‖ ^ 2 := by
    unfold sigQuad at hz; linarith
  have hzd : 0 < ‖z (Fin.last d)‖ ^ 2 :=
    lt_of_le_of_lt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsz
  unfold sigQuad; linarith [le_of_mul_le_mul_left (le_trans (orth_cs_bound horth)
    (mul_le_mul_of_nonneg_right hsz.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) hzd]

/-- Strict positive-definiteness on `z^⊥`: `sigQuad w = 0` with `sigInner z w = 0` gives `w = 0`. -/
theorem eq_zero_of_orth_of_sigQuad_eq_zero {d : ℕ} {z w : Fin (d + 1) → ℂ}
    (hz : sigQuad z < 0) (horth : sigInner z w = 0) (hw : sigQuad w = 0) : w = 0 := by
  have hsz : ∑ i : Fin d, ‖z i.castSucc‖ ^ 2 < ‖z (Fin.last d)‖ ^ 2 := by
    unfold sigQuad at hz; linarith
  have hsw : ∑ i : Fin d, ‖w i.castSucc‖ ^ 2 = ‖w (Fin.last d)‖ ^ 2 := by
    unfold sigQuad at hw; linarith
  have hcs := orth_cs_bound horth; rw [← hsw] at hcs
  have hw0 : ∑ i : Fin d, ‖w i.castSucc‖ ^ 2 = 0 := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_right hsz (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Ne.symm hne))]
  ext i; refine Fin.lastCases (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))) (fun j ↦ ?_) i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    sq_nonneg _).mp hw0 j (Finset.mem_univ j)))

/-- Non-negativity `0 ≤ sigQuad (posProj z x)` for every negative line `z`. -/
theorem sigQuad_posProj_nonneg {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z < 0)
    (x : Fin (d + 1) → ℂ) : 0 ≤ sigQuad (posProj z x) :=
  sigQuad_nonneg_of_orth hz (sigInner_posProj_eq_zero hz.ne x)

private lemma sigQuad_negProj_nonpos {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z < 0)
    (x : Fin (d + 1) → ℂ) : sigQuad (negProj z x) ≤ 0 := by
  rw [sigQuad_negProj hz.ne x]; exact div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hz.le

/-- Positive-definiteness `0 ≤ sigMajorant z x` for every negative line `z`. -/
theorem sigMajorant_nonneg {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z < 0)
    (x : Fin (d + 1) → ℂ) : 0 ≤ sigMajorant z x := by
  unfold sigMajorant; linarith [sigQuad_posProj_nonneg hz x, sigQuad_negProj_nonpos hz x]

/-- Strict positive-definiteness `sigMajorant z x = 0 ↔ x = 0` for every negative line `z`. -/
theorem sigMajorant_eq_zero_iff {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z < 0)
    (x : Fin (d + 1) → ℂ) : sigMajorant z x = 0 ↔ x = 0 := by
  constructor
  · intro h; have := sigQuad_posProj_nonneg hz x; have := sigQuad_negProj_nonpos hz x
    have hpx := eq_zero_of_orth_of_sigQuad_eq_zero hz (sigInner_posProj_eq_zero hz.ne x)
      (by unfold sigMajorant at h; linarith)
    have hin : sigInner z x = 0 := (div_eq_zero_iff.mp (by
      rw [← sigQuad_negProj hz.ne x]; unfold sigMajorant at h; linarith)).elim
      (fun hsq ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)) (fun hz0 ↦ absurd hz0 hz.ne)
    rw [← posProj_add_negProj z x, hpx, zero_add]; simp [negProj, hin]
  · rintro rfl; simp [sigMajorant, posProj, negProj, sigInner, sigQuad]

/-- The majorant dominates the indefinite quadratic form: `|sigQuad x| ≤ sigMajorant z x`. -/
theorem abs_sigQuad_le_sigMajorant {d : ℕ} {z : Fin (d + 1) → ℂ} (hz : sigQuad z < 0)
    (x : Fin (d + 1) → ℂ) : |sigQuad x| ≤ sigMajorant z x := by
  have := sigQuad_posProj_nonneg hz x; have := sigQuad_negProj_nonpos hz x
  have := sigQuad_eq_posProj_add_negProj hz.ne x
  unfold sigMajorant; rw [abs_le]; constructor <;> linarith

/-- Projective invariance of `sigMajorant` in `z`. -/
theorem sigMajorant_smul_base {d : ℕ} {c : ℂ} (hc : c ≠ 0) (z x : Fin (d + 1) → ℂ) :
    sigMajorant (c • z) x = sigMajorant z x := by
  simp [sigMajorant, posProj_smul_base hc, negProj_smul_base hc]

/-- `U(d, 1)`-invariance of `sigMajorant`. -/
theorem sigMajorant_mulVec {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) (z x : Fin (d + 1) → ℂ) :
    sigMajorant (g *ᵥ z) (g *ᵥ x) = sigMajorant z x := by
  unfold sigMajorant
  have hn : negProj (g *ᵥ z) (g *ᵥ x) = g *ᵥ negProj z x := by
    unfold negProj; rw [sigInner_mulVec_of_isSigUnitary hg, sigQuad_mulVec_of_isSigUnitary hg,
      ← Matrix.mulVec_smul]
  rw [posProj_mulVec hg, hn, sigQuad_mulVec_of_isSigUnitary hg, sigQuad_mulVec_of_isSigUnitary hg]

/-- Scaling law `sigMajorant z (c • x) = ‖c‖^2 * sigMajorant z x`. -/
theorem sigMajorant_smul_vec {d : ℕ} (c : ℂ) (z x : Fin (d + 1) → ℂ) :
    sigMajorant z (c • x) = ‖c‖ ^ 2 * sigMajorant z x := by
  unfold sigMajorant
  have hn : negProj z (c • x) = c • negProj z x := by
    unfold negProj; rw [sigInner_smul_right, mul_div_assoc, mul_smul]
  rw [posProj_smul, hn, sigQuad_smul, sigQuad_smul]; ring

/-- At `baseNegVec d`, `sigMajorant` equals `euclidNormSq x`. -/
theorem sigMajorant_baseNegVec {d : ℕ} (x : Fin (d + 1) → ℂ) :
    sigMajorant (baseNegVec d) x = euclidNormSq x := by
  rw [sigMajorant_eq (by rw [sigQuad_baseNegVec]; norm_num), sigQuad_baseNegVec,
    sigInner_baseNegVec_left, norm_neg, neg_neg, div_one]
  unfold sigQuad euclidNormSq; rw [Fin.sum_univ_castSucc]; ring

/-- At `baseNegVec d`, `posProj` drops the last coordinate. -/
theorem posProj_baseNegVec_apply {d : ℕ} (x : Fin (d + 1) → ℂ) (i : Fin (d + 1)) :
    posProj (baseNegVec d) x i = if i = Fin.last d then 0 else x i := by
  unfold posProj negProj; rw [sigQuad_baseNegVec, sigInner_baseNegVec_left]
  by_cases hi : i = Fin.last d <;> simp [baseNegVec, hi]

/-- At `baseNegVec d`, `sigQuad (posProj (baseNegVec d) x) = ∑_{i < d} ‖x_i‖^2`. -/
theorem sigQuad_posProj_baseNegVec {d : ℕ} (x : Fin (d + 1) → ℂ) :
    sigQuad (posProj (baseNegVec d) x) = ∑ i : Fin d, ‖x i.castSucc‖ ^ 2 := by
  unfold sigQuad; simp [posProj_baseNegVec_apply, Fin.castSucc_ne_last]

/-! ### Section 2: Kudla–Millson Rapid-Decay Schwartz `(1, 1)`-Form `φ_{KM}` -/

/-- Kudla–Millson Schwartz `(1, 1)`-form `φ_{KM}(x, z)(u, v)`. -/
@[expose] def kmForm {d : ℕ} (x z u v : Fin (d + 1) → ℂ) : ℂ :=
  ((2 * Real.pi : ℂ) * sigInner u (posProj z x) * sigInner (posProj z x) v - sigInner u v) *
    Complex.exp (-(Real.pi : ℂ) * (sigMajorant z x : ℂ))

/-- Kähler trace of `kmForm`: `(2π Q(x_+) - d) exp(-π M_z(x))`. -/
@[expose] def kmTraceForm {d : ℕ} (x z : Fin (d + 1) → ℂ) : ℝ :=
  (2 * Real.pi * sigQuad (posProj z x) - (d : ℝ)) * Real.exp (-Real.pi * sigMajorant z x)

/-- Standard tangent basis vector `e_i ∈ e_last^⊥` for `i : Fin d`. -/
@[expose] def stdTangentVec {d : ℕ} (i : Fin d) : Fin (d + 1) → ℂ := Pi.single i.castSucc 1

/-- Constant-term evaluation at `x = 0`: `kmForm 0 z u v = -sigInner u v` (`-ω_K`). -/
@[simp] theorem kmForm_zero_vec {d : ℕ} (z u v : Fin (d + 1) → ℂ) :
    kmForm 0 z u v = -sigInner u v := by
  simp [kmForm, sigMajorant, posProj, negProj, sigInner, sigQuad]

/-- `U(1)` central phase invariance: `kmForm (c • x) z u v = kmForm x z u v` for `‖c‖ = 1`. -/
theorem kmForm_unit_smul_vec {d : ℕ} {c : ℂ} (hc : ‖c‖ = 1) (x z u v : Fin (d + 1) → ℂ) :
    kmForm (c • x) z u v = kmForm x z u v := by
  unfold kmForm
  rw [posProj_smul, sigInner_smul_right, sigInner_smul_left, sigMajorant_smul_vec, hc, one_pow,
    one_mul]
  have hcc : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
  congr 1; linear_combination
    (2 * Real.pi : ℂ) * sigInner u (posProj z x) * sigInner (posProj z x) v * hcc

/-- Evenness `kmForm (-x) z u v = kmForm x z u v`. -/
theorem kmForm_neg_vec {d : ℕ} (x z u v : Fin (d + 1) → ℂ) :
    kmForm (-x) z u v = kmForm x z u v := by
  simpa using kmForm_unit_smul_vec (c := (-1 : ℂ)) (by simp) x z u v

/-- Projective invariance of `kmForm` in `z`. -/
theorem kmForm_smul_base {d : ℕ} {c : ℂ} (hc : c ≠ 0) (x z u v : Fin (d + 1) → ℂ) :
    kmForm x (c • z) u v = kmForm x z u v := by
  simp [kmForm, posProj_smul_base hc, sigMajorant_smul_base hc]

/-- `U(d, 1)`-equivariance of `kmForm`. -/
theorem kmForm_mulVec {d : ℕ} {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    (hg : IsSigUnitary d g) (x z u v : Fin (d + 1) → ℂ) :
    kmForm (g *ᵥ x) (g *ᵥ z) (g *ᵥ u) (g *ᵥ v) = kmForm x z u v := by
  unfold kmForm
  rw [posProj_mulVec hg, sigInner_mulVec_of_isSigUnitary hg, sigInner_mulVec_of_isSigUnitary hg,
    sigInner_mulVec_of_isSigUnitary hg, sigMajorant_mulVec hg]

/-- Hermitian symmetry `conj (kmForm x z u v) = kmForm x z v u`. -/
theorem kmForm_conj_symm {d : ℕ} (x z u v : Fin (d + 1) → ℂ) :
    conj (kmForm x z u v) = kmForm x z v u := by
  unfold kmForm
  rw [map_mul, map_sub, map_mul, map_mul, sigInner_conj_symm, sigInner_conj_symm,
    sigInner_conj_symm, map_mul, Complex.conj_ofReal, map_ofNat, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.conj_ofReal]; ring

/-- Additivity of `kmForm` in the right tangent slot `v`. -/
theorem kmForm_add_right {d : ℕ} (x z u v₁ v₂ : Fin (d + 1) → ℂ) :
    kmForm x z u (v₁ + v₂) = kmForm x z u v₁ + kmForm x z u v₂ := by
  unfold kmForm; rw [sigInner_add_right, sigInner_add_right]; ring
/-- Linearity of `kmForm` in the right tangent slot `v`. -/
theorem kmForm_smul_right {d : ℕ} (c : ℂ) (x z u v : Fin (d + 1) → ℂ) :
    kmForm x z u (c • v) = c * kmForm x z u v := by
  unfold kmForm; rw [sigInner_smul_right, sigInner_smul_right]; ring
/-- Additivity of `kmForm` in the left tangent slot `u`. -/
theorem kmForm_add_left {d : ℕ} (x z u₁ u₂ v : Fin (d + 1) → ℂ) :
    kmForm x z (u₁ + u₂) v = kmForm x z u₁ v + kmForm x z u₂ v := by
  unfold kmForm; rw [sigInner_add_left, sigInner_add_left]; ring
/-- Conjugate-linearity of `kmForm` in the left tangent slot `u`. -/
theorem kmForm_smul_left {d : ℕ} (c : ℂ) (x z u v : Fin (d + 1) → ℂ) :
    kmForm x z (c • u) v = conj c * kmForm x z u v := by
  unfold kmForm; rw [sigInner_smul_left, sigInner_smul_left]; ring

/-- Coordinate formula for `kmForm` at `baseNegVec d` on standard tangent basis vectors. -/
theorem kmForm_baseNegVec_stdTangentVec {d : ℕ} (x : Fin (d + 1) → ℂ) (i j : Fin d) :
    kmForm x (baseNegVec d) (stdTangentVec i) (stdTangentVec j) =
      ((2 * Real.pi : ℂ) * x i.castSucc * conj (x j.castSucc) -
        if i = j then 1 else 0) * Complex.exp (-(Real.pi : ℂ) * (euclidNormSq x : ℂ)) := by
  unfold kmForm stdTangentVec; rw [sigMajorant_baseNegVec]
  have h1 : sigInner (Pi.single i.castSucc (1 : ℂ)) (posProj (baseNegVec d) x) = x i.castSucc := by
    unfold sigInner; simp [Pi.single_apply, posProj_baseNegVec_apply, Fin.castSucc_ne_last]
  have h2 : sigInner (posProj (baseNegVec d) x) (Pi.single j.castSucc (1 : ℂ)) =
      conj (x j.castSucc) := by
    unfold sigInner; simp [Pi.single_apply, posProj_baseNegVec_apply, Fin.castSucc_ne_last]
  have h3 : sigInner (Pi.single i.castSucc (1 : ℂ)) (Pi.single j.castSucc (1 : ℂ)) =
      if i = j then 1 else 0 := by
    unfold sigInner
    rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm, map_zero, zero_mul, sub_zero,
      Finset.sum_eq_single i (fun k _ hki ↦ by
        simp [Pi.single_eq_of_ne (show k.castSucc ≠ i.castSucc from fun h ↦
          hki (Fin.castSucc_injective d h))]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp [Pi.single_apply, Fin.castSucc_inj]
  rw [h1, h2, h3]

/-- Exact trace identity: summing `kmForm` over `stdTangentVec i` yields `kmTraceForm`. -/
theorem sum_kmForm_stdTangentVec_eq_kmTraceForm {d : ℕ} (x : Fin (d + 1) → ℂ) :
    ∑ i : Fin d, kmForm x (baseNegVec d) (stdTangentVec i) (stdTangentVec i) =
      (kmTraceForm x (baseNegVec d) : ℂ) := by
  simp only [kmForm_baseNegVec_stdTangentVec, ↓reduceIte, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold kmTraceForm; rw [sigQuad_posProj_baseNegVec, sigMajorant_baseNegVec]; push_cast
  congr 2; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- Decomposition of any tangent vector `u` (`u (Fin.last d) = 0`) in `stdTangentVec`. -/
theorem tangent_eq_sum_stdTangentVec {d : ℕ} {u : Fin (d + 1) → ℂ} (hu : u (Fin.last d) = 0) :
    u = ∑ i : Fin d, u i.castSucc • stdTangentVec i := by
  ext k; rw [Finset.sum_apply]
  refine Fin.lastCases ?_ (fun j ↦ ?_) k
  · rw [hu]; symm; exact Finset.sum_eq_zero fun _ _ ↦ by simp [stdTangentVec]
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [stdTangentVec, Pi.single_eq_of_ne (show j.castSucc ≠ i.castSucc from fun h ↦
        hij (Fin.castSucc_injective d h).symm)]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [stdTangentVec]

/-- Bilinear expansion of `kmForm` at `baseNegVec d` for tangent vectors `u, v ∈ e_last^⊥`. -/
theorem kmForm_baseNegVec_tangent_eq_sum {d : ℕ} (x : Fin (d + 1) → ℂ)
    {u v : Fin (d + 1) → ℂ} (hu : u (Fin.last d) = 0) (hv : v (Fin.last d) = 0) :
    kmForm x (baseNegVec d) u v =
      ∑ i : Fin d, ∑ j : Fin d, conj (u i.castSucc) * v j.castSucc *
        kmForm x (baseNegVec d) (stdTangentVec i) (stdTangentVec j) := by
  have hsum : ∀ (P : (Fin (d + 1) → ℂ) → ℂ), P 0 = 0 → (∀ a b, P (a + b) = P a + P b) →
      ∀ (s : Finset (Fin d)) (f : Fin d → Fin (d + 1) → ℂ),
        P (∑ i ∈ s, f i) = ∑ i ∈ s, P (f i) := by
    intro P h0 hadd s f; classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  conv_lhs => rw [tangent_eq_sum_stdTangentVec hu, tangent_eq_sum_stdTangentVec hv]
  rw [hsum (fun w ↦ kmForm x (baseNegVec d) w _) (by simp [kmForm, sigInner])
    (fun a b ↦ kmForm_add_left _ _ a b _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hsum (fun w ↦ kmForm x (baseNegVec d) _ w) (by simp [kmForm, sigInner])
    (fun a b ↦ kmForm_add_right _ _ _ a b)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [kmForm_smul_left, kmForm_smul_right, mul_assoc]

private lemma norm_sigInner_le_euclid {d : ℕ} (a b : Fin (d + 1) → ℂ) :
    ‖sigInner a b‖ ^ 2 ≤ euclidNormSq a * euclidNormSq b := by
  have h1 : ‖sigInner a b‖ ≤ ∑ i : Fin (d + 1), ‖a i‖ * ‖b i‖ := by
    unfold sigInner; rw [Fin.sum_univ_castSucc]
    have h2 := norm_sum_le Finset.univ (fun i : Fin d ↦ conj (a i.castSucc) * b i.castSucc)
    have h3 := norm_sub_le (∑ i : Fin d, conj (a i.castSucc) * b i.castSucc)
      (conj (a (Fin.last d)) * b (Fin.last d))
    simp only [norm_mul, Complex.norm_conj] at h2 h3; linarith
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖a i‖) (fun i ↦ ‖b i‖))

/-- Rapid polynomial-Gaussian bound for `kmForm` at `baseNegVec d`. -/
theorem norm_kmForm_baseNegVec_le {d : ℕ} (x u v : Fin (d + 1) → ℂ) :
    ‖kmForm x (baseNegVec d) u v‖ ≤
      (2 * Real.pi * euclidNormSq x + 1) * (euclidNormSq u + 1) * (euclidNormSq v + 1) *
        Real.exp (-Real.pi * euclidNormSq x) := by
  have hu0 := euclidNormSq_nonneg u; have hv0 := euclidNormSq_nonneg v
  have hx0 := euclidNormSq_nonneg x
  have hpos_euclid : euclidNormSq (posProj (baseNegVec d) x) ≤ euclidNormSq x :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [posProj_baseNegVec_apply]; by_cases hi : i = Fin.last d <;> simp [hi]
  have hinner_uv : ‖sigInner u v‖ ≤ (euclidNormSq u + 1) * (euclidNormSq v + 1) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      (le_trans (norm_sigInner_le_euclid u v) (by nlinarith [mul_nonneg hu0 hv0]))
  have hprod : ‖sigInner u (posProj (baseNegVec d) x)‖ * ‖sigInner (posProj (baseNegVec d) x) v‖ ≤
      euclidNormSq x * (euclidNormSq u + 1) * (euclidNormSq v + 1) := by
    have hu1 := le_trans (norm_sigInner_le_euclid u (posProj (baseNegVec d) x))
      (mul_le_mul_of_nonneg_left hpos_euclid hu0)
    have hv1 := le_trans (norm_sigInner_le_euclid (posProj (baseNegVec d) x) v)
      (mul_le_mul_of_nonneg_right hpos_euclid hv0)
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow]; exact le_trans (mul_le_mul hu1 hv1 (sq_nonneg _) (by positivity))
      (by nlinarith [sq_nonneg (euclidNormSq x), mul_nonneg hu0 hv0])
  unfold kmForm; rw [sigMajorant_baseNegVec, norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hpi : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have htri := le_trans (norm_sub_le ((2 * Real.pi : ℂ) * sigInner u (posProj (baseNegVec d) x) *
    sigInner (posProj (baseNegVec d) x) v) (sigInner u v))
    (by rw [norm_mul, norm_mul, hpi, mul_assoc])
  have hpi0 := Real.pi_pos; nlinarith

private lemma pow_mul_exp_neg_pi_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ k * Real.exp (-Real.pi * t) ≤ (k.factorial : ℝ) / Real.pi ^ k := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (Real.pi * t) (by positivity) k)
  have hexp : Real.exp (Real.pi * t) * Real.exp (-Real.pi * t) = 1 := by
    rw [← Real.exp_add, show Real.pi * t + -Real.pi * t = 0 by ring, Real.exp_zero]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-Real.pi * t)).le
  rw [mul_right_comm, hexp, one_mul, mul_pow, mul_assoc] at h2
  exact (le_div_iff₀' (pow_pos Real.pi_pos k)).mpr h2

/-- Rapid Schwartz decay of `kmForm` at `baseNegVec d`: for every polynomial degree `k : ℕ`,
`euclidNormSq x ^ k * ‖kmForm x e_last u v‖` is uniformly bounded on `ℂ^{d+1}`. -/
theorem kmForm_rapid_decay_baseNegVec {d : ℕ} (k : ℕ) (u v : Fin (d + 1) → ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin (d + 1) → ℂ,
      euclidNormSq x ^ k * ‖kmForm x (baseNegVec d) u v‖ ≤ C := by
  let A : ℝ := (euclidNormSq u + 1) * (euclidNormSq v + 1)
  have hA : 0 ≤ A := mul_nonneg (by linarith [euclidNormSq_nonneg u])
    (by linarith [euclidNormSq_nonneg v])
  refine ⟨(2 * Real.pi * (((k + 1).factorial : ℝ) / Real.pi ^ (k + 1)) +
      (k.factorial : ℝ) / Real.pi ^ k) * A, by positivity, fun x ↦ ?_⟩
  have hx := euclidNormSq_nonneg x
  have h1 := pow_mul_exp_neg_pi_le (k + 1) hx; have h0 := pow_mul_exp_neg_pi_le k hx
  have hkm := mul_le_mul_of_nonneg_left (norm_kmForm_baseNegVec_le x u v) (pow_nonneg hx k)
  have heq : euclidNormSq x ^ k * ((2 * Real.pi * euclidNormSq x + 1) * (euclidNormSq u + 1) *
      (euclidNormSq v + 1) * Real.exp (-Real.pi * euclidNormSq x)) =
      (2 * Real.pi * (euclidNormSq x ^ (k + 1) * Real.exp (-Real.pi * euclidNormSq x)) +
        euclidNormSq x ^ k * Real.exp (-Real.pi * euclidNormSq x)) * A := by
    dsimp [A]; rw [pow_succ]; ring
  rw [heq] at hkm; exact le_trans hkm (by gcongr)

/-! ### Section 3: Weil Representation of `U(1, 1)` / `SL_2(ℝ)` and Weight-`(d + 1)` Covariance -/

/-- Unipotent Weil operator `(ω(n(b)) φ)(x) = exp(π i b Q(x)) φ(x)`. -/
@[expose] def weilUnipotent {d : ℕ} (b : ℝ) (φ : (Fin (d + 1) → ℂ) → ℂ) (x : Fin (d + 1) → ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (b : ℂ) * (sigQuad x : ℂ)) * φ x
/-- Diagonal dilation Weil operator `(ω(a(t)) φ)(x) = t^(d + 1) φ(t • x)`. -/
@[expose] def weilDilation {d : ℕ} (t : ℝ) (φ : (Fin (d + 1) → ℂ) → ℂ) (x : Fin (d + 1) → ℂ) : ℂ :=
  (t : ℂ) ^ (d + 1) * φ ((t : ℂ) • x)
/-- Upper half-plane Borel Weil action `ω(n(u) a(√y)) φ` for `τ = u + i y` (`y > 0`). -/
@[expose] def weilUpperHalf {d : ℕ} (u y : ℝ) (φ : (Fin (d + 1) → ℂ) → ℂ)
    (x : Fin (d + 1) → ℂ) : ℂ := weilUnipotent u (weilDilation (Real.sqrt y) φ) x
/-- Hermitian Fourier transform `𝓕_h φ(y) = ∫_{ℂ^{d+1}} φ(x) exp(-2π i Re ⟨x, y⟩_{d, 1}) dx`. -/
@[expose] def weilFourier {d : ℕ} (φ : (Fin (d + 1) → ℂ) → ℂ) (y : Fin (d + 1) → ℂ) : ℂ :=
  ∫ x : Fin (d + 1) → ℂ,
    φ x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((sigInner x y).re : ℂ))
/-- Weil inversion operator `ω(S) φ = (-i)^d · i · 𝓕_h φ` for `S = (0 -1; 1 0) ∈ SL_2(ℝ)`. -/
@[expose] def weilInversion {d : ℕ} (φ : (Fin (d + 1) → ℂ) → ℂ) (y : Fin (d + 1) → ℂ) : ℂ :=
  (-Complex.I) ^ d * Complex.I * weilFourier φ y
/-- Central `U(1)` phase action `(ω(e^{i α} I_2) φ)(x) = φ(e^{i α} • x)`. -/
@[expose] def weilCentralPhase {d : ℕ} (α : ℝ) (φ : (Fin (d + 1) → ℂ) → ℂ)
    (x : Fin (d + 1) → ℂ) : ℂ := φ (Complex.exp (Complex.I * (α : ℂ)) • x)
/-- Unipotent identity `ω(n(0)) = id`. -/
@[simp] theorem weilUnipotent_zero {d : ℕ} (φ : (Fin (d + 1) → ℂ) → ℂ) :
    weilUnipotent 0 φ = φ := funext fun x ↦ by simp [weilUnipotent]
/-- Unipotent group law `ω(n(b₁)) ∘ ω(n(b₂)) = ω(n(b₁ + b₂))`. -/
theorem weilUnipotent_add {d : ℕ} (b₁ b₂ : ℝ) (φ : (Fin (d + 1) → ℂ) → ℂ) :
    weilUnipotent b₁ (weilUnipotent b₂ φ) = weilUnipotent (b₁ + b₂) φ := funext fun x ↦ by
  simp only [weilUnipotent, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
/-- Dilation identity `ω(a(1)) = id`. -/
@[simp] theorem weilDilation_one {d : ℕ} (φ : (Fin (d + 1) → ℂ) → ℂ) :
    weilDilation 1 φ = φ := funext fun x ↦ by simp [weilDilation]
/-- Dilation group law `ω(a(t₁)) ∘ ω(a(t₂)) = ω(a(t₁ * t₂))`. -/
theorem weilDilation_mul {d : ℕ} (t₁ t₂ : ℝ) (φ : (Fin (d + 1) → ℂ) → ℂ) :
    weilDilation t₁ (weilDilation t₂ φ) = weilDilation (t₁ * t₂) φ := funext fun x ↦ by
  simp only [weilDilation, smul_smul, Complex.ofReal_mul, mul_pow]; ring_nf
/-- Borel commutation relation `ω(a(t)) ∘ ω(n(b)) = ω(n(t^2 * b)) ∘ ω(a(t))` in `SL_2(ℝ)`. -/
theorem weilDilation_weilUnipotent_comm {d : ℕ} (t b : ℝ) (φ : (Fin (d + 1) → ℂ) → ℂ) :
    weilDilation t (weilUnipotent b φ) = weilUnipotent (t ^ 2 * b) (weilDilation t φ) := by
  ext x
  simp only [weilDilation, weilUnipotent, sigQuad_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [show (Real.pi : ℂ) * Complex.I * (b : ℂ) * ((t ^ 2 * sigQuad x : ℝ) : ℂ) =
    (Real.pi : ℂ) * Complex.I * ((t ^ 2 * b : ℝ) : ℂ) * (sigQuad x : ℂ) by push_cast; ring]; ring
/-- Central `U(1)` phase invariance of `kmForm`. -/
theorem weilCentralPhase_kmForm {d : ℕ} (α : ℝ) (z u v : Fin (d + 1) → ℂ) :
    weilCentralPhase α (fun x ↦ kmForm x z u v) = fun x ↦ kmForm x z u v := funext fun x ↦
  kmForm_unit_smul_vec (by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I α) x z u v

/-- Along the special divisor `Z(x)` (`sigInner z x = 0`), `weilUpperHalf` exhibits holomorphic
`exp(π i τ Q(x))` dependence. -/
theorem weilUpperHalf_kmForm_on_divisor {d : ℕ} {u y : ℝ} (hy : 0 ≤ y)
    {x z : Fin (d + 1) → ℂ} (hz : sigQuad z ≠ 0) (horth : sigInner z x = 0)
    (v₁ v₂ : Fin (d + 1) → ℂ) :
    weilUpperHalf u y (fun w ↦ kmForm w z v₁ v₂) x =
      (Real.sqrt y : ℂ) ^ (d + 1) *
        ((2 * Real.pi : ℂ) * (y : ℂ) * sigInner v₁ x * sigInner x v₂ - sigInner v₁ v₂) *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
          (sigQuad x : ℂ)) := by
  unfold weilUpperHalf weilUnipotent weilDilation kmForm; dsimp only
  have hpos : posProj z x = x := by simp [posProj, negProj, horth]
  have hmaj : sigMajorant z x = sigQuad x := by
    rw [sigMajorant_eq hz, horth, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero, add_zero]
  have hsq : (Real.sqrt y : ℂ) * (Real.sqrt y : ℂ) = (y : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hy]
  have hnorm_sq : ‖(Real.sqrt y : ℂ)‖ ^ 2 = y := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg y), Real.sq_sqrt hy]
  rw [posProj_smul, hpos, sigInner_smul_right, sigInner_smul_left, sigMajorant_smul_vec, hmaj,
    hnorm_sq, Complex.conj_ofReal]
  have hexp :
      Complex.exp ((Real.pi : ℂ) * Complex.I * (u : ℂ) * (sigQuad x : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * ((y * sigQuad x : ℝ) : ℂ)) =
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) *
          (sigQuad x : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [← hexp, ← hsq]; ring

/-! #### 1D and 2D Hermite–Gaussian Fourier Transforms -/

private def fKer (ξ x : ℝ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ))

private lemma fKer_eq_exp (ξ x : ℝ) :
    fKer ξ x = Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  unfold fKer; rw [← Complex.exp_add]; congr 1; ring

private lemma integrable_pow_mul_fKer (k : ℕ) (ξ : ℝ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ k * fKer ξ x) := by
  have h2k : Integrable (fun x : ℝ ↦ x ^ (2 * k) * Real.exp (-Real.pi * x ^ 2)) :=
    (integrable_rpow_mul_exp_neg_mul_sq (b := Real.pi) Real.pi_pos (s := ((2 * k : ℕ) : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])).congr
      (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_natCast])
  have hdom : Integrable (fun x : ℝ ↦ (x ^ (2 * k) + 1) * Real.exp (-Real.pi * x ^ 2)) :=
    (h2k.add (integrable_exp_neg_mul_sq Real.pi_pos)).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
  refine hdom.mono' (by unfold fKer; fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hre : (-(Real.pi : ℂ) * (x : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)).re = -Real.pi * x ^ 2 := by
    simp [Complex.sub_re, Complex.mul_re, pow_two]
  rw [fKer_eq_exp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases le_or_gt |x| 1 with hx1 | hx1
  · have : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; positivity
    linarith [pow_le_one₀ (abs_nonneg x) hx1 (n := k)]
  · have hle : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx1.le (by omega)
    have hsq : |x| ^ (2 * k) = x ^ (2 * k) := by rw [pow_mul, pow_mul, sq_abs]
    linarith

private lemma hasDerivAt_fKer (ξ x : ℝ) :
    HasDerivAt (fKer ξ)
      ((-2 * (Real.pi : ℂ) * (x : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * fKer ξ x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hsq : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by simpa using h1.fun_pow 2
  have hb : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ))
      (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) x := by
    convert h1.const_mul (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) using 1
    · ext t; ring
    · ring
  have hfun : fKer ξ = fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2 -
      2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ)) := funext (fKer_eq_exp ξ)
  rw [hfun]; convert ((hsq.const_mul (-(Real.pi : ℂ))).fun_sub hb).cexp using 1; dsimp only; ring

/-- 1D Gaussian Fourier eigenfunction `∫ e^{-π x^2 - 2π i x ξ} dx = e^{-π ξ^2}`. -/
theorem fourier1D_gaussian (ξ : ℝ) :
    ∫ x : ℝ, Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
  have hb : (-(Real.pi : ℂ)).re < 0 := by simpa using Real.pi_pos
  have hrew : ∀ x : ℝ, Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2 +
        (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * (x : ℂ) + 0) := fun x ↦ by
    rw [← Complex.exp_add]; congr 1; ring
  simp_rw [hrew]; rw [integral_cexp_quadratic hb (-2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) 0]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [neg_neg, div_self hpi, Complex.one_cpow, one_mul, zero_sub]
  congr 1; field_simp [hpi]; ring_nf; rw [Complex.I_sq]; ring

/-- 1D degree-1 Hermite–Gaussian Fourier transform. -/
theorem fourier1D_mul_gaussian (ξ : ℝ) :
    ∫ x : ℝ, (x : ℂ) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      -Complex.I * (ξ : ℂ) * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
  have hE0 : Integrable (fKer ξ) := by simpa using integrable_pow_mul_fKer 0 ξ
  have hE1 : Integrable (fun x : ℝ ↦ (x : ℂ) * fKer ξ x) := by
    simpa using integrable_pow_mul_fKer 1 ξ
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable (hasDerivAt_fKer ξ)
    (((hE1.const_mul (-2 * (Real.pi : ℂ))).sub
      (hE0.const_mul (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)))).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)) hE0
  have hsplit : (-2 * (Real.pi : ℂ)) * (∫ x : ℝ, (x : ℂ) * fKer ξ x) -
      (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * (∫ x : ℝ, fKer ξ x) = 0 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hE1.const_mul _) (hE0.const_mul _), ← hzero]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  rw [show ∫ x : ℝ, fKer ξ x = Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) from
    fourier1D_gaussian ξ] at hsplit
  have hpi : (-2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hres := mul_left_cancel₀ hpi
    (show (-2 * (Real.pi : ℂ)) * (∫ x : ℝ, (x : ℂ) * fKer ξ x) = (-2 * (Real.pi : ℂ)) *
      (-Complex.I * (ξ : ℂ) * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2)) by
      linear_combination hsplit)
  rw [← hres]; exact integral_congr_ae (ae_of_all _ fun x ↦ by unfold fKer; ring)

/-- 1D degree-2 Hermite–Gaussian Fourier eigenfunction. -/
theorem fourier1D_hermite2_gaussian (ξ : ℝ) :
    ∫ x : ℝ, ((4 * (Real.pi : ℂ) * (x : ℂ) ^ 2 - 1) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      -((4 * (Real.pi : ℂ) * (ξ : ℂ) ^ 2 - 1) *
        Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2)) := by
  have hE0 : Integrable (fKer ξ) := by simpa using integrable_pow_mul_fKer 0 ξ
  have hE1 : Integrable (fun x : ℝ ↦ (x : ℂ) * fKer ξ x) := by
    simpa using integrable_pow_mul_fKer 1 ξ
  have hE2 := integrable_pow_mul_fKer 2 ξ
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (t : ℂ) * fKer ξ t)
      ((1 - 2 * (Real.pi : ℂ) * (x : ℂ) ^ 2 -
        2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (x : ℂ)) * fKer ξ x) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    convert h1.fun_mul (hasDerivAt_fKer ξ x) using 1; ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv
    (((hE0.sub (hE2.const_mul (2 * (Real.pi : ℂ)))).sub
      (hE1.const_mul (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)))).congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)) hE1
  have h02 : Integrable (fun x : ℝ ↦ fKer ξ x - (2 * (Real.pi : ℂ)) * ((x : ℂ) ^ 2 * fKer ξ x)) :=
    hE0.sub (hE2.const_mul _)
  have hsplit : (∫ x : ℝ, fKer ξ x) - (2 * (Real.pi : ℂ)) * (∫ x : ℝ, (x : ℂ) ^ 2 * fKer ξ x) -
      (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * (∫ x : ℝ, (x : ℂ) * fKer ξ x) = 0 := by
    rw [← integral_const_mul, ← integral_sub hE0 (hE2.const_mul _), ← integral_const_mul,
      ← integral_sub h02 (hE1.const_mul _), ← hzero]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hE0v : ∫ x : ℝ, fKer ξ x = Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := fourier1D_gaussian ξ
  have hE1v : ∫ x : ℝ, (x : ℂ) * fKer ξ x =
      -Complex.I * (ξ : ℂ) * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
    rw [← fourier1D_mul_gaussian ξ]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by unfold fKer; ring)
  rw [show ∫ x : ℝ, ((4 * (Real.pi : ℂ) * (x : ℂ) ^ 2 - 1) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)) =
      (4 * (Real.pi : ℂ)) * (∫ x : ℝ, (x : ℂ) ^ 2 * fKer ξ x) - (∫ x : ℝ, fKer ξ x) by
    rw [← integral_const_mul, ← integral_sub (hE2.const_mul _) hE0]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by unfold fKer; ring), hE0v]
  rw [hE0v, hE1v] at hsplit
  rw [show (4 * (Real.pi : ℂ)) * (∫ x : ℝ, (x : ℂ) ^ 2 * fKer ξ x) =
      2 * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) - 4 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) *
        (-Complex.I * (ξ : ℂ) * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2)) by
    linear_combination (-2 : ℂ) * hsplit]; ring_nf; rw [Complex.I_sq]; ring

private lemma integral_complex_eq_prod (f : ℂ → ℂ) :
    ∫ w : ℂ, f w = ∫ p : ℝ × ℝ, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∂(volume.prod volume) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only
  rw [show Complex.measurableEquivRealProd.symm p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I by
    apply Complex.ext <;> simp]

private lemma complex_exp_factor (s t : ℝ) (η : ℂ) :
    Complex.exp (-(Real.pi : ℂ) * ((‖(s : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((conj ((s : ℂ) + (t : ℂ) * Complex.I) * η).re : ℝ) : ℂ)) =
      fKer η.re s * fKer η.im t := by
  have hns : ‖(s : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = s ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [pow_two]
  have hre : (conj ((s : ℂ) + (t : ℂ) * Complex.I) * η).re = s * η.re + t * η.im := by
    simp [Complex.mul_re]
  unfold fKer; rw [hns, hre, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
    ← Complex.exp_add]; congr 1; push_cast; ring

private lemma complex_exp_norm_split (η : ℂ) :
    Complex.exp (-(Real.pi : ℂ) * (η.re : ℂ) ^ 2) *
        Complex.exp (-(Real.pi : ℂ) * (η.im : ℂ) ^ 2) =
      Complex.exp (-(Real.pi : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  congr 1; push_cast; ring

/-- 2D complex Gaussian Fourier eigenfunction. -/
theorem fourier2D_gaussian (η : ℂ) :
    ∫ w : ℂ, Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((conj w * η).re : ℝ) : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)) := by
  rw [integral_complex_eq_prod]; simp_rw [complex_exp_factor]
  rw [MeasureTheory.integral_prod_mul (f := fKer η.re) (g := fKer η.im)]
  unfold fKer; rw [fourier1D_gaussian, fourier1D_gaussian, complex_exp_norm_split]

/-- 2D complex Gaussian Fourier transform with negative Hermitian sign in the character. -/
theorem fourier2D_gaussian_neg (η : ℂ) :
    ∫ w : ℂ, Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((-(conj w * η).re : ℝ) : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)) := by
  have h := fourier2D_gaussian (-η); rw [norm_neg] at h
  rw [← h]; exact integral_congr_ae (ae_of_all _ fun w ↦ by simp [mul_neg])

private lemma fourier2D_lin_gaussian (c η : ℂ) :
    ∫ w : ℂ, (((w.re : ℂ) + c * (w.im : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((conj w * η).re : ℝ) : ℂ)) =
      -Complex.I * ((η.re : ℂ) + c * (η.im : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)) := by
  rw [integral_complex_eq_prod]
  have hf₁ : Integrable (fun s : ℝ ↦ (s : ℂ) * fKer η.re s) := by
    simpa using integrable_pow_mul_fKer 1 η.re
  have hg₁ : Integrable (fKer η.im) := by simpa using integrable_pow_mul_fKer 0 η.im
  have hf₂ : Integrable (fKer η.re) := by simpa using integrable_pow_mul_fKer 0 η.re
  have hg₂ : Integrable (fun t : ℝ ↦ (t : ℂ) * fKer η.im t) := by
    simpa using integrable_pow_mul_fKer 1 η.im
  have hsplit : ∀ p : ℝ × ℝ,
      ((((((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).re : ℂ) +
          c * (((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * ((‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 : ℝ) : ℂ))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((conj ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * η).re : ℝ) : ℂ))) =
      ((p.1 : ℂ) * fKer η.re p.1) * fKer η.im p.2 +
        c * (fKer η.re p.1 * ((p.2 : ℂ) * fKer η.im p.2)) := fun p ↦ by
    rw [mul_assoc, complex_exp_factor]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]; ring
  simp_rw [hsplit]
  rw [integral_add (hf₁.mul_prod hg₁) ((hf₂.mul_prod hg₂).const_mul _), integral_const_mul,
    integral_prod_mul (f := fun s : ℝ ↦ (s : ℂ) * fKer η.re s) (g := fKer η.im),
    integral_prod_mul (f := fKer η.re) (g := fun t : ℝ ↦ (t : ℂ) * fKer η.im t)]
  have hm : ∀ ξ : ℝ, ∫ x : ℝ, (x : ℂ) * fKer ξ x =
      -Complex.I * (ξ : ℂ) * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := fun ξ ↦ by
    rw [← fourier1D_mul_gaussian ξ]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by unfold fKer; ring)
  rw [hm, hm, show ∫ x : ℝ, fKer η.re x = _ from fourier1D_gaussian η.re,
    show ∫ x : ℝ, fKer η.im x = _ from fourier1D_gaussian η.im, ← complex_exp_norm_split]; ring

/-- 2D complex linear Fourier transform. -/
theorem fourier2D_coord_gaussian (η : ℂ) :
    ∫ w : ℂ, (w * Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((conj w * η).re : ℝ) : ℂ)) =
      -Complex.I * η * Complex.exp (-(Real.pi : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)) := by
  simpa only [show ∀ z : ℂ, (z.re : ℂ) + Complex.I * (z.im : ℂ) = z from fun z ↦ by
    rw [mul_comm, Complex.re_add_im]] using fourier2D_lin_gaussian Complex.I η

/-- 2D complex conjugate-linear Fourier transform. -/
theorem fourier2D_conj_coord_gaussian (η : ℂ) :
    ∫ w : ℂ, (conj w * Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((conj w * η).re : ℝ) : ℂ)) =
      -Complex.I * conj η * Complex.exp (-(Real.pi : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ)) := by
  simpa only [show ∀ z : ℂ, (z.re : ℂ) + (-Complex.I) * (z.im : ℂ) = conj z from fun z ↦ by
    apply Complex.ext <;> simp] using fourier2D_lin_gaussian (-Complex.I) η

/-- 2D Kudla–Millson polynomial-Gaussian Fourier eigenfunction (eigenvalue `-1`). -/
theorem fourier2D_kmPoly_gaussian (η : ℂ) :
    ∫ w : ℂ, (((2 * Real.pi : ℂ) * w * conj w - 1) *
        Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((conj w * η).re : ℝ) : ℂ)) =
      -(((2 * Real.pi : ℂ) * η * conj η - 1) *
        Complex.exp (-(Real.pi : ℂ) * ((‖η‖ ^ 2 : ℝ) : ℂ))) := by
  rw [integral_complex_eq_prod]
  let H : ℝ → ℝ → ℂ := fun ξ s ↦ (4 * (Real.pi : ℂ) * (s : ℂ) ^ 2 - 1) * fKer ξ s
  have hH_int : ∀ ξ : ℝ, Integrable (H ξ) := fun ξ ↦
    (((integrable_pow_mul_fKer 2 ξ).const_mul (4 * (Real.pi : ℂ))).sub
      (integrable_pow_mul_fKer 0 ξ)).congr (ae_of_all _ fun s ↦ by
        dsimp only [Pi.sub_apply, H]; rw [pow_zero, one_mul]; ring)
  have hH_val : ∀ ξ : ℝ, ∫ s : ℝ, H ξ s =
      -((4 * (Real.pi : ℂ) * (ξ : ℂ) ^ 2 - 1) * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2)) :=
    fun ξ ↦ by
      rw [← fourier1D_hermite2_gaussian ξ]
      exact integral_congr_ae (ae_of_all _ fun s ↦ by unfold H fKer; ring)
  have hsplit : ∀ p : ℝ × ℝ,
      (((2 * Real.pi : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) *
          conj ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - 1) *
          Complex.exp (-(Real.pi : ℂ) * ((‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 : ℝ) : ℂ))) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          (((conj ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) * η).re : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * (H η.re p.1 * fKer η.im p.2) + (1 / 2 : ℂ) * (fKer η.re p.1 * H η.im p.2) :=
    fun p ↦ by
      rw [mul_assoc (2 * Real.pi : ℂ), Complex.mul_conj, Complex.normSq_apply, mul_assoc,
        complex_exp_factor]
      dsimp [H]; simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.mul_im, zero_add]
      push_cast; ring
  simp_rw [hsplit]
  have hf0 : ∀ ξ : ℝ, Integrable (fKer ξ) := fun ξ ↦ by simpa using integrable_pow_mul_fKer 0 ξ
  rw [integral_add (((hH_int η.re).mul_prod (hf0 η.im)).const_mul _)
    (((hf0 η.re).mul_prod (hH_int η.im)).const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_mul, integral_prod_mul,
    hH_val, hH_val, show ∫ x : ℝ, fKer η.re x = _ from fourier1D_gaussian η.re,
    show ∫ x : ℝ, fKer η.im x = _ from fourier1D_gaussian η.im,
    mul_assoc (2 * Real.pi : ℂ), Complex.mul_conj, Complex.normSq_apply, ← complex_exp_norm_split]
  push_cast; ring

private lemma sigInner_re_sum {d : ℕ} (x y : Fin (d + 1) → ℂ) :
    (sigInner x y).re =
      ∑ k : Fin (d + 1),
        if k = Fin.last d then -(conj (x k) * y k).re else (conj (x k) * y k).re := by
  unfold sigInner; rw [Fin.sum_univ_castSucc, Complex.sub_re, Complex.re_sum]
  simp [Fin.castSucc_ne_last, sub_eq_add_neg]

private def gKer (y : ℂ) (neg : Bool) (w : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
      ((if neg then -(conj w * y).re else (conj w * y).re : ℝ) : ℂ))

private def kmStdFactor {d : ℕ} (i j : Fin d) (y : Fin (d + 1) → ℂ) (k : Fin (d + 1)) (w : ℂ) : ℂ :=
  (if i = j then (if k = i.castSucc then (2 * Real.pi : ℂ) * w * conj w - 1 else 1)
   else if k = i.castSucc then (2 * Real.pi : ℂ) * w
   else if k = j.castSucc then conj w else 1) * gKer (y k) (decide (k = Fin.last d)) w

private lemma prod_two_support {ι : Type*} [Fintype ι] {a b : ι} (hab : a ≠ b)
    (f : ι → ℂ) (hf : ∀ k, k ≠ a → k ≠ b → f k = 1) : ∏ k : ι, f k = f a * f b := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)]
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.mul_prod_erase _ f hb, Finset.prod_eq_one fun k hk ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hk; exact hf k hk.2.1 hk.1, mul_one]

private lemma kmStdFactor_prod_eq {d : ℕ} (i j : Fin d) (x y : Fin (d + 1) → ℂ) :
    kmForm x (baseNegVec d) (stdTangentVec i) (stdTangentVec j) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((sigInner x y).re : ℂ)) =
      ∏ k : Fin (d + 1), kmStdFactor i j y k (x k) := by
  rw [kmForm_baseNegVec_stdTangentVec]; dsimp [kmStdFactor, gKer]
  simp only [decide_eq_true_eq, ← mul_assoc, Finset.prod_mul_distrib, ← Complex.exp_sum,
    sigInner_re_sum]
  rw [show ∑ k : Fin (d + 1), -(Real.pi : ℂ) * ((‖x k‖ ^ 2 : ℝ) : ℂ) =
      -(Real.pi : ℂ) * (euclidNormSq x : ℂ) by
        unfold euclidNormSq; rw [Complex.ofReal_sum, Finset.mul_sum],
    show ∑ k : Fin (d + 1), -2 * (Real.pi : ℂ) * Complex.I *
      ((if k = Fin.last d then -(conj (x k) * y k).re else (conj (x k) * y k).re : ℝ) : ℂ) =
      -2 * (Real.pi : ℂ) * Complex.I * ((∑ k : Fin (d + 1),
        if k = Fin.last d then -(conj (x k) * y k).re else (conj (x k) * y k).re : ℝ) : ℂ) by
      rw [Complex.ofReal_sum, Finset.mul_sum]]
  congr 2
  by_cases hij : i = j
  · subst hij; simp [Finset.prod_ite_eq']
  · simp only [hij, ↓reduceIte, sub_zero]
    have hij' : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective d h)
    rw [prod_two_support hij' _ fun k h1 h2 ↦ by simp [h1, h2]]; simp [hij'.symm]

private lemma integrable_complex_factor (P : ℂ → ℂ) (hP : Continuous P)
    (C : ℝ) (hbound : ∀ w : ℂ, ‖P w‖ ≤ C * (‖w‖ ^ 2 + 1)) (ξ : ℂ) (negSign : Bool) :
    Integrable (fun w : ℂ ↦ P w * gKer ξ negSign w) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod]
  have h0 := integrable_exp_neg_mul_sq Real.pi_pos
  have h2 : Integrable (fun t : ℝ ↦ t ^ 2 * Real.exp (-Real.pi * t ^ 2)) :=
    (integrable_rpow_mul_exp_neg_mul_sq (b := Real.pi) Real.pi_pos (s := 2) (by norm_num)).congr
      (ae_of_all _ fun t ↦ by simp)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ |C| * (p.1 ^ 2 + p.2 ^ 2 + 1) *
      (Real.exp (-Real.pi * p.1 ^ 2) * Real.exp (-Real.pi * p.2 ^ 2))) (volume.prod volume) :=
    ((((h2.mul_prod h0).add (h0.mul_prod h2)).add (h0.mul_prod h0)).const_mul |C|).congr
      (ae_of_all _ fun p ↦ by dsimp only [Pi.add_apply]; ring)
  refine hdom.mono' ?_ (ae_of_all _ fun p ↦ ?_)
  · have hcont : Continuous (fun p : ℝ × ℝ ↦ (Complex.measurableEquivRealProd.symm p : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous
    have hre_cont : Continuous (fun p : ℝ × ℝ ↦
        (if negSign then -(conj (Complex.measurableEquivRealProd.symm p) * ξ).re
         else (conj (Complex.measurableEquivRealProd.symm p) * ξ).re : ℝ)) := by
      cases negSign <;> (simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop)
    unfold gKer
    exact ((hP.comp hcont).mul ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
      Complex.exp (-(Real.pi : ℂ) * ((‖Complex.measurableEquivRealProd.symm p‖ ^ 2 : ℝ) : ℂ))).mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp hre_cont))))).aestronglyMeasurable
  · simp only [Function.comp_apply, gKer, norm_mul]
    set w : ℂ := Complex.measurableEquivRealProd.symm p
    have hwn : ‖w‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w, pow_two]
    rw [show ‖Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))‖ =
        Real.exp (-Real.pi * p.1 ^ 2) * Real.exp (-Real.pi * p.2 ^ 2) by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, hwn, mul_add, Real.exp_add],
      show ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
          ((if negSign then -(conj w * ξ).re else (conj w * ξ).re : ℝ) : ℂ))‖ = 1 by
        rw [show -2 * (Real.pi : ℂ) * Complex.I *
          ((if negSign then -(conj w * ξ).re else (conj w * ξ).re : ℝ) : ℂ) =
          ((-2 * Real.pi * (if negSign then -(conj w * ξ).re else (conj w * ξ).re) : ℝ) : ℂ) *
            Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _, mul_one]
    have hle := le_trans (hbound w) (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    rw [hwn] at hle; gcongr

/-- Exact Hermitian Fourier eigenfunction theorem for basis components of `kmForm`. -/
theorem weilFourier_kmForm_baseNegVec_stdTangentVec {d : ℕ} (i j : Fin d)
    (y : Fin (d + 1) → ℂ) :
    weilFourier (fun x ↦ kmForm x (baseNegVec d) (stdTangentVec i) (stdTangentVec j)) y =
      -kmForm y (baseNegVec d) (stdTangentVec i) (stdTangentVec j) := by
  unfold weilFourier
  simp_rw [kmStdFactor_prod_eq, integral_fintype_prod_volume_eq_prod]
  rw [kmForm_baseNegVec_stdTangentVec]
  have hgauss : ∀ k : Fin (d + 1), ∫ w : ℂ, gKer (y k) (decide (k = Fin.last d)) w =
      Complex.exp (-(Real.pi : ℂ) * ((‖y k‖ ^ 2 : ℝ) : ℂ)) := fun k ↦ by
    unfold gKer; by_cases hkl : k = Fin.last d
    · simp only [hkl, decide_true, ↓reduceIte]; exact fourier2D_gaussian_neg _
    · simp only [hkl, decide_false, Bool.false_eq_true, ↓reduceIte]; exact fourier2D_gaussian _
  by_cases hij : i = j
  · subst hij
    have hval : ∀ k : Fin (d + 1), ∫ w : ℂ, kmStdFactor i i y k w =
        (if k = i.castSucc then -((2 * Real.pi : ℂ) * y k * conj (y k) - 1) else 1) *
          Complex.exp (-(Real.pi : ℂ) * ((‖y k‖ ^ 2 : ℝ) : ℂ)) := fun k ↦ by
      dsimp [kmStdFactor]
      by_cases hk : k = i.castSucc
      · subst hk
        simp only [↓reduceIte, gKer, Fin.castSucc_ne_last, decide_false, Bool.false_eq_true,
          ← mul_assoc]; rw [fourier2D_kmPoly_gaussian]; ring
      · simp only [↓reduceIte, hk, one_mul]; exact hgauss k
    simp_rw [hval]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i.castSucc, ← Complex.exp_sum]
    simp only [Finset.mem_univ, ↓reduceIte, neg_mul]
    unfold euclidNormSq; congr 2; rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  · have hij' : i.castSucc ≠ j.castSucc := fun h ↦ hij (Fin.castSucc_injective d h)
    have hval : ∀ k : Fin (d + 1), ∫ w : ℂ, kmStdFactor i j y k w =
        (if k = i.castSucc then (2 * Real.pi : ℂ) * (-Complex.I * y k)
         else if k = j.castSucc then -Complex.I * conj (y k) else 1) *
          Complex.exp (-(Real.pi : ℂ) * ((‖y k‖ ^ 2 : ℝ) : ℂ)) := fun k ↦ by
      dsimp [kmStdFactor]
      by_cases hki : k = i.castSucc
      · subst hki
        simp only [hij, ↓reduceIte, gKer, Fin.castSucc_ne_last, decide_false, Bool.false_eq_true]
        rw [show (fun w : ℂ ↦ (2 * Real.pi : ℂ) * w *
            (Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              (((conj w * y i.castSucc).re : ℝ) : ℂ)))) =
          fun w ↦ (2 * Real.pi : ℂ) * ((w * Complex.exp (-(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ))) *
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              (((conj w * y i.castSucc).re : ℝ) : ℂ))) by ext w; ring,
          integral_const_mul, fourier2D_coord_gaussian]; ring
      · by_cases hkj : k = j.castSucc
        · subst hkj
          simp only [hij, hki, ↓reduceIte, gKer, Fin.castSucc_ne_last, decide_false,
            Bool.false_eq_true, ← mul_assoc]
          exact fourier2D_conj_coord_gaussian _
        · simp only [hij, hki, hkj, ↓reduceIte, one_mul]; exact hgauss k
    simp_rw [hval]
    rw [Finset.prod_mul_distrib, ← Complex.exp_sum,
      prod_two_support hij' _ fun k h1 h2 ↦ by simp [h1, h2]]
    simp only [hij'.symm, hij, ↓reduceIte, sub_zero]
    rw [show (2 * Real.pi : ℂ) * (-Complex.I * y i.castSucc) * (-Complex.I * conj (y j.castSucc)) =
        -((2 * Real.pi : ℂ) * y i.castSucc * conj (y j.castSucc)) by
        have hI : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
        linear_combination (2 * Real.pi : ℂ) * y i.castSucc * conj (y j.castSucc) * hI, neg_mul]
    unfold euclidNormSq; congr 2; rw [Complex.ofReal_sum, Finset.mul_sum]

/-- Global Lebesgue integrability of the Fourier-twisted `kmForm` basis component on `ℂ^{d+1}`. -/
theorem integrable_kmForm_baseNegVec_stdTangentVec_fourier {d : ℕ} (i j : Fin d)
    (y : Fin (d + 1) → ℂ) :
    Integrable (fun x : Fin (d + 1) → ℂ ↦
      kmForm x (baseNegVec d) (stdTangentVec i) (stdTangentVec j) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((sigInner x y).re : ℂ))) := by
  have hpi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h1 : ∀ k : Fin (d + 1),
      Integrable (fun w : ℂ ↦ (1 : ℂ) * gKer (y k) (decide (k = Fin.last d)) w) := fun k ↦
    integrable_complex_factor (fun _ ↦ 1) continuous_const 1
      (fun w ↦ by rw [norm_one, one_mul]; linarith [sq_nonneg ‖w‖]) (y k) _
  have hf : ∀ k : Fin (d + 1), Integrable (kmStdFactor i j y k) := fun k ↦ by
    unfold kmStdFactor
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hk : k = i.castSucc
      · subst hk; simp only [↓reduceIte]
        refine integrable_complex_factor (fun w ↦ (2 * Real.pi : ℂ) * w * conj w - 1) (by fun_prop)
          (2 * Real.pi + 1) (fun w ↦ ?_) (y i.castSucc) _
        have hle : ‖(2 * Real.pi : ℂ) * w * conj w - 1‖ ≤ 2 * Real.pi * ‖w‖ ^ 2 + 1 :=
          le_trans (norm_sub_le _ _) (by
            rw [norm_mul, norm_mul, Complex.norm_conj, norm_one, hpi_norm]; ring_nf; rfl)
        have := Real.pi_pos; nlinarith [sq_nonneg ‖w‖]
      · simp only [hk, ↓reduceIte]; exact h1 k
    · simp only [hij, ↓reduceIte]
      by_cases hki : k = i.castSucc
      · subst hki; simp only [↓reduceIte]
        exact integrable_complex_factor (fun w ↦ (2 * Real.pi : ℂ) * w) (by fun_prop) (2 * Real.pi)
          (fun w ↦ by rw [norm_mul, hpi_norm]; have := Real.pi_pos; nlinarith [sq_nonneg (‖w‖ - 1)])
          (y i.castSucc) _
      · by_cases hkj : k = j.castSucc
        · subst hkj; simp only [hki, ↓reduceIte]
          exact integrable_complex_factor (fun w ↦ conj w) (by fun_prop) 1
            (fun w ↦ by rw [Complex.norm_conj, one_mul]; nlinarith [sq_nonneg (‖w‖ - 1)])
            (y j.castSucc) _
        · simp only [hki, hkj, ↓reduceIte]; exact h1 k
  exact (Integrable.fintype_prod hf).congr (ae_of_all _ fun x ↦ (kmStdFactor_prod_eq i j x y).symm)

/-- Global Lebesgue integrability of `x ↦ kmForm x (baseNegVec d) u v` on `ℂ^{d+1}`. -/
theorem integrable_kmForm_baseNegVec {d : ℕ} {u v : Fin (d + 1) → ℂ}
    (hu : u (Fin.last d) = 0) (hv : v (Fin.last d) = 0) :
    Integrable (fun x : Fin (d + 1) → ℂ ↦ kmForm x (baseNegVec d) u v) := by
  rw [show (fun x : Fin (d + 1) → ℂ ↦ kmForm x (baseNegVec d) u v) =
    fun x ↦ ∑ i : Fin d, ∑ j : Fin d, conj (u i.castSucc) * v j.castSucc *
      kmForm x (baseNegVec d) (stdTangentVec i) (stdTangentVec j) from
    funext fun x ↦ kmForm_baseNegVec_tangent_eq_sum x hu hv]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    ((integrable_kmForm_baseNegVec_stdTangentVec_fourier i j 0).congr
      (ae_of_all _ fun x ↦ by simp [sigInner])).const_mul _

/-- **Kudla–Millson Fourier Eigenfunction Theorem**: for every `d : ℕ` and tangent vectors
`u, v ∈ e_last^⊥`, `weilFourier (kmForm · e_last u v) y = -kmForm y e_last u v`. -/
theorem weilFourier_kmForm_baseNegVec {d : ℕ} {u v : Fin (d + 1) → ℂ}
    (hu : u (Fin.last d) = 0) (hv : v (Fin.last d) = 0) (y : Fin (d + 1) → ℂ) :
    weilFourier (fun x ↦ kmForm x (baseNegVec d) u v) y = -kmForm y (baseNegVec d) u v := by
  unfold weilFourier
  have hrew : (fun x : Fin (d + 1) → ℂ ↦ kmForm x (baseNegVec d) u v *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((sigInner x y).re : ℂ))) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d, (conj (u i.castSucc) * v j.castSucc) *
        (kmForm x (baseNegVec d) (stdTangentVec i) (stdTangentVec j) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((sigInner x y).re : ℂ))) := by
    ext x; rw [kmForm_baseNegVec_tangent_eq_sum x hu hv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_kmForm_baseNegVec_stdTangentVec_fourier i j y).const_mul _,
    kmForm_baseNegVec_tangent_eq_sum y hu hv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_kmForm_baseNegVec_stdTangentVec_fourier i j y).const_mul _,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := weilFourier_kmForm_baseNegVec_stdTangentVec i j y
  unfold weilFourier at hj; rw [integral_const_mul, hj]; ring

/-- **Kudla–Millson Weil-Representation Covariance Theorem**: under `ω(S)` (`S = (0 -1; 1 0)`),
`kmForm` transforms with exact modular weight `n = d + 1`. -/
theorem weilInversion_kmForm_baseNegVec {d : ℕ} {u v : Fin (d + 1) → ℂ}
    (hu : u (Fin.last d) = 0) (hv : v (Fin.last d) = 0) (y : Fin (d + 1) → ℂ) :
    weilInversion (fun x ↦ kmForm x (baseNegVec d) u v) y =
      (-Complex.I) ^ (d + 1) * kmForm y (baseNegVec d) u v := by
  unfold weilInversion; rw [weilFourier_kmForm_baseNegVec hu hv y, pow_succ]; ring

/-- Exact weight-`(d + 1)` Weil inversion eigenfunction law for `kmTraceForm`. -/
theorem weilInversion_kmTraceForm_baseNegVec {d : ℕ} (y : Fin (d + 1) → ℂ) :
    weilInversion (fun x ↦ (kmTraceForm x (baseNegVec d) : ℂ)) y =
      (-Complex.I) ^ (d + 1) * (kmTraceForm y (baseNegVec d) : ℂ) := by
  unfold weilInversion weilFourier
  simp_rw [← sum_kmForm_stdTangentVec_eq_kmTraceForm, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ ↦ integrable_kmForm_baseNegVec_stdTangentVec_fourier i i y,
    show ∑ i : Fin d, ∫ x : Fin (d + 1) → ℂ,
        kmForm x (baseNegVec d) (stdTangentVec i) (stdTangentVec i) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((sigInner x y).re : ℂ)) =
      -(∑ i : Fin d, kmForm y (baseNegVec d) (stdTangentVec i) (stdTangentVec i)) by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ weilFourier_kmForm_baseNegVec_stdTangentVec i i y,
    pow_succ]; ring

/-- Double Weil inversion `ω(S)^2` recovers the weight-`(d + 1)` central parity `(-1)^(d + 1)`. -/
theorem weilInversion_sq_kmForm_baseNegVec {d : ℕ} {u v : Fin (d + 1) → ℂ}
    (hu : u (Fin.last d) = 0) (hv : v (Fin.last d) = 0) (y : Fin (d + 1) → ℂ) :
    weilInversion (weilInversion (fun x ↦ kmForm x (baseNegVec d) u v)) y =
      (-1 : ℂ) ^ (d + 1) * kmForm y (baseNegVec d) u v := by
  rw [show weilInversion (fun x ↦ kmForm x (baseNegVec d) u v) =
    fun x ↦ (-Complex.I) ^ (d + 1) * kmForm x (baseNegVec d) u v from
    funext fun x ↦ weilInversion_kmForm_baseNegVec hu hv x]
  unfold weilInversion weilFourier
  rw [show (fun x : Fin (d + 1) → ℂ ↦ (-Complex.I) ^ (d + 1) * kmForm x (baseNegVec d) u v *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((sigInner x y).re : ℂ))) =
    fun x ↦ (-Complex.I) ^ (d + 1) * (kmForm x (baseNegVec d) u v *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((sigInner x y).re : ℂ))) by ext x; ring,
    integral_const_mul, show ∫ x, _ = -kmForm y (baseNegVec d) u v from
      weilFourier_kmForm_baseNegVec hu hv y]
  have hsq : (-Complex.I) ^ (d + 1) * (-Complex.I) ^ (d + 1) = (-1 : ℂ) ^ (d + 1) := by
    rw [← mul_pow, neg_mul_neg, Complex.I_mul_I]
  rw [← hsq, pow_succ]; ring

/-! ### Section 4: Normal-Fiber Thom Integral, Theta Series, and Poincaré Duality Pairing -/

/-- Normal-fiber pullback density of `φ_{KM}(x)` along a totally geodesic disk orthogonal to
`Z(x)` (`Q(x) = m > 0`), in the Bergman coordinate `u = |w|^2 / (1 - |w|^2) ∈ (0, ∞)`. -/
@[expose] def kmNormalDensity (m u : ℝ) : ℝ :=
  (2 * Real.pi * m * (1 + u) - 1) * Real.exp (-Real.pi * m * (1 + 2 * u))
/-- Pullback density along a totally geodesic disk for a negative-norm vector `Q(x) = -m < 0`. -/
@[expose] def kmNegDensity (m u : ℝ) : ℝ :=
  (2 * Real.pi * m * u - 1) * Real.exp (-Real.pi * m * (1 + 2 * u))
/-- Point on the totally geodesic normal complex disk `D_⊥ ≅ B_1 ⊂ D` parametrized by `w ∈ B_1`. -/
@[expose] def normalDiskPoint (d : ℕ) (w : ℂ) : Fin (d + 2) → ℂ :=
  fun k ↦ if k = 0 then w else if k = Fin.last (d + 1) then 1 else 0
/-- Unit Bergman tangent vector along the normal disk `normalDiskPoint d w` (`‖w‖ < 1`). -/
@[expose] def normalDiskTangent (d : ℕ) (w : ℂ) : Fin (d + 2) → ℂ :=
  (((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) •
    fun k ↦ if k = 0 then 1 else if k = Fin.last (d + 1) then conj w else 0
private lemma zero_ne_last_succ (d : ℕ) : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
  intro h; have := congrArg Fin.val h; simp at this
private lemma sum_fin_eq_zero_term {α : Type*} [AddCommMonoid α] {d : ℕ}
    (f : Fin (d + 1) → α) (hf : ∀ i : Fin (d + 1), i ≠ 0 → f i = 0) :
    ∑ i : Fin (d + 1), f i = f 0 :=
  Finset.sum_eq_single 0 (fun i _ hi ↦ hf i hi) (fun h ↦ absurd (Finset.mem_univ 0) h)
private lemma castSucc_ne_zero {d : ℕ} {i : Fin (d + 1)} (hi : i ≠ 0) : i.castSucc ≠ 0 :=
  fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))

/-- `normalDiskPoint d w` has `sigQuad = ‖w‖^2 - 1`. -/
theorem sigQuad_normalDiskPoint {d : ℕ} (w : ℂ) :
    sigQuad (normalDiskPoint d w) = ‖w‖ ^ 2 - 1 := by
  unfold sigQuad normalDiskPoint
  rw [sum_fin_eq_zero_term _ fun i hi ↦ by simp [castSucc_ne_zero hi, Fin.castSucc_ne_last]]
  simp [(zero_ne_last_succ d).symm]

/-- Orthogonality of `normalDiskTangent d w` to `normalDiskPoint d w`. -/
theorem sigInner_normalDisk_tangent {d : ℕ} (w : ℂ) :
    sigInner (normalDiskPoint d w) (normalDiskTangent d w) = 0 := by
  unfold normalDiskTangent; rw [sigInner_smul_right]
  rw [show sigInner (normalDiskPoint d w)
      (fun k ↦ if k = 0 then 1 else if k = Fin.last (d + 1) then conj w else 0) = 0 by
    unfold sigInner normalDiskPoint; dsimp only
    rw [sum_fin_eq_zero_term _ fun i hi ↦ by simp [castSucc_ne_zero hi, Fin.castSucc_ne_last]]
    simp [(zero_ne_last_succ d).symm], mul_zero]

/-- Unit Bergman norm `sigQuad (normalDiskTangent d w) = 1` for `‖w‖ < 1`. -/
theorem sigQuad_normalDiskTangent {d : ℕ} {w : ℂ} (hw : ‖w‖ < 1) :
    sigQuad (normalDiskTangent d w) = 1 := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  unfold normalDiskTangent
  rw [sigQuad_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt h1w.le, show sigQuad (fun k : Fin (d + 2) ↦
      if k = 0 then 1 else if k = Fin.last (d + 1) then conj w else 0) = 1 - ‖w‖ ^ 2 by
    unfold sigQuad; dsimp only
    rw [sum_fin_eq_zero_term _ fun i hi ↦ by simp [castSucc_ne_zero hi, Fin.castSucc_ne_last]]
    simp [(zero_ne_last_succ d).symm]]
  exact inv_mul_cancel₀ h1w.ne'

private lemma sigInner_single_zero {d : ℕ} (a : Fin (d + 2) → ℂ) :
    sigInner a (Pi.single (0 : Fin (d + 2)) (1 : ℂ)) = conj (a 0) := by
  unfold sigInner
  rw [sum_fin_eq_zero_term _ fun i hi ↦ by simp [Pi.single_eq_of_ne (castSucc_ne_zero hi)]]; simp

/-- Geometric identification: along the normal complex disk to `Z(√m • e_0)` (`m ≥ 0`), the
pullback of `kmForm` equals `kmNormalDensity m (‖w‖^2 / (1 - ‖w‖^2))`. -/
theorem kmForm_normalDisk_eq {d : ℕ} {m : ℝ} (hm : 0 ≤ m) {w : ℂ} (hw : ‖w‖ < 1) :
    kmForm (((Real.sqrt m : ℝ) : ℂ) • (Pi.single (0 : Fin (d + 2)) 1))
        (normalDiskPoint d w) (normalDiskTangent d w) (normalDiskTangent d w) =
      (kmNormalDensity m (‖w‖ ^ 2 / (1 - ‖w‖ ^ 2)) : ℂ) := by
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hz : sigQuad (normalDiskPoint d w) ≠ 0 := by rw [sigQuad_normalDiskPoint]; linarith
  let e0 : Fin (d + 2) → ℂ := Pi.single (0 : Fin (d + 2)) (1 : ℂ)
  let x : Fin (d + 2) → ℂ := ((Real.sqrt m : ℝ) : ℂ) • e0
  let z : Fin (d + 2) → ℂ := normalDiskPoint d w
  let e : Fin (d + 2) → ℂ := normalDiskTangent d w
  have hqx : sigQuad x = m := by
    have hqe0 : sigQuad e0 = 1 := Complex.ofReal_injective (by
      rw [← sigInner_self, sigInner_single_zero]; simp [e0])
    change sigQuad (((Real.sqrt m : ℝ) : ℂ) • e0) = m
    rw [sigQuad_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg m),
      Real.sq_sqrt hm, hqe0, mul_one]
  have hzx : sigInner z x = conj w * (Real.sqrt m : ℂ) := by
    change sigInner z (((Real.sqrt m : ℝ) : ℂ) • e0) = _
    rw [sigInner_smul_right, sigInner_single_zero]; simp [z, normalDiskPoint, mul_comm]
  have hmaj : sigMajorant z x = m * (1 + 2 * (‖w‖ ^ 2 / (1 - ‖w‖ ^ 2))) := by
    rw [sigMajorant_eq hz, hqx, hzx, sigQuad_normalDiskPoint, norm_mul, Complex.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg m), mul_pow, Real.sq_sqrt hm,
      show -(‖w‖ ^ 2 - 1) = 1 - ‖w‖ ^ 2 by ring]; field_simp [h1w.ne']
  have hex : sigInner e (posProj z x) = (((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ * Real.sqrt m : ℝ) : ℂ) := by
    have hez : sigInner e z = 0 := by
      rw [← Complex.conj_conj (sigInner e z), sigInner_conj_symm, sigInner_normalDisk_tangent,
        map_zero]
    rw [posProj, sigInner_sub_right, show sigInner e (negProj z x) = 0 by
      unfold negProj; rw [sigInner_smul_right, hez, mul_zero], sub_zero]
    change sigInner (normalDiskTangent d w) (((Real.sqrt m : ℝ) : ℂ) • e0) = _
    rw [normalDiskTangent, sigInner_smul_left, sigInner_smul_right, Complex.conj_ofReal,
      sigInner_single_zero]; simp [Complex.ofReal_mul, mul_comm]
  change kmForm x z e e = _; unfold kmForm kmNormalDensity
  rw [← sigInner_conj_symm e (posProj z x), hex, Complex.conj_ofReal, sigInner_self,
    sigQuad_normalDiskTangent hw, Complex.ofReal_one, hmaj, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_assoc (2 * Real.pi : ℂ), ← Complex.ofReal_mul]
  rw [show ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ * Real.sqrt m) *
      ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ * Real.sqrt m) = m * (1 + ‖w‖ ^ 2 / (1 - ‖w‖ ^ 2)) by
    rw [show ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ * Real.sqrt m) *
        ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ * Real.sqrt m) =
        ((Real.sqrt (1 - ‖w‖ ^ 2))⁻¹ * (Real.sqrt (1 - ‖w‖ ^ 2))⁻¹) *
        (Real.sqrt m * Real.sqrt m) by ring, ← mul_inv, Real.mul_self_sqrt h1w.le,
      Real.mul_self_sqrt hm]; field_simp [h1w.ne']; ring]
  push_cast; congr 1
  · ring
  · congr 1; ring

private lemma tendsto_linear_mul_exp_atTop {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Tendsto (fun u : ℝ ↦ (c + u) * Real.exp (-(a * (1 + 2 * u)))) atTop (𝓝 0) := by
  have ha2 : 0 < 2 * a := by linarith
  have he1 : Tendsto (fun u : ℝ ↦ Real.exp (-(2 * a) * u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha2))
  have he2 : Tendsto (fun u : ℝ ↦ u * Real.exp (-(2 * a) * u)) atTop (𝓝 0) := by
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop ha2)).div_const (2 * a); rw [zero_div] at h
    exact h.congr fun u ↦ by simp only [Function.comp_apply, id_eq, pow_one]; field_simp [ha2.ne']
  have hcomb := ((he1.const_mul c).add he2).const_mul (Real.exp (-a))
  rw [mul_zero, add_zero, mul_zero] at hcomb
  exact hcomb.congr fun u ↦ by
    rw [show Real.exp (-(a * (1 + 2 * u))) = Real.exp (-a) * Real.exp (-(2 * a) * u) by
      rw [← Real.exp_add]; congr 1; ring]; ring

private lemma integrableOn_kmDensity_family (c : ℝ) {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun u : ℝ ↦ (2 * Real.pi * m * (c + u) - 1) *
      Real.exp (-Real.pi * m * (1 + 2 * u))) (Set.Ioi 0) := by
  set a : ℝ := Real.pi * m; have ha : 0 < a := mul_pos Real.pi_pos hm
  have h0 := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (show 0 < 2 * a by linarith)) 0
  have h1 : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-(2 * a) * u)) (Set.Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul (1 / a)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu; rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hle : a * u ≤ Real.exp (a * u) := le_trans (by linarith) (Real.add_one_le_exp (a * u))
    rw [show Real.exp (-(2 * a) * u) = Real.exp (-a * u) * (Real.exp (a * u))⁻¹ by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring,
      show u * (Real.exp (-a * u) * (Real.exp (a * u))⁻¹) =
        (u * (Real.exp (a * u))⁻¹) * Real.exp (-a * u) by ring]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [one_div, mul_inv_le_iff₀ (Real.exp_pos _)]; exact (le_inv_mul_iff₀ ha).mpr (by linarith)
  refine (((h0.const_mul (2 * a * c - 1)).add (h1.const_mul (2 * a))).const_mul
    (Real.exp (-a))).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_); dsimp only
  rw [show Real.exp (-Real.pi * m * (1 + 2 * u)) = Real.exp (-a) * Real.exp (-(2 * a) * u) by
    rw [← Real.exp_add]; dsimp [a]; congr 1; ring]; dsimp [a]; ring

private lemma integral_kmDensity_family (c : ℝ) {m : ℝ} (hm : 0 < m) :
    ∫ u in Set.Ioi (0 : ℝ), (2 * Real.pi * m * (c + u) - 1) *
        Real.exp (-Real.pi * m * (1 + 2 * u)) = c * Real.exp (-Real.pi * m) := by
  let F : ℝ → ℝ := fun u ↦ -(c + u) * Real.exp (-Real.pi * m * (1 + 2 * u))
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F ((2 * Real.pi * m * (c + u) - 1) * Real.exp (-Real.pi * m * (1 + 2 * u))) u :=
    fun u _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ -(c + t)) (-1) u := by
        simpa using ((hasDerivAt_const u c).fun_add (hasDerivAt_id' u)).fun_neg
      have harg : HasDerivAt (fun t : ℝ ↦ -Real.pi * m * (1 + 2 * t)) (-2 * Real.pi * m) u := by
        convert ((hasDerivAt_const u (1 : ℝ)).fun_add
          ((hasDerivAt_id' u).const_mul 2)).const_mul (-Real.pi * m) using 1; ring
      convert hlin.fun_mul harg.exp using 1; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_linear_mul_exp_atTop (mul_pos Real.pi_pos hm) c).neg; rw [neg_zero] at h
    exact h.congr fun u ↦ by
      dsimp [F]; rw [show -(Real.pi * m * (1 + 2 * u)) = -Real.pi * m * (1 + 2 * u) by ring]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (show Continuous F by fun_prop).continuousWithinAt
    hderiv (integrableOn_kmDensity_family c hm) htend]; dsimp [F]; ring_nf

/-- **Thom-Form Normal-Fiber Integral Theorem**: `∫_{0}^{∞} kmNormalDensity m u du = exp(-π m)`. -/
theorem integral_kmNormalDensity {m : ℝ} (hm : 0 < m) :
    ∫ u in Set.Ioi (0 : ℝ), kmNormalDensity m u = Real.exp (-Real.pi * m) := by
  simpa [kmNormalDensity] using integral_kmDensity_family 1 hm

/-- **Negative-Norm Vanishing Theorem**: `∫_{0}^{∞} kmNegDensity m u du = 0`. -/
theorem integral_kmNegDensity {m : ℝ} (hm : 0 < m) :
    ∫ u in Set.Ioi (0 : ℝ), kmNegDensity m u = 0 := by
  simpa [kmNegDensity] using integral_kmDensity_family 0 hm

/-- Holomorphic upper-half-plane Thom pairing recovers `exp(π i m τ)` (`τ = u + i y`, `y > 0`). -/
theorem integral_kmNormalDensity_upperHalf {m u y : ℝ} (hm : 0 < m) (hy : 0 < y) :
    ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp ((Real.pi : ℂ) * Complex.I * (u : ℂ) * (m : ℂ)) *
          (kmNormalDensity (y * m) s : ℂ) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) * (m : ℂ)) := by
  have hint : IntegrableOn (kmNormalDensity (y * m)) (Set.Ioi 0) :=
    integrableOn_kmDensity_family 1 (mul_pos hy hm)
  have hc := Complex.ofRealCLM.integral_comp_comm hint; simp only [Complex.ofRealCLM_apply] at hc
  rw [integral_const_mul, hc, integral_kmNormalDensity (mul_pos hy hm), Complex.ofReal_exp,
    ← Complex.exp_add]; congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Vanishing of the upper-half-plane disk pairing for negative-norm modes `Q(x) = -m < 0`. -/
theorem integral_kmNegDensity_upperHalf {m u y : ℝ} (hm : 0 < m) (hy : 0 < y) :
    ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (u : ℂ) * (m : ℂ)) *
          (kmNegDensity (y * m) s : ℂ) = 0 := by
  have hint : IntegrableOn (kmNegDensity (y * m)) (Set.Ioi 0) :=
    (integrableOn_kmDensity_family 0 (mul_pos hy hm)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ by
        dsimp only [kmNegDensity]; rw [zero_add])
  have hc := Complex.ofRealCLM.integral_comp_comm hint; simp only [Complex.ofRealCLM_apply] at hc
  rw [integral_const_mul, hc, integral_kmNegDensity (mul_pos hy hm), Complex.ofReal_zero, mul_zero]

/-- Finite Kudla–Millson theta sum over a finite set `S ⊂ ℂ^{d+1}` of lattice vectors. -/
@[expose] def kmThetaFiniteSum {d : ℕ} (S : Finset (Fin (d + 1) → ℂ)) (u y : ℝ)
    (z v₁ v₂ : Fin (d + 1) → ℂ) : ℂ :=
  ∑ x ∈ S, weilUpperHalf u y (fun w ↦ kmForm w z v₁ v₂) x

/-- `U(d, 1)`-invariance of `kmThetaFiniteSum` under simultaneous transport. -/
theorem kmThetaFiniteSum_mulVec {d : ℕ} [DecidableEq (Fin (d + 1) → ℂ)]
    {g : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hg : IsSigUnitary d g)
    (hginj : Function.Injective (fun x : Fin (d + 1) → ℂ ↦ g *ᵥ x))
    (S : Finset (Fin (d + 1) → ℂ)) (u y : ℝ) (z v₁ v₂ : Fin (d + 1) → ℂ) :
    kmThetaFiniteSum (S.image (fun x ↦ g *ᵥ x)) u y (g *ᵥ z) (g *ᵥ v₁) (g *ᵥ v₂) =
      kmThetaFiniteSum S u y z v₁ v₂ := by
  unfold kmThetaFiniteSum; rw [Finset.sum_image (fun _ _ _ _ h ↦ hginj h)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  unfold weilUpperHalf weilUnipotent weilDilation; dsimp only
  rw [sigQuad_mulVec_of_isSigUnitary hg, ← Matrix.mulVec_smul, kmForm_mulVec hg]

/-- Partial Poincaré-duality generating sum paired against special-cycle geometric volumes
`cycleVol m`, with constant term `-vol` coming from `kmForm 0 z = -ω_K`. -/
@[expose] def kmCyclePairing (vol : ℝ) (cycleVol : ℕ → ℝ) (N : ℕ) (u y : ℝ) : ℂ :=
  -(vol : ℂ) + ∑ m ∈ Finset.Icc 1 N,
    (cycleVol m : ℂ) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((u : ℂ) + Complex.I * (y : ℂ)) * (m : ℂ))

/-- Exact Thom–Poincaré duality matching against positive-norm and negative-norm normal-fiber
integrals. -/
theorem kmCyclePairing_eq_thom_integral (vol : ℝ) (cycleVol negVol : ℕ → ℝ) (N : ℕ)
    {u y : ℝ} (hy : 0 < y) :
    -(vol : ℂ) +
      ∑ m ∈ Finset.Icc 1 N, (cycleVol m : ℂ) *
        (∫ s in Set.Ioi (0 : ℝ),
          Complex.exp ((Real.pi : ℂ) * Complex.I * (u : ℂ) * (m : ℂ)) *
            (kmNormalDensity (y * (m : ℝ)) s : ℂ)) +
      ∑ m ∈ Finset.Icc 1 N, (negVol m : ℂ) *
        (∫ s in Set.Ioi (0 : ℝ),
          Complex.exp (-(Real.pi : ℂ) * Complex.I * (u : ℂ) * (m : ℂ)) *
            (kmNegDensity (y * (m : ℝ)) s : ℂ)) =
      kmCyclePairing vol cycleVol N u y := by
  have hneg : ∑ m ∈ Finset.Icc 1 N, (negVol m : ℂ) *
      (∫ s in Set.Ioi (0 : ℝ), Complex.exp (-(Real.pi : ℂ) * Complex.I * (u : ℂ) * (m : ℂ)) *
        (kmNegDensity (y * (m : ℝ)) s : ℂ)) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [← Complex.ofReal_natCast, integral_kmNegDensity_upperHalf hm_pos hy, mul_zero]
  rw [hneg, add_zero]; unfold kmCyclePairing; congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  rw [← Complex.ofReal_natCast, integral_kmNormalDensity_upperHalf hm_pos hy]

/-- Closed non-vacuity witness on signature `(2, 1)` (`d = 2`, weight `n = 3`) verifying
constant-term evaluation, weight-`3` Weil inversion `(-I)^3 = I`, Thom normal integral
`= exp(-π)`, and negative-norm vanishing `= 0`. -/
theorem kmForm_witness_sig21 :
    kmForm (0 : Fin 3 → ℂ) (baseNegVec 2) (stdTangentVec 0) (stdTangentVec 0) = -1 ∧
      weilInversion (fun x : Fin 3 → ℂ ↦
        kmForm x (baseNegVec 2) (stdTangentVec 0) (stdTangentVec 0)) (baseNegVec 2) =
        Complex.I * kmForm (baseNegVec 2) (baseNegVec 2) (stdTangentVec 0) (stdTangentVec 0) ∧
      (∫ u in Set.Ioi (0 : ℝ), kmNormalDensity 1 u = Real.exp (-Real.pi)) ∧
      (∫ u in Set.Ioi (0 : ℝ), kmNegDensity 1 u = 0) := by
  have h0 : (stdTangentVec (0 : Fin 2)) (Fin.last 2) = 0 := by simp [stdTangentVec]
  have hinner : sigInner (stdTangentVec (0 : Fin 2)) (stdTangentVec (0 : Fin 2)) = 1 := by
    unfold sigInner stdTangentVec; simp [Pi.single_apply]
  have hI3 : (-Complex.I) ^ (2 + 1) = Complex.I := by
    rw [show (2 + 1 : ℕ) = 3 by rfl, pow_succ, pow_two, neg_mul_neg, Complex.I_mul_I]; ring
  exact ⟨by rw [kmForm_zero_vec, hinner], by rw [weilInversion_kmForm_baseNegVec h0 h0, hI3],
    by simpa using integral_kmNormalDensity (m := 1) one_pos,
    integral_kmNegDensity (m := 1) one_pos⟩

end PaperLib.KudlaMillsonTheta
