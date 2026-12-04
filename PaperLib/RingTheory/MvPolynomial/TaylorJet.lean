module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import PaperLib.RingTheory.Jacobian.ZariskiTangent

import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Nakayama

/-!
# Multivariate Taylor Gradients, First-Order Dual Jets, and Local Jacobian Bases

This module builds on `PaperLib.RingTheory.Jacobian.ZariskiTangent` to provide coordinatewise
multivariate polynomial gradients `diffAt`, first-order Taylor remainder membership in
`(MvPolynomial.pointVanishingIdeal p) ^ 2`, Nakayama maximal-ideal generation in
`Localization.AtPrime` for polynomial tuples with invertible Jacobian matrix, and first-order
evaluation `dualEval` into Mathlib's `DualNumber R`.

## Main declarations

* `PaperLib.RingTheory.diffAt`: coordinatewise gradient `(∂f/∂X_j)(p)` of a multivariate
  polynomial `f : MvPolynomial σ R` at `p : σ → R`, with standard calculus rules
  (`diffAt_C`, `diffAt_X`, `diffAt_add`, `diffAt_sub`, `diffAt_C_mul`, `diffAt_mul`,
  `diffAt_sum`).
* `PaperLib.RingTheory.taylor_sub_mem_pointVanishingIdeal_sq`: first-order Taylor expansion of
  `f` at `p` modulo `MvPolynomial.pointVanishingIdeal p ^ 2`.
* `PaperLib.RingTheory.diffAt_eq_zero_of_mem_pointVanishingIdeal_sq`: vanishing of `diffAt p` on
  `MvPolynomial.pointVanishingIdeal p ^ 2`.
* `PaperLib.RingTheory.span_eq_maximalIdeal_of_jacobian_isUnit`: maximal-ideal generation in
  `Localization.AtPrime (MvPolynomial.pointVanishingIdeal p)` for a vanishing tuple with
  invertible Jacobian determinant.
* `PaperLib.RingTheory.dualEval`, `PaperLib.RingTheory.dualEval_apply`: first-order dual-number
  jet evaluation `f ↦ f(p) + (diffAt p f ⬝ᵥ t) ε` in `DualNumber R`.
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.RingTheory

section Gradients

variable {R σ : Type*}

/-- The gradient vector `(∂f/∂X_j)(p)` of a multivariate polynomial `f : MvPolynomial σ R` at a
point `p : σ → R`. -/
@[expose]
noncomputable def diffAt [CommSemiring R] (p : σ → R) (f : MvPolynomial σ R) : σ → R :=
  fun j ↦ MvPolynomial.eval p (MvPolynomial.pderiv j f)

/-- The `j`-th coordinate of `diffAt p f` is `(∂f/∂X_j)(p)`. -/
@[simp]
theorem diffAt_apply [CommSemiring R] (p : σ → R) (f : MvPolynomial σ R) (j : σ) :
    diffAt p f j = MvPolynomial.eval p (MvPolynomial.pderiv j f) :=
  rfl

/-- The gradient `diffAt p` vanishes on constant polynomials. -/
@[simp]
theorem diffAt_C [CommSemiring R] (p : σ → R) (c : R) :
    diffAt p (MvPolynomial.C c) = 0 := by
  ext j; simp

/-- The gradient `diffAt p (MvPolynomial.X i)` is the `i`-th standard basis vector. -/
@[simp]
theorem diffAt_X [CommSemiring R] [DecidableEq σ] (p : σ → R) (i : σ) :
    diffAt p (MvPolynomial.X i) = Pi.single i (1 : R) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The gradient `diffAt p` is additive on sums of polynomials. -/
@[simp]
theorem diffAt_add [CommSemiring R] (p : σ → R) (f g : MvPolynomial σ R) :
    diffAt p (f + g) = diffAt p f + diffAt p g := by
  ext j; simp

/-- The gradient `diffAt p` distributes over polynomial differences. -/
@[simp]
theorem diffAt_sub [CommRing R] (p : σ → R) (f g : MvPolynomial σ R) :
    diffAt p (f - g) = diffAt p f - diffAt p g := by
  ext j; simp

/-- The gradient `diffAt p` is `R`-homogeneous with respect to multiplication by constants. -/
@[simp]
theorem diffAt_C_mul [CommSemiring R] (p : σ → R) (c : R) (f : MvPolynomial σ R) :
    diffAt p (MvPolynomial.C c * f) = c • diffAt p f := by
  ext j; simp

/-- Leibniz product rule for the gradient `diffAt p` of a product of polynomials. -/
theorem diffAt_mul [CommSemiring R] (p : σ → R) (f g : MvPolynomial σ R) :
    diffAt p (f * g) = MvPolynomial.eval p f • diffAt p g + MvPolynomial.eval p g • diffAt p f := by
  ext j; simp

/-- The gradient `diffAt p` distributes over finite sums of polynomials. -/
theorem diffAt_sum [CommSemiring R] {ι : Type*} (t : Finset ι) (p : σ → R)
    (f : ι → MvPolynomial σ R) :
    diffAt p (∑ i ∈ t, f i) = ∑ i ∈ t, diffAt p (f i) := by
  ext j; simp

/-- First-order Taylor remainder belongs to `(MvPolynomial.pointVanishingIdeal p) ^ 2`. -/
theorem taylor_sub_mem_pointVanishingIdeal_sq [CommRing R] [Fintype σ]
    (p : σ → R) (f : MvPolynomial σ R) :
    f - MvPolynomial.C (MvPolynomial.eval p f) -
      ∑ j : σ, MvPolynomial.C (diffAt p f j) * (MvPolynomial.X j - MvPolynomial.C (p j)) ∈
        MvPolynomial.pointVanishingIdeal p ^ 2 := by
  rw [sub_sub]
  simpa [MvPolynomial.firstOrderTaylor_def, diffAt] using
    MvPolynomial.sub_firstOrderTaylor_mem_pointVanishingIdeal_sq p f

/-- Every polynomial in `(MvPolynomial.pointVanishingIdeal p) ^ 2` has zero gradient at `p`. -/
theorem diffAt_eq_zero_of_mem_pointVanishingIdeal_sq [CommSemiring R]
    (p : σ → R) {f : MvPolynomial σ R} (hf : f ∈ MvPolynomial.pointVanishingIdeal p ^ 2) :
    diffAt p f = 0 := by
  rw [sq] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [diffAt_mul, MvPolynomial.mem_pointVanishingIdeal_iff.mp ha,
      MvPolynomial.mem_pointVanishingIdeal_iff.mp hb, zero_smul, zero_smul, add_zero]
  · rw [diffAt_add, ha, hb, add_zero]

end Gradients

section LocalJacobian

/-- If `h : σ → MvPolynomial σ k` vanishes at `p` and has invertible Jacobian at `p`, then `h`
generates the maximal ideal of `Localization.AtPrime (MvPolynomial.pointVanishingIdeal p)`. -/
theorem span_eq_maximalIdeal_of_jacobian_isUnit {k σ : Type*} [Field k] [Fintype σ] [DecidableEq σ]
    (p : σ → k) (h : σ → MvPolynomial σ k) (h0 : ∀ i, MvPolynomial.eval p (h i) = 0)
    (hdet : (Matrix.of fun i j : σ ↦ diffAt p (h i) j).det ≠ 0) :
    let _ : (MvPolynomial.pointVanishingIdeal p).IsPrime :=
      (MvPolynomial.isMaximal_pointVanishingIdeal p).isPrime
    Ideal.span (Set.range (algebraMap (MvPolynomial σ k)
        (Localization.AtPrime (MvPolynomial.pointVanishingIdeal p)) ∘ h)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (MvPolynomial.pointVanishingIdeal p)) := by
  let _ : (MvPolynomial.pointVanishingIdeal p).IsMaximal :=
    MvPolynomial.isMaximal_pointVanishingIdeal p
  let R := Localization.AtPrime (MvPolynomial.pointVanishingIdeal p)
  let ι := algebraMap (MvPolynomial σ k) R
  let mR := IsLocalRing.maximalIdeal R
  let J : Ideal R := Ideal.span (Set.range (ι ∘ h))
  have hmR : mR = Ideal.map ι (MvPolynomial.pointVanishingIdeal p) :=
    (IsLocalization.AtPrime.map_eq_maximalIdeal
      (p := MvPolynomial.pointVanishingIdeal p) (Rₚ := R)).symm
  let _ : IsNoetherianRing R :=
    IsLocalization.isNoetherianRing (MvPolynomial.pointVanishingIdeal p).primeCompl R inferInstance
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change ι (h i) ∈ mR
    rw [hmR]
    exact Ideal.mem_map_of_mem ι
      ((MvPolynomial.mem_pointVanishingIdeal_iff (x := p) (f := h i)).mpr (h0 i))
  · change mR ≤ J
    refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian mR)
      (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]) ?_
    have hsub_le : Ideal.map ι (MvPolynomial.pointVanishingIdeal p) ≤ J ⊔ mR • mR := by
      rw [Ideal.map_le_iff_le_comap]
      refine (le_of_eq (MvPolynomial.pointVanishingIdeal_eq_span_X_sub_C p)).trans ?_
      rw [Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      let M : Matrix σ σ k := Matrix.of fun i j ↦ diffAt p (h i) j
      have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
      have hlin : ∑ i : σ, MvPolynomial.C (M⁻¹ l i) * h i -
          (MvPolynomial.X l - MvPolynomial.C (p l)) ∈
            MvPolynomial.pointVanishingIdeal p ^ 2 := by
        have hsum : ∑ i : σ, MvPolynomial.C (M⁻¹ l i) *
            (h i - MvPolynomial.C (MvPolynomial.eval p (h i)) -
              ∑ j : σ, MvPolynomial.C (diffAt p (h i) j) *
                (MvPolynomial.X j - MvPolynomial.C (p j))) ∈
              MvPolynomial.pointVanishingIdeal p ^ 2 :=
          Ideal.sum_mem _ fun i _ ↦
            Ideal.mul_mem_left _ _ (taylor_sub_mem_pointVanishingIdeal_sq p (h i))
        convert hsum using 1
        simp_rw [h0, map_zero, sub_zero]
        rw [Finset.sum_congr rfl fun i _ ↦ mul_sub _ _ _, Finset.sum_sub_distrib]
        congr 1
        have hinv : ∑ i : σ, MvPolynomial.C (M⁻¹ l i) *
            ∑ j : σ, MvPolynomial.C (diffAt p (h i) j) *
              (MvPolynomial.X j - MvPolynomial.C (p j)) =
            MvPolynomial.X l - MvPolynomial.C (p l) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          trans ∑ j : σ, MvPolynomial.C ((M⁻¹ * M) l j) *
              (MvPolynomial.X j - MvPolynomial.C (p j))
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change MvPolynomial.C (M⁻¹ l i) * (MvPolynomial.C (M i j) * _) =
              MvPolynomial.C (M⁻¹ l i * M i j) * _
            rw [map_mul, mul_assoc]
          · rw [Matrix.nonsing_inv_mul M hM_unit, Finset.sum_eq_single l]
            · simp
            · intro j _ hjl; simp [Matrix.one_apply_ne (Ne.symm hjl)]
            · intro hnot; exact absurd (Finset.mem_univ l) hnot
        exact hinv.symm
      have hmem_sq : ι (∑ i : σ, MvPolynomial.C (M⁻¹ l i) * h i -
          (MvPolynomial.X l - MvPolynomial.C (p l))) ∈ mR • mR := by
        have hsq : Ideal.map ι (MvPolynomial.pointVanishingIdeal p ^ 2) = mR • mR := by
          rw [Ideal.map_pow, ← hmR, sq, smul_eq_mul]
        rw [← hsq]
        exact Ideal.mem_map_of_mem ι hlin
      have hmem_J : ι (∑ i : σ, MvPolynomial.C (M⁻¹ l i) * h i) ∈ J := by
        rw [map_sum]
        exact Ideal.sum_mem J fun i _ ↦ by
          rw [map_mul]
          exact Ideal.mul_mem_left J _ (Ideal.subset_span ⟨i, rfl⟩)
      have hsplit : ι (MvPolynomial.X l - MvPolynomial.C (p l)) =
          ι (∑ i : σ, MvPolynomial.C (M⁻¹ l i) * h i) -
            ι (∑ i : σ, MvPolynomial.C (M⁻¹ l i) * h i -
              (MvPolynomial.X l - MvPolynomial.C (p l))) := by
        simp only [map_sub]; ring
      change ι (MvPolynomial.X l - MvPolynomial.C (p l)) ∈ J ⊔ mR • mR
      rw [hsplit]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hmem_J) (Submodule.mem_sup_right hmem_sq)
    exact hmR.le.trans hsub_le

end LocalJacobian

section DualJets

variable {R σ : Type*}

/-- First-order jet evaluation `f ↦ f(p + t ε)` into Mathlib's `DualNumber R`. -/
@[expose]
noncomputable def dualEval [CommSemiring R] (p t : σ → R) :
    MvPolynomial σ R →ₐ[R] DualNumber R :=
  MvPolynomial.aeval fun j ↦ TrivSqZeroExt.inl (p j) + TrivSqZeroExt.inr (t j)

/-- Evaluating `dualEval p t` on an indeterminate `X j` gives `p j + t j * ε`. -/
@[simp]
theorem dualEval_X [CommSemiring R] (p t : σ → R) (j : σ) :
    dualEval p t (MvPolynomial.X j) = TrivSqZeroExt.inl (p j) + TrivSqZeroExt.inr (t j) :=
  MvPolynomial.aeval_X _ j

/-- The constant part of `dualEval p t f` equals `MvPolynomial.eval p f`. -/
@[simp]
theorem dualEval_fst [CommSemiring R] (p t : σ → R) (f : MvPolynomial σ R) :
    (dualEval p t f).fst = MvPolynomial.eval p f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp; rfl
  | add a b ha hb => simp [ha, hb]
  | mul_X a j ha => simp [ha]

/-- The `ε`-coefficient of `dualEval p t f` equals `diffAt p f ⬝ᵥ t`. -/
@[simp]
theorem dualEval_snd [CommSemiring R] [Fintype σ] (p t : σ → R) (f : MvPolynomial σ R) :
    (dualEval p t f).snd = diffAt p f ⬝ᵥ t := by
  have h := TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval (fun _ : Unit ↦ f) p t ()
  change (TauCeti.jacobiMatrixAt (fun _ : Unit ↦ f) p).mulVec t () = (dualEval p t f).snd at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, diffAt_apply, mul_comm]

/-- First-order jet expansion in `DualNumber R`:
`dualEval p t f = inl (f(p)) + inr (diffAt p f ⬝ᵥ t)`. -/
theorem dualEval_apply [CommSemiring R] [Fintype σ] (p t : σ → R) (f : MvPolynomial σ R) :
    dualEval p t f =
      TrivSqZeroExt.inl (MvPolynomial.eval p f) + TrivSqZeroExt.inr (diffAt p f ⬝ᵥ t) := by
  ext <;> simp

end DualJets

section Examples

example :
    diffAt (fun _ : Fin 2 ↦ (0 : ℚ)) (MvPolynomial.X 0 + MvPolynomial.C 3 * MvPolynomial.X 1) =
      ![1, 3] := by
  ext i
  fin_cases i <;> simp

example :
    dualEval (![1, 2] : Fin 2 → ℚ) ![3, 4] (MvPolynomial.X 0 * MvPolynomial.X 1) =
      TrivSqZeroExt.inl 2 + TrivSqZeroExt.inr 10 := by
  rw [dualEval_apply]
  ext <;> simp [diffAt_mul]
  norm_num

end Examples

end PaperLib.RingTheory
