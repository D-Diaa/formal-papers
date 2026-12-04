/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Concrete Tannaka--Krein--Woronowicz Category Reconstruction

Self-contained proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
the concrete symmetric Tannaka--Krein--Woronowicz category reconstruction theorem:

1. **Finite-dimensional matrix `⋆`-subalgebra trace positivity and faithfulness**:
   For any unital `⋆`-subalgebra `M ⊆ M_d(ℂ)` and any Hilbert--Schmidt orthonormal basis `{b_k}` of
   `M`, the quadratic expression `∑ k, Tr(b_kᴴ X b_k Xᴴ)` is real, nonnegative, and vanishes if and
   only if `X` lies in the commutator span `{Y T - T Y | T ∈ M, Y ∈ M_d(ℂ)}`.
2. **GNS--Gelfand character separation**:
   Any commutative unital `ℂ`-`⋆`-algebra admitting a faithful positive linear functional with
   bounded left-multiplication operators has points separated by unital `⋆`-characters
   `A →⋆ₐ[ℂ] ℂ`.
3. **Concrete category reconstruction**:
   Combining (1) and (2) on the universal commutative `⋆`-algebra `A_C = (⨁_w M_{N^|w|}(ℂ)) / J`
   equipped with its Haar state `h([X]_w) = Tr(X P_w)` reconstructs every concrete symmetric tensor
   `⋆`-category `C` over `ℂ^N` from its unitary Tannakian subgroup `G_C ≤ U_N`.

## Main results

* `PaperLib.RepresentationTheory.Compact.matrixStarSubalgebra_trace_sum_nonneg_and_commutator`:
  positivity and commutator characterization of `∑ k, Tr(b_kᴴ X b_k Xᴴ)` for any Hilbert--Schmidt
  orthonormal basis of a finite-dimensional unital matrix `⋆`-subalgebra.
* `PaperLib.RepresentationTheory.Compact.eq_zero_of_forall_starAlgHom_eq_zero_of_faithful_state`:
  character separation for commutative unital `ℂ`-`⋆`-algebras with a faithful bounded-action state.

## References

* S. L. Woronowicz, *Tannaka--Krein duality for compact matrix pseudogroups. Twisted SU(N) groups*,
  Invent. Math. 93 (1988), no. 1, 35--76, Theorem 1.3, `doi:10.1007/bf01393687`.
* S. Malacarne, *Woronowicz Tannaka--Krein duality and free orthogonal quantum groups*,
  Math. Scand. 122 (2018), no. 1, 151--160, Theorem 4.2, `doi:10.7146/math.scand.a-97320`.
* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  SMF/AMS Texts and Monographs 20, Société Mathématique de France, 2013, Theorem 2.3.2,
  `isbn:978-2-85629-777-3`.

## Tags

Tannaka--Krein duality, Woronowicz duality, concrete tensor category, GNS construction,
Gelfand--Naimark theorem
-/

public section

open Finset
open scoped Matrix ComplexOrder

namespace PaperLib.RepresentationTheory.Compact

section MatrixStarSubalgebraTrace

variable {ι : Type*} [Fintype ι]

private lemma hs_trace_self_eq_sum_norm_sq (A : Matrix ι ι ℂ) :
    (Aᴴ * A).trace = ∑ i : ι, ∑ j : ι, ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

private lemma hs_trace_self_re_nonneg (A : Matrix ι ι ℂ) :
    0 ≤ (Aᴴ * A).trace.re := by
  rw [hs_trace_self_eq_sum_norm_sq]
  simp only [Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

private lemma hs_trace_self_im_zero (A : Matrix ι ι ℂ) :
    (Aᴴ * A).trace.im = 0 := by
  rw [hs_trace_self_eq_sum_norm_sq]
  simp only [Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]

private lemma hs_trace_self_eq_zero_iff (A : Matrix ι ι ℂ) :
    (Aᴴ * A).trace = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hre : (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2) = 0 := by
      have h' := congrArg Complex.re h
      rw [hs_trace_self_eq_sum_norm_sq] at h'
      simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using h'
    ext i j
    have hi : ∑ j' : ι, ‖A i j'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ sq_nonneg _).mp hre i (Finset.mem_univ i)
    have hij : ‖A i j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  · rintro rfl
    simp

private lemma hs_trace_self_re_pos_of_ne_zero {A : Matrix ι ι ℂ} (hA : A ≠ 0) :
    0 < (Aᴴ * A).trace.re := by
  have hne : (Aᴴ * A).trace ≠ 0 := mt (hs_trace_self_eq_zero_iff A).mp hA
  have hge : 0 ≤ (Aᴴ * A).trace.re := hs_trace_self_re_nonneg A
  refine lt_of_le_of_ne hge ?_
  intro hzero
  apply hne
  exact Complex.ext hzero.symm (hs_trace_self_im_zero A)

private lemma matrix_mul_conjTranspose_trace_eq (A : Matrix ι ι ℂ) :
    (A * Aᴴ).trace = (Aᴴ * A).trace :=
  Matrix.trace_mul_comm A Aᴴ

section WithDecidableEq

variable [DecidableEq ι]

private lemma isHermitian_poly_eval_real {M : StarSubalgebra ℂ (Matrix ι ι ℂ)}
    {a : Matrix ι ι ℂ} (haM : a ∈ M) (haH : a.IsHermitian) (P : Polynomial ℝ) :
    Polynomial.aeval a (P.map (algebraMap ℝ ℂ)) ∈ M ∧
      (Polynomial.aeval a (P.map (algebraMap ℝ ℂ))).IsHermitian := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add]
    exact ⟨M.add_mem hp.1 hq.1, hp.2.add hq.2⟩
  | monomial n r =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial]
    have hpowM : a ^ n ∈ M := M.pow_mem haM n
    have hpowH : (a ^ n).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_pow, haH.eq]
    have hterm : algebraMap ℂ (Matrix ι ι ℂ) (algebraMap ℝ ℂ r) * a ^ n = (r : ℂ) • a ^ n := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rfl
    rw [hterm]
    refine ⟨M.smul_mem hpowM _, ?_⟩
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hpowH.eq, Complex.star_def,
      Complex.conj_ofReal]

private lemma aeval_mulVec_eigenvector {a : Matrix ι ι ℂ} (haH : a.IsHermitian)
    (P : Polynomial ℂ) (i : ι) :
    (Polynomial.aeval a P) *ᵥ ⇑(haH.eigenvectorBasis i) =
      (P.eval (haH.eigenvalues i : ℂ)) • ⇑(haH.eigenvectorBasis i) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Matrix.add_mulVec, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have hterm : algebraMap ℂ (Matrix ι ι ℂ) c * a ^ n = c • a ^ n := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hterm, Matrix.smul_mulVec]
    have hpow : ∀ k : ℕ, (a ^ k) *ᵥ ⇑(haH.eigenvectorBasis i) =
        ((haH.eigenvalues i : ℂ) ^ k) • ⇑(haH.eigenvectorBasis i) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
          haH.mulVec_eigenvectorBasis]
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul, pow_succ']
        ring
    rw [hpow n, smul_smul]

private lemma eq_of_mulVec_eigenvectorBasis_eq {a : Matrix ι ι ℂ} (haH : a.IsHermitian)
    {B C : Matrix ι ι ℂ}
    (h : ∀ i : ι, B *ᵥ ⇑(haH.eigenvectorBasis i) = C *ᵥ ⇑(haH.eigenvectorBasis i)) :
    B = C := by
  have hU : (haH.eigenvectorUnitary : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    haH.eigenvectorUnitary.property
  have hBU : B * (haH.eigenvectorUnitary : Matrix ι ι ℂ) =
      C * (haH.eigenvectorUnitary : Matrix ι ι ℂ) := by
    ext r j
    have hcol := congrFun (h j) r
    have hcolU : ∀ X : Matrix ι ι ℂ,
        (X *ᵥ ⇑(haH.eigenvectorBasis j)) r =
          (X * (haH.eigenvectorUnitary : Matrix ι ι ℂ)) r j := fun X ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply]
    rwa [hcolU B, hcolU C] at hcol
  have hunit : (haH.eigenvectorUnitary : Matrix ι ι ℂ) *
      (haH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hU
  calc
    B = B * 1 := (Matrix.mul_one B).symm
    _ = B * ((haH.eigenvectorUnitary : Matrix ι ι ℂ) *
          (haH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) := by rw [hunit]
    _ = (B * (haH.eigenvectorUnitary : Matrix ι ι ℂ)) *
          (haH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (C * (haH.eigenvectorUnitary : Matrix ι ι ℂ)) *
          (haH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by rw [hBU]
    _ = C * ((haH.eigenvectorUnitary : Matrix ι ι ℂ) *
          (haH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ) := Matrix.mul_assoc _ _ _
    _ = C := by rw [hunit, Matrix.mul_one]

private def IsMinimalProj (M : StarSubalgebra ℂ (Matrix ι ι ℂ)) (p : Matrix ι ι ℂ) : Prop :=
  p ∈ M ∧ p.IsHermitian ∧ p * p = p ∧ p ≠ 0 ∧
    ∀ q ∈ M, q.IsHermitian → q * q = q → p * q = q → q = 0 ∨ q = p

private lemma minimalProj_hermitian_eq_smul {M : StarSubalgebra ℂ (Matrix ι ι ℂ)}
    {p a : Matrix ι ι ℂ} (hp : IsMinimalProj M p)
    (haM : a ∈ M) (haH : a.IsHermitian) (hpa : p * a = a) :
    ∃ c : ℝ, a = (c : ℂ) • p := by
  by_cases ha0 : a = 0
  · exact ⟨0, by simp [ha0]⟩
  let S : Finset ℝ := Finset.univ.image haH.eigenvalues
  let lagP : ℝ → Polynomial ℝ := fun μ ↦
    ∏ ν ∈ S.erase μ, Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)
  let specE : ℝ → Matrix ι ι ℂ := fun μ ↦
    Polynomial.aeval a ((lagP μ).map (algebraMap ℝ ℂ))
  have hlag_eval : ∀ μ ∈ S, ∀ ν ∈ S, (lagP μ).eval ν = if ν = μ then 1 else 0 := by
    intro μ hμ ν hν
    dsimp only [lagP]
    rw [Polynomial.eval_prod]
    by_cases hEq : ν = μ
    · subst hEq
      simp only [↓reduceIte]
      refine Finset.prod_eq_one fun x hx ↦ ?_
      have hne : ν - x ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hx).symm
      simp [hne]
    · have hmem : ν ∈ S.erase μ := Finset.mem_erase.mpr ⟨hEq, hν⟩
      simp only [hEq, ↓reduceIte]
      refine Finset.prod_eq_zero hmem ?_
      simp
  have hspec_vec : ∀ μ ∈ S, ∀ i : ι,
      specE μ *ᵥ ⇑(haH.eigenvectorBasis i) =
        (if haH.eigenvalues i = μ then (1 : ℂ) else 0) • ⇑(haH.eigenvectorBasis i) := by
    intro μ hμ i
    dsimp only [specE]
    rw [aeval_mulVec_eigenvector haH]
    have hev : ((lagP μ).map (algebraMap ℝ ℂ)).eval (haH.eigenvalues i : ℂ) =
        (((lagP μ).eval (haH.eigenvalues i) : ℝ) : ℂ) := by
      simpa using Polynomial.eval_map_apply (algebraMap ℝ ℂ) (haH.eigenvalues i)
    rw [hev, hlag_eval μ hμ (haH.eigenvalues i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    split_ifs <;> simp
  have hspec_idem : ∀ μ ∈ S, specE μ * specE μ = specE μ := by
    intro μ hμ
    apply eq_of_mulVec_eigenvectorBasis_eq haH
    intro i
    rw [← Matrix.mulVec_mulVec, hspec_vec μ hμ i, Matrix.mulVec_smul, hspec_vec μ hμ i, smul_smul]
    split_ifs <;> simp
  have hspec_ortho : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν → specE μ * specE ν = 0 := by
    intro μ hμ ν hν hne
    apply eq_of_mulVec_eigenvectorBasis_eq haH
    intro i
    rw [← Matrix.mulVec_mulVec, hspec_vec ν hν i, Matrix.mulVec_smul, hspec_vec μ hμ i, smul_smul,
      Matrix.zero_mulVec]
    by_cases h1 : haH.eigenvalues i = ν
    · simp [h1, hne.symm]
    · simp [h1]
  have hspec_ne_zero : ∀ μ ∈ S, specE μ ≠ 0 := by
    intro μ hμ h0
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hμ
    have hv := congrArg (fun X : Matrix ι ι ℂ ↦ X *ᵥ ⇑(haH.eigenvectorBasis i)) h0
    rw [hspec_vec μ hμ i, hi, ite_eq_left rfl, one_smul, Matrix.zero_mulVec] at hv
    have hne : (haH.eigenvectorBasis i : EuclideanSpace ℂ ι) ≠ 0 :=
      haH.eigenvectorBasis.orthonormal.ne_zero i
    apply hne
    ext r
    exact congrFun hv r
  have hspec_a_mul : ∀ μ ∈ S, a * specE μ = (μ : ℂ) • specE μ := by
    intro μ hμ
    apply eq_of_mulVec_eigenvectorBasis_eq haH
    intro i
    rw [← Matrix.mulVec_mulVec, hspec_vec μ hμ i, Matrix.mulVec_smul, Matrix.smul_mulVec,
      hspec_vec μ hμ i, haH.mulVec_eigenvectorBasis i]
    by_cases hEq : haH.eigenvalues i = μ
    · simp [hEq]
    · simp [hEq]
  have ha_sum : a = ∑ μ ∈ S, (μ : ℂ) • specE μ := by
    apply eq_of_mulVec_eigenvectorBasis_eq haH
    intro i
    rw [haH.mulVec_eigenvectorBasis i, Matrix.sum_mulVec]
    have hiS : haH.eigenvalues i ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [Finset.sum_eq_single (haH.eigenvalues i)]
    · rw [Matrix.smul_mulVec, hspec_vec _ hiS i, ite_eq_left rfl, one_smul]
      simp
    · intro μ hμ hne
      rw [Matrix.smul_mulVec, hspec_vec μ hμ i, ite_eq_right hne.symm, zero_smul, smul_zero]
    · intro hnot
      exact False.elim (hnot hiS)
  have hnonzero_eq_p : ∀ μ ∈ S, μ ≠ 0 → specE μ = p := by
    intro μ hμ hμ0
    have hmemH := isHermitian_poly_eval_real haM haH (lagP μ)
    have hpE : p * specE μ = specE μ := by
      have h1 : (μ : ℂ) • (p * specE μ) = (μ : ℂ) • specE μ := by
        rw [← Matrix.mul_smul, ← hspec_a_mul μ hμ, ← Matrix.mul_assoc, hpa, hspec_a_mul μ hμ]
      have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ0
      exact (smul_right_injective _ hμc) h1
    rcases hp.2.2.2.2 (specE μ) hmemH.1 hmemH.2 (hspec_idem μ hμ) hpE with h0 | hEq
    · exact False.elim (hspec_ne_zero μ hμ h0)
    · exact hEq
  have hex : ∃ μ ∈ S, μ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply ha0
    rw [ha_sum]
    exact Finset.sum_eq_zero fun μ hμ ↦ by rw [hall μ hμ]; simp
  obtain ⟨μ₀, hμ₀S, hμ₀0⟩ := hex
  refine ⟨μ₀, ?_⟩
  rw [ha_sum, Finset.sum_eq_single μ₀]
  · rw [hnonzero_eq_p μ₀ hμ₀S hμ₀0]
  · intro ν hν hne
    by_cases hν0 : ν = 0
    · simp [hν0]
    · have h1 := hnonzero_eq_p μ₀ hμ₀S hμ₀0
      have h2 := hnonzero_eq_p ν hν hν0
      have hzero := hspec_ortho μ₀ hμ₀S ν hν hne.symm
      rw [h1, h2, hp.2.2.1] at hzero
      exact False.elim (hp.2.2.2.1 hzero)
  · intro hnot
    exact False.elim (hnot hμ₀S)

private lemma minimalProj_compress_eq_smul {M : StarSubalgebra ℂ (Matrix ι ι ℂ)}
    {p x : Matrix ι ι ℂ} (hp : IsMinimalProj M p) (hxM : x ∈ M) :
    ∃ c : ℂ, p * x * p = c • p := by
  let y := p * x * p
  have hyM : y ∈ M := M.mul_mem (M.mul_mem hp.1 hxM) hp.1
  have hpy : p * y = y := by simp only [y, ← Matrix.mul_assoc, hp.2.2.1]
  have hyp : y * p = y := by simp only [y, Matrix.mul_assoc, hp.2.2.1]
  have hyHM : yᴴ ∈ M := by
    rw [← Matrix.star_eq_conjTranspose]
    exact star_mem hyM
  have hpyH : p * yᴴ = yᴴ := by
    calc
      p * yᴴ = pᴴ * yᴴ := by rw [hp.2.1.eq]
      _ = (y * p)ᴴ := (Matrix.conjTranspose_mul y p).symm
      _ = yᴴ := by rw [hyp]
  let a := ((1 / 2 : ℂ)) • (y + yᴴ)
  let b := (-(Complex.I / 2 : ℂ)) • (y - yᴴ)
  have haM : a ∈ M := M.smul_mem (M.add_mem hyM hyHM) _
  have hbM : b ∈ M := M.smul_mem (M.sub_mem hyM hyHM) _
  have haH : a.IsHermitian := by
    ext r s
    simp only [a, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      star_mul', star_add, star_star]
    have hhalf : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hhalf]
    ring
  have hbH : b.IsHermitian := by
    ext r s
    simp only [b, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      star_mul', star_sub, star_star]
    have hstar : star (-(Complex.I / 2 : ℂ)) = Complex.I / 2 := by simp [neg_div]
    rw [hstar]
    ring
  have hpa : p * a = a := by
    simp only [a, Matrix.mul_smul, Matrix.mul_add, hpy, hpyH]
  have hpb : p * b = b := by
    simp only [b, Matrix.mul_smul, Matrix.mul_sub, hpy, hpyH]
  obtain ⟨c₁, hc₁⟩ := minimalProj_hermitian_eq_smul hp haM haH hpa
  obtain ⟨c₂, hc₂⟩ := minimalProj_hermitian_eq_smul hp hbM hbH hpb
  refine ⟨(c₁ : ℂ) + Complex.I * (c₂ : ℂ), ?_⟩
  have hy_decomp : y = a + Complex.I • b := by
    ext r s
    simp only [a, b, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 2 : ℂ) * (y r s - yᴴ r s) * hI2
  change y = ((c₁ : ℂ) + Complex.I * (c₂ : ℂ)) • p
  rw [hy_decomp, hc₁, hc₂, smul_smul, add_smul]

private lemma exists_minimalProj_decomp {M : StarSubalgebra ℂ (Matrix ι ι ℂ)}
    (p : Matrix ι ι ℂ) (hpM : p ∈ M) (hpH : p.IsHermitian) (hpId : p * p = p) :
    ∃ (r : ℕ) (ps : Fin r → Matrix ι ι ℂ),
      (∀ i, IsMinimalProj M (ps i)) ∧
      (∀ i j, i ≠ j → ps i * ps j = 0) ∧
      ∑ i, ps i = p := by
  suffices h : ∀ n : ℕ, ∀ p : Matrix ι ι ℂ,
      Module.finrank ℂ (LinearMap.range (Matrix.toLin' p)) = n →
      p ∈ M → p.IsHermitian → p * p = p →
      ∃ (r : ℕ) (ps : Fin r → Matrix ι ι ℂ),
        (∀ i, IsMinimalProj M (ps i)) ∧
        (∀ i j, i ≠ j → ps i * ps j = 0) ∧
        ∑ i, ps i = p by
    exact h _ p rfl hpM hpH hpId
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hrank hpM hpH hpId
    by_cases hp0 : p = 0
    · refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      simp [hp0]
    by_cases hmin : IsMinimalProj M p
    · refine ⟨1, fun _ ↦ p, fun _ ↦ hmin, fun i j hij ↦ ?_, by simp⟩
      exact False.elim (hij (Subsingleton.elim i j))
    have hsplit : ∃ q ∈ M, q.IsHermitian ∧ q * q = q ∧ p * q = q ∧ q ≠ 0 ∧ q ≠ p := by
      dsimp only [IsMinimalProj] at hmin
      push Not at hmin
      exact hmin hpM hpH hpId hp0
    obtain ⟨q, hqM, hqH, hqId, hpq, hq0, hqp⟩ := hsplit
    have hqp_mul : q * p = q := by
      calc
        q * p = qᴴ * pᴴ := by rw [hqH.eq, hpH.eq]
        _ = (p * q)ᴴ := (Matrix.conjTranspose_mul p q).symm
        _ = qᴴ := by rw [hpq]
        _ = q := hqH.eq
    let q' := p - q
    have hq'M : q' ∈ M := M.sub_mem hpM hqM
    have hq'H : q'.IsHermitian := hpH.sub hqH
    have hq'Id : q' * q' = q' := by
      simp only [q', Matrix.mul_sub, Matrix.sub_mul, hpId, hqId, hpq, hqp_mul]
      abel
    have hq'0 : q' ≠ 0 := sub_ne_zero.mpr hqp.symm
    have hqq' : q * q' = 0 := by simp [q', Matrix.mul_sub, hqp_mul, hqId]
    have hq'q : q' * q = 0 := by simp [q', Matrix.sub_mul, hpq, hqId]
    have hdisj : LinearMap.range (Matrix.toLin' q) ⊓ LinearMap.range (Matrix.toLin' q') = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
      rw [Submodule.mem_bot]
      have hmul : q *ᵥ (q *ᵥ x) = q *ᵥ (q' *ᵥ y) := congrArg (q *ᵥ ·) hy.symm
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hqId, hqq', Matrix.zero_mulVec] at hmul
      exact hmul
    have hsup : LinearMap.range (Matrix.toLin' q) ⊔ LinearMap.range (Matrix.toLin' q') =
        LinearMap.range (Matrix.toLin' p) := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · rintro _ ⟨x, rfl⟩
          refine ⟨q *ᵥ x, ?_⟩
          change p *ᵥ (q *ᵥ x) = q *ᵥ x
          rw [Matrix.mulVec_mulVec, hpq]
        · rintro _ ⟨x, rfl⟩
          refine ⟨q' *ᵥ x, ?_⟩
          change p *ᵥ (q' *ᵥ x) = q' *ᵥ x
          rw [Matrix.mulVec_mulVec]
          have hpq' : p * q' = q' := by simp [q', Matrix.mul_sub, hpId, hpq]
          rw [hpq']
      · rintro _ ⟨x, rfl⟩
        have hdecomp : p *ᵥ x = q *ᵥ x + q' *ᵥ x := by
          change p *ᵥ x = q *ᵥ x + (p - q) *ᵥ x
          rw [Matrix.sub_mulVec, add_sub_cancel]
        rw [show Matrix.toLin' p x = p *ᵥ x from rfl, hdecomp]
        exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
    have hsum_rank : Module.finrank ℂ (LinearMap.range (Matrix.toLin' q)) +
        Module.finrank ℂ (LinearMap.range (Matrix.toLin' q')) = n := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range (Matrix.toLin' q)) (LinearMap.range (Matrix.toLin' q'))
      rw [hsup, hdisj, finrank_bot, add_zero, hrank] at hdim
      exact hdim.symm
    have hpos_of_ne_zero : ∀ X : Matrix ι ι ℂ, X ≠ 0 →
        0 < Module.finrank ℂ (LinearMap.range (Matrix.toLin' X)) := by
      intro X hX
      have hne : LinearMap.range (Matrix.toLin' X) ≠ ⊥ := by
        intro hbot
        apply hX
        ext r s
        have hv : Matrix.toLin' X (Pi.single s 1) = 0 := by
          have hmem : Matrix.toLin' X (Pi.single s 1) ∈ LinearMap.range (Matrix.toLin' X) :=
            ⟨Pi.single s 1, rfl⟩
          rwa [hbot, Submodule.mem_bot] at hmem
        have hr := congrFun hv r
        simpa [Matrix.toLin'_apply, Matrix.mulVec_single] using hr
      exact Module.finrank_pos_iff_exists_ne_zero.mpr <| by
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        exact ⟨⟨v, hv⟩, fun h0 ↦ hv0 (congrArg Subtype.val h0)⟩
    have hq_pos := hpos_of_ne_zero q hq0
    have hq'_pos := hpos_of_ne_zero q' hq'0
    obtain ⟨r₁, ps₁, hmin₁, hortho₁, hsum₁⟩ :=
      ih _ (by omega) q rfl hqM hqH hqId
    obtain ⟨r₂, ps₂, hmin₂, hortho₂, hsum₂⟩ :=
      ih _ (by omega) q' rfl hq'M hq'H hq'Id
    have hmul_sub : ∀ {A B : Matrix ι ι ℂ}, A.IsHermitian → B.IsHermitian →
        A * A = A → B * B = B → A * B = B → B * A = B := by
      intro A B hAH hBH _ _ hAB
      calc
        B * A = Bᴴ * Aᴴ := by rw [hBH.eq, hAH.eq]
        _ = (A * B)ᴴ := (Matrix.conjTranspose_mul A B).symm
        _ = B := by rw [hAB, hBH.eq]
    have hps₁_le : ∀ i, q * ps₁ i = ps₁ i := fun i ↦ by
      rw [← hsum₁, Finset.sum_mul, Finset.sum_eq_single i]
      · exact (hmin₁ i).2.2.1
      · intro j _ hji
        exact hortho₁ j i hji
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
    have hps₁_le' : ∀ i, ps₁ i * q = ps₁ i := fun i ↦
      hmul_sub hqH (hmin₁ i).2.1 hqId (hmin₁ i).2.2.1 (hps₁_le i)
    have hps₂_le : ∀ j, q' * ps₂ j = ps₂ j := fun j ↦ by
      rw [← hsum₂, Finset.sum_mul, Finset.sum_eq_single j]
      · exact (hmin₂ j).2.2.1
      · intro i _ hij
        exact hortho₂ i j hij
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ j))
    have hps₂_le' : ∀ j, ps₂ j * q' = ps₂ j := fun j ↦
      hmul_sub hq'H (hmin₂ j).2.1 hq'Id (hmin₂ j).2.2.1 (hps₂_le j)
    refine ⟨r₁ + r₂, Fin.append ps₁ ps₂, ?_, ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa [Fin.append_left] using hmin₁ i
      · simpa [Fin.append_right] using hmin₂ j
    · intro k₁ k₂
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) k₁
      · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) k₂
        · intro hne
          simp only [Fin.append_left]
          exact hortho₁ i₁ i₂ (fun h ↦ hne (by rw [h]))
        · intro _
          simp only [Fin.append_left, Fin.append_right]
          calc
            ps₁ i₁ * ps₂ j₂ = (ps₁ i₁ * q) * (q' * ps₂ j₂) := by rw [hps₁_le' i₁, hps₂_le j₂]
            _ = ps₁ i₁ * ((q * q') * ps₂ j₂) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hqq', Matrix.zero_mul, Matrix.mul_zero]
      · refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) k₂
        · intro _
          simp only [Fin.append_left, Fin.append_right]
          calc
            ps₂ j₁ * ps₁ i₂ = (ps₂ j₁ * q') * (q * ps₁ i₂) := by rw [hps₂_le' j₁, hps₁_le i₂]
            _ = ps₂ j₁ * ((q' * q) * ps₁ i₂) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hq'q, Matrix.zero_mul, Matrix.mul_zero]
        · intro hne
          simp only [Fin.append_right]
          exact hortho₂ j₁ j₂ (fun h ↦ hne (by rw [h]))
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, hsum₁, hsum₂, q', add_sub_cancel]

private lemma hs_trace_sum_basis_independent {M : StarSubalgebra ℂ (Matrix ι ι ℂ)}
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₁] [DecidableEq κ₂]
    (b₁ : κ₁ → Matrix ι ι ℂ) (b₂ : κ₂ → Matrix ι ι ℂ)
    (hb₁M : ∀ k, b₁ k ∈ M) (hb₂M : ∀ k, b₂ k ∈ M)
    (hb₁O : ∀ k₁ k₂, ((b₁ k₁)ᴴ * b₁ k₂).trace = if k₁ = k₂ then 1 else 0)
    (hb₂O : ∀ k₁ k₂, ((b₂ k₁)ᴴ * b₂ k₂).trace = if k₁ = k₂ then 1 else 0)
    (hb₁S : ∀ T ∈ M, ∃ c : κ₁ → ℂ, T = ∑ k, c k • b₁ k)
    (hb₂S : ∀ T ∈ M, ∃ c : κ₂ → ℂ, T = ∑ k, c k • b₂ k)
    (X : Matrix ι ι ℂ) :
    ∑ k₁ : κ₁, ((b₁ k₁)ᴴ * X * b₁ k₁ * Xᴴ).trace =
      ∑ k₂ : κ₂, ((b₂ k₂)ᴴ * X * b₂ k₂ * Xᴴ).trace := by
  have hexp₁ : ∀ T ∈ M, T = ∑ k₁ : κ₁, (((b₁ k₁)ᴴ * T).trace) • b₁ k₁ := by
    intro T hTM
    obtain ⟨c, rfl⟩ := hb₁S T hTM
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    congr 1
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single k₁]
    · rw [Matrix.mul_smul, Matrix.trace_smul, hb₁O k₁ k₁, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro j _ hne
      rw [Matrix.mul_smul, Matrix.trace_smul, hb₁O k₁ j, ite_eq_right hne.symm, smul_eq_mul,
        mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ k₁))
  have hexp₂ : ∀ T ∈ M, T = ∑ k₂ : κ₂, (((b₂ k₂)ᴴ * T).trace) • b₂ k₂ := by
    intro T hTM
    obtain ⟨c, rfl⟩ := hb₂S T hTM
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    congr 1
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single k₂]
    · rw [Matrix.mul_smul, Matrix.trace_smul, hb₂O k₂ k₂, ite_eq_left rfl, smul_eq_mul, mul_one]
    · intro j _ hne
      rw [Matrix.mul_smul, Matrix.trace_smul, hb₂O k₂ j, ite_eq_right hne.symm, smul_eq_mul,
        mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ k₂))
  let U : κ₂ → κ₁ → ℂ := fun k₂ k₁ ↦ ((b₂ k₂)ᴴ * b₁ k₁).trace
  have hunit₁ : ∀ k₂ k₂', ∑ k₁ : κ₁, U k₂ k₁ * star (U k₂' k₁) = if k₂ = k₂' then 1 else 0 := by
    intro k₂ k₂'
    have hrew : ∀ k₁ : κ₁, star (U k₂' k₁) = ((b₁ k₁)ᴴ * b₂ k₂').trace := fun k₁ ↦ by
      dsimp only [U]
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    simp_rw [hrew]
    have hEq := hexp₁ (b₂ k₂') (hb₂M k₂')
    calc
      ∑ k₁ : κ₁, ((b₂ k₂)ᴴ * b₁ k₁).trace * ((b₁ k₁)ᴴ * b₂ k₂').trace
          = ((b₂ k₂)ᴴ * ∑ k₁ : κ₁, (((b₁ k₁)ᴴ * b₂ k₂').trace) • b₁ k₁).trace := by
            rw [Matrix.mul_sum, Matrix.trace_sum]
            refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
      _ = ((b₂ k₂)ᴴ * b₂ k₂').trace := by rw [← hEq]
      _ = if k₂ = k₂' then 1 else 0 := hb₂O k₂ k₂'
  calc
    ∑ k₁ : κ₁, ((b₁ k₁)ᴴ * X * b₁ k₁ * Xᴴ).trace
        = ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ k₂' : κ₂,
            star (U k₂ k₁) * U k₂' k₁ * ((b₂ k₂)ᴴ * X * b₂ k₂' * Xᴴ).trace := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          have h1 := hexp₂ (b₁ k₁) (hb₁M k₁)
          have h1H : (b₁ k₁)ᴴ = ∑ k₂ : κ₂, star (U k₂ k₁) • (b₂ k₂)ᴴ := by
            conv_lhs => rw [h1]
            rw [Matrix.conjTranspose_sum]
            refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
            rw [Matrix.conjTranspose_smul]
          conv_lhs => rw [h1H, h1]
          rw [Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k₂' _ ↦ ?_
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          ring
    _ = ∑ k₂ : κ₂, ∑ k₂' : κ₂,
          (∑ k₁ : κ₁, U k₂' k₁ * star (U k₂ k₁)) * ((b₂ k₂)ᴴ * X * b₂ k₂' * Xᴴ).trace := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂' _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          ring
    _ = ∑ k₂ : κ₂, ((b₂ k₂)ᴴ * X * b₂ k₂ * Xᴴ).trace := by
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [Finset.sum_eq_single k₂]
          · rw [hunit₁ k₂ k₂, ite_eq_left rfl, one_mul]
          · intro k₂' _ hne
            rw [hunit₁ k₂' k₂, ite_eq_right hne, zero_mul]
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ k₂))

/-- For any finite-dimensional unital matrix `⋆`-subalgebra `M ⊆ M_d(ℂ)`, any Hilbert--Schmidt
orthonormal basis `{b_k}` of `M`, and any `X : Matrix ι ι ℂ`, the quadratic trace sum
`∑ k, ((b k)ᴴ * X * b k * Xᴴ).trace` is real and nonnegative, and vanishes only if `X` lies in
the commutator span `{Y * T - T * Y | T ∈ M, Y ∈ M_d(ℂ)}`. -/
theorem matrixStarSubalgebra_trace_sum_nonneg_and_commutator
    {M : StarSubalgebra ℂ (Matrix ι ι ℂ)}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : κ → Matrix ι ι ℂ)
    (hbM : ∀ k, b k ∈ M)
    (hbO : ∀ k₁ k₂, ((b k₁)ᴴ * b k₂).trace = if k₁ = k₂ then 1 else 0)
    (hbS : ∀ T ∈ M, ∃ c : κ → ℂ, T = ∑ k, c k • b k)
    (X : Matrix ι ι ℂ) :
    0 ≤ (∑ k : κ, ((b k)ᴴ * X * b k * Xᴴ).trace).re ∧
      (∑ k : κ, ((b k)ᴴ * X * b k * Xᴴ).trace).im = 0 ∧
      ((∑ k : κ, ((b k)ᴴ * X * b k * Xᴴ).trace) = 0 →
        X ∈ Submodule.span ℂ
          {D : Matrix ι ι ℂ | ∃ T ∈ M, ∃ Y : Matrix ι ι ℂ, D = Y * T - T * Y}) := by
  classical
  obtain ⟨r, ps, hmin, hortho, hsum_one⟩ :=
    exists_minimalProj_decomp (M := M) 1 M.one_mem Matrix.isHermitian_one (Matrix.one_mul 1)
  have hpi_tr_pos : ∀ i : Fin r, 0 < (ps i).trace.re := fun i ↦ by
    have htr : ((ps i)ᴴ * ps i).trace = (ps i).trace := by
      rw [(hmin i).2.1.eq, (hmin i).2.2.1]
    rw [← htr]
    exact hs_trace_self_re_pos_of_ne_zero (hmin i).2.2.2.1
  have hpi_tr_im : ∀ i : Fin r, (ps i).trace.im = 0 := fun i ↦ by
    have htr : ((ps i)ᴴ * ps i).trace = (ps i).trace := by
      rw [(hmin i).2.1.eq, (hmin i).2.2.1]
    rw [← htr]
    exact hs_trace_self_im_zero (ps i)
  let Rel : Fin r → Fin r → Prop := fun i j ↦ ∃ a ∈ M, ps i * a * ps j ≠ 0
  have hpartial : ∀ i j, Rel i j →
      ∃ u ∈ M, ps i * u = u ∧ u * ps j = u ∧ uᴴ * u = ps j ∧ u * uᴴ = ps i := by
    intro i j ⟨a, haM, hne⟩
    let y := ps i * a * ps j
    have hyM : y ∈ M := M.mul_mem (M.mul_mem (hmin i).1 haM) (hmin j).1
    have hyH : yᴴ ∈ M := by rw [← Matrix.star_eq_conjTranspose]; exact star_mem hyM
    have hpy : ps i * y = y := by simp only [y, ← Matrix.mul_assoc, (hmin i).2.2.1]
    have hyp : y * ps j = y := by simp only [y, Matrix.mul_assoc, (hmin j).2.2.1]
    have hyHy : ps j * (yᴴ * y) * ps j = yᴴ * y := by
      have h1 : ps j * yᴴ = yᴴ := by
        calc
          ps j * yᴴ = (ps j)ᴴ * yᴴ := by rw [(hmin j).2.1.eq]
          _ = (y * ps j)ᴴ := (Matrix.conjTranspose_mul y (ps j)).symm
          _ = yᴴ := by rw [hyp]
      calc
        ps j * (yᴴ * y) * ps j = (ps j * yᴴ) * (y * ps j) := by simp only [Matrix.mul_assoc]
        _ = yᴴ * y := by rw [h1, hyp]
    obtain ⟨c, hc⟩ := minimalProj_compress_eq_smul (hmin j) (M.mul_mem hyH hyM)
    rw [hyHy] at hc
    have htr : (yᴴ * y).trace = c * (ps j).trace := by
      rw [hc, Matrix.trace_smul, smul_eq_mul]
    have hcre : 0 < c.re ∧ c.im = 0 := by
      have htr_re := congrArg Complex.re htr
      have htr_im := congrArg Complex.im htr
      simp only [Complex.mul_re, Complex.mul_im, hpi_tr_im j, mul_zero,
        sub_zero] at htr_re htr_im
      have hym : (yᴴ * y).trace.im = 0 := hs_trace_self_im_zero y
      have hyr : 0 < (yᴴ * y).trace.re := hs_trace_self_re_pos_of_ne_zero hne
      have hpj_pos : 0 < (ps j).trace.re := hpi_tr_pos j
      have him : c.im = 0 := by
        rw [hym, zero_add] at htr_im
        exact (mul_eq_zero.mp htr_im.symm).resolve_right (ne_of_gt hpj_pos)
      have hre : 0 < c.re := by nlinarith
      exact ⟨hre, him⟩
    have hc_eq : c = (c.re : ℂ) := Complex.ext rfl hcre.2
    let α : ℝ := (Real.sqrt c.re)⁻¹
    let u : Matrix ι ι ℂ := (α : ℂ) • y
    have hα_sq : (α : ℂ) * (α : ℂ) * c = 1 := by
      rw [hc_eq]
      have hpos : 0 < c.re := hcre.1
      have hsq : Real.sqrt c.re * Real.sqrt c.re = c.re := Real.mul_self_sqrt hpos.le
      have hne0 : Real.sqrt c.re ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      exact_mod_cast (show α * α * c.re = 1 by dsimp only [α]; field_simp [hne0]; linarith)
    have huM : u ∈ M := M.smul_mem hyM _
    have hpu : ps i * u = u := by simp only [u, Matrix.mul_smul, hpy]
    have hup : u * ps j = u := by simp only [u, Matrix.smul_mul, hyp]
    have huHu : uᴴ * u = ps j := by
      simp only [u, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc]
      rw [← mul_assoc, hα_sq, one_smul]
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, Matrix.mul_zero] at huHu
      exact (hmin j).2.2.2.1 huHu.symm
    have huuH_comp : ps i * (u * uᴴ) * ps i = u * uᴴ := by
      have h1 : uᴴ * ps i = uᴴ := by
        calc
          uᴴ * ps i = uᴴ * (ps i)ᴴ := by rw [(hmin i).2.1.eq]
          _ = (ps i * u)ᴴ := (Matrix.conjTranspose_mul (ps i) u).symm
          _ = uᴴ := by rw [hpu]
      calc
        ps i * (u * uᴴ) * ps i = (ps i * u) * (uᴴ * ps i) := by simp only [Matrix.mul_assoc]
        _ = u * uᴴ := by rw [hpu, h1]
    have huHM : uᴴ ∈ M := by rw [← Matrix.star_eq_conjTranspose]; exact star_mem huM
    obtain ⟨d, hd⟩ := minimalProj_compress_eq_smul (hmin i) (M.mul_mem huM huHM)
    rw [huuH_comp] at hd
    have hd1 : d = 1 := by
      have hmul : (u * uᴴ) * u = d • u := by rw [hd, Matrix.smul_mul, hpu]
      rw [Matrix.mul_assoc, huHu, hup] at hmul
      have hsub : (d - 1) • u = 0 := by rw [sub_smul, one_smul, ← hmul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu_ne)
    rw [hd1, one_smul] at hd
    exact ⟨u, huM, hpu, hup, huHu, hd⟩
  have hRel_refl : ∀ i, Rel i i := fun i ↦
    ⟨1, M.one_mem, by rw [Matrix.mul_one, (hmin i).2.2.1]; exact (hmin i).2.2.2.1⟩
  have hRel_symm : ∀ {i j}, Rel i j → Rel j i := by
    intro i j ⟨a, haM, hne⟩
    refine ⟨aᴴ, by rw [← Matrix.star_eq_conjTranspose]; exact star_mem haM, ?_⟩
    intro h0
    apply hne
    have h0H := congrArg Matrix.conjTranspose h0
    simp only [Matrix.conjTranspose_mul, (hmin i).2.1.eq, (hmin j).2.1.eq,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero, Matrix.mul_assoc] at h0H
    simpa only [Matrix.mul_assoc] using h0H
  have hRel_trans : ∀ {i j k}, Rel i j → Rel j k → Rel i k := by
    intro i j k hij hjk
    obtain ⟨u, huM, hpu, hup, huHu, _⟩ := hpartial i j hij
    obtain ⟨w, hwM, hpw, hwp, hwHw, _⟩ := hpartial j k hjk
    refine ⟨u * w, M.mul_mem huM hwM, ?_⟩
    have hcomp : ps i * (u * w) * ps k = u * w := by
      rw [← Matrix.mul_assoc, hpu, Matrix.mul_assoc, hwp]
    rw [hcomp]
    intro h0
    have hprod : (u * w)ᴴ * (u * w) = ps k := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ, huHu, hpw, hwHw]
    rw [h0, Matrix.mul_zero] at hprod
    exact (hmin k).2.2.2.1 hprod.symm
  let classOf : Fin r → Finset (Fin r) := fun i ↦ Finset.univ.filter (fun j ↦ Rel i j)
  have hclass_ne : ∀ i, (classOf i).Nonempty := fun i ↦
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hRel_refl i⟩⟩
  let rep : Fin r → Fin r := fun i ↦ (classOf i).min' (hclass_ne i)
  have hrep_rel : ∀ i, Rel i (rep i) := fun i ↦
    (Finset.mem_filter.mp (Finset.min'_mem (classOf i) (hclass_ne i))).2
  have hrep_eq_iff : ∀ i j, rep i = rep j ↔ Rel i j := by
    intro i j
    constructor
    · intro hEq
      have h1 : Rel i (rep i) := hrep_rel i
      have h2 : Rel j (rep j) := hrep_rel j
      rw [hEq] at h1
      exact hRel_trans h1 (hRel_symm h2)
    · intro hij
      have hset : classOf i = classOf j := by
        ext k
        simp only [classOf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hik ↦ hRel_trans (hRel_symm hij) hik, fun hjk ↦ hRel_trans hij hjk⟩
      simp only [rep, hset]
  let vData := fun i : Fin r ↦ hpartial i (rep i) (hrep_rel i)
  let v : Fin r → Matrix ι ι ℂ := fun i ↦ Classical.choose (vData i)
  have hvM : ∀ i, v i ∈ M := fun i ↦ (Classical.choose_spec (vData i)).1
  have hvpL : ∀ i, ps i * v i = v i := fun i ↦ (Classical.choose_spec (vData i)).2.1
  have hvpR : ∀ i, v i * ps (rep i) = v i := fun i ↦ (Classical.choose_spec (vData i)).2.2.1
  have hvHv : ∀ i, (v i)ᴴ * v i = ps (rep i) := fun i ↦ (Classical.choose_spec (vData i)).2.2.2.1
  have hvvH : ∀ i, v i * (v i)ᴴ = ps i := fun i ↦ (Classical.choose_spec (vData i)).2.2.2.2
  let PairIdx := {p : Fin r × Fin r // rep p.1 = rep p.2}
  let mNorm : Fin r → ℝ := fun c ↦ Real.sqrt (ps c).trace.re
  have hmNorm_pos : ∀ c, 0 < mNorm c := fun c ↦ Real.sqrt_pos.mpr (hpi_tr_pos c)
  have hmNorm_sq : ∀ c, (mNorm c : ℂ) ^ 2 = (ps c).trace := fun c ↦ by
    have hre : mNorm c * mNorm c = (ps c).trace.re := Real.mul_self_sqrt (hpi_tr_pos c).le
    exact Complex.ext (by simp [sq, hre]) (by simp [sq, hpi_tr_im c])
  let eUnit : PairIdx → Matrix ι ι ℂ := fun q ↦
    ((mNorm (rep q.1.1))⁻¹ : ℂ) • (v q.1.1 * (v q.1.2)ᴴ)
  have heUnitM : ∀ q : PairIdx, eUnit q ∈ M := fun q ↦ by
    have hv2H : (v q.1.2)ᴴ ∈ M := by
      rw [← Matrix.star_eq_conjTranspose]
      exact star_mem (hvM q.1.2)
    exact M.smul_mem (M.mul_mem (hvM q.1.1) hv2H) _
  have heUnitO : ∀ q₁ q₂ : PairIdx,
      ((eUnit q₁)ᴴ * eUnit q₂).trace = if q₁ = q₂ then 1 else 0 := by
    intro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩
    dsimp only [eUnit]
    simp only [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hinner : ((v j₁ * (v i₁)ᴴ) * (v i₂ * (v j₂)ᴴ)).trace =
        if i₁ = i₂ ∧ j₁ = j₂ then (ps (rep i₁)).trace else 0 := by
      have hmid : (v i₁)ᴴ * v i₂ = if i₁ = i₂ then ps (rep i₁) else 0 := by
        by_cases hi : i₁ = i₂
        · subst hi; simp [hvHv]
        · rw [ite_eq_right hi]
          have h1 : (v i₁)ᴴ * ps i₁ = (v i₁)ᴴ := by
            calc
              (v i₁)ᴴ * ps i₁ = (v i₁)ᴴ * (ps i₁)ᴴ := by rw [(hmin i₁).2.1.eq]
              _ = (ps i₁ * v i₁)ᴴ := (Matrix.conjTranspose_mul (ps i₁) (v i₁)).symm
              _ = (v i₁)ᴴ := by rw [hvpL i₁]
          calc
            (v i₁)ᴴ * v i₂ = ((v i₁)ᴴ * ps i₁) * (ps i₂ * v i₂) := by rw [h1, hvpL i₂]
            _ = (v i₁)ᴴ * ((ps i₁ * ps i₂) * v i₂) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hortho i₁ i₂ hi, Matrix.zero_mul, Matrix.mul_zero]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [ite_eq_left rfl] at hmid
        have hstep : (v j₁ * (v i₁)ᴴ) * (v i₁ * (v j₂)ᴴ) = v j₁ * (v j₂)ᴴ := by
          calc
            (v j₁ * (v i₁)ᴴ) * (v i₁ * (v j₂)ᴴ)
                = v j₁ * (((v i₁)ᴴ * v i₁) * (v j₂)ᴴ) := by simp only [Matrix.mul_assoc]
            _ = v j₁ * (ps (rep i₁) * (v j₂)ᴴ) := by rw [hmid]
            _ = (v j₁ * ps (rep j₁)) * (v j₂)ᴴ := by rw [h₁, Matrix.mul_assoc]
            _ = v j₁ * (v j₂)ᴴ := by rw [hvpR j₁]
        rw [hstep, Matrix.trace_mul_comm (v j₁) (v j₂)ᴴ]
        by_cases hj : j₁ = j₂
        · subst hj
          simp [hvHv, h₁]
        · simp only [true_and, hj, ↓reduceIte]
          have h2 : (v j₂)ᴴ * ps j₂ = (v j₂)ᴴ := by
            calc
              (v j₂)ᴴ * ps j₂ = (v j₂)ᴴ * (ps j₂)ᴴ := by rw [(hmin j₂).2.1.eq]
              _ = (ps j₂ * v j₂)ᴴ := (Matrix.conjTranspose_mul (ps j₂) (v j₂)).symm
              _ = (v j₂)ᴴ := by rw [hvpL j₂]
          have hzero : (v j₂)ᴴ * v j₁ = 0 := by
            calc
              (v j₂)ᴴ * v j₁ = ((v j₂)ᴴ * ps j₂) * (ps j₁ * v j₁) := by rw [h2, hvpL j₁]
              _ = (v j₂)ᴴ * ((ps j₂ * ps j₁) * v j₁) := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hortho j₂ j₁ (Ne.symm hj), Matrix.zero_mul, Matrix.mul_zero]
          rw [hzero, Matrix.trace_zero]
      · rw [ite_eq_right hi] at hmid
        have hzero : (v j₁ * (v i₁)ᴴ) * (v i₂ * (v j₂)ᴴ) = 0 := by
          calc
            (v j₁ * (v i₁)ᴴ) * (v i₂ * (v j₂)ᴴ)
                = v j₁ * (((v i₁)ᴴ * v i₂) * (v j₂)ᴴ) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hmid, Matrix.zero_mul, Matrix.mul_zero]
        simp [hzero, hi]
    rw [hinner]
    by_cases hEq : (⟨(i₁, j₁), h₁⟩ : PairIdx) = ⟨(i₂, j₂), h₂⟩
    · have hij : i₁ = i₂ ∧ j₁ = j₂ := Prod.mk.inj (Subtype.mk.inj hEq)
      rcases hij with ⟨rfl, rfl⟩
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left rfl, ← hmNorm_sq (rep i₁), sq]
      have hne : (mNorm (rep i₁) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hmNorm_pos _))
      field_simp [hne]
    · have hnot : ¬ (i₁ = i₂ ∧ j₁ = j₂) := by
        rintro ⟨rfl, rfl⟩
        exact hEq rfl
      rw [ite_eq_right hnot, ite_eq_right hEq, mul_zero]
  have heUnitS : ∀ T ∈ M, ∃ c : PairIdx → ℂ, T = ∑ q : PairIdx, c q • eUnit q := by
    intro T hTM
    have hcomp : ∀ q : PairIdx, ∃ c : ℂ, ps q.1.1 * T * ps q.1.2 = c • eUnit q := by
      intro ⟨⟨i, j⟩, hij⟩
      have hviHM : (v i)ᴴ ∈ M := by rw [← Matrix.star_eq_conjTranspose]; exact star_mem (hvM i)
      obtain ⟨c, hc⟩ := minimalProj_compress_eq_smul (hmin (rep i))
        (M.mul_mem (M.mul_mem hviHM hTM) (hvM j))
      have hmid : ps (rep i) * ((v i)ᴴ * T * v j) * ps (rep i) = (v i)ᴴ * T * v j := by
        have h1 : ps (rep i) * (v i)ᴴ = (v i)ᴴ := by
          calc
            ps (rep i) * (v i)ᴴ = (ps (rep i))ᴴ * (v i)ᴴ := by rw [(hmin (rep i)).2.1.eq]
            _ = (v i * ps (rep i))ᴴ := (Matrix.conjTranspose_mul (v i) (ps (rep i))).symm
            _ = (v i)ᴴ := by rw [hvpR i]
        calc
          ps (rep i) * ((v i)ᴴ * T * v j) * ps (rep i)
              = (ps (rep i) * (v i)ᴴ) * T * (v j * ps (rep j)) := by
                rw [hij]; simp only [Matrix.mul_assoc]
          _ = (v i)ᴴ * T * v j := by rw [h1, hvpR j]
      rw [hmid] at hc
      refine ⟨c * (mNorm (rep i) : ℂ), ?_⟩
      have hne : (mNorm (rep i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hmNorm_pos _))
      calc
        ps i * T * ps j = (v i * (v i)ᴴ) * T * (v j * (v j)ᴴ) := by rw [hvvH i, hvvH j]
        _ = v i * ((v i)ᴴ * T * v j) * (v j)ᴴ := by simp only [Matrix.mul_assoc]
        _ = v i * (c • ps (rep i)) * (v j)ᴴ := by rw [hc]
        _ = c • ((v i * ps (rep i)) * (v j)ᴴ) := by simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = c • (v i * (v j)ᴴ) := by rw [hvpR i]
        _ = (c * (mNorm (rep i) : ℂ)) • eUnit ⟨(i, j), hij⟩ := by
              dsimp only [eUnit]
              rw [smul_smul]
              congr 1
              field_simp [hne]
    choose coeff hcoeff using hcomp
    refine ⟨coeff, ?_⟩
    have hdecomp : T = ∑ i : Fin r, ∑ j : Fin r, ps i * T * ps j := by
      calc
        T = 1 * T * 1 := by simp
        _ = (∑ i : Fin r, ps i) * T * (∑ j : Fin r, ps j) := by rw [hsum_one]
        _ = ∑ i : Fin r, (ps i * T) * (∑ j : Fin r, ps j) := by
              rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ i : Fin r, ∑ j : Fin r, ps i * T * ps j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
    rw [hdecomp, ← Fintype.sum_prod_type']
    have hsub : ∑ p : Fin r × Fin r, ps p.1 * T * ps p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r ↦ rep p.1 = rep p.2),
          ps p.1 * T * ps p.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun p _ hnot ↦ ?_
      have hnotRel : ¬ Rel p.1 p.2 := by
        rw [← hrep_eq_iff]
        intro hEq
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hEq⟩)
      by_contra hne
      exact hnotRel ⟨T, hTM, hne⟩
    rw [hsub]
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : PairIdx))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun q _ ↦ ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩, rfl⟩)
      (fun p hp ↦ hcoeff ⟨p, (Finset.mem_filter.mp hp).2⟩)
  have hEqSum := hs_trace_sum_basis_independent b eUnit hbM heUnitM hbO heUnitO hbS heUnitS X
  rw [hEqSum]
  let reps : Finset (Fin r) := Finset.univ.image rep
  let Sblk : Fin r → Matrix ι ι ℂ := fun c ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ rep i = c), (v i)ᴴ * X * v i
  have hsum_formula :
      ∑ q : PairIdx, ((eUnit q)ᴴ * X * eUnit q * Xᴴ).trace =
        ∑ c ∈ reps, ((((mNorm c) ^ 2)⁻¹ : ℝ) : ℂ) * ((Sblk c) * (Sblk c)ᴴ).trace := by
    have hterm : ∀ q : PairIdx,
        ((eUnit q)ᴴ * X * eUnit q * Xᴴ).trace =
          ((((mNorm (rep q.1.1)) ^ 2)⁻¹ : ℝ) : ℂ) *
            (((v q.1.1)ᴴ * X * v q.1.1) * ((v q.1.2)ᴴ * X * v q.1.2)ᴴ).trace := by
      intro ⟨⟨i, j⟩, hij⟩
      dsimp only [eUnit]
      simp only [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hscale : ((((mNorm (rep i))⁻¹ : ℂ) * ((mNorm (rep i))⁻¹ : ℂ))) =
          ((((mNorm (rep i)) ^ 2)⁻¹ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hscale]
      congr 1
      calc
        (v j * (v i)ᴴ * X * (v i * (v j)ᴴ) * Xᴴ).trace
            = (v j * ((v i)ᴴ * X * v i * (v j)ᴴ * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
        _ = (((v i)ᴴ * X * v i * (v j)ᴴ * Xᴴ) * v j).trace := Matrix.trace_mul_comm _ _
        _ = (((v i)ᴴ * X * v i) * ((v j)ᴴ * (Xᴴ * v j))).trace := by
              simp only [Matrix.mul_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : PairIdx ↦ rep q.1.1)
      (fun q _ ↦ Finset.mem_image_of_mem rep (Finset.mem_univ q.1.1))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hfactor : ∑ q ∈ Finset.univ.filter (fun q : PairIdx ↦ rep q.1.1 = c),
          ((((mNorm (rep q.1.1)) ^ 2)⁻¹ : ℝ) : ℂ) *
            (((v q.1.1)ᴴ * X * v q.1.1) * ((v q.1.2)ᴴ * X * v q.1.2)ᴴ).trace =
        ((((mNorm c) ^ 2)⁻¹ : ℝ) : ℂ) *
          ∑ q ∈ Finset.univ.filter (fun q : PairIdx ↦ rep q.1.1 = c),
            (((v q.1.1)ᴴ * X * v q.1.1) * ((v q.1.2)ᴴ * X * v q.1.2)ᴴ).trace := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [(Finset.mem_filter.mp hq).2]
    rw [hfactor]
    congr 1
    let Fc : Finset (Fin r) := Finset.univ.filter (fun i : Fin r ↦ rep i = c)
    have hSblk : ((Sblk c) * (Sblk c)ᴴ).trace =
        ∑ p ∈ Fc ×ˢ Fc, (((v p.1)ᴴ * X * v p.1) * ((v p.2)ᴴ * X * v p.2)ᴴ).trace := by
      dsimp only [Sblk, Fc]
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.trace_sum]
    rw [hSblk]
    refine Finset.sum_bij (fun q _ ↦ q.1) ?_ ?_ ?_ ?_
    · intro ⟨⟨i, j⟩, hij⟩ hq
      have hi : rep i = c := (Finset.mem_filter.mp hq).2
      have hj : rep j = c := hij.symm.trans hi
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    · intro q₁ _ q₂ _ hEq
      exact Subtype.ext hEq
    · intro ⟨i, j⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hi, hj⟩
      have hi' : rep i = c := (Finset.mem_filter.mp hi).2
      have hj' : rep j = c := (Finset.mem_filter.mp hj).2
      exact ⟨⟨(i, j), hi'.trans hj'.symm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩, rfl⟩
    · intro _ _
      rfl
  rw [hsum_formula]
  have hterm_re : ∀ c ∈ reps,
      0 ≤ (((((mNorm c) ^ 2)⁻¹ : ℝ) : ℂ) * ((Sblk c) * (Sblk c)ᴴ).trace).re := fun c _ ↦ by
    rw [matrix_mul_conjTranspose_trace_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hs_trace_self_re_nonneg (Sblk c))
  have hterm_im : ∀ c ∈ reps,
      (((((mNorm c) ^ 2)⁻¹ : ℝ) : ℂ) * ((Sblk c) * (Sblk c)ᴴ).trace).im = 0 := fun c _ ↦ by
    rw [matrix_mul_conjTranspose_trace_eq, Complex.mul_im, Complex.ofReal_im, zero_mul, add_zero,
      hs_trace_self_im_zero, mul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg hterm_re
  · rw [Complex.im_sum]
    exact Finset.sum_eq_zero hterm_im
  · intro hzero
    have hre0 : ∑ c ∈ reps,
        (((((mNorm c) ^ 2)⁻¹ : ℝ) : ℂ) * ((Sblk c) * (Sblk c)ᴴ).trace).re = 0 := by
      have h' := congrArg Complex.re hzero
      simpa only [Complex.re_sum, Complex.zero_re] using h'
    have hSblk0 : ∀ c ∈ reps, Sblk c = 0 := by
      intro c hc
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_re).mp hre0 c hc
      rw [matrix_mul_conjTranspose_trace_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hterm0
      have hpos : 0 < ((mNorm c) ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos (hmNorm_pos c))
      have htr0 : ((Sblk c)ᴴ * Sblk c).trace.re = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hpos)
      exact (hs_trace_self_eq_zero_iff (Sblk c)).mp
        (Complex.ext htr0 (hs_trace_self_im_zero (Sblk c)))
    have hcomm_ann : ∀ Z : Matrix ι ι ℂ, (∀ T ∈ M, T * Z = Z * T) → (X * Z).trace = 0 := by
      intro Z hZ
      calc
        (X * Z).trace = (X * Z * 1).trace := by rw [Matrix.mul_one]
        _ = (X * Z * ∑ i : Fin r, ps i).trace := by rw [hsum_one]
        _ = ∑ i : Fin r, (X * Z * ps i).trace := by rw [Matrix.mul_sum, Matrix.trace_sum]
        _ = ∑ i : Fin r, ((v i)ᴴ * X * v i * Z).trace := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hcomm_vi : v i * Z = Z * v i := hZ (v i) (hvM i)
              calc
                (X * Z * ps i).trace = (X * Z * (v i * (v i)ᴴ)).trace := by rw [hvvH i]
                _ = (X * (Z * v i) * (v i)ᴴ).trace := by simp only [Matrix.mul_assoc]
                _ = (X * (v i * Z) * (v i)ᴴ).trace := by rw [← hcomm_vi]
                _ = ((v i)ᴴ * (X * (v i * Z))).trace := Matrix.trace_mul_comm _ _
                _ = ((v i)ᴴ * X * v i * Z).trace := by simp only [Matrix.mul_assoc]
        _ = ∑ c ∈ reps, ((Sblk c) * Z).trace := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := rep)
                (fun i _ ↦ Finset.mem_image_of_mem rep (Finset.mem_univ i))]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              dsimp only [Sblk]
              rw [Finset.sum_mul, Matrix.trace_sum]
        _ = 0 := Finset.sum_eq_zero fun c hc ↦ by
              rw [hSblk0 c hc, Matrix.zero_mul, Matrix.trace_zero]
    let K : Submodule ℂ (Matrix ι ι ℂ) :=
      Submodule.span ℂ {D : Matrix ι ι ℂ | ∃ T ∈ M, ∃ Y : Matrix ι ι ℂ, D = Y * T - T * Y}
    by_contra hXnot
    let toEuc : Matrix ι ι ℂ ≃ₗ[ℂ] EuclideanSpace ℂ (ι × ι) :=
      { toFun := fun A ↦ (WithLp.equiv 2 (ι × ι → ℂ)).symm (fun p ↦ A p.1 p.2)
        invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hinner_eq : ∀ A B : Matrix ι ι ℂ,
        @inner ℂ _ _ (toEuc A) (toEuc B) = (Aᴴ * B).trace := fun A B ↦ by
      rw [PiLp.inner_apply]
      simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [RCLike.inner_apply]
      change B j i * star (A j i) = star (A j i) * B j i
      ring
    let KE : Submodule ℂ (EuclideanSpace ℂ (ι × ι)) := K.map toEuc.toLinearMap
    let projX : EuclideanSpace ℂ (ι × ι) := KE.starProjection (toEuc X)
    let remE : EuclideanSpace ℂ (ι × ι) := toEuc X - projX
    have hproj_mem : projX ∈ KE := Submodule.starProjection_apply_mem KE (toEuc X)
    have hrem_ortho : remE ∈ KEᗮ := Submodule.sub_starProjection_mem_orthogonal (toEuc X)
    let X₀ : Matrix ι ι ℂ := toEuc.symm projX
    let Z₀ : Matrix ι ι ℂ := toEuc.symm remE
    have hX₀_mem : X₀ ∈ K := by
      obtain ⟨A, hAK, hAE⟩ := Submodule.mem_map.mp hproj_mem
      have hEq : X₀ = A := by
        dsimp only [X₀]
        rw [← hAE]
        exact toEuc.symm_apply_apply A
      rwa [hEq]
    have hX_split : X = X₀ + Z₀ := by
      apply toEuc.injective
      simp only [map_add, X₀, Z₀, LinearEquiv.apply_symm_apply, remE, add_sub_cancel]
    have hZ₀_ne : Z₀ ≠ 0 := by
      intro h0
      rw [h0, add_zero] at hX_split
      exact hXnot (hX_split ▸ hX₀_mem)
    have hZ₀_ortho : ∀ A ∈ K, (Aᴴ * Z₀).trace = 0 := by
      intro A hAK
      have h1 : @inner ℂ _ _ (toEuc A) (toEuc Z₀) = 0 := by
        have hmem : toEuc A ∈ KE := Submodule.mem_map_of_mem hAK
        have hsym := (Submodule.mem_orthogonal KE remE).mp hrem_ortho (toEuc A) hmem
        simpa only [Z₀, LinearEquiv.apply_symm_apply] using hsym
      rwa [hinner_eq] at h1
    have hZ₀H_comm : ∀ T ∈ M, T * Z₀ᴴ = Z₀ᴴ * T := by
      intro T hTM
      have hcomm0 : ∀ Y : Matrix ι ι ℂ, (Y * (T * Z₀ᴴ - Z₀ᴴ * T)).trace = 0 := by
        intro Y
        have hD : Y * T - T * Y ∈ K := Submodule.subset_span ⟨T, hTM, Y, rfl⟩
        have hor := congrArg star (hZ₀_ortho (Y * T - T * Y) hD)
        rw [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm] at hor
        calc
          (Y * (T * Z₀ᴴ - Z₀ᴴ * T)).trace
              = (Y * T * Z₀ᴴ).trace - (Y * Z₀ᴴ * T).trace := by
                rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = (Y * T * Z₀ᴴ).trace - (T * Y * Z₀ᴴ).trace := by
                congr 1
                rw [Matrix.trace_mul_cycle Y Z₀ᴴ T]
          _ = ((Y * T - T * Y) * Z₀ᴴ).trace := by
                rw [Matrix.sub_mul, Matrix.trace_sub]
          _ = 0 := hor
      have hself := hcomm0 (T * Z₀ᴴ - Z₀ᴴ * T)ᴴ
      exact sub_eq_zero.mp ((hs_trace_self_eq_zero_iff (T * Z₀ᴴ - Z₀ᴴ * T)).mp hself)
    have htr_zero : (X * Z₀ᴴ).trace = 0 := hcomm_ann Z₀ᴴ hZ₀H_comm
    have hX₀Z : (X₀ * Z₀ᴴ).trace = 0 := by
      have hor := congrArg star (hZ₀_ortho X₀ hX₀_mem)
      rw [star_zero, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm] at hor
      exact hor
    rw [hX_split, Matrix.add_mul, Matrix.trace_add, hX₀Z, zero_add,
      matrix_mul_conjTranspose_trace_eq] at htr_zero
    exact hZ₀_ne ((hs_trace_self_eq_zero_iff Z₀).mp htr_zero)

end WithDecidableEq

end MatrixStarSubalgebraTrace

section CommutativeGNSGelfand

open WeakDual

private lemma state_conj_symm {A : Type*} [CommRing A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (h : A →ₗ[ℂ] ℂ) (h_pos : ∀ a : A, 0 ≤ (h (star a * a)).re ∧ (h (star a * a)).im = 0)
    (x y : A) :
    star (h (star y * x)) = h (star x * y) := by
  have h1 : (h (star (x + y) * (x + y))).im = 0 := (h_pos (x + y)).2
  have h2 : (h (star (x + Complex.I • y) * (x + Complex.I • y))).im = 0 :=
    (h_pos (x + Complex.I • y)).2
  have hxx : (h (star x * x)).im = 0 := (h_pos x).2
  have hyy : (h (star y * y)).im = 0 := (h_pos y).2
  have hexp1 : h (star (x + y) * (x + y)) =
      h (star x * x) + h (star x * y) + h (star y * x) + h (star y * y) := by
    rw [star_add, add_mul, mul_add, mul_add, map_add, map_add, map_add]
    ring
  have hexp2 : h (star (x + Complex.I • y) * (x + Complex.I • y)) =
      h (star x * x) + Complex.I * h (star x * y) - Complex.I * h (star y * x) +
        h (star y * y) := by
    have hI : star Complex.I = -Complex.I := by simp
    have hmul : star (x + Complex.I • y) * (x + Complex.I • y) =
        star x * x + Complex.I • (star x * y) - Complex.I • (star y * x) + star y * y := by
      rw [star_add, star_smul, hI, add_mul, mul_add, mul_add]
      have hterm1 : -(Complex.I • star y) * x = -(Complex.I • (star y * x)) := by
        rw [neg_mul, smul_mul_assoc]
      have hterm2 : -(Complex.I • star y) * (Complex.I • y) = star y * y := by
        rw [neg_mul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_smul, neg_neg,
          one_smul]
      rw [neg_smul, mul_smul_comm, hterm1, hterm2]
      abel
    rw [hmul, map_add, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hexp1] at h1
  rw [hexp2] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add, hxx, hyy, add_zero] at h1 h2
  apply Complex.ext
  · simp only [Complex.star_def, Complex.conj_re]
    linarith
  · simp only [Complex.star_def, Complex.conj_im]
    linarith

/-- If a commutative unital `ℂ`-`⋆`-algebra `A` admits a faithful positive linear functional
`h : A →ₗ[ℂ] ℂ` with bounded left-multiplication operators, then unital `⋆`-characters
`A →⋆ₐ[ℂ] ℂ` separate points of `A`. -/
theorem eq_zero_of_forall_starAlgHom_eq_zero_of_faithful_state
    {A : Type*} [CommRing A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    (h : A →ₗ[ℂ] ℂ)
    (h_pos : ∀ a : A, 0 ≤ (h (star a * a)).re ∧ (h (star a * a)).im = 0)
    (h_faithful : ∀ a : A, h (star a * a) = 0 → a = 0)
    (h_bdd : ∀ a : A, ∃ C : ℝ, 0 ≤ C ∧
      ∀ b : A, (h (star (a * b) * (a * b))).re ≤ C * (h (star b * b)).re)
    (a : A) (hchar : ∀ χ : A →⋆ₐ[ℂ] ℂ, χ a = 0) :
    a = 0 := by
  let core : InnerProductSpace.Core ℂ A :=
    { inner := fun x y ↦ h (star x * y)
      conj_inner_symm := fun x y ↦ state_conj_symm h h_pos x y
      re_inner_nonneg := fun x ↦ (h_pos x).1
      definite := fun x hx ↦ h_faithful x hx
      add_left := fun x y z ↦ by rw [star_add, add_mul, map_add]
      smul_left := fun x y c ↦ by
        rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul, Complex.star_def] }
  let _ : NormedAddCommGroup A := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ A := InnerProductSpace.ofCore core.toCore
  have hnorm_sq : ∀ x : A, ‖x‖ ^ 2 = (h (star x * x)).re := fun x ↦ by
    have hre : RCLike.re (@inner ℂ A _ x x) = ‖x‖ ^ 2 := inner_self_eq_norm_sq x
    exact hre.symm
  let H := UniformSpace.Completion A
  let mulPre : A → (A →L[ℂ] A) := fun x ↦
    let C := Classical.choose (h_bdd x)
    have hC := Classical.choose_spec (h_bdd x)
    LinearMap.mkContinuous
      { toFun := fun y ↦ x * y
        map_add' := fun y₁ y₂ ↦ mul_add x y₁ y₂
        map_smul' := fun c y ↦ by simp }
      (Real.sqrt C)
      (fun y ↦ by
        change ‖x * y‖ ≤ Real.sqrt C * ‖y‖
        have hsq : ‖x * y‖ ^ 2 ≤ (Real.sqrt C * ‖y‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hC.1, hnorm_sq (x * y), hnorm_sq y]
          exact hC.2 y
        have h1 : 0 ≤ ‖x * y‖ := norm_nonneg _
        have h2 : 0 ≤ Real.sqrt C * ‖y‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        nlinarith)
  let πFun : A → (H →L[ℂ] H) := fun x ↦ (mulPre x).completion
  have hπ_coe : ∀ x y : A, πFun x (y : H) = ((x * y : A) : H) := fun x y ↦
    ContinuousLinearMap.completion_apply_coe (mulPre x) y
  have hπ_ext : ∀ {T₁ T₂ : H →L[ℂ] H}, (∀ y : A, T₁ (y : H) = T₂ (y : H)) → T₁ = T₂ := by
    intro T₁ T₂ hEq
    ext u
    refine UniformSpace.Completion.induction_on u ?_ hEq
    exact isClosed_eq T₁.continuous T₂.continuous
  let π : A →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := πFun
      map_one' := hπ_ext fun y ↦ by simp [hπ_coe]
      map_mul' := fun x₁ x₂ ↦ hπ_ext fun y ↦ by
        change πFun (x₁ * x₂) (y : H) = πFun x₁ (πFun x₂ (y : H))
        simp only [hπ_coe, mul_assoc]
      map_zero' := hπ_ext fun y ↦ by
        change πFun 0 (y : H) = 0
        rw [hπ_coe, zero_mul]
        rfl
      map_add' := fun x₁ x₂ ↦ hπ_ext fun y ↦ by
        change πFun (x₁ + x₂) (y : H) = πFun x₁ (y : H) + πFun x₂ (y : H)
        simp only [hπ_coe, add_mul, UniformSpace.Completion.coe_add]
      commutes' := fun c ↦ hπ_ext fun y ↦ by
        change πFun (algebraMap ℂ A c) (y : H) = c • (y : H)
        simp only [Algebra.algebraMap_eq_smul_one, hπ_coe, smul_mul_assoc, one_mul,
          UniformSpace.Completion.coe_smul]
      map_star' := fun x ↦ by
        rw [ContinuousLinearMap.star_eq_adjoint]
        refine (ContinuousLinearMap.eq_adjoint_iff (πFun (star x)) (πFun x)).mpr ?_
        intro u v
        refine UniformSpace.Completion.induction_on₂ u v ?_ ?_
        · exact isClosed_eq
            (UniformSpace.Completion.continuous_inner.comp
              (((πFun (star x)).continuous.comp continuous_fst).prodMk continuous_snd))
            (UniformSpace.Completion.continuous_inner.comp
              (continuous_fst.prodMk ((πFun x).continuous.comp continuous_snd)))
        · intro y z
          rw [hπ_coe, hπ_coe, UniformSpace.Completion.inner_coe,
            UniformSpace.Completion.inner_coe]
          change h (star (star x * y) * z) = h (star y * (x * z))
          rw [star_mul, star_star, mul_assoc] }
  have hπ_inj : Function.Injective π := by
    intro x₁ x₂ hEq
    have h1 : (π x₁) ((1 : A) : H) = (π x₂) ((1 : A) : H) := congrArg (fun T ↦ T ((1 : A) : H)) hEq
    change πFun x₁ ((1 : A) : H) = πFun x₂ ((1 : A) : H) at h1
    rw [hπ_coe, hπ_coe, mul_one, mul_one] at h1
    exact UniformSpace.Completion.coe_injective A h1
  let B : StarSubalgebra ℂ (H →L[ℂ] H) := π.range.topologicalClosure
  have hB_closed : IsClosed (B : Set (H →L[ℂ] H)) := StarSubalgebra.isClosed_topologicalClosure _
  have hB_comm : IsMulCommutative B := by
    constructor
    constructor
    intro ⟨u, hu⟩ ⟨v, hv⟩
    apply Subtype.ext
    change u * v = v * u
    have hrange_comm : ∀ x ∈ (π.range : Set (H →L[ℂ] H)),
        ∀ y ∈ (π.range : Set (H →L[ℂ] H)), x * y = y * x := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm]
    have hstep1 : ∀ y ∈ (π.range : Set (H →L[ℂ] H)), u * y = y * u := by
      intro y hy
      have hcl : IsClosed {z : H →L[ℂ] H | z * y = y * z} :=
        isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
      exact closure_minimal (fun x hx ↦ hrange_comm x hx y hy) hcl hu
    have hcl2 : IsClosed {z : H →L[ℂ] H | u * z = z * u} :=
      isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    exact closure_minimal (fun y hy ↦ hstep1 y hy) hcl2 hv
  have _ : IsClosed (B : Set (H →L[ℂ] H)) := hB_closed
  have _ : IsMulCommutative B := hB_comm
  open scoped IsMulCommutative in
  have hπ0 : (⟨π a, StarSubalgebra.le_topologicalClosure _ ⟨a, rfl⟩⟩ : B) = 0 := by
    apply (gelfandTransform_isometry B).injective
    ext φ
    let χ : A →⋆ₐ[ℂ] ℂ :=
      { toFun := fun x ↦ φ ⟨π x, StarSubalgebra.le_topologicalClosure _ ⟨x, rfl⟩⟩
        map_one' := by
          have h1 : (⟨π 1, StarSubalgebra.le_topologicalClosure _ ⟨1, rfl⟩⟩ : B) = 1 :=
            Subtype.ext (map_one π)
          rw [h1, map_one]
        map_mul' := fun x y ↦ by
          have hm : (⟨π (x * y), StarSubalgebra.le_topologicalClosure _ ⟨x * y, rfl⟩⟩ : B) =
              ⟨π x, StarSubalgebra.le_topologicalClosure _ ⟨x, rfl⟩⟩ *
                ⟨π y, StarSubalgebra.le_topologicalClosure _ ⟨y, rfl⟩⟩ :=
            Subtype.ext (map_mul π x y)
          rw [hm, map_mul]
        map_zero' := by
          have h0 : (⟨π 0, StarSubalgebra.le_topologicalClosure _ ⟨0, rfl⟩⟩ : B) = 0 :=
            Subtype.ext (map_zero π)
          rw [h0, map_zero]
        map_add' := fun x y ↦ by
          have ha : (⟨π (x + y), StarSubalgebra.le_topologicalClosure _ ⟨x + y, rfl⟩⟩ : B) =
              ⟨π x, StarSubalgebra.le_topologicalClosure _ ⟨x, rfl⟩⟩ +
                ⟨π y, StarSubalgebra.le_topologicalClosure _ ⟨y, rfl⟩⟩ :=
            Subtype.ext (map_add π x y)
          rw [ha, map_add]
        commutes' := fun c ↦ by
          have hc : (⟨π (algebraMap ℂ A c),
                StarSubalgebra.le_topologicalClosure _ ⟨algebraMap ℂ A c, rfl⟩⟩ : B) =
              algebraMap ℂ B c :=
            Subtype.ext (π.commutes c)
          rw [hc, AlgHomClass.commutes]
        map_star' := fun x ↦ by
          have hs : (⟨π (star x), StarSubalgebra.le_topologicalClosure _ ⟨star x, rfl⟩⟩ : B) =
              star ⟨π x, StarSubalgebra.le_topologicalClosure _ ⟨x, rfl⟩⟩ :=
            Subtype.ext (map_star π x)
          rw [hs, map_star] }
    change χ a = (gelfandTransform ℂ B 0) φ
    rw [map_zero, ContinuousMap.zero_apply, hchar χ]
  have hπa : π a = π 0 := by
    rw [map_zero]
    exact congrArg Subtype.val hπ0
  exact hπ_inj hπa

end CommutativeGNSGelfand

end PaperLib.RepresentationTheory.Compact
