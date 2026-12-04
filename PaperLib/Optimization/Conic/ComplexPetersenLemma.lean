/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.InnerProductSpace.PiL2
import PaperLib.Optimization.Conic.ComplexSLemma

/-!
# Complex Structured Rank-One Matrix Perturbation LMI Lemma (Complex Petersen Lemma)

For index types `n` and `m`, a complex Hermitian matrix `A : Matrix n n ℂ`, a coupling matrix
`B : Matrix m n ℂ`, a column vector `c : n → ℂ`, and a perturbation radius `ϖ : ℝ` (`0 ≤ ϖ`), this
module establishes the exact linear matrix inequality (LMI) characterization for robust positive
semidefiniteness of the structured rank-one Hermitian perturbation
`F(x) = A - Bᴴ x cᴴ - c xᴴ B` across the Euclidean ball `‖x‖₂ ≤ ϖ`. All results are proved under
standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.rankOnePerturb`: structured Hermitian rank-one perturbation
  `A - Bᴴ x cᴴ - c xᴴ B`.
- `PaperLib.Matrix.petersenLMI`: `(n ⊕ m) × (n ⊕ m)` Hermitian Petersen LMI block matrix.

## Main results

- `PaperLib.Matrix.rankOnePerturb_apply`, `PaperLib.Matrix.rankOnePerturb_zero_vec`,
  `PaperLib.Matrix.IsHermitian.rankOnePerturb`,
  `PaperLib.Matrix.star_dotProduct_rankOnePerturb_mulVec`: entrywise formula, zero specialization,
  Hermitian preservation, and quadratic-form expansion of `rankOnePerturb`.
- `PaperLib.Matrix.petersenLMI_inl_inl`, `PaperLib.Matrix.petersenLMI_inl_inr`,
  `PaperLib.Matrix.petersenLMI_inr_inl`, `PaperLib.Matrix.petersenLMI_inr_inr`,
  `PaperLib.Matrix.petersenLMI_zero_varpi`, `PaperLib.Matrix.IsHermitian.petersenLMI`:
  block-entry formulas, zero-radius specialization, and Hermitian preservation of `petersenLMI`.
- `PaperLib.Matrix.forall_norm_le_rankOnePerturb_posSemidef_iff_cauchySchwarz`: Cauchy–Schwarz
  characterization of uniform positive semidefiniteness on `‖x‖₂ ≤ ϖ`.
- `PaperLib.Matrix.forall_norm_le_rankOnePerturb_posSemidef_iff_exists_petersenLMI`: Complex
  Petersen Lemma reducing uniform positive semidefiniteness on `‖x‖₂ ≤ ϖ` to existence of a
  nonnegative multiplier `lam ≥ 0` certifying `(petersenLMI A B c ϖ lam).PosSemidef`, proved via
  the complex inhomogeneous Yakubovich $\mathcal{S}$-lemma (`Matrix.complex_sLemma_inhomog_iff`).

## References

- Andrea Bisoffi, Claudio De Persis, and Pietro Tesi, *Data-driven control via Petersen's lemma*,
  Automatica 145 (2022), 110537, `doi:10.1016/j.automatica.2022.110537`.
- Laurent El Ghaoui, François Oustry, and Hervé Lebret, *Robust Solutions to Uncertain Semidefinite
  Programs*, SIAM J. Optim. 9 (1998), no. 1, 33–52, `doi:10.1137/s1052623496305717`.
- Imre Pólik and Tamás Terlaky, *A Survey of the S-Lemma*, SIAM Rev. 49 (2007), no. 3, 371–418,
  `doi:10.1137/s003614450444614x`.
- Stephen Boyd, Laurent El Ghaoui, Eric Feron, and Venkataramanan Balakrishnan, *Linear Matrix
  Inequalities in System and Control Theory*, SIAM Studies in Applied Mathematics, vol. 15, SIAM,
  Philadelphia, PA, 1994, `doi:10.1137/1.9781611970777`.
- Aharon Ben-Tal, Laurent El Ghaoui, and Arkadi Nemirovski, *Robust Optimization*, Princeton Series
  in Applied Mathematics, Princeton University Press, Princeton, NJ, 2009,
  `doi:10.1515/9781400831050`.

## Tags

Petersen lemma, linear matrix inequality, robust semidefinite programming, S-lemma, Hermitian matrix
-/

public section

open scoped ComplexOrder Matrix MatrixOrder InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

section PerturbDefs

variable {n m : Type*}

/-- Structured Hermitian rank-one perturbation
`F(x) = A - Bᴴ x cᴴ - c xᴴ B` of `A : Matrix n n ℂ` parameterized by `B : Matrix m n ℂ`,
`x : m → ℂ`, and `c : n → ℂ`. -/
@[expose]
def rankOnePerturb [Fintype m] (A : Matrix n n ℂ) (B : Matrix m n ℂ) (x : m → ℂ) (c : n → ℂ) :
    Matrix n n ℂ :=
  A - Bᴴ * replicateCol Unit x * (replicateCol Unit c)ᴴ -
    replicateCol Unit c * (replicateCol Unit x)ᴴ * B

/-- Entrywise formula for `PaperLib.Matrix.rankOnePerturb`. -/
@[simp]
lemma rankOnePerturb_apply [Fintype m] (A : Matrix n n ℂ) (B : Matrix m n ℂ) (x : m → ℂ)
    (c : n → ℂ) (i j : n) :
    rankOnePerturb A B x c i j =
      A i j - (∑ k : m, star (B k i) * x k) * star (c j) -
        c i * ∑ k : m, star (x k) * B k j := by
  simp only [rankOnePerturb, _root_.Matrix.sub_apply, _root_.Matrix.mul_apply,
    conjTranspose_apply, replicateCol_apply, Fintype.univ_punit, Finset.sum_singleton,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- Evaluating `PaperLib.Matrix.rankOnePerturb` at `x = 0` recovers `A`. -/
@[simp]
lemma rankOnePerturb_zero_vec [Fintype m] (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ) :
    rankOnePerturb A B 0 c = A := by
  ext i j
  simp

/-- `PaperLib.Matrix.rankOnePerturb A B x c` is Hermitian whenever `A` is Hermitian. -/
theorem IsHermitian.rankOnePerturb [Fintype m] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (B : Matrix m n ℂ) (x : m → ℂ) (c : n → ℂ) :
    (rankOnePerturb A B x c).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, rankOnePerturb_apply, star_sub, star_mul, star_sum,
    star_star, hA.apply i j]
  ring

/-- Quadratic-form expansion of `PaperLib.Matrix.rankOnePerturb A B x c` at any `d : n → ℂ`. -/
theorem star_dotProduct_rankOnePerturb_mulVec [Fintype n] [Fintype m] (A : Matrix n n ℂ)
    (B : Matrix m n ℂ) (x : m → ℂ) (c : n → ℂ) (d : n → ℂ) :
    star d ⬝ᵥ rankOnePerturb A B x c *ᵥ d =
      (star d ⬝ᵥ A *ᵥ d) -
        ((star (B *ᵥ d) ⬝ᵥ x) * (star c ⬝ᵥ d) +
          star ((star (B *ᵥ d) ⬝ᵥ x) * (star c ⬝ᵥ d))) := by
  have h1 :
      (∑ i : n, ∑ j : n, star (d i) * ((∑ k : m, star (B k i) * x k) * star (c j) * d j)) =
        (∑ k : m, star (∑ i : n, B k i * d i) * x k) * (∑ j : n, star (c j) * d j) := by
    simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 :
      (∑ i : n, ∑ j : n, star (d i) * ((c i * ∑ k : m, star (x k) * B k j) * d j)) =
        star ((∑ k : m, star (∑ i : n, B k i * d i) * x k) * (∑ j : n, star (c j) * d j)) := by
    simp only [star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsplit :
      star d ⬝ᵥ rankOnePerturb A B x c *ᵥ d =
        (star d ⬝ᵥ A *ᵥ d) -
          (∑ i : n, ∑ j : n, star (d i) * ((∑ k : m, star (B k i) * x k) * star (c j) * d j)) -
          (∑ i : n, ∑ j : n, star (d i) * ((c i * ∑ k : m, star (x k) * B k j) * d j)) := by
    simp only [dotProduct, mulVec, rankOnePerturb_apply, sub_mul, Finset.sum_sub_distrib,
      mul_sub, Finset.mul_sum, Pi.star_apply]
  rw [hsplit, h1, h2]
  simp only [dotProduct, mulVec, Pi.star_apply]
  ring

/-- The `(n ⊕ m) × (n ⊕ m)` Hermitian LMI block matrix associated with Complex Petersen's Lemma:
`fromBlocks (A - lam • (c * cᴴ)) (-ϖ • Bᴴ) (-ϖ • B) (lam • 1)`. -/
@[expose]
def petersenLMI [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ) (ϖ lam : ℝ) :
    Matrix (n ⊕ m) (n ⊕ m) ℂ :=
  fromBlocks
    (A - (lam : ℂ) • (replicateCol Unit c * (replicateCol Unit c)ᴴ))
    (-(ϖ : ℂ) • Bᴴ)
    (-(ϖ : ℂ) • B)
    ((lam : ℂ) • (1 : Matrix m m ℂ))

/-- Top-left block entry of `PaperLib.Matrix.petersenLMI`. -/
@[simp]
lemma petersenLMI_inl_inl [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ)
    (ϖ lam : ℝ) (i j : n) :
    petersenLMI A B c ϖ lam (Sum.inl i) (Sum.inl j) =
      A i j - (lam : ℂ) * (c i * star (c j)) := by
  simp only [petersenLMI, fromBlocks_apply₁₁, _root_.Matrix.sub_apply, _root_.Matrix.smul_apply,
    _root_.Matrix.mul_apply, conjTranspose_apply, replicateCol_apply, Fintype.univ_punit,
    Finset.sum_singleton, smul_eq_mul]

/-- Top-right block entry of `PaperLib.Matrix.petersenLMI`. -/
@[simp]
lemma petersenLMI_inl_inr [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ)
    (ϖ lam : ℝ) (i : n) (j : m) :
    petersenLMI A B c ϖ lam (Sum.inl i) (Sum.inr j) = -(ϖ : ℂ) * star (B j i) := by
  simp only [petersenLMI, fromBlocks_apply₁₂, _root_.Matrix.smul_apply, conjTranspose_apply,
    smul_eq_mul]

/-- Bottom-left block entry of `PaperLib.Matrix.petersenLMI`. -/
@[simp]
lemma petersenLMI_inr_inl [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ)
    (ϖ lam : ℝ) (i : m) (j : n) :
    petersenLMI A B c ϖ lam (Sum.inr i) (Sum.inl j) = -(ϖ : ℂ) * B i j := by
  simp only [petersenLMI, fromBlocks_apply₂₁, _root_.Matrix.smul_apply, smul_eq_mul]

/-- Bottom-right block entry of `PaperLib.Matrix.petersenLMI`. -/
@[simp]
lemma petersenLMI_inr_inr [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ)
    (ϖ lam : ℝ) (i j : m) :
    petersenLMI A B c ϖ lam (Sum.inr i) (Sum.inr j) = if i = j then (lam : ℂ) else 0 := by
  simp only [petersenLMI, fromBlocks_apply₂₂, _root_.Matrix.smul_apply, _root_.Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- At perturbation radius `ϖ = 0`, `PaperLib.Matrix.petersenLMI` is block-diagonal. -/
lemma petersenLMI_zero_varpi [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ)
    (lam : ℝ) :
    petersenLMI A B c 0 lam =
      fromBlocks
        (A - (lam : ℂ) • (replicateCol Unit c * (replicateCol Unit c)ᴴ))
        0
        0
        ((lam : ℂ) • (1 : Matrix m m ℂ)) := by
  simp [petersenLMI]

/-- `PaperLib.Matrix.petersenLMI A B c ϖ lam` is Hermitian whenever `A` is Hermitian. -/
theorem IsHermitian.petersenLMI [DecidableEq m] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (B : Matrix m n ℂ) (c : n → ℂ) (ϖ lam : ℝ) :
    (petersenLMI A B c ϖ lam).IsHermitian := by
  refine IsHermitian.fromBlocks ?_ ?_ ?_
  · refine hA.sub ?_
    ext i j
    simp only [conjTranspose_apply, _root_.Matrix.smul_apply, _root_.Matrix.mul_apply,
      replicateCol_apply, Fintype.univ_punit, Finset.sum_singleton, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  · ext i j
    simp [conjTranspose_apply, Complex.real_smul]
  · ext i j
    by_cases hij : i = j
    · subst hij
      simp [conjTranspose_apply]
    · simp [conjTranspose_apply, hij, Ne.symm hij]

end PerturbDefs

/-! ### Cauchy–Schwarz Characterization and Complex Petersen Lemma -/

section MainTheorem

private noncomputable def toL2 {ι : Type*} (v : ι → ℂ) : EuclideanSpace ℂ ι :=
  (WithLp.equiv 2 (ι → ℂ)).symm v

private lemma norm_toL2_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖toL2 v‖ ^ 2 = ∑ i : ι, Complex.normSq (v i) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]
  rfl

private lemma inner_toL2_eq_dotProduct {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ⟪toL2 u, toL2 v⟫_ℂ = star u ⬝ᵥ v := by
  rw [PiLp.inner_apply]
  simp only [dotProduct, RCLike.inner_apply, mul_comm]
  rfl

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq]

private lemma isHermitian_im_star_dotProduct_mulVec {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (d : ι → ℂ) :
    (star d ⬝ᵥ M *ᵥ d).im = 0 := by
  have hconj : star (star d ⬝ᵥ M *ᵥ d) = star d ⬝ᵥ M *ᵥ d := by
    simp only [dotProduct, mulVec, star_sum, star_mul, star_star, Pi.star_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (M j i) = M i j := by
      simpa [conjTranspose_apply] using congr_fun (congr_fun hM i) j
    rw [hij]
    ring
  have him := congr_arg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma max_re_inner_ball {ι : Type*} [Fintype ι] (u : ι → ℂ) (α : ℂ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (r : ℝ) :
    (∀ x : ι → ℂ, ‖toL2 x‖ ≤ ϖ → 2 * ((star u ⬝ᵥ x) * α).re ≤ r) ↔
      2 * ϖ * ‖α‖ * ‖toL2 u‖ ≤ r := by
  constructor
  · intro h
    by_cases hu : ‖toL2 u‖ = 0
    · rw [hu, mul_zero]
      have h0 := h 0 (by simp [toL2, hϖ])
      simpa using h0
    · by_cases hα : ‖α‖ = 0
      · rw [hα, mul_zero, zero_mul]
        have h0 := h 0 (by simp [toL2, hϖ])
        simpa using h0
      · let s : ℂ := ((ϖ / ‖toL2 u‖ : ℝ) : ℂ) * (star α / (‖α‖ : ℂ))
        let x : ι → ℂ := fun i ↦ s * u i
        have hx_vec : toL2 x = s • toL2 u := rfl
        have hs_norm : ‖s‖ = ϖ / ‖toL2 u‖ := by
          simp only [s, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg hϖ (norm_nonneg _)),
            norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
          field_simp [hα]
        have hx_norm : ‖toL2 x‖ ≤ ϖ := by
          rw [hx_vec, norm_smul, hs_norm, div_mul_cancel₀ _ hu]
        have hx_val := h x hx_norm
        have hinner : (star u ⬝ᵥ x) * α = ((ϖ * ‖toL2 u‖ * ‖α‖ : ℝ) : ℂ) := by
          rw [← inner_toL2_eq_dotProduct, hx_vec, inner_smul_right, inner_self_eq_norm_sq_to_K]
          simp only [s, Complex.coe_algebraMap]
          calc
            (((ϖ / ‖toL2 u‖ : ℝ) : ℂ) * (star α / (‖α‖ : ℂ))) * ((‖toL2 u‖ : ℂ) ^ 2) * α
              = ((ϖ / ‖toL2 u‖ : ℝ) : ℂ) * ((‖toL2 u‖ : ℂ) ^ 2) * (star α * α) / (‖α‖ : ℂ) := by
                ring
            _ = ((ϖ / ‖toL2 u‖ : ℝ) : ℂ) * ((‖toL2 u‖ : ℂ) ^ 2) * ((‖α‖ ^ 2 : ℝ) : ℂ) /
                  (‖α‖ : ℂ) := by rw [star_mul_self_eq_norm_sq]
            _ = ((ϖ * ‖toL2 u‖ * ‖α‖ : ℝ) : ℂ) := by
                push_cast
                field_simp [hu, hα]
        rw [hinner, Complex.ofReal_re] at hx_val
        linarith
  · intro h x hx
    have hre : ((star u ⬝ᵥ x) * α).re ≤ ‖(star u ⬝ᵥ x) * α‖ := Complex.re_le_norm _
    have hcs : ‖star u ⬝ᵥ x‖ ≤ ‖toL2 u‖ * ‖toL2 x‖ := by
      rw [← inner_toL2_eq_dotProduct]
      exact norm_inner_le_norm _ _
    have hbound : 2 * ((star u ⬝ᵥ x) * α).re ≤ 2 * ϖ * ‖α‖ * ‖toL2 u‖ := by
      calc
        2 * ((star u ⬝ᵥ x) * α).re ≤ 2 * ‖(star u ⬝ᵥ x) * α‖ := by linarith
        _ = 2 * (‖star u ⬝ᵥ x‖ * ‖α‖) := by rw [norm_mul]
        _ ≤ 2 * ((‖toL2 u‖ * ‖toL2 x‖) * ‖α‖) := by gcongr
        _ ≤ 2 * ((‖toL2 u‖ * ϖ) * ‖α‖) := by gcongr
        _ = 2 * ϖ * ‖α‖ * ‖toL2 u‖ := by ring
    exact hbound.trans h

/-- **Cauchy–Schwarz characterization of robust rank-one perturbation semidefiniteness**:
for Hermitian `A : Matrix n n ℂ` and `0 ≤ ϖ`, `rankOnePerturb A B x c` is positive semidefinite for
all `x : m → ℂ` with `‖x‖₂ ≤ ϖ` if and only if
`2 * ϖ * ‖star c ⬝ᵥ d‖ * ‖B *ᵥ d‖₂ ≤ (star d ⬝ᵥ A *ᵥ d).re` for every `d : n → ℂ`. -/
theorem forall_norm_le_rankOnePerturb_posSemidef_iff_cauchySchwarz
    {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (B : Matrix m n ℂ) (c : n → ℂ)
    {ϖ : ℝ} (hϖ : 0 ≤ ϖ) :
    (∀ x : m → ℂ, ‖(WithLp.equiv 2 (m → ℂ)).symm x‖ ≤ ϖ →
      (rankOnePerturb A B x c).PosSemidef) ↔
      ∀ d : n → ℂ,
        2 * ϖ * ‖star c ⬝ᵥ d‖ * ‖(WithLp.equiv 2 (m → ℂ)).symm (B *ᵥ d)‖ ≤
          (star d ⬝ᵥ A *ᵥ d).re := by
  have hpsd_iff :
      (∀ x : m → ℂ, ‖toL2 x‖ ≤ ϖ → (rankOnePerturb A B x c).PosSemidef) ↔
        ∀ d : n → ℂ, ∀ x : m → ℂ, ‖toL2 x‖ ≤ ϖ →
          2 * ((star (B *ᵥ d) ⬝ᵥ x) * (star c ⬝ᵥ d)).re ≤ (star d ⬝ᵥ A *ᵥ d).re := by
    constructor
    · intro h d x hx
      have hpos := (RCLike.nonneg_iff.mp ((posSemidef_iff_dotProduct_mulVec.mp (h x hx)).2 d)).1
      rw [star_dotProduct_rankOnePerturb_mulVec, RCLike.re_eq_complex_re, Complex.sub_re,
        Complex.add_re, Complex.star_def, Complex.conj_re] at hpos
      linarith
    · intro h x hx
      refine posSemidef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.rankOnePerturb hA B x c, fun d ↦ ?_⟩
      rw [star_dotProduct_rankOnePerturb_mulVec, RCLike.nonneg_iff]
      refine ⟨?_, ?_⟩
      · rw [RCLike.re_eq_complex_re, Complex.sub_re, Complex.add_re, Complex.star_def,
          Complex.conj_re]
        have hbound := h d x hx
        linarith
      · rw [RCLike.im_eq_complex_im, Complex.sub_im, Complex.add_im, Complex.star_def,
          Complex.conj_im, isHermitian_im_star_dotProduct_mulVec hA d]
        ring
  change (∀ x : m → ℂ, ‖toL2 x‖ ≤ ϖ → (rankOnePerturb A B x c).PosSemidef) ↔
    ∀ d : n → ℂ, 2 * ϖ * ‖star c ⬝ᵥ d‖ * ‖toL2 (B *ᵥ d)‖ ≤ (star d ⬝ᵥ A *ᵥ d).re
  rw [hpsd_iff]
  refine forall_congr' fun d ↦ ?_
  exact max_re_inner_ball (B *ᵥ d) (star c ⬝ᵥ d) hϖ (star d ⬝ᵥ A *ᵥ d).re

private lemma cauchySchwarz_iff_forall_disk {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ)
    {ϖ : ℝ} (hϖ : 0 ≤ ϖ) (d : n → ℂ) :
    2 * ϖ * ‖star c ⬝ᵥ d‖ * ‖toL2 (B *ᵥ d)‖ ≤ (star d ⬝ᵥ A *ᵥ d).re ↔
      ∀ ξ : ℂ, Complex.normSq ξ ≤ ∑ i : m, Complex.normSq ((B *ᵥ d) i) →
        2 * ϖ * (star ξ * (star c ⬝ᵥ d)).re ≤ (star d ⬝ᵥ A *ᵥ d).re := by
  have h1 :
      (∀ ξ : ℂ, Complex.normSq ξ ≤ ∑ i : m, Complex.normSq ((B *ᵥ d) i) →
        2 * ϖ * (star ξ * (star c ⬝ᵥ d)).re ≤ (star d ⬝ᵥ A *ᵥ d).re) ↔
      (∀ ξ : ℂ, ‖ξ‖ ≤ ‖toL2 (B *ᵥ d)‖ →
        2 * ϖ * (star ξ * (star c ⬝ᵥ d)).re ≤ (star d ⬝ᵥ A *ᵥ d).re) := by
    refine forall_congr' fun ξ ↦ imp_congr_left ?_
    rw [← norm_toL2_sq, Complex.normSq_eq_norm_sq, sq_le_sq,
      abs_of_nonneg (norm_nonneg ξ), abs_of_nonneg (norm_nonneg _)]
  rw [h1]
  constructor
  · intro h ξ hξ
    have hre : (star ξ * (star c ⬝ᵥ d)).re ≤ ‖star ξ * (star c ⬝ᵥ d)‖ := Complex.re_le_norm _
    have hnorm : ‖star ξ * (star c ⬝ᵥ d)‖ = ‖ξ‖ * ‖star c ⬝ᵥ d‖ := by
      rw [norm_mul, norm_star]
    have hbound :
        2 * ϖ * (star ξ * (star c ⬝ᵥ d)).re ≤ 2 * ϖ * ‖star c ⬝ᵥ d‖ * ‖toL2 (B *ᵥ d)‖ := by
      calc
        2 * ϖ * (star ξ * (star c ⬝ᵥ d)).re ≤ 2 * ϖ * ‖star ξ * (star c ⬝ᵥ d)‖ := by gcongr
        _ = 2 * ϖ * (‖ξ‖ * ‖star c ⬝ᵥ d‖) := by rw [hnorm]
        _ ≤ 2 * ϖ * (‖toL2 (B *ᵥ d)‖ * ‖star c ⬝ᵥ d‖) := by gcongr
        _ = 2 * ϖ * ‖star c ⬝ᵥ d‖ * ‖toL2 (B *ᵥ d)‖ := by ring
    exact hbound.trans h
  · intro h
    by_cases hα : ‖star c ⬝ᵥ d‖ = 0
    · rw [hα, mul_zero, zero_mul]
      have h0 : ‖(0 : ℂ)‖ ≤ ‖toL2 (B *ᵥ d)‖ := by simp
      simpa using h 0 h0
    · let ξ : ℂ := ((‖toL2 (B *ᵥ d)‖ : ℝ) : ℂ) * ((star c ⬝ᵥ d) / (‖star c ⬝ᵥ d‖ : ℂ))
      have hξ_norm : ‖ξ‖ ≤ ‖toL2 (B *ᵥ d)‖ := by
        have heq : ‖ξ‖ = ‖toL2 (B *ᵥ d)‖ := by
          simp only [ξ, norm_mul, norm_div, Complex.norm_real,
            Real.norm_of_nonneg (norm_nonneg _)]
          field_simp [hα]
        exact heq.le
      have hval := h ξ hξ_norm
      have hprod : star ξ * (star c ⬝ᵥ d) =
          ((‖toL2 (B *ᵥ d)‖ * ‖star c ⬝ᵥ d‖ : ℝ) : ℂ) := by
        have hstar : star ξ =
            ((‖toL2 (B *ᵥ d)‖ : ℝ) : ℂ) * (star (star c ⬝ᵥ d) / (‖star c ⬝ᵥ d‖ : ℂ)) := by
          change star (((‖toL2 (B *ᵥ d)‖ : ℝ) : ℂ) * ((star c ⬝ᵥ d) / (‖star c ⬝ᵥ d‖ : ℂ))) = _
          rw [star_mul, star_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
            ← Complex.star_def, mul_comm]
        rw [hstar]
        calc
          ((‖toL2 (B *ᵥ d)‖ : ℝ) : ℂ) * (star (star c ⬝ᵥ d) / (‖star c ⬝ᵥ d‖ : ℂ)) * (star c ⬝ᵥ d)
            = ((‖toL2 (B *ᵥ d)‖ : ℝ) : ℂ) * (star (star c ⬝ᵥ d) * (star c ⬝ᵥ d)) /
                (‖star c ⬝ᵥ d‖ : ℂ) := by ring
          _ = ((‖toL2 (B *ᵥ d)‖ : ℝ) : ℂ) * ((‖star c ⬝ᵥ d‖ ^ 2 : ℝ) : ℂ) /
                (‖star c ⬝ᵥ d‖ : ℂ) := by rw [star_mul_self_eq_norm_sq]
          _ = ((‖toL2 (B *ᵥ d)‖ * ‖star c ⬝ᵥ d‖ : ℝ) : ℂ) := by
                push_cast
                field_simp [hα]
      rw [hprod, Complex.ofReal_re] at hval
      linarith

private lemma petersenLMI_quad_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ)
    (ϖ lam : ℝ) (d : n → ℂ) (y : m → ℂ) :
    (star (Sum.elim d y) ⬝ᵥ petersenLMI A B c ϖ lam *ᵥ Sum.elim d y).re =
      (star d ⬝ᵥ A *ᵥ d).re - lam * Complex.normSq (star c ⬝ᵥ d) -
        2 * ϖ * (star y ⬝ᵥ (B *ᵥ d)).re + lam * ∑ i : m, Complex.normSq (y i) := by
  have ht1 :
      (∑ i : n, star (d i) * ∑ j : n,
        (A i j - (lam : ℂ) * (c i * star (c j))) * d j).re =
        (star d ⬝ᵥ A *ᵥ d).re - lam * Complex.normSq (star c ⬝ᵥ d) := by
    simp only [dotProduct, mulVec, sub_mul, Finset.sum_sub_distrib, mul_sub,
      Complex.sub_re, Pi.star_apply]
    congr 1
    have hprod :
        (∑ i : n, star (d i) * ∑ j : n, (lam : ℂ) * (c i * star (c j)) * d j) =
          (lam : ℂ) * ((star (∑ j : n, star (c j) * d j)) * (∑ j : n, star (c j) * d j)) := by
      simp only [star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hprod, star_mul_self_eq_normSq, Complex.re_ofReal_mul, Complex.ofReal_re]
  have ht2 :
      (∑ i : n, star (d i) * ∑ j : m, (-(ϖ : ℂ) * star (B j i)) * y j).re =
        -ϖ * (star y ⬝ᵥ (B *ᵥ d)).re := by
    have hsum :
        (∑ i : n, star (d i) * ∑ j : m, (-(ϖ : ℂ) * star (B j i)) * y j) =
          -(ϖ : ℂ) * star (star y ⬝ᵥ (B *ᵥ d)) := by
      simp only [dotProduct, mulVec, star_sum, star_mul, star_star, Finset.mul_sum, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.star_def,
      Complex.conj_re]
    ring
  have ht3 :
      (∑ i : m, star (y i) * ∑ j : n, (-(ϖ : ℂ) * B i j) * d j).re =
        -ϖ * (star y ⬝ᵥ (B *ᵥ d)).re := by
    have hsum :
        (∑ i : m, star (y i) * ∑ j : n, (-(ϖ : ℂ) * B i j) * d j) =
          -(ϖ : ℂ) * (star y ⬝ᵥ (B *ᵥ d)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
    ring
  have ht4 :
      (∑ i : m, star (y i) * ∑ j : m, ((lam : ℂ) * (if i = j then (1 : ℂ) else 0)) * y j).re =
        lam * ∑ i : m, Complex.normSq (y i) := by
    have hsum :
        (∑ i : m, star (y i) * ∑ j : m,
          ((lam : ℂ) * (if i = j then (1 : ℂ) else 0)) * y j) =
          (lam : ℂ) * ∑ i : m, (Complex.normSq (y i) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner :
          (∑ j : m, ((lam : ℂ) * (if i = j then (1 : ℂ) else 0)) * y j) =
            (lam : ℂ) * y i := by
        simp [mul_ite, ite_mul]
      rw [hinner, ← mul_assoc, mul_comm (star (y i)) (lam : ℂ), mul_assoc,
        star_mul_self_eq_normSq]
    rw [hsum, Complex.re_ofReal_mul, Complex.re_sum]
    simp [Complex.ofReal_re]
  have hsplit :
      star (Sum.elim d y) ⬝ᵥ petersenLMI A B c ϖ lam *ᵥ Sum.elim d y =
        (∑ i : n, star (d i) * ∑ j : n, (A i j - (lam : ℂ) * (c i * star (c j))) * d j) +
        (∑ i : n, star (d i) * ∑ j : m, (-(ϖ : ℂ) * star (B j i)) * y j) +
        (∑ i : m, star (y i) * ∑ j : n, (-(ϖ : ℂ) * B i j) * d j) +
        (∑ i : m, star (y i) * ∑ j : m,
          ((lam : ℂ) * (if i = j then (1 : ℂ) else 0)) * y j) := by
    simp only [petersenLMI, dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      _root_.Matrix.sub_apply, _root_.Matrix.smul_apply, conjTranspose_apply,
      _root_.Matrix.mul_apply, replicateCol_apply, _root_.Matrix.one_apply, Fintype.univ_punit,
      Finset.sum_singleton, smul_eq_mul, Pi.star_apply, mul_add, Finset.sum_add_distrib]
    ring
  rw [hsplit, Complex.add_re, Complex.add_re, Complex.add_re, ht1, ht2, ht3, ht4]
  ring

private lemma petersenLMI_posSemidef_iff_quad {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (B : Matrix m n ℂ)
    (c : n → ℂ) (ϖ lam : ℝ) :
    (petersenLMI A B c ϖ lam).PosSemidef ↔
      A.IsHermitian ∧
        ∀ (d : n → ℂ) (y : m → ℂ),
          0 ≤ (star d ⬝ᵥ A *ᵥ d).re - lam * Complex.normSq (star c ⬝ᵥ d) -
            2 * ϖ * (star y ⬝ᵥ (B *ᵥ d)).re + lam * ∑ i : m, Complex.normSq (y i) := by
  constructor
  · intro h
    have hHerm : A.IsHermitian := by
      have h11 := h.isHermitian
      ext i j
      have hij := congr_fun (congr_fun h11 (Sum.inl i)) (Sum.inl j)
      simp only [petersenLMI, conjTranspose_apply, fromBlocks_apply₁₁, _root_.Matrix.sub_apply,
        _root_.Matrix.smul_apply, _root_.Matrix.mul_apply, replicateCol_apply, Fintype.univ_punit,
        Finset.sum_singleton, star_sub, smul_eq_mul, star_mul, Complex.star_def,
        Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply] at hij
      change (starRingEnd ℂ) (A j i) = A i j
      linear_combination hij
    refine ⟨hHerm, fun d y ↦ ?_⟩
    have hpos := (posSemidef_iff_dotProduct_mulVec.mp h).2 (Sum.elim d y)
    rw [RCLike.nonneg_iff, RCLike.re_eq_complex_re, petersenLMI_quad_eq] at hpos
    exact hpos.1
  · rintro ⟨hHerm, hquad⟩
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨IsHermitian.petersenLMI hHerm B c ϖ lam, fun z ↦ ?_⟩
    rw [RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · have hz : z = Sum.elim (fun i ↦ z (Sum.inl i)) (fun j ↦ z (Sum.inr j)) := by
        ext x
        cases x <;> rfl
      rw [RCLike.re_eq_complex_re, hz, petersenLMI_quad_eq]
      exact hquad _ _
    · rw [RCLike.im_eq_complex_im]
      exact isHermitian_im_star_dotProduct_mulVec (IsHermitian.petersenLMI hHerm B c ϖ lam) z

private lemma sLemma_ball_quad_eq {n m : Type*} [Fintype n] [Fintype m]
    (B : Matrix m n ℂ) (d : n → ℂ) (ξ : ℂ) :
    complexInhomogQuad (fromBlocks (-Bᴴ * B) 0 0 (1 : Matrix Unit Unit ℂ)) 0 0
      (Sum.elim d (fun _ : Unit ↦ ξ)) =
      Complex.normSq ξ - ∑ i : m, Complex.normSq ((B *ᵥ d) i) := by
  have hBsum :
      (∑ i : n, star (d i) * ∑ j : n, -(∑ k : m, star (B k i) * B k j) * d j).re =
        -∑ k : m, Complex.normSq ((B *ᵥ d) k) := by
    have hpos_id :
        (∑ i : n, star (d i) * ∑ j : n, (∑ k : m, star (B k i) * B k j) * d j) =
          ∑ k : m, star ((B *ᵥ d) k) * (B *ᵥ d) k := by
      have h1 :
          (∑ i : n, star (d i) * ∑ j : n, (∑ k : m, star (B k i) * B k j) * d j) =
            ∑ k : m, ∑ i : n, ∑ j : n, star (d i) * ((star (B k i) * B k j) * d j) := by
        calc
          (∑ i : n, star (d i) * ∑ j : n, (∑ k : m, star (B k i) * B k j) * d j)
            = ∑ i : n, ∑ k : m, ∑ j : n, star (d i) * ((star (B k i) * B k j) * d j) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
                have hinner :
                    (∑ j : n, star (d i) * ((∑ k : m, star (B k i) * B k j) * d j)) =
                      ∑ j : n, ∑ k : m, star (d i) * ((star (B k i) * B k j) * d j) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Finset.sum_mul, Finset.mul_sum]
                rw [hinner, Finset.sum_comm]
          _ = ∑ k : m, ∑ i : n, ∑ j : n, star (d i) * ((star (B k i) * B k j) * d j) :=
                Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mulVec, dotProduct, star_sum, star_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hid :
        (∑ i : n, star (d i) * ∑ j : n, -(∑ k : m, star (B k i) * B k j) * d j) =
          -∑ k : m, star ((B *ᵥ d) k) * (B *ᵥ d) k := by
      simp only [neg_mul, mul_neg, Finset.sum_neg_distrib, hpos_id]
    have hre_sum :
        (∑ k : m, star ((B *ᵥ d) k) * (B *ᵥ d) k).re = ∑ k : m, Complex.normSq ((B *ᵥ d) k) := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul_self_eq_normSq, Complex.ofReal_re]
    rw [hid, Complex.neg_re, hre_sum]
  have hξsum : (star ξ * ξ).re = Complex.normSq ξ := by
    rw [star_mul_self_eq_normSq, Complex.ofReal_re]
  have hsplit :
      complexInhomogQuad (fromBlocks (-Bᴴ * B) 0 0 (1 : Matrix Unit Unit ℂ)) 0 0
        (Sum.elim d (fun _ : Unit ↦ ξ)) =
        (∑ i : n, star (d i) * ∑ j : n, -(∑ k : m, star (B k i) * B k j) * d j).re +
          (star ξ * ξ).re := by
    simp only [complexInhomogQuad_apply, dotProduct, mulVec, Pi.zero_apply, star_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      neg_mul, _root_.Matrix.neg_apply, _root_.Matrix.mul_apply, conjTranspose_apply,
      _root_.Matrix.zero_apply, _root_.Matrix.one_apply, Fintype.univ_punit, Finset.sum_singleton,
      ↓reduceIte, one_mul, Finset.sum_neg_distrib, Pi.star_apply, Complex.add_re,
      Complex.zero_re, mul_zero]
  rw [hsplit, hBsum, hξsum]
  ring

private lemma sLemma_obj_quad_eq {n : Type*} [Fintype n]
    (A : Matrix n n ℂ) (c : n → ℂ) (ϖ : ℝ) (d : n → ℂ) (ξ : ℂ) :
    complexInhomogQuad
      (fromBlocks (-A) ((ϖ : ℂ) • replicateCol Unit c) ((ϖ : ℂ) • (replicateCol Unit c)ᴴ) 0)
      0 0 (Sum.elim d (fun _ : Unit ↦ ξ)) =
      2 * ϖ * (star ξ * (star c ⬝ᵥ d)).re - (star d ⬝ᵥ A *ᵥ d).re := by
  have h0 :
      (∑ i : n, star (d i) * ((∑ j : n, -A i j * d j) + (ϖ : ℂ) * c i * ξ)).re =
        -(star d ⬝ᵥ A *ᵥ d).re + ϖ * (star ξ * (star c ⬝ᵥ d)).re := by
    have hid :
        (∑ i : n, star (d i) * ((∑ j : n, -A i j * d j) + (ϖ : ℂ) * c i * ξ)) =
          -(star d ⬝ᵥ A *ᵥ d) + (ϖ : ℂ) * star (star ξ * (star c ⬝ᵥ d)) := by
      simp only [dotProduct, mulVec, mul_add, Finset.sum_add_distrib, neg_mul, mul_neg,
        Finset.sum_neg_distrib, star_sum, star_mul, star_star, Finset.mul_sum, Pi.star_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hid, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.star_def,
      Complex.conj_re]
  have h2 :
      (star ξ * ∑ j : n, ((ϖ : ℂ) * star (c j)) * d j).re =
        ϖ * (star ξ * (star c ⬝ᵥ d)).re := by
    have hid :
        (star ξ * ∑ j : n, ((ϖ : ℂ) * star (c j)) * d j) =
          (ϖ : ℂ) * (star ξ * (star c ⬝ᵥ d)) := by
      simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hid, Complex.re_ofReal_mul]
  have hsplit :
      complexInhomogQuad
        (fromBlocks (-A) ((ϖ : ℂ) • replicateCol Unit c) ((ϖ : ℂ) • (replicateCol Unit c)ᴴ) 0)
        0 0 (Sum.elim d (fun _ : Unit ↦ ξ)) =
        (∑ i : n, star (d i) * ((∑ j : n, -A i j * d j) + (ϖ : ℂ) * c i * ξ)).re +
          (star ξ * ∑ j : n, ((ϖ : ℂ) * star (c j)) * d j).re := by
    simp only [complexInhomogQuad_apply, dotProduct, mulVec, Pi.zero_apply, star_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      _root_.Matrix.neg_apply, _root_.Matrix.smul_apply, conjTranspose_apply, replicateCol_apply,
      _root_.Matrix.zero_apply, Fintype.univ_punit, Finset.sum_singleton, smul_eq_mul,
      Pi.star_apply, Complex.add_re, Complex.zero_re, mul_zero]
  rw [hsplit, h0, h2]
  ring

private lemma am_gm_quad_bound {ϖ lam a b : ℝ} (hlam : 0 < lam) :
    2 * ϖ * a * b ≤ lam * a ^ 2 + (ϖ ^ 2 / lam) * b ^ 2 := by
  have hsq : 0 ≤ (lam * a - ϖ * b) ^ 2 := sq_nonneg _
  have hdiv : 0 ≤ (lam * a - ϖ * b) ^ 2 / lam := div_nonneg hsq hlam.le
  have hid :
      (lam * a - ϖ * b) ^ 2 / lam =
        lam * a ^ 2 + (ϖ ^ 2 / lam) * b ^ 2 - 2 * ϖ * a * b := by
    field_simp [hlam.ne']
    ring
  linarith

private lemma dotProduct_real_smul_self_re {m : Type*} [Fintype m] (r : ℝ) (v : m → ℂ) :
    (star ((r : ℂ) • v) ⬝ᵥ v).re = r * ∑ i : m, Complex.normSq (v i) := by
  have hid :
      star ((r : ℂ) • v) ⬝ᵥ v =
        (r : ℂ) * ∑ i : m, (Complex.normSq (v i) : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change star ((r : ℂ) * v i) * v i = (r : ℂ) * (Complex.normSq (v i) : ℂ)
    have hmul : star ((r : ℂ) * v i) * v i = (r : ℂ) * (star (v i) * v i) := by
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
    rw [hmul, star_mul_self_eq_normSq]
  rw [hid, Complex.re_ofReal_mul, Complex.re_sum]
  simp [Complex.ofReal_re]

private lemma petersenLMI_of_cauchySchwarz {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (B : Matrix m n ℂ) (c : n → ℂ)
    {ϖ : ℝ} (hϖ : 0 ≤ ϖ) (hc : ϖ = 0 ∨ c ≠ 0)
    (hcs : ∀ d : n → ℂ, 2 * ϖ * ‖star c ⬝ᵥ d‖ * ‖toL2 (B *ᵥ d)‖ ≤ (star d ⬝ᵥ A *ᵥ d).re) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (petersenLMI A B c ϖ lam).PosSemidef := by
  classical
  -- Step 1: Handle the degenerate boundary cases `ϖ = 0` and `B = 0` directly with `lam = 0`.
  rcases hϖ.eq_or_lt with rfl | hϖ_pos
  · refine ⟨0, le_rfl, (petersenLMI_posSemidef_iff_quad A B c 0 0).mpr ⟨hA, fun d y ↦ ?_⟩⟩
    simpa [toL2] using hcs d
  · by_cases hB : B = 0
    · subst hB
      refine ⟨0, le_rfl, (petersenLMI_posSemidef_iff_quad A 0 c ϖ 0).mpr ⟨hA, fun d y ↦ ?_⟩⟩
      simpa [toL2] using hcs d
    · -- Step 2: Set up the complex S-lemma matrices `A₁`, `A₂` and verify Slater's condition.
      have hc_ne : c ≠ 0 := hc.resolve_left hϖ_pos.ne'
      let A₁ : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
        fromBlocks (-Bᴴ * B) 0 0 (1 : Matrix Unit Unit ℂ)
      let A₂ : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
        fromBlocks (-A) ((ϖ : ℂ) • replicateCol Unit c) ((ϖ : ℂ) • (replicateCol Unit c)ᴴ) 0
      have hSlater : ∃ z₀ : n ⊕ Unit → ℂ, complexInhomogQuad A₁ 0 0 z₀ < 0 := by
        have hex : ∃ i j, B i j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hB (_root_.Matrix.ext hall)
        obtain ⟨i₀, j₀, hij⟩ := hex
        refine ⟨Sum.elim (Pi.single j₀ 1) 0, ?_⟩
        have h0 : (0 : Unit → ℂ) = fun _ : Unit ↦ (0 : ℂ) := rfl
        rw [h0, sLemma_ball_quad_eq]
        simp only [Complex.normSq_zero, zero_sub, neg_lt_zero]
        refine Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _) ⟨i₀, Finset.mem_univ _, ?_⟩
        simp [mulVec, dotProduct, Pi.single_apply, Complex.normSq_pos.mpr hij]
      have hA₁ : A₁.IsHermitian := by
        refine IsHermitian.fromBlocks ?_ ?_ ?_
        · rw [_root_.Matrix.neg_mul]
          exact (isHermitian_conjTranspose_mul_self B).neg
        · simp
        · ext u v
          simp
      have hA₂ : A₂.IsHermitian := by
        refine IsHermitian.fromBlocks hA.neg ?_ (by simp)
        ext i u
        simp [conjTranspose_apply, Complex.real_smul]
      -- Step 3: Apply the complex inhomogeneous S-lemma and deduce strict positivity `η > 0`.
      have himp :
          ∀ z : n ⊕ Unit → ℂ,
            complexInhomogQuad A₁ 0 0 z ≤ 0 → complexInhomogQuad A₂ 0 0 z ≤ 0 := by
        intro z hz
        set d : n → ℂ := fun i ↦ z (Sum.inl i)
        set ξ : ℂ := z (Sum.inr ())
        have hz_eq : z = Sum.elim d (fun _ : Unit ↦ ξ) := by
          ext x
          rcases x with i | ⟨⟩ <;> rfl
        rw [hz_eq, sLemma_ball_quad_eq, sub_nonpos] at hz
        rw [hz_eq, sLemma_obj_quad_eq, sub_nonpos]
        exact (cauchySchwarz_iff_forall_disk A B c hϖ_pos.le d).mp (hcs d) ξ hz
      obtain ⟨η, hη_nonneg, hη_ineq⟩ :=
        (complex_sLemma_inhomog_iff hA₁ hA₂ hSlater).mp himp
      have hη_bound :
          ∀ (d : n → ℂ) (ξ : ℂ),
            2 * ϖ * (star ξ * (star c ⬝ᵥ d)).re - (star d ⬝ᵥ A *ᵥ d).re ≤
              η * (Complex.normSq ξ - ∑ i : m, Complex.normSq ((B *ᵥ d) i)) := by
        intro d ξ
        have h := hη_ineq (Sum.elim d (fun _ : Unit ↦ ξ))
        rw [sLemma_ball_quad_eq, sLemma_obj_quad_eq] at h
        exact h
      have hη_pos : 0 < η := by
        rcases hη_nonneg.eq_or_lt with rfl | hpos
        · have hc_norm_pos : 0 < ∑ i : n, Complex.normSq (c i) := by
            obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
            exact Finset.sum_pos' (fun i _ ↦ Complex.normSq_nonneg _)
              ⟨i₀, Finset.mem_univ _, Complex.normSq_pos.mpr hi₀⟩
          have hcd : star c ⬝ᵥ c = ((∑ i : n, Complex.normSq (c i) : ℝ) : ℂ) := by
            simp only [dotProduct, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact star_mul_self_eq_normSq (c i)
          let t : ℝ := ((star c ⬝ᵥ A *ᵥ c).re + 1) / (2 * ϖ * ∑ i : n, Complex.normSq (c i))
          have h0 := hη_bound c (t : ℂ)
          rw [hcd, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Complex.ofReal_re, zero_mul] at h0
          have hden : 2 * ϖ * ∑ i : n, Complex.normSq (c i) ≠ 0 := by positivity
          have hval : 2 * ϖ * (t * ∑ i : n, Complex.normSq (c i)) =
              (star c ⬝ᵥ A *ᵥ c).re + 1 := by
            dsimp [t]
            field_simp [hden]
          linarith
        · exact hpos
      -- Step 4: Set `lam := ϖ ^ 2 / η` and combine with AM-GM to prove LMI semidefiniteness.
      let lam : ℝ := ϖ ^ 2 / η
      have hlam_pos : 0 < lam := div_pos (sq_pos_of_pos hϖ_pos) hη_pos
      refine ⟨lam, hlam_pos.le, (petersenLMI_posSemidef_iff_quad A B c ϖ lam).mpr ⟨hA, ?_⟩⟩
      intro d y
      have hξ := hη_bound d (((ϖ / η : ℝ) : ℂ) * (star c ⬝ᵥ d))
      have hre_left :
          (star (((ϖ / η : ℝ) : ℂ) * (star c ⬝ᵥ d)) * (star c ⬝ᵥ d)).re =
            (ϖ / η) * Complex.normSq (star c ⬝ᵥ d) := by
        have hmul_eq :
            star (((ϖ / η : ℝ) : ℂ) * (star c ⬝ᵥ d)) * (star c ⬝ᵥ d) =
              ((ϖ / η : ℝ) : ℂ) * (star (star c ⬝ᵥ d) * (star c ⬝ᵥ d)) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
          ring
        rw [hmul_eq, star_mul_self_eq_normSq, Complex.re_ofReal_mul, Complex.ofReal_re]
      have hnsq_right :
          Complex.normSq (((ϖ / η : ℝ) : ℂ) * (star c ⬝ᵥ d)) =
            (ϖ / η) ^ 2 * Complex.normSq (star c ⬝ᵥ d) := by
        rw [Complex.normSq_mul, Complex.normSq_ofReal, sq]
      rw [hre_left, hnsq_right] at hξ
      have hd_bound :
          lam * Complex.normSq (star c ⬝ᵥ d) + η * ∑ i : m, Complex.normSq ((B *ᵥ d) i) ≤
            (star d ⬝ᵥ A *ᵥ d).re := by
        have hid1 : 2 * ϖ * ((ϖ / η) * Complex.normSq (star c ⬝ᵥ d)) -
            η * ((ϖ / η) ^ 2 * Complex.normSq (star c ⬝ᵥ d)) =
            lam * Complex.normSq (star c ⬝ᵥ d) := by
          dsimp [lam]
          field_simp [hη_pos.ne']
          ring
        linarith
      have hy_cs :
          2 * ϖ * (star y ⬝ᵥ (B *ᵥ d)).re ≤
            lam * ∑ i : m, Complex.normSq (y i) + η * ∑ i : m, Complex.normSq ((B *ᵥ d) i) := by
        have hre_le : (star y ⬝ᵥ (B *ᵥ d)).re ≤ ‖star y ⬝ᵥ (B *ᵥ d)‖ := Complex.re_le_norm _
        have hcs_y : ‖star y ⬝ᵥ (B *ᵥ d)‖ ≤ ‖toL2 y‖ * ‖toL2 (B *ᵥ d)‖ := by
          rw [← inner_toL2_eq_dotProduct]
          exact norm_inner_le_norm _ _
        have ham :
            2 * ϖ * ‖toL2 (B *ᵥ d)‖ * ‖toL2 y‖ ≤
              η * ‖toL2 (B *ᵥ d)‖ ^ 2 + (ϖ ^ 2 / η) * ‖toL2 y‖ ^ 2 :=
          am_gm_quad_bound hη_pos
        rw [norm_toL2_sq, norm_toL2_sq] at ham
        have h1 : 2 * ϖ * (star y ⬝ᵥ (B *ᵥ d)).re ≤ 2 * ϖ * ‖toL2 (B *ᵥ d)‖ * ‖toL2 y‖ := by
          calc
            2 * ϖ * (star y ⬝ᵥ (B *ᵥ d)).re ≤ 2 * ϖ * ‖star y ⬝ᵥ (B *ᵥ d)‖ := by gcongr
            _ ≤ 2 * ϖ * (‖toL2 y‖ * ‖toL2 (B *ᵥ d)‖) := by gcongr
            _ = 2 * ϖ * ‖toL2 (B *ᵥ d)‖ * ‖toL2 y‖ := by ring
        have hϖ_lam : ϖ ^ 2 / η = lam := rfl
        rw [hϖ_lam] at ham
        linarith
      linarith

private lemma cauchySchwarz_of_petersenLMI {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (B : Matrix m n ℂ) (c : n → ℂ) {ϖ : ℝ} (hϖ : 0 ≤ ϖ)
    (hLMI_ex : ∃ lam : ℝ, 0 ≤ lam ∧ (petersenLMI A B c ϖ lam).PosSemidef) :
    ∀ d : n → ℂ, 2 * ϖ * ‖star c ⬝ᵥ d‖ * ‖toL2 (B *ᵥ d)‖ ≤ (star d ⬝ᵥ A *ᵥ d).re := by
  obtain ⟨lam, hlam_nonneg, hLMI⟩ := hLMI_ex
  obtain ⟨_, hquad⟩ := (petersenLMI_posSemidef_iff_quad A B c ϖ lam).mp hLMI
  intro d
  -- Step 1: Handle `lam = 0`, where `ϖ > 0` forces `B *ᵥ d = 0`.
  rcases hlam_nonneg.eq_or_lt with rfl | hlam_pos
  · rcases hϖ.eq_or_lt with rfl | hϖ_pos
    · simpa using hquad d 0
    · have h00 := hquad d 0
      simp only [zero_mul, sub_zero, add_zero, dotProduct, Pi.zero_apply, star_zero,
        Finset.sum_const_zero, Complex.zero_re, mul_zero] at h00
      have hBzero : ∑ i : m, Complex.normSq ((B *ᵥ d) i) = 0 := by
        by_contra hne
        have hpos : 0 < ∑ i : m, Complex.normSq ((B *ᵥ d) i) :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _) (Ne.symm hne)
        let r' : ℝ := ((star d ⬝ᵥ A *ᵥ d).re + 1) / (2 * ϖ * ∑ i : m, Complex.normSq ((B *ᵥ d) i))
        have hr' := hquad d ((r' : ℂ) • (B *ᵥ d))
        simp only [zero_mul, sub_zero, add_zero] at hr'
        rw [dotProduct_real_smul_self_re] at hr'
        have hden : 2 * ϖ * ∑ i : m, Complex.normSq ((B *ᵥ d) i) ≠ 0 := by positivity
        have hval : 2 * ϖ * (r' * ∑ i : m, Complex.normSq ((B *ᵥ d) i)) =
            (star d ⬝ᵥ A *ᵥ d).re + 1 := by
          dsimp [r']
          field_simp [hden]
        linarith
      have hnormB : ‖toL2 (B *ᵥ d)‖ = 0 := by
        have hsq : ‖toL2 (B *ᵥ d)‖ ^ 2 = 0 := by
          rw [norm_toL2_sq, hBzero]
        nlinarith [norm_nonneg (toL2 (B *ᵥ d))]
      rw [hnormB, mul_zero]
      exact h00
  · -- Step 2: For `lam > 0`, test `y = (ϖ / lam) • (B *ᵥ d)` and apply AM-GM.
    have h0 := hquad d (((ϖ / lam : ℝ) : ℂ) • (B *ᵥ d))
    have hnsq_y :
        (∑ i : m, Complex.normSq ((((ϖ / lam : ℝ) : ℂ) • (B *ᵥ d)) i)) =
          (ϖ / lam) ^ 2 * ∑ i : m, Complex.normSq ((B *ᵥ d) i) := by
      simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal, sq,
        Finset.mul_sum]
    rw [dotProduct_real_smul_self_re, hnsq_y] at h0
    have hd_bound :
        lam * Complex.normSq (star c ⬝ᵥ d) +
            (ϖ ^ 2 / lam) * ∑ i : m, Complex.normSq ((B *ᵥ d) i) ≤
          (star d ⬝ᵥ A *ᵥ d).re := by
      have hid :
          2 * ϖ * ((ϖ / lam) * ∑ i : m, Complex.normSq ((B *ᵥ d) i)) -
            lam * ((ϖ / lam) ^ 2 * ∑ i : m, Complex.normSq ((B *ᵥ d) i)) =
            (ϖ ^ 2 / lam) * ∑ i : m, Complex.normSq ((B *ᵥ d) i) := by
        field_simp [hlam_pos.ne']
        ring
      linarith
    rw [← norm_toL2_sq, Complex.normSq_eq_norm_sq] at hd_bound
    have ham :
        2 * ϖ * ‖star c ⬝ᵥ d‖ * ‖toL2 (B *ᵥ d)‖ ≤
          lam * ‖star c ⬝ᵥ d‖ ^ 2 + (ϖ ^ 2 / lam) * ‖toL2 (B *ᵥ d)‖ ^ 2 :=
      am_gm_quad_bound hlam_pos
    exact ham.trans hd_bound

/-- **Complex Petersen Lemma**: for a complex Hermitian matrix `A : Matrix n n ℂ`, coupling matrix
`B : Matrix m n ℂ`, nonzero vector `c : n → ℂ` (or `ϖ = 0`), and perturbation radius `ϖ ≥ 0`,
`rankOnePerturb A B x c` is positive semidefinite for every `x : m → ℂ` with `‖x‖₂ ≤ ϖ` if and
only if there exists `lam : ℝ` (`0 ≤ lam`) such that
`(PaperLib.Matrix.petersenLMI A B c ϖ lam).PosSemidef`. -/
theorem forall_norm_le_rankOnePerturb_posSemidef_iff_exists_petersenLMI
    {n m : Type*} [Finite n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (B : Matrix m n ℂ) (c : n → ℂ)
    {ϖ : ℝ} (hϖ : 0 ≤ ϖ) (hc : ϖ = 0 ∨ c ≠ 0) :
    (∀ x : m → ℂ, ‖(WithLp.equiv 2 (m → ℂ)).symm x‖ ≤ ϖ →
      (rankOnePerturb A B x c).PosSemidef) ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ (petersenLMI A B c ϖ lam).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  rw [forall_norm_le_rankOnePerturb_posSemidef_iff_cauchySchwarz hA B c hϖ]
  exact ⟨petersenLMI_of_cauchySchwarz hA B c hϖ hc, cauchySchwarz_of_petersenLMI A B c hϖ⟩

end MainTheorem

/-! ### Non-Vacuity and Sharpness Examples -/

section Witnesses

-- Non-vacuity example on `Fin 2 × Fin 1`: `A = 3 • 1`, `B = !![1, I]`, `c = ![1, 0]`, `ϖ = 1`,
-- and `lam ≥ 0` satisfy `(PaperLib.Matrix.petersenLMI A B c 1 lam).PosSemidef` and hence uniform
-- positive semidefiniteness of `PaperLib.Matrix.rankOnePerturb A B x c` on `‖x‖₂ ≤ 1`.
example :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix (Fin 1) (Fin 2) ℂ) (c : Fin 2 → ℂ)
      (ϖ lam : ℝ),
      0 < ϖ ∧ c ≠ 0 ∧ B ≠ 0 ∧ 0 ≤ lam ∧ (petersenLMI A B c ϖ lam).PosSemidef ∧
        ∀ x : Fin 1 → ℂ, ‖(WithLp.equiv 2 (Fin 1 → ℂ)).symm x‖ ≤ ϖ →
          (rankOnePerturb A B x c).PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let B : Matrix (Fin 1) (Fin 2) ℂ := _root_.Matrix.of ![![1, Complex.I]]
  let c : Fin 2 → ℂ := ![1, 0]
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hc_ne : c ≠ 0 := by
    intro h
    have h0 := congr_fun h 0
    simp [c] at h0
  have hB_ne : B ≠ 0 := by
    intro h
    have h0 := congr_fun (congr_fun h 0) 0
    simp [B] at h0
  have hcs :
      ∀ d : Fin 2 → ℂ,
        2 * 1 * ‖star c ⬝ᵥ d‖ * ‖(WithLp.equiv 2 (Fin 1 → ℂ)).symm (B *ᵥ d)‖ ≤
          (star d ⬝ᵥ A *ᵥ d).re := by
    intro d
    have hc_dot : ‖star c ⬝ᵥ d‖ = ‖d 0‖ := by
      simp [c, dotProduct, Fin.sum_univ_two]
    have hB_norm :
        ‖(WithLp.equiv 2 (Fin 1 → ℂ)).symm (B *ᵥ d)‖ = ‖d 0 + Complex.I * d 1‖ := by
      have hsq :
          ‖toL2 (B *ᵥ d)‖ ^ 2 = ‖d 0 + Complex.I * d 1‖ ^ 2 := by
        rw [norm_toL2_sq]
        simp [B, mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_eq_norm_sq]
      change ‖toL2 (B *ᵥ d)‖ = ‖d 0 + Complex.I * d 1‖
      nlinarith [norm_nonneg (toL2 (B *ᵥ d)), norm_nonneg (d 0 + Complex.I * d 1)]
    have hA_quad : (star d ⬝ᵥ A *ᵥ d).re = 3 * (‖d 0‖ ^ 2 + ‖d 1‖ ^ 2) := by
      have hvec : A *ᵥ d = (3 : ℂ) • d := by
        ext i
        fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_two]
      have hdot : star d ⬝ᵥ d = ((‖d 0‖ ^ 2 + ‖d 1‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, star_mul_self_eq_normSq,
          Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      rw [hvec, dotProduct_smul, smul_eq_mul, hdot]
      have h3 : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_num
      rw [h3, ← Complex.ofReal_mul, Complex.ofReal_re]
    have htri : ‖d 0 + Complex.I * d 1‖ ≤ ‖d 0‖ + ‖d 1‖ := by
      calc
        ‖d 0 + Complex.I * d 1‖ ≤ ‖d 0‖ + ‖Complex.I * d 1‖ := norm_add_le _ _
        _ = ‖d 0‖ + ‖d 1‖ := by simp
    rw [hc_dot, hB_norm, hA_quad, mul_one]
    have h1 : 2 * ‖d 0‖ * ‖d 0 + Complex.I * d 1‖ ≤ 2 * ‖d 0‖ * (‖d 0‖ + ‖d 1‖) := by
      gcongr
    nlinarith [sq_nonneg (‖d 0‖ - ‖d 1‖), sq_nonneg ‖d 1‖]
  have hpsd :=
    (forall_norm_le_rankOnePerturb_posSemidef_iff_cauchySchwarz hA B c zero_le_one).mpr hcs
  obtain ⟨lam, hlam, hLMI⟩ :=
    (forall_norm_le_rankOnePerturb_posSemidef_iff_exists_petersenLMI hA B c
      zero_le_one (Or.inr hc_ne)).mp hpsd
  exact ⟨A, B, c, 1, lam, zero_lt_one, hc_ne, hB_ne, hlam, hLMI, hpsd⟩

-- Sharpness example on `Fin 1 × Fin 1`: when `ϖ = 1 > 0` and `c = 0` with `A = 0` and `B = 1`,
-- `rankOnePerturb 0 1 x 0 = 0` is positive semidefinite for all `x`, yet no `lam ≥ 0` satisfies
-- `(PaperLib.Matrix.petersenLMI 0 1 0 1 lam).PosSemidef`.
example :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℂ) (B : Matrix (Fin 1) (Fin 1) ℂ) (c : Fin 1 → ℂ)
      (ϖ : ℝ),
      A.IsHermitian ∧ 0 < ϖ ∧ c = 0 ∧
        (∀ x : Fin 1 → ℂ, ‖(WithLp.equiv 2 (Fin 1 → ℂ)).symm x‖ ≤ ϖ →
          (rankOnePerturb A B x c).PosSemidef) ∧
        ¬ ∃ lam : ℝ, 0 ≤ lam ∧ (petersenLMI A B c ϖ lam).PosSemidef := by
  refine ⟨0, 1, 0, 1, isHermitian_zero, zero_lt_one, rfl, fun x _ ↦ ?_, ?_⟩
  · have hzero : rankOnePerturb (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 x 0 = 0 := by
      ext i j
      simp
    rw [hzero]
    exact PosSemidef.zero
  · rintro ⟨lam, hlam, hLMI⟩
    obtain ⟨_, hquad⟩ :=
      (petersenLMI_posSemidef_iff_quad (0 : Matrix (Fin 1) (Fin 1) ℂ) 1 0 1 lam).mp hLMI
    have h0 := hquad (fun _ ↦ ((lam + 1 : ℝ) : ℂ)) (fun _ ↦ 1)
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.zero_apply, star_zero, zero_mul, Complex.normSq_zero, mul_zero, sub_zero,
      _root_.Matrix.zero_mulVec, Complex.zero_re, _root_.Matrix.one_mulVec, Pi.star_apply, star_one,
      one_mul, Complex.ofReal_re, Complex.normSq_one] at h0
    nlinarith

end Witnesses

end PaperLib.Matrix
