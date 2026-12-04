module

public import PaperLib.Probability.Distributions.MultivariateHermite.Gaussian

import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Moments, Orthogonality, Higher Derivatives, and Triple Products of Correlated Hermite Polynomials

This module develops the moment calculus, orthogonality, higher-order derivative expansion,
two-way symmetric decomposition, and triple-product formulas for the correlated multivariate
Hermite polynomials `MvPolynomial.correlatedHermite S⁻¹ α` under a centered nondegenerate
multivariate Gaussian law `multivariateGaussian 0 S` with symmetric positive-definite covariance
matrix `S : Matrix ι ι ℝ`.

## Main declarations

* **Exact degree under positive-definite covariance**:
  `totalDegree_correlatedHermite_inv_of_posDef`.
* **Double & triple products, moments, and orthogonality**:
  `hermiteDoubleProd`, `hermiteDoubleProd_def`, `hermiteTripleProd`, `hermiteTripleProd_def`,
  `hermiteDoubleProd_comm`, `hermiteTripleProd_comm_left`, `hermiteTripleProd_comm_right`,
  `integral_eval_correlatedHermite`, `hermiteDoubleProd_zero_left`, `hermiteDoubleProd_zero_right`,
  `hermiteDoubleProd_zero_zero`, `hermiteTripleProd_zero_right`,
  `hermiteDoubleProd_eq_integral_multiPDeriv`, `hermiteDoubleProd_single_single`,
  `hermiteDoubleProd_eq_zero_of_degree_ne`, `multiPDeriv_correlatedHermite_eq_C_hermiteDoubleProd`,
  `eval_multiPDeriv_correlatedHermite_eq_hermiteDoubleProd`, `hermiteDoubleProd_diagonal`,
  `hermiteDoubleProd_one`.
* **Two-way decomposition & higher-order derivatives**:
  `correlatedHermite_sum_corollary`, `multiPDeriv_correlatedHermite`,
  `hermiteDoubleProd_add_left`, `hermiteDoubleProd_add_right`.
* **Triple-product expansions & specializations**:
  `hermiteTripleProd_eq_triple_sum`, `hermiteTripleProd_eq_sum`,
  `hermiteTripleProd_eq_zero_of_lt`, `hermiteTripleProd_eq_zero_of_triangle_fail`,
  `hermiteTripleProd_eq_zero_of_odd`, `hermiteTripleProd_eq_sum_of_even`,
  `hermiteTripleProd_eq_triple_sum_of_even`, `hermiteTripleProd_eq_doubleProd_of_add_eq`,
  `hermiteTripleProd_eq_sum_of_add_eq`, `hermiteTripleProd_fin_one`,
  `hermiteTripleProd_fin_one_one`.
* **Concrete examples and counterexamples**:
  `hermiteDoubleProd_correlated_finTwo_ne_zero`, `hermiteDoubleProd_finOne_two_ne_one`,
  `hermiteTripleProd_finOne_two_ne_one`.
-/

noncomputable section

open MeasureTheory Matrix Real

namespace ProbabilityTheory

/-! ### Double & Triple Products, Orthogonality, Higher Derivatives, and Triple Formula -/

section MomentsAndProducts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isSymm_inv_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef) : S⁻¹.IsSymm :=
  Matrix.IsSymm.inv hS.isHermitian.eq

/-- Exact total degree of the correlated Hermite polynomial `H_α(X; S⁻¹)` for a positive-definite
covariance matrix `S : Matrix ι ι ℝ`. -/
public theorem totalDegree_correlatedHermite_inv_of_posDef {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α : ι →₀ ℕ) :
    (MvPolynomial.correlatedHermite S⁻¹ α).totalDegree = α.degree := by
  have hdet : IsUnit S⁻¹.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hS.det_pos.ne')
  exact MvPolynomial.totalDegree_correlatedHermite (isSymm_inv_of_posDef hS) hdet α

/-- Double product `⟨H_α, H_β⟩ = E[H_α(ξ) H_β(ξ)]` under `ξ ~ N(0, S)`. -/
def hermiteDoubleProd (S : Matrix ι ι ℝ) (α β : ι →₀ ℕ) : ℝ :=
  ∫ x, MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ α) *
    MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ β)
    ∂(multivariateGaussian 0 S)

theorem hermiteDoubleProd_def (S : Matrix ι ι ℝ) (α β : ι →₀ ℕ) :
    hermiteDoubleProd S α β =
      ∫ x, MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ α) *
        MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ β)
        ∂(multivariateGaussian 0 S) := rfl

/-- Triple product `⟨H_α, H_β, H_γ⟩ = E[H_α(ξ) H_β(ξ) H_γ(ξ)]` under `ξ ~ N(0, S)`. -/
def hermiteTripleProd (S : Matrix ι ι ℝ) (α β γ : ι →₀ ℕ) : ℝ :=
  ∫ x, MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ α) *
    MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ β) *
    MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ γ)
    ∂(multivariateGaussian 0 S)

theorem hermiteTripleProd_def (S : Matrix ι ι ℝ) (α β γ : ι →₀ ℕ) :
    hermiteTripleProd S α β γ =
      ∫ x, MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ α) *
        MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ β) *
        MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ γ)
        ∂(multivariateGaussian 0 S) := rfl

/-- Symmetry of the double product: `⟨H_α, H_β⟩ = ⟨H_β, H_α⟩`. -/
theorem hermiteDoubleProd_comm (S : Matrix ι ι ℝ) (α β : ι →₀ ℕ) :
    hermiteDoubleProd S α β = hermiteDoubleProd S β α := by
  simp only [hermiteDoubleProd_def, mul_comm]

/-- Left-pair symmetry of the triple product. -/
theorem hermiteTripleProd_comm_left (S : Matrix ι ι ℝ) (α β γ : ι →₀ ℕ) :
    hermiteTripleProd S α β γ = hermiteTripleProd S β α γ := by
  simp only [hermiteTripleProd_def]; congr 1; ext x; ring

/-- Right-pair symmetry of the triple product. -/
theorem hermiteTripleProd_comm_right (S : Matrix ι ι ℝ) (α β γ : ι →₀ ℕ) :
    hermiteTripleProd S α β γ = hermiteTripleProd S α γ β := by
  simp only [hermiteTripleProd_def]; congr 1; ext x; ring

/-- First-order moments: `E[H_α(ξ)] = 1` for `α = 0` and `0` otherwise. -/
theorem integral_eval_correlatedHermite {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : ι →₀ ℕ) :
    ∫ x, MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ α)
        ∂(multivariateGaussian 0 S) = if α = 0 then 1 else 0 := by
  have h1 := integral_eval_correlatedHermite_mul_multivariateGaussian hS α (1 : MvPolynomial ι ℝ)
  rw [mul_one] at h1; rw [h1]
  by_cases hα : α = 0
  · subst hα; simp
  · rw [ite_eq_right hα, ← map_one MvPolynomial.C, MvPolynomial.multiPDeriv_C hα]; simp

@[simp]
theorem hermiteDoubleProd_zero_left {S : Matrix ι ι ℝ} (hS : S.PosDef) (β : ι →₀ ℕ) :
    hermiteDoubleProd S 0 β = if β = 0 then 1 else 0 := by
  rw [hermiteDoubleProd_def, MvPolynomial.correlatedHermite_zero (isSymm_inv_of_posDef hS)]
  simp only [map_one, one_mul]
  exact integral_eval_correlatedHermite hS β

@[simp]
theorem hermiteDoubleProd_zero_right {S : Matrix ι ι ℝ} (hS : S.PosDef) (α : ι →₀ ℕ) :
    hermiteDoubleProd S α 0 = if α = 0 then 1 else 0 := by
  rw [hermiteDoubleProd_comm, hermiteDoubleProd_zero_left hS]

theorem hermiteDoubleProd_zero_zero {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    hermiteDoubleProd S 0 0 = 1 := by
  simp [hS]

@[simp]
theorem hermiteTripleProd_zero_right {S : Matrix ι ι ℝ} (hS : S.PosDef) (α β : ι →₀ ℕ) :
    hermiteTripleProd S α β 0 = hermiteDoubleProd S α β := by
  rw [hermiteTripleProd_def, hermiteDoubleProd_def,
    MvPolynomial.correlatedHermite_zero (isSymm_inv_of_posDef hS)]
  simp only [map_one, mul_one]

/-- Double-product derivative identity: `⟨H_α, H_β⟩ = E[∂^α H_β(ξ)]`. -/
theorem hermiteDoubleProd_eq_integral_multiPDeriv {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (α β : ι →₀ ℕ) :
    hermiteDoubleProd S α β =
      ∫ x, MvPolynomial.eval x.ofLp
        (MvPolynomial.multiPDeriv α (MvPolynomial.correlatedHermite S⁻¹ β))
        ∂(multivariateGaussian 0 S) := by
  rw [hermiteDoubleProd_def, ← integral_eval_correlatedHermite_mul_multivariateGaussian hS α]
  simp only [map_mul]

/-- First-order double product: `⟨H_{e_i}, H_{e_j}⟩ = S⁻¹ i j`. -/
theorem hermiteDoubleProd_single_single {S : Matrix ι ι ℝ} (hS : S.PosDef) (i j : ι) :
    hermiteDoubleProd S (Finsupp.single i 1) (Finsupp.single j 1) = S⁻¹ i j := by
  have hP : S⁻¹.IsSymm := (isSymm_inv_of_posDef hS)
  rw [hermiteDoubleProd_eq_integral_multiPDeriv hS, MvPolynomial.multiPDeriv_single_one,
    MvPolynomial.correlatedHermite_single_one hP, MvPolynomial.pderiv_precisionLinearForm]
  simp [hP.apply j i]

/-- **Weak orthogonality**: correlated Hermite polynomials of distinct total order are orthogonal.
-/
theorem hermiteDoubleProd_eq_zero_of_degree_ne {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β : ι →₀ ℕ} (h : α.degree ≠ β.degree) :
    hermiteDoubleProd S α β = 0 := by
  have hP : S⁻¹.IsSymm := (isSymm_inv_of_posDef hS)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [hermiteDoubleProd_comm, hermiteDoubleProd_eq_integral_multiPDeriv hS,
      MvPolynomial.multiPDeriv_correlatedHermite_eq_zero_of_lt hP hlt]; simp
  · rw [hermiteDoubleProd_eq_integral_multiPDeriv hS,
      MvPolynomial.multiPDeriv_correlatedHermite_eq_zero_of_lt hP hgt]; simp

/-- **Equal-order constancy** (polynomial form): when `|α| = |β|`,
`∂^β H_α = C ⟨H_α, H_β⟩`. -/
theorem multiPDeriv_correlatedHermite_eq_C_hermiteDoubleProd {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β : ι →₀ ℕ} (h : α.degree = β.degree) :
    MvPolynomial.multiPDeriv β (MvPolynomial.correlatedHermite S⁻¹ α) =
      MvPolynomial.C (hermiteDoubleProd S α β) := by
  have hC := MvPolynomial.multiPDeriv_correlatedHermite_eq_C_of_eq (isSymm_inv_of_posDef hS) h
  have hval : (MvPolynomial.multiPDeriv β (MvPolynomial.correlatedHermite S⁻¹ α)).coeff 0 =
      hermiteDoubleProd S α β := by
    rw [hermiteDoubleProd_comm, hermiteDoubleProd_eq_integral_multiPDeriv hS, hC]; simp
  rw [hC, hval]

/-- **Equal-order constancy** (pointwise evaluation form): when `|α| = |β|`,
`(∂^β H_α)(x) = ⟨H_α, H_β⟩` for every `x : ι → ℝ`. -/
theorem eval_multiPDeriv_correlatedHermite_eq_hermiteDoubleProd {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β : ι →₀ ℕ} (h : α.degree = β.degree) (x : ι → ℝ) :
    MvPolynomial.eval x (MvPolynomial.multiPDeriv β (MvPolynomial.correlatedHermite S⁻¹ α)) =
      hermiteDoubleProd S α β := by
  rw [multiPDeriv_correlatedHermite_eq_C_hermiteDoubleProd hS h, MvPolynomial.eval_C]

private lemma multiPDeriv_correlatedHermite_diagonal (c : ι → ℝ) (α β : ι →₀ ℕ) :
    MvPolynomial.multiPDeriv β (MvPolynomial.correlatedHermite (Matrix.diagonal c) α) =
      if β ≤ α then
        (((Finsupp.multiChoose α β * Finsupp.multiFactorial β : ℕ) : ℝ) *
          β.prod (fun i k ↦ c i ^ k)) •
          MvPolynomial.correlatedHermite (Matrix.diagonal c) (α - β)
      else 0 := by
  have hP : (Matrix.diagonal c).IsSymm := Matrix.isSymm_diagonal c
  induction β using Finsupp.induction_add_single with
  | h0 => simp
  | hstep γ j ih =>
    rw [add_comm γ (Finsupp.single j 1), MvPolynomial.multiPDeriv_add,
      MvPolynomial.multiPDeriv_single_one, ih]
    by_cases hγ : γ ≤ α
    · rw [ite_eq_left hγ, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul,
        MvPolynomial.pderiv_correlatedHermite hP]
      have hsum : (∑ i : ι, (((α - γ) i : ℕ) : ℝ) •
          (MvPolynomial.C ((Matrix.diagonal c) i j) *
            MvPolynomial.correlatedHermite (Matrix.diagonal c) (α - γ - Finsupp.single i 1))) =
          (((α - γ) j : ℕ) : ℝ) • (MvPolynomial.C (c j) *
            MvPolynomial.correlatedHermite (Matrix.diagonal c) (α - γ - Finsupp.single j 1)) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Matrix.diagonal_apply_ne c hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum]
      by_cases hle : Finsupp.single j 1 + γ ≤ α
      · rw [ite_eq_left hle]
        have hlt : γ j < α j := by
          have := hle j; simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this; omega
        have htsub : α - γ - Finsupp.single j 1 = α - (Finsupp.single j 1 + γ) := by
          rw [add_comm, tsub_tsub]
        rw [htsub]
        have hchoose :
            Finsupp.multiChoose α (Finsupp.single j 1 + γ) *
              Finsupp.multiFactorial (Finsupp.single j 1 + γ) =
            (Finsupp.multiChoose α γ * Finsupp.multiFactorial γ) * (α j - γ j) := by
          have h1 := Finsupp.multiChoose_mul_multiFactorial hle
          have h2 := Finsupp.multiChoose_mul_multiFactorial hγ
          have hfac_sub : Finsupp.multiFactorial (α - γ) =
              (α j - γ j) * Finsupp.multiFactorial (α - (Finsupp.single j 1 + γ)) := by
            rw [Finsupp.multiFactorial_def, Finsupp.multiFactorial_def,
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
                (fun _ _ ↦ Nat.factorial_zero),
              Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
                (fun _ _ ↦ Nat.factorial_zero),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
            congr 1
            · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
              rw [show α j - γ j = (α j - (1 + γ j)) + 1 by omega, Nat.factorial_succ]
            · refine Finset.prod_congr rfl fun i hi ↦ ?_
              simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
          have hmul : Finsupp.multiChoose α (Finsupp.single j 1 + γ) *
              Finsupp.multiFactorial (Finsupp.single j 1 + γ) *
              Finsupp.multiFactorial (α - (Finsupp.single j 1 + γ)) =
              (Finsupp.multiChoose α γ * Finsupp.multiFactorial γ * (α j - γ j)) *
                Finsupp.multiFactorial (α - (Finsupp.single j 1 + γ)) := by
            rw [h1, ← h2, hfac_sub]; ring
          exact Nat.eq_of_mul_eq_mul_right (Finsupp.multiFactorial_pos _) hmul
        have hprod : (Finsupp.single j 1 + γ).prod (fun i k ↦ c i ^ k) =
            c j * γ.prod (fun i k ↦ c i ^ k) := by
          rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
            Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
          congr 1
          · simp [pow_add]
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hchoose, hprod, Finsupp.tsub_apply, MvPolynomial.C_mul', MvPolynomial.C_mul']
        simp only [smul_smul]
        congr 1; push_cast; ring
      · rw [ite_eq_right hle]
        have heq : α j = γ j := by
          by_contra hne
          have hlt : γ j < α j := lt_of_le_of_ne (hγ j) (Ne.symm hne)
          apply hle; intro i
          rcases eq_or_ne i j with rfl | hij
          · simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
          · simpa [Finsupp.single_eq_of_ne hij] using hγ i
        simp [heq]
    · rw [ite_eq_right hγ, ite_eq_right (fun h ↦ hγ (le_add_self.trans h)), map_zero]

/-- **Diagonal orthogonality**: for `S = Matrix.diagonal d` with `∀ i, 0 < d i`,
`⟨H_α, H_β⟩ = δ_{α, β} α! ∏_i (d_i⁻¹)^{α_i}`. -/
theorem hermiteDoubleProd_diagonal {d : ι → ℝ} (hd : ∀ i, 0 < d i) (α β : ι →₀ ℕ) :
    hermiteDoubleProd (Matrix.diagonal d) α β =
      if α = β then (Finsupp.multiFactorial α : ℝ) * α.prod (fun i k ↦ (d i)⁻¹ ^ k) else 0 := by
  have hS : (Matrix.diagonal d).PosDef := Matrix.posDef_diagonal_iff.mpr hd
  have hinv : (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
    have hmul : Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases h : i = j
      · subst h; simp [mul_inv_cancel₀ (hd i).ne']
      · simp [h]
    have hdet : IsUnit (Matrix.diagonal d).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
    calc (Matrix.diagonal d)⁻¹ = (Matrix.diagonal d)⁻¹ *
            (Matrix.diagonal d * Matrix.diagonal (fun i ↦ (d i)⁻¹)) := by
          rw [hmul, Matrix.mul_one]
      _ = ((Matrix.diagonal d)⁻¹ * Matrix.diagonal d) * Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
          (Matrix.mul_assoc _ _ _).symm
      _ = _ := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [hermiteDoubleProd_comm, hermiteDoubleProd_eq_integral_multiPDeriv hS, hinv,
    multiPDeriv_correlatedHermite_diagonal]
  by_cases hle : β ≤ α
  · rw [ite_eq_left hle]
    have hint : ∫ x, MvPolynomial.eval x.ofLp
        ((((Finsupp.multiChoose α β * Finsupp.multiFactorial β : ℕ) : ℝ) *
            β.prod (fun i k ↦ (d i)⁻¹ ^ k)) •
          MvPolynomial.correlatedHermite (Matrix.diagonal fun i ↦ (d i)⁻¹) (α - β))
        ∂(multivariateGaussian 0 (Matrix.diagonal d)) =
        (((Finsupp.multiChoose α β * Finsupp.multiFactorial β : ℕ) : ℝ) *
          β.prod (fun i k ↦ (d i)⁻¹ ^ k)) *
        ∫ x, MvPolynomial.eval x.ofLp
          (MvPolynomial.correlatedHermite (Matrix.diagonal d)⁻¹ (α - β))
          ∂(multivariateGaussian 0 (Matrix.diagonal d)) := by
      have hfun : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp
          ((((Finsupp.multiChoose α β * Finsupp.multiFactorial β : ℕ) : ℝ) *
              β.prod (fun i k ↦ (d i)⁻¹ ^ k)) •
            MvPolynomial.correlatedHermite (Matrix.diagonal fun i ↦ (d i)⁻¹) (α - β))) =
          fun x ↦ (((Finsupp.multiChoose α β * Finsupp.multiFactorial β : ℕ) : ℝ) *
              β.prod (fun i k ↦ (d i)⁻¹ ^ k)) *
            MvPolynomial.eval x.ofLp
              (MvPolynomial.correlatedHermite (Matrix.diagonal d)⁻¹ (α - β)) := by
        ext x; rw [hinv, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      rw [hfun, integral_const_mul]
    rw [hint, integral_eval_correlatedHermite hS (α - β)]
    by_cases heq : α = β
    · subst heq; simp
    · have hne : α - β ≠ 0 := fun h0 ↦ heq (le_antisymm (tsub_eq_zero_iff_le.mp h0) hle)
      simp [heq, hne]
  · rw [ite_eq_right hle]
    have hne : α ≠ β := fun h ↦ hle (h ▸ le_rfl)
    simp [hne]

/-- **Unit-covariance orthogonality**: for `S = 1`, `⟨H_α, H_β⟩ = δ_{α, β} α!`. -/
theorem hermiteDoubleProd_one (α β : ι →₀ ℕ) :
    hermiteDoubleProd (1 : Matrix ι ι ℝ) α β =
      if α = β then (Finsupp.multiFactorial α : ℝ) else 0 := by
  have h1 : (1 : Matrix ι ι ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  rw [h1, hermiteDoubleProd_diagonal (fun _ ↦ zero_lt_one)]
  split_ifs with h
  · have hprod : α.prod (fun (_ : ι) k ↦ (1 : ℝ)⁻¹ ^ k) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by simp
    rw [hprod, mul_one]
  · rfl

/-- **Sum-of-indices decomposition identity**: equating the two expansions of `H_{A + β}` isolates
`∂^A H_β` against the equal-order double-product sum without any extraneous derivative on
`H_{β - B}`. -/
theorem correlatedHermite_sum_corollary {S : Matrix ι ι ℝ} (hS : S.PosDef) (A β : ι →₀ ℕ) :
    (∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree < A.degree),
        ((-1 : ℝ) ^ B.degree * (Finsupp.multiChoose β B : ℝ)) •
          (MvPolynomial.correlatedHermite S⁻¹ (β - B) *
            MvPolynomial.multiPDeriv B (MvPolynomial.correlatedHermite S⁻¹ A))) +
      (-1 : ℝ) ^ A.degree •
        (∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = A.degree),
          ((Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S A B) •
            MvPolynomial.correlatedHermite S⁻¹ (β - B)) =
    (∑ P ∈ (Finset.Iic A).filter (fun P ↦ P.degree < A.degree),
        ((-1 : ℝ) ^ P.degree * (Finsupp.multiChoose A P : ℝ)) •
          (MvPolynomial.correlatedHermite S⁻¹ (A - P) *
            MvPolynomial.multiPDeriv P (MvPolynomial.correlatedHermite S⁻¹ β))) +
      (-1 : ℝ) ^ A.degree •
        MvPolynomial.multiPDeriv A (MvPolynomial.correlatedHermite S⁻¹ β) := by
  have hP : S⁻¹.IsSymm := (isSymm_inv_of_posDef hS)
  have h1 := MvPolynomial.correlatedHermite_add hP β A
  have h2 := MvPolynomial.correlatedHermite_add hP A β
  rw [add_comm β A] at h1
  have hsplit1 :
      (∑ B ∈ Finset.Iic β,
        ((-1 : ℝ) ^ B.degree * (Finsupp.multiChoose β B : ℝ)) •
          (MvPolynomial.correlatedHermite S⁻¹ (β - B) *
            MvPolynomial.multiPDeriv B (MvPolynomial.correlatedHermite S⁻¹ A))) =
      (∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree < A.degree),
        ((-1 : ℝ) ^ B.degree * (Finsupp.multiChoose β B : ℝ)) •
          (MvPolynomial.correlatedHermite S⁻¹ (β - B) *
            MvPolynomial.multiPDeriv B (MvPolynomial.correlatedHermite S⁻¹ A))) +
      (-1 : ℝ) ^ A.degree •
        (∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = A.degree),
          ((Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S A B) •
            MvPolynomial.correlatedHermite S⁻¹ (β - B)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iic β) (fun B ↦ B.degree < A.degree)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.Iic β).filter (fun B ↦ ¬ B.degree < A.degree)) (fun B ↦ B.degree = A.degree)]
    have hgt0 : ∑ B ∈ ((Finset.Iic β).filter (fun B ↦ ¬ B.degree < A.degree)).filter
        (fun B ↦ ¬ B.degree = A.degree),
        ((-1 : ℝ) ^ B.degree * (Finsupp.multiChoose β B : ℝ)) •
          (MvPolynomial.correlatedHermite S⁻¹ (β - B) *
            MvPolynomial.multiPDeriv B (MvPolynomial.correlatedHermite S⁻¹ A)) = 0 := by
      refine Finset.sum_eq_zero fun B hB ↦ ?_
      simp only [Finset.mem_filter] at hB
      rw [MvPolynomial.multiPDeriv_correlatedHermite_eq_zero_of_lt hP (by omega),
        mul_zero, smul_zero]
    rw [hgt0, add_zero, Finset.smul_sum]
    have hfilt : ((Finset.Iic β).filter (fun B ↦ ¬ B.degree < A.degree)).filter
        (fun B ↦ B.degree = A.degree) = (Finset.Iic β).filter (fun B ↦ B.degree = A.degree) := by
      ext B; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hB, _⟩, h⟩ ↦ ⟨hB, h⟩, fun ⟨hB, h⟩ ↦ ⟨⟨hB, by omega⟩, h⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hdeg : A.degree = B.degree := (Finset.mem_filter.mp hB).2.symm
    rw [multiPDeriv_correlatedHermite_eq_C_hermiteDoubleProd hS hdeg, ← hdeg,
      mul_comm _ (MvPolynomial.C _), MvPolynomial.C_mul', smul_smul, smul_smul]
    congr 1; ring
  have hsplit2 :
      (∑ P ∈ Finset.Iic A,
        ((-1 : ℝ) ^ P.degree * (Finsupp.multiChoose A P : ℝ)) •
          (MvPolynomial.correlatedHermite S⁻¹ (A - P) *
            MvPolynomial.multiPDeriv P (MvPolynomial.correlatedHermite S⁻¹ β))) =
      (∑ P ∈ (Finset.Iic A).filter (fun P ↦ P.degree < A.degree),
        ((-1 : ℝ) ^ P.degree * (Finsupp.multiChoose A P : ℝ)) •
          (MvPolynomial.correlatedHermite S⁻¹ (A - P) *
            MvPolynomial.multiPDeriv P (MvPolynomial.correlatedHermite S⁻¹ β))) +
      (-1 : ℝ) ^ A.degree •
        MvPolynomial.multiPDeriv A (MvPolynomial.correlatedHermite S⁻¹ β) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Iic A) (fun P ↦ P.degree < A.degree)]
    congr 1
    have hsing : (Finset.Iic A).filter (fun P ↦ ¬ P.degree < A.degree) = {A} := by
      ext P; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      refine ⟨fun ⟨hle, hnot⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨le_rfl, lt_irrefl _⟩⟩
      by_contra hne
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
        (fun h0 ↦ hne (le_antisymm hle (tsub_eq_zero_iff_le.mp h0)))
      have hpos : 0 < (A - P).degree := lt_of_lt_of_le
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
      rw [Finsupp.degree_tsub hle] at hpos; omega
    rw [hsing, Finset.sum_singleton, tsub_self, MvPolynomial.correlatedHermite_zero hP,
      Finsupp.multiChoose_self, Nat.cast_one, mul_one, one_mul]
  rw [← hsplit1, ← h1, h2, hsplit2]

/-- **Unconditional higher-order derivative formula** for correlated multivariate Hermite
polynomials: for all `A, β : ι →₀ ℕ`,
`∂^A H_β = ∑_{B ≤ β, |B| = |A|} choose(β, B) ⟨H_A, H_B⟩ H_{β - B}`. -/
theorem multiPDeriv_correlatedHermite {S : Matrix ι ι ℝ} (hS : S.PosDef) (A β : ι →₀ ℕ) :
    MvPolynomial.multiPDeriv A (MvPolynomial.correlatedHermite S⁻¹ β) =
      ∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = A.degree),
        ((Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S A B) •
          MvPolynomial.correlatedHermite S⁻¹ (β - B) := by
  suffices h : ∀ n : ℕ, ∀ A β : ι →₀ ℕ, A.degree = n →
      MvPolynomial.multiPDeriv A (MvPolynomial.correlatedHermite S⁻¹ β) =
        ∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = A.degree),
          ((Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S A B) •
            MvPolynomial.correlatedHermite S⁻¹ (β - B) from h A.degree A β rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A β hA
    have hcor := correlatedHermite_sum_corollary hS A β
    have hexpand : ∀ (X Y : ι →₀ ℕ),
        (∑ B ∈ (Finset.Iic X).filter (fun B ↦ B.degree < n),
          ((-1 : ℝ) ^ B.degree * (Finsupp.multiChoose X B : ℝ)) •
            (MvPolynomial.correlatedHermite S⁻¹ (X - B) *
              MvPolynomial.multiPDeriv B (MvPolynomial.correlatedHermite S⁻¹ Y))) =
        ∑ B ∈ Finset.Iic X, ∑ P ∈ Finset.Iic Y,
          if P.degree = B.degree ∧ B.degree < n then
            ((-1 : ℝ) ^ B.degree * (Finsupp.multiChoose X B : ℝ) *
              (Finsupp.multiChoose Y P : ℝ) * hermiteDoubleProd S B P) •
              (MvPolynomial.correlatedHermite S⁻¹ (X - B) *
                MvPolynomial.correlatedHermite S⁻¹ (Y - P))
          else 0 := fun X Y ↦ by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun B _ ↦ ?_
      split_ifs with hlt
      · rw [ih B.degree hlt B Y rfl, Finset.mul_sum, Finset.smul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        by_cases hdeg : P.degree = B.degree
        · rw [ite_eq_left hdeg, ite_eq_left ⟨hdeg, hlt⟩, mul_smul_comm, smul_smul]; congr 1; ring
        · rw [ite_eq_right hdeg, ite_eq_right (fun h ↦ hdeg h.1)]
      · simp [hlt]
    have hS1_eq_S2 :
        (∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree < A.degree),
          ((-1 : ℝ) ^ B.degree * (Finsupp.multiChoose β B : ℝ)) •
            (MvPolynomial.correlatedHermite S⁻¹ (β - B) *
              MvPolynomial.multiPDeriv B (MvPolynomial.correlatedHermite S⁻¹ A))) =
        (∑ P ∈ (Finset.Iic A).filter (fun P ↦ P.degree < A.degree),
          ((-1 : ℝ) ^ P.degree * (Finsupp.multiChoose A P : ℝ)) •
            (MvPolynomial.correlatedHermite S⁻¹ (A - P) *
              MvPolynomial.multiPDeriv P (MvPolynomial.correlatedHermite S⁻¹ β))) := by
      rw [hA, hexpand β A, hexpand A β, Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
      by_cases hcond : P.degree = B.degree ∧ B.degree < n
      · have hcond' : B.degree = P.degree ∧ P.degree < n := ⟨hcond.1.symm, hcond.1 ▸ hcond.2⟩
        rw [ite_eq_left hcond, ite_eq_left hcond', hcond.1, hermiteDoubleProd_comm S B P,
          mul_comm (MvPolynomial.correlatedHermite S⁻¹ (β - B))]
        congr 1; ring
      · have hcond' : ¬ (B.degree = P.degree ∧ P.degree < n) :=
          fun h ↦ hcond ⟨h.1.symm, h.1 ▸ h.2⟩
        rw [ite_eq_right hcond, ite_eq_right hcond']
    rw [hS1_eq_S2] at hcor
    exact (smul_right_injective _ (pow_ne_zero A.degree (by norm_num : (-1 : ℝ) ≠ 0))
      (add_left_cancel hcor)).symm

/-- **Two-way symmetric decomposition** (left index `α`):
`⟨H_{α + β}, H_γ⟩ = ∑_{C ≤ γ, |C| = |α|} choose(γ, C) ⟨H_α, H_C⟩ ⟨H_β, H_{γ - C}⟩`. -/
theorem hermiteDoubleProd_add_left {S : Matrix ι ι ℝ} (hS : S.PosDef) (α β γ : ι →₀ ℕ) :
    hermiteDoubleProd S (α + β) γ =
      ∑ C ∈ (Finset.Iic γ).filter (fun C ↦ C.degree = α.degree),
        (Finsupp.multiChoose γ C : ℝ) * hermiteDoubleProd S α C *
          hermiteDoubleProd S β (γ - C) := by
  rw [hermiteDoubleProd_eq_integral_multiPDeriv hS (α + β) γ, add_comm α β,
    MvPolynomial.multiPDeriv_add, multiPDeriv_correlatedHermite hS α γ, map_sum]
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp
      (∑ C ∈ (Finset.Iic γ).filter (fun C ↦ C.degree = α.degree),
        MvPolynomial.multiPDeriv β (((Finsupp.multiChoose γ C : ℝ) * hermiteDoubleProd S α C) •
          MvPolynomial.correlatedHermite S⁻¹ (γ - C)))) =
      fun x ↦ ∑ C ∈ (Finset.Iic γ).filter (fun C ↦ C.degree = α.degree),
        ((Finsupp.multiChoose γ C : ℝ) * hermiteDoubleProd S α C) *
          MvPolynomial.eval x.ofLp
            (MvPolynomial.multiPDeriv β (MvPolynomial.correlatedHermite S⁻¹ (γ - C))) := by
    ext x; rw [map_sum]
    exact Finset.sum_congr rfl fun C _ ↦ by
      rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  rw [hfun, integral_finsetSum _ (fun C _ ↦
    (integrable_eval_mvPolynomial_multivariateGaussian 0 S _).const_mul _)]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [integral_const_mul, ← hermiteDoubleProd_eq_integral_multiPDeriv hS β (γ - C)]

/-- **Two-way symmetric decomposition** (right index `β`):
`⟨H_{α + β}, H_γ⟩ = ∑_{C ≤ γ, |C| = |β|} choose(γ, C) ⟨H_β, H_C⟩ ⟨H_α, H_{γ - C}⟩`. -/
theorem hermiteDoubleProd_add_right {S : Matrix ι ι ℝ} (hS : S.PosDef) (α β γ : ι →₀ ℕ) :
    hermiteDoubleProd S (α + β) γ =
      ∑ C ∈ (Finset.Iic γ).filter (fun C ↦ C.degree = β.degree),
        (Finsupp.multiChoose γ C : ℝ) * hermiteDoubleProd S β C *
          hermiteDoubleProd S α (γ - C) := by
  rw [add_comm α β, hermiteDoubleProd_add_left hS]

/-- **General triple-sum expansion** for `⟨H_α, H_β, H_γ⟩`: expanding `∂^γ (H_α H_β)` via the
multi-index Leibniz rule and applying `multiPDeriv_correlatedHermite` to both factors. -/
theorem hermiteTripleProd_eq_triple_sum {S : Matrix ι ι ℝ} (hS : S.PosDef) (α β γ : ι →₀ ℕ) :
    hermiteTripleProd S α β γ =
      ∑ C ∈ Finset.Iic γ,
        ∑ A ∈ (Finset.Iic α).filter (fun A ↦ A.degree = C.degree),
          ∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = (γ - C).degree),
            (Finsupp.multiChoose γ C : ℝ) * (Finsupp.multiChoose α A : ℝ) *
              (Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S C A *
              hermiteDoubleProd S (γ - C) B * hermiteDoubleProd S (α - A) (β - B) := by
  have h1 : hermiteTripleProd S α β γ =
      ∫ x, MvPolynomial.eval x.ofLp
        (MvPolynomial.correlatedHermite S⁻¹ γ *
          (MvPolynomial.correlatedHermite S⁻¹ α * MvPolynomial.correlatedHermite S⁻¹ β))
        ∂(multivariateGaussian 0 S) := by
    rw [hermiteTripleProd_def]; congr 1; ext x; simp only [map_mul]; ring
  rw [h1, integral_eval_correlatedHermite_mul_multivariateGaussian hS, MvPolynomial.multiPDeriv_mul]
  have hsum1 : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp
      (∑ C ∈ Finset.Iic γ, Finsupp.multiChoose γ C •
        (MvPolynomial.multiPDeriv C (MvPolynomial.correlatedHermite S⁻¹ α) *
          MvPolynomial.multiPDeriv (γ - C) (MvPolynomial.correlatedHermite S⁻¹ β)))) =
      fun x ↦ ∑ C ∈ Finset.Iic γ, (Finsupp.multiChoose γ C : ℝ) *
        MvPolynomial.eval x.ofLp
          (MvPolynomial.multiPDeriv C (MvPolynomial.correlatedHermite S⁻¹ α) *
            MvPolynomial.multiPDeriv (γ - C) (MvPolynomial.correlatedHermite S⁻¹ β)) := by
    ext x; rw [map_sum]
    exact Finset.sum_congr rfl fun C _ ↦ by rw [nsmul_eq_mul, map_mul, map_natCast]
  rw [hsum1, integral_finsetSum _ (fun C _ ↦
    (integrable_eval_mvPolynomial_multivariateGaussian 0 S _).const_mul _)]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [integral_const_mul, multiPDeriv_correlatedHermite hS C α,
    multiPDeriv_correlatedHermite hS (γ - C) β]
  have hsum2 : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp
      ((∑ A ∈ (Finset.Iic α).filter (fun A ↦ A.degree = C.degree),
          ((Finsupp.multiChoose α A : ℝ) * hermiteDoubleProd S C A) •
            MvPolynomial.correlatedHermite S⁻¹ (α - A)) *
        (∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = (γ - C).degree),
          ((Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S (γ - C) B) •
            MvPolynomial.correlatedHermite S⁻¹ (β - B)))) =
      fun x ↦ ∑ A ∈ (Finset.Iic α).filter (fun A ↦ A.degree = C.degree),
        ∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = (γ - C).degree),
          ((Finsupp.multiChoose α A : ℝ) * hermiteDoubleProd S C A *
            ((Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S (γ - C) B)) *
            (MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ (α - A)) *
              MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ (β - B))) := by
    ext x; rw [map_mul, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]; ring
  have hint : ∀ A B : ι →₀ ℕ, Integrable (fun x : EuclideanSpace ℝ ι ↦
      ((Finsupp.multiChoose α A : ℝ) * hermiteDoubleProd S C A *
        ((Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S (γ - C) B)) *
        (MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ (α - A)) *
          MvPolynomial.eval x.ofLp (MvPolynomial.correlatedHermite S⁻¹ (β - B))))
      (multivariateGaussian 0 S) := fun A B ↦ by
    simpa only [map_mul] using (integrable_eval_mvPolynomial_multivariateGaussian 0 S
      (MvPolynomial.correlatedHermite S⁻¹ (α - A) *
        MvPolynomial.correlatedHermite S⁻¹ (β - B))).const_mul _
  rw [hsum2, integral_finsetSum _ (fun A _ ↦ integrable_finsetSum _ fun B _ ↦ hint A B),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [integral_finsetSum _ (fun B _ ↦ hint A B), Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [integral_const_mul, ← hermiteDoubleProd_def]; ring

/-- **Unconditional double-sum triple-product expansion**: for all `α, β, γ : ι →₀ ℕ`,
`⟨H_α, H_β, H_γ⟩` equals the double sum over `A ≤ α` and `B ≤ β` with `|B| = |A|`. -/
theorem hermiteTripleProd_eq_sum {S : Matrix ι ι ℝ} (hS : S.PosDef) (α β γ : ι →₀ ℕ) :
    hermiteTripleProd S α β γ =
      ∑ A ∈ Finset.Iic α, ∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = A.degree),
        (Finsupp.multiChoose α A : ℝ) * (Finsupp.multiChoose β B : ℝ) *
          hermiteDoubleProd S A B * hermiteDoubleProd S ((α - A) + (β - B)) γ := by
  have h1 : hermiteTripleProd S α β γ =
      ∫ x, MvPolynomial.eval x.ofLp
        (MvPolynomial.correlatedHermite S⁻¹ α *
          (MvPolynomial.correlatedHermite S⁻¹ β * MvPolynomial.correlatedHermite S⁻¹ γ))
        ∂(multivariateGaussian 0 S) := by
    rw [hermiteTripleProd_def]; congr 1; ext x; simp only [map_mul]; ring
  rw [h1, integral_eval_correlatedHermite_mul_multivariateGaussian hS, MvPolynomial.multiPDeriv_mul]
  have hsum1 : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp
      (∑ A ∈ Finset.Iic α, Finsupp.multiChoose α A •
        (MvPolynomial.multiPDeriv A (MvPolynomial.correlatedHermite S⁻¹ β) *
          MvPolynomial.multiPDeriv (α - A) (MvPolynomial.correlatedHermite S⁻¹ γ)))) =
      fun x ↦ ∑ A ∈ Finset.Iic α, (Finsupp.multiChoose α A : ℝ) *
        MvPolynomial.eval x.ofLp
          (MvPolynomial.multiPDeriv A (MvPolynomial.correlatedHermite S⁻¹ β) *
            MvPolynomial.multiPDeriv (α - A) (MvPolynomial.correlatedHermite S⁻¹ γ)) := by
    ext x; rw [map_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [nsmul_eq_mul, map_mul, map_natCast]
  rw [hsum1, integral_finsetSum _ (fun A _ ↦
    (integrable_eval_mvPolynomial_multivariateGaussian 0 S _).const_mul _)]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [integral_const_mul, multiPDeriv_correlatedHermite hS A β, Finset.sum_mul]
  have hsum2 : (fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval x.ofLp
      (∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = A.degree),
        ((Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S A B) •
          MvPolynomial.correlatedHermite S⁻¹ (β - B) *
            MvPolynomial.multiPDeriv (α - A) (MvPolynomial.correlatedHermite S⁻¹ γ))) =
      fun x ↦ ∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = A.degree),
        ((Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S A B) *
          MvPolynomial.eval x.ofLp
            (MvPolynomial.correlatedHermite S⁻¹ (β - B) *
              MvPolynomial.multiPDeriv (α - A) (MvPolynomial.correlatedHermite S⁻¹ γ)) := by
    ext x; rw [map_sum]
    exact Finset.sum_congr rfl fun B _ ↦ by
      rw [smul_mul_assoc, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  rw [hsum2, integral_finsetSum _ (fun B _ ↦
    (integrable_eval_mvPolynomial_multivariateGaussian 0 S _).const_mul _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [integral_const_mul, integral_eval_correlatedHermite_mul_multiPDeriv hS,
    add_comm (β - B) (α - A), ← hermiteDoubleProd_eq_integral_multiPDeriv hS]; ring

/-- Vanishing of the triple product when `|α| + |β| < |γ|`. -/
theorem hermiteTripleProd_eq_zero_of_lt {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β γ : ι →₀ ℕ} (h : α.degree + β.degree < γ.degree) :
    hermiteTripleProd S α β γ = 0 := by
  rw [hermiteTripleProd_eq_sum hS]
  refine Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun B hB ↦ ?_
  have hne : ((α - A) + (β - B)).degree ≠ γ.degree := by
    rw [map_add, Finsupp.degree_tsub (Finset.mem_Iic.mp hA),
      Finsupp.degree_tsub (Finset.mem_Iic.mp (Finset.mem_filter.mp hB).1)]; omega
  rw [hermiteDoubleProd_eq_zero_of_degree_ne hS hne, mul_zero]

/-- Three-way symmetric triangle vanishing: `⟨H_α, H_β, H_γ⟩ = 0` whenever any triangle inequality
among `|α|`, `|β|`, `|γ|` fails. -/
theorem hermiteTripleProd_eq_zero_of_triangle_fail {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β γ : ι →₀ ℕ}
    (h : α.degree + β.degree < γ.degree ∨ α.degree + γ.degree < β.degree ∨
      β.degree + γ.degree < α.degree) :
    hermiteTripleProd S α β γ = 0 := by
  rcases h with h | h | h
  · exact hermiteTripleProd_eq_zero_of_lt hS h
  · rw [hermiteTripleProd_comm_right]; exact hermiteTripleProd_eq_zero_of_lt hS h
  · rw [hermiteTripleProd_comm_left, hermiteTripleProd_comm_right]
    exact hermiteTripleProd_eq_zero_of_lt hS h

/-- Vanishing of the triple product when `|α| + |β| + |γ|` is odd. -/
theorem hermiteTripleProd_eq_zero_of_odd {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β γ : ι →₀ ℕ} (h : Odd (α.degree + β.degree + γ.degree)) :
    hermiteTripleProd S α β γ = 0 := by
  rw [hermiteTripleProd_eq_sum hS]
  refine Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun B hB ↦ ?_
  have hleA : A ≤ α := Finset.mem_Iic.mp hA
  have hleB : B ≤ β := Finset.mem_Iic.mp (Finset.mem_filter.mp hB).1
  have hdegB : B.degree = A.degree := (Finset.mem_filter.mp hB).2
  have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hleA)
  have h2 := congrArg Finsupp.degree (tsub_add_cancel_of_le hleB)
  rw [map_add] at h1 h2
  have hne : ((α - A) + (β - B)).degree ≠ γ.degree := by
    rw [map_add, Finsupp.degree_tsub hleA, Finsupp.degree_tsub hleB]; obtain ⟨m, hm⟩ := h; omega
  rw [hermiteDoubleProd_eq_zero_of_degree_ne hS hne, mul_zero]

/-- **Filtered double-sum triple-product formula** when `|α| + |β| + |γ|` is even and
`|γ| ≤ |α| + |β|`: only terms with `|A| = |B| = k := (|α| + |β| - |γ|) / 2` survive. -/
theorem hermiteTripleProd_eq_sum_of_even {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β γ : ι →₀ ℕ} (heven : Even (α.degree + β.degree + γ.degree))
    (hle : γ.degree ≤ α.degree + β.degree) :
    let k := (α.degree + β.degree - γ.degree) / 2
    hermiteTripleProd S α β γ =
      ∑ A ∈ (Finset.Iic α).filter (fun A ↦ A.degree = k),
        ∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = k),
          (Finsupp.multiChoose α A : ℝ) * (Finsupp.multiChoose β B : ℝ) *
            hermiteDoubleProd S A B * hermiteDoubleProd S ((α - A) + (β - B)) γ := by
  intro k
  rw [hermiteTripleProd_eq_sum hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hleA : A ≤ α := Finset.mem_Iic.mp hA
  have h1 := congrArg Finsupp.degree (tsub_add_cancel_of_le hleA); rw [map_add] at h1
  split_ifs with hAk
  · simp_rw [hAk]
  · refine Finset.sum_eq_zero fun B hB ↦ ?_
    have hleB : B ≤ β := Finset.mem_Iic.mp (Finset.mem_filter.mp hB).1
    have hdegB : B.degree = A.degree := (Finset.mem_filter.mp hB).2
    have h2 := congrArg Finsupp.degree (tsub_add_cancel_of_le hleB); rw [map_add] at h2
    have hne : ((α - A) + (β - B)).degree ≠ γ.degree := by
      rw [map_add, Finsupp.degree_tsub hleA, Finsupp.degree_tsub hleB]
      obtain ⟨m, hm⟩ := heven; dsimp only [k] at hAk; omega
    rw [hermiteDoubleProd_eq_zero_of_degree_ne hS hne, mul_zero]

/-- **Filtered triple-sum triple-product formula** when `|α| + |β| + |γ|` is even and the three
triangle inequalities hold: only terms with `|C| = |A| = |α| - k` and `|B| = |β| - k` survive,
where `k = (|α| + |β| - |γ|) / 2`. -/
theorem hermiteTripleProd_eq_triple_sum_of_even {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β γ : ι →₀ ℕ} (heven : Even (α.degree + β.degree + γ.degree))
    (hα : α.degree ≤ β.degree + γ.degree) (hβ : β.degree ≤ α.degree + γ.degree)
    (hγ : γ.degree ≤ α.degree + β.degree) :
    let k := (α.degree + β.degree - γ.degree) / 2
    hermiteTripleProd S α β γ =
      ∑ C ∈ (Finset.Iic γ).filter (fun C ↦ C.degree = α.degree - k),
        ∑ A ∈ (Finset.Iic α).filter (fun A ↦ A.degree = α.degree - k),
          ∑ B ∈ (Finset.Iic β).filter (fun B ↦ B.degree = β.degree - k),
            (Finsupp.multiChoose γ C : ℝ) * (Finsupp.multiChoose α A : ℝ) *
              (Finsupp.multiChoose β B : ℝ) * hermiteDoubleProd S C A *
              hermiteDoubleProd S (γ - C) B * hermiteDoubleProd S (α - A) (β - B) := by
  intro k
  rw [hermiteTripleProd_eq_triple_sum hS, Finset.sum_filter]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hleC : C ≤ γ := Finset.mem_Iic.mp hC
  have hdegC := Finsupp.degree_tsub hleC
  have hC_le : C.degree ≤ γ.degree := by
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hleC); rw [map_add] at this; omega
  obtain ⟨m, hm⟩ := heven
  split_ifs with hCk
  · have hsubC : (γ - C).degree = β.degree - k := by dsimp only [k] at hCk ⊢; omega
    simp_rw [hCk, hsubC]
  · refine Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun B hB ↦ ?_
    have hleA : A ≤ α := Finset.mem_Iic.mp (Finset.mem_filter.mp hA).1
    have hdegA : A.degree = C.degree := (Finset.mem_filter.mp hA).2
    have hleB : B ≤ β := Finset.mem_Iic.mp (Finset.mem_filter.mp hB).1
    have hdegB : B.degree = (γ - C).degree := (Finset.mem_filter.mp hB).2
    have hA_le : A.degree ≤ α.degree := by
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le hleA); rw [map_add] at this; omega
    have hB_le : B.degree ≤ β.degree := by
      have := congrArg Finsupp.degree (tsub_add_cancel_of_le hleB); rw [map_add] at this; omega
    have hne : (α - A).degree ≠ (β - B).degree := by
      rw [Finsupp.degree_tsub hleA, Finsupp.degree_tsub hleB]; dsimp only [k] at hCk; omega
    rw [hermiteDoubleProd_eq_zero_of_degree_ne hS hne, mul_zero]

/-- `k = 0` specialization: when `|α| + |β| = |γ|`, `⟨H_α, H_β, H_γ⟩ = ⟨H_{α + β}, H_γ⟩`. -/
theorem hermiteTripleProd_eq_doubleProd_of_add_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β γ : ι →₀ ℕ} (h : α.degree + β.degree = γ.degree) :
    hermiteTripleProd S α β γ = hermiteDoubleProd S (α + β) γ := by
  have hsum := hermiteTripleProd_eq_sum_of_even hS ⟨γ.degree, by omega⟩ h.symm.le
  have hk : (α.degree + β.degree - γ.degree) / 2 = 0 := by omega
  simp only [hk] at hsum
  have hfilt : ∀ δ : ι →₀ ℕ, (Finset.Iic δ).filter (fun A ↦ A.degree = 0) = {0} := fun δ ↦ by
    ext A; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
    refine ⟨fun ⟨_, h0⟩ ↦ ?_, fun h0 ↦ by subst h0; simp⟩
    ext i; by_contra hi
    have hpos : 0 < A.degree := lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi))
    omega
  rw [hsum, hfilt α, hfilt β, Finset.sum_singleton, Finset.sum_singleton,
    Finsupp.multiChoose_zero_right, Finsupp.multiChoose_zero_right,
    hermiteDoubleProd_zero_zero hS]
  simp

/-- `k = 0` sum specialization: when `|α| + |β| = |γ|`,
`⟨H_α, H_β, H_γ⟩ = ∑_{C ≤ γ, |C| = |α|} choose(γ, C) ⟨H_C, H_α⟩ ⟨H_{γ - C}, H_β⟩`. -/
theorem hermiteTripleProd_eq_sum_of_add_eq {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {α β γ : ι →₀ ℕ} (h : α.degree + β.degree = γ.degree) :
    hermiteTripleProd S α β γ =
      ∑ C ∈ (Finset.Iic γ).filter (fun C ↦ C.degree = α.degree),
        (Finsupp.multiChoose γ C : ℝ) * hermiteDoubleProd S C α *
          hermiteDoubleProd S (γ - C) β := by
  rw [hermiteTripleProd_eq_doubleProd_of_add_eq hS h, hermiteDoubleProd_add_left hS]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [hermiteDoubleProd_comm S α C, hermiteDoubleProd_comm S β (γ - C)]

private lemma finOne_single_eq (A : Fin 1 →₀ ℕ) : A = Finsupp.single 0 (A 0) :=
  Finsupp.ext fun a ↦ by fin_cases a; simp

/-- **One-dimensional triple-product formula** for general positive variance `σsq > 0`:
for `S = Matrix.of (fun _ _ : Fin 1 ↦ σsq)` and `i, j, l : ℕ`, `⟨H_i, H_j, H_l⟩` vanishes
when `i + j + l` is odd or `max (max i j) l > (i + j + l) / 2`, and otherwise equals
`(σsq⁻¹) ^ s * (i! * j! * l!) / ((s - i)! * (s - j)! * (s - l)!)` where `s = (i + j + l) / 2`. -/
theorem hermiteTripleProd_fin_one {σsq : ℝ} (hσ : 0 < σsq) (i j l : ℕ) :
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ σsq
    let s := (i + j + l) / 2
    hermiteTripleProd S (Finsupp.single 0 i) (Finsupp.single 0 j) (Finsupp.single 0 l) =
      if Even (i + j + l) ∧ max (max i j) l ≤ s then
        (σsq⁻¹) ^ s * ((i.factorial * j.factorial * l.factorial : ℕ) : ℝ) /
          (((s - i).factorial * (s - j).factorial * (s - l).factorial : ℕ) : ℝ)
      else 0 := by
  intro S s
  have hSdiag : S = Matrix.diagonal (fun _ : Fin 1 ↦ σsq) := by
    ext a b; fin_cases a; fin_cases b; simp [S]
  have hS : S.PosDef := by rw [hSdiag]; exact Matrix.posDef_diagonal_iff.mpr fun _ ↦ hσ
  by_cases hcond : Even (i + j + l) ∧ max (max i j) l ≤ s
  · rw [ite_eq_left hcond]; obtain ⟨heven, hmax⟩ := hcond
    have hsi : i ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmax
    have hsj : j ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmax
    have hsl : l ≤ s := le_trans (le_max_right _ _) hmax
    have h2s : 2 * s = i + j + l := by obtain ⟨m, hm⟩ := heven; dsimp only [s]; omega
    have hsum := hermiteTripleProd_eq_sum_of_even hS
      (by simpa using heven : Even ((Finsupp.single (0 : Fin 1) i).degree +
        (Finsupp.single (0 : Fin 1) j).degree + (Finsupp.single (0 : Fin 1) l).degree))
      (by simp only [Finsupp.degree_single]; omega)
    dsimp only at hsum
    have hk_eq : ((Finsupp.single (0 : Fin 1) i).degree +
        (Finsupp.single (0 : Fin 1) j).degree - (Finsupp.single (0 : Fin 1) l).degree) / 2 =
        s - l := by simp only [Finsupp.degree_single]; omega
    have hfilt_fin1 : ∀ m r : ℕ, r ≤ m →
        (Finset.Iic (Finsupp.single (0 : Fin 1) m)).filter (fun A ↦ A.degree = r) =
          {Finsupp.single 0 r} := fun m r hrm ↦ by
      ext A; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      refine ⟨fun ⟨_, hr⟩ ↦ ?_,
        fun h ↦ by subst h; exact ⟨fun a ↦ by fin_cases a; simp [hrm], by simp⟩⟩
      rw [finOne_single_eq A] at hr ⊢; simp only [Finsupp.degree_single] at hr; rw [hr]
    rw [hk_eq, hfilt_fin1 i (s - l) (by omega), hfilt_fin1 j (s - l) (by omega),
      Finset.sum_singleton, Finset.sum_singleton] at hsum
    have hsub_add : (Finsupp.single (0 : Fin 1) i - Finsupp.single 0 (s - l)) +
        (Finsupp.single (0 : Fin 1) j - Finsupp.single 0 (s - l)) = Finsupp.single 0 l :=
      Finsupp.ext fun a ↦ by
        fin_cases a
        change (Finsupp.single (0 : Fin 1) i 0 - Finsupp.single 0 (s - l) 0) +
          (Finsupp.single (0 : Fin 1) j 0 - Finsupp.single 0 (s - l) 0) =
          Finsupp.single (0 : Fin 1) l 0
        simp only [Finsupp.single_eq_same]; omega
    have hprod_fin1 : ∀ n : ℕ,
        (Finsupp.single (0 : Fin 1) n).prod (fun (_ : Fin 1) k ↦ (σsq⁻¹) ^ k) = (σsq⁻¹) ^ n :=
      fun n ↦ Finsupp.prod_single_index (pow_zero _)
    rw [hsum, hsub_add, Finsupp.multiChoose_single, Finsupp.multiChoose_single,
      Finsupp.single_eq_same, Finsupp.single_eq_same, hSdiag,
      hermiteDoubleProd_diagonal (fun _ ↦ hσ), hermiteDoubleProd_diagonal (fun _ ↦ hσ),
      ite_eq_left rfl, ite_eq_left rfl, Finsupp.multiFactorial_single,
      Finsupp.multiFactorial_single, hprod_fin1, hprod_fin1]
    have hci : (i.choose (s - l) : ℝ) * ((s - l).factorial : ℝ) * ((s - j).factorial : ℝ) =
        (i.factorial : ℝ) := by
      exact_mod_cast ((show i - (s - l) = s - j by omega) ▸
        Nat.choose_mul_factorial_mul_factorial (show s - l ≤ i by omega))
    have hcj : (j.choose (s - l) : ℝ) * ((s - l).factorial : ℝ) * ((s - i).factorial : ℝ) =
        (j.factorial : ℝ) := by
      exact_mod_cast ((show j - (s - l) = s - i by omega) ▸
        Nat.choose_mul_factorial_mul_factorial (show s - l ≤ j by omega))
    have hden_ne :
        (((s - i).factorial * (s - j).factorial * (s - l).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.factorial_pos _)).ne'
    have hpow : (σsq⁻¹) ^ (s - l) * (σsq⁻¹) ^ l = (σsq⁻¹) ^ s := by
      rw [← pow_add, Nat.sub_add_cancel hsl]
    rw [eq_div_iff hden_ne]; push_cast
    calc (i.choose (s - l) : ℝ) * (j.choose (s - l) : ℝ) *
          ((s - l).factorial * (σsq⁻¹) ^ (s - l)) * (l.factorial * (σsq⁻¹) ^ l) *
          ((s - i).factorial * (s - j).factorial * (s - l).factorial)
        = ((i.choose (s - l) : ℝ) * (s - l).factorial * (s - j).factorial) *
          ((j.choose (s - l) : ℝ) * (s - l).factorial * (s - i).factorial) *
          l.factorial * ((σsq⁻¹) ^ (s - l) * (σsq⁻¹) ^ l) := by ring
      _ = (σsq⁻¹) ^ s * (i.factorial * j.factorial * l.factorial) := by
          rw [hci, hcj, hpow]; ring
  · rw [ite_eq_right hcond]
    by_cases heven : Even (i + j + l)
    · have hlt : s < max (max i j) l := not_le.mp fun hle ↦ hcond ⟨heven, hle⟩
      have h2s : 2 * s = i + j + l := by obtain ⟨m, hm⟩ := heven; dsimp only [s]; omega
      exact hermiteTripleProd_eq_zero_of_triangle_fail hS (by
        simp only [Finsupp.degree_single]; omega)
    · exact hermiteTripleProd_eq_zero_of_odd hS (by
        simp only [Finsupp.degree_single]; exact Nat.not_even_iff_odd.mp heven)

/-- **Standard univariate triple-product formula** (`σsq = 1`, `S = 1`):
`E[He_i(Z) He_j(Z) He_l(Z)] = (i! * j! * l!) / ((s - i)! * (s - j)! * (s - l)!)` when
`i + j + l = 2 s` and `max (max i j) l ≤ s`, and `0` otherwise. -/
theorem hermiteTripleProd_fin_one_one (i j l : ℕ) :
    let s := (i + j + l) / 2
    hermiteTripleProd (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (Finsupp.single 0 i) (Finsupp.single 0 j) (Finsupp.single 0 l) =
      if Even (i + j + l) ∧ max (max i j) l ≤ s then
        ((i.factorial * j.factorial * l.factorial : ℕ) : ℝ) /
          (((s - i).factorial * (s - j).factorial * (s - l).factorial : ℕ) : ℝ)
      else 0 := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of fun _ _ ↦ (1 : ℝ) := by
    ext a b; fin_cases a; fin_cases b; simp
  rw [h1]; simpa using hermiteTripleProd_fin_one zero_lt_one i j l

end MomentsAndProducts

/-! ### Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` correlated Gaussian witness: for `S = [[1, 1/2], [1/2, 1]]`,
`⟨H_{e_0}, H_{e_1}⟩ = S⁻¹ 0 1 = -2/3 ≠ 0`, witnessing that full orthogonality fails within
fixed total order for correlated Gaussians. -/
theorem hermiteDoubleProd_correlated_finTwo_ne_zero :
    let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
    S.PosDef ∧
      hermiteDoubleProd S (Finsupp.single 0 1) (Finsupp.single 1 1) = -(2 / 3 : ℝ) ∧
      hermiteDoubleProd S (Finsupp.single 0 1) (Finsupp.single 1 1) ≠ 0 := by
  intro S
  have hS : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [S], fun x hx ↦ ?_⟩
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    have hq : star x ⬝ᵥ S *ᵥ x = (x 0 + x 1 / 2) ^ 2 + 3 / 4 * (x 1) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, S, Matrix.of_apply]
      norm_num; ring
    rw [hq]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := hne.resolve_right (not_not.mpr hx1)
      rw [hx1]; simp only [zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]; positivity
    · positivity
  let T : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (4 / 3 : ℝ) else -(2 / 3 : ℝ)
  have hST : S * T = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, T, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv : S⁻¹ = T := by
    have hdet : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
    calc S⁻¹ = S⁻¹ * (S * T) := by rw [hST, Matrix.mul_one]
      _ = (S⁻¹ * S) * T := (Matrix.mul_assoc _ _ _).symm
      _ = T := by rw [Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]
  have hval : hermiteDoubleProd S (Finsupp.single 0 1) (Finsupp.single 1 1) = -(2 / 3 : ℝ) := by
    rw [hermiteDoubleProd_single_single hS, hinv]; simp [T]
  exact ⟨hS, hval, by rw [hval]; norm_num⟩

/-- Concrete `Fin 1` non-unit variance witness for the double product: at `S = [2]`,
`⟨H_1, H_1⟩ = 1/2 ≠ 1`, witnessing the precision-scaling factor `(σsq⁻¹)^n`. -/
theorem hermiteDoubleProd_finOne_two_ne_one :
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
    hermiteDoubleProd S (Finsupp.single 0 1) (Finsupp.single 0 1) = (1 / 2 : ℝ) ∧
      hermiteDoubleProd S (Finsupp.single 0 1) (Finsupp.single 0 1) ≠ 1 := by
  intro S
  have hSdiag : S = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    ext a b; fin_cases a; fin_cases b; simp [S]
  have hval : hermiteDoubleProd S (Finsupp.single 0 1) (Finsupp.single 0 1) = (1 / 2 : ℝ) := by
    rw [hSdiag, hermiteDoubleProd_diagonal (fun _ ↦ by norm_num : ∀ _ : Fin 1, (0 : ℝ) < 2)]
    simp [Finsupp.prod_single_index]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Concrete `Fin 1` non-unit variance witness for the triple product: at `S = [2]`,
`⟨H_1, H_1, H_0⟩ = 1/2 ≠ 1`, witnessing the precision-scaling factor `(σsq⁻¹)^s`. -/
theorem hermiteTripleProd_finOne_two_ne_one :
    let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (2 : ℝ)
    hermiteTripleProd S (Finsupp.single 0 1) (Finsupp.single 0 1) (Finsupp.single 0 0) =
        (1 / 2 : ℝ) ∧
      hermiteTripleProd S (Finsupp.single 0 1) (Finsupp.single 0 1) (Finsupp.single 0 0) ≠ 1 := by
  intro S
  have hval :
      hermiteTripleProd S (Finsupp.single 0 1) (Finsupp.single 0 1) (Finsupp.single 0 0) =
        (1 / 2 : ℝ) := by
    have h := hermiteTripleProd_fin_one (by norm_num : (0 : ℝ) < 2) 1 1 0
    have hcond : Even (1 + 1 + 0) ∧ max (max 1 1) 0 ≤ (1 + 1 + 0) / 2 := ⟨⟨1, rfl⟩, by decide⟩
    rw [h, ite_eq_left hcond]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Witnesses

end ProbabilityTheory
