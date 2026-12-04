module

public import PaperLib.NumericalAnalysis.Spectral.PeriodicHomogenization.LippmannSchwinger

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 1D Layered Laminate Homogenization and Perturbed Lippmann–Schwinger Bounds

Reusable periodic homogenization infrastructure extending
`PaperLib.NumericalAnalysis.Spectral.PeriodicHomogenization`, proved under standard Lean axioms:

1. **Exact 1D layered laminate Green collapse and two-phase closed-form homogenization
   (`PaperLib.NumericalAnalysis.IsLayeredX1`, `PaperLib.NumericalAnalysis.greenAxis1`,
   `PaperLib.NumericalAnalysis.discreteGreenOp2D_layeredX1`,
   `PaperLib.NumericalAnalysis.laminateVoigt2D`)**:
   proves that on any 1D-layered polarization field invariant in `x₂`, `discreteGreenOp2D`
   collapses to pointwise contraction with `greenAxis1` on `τ - ⟨τ⟩`; establishes that the
   analytical Reuss–Voigt strain field is an exact fixed point yielding `laminateVoigt2D`, and
   proves one-iteration exact collapse at volume fraction `θ = 1 / 2` with arithmetic-mean
   reference parameters.
2. **Perturbed Lippmann–Schwinger error-floor bound
   (`PaperLib.NumericalAnalysis.perturbedLippmannSchwinger_error_bound`,
   `PaperLib.NumericalAnalysis.perturbedLippmannSchwinger_error_floor`)**:
   proves the discrete $L^2$ error bound with additive step noise `η` via Minkowski's inequality.

## Main definitions

- `PaperLib.NumericalAnalysis.IsLayeredX1`, `PaperLib.NumericalAnalysis.greenAxis1`,
  `PaperLib.NumericalAnalysis.twoPhaseLaminateC`,
  `PaperLib.NumericalAnalysis.phaseOneFraction`, `PaperLib.NumericalAnalysis.laminateVoigt2D`,
  `PaperLib.NumericalAnalysis.laminateStrainField`.
- `PaperLib.NumericalAnalysis.perturbedLippmannSchwingerIter`.

## Main results

- `PaperLib.NumericalAnalysis.applyMatrix_greenAxis1`,
  `PaperLib.NumericalAnalysis.discreteGreenOp2D_layeredX1`,
  `PaperLib.NumericalAnalysis.fieldMean_laminateStrainField`,
  `PaperLib.NumericalAnalysis.lippmannSchwingerStep_laminateStrainField`,
  `PaperLib.NumericalAnalysis.homogenizedStiffnessMatrix_laminateStrainField`,
  `PaperLib.NumericalAnalysis.lippmannSchwingerIter_twoPhaseLaminate_one_step`.
- `PaperLib.NumericalAnalysis.sqrt_fieldNormSq_add_le`,
  `PaperLib.NumericalAnalysis.perturbedLippmannSchwinger_error_bound`,
  `PaperLib.NumericalAnalysis.perturbedLippmannSchwinger_error_floor`.

## References

- V. V. Jikov, S. M. Kozlov, and O. A. Oleinik, *Homogenization of Differential Operators and
  Integral Functionals*, Springer-Verlag, Berlin, 1994, `doi:10.1007/978-3-642-84659-5`.
- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic
  Structures*, AMS Chelsea Publishing, 2011, `doi:10.1090/chel/374`.
- H. Moulinec and P. Suquet, *A numerical method for computing the overall response of nonlinear
  composites with complex microstructure*, Comput. Methods Appl. Mech. Engrg. 157 (1998), 69–94,
  `doi:10.1016/s0045-7825(97)00218-1`.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace PaperLib.NumericalAnalysis

/-! ### 1. Exact 1D Layered Laminate Green Collapse and Two-Phase Homogenization -/

private lemma unitaryDFT2D_mulVec_iter (N₁ N₂ : ℕ) (w : Fin N₁ × Fin N₂ → ℂ) (q : Fin N₁ × Fin N₂) :
    (Matrix.unitaryDFT2D N₁ N₂ *ᵥ w) q =
      (Matrix.unitaryDFT1D N₁ *ᵥ
        (fun j₁ ↦ (Matrix.unitaryDFT1D N₂ *ᵥ (fun j₂ ↦ w (j₁, j₂))) q.2)) q.1 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.unitaryDFT2D_apply, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

section LayeredLaminateExact

/-- 1D-layered field along the `x₁`-axis: independent of the transverse coordinate `x₂`. -/
def IsLayeredX1 {α : Type*} {N₁ N₂ : ℕ} (f : Fin N₁ × Fin N₂ → α) : Prop :=
  ∀ p₁ : Fin N₁, ∀ p₂ q₂ : Fin N₂, f (p₁, p₂) = f (p₁, q₂)

theorem isLayeredX1_def {α : Type*} {N₁ N₂ : ℕ} (f : Fin N₁ × Fin N₂ → α) :
    IsLayeredX1 f = ∀ p₁ : Fin N₁, ∀ p₂ q₂ : Fin N₂, f (p₁, p₂) = f (p₁, q₂) := by rfl

theorem isLayeredX1_iff {α : Type*} {N₁ N₂ : ℕ} (f : Fin N₁ × Fin N₂ → α) :
    IsLayeredX1 f ↔ ∀ p₁ : Fin N₁, ∀ p₂ q₂ : Fin N₂, f (p₁, p₂) = f (p₁, q₂) := Iff.rfl

/-- Constant rank-1 Green tensor along `e₁ = ![1, 0]`:
`greenAxis1 lam0 mu0 = greenSymbol (d := 2) (lam0 + mu0) mu0 ![1, 0]`. -/
noncomputable def greenAxis1 (lam0 mu0 : ℝ) : Elasticity.FourthOrderTensor (Fin 2) :=
  Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![1, 0]

theorem greenAxis1_def (lam0 mu0 : ℝ) :
    greenAxis1 lam0 mu0 = Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![1, 0] := by rfl

/-- Explicit `2 × 2` matrix action of `greenAxis1 lam0 mu0` on any matrix `A`. -/
theorem applyMatrix_greenAxis1 {lam0 mu0 : ℝ} (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0)
    (A : Matrix (Fin 2) (Fin 2) ℝ) :
    Elasticity.applyMatrix (greenAxis1 lam0 mu0) A =
      Matrix.of ![![A 0 0 / (lam0 + 2 * mu0), (A 0 1 + A 1 0) / (4 * mu0)],
                  ![(A 0 1 + A 1 0) / (4 * mu0), 0]] := by
  have he1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have h4mu : 4 * mu0 ≠ 0 := mul_ne_zero (by norm_num) hmu
  have hden' : lam0 + mu0 * 2 ≠ 0 := by rwa [mul_comm]
  have hdot : dotProduct (![1, 0] : Fin 2 → ℝ) ![1, 0] = 1 := by simp [dotProduct, Fin.sum_univ_two]
  have h0 : (![1, 0] : Fin 2 → ℝ) 0 = 1 := rfl
  have h1 : (![1, 0] : Fin 2 → ℝ) 1 = 0 := rfl
  ext i j; simp only [greenAxis1_def, Elasticity.applyMatrix_apply, Fin.sum_univ_two]
  rw [greenSymbol2D_eq_lame_formula hmu hden he1 _ _ 0 0,
    greenSymbol2D_eq_lame_formula hmu hden he1 _ _ 0 1,
    greenSymbol2D_eq_lame_formula hmu hden he1 _ _ 1 0,
    greenSymbol2D_eq_lame_formula hmu hden he1 _ _ 1 1, hdot]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, ite_false, zero_ne_one, one_ne_zero,
      h0, h1, mul_zero, mul_one, add_zero, zero_add, zero_sub]
  · field_simp [hden]; ring
  · field_simp [h4mu]; ring
  · field_simp [h4mu]; ring
  · rw [zero_div]; ring

private lemma greenSymbol_axis1_eq {lam0 mu0 : ℝ} (hmu : mu0 ≠ 0) (hden : lam0 + 2 * mu0 ≠ 0)
    {ξ₁ : ℝ} (hξ : ξ₁ ≠ 0) :
    Elasticity.greenSymbol (d := 2) (lam0 + mu0) mu0 ![ξ₁, 0] = greenAxis1 lam0 mu0 := by
  have he1 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hξ_ne : (![ξ₁, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ hξ (congrFun h 0)
  have hden' : lam0 + mu0 * 2 ≠ 0 := by rwa [mul_comm]
  have hdot1 : dotProduct (![1, 0] : Fin 2 → ℝ) ![1, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_two]
  have hdot2 : dotProduct (![ξ₁, 0] : Fin 2 → ℝ) ![ξ₁, 0] = ξ₁ ^ 2 := by
    simp [dotProduct, Fin.sum_univ_two, sq]
  have h0 : (![1, 0] : Fin 2 → ℝ) 0 = 1 := rfl; have h1 : (![1, 0] : Fin 2 → ℝ) 1 = 0 := rfl
  have hx0 : (![ξ₁, 0] : Fin 2 → ℝ) 0 = ξ₁ := rfl
  have hx1 : (![ξ₁, 0] : Fin 2 → ℝ) 1 = 0 := rfl
  have hξ2 : ξ₁ ^ 2 ≠ 0 := pow_ne_zero 2 hξ
  ext a b c d
  rw [greenAxis1_def, greenSymbol2D_eq_lame_formula hmu hden hξ_ne,
    greenSymbol2D_eq_lame_formula hmu hden he1, hdot1, hdot2]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp only [Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      ite_true, ite_false, zero_ne_one, one_ne_zero, h0, h1, hx0, hx1,
      mul_zero, zero_mul, one_mul, mul_one, add_zero, zero_add, sub_zero, zero_div] <;>
    field_simp [hmu, hden, hden', hξ, hξ2]

private lemma sum_unitaryDFT1D_eq_zero {N : ℕ} [NeZero N] {k : Fin N} (hk : k ≠ 0) :
    ∑ j : Fin N, Matrix.unitaryDFT1D N k j = 0 := by
  have hmul : (Matrix.unitaryDFT1D N * (Matrix.unitaryDFT1D N)ᴴ) k 0 = 0 := by
    rw [Matrix.unitaryDFT1D_mul_conjTranspose, Matrix.one_apply_ne hk]
  have hsqrt_ne : (Real.sqrt N : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne')
  have h0 : ∀ j : Fin N, star (Matrix.unitaryDFT1D N 0 j) = (Real.sqrt N : ℂ)⁻¹ :=
    fun j ↦ by simp [Matrix.unitaryDFT1D_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, h0, ← Finset.sum_mul,
    mul_eq_zero, hsqrt_ne, or_false] at hmul; exact hmul

private lemma dftField2D_layeredX1_eq_zero {N₁ N₂ : ℕ} [NeZero N₂]
    {τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ} (hτ : IsLayeredX1 τ)
    {k : Fin N₁ × Fin N₂} (hk₂ : k.2 ≠ 0) :
    dftField2D (fun q ↦ (τ q).map Complex.ofReal) k = 0 := by
  ext i j; simp only [dftField2D_apply, Matrix.zero_apply]; rw [unitaryDFT2D_mulVec_iter]
  have hinner : (fun j₁ ↦ (Matrix.unitaryDFT1D N₂ *ᵥ
      (fun j₂ ↦ ((τ (j₁, j₂)).map Complex.ofReal) i j)) k.2) = 0 := by
    ext j₁; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    have heq : ∑ j₂ : Fin N₂, Matrix.unitaryDFT1D N₂ k.2 j₂ * (τ (j₁, j₂) i j : ℂ) =
        (∑ j₂ : Fin N₂, Matrix.unitaryDFT1D N₂ k.2 j₂) * (τ (j₁, 0) i j : ℂ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j₂ _ ↦ by rw [hτ j₁ j₂ 0]
    rw [heq, sum_unitaryDFT1D_eq_zero hk₂, zero_mul]
  rw [hinner, Matrix.mulVec_zero, Pi.zero_apply]

private lemma dftField2D_const_eq_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (A : Matrix (Fin 2) (Fin 2) ℝ) {k : Fin N₁ × Fin N₂} (hk : k ≠ (0, 0)) :
    dftField2D (fun _ : Fin N₁ × Fin N₂ ↦ A.map Complex.ofReal) k = 0 := by
  ext i j
  simp only [dftField2D_apply, Matrix.zero_apply, Matrix.mulVec, dotProduct,
    Matrix.unitaryDFT2D_apply, Fintype.sum_prod_type, Matrix.map_apply]
  have hfac : ∑ p₁ : Fin N₁, ∑ p₂ : Fin N₂,
      Matrix.unitaryDFT1D N₁ k.1 p₁ * Matrix.unitaryDFT1D N₂ k.2 p₂ * (A i j : ℂ) =
      (∑ p₁ : Fin N₁, Matrix.unitaryDFT1D N₁ k.1 p₁) *
        (∑ p₂ : Fin N₂, Matrix.unitaryDFT1D N₂ k.2 p₂) * (A i j : ℂ) := by
    calc _ = ∑ p₁ : Fin N₁, Matrix.unitaryDFT1D N₁ k.1 p₁ *
          (∑ p₂ : Fin N₂, Matrix.unitaryDFT1D N₂ k.2 p₂ * (A i j : ℂ)) :=
        Finset.sum_congr rfl fun p₁ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p₂ _ ↦ by ring
      _ = ∑ p₁ : Fin N₁, Matrix.unitaryDFT1D N₁ k.1 p₁ *
          ((∑ p₂ : Fin N₂, Matrix.unitaryDFT1D N₂ k.2 p₂) * (A i j : ℂ)) :=
        Finset.sum_congr rfl fun p₁ _ ↦ by rw [Finset.sum_mul]
      _ = _ := by rw [← Finset.sum_mul, mul_assoc]
  rw [hfac]
  by_cases hk₁ : k.1 = 0
  · rw [sum_unitaryDFT1D_eq_zero (fun h ↦ hk (Prod.ext hk₁ h)), mul_zero, zero_mul]
  · rw [sum_unitaryDFT1D_eq_zero hk₁, zero_mul, zero_mul]

private lemma dftField2D_applyMatrix_real {N₁ N₂ : ℕ} (G : Elasticity.FourthOrderTensor (Fin 2))
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) (k : Fin N₁ × Fin N₂) :
    dftField2D (fun q ↦ (Elasticity.applyMatrix G (τ q)).map Complex.ofReal) k =
      Elasticity.applyMatrixComplex G (dftField2D (fun q ↦ (τ q).map Complex.ofReal) k) := by
  ext i j; simp only [dftField2D_apply, Matrix.map_apply, Elasticity.applyMatrix_apply,
    Elasticity.applyMatrixComplex_apply, Matrix.mulVec, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun q _ ↦ by ring

private lemma dftField2D_sub_real {N₁ N₂ : ℕ}
    (τ₁ τ₂ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) (k : Fin N₁ × Fin N₂) :
    dftField2D (fun q ↦ (τ₁ q - τ₂ q).map Complex.ofReal) k =
      dftField2D (fun q ↦ (τ₁ q).map Complex.ofReal) k -
        dftField2D (fun q ↦ (τ₂ q).map Complex.ofReal) k := by
  ext i j; simp only [dftField2D_apply, Matrix.sub_apply, Matrix.map_apply, Complex.ofReal_sub,
    Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

private lemma dftField2D_sub_mean_zero_zero {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    dftField2D (fun q ↦ (τ q - fieldMean τ).map Complex.ofReal) (0, 0) = 0 := by
  ext i j
  simp only [dftField2D_apply, Matrix.zero_apply, Matrix.mulVec, dotProduct,
    Matrix.unitaryDFT2D_apply, Matrix.unitaryDFT1D_apply, Fin.val_zero, Nat.cast_zero, mul_zero,
    zero_mul, zero_div, neg_zero, Complex.exp_zero, mul_one, Matrix.map_apply, Matrix.sub_apply,
    Complex.ofReal_sub]
  have hsum : ∑ q : Fin N₁ × Fin N₂, ((τ q i j : ℂ) - (fieldMean τ i j : ℂ)) = 0 := by
    have hm : fieldMean τ i j = ((N₁ : ℝ) * (N₂ : ℝ))⁻¹ * ∑ p : Fin N₁ × Fin N₂, τ p i j := by
      simp [fieldMean_def, Matrix.sum_apply]
    have hN1 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₁)
    have hN2 : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₂)
    exact_mod_cast (show ∑ q : Fin N₁ × Fin N₂, (τ q i j - fieldMean τ i j) = 0 by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, hm, Nat.cast_mul]; field_simp [hN1, hN2]; ring)
  rw [← Finset.mul_sum, hsum, mul_zero]

/-- **Exact 1D Laminate Green Collapse**: on `Fin N₁ × Fin N₂` (`N₁, N₂ ≥ 1`) with `L₁ ≠ 0`,
`mu0 ≠ 0`, `lam0 + 2 * mu0 ≠ 0`, if `IsLayeredX1 τ`, then
`discreteGreenOp2D L₁ L₂ lam0 mu0 τ p` equals
`applyMatrix (greenAxis1 lam0 mu0) (τ p - fieldMean τ)`. -/
theorem discreteGreenOp2D_layeredX1 {L₁ L₂ lam0 mu0 : ℝ} (hL₁ : L₁ ≠ 0) (hmu : mu0 ≠ 0)
    (hden : lam0 + 2 * mu0 ≠ 0) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {τ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ} (hτ : IsLayeredX1 τ)
    (p : Fin N₁ × Fin N₂) :
    discreteGreenOp2D L₁ L₂ lam0 mu0 τ p =
      Elasticity.applyMatrix (greenAxis1 lam0 mu0) (τ p - fieldMean τ) := by
  set rhs : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun q ↦ Elasticity.applyMatrix (greenAxis1 lam0 mu0) (τ q - fieldMean τ)
  have hrhs_lay : IsLayeredX1 rhs := fun p₁ p₂ q₂ ↦ by dsimp only [rhs]; rw [hτ p₁ p₂ q₂]
  have hdft_eq : ∀ k : Fin N₁ × Fin N₂,
      Elasticity.applyMatrixComplex (greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k)
          (dftField2D (fun q ↦ (τ q).map Complex.ofReal) k) =
        dftField2D (fun q ↦ (rhs q).map Complex.ofReal) k := by
    intro k; by_cases hk₂ : k.2 = 0
    · by_cases hk₁ : k.1 = 0
      · have hk0 : k = (0, 0) := Prod.ext hk₁ hk₂
        rw [hk0, greenSymbolDFT2D_zero, show Elasticity.applyMatrixComplex
            (0 : Elasticity.FourthOrderTensor (Fin 2))
            (dftField2D (fun q ↦ (τ q).map Complex.ofReal) (0, 0)) = 0 by
          ext i j; simp [Elasticity.applyMatrixComplex_apply]]
        dsimp only [rhs]; rw [dftField2D_applyMatrix_real, dftField2D_sub_mean_zero_zero]
        ext i j; simp [Elasticity.applyMatrixComplex_apply]
      · have hξ : dftFreq1D L₁ N₁ k.1 ≠ 0 := (dftFreq1D_eq_zero_iff hL₁ N₁ k.1).not.mpr hk₁
        have hvec : dftFreq2D L₁ L₂ N₁ N₂ k = ![dftFreq1D L₁ N₁ k.1, 0] := by
          ext i; fin_cases i <;> simp [hk₂]
        have hk₂_zero : 2 * k.2.val ≠ N₂ := by
          rw [hk₂, Fin.val_zero, mul_zero]; exact NeZero.ne' N₂
        have hG : greenSymbolDFT2D L₁ L₂ lam0 mu0 N₁ N₂ k = greenAxis1 lam0 mu0 := by
          by_cases hnyq : 2 * k.1.val = N₁
          · rw [greenSymbolDFT2D_def, neg_eq_self_of_two_mul_eq hnyq, show -k.2 = k.2 by simp [hk₂],
              ← two_smul ℝ, smul_smul]; norm_num; rw [hvec, greenSymbol_axis1_eq hmu hden hξ]
          · rw [greenSymbolDFT2D_eq_greenSymbol L₁ L₂ lam0 mu0 (Or.inl ⟨hnyq, hk₂_zero⟩),
              hvec, greenSymbol_axis1_eq hmu hden hξ]
        rw [hG]; dsimp only [rhs]; rw [dftField2D_applyMatrix_real, dftField2D_sub_real,
          dftField2D_const_eq_zero (fieldMean τ) (fun h ↦ hk₁ (congrArg Prod.fst h)), sub_zero]
    · rw [dftField2D_layeredX1_eq_zero hτ hk₂, dftField2D_layeredX1_eq_zero hrhs_lay hk₂]
      ext i j; simp [Elasticity.applyMatrixComplex_apply]
  have hidft : discreteGreenOp2DComplex L₁ L₂ lam0 mu0 (fun q ↦ (τ q).map Complex.ofReal) p =
      (rhs p).map Complex.ofReal := by
    rw [discreteGreenOp2DComplex_def]
    calc _ = idftField2D (dftField2D (fun q ↦ (rhs q).map Complex.ofReal)) p := by
            congr 1; exact funext hdft_eq
      _ = _ := congrFun (idftField2D_dftField2D _) p
  ext i j; rw [discreteGreenOp2D_apply, hidft, Matrix.map_apply, Complex.ofReal_re]

/-- Two-phase 1D-layered stiffness field along `x₁`. -/
noncomputable def twoPhaseLaminateC (lam1 mu1 lam2 mu2 : ℝ) {N₁ N₂ : ℕ}
    (phase1 : Fin N₁ → Bool) : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2) :=
  fun p ↦ if phase1 p.1 then hooke2D lam1 mu1 else hooke2D lam2 mu2

theorem twoPhaseLaminateC_def (lam1 mu1 lam2 mu2 : ℝ) {N₁ N₂ : ℕ} (phase1 : Fin N₁ → Bool) :
    twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1 =
      fun p ↦ if phase1 p.1 then hooke2D lam1 mu1 else hooke2D lam2 mu2 := by rfl

/-- Volume fraction `θ` of phase 1 cells in `phase1 : Fin N₁ → Bool`. -/
noncomputable def phaseOneFraction {N₁ : ℕ} (phase1 : Fin N₁ → Bool) : ℝ :=
  ((Finset.univ.filter fun p₁ : Fin N₁ ↦ phase1 p₁ = true).card : ℝ) / (N₁ : ℝ)

theorem phaseOneFraction_def {N₁ : ℕ} (phase1 : Fin N₁ → Bool) :
    phaseOneFraction phase1 =
      ((Finset.univ.filter fun p₁ : Fin N₁ ↦ phase1 p₁ = true).card : ℝ) / (N₁ : ℝ) := by rfl

/-- Analytical `3 × 3` Voigt effective stiffness matrix of a 2D two-phase isotropic laminate. -/
noncomputable def laminateVoigt2D (lam1 mu1 lam2 mu2 θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let M1 := lam1 + 2 * mu1; let M2 := lam2 + 2 * mu2
  let c11 := (θ / M1 + (1 - θ) / M2)⁻¹
  let c12 := c11 * (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2))
  let c22 := θ * M1 + (1 - θ) * M2 - θ * (1 - θ) * (lam1 - lam2) ^ 2 / ((1 - θ) * M1 + θ * M2)
  let c66 := (θ / mu1 + (1 - θ) / mu2)⁻¹
  Elasticity.orthotropicVoigt2D c11 c22 c12 c66

theorem laminateVoigt2D_def (lam1 mu1 lam2 mu2 θ : ℝ) :
    laminateVoigt2D lam1 mu1 lam2 mu2 θ =
      let M1 := lam1 + 2 * mu1; let M2 := lam2 + 2 * mu2
      let c11 := (θ / M1 + (1 - θ) / M2)⁻¹
      let c12 := c11 * (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2))
      let c22 := θ * M1 + (1 - θ) * M2 -
        θ * (1 - θ) * (lam1 - lam2) ^ 2 / ((1 - θ) * M1 + θ * M2)
      let c66 := (θ / mu1 + (1 - θ) / mu2)⁻¹
      Elasticity.orthotropicVoigt2D c11 c22 c12 c66 := by rfl

/-- Exact analytical Reuss–Voigt local strain field in a 1D two-phase laminate under `E₀`. -/
noncomputable def laminateStrainField (lam1 mu1 lam2 mu2 : ℝ) {N₁ N₂ : ℕ}
    (phase1 : Fin N₁ → Bool) (E₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ :=
  let θ := phaseOneFraction phase1; let V := laminateVoigt2D lam1 mu1 lam2 mu2 θ
  let σ11 := V 0 0 * E₀ 0 0 + V 0 1 * E₀ 1 1; let σ12 := V 2 2 * ((E₀ 0 1 + E₀ 1 0) / 2)
  fun p ↦ if phase1 p.1 then
    Matrix.of ![![(σ11 - lam1 * E₀ 1 1) / (lam1 + 2 * mu1), σ12 / mu1], ![σ12 / mu1, E₀ 1 1]]
  else
    Matrix.of ![![(σ11 - lam2 * E₀ 1 1) / (lam2 + 2 * mu2), σ12 / mu2], ![σ12 / mu2, E₀ 1 1]]

theorem laminateStrainField_def (lam1 mu1 lam2 mu2 : ℝ) {N₁ N₂ : ℕ}
    (phase1 : Fin N₁ → Bool) (E₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    laminateStrainField lam1 mu1 lam2 mu2 (N₂ := N₂) phase1 E₀ =
      let θ := phaseOneFraction phase1
      let V := laminateVoigt2D lam1 mu1 lam2 mu2 θ
      let σ11 := V 0 0 * E₀ 0 0 + V 0 1 * E₀ 1 1
      let σ12 := V 2 2 * ((E₀ 0 1 + E₀ 1 0) / 2)
      fun p ↦ if phase1 p.1 then
        Matrix.of ![![(σ11 - lam1 * E₀ 1 1) / (lam1 + 2 * mu1), σ12 / mu1],
          ![σ12 / mu1, E₀ 1 1]]
      else
        Matrix.of ![![(σ11 - lam2 * E₀ 1 1) / (lam2 + 2 * mu2), σ12 / mu2],
          ![σ12 / mu2, E₀ 1 1]] := by rfl

private lemma phaseOneFraction_sum_split {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (phase1 : Fin N₁ → Bool) (v1 v2 : Matrix (Fin 2) (Fin 2) ℝ) :
    fieldMean (fun p : Fin N₁ × Fin N₂ ↦ if phase1 p.1 then v1 else v2) =
      phaseOneFraction phase1 • v1 + (1 - phaseOneFraction phase1) • v2 := by
  set S1 := Finset.univ.filter fun p₁ : Fin N₁ ↦ phase1 p₁ = true
  set S2 := Finset.univ.filter fun p₁ : Fin N₁ ↦ phase1 p₁ = false
  have hcard : S1.card + S2.card = N₁ := by
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h1] at h2; cases h2
    have hunion : S1 ∪ S2 = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2]
      cases phase1 x <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hN1 : (N₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₁)
  have hN2 : (N₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N₂)
  have hθ2 : 1 - phaseOneFraction phase1 = (S2.card : ℝ) / (N₁ : ℝ) := by
    rw [phaseOneFraction_def]
    have hc : (S1.card : ℝ) + (S2.card : ℝ) = (N₁ : ℝ) := by exact_mod_cast hcard
    field_simp [hN1]; linarith
  ext i j
  simp only [fieldMean_def, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hsum_ite : (∑ p₁ : Fin N₁, ∑ _p₂ : Fin N₂, (if phase1 p₁ then v1 else v2)) i j =
      (N₂ : ℝ) * ((S1.card : ℝ) * v1 i j + (S2.card : ℝ) * v2 i j) := by
    simp only [Matrix.sum_apply]
    have hinner : ∀ p₁ : Fin N₁, (∑ _p₂ : Fin N₂, (if phase1 p₁ then v1 else v2) i j) =
        (N₂ : ℝ) * (if phase1 p₁ then v1 i j else v2 i j) := fun p₁ ↦ by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; split_ifs <;> rfl
    simp_rw [hinner, ← Finset.mul_sum, Finset.sum_ite]
    have hc1 : (Finset.univ.filter fun x : Fin N₁ ↦ phase1 x = true) = S1 := rfl
    have hc2 : (Finset.univ.filter fun x : Fin N₁ ↦ ¬ phase1 x = true) = S2 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true, S2]
    rw [Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
  rw [hsum_ite, hθ2, phaseOneFraction_def]; dsimp only [S1, S2]; field_simp [hN1, hN2]

private lemma laminate_denom_ne_zero {M1 M2 θ : ℝ} (hM1 : M1 ≠ 0) (hM2 : M2 ≠ 0)
    (hInvM : θ / M1 + (1 - θ) / M2 ≠ 0) : (1 - θ) * M1 + θ * M2 ≠ 0 := fun h ↦ hInvM <| by
  rw [show θ / M1 + (1 - θ) / M2 = ((1 - θ) * M1 + θ * M2) / (M1 * M2) by
    field_simp [hM1, hM2]; ring, h, zero_div]

private lemma laminate_voigt_entries (lam1 mu1 lam2 mu2 θ : ℝ) :
    laminateVoigt2D lam1 mu1 lam2 mu2 θ 0 0 =
        (θ / (lam1 + 2 * mu1) + (1 - θ) / (lam2 + 2 * mu2))⁻¹ ∧
      laminateVoigt2D lam1 mu1 lam2 mu2 θ 0 1 =
        (θ / (lam1 + 2 * mu1) + (1 - θ) / (lam2 + 2 * mu2))⁻¹ *
          (θ * (lam1 / (lam1 + 2 * mu1)) + (1 - θ) * (lam2 / (lam2 + 2 * mu2))) ∧
      laminateVoigt2D lam1 mu1 lam2 mu2 θ 1 1 =
        θ * (lam1 + 2 * mu1) + (1 - θ) * (lam2 + 2 * mu2) -
          θ * (1 - θ) * (lam1 - lam2) ^ 2 /
            ((1 - θ) * (lam1 + 2 * mu1) + θ * (lam2 + 2 * mu2)) ∧
      laminateVoigt2D lam1 mu1 lam2 mu2 θ 2 2 = (θ / mu1 + (1 - θ) / mu2)⁻¹ := by
  simp [laminateVoigt2D_def, Elasticity.orthotropicVoigt2D_def]

/-- Spatial mean of `laminateStrainField` equals `E₀` whenever `E₀.IsSymm`. -/
theorem fieldMean_laminateStrainField {lam1 mu1 lam2 mu2 : ℝ} (hmu1 : mu1 ≠ 0) (hmu2 : mu2 ≠ 0)
    (hM1 : lam1 + 2 * mu1 ≠ 0) (hM2 : lam2 + 2 * mu2 ≠ 0) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (phase1 : Fin N₁ → Bool)
    (hInvM : phaseOneFraction phase1 / (lam1 + 2 * mu1) +
      (1 - phaseOneFraction phase1) / (lam2 + 2 * mu2) ≠ 0)
    (hInvMu : phaseOneFraction phase1 / mu1 + (1 - phaseOneFraction phase1) / mu2 ≠ 0)
    {E₀ : Matrix (Fin 2) (Fin 2) ℝ} (hE₀ : E₀.IsSymm) :
    fieldMean (N₁ := N₁) (N₂ := N₂) (laminateStrainField lam1 mu1 lam2 mu2 phase1 E₀) = E₀ := by
  set θ := phaseOneFraction phase1; set M1 := lam1 + 2 * mu1; set M2 := lam2 + 2 * mu2
  set D := (1 - θ) * M1 + θ * M2; set Dmu := (1 - θ) * mu1 + θ * mu2
  set σ11 := (θ / M1 + (1 - θ) / M2)⁻¹ * E₀ 0 0 +
    (θ / M1 + (1 - θ) / M2)⁻¹ * (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * E₀ 1 1
  set σ12 := (θ / mu1 + (1 - θ) / mu2)⁻¹ * ((E₀ 0 1 + E₀ 1 0) / 2)
  rcases laminate_voigt_entries lam1 mu1 lam2 mu2 θ with ⟨hv00, hv01, _, hv22⟩
  have heq : laminateStrainField lam1 mu1 lam2 mu2 (N₂ := N₂) phase1 E₀ =
      fun p ↦ if phase1 p.1 then
        Matrix.of ![![(σ11 - lam1 * E₀ 1 1) / M1, σ12 / mu1], ![σ12 / mu1, E₀ 1 1]]
      else
        Matrix.of ![![(σ11 - lam2 * E₀ 1 1) / M2, σ12 / mu2], ![σ12 / mu2, E₀ 1 1]] := by
    funext p; dsimp only [laminateStrainField]; rw [hv00, hv01, hv22]
  rw [heq, phaseOneFraction_sum_split]
  have hsym : E₀ 1 0 = E₀ 0 1 := hE₀.apply 0 1
  have hDM : D ≠ 0 := laminate_denom_ne_zero hM1 hM2 hInvM
  have hDmu : Dmu ≠ 0 := laminate_denom_ne_zero hmu1 hmu2 hInvMu
  have hInvM_eq : (θ / M1 + (1 - θ) / M2)⁻¹ = M1 * M2 / D := by
    rw [show θ / M1 + (1 - θ) / M2 = D / (M1 * M2) by
      dsimp only [D]; field_simp [hM1, hM2]; ring, inv_div]
  have hInvMu_eq : (θ / mu1 + (1 - θ) / mu2)⁻¹ = mu1 * mu2 / Dmu := by
    rw [show θ / mu1 + (1 - θ) / mu2 = Dmu / (mu1 * mu2) by
      dsimp only [Dmu]; field_simp [hmu1, hmu2]; ring, inv_div]
  have hσ11_D : σ11 * D =
      M1 * M2 * E₀ 0 0 + (θ * lam1 * M2 + (1 - θ) * lam2 * M1) * E₀ 1 1 := by
    dsimp only [σ11]; rw [hInvM_eq]
    have hlam : (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * (M1 * M2) =
        θ * lam1 * M2 + (1 - θ) * lam2 * M1 := by
      calc (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * (M1 * M2)
          = θ * (lam1 / M1 * M1) * M2 + (1 - θ) * (lam2 / M2 * M2) * M1 := by ring
        _ = θ * lam1 * M2 + (1 - θ) * lam2 * M1 := by
            rw [div_mul_cancel₀ _ hM1, div_mul_cancel₀ _ hM2]
    calc (M1 * M2 / D * E₀ 0 0 +
          M1 * M2 / D * (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * E₀ 1 1) * D
        = (M1 * M2 / D * D) * E₀ 0 0 +
          (M1 * M2 / D * D) * (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * E₀ 1 1 := by ring
      _ = M1 * M2 * E₀ 0 0 +
          (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * (M1 * M2) * E₀ 1 1 := by
          rw [div_mul_cancel₀ _ hDM]; ring
      _ = _ := by rw [hlam]
  have h00 : θ * ((σ11 - lam1 * E₀ 1 1) / M1) + (1 - θ) * ((σ11 - lam2 * E₀ 1 1) / M2) =
      E₀ 0 0 := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hM1 hM2) hDM)
    calc (θ * ((σ11 - lam1 * E₀ 1 1) / M1) + (1 - θ) * ((σ11 - lam2 * E₀ 1 1) / M2)) *
          (M1 * M2 * D)
        = θ * M2 * ((σ11 - lam1 * E₀ 1 1) / M1 * M1) * D +
          (1 - θ) * M1 * ((σ11 - lam2 * E₀ 1 1) / M2 * M2) * D := by ring
      _ = θ * M2 * (σ11 * D - lam1 * E₀ 1 1 * D) +
          (1 - θ) * M1 * (σ11 * D - lam2 * E₀ 1 1 * D) := by
          rw [div_mul_cancel₀ _ hM1, div_mul_cancel₀ _ hM2]; ring
      _ = E₀ 0 0 * (M1 * M2 * D) := by rw [hσ11_D]; dsimp only [D]; ring
  have h01 : θ * (σ12 / mu1) + (1 - θ) * (σ12 / mu2) = E₀ 0 1 := by
    have hσ12_D : σ12 * Dmu = mu1 * mu2 * E₀ 0 1 := by
      dsimp only [σ12]; rw [hsym, hInvMu_eq]
      calc mu1 * mu2 / Dmu * ((E₀ 0 1 + E₀ 0 1) / 2) * Dmu
          = (mu1 * mu2 / Dmu * Dmu) * E₀ 0 1 := by ring
        _ = mu1 * mu2 * E₀ 0 1 := by rw [div_mul_cancel₀ _ hDmu]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hmu1 hmu2) hDmu)
    calc (θ * (σ12 / mu1) + (1 - θ) * (σ12 / mu2)) * (mu1 * mu2 * Dmu)
        = θ * mu2 * (σ12 / mu1 * mu1) * Dmu +
          (1 - θ) * mu1 * (σ12 / mu2 * mu2) * Dmu := by ring
      _ = (θ * mu2 + (1 - θ) * mu1) * (σ12 * Dmu) := by
          rw [div_mul_cancel₀ _ hmu1, div_mul_cancel₀ _ hmu2]; ring
      _ = E₀ 0 1 * (mu1 * mu2 * Dmu) := by rw [hσ12_D]; dsimp only [Dmu]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact h00
  · exact h01
  · exact h01.trans hsym.symm
  · ring

private lemma applyMatrix_hooke2D_laminate_cell {lam mu σ11 σ12 e11 : ℝ}
    (hmu : mu ≠ 0) (hM : lam + 2 * mu ≠ 0) :
    Elasticity.applyMatrix (hooke2D lam mu)
        (Matrix.of ![![(σ11 - lam * e11) / (lam + 2 * mu), σ12 / mu], ![σ12 / mu, e11]]) =
      Matrix.of ![![σ11, 2 * σ12],
        ![2 * σ12, lam * ((σ11 - lam * e11) / (lam + 2 * mu)) + (lam + 2 * mu) * e11]] := by
  set ε : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(σ11 - lam * e11) / (lam + 2 * mu), σ12 / mu], ![σ12 / mu, e11]]
  have hsym : ε.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ε, Matrix.transpose_apply, Matrix.of_apply]
  rw [applyMatrix_hooke2D_of_isSymm lam mu hsym]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [ε, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, ite_false,
      zero_ne_one, one_ne_zero]
  · calc lam * ((σ11 - lam * e11) / (lam + 2 * mu) + e11) * 1 +
          2 * mu * ((σ11 - lam * e11) / (lam + 2 * mu))
        = (lam + 2 * mu) * ((σ11 - lam * e11) / (lam + 2 * mu)) + lam * e11 := by ring
      _ = σ11 := by rw [mul_div_cancel₀ _ hM]; ring
  · calc lam * ((σ11 - lam * e11) / (lam + 2 * mu) + e11) * 0 + 2 * mu * (σ12 / mu)
        = 2 * (mu * (σ12 / mu)) := by ring
      _ = 2 * σ12 := by rw [mul_div_cancel₀ _ hmu]
  · calc lam * ((σ11 - lam * e11) / (lam + 2 * mu) + e11) * 0 + 2 * mu * (σ12 / mu)
        = 2 * (mu * (σ12 / mu)) := by ring
      _ = 2 * σ12 := by rw [mul_div_cancel₀ _ hmu]
  · ring

private lemma applyMatrix_twoPhaseLaminateC_laminateStrainField
    {lam1 mu1 lam2 mu2 : ℝ} (hmu1 : mu1 ≠ 0) (hmu2 : mu2 ≠ 0)
    (hM1 : lam1 + 2 * mu1 ≠ 0) (hM2 : lam2 + 2 * mu2 ≠ 0)
    {N₁ N₂ : ℕ} (phase1 : Fin N₁ → Bool) (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (p : Fin N₁ × Fin N₂) :
    let V := laminateVoigt2D lam1 mu1 lam2 mu2 (phaseOneFraction phase1)
    let σ11 := V 0 0 * E₀ 0 0 + V 0 1 * E₀ 1 1
    let σ12 := V 2 2 * ((E₀ 0 1 + E₀ 1 0) / 2)
    Elasticity.applyMatrix (twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1 p)
        (laminateStrainField lam1 mu1 lam2 mu2 (N₂ := N₂) phase1 E₀ p) =
      Matrix.of ![![σ11, 2 * σ12], ![2 * σ12,
        if phase1 p.1 then
          lam1 * ((σ11 - lam1 * E₀ 1 1) / (lam1 + 2 * mu1)) + (lam1 + 2 * mu1) * E₀ 1 1
        else
          lam2 * ((σ11 - lam2 * E₀ 1 1) / (lam2 + 2 * mu2)) + (lam2 + 2 * mu2) * E₀ 1 1]] := by
  intro V σ11 σ12
  dsimp only [twoPhaseLaminateC, laminateStrainField]
  cases hp : phase1 p.1 <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · exact applyMatrix_hooke2D_laminate_cell hmu2 hM2
  · exact applyMatrix_hooke2D_laminate_cell hmu1 hM1

/-- **Exact Fixed-Point Theorem for 1D Two-Phase Laminate**: on any grid `Fin N₁ × Fin N₂`
(`N₁, N₂ ≥ 1`) with `L₁ ≠ 0`, `mu0 ≠ 0`, `lam0 + 2 * mu0 ≠ 0`, `laminateStrainField` is an
exact fixed point of `lippmannSchwingerStep`. -/
theorem lippmannSchwingerStep_laminateStrainField {L₁ L₂ lam0 mu0 lam1 mu1 lam2 mu2 : ℝ}
    (hL₁ : L₁ ≠ 0) (hmu0 : mu0 ≠ 0) (hden0 : lam0 + 2 * mu0 ≠ 0)
    (hmu1 : mu1 ≠ 0) (hmu2 : mu2 ≠ 0) (hM1 : lam1 + 2 * mu1 ≠ 0) (hM2 : lam2 + 2 * mu2 ≠ 0)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (phase1 : Fin N₁ → Bool)
    (hInvM : phaseOneFraction phase1 / (lam1 + 2 * mu1) +
      (1 - phaseOneFraction phase1) / (lam2 + 2 * mu2) ≠ 0)
    (hInvMu : phaseOneFraction phase1 / mu1 + (1 - phaseOneFraction phase1) / mu2 ≠ 0)
    {E₀ : Matrix (Fin 2) (Fin 2) ℝ} (hE₀ : E₀.IsSymm) :
    lippmannSchwingerStep L₁ L₂ lam0 mu0 (twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1) E₀
        (laminateStrainField lam1 mu1 lam2 mu2 phase1 E₀) =
      laminateStrainField lam1 mu1 lam2 mu2 phase1 E₀ := by
  set ε := laminateStrainField lam1 mu1 lam2 mu2 (N₂ := N₂) phase1 E₀
  set C := twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1
  set τ := polarizationField lam0 mu0 C ε
  have hε_mean := fieldMean_laminateStrainField (N₂ := N₂) hmu1 hmu2 hM1 hM2 phase1 hInvM hInvMu hE₀
  have hτ_lay : IsLayeredX1 τ := fun p₁ p₂ q₂ ↦ by
    dsimp only [τ, C, twoPhaseLaminateC, ε, laminateStrainField]
    rw [polarizationField_apply, polarizationField_apply]; cases phase1 p₁ <;> rfl
  have hG_lay : discreteGreenOp2D L₁ L₂ lam0 mu0 τ =
      fun p ↦ Elasticity.applyMatrix (greenAxis1 lam0 mu0) (τ p - fieldMean τ) :=
    funext fun p ↦ discreteGreenOp2D_layeredX1 hL₁ hmu0 hden0 hτ_lay p
  set V := laminateVoigt2D lam1 mu1 lam2 mu2 (phaseOneFraction phase1)
  set σ11 := V 0 0 * E₀ 0 0 + V 0 1 * E₀ 1 1; set σ12 := V 2 2 * ((E₀ 0 1 + E₀ 1 0) / 2)
  have hσ_eq : ∀ p, Elasticity.applyMatrix (C p) (ε p) = Matrix.of ![![σ11, 2 * σ12], ![2 * σ12,
      if phase1 p.1 then lam1 * ((σ11 - lam1 * E₀ 1 1) / (lam1 + 2 * mu1)) +
        (lam1 + 2 * mu1) * E₀ 1 1 else lam2 * ((σ11 - lam2 * E₀ 1 1) / (lam2 + 2 * mu2)) +
        (lam2 + 2 * mu2) * E₀ 1 1]] :=
    fun p ↦
      applyMatrix_twoPhaseLaminateC_laminateStrainField hmu1 hmu2 hM1 hM2 (N₂ := N₂) phase1 E₀ p
  have hmean_comm : fieldMean (fun q ↦ Elasticity.applyMatrix (hooke2D lam0 mu0) (ε q)) =
      Elasticity.applyMatrix (hooke2D lam0 mu0) E₀ := by
    rw [← hε_mean]; ext a b
    simp only [fieldMean_def, Elasticity.applyMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hmean_const : ∀ (i j : Fin 2) (c : ℝ),
      (∀ q, Elasticity.applyMatrix (C q) (ε q) i j = c) →
      fieldMean (fun q ↦ Elasticity.applyMatrix (C q) (ε q)) i j = c := fun i j c hq ↦ by
    have hn : (N₁ : ℝ) * (N₂ : ℝ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N₁)) (Nat.cast_ne_zero.mpr (NeZero.ne N₂))
    simp only [fieldMean_def, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, hq,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  have hτ_eq : τ = (fun q ↦ Elasticity.applyMatrix (C q) (ε q)) -
      fun q ↦ Elasticity.applyMatrix (hooke2D lam0 mu0) (ε q) := by
    ext q i j; simp only [τ, polarizationField_apply, Pi.sub_apply, Matrix.sub_apply,
      Elasticity.applyMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have hτ_mean : fieldMean τ =
      fieldMean (fun q ↦ Elasticity.applyMatrix (C q) (ε q)) -
        Elasticity.applyMatrix (hooke2D lam0 mu0) E₀ := by
    rw [hτ_eq, fieldMean_sub, hmean_comm]
  have hC_unif : ∀ (i j : Fin 2) (c : ℝ), (∀ q, Elasticity.applyMatrix (C q) (ε q) i j = c) →
      ∀ p, (τ p - fieldMean τ) i j =
        -(Elasticity.applyMatrix (hooke2D lam0 mu0) (ε p - E₀)) i j := fun i j c hq p ↦ by
    change (τ p) i j - (fieldMean τ) i j =
      -(Elasticity.applyMatrix (hooke2D lam0 mu0) (ε p - E₀)) i j
    rw [hτ_mean, hτ_eq]
    simp only [Pi.sub_apply, Matrix.sub_apply, hmean_const i j c hq, hq p,
      Elasticity.applyMatrix_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have hτ_00 := hC_unif 0 0 σ11 fun q ↦ by simpa using congrFun (congrFun (hσ_eq q) 0) 0
  have hτ_01 := hC_unif 0 1 (2 * σ12) fun q ↦ by simpa using congrFun (congrFun (hσ_eq q) 0) 1
  have hτ_10 := hC_unif 1 0 (2 * σ12) fun q ↦ by simpa using congrFun (congrFun (hσ_eq q) 1) 0
  have hε_sym : ∀ p, (ε p).IsSymm := fun p ↦ by
    dsimp only [ε, laminateStrainField]
    split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp
  have hε22 : ∀ p, ε p 1 1 = E₀ 1 1 := fun p ↦ by
    dsimp only [ε, laminateStrainField]; split_ifs <;> rfl
  have h4mu0 : 4 * mu0 ≠ 0 := mul_ne_zero (by norm_num) hmu0
  ext p i j; rw [lippmannSchwingerStep_apply, hG_lay]; dsimp only
  rw [applyMatrix_greenAxis1 hmu0 hden0]
  have hdiff_sym : (ε p - E₀).IsSymm := (hε_sym p).sub hE₀
  have hdiff_hooke : Elasticity.applyMatrix (hooke2D lam0 mu0) (ε p - E₀) =
      (lam0 * (ε p 0 0 - E₀ 0 0)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu0) • (ε p - E₀) := by
    rw [applyMatrix_hooke2D_of_isSymm lam0 mu0 hdiff_sym]
    have htr : (ε p - E₀).trace = ε p 0 0 - E₀ 0 0 := by
      simp [Matrix.trace, Fin.sum_univ_two, Matrix.sub_apply, hε22 p]
    rw [htr]
  have hεs := (hε_sym p).apply 0 1; have hEs := hE₀.apply 0 1
  rw [Matrix.sub_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [hτ_00 p, hdiff_hooke]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sub_apply,
      smul_eq_mul, ite_true, mul_one]
    calc E₀ 0 0 - -(lam0 * (ε p 0 0 - E₀ 0 0) + 2 * mu0 * (ε p 0 0 - E₀ 0 0)) / (lam0 + 2 * mu0)
        = E₀ 0 0 + ((lam0 + 2 * mu0) * (ε p 0 0 - E₀ 0 0)) / (lam0 + 2 * mu0) := by ring
      _ = E₀ 0 0 + (ε p 0 0 - E₀ 0 0) := by rw [mul_div_cancel_left₀ _ hden0]
      _ = ε p 0 0 := by ring
  · rw [hτ_01 p, hτ_10 p, hdiff_hooke]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sub_apply,
      smul_eq_mul, zero_ne_one, one_ne_zero, ite_false, mul_zero, zero_add, hεs, hEs]
    calc E₀ 0 1 - (-(2 * mu0 * (ε p 0 1 - E₀ 0 1)) + -(2 * mu0 * (ε p 0 1 - E₀ 0 1))) / (4 * mu0)
        = E₀ 0 1 + (4 * mu0 * (ε p 0 1 - E₀ 0 1)) / (4 * mu0) := by ring
      _ = E₀ 0 1 + (ε p 0 1 - E₀ 0 1) := by rw [mul_div_cancel_left₀ _ h4mu0]
      _ = ε p 0 1 := by ring
  · rw [hτ_01 p, hτ_10 p, hdiff_hooke]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sub_apply,
      smul_eq_mul, zero_ne_one, one_ne_zero, ite_false, mul_zero, zero_add, hεs, hEs]
    calc E₀ 0 1 - (-(2 * mu0 * (ε p 0 1 - E₀ 0 1)) + -(2 * mu0 * (ε p 0 1 - E₀ 0 1))) / (4 * mu0)
        = E₀ 0 1 + (4 * mu0 * (ε p 0 1 - E₀ 0 1)) / (4 * mu0) := by ring
      _ = E₀ 0 1 + (ε p 0 1 - E₀ 0 1) := by rw [mul_div_cancel_left₀ _ h4mu0]
      _ = ε p 0 1 := by ring
  · rw [sub_zero, hε22 p]

/-- **Exact Closed-Form Laminate Homogenized Stiffness**: evaluating `homogenizedStiffnessMatrix`
at `laminateStrainField` recovers `laminateVoigt2D lam1 mu1 lam2 mu2 θ`. -/
theorem homogenizedStiffnessMatrix_laminateStrainField {lam1 mu1 lam2 mu2 : ℝ}
    (hmu1 : mu1 ≠ 0) (hmu2 : mu2 ≠ 0) (hM1 : lam1 + 2 * mu1 ≠ 0) (hM2 : lam2 + 2 * mu2 ≠ 0)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (phase1 : Fin N₁ → Bool)
    (hInvM : phaseOneFraction phase1 / (lam1 + 2 * mu1) +
      (1 - phaseOneFraction phase1) / (lam2 + 2 * mu2) ≠ 0) :
    homogenizedStiffnessMatrix (N₁ := N₁) (N₂ := N₂)
        (twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1)
        (fun b ↦ laminateStrainField lam1 mu1 lam2 mu2 phase1 (unitMacroStrain2D b)) =
      laminateVoigt2D lam1 mu1 lam2 mu2 (phaseOneFraction phase1) := by
  set θ := phaseOneFraction phase1; set M1 := lam1 + 2 * mu1; set M2 := lam2 + 2 * mu2
  set D := (1 - θ) * M1 + θ * M2
  have hD : D ≠ 0 := laminate_denom_ne_zero hM1 hM2 hInvM
  have hInvM_eq : (θ / M1 + (1 - θ) / M2)⁻¹ = M1 * M2 / D := by
    rw [show θ / M1 + (1 - θ) / M2 = D / (M1 * M2) by
      dsimp only [D]; field_simp [hM1, hM2]; ring, inv_div]
  rcases laminate_voigt_entries lam1 mu1 lam2 mu2 θ with ⟨hv00, hv01, hv11, hv22⟩
  set V := laminateVoigt2D lam1 mu1 lam2 mu2 θ
  have hV02 : V 0 2 = 0 := by
    simp [V, laminateVoigt2D_def, Elasticity.orthotropicVoigt2D_def]
  have hV10 : V 1 0 = V 0 1 := by
    simp [V, laminateVoigt2D_def, Elasticity.orthotropicVoigt2D_def]
  have hV12 : V 1 2 = 0 := by
    simp [V, laminateVoigt2D_def, Elasticity.orthotropicVoigt2D_def]
  have hV20 : V 2 0 = 0 := by
    simp [V, laminateVoigt2D_def, Elasticity.orthotropicVoigt2D_def]
  have hV21 : V 2 1 = 0 := by
    simp [V, laminateVoigt2D_def, Elasticity.orthotropicVoigt2D_def]
  have hV01_D : V 0 1 * D = θ * lam1 * M2 + (1 - θ) * lam2 * M1 := by
    rw [hv01]; change (θ / M1 + (1 - θ) / M2)⁻¹ * (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * D = _
    rw [hInvM_eq]
    have hlam : (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * (M1 * M2) =
        θ * lam1 * M2 + (1 - θ) * lam2 * M1 := by
      calc _ = θ * (lam1 / M1 * M1) * M2 + (1 - θ) * (lam2 / M2 * M2) * M1 := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hM1, div_mul_cancel₀ _ hM2]
    calc M1 * M2 / D * (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * D
        = (M1 * M2 / D * D) * (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) := by ring
      _ = (θ * (lam1 / M1) + (1 - θ) * (lam2 / M2)) * (M1 * M2) := by
          rw [div_mul_cancel₀ _ hD]; ring
      _ = _ := hlam
  have h10_id : θ * (lam1 * (V 0 0 / M1)) + (1 - θ) * (lam2 * (V 0 0 / M2)) = V 0 1 := by
    rw [hv00, hv01]; ring
  have h11_id : θ * (lam1 * ((V 0 1 - lam1) / M1) + M1) +
      (1 - θ) * (lam2 * ((V 0 1 - lam2) / M2) + M2) = V 1 1 := by
    rw [hv11]
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hM1 hM2) hD)
    have hsub : (θ * M1 + (1 - θ) * M2 - θ * (1 - θ) * (lam1 - lam2) ^ 2 / D) * (M1 * M2 * D) =
        (θ * M1 + (1 - θ) * M2) * (M1 * M2 * D) - θ * (1 - θ) * (lam1 - lam2) ^ 2 * (M1 * M2) := by
      rw [sub_mul]; congr 1
      calc _ = (θ * (1 - θ) * (lam1 - lam2) ^ 2 / D * D) * (M1 * M2) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hD]
    calc (θ * (lam1 * ((V 0 1 - lam1) / M1) + M1) +
          (1 - θ) * (lam2 * ((V 0 1 - lam2) / M2) + M2)) * (M1 * M2 * D)
        = θ * lam1 * M2 * ((V 0 1 - lam1) / M1 * M1) * D +
          (1 - θ) * lam2 * M1 * ((V 0 1 - lam2) / M2 * M2) * D +
          (θ * M1 + (1 - θ) * M2) * (M1 * M2 * D) := by ring
      _ = θ * lam1 * M2 * (V 0 1 * D - lam1 * D) +
          (1 - θ) * lam2 * M1 * (V 0 1 * D - lam2 * D) +
          (θ * M1 + (1 - θ) * M2) * (M1 * M2 * D) := by
          rw [div_mul_cancel₀ _ hM1, div_mul_cancel₀ _ hM2]; ring
      _ = (θ * M1 + (1 - θ) * M2) * (M1 * M2 * D) -
          θ * (1 - θ) * (lam1 - lam2) ^ 2 * (M1 * M2) := by
          rw [hV01_D]; dsimp only [D, M1, M2]; ring
      _ = _ := hsub.symm
  have hsplit : ∀ b, (fun p : Fin N₁ × Fin N₂ ↦
      Elasticity.applyMatrix (twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1 p)
        (laminateStrainField lam1 mu1 lam2 mu2 phase1 (unitMacroStrain2D b) p)) =
      fun p ↦
        let E := unitMacroStrain2D b
        let s11 := V 0 0 * E 0 0 + V 0 1 * E 1 1; let s12 := V 2 2 * ((E 0 1 + E 1 0) / 2)
        if phase1 p.1 then Matrix.of ![![s11, 2 * s12], ![2 * s12,
          lam1 * ((s11 - lam1 * E 1 1) / M1) + M1 * E 1 1]]
        else Matrix.of ![![s11, 2 * s12], ![2 * s12,
          lam2 * ((s11 - lam2 * E 1 1) / M2) + M2 * E 1 1]] := fun b ↦ by
    funext p; rw [applyMatrix_twoPhaseLaminateC_laminateStrainField hmu1 hmu2 hM1 hM2]
    dsimp only [V, θ, M1, M2]; by_cases hp : phase1 p.1 <;> simp [hp]
  ext a b; rw [homogenizedStiffnessMatrix_def, Matrix.of_apply, homogenizedStress_def]
  rw [hsplit b, phaseOneFraction_sum_split, show phaseOneFraction phase1 = θ from rfl]
  fin_cases a <;> fin_cases b <;>
    simp only [Elasticity.voigtStress2_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      unitMacroStrain2D_def, Elasticity.ofVoigtStrain2_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num
  · ring
  · ring
  · rw [hV02]
  · exact h10_id.trans hV10.symm
  · exact h11_id
  · rw [hV12]
  · rw [hV20]
  · rw [hV21]
  · ring

private lemma laminate_step_one_00 {lamA muA lamB muB e00 e11 : ℝ}
    (hMA : lamA + 2 * muA ≠ 0) (hS : (lamA + 2 * muA) + (lamB + 2 * muB) ≠ 0) :
    let MA := lamA + 2 * muA; let MB := lamB + 2 * muB
    e00 - (((MA - MB) / 2) * e00 + ((lamA - lamB) / 2) * e11) / ((MA + MB) / 2) =
      ((2 * MA * MB / (MA + MB) * e00 +
        (lamA * MB + lamB * MA) / (MA + MB) * e11) - lamA * e11) / MA := by
  intro MA MB
  apply mul_right_cancel₀ (mul_ne_zero hMA hS)
  have hrhs : ((2 * MA * MB / (MA + MB) * e00 + (lamA * MB + lamB * MA) / (MA + MB) * e11) -
        lamA * e11) / MA * (MA * (MA + MB)) =
      (2 * MA * MB) * e00 + (lamA * MB + lamB * MA) * e11 - lamA * e11 * (MA + MB) := by
    calc _ = ((2 * MA * MB / (MA + MB) * e00 + (lamA * MB + lamB * MA) / (MA + MB) * e11 -
            lamA * e11) / MA * MA) * (MA + MB) := by ring
      _ = ((2 * MA * MB / (MA + MB) * (MA + MB)) * e00 +
            ((lamA * MB + lamB * MA) / (MA + MB) * (MA + MB)) * e11 -
            lamA * e11 * (MA + MB)) := by rw [div_mul_cancel₀ _ hMA]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hS, div_mul_cancel₀ _ hS]
  have hlhs : (e00 - (((MA - MB) / 2) * e00 + ((lamA - lamB) / 2) * e11) / ((MA + MB) / 2)) *
        (MA * (MA + MB)) =
      e00 * MA * (MA + MB) - MA * ((MA - MB) * e00 + (lamA - lamB) * e11) := by
    calc _ = e00 * MA * (MA + MB) -
            2 * MA * ((((MA - MB) / 2) * e00 + ((lamA - lamB) / 2) * e11) /
              ((MA + MB) / 2) * ((MA + MB) / 2)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (div_ne_zero hS two_ne_zero)]; ring
  rw [hlhs, hrhs]; dsimp only [MA, MB]; ring

private lemma laminate_step_one_01 {muA muB e01 e10 : ℝ}
    (hsym : e10 = e01) (hmuA : muA ≠ 0) (hSmu : muA + muB ≠ 0) :
    e01 - ((muA - muB) * e01 + (muA - muB) * e01) / (2 * (muA + muB)) =
      (2 * muA * muB / (muA + muB) * ((e01 + e10) / 2)) / muA := by
  apply mul_right_cancel₀ (mul_ne_zero hmuA hSmu)
  have hdiv : ((muA - muB) * e01 + (muA - muB) * e01) / (2 * (muA + muB)) =
      ((muA - muB) * e01) / (muA + muB) := by
    rw [show (muA - muB) * e01 + (muA - muB) * e01 = 2 * ((muA - muB) * e01) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  have hlhs : (e01 - ((muA - muB) * e01 + (muA - muB) * e01) / (2 * (muA + muB))) *
        (muA * (muA + muB)) =
      e01 * muA * (muA + muB) - muA * ((muA - muB) * e01) := by
    rw [hdiv]
    calc _ = e01 * muA * (muA + muB) -
            muA * (((muA - muB) * e01) / (muA + muB) * (muA + muB)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hSmu]
  have hrhs : (2 * muA * muB / (muA + muB) * ((e01 + e10) / 2)) / muA * (muA * (muA + muB)) =
      2 * muA * muB * e01 := by
    rw [hsym]
    calc _ = ((2 * muA * muB / (muA + muB) * ((e01 + e01) / 2)) / muA * muA) *
            (muA + muB) := by ring
      _ = (2 * muA * muB / (muA + muB) * (muA + muB)) * e01 := by
            rw [div_mul_cancel₀ _ hmuA]; ring
      _ = _ := by rw [div_mul_cancel₀ _ hSmu]
  rw [hlhs, hrhs]; ring

/-- **One-Iteration Exact Collapse Theorem for Equal-Fraction 1D Two-Phase Laminates**:
when `θ = 1 / 2` and reference parameters equal arithmetic means, one Lippmann–Schwinger step
from `fun _ ↦ E₀` (symmetric `E₀`) collapses exactly to `laminateStrainField`. -/
theorem lippmannSchwingerIter_twoPhaseLaminate_one_step {L₁ L₂ lam1 mu1 lam2 mu2 : ℝ}
    (hL₁ : L₁ ≠ 0) (hmu1 : mu1 ≠ 0) (hmu2 : mu2 ≠ 0)
    (hM1 : lam1 + 2 * mu1 ≠ 0) (hM2 : lam2 + 2 * mu2 ≠ 0)
    (hmu0 : (mu1 + mu2) / 2 ≠ 0) (hden0 : (lam1 + lam2) / 2 + 2 * ((mu1 + mu2) / 2) ≠ 0)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂] (phase1 : Fin N₁ → Bool)
    (hθ : phaseOneFraction phase1 = 1 / 2)
    {E₀ : Matrix (Fin 2) (Fin 2) ℝ} (hE₀ : E₀.IsSymm) :
    let lam0 := (lam1 + lam2) / 2
    let mu0 := (mu1 + mu2) / 2
    (lippmannSchwingerStep L₁ L₂ lam0 mu0 (twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1) E₀
        (fun _ ↦ E₀) =
      laminateStrainField lam1 mu1 lam2 mu2 phase1 E₀) ∧
    (∀ k : ℕ, 1 ≤ k →
      lippmannSchwingerIter L₁ L₂ lam0 mu0
          (twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1) E₀ k (fun _ ↦ E₀) =
        laminateStrainField lam1 mu1 lam2 mu2 phase1 E₀) := by
  intro lam0 mu0
  set M1 := lam1 + 2 * mu1; set M2 := lam2 + 2 * mu2
  have hS : M1 + M2 ≠ 0 := by intro h; apply hden0; dsimp [M1, M2, lam0, mu0] at *; linarith
  have hS' : M2 + M1 ≠ 0 := by rw [add_comm]; exact hS
  have hSmu : mu1 + mu2 ≠ 0 := by intro h; apply hmu0; dsimp [mu0] at *; linarith
  have hSmu' : mu2 + mu1 ≠ 0 := by rw [add_comm]; exact hSmu
  have hInvM : phaseOneFraction phase1 / M1 + (1 - phaseOneFraction phase1) / M2 ≠ 0 := by
    rw [hθ, show (1 / 2 : ℝ) / M1 + (1 - 1 / 2) / M2 = (M1 + M2) / (2 * M1 * M2) by
      field_simp [hM1, hM2]; ring]
    exact div_ne_zero hS (mul_ne_zero (mul_ne_zero (by norm_num) hM1) hM2)
  have hInvMu : phaseOneFraction phase1 / mu1 + (1 - phaseOneFraction phase1) / mu2 ≠ 0 := by
    rw [hθ, show (1 / 2 : ℝ) / mu1 + (1 - 1 / 2) / mu2 = (mu1 + mu2) / (2 * mu1 * mu2) by
      field_simp [hmu1, hmu2]; ring]
    exact div_ne_zero hSmu (mul_ne_zero (mul_ne_zero (by norm_num) hmu1) hmu2)
  have h1 : lippmannSchwingerStep L₁ L₂ lam0 mu0
      (twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1) E₀ (fun _ ↦ E₀) =
      laminateStrainField lam1 mu1 lam2 mu2 phase1 E₀ := by
    set C := twoPhaseLaminateC lam1 mu1 lam2 mu2 (N₂ := N₂) phase1
    set τ := polarizationField lam0 mu0 C (fun _ ↦ E₀)
    have hτ_lay : IsLayeredX1 τ := fun p₁ p₂ q₂ ↦ by
      simp only [τ, polarizationField_apply, C, twoPhaseLaminateC_def]
    have hmean_τ : fieldMean τ = 0 := by
      have hf : τ = fun p ↦ if phase1 p.1 then
          Elasticity.applyMatrix (hooke2D lam1 mu1 - hooke2D lam0 mu0) E₀
        else Elasticity.applyMatrix (hooke2D lam2 mu2 - hooke2D lam0 mu0) E₀ := by
        funext p
        simp only [τ, polarizationField_apply, C, twoPhaseLaminateC_def]; split_ifs <;> rfl
      rw [hf, phaseOneFraction_sum_split, hθ]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Elasticity.applyMatrix_apply,
        Pi.sub_apply, hooke2D_apply, Fin.sum_univ_two, Matrix.zero_apply, lam0, mu0]; ring
    have hstep_p : ∀ p, lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ (fun _ ↦ E₀) p =
        E₀ - Elasticity.applyMatrix (greenAxis1 lam0 mu0) (τ p) := fun p ↦ by
      rw [lippmannSchwingerStep_apply, discreteGreenOp2D_layeredX1 hL₁ hmu0 hden0 hτ_lay p,
        hmean_τ, sub_zero]
    rcases laminate_voigt_entries lam1 mu1 lam2 mu2 (1 / 2) with ⟨hv00, hv01, _, hv22⟩
    have hc11 : (1 / 2 / M1 + (1 - 1 / 2) / M2)⁻¹ = 2 * M1 * M2 / (M1 + M2) := by
      rw [show (1 / 2 : ℝ) / M1 + (1 - 1 / 2) / M2 = (M1 + M2) / (2 * M1 * M2) by
        field_simp [hM1, hM2]; ring, inv_div]
    have hc12 : (2 * M1 * M2 / (M1 + M2)) * (1 / 2 * (lam1 / M1) + (1 - 1 / 2) * (lam2 / M2)) =
        (lam1 * M2 + lam2 * M1) / (M1 + M2) := by
      apply mul_right_cancel₀ hS
      calc (2 * M1 * M2 / (M1 + M2)) * (1 / 2 * (lam1 / M1) + (1 - 1 / 2) * (lam2 / M2)) *
            (M1 + M2)
          = (2 * M1 * M2 / (M1 + M2) * (M1 + M2)) *
            (1 / 2 * (lam1 / M1) + (1 - 1 / 2) * (lam2 / M2)) := by ring
        _ = lam1 / M1 * M1 * M2 + lam2 / M2 * M2 * M1 := by
            rw [div_mul_cancel₀ _ hS]; ring
        _ = lam1 * M2 + lam2 * M1 := by rw [div_mul_cancel₀ _ hM1, div_mul_cancel₀ _ hM2]
        _ = (lam1 * M2 + lam2 * M1) / (M1 + M2) * (M1 + M2) := by rw [div_mul_cancel₀ _ hS]
    have hc22 : (1 / 2 / mu1 + (1 - 1 / 2) / mu2)⁻¹ = 2 * mu1 * mu2 / (mu1 + mu2) := by
      rw [show (1 / 2 : ℝ) / mu1 + (1 - 1 / 2) / mu2 = (mu1 + mu2) / (2 * mu1 * mu2) by
        field_simp [hmu1, hmu2]; ring, inv_div]
    have h4mu0 : 4 * mu0 = 2 * (mu1 + mu2) := by dsimp [mu0]; ring
    have hden0_eq : lam0 + 2 * mu0 = (M1 + M2) / 2 := by dsimp [M1, M2, lam0, mu0]; ring
    have hsym := hE₀.apply 0 1
    have hsub_mat : ∀ C₁ C₂ : Elasticity.FourthOrderTensor (Fin 2),
        Elasticity.applyMatrix (C₁ - C₂) E₀ =
          Elasticity.applyMatrix C₁ E₀ - Elasticity.applyMatrix C₂ E₀ := fun C₁ C₂ ↦ by
      ext a b; simp only [Elasticity.applyMatrix_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib]
    have hhooke0 : Elasticity.applyMatrix (hooke2D lam0 mu0) E₀ =
        (lam0 * (E₀ 0 0 + E₀ 1 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu0) • E₀ := by
      rw [applyMatrix_hooke2D_of_isSymm lam0 mu0 hE₀, Matrix.trace, Fin.sum_univ_two,
        Matrix.diag_apply, Matrix.diag_apply]
    have hhooke1 : Elasticity.applyMatrix (hooke2D lam1 mu1) E₀ =
        (lam1 * (E₀ 0 0 + E₀ 1 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu1) • E₀ := by
      rw [applyMatrix_hooke2D_of_isSymm lam1 mu1 hE₀, Matrix.trace, Fin.sum_univ_two,
        Matrix.diag_apply, Matrix.diag_apply]
    have hhooke2 : Elasticity.applyMatrix (hooke2D lam2 mu2) E₀ =
        (lam2 * (E₀ 0 0 + E₀ 1 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * mu2) • E₀ := by
      rw [applyMatrix_hooke2D_of_isSymm lam2 mu2 hE₀, Matrix.trace, Fin.sum_univ_two,
        Matrix.diag_apply, Matrix.diag_apply]
    ext p i j
    rw [hstep_p p]
    simp only [τ, polarizationField_apply, C, twoPhaseLaminateC_def, laminateStrainField]
    rw [hθ, hv00, hv01, hv22, hc11, hc12, hc22, applyMatrix_greenAxis1 hmu0 hden0, h4mu0, hden0_eq]
    cases hpb : phase1 p.1 <;> simp only [ite_true, ite_false, Bool.false_eq_true]
    · have hτ00 : Elasticity.applyMatrix (hooke2D lam2 mu2 - hooke2D lam0 mu0) E₀ 0 0 =
          ((M2 - M1) / 2) * E₀ 0 0 + ((lam2 - lam1) / 2) * E₀ 1 1 := by
        rw [hsub_mat, Matrix.sub_apply, hhooke2, hhooke0]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true,
          mul_one]
        dsimp only [M1, M2, lam0, mu0]; ring
      have hτ01 : Elasticity.applyMatrix (hooke2D lam2 mu2 - hooke2D lam0 mu0) E₀ 0 1 =
          (mu2 - mu1) * E₀ 0 1 := by
        rw [hsub_mat, Matrix.sub_apply, hhooke2, hhooke0]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          zero_ne_one, ite_false, mul_zero, zero_add]
        dsimp only [mu0]; ring
      have hτ10 : Elasticity.applyMatrix (hooke2D lam2 mu2 - hooke2D lam0 mu0) E₀ 1 0 =
          (mu2 - mu1) * E₀ 0 1 := by
        rw [hsub_mat, Matrix.sub_apply, hhooke2, hhooke0]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          one_ne_zero, ite_false, mul_zero, zero_add, hsym]
        dsimp only [mu0]; ring
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · rw [hτ00]
        have hstep := laminate_step_one_00 (e00 := E₀ 0 0) (e11 := E₀ 1 1) hM2 hS'
        dsimp only at hstep
        change E₀ 0 0 - (((M2 - M1) / 2) * E₀ 0 0 + ((lam2 - lam1) / 2) * E₀ 1 1) /
            ((M2 + M1) / 2) =
          ((2 * M2 * M1 / (M2 + M1) * E₀ 0 0 +
            (lam2 * M1 + lam1 * M2) / (M2 + M1) * E₀ 1 1) - lam2 * E₀ 1 1) / M2 at hstep
        rw [show M2 + M1 = M1 + M2 by ring, show 2 * M2 * M1 = 2 * M1 * M2 by ring,
          show lam2 * M1 + lam1 * M2 = lam1 * M2 + lam2 * M1 by ring] at hstep
        exact hstep
      · rw [hτ01, hτ10]
        have hstep := laminate_step_one_01 hsym hmu2 hSmu'
        rw [show mu2 + mu1 = mu1 + mu2 by ring, show 2 * mu2 * mu1 = 2 * mu1 * mu2 by ring] at hstep
        exact hstep
      · rw [hτ01, hτ10]
        have hstep := laminate_step_one_01 hsym hmu2 hSmu'
        rw [show mu2 + mu1 = mu1 + mu2 by ring, show 2 * mu2 * mu1 = 2 * mu1 * mu2 by ring] at hstep
        rw [hsym]; exact by rw [hsym] at hstep; exact hstep
      · rw [sub_zero]
    · have hτ00 : Elasticity.applyMatrix (hooke2D lam1 mu1 - hooke2D lam0 mu0) E₀ 0 0 =
          ((M1 - M2) / 2) * E₀ 0 0 + ((lam1 - lam2) / 2) * E₀ 1 1 := by
        rw [hsub_mat, Matrix.sub_apply, hhooke1, hhooke0]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ite_true,
          mul_one]
        dsimp only [M1, M2, lam0, mu0]; ring
      have hτ01 : Elasticity.applyMatrix (hooke2D lam1 mu1 - hooke2D lam0 mu0) E₀ 0 1 =
          (mu1 - mu2) * E₀ 0 1 := by
        rw [hsub_mat, Matrix.sub_apply, hhooke1, hhooke0]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          zero_ne_one, ite_false, mul_zero, zero_add]
        dsimp only [mu0]; ring
      have hτ10 : Elasticity.applyMatrix (hooke2D lam1 mu1 - hooke2D lam0 mu0) E₀ 1 0 =
          (mu1 - mu2) * E₀ 0 1 := by
        rw [hsub_mat, Matrix.sub_apply, hhooke1, hhooke0]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          one_ne_zero, ite_false, mul_zero, zero_add, hsym]
        dsimp only [mu0]; ring
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · rw [hτ00]; exact laminate_step_one_00 hM1 hS
      · rw [hτ01, hτ10]; exact laminate_step_one_01 hsym hmu1 hSmu
      · rw [hτ01, hτ10]
        have hstep := laminate_step_one_01 hsym hmu1 hSmu
        rw [hsym]; exact by rw [hsym] at hstep; exact hstep
      · rw [sub_zero]
  refine ⟨h1, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    rw [lippmannSchwingerIter_succ, ih (by omega)]
    exact lippmannSchwingerStep_laminateStrainField hL₁ hmu0 hden0 hmu1 hmu2 hM1 hM2 phase1
      hInvM hInvMu hE₀

/-- Concrete 1D two-phase laminate benchmark witness on a `2 × 2` grid. -/
private theorem laminate_two_phase_witness :
    let phase1 : Fin 2 → Bool := fun p₁ ↦ p₁ == 0
    phaseOneFraction phase1 = 1 / 2 ∧
      laminateVoigt2D 2 1 22 11 (phaseOneFraction phase1) =
        Elasticity.orthotropicVoigt2D (22 / 3) (119 / 6) (11 / 3) (11 / 6) ∧
      lippmannSchwingerStep 1 1 12 6 (twoPhaseLaminateC 2 1 22 11 (N₂ := 2) phase1)
          (unitMacroStrain2D 0) (fun _ ↦ unitMacroStrain2D 0) =
        laminateStrainField 2 1 22 11 phase1 (unitMacroStrain2D 0) := by
  intro phase1
  have hθ : phaseOneFraction phase1 = 1 / 2 := by
    rw [phaseOneFraction_def]
    have hcard : (Finset.univ.filter fun p₁ : Fin 2 ↦ phase1 p₁ = true).card = 1 := by decide
    rw [hcard]; norm_num
  refine ⟨hθ, ?_, ?_⟩
  · ext a b; rw [hθ, laminateVoigt2D_def]
    fin_cases a <;> fin_cases b <;> simp [Elasticity.orthotropicVoigt2D_def] <;> norm_num
  · have h1 := (lippmannSchwingerIter_twoPhaseLaminate_one_step
        (L₁ := 1) (L₂ := 1) (lam1 := 2) (mu1 := 1) (lam2 := 22) (mu2 := 11) (N₂ := 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) phase1 hθ (unitMacroStrain2D_isSymm 0)).1
    rwa [show ((2 + 22 : ℝ) / 2) = 12 by norm_num,
      show ((1 + 11 : ℝ) / 2) = 6 by norm_num] at h1

end LayeredLaminateExact

/-! ### 3. Perturbed Lippmann–Schwinger Error Bound and Noise Floor -/

section PerturbedLippmannSchwinger

/-- Discrete Frobenius $L^2$ triangle (Minkowski) inequality:
`√(fieldNormSq (u + v)) ≤ √(fieldNormSq u) + √(fieldNormSq v)`. -/
theorem sqrt_fieldNormSq_add_le {N₁ N₂ : ℕ}
    (u v : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    Real.sqrt (fieldNormSq (u + v)) ≤ Real.sqrt (fieldNormSq u) + Real.sqrt (fieldNormSq v) := by
  set A : ℝ := fieldNormSq u; set B : ℝ := fieldNormSq v
  set C : ℝ := ∑ p : Fin N₁ × Fin N₂, ‖u p‖ * ‖v p‖
  have hA_def : A = ∑ p : Fin N₁ × Fin N₂, ‖u p‖ ^ 2 := fieldNormSq_def u
  have hB_def : B = ∑ p : Fin N₁ × Fin N₂, ‖v p‖ ^ 2 := fieldNormSq_def v
  have hA0 : 0 ≤ A := fieldNormSq_nonneg u; have hB0 : 0 ≤ B := fieldNormSq_nonneg v
  have hcs : C ≤ Real.sqrt A * Real.sqrt B := by
    by_cases hzero : Real.sqrt A * Real.sqrt B = 0
    · rw [hzero]; rcases mul_eq_zero.mp hzero with hA | hB
      · have hA_eq : A = 0 := by rw [← Real.sq_sqrt hA0, hA]; norm_num
        have hu : ∀ p, ‖u p‖ = 0 := fun p ↦ sq_eq_zero_iff.mp <| le_antisymm
          (by have hp : ‖u p‖ ^ 2 ≤ A := by
                rw [hA_def]
                exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖u r‖) (Finset.mem_univ p)
              linarith) (sq_nonneg _)
        simp [C, hu]
      · have hB_eq : B = 0 := by rw [← Real.sq_sqrt hB0, hB]; norm_num
        have hv : ∀ p, ‖v p‖ = 0 := fun p ↦ sq_eq_zero_iff.mp <| le_antisymm
          (by have hp : ‖v p‖ ^ 2 ≤ B := by
                rw [hB_def]
                exact Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖v r‖) (Finset.mem_univ p)
              linarith) (sq_nonneg _)
        simp [C, hv]
    · have hpos : 0 < Real.sqrt A * Real.sqrt B := lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      have hquad : 0 ≤ ∑ p : Fin N₁ × Fin N₂, (Real.sqrt B * ‖u p‖ - Real.sqrt A * ‖v p‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ p : Fin N₁ × Fin N₂, (Real.sqrt B * ‖u p‖ - Real.sqrt A * ‖v p‖) ^ 2 =
          B * A - 2 * (Real.sqrt A * Real.sqrt B) * C + A * B := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have t1 : ∑ p : Fin N₁ × Fin N₂, (Real.sqrt B * ‖u p‖) ^ 2 = B * A := by
          simp_rw [mul_pow, Real.sq_sqrt hB0, ← Finset.mul_sum, ← hA_def]
        have t2 : ∑ p : Fin N₁ × Fin N₂, 2 * (Real.sqrt B * ‖u p‖) * (Real.sqrt A * ‖v p‖) =
            2 * (Real.sqrt A * Real.sqrt B) * C := by
          simp_rw [show ∀ p, 2 * (Real.sqrt B * ‖u p‖) * (Real.sqrt A * ‖v p‖) =
            (2 * (Real.sqrt A * Real.sqrt B)) * (‖u p‖ * ‖v p‖) from fun p ↦ by ring,
            ← Finset.mul_sum]; rfl
        have t3 : ∑ p : Fin N₁ × Fin N₂, (Real.sqrt A * ‖v p‖) ^ 2 = A * B := by
          simp_rw [mul_pow, Real.sq_sqrt hA0, ← Finset.mul_sum, ← hB_def]
        rw [t1, t2, t3]
      have hsqA := Real.sq_sqrt hA0; have hsqB := Real.sq_sqrt hB0
      exact le_of_mul_le_mul_left (by nlinarith [hquad, hexp, hsqA, hsqB]) hpos
  have hnorm : fieldNormSq (u + v) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have hpt : fieldNormSq (u + v) ≤ ∑ p : Fin N₁ × Fin N₂, (‖u p‖ + ‖v p‖) ^ 2 := by
      rw [fieldNormSq_def]
      exact Finset.sum_le_sum fun p _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u p) (v p)) 2
    have hexp : ∑ p : Fin N₁ × Fin N₂, (‖u p‖ + ‖v p‖) ^ 2 = A + 2 * C + B := by
      simp_rw [add_sq, Finset.sum_add_distrib]
      have sC : ∑ p : Fin N₁ × Fin N₂, 2 * ‖u p‖ * ‖v p‖ = 2 * C := by
        simp_rw [mul_assoc, ← Finset.mul_sum]; rfl
      rw [sC, ← hA_def, ← hB_def]
    have hsqA := Real.sq_sqrt hA0; have hsqB := Real.sq_sqrt hB0
    nlinarith [hpt, hexp, hcs, hsqA, hsqB]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hnorm⟩

/-- Perturbed Lippmann–Schwinger fixed-point iteration with step-dependent additive perturbation
`η : ℕ → Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ`. -/
noncomputable def perturbedLippmannSchwingerIter (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2)) (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (η : ℕ → Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    ℕ → (Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) →
      (Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)
  | 0, ε₀ => ε₀
  | k + 1, ε₀ => lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀
      (perturbedLippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ η k ε₀) + η k

@[simp, grind =] theorem perturbedLippmannSchwingerIter_zero (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2)) (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (η : ℕ → Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (ε₀ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    perturbedLippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ η 0 ε₀ = ε₀ := by rfl

@[simp, grind =] theorem perturbedLippmannSchwingerIter_succ (L₁ L₂ lam0 mu0 : ℝ) {N₁ N₂ : ℕ}
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2)) (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    (η : ℕ → Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ)
    (ε₀ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    perturbedLippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ η (k + 1) ε₀ =
      lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀
        (perturbedLippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ η k ε₀) + η k := by rfl

/-- **Perturbed Lippmann–Schwinger Discrete $L^2$ Error Bound**:
`√(fieldNormSq (ε̃^(k) - εStar)) ≤ q^k √(fieldNormSq (ε₀ - εStar)) + δ ∑ j < k, q^j`. -/
theorem perturbedLippmannSchwinger_error_bound (L₁ L₂ : ℝ) {lam0 mu0 κ_δ δ : ℝ}
    (hk : 0 < lam0 + mu0) (hmu : 0 < mu0) (hκδ : 0 ≤ κ_δ) {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (hbound : ∀ p (A : Matrix (Fin 2) (Fin 2) ℝ),
      ‖Elasticity.applyMatrix (C p - hooke2D lam0 mu0) A‖ ≤ κ_δ * ‖A‖)
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {εStar : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εStar = εStar)
    (η : ℕ → Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℕ) (hη : ∀ j < k, Real.sqrt (fieldNormSq (η j)) ≤ δ)
    (ε₀ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    let q := max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ
    Real.sqrt (fieldNormSq (perturbedLippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ η k ε₀ - εStar)) ≤
      q ^ k * Real.sqrt (fieldNormSq (ε₀ - εStar)) + δ * ∑ j ∈ Finset.range k, q ^ j := by
  intro q; have hq0 : 0 ≤ q := mul_nonneg (le_trans (by positivity) (le_max_left _ _)) hκδ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [perturbedLippmannSchwingerIter_succ]
    set εk := perturbedLippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ η k ε₀
    have hsplit : lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εk + η k - εStar =
        (lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εk -
          lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εStar) + η k := by
      rw [hfix]; ext p i j; simp; ring
    have hlip : Real.sqrt (fieldNormSq (lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εk -
        lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εStar)) ≤
        q * Real.sqrt (fieldNormSq (εk - εStar)) := by
      have hsq := lippmannSchwingerStep_lipschitz L₁ L₂ hk hmu C hbound E₀ εk εStar
      have hnonneg : 0 ≤ fieldNormSq (εk - εStar) := fieldNormSq_nonneg _
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hq0 (Real.sqrt_nonneg _),
        by rw [mul_pow, Real.sq_sqrt hnonneg]; exact hsq⟩
    have hstep1 : Real.sqrt (fieldNormSq (lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εk +
        η k - εStar)) ≤ q * (q ^ k * Real.sqrt (fieldNormSq (ε₀ - εStar)) +
          δ * ∑ j ∈ Finset.range k, q ^ j) + δ := by
      rw [hsplit]
      exact (sqrt_fieldNormSq_add_le _ (η k)).trans (add_le_add (hlip.trans
        (mul_le_mul_of_nonneg_left (ih fun j hj ↦ hη j (Nat.lt_succ_of_lt hj)) hq0))
        (hη k (Nat.lt_succ_self k)))
    have hsum1 : ∑ j ∈ Finset.range (k + 1), q ^ j = 1 + q * ∑ j ∈ Finset.range k, q ^ j := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs : q * (q ^ k * Real.sqrt (fieldNormSq (ε₀ - εStar)) +
          δ * ∑ j ∈ Finset.range k, q ^ j) + δ =
        q ^ (k + 1) * Real.sqrt (fieldNormSq (ε₀ - εStar)) +
          δ * ∑ j ∈ Finset.range (k + 1), q ^ j := by
      rw [hsum1, pow_succ']; ring
    linarith

/-- Closed-form geometric noise-floor bound when `q < 1`:
`√(fieldNormSq (ε̃^(k) - εStar)) ≤ q^k √(fieldNormSq (ε₀ - εStar)) + δ / (1 - q)`. -/
theorem perturbedLippmannSchwinger_error_floor (L₁ L₂ : ℝ) {lam0 mu0 κ_δ δ : ℝ}
    (hk : 0 < lam0 + mu0) (hmu : 0 < mu0) (hκδ : 0 ≤ κ_δ)
    (hq : max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ < 1) (hδ : 0 ≤ δ)
    {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (C : Fin N₁ × Fin N₂ → Elasticity.FourthOrderTensor (Fin 2))
    (hbound : ∀ p (A : Matrix (Fin 2) (Fin 2) ℝ),
      ‖Elasticity.applyMatrix (C p - hooke2D lam0 mu0) A‖ ≤ κ_δ * ‖A‖)
    (E₀ : Matrix (Fin 2) (Fin 2) ℝ)
    {εStar : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ}
    (hfix : lippmannSchwingerStep L₁ L₂ lam0 mu0 C E₀ εStar = εStar)
    (η : ℕ → Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ)
    (k : ℕ) (hη : ∀ j < k, Real.sqrt (fieldNormSq (η j)) ≤ δ)
    (ε₀ : Fin N₁ × Fin N₂ → Matrix (Fin 2) (Fin 2) ℝ) :
    let q := max (2 * mu0)⁻¹ (lam0 + 2 * mu0)⁻¹ * κ_δ
    Real.sqrt (fieldNormSq (perturbedLippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ η k ε₀ - εStar)) ≤
      q ^ k * Real.sqrt (fieldNormSq (ε₀ - εStar)) + δ / (1 - q) := by
  intro q; have hq0 : 0 ≤ q := mul_nonneg (le_trans (by positivity) (le_max_left _ _)) hκδ
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hsum : ∑ j ∈ Finset.range k, q ^ j ≤ (1 - q)⁻¹ := by
    rw [geom_sum_eq hq.ne, div_le_iff_of_neg (sub_lt_zero.mpr hq)]
    have hqpow : 0 ≤ q ^ k := pow_nonneg hq0 k
    have hinv : (1 - q)⁻¹ * (q - 1) = -1 := by
      rw [show q - 1 = -(1 - q) by ring, mul_neg, inv_mul_cancel₀ h1q.ne']
    linarith [hinv]
  have hbd : Real.sqrt (fieldNormSq
        (perturbedLippmannSchwingerIter L₁ L₂ lam0 mu0 C E₀ η k ε₀ - εStar)) ≤
      q ^ k * Real.sqrt (fieldNormSq (ε₀ - εStar)) + δ * ∑ j ∈ Finset.range k, q ^ j :=
    perturbedLippmannSchwinger_error_bound L₁ L₂ hk hmu hκδ C hbound E₀ hfix η k hη ε₀
  rw [div_eq_mul_inv]; exact hbd.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hsum hδ))

end PerturbedLippmannSchwinger

end PaperLib.NumericalAnalysis
