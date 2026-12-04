module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import PaperLib.Probability.RandomMatrix.SuperbosonizationConst
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Probability.RandomMatrix.DysonCholeskyChart
import PaperLib.Probability.RandomMatrix.DysonFourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Wishart Integrability and Diagonal Laplace--Fourier Transform on Dyson Hermitian Cones

Lebesgue integrability of the Wishart weight
$(\det \rho)^{\kappa} e^{-\varepsilon \mathrm{tr}(\rho)}$ and exact evaluation of the diagonal
Wishart Laplace--Fourier transform on the open positive-definite cone of
`ProbabilityTheory.DysonHermMatrix β c` ($\beta \in \{1, 2, 4\}$), proved under standard Lean axioms
via `PaperLib.Probability.RandomMatrix.DysonCholeskyChart`.

## Main definitions

This file introduces no new public definitions; it evaluates matrix Wishart integrals on
`ProbabilityTheory.DysonHermMatrix β c` using the coordinate chart and Jacobian determinant from
`PaperLib.Probability.RandomMatrix.DysonCholeskyChart`.

## Main results

* `PaperLib.ProbabilityTheory.integrableOn_dysonHerm_posDef_det_rpow_mul_exp`: Lebesgue
  integrability of $(\det \rho)^{\kappa} e^{-\varepsilon \mathrm{tr}(\rho)}$ on the open
  positive-definite cone of `DysonHermMatrix β c` for $c \le a$ and $\varepsilon > 0$.
* `PaperLib.ProbabilityTheory.integral_dysonHerm_posDef_wishart_laplace_diag`: exact evaluation
  of the diagonal Wishart Laplace--Fourier transform on the open positive-definite cone of
  `DysonHermMatrix β c` for $c \le a$ and $\varepsilon > 0$.

## References

* A. E. Ingham, *An integral which occurs in statistics*, Proc. Cambridge Philos. Soc. **29**
  (1933), 271--276.
* C. L. Siegel, *Über die analytische Theorie der quadratischen Formen*, Ann. of Math. **36**
  (1935), 527--606.
* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford Mathematical Monographs,
  Clarendon Press, Oxford, 1994.
* P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs **34**,
  Princeton University Press, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology Real Complex
open scoped BigOperators ComplexOrder ENNReal Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory
open DysonIndex
open Finset (sum_congr prod_congr sum_add_distrib prod_mul_distrib sum_const prod_const
  mul_sum prod_div_distrib prod_ne_zero_iff prod_pos prod_nonneg sum_div)

/-! ### Section 1: Wishart Normalization Constant, Integrability, and Laplace--Fourier Integral -/

private def cholMeas (β : DysonIndex) (c : ℕ) :
    (DysonCholeskyIndex β c → ℝ) ≃ᵐ DysonHermMatrix β c :=
  { toEquiv := (dysonLowerCoordEquiv β c).symm.toEquiv
    measurable_toFun := (dysonLowerCoordEquiv β c).symm.continuous_of_finiteDimensional.measurable
    measurable_invFun := (dysonLowerCoordEquiv β c).continuous_of_finiteDimensional.measurable }

private lemma restrict_vol_posDef (β : DysonIndex) (c : ℕ) :
    (dysonHermVolume β c).restrict {ρ : DysonHermMatrix β c | ρ.1.PosDef} =
      Measure.map (cholMeas β c)
        (volume.restrict (dysonCholeskyMap β c '' dysonCholeskyDomain β c)) := by
  rw [dysonCholeskyMap_image_domain β c, ← map_dysonLowerCoordEquiv_volume β c]
  exact (cholMeas β c).restrict_map volume _

private lemma cpow_ofReal_pos_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, ofReal_log hr.le, add_mul,
    Complex.exp_add]

private lemma cpow_ofReal_pos_div_re_pos {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : 0 < w.re) (s : ℂ) :
    ((r : ℂ) / w) ^ s = (r : ℂ) ^ s * w ^ (-s) := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have harg : w.arg ≠ Real.pi := Complex.arg_eq_pi_iff.not.mpr fun h ↦ not_lt.mpr h.1.le hw
  rw [div_eq_mul_inv, cpow_ofReal_pos_mul hr (inv_ne_zero hw0), Complex.inv_cpow _ _ harg,
    Complex.cpow_neg]

private lemma wishart_const (β : DysonIndex) (c a : ℕ) (hca : c ≤ a) :
    (∏ k : Fin c, Real.Gamma (((β : ℕ) : ℝ) * ((a - k.1 : ℕ) : ℝ) / 2) *
        Real.pi ^ (((β : ℕ) : ℝ) * (k.1 : ℝ) / 2) *
        (β.gamma2 : ℝ) ^ (-(((β : ℕ) : ℝ) * (a : ℝ) / 2))) =
    ((2 * Real.pi / (β.gamma2 : ℝ)) ^ c *
      (Real.pi / (β.gamma2 : ℝ)) ^ ((β : ℕ) * (c * (c - 1) / 2))) /
    inghamSiegelConst β (a - c) c := by
  let g2 : ℝ := β.gamma2; let b : ℝ := (β : ℕ); let T := c * (c - 1) / 2
  let I := Finset.Icc (a - c + 1) (a - c + c)
  have hg2 : 0 < g2 := Nat.cast_pos.mpr β.gamma2_pos; have hβ : 0 < b := Nat.cast_pos.mpr β.pos
  have hG : (∏ k : Fin c, Real.Gamma (b * ((a - k.1 : ℕ) : ℝ) / 2)) =
      ∏ j ∈ I, Real.Gamma (b * (j : ℝ) / 2) := Finset.prod_bij (fun (k : Fin c) _ ↦ a - k.1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨by have := k.isLt; omega, by omega⟩)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega))
    (fun j hj ↦ ⟨⟨a - j, by have := Finset.mem_Icc.mp hj; omega⟩, Finset.mem_univ _,
      by dsimp only; have := Finset.mem_Icc.mp hj; omega⟩) (fun _ _ ↦ rfl)
  have htri : T + c = c * (c + 1) / 2 := by
    cases c with
    | zero => simp [T]
    | succ n =>
      dsimp [T]; rw [← Nat.add_mul_div_left _ _ two_pos,
        show (n + 1) * n + 2 * (n + 1) = (n + 1) * (n + 2) by ring]
  have hsk : (∑ k : Fin c, (k.1 : ℝ)) = (T : ℝ) := by
    exact_mod_cast (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) c).trans (Finset.sum_range_id c)
  have hsj : (∑ j ∈ I, (j : ℝ)) = (c : ℝ) * ((a - c : ℕ) : ℝ) + ((c * (c + 1) / 2 : ℕ) : ℝ) := by
    have hnat : ∑ j ∈ I, j = c * (a - c) + c * (c + 1) / 2 := by
      rw [show ∑ j ∈ I, j = ∑ k ∈ Finset.range c, ((a - c) + (k + 1)) from
          Finset.sum_bij (fun j _ ↦ j - (a - c + 1))
            (fun _ hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun _ h₁ _ h₂ h ↦ by have := Finset.mem_Icc.mp h₁; have := Finset.mem_Icc.mp h₂; omega)
            (fun k hk ↦ ⟨a - c + 1 + k, Finset.mem_Icc.mpr ⟨by omega,
              by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
            (fun _ hj ↦ by have := Finset.mem_Icc.mp hj; omega),
        sum_add_distrib, sum_const, Finset.card_range, smul_eq_mul, sum_add_distrib,
        Finset.sum_range_id, sum_const, Finset.card_range, smul_eq_mul, mul_one]; omega
    simpa [Nat.cast_sum] using congrArg (Nat.cast (R := ℝ)) hnat
  have htwo : (∏ _j ∈ I, (2 : ℝ)) = (2 : ℝ) ^ c := by
    rw [prod_const, show I.card = c by simp [I, Nat.card_Icc]]
  change (∏ k : Fin c, Real.Gamma (b * ((a - k.1 : ℕ) : ℝ) / 2) *
      Real.pi ^ (b * (k.1 : ℝ) / 2) * g2 ^ (-(b * (a : ℝ) / 2))) =
    ((2 * Real.pi / g2) ^ c * (Real.pi / g2) ^ ((β : ℕ) * T)) / inghamSiegelConst β (a - c) c
  rw [prod_mul_distrib, prod_mul_distrib, hG, inghamSiegelConst_def]
  change _ = _ / ((g2 / Real.pi) ^ ((c : ℝ) * (b * (((a - c : ℕ) : ℝ) + 1) / 2 - 1)) *
      ∏ j ∈ I, (2 * Real.pi ^ (b * (j : ℝ) / 2)) / Real.Gamma (b * (j : ℝ) / 2))
  rw [prod_div_distrib, prod_mul_distrib, htwo,
    show (∏ k : Fin c, Real.pi ^ (b * (k.1 : ℝ) / 2)) = Real.pi ^ (b * (T : ℝ) / 2) by
      rw [← rpow_sum_of_pos pi_pos, ← sum_div, ← mul_sum, hsk],
    show (∏ j ∈ I, Real.pi ^ (b * (j : ℝ) / 2)) =
      Real.pi ^ (b * ((c : ℝ) * ((a - c : ℕ) : ℝ) + ((c * (c + 1) / 2 : ℕ) : ℝ)) / 2) by
      rw [← rpow_sum_of_pos pi_pos, ← sum_div, ← mul_sum, hsj],
    show (∏ _k : Fin c, g2 ^ (-(b * (a : ℝ) / 2))) = g2 ^ (-((c : ℝ) * (b * (a : ℝ) / 2))) by
      rw [prod_const, Finset.card_univ, Fintype.card_fin, ← rpow_natCast, ← rpow_mul hg2.le]
      congr 1; ring, div_rpow hg2.le pi_pos.le, div_pow, mul_pow, div_pow]
  have hG_ne : (∏ j ∈ I, Real.Gamma (b * (j : ℝ) / 2)) ≠ 0 := prod_ne_zero_iff.mpr fun j hj ↦
    (Gamma_pos_of_pos (by
      have : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr (by have := (Finset.mem_Icc.mp hj).1; omega)
      positivity)).ne'
  have h2_ne : (2 : ℝ) ^ c ≠ 0 := pow_ne_zero _ two_ne_zero
  have hpi_ne : ∀ e : ℝ, Real.pi ^ e ≠ 0 := fun _ ↦ (rpow_pos_of_pos pi_pos _).ne'
  have hg2_ne : ∀ e : ℝ, g2 ^ e ≠ 0 := fun _ ↦ (rpow_pos_of_pos hg2 _).ne'
  have hpi_comb : Real.pi ^ (c : ℝ) * Real.pi ^ (((β : ℕ) * T : ℕ) : ℝ) *
      Real.pi ^ ((c : ℝ) * (b * (((a - c : ℕ) : ℝ) + 1) / 2 - 1)) /
      Real.pi ^ (b * ((c : ℝ) * ((a - c : ℕ) : ℝ) + ((c * (c + 1) / 2 : ℕ) : ℝ)) / 2) =
      Real.pi ^ (b * (T : ℝ) / 2) := by
    rw [← rpow_add pi_pos, ← rpow_add pi_pos, ← rpow_sub pi_pos]; congr 1
    rw [show ((c * (c + 1) / 2 : ℕ) : ℝ) = (T : ℝ) + (c : ℝ) by exact_mod_cast htri.symm,
      Nat.cast_mul]; ring
  have hg2_comb : (g2 ^ (c : ℝ) * g2 ^ (((β : ℕ) * T : ℕ) : ℝ) *
      g2 ^ ((c : ℝ) * (b * (((a - c : ℕ) : ℝ) + 1) / 2 - 1)))⁻¹ =
      g2 ^ (-((c : ℝ) * (b * (a : ℝ) / 2))) := by
    rw [← rpow_add hg2, ← rpow_add hg2, ← rpow_neg hg2.le]; congr 1
    have hcm : (c : ℝ) * ((c : ℝ) - 1) = 2 * (T : ℝ) := by
      rw [← show ((c * (c - 1) : ℕ) : ℝ) = (c : ℝ) * ((c : ℝ) - 1) by cases c <;> simp]
      exact_mod_cast (Nat.mul_div_cancel' (Nat.even_mul_pred_self c).two_dvd).symm
    rw [Nat.cast_mul, Nat.cast_sub hca]; nlinarith [hcm]
  rw [← rpow_natCast Real.pi c, ← rpow_natCast Real.pi ((β : ℕ) * T), ← rpow_natCast g2 c,
    ← rpow_natCast g2 ((β : ℕ) * T), ← hpi_comb, ← hg2_comb]
  field_simp [hG_ne, h2_ne, hpi_ne, hg2_ne]

private def wFac (β : DysonIndex) (c a : ℕ) (ε : ℝ) (r : Fin c → ℝ) :
    DysonCholeskyIndex β c → ℝ → ℂ
  | Sum.inl k, t =>
      (2 : ℂ) * ((t ^ (2 * (((β : ℕ) : ℝ) * ((a - k.1 : ℕ) : ℝ) / 2) - 1) : ℝ) : ℂ) *
        Complex.exp (-((β.gamma2 : ℂ) * ((ε : ℂ) - Complex.I * (r k : ℂ))) * (t : ℂ) ^ 2)
  | Sum.inr (p, _), t =>
      Complex.exp (-((β.gamma2 : ℂ) * ((ε : ℂ) - Complex.I * (r p.snd : ℂ))) * (t : ℂ) ^ 2)

private lemma wishart_fac (β : DysonIndex) (c a : ℕ) (hca : c ≤ a)
    (ε : ℝ) (r : Fin c → ℝ) {u : DysonCholeskyIndex β c → ℝ}
    (hu : u ∈ dysonCholeskyDomain β c) :
    |(fderiv ℝ (dysonCholeskyMap β c) u).det| •
      (((Real.rpow (dysonCholeskyHerm β c u).1.det.re
          (superbosonizationKappa β a c 0) : ℝ) : ℂ) *
        Complex.exp (-(ε : ℂ) * Matrix.trace (dysonCholeskyHerm β c u).1 + Complex.I *
          Matrix.trace ((dysonCholeskyHerm β c u).1 *
            dysonDiagBlock β (fun i ↦ (r i : ℂ))))) =
    ∏ idx : DysonCholeskyIndex β c, wFac β c a ε r idx (u idx) := by
  let κ := superbosonizationKappa β a c 0; let M := (dysonCholeskyHerm β c u).1
  rw [abs_det_fderiv_dysonCholeskyMap β c hu, det_re_dysonCholeskyHerm, Complex.real_smul]
  have htr : -(ε : ℂ) * Matrix.trace M +
        Complex.I * Matrix.trace (M * dysonDiagBlock β (fun i ↦ (r i : ℂ))) =
      -Matrix.trace (M * dysonDiagBlock β (fun i ↦ (ε : ℂ) - Complex.I * (r i : ℂ))) := by
    rw [show (fun i : Fin c ↦ (ε : ℂ) - Complex.I * (r i : ℂ)) =
      (ε : ℂ) • (fun _ : Fin c ↦ (1 : ℂ)) + (-Complex.I) • (fun i : Fin c ↦ (r i : ℂ)) from
      funext fun i ↦ by simp [sub_eq_add_neg], dysonDiagBlock_add, dysonDiagBlock_smul,
      dysonDiagBlock_smul, dysonDiagBlock_one, neg_smul, ← sub_eq_add_neg, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul]; simp [smul_eq_mul]; ring
  rw [htr, trace_dysonCholeskyHerm_mul_diagBlock, ← neg_mul, mul_add, Complex.exp_add, mul_sum,
    mul_sum, Complex.exp_sum, Complex.exp_sum]
  have hexp_inr : (∏ p : DysonUpperPair c, Complex.exp (-(β.gamma2 : ℂ) * ∑ q : Fin (β : ℕ),
        ((ε : ℂ) - Complex.I * (r p.snd : ℂ)) * (u (Sum.inr (p, q)) : ℂ) ^ 2)) =
      ∏ p : DysonUpperPair c, ∏ q : Fin (β : ℕ),
        wFac β c a ε r (Sum.inr (p, q)) (u (Sum.inr (p, q))) :=
    prod_congr rfl fun p _ ↦ by
      rw [mul_sum, Complex.exp_sum]
      exact prod_congr rfl fun q _ ↦ by simp only [wFac]; congr 1; ring
  have hdet_rpow : Real.rpow (∏ k : Fin c, u (Sum.inl k) ^ (2 * β.gamma2)) κ =
      ∏ k : Fin c, u (Sum.inl k) ^ ((2 * β.gamma2 : ℝ) * κ) := by
    have hp : ∀ s : Finset (Fin c), (∏ k ∈ s, u (Sum.inl k) ^ (2 * β.gamma2)) ^ κ =
        ∏ k ∈ s, (u (Sum.inl k) ^ (2 * β.gamma2)) ^ κ := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simp [one_rpow]
      | cons x s _ ih =>
        have hpos : ∀ k : Fin c, 0 < u (Sum.inl k) := fun k ↦ by
          rw [dysonCholeskyDomain_eq_pi] at hu
          exact hu (Sum.inl k) (Set.mem_univ _)
        rw [Finset.prod_cons, Finset.prod_cons, mul_rpow
          (pow_nonneg (hpos x).le _) (prod_nonneg fun k _ ↦ pow_nonneg (hpos k).le _), ih]
    change (∏ k : Fin c, u (Sum.inl k) ^ (2 * β.gamma2)) ^ κ = _
    rw [hp Finset.univ]; exact prod_congr rfl fun k _ ↦ by
      have hpos : 0 < u (Sum.inl k) := by
        rw [dysonCholeskyDomain_eq_pi] at hu; exact hu (Sum.inl k) (Set.mem_univ _)
      rw [← rpow_natCast, ← rpow_mul hpos.le]; push_cast; rfl
  rw [hexp_inr, hdet_rpow, Fintype.prod_sum_type, Fintype.prod_prod_type]
  have hpow : ((2 : ℝ) ^ c * ∏ j : Fin c, u (Sum.inl j) ^ (1 + (β : ℕ) * (c - 1 - j.1))) *
      (∏ k : Fin c, u (Sum.inl k) ^ ((2 * β.gamma2 : ℝ) * κ)) = ∏ k : Fin c,
      (2 : ℝ) * u (Sum.inl k) ^ (2 * (((β : ℕ) : ℝ) * ((a - k.1 : ℕ) : ℝ) / 2) - 1) := by
    rw [prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc,
      ← prod_mul_distrib]; congr 1; refine prod_congr rfl fun k _ ↦ ?_
    have hpos : 0 < u (Sum.inl k) := by
      rw [dysonCholeskyDomain_eq_pi] at hu; exact hu (Sum.inl k) (Set.mem_univ _)
    rw [← rpow_natCast, ← rpow_add hpos]; congr 1
    have hκ : (2 * (β.gamma2 : ℝ)) * κ = ((β : ℕ) : ℝ) * ((a : ℝ) - (c : ℝ) + 1) - 2 := by
      have hrel : ((β : ℕ) : ℝ) * (β.gamma1 : ℝ) = 2 * (β.gamma2 : ℝ) := by
        exact_mod_cast β.beta_mul_gamma1_eq_two_mul_gamma2
      have hg1 : (β.gamma1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr β.gamma1_pos.ne'
      have hg2 : (β.gamma2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr β.gamma2_pos.ne'
      rw [show κ = _ from superbosonizationKappa_def β a c 0]; field_simp [hg1, hg2]
      linear_combination ((a : ℝ) - (c : ℝ) + 1) * hrel.symm
    have h1 : ((c - 1 - k.1 : ℕ) : ℝ) = (c : ℝ) - 1 - (k.1 : ℝ) := by
      have := k.isLt; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [hκ, Nat.cast_add, Nat.cast_one, Nat.cast_mul, h1, Nat.cast_sub (le_trans k.isLt.le hca)]
    ring
  rw [← mul_assoc, ← ofReal_mul, hpow, ofReal_prod, ← mul_assoc, ← prod_mul_distrib]
  congr 1; exact prod_congr rfl fun k _ ↦ by
    simp only [wFac, ofReal_mul, ofReal_ofNat]; congr 2; ring

/-- Lebesgue integrability of $(\det \rho)^{\kappa} e^{-\varepsilon \mathrm{tr}(\rho)}$ on the
open positive-definite cone of `DysonHermMatrix β c` for $c \le a$ and $\varepsilon > 0$. -/
theorem integrableOn_dysonHerm_posDef_det_rpow_mul_exp
    (β : DysonIndex) (c a : ℕ) (hca : c ≤ a) {ε : ℝ} (hε : 0 < ε) : IntegrableOn
      (fun ρ : DysonHermMatrix β c ↦
        ((Real.rpow (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det.re
          (superbosonizationKappa β a c 0) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) *
          Matrix.trace (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ)))
      {ρ : DysonHermMatrix β c |
        (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).PosDef}
      (dysonHermVolume β c) := by
  rw [IntegrableOn, restrict_vol_posDef, (cholMeas β c).measurableEmbedding.integrable_map_iff]
  change IntegrableOn (fun y ↦ _) (dysonCholeskyMap β c '' dysonCholeskyDomain β c) volume
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_dysonCholeskyDomain β c)
    (fun u _ ↦ (differentiable_dysonCholeskyMap β c u).hasFDerivAt.hasFDerivWithinAt)
    (dysonCholeskyMap_injOn β c)]
  have h0 : dysonDiagBlock β (fun _ : Fin c ↦ (0 : ℂ)) = 0 := by
    rw [dysonDiagBlock_def]; ext i j; simp
  refine IntegrableOn.congr_fun
    (f := fun u ↦ ∏ idx : DysonCholeskyIndex β c, wFac β c a ε (fun _ ↦ 0) idx (u idx)) ?_
    (fun u hu ↦ Eq.symm (by
      simp only [Function.comp_apply, show cholMeas β c (dysonCholeskyMap β c u) =
        dysonCholeskyHerm β c u by simp [cholMeas]]
      simpa [h0] using wishart_fac β c a hca ε (fun _ ↦ 0) hu))
    (measurableSet_dysonCholeskyDomain β c)
  rw [IntegrableOn, dysonCholeskyDomain_eq_pi,
    show (volume : Measure (DysonCholeskyIndex β c → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
    Measure.restrict_pi_pi]
  refine Integrable.fintype_prod_dep (E := fun _ ↦ ℝ)
    (f := wFac β c a ε (fun _ ↦ 0)) fun idx ↦ ?_
  have hw_re : 0 < ((β.gamma2 : ℂ) * ((ε : ℂ) - Complex.I * ((0 : ℝ) : ℂ))).re := by
    have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
    simpa [mul_re] using mul_pos hg2 hε
  cases idx with
  | inl k =>
    have hβ : (0 : ℝ) < (β : ℕ) := Nat.cast_pos.mpr β.pos
    have hak : (0 : ℝ) < (a - k.1 : ℕ) := Nat.cast_pos.mpr (by have := k.isLt; omega)
    exact integrableOn_Ioi_rpow_mul_cexp_neg_sq (by positivity) hw_re
  | inr _ => rw [Measure.restrict_univ]; exact integrable_cexp_neg_mul_sq hw_re

/-- Exact evaluation of the diagonal Wishart Laplace--Fourier transform on the open
positive-definite cone of `DysonHermMatrix β c` for $c \le a$ and $\varepsilon > 0$. -/
theorem integral_dysonHerm_posDef_wishart_laplace_diag
    (β : DysonIndex) (c a : ℕ) (hca : c ≤ a) {ε : ℝ} (hε : 0 < ε) (r : Fin c → ℝ) :
    ∫ ρ in {ρ : DysonHermMatrix β c |
        (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).PosDef},
      ((Real.rpow (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ).det.re
          (superbosonizationKappa β a c 0) : ℝ) : ℂ) * Complex.exp (-(ε : ℂ) * Matrix.trace
          (ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) + Complex.I *
          Matrix.trace ((ρ : Matrix (Fin (β.gamma2 * c)) (Fin (β.gamma2 * c)) ℂ) *
            dysonDiagBlock β (fun i ↦ (r i : ℂ)))) ∂(dysonHermVolume β c) =
    (((((2 * Real.pi / (β.gamma2 : ℝ)) ^ c *
        (Real.pi / (β.gamma2 : ℝ)) ^ ((β : ℕ) * (c * (c - 1) / 2))) /
        inghamSiegelConst β (a - c) c) : ℝ) : ℂ) *
      ∏ k : Fin c, ((ε : ℂ) - Complex.I * (r k : ℂ)) ^
        (-((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ))) := by
  rw [restrict_vol_posDef, (cholMeas β c).measurableEmbedding.integral_map,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_dysonCholeskyDomain β c)
      (fun u _ ↦ (differentiable_dysonCholeskyMap β c u).hasFDerivAt.hasFDerivWithinAt)
      (dysonCholeskyMap_injOn β c),
    setIntegral_congr_fun (measurableSet_dysonCholeskyDomain β c)
      (g := fun u ↦ ∏ idx : DysonCholeskyIndex β c, wFac β c a ε r idx (u idx)) fun u hu ↦ by
      rw [show cholMeas β c (dysonCholeskyMap β c u) = dysonCholeskyHerm β c u by simp [cholMeas]]
      exact wishart_fac β c a hca ε r hu,
    dysonCholeskyDomain_eq_pi,
    show (volume : Measure (DysonCholeskyIndex β c → ℝ)) = Measure.pi (fun _ ↦ volume) from rfl,
    Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (E := fun _ ↦ ℝ) (f := wFac β c a ε r),
    Fintype.prod_sum_type, Fintype.prod_prod_type]
  let b : ℝ := (β : ℕ); let z : Fin c → ℂ := fun k ↦ (ε : ℂ) - Complex.I * (r k : ℂ)
  let w : Fin c → ℂ := fun k ↦ (β.gamma2 : ℂ) * z k
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  have hw_re : ∀ k : Fin c, 0 < (w k).re := fun k ↦ by
    rw [show (w k).re = (β.gamma2 : ℝ) * ε by simp [w, z, mul_re]]; exact mul_pos hg2 hε
  have hdiag : (∏ k : Fin c, ∫ t in Set.Ioi (0 : ℝ), wFac β c a ε r (Sum.inl k) t) =
      ∏ k : Fin c, (Real.Gamma (b * ((a - k.1 : ℕ) : ℝ) / 2) : ℂ) *
        w k ^ (-((b * ((a - k.1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) :=
    prod_congr rfl fun k _ ↦ integral_Ioi_rpow_mul_cexp_neg_sq (by
      have hβ : (0 : ℝ) < b := Nat.cast_pos.mpr β.pos
      have hak : (0 : ℝ) < (a - k.1 : ℕ) := Nat.cast_pos.mpr (by have := k.isLt; omega)
      positivity) (hw_re k)
  have hoff : (∏ p : DysonUpperPair c, ∏ q : Fin (β : ℕ),
        ∫ t in Set.univ, wFac β c a ε r (Sum.inr (p, q)) t) =
      ∏ k : Fin c, (((Real.pi ^ (b * (k.1 : ℝ) / 2) : ℝ) : ℂ) *
        w k ^ (-((b * (k.1 : ℝ) / 2 : ℝ) : ℂ))) := by
    have h1 : ∀ p : DysonUpperPair c, (∏ q : Fin (β : ℕ), ∫ t in Set.univ,
        wFac β c a ε r (Sum.inr (p, q)) t) =
        ((Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * w p.snd ^ (-(1 / 2 : ℂ))) ^ (β : ℕ) := fun p ↦ by
      simp only [wFac, prod_const, Finset.card_univ, Fintype.card_fin, Measure.restrict_univ]
      congr 1; rw [show (fun t : ℝ ↦ Complex.exp (-((β.gamma2 : ℂ) * ((ε : ℂ) -
          Complex.I * (r p.snd : ℂ))) * (t : ℂ) ^ 2)) =
        fun t : ℝ ↦ Complex.exp (-w p.snd * (t : ℂ) ^ 2) from rfl,
        integral_gaussian_complex (hw_re p.snd)]
      simpa [w, z] using cpow_ofReal_pos_div_re_pos pi_pos (hw_re p.snd) (1 / 2 : ℂ)
    simp_rw [h1]; let eIio : DysonUpperPair c ≃ Σ k : Fin c, Finset.Iio k :=
      { toFun := fun p ↦ ⟨p.snd, ⟨p.fst, Finset.mem_Iio.mpr p.lt⟩⟩
        invFun := fun s ↦ ⟨s.2.1, s.1, Finset.mem_Iio.mp s.2.2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.prod_equiv eIio _ (fun s ↦
      ((Real.pi : ℂ) ^ ((1 / 2 : ℝ) : ℂ) * w s.1 ^ (-(1 / 2 : ℂ))) ^ (β : ℕ))
      (fun ⟨_, _, _⟩ ↦ rfl), Fintype.prod_sigma]; refine prod_congr rfl fun k _ ↦ ?_; dsimp only
    rw [prod_const, Finset.card_univ, Fintype.card_coe, Fin.card_Iio, ← pow_mul, mul_pow]; congr 1
    · rw [← ofReal_cpow pi_pos.le, ← ofReal_pow, ← rpow_natCast, ← rpow_mul pi_pos.le]
      congr 2; push_cast [b]; ring
    · rw [← Complex.cpow_nat_mul]; congr 1; push_cast [b]; ring
  rw [hdiag, hoff, ← prod_mul_distrib, ← wishart_const β c a hca, ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  have hw0 : w k ≠ 0 := fun h ↦ by have := hw_re k; simp [h] at this
  have hz0 : z k ≠ 0 := fun h ↦ by have := hw_re k; simp [w, h] at this
  have hmul : w k ^ (-((b * ((a - k.1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
      w k ^ (-((b * (k.1 : ℝ) / 2 : ℝ) : ℂ)) =
      (((β.gamma2 : ℝ) ^ (-(b * (a : ℝ) / 2)) : ℝ) : ℂ) *
        z k ^ (-((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ))) := by
    rw [← Complex.cpow_add _ _ hw0, show -((b * ((a - k.1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) +
        -((b * (k.1 : ℝ) / 2 : ℝ) : ℂ) = (-(b * (a : ℝ) / 2) : ℂ) by
      rw [Nat.cast_sub (le_trans k.isLt.le hca)]; push_cast; ring]
    have hexp2 : (-(b * (a : ℝ) / 2) : ℂ) = -((β.gamma2 : ℂ) * (a : ℂ) / (β.gamma1 : ℂ)) := by
      have hrel : (b : ℂ) * (β.gamma1 : ℂ) = 2 * (β.gamma2 : ℂ) := by
        dsimp [b]; exact_mod_cast β.beta_mul_gamma1_eq_two_mul_gamma2
      have hg1 : (β.gamma1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr β.gamma1_pos.ne'
      field_simp [hg1]; linear_combination -(a : ℂ) * hrel
    rw [show w k = ((β.gamma2 : ℝ) : ℂ) * z k by simp [w], cpow_ofReal_pos_mul hg2 hz0, hexp2]
    congr 1; rw [← hexp2, ofReal_cpow hg2.le]; push_cast; rfl
  rw [mul_mul_mul_comm, hmul]; push_cast; ring

end PaperLib.ProbabilityTheory
