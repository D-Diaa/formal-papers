module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.SekiguchiDunkl
public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import PaperLib.Combinatorics.SymmetricFunction.Jack.Dunkl
import PaperLib.Combinatorics.SymmetricFunction.Jack.DunklGaussianPairing
import PaperLib.Probability.RandomMatrix.DysonSpectral
import PaperLib.Probability.RandomMatrix.DysonTraceInner
import Mathlib.MeasureTheory.Group.Integral

/-!
# Dyson Matrix Bessel Polynomials and Sekiguchi--Dunkl Eigenvalue Equation

Constructs the homogeneous degree-$m$ symmetric Taylor polynomials `dysonBesselPoly` of the
Dyson matrix Bessel function across all three symmetry classes $\beta \in \{1, 2, 4\}$ by
averaging linear powers over `DysonUnitaryGroup βtilde d` and restricting to the diagonal locus,
establishes their reproducing property with respect to the Dunkl--Gaussian inner product via the
invariant lift pairing of `DysonTraceInner`, and derives the exact polynomial Dunkl product and
Sekiguchi determinant eigenvalue equations. All results rely only on standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.dysonBesselPoly`: homogeneous degree-$m$ symmetric polynomial
  representing the $m$-th Taylor polynomial of the Dyson matrix Bessel function.

## Main results

- `PaperLib.ProbabilityTheory.dysonBesselPoly_isHomogeneous`,
  `PaperLib.ProbabilityTheory.dysonBesselPoly_isSymmetric`: homogeneity of degree $m$ and
  permutation symmetry of `dysonBesselPoly`.
- `PaperLib.ProbabilityTheory.eval_dysonBesselPoly`: integral evaluation formula identifying
  `dysonBesselPoly` with the Haar average of the normalized trace power.
- `PaperLib.ProbabilityTheory.prodDunklOp_dysonBesselPoly`: exact Dunkl product operator
  eigenvalue equation $\prod_i T_i^{(\tilde{\beta}/2)} B_{\tilde{\beta}, d, m, s} =
  (\prod_i s_i) B_{\tilde{\beta}, d, m - d, s}$ for $d \le m$ (and $0$ for $m < d$).
- `PaperLib.ProbabilityTheory.sekiguchiPolyDet_dysonBesselPoly`: exact polynomial Sekiguchi
  determinant eigenvalue equation for `dysonBesselPoly β.dual d m s` across $\beta \in \{1, 2, 4\}$.

## References

- J. Sekiguchi, *Zonal spherical functions on some symmetric spaces*, Publ. RIMS Kyoto Univ. 12
  (1977), 455–459.
- C. F. Dunkl, *Integral kernels with reflection group invariance*, Canad. J. Math. 43 (1991),
  1213–1227.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995.
- T. Guhr and H. Kohler, *Recursive construction for a class of radial functions I — Ordinary
  space*, J. Math. Phys. 43 (2002), 2707–2740.
- P. J. Forrester, *Log-Gases and Random Matrices*, London Math. Soc. Monogr. Ser. 34, Princeton
  University Press, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open MvPolynomial (C X pderiv monomial eval homogeneousComponent dunklOp)
open PaperLib.MvPolynomial (dunklHeat dunklGaussConst dunklGaussInner prodDunklOp
  sekiguchiPolyDet vandermondeDesc)
open scoped BigOperators Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

private abbrev DMat (β : DysonIndex) (d : ℕ) :=
  Matrix (Fin (β.gamma2 * d)) (Fin (β.gamma2 * d)) ℂ

/-! ### Section 1: Homogeneous Matrix Bessel Polynomials -/

private lemma continuous_sum_finset {α ι M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) (g : ι → α → M)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∑ i ∈ s, g i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons x s _ ih => simp only [Finset.sum_cons]; exact
      (hg x (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma dysonConjLinearEquiv_inv_mul (β : DysonIndex) {d : ℕ}
    (V U : DysonUnitaryGroup β d) (H₁ H₂ : DysonHermMatrix β d) :
    dysonTraceInner β (dysonConjLinearEquiv β d V H₁) (dysonConjLinearEquiv β d U H₂) =
      dysonTraceInner β H₁ (dysonConjLinearEquiv β d (V⁻¹ * U) H₂) := by
  rw [← dysonTraceInner_conj β V⁻¹]; congr 1
  · ext a b; simp only [dysonConjLinearEquiv_coe, DysonUnitaryGroup.coe_inv, star_star,
      Matrix.mul_assoc]
    rw [DysonUnitaryGroup.star_mul_self V, Matrix.mul_one, ← Matrix.mul_assoc,
      DysonUnitaryGroup.star_mul_self V, Matrix.one_mul]
  · ext a b; simp only [dysonConjLinearEquiv_coe, DysonUnitaryGroup.coe_mul, star_mul,
      Matrix.mul_assoc]

private lemma homogeneousComponent_of_isHomogeneous {n k m : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous k) : homogeneousComponent m P = if k = m then P else 0 := by
  ext α; rw [MvPolynomial.coeff_homogeneousComponent]
  have hdeg : P.coeff α ≠ 0 → Finsupp.degree α = k := fun hne ↦ by
    change α.sum (fun _ c ↦ c) = k; simpa [Finsupp.weight_apply] using hP hne
  split_ifs with h1 h2 h2
  · rfl
  · by_contra hne; exact h2 ((hdeg hne).symm.trans h1)
  · subst h2; by_contra hne; exact h1 (hdeg (Ne.symm hne))
  · simp

private lemma homogeneousComponent_eq_zero_of_lt {n m : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hm : P.totalDegree < m) : homogeneousComponent m P = 0 := by
  ext α; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hα
  · exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt
      (by change P.totalDegree < Finsupp.degree α; omega)
  · rfl

private def monoFinset (n m : ℕ) : Finset (Fin n →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).image
    Finsupp.equivFunOnFinite.symm).filter fun α ↦ α.sum (fun _ k ↦ k) = m

private lemma mem_monoFinset_iff {n m : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ monoFinset n m ↔ α.sum (fun _ k ↦ k) = m := by
  simp only [monoFinset, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hsum; refine ⟨fun i ↦ α i, fun i ↦ ?_, by ext i; rfl⟩
  dsimp only; have hle : α i ≤ α.sum (fun _ k ↦ k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma eq_sum_monoFinset_of_isHomogeneous {n m : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsHomogeneous m) : P = ∑ α ∈ monoFinset n m, monomial α (P.coeff α) := by
  conv_lhs => rw [P.as_sum]
  refine Finset.sum_subset (fun α hα ↦ mem_monoFinset_iff.mpr ?_) fun α _ hα ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hα, map_zero]
  simpa [Finsupp.weight_apply] using hP (MvPolynomial.mem_support_iff.mp hα)

private abbrev linPow {n : ℕ} (c : Fin n → ℝ) (m : ℕ) : MvPolynomial (Fin n) ℝ :=
  (∑ i : Fin n, C (c i) * X i) ^ m

private lemma isHomogeneous_linPow {n : ℕ} (c : Fin n → ℝ) (m : ℕ) :
    (linPow c m).IsHomogeneous m := by
  have h1 : (∑ i : Fin n, C (c i) * X i).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
      simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin n) (c i)).mul
        (MvPolynomial.isHomogeneous_X ℝ i)
  simpa only [one_mul] using h1.pow m

private lemma continuous_coeff_linPow (n m : ℕ) (α : Fin n →₀ ℕ) :
    Continuous fun c : Fin n → ℝ ↦ (linPow c m).coeff α := by
  induction m generalizing α with
  | zero => simp only [linPow, pow_zero]; exact continuous_const
  | succ m ih =>
    have hstep : ∀ c : Fin n → ℝ, (linPow c (m + 1)).coeff α =
        ∑ i : Fin n, c i * (if i ∈ α.support then (linPow c m).coeff (α - Finsupp.single i 1)
          else 0) := fun c ↦ by
      rw [linPow, pow_succ', Finset.sum_mul, MvPolynomial.coeff_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_assoc, MvPolynomial.coeff_C_mul]; congr 1; rw [mul_comm, MvPolynomial.coeff_mul_X']
    simp_rw [hstep]
    refine continuous_sum_finset Finset.univ _ fun i _ ↦ (continuous_apply i).mul ?_
    split_ifs
    · exact ih _
    · exact continuous_const

private def avgPowLinearPoly {K : Type*} [MeasurableSpace K]
    (μ : Measure K) {n : ℕ} (m : ℕ) (a : K → Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ monoFinset n m, monomial α (((m.factorial : ℝ))⁻¹ * ∫ u : K, (linPow (a u) m).coeff α ∂μ)

private lemma isHomogeneous_avgPowLinearPoly {K : Type*} [MeasurableSpace K]
    (μ : Measure K) {n : ℕ} (m : ℕ) (a : K → Fin n → ℝ) :
    (avgPowLinearPoly μ m a).IsHomogeneous m := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα α' hα' ↦ ?_
  rw [MvPolynomial.coeff_monomial] at hα'; split_ifs at hα' with h
  · subst h; simpa [Finsupp.weight_apply] using mem_monoFinset_iff.mp hα
  · exact absurd rfl hα'

private lemma eval_avgPowLinearPoly {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] {n : ℕ} (m : ℕ)
    (a : K → Fin n → ℝ) (ha : Continuous a) (x : Fin n → ℝ) :
    eval x (avgPowLinearPoly μ m a) =
      ((m.factorial : ℝ))⁻¹ * ∫ u : K, (∑ i : Fin n, x i * a u i) ^ m ∂μ := by
  have hint : ∀ α : Fin n →₀ ℕ,
      Integrable (fun u : K ↦ (linPow (a u) m).coeff α * ∏ i : Fin n, x i ^ α i) μ := fun α ↦
    (((continuous_coeff_linPow n m α).comp ha).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [avgPowLinearPoly, map_sum, Finset.sum_congr rfl fun α _ ↦ by
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        mul_assoc, ← integral_mul_const],
    ← Finset.mul_sum, ← integral_finsetSum _ fun α _ ↦ hint α]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_); dsimp only
  have heval := congrArg (eval x)
    (eq_sum_monoFinset_of_isHomogeneous (isHomogeneous_linPow (a u) m)); rw [map_sum] at heval
  rw [show ∑ α ∈ monoFinset n m, (linPow (a u) m).coeff α * ∏ i : Fin n, x i ^ α i =
        ∑ α ∈ monoFinset n m, eval x (monomial α ((linPow (a u) m).coeff α)) from
      Finset.sum_congr rfl fun α _ ↦ by
        rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)],
    ← heval, linPow, map_pow, map_sum]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma continuous_orthoConjDiag (β : DysonIndex) (d : ℕ) (s : Fin d → ℝ) :
    Continuous fun U : DysonUnitaryGroup β d ↦
      dysonOrthoEquiv β d (dysonConjLinearEquiv β d U (dysonDiagHerm β s)) := by
  refine (continuous_dysonOrthoEquiv β d).comp (continuous_induced_rng.mpr ?_)
  have hU : Continuous fun U : DysonUnitaryGroup β d ↦ (U : DMat β d) := continuous_subtype_val
  rw [show (Subtype.val ∘ fun U : DysonUnitaryGroup β d ↦
      dysonConjLinearEquiv β d U (dysonDiagHerm β s)) = fun U : DysonUnitaryGroup β d ↦
      (U : DMat β d) * (dysonDiagHerm β s : DMat β d) * star (U : DMat β d) from
    funext fun U ↦ dysonConjLinearEquiv_coe β d U _]
  exact (hU.mul continuous_const).mul hU.star

private def dysonBesselLift (β : DysonIndex) (d m : ℕ) (s : Fin d → ℝ) :
    MvPolynomial (Fin (β.realDimHerm d)) ℝ :=
  avgPowLinearPoly (dysonUnitaryHaarMeasure β d) m
    (fun U ↦ dysonOrthoEquiv β d (dysonConjLinearEquiv β d U (dysonDiagHerm β s)))

private lemma eval_dysonBesselLift (β : DysonIndex) (d m : ℕ) (s : Fin d → ℝ)
    (H : DysonHermMatrix β d) :
    eval (dysonOrthoEquiv β d H) (dysonBesselLift β d m s) = ((m.factorial : ℝ))⁻¹ *
      ∫ U : DysonUnitaryGroup β d,
        (dysonTraceInner β H (dysonConjLinearEquiv β d U (dysonDiagHerm β s))) ^ m
        ∂(dysonUnitaryHaarMeasure β d) := by
  rw [dysonBesselLift, eval_avgPowLinearPoly _ m _ (continuous_orthoConjDiag β d s)]
  simp_rw [dysonTraceInner_eq_dot_dysonOrthoEquiv]

private lemma dysonBesselLift_isConjInv (β : DysonIndex) (d m : ℕ) (s : Fin d → ℝ)
    (V : DysonUnitaryGroup β d) (H : DysonHermMatrix β d) :
    eval (dysonOrthoEquiv β d (dysonConjLinearEquiv β d V H)) (dysonBesselLift β d m s) =
      eval (dysonOrthoEquiv β d H) (dysonBesselLift β d m s) := by
  rw [eval_dysonBesselLift, eval_dysonBesselLift]; congr 1
  simp_rw [dysonConjLinearEquiv_inv_mul β V]
  exact integral_mul_left_eq_self (μ := dysonUnitaryHaarMeasure β d)
    (fun U ↦ (dysonTraceInner β H (dysonConjLinearEquiv β d U (dysonDiagHerm β s))) ^ m) V⁻¹

/-- Homogeneous degree-$m$ symmetric polynomial in `Fin d → ℝ` representing the $m$-th Taylor
polynomial of the Dyson matrix Bessel function of index `βtilde` at parameter `s`. -/
def dysonBesselPoly (βtilde : DysonIndex) (d m : ℕ) (s : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  dysonDiagRestrict βtilde d (dysonBesselLift βtilde d m s)

/-- `dysonBesselPoly βtilde d m s` is homogeneous of degree `m`. -/
theorem dysonBesselPoly_isHomogeneous (βtilde : DysonIndex) (d m : ℕ) (s : Fin d → ℝ) :
    (dysonBesselPoly βtilde d m s).IsHomogeneous m :=
  dysonDiagRestrict_isHomogeneous βtilde d m (isHomogeneous_avgPowLinearPoly _ m _)

/-- `dysonBesselPoly βtilde d m s` is a symmetric polynomial in its `d` variables. -/
theorem dysonBesselPoly_isSymmetric (βtilde : DysonIndex) (d m : ℕ) (s : Fin d → ℝ) :
    (dysonBesselPoly βtilde d m s).IsSymmetric :=
  isSymmetric_dysonDiagRestrict βtilde d (dysonBesselLift_isConjInv βtilde d m s)

/-- Integral evaluation formula expressing `dysonBesselPoly βtilde d m s` at `r` as the Haar
average of the $m$-th power of the normalized trace inner product. -/
theorem eval_dysonBesselPoly (βtilde : DysonIndex) (d m : ℕ) (r s : Fin d → ℝ) :
    ((eval r (dysonBesselPoly βtilde d m s) : ℝ) : ℂ) =
      ((m.factorial : ℂ))⁻¹ *
        ∫ U : DysonUnitaryGroup βtilde d,
          ((βtilde.gamma2 : ℂ)⁻¹ * Matrix.trace
            (dysonDiagBlock βtilde (fun i ↦ (r i : ℂ)) *
              (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
              dysonDiagBlock βtilde (fun i ↦ (s i : ℂ)) *
              star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ))) ^ m
          ∂(dysonUnitaryHaarMeasure βtilde d) := by
  rw [dysonBesselPoly, eval_dysonDiagRestrict, eval_dysonBesselLift,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]; congr 1
  rw [show ((∫ U : DysonUnitaryGroup βtilde d, (dysonTraceInner βtilde (dysonDiagHerm βtilde r)
          (dysonConjLinearEquiv βtilde d U (dysonDiagHerm βtilde s))) ^ m
        ∂(dysonUnitaryHaarMeasure βtilde d) : ℝ) : ℂ) =
      ∫ U : DysonUnitaryGroup βtilde d, (((dysonTraceInner βtilde (dysonDiagHerm βtilde r)
          (dysonConjLinearEquiv βtilde d U (dysonDiagHerm βtilde s))) ^ m : ℝ) : ℂ)
        ∂(dysonUnitaryHaarMeasure βtilde d) from
    (integral_ofReal (𝕜 := ℂ) (μ := dysonUnitaryHaarMeasure βtilde d)).symm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_); dsimp only
  rw [Complex.ofReal_pow, ofReal_dysonTraceInner, dysonDiagHerm_coe, dysonConjLinearEquiv_coe,
    dysonDiagHerm_coe]; simp only [Matrix.mul_assoc]

/-! ### Section 2: Euclidean Gaussian Monomial Pairing -/

private lemma dunklOp_zero_eq_pderiv {D : ℕ} (i : Fin D) (f : MvPolynomial (Fin D) ℝ) :
    dunklOp D (0 : ℝ) i f = pderiv i f := by rw [MvPolynomial.dunklOp_def]; simp

private lemma dunklGaussInner_zero_mul_X {D : ℕ} (i : Fin D) (f g : MvPolynomial (Fin D) ℝ) :
    dunklGaussInner D 0 (X i * f) g = dunklGaussInner D 0 f (pderiv i g) := by
  simpa [dunklOp_zero_eq_pderiv] using MvPolynomial.dunklGaussInner_mul_X D 0 i f g

private lemma dunklGaussInner_zero_sum_left {D : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin D) ℝ) (g : MvPolynomial (Fin D) ℝ) :
    dunklGaussInner D 0 (∑ j ∈ s, f j) g = ∑ j ∈ s, dunklGaussInner D 0 (f j) g := by
  induction s using Finset.cons_induction with
  | empty => simpa using MvPolynomial.dunklGaussInner_smul_left D 0 0 0 g
  | cons x s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, MvPolynomial.dunklGaussInner_add_left, ih]

private lemma pderiv_linPow {D : ℕ} (a : Fin D → ℝ) (i : Fin D) (m : ℕ) :
    pderiv i (((m + 1).factorial : ℝ)⁻¹ • linPow a (m + 1)) =
      a i • ((m.factorial : ℝ)⁻¹ • linPow a m) := by
  let L : MvPolynomial (Fin D) ℝ := ∑ j : Fin D, C (a j) * X j
  have hpL : pderiv i L = C (a i) := by
    rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hji ↦ by simp [MvPolynomial.pderiv_X, hji])]; simp [MvPolynomial.pderiv_X]
  change pderiv i (((m + 1).factorial : ℝ)⁻¹ • L ^ (m + 1)) = a i • ((m.factorial : ℝ)⁻¹ • L ^ m)
  rw [Derivation.map_smul, Derivation.leibniz_pow, hpL, Nat.add_sub_cancel, Nat.factorial_succ,
    Nat.cast_mul, mul_inv, nsmul_eq_mul, smul_eq_mul, MvPolynomial.C_eq_smul_one, mul_smul_comm,
    mul_one, mul_smul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ (m + 1), smul_smul,
    smul_smul, smul_smul]
  congr 1; field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]

private lemma dunklGaussInner_zero_linPow {D m : ℕ} (P : MvPolynomial (Fin D) ℝ) (a : Fin D → ℝ) :
    dunklGaussInner D 0 P (((m.factorial : ℝ))⁻¹ • linPow a m) =
      eval a (homogeneousComponent m P) := by
  have h11 : dunklGaussInner D 0 1 1 = 1 := by
    rw [MvPolynomial.dunklGaussInner_def,
      show dunklHeat D (((0 : ℕ) : ℝ) / 2) (-(1 / 2 : ℝ)) 1 = 1 by
        rw [MvPolynomial.dunklHeat_def]; simp [MvPolynomial.totalDegree_one]]
    simpa [← MvPolynomial.dunklGaussConst_def] using
      inv_mul_cancel₀ (MvPolynomial.dunklGaussConst_pos D 0).ne'
  have hr0 : ∀ f, dunklGaussInner D 0 f 0 = 0 := fun f ↦ by
    simpa using MvPolynomial.dunklGaussInner_smul_right D 0 0 f 0
  have hmon : ∀ (k : ℕ) (α : Fin D →₀ ℕ), α.sum (fun _ n ↦ n) = k → ∀ n : ℕ,
      dunklGaussInner D 0 (monomial α 1) (((n.factorial : ℝ))⁻¹ • linPow a n) =
        if k = n then ∏ j : Fin D, a j ^ α j else 0 := fun k ↦ by
    induction k with
    | zero =>
      intro α hα n
      have hα0 : α = 0 := Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero <| by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hα
        exact hα ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      subst hα0; cases n with
      | zero => simp [MvPolynomial.monomial_zero', h11]
      | succ n =>
        simp only [Nat.zero_ne_add_one, ↓reduceIte, MvPolynomial.monomial_zero', map_one, linPow]
        rw [MvPolynomial.dunklGaussInner_comm, pow_succ', Finset.sum_mul, Finset.smul_sum,
          dunklGaussInner_zero_sum_left]
        exact Finset.sum_eq_zero fun j _ ↦ by
          rw [mul_assoc, MvPolynomial.C_mul', smul_smul, MvPolynomial.dunklGaussInner_smul_left,
            dunklGaussInner_zero_mul_X, Derivation.map_one_eq_zero, hr0, mul_zero]
    | succ k ih =>
      intro α hα n
      obtain ⟨i, hi⟩ : ∃ i : Fin D, 0 < α i := by
        by_contra hall; push Not at hall
        have h0 : α = 0 := Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero (hall i); subst h0; simp at hα
      let α' := α - Finsupp.single i 1
      have hα_eq : α = Finsupp.single i 1 + α' := Finsupp.ext fun j ↦ by
        simp only [α', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hji <;> [ (subst hji; omega); simp ]
      have hα'_sum : α'.sum (fun _ n ↦ n) = k := by
        rw [hα_eq, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl] at hα; omega
      rw [show monomial α (1 : ℝ) = X i * monomial α' 1 by
            rw [hα_eq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul],
        dunklGaussInner_zero_mul_X]
      cases n with
      | zero => simp [linPow, Derivation.map_one_eq_zero, hr0]
      | succ n =>
        rw [pderiv_linPow, MvPolynomial.dunklGaussInner_smul_right, ih α' hα'_sum n]
        by_cases hkn : k = n
        · subst hkn; simp only [↓reduceIte]; symm
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]; congr 1
          · rw [hα_eq, Finsupp.add_apply, Finsupp.single_eq_same, add_comm, pow_succ']
          · exact Finset.prod_congr rfl fun j hj ↦ by
              rw [hα_eq, Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj),
                zero_add]
        · simp [hkn]
  have hhom : ∀ (k : ℕ) (Q : MvPolynomial (Fin D) ℝ), Q.IsHomogeneous k →
      dunklGaussInner D 0 Q (((m.factorial : ℝ))⁻¹ • linPow a m) =
        if k = m then eval a Q else 0 := fun k Q hQ ↦ by
    conv_lhs => rw [Q.as_sum]
    rw [dunklGaussInner_zero_sum_left, Finset.sum_congr rfl fun α hα ↦ by
      rw [show monomial α (Q.coeff α) = Q.coeff α • monomial α 1 by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
        MvPolynomial.dunklGaussInner_smul_left, hmon k α
          (by simpa [Finsupp.weight_apply] using hQ (MvPolynomial.mem_support_iff.mp hα)) m]]
    split_ifs <;> [ rw [MvPolynomial.eval_eq']; simp ]
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
  rw [dunklGaussInner_zero_sum_left,
    Finset.sum_congr rfl fun k _ ↦ hhom k _ (MvPolynomial.homogeneousComponent_isHomogeneous k P)]
  by_cases hm : m ∈ Finset.range (P.totalDegree + 1)
  · rw [Finset.sum_eq_single_of_mem m hm (fun k _ hkm ↦ by simp [hkm])]; simp
  · rw [homogeneousComponent_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hm; omega),
      map_zero]
    exact Finset.sum_eq_zero fun k hk ↦ by
      simp only [Finset.mem_range] at hk hm; simp [show k ≠ m by omega]

/-! ### Section 3: Reproducing Property and Sekiguchi--Dunkl Eigenvalue Equation -/

private lemma dunklGaussInner_dysonBesselPoly (βtilde : DysonIndex) (d m : ℕ) (s : Fin d → ℝ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p.IsSymmetric) :
    dunklGaussInner d (βtilde : ℕ) p (dysonBesselPoly βtilde d m s) =
      eval s (homogeneousComponent m p) := by
  let D := βtilde.realDimHerm d; let μU := dysonUnitaryHaarMeasure βtilde d
  let P := dysonInvariantLift βtilde d p hp
  let a : DysonUnitaryGroup βtilde d → Fin D → ℝ :=
    fun U ↦ dysonOrthoEquiv βtilde d (dysonConjLinearEquiv βtilde d U (dysonDiagHerm βtilde s))
  rw [← dunklGaussInner_zero_dysonInvariantLift βtilde d hp
      (dysonBesselPoly_isSymmetric βtilde d m s),
    show dysonInvariantLift βtilde d (dysonBesselPoly βtilde d m s)
        (dysonBesselPoly_isSymmetric βtilde d m s) = dysonBesselLift βtilde d m s from
      dysonInvariantLift_dysonDiagRestrict βtilde d (dysonBesselLift_isConjInv βtilde d m s)]
  have hint : ∀ α : Fin D →₀ ℕ, Integrable (fun U : DysonUnitaryGroup βtilde d ↦
      (linPow (a U) m).coeff α * dunklGaussInner D 0 P (monomial α 1)) μU := fun α ↦
    (((continuous_coeff_linPow D m α).comp (continuous_orthoConjDiag βtilde d s)).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum_r : ∀ (t : Finset (Fin D →₀ ℕ)) (f : (Fin D →₀ ℕ) → MvPolynomial (Fin D) ℝ),
      dunklGaussInner D 0 P (∑ α ∈ t, f α) = ∑ α ∈ t, dunklGaussInner D 0 P (f α) := fun t f ↦ by
    rw [MvPolynomial.dunklGaussInner_comm, dunklGaussInner_zero_sum_left]
    exact Finset.sum_congr rfl fun _ _ ↦ MvPolynomial.dunklGaussInner_comm D 0 _ _
  have hmon_smul : ∀ (α : Fin D →₀ ℕ) (c : ℝ),
      dunklGaussInner D 0 P (monomial α c) = c * dunklGaussInner D 0 P (monomial α 1) :=
    fun α c ↦ by
      rw [show monomial α c = c • monomial α 1 by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
        MvPolynomial.dunklGaussInner_smul_right]
  change dunklGaussInner D 0 P (avgPowLinearPoly μU m a) = _
  rw [avgPowLinearPoly, hsum_r,
    Finset.sum_congr rfl fun α _ ↦ by rw [hmon_smul, mul_assoc, ← integral_mul_const],
    ← Finset.mul_sum, ← integral_finsetSum _ fun α _ ↦ hint α, ← integral_const_mul]
  have heval_U : ∀ U : DysonUnitaryGroup βtilde d,
      ((m.factorial : ℝ))⁻¹ * ∑ α ∈ monoFinset D m,
          (linPow (a U) m).coeff α * dunklGaussInner D 0 P (monomial α 1) =
        eval s (homogeneousComponent m p) := fun U ↦ by
    rw [show ((m.factorial : ℝ))⁻¹ * ∑ α ∈ monoFinset D m,
          (linPow (a U) m).coeff α * dunklGaussInner D 0 P (monomial α 1) =
        dunklGaussInner D 0 P (((m.factorial : ℝ))⁻¹ • linPow (a U) m) by
      rw [MvPolynomial.dunklGaussInner_smul_right]; congr 1
      conv_rhs => rw [eq_sum_monoFinset_of_isHomogeneous (isHomogeneous_linPow (a U) m), hsum_r]
      exact Finset.sum_congr rfl fun α _ ↦ (hmon_smul α _).symm,
      dunklGaussInner_zero_linPow P (a U)]
    change eval (dysonOrthoEquiv βtilde d
        (dysonConjLinearEquiv βtilde d U (dysonDiagHerm βtilde s)))
      (homogeneousComponent m P) = _
    rw [eval_homogeneousComponent_dysonInvariantLift_conj βtilde d m p hp U
        (dysonDiagHerm βtilde s), ← eval_dysonDiagRestrict,
      dysonDiagRestrict_homogeneousComponent, dysonDiagRestrict_dysonInvariantLift]
  rw [integral_congr_ae (Filter.Eventually.of_forall heval_U), integral_const]; simp [μU]

/-- Exact Dunkl product operator eigenvalue equation for `dysonBesselPoly βtilde d m s`. -/
theorem prodDunklOp_dysonBesselPoly (βtilde : DysonIndex) (d m : ℕ) (s : Fin d → ℝ) :
    prodDunklOp d ((βtilde : ℝ) / 2) (dysonBesselPoly βtilde d m s) =
      if d ≤ m then (∏ i : Fin d, s i) • dysonBesselPoly βtilde d (m - d) s else 0 := by
  split_ifs with hdm
  · refine MvPolynomial.eq_of_dunklGaussInner_eq_isSymmetric d (βtilde : ℕ)
      (MvPolynomial.isSymmetric_prodDunklOp d _ (dysonBesselPoly_isSymmetric βtilde d m s))
      ((dysonBesselPoly_isSymmetric βtilde d (m - d) s).smul _) fun p hp ↦ ?_
    have hprod_sym : (∏ i : Fin d, (X i : MvPolynomial (Fin d) ℝ)).IsSymmetric := fun σ ↦ by
      rw [map_prod]; exact Fintype.prod_equiv σ _ _ fun _ ↦ by simp
    have hprod_hom : (∏ i : Fin d, (X i : MvPolynomial (Fin d) ℝ)).IsHomogeneous d := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
        MvPolynomial.IsHomogeneous.prod Finset.univ (fun i : Fin d ↦ (X i : MvPolynomial (Fin d) ℝ))
          (fun _ ↦ 1) fun i _ ↦ MvPolynomial.isHomogeneous_X ℝ i
    have hcomp_mul : homogeneousComponent m ((∏ i : Fin d, (X i : MvPolynomial (Fin d) ℝ)) * p) =
        (∏ i : Fin d, X i) * homogeneousComponent (m - d) p := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, Finset.mul_sum, map_sum]
      rw [Finset.sum_congr rfl fun k _ ↦ homogeneousComponent_of_isHomogeneous
        (hprod_hom.mul (MvPolynomial.homogeneousComponent_isHomogeneous k p))]
      by_cases hmem : m - d ∈ Finset.range (p.totalDegree + 1)
      · rw [Finset.sum_eq_single_of_mem (m - d) hmem
            (fun k _ hk ↦ by simp [show d + k ≠ m by omega]),
          ite_eq_left_iff.mpr fun h ↦ absurd (Nat.add_sub_of_le hdm) h]
      · rw [homogeneousComponent_eq_zero_of_lt
            (by simp only [Finset.mem_range, not_lt] at hmem; omega), mul_zero]
        exact Finset.sum_eq_zero fun k hk ↦ by
          simp only [Finset.mem_range] at hk hmem; simp [show d + k ≠ m by omega]
    rw [MvPolynomial.prodDunklOp_def, ← MvPolynomial.dunklGaussInner_mul_prod_X,
      dunklGaussInner_dysonBesselPoly βtilde d m s (hprod_sym.mul hp), hcomp_mul, map_mul,
      map_prod, MvPolynomial.dunklGaussInner_smul_right,
      dunklGaussInner_dysonBesselPoly βtilde d (m - d) s hp]; simp only [MvPolynomial.eval_X]
  · exact MvPolynomial.prodDunklOp_eq_zero_of_isHomogeneous_lt d _ (by omega)
      (dysonBesselPoly_isHomogeneous βtilde d m s)

/-- Exact polynomial Sekiguchi determinant eigenvalue equation for the homogeneous degree-$m$
Taylor polynomials `dysonBesselPoly β.dual d m s` across all three Dyson classes
$\beta \in \{1, 2, 4\}$. -/
theorem sekiguchiPolyDet_dysonBesselPoly (β : DysonIndex) (d m : ℕ) (s : Fin d → ℝ) :
    sekiguchiPolyDet d (2 / (β : ℝ)) (dysonBesselPoly β.dual d m s) =
      if d ≤ m then (∏ i : Fin d, s i) • (vandermondeDesc d * dysonBesselPoly β.dual d (m - d) s)
      else 0 := by
  have hθ : ((β.dual : ℕ) : ℝ) / 2 = 2 / ((β : ℕ) : ℝ) := by
    rcases β.eq_cases with rfl | rfl | rfl <;> norm_num
  rw [MvPolynomial.sekiguchiPolyDet_eq_vandermondeDesc_mul_prodDunklOp _ _
    (dysonBesselPoly_isSymmetric β.dual d m s), ← hθ, prodDunklOp_dysonBesselPoly]
  split_ifs <;> simp

end PaperLib.ProbabilityTheory
