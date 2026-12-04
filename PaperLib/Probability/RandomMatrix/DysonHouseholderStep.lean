module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.DysonSpectral
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Dyson Eigenvalues, Invariant Gaussian Ensembles, and Householder Reflection Steps

This module develops the spectral, measure-theoretic, and single-column Householder reflection
foundations for classical Gaussian Dyson ensembles of symmetry index $\beta \in \{1, 2, 4\}$
(GOE, GUE, GSE). All results rely only on standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.dysonHermEigenvalues`: the $N$ ordered real eigenvalues (in
  nonincreasing order, factoring out Kramers multiplicity $\gamma_2(\beta)$) of a Dyson Hermitian
  matrix `H : DysonHermMatrix β N`.
* `PaperLib.ProbabilityTheory.dysonGaussianDensityReal`: the canonical Gaussian probability
  density on `DysonHermMatrix β N` proportional to $\exp(-\mathrm{Re}\,\mathrm{Tr}(H^2)/2)$.
* `PaperLib.ProbabilityTheory.dysonHermGaussianMeasure`: the canonical invariant Gaussian
  probability measure on `DysonHermMatrix β N`.

## Main results

* `PaperLib.ProbabilityTheory.continuous_dysonHermEigenvalues`,
  `PaperLib.ProbabilityTheory.dysonHermEigenvalues_antitone`,
  `PaperLib.ProbabilityTheory.dysonHermEigenvalues_conj`: continuity, monotonicity, and Dyson
  unitary conjugation invariance of `dysonHermEigenvalues`.
* `PaperLib.ProbabilityTheory.dysonHermEigenvalues_dysonDiagBlock_antitone` and
  `PaperLib.ProbabilityTheory.sum_sq_dysonHermEigenvalues`: spectral recovery on block-diagonal
  matrices and the trace-square identity
  $\gamma_2(\beta) \sum_i \lambda_i(H)^2 = \mathrm{Re}\,\mathrm{Tr}(H^2)$.
* `PaperLib.ProbabilityTheory.dysonHermGaussianMeasure_eq_map_pi`,
  `PaperLib.ProbabilityTheory.instIsProbabilityMeasureDysonHermGaussianMeasure`, and
  `PaperLib.ProbabilityTheory.map_dysonConj_dysonGaussianMeasure`: product-Gaussian coordinate
  representation, probability normalization, and unitary conjugation invariance of
  `dysonHermGaussianMeasure`.
* `PaperLib.ProbabilityTheory.exists_unitary_householder` and
  `PaperLib.ProbabilityTheory.exists_symplectic_householder`: existence of single-column real
  orthogonal, complex unitary, and compact symplectic Householder reflections aligning a vector
  with the first standard basis direction.

## References

* A. S. Householder, *Unitary triangularization of a nonsymmetric matrix*, J. ACM 5 (1958),
  339--342.
* I. Dumitriu and A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830--5847.
* M. L. Mehta, *Random Matrices*, 3rd ed., Pure and Applied Mathematics 142, Elsevier/Academic
  Press, Amsterdam, 2004.
* P. J. Forrester, *Log-Gases and Random Matrices*, London Mathematical Society Monographs
  Series 34, Princeton University Press, Princeton, NJ, 2010.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology
open Matrix (fromBlocks diagonal vecMulVec)
open scoped BigOperators ENNReal Matrix NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

private abbrev DysonStepMat (β : DysonIndex) (N : ℕ) :=
  Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ

/-! ### Section 1: Dyson Hermitian Eigenvalues and Spectral Identities -/

/-- The $N$ ordered real eigenvalues (in nonincreasing order, factoring out Kramers multiplicity
$\gamma_2(\beta)$) of a Dyson Hermitian matrix `H : DysonHermMatrix β N`. -/
def dysonHermEigenvalues (β : DysonIndex) (N : ℕ) (H : DysonHermMatrix β N) (i : Fin N) : ℝ :=
  H.isHermitian.eigenvalues₀
    ⟨β.gamma2 * i.1, by rw [Fintype.card_fin]; exact Nat.mul_lt_mul_of_pos_left i.isLt β.gamma2_pos⟩

/-- Definitional expansion of `dysonHermEigenvalues`. -/
theorem dysonHermEigenvalues_def (β : DysonIndex) (N : ℕ) (H : DysonHermMatrix β N) (i : Fin N) :
    dysonHermEigenvalues β N H i = H.isHermitian.eigenvalues₀ ⟨β.gamma2 * i.1, by
        rw [Fintype.card_fin]; exact Nat.mul_lt_mul_of_pos_left i.isLt β.gamma2_pos⟩ := by
  rfl

/-- Continuity of the ordered Dyson Hermitian eigenvalue map `dysonHermEigenvalues β N`. -/
@[fun_prop] theorem continuous_dysonHermEigenvalues (β : DysonIndex) (N : ℕ) :
    Continuous (dysonHermEigenvalues β N) :=
  continuous_pi fun _ ↦ (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    (continuous_subtype_val.subtype_mk (fun H : DysonHermMatrix β N ↦ H.isHermitian)))

/-- The ordered Dyson Hermitian eigenvalues `dysonHermEigenvalues β N H` are nonincreasing. -/
theorem dysonHermEigenvalues_antitone (β : DysonIndex) (N : ℕ) (H : DysonHermMatrix β N) :
    Antitone (dysonHermEigenvalues β N H) := fun _ _ hij ↦
  H.isHermitian.eigenvalues₀_antitone (Nat.mul_le_mul_left β.gamma2 hij)

/-- Conjugation by any element of `DysonUnitaryGroup β N` preserves `dysonHermEigenvalues`. -/
@[simp] theorem dysonHermEigenvalues_conj (β : DysonIndex) (N : ℕ) (U : DysonUnitaryGroup β N)
    (H : DysonHermMatrix β N) :
    dysonHermEigenvalues β N (dysonConjLinearEquiv β N U H) = dysonHermEigenvalues β N H := by
  have heq : (dysonConjLinearEquiv β N U H).isHermitian.eigenvalues₀ = H.isHermitian.eigenvalues₀ :=
    List.ofFn_injective (by
      rw [← (dysonConjLinearEquiv β N U H).isHermitian.sort_roots_charpoly_eq_eigenvalues₀,
        ← H.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, dysonConjLinearEquiv_coe,
        Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, DysonUnitaryGroup.star_mul_self U,
        Matrix.one_mul])
  ext i
  simp only [dysonHermEigenvalues_def, heq]

private lemma list_ofFn_antitone_eq_of_perm {M : ℕ} {f g : Fin M → ℝ}
    (hf : Antitone f) (hg : Antitone g) (hp : (List.ofFn f).Perm (List.ofFn g)) : f = g := by
  have hpw : ∀ {h : Fin M → ℝ}, Antitone h → (List.ofFn h).Pairwise (· ≥ ·) := fun ha ↦
    List.pairwise_iff_getElem.mpr fun _ _ hi hj hij ↦ by
      simp only [List.length_ofFn, List.getElem_ofFn] at hi hj ⊢; exact ha (Fin.mk_le_mk.mpr hij.le)
  exact List.ofFn_injective (hp.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
    (hpw hf) (hpw hg))

private lemma charpoly_dysonDiagBlock_eq_prod (β : DysonIndex) (N : ℕ) (r : Fin N → ℝ) :
    (dysonDiagBlock β (fun i ↦ (r i : ℂ))).charpoly = ∏ k : Fin (β.gamma2 * N),
      (Polynomial.X - Polynomial.C (r ⟨k.1 / β.gamma2, Nat.div_lt_of_lt_mul k.isLt⟩ : ℂ)) := by
  rw [dysonDiagBlock_def, Matrix.charpoly_diagonal]
  rcases Nat.eq_zero_or_pos N with rfl | _
  · simp
  · let e : Fin (β.gamma2 * N) ≃ Fin (β.gamma2 * N) := finProdFinEquiv.symm.trans
      ((Equiv.prodComm _ _).trans
        ((finCongr (mul_comm β.gamma2 N)).trans finProdFinEquiv.symm).symm)
    refine Fintype.prod_equiv e _ _ fun k ↦ ?_
    congr 4; ext; change k.1 % N = (e k).1 / β.gamma2
    rw [show (e k).1 = β.gamma2 * (k.1 % N) + k.1 / N by simp [e, finProdFinEquiv]; ring,
      Nat.mul_add_div β.gamma2_pos,
      Nat.div_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm _ _))), add_zero]

/-- The characteristic polynomial of the block-diagonal Dyson matrix `dysonDiagBlock β g` is the
$\gamma_2(\beta)$-th power of $\prod_{i} (X - g_i)$. -/
theorem charpoly_dysonDiagBlock_eq_pow (β : DysonIndex) (N : ℕ) (g : Fin N → ℝ) :
    (dysonDiagBlock β (fun i ↦ (g i : ℂ))).charpoly =
      (∏ i : Fin N, (Polynomial.X - Polynomial.C (g i : ℂ))) ^ β.gamma2 := by
  rw [charpoly_dysonDiagBlock_eq_prod]
  let e := (finCongr (mul_comm β.gamma2 N)).trans finProdFinEquiv.symm
  rw [← Equiv.prod_comp e.symm, Fintype.prod_prod_type]
  simp_rw [show ∀ (i : Fin N) (j : Fin β.gamma2),
      (⟨(e.symm (i, j)).1 / β.gamma2, Nat.div_lt_of_lt_mul (e.symm (i, j)).isLt⟩ : Fin N) = i from
    fun i j ↦ Fin.ext (by
      change (e.symm (i, j)).1 / β.gamma2 = i.1
      rw [show (e.symm (i, j)).1 = β.gamma2 * i.1 + j.1 by simp [e, finProdFinEquiv]; ring,
        Nat.mul_add_div β.gamma2_pos, Nat.div_eq_of_lt j.isLt, add_zero]),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]

/-- If a Dyson Hermitian matrix `H` has the same characteristic polynomial as the block-diagonal
matrix of a nonincreasing real vector `r`, then its ordered eigenvalues equal `r`. -/
theorem dysonHermEigenvalues_eq_of_charpoly_dysonDiagBlock (β : DysonIndex) (N : ℕ)
    {r : Fin N → ℝ} (hr : Antitone r) (H : DysonHermMatrix β N)
    (hcp : (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ).charpoly =
      (dysonDiagBlock β (fun i ↦ (r i : ℂ))).charpoly) :
    dysonHermEigenvalues β N H = r := by
  let f : Fin (Fintype.card (Fin (β.gamma2 * N))) → ℝ := fun k ↦
    r ⟨k.1 / β.gamma2, Nat.div_lt_of_lt_mul (by simpa using k.isLt)⟩
  have hms : (List.ofFn H.isHermitian.eigenvalues₀ : Multiset ℝ) = (List.ofFn f : Multiset ℝ) := by
    have h1 := congrArg (Multiset.map Complex.re) H.isHermitian.roots_charpoly_eq_eigenvalues₀
    let e := finCongr (Fintype.card_fin (β.gamma2 * N)).symm
    rw [show (H : DysonStepMat β N).charpoly.roots = Finset.univ.val.map
        (fun k : Fin (Fintype.card (Fin (β.gamma2 * N))) ↦ (f k : ℂ)) by
        rw [hcp, charpoly_dysonDiagBlock_eq_prod, Polynomial.roots_prod_X_sub_C_map,
          show (Finset.univ : Finset (Fin (Fintype.card (Fin (β.gamma2 * N))))).val =
            (Finset.univ : Finset (Fin (β.gamma2 * N))).val.map e by simp, Multiset.map_map]; rfl,
      Multiset.map_map, Multiset.map_map] at h1
    simpa [List.ofFn_eq_map, Function.comp_def] using h1.symm
  ext i
  rw [dysonHermEigenvalues_def, list_ofFn_antitone_eq_of_perm
    H.isHermitian.eigenvalues₀_antitone (fun _ _ hab ↦ hr (Nat.div_le_div_right hab))
    (Multiset.coe_eq_coe.mp hms)]
  dsimp only [f]; congr 1; ext; exact Nat.mul_div_right i.1 β.gamma2_pos

/-- Spectral recovery on diagonal blocks: if `H` coincides with `dysonDiagBlock β r` for a
nonincreasing real vector `r`, then `dysonHermEigenvalues β N H = r`. -/
theorem dysonHermEigenvalues_dysonDiagBlock_antitone (β : DysonIndex) (N : ℕ)
    {r : Fin N → ℝ} (hr : Antitone r) (H : DysonHermMatrix β N)
    (hH : (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) =
      dysonDiagBlock β (fun i ↦ (r i : ℂ))) :
    dysonHermEigenvalues β N H = r :=
  dysonHermEigenvalues_eq_of_charpoly_dysonDiagBlock β N hr H (by rw [hH])

/-- Trace-square identity: $\gamma_2(\beta) \sum_{i} \lambda_i(H)^2 = \mathrm{Re}\,\mathrm{Tr}(H^2)$
for every Dyson Hermitian matrix `H : DysonHermMatrix β N`. -/
theorem sum_sq_dysonHermEigenvalues (β : DysonIndex) (N : ℕ) (H : DysonHermMatrix β N) :
    (β.gamma2 : ℝ) * ∑ i : Fin N, dysonHermEigenvalues β N H i ^ 2 =
      (Matrix.trace ((H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
        (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ))).re := by
  obtain ⟨U, r, hH⟩ := exists_dysonUnitaryGroup_conj_dysonDiagBlock β N H
  let l : List ℝ := ((List.ofFn r : Multiset ℝ).sort (· ≥ ·))
  have hlen : l.length = N := by simp [l]
  let r' : Fin N → ℝ := fun i ↦ l.get ⟨i.1, by rw [hlen]; exact i.isLt⟩
  have hr'_perm : (List.ofFn r').Perm (List.ofFn r) := by
    rw [show List.ofFn r' = l from List.ext_get (by simp [hlen]) fun _ _ _ ↦ by simp [r']]
    exact Multiset.coe_eq_coe.mp (Multiset.sort_eq (r := (· ≥ ·)) _)
  have hcp : (H : DysonStepMat β N).charpoly =
      (dysonDiagBlock β (fun i ↦ (r' i : ℂ))).charpoly := by
    rw [hH, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, DysonUnitaryGroup.star_mul_self U,
      Matrix.one_mul, charpoly_dysonDiagBlock_eq_pow, charpoly_dysonDiagBlock_eq_pow]
    congr 1; simp_rw [← Fin.prod_ofFn]
    simpa only [List.map_ofFn, Function.comp_def] using
      (hr'_perm.symm.map (fun x : ℝ ↦ Polynomial.X - Polynomial.C (x : ℂ))).prod_eq
  let Um : DysonStepMat β N := U; let D := dysonDiagBlock β (fun i ↦ (r i : ℂ))
  rw [dysonHermEigenvalues_eq_of_charpoly_dysonDiagBlock β N (fun i j hij ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ (· ≥ ·)))
            i.1 j.1 (by rw [hlen]; exact i.isLt) (by rw [hlen]; exact j.isLt) hlt) H hcp,
    show ∑ i : Fin N, r' i ^ 2 = ∑ i : Fin N, r i ^ 2 by
      simp_rw [← Fin.sum_ofFn]
      simpa only [List.map_ofFn, Function.comp_def] using (hr'_perm.map (· ^ 2)).sum_eq,
    show Matrix.trace ((H : DysonStepMat β N) * (H : DysonStepMat β N)) =
        (β.gamma2 : ℂ) * ∑ i : Fin N, ((r i : ℂ) ^ 2) by
      rw [show (H : DysonStepMat β N) * (H : DysonStepMat β N) = Um * (D * D) * star Um by
          rw [hH]; simp only [Um, D, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (star (U : DysonStepMat β N)), DysonUnitaryGroup.star_mul_self U,
            Matrix.one_mul],
        Matrix.trace_mul_comm _ (star Um), ← Matrix.mul_assoc, DysonUnitaryGroup.star_mul_self U,
        Matrix.one_mul, show D * D = dysonDiagBlock β (fun i ↦ (r i : ℂ) ^ 2) by
          simp only [D, dysonDiagBlock_def, Matrix.diagonal_mul_diagonal]; congr 1; ext; ring,
        trace_dysonDiagBlock]]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq, sq]; simp

/-! ### Section 2: Dyson Gaussian Density and Invariant Probability Measure -/

/-- Canonical Gaussian probability density on `DysonHermMatrix β N` with respect to
`dysonHermVolume β N`, proportional to $\exp(-\mathrm{Re}\,\mathrm{Tr}(H^2)/2)$. -/
def dysonGaussianDensityReal (β : DysonIndex) (N : ℕ) (H : DysonHermMatrix β N) : ℝ :=
  ((2 * Real.pi / (β.gamma2 : ℝ)) ^ ((N : ℝ) / 2) *
    (Real.pi / (β.gamma2 : ℝ)) ^ (((β : ℕ) : ℝ) * (N : ℝ) * ((N : ℝ) - 1) / 4))⁻¹ *
    Real.exp (-(Matrix.trace ((H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
      (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ))).re / 2)

/-- Definitional expansion of `dysonGaussianDensityReal`. -/
theorem dysonGaussianDensityReal_def (β : DysonIndex) (N : ℕ) (H : DysonHermMatrix β N) :
    dysonGaussianDensityReal β N H = ((2 * Real.pi / (β.gamma2 : ℝ)) ^ ((N : ℝ) / 2) *
        (Real.pi / (β.gamma2 : ℝ)) ^ (((β : ℕ) : ℝ) * (N : ℝ) * ((N : ℝ) - 1) / 4))⁻¹ *
        Real.exp (-(Matrix.trace ((H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ) *
          (H : Matrix (Fin (β.gamma2 * N)) (Fin (β.gamma2 * N)) ℂ))).re / 2) := by
  rfl

/-- Strict positivity of the Dyson Gaussian density `dysonGaussianDensityReal β N H`. -/
theorem dysonGaussianDensityReal_pos (β : DysonIndex) (N : ℕ) (H : DysonHermMatrix β N) :
    0 < dysonGaussianDensityReal β N H := by
  rw [dysonGaussianDensityReal_def]
  have : 0 < Real.pi := Real.pi_pos
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  positivity

/-- Measurability of the Dyson Gaussian density `dysonGaussianDensityReal β N`. -/
@[fun_prop] theorem measurable_dysonGaussianDensityReal (β : DysonIndex) (N : ℕ) :
    Measurable (dysonGaussianDensityReal β N) :=
  (continuous_const.mul (Real.continuous_exp.comp ((Complex.continuous_re.comp (by
    change Continuous fun H : DysonHermMatrix β N ↦
      ∑ i : Fin (β.gamma2 * N), ((H : DysonStepMat β N) * (H : DysonStepMat β N)) i i
    fun_prop)).neg.div_const 2))).measurable

/-- Canonical Gaussian probability measure on `DysonHermMatrix β N` (GOE/GUE/GSE). -/
def dysonHermGaussianMeasure (β : DysonIndex) (N : ℕ) : Measure (DysonHermMatrix β N) :=
  (dysonHermVolume β N).withDensity (fun H ↦ ENNReal.ofReal (dysonGaussianDensityReal β N H))

/-- Definitional expansion of `dysonHermGaussianMeasure`. -/
theorem dysonHermGaussianMeasure_def (β : DysonIndex) (N : ℕ) :
    dysonHermGaussianMeasure β N = (dysonHermVolume β N).withDensity
        (fun H ↦ ENNReal.ofReal (dysonGaussianDensityReal β N H)) := by
  rfl

private def coordVarStep (β : DysonIndex) (N : ℕ) (i : Fin (β.realDimHerm N)) : ℝ≥0 :=
  ⟨(dysonHermTraceWeight β N i)⁻¹, inv_nonneg.mpr (dysonHermTraceWeight_pos β N i).le⟩

private lemma gaussianPDFReal_prod_eq_dysonGaussianDensityReal (β : DysonIndex) (N : ℕ)
    (H : DysonHermMatrix β N) :
    (∏ i : Fin (β.realDimHerm N),
      gaussianPDFReal 0 (coordVarStep β N i) (DysonHermMatrix.coordEquiv β N H i)) =
      dysonGaussianDensityReal β N H := by
  have : 0 < Real.pi := Real.pi_pos
  have hg2 : (0 : ℝ) < β.gamma2 := Nat.cast_pos.mpr β.gamma2_pos
  simp_rw [gaussianPDFReal_def, sub_zero]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, dysonGaussianDensityReal_def]; congr 1
  · simp_rw [show ∀ i : Fin (β.realDimHerm N),
        (Real.sqrt (2 * Real.pi * (coordVarStep β N i : ℝ)))⁻¹ =
          Real.sqrt (dysonHermTraceWeight β N i / (2 * Real.pi)) from fun i ↦ by
      have hw := dysonHermTraceWeight_pos β N i
      change (Real.sqrt (2 * Real.pi * (dysonHermTraceWeight β N i)⁻¹))⁻¹ = _
      rw [← Real.sqrt_inv, show (2 * Real.pi * (dysonHermTraceWeight β N i)⁻¹)⁻¹ =
        dysonHermTraceWeight β N i / (2 * Real.pi) by field_simp]]
    rw [← Real.sqrt_prod _
        (fun i _ ↦ div_nonneg (dysonHermTraceWeight_pos β N i).le (by positivity)),
      prod_dysonHermTraceWeight_div_two_pi, Real.sqrt_mul (by positivity)]
    have hdiv : ((N * (N - 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      cases N with
      | zero => simp
      | succ k =>
        rcases (Nat.even_mul_succ_self k).two_dvd with ⟨q, hq⟩
        have hqR : (q : ℝ) = ((k : ℝ) + 1) * (k : ℝ) / 2 := by
          have := congrArg (Nat.cast (R := ℝ)) hq; push_cast at this; linarith
        rw [Nat.add_sub_cancel, mul_comm, hq, Nat.mul_div_right _ two_pos, hqR]; push_cast; ring
    have hrpow : ∀ (a : ℝ) (k : ℕ), 0 < a → Real.sqrt (a ^ k) = (a⁻¹ ^ ((k : ℝ) / 2))⁻¹ :=
      fun a k ha ↦ by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le,
        mul_one_div, Real.inv_rpow ha.le, inv_inv]
    rw [hrpow _ N (by positivity), hrpow _ _ (by positivity),
      show (((β : ℕ) * (N * (N - 1) / 2) : ℕ) : ℝ) / 2 =
        ((β : ℕ) : ℝ) * (N : ℝ) * ((N : ℝ) - 1) / 4 by rw [Nat.cast_mul, hdiv]; ring,
      inv_div, inv_div, mul_inv]
  · congr 1
    rw [DysonHermMatrix.trace_mul_eq_sum_coordEquiv, Complex.re_sum, ← Finset.sum_neg_distrib,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw := (dysonHermTraceWeight_pos β N i).ne'
    change -(DysonHermMatrix.coordEquiv β N H i) ^ 2 / (2 * (dysonHermTraceWeight β N i)⁻¹) = _
    simp only [Complex.ofReal_re]; field_simp [hw]

/-- Product-Gaussian coordinate representation: `dysonHermGaussianMeasure β N` is the pushforward
along `(DysonHermMatrix.coordEquiv β N).symm` of independent centered Gaussian coordinates with
variances `(dysonHermTraceWeight β N i)⁻¹`. -/
theorem dysonHermGaussianMeasure_eq_map_pi (β : DysonIndex) (N : ℕ) :
    dysonHermGaussianMeasure β N = (Measure.pi fun i : Fin (β.realDimHerm N) ↦
        gaussianReal 0 (NNReal.mk (dysonHermTraceWeight β N i)⁻¹
          (inv_nonneg.mpr (dysonHermTraceWeight_pos β N i).le))).map
        (DysonHermMatrix.coordEquiv β N).symm := by
  have hne : ∀ i, coordVarStep β N i ≠ 0 := fun i h ↦
    inv_ne_zero (dysonHermTraceWeight_pos β N i).ne' (congrArg NNReal.toReal h)
  have hpi_eq : (Measure.pi fun i : Fin (β.realDimHerm N) ↦ gaussianReal 0 (coordVarStep β N i)) =
      (volume : Measure (Fin (β.realDimHerm N) → ℝ)).withDensity (fun x ↦
        ENNReal.ofReal (∏ i, gaussianPDFReal 0 (coordVarStep β N i) (x i))) := by
    have : ∀ i, SigmaFinite (volume.withDensity (gaussianPDF 0 (coordVarStep β N i))) :=
      fun i ↦ by rw [← gaussianReal_of_var_ne_zero 0 (hne i)]; infer_instance
    rw [show (fun i : Fin (β.realDimHerm N) ↦ gaussianReal 0 (coordVarStep β N i)) =
        fun i ↦ volume.withDensity (gaussianPDF 0 (coordVarStep β N i)) from
        funext fun i ↦ gaussianReal_of_var_ne_zero 0 (hne i),
      TauCeti.pi_withDensity (fun _ ↦ volume) (fun i ↦ measurable_gaussianPDF _ _)]
    change (volume : Measure (Fin (β.realDimHerm N) → ℝ)).withDensity _ = _
    congr 1; ext x; rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg _ _ _)]; rfl
  let e : (Fin (β.realDimHerm N) → ℝ) ≃ᵐ DysonHermMatrix β N :=
    ⟨(DysonHermMatrix.coordEquiv β N).symm.toEquiv,
      (DysonHermMatrix.continuous_coordEquiv_symm β N).measurable,
      (DysonHermMatrix.continuous_coordEquiv β N).measurable⟩
  change dysonHermGaussianMeasure β N =
    (Measure.pi fun i : Fin (β.realDimHerm N) ↦ gaussianReal 0 (coordVarStep β N i)).map
      (DysonHermMatrix.coordEquiv β N).symm
  rw [hpi_eq, show ⇑(DysonHermMatrix.coordEquiv β N).symm = ⇑e from rfl, e.map_withDensity,
    dysonHermGaussianMeasure_def, dysonHermVolume_def]
  congr 1; funext H
  exact congrArg ENNReal.ofReal (gaussianPDFReal_prod_eq_dysonGaussianDensityReal β N H).symm

/-- `dysonHermGaussianMeasure β N` is a probability measure for every `β : DysonIndex` and
`N : ℕ`. -/
instance instIsProbabilityMeasureDysonHermGaussianMeasure (β : DysonIndex) (N : ℕ) :
    IsProbabilityMeasure (dysonHermGaussianMeasure β N) :=
  ⟨by
    rw [dysonHermGaussianMeasure_eq_map_pi, Measure.map_apply
      (DysonHermMatrix.continuous_coordEquiv_symm β N).measurable MeasurableSet.univ,
      Set.preimage_univ, Measure.pi_univ]
    simp⟩

/-- Dyson unitary conjugation preserves `dysonHermGaussianMeasure β N`. -/
theorem map_dysonConj_dysonGaussianMeasure (β : DysonIndex) (N : ℕ) (U : DysonUnitaryGroup β N) :
    (dysonHermGaussianMeasure β N).map (dysonConjLinearEquiv β N U) =
      dysonHermGaussianMeasure β N := by
  let e : DysonHermMatrix β N ≃ᵐ DysonHermMatrix β N :=
    ⟨(dysonConjLinearEquiv β N U).toEquiv,
      (dysonConjLinearEquiv β N U).continuous_of_finiteDimensional.measurable,
      (dysonConjLinearEquiv β N U).symm.continuous_of_finiteDimensional.measurable⟩
  have hsymm : ∀ H, e.symm H = dysonConjLinearEquiv β N U⁻¹ H := fun H ↦
    (dysonConjLinearEquiv β N U).injective (by
      rw [show (dysonConjLinearEquiv β N U) (e.symm H) = H from e.apply_symm_apply H]
      apply Subtype.ext; simp only [dysonConjLinearEquiv_coe, DysonUnitaryGroup.coe_inv, star_star,
        Matrix.mul_assoc, DysonUnitaryGroup.mul_star_self U, Matrix.mul_one]
      rw [← Matrix.mul_assoc, DysonUnitaryGroup.mul_star_self U, Matrix.one_mul])
  have he_coe : ⇑(dysonConjLinearEquiv β N U) = ⇑e := rfl
  rw [dysonHermGaussianMeasure_def, he_coe, e.map_withDensity, ← he_coe,
    (measurePreserving_dysonConj β N U).map_eq]
  congr 1; funext H; apply congrArg ENNReal.ofReal
  simp only [dysonGaussianDensityReal_def, hsymm H, dysonConjLinearEquiv_coe]; congr 3
  let V : DysonUnitaryGroup β N := U⁻¹; let Vm : DysonStepMat β N := V
  exact congrArg (fun z : ℂ ↦ -z.re) (by
    rw [show (Vm * (H : DysonStepMat β N) * star Vm) * (Vm * (H : DysonStepMat β N) * star Vm) =
        (Vm * ((H : DysonStepMat β N) * (H : DysonStepMat β N))) * star Vm by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star Vm), DysonUnitaryGroup.star_mul_self V, Matrix.one_mul],
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, DysonUnitaryGroup.star_mul_self V, Matrix.one_mul])

/-! ### Section 3: Unitary and Symplectic Householder Reflection Steps -/

private lemma vecMulVec_mul_vecMulVec {ι : Type*} [Fintype ι] (a b c d : ι → ℂ) :
    vecMulVec a b * vecMulVec c d = (∑ k, b k * c k) • vecMulVec a d := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecMulVec_mulVec_of_sum {ι : Type*} [Fintype ι] (u η : ι → ℂ) {s : ℂ}
    (h : ∑ k, star (u k) * η k = s) (x : ι) : (vecMulVec u (star u) *ᵥ η) x = u x * s := by
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, mul_assoc,
    ← Finset.mul_sum, h]

private lemma householder_u_sums {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ : ι) (η : ι → ℂ)
    {r r₀ : ℝ} (hη0 : η x₀ = (r₀ : ℂ)) (hsum : ∑ x, star (η x) * η x = (r ^ 2 : ℂ)) :
    let u : ι → ℂ := fun x ↦ η x + if x = x₀ then (r : ℂ) else 0
    (∑ x, star (u x) * u x = ((2 * r * (r + r₀) : ℝ) : ℂ)) ∧
    (∑ x, star (u x) * η x = (((2 * r * (r + r₀)) / 2 : ℝ) : ℂ)) := by
  intro u
  have hrest : ∑ x ∈ Finset.univ.erase x₀, star (η x) * η x = (r ^ 2 : ℂ) - ((r₀ ^ 2 : ℝ) : ℂ) := by
    have h := Finset.add_sum_erase Finset.univ (fun x ↦ star (η x) * η x) (Finset.mem_univ x₀)
    rw [hsum, hη0, Complex.star_def, Complex.conj_ofReal] at h
    simp only [Complex.star_def] at h ⊢; push_cast; linear_combination h
  refine ⟨?_, ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
      Finset.sum_congr rfl (fun x hx ↦ by simp [u, (Finset.mem_erase.mp hx).1] :
        ∀ x ∈ Finset.univ.erase x₀, star (u x) * u x = star (η x) * η x), hrest]
    simp only [u, ↓reduceIte, hη0, map_add, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀),
      Finset.sum_congr rfl (fun x hx ↦ by simp [u, (Finset.mem_erase.mp hx).1] :
        ∀ x ∈ Finset.univ.erase x₀, star (u x) * η x = star (η x) * η x), hrest]
    simp only [u, ↓reduceIte, hη0, map_add, Complex.star_def, Complex.conj_ofReal]; push_cast; ring

private lemma householder_refl_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) {c : ℝ} (hc : (c : ℂ) ≠ 0) (hPs : star P = P) (hP2 : P * P = (c : ℂ) • P) :
    (((2 / c : ℝ) : ℂ) • P - 1) * star (((2 / c : ℝ) : ℂ) • P - 1) = 1 := by
  rw [show star (((2 / c : ℝ) : ℂ) • P - 1) = ((2 / c : ℝ) : ℂ) • P - 1 by
      rw [star_sub, star_smul, star_one, hPs, Complex.star_def, Complex.conj_ofReal],
    sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    smul_mul_smul_comm, hP2, smul_smul,
    show ((2 / c : ℝ) : ℂ) * ((2 / c : ℝ) : ℂ) * (c : ℂ) = ((2 / c : ℝ) : ℂ) + ((2 / c : ℝ) : ℂ)
      by push_cast; field_simp [hc]; ring, add_smul]
  abel

/-- Existence of a unitary Householder reflection (real orthogonal whenever `z` is entrywise real)
mapping any vector `z : Fin (m + 1) → ℂ` to $\lVert z \rVert_2 e_0$. -/
theorem exists_unitary_householder (m : ℕ) (z : Fin (m + 1) → ℂ) :
    ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
      U * star U = 1 ∧ ((∀ i, star (z i) = z i) → U.map star = U) ∧
      U *ᵥ z = fun i ↦ if i = 0 then (Real.sqrt (∑ j, Complex.normSq (z j)) : ℂ) else 0 := by
  let r : ℝ := Real.sqrt (∑ j, Complex.normSq (z j))
  have hr_sq : r ^ 2 = ∑ j, Complex.normSq (z j) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
  by_cases hr0 : r = 0
  · refine ⟨1, by simp, fun _ ↦ by ext i j; simp [Matrix.one_apply], ?_⟩
    have hz0 : ∀ i, z i = 0 := fun i ↦ Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ Complex.normSq_nonneg (z j))).mp
        (by rw [← hr_sq, hr0]; ring) i (Finset.mem_univ i))
    rw [Matrix.one_mulVec]; ext i; change z i = if i = 0 then (r : ℂ) else 0; simp [hz0 i, hr0]
  · have : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let p₀ : ℂ := if z 0 = 0 then 1 else star (z 0) / (‖z 0‖ : ℂ)
    have hp₀ : p₀ * (starRingEnd ℂ) p₀ = 1 ∧ p₀ * z 0 = (‖z 0‖ : ℂ) := by
      dsimp only [p₀]; split_ifs with h0
      · simp [h0]
      · have hn : (‖z 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        refine ⟨?_, by rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hn]⟩
        simp only [map_div₀, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        rw [div_mul_div_comm, Complex.conj_mul', sq]; exact div_self (mul_ne_zero hn hn)
    let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := diagonal fun i ↦ if i = 0 then p₀ else 1
    have hD_u : D * star D = 1 := by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j; rcases eq_or_ne i j with rfl | hij
      · by_cases hi : i = 0 <;> simp [hi, hp₀.1]
      · simp [hij]
    let w : Fin (m + 1) → ℂ := D *ᵥ z
    have hw0 : w 0 = (‖z 0‖ : ℂ) := by simp [w, D, Matrix.mulVec_diagonal, hp₀.2]
    have hwi : ∀ i ≠ 0, w i = z i := fun i hi ↦ by simp [w, D, Matrix.mulVec_diagonal, hi]
    have hsum_w : ∑ i, star (w i) * w i = (r ^ 2 : ℂ) := by
      rw [← Complex.ofReal_pow, hr_sq, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; rw [hw0, Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow,
          Complex.normSq_eq_norm_sq]
      · rw [hwi i hi, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow]
    let u : Fin (m + 1) → ℂ := fun i ↦ w i + if i = 0 then (r : ℂ) else 0
    let c : ℝ := 2 * r * (r + ‖z 0‖)
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    obtain ⟨hu_sq, hu_w⟩ := householder_u_sums (0 : Fin (m + 1)) w hw0 hsum_w
    let P := vecMulVec u (star u); let R := ((2 / c : ℝ) : ℂ) • P - 1
    have hR_u : R * star R = 1 := householder_refl_unitary P hc_ne
      (Matrix.ext fun _ _ ↦ by simp [P, Matrix.vecMulVec_apply]; ring)
      (by rw [vecMulVec_mul_vecMulVec]; simp_rw [Pi.star_apply]; exact congrArg (· • P) hu_sq)
    refine ⟨R * D, by rw [star_mul, ← Matrix.mul_assoc, Matrix.mul_assoc R, hD_u, Matrix.mul_one,
      hR_u], fun hre ↦ ?_, ?_⟩
    · have hp₀_re : (starRingEnd ℂ) p₀ = p₀ := by
        dsimp only [p₀]; split_ifs with h0
        · simp
        · rw [hre 0]; simp [map_div₀, Complex.conj_ofReal, show (starRingEnd ℂ) (z 0) = z 0 from
            hre 0]
      have hD_re : D.map star = D := Matrix.ext fun i j ↦ by
        rcases eq_or_ne i j with rfl | hij
        · by_cases hi : i = 0 <;> simp [D, hi, hp₀_re]
        · simp [D, hij]
      have hu_re : ∀ k, (starRingEnd ℂ) (u k) = u k := fun k ↦ by
        by_cases hk : k = 0
        · subst hk; simp [u, hw0]
        · simp [u, hk, hwi k hk, ← Complex.star_def, hre k]
      have hR_re : R.map star = R := Matrix.ext fun i j ↦ by
        by_cases hij : i = j <;> simp [R, P, hij, Matrix.vecMulVec_apply, Pi.star_apply, hu_re,
          Complex.conj_ofReal, map_ofNat]
      ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, Complex.star_def, _root_.map_sum,
        map_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show (starRingEnd ℂ) (R i k) = R i k from congrFun (congrFun hR_re i) k,
          show (starRingEnd ℂ) (D k j) = D k j from congrFun (congrFun hD_re k) j]
    · rw [← Matrix.mulVec_mulVec]; change R *ᵥ w = fun i ↦ if i = 0 then (r : ℂ) else 0
      ext i; simp only [R, P, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMulVec_mulVec_of_sum u w hu_w]
      rw [← mul_assoc, show ((2 / c : ℝ) : ℂ) * u i * ((c / 2 : ℝ) : ℂ) = u i by
        push_cast; field_simp [hc_ne]]
      simp [u]

/-- Existence of a compact symplectic (rank-2) Householder reflection satisfying $U U^* = I$ and
$U J = J \overline{U}$, mapping the quaternionic column vector $(z, -\overline{w})$ to
$(\lVert z \rVert_2^2 + \lVert w \rVert_2^2)^{1/2} e_0$. -/
theorem exists_symplectic_householder (m : ℕ) (z w : Fin (m + 1) → ℂ) :
    ∃ U : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) ℂ,
      U * star U = 1 ∧ U * Matrix.J (Fin (m + 1)) ℂ = Matrix.J (Fin (m + 1)) ℂ * U.map star ∧
      U *ᵥ Sum.elim z (fun i ↦ -star (w i)) = fun x ↦ if x = Sum.inl 0 then
          (Real.sqrt (∑ j, (Complex.normSq (z j) + Complex.normSq (w j))) : ℂ) else 0 := by
  let J := Matrix.J (Fin (m + 1)) ℂ; let ξ := Sum.elim z (fun i ↦ -star (w i))
  let r : ℝ := Real.sqrt (∑ j, (Complex.normSq (z j) + Complex.normSq (w j)))
  have hr_sq : r ^ 2 = ∑ j, (Complex.normSq (z j) + Complex.normSq (w j)) :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ add_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _))
  have hns0 : ∀ a b : ℂ, Complex.normSq a + Complex.normSq b = 0 → a = 0 ∧ b = 0 := fun a b h ↦ by
    have ha := Complex.normSq_nonneg a; have hb := Complex.normSq_nonneg b
    exact ⟨Complex.normSq_eq_zero.mp (by linarith), Complex.normSq_eq_zero.mp (by linarith)⟩
  by_cases hr0 : r = 0
  · refine ⟨1, by simp, by ext _ _; simp, ?_⟩
    have hzw0 : ∀ i, z i = 0 ∧ w i = 0 := fun i ↦ hns0 (z i) (w i)
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        add_nonneg (Complex.normSq_nonneg (z j)) (Complex.normSq_nonneg (w j)))).mp
        (by rw [← hr_sq, hr0]; ring) i (Finset.mem_univ i))
    rw [Matrix.one_mulVec]; ext x; change ξ x = if x = Sum.inl 0 then (r : ℂ) else 0
    rcases x with i | i <;> simp [ξ, (hzw0 i).1, (hzw0 i).2, hr0]
  · have : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let r₀ : ℝ := Real.sqrt (Complex.normSq (z 0) + Complex.normSq (w 0))
    have : 0 ≤ r₀ := Real.sqrt_nonneg _
    have hr₀_sq : r₀ ^ 2 = Complex.normSq (z 0) + Complex.normSq (w 0) :=
      Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    let a₀ : ℂ := if r₀ = 0 then 1 else star (z 0) / (r₀ : ℂ)
    let b₀ : ℂ := if r₀ = 0 then 0 else -w 0 / (r₀ : ℂ)
    have hr₀_z : r₀ = 0 → z 0 = 0 ∧ w 0 = 0 := fun h0 ↦ hns0 _ _ (by rw [← hr₀_sq, h0]; ring)
    have hnorm0 : (starRingEnd ℂ) (z 0) * z 0 + w 0 * (starRingEnd ℂ) (w 0) = (r₀ : ℂ) ^ 2 := by
      rw [Complex.conj_mul', Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_add, ← hr₀_sq,
        Complex.ofReal_pow]
    have hab : a₀ * (starRingEnd ℂ) a₀ + b₀ * (starRingEnd ℂ) b₀ = 1 := by
      dsimp only [a₀, b₀]; split_ifs with h0
      · simp
      · have hr₀c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
        simp only [map_div₀, map_neg, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        rw [div_mul_div_comm, div_mul_div_comm, ← add_div, neg_mul, mul_neg, neg_neg, hnorm0, sq]
        exact div_self (mul_ne_zero hr₀c hr₀c)
    let DA := diagonal fun i : Fin (m + 1) ↦ if i = 0 then a₀ else 1
    let DB := diagonal fun i : Fin (m + 1) ↦ if i = 0 then b₀ else 0
    let DC := diagonal fun i : Fin (m + 1) ↦ if i = 0 then -star b₀ else 0
    let DE := diagonal fun i : Fin (m + 1) ↦ if i = 0 then star a₀ else 1
    let D := fromBlocks DA DB DC DE; let η := D *ᵥ ξ
    have hD_u : D * star D = 1 := by
      rw [Matrix.star_eq_conjTranspose]; simp only [D, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, DA, DB, DC, DE,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1 <;> (ext i j; rcases eq_or_ne i j with rfl | hij; swap; · simp [hij])
      · by_cases hi : i = 0 <;> simp [hi, hab]
      · by_cases hi : i = 0 <;> simp [hi]; ring
      · by_cases hi : i = 0 <;> simp [hi]; ring
      · by_cases hi : i = 0
        · simp only [hi, ↓reduceIte, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply,
            Pi.star_apply, Complex.star_def, map_neg, starRingEnd_self_apply, neg_mul, mul_neg,
            neg_neg]; linear_combination hab
        · simp [hi]
    have hD_J : D * J = J * D.map star := by
      rw [show D.map star = fromBlocks DE (-DC) (-DB) DA from Matrix.ext fun x y ↦ by
        rcases x with i | i <;> rcases y with j | j <;> (rcases eq_or_ne i j with rfl | hij <;>
          [(by_cases hi : i = 0 <;> simp [D, DA, DB, DC, DE, hi]); simp [D, DA, DB, DC, DE, hij]])]
      simp [D, J, Matrix.J, Matrix.fromBlocks_multiply]
    have hη_inl0 : η (Sum.inl 0) = (r₀ : ℂ) := by
      simpa [η, D, DA, DB, ξ, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal] using
        (show a₀ * z 0 + -(b₀ * (starRingEnd ℂ) (w 0)) = (r₀ : ℂ) by
          dsimp only [a₀, b₀]; split_ifs with h0
          · simp [h0, (hr₀_z h0).1]
          · have hr₀c : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
            rw [div_mul_eq_mul_div, div_mul_eq_mul_div, neg_mul, neg_div, neg_neg, ← add_div,
              Complex.star_def, hnorm0, sq, mul_div_cancel_right₀ _ hr₀c])
    have hη_inr0 : η (Sum.inr 0) = 0 := by
      simpa [η, D, DC, DE, ξ, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal] using
        (show -((starRingEnd ℂ) b₀ * z 0) + -((starRingEnd ℂ) a₀ * (starRingEnd ℂ) (w 0)) = 0 by
          dsimp only [a₀, b₀]; split_ifs with h0
          · simp [(hr₀_z h0).2]
          · simp only [map_div₀, map_neg, Complex.star_def, Complex.conj_ofReal,
              starRingEnd_self_apply]; ring)
    have hsum_η : ∑ x, star (η x) * η x = (r ^ 2 : ℂ) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Complex.ofReal_pow, hr_sq,
        Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; rw [hη_inl0, hη_inr0, ← hr₀_sq]; simp [Complex.conj_ofReal, sq]
      · simp [η, D, DA, DB, DC, DE, ξ, Matrix.fromBlocks_mulVec, Matrix.mulVec_diagonal, hi,
          Complex.conj_mul', Complex.mul_conj', Complex.normSq_eq_norm_sq]
    let u : Fin (m + 1) ⊕ Fin (m + 1) → ℂ := fun x ↦ η x + if x = Sum.inl 0 then (r : ℂ) else 0
    let vK := Sum.elim (fun i ↦ -star (u (Sum.inr i))) (fun i ↦ star (u (Sum.inl i)))
    let c : ℝ := 2 * r * (r + r₀)
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    obtain ⟨hu_sq, hu_η⟩ := householder_u_sums (Sum.inl (0 : Fin (m + 1))) η hη_inl0 hsum_η
    change ∑ x, star (u x) * u x = (c : ℂ) at hu_sq
    change ∑ x, star (u x) * η x = ((c / 2 : ℝ) : ℂ) at hu_η
    have hvK_sq : ∑ x, star (vK x) * vK x = (c : ℂ) := by
      rw [← hu_sq, Fintype.sum_sum_type, Fintype.sum_sum_type, add_comm]
      congr 1 <;> (refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [vK, Sum.elim_inl,
        Sum.elim_inr, star_neg, star_star]; ring)
    have h_orth : (∑ x, star (u x) * vK x = 0) ∧ (∑ x, star (vK x) * u x = 0) := by
      constructor <;> (rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
                       exact Finset.sum_eq_zero fun _ _ ↦ by simp [vK]; ring)
    have hvK_η : ∑ x, star (vK x) * η x = 0 := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; simp [vK, u, hη_inr0]
      · simp [vK, u, hi]; ring
    let P := vecMulVec u (star u) + vecMulVec vK (star vK); let R := ((2 / c : ℝ) : ℂ) • P - 1
    have hR_u : R * star R = 1 := householder_refl_unitary P hc_ne
      (Matrix.ext fun _ _ ↦ by simp [P, Matrix.vecMulVec_apply]; ring)
      (by dsimp only [P]; rw [add_mul, mul_add, mul_add, vecMulVec_mul_vecMulVec,
            vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_mul_vecMulVec]
          simp_rw [Pi.star_apply, hu_sq, hvK_sq, h_orth.1, h_orth.2, zero_smul, add_zero, zero_add,
            smul_add])
    have hR_J : R * J = J * R.map star := by
      have hP_J : P * J = J * P.map star := by
        ext x y; rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
        rcases x with _ | _ <;> rcases y with _ | _ <;>
          simp [J, Matrix.J, P, vK, Matrix.vecMulVec_apply, Matrix.one_apply] <;> ring
      rw [show R.map star = ((2 / c : ℝ) : ℂ) • P.map star - 1 from Matrix.ext fun x y ↦ by
          by_cases hxy : x = y <;> simp [R, hxy, Complex.conj_ofReal, map_ofNat]]
      dsimp only [R]
      rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, Matrix.mul_smul, hP_J]
    refine ⟨R * D, by rw [star_mul, ← Matrix.mul_assoc, Matrix.mul_assoc R, hD_u, Matrix.mul_one,
        hR_u], by rw [Matrix.mul_assoc, hD_J, ← Matrix.mul_assoc, hR_J, Matrix.mul_assoc,
        show (R * D).map star = R.map star * D.map star from Matrix.ext fun _ _ ↦ by
          simp [Matrix.mul_apply, _root_.map_sum]], ?_⟩
    rw [← Matrix.mulVec_mulVec]; change R *ᵥ η = fun x ↦ if x = Sum.inl 0 then (r : ℂ) else 0
    ext x; simp only [R, P, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      vecMulVec_mulVec_of_sum u η hu_η, vecMulVec_mulVec_of_sum vK η hvK_η, mul_zero, add_zero]
    rw [← mul_assoc, show ((2 / c : ℝ) : ℂ) * u x * ((c / 2 : ℝ) : ℂ) = u x by
      push_cast; field_simp [hc_ne]]
    simp [u]

end PaperLib.ProbabilityTheory

end
