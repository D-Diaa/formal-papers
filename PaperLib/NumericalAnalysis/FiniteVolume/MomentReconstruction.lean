module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Constrained k-Exact Polynomial Reconstruction on Unstructured Meshes

Constrained $k$-exact polynomial reconstruction on $d$-dimensional control-volume stencils (Barth
and Frederickson, 1990; Ollivier-Gooch and Van Altena, 2002) on `Fin d → ℝ`,
`MvPolynomial (Fin d) ℝ`, `MeasureTheory.volume`, and Euclidean Moore–Penrose least-squares
operators (`Matrix.pinv`, `Matrix.IsLeastSquaresSol`).

## Main declarations

- Monomials and moments (`NumericalAnalysis.FiniteVolume`): `shiftedMonomial`,
  `shiftedMonomialPoly`, `eval_shiftedMonomialPoly`, `shiftedMonomial_zero`,
  `shiftedMonomial_self_of_pos`, `totalDegree_shiftedMonomialPoly_le`, `cellMonomialMoment`,
  `meanZeroMonomial`, `kExactConstCoeff`, `kExactRecon`, `kExactReconPoly`,
  `kExactRecon_eq_constCoeff_add_sum`, `eval_kExactReconPoly`.
- Conservation and symmetry (`NumericalAnalysis.FiniteVolume`): `cellMonomialMoment_zero`,
  `cellMonomialMoment_eq_zero_of_centralSymm_of_odd`,
  `cellMonomialMoment_single_eq_zero_of_centralSymm`, `setIntegral_meanZeroMonomial_eq_zero`,
  `cellAvg_kExactRecon_eq`.
- Stencil system and $k$-exactness (`NumericalAnalysis.FiniteVolume`): `invSqDistWeight`,
  `invSqDistWeight_pos`, `invSqDistWeight_comm`, `invSqDistWeight_smul`, `kExactMatrix`,
  `kExactRHS`, `kExact_gaussian_elimination_iff`, `isUnit_transpose_mul_self_kExactMatrix_iff`,
  `nonConstMultiIndices`, `card_nonConstMultiIndices`,
  `exists_shiftedMonomialPoly_expansion_of_totalDegree_le`, `kExactRecon_pinv_eq_eval_of_surjOn`,
  `kExactRecon_pinv_eq_eval_of_totalDegree_le`.
- Rectangular divergence moments and sharpness (`NumericalAnalysis.FiniteVolume`):
  `setIntegral_prod_Icc_pow_sub_eq_flux_diff`, `setIntegral_shiftedMonomial_rect2D`,
  `cellMonomialMoment_rect2D`, `finTwoEquivNonConstMultiIndicesOne`,
  `kExactMatrix_col_zero_and_not_kExact_of_horizSymm`,
  `exists_collinear_stencil_not_injective_and_not_kExact`,
  `exists_planar_stencil_injective_and_kExact`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexOrder

namespace NumericalAnalysis.FiniteVolume

/-! ### Centered shifted monomials and formal polynomial counterparts -/

section ShiftedMonomials

variable {d : ℕ}

/-- Centered shifted monomial
$\varphi_{x_0, \alpha}(x) = \prod_{r=0}^{d-1} (x_r - x_{0, r})^{\alpha_r}$ on `Fin d → ℝ`. -/
noncomputable def shiftedMonomial (x₀ : Fin d → ℝ) (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ r : Fin d, (x r - x₀ r) ^ (α r)

/-- Definitional formula for `shiftedMonomial`. -/
theorem shiftedMonomial_def (x₀ : Fin d → ℝ) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    shiftedMonomial x₀ α x = ∏ r : Fin d, (x r - x₀ r) ^ (α r) := rfl

/-- Formal multivariate polynomial
$\Phi_{x_0, \alpha}(X) = \prod_{r=0}^{d-1} (X_r - x_{0, r})^{\alpha_r}$ in
`MvPolynomial (Fin d) ℝ`. -/
noncomputable def shiftedMonomialPoly (x₀ : Fin d → ℝ) (α : Fin d → ℕ) : MvPolynomial (Fin d) ℝ :=
  ∏ r : Fin d, (MvPolynomial.X r - MvPolynomial.C (x₀ r)) ^ (α r)

/-- Definitional formula for `shiftedMonomialPoly`. -/
theorem shiftedMonomialPoly_def (x₀ : Fin d → ℝ) (α : Fin d → ℕ) :
    shiftedMonomialPoly x₀ α =
      ∏ r : Fin d, (MvPolynomial.X r - MvPolynomial.C (x₀ r)) ^ (α r) := rfl

@[simp, grind =] theorem eval_shiftedMonomialPoly (x₀ : Fin d → ℝ) (α : Fin d → ℕ)
    (x : Fin d → ℝ) :
    MvPolynomial.eval x (shiftedMonomialPoly x₀ α) = shiftedMonomial x₀ α x := by
  simp [shiftedMonomialPoly, shiftedMonomial]

@[simp, grind =] theorem shiftedMonomial_zero (x₀ x : Fin d → ℝ) :
    shiftedMonomial x₀ 0 x = 1 := by simp [shiftedMonomial]

@[simp, grind =] theorem shiftedMonomialPoly_zero (x₀ : Fin d → ℝ) :
    shiftedMonomialPoly x₀ 0 = 1 := by simp [shiftedMonomialPoly]

/-- Every shifted monomial of positive total degree (`0 < ∑ r, α r`) vanishes at `x₀`. -/
@[simp, grind =] theorem shiftedMonomial_self_of_pos (x₀ : Fin d → ℝ) {α : Fin d → ℕ}
    (hα : 0 < ∑ r : Fin d, α r) : shiftedMonomial x₀ α x₀ = 0 := by
  obtain ⟨r, _, hr⟩ : ∃ r ∈ (Finset.univ : Finset (Fin d)), 0 < α r := by
    by_contra! h
    have h0 : ∑ r : Fin d, α r = 0 := Finset.sum_eq_zero fun r hr' ↦ Nat.le_zero.mp (h r hr')
    omega
  exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [zero_pow hr.ne'])

/-- Multiplicativity of `shiftedMonomial` under multi-index addition. -/
theorem shiftedMonomial_add (x₀ : Fin d → ℝ) (α β : Fin d → ℕ) (x : Fin d → ℝ) :
    shiftedMonomial x₀ (α + β) x = shiftedMonomial x₀ α x * shiftedMonomial x₀ β x := by
  simp only [shiftedMonomial_def, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Evaluating `shiftedMonomial` at `Pi.single r m` yields `(x r - x₀ r) ^ m`. -/
@[simp, grind =] theorem shiftedMonomial_single (x₀ : Fin d → ℝ)
    (r : Fin d) (m : ℕ) (x : Fin d → ℝ) :
    shiftedMonomial x₀ (Pi.single r m) x = (x r - x₀ r) ^ m := by
  rw [shiftedMonomial_def, Finset.prod_eq_single r]
  · simp
  · intro s _ hs; simp [Pi.single_eq_of_ne hs]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/-- Central reflection `x ↦ 2 • x₀ - x` multiplies `shiftedMonomial x₀ α` by `(-1) ^ (∑ r, α r)`. -/
theorem shiftedMonomial_two_smul_sub (x₀ : Fin d → ℝ) (α : Fin d → ℕ) (x : Fin d → ℝ) :
    shiftedMonomial x₀ α (2 • x₀ - x) = (-1 : ℝ) ^ (∑ r : Fin d, α r) * shiftedMonomial x₀ α x := by
  rw [shiftedMonomial_def, shiftedMonomial_def, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hsub : (2 • x₀ - x) r - x₀ r = (-1 : ℝ) * (x r - x₀ r) := by
    simp only [Pi.sub_apply, Pi.smul_apply]; ring
  rw [hsub, mul_pow]

/-- Central reflection `x ↦ 2 • x₀ - x` negates `shiftedMonomial x₀ α` when `∑ r, α r` is odd. -/
theorem shiftedMonomial_two_smul_sub_of_odd (x₀ : Fin d → ℝ) {α : Fin d → ℕ}
    (hodd : Odd (∑ r : Fin d, α r)) (x : Fin d → ℝ) :
    shiftedMonomial x₀ α (2 • x₀ - x) = -shiftedMonomial x₀ α x := by
  rw [shiftedMonomial_two_smul_sub, hodd.neg_one_pow, neg_one_mul]

/-- Every shifted monomial is continuous on `Fin d → ℝ`. -/
theorem continuous_shiftedMonomial (x₀ : Fin d → ℝ) (α : Fin d → ℕ) :
    Continuous (shiftedMonomial x₀ α) := by unfold shiftedMonomial; fun_prop

private lemma totalDegree_X_add_C_le (r : Fin d) (a : ℝ) :
    (MvPolynomial.X r + MvPolynomial.C a : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X r).le (by simp))

private lemma totalDegree_X_sub_C_le (r : Fin d) (a : ℝ) :
    (MvPolynomial.X r - MvPolynomial.C a : MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← map_neg]; exact totalDegree_X_add_C_le r (-a)

/-- The formal polynomial `shiftedMonomialPoly x₀ α` has total degree at most `∑ r, α r`. -/
theorem totalDegree_shiftedMonomialPoly_le (x₀ : Fin d → ℝ) (α : Fin d → ℕ) :
    (shiftedMonomialPoly x₀ α).totalDegree ≤ ∑ r : Fin d, α r := by
  rw [shiftedMonomialPoly_def]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  exact (MvPolynomial.totalDegree_pow _ _).trans
    (by simpa using Nat.mul_le_mul_left (α r) (totalDegree_X_sub_C_le r (x₀ r)))
end ShiftedMonomials

/-! ### Cell-averaged monomial moments, mean-zero basis, and conservation -/

section MomentsAndConservation
variable {d : ℕ}
/-- Cell-averaged monomial moment
$M_\alpha(\Omega; x_0) = \mu(\Omega)^{-1} \int_\Omega \varphi_{x_0, \alpha}(x)\,\mathrm{d}x$. -/
noncomputable def cellMonomialMoment (Ω : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : Fin d → ℕ) : ℝ :=
  (volume.real Ω)⁻¹ * ∫ x in Ω, shiftedMonomial x₀ α x

/-- Definitional formula for `cellMonomialMoment`. -/
theorem cellMonomialMoment_def (Ω : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : Fin d → ℕ) :
    cellMonomialMoment Ω x₀ α = (volume.real Ω)⁻¹ * ∫ x in Ω, shiftedMonomial x₀ α x := rfl

@[simp, grind =] theorem cellMonomialMoment_empty (x₀ : Fin d → ℝ) (α : Fin d → ℕ) :
    cellMonomialMoment (∅ : Set (Fin d → ℝ)) x₀ α = 0 := by simp [cellMonomialMoment]

/-- Reference-cell mean-zero shifted monomial basis function
$\psi_\alpha(x) = \varphi_{x_0, \alpha}(x) - M_\alpha(\Omega_0; x_0)$. -/
noncomputable def meanZeroMonomial (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (α : Fin d → ℕ) (x : Fin d → ℝ) : ℝ :=
  shiftedMonomial x₀ α x - cellMonomialMoment Ω₀ x₀ α

/-- Definitional formula for `meanZeroMonomial`. -/
theorem meanZeroMonomial_def (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (α : Fin d → ℕ) (x : Fin d → ℝ) :
    meanZeroMonomial Ω₀ x₀ α x = shiftedMonomial x₀ α x - cellMonomialMoment Ω₀ x₀ α := rfl

/-- Constant-mode coefficient
$c_0(\bar{\phi}_0, c) = \bar{\phi}_0 - \sum_{m \in I} c_m\,M_{\alpha_m}(\Omega_0; x_0)$. -/
noncomputable def kExactConstCoeff {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ)) (φBar₀ : ℝ) (c : I → ℝ) : ℝ :=
  φBar₀ - ∑ m : I, c m * cellMonomialMoment Ω₀ x₀ (α m)

/-- Definitional formula for `kExactConstCoeff`. -/
theorem kExactConstCoeff_def {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ)) (φBar₀ : ℝ) (c : I → ℝ) :
    kExactConstCoeff Ω₀ x₀ α φBar₀ c = φBar₀ - ∑ m : I, c m * cellMonomialMoment Ω₀ x₀ (α m) := rfl

@[simp, grind =] theorem kExactConstCoeff_zero_right {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ)) (φBar₀ : ℝ) :
    kExactConstCoeff Ω₀ x₀ α φBar₀ 0 = φBar₀ := by simp [kExactConstCoeff]

/-- Constrained mean-preserving polynomial reconstruction
$\mathcal{R}_{\Omega_0, x_0}(\bar{\phi}_0, c)(x) = \bar{\phi}_0 + \sum_{m \in I} c_m\,\psi_m(x)$. -/
noncomputable def kExactRecon {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ))
    (φBar₀ : ℝ) (c : I → ℝ) (x : Fin d → ℝ) : ℝ :=
  φBar₀ + ∑ m : I, c m * meanZeroMonomial Ω₀ x₀ (α m) x

/-- Definitional formula for `kExactRecon`. -/
theorem kExactRecon_def {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ))
    (φBar₀ : ℝ) (c : I → ℝ) (x : Fin d → ℝ) :
    kExactRecon Ω₀ x₀ α φBar₀ c x = φBar₀ + ∑ m : I, c m * meanZeroMonomial Ω₀ x₀ (α m) x := rfl

@[simp, grind =] theorem kExactRecon_zero_right {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ)) (φBar₀ : ℝ) (x : Fin d → ℝ) :
    kExactRecon Ω₀ x₀ α φBar₀ 0 x = φBar₀ := by simp [kExactRecon]

/-- Rewrites `kExactRecon` in standard shifted-monomial form
`kExactConstCoeff Ω₀ x₀ α φBar₀ c + ∑ m, c m * shiftedMonomial x₀ (α m) x`. -/
theorem kExactRecon_eq_constCoeff_add_sum {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ))
    (φBar₀ : ℝ) (c : I → ℝ) (x : Fin d → ℝ) :
    kExactRecon Ω₀ x₀ α φBar₀ c x =
      kExactConstCoeff Ω₀ x₀ α φBar₀ c + ∑ m : I, c m * shiftedMonomial x₀ (α m) x := by
  simp only [kExactRecon_def, meanZeroMonomial_def, kExactConstCoeff_def, mul_sub,
    Finset.sum_sub_distrib]; ring

/-- Formal multivariate polynomial in `MvPolynomial (Fin d) ℝ` representing `kExactRecon`. -/
noncomputable def kExactReconPoly {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ))
    (φBar₀ : ℝ) (c : I → ℝ) : MvPolynomial (Fin d) ℝ :=
  MvPolynomial.C (kExactConstCoeff Ω₀ x₀ α φBar₀ c) +
    ∑ m : I, MvPolynomial.C (c m) * shiftedMonomialPoly x₀ (α m)

/-- Definitional formula for `kExactReconPoly`. -/
theorem kExactReconPoly_def {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ)) (φBar₀ : ℝ) (c : I → ℝ) :
    kExactReconPoly Ω₀ x₀ α φBar₀ c =
      MvPolynomial.C (kExactConstCoeff Ω₀ x₀ α φBar₀ c) +
        ∑ m : I, MvPolynomial.C (c m) * shiftedMonomialPoly x₀ (α m) := rfl

@[simp, grind =] theorem eval_kExactReconPoly {I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ))
    (φBar₀ : ℝ) (c : I → ℝ) (x : Fin d → ℝ) :
    MvPolynomial.eval x (kExactReconPoly Ω₀ x₀ α φBar₀ c) = kExactRecon Ω₀ x₀ α φBar₀ c x := by
  simp [kExactReconPoly, kExactRecon_eq_constCoeff_add_sum]

/-- If every multi-index `α m` has total degree at most `k`, then `kExactReconPoly` has total degree
at most `k`. -/
theorem totalDegree_kExactReconPoly_le {I : Type*} [Fintype I] {k : ℕ}
    (Ω₀ : Set (Fin d → ℝ)) (x₀ : Fin d → ℝ) {α : I → (Fin d → ℕ)}
    (hα : ∀ m : I, ∑ r : Fin d, α m r ≤ k) (φBar₀ : ℝ) (c : I → ℝ) :
    (kExactReconPoly Ω₀ x₀ α φBar₀ c).totalDegree ≤ k := by
  rw [kExactReconPoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun m _ ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_
  simpa using (totalDegree_shiftedMonomialPoly_le x₀ (α m)).trans (hα m)

private lemma measure_lt_top_of_isBounded {Ω : Set (Fin d → ℝ)} (hΩ : Bornology.IsBounded Ω) :
    volume Ω < ⊤ :=
  lt_of_le_of_lt (measure_mono subset_closure) hΩ.isCompact_closure.measure_lt_top

private lemma integrableOn_of_continuous_of_isBounded {Ω : Set (Fin d → ℝ)}
    (hΩ : Bornology.IsBounded Ω) {f : (Fin d → ℝ) → ℝ} (hf : Continuous f) :
    IntegrableOn f Ω volume :=
  (hf.continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set subset_closure

/-- On any cell `Ω₀` of positive finite real Lebesgue measure, the zeroth monomial moment equals
`1`. -/
theorem cellMonomialMoment_zero {Ω₀ : Set (Fin d → ℝ)} (hΩ₀ : 0 < volume.real Ω₀)
    (x₀ : Fin d → ℝ) : cellMonomialMoment Ω₀ x₀ 0 = 1 := by
  rw [cellMonomialMoment_def]
  simp only [shiftedMonomial_zero, setIntegral_const, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hΩ₀.ne'

/-- On any cell `Ω₀` of positive finite real Lebesgue measure, `meanZeroMonomial Ω₀ x₀ 0 = 0`. -/
@[simp, grind =] theorem meanZeroMonomial_zero {Ω₀ : Set (Fin d → ℝ)} (hΩ₀ : 0 < volume.real Ω₀)
    (x₀ x : Fin d → ℝ) : meanZeroMonomial Ω₀ x₀ 0 x = 0 := by
  rw [meanZeroMonomial_def, shiftedMonomial_zero, cellMonomialMoment_zero hΩ₀, sub_self]

/-- **Odd-degree moment vanishing under central symmetry.** If `Ω₀` is centrally symmetric about
`x₀` (`∀ x, x ∈ Ω₀ ↔ 2 • x₀ - x ∈ Ω₀`) and `Odd (∑ r, α r)`, then
`cellMonomialMoment Ω₀ x₀ α = 0`. -/
theorem cellMonomialMoment_eq_zero_of_centralSymm_of_odd {Ω₀ : Set (Fin d → ℝ)}
    {x₀ : Fin d → ℝ} {α : Fin d → ℕ}
    (hsymm : ∀ x : Fin d → ℝ, x ∈ Ω₀ ↔ (2 • x₀ - x) ∈ Ω₀) (hodd : Odd (∑ r : Fin d, α r)) :
    cellMonomialMoment Ω₀ x₀ α = 0 := by
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := MeasurableEquiv.subLeft (2 • x₀)
  have hmp : MeasurePreserving e volume volume := volume.measurePreserving_sub_left (2 • x₀)
  have hpre : e ⁻¹' Ω₀ = Ω₀ := Set.ext fun x ↦ (hsymm x).symm
  have hint_eq : ∫ x in Ω₀, shiftedMonomial x₀ α x = -∫ x in Ω₀, shiftedMonomial x₀ α x := by
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (shiftedMonomial x₀ α) Ω₀
    rw [hpre] at h1
    calc ∫ x in Ω₀, shiftedMonomial x₀ α x
        = ∫ x in Ω₀, shiftedMonomial x₀ α (2 • x₀ - x) := h1.symm
      _ = ∫ x in Ω₀, -shiftedMonomial x₀ α x := by
            congr 1; ext x; exact shiftedMonomial_two_smul_sub_of_odd x₀ hodd x
      _ = -∫ x in Ω₀, shiftedMonomial x₀ α x := integral_neg _
  have hzero : ∫ x in Ω₀, shiftedMonomial x₀ α x = 0 := by linarith
  rw [cellMonomialMoment_def, hzero, mul_zero]

/-- **First-order moment vanishing on centrally symmetric cells.** -/
theorem cellMonomialMoment_single_eq_zero_of_centralSymm
    {Ω₀ : Set (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    (hsymm : ∀ x : Fin d → ℝ, x ∈ Ω₀ ↔ (2 • x₀ - x) ∈ Ω₀) (r : Fin d) :
    cellMonomialMoment Ω₀ x₀ (Pi.single r 1) = 0 :=
  cellMonomialMoment_eq_zero_of_centralSymm_of_odd hsymm (by simp)

/-- On any bounded set `Ω₀ ⊆ Fin d → ℝ`, `meanZeroMonomial Ω₀ x₀ α` integrates to zero on `Ω₀`. -/
theorem setIntegral_meanZeroMonomial_eq_zero {Ω₀ : Set (Fin d → ℝ)}
    (hΩ₀_bdd : Bornology.IsBounded Ω₀) (x₀ : Fin d → ℝ) (α : Fin d → ℕ) :
    ∫ x in Ω₀, meanZeroMonomial Ω₀ x₀ α x = 0 := by
  have hfin : volume Ω₀ ≠ ⊤ := (measure_lt_top_of_isBounded hΩ₀_bdd).ne
  have hint := integrableOn_of_continuous_of_isBounded hΩ₀_bdd (continuous_shiftedMonomial x₀ α)
  rw [show (fun x ↦ meanZeroMonomial Ω₀ x₀ α x) =
      fun x ↦ shiftedMonomial x₀ α x - cellMonomialMoment Ω₀ x₀ α from rfl,
    integral_sub hint (integrableOn_const hfin), setIntegral_const, smul_eq_mul,
    cellMonomialMoment_def]
  by_cases hvol : volume.real Ω₀ = 0
  · simp [hvol, Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff hfin).mp hvol)]
  · rw [← mul_assoc, mul_inv_cancel₀ hvol, one_mul, sub_self]

/-- **Unconditional reference-cell conservation.** On any bounded set `Ω₀ ⊆ Fin d → ℝ` with
`0 < volume.real Ω₀`, the cell average of `kExactRecon Ω₀ x₀ α φBar₀ c` over `Ω₀` equals `φBar₀`. -/
theorem cellAvg_kExactRecon_eq {I : Type*} [Fintype I] {Ω₀ : Set (Fin d → ℝ)}
    (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_pos : 0 < volume.real Ω₀)
    (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ)) (φBar₀ : ℝ) (c : I → ℝ) :
    (volume.real Ω₀)⁻¹ * ∫ x in Ω₀, kExactRecon Ω₀ x₀ α φBar₀ c x = φBar₀ := by
  have hfin : volume Ω₀ ≠ ⊤ := (measure_lt_top_of_isBounded hΩ₀_bdd).ne
  have hpsi_int : ∀ m : I, IntegrableOn (fun x ↦ c m * meanZeroMonomial Ω₀ x₀ (α m) x) Ω₀ volume :=
    fun m ↦ integrableOn_of_continuous_of_isBounded hΩ₀_bdd
      (continuous_const.mul ((continuous_shiftedMonomial x₀ (α m)).sub continuous_const))
  have hsum_zero : ∫ x in Ω₀, (∑ m : I, c m * meanZeroMonomial Ω₀ x₀ (α m) x) = 0 := by
    rw [integral_finsetSum Finset.univ fun m _ ↦ hpsi_int m]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [integral_const_mul, setIntegral_meanZeroMonomial_eq_zero hΩ₀_bdd, mul_zero]
  rw [show kExactRecon Ω₀ x₀ α φBar₀ c =
      fun x ↦ φBar₀ + ∑ m : I, c m * meanZeroMonomial Ω₀ x₀ (α m) x from rfl,
    integral_add (integrableOn_const hfin) (integrable_finsetSum Finset.univ fun m _ ↦ hpsi_int m),
    hsum_zero, add_zero, setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hΩ₀_pos.ne',
    one_mul]
end MomentsAndConservation

/-! ### Inverse-distance stencil weights and constrained moment-difference system -/

section StencilSystem

variable {d : ℕ}

/-- Inverse squared Euclidean distance weight
$w(x_0, y) = \left(\sum_{r=0}^{d-1} (y_r - x_{0, r})^2\right)^{-1}$. -/
noncomputable def invSqDistWeight (x₀ y : Fin d → ℝ) : ℝ := (∑ r : Fin d, (y r - x₀ r) ^ 2)⁻¹

/-- Definitional formula for `invSqDistWeight`. -/
theorem invSqDistWeight_def (x₀ y : Fin d → ℝ) :
    invSqDistWeight x₀ y = (∑ r : Fin d, (y r - x₀ r) ^ 2)⁻¹ := rfl

@[simp, grind =] theorem invSqDistWeight_self (x₀ : Fin d → ℝ) :
    invSqDistWeight x₀ x₀ = 0 := by simp [invSqDistWeight]

/-- Symmetry of the inverse squared-distance weight. -/
theorem invSqDistWeight_comm (x₀ y : Fin d → ℝ) :
    invSqDistWeight x₀ y = invSqDistWeight y x₀ := by
  simp only [invSqDistWeight_def]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `invSqDistWeight`. -/
theorem invSqDistWeight_nonneg (x₀ y : Fin d → ℝ) : 0 ≤ invSqDistWeight x₀ y :=
  inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict positivity of `invSqDistWeight x₀ y` whenever `y ≠ x₀`. -/
theorem invSqDistWeight_pos {x₀ y : Fin d → ℝ} (hy : y ≠ x₀) : 0 < invSqDistWeight x₀ y := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hy
  refine inv_pos.mpr (lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hr)) ?_)
  exact Finset.single_le_sum (fun s _ ↦ sq_nonneg (y s - x₀ s)) (Finset.mem_univ r)

/-- Translation invariance of `invSqDistWeight`. -/
@[simp, grind =] theorem invSqDistWeight_add_right (x₀ y z : Fin d → ℝ) :
    invSqDistWeight (x₀ + z) (y + z) = invSqDistWeight x₀ y := by
  simp [invSqDistWeight_def, add_sub_add_right_eq_sub]

/-- Inverse-quadratic scaling of `invSqDistWeight` under uniform dilation `c • ·`. -/
theorem invSqDistWeight_smul (c : ℝ) (x₀ y : Fin d → ℝ) :
    invSqDistWeight (c • x₀) (c • y) = (c ^ 2)⁻¹ * invSqDistWeight x₀ y := by
  rw [invSqDistWeight_def, invSqDistWeight_def, ← mul_inv]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Constrained $k$-exact moment-difference matrix
$A_{j, m} = w_j \bigl(M_{\alpha_m}(\Omega_j; x_0) - M_{\alpha_m}(\Omega_0; x_0)\bigr)$. -/
noncomputable def kExactMatrix {J I : Type*}
    (Ω₀ : Set (Fin d → ℝ)) (Ω : J → Set (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (α : I → (Fin d → ℕ)) (w : J → ℝ) : Matrix J I ℝ :=
  Matrix.of fun j m ↦ w j * (cellMonomialMoment (Ω j) x₀ (α m) - cellMonomialMoment Ω₀ x₀ (α m))

/-- Definitional formula for `kExactMatrix`. -/
theorem kExactMatrix_def {J I : Type*}
    (Ω₀ : Set (Fin d → ℝ)) (Ω : J → Set (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (α : I → (Fin d → ℕ)) (w : J → ℝ) :
    kExactMatrix Ω₀ Ω x₀ α w =
      Matrix.of fun j m ↦
        w j * (cellMonomialMoment (Ω j) x₀ (α m) - cellMonomialMoment Ω₀ x₀ (α m)) := rfl

@[simp, grind =] theorem kExactMatrix_apply {J I : Type*}
    (Ω₀ : Set (Fin d → ℝ)) (Ω : J → Set (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (α : I → (Fin d → ℕ)) (w : J → ℝ) (j : J) (m : I) :
    kExactMatrix Ω₀ Ω x₀ α w j m =
      w j * (cellMonomialMoment (Ω j) x₀ (α m) - cellMonomialMoment Ω₀ x₀ (α m)) := rfl

/-- Weighted cell-average difference right-hand side $b_j = w_j (\bar{\phi}_j - \bar{\phi}_0)$. -/
noncomputable def kExactRHS {J : Type*} (w : J → ℝ) (φBar₀ : ℝ) (φBar : J → ℝ) : J → ℝ :=
  fun j ↦ w j * (φBar j - φBar₀)

/-- Definitional formula for `kExactRHS`. -/
theorem kExactRHS_def {J : Type*} (w : J → ℝ) (φBar₀ : ℝ) (φBar : J → ℝ) :
    kExactRHS w φBar₀ φBar = fun j ↦ w j * (φBar j - φBar₀) := rfl

@[simp, grind =] theorem kExactRHS_apply {J : Type*} (w : J → ℝ) (φBar₀ : ℝ) (φBar : J → ℝ)
    (j : J) : kExactRHS w φBar₀ φBar j = w j * (φBar j - φBar₀) := rfl

@[simp, grind =] theorem kExactRHS_const {J : Type*} (w : J → ℝ) (φBar₀ : ℝ) :
    kExactRHS w φBar₀ (fun _ ↦ φBar₀) = 0 := by ext j; simp [kExactRHS]

end StencilSystem

/-! ### Gaussian elimination equivalence and Barth–Ollivier-Gooch $k$-exact reproduction -/

section Reproduction

/-- **Gaussian elimination of the constant mode.** `(c₀, c)` satisfies the exact reference-cell
conservation equation `c₀ + ∑ m, c m * M(Ω₀) = φBar₀` and all weighted neighbor mean equations
`w j * (c₀ + ∑ m, c m * M(Ω j)) = w j * φBar j` iff `c₀ = kExactConstCoeff Ω₀ x₀ α φBar₀ c` and
`kExactMatrix Ω₀ Ω x₀ α w *ᵥ c = kExactRHS w φBar₀ φBar`. -/
theorem kExact_gaussian_elimination_iff {d : ℕ} {J I : Type*} [Fintype I]
    (Ω₀ : Set (Fin d → ℝ)) (Ω : J → Set (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (α : I → (Fin d → ℕ)) (w : J → ℝ) (φBar₀ : ℝ) (φBar : J → ℝ) (c₀ : ℝ) (c : I → ℝ) :
    (c₀ + ∑ m : I, c m * cellMonomialMoment Ω₀ x₀ (α m) = φBar₀ ∧
      ∀ j : J, w j * (c₀ + ∑ m : I, c m * cellMonomialMoment (Ω j) x₀ (α m)) = w j * φBar j) ↔
      (c₀ = kExactConstCoeff Ω₀ x₀ α φBar₀ c ∧
        kExactMatrix Ω₀ Ω x₀ α w *ᵥ c = kExactRHS w φBar₀ φBar) := by
  have hc₀ : c₀ + ∑ m : I, c m * cellMonomialMoment Ω₀ x₀ (α m) = φBar₀ ↔
      c₀ = kExactConstCoeff Ω₀ x₀ α φBar₀ c := by rw [kExactConstCoeff_def, eq_sub_iff_add_eq]
  have hrow : ∀ j : J, (kExactMatrix Ω₀ Ω x₀ α w *ᵥ c) j =
      w j * ∑ m : I, c m * cellMonomialMoment (Ω j) x₀ (α m) -
        w j * ∑ m : I, c m * cellMonomialMoment Ω₀ x₀ (α m) := fun j ↦ by
    simp only [Matrix.mulVec, dotProduct, kExactMatrix_apply]
    calc ∑ m : I, w j * (cellMonomialMoment (Ω j) x₀ (α m) - cellMonomialMoment Ω₀ x₀ (α m)) * c m
        = w j * ∑ m : I, (c m * cellMonomialMoment (Ω j) x₀ (α m) -
            c m * cellMonomialMoment Ω₀ x₀ (α m)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := by rw [Finset.sum_sub_distrib, mul_sub]
  refine ⟨fun ⟨h0, hj⟩ ↦ ⟨hc₀.mp h0, funext fun j ↦ ?_⟩, fun ⟨h0, hmat⟩ ↦ ⟨hc₀.mpr h0, fun j ↦ ?_⟩⟩
  · have hj' := hj j; rw [hc₀.mp h0, kExactConstCoeff_def] at hj'
    rw [hrow j, kExactRHS_apply]; linarith
  · have hj' := congrFun hmat j; rw [hrow j, kExactRHS_apply] at hj'
    rw [h0, kExactConstCoeff_def]; linarith

/-- Invertibility of `Aᵀ * A` for `A = kExactMatrix Ω₀ Ω x₀ α w` is equivalent to injectivity of
`A.mulVec`. -/
theorem isUnit_transpose_mul_self_kExactMatrix_iff {d : ℕ} {J I : Type*}
    [Fintype J] [Fintype I] [DecidableEq I]
    (Ω₀ : Set (Fin d → ℝ)) (Ω : J → Set (Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (α : I → (Fin d → ℕ)) (w : J → ℝ) :
    let A := kExactMatrix Ω₀ Ω x₀ α w
    IsUnit (Aᵀ * A) ↔ Function.Injective A.mulVec := by
  intro A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A

/-- Finite set of all non-constant multi-indices $\alpha \in \mathbb{N}^d$ with
$1 \le \sum_{r=0}^{d-1} \alpha_r \le k$. -/
def nonConstMultiIndices (d k : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
    fun α ↦ 1 ≤ ∑ r : Fin d, α r ∧ ∑ r : Fin d, α r ≤ k

/-- Definitional formula for `nonConstMultiIndices`. -/
theorem nonConstMultiIndices_def (d k : ℕ) :
    nonConstMultiIndices d k =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (k + 1)).filter
        fun α ↦ 1 ≤ ∑ r : Fin d, α r ∧ ∑ r : Fin d, α r ≤ k := rfl

@[simp, grind =] theorem mem_nonConstMultiIndices {d k : ℕ} {α : Fin d → ℕ} :
    α ∈ nonConstMultiIndices d k ↔ 1 ≤ ∑ r : Fin d, α r ∧ ∑ r : Fin d, α r ≤ k := by
  rw [nonConstMultiIndices_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨h1, hk⟩ ↦ ⟨fun r ↦ Finset.mem_range.mpr ?_, h1, hk⟩⟩
  have hle := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r); omega

@[simp, grind =] theorem nonConstMultiIndices_zero_right (d : ℕ) :
    nonConstMultiIndices d 0 = ∅ := by
  ext α; simp only [mem_nonConstMultiIndices, Finset.notMem_empty, iff_false]; omega

@[simp, grind =] theorem nonConstMultiIndices_zero_left (k : ℕ) : nonConstMultiIndices 0 k = ∅ := by
  ext α; simp

/-- The zero multi-index never belongs to `nonConstMultiIndices d k`. -/
theorem zero_notMem_nonConstMultiIndices (d k : ℕ) :
    (0 : Fin d → ℕ) ∉ nonConstMultiIndices d k := by simp

/-- Exact cardinality of `nonConstMultiIndices d k`: `(k + d).choose d - 1`. -/
theorem card_nonConstMultiIndices (d k : ℕ) :
    (nonConstMultiIndices d k).card = (k + d).choose d - 1 := by
  classical
  let S : Finset (Fin d → ℕ) := insert 0 (nonConstMultiIndices d k)
  let T : Finset (Fin d →₀ ℕ) :=
    (Finset.range (k + 1)).biUnion fun j ↦ (Finset.univ : Finset (Fin d)).finsuppAntidiag j
  let emb : (Fin d → ℕ) ↪ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding
  have hmemS : ∀ α : Fin d → ℕ, α ∈ S ↔ ∑ r : Fin d, α r ≤ k := fun α ↦ by
    rw [Finset.mem_insert, mem_nonConstMultiIndices]; refine ⟨?_, fun hk ↦ ?_⟩
    · rintro (rfl | ⟨_, hk⟩)
      · simp
      · exact hk
    · by_cases h0 : ∑ r : Fin d, α r = 0
      · left; ext r; exact Finset.sum_eq_zero_iff.mp h0 r (Finset.mem_univ r)
      · right; exact ⟨Nat.one_le_iff_ne_zero.mpr h0, hk⟩
  have hmap : S.map emb = T := by
    ext p
    simp only [Finset.mem_map, T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
    refine ⟨?_, fun ⟨j, hj, hpj, _⟩ ↦ ?_⟩
    · rintro ⟨α, hα, rfl⟩
      exact ⟨∑ r : Fin d, α r, Nat.lt_succ_of_le ((hmemS α).mp hα),
        by simp [emb], Finset.subset_univ _⟩
    · refine ⟨p, (hmemS p).mpr ?_, by ext r; simp [emb]⟩
      have hsum : ∑ r : Fin d, p r = j := by simpa [Finsupp.sum_fintype] using hpj
      omega
  have hcardT : T.card = (k + d).choose d := by
    rw [Finset.card_biUnion]
    · simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose]
    · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun p hi hj ↦ hij ?_
      rw [Finset.mem_finsuppAntidiag] at hi hj; exact hi.1.symm.trans hj.1
  have hcardS := Finset.card_insert_of_notMem (zero_notMem_nonConstMultiIndices d k)
  have heq : (nonConstMultiIndices d k).card + 1 = (k + d).choose d := by
    rw [← hcardS, ← Finset.card_map emb, hmap, hcardT]
  omega

/-- **Shifted polynomial Taylor expansion.** Every `Q : MvPolynomial (Fin d) ℝ` of total degree at
most `k` expands around `x₀ : Fin d → ℝ` as
`C q₀ + ∑ α ∈ nonConstMultiIndices d k, C (q α) * shiftedMonomialPoly x₀ α` with
`q₀ = MvPolynomial.eval x₀ Q`. -/
theorem exists_shiftedMonomialPoly_expansion_of_totalDegree_le {d k : ℕ}
    (x₀ : Fin d → ℝ) {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.totalDegree ≤ k) :
    ∃ (q₀ : ℝ) (q : (Fin d → ℕ) → ℝ),
      q₀ = MvPolynomial.eval x₀ Q ∧
        Q = MvPolynomial.C q₀ +
          ∑ α ∈ nonConstMultiIndices d k, MvPolynomial.C (q α) * shiftedMonomialPoly x₀ α := by
  classical
  let Tplus : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
    MvPolynomial.aeval fun r : Fin d ↦ MvPolynomial.X r + MvPolynomial.C (x₀ r)
  let Tminus : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
    MvPolynomial.aeval fun r : Fin d ↦ MvPolynomial.X r - MvPolynomial.C (x₀ r)
  have hcomp : Tminus.comp Tplus = AlgHom.id ℝ (MvPolynomial (Fin d) ℝ) := by
    ext r; simp [Tplus, Tminus]
  let P : MvPolynomial (Fin d) ℝ := Tplus Q
  have hQP : Q = Tminus P := by simpa [P] using (AlgHom.congr_fun hcomp Q).symm
  have hP_deg : P.totalDegree ≤ k :=
    (MvPolynomial.mem_restrictTotalDegree (Fin d) k P).mp <|
      MvPolynomial.aeval_mem_restrictTotalDegree (fun r ↦ totalDegree_X_add_C_le r (x₀ r))
        ((MvPolynomial.mem_restrictTotalDegree (Fin d) k Q).mpr hQ)
  let S : Finset (Fin d → ℕ) := insert 0 (nonConstMultiIndices d k)
  let emb : (Fin d → ℕ) ↪ (Fin d →₀ ℕ) := Finsupp.equivFunOnFinite.symm.toEmbedding
  have hsupp : P.support ⊆ S.map emb := fun s hs ↦ by
    rw [Finset.mem_map]; refine ⟨s, ?_, by ext r; simp [emb]⟩
    have hs_deg : ∑ r : Fin d, s r ≤ k := by
      simpa [Finsupp.sum_fintype] using (MvPolynomial.le_totalDegree hs).trans hP_deg
    rw [Finset.mem_insert, mem_nonConstMultiIndices]
    by_cases h0 : ∑ r : Fin d, s r = 0
    · left; ext r; exact Finset.sum_eq_zero_iff.mp h0 r (Finset.mem_univ r)
    · right; exact ⟨Nat.one_le_iff_ne_zero.mpr h0, hs_deg⟩
  have hP_sum : P = ∑ α ∈ S, MvPolynomial.monomial (emb α) (P.coeff (emb α)) := by
    conv_lhs => rw [P.as_sum]
    rw [Finset.sum_subset hsupp fun s _ hs ↦ by simp [MvPolynomial.notMem_support_iff.mp hs]]
    exact Finset.sum_map S emb fun s ↦ MvPolynomial.monomial s (P.coeff s)
  have hTminus_mon : ∀ α : Fin d → ℕ,
      Tminus (MvPolynomial.monomial (emb α) (P.coeff (emb α))) =
        MvPolynomial.C (P.coeff (emb α)) * shiftedMonomialPoly x₀ α := fun α ↦ by
    dsimp only [Tminus]
    rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul,
      mul_one, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rfl
  have hemb0 : emb 0 = 0 := by ext r; simp [emb]
  have hQ_exp : Q = MvPolynomial.C (P.coeff 0) +
      ∑ α ∈ nonConstMultiIndices d k,
        MvPolynomial.C (P.coeff (emb α)) * shiftedMonomialPoly x₀ α := by
    calc Q = Tminus P := hQP
      _ = Tminus (∑ α ∈ S, MvPolynomial.monomial (emb α) (P.coeff (emb α))) :=
            congrArg Tminus hP_sum
      _ = ∑ α ∈ S, MvPolynomial.C (P.coeff (emb α)) * shiftedMonomialPoly x₀ α := by
            rw [map_sum]; exact Finset.sum_congr rfl fun α _ ↦ hTminus_mon α
      _ = _ := by
            rw [Finset.sum_insert (zero_notMem_nonConstMultiIndices d k), hemb0,
              shiftedMonomialPoly_zero, mul_one]
  have hq0 : P.coeff 0 = MvPolynomial.eval x₀ Q := by
    have heval := congrArg (MvPolynomial.eval x₀) hQ_exp
    simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, eval_shiftedMonomialPoly] at heval
    have hvan : ∑ α ∈ nonConstMultiIndices d k, P.coeff (emb α) * shiftedMonomial x₀ α x₀ = 0 :=
      Finset.sum_eq_zero fun α hα ↦ by
        rw [shiftedMonomial_self_of_pos x₀ (mem_nonConstMultiIndices.mp hα).1, mul_zero]
    linarith
  exact ⟨P.coeff 0, fun α ↦ P.coeff (emb α), hq0, hQ_exp⟩

private lemma cellAvg_linear_comb_shiftedMonomial {d : ℕ} {I : Type*} [Fintype I]
    {Ω : Set (Fin d → ℝ)} (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_pos : 0 < volume.real Ω)
    (x₀ : Fin d → ℝ) (α : I → (Fin d → ℕ)) (q₀ : ℝ) (q : I → ℝ) {Q : MvPolynomial (Fin d) ℝ}
    (hQ_eval : ∀ x : Fin d → ℝ,
      MvPolynomial.eval x Q = q₀ + ∑ m : I, q m * shiftedMonomial x₀ (α m) x) :
    (volume.real Ω)⁻¹ * ∫ x in Ω, MvPolynomial.eval x Q =
      q₀ + ∑ m : I, q m * cellMonomialMoment Ω x₀ (α m) := by
  have hfin : volume Ω ≠ ⊤ := (measure_lt_top_of_isBounded hΩ_bdd).ne
  have hm_int : ∀ m : I, IntegrableOn (fun x ↦ q m * shiftedMonomial x₀ (α m) x) Ω volume :=
    fun m ↦ integrableOn_of_continuous_of_isBounded hΩ_bdd
      (continuous_const.mul (continuous_shiftedMonomial x₀ (α m)))
  have hsum_eq : ∫ x in Ω, (∑ m : I, q m * shiftedMonomial x₀ (α m) x) =
      ∑ m : I, q m * ∫ x in Ω, shiftedMonomial x₀ (α m) x := by
    rw [integral_finsetSum Finset.univ fun m _ ↦ hm_int m]
    exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
  rw [funext hQ_eval, integral_add (integrableOn_const hfin)
      (integrable_finsetSum Finset.univ fun m _ ↦ hm_int m),
    setIntegral_const, smul_eq_mul, hsum_eq, mul_add, ← mul_assoc, inv_mul_cancel₀ hΩ_pos.ne',
    one_mul, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [cellMonomialMoment_def]; ring

/-- **Generalized $k$-exact polynomial reproduction under multi-index coverage.** If `Ω₀` and
every `Ω j` are bounded positive-volume cells in `Fin d → ℝ`, `α : I → (Fin d → ℕ)` covers
`nonConstMultiIndices d k`, and `(kExactMatrix Ω₀ Ω x₀ α w).mulVec` is injective, then for every
polynomial `Q` of total degree at most `k`, the Moore–Penrose pseudoinverse solution
`cStar = A.pinv *ᵥ b` is a Euclidean least-squares minimizer satisfying `A *ᵥ cStar = b` and
reproducing `Q` identically across `Fin d → ℝ`. -/
theorem kExactRecon_pinv_eq_eval_of_surjOn {d k : ℕ} {J I : Type*}
    [Fintype J] [Fintype I] [DecidableEq I]
    {Ω₀ : Set (Fin d → ℝ)} (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_pos : 0 < volume.real Ω₀)
    {Ω : J → Set (Fin d → ℝ)} (hΩ_bdd : ∀ j, Bornology.IsBounded (Ω j))
    (hΩ_pos : ∀ j, 0 < volume.real (Ω j)) (x₀ : Fin d → ℝ) {α : I → (Fin d → ℕ)}
    (hα : ∀ β ∈ nonConstMultiIndices d k, ∃ m : I, α m = β) (w : J → ℝ)
    (hinj : Function.Injective (kExactMatrix Ω₀ Ω x₀ α w).mulVec)
    {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.totalDegree ≤ k) :
    let φBar₀ := (volume.real Ω₀)⁻¹ * ∫ x in Ω₀, MvPolynomial.eval x Q
    let φBar : J → ℝ := fun j ↦ (volume.real (Ω j))⁻¹ * ∫ x in Ω j, MvPolynomial.eval x Q
    let A := kExactMatrix Ω₀ Ω x₀ α w
    let b := kExactRHS w φBar₀ φBar
    let cStar : I → ℝ := A.pinv *ᵥ b
    A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 cStar) ∧
      A *ᵥ cStar = b ∧
      ∀ x : Fin d → ℝ, kExactRecon Ω₀ x₀ α φBar₀ cStar x = MvPolynomial.eval x Q := by
  classical
  intro φBar₀ φBar A b cStar
  obtain ⟨q₀, qCoeff, _, hQ_exp⟩ := exists_shiftedMonomialPoly_expansion_of_totalDegree_le x₀ hQ
  choose idx hidx using fun β : nonConstMultiIndices d k ↦ hα β.1 β.2
  let q : I → ℝ := fun m ↦ ∑ β : nonConstMultiIndices d k, if idx β = m then qCoeff β.1 else 0
  have hQ_eval : ∀ x : Fin d → ℝ,
      MvPolynomial.eval x Q = q₀ + ∑ m : I, q m * shiftedMonomial x₀ (α m) x := fun x ↦ by
    have hev := congrArg (MvPolynomial.eval x) hQ_exp
    simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, eval_shiftedMonomialPoly] at hev
    rw [hev]; congr 1; rw [← Finset.sum_coe_sort (nonConstMultiIndices d k)]
    calc ∑ β : nonConstMultiIndices d k, qCoeff β.1 * shiftedMonomial x₀ β.1 x
        = ∑ β : nonConstMultiIndices d k,
            ∑ m : I, (if idx β = m then qCoeff β.1 else 0) * shiftedMonomial x₀ (α m) x := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.sum_eq_single (idx β)]
            · simp [hidx β]
            · intro m _ hm; simp [Ne.symm hm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ m : I, q m * shiftedMonomial x₀ (α m) x := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hφ0 := (cellAvg_linear_comb_shiftedMonomial hΩ₀_bdd hΩ₀_pos x₀ α q₀ q hQ_eval).symm
  have hφj : ∀ j : J, w j * (q₀ + ∑ m : I, q m * cellMonomialMoment (Ω j) x₀ (α m)) =
      w j * φBar j := fun j ↦ congrArg (w j * ·)
    (cellAvg_linear_comb_shiftedMonomial (hΩ_bdd j) (hΩ_pos j) x₀ α q₀ q hQ_eval).symm
  obtain ⟨hq₀, hAq⟩ :=
    (kExact_gaussian_elimination_iff Ω₀ Ω x₀ α w φBar₀ φBar q₀ q).mp ⟨hφ0, hφj⟩
  change A *ᵥ q = b at hAq
  have hlin : A.pinv.toEuclideanLin (WithLp.toLp 2 b) = WithLp.toLp 2 cStar := by
    ext m; simp [cStar, Matrix.toLpLin_apply]
  have hAcStar : A *ᵥ cStar = b := by
    dsimp only [cStar]
    rw [← hAq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  refine ⟨hlin ▸ Matrix.isLeastSquaresSol_pinv A (WithLp.toLp 2 b), hAcStar, fun x ↦ ?_⟩
  rw [hinj (hAcStar.trans hAq.symm), kExactRecon_eq_constCoeff_add_sum, ← hq₀, hQ_eval]

/-- **Barth–Ollivier-Gooch $k$-exact polynomial reproduction.** If `Ω₀` and every neighbor cell
`Ω j` are bounded positive-volume subsets of `Fin d → ℝ`, `α : I ≃ nonConstMultiIndices d k`
bijectively enumerates all non-constant multi-indices of total degree at most `k`, and
`c ↦ kExactMatrix Ω₀ Ω x₀ (fun m ↦ (α m).1) w *ᵥ c` is injective, then for every `Q` with
`Q.totalDegree ≤ k`, the Moore–Penrose least-squares solution `cStar = A.pinv *ᵥ b` satisfies
`A *ᵥ cStar = b` and reproduces `Q` everywhere on `Fin d → ℝ`. -/
theorem kExactRecon_pinv_eq_eval_of_totalDegree_le {d k : ℕ} {J I : Type*}
    [Fintype J] [Fintype I] [DecidableEq I]
    {Ω₀ : Set (Fin d → ℝ)} (hΩ₀_bdd : Bornology.IsBounded Ω₀) (hΩ₀_pos : 0 < volume.real Ω₀)
    {Ω : J → Set (Fin d → ℝ)} (hΩ_bdd : ∀ j, Bornology.IsBounded (Ω j))
    (hΩ_pos : ∀ j, 0 < volume.real (Ω j))
    (x₀ : Fin d → ℝ) (α : I ≃ nonConstMultiIndices d k) (w : J → ℝ)
    (hinj : Function.Injective (kExactMatrix Ω₀ Ω x₀ (fun m ↦ (α m).1) w).mulVec)
    {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.totalDegree ≤ k) :
    let φBar₀ := (volume.real Ω₀)⁻¹ * ∫ x in Ω₀, MvPolynomial.eval x Q
    let φBar : J → ℝ := fun j ↦ (volume.real (Ω j))⁻¹ * ∫ x in Ω j, MvPolynomial.eval x Q
    let A := kExactMatrix Ω₀ Ω x₀ (fun m ↦ (α m).1) w
    let b := kExactRHS w φBar₀ φBar
    let cStar : I → ℝ := A.pinv *ᵥ b
    A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 cStar) ∧
      A *ᵥ cStar = b ∧
      ∀ x : Fin d → ℝ,
        kExactRecon Ω₀ x₀ (fun m ↦ (α m).1) φBar₀ cStar x = MvPolynomial.eval x Q :=
  kExactRecon_pinv_eq_eval_of_surjOn hΩ₀_bdd hΩ₀_pos hΩ_bdd hΩ_pos x₀
    (fun β hβ ↦ ⟨α.symm ⟨β, hβ⟩, by simp⟩) w hinj hQ

end Reproduction

/-! ### Planar rectangular divergence moments and rank-deficiency sharpness -/

section RectangularMomentsAndSharpness

private lemma setIntegral_Icc_sub_pow {a b : ℝ} (hab : a ≤ b) (s₀ : ℝ) (p : ℕ) :
    ∫ s in Set.Icc a b, (s - s₀) ^ p =
      ((b - s₀) ^ (p + 1) - (a - s₀) ^ (p + 1)) / ((p : ℝ) + 1) := by
  have hp_ne : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ (s - s₀) ^ (p + 1)) (((p : ℝ) + 1) * (s - s₀) ^ p) s := fun s _ ↦ by
    convert ((hasDerivAt_id s).sub_const s₀).pow (p + 1) using 1
    · rfl
    · push_cast; simp
  have hcont : Continuous fun s : ℝ ↦ (s - s₀) ^ p := (continuous_id.sub continuous_const).pow p
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul hcont).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul] at hint
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, eq_div_iff hp_ne]
  linarith

/-- **Exact divergence-antiderivative evaluation on axis-aligned planar rectangles.** On
`Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁ ⊆ ℝ × ℝ` (`a₀ ≤ b₀`, `a₁ ≤ b₁`), the double integral of
`(x - x₀) ^ m * (y - y₀) ^ n` equals both the boundary horizontal-flux integral of
$F_1(x, y) = \frac{(x - x_0)^{m+1}}{m + 1} (y - y_0)^n$ across $x = b_0$ and $x = a_0$ and the
factored 1D antiderivative product. -/
theorem setIntegral_prod_Icc_pow_sub_eq_flux_diff {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : a₀ ≤ b₀) (ha₁ : a₁ ≤ b₁) (x₀ y₀ : ℝ) (m n : ℕ) :
    (∫ p in Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁, (p.1 - x₀) ^ m * (p.2 - y₀) ^ n =
        ∫ y in Set.Icc a₁ b₁,
          ((b₀ - x₀) ^ (m + 1) / ((m : ℝ) + 1) * (y - y₀) ^ n -
            (a₀ - x₀) ^ (m + 1) / ((m : ℝ) + 1) * (y - y₀) ^ n)) ∧
      (∫ p in Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁, (p.1 - x₀) ^ m * (p.2 - y₀) ^ n =
        ((b₀ - x₀) ^ (m + 1) - (a₀ - x₀) ^ (m + 1)) / ((m : ℝ) + 1) *
          (((b₁ - y₀) ^ (n + 1) - (a₁ - y₀) ^ (n + 1)) / ((n : ℝ) + 1))) := by
  have hint1 : IntegrableOn (fun x : ℝ ↦ (x - x₀) ^ m) (Set.Icc a₀ b₀) volume :=
    ((continuous_id.sub continuous_const).pow m).continuousOn.integrableOn_compact isCompact_Icc
  have hint2 : IntegrableOn (fun y : ℝ ↦ (y - y₀) ^ n) (Set.Icc a₁ b₁) volume :=
    ((continuous_id.sub continuous_const).pow n).continuousOn.integrableOn_compact isCompact_Icc
  have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ (p.1 - x₀) ^ m * (p.2 - y₀) ^ n)
      (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) (volume.prod volume) := by
    simpa [IntegrableOn, Measure.prod_restrict] using hint1.integrable.mul_prod hint2.integrable
  have hfub : ∫ p in Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁, (p.1 - x₀) ^ m * (p.2 - y₀) ^ n =
      ((b₀ - x₀) ^ (m + 1) - (a₀ - x₀) ^ (m + 1)) / ((m : ℝ) + 1) *
        (((b₁ - y₀) ^ (n + 1) - (a₁ - y₀) ^ (n + 1)) / ((n : ℝ) + 1)) := by
    change ∫ p in Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁,
        (p.1 - x₀) ^ m * (p.2 - y₀) ^ n ∂(volume.prod volume) = _
    rw [setIntegral_prod _ hprod]
    simp_rw [integral_const_mul, setIntegral_Icc_sub_pow ha₁ y₀ n, integral_mul_const,
      setIntegral_Icc_sub_pow ha₀ x₀ m]
  refine ⟨?_, hfub⟩
  have hrew : (fun y : ℝ ↦ (b₀ - x₀) ^ (m + 1) / ((m : ℝ) + 1) * (y - y₀) ^ n -
      (a₀ - x₀) ^ (m + 1) / ((m : ℝ) + 1) * (y - y₀) ^ n) =
      fun y ↦ (((b₀ - x₀) ^ (m + 1) - (a₀ - x₀) ^ (m + 1)) / ((m : ℝ) + 1)) * (y - y₀) ^ n := by
    ext y; ring
  rw [hfub, hrew, integral_const_mul, setIntegral_Icc_sub_pow ha₁ y₀ n]

/-- Closed-form integral of `shiftedMonomial x₀ α` over a planar axis-aligned rectangle
`MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) ⊆ Fin 2 → ℝ`. -/
theorem setIntegral_shiftedMonomial_rect2D {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : a₀ ≤ b₀) (ha₁ : a₁ ≤ b₁)
    (x₀ : Fin 2 → ℝ) (α : Fin 2 → ℕ) :
    ∫ x in MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁),
        shiftedMonomial x₀ α x =
      ((b₀ - x₀ 0) ^ (α 0 + 1) - (a₀ - x₀ 0) ^ (α 0 + 1)) / ((α 0 : ℝ) + 1) *
        (((b₁ - x₀ 1) ^ (α 1 + 1) - (a₁ - x₀ 1) ^ (α 1 + 1)) / ((α 1 : ℝ) + 1)) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ (p.1 - x₀ 0) ^ (α 0) * (p.2 - x₀ 1) ^ (α 1)
  have hg_comp : (fun x : Fin 2 → ℝ ↦ g (MeasurableEquiv.finTwoArrow x)) =
      shiftedMonomial x₀ α := by ext x; simp [g, shiftedMonomial_def, Fin.prod_univ_two]
  rw [← hg_comp, (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding g (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)]
  exact (setIntegral_prod_Icc_pow_sub_eq_flux_diff ha₀ ha₁ (x₀ 0) (x₀ 1) (α 0) (α 1)).2

/-- Closed-form cell-averaged monomial moment `cellMonomialMoment` on a non-degenerate planar
rectangle `MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)` (`a₀ < b₀`,
`a₁ < b₁`). -/
theorem cellMonomialMoment_rect2D {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁)
    (x₀ : Fin 2 → ℝ) (α : Fin 2 → ℕ) :
    cellMonomialMoment (MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)) x₀ α =
      ((b₀ - x₀ 0) ^ (α 0 + 1) - (a₀ - x₀ 0) ^ (α 0 + 1)) / (((α 0 : ℝ) + 1) * (b₀ - a₀)) *
        (((b₁ - x₀ 1) ^ (α 1 + 1) - (a₁ - x₀ 1) ^ (α 1 + 1)) / (((α 1 : ℝ) + 1) * (b₁ - a₁))) := by
  let R : Set (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)
  have hvol : volume.real R = (b₀ - a₀) * (b₁ - a₁) := by
    have hm : volume R = volume (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) :=
      (volume_preserving_finTwoArrow ℝ).measure_preimage
        (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
    rw [Measure.real, hm, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha₀.le), ENNReal.toReal_ofReal (sub_nonneg.mpr ha₁.le)]
  have hb0 : b₀ - a₀ ≠ 0 := sub_ne_zero.mpr ha₀.ne'
  have hb1 : b₁ - a₁ ≠ 0 := sub_ne_zero.mpr ha₁.ne'
  have hα0 : ((α 0 : ℝ) + 1) ≠ 0 := by positivity
  have hα1 : ((α 1 : ℝ) + 1) ≠ 0 := by positivity
  rw [cellMonomialMoment_def, hvol, setIntegral_shiftedMonomial_rect2D ha₀.le ha₁.le x₀ α]
  field_simp [hb0, hb1, hα0, hα1]

/-- Explicit bijection `Fin 2 ≃ nonConstMultiIndices 2 1` (`0 ↦ ![1, 0]`, `1 ↦ ![0, 1]`). -/
def finTwoEquivNonConstMultiIndicesOne : Fin 2 ≃ nonConstMultiIndices 2 1 where
  toFun i := if i = 0 then ⟨![1, 0], by simp [mem_nonConstMultiIndices, Fin.sum_univ_two]⟩
    else ⟨![0, 1], by simp [mem_nonConstMultiIndices, Fin.sum_univ_two]⟩
  invFun α := if α.1 0 = 1 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv := by
    rintro ⟨α, hα⟩; rw [mem_nonConstMultiIndices, Fin.sum_univ_two] at hα
    by_cases h0 : α 0 = 1
    · have h1 : α 1 = 0 := by omega
      have hα_eq : α = ![1, 0] := funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩); subst hα_eq; rfl
    · have h0' : α 0 = 0 := by omega
      have h1 : α 1 = 1 := by omega
      have hα_eq : α = ![0, 1] := funext (Fin.forall_fin_two.mpr ⟨h0', h1⟩); subst hα_eq; rfl

@[simp, grind =] theorem finTwoEquivNonConstMultiIndicesOne_zero :
    (finTwoEquivNonConstMultiIndicesOne 0).1 = ![1, 0] := rfl

@[simp, grind =] theorem finTwoEquivNonConstMultiIndicesOne_one :
    (finTwoEquivNonConstMultiIndicesOne 1).1 = ![0, 1] := rfl

private lemma setIntegral_sub_y_eq_zero_of_horizSymm {Ω : Set (Fin 2 → ℝ)} {x₀ : Fin 2 → ℝ}
    (hsymm : ∀ x : Fin 2 → ℝ, x ∈ Ω ↔ ![x 0, 2 * x₀ 1 - x 1] ∈ Ω) :
    ∫ x in Ω, (x 1 - x₀ 1) = 0 := by
  let e : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.trans
    (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subLeft (2 * x₀ 1))).trans
      MeasurableEquiv.finTwoArrow.symm)
  have hmp : MeasurePreserving e volume volume := ((volume_preserving_finTwoArrow ℝ).symm).comp
    (((MeasurePreserving.id volume).prod (volume.measurePreserving_sub_left (2 * x₀ 1))).comp
      (volume_preserving_finTwoArrow ℝ))
  have he_apply : ∀ x : Fin 2 → ℝ, e x = ![x 0, 2 * x₀ 1 - x 1] := fun x ↦
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hpre : e ⁻¹' Ω = Ω := Set.ext fun x ↦ by
    change e x ∈ Ω ↔ x ∈ Ω; rw [he_apply]; exact (hsymm x).symm
  have hint_eq : ∫ x in Ω, (x 1 - x₀ 1) = -∫ x in Ω, (x 1 - x₀ 1) := by
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun x : Fin 2 → ℝ ↦ x 1 - x₀ 1) Ω
    rw [hpre] at h1
    calc ∫ x in Ω, (x 1 - x₀ 1) = ∫ x in Ω, ((e x) 1 - x₀ 1) := h1.symm
      _ = ∫ x in Ω, -(x 1 - x₀ 1) := by congr 1; ext x; rw [he_apply]; simp; ring
      _ = -∫ x in Ω, (x 1 - x₀ 1) := integral_neg _
  linarith

private lemma cellMonomialMoment_zero_one_eq_zero_of_horizSymm {Ω : Set (Fin 2 → ℝ)}
    {x₀ : Fin 2 → ℝ} (hsymm : ∀ x : Fin 2 → ℝ, x ∈ Ω ↔ ![x 0, 2 * x₀ 1 - x 1] ∈ Ω) :
    cellMonomialMoment Ω x₀ ![0, 1] = 0 := by
  have hfun : shiftedMonomial x₀ ![0, 1] = fun x : Fin 2 → ℝ ↦ x 1 - x₀ 1 := by
    ext x; simp [shiftedMonomial_def, Fin.prod_univ_two]
  rw [cellMonomialMoment_def, hfun, setIntegral_sub_y_eq_zero_of_horizSymm hsymm, mul_zero]

/-- **Necessity of full column rank under horizontal stencil symmetry.** On `Fin 2 → ℝ` with
`k = 1`, if `Ω₀` and every neighbor cell `Ω j` are symmetric about `y = x₀ 1`, then all `![0, 1]`
moments vanish, the `![0, 1]` column of `A` vanishes, `A.mulVec` is not injective, and the
Moore–Penrose reconstruction `cStar = A.pinv *ᵥ b` fails to reproduce `Q(X) = X 1 - x₀ 1`. -/
theorem kExactMatrix_col_zero_and_not_kExact_of_horizSymm {J I : Type*} [Fintype J] [Fintype I]
    {Ω₀ : Set (Fin 2 → ℝ)} {Ω : J → Set (Fin 2 → ℝ)} {x₀ : Fin 2 → ℝ}
    (hsymm₀ : ∀ x : Fin 2 → ℝ, x ∈ Ω₀ ↔ ![x 0, 2 * x₀ 1 - x 1] ∈ Ω₀)
    (hsymm : ∀ (j : J) (x : Fin 2 → ℝ), x ∈ Ω j ↔ ![x 0, 2 * x₀ 1 - x 1] ∈ Ω j)
    (α : I ≃ nonConstMultiIndices 2 1) (w : J → ℝ) :
    let m₀₁ : I := α.symm ⟨![0, 1], by simp [mem_nonConstMultiIndices, Fin.sum_univ_two]⟩
    let A := kExactMatrix Ω₀ Ω x₀ (fun m ↦ (α m).1) w
    let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - MvPolynomial.C (x₀ 1)
    let φBar₀ := (volume.real Ω₀)⁻¹ * ∫ x in Ω₀, MvPolynomial.eval x Q
    let φBar : J → ℝ := fun j ↦ (volume.real (Ω j))⁻¹ * ∫ x in Ω j, MvPolynomial.eval x Q
    let cStar : I → ℝ := A.pinv *ᵥ kExactRHS w φBar₀ φBar
    cellMonomialMoment Ω₀ x₀ ![0, 1] = 0 ∧ (∀ j : J, cellMonomialMoment (Ω j) x₀ ![0, 1] = 0) ∧
      (∀ j : J, A j m₀₁ = 0) ∧ ¬ Function.Injective A.mulVec ∧ Q.totalDegree ≤ 1 ∧
      kExactRecon Ω₀ x₀ (fun m ↦ (α m).1) φBar₀ cStar ![x₀ 0, x₀ 1 + 1] ≠
        MvPolynomial.eval (![x₀ 0, x₀ 1 + 1]) Q := by
  classical
  intro m₀₁ A Q φBar₀ φBar cStar
  have hm₀ := cellMonomialMoment_zero_one_eq_zero_of_horizSymm hsymm₀
  have hmj : ∀ j : J, cellMonomialMoment (Ω j) x₀ ![0, 1] = 0 :=
    fun j ↦ cellMonomialMoment_zero_one_eq_zero_of_horizSymm (hsymm j)
  have hcol : ∀ j : J, A j m₀₁ = 0 := fun j ↦ by simp [A, m₀₁, kExactMatrix_apply, hm₀, hmj j]
  have hnot_inj : ¬ Function.Injective A.mulVec := fun hinj ↦ by
    have hmul0 : A *ᵥ Pi.single m₀₁ (1 : ℝ) = A *ᵥ 0 := by
      ext j; simp [Matrix.mulVec_single, Matrix.mulVec_zero, hcol j]
    simpa using congrFun (hinj hmul0) m₀₁
  have hQ_eval : (fun x : Fin 2 → ℝ ↦ MvPolynomial.eval x Q) = fun x ↦ x 1 - x₀ 1 := by
    ext x; simp [Q]
  have hφ0 : φBar₀ = 0 := by
    dsimp only [φBar₀]; rw [hQ_eval, setIntegral_sub_y_eq_zero_of_horizSymm hsymm₀, mul_zero]
  have hφj : ∀ j : J, φBar j = 0 := fun j ↦ by
    dsimp only [φBar]; rw [hQ_eval, setIntegral_sub_y_eq_zero_of_horizSymm (hsymm j), mul_zero]
  have hb0 : kExactRHS w φBar₀ φBar = 0 := by ext j; simp [kExactRHS_apply, hφ0, hφj j]
  have hcStar0 : cStar = 0 := by dsimp only [cStar]; rw [hb0, Matrix.mulVec_zero]
  refine ⟨hm₀, hmj, hcol, hnot_inj, totalDegree_X_sub_C_le 1 (x₀ 1), ?_⟩
  rw [hcStar0, hφ0, kExactRecon_zero_right]; simp [Q]

private lemma isBounded_rect2D (a₀ b₀ a₁ b₁ : ℝ) :
    Bornology.IsBounded (MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)) := by
  refine Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℝ) |>.mpr
    ⟨max (max |a₀| |b₀|) (max |a₁| |b₁|), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  have hx0 : a₀ ≤ x 0 ∧ x 0 ≤ b₀ := hx.1; have hx1 : a₁ ≤ x 1 ∧ x 1 ≤ b₁ := hx.2
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs]
  · exact (abs_le.mpr ⟨by linarith [neg_abs_le a₀, le_max_left |a₀| |b₀|],
      by linarith [le_abs_self b₀, le_max_right |a₀| |b₀|]⟩).trans (le_max_left _ _)
  · exact (abs_le.mpr ⟨by linarith [neg_abs_le a₁, le_max_left |a₁| |b₁|],
      by linarith [le_abs_self b₁, le_max_right |a₁| |b₁|]⟩).trans (le_max_right _ _)

private lemma volume_real_rect2D_pos {a₀ b₀ a₁ b₁ : ℝ} (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) :
    0 < volume.real (MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)) := by
  have hm : volume (MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)) =
      volume (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) :=
    (volume_preserving_finTwoArrow ℝ).measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet
  rw [Measure.real, hm, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha₀.le), ENNReal.toReal_ofReal (sub_nonneg.mpr ha₁.le)]
  exact mul_pos (sub_pos.mpr ha₀) (sub_pos.mpr ha₁)

private lemma measurableSet_rect2D (a₀ b₀ a₁ b₁ : ℝ) :
    MeasurableSet (MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)) :=
  MeasurableEquiv.finTwoArrow.measurable (measurableSet_Icc.prod measurableSet_Icc)

/-- **Collinear rank-deficiency sharpness counterexample.** On the collinear planar stencil
`Ω₀ = [-1, 1]²`, `Ω 0 = [-3, -1] × [-1, 1]`, `Ω 1 = [1, 3] × [-1, 1]` with positive inverse
squared-distance weights, `kExactMatrix.mulVec` is not injective and the $k = 1$ pseudoinverse
reconstruction fails to reproduce `Q(X) = X 1`. -/
theorem exists_collinear_stencil_not_injective_and_not_kExact :
    ∃ (Ω₀ : Set (Fin 2 → ℝ)) (Ω : Fin 2 → Set (Fin 2 → ℝ))
      (x₀ : Fin 2 → ℝ) (w : Fin 2 → ℝ) (Q : MvPolynomial (Fin 2) ℝ),
      MeasurableSet Ω₀ ∧ Bornology.IsBounded Ω₀ ∧ 0 < volume.real Ω₀ ∧
      (∀ j, MeasurableSet (Ω j)) ∧ (∀ j, Bornology.IsBounded (Ω j)) ∧
      (∀ j, 0 < volume.real (Ω j)) ∧ (∀ j, 0 < w j) ∧ Q.totalDegree ≤ 1 ∧
      let A := kExactMatrix Ω₀ Ω x₀ (fun m ↦ (finTwoEquivNonConstMultiIndicesOne m).1) w
      let φBar₀ := (volume.real Ω₀)⁻¹ * ∫ x in Ω₀, MvPolynomial.eval x Q
      let φBar : Fin 2 → ℝ := fun j ↦ (volume.real (Ω j))⁻¹ * ∫ x in Ω j, MvPolynomial.eval x Q
      let cStar := A.pinv *ᵥ kExactRHS w φBar₀ φBar
      ¬ Function.Injective A.mulVec ∧ ∃ x : Fin 2 → ℝ,
        kExactRecon Ω₀ x₀ (fun m ↦ (finTwoEquivNonConstMultiIndicesOne m).1) φBar₀ cStar x ≠
          MvPolynomial.eval x Q := by
  let Ω₀ : Set (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1)
  let Ω : Fin 2 → Set (Fin 2 → ℝ) :=
    ![MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc (-3) (-1) ×ˢ Set.Icc (-1) 1),
      MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc 1 3 ×ˢ Set.Icc (-1) 1)]
  let x₀ : Fin 2 → ℝ := ![0, 0]; let xNb : Fin 2 → (Fin 2 → ℝ) := ![![-2, 0], ![2, 0]]
  let w : Fin 2 → ℝ := fun j ↦ invSqDistWeight x₀ (xNb j)
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1 - MvPolynomial.C (x₀ 1)
  have hsymm_box : ∀ a b : ℝ, ∀ x : Fin 2 → ℝ,
      x ∈ MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a b ×ˢ Set.Icc (-1) 1) ↔
        ![x 0, 2 * x₀ 1 - x 1] ∈
          MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a b ×ˢ Set.Icc (-1) 1) := fun a b x ↦ by
    simp only [Set.mem_preimage, MeasurableEquiv.finTwoArrow_apply, Set.mem_prod, Set.mem_Icc, x₀,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> rintro ⟨hx0, hx1l, hx1u⟩ <;> exact ⟨hx0, by linarith, by linarith⟩
  have hsharp := kExactMatrix_col_zero_and_not_kExact_of_horizSymm (Ω₀ := Ω₀) (Ω := Ω) (x₀ := x₀)
    (hsymm_box (-1) 1) (Fin.forall_fin_two.mpr ⟨hsymm_box (-3) (-1), hsymm_box 1 3⟩)
    finTwoEquivNonConstMultiIndicesOne w
  refine ⟨Ω₀, Ω, x₀, w, Q, measurableSet_rect2D _ _ _ _, isBounded_rect2D (-1) 1 (-1) 1,
    volume_real_rect2D_pos (by norm_num) (by norm_num),
    Fin.forall_fin_two.mpr ⟨measurableSet_rect2D _ _ _ _, measurableSet_rect2D _ _ _ _⟩,
    Fin.forall_fin_two.mpr ⟨isBounded_rect2D _ _ _ _, isBounded_rect2D _ _ _ _⟩,
    Fin.forall_fin_two.mpr ⟨volume_real_rect2D_pos (by norm_num) (by norm_num),
      volume_real_rect2D_pos (by norm_num) (by norm_num)⟩,
    Fin.forall_fin_two.mpr
      ⟨invSqDistWeight_pos fun h ↦ by have h0 := congrFun h 0; norm_num [xNb, x₀] at h0,
       invSqDistWeight_pos fun h ↦ by have h0 := congrFun h 0; norm_num [xNb, x₀] at h0⟩,
    hsharp.2.2.2.2.1, hsharp.2.2.2.1, ![x₀ 0, x₀ 1 + 1], hsharp.2.2.2.2.2⟩

/-- **Positive planar non-collinear $1$-exactness witness.** On `Ω₀ = [-1, 1]²`,
`Ω 0 = [1, 3] × [-1, 1]`, and `Ω 1 = [-1, 1] × [1, 3]` with positive inverse squared-distance
weights from `(0, 0)`, `(2, 0)`, `(0, 2)`, `kExactMatrix.mulVec` is injective and the pseudoinverse
least-squares reconstruction reproduces every polynomial of total degree at most `1`. -/
theorem exists_planar_stencil_injective_and_kExact :
    ∃ (Ω₀ : Set (Fin 2 → ℝ)) (Ω : Fin 2 → Set (Fin 2 → ℝ))
      (x₀ : Fin 2 → ℝ) (w : Fin 2 → ℝ),
      MeasurableSet Ω₀ ∧ Bornology.IsBounded Ω₀ ∧ 0 < volume.real Ω₀ ∧
      (∀ j, MeasurableSet (Ω j)) ∧ (∀ j, Bornology.IsBounded (Ω j)) ∧
      (∀ j, 0 < volume.real (Ω j)) ∧ (∀ j, 0 < w j) ∧
      let A := kExactMatrix Ω₀ Ω x₀ (fun m ↦ (finTwoEquivNonConstMultiIndicesOne m).1) w
      Function.Injective A.mulVec ∧
        ∀ Q : MvPolynomial (Fin 2) ℝ, Q.totalDegree ≤ 1 →
          let φBar₀ := (volume.real Ω₀)⁻¹ * ∫ x in Ω₀, MvPolynomial.eval x Q
          let φBar : Fin 2 → ℝ := fun j ↦ (volume.real (Ω j))⁻¹ * ∫ x in Ω j, MvPolynomial.eval x Q
          let b := kExactRHS w φBar₀ φBar
          let cStar := A.pinv *ᵥ b
          A.IsLeastSquaresSol (WithLp.toLp 2 b) (WithLp.toLp 2 cStar) ∧ A *ᵥ cStar = b ∧
            ∀ x : Fin 2 → ℝ,
              kExactRecon Ω₀ x₀ (fun m ↦ (finTwoEquivNonConstMultiIndicesOne m).1) φBar₀ cStar x =
                MvPolynomial.eval x Q := by
  let Ω₀ : Set (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1)
  let Ω : Fin 2 → Set (Fin 2 → ℝ) :=
    ![MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc 1 3 ×ˢ Set.Icc (-1) 1),
      MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc (-1) 1 ×ˢ Set.Icc 1 3)]
  let x₀ : Fin 2 → ℝ := ![0, 0]; let xNb : Fin 2 → (Fin 2 → ℝ) := ![![2, 0], ![0, 2]]
  let w : Fin 2 → ℝ := fun j ↦ invSqDistWeight x₀ (xNb j)
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := isBounded_rect2D (-1) 1 (-1) 1
  have hΩ₀_pos : 0 < volume.real Ω₀ := volume_real_rect2D_pos (by norm_num) (by norm_num)
  have hΩ_bdd : ∀ j, Bornology.IsBounded (Ω j) :=
    Fin.forall_fin_two.mpr ⟨isBounded_rect2D _ _ _ _, isBounded_rect2D _ _ _ _⟩
  have hΩ_pos : ∀ j, 0 < volume.real (Ω j) := Fin.forall_fin_two.mpr
    ⟨volume_real_rect2D_pos (by norm_num) (by norm_num),
     volume_real_rect2D_pos (by norm_num) (by norm_num)⟩
  let A := kExactMatrix Ω₀ Ω x₀ (fun m ↦ (finTwoEquivNonConstMultiIndicesOne m).1) w
  have hw : w 0 = 1 / 4 ∧ w 1 = 1 / 4 := by
    constructor <;> simp [w, invSqDistWeight_def, Fin.sum_univ_two, xNb, x₀] <;> norm_num
  have hA_diff : ∀ (a₀ b₀ a₁ b₁ : ℝ) (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) (α : Fin 2 → ℕ),
      cellMonomialMoment (MeasurableEquiv.finTwoArrow ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)) x₀ α -
        cellMonomialMoment Ω₀ x₀ α =
      ((b₀ : ℝ) ^ (α 0 + 1) - a₀ ^ (α 0 + 1)) / (((α 0 : ℝ) + 1) * (b₀ - a₀)) *
        ((b₁ ^ (α 1 + 1) - a₁ ^ (α 1 + 1)) / (((α 1 : ℝ) + 1) * (b₁ - a₁))) -
      ((1 : ℝ) ^ (α 0 + 1) - (-1) ^ (α 0 + 1)) / (((α 0 : ℝ) + 1) * 2) *
        ((1 ^ (α 1 + 1) - (-1) ^ (α 1 + 1)) / (((α 1 : ℝ) + 1) * 2)) :=
    fun a₀ b₀ a₁ b₁ ha₀ ha₁ α ↦ by
      have hm1 : (-1 : ℝ) < 1 := by norm_num
      rw [cellMonomialMoment_rect2D ha₀ ha₁, cellMonomialMoment_rect2D hm1 hm1]; simp [x₀]; norm_num
  have hA0 : A 0 0 = 1 / 2 ∧ A 0 1 = 0 := by
    constructor <;>
      simp only [A, kExactMatrix_apply, finTwoEquivNonConstMultiIndicesOne_zero,
        finTwoEquivNonConstMultiIndicesOne_one, hw.1, Ω, Matrix.cons_val_zero] <;>
      rw [hA_diff 1 3 (-1) 1 (by norm_num) (by norm_num)] <;> norm_num
  have hA1 : A 1 0 = 0 ∧ A 1 1 = 1 / 2 := by
    constructor <;>
      simp only [A, kExactMatrix_apply, finTwoEquivNonConstMultiIndicesOne_zero,
        finTwoEquivNonConstMultiIndicesOne_one, hw.2, Ω, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      rw [hA_diff (-1) 1 1 3 (by norm_num) (by norm_num)] <;> norm_num
  have hinj : Function.Injective A.mulVec := fun c₁ c₂ hc ↦ by
    have hc0 := congrFun hc 0; have hc1 := congrFun hc 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA0.1, hA0.2, hA1.1, hA1.2] at hc0 hc1
    exact funext (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩)
  refine ⟨Ω₀, Ω, x₀, w, measurableSet_rect2D _ _ _ _, hΩ₀_bdd, hΩ₀_pos,
    Fin.forall_fin_two.mpr ⟨measurableSet_rect2D _ _ _ _, measurableSet_rect2D _ _ _ _⟩,
    hΩ_bdd, hΩ_pos,
    Fin.forall_fin_two.mpr
      ⟨invSqDistWeight_pos fun h ↦ by have h0 := congrFun h 0; norm_num [xNb, x₀] at h0,
       invSqDistWeight_pos fun h ↦ by have h1 := congrFun h 1; norm_num [xNb, x₀] at h1⟩,
    hinj, fun Q hQ ↦ kExactRecon_pinv_eq_eval_of_totalDegree_le hΩ₀_bdd hΩ₀_pos hΩ_bdd hΩ_pos
      x₀ finTwoEquivNonConstMultiIndicesOne w hinj hQ⟩
end RectangularMomentsAndSharpness
end NumericalAnalysis.FiniteVolume
