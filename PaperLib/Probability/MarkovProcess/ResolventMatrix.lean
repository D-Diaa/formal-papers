module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# CTMC Resolvent Matrices and Transition Semigroup Laplace Transforms

Develops the resolvent matrix `s • 1 - Q` of a finite-state continuous-time Markov chain (CTMC)
generator `Q : Matrix S S ℝ` and the unilateral Laplace transform of the transition semigroup
`t ↦ NormedSpace.exp (t • Q)`:

1. **CTMC resolvent matrix and Varah's $\ell^\infty$ bound** (`Matrix.ctmcResolventMat`): row
   dominance margin `s` for `0 ≤ s` under `Matrix.IsMarkovGenerator`, strict row diagonal
   dominance and unit invertibility for `0 < s`, Varah's lower and inverse $\ell^\infty$ bounds
   `s * ‖u‖ ≤ ‖(s • 1 - Q) *ᵥ u‖` and `‖(s • 1 - Q)⁻¹ *ᵥ b‖ ≤ s⁻¹ * ‖b‖`, and unique solvability of
   both right and left componentwise linear equations.
2. **Semigroup Laplace transform and Kolmogorov Laplace equations**
   (`Matrix.ctmcTransitionLaplace`): entrywise integrability on `(0, ∞)` for `0 < s`, the
   resolvent identity `ctmcTransitionLaplace Q s = (ctmcResolventMat Q s)⁻¹`, entrywise
   nonnegativity, row mass `s⁻¹`, `L∞` operator norm `s⁻¹` on nonempty state spaces, and
   componentwise forward and backward Kolmogorov Laplace equations.

## Main declarations

* `Matrix.ctmcResolventMat`, `Matrix.rowDomMargin_ctmcResolventMat`,
  `Matrix.isStrictlyRowDiagDominant_ctmcResolventMat`, `Matrix.isUnit_ctmcResolventMat`,
  `Matrix.mul_norm_le_norm_ctmcResolventMat_mulVec`,
  `Matrix.norm_inv_ctmcResolventMat_mulVec_le`,
  `Matrix.ctmcResolventMat_mulVec_eq_iff_eq_inv_mulVec`,
  `Matrix.vecMul_ctmcResolventMat_eq_iff_eq_vecMul_inv`,
  `Matrix.existsUnique_ctmcResolventMat_componentwise_mulVec`,
  `Matrix.existsUnique_ctmcResolventMat_componentwise_vecMul`.
* `Matrix.ctmcTransitionLaplace`, `Matrix.integrableOn_exp_neg_mul_exp_smul_apply`,
  `Matrix.ctmcTransitionLaplace_mul_ctmcResolventMat`,
  `Matrix.ctmcTransitionLaplace_eq_inv_ctmcResolventMat`,
  `Matrix.ctmcResolventMat_mul_ctmcTransitionLaplace`,
  `Matrix.sum_ctmcTransitionLaplace_row`,
  `Matrix.linfty_opNorm_ctmcTransitionLaplace_eq`,
  `Matrix.ctmcTransitionLaplace_forward_eq`,
  `Matrix.ctmcTransitionLaplace_forward_departure_eq`,
  `Matrix.ctmcTransitionLaplace_backward_eq`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped BigOperators Matrix Topology

namespace Matrix

/-! ### 1. CTMC resolvent matrix, diagonal dominance, and Varah's bound -/

section ResolventMatrix

section Basic
variable {S : Type*} [DecidableEq S]

/-- Resolvent matrix `s • 1 - Q` of a square matrix `Q : Matrix S S ℝ` at parameter `s : ℝ`. -/
def ctmcResolventMat (Q : Matrix S S ℝ) (s : ℝ) : Matrix S S ℝ :=
  s • (1 : Matrix S S ℝ) - Q

/-- Definitional expansion of `Matrix.ctmcResolventMat`. -/
theorem ctmcResolventMat_def (Q : Matrix S S ℝ) (s : ℝ) :
    ctmcResolventMat Q s = s • (1 : Matrix S S ℝ) - Q := rfl

/-- Entrywise evaluation of `Matrix.ctmcResolventMat`. -/
@[simp, grind =] theorem ctmcResolventMat_apply (Q : Matrix S S ℝ) (s : ℝ) (i j : S) :
    ctmcResolventMat Q s i j = s * (1 : Matrix S S ℝ) i j - Q i j := rfl

/-- Diagonal entry of `Matrix.ctmcResolventMat`. -/
theorem ctmcResolventMat_diag (Q : Matrix S S ℝ) (s : ℝ) (i : S) :
    ctmcResolventMat Q s i i = s - Q i i := by simp

/-- Off-diagonal entry of `Matrix.ctmcResolventMat`. -/
theorem ctmcResolventMat_of_ne (Q : Matrix S S ℝ) (s : ℝ) {i j : S} (hij : i ≠ j) :
    ctmcResolventMat Q s i j = -Q i j := by simp [hij]

/-- At `s = 0`, `Matrix.ctmcResolventMat Q 0` reduces to `-Q`. -/
@[simp] theorem ctmcResolventMat_zero (Q : Matrix S S ℝ) :
    ctmcResolventMat Q 0 = -Q := by simp [ctmcResolventMat_def]

end Basic

section LinearEqs
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Right action of `Matrix.ctmcResolventMat Q s` on a vector `u : S → ℝ`. -/
theorem ctmcResolventMat_mulVec (Q : Matrix S S ℝ) (s : ℝ) (u : S → ℝ) :
    ctmcResolventMat Q s *ᵥ u = s • u - Q *ᵥ u := by
  rw [ctmcResolventMat_def, sub_mulVec, smul_mulVec, one_mulVec]

/-- Componentwise evaluation of `Matrix.ctmcResolventMat Q s *ᵥ u`. -/
theorem ctmcResolventMat_mulVec_apply (Q : Matrix S S ℝ) (s : ℝ) (u : S → ℝ) (i : S) :
    (ctmcResolventMat Q s *ᵥ u) i = s * u i - ∑ j, Q i j * u j := by
  rw [ctmcResolventMat_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]

/-- Equivalence between `ctmcResolventMat Q s *ᵥ u = b` and the componentwise equations. -/
theorem ctmcResolventMat_mulVec_eq_iff (Q : Matrix S S ℝ) (s : ℝ) (u b : S → ℝ) :
    ctmcResolventMat Q s *ᵥ u = b ↔ ∀ i, s * u i - ∑ j, Q i j * u j = b i := by
  simp [funext_iff, ctmcResolventMat_mulVec_apply]

/-- Left action of `Matrix.ctmcResolventMat Q s` on a row vector `v : S → ℝ`. -/
theorem vecMul_ctmcResolventMat (Q : Matrix S S ℝ) (s : ℝ) (v : S → ℝ) :
    v ᵥ* ctmcResolventMat Q s = s • v - v ᵥ* Q := by
  rw [ctmcResolventMat_def, vecMul_sub, vecMul_smul, vecMul_one]

/-- Componentwise evaluation of `v ᵥ* Matrix.ctmcResolventMat Q s`. -/
theorem vecMul_ctmcResolventMat_apply (Q : Matrix S S ℝ) (s : ℝ) (v : S → ℝ) (j : S) :
    (v ᵥ* ctmcResolventMat Q s) j = s * v j - ∑ i, v i * Q i j := by
  rw [vecMul_ctmcResolventMat, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct]

/-- Equivalence between `v ᵥ* ctmcResolventMat Q s = b` and the componentwise equations. -/
theorem vecMul_ctmcResolventMat_eq_iff (Q : Matrix S S ℝ) (s : ℝ) (v b : S → ℝ) :
    v ᵥ* ctmcResolventMat Q s = b ↔ ∀ j, s * v j - ∑ i, v i * Q i j = b j := by
  simp [funext_iff, vecMul_ctmcResolventMat_apply]

/-- For a Markov generator `Q`, `(s • 1 - Q) i i = s + departureRate Q i`. -/
theorem ctmcResolventMat_diag_eq_add_departureRate {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (s : ℝ) (i : S) : ctmcResolventMat Q s i i = s + departureRate Q i := by
  rw [ctmcResolventMat_diag, hQ.diag_eq_neg_departureRate i, sub_neg_eq_add]

/-- For any Metzler matrix `Q`, `(ctmcResolventMat Q s).offDiagRowSum i = departureRate Q i`. -/
theorem offDiagRowSum_ctmcResolventMat {Q : Matrix S S ℝ} (hQ : Q.IsMetzler) (s : ℝ) (i : S) :
    (ctmcResolventMat Q s).offDiagRowSum i = departureRate Q i := by
  rw [offDiagRowSum_def, departureRate_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
  rw [ctmcResolventMat_of_ne Q s hij, Real.norm_eq_abs, abs_neg, abs_of_nonneg (hQ.offDiag hij)]

/-- For a Markov generator `Q` and `0 ≤ s`, `(ctmcResolventMat Q s).rowDomMargin i = s`. -/
theorem rowDomMargin_ctmcResolventMat {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 ≤ s) (i : S) : (ctmcResolventMat Q s).rowDomMargin i = s := by
  have hdiag_nn : 0 ≤ s + departureRate Q i := add_nonneg hs (departureRate_nonneg hQ.isMetzler i)
  rw [rowDomMargin_def, ctmcResolventMat_diag_eq_add_departureRate hQ,
    offDiagRowSum_ctmcResolventMat hQ.isMetzler, Real.norm_eq_abs, abs_of_nonneg hdiag_nn]
  ring

/-- For a Markov generator `Q` and `0 ≤ s`, `ctmcResolventMat Q s` is weakly row diagonally
dominant. -/
theorem isRowDiagDominant_ctmcResolventMat {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 ≤ s) : (ctmcResolventMat Q s).IsRowDiagDominant :=
  isRowDiagDominant_iff_rowDomMargin_nonneg.mpr fun i ↦ by
    rw [rowDomMargin_ctmcResolventMat hQ hs i]; exact hs

/-- For a Markov generator `Q` and `0 < s`, `ctmcResolventMat Q s` is strictly row diagonally
dominant. -/
theorem isStrictlyRowDiagDominant_ctmcResolventMat {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) : (ctmcResolventMat Q s).IsStrictlyRowDiagDominant :=
  isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ by
    rw [rowDomMargin_ctmcResolventMat hQ hs.le i]; exact hs

/-- For a Markov generator `Q` and `0 < s`, `det (ctmcResolventMat Q s) ≠ 0`. -/
theorem det_ctmcResolventMat_ne_zero {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) : (ctmcResolventMat Q s).det ≠ 0 :=
  (isStrictlyRowDiagDominant_ctmcResolventMat hQ hs).det_ne_zero

/-- For a Markov generator `Q` and `0 < s`, `ctmcResolventMat Q s` is a unit in `Matrix S S ℝ`. -/
theorem isUnit_ctmcResolventMat {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) : IsUnit (ctmcResolventMat Q s) :=
  (isStrictlyRowDiagDominant_ctmcResolventMat hQ hs).isUnit

/-- For a Markov generator `Q` and `0 < s`, `(ctmcResolventMat Q s).mulVec` is bijective. -/
theorem mulVec_bijective_ctmcResolventMat {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) : Function.Bijective (ctmcResolventMat Q s).mulVec :=
  (isStrictlyRowDiagDominant_ctmcResolventMat hQ hs).mulVec_bijective

/-- For a Markov generator `Q` and `0 < s`, `fun v ↦ v ᵥ* ctmcResolventMat Q s` is bijective. -/
theorem vecMul_bijective_ctmcResolventMat {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) : Function.Bijective (fun v : S → ℝ ↦ v ᵥ* ctmcResolventMat Q s) := by
  have hdet : IsUnit (ctmcResolventMat Q s).det := (det_ctmcResolventMat_ne_zero hQ hs).isUnit
  exact ⟨fun v₁ v₂ h ↦ by
    calc v₁ = (v₁ ᵥ* ctmcResolventMat Q s) ᵥ* (ctmcResolventMat Q s)⁻¹ := by
          rw [vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one]
      _ = (v₂ ᵥ* ctmcResolventMat Q s) ᵥ* (ctmcResolventMat Q s)⁻¹ :=
          congr_arg (· ᵥ* (ctmcResolventMat Q s)⁻¹) h
      _ = v₂ := by rw [vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one],
    fun b ↦ ⟨b ᵥ* (ctmcResolventMat Q s)⁻¹, by
      dsimp only
      rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]⟩⟩

/-- **Varah's `ℓ_∞` lower bound for the CTMC resolvent**: for a Markov generator `Q` and `0 ≤ s`,
`s * ‖u‖ ≤ ‖ctmcResolventMat Q s *ᵥ u‖` for every `u : S → ℝ`. -/
theorem mul_norm_le_norm_ctmcResolventMat_mulVec {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 ≤ s) (u : S → ℝ) : s * ‖u‖ ≤ ‖ctmcResolventMat Q s *ᵥ u‖ :=
  mul_norm_le_norm_mulVec_of_le_rowDomMargin
    (fun i ↦ (rowDomMargin_ctmcResolventMat hQ hs i).ge) u

/-- **Varah's `ℓ_∞` resolvent bound**: for a Markov generator `Q` and `0 < s`,
`‖(ctmcResolventMat Q s)⁻¹ *ᵥ b‖ ≤ s⁻¹ * ‖b‖` for every `b : S → ℝ`. -/
theorem norm_inv_ctmcResolventMat_mulVec_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) (b : S → ℝ) : ‖(ctmcResolventMat Q s)⁻¹ *ᵥ b‖ ≤ s⁻¹ * ‖b‖ :=
  norm_inv_mulVec_le_of_pos_le_rowDomMargin hs
    (fun i ↦ (rowDomMargin_ctmcResolventMat hQ hs.le i).ge) b

/-- Equivalence between `ctmcResolventMat Q s *ᵥ u = b` and `u = (ctmcResolventMat Q s)⁻¹ *ᵥ b`
for a Markov generator `Q` and `0 < s`. -/
theorem ctmcResolventMat_mulVec_eq_iff_eq_inv_mulVec {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) (u b : S → ℝ) :
    ctmcResolventMat Q s *ᵥ u = b ↔ u = (ctmcResolventMat Q s)⁻¹ *ᵥ b := by
  have hdet : IsUnit (ctmcResolventMat Q s).det := (det_ctmcResolventMat_ne_zero hQ hs).isUnit
  exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec],
    fun h ↦ by rw [h, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩

/-- Departure-rate componentwise form of `ctmcResolventMat Q s *ᵥ u = b`. -/
theorem ctmcResolventMat_componentwise_mulVec_eq_iff {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (s : ℝ) (u b : S → ℝ) :
    ctmcResolventMat Q s *ᵥ u = b ↔
      ∀ i, (s + departureRate Q i) * u i - ∑ j ∈ Finset.univ.erase i, Q i j * u j = b i := by
  rw [ctmcResolventMat_mulVec_eq_iff]
  refine forall_congr' fun i ↦ ?_
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ Q i j * u j) (Finset.mem_univ i)
  rw [← hsplit, hQ.diag_eq_neg_departureRate i]
  constructor <;> intro h <;> linarith

/-- Unique solvability of `ctmcResolventMat Q s *ᵥ u = b` for a Markov generator `Q` and `0 < s`. -/
theorem existsUnique_ctmcResolventMat_mulVec_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) (b : S → ℝ) : ∃! u : S → ℝ, ctmcResolventMat Q s *ᵥ u = b :=
  ⟨(ctmcResolventMat Q s)⁻¹ *ᵥ b, (ctmcResolventMat_mulVec_eq_iff_eq_inv_mulVec hQ hs _ b).mpr rfl,
    fun u hu ↦ (ctmcResolventMat_mulVec_eq_iff_eq_inv_mulVec hQ hs u b).mp hu⟩

/-- Equivalence between `v ᵥ* ctmcResolventMat Q s = b` and
`v = b ᵥ* (ctmcResolventMat Q s)⁻¹` for a Markov generator `Q` and `0 < s`. -/
theorem vecMul_ctmcResolventMat_eq_iff_eq_vecMul_inv {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) (v b : S → ℝ) :
    v ᵥ* ctmcResolventMat Q s = b ↔ v = b ᵥ* (ctmcResolventMat Q s)⁻¹ := by
  have hdet : IsUnit (ctmcResolventMat Q s).det := (det_ctmcResolventMat_ne_zero hQ hs).isUnit
  exact ⟨fun h ↦ by rw [← h, vecMul_vecMul, mul_nonsing_inv _ hdet, vecMul_one],
    fun h ↦ by rw [h, vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]⟩

/-- Departure-rate componentwise form of `v ᵥ* ctmcResolventMat Q s = b`. -/
theorem ctmcResolventMat_componentwise_vecMul_eq_iff {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    (s : ℝ) (v b : S → ℝ) :
    v ᵥ* ctmcResolventMat Q s = b ↔
      ∀ j, (s + departureRate Q j) * v j - ∑ i ∈ Finset.univ.erase j, v i * Q i j = b j := by
  rw [vecMul_ctmcResolventMat_eq_iff]
  refine forall_congr' fun j ↦ ?_
  have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ v i * Q i j) (Finset.mem_univ j)
  rw [← hsplit, hQ.diag_eq_neg_departureRate j]
  constructor <;> intro h <;> linarith

/-- Unique solvability of `v ᵥ* ctmcResolventMat Q s = b` for a Markov generator `Q` and `0 < s`. -/
theorem existsUnique_vecMul_ctmcResolventMat_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) (b : S → ℝ) : ∃! v : S → ℝ, v ᵥ* ctmcResolventMat Q s = b :=
  ⟨b ᵥ* (ctmcResolventMat Q s)⁻¹, (vecMul_ctmcResolventMat_eq_iff_eq_vecMul_inv hQ hs _ b).mpr rfl,
    fun v hv ↦ (vecMul_ctmcResolventMat_eq_iff_eq_vecMul_inv hQ hs v b).mp hv⟩

end LinearEqs

section ComponentwiseUniqueness
variable {S : Type*} [Fintype S]

/-- Componentwise unique solvability of `s * u i - ∑ j, Q i j * u j = b i` for `0 < s`. -/
theorem existsUnique_ctmcResolventMat_componentwise_mulVec {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {s : ℝ} (hs : 0 < s) (b : S → ℝ) :
    ∃! u : S → ℝ, ∀ i, s * u i - ∑ j, Q i j * u j = b i := by
  classical
  simpa only [← ctmcResolventMat_mulVec_eq_iff] using
    existsUnique_ctmcResolventMat_mulVec_eq hQ hs b

/-- Componentwise unique solvability of `s * v j - ∑ i, v i * Q i j = b j` for `0 < s`. -/
theorem existsUnique_ctmcResolventMat_componentwise_vecMul {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {s : ℝ} (hs : 0 < s) (b : S → ℝ) :
    ∃! v : S → ℝ, ∀ j, s * v j - ∑ i, v i * Q i j = b j := by
  classical
  simpa only [← vecMul_ctmcResolventMat_eq_iff] using
    existsUnique_vecMul_ctmcResolventMat_eq hQ hs b

end ComponentwiseUniqueness

end ResolventMatrix

/-! ### 2. Laplace transform of the transition semigroup -/

section TransitionLaplace
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Entrywise unilateral real Laplace transform of the transition semigroup
`t ↦ NormedSpace.exp (t • Q)` at Laplace frequency `s : ℝ`. -/
noncomputable def ctmcTransitionLaplace (Q : Matrix S S ℝ) (s : ℝ) : Matrix S S ℝ :=
  fun i j ↦ LaplaceTransform.realLaplaceTransform (fun t ↦ NormedSpace.exp (t • Q) i j) s

/-- Definitional expansion of `Matrix.ctmcTransitionLaplace`. -/
theorem ctmcTransitionLaplace_def (Q : Matrix S S ℝ) (s : ℝ) :
    ctmcTransitionLaplace Q s =
      fun i j ↦ LaplaceTransform.realLaplaceTransform (fun t ↦ NormedSpace.exp (t • Q) i j) s :=
  rfl

/-- Entrywise evaluation of `Matrix.ctmcTransitionLaplace`. -/
@[simp, grind =] theorem ctmcTransitionLaplace_apply (Q : Matrix S S ℝ) (s : ℝ) (i j : S) :
    ctmcTransitionLaplace Q s i j =
      LaplaceTransform.realLaplaceTransform (fun t ↦ NormedSpace.exp (t • Q) i j) s := rfl

/-- Integral representation of `Matrix.ctmcTransitionLaplace Q s i j` over `(0, ∞)`. -/
theorem ctmcTransitionLaplace_apply_eq_integral (Q : Matrix S S ℝ) (s : ℝ) (i j : S) :
    ctmcTransitionLaplace Q s i j =
      ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * NormedSpace.exp (t • Q) i j := rfl

/-- Entrywise forward Kolmogorov ODE in explicit matrix-product sum form. -/
theorem hasDerivAt_exp_smul_apply_sum (Q : Matrix S S ℝ) (t : ℝ) (i j : S) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • Q) i j)
      (∑ k, NormedSpace.exp (t • Q) i k * Q k j) t := by
  simpa [Matrix.mul_apply] using hasDerivAt_exp_smul_const_apply Q t i j

/-- Forward Kolmogorov ODE for the left-evolved vector `t ↦ π ᵥ* NormedSpace.exp (t • Q)`. -/
theorem hasDerivAt_vecMul_exp_smul (Q : Matrix S S ℝ) (π : S → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ π ᵥ* NormedSpace.exp (u • Q))
      ((π ᵥ* NormedSpace.exp (t • Q)) ᵥ* Q) t := by
  rw [hasDerivAt_pi]; intro j
  simp only [Matrix.vecMul, dotProduct]
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset S)) ↦
    (hasDerivAt_exp_smul_apply_sum Q t i j).const_mul (π i)).congr_deriv ?_
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- For a Markov generator `Q` and `0 ≤ t`, `|NormedSpace.exp (t • Q) i j| ≤ 1`. -/
theorem abs_exp_smul_apply_le_one {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {t : ℝ}
    (ht : 0 ≤ t) (i j : S) : |NormedSpace.exp (t • Q) i j| ≤ 1 := by
  have hP := isStochasticMatrix_exp_smul hQ ht
  rw [abs_of_nonneg (hP.nonneg i j)]
  exact (Finset.single_le_sum (fun k _ ↦ hP.nonneg i k) (Finset.mem_univ j)).trans_eq
    (hP.row_sum i)

/-- Entrywise Laplace integrability of the transition semigroup on `(0, ∞)` for `0 < s`. -/
theorem integrableOn_exp_neg_mul_exp_smul_apply {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) (i j : S) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * NormedSpace.exp (t • Q) i j) (Ioi 0) := by
  have hdom := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-s * t) * NormedSpace.exp (t • Q) i j) :=
    (continuous_const.mul continuous_id).rexp.mul
      ((continuous_apply_apply i j).comp (continuous_exp_smul Q))
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    (abs_exp_smul_apply_le_one hQ (mem_Ioi.mp ht).le i j)

private lemma tendsto_exp_neg_mul_exp_smul_apply_atTop {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {s : ℝ} (hs : 0 < s) (i j : S) :
    Tendsto (fun t : ℝ ↦ Real.exp (-s * t) * NormedSpace.exp (t • Q) i j) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hs) tendsto_id))
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (abs_exp_smul_apply_le_one hQ ht i j)

/-- **Resolvent right identity**: for a Markov generator `Q` and `0 < s`,
`ctmcTransitionLaplace Q s * ctmcResolventMat Q s = 1`. -/
theorem ctmcTransitionLaplace_mul_ctmcResolventMat {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) :
    ctmcTransitionLaplace Q s * ctmcResolventMat Q s = 1 := by
  ext i j
  let f : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * NormedSpace.exp (t • Q) i j
  let f' : ℝ → ℝ := fun t ↦
    (-s) * (Real.exp (-s * t) * NormedSpace.exp (t • Q) i j) +
      ∑ k, (Real.exp (-s * t) * NormedSpace.exp (t • Q) i k) * Q k j
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-s * u)) ((-s) * Real.exp (-s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
    refine (hexp.mul (hasDerivAt_exp_smul_apply_sum Q t i j)).congr_deriv ?_
    dsimp only [f']; rw [Finset.mul_sum]
    exact congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ by ring)
  have hf'_int : IntegrableOn f' (Ioi 0) :=
    ((integrableOn_exp_neg_mul_exp_smul_apply hQ hs i j).const_mul (-s)).add
      (integrable_finsetSum Finset.univ fun k _ ↦
        (integrableOn_exp_neg_mul_exp_smul_apply hQ hs i k).mul_const (Q k j))
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int
    (tendsto_exp_neg_mul_exp_smul_apply_atTop hQ hs i j)
  have hf0 : f 0 = (1 : Matrix S S ℝ) i j := by simp [f]
  have hsum_int : ∫ t in Ioi (0 : ℝ), f' t =
      (-s) * ctmcTransitionLaplace Q s i j + ∑ k, ctmcTransitionLaplace Q s i k * Q k j := by
    dsimp only [f']
    rw [integral_add ((integrableOn_exp_neg_mul_exp_smul_apply hQ hs i j).const_mul (-s))
      (integrable_finsetSum Finset.univ fun k _ ↦
        (integrableOn_exp_neg_mul_exp_smul_apply hQ hs i k).mul_const (Q k j)),
      integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
        (integrableOn_exp_neg_mul_exp_smul_apply hQ hs i k).mul_const (Q k j)]
    simp_rw [integral_mul_const, ctmcTransitionLaplace_apply_eq_integral]
  rw [hf0, zero_sub, hsum_int] at hftc
  have hrhs : (ctmcTransitionLaplace Q s * ctmcResolventMat Q s) i j =
      s * ctmcTransitionLaplace Q s i j - ∑ k, ctmcTransitionLaplace Q s i k * Q k j := by
    change (ctmcTransitionLaplace Q s i ᵥ* ctmcResolventMat Q s) j = _
    rw [vecMul_ctmcResolventMat_apply]
  rw [hrhs]; linarith

/-- **Resolvent identity**: for a Markov generator `Q` and `0 < s`,
`ctmcTransitionLaplace Q s = (ctmcResolventMat Q s)⁻¹`. -/
theorem ctmcTransitionLaplace_eq_inv_ctmcResolventMat {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) :
    ctmcTransitionLaplace Q s = (ctmcResolventMat Q s)⁻¹ := by
  have hdet : IsUnit (ctmcResolventMat Q s).det := (det_ctmcResolventMat_ne_zero hQ hs).isUnit
  calc ctmcTransitionLaplace Q s
      = ctmcTransitionLaplace Q s * (ctmcResolventMat Q s * (ctmcResolventMat Q s)⁻¹) := by
        rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (ctmcTransitionLaplace Q s * ctmcResolventMat Q s) * (ctmcResolventMat Q s)⁻¹ := by
        rw [Matrix.mul_assoc]
    _ = (ctmcResolventMat Q s)⁻¹ := by
        rw [ctmcTransitionLaplace_mul_ctmcResolventMat hQ hs, Matrix.one_mul]

/-- **Resolvent left identity**: for a Markov generator `Q` and `0 < s`,
`ctmcResolventMat Q s * ctmcTransitionLaplace Q s = 1`. -/
theorem ctmcResolventMat_mul_ctmcTransitionLaplace {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) :
    ctmcResolventMat Q s * ctmcTransitionLaplace Q s = 1 := by
  rw [ctmcTransitionLaplace_eq_inv_ctmcResolventMat hQ hs]
  exact mul_nonsing_inv _ (det_ctmcResolventMat_ne_zero hQ hs).isUnit

/-- Entrywise nonnegativity of `Matrix.ctmcTransitionLaplace Q s`. -/
theorem ctmcTransitionLaplace_nonneg {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) (s : ℝ) :
    (ctmcTransitionLaplace Q s).IsEntrywiseNonneg := fun i j ↦ by
  rw [ctmcTransitionLaplace_apply_eq_integral]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.exp_pos _).le ((isStochasticMatrix_exp_smul hQ (mem_Ioi.mp ht).le).nonneg i j)

/-- Every row of `Matrix.ctmcTransitionLaplace Q s` sums to `s⁻¹` for `0 < s`. -/
theorem sum_ctmcTransitionLaplace_row {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) (i : S) : ∑ j, ctmcTransitionLaplace Q s i j = s⁻¹ := by
  simp_rw [ctmcTransitionLaplace_apply_eq_integral]
  rw [← integral_finsetSum Finset.univ fun j _ ↦ integrableOn_exp_neg_mul_exp_smul_apply hQ hs i j]
  have hpt : (fun t : ℝ ↦ ∑ j, Real.exp (-s * t) * NormedSpace.exp (t • Q) i j) =
      fun t : ℝ ↦ Real.exp (-s * t) := by
    ext t; rw [← Finset.mul_sum, sum_exp_smul_row_eq_one hQ.row_sum t i, mul_one]
  rw [hpt, integral_exp_mul_Ioi (neg_lt_zero.mpr hs) 0]
  simp [div_eq_mul_inv]

/-- `L∞` operator norm bound `‖ctmcTransitionLaplace Q s‖ ≤ s⁻¹` for `0 < s`. -/
theorem linfty_opNorm_ctmcTransitionLaplace_le {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) :
    (open scoped Matrix.Norms.Operator in ‖ctmcTransitionLaplace Q s‖) ≤ s⁻¹ := by
  open scoped Matrix.Norms.Operator in rw [Matrix.linfty_opNorm_def]
  have hnn : (Finset.univ.sup fun i : S ↦ ∑ j : S, ‖ctmcTransitionLaplace Q s i j‖₊) ≤
      ⟨s⁻¹, inv_nonneg.mpr hs.le⟩ := Finset.sup_le fun i _ ↦ by
    have hrow : ((∑ j : S, ‖ctmcTransitionLaplace Q s i j‖₊ : NNReal) : ℝ) = s⁻¹ := by
      rw [NNReal.coe_sum]
      simp_rw [coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg ((ctmcTransitionLaplace_nonneg hQ s).apply i _)]
      exact sum_ctmcTransitionLaplace_row hQ hs i
    exact NNReal.coe_le_coe.mp hrow.le
  exact_mod_cast hnn

/-- On a nonempty finite state space, `‖ctmcTransitionLaplace Q s‖ = s⁻¹` for `0 < s`. -/
theorem linfty_opNorm_ctmcTransitionLaplace_eq [Nonempty S] {Q : Matrix S S ℝ}
    (hQ : Q.IsMarkovGenerator) {s : ℝ} (hs : 0 < s) :
    (open scoped Matrix.Norms.Operator in ‖ctmcTransitionLaplace Q s‖) = s⁻¹ := by
  open scoped Matrix.Norms.Operator in
  refine le_antisymm (linfty_opNorm_ctmcTransitionLaplace_le hQ hs) ?_
  obtain ⟨i⟩ := ‹Nonempty S›
  rw [Matrix.linfty_opNorm_def]
  have hge : (⟨s⁻¹, inv_nonneg.mpr hs.le⟩ : NNReal) ≤
      Finset.univ.sup fun k : S ↦ ∑ j : S, ‖ctmcTransitionLaplace Q s k j‖₊ := by
    refine le_trans ?_ (Finset.le_sup (f := fun k : S ↦
      ∑ j : S, ‖ctmcTransitionLaplace Q s k j‖₊) (Finset.mem_univ i))
    have hrow : ((∑ j : S, ‖ctmcTransitionLaplace Q s i j‖₊ : NNReal) : ℝ) = s⁻¹ := by
      rw [NNReal.coe_sum]
      simp_rw [coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg ((ctmcTransitionLaplace_nonneg hQ s).apply i _)]
      exact sum_ctmcTransitionLaplace_row hQ hs i
    exact NNReal.coe_le_coe.mp hrow.ge
  exact_mod_cast hge

/-- **Componentwise forward Kolmogorov Laplace equation**: for `0 < s`,
`s * \tilde{P}_{ij}(s) - ∑ k, \tilde{P}_{ik}(s) Q_{kj} = δ_{ij}`. -/
theorem ctmcTransitionLaplace_forward_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) (i j : S) :
    s * ctmcTransitionLaplace Q s i j - ∑ k, ctmcTransitionLaplace Q s i k * Q k j =
      (1 : Matrix S S ℝ) i j := by
  have hmul := congr_fun (congr_fun (ctmcTransitionLaplace_mul_ctmcResolventMat hQ hs) i) j
  change (ctmcTransitionLaplace Q s i ᵥ* ctmcResolventMat Q s) j = (1 : Matrix S S ℝ) i j at hmul
  rwa [vecMul_ctmcResolventMat_apply] at hmul

/-- **Departure-rate forward Kolmogorov Laplace equation**: for `0 < s`,
`(s + departureRate Q j) * \tilde{P}_{ij}(s) = δ_{ij} + ∑_{k ≠ j} \tilde{P}_{ik}(s) Q_{kj}`. -/
theorem ctmcTransitionLaplace_forward_departure_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator)
    {s : ℝ} (hs : 0 < s) (i j : S) :
    (s + departureRate Q j) * ctmcTransitionLaplace Q s i j =
      (1 : Matrix S S ℝ) i j +
        ∑ k ∈ Finset.univ.erase j, ctmcTransitionLaplace Q s i k * Q k j := by
  have hrow : ctmcTransitionLaplace Q s i ᵥ* ctmcResolventMat Q s = (1 : Matrix S S ℝ) i :=
    congr_fun (ctmcTransitionLaplace_mul_ctmcResolventMat hQ hs) i
  have hcomp := (ctmcResolventMat_componentwise_vecMul_eq_iff hQ s
    (ctmcTransitionLaplace Q s i) ((1 : Matrix S S ℝ) i)).mp hrow j
  linarith

/-- Uniqueness of each row of `Matrix.ctmcTransitionLaplace Q s` via the forward Kolmogorov
Laplace equations. -/
theorem ctmcTransitionLaplace_row_eq_iff {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) (i : S) (v : S → ℝ) :
    (∀ j, s * v j - ∑ k, v k * Q k j = (1 : Matrix S S ℝ) i j) ↔
      v = ctmcTransitionLaplace Q s i := by
  rw [← vecMul_ctmcResolventMat_eq_iff, vecMul_ctmcResolventMat_eq_iff_eq_vecMul_inv hQ hs,
    ← ctmcTransitionLaplace_eq_inv_ctmcResolventMat hQ hs]
  have hrow : (1 : Matrix S S ℝ) i ᵥ* ctmcTransitionLaplace Q s = ctmcTransitionLaplace Q s i := by
    ext j; simp [Matrix.vecMul, dotProduct, Matrix.one_apply]
  rw [hrow]

/-- Left-weighted transition Laplace equation `v ᵥ* (s • 1 - Q) = π ↔ v = π ᵥ* \tilde{P}(s)`. -/
theorem vecMul_ctmcTransitionLaplace_eq_iff {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) (π v : S → ℝ) :
    v ᵥ* ctmcResolventMat Q s = π ↔ v = π ᵥ* ctmcTransitionLaplace Q s := by
  rw [vecMul_ctmcResolventMat_eq_iff_eq_vecMul_inv hQ hs,
    ← ctmcTransitionLaplace_eq_inv_ctmcResolventMat hQ hs]

/-- **Componentwise backward Kolmogorov Laplace equation**: for `0 < s`,
`s * \tilde{P}_{ij}(s) - ∑ k, Q_{ik} \tilde{P}_{kj}(s) = δ_{ij}`. -/
theorem ctmcTransitionLaplace_backward_eq {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {s : ℝ}
    (hs : 0 < s) (i j : S) :
    s * ctmcTransitionLaplace Q s i j - ∑ k, Q i k * ctmcTransitionLaplace Q s k j =
      (1 : Matrix S S ℝ) i j := by
  have hmul := congr_fun (congr_fun (ctmcResolventMat_mul_ctmcTransitionLaplace hQ hs) i) j
  change (ctmcResolventMat Q s *ᵥ (fun k ↦ ctmcTransitionLaplace Q s k j)) i =
    (1 : Matrix S S ℝ) i j at hmul
  rwa [ctmcResolventMat_mulVec_apply] at hmul

end TransitionLaplace

end Matrix
