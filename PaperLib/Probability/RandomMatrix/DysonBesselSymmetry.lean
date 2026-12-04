module

public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix

/-!
# Symmetry and Calogero–Sutherland Duality for Dyson Matrix Bessel Moments

Foundational polynomial, permutation-symmetry, and Calogero–Sutherland differential-operator
symmetry results for the $k$-th power-trace matrix Bessel moments over the compact Dyson unitary
groups `ProbabilityTheory.DysonUnitaryGroup`, in Lean with standard Lean axioms:

* `ProbabilityTheory.dysonBesselMoment`: the $k$-th moment of
  $\mathrm{tr}(D_{\tilde{\beta}}(z) U D_{\tilde{\beta}}(q) U^*)$ under the normalized Haar
  measure on $U^{(\tilde{\beta})}(d)$.
* `ProbabilityTheory.dysonBesselMomentPoly`: explicit homogeneous symmetric multivariate
  polynomial representing `dysonBesselMoment` (`isHomogeneous_dysonBesselMomentPoly`,
  `dysonBesselMoment_eq_eval`, `isSymmetric_dysonBesselMomentPoly`).
* `ProbabilityTheory.dysonBesselMoment_comm`: symmetry between the spectral arguments $z$ and $q$.
* `ProbabilityTheory.matrixBesselMomentKernel`, `ProbabilityTheory.dysonBesselKernelFun`, and
  `ProbabilityTheory.matrixLaplacianOp`: matrix-argument Bessel moment kernel, Fréchet
  differentiability, unitary conjugation invariance, and symmetry of the matrix Laplacian
  (`matrixLaplacianOp_kernel_symm`, `matrixLaplacianOp_diagonal`).
-/

public section

noncomputable section

open Filter MeasureTheory Measure Set Topology
open scoped BigOperators ENNReal Matrix

namespace ProbabilityTheory

/-! ### Section 1: Dyson Bessel Moments, Polynomial Representation, and Permutations -/

/-- The $k$-th Dyson matrix Bessel moment
$\int_{U^{(\tilde{\beta})}(d)} (\mathrm{tr}(D_{\tilde{\beta}}(z) U D_{\tilde{\beta}}(q) U^*))^k
\, d\mu(U)$ for Dyson index $\beta \in \{1, 2, 4\}$ ($\tilde{\beta} = 4/\beta$). -/
def dysonBesselMoment (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ) : ℂ :=
  ∫ U : DysonUnitaryGroup β.dual d,
    (Matrix.trace
      (dysonDiagBlock β.dual z *
        (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
        dysonDiagBlock β.dual q *
        star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ))) ^ k
    ∂(dysonUnitaryHaarMeasure β.dual d)

theorem dysonBesselMoment_def (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ) :
    dysonBesselMoment β d k z q =
      ∫ U : DysonUnitaryGroup β.dual d,
        (Matrix.trace
          (dysonDiagBlock β.dual z *
            (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
            dysonDiagBlock β.dual q *
            star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ))) ^ k
        ∂(dysonUnitaryHaarMeasure β.dual d) := by rfl

@[simp] theorem dysonBesselMoment_zero_degree (β : DysonIndex) (d : ℕ) (z q : Fin d → ℂ) :
    dysonBesselMoment β d 0 z q = 1 := by
  simp [dysonBesselMoment_def]

/-- Homogeneity of degree $k$ in the left spectral argument:
`dysonBesselMoment β d k (c • z) q = c ^ k * dysonBesselMoment β d k z q`. -/
theorem dysonBesselMoment_smul_left (β : DysonIndex) (d k : ℕ) (c : ℂ) (z q : Fin d → ℂ) :
    dysonBesselMoment β d k (c • z) q = c ^ k * dysonBesselMoment β d k z q := by
  rw [dysonBesselMoment_def, dysonBesselMoment_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  dsimp only
  rw [dysonDiagBlock_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, mul_pow]

/-- Symmetry `dysonBesselMoment β d k z q = dysonBesselMoment β d k q z` under exchanging $z$
and $q$. -/
theorem dysonBesselMoment_comm (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ) :
    dysonBesselMoment β d k z q = dysonBesselMoment β d k q z := by
  rw [dysonBesselMoment_def, dysonBesselMoment_def]
  have htr : ∀ U : DysonUnitaryGroup β.dual d,
      Matrix.trace (dysonDiagBlock β.dual z *
        (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
        dysonDiagBlock β.dual q *
        star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)) =
      Matrix.trace (dysonDiagBlock β.dual q *
        ((U⁻¹ : DysonUnitaryGroup β.dual d) :
          Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
        dysonDiagBlock β.dual z *
        star ((U⁻¹ : DysonUnitaryGroup β.dual d) :
          Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)) := by
    intro U
    let U' : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ := U
    let Z := dysonDiagBlock β.dual z
    let Q := dysonDiagBlock β.dual q
    rw [DysonUnitaryGroup.coe_inv, star_star]
    change Matrix.trace (Z * U' * Q * star U') = Matrix.trace (Q * star U' * Z * U')
    rw [Matrix.mul_assoc (Z * U') Q (star U'), Matrix.trace_mul_comm (Z * U') (Q * star U')]
    simp only [Matrix.mul_assoc]
  simp_rw [htr]
  exact integral_inv_eq_self
    (fun U : DysonUnitaryGroup β.dual d ↦
      (Matrix.trace
        (dysonDiagBlock β.dual q *
          (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
          dysonDiagBlock β.dual z *
          star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ))) ^ k)
    (dysonUnitaryHaarMeasure β.dual d)

private def momentLinCoeff (β : DysonIndex) {d : ℕ} (U : DysonUnitaryGroup β.dual d)
    (q : Fin d → ℂ) (a : Fin d) : ℂ :=
  Matrix.trace
    (dysonDiagBlock β.dual (Pi.single a 1) *
      (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
      dysonDiagBlock β.dual q *
      star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ))

private lemma continuous_momentLinCoeff (β : DysonIndex) {d : ℕ} (q : Fin d → ℂ) (a : Fin d) :
    Continuous (fun U : DysonUnitaryGroup β.dual d ↦ momentLinCoeff β U q a) := by
  unfold momentLinCoeff
  refine Continuous.matrix_trace ?_
  exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).mul
    continuous_subtype_val.star

private lemma trace_dysonDiagBlock_eq_sum (β : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup β.dual d) (z q : Fin d → ℂ) :
    Matrix.trace
      (dysonDiagBlock β.dual z *
        (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
        dysonDiagBlock β.dual q *
        star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)) =
      ∑ a : Fin d, z a * momentLinCoeff β U q a := by
  have hz : z = ∑ a : Fin d, z a • Pi.single (M := fun _ : Fin d ↦ ℂ) a 1 := by
    ext b; simp [Pi.single_apply]
  have hD : dysonDiagBlock β.dual z =
      ∑ a : Fin d, z a • dysonDiagBlock β.dual (Pi.single a 1) := by
    conv_lhs => rw [hz]
    clear hz
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, dysonDiagBlock_add, dysonDiagBlock_smul, ih,
        Finset.sum_insert ha]
  rw [hD]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    momentLinCoeff]

/-- Explicit homogeneous multivariate polynomial in `MvPolynomial (Fin d) ℂ` representing
`dysonBesselMoment β d k · q`. -/
def dysonBesselMomentPoly (β : DysonIndex) (d k : ℕ) (q : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ :=
  ∑ f : Fin k → Fin d,
    MvPolynomial.C
      (∫ U : DysonUnitaryGroup β.dual d,
        (∏ j : Fin k, Matrix.trace
          (dysonDiagBlock β.dual (Pi.single (f j) 1) *
            (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
            dysonDiagBlock β.dual q *
            star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)))
        ∂(dysonUnitaryHaarMeasure β.dual d)) *
      ∏ j : Fin k, MvPolynomial.X (f j)

theorem dysonBesselMomentPoly_def (β : DysonIndex) (d k : ℕ) (q : Fin d → ℂ) :
    dysonBesselMomentPoly β d k q =
      ∑ f : Fin k → Fin d,
        MvPolynomial.C
          (∫ U : DysonUnitaryGroup β.dual d,
            (∏ j : Fin k, Matrix.trace
              (dysonDiagBlock β.dual (Pi.single (f j) 1) *
                (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
                dysonDiagBlock β.dual q *
                star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)))
            ∂(dysonUnitaryHaarMeasure β.dual d)) *
          ∏ j : Fin k, MvPolynomial.X (f j) := by rfl

/-- `dysonBesselMomentPoly β d k q` is homogeneous of degree `k`. -/
theorem isHomogeneous_dysonBesselMomentPoly (β : DysonIndex) (d k : ℕ) (q : Fin d → ℂ) :
    (dysonBesselMomentPoly β d k q).IsHomogeneous k := by
  rw [dysonBesselMomentPoly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun f _ ↦ ?_
  refine MvPolynomial.IsHomogeneous.C_mul ?_ _
  have hprod : (∏ j : Fin k, (MvPolynomial.X (R := ℂ) (f j))).IsHomogeneous (∑ _j : Fin k, 1) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun j _ ↦
      MvPolynomial.isHomogeneous_X (R := ℂ) (f j)
  simpa using hprod

/-- Evaluation of `dysonBesselMomentPoly β d k q` at `z` equals `dysonBesselMoment β d k z q`. -/
theorem dysonBesselMoment_eq_eval (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ) :
    dysonBesselMoment β d k z q = MvPolynomial.eval z (dysonBesselMomentPoly β d k q) := by
  rw [dysonBesselMomentPoly_def, MvPolynomial.eval_sum]
  have heval : ∀ f : Fin k → Fin d,
      MvPolynomial.eval z
        (MvPolynomial.C
          (∫ U : DysonUnitaryGroup β.dual d,
            (∏ j : Fin k, momentLinCoeff β U q (f j)) ∂(dysonUnitaryHaarMeasure β.dual d)) *
          ∏ j : Fin k, MvPolynomial.X (f j)) =
      ∫ U : DysonUnitaryGroup β.dual d,
        (∏ j : Fin k, (z (f j) * momentLinCoeff β U q (f j)))
        ∂(dysonUnitaryHaarMeasure β.dual d) := by
    intro f
    rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
    simp_rw [MvPolynomial.eval_X, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
    dsimp only
    rw [mul_comm, Finset.prod_mul_distrib]
  simp_rw [show ∀ f : Fin k → Fin d,
      (∫ U : DysonUnitaryGroup β.dual d,
        (∏ j : Fin k, Matrix.trace
          (dysonDiagBlock β.dual (Pi.single (f j) 1) *
            (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
            dysonDiagBlock β.dual q *
            star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)))
        ∂(dysonUnitaryHaarMeasure β.dual d)) =
      ∫ U : DysonUnitaryGroup β.dual d,
        (∏ j : Fin k, momentLinCoeff β U q (f j))
        ∂(dysonUnitaryHaarMeasure β.dual d) from fun _ ↦ rfl]
  simp_rw [heval]
  have hint : ∀ f ∈ (Finset.univ : Finset (Fin k → Fin d)),
      Integrable (fun U : DysonUnitaryGroup β.dual d ↦
        ∏ j : Fin k, z (f j) * momentLinCoeff β U q (f j))
        (dysonUnitaryHaarMeasure β.dual d) := by
    intro f _
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_finsetProd Finset.univ fun j _ ↦
      continuous_const.mul (continuous_momentLinCoeff β q (f j))
  rw [← integral_finsetSum _ hint, dysonBesselMoment_def]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  dsimp only
  rw [trace_dysonDiagBlock_eq_sum, Finset.sum_pow']
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl

private def dysonPermFun (βtilde : DysonIndex) (d : ℕ) (σ : Equiv.Perm (Fin d))
    (i : Fin (βtilde.gamma2 * d)) : Fin (βtilde.gamma2 * d) :=
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦
    Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
  let q := i.1 / d
  let r : Fin d := ⟨i.1 % d, Nat.mod_lt i.1 hd⟩
  ⟨q * d + (σ r).1, by
    have hq : q + 1 ≤ βtilde.gamma2 := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using i.isLt)
    calc q * d + (σ r).1 < q * d + d := Nat.add_lt_add_left (σ r).isLt _
      _ = (q + 1) * d := by ring
      _ ≤ βtilde.gamma2 * d := Nat.mul_le_mul_right d hq⟩

private lemma dysonPermFun_comp (βtilde : DysonIndex) (d : ℕ) (σ τ : Equiv.Perm (Fin d))
    (i : Fin (βtilde.gamma2 * d)) :
    dysonPermFun βtilde d σ (dysonPermFun βtilde d τ i) = dysonPermFun βtilde d (σ * τ) i := by
  ext
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦
    Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
  dsimp only [dysonPermFun]
  have hdiv : ((i.1 / d) * d + (τ ⟨i.1 % d, Nat.mod_lt i.1 hd⟩).1) / d = i.1 / d := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd,
      Nat.div_eq_of_lt (τ _).isLt, zero_add]
  have hmod : ((i.1 / d) * d + (τ ⟨i.1 % d, Nat.mod_lt i.1 hd⟩).1) % d =
      (τ ⟨i.1 % d, Nat.mod_lt i.1 hd⟩).1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (τ _).isLt]
  have hfin : (⟨((i.1 / d) * d + (τ ⟨i.1 % d, Nat.mod_lt i.1 hd⟩).1) % d,
      Nat.mod_lt _ hd⟩ : Fin d) = τ ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ := Fin.ext hmod
  rw [hdiv, hfin]
  rfl

private lemma dysonPermFun_one (βtilde : DysonIndex) (d : ℕ) (i : Fin (βtilde.gamma2 * d)) :
    dysonPermFun βtilde d 1 i = i := by
  ext
  have hd : 0 < d := Nat.pos_of_ne_zero fun h ↦
    Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
  dsimp only [dysonPermFun]
  simp only [Equiv.Perm.one_apply]
  rw [mul_comm (i.1 / d) d, Nat.div_add_mod]

private def dysonPerm (βtilde : DysonIndex) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin (βtilde.gamma2 * d)) where
  toFun := dysonPermFun βtilde d σ
  invFun := dysonPermFun βtilde d σ⁻¹
  left_inv i := by rw [dysonPermFun_comp, inv_mul_cancel, dysonPermFun_one]
  right_inv i := by rw [dysonPermFun_comp, mul_inv_cancel, dysonPermFun_one]

private lemma dysonPerm_mod (βtilde : DysonIndex) {d : ℕ} (σ : Equiv.Perm (Fin d))
    (i : Fin (βtilde.gamma2 * d)) (hd : 0 < d) :
    ⟨(dysonPerm βtilde d σ i).1 % d, Nat.mod_lt _ hd⟩ = σ ⟨i.1 % d, Nat.mod_lt i.1 hd⟩ := by
  ext
  change (dysonPermFun βtilde d σ i).1 % d = (σ ⟨i.1 % d, Nat.mod_lt i.1 hd⟩).1
  dsimp only [dysonPermFun]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (σ _).isLt]

private def dysonSympSplitEquiv' (d : ℕ) :
    Fin d ⊕ Fin d ≃ Fin (DysonIndex.symplectic.gamma2 * d) :=
  (dysonSplitEquiv d).trans (finCongr (by rw [DysonIndex.gamma2_symplectic]))

private lemma dysonPerm_sympSplit (d : ℕ) (σ : Equiv.Perm (Fin d)) (x : Fin d ⊕ Fin d) :
    dysonPerm DysonIndex.symplectic d σ (dysonSympSplitEquiv' d x) =
      dysonSympSplitEquiv' d (Equiv.sumCongr σ σ x) := by
  ext
  rcases x with a | a
  · have hval : (dysonSplitEquiv d (Sum.inl a)).1 = a.1 := dysonSplitEquiv_inl_val d a
    have hval2 : (dysonSplitEquiv d (Sum.inl (σ a))).1 = (σ a).1 :=
      dysonSplitEquiv_inl_val d (σ a)
    simp only [dysonPerm, dysonSympSplitEquiv', Equiv.trans_apply, finCongr_apply,
      Equiv.coe_fn_mk, dysonPermFun, Fin.val_cast, Equiv.sumCongr_apply, Sum.map_inl,
      hval, hval2, Nat.div_eq_of_lt a.isLt, zero_mul, zero_add, Nat.mod_eq_of_lt a.isLt, Fin.eta]
  · let hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) a.isLt
    have hval : (dysonSplitEquiv d (Sum.inr a)).1 = d + a.1 := dysonSplitEquiv_inr_val d a
    have hval2 : (dysonSplitEquiv d (Sum.inr (σ a))).1 = d + (σ a).1 :=
      dysonSplitEquiv_inr_val d (σ a)
    have hdiv : (d + a.1) / d = 1 := by
      rw [show d + a.1 = a.1 + 1 * d by ring, Nat.add_mul_div_right _ _ hd,
        Nat.div_eq_of_lt a.isLt, zero_add]
    have hmod : (d + a.1) % d = a.1 := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
    simp only [dysonPerm, dysonSympSplitEquiv', Equiv.trans_apply, finCongr_apply,
      Equiv.coe_fn_mk, dysonPermFun, Fin.val_cast, Equiv.sumCongr_apply, Sum.map_inr,
      hval, hval2, hdiv, one_mul, hmod, Fin.eta]

private lemma reindex_dysonSympSplitEquiv'_J (d : ℕ) :
    Matrix.reindex (dysonSympSplitEquiv' d) (dysonSympSplitEquiv' d) (Matrix.J (Fin d) ℂ) =
      dysonSymplecticForm DysonIndex.symplectic d := by
  rw [dysonSymplecticForm_symplectic, dysonSymplecticJ_def]
  ext a b
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, dysonSympSplitEquiv',
    Equiv.symm_trans_apply]
  congr 2

private lemma permMatrix_sumCongr_conj_J (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm.permMatrix ℂ (Equiv.sumCongr σ σ : Equiv.Perm (Fin d ⊕ Fin d)) *
        Matrix.J (Fin d) ℂ *
        (Equiv.Perm.permMatrix ℂ (Equiv.sumCongr σ σ : Equiv.Perm (Fin d ⊕ Fin d)))ᵀ =
      Matrix.J (Fin d) ℂ := by
  let σ₂ : Equiv.Perm (Fin d ⊕ Fin d) := Equiv.sumCongr σ σ
  have hT : (σ₂.permMatrix ℂ)ᵀ = (σ₂⁻¹).permMatrix ℂ := Matrix.transpose_permMatrix σ₂
  change σ₂.permMatrix ℂ * Matrix.J (Fin d) ℂ * (σ₂.permMatrix ℂ)ᵀ = Matrix.J (Fin d) ℂ
  rw [hT]
  ext x y
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  have h1 : ∀ z : Fin d ⊕ Fin d,
      (∑ k : Fin d ⊕ Fin d,
        (if σ₂ x = k then (1 : ℂ) else 0) * Matrix.J (Fin d) ℂ k z) =
      Matrix.J (Fin d) ℂ (σ₂ x) z := fun z ↦ by
    rw [Finset.sum_eq_single (σ₂ x)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [h1]
  rw [Finset.sum_eq_single (σ₂ y)]
  · have hinv : σ₂⁻¹ (σ₂ y) = y := σ₂.symm_apply_apply y
    simp only [hinv, ↓reduceIte, mul_one]
    rcases x with a | a <;> rcases y with b | b <;>
      simp [σ₂, Matrix.J, Matrix.one_apply, σ.injective.eq_iff]
  · intro z _ hz
    have hinv : σ₂⁻¹ z ≠ y := fun heq ↦ hz (by
      calc z = σ₂ (σ₂.symm z) := (σ₂.apply_symm_apply z).symm
        _ = σ₂ y := congrArg σ₂ heq)
    simp [Equiv.Perm.inv_def] at hinv
    simp [hinv]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private def dysonPermMatrix (βtilde : DysonIndex) (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    DysonUnitaryGroup βtilde d :=
  ⟨(dysonPerm βtilde d σ).permMatrix ℂ, by
    rw [DysonUnitaryGroup.mem_carrier_iff, dysonUnitaryCarrier_def]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one]
    · split_ifs with h1 h4
      · ext i j
        simp only [Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
        split_ifs <;> simp
      · have hβ : βtilde = DysonIndex.symplectic := Subtype.ext h4
        subst hβ
        let σ₂ : Equiv.Perm (Fin d ⊕ Fin d) := Equiv.sumCongr σ σ
        have hP : (dysonPerm DysonIndex.symplectic d σ).permMatrix ℂ =
            Matrix.reindex (dysonSympSplitEquiv' d) (dysonSympSplitEquiv' d)
              (σ₂.permMatrix ℂ) := by
          ext i j
          simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
            Option.mem_def, Option.some.injEq, Matrix.reindex_apply, Matrix.submatrix_apply]
          have heq : dysonPerm DysonIndex.symplectic d σ i = j ↔
              σ₂ ((dysonSympSplitEquiv' d).symm i) = (dysonSympSplitEquiv' d).symm j := by
            have hsp := dysonPerm_sympSplit d σ ((dysonSympSplitEquiv' d).symm i)
            rw [Equiv.apply_symm_apply] at hsp
            change dysonPerm DysonIndex.symplectic d σ i = j ↔
              Equiv.sumCongr σ σ ((dysonSympSplitEquiv' d).symm i) =
                (dysonSympSplitEquiv' d).symm j
            rw [hsp]
            exact (dysonSympSplitEquiv' d).eq_symm_apply.symm
          simp only [heq]
        rw [hP, ← reindex_dysonSympSplitEquiv'_J d, Matrix.transpose_reindex,
          ← Matrix.coe_reindexAlgEquiv ℂ ℂ (dysonSympSplitEquiv' d),
          ← map_mul, ← map_mul, Matrix.coe_reindexAlgEquiv, permMatrix_sumCongr_conj_J]⟩

private lemma permMatrix_mul_diagonal_mul_conj {n : ℕ} (π : Equiv.Perm (Fin n))
    (w : Fin n → ℂ) :
    π.permMatrix ℂ * Matrix.diagonal w * star (π.permMatrix ℂ) =
      Matrix.diagonal (fun i ↦ w (π i)) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  ext i j
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Matrix.diagonal_apply]
  have h1 : ∀ l : Fin n,
      (∑ k : Fin n, (if π i = k then (1 : ℂ) else 0) * (if k = l then w k else 0)) =
      if π i = l then w (π i) else 0 := fun l ↦ by
    rw [Finset.sum_eq_single (π i)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [h1]
  rw [Finset.sum_eq_single (π i)]
  · have hinv : π⁻¹ (π i) = i := π.symm_apply_apply i
    simp only [↓reduceIte, hinv]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro l _ hl; simp [Ne.symm hl]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

private lemma dysonPermMatrix_conj_dysonDiagBlock (βtilde : DysonIndex) (d : ℕ)
    (σ : Equiv.Perm (Fin d)) (z : Fin d → ℂ) :
    (dysonPermMatrix βtilde d σ :
        Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
      dysonDiagBlock βtilde z *
      star (dysonPermMatrix βtilde d σ :
        Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) =
      dysonDiagBlock βtilde (z ∘ σ) := by
  change (dysonPerm βtilde d σ).permMatrix ℂ * dysonDiagBlock βtilde z *
      star ((dysonPerm βtilde d σ).permMatrix ℂ) =
    dysonDiagBlock βtilde (z ∘ σ)
  rw [dysonDiagBlock_def, dysonDiagBlock_def, permMatrix_mul_diagonal_mul_conj]
  ext i j
  simp only [Matrix.diagonal_apply, Function.comp_apply]
  split_ifs with hij
  · subst hij
    let hd : 0 < d := Nat.pos_of_ne_zero fun h ↦
      Nat.not_lt_zero i.1 (by simpa [h] using i.isLt)
    rw [dysonPerm_mod βtilde σ i hd]
  · rfl

/-- Permutation invariance of `dysonBesselMoment` under permuting the left spectral entries. -/
theorem dysonBesselMoment_comp_perm (β : DysonIndex) (d k : ℕ) (σ : Equiv.Perm (Fin d))
    (z q : Fin d → ℂ) :
    dysonBesselMoment β d k (z ∘ σ) q = dysonBesselMoment β d k z q := by
  rw [dysonBesselMoment_def, dysonBesselMoment_def]
  let P := dysonPermMatrix β.dual d σ
  have htr : ∀ U : DysonUnitaryGroup β.dual d,
      Matrix.trace (dysonDiagBlock β.dual (z ∘ σ) *
        (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
        dysonDiagBlock β.dual q *
        star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)) =
      Matrix.trace (dysonDiagBlock β.dual z *
        ((P⁻¹ * U : DysonUnitaryGroup β.dual d) :
          Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
        dysonDiagBlock β.dual q *
        star ((P⁻¹ * U : DysonUnitaryGroup β.dual d) :
          Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)) := by
    intro U
    rw [← dysonPermMatrix_conj_dysonDiagBlock β.dual d σ z, DysonUnitaryGroup.coe_mul,
      DysonUnitaryGroup.coe_inv, star_mul, star_star]
    let Pm : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ := P
    let Um : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ := U
    let Z := dysonDiagBlock β.dual z
    let Q := dysonDiagBlock β.dual q
    change Matrix.trace ((Pm * Z * star Pm) * Um * Q * star Um) =
      Matrix.trace (Z * (star Pm * Um) * Q * (star Um * Pm))
    rw [show (Pm * Z * star Pm) * Um * Q * star Um =
        Pm * (Z * (star Pm * Um) * Q * star Um) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show Z * (star Pm * Um) * Q * star Um * Pm =
        Z * (star Pm * Um) * Q * (star Um * Pm) by simp only [Matrix.mul_assoc]]
  simp_rw [htr]
  exact integral_mul_left_eq_self
    (fun U : DysonUnitaryGroup β.dual d ↦
      (Matrix.trace
        (dysonDiagBlock β.dual z *
          (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
          dysonDiagBlock β.dual q *
          star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ))) ^ k)
    P⁻¹

/-- `dysonBesselMomentPoly β d k q` is a symmetric multivariate polynomial. -/
theorem isSymmetric_dysonBesselMomentPoly (β : DysonIndex) (d k : ℕ) (q : Fin d → ℂ) :
    (dysonBesselMomentPoly β d k q).IsSymmetric := by
  intro σ
  refine MvPolynomial.funext fun z ↦ ?_
  rw [MvPolynomial.eval_rename, ← dysonBesselMoment_eq_eval, ← dysonBesselMoment_eq_eval,
    dysonBesselMoment_comp_perm]

/-! ### Section 2: Matrix Moment Kernel, Parametric Derivatives, and Matrix Laplacian -/

private abbrev MatSpace (m : ℕ) : Type := Fin m → Fin m → ℂ

private def toMat {m : ℕ} (X : MatSpace m) : Matrix (Fin m) (Fin m) ℂ := Matrix.of X

private def ofMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : MatSpace m := fun i j ↦ M i j

@[simp] private lemma toMat_ofMat {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) :
    toMat (ofMat M) = M := by
  ext i j; rfl

@[simp] private lemma ofMat_toMat {m : ℕ} (X : MatSpace m) :
    ofMat (toMat X) = X := by
  ext i j; rfl

private lemma ofMat_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    ofMat (A + B) = ofMat A + ofMat B := rfl

private lemma ofMat_smul {m : ℕ} (c : ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    ofMat (c • A) = c • ofMat A := rfl

private def matSingle {m : ℕ} (i j : Fin m) : MatSpace m := ofMat (Matrix.single i j 1)

private def matrixEntryCLM {m : ℕ} (i j : Fin m) : MatSpace m →L[ℂ] ℂ where
  toLinearMap :=
    { toFun := fun H ↦ H i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := (continuous_apply j).comp (continuous_apply i)

private def traceRightCLM {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) : MatSpace m →L[ℂ] ℂ :=
  ∑ i : Fin m, ∑ j : Fin m, B j i • matrixEntryCLM i j

private lemma traceRightCLM_apply {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) (H : MatSpace m) :
    traceRightCLM B H = Matrix.trace (toMat H * B) := by
  simp only [traceRightCLM, sum_apply, smul_apply, matrixEntryCLM,
    ContinuousLinearMap.coe_mk', LinearMap.coe_mk, smul_eq_mul,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, toMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma norm_matSpace_entry_le {m : ℕ} (M : MatSpace m) (i j : Fin m) :
    ‖M i j‖ ≤ ‖M‖ :=
  (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)

private lemma norm_trace_toMat_mul_le {m : ℕ} (A : MatSpace m) (B : Matrix (Fin m) (Fin m) ℂ) :
    ‖Matrix.trace (toMat A * B)‖ ≤ ((m : ℝ) ^ 2) * ‖A‖ * ‖ofMat B‖ := by
  rw [Matrix.trace]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((m : ℝ) * (‖A‖ * ‖ofMat B‖)) fun i _ ↦ ?_).trans ?_
  · dsimp only [Matrix.diag]; rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (‖A‖ * ‖ofMat B‖) fun j _ ↦ ?_).trans ?_
    · rw [norm_mul]
      exact mul_le_mul (norm_matSpace_entry_le A i j)
        (norm_matSpace_entry_le (ofMat B) j i) (norm_nonneg _) (norm_nonneg _)
    · simp [nsmul_eq_mul]
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [norm_nonneg A, norm_nonneg (ofMat B)]

private lemma norm_traceRightCLM_le {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) :
    ‖traceRightCLM B‖ ≤ ((m : ℝ) ^ 2) * ‖ofMat B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H ↦ ?_
  rw [traceRightCLM_apply]
  calc ‖Matrix.trace (toMat H * B)‖ ≤ ((m : ℝ) ^ 2) * ‖H‖ * ‖ofMat B‖ :=
        norm_trace_toMat_mul_le H B
    _ = ((m : ℝ) ^ 2) * ‖ofMat B‖ * ‖H‖ := by ring

private lemma continuous_ofMat {Ω : Type*} [TopologicalSpace Ω] {m : ℕ}
    {B : Ω → Matrix (Fin m) (Fin m) ℂ} (hB : Continuous B) :
    Continuous (fun ω ↦ ofMat (B ω)) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ hB.matrix_elem i j

private lemma continuous_traceRightCLM {Ω : Type*} [TopologicalSpace Ω] {m : ℕ}
    {B : Ω → Matrix (Fin m) (Fin m) ℂ} (hB : Continuous B) :
    Continuous (fun ω ↦ traceRightCLM (B ω)) := by
  unfold traceRightCLM
  exact continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      (hB.matrix_elem j i).smul continuous_const

private def momentInt {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} (μ : Measure Ω) (c : Ω → ℂ) (B : Ω → Matrix (Fin m) (Fin m) ℂ) (r : ℕ)
    (X : MatSpace m) : ℂ :=
  ∫ ω : Ω, c ω * (Matrix.trace (toMat X * B ω)) ^ r ∂μ

private lemma hasFDerivAt_momentInt {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {m : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    {c : Ω → ℂ} (hc : Continuous c) {B : Ω → Matrix (Fin m) (Fin m) ℂ} (hB : Continuous B)
    (r : ℕ) (X₀ : MatSpace m) :
    HasFDerivAt (momentInt μ c B r)
      (∫ ω : Ω, (c ω * (r : ℂ) * (Matrix.trace (toMat X₀ * B ω)) ^ (r - 1)) •
        traceRightCLM (B ω) ∂μ) X₀ := by
  let F : MatSpace m → Ω → ℂ :=
    fun X ω ↦ c ω * (Matrix.trace (toMat X * B ω)) ^ r
  let F' : MatSpace m → Ω → MatSpace m →L[ℂ] ℂ :=
    fun X ω ↦ (c ω * (r : ℂ) * (Matrix.trace (toMat X * B ω)) ^ (r - 1)) • traceRightCLM (B ω)
  have htr_cont : ∀ X : MatSpace m,
      Continuous (fun ω ↦ Matrix.trace (toMat X * B ω)) := fun X ↦
    Continuous.matrix_trace (continuous_const.mul hB)
  have hF_cont : ∀ X, Continuous (F X) := fun X ↦ hc.mul ((htr_cont X).pow r)
  have hF'_cont : ∀ X, Continuous (F' X) := fun X ↦
    ((hc.mul continuous_const).mul ((htr_cont X).pow (r - 1))).smul
      (continuous_traceRightCLM hB)
  obtain ⟨Mc, hMc⟩ := (isCompact_univ.image hc.norm).bddAbove
  obtain ⟨Mb, hMb⟩ := (isCompact_univ.image (continuous_ofMat hB).norm).bddAbove
  let Mc' := max Mc 0
  let Mb' := max Mb 0
  let R : ℝ := ‖X₀‖ + 1
  let K : ℝ := Mc' * (r : ℝ) * (((m : ℝ) ^ 2) * R * Mb') ^ (r - 1) * (((m : ℝ) ^ 2) * Mb')
  have hbound : ∀ ω : Ω, ∀ X ∈ Metric.ball X₀ 1, ‖F' X ω‖ ≤ K := by
    intro ω X hX
    have hXR : ‖X‖ ≤ R := by
      calc ‖X‖ = ‖(X - X₀) + X₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖X - X₀‖ + ‖X₀‖ := norm_add_le _ _
        _ = dist X X₀ + ‖X₀‖ := by rw [dist_eq_norm]
        _ ≤ 1 + ‖X₀‖ := by linarith [Metric.mem_ball.mp hX]
        _ = R := by ring
    have hc_le : ‖c ω‖ ≤ Mc' := (hMc ⟨ω, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)
    have hB_le : ‖ofMat (B ω)‖ ≤ Mb' := (hMb ⟨ω, Set.mem_univ _, rfl⟩).trans (le_max_left _ _)
    have htr_le : ‖Matrix.trace (toMat X * B ω)‖ ≤ ((m : ℝ) ^ 2) * R * Mb' := by
      refine (norm_trace_toMat_mul_le X (B ω)).trans ?_
      have h0 : 0 ≤ ((m : ℝ) ^ 2) := by positivity
      have hR0 : 0 ≤ R := by positivity
      have hMb0 : 0 ≤ Mb' := le_max_right _ _
      gcongr
    have hCLM_le : ‖traceRightCLM (B ω)‖ ≤ ((m : ℝ) ^ 2) * Mb' := by
      refine (norm_traceRightCLM_le (B ω)).trans ?_
      gcongr
    have hMc0 : 0 ≤ Mc' := le_max_right _ _
    have hMb0 : 0 ≤ Mb' := le_max_right _ _
    have hR0 : 0 ≤ R := by positivity
    calc ‖F' X ω‖
        = ‖c ω * (r : ℂ) * (Matrix.trace (toMat X * B ω)) ^ (r - 1)‖ * ‖traceRightCLM (B ω)‖ :=
          norm_smul _ _
      _ = ‖c ω‖ * ‖(r : ℂ)‖ * ‖Matrix.trace (toMat X * B ω)‖ ^ (r - 1) *
            ‖traceRightCLM (B ω)‖ := by
          rw [norm_mul, norm_mul, norm_pow]
      _ = ‖c ω‖ * (r : ℝ) * ‖Matrix.trace (toMat X * B ω)‖ ^ (r - 1) *
            ‖traceRightCLM (B ω)‖ := by
          simp
      _ ≤ Mc' * (r : ℝ) * (((m : ℝ) ^ 2) * R * Mb') ^ (r - 1) * (((m : ℝ) ^ 2) * Mb') := by
          gcongr
  have hdiff : ∀ (ω : Ω) (X : MatSpace m),
      HasFDerivAt (fun Y ↦ F Y ω) (F' X ω) X := by
    intro ω X
    have h1 : HasFDerivAt (fun Y ↦ (Matrix.trace (toMat Y * B ω)) ^ r)
        (((r : ℂ) * (Matrix.trace (toMat X * B ω)) ^ (r - 1)) • traceRightCLM (B ω)) X := by
      have hL : HasFDerivAt (fun Y ↦ Matrix.trace (toMat Y * B ω)) (traceRightCLM (B ω)) X := by
        have hfn : (fun Y ↦ Matrix.trace (toMat Y * B ω)) = ⇑(traceRightCLM (B ω)) := by
          ext Y; exact (traceRightCLM_apply (B ω) Y).symm
        rw [hfn]
        exact (traceRightCLM (B ω)).hasFDerivAt
      exact (hasDerivAt_pow r (Matrix.trace (toMat X * B ω))).comp_hasFDerivAt X hL
    have h2 : HasFDerivAt (fun Y ↦ c ω * (Matrix.trace (toMat Y * B ω)) ^ r)
        (c ω • (((r : ℂ) * (Matrix.trace (toMat X * B ω)) ^ (r - 1)) •
          traceRightCLM (B ω))) X :=
      h1.const_smul (c ω)
    simpa [F, F', smul_smul, mul_assoc] using h2
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds X₀ zero_lt_one)
    (Eventually.of_forall fun X ↦ (hF_cont X).aestronglyMeasurable)
    ((hF_cont X₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'_cont X₀).aestronglyMeasurable
    (ae_of_all _ hbound)
    (integrable_const K)
    (ae_of_all _ fun ω X _ ↦ hdiff ω X)

private lemma differentiable_momentInt {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {m : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    {c : Ω → ℂ} (hc : Continuous c) {B : Ω → Matrix (Fin m) (Fin m) ℂ} (hB : Continuous B)
    (r : ℕ) :
    Differentiable ℂ (momentInt μ c B r) :=
  fun X ↦ (hasFDerivAt_momentInt μ hc hB r X).differentiableAt

private lemma fderiv_momentInt_apply {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {m : ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    {c : Ω → ℂ} (hc : Continuous c) {B : Ω → Matrix (Fin m) (Fin m) ℂ} (hB : Continuous B)
    (r : ℕ) (X H : MatSpace m) :
    fderiv ℂ (momentInt μ c B r) X H =
      ∫ ω : Ω, (c ω * (r : ℂ) * Matrix.trace (toMat H * B ω)) *
        (Matrix.trace (toMat X * B ω)) ^ (r - 1) ∂μ := by
  let F' : Ω → MatSpace m →L[ℂ] ℂ :=
    fun ω ↦ (c ω * (r : ℂ) * (Matrix.trace (toMat X * B ω)) ^ (r - 1)) • traceRightCLM (B ω)
  have hcont : Continuous F' :=
    ((hc.mul continuous_const).mul
      ((Continuous.matrix_trace (continuous_const.mul hB)).pow (r - 1))).smul
      (continuous_traceRightCLM hB)
  have hint : Integrable F' μ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [(hasFDerivAt_momentInt μ hc hB r X).fderiv, ContinuousLinearMap.integral_apply hint H]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [F']
  rw [smul_apply, smul_eq_mul, traceRightCLM_apply]
  ring

/-- Matrix-argument extension of the $k$-th Dyson Bessel moment, integrating
$(\mathrm{tr}(X U Q U^*))^k$ over $U \in U^{(\tilde{\beta})}(d)$. -/
def matrixBesselMomentKernel (β : DysonIndex) (d k : ℕ)
    (X Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) : ℂ :=
  ∫ U : DysonUnitaryGroup β.dual d,
    (Matrix.trace
      (X * (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
        Q * star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ))) ^ k
    ∂(dysonUnitaryHaarMeasure β.dual d)

theorem matrixBesselMomentKernel_def (β : DysonIndex) (d k : ℕ)
    (X Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) :
    matrixBesselMomentKernel β d k X Q =
      ∫ U : DysonUnitaryGroup β.dual d,
        (Matrix.trace
          (X * (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) *
            Q * star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ))) ^ k
        ∂(dysonUnitaryHaarMeasure β.dual d) := by rfl

/-- Flat-coordinate function wrapper `X ↦ matrixBesselMomentKernel β d k (Matrix.of X) Q` for
Fréchet differentiation on `Fin m → Fin m → ℂ`. -/
def dysonBesselKernelFun (β : DysonIndex) (d k : ℕ)
    (Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)
    (X : Fin (β.dual.gamma2 * d) → Fin (β.dual.gamma2 * d) → ℂ) : ℂ :=
  matrixBesselMomentKernel β d k (Matrix.of X) Q

theorem dysonBesselKernelFun_def (β : DysonIndex) (d k : ℕ)
    (Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)
    (X : Fin (β.dual.gamma2 * d) → Fin (β.dual.gamma2 * d) → ℂ) :
    dysonBesselKernelFun β d k Q X = matrixBesselMomentKernel β d k (Matrix.of X) Q := by rfl

/-- Evaluating `matrixBesselMomentKernel` on diagonal blocks recovers `dysonBesselMoment`. -/
theorem matrixBesselMomentKernel_diag (β : DysonIndex) (d k : ℕ) (z q : Fin d → ℂ) :
    matrixBesselMomentKernel β d k (dysonDiagBlock β.dual z) (dysonDiagBlock β.dual q) =
      dysonBesselMoment β d k z q := by rfl

private lemma kernelFun_eq_momentInt (β : DysonIndex) (d k : ℕ)
    (Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)
    (X : MatSpace (β.dual.gamma2 * d)) :
    dysonBesselKernelFun β d k Q X =
      momentInt (dysonUnitaryHaarMeasure β.dual d) (fun _ ↦ 1)
        (fun U ↦ (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) * Q *
          star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)) k X := by
  simp only [dysonBesselKernelFun, matrixBesselMomentKernel, momentInt, one_mul, Matrix.mul_assoc]
  rfl

private lemma continuous_conjQ {βtilde : DysonIndex} {d : ℕ}
    (Q : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) :
    Continuous (fun U : DysonUnitaryGroup βtilde d ↦
      (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) * Q *
        star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ)) :=
  (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star

/-- `dysonBesselKernelFun β d k Q` is complex differentiable on `Fin m → Fin m → ℂ`. -/
theorem differentiable_dysonBesselKernelFun (β : DysonIndex) (d k : ℕ)
    (Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) :
    Differentiable ℂ (dysonBesselKernelFun β d k Q) := by
  have hfun : dysonBesselKernelFun β d k Q =
      momentInt (dysonUnitaryHaarMeasure β.dual d) (fun _ ↦ 1)
        (fun U : DysonUnitaryGroup β.dual d ↦
          (U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)) k := by
    ext X; exact kernelFun_eq_momentInt β d k Q X
  rw [hfun]
  exact differentiable_momentInt (dysonUnitaryHaarMeasure β.dual d) continuous_const
    (continuous_conjQ Q) k

/-- First directional derivative of `dysonBesselKernelFun β d k Q`. -/
theorem fderiv_dysonBesselKernelFun (β : DysonIndex) (d k : ℕ)
    (Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)
    (X H : Fin (β.dual.gamma2 * d) → Fin (β.dual.gamma2 * d) → ℂ) :
    fderiv ℂ (dysonBesselKernelFun β d k Q) X H =
      ∫ U : DysonUnitaryGroup β.dual d,
        ((k : ℂ) * Matrix.trace
          (Matrix.of H * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)))) *
          (Matrix.trace (Matrix.of X * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)))) ^
            (k - 1)
        ∂(dysonUnitaryHaarMeasure β.dual d) := by
  have hfun : dysonBesselKernelFun β d k Q =
      momentInt (dysonUnitaryHaarMeasure β.dual d) (fun _ ↦ 1)
        (fun U : DysonUnitaryGroup β.dual d ↦
          (U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)) k := by
    ext Y; exact kernelFun_eq_momentInt β d k Q Y
  rw [hfun, fderiv_momentInt_apply _ continuous_const (continuous_conjQ Q) k X H]
  simp only [one_mul]
  rfl

/-- Any first directional derivative `X ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) X H` is
complex differentiable. -/
theorem differentiable_fderiv_dysonBesselKernelFun (β : DysonIndex) (d k : ℕ)
    (Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)
    (H : Fin (β.dual.gamma2 * d) → Fin (β.dual.gamma2 * d) → ℂ) :
    Differentiable ℂ (fun X ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) X H) := by
  let c : DysonUnitaryGroup β.dual d → ℂ := fun U ↦
    (k : ℂ) * Matrix.trace (Matrix.of H * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)))
  have hc : Continuous c :=
    continuous_const.mul (Continuous.matrix_trace (continuous_const.mul (continuous_conjQ Q)))
  have hfun : (fun X ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) X H) =
      momentInt (dysonUnitaryHaarMeasure β.dual d) c
        (fun U : DysonUnitaryGroup β.dual d ↦
          (U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)) (k - 1) := by
    ext X; exact fderiv_dysonBesselKernelFun β d k Q X H
  rw [hfun]
  exact differentiable_momentInt _ hc (continuous_conjQ Q) (k - 1)

/-- Second directional derivative of `dysonBesselKernelFun β d k Q`. -/
theorem fderiv_fderiv_dysonBesselKernelFun (β : DysonIndex) (d k : ℕ)
    (Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)
    (X H₁ H₂ : Fin (β.dual.gamma2 * d) → Fin (β.dual.gamma2 * d) → ℂ) :
    fderiv ℂ (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₁) X H₂ =
      ∫ U : DysonUnitaryGroup β.dual d,
        (k : ℂ) * ((k - 1 : ℕ) : ℂ) *
          Matrix.trace (Matrix.of H₁ * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ))) *
          Matrix.trace (Matrix.of H₂ * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ))) *
          (Matrix.trace (Matrix.of X * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)))) ^
            (k - 2)
        ∂(dysonUnitaryHaarMeasure β.dual d) := by
  let c : DysonUnitaryGroup β.dual d → ℂ := fun U ↦
    (k : ℂ) * Matrix.trace (Matrix.of H₁ * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)))
  have hc : Continuous c :=
    continuous_const.mul (Continuous.matrix_trace (continuous_const.mul (continuous_conjQ Q)))
  have hfun : (fun Y ↦ fderiv ℂ (dysonBesselKernelFun β d k Q) Y H₁) =
      momentInt (dysonUnitaryHaarMeasure β.dual d) c
        (fun U : DysonUnitaryGroup β.dual d ↦
          (U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)) (k - 1) := by
    ext Y; exact fderiv_dysonBesselKernelFun β d k Q Y H₁
  rw [hfun, fderiv_momentInt_apply _ hc (continuous_conjQ Q) (k - 1) X H₂]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  dsimp only [c]
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub]
  change (k : ℂ) * Matrix.trace (Matrix.of H₁ * _) * ((k - 1 : ℕ) : ℂ) *
      Matrix.trace (toMat H₂ * _) * (Matrix.trace (toMat X * _)) ^ (k - 2) = _
  simp only [toMat]; ring

/-- Symmetry of `matrixBesselMomentKernel` under swapping `X` and `Q`. -/
theorem matrixBesselMomentKernel_comm (β : DysonIndex) (d k : ℕ)
    (X Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) :
    matrixBesselMomentKernel β d k X Q = matrixBesselMomentKernel β d k Q X := by
  rw [matrixBesselMomentKernel, matrixBesselMomentKernel]
  have htr : ∀ U : DysonUnitaryGroup β.dual d,
      Matrix.trace (X * (U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)) =
      Matrix.trace (Q * ((U⁻¹ : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ) * X *
        star ((U⁻¹ : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ)) := by
    intro U
    let U' : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ := U
    rw [DysonUnitaryGroup.coe_inv, star_star]
    change Matrix.trace (X * U' * Q * star U') = Matrix.trace (Q * star U' * X * U')
    rw [Matrix.mul_assoc (X * U') Q (star U'), Matrix.trace_mul_comm (X * U') (Q * star U')]
    simp only [Matrix.mul_assoc]
  simp_rw [htr]
  exact integral_inv_eq_self
    (fun U : DysonUnitaryGroup β.dual d ↦
      (Matrix.trace (Q * (U : Matrix _ _ ℂ) * X * star (U : Matrix _ _ ℂ))) ^ k)
    (dysonUnitaryHaarMeasure β.dual d)

/-- Invariance of `matrixBesselMomentKernel` under `DysonUnitaryGroup` conjugation of `X`. -/
theorem matrixBesselMomentKernel_conj (β : DysonIndex) (d k : ℕ)
    (R : DysonUnitaryGroup β.dual d)
    (X Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) :
    matrixBesselMomentKernel β d k
      ((R : Matrix _ _ ℂ) * X * star (R : Matrix _ _ ℂ)) Q =
      matrixBesselMomentKernel β d k X Q := by
  rw [matrixBesselMomentKernel, matrixBesselMomentKernel]
  have htr : ∀ U : DysonUnitaryGroup β.dual d,
      Matrix.trace (((R : Matrix _ _ ℂ) * X * star (R : Matrix _ _ ℂ)) *
        (U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)) =
      Matrix.trace (X * ((R⁻¹ * U : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ) * Q *
        star ((R⁻¹ * U : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ)) := by
    intro U
    let Rm : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ := R
    let Um : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ := U
    rw [DysonUnitaryGroup.coe_mul, DysonUnitaryGroup.coe_inv, star_mul, star_star]
    change Matrix.trace ((Rm * X * star Rm) * Um * Q * star Um) =
      Matrix.trace (X * (star Rm * Um) * Q * (star Um * Rm))
    rw [show (Rm * X * star Rm) * Um * Q * star Um =
        Rm * (X * (star Rm * Um) * Q * star Um) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show X * (star Rm * Um) * Q * star Um * Rm =
        X * (star Rm * Um) * Q * (star Um * Rm) by simp only [Matrix.mul_assoc]]
  simp_rw [htr]
  exact integral_mul_left_eq_self (μ := dysonUnitaryHaarMeasure β.dual d)
    (fun U : DysonUnitaryGroup β.dual d ↦
      (Matrix.trace (X * (U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ))) ^ k)
    R⁻¹

/-- The holomorphic matrix Laplacian $\sum_{\alpha,\beta,\gamma,\delta}
X_{\alpha\delta} X_{\gamma\beta} \partial_{X_{\gamma\delta}} \partial_{X_{\alpha\beta}} g(X)$
at `X`. -/
def matrixLaplacianOp {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (g : (Fin m → Fin m → ℂ) → ℂ) : ℂ :=
  ∑ α : Fin m, ∑ β₁ : Fin m, ∑ γ : Fin m, ∑ δ : Fin m,
    X α δ * X γ β₁ *
      fderiv ℂ (fun Y ↦ fderiv ℂ g Y (fun i j ↦ (Matrix.single γ δ (1 : ℂ)) i j))
        (fun i j ↦ X i j) (fun i j ↦ (Matrix.single α β₁ (1 : ℂ)) i j)

theorem matrixLaplacianOp_def {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ)
    (g : (Fin m → Fin m → ℂ) → ℂ) :
    matrixLaplacianOp X g =
      ∑ α : Fin m, ∑ β₁ : Fin m, ∑ γ : Fin m, ∑ δ : Fin m,
        X α δ * X γ β₁ *
          fderiv ℂ (fun Y ↦ fderiv ℂ g Y (fun i j ↦ (Matrix.single γ δ (1 : ℂ)) i j))
            (fun i j ↦ X i j) (fun i j ↦ (Matrix.single α β₁ (1 : ℂ)) i j) := by rfl

private lemma trace_toMat_matSingle_mul {m : ℕ} (u v : Fin m) (B : Matrix (Fin m) (Fin m) ℂ) :
    Matrix.trace (Matrix.of (fun i j ↦ (Matrix.single u v (1 : ℂ)) i j) * B) = B v u := by
  change Matrix.trace (Matrix.single u v (1 : ℂ) * B) = B v u
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_single]
  simp

private lemma matrixLaplacianOp_kernel_left (β : DysonIndex) (d k : ℕ)
    (X Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) :
    matrixLaplacianOp X (dysonBesselKernelFun β d k Q) =
      ∫ U : DysonUnitaryGroup β.dual d,
        (k : ℂ) * ((k - 1 : ℕ) : ℂ) *
          (Matrix.trace (X * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)))) ^ (k - 2) *
          Matrix.trace
            ((X * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ))) *
              (X * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ))))
        ∂(dysonUnitaryHaarMeasure β.dual d) := by
  rw [matrixLaplacianOp]
  simp_rw [fderiv_fderiv_dysonBesselKernelFun, trace_toMat_matSingle_mul]
  have hof : Matrix.of (fun i j ↦ X i j) = X := by ext i j; rfl
  simp_rw [hof, ← integral_const_mul]
  let B : DysonUnitaryGroup β.dual d →
      Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ :=
    fun U ↦ (U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)
  have hint : ∀ (α β₁ γ δ : Fin (β.dual.gamma2 * d)),
      Integrable (fun U : DysonUnitaryGroup β.dual d ↦
        X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
          (Matrix.trace (X * B U)) ^ (k - 2)))
        (dysonUnitaryHaarMeasure β.dual d) := by
    intro α β₁ γ δ
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hBc : Continuous B := continuous_conjQ Q
    exact continuous_const.mul ((((continuous_const.mul (hBc.matrix_elem δ γ)).mul
      (hBc.matrix_elem β₁ α))).mul ((Continuous.matrix_trace (continuous_const.mul hBc)).pow _))
  have hint3 : ∀ (α β₁ γ : Fin (β.dual.gamma2 * d)),
      Integrable (fun U : DysonUnitaryGroup β.dual d ↦
        ∑ δ : Fin (β.dual.gamma2 * d),
          X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
            (Matrix.trace (X * B U)) ^ (k - 2)))
        (dysonUnitaryHaarMeasure β.dual d) := fun α β₁ γ ↦
    integrable_finsetSum _ fun δ _ ↦ hint α β₁ γ δ
  have hint2 : ∀ (α β₁ : Fin (β.dual.gamma2 * d)),
      Integrable (fun U : DysonUnitaryGroup β.dual d ↦
        ∑ γ : Fin (β.dual.gamma2 * d), ∑ δ : Fin (β.dual.gamma2 * d),
          X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
            (Matrix.trace (X * B U)) ^ (k - 2)))
        (dysonUnitaryHaarMeasure β.dual d) := fun α β₁ ↦
    integrable_finsetSum _ fun γ _ ↦ hint3 α β₁ γ
  have hint1 : ∀ (α : Fin (β.dual.gamma2 * d)),
      Integrable (fun U : DysonUnitaryGroup β.dual d ↦
        ∑ β₁ : Fin (β.dual.gamma2 * d), ∑ γ : Fin (β.dual.gamma2 * d),
          ∑ δ : Fin (β.dual.gamma2 * d),
            X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
              (Matrix.trace (X * B U)) ^ (k - 2)))
        (dysonUnitaryHaarMeasure β.dual d) := fun α ↦
    integrable_finsetSum _ fun β₁ _ ↦ hint2 α β₁
  have hsum :
      (∑ α : Fin (β.dual.gamma2 * d), ∑ β₁ : Fin (β.dual.gamma2 * d),
        ∑ γ : Fin (β.dual.gamma2 * d), ∑ δ : Fin (β.dual.gamma2 * d),
          ∫ U : DysonUnitaryGroup β.dual d,
            X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
              (Matrix.trace (X * B U)) ^ (k - 2)) ∂(dysonUnitaryHaarMeasure β.dual d)) =
      ∫ U : DysonUnitaryGroup β.dual d,
        ∑ α : Fin (β.dual.gamma2 * d), ∑ β₁ : Fin (β.dual.gamma2 * d),
          ∑ γ : Fin (β.dual.gamma2 * d), ∑ δ : Fin (β.dual.gamma2 * d),
            X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
              (Matrix.trace (X * B U)) ^ (k - 2)) ∂(dysonUnitaryHaarMeasure β.dual d) := by
    have h4 : ∀ α β₁ γ,
        (∑ δ : Fin (β.dual.gamma2 * d), ∫ U : DysonUnitaryGroup β.dual d,
          X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
            (Matrix.trace (X * B U)) ^ (k - 2)) ∂(dysonUnitaryHaarMeasure β.dual d)) =
        ∫ U : DysonUnitaryGroup β.dual d, ∑ δ : Fin (β.dual.gamma2 * d),
          X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
            (Matrix.trace (X * B U)) ^ (k - 2)) ∂(dysonUnitaryHaarMeasure β.dual d) :=
      fun α β₁ γ ↦ (integral_finsetSum _ fun δ _ ↦ hint α β₁ γ δ).symm
    have h3 : ∀ α β₁,
        (∑ γ : Fin (β.dual.gamma2 * d), ∫ U : DysonUnitaryGroup β.dual d,
          ∑ δ : Fin (β.dual.gamma2 * d),
            X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
              (Matrix.trace (X * B U)) ^ (k - 2)) ∂(dysonUnitaryHaarMeasure β.dual d)) =
        ∫ U : DysonUnitaryGroup β.dual d,
          ∑ γ : Fin (β.dual.gamma2 * d), ∑ δ : Fin (β.dual.gamma2 * d),
            X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
              (Matrix.trace (X * B U)) ^ (k - 2)) ∂(dysonUnitaryHaarMeasure β.dual d) :=
      fun α β₁ ↦ (integral_finsetSum _ fun γ _ ↦ hint3 α β₁ γ).symm
    have h2 : ∀ α,
        (∑ β₁ : Fin (β.dual.gamma2 * d), ∫ U : DysonUnitaryGroup β.dual d,
          ∑ γ : Fin (β.dual.gamma2 * d), ∑ δ : Fin (β.dual.gamma2 * d),
            X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
              (Matrix.trace (X * B U)) ^ (k - 2)) ∂(dysonUnitaryHaarMeasure β.dual d)) =
        ∫ U : DysonUnitaryGroup β.dual d,
          ∑ β₁ : Fin (β.dual.gamma2 * d), ∑ γ : Fin (β.dual.gamma2 * d),
            ∑ δ : Fin (β.dual.gamma2 * d),
              X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
                (Matrix.trace (X * B U)) ^ (k - 2)) ∂(dysonUnitaryHaarMeasure β.dual d) :=
      fun α ↦ (integral_finsetSum _ fun β₁ _ ↦ hint2 α β₁).symm
    simp_rw [h4, h3, h2]
    exact (integral_finsetSum _ fun α _ ↦ hint1 α).symm
  change (∑ α : Fin (β.dual.gamma2 * d), ∑ β₁ : Fin (β.dual.gamma2 * d),
    ∑ γ : Fin (β.dual.gamma2 * d), ∑ δ : Fin (β.dual.gamma2 * d),
      ∫ U : DysonUnitaryGroup β.dual d,
        X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * B U δ γ * B U β₁ α *
          (Matrix.trace (X * B U)) ^ (k - 2)) ∂(dysonUnitaryHaarMeasure β.dual d)) = _
  rw [hsum]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  dsimp only [B]
  let BU := (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) * Q *
    star (U : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ)
  have htr2 : Matrix.trace ((X * BU) * (X * BU)) =
      ∑ α : Fin (β.dual.gamma2 * d), ∑ β₁ : Fin (β.dual.gamma2 * d),
        ∑ γ : Fin (β.dual.gamma2 * d), ∑ δ : Fin (β.dual.gamma2 * d),
          X α δ * X γ β₁ * BU δ γ * BU β₁ α := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hpull :
      (∑ α : Fin (β.dual.gamma2 * d), ∑ β₁ : Fin (β.dual.gamma2 * d),
        ∑ γ : Fin (β.dual.gamma2 * d), ∑ δ : Fin (β.dual.gamma2 * d),
          X α δ * X γ β₁ * ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * BU δ γ * BU β₁ α *
            (Matrix.trace (X * BU)) ^ (k - 2))) =
      ((k : ℂ) * ((k - 1 : ℕ) : ℂ) * (Matrix.trace (X * BU)) ^ (k - 2)) *
        Matrix.trace ((X * BU) * (X * BU)) := by
    rw [htr2]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpull]

/-- Symmetry of the matrix Laplacian on `dysonBesselKernelFun`: applying `matrixLaplacianOp` in `X`
with parameter `Q` equals applying `matrixLaplacianOp` in `Q` with parameter `X`. -/
theorem matrixLaplacianOp_kernel_symm (β : DysonIndex) (d k : ℕ)
    (X Q : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ) :
    matrixLaplacianOp X (dysonBesselKernelFun β d k Q) =
      matrixLaplacianOp Q (dysonBesselKernelFun β d k X) := by
  rw [matrixLaplacianOp_kernel_left, matrixLaplacianOp_kernel_left]
  have htr : ∀ U : DysonUnitaryGroup β.dual d,
      (k : ℂ) * ((k - 1 : ℕ) : ℂ) *
          (Matrix.trace (X * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)))) ^ (k - 2) *
          Matrix.trace
            ((X * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ))) *
              (X * ((U : Matrix _ _ ℂ) * Q * star (U : Matrix _ _ ℂ)))) =
      (k : ℂ) * ((k - 1 : ℕ) : ℂ) *
          (Matrix.trace (Q * (((U⁻¹ : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ) * X *
            star ((U⁻¹ : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ)))) ^ (k - 2) *
          Matrix.trace
            ((Q * (((U⁻¹ : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ) * X *
              star ((U⁻¹ : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ))) *
              (Q * (((U⁻¹ : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ) * X *
                star ((U⁻¹ : DysonUnitaryGroup β.dual d) : Matrix _ _ ℂ)))) := by
    intro U
    let U' : Matrix (Fin (β.dual.gamma2 * d)) (Fin (β.dual.gamma2 * d)) ℂ := U
    rw [DysonUnitaryGroup.coe_inv, star_star]
    have h1 : Matrix.trace (X * (U' * Q * star U')) =
        Matrix.trace (Q * (star U' * X * U')) := by
      rw [show X * (U' * Q * star U') = (X * U') * (Q * star U') by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h2 : Matrix.trace ((X * (U' * Q * star U')) * (X * (U' * Q * star U'))) =
        Matrix.trace ((Q * (star U' * X * U')) * (Q * (star U' * X * U'))) := by
      calc Matrix.trace ((X * (U' * Q * star U')) * (X * (U' * Q * star U')))
          = Matrix.trace (X * ((U' * Q * star U') * (X * (U' * Q * star U')))) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((U' * Q * star U') * (X * (U' * Q * star U'))) * X) :=
            Matrix.trace_mul_comm _ _
        _ = Matrix.trace (U' * ((Q * (star U' * X * U') * Q) * star U' * X)) := by
            congr 1; simp only [Matrix.mul_assoc]
        _ = Matrix.trace (((Q * (star U' * X * U') * Q) * star U' * X) * U') :=
            Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Q * (star U' * X * U')) * (Q * (star U' * X * U'))) := by
            congr 1; simp only [Matrix.mul_assoc]
    rw [h1, h2]
  simp_rw [htr]
  exact integral_inv_eq_self
    (fun U : DysonUnitaryGroup β.dual d ↦
      (k : ℂ) * ((k - 1 : ℕ) : ℂ) *
        (Matrix.trace (Q * ((U : Matrix _ _ ℂ) * X * star (U : Matrix _ _ ℂ)))) ^ (k - 2) *
        Matrix.trace
          ((Q * ((U : Matrix _ _ ℂ) * X * star (U : Matrix _ _ ℂ))) *
            (Q * ((U : Matrix _ _ ℂ) * X * star (U : Matrix _ _ ℂ)))))
    (dysonUnitaryHaarMeasure β.dual d)

/-- Expansion of `matrixLaplacianOp` at a diagonal matrix `Matrix.diagonal w`. -/
theorem matrixLaplacianOp_diagonal {m : ℕ} (w : Fin m → ℂ)
    (g : (Fin m → Fin m → ℂ) → ℂ) :
    matrixLaplacianOp (Matrix.diagonal w) g =
      ∑ α : Fin m, ∑ γ : Fin m,
        w α * w γ *
          fderiv ℂ (fun Y ↦ fderiv ℂ g Y (fun i j ↦ (Matrix.single γ α (1 : ℂ)) i j))
            (fun i j ↦ (Matrix.diagonal w) i j)
            (fun i j ↦ (Matrix.single α γ (1 : ℂ)) i j) := by
  rw [matrixLaplacianOp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Finset.sum_eq_single γ]
  · rw [Finset.sum_eq_single α]
    · simp
    · intro δ _ hδ; simp [Ne.symm hδ]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro β₁ _ hβ₁
    refine Finset.sum_eq_zero fun δ _ ↦ ?_
    simp [Ne.symm hβ₁]
  · intro h; exact False.elim (h (Finset.mem_univ _))

end ProbabilityTheory

end
