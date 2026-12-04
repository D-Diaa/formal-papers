module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.SekiguchiDunkl
public import PaperLib.Probability.RandomMatrix.DysonEnsemble
public import PaperLib.Probability.RandomMatrix.MatrixBessel
public import PaperLib.Probability.RandomMatrix.SekiguchiOperator
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Instances.Matrix

/-!
# Analytic Bridge for Sekiguchi Operators Acting on Matrix Bessel Functions

Analytic bridge converting the real-polynomial Sekiguchi eigenvalue identity for homogeneous
Taylor terms of `ProbabilityTheory.matrixBessel` into the full complex eigenvalue identity for
`ProbabilityTheory.sekiguchiDiffOp` across all Dyson symmetry classes $\beta \in \{1, 2, 4\}$,
proved under standard Lean axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.dysonBesselTerm`: homogeneous degree-$m$ Taylor coefficient of the
  ordinary matrix Bessel function as a normalized Haar integral over `DysonUnitaryGroup`.

## Main results

* `PaperLib.ProbabilityTheory.sekiguchiSmoothDet_eval_mvPolynomial`: coincidence of the analytic
  smooth Sekiguchi determinant operator with the algebraic polynomial Sekiguchi determinant on real
  multivariate polynomials.
* `PaperLib.ProbabilityTheory.hasSum_dysonBesselTerm_matrixBessel`: power-series expansion of
  `matrixBessel` in terms of `dysonBesselTerm`.
* `PaperLib.ProbabilityTheory.sekiguchiSmoothDet_matrixBessel_eq_tsum`: termwise differentiation
  under the Haar integral and summation interchange for `sekiguchiSmoothDet` applied to
  `matrixBessel`.
* `PaperLib.ProbabilityTheory.sekiguchiSmoothDet_dysonBesselTerm_complex_of_real`: polynomial
  analytic continuation in the spectral variable $s$ from $\mathbb{R}^d$ to $\mathbb{C}^d$.
* `PaperLib.ProbabilityTheory.sekiguchiDiffOp_matrixBessel_of_real_term_eigenvalue`: full complex
  eigenvalue identity for `sekiguchiDiffOp` acting on `matrixBessel` on all of $\mathbb{R}^d$
  (including the singular coincidence locus) from the real-polynomial termwise eigenvalue identity.

## References

* J. Sekiguchi, *Zonal spherical functions on some symmetric spaces*, Publ. RIMS Kyoto Univ. 12
  (1977), 455–459.
* A. Debiard, *Polynômes de Tchebychev et de Jacobi dans un espace euclidien de dimension $p$*,
  C. R. Acad. Sci. Paris 296 (1983), 529–532.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995.
* A. Okounkov and G. Olshanski, *Shifted Jack polynomials, binomial formula, and applications*,
  Math. Res. Lett. 4 (1997), 69–78.
* T. Guhr and H. Kohler, *Recursive construction for a class of radial functions I — Ordinary
  space*, J. Math. Phys. 43 (2002), 2707–2740.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators Matrix

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Section 1: Homogeneous Matrix Bessel Taylor Terms -/

/-- The homogeneous degree-$m$ Taylor term of the ordinary matrix Bessel function
$\varphi_d^{(\tilde{\beta})}(r, s)$, given as the normalized Haar integral over
`DysonUnitaryGroup βtilde d`. -/
def dysonBesselTerm (βtilde : DysonIndex) (d m : ℕ) (r s : Fin d → ℂ) : ℂ :=
  ((m.factorial : ℂ))⁻¹ *
    ∫ U : DysonUnitaryGroup βtilde d,
      ((βtilde.gamma2 : ℂ)⁻¹ * Matrix.trace
        (dysonDiagBlock βtilde r *
          (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
          dysonDiagBlock βtilde s *
          star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ))) ^ m
      ∂(dysonUnitaryHaarMeasure βtilde d)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.dysonBesselTerm`. -/
theorem dysonBesselTerm_def (βtilde : DysonIndex) (d m : ℕ) (r s : Fin d → ℂ) :
    dysonBesselTerm βtilde d m r s =
      ((m.factorial : ℂ))⁻¹ *
        ∫ U : DysonUnitaryGroup βtilde d,
          ((βtilde.gamma2 : ℂ)⁻¹ * Matrix.trace
            (dysonDiagBlock βtilde r *
              (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
              dysonDiagBlock βtilde s *
              star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ))) ^ m
          ∂(dysonUnitaryHaarMeasure βtilde d) := by
  rfl

/-! ### Section 2: Analytic and Algebraic Sekiguchi Determinants on Polynomials -/

private lemma sum_single_eval {d : ℕ} (a : Fin d → ℂ) (n : Fin d) :
    (∑ j : Fin d, a j * (((Pi.single n (1 : ℝ) : Fin d → ℝ) j : ℝ) : ℂ)) = a n := by
  rw [Finset.sum_eq_single n]
  · simp
  · intro j _ hjn; simp [Pi.single_eq_of_ne hjn]
  · intro hn; exact absurd (Finset.mem_univ n) hn

private lemma eval_smul_complex {d : ℕ} (x : Fin d → ℂ) (c : ℂ) (P : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.eval x (c • P) = c * MvPolynomial.eval x P := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private lemma hasFDerivAt_mvPolynomial_eval_complex {d : ℕ}
    (Q : MvPolynomial (Fin d) ℂ) (r : Fin d → ℝ) :
    HasFDerivAt (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) Q)
      (∑ i : Fin d, (MvPolynomial.eval (fun j ↦ (r j : ℂ)) (MvPolynomial.pderiv i Q)) •
        (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i))) r := by
  let e : Fin d → ((Fin d → ℝ) →L[ℝ] ℂ) := fun i ↦
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
  change HasFDerivAt _ (∑ i : Fin d, _ • e i) r
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    have h0 : (∑ i : Fin d,
        (MvPolynomial.eval (fun j ↦ (r j : ℂ)) (MvPolynomial.pderiv i (MvPolynomial.C a))) •
          e i) = 0 := by ext v; simp
    rw [h0]
    exact hasFDerivAt_const a r
  | add p q hp hq =>
    rw [show (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) (p + q)) =
      fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) p + MvPolynomial.eval (fun i ↦ (x i : ℂ)) q
      from funext fun _ ↦ map_add _ p q]
    convert hp.add hq using 1
    ext v
    simp [map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [show (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) (p * MvPolynomial.X j)) =
      fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) p * (x j : ℂ) from funext fun _ ↦ by simp]
    have hX : HasFDerivAt (fun x : Fin d → ℝ ↦ (x j : ℂ)) (e j) r :=
      Complex.ofRealCLM.hasFDerivAt.comp r
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt
    convert hp.mul hX using 1; ext v
    simp only [e, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X,
      MvPolynomial.pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib]
    have hsingle : (∑ i : Fin d, MvPolynomial.eval (fun k ↦ (r k : ℂ)) p *
        MvPolynomial.eval (fun k ↦ (r k : ℂ))
          (if j = i then (1 : MvPolynomial (Fin d) ℂ) else 0) * (v i : ℂ)) =
        MvPolynomial.eval (fun k ↦ (r k : ℂ)) p * (v j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsingle, add_comm]; congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sekiguchiSmoothRowOp_eval_mvPolynomial_complex (β : DysonIndex) {d : ℕ}
    (n : Fin d) (k : ℕ) (Q : MvPolynomial (Fin d) ℂ) :
    sekiguchiSmoothRowOp β n k (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) Q) =
      fun x : Fin d → ℝ ↦
        MvPolynomial.eval (fun i ↦ (x i : ℂ))
          (MvPolynomial.sekiguchiPolyRowOp d (2 / (β : ℂ)) n k Q) := by
  have hfd : ∀ r : Fin d → ℝ,
      fderiv ℝ (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) Q) r (Pi.single n 1) =
        MvPolynomial.eval (fun i ↦ (r i : ℂ)) (MvPolynomial.pderiv n Q) := fun r ↦ by
    rw [(hasFDerivAt_mvPolynomial_eval_complex Q r).fderiv]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    exact sum_single_eval _ n
  ext r; cases k with
  | zero => rw [sekiguchiSmoothRowOp_def, hfd, MvPolynomial.sekiguchiPolyRowOp_zero]
  | succ k =>
    rw [sekiguchiSmoothRowOp_def, hfd, MvPolynomial.sekiguchiPolyRowOp_succ]
    simp only [map_add, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]

private lemma sekiguchiSmoothDet_eval_mvPolynomial_complex (β : DysonIndex) (d : ℕ)
    (Q : MvPolynomial (Fin d) ℂ) (r : Fin d → ℝ) :
    sekiguchiSmoothDet β d (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) Q) r =
      MvPolynomial.eval (fun i ↦ (r i : ℂ)) (MvPolynomial.sekiguchiPolyDet d (2 / (β : ℂ)) Q) := by
  have hfold : ∀ (c : Fin d → ℕ) (L : List (Fin d)),
      L.foldr (fun n g ↦ sekiguchiSmoothRowOp β n (c n) g)
          (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) Q) =
        fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ))
          (L.foldr (fun n P ↦ MvPolynomial.sekiguchiPolyRowOp d (2 / (β : ℂ)) n (c n) P) Q) := by
    intro c L; induction L with
    | nil => rfl
    | cons n L ih =>
      simp only [List.foldr_cons, ih]; exact sekiguchiSmoothRowOp_eval_mvPolynomial_complex β n _ _
  rw [sekiguchiSmoothDet_def, MvPolynomial.sekiguchiPolyDet_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hfold, eval_smul_complex]

private lemma map_ofReal_sekiguchiPolyDet (β : DysonIndex) (d : ℕ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.map Complex.ofRealHom (MvPolynomial.sekiguchiPolyDet d (2 / (β : ℝ)) P) =
      MvPolynomial.sekiguchiPolyDet d (2 / (β : ℂ)) (MvPolynomial.map Complex.ofRealHom P) := by
  have hpderiv : ∀ (n : Fin d) (R : MvPolynomial (Fin d) ℝ),
      MvPolynomial.map Complex.ofRealHom (MvPolynomial.pderiv n R) =
        MvPolynomial.pderiv n (MvPolynomial.map Complex.ofRealHom R) := fun n R ↦ by
    induction R using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ hp hq => simp only [map_add, hp, hq]
    | mul_X _ j hp =>
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.map_X, hp,
        MvPolynomial.pderiv_X, Pi.single_apply]; by_cases hnj : j = n <;> simp [hnj]
  have hrow : ∀ (n : Fin d) (k : ℕ) (R : MvPolynomial (Fin d) ℝ),
      MvPolynomial.map Complex.ofRealHom (MvPolynomial.sekiguchiPolyRowOp d (2 / (β : ℝ)) n k R) =
        MvPolynomial.sekiguchiPolyRowOp d (2 / (β : ℂ)) n k
          (MvPolynomial.map Complex.ofRealHom R) := fun n k R ↦ by
    cases k with
    | zero => rw [MvPolynomial.sekiguchiPolyRowOp_zero, MvPolynomial.sekiguchiPolyRowOp_zero,
      hpderiv]
    | succ k =>
      rw [MvPolynomial.sekiguchiPolyRowOp_succ, MvPolynomial.sekiguchiPolyRowOp_succ]
      simp only [map_add, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C,
        hpderiv, Complex.ofRealHom_eq_coe]; push_cast; rfl
  rw [MvPolynomial.sekiguchiPolyDet_def, MvPolynomial.sekiguchiPolyDet_def, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
  simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_intCast]; congr 1
  induction (List.finRange d) with
  | nil => rfl
  | cons n L ih => simp only [List.foldr_cons, hrow, ih]

/-- The analytic smooth Sekiguchi determinant `sekiguchiSmoothDet` applied to the complex-valued
evaluation of a real multivariate polynomial coincides with the evaluation of the algebraic
polynomial Sekiguchi determinant `PaperLib.MvPolynomial.sekiguchiPolyDet`. -/
theorem sekiguchiSmoothDet_eval_mvPolynomial (β : DysonIndex) (d : ℕ)
    (P : MvPolynomial (Fin d) ℝ) (r : Fin d → ℝ) :
    sekiguchiSmoothDet β d (fun x : Fin d → ℝ ↦ ((MvPolynomial.eval x P : ℝ) : ℂ)) r =
      ((MvPolynomial.eval r (MvPolynomial.sekiguchiPolyDet d (2 / (β : ℝ)) P) : ℝ) : ℂ) := by
  have heval : ∀ (Q : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ),
      ((MvPolynomial.eval x Q : ℝ) : ℂ) =
        MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom Q) := fun Q x ↦ by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  rw [show (fun x : Fin d → ℝ ↦ ((MvPolynomial.eval x P : ℝ) : ℂ)) =
        fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom P) from
      funext (heval P),
    sekiguchiSmoothDet_eval_mvPolynomial_complex, ← map_ofReal_sekiguchiPolyDet, ← heval]

/-! ### Section 3: Trace Weights, Monomial Expansion, and Matrix Bessel Power Series -/

private def besselRawTrace (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (r s : Fin d → ℂ) : ℂ :=
  Matrix.trace
    (dysonDiagBlock βtilde r *
      (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ) *
      dysonDiagBlock βtilde s *
      star (U : Matrix (Fin (βtilde.gamma2 * d)) (Fin (βtilde.gamma2 * d)) ℂ))

private def traceWeight (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (n j : Fin d) : ℂ :=
  ∑ a : Fin (βtilde.gamma2 * d), ∑ b : Fin (βtilde.gamma2 * d),
    if a.1 % d = n.1 ∧ b.1 % d = j.1 then
      (U : Matrix _ _ ℂ) a b * star (U : Matrix _ _ ℂ) b a
    else 0

private lemma continuous_traceWeight (βtilde : DysonIndex) {d : ℕ} (n j : Fin d) :
    Continuous (fun U : DysonUnitaryGroup βtilde d ↦ traceWeight βtilde U n j) := by
  refine continuous_finsetSum Finset.univ fun a _ ↦ continuous_finsetSum Finset.univ fun b _ ↦ ?_
  split_ifs
  · exact (continuous_subtype_val.matrix_elem a b).mul
      (continuous_subtype_val.star.matrix_elem b a)
  · exact continuous_const

private lemma besselRawTrace_eq_sum_weight (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (r s : Fin d → ℂ) :
    besselRawTrace βtilde U r s =
      ∑ n : Fin d, ∑ j : Fin d, traceWeight βtilde U n j * r n * s j := by
  have hentries : besselRawTrace βtilde U r s =
      ∑ a : Fin (βtilde.gamma2 * d), ∑ b : Fin (βtilde.gamma2 * d),
        let hd : 0 < d :=
          Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero a.1 (by simpa [h] using a.isLt)
        (U : Matrix _ _ ℂ) a b * star (U : Matrix _ _ ℂ) b a *
          r ⟨a.1 % d, Nat.mod_lt a.1 hd⟩ * s ⟨b.1 % d, Nat.mod_lt b.1 hd⟩ := by
    rw [besselRawTrace, dysonDiagBlock_def, dysonDiagBlock_def, Matrix.trace]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [Matrix.diag]; simp only [Matrix.mul_assoc, Matrix.diagonal_mul]
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.diagonal_mul]; ring
  rw [hentries]
  have hterm : ∀ a b : Fin (βtilde.gamma2 * d),
      let hd : 0 < d :=
        Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero a.1 (by simpa [h] using a.isLt)
      (U : Matrix _ _ ℂ) a b * star (U : Matrix _ _ ℂ) b a *
        r ⟨a.1 % d, Nat.mod_lt a.1 hd⟩ * s ⟨b.1 % d, Nat.mod_lt b.1 hd⟩ =
      ∑ n : Fin d, ∑ j : Fin d,
        (if a.1 % d = n.1 ∧ b.1 % d = j.1 then
          (U : Matrix _ _ ℂ) a b * star (U : Matrix _ _ ℂ) b a else 0) * r n * s j := fun a b ↦ by
    have hd : 0 < d :=
      Nat.pos_of_ne_zero fun h ↦ Nat.not_lt_zero a.1 (by simpa [h] using a.isLt)
    let n₀ : Fin d := ⟨a.1 % d, Nat.mod_lt a.1 hd⟩
    let j₀ : Fin d := ⟨b.1 % d, Nat.mod_lt b.1 hd⟩
    rw [Finset.sum_eq_single n₀]
    · rw [Finset.sum_eq_single j₀]
      · simp [n₀, j₀]
      · intro j _ hne; simp [show b.1 % d ≠ j.1 from fun h ↦ hne (Fin.ext h.symm)]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro n _ hne; refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [show a.1 % d ≠ n.1 from fun h ↦ hne (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ n₀) h
  simp_rw [hterm]
  let g (a b : Fin (βtilde.gamma2 * d)) (n j : Fin d) : ℂ :=
    (if a.1 % d = n.1 ∧ b.1 % d = j.1 then
      (U : Matrix _ _ ℂ) a b * star (U : Matrix _ _ ℂ) b a else 0) * r n * s j
  have hswap : (∑ a, ∑ b, ∑ n, ∑ j, g a b n j) = ∑ n, ∑ j, ∑ a, ∑ b, g a b n j :=
    calc ∑ a, ∑ b, ∑ n, ∑ j, g a b n j
        = ∑ a, ∑ n, ∑ b, ∑ j, g a b n j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ n, ∑ a, ∑ b, ∑ j, g a b n j := Finset.sum_comm
      _ = ∑ n, ∑ a, ∑ j, ∑ b, g a b n j :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ n, ∑ j, ∑ a, ∑ b, g a b n j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  change (∑ a, ∑ b, ∑ n, ∑ j, g a b n j) = _
  rw [hswap]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [g, traceWeight, Finset.sum_mul]

private lemma sum_pow_eq_sum_pi {α : Type*} [Fintype α] (f : α → ℂ) (m : ℕ) :
    (∑ a : α, f a) ^ m = ∑ φ : Fin m → α, ∏ k : Fin m, f (φ k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ih, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Fintype.sum_prod_type']
    let e : (α × (Fin m → α)) ≃ (Fin (m + 1) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun ψ ↦ (ψ 0, Fin.tail ψ)
        left_inv := fun ⟨a, φ⟩ ↦ by ext <;> simp
        right_inv := fun ψ ↦ Fin.cons_self_tail ψ }
    exact Fintype.sum_equiv e _ _ fun ⟨a, φ⟩ ↦ by simp [e, Fin.prod_univ_succ]

private lemma integral_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    have hsub := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [hfun]
    exact ⟨(hf a (Finset.mem_insert_self a s)).add hsub.1, by
      rw [integral_add (hf a (Finset.mem_insert_self a s)) hsub.1, hsub.2, Finset.sum_insert ha]⟩

private def besselMonomialCoeff (βtilde : DysonIndex) (d m : ℕ)
    (φ : Fin m → Fin d × Fin d) : ℂ :=
  ((m.factorial : ℂ))⁻¹ *
    ∫ U : DysonUnitaryGroup βtilde d,
      ∏ k : Fin m, ((βtilde.gamma2 : ℂ)⁻¹ * traceWeight βtilde U (φ k).1 (φ k).2)
      ∂(dysonUnitaryHaarMeasure βtilde d)

private lemma dysonBesselTerm_eq_sum_monomials (βtilde : DysonIndex) (d m : ℕ)
    (r s : Fin d → ℂ) :
    dysonBesselTerm βtilde d m r s =
      ∑ φ : Fin m → Fin d × Fin d,
        besselMonomialCoeff βtilde d m φ *
          (∏ k : Fin m, r (φ k).1) * (∏ k : Fin m, s (φ k).2) := by
  rw [dysonBesselTerm_def]
  have hpow : ∀ U : DysonUnitaryGroup βtilde d,
      ((βtilde.gamma2 : ℂ)⁻¹ * besselRawTrace βtilde U r s) ^ m =
        ∑ φ : Fin m → Fin d × Fin d,
          (∏ k : Fin m, ((βtilde.gamma2 : ℂ)⁻¹ * traceWeight βtilde U (φ k).1 (φ k).2)) *
            ((∏ k : Fin m, r (φ k).1) * (∏ k : Fin m, s (φ k).2)) := fun U ↦ by
    have htr : (βtilde.gamma2 : ℂ)⁻¹ * besselRawTrace βtilde U r s =
        ∑ p : Fin d × Fin d,
          ((βtilde.gamma2 : ℂ)⁻¹ * traceWeight βtilde U p.1 p.2) * r p.1 * s p.2 := by
      rw [besselRawTrace_eq_sum_weight, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [htr, sum_pow_eq_sum_pi]
    refine Finset.sum_congr rfl fun φ _ ↦ by simp_rw [Finset.prod_mul_distrib]; ring
  change ((m.factorial : ℂ))⁻¹ * ∫ U, ((βtilde.gamma2 : ℂ)⁻¹ * besselRawTrace βtilde U r s) ^ m
      ∂(dysonUnitaryHaarMeasure βtilde d) = _
  simp_rw [hpow]
  have hint := (integral_finset_sum_complex (μ := dysonUnitaryHaarMeasure βtilde d)
    (Finset.univ : Finset (Fin m → Fin d × Fin d))
    (fun φ U ↦ (∏ k : Fin m, ((βtilde.gamma2 : ℂ)⁻¹ * traceWeight βtilde U (φ k).1 (φ k).2)) *
      ((∏ k : Fin m, r (φ k).1) * (∏ k : Fin m, s (φ k).2)))
    fun φ _ ↦ ((continuous_finsetProd Finset.univ fun k _ ↦
        continuous_const.mul (continuous_traceWeight βtilde (φ k).1 (φ k).2)).mul
      continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  rw [hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ by rw [integral_mul_const, besselMonomialCoeff]; ring

private lemma hasSum_cexp_inv_factorial (z : ℂ) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℂ))⁻¹ * z ^ m) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp (𝔸 :=
    ℂ) z).congr_fun fun m ↦ (div_eq_inv_mul _ _).symm

private lemma gamma1_mul_dysonBesselTerm_eq_integral (β : DysonIndex) (d m : ℕ)
    (r s : Fin d → ℂ) :
    (Complex.I * (β.gamma1 : ℂ)) ^ m * dysonBesselTerm β.dual d m r s =
      ∫ U : DysonUnitaryGroup β.dual d,
        ((m.factorial : ℂ))⁻¹ * (Complex.I * besselRawTrace β.dual U r s) ^ m
        ∂(dysonUnitaryHaarMeasure β.dual d) := by
  rw [dysonBesselTerm_def]
  have hγ : (β.gamma1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt β.gamma1_pos)
  rw [← mul_assoc, mul_comm ((Complex.I * (β.gamma1 : ℂ)) ^ m) ((m.factorial : ℂ))⁻¹, mul_assoc,
    ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_)
  change ((m.factorial : ℂ))⁻¹ * ((Complex.I * (β.gamma1 : ℂ)) ^ m *
      ((β.dual.gamma2 : ℂ)⁻¹ * besselRawTrace β.dual U r s) ^ m) =
    ((m.factorial : ℂ))⁻¹ * (Complex.I * besselRawTrace β.dual U r s) ^ m
  rw [β.gamma2_dual, ← mul_pow]; congr 2; field_simp [hγ]

/-- Power-series expansion of `matrixBessel` in terms of its homogeneous Taylor terms
`dysonBesselTerm`. -/
theorem hasSum_dysonBesselTerm_matrixBessel (β : DysonIndex) (d : ℕ) (r s : Fin d → ℂ) :
    HasSum (fun m : ℕ ↦ (Complex.I * (β.gamma1 : ℂ)) ^ m * dysonBesselTerm β.dual d m r s)
      (matrixBessel β.dual d r s) := by
  let μ := dysonUnitaryHaarMeasure β.dual d
  let F : ℕ → DysonUnitaryGroup β.dual d → ℂ := fun m U ↦
    ((m.factorial : ℂ))⁻¹ * (Complex.I * besselRawTrace β.dual U r s) ^ m
  have htr_cont : Continuous (fun U : DysonUnitaryGroup β.dual d ↦ besselRawTrace β.dual U r s)
    := by
    simp_rw [besselRawTrace_eq_sum_weight]
    exact continuous_finsetSum _ fun n _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_traceWeight β.dual n j).mul continuous_const).mul continuous_const
  obtain ⟨C₀, hC₀⟩ := isCompact_univ.exists_bound_of_continuousOn htr_cont.continuousOn
  let C : ℝ := max C₀ 0
  have hF_int : ∀ m, Integrable (F m) μ := fun m ↦
    (continuous_const.mul ((continuous_const.mul htr_cont).pow m)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_norm : Summable (fun m : ℕ ↦ ∫ U, ‖F m U‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun U ↦ norm_nonneg _)
      (fun m ↦ ?_) (Real.summable_pow_div_factorial C)
    calc ∫ U, ‖F m U‖ ∂μ ≤ ∫ _U, C ^ m / (m.factorial : ℝ) ∂μ :=
          integral_mono (hF_int m).norm (integrable_const _) fun U ↦ by
            dsimp only [F]
            rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_I,
              one_mul, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
              ((hC₀ U (Set.mem_univ U)).trans (le_max_left _ _)) m) (Nat.cast_nonneg _)
      _ = C ^ m / (m.factorial : ℝ) := by simp [μ]
  have hsum_int : Summable (fun m : ℕ ↦ ∫ U, F m U ∂μ) :=
    Summable.of_norm_bounded hsum_norm fun m ↦ norm_integral_le_integral_norm (F m)
  have htsum : ∑' m, ∫ U, F m U ∂μ = matrixBessel β.dual d r s := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm, matrixBessel_def]
    exact integral_congr_ae (ae_of_all _ fun U ↦ (hasSum_cexp_inv_factorial _).tsum_eq)
  exact (htsum ▸ hsum_int.hasSum).congr_fun fun m ↦
    gamma1_mul_dysonBesselTerm_eq_integral β d m r s

/-! ### Section 4: Termwise Differentiation Under the Haar Integral -/

private def traceLinearCoeff (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (s : Fin d → ℂ) (n : Fin d) : ℂ :=
  Complex.I * ∑ j : Fin d, traceWeight βtilde U n j * s j

private lemma continuous_traceLinearCoeff (βtilde : DysonIndex) {d : ℕ}
    (s : Fin d → ℂ) (n : Fin d) :
    Continuous (fun U : DysonUnitaryGroup βtilde d ↦ traceLinearCoeff βtilde U s n) :=
  continuous_const.mul (continuous_finsetSum _ fun j _ ↦
    (continuous_traceWeight βtilde n j).mul continuous_const)

private lemma I_mul_besselRawTrace_eq_sum (βtilde : DysonIndex) {d : ℕ}
    (U : DysonUnitaryGroup βtilde d) (x s : Fin d → ℂ) :
    Complex.I * besselRawTrace βtilde U x s =
      ∑ n : Fin d, x n * traceLinearCoeff βtilde U s n := by
  rw [besselRawTrace_eq_sum_weight, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [traceLinearCoeff, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private def rowDerivCoeff (k : ℕ) (z w : ℂ) : ℂ := z ^ k * w

private def rowConstCoeff (β : DysonIndex) (k : ℕ) (z : ℂ) : ℂ :=
  match k with
  | 0 => 0
  | k + 1 => ((k + 1 : ℕ) : ℂ) * (2 / (β : ℂ)) * z ^ k

private def rowFactor (β : DysonIndex) (k : ℕ) (z w : ℂ) : ℂ :=
  rowDerivCoeff k z w + rowConstCoeff β k z

private def shiftedExpTerm (m q : ℕ) (z : ℂ) : ℂ :=
  if q ≤ m then (((m - q).factorial : ℂ))⁻¹ * z ^ (m - q) else 0

private lemma sekiguchiSmoothRowOp_eq_add (β : DysonIndex) {d : ℕ} (n : Fin d) (k : ℕ)
    (g : (Fin d → ℝ) → ℂ) (r : Fin d → ℝ) :
    sekiguchiSmoothRowOp β n k g r =
      (r n : ℂ) ^ k * fderiv ℝ g r (Pi.single n 1) + rowConstCoeff β k (r n : ℂ) * g r := by
  cases k <;> simp [sekiguchiSmoothRowOp_def, rowConstCoeff]

private def HasJointContFDeriv {Ω : Type*} [TopologicalSpace Ω] {d : ℕ}
    (F : Ω → (Fin d → ℝ) → ℂ) : Prop :=
  Continuous (Function.uncurry F) ∧
  ∃ F' : Ω → (Fin d → ℝ) → ((Fin d → ℝ) →L[ℝ] ℂ),
    Continuous (Function.uncurry F') ∧ ∀ ω x, HasFDerivAt (F ω) (F' ω x) x

private lemma hasJointContFDeriv_const_x {Ω : Type*} [TopologicalSpace Ω] {d : ℕ}
    (c : Ω → ℂ) (hc : Continuous c) : HasJointContFDeriv (d := d) (fun ω _ ↦ c ω) :=
  ⟨hc.comp continuous_fst, fun _ _ ↦ 0, continuous_const, fun ω x ↦ hasFDerivAt_const (c ω) x⟩

private lemma hasJointContFDeriv_coord {Ω : Type*} [TopologicalSpace Ω] {d : ℕ} (n : Fin d) :
    HasJointContFDeriv (Ω := Ω) (fun _ (x : Fin d → ℝ) ↦ (x n : ℂ)) :=
  ⟨Complex.continuous_ofReal.comp ((continuous_apply n).comp continuous_snd),
   fun _ _ ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) n),
   continuous_const, fun _ x ↦ Complex.ofRealCLM.hasFDerivAt.comp x
     (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) n).hasFDerivAt⟩

private lemma hasJointContFDeriv_add {Ω : Type*} [TopologicalSpace Ω] {d : ℕ}
    {F G : Ω → (Fin d → ℝ) → ℂ} (hF : HasJointContFDeriv F) (hG : HasJointContFDeriv G) :
    HasJointContFDeriv (fun ω x ↦ F ω x + G ω x) := by
  rcases hF with ⟨hFc, F', hF'c, hFd⟩; rcases hG with ⟨hGc, G', hG'c, hGd⟩
  exact ⟨hFc.add hGc, fun ω x ↦ F' ω x + G' ω x, hF'c.add hG'c, fun ω x ↦ (hFd ω x).add (hGd ω x)⟩

private lemma hasJointContFDeriv_mul {Ω : Type*} [TopologicalSpace Ω] {d : ℕ}
    {F G : Ω → (Fin d → ℝ) → ℂ} (hF : HasJointContFDeriv F) (hG : HasJointContFDeriv G) :
    HasJointContFDeriv (fun ω x ↦ F ω x * G ω x) := by
  rcases hF with ⟨hFc, F', hF'c, hFd⟩; rcases hG with ⟨hGc, G', hG'c, hGd⟩
  exact ⟨hFc.mul hGc, fun ω x ↦ F ω x • G' ω x + G ω x • F' ω x,
    (hFc.smul hG'c).add (hGc.smul hF'c), fun ω x ↦ (hFd ω x).mul (hGd ω x)⟩

private lemma hasJointContFDeriv_pow {Ω : Type*} [TopologicalSpace Ω] {d : ℕ}
    {F : Ω → (Fin d → ℝ) → ℂ} (hF : HasJointContFDeriv F) :
    ∀ k : ℕ, HasJointContFDeriv (fun ω x ↦ F ω x ^ k)
  | 0 => by simpa only [pow_zero] using
      hasJointContFDeriv_const_x (d := d) (fun _ : Ω ↦ (1 : ℂ)) continuous_const
  | k + 1 => by simpa only [pow_succ] using hasJointContFDeriv_mul (hasJointContFDeriv_pow hF k) hF

private lemma hasJointContFDeriv_cexp {Ω : Type*} [TopologicalSpace Ω] {d : ℕ}
    {F : Ω → (Fin d → ℝ) → ℂ} (hF : HasJointContFDeriv F) :
    HasJointContFDeriv (fun ω x ↦ Complex.exp (F ω x)) := by
  rcases hF with ⟨hFc, F', hF'c, hFd⟩
  exact ⟨Complex.continuous_exp.comp hFc, fun ω x ↦ Complex.exp (F ω x) • F' ω x,
    (Complex.continuous_exp.comp hFc).smul hF'c, fun ω x ↦ (hFd ω x).cexp⟩

private lemma hasJointContFDeriv_sum {Ω ι : Type*} [TopologicalSpace Ω] {d : ℕ}
    (s : Finset ι) (F : ι → Ω → (Fin d → ℝ) → ℂ) (hF : ∀ i ∈ s, HasJointContFDeriv (F i)) :
    HasJointContFDeriv (fun ω x ↦ ∑ i ∈ s, F i ω x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      hasJointContFDeriv_const_x (d := d) (fun _ : Ω ↦ (0 : ℂ)) continuous_const
  | insert a s ha ih =>
    rw [show (fun ω x ↦ ∑ i ∈ insert a s, F i ω x) = fun ω x ↦ F a ω x + ∑ i ∈ s, F i ω x from
      funext fun _ ↦ funext fun _ ↦ Finset.sum_insert ha]
    exact hasJointContFDeriv_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma hasJointContFDeriv_prod {Ω ι : Type*} [TopologicalSpace Ω] {d : ℕ}
    (s : Finset ι) (F : ι → Ω → (Fin d → ℝ) → ℂ) (hF : ∀ i ∈ s, HasJointContFDeriv (F i)) :
    HasJointContFDeriv (fun ω x ↦ ∏ i ∈ s, F i ω x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using
      hasJointContFDeriv_const_x (d := d) (fun _ : Ω ↦ (1 : ℂ)) continuous_const
  | insert a s ha ih =>
    rw [show (fun ω x ↦ ∏ i ∈ insert a s, F i ω x) = fun ω x ↦ F a ω x * ∏ i ∈ s, F i ω x from
      funext fun _ ↦ funext fun _ ↦ Finset.prod_insert ha]
    exact hasJointContFDeriv_mul (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

private lemma sekiguchiSmoothRowOp_integral_of_hasJointContFDeriv {Ω : Type*} [TopologicalSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (β : DysonIndex) {d : ℕ} (n : Fin d) (k : ℕ)
    {F : Ω → (Fin d → ℝ) → ℂ} (hF : HasJointContFDeriv F) (r : Fin d → ℝ) :
    sekiguchiSmoothRowOp β n k (fun x ↦ ∫ ω, F ω x ∂μ) r =
      ∫ ω, sekiguchiSmoothRowOp β n k (F ω) r ∂μ := by
  rcases hF with ⟨hFc, F', hF'c, hFd⟩
  obtain ⟨B, hB⟩ := (isCompact_univ.prod (isCompact_closedBall r 1)).exists_bound_of_continuousOn
    hF'c.continuousOn
  have hF_int : ∀ x, Integrable (fun ω ↦ F ω x) μ := fun x ↦
    (hFc.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hF'_int : Integrable (fun ω ↦ F' ω r) μ :=
    (hF'c.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhas : HasFDerivAt (fun x ↦ ∫ ω, F ω x ∂μ) (∫ ω, F' ω r ∂μ) r :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds r zero_lt_one)
      (Eventually.of_forall fun x ↦ (hF_int x).aestronglyMeasurable) (hF_int r)
      hF'_int.aestronglyMeasurable
      (ae_of_all _ fun ω x hx ↦ hB (ω, x) ⟨Set.mem_univ ω, Metric.ball_subset_closedBall hx⟩)
      (integrable_const B) (ae_of_all _ fun ω x _ ↦ hFd ω x)
  let ev : ((Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Pi.single n (1 : ℝ))
  have hderiv : fderiv ℝ (fun x ↦ ∫ ω, F ω x ∂μ) r (Pi.single n 1) =
      ∫ ω, fderiv ℝ (F ω) r (Pi.single n 1) ∂μ := by
    rw [hhas.fderiv]; change ev (∫ ω, F' ω r ∂μ) = _; rw [← ev.integral_comp_comm hF'_int]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [(hFd ω r).fderiv]; rfl)
  have hderiv_int : Integrable (fun ω ↦ fderiv ℝ (F ω) r (Pi.single n 1)) μ := by
    rw [show (fun ω ↦ fderiv ℝ (F ω) r (Pi.single n 1)) = fun ω ↦ ev (F' ω r) from
      funext fun ω ↦ by rw [(hFd ω r).fderiv]; rfl]
    exact ev.integrable_comp hF'_int
  rw [sekiguchiSmoothRowOp_eq_add, hderiv, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hderiv_int.const_mul _) ((hF_int r).const_mul _)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (sekiguchiSmoothRowOp_eq_add β n k (F ω) r).symm)

private lemma hasFDerivAt_linear_sum {d : ℕ} (a : Fin d → ℂ) (x : Fin d → ℝ) :
    HasFDerivAt (fun y : Fin d → ℝ ↦ ∑ j : Fin d, (y j : ℂ) * a j)
      (∑ j : Fin d, a j • (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))) x := by
  simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
    (show HasFDerivAt (fun y : Fin d → ℝ ↦ (y j : ℂ)) _ x from
      Complex.ofRealCLM.hasFDerivAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt).mul_const (a j)

private lemma fderiv_prod_not_mem {d : ℕ} (s : Finset (Fin d)) (n : Fin d) (hn : n ∉ s)
    (g : Fin d → ℝ → ℂ) (hg : ∀ j ∈ s, Differentiable ℝ (g j)) (r : Fin d → ℝ) :
    HasFDerivAt (fun x : Fin d → ℝ ↦ ∏ j ∈ s, g j (x j))
      (fderiv ℝ (fun x : Fin d → ℝ ↦ ∏ j ∈ s, g j (x j)) r) r ∧
    fderiv ℝ (fun x : Fin d → ℝ ↦ ∏ j ∈ s, g j (x j)) r (Pi.single n 1) = 0 := by
  have hdiff : DifferentiableAt ℝ (fun x : Fin d → ℝ ↦ ∏ j ∈ s, g j (x j)) r := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat iht =>
      rw [show (fun x : Fin d → ℝ ↦ ∏ j ∈ insert a t, g j (x j)) =
          fun x ↦ g a (x a) * ∏ j ∈ t, g j (x j) from funext fun _ ↦ Finset.prod_insert hat]
      exact ((hg a (Finset.mem_insert_self a t)).differentiableAt.comp r
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) a).differentiableAt).mul
        (iht (fun h ↦ hn (Finset.mem_insert_of_mem h))
          fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
  refine ⟨hdiff.hasFDerivAt, ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ (∏ j ∈ s, g j (Function.update r n t j))) 0 (r n) := by
    rw [show (fun t : ℝ ↦ ∏ j ∈ s, g j (Function.update r n t j)) = fun _ ↦ ∏ j ∈ s, g j (r j)
      from funext fun _ ↦ Finset.prod_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (show j ≠ n from fun h ↦ hn (h ▸ hj))]]
    exact hasDerivAt_const (r n) _
  have hupd : HasDerivAt (fun t : ℝ ↦ Function.update r n t) (Pi.single n 1) (r n) := by
    rw [show (fun t : ℝ ↦ Function.update r n t) = fun t ↦ r + (t - r n) • Pi.single n (1 : ℝ) by
      ext t j; by_cases hjn : j = n
      · subst hjn; simp
      · simp [Function.update_of_ne hjn, Pi.single_eq_of_ne hjn]]
    have h1 : HasDerivAt (fun t : ℝ ↦ t - r n) 1 (r n) := (hasDerivAt_id (r n)).sub_const (r n)
    simpa using (h1.smul_const (Pi.single n (1 : ℝ))).const_add r
  have hdiff' : HasFDerivAt (fun x : Fin d → ℝ ↦ ∏ j ∈ s, g j (x j))
      (fderiv ℝ (fun x : Fin d → ℝ ↦ ∏ j ∈ s, g j (x j)) r) (Function.update r n (r n)) := by
    simpa [Function.update_eq_self] using hdiff.hasFDerivAt
  exact (hdiff'.comp_hasDerivAt (r n) hupd).unique hline

private lemma hasDerivAt_shiftedExpTerm (m q : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ shiftedExpTerm m q w) (shiftedExpTerm m (q + 1) z) z := by
  by_cases h1 : q + 1 ≤ m
  · have h0 : q ≤ m := Nat.le_of_succ_le h1
    have hsub : m - q = (m - (q + 1)) + 1 := by omega
    rw [show (fun w : ℂ ↦ shiftedExpTerm m q w) = fun w ↦ (((m - q).factorial : ℂ))⁻¹ * w ^ (m - q)
      from funext fun w ↦ by simp [shiftedExpTerm, h0],
      shiftedExpTerm, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    have hpow : HasDerivAt (fun w : ℂ ↦ (((m - q).factorial : ℂ))⁻¹ * w ^ (m - q))
        ((((m - q).factorial : ℂ))⁻¹ * (((m - q : ℕ) : ℂ) * z ^ (m - q - 1) * 1)) z :=
      ((hasDerivAt_id z).pow (m - q)).const_mul (((m - q).factorial : ℂ))⁻¹
    convert hpow using 1
    rw [hsub, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_one]
    have hne : ((m - (q + 1) + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    field_simp [hne]
  · rw [shiftedExpTerm, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    by_cases h0 : q ≤ m
    · rw [show (fun w : ℂ ↦ shiftedExpTerm m q w) = fun _ ↦ 1 from
        funext fun w ↦ by simp [shiftedExpTerm, h0, show m - q = 0 by omega]]
      exact hasDerivAt_const z 1
    · rw [show (fun w : ℂ ↦ shiftedExpTerm m q w) = fun _ ↦ 0 from
        funext fun w ↦ by simp [shiftedExpTerm, h0]]
      exact hasDerivAt_const z 0

private lemma hasFDerivAt_shiftedExpTerm_linear {d : ℕ} (a : Fin d → ℂ) (m q : ℕ) (r : Fin d → ℝ) :
    HasFDerivAt (fun x : Fin d → ℝ ↦ shiftedExpTerm m q (∑ j : Fin d, (x j : ℂ) * a j))
      (shiftedExpTerm m (q + 1) (∑ j : Fin d, (r j : ℂ) * a j) •
        (∑ j : Fin d, a j • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j)))) r := by
  have h3 := ((hasDerivAt_shiftedExpTerm m q _).hasFDerivAt.restrictScalars ℝ).comp r
    (hasFDerivAt_linear_sum a r)
  have heq : shiftedExpTerm m (q + 1) (∑ j : Fin d, (r j : ℂ) * a j) •
      (∑ j : Fin d, a j • (Complex.ofRealCLM.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))) =
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (shiftedExpTerm m (q + 1) (∑ j : Fin d, (r j : ℂ) * a j))).restrictScalars ℝ).comp
        (∑ j : Fin d, a j • (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))) := by
    ext v
    change shiftedExpTerm m (q + 1) (∑ j : Fin d, (r j : ℂ) * a j) * _ =
      _ * shiftedExpTerm m (q + 1) (∑ j : Fin d, (r j : ℂ) * a j)
    simp only [LinearMap.id_apply]; ring
  rw [heq]; exact h3

private def expFoldIntegrand (β : DysonIndex) {d : ℕ} (k : Fin d → ℕ) (L : List (Fin d))
    (a : DysonUnitaryGroup β.dual d → Fin d → ℂ)
    (U : DysonUnitaryGroup β.dual d) (x : Fin d → ℝ) : ℂ :=
  (∏ j ∈ L.toFinset, rowFactor β (k j) (x j : ℂ) (a U j)) *
    Complex.exp (∑ j : Fin d, (x j : ℂ) * a U j)

private def termFoldIntegrand (β : DysonIndex) {d : ℕ} (k : Fin d → ℕ) (L : List (Fin d))
    (a : DysonUnitaryGroup β.dual d → Fin d → ℂ) (m : ℕ)
    (U : DysonUnitaryGroup β.dual d) (x : Fin d → ℝ) : ℂ :=
  ∑ A ∈ L.toFinset.powerset,
    (∏ j ∈ A, rowDerivCoeff (k j) (x j : ℂ) (a U j)) *
      (∏ j ∈ L.toFinset \ A, rowConstCoeff β (k j) (x j : ℂ)) *
      shiftedExpTerm m A.card (∑ j : Fin d, (x j : ℂ) * a U j)

private lemma hasJointContFDeriv_rowConstCoeff {Ω : Type*} [TopologicalSpace Ω] {d : ℕ}
    (β : DysonIndex) (j : Fin d) (k : ℕ) :
    HasJointContFDeriv (Ω := Ω) (fun _ (x : Fin d → ℝ) ↦ rowConstCoeff β k (x j : ℂ)) := by
  cases k with
  | zero =>
    simpa [rowConstCoeff] using hasJointContFDeriv_const_x (d := d) (fun _ : Ω ↦ (0 : ℂ))
      continuous_const
  | succ k =>
    simpa [rowConstCoeff] using hasJointContFDeriv_mul
      (hasJointContFDeriv_const_x (d := d)
        (fun _ : Ω ↦ ((k + 1 : ℕ) : ℂ) * (2 / (β : ℂ))) continuous_const)
      (hasJointContFDeriv_pow (hasJointContFDeriv_coord j) k)

private lemma hasJointContFDeriv_expFoldIntegrand (β : DysonIndex) {d : ℕ} (k : Fin d → ℕ)
    (L : List (Fin d)) (a : DysonUnitaryGroup β.dual d → Fin d → ℂ)
    (ha : ∀ j, Continuous (fun U ↦ a U j)) : HasJointContFDeriv (expFoldIntegrand β k L a) :=
  hasJointContFDeriv_mul
    (hasJointContFDeriv_prod L.toFinset _ fun j _ ↦
      hasJointContFDeriv_add
        (hasJointContFDeriv_mul (hasJointContFDeriv_pow (hasJointContFDeriv_coord j) (k j))
          (hasJointContFDeriv_const_x (fun U ↦ a U j) (ha j)))
        (hasJointContFDeriv_rowConstCoeff β j (k j)))
    (hasJointContFDeriv_cexp (hasJointContFDeriv_sum Finset.univ _ fun j _ ↦
      hasJointContFDeriv_mul (hasJointContFDeriv_coord j)
        (hasJointContFDeriv_const_x (fun U ↦ a U j) (ha j))))

private lemma hasJointContFDeriv_termFoldIntegrand (β : DysonIndex) {d : ℕ} (k : Fin d → ℕ)
    (L : List (Fin d)) (a : DysonUnitaryGroup β.dual d → Fin d → ℂ)
    (ha : ∀ j, Continuous (fun U ↦ a U j)) (m : ℕ) :
    HasJointContFDeriv (termFoldIntegrand β k L a m) := by
  refine hasJointContFDeriv_sum L.toFinset.powerset _ fun A _ ↦
    hasJointContFDeriv_mul (hasJointContFDeriv_mul
      (hasJointContFDeriv_prod A _ fun j _ ↦
        hasJointContFDeriv_mul (hasJointContFDeriv_pow (hasJointContFDeriv_coord j) (k j))
          (hasJointContFDeriv_const_x (fun U ↦ a U j) (ha j)))
      (hasJointContFDeriv_prod (L.toFinset \ A) _ fun j _ ↦
        hasJointContFDeriv_rowConstCoeff β j (k j))) ?_
  by_cases hA : A.card ≤ m
  · rw [show (fun U (x : Fin d → ℝ) ↦
        shiftedExpTerm m A.card (∑ j : Fin d, (x j : ℂ) * a U j)) =
        fun U x ↦ (((m - A.card).factorial : ℂ))⁻¹ *
          (∑ j : Fin d, (x j : ℂ) * a U j) ^ (m - A.card) from
      funext fun U ↦ funext fun x ↦ by simp [shiftedExpTerm, hA]]
    exact hasJointContFDeriv_mul (hasJointContFDeriv_const_x _ continuous_const)
      (hasJointContFDeriv_pow (hasJointContFDeriv_sum Finset.univ _ fun j _ ↦
        hasJointContFDeriv_mul (hasJointContFDeriv_coord j)
          (hasJointContFDeriv_const_x (fun U ↦ a U j) (ha j))) _)
  · rw [show (fun U (x : Fin d → ℝ) ↦
        shiftedExpTerm m A.card (∑ j : Fin d, (x j : ℂ) * a U j)) = fun _ _ ↦ 0 from
      funext fun U ↦ funext fun x ↦ by simp [shiftedExpTerm, hA]]
    exact hasJointContFDeriv_const_x _ continuous_const

private lemma differentiable_rowConstCoeff (β : DysonIndex) (k : ℕ) :
    Differentiable ℝ (fun t : ℝ ↦ rowConstCoeff β k (t : ℂ)) := by
  cases k with
  | zero => exact differentiable_const 0
  | succ q => exact ((Complex.ofRealCLM.differentiable.pow q).const_mul _)

private lemma sekiguchiSmoothRowOp_expFoldIntegrand (β : DysonIndex) {d : ℕ} (k : Fin d → ℕ)
    (n : Fin d) (L : List (Fin d)) (hn : n ∉ L)
    (a : DysonUnitaryGroup β.dual d → Fin d → ℂ)
    (U : DysonUnitaryGroup β.dual d) (r : Fin d → ℝ) :
    sekiguchiSmoothRowOp β n (k n) (expFoldIntegrand β k L a U) r =
      expFoldIntegrand β k (n :: L) a U r := by
  have hn' : n ∉ L.toFinset := by simpa using hn
  have hP := fderiv_prod_not_mem L.toFinset n hn'
    (fun j t ↦ rowFactor β (k j) (t : ℂ) (a U j))
    (fun j _ ↦ ((Complex.ofRealCLM.differentiable.pow (k j)).mul_const (a U j)).add
      (differentiable_rowConstCoeff β (k j))) r
  have hE := (hasFDerivAt_linear_sum (a U) r).cexp
  have hmul : HasFDerivAt (expFoldIntegrand β k L a U) _ r := hP.1.mul hE
  rw [sekiguchiSmoothRowOp_eq_add, hmul.fderiv]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, hP.2, mul_zero, add_zero]
  rw [sum_single_eval]
  simp only [expFoldIntegrand, List.toFinset_cons, Finset.prod_insert hn', rowFactor, rowDerivCoeff]
  ring

private lemma sekiguchiSmoothRowOp_termFoldIntegrand (β : DysonIndex) {d : ℕ} (k : Fin d → ℕ)
    (n : Fin d) (L : List (Fin d)) (hn : n ∉ L)
    (a : DysonUnitaryGroup β.dual d → Fin d → ℂ) (m : ℕ)
    (U : DysonUnitaryGroup β.dual d) (r : Fin d → ℝ) :
    sekiguchiSmoothRowOp β n (k n) (termFoldIntegrand β k L a m U) r =
      termFoldIntegrand β k (n :: L) a m U r := by
  have hn' : n ∉ L.toFinset := by simpa using hn
  let P_term (A : Finset (Fin d)) (x : Fin d → ℝ) : ℂ :=
    (∏ j ∈ A, rowDerivCoeff (k j) (x j : ℂ) (a U j)) *
      (∏ j ∈ L.toFinset \ A, rowConstCoeff β (k j) (x j : ℂ))
  let T_term (A : Finset (Fin d)) (x : Fin d → ℝ) : ℂ :=
    P_term A x * shiftedExpTerm m A.card (∑ j : Fin d, (x j : ℂ) * a U j)
  have hT_diff : ∀ A ∈ L.toFinset.powerset, DifferentiableAt ℝ (T_term A) r ∧
      fderiv ℝ (T_term A) r (Pi.single n 1) =
        P_term A r * a U n * shiftedExpTerm m (A.card + 1) (∑ j : Fin d, (r j : ℂ) * a U j) := by
    intro A hA
    have hP1 := fderiv_prod_not_mem A n (fun h ↦ hn' (Finset.mem_powerset.mp hA h))
      (fun j t ↦ rowDerivCoeff (k j) (t : ℂ) (a U j))
      (fun j _ ↦ (Complex.ofRealCLM.differentiable.pow (k j)).mul_const (a U j)) r
    have hP2 := fderiv_prod_not_mem (L.toFinset \ A) n (fun h ↦ hn' (Finset.mem_sdiff.mp h).1)
      (fun j t ↦ rowConstCoeff β (k j) (t : ℂ)) (fun j _ ↦ differentiable_rowConstCoeff β (k j)) r
    have hP : HasFDerivAt (P_term A) _ r := hP1.1.mul hP2.1
    have hT : HasFDerivAt (T_term A) _ r := hP.mul
      (hasFDerivAt_shiftedExpTerm_linear (a U) m A.card r)
    refine ⟨hT.differentiableAt, ?_⟩
    rw [hT.fderiv]
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul, hP1.2, hP2.2,
      mul_zero, add_zero]
    rw [sum_single_eval]; ring
  have hsum_fderiv : fderiv ℝ (termFoldIntegrand β k L a m U) r (Pi.single n 1) =
      ∑ A ∈ L.toFinset.powerset,
        P_term A r * a U n * shiftedExpTerm m (A.card + 1) (∑ j : Fin d, (r j : ℂ) * a U j) := by
    rw [show termFoldIntegrand β k L a m U = fun x ↦ ∑ A ∈ L.toFinset.powerset, T_term A x from rfl,
      (HasFDerivAt.fun_sum fun A hA ↦ (hT_diff A hA).1.hasFDerivAt).fderiv]
    simp only [sum_apply]; exact Finset.sum_congr rfl fun A hA ↦ (hT_diff A hA).2
  rw [sekiguchiSmoothRowOp_eq_add, hsum_fderiv]
  change (r n : ℂ) ^ k n * (∑ A ∈ L.toFinset.powerset,
        P_term A r * a U n * shiftedExpTerm m (A.card + 1) (∑ j : Fin d, (r j : ℂ) * a U j)) +
      rowConstCoeff β (k n) (r n : ℂ) * (∑ A ∈ L.toFinset.powerset, T_term A r) =
    termFoldIntegrand β k (n :: L) a m U r
  rw [termFoldIntegrand, List.toFinset_cons, Finset.powerset_insert]
  have hdisj : Disjoint L.toFinset.powerset (L.toFinset.powerset.image (insert n)) := by
    rw [Finset.disjoint_left]; intro A hA1 hA2
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hA2
    exact hn' (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self n B))
  rw [Finset.sum_union hdisj, add_comm (∑ A ∈ L.toFinset.powerset, _)]
  congr 1
  · rw [Finset.sum_image]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hnA : n ∉ A := fun h ↦ hn' (Finset.mem_powerset.mp hA h)
      have hsdiff : insert n L.toFinset \ insert n A = L.toFinset \ A := by
        ext j; by_cases hjn : j = n <;> simp [hjn, hn']
      rw [Finset.prod_insert hnA, Finset.card_insert_of_notMem hnA, hsdiff]
      dsimp only [P_term, rowDerivCoeff]; ring
    · intro A hA B hB hab
      have hnA : n ∉ A := fun h ↦ hn' (Finset.mem_powerset.mp hA h)
      have hnB : n ∉ B := fun h ↦ hn' (Finset.mem_powerset.mp hB h)
      ext j; by_cases hjn : j = n
      · subst hjn; simp [hnA, hnB]
      · simpa [Finset.mem_insert, hjn] using Finset.ext_iff.mp hab j
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hnA : n ∉ A := fun h ↦ hn' (Finset.mem_powerset.mp hA h)
    have hsdiff : insert n L.toFinset \ A = insert n (L.toFinset \ A) := by
      ext j; by_cases hjn : j = n <;> simp [hjn, hnA]
    rw [hsdiff, Finset.prod_insert (fun h ↦ hn' (Finset.mem_sdiff.mp h).1)]
    dsimp only [T_term, P_term]; ring

private lemma foldr_sekiguchiSmoothRowOp_integral (β : DysonIndex) {d : ℕ}
    (k : Fin d → ℕ) (f : (Fin d → ℝ) → ℂ)
    (G : List (Fin d) → DysonUnitaryGroup β.dual d → (Fin d → ℝ) → ℂ)
    (h0 : ∀ x, f x = ∫ U, G [] U x ∂(dysonUnitaryHaarMeasure β.dual d))
    (hJ : ∀ L, HasJointContFDeriv (G L))
    (hstep : ∀ n L, n ∉ L → ∀ U x, sekiguchiSmoothRowOp β n (k n) (G L U) x = G (n :: L) U x)
    (L : List (Fin d)) (hL : L.Nodup) :
    L.foldr (fun n g ↦ sekiguchiSmoothRowOp β n (k n) g) f =
      fun x : Fin d → ℝ ↦ ∫ U, G L U x ∂(dysonUnitaryHaarMeasure β.dual d) := by
  induction L with
  | nil => exact funext h0
  | cons n L ih =>
    rw [List.nodup_cons] at hL; rw [List.foldr_cons, ih hL.2]; ext x
    rw [sekiguchiSmoothRowOp_integral_of_hasJointContFDeriv (dysonUnitaryHaarMeasure β.dual d) β n
      (k n) (hJ L) x]
    exact integral_congr_ae (ae_of_all _ fun U ↦ hstep n L hL.1 U x)

private def besselTermXPoly (βtilde : DysonIndex) (d m : ℕ) (s : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ :=
  ∑ φ : Fin m → Fin d × Fin d,
    (besselMonomialCoeff βtilde d m φ * ∏ k : Fin m, s (φ k).2) •
      (∏ k : Fin m, MvPolynomial.X (φ k).1)

private lemma eval_besselTermXPoly (βtilde : DysonIndex) (d m : ℕ) (x : Fin d → ℝ) (s : Fin d → ℂ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (besselTermXPoly βtilde d m s) =
      dysonBesselTerm βtilde d m (fun i ↦ (x i : ℂ)) s := by
  rw [besselTermXPoly, dysonBesselTerm_eq_sum_monomials, map_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [eval_smul_complex, map_prod]; simp only [MvPolynomial.eval_X]; ring

/-- Termwise differentiation and summation interchange for `sekiguchiSmoothDet` acting on
`matrixBessel`. -/
theorem sekiguchiSmoothDet_matrixBessel_eq_tsum (β : DysonIndex) (d : ℕ)
    (r : Fin d → ℝ) (s : Fin d → ℂ) :
    HasSum (fun m : ℕ ↦ (Complex.I * (β.gamma1 : ℂ)) ^ m *
        sekiguchiSmoothDet β d
          (fun x : Fin d → ℝ ↦ dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) s) r)
      (sekiguchiSmoothDet β d
        (fun x : Fin d → ℝ ↦ matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s) r) := by
  have hcongr : (fun m : ℕ ↦ (Complex.I * (β.gamma1 : ℂ)) ^ m *
        sekiguchiSmoothDet β d
          (fun x : Fin d → ℝ ↦ dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) s) r) =
      fun m : ℕ ↦ sekiguchiSmoothDet β d
        (fun x : Fin d → ℝ ↦
          (Complex.I * (β.gamma1 : ℂ)) ^ m * dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) s)
        r := by
    ext m
    rw [show (fun x : Fin d → ℝ ↦ dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) s) =
        fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) (besselTermXPoly β.dual d m s) from
        funext fun x ↦ (eval_besselTermXPoly β.dual d m x s).symm,
      show (fun x : Fin d → ℝ ↦ (Complex.I * (β.gamma1 : ℂ)) ^ m *
          dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) s) =
        fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ))
          (((Complex.I * (β.gamma1 : ℂ)) ^ m) • besselTermXPoly β.dual d m s) from
        funext fun x ↦ by rw [eval_smul_complex, eval_besselTermXPoly],
      sekiguchiSmoothDet_eval_mvPolynomial_complex, sekiguchiSmoothDet_eval_mvPolynomial_complex,
      map_smul, eval_smul_complex]
  rw [hcongr, sekiguchiSmoothDet_def]; simp_rw [sekiguchiSmoothDet_def]
  refine hasSum_sum fun σ _ ↦ HasSum.mul_left _ ?_
  let k : Fin d → ℕ := fun n ↦ d - 1 - (σ n).1
  let L : List (Fin d) := List.finRange d
  let a := fun U : DysonUnitaryGroup β.dual d ↦ traceLinearCoeff β.dual U s
  let μ := dysonUnitaryHaarMeasure β.dual d
  have ha_cont : ∀ j, Continuous (fun U ↦ a U j) := continuous_traceLinearCoeff β.dual s
  have hL : L.Nodup := List.nodup_finRange d
  have hexp : (L.foldr (fun n g ↦ sekiguchiSmoothRowOp β n (k n) g)
      (fun x : Fin d → ℝ ↦ matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s)) r =
      ∫ U, expFoldIntegrand β k L a U r ∂μ :=
    congrFun (foldr_sekiguchiSmoothRowOp_integral β k _ _
      (fun x ↦ by
        rw [matrixBessel_def]
        exact integral_congr_ae (ae_of_all _ fun U ↦ by
          simp only [expFoldIntegrand, List.toFinset_nil, Finset.prod_empty, one_mul]
          rw [← I_mul_besselRawTrace_eq_sum]; rfl))
      (fun L' ↦ hasJointContFDeriv_expFoldIntegrand β k L' _ ha_cont)
      (fun n L' hn U x ↦ sekiguchiSmoothRowOp_expFoldIntegrand β k n L' hn _ U x) L hL) r
  have hterm : ∀ m, (L.foldr (fun n g ↦ sekiguchiSmoothRowOp β n (k n) g)
      (fun x : Fin d → ℝ ↦ (Complex.I * (β.gamma1 : ℂ)) ^ m *
        dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) s)) r =
      ∫ U, termFoldIntegrand β k L a m U r ∂μ := fun m ↦
    congrFun (foldr_sekiguchiSmoothRowOp_integral β k _ _
      (fun x ↦ by
        rw [gamma1_mul_dysonBesselTerm_eq_integral]
        exact integral_congr_ae (ae_of_all _ fun U ↦ by
          simp only [termFoldIntegrand, List.toFinset_nil, Finset.powerset_empty,
            Finset.sum_singleton, Finset.prod_empty, Finset.sdiff_self, Finset.card_empty, one_mul,
            shiftedExpTerm, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
          dsimp only [a]; rw [← I_mul_besselRawTrace_eq_sum]))
      (fun L' ↦ hasJointContFDeriv_termFoldIntegrand β k L' _ ha_cont m)
      (fun n L' hn U x ↦ sekiguchiSmoothRowOp_termFoldIntegrand β k n L' hn _ m U x) L hL) r
  change HasSum (fun m ↦ (L.foldr (fun n g ↦ sekiguchiSmoothRowOp β n (k n) g)
      (fun x : Fin d → ℝ ↦ (Complex.I * (β.gamma1 : ℂ)) ^ m *
        dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) s)) r)
    ((L.foldr (fun n g ↦ sekiguchiSmoothRowOp β n (k n) g)
      (fun x : Fin d → ℝ ↦ matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s)) r)
  simp_rw [hterm, hexp]
  let F : ℕ → DysonUnitaryGroup β.dual d → ℂ := fun m U ↦ termFoldIntegrand β k L a m U r
  have hF_int : ∀ m, Integrable (F m) μ := fun m ↦
    ((hasJointContFDeriv_termFoldIntegrand β k L a ha_cont m).1.comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨C_S, hC_S⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (ha_cont j)).continuousOn
  let M_S : ℝ := max C_S 0
  have hS_le : ∀ U : DysonUnitaryGroup β.dual d, ‖∑ j : Fin d, (r j : ℂ) * a U j‖ ≤ M_S := fun U ↦
    (hC_S U (Set.mem_univ U)).trans (le_max_left _ _)
  let coeff (A : Finset (Fin d)) (U : DysonUnitaryGroup β.dual d) : ℂ :=
    (∏ j ∈ A, rowDerivCoeff (k j) (r j : ℂ) (a U j)) *
      (∏ j ∈ L.toFinset \ A, rowConstCoeff β (k j) (r j : ℂ))
  have hcoeff_bound : ∀ A : Finset (Fin d), ∃ C ≥ 0, ∀ U, ‖coeff A U‖ ≤ C := fun A ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((continuous_finsetProd A fun j _ ↦ continuous_const.mul (ha_cont j)).mul
        continuous_const).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun U ↦ (hC U (Set.mem_univ U)).trans (le_max_left _ _)⟩
  choose C_A hC_A_nn hC_A_le using hcoeff_bound
  let bound (m : ℕ) : ℝ := ∑ A ∈ L.toFinset.powerset,
    C_A A * (if A.card ≤ m then M_S ^ (m - A.card) / ((m - A.card).factorial : ℝ) else 0)
  have hF_le : ∀ m U, ‖F m U‖ ≤ bound m := fun m U ↦ by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
    rw [norm_mul]
    refine mul_le_mul (hC_A_le A U) ?_ (norm_nonneg _) (hC_A_nn A)
    dsimp only [shiftedExpTerm]; split_ifs with hA
    · rw [norm_mul, norm_inv, Complex.norm_natCast, norm_pow, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hS_le U) _)
        (Nat.cast_nonneg _)
    · simp
  have hsum_norm : Summable (fun m : ℕ ↦ ∫ U, ‖F m U‖ ∂μ) := by
    have hbound_sum : Summable bound :=
      summable_sum (s := L.toFinset.powerset) fun A _ ↦
        ((summable_nat_add_iff A.card).mp
          ((Real.summable_pow_div_factorial M_S).congr fun m ↦ by simp)).mul_left (C_A A)
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun U ↦ norm_nonneg _)
      (fun m ↦ ?_) hbound_sum
    calc ∫ U, ‖F m U‖ ∂μ ≤ ∫ _U, bound m ∂μ :=
          integral_mono (hF_int m).norm (integrable_const _) (hF_le m)
      _ = bound m := by simp [μ]
  have hsum_int : Summable (fun m : ℕ ↦ ∫ U, F m U ∂μ) :=
    Summable.of_norm_bounded hsum_norm fun m ↦ norm_integral_le_integral_norm (F m)
  have hpt : ∀ U, HasSum (fun m ↦ F m U) (expFoldIntegrand β k L a U r) := fun U ↦ by
    have hsh : ∀ q : ℕ, HasSum (fun m : ℕ ↦ shiftedExpTerm m q (∑ j : Fin d, (r j : ℂ) * a U j))
        (Complex.exp (∑ j : Fin d, (r j : ℂ) * a U j)) := fun q ↦ by
      rw [← hasSum_nat_add_iff' q]
      have hz : ∑ i ∈ Finset.range q, shiftedExpTerm i q (∑ j : Fin d, (r j : ℂ) * a U j) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [shiftedExpTerm, Nat.not_le.mpr (Finset.mem_range.mp hi)]
      rw [hz, sub_zero]
      exact (hasSum_cexp_inv_factorial _).congr_fun fun m ↦ by simp [shiftedExpTerm]
    have h1 := hasSum_sum (s := L.toFinset.powerset) fun A _ ↦ (hsh A.card).mul_left (coeff A U)
    have h2 : (∑ A ∈ L.toFinset.powerset,
          coeff A U * Complex.exp (∑ j : Fin d, (r j : ℂ) * a U j)) =
        expFoldIntegrand β k L a U r := by
      rw [← Finset.sum_mul, expFoldIntegrand]; congr 1; simp_rw [rowFactor]; rw [Finset.prod_add]
    exact h2 ▸ h1
  have htsum : ∑' m, ∫ U, F m U ∂μ = ∫ U, expFoldIntegrand β k L a U r ∂μ := by
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hsum_norm]
    exact integral_congr_ae (ae_of_all _ fun U ↦ (hpt U).tsum_eq)
  exact htsum ▸ hsum_int.hasSum

/-! ### Section 5: Polynomial Analytic Continuation in the Spectral Variable -/

private lemma mvPolynomial_eq_zero_of_eval_ofReal {d : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (hP : ∀ s : Fin d → ℝ, MvPolynomial.eval (fun i ↦ (s i : ℂ)) P = 0) : P = 0 := by
  induction d with
  | zero =>
    have h0 := hP Fin.elim0
    rw [MvPolynomial.eq_C_of_isEmpty P] at h0 ⊢
    simp only [MvPolynomial.eval_C] at h0
    rw [h0, map_zero]
  | succ d ih =>
    let Q : Polynomial (MvPolynomial (Fin d) ℂ) := MvPolynomial.finSuccEquiv ℂ d P
    suffices hQ : Q = 0 by
      exact (MvPolynomial.finSuccEquiv ℂ d).injective (by simpa [Q] using hQ)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
    change Q.coeff k = 0
    refine ih (Q.coeff k) fun s' ↦ ?_
    let q : Polynomial ℂ := Q.map (MvPolynomial.eval (fun i ↦ (s' i : ℂ)))
    have hq_eval : ∀ t : ℝ, q.eval (t : ℂ) = 0 := fun t ↦ by
      have h1 : q.eval (t : ℂ) =
          MvPolynomial.eval (Fin.cons (t : ℂ) (fun i ↦ (s' i : ℂ))) P :=
        (MvPolynomial.eval_eq_eval_mv_eval' (s := fun i ↦ (s' i : ℂ)) (y := (t : ℂ)) P).symm
      have h2 : Fin.cons (t : ℂ) (fun i ↦ (s' i : ℂ)) =
          fun i ↦ (((Fin.cons t s' : Fin (d + 1) → ℝ) i : ℝ) : ℂ) := by
        ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [h1, h2]; exact hP (Fin.cons t s')
    have hq_zero : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q <|
      (Set.infinite_range_of_injective Complex.ofReal_injective).mono fun x hx ↦ by
        rcases hx with ⟨t, rfl⟩; exact hq_eval t
    simpa [q, Polynomial.coeff_map] using congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hq_zero

/-- Polynomial analytic continuation in the spectral variable $s$ from $\mathbb{R}^d$ to
$\mathbb{C}^d$ for the Sekiguchi eigenvalue identity on homogeneous matrix Bessel terms. -/
theorem sekiguchiSmoothDet_dysonBesselTerm_complex_of_real
    (β : DysonIndex) (d m : ℕ) (r : Fin d → ℝ)
    (hreal : ∀ s : Fin d → ℝ,
      sekiguchiSmoothDet β d
        (fun x ↦ dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) (fun i ↦ (s i : ℂ))) r =
        if d ≤ m then
          (∏ i : Fin d, (s i : ℂ)) * vandermondeDiff d r *
            dysonBesselTerm β.dual d (m - d) (fun i ↦ (r i : ℂ)) (fun i ↦ (s i : ℂ))
        else 0)
    (s : Fin d → ℂ) :
    sekiguchiSmoothDet β d
      (fun x ↦ dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) s) r =
      if d ≤ m then
        (∏ i : Fin d, s i) * vandermondeDiff d r *
          dysonBesselTerm β.dual d (m - d) (fun i ↦ (r i : ℂ)) s
      else 0 := by
  let P_lhs : MvPolynomial (Fin d) ℂ :=
    ∑ φ : Fin m → Fin d × Fin d,
      MvPolynomial.C (besselMonomialCoeff β.dual d m φ *
        MvPolynomial.eval (fun i ↦ (r i : ℂ))
          (MvPolynomial.sekiguchiPolyDet d (2 / (β : ℂ)) (∏ k : Fin m, MvPolynomial.X (φ k).1))) *
      (∏ k : Fin m, MvPolynomial.X (φ k).2)
  let P_rhs : MvPolynomial (Fin d) ℂ :=
    if d ≤ m then
      (∏ i : Fin d, MvPolynomial.X i) * MvPolynomial.C (vandermondeDiff d r) *
        ∑ φ : Fin (m - d) → Fin d × Fin d,
          MvPolynomial.C
            (besselMonomialCoeff β.dual d (m - d) φ * ∏ k : Fin (m - d), (r (φ k).1 : ℂ)) *
          (∏ k : Fin (m - d), MvPolynomial.X (φ k).2)
    else 0
  have hlhs : ∀ z : Fin d → ℂ,
      sekiguchiSmoothDet β d (fun x ↦ dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) z) r =
        MvPolynomial.eval z P_lhs := fun z ↦ by
    have hfun : (fun x : Fin d → ℝ ↦ dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) z) =
        fun x ↦ MvPolynomial.eval (fun i ↦ (x i : ℂ)) (besselTermXPoly β.dual d m z) :=
      funext fun x ↦ (eval_besselTermXPoly β.dual d m x z).symm
    rw [hfun, sekiguchiSmoothDet_eval_mvPolynomial_complex, besselTermXPoly, map_sum, map_sum]
    dsimp only [P_lhs]; rw [map_sum]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [map_smul, eval_smul_complex]
    simp only [map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]; ring
  have hrhs : ∀ z : Fin d → ℂ,
      (if d ≤ m then (∏ i : Fin d, z i) * vandermondeDiff d r *
          dysonBesselTerm β.dual d (m - d) (fun i ↦ (r i : ℂ)) z else 0) =
        MvPolynomial.eval z P_rhs := fun z ↦ by
    dsimp only [P_rhs]; split_ifs with hdm
    · rw [dysonBesselTerm_eq_sum_monomials]
      simp only [map_mul, map_prod, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C]
    · simp
  have hzero : P_lhs - P_rhs = 0 := mvPolynomial_eq_zero_of_eval_ofReal (P_lhs - P_rhs) fun s' ↦ by
    rw [map_sub, ← hlhs, ← hrhs, hreal s', sub_self]
  rw [hlhs s, hrhs s, sub_eq_zero.mp hzero]

/-! ### Section 6: Full Complex Sekiguchi Eigenvalue Identity -/

private lemma nhdsWithin_sekiguchiRegularLocus_neBot (d : ℕ) (r : Fin d → ℝ) :
    (𝓝[sekiguchiRegularLocus d] r).NeBot := by
  let u : ℕ → Fin d → ℝ := fun k n ↦ r n + ((n.1 + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)
  have htend : Tendsto u atTop (𝓝 r) := by
    rw [tendsto_pi_nhds]; intro n
    simpa [u] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  have hev_aff : ∀ (a b : ℝ), b ≠ 0 → ∀ᶠ k : ℕ in atTop, a + b / ((k + 1 : ℕ) : ℝ) ≠ 0 := by
    intro a b hb; by_cases h : ∃ k₀ : ℕ, a + b / ((k₀ + 1 : ℕ) : ℝ) = 0
    · obtain ⟨k₀, hk₀⟩ := h
      filter_upwards [eventually_gt_atTop k₀] with k hk heq
      have hd1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd2 : ((k₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : k₀ + 1 = k + 1 :=
        Nat.cast_injective (mul_left_cancel₀ hb ((div_eq_div_iff hd1 hd2).mp (by linarith)))
      omega
    · push Not at h; exact Filter.Eventually.of_forall h
  have hev_nz : ∀ n : Fin d, ∀ᶠ k : ℕ in atTop, u k n ≠ 0 := fun n ↦
    hev_aff (r n) ((n.1 + 1 : ℕ) : ℝ) (by positivity)
  have hev_ne : ∀ p : Fin d × Fin d, ∀ᶠ k : ℕ in atTop, p.1 ≠ p.2 → u k p.1 ≠ u k p.2 := by
    rintro ⟨n, m⟩; by_cases hnm : n = m
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hnm h
    · have hb : ((n.1 + 1 : ℕ) : ℝ) - ((m.1 + 1 : ℕ) : ℝ) ≠ 0 := fun h0 ↦
        hnm (Fin.ext (by have := Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h0); omega))
      filter_upwards [hev_aff (r n - r m) _ hb] with k hk _ heq
      apply hk; dsimp only [u] at heq; ring_nf at heq ⊢; linarith
  have hev_mem : ∀ᶠ k : ℕ in atTop, u k ∈ sekiguchiRegularLocus d := by
    filter_upwards [Filter.eventually_all.mpr hev_nz, Filter.eventually_all.mpr hev_ne] with k h1 h2
    rw [mem_sekiguchiRegularLocus_iff]; exact ⟨h1, fun n m hnm ↦ h2 (n, m) hnm⟩
  exact mem_closure_iff_nhdsWithin_neBot.mp (mem_closure_of_tendsto htend hev_mem)

/-- Full complex eigenvalue identity for the Sekiguchi differential operator `sekiguchiDiffOp`
acting on the ordinary matrix Bessel function `matrixBessel` across all of $\mathbb{R}^d$
(including the singular locus), deduced from the real-polynomial termwise eigenvalue identity. -/
theorem sekiguchiDiffOp_matrixBessel_of_real_term_eigenvalue
    (β : DysonIndex) (d : ℕ)
    (hterm : ∀ (m : ℕ) (r s : Fin d → ℝ),
      sekiguchiSmoothDet β d
        (fun x ↦ dysonBesselTerm β.dual d m (fun i ↦ (x i : ℂ)) (fun i ↦ (s i : ℂ))) r =
        if d ≤ m then
          (∏ i : Fin d, (s i : ℂ)) * vandermondeDiff d r *
            dysonBesselTerm β.dual d (m - d) (fun i ↦ (r i : ℂ)) (fun i ↦ (s i : ℂ))
        else 0)
    (r : Fin d → ℝ) (s : Fin d → ℂ) :
    sekiguchiDiffOp β d
      (fun x : Fin d → ℝ ↦ matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s) r =
      (Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n) *
        matrixBessel β.dual d (fun i ↦ (r i : ℂ)) s := by
  have hsmooth : ∀ x : Fin d → ℝ,
      sekiguchiSmoothDet β d
        (fun y : Fin d → ℝ ↦ matrixBessel β.dual d (fun i ↦ (y i : ℂ)) s) x =
      (Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n) * vandermondeDiff d x *
        matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s := fun x ↦ by
    have h1 := sekiguchiSmoothDet_matrixBessel_eq_tsum β d x s
    have h2 : HasSum (fun m : ℕ ↦
        if d ≤ m then
          (Complex.I * (β.gamma1 : ℂ)) ^ m *
            ((∏ i : Fin d, s i) * vandermondeDiff d x *
              dysonBesselTerm β.dual d (m - d) (fun i ↦ (x i : ℂ)) s)
        else 0)
        ((Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n) * vandermondeDiff d x *
          matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s) := by
      rw [← hasSum_nat_add_iff' d]
      have hzero : ∑ i ∈ Finset.range d,
          (if d ≤ i then (Complex.I * (β.gamma1 : ℂ)) ^ i *
              ((∏ j : Fin d, s j) * vandermondeDiff d x *
                dysonBesselTerm β.dual d (i - d) (fun j ↦ (x j : ℂ)) s)
          else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [Nat.not_le.mpr (Finset.mem_range.mp hi)]
      rw [hzero, sub_zero]
      have h3 := (hasSum_dysonBesselTerm_matrixBessel β d (fun i ↦ (x i : ℂ)) s).mul_left
        ((Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n) * vandermondeDiff d x)
      refine h3.congr_fun fun m ↦ ?_
      simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]; rw [pow_add]; ring
    refine h1.unique (h2.congr_fun fun m ↦ ?_)
    rw [sekiguchiSmoothDet_dysonBesselTerm_complex_of_real β d m x (hterm m x) s]
    split_ifs <;> simp
  have hdistinct : ∀ x : Fin d → ℝ, (∀ n m : Fin d, n ≠ m → x n ≠ x m) →
      sekiguchiDiffOp β d
        (fun y : Fin d → ℝ ↦ matrixBessel β.dual d (fun i ↦ (y i : ℂ)) s) x =
      (Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n) *
        matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s := fun x hx ↦ by
    rw [sekiguchiDiffOp_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), hsmooth x]
    have hv : vandermondeDiff d x ≠ 0 := vandermondeDiff_ne_zero_of_pairwise_ne hx
    field_simp [hv]
  by_cases hr : ∀ n m : Fin d, n ≠ m → r n ≠ r m
  · exact hdistinct r hr
  · rw [sekiguchiDiffOp_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
    have hne : (𝓝[sekiguchiRegularLocus d] r).NeBot := nhdsWithin_sekiguchiRegularLocus_neBot d r
    have hcont : Continuous (fun x : Fin d → ℝ ↦
        (Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n) *
          matrixBessel β.dual d (fun i ↦ (x i : ℂ)) s) :=
      continuous_const.mul ((differentiable_matrixBessel_left β.dual d s).continuous.comp
        (continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)))
    have htend : Tendsto
        (fun x : Fin d → ℝ ↦
          sekiguchiRawDet β d (fun y : Fin d → ℝ ↦ matrixBessel β.dual d (fun i ↦ (y i : ℂ)) s) x /
            vandermondeDiff d x)
        (𝓝[sekiguchiRegularLocus d] r)
        (𝓝 ((Complex.I * (β.gamma1 : ℂ)) ^ d * (∏ n : Fin d, s n) *
          matrixBessel β.dual d (fun i ↦ (r i : ℂ)) s)) := by
      refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [← sekiguchiDiffOp_eq_of_mem_regularLocus β d _ hx,
        hdistinct x (mem_sekiguchiRegularLocus_iff.mp hx).2]
    exact htend.limUnder_eq

end PaperLib.ProbabilityTheory

end
