module

public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Hermite
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.HermiteEigen
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.HermiteSobolev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Spectral Completeness and `L²(ℝ)` Hilbert Basis for Exceptional Hermite Eigenfunctions

Proves `L²(ℝ)` completeness of the non-seed exceptional Hermite eigenfunctions
`Polynomial.exceptionalHermiteEigen` for every decreasing partition `lam` whose denominator
`H_λ^ℝ` has no real zeros, using Hermite–Sobolev approximation together with variation of
parameters for the Darboux–Crum differential operator and polynomial-vs-Gaussian growth
incompatibility, and packages the normalized eigenfunctions into a canonical `HilbertBasis` of
`Lp ℝ 2 volume`.

## Main declarations

* `Polynomial.eq_zero_ae_of_orthogonal_exceptionalHermiteEigen`: `L²(ℝ)` completeness of the
  non-seed exceptional Hermite eigenfunctions whenever `H_λ^ℝ` vanishes nowhere on `ℝ`.
* `Polynomial.exceptionalHermiteHilbertBasis`,
  `Polynomial.coeFn_exceptionalHermiteHilbertBasis`: canonical `HilbertBasis` of
  `Lp ℝ 2 volume` and its pointwise a.e. formula.
* `Polynomial.tsum_inner_mul_inner_exceptionalHermiteEigen`: polarized `L²(ℝ)` Parseval
  expansion across non-seed eigenfunctions.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set
open scoped ContDiff Matrix Nat Topology

namespace Polynomial

/-! ### 1. Crum Differential Operator, Hermite–Sobolev Limit, and Adjoint Kernel -/

section CompletenessAndBasis

private lemma contDiff_exp_neg_half_sq' : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) :=
  Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)

private lemma contDiff_poly_eval' (p : ℝ[X]) : ContDiff ℝ ⊤ (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * t ^ i from _root_.funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma hasDerivAt_exp_neg_half_sq' (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
    simpa using (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
  simpa [mul_comm] using h1.exp

private lemma hermiteOscillatorEigen_eq_fun (k : ℕ) :
    hermiteOscillatorEigen k = fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * (physicistsHermiteR k).eval t :=
  _root_.funext (hermiteOscillatorEigen_def k)

private lemma memLp_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := _root_.funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_two_of_contDiff_hasCompactSupport' {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hsupp : HasCompactSupport w) :
    MemLp w 2 volume :=
  (memLp_two_iff_integrable_sq hw.continuous.aestronglyMeasurable).mpr (by
    simp_rw [sq]
    exact (hw.continuous.mul hw.continuous).integrable_of_hasCompactSupport hsupp.mul_right)

private noncomputable def hermiteDerivPoly : ℕ → ℝ[X] → ℝ[X]
  | 0, p => p
  | l + 1, p => hermiteDerivPoly l (p.derivative - X * p)

private lemma iterate_deriv_exp_neg_half_sq_mul (l : ℕ) (p : ℝ[X]) (x : ℝ) :
    deriv^[l] (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * p.eval t) x =
      Real.exp (-x ^ 2 / 2) * (hermiteDerivPoly l p).eval x := by
  induction l generalizing p x with
  | zero => simp [hermiteDerivPoly]
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    have hd : deriv (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * p.eval t) =
        fun t ↦ Real.exp (-t ^ 2 / 2) * (p.derivative - X * p).eval t :=
      _root_.funext fun t ↦ by
        have h := ((hasDerivAt_exp_neg_half_sq' t).fun_mul (p.hasDerivAt t)).deriv
        simpa [eval_sub, eval_mul, eval_X] using h.trans (by ring)
    rw [hd, ih, hermiteDerivPoly]

private lemma wronskian_physicistsHermiteR_props' {s : ℕ} {d : Fin s → ℕ}
    (hd : Function.Injective d) :
    let W := (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
      (fun i ↦ physicistsHermiteR (d i))
    W ≠ 0 ∧
      W.natDegree + ∑ k : Fin s, (k : ℕ) = ∑ l : Fin s, d l := by
  dsimp only
  let g : Fin s → ℝ[X] := fun i ↦ physicistsHermiteR (d i)
  let W := (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian g
  have hcoeff (k : ℕ) (p : ℝ[X]) (n : ℕ) :
      (X ^ k * derivative^[k] p).coeff n = (n.descFactorial k : ℝ) * p.coeff n := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
  let A : Matrix (Fin s) (Fin s) ℝ[X] := Matrix.of fun k l ↦ X ^ (k : ℕ) * derivative^[k] (g l)
  have hdeg (k l : Fin s) : (A k l).natDegree ≤ d l :=
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      have hn' : (g l).natDegree < n := by rwa [natDegree_physicistsHermiteR]
      simp [A, hcoeff, coeff_eq_zero_of_natDegree_lt hn']
  have hA_deg : A.det.natDegree ≤ ∑ l : Fin s, d l := by
    rw [Matrix.det_apply]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast]
    refine (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hdeg (σ i) i)
  have htop_coeff : A.det.coeff (∑ l : Fin s, d l) =
      (∏ l : Fin s, (2 : ℝ) ^ d l) * (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
    rw [Matrix.coeff_det_sum_eq_of_natDegree_le A d hdeg]
    have hvan : (Matrix.of fun k l : Fin s ↦
          (descPochhammer ℝ (k : ℕ)).eval (d l : ℝ)).det =
        (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
      rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
        (fun l ↦ (d l : ℝ)) (fun j ↦ descPochhammer ℝ (j : ℕ))
        (fun j ↦ descPochhammer_natDegree ℝ (j : ℕ)) (fun j ↦ monic_descPochhammer ℝ (j : ℕ)),
        ← Matrix.det_transpose]
      congr 1
    rw [← hvan, ← Matrix.det_mul_row]
    congr 1
    ext k l
    have hgl : (g l).coeff (d l) = (2 : ℝ) ^ d l := by
      have hlc : (g l).leadingCoeff = (2 : ℝ) ^ d l := by simp [g]
      rw [leadingCoeff, natDegree_physicistsHermiteR] at hlc
      exact hlc
    simp only [A, Matrix.of_apply, hcoeff, descPochhammer_eval_eq_descFactorial, hgl]
    ring
  have hvan_ne : (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp hd)
  have hcoeff_ne : A.det.coeff (∑ l : Fin s, d l) ≠ 0 := by
    rw [htop_coeff]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ two_ne_zero) hvan_ne
  have hAdet_ne : A.det ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
  have hAdet_deg : A.det.natDegree = ∑ l : Fin s, d l :=
    le_antisymm hA_deg (le_natDegree_of_ne_zero hcoeff_ne)
  have hprodX : (∏ k : Fin s, (X : ℝ[X]) ^ (k : ℕ)) = X ^ ∑ k : Fin s, (k : ℕ) := by
    simp [Finset.prod_pow_eq_pow_sum]
  have hA_eq : A.det = X ^ (∑ k : Fin s, (k : ℕ)) * W := by
    dsimp only [W]
    rw [← hprodX, Derivation.wronskian_def, ← Matrix.det_mul_column]
    simp [A, coe_derivative']
  have hW_ne : W ≠ 0 := fun h0 ↦ hAdet_ne (by rw [hA_eq, h0, mul_zero])
  refine ⟨hW_ne, ?_⟩
  rw [← hAdet_deg, hA_eq, natDegree_mul (pow_ne_zero _ X_ne_zero) hW_ne, natDegree_X_pow, add_comm]

private lemma eval_wronskian_physicistsHermiteR_eq {s : ℕ} (d : Fin s → ℕ) (x : ℝ) :
    Real.exp (-x ^ 2 / 2) ^ s *
        ((derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
          (fun j ↦ physicistsHermiteR (d j))).eval x =
      ODE.analyticWronskian (fun j ↦ hermiteOscillatorEigen (d j)) x := by
  have hfun : (fun j ↦ hermiteOscillatorEigen (d j)) =
      fun j t ↦ Real.exp (-t ^ 2 / 2) * (physicistsHermiteR (d j)).eval t :=
    _root_.funext fun j ↦ hermiteOscillatorEigen_eq_fun (d j)
  rw [hfun, ODE.analyticWronskian_mul_left (contDiff_exp_neg_half_sq'.contDiffAt.of_le le_top)
    (fun j ↦ (contDiff_poly_eval' _).contDiffAt.of_le le_top)]
  congr 1
  rw [Derivation.wronskian_def, ← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply,
    ODE.analyticWronskian_def]
  congr 1; ext i j
  simp only [Matrix.map_apply, coe_evalRingHom, coe_derivative', ODE.analyticWronskianMatrix_apply]
  clear hfun
  suffices h : ∀ (l : ℕ) (p : ℝ[X]) (y : ℝ),
      (derivative^[l] p).eval y = deriv^[l] (fun t ↦ p.eval t) y from
    h i.val (physicistsHermiteR (d j)) x
  intro l p y
  induction l generalizing p y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show deriv (fun t ↦ p.eval t) = fun t ↦ p.derivative.eval t from
        _root_.funext fun t ↦ (p.hasDerivAt t).deriv]
    exact ih p.derivative y

private lemma analyticWronskian_hermiteOscillatorTuple_snoc' (lam : List ℕ) (m : ℕ) (x : ℝ) :
    ODE.analyticWronskian
        (Fin.snoc (fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j))
          (hermiteOscillatorEigen m)) x =
      Real.exp (-x ^ 2 / 2) ^ (lam.length + 1) *
        (exceptionalHermitePolyBySeedR lam m).eval x := by
  rw [eval_exceptionalHermitePolyBySeedR_eq_analyticWronskian]
  have hfn : Fin.snoc (fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j))
      (hermiteOscillatorEigen m) =
      fun j t ↦ Real.exp (-t ^ 2 / 2) *
        Fin.snoc (α := fun _ ↦ ℝ → ℝ)
          (fun i s ↦ (physicistsHermiteR (partitionSeedDeg lam i)).eval s)
          (fun s ↦ (physicistsHermiteR m).eval s) j t := by
    ext j t
    refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [hermiteOscillatorEigen_def]
  rw [hfn]
  refine ODE.analyticWronskian_mul_left (contDiff_exp_neg_half_sq'.contDiffAt.of_le le_top)
    (Fin.lastCases ?_ fun i ↦ ?_)
  · simpa only [Fin.snoc_last] using
      (contDiff_poly_eval' (physicistsHermiteR m)).contDiffAt.of_le le_top
  · simpa only [Fin.snoc_castSucc] using
      (contDiff_poly_eval' (physicistsHermiteR (partitionSeedDeg lam i))).contDiffAt.of_le le_top

private noncomputable def crumCofactorMatrix (lam : List ℕ) (l : Fin (lam.length + 1)) :
    Matrix (Fin lam.length) (Fin lam.length) ℝ[X] :=
  Matrix.of fun a b ↦
    hermiteDerivPoly (l.succAbove a).val (physicistsHermiteR (partitionSeedDeg lam b))

private noncomputable def crumCofactorPoly (lam : List ℕ) (l : Fin (lam.length + 1)) : ℝ[X] :=
  (-1 : ℝ[X]) ^ (l.val + lam.length) * (crumCofactorMatrix lam l).det

private noncomputable def crumDiffOp (lam : List ℕ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ l : Fin (lam.length + 1), (crumCofactorPoly lam l).eval x * deriv^[l.val] w x

private lemma analyticWronskian_snoc_hermiteOscillatorEigen
    (lam : List ℕ) (w : ℝ → ℝ) (x : ℝ) :
    ODE.analyticWronskian
        (Fin.snoc (fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j)) w) x =
      Real.exp (-x ^ 2 / 2) ^ lam.length * crumDiffOp lam w x := by
  let ψ : Fin lam.length → ℝ → ℝ := fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j)
  let A := ODE.analyticWronskianMatrix (Fin.snoc ψ w) x
  rw [ODE.analyticWronskian_def, Matrix.det_succ_column A (Fin.last lam.length),
    crumDiffOp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcol : A l (Fin.last lam.length) = deriv^[l.val] w x := by
    simp [A, ODE.analyticWronskianMatrix_apply, ψ]
  have hsub : A.submatrix l.succAbove (Fin.last lam.length).succAbove =
      Real.exp (-x ^ 2 / 2) • (crumCofactorMatrix lam l).map (evalRingHom x) := by
    ext a b
    simp only [A, Matrix.submatrix_apply, ODE.analyticWronskianMatrix_apply,
      Fin.succAbove_last, Fin.snoc_castSucc, ψ, hermiteOscillatorEigen_eq_fun,
      iterate_deriv_exp_neg_half_sq_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, coe_evalRingHom, crumCofactorMatrix, Matrix.of_apply]
  rw [hcol, hsub, Matrix.det_smul, Fintype.card_fin, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    coe_evalRingHom, crumCofactorPoly, eval_mul, eval_pow, eval_neg, eval_one, Fin.val_last]
  ring

private lemma crumDiffOp_hermiteOscillatorEigen (lam : List ℕ) (m : ℕ) (x : ℝ) :
    crumDiffOp lam (hermiteOscillatorEigen m) x =
      Real.exp (-x ^ 2 / 2) * (exceptionalHermitePolyBySeedR lam m).eval x := by
  have h1 := analyticWronskian_snoc_hermiteOscillatorEigen lam (hermiteOscillatorEigen m) x
  have h2 := analyticWronskian_hermiteOscillatorTuple_snoc' lam m x
  rw [h1, pow_succ (Real.exp (-x ^ 2 / 2)) lam.length, mul_assoc] at h2
  exact mul_left_cancel₀ (pow_ne_zero _ (Real.exp_ne_zero _)) h2

private lemma schwartzWordOp_replicate_true (l : ℕ) {v : ℝ → ℝ} :
    schwartzWordOp (List.replicate l true) v = deriv^[l] v := by
  induction l with
  | zero => simp [schwartzWordOp_nil]
  | succ l ih =>
    rw [List.replicate_succ, schwartzWordOp_cons]
    simp only [↓reduceIte, ih, Function.iterate_succ_apply']

private lemma schwartzWordOp_replicate_false_append (d : ℕ) (ops : List Bool)
    (v : ℝ → ℝ) (x : ℝ) :
    schwartzWordOp (List.replicate d false ++ ops) v x =
      x ^ d * schwartzWordOp ops v x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.replicate_succ, List.cons_append, schwartzWordOp_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, ih, pow_succ']
    ring

private lemma crumDiffOp_eq_sum_schwartzWordOp (lam : List ℕ) (w : ℝ → ℝ) (x : ℝ) :
    crumDiffOp lam w x =
      ∑ l : Fin (lam.length + 1),
        ∑ d ∈ Finset.range ((crumCofactorPoly lam l).natDegree + 1),
          (crumCofactorPoly lam l).coeff d *
            schwartzWordOp (List.replicate d false ++ List.replicate l.val true) w x := by
  rw [crumDiffOp]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [schwartzWordOp_replicate_false_append, schwartzWordOp_replicate_true]
  ring

private noncomputable def hermiteNormFac (n : ℕ) : ℝ :=
  (Real.sqrt 2) ^ n * Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi)

private lemma hermiteNormFac_ne_zero (n : ℕ) : hermiteNormFac n ≠ 0 := by
  dsimp only [hermiteNormFac]
  exact mul_ne_zero (pow_ne_zero _ (Real.sqrt_ne_zero'.mpr two_pos))
    (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n)

private lemma hermiteFunction_eq_inv_mul_osc (n : ℕ) (x : ℝ) :
    TauCeti.hermiteFunction n x = (hermiteNormFac n)⁻¹ * hermiteOscillatorEigen n x := by
  rw [hermiteOscillatorEigen_eq_mul_hermiteFunction]
  change TauCeti.hermiteFunction n x = (hermiteNormFac n)⁻¹ *
    (hermiteNormFac n * TauCeti.hermiteFunction n x)
  rw [← mul_assoc, inv_mul_cancel₀ (hermiteNormFac_ne_zero n), one_mul]

private lemma contDiff_hermiteOscillatorEigen (n : ℕ) :
    ContDiff ℝ ∞ (hermiteOscillatorEigen n) := by
  rw [hermiteOscillatorEigen_eq_fun]
  exact (contDiff_exp_neg_half_sq'.mul (contDiff_poly_eval' _)).of_le le_top

private lemma iterate_deriv_finset_sum_osc (l N : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    deriv^[l] (fun t : ℝ ↦ ∑ n ∈ Finset.range N, a n * hermiteOscillatorEigen n t) x =
      ∑ n ∈ Finset.range N, a n * deriv^[l] (hermiteOscillatorEigen n) x := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply',
      show deriv^[l] (fun t ↦ ∑ n ∈ Finset.range N, a n * hermiteOscillatorEigen n t) =
        fun t ↦ ∑ n ∈ Finset.range N, a n * deriv^[l] (hermiteOscillatorEigen n) t from
        _root_.funext (ih ·)]
    have hd : ∀ n ∈ Finset.range N,
        DifferentiableAt ℝ (fun t ↦ a n * deriv^[l] (hermiteOscillatorEigen n) t) x :=
      fun n _ ↦ (((contDiff_hermiteOscillatorEigen n).iterate_deriv l).differentiable
        (by simp) x).const_mul _
    change deriv (fun t ↦ ∑ n ∈ Finset.range N, a n * deriv^[l] (hermiteOscillatorEigen n) t) x = _
    rw [deriv_fun_sum hd]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [deriv_const_mul_field, ← Function.iterate_succ_apply' deriv l]

private lemma memLp_two_div_denom {lam : List ℕ}
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    MemLp (fun x : ℝ ↦ f x / (exceptionalHermiteDenomPolyR lam).eval x) 2 volume := by
  let H := exceptionalHermiteDenomPolyR lam
  obtain ⟨x₀, hx₀⟩ := H.exists_forall_norm_le
  have hc_pos : 0 < |H.eval x₀| := abs_pos.mpr (hH x₀)
  have hc_le : ∀ x : ℝ, |H.eval x₀| ≤ |H.eval x| := fun x ↦ by
    simpa [Real.norm_eq_abs] using hx₀ x
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ f x / H.eval x) volume :=
    (hf.aestronglyMeasurable.mul (H.continuous.inv₀ hH).aestronglyMeasurable).congr
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  refine (hf.integrable_sq.const_mul (|H.eval x₀| ^ 2)⁻¹).mono'
    ((hmeas.mul hmeas).congr (Eventually.of_forall fun _ ↦ (sq _).symm))
    (Eventually.of_forall fun x ↦ ?_)
  have hden : |H.eval x₀| ^ 2 ≤ (H.eval x) ^ 2 := by
    rw [← sq_abs (H.eval x)]
    exact sq_le_sq' (by linarith [abs_nonneg (H.eval x)]) (hc_le x)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact inv_anti₀ (sq_pos_of_pos hc_pos) hden

private lemma memLp_two_exp_neg_half_sq_mul_poly (Q : ℝ[X]) :
    MemLp (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2) * Q.eval x) 2 volume := by
  refine (memLp_two_iff_integrable_sq
    (contDiff_exp_neg_half_sq'.mul
      (contDiff_poly_eval' Q)).continuous.aestronglyMeasurable).mpr ?_
  have hfn : (fun x : ℝ ↦ (Real.exp (-x ^ 2 / 2) * Q.eval x) ^ 2) =
      fun x : ℝ ↦ (Q * Q).eval x * Real.exp (-x ^ 2) := _root_.funext fun x ↦ by
    have hexp : Real.exp (-x ^ 2 / 2) ^ 2 = Real.exp (-x ^ 2) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, hexp, eval_mul]
    ring
  rw [hfn]
  exact TauCeti.integrable_eval_mul_exp_neg_sq (Q * Q)

private lemma integral_f_tilde_mul_crumDiffOp_eq_zero {lam : List ℕ}
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (horth : ∀ m : ℕ, m ∉ Set.range (partitionSeedDeg lam) →
      ∫ x : ℝ, f x * exceptionalHermiteEigen lam m x = 0)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw_supp : HasCompactSupport w) :
    ∫ x : ℝ, (f x / (exceptionalHermiteDenomPolyR lam).eval x) * crumDiffOp lam w x = 0 := by
  let H := exceptionalHermiteDenomPolyR lam
  let ftilde : ℝ → ℝ := fun x ↦ f x / H.eval x
  have hftilde : MemLp ftilde 2 volume := memLp_two_div_denom hH hf
  have hzeroN : ∀ N : ℕ, ∫ x : ℝ, ftilde x * crumDiffOp lam (hermitePartialSum w N) x = 0 := by
    intro N
    let a : ℕ → ℝ := fun n ↦
      (∫ t : ℝ, w t * TauCeti.hermiteFunction n t) * (hermiteNormFac n)⁻¹
    have hps_eq : hermitePartialSum w N =
        fun x ↦ ∑ n ∈ Finset.range N, a n * hermiteOscillatorEigen n x :=
      _root_.funext fun x ↦ by
        rw [hermitePartialSum_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hermiteFunction_eq_inv_mul_osc]
        dsimp only [a]
        ring
    have hcrum_eq : (fun x ↦ ftilde x * crumDiffOp lam (hermitePartialSum w N) x) =
        fun x ↦ ∑ n ∈ Finset.range N, a n * (f x * exceptionalHermiteEigen lam n x) := by
      ext x
      rw [hps_eq, crumDiffOp]
      simp_rw [iterate_deriv_finset_sum_osc]
      have hcomm : ∑ l : Fin (lam.length + 1),
            (crumCofactorPoly lam l).eval x *
              ∑ n ∈ Finset.range N, a n * deriv^[l.val] (hermiteOscillatorEigen n) x =
          ∑ n ∈ Finset.range N,
            a n * crumDiffOp lam (hermiteOscillatorEigen n) x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [crumDiffOp, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hcomm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [crumDiffOp_hermiteOscillatorEigen]
      dsimp only [ftilde, H]
      rw [exceptionalHermiteEigen_def]
      field_simp [hH x]
    have hint : ∀ n ∈ Finset.range N,
        Integrable (fun x : ℝ ↦ a n * (f x * exceptionalHermiteEigen lam n x)) volume :=
      fun n _ ↦ (hf.integrable_mul (memLp_two_exceptionalHermiteEigen hH n)).const_mul _
    rw [hcrum_eq, integral_finsetSum _ hint]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [integral_const_mul]
    by_cases hn : n ∈ Set.range (partitionSeedDeg lam)
    · simp [exceptionalHermiteEigen_eq_zero_of_mem_range lam hn]
    · rw [horth n hn, mul_zero]
  have hmem_ps : ∀ N (ops : List Bool),
      MemLp (schwartzWordOp ops (hermitePartialSum w N)) 2 volume := by
    intro N ops
    let a : ℕ → ℝ := fun n ↦
      (∫ t : ℝ, w t * TauCeti.hermiteFunction n t) * (hermiteNormFac n)⁻¹
    have hps_eq : hermitePartialSum w N =
        fun x ↦ ∑ n ∈ Finset.range N, a n * hermiteOscillatorEigen n x :=
      _root_.funext fun x ↦ by
        rw [hermitePartialSum_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hermiteFunction_eq_inv_mul_osc]
        dsimp only [a]
        ring
    have hword_sum : ∀ (M : ℕ), schwartzWordOp ops
        (fun x ↦ ∑ n ∈ Finset.range M, a n * hermiteOscillatorEigen n x) =
        fun x ↦ ∑ n ∈ Finset.range M, a n * schwartzWordOp ops (hermiteOscillatorEigen n) x := by
      intro M
      induction M with
      | zero => simpa using schwartzWordOp_const_mul ops 0 (fun _ ↦ 0)
      | succ M ih =>
        have h1 : (fun x ↦ ∑ n ∈ Finset.range (M + 1), a n * hermiteOscillatorEigen n x) =
            fun x ↦ (∑ n ∈ Finset.range M, a n * hermiteOscillatorEigen n x) +
              a M * hermiteOscillatorEigen M x :=
          _root_.funext fun x ↦ Finset.sum_range_succ _ M
        have hc1 : ContDiff ℝ ∞
            (fun x ↦ ∑ n ∈ Finset.range M, a n * hermiteOscillatorEigen n x) :=
          ContDiff.sum fun n _ ↦ contDiff_const.mul (contDiff_hermiteOscillatorEigen n)
        have hc2 : ContDiff ℝ ∞ (fun x ↦ a M * hermiteOscillatorEigen M x) :=
          contDiff_const.mul (contDiff_hermiteOscillatorEigen M)
        rw [h1, schwartzWordOp_add ops hc1 hc2, ih, schwartzWordOp_const_mul]
        ext x
        exact (Finset.sum_range_succ _ M).symm
    have hword_osc : ∀ (ops' : List Bool) (n : ℕ), ∃ Q : ℝ[X],
        schwartzWordOp ops' (hermiteOscillatorEigen n) =
          fun x ↦ Real.exp (-x ^ 2 / 2) * Q.eval x := by
      intro ops' n
      induction ops' with
      | nil =>
        refine ⟨physicistsHermiteR n, _root_.funext fun x ↦ ?_⟩
        simp [schwartzWordOp_nil, hermiteOscillatorEigen_def]
      | cons b ops' ih =>
        obtain ⟨Q, hQ⟩ := ih
        cases b with
        | false =>
          refine ⟨X * Q, _root_.funext fun x ↦ ?_⟩
          rw [schwartzWordOp_cons, hQ]
          simp only [Bool.false_eq_true, ↓reduceIte, eval_mul, eval_X]
          ring
        | true =>
          refine ⟨Q.derivative - X * Q, _root_.funext fun x ↦ ?_⟩
          rw [schwartzWordOp_cons, hQ]
          simp only [↓reduceIte]
          have hd := ((hasDerivAt_exp_neg_half_sq' x).fun_mul (Q.hasDerivAt x)).deriv
          simpa [eval_sub, eval_mul, eval_X] using hd.trans (by ring)
    rw [hps_eq, hword_sum N]
    refine memLp_finset_sum' (Finset.range N) fun n _ ↦ ?_
    obtain ⟨Q, hQ⟩ := hword_osc ops n
    rw [hQ]
    exact (memLp_two_exp_neg_half_sq_mul_poly Q).const_mul (a n)
  have hmem_w : ∀ (ops : List Bool), MemLp (schwartzWordOp ops w) 2 volume := fun ops ↦
    memLp_two_of_contDiff_hasCompactSupport'
      (schwartzWordOp_contDiff ops hw) (schwartzWordOp_hasCompactSupport ops hw_supp)
  have hsplit : ∀ (v : ℝ → ℝ),
      (∀ (ops : List Bool), MemLp (schwartzWordOp ops v) 2 volume) →
      ∫ x : ℝ, ftilde x * crumDiffOp lam v x =
        ∑ l : Fin (lam.length + 1),
          ∑ d ∈ Finset.range ((crumCofactorPoly lam l).natDegree + 1),
            (crumCofactorPoly lam l).coeff d *
              ∫ x : ℝ, ftilde x *
                schwartzWordOp (List.replicate d false ++ List.replicate l.val true) v x := by
    intro v hv_mem
    have heq_fn : (fun x : ℝ ↦ ftilde x * crumDiffOp lam v x) =
        fun x ↦ ∑ l : Fin (lam.length + 1),
          ∑ d ∈ Finset.range ((crumCofactorPoly lam l).natDegree + 1),
            (crumCofactorPoly lam l).coeff d *
              (ftilde x *
                schwartzWordOp (List.replicate d false ++ List.replicate l.val true) v x) := by
      ext x
      rw [crumDiffOp_eq_sum_schwartzWordOp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    rw [heq_fn, integral_finsetSum]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun d _ ↦ integral_const_mul _ _
      · intro d _
        exact (hftilde.integrable_mul (hv_mem _)).const_mul _
    · intro l _
      exact integrable_finsetSum _ fun d _ ↦ (hftilde.integrable_mul (hv_mem _)).const_mul _
  have hlim_pair : ∀ (l : Fin (lam.length + 1)) (d : ℕ),
      Tendsto (fun N : ℕ ↦
        (crumCofactorPoly lam l).coeff d *
          ∫ x : ℝ, ftilde x *
            schwartzWordOp (List.replicate d false ++ List.replicate l.val true)
              (hermitePartialSum w N) x)
        atTop
        (𝓝 ((crumCofactorPoly lam l).coeff d *
          ∫ x : ℝ, ftilde x *
            schwartzWordOp (List.replicate d false ++ List.replicate l.val true) w x)) :=
    fun l d ↦
      (tendsto_integral_mul_schwartzWordOp_hermitePartialSum hftilde hw hw_supp _).const_mul _
  have hlim_sum :
      Tendsto (fun N : ℕ ↦ ∫ x : ℝ, ftilde x * crumDiffOp lam (hermitePartialSum w N) x)
        atTop (𝓝 (∫ x : ℝ, ftilde x * crumDiffOp lam w x)) := by
    have ht := tendsto_finsetSum (Finset.univ : Finset (Fin (lam.length + 1))) fun l _ ↦
      tendsto_finsetSum (Finset.range ((crumCofactorPoly lam l).natDegree + 1)) fun d _ ↦
        hlim_pair l d
    rw [hsplit w hmem_w]
    exact ht.congr' (Eventually.of_forall fun N ↦ (hsplit _ (hmem_ps N)).symm)
  exact tendsto_nhds_unique hlim_sum (tendsto_const_nhds.congr fun N ↦ (hzeroN N).symm)

private noncomputable def derivPolyMat {r : ℕ} (d : Fin (r + 1) → ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ[X] :=
  Matrix.of fun i j ↦ hermiteDerivPoly i.val (physicistsHermiteR (d j))

private noncomputable def adjointPoly {r : ℕ} (d : Fin (r + 1) → ℕ) (j : Fin (r + 1)) : ℝ[X] :=
  (derivPolyMat d).adjugate j (Fin.last r)

private lemma det_derivPolyMat_eq_wronskian {s : ℕ} (d : Fin s → ℕ) :
    (Matrix.of (fun i j : Fin s ↦
        hermiteDerivPoly i.val (physicistsHermiteR (d j)))).det =
      (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian (fun j ↦ physicistsHermiteR (d j)) := by
  refine Polynomial.funext fun x ↦ ?_
  have hexp_ne : Real.exp (-x ^ 2 / 2) ^ s ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
  apply mul_left_cancel₀ hexp_ne
  let M := Matrix.of (fun i j : Fin s ↦
    hermiteDerivPoly i.val (physicistsHermiteR (d j)))
  have h1 : Real.exp (-x ^ 2 / 2) ^ s * M.det.eval x =
      ODE.analyticWronskian (fun j ↦ hermiteOscillatorEigen (d j)) x := by
    rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, ODE.analyticWronskian_def]
    have hmat : ODE.analyticWronskianMatrix (fun j ↦ hermiteOscillatorEigen (d j)) x =
        Real.exp (-x ^ 2 / 2) • M.map (evalRingHom x) := by
      ext i j
      rw [ODE.analyticWronskianMatrix_apply, hermiteOscillatorEigen_eq_fun,
        iterate_deriv_exp_neg_half_sq_mul]
      simp [M, coe_evalRingHom]
    rw [hmat, Matrix.det_smul, Fintype.card_fin]
  exact h1.trans (eval_wronskian_physicistsHermiteR_eq d x).symm

private lemma adjointPoly_eq_wronskian {r : ℕ} (d : Fin (r + 1) → ℕ) (j : Fin (r + 1)) :
    adjointPoly d j =
      (-1 : ℝ[X]) ^ (r + j.val) *
        (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
          (fun b : Fin r ↦ physicistsHermiteR (d (j.succAbove b))) := by
  rw [adjointPoly, Matrix.adjugate_apply, Matrix.det_succ_row _ (Fin.last r)]
  rw [Finset.sum_eq_single j]
  · simp only [Fin.val_last, Matrix.updateRow_self, Pi.single_eq_same, mul_one]
    congr 1
    have hsub : ((derivPolyMat d).updateRow (Fin.last r) (Pi.single j 1)).submatrix
        (Fin.last r).succAbove j.succAbove =
        Matrix.of (fun a b : Fin r ↦
          hermiteDerivPoly a.val (physicistsHermiteR (d (j.succAbove b)))) := by
      ext a b
      simp only [Matrix.submatrix_apply, Fin.succAbove_last,
        Matrix.updateRow_ne (Fin.castSucc_ne_last a), derivPolyMat, Matrix.of_apply,
        Fin.val_castSucc]
    rw [hsub, det_derivPolyMat_eq_wronskian]
  · intro col _ hcol
    simp [Matrix.updateRow_self, Pi.single_eq_of_ne hcol]
  · simp

private lemma strictAnti_natDegree_adjointPoly {r : ℕ} {d : Fin (r + 1) → ℕ} (hd : StrictMono d) :
    StrictAnti (fun j ↦ (adjointPoly d j).natDegree) := by
  have hdeg : ∀ j : Fin (r + 1),
      adjointPoly d j ≠ 0 ∧
        (adjointPoly d j).natDegree + ∑ i : Fin r, (i : ℕ) + d j = ∑ l : Fin (r + 1), d l := by
    intro j
    have hd_sub : Function.Injective (fun b : Fin r ↦ d (j.succAbove b)) :=
      hd.injective.comp j.succAbove_right_injective
    have hp := wronskian_physicistsHermiteR_props' hd_sub
    dsimp only at hp
    have hpow : ((-1 : ℝ[X]) ^ (r + j.val)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hne : adjointPoly d j ≠ 0 := by
      rw [adjointPoly_eq_wronskian]
      exact mul_ne_zero hpow hp.1
    have hC : (-1 : ℝ[X]) ^ (r + j.val) = C ((-1 : ℝ) ^ (r + j.val)) := by
      simp only [map_pow, map_neg, map_one]
    have hnd : (adjointPoly d j).natDegree =
        ((derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
          (fun b : Fin r ↦ physicistsHermiteR (d (j.succAbove b)))).natDegree := by
      rw [adjointPoly_eq_wronskian, natDegree_mul hpow hp.1, hC, natDegree_C, zero_add]
    have hsum : d j + ∑ l : Fin r, d (j.succAbove l) = ∑ l : Fin (r + 1), d l :=
      (Fin.sum_univ_succAbove d j).symm
    refine ⟨hne, ?_⟩
    omega
  intro i j hij
  dsimp only
  have hi := (hdeg i).2
  have hj := (hdeg j).2
  have hlt : d i < d j := hd hij
  omega

private lemma adjointPoly_ne_zero {r : ℕ} {d : Fin (r + 1) → ℕ} (hd : StrictMono d)
    (j : Fin (r + 1)) : adjointPoly d j ≠ 0 := by
  rw [adjointPoly_eq_wronskian]
  have hpow : ((-1 : ℝ[X]) ^ (r + j.val)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact mul_ne_zero hpow (wronskian_physicistsHermiteR_props'
    (hd.injective.comp j.succAbove_right_injective)).1

private lemma sum_adjointPoly_ne_zero {r : ℕ} {d : Fin (r + 1) → ℕ} (hd : StrictMono d)
    {α : Fin (r + 1) → ℝ} (hα : α ≠ 0) :
    ∑ j : Fin (r + 1), C (α j) * adjointPoly d j ≠ 0 := by
  let s : Finset (Fin (r + 1)) := Finset.univ.filter (fun j ↦ α j ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hα
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j₀ := s.min' hs
  have hj₀_mem : j₀ ∈ s := Finset.min'_mem s hs
  have hαj₀ : α j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  let d₀ := (adjointPoly d j₀).natDegree
  have hcoeff : (∑ j : Fin (r + 1), C (α j) * adjointPoly d j).coeff d₀ =
      α j₀ * (adjointPoly d j₀).leadingCoeff := by
    rw [finsetSum_coeff, Finset.sum_eq_single j₀]
    · rw [coeff_C_mul]
      dsimp only [d₀]
      rw [leadingCoeff]
    · intro j _ hne
      by_cases hj : α j = 0
      · simp [hj]
      · have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
        have hlt_idx : j₀ < j := lt_of_le_of_ne (Finset.min'_le s j hjs) hne.symm
        have hlt_deg : (adjointPoly d j).natDegree < d₀ :=
          strictAnti_natDegree_adjointPoly hd hlt_idx
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt hlt_deg, mul_zero]
    · simp
  intro h0
  rw [h0, coeff_zero] at hcoeff
  have hlc : (adjointPoly d j₀).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (adjointPoly_ne_zero hd j₀)
  exact mul_ne_zero hαj₀ hlc hcoeff.symm

private noncomputable def adjointKernel {r : ℕ} (d : Fin (r + 1) → ℕ) (H : ℝ[X])
    (j : Fin (r + 1)) (x : ℝ) : ℝ :=
  Real.exp (x ^ 2 / 2) * (adjointPoly d j).eval x / (H.eval x) ^ 2

private lemma contDiff_adjointKernel {r : ℕ} (d : Fin (r + 1) → ℕ) {H : ℝ[X]}
    (hH : ∀ x : ℝ, H.eval x ≠ 0) (j : Fin (r + 1)) :
    ContDiff ℝ ∞ (adjointKernel d H j) :=
  (((Real.contDiff_exp.comp ((contDiff_id.pow 2).div_const 2)).mul
    (contDiff_poly_eval' _)).div ((contDiff_poly_eval' H).pow 2)
      (fun x ↦ pow_ne_zero 2 (hH x))).of_le le_top

private lemma det_updateCol_add_sum_smul {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : Fin n → ℝ) (u : ℝ) (v : Fin (n + 1) → ℝ) :
    (M.updateCol (Fin.last n)
        (fun i ↦ (∑ j : Fin n, c j * M i j.castSucc) + u * v i)).det =
      u * (M.updateCol (Fin.last n) v).det := by
  let c' : Fin (n + 1) → ℝ := Fin.snoc c 0
  have hcol : (fun i : Fin (n + 1) ↦ (∑ j : Fin n, c j * M i j.castSucc) + u * v i) =
      (fun i ↦ ∑ k : Fin (n + 1), c' k • M i k) + u • v := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_castSucc, c',
      Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
  rw [hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_sum, Matrix.det_updateCol_smul]
  simp [c']

private lemma crumDiffOp_variation_of_parameters {lam : List ℕ} {r : ℕ}
    (hlen : lam.length = r + 1)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hv_supp : HasCompactSupport v)
    (hzero : ∀ j : Fin (r + 1),
      ∫ t : ℝ, adjointKernel (fun i ↦ partitionSeedDeg lam (Fin.cast hlen.symm i))
        (exceptionalHermiteDenomPolyR lam) j t * v t = 0) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ ∀ x : ℝ, crumDiffOp lam w x = v x := by
  let H := exceptionalHermiteDenomPolyR lam
  let d : Fin (r + 1) → ℕ := fun i ↦ partitionSeedDeg lam (Fin.cast hlen.symm i)
  let ψ : Fin (r + 1) → ℝ → ℝ := fun j ↦ hermiteOscillatorEigen (d j)
  let ψ_orig : Fin lam.length → ℝ → ℝ := fun j ↦ hermiteOscillatorEigen (partitionSeedDeg lam j)
  obtain ⟨R₀, hR₀⟩ := hv_supp.isCompact.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0 + 1
  have hv_zero_outside : ∀ t : ℝ, R ≤ |t| → v t = 0 := by
    intro t ht
    by_contra hvt
    have hmem : t ∈ tsupport v := subset_tsupport v (Function.mem_support.mpr hvt)
    have hball := hR₀ hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    have : R₀ < R := by dsimp [R]; linarith [le_max_left R₀ 0]
    linarith
  let g : Fin (r + 1) → ℝ → ℝ := fun j t ↦ adjointKernel d H j t * v t
  have hg_cd : ∀ j : Fin (r + 1), ContDiff ℝ ∞ (g j) := fun j ↦
    (contDiff_adjointKernel d hH j).mul hv
  let c : Fin (r + 1) → ℝ → ℝ := fun j x ↦ ∫ t in (-R)..x, g j t
  have hc_deriv : ∀ j x, HasDerivAt (c j) (g j x) x := fun j x ↦
    ((hg_cd j).continuous.integral_hasStrictDerivAt (-R) x).hasDerivAt
  have hc_cd : ∀ j, ContDiff ℝ ∞ (c j) := by
    intro j
    have hd_eq : deriv (c j) = g j := _root_.funext fun x ↦ (hc_deriv j x).deriv
    exact contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hc_deriv j x).differentiableAt, by
      rw [hd_eq]; exact hg_cd j⟩
  have hc_supp : ∀ j, HasCompactSupport (c j) := by
    intro j
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hxIcc
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hxIcc
    rcases hxIcc with hx_lt | hx_gt
    · have hzero_iv : ∫ t in (-R)..x, g j t = 0 := by
        refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦ ?_)
        have ht' := Set.uIoc_subset_uIcc ht
        rw [Set.mem_uIcc] at ht'
        have ht_le : t ≤ -R := by rcases ht' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
        have hvt : v t = 0 := hv_zero_outside t (by
          rw [abs_of_nonpos (by linarith [le_max_right R₀ 0, show R = max R₀ 0 + 1 from rfl])]
          linarith)
        simp [g, hvt]
      exact hx hzero_iv
    · have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hg_cd j).continuous.intervalIntegrable (μ := volume) (-R) R)
        ((hg_cd j).continuous.intervalIntegrable (μ := volume) R x)
      have h1 : ∫ t in (-R)..R, g j t = ∫ t : ℝ, g j t := by
        rw [intervalIntegral.integral_of_le (by linarith [le_max_right R₀ 0])]
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        have hvt : v t = 0 := hv_zero_outside t (by
          rcases ht with h1 | h2
          · rw [abs_of_nonpos (by linarith [le_max_right R₀ 0, show R = max R₀ 0 + 1 from rfl])]
            linarith
          · rw [abs_of_nonneg (by linarith [le_max_right R₀ 0, show R = max R₀ 0 + 1 from rfl])]
            linarith)
        simp [g, hvt]
      have h2 : ∫ t in R..x, g j t = 0 := by
        refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht ↦ ?_)
        have ht' := Set.uIoc_subset_uIcc ht
        rw [Set.mem_uIcc] at ht'
        have ht_ge : R ≤ t := by rcases ht' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
        have hvt : v t = 0 := hv_zero_outside t (by
          rw [abs_of_nonneg (by linarith [le_max_right R₀ 0, show R = max R₀ 0 + 1 from rfl])]
          linarith)
        simp [g, hvt]
      have htot : c j x = 0 := by
        dsimp only [c]
        rw [← hadj, h1, h2, add_zero]
        exact hzero j
      exact hx htot
  let w : ℝ → ℝ := fun x ↦ ∑ j : Fin (r + 1), c j x * ψ j x
  have hw_cd : ContDiff ℝ ∞ w :=
    ContDiff.sum fun j _ ↦ (hc_cd j).mul (contDiff_hermiteOscillatorEigen (d j))
  have hw_supp : HasCompactSupport w := by
    have hsum : w = (Finset.univ : Finset (Fin (r + 1))).sum fun j x ↦ c j x * ψ j x := by
      ext x; simp [w]
    rw [hsum]
    exact HasCompactSupport.finset_sum fun j _ ↦ (hc_supp j).mul_right
  refine ⟨w, hw_cd, hw_supp, fun x ↦ ?_⟩
  have hP_det : ∀ t : ℝ, ((derivPolyMat d).map (evalRingHom t)).det = H.eval t := fun t ↦ by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, coe_evalRingHom, derivPolyMat,
      det_derivPolyMat_eq_wronskian]
    have hhexp : Real.exp (-t ^ 2 / 2) ^ (r + 1) ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
    apply mul_left_cancel₀ hhexp
    have h1 := eval_exceptionalHermiteDenomPolyR_eq_analyticWronskian lam t
    have h2 := eval_wronskian_physicistsHermiteR_eq d t
    have h3 : ODE.analyticWronskian ψ t = ODE.analyticWronskian ψ_orig t := by
      let e : Fin (r + 1) ≃ Fin lam.length := finCongr hlen.symm
      rw [ODE.analyticWronskian_def, ODE.analyticWronskian_def,
        ← Matrix.det_submatrix_equiv_self e (ODE.analyticWronskianMatrix ψ_orig t)]
      congr 1
    have h4 : ODE.analyticWronskian ψ_orig t = Real.exp (-t ^ 2 / 2) ^ lam.length * H.eval t := by
      have hψ_orig : ψ_orig =
          fun j s ↦ Real.exp (-s ^ 2 / 2) * (physicistsHermiteR (partitionSeedDeg lam j)).eval s :=
        _root_.funext fun j ↦ hermiteOscillatorEigen_eq_fun (partitionSeedDeg lam j)
      rw [h1, hψ_orig]
      exact ODE.analyticWronskian_mul_left (contDiff_exp_neg_half_sq'.contDiffAt.of_le le_top)
        fun j ↦ (contDiff_poly_eval' _).contDiffAt.of_le le_top
    rw [h2, h3, h4, hlen]
  have hsum_deriv : ∀ (i : Fin (r + 1)) (t : ℝ),
      ∑ j : Fin (r + 1), deriv (c j) t * deriv^[i.val] (ψ j) t =
        if i = Fin.last r then v t / H.eval t else 0 := by
    intro i t
    let P := (derivPolyMat d).map (evalRingHom t)
    have hadj : (P * P.adjugate) i (Fin.last r) = if i = Fin.last r then P.det else 0 := by
      rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> simp
    have hP_entry : ∀ j : Fin (r + 1),
        deriv^[i.val] (ψ j) t = Real.exp (-t ^ 2 / 2) * P i j := fun j ↦ by
      rw [show ψ j = hermiteOscillatorEigen (d j) from rfl, hermiteOscillatorEigen_eq_fun,
        iterate_deriv_exp_neg_half_sq_mul]
      simp [P, derivPolyMat, coe_evalRingHom]
    have hadj_entry : ∀ j : Fin (r + 1),
        (adjointPoly d j).eval t = P.adjugate j (Fin.last r) := fun j ↦ by
      rw [adjointPoly, ← coe_evalRingHom]
      change ((derivPolyMat d).adjugate.map (evalRingHom t)) j (Fin.last r) =
        P.adjugate j (Fin.last r)
      have hadj_map : (derivPolyMat d).adjugate.map (evalRingHom t) = P.adjugate := by
        rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
      rw [hadj_map]
    have hcalc : ∑ j : Fin (r + 1), deriv (c j) t * deriv^[i.val] (ψ j) t =
        (v t / (H.eval t) ^ 2) * (P * P.adjugate) i (Fin.last r) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hc_deriv j t).deriv, hP_entry j, ← hadj_entry j]
      dsimp only [g, adjointKernel]
      have hexp1 : Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, show t ^ 2 / 2 + -t ^ 2 / 2 = 0 by ring, Real.exp_zero]
      calc Real.exp (t ^ 2 / 2) * (adjointPoly d j).eval t / H.eval t ^ 2 * v t *
              (Real.exp (-t ^ 2 / 2) * P i j)
          = (Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2)) *
              (v t / H.eval t ^ 2 * (P i j * (adjointPoly d j).eval t)) := by ring
        _ = v t / H.eval t ^ 2 * (P i j * (adjointPoly d j).eval t) := by rw [hexp1, one_mul]
    rw [hcalc, hadj, hP_det t]
    split_ifs with hi
    · field_simp [hH t]
    · simp
  have hw_deriv_eq : ∀ (l : ℕ), l ≤ r + 1 → ∀ t : ℝ,
      deriv^[l] w t =
        (∑ j : Fin (r + 1), c j t * deriv^[l] (ψ j) t) +
          if l = r + 1 then v t / H.eval t else 0 := by
    intro l hl
    induction l with
    | zero => intro t; simp [w]
    | succ l ih =>
      intro t
      have hl_le : l ≤ r := Nat.lt_succ_iff.mp hl
      have hprev : deriv^[l] w = fun s ↦ ∑ j : Fin (r + 1), c j s * deriv^[l] (ψ j) s :=
        _root_.funext fun s ↦ by
          simpa [Nat.ne_of_lt (Nat.lt_succ_of_le hl_le)] using ih (by omega) s
      rw [Function.iterate_succ_apply', hprev]
      have hd : ∀ j ∈ Finset.univ, DifferentiableAt ℝ (fun s ↦ c j s * deriv^[l] (ψ j) s) t :=
        fun j _ ↦ (hc_deriv j t).differentiableAt.mul
          (((contDiff_hermiteOscillatorEigen (d j)).iterate_deriv l).differentiable (by simp) t)
      change deriv (fun s ↦ ∑ j : Fin (r + 1), c j s * deriv^[l] (ψ j) s) t = _
      rw [deriv_fun_sum hd]
      have hprod : ∀ j : Fin (r + 1),
          deriv (fun s ↦ c j s * deriv^[l] (ψ j) s) t =
            deriv (c j) t * deriv^[l] (ψ j) t + c j t * deriv^[l + 1] (ψ j) t := fun j ↦ by
        have hdψ := (((contDiff_hermiteOscillatorEigen (d j)).iterate_deriv l).differentiable
          (by simp) t).hasDerivAt
        change HasDerivAt (deriv^[l] (ψ j)) (deriv (deriv^[l] (ψ j)) t) t at hdψ
        rw [((hc_deriv j t).fun_mul hdψ).deriv, (hc_deriv j t).deriv]
        simp only [Function.iterate_succ_apply']
      simp_rw [hprod, Finset.sum_add_distrib]
      have hs := hsum_deriv ⟨l, Nat.lt_succ_of_le hl_le⟩ t
      have heq_iff :
          ((⟨l, Nat.lt_succ_of_le hl_le⟩ : Fin (r + 1)) = Fin.last r) ↔ l + 1 = r + 1 := by
        simp [Fin.ext_iff]
      by_cases htop : l + 1 = r + 1
      · have hfin : (⟨l, Nat.lt_succ_of_le hl_le⟩ : Fin (r + 1)) = Fin.last r := heq_iff.mpr htop
        simp only [hfin, ↓reduceIte] at hs
        simp only [hs, htop, ↓reduceIte, add_comm]
      · have hfin : (⟨l, Nat.lt_succ_of_le hl_le⟩ : Fin (r + 1)) ≠ Fin.last r :=
          fun h' ↦ htop (heq_iff.mp h')
        simp only [hfin, ↓reduceIte] at hs
        simp only [hs, htop, ↓reduceIte, zero_add, add_zero]
  let M := ODE.analyticWronskianMatrix (Fin.snoc ψ w) x
  have hM_col : M = M.updateCol (Fin.last (r + 1))
      (fun i ↦ (∑ j : Fin (r + 1), c j x * M i j.castSucc) +
        (v x / H.eval x) * Pi.single (M := fun _ : Fin ((r + 1) + 1) ↦ ℝ)
          (Fin.last (r + 1)) (1 : ℝ) i) := by
    ext i j
    by_cases hj : j = Fin.last (r + 1)
    · subst hj
      simp only [Matrix.updateCol_self]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · have htop := hw_deriv_eq (r + 1) le_rfl x
        simp only [↓reduceIte] at htop
        simp [M, ODE.analyticWronskianMatrix_apply, htop]
      · have hlt := hw_deriv_eq i'.val (by omega) x
        simp only [show i'.val ≠ r + 1 by omega, ↓reduceIte, add_zero] at hlt
        simp [M, ODE.analyticWronskianMatrix_apply, Fin.castSucc_ne_last i', hlt]
    · simp only [Matrix.updateCol_ne hj]
  have hW_snoc : ODE.analyticWronskian (Fin.snoc ψ w) x =
      (v x / H.eval x) * ODE.analyticWronskian ψ x := by
    rw [ODE.analyticWronskian_def]
    change M.det = _
    conv_lhs => rw [hM_col]
    rw [det_updateCol_add_sum_smul]
    congr 1
    rw [Matrix.det_succ_column _ (Fin.last (r + 1)), Finset.sum_eq_single (Fin.last (r + 1))]
    · have hev : Even ((Fin.last (r + 1)).val + (Fin.last (r + 1)).val) := by
        rw [Fin.val_last]
        exact ⟨r + 1, rfl⟩
      simp only [Matrix.updateCol_self, Pi.single_eq_same, mul_one, Even.neg_one_pow hev, one_mul]
      rw [ODE.analyticWronskian_def]
      congr 1; ext a b
      simp [M, ODE.analyticWronskianMatrix_apply, Fin.succAbove_last]
    · intro i _ hi
      simp [Matrix.updateCol_self, Pi.single_eq_of_ne hi]
    · simp
  have hW_cast : ODE.analyticWronskian (Fin.snoc ψ_orig w) x =
      ODE.analyticWronskian (Fin.snoc ψ w) x := by
    let e : Fin (r + 2) ≃ Fin (lam.length + 1) := finCongr (by omega)
    rw [ODE.analyticWronskian_def, ODE.analyticWronskian_def,
      ← Matrix.det_submatrix_equiv_self e (ODE.analyticWronskianMatrix (Fin.snoc ψ_orig w) x)]
    congr 1; ext i j
    simp only [Matrix.submatrix_apply, ODE.analyticWronskianMatrix_apply]
    rw [show (e i).val = i.val from rfl]
    refine congrArg (fun f ↦ deriv^[i.val] f x) ?_
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hlast : e (Fin.last (r + 1)) = Fin.last lam.length := Fin.ext (by simp [e, hlen])
      rw [hlast, Fin.snoc_last, Fin.snoc_last]
    · have hcast : e j'.castSucc = (Fin.cast hlen.symm j').castSucc := Fin.ext (by simp [e])
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have h1 := analyticWronskian_snoc_hermiteOscillatorEigen lam w x
  have hW_psi : ODE.analyticWronskian ψ x = Real.exp (-x ^ 2 / 2) ^ (r + 1) * H.eval x := by
    have h1' := eval_exceptionalHermiteDenomPolyR_eq_analyticWronskian lam x
    have hψ_orig : ψ_orig =
        fun j s ↦ Real.exp (-s ^ 2 / 2) * (physicistsHermiteR (partitionSeedDeg lam j)).eval s :=
      _root_.funext fun j ↦ hermiteOscillatorEigen_eq_fun (partitionSeedDeg lam j)
    have h4 : ODE.analyticWronskian ψ_orig x = Real.exp (-x ^ 2 / 2) ^ lam.length * H.eval x := by
      rw [h1', hψ_orig]
      exact ODE.analyticWronskian_mul_left (contDiff_exp_neg_half_sq'.contDiffAt.of_le le_top)
        fun j ↦ (contDiff_poly_eval' _).contDiffAt.of_le le_top
    let e0 : Fin (r + 1) ≃ Fin lam.length := finCongr hlen.symm
    have h3 : ODE.analyticWronskian ψ x = ODE.analyticWronskian ψ_orig x := by
      rw [ODE.analyticWronskian_def, ODE.analyticWronskian_def,
        ← Matrix.det_submatrix_equiv_self e0 (ODE.analyticWronskianMatrix ψ_orig x)]
      congr 1
    rw [h3, h4, hlen]
  have hcomb : Real.exp (-x ^ 2 / 2) ^ (r + 1) * crumDiffOp lam w x =
      Real.exp (-x ^ 2 / 2) ^ (r + 1) * ((v x / H.eval x) * H.eval x) := by
    calc Real.exp (-x ^ 2 / 2) ^ (r + 1) * crumDiffOp lam w x
        = Real.exp (-x ^ 2 / 2) ^ lam.length * crumDiffOp lam w x := by rw [hlen]
      _ = ODE.analyticWronskian (Fin.snoc ψ_orig w) x := h1.symm
      _ = ODE.analyticWronskian (Fin.snoc ψ w) x := hW_cast
      _ = (v x / H.eval x) * ODE.analyticWronskian ψ x := hW_snoc
      _ = Real.exp (-x ^ 2 / 2) ^ (r + 1) * ((v x / H.eval x) * H.eval x) := by
          rw [hW_psi]; ring
  rw [mul_left_cancel₀ (pow_ne_zero _ (Real.exp_ne_zero _)) hcomb, div_mul_cancel₀ _ (hH x)]

private lemma eq_zero_ae_of_orthogonal_exceptionalHermiteEigen_nil
    {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (horth : ∀ m : ℕ, m ∉ Set.range (partitionSeedDeg []) →
      ∫ x : ℝ, f x * exceptionalHermiteEigen [] m x = 0) :
    ∀ᵐ x ∂volume, f x = 0 := by
  have horth_all : ∀ m : ℕ, inner ℝ (TauCeti.hermiteFunctionLp ℝ m) (hf.toLp f) = 0 := by
    intro m
    have hm_not : m ∉ Set.range (partitionSeedDeg []) := by
      rintro ⟨j, _⟩
      exact Fin.elim0 j
    have hinner : inner ℝ (TauCeti.hermiteFunctionLp ℝ m) (hf.toLp f) =
        (hermiteNormFac m)⁻¹ * ∫ x : ℝ, f x * exceptionalHermiteEigen [] m x := by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : ∫ x : ℝ, inner ℝ ((TauCeti.hermiteFunctionLp ℝ m : ℝ → ℝ) x)
            ((hf.toLp f : ℝ → ℝ) x) =
          ∫ x : ℝ, (hermiteNormFac m)⁻¹ * (f x * exceptionalHermiteEigen [] m x) := by
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.coeFn_hermiteFunctionLp_real m, hf.coeFn_toLp] with x h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, hermiteFunction_eq_inv_mul_osc]
        have heig : exceptionalHermiteEigen [] m x = hermiteOscillatorEigen m x := by
          have hP : (exceptionalHermitePolyBySeedR [] m).eval x =
              (physicistsHermiteR m).eval x := by
            rw [eval_exceptionalHermitePolyBySeedR_eq_analyticWronskian, ODE.analyticWronskian_one]
            simp [Fin.snoc]
          simp [exceptionalHermiteEigen_def, exceptionalHermiteDenomPolyR_nil, hP,
            hermiteOscillatorEigen_def]
        rw [heig]
        ring
      rw [hcongr, integral_const_mul]
    rw [hinner, horth m hm_not, mul_zero]
  have hf_lp : hf.toLp f = 0 := by
    have hhas := TauCeti.hasSum_hermiteFunctionLp_expansion (𝕜 := ℝ) (hf.toLp f)
    have hz : (fun n : ℕ ↦ inner ℝ (TauCeti.hermiteFunctionLp ℝ n) (hf.toLp f) •
        TauCeti.hermiteFunctionLp ℝ n) = 0 := _root_.funext fun n ↦ by simp [horth_all n]
    rw [hz] at hhas
    exact hhas.unique hasSum_zero
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx h0
  rw [← hx, hf_lp, h0]
  rfl

private lemma poly_growth_contra {Q H : ℝ[X]} (hQ : Q ≠ 0) (hH : ∀ x : ℝ, H.eval x ≠ 0)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hae : ∀ᵐ x ∂volume, f x = Real.exp (x ^ 2 / 2) * Q.eval x / H.eval x) :
    False := by
  have hQ_asymp : ∃ M₁ ≥ (1 : ℝ), ∀ x ≥ M₁, |Q.leadingCoeff| / 2 ≤ |Q.eval x| := by
    let S := ∑ i ∈ Finset.range Q.natDegree, |Q.coeff i|
    let M₁ := max 1 (2 * S / |Q.leadingCoeff| + 1)
    have hlc_pos : 0 < |Q.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hQ)
    refine ⟨M₁, le_max_left _ _, fun x hx ↦ ?_⟩
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have hx0 : 0 ≤ x := by linarith
    have hdiv : Q.eval x = Q.leadingCoeff * x ^ Q.natDegree +
        ∑ i ∈ Finset.range Q.natDegree, Q.coeff i * x ^ i := by
      rw [eval_eq_sum_range, Finset.sum_range_succ, leadingCoeff, add_comm]
    cases hdeg : Q.natDegree with
    | zero =>
      rw [hdiv, hdeg]
      simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
      linarith [abs_nonneg Q.leadingCoeff]
    | succ d' =>
      have hrem : |∑ i ∈ Finset.range Q.natDegree, Q.coeff i * x ^ i| ≤ S * x ^ d' := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_lt : i < Q.natDegree := Finset.mem_range.mp hi
        rw [abs_mul, abs_pow, abs_of_nonneg hx0]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by omega)) (abs_nonneg _)
      have hxpow : x ^ Q.natDegree = x * x ^ d' := by rw [hdeg, pow_succ']
      have hx_gt : 2 * S / |Q.leadingCoeff| < x := by
        have := (le_max_right (1 : ℝ) (2 * S / |Q.leadingCoeff| + 1)).trans hx
        linarith
      have hS_le : S ≤ (|Q.leadingCoeff| / 2) * x := by
        have h1 : 2 * S ≤ x * |Q.leadingCoeff| := ((div_lt_iff₀ hlc_pos).mp hx_gt).le
        linarith
      have htri : |Q.leadingCoeff * x ^ Q.natDegree| -
          |∑ i ∈ Finset.range Q.natDegree, Q.coeff i * x ^ i| ≤ |Q.eval x| := by
        have h := abs_sub_abs_le_abs_add (Q.leadingCoeff * x ^ Q.natDegree)
          (∑ i ∈ Finset.range Q.natDegree, Q.coeff i * x ^ i)
        rw [← hdiv] at h
        exact h
      have habs : |Q.leadingCoeff * x ^ Q.natDegree| = |Q.leadingCoeff| * (x * x ^ d') := by
        rw [abs_mul, abs_pow, abs_of_nonneg hx0, hxpow]
      have hlead : |Q.leadingCoeff| * (x * x ^ d') ≤ |Q.eval x| + S * x ^ d' := by linarith
      have hxpos : 0 ≤ x ^ d' := by positivity
      have hbound : (|Q.leadingCoeff| / 2) * x * x ^ d' ≤ |Q.eval x| := by
        nlinarith [mul_le_mul_of_nonneg_right hS_le hxpos]
      have hx_pow_ge : 1 ≤ x * x ^ d' := by nlinarith [one_le_pow₀ (n := d') hx1]
      nlinarith
  have hH_bnd : ∀ x ≥ (1 : ℝ), |H.eval x| ≤ (∑ i ∈ Finset.range (H.natDegree + 1), |H.coeff i|) *
      x ^ H.natDegree := by
    intro x hx1
    have hx0 : 0 ≤ x := by linarith
    rw [eval_eq_sum_range]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ H.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [abs_mul, abs_pow, abs_of_nonneg hx0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 hi_le) (abs_nonneg _)
  obtain ⟨M₁, hM₁, hQ_ge⟩ := hQ_asymp
  let C_H : ℝ := ∑ i ∈ Finset.range (H.natDegree + 1), |H.coeff i| + 1
  have hCH_pos : 0 < C_H := by dsimp [C_H]; positivity
  have hlc_pos : 0 < |Q.leadingCoeff| / 2 := half_pos (abs_pos.mpr (leadingCoeff_ne_zero.mpr hQ))
  let A : ℝ := (|Q.leadingCoeff| / 2) / C_H
  have hA_pos : 0 < A := div_pos hlc_pos hCH_pos
  have hexp_lim : Tendsto (fun x : ℝ ↦ x ^ H.natDegree * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero H.natDegree
  obtain ⟨M₂, hM₂⟩ := (hexp_lim.eventually (gt_mem_nhds hA_pos)).exists_forall_of_atTop
  let M : ℝ := max (max M₁ M₂) 2
  have hge1 : ∀ x ≥ M, 1 ≤ |Real.exp (x ^ 2 / 2) * Q.eval x / H.eval x| := by
    intro x hx
    have hxM₁ : M₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
    have hxM₂ : M₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
    have hQx : |Q.leadingCoeff| / 2 ≤ |Q.eval x| := hQ_ge x hxM₁
    have hHx : |H.eval x| ≤ C_H * x ^ H.natDegree := by
      have := hH_bnd x (by linarith)
      have hxp : 0 ≤ x ^ H.natDegree := by positivity
      dsimp [C_H]; linarith
    have hHpos : 0 < |H.eval x| := abs_pos.mpr (hH x)
    have hexp_x : x ^ H.natDegree ≤ A * Real.exp x := by
      have h1 := mul_lt_mul_of_pos_right (hM₂ x hxM₂) (Real.exp_pos x)
      rw [mul_assoc, ← Real.exp_add] at h1
      simpa using h1.le
    have hexp_sq : Real.exp x ≤ Real.exp (x ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith)
    have hnum : |H.eval x| ≤ Real.exp (x ^ 2 / 2) * |Q.eval x| := by
      calc |H.eval x| ≤ C_H * x ^ H.natDegree := hHx
        _ ≤ C_H * (A * Real.exp x) := mul_le_mul_of_nonneg_left hexp_x hCH_pos.le
        _ = (|Q.leadingCoeff| / 2) * Real.exp x := by dsimp [A]; field_simp [hCH_pos.ne']
        _ ≤ |Q.eval x| * Real.exp (x ^ 2 / 2) :=
            mul_le_mul hQx hexp_sq (Real.exp_pos x).le (abs_nonneg _)
        _ = Real.exp (x ^ 2 / 2) * |Q.eval x| := by ring
    rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (one_le_div hHpos).mpr hnum
  let L : ℝ := (∫ x : ℝ, f x ^ 2) + 1
  have hL_pos : 0 < L := by linarith [integral_nonneg (μ := volume) fun x : ℝ ↦ sq_nonneg (f x)]
  have hsub_int : ∫ x in Set.Icc M (M + L), (1 : ℝ) ≤ ∫ x in Set.Icc M (M + L), f x ^ 2 := by
    refine setIntegral_mono_on_ae (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      hf.integrable_sq.integrableOn measurableSet_Icc ?_
    filter_upwards [hae] with x hx hmem
    rw [hx, ← sq_abs]
    nlinarith [hge1 x hmem.1]
  have hleft : ∫ x in Set.Icc M (M + L), (1 : ℝ) = L := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith)]
    ring
  have hright : ∫ x in Set.Icc M (M + L), f x ^ 2 ≤ ∫ x : ℝ, f x ^ 2 :=
    setIntegral_le_integral hf.integrable_sq (Eventually.of_forall fun _ ↦ sq_nonneg _)
  linarith

/-- **`L²(ℝ)` completeness of exceptional Hermite eigenfunctions**: if `f ∈ L²(ℝ)` is orthogonal to
every non-seed eigenfunction `exceptionalHermiteEigen lam m`, then `f = 0` almost everywhere. -/
theorem eq_zero_ae_of_orthogonal_exceptionalHermiteEigen {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (horth : ∀ m : ℕ, m ∉ Set.range (partitionSeedDeg lam) →
      ∫ x : ℝ, f x * exceptionalHermiteEigen lam m x = 0) :
    ∀ᵐ x ∂volume, f x = 0 := by
  cases hlen : lam.length with
  | zero =>
    obtain rfl : lam = [] := List.eq_nil_of_length_eq_zero hlen
    exact eq_zero_ae_of_orthogonal_exceptionalHermiteEigen_nil hf horth
  | succ r =>
    let H := exceptionalHermiteDenomPolyR lam
    let d : Fin (r + 1) → ℕ := fun i ↦ partitionSeedDeg lam (Fin.cast hlen.symm i)
    have hd : StrictMono d := fun i j hij ↦
      strictMono_partitionSeedDeg hlam (show Fin.cast hlen.symm i < Fin.cast hlen.symm j from hij)
    let χ : Fin (r + 1) → ℝ → ℝ := adjointKernel d H
    let Φ : (ℝ → ℝ) → EuclideanSpace ℝ (Fin (r + 1)) := fun v ↦
      WithLp.toLp 2 (fun j ↦ ∫ t : ℝ, χ j t * v t)
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin (r + 1))) :=
      { carrier := { u | ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ u = Φ v }
        zero_mem' := ⟨0, contDiff_const, HasCompactSupport.zero, by
          ext j; simp [Φ]⟩
        add_mem' := by
          rintro _ _ ⟨v₁, hv₁, hs₁, rfl⟩ ⟨v₂, hv₂, hs₂, rfl⟩
          refine ⟨fun t ↦ v₁ t + v₂ t, hv₁.add hv₂, hs₁.add hs₂, ?_⟩
          ext j
          have hi₁ : Integrable (fun t ↦ χ j t * v₁ t) volume :=
            ((contDiff_adjointKernel d hH j).continuous.mul
              hv₁.continuous).integrable_of_hasCompactSupport hs₁.mul_left
          have hi₂ : Integrable (fun t ↦ χ j t * v₂ t) volume :=
            ((contDiff_adjointKernel d hH j).continuous.mul
              hv₂.continuous).integrable_of_hasCompactSupport hs₂.mul_left
          simp only [Φ, PiLp.add_apply, mul_add]
          exact (integral_add hi₁ hi₂).symm
        smul_mem' := by
          rintro c _ ⟨v, hv, hs, rfl⟩
          refine ⟨fun t ↦ c * v t, contDiff_const.mul hv, hs.mul_left, ?_⟩
          ext j
          simp only [Φ, PiLp.smul_apply, smul_eq_mul]
          rw [show (fun t ↦ χ j t * (c * v t)) = fun t ↦ c * (χ j t * v t) from
            _root_.funext fun t ↦ by ring, integral_const_mul] }
    have hS_top : S = ⊤ := by
      by_contra hne
      have hperp_ne : Sᗮ ≠ ⊥ := by
        intro hbot
        exact hne (Submodule.orthogonal_eq_bot_iff.mp hbot)
      obtain ⟨β, hβ_mem, hβ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp_ne
      have hβ_pair : ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
          ∫ t : ℝ, v t * (∑ j : Fin (r + 1), β j * χ j t) = 0 := by
        intro v hv hs
        have hmemS : Φ v ∈ S := ⟨v, hv, hs, rfl⟩
        have hinner := (Submodule.mem_orthogonal S β).mp hβ_mem (Φ v) hmemS
        rw [PiLp.inner_apply] at hinner
        have hint : ∀ j ∈ Finset.univ, Integrable (fun t ↦ β j * (χ j t * v t)) volume :=
          fun j _ ↦ (((contDiff_adjointKernel d hH j).continuous.mul
            hv.continuous).integrable_of_hasCompactSupport hs.mul_left).const_mul _
        have hsum_int : ∑ j : Fin (r + 1), β j * ∫ t : ℝ, χ j t * v t =
            ∫ t : ℝ, v t * ∑ j : Fin (r + 1), β j * χ j t := by
          simp_rw [← integral_const_mul]
          rw [← integral_finsetSum _ hint]
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [← hsum_int]
        simpa [Φ, RCLike.inner_apply, conj_trivial] using hinner
      have hcont_sum : Continuous (fun t : ℝ ↦ ∑ j : Fin (r + 1), β j * χ j t) :=
        continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (contDiff_adjointKernel d hH j).continuous
      have hae0 : ∀ᵐ t ∂volume, ∑ j : Fin (r + 1), β j * χ j t = 0 :=
        ae_eq_zero_of_integral_contDiff_smul_eq_zero hcont_sum.locallyIntegrable
          fun g hg hsupp ↦ by simpa [smul_eq_mul] using hβ_pair g hg hsupp
      have hall0 : ∀ t : ℝ, ∑ j : Fin (r + 1), β j * χ j t = 0 := by
        intro t
        by_contra ht
        have hopen : IsOpen {s : ℝ | ∑ j : Fin (r + 1), β j * χ j s ≠ 0} :=
          isOpen_ne_fun hcont_sum continuous_const
        have hpos : 0 < volume {s : ℝ | ∑ j : Fin (r + 1), β j * χ j s ≠ 0} :=
          hopen.measure_pos volume ⟨t, ht⟩
        have h0 : volume {s : ℝ | ∑ j : Fin (r + 1), β j * χ j s ≠ 0} = 0 := by
          simpa [ae_iff] using hae0
        exact hpos.ne' h0
      have hpoly0 : ∑ j : Fin (r + 1), C (β j) * adjointPoly d j = 0 := by
        refine Polynomial.funext fun t ↦ ?_
        have ht := hall0 t
        have hscale : ∑ j : Fin (r + 1), β j * χ j t =
            (Real.exp (t ^ 2 / 2) / (H.eval t) ^ 2) *
              (∑ j : Fin (r + 1), β j * (adjointPoly d j).eval t) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [χ, adjointKernel]
          ring
        rw [hscale] at ht
        have hfac : Real.exp (t ^ 2 / 2) / (H.eval t) ^ 2 ≠ 0 :=
          div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 (hH t))
        have hsum0 := (mul_eq_zero.mp ht).resolve_left hfac
        simpa only [eval_finsetSum, eval_mul, eval_C, eval_zero] using hsum0
      have hβ_fn_ne : (fun j ↦ β j) ≠ 0 := fun h0 ↦ hβ_ne (by ext j; exact congrFun h0 j)
      exact sum_adjointPoly_ne_zero hd hβ_fn_ne hpoly0
    have hexists_vm : ∀ m : Fin (r + 1), ∃ v : ℝ → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧
        ∀ j : Fin (r + 1), ∫ t : ℝ, χ j t * v t = if j = m then 1 else 0 := by
      intro m
      have hmem : EuclideanSpace.single m (1 : ℝ) ∈ S := by rw [hS_top]; trivial
      obtain ⟨v, hv, hs, hΦ⟩ := hmem
      refine ⟨v, hv, hs, fun j ↦ ?_⟩
      have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin (r + 1)) ↦ u j) hΦ
      simpa [Φ, EuclideanSpace.single, Pi.single_apply, eq_comm] using hcoord.symm
    choose vm hvm_cd hvm_supp hvm_kron using hexists_vm
    let ftilde : ℝ → ℝ := fun x ↦ f x / H.eval x
    have hftilde : MemLp ftilde 2 volume := memLp_two_div_denom hH hf
    let α : Fin (r + 1) → ℝ := fun m ↦ ∫ t : ℝ, ftilde t * vm m t
    have hae_ftilde : ∀ᵐ t ∂volume, ftilde t = ∑ m : Fin (r + 1), α m * χ m t := by
      have hdiff_int : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
          ∫ t : ℝ, g t * (ftilde t - ∑ m : Fin (r + 1), α m * χ m t) = 0 := by
        intro g hg hs_g
        let v' : ℝ → ℝ := fun t ↦ g t - ∑ m : Fin (r + 1), (∫ s : ℝ, χ m s * g s) * vm m t
        have hv'_cd : ContDiff ℝ ∞ v' :=
          hg.sub (ContDiff.sum fun m _ ↦ contDiff_const.mul (hvm_cd m))
        have hv'_supp : HasCompactSupport v' := by
          refine hs_g.sub ?_
          have hs : (fun t ↦ ∑ m : Fin (r + 1), (∫ s : ℝ, χ m s * g s) * vm m t) =
              (Finset.univ : Finset (Fin (r + 1))).sum
                (fun m t ↦ (∫ s : ℝ, χ m s * g s) * vm m t) := by ext t; simp
          rw [hs]
          exact HasCompactSupport.finset_sum fun m _ ↦ (hvm_supp m).mul_left
        have hv'_zero : ∀ j : Fin (r + 1), ∫ t : ℝ, χ j t * v' t = 0 := by
          intro j
          have hg_int : Integrable (fun t ↦ χ j t * g t) volume :=
            ((contDiff_adjointKernel d hH j).continuous.mul
              hg.continuous).integrable_of_hasCompactSupport hs_g.mul_left
          have hm_int : ∀ m ∈ Finset.univ,
              Integrable (fun t ↦ (∫ s : ℝ, χ m s * g s) * (χ j t * vm m t)) volume :=
            fun m _ ↦ (((contDiff_adjointKernel d hH j).continuous.mul
              (hvm_cd m).continuous).integrable_of_hasCompactSupport
                (hvm_supp m).mul_left).const_mul _
          have heq : (fun t ↦ χ j t * v' t) = fun t ↦
              χ j t * g t - ∑ m : Fin (r + 1), (∫ s : ℝ, χ m s * g s) * (χ j t * vm m t) := by
            ext t; dsimp [v']; rw [mul_sub, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun m _ ↦ by ring
          rw [heq, integral_sub hg_int (integrable_finsetSum _ hm_int),
            integral_finsetSum _ hm_int]
          simp_rw [integral_const_mul]
          have hsum_k : ∑ m : Fin (r + 1), (∫ s : ℝ, χ m s * g s) * ∫ t : ℝ, χ j t * vm m t =
              ∑ m : Fin (r + 1), (∫ s : ℝ, χ m s * g s) * (if j = m then 1 else 0) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [hvm_kron m j]
          rw [hsum_k]
          simp [Finset.sum_ite_eq]
        obtain ⟨w, hw_cd, hw_supp, hcrum⟩ :=
          crumDiffOp_variation_of_parameters hlen hH hv'_cd hv'_supp hv'_zero
        have hint0 := integral_f_tilde_mul_crumDiffOp_eq_zero hH hf horth hw_cd hw_supp
        have hfv' : ∫ t : ℝ, ftilde t * v' t = 0 := by
          simpa only [hcrum] using hint0
        have hfv'_sub : ∫ t : ℝ, ftilde t * v' t =
            (∫ t : ℝ, g t * ftilde t) -
              ∑ m : Fin (r + 1), (∫ s : ℝ, χ m s * g s) * α m := by
          have h1 : Integrable (fun t ↦ ftilde t * g t) volume :=
            hftilde.integrable_mul (memLp_two_of_contDiff_hasCompactSupport' hg hs_g)
          have h2 : ∀ m ∈ Finset.univ,
              Integrable (fun t ↦ (∫ s : ℝ, χ m s * g s) * (ftilde t * vm m t)) volume :=
            fun m _ ↦ (hftilde.integrable_mul
              (memLp_two_of_contDiff_hasCompactSupport' (hvm_cd m) (hvm_supp m))).const_mul _
          have heq : (fun t ↦ ftilde t * v' t) = fun t ↦
              ftilde t * g t -
                ∑ m : Fin (r + 1), (∫ s : ℝ, χ m s * g s) * (ftilde t * vm m t) := by
            ext t; dsimp [v']; rw [mul_sub, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun m _ ↦ by ring
          rw [heq, integral_sub h1 (integrable_finsetSum _ h2), integral_finsetSum _ h2]
          simp_rw [integral_const_mul, mul_comm (ftilde _) (g _)]
          rfl
        have hg_lin : ∫ t : ℝ, g t * (ftilde t - ∑ m : Fin (r + 1), α m * χ m t) =
            (∫ t : ℝ, g t * ftilde t) - ∑ m : Fin (r + 1), (∫ s : ℝ, χ m s * g s) * α m := by
          have h1 : Integrable (fun t ↦ g t * ftilde t) volume :=
            (memLp_two_of_contDiff_hasCompactSupport' hg hs_g).integrable_mul hftilde
          have h2 : ∀ m ∈ Finset.univ, Integrable (fun t ↦ α m * (χ m t * g t)) volume :=
            fun m _ ↦ (((contDiff_adjointKernel d hH m).continuous.mul
              hg.continuous).integrable_of_hasCompactSupport hs_g.mul_left).const_mul _
          have heq : (fun t ↦ g t * (ftilde t - ∑ m : Fin (r + 1), α m * χ m t)) = fun t ↦
              g t * ftilde t - ∑ m : Fin (r + 1), α m * (χ m t * g t) := by
            ext t; rw [mul_sub, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun m _ ↦ by ring
          rw [heq, integral_sub h1 (integrable_finsetSum _ h2), integral_finsetSum _ h2]
          simp_rw [integral_const_mul, mul_comm (α _)]
        rw [hg_lin, ← hfv'_sub, hfv']
      have hloc : LocallyIntegrable (fun t : ℝ ↦ ftilde t - ∑ m : Fin (r + 1), α m * χ m t)
          volume := by
        refine (hftilde.locallyIntegrable (by norm_num)).sub ?_
        exact (continuous_finsetSum _ fun m _ ↦
          continuous_const.mul (contDiff_adjointKernel d hH m).continuous).locallyIntegrable
      have hae_sub := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hs ↦ by
        simpa [smul_eq_mul] using hdiff_int g hg hs
      filter_upwards [hae_sub] with t ht
      exact sub_eq_zero.mp ht
    let Q : ℝ[X] := ∑ m : Fin (r + 1), C (α m) * adjointPoly d m
    have hae_f : ∀ᵐ x ∂volume, f x = Real.exp (x ^ 2 / 2) * Q.eval x / H.eval x := by
      filter_upwards [hae_ftilde] with x hx
      have hmul : f x = H.eval x * ftilde x := by
        dsimp only [ftilde]
        exact (mul_div_cancel₀ (f x) (hH x)).symm
      rw [hmul, hx, Finset.mul_sum]
      have hsum : ∑ m : Fin (r + 1), H.eval x * (α m * χ m x) =
          Real.exp (x ^ 2 / 2) * Q.eval x / H.eval x := by
        dsimp only [Q]
        rw [eval_finsetSum, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [χ, adjointKernel, eval_mul, eval_C]
        field_simp [hH x]
      exact hsum
    have hα0 : α = 0 := by
      by_contra hα_ne
      exact poly_growth_contra (sum_adjointPoly_ne_zero hd hα_ne) hH hf hae_f
    filter_upwards [hae_f] with x hx
    have hQ0 : Q = 0 := by simp [Q, hα0]
    simpa [hQ0] using hx

private noncomputable def exceptionalHermiteEigenNormalized {lam : List ℕ}
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    (m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) }) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (Real.sqrt (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2))⁻¹ •
    (memLp_two_exceptionalHermiteEigen hH m.1).toLp (exceptionalHermiteEigen lam m.1)

private lemma coeFn_exceptionalHermiteEigenNormalized {lam : List ℕ}
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    (m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) }) :
    ∀ᵐ x ∂volume,
      ((exceptionalHermiteEigenNormalized hH m : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) x =
        (Real.sqrt (∫ t : ℝ, exceptionalHermiteEigen lam m.1 t ^ 2))⁻¹ *
          exceptionalHermiteEigen lam m.1 x := by
  filter_upwards [Lp.coeFn_smul
      ((Real.sqrt (∫ t : ℝ, exceptionalHermiteEigen lam m.1 t ^ 2))⁻¹)
      ((memLp_two_exceptionalHermiteEigen hH m.1).toLp (exceptionalHermiteEigen lam m.1)),
    (memLp_two_exceptionalHermiteEigen hH m.1).coeFn_toLp] with x h1 h2
  dsimp only [exceptionalHermiteEigenNormalized]
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]

private lemma orthonormal_exceptionalHermiteEigenNormalized {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) :
    Orthonormal ℝ (exceptionalHermiteEigenNormalized hH) := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [MeasureTheory.L2.inner_def]
  have hcongr : ∫ x : ℝ, inner ℝ ((exceptionalHermiteEigenNormalized hH i : ℝ → ℝ) x)
        ((exceptionalHermiteEigenNormalized hH j : ℝ → ℝ) x) =
      ((Real.sqrt (∫ t : ℝ, exceptionalHermiteEigen lam i.1 t ^ 2))⁻¹ *
        (Real.sqrt (∫ t : ℝ, exceptionalHermiteEigen lam j.1 t ^ 2))⁻¹) *
        ∫ x : ℝ, exceptionalHermiteEigen lam i.1 x * exceptionalHermiteEigen lam j.1 x := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_exceptionalHermiteEigenNormalized hH i,
      coeFn_exceptionalHermiteEigenNormalized hH j] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    ring
  rw [hcongr]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    let S := ∫ t : ℝ, exceptionalHermiteEigen lam i.1 t ^ 2
    have hS : 0 < S := normSq_exceptionalHermiteEigen_pos hlam hH i.2
    rw [show (∫ x : ℝ, exceptionalHermiteEigen lam i.1 x * exceptionalHermiteEigen lam i.1 x) = S
      from integral_congr_ae (Eventually.of_forall fun _ ↦ (sq _).symm)]
    calc ((Real.sqrt S)⁻¹ * (Real.sqrt S)⁻¹) * S
        = S / (Real.sqrt S * Real.sqrt S) := by ring
      _ = S / S := by rw [Real.mul_self_sqrt hS.le]
      _ = 1 := div_self hS.ne'
  · simp only [hij, ↓reduceIte]
    rw [integral_exceptionalHermiteEigen_mul hlam hH (Subtype.coe_ne_coe.mpr hij), mul_zero]

/-- Canonical `HilbertBasis` of `Lp ℝ 2 volume` formed by the `L²`-normalized non-seed exceptional
Hermite eigenfunctions for any decreasing partition `lam` whose denominator `H_λ^ℝ` has no real
roots. -/
def exceptionalHermiteHilbertBasis {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) :
    HilbertBasis { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) } ℝ
      (Lp ℝ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_exceptionalHermiteEigenNormalized hlam hH) (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine Lp.ext ?_
    refine EventuallyEq.trans
      (eq_zero_ae_of_orthogonal_exceptionalHermiteEigen hlam hH (Lp.memLp x) ?_)
      (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)).symm
    intro m hm
    let m' : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) } := ⟨m, hm⟩
    have hmem := (Submodule.mem_orthogonal _ _).mp hx (exceptionalHermiteEigenNormalized hH m')
      (Submodule.subset_span ⟨m', rfl⟩)
    rw [MeasureTheory.L2.inner_def] at hmem
    have hcongr : ∫ t : ℝ, inner ℝ ((exceptionalHermiteEigenNormalized hH m' : ℝ → ℝ) t)
          ((x : ℝ → ℝ) t) =
        (Real.sqrt (∫ s : ℝ, exceptionalHermiteEigen lam m s ^ 2))⁻¹ *
          ∫ t : ℝ, (x : ℝ → ℝ) t * exceptionalHermiteEigen lam m t := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_exceptionalHermiteEigenNormalized hH m'] with t ht
      rw [ht, RCLike.inner_apply, conj_trivial]
      ring
    rw [hcongr] at hmem
    have hfac : (Real.sqrt (∫ s : ℝ, exceptionalHermiteEigen lam m s ^ 2))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_ne_zero'.mpr (normSq_exceptionalHermiteEigen_pos hlam hH hm))
    exact (mul_eq_zero.mp hmem).resolve_left hfac)

/-- Pointwise a.e. formula for the `m`-th vector of `Polynomial.exceptionalHermiteHilbertBasis`. -/
theorem coeFn_exceptionalHermiteHilbertBasis {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    (m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) }) :
    ∀ᵐ x ∂volume,
      ((exceptionalHermiteHilbertBasis hlam hH m : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) x =
        (Real.sqrt (∫ t : ℝ, exceptionalHermiteEigen lam m.1 t ^ 2))⁻¹ *
          exceptionalHermiteEigen lam m.1 x := by
  have hcoe : exceptionalHermiteHilbertBasis hlam hH m =
      exceptionalHermiteEigenNormalized hH m := by
    rw [exceptionalHermiteHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [hcoe]
  exact coeFn_exceptionalHermiteEigenNormalized hH m

/-- Polarized Parseval identity for `Polynomial.exceptionalHermiteEigen` on any two functions
`f, g ∈ L²(ℝ)`. -/
theorem tsum_inner_mul_inner_exceptionalHermiteEigen {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∑' m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) },
        ((∫ x : ℝ, f x * exceptionalHermiteEigen lam m.1 x) *
          (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * g x) /
          ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2) =
      ∫ x : ℝ, f x * g x := by
  let b := exceptionalHermiteHilbertBasis hlam hH
  have hp := b.tsum_inner_mul_inner (hf.toLp f) (hg.toLp g)
  have hLHS : ∀ m : { m : ℕ // m ∉ Set.range (partitionSeedDeg lam) },
      inner ℝ (hf.toLp f) (b m) * inner ℝ (b m) (hg.toLp g) =
        (∫ x : ℝ, f x * exceptionalHermiteEigen lam m.1 x) *
          (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * g x) /
          ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2 := by
    intro m
    let S := ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x ^ 2
    have hS : 0 < S := normSq_exceptionalHermiteEigen_pos hlam hH m.2
    have h1 : inner ℝ (hf.toLp f) (b m) =
        (Real.sqrt S)⁻¹ * ∫ x : ℝ, f x * exceptionalHermiteEigen lam m.1 x := by
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, coeFn_exceptionalHermiteHilbertBasis hlam hH m] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
      ring
    have h2 : inner ℝ (b m) (hg.toLp g) =
        (Real.sqrt S)⁻¹ * ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * g x := by
      rw [MeasureTheory.L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_exceptionalHermiteHilbertBasis hlam hH m, hg.coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2, RCLike.inner_apply, conj_trivial]
      ring
    rw [h1, h2]
    have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS.le
    calc ((Real.sqrt S)⁻¹ * ∫ x : ℝ, f x * exceptionalHermiteEigen lam m.1 x) *
          ((Real.sqrt S)⁻¹ * ∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * g x)
        = (∫ x : ℝ, f x * exceptionalHermiteEigen lam m.1 x) *
            (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * g x) / (Real.sqrt S * Real.sqrt S) := by
          ring
      _ = (∫ x : ℝ, f x * exceptionalHermiteEigen lam m.1 x) *
            (∫ x : ℝ, exceptionalHermiteEigen lam m.1 x * g x) / S := by rw [hsq]
  have hRHS : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x : ℝ, f x * g x := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    ring
  simp_rw [hLHS] at hp
  rwa [hRHS] at hp

end CompletenessAndBasis

end Polynomial

end
