/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Interlacing.Basic
public import PaperLib.Analysis.Matrix.SpectralPartition.DifferentialStability
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import PaperLib.Analysis.Interlacing.Obreschkoff
import PaperLib.Analysis.PolyaSchur.Basic
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Complex Mixed Characteristic Polynomials and Interlacing Families

Formalizes complex Hermitian/positive-semidefinite linear matrix pencils, complex mixed
characteristic polynomials, and interlacing-family leaf selection in the Loewner order, following
Sections 3–4 of Marcus, Spielman, and Srivastava (*Ann. of Math.* (2) 182 (2015), 327–350):

* `Matrix.linearPencilDetPoly`, `Matrix.mixedDetPoly`, `Matrix.complexMixedCharPolyShift`, and
  `Matrix.complexMixedCharPoly`, together with their real-part coefficient lifts, diagonal bridge
  identity (`Matrix.eval_complexMixedCharPoly_eq_finsetProdOneSubPDeriv_linearPencilDetPoly`),
  upper half-plane stability (`Matrix.isHalfPlaneStable_map_realPartMvPoly_linearPencilDetPoly`),
  strict positivity on the positive shifted orthant
  (`Matrix.eval_add_nonneg_realPartMvPoly_linearPencilDetPoly_pos`), and trace-over-`t` barrier
  identity (`Matrix.eval_pderiv_div_eval_realPartMvPoly_linearPencilDetPoly`).
* Expectation formula (MSS Theorem 4.1: `Matrix.complexMixedCharPolyShift_nil` and
  `Matrix.complexMixedCharPolyShift_cons_rankOne_expectation`).
* Half-plane stability, monicity, real-rootedness, and subleading trace coefficient (MSS
  Theorem 4.4: `Matrix.isHalfPlaneStable_mixedDetPoly`,
  `Matrix.complexMixedCharPolyShift_monic_and_splits`,
  `Matrix.complexMixedCharPolyShift_coeff_card_sub_one`).
* Rank-one Brändén interlacing and inductive Loewner leaf selection (MSS Theorems 3.6, 4.1, and 4.4:
  `Matrix.complexMixedCharPolyShift_brandenInterlaces_add_vecMulVec` and
  `Matrix.exists_choice_loewner_le_of_complexMixedCharPoly_roots_le`).
-/

public section

open scoped ComplexOrder Matrix MatrixOrder Polynomial

namespace Matrix

private lemma isHermitian_real_smul {d : Type*} {M : Matrix d d ℂ} (hM : M.IsHermitian)
    (r : ℝ) : ((r : ℂ) • M).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hM.eq]

private lemma isHermitian_finset_sum {κ d : Type*} (s : Finset κ) (f : κ → Matrix d d ℂ)
    (hf : ∀ k ∈ s, (f k).IsHermitian) : (∑ k ∈ s, f k).IsHermitian := by
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun k hk ↦ (hf k hk).eq

/-! ### 1. Linear Pencil Determinants and Complex Mixed Characteristic Polynomials -/

section ComplexMixedDefs

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

/-- The determinant of the multivariate complex linear matrix pencil `∑ i, Xᵢ Aᵢ`. -/
noncomputable def linearPencilDetPoly (A : ι → Matrix d d ℂ) : MvPolynomial ι ℂ :=
  (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℂ) • (A i).map MvPolynomial.C).det

/-- Definitional expansion of `Matrix.linearPencilDetPoly`. -/
theorem linearPencilDetPoly_def (A : ι → Matrix d d ℂ) :
    linearPencilDetPoly A =
      (∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℂ) • (A i).map MvPolynomial.C).det := by
  rfl

/-- Evaluating `linearPencilDetPoly A` at `z : ι → ℂ` yields `det (∑ i, z i • A i)`. -/
@[simp, grind =]
theorem eval_linearPencilDetPoly (A : ι → Matrix d d ℂ) (z : ι → ℂ) :
    MvPolynomial.eval z (linearPencilDetPoly A) = (∑ i : ι, z i • A i).det := by
  rw [linearPencilDetPoly_def, RingHom.map_det]
  congr 1; ext a b
  simp [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- If every `A i` is Hermitian, then `linearPencilDetPoly A` lifts identically from its real-part
projection. -/
theorem map_realPartMvPoly_linearPencilDetPoly {A : ι → Matrix d d ℂ}
    (hA : ∀ i, (A i).IsHermitian) :
    (MvPolynomial.realPartMvPoly (linearPencilDetPoly A)).map (algebraMap ℝ ℂ) =
      linearPencilDetPoly A := by
  refine MvPolynomial.map_realPartMvPoly_eq_self fun x ↦ ?_
  rw [eval_linearPencilDetPoly]
  have hH : (∑ i : ι, (x i : ℂ) • A i).IsHermitian :=
    isHermitian_finset_sum Finset.univ _ fun i _ ↦ isHermitian_real_smul (hA i) (x i)
  rw [← Complex.conj_eq_iff_im, ← RCLike.star_def, ← Matrix.det_conjTranspose, hH.eq]

/-- The shifted mixed determinant polynomial `det (x I - B + ∑ i, zᵢ Aᵢ)` in variables
`none` (representing `x`) and `some i` (representing `zᵢ`). -/
noncomputable def mixedDetPoly (B : Matrix d d ℂ) (A : ι → Matrix d d ℂ) :
    MvPolynomial (Option ι) ℂ :=
  ((MvPolynomial.X none : MvPolynomial (Option ι) ℂ) •
      (1 : Matrix d d (MvPolynomial (Option ι) ℂ)) - B.map MvPolynomial.C +
    ∑ i : ι, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
      (A i).map MvPolynomial.C).det

/-- Definitional expansion of `Matrix.mixedDetPoly`. -/
theorem mixedDetPoly_def (B : Matrix d d ℂ) (A : ι → Matrix d d ℂ) :
    mixedDetPoly B A =
      ((MvPolynomial.X none : MvPolynomial (Option ι) ℂ) •
          (1 : Matrix d d (MvPolynomial (Option ι) ℂ)) - B.map MvPolynomial.C +
        ∑ i : ι, (MvPolynomial.X (some i) : MvPolynomial (Option ι) ℂ) •
          (A i).map MvPolynomial.C).det := by
  rfl

/-- Evaluating `mixedDetPoly B A` at `w : Option ι → ℂ` yields
`det (w none • 1 - B + ∑ i, w (some i) • A i)`. -/
@[simp, grind =]
theorem eval_mixedDetPoly (B : Matrix d d ℂ) (A : ι → Matrix d d ℂ) (w : Option ι → ℂ) :
    MvPolynomial.eval w (mixedDetPoly B A) =
      (w none • (1 : Matrix d d ℂ) - B + ∑ i : ι, w (some i) • A i).det := by
  rw [mixedDetPoly_def, RingHom.map_det]; congr 1; ext a b
  by_cases hab : a = b <;>
    simp [hab, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- If `B` and every `A i` are Hermitian, then `mixedDetPoly B A` lifts identically from its
real-part projection. -/
theorem map_realPartMvPoly_mixedDetPoly {B : Matrix d d ℂ} (hB : B.IsHermitian)
    {A : ι → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (MvPolynomial.realPartMvPoly (mixedDetPoly B A)).map (algebraMap ℝ ℂ) = mixedDetPoly B A := by
  refine MvPolynomial.map_realPartMvPoly_eq_self fun x ↦ ?_
  rw [eval_mixedDetPoly]
  have hH : ((x none : ℂ) • (1 : Matrix d d ℂ) - B +
      ∑ i : ι, (x (some i) : ℂ) • A i).IsHermitian :=
    ((isHermitian_real_smul isHermitian_one (x none)).sub hB).add
      (isHermitian_finset_sum Finset.univ _ fun i _ ↦ isHermitian_real_smul (hA i) (x (some i)))
  rw [← Complex.conj_eq_iff_im, ← RCLike.star_def, ← Matrix.det_conjTranspose, hH.eq]

/-- The shifted complex mixed characteristic polynomial
`((∏ i, (1 - ∂_{some i})) det (x I - B + ∑ i, zᵢ Aᵢ))|_{z = 0}` as a real univariate polynomial.
-/
noncomputable def complexMixedCharPolyShift (B : Matrix d d ℂ) (A : ι → Matrix d d ℂ) : ℝ[X] :=
  MvPolynomial.aeval (Option.elim' (Polynomial.X : ℝ[X]) 0)
    (MvPolynomial.finsetProdOneSubPDeriv (Finset.univ.map ⟨some, Option.some_injective ι⟩)
      (MvPolynomial.realPartMvPoly (mixedDetPoly B A)))

/-- Definitional expansion of `Matrix.complexMixedCharPolyShift`. -/
theorem complexMixedCharPolyShift_def (B : Matrix d d ℂ) (A : ι → Matrix d d ℂ) :
    complexMixedCharPolyShift B A =
      MvPolynomial.aeval (Option.elim' (Polynomial.X : ℝ[X]) 0)
        (MvPolynomial.finsetProdOneSubPDeriv (Finset.univ.map ⟨some, Option.some_injective ι⟩)
          (MvPolynomial.realPartMvPoly (mixedDetPoly B A))) := by
  rfl

/-- The complex mixed characteristic polynomial `μ[A]` (`complexMixedCharPolyShift 0 A`). -/
noncomputable def complexMixedCharPoly (A : ι → Matrix d d ℂ) : ℝ[X] :=
  complexMixedCharPolyShift 0 A

/-- Definitional expansion of `Matrix.complexMixedCharPoly`. -/
theorem complexMixedCharPoly_def (A : ι → Matrix d d ℂ) :
    complexMixedCharPoly A = complexMixedCharPolyShift 0 A := by
  rfl

private lemma map_aeval_optionElim {ι : Type*} (p : MvPolynomial (Option ι) ℝ) :
    (MvPolynomial.aeval (Option.elim' (Polynomial.X : ℝ[X]) 0) p).map (algebraMap ℝ ℂ) =
      MvPolynomial.aeval (Option.elim' (Polynomial.X : ℂ[X]) 0) (p.map (algebraMap ℝ ℂ)) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ o hp => cases o <;> simp [hp]

/-- Complexifying `complexMixedCharPolyShift B A` moves `map (algebraMap ℝ ℂ)` inside to
`mixedDetPoly B A` whenever `B` and all `A i` are Hermitian. -/
theorem map_complexMixedCharPolyShift {B : Matrix d d ℂ} (hB : B.IsHermitian)
    {A : ι → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (complexMixedCharPolyShift B A).map (algebraMap ℝ ℂ) =
      MvPolynomial.aeval (Option.elim' (Polynomial.X : ℂ[X]) 0)
        (MvPolynomial.finsetProdOneSubPDeriv (Finset.univ.map ⟨some, Option.some_injective ι⟩)
          (mixedDetPoly B A)) := by
  rw [complexMixedCharPolyShift_def, map_aeval_optionElim, MvPolynomial.finsetProdOneSubPDeriv_map,
    map_realPartMvPoly_mixedDetPoly hB hA]

private lemma eval_aeval_optionElim {ι R : Type*} [CommRing R]
    (p : MvPolynomial (Option ι) R) (x : R) :
    (MvPolynomial.aeval (Option.elim' (Polynomial.X : R[X]) 0) p).eval x =
      MvPolynomial.eval (Option.elim' x 0) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ o hp => cases o <;> simp [hp]

private lemma eval_map_ofReal (p : ℝ[X]) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map, ← Complex.coe_algebraMap]
  simpa [RingHom.comp_id] using (Polynomial.hom_eval₂ p (RingHom.id ℝ) (algebraMap ℝ ℂ) x).symm

end ComplexMixedDefs

/-! ### 2. Bridge Identity, Positivity, and Stability of Linear Matrix Pencils -/

section BridgeAndStability

private lemma star_dotProduct_self_re_pos {d : Type*} [Fintype d] {u : d → ℂ} (hu : u ≠ 0) :
    0 < (star u ⬝ᵥ u).re := by
  have heq : (star u ⬝ᵥ u).re = ∑ a : d, Complex.normSq (u a) := by
    simp only [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]; ring
  rw [heq]; obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  exact Finset.sum_pos' (fun b _ ↦ Complex.normSq_nonneg (u b))
    ⟨a, Finset.mem_univ a, Complex.normSq_pos.mpr ha⟩

private lemma star_dotProduct_isHermitian_im_zero {d : Type*} [Fintype d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) (u : d → ℂ) : (star u ⬝ᵥ (M *ᵥ u)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← RCLike.star_def]
  calc star (star u ⬝ᵥ (M *ᵥ u)) = star (M *ᵥ u) ⬝ᵥ u := by rw [star_dotProduct, star_star]
    _ = star u ⬝ᵥ (Mᴴ *ᵥ u) := by rw [star_mulVec, dotProduct_mulVec]
    _ = star u ⬝ᵥ (M *ᵥ u) := by rw [hM.eq]

private lemma im_star_dotProduct_sum_smul {ι d : Type*} [Fintype ι] [Fintype d]
    {A : ι → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian) (z : ι → ℂ) (u : d → ℂ) :
    (star u ⬝ᵥ ((∑ i : ι, z i • A i) *ᵥ u)).im =
      ∑ i : ι, (z i).im * (star u ⬝ᵥ (A i *ᵥ u)).re := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    Complex.im_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Complex.mul_im, star_dotProduct_isHermitian_im_zero (hA i) u, mul_zero, zero_add]

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_det_add_smul {d : Type*} [Fintype d] [DecidableEq d]
    (M H : Matrix d d ℂ) :
    HasDerivAt (fun s : ℂ ↦ (M + s • H).det) (M.adjugate * H).trace 0 := by
  have hf := (Matrix.differentiable_det (𝕜 := ℂ) M).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
    (((hasDerivAt_id (0 : ℂ)).smul_const H).const_add M) (by simp)
  change HasDerivAt (fun x : ℂ ↦ (M + id x • H).det) (fderiv ℂ Matrix.det M ((1 : ℂ) • H)) 0 at hf
  rw [Matrix.fderiv_det_apply_adjugate] at hf; simpa only [id_eq, one_smul] using hf

private lemma eval_pderiv_eq_trace_adjugate {α d : Type*} [DecidableEq α] [Fintype d]
    [DecidableEq d] (f : MvPolynomial α ℂ) (i : α) (w : α → ℂ) (M H : Matrix d d ℂ)
    (heq : ∀ s : ℂ, MvPolynomial.eval (Function.update w i (w i + s)) f = (M + s • H).det) :
    MvPolynomial.eval w (MvPolynomial.pderiv i f) = (M.adjugate * H).trace := by
  let p := MvPolynomial.coordSlice i w f
  have hpeq : (fun s : ℂ ↦ p.eval (w i + s)) = fun s : ℂ ↦ (M + s • H).det :=
    _root_.funext fun s ↦ (MvPolynomial.eval_coordSlice i w f (w i + s)).trans (heq s)
  have hp := (p.hasDerivAt (w i + 0)).comp 0 ((hasDerivAt_id (0 : ℂ)).const_add (w i))
  have hval : p.derivative.eval (w i) = MvPolynomial.eval w (MvPolynomial.pderiv i f) :=
    MvPolynomial.eval_derivative_coordSlice_self i w f
  exact (by rw [← hpeq]; simpa [Function.comp_def, add_zero, mul_one, hval] using hp :
    HasDerivAt (fun s : ℂ ↦ (M + s • H).det)
      (MvPolynomial.eval w (MvPolynomial.pderiv i f)) 0).unique (hasDerivAt_det_add_smul M H)

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

private lemma mixedDetPoly_zero_eq_aeval_add {A : ι → Matrix d d ℂ} (hsum : ∑ i, A i = 1) :
    mixedDetPoly 0 A =
      MvPolynomial.aeval
        (fun i ↦ MvPolynomial.X none + MvPolynomial.X (some i) : ι → MvPolynomial (Option ι) ℂ)
        (linearPencilDetPoly A) := by
  rw [mixedDetPoly_def, linearPencilDetPoly_def, Matrix.map_zero _ MvPolynomial.C_0, sub_zero,
    AlgHom.map_det]; congr 1; refine Matrix.ext fun a b ↦ ?_
  have hsumC : ∑ i : ι, (A i).map MvPolynomial.C =
      (1 : Matrix d d (MvPolynomial (Option ι) ℂ)) := by
    refine Matrix.ext fun u v ↦ ?_
    have h : ∑ i : ι, A i u v = (1 : Matrix d d ℂ) u v := by
      simpa [Matrix.sum_apply] using congrFun (congrFun hsum u) v
    simp only [Matrix.sum_apply, Matrix.map_apply, ← map_sum, h]
    by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
  rw [Matrix.add_apply, show ((MvPolynomial.X none : MvPolynomial (Option ι) ℂ) •
      (1 : Matrix d d (MvPolynomial (Option ι) ℂ))) a b =
      MvPolynomial.X none * (∑ i : ι, (A i).map MvPolynomial.C) a b by
      rw [hsumC, Matrix.smul_apply, smul_eq_mul]]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    AlgHom.mapMatrix_apply, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq, Finset.mul_sum, add_mul, ← Finset.sum_add_distrib]

/-- **Bridge identity:** when `∑ i, A i = 1` and each `A i` is Hermitian, evaluating
`Matrix.complexMixedCharPoly A` at `x : ℝ` agrees with evaluating
`MvPolynomial.finsetProdOneSubPDeriv Finset.univ (MvPolynomial.realPartMvPoly
(linearPencilDetPoly A))` at the diagonal point `fun _ ↦ x`. -/
theorem eval_complexMixedCharPoly_eq_finsetProdOneSubPDeriv_linearPencilDetPoly
    {A : ι → Matrix d d ℂ} (hsum : ∑ i, A i = 1) (hA : ∀ i, (A i).IsHermitian) (x : ℝ) :
    (complexMixedCharPoly A).eval x =
      MvPolynomial.eval (fun _ ↦ x) (MvPolynomial.finsetProdOneSubPDeriv Finset.univ
        (MvPolynomial.realPartMvPoly (linearPencilDetPoly A))) := by
  have heval (g : MvPolynomial ι ℂ) :
      MvPolynomial.eval (Option.elim' (x : ℂ) 0) (MvPolynomial.aeval (fun i ↦
        MvPolynomial.X none + MvPolynomial.X (some i) : ι → MvPolynomial (Option ι) ℂ) g) =
        MvPolynomial.eval (fun _ : ι ↦ (x : ℂ)) g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ i hp => simp [hp]
  refine Complex.ofReal_injective ?_
  calc (((complexMixedCharPoly A).eval x : ℝ) : ℂ)
      = ((complexMixedCharPoly A).map (algebraMap ℝ ℂ)).eval (x : ℂ) :=
        (eval_map_ofReal (complexMixedCharPoly A) x).symm
    _ = MvPolynomial.eval (Option.elim' (x : ℂ) 0)
          (MvPolynomial.finsetProdOneSubPDeriv (Finset.univ.map ⟨some, Option.some_injective ι⟩)
            (mixedDetPoly 0 A)) := by
        rw [complexMixedCharPoly_def, map_complexMixedCharPolyShift Matrix.isHermitian_zero hA,
          eval_aeval_optionElim]
    _ = MvPolynomial.eval (fun _ : ι ↦ (x : ℂ))
          (MvPolynomial.finsetProdOneSubPDeriv Finset.univ (linearPencilDetPoly A)) := by
        rw [mixedDetPoly_zero_eq_aeval_add hsum,
          MvPolynomial.finsetProdOneSubPDeriv_aeval_add_X_none, heval]
    _ = MvPolynomial.eval (fun _ : ι ↦ (x : ℂ))
          ((MvPolynomial.finsetProdOneSubPDeriv Finset.univ
            (MvPolynomial.realPartMvPoly (linearPencilDetPoly A))).map (algebraMap ℝ ℂ)) := by
        rw [MvPolynomial.finsetProdOneSubPDeriv_map, map_realPartMvPoly_linearPencilDetPoly hA]
    _ = _ := by
        rw [MvPolynomial.eval_map]
        exact (MvPolynomial.hom_eval₂ _ (RingHom.id ℝ) (algebraMap ℝ ℂ) (fun _ ↦ x)).symm

/-- For a family of positive-semidefinite matrices summing to `1`, the real-part lift of
`linearPencilDetPoly A` is upper half-plane stable over `ℂ`. -/
theorem isHalfPlaneStable_map_realPartMvPoly_linearPencilDetPoly
    {A : ι → Matrix d d ℂ} (hsum : ∑ i, A i = 1) (hA : ∀ i, (A i).PosSemidef) :
    ((MvPolynomial.realPartMvPoly (linearPencilDetPoly A)).map
      (algebraMap ℝ ℂ)).IsHalfPlaneStable := by
  rw [map_realPartMvPoly_linearPencilDetPoly (fun i ↦ (hA i).isHermitian)]
  refine MvPolynomial.isHalfPlaneStable_iff_forall.mpr fun z hz hzero ↦ ?_
  rw [eval_linearPencilDetPoly] at hzero
  obtain ⟨u, hu, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have him_zero := congrArg Complex.im (by rw [hMu, dotProduct_zero] :
    star u ⬝ᵥ ((∑ i : ι, z i • A i) *ᵥ u) = 0)
  rw [Complex.zero_im, im_star_dotProduct_sum_smul (fun i ↦ (hA i).isHermitian)] at him_zero
  have hsum_re : ∑ i : ι, (star u ⬝ᵥ (A i *ᵥ u)).re = (star u ⬝ᵥ u).re := by
    rw [← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, hsum, Matrix.one_mulVec]
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, 0 < (star u ⬝ᵥ (A i *ᵥ u)).re := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hall i,
      star_dotProduct_self_re_pos hu]
  have hsum_pos : 0 < ∑ i : ι, (z i).im * (star u ⬝ᵥ (A i *ᵥ u)).re := Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (hz i).le (RCLike.nonneg_iff.mp ((hA i).dotProduct_mulVec_nonneg u)).1)
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hz i₀) hi₀⟩
  linarith

/-- For `A` positive semidefinite with `∑ i, A i = 1`, `realPartMvPoly (linearPencilDetPoly A)`
is strictly positive at any point `i ↦ t + s i` with `t > 0` and `∀ i, 0 ≤ s i`. -/
theorem eval_add_nonneg_realPartMvPoly_linearPencilDetPoly_pos
    {A : ι → Matrix d d ℂ} (hsum : ∑ i, A i = 1) (hA : ∀ i, (A i).PosSemidef)
    {t : ℝ} (ht : 0 < t) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    0 < MvPolynomial.eval (fun i ↦ t + s i)
      (MvPolynomial.realPartMvPoly (linearPencilDetPoly A)) := by
  rw [MvPolynomial.eval_realPartMvPoly, eval_linearPencilDetPoly]
  have hsumM : ∑ i : ι, ((t + s i : ℝ) : ℂ) • A i =
      (t : ℂ) • (1 : Matrix d d ℂ) + ∑ i : ι, (s i : ℂ) • A i := by
    simp only [Complex.ofReal_add, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hsum]
  set M : Matrix d d ℂ := (t : ℂ) • (1 : Matrix d d ℂ) + ∑ i : ι, (s i : ℂ) • A i
  have hM_pd : M.PosDef :=
    (by simpa [← Complex.real_smul] using Matrix.PosDef.one.smul ht :
      ((t : ℂ) • (1 : Matrix d d ℂ)).PosDef).add_posSemidef
      (posSemidef_sum Finset.univ fun i _ ↦ by
        simpa [← Complex.real_smul] using (hA i).smul (hs i))
  rw [hsumM]
  simpa [RCLike.re_eq_complex_re] using (RCLike.pos_iff.mp hM_pd.det_pos).1

/-- For `A` positive semidefinite with `∑ i, A i = 1`, `realPartMvPoly (linearPencilDetPoly A)`
does not vanish at any point `i ↦ t + s i` with `t > 0` and `∀ i, 0 ≤ s i`. -/
theorem eval_add_nonneg_realPartMvPoly_linearPencilDetPoly_ne_zero
    {A : ι → Matrix d d ℂ} (hsum : ∑ i, A i = 1) (hA : ∀ i, (A i).PosSemidef)
    {t : ℝ} (ht : 0 < t) {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    MvPolynomial.eval (fun i ↦ t + s i)
      (MvPolynomial.realPartMvPoly (linearPencilDetPoly A)) ≠ 0 :=
  (eval_add_nonneg_realPartMvPoly_linearPencilDetPoly_pos hsum hA ht hs).ne'

/-- **Trace-over-`t` barrier identity:** when `∑ i, A i = 1` and each `A i` is Hermitian, for
every `t > 0`, `∂ᵢ Q(t, ..., t) / Q(t, ..., t) = Tr(A i).re / t` where
`Q = realPartMvPoly (linearPencilDetPoly A)`. -/
theorem eval_pderiv_div_eval_realPartMvPoly_linearPencilDetPoly
    {A : ι → Matrix d d ℂ} (hsum : ∑ i, A i = 1) (hA : ∀ i, (A i).IsHermitian)
    {t : ℝ} (ht : 0 < t) (i : ι) :
    MvPolynomial.eval (fun _ ↦ t)
        (MvPolynomial.pderiv i (MvPolynomial.realPartMvPoly (linearPencilDetPoly A))) /
      MvPolynomial.eval (fun _ ↦ t) (MvPolynomial.realPartMvPoly (linearPencilDetPoly A)) =
      (A i).trace.re / t := by
  classical
  let Qℂ := linearPencilDetPoly A; let M₀ : Matrix d d ℂ := (t : ℂ) • (1 : Matrix d d ℂ)
  have hM₀ : ∑ j : ι, (t : ℂ) • A j = M₀ := by rw [← Finset.smul_sum, hsum]
  have hM₀_det : M₀.det = (t : ℂ) ^ Fintype.card d := by simp [M₀]
  have hM₀_adj : M₀.adjugate = (M₀.det * (t : ℂ)⁻¹) • (1 : Matrix d d ℂ) := by
    have hinv := congrArg (fun X ↦ (t : ℂ)⁻¹ • X)
      (by simpa [M₀, Matrix.mul_smul] using Matrix.adjugate_mul M₀ :
        (t : ℂ) • M₀.adjugate = M₀.det • (1 : Matrix d d ℂ))
    rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_smul,
      smul_smul, mul_comm] at hinv
  have hpderivℂ : MvPolynomial.eval (fun _ ↦ (t : ℂ)) (MvPolynomial.pderiv i Qℂ) =
      (M₀.adjugate * A i).trace := by
    refine eval_pderiv_eq_trace_adjugate Qℂ i (fun _ ↦ (t : ℂ)) M₀ (A i) fun s ↦ ?_
    rw [eval_linearPencilDetPoly]; congr 1
    rw [← hM₀, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    exact (Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp [add_smul])
  have htr : ((A i).trace.re : ℂ) = (A i).trace := Complex.ext rfl <| by
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    exact (Finset.sum_eq_zero fun a _ ↦ Complex.conj_eq_iff_im.mp
      ((congrFun Complex.star_def _).symm.trans ((hA i).apply a a))).symm
  have hp_re : MvPolynomial.eval (fun _ ↦ t)
      (MvPolynomial.pderiv i (MvPolynomial.realPartMvPoly Qℂ)) =
      t ^ Fintype.card d * t⁻¹ * (A i).trace.re := by
    rw [MvPolynomial.pderiv_realPartMvPoly, MvPolynomial.eval_realPartMvPoly, hpderivℂ, hM₀_adj,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, hM₀_det, ← htr]; norm_cast
  have hQ_re : MvPolynomial.eval (fun _ ↦ t) (MvPolynomial.realPartMvPoly Qℂ) =
      t ^ Fintype.card d := by
    rw [MvPolynomial.eval_realPartMvPoly, eval_linearPencilDetPoly, hM₀, hM₀_det]; norm_cast
  rw [hp_re, hQ_re, div_eq_mul_inv]; field_simp [ht.ne']

end BridgeAndStability

/-! ### 3. Expectation Formula (MSS Theorem 4.1) -/

section ExpectationFormula

private lemma isHermitian_vecMulVec_self_star {d : Type*} (v : d → ℂ) :
    (vecMulVec v (star v)).IsHermitian := by rw [IsHermitian, conjTranspose_vecMulVec, star_star]

private lemma trace_adjugate_mul_vecMulVec {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix d d ℂ) (u v : d → ℂ) :
    (M.adjugate * vecMulVec u v).trace = v ⬝ᵥ (M.adjugate *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eval_pderiv_some_mixedDetPoly {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (B : Matrix d d ℂ) (A : ι → Matrix d d ℂ) (i : ι) (w : Option ι → ℂ)
    (hwi : w (some i) = 0) :
    MvPolynomial.eval w (MvPolynomial.pderiv (some i) (mixedDetPoly B A)) =
      ((w none • (1 : Matrix d d ℂ) - B + ∑ j : ι, w (some j) • A j).adjugate * A i).trace := by
  classical
  refine eval_pderiv_eq_trace_adjugate (mixedDetPoly B A) (some i) w _ (A i) fun s ↦ ?_
  rw [eval_mixedDetPoly]; congr 1
  have hsum : ∑ j : ι, Function.update w (some i) (w (some i) + s) (some j) • A j =
      (∑ j : ι, w (some j) • A j) + s • A i := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    exact (Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp [hwi])
  rw [Function.update_of_ne (Option.some_ne_none i).symm, hsum]; simp only [sub_eq_add_neg]; abel

private noncomputable def tailAlgHom (m : ℕ) :
    MvPolynomial (Option (Fin (m + 1))) ℂ →ₐ[ℂ] MvPolynomial (Option (Fin m)) ℂ :=
  MvPolynomial.aeval (Option.elim' (MvPolynomial.X none)
    (Fin.cases (0 : MvPolynomial (Option (Fin m)) ℂ) fun j ↦ MvPolynomial.X (some j)))

private lemma pderiv_succ_tailAlgHom {m : ℕ} (i : Fin m)
    (g : MvPolynomial (Option (Fin (m + 1))) ℂ) :
    tailAlgHom m (MvPolynomial.pderiv (some i.succ) g) =
      MvPolynomial.pderiv (some i) (tailAlgHom m g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X _ o hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, MvPolynomial.pderiv_mul]
    congr 1; rcases o with _ | j
    · simp [tailAlgHom, MvPolynomial.pderiv_X_of_ne (Option.some_ne_none _).symm]
    · induction j using Fin.cases with
      | zero => simp [tailAlgHom, MvPolynomial.pderiv_X_of_ne
          (fun h ↦ Fin.succ_ne_zero i (Option.some.inj h).symm)]
      | succ k =>
        by_cases hki : k = i
        · subst hki; simp [tailAlgHom]
        · simp [tailAlgHom, MvPolynomial.pderiv_X_of_ne
            (fun h ↦ hki (Fin.succ_inj.mp (Option.some.inj h))),
            MvPolynomial.pderiv_X_of_ne (fun h ↦ hki (Option.some.inj h))]

/-- For an empty family of matrices, `complexMixedCharPolyShift B Fin.elim0` complexifies to
`B.charpoly`. -/
theorem complexMixedCharPolyShift_nil {d : Type*} [Fintype d] [DecidableEq d]
    {B : Matrix d d ℂ} (hB : B.IsHermitian) :
    (complexMixedCharPolyShift B (Fin.elim0 : Fin 0 → Matrix d d ℂ)).map (algebraMap ℝ ℂ) =
      B.charpoly := by
  rw [map_complexMixedCharPolyShift hB (fun i ↦ Fin.elim0 i)]
  have huniv :
      (Finset.univ : Finset (Fin 0)).map ⟨some, Option.some_injective (Fin 0)⟩ = ∅ := by simp
  rw [huniv, MvPolynomial.finsetProdOneSubPDeriv_empty, mixedDetPoly_def, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, AlgHom.map_det, Matrix.charpoly]
  congr 1; exact Matrix.ext fun a b ↦ by
    by_cases hab : a = b <;> simp [Matrix.charmatrix, Matrix.scalar_apply, hab]

/-- **MSS Theorem 4.1 (Expectation formula):** if `A 0 = ∑ j, p j • (v j) (v j)^*` is an affine
combination with `∑ j, p j = 1` of rank-one matrices, then
`complexMixedCharPolyShift B A = ∑ j, p j * complexMixedCharPolyShift (B + (v j) (v j)^*)
(Fin.tail A)`. -/
theorem complexMixedCharPolyShift_cons_rankOne_expectation
    {d : Type*} [Fintype d] [DecidableEq d] {m : ℕ} {B : Matrix d d ℂ} (hB : B.IsHermitian)
    {A : Fin (m + 1) → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian)
    {κ : Type*} [Fintype κ] (p : κ → ℝ) (v : κ → d → ℂ)
    (hsum : ∑ j : κ, p j = 1)
    (hA0 : A 0 = ∑ j : κ, (p j : ℂ) • vecMulVec (v j) (star (v j))) :
    complexMixedCharPolyShift B A =
      ∑ j : κ, Polynomial.C (p j) *
        complexMixedCharPolyShift (B + vecMulVec (v j) (star (v j))) (Fin.tail A) := by
  have hφ_oneSub_0 :
      tailAlgHom m (MvPolynomial.oneSubPDeriv (some (0 : Fin (m + 1))) (mixedDetPoly B A)) =
        ∑ j : κ, MvPolynomial.C (p j : ℂ) *
          mixedDetPoly (B + vecMulVec (v j) (star (v j))) (Fin.tail A) := by
    refine MvPolynomial.funext fun w ↦ ?_
    let w' : Option (Fin (m + 1)) → ℂ := Option.elim' (w none) (Fin.cases 0 (fun i ↦ w (some i)))
    have hev_φ (g : MvPolynomial (Option (Fin (m + 1))) ℂ) :
        MvPolynomial.eval w (tailAlgHom m g) = MvPolynomial.eval w' g := by
      induction g using MvPolynomial.induction_on with
      | C c => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ o hp =>
        rw [map_mul, map_mul, hp]; rcases o with _ | j
        · simp [tailAlgHom, w']
        · induction j using Fin.cases <;> simp [tailAlgHom, w']
    let M : Matrix d d ℂ :=
      w none • (1 : Matrix d d ℂ) - B + ∑ i : Fin m, w (some i) • Fin.tail A i
    have hM' : w' none • (1 : Matrix d d ℂ) - B + ∑ j : Fin (m + 1), w' (some j) • A j = M := by
      simp [M, w', Fin.sum_univ_succ, Fin.tail]
    have hLHS : MvPolynomial.eval w
        (tailAlgHom m (MvPolynomial.oneSubPDeriv (some (0 : Fin (m + 1))) (mixedDetPoly B A))) =
        M.det - (M.adjugate * A 0).trace := by
      rw [MvPolynomial.oneSubPDeriv_apply, map_sub, map_sub, hev_φ, hev_φ, eval_mixedDetPoly,
        hM', eval_pderiv_some_mixedDetPoly B A 0 w' (by simp [w']), hM']
    have hRHS : MvPolynomial.eval w (∑ j : κ, MvPolynomial.C (p j : ℂ) *
          mixedDetPoly (B + vecMulVec (v j) (star (v j))) (Fin.tail A)) =
        M.det - (M.adjugate * A 0).trace := by
      simp only [map_sum, map_mul, MvPolynomial.eval_C, eval_mixedDetPoly]
      have hdiff (j : κ) : (w none • (1 : Matrix d d ℂ) - (B + vecMulVec (v j) (star (v j))) +
            ∑ i : Fin m, w (some i) • Fin.tail A i).det =
          M.det - star (v j) ⬝ᵥ (M.adjugate *ᵥ v j) := by
        rw [show w none • (1 : Matrix d d ℂ) - (B + vecMulVec (v j) (star (v j))) +
              ∑ i : Fin m, w (some i) • Fin.tail A i = M - vecMulVec (v j) (star (v j)) by
            simp only [M]; abel, Matrix.det_sub_vecMulVec_adjugate]
      simp_rw [hdiff, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [show (∑ j : κ, (p j : ℂ)) = 1 by rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one],
        one_mul]
      congr 1; rw [hA0, Matrix.mul_sum, Matrix.trace_sum]
      exact (Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_adjugate_mul_vecMulVec]).symm
    rw [hLHS, hRHS]
  have hφ_prod (s : Finset (Fin m)) (g : MvPolynomial (Option (Fin (m + 1))) ℂ) :
      tailAlgHom m (MvPolynomial.finsetProdOneSubPDeriv
        (s.map ⟨some ∘ Fin.succ, (Option.some_injective _).comp (Fin.succ_injective m)⟩) g) =
      MvPolynomial.finsetProdOneSubPDeriv (s.map ⟨some, Option.some_injective (Fin m)⟩)
        (tailAlgHom m g) := by
    classical
    induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
      rw [Finset.map_insert, Finset.map_insert,
        MvPolynomial.finsetProdOneSubPDeriv_insert (by simp [hi]),
        MvPolynomial.finsetProdOneSubPDeriv_insert (by simp [hi]),
        MvPolynomial.oneSubPDeriv_apply, MvPolynomial.oneSubPDeriv_apply, map_sub,
        show (⟨some ∘ Fin.succ, (Option.some_injective _).comp (Fin.succ_injective m)⟩ :
          Fin m ↪ Option (Fin (m + 1))) i = some i.succ from rfl,
        show (⟨some, Option.some_injective (Fin m)⟩ : Fin m ↪ Option (Fin m)) i =
          some i from rfl, pderiv_succ_tailAlgHom, ih]
  have huniv :
      (Finset.univ : Finset (Fin (m + 1))).map ⟨some, Option.some_injective (Fin (m + 1))⟩ =
        insert (some (0 : Fin (m + 1))) ((Finset.univ : Finset (Fin m)).map
          ⟨some ∘ Fin.succ, (Option.some_injective _).comp (Fin.succ_injective m)⟩) := by
    ext o; rcases o with _ | j
    · simp
    · induction j using Fin.cases <;> simp
  have hnot : some (0 : Fin (m + 1)) ∉ (Finset.univ : Finset (Fin m)).map
      ⟨some ∘ Fin.succ, (Option.some_injective _).comp (Fin.succ_injective m)⟩ := by simp
  have haeval_φ (g : MvPolynomial (Option (Fin (m + 1))) ℂ) :
      MvPolynomial.aeval (Option.elim' (Polynomial.X : ℂ[X]) 0) (tailAlgHom m g) =
        MvPolynomial.aeval (Option.elim' (Polynomial.X : ℂ[X]) 0) g := by
    induction g using MvPolynomial.induction_on with
    | C c => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ o hp =>
      rw [map_mul, map_mul, hp]; rcases o with _ | j
      · simp [tailAlgHom]
      · induction j using Fin.cases <;> simp [tailAlgHom]
  refine Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective ?_
  rw [map_complexMixedCharPolyShift hB hA, Polynomial.map_sum]
  simp_rw [Polynomial.map_mul, Polynomial.map_C, Complex.coe_algebraMap]
  have hRHS_map : (∑ j : κ, Polynomial.C (p j : ℂ) * (complexMixedCharPolyShift
        (B + vecMulVec (v j) (star (v j))) (Fin.tail A)).map (algebraMap ℝ ℂ)) =
      MvPolynomial.aeval (Option.elim' (Polynomial.X : ℂ[X]) 0)
        (MvPolynomial.finsetProdOneSubPDeriv
          ((Finset.univ : Finset (Fin m)).map ⟨some, Option.some_injective (Fin m)⟩)
          (∑ j : κ, MvPolynomial.C (p j : ℂ) *
            mixedDetPoly (B + vecMulVec (v j) (star (v j))) (Fin.tail A))) := by
    rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show MvPolynomial.C (p j : ℂ) *
          mixedDetPoly (B + vecMulVec (v j) (star (v j))) (Fin.tail A) =
        (p j : ℂ) • mixedDetPoly (B + vecMulVec (v j) (star (v j))) (Fin.tail A) by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq],
      LinearMap.map_smul, map_smul, Algebra.smul_def, Polynomial.algebraMap_eq,
      map_complexMixedCharPolyShift (hB.add (isHermitian_vecMulVec_self_star (v j)))
        (show ∀ i : Fin m, (Fin.tail A i).IsHermitian from fun i ↦ hA i.succ)]
  rw [hRHS_map, ← hφ_oneSub_0, ← hφ_prod, MvPolynomial.finsetProdOneSubPDeriv_commute_oneSubPDeriv,
    ← MvPolynomial.finsetProdOneSubPDeriv_insert hnot, ← huniv, haeval_φ]

end ExpectationFormula

/-! ### 4. Half-Plane Stability and Real-Rootedness (MSS Theorem 4.4) -/

section HalfPlaneStabilityAndRealRootedness

/-- **MSS Theorem 4.4 (Half-plane stability):** for Hermitian `B` and positive-semidefinite
`A i`, `mixedDetPoly B A` is upper half-plane stable over `ℂ`. -/
theorem isHalfPlaneStable_mixedDetPoly {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {B : Matrix d d ℂ} (hB : B.IsHermitian)
    {A : ι → Matrix d d ℂ} (hA : ∀ i, (A i).PosSemidef) :
    (mixedDetPoly B A).IsHalfPlaneStable := by
  refine MvPolynomial.isHalfPlaneStable_iff_forall.mpr fun w hw hzero ↦ ?_
  rw [eval_mixedDetPoly] at hzero
  obtain ⟨u, hu, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
  have him0 := congrArg Complex.im (by rw [hMu, dotProduct_zero] :
    star u ⬝ᵥ ((w none • (1 : Matrix d d ℂ) - B + ∑ i : ι, w (some i) • A i) *ᵥ u) = 0)
  have h1 : (star u ⬝ᵥ ((w none • (1 : Matrix d d ℂ)) *ᵥ u)).im =
      (w none).im * (star u ⬝ᵥ u).re := by
    have h1im : (star u ⬝ᵥ u).im = 0 := by
      simpa using star_dotProduct_isHermitian_im_zero Matrix.isHermitian_one u
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_im,
      h1im, mul_zero, zero_add]
  rw [Complex.zero_im, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add, dotProduct_sub,
    Complex.add_im, Complex.sub_im, h1, star_dotProduct_isHermitian_im_zero hB u, sub_zero,
    im_star_dotProduct_sum_smul (fun i ↦ (hA i).isHermitian)] at him0
  have hterm : 0 ≤ ∑ i : ι, (w (some i)).im * (star u ⬝ᵥ (A i *ᵥ u)).re :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hw (some i)).le (RCLike.nonneg_iff.mp ((hA i).dotProduct_mulVec_nonneg u)).1
  linarith [mul_pos (hw none) (star_dotProduct_self_re_pos hu)]

private lemma coeff_optionEquivLeft_pderiv_some {ι : Type*} (i : ι)
    (g : MvPolynomial (Option ι) ℂ) (k : ℕ) :
    (MvPolynomial.optionEquivLeft ℂ ι (MvPolynomial.pderiv (some i) g)).coeff k =
      MvPolynomial.pderiv i ((MvPolynomial.optionEquivLeft ℂ ι g).coeff k) := by
  induction g using MvPolynomial.induction_on generalizing k with
  | C c => simp [Polynomial.coeff_C]; split_ifs <;> simp
  | add _ _ hp hq => simp [hp, hq]
  | mul_X p o hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, Polynomial.coeff_add, map_mul]
    rcases o with _ | j
    · rw [MvPolynomial.pderiv_X_of_ne (Option.some_ne_none i).symm, map_zero, mul_zero,
        Polynomial.coeff_zero, add_zero, MvPolynomial.optionEquivLeft_X_none]
      cases k with | zero => simp | succ k => simp [hp k]
    · rw [MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_mul_C]
      by_cases hji : j = i
      · subst hji; rw [MvPolynomial.pderiv_X_self, map_one, mul_one, Polynomial.coeff_mul_C,
          hp k, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one]
      · rw [MvPolynomial.pderiv_X_of_ne (fun h ↦ hji (Option.some.inj h)), map_zero, mul_zero,
          Polynomial.coeff_zero, add_zero, Polynomial.coeff_mul_C, hp k, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_of_ne hji, mul_zero, add_zero]

private lemma coeff_optionEquivLeft_finsetProdOneSubPDeriv {ι : Type*} (s : Finset ι)
    (g : MvPolynomial (Option ι) ℂ) (k : ℕ) :
    (MvPolynomial.optionEquivLeft ℂ ι
      (MvPolynomial.finsetProdOneSubPDeriv (s.map ⟨some, Option.some_injective ι⟩) g)).coeff k =
      MvPolynomial.finsetProdOneSubPDeriv s ((MvPolynomial.optionEquivLeft ℂ ι g).coeff k) := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
    rw [Finset.map_insert, MvPolynomial.finsetProdOneSubPDeriv_insert (by simp [hi]),
      MvPolynomial.finsetProdOneSubPDeriv_insert hi, MvPolynomial.oneSubPDeriv_apply,
      MvPolynomial.oneSubPDeriv_apply, map_sub, Polynomial.coeff_sub,
      show (⟨some, Option.some_injective ι⟩ : ι ↪ Option ι) i = some i from rfl,
      coeff_optionEquivLeft_pderiv_some, ih]

private lemma aeval_optionElim_eq_map_optionEquivLeft {ι : Type*}
    (g : MvPolynomial (Option ι) ℂ) :
    MvPolynomial.aeval (Option.elim' (Polynomial.X : ℂ[X]) 0) g =
      (MvPolynomial.optionEquivLeft ℂ ι g).map (MvPolynomial.eval 0) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ o hp => cases o <;> simp [hp]

private lemma optionEquivLeft_mixedDetPoly {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    (B : Matrix d d ℂ) (A : ι → Matrix d d ℂ) :
    MvPolynomial.optionEquivLeft ℂ ι (mixedDetPoly B A) =
      (B.map MvPolynomial.C -
        ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℂ) • (A i).map MvPolynomial.C).charpoly := by
  rw [mixedDetPoly_def, AlgEquiv.map_det, Matrix.charpoly]; congr 1
  refine Matrix.ext fun a b ↦ ?_
  by_cases hab : a = b <;>
    simp [Matrix.charmatrix, Matrix.scalar_apply, hab, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_C,
      sub_eq_add_neg] <;> abel

private lemma finsetProdOneSubPDeriv_C {ι R : Type*} [CommRing R] (s : Finset ι) (c : R) :
    MvPolynomial.finsetProdOneSubPDeriv s (MvPolynomial.C c : MvPolynomial ι R) =
      MvPolynomial.C c := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert i s hi ih =>
    rw [MvPolynomial.finsetProdOneSubPDeriv_insert hi, ih, MvPolynomial.oneSubPDeriv_apply,
      MvPolynomial.pderiv_C, sub_zero]

private lemma eval_zero_finsetProdOneSubPDeriv_X_mul_C {ι R : Type*} [Fintype ι] [CommRing R]
    (i : ι) (c : R) :
    MvPolynomial.eval (0 : ι → R) (MvPolynomial.finsetProdOneSubPDeriv Finset.univ
      (MvPolynomial.X i * MvPolynomial.C c : MvPolynomial ι R)) = -c := by
  classical
  have h1 : MvPolynomial.oneSubPDeriv i (MvPolynomial.X i * MvPolynomial.C c : MvPolynomial ι R) =
      MvPolynomial.X i * MvPolynomial.C c - MvPolynomial.C c := by
    rw [MvPolynomial.oneSubPDeriv_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_C, mul_zero, add_zero, one_mul]
  rw [MvPolynomial.finsetProdOneSubPDeriv_erase (Finset.mem_univ i),
    ← MvPolynomial.finsetProdOneSubPDeriv_commute_oneSubPDeriv, h1, map_sub,
    MvPolynomial.finsetProdOneSubPDeriv_X_mul_of_notMem _ (Finset.notMem_erase i _),
    finsetProdOneSubPDeriv_C]; simp

private lemma coeff_complexMixedCharPolyShift_eq {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] {B : Matrix d d ℂ} (hB : B.IsHermitian)
    {A : ι → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian) (k : ℕ) :
    (((complexMixedCharPolyShift B A).coeff k : ℝ) : ℂ) =
      MvPolynomial.eval (0 : ι → ℂ)
        (MvPolynomial.finsetProdOneSubPDeriv (Finset.univ : Finset ι)
          ((B.map MvPolynomial.C -
            ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℂ) •
              (A i).map MvPolynomial.C).charpoly.coeff k)) := by
  rw [← Complex.coe_algebraMap, ← Polynomial.coeff_map, map_complexMixedCharPolyShift hB hA,
    aeval_optionElim_eq_map_optionEquivLeft, Polynomial.coeff_map,
    coeff_optionEquivLeft_finsetProdOneSubPDeriv, optionEquivLeft_mixedDetPoly]

private lemma splits_of_eval_diag_eq_stable {α : Type*} (q : ℝ[X]) (P : MvPolynomial α ℂ)
    (hP : P = 0 ∨ P.IsHalfPlaneStable)
    (hev : ∀ z : ℂ, MvPolynomial.eval (fun _ ↦ z) P = Polynomial.aeval z q) : q.Splits := by
  rcases hP with rfl | hst
  · have hq0 : q = 0 := Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (Polynomial.funext fun z ↦ by
        rw [Polynomial.eval_map_algebraMap, ← hev z, map_zero, Polynomial.map_zero,
          Polynomial.eval_zero])
    exact hq0 ▸ Polynomial.Splits.zero
  · exact (Polynomial.isRealHyperbolic_iff_splits).mp
      (Polynomial.isRealHyperbolic_of_aeval_ne_zero_of_im_pos fun z hz ↦ by
        rw [← hev z]; exact hst.eval_ne_zero fun _ ↦ hz)

/-- **MSS Theorem 4.4 (Monicity, degree, and real-rootedness):** for Hermitian `B` and
positive-semidefinite `A i`, `complexMixedCharPolyShift B A` is monic of degree `Fintype.card d`
and splits over `ℝ`. -/
theorem complexMixedCharPolyShift_monic_and_splits {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] {B : Matrix d d ℂ} (hB : B.IsHermitian)
    {A : ι → Matrix d d ℂ} (hA : ∀ i, (A i).PosSemidef) :
    (complexMixedCharPolyShift B A).Monic ∧
      (complexMixedCharPolyShift B A).natDegree = Fintype.card d ∧
      (complexMixedCharPolyShift B A).Splits := by
  classical
  have hA_herm : ∀ i, (A i).IsHermitian := fun i ↦ (hA i).isHermitian
  let M_poly : Matrix d d (MvPolynomial ι ℂ) := B.map MvPolynomial.C -
    ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℂ) • (A i).map MvPolynomial.C
  have hlead : M_poly.charpoly.coeff (Fintype.card d) = 1 := by
    rw [← Matrix.charpoly_natDegree_eq_dim M_poly]
    exact (Matrix.charpoly_monic M_poly).leadingCoeff
  have hcoeff_card : (complexMixedCharPolyShift B A).coeff (Fintype.card d) = 1 :=
    Complex.ofReal_injective <| by
      rw [coeff_complexMixedCharPolyShift_eq hB hA_herm, hlead, ← MvPolynomial.C_1,
        finsetProdOneSubPDeriv_C, MvPolynomial.eval_C, Complex.ofReal_one]
  have hcoeff_gt (k : ℕ) (hk : Fintype.card d < k) :
      (complexMixedCharPolyShift B A).coeff k = 0 :=
    Complex.ofReal_injective <| by
      have hlt : M_poly.charpoly.natDegree < k := by rwa [Matrix.charpoly_natDegree_eq_dim M_poly]
      rw [coeff_complexMixedCharPolyShift_eq hB hA_herm,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero, map_zero, Complex.ofReal_zero]
  have hdeg : (complexMixedCharPolyShift B A).natDegree = Fintype.card d :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
      (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_card]; exact one_ne_zero))
  refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff_card], hdeg, ?_⟩
  let S : Finset (Option ι) := Finset.univ.map ⟨some, Option.some_injective ι⟩
  refine splits_of_eval_diag_eq_stable _
    (MvPolynomial.subsetSpecialize S 0
      (MvPolynomial.finsetProdOneSubPDeriv S (mixedDetPoly B A)))
    (MvPolynomial.IsHalfPlaneStable.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable
      ((isHalfPlaneStable_mixedDetPoly hB hA).finsetProdOneSubPDeriv S) S 0) fun z ↦ ?_
  have hfun : (fun o : Option ι ↦ if o ∈ S then (0 : Option ι → ℂ) o else z) =
      Option.elim' z 0 := by ext o; rcases o with _ | i <;> simp [S]
  rw [MvPolynomial.eval_subsetSpecialize, hfun, ← eval_aeval_optionElim,
    ← map_complexMixedCharPolyShift hB hA_herm, Polynomial.eval_map_algebraMap]

/-- For Hermitian `B` and `A i` on a nonempty index type `d`, the coefficient of
`X ^ (card d - 1)` in `complexMixedCharPolyShift B A` is
`-(B.trace.re + ∑ i, (A i).trace.re)`. -/
theorem complexMixedCharPolyShift_coeff_card_sub_one
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d] [Nonempty d]
    {B : Matrix d d ℂ} (hB : B.IsHermitian)
    {A : ι → Matrix d d ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (complexMixedCharPolyShift B A).coeff (Fintype.card d - 1) =
      -(B.trace.re + ∑ i : ι, (A i).trace.re) := by
  let M_poly : Matrix d d (MvPolynomial ι ℂ) := B.map MvPolynomial.C -
    ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℂ) • (A i).map MvPolynomial.C
  have htr_map (X : Matrix d d ℂ) :
      (X.map (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)).trace = MvPolynomial.C X.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
  have htr : M_poly.charpoly.coeff (Fintype.card d - 1) = -MvPolynomial.C B.trace +
      ∑ i : ι, (MvPolynomial.X i : MvPolynomial ι ℂ) * MvPolynomial.C (A i).trace := by
    rw [neg_eq_iff_eq_neg.mp (Matrix.trace_eq_neg_charpoly_coeff M_poly).symm]
    simp only [M_poly, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      neg_sub, htr_map]; rw [sub_eq_add_neg, add_comm]
  have hℂ : (((complexMixedCharPolyShift B A).coeff (Fintype.card d - 1) : ℝ) : ℂ) =
      -(B.trace + ∑ i : ι, (A i).trace) := by
    rw [coeff_complexMixedCharPolyShift_eq hB hA, htr]
    simp only [map_add, map_neg, map_sum, finsetProdOneSubPDeriv_C, MvPolynomial.eval_C,
      eval_zero_finsetProdOneSubPDeriv_X_mul_C, neg_add, Finset.sum_neg_distrib]
  simpa using congrArg Complex.re hℂ

end HalfPlaneStabilityAndRealRootedness

/-! ### 5. Rank-One Interlacing and Leaf Selection (MSS Theorems 3.6, 4.1, and 4.4) -/

section InterlacingAndLeafSelection

private lemma trace_vecMulVec_self_star {d : Type*} [Fintype d] (v : d → ℂ) :
    (vecMulVec v (star v)).trace = star v ⬝ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma mixedDetPoly_option_elim_rankOne {ι d : Type*} [Fintype ι] [Fintype d]
    [DecidableEq d] (B : Matrix d d ℂ) (A : ι → Matrix d d ℂ) (v : d → ℂ) :
    let ι_emb : Option ι ↪ Option (Option ι) :=
      ⟨Option.elim' none (fun i ↦ some (some i)), fun x y h ↦ by
        rcases x with _ | i <;> rcases y with _ | j <;> simp_all⟩
    mixedDetPoly B (Option.elim' (vecMulVec v (star v)) A) =
      MvPolynomial.rename ι_emb (mixedDetPoly B A) + MvPolynomial.X (some none) *
        (MvPolynomial.rename ι_emb (mixedDetPoly B A) -
          MvPolynomial.rename ι_emb (mixedDetPoly (B + vecMulVec v (star v)) A)) := by
  intro ι_emb; refine MvPolynomial.funext fun w ↦ ?_
  let w' : Option ι → ℂ := Option.elim' (w none) (fun i ↦ w (some (some i)))
  have hev_emb (g : MvPolynomial (Option ι) ℂ) :
      MvPolynomial.eval w (MvPolynomial.rename ι_emb g) = MvPolynomial.eval w' g := by
    rw [MvPolynomial.eval_rename]
    exact congrArg (fun fn ↦ MvPolynomial.eval fn g)
      (funext fun o ↦ by rcases o with _ | i <;> rfl)
  let M : Matrix d d ℂ := w' none • (1 : Matrix d d ℂ) - B + ∑ i : ι, w' (some i) • A i
  have hM_A' : w none • (1 : Matrix d d ℂ) - B +
      ∑ j : Option ι, w (some j) • Option.elim' (vecMulVec v (star v)) A j =
      M + vecMulVec (w (some none) • v) (star v) := by
    rw [Fintype.sum_option]
    simp only [M, w', Option.elim'_none, Option.elim'_some, Matrix.smul_vecMulVec]; abel
  have hM_v : w' none • (1 : Matrix d d ℂ) - (B + vecMulVec v (star v)) +
      ∑ i : ι, w' (some i) • A i = M - vecMulVec v (star v) := by simp only [M]; abel
  simp only [map_add, map_mul, map_sub, MvPolynomial.eval_X, hev_emb, eval_mixedDetPoly,
    hM_A', hM_v, Matrix.det_add_vecMulVec_adjugate, Matrix.det_sub_vecMulVec_adjugate,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring

private lemma linear_comb_splits_of_rankOne {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {B : Matrix d d ℂ} (hB : B.IsHermitian) {A : ι → Matrix d d ℂ} (hA : ∀ i, (A i).PosSemidef)
    (v : d → ℂ) (α β : ℝ) :
    (Polynomial.C α * complexMixedCharPolyShift B A +
      Polynomial.C β * complexMixedCharPolyShift (B + vecMulVec v (star v)) A).Splits := by
  classical
  let f₀ := complexMixedCharPolyShift B A
  let f_v := complexMixedCharPolyShift (B + vecMulVec v (star v)) A
  have hA_herm : ∀ i, (A i).IsHermitian := fun i ↦ (hA i).isHermitian
  have hBv : (B + vecMulVec v (star v)).IsHermitian := hB.add (isHermitian_vecMulVec_self_star v)
  let A' : Option ι → Matrix d d ℂ := Option.elim' (vecMulVec v (star v)) A
  have hA' : ∀ j, (A' j).PosSemidef := Option.rec (posSemidef_vecMulVec_self_star v) hA
  let ι_emb : Option ι ↪ Option (Option ι) :=
    ⟨Option.elim' none (fun i ↦ some (some i)), fun x y h ↦ by
      rcases x with _ | i <;> rcases y with _ | j <;> simp_all⟩
  let S_ι : Finset (Option (Option ι)) := (Finset.univ : Finset ι).map
    ⟨some ∘ some, (Option.some_injective _).comp (Option.some_injective ι)⟩
  let S : Finset (Option ι) := Finset.univ.map ⟨some, Option.some_injective ι⟩
  let Q₀ := MvPolynomial.finsetProdOneSubPDeriv S (mixedDetPoly B A)
  let Q_v := MvPolynomial.finsetProdOneSubPDeriv S (mixedDetPoly (B + vecMulVec v (star v)) A)
  have hι_none : ι_emb none = none := rfl
  have hι_some (i : ι) : ι_emb (some i) = some (some i) := rfl
  have hS_map : S.map ι_emb = S_ι := by
    ext o; rcases o with _ | _ | i <;> simp [S, S_ι, hι_some]
  let H := MvPolynomial.finsetProdOneSubPDeriv S_ι (mixedDetPoly B A')
  have hnot : (some (none : Option ι) : Option (Option ι)) ∉ S_ι := by simp [S_ι]
  have hH_eq : H = MvPolynomial.rename ι_emb Q₀ +
      MvPolynomial.X (some none) * MvPolynomial.rename ι_emb (Q₀ - Q_v) := by
    dsimp only [H, A']
    rw [mixedDetPoly_option_elim_rankOne B A v, map_add,
      MvPolynomial.finsetProdOneSubPDeriv_X_mul_of_notMem S_ι hnot, map_sub, ← hS_map,
      MvPolynomial.finsetProdOneSubPDeriv_rename_map,
      MvPolynomial.finsetProdOneSubPDeriv_rename_map, map_sub]
  let H₀ := MvPolynomial.subsetSpecialize S_ι 0 H
  have hstab_H : H.IsHalfPlaneStable :=
    (isHalfPlaneStable_mixedDetPoly hB hA').finsetProdOneSubPDeriv S_ι
  have hpderiv_zero (g : MvPolynomial (Option ι) ℂ) :
      MvPolynomial.pderiv (some (none : Option ι))
        (MvPolynomial.subsetSpecialize S_ι 0 (MvPolynomial.rename ι_emb g)) = 0 := by
    induction g using MvPolynomial.induction_on with
    | C c => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ o hp =>
      rw [map_mul, map_mul, MvPolynomial.pderiv_mul, hp, zero_mul, zero_add]
      rcases o with _ | i
      · have hn : ι_emb none ∉ S_ι := by simp [S_ι, hι_none]
        rw [MvPolynomial.rename_X, MvPolynomial.subsetSpecialize_X,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hn), hι_none,
          MvPolynomial.pderiv_X_of_ne (Option.some_ne_none _).symm, mul_zero]
      · have hs : ι_emb (some i) ∈ S_ι := by simp [S_ι, hι_some]
        rw [MvPolynomial.rename_X, MvPolynomial.subsetSpecialize_X,
          ite_eq_left_iff.mpr (fun h ↦ absurd hs h), MvPolynomial.pderiv_C, mul_zero]
  have hS_none : MvPolynomial.subsetSpecialize S_ι 0 (MvPolynomial.X (some (none : Option ι))) =
      MvPolynomial.X (some none) := by
    rw [MvPolynomial.subsetSpecialize_X, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have hupdate_eval (z w₀ : ℂ) (g : MvPolynomial (Option ι) ℂ) :
      MvPolynomial.eval (Function.update (fun _ : Option (Option ι) ↦ z) (some none) w₀)
        (MvPolynomial.subsetSpecialize S_ι 0 (MvPolynomial.rename ι_emb g)) =
        MvPolynomial.eval (Option.elim' z 0) g := by
    rw [MvPolynomial.eval_subsetSpecialize, MvPolynomial.eval_rename]
    refine congrArg (fun fn ↦ MvPolynomial.eval fn g) (funext fun o ↦ ?_)
    rcases o with _ | i
    · simp [S_ι, hι_none]
    · simp [S_ι, hι_some]
  have hH₀_ev_Q (z w₀ : ℂ) :
      MvPolynomial.eval (Function.update (fun _ : Option (Option ι) ↦ z) (some none) w₀) H₀ =
        MvPolynomial.eval (Option.elim' z 0) Q₀ +
          w₀ * MvPolynomial.eval (Option.elim' z 0) (Q₀ - Q_v) := by
    rw [show H₀ = MvPolynomial.subsetSpecialize S_ι 0 (MvPolynomial.rename ι_emb Q₀) +
        MvPolynomial.X (some none) *
          MvPolynomial.subsetSpecialize S_ι 0 (MvPolynomial.rename ι_emb (Q₀ - Q_v)) by
      dsimp only [H₀]; rw [hH_eq, map_add, map_mul, hS_none]]
    simp [hupdate_eval]
  have hH₀_ne : H₀ ≠ 0 := fun h0 ↦ by
    have hmap0 : f₀.map (algebraMap ℝ ℂ) = 0 := Polynomial.funext fun z ↦ by
      have hev := hH₀_ev_Q z 0
      rw [h0, map_zero, zero_mul, add_zero, ← eval_aeval_optionElim,
        ← map_complexMixedCharPolyShift hB hA_herm] at hev
      rw [← hev, Polynomial.eval_zero]
    exact (complexMixedCharPolyShift_monic_and_splits hB hA).1.ne_zero
      (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using hmap0))
  have hH₀_stab : H₀.IsHalfPlaneStable :=
    (hstab_H.subsetSpecialize_real_eq_zero_or_isHalfPlaneStable S_ι 0).resolve_left hH₀_ne
  by_cases hsum0 : α + β = 0
  · rw [eq_neg_of_add_eq_zero_right hsum0, map_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    refine (splits_of_eval_diag_eq_stable (f₀ - f_v)
      (MvPolynomial.pderiv (some (none : Option ι)) H₀)
      (hH₀_stab.pderiv_eq_zero_or_isHalfPlaneStable (some none)) fun z ↦ ?_).C_mul α
    have hP_eq : MvPolynomial.pderiv (some (none : Option ι)) H₀ =
        MvPolynomial.subsetSpecialize S_ι 0 (MvPolynomial.rename ι_emb (Q₀ - Q_v)) := by
      dsimp only [H₀]; rw [hH_eq, map_add, map_mul, hS_none, map_add, hpderiv_zero, zero_add,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul, hpderiv_zero, mul_zero,
        add_zero]
    have hev_z := hupdate_eval z z (Q₀ - Q_v); rw [Function.update_eq_self] at hev_z
    rw [hP_eq, hev_z, map_sub, ← eval_aeval_optionElim, ← eval_aeval_optionElim,
      ← map_complexMixedCharPolyShift hB hA_herm, ← map_complexMixedCharPolyShift hBv hA_herm,
      ← Polynomial.eval_sub, ← Polynomial.map_sub, Polynomial.eval_map_algebraMap]
  · let r : ℝ := -β / (α + β)
    have hcomb : Polynomial.C α * f₀ + Polynomial.C β * f_v =
        Polynomial.C (α + β) * (f₀ + Polynomial.C r * (f₀ - f_v)) := by
      have h1 : (α + β) * r = -β := mul_div_cancel₀ _ hsum0
      calc Polynomial.C α * f₀ + Polynomial.C β * f_v
          = Polynomial.C (α + β) * f₀ + Polynomial.C (-β) * (f₀ - f_v) := by
            simp only [map_add, map_neg]; ring
        _ = Polynomial.C (α + β) * (f₀ + Polynomial.C r * (f₀ - f_v)) := by
            rw [← h1]; simp only [map_mul]; ring
    rw [hcomb]
    refine (splits_of_eval_diag_eq_stable (f₀ + Polynomial.C r * (f₀ - f_v))
      (MvPolynomial.coordSpecialize (some (none : Option ι)) (r : ℂ) H₀)
      (hH₀_stab.coordSpecialize_real_eq_zero_or_isHalfPlaneStable (some none) r)
      fun z ↦ ?_).C_mul (α + β)
    rw [MvPolynomial.eval_coordSpecialize, hH₀_ev_Q z (r : ℂ), map_sub,
      ← eval_aeval_optionElim, ← eval_aeval_optionElim,
      ← map_complexMixedCharPolyShift hB hA_herm, ← map_complexMixedCharPolyShift hBv hA_herm,
      Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap]
    dsimp only [f₀, f_v]
    simp only [map_add, map_mul, map_sub, Polynomial.aeval_C, Complex.coe_algebraMap]

private lemma list_sum_eq_fin_sum (l : List ℝ) {n : ℕ} (hl : l.length = n) :
    l.sum = ∑ i : Fin n, l[i.val]'(by omega) := by
  subst hl; rw [← List.sum_ofFn]; congr 1; exact List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- **MSS rank-one interlacing:** for Hermitian `B`, PSD `A i`, and any `v : d → ℂ`,
`complexMixedCharPolyShift B A ≪ complexMixedCharPolyShift (B + v v^*) A`. -/
theorem complexMixedCharPolyShift_brandenInterlaces_add_vecMulVec
    {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]
    {B : Matrix d d ℂ} (hB : B.IsHermitian)
    {A : ι → Matrix d d ℂ} (hA : ∀ i, (A i).PosSemidef) (v : d → ℂ) :
    (complexMixedCharPolyShift B A).BrandenInterlaces
      (complexMixedCharPolyShift (B + vecMulVec v (star v)) A) := by
  classical
  let f₀ := complexMixedCharPolyShift B A
  let f_v := complexMixedCharPolyShift (B + vecMulVec v (star v)) A
  have hA_herm : ∀ i, (A i).IsHermitian := fun i ↦ (hA i).isHermitian
  have hBv : (B + vecMulVec v (star v)).IsHermitian := hB.add (isHermitian_vecMulVec_self_star v)
  obtain ⟨hm₀, hd₀, hs₀⟩ := complexMixedCharPolyShift_monic_and_splits hB hA
  obtain ⟨hmv, hdv, hsv⟩ := complexMixedCharPolyShift_monic_and_splits hBv hA
  have hf₀_pos : f₀.IsPosLeadRealRooted := ⟨hs₀, hm₀.leadingCoeff ▸ zero_lt_one⟩
  have hfv_pos : f_v.IsPosLeadRealRooted := ⟨hsv, hmv.leadingCoeff ▸ zero_lt_one⟩
  by_cases hv0 : v = 0
  · subst hv0; have hvv : vecMulVec (0 : d → ℂ) (star (0 : d → ℂ)) = 0 := by ext; simp
    change f₀.BrandenInterlaces f_v
    rw [show f_v = f₀ by dsimp [f_v, f₀]; rw [hvv, add_zero]]
    exact Polynomial.brandenInterlaces_self hf₀_pos
  rcases (Polynomial.splits_linearCombination_iff_brandenInterlaces_or hf₀_pos hfv_pos).mp
      (linear_comb_splits_of_rankOne hB hA v) with h | hrev
  · exact h
  · exfalso
    by_cases hne : IsEmpty d
    · have hre : (star v ⬝ᵥ v).re = 0 := by simp [dotProduct]
      linarith [star_dotProduct_self_re_pos hv0]
    have : Nonempty d := not_isEmpty_iff.mp hne
    have hint := hrev.hasInterlacingRoots hfv_pos.ne_zero hf₀_pos.ne_zero
    have hlen_v : f_v.sortedRootsDesc.length = Fintype.card d := by
      rw [Polynomial.length_sortedRootsDesc_of_splits hsv, hdv]
    have hlen_0 : f₀.sortedRootsDesc.length = Fintype.card d := by
      rw [Polynomial.length_sortedRootsDesc_of_splits hs₀, hd₀]
    have hsum_le : f_v.roots.sum ≤ f₀.roots.sum := by
      rw [← Polynomial.coe_sortedRootsDesc f_v, ← Polynomial.coe_sortedRootsDesc f₀]
      simp only [Multiset.sum_coe]
      rw [list_sum_eq_fin_sum _ hlen_v, list_sum_eq_fin_sum _ hlen_0]
      exact Finset.sum_le_sum fun i _ ↦ hint.2.1 i.val (by omega) (by omega)
    have hsum_root {M₀ : Matrix d d ℂ} (hM₀ : M₀.IsHermitian) :
        (complexMixedCharPolyShift M₀ A).roots.sum = M₀.trace.re + ∑ i : ι, (A i).trace.re := by
      have hm := complexMixedCharPolyShift_monic_and_splits hM₀ hA
      have hn := Polynomial.nextCoeff_of_natDegree_pos (hm.2.1 ▸ Fintype.card_pos)
      have hnext := hm.2.2.nextCoeff_eq_neg_sum_roots_of_monic hm.1
      rw [hn, hm.2.1, complexMixedCharPolyShift_coeff_card_sub_one hM₀ hA_herm] at hnext; linarith
    have hsum_0 : f₀.roots.sum = B.trace.re + ∑ i : ι, (A i).trace.re := hsum_root hB
    have hsum_v : f_v.roots.sum =
        (B + vecMulVec v (star v)).trace.re + ∑ i : ι, (A i).trace.re := hsum_root hBv
    rw [Matrix.trace_add, Complex.add_re, trace_vecMulVec_self_star] at hsum_v
    linarith [star_dotProduct_self_re_pos hv0]

private lemma eval_pos_of_gt_largest_root {p : ℝ[X]} (hp_m : p.Monic) (hp_s : p.Splits)
    {n : ℕ} (hn : 0 < n) (hp_l : p.sortedRootsDesc.length = n)
    {x : ℝ} (hx : p.sortedRootsDesc[0] < x) : 0 < p.eval x := by
  rw [Polynomial.eval_eq_leadingCoeff_mul_prod_sortedRootsDesc hp_s x, hp_m.leadingCoeff, one_mul]
  refine List.prod_pos fun t ht ↦ ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  linarith [Polynomial.sortedRootsDesc_antitone (by omega) hi (Nat.zero_le i)]

private lemma list_prod_sub_eq (x : ℝ) : ∀ (l : List ℝ) (hl : 0 < l.length),
    (l.map fun r ↦ x - r).prod = (x - l[0]) * (l.tail.map fun r ↦ x - r).prod
  | [], hl => by simp at hl
  | _ :: _, _ => by simp

private lemma eval_eq_sub_head_mul_prod_tail {p : ℝ[X]} (hp_m : p.Monic) (hp_s : p.Splits)
    {n : ℕ} (hn : 0 < n) (hp_l : p.sortedRootsDesc.length = n) (x : ℝ) :
    p.eval x = (x - p.sortedRootsDesc[0]' (by omega)) *
      (p.sortedRootsDesc.tail.map fun r ↦ x - r).prod := by
  rw [Polynomial.eval_eq_leadingCoeff_mul_prod_sortedRootsDesc hp_s x, hp_m.leadingCoeff, one_mul]
  exact list_prod_sub_eq x p.sortedRootsDesc (by omega)

private lemma exists_mem_pos_largest_root_le_of_brandenInterlaces
    {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    {n : ℕ} (hn : 0 < n) (f₀ : ℝ[X]) (hf₀_m : f₀.Monic) (hf₀_d : f₀.natDegree = n)
    (hf₀_s : f₀.Splits) (g : κ → ℝ[X]) (hg_m : ∀ j, (g j).Monic)
    (hg_d : ∀ j, (g j).natDegree = n) (hg_s : ∀ j, (g j).Splits)
    (hint : ∀ j, f₀.BrandenInterlaces (g j))
    {f_avg : ℝ[X]} (havg_eq : f_avg = ∑ j : κ, Polynomial.C (p j) * g j)
    (havg_m : f_avg.Monic) (havg_d : f_avg.natDegree = n) (havg_s : f_avg.Splits)
    {M : ℝ} (hM : ∀ r ∈ f_avg.roots, r ≤ M) :
    ∃ j₀ : κ, 0 < p j₀ ∧ ∀ r ∈ (g j₀).roots, r ≤ M := by
  have hlen0 : f₀.sortedRootsDesc.length = n := by
    rw [Polynomial.length_sortedRootsDesc_of_splits hf₀_s, hf₀_d]
  have hlen_avg : f_avg.sortedRootsDesc.length = n := by
    rw [Polynomial.length_sortedRootsDesc_of_splits havg_s, havg_d]
  have hleng (j : κ) : (g j).sortedRootsDesc.length = n := by
    rw [Polynomial.length_sortedRootsDesc_of_splits (hg_s j), hg_d j]
  let α₀ : ℝ := f₀.sortedRootsDesc[0]; let x₀ : ℝ := f_avg.sortedRootsDesc[0]
  have hx₀M : x₀ ≤ M := hM x₀ (Polynomial.mem_sortedRootsDesc.mp (List.getElem_mem (by omega)))
  have h_all_roots_le (j : κ) (r : ℝ) (hr : r ∈ (g j).sortedRootsDesc.tail) : r ≤ α₀ := by
    have hint_j := (hint j).hasInterlacingRoots hf₀_m.ne_zero (hg_m j).ne_zero
    cases hlist : (g j).sortedRootsDesc with
    | nil => have h0 := hleng j; simp [hlist] at h0; omega
    | cons r₀ rs =>
      rw [hlist, List.tail_cons] at hr; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
      have hk1 : k + 1 < (g j).sortedRootsDesc.length := by rw [hlist]; simp; omega
      have hki : k < f₀.sortedRootsDesc.length := by rw [hlen0, ← hleng j]; omega
      rw [show rs[k] = (g j).sortedRootsDesc[k + 1] by simp [hlist]]
      exact (hint_j.2.2 k hki hk1).trans
        (Polynomial.sortedRootsDesc_antitone (by omega) hki (Nat.zero_le k))
  have hev_avg (x : ℝ) : f_avg.eval x = ∑ j : κ, p j * (g j).eval x := by
    rw [havg_eq, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, map_mul, Polynomial.eval_C]
  have havg_α₀ : f_avg.eval α₀ ≤ 0 := by
    rw [hev_avg]; refine Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hp j) ?_
    have htop : α₀ ≤ (g j).sortedRootsDesc[0]' (by rw [hleng j]; exact hn) :=
      ((hint j).hasInterlacingRoots hf₀_m.ne_zero (hg_m j).ne_zero).2.1
        0 (by omega) (by rw [hleng j]; exact hn)
    rw [eval_eq_sub_head_mul_prod_tail (hg_m j) (hg_s j) hn (hleng j) α₀]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr htop) (List.prod_nonneg fun t ht ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht; linarith [h_all_roots_le j r hr])
  have hα₀_le_x₀ : α₀ ≤ x₀ := by
    by_contra hlt; push Not at hlt
    linarith [eval_pos_of_gt_largest_root havg_m havg_s hn hlen_avg hlt]
  let Spos : Finset κ := Finset.univ.filter fun j ↦ 0 < p j
  have hSpos_ne : Spos.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hp0 (j : κ) : p j = 0 := le_antisymm (by
      have hj : j ∉ Spos := hem ▸ Finset.notMem_empty j
      simpa [Spos] using hj) (hp j)
    linarith [Finset.sum_eq_zero (s := Finset.univ) fun j _ ↦ hp0 j]
  obtain ⟨j₀, hj₀S, hj₀_le⟩ :
      ∃ j₀ ∈ Spos, (g j₀).sortedRootsDesc[0]' (by rw [hleng j₀]; exact hn) ≤ x₀ := by
    by_contra hall; push Not at hall
    let b : ℝ := Spos.inf' hSpos_ne fun j ↦ (g j).sortedRootsDesc[0]' (by rw [hleng j]; exact hn)
    have hx₀b : x₀ < b := (Finset.lt_inf'_iff hSpos_ne).mpr hall
    let y : ℝ := (x₀ + b) / 2
    have havg_pos : 0 < f_avg.eval y :=
      eval_pos_of_gt_largest_root havg_m havg_s hn hlen_avg (show x₀ < y by dsimp [y]; linarith)
    have hterm_neg (j : κ) (hj : j ∈ Spos) : p j * (g j).eval y < 0 := by
      have hy_lt : y < (g j).sortedRootsDesc[0]' (by rw [hleng j]; exact hn) :=
        lt_of_lt_of_le (show y < b by dsimp [y]; linarith) (Finset.inf'_le _ hj)
      rw [eval_eq_sub_head_mul_prod_tail (hg_m j) (hg_s j) hn (hleng j) y]
      refine mul_neg_of_pos_of_neg (Finset.mem_filter.mp hj).2 (mul_neg_of_neg_of_pos
        (sub_neg.mpr hy_lt) (List.prod_pos fun t ht ↦ by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
          have := h_all_roots_le j r hr; dsimp [y]; linarith))
    have havg_neg : f_avg.eval y < 0 := by
      rw [hev_avg, show ∑ j : κ, p j * (g j).eval y = ∑ j ∈ Spos, p j * (g j).eval y by
        rw [← Finset.sum_subset (Finset.filter_subset (fun j ↦ 0 < p j) Finset.univ)]
        intro j _ hjS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjS
        simp [le_antisymm hjS (hp j)]]
      obtain ⟨j₁, hj₁⟩ := hSpos_ne
      have hpos_neg := Finset.sum_pos' (fun j hj ↦ neg_nonneg.mpr (hterm_neg j hj).le)
        ⟨j₁, hj₁, neg_pos.mpr (hterm_neg j₁ hj₁)⟩
      rw [Finset.sum_neg_distrib] at hpos_neg; linarith
    linarith
  refine ⟨j₀, (Finset.mem_filter.mp hj₀S).2, fun r hr ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Polynomial.mem_sortedRootsDesc.mpr hr)
  linarith [Polynomial.sortedRootsDesc_antitone (by rw [hleng j₀]; exact hn) hi (Nat.zero_le i)]

private lemma exists_choice_loewner_le_aux
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] :
    ∀ (m : ℕ) {κ : Fin m → Type*} [∀ i, Fintype (κ i)]
      (p : ∀ i, κ i → ℝ) (v : ∀ i, κ i → d → ℂ),
      (∀ i j, 0 ≤ p i j) → (∀ i, ∑ j, p i j = 1) →
      ∀ {B : Matrix d d ℂ}, B.IsHermitian → ∀ {M : ℝ},
      (∀ r ∈ (complexMixedCharPolyShift B
        (fun i ↦ ∑ j : κ i, (p i j : ℂ) • vecMulVec (v i j) (star (v i j)))).roots, r ≤ M) →
      ∃ f : ∀ i : Fin m, κ i,
        (∀ i, 0 < p i (f i)) ∧
        B + ∑ i : Fin m, vecMulVec (v i (f i)) (star (v i (f i))) ≤ M • (1 : Matrix d d ℂ)
  | 0, κ, _, p, v, hp, hsum, B, hB, M, hM => by
    refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Matrix.le_iff]
    rw [show (fun i : Fin 0 ↦ ∑ j : κ i, (p i j : ℂ) • vecMulVec (v i j) (star (v i j))) =
      Fin.elim0 by ext i; exact Fin.elim0 i] at hM
    have heig_le (i : d) : hB.eigenvalues i ≤ M := by
      have hchar : B.charpoly.eval (hB.eigenvalues i : ℂ) = 0 := by
        rw [hB.charpoly_eq, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hev0 : (complexMixedCharPolyShift B Fin.elim0).eval (hB.eigenvalues i) = 0 :=
        Complex.ofReal_injective <| by
          rw [← eval_map_ofReal, complexMixedCharPolyShift_nil hB, hchar, Complex.ofReal_zero]
      exact hM (hB.eigenvalues i) ((Polynomial.mem_roots
        (complexMixedCharPolyShift_monic_and_splits hB (fun i ↦ Fin.elim0 i)).1.ne_zero).mpr hev0)
    have hdiag : M • (1 : Matrix d d ℂ) - B = (↑hB.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun i ↦ ((M - hB.eigenvalues i : ℝ) : ℂ)) *
        (↑hB.eigenvectorUnitary : Matrix d d ℂ)ᴴ := by
      have h1 : M • (1 : Matrix d d ℂ) = Unitary.conjStarAlgAut ℂ (Matrix d d ℂ)
          hB.eigenvectorUnitary (Matrix.diagonal fun _ ↦ (M : ℂ)) := by
        rw [← Matrix.smul_one_eq_diagonal, map_smul, map_one]
        ext a b; by_cases h : a = b <;> simp [h]
      rw [h1]; nth_rw 2 [hB.spectral_theorem]; rw [← map_sub, Unitary.conjStarAlgAut_apply]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same _
    rw [RCLike.nonneg_iff]; exact ⟨sub_nonneg.mpr (heig_le i), by simp⟩
  | m + 1, κ, _, p, v, hp, hsum, B, hB, M, hM => by
    let A : Fin (m + 1) → Matrix d d ℂ :=
      fun i ↦ ∑ j : κ i, (p i j : ℂ) • vecMulVec (v i j) (star (v i j))
    have hA_psd (i : Fin (m + 1)) : (A i).PosSemidef := Matrix.posSemidef_sum Finset.univ
      fun j _ ↦ by
        simpa [← Complex.real_smul] using (posSemidef_vecMulVec_self_star (v i j)).smul (hp i j)
    have htail_psd (i : Fin m) : (Fin.tail A i).PosSemidef := hA_psd i.succ
    have hexp := complexMixedCharPolyShift_cons_rankOne_expectation hB
      (fun i ↦ (hA_psd i).isHermitian) (p 0) (v 0) (hsum 0) rfl
    obtain ⟨hm_avg, hd_avg, hs_avg⟩ := complexMixedCharPolyShift_monic_and_splits hB hA_psd
    obtain ⟨hm0, hd0, hs0⟩ := complexMixedCharPolyShift_monic_and_splits hB htail_psd
    have hmg (j : κ 0) := complexMixedCharPolyShift_monic_and_splits
      (hB.add (isHermitian_vecMulVec_self_star (v 0 j))) htail_psd
    obtain ⟨j₀, hj₀_pos, hj₀_roots⟩ := exists_mem_pos_largest_root_le_of_brandenInterlaces
      (p 0) (hp 0) (hsum 0) Fintype.card_pos (complexMixedCharPolyShift B (Fin.tail A)) hm0 hd0 hs0
      (fun j ↦ complexMixedCharPolyShift (B + vecMulVec (v 0 j) (star (v 0 j))) (Fin.tail A))
      (fun j ↦ (hmg j).1) (fun j ↦ (hmg j).2.1) (fun j ↦ (hmg j).2.2)
      (fun j ↦ complexMixedCharPolyShift_brandenInterlaces_add_vecMulVec hB htail_psd (v 0 j))
      hexp hm_avg hd_avg hs_avg hM
    obtain ⟨f', hf'_pos, hf'_le⟩ := exists_choice_loewner_le_aux m (fun i ↦ p i.succ)
      (fun i ↦ v i.succ) (fun i ↦ hp i.succ) (fun i ↦ hsum i.succ)
      (hB.add (isHermitian_vecMulVec_self_star (v 0 j₀))) hj₀_roots
    refine ⟨Fin.cases j₀ f', fun i ↦ ?_, ?_⟩
    · induction i using Fin.cases with | zero => exact hj₀_pos | succ k => exact hf'_pos k
    · rw [Fin.sum_univ_succ]; simpa [add_assoc] using hf'_le

/-- **MSS Theorem 3.6 + 4.1 + 4.4 (Leaf selection in the Loewner order):** given finite
probability distributions `(p i, v i)` over `κ i` (`p i j ≥ 0`, `∑ j, p i j = 1`), if every
root of `μ[A]` (for `A i = ∑ j, p i j • (v i j)(v i j)^*`) is `≤ M`, then there exists a
positive-probability choice `f : ∀ i, κ i` with `∑ i, (v i (f i))(v i (f i))^* ≤ M • 1`. -/
theorem exists_choice_loewner_le_of_complexMixedCharPoly_roots_le
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {m : ℕ} {κ : Fin m → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, κ i → ℝ) (v : ∀ i, κ i → d → ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hsum : ∀ i, ∑ j, p i j = 1)
    {M : ℝ}
    (hM : ∀ r ∈ (complexMixedCharPoly (fun i ↦
      ∑ j : κ i, (p i j : ℂ) • Matrix.vecMulVec (v i j) (star (v i j)))).roots, r ≤ M) :
    ∃ f : ∀ i : Fin m, κ i,
      (∀ i, 0 < p i (f i)) ∧
      (∑ i : Fin m, Matrix.vecMulVec (v i (f i)) (star (v i (f i)))) ≤
        M • (1 : Matrix d d ℂ) := by
  simpa [complexMixedCharPoly_def] using
    exists_choice_loewner_le_aux m p v hp hsum Matrix.isHermitian_zero hM

end InterlacingAndLeafSelection

end Matrix

end
