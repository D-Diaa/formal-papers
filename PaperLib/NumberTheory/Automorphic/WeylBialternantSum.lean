module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.FullColumns
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

import Mathlib.RingTheory.Localization.FractionRing

/-!
# Casselman–Shalika Weyl-Orbit Rational Sum, Jacobi Bialternants, and Laurent Schur Characters

Algebraic heart of Theorem 5.4 of W. Casselman and J. Shalika, *The unramified principal series
of p-adic groups II: The Whittaker function*, Compositio Mathematica **41** (1980), 207–231.

For a split general linear group $\mathrm{GL}_n$, the unramified spherical Whittaker function on
diagonal torus elements $\mathrm{diag}(\varpi^\lambda)$ ($\lambda \in \mathbb{Z}^n$) is expanded
by Casselman's intertwining-operator asymptotics as a rational sum over the Weyl group $S_n$. On
the dominant chamber $\lambda_0 \ge \lambda_1 \ge \cdots \ge \lambda_{n-1}$, clearing the Weyl
denominator transforms this rational Weyl-orbit sum into Jacobi's bialternant quotient, matching
the Laurent Schur character of the irreducible rational representation of highest weight $\lambda$
(and the Gindikin–Karpelevich Euler product factor on the unnormalized Jacquet integral). Outside
the dominant chamber, Weyl dot-action antisymmetry forces singular root-hyperplane vanishing while
producing nonzero signed Schur values on regular non-dominant coweights, demonstrating why the
dominant-chamber hypothesis in Casselman–Shalika Theorem 5.4 is sharp.

## Main declarations

- `Automorphic.WeylBialternant.zeroWeight`, `Automorphic.WeylBialternant.dualWeight`
- `Automorphic.WeylBialternant.laurentSchurEval`, `Automorphic.WeylBialternant.dominantSchurEval`,
  `Automorphic.WeylBialternant.totalSchurOnInt`
- `Automorphic.WeylBialternant.staircaseExp`, `Automorphic.WeylBialternant.weylDenomProd`,
  `Automorphic.WeylBialternant.eval_alternant_staircaseExp_eq_weylDenomProd`,
  `Automorphic.WeylBialternant.dominantSchurEval_mul_weylDenomProd`
- `Automorphic.WeylBialternant.csWeylFactor`,
  `Automorphic.WeylBialternant.casselmanShalikaWeylSum`,
  `Automorphic.WeylBialternant.casselmanShalikaWeylSum_eq_laurentSchurEval`,
  `Automorphic.WeylBialternant.sum_csWeylFactor_eq_one`,
  `Automorphic.WeylBialternant.laurentSchurEval_dualWeight`
- `Automorphic.WeylBialternant.gindikinKarpelevichNum`,
  `Automorphic.WeylBialternant.csJacquetWeylFactor`,
  `Automorphic.WeylBialternant.unnormalizedJacquetWeylSum`,
  `Automorphic.WeylBialternant.unnormalizedJacquetWeylSum_eq_mul_laurentSchurEval`
- `Automorphic.WeylBialternant.weylDotAction`,
  `Automorphic.WeylBialternant.casselmanShalikaWeylSum_weylDotAction`,
  `Automorphic.WeylBialternant.casselmanShalikaWeylSum_eq_zero_of_wall`,
  `Automorphic.WeylBialternant.casselmanShalikaWeylSum_fin2_nonDominant_zero_two`
-/

@[expose] public section

open Finset MvPolynomial

namespace Automorphic.WeylBialternant

/-! ### 1. Dominant Coweights, Contragredient Weights, and Laurent Schur Characters -/

/-- The trivial dominant weight $0 = (0, \dots, 0) \in \mathbb{Z}^n$ for $\mathrm{GL}_n$. -/
def zeroWeight (n : ℕ) : TauCeti.DominantWeight n := ⟨0, fun _ _ _ => le_rfl⟩

/-- Every coordinate of `zeroWeight n` vanishes. -/
@[scoped simp] theorem zeroWeight_apply (n : ℕ) (i : Fin n) : (zeroWeight n).1 i = 0 := rfl

/-- The zero dominant weight is polynomial. -/
@[scoped simp] theorem isPolynomial_zeroWeight (n : ℕ) : (zeroWeight n).IsPolynomial :=
  (TauCeti.DominantWeight.isPolynomial_def _).mpr fun _ => le_rfl

/-- The zero dominant weight equals the dominant weight of the empty Young diagram. -/
theorem zeroWeight_eq_weightOfShape_bot (n : ℕ) :
    zeroWeight n = TauCeti.weightOfShape n (⊥ : YoungDiagram) := by
  ext i
  have hbot : (⊥ : YoungDiagram).rowLen i = 0 :=
    Nat.eq_zero_of_not_pos fun h =>
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  simp [hbot]

/-- The Young diagram associated with `zeroWeight n` is empty. -/
@[scoped simp]
theorem shape_zeroWeight (n : ℕ) : (zeroWeight n).shape = (⊥ : YoungDiagram) := by
  have hbotc : (⊥ : YoungDiagram).colLen 0 ≤ n := by
    have h0 : (⊥ : YoungDiagram).colLen 0 = 0 :=
      Nat.eq_zero_of_not_pos fun h =>
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)
    rw [h0]
    exact Nat.zero_le n
  rw [zeroWeight_eq_weightOfShape_bot, TauCeti.shape_weightOfShape hbotc]

/-- The determinant-twist exponent of `zeroWeight n` is zero. -/
@[scoped simp]
theorem detShift_zeroWeight (n : ℕ) : (zeroWeight n).detShift = 0 := by
  cases n with
  | zero => rfl
  | succ m => rfl

/-- The polynomial-part Young diagram of `zeroWeight n` is empty. -/
@[scoped simp]
theorem detShiftShape_zeroWeight (n : ℕ) :
    (zeroWeight n).detShiftShape = (⊥ : YoungDiagram) := by
  have hbotc : (⊥ : YoungDiagram).colLen 0 ≤ n - 1 := by
    have h0 : (⊥ : YoungDiagram).colLen 0 = 0 :=
      Nat.eq_zero_of_not_pos fun h =>
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)
    rw [h0]
    exact Nat.zero_le _
  rw [zeroWeight_eq_weightOfShape_bot, TauCeti.DominantWeight.detShiftShape_weightOfShape hbotc]

/-- The contragredient (dual) dominant weight $-w_0(\lambda)$, sending index $i$ to
$-\lambda_{n - 1 - i}$. Reversing and negating a weakly decreasing integer tuple preserves
weak decrease. -/
def dualWeight {n : ℕ} (l : TauCeti.DominantWeight n) : TauCeti.DominantWeight n :=
  ⟨fun i => -l.1 (Fin.rev i), fun _ _ hij => neg_le_neg (l.antitone (Fin.rev_le_rev.mpr hij))⟩

/-- Coordinate formula for the contragredient dominant weight `dualWeight l`. -/
@[scoped simp] theorem dualWeight_apply {n : ℕ} (l : TauCeti.DominantWeight n) (i : Fin n) :
    (dualWeight l).1 i = -l.1 (Fin.rev i) := rfl

/-- Contragredient duality on `TauCeti.DominantWeight n` is an involution. -/
@[simp] theorem dualWeight_dualWeight {n : ℕ} (l : TauCeti.DominantWeight n) :
    dualWeight (dualWeight l) = l := by
  ext i
  simp [Fin.rev_rev]

/-- The contragredient of `zeroWeight n` is `zeroWeight n`. -/
@[simp] theorem dualWeight_zeroWeight (n : ℕ) : dualWeight (zeroWeight n) = zeroWeight n := by
  ext i
  simp

/-- Shifting a dominant weight by $m$ shifts its contragredient weight by $-m$. -/
@[simp] theorem dualWeight_shift {n : ℕ} (l : TauCeti.DominantWeight n) (m : ℤ) :
    dualWeight (l.shift m) = (dualWeight l).shift (-m) := by
  ext i
  simp [add_comm]

/-- Evaluation of the Laurent Schur character attached to a rational dominant weight
`l : TauCeti.DominantWeight n` at invertible Satake/torus parameters `α : Fin n → Rˣ`:
$(\prod_i \alpha_i)^{\lambda_{n-1}} \cdot s_{\mu}(\alpha)$, where $\mu$ is the polynomial-part
Young diagram `l.detShiftShape` of row lengths $\lambda_i - \lambda_{n-1}$. -/
noncomputable def laurentSchurEval {R : Type*} [CommRing R] {n : ℕ}
    (l : TauCeti.DominantWeight n) (α : Fin n → Rˣ) : R :=
  (((∏ i, α i) ^ l.detShift : Rˣ) : R) *
    MvPolynomial.eval (fun i => (α i : R)) (TauCeti.diagramSchurPoly n R l.detShiftShape)

/-- Unfolding equation for `laurentSchurEval`. -/
theorem laurentSchurEval_def {R : Type*} [CommRing R] {n : ℕ}
    (l : TauCeti.DominantWeight n) (α : Fin n → Rˣ) :
    laurentSchurEval l α = (((∏ i, α i) ^ l.detShift : Rˣ) : R) *
      MvPolynomial.eval (fun i => (α i : R)) (TauCeti.diagramSchurPoly n R l.detShiftShape) := rfl

/-- At the trivial dominant weight `zeroWeight n`, the Laurent Schur character evaluates to `1`. -/
@[simp] theorem laurentSchurEval_zeroWeight {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → Rˣ) :
    laurentSchurEval (zeroWeight n) α = 1 := by simp [laurentSchurEval]

/-- At the empty-diagram weight `TauCeti.weightOfShape n ⊥`, `laurentSchurEval` equals `1`. -/
@[simp] theorem laurentSchurEval_weightOfShape_bot {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → Rˣ) : laurentSchurEval (TauCeti.weightOfShape n (⊥ : YoungDiagram)) α = 1 := by
  rw [← zeroWeight_eq_weightOfShape_bot, laurentSchurEval_zeroWeight]

/-- On a polynomial dominant weight (`∀ i, 0 ≤ l.1 i`), `laurentSchurEval` agrees with the
ordinary polynomial Schur evaluation of `l.shape`: stripping `l.detShift` full columns of height
`n` and multiplying by `(∏ i, α i) ^ l.detShift` cancel by
`TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add`. -/
theorem laurentSchurEval_eq_eval_shape_of_isPolynomial {R : Type*} [CommRing R] {n : ℕ}
    {l : TauCeti.DominantWeight n} (hl : l.IsPolynomial) (α : Fin n → Rˣ) :
    laurentSchurEval l α =
      MvPolynomial.eval (fun i => (α i : R)) (TauCeti.diagramSchurPoly n R l.shape) := by
  have hd0 : 0 ≤ l.detShift :=
    (TauCeti.DominantWeight.isPolynomial_iff_zero_le_detShift l).mp hl
  obtain ⟨c, hc⟩ : ∃ c : ℕ, l.detShift = (c : ℤ) :=
    ⟨l.detShift.toNat, (Int.toNat_of_nonneg hd0).symm⟩
  have hrow : ∀ j < n, l.shape.rowLen j = l.detShiftShape.rowLen j + c := by
    intro j hj
    have hs1 : (l.shape.rowLen j : ℤ) = l.1 ⟨j, hj⟩ :=
      TauCeti.DominantWeight.natCast_rowLen_shape hl ⟨j, hj⟩
    have hs2 : (l.detShiftShape.rowLen j : ℤ) + l.detShift = l.1 ⟨j, hj⟩ :=
      TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift l ⟨j, hj⟩
    rw [hc] at hs2
    have heq : ((l.shape.rowLen j : ℕ) : ℤ) = ((l.detShiftShape.rowLen j + c : ℕ) : ℤ) := by
      push_cast
      omega
    exact Nat.cast_injective heq
  rw [laurentSchurEval,
    TauCeti.diagramSchurPoly_eq_prod_X_pow_mul_of_rowLen_eq_add R
      l.colLen_zero_detShiftShape_le l.colLen_zero_shape_le hrow,
    hc, zpow_natCast, map_mul, map_pow, map_prod]
  simp only [eval_X, Units.val_pow_eq_pow_val, Units.coe_prod]

/-- On `TauCeti.weightOfShape n μ` for a diagram `μ` with at most `n` rows, `laurentSchurEval`
recovers the Schur polynomial evaluation of `μ`. -/
theorem laurentSchurEval_weightOfShape {R : Type*} [CommRing R] {n : ℕ} {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n) (α : Fin n → Rˣ) :
    laurentSchurEval (TauCeti.weightOfShape n μ) α =
      MvPolynomial.eval (fun i => (α i : R)) (TauCeti.diagramSchurPoly n R μ) := by
  rw [laurentSchurEval_eq_eval_shape_of_isPolynomial (TauCeti.isPolynomial_weightOfShape n μ),
    TauCeti.shape_weightOfShape hμ]

/-- Determinant-twist equivariance of `laurentSchurEval` for `n ≥ 1`: shifting a dominant weight
by `m` multiplies its Laurent Schur evaluation by `(∏ i, α i) ^ m`. -/
theorem laurentSchurEval_shift {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (l : TauCeti.DominantWeight n) (m : ℤ) (α : Fin n → Rˣ) :
    laurentSchurEval (l.shift m) α = (((∏ i, α i) ^ m : Rˣ) : R) * laurentSchurEval l α := by
  cases n with
  | zero => omega
  | succ k =>
    rw [laurentSchurEval, laurentSchurEval, TauCeti.DominantWeight.detShiftShape_shift,
      TauCeti.DominantWeight.detShift_shift, zpow_add, Units.val_mul]
    ring

/-- Weyl-group (`Equiv.Perm (Fin n)`) symmetry of `laurentSchurEval` in the torus parameters. -/
theorem laurentSchurEval_comp_perm {R : Type*} [CommRing R] {n : ℕ}
    (l : TauCeti.DominantWeight n) (α : Fin n → Rˣ) (w : Equiv.Perm (Fin n)) :
    laurentSchurEval l (α ∘ w) = laurentSchurEval l α := by
  rw [laurentSchurEval, laurentSchurEval]
  dsimp only [Function.comp_apply]
  have hprod : ∏ i, α (w i) = ∏ i, α i := Equiv.prod_comp w α
  have hcoerc : (fun i => ((α (w i) : Rˣ) : R)) = (fun i => (α i : R)) ∘ w := rfl
  have heval : MvPolynomial.eval ((fun i => (α i : R)) ∘ w)
        (TauCeti.diagramSchurPoly n R l.detShiftShape) =
      MvPolynomial.eval (fun i => (α i : R))
        (TauCeti.diagramSchurPoly n R l.detShiftShape) := by
    rw [← MvPolynomial.eval_rename,
      TauCeti.isSymmetric_diagramSchurPoly n R l.detShiftShape w]
  rw [hprod, hcoerc, heval]

/-- Evaluation of the polynomial Schur character attached to a weakly decreasing natural-number
coweight `l : Fin n → ℕ` at arbitrary semiring parameters `α : Fin n → R`. -/
noncomputable def dominantSchurEval {R : Type*} [CommSemiring R] {n : ℕ}
    (l : Fin n → ℕ) (hl : Antitone l) (α : Fin n → R) : R :=
  MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl))

/-- Unfolding equation for `dominantSchurEval`. -/
theorem dominantSchurEval_def {R : Type*} [CommSemiring R] {n : ℕ}
    (l : Fin n → ℕ) (hl : Antitone l) (α : Fin n → R) :
    dominantSchurEval l hl α =
      MvPolynomial.eval α (TauCeti.diagramSchurPoly n R (YoungDiagram.ofRowLensFin l hl)) :=
  rfl

/-- At the zero natural-number coweight, `dominantSchurEval` evaluates to `1`. -/
@[simp]
theorem dominantSchurEval_zero {R : Type*} [CommSemiring R] {n : ℕ}
    (hl : Antitone (0 : Fin n → ℕ)) (α : Fin n → R) :
    dominantSchurEval 0 hl α = 1 := by
  have hbot : YoungDiagram.ofRowLensFin (0 : Fin n → ℕ) hl = (⊥ : YoungDiagram) := by
    refine YoungDiagram.rowLen_injective (funext fun i => ?_)
    have hb : (⊥ : YoungDiagram).rowLen i = 0 :=
      Nat.eq_zero_of_not_pos fun h =>
        YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    by_cases hi : i < n
    · rw [hb]
      exact YoungDiagram.rowLen_ofRowLensFin 0 hl ⟨i, hi⟩
    · rw [hb]
      exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le 0 hl (Nat.le_of_not_lt hi)
  simp [dominantSchurEval, hbot]

/-- Weyl-group (`Equiv.Perm (Fin n)`) symmetry of `dominantSchurEval`. -/
theorem dominantSchurEval_comp_perm {R : Type*} [CommSemiring R] {n : ℕ}
    (l : Fin n → ℕ) (hl : Antitone l) (α : Fin n → R) (w : Equiv.Perm (Fin n)) :
    dominantSchurEval l hl (α ∘ w) = dominantSchurEval l hl α := by
  rw [dominantSchurEval, dominantSchurEval, ← MvPolynomial.eval_rename,
    TauCeti.isSymmetric_diagramSchurPoly n R _ w]

/-- Compatibility of `laurentSchurEval` and `dominantSchurEval` on all nonnegative dominant
coweights `l : Fin n → ℕ`. -/
theorem laurentSchurEval_natCast_eq_dominantSchurEval {R : Type*} [CommRing R] {n : ℕ}
    (l : Fin n → ℕ) (hl : Antitone l) (α : Fin n → Rˣ) :
    laurentSchurEval ⟨fun i => (l i : ℤ), fun _ _ h => Int.ofNat_le.mpr (hl h)⟩ α =
      dominantSchurEval l hl (fun i => (α i : R)) := by
  let d : TauCeti.DominantWeight n := ⟨fun i => (l i : ℤ), fun _ _ h => Int.ofNat_le.mpr (hl h)⟩
  have hd : d.IsPolynomial :=
    (TauCeti.DominantWeight.isPolynomial_def d).mpr fun i => Int.natCast_nonneg (l i)
  have hshape : d.shape = YoungDiagram.ofRowLensFin l hl := by
    refine YoungDiagram.rowLen_injective (funext fun i => ?_)
    by_cases hi : i < n
    · have h1 : d.shape.rowLen i = l ⟨i, hi⟩ := by
        simpa [d] using TauCeti.DominantWeight.rowLen_shape d ⟨i, hi⟩
      have h2 : (YoungDiagram.ofRowLensFin l hl).rowLen i = l ⟨i, hi⟩ :=
        YoungDiagram.rowLen_ofRowLensFin l hl ⟨i, hi⟩
      exact h1.trans h2.symm
    · rw [TauCeti.DominantWeight.rowLen_shape_eq_zero_of_le d (Nat.le_of_not_lt hi),
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le l hl (Nat.le_of_not_lt hi)]
  rw [laurentSchurEval_eq_eval_shape_of_isPolynomial hd, hshape, dominantSchurEval]

/-- Totalized unramified polynomial Whittaker Schur character on all integer coweights
`l : Fin n → ℤ`: equals `dominantSchurEval` on the integral dominant cone
`Antitone l ∧ ∀ i, 0 ≤ l i`, and `0` outside it (matching Casselman–Shalika Lemma 5.1 support
for an integral additive conductor). -/
noncomputable def totalSchurOnInt {R : Type*} [CommSemiring R] {n : ℕ}
    (l : Fin n → ℤ) (α : Fin n → R) : R :=
  if h : Antitone l ∧ ∀ i, 0 ≤ l i then
    dominantSchurEval (fun i => (l i).toNat)
      (show Antitone fun i => (l i).toNat from fun _ _ hij => Int.toNat_le_toNat (h.1 hij)) α
  else
    0

/-- On a polynomial dominant weight `d`, `totalSchurOnInt` evaluates `diagramSchurPoly` on
`d.shape`. -/
theorem totalSchurOnInt_of_isPolynomial {R : Type*} [CommSemiring R] {n : ℕ}
    (d : TauCeti.DominantWeight n) (hd : d.IsPolynomial) (α : Fin n → R) :
    totalSchurOnInt d.1 α = MvPolynomial.eval α (TauCeti.diagramSchurPoly n R d.shape) := by
  have hcond : Antitone d.1 ∧ ∀ i, 0 ≤ d.1 i :=
    ⟨d.antitone, (TauCeti.DominantWeight.isPolynomial_def d).mp hd⟩
  rw [totalSchurOnInt, dite_eq_left_of_eq_true (eq_true hcond), dominantSchurEval]
  congr 2
  refine YoungDiagram.rowLen_injective (funext fun i => ?_)
  by_cases hi : i < n
  · have h1 := YoungDiagram.rowLen_ofRowLensFin (fun k => (d.1 k).toNat)
      (fun _ _ hij => Int.toNat_le_toNat (hcond.1 hij)) ⟨i, hi⟩
    have h2 := TauCeti.DominantWeight.rowLen_shape d ⟨i, hi⟩
    exact h1.trans h2.symm
  · rw [YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.le_of_not_lt hi),
      TauCeti.DominantWeight.rowLen_shape_eq_zero_of_le d (Nat.le_of_not_lt hi)]

/-- On natural-number dominant coweights cast to `ℤ`, `totalSchurOnInt` agrees with
`dominantSchurEval`. -/
@[simp]
theorem totalSchurOnInt_natCast {R : Type*} [CommSemiring R] {n : ℕ}
    (l : Fin n → ℕ) (hl : Antitone l) (α : Fin n → R) :
    totalSchurOnInt (fun i => (l i : ℤ)) α = dominantSchurEval l hl α := by
  have hcond : Antitone (fun i => (l i : ℤ)) ∧ ∀ i, 0 ≤ (l i : ℤ) :=
    ⟨fun _ _ h => Int.ofNat_le.mpr (hl h), fun i => Int.natCast_nonneg (l i)⟩
  rw [totalSchurOnInt, dite_eq_left_of_eq_true (eq_true hcond)]
  simp only [Int.toNat_natCast]

/-- On a polynomial dominant weight `d` and invertible parameters `α`, `totalSchurOnInt` agrees
with `laurentSchurEval`. -/
theorem totalSchurOnInt_eq_laurentSchurEval_of_isPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (d : TauCeti.DominantWeight n) (hd : d.IsPolynomial) (α : Fin n → Rˣ) :
    totalSchurOnInt d.1 (fun i => (α i : R)) = laurentSchurEval d α := by
  rw [totalSchurOnInt_of_isPolynomial d hd, laurentSchurEval_eq_eval_shape_of_isPolynomial hd]

/-- Outside the dominant chamber (`¬ Antitone l`), `totalSchurOnInt` vanishes. -/
theorem totalSchurOnInt_eq_zero_of_not_antitone {R : Type*} [CommSemiring R] {n : ℕ}
    {l : Fin n → ℤ} (hl : ¬ Antitone l) (α : Fin n → R) :
    totalSchurOnInt l α = 0 := by
  rw [totalSchurOnInt]
  split_ifs with h
  · exact absurd h.1 hl
  · rfl

/-- If any coweight coordinate is negative (`l i < 0`), `totalSchurOnInt` vanishes. -/
theorem totalSchurOnInt_eq_zero_of_neg {R : Type*} [CommSemiring R] {n : ℕ}
    {l : Fin n → ℤ} {i : Fin n} (hi : l i < 0) (α : Fin n → R) :
    totalSchurOnInt l α = 0 := by
  rw [totalSchurOnInt]
  split_ifs with h
  · exact absurd (h.2 i) (not_le_of_gt hi)
  · rfl

/-- Weyl-group symmetry of `totalSchurOnInt` in the Satake parameters. -/
theorem totalSchurOnInt_comp_perm {R : Type*} [CommSemiring R] {n : ℕ}
    (l : Fin n → ℤ) (α : Fin n → R) (w : Equiv.Perm (Fin n)) :
    totalSchurOnInt l (α ∘ w) = totalSchurOnInt l α := by
  rw [totalSchurOnInt, totalSchurOnInt]
  split_ifs with h
  · exact dominantSchurEval_comp_perm _ _ α w
  · rfl

/-! ### 2. Staircase Exponents, Weyl Vandermonde Product, and Jacobi's Bialternant Identity -/

/-- The Weyl half-sum staircase exponent vector $\rho = (n - 1, n - 2, \dots, 0)$ on `Fin n`,
given at index $i$ by $n - 1 - i$. -/
def staircaseExp (n : ℕ) (i : Fin n) : ℕ :=
  n - 1 - (i : ℕ)

/-- Coordinate formula for `staircaseExp`. -/
@[simp] theorem staircaseExp_apply (n : ℕ) (i : Fin n) : staircaseExp n i = n - 1 - (i : ℕ) := rfl

/-- The staircase exponent vector `staircaseExp n` is strictly decreasing on `Fin n`. -/
theorem strictAnti_staircaseExp (n : ℕ) : StrictAnti (staircaseExp n) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hlt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
  simp only [staircaseExp_apply]
  omega

/-- The staircase exponents are pairwise distinct on `Fin n`. -/
theorem injective_staircaseExp (n : ℕ) : Function.Injective (staircaseExp n) :=
  (strictAnti_staircaseExp n).injective

/-- Reversing the index sends `staircaseExp n` to the identity sequence `i ↦ (i : ℕ)`. -/
theorem staircaseExp_rev (n : ℕ) (i : Fin n) : staircaseExp n (Fin.rev i) = (i : ℕ) := by
  have hi := i.isLt
  simp only [staircaseExp_apply, Fin.val_rev]
  omega

/-- The cardinality of `{j : Fin n | i < j}` equals `staircaseExp n i`. -/
theorem card_Ioi_eq_staircaseExp (n : ℕ) (i : Fin n) :
    (Finset.Ioi i).card = staircaseExp n i := Fin.card_Ioi i

/-- The Weyl denominator product $\Delta(\alpha) = \prod_{i < j} (\alpha_i - \alpha_j)$ on
`Fin n → R`. -/
def weylDenomProd {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i - α j)

/-- Unfolding equation for `weylDenomProd`. -/
theorem weylDenomProd_def {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → R) :
    weylDenomProd α = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α i - α j) := rfl

/-- For `n = 0`, the Weyl denominator product is `1`. -/
@[simp] theorem weylDenomProd_zero {R : Type*} [CommRing R] (α : Fin 0 → R) :
    weylDenomProd α = 1 := by simp [weylDenomProd]

/-- For `n = 1`, the Weyl denominator product is `1`. -/
@[simp] theorem weylDenomProd_one {R : Type*} [CommRing R] (α : Fin 1 → R) :
    weylDenomProd α = 1 := by simp [weylDenomProd]

/-- Explicit Weyl denominator product for `n = 2`: `α 0 - α 1`. -/
theorem weylDenomProd_two {R : Type*} [CommRing R] (α : Fin 2 → R) :
    weylDenomProd α = α 0 - α 1 := by
  rw [weylDenomProd, Fin.prod_univ_two]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]

/-- Explicit Weyl denominator product for `n = 3`: `(α 0 - α 1) * (α 0 - α 2) * (α 1 - α 2)`. -/
theorem weylDenomProd_three {R : Type*} [CommRing R] (α : Fin 3 → R) :
    weylDenomProd α = (α 0 - α 1) * (α 0 - α 2) * (α 1 - α 2) := by
  rw [weylDenomProd, Fin.prod_univ_three]
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  rw [h0, h1, h2, Finset.prod_insert h12, Finset.prod_singleton, Finset.prod_singleton,
    Finset.prod_empty, mul_one]

private theorem prod_Ioi_castSucc {M : Type*} [CommMonoid M] {n : ℕ}
    (i : Fin n) (f : Fin (n + 1) → M) :
    ∏ j ∈ Finset.Ioi i.castSucc, f j =
      (∏ k ∈ Finset.Ioi i, f k.castSucc) * f (Fin.last n) := by
  have hset : Finset.Ioi i.castSucc =
      insert (Fin.last n) ((Finset.Ioi i).map Fin.castSuccEmb) := by
    ext j
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
    refine ⟨?_, ?_⟩
    · refine Fin.lastCases (fun _ => Or.inl rfl)
        (fun k hk => Or.inr ⟨k, Fin.castSucc_lt_castSucc_iff.mp hk, rfl⟩) j
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact Fin.castSucc_lt_last i
      · exact Fin.castSucc_lt_castSucc_iff.mpr hk
  have hnotmem : Fin.last n ∉ (Finset.Ioi i).map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro k _ hk
    exact (Fin.castSucc_lt_last k).ne hk
  rw [hset, Finset.prod_insert hnotmem, Finset.prod_map, mul_comm]
  rfl

/-- Polynomial Vandermonde factorization of the staircase alternant:
`alternant (Fin n) R (staircaseExp n) = ∏_{i < j} (X_i - X_j)`. -/
theorem alternant_staircaseExp_eq_prod {R : Type*} [CommRing R] (n : ℕ) :
    TauCeti.alternant (Fin n) R (staircaseExp n) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j) := by
  have hbot : ∀ i, (⊥ : YoungDiagram).rowLen i = 0 := fun i =>
    Nat.eq_zero_of_not_pos fun h =>
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_rowLen.mpr h)
  have hbotc : (⊥ : YoungDiagram).colLen 0 = 0 :=
    Nat.eq_zero_of_not_pos fun h =>
      YoungDiagram.notMem_bot _ (YoungDiagram.mem_iff_lt_colLen.mpr h)
  induction n with
  | zero =>
    simp [TauCeti.alternant_def]
  | succ m ih =>
    have hshapes : YoungDiagram.interlacingShapes m ⊥ = {⊥} := by
      ext ν
      simp only [YoungDiagram.mem_interlacingShapes, Finset.mem_singleton]
      refine ⟨fun h => le_bot_iff.mp h.1.le, ?_⟩
      rintro rfl
      refine ⟨YoungDiagram.interlacedBy_iff.mpr fun i => ?_, ?_⟩
      · simp [hbot]
      · simp [hbotc]
    have hvan0 : TauCeti.alternant (Fin (m + 1)) R (fun j => m - (j : ℕ)) =
        (∏ i : Fin m, (X i.castSucc - X (Fin.last m))) *
          rename Fin.castSucc (TauCeti.alternant (Fin m) R (fun j => m - 1 - (j : ℕ))) := by
      simpa [hshapes, hbot, YoungDiagram.betaNumber_def] using
        TauCeti.alternant_eq_prod_mul_sum_interlacingShapes (R := R) m ⊥ (by simp [hbotc])
    have hst1 : staircaseExp (m + 1) = fun j : Fin (m + 1) => m - (j : ℕ) := by
      funext j
      simp [staircaseExp]
    have hvan : TauCeti.alternant (Fin (m + 1)) R (staircaseExp (m + 1)) =
        (∏ i : Fin m, (X i.castSucc - X (Fin.last m))) *
          rename Fin.castSucc (TauCeti.alternant (Fin m) R (staircaseExp m)) := by
      rw [hst1]
      exact hvan0
    rw [hvan, ih, map_prod, Fin.prod_univ_castSucc]
    have hlast : Finset.Ioi (Fin.last m) = ∅ := by
      ext j
      simp [Fin.le_last]
    rw [hlast, Finset.prod_empty, mul_one]
    have hinner : (∏ i : Fin m, ∏ j ∈ Finset.Ioi i.castSucc,
          ((X i.castSucc : MvPolynomial (Fin (m + 1)) R) - X j)) =
        (∏ i : Fin m, ∏ k ∈ Finset.Ioi i, (X i.castSucc - X k.castSucc)) *
          ∏ i : Fin m, (X i.castSucc - X (Fin.last m)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact prod_Ioi_castSucc i fun j => X i.castSucc - X j
    rw [hinner, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp

/-- Evaluating the staircase alternant at `α : Fin n → R` yields the Weyl Vandermonde product
`weylDenomProd α`. -/
theorem eval_alternant_staircaseExp_eq_weylDenomProd {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → R) :
    MvPolynomial.eval α (TauCeti.alternant (Fin n) R (staircaseExp n)) = weylDenomProd α := by
  rw [alternant_staircaseExp_eq_prod, weylDenomProd, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

/-- Weyl antisymmetry of the Vandermonde denominator product: permuting parameters along
`w : Equiv.Perm (Fin n)` multiplies `weylDenomProd` by `Equiv.Perm.sign w`. -/
theorem weylDenomProd_comp_perm {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → R) (w : Equiv.Perm (Fin n)) :
    weylDenomProd (α ∘ w) = Equiv.Perm.sign w • weylDenomProd α := by
  rw [← eval_alternant_staircaseExp_eq_weylDenomProd,
    ← eval_alternant_staircaseExp_eq_weylDenomProd, ← MvPolynomial.eval_rename,
    TauCeti.rename_alternant]
  simp [Units.smul_def]

/-- If `α` has a repeated coordinate (`¬ Function.Injective α`), `weylDenomProd α = 0`. -/
theorem weylDenomProd_eq_zero_of_not_injective {R : Type*} [CommRing R] {n : ℕ}
    {α : Fin n → R} (hα : ¬ Function.Injective α) :
    weylDenomProd α = 0 := by
  simp only [Function.Injective, not_forall] at hα
  obtain ⟨i, j, hij, hne⟩ := hα
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · rw [weylDenomProd]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) ?_
    exact sub_eq_zero.mpr hij
  · exact absurd rfl hne
  · rw [weylDenomProd]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    refine Finset.prod_eq_zero (Finset.mem_Ioi.mpr hgt) ?_
    exact sub_eq_zero.mpr hij.symm

/-- Over a nontrivial ring without zero divisors, pairwise distinct parameters `α` have nonzero
Weyl denominator product. -/
theorem weylDenomProd_ne_zero_of_injective {R : Type*} [CommRing R] [NoZeroDivisors R]
    [Nontrivial R] {n : ℕ} {α : Fin n → R} (hα : Function.Injective α) :
    weylDenomProd α ≠ 0 := by
  rw [weylDenomProd, Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hne : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  exact sub_ne_zero.mpr (hα.ne hne)

/-- **Division-free Jacobi Bialternant Evaluation**: over any commutative ring `R`, multiplying
`dominantSchurEval l hl α` by `weylDenomProd α` gives the Weyl-alternant sum of shifted monomials
`∑ w : S_n, sign(w) • ∏ i, α(w i) ^ (l i + staircaseExp n i)`. -/
theorem dominantSchurEval_mul_weylDenomProd {R : Type*} [CommRing R] {n : ℕ}
    (l : Fin n → ℕ) (hl : Antitone l) (α : Fin n → R) :
    dominantSchurEval l hl α * weylDenomProd α =
      ∑ w : Equiv.Perm (Fin n),
        Equiv.Perm.sign w • ∏ i : Fin n, α (w i) ^ (l i + staircaseExp n i) := by
  let μ : YoungDiagram := YoungDiagram.ofRowLensFin l hl
  have hμ : μ.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le l hl
  have hbeta : (fun j : Fin n => μ.betaNumber n j) = fun j : Fin n => l j + staircaseExp n j := by
    funext j
    rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_ofRowLensFin l hl j, staircaseExp_apply]
  have hpoly := TauCeti.diagramSchurPoly_mul_alternant (R := R) n μ hμ
  rw [hbeta] at hpoly
  have heval := congrArg (MvPolynomial.eval α) hpoly
  rw [map_mul] at heval
  have hst : (fun j : Fin n => n - 1 - (j : ℕ)) = staircaseExp n := rfl
  rw [hst, eval_alternant_staircaseExp_eq_weylDenomProd] at heval
  rw [dominantSchurEval, heval, TauCeti.alternant_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [Units.smul_def, map_prod]

/-! ### 3. Casselman–Shalika Theorem 5.4 Weyl-Orbit Rational Sum & Gindikin–Karpelevich Sum -/

/-- The normalized Casselman–Shalika Weyl-orbit rational factor
$\prod_{i < j} (1 - \alpha_{w(j)} / \alpha_{w(i)})^{-1}$ at `w : Equiv.Perm (Fin n)`. -/
noncomputable def csWeylFactor {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - ((α (w j) : K) / (α (w i) : K)))⁻¹

/-- Unfolding equation for `csWeylFactor`. -/
theorem csWeylFactor_def {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    csWeylFactor α w =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - ((α (w j) : K) / (α (w i) : K)))⁻¹ :=
  rfl

/-- The **Casselman–Shalika Weyl-orbit rational sum**
$\sum_{w \in S_n} \mathrm{csWeylFactor}(\alpha, w) \prod_i \alpha_{w(i)}^{\lambda_i}$
attached to torus parameters `α : Fin n → Kˣ` and an integer coweight `l : Fin n → ℤ`. -/
noncomputable def casselmanShalikaWeylSum {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (l : Fin n → ℤ) : K :=
  ∑ w : Equiv.Perm (Fin n), csWeylFactor α w * ∏ i : Fin n, ((α (w i) : K) ^ (l i))

/-- Unfolding equation for `casselmanShalikaWeylSum`. -/
theorem casselmanShalikaWeylSum_def {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (l : Fin n → ℤ) :
    casselmanShalikaWeylSum α l =
      ∑ w : Equiv.Perm (Fin n), csWeylFactor α w * ∏ i : Fin n, ((α (w i) : K) ^ (l i)) :=
  rfl

/-- Key root-difference product identity: clearing denominators in
$\prod_{i < j} (1 - \beta_j / \beta_i)$ produces the ratio of the Weyl Vandermonde product
`weylDenomProd β` to the staircase monomial $\prod_i \beta_i^{n - 1 - i}$. -/
theorem prod_one_sub_div_eq_weylDenomProd_div {K : Type*} [Field K] {n : ℕ}
    (β : Fin n → Kˣ) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - (β j : K) / (β i : K))) =
      weylDenomProd (fun i => (β i : K)) / ∏ i : Fin n, (β i : K) ^ (staircaseExp n i) := by
  have inner : ∀ i : Fin n,
      ∏ j ∈ Finset.Ioi i, (1 - (β j : K) / (β i : K)) =
        (∏ j ∈ Finset.Ioi i, ((β i : K) - (β j : K))) / (β i : K) ^ (staircaseExp n i) := by
    intro i
    have hbi : (β i : K) ≠ 0 := Units.ne_zero (β i)
    have hterm : ∀ j ∈ Finset.Ioi i,
        (1 - (β j : K) / (β i : K)) = ((β i : K) - (β j : K)) / (β i : K) := by
      intro j _
      rw [sub_div, div_self hbi]
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, Finset.prod_const,
      card_Ioi_eq_staircaseExp]
  simp_rw [inner, Finset.prod_div_distrib, weylDenomProd]

/-- Expresses `csWeylFactor α w` as a signed staircase monomial divided by the `w`-independent
Weyl denominator `weylDenomProd α`. -/
theorem csWeylFactor_eq_sign_smul_prod_div_weylDenomProd {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    csWeylFactor α w =
      (Equiv.Perm.sign w • ∏ i : Fin n, (α (w i) : K) ^ (staircaseExp n i)) /
        weylDenomProd (fun i => (α i : K)) := by
  have hprod_inv : csWeylFactor α w =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - (α (w j) : K) / (α (w i) : K)))⁻¹ := by
    rw [csWeylFactor]
    simp_rw [← Finset.prod_inv_distrib]
  rw [hprod_inv, prod_one_sub_div_eq_weylDenomProd_div (fun i => α (w i)), inv_div]
  have hw : weylDenomProd (fun i => (α (w i) : K)) =
      Equiv.Perm.sign w • weylDenomProd (fun i => (α i : K)) :=
    weylDenomProd_comp_perm (fun i => (α i : K)) w
  rw [hw]
  have hu : (Equiv.Perm.sign w : ℤ) * (Equiv.Perm.sign w : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hs_sq : (((Equiv.Perm.sign w : ℤ) : K) * ((Equiv.Perm.sign w : ℤ) : K)) = 1 := by
    rw [← Int.cast_mul, hu, Int.cast_one]
  have hs_inv : (((Equiv.Perm.sign w : ℤ) : K))⁻¹ = ((Equiv.Perm.sign w : ℤ) : K) :=
    inv_eq_of_mul_eq_one_right hs_sq
  simp only [Units.smul_def, zsmul_eq_mul, div_eq_mul_inv, mul_inv]
  rw [hs_inv]
  ring

/-- **Master Weyl-Alternant Quotient Formula**: for every integer coweight `l : Fin n → ℤ` and
torus tuple `α : Fin n → Kˣ`, `casselmanShalikaWeylSum α l` equals the generalized alternant
determinant $\det(\alpha_r^{\lambda_c + n - 1 - c})$ divided by `weylDenomProd α`. -/
theorem casselmanShalikaWeylSum_eq_det_div_weylDenomProd {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (l : Fin n → ℤ) :
    casselmanShalikaWeylSum α l =
      (Matrix.of fun r c : Fin n => (α r : K) ^ (l c + (staircaseExp n c : ℤ))).det /
        weylDenomProd (fun i => (α i : K)) := by
  rw [casselmanShalikaWeylSum, Matrix.det_apply, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [csWeylFactor_eq_sign_smul_prod_div_weylDenomProd, div_eq_mul_inv]
  have hprod : (∏ i : Fin n, (α (w i) : K) ^ (staircaseExp n i)) *
        (∏ i : Fin n, (α (w i) : K) ^ (l i)) =
      ∏ i : Fin n, (α (w i) : K) ^ (l i + (staircaseExp n i : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hne : (α (w i) : K) ≠ 0 := Units.ne_zero (α (w i))
    rw [← zpow_natCast (α (w i) : K) (staircaseExp n i), ← zpow_add₀ hne, add_comm]
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  rw [← hprod]
  ring

/-- Shifting every coordinate of `l : Fin n → ℤ` by `m : ℤ` twists `casselmanShalikaWeylSum`
by `(∏ i, α i) ^ m`. -/
theorem casselmanShalikaWeylSum_shift {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (l : Fin n → ℤ) (m : ℤ) :
    casselmanShalikaWeylSum α (fun i => l i + m) =
      (((∏ i, α i) ^ m : Kˣ) : K) * casselmanShalikaWeylSum α l := by
  rw [casselmanShalikaWeylSum, casselmanShalikaWeylSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hp : ∏ i : Fin n, (α (w i) : K) ^ (l i + m) =
      (((∏ i, α i) ^ m : Kˣ) : K) * ∏ i : Fin n, (α (w i) : K) ^ (l i) := by
    have hsplit : ∏ i : Fin n, (α (w i) : K) ^ (l i + m) =
        (∏ i : Fin n, (α (w i) : K) ^ (l i)) * ∏ i : Fin n, (α (w i) : K) ^ m := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact zpow_add₀ (Units.ne_zero (α (w i))) (l i) m
    have hunit : ∏ i : Fin n, (α (w i) : K) ^ m = (((∏ i, α i) ^ m : Kˣ) : K) := by
      have hw : ∏ i : Fin n, α (w i) = ∏ i, α i := Equiv.prod_comp w α
      rw [← hw, ← Finset.prod_zpow]
      simp [Units.coe_prod]
    rw [hsplit, hunit, mul_comm]
  rw [hp]
  ring

/-- Weyl symmetry of `casselmanShalikaWeylSum` in the Satake parameters `α`. -/
theorem casselmanShalikaWeylSum_comp_perm {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (σ : Equiv.Perm (Fin n)) (l : Fin n → ℤ) :
    casselmanShalikaWeylSum (α ∘ σ) l = casselmanShalikaWeylSum α l := by
  simp only [casselmanShalikaWeylSum]
  refine (Equiv.sum_comp (Equiv.mulLeft σ⁻¹) _).symm.trans ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : csWeylFactor (α ∘ σ) (σ⁻¹ * w) = csWeylFactor α w := by
    simp [csWeylFactor]
  rw [Equiv.coe_mulLeft, h1]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private theorem prod_lt_pairs {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p.1 p.2 := by
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j
  simp

/-- Right-multiplying by the longest Weyl element `Fin.revPerm` transforms `csWeylFactor α` into
`csWeylFactor α⁻¹`. -/
theorem csWeylFactor_mul_revPerm {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    csWeylFactor α (w * Fin.revPerm) = csWeylFactor (fun i => (α i)⁻¹) w := by
  simp only [csWeylFactor, prod_lt_pairs]
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let ψ : Fin n × Fin n → Fin n × Fin n := fun p => (Fin.rev p.2, Fin.rev p.1)
  have hmem : ∀ p ∈ S, ψ p ∈ S := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    simp only [S, ψ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Fin.rev_lt_rev.mpr hlt
  have hinv : ∀ p ∈ S, ψ (ψ p) = p := by
    intro p _
    exact Prod.ext (Fin.rev_rev p.1) (Fin.rev_rev p.2)
  refine Finset.prod_nbij' ψ ψ hmem hmem hinv hinv ?_
  intro p _
  simp only [ψ, Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply,
    Units.val_inv_eq_inv_val]
  rw [inv_div_inv]

/-- Contragredient symmetry of `casselmanShalikaWeylSum`: evaluating at `i ↦ -l (Fin.rev i)` equals
evaluating at `l` with inverted torus parameters `α⁻¹`. -/
theorem casselmanShalikaWeylSum_dual {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (l : Fin n → ℤ) :
    casselmanShalikaWeylSum α (fun i => -l (Fin.rev i)) =
      casselmanShalikaWeylSum (fun i => (α i)⁻¹) l := by
  simp only [casselmanShalikaWeylSum]
  refine (Equiv.sum_comp (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n)))
    (fun w => csWeylFactor α w * ∏ i : Fin n, (α (w i) : K) ^ (-l (Fin.rev i)))).symm.trans ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Equiv.coe_mulRight, csWeylFactor_mul_revPerm]
  congr 1
  have hprod := Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin n))
    (fun k => (α (w k) : K) ^ (-l k))
  simpa only [Equiv.Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply, zpow_neg,
    Units.val_inv_eq_inv_val, inv_zpow] using hprod

/-- On regular torus parameters (`Function.Injective α`) and dominant natural-number coweights,
`casselmanShalikaWeylSum` equals `dominantSchurEval`. -/
theorem casselmanShalikaWeylSum_natCast_eq_dominantSchurEval {K : Type*} [Field K] {n : ℕ}
    {α : Fin n → Kˣ} (hα : Function.Injective α) (l : Fin n → ℕ) (hl : Antitone l) :
    casselmanShalikaWeylSum α (fun i => (l i : ℤ)) =
      dominantSchurEval l hl (fun i => (α i : K)) := by
  have hinj : Function.Injective (fun i => (α i : K)) := fun i j h => hα (Units.ext h)
  have hden : weylDenomProd (fun i => (α i : K)) ≠ 0 :=
    weylDenomProd_ne_zero_of_injective hinj
  rw [casselmanShalikaWeylSum_eq_det_div_weylDenomProd, Matrix.det_apply]
  have hnum : (∑ w : Equiv.Perm (Fin n),
        Equiv.Perm.sign w • ∏ i : Fin n,
          (Matrix.of fun r c : Fin n =>
            (α r : K) ^ ((l c : ℤ) + (staircaseExp n c : ℤ))) (w i) i) =
      dominantSchurEval l hl (fun i => (α i : K)) * weylDenomProd (fun i => (α i : K)) := by
    rw [dominantSchurEval_mul_weylDenomProd]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Matrix.of_apply, ← Nat.cast_add, zpow_natCast]
  rw [hnum, mul_div_cancel_right₀ _ hden]

/-- **Casselman–Shalika Theorem 5.4 (Normalized Rational Form)**: for regular Satake parameters
`α : Fin n → Kˣ` (`Function.Injective α`) over any field `K` and **every** dominant weight
`l : TauCeti.DominantWeight n`, the Weyl-orbit rational sum `casselmanShalikaWeylSum α l.1`
equals the Laurent Schur character `laurentSchurEval l α`. -/
theorem casselmanShalikaWeylSum_eq_laurentSchurEval {K : Type*} [Field K] {n : ℕ}
    {α : Fin n → Kˣ} (hα : Function.Injective α) (l : TauCeti.DominantWeight n) :
    casselmanShalikaWeylSum α l.1 = laurentSchurEval l α := by
  have hl_eq : l.1 = fun i : Fin n => (l.detShiftShape.rowLen i : ℤ) + l.detShift := by
    funext i
    exact (TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift l i).symm
  have hanti : Antitone (fun i : Fin n => l.detShiftShape.rowLen i) :=
    fun _ _ hij => l.detShiftShape.rowLen_anti _ _ hij
  have hof : YoungDiagram.ofRowLensFin (fun i : Fin n => l.detShiftShape.rowLen i) hanti =
      l.detShiftShape :=
    YoungDiagram.ofRowLensFin_rowLen l.detShiftShape l.colLen_zero_detShiftShape_le
  rw [hl_eq, casselmanShalikaWeylSum_shift,
    casselmanShalikaWeylSum_natCast_eq_dominantSchurEval hα _ hanti,
    dominantSchurEval, hof, laurentSchurEval]

/-- **Casselman–Shalika Theorem 5.4 (Polynomial Dominant Form)**: when
`l : TauCeti.DominantWeight n` is polynomial (`∀ i, 0 ≤ l.1 i`) and `α` is regular,
`casselmanShalikaWeylSum α l.1` evaluates `TauCeti.diagramSchurPoly n K l.shape`. -/
theorem casselmanShalikaWeylSum_eq_eval_diagramSchurPoly_of_isPolynomial {K : Type*} [Field K]
    {n : ℕ} {α : Fin n → Kˣ} (hα : Function.Injective α) {l : TauCeti.DominantWeight n}
    (hl : l.IsPolynomial) :
    casselmanShalikaWeylSum α l.1 =
      MvPolynomial.eval (fun i => (α i : K)) (TauCeti.diagramSchurPoly n K l.shape) := by
  rw [casselmanShalikaWeylSum_eq_laurentSchurEval hα l,
    laurentSchurEval_eq_eval_shape_of_isPolynomial hl]

/-- On polynomial dominant weights and regular `α`, `casselmanShalikaWeylSum` agrees with
`totalSchurOnInt`. -/
theorem casselmanShalikaWeylSum_eq_totalSchurOnInt_of_isPolynomial {K : Type*} [Field K]
    {n : ℕ} {α : Fin n → Kˣ} (hα : Function.Injective α) {l : TauCeti.DominantWeight n}
    (hl : l.IsPolynomial) :
    casselmanShalikaWeylSum α l.1 = totalSchurOnInt l.1 (fun i => (α i : K)) := by
  rw [casselmanShalikaWeylSum_eq_laurentSchurEval hα l,
    totalSchurOnInt_eq_laurentSchurEval_of_isPolynomial l hl]

/-- **Weyl Rational Constant-Term Identity**: specializing Casselman–Shalika Theorem 5.4 at the
zero weight `l = 0` proves that the rational Weyl factors sum to `1` for any regular `α`. -/
theorem sum_csWeylFactor_eq_one {K : Type*} [Field K] {n : ℕ}
    {α : Fin n → Kˣ} (hα : Function.Injective α) :
    ∑ w : Equiv.Perm (Fin n), csWeylFactor α w = 1 := by
  have h0 := casselmanShalikaWeylSum_eq_laurentSchurEval hα (zeroWeight n)
  rw [laurentSchurEval_zeroWeight] at h0
  simpa [casselmanShalikaWeylSum] using h0

private abbrev UnivPoly (n : ℕ) := MvPolynomial (Fin n) ℤ

private abbrev UnivFrac (n : ℕ) := FractionRing (UnivPoly n)

/-- Universal regular torus tuple $u_i = X_i$ in `FractionRing (MvPolynomial (Fin n) ℤ)`. -/
private noncomputable def univGenericTorus (n : ℕ) (i : Fin n) : (UnivFrac n)ˣ :=
  Units.mk0 (algebraMap (UnivPoly n) (UnivFrac n) (X i)) (by
    intro h
    rw [← map_zero (algebraMap (UnivPoly n) (UnivFrac n))] at h
    exact MvPolynomial.X_ne_zero i (IsFractionRing.injective (UnivPoly n) (UnivFrac n) h))

private theorem injective_univGenericTorus (n : ℕ) : Function.Injective (univGenericTorus n) := by
  intro i j hij
  have hval : (univGenericTorus n i : UnivFrac n) = univGenericTorus n j := congrArg Units.val hij
  exact MvPolynomial.X_injective (IsFractionRing.injective (UnivPoly n) (UnivFrac n) hval)

private theorem eval_complementTableauPoly {S : Type*} [CommRing S] {n : ℕ} (μ : YoungDiagram)
    (M : ℕ)
    (hw_le : ∀ (T : TauCeti.BoundedSSYT n μ) (i : Fin n), TauCeti.BoundedSSYT.weight T i ≤ M)
    (β : Fin n → Sˣ) :
    MvPolynomial.eval (fun i => (β i : S))
        (MvPolynomial.map (Int.castRingHom S)
          (∑ T : TauCeti.BoundedSSYT n μ,
            ∏ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ (M - TauCeti.BoundedSSYT.weight T i))) =
      (((∏ i, β i) ^ M : Sˣ) : S) *
        MvPolynomial.eval (fun i => (((β i)⁻¹ : Sˣ) : S)) (TauCeti.diagramSchurPoly n S μ) := by
  rw [TauCeti.eval_diagramSchurPoly]
  simp only [map_sum, map_prod, map_pow, MvPolynomial.map_X, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hprod_u : (((∏ i, β i) ^ M : Sˣ) : S) = ∏ i : Fin n, (β i : S) ^ M := by
    rw [← Finset.prod_pow]
    simp [Units.coe_prod]
  rw [hprod_u, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hunit : (β i : S) ^ (M - TauCeti.BoundedSSYT.weight T i) *
        (β i : S) ^ TauCeti.BoundedSSYT.weight T i = (β i : S) ^ M := by
    rw [← pow_add, Nat.sub_add_cancel (hw_le T i)]
  have hcan : (β i : S) ^ TauCeti.BoundedSSYT.weight T i *
        ((((β i)⁻¹ : Sˣ) : S) ^ TauCeti.BoundedSSYT.weight T i) = 1 := by
    rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  rw [← hunit, mul_assoc, hcan, mul_one]

/-- **Contragredient / Dual Weight Identity for Laurent Schur Characters**: over **any**
commutative ring `R` and for **any** (not necessarily regular) invertible tuple `α : Fin n → Rˣ`,
`laurentSchurEval (dualWeight l) α = laurentSchurEval l (fun i => (α i)⁻¹)`. -/
theorem laurentSchurEval_dualWeight {R : Type*} [CommRing R] {n : ℕ}
    (l : TauCeti.DominantWeight n) (α : Fin n → Rˣ) :
    laurentSchurEval (dualWeight l) α = laurentSchurEval l (fun i => (α i)⁻¹) := by
  cases n with
  | zero =>
    have hl0 : dualWeight l = l := by
      ext i
      exact i.elim0
    have hα0 : (fun i : Fin 0 => (α i)⁻¹) = α := funext fun i => i.elim0
    rw [hl0, hα0]
  | succ m =>
    let μ : YoungDiagram := l.detShiftShape
    let ν : YoungDiagram := (dualWeight l).detShiftShape
    let B : ℕ := (l.1 0 - l.1 (Fin.last m)).toNat
    let D : ℕ := μ.card
    have hB : (B : ℤ) = l.1 0 - l.1 (Fin.last m) :=
      Int.toNat_of_nonneg (sub_nonneg.mpr (l.antitone (Fin.zero_le _)))
    have hw_le : ∀ (T : TauCeti.BoundedSSYT (m + 1) μ) (i : Fin (m + 1)),
        TauCeti.BoundedSSYT.weight T i ≤ B + D := by
      intro T i
      have hsum : TauCeti.BoundedSSYT.weight T i ≤ ∑ k, TauCeti.BoundedSSYT.weight T k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [TauCeti.BoundedSSYT.sum_weight] at hsum
      exact hsum.trans (Nat.le_add_left D B)
    let P1 : MvPolynomial (Fin (m + 1)) ℤ :=
      (∏ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) ℤ)) ^ D *
        TauCeti.diagramSchurPoly (m + 1) ℤ ν
    let P2 : MvPolynomial (Fin (m + 1)) ℤ :=
      ∑ T : TauCeti.BoundedSSYT (m + 1) μ,
        ∏ i : Fin (m + 1), (X i : MvPolynomial (Fin (m + 1)) ℤ) ^
          (B + D - TauCeti.BoundedSSYT.weight T i)
    have hP_eq : P1 = P2 := by
      let u := univGenericTorus (m + 1)
      have hu_inj : Function.Injective u := injective_univGenericTorus (m + 1)
      have huinv_inj : Function.Injective (fun i => (u i)⁻¹) :=
        fun i j h => hu_inj (inv_injective h)
      have hdual_F : laurentSchurEval (dualWeight l) u =
          laurentSchurEval l (fun i => (u i)⁻¹) := by
        rw [← casselmanShalikaWeylSum_eq_laurentSchurEval hu_inj (dualWeight l),
          ← casselmanShalikaWeylSum_eq_laurentSchurEval huinv_inj l]
        exact casselmanShalikaWeylSum_dual u l.1
      have hdet_l : l.detShift = l.1 (Fin.last m) := rfl
      have hdet_dl : (dualWeight l).detShift = -l.1 0 := by
        simp [dualWeight, TauCeti.DominantWeight.detShift_succ]
      have hprod_inv : ∏ i, (u i)⁻¹ = (∏ i, u i)⁻¹ := Finset.prod_inv_distrib u
      rw [laurentSchurEval, laurentSchurEval, hdet_l, hdet_dl, hprod_inv, inv_zpow'] at hdual_F
      have hscale := congrArg (fun x : UnivFrac (m + 1) =>
        (((∏ i, u i) ^ (l.1 0 + (D : ℤ)) : (UnivFrac (m + 1))ˣ) : UnivFrac (m + 1)) * x) hdual_F
      have hexp1 : l.1 0 + (D : ℤ) + -l.1 0 = (D : ℤ) := by omega
      have hexp2 : l.1 0 + (D : ℤ) + -l.1 (Fin.last m) = ((B + D : ℕ) : ℤ) := by
        push_cast
        omega
      have halg : ∀ q : UnivPoly (m + 1), algebraMap (UnivPoly (m + 1)) (UnivFrac (m + 1)) q =
          MvPolynomial.eval (fun i => (u i : UnivFrac (m + 1)))
            (MvPolynomial.map (Int.castRingHom (UnivFrac (m + 1))) q) := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp =>
          rw [map_mul, map_mul, MvPolynomial.map_X, eval_mul, eval_X, hp]
          rfl
      have hlhs : (((∏ i, u i) ^ (l.1 0 + (D : ℤ)) : (UnivFrac (m + 1))ˣ) : UnivFrac (m + 1)) *
            ((((∏ i, u i) ^ (-l.1 0) : (UnivFrac (m + 1))ˣ) : UnivFrac (m + 1)) *
              MvPolynomial.eval (fun i => (u i : UnivFrac (m + 1)))
                (TauCeti.diagramSchurPoly (m + 1) (UnivFrac (m + 1)) ν)) =
          algebraMap (UnivPoly (m + 1)) (UnivFrac (m + 1)) P1 := by
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, hexp1, zpow_natCast, halg P1]
        simp only [P1, map_mul, map_pow, map_prod, MvPolynomial.map_X,
          TauCeti.map_diagramSchurPoly, eval_X, Units.val_pow_eq_pow_val, Units.coe_prod]
      have hrhs : (((∏ i, u i) ^ (l.1 0 + (D : ℤ)) : (UnivFrac (m + 1))ˣ) : UnivFrac (m + 1)) *
            ((((∏ i, u i) ^ (-l.1 (Fin.last m)) : (UnivFrac (m + 1))ˣ) : UnivFrac (m + 1)) *
              MvPolynomial.eval (fun i => (((u i)⁻¹ : (UnivFrac (m + 1))ˣ) : UnivFrac (m + 1)))
                (TauCeti.diagramSchurPoly (m + 1) (UnivFrac (m + 1)) μ)) =
          algebraMap (UnivPoly (m + 1)) (UnivFrac (m + 1)) P2 := by
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, hexp2, zpow_natCast, halg P2]
        exact (eval_complementTableauPoly μ (B + D) hw_le u).symm
      have hscale' : algebraMap (UnivPoly (m + 1)) (UnivFrac (m + 1)) P1 =
          algebraMap (UnivPoly (m + 1)) (UnivFrac (m + 1)) P2 :=
        hlhs.symm.trans (hscale.trans hrhs)
      exact IsFractionRing.injective (UnivPoly (m + 1)) (UnivFrac (m + 1)) hscale'
    have hR : MvPolynomial.eval (fun i => (α i : R))
          (MvPolynomial.map (Int.castRingHom R) P1) =
        MvPolynomial.eval (fun i => (α i : R))
          (MvPolynomial.map (Int.castRingHom R) P2) :=
      congrArg (fun q => MvPolynomial.eval (fun i => (α i : R))
        (MvPolynomial.map (Int.castRingHom R) q)) hP_eq
    rw [eval_complementTableauPoly μ (B + D) hw_le α] at hR
    have hR_lhs : MvPolynomial.eval (fun i => (α i : R))
          (MvPolynomial.map (Int.castRingHom R) P1) =
        (((∏ i, α i) ^ D : Rˣ) : R) *
          MvPolynomial.eval (fun i => (α i : R)) (TauCeti.diagramSchurPoly (m + 1) R ν) := by
      simp only [P1, map_mul, map_pow, map_prod, MvPolynomial.map_X,
        TauCeti.map_diagramSchurPoly, eval_X, Units.val_pow_eq_pow_val, Units.coe_prod]
    rw [hR_lhs] at hR
    have hdet_l : l.detShift = l.1 (Fin.last m) := rfl
    have hdet_dl : (dualWeight l).detShift = -l.1 0 := by
      simp [dualWeight, TauCeti.DominantWeight.detShift_succ]
    have hprod_inv : ∏ i, (α i)⁻¹ = (∏ i, α i)⁻¹ := Finset.prod_inv_distrib α
    rw [laurentSchurEval, laurentSchurEval, hdet_l, hdet_dl, hprod_inv, inv_zpow']
    have hmul : (((∏ i, α i) ^ (-l.1 0 - (D : ℤ)) : Rˣ) : R) *
          ((((∏ i, α i) ^ D : Rˣ) : R) *
            MvPolynomial.eval (fun i => (α i : R)) (TauCeti.diagramSchurPoly (m + 1) R ν)) =
        (((∏ i, α i) ^ (-l.1 0 - (D : ℤ)) : Rˣ) : R) *
          ((((∏ i, α i) ^ (B + D) : Rˣ) : R) *
            MvPolynomial.eval (fun i => (((α i)⁻¹ : Rˣ) : R))
              (TauCeti.diagramSchurPoly (m + 1) R μ)) :=
      congrArg (fun x : R => (((∏ i, α i) ^ (-l.1 0 - (D : ℤ)) : Rˣ) : R) * x) hR
    have he1 : -l.1 0 - (D : ℤ) + (D : ℤ) = -l.1 0 := by omega
    have he2 : -l.1 0 - (D : ℤ) + ((B + D : ℕ) : ℤ) = -l.1 (Fin.last m) := by
      push_cast
      omega
    rw [← mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_add, he1,
      ← mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_add, he2] at hmul
    exact hmul

/-- The Gindikin–Karpelevich / Casselman–Shalika local Euler numerator
$\prod_{i < j} (1 - q^{-1} \alpha_i / \alpha_j)$ for residue cardinality parameter `qInv = q⁻¹`. -/
noncomputable def gindikinKarpelevichNum {K : Type*} [Field K] {n : ℕ}
    (qInv : K) (α : Fin n → Kˣ) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (1 - qInv * ((α i : K) / (α j : K)))

/-- At `qInv = 0`, `gindikinKarpelevichNum` specializes to `1`. -/
@[simp]
theorem gindikinKarpelevichNum_zero {K : Type*} [Field K] {n : ℕ} (α : Fin n → Kˣ) :
    gindikinKarpelevichNum 0 α = 1 := by
  simp [gindikinKarpelevichNum]

/-- The per-Weyl-element unnormalized Jacquet–Whittaker transition factor from Casselman–Shalika
Theorems 3.1 and 4.2: on non-inversions `w i < w j` it carries the Whittaker functional factor
`1 - qInv * (α (w i) / α (w j))`, on inversions `w j < w i` it carries the Gindikin–Karpelevich
intertwining factor `1 - qInv * (α (w j) / α (w i))`, and in the denominator it carries
`(1 - α (w j) / α (w i))⁻¹`. -/
noncomputable def csJacquetWeylFactor {K : Type*} [Field K] {n : ℕ}
    (qInv : K) (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) : K :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
    (if w i < w j then 1 - qInv * ((α (w i) : K) / (α (w j) : K))
     else 1 - qInv * ((α (w j) : K) / (α (w i) : K))) *
      (1 - ((α (w j) : K) / (α (w i) : K)))⁻¹

/-- At `qInv = 0`, `csJacquetWeylFactor` reduces to `csWeylFactor`. -/
@[simp]
theorem csJacquetWeylFactor_zero {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    csJacquetWeylFactor 0 α w = csWeylFactor α w := by
  simp [csJacquetWeylFactor, csWeylFactor]

/-- The unnormalized Jacquet–Whittaker Weyl-orbit sum
$\sum_{w \in S_n} \mathrm{csJacquetWeylFactor}(q^{-1}, \alpha, w) \prod_i \alpha_{w(i)}^{\lambda_i}$
representing the unnormalized spherical Jacquet integral on $\mathrm{diag}(\varpi^\lambda)$
for dominant $\lambda$. -/
noncomputable def unnormalizedJacquetWeylSum {K : Type*} [Field K] {n : ℕ}
    (qInv : K) (α : Fin n → Kˣ) (l : Fin n → ℤ) : K :=
  ∑ w : Equiv.Perm (Fin n),
    csJacquetWeylFactor qInv α w * ∏ i : Fin n, ((α (w i) : K) ^ (l i))

/-- At `qInv = 0`, `unnormalizedJacquetWeylSum` reduces to `casselmanShalikaWeylSum`. -/
@[simp]
theorem unnormalizedJacquetWeylSum_zero {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (l : Fin n → ℤ) :
    unnormalizedJacquetWeylSum 0 α l = casselmanShalikaWeylSum α l := by
  simp [unnormalizedJacquetWeylSum, casselmanShalikaWeylSum]

/-- **Inversion-Bijection Factorization of `csJacquetWeylFactor`**: for **every** Weyl permutation
`w : Equiv.Perm (Fin n)`, the unordered-pair bijection `{i < j} ↦ {min(w i, w j) < max(w i, w j)}`
collapses the `w`-dependent numerator of `csJacquetWeylFactor qInv α w` into the `w`-independent
Euler factor `gindikinKarpelevichNum qInv α`. -/
theorem csJacquetWeylFactor_eq_mul {K : Type*} [Field K] {n : ℕ}
    (qInv : K) (α : Fin n → Kˣ) (w : Equiv.Perm (Fin n)) :
    csJacquetWeylFactor qInv α w = gindikinKarpelevichNum qInv α * csWeylFactor α w := by
  simp only [csJacquetWeylFactor, gindikinKarpelevichNum, csWeylFactor]
  simp_rw [Finset.prod_mul_distrib]
  congr 1
  rw [prod_lt_pairs, prod_lt_pairs]
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  let φ : Equiv.Perm (Fin n) → Fin n × Fin n → Fin n × Fin n := fun σ p =>
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hmem : ∀ (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n), p ∈ S → φ σ p ∈ S := by
    intro σ p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : σ p.1 ≠ σ p.2 := σ.injective.ne hlt.ne
    simp only [S, φ, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (le_of_not_gt h) hne.symm
  have hinv : ∀ (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n), p ∈ S → φ σ.symm (φ σ p) = p := by
    intro σ p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    simp only [φ]
    split_ifs with h1 h2 h3
    · exact Prod.ext (σ.symm_apply_apply p.1) (σ.symm_apply_apply p.2)
    · exfalso
      apply h2
      simpa using hlt
    · exfalso
      have hbad : p.2 < p.1 := by simpa using h3
      exact lt_asymm hlt hbad
    · exact Prod.ext (σ.symm_apply_apply p.1) (σ.symm_apply_apply p.2)
  refine Finset.prod_nbij' (φ w) (φ w.symm) (hmem w) (hmem w.symm) (hinv w) ?_ ?_
  · intro p hp
    simpa using hinv w.symm p hp
  · intro p _
    simp only [φ]
    split_ifs with h
    · rfl
    · rfl

/-- Exact factorization of `unnormalizedJacquetWeylSum` into `gindikinKarpelevichNum` times
`casselmanShalikaWeylSum` for all integer coweights `l : Fin n → ℤ`. -/
theorem unnormalizedJacquetWeylSum_eq_mul_casselmanShalikaWeylSum {K : Type*} [Field K] {n : ℕ}
    (qInv : K) (α : Fin n → Kˣ) (l : Fin n → ℤ) :
    unnormalizedJacquetWeylSum qInv α l =
      gindikinKarpelevichNum qInv α * casselmanShalikaWeylSum α l := by
  simp only [unnormalizedJacquetWeylSum, casselmanShalikaWeylSum, csJacquetWeylFactor_eq_mul,
    mul_assoc, ← Finset.mul_sum]

/-- **Casselman–Shalika Theorem 5.4 (Unnormalized Jacquet Form)**: for regular Satake parameters
`α : Fin n → Kˣ` and every dominant weight `l : TauCeti.DominantWeight n`,
`unnormalizedJacquetWeylSum qInv α l.1` equals `gindikinKarpelevichNum qInv α` times
`laurentSchurEval l α`. -/
theorem unnormalizedJacquetWeylSum_eq_mul_laurentSchurEval
    {K : Type*} [Field K] {n : ℕ} (qInv : K) {α : Fin n → Kˣ} (hα : Function.Injective α)
    (l : TauCeti.DominantWeight n) :
    unnormalizedJacquetWeylSum qInv α l.1 =
      gindikinKarpelevichNum qInv α * laurentSchurEval l α := by
  rw [unnormalizedJacquetWeylSum_eq_mul_casselmanShalikaWeylSum,
    casselmanShalikaWeylSum_eq_laurentSchurEval hα l]

/-- Evaluating `unnormalizedJacquetWeylSum` at `zeroWeight n` recovers the Gindikin–Karpelevich
spherical normalization factor $\prod_{i < j} (1 - q^{-1} \alpha_i / \alpha_j)$ at the identity. -/
theorem unnormalizedJacquetWeylSum_zeroWeight {K : Type*} [Field K] {n : ℕ}
    (qInv : K) {α : Fin n → Kˣ} (hα : Function.Injective α) :
    unnormalizedJacquetWeylSum qInv α (zeroWeight n).1 = gindikinKarpelevichNum qInv α := by
  rw [unnormalizedJacquetWeylSum_eq_mul_laurentSchurEval qInv hα,
    laurentSchurEval_zeroWeight, mul_one]

/-! ### 4. Weyl Dot-Action Antisymmetry, Singular Wall Vanishing, Sharpness, and Witnesses -/

/-- The $\rho$-shifted **Weyl dot action** $(\sigma \bullet \lambda)_i =
\lambda_{\sigma(i)} + \rho_{\sigma(i)} - \rho_i$ of `σ : Equiv.Perm (Fin n)` on integer coweights
`l : Fin n → ℤ`. -/
def weylDotAction {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℤ) (i : Fin n) : ℤ :=
  l (σ i) + (staircaseExp n (σ i) : ℤ) - (staircaseExp n i : ℤ)

/-- Shifted-exponent characterization: `(weylDotAction σ l) + ρ = (l + ρ) ∘ σ`. -/
theorem weylDotAction_add_staircaseExp {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℤ)
    (i : Fin n) :
    weylDotAction σ l i + (staircaseExp n i : ℤ) =
      l (σ i) + (staircaseExp n (σ i) : ℤ) :=
  sub_add_cancel _ _

/-- The identity permutation acts trivially under `weylDotAction`. -/
@[simp]
theorem weylDotAction_one {n : ℕ} (l : Fin n → ℤ) : weylDotAction 1 l = l := by
  funext i
  simp [weylDotAction]

/-- Right composition law `weylDotAction (σ * τ) l = weylDotAction τ (weylDotAction σ l)`. -/
theorem weylDotAction_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (l : Fin n → ℤ) :
    weylDotAction (σ * τ) l = weylDotAction τ (weylDotAction σ l) := by
  funext i
  simp only [weylDotAction, Equiv.Perm.coe_mul, Function.comp_apply]
  omega

/-- **Weyl Dot-Action Antisymmetry of `casselmanShalikaWeylSum`**: permuting `l + ρ` by `σ`
multiplies `casselmanShalikaWeylSum α l` by `Equiv.Perm.sign σ`. -/
theorem casselmanShalikaWeylSum_weylDotAction {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) (σ : Equiv.Perm (Fin n)) (l : Fin n → ℤ) :
    casselmanShalikaWeylSum α (weylDotAction σ l) =
      Equiv.Perm.sign σ • casselmanShalikaWeylSum α l := by
  rw [casselmanShalikaWeylSum_eq_det_div_weylDenomProd,
    casselmanShalikaWeylSum_eq_det_div_weylDenomProd]
  let A : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun r c : Fin n => (α r : K) ^ (l c + (staircaseExp n c : ℤ))
  have hmat : (Matrix.of fun r c : Fin n =>
        (α r : K) ^ (weylDotAction σ l c + (staircaseExp n c : ℤ))) =
      A.submatrix id σ := by
    ext r c
    simp only [A, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    rw [weylDotAction_add_staircaseExp]
  rw [hmat, Matrix.det_permute']
  simp only [A, Units.smul_def, zsmul_eq_mul, mul_div_assoc]

/-- **Singular Root-Hyperplane Vanishing**: if `l : Fin n → ℤ` lies on a shifted root hyperplane
`l i + staircaseExp n i = l j + staircaseExp n j` for distinct indices `i ≠ j`, then
`casselmanShalikaWeylSum α l = 0`. -/
theorem casselmanShalikaWeylSum_eq_zero_of_wall {K : Type*} [Field K] {n : ℕ}
    (α : Fin n → Kˣ) {l : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hwall : l i + (staircaseExp n i : ℤ) = l j + (staircaseExp n j : ℤ)) :
    casselmanShalikaWeylSum α l = 0 := by
  rw [casselmanShalikaWeylSum_eq_det_div_weylDenomProd]
  have hdet : (Matrix.of fun r c : Fin n =>
      (α r : K) ^ (l c + (staircaseExp n c : ℤ))).det = 0 :=
    Matrix.det_zero_of_column_eq hij fun r => by
      simp only [Matrix.of_apply]
      rw [hwall]
  rw [hdet, zero_div]

/-- **Adjacent Simple-Root Wall Vanishing**: if `l_{r} = l_{r+1} - 1` for some adjacent pair
`(r.castSucc, r.succ)` in `Fin (m + 2)`, then `casselmanShalikaWeylSum α l = 0`. -/
theorem casselmanShalikaWeylSum_eq_zero_of_adjacent_wall {K : Type*} [Field K] {m : ℕ}
    (α : Fin (m + 2) → Kˣ) {l : Fin (m + 2) → ℤ} (r : Fin (m + 1))
    (hr : l r.castSucc = l r.succ - 1) :
    casselmanShalikaWeylSum α l = 0 := by
  have hne : r.castSucc ≠ r.succ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  have hwall : l r.castSucc + (staircaseExp (m + 2) r.castSucc : ℤ) =
      l r.succ + (staircaseExp (m + 2) r.succ : ℤ) := by
    have hlt := r.isLt
    simp only [staircaseExp_apply, Fin.val_castSucc, Fin.val_succ]
    omega
  exact casselmanShalikaWeylSum_eq_zero_of_wall α hne hwall

/-- Singular root-hyperplane vanishing also annihilates `unnormalizedJacquetWeylSum`. -/
theorem unnormalizedJacquetWeylSum_eq_zero_of_wall {K : Type*} [Field K] {n : ℕ}
    (qInv : K) (α : Fin n → Kˣ) {l : Fin n → ℤ} {i j : Fin n} (hij : i ≠ j)
    (hwall : l i + (staircaseExp n i : ℤ) = l j + (staircaseExp n j : ℤ)) :
    unnormalizedJacquetWeylSum qInv α l = 0 := by
  rw [unnormalizedJacquetWeylSum_eq_mul_casselmanShalikaWeylSum,
    casselmanShalikaWeylSum_eq_zero_of_wall α hij hwall, mul_zero]

/-- **Sharpness Outside the Dominant Chamber (`GL_2`, `λ = (0, 2)`)**: for regular `α : Fin 2 → Kˣ`,
the non-dominant coweight `![0, 2]` has regular shifted weight `λ + ρ = (1, 2) = swap(2, 1)` in the
opposite Weyl chamber, so `casselmanShalikaWeylSum α ![0, 2] = -((α 0 : K) * (α 1 : K))`. -/
theorem casselmanShalikaWeylSum_fin2_nonDominant_zero_two {K : Type*} [Field K]
    {α : Fin 2 → Kˣ} (hα : Function.Injective α) :
    casselmanShalikaWeylSum α ![0, 2] = -((α 0 : K) * (α 1 : K)) := by
  let d11 : TauCeti.DominantWeight 2 := ⟨![1, 1], by decide⟩
  have hdot : (![0, 2] : Fin 2 → ℤ) = weylDotAction (Equiv.swap (0 : Fin 2) 1) d11.1 := by
    funext i
    fin_cases i
    · decide
    · decide
  have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 :=
    Equiv.Perm.sign_swap (by decide)
  have hd11_eq : d11 = (zeroWeight 2).shift 1 := by
    ext i
    fin_cases i
    · rfl
    · rfl
  rw [hdot, casselmanShalikaWeylSum_weylDotAction, hsign,
    casselmanShalikaWeylSum_eq_laurentSchurEval hα d11, hd11_eq,
    laurentSchurEval_shift (by omega), laurentSchurEval_zeroWeight]
  simp [Fin.prod_univ_two]

/-- For regular `α : Fin 2 → Kˣ`, `casselmanShalikaWeylSum α ![0, 2]` is strictly nonzero, whereas
`totalSchurOnInt ![0, 2]` vanishes, proving that Casselman–Shalika Theorem 5.4 cannot extend past
the dominant chamber `Antitone λ`. -/
theorem casselmanShalikaWeylSum_fin2_ne_totalSchurOnInt {K : Type*} [Field K]
    {α : Fin 2 → Kˣ} (hα : Function.Injective α) :
    casselmanShalikaWeylSum α ![0, 2] ≠ 0 ∧
      totalSchurOnInt ![0, 2] (fun i => (α i : K)) = 0 ∧
      casselmanShalikaWeylSum α ![0, 2] ≠ totalSchurOnInt ![0, 2] (fun i => (α i : K)) := by
  have hval := casselmanShalikaWeylSum_fin2_nonDominant_zero_two hα
  have hnz : casselmanShalikaWeylSum α ![0, 2] ≠ 0 := by
    rw [hval]
    exact neg_ne_zero.mpr (mul_ne_zero (Units.ne_zero (α 0)) (Units.ne_zero (α 1)))
  have hnot_anti : ¬ Antitone (![0, 2] : Fin 2 → ℤ) := by decide
  have htot : totalSchurOnInt ![0, 2] (fun i => (α i : K)) = 0 :=
    totalSchurOnInt_eq_zero_of_not_antitone hnot_anti (fun i => (α i : K))
  refine ⟨hnz, htot, ?_⟩
  rw [htot]
  exact hnz

/-! ### 5. Concrete Unconditional Evaluations over `ℚ` and `ℂ` (`n = 1, 2, 3`) -/

/-- Concrete rank-`1` torus parameter `α = (2)` over `ℚ`. -/
def ratTorus1 : Fin 1 → ℚˣ := fun _ => Units.mk0 2 (by norm_num)

/-- Concrete regular rank-`2` torus parameter `α = (2, 3)` over `ℚ`. -/
def ratTorus2 : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]

/-- Concrete regular rank-`3` torus parameter `α = (1, 2, 4)` over `ℚ`. -/
def ratTorus3 : Fin 3 → ℚˣ :=
  ![Units.mk0 1 (by norm_num), Units.mk0 2 (by norm_num), Units.mk0 4 (by norm_num)]

/-- Concrete regular rank-`2` torus parameter `α = (1, i)` over `ℂ`. -/
noncomputable def complexTorus2 : Fin 2 → ℂˣ := ![1, Units.mk0 Complex.I Complex.I_ne_zero]

/-- Concrete regular rank-`3` torus parameter `α = (1, -1, i)` over `ℂ`. -/
noncomputable def complexTorus3 : Fin 3 → ℂˣ :=
  ![1, Units.mk0 (-1) (by norm_num), Units.mk0 Complex.I Complex.I_ne_zero]

/-- Regularity (`Function.Injective`) of `ratTorus1`. -/
theorem injective_ratTorus1 : Function.Injective ratTorus1 :=
  fun i j _ => Subsingleton.elim i j

/-- Regularity (`Function.Injective`) of `ratTorus2`. -/
theorem injective_ratTorus2 : Function.Injective ratTorus2 := by decide

/-- Regularity (`Function.Injective`) of `ratTorus3`. -/
theorem injective_ratTorus3 : Function.Injective ratTorus3 := by decide

private theorem complex_ne_I_of_im_zero {z : ℂ} (hz : z.im = 0) : z ≠ Complex.I := by
  intro h
  have him := congrArg Complex.im h
  rw [hz, Complex.I_im] at him
  exact zero_ne_one him

/-- Regularity (`Function.Injective`) of `complexTorus2`. -/
theorem injective_complexTorus2 : Function.Injective complexTorus2 := by
  intro i j hij
  have hv : (complexTorus2 i : ℂ) = complexTorus2 j := congrArg Units.val hij
  have h1I : (1 : ℂ) ≠ Complex.I := complex_ne_I_of_im_zero Complex.one_im
  fin_cases i
  · fin_cases j
    · rfl
    · exact absurd (by simpa [complexTorus2] using hv) h1I
  · fin_cases j
    · exact absurd (by simpa [complexTorus2] using hv.symm) h1I
    · rfl

/-- Regularity (`Function.Injective`) of `complexTorus3`. -/
theorem injective_complexTorus3 : Function.Injective complexTorus3 := by
  intro i j hij
  have hv : (complexTorus3 i : ℂ) = complexTorus3 j := congrArg Units.val hij
  have h1I : (1 : ℂ) ≠ Complex.I := complex_ne_I_of_im_zero Complex.one_im
  have hm1I : (-1 : ℂ) ≠ Complex.I := complex_ne_I_of_im_zero (by simp)
  fin_cases i
  · fin_cases j
    · rfl
    · norm_num [complexTorus3] at hv
    · exact absurd (by simpa [complexTorus3] using hv) h1I
  · fin_cases j
    · norm_num [complexTorus3] at hv
    · rfl
    · exact absurd (by simpa [complexTorus3] using hv) hm1I
  · fin_cases j
    · exact absurd (by simpa [complexTorus3] using hv.symm) h1I
    · exact absurd (by simpa [complexTorus3] using hv.symm) hm1I
    · rfl

/-- Concrete `GL_1(ℚ)` Casselman–Shalika evaluation at weight `(3)` and `α = (2)`:
`casselmanShalikaWeylSum = 8` and contragredient evaluation gives `1 / 8`. -/
theorem rat_gl1_casselmanShalika_eval :
    casselmanShalikaWeylSum ratTorus1 ![3] = 8 ∧
      casselmanShalikaWeylSum ratTorus1 (dualWeight ⟨![3], by decide⟩).1 = 1 / 8 := by
  constructor
  · simp [casselmanShalikaWeylSum, csWeylFactor, ratTorus1]
    norm_num
  · simp [casselmanShalikaWeylSum, csWeylFactor, dualWeight, ratTorus1]
    norm_num

/-- Concrete `GL_2(ℚ)` evaluations at `α = (2, 3)`:
1. Standard representation weight `(1, 0)`: `casselmanShalikaWeylSum = 5`,
2. Adjoint traceless weight `(1, -1)`: `laurentSchurEval = 19 / 6`,
3. Singular wall `(-1, 0)`: `casselmanShalikaWeylSum = 0`,
4. Opposite-chamber regular weight `(0, 2)`: `casselmanShalikaWeylSum = -6`. -/
theorem rat_gl2_casselmanShalika_eval :
    casselmanShalikaWeylSum ratTorus2 ![1, 0] = 5 ∧
      laurentSchurEval ⟨![1, -1], by decide⟩ ratTorus2 = 19 / 6 ∧
      casselmanShalikaWeylSum ratTorus2 ![-1, 0] = 0 ∧
      casselmanShalikaWeylSum ratTorus2 ![0, 2] = -6 := by
  have hsum10 : casselmanShalikaWeylSum ratTorus2 ![1, 0] = 5 := by
    rw [casselmanShalikaWeylSum_eq_det_div_weylDenomProd, Matrix.det_fin_two, weylDenomProd_two]
    simp [ratTorus2, staircaseExp]
    norm_num
  refine ⟨hsum10, ?_, ?_, ?_⟩
  · rw [← casselmanShalikaWeylSum_eq_laurentSchurEval injective_ratTorus2 ⟨![1, -1], by decide⟩,
      casselmanShalikaWeylSum_eq_det_div_weylDenomProd, Matrix.det_fin_two, weylDenomProd_two]
    simp [ratTorus2, staircaseExp]
    norm_num
  · exact casselmanShalikaWeylSum_eq_zero_of_adjacent_wall ratTorus2 (0 : Fin 1) (by decide)
  · rw [casselmanShalikaWeylSum_fin2_nonDominant_zero_two injective_ratTorus2]
    simp [ratTorus2]
    norm_num

/-- Concrete `GL_2(ℚ)` unnormalized Jacquet–Whittaker evaluation at `q⁻¹ = 1 / 5` and
`α = (2, 3)`: at `zeroWeight 2` the unnormalized Jacquet sum equals `13 / 15`, and at the
standard weight `(1, 0)` it equals `13 / 3`. -/
theorem rat_gl2_unnormalizedJacquet_eval :
    gindikinKarpelevichNum (1 / 5 : ℚ) ratTorus2 = 13 / 15 ∧
      unnormalizedJacquetWeylSum (1 / 5 : ℚ) ratTorus2 (zeroWeight 2).1 = 13 / 15 ∧
      unnormalizedJacquetWeylSum (1 / 5 : ℚ) ratTorus2 ![1, 0] = 13 / 3 := by
  have hgk : gindikinKarpelevichNum (1 / 5 : ℚ) ratTorus2 = 13 / 15 := by
    rw [gindikinKarpelevichNum, Fin.prod_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]
    simp [ratTorus2]
    norm_num
  refine ⟨hgk, ?_, ?_⟩
  · rw [unnormalizedJacquetWeylSum_zeroWeight (1 / 5 : ℚ) injective_ratTorus2, hgk]
  · rw [unnormalizedJacquetWeylSum_eq_mul_casselmanShalikaWeylSum, hgk,
      rat_gl2_casselmanShalika_eval.1]
    norm_num

/-- Concrete `GL_3(ℚ)` evaluations at `α = (1, 2, 4)`:
1. Constant-term sum `∑ w : S_3, csWeylFactor ratTorus3 w = 1`,
2. Hook dominant weight `(2, 1, 0)`: `dominantSchurEval = 90` and `totalSchurOnInt = 90`,
3. Singular simple-root wall `(1, 2, 0)`: `casselmanShalikaWeylSum = 0`,
4. Weyl dot-action reflection on `(1, 1, 1)`: `casselmanShalikaWeylSum = -8`. -/
theorem rat_gl3_casselmanShalika_eval :
    (∑ w : Equiv.Perm (Fin 3), csWeylFactor ratTorus3 w) = 1 ∧
      dominantSchurEval ![2, 1, 0] (by decide) (fun i => (ratTorus3 i : ℚ)) = 90 ∧
      totalSchurOnInt ![2, 1, 0] (fun i => (ratTorus3 i : ℚ)) = 90 ∧
      casselmanShalikaWeylSum ratTorus3 ![1, 2, 0] = 0 ∧
      casselmanShalikaWeylSum ratTorus3 (weylDotAction (Equiv.swap (0 : Fin 3) 1) ![1, 1, 1]) =
        -8 := by
  have hcs210 : casselmanShalikaWeylSum ratTorus3 (fun i => ((![2, 1, 0] : Fin 3 → ℕ) i : ℤ)) =
      90 := by
    rw [casselmanShalikaWeylSum_eq_det_div_weylDenomProd, Matrix.det_fin_three,
      weylDenomProd_three]
    simp [ratTorus3, staircaseExp]
    norm_num
  have hdom210 : dominantSchurEval ![2, 1, 0] (by decide) (fun i => (ratTorus3 i : ℚ)) = 90 :=
    (casselmanShalikaWeylSum_natCast_eq_dominantSchurEval injective_ratTorus3 ![2, 1, 0]
      (by decide)).symm.trans hcs210
  have htot210 : totalSchurOnInt ![2, 1, 0] (fun i => (ratTorus3 i : ℚ)) = 90 := by
    have hcast : (fun i : Fin 3 => ((![2, 1, 0] : Fin 3 → ℕ) i : ℤ)) = ![2, 1, 0] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
    rw [← hcast, totalSchurOnInt_natCast _ (by decide)]
    exact hdom210
  have hcs111 : casselmanShalikaWeylSum ratTorus3 ![1, 1, 1] = 8 := by
    rw [casselmanShalikaWeylSum_eq_det_div_weylDenomProd, Matrix.det_fin_three,
      weylDenomProd_three]
    simp [ratTorus3, staircaseExp]
    norm_num
  refine ⟨sum_csWeylFactor_eq_one injective_ratTorus3, hdom210, htot210, ?_, ?_⟩
  · exact casselmanShalikaWeylSum_eq_zero_of_adjacent_wall ratTorus3 (0 : Fin 2) (by decide)
  · rw [casselmanShalikaWeylSum_weylDotAction, Equiv.Perm.sign_swap (by decide), hcs111]
    norm_num [Units.smul_def]

/-- Concrete `GL_2(ℂ)` and `GL_3(ℂ)` evaluations over `ℂ` at roots of unity `complexTorus2 = (1, i)`
and `complexTorus3 = (1, -1, i)`: verifies `weylDenomProd`, `casselmanShalikaWeylSum`,
`unnormalizedJacquetWeylSum`, `csJacquetWeylFactor`, and `laurentSchurEval` at `dualWeight`. -/
theorem complex_gl2_gl3_casselmanShalika_eval :
    weylDenomProd (fun i => (complexTorus2 i : ℂ)) = 1 - Complex.I ∧
      casselmanShalikaWeylSum complexTorus2 ![0, 2] = -Complex.I ∧
      laurentSchurEval (dualWeight ((zeroWeight 2).shift 1)) complexTorus2 = -Complex.I ∧
      csJacquetWeylFactor (1 / 2 : ℂ) complexTorus2 1 =
        gindikinKarpelevichNum (1 / 2 : ℂ) complexTorus2 * csWeylFactor complexTorus2 1 ∧
      unnormalizedJacquetWeylSum (1 / 3 : ℂ) complexTorus3 (zeroWeight 3).1 =
        gindikinKarpelevichNum (1 / 3 : ℂ) complexTorus3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [weylDenomProd_two]
    simp [complexTorus2]
  · rw [casselmanShalikaWeylSum_fin2_nonDominant_zero_two injective_complexTorus2]
    simp [complexTorus2]
  · rw [dualWeight_shift, dualWeight_zeroWeight, laurentSchurEval_shift (by omega),
      laurentSchurEval_zeroWeight]
    simp only [Fin.prod_univ_two, complexTorus2, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zpow_neg, zpow_one, Units.val_inv_eq_inv_val]
    have hI : (Units.mk0 Complex.I Complex.I_ne_zero : ℂ) = Complex.I := rfl
    rw [hI, Complex.inv_I, mul_one]
  · exact csJacquetWeylFactor_eq_mul (1 / 2 : ℂ) complexTorus2 1
  · exact unnormalizedJacquetWeylSum_zeroWeight (1 / 3 : ℂ) injective_complexTorus3

end Automorphic.WeylBialternant
