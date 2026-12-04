module

public import PaperLib.NumberTheory.GaloisRepresentations.QuadraticExtensionPatching
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Frobenius–Satake Characteristic Polynomial Matching and Ramanujan Purity

Following G. Chenevier and M. Harris (2013), *Construction of automorphic Galois representations,
II*, Cambridge J. Math. 1, 53–73 (Theorem 1.2), and L. Clozel, M. Harris, and R. Taylor (2008),
Publ. Math. Inst. Hautes Études Sci. 108, 1–181, this module establishes the local unramified
Frobenius–Satake characteristic polynomial identity
$$\det\bigl(I_n - q_w^{-s}\, r_{\ell, \iota}(\Pi)(\mathrm{Frob}_w)\bigr) =
  L\bigl(s + \tfrac{n - 1}{2},\, \iota \Pi_w\bigr)^{-1}$$
and its algebraic and analytic consequences across all ranks $n \ge 2$:
1. Reverse characteristic polynomials (`Matrix.charpolyRev`), conjugation invariance, conjugate
   self-dual Frobenius polynomial symmetry, and exact multiset eigenvalue matching
   (`inverseEulerPoly_eq_iff_multiset_eq`).
2. Power-sum Newton recurrences (`newton_inverseEulerPoly_coeff_recurrence`) and finite-trace
   Satake multiset rigidity (`multiset_eq_of_satakePowerSum_eq`).
3. Half-integral $q_w^{(n-1)/2}$ Satake shifts (`UnramifiedSatakeSpectrum`), Ramanujan unit-circle
   purity equivalences, and right-half-plane Euler factor non-vanishing.
4. Full Chenevier–Harris Frobenius–Satake matching (`FrobeniusSatakeMatching`,
   `chenevier_harris_frobenius_satake_identity`), conjugate-reciprocal Satake multiset symmetry,
   and Rankin–Selberg tensor power-sum and purity compatibility.
5. Sharpness counterexamples: general-rank Arthur-type non-tempered parameters and off-centered
   shift perturbations $(n - 1)/2 + \delta$ ($\delta \ne 0$).
-/

@[expose] public section

namespace GaloisRepresentations

open Finset Matrix Polynomial
open scoped GaloisRepresentations ComplexConjugate

/-! ### 1. Reverse Characteristic Polynomials and One-to-One Multiset Eigenvalue Matching -/

/-- Evaluation of `A.charpolyRev` at $u \in K$ equals $\det(I_n - u A)$. -/
theorem eval_charpolyRev_eq_det_one_sub_smul {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (u : K) :
    Polynomial.eval u A.charpolyRev = Matrix.det (1 - u • A) := by
  rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · simp [hij]
    ring

/-- Relation between reverse and monic characteristic polynomials at any unit $u \in K^\times$:
$\det(I_n - u A) = u^n \det(u^{-1} I_n - A)$. -/
theorem eval_charpolyRev_unit_eq_pow_mul_eval_charpoly {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (u : Kˣ) :
    Polynomial.eval (u : K) A.charpolyRev =
      (u : K) ^ n * Polynomial.eval ((u⁻¹ : Kˣ) : K) A.charpoly := by
  rw [eval_charpolyRev_eq_det_one_sub_smul, Matrix.eval_charpoly]
  have hscalar_det : (u : K) ^ n = Matrix.det (Matrix.scalar (Fin n) (u : K)) := by
    simp [Matrix.scalar_apply, Matrix.det_diagonal, Fintype.card_fin]
  have hscalar_mul : Matrix.scalar (Fin n) (u : K) * A = (u : K) • A := by
    ext i j
    simp [Matrix.scalar_apply]
  rw [hscalar_det, ← Matrix.det_mul, mul_sub, ← map_mul, Units.mul_inv, map_one, hscalar_mul]

/-- Transpose invariance of the reverse characteristic polynomial $\det(I_n - X A)$. -/
@[scoped simp]
theorem charpolyRev_transpose_eq {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.transpose.charpolyRev = A.charpolyRev := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Matrix.det_transpose (1 - (X : K[X]) • A.map C)]
  congr 1
  ext i j
  simp [Matrix.one_apply, eq_comm]

/-- Conjugation invariance of `Matrix.charpolyRev` under $\mathrm{GL}_n(K)$. -/
theorem charpolyRev_units_conj_eq {K : Type*} [CommRing K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (A : Matrix (Fin n) (Fin n) K) :
    (P.val * A * (P⁻¹).val).charpolyRev = A.charpolyRev := by
  let Q : Matrix (Fin n) (Fin n) K[X] := P.val.map C
  let Qinv : Matrix (Fin n) (Fin n) K[X] := (P⁻¹).val.map C
  have hQQinv : Q * Qinv = 1 := by
    change RingHom.mapMatrix C P.val * RingHom.mapMatrix C (P⁻¹).val = 1
    rw [← map_mul, Units.mul_inv, map_one]
  have hQconj : Q * A.map C * Qinv = (P.val * A * (P⁻¹).val).map C := by
    change RingHom.mapMatrix C P.val * RingHom.mapMatrix C A * RingHom.mapMatrix C (P⁻¹).val =
      RingHom.mapMatrix C (P.val * A * (P⁻¹).val)
    rw [← map_mul, ← map_mul]
  have hmat : 1 - (X : K[X]) • (P.val * A * (P⁻¹).val).map C =
      Q * (1 - (X : K[X]) • A.map C) * Qinv := by
    rw [mul_sub, sub_mul, mul_one, hQQinv, ← hQconj]
    congr 1
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_assoc]
  rw [Matrix.charpolyRev, hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, hQQinv, Matrix.det_one, one_mul, ← Matrix.charpolyRev]

/-- Scaling $A \mapsto c \cdot A$ composes `A.charpolyRev` with $c X$. -/
theorem charpolyRev_smul_eq_comp {K : Type*} [CommRing K] {n : ℕ}
    (c : K) (A : Matrix (Fin n) (Fin n) K) :
    (c • A).charpolyRev = A.charpolyRev.comp (C c * X) := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, Polynomial.comp,
    ← Polynomial.coe_eval₂RingHom, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_eval₂RingHom]
  by_cases hij : i = j
  · subst hij
    simp
    ring
  · simp [hij]
    ring

/-- **Conjugate Self-Dual Reverse Characteristic Polynomial Symmetry**: under
`IsConjugateSelfDualRep R`, $\det(I_n - X \rho(c(g))) = \det(I_n - \chi(g) X \rho(g)^{-1})$. -/
theorem charpolyRev_conjAut_eq_charpolyRev_twistedInv {G K : Type*} [Group G] [CommRing K]
    {n : ℕ} {R : PolarizedGaloisRepresentation G K n} (hsd : IsConjugateSelfDualRep R) (g : G) :
    (R.rep (R.conjAut g)).val.charpolyRev =
      (((R.rep g)⁻¹).val).charpolyRev.comp (C ((R.similitudeChar g : Kˣ) : K) * X) := by
  have hm := congr_arg Matrix.charpolyRev (isConjugateSelfDualRep_matrix_eq hsd g)
  rwa [charpolyRev_units_conj_eq, charpolyRev_smul_eq_comp, charpolyRev_transpose_eq] at hm

/-- Inverse local Euler polynomial $\prod_{j = 0}^{n - 1} (1 - \beta_j X) \in K[X]$ attached to an
$n$-tuple of Frobenius/Satake parameters $\beta : \mathrm{Fin}\,n \to K$. -/
noncomputable def inverseEulerPoly {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) : K[X] :=
  ∏ j : Fin n, (1 - C (β j) * X)

@[scoped simp]
theorem eval_inverseEulerPoly {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) (u : K) :
    Polynomial.eval u (inverseEulerPoly β) = ∏ j : Fin n, (1 - β j * u) := by
  simp [inverseEulerPoly, Polynomial.eval_prod]

@[scoped simp]
theorem coeff_zero_inverseEulerPoly {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) :
    (inverseEulerPoly β).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_inverseEulerPoly]
  simp

/-- The reverse characteristic polynomial of a diagonal matrix $\mathrm{diag}(\beta)$ equals
`inverseEulerPoly β`. -/
theorem charpolyRev_diagonal_eq_inverseEulerPoly {K : Type*} [CommRing K] {n : ℕ}
    (β : Fin n → K) :
    (Matrix.diagonal β).charpolyRev = inverseEulerPoly β := by
  have hdiag : (1 : Matrix (Fin n) (Fin n) K[X]) - (X : K[X]) • (Matrix.diagonal β).map C =
      Matrix.diagonal (fun j => 1 - C (β j) * X) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [mul_comm]
    · simp [hij]
  rw [Matrix.charpolyRev, hdiag, Matrix.det_diagonal, inverseEulerPoly]

/-- Any matrix conjugate in $\mathrm{GL}_n(K)$ to $\mathrm{diag}(\beta)$ has reverse characteristic
polynomial `inverseEulerPoly β`. -/
theorem charpolyRev_eq_inverseEulerPoly_of_conj_diagonal {K : Type*} [CommRing K] {n : ℕ}
    {P : Matrix.GeneralLinearGroup (Fin n) K} {A : Matrix (Fin n) (Fin n) K} {β : Fin n → K}
    (hdiag : P.val * A * (P⁻¹).val = Matrix.diagonal β) :
    A.charpolyRev = inverseEulerPoly β := by
  rw [← charpolyRev_units_conj_eq P A, hdiag, charpolyRev_diagonal_eq_inverseEulerPoly]

/-- Over a nontrivial commutative ring, `Polynomial.reflect n` recovers `M.charpoly` from
`M.charpolyRev`. -/
theorem reflect_charpolyRev_eq_charpoly {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) :
    Polynomial.reflect n M.charpolyRev = M.charpoly := by
  have hd : M.charpoly.natDegree = n := by
    rw [M.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [← M.reverse_charpoly, Polynomial.reverse, hd]
  ext i
  rw [Polynomial.coeff_reflect, Polynomial.coeff_reflect, Polynomial.revAt_invol]

/-- **One-to-One Multiset Frobenius–Satake Parameter Matching**: over any integral domain $K$, two
parameter vectors $\beta_1, \beta_2 : \mathrm{Fin}\,n \to K$ have identical inverse Euler
polynomials $\prod_j (1 - \beta_j X)$ if and only if they determine the exact same multiset of $n$
parameters. -/
theorem inverseEulerPoly_eq_iff_multiset_eq {K : Type*} [CommRing K] [IsDomain K] {n : ℕ}
    (β₁ β₂ : Fin n → K) :
    inverseEulerPoly β₁ = inverseEulerPoly β₂ ↔
      Multiset.map β₁ Finset.univ.val = Multiset.map β₂ Finset.univ.val := by
  constructor
  · intro hpoly
    have hrev : (Matrix.diagonal β₁).charpolyRev = (Matrix.diagonal β₂).charpolyRev := by
      rwa [charpolyRev_diagonal_eq_inverseEulerPoly, charpolyRev_diagonal_eq_inverseEulerPoly]
    have hchar : (Matrix.diagonal β₁).charpoly = (Matrix.diagonal β₂).charpoly := by
      rw [← reflect_charpolyRev_eq_charpoly (Matrix.diagonal β₁),
        ← reflect_charpolyRev_eq_charpoly (Matrix.diagonal β₂), hrev]
    have hroots_diag : ∀ β : Fin n → K,
        (Matrix.diagonal β).charpoly.roots = Multiset.map β Finset.univ.val := by
      intro β
      rw [Matrix.charpoly_diagonal]
      have hm : (∏ i : Fin n, (X - C (β i))) =
          (Multiset.map (fun a => X - C a) (Multiset.map β Finset.univ.val)).prod := by
        rw [Multiset.map_map]
        rfl
      rw [hm, Polynomial.roots_multiset_prod_X_sub_C]
    rw [← hroots_diag β₁, ← hroots_diag β₂, hchar]
  · intro hms
    have hm : ∀ β : Fin n → K, inverseEulerPoly β =
        (Multiset.map (fun b => 1 - C b * X) (Multiset.map β Finset.univ.val)).prod := by
      intro β
      rw [Multiset.map_map]
      rfl
    rw [hm β₁, hm β₂, hms]

/-! ### 2. Power-Sum Newton Traces and Finite-Trace Satake Multiset Rigidity -/

/-- The $k$-th Newton power sum $p_k(\beta) = \sum_{j = 0}^{n - 1} \beta_j^k$ of a Satake/Frobenius
parameter vector $\beta : \mathrm{Fin}\,n \to K$. -/
def satakePowerSum {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) (k : ℕ) : K :=
  ∑ j : Fin n, β j ^ k

@[scoped simp]
theorem satakePowerSum_zero {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) :
    satakePowerSum β 0 = (n : K) := by
  simp [satakePowerSum]

@[scoped simp]
theorem satakePowerSum_one {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) :
    satakePowerSum β 1 = ∑ j : Fin n, β j := by
  simp [satakePowerSum]

/-- If $P A P^{-1} = \mathrm{diag}(\beta)$ in $\mathrm{GL}_n(K)$, then for every $k \in \mathbb{N}$
the matrix trace $\mathrm{Tr}(A^k)$ equals `satakePowerSum β k`. -/
theorem trace_pow_eq_satakePowerSum_of_conj_diagonal {K : Type*} [CommRing K] {n : ℕ}
    {P : Matrix.GeneralLinearGroup (Fin n) K} {A : Matrix (Fin n) (Fin n) K} {β : Fin n → K}
    (hdiag : P.val * A * (P⁻¹).val = Matrix.diagonal β) (k : ℕ) :
    Matrix.trace (A ^ k) = satakePowerSum β k := by
  have hpow : P.val * A ^ k * (P⁻¹).val = (Matrix.diagonal β) ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
        calc
          P.val * A ^ (m + 1) * (P⁻¹).val
            = (P.val * A ^ m * (P⁻¹).val) * (P.val * A * (P⁻¹).val) := by
                simp only [pow_succ, mul_assoc, Units.inv_mul_cancel_left]
          _ = (Matrix.diagonal β) ^ m * Matrix.diagonal β := by rw [ih, hdiag]
          _ = (Matrix.diagonal β) ^ (m + 1) := (pow_succ _ _).symm
  have htr := congr_arg Matrix.trace hpow
  rw [Matrix.trace_mul_cycle P.val, Units.inv_mul, one_mul, Matrix.diagonal_pow] at htr
  simpa [Matrix.trace, Matrix.diag_apply, satakePowerSum] using htr

private theorem one_sub_C_mul_X_geom_sum {K : Type*} [CommRing K] (b : K) (d : ℕ) :
    (1 - C b * X) * (∑ m ∈ Finset.range (d + 1), C (b ^ m) * X ^ m) =
      1 - C (b ^ (d + 1)) * X ^ (d + 1) := by
  induction d with
  | zero =>
      simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [pow_succ, C_mul]
      ring

/-- **Newton's Recurrence for Inverse Euler Polynomials**: for every $d \in \mathbb{N}$,
$$(d + 1)\, e_{d + 1}'(\beta) + \sum_{m = 0}^{d} p_{m + 1}(\beta)\, e_{d - m}'(\beta) = 0,$$
where $e_r'(\beta) = [X^r]\,\prod_{j = 0}^{n - 1} (1 - \beta_j X)$. -/
theorem newton_inverseEulerPoly_coeff_recurrence {K : Type*} [CommRing K] {n : ℕ}
    (β : Fin n → K) (d : ℕ) :
    (d + 1 : K) * (inverseEulerPoly β).coeff (d + 1) +
      ∑ m ∈ Finset.range (d + 1),
        satakePowerSum β (m + 1) * (inverseEulerPoly β).coeff (d - m) = 0 := by
  classical
  let P : K[X] := inverseEulerPoly β
  let Q : Fin n → K[X] := fun i => ∏ j ∈ Finset.univ.erase i, (1 - C (β j) * X)
  have hderiv : Polynomial.derivative P = -(∑ i : Fin n, Q i * C (β i)) := by
    have hp : Polynomial.derivative (∏ j ∈ (Finset.univ : Finset (Fin n)), (1 - C (β j) * X)) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)),
          (∏ j ∈ Finset.univ.erase i, (1 - C (β j) * X)) *
            Polynomial.derivative (1 - C (β i) * X) :=
      Polynomial.derivative_prod_finset
    have hlin : ∀ i : Fin n, Polynomial.derivative (1 - C (β i) * X) = -C (β i) := by
      intro i
      simp
    change Polynomial.derivative (∏ j ∈ (Finset.univ : Finset (Fin n)), (1 - C (β j) * X)) = _
    rw [hp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlin i, mul_neg]
  have hlhs : -(d + 1 : K) * P.coeff (d + 1) = ∑ i : Fin n, (Q i * C (β i)).coeff d := by
    have hc := congr_arg (fun f : K[X] => f.coeff d) hderiv
    rw [Polynomial.coeff_derivative, Polynomial.coeff_neg, Polynomial.finsetSum_coeff] at hc
    calc
      -(d + 1 : K) * P.coeff (d + 1) = -(P.coeff (d + 1) * ((d : K) + 1)) := by ring
      _ = -(-∑ i : Fin n, (Q i * C (β i)).coeff d) := by rw [hc]
      _ = ∑ i : Fin n, (Q i * C (β i)).coeff d := neg_neg _
  have hterm : ∀ i : Fin n, (Q i * C (β i)).coeff d =
      ∑ m ∈ Finset.range (d + 1), β i ^ (m + 1) * P.coeff (d - m) := by
    intro i
    have hPQ : Q i * (1 - C (β i) * X) = P :=
      Finset.prod_erase_mul Finset.univ (fun j => 1 - C (β j) * X) (Finset.mem_univ i)
    let S : K[X] := ∑ m ∈ Finset.range (d + 1), C (β i ^ m) * X ^ m
    have hpoly : P * (S * C (β i)) =
        Q i * C (β i) - Q i * C (β i) * C (β i ^ (d + 1)) * X ^ (d + 1) := by
      calc
        P * (S * C (β i))
          = Q i * ((1 - C (β i) * X) * S) * C (β i) := by
              rw [← hPQ]
              ring
        _ = Q i * (1 - C (β i ^ (d + 1)) * X ^ (d + 1)) * C (β i) := by
              rw [one_sub_C_mul_X_geom_sum]
        _ = Q i * C (β i) - Q i * C (β i) * C (β i ^ (d + 1)) * X ^ (d + 1) := by ring
    have htop_zero : (Q i * C (β i) * C (β i ^ (d + 1)) * X ^ (d + 1)).coeff d = 0 := by
      rw [Polynomial.coeff_mul_X_pow', ite_eq_right (by omega)]
    have hcoeff_eq : (Q i * C (β i)).coeff d = (P * (S * C (β i))).coeff d := by
      have hc := congr_arg (fun f : K[X] => f.coeff d) hpoly
      rw [Polynomial.coeff_sub, htop_zero, sub_zero] at hc
      exact hc.symm
    rw [hcoeff_eq]
    have hS : P * (S * C (β i)) =
        ∑ m ∈ Finset.range (d + 1), (P * C (β i ^ (m + 1))) * X ^ m := by
      dsimp only [S]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ, C_mul]
      ring
    rw [hS, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmd : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Polynomial.coeff_mul_X_pow', ite_eq_left hmd, Polynomial.coeff_mul_C, mul_comm]
  have hsum_eq : ∑ i : Fin n, (Q i * C (β i)).coeff d =
      ∑ m ∈ Finset.range (d + 1), satakePowerSum β (m + 1) * P.coeff (d - m) := by
    calc
      ∑ i : Fin n, (Q i * C (β i)).coeff d
        = ∑ i : Fin n, ∑ m ∈ Finset.range (d + 1), β i ^ (m + 1) * P.coeff (d - m) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = ∑ m ∈ Finset.range (d + 1), ∑ i : Fin n, β i ^ (m + 1) * P.coeff (d - m) :=
            Finset.sum_comm
      _ = ∑ m ∈ Finset.range (d + 1), satakePowerSum β (m + 1) * P.coeff (d - m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.sum_mul, satakePowerSum]
  change (d + 1 : K) * P.coeff (d + 1) +
      ∑ m ∈ Finset.range (d + 1), satakePowerSum β (m + 1) * P.coeff (d - m) = 0
  rw [← hsum_eq, ← hlhs]
  ring

private theorem natDegree_inverseEulerPoly_le {K : Type*} [CommRing K] {n : ℕ} (β : Fin n → K) :
    (inverseEulerPoly β).natDegree ≤ n := by
  rw [inverseEulerPoly]
  calc
    (∏ j ∈ (Finset.univ : Finset (Fin n)), (1 - C (β j) * X)).natDegree
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)), (1 - C (β j) * X).natDegree :=
        Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n)), 1 := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc
          (1 - C (β j) * X).natDegree
            ≤ max (1 : K[X]).natDegree (C (β j) * X).natDegree := Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by
              simp only [Polynomial.natDegree_one, Nat.zero_le, max_eq_right]
              calc
                (C (β j) * X).natDegree
                  ≤ (C (β j)).natDegree + (X : K[X]).natDegree := Polynomial.natDegree_mul_le
                _ ≤ 0 + 1 := add_le_add (le_of_eq (Polynomial.natDegree_C _))
                    Polynomial.natDegree_X_le
                _ = 1 := zero_add 1
    _ = n := by simp

/-- **Finite-Trace Rigidity of Inverse Euler Polynomials**: over a field $K$ of characteristic $0$,
agreement of the first $n$ power sums $p_k(\beta_1) = p_k(\beta_2)$ ($1 \le k \le n$) uniquely
determines `inverseEulerPoly`. -/
theorem inverseEulerPoly_eq_of_satakePowerSum_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {β₁ β₂ : Fin n → K}
    (htr : ∀ k : ℕ, 1 ≤ k → k ≤ n → satakePowerSum β₁ k = satakePowerSum β₂ k) :
    inverseEulerPoly β₁ = inverseEulerPoly β₂ := by
  have hcoeff_le : ∀ k : ℕ, k ≤ n →
      (inverseEulerPoly β₁).coeff k = (inverseEulerPoly β₂).coeff k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
        intro hk
        cases k with
        | zero => simp
        | succ d =>
            have h1 := newton_inverseEulerPoly_coeff_recurrence β₁ d
            have h2 := newton_inverseEulerPoly_coeff_recurrence β₂ d
            have hsum : ∑ m ∈ Finset.range (d + 1),
                  satakePowerSum β₁ (m + 1) * (inverseEulerPoly β₁).coeff (d - m) =
                ∑ m ∈ Finset.range (d + 1),
                  satakePowerSum β₂ (m + 1) * (inverseEulerPoly β₂).coeff (d - m) := by
              refine Finset.sum_congr rfl fun m hm => ?_
              have hlt : m < d + 1 := Finset.mem_range.mp hm
              rw [htr (m + 1) (by omega) (by omega), ih (d - m) (by omega) (by omega)]
            have hd_ne : ((d : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
            rw [hsum] at h1
            exact mul_left_cancel₀ hd_ne (add_right_cancel (h1.trans h2.symm))
  ext k
  by_cases hk : k ≤ n
  · exact hcoeff_le k hk
  · have hgt : n < k := Nat.lt_of_not_ge hk
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_inverseEulerPoly_le β₁).trans_lt hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_inverseEulerPoly_le β₂).trans_lt hgt)]

/-- **Finite-Trace Satake Multiset Rigidity**: over a characteristic-$0$ field $K$, equality of
power sums $p_k(\beta_1) = p_k(\beta_2)$ for $1 \le k \le n$ forces multiset equality of $\beta_1$
and $\beta_2$, so Brauer-patched global traces uniquely determine Frobenius eigenvalues. -/
theorem multiset_eq_of_satakePowerSum_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {β₁ β₂ : Fin n → K}
    (htr : ∀ k : ℕ, 1 ≤ k → k ≤ n → satakePowerSum β₁ k = satakePowerSum β₂ k) :
    Multiset.map β₁ Finset.univ.val = Multiset.map β₂ Finset.univ.val :=
  (inverseEulerPoly_eq_iff_multiset_eq β₁ β₂).mp (inverseEulerPoly_eq_of_satakePowerSum_eq htr)

/-- **Brauer Patching Uniqueness for Frobenius Reverse Characteristic Polynomials**: over a
characteristic-$0$ field $K$, if $\rho_1, \rho_2 : G \to \mathrm{GL}_n(K)$ have equal Brauer
character-twisted traces on a subgroup-stable locus containing $g^k$ ($1 \le k \le n$) and are
semisimple at $g$, then $(\rho_1 g).\mathrm{charpolyRev} = (\rho_2 g).\mathrm{charpolyRev}$. -/
theorem charpolyRev_eq_of_brauer_twisted_eq {G K : Type*} [Group G] [Field K] [CharZero K]
    {m n : ℕ} {B : BrauerVirtualDecomposition G K m} {S : Set G}
    (hB : IsBrauerUnitDecomposition B S)
    {ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin n) K} {g : G}
    (hgS : ∀ k : ℕ, 1 ≤ k → k ≤ n → g ^ k ∈ S)
    (htwist : ∀ i : Fin m, ∀ x ∈ S,
      Matrix.trace (ρ₁ x).val * B.inducedChar i x =
        Matrix.trace (ρ₂ x).val * B.inducedChar i x)
    {P₁ P₂ : Matrix.GeneralLinearGroup (Fin n) K} {β₁ β₂ : Fin n → K}
    (hd₁ : P₁.val * (ρ₁ g).val * (P₁⁻¹).val = Matrix.diagonal β₁)
    (hd₂ : P₂.val * (ρ₂ g).val * (P₂⁻¹).val = Matrix.diagonal β₂) :
    (ρ₁ g).val.charpolyRev = (ρ₂ g).val.charpolyRev := by
  have htr_all := trace_eq_of_brauer_twisted_eq hB ρ₁ ρ₂ htwist
  rw [charpolyRev_eq_inverseEulerPoly_of_conj_diagonal hd₁,
    charpolyRev_eq_inverseEulerPoly_of_conj_diagonal hd₂]
  apply inverseEulerPoly_eq_of_satakePowerSum_eq
  intro k hk1 hkn
  rw [← trace_pow_eq_satakePowerSum_of_conj_diagonal hd₁ k,
    ← trace_pow_eq_satakePowerSum_of_conj_diagonal hd₂ k]
  have hp1 : (ρ₁ g).val ^ k = (ρ₁ (g ^ k)).val := by simp [map_pow]
  have hp2 : (ρ₂ g).val ^ k = (ρ₂ (g ^ k)).val := by simp [map_pow]
  rw [hp1, hp2]
  exact htr_all (g ^ k) (hgS k hk1 hkn)

/-! ### 3. Half-Integral $q_w^{(n - 1)/2}$ Satake Shift, Local $L$-Factors, and Ramanujan Purity -/

/-- Unramified degree-$n$ Satake spectrum at a finite place $w$, consisting of the residue
cardinality $q_w \in \mathbb{N}$ and unitary-normalized Satake parameters
$\alpha_{w, 0}, \dots, \alpha_{w, n - 1} \in \mathbb{C}$. -/
structure UnramifiedSatakeSpectrum (n : ℕ) where
  /-- Cardinality $q_w$ of the residue field at the unramified finite place $w$. -/
  residueCard : ℕ
  /-- Unitary-normalized Satake parameters $\alpha_{w, j} \in \mathbb{C}$. -/
  unitaryParam : Fin n → ℂ

/-- Extensionality for `UnramifiedSatakeSpectrum`. -/
theorem UnramifiedSatakeSpectrum.ext {n : ℕ} {S₁ S₂ : UnramifiedSatakeSpectrum n}
    (hq : S₁.residueCard = S₂.residueCard) (hα : S₁.unitaryParam = S₂.unitaryParam) : S₁ = S₂ := by
  cases S₁
  cases S₂
  congr

/-- Canonical inhabited instance for `UnramifiedSatakeSpectrum`. -/
noncomputable scoped instance instInhabitedUnramifiedSatakeSpectrum (n : ℕ) :
    Inhabited (UnramifiedSatakeSpectrum n) :=
  ⟨{ residueCard := 2, unitaryParam := fun _ => 1 }⟩

/-- Half-integral scaling factor $q_w^{(n - 1)/2} \in \mathbb{C}$ governing C-algebraic
Frobenius–Satake normalization. -/
noncomputable def UnramifiedSatakeSpectrum.halfShiftScale {n : ℕ}
    (S : UnramifiedSatakeSpectrum n) : ℂ :=
  (S.residueCard : ℂ) ^ (((n : ℂ) - 1) / 2)

/-- Positively $q_w^{(n - 1)/2}$-shifted Frobenius–Satake parameters
$\beta_{w, j} = q_w^{(n - 1)/2} \alpha_{w, j}$. -/
noncomputable def UnramifiedSatakeSpectrum.shiftedFrobeniusParam {n : ℕ}
    (S : UnramifiedSatakeSpectrum n) (j : Fin n) : ℂ :=
  S.halfShiftScale * S.unitaryParam j

/-- Negatively $q_w^{-(n - 1)/2}$-shifted Satake parameters $q_w^{-(n - 1)/2} \alpha_{w, j}$. -/
noncomputable def UnramifiedSatakeSpectrum.negShiftedParam {n : ℕ}
    (S : UnramifiedSatakeSpectrum n) (j : Fin n) : ℂ :=
  (S.residueCard : ℂ) ^ (-(((n : ℂ) - 1) / 2)) * S.unitaryParam j

/-- Analytic/unitary inverse local Euler factor
$L_{\mathrm{unit}}(s, \iota \Pi_w)^{-1} = \prod_{j = 0}^{n - 1} (1 - \alpha_{w, j} q_w^{-s})$. -/
noncomputable def UnramifiedSatakeSpectrum.unitaryInverseLFactor {n : ℕ}
    (S : UnramifiedSatakeSpectrum n) (s : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - S.unitaryParam j * (S.residueCard : ℂ) ^ (-s))

/-- $\varepsilon_\ell^{1 - n}$-twisted C-algebraic inverse local Euler factor
$L_{\mathrm{twist}}(s, \iota \Pi_w)^{-1} =
  \prod_{j = 0}^{n - 1} (1 - q_w^{n - 1} \alpha_{w, j} q_w^{-s})$. -/
noncomputable def UnramifiedSatakeSpectrum.tateTwistedInverseLFactor {n : ℕ}
    (S : UnramifiedSatakeSpectrum n) (s : ℂ) : ℂ :=
  ∏ j : Fin n, (1 - (S.residueCard : ℂ) ^ (n - 1) * S.unitaryParam j * (S.residueCard : ℂ) ^ (-s))

/-- Ramanujan temperedness predicate on `UnramifiedSatakeSpectrum n`: $q_w \ge 2$ and every
unitary Satake parameter lies on the unit circle $|\alpha_{w, j}| = 1$. -/
def IsTemperedSatakeSpectrum {n : ℕ} (S : UnramifiedSatakeSpectrum n) : Prop :=
  2 ≤ S.residueCard ∧ ∀ j : Fin n, ‖S.unitaryParam j‖ = 1

/-- Analytic shift identity $L_{\mathrm{unit}}(s - \frac{n - 1}{2})^{-1} =
\prod_j (1 - \beta_{w, j} q_w^{-s})$ and $L_{\mathrm{unit}}(s + \frac{n - 1}{2})^{-1} =
\prod_j (1 - q_w^{-(n - 1)/2} \alpha_{w, j} q_w^{-s})$. -/
theorem unitaryInverseLFactor_half_shifts {n : ℕ} (S : UnramifiedSatakeSpectrum n)
    (hq : 0 < S.residueCard) (s : ℂ) :
    S.unitaryInverseLFactor (s - ((n : ℂ) - 1) / 2) =
        Polynomial.eval ((S.residueCard : ℂ) ^ (-s))
          (inverseEulerPoly S.shiftedFrobeniusParam) ∧
      S.unitaryInverseLFactor (s + ((n : ℂ) - 1) / 2) =
        Polynomial.eval ((S.residueCard : ℂ) ^ (-s))
          (inverseEulerPoly S.negShiftedParam) := by
  have hq_ne : (S.residueCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  constructor
  · rw [UnramifiedSatakeSpectrum.unitaryInverseLFactor, eval_inverseEulerPoly]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hexp : -(s - ((n : ℂ) - 1) / 2) = (((n : ℂ) - 1) / 2) + (-s) := by ring
    rw [hexp, Complex.cpow_add _ _ hq_ne, UnramifiedSatakeSpectrum.shiftedFrobeniusParam,
      UnramifiedSatakeSpectrum.halfShiftScale]
    ring
  · rw [UnramifiedSatakeSpectrum.unitaryInverseLFactor, eval_inverseEulerPoly]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hexp : -(s + ((n : ℂ) - 1) / 2) = -(((n : ℂ) - 1) / 2) + (-s) := by ring
    rw [hexp, Complex.cpow_add _ _ hq_ne, UnramifiedSatakeSpectrum.negShiftedParam]
    ring

/-- C-algebraic shift identity $L_{\mathrm{twist}}(s + \frac{n - 1}{2}, \iota \Pi_w)^{-1} =
\prod_{j = 0}^{n - 1} (1 - \beta_{w, j} q_w^{-s})$. -/
theorem tateTwistedInverseLFactor_add_half_shift {n : ℕ} (S : UnramifiedSatakeSpectrum n)
    (hq : 0 < S.residueCard) (hn : 1 ≤ n) (s : ℂ) :
    S.tateTwistedInverseLFactor (s + ((n : ℂ) - 1) / 2) =
      Polynomial.eval ((S.residueCard : ℂ) ^ (-s))
        (inverseEulerPoly S.shiftedFrobeniusParam) := by
  have hq_ne : (S.residueCard : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  rw [UnramifiedSatakeSpectrum.tateTwistedInverseLFactor, eval_inverseEulerPoly]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hpow : (S.residueCard : ℂ) ^ (n - 1) =
      S.halfShiftScale * (S.residueCard : ℂ) ^ (((n : ℂ) - 1) / 2) := by
    rw [← Complex.cpow_natCast, Nat.cast_sub hn, Nat.cast_one,
      UnramifiedSatakeSpectrum.halfShiftScale, ← Complex.cpow_add _ _ hq_ne, add_halves]
  have hexp : -(s + ((n : ℂ) - 1) / 2) = -(((n : ℂ) - 1) / 2) + (-s) := by ring
  have hcancel : (S.residueCard : ℂ) ^ (((n : ℂ) - 1) / 2) *
      (S.residueCard : ℂ) ^ (-(((n : ℂ) - 1) / 2)) = 1 := by
    rw [← Complex.cpow_add _ _ hq_ne, add_neg_cancel, Complex.cpow_zero]
  rw [hpow, hexp, Complex.cpow_add _ _ hq_ne]
  calc
    1 - S.halfShiftScale * (S.residueCard : ℂ) ^ (((n : ℂ) - 1) / 2) * S.unitaryParam j *
        ((S.residueCard : ℂ) ^ (-(((n : ℂ) - 1) / 2)) * (S.residueCard : ℂ) ^ (-s))
      = 1 - S.halfShiftScale * S.unitaryParam j *
          ((S.residueCard : ℂ) ^ (((n : ℂ) - 1) / 2) *
            (S.residueCard : ℂ) ^ (-(((n : ℂ) - 1) / 2))) *
          (S.residueCard : ℂ) ^ (-s) := by ring
    _ = 1 - S.shiftedFrobeniusParam j * (S.residueCard : ℂ) ^ (-s) := by
          rw [hcancel, mul_one, UnramifiedSatakeSpectrum.shiftedFrobeniusParam]

/-- **Ramanujan Unit-Circle / Weil Purity Equivalence**: for $q_w > 0$,
$|\alpha_{w, j}| = 1 \iff |\beta_{w, j}| = q_w^{(n - 1)/2}$. -/
theorem norm_unitaryParam_eq_one_iff_norm_shiftedFrobeniusParam {n : ℕ}
    (S : UnramifiedSatakeSpectrum n) (hq : 0 < S.residueCard) (j : Fin n) :
    ‖S.unitaryParam j‖ = 1 ↔
      ‖S.shiftedFrobeniusParam j‖ = (S.residueCard : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  have hscale_norm : ‖S.halfShiftScale‖ = (S.residueCard : ℝ) ^ (((n : ℝ) - 1) / 2) := by
    rw [UnramifiedSatakeSpectrum.halfShiftScale, Complex.norm_natCast_cpow_of_pos hq]
    congr 1
    simp
  have hscale_pos : 0 < (S.residueCard : ℝ) ^ (((n : ℝ) - 1) / 2) :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _
  rw [UnramifiedSatakeSpectrum.shiftedFrobeniusParam, norm_mul, hscale_norm]
  constructor
  · intro h1
    rw [h1, mul_one]
  · intro hm
    exact mul_left_cancel₀ hscale_pos.ne' (hm.trans (mul_one _).symm)

/-- Under $|\alpha_{w, j}| = 1$, each shifted Frobenius eigenvalue satisfies
$\beta_{w, j} \overline{\beta_{w, j}} = q_w^{n - 1}$ and
$\beta_{w, j} = q_w^{n - 1} \overline{\beta_{w, j}}^{-1}$. -/
theorem shiftedFrobeniusParam_mul_conj_eq_pow {n : ℕ} (S : UnramifiedSatakeSpectrum n)
    (hq : 0 < S.residueCard) (hn : 1 ≤ n) {j : Fin n} (hα : ‖S.unitaryParam j‖ = 1) :
    S.shiftedFrobeniusParam j * conj (S.shiftedFrobeniusParam j) =
        (S.residueCard : ℂ) ^ (n - 1) ∧
      S.shiftedFrobeniusParam j =
        (S.residueCard : ℂ) ^ (n - 1) * (conj (S.shiftedFrobeniusParam j))⁻¹ := by
  have hnorm := (norm_unitaryParam_eq_one_iff_norm_shiftedFrobeniusParam S hq j).mp hα
  have hsq_real : ((S.residueCard : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ (2 : ℕ) =
      (S.residueCard : ℝ) ^ (n - 1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg S.residueCard)]
    have hexp : (((n : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      push_cast
      ring
    rw [hexp, Real.rpow_natCast]
  have hprod : S.shiftedFrobeniusParam j * conj (S.shiftedFrobeniusParam j) =
      (S.residueCard : ℂ) ^ (n - 1) := by
    rw [Complex.mul_conj', hnorm]
    exact_mod_cast hsq_real
  refine ⟨hprod, ?_⟩
  have hpow_ne : (S.residueCard : ℂ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq))
  have hconj_ne : conj (S.shiftedFrobeniusParam j) ≠ 0 := by
    intro hc0
    rw [hc0, mul_zero] at hprod
    exact hpow_ne hprod.symm
  calc
    S.shiftedFrobeniusParam j
      = (S.shiftedFrobeniusParam j * conj (S.shiftedFrobeniusParam j)) *
          (conj (S.shiftedFrobeniusParam j))⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hconj_ne, mul_one]
    _ = (S.residueCard : ℂ) ^ (n - 1) * (conj (S.shiftedFrobeniusParam j))⁻¹ := by
          rw [hprod]

/-- **Jacquet–Shalika / Ramanujan Right-Half-Plane Non-Vanishing**: under
`IsTemperedSatakeSpectrum S`, $L_{\mathrm{unit}}(s, \iota \Pi_w)^{-1} \ne 0$ for all
$\mathrm{Re}(s) > 0$. -/
theorem unitaryInverseLFactor_ne_zero_of_re_pos {n : ℕ} {S : UnramifiedSatakeSpectrum n}
    (htemp : IsTemperedSatakeSpectrum S) {s : ℂ} (hs : 0 < s.re) :
    S.unitaryInverseLFactor s ≠ 0 := by
  rw [UnramifiedSatakeSpectrum.unitaryInverseLFactor, Finset.prod_ne_zero_iff]
  intro j _ hzero
  have hterm : S.unitaryParam j * (S.residueCard : ℂ) ^ (-s) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnorm_eq : ‖S.unitaryParam j * (S.residueCard : ℂ) ^ (-s)‖ = 1 := by
    rw [hterm, norm_one]
  have hq_pos : 0 < S.residueCard := lt_of_lt_of_le (by decide : 0 < 2) htemp.1
  rw [norm_mul, htemp.2 j, one_mul, Complex.norm_natCast_cpow_of_pos hq_pos,
    Complex.neg_re] at hnorm_eq
  have hq_gt_one : (1 : ℝ) < (S.residueCard : ℝ) := by
    have h2 : (2 : ℝ) ≤ (S.residueCard : ℝ) := mod_cast htemp.1
    linarith
  have hlt : (S.residueCard : ℝ) ^ (-s.re) < 1 := by
    simpa [Real.rpow_zero] using
      Real.strictMono_rpow_of_base_gt_one hq_gt_one (neg_lt_zero.mpr hs)
  linarith

private theorem norm_eq_one_of_mul_conj_eq_one {z : ℂ} (h : z * conj z = 1) : ‖z‖ = 1 := by
  have hc : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 := by
    simpa [Complex.ofReal_pow] using (Complex.mul_conj' z).symm.trans h
  have hr : ‖z‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hc)
  rcases sq_eq_one_iff.mp hr with h1 | hneg
  · exact h1
  · linarith [norm_nonneg z]

/-- Ground rank-$2$ tempered Satake spectrum at $q_w = 9$ with Gaussian unit-circle parameters
$\bigl(\frac{3 + 4i}{5},\, \frac{3 - 4i}{5}\bigr)$. -/
noncomputable def gaussianSatakeRankTwo : UnramifiedSatakeSpectrum 2 where
  residueCard := 9
  unitaryParam := ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5]

/-- Ground rank-$3$ tempered Satake spectrum at $q_w = 5$ with Pythagorean unit-circle parameters
$\bigl(\frac{5 + 12i}{13},\, 1,\, \frac{5 - 12i}{13}\bigr)$. -/
noncomputable def pythagoreanSatakeRankThree : UnramifiedSatakeSpectrum 3 where
  residueCard := 5
  unitaryParam := ![(5 + 12 * Complex.I) / 13, 1, (5 - 12 * Complex.I) / 13]

/-- Ground rank-$2$ verification of `IsTemperedSatakeSpectrum` on `gaussianSatakeRankTwo`. -/
theorem isTemperedSatakeSpectrum_gaussianRankTwo :
    IsTemperedSatakeSpectrum gaussianSatakeRankTwo := by
  refine ⟨by decide, fun j => ?_⟩
  apply norm_eq_one_of_mul_conj_eq_one
  fin_cases j
  all_goals
    dsimp [gaussianSatakeRankTwo]
    simp only [map_div₀, map_add, map_sub, map_mul, Complex.conj_I, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    norm_num

/-- Ground rank-$2$ half-shift scale $9^{1/2} = 3$ on `gaussianSatakeRankTwo`. -/
@[scoped simp]
theorem halfShiftScale_gaussianRankTwo :
    gaussianSatakeRankTwo.halfShiftScale = 3 := by
  dsimp [UnramifiedSatakeSpectrum.halfShiftScale, gaussianSatakeRankTwo]
  have h9 : (9 : ℂ) = (3 : ℂ) ^ (2 : ℕ) := by norm_num
  have hexp : ((2 : ℂ) - 1) / 2 = (2⁻¹ : ℂ) := by norm_num
  rw [h9, hexp]
  exact Complex.sq_cpow_two_inv (by norm_num)

/-- Ground rank-$3$ verification of `IsTemperedSatakeSpectrum` on `pythagoreanSatakeRankThree`. -/
theorem isTemperedSatakeSpectrum_pythagoreanRankThree :
    IsTemperedSatakeSpectrum pythagoreanSatakeRankThree := by
  refine ⟨by decide, fun j => ?_⟩
  apply norm_eq_one_of_mul_conj_eq_one
  fin_cases j
  · dsimp [pythagoreanSatakeRankThree]
    simp only [map_div₀, map_add, map_mul, Complex.conj_I, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  · dsimp [pythagoreanSatakeRankThree]
    norm_num
  · dsimp [pythagoreanSatakeRankThree]
    simp only [map_div₀, map_sub, map_mul, Complex.conj_I, map_ofNat]
    ring_nf
    rw [Complex.I_sq]
    norm_num

/-- Ground rank-$3$ half-shift scale $5^{(3 - 1)/2} = 5$ on `pythagoreanSatakeRankThree`. -/
@[scoped simp]
theorem halfShiftScale_pythagoreanRankThree :
    pythagoreanSatakeRankThree.halfShiftScale = 5 := by
  dsimp [UnramifiedSatakeSpectrum.halfShiftScale, pythagoreanSatakeRankThree]
  have hexp : ((3 : ℂ) - 1) / 2 = 1 := by norm_num
  rw [hexp, Complex.cpow_one]

/-! ### 4. Chenevier–Harris Frobenius–Satake Matching and Rankin–Selberg Compatibility -/

/-- Pure local-global matching configuration pairing an $n$-dimensional polarized representation
with unramified Frobenius elements and Satake spectra at conjugate places $w$ and $w^c$. -/
structure FrobeniusSatakeMatching (G : Type*) [Group G] (n : ℕ) where
  /-- Global $n$-dimensional polarized representation over $\mathbb{C}$. -/
  polarizedRep : PolarizedGaloisRepresentation G ℂ n
  /-- Geometric Frobenius element $\mathrm{Frob}_w \in G$ at $w$. -/
  frobeniusElem : G
  /-- Conjugate geometric Frobenius element $\mathrm{Frob}_{w^c} \in G$ at $w^c$. -/
  conjFrobeniusElem : G
  /-- Unramified Satake spectrum at $w$. -/
  satakeAtPlace : UnramifiedSatakeSpectrum n
  /-- Unramified Satake spectrum at the conjugate place $w^c$. -/
  satakeAtConjPlace : UnramifiedSatakeSpectrum n

/-- Extensionality for `FrobeniusSatakeMatching`. -/
theorem FrobeniusSatakeMatching.ext {G : Type*} [Group G] {n : ℕ}
    {M₁ M₂ : FrobeniusSatakeMatching G n}
    (hr : M₁.polarizedRep = M₂.polarizedRep) (hf : M₁.frobeniusElem = M₂.frobeniusElem)
    (hcf : M₁.conjFrobeniusElem = M₂.conjFrobeniusElem)
    (hs : M₁.satakeAtPlace = M₂.satakeAtPlace)
    (hcs : M₁.satakeAtConjPlace = M₂.satakeAtConjPlace) : M₁ = M₂ := by
  cases M₁
  cases M₂
  congr

/-- Canonical inhabited instance for `FrobeniusSatakeMatching`. -/
noncomputable scoped instance instInhabitedFrobeniusSatakeMatching (G : Type*) [Group G] (n : ℕ) :
    Inhabited (FrobeniusSatakeMatching G n) :=
  ⟨{ polarizedRep := default, frobeniusElem := 1, conjFrobeniusElem := 1,
     satakeAtPlace := default, satakeAtConjPlace := default }⟩

/-- Unramified Frobenius–Satake compatibility predicate linking conjugate self-duality, cyclotomic
similitude value $q_w^{n - 1}$, and semisimple diagonalizability against shifted Satake
eigenvalues at $w$ and $w^c$. -/
def IsCompatibleFrobeniusSatakeMatching {G : Type*} [Group G] {n : ℕ}
    (M : FrobeniusSatakeMatching G n) : Prop :=
  IsConjugateSelfDualRep M.polarizedRep ∧
    M.polarizedRep.conjAut M.frobeniusElem = M.conjFrobeniusElem ∧
    ((M.polarizedRep.similitudeChar M.frobeniusElem : ℂˣ) : ℂ) =
      (M.satakeAtPlace.residueCard : ℂ) ^ (n - 1) ∧
    M.satakeAtConjPlace.residueCard = M.satakeAtPlace.residueCard ∧
    (∃ P : Matrix.GeneralLinearGroup (Fin n) ℂ,
      P.val * (M.polarizedRep.rep M.frobeniusElem).val * (P⁻¹).val =
        Matrix.diagonal M.satakeAtPlace.shiftedFrobeniusParam) ∧
    (∃ Q : Matrix.GeneralLinearGroup (Fin n) ℂ,
      Q.val * (M.polarizedRep.rep M.conjFrobeniusElem).val * (Q⁻¹).val =
        Matrix.diagonal M.satakeAtConjPlace.shiftedFrobeniusParam)

/-- **Chenevier–Harris Unramified Frobenius–Satake Characteristic Polynomial Identity**
(Chenevier–Harris 2013, Theorem 1.2): at every unramified finite place $w \nmid \ell$, the reverse
characteristic polynomial of geometric Frobenius matches `inverseEulerPoly`, its $q_w^{-s}$
specialization equals the $(n - 1)/2$-shifted inverse local Euler factor, and Frobenius power
traces equal the Satake power sums. -/
theorem chenevier_harris_frobenius_satake_identity {G : Type*} [Group G] {n : ℕ}
    {M : FrobeniusSatakeMatching G n} (hM : IsCompatibleFrobeniusSatakeMatching M)
    (hq : 0 < M.satakeAtPlace.residueCard) (hn : 1 ≤ n) :
    (M.polarizedRep.rep M.frobeniusElem).val.charpolyRev =
        inverseEulerPoly M.satakeAtPlace.shiftedFrobeniusParam ∧
      (∀ s : ℂ,
        Matrix.det (1 - ((M.satakeAtPlace.residueCard : ℂ) ^ (-s)) •
            (M.polarizedRep.rep M.frobeniusElem).val) =
          M.satakeAtPlace.tateTwistedInverseLFactor (s + ((n : ℂ) - 1) / 2)) ∧
      (∀ s : ℂ,
        Matrix.det (1 - ((M.satakeAtPlace.residueCard : ℂ) ^ (-s)) •
            (M.polarizedRep.rep M.frobeniusElem).val) =
          M.satakeAtPlace.unitaryInverseLFactor (s - ((n : ℂ) - 1) / 2)) ∧
      (∀ k : ℕ,
        Matrix.trace (M.polarizedRep.rep (M.frobeniusElem ^ k)).val =
          satakePowerSum M.satakeAtPlace.shiftedFrobeniusParam k) := by
  obtain ⟨P, hP⟩ := hM.2.2.2.2.1
  have hchar := charpolyRev_eq_inverseEulerPoly_of_conj_diagonal hP
  refine ⟨hchar, ?_, ?_, ?_⟩
  · intro s
    rw [← eval_charpolyRev_eq_det_one_sub_smul, hchar,
      tateTwistedInverseLFactor_add_half_shift M.satakeAtPlace hq hn s]
  · intro s
    rw [← eval_charpolyRev_eq_det_one_sub_smul, hchar,
      (unitaryInverseLFactor_half_shifts M.satakeAtPlace hq s).1]
  · intro k
    rw [map_pow, Units.val_pow_eq_pow_val]
    exact trace_pow_eq_satakePowerSum_of_conj_diagonal hP k

/-- **Conjugate-Reciprocal Satake Eigenvalue Multiset Pairing**: under
`IsCompatibleFrobeniusSatakeMatching M`, the shifted Satake multiset at $w^c$ equals
$\{q_w^{n - 1} \beta_{w, j}^{-1}\}$, and under `IsTemperedSatakeSpectrum` equals
$\{\overline{\beta_{w, j}}\}$. -/
theorem conjugate_reciprocal_satake_multiset_eq {G : Type*} [Group G] {n : ℕ}
    {M : FrobeniusSatakeMatching G n} (hM : IsCompatibleFrobeniusSatakeMatching M) :
    Multiset.map M.satakeAtConjPlace.shiftedFrobeniusParam Finset.univ.val =
      Multiset.map
        (fun j => (M.satakeAtPlace.residueCard : ℂ) ^ (n - 1) *
          (M.satakeAtPlace.shiftedFrobeniusParam j)⁻¹)
        Finset.univ.val := by
  rcases hM with ⟨hsd, hcf, hsim, _, ⟨P, hP⟩, ⟨Q, hQ⟩⟩
  let A := M.polarizedRep.rep M.frobeniusElem
  let β := M.satakeAtPlace.shiftedFrobeniusParam
  have hβnz : ∀ j : Fin n, β j ≠ 0 := by
    intro j hj0
    have hdet_diag : Matrix.det (Matrix.diagonal β) = 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_eq_zero (Finset.mem_univ j) hj0
    have hdet_unit : IsUnit (Matrix.det (Matrix.diagonal β)) := by
      rw [← hP]
      exact (Matrix.isUnit_iff_isUnit_det _).mp (P * A * P⁻¹).isUnit
    exact hdet_unit.ne_zero hdet_diag
  have hdiag_mul_inv : Matrix.diagonal (fun j => (β j)⁻¹) * Matrix.diagonal β = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [inv_mul_cancel₀ (hβnz i)]
    · simp [hij]
  have hP_inv : P.val * (A⁻¹).val * (P⁻¹).val = Matrix.diagonal (fun j => (β j)⁻¹) := by
    have hprod_one : (Matrix.diagonal β) * (P.val * (A⁻¹).val * (P⁻¹).val) = 1 := by
      calc
        Matrix.diagonal β * (P.val * (A⁻¹).val * (P⁻¹).val)
          = (P.val * A.val * (P⁻¹).val) * (P.val * (A⁻¹).val * (P⁻¹).val) := by rw [← hP]
        _ = P.val * (A.val * (A⁻¹).val) * (P⁻¹).val := by
              simp only [mul_assoc, Units.inv_mul_cancel_left]
        _ = 1 := by rw [Units.mul_inv, mul_one, Units.mul_inv]
    calc
      P.val * (A⁻¹).val * (P⁻¹).val
        = (Matrix.diagonal (fun j => (β j)⁻¹) * Matrix.diagonal β) *
            (P.val * (A⁻¹).val * (P⁻¹).val) := by rw [hdiag_mul_inv, one_mul]
      _ = Matrix.diagonal (fun j => (β j)⁻¹) := by rw [mul_assoc, hprod_one, mul_one]
  have hsym := charpolyRev_conjAut_eq_charpolyRev_twistedInv hsd M.frobeniusElem
  rw [hcf, charpolyRev_eq_inverseEulerPoly_of_conj_diagonal hQ,
    charpolyRev_eq_inverseEulerPoly_of_conj_diagonal hP_inv, hsim] at hsym
  have hcomp : (inverseEulerPoly (fun j => (β j)⁻¹)).comp
        (C ((M.satakeAtPlace.residueCard : ℂ) ^ (n - 1)) * X) =
      inverseEulerPoly
        (fun j => (M.satakeAtPlace.residueCard : ℂ) ^ (n - 1) * (β j)⁻¹) := by
    simp only [inverseEulerPoly, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, C_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  rw [hcomp] at hsym
  exact (inverseEulerPoly_eq_iff_multiset_eq _ _).mp hsym

/-- Under `IsTemperedSatakeSpectrum M.satakeAtPlace`, the shifted Satake multiset at $w^c$ equals
the complex-conjugate multiset $\{\overline{\beta_{w, j}}\}$. -/
theorem conjugate_place_multiset_eq_conj_of_tempered {G : Type*} [Group G] {n : ℕ}
    {M : FrobeniusSatakeMatching G n} (hM : IsCompatibleFrobeniusSatakeMatching M)
    (htemp : IsTemperedSatakeSpectrum M.satakeAtPlace) (hn : 1 ≤ n) :
    Multiset.map M.satakeAtConjPlace.shiftedFrobeniusParam Finset.univ.val =
      Multiset.map (fun j => conj (M.satakeAtPlace.shiftedFrobeniusParam j)) Finset.univ.val := by
  rw [conjugate_reciprocal_satake_multiset_eq hM]
  congr 1
  funext j
  have hq : 0 < M.satakeAtPlace.residueCard := lt_of_lt_of_le (by decide : 0 < 2) htemp.1
  have hmul := (shiftedFrobeniusParam_mul_conj_eq_pow M.satakeAtPlace hq hn (htemp.2 j)).1
  have hpow_ne : (M.satakeAtPlace.residueCard : ℂ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq))
  have hβnz : M.satakeAtPlace.shiftedFrobeniusParam j ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul
    exact hpow_ne hmul.symm
  calc
    (M.satakeAtPlace.residueCard : ℂ) ^ (n - 1) * (M.satakeAtPlace.shiftedFrobeniusParam j)⁻¹
      = (M.satakeAtPlace.shiftedFrobeniusParam j *
          conj (M.satakeAtPlace.shiftedFrobeniusParam j)) *
          (M.satakeAtPlace.shiftedFrobeniusParam j)⁻¹ := by rw [← hmul]
    _ = conj (M.satakeAtPlace.shiftedFrobeniusParam j) *
          (M.satakeAtPlace.shiftedFrobeniusParam j *
            (M.satakeAtPlace.shiftedFrobeniusParam j)⁻¹) := by ring
    _ = conj (M.satakeAtPlace.shiftedFrobeniusParam j) := by
          rw [mul_inv_cancel₀ hβnz, mul_one]

/-- Rankin–Selberg tensor parameter vector on $\mathrm{Fin}(m \cdot n)$. -/
def rankinSelbergParam {K : Type*} [CommRing K] {m n : ℕ}
    (β₁ : Fin m → K) (β₂ : Fin n → K) (idx : Fin (m * n)) : K :=
  β₁ (finProdFinEquiv.symm idx).1 * β₂ (finProdFinEquiv.symm idx).2

/-- **Rankin–Selberg Power-Sum Multiplicativity**: $p_k(\beta_1 \otimes \beta_2) =
p_k(\beta_1) \cdot p_k(\beta_2)$ for all $k \in \mathbb{N}$, and unit-circle Ramanujan purity is
preserved under tensor products. -/
theorem rankinSelberg_powerSum_and_purity {m n : ℕ} :
    (∀ (β₁ : Fin m → ℂ) (β₂ : Fin n → ℂ) (k : ℕ),
      satakePowerSum (rankinSelbergParam β₁ β₂) k =
        satakePowerSum β₁ k * satakePowerSum β₂ k) ∧
    (∀ (α₁ : Fin m → ℂ) (α₂ : Fin n → ℂ),
      (∀ i : Fin m, ‖α₁ i‖ = 1) → (∀ j : Fin n, ‖α₂ j‖ = 1) →
        ∀ idx : Fin (m * n), ‖rankinSelbergParam α₁ α₂ idx‖ = 1) := by
  constructor
  · intro β₁ β₂ k
    rw [satakePowerSum, ← Equiv.sum_comp finProdFinEquiv]
    simp only [rankinSelbergParam, Equiv.symm_apply_apply, mul_pow]
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, satakePowerSum, satakePowerSum]
  · intro α₁ α₂ h1 h2 idx
    rw [rankinSelbergParam, norm_mul, h1 _, h2 _, mul_one]

/-- Complex anti-diagonal permutation unit in $\mathrm{GL}_n(\mathbb{C})$. -/
noncomputable def antiDiagPermComplex (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℂ where
  val := Matrix.of (fun i j => if Fin.rev i = j then 1 else 0)
  inv := Matrix.of (fun i j => if Fin.rev i = j then 1 else 0)
  val_inv := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.rev_eq_iff]
  inv_val := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, Fin.rev_eq_iff]

/-- Cyclic diagonal $\mathrm{GL}_n(\mathbb{C})$-representation of `Multiplicative ℤ` generated by
an $n$-tuple of invertible eigenvalues $d : \mathrm{Fin}\,n \to \mathbb{C}^\times$. -/
noncomputable def cyclicDiagonalGLRep {n : ℕ} (d : Fin n → ℂˣ) :
    Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin n) ℂ where
  toFun g :=
    { val := Matrix.diagonal (fun j => ((d j ^ Multiplicative.toAdd g : ℂˣ) : ℂ))
      inv := Matrix.diagonal (fun j => (((d j ^ Multiplicative.toAdd g)⁻¹ : ℂˣ) : ℂ))
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Units.mul_inv]
        · simp [hij]
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Units.inv_mul]
        · simp [hij] }
  map_one' := by
    apply Units.ext
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  map_mul' g h := by
    apply Units.ext
    change Matrix.diagonal (fun j => ((d j ^ (Multiplicative.toAdd g + Multiplicative.toAdd h) :
        ℂˣ) : ℂ)) =
      Matrix.diagonal (fun j => ((d j ^ Multiplicative.toAdd g : ℂˣ) : ℂ)) *
        Matrix.diagonal (fun j => ((d j ^ Multiplicative.toAdd h : ℂˣ) : ℂ))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    rw [zpow_add, Units.val_mul]

/-- Cyclic character `Multiplicative ℤ →* ℂˣ` sending `ofAdd k` to `u ^ k`. -/
noncomputable def cyclicUnitChar (u : ℂˣ) : Multiplicative ℤ →* ℂˣ where
  toFun g := u ^ Multiplicative.toAdd g
  map_one' := zpow_zero u
  map_mul' g h := zpow_add u (Multiplicative.toAdd g) (Multiplicative.toAdd h)

/-- Construct a unit in $\mathbb{C}^\times$ from an explicit two-sided inverse $v \cdot v' = 1$. -/
noncomputable def complexInvertibleUnit (v inv : ℂ) (h : v * inv = 1) : ℂˣ where
  val := v
  inv := inv
  val_inv := h
  inv_val := mul_comm inv v |>.trans h

/-- Shifted Gaussian Frobenius eigenvalue units $\frac{9 \pm 12i}{5} \in \mathbb{C}^\times$
for $q_w = 9, n = 2$. -/
noncomputable def gaussianShiftedEigenUnits : Fin 2 → ℂˣ :=
  ![complexInvertibleUnit (3 * ((3 + 4 * Complex.I) / 5)) ((3 - 4 * Complex.I) / 15) (by
      ring_nf
      rw [Complex.I_sq]
      norm_num),
    complexInvertibleUnit (3 * ((3 - 4 * Complex.I) / 5)) ((3 + 4 * Complex.I) / 15) (by
      ring_nf
      rw [Complex.I_sq]
      norm_num)]

/-- Shifted Pythagorean Frobenius eigenvalue units for $q_w = 5, n = 3$. -/
noncomputable def pythagoreanShiftedEigenUnits : Fin 3 → ℂˣ :=
  ![complexInvertibleUnit (5 * ((5 + 12 * Complex.I) / 13)) ((5 - 12 * Complex.I) / 65) (by
      ring_nf
      rw [Complex.I_sq]
      norm_num),
    complexInvertibleUnit 5 (1 / 5) (by norm_num),
    complexInvertibleUnit (5 * ((5 - 12 * Complex.I) / 13)) ((5 + 12 * Complex.I) / 65) (by
      ring_nf
      rw [Complex.I_sq]
      norm_num)]

/-- Ground rank-$2$ `FrobeniusSatakeMatching` at $q_w = 9$ with Gaussian Satake parameters. -/
noncomputable def inertPrimeRankTwoMatching : FrobeniusSatakeMatching (Multiplicative ℤ) 2 where
  polarizedRep :=
    { rep := cyclicDiagonalGLRep gaussianShiftedEigenUnits
      conjAut := MonoidHom.id _
      similitudeChar := cyclicUnitChar (Units.mk0 9 (by norm_num))
      intertwiner := antiDiagPermComplex 2 }
  frobeniusElem := Multiplicative.ofAdd 1
  conjFrobeniusElem := Multiplicative.ofAdd 1
  satakeAtPlace := gaussianSatakeRankTwo
  satakeAtConjPlace := gaussianSatakeRankTwo

/-- Ground rank-$3$ `FrobeniusSatakeMatching` at $q_w = 5$ with Pythagorean Satake parameters. -/
noncomputable def splitPrimeRankThreeMatching : FrobeniusSatakeMatching (Multiplicative ℤ) 3 where
  polarizedRep :=
    { rep := cyclicDiagonalGLRep pythagoreanShiftedEigenUnits
      conjAut := MonoidHom.id _
      similitudeChar := cyclicUnitChar (Units.mk0 25 (by norm_num))
      intertwiner := antiDiagPermComplex 3 }
  frobeniusElem := Multiplicative.ofAdd 1
  conjFrobeniusElem := Multiplicative.ofAdd 1
  satakeAtPlace := pythagoreanSatakeRankThree
  satakeAtConjPlace := pythagoreanSatakeRankThree

private theorem conj_diagonal_by_antiDiagPerm {n : ℕ} (v : Fin n → ℂ) :
    (antiDiagPermComplex n).val * Matrix.diagonal v * ((antiDiagPermComplex n)⁻¹).val =
      Matrix.diagonal (fun i => v (Fin.rev i)) := by
  have hinv : ((antiDiagPermComplex n)⁻¹).val = (antiDiagPermComplex n).val := rfl
  rw [hinv]
  ext i j
  simp only [antiDiagPermComplex, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Fin.rev j)]
  · simp only [Fin.rev_rev, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (Fin.rev i)]
    · by_cases hij : i = j
      · subst hij
        simp
      · have hrev_ne : Fin.rev i ≠ Fin.rev j := fun h => hij (Fin.rev_inj.mp h)
        simp [hij, hrev_ne]
    · intro k _ hne
      simp [hne.symm]
    · intro habs
      exact (habs (Finset.mem_univ _)).elim
  · intro k _ hne
    have hne' : ¬ (Fin.rev k = j) := fun h => hne (by rw [← h, Fin.rev_rev])
    simp [hne']
  · intro habs
    exact (habs (Finset.mem_univ _)).elim

private theorem conj_self_dual_cyclicDiagonal {n : ℕ} (d : Fin n → ℂˣ) (u : ℂˣ)
    (hpair : ∀ i : Fin n, d (Fin.rev i) = u * (d i)⁻¹) :
    IsConjugateSelfDualRep
      { rep := cyclicDiagonalGLRep d
        conjAut := MonoidHom.id (Multiplicative ℤ)
        similitudeChar := cyclicUnitChar u
        intertwiner := antiDiagPermComplex n } := by
  intro g
  apply Units.ext
  change (antiDiagPermComplex n).val *
      Matrix.diagonal (fun j => ((d j ^ Multiplicative.toAdd g : ℂˣ) : ℂ)) *
      ((antiDiagPermComplex n)⁻¹).val =
    (twistedContragredientGLRep (cyclicUnitChar u) (cyclicDiagonalGLRep d) g).val
  rw [conj_diagonal_by_antiDiagPerm, twistedContragredientGLRep_val]
  have hinv_diag : (((cyclicDiagonalGLRep d g)⁻¹).val).transpose =
      Matrix.diagonal (fun i => (((d i ^ Multiplicative.toAdd g)⁻¹ : ℂˣ) : ℂ)) :=
    Matrix.diagonal_transpose _
  rw [hinv_diag]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
    have hp : d (Fin.rev i) ^ Multiplicative.toAdd g =
        u ^ Multiplicative.toAdd g * (d i ^ Multiplicative.toAdd g)⁻¹ := by
      rw [hpair i, mul_zpow, inv_zpow]
    exact congr_arg Units.val hp
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- Ground rank-$2$ verification that `inertPrimeRankTwoMatching` ($n = 2, q_w = 9$) satisfies
`IsCompatibleFrobeniusSatakeMatching`. -/
theorem isCompatibleFrobeniusSatakeMatching_inertRankTwo :
    IsCompatibleFrobeniusSatakeMatching inertPrimeRankTwoMatching := by
  have hg_scale := halfShiftScale_gaussianRankTwo
  have hg_diag : (1 : Matrix.GeneralLinearGroup (Fin 2) ℂ).val *
      (inertPrimeRankTwoMatching.polarizedRep.rep
        inertPrimeRankTwoMatching.frobeniusElem).val *
      ((1 : Matrix.GeneralLinearGroup (Fin 2) ℂ)⁻¹).val =
      Matrix.diagonal inertPrimeRankTwoMatching.satakeAtPlace.shiftedFrobeniusParam := by
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    dsimp only [inertPrimeRankTwoMatching, cyclicDiagonalGLRep]
    apply congr_arg Matrix.diagonal
    funext i
    rw [UnramifiedSatakeSpectrum.shiftedFrobeniusParam, hg_scale]
    fin_cases i
    all_goals
      dsimp [gaussianShiftedEigenUnits, complexInvertibleUnit, gaussianSatakeRankTwo]
      simp
  refine ⟨?_, rfl, ?_, rfl, ⟨1, hg_diag⟩, ⟨1, hg_diag⟩⟩
  · apply conj_self_dual_cyclicDiagonal
    intro i
    apply Units.ext
    fin_cases i
    all_goals
      dsimp [gaussianShiftedEigenUnits, complexInvertibleUnit]
      ring
  · dsimp [inertPrimeRankTwoMatching, cyclicUnitChar, gaussianSatakeRankTwo]
    norm_num

/-- Ground rank-$3$ verification that `splitPrimeRankThreeMatching` ($n = 3, q_w = 5$) satisfies
`IsCompatibleFrobeniusSatakeMatching`. -/
theorem isCompatibleFrobeniusSatakeMatching_splitRankThree :
    IsCompatibleFrobeniusSatakeMatching splitPrimeRankThreeMatching := by
  have hp_scale := halfShiftScale_pythagoreanRankThree
  have hp_diag : (1 : Matrix.GeneralLinearGroup (Fin 3) ℂ).val *
      (splitPrimeRankThreeMatching.polarizedRep.rep
        splitPrimeRankThreeMatching.frobeniusElem).val *
      ((1 : Matrix.GeneralLinearGroup (Fin 3) ℂ)⁻¹).val =
      Matrix.diagonal splitPrimeRankThreeMatching.satakeAtPlace.shiftedFrobeniusParam := by
    simp only [Units.val_one, inv_one, one_mul, mul_one]
    dsimp only [splitPrimeRankThreeMatching, cyclicDiagonalGLRep]
    apply congr_arg Matrix.diagonal
    funext i
    rw [UnramifiedSatakeSpectrum.shiftedFrobeniusParam, hp_scale]
    fin_cases i
    all_goals
      dsimp [pythagoreanShiftedEigenUnits, complexInvertibleUnit, pythagoreanSatakeRankThree]
      simp
  refine ⟨?_, rfl, ?_, rfl, ⟨1, hp_diag⟩, ⟨1, hp_diag⟩⟩
  · apply conj_self_dual_cyclicDiagonal
    intro i
    apply Units.ext
    fin_cases i
    all_goals
      dsimp [pythagoreanShiftedEigenUnits, complexInvertibleUnit]
      ring
  · dsimp [splitPrimeRankThreeMatching, cyclicUnitChar, pythagoreanSatakeRankThree]
    norm_num

/-! ### 5. Sharpness Counterexamples: Non-Tempered Arthur Parameters and Off-Centered Shifts -/

/-- **Sharpness (Non-Tempered Arthur-Type Satake Spectrum Across All Ranks $n \ge 2$)**:
parameters $(q_w, q_w^{-1}, 1, \dots, 1)$ preserve conjugate-inverse multiset symmetry yet violate
Ramanujan purity and vanish at $s = 1$ inside $\mathrm{Re}(s) > 0$. -/
noncomputable def arthurNonTemperedSpectrum (n q : ℕ) : UnramifiedSatakeSpectrum n where
  residueCard := q
  unitaryParam j := if j.1 = 0 then (q : ℂ) else if j.1 = 1 then (q : ℂ)⁻¹ else 1

/-- Proof of sharpness for `arthurNonTemperedSpectrum` across all ranks $n \ge 2$ and $q \ge 2$:
conjugate-inverse multiset symmetry holds, yet `IsTemperedSatakeSpectrum` fails and
`unitaryInverseLFactor` vanishes at $s = 1$. -/
theorem arthurNonTemperedSpectrum_selfInverse_not_tempered {n q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    Multiset.map (fun j => (conj ((arthurNonTemperedSpectrum n q).unitaryParam j))⁻¹)
        Finset.univ.val =
      Multiset.map (arthurNonTemperedSpectrum n q).unitaryParam Finset.univ.val ∧
    ¬ IsTemperedSatakeSpectrum (arthurNonTemperedSpectrum n q) ∧
    (arthurNonTemperedSpectrum n q).unitaryInverseLFactor 1 = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h => by
    have hv := congr_arg Fin.val h
    norm_num [i0, i1] at hv
  let σ : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  refine ⟨?_, ?_, ?_⟩
  · have hswap_fun : (fun j : Fin n =>
        (conj ((arthurNonTemperedSpectrum n q).unitaryParam j))⁻¹) =
        (fun j : Fin n => (arthurNonTemperedSpectrum n q).unitaryParam (σ j)) := by
      funext j
      by_cases hj0 : j = i0
      · subst hj0
        have hs : σ i0 = i1 := Equiv.swap_apply_left i0 i1
        rw [hs]
        dsimp [arthurNonTemperedSpectrum, i0, i1]
        simp
      · by_cases hj1 : j = i1
        · subst hj1
          have hs : σ i1 = i0 := Equiv.swap_apply_right i0 i1
          rw [hs]
          dsimp [arthurNonTemperedSpectrum, i0, i1]
          simp
        · have hs : σ j = j := Equiv.swap_apply_of_ne_of_ne hj0 hj1
          rw [hs]
          have hv0 : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
          have hv1 : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
          dsimp [arthurNonTemperedSpectrum]
          rw [ite_eq_right hv0, ite_eq_right hv1]
          simp
    rw [hswap_fun]
    have huniv : Multiset.map σ Finset.univ.val = Finset.univ.val := by
      simp
    change Multiset.map ((arthurNonTemperedSpectrum n q).unitaryParam ∘ σ) Finset.univ.val = _
    rw [← Multiset.map_map, huniv]
  · intro htemp
    have hn0 := htemp.2 i0
    dsimp [arthurNonTemperedSpectrum, i0] at hn0
    rw [Complex.norm_natCast] at hn0
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := mod_cast hq
    linarith
  · rw [UnramifiedSatakeSpectrum.unitaryInverseLFactor]
    apply Finset.prod_eq_zero (Finset.mem_univ i0)
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [arthurNonTemperedSpectrum, i0]
    rw [Complex.cpow_neg_one, mul_inv_cancel₀ hq_ne, sub_self]

/-- Off-centered real shift perturbation $q_w^{(n - 1)/2 + \delta} \alpha_{w, j}$ ($\delta \in
\mathbb{R}$) of an unramified Satake parameter. -/
noncomputable def UnramifiedSatakeSpectrum.perturbedShiftParam {n : ℕ}
    (S : UnramifiedSatakeSpectrum n) (δ : ℝ) (j : Fin n) : ℂ :=
  ((S.residueCard : ℂ) ^ ((((n : ℝ) - 1) / 2 + δ : ℝ) : ℂ)) * S.unitaryParam j

/-- **Sharpness (Uniqueness of the $(n - 1)/2$ Normalization Shift)**: for any tempered Satake
spectrum (`IsTemperedSatakeSpectrum S`) of rank $n \ge 1$ and any non-zero real perturbation
$\delta \ne 0$, replacing $(n - 1)/2$ by $(n - 1)/2 + \delta$ breaks both the Weil absolute value
$q_w^{(n - 1)/2}$ and the conjugate-reciprocal identity $\tilde{\beta} \overline{\tilde{\beta}} =
q_w^{n - 1}$. -/
theorem offShift_breaks_purity_and_conjugate_pairing {n : ℕ} (hn : 1 ≤ n)
    {S : UnramifiedSatakeSpectrum n} (htemp : IsTemperedSatakeSpectrum S)
    (j : Fin n) {δ : ℝ} (hδ : δ ≠ 0) :
    ‖S.perturbedShiftParam δ j‖ ≠ (S.residueCard : ℝ) ^ (((n : ℝ) - 1) / 2) ∧
      S.perturbedShiftParam δ j * conj (S.perturbedShiftParam δ j) ≠
        (S.residueCard : ℂ) ^ (n - 1) := by
  have hq_pos : 0 < S.residueCard := lt_of_lt_of_le (by decide : 0 < 2) htemp.1
  have hq_real_pos : (0 : ℝ) < (S.residueCard : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq_ne_one : (S.residueCard : ℝ) ≠ 1 := by
    have h2 : (2 : ℝ) ≤ (S.residueCard : ℝ) := mod_cast htemp.1
    linarith
  have hnorm_pert : ‖S.perturbedShiftParam δ j‖ =
      (S.residueCard : ℝ) ^ (((n : ℝ) - 1) / 2 + δ) := by
    dsimp [UnramifiedSatakeSpectrum.perturbedShiftParam]
    rw [norm_mul, htemp.2 j, mul_one, Complex.norm_natCast_cpow_of_pos hq_pos, Complex.ofReal_re]
  constructor
  · intro heq
    rw [hnorm_pert, Real.rpow_right_inj hq_real_pos hq_ne_one] at heq
    exact hδ (by linarith)
  · intro hprod
    have hsq_complex : ((‖S.perturbedShiftParam δ j‖ ^ (2 : ℕ) : ℝ) : ℂ) =
        (((S.residueCard : ℝ) ^ (n - 1) : ℝ) : ℂ) := by
      simpa [Complex.ofReal_pow] using
        (Complex.mul_conj' (S.perturbedShiftParam δ j)).symm.trans hprod
    have hsq_real : ‖S.perturbedShiftParam δ j‖ ^ (2 : ℕ) = (S.residueCard : ℝ) ^ (n - 1) :=
      Complex.ofReal_injective hsq_complex
    rw [hnorm_pert, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_real_pos.le,
      ← Real.rpow_natCast (S.residueCard : ℝ) (n - 1),
      Real.rpow_right_inj hq_real_pos hq_ne_one, Nat.cast_sub hn, Nat.cast_one] at hsq_real
    exact hδ (by linarith)

end GaloisRepresentations
