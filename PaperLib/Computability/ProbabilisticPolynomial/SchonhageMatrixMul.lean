module

public import PaperLib.Computability.ProbabilisticPolynomial.RandCircuit
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Yates Kronecker Circuits and Approximate Bilinear Tensor Powers over $\mathbb{Z}/2\mathbb{Z}$

This module constructs deterministic straight-line De Morgan circuits evaluating the $s$-fold
tensor power of the $\langle 3, 1, 3 \rangle \oplus \langle 1, 4, 1 \rangle$ direct-sum matrix
multiplication kernel in $O((s + 1)^2 (\lfloor \log_2(4 s + 1) \rfloor + 1)^3 \cdot 10^s)$ gates:

- Nonsingular Vandermonde interpolation (`exists_vandermonde_coeff_extractor`) over any field $K$
  extracting a target degree-$k$ coefficient from $D + 1$ point evaluations.
- Exact $1$-level approximate bilinear identity (`schon_one_level_vec`, `schon_one_level_poly`)
  and $s$-fold Kronecker polynomial identity (`schon_tensor_poly`) implementing the direct sum
  $\langle 3, 1, 3 \rangle \oplus \langle 1, 4, 1 \rangle$ in $10$ multiplications.
- Recursive coordinate-sweep Yates Kronecker circuits (`yatesKroneckerCircuit`) and
  $(4 s + 1)$-point Vandermonde coefficient extraction over $\mathrm{GF}(2^r)$
  (`schonPointCircuit`, `schonTensorCircuit`).

## Main declarations

- `Computability.exists_vandermonde_coeff_extractor`.
- `Computability.schonLeftMat`, `Computability.schonRightMat`, `Computability.schonDecMat`,
  `Computability.schonTargetKernel`, `Computability.schon_one_level_poly`,
  `Computability.schon_tensor_poly`.
- `Computability.yatesKroneckerCircuit`, `Computability.schonPointCircuit`,
  `Computability.schonTensorCircuit`, `Computability.size_schonTensorCircuit_le`,
  `Computability.eval_schonTensorCircuit`.
-/

@[expose] public section

open Polynomial
open scoped BigOperators

namespace Computability

/-! ### Nonsingular Vandermonde Coefficient Extraction -/

/-- Over any field $K$, $D + 1$ distinct evaluation points determine linear weights extracting the
degree-$k$ coefficient of every polynomial of degree at most $D$. -/
lemma exists_vandermonde_coeff_extractor {K : Type*} [Field K] {D : ℕ}
    (pts : Fin (D + 1) → K) (hpts : Function.Injective pts) (k : Fin (D + 1)) :
    ∃ w : Fin (D + 1) → K, ∀ P : K[X], P.natDegree ≤ D →
      ∑ a : Fin (D + 1), w a * P.eval (pts a) = P.coeff k.val := by
  let V : Matrix (Fin (D + 1)) (Fin (D + 1)) K := Matrix.vandermonde pts
  have hdet : IsUnit V.det := by
    rw [isUnit_iff_ne_zero]
    dsimp only [V]
    rw [Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (hpts.ne (ne_of_gt (Finset.mem_Ioi.mp hj)))
  refine ⟨fun a ↦ V⁻¹ k a, fun P hdeg ↦ ?_⟩
  have heval : ∀ a : Fin (D + 1),
      P.eval (pts a) = ∑ j : Fin (D + 1), V a j * P.coeff j.val := by
    intro a
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [V, Matrix.vandermonde_apply]
    ring
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (D + 1),
      (∑ a : Fin (D + 1), V⁻¹ k a * (V a j * P.coeff j.val)) =
        (V⁻¹ * V) k j * P.coeff j.val := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  simp_rw [hinner]
  rw [Matrix.nonsing_inv_mul V hdet]
  simp [Matrix.one_apply]

/-! ### $1$-Level $\langle 3, 1, 3 \rangle \oplus \langle 1, 4, 1 \rangle$ Polynomial Identity -/

/-- Left $10 \times 7$ encoding matrix for the
$\langle 3, 1, 3 \rangle \oplus \langle 1, 4, 1 \rangle$ approximate bilinear identity at $t$. -/
def schonLeftMat {R : Type*} [CommRing R] (t : R) : Matrix (Fin 10) (Fin 7) R :=
  Matrix.of fun k a ↦
    match k.val, a.val with
    | 0, 0 => 1 | 0, 3 => t
    | 1, 0 => 1 | 1, 4 => t
    | 2, 1 => 1 | 2, 5 => t
    | 3, 1 => 1 | 3, 6 => t
    | 4, 0 => 1
    | 5, 1 => 1
    | 6, 2 => 1 | 6, 3 => t | 6, 5 => t
    | 7, 2 => 1 | 7, 4 => t | 7, 6 => t
    | 8, 2 => 1
    | 9, 2 => 1 | 9, 0 => -1 | 9, 1 => -1
    | _, _ => 0

/-- Right $10 \times 7$ encoding matrix for the
$\langle 3, 1, 3 \rangle \oplus \langle 1, 4, 1 \rangle$ approximate bilinear identity at $t$. -/
def schonRightMat {R : Type*} [CommRing R] (t : R) : Matrix (Fin 10) (Fin 7) R :=
  Matrix.of fun k b ↦
    match k.val, b.val with
    | 0, 0 => 1 | 0, 3 => t
    | 1, 1 => 1 | 1, 4 => t
    | 2, 0 => 1 | 2, 5 => t
    | 3, 1 => 1 | 3, 6 => t
    | 4, 2 => 1 | 4, 3 => t | 4, 4 => t
    | 5, 2 => 1 | 5, 5 => t | 5, 6 => t
    | 6, 0 => 1
    | 7, 1 => 1
    | 8, 2 => 1
    | 9, 2 => 1 | 9, 0 => -1 | 9, 1 => -1
    | _, _ => 0

/-- Output $10 \times 10$ decoding matrix for the
$\langle 3, 1, 3 \rangle \oplus \langle 1, 4, 1 \rangle$ approximate bilinear identity at $t$. -/
def schonDecMat {R : Type*} [CommRing R] (t : R) : Matrix (Fin 10) (Fin 10) R :=
  Matrix.of fun c k ↦
    match c.val, k.val with
    | 0, 0 => t ^ 2
    | 1, 1 => t ^ 2
    | 2, 4 => t ^ 2
    | 3, 2 => t ^ 2
    | 4, 3 => t ^ 2
    | 5, 5 => t ^ 2
    | 6, 6 => t ^ 2
    | 7, 7 => t ^ 2
    | 8, 8 => t ^ 2
    | 9, 0 => 1 | 9, 1 => 1 | 9, 2 => 1 | 9, 3 => 1
    | 9, 4 => -1 | 9, 5 => -1 | 9, 6 => -1 | 9, 7 => -1
    | 9, 8 => 1 | 9, 9 => -1
    | _, _ => 0

/-- Exact $\{0, 1\}$-valued target kernel of
$\langle 3, 1, 3 \rangle \oplus \langle 1, 4, 1 \rangle$: slots $0, \dots, 8$ compute the
$3 \times 3$ outer product on indices $0, 1, 2$, and slot $9$ computes the $4$-dimensional inner
product on indices $3, 4, 5, 6$. -/
def schonTargetKernel (a b : Fin 7) (c : Fin 10) : ℕ :=
  if c.val < 9 then
    if a.val = c.val / 3 ∧ b.val = c.val % 3 then 1 else 0
  else
    if 3 ≤ a.val ∧ a.val = b.val then 1 else 0

/-- Definitional unfolding of `Computability.schonTargetKernel`. -/
lemma schonTargetKernel_def (a b : Fin 7) (c : Fin 10) :
    schonTargetKernel a b c =
      if c.val < 9 then
        if a.val = c.val / 3 ∧ b.val = c.val % 3 then 1 else 0
      else
        if 3 ≤ a.val ∧ a.val = b.val then 1 else 0 := rfl

/-- Cubic-term error bilinear form of the $1$-level approximate algorithm. -/
def schonRem3Form {R : Type*} [CommRing R] (x y : Fin 7 → R) (c : Fin 10) : R :=
  match c.val with
  | 0 => x 0 * y 3 + x 3 * y 0
  | 1 => x 0 * y 4 + x 4 * y 1
  | 2 => x 0 * (y 3 + y 4)
  | 3 => x 1 * y 5 + x 5 * y 0
  | 4 => x 1 * y 6 + x 6 * y 1
  | 5 => x 1 * (y 5 + y 6)
  | 6 => (x 3 + x 5) * y 0
  | 7 => (x 4 + x 6) * y 1
  | _ => 0

/-- Quartic-term error bilinear form of the $1$-level approximate algorithm. -/
def schonRem4Form {R : Type*} [CommRing R] (x y : Fin 7 → R) (c : Fin 10) : R :=
  match c.val with
  | 0 => x 3 * y 3
  | 1 => x 4 * y 4
  | 3 => x 5 * y 5
  | 4 => x 6 * y 6
  | _ => 0

private lemma sum_fin7 {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    (∑ i : Fin 7, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 :=
  Fin.sum_univ_seven f

private lemma sum_fin10 {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    (∑ i : Fin 10, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]
  abel

private def schonLeftVecForm {R : Type*} [CommRing R] (t : R) (x : Fin 7 → R) (k : Fin 10) : R :=
  match k.val with
  | 0 => x 0 + t * x 3
  | 1 => x 0 + t * x 4
  | 2 => x 1 + t * x 5
  | 3 => x 1 + t * x 6
  | 4 => x 0
  | 5 => x 1
  | 6 => x 2 + t * x 3 + t * x 5
  | 7 => x 2 + t * x 4 + t * x 6
  | 8 => x 2
  | _ => -x 0 - x 1 + x 2

private lemma schon_left_vec {R : Type*} [CommRing R] (t : R) (x : Fin 7 → R) :
    (fun k : Fin 10 ↦ ∑ a : Fin 7, schonLeftMat t k a * x a) = schonLeftVecForm t x := by
  ext k
  rw [sum_fin7]
  fin_cases k <;> dsimp [schonLeftMat, schonLeftVecForm] <;> norm_num; ring

private def schonRightVecForm {R : Type*} [CommRing R] (t : R) (y : Fin 7 → R) (k : Fin 10) : R :=
  match k.val with
  | 0 => y 0 + t * y 3
  | 1 => y 1 + t * y 4
  | 2 => y 0 + t * y 5
  | 3 => y 1 + t * y 6
  | 4 => y 2 + t * y 3 + t * y 4
  | 5 => y 2 + t * y 5 + t * y 6
  | 6 => y 0
  | 7 => y 1
  | 8 => y 2
  | _ => -y 0 - y 1 + y 2

private lemma schon_right_vec {R : Type*} [CommRing R] (t : R) (y : Fin 7 → R) :
    (fun k : Fin 10 ↦ ∑ b : Fin 7, schonRightMat t k b * y b) = schonRightVecForm t y := by
  ext k
  rw [sum_fin7]
  fin_cases k <;> dsimp [schonRightMat, schonRightVecForm] <;> norm_num; ring

private def schonTargetVecForm {R : Type*} [CommRing R] (x y : Fin 7 → R) (c : Fin 10) : R :=
  match c.val with
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1
  | 2 => x 0 * y 2
  | 3 => x 1 * y 0
  | 4 => x 1 * y 1
  | 5 => x 1 * y 2
  | 6 => x 2 * y 0
  | 7 => x 2 * y 1
  | 8 => x 2 * y 2
  | _ => x 3 * y 3 + x 4 * y 4 + x 5 * y 5 + x 6 * y 6

private lemma schon_target_vec {R : Type*} [CommRing R] (x y : Fin 7 → R) (c : Fin 10) :
    (∑ a : Fin 7, ∑ b : Fin 7, (schonTargetKernel a b c : R) * x a * y b) =
      schonTargetVecForm x y c := by
  simp_rw [sum_fin7]
  fin_cases c <;> dsimp [schonTargetKernel, schonTargetVecForm] <;> norm_num

/-- Vector-level $1$-step approximate bilinear identity over any commutative ring $R$. -/
lemma schon_one_level_vec {R : Type*} [CommRing R] (t : R) (x y : Fin 7 → R) (c : Fin 10) :
    (∑ k : Fin 10, schonDecMat t c k *
      ((∑ a : Fin 7, schonLeftMat t k a * x a) *
       (∑ b : Fin 7, schonRightMat t k b * y b))) =
      t ^ 2 * ((∑ a : Fin 7, ∑ b : Fin 7, (schonTargetKernel a b c : R) * x a * y b) +
        t * schonRem3Form x y c + t ^ 2 * schonRem4Form x y c) := by
  let Lvec := fun k : Fin 10 ↦ ∑ a : Fin 7, schonLeftMat t k a * x a
  let Rvec := fun k : Fin 10 ↦ ∑ b : Fin 7, schonRightMat t k b * y b
  change (∑ k : Fin 10, schonDecMat t c k * (Lvec k * Rvec k)) = _
  have hL : Lvec = schonLeftVecForm t x := schon_left_vec t x
  have hR : Rvec = schonRightVecForm t y := schon_right_vec t y
  rw [sum_fin10, hL, hR, schon_target_vec]
  fin_cases c <;>
    dsimp [schonDecMat, schonLeftVecForm, schonRightVecForm, schonTargetVecForm,
      schonRem3Form, schonRem4Form] <;> norm_num <;> ring

/-- Entrywise polynomial identity over $K[X]$: each $(a, b, c)$ entry equals $X^2 \cdot Q(X)$ for a
polynomial $Q$ of degree at most $2$ with constant term `schonTargetKernel a b c`. -/
lemma schon_one_level_poly {K : Type*} [CommRing K] (a b : Fin 7) (c : Fin 10) :
    ∃ Q : K[X], Q.natDegree ≤ 2 ∧ Q.coeff 0 = (schonTargetKernel a b c : K) ∧
      (∑ k : Fin 10, schonDecMat (X : K[X]) c k *
        (schonLeftMat (X : K[X]) k a * schonRightMat (X : K[X]) k b)) = X ^ 2 * Q := by
  let ea : Fin 7 → K := fun i ↦ if i = a then 1 else 0
  let eb : Fin 7 → K := fun j ↦ if j = b then 1 else 0
  let r₃ : K := schonRem3Form ea eb c
  let r₄ : K := schonRem4Form ea eb c
  refine ⟨C (schonTargetKernel a b c : K) + X * C r₃ + X ^ 2 * C r₄, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact Polynomial.natDegree_mul_le.trans
          (by have := Polynomial.natDegree_X_le (R := K); simp; omega)
    · exact Polynomial.natDegree_mul_le.trans
        (by have := Polynomial.natDegree_X_pow_le (R := K) 2; simp; omega)
  · simp
  · have hvec := schon_one_level_vec (X : K[X]) (fun i ↦ C (ea i)) (fun j ↦ C (eb j)) c
    have hL : ∀ k : Fin 10,
        (∑ i : Fin 7, schonLeftMat (X : K[X]) k i * C (ea i)) =
          schonLeftMat (X : K[X]) k a := by
      intro k
      rw [Finset.sum_eq_single a]
      · simp [ea]
      · intro i _ hia; simp [ea, hia]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    have hR : ∀ k : Fin 10,
        (∑ j : Fin 7, schonRightMat (X : K[X]) k j * C (eb j)) =
          schonRightMat (X : K[X]) k b := by
      intro k
      rw [Finset.sum_eq_single b]
      · simp [eb]
      · intro j _ hjb; simp [eb, hjb]
      · intro hb; exact False.elim (hb (Finset.mem_univ b))
    have hT : (∑ i : Fin 7, ∑ j : Fin 7,
        (schonTargetKernel i j c : K[X]) * C (ea i) * C (eb j)) =
          C (schonTargetKernel a b c : K) := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp [ea, eb]
        · intro j _ hjb; simp [eb, hjb]
        · intro hb; exact False.elim (hb (Finset.mem_univ b))
      · intro i _ hia
        exact Finset.sum_eq_zero fun j _ ↦ by simp [ea, hia]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    have hr₃ : schonRem3Form (fun i ↦ C (ea i)) (fun j ↦ C (eb j)) c = C r₃ := by
      dsimp only [r₃, schonRem3Form]
      split <;> simp
    have hr₄ : schonRem4Form (fun i ↦ C (ea i)) (fun j ↦ C (eb j)) c = C r₄ := by
      dsimp only [r₄, schonRem4Form]
      split <;> simp
    simp_rw [hL, hR] at hvec
    rw [hvec, hT, hr₃, hr₄]

private lemma eval_schonDecMat_X {K : Type*} [CommRing K] (t : K) (c k : Fin 10) :
    (schonDecMat (X : K[X]) c k).eval t = schonDecMat t c k := by
  dsimp only [schonDecMat, Matrix.of_apply]
  split <;> simp

private lemma eval_schonLeftMat_X {K : Type*} [CommRing K] (t : K) (k : Fin 10) (a : Fin 7) :
    (schonLeftMat (X : K[X]) k a).eval t = schonLeftMat t k a := by
  dsimp only [schonLeftMat, Matrix.of_apply]
  split <;> simp

private lemma eval_schonRightMat_X {K : Type*} [CommRing K] (t : K) (k : Fin 10) (b : Fin 7) :
    (schonRightMat (X : K[X]) k b).eval t = schonRightMat t k b := by
  dsimp only [schonRightMat, Matrix.of_apply]
  split <;> simp

/-- $s$-fold Kronecker polynomial identity over $K[X]$: the $s$-level product polynomial has degree
at most $4 s$ and degree-$(2 s)$ coefficient equal to
$\prod_{i < s} T_1(\alpha_i, \beta_i, \gamma_i)$. -/
lemma schon_tensor_poly {K : Type*} [CommRing K] (s : ℕ)
    (α β : Fin s → Fin 7) (γ : Fin s → Fin 10) :
    let P : K[X] := ∏ i : Fin s,
      (∑ k : Fin 10, schonDecMat (X : K[X]) (γ i) k *
        (schonLeftMat (X : K[X]) k (α i) * schonRightMat (X : K[X]) k (β i)))
    P.natDegree ≤ 4 * s ∧
      P.coeff (2 * s) = ∏ i : Fin s, (schonTargetKernel (α i) (β i) (γ i) : K) ∧
      ∀ t : K, P.eval t = ∏ i : Fin s,
        (∑ k : Fin 10, schonDecMat t (γ i) k *
          (schonLeftMat t k (α i) * schonRightMat t k (β i))) := by
  choose Q hQdeg hQ0 hQeq using fun i : Fin s ↦ schon_one_level_poly (K := K) (α i) (β i) (γ i)
  refine ⟨?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ i : Fin s, (∑ k : Fin 10, schonDecMat (X : K[X]) (γ i) k *
            (schonLeftMat (X : K[X]) k (α i) * schonRightMat (X : K[X]) k (β i))).natDegree
        ≤ ∑ _i : Fin s, 4 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hQeq i]
          exact Polynomial.natDegree_mul_le.trans
            (add_le_add (Polynomial.natDegree_X_pow_le 2) (hQdeg i))
      _ = 4 * s := by simp [mul_comm]
  · have hprod : (∏ i : Fin s,
        (∑ k : Fin 10, schonDecMat (X : K[X]) (γ i) k *
          (schonLeftMat (X : K[X]) k (α i) * schonRightMat (X : K[X]) k (β i)))) =
        X ^ (2 * s) * ∏ i : Fin s, Q i := by
      simp_rw [hQeq, Finset.prod_mul_distrib]
      congr 1
      simp [Finset.prod_const, ← pow_mul, mul_comm 2 s]
    rw [hprod]
    have hshift : (X ^ (2 * s) * ∏ i : Fin s, Q i).coeff (0 + 2 * s) =
        (∏ i : Fin s, Q i).coeff 0 := Polynomial.coeff_X_pow_mul _ (2 * s) 0
    rw [zero_add] at hshift
    rw [hshift, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ0 i]
  · intro t
    rw [Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [eval_schonDecMat_X, eval_schonLeftMat_X, eval_schonRightMat_X]

/-! ### Recursive Yates Kronecker Coordinate-Sweep Circuits -/

/-- Recursive Yates coordinate-sweep circuit computing the $s$-fold Kronecker matrix-vector map
`κ ↦ ∑ α, (∏ i, M (κ i) (α i)) * x_α` over a finite-dimensional $\mathbb{Z}/2\mathbb{Z}$-algebra
$K$ with `Fin r`-basis `B`. -/
noncomputable def yatesKroneckerCircuit {r p q : ℕ} {K : Type*} [CommRing K]
    [Algebra (ZMod 2) K] (B : Module.Basis (Fin r) (ZMod 2) K) (M : Matrix (Fin p) (Fin q) K) :
    (s : ℕ) → BooleanCircuit.MultiCircuit ((Fin s → Fin q) × Fin r) ((Fin s → Fin p) × Fin r)
  | 0 => BooleanCircuit.MultiCircuit.relabel fun out : (Fin 0 → Fin p) × Fin r ↦ (Fin.elim0, out.2)
  | s + 1 =>
    let oneStep := algebraLinearCircuit B ((Matrix.toLin' M).restrictScalars (ZMod 2))
    let eRest : (Fin s → Fin q) ≃ Fin (Fintype.card (Fin s → Fin q)) :=
      Fintype.equivFin (Fin s → Fin q)
    let stage1 : BooleanCircuit.MultiCircuit ((Fin (s + 1) → Fin q) × Fin r)
        ((Fin p × (Fin s → Fin q)) × Fin r) :=
      (BooleanCircuit.MultiCircuit.finTuple fun idx : Fin (Fintype.card (Fin s → Fin q)) ↦
        oneStep.mapInput fun au : Fin q × Fin r ↦
          (Fin.cons au.1 (eRest.symm idx), au.2)).mapOutput
        fun out : (Fin p × (Fin s → Fin q)) × Fin r ↦ (eRest out.1.2, (out.1.1, out.2))
    let stage2 : BooleanCircuit.MultiCircuit ((Fin p × (Fin s → Fin q)) × Fin r)
        ((Fin (s + 1) → Fin p) × Fin r) :=
      (BooleanCircuit.MultiCircuit.finTuple fun c₀ : Fin p ↦
        (yatesKroneckerCircuit B M s).mapInput fun ru : (Fin s → Fin q) × Fin r ↦
          ((c₀, ru.1), ru.2)).mapOutput
        fun out : (Fin (s + 1) → Fin p) × Fin r ↦ (out.1 0, (Fin.tail out.1, out.2))
    stage1.comp stage2

/-- When $1 \le p$ and $q \le p$, `yatesKroneckerCircuit B M s` has gate size at most
$s \cdot p^s \cdot (4 p q r^2)$. -/
lemma size_yatesKroneckerCircuit_le {r p q : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) (M : Matrix (Fin p) (Fin q) K)
    (hp : 1 ≤ p) (hqp : q ≤ p) :
    (s : ℕ) → (yatesKroneckerCircuit B M s).size ≤ s * p ^ s * (4 * p * q * r ^ 2)
  | 0 => by simp [yatesKroneckerCircuit]
  | s + 1 => by
    simp only [yatesKroneckerCircuit, BooleanCircuit.MultiCircuit.size_comp,
      BooleanCircuit.MultiCircuit.size_mapOutput, BooleanCircuit.MultiCircuit.size_finTuple,
      BooleanCircuit.MultiCircuit.size_mapInput, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, Fintype.card_fun]
    have hone := size_algebraLinearCircuit_le B ((Matrix.toLin' M).restrictScalars (ZMod 2))
    have hih := size_yatesKroneckerCircuit_le B M hp hqp s
    have hq_pow : q ^ s ≤ p ^ (s + 1) := by
      calc q ^ s ≤ p ^ s := Nat.pow_le_pow_left hqp s
        _ = p ^ s * 1 := (mul_one _).symm
        _ ≤ p ^ s * p := Nat.mul_le_mul_left _ hp
        _ = p ^ (s + 1) := (pow_succ p s).symm
    let C := 4 * p * q * r ^ 2
    have h1 : q ^ s * (algebraLinearCircuit B ((Matrix.toLin' M).restrictScalars (ZMod 2))).size ≤
        p ^ (s + 1) * C := Nat.mul_le_mul hq_pow (by simpa [C, mul_assoc] using hone)
    have h2 : p * (yatesKroneckerCircuit B M s).size ≤ s * p ^ (s + 1) * C := by
      calc p * (yatesKroneckerCircuit B M s).size
          ≤ p * (s * p ^ s * C) := Nat.mul_le_mul_left p (by simpa [C, mul_assoc] using hih)
        _ = s * (p ^ s * p) * C := by ring
        _ = s * p ^ (s + 1) * C := by rw [← pow_succ]
    calc q ^ s * (algebraLinearCircuit B ((Matrix.toLin' M).restrictScalars (ZMod 2))).size +
          p * (yatesKroneckerCircuit B M s).size
        ≤ p ^ (s + 1) * C + s * p ^ (s + 1) * C := add_le_add h1 h2
      _ = (s + 1) * p ^ (s + 1) * (4 * p * q * r ^ 2) := by dsimp only [C]; ring

/-- `yatesKroneckerCircuit B M s` evaluates output `(κ, bit)` to the $s$-fold Kronecker linear
transform of `v`. -/
lemma eval_yatesKroneckerCircuit {r p q : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) (M : Matrix (Fin p) (Fin q) K) :
    (s : ℕ) → (v : (Fin s → Fin q) × Fin r → Bool) → (κ : Fin s → Fin p) → (bit : Fin r) →
    (yatesKroneckerCircuit B M s).eval v (κ, bit) =
      elemToBasisVec B
        (∑ α : Fin s → Fin q, (∏ i : Fin s, M (κ i) (α i)) *
          basisVecToElem B (fun u ↦ v (α, u))) bit
  | 0, v, κ, bit => by
    simp only [yatesKroneckerCircuit, BooleanCircuit.MultiCircuit.eval_relabel,
      Function.comp_apply]
    have huniq : (∑ α : Fin 0 → Fin q, (∏ i : Fin 0, M (κ i) (α i)) *
        basisVecToElem B (fun u ↦ v (α, u))) = basisVecToElem B (fun u ↦ v (Fin.elim0, u)) := by
      rw [Finset.sum_eq_single Fin.elim0]
      · simp
      · intro α _ hne
        exact False.elim (hne (Subsingleton.elim α Fin.elim0))
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [huniq, elemToBasisVec_basisVecToElem]
  | s + 1, v, κ, bit => by
    simp only [yatesKroneckerCircuit, BooleanCircuit.MultiCircuit.eval_comp,
      BooleanCircuit.MultiCircuit.eval_mapOutput, BooleanCircuit.MultiCircuit.eval_finTuple,
      BooleanCircuit.MultiCircuit.eval_mapInput]
    rw [eval_yatesKroneckerCircuit B M s]
    congr 1
    let stage1Circ : BooleanCircuit.MultiCircuit ((Fin (s + 1) → Fin q) × Fin r)
        ((Fin p × (Fin s → Fin q)) × Fin r) :=
      (BooleanCircuit.MultiCircuit.finTuple fun idx : Fin (Fintype.card (Fin s → Fin q)) ↦
        (algebraLinearCircuit B ((Matrix.toLin' M).restrictScalars (ZMod 2))).mapInput
          fun au : Fin q × Fin r ↦
            (Fin.cons au.1 ((Fintype.equivFin (Fin s → Fin q)).symm idx), au.2)).mapOutput
        fun out : (Fin p × (Fin s → Fin q)) × Fin r ↦
          ((Fintype.equivFin (Fin s → Fin q)) out.1.2, (out.1.1, out.2))
    have hstage1 : ∀ rest : Fin s → Fin q,
        basisVecToElem B (fun u ↦
          (stage1Circ.eval v ∘ fun ru : (Fin s → Fin q) × Fin r ↦ ((κ 0, ru.1), ru.2))
            (rest, u)) =
        ∑ a : Fin q, M (κ 0) a * basisVecToElem B (fun u ↦ v (Fin.cons a rest, u)) := by
      intro rest
      simp only [stage1Circ, Function.comp_apply, BooleanCircuit.MultiCircuit.eval_mapOutput,
        BooleanCircuit.MultiCircuit.eval_finTuple, BooleanCircuit.MultiCircuit.eval_mapInput,
        Equiv.symm_apply_apply]
      have hev : (fun u ↦
          (algebraLinearCircuit B ((Matrix.toLin' M).restrictScalars (ZMod 2))).eval
            (v ∘ fun au : Fin q × Fin r ↦ (Fin.cons au.1 rest, au.2)) (κ 0, u)) =
          elemToBasisVec B
            (((Matrix.toLin' M).restrictScalars (ZMod 2))
              (fun a ↦ basisVecToElem B (fun u ↦ v (Fin.cons a rest, u))) (κ 0)) := by
        ext u
        exact eval_algebraLinearCircuit B _ _ (κ 0) u
      rw [hev, basisVecToElem_elemToBasisVec]
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    have hsum_eq :
        (∑ rest : Fin s → Fin q, (∏ i : Fin s, M (Fin.tail κ i) (rest i)) *
          basisVecToElem B (fun u ↦
            (stage1Circ.eval v ∘ fun ru : (Fin s → Fin q) × Fin r ↦ ((κ 0, ru.1), ru.2))
              (rest, u))) =
        ∑ rest : Fin s → Fin q, ∑ a : Fin q,
          (∏ i : Fin s, M (Fin.tail κ i) (rest i)) *
            (M (κ 0) a * basisVecToElem B (fun u ↦ v (Fin.cons a rest, u))) :=
      Finset.sum_congr rfl fun rest _ ↦ by rw [hstage1 rest, Finset.mul_sum]
    rw [hsum_eq, Finset.sum_comm, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) ↦ Fin q))
      (fun ar : Fin q × (Fin s → Fin q) ↦
        (∏ i : Fin s, M (Fin.tail κ i) (ar.2 i)) *
          (M (κ 0) ar.1 * basisVecToElem B (fun u ↦ v (Fin.cons ar.1 ar.2, u))))
      (fun α : Fin (s + 1) → Fin q ↦
        (∏ i : Fin (s + 1), M (κ i) (α i)) * basisVecToElem B (fun u ↦ v (α, u)))
      fun ⟨a, rest⟩ ↦ ?_
    rw [Fin.consEquiv_apply, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring

/-! ### Point-Evaluation and $(4 s + 1)$-Point Vandermonde Tensor Circuit -/

/-- Zero-gate circuit embedding Boolean inputs `X : α → Bool` into `K` via `b ↦ boolBit K b` in
basis coordinates relative to `B`. -/
noncomputable def embedBoolToBasisCircuit {r : ℕ} {α K : Type*} [CommRing K]
    [Algebra (ZMod 2) K] (B : Module.Basis (Fin r) (ZMod 2) K) :
    BooleanCircuit.MultiCircuit α (α × Fin r) :=
  BooleanCircuit.MultiCircuit.ofWireMap fun au ↦
    if zmod2ToBool (B.equivFun (1 : K) au.2) then .input au.1 else .const false

/-- `embedBoolToBasisCircuit B` has gate size $0$. -/
@[simp] lemma size_embedBoolToBasisCircuit {r : ℕ} {α K : Type*} [CommRing K]
    [Algebra (ZMod 2) K] (B : Module.Basis (Fin r) (ZMod 2) K) :
    (embedBoolToBasisCircuit (α := α) B).size = 0 := by
  simp [embedBoolToBasisCircuit]

/-- Evaluating `embedBoolToBasisCircuit B` reconstructs
`algebraMap (ZMod 2) K (boolBit (ZMod 2) (v a))`. -/
lemma basisVecToElem_eval_embedBoolToBasisCircuit {r : ℕ} {α K : Type*} [CommRing K]
    [Algebra (ZMod 2) K] (B : Module.Basis (Fin r) (ZMod 2) K) (v : α → Bool) (a : α) :
    basisVecToElem B (fun u ↦ (embedBoolToBasisCircuit B).eval v (a, u)) =
      algebraMap (ZMod 2) K (boolBit (ZMod 2) (v a)) := by
  have heq : (fun u ↦ (embedBoolToBasisCircuit B).eval v (a, u)) =
      elemToBasisVec B (algebraMap (ZMod 2) K (boolBit (ZMod 2) (v a))) := by
    ext u
    rw [embedBoolToBasisCircuit, BooleanCircuit.MultiCircuit.eval_ofWireMap, elemToBasisVec_def]
    have h1 : algebraMap (ZMod 2) K (boolBit (ZMod 2) (v a)) =
        boolBit (ZMod 2) (v a) • (1 : K) := by rw [Algebra.smul_def, mul_one]
    rw [h1, map_smul, Pi.smul_apply, smul_eq_mul, zmod2ToBool_mul, zmod2ToBool_boolBit]
    cases zmod2ToBool (B.equivFun (1 : K) u) <;> simp
  rw [heq, basisVecToElem_elemToBasisVec]

/-- Single-parameter $s$-level circuit over $K$ evaluating Yates-left, Yates-right, $10^s$ parallel
multiplications in $K$, and Yates-decode at $t \in K$. -/
noncomputable def schonPointCircuit {r : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) (s : ℕ) (t : K) :
    BooleanCircuit.MultiCircuit ((Fin s → Fin 7) ⊕ (Fin s → Fin 7)) ((Fin s → Fin 10) × Fin r) :=
  let cL := ((embedBoolToBasisCircuit B).mapInput Sum.inl).comp
    (yatesKroneckerCircuit B (schonLeftMat t) s)
  let cR := ((embedBoolToBasisCircuit B).mapInput Sum.inr).comp
    (yatesKroneckerCircuit B (schonRightMat t) s)
  let e10 : (Fin s → Fin 10) ≃ Fin (Fintype.card (Fin s → Fin 10)) :=
    Fintype.equivFin (Fin s → Fin 10)
  let mulAll : BooleanCircuit.MultiCircuit
      (((Fin s → Fin 10) × Fin r) ⊕ ((Fin s → Fin 10) × Fin r))
      ((Fin s → Fin 10) × Fin r) :=
    (BooleanCircuit.MultiCircuit.finTuple fun idx : Fin (Fintype.card (Fin s → Fin 10)) ↦
      (algebraMulCircuit B).mapInput
        (Sum.map (fun u ↦ (e10.symm idx, u)) (fun u ↦ (e10.symm idx, u)))).mapOutput
      fun out : (Fin s → Fin 10) × Fin r ↦ (e10 out.1, out.2)
  ((cL.pair cR).comp mulAll).comp (yatesKroneckerCircuit B (schonDecMat t) s)

/-- Gate-size upper bound for `schonPointCircuit B s t`: at most
$(960 s + 5 r) \cdot 10^s \cdot r^2$ gates when $1 \le r$. -/
lemma size_schonPointCircuit_le {r : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) (hr : 1 ≤ r) (s : ℕ) (t : K) :
    (schonPointCircuit B s t).size ≤ (960 * s + 5 * r) * 10 ^ s * r ^ 2 := by
  simp only [schonPointCircuit, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_pair, BooleanCircuit.MultiCircuit.size_mapOutput,
    BooleanCircuit.MultiCircuit.size_finTuple, BooleanCircuit.MultiCircuit.size_mapInput,
    size_embedBoolToBasisCircuit, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Fintype.card_fun]
  have hL := size_yatesKroneckerCircuit_le B (schonLeftMat t) (by omega) (by omega) s
  have hR := size_yatesKroneckerCircuit_le B (schonRightMat t) (by omega) (by omega) s
  have hD := size_yatesKroneckerCircuit_le B (schonDecMat t) (by omega) (by omega) s
  have hM : 10 ^ s * (algebraMulCircuit B).size ≤ 5 * r * 10 ^ s * r ^ 2 := by
    have hm := size_algebraMulCircuit_le B
    have hr3 : r ^ 2 + 4 * r ^ 3 ≤ 5 * r ^ 3 := by nlinarith
    calc 10 ^ s * (algebraMulCircuit B).size ≤ 10 ^ s * (5 * r ^ 3) :=
          Nat.mul_le_mul_left _ (hm.trans hr3)
      _ = 5 * r * 10 ^ s * r ^ 2 := by ring
  nlinarith

/-- Point-evaluation formula for `schonPointCircuit B s t`. -/
lemma eval_schonPointCircuit {r : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    (B : Module.Basis (Fin r) (ZMod 2) K) (s : ℕ) (t : K)
    (X Y : (Fin s → Fin 7) → Bool) (γ : Fin s → Fin 10) (bit : Fin r) :
    (schonPointCircuit B s t).eval (Sum.elim X Y) (γ, bit) =
      elemToBasisVec B
        (∑ α : Fin s → Fin 7, ∑ β : Fin s → Fin 7,
          (∏ i : Fin s, ∑ k : Fin 10,
            schonDecMat t (γ i) k * (schonLeftMat t k (α i) * schonRightMat t k (β i))) *
          algebraMap (ZMod 2) K (boolBit (ZMod 2) (X α) * boolBit (ZMod 2) (Y β))) bit := by
  simp only [schonPointCircuit, BooleanCircuit.MultiCircuit.eval_comp,
    eval_yatesKroneckerCircuit]
  congr 1
  have hmul : ∀ κ : Fin s → Fin 10,
      basisVecToElem B (fun u ↦
        ((BooleanCircuit.MultiCircuit.finTuple fun idx : Fin (Fintype.card (Fin s → Fin 10)) ↦
          (algebraMulCircuit B).mapInput
            (Sum.map (fun u ↦ ((Fintype.equivFin (Fin s → Fin 10)).symm idx, u))
                     (fun u ↦ ((Fintype.equivFin (Fin s → Fin 10)).symm idx, u)))).mapOutput
          fun out : (Fin s → Fin 10) × Fin r ↦
            (Fintype.equivFin (Fin s → Fin 10) out.1, out.2)).eval
          ((((embedBoolToBasisCircuit B).mapInput Sum.inl).comp
              (yatesKroneckerCircuit B (schonLeftMat t) s)).pair
            (((embedBoolToBasisCircuit B).mapInput Sum.inr).comp
              (yatesKroneckerCircuit B (schonRightMat t) s)) |>.eval (Sum.elim X Y)) (κ, u)) =
      (∑ α : Fin s → Fin 7, (∏ i : Fin s, schonLeftMat t (κ i) (α i)) *
        algebraMap (ZMod 2) K (boolBit (ZMod 2) (X α))) *
      (∑ β : Fin s → Fin 7, (∏ i : Fin s, schonRightMat t (κ i) (β i)) *
        algebraMap (ZMod 2) K (boolBit (ZMod 2) (Y β))) := by
    intro κ
    let valL := ∑ α : Fin s → Fin 7, (∏ i : Fin s, schonLeftMat t (κ i) (α i)) *
      algebraMap (ZMod 2) K (boolBit (ZMod 2) (X α))
    let valR := ∑ β : Fin s → Fin 7, (∏ i : Fin s, schonRightMat t (κ i) (β i)) *
      algebraMap (ZMod 2) K (boolBit (ZMod 2) (Y β))
    have heq_vec : (fun u ↦
        ((BooleanCircuit.MultiCircuit.finTuple fun idx : Fin (Fintype.card (Fin s → Fin 10)) ↦
          (algebraMulCircuit B).mapInput
            (Sum.map (fun u ↦ ((Fintype.equivFin (Fin s → Fin 10)).symm idx, u))
                     (fun u ↦ ((Fintype.equivFin (Fin s → Fin 10)).symm idx, u)))).mapOutput
          fun out : (Fin s → Fin 10) × Fin r ↦
            (Fintype.equivFin (Fin s → Fin 10) out.1, out.2)).eval
          ((((embedBoolToBasisCircuit B).mapInput Sum.inl).comp
              (yatesKroneckerCircuit B (schonLeftMat t) s)).pair
            (((embedBoolToBasisCircuit B).mapInput Sum.inr).comp
              (yatesKroneckerCircuit B (schonRightMat t) s)) |>.eval (Sum.elim X Y)) (κ, u)) =
        elemToBasisVec B (valL * valR) := by
      ext u
      simp only [BooleanCircuit.MultiCircuit.eval_mapOutput,
        BooleanCircuit.MultiCircuit.eval_finTuple, BooleanCircuit.MultiCircuit.eval_mapInput,
        Equiv.symm_apply_apply]
      have hsub :
          (((((embedBoolToBasisCircuit B).mapInput Sum.inl).comp
              (yatesKroneckerCircuit B (schonLeftMat t) s)).pair
            (((embedBoolToBasisCircuit B).mapInput Sum.inr).comp
              (yatesKroneckerCircuit B (schonRightMat t) s))).eval (Sum.elim X Y) ∘
            Sum.map (fun u ↦ (κ, u)) (fun u ↦ (κ, u))) =
          Sum.elim (elemToBasisVec B valL) (elemToBasisVec B valR) := by
        ext z
        cases z with
        | inl u' =>
          simp only [Function.comp_apply, Sum.map_inl, BooleanCircuit.MultiCircuit.eval_pair,
            Sum.elim_inl, BooleanCircuit.MultiCircuit.eval_comp, eval_yatesKroneckerCircuit]
          congr 2; ext α
          have hemb : (fun u₀ ↦ ((embedBoolToBasisCircuit B).mapInput Sum.inl).eval
              (Sum.elim X Y) (α, u₀)) = (fun u₀ ↦ (embedBoolToBasisCircuit B).eval X (α, u₀)) := by
            ext u₀; simp
          rw [hemb, basisVecToElem_eval_embedBoolToBasisCircuit]
        | inr u' =>
          simp only [Function.comp_apply, Sum.map_inr, BooleanCircuit.MultiCircuit.eval_pair,
            Sum.elim_inr, BooleanCircuit.MultiCircuit.eval_comp, eval_yatesKroneckerCircuit]
          congr 2; ext β
          have hemb : (fun u₀ ↦ ((embedBoolToBasisCircuit B).mapInput Sum.inr).eval
              (Sum.elim X Y) (β, u₀)) = (fun u₀ ↦ (embedBoolToBasisCircuit B).eval Y (β, u₀)) := by
            ext u₀; simp
          rw [hemb, basisVecToElem_eval_embedBoolToBasisCircuit]
      rw [hsub, eval_algebraMulCircuit, basisVecToElem_elemToBasisVec,
        basisVecToElem_elemToBasisVec]
    rw [heq_vec, basisVecToElem_elemToBasisVec]
  simp_rw [hmul]
  have hexpand : ∀ κ : Fin s → Fin 10,
      (∏ i : Fin s, schonDecMat t (γ i) (κ i)) *
        ((∑ α : Fin s → Fin 7, (∏ i : Fin s, schonLeftMat t (κ i) (α i)) *
            algebraMap (ZMod 2) K (boolBit (ZMod 2) (X α))) *
         (∑ β : Fin s → Fin 7, (∏ i : Fin s, schonRightMat t (κ i) (β i)) *
            algebraMap (ZMod 2) K (boolBit (ZMod 2) (Y β)))) =
      ∑ α : Fin s → Fin 7, ∑ β : Fin s → Fin 7,
        (∏ i : Fin s, schonDecMat t (γ i) (κ i) *
          (schonLeftMat t (κ i) (α i) * schonRightMat t (κ i) (β i))) *
        algebraMap (ZMod 2) K (boolBit (ZMod 2) (X α) * boolBit (ZMod 2) (Y β)) := by
    intro κ
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_mul, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  exact (Fintype.prod_sum fun i k ↦
    schonDecMat t (γ i) k * (schonLeftMat t k (α i) * schonRightMat t k (β i))).symm

/-- Extension degree $r(s) = \lfloor \log_2(4 s + 1) \rfloor + 1$ used for $(4 s + 1)$-point
Vandermonde interpolation over $\mathrm{GF}(2^{r(s)})$. -/
def schonFieldDim (s : ℕ) : ℕ :=
  Nat.log 2 (4 * s + 1) + 1

/-- Canonical $\mathbb{Z}/2\mathbb{Z}$-basis of $\mathrm{GF}(2^{r(s)})$. -/
noncomputable def schonBasis (s : ℕ) :
    Module.Basis (Fin (schonFieldDim s)) (ZMod 2) (GaloisField 2 (schonFieldDim s)) :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 (schonFieldDim s))
    (GaloisField.finrank 2 (Nat.succ_ne_zero _))

/-- Distinct evaluation points `Fin (4 * s + 1) → GF(2^{r(s)})`. -/
noncomputable def schonEvalPts (s : ℕ) :
    Fin (4 * s + 1) → GaloisField 2 (schonFieldDim s) :=
  have hlt : 4 * s + 1 ≤ Fintype.card (Fin (schonFieldDim s) → ZMod 2) := by
    calc 4 * s + 1 ≤ 2 ^ schonFieldDim s :=
          (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (4 * s + 1)).le
      _ = Fintype.card (Fin (schonFieldDim s) → ZMod 2) := by
          rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  fun a ↦ (schonBasis s).equivFun.symm
    ((Fintype.equivFin (Fin (schonFieldDim s) → ZMod 2)).symm (a.castLE hlt))

/-- `schonEvalPts s` is injective. -/
lemma injective_schonEvalPts (s : ℕ) : Function.Injective (schonEvalPts s) := by
  dsimp only [schonEvalPts]
  exact (schonBasis s).equivFun.symm.injective.comp
    ((Fintype.equivFin (Fin (schonFieldDim s) → ZMod 2)).symm.injective.comp
      (Fin.castLE_injective _))

/-- Vandermonde weights extracting `[X^{2 s}]` from `schonEvalPts s`. -/
noncomputable def schonVandermondeWeights (s : ℕ) :
    Fin (4 * s + 1) → GaloisField 2 (schonFieldDim s) :=
  Classical.choose
    (exists_vandermonde_coeff_extractor (schonEvalPts s) (injective_schonEvalPts s)
      ⟨2 * s, by omega⟩)

/-- Existence of a nonzero coordinate of `1` in `schonBasis s`. -/
lemma exists_schonUnitCoord (s : ℕ) :
    ∃ u : Fin (schonFieldDim s),
      (schonBasis s).equivFun (1 : GaloisField 2 (schonFieldDim s)) u ≠ 0 := by
  have hone_ne : (schonBasis s).equivFun (1 : GaloisField 2 (schonFieldDim s)) ≠ 0 :=
    fun h0 ↦ one_ne_zero
      ((schonBasis s).equivFun.injective (h0.trans (map_zero (schonBasis s).equivFun).symm))
  by_contra hall
  push Not at hall
  exact hone_ne (funext hall)

/-- Coordinate index `u₁` where `(schonBasis s).equivFun 1 u₁ = 1`. -/
noncomputable def schonUnitCoord (s : ℕ) : Fin (schonFieldDim s) :=
  Classical.choose (exists_schonUnitCoord s)

/-- `(schonBasis s).equivFun 1 (schonUnitCoord s) = 1`. -/
lemma schonBasis_one_schonUnitCoord (s : ℕ) :
    (schonBasis s).equivFun (1 : GaloisField 2 (schonFieldDim s)) (schonUnitCoord s) = 1 := by
  have hne := Classical.choose_spec (exists_schonUnitCoord s)
  have hz : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by
    intro z h; fin_cases z
    · exact False.elim (h rfl)
    · rfl
  dsimp only [schonUnitCoord]
  exact hz _ hne

/-- Multi-output De Morgan circuit over $\mathbb{Z}/2\mathbb{Z}$ computing the exact $s$-fold
tensor power of `schonTargetKernel` via $(4 s + 1)$-point Vandermonde interpolation over
$\mathrm{GF}(2^{r(s)})$. -/
noncomputable def schonTensorCircuit (s : ℕ) :
    BooleanCircuit.MultiCircuit ((Fin s → Fin 7) ⊕ (Fin s → Fin 7)) (Fin s → Fin 10) :=
  let evalAll : BooleanCircuit.MultiCircuit ((Fin s → Fin 7) ⊕ (Fin s → Fin 7))
      (Fin (4 * s + 1) × ((Fin s → Fin 10) × Fin (schonFieldDim s))) :=
    BooleanCircuit.MultiCircuit.finTuple fun a : Fin (4 * s + 1) ↦
      schonPointCircuit (schonBasis s) s (schonEvalPts s a)
  let e10 : (Fin s → Fin 10) ≃ Fin (Fintype.card (Fin s → Fin 10)) :=
    Fintype.equivFin (Fin s → Fin 10)
  let rowComb := algebraLinearCircuit (schonBasis s)
    ((Matrix.toLin' (Matrix.of fun (_ : Fin 1) (a : Fin (4 * s + 1)) ↦
        schonVandermondeWeights s a)).restrictScalars (ZMod 2))
  let extractAll : BooleanCircuit.MultiCircuit
      (Fin (4 * s + 1) × ((Fin s → Fin 10) × Fin (schonFieldDim s))) (Fin s → Fin 10) :=
    (BooleanCircuit.MultiCircuit.finTuple fun idx : Fin (Fintype.card (Fin s → Fin 10)) ↦
      rowComb.mapInput fun au : Fin (4 * s + 1) × Fin (schonFieldDim s) ↦
        (au.1, (e10.symm idx, au.2))).mapOutput
      fun γ : Fin s → Fin 10 ↦ (e10 γ, ((0 : Fin 1), schonUnitCoord s))
  evalAll.comp extractAll

/-- Gate-size bound for `schonTensorCircuit s`: at most
$5000 (s + 1)^2 (\lfloor \log_2(4 s + 1) \rfloor + 1)^3 \cdot 10^s$ De Morgan gates. -/
lemma size_schonTensorCircuit_le (s : ℕ) :
    (schonTensorCircuit s).size ≤
      5000 * (s + 1) ^ 2 * (Nat.log 2 (4 * s + 1) + 1) ^ 3 * 10 ^ s := by
  let r := schonFieldDim s
  have hr1 : 1 ≤ r := Nat.succ_le_succ (Nat.zero_le _)
  simp only [schonTensorCircuit, BooleanCircuit.MultiCircuit.size_comp,
    BooleanCircuit.MultiCircuit.size_mapOutput, BooleanCircuit.MultiCircuit.size_finTuple,
    BooleanCircuit.MultiCircuit.size_mapInput, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Fintype.card_fun]
  have hpt : (∑ a : Fin (4 * s + 1),
        (schonPointCircuit (schonBasis s) s (schonEvalPts s a)).size) ≤
      (4 * s + 1) * ((960 * s + 5 * r) * 10 ^ s * r ^ 2) := by
    calc ∑ a : Fin (4 * s + 1), (schonPointCircuit (schonBasis s) s (schonEvalPts s a)).size
        ≤ ∑ _a : Fin (4 * s + 1), (960 * s + 5 * r) * 10 ^ s * r ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ size_schonPointCircuit_le (schonBasis s) hr1 s _
      _ = (4 * s + 1) * ((960 * s + 5 * r) * 10 ^ s * r ^ 2) := by simp
  have hcomb : 10 ^ s *
      (algebraLinearCircuit (schonBasis s)
        ((Matrix.toLin' (Matrix.of fun (_ : Fin 1) (a : Fin (4 * s + 1)) ↦
            schonVandermondeWeights s a)).restrictScalars (ZMod 2))).size ≤
      10 ^ s * (4 * 1 * (4 * s + 1) * r ^ 2) :=
    Nat.mul_le_mul_left _ (size_algebraLinearCircuit_le (schonBasis s) _)
  have h4s : 4 * s + 1 ≤ 4 * (s + 1) := by omega
  have h960 : 960 * s + 5 * r ≤ 965 * (s + 1) * r := by nlinarith
  have h1 : (4 * s + 1) * ((960 * s + 5 * r) * 10 ^ s * r ^ 2) ≤
      3860 * (s + 1) ^ 2 * r ^ 3 * 10 ^ s := by
    calc (4 * s + 1) * ((960 * s + 5 * r) * 10 ^ s * r ^ 2)
        ≤ (4 * (s + 1)) * ((965 * (s + 1) * r) * 10 ^ s * r ^ 2) :=
          Nat.mul_le_mul h4s (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h960))
      _ = 3860 * (s + 1) ^ 2 * r ^ 3 * 10 ^ s := by ring
  have h2 : 10 ^ s * (4 * 1 * (4 * s + 1) * r ^ 2) ≤
      16 * (s + 1) ^ 2 * r ^ 3 * 10 ^ s := by
    have hr3 : r ^ 2 ≤ (s + 1) * r ^ 3 := by
      have hs1 : 1 ≤ (s + 1) * r := Nat.mul_pos (Nat.succ_pos s) hr1
      calc r ^ 2 = 1 * r ^ 2 := (one_mul _).symm
        _ ≤ ((s + 1) * r) * r ^ 2 := Nat.mul_le_mul_right _ hs1
        _ = (s + 1) * r ^ 3 := by ring
    calc 10 ^ s * (4 * 1 * (4 * s + 1) * r ^ 2)
        ≤ 10 ^ s * (4 * 1 * (4 * (s + 1)) * ((s + 1) * r ^ 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ h4s) hr3)
      _ = 16 * (s + 1) ^ 2 * r ^ 3 * 10 ^ s := by ring
  have hsum : (∑ a : Fin (4 * s + 1),
        (schonPointCircuit (schonBasis s) s (schonEvalPts s a)).size) +
      10 ^ s * (algebraLinearCircuit (schonBasis s)
        ((Matrix.toLin' (Matrix.of fun (_ : Fin 1) (a : Fin (4 * s + 1)) ↦
            schonVandermondeWeights s a)).restrictScalars (ZMod 2))).size ≤
      5000 * (s + 1) ^ 2 * r ^ 3 * 10 ^ s := by
    calc _ ≤ 3860 * (s + 1) ^ 2 * r ^ 3 * 10 ^ s + 16 * (s + 1) ^ 2 * r ^ 3 * 10 ^ s :=
          add_le_add (hpt.trans h1) (hcomb.trans h2)
      _ = 3876 * ((s + 1) ^ 2 * r ^ 3 * 10 ^ s) := by ring
      _ ≤ 5000 * ((s + 1) ^ 2 * r ^ 3 * 10 ^ s) := Nat.mul_le_mul_right _ (by omega)
      _ = 5000 * (s + 1) ^ 2 * r ^ 3 * 10 ^ s := by ring
  exact hsum

/-- `schonTensorCircuit s` computes the exact $s$-fold Kronecker bilinear form of
`schonTargetKernel` over $\mathbb{Z}/2\mathbb{Z}$. -/
lemma eval_schonTensorCircuit (s : ℕ) (xVec yVec : (Fin s → Fin 7) → Bool) (γ : Fin s → Fin 10) :
    (schonTensorCircuit s).eval (Sum.elim xVec yVec) γ =
      zmod2ToBool (∑ α : Fin s → Fin 7, ∑ β : Fin s → Fin 7,
        (∏ i : Fin s, (schonTargetKernel (α i) (β i) (γ i) : ZMod 2)) *
          boolBit (ZMod 2) (xVec α) * boolBit (ZMod 2) (yVec β)) := by
  let K := GaloisField 2 (schonFieldDim s)
  let B := schonBasis s
  let pts := schonEvalPts s
  have hw_spec := Classical.choose_spec
    (exists_vandermonde_coeff_extractor pts (injective_schonEvalPts s) ⟨2 * s, by omega⟩)
  simp only [schonTensorCircuit, BooleanCircuit.MultiCircuit.eval_comp,
    BooleanCircuit.MultiCircuit.eval_mapOutput, BooleanCircuit.MultiCircuit.eval_finTuple,
    BooleanCircuit.MultiCircuit.eval_mapInput, Equiv.symm_apply_apply]
  rw [eval_algebraLinearCircuit]
  simp only [Function.comp_apply, BooleanCircuit.MultiCircuit.eval_finTuple]
  have hpt_val : ∀ a : Fin (4 * s + 1),
      basisVecToElem B
        (fun u ↦ (schonPointCircuit B s (pts a)).eval (Sum.elim xVec yVec) (γ, u)) =
        ∑ α : Fin s → Fin 7, ∑ β : Fin s → Fin 7,
          (∏ i : Fin s, ∑ k : Fin 10,
            schonDecMat (pts a) (γ i) k *
              (schonLeftMat (pts a) k (α i) * schonRightMat (pts a) k (β i))) *
          algebraMap (ZMod 2) K (boolBit (ZMod 2) (xVec α) * boolBit (ZMod 2) (yVec β)) := by
    intro a
    have heq : (fun u ↦ (schonPointCircuit B s (pts a)).eval (Sum.elim xVec yVec) (γ, u)) =
        elemToBasisVec B (∑ α : Fin s → Fin 7, ∑ β : Fin s → Fin 7,
          (∏ i : Fin s, ∑ k : Fin 10,
            schonDecMat (pts a) (γ i) k *
              (schonLeftMat (pts a) k (α i) * schonRightMat (pts a) k (β i))) *
          algebraMap (ZMod 2) K (boolBit (ZMod 2) (xVec α) * boolBit (ZMod 2) (yVec β))) := by
      ext u
      exact eval_schonPointCircuit B s (pts a) xVec yVec γ u
    rw [heq, basisVecToElem_elemToBasisVec]
  let P_tot : K[X] :=
    ∑ α : Fin s → Fin 7, ∑ β : Fin s → Fin 7,
      (∏ i : Fin s, ∑ k : Fin 10,
        schonDecMat (X : K[X]) (γ i) k *
          (schonLeftMat (X : K[X]) k (α i) * schonRightMat (X : K[X]) k (β i))) *
      C (algebraMap (ZMod 2) K (boolBit (ZMod 2) (xVec α) * boolBit (ZMod 2) (yVec β)))
  have hdeg_tot : P_tot.natDegree ≤ 4 * s := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun α _ ↦ ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun β _ ↦ ?_)
    have htp := (schon_tensor_poly (K := K) s α β γ).1
    exact Polynomial.natDegree_mul_le.trans
      (by simp only [Polynomial.natDegree_C, add_zero]; exact htp)
  have heval_tot : ∀ a : Fin (4 * s + 1),
      P_tot.eval (pts a) =
        basisVecToElem B
          (fun u ↦ (schonPointCircuit B s (pts a)).eval (Sum.elim xVec yVec) (γ, u)) := by
    intro a
    rw [hpt_val a]
    dsimp only [P_tot]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      (schon_tensor_poly (K := K) s α β γ).2.2 (pts a)]
  have hcoeff_tot : P_tot.coeff (2 * s) =
      algebraMap (ZMod 2) K
        (∑ α : Fin s → Fin 7, ∑ β : Fin s → Fin 7,
          (∏ i : Fin s, (schonTargetKernel (α i) (β i) (γ i) : ZMod 2)) *
            boolBit (ZMod 2) (xVec α) * boolBit (ZMod 2) (yVec β)) := by
    dsimp only [P_tot]
    let coeffHom : K[X] →+ K :=
      { toFun := fun p ↦ p.coeff (2 * s)
        map_zero' := Polynomial.coeff_zero _
        map_add' := fun p q ↦ Polynomial.coeff_add p q _ }
    change coeffHom P_tot = _
    dsimp only [P_tot]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    dsimp only [coeffHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Polynomial.coeff_mul_C, (schon_tensor_poly (K := K) s α β γ).2.1]
    simp only [map_mul, map_prod, map_natCast]
    ring
  have hlin_val :
      (((Matrix.toLin' (Matrix.of fun (_ : Fin 1) (a : Fin (4 * s + 1)) ↦
          schonVandermondeWeights s a)).restrictScalars (ZMod 2))
        (fun a ↦ basisVecToElem B
          (fun u ↦ (schonPointCircuit B s (pts a)).eval (Sum.elim xVec yVec) (γ, u))) 0) =
      P_tot.coeff (2 * s) := by
    simp only [LinearMap.restrictScalars_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Matrix.of_apply]
    simp_rw [← heval_tot]
    exact hw_spec P_tot hdeg_tot
  rw [hlin_val, hcoeff_tot, elemToBasisVec_def]
  let targetBit : ZMod 2 := ∑ α : Fin s → Fin 7, ∑ β : Fin s → Fin 7,
    (∏ i : Fin s, (schonTargetKernel (α i) (β i) (γ i) : ZMod 2)) *
      boolBit (ZMod 2) (xVec α) * boolBit (ZMod 2) (yVec β)
  have hsmul : algebraMap (ZMod 2) K targetBit = targetBit • (1 : K) := by
    rw [Algebra.smul_def, mul_one]
  rw [hsmul, map_smul, Pi.smul_apply, schonBasis_one_schonUnitCoord, smul_eq_mul, mul_one]

end Computability
