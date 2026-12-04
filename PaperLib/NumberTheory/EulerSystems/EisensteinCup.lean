/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.DirichletCharacter.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Beilinson-Kato Eisenstein Cup Products, Clebsch-Gordan Contraction, and Critical L-Values

Higher-weight Beilinson-Kato zeta elements arise by pairing two torsion-smoothed Eisenstein
symbols on modular curves through the algebraic Clebsch-Gordan symmetric-power contraction and
pushing forward along level degeneracy maps. Pairing the de Rham realization of the resulting
zeta element against a dual cusp-form period vector recovers the Euler-smoothed critical
Rankin-Eisenstein L-value inside the critical strip $1 \le r \le k - 1$.

## Mathematical overview

1. **Clebsch-Gordan symmetric-power contraction and motivic cup pairing**:
   For modular weight $k \ge 2$ and critical integer $1 \le r \le k - 1$ with split indices
   $r_1 = r - 1$ and $r_2 = k - 1 - r$ satisfying $r_1 + r_2 = k - 2$, we construct the concrete
   divided-power symmetric representation of $2 \times 2$ matrices on $\mathrm{Fin}(n + 1) \to R$,
   the alternating binomial determinant pairing $\langle -, - \rangle_j$ over arbitrary
   commutative rings, graded-commutativity, adjugate transposition, determinant-weight
   equivariance, special linear invariance, non-degeneracy over characteristic-zero fields, and
   the equivariant normalized symmetric cup product into weight $k - 2$.
2. **Beilinson-Kato cup-product zeta elements and Euler-factor norm laws**:
   Using auxiliary smoothing integers $(c, d)$ coprime to $6 M$ and $6 N$, we construct the
   double-smoothing prefactor $(c^2 - c^{k - r} \sigma_c)(d^2 - d^r \sigma_d)$, prove Kato's
   cocycle commutativity and weight-reflection symmetry, build torsion-weighted Eisenstein cup
   classes pushed forward from $Y(M, N)$ to $Y_1(N)$, and establish tame quadratic versus
   ramified linear Hecke Euler polynomial compatibility.

## References

* G. Kings, *The Tamagawa number conjecture for CM elliptic curves*, Invent. Math. **143**
  (2001), 571-627, Theorem 4.2.2.
* K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Asterisque
  **295** (2004), 117-290, Sections 8.1-8.4, Section 8.12, and Theorem 9.7.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial

namespace PaperLib.NumberTheory.EulerSystems.EisensteinCup

/-! ### 1. Clebsch-Gordan Symmetric-Power Contraction and Motivic Weight-k Cup Pairing -/

/-- Admissibility of a critical integer $r$ for modular weight $k$: $k \ge 2$ and
$1 \le r \le k - 1$, ensuring nonnegative symmetric-power degrees $r - 1$ and $k - 1 - r$. -/
def eisenCupCriticalStrip (k r : ℕ) : Prop := 2 ≤ k ∧ 1 ≤ r ∧ r ≤ k - 1

/-- Left symmetric-power split index $r_1 = r - 1$ associated to critical integer $r$. -/
def clebschSymLeftIdx (r : ℕ) : ℕ := r - 1

/-- Right symmetric-power split index $r_2 = k - 1 - r$ associated to $(k, r)$. -/
def clebschSymRightIdx (k r : ℕ) : ℕ := k - 1 - r

@[scoped simp]
theorem clebschSymLeftIdx_apply (r : ℕ) : clebschSymLeftIdx r = r - 1 := rfl

@[scoped simp]
theorem clebschSymRightIdx_apply (k r : ℕ) : clebschSymRightIdx k r = k - 1 - r := rfl

/-- Inside the critical strip $1 \le r \le k - 1$ for weight $k \ge 2$, the left and right
symmetric-power indices sum to the motivic sheaf weight $k - 2$. -/
theorem clebschSymSplitSum {k r : ℕ} (h : eisenCupCriticalStrip k r) :
    clebschSymLeftIdx r + clebschSymRightIdx k r = k - 2 := by
  rcases h with ⟨hk, hr1, hr2⟩
  simp only [clebschSymLeftIdx, clebschSymRightIdx]
  omega

section CommRing

variable {R : Type*} [CommRing R]

/-- Pure divided-power symmetric tensor $w^{[n]} \in \mathrm{Sym}^n(R^2)$ of $w = (w_0, w_1)$. -/
def clebschSymPure (n : ℕ) (w : Fin 2 → R) : Fin (n + 1) → R :=
  fun i => w 0 ^ (n - (i : ℕ)) * w 1 ^ (i : ℕ)

@[scoped simp]
theorem clebschSymPure_apply (n : ℕ) (w : Fin 2 → R) (i : Fin (n + 1)) :
    clebschSymPure n w i = w 0 ^ (n - (i : ℕ)) * w 1 ^ (i : ℕ) := rfl

/-- Homogeneity of degree $n$ for pure symmetric tensors under scalar multiplication on $R^2$. -/
theorem clebschSymPure_smul (n : ℕ) (c : R) (w : Fin 2 → R) :
    clebschSymPure n (c • w) = c ^ n • clebschSymPure n w := by
  ext i
  have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
  simp only [clebschSymPure_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
  calc
    c ^ (n - (i : ℕ)) * w 0 ^ (n - (i : ℕ)) * (c ^ (i : ℕ) * w 1 ^ (i : ℕ))
        = (c ^ (n - (i : ℕ)) * c ^ (i : ℕ)) * (w 0 ^ (n - (i : ℕ)) * w 1 ^ (i : ℕ)) := by ring
    _ = c ^ (n - (i : ℕ) + (i : ℕ)) * (w 0 ^ (n - (i : ℕ)) * w 1 ^ (i : ℕ)) := by rw [← pow_add]
    _ = c ^ n * (w 0 ^ (n - (i : ℕ)) * w 1 ^ (i : ℕ)) := by rw [Nat.sub_add_cancel hi]

/-- Binomial-weighted homogeneous polynomial evaluation functional on $\mathrm{Sym}^n(R^2)$. -/
def clebschSymPolyEvalMap (n : ℕ) (z : Fin 2 → R) : (Fin (n + 1) → R) →ₗ[R] R where
  toFun u := ∑ i : Fin (n + 1),
    (Nat.choose n (i : ℕ) : R) * u i * z 0 ^ (n - (i : ℕ)) * z 1 ^ (i : ℕ)
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  map_smul' c u := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

@[scoped simp]
theorem clebschSymPolyEvalMap_apply (n : ℕ) (z : Fin 2 → R) (u : Fin (n + 1) → R) :
    clebschSymPolyEvalMap n z u =
      ∑ i : Fin (n + 1),
        (Nat.choose n (i : ℕ) : R) * u i * z 0 ^ (n - (i : ℕ)) * z 1 ^ (i : ℕ) := rfl

/-- Evaluating $w^{[n]}$ at covector $z$ yields $(w_0 z_0 + w_1 z_1)^n$. -/
theorem clebschSymPolyEval_pure (n : ℕ) (w z : Fin 2 → R) :
    clebschSymPolyEvalMap n z (clebschSymPure n w) = (w 0 * z 0 + w 1 * z 1) ^ n := by
  rw [clebschSymPolyEvalMap_apply, add_comm (w 0 * z 0) (w 1 * z 1), add_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun m =>
    (w 1 * z 1) ^ m * (w 0 * z 0) ^ (n - m) * (Nat.choose n m : R)) (n + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [clebschSymPure_apply, mul_pow]
  ring

/-- Clebsch-Gordan alternating binomial bilinear contraction
$\langle -, - \rangle_j : \mathrm{Sym}^j(R^2) \times \mathrm{Sym}^j(R^2) \to R$. -/
def clebschSymPair (j : ℕ) : (Fin (j + 1) → R) →ₗ[R] (Fin (j + 1) → R) →ₗ[R] R :=
  LinearMap.mk₂' R R
    (fun u v =>
      ∑ i : Fin (j + 1), (-1 : R) ^ (i : ℕ) * (Nat.choose j (i : ℕ) : R) * u i * v i.rev)
    (fun u₁ u₂ v => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply]
      ring)
    (fun c u v => by
      simp only [smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun u v₁ v₂ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply]
      ring)
    (fun c u v => by
      simp only [smul_eq_mul, Finset.mul_sum, Pi.smul_apply]
      refine Finset.sum_congr rfl fun i _ => by ring)

@[scoped simp]
theorem clebschSymPair_apply (j : ℕ) (u v : Fin (j + 1) → R) :
    clebschSymPair j u v =
      ∑ i : Fin (j + 1), (-1 : R) ^ (i : ℕ) * (Nat.choose j (i : ℕ) : R) * u i * v i.rev := rfl

/-- On pure symmetric tensors $w_1^{[j]}$ and $w_2^{[j]}$, the Clebsch-Gordan contraction equals
the $j$-th power of the $2 \times 2$ determinant $\det [w_1 \mid w_2]$. -/
theorem clebschSymPair_pure (j : ℕ) (w₁ w₂ : Fin 2 → R) :
    clebschSymPair j (clebschSymPure j w₁) (clebschSymPure j w₂) =
      (Matrix.of ![![w₁ 0, w₂ 0], ![w₁ 1, w₂ 1]]).det ^ j := by
  rw [clebschSymPair_apply, Matrix.det_fin_two_of]
  have hexp : w₁ 0 * w₂ 1 - w₂ 0 * w₁ 1 = -(w₁ 1 * w₂ 0) + w₁ 0 * w₂ 1 := by ring
  rw [hexp, add_pow]
  rw [← Fin.sum_univ_eq_sum_range (fun m =>
    (-(w₁ 1 * w₂ 0)) ^ m * (w₁ 0 * w₂ 1) ^ (j - m) * (Nat.choose j m : R)) (j + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) ≤ j := Nat.le_of_lt_succ i.isLt
  have hrev : (i.rev : ℕ) = j - (i : ℕ) := by
    rw [Fin.val_rev]
    omega
  have hsub : j - (j - (i : ℕ)) = (i : ℕ) := Nat.sub_sub_self hi
  simp only [clebschSymPure_apply, hrev]
  rw [hsub, neg_eq_neg_one_mul (w₁ 1 * w₂ 0), mul_pow, mul_pow, mul_pow]
  ring

/-- Graded-commutativity of the Clebsch-Gordan pairing: symmetric for even $j$ and alternating
for odd $j$, satisfying $\langle v, u \rangle_j = (-1)^j \langle u, v \rangle_j$. -/
theorem clebschSymPair_swap (j : ℕ) (u v : Fin (j + 1) → R) :
    clebschSymPair j v u = (-1 : R) ^ j * clebschSymPair j u v := by
  rw [clebschSymPair_apply, clebschSymPair_apply, Finset.mul_sum]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hi : (i : ℕ) ≤ j := Nat.le_of_lt_succ i.isLt
  have hrev : (i.rev : ℕ) = j - (i : ℕ) := by
    rw [Fin.val_rev]
    omega
  have hchoose : Nat.choose j (i.rev : ℕ) = Nat.choose j (i : ℕ) := by
    rw [hrev, Nat.choose_symm hi]
  have hsign : (-1 : R) ^ (i.rev : ℕ) = (-1 : R) ^ j * (-1 : R) ^ (i : ℕ) := by
    have hsum : (i.rev : ℕ) + (i : ℕ) = j := by omega
    calc
      (-1 : R) ^ (i.rev : ℕ)
          = (-1 : R) ^ (i.rev : ℕ) * ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ)) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : R) ^ ((i.rev : ℕ) + (i : ℕ)) * (-1 : R) ^ (i : ℕ) := by
            rw [← mul_assoc, ← pow_add]
      _ = (-1 : R) ^ j * (-1 : R) ^ (i : ℕ) := by rw [hsum]
  rw [hchoose, hsign]
  ring

/-- Concrete linear action of $2 \times 2$ matrices $g \in M_2(R)$ on the symmetric power
$\mathrm{Sym}^n(R^2)$ in divided-power coordinates. -/
def clebschSymAct (n : ℕ) (g : Matrix (Fin 2) (Fin 2) R) :
    (Fin (n + 1) → R) →ₗ[R] (Fin (n + 1) → R) where
  toFun u i :=
    ∑ p ∈ Finset.range (n - (i : ℕ) + 1),
      ∑ q ∈ Finset.range ((i : ℕ) + 1),
        if h : p + q < n + 1 then
          (Nat.choose (n - (i : ℕ)) p : R) * (Nat.choose (i : ℕ) q : R) *
            g 0 0 ^ (n - (i : ℕ) - p) * g 0 1 ^ p *
            g 1 0 ^ ((i : ℕ) - q) * g 1 1 ^ q * u ⟨p + q, h⟩
        else 0
  map_add' u₁ u₂ := by
    ext i
    rw [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · simp only [Pi.add_apply]
      ring
    · ring
  map_smul' c u := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    split_ifs with h
    · ring
    · ring

/-- Compatibility of `clebschSymAct` with pure symmetric powers: acting by $g \in M_2(R)$ on
$w^{[n]}$ produces $(g w)^{[n]}$. -/
theorem clebschSymAct_pure (n : ℕ) (g : Matrix (Fin 2) (Fin 2) R) (w : Fin 2 → R) :
    clebschSymAct n g (clebschSymPure n w) = clebschSymPure n (g.mulVec w) := by
  ext i
  have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
  have hmul0 : g.mulVec w 0 = g 0 1 * w 1 + g 0 0 * w 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hmul1 : g.mulVec w 1 = g 1 1 * w 1 + g 1 0 * w 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [clebschSymPure_apply, hmul0, hmul1, add_pow, add_pow, Finset.sum_mul_sum]
  simp only [clebschSymAct, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun p hp => ?_
  refine Finset.sum_congr rfl fun q hq => ?_
  have hp_le : p ≤ n - (i : ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  have hq_le : q ≤ (i : ℕ) := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
  have hpq : p + q < n + 1 := by omega
  rw [dite_eq_left hpq]
  simp only [clebschSymPure_apply, mul_pow]
  have hexp0 : (n - (i : ℕ) - p) + ((i : ℕ) - q) = n - (p + q) := by omega
  calc
    (Nat.choose (n - (i : ℕ)) p : R) * (Nat.choose (i : ℕ) q : R) *
        g 0 0 ^ (n - (i : ℕ) - p) * g 0 1 ^ p * g 1 0 ^ ((i : ℕ) - q) * g 1 1 ^ q *
        (w 0 ^ (n - (p + q)) * w 1 ^ (p + q))
        = (Nat.choose (n - (i : ℕ)) p : R) * (Nat.choose (i : ℕ) q : R) *
            g 0 0 ^ (n - (i : ℕ) - p) * g 0 1 ^ p * g 1 0 ^ ((i : ℕ) - q) * g 1 1 ^ q *
            (w 0 ^ ((n - (i : ℕ) - p) + ((i : ℕ) - q)) * w 1 ^ (p + q)) := by rw [hexp0]
    _ = (Nat.choose (n - (i : ℕ)) p : R) * (Nat.choose (i : ℕ) q : R) *
            g 0 0 ^ (n - (i : ℕ) - p) * g 0 1 ^ p * g 1 0 ^ ((i : ℕ) - q) * g 1 1 ^ q *
            ((w 0 ^ (n - (i : ℕ) - p) * w 0 ^ ((i : ℕ) - q)) * (w 1 ^ p * w 1 ^ q)) := by
          rw [pow_add, pow_add]
    _ = g 0 1 ^ p * w 1 ^ p * (g 0 0 ^ (n - (i : ℕ) - p) * w 0 ^ (n - (i : ℕ) - p)) *
          (Nat.choose (n - (i : ℕ)) p : R) *
          (g 1 1 ^ q * w 1 ^ q * (g 1 0 ^ ((i : ℕ) - q) * w 0 ^ ((i : ℕ) - q)) *
            (Nat.choose (i : ℕ) q : R)) := by ring

end CommRing

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

private theorem poly_coeff_zero_of_eval_zero {n : ℕ} (c : Fin (n + 1) → K)
    (hc : ∀ t : K, ∑ i : Fin (n + 1), c i * t ^ (i : ℕ) = 0) :
    c = 0 := by
  classical
  let p : Polynomial K := ∑ i : Fin (n + 1), Polynomial.monomial (i : ℕ) (c i)
  have heval_sum : ∀ (s : Finset (Fin (n + 1))) (t : K),
      (∑ i ∈ s, Polynomial.monomial (i : ℕ) (c i)).eval t =
        ∑ i ∈ s, c i * t ^ (i : ℕ) := by
    intro s t
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add,
        Polynomial.eval_monomial, ih]
  have hp_eval : ∀ t : K, p.eval t = 0 := fun t => (heval_sum Finset.univ t).trans (hc t)
  have hp_deg : p.natDegree ≤ n :=
    Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ =>
      (Polynomial.natDegree_monomial_le (c i)).trans (Nat.le_of_lt_succ i.isLt)
  have hp_zero : p = 0 := by
    by_contra hp_ne
    have hcard : ((Finset.range (n + 1)).image (fun m : ℕ => (m : K))).card = n + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hsub : (Finset.range (n + 1)).image (fun m : ℕ => (m : K)) ⊆ p.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
      exact hp_eval (m : K)
    have hle1 := Finset.card_le_card hsub
    have hle2 := Multiset.toFinset_card_le p.roots
    have hle3 := Polynomial.card_roots' p
    omega
  have hcoeff_sum : ∀ (s : Finset (Fin (n + 1))) (i : Fin (n + 1)),
      (∑ j ∈ s, Polynomial.monomial (j : ℕ) (c j)).coeff (i : ℕ) =
        ∑ j ∈ s, (Polynomial.monomial (j : ℕ) (c j)).coeff (i : ℕ) := by
    intro s i
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  ext i
  have hci : p.coeff (i : ℕ) = 0 := by rw [hp_zero, Polynomial.coeff_zero]
  rw [show p = ∑ j : Fin (n + 1), Polynomial.monomial (j : ℕ) (c j) from rfl,
    hcoeff_sum Finset.univ i, Finset.sum_eq_single i] at hci
  · simpa [Polynomial.coeff_monomial, Finsupp.single_apply] using hci
  · intro b _ hbi
    have hval : (b : ℕ) ≠ (i : ℕ) := fun h => hbi (Fin.ext h)
    rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · omega
    · rfl
  · intro hi_abs
    exact False.elim (hi_abs (Finset.mem_univ i))

/-- Any linear functional on $\mathrm{Sym}^n(K^2)$ over a characteristic-zero field $K$ that
vanishes on all pure symmetric powers $w^{[n]}$ is identically zero. -/
theorem clebschSymSpan_eq_zero_of_pure {n : ℕ} (L : (Fin (n + 1) → K) →ₗ[K] K)
    (hL : ∀ w : Fin 2 → K, L (clebschSymPure n w) = 0) :
    L = 0 := by
  have hsingle : ∀ (v : Fin (n + 1) → K),
      v = ∑ i : Fin (n + 1), v i • Pi.single i (1 : K) := by
    intro v
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      rw [Pi.single_eq_of_ne hbj.symm, mul_zero]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  have hc : (fun i : Fin (n + 1) => L (Pi.single i 1)) = 0 := by
    apply poly_coeff_zero_of_eval_zero
    intro t
    have hpure : clebschSymPure n ![1, t] =
        ∑ i : Fin (n + 1), t ^ (i : ℕ) • Pi.single i (1 : K) := by
      simpa [clebschSymPure_apply] using hsingle (clebschSymPure n ![1, t])
    have h0 : L (clebschSymPure n ![1, t]) = 0 := hL ![1, t]
    rw [hpure, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  refine LinearMap.ext fun u => ?_
  rw [LinearMap.zero_apply, hsingle u, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, congr_fun hc i, Pi.zero_apply, smul_zero]

private theorem clebschSymBilin_eq_zero_of_pure {m n : ℕ}
    (B : (Fin (m + 1) → K) →ₗ[K] (Fin (n + 1) → K) →ₗ[K] K)
    (hB : ∀ (w₁ w₂ : Fin 2 → K), B (clebschSymPure m w₁) (clebschSymPure n w₂) = 0) :
    B = 0 := by
  refine LinearMap.ext₂ fun u v => ?_
  have hpure_right : ∀ w₂ : Fin 2 → K, B u (clebschSymPure n w₂) = 0 := by
    intro w₂
    have hL₁ : B.flip (clebschSymPure n w₂) = 0 :=
      clebschSymSpan_eq_zero_of_pure _ fun w₁ => hB w₁ w₂
    exact LinearMap.congr_fun hL₁ u
  have hL₂ : B u = 0 := clebschSymSpan_eq_zero_of_pure _ hpure_right
  exact LinearMap.congr_fun hL₂ v

/-- Binomial-weighted polynomial evaluation separates symmetric-power vectors over any
characteristic-zero field $K$. -/
theorem clebschSymPolyEval_inj {n : ℕ} {u₁ u₂ : Fin (n + 1) → K}
    (h : ∀ z : Fin 2 → K, clebschSymPolyEvalMap n z u₁ = clebschSymPolyEvalMap n z u₂) :
    u₁ = u₂ := by
  have hd : (fun i : Fin (n + 1) => (Nat.choose n (i : ℕ) : K) * (u₁ i - u₂ i)) = 0 := by
    apply poly_coeff_zero_of_eval_zero
    intro t
    have ht := sub_eq_zero.mpr (h ![1, t])
    rw [← map_sub, clebschSymPolyEvalMap_apply] at ht
    rw [← ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_pow, mul_one]
  ext i
  have hdi : (Nat.choose n (i : ℕ) : K) * (u₁ i - u₂ i) = 0 := congr_fun hd i
  have hpos : 0 < Nat.choose n (i : ℕ) := Nat.choose_pos (Nat.le_of_lt_succ i.isLt)
  have hne : (Nat.choose n (i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdi).resolve_left hne)

/-- Contragredient intertwining between `clebschSymAct` and transposed covector evaluation. -/
theorem clebschSymPolyEval_act (n : ℕ) (g : Matrix (Fin 2) (Fin 2) K)
    (u : Fin (n + 1) → K) (z : Fin 2 → K) :
    clebschSymPolyEvalMap n z (clebschSymAct n g u) =
      clebschSymPolyEvalMap n (g.transpose.mulVec z) u := by
  let D : (Fin (n + 1) → K) →ₗ[K] K :=
    (clebschSymPolyEvalMap n z).comp (clebschSymAct n g) -
      clebschSymPolyEvalMap n (g.transpose.mulVec z)
  have hD : D = 0 := by
    apply clebschSymSpan_eq_zero_of_pure
    intro w
    simp only [D, LinearMap.sub_apply, LinearMap.comp_apply, clebschSymAct_pure,
      clebschSymPolyEval_pure, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply]
    ring
  exact sub_eq_zero.mp (LinearMap.congr_fun hD u)

/-- Identity matrix acts trivially on $\mathrm{Sym}^n(K^2)$. -/
@[scoped simp]
theorem clebschSymAct_one (n : ℕ) (u : Fin (n + 1) → K) :
    clebschSymAct n (1 : Matrix (Fin 2) (Fin 2) K) u = u := by
  apply clebschSymPolyEval_inj
  intro z
  rw [clebschSymPolyEval_act, Matrix.transpose_one, Matrix.one_mulVec]

/-- Multiplicative representation law `clebschSymAct n (g₁ * g₂) = clebschSymAct n g₁ ∘
clebschSymAct n g₂` on $\mathrm{Sym}^n(K^2)$. -/
theorem clebschSymAct_mul (n : ℕ) (g₁ g₂ : Matrix (Fin 2) (Fin 2) K)
    (u : Fin (n + 1) → K) :
    clebschSymAct n (g₁ * g₂) u = clebschSymAct n g₁ (clebschSymAct n g₂ u) := by
  apply clebschSymPolyEval_inj
  intro z
  rw [clebschSymPolyEval_act, clebschSymPolyEval_act, clebschSymPolyEval_act,
    Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- Full $\mathrm{GL}_2$ / $M_2(K)$ determinant-weight equivariance of the Clebsch-Gordan
contraction: $\langle g \cdot u, g \cdot v \rangle_j = (\det g)^j \langle u, v \rangle_j$. -/
theorem clebschSymPair_act (j : ℕ) (g : Matrix (Fin 2) (Fin 2) K)
    (u v : Fin (j + 1) → K) :
    clebschSymPair j (clebschSymAct j g u) (clebschSymAct j g v) =
      g.det ^ j * clebschSymPair j u v := by
  let B : (Fin (j + 1) → K) →ₗ[K] (Fin (j + 1) → K) →ₗ[K] K :=
    (((clebschSymPair j).flip.comp (clebschSymAct j g)).flip.comp (clebschSymAct j g)) -
      g.det ^ j • clebschSymPair j
  have hB : B = 0 := by
    apply clebschSymBilin_eq_zero_of_pure
    intro w₁ w₂
    simp only [B, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      LinearMap.smul_apply, smul_eq_mul, clebschSymAct_pure, clebschSymPair_pure]
    have hdet :
        (Matrix.of ![![(g.mulVec w₁) 0, (g.mulVec w₂) 0],
          ![(g.mulVec w₁) 1, (g.mulVec w₂) 1]]).det =
          g.det * (Matrix.of ![![w₁ 0, w₂ 0], ![w₁ 1, w₂ 1]]).det := by
      rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of, Matrix.det_fin_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hdet, mul_pow, sub_self]
  exact sub_eq_zero.mp (LinearMap.congr_fun₂ hB u v)

/-- Special linear $\mathrm{SL}_2(K)$-invariance of the Clebsch-Gordan pairing. -/
theorem clebschSymPair_sl2_invariant (j : ℕ) (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (u v : Fin (j + 1) → K) :
    clebschSymPair j (clebschSymAct j g.1 u) (clebschSymAct j g.1 v) =
      clebschSymPair j u v := by
  rw [clebschSymPair_act, g.2, one_pow, one_mul]

/-- Adjugate transposition law $\langle g \cdot u, v \rangle_j = \langle u, g^{\mathrm{adj}}
\cdot v \rangle_j$ on $\mathrm{Sym}^j(K^2)$ for arbitrary $2 \times 2$ matrices $g \in M_2(K)$,
including non-unimodular Hecke coset matrices of determinant $p$. -/
theorem clebschSymPair_adjugate (j : ℕ) (g : Matrix (Fin 2) (Fin 2) K)
    (u v : Fin (j + 1) → K) :
    clebschSymPair j (clebschSymAct j g u) v =
      clebschSymPair j u (clebschSymAct j g.adjugate v) := by
  let B : (Fin (j + 1) → K) →ₗ[K] (Fin (j + 1) → K) →ₗ[K] K :=
    (clebschSymPair j).comp (clebschSymAct j g) -
      ((clebschSymPair j).flip.comp (clebschSymAct j g.adjugate)).flip
  have hB : B = 0 := by
    apply clebschSymBilin_eq_zero_of_pure
    intro w₁ w₂
    simp only [B, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.flip_apply,
      clebschSymAct_pure, clebschSymPair_pure]
    have hadj :
        (Matrix.of ![![(g.mulVec w₁) 0, w₂ 0], ![(g.mulVec w₁) 1, w₂ 1]]).det =
          (Matrix.of ![![w₁ 0, (g.adjugate.mulVec w₂) 0],
            ![w₁ 1, (g.adjugate.mulVec w₂) 1]]).det := by
      rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of, Matrix.adjugate_fin_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hadj, sub_self]
  exact sub_eq_zero.mp (LinearMap.congr_fun₂ hB u v)

/-- Left non-degeneracy of the Clebsch-Gordan pairing over a characteristic-zero field $K$. -/
theorem clebschSymPair_nondegenerate_left {j : ℕ} {u : Fin (j + 1) → K}
    (hu : ∀ v : Fin (j + 1) → K, clebschSymPair j u v = 0) :
    u = 0 := by
  ext m
  have hm := hu (Pi.single m.rev 1)
  rw [clebschSymPair_apply, Finset.sum_eq_single m] at hm
  · simp only [Pi.single_eq_same, mul_one] at hm
    have hsign : (-1 : K) ^ (m : ℕ) ≠ 0 := pow_ne_zero (m : ℕ) (by norm_num)
    have hchoose : (Nat.choose j (m : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_of_lt_succ m.isLt)))
    have hcoef : (-1 : K) ^ (m : ℕ) * (Nat.choose j (m : ℕ) : K) ≠ 0 :=
      mul_ne_zero hsign hchoose
    exact (mul_eq_zero.mp hm).resolve_left hcoef
  · intro i _ him
    have hrev : i.rev ≠ m.rev := fun h => him (Fin.rev_injective h)
    rw [Pi.single_eq_of_ne hrev, mul_zero]
  · intro hm_abs
    exact False.elim (hm_abs (Finset.mem_univ m))

/-- Right non-degeneracy of the Clebsch-Gordan pairing over a characteristic-zero field $K$. -/
theorem clebschSymPair_nondegenerate_right {j : ℕ} {v : Fin (j + 1) → K}
    (hv : ∀ u : Fin (j + 1) → K, clebschSymPair j u v = 0) :
    v = 0 := by
  apply clebschSymPair_nondegenerate_left
  intro u
  rw [clebschSymPair_swap, hv u, mul_zero]

/-- Degree-$d$ binomial-normalized Cauchy bilinear contraction
$\mathrm{Sym}^{r_1}(K^2) \times \mathrm{Sym}^{r_2}(K^2) \to \mathrm{Sym}^d(K^2)$. -/
def clebschSymGenCup (d r₁ r₂ : ℕ) :
    (Fin (r₁ + 1) → K) →ₗ[K] (Fin (r₂ + 1) → K) →ₗ[K] (Fin (d + 1) → K) :=
  LinearMap.mk₂' K K
    (fun u v m =>
      (Nat.choose d (m : ℕ) : K)⁻¹ *
        ∑ i : Fin (r₁ + 1), ∑ j : Fin (r₂ + 1),
          if (i : ℕ) + (j : ℕ) = (m : ℕ) then
            (Nat.choose r₁ (i : ℕ) : K) * (Nat.choose r₂ (j : ℕ) : K) * u i * v j
          else 0)
    (fun u₁ u₂ v => by
      ext m
      simp only [Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      all_goals ring)
    (fun c u v => by
      ext m
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      all_goals ring)
    (fun u v₁ v₂ => by
      ext m
      simp only [Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      all_goals ring)
    (fun c u v => by
      ext m
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      all_goals ring)

@[scoped simp]
theorem clebschSymGenCup_apply (d r₁ r₂ : ℕ) (u : Fin (r₁ + 1) → K)
    (v : Fin (r₂ + 1) → K) (m : Fin (d + 1)) :
    clebschSymGenCup d r₁ r₂ u v m =
      (Nat.choose d (m : ℕ) : K)⁻¹ *
        ∑ i : Fin (r₁ + 1), ∑ j : Fin (r₂ + 1),
          if (i : ℕ) + (j : ℕ) = (m : ℕ) then
            (Nat.choose r₁ (i : ℕ) : K) * (Nat.choose r₂ (j : ℕ) : K) * u i * v j
          else 0 := rfl

/-- Normalized $\mathrm{GL}_2(K)$-equivariant Clebsch-Gordan symmetric cup product
$\mathrm{Sym}^{r_1}(K^2) \times \mathrm{Sym}^{r_2}(K^2) \to \mathrm{Sym}^{r_1 + r_2}(K^2)$. -/
def clebschSymNormCup (r₁ r₂ : ℕ) :
    (Fin (r₁ + 1) → K) →ₗ[K] (Fin (r₂ + 1) → K) →ₗ[K] (Fin (r₁ + r₂ + 1) → K) :=
  clebschSymGenCup (r₁ + r₂) r₁ r₂

/-- Polynomial evaluation turns `clebschSymNormCup` into ordinary multiplication of homogeneous
forms. -/
theorem clebschSymPolyEval_normCup (r₁ r₂ : ℕ) (u : Fin (r₁ + 1) → K)
    (v : Fin (r₂ + 1) → K) (z : Fin 2 → K) :
    clebschSymPolyEvalMap (r₁ + r₂) z (clebschSymNormCup r₁ r₂ u v) =
      clebschSymPolyEvalMap r₁ z u * clebschSymPolyEvalMap r₂ z v := by
  rw [clebschSymPolyEvalMap_apply, clebschSymPolyEvalMap_apply, clebschSymPolyEvalMap_apply,
    Finset.sum_mul_sum]
  have hcancel : ∀ m : Fin (r₁ + r₂ + 1),
      (Nat.choose (r₁ + r₂) (m : ℕ) : K) * (clebschSymNormCup r₁ r₂ u v m) *
          z 0 ^ (r₁ + r₂ - (m : ℕ)) * z 1 ^ (m : ℕ) =
        ∑ i : Fin (r₁ + 1), ∑ j : Fin (r₂ + 1),
          if (i : ℕ) + (j : ℕ) = (m : ℕ) then
            (Nat.choose r₁ (i : ℕ) : K) * u i * z 0 ^ (r₁ - (i : ℕ)) * z 1 ^ (i : ℕ) *
              ((Nat.choose r₂ (j : ℕ) : K) * v j * z 0 ^ (r₂ - (j : ℕ)) * z 1 ^ (j : ℕ))
          else 0 := by
    intro m
    have hchoose : (Nat.choose (r₁ + r₂) (m : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (Nat.le_of_lt_succ m.isLt)))
    simp only [clebschSymNormCup, clebschSymGenCup_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hchoose, one_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · have hi : (i : ℕ) ≤ r₁ := Nat.le_of_lt_succ i.isLt
      have hj : (j : ℕ) ≤ r₂ := Nat.le_of_lt_succ j.isLt
      have hsub : r₁ + r₂ - (m : ℕ) = (r₁ - (i : ℕ)) + (r₂ - (j : ℕ)) := by omega
      rw [hsub, ← hij, pow_add, pow_add]
      ring
    · ring
  simp_rw [hcancel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij_lt : (i : ℕ) + (j : ℕ) < r₁ + r₂ + 1 := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  rw [Finset.sum_eq_single ⟨(i : ℕ) + (j : ℕ), hij_lt⟩]
  · simp
  · intro m _ hm
    split_ifs with h
    · exact False.elim (hm (Fin.ext h.symm))
    · rfl
  · intro hm_abs
    exact False.elim (hm_abs (Finset.mem_univ _))

/-- Coordinate commutativity of the normalized Clebsch-Gordan symmetric cup product. -/
theorem clebschSymNormCup_comm_coord (r₁ r₂ : ℕ) (u : Fin (r₁ + 1) → K)
    (v : Fin (r₂ + 1) → K) (m : ℕ) (hm₁ : m < r₁ + r₂ + 1) (hm₂ : m < r₂ + r₁ + 1) :
    clebschSymNormCup r₁ r₂ u v ⟨m, hm₁⟩ = clebschSymNormCup r₂ r₁ v u ⟨m, hm₂⟩ := by
  simp only [clebschSymNormCup, clebschSymGenCup_apply]
  have hch : (Nat.choose (r₁ + r₂) m : K)⁻¹ = (Nat.choose (r₂ + r₁) m : K)⁻¹ := by
    rw [Nat.add_comm]
  refine congr_arg₂ (· * ·) hch ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change (if (i : ℕ) + (j : ℕ) = m then _ else 0) = (if (j : ℕ) + (i : ℕ) = m then _ else 0)
  split_ifs
  · ring
  · omega
  · omega
  · rfl

/-- Full $M_2(K)$ / $\mathrm{GL}_2(K)$ equivariance of `clebschSymNormCup`. -/
theorem clebschSymNormCup_act (r₁ r₂ : ℕ) (g : Matrix (Fin 2) (Fin 2) K)
    (u : Fin (r₁ + 1) → K) (v : Fin (r₂ + 1) → K) :
    clebschSymAct (r₁ + r₂) g (clebschSymNormCup r₁ r₂ u v) =
      clebschSymNormCup r₁ r₂ (clebschSymAct r₁ g u) (clebschSymAct r₂ g v) := by
  apply clebschSymPolyEval_inj
  intro z
  rw [clebschSymPolyEval_act, clebschSymPolyEval_normCup, clebschSymPolyEval_normCup,
    clebschSymPolyEval_act, clebschSymPolyEval_act]

/-- Multiplicative factorization of the Clebsch-Gordan determinant pairing on a cup product
against a pure period vector $\eta^{[r_1 + r_2]}$. -/
theorem clebschSymPair_normCup_pure (r₁ r₂ : ℕ) (u : Fin (r₁ + 1) → K)
    (v : Fin (r₂ + 1) → K) (η : Fin 2 → K) :
    clebschSymPair (r₁ + r₂) (clebschSymNormCup r₁ r₂ u v) (clebschSymPure (r₁ + r₂) η) =
      clebschSymPair r₁ u (clebschSymPure r₁ η) *
        clebschSymPair r₂ v (clebschSymPure r₂ η) := by
  have heval : ∀ (n : ℕ) (w : Fin (n + 1) → K),
      clebschSymPair n w (clebschSymPure n η) = clebschSymPolyEvalMap n ![η 1, -η 0] w := by
    intro n w
    rw [clebschSymPair_apply, clebschSymPolyEvalMap_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    have hrev : (i.rev : ℕ) = n - (i : ℕ) := by
      rw [Fin.val_rev]
      omega
    have hsub : n - (n - (i : ℕ)) = (i : ℕ) := Nat.sub_sub_self hi
    simp only [clebschSymPure_apply, hrev, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hsub, neg_eq_neg_one_mul (η 0), mul_pow]
    ring
  rw [heval, heval, heval, clebschSymPolyEval_normCup]

/-- Motivic weight-$k$ split-index Clebsch-Gordan cup map
$\mathrm{Sym}^{r - 1}(K^2) \times \mathrm{Sym}^{k - 1 - r}(K^2) \to \mathrm{Sym}^{k - 2}(K^2)$. -/
def clebschSymWeightCup (k r : ℕ) :
    (Fin (clebschSymLeftIdx r + 1) → K) →ₗ[K]
      (Fin (clebschSymRightIdx k r + 1) → K) →ₗ[K] (Fin (k - 2 + 1) → K) :=
  clebschSymGenCup (k - 2) (clebschSymLeftIdx r) (clebschSymRightIdx k r)

/-- Inside the critical strip $1 \le r \le k - 1$, pairing `clebschSymWeightCup k r u v`
against a pure dual period vector $\eta^{[k - 2]}$ factors as the product of the split
Clebsch-Gordan pairings at degrees $r - 1$ and $k - 1 - r$. -/
theorem clebschSymWeightCup_pair_pure {k r : ℕ} (h : eisenCupCriticalStrip k r)
    (u : Fin (clebschSymLeftIdx r + 1) → K)
    (v : Fin (clebschSymRightIdx k r + 1) → K) (η : Fin 2 → K) :
    clebschSymPair (k - 2) (clebschSymWeightCup k r u v) (clebschSymPure (k - 2) η) =
      clebschSymPair (clebschSymLeftIdx r) u (clebschSymPure (clebschSymLeftIdx r) η) *
        clebschSymPair (clebschSymRightIdx k r) v
          (clebschSymPure (clebschSymRightIdx k r) η) := by
  have hsum : k - 2 = clebschSymLeftIdx r + clebschSymRightIdx k r :=
    (clebschSymSplitSum h).symm
  rw [clebschSymWeightCup]
  revert u v
  rw [hsum]
  intro u v
  exact clebschSymPair_normCup_pure (clebschSymLeftIdx r) (clebschSymRightIdx k r) u v η

end CharZeroField

/-! ### 2. Beilinson-Kato Cup-Product Zeta Elements and Norm Compatibility -/

/-- Kato admissibility for auxiliary smoothing integers $(c, d)$ at levels $(M, N)$. -/
def zetaElemSmoothAdmissible (M N c d : ℕ) : Prop :=
  2 ≤ c ∧ 2 ≤ d ∧ Nat.Coprime c (6 * M) ∧ Nat.Coprime d (6 * N)

/-- Single Eisenstein torsion-smoothing factor $c^2 - c^w \sigma_c$ in a commutative ring $A$. -/
def zetaElemSmoothFactor {A : Type*} [CommRing A] (c w : ℕ) (σc : A) : A :=
  (c : A) ^ 2 - (c : A) ^ w * σc

/-- Kato's double-smoothing prefactor $(c^2 - c^{k - r} \sigma_c)(d^2 - d^r \sigma_d)$. -/
def zetaElemDoubleSmooth {A : Type*} [CommRing A] (k r c d : ℕ) (σc σd : A) : A :=
  zetaElemSmoothFactor c (k - r) σc * zetaElemSmoothFactor d r σd

@[scoped simp]
theorem zetaElemSmoothFactor_apply {A : Type*} [CommRing A] (c w : ℕ) (σc : A) :
    zetaElemSmoothFactor c w σc = (c : A) ^ 2 - (c : A) ^ w * σc := rfl

theorem zetaElemDoubleSmooth_apply {A : Type*} [CommRing A] {k r : ℕ} (hr : r ≤ k)
    (c d : ℕ) (σc σd : A) :
    zetaElemDoubleSmooth k r c d σc σd =
      zetaElemSmoothFactor c (k - r) σc * zetaElemSmoothFactor d r σd := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rfl

/-- Kato's $(c, d) \leftrightarrow (c', d')$ coboundary prefactor commutativity law. -/
theorem zetaElemDoubleSmooth_cocycle {A : Type*} [CommRing A]
    {k r : ℕ} (hr : r ≤ k) (c d c' d' : ℕ) (σc σd σc' σd' z : A) :
    zetaElemDoubleSmooth k r c' d' σc' σd' * (zetaElemDoubleSmooth k r c d σc σd * z) =
      zetaElemDoubleSmooth k r c d σc σd * (zetaElemDoubleSmooth k r c' d' σc' σd' * z) := by
  rw [zetaElemDoubleSmooth_apply hr, zetaElemDoubleSmooth_apply hr]
  ring

/-- Weight-reflection symmetry under $r \mapsto k - r$ and $(c, \sigma_c) \leftrightarrow
(d, \sigma_d)$ when $r \le k$. -/
theorem zetaElemDoubleSmooth_reflect {A : Type*} [CommRing A]
    {k r : ℕ} (hr : r ≤ k) (c d : ℕ) (σc σd : A) :
    zetaElemDoubleSmooth k (k - r) d c σd σc = zetaElemDoubleSmooth k r c d σc σd := by
  rw [zetaElemDoubleSmooth_apply (Nat.sub_le k r), zetaElemDoubleSmooth_apply hr]
  simp only [zetaElemSmoothFactor_apply, Nat.sub_sub_self hr]
  ring

/-- Local $(c, d)$-smoothed Beilinson-Kato Eisenstein cup section on $Y(M, N)$. -/
def zetaElemLocalCup {K : Type*} [Field K] [CharZero K]
    (k r c d : ℕ) (σc σd : K) (v₁ v₂ : Fin 2 → K) : Fin (k - 2 + 1) → K :=
  zetaElemDoubleSmooth k r c d σc σd • clebschSymWeightCup k r
    (clebschSymPure (clebschSymLeftIdx r) v₁) (clebschSymPure (clebschSymRightIdx k r) v₂)

/-- Trace pushforward of the smoothed cup section along $Y(M, N) \to Y_1(N)$. -/
def pushfwdZetaY1N {K : Type*} [Field K] [CharZero K]
    (k r M c d : ℕ) (σc σd : K) (fiberVec : ℕ → Fin 2 → K) (baseVec : Fin 2 → K) :
    Fin (k - 2 + 1) → K :=
  ∑ a ∈ Finset.range M, zetaElemLocalCup k r c d σc σd (fiberVec a) baseVec

/-- Projection formula for `pushfwdZetaY1N` along $Y(M, N) \to Y_1(N)$. -/
theorem pushfwdZetaY1N_projection {K : Type*} [Field K] [CharZero K]
    {k r : ℕ} (h : eisenCupCriticalStrip k r) (M c d : ℕ) (σc σd : K)
    (fiberVec : ℕ → Fin 2 → K) (baseVec : Fin 2 → K) :
    pushfwdZetaY1N k r M c d σc σd fiberVec baseVec =
      zetaElemDoubleSmooth k r c d σc σd • clebschSymWeightCup k r
        (∑ a ∈ Finset.range M, clebschSymPure (clebschSymLeftIdx r) (fiberVec a))
        (clebschSymPure (clebschSymRightIdx k r) baseVec) := by
  have hr : r ≤ k := Nat.le_trans h.2.2 (Nat.sub_le k 1)
  simp only [pushfwdZetaY1N, zetaElemLocalCup, ← Finset.smul_sum,
    zetaElemDoubleSmooth_apply hr]
  congr 1
  let F : (Fin (clebschSymLeftIdx r + 1) → K) →ₗ[K] (Fin (k - 2 + 1) → K) :=
    (clebschSymWeightCup k r).flip (clebschSymPure (clebschSymRightIdx k r) baseVec)
  exact (map_sum F (fun a => clebschSymPure (clebschSymLeftIdx r) (fiberVec a))
    (Finset.range M)).symm

/-- Local Hecke Euler polynomial $1 - a_p X + \varepsilon(p) p^{k - 1} X^2 \in R[X]$. -/
noncomputable def zetaElemEulerPoly {R : Type*} [CommRing R] {N : ℕ}
    (ε : DirichletCharacter R N) (k p : ℕ) (ap : R) : Polynomial R :=
  1 - Polynomial.C ap * Polynomial.X +
    Polynomial.C (ε (p : ZMod N) * (p : R) ^ (k - 1)) * Polynomial.X ^ 2

/-- Ramified Euler-factor reduction to $1 - a_p X$ whenever $1 \le k$, $2 \le p$, and $p \mid N$. -/
theorem zetaElemEulerPoly_ramified {R : Type*} [CommRing R] {N k p : ℕ}
    (ε : DirichletCharacter R N) (ap : R) (hk : 1 ≤ k) (hp : 2 ≤ p) (hpN : p ∣ N) :
    zetaElemEulerPoly ε k p ap = 1 - Polynomial.C ap * Polynomial.X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hncop : ¬ p.Coprime N := fun hcop => by
    have hle1 : p ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcop ▸ Nat.dvd_gcd dvd_rfl hpN)
    omega
  have hzero : ε (p : ZMod N) = 0 :=
    MulChar.map_nonunit ε (mt (ZMod.isUnit_iff_coprime p N).mp hncop)
  simp only [zetaElemEulerPoly, hzero, zero_mul, map_zero, zero_mul, add_zero]

/-- Tame quadratic Hecke norm factor evaluation at $\ell^{-r} \sigma_\ell^{-1}$ (Kato Thm. 9.7). -/
theorem zetaElemTameEulerEval {K : Type*} [Field K] [CharZero K] {N ℓ k r : ℕ}
    (ε : DirichletCharacter K N) (aℓ : K) (σℓ : Kˣ) (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    (zetaElemEulerPoly ε k ℓ aℓ).eval ((ℓ : K) ^ (-(r : ℤ)) * ((σℓ⁻¹ : Kˣ) : K)) =
      1 - aℓ * (ℓ : K) ^ (-(r : ℤ)) * ((σℓ⁻¹ : Kˣ) : K) +
        ε (ℓ : ZMod N) * (ℓ : K) ^ ((k : ℤ) - 1 - 2 * (r : ℤ)) * ((σℓ⁻¹ : Kˣ) : K) ^ 2 := by
  have hℓne : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [zetaElemEulerPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  have hpow : (ℓ : K) ^ (k - 1) * ((ℓ : K) ^ (-(r : ℤ))) ^ 2 =
      (ℓ : K) ^ ((k : ℤ) - 1 - 2 * (r : ℤ)) := by
    rw [← zpow_natCast (ℓ : K) (k - 1), Int.ofNat_sub hk, sq, ← mul_assoc,
      ← zpow_add₀ hℓne, ← zpow_add₀ hℓne]
    congr 1
    omega
  rw [mul_pow, mul_assoc (ε (ℓ : ZMod N)), ← mul_assoc ((ℓ : K) ^ (k - 1)), hpow]
  ring

end PaperLib.NumberTheory.EulerSystems.EisensteinCup
