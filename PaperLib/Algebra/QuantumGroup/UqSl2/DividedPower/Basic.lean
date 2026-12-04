/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqSl2.Symmetry.Algebra
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.QuantumGroups.UqSl2.Commutator

/-!
# Cartan Binomial Elements, Root Divided Powers, and Kac's Commutation Formula

This module develops Cartan quantum braces, Cartan falling products, Cartan binomial elements, and
root divided powers in `TauCeti.UqSl2 q`, together with their pairwise commutativity, generator
shift rules, Pascal brace relations, single-power commutators, weight-space evaluations, and Kac's
higher-power commutation formula.

## Main declarations

* `TauCeti.UqSl2.cartanBrace`, `TauCeti.UqSl2.cartanFalling`, `TauCeti.UqSl2.cartanBinomial`,
  `TauCeti.UqSl2.eDividedPower`, `TauCeti.UqSl2.fDividedPower`: Cartan quantum braces $[K ; c]_q$,
  falling Cartan products $\Pi(K ; c, t)$, Cartan binomial elements
  $\begin{bmatrix} K ; c \\ t \end{bmatrix}_q$, and Lusztig root divided powers $E^{(n)}, F^{(n)}$.
* `TauCeti.UqSl2.commute_cartanBrace`, `TauCeti.UqSl2.commute_cartanFalling`,
  `TauCeti.UqSl2.commute_cartanBinomial`: pairwise commutativity of Cartan braces, falling
  products, and Cartan binomial elements.
* `TauCeti.UqSl2.cartanBrace_mul_e`, `TauCeti.UqSl2.e_mul_cartanBrace`,
  `TauCeti.UqSl2.cartanBrace_mul_f`, `TauCeti.UqSl2.f_mul_cartanBrace`,
  `TauCeti.UqSl2.cartanFalling_mul_e`, `TauCeti.UqSl2.e_mul_cartanFalling`,
  `TauCeti.UqSl2.cartanFalling_mul_f`, `TauCeti.UqSl2.f_mul_cartanFalling`,
  `TauCeti.UqSl2.cartanBinomial_mul_e`, `TauCeti.UqSl2.e_mul_cartanBinomial`,
  `TauCeti.UqSl2.cartanBinomial_mul_f`, `TauCeti.UqSl2.f_mul_cartanBinomial`: generator shift rules.
* `TauCeti.UqSl2.quantumBinomial_smul_cartanBrace_add`,
  `TauCeti.UqSl2.quantumBinomial_smul_cartanFalling_add`: symmetric Gaussian Pascal brace and
  falling-product relations.
* `TauCeti.UqSl2.e_mul_f_pow_eq_cartanBrace`, `TauCeti.UqSl2.f_pow_mul_e_eq_cartanBrace`,
  `TauCeti.UqSl2.f_mul_e_pow_eq_cartanBrace`, `TauCeti.UqSl2.e_pow_mul_f_eq_cartanBrace`,
  `TauCeti.UqSl2.cartanBrace_smul_of_mem_weightSpace`,
  `TauCeti.UqSl2.cartanFalling_smul_of_mem_weightSpace`,
  `TauCeti.UqSl2.cartanBinomial_smul_of_mem_weightSpace`: single-power commutators and weight-space
  evaluations.
* `TauCeti.UqSl2.e_pow_mul_f_pow_range_left`, `TauCeti.UqSl2.e_pow_mul_f_pow`: Kac's higher-power
  commutator formula for $E^m F^n$ when $q - q^{-1} \ne 0$.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace TauCeti.UqSl2

/-! ### 1. Cartan braces, falling products, Cartan binomials, and root divided powers -/

section Definitions

/-- The Cartan quantum brace $[K ; c]_q = (q - q^{-1})^{-1} (q^c K - q^{-c} K^{-1})$ of integer
shift $c \in \mathbb{Z}$ in `UqSl2 q`. -/
def cartanBrace (q : ℂ) (c : ℤ) : UqSl2 q :=
  (q - q⁻¹)⁻¹ • (q ^ c • k q - q ^ (-c) • kInv q)

/-- Defining formula for `TauCeti.UqSl2.cartanBrace`. -/
theorem cartanBrace_def (q : ℂ) (c : ℤ) :
    cartanBrace q c = (q - q⁻¹)⁻¹ • (q ^ c • k q - q ^ (-c) • kInv q) :=
  rfl

/-- At shift $0$, the Cartan quantum brace $[K ; 0]_q$ equals the commutator $E F - F E$. -/
@[simp, grind =]
theorem cartanBrace_zero (q : ℂ) :
    cartanBrace q 0 = e q * f q - f q * e q := by
  simp [cartanBrace_def, e_mul_f_sub_f_mul_e]

/-- The Chevalley involution sends $[K ; c]_q$ to $-[K ; -c]_q$. -/
@[simp, grind =]
theorem chevalley_cartanBrace (q : ℂ) (c : ℤ) :
    chevalley q (cartanBrace q c) = -cartanBrace q (-c) := by
  rw [cartanBrace_def, cartanBrace_def, map_smul, map_sub, map_smul, map_smul,
    chevalley_k, chevalley_kInv, neg_neg, ← smul_neg, neg_sub]

/-- All Cartan quantum braces $[K ; c]_q$ and $[K ; d]_q$ commute pairwise in `UqSl2 q`. -/
theorem commute_cartanBrace (q : ℂ) (c d : ℤ) :
    Commute (cartanBrace q c) (cartanBrace q d) := by
  have hk : Commute (k q) (kInv q) := by simpa using (kUnit q).commute_coe_inv
  have h1 : Commute (q ^ c • k q) (q ^ d • k q) :=
    (Commute.refl (k q)).smul_left _ |>.smul_right _
  have h2 : Commute (q ^ c • k q) (q ^ (-d) • kInv q) :=
    hk.smul_left _ |>.smul_right _
  have h3 : Commute (q ^ (-c) • kInv q) (q ^ d • k q) :=
    hk.symm.smul_left _ |>.smul_right _
  have h4 : Commute (q ^ (-c) • kInv q) (q ^ (-d) • kInv q) :=
    (Commute.refl (kInv q)).smul_left _ |>.smul_right _
  exact ((h1.sub_right h2).sub_left (h3.sub_right h4)).smul_left _ |>.smul_right _

/-- The Cartan falling product $\Pi(K ; c, t) = \prod_{s = 0}^{t - 1} [K ; c - s]_q$ of shift
$c \in \mathbb{Z}$ and length $t \in \mathbb{N}$ in `UqSl2 q`. -/
def cartanFalling (q : ℂ) (c : ℤ) (t : ℕ) : UqSl2 q :=
  ((List.range t).map fun s : ℕ ↦ cartanBrace q (c - s)).prod

/-- Defining list-product formula for `TauCeti.UqSl2.cartanFalling`. -/
theorem cartanFalling_def (q : ℂ) (c : ℤ) (t : ℕ) :
    cartanFalling q c t = ((List.range t).map fun s : ℕ ↦ cartanBrace q (c - s)).prod :=
  rfl

/-- The Cartan falling product of length $0$ is $1$. -/
@[simp, grind =]
theorem cartanFalling_zero (q : ℂ) (c : ℤ) :
    cartanFalling q c 0 = 1 := by
  simp [cartanFalling_def]

/-- Right-step recursion $\Pi(K ; c, t + 1) = \Pi(K ; c, t) [K ; c - t]_q$ for
`TauCeti.UqSl2.cartanFalling`. -/
theorem cartanFalling_succ (q : ℂ) (c : ℤ) (t : ℕ) :
    cartanFalling q c (t + 1) = cartanFalling q c t * cartanBrace q (c - t) := by
  simp [cartanFalling_def, List.range_succ]

/-- The Cartan falling product of length $1$ is the single Cartan brace $[K ; c]_q$. -/
@[simp, grind =]
theorem cartanFalling_one (q : ℂ) (c : ℤ) :
    cartanFalling q c 1 = cartanBrace q c := by
  simp [cartanFalling_succ]

/-- Left-factorization identity $[K ; c + 1]_q \Pi(K ; c, t) = \Pi(K ; c + 1, t + 1)$. -/
theorem cartanBrace_mul_cartanFalling (q : ℂ) (c : ℤ) (t : ℕ) :
    cartanBrace q (c + 1) * cartanFalling q c t = cartanFalling q (c + 1) (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cartanFalling_succ, ← mul_assoc, ih, cartanFalling_succ (c := c + 1) (t := t + 1)]
    exact congrArg (cartanFalling q (c + 1) (t + 1) * cartanBrace q ·) (by push_cast; ring)

/-- Representation of `TauCeti.UqSl2.cartanFalling` as a `Finset.noncommProd` over
`Finset.range t`. -/
theorem cartanFalling_eq_noncommProd (q : ℂ) (c : ℤ) (t : ℕ) :
    cartanFalling q c t =
      (Finset.range t).noncommProd (fun s : ℕ ↦ cartanBrace q (c - s))
        (fun _ _ _ _ _ ↦ commute_cartanBrace q _ _) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cartanFalling_succ, ih]
    refine ((Finset.noncommProd_congr Finset.range_add_one (fun _ _ ↦ rfl) _).trans ?_).symm
    exact Finset.noncommProd_insert_of_notMem' (Finset.range t) t
      (fun s : ℕ ↦ cartanBrace q (c - s))
      (fun _ _ _ _ _ ↦ commute_cartanBrace q _ _) Finset.notMem_range_self

/-- The Cartan binomial element
$\begin{bmatrix} K ; c \\ t \end{bmatrix}_q = ([t]_q!)^{-1} \Pi(K ; c, t)$ in `UqSl2 q`. -/
def cartanBinomial (q : ℂ) (c : ℤ) (t : ℕ) : UqSl2 q :=
  (quantumFactorial q t)⁻¹ • cartanFalling q c t

/-- Defining formula for `TauCeti.UqSl2.cartanBinomial`. -/
theorem cartanBinomial_def (q : ℂ) (c : ℤ) (t : ℕ) :
    cartanBinomial q c t = (quantumFactorial q t)⁻¹ • cartanFalling q c t :=
  rfl

/-- The $0$-th Cartan binomial element $\begin{bmatrix} K ; c \\ 0 \end{bmatrix}_q$ is $1$. -/
@[simp, grind =]
theorem cartanBinomial_zero (q : ℂ) (c : ℤ) :
    cartanBinomial q c 0 = 1 := by
  simp [cartanBinomial_def]

/-- Whenever $q - q^{-1} \ne 0$, the first Cartan binomial element
$\begin{bmatrix} K ; c \\ 1 \end{bmatrix}_q$ equals $[K ; c]_q$. -/
@[simp, grind =]
theorem cartanBinomial_one {q : ℂ} (hq : q - q⁻¹ ≠ 0) (c : ℤ) :
    cartanBinomial q c 1 = cartanBrace q c := by
  simp [cartanBinomial_def, quantumInteger_one hq]

/-- Lusztig's raising divided power $E^{(n)} = ([n]_q!)^{-1} E^n$ in `UqSl2 q`. -/
def eDividedPower (q : ℂ) (n : ℕ) : UqSl2 q :=
  (quantumFactorial q n)⁻¹ • e q ^ n

/-- Defining formula for `TauCeti.UqSl2.eDividedPower`. -/
theorem eDividedPower_def (q : ℂ) (n : ℕ) :
    eDividedPower q n = (quantumFactorial q n)⁻¹ • e q ^ n :=
  rfl

/-- The $0$-th raising divided power $E^{(0)}$ is $1$. -/
@[simp, grind =]
theorem eDividedPower_zero (q : ℂ) :
    eDividedPower q 0 = 1 := by
  simp [eDividedPower_def]

/-- Whenever $q - q^{-1} \ne 0$, the first raising divided power $E^{(1)}$ equals $E$. -/
@[simp, grind =]
theorem eDividedPower_one {q : ℂ} (hq : q - q⁻¹ ≠ 0) :
    eDividedPower q 1 = e q := by
  simp [eDividedPower_def, quantumInteger_one hq]

/-- Lusztig's lowering divided power $F^{(n)} = ([n]_q!)^{-1} F^n$ in `UqSl2 q`. -/
def fDividedPower (q : ℂ) (n : ℕ) : UqSl2 q :=
  (quantumFactorial q n)⁻¹ • f q ^ n

/-- Defining formula for `TauCeti.UqSl2.fDividedPower`. -/
theorem fDividedPower_def (q : ℂ) (n : ℕ) :
    fDividedPower q n = (quantumFactorial q n)⁻¹ • f q ^ n :=
  rfl

/-- The $0$-th lowering divided power $F^{(0)}$ is $1$. -/
@[simp, grind =]
theorem fDividedPower_zero (q : ℂ) :
    fDividedPower q 0 = 1 := by
  simp [fDividedPower_def]

/-- Whenever $q - q^{-1} \ne 0$, the first lowering divided power $F^{(1)}$ equals $F$. -/
@[simp, grind =]
theorem fDividedPower_one {q : ℂ} (hq : q - q⁻¹ ≠ 0) :
    fDividedPower q 1 = f q := by
  simp [fDividedPower_def, quantumInteger_one hq]

end Definitions

/-! ### 2. Shift rules, Pascal brace relations, dual commutators, and weight action -/

section CommuteAndShift

/-- Every Cartan quantum brace commutes with every Cartan falling product. -/
theorem commute_cartanBrace_cartanFalling (q : ℂ) (c d : ℤ) (t : ℕ) :
    Commute (cartanBrace q c) (cartanFalling q d t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [cartanFalling_succ]; exact ih.mul_right (commute_cartanBrace q c _)

/-- All Cartan falling products commute pairwise in `UqSl2 q`. -/
theorem commute_cartanFalling (q : ℂ) (c d : ℤ) (s t : ℕ) :
    Commute (cartanFalling q c s) (cartanFalling q d t) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [cartanFalling_succ]
    exact ih.mul_left (commute_cartanBrace_cartanFalling q _ d t)

/-- All Cartan binomial elements commute pairwise in `UqSl2 q`. -/
theorem commute_cartanBinomial (q : ℂ) (c d : ℤ) (s t : ℕ) :
    Commute (cartanBinomial q c s) (cartanBinomial q d t) :=
  (commute_cartanFalling q c d s t).smul_left _ |>.smul_right _

/-- For $q \ne 0$, moving $[K ; c]_q$ past $E$ from left to right shifts $c$ to $c + 2$:
$[K ; c]_q E = E [K ; c + 2]_q$. -/
theorem cartanBrace_mul_e {q : ℂ} (hq : q ≠ 0) (c : ℤ) :
    cartanBrace q c * e q = e q * cartanBrace q (c + 2) := by
  rw [cartanBrace_def, cartanBrace_def, smul_mul_assoc, mul_smul_comm]
  congr 1
  have h1 : q ^ c * q ^ 2 = q ^ (c + 2) := by rw [zpow_add₀ hq, zpow_two, sq]
  have h2 : q ^ (-c) * q⁻¹ ^ 2 = q ^ (-(c + 2)) := by
    rw [show -(c + 2) = -c + -2 by ring, zpow_add₀ hq, zpow_neg q 2, zpow_two, inv_pow, sq]
  rw [sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    k_mul_e, kInv_mul_e, smul_smul, smul_smul, h1, h2]

/-- For $q \ne 0$, moving $E$ past $[K ; c]_q$ shifts $c$ to $c - 2$:
$E [K ; c]_q = [K ; c - 2]_q E$. -/
theorem e_mul_cartanBrace {q : ℂ} (hq : q ≠ 0) (c : ℤ) :
    e q * cartanBrace q c = cartanBrace q (c - 2) * e q := by
  simpa using (cartanBrace_mul_e hq (c - 2)).symm

/-- For $q \ne 0$, moving $[K ; c]_q$ past $F$ from left to right shifts $c$ to $c - 2$:
$[K ; c]_q F = F [K ; c - 2]_q$. -/
theorem cartanBrace_mul_f {q : ℂ} (hq : q ≠ 0) (c : ℤ) :
    cartanBrace q c * f q = f q * cartanBrace q (c - 2) := by
  rw [cartanBrace_def, cartanBrace_def, smul_mul_assoc, mul_smul_comm]
  congr 1
  have h1 : q ^ c * q⁻¹ ^ 2 = q ^ (c - 2) := by
    rw [show c - 2 = c + -2 by ring, zpow_add₀ hq, zpow_neg q 2, zpow_two, inv_pow, sq]
  have h2 : q ^ (-c) * q ^ 2 = q ^ (-(c - 2)) := by
    rw [show -(c - 2) = -c + 2 by ring, zpow_add₀ hq, zpow_two, sq]
  rw [sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    k_mul_f, kInv_mul_f, smul_smul, smul_smul, h1, h2]

/-- For $q \ne 0$, moving $F$ past $[K ; c]_q$ shifts $c$ to $c + 2$:
$F [K ; c]_q = [K ; c + 2]_q F$. -/
theorem f_mul_cartanBrace {q : ℂ} (hq : q ≠ 0) (c : ℤ) :
    f q * cartanBrace q c = cartanBrace q (c + 2) * f q := by
  simpa using (cartanBrace_mul_f hq (c + 2)).symm

/-- For $q \ne 0$, $\Pi(K ; c, t) E = E \Pi(K ; c + 2, t)$. -/
theorem cartanFalling_mul_e {q : ℂ} (hq : q ≠ 0) (c : ℤ) (t : ℕ) :
    cartanFalling q c t * e q = e q * cartanFalling q (c + 2) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cartanFalling_succ, cartanFalling_succ, mul_assoc, cartanBrace_mul_e hq,
      ← mul_assoc, ih, mul_assoc]
    exact congrArg (fun d ↦ e q * (cartanFalling q (c + 2) t * cartanBrace q d)) (by ring)

/-- For $q \ne 0$, $E \Pi(K ; c, t) = \Pi(K ; c - 2, t) E$. -/
theorem e_mul_cartanFalling {q : ℂ} (hq : q ≠ 0) (c : ℤ) (t : ℕ) :
    e q * cartanFalling q c t = cartanFalling q (c - 2) t * e q := by
  simpa using (cartanFalling_mul_e hq (c - 2) t).symm

/-- For $q \ne 0$, $\Pi(K ; c, t) F = F \Pi(K ; c - 2, t)$. -/
theorem cartanFalling_mul_f {q : ℂ} (hq : q ≠ 0) (c : ℤ) (t : ℕ) :
    cartanFalling q c t * f q = f q * cartanFalling q (c - 2) t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cartanFalling_succ, cartanFalling_succ, mul_assoc, cartanBrace_mul_f hq,
      ← mul_assoc, ih, mul_assoc]
    exact congrArg (fun d ↦ f q * (cartanFalling q (c - 2) t * cartanBrace q d)) (by ring)

/-- For $q \ne 0$, $F \Pi(K ; c, t) = \Pi(K ; c + 2, t) F$. -/
theorem f_mul_cartanFalling {q : ℂ} (hq : q ≠ 0) (c : ℤ) (t : ℕ) :
    f q * cartanFalling q c t = cartanFalling q (c + 2) t * f q := by
  simpa using (cartanFalling_mul_f hq (c + 2) t).symm

/-- For $q \ne 0$, moving the Cartan binomial element past $E$ shifts $c$ to $c + 2$:
$\begin{bmatrix} K ; c \\ t \end{bmatrix}_q E =
E \begin{bmatrix} K ; c + 2 \\ t \end{bmatrix}_q$. -/
theorem cartanBinomial_mul_e {q : ℂ} (hq : q ≠ 0) (c : ℤ) (t : ℕ) :
    cartanBinomial q c t * e q = e q * cartanBinomial q (c + 2) t := by
  rw [cartanBinomial_def, cartanBinomial_def, smul_mul_assoc, cartanFalling_mul_e hq, mul_smul_comm]

/-- For $q \ne 0$, moving $E$ past the Cartan binomial element shifts $c$ to $c - 2$:
$E \begin{bmatrix} K ; c \\ t \end{bmatrix}_q =
\begin{bmatrix} K ; c - 2 \\ t \end{bmatrix}_q E$. -/
theorem e_mul_cartanBinomial {q : ℂ} (hq : q ≠ 0) (c : ℤ) (t : ℕ) :
    e q * cartanBinomial q c t = cartanBinomial q (c - 2) t * e q := by
  simpa using (cartanBinomial_mul_e hq (c - 2) t).symm

/-- For $q \ne 0$, moving the Cartan binomial element past $F$ shifts $c$ to $c - 2$:
$\begin{bmatrix} K ; c \\ t \end{bmatrix}_q F =
F \begin{bmatrix} K ; c - 2 \\ t \end{bmatrix}_q$. -/
theorem cartanBinomial_mul_f {q : ℂ} (hq : q ≠ 0) (c : ℤ) (t : ℕ) :
    cartanBinomial q c t * f q = f q * cartanBinomial q (c - 2) t := by
  rw [cartanBinomial_def, cartanBinomial_def, smul_mul_assoc, cartanFalling_mul_f hq, mul_smul_comm]

/-- For $q \ne 0$, moving $F$ past the Cartan binomial element shifts $c$ to $c + 2$:
$F \begin{bmatrix} K ; c \\ t \end{bmatrix}_q =
\begin{bmatrix} K ; c + 2 \\ t \end{bmatrix}_q F$. -/
theorem f_mul_cartanBinomial {q : ℂ} (hq : q ≠ 0) (c : ℤ) (t : ℕ) :
    f q * cartanBinomial q c t = cartanBinomial q (c + 2) t * f q := by
  simpa using (cartanBinomial_mul_f hq (c + 2) t).symm

end CommuteAndShift

section PascalAndSingleCommutators

/-- Pascal brace relation: for $q - q^{-1} \ne 0$, $m, n, j \in \mathbb{N}$ with $1 \le j$, and
$c = 2 j - m - n - 1 \in \mathbb{Z}$,
$\begin{bmatrix} m \\ j \end{bmatrix}_q [K ; c - j]_q +
\begin{bmatrix} m \\ j - 1 \end{bmatrix}_q [K ; j - n]_q =
\begin{bmatrix} m + 1 \\ j \end{bmatrix}_q [K ; c]_q$. -/
theorem quantumBinomial_smul_cartanBrace_add {q : ℂ} (hq : q - q⁻¹ ≠ 0) (m n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    quantumBinomial q m j • cartanBrace q (2 * (j : ℤ) - m - n - 1 - j) +
      quantumBinomial q m (j - 1) • cartanBrace q ((j : ℤ) - n) =
      quantumBinomial q (m + 1) j • cartanBrace q (2 * (j : ℤ) - m - n - 1) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
  set c : ℤ := 2 * ((r + 1 : ℕ) : ℤ) - m - n - 1
  have hc1 : c - (r + 1 : ℕ) = c + -((r : ℤ) + 1) := by push_cast; ring
  have hc2 : ((r + 1 : ℕ) : ℤ) - n = c + ((m : ℤ) - r) := by dsimp [c]; ring
  have hp1 := quantumBinomial_succ_succ_zpow q m r
  have hp2 : quantumBinomial q (m + 1) (r + 1) =
      q ^ (-((m : ℤ) - r)) * quantumBinomial q m r +
        q ^ ((r : ℤ) + 1) * quantumBinomial q m (r + 1) := by
    have hinv := quantumBinomial_succ_succ_zpow q⁻¹ m r
    simp only [quantumBinomial_inv, inv_zpow, ← zpow_neg, neg_neg] at hinv
    exact hinv
  rw [Nat.add_sub_cancel, hc1, hc2]
  simp only [cartanBrace_def, smul_sub, smul_smul]
  have hk_coeff :
      quantumBinomial q m (r + 1) * ((q - q⁻¹)⁻¹ * q ^ (c + -((r : ℤ) + 1))) +
        quantumBinomial q m r * ((q - q⁻¹)⁻¹ * q ^ (c + ((m : ℤ) - r))) =
      quantumBinomial q (m + 1) (r + 1) * ((q - q⁻¹)⁻¹ * q ^ c) := by
    rw [zpow_add₀ hq0 c, zpow_add₀ hq0 c, hp1]
    ring
  have hkInv_coeff :
      quantumBinomial q m (r + 1) * ((q - q⁻¹)⁻¹ * q ^ (-(c + -((r : ℤ) + 1)))) +
        quantumBinomial q m r * ((q - q⁻¹)⁻¹ * q ^ (-(c + ((m : ℤ) - r)))) =
      quantumBinomial q (m + 1) (r + 1) * ((q - q⁻¹)⁻¹ * q ^ (-c)) := by
    have hn1 : -(c + -((r : ℤ) + 1)) = -c + ((r : ℤ) + 1) := by ring
    have hn2 : -(c + ((m : ℤ) - r)) = -c + -((m : ℤ) - r) := by ring
    rw [hn1, hn2, zpow_add₀ hq0 (-c), zpow_add₀ hq0 (-c), hp2]
    ring
  linear_combination (norm := module) hk_coeff • k q - hkInv_coeff • kInv q

/-- Pascal falling-product relation: for $q - q^{-1} \ne 0$, $m, n, j \in \mathbb{N}$ with
$1 \le j$, and $c = 2 j - m - n - 1 \in \mathbb{Z}$,
$\begin{bmatrix} m \\ j \end{bmatrix}_q \Pi(K ; c - 1, j) +
\begin{bmatrix} m \\ j - 1 \end{bmatrix}_q [K ; j - n]_q \Pi(K ; c - 1, j - 1) =
\begin{bmatrix} m + 1 \\ j \end{bmatrix}_q \Pi(K ; c, j)$. -/
theorem quantumBinomial_smul_cartanFalling_add {q : ℂ} (hq : q - q⁻¹ ≠ 0) (m n : ℕ) {j : ℕ}
    (hj : 1 ≤ j) :
    quantumBinomial q m j • cartanFalling q (2 * (j : ℤ) - m - n - 2) j +
      quantumBinomial q m (j - 1) •
        (cartanBrace q ((j : ℤ) - n) * cartanFalling q (2 * (j : ℤ) - m - n - 2) (j - 1)) =
      quantumBinomial q (m + 1) j • cartanFalling q (2 * (j : ℤ) - m - n - 1) j := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
  set c : ℤ := 2 * ((r + 1 : ℕ) : ℤ) - m - n - 1
  have hc_sub : 2 * ((r + 1 : ℕ) : ℤ) - m - n - 2 = c - 1 := by dsimp [c]; ring
  rw [hc_sub, Nat.add_sub_cancel]
  have hfall1 : cartanFalling q (c - 1) (r + 1) =
      cartanBrace q (c - (r + 1 : ℕ)) * cartanFalling q (c - 1) r := by
    rw [cartanFalling_succ, (commute_cartanBrace_cartanFalling q _ _ _).eq]
    exact congrArg (cartanFalling q (c - 1) r * cartanBrace q ·) (by push_cast; ring)
  have hfall2 : cartanFalling q c (r + 1) = cartanBrace q c * cartanFalling q (c - 1) r := by
    simpa [sub_add_cancel] using (cartanBrace_mul_cartanFalling q (c - 1) r).symm
  rw [hfall1, hfall2, ← smul_mul_assoc, ← smul_mul_assoc, ← add_mul, ← smul_mul_assoc]
  exact congrArg (· * cartanFalling q (c - 1) r) (by
    simpa [c, Nat.add_sub_cancel] using quantumBinomial_smul_cartanBrace_add hq m n hj)

private lemma f_pow_mul_cartanBrace {q : ℂ} (hq : q ≠ 0) (n : ℕ) (c : ℤ) :
    f q ^ n * cartanBrace q c = cartanBrace q (c + 2 * n) * f q ^ n := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, f_mul_cartanBrace hq, mul_assoc]
    exact congrArg (cartanBrace q · * (f q * f q ^ n)) (by push_cast; ring)

private lemma e_pow_mul_cartanBrace {q : ℂ} (hq : q ≠ 0) (n : ℕ) (c : ℤ) :
    e q ^ n * cartanBrace q c = cartanBrace q (c - 2 * n) * e q ^ n := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, e_mul_cartanBrace hq, mul_assoc]
    exact congrArg (cartanBrace q · * (e q * e q ^ n)) (by push_cast; ring)

/-- Single-power commutator $E F^r = F^r E + [r]_q F^{r - 1} [K ; 1 - r]_q$ for
$q - q^{-1} \ne 0$ and $r \in \mathbb{N}$. -/
theorem e_mul_f_pow_eq_cartanBrace {q : ℂ} (hq : q - q⁻¹ ≠ 0) (r : ℕ) :
    e q * f q ^ r =
      f q ^ r * e q + quantumInteger q r • (f q ^ (r - 1) * cartanBrace q (1 - r)) := by
  let _ := hq
  rcases r with _ | r
  · simp
  rw [e_mul_f_pow (r + 1), Nat.add_sub_cancel, cartanBrace_def, mul_smul_comm, smul_smul]
  have h1 : q⁻¹ ^ r = q ^ (1 - ((r + 1 : ℕ) : ℤ)) := by
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; push_cast; ring
  have h2 : q ^ r = q ^ (-(1 - ((r + 1 : ℕ) : ℤ))) := by
    rw [← zpow_natCast]; congr 1; push_cast; ring
  rw [h1, h2]

/-- Single-power commutator $F^r E = E F^r - [r]_q [K ; r - 1]_q F^{r - 1}$ for
$q - q^{-1} \ne 0$ and $r \in \mathbb{N}$. -/
theorem f_pow_mul_e_eq_cartanBrace {q : ℂ} (hq : q - q⁻¹ ≠ 0) (r : ℕ) :
    f q ^ r * e q =
      e q * f q ^ r - quantumInteger q r • (cartanBrace q (r - 1) * f q ^ (r - 1)) := by
  rcases r with _ | r
  · simp
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [e_mul_f_pow_eq_cartanBrace hq (r + 1), Nat.add_sub_cancel, f_pow_mul_cartanBrace hq0]
  have hexp : 1 - ((r + 1 : ℕ) : ℤ) + 2 * r = ((r + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
  rw [hexp, add_sub_cancel_right]

/-- Dual single-power commutator $F E^r = E^r F - [r]_q E^{r - 1} [K ; r - 1]_q$ for
$q - q^{-1} \ne 0$ and $r \in \mathbb{N}$. -/
theorem f_mul_e_pow_eq_cartanBrace {q : ℂ} (hq : q - q⁻¹ ≠ 0) (r : ℕ) :
    f q * e q ^ r =
      e q ^ r * f q - quantumInteger q r • (e q ^ (r - 1) * cartanBrace q (r - 1)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  induction r with
  | zero => simp
  | succ r ih =>
    have hfe : f q * e q = e q * f q - cartanBrace q 0 := by
      rw [cartanBrace_zero]; abel
    rcases r with _ | r
    · rw [zero_add, pow_one, hfe, Nat.sub_self, pow_zero, one_mul, Nat.cast_one, sub_self,
        quantumInteger_one hq, one_smul]
    have hpow (x : UqSl2 q) : e q ^ r * (e q * x) = e q ^ (r + 1) * x := by
      rw [← mul_assoc, ← pow_succ]
    rw [pow_succ, ← mul_assoc, ih, Nat.add_sub_cancel, sub_mul, mul_assoc (e q ^ (r + 1)),
      hfe, mul_sub, ← mul_assoc (e q ^ (r + 1)), ← pow_succ, smul_mul_assoc, mul_assoc,
      cartanBrace_mul_e hq0, hpow]
    have hadd1 := quantumInteger_add q 1 (r + 1)
    have hadd2 := quantumInteger_add q (r + 1) 1
    rw [quantumInteger_one hq, mul_one,
      show (1 : ℤ) + ((r : ℤ) + 1) = (r : ℤ) + 1 + 1 by ring] at hadd1
    rw [quantumInteger_one hq, mul_one] at hadd2
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, cartanBrace_def, mul_sub,
      mul_smul_comm, smul_sub, smul_smul]
    have hk_coeff :
        (q - q⁻¹)⁻¹ * q ^ (0 : ℤ) +
          quantumInteger q ((r : ℤ) + 1) * ((q - q⁻¹)⁻¹ * q ^ ((r : ℤ) + 1 - 1 + 2)) =
        quantumInteger q ((r : ℤ) + 1 + 1) * ((q - q⁻¹)⁻¹ * q ^ ((r : ℤ) + 1 + 1 - 1)) := by
      have he1 : (r : ℤ) + 1 - 1 + 2 = ((r : ℤ) + 1) + 1 := by ring
      have he2 : (r : ℤ) + 1 + 1 - 1 = (r : ℤ) + 1 := by ring
      have hcancel : q ^ (-((r : ℤ) + 1)) * q ^ ((r : ℤ) + 1) = 1 := by
        rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      rw [zpow_zero, he1, he2, zpow_add₀ hq0 ((r : ℤ) + 1) 1, hadd1]
      linear_combination -(q - q⁻¹)⁻¹ * hcancel
    have hkInv_coeff :
        (q - q⁻¹)⁻¹ * q ^ (-(0 : ℤ)) +
          quantumInteger q ((r : ℤ) + 1) * ((q - q⁻¹)⁻¹ * q ^ (-((r : ℤ) + 1 - 1 + 2))) =
        quantumInteger q ((r : ℤ) + 1 + 1) * ((q - q⁻¹)⁻¹ * q ^ (-((r : ℤ) + 1 + 1 - 1))) := by
      have he1 : -((r : ℤ) + 1 - 1 + 2) = -((r : ℤ) + 1) + -1 := by ring
      have he2 : (r : ℤ) + 1 + 1 - 1 = (r : ℤ) + 1 := by ring
      have hcancel : q ^ ((r : ℤ) + 1) * q ^ (-((r : ℤ) + 1)) = 1 := by
        rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
      rw [neg_zero, zpow_zero, he1, he2, zpow_add₀ hq0 (-((r : ℤ) + 1)) (-1), hadd2]
      linear_combination -(q - q⁻¹)⁻¹ * hcancel
    linear_combination (norm := module)
      -(hk_coeff • (e q ^ (r + 1) * k q)) + hkInv_coeff • (e q ^ (r + 1) * kInv q)

/-- Dual single-power commutator $E^r F = F E^r + [r]_q [K ; 1 - r]_q E^{r - 1}$ for
$q - q^{-1} \ne 0$ and $r \in \mathbb{N}$. -/
theorem e_pow_mul_f_eq_cartanBrace {q : ℂ} (hq : q - q⁻¹ ≠ 0) (r : ℕ) :
    e q ^ r * f q =
      f q * e q ^ r + quantumInteger q r • (cartanBrace q (1 - r) * e q ^ (r - 1)) := by
  rcases r with _ | r
  · simp
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [f_mul_e_pow_eq_cartanBrace hq (r + 1), Nat.add_sub_cancel, e_pow_mul_cartanBrace hq0]
  have hexp : ((r + 1 : ℕ) : ℤ) - 1 - 2 * r = 1 - ((r + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, sub_add_cancel]

end PascalAndSingleCommutators

section WeightEvaluation

private lemma prod_quantumInteger_sub_eq_quantumBinomial_mul {q : ℂ} (d t : ℕ) :
    (∏ s ∈ Finset.range t, quantumInteger q ((d : ℤ) - s)) =
      quantumBinomial q d t * quantumFactorial q t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have habs := quantumBinomial_succ_right_eq q d t
    rw [Finset.prod_range_succ, ih, quantumFactorial_succ]
    linear_combination -quantumFactorial q t * habs

variable {q : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V]

/-- On a weight vector $v \in V$ of signed integral weight $\varepsilon q^m$ ($q \ne 0$,
$\varepsilon \in \{\pm 1\}$, $m \in \mathbb{Z}$), the Cartan quantum brace $[K ; c]_q$ acts by the
scalar $\varepsilon [m + c]_q$. -/
theorem cartanBrace_smul_of_mem_weightSpace (hq : q ≠ 0) {ε : ℤˣ} {m : ℤ} {v : V}
    (hv : v ∈ weightSpace q V ((ε : ℤ) * q ^ m)) (c : ℤ) :
    cartanBrace q c • v = ((ε : ℤ) * quantumInteger q (m + c)) • v := by
  have hk : k q • v = ((ε : ℤ) * q ^ m : ℂ) • v := mem_weightSpace_iff.mp hv
  have hkInv : kInv q • v = (((ε : ℤ) * q ^ m : ℂ)⁻¹) • v := kInv_smul_of_mem_weightSpace hv
  rw [cartanBrace_def, smul_assoc, sub_smul, smul_assoc, smul_assoc, hk, hkInv,
    smul_smul, smul_smul, ← sub_smul, smul_smul]
  congr 1
  rw [quantumInteger_def, div_eq_inv_mul, mul_inv, ← zpow_neg]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul, inv_one]
    rw [zpow_add₀ hq, neg_add, zpow_add₀ hq]
    ring
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, inv_neg, inv_one]
    rw [zpow_add₀ hq, neg_add, zpow_add₀ hq]
    ring

/-- On a weight vector $v \in V$ of signed integral weight $\varepsilon q^m$ ($q \ne 0$,
$\varepsilon \in \{\pm 1\}$, $m \in \mathbb{Z}$), the Cartan falling product $\Pi(K ; c, t)$ acts
by $\prod_{s = 0}^{t - 1} \varepsilon [m + c - s]_q$. -/
theorem cartanFalling_smul_of_mem_weightSpace (hq : q ≠ 0) {ε : ℤˣ} {m : ℤ} {v : V}
    (hv : v ∈ weightSpace q V ((ε : ℤ) * q ^ m)) (c : ℤ) (t : ℕ) :
    cartanFalling q c t • v =
      (∏ s ∈ Finset.range t, ((ε : ℤ) * quantumInteger q (m + c - s))) • v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cartanFalling_succ, mul_smul, cartanBrace_smul_of_mem_weightSpace hq hv,
      smul_comm, ih, smul_smul, Finset.prod_range_succ, mul_comm, add_sub_assoc]

/-- On a weight vector $v \in V$ of positive integral weight $q^m$ with $m + c = d \in \mathbb{N}$,
$q - q^{-1} \ne 0$, and $[t]_q! \ne 0$, the Cartan binomial element
$\begin{bmatrix} K ; c \\ t \end{bmatrix}_q$ acts by the Gaussian binomial scalar
$\begin{bmatrix} d \\ t \end{bmatrix}_q$. -/
theorem cartanBinomial_smul_of_mem_weightSpace (hq : q - q⁻¹ ≠ 0) {m c : ℤ} {d : ℕ}
    (hd : m + c = d) {v : V} (hv : v ∈ weightSpace q V (q ^ m)) {t : ℕ}
    (ht : quantumFactorial q t ≠ 0) :
    cartanBinomial q c t • v = quantumBinomial q d t • v := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hv1 : v ∈ weightSpace q V (((1 : ℤˣ) : ℤ) * q ^ m) := by simpa using hv
  rw [cartanBinomial_def, smul_assoc, cartanFalling_smul_of_mem_weightSpace hq0 hv1,
    smul_smul, hd]
  simp only [Units.val_one, Int.cast_one, one_mul]
  rw [prod_quantumInteger_sub_eq_quantumBinomial_mul, mul_comm (quantumBinomial q d t),
    inv_mul_cancel_left₀ ht]

end WeightEvaluation

/-! ### 3. Kac's higher-power commutator theorem -/

section KacCommutator

/-- Kac's higher-power commutator formula summed over `Finset.range (m + 1)`: for
$q - q^{-1} \ne 0$ and all $m, n \in \mathbb{N}$,
$E^m F^n = \sum_{j = 0}^m \begin{bmatrix} m \\ j \end{bmatrix}_q
\begin{bmatrix} n \\ j \end{bmatrix}_q [j]_q! \, F^{n - j} \Pi(K ; 2 j - m - n, j) E^{m - j}$. -/
theorem e_pow_mul_f_pow_range_left {q : ℂ} (hq : q - q⁻¹ ≠ 0) (m n : ℕ) :
    e q ^ m * f q ^ n = ∑ j ∈ Finset.range (m + 1),
      (quantumBinomial q m j * quantumBinomial q n j * quantumFactorial q j) •
        (f q ^ (n - j) * cartanFalling q (2 * (j : ℤ) - m - n) j * e q ^ (m - j)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hstep (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
        e q * ((quantumBinomial q m j * quantumBinomial q n j * quantumFactorial q j) •
          (f q ^ (n - j) * cartanFalling q (2 * (j : ℤ) - m - n) j * e q ^ (m - j))) =
        (quantumBinomial q m j * quantumBinomial q n j * quantumFactorial q j) •
          (f q ^ (n - j) * cartanFalling q (2 * (j : ℤ) - m - n - 2) j *
            e q ^ (m + 1 - j)) +
        (quantumBinomial q m j * quantumBinomial q n (j + 1) * quantumFactorial q (j + 1)) •
          (f q ^ (n - (j + 1)) *
            (cartanBrace q ((j + 1 : ℕ) - n) *
              cartanFalling q (2 * (j : ℤ) - m - n) j) * e q ^ (m - j)) := by
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hjn : j ≤ n
      · rw [mul_smul_comm, ← mul_assoc (e q), ← mul_assoc (e q),
          e_mul_f_pow_eq_cartanBrace hq (n - j), add_mul, add_mul,
          mul_assoc (f q ^ (n - j)) (e q), e_mul_cartanFalling hq0,
          ← mul_assoc (f q ^ (n - j)), mul_assoc _ (e q), ← pow_succ',
          show m - j + 1 = m + 1 - j by omega]
        rcases eq_or_lt_of_le hjn with rfl | hjlt
        · simp
        · have hsub1 : n - j - 1 = n - (j + 1) := by omega
          have hsub2 : 1 - ((n - j : ℕ) : ℤ) = (j + 1 : ℕ) - n := by omega
          have hcoeff :
              (quantumBinomial q m j * quantumBinomial q n j * quantumFactorial q j) *
                quantumInteger q ((n - j : ℕ) : ℤ) =
              quantumBinomial q m j * quantumBinomial q n (j + 1) *
                quantumFactorial q (j + 1) := by
            have habs := quantumBinomial_succ_right_eq q n j
            rw [← Nat.cast_sub hjn] at habs
            rw [quantumFactorial_succ]
            linear_combination -quantumBinomial q m j * quantumFactorial q j * habs
          rw [smul_add, smul_mul_assoc, smul_mul_assoc, smul_smul, hcoeff, hsub1, hsub2]
          simp only [mul_assoc]
      · have hlt : n < j := by omega
        have hlt1 : n < j + 1 := by omega
        simp [quantumBinomial_eq_zero_of_lt q hlt, quantumBinomial_eq_zero_of_lt q hlt1]
    rw [Finset.sum_congr rfl hstep]
    symm
    refine (Finset.sum_range_succ_eq_sum_range_add (n := m + 1)
      (g := fun j ↦ (quantumBinomial q m j * quantumBinomial q n j * quantumFactorial q j) •
        (f q ^ (n - j) * cartanFalling q (2 * (j : ℤ) - m - n - 2) j *
          e q ^ (m + 1 - j)))
      (h := fun j ↦
        (quantumBinomial q m j * quantumBinomial q n (j + 1) * quantumFactorial q (j + 1)) •
          (f q ^ (n - (j + 1)) *
            (cartanBrace q ((j + 1 : ℕ) - n) *
              cartanFalling q (2 * (j : ℤ) - m - n) j) * e q ^ (m - j))) ?_ ?_).trans ?_
    · simp
    · intro k hk
      rw [Nat.add_sub_add_right]
      have hpascal := quantumBinomial_smul_cartanFalling_add hq m n (j := k + 1) (by omega)
      rw [Nat.add_sub_cancel] at hpascal
      have he1 : 2 * ((k + 1 : ℕ) : ℤ) - (m + 1 : ℕ) - n =
          2 * ((k + 1 : ℕ) : ℤ) - m - n - 1 := by push_cast; ring
      have he2 : 2 * (k : ℤ) - m - n = 2 * ((k + 1 : ℕ) : ℤ) - m - n - 2 := by push_cast; ring
      rw [he1, he2]
      have hcomb := congrArg
        (fun x : UqSl2 q ↦
          (quantumBinomial q n (k + 1) * quantumFactorial q (k + 1)) •
            (f q ^ (n - (k + 1)) * x * e q ^ (m - k))) hpascal
      simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul] at hcomb
      rw [show quantumBinomial q n (k + 1) * quantumFactorial q (k + 1) *
            quantumBinomial q m (k + 1) =
          quantumBinomial q m (k + 1) * quantumBinomial q n (k + 1) *
            quantumFactorial q (k + 1) by ring,
        show quantumBinomial q n (k + 1) * quantumFactorial q (k + 1) * quantumBinomial q m k =
          quantumBinomial q m k * quantumBinomial q n (k + 1) * quantumFactorial q (k + 1) by ring,
        show quantumBinomial q n (k + 1) * quantumFactorial q (k + 1) *
            quantumBinomial q (m + 1) (k + 1) =
          quantumBinomial q (m + 1) (k + 1) * quantumBinomial q n (k + 1) *
            quantumFactorial q (k + 1) by ring] at hcomb
      exact hcomb.symm
    · simp

/-- **Kac's higher-power commutator formula**: for $q \in \mathbb{C}$ satisfying
$q - q^{-1} \ne 0$ and all $m, n \in \mathbb{N}$,
$E^m F^n = \sum_{j = 0}^{\min(m, n)} \begin{bmatrix} m \\ j \end{bmatrix}_q
\begin{bmatrix} n \\ j \end{bmatrix}_q [j]_q! \, F^{n - j} \Pi(K ; 2 j - m - n, j) E^{m - j}$. -/
theorem e_pow_mul_f_pow {q : ℂ} (hq : q - q⁻¹ ≠ 0) (m n : ℕ) :
    e q ^ m * f q ^ n = ∑ j ∈ Finset.range (min m n + 1),
      (quantumBinomial q m j * quantumBinomial q n j * quantumFactorial q j) •
        (f q ^ (n - j) * cartanFalling q (2 * (j : ℤ) - m - n) j * e q ^ (m - j)) := by
  rw [e_pow_mul_f_pow_range_left hq m n]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left m n))) ?_
  intro j hj hjmin
  have hgt : n < j := by rw [Finset.mem_range] at hj hjmin; omega
  simp [quantumBinomial_eq_zero_of_lt q hgt]

end KacCommutator

end TauCeti.UqSl2
