/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.Algebra.QuantumGroup.DrinfeldJimbo
public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Generic Laurent Ground Ring and Lusztig Divided-Power Calculus

For an index type `I` and symmetrizable generalized Cartan datum `D : TauCeti.SymmetrizableDatum I`,
this module constructs the integral Laurent polynomial ring $\mathcal{A} = \mathbb{Z}[v, v^{-1}]$,
its generic fraction field $\mathbb{Q}(v)$, the root-scaling power endomorphism $\sigma_d$, and the
universal quantum-integer, factorial, and Gaussian-binomial evaluation bridges; and develops the
general-rank divided-power and Cartan binomial calculus in `QuantizedEnveloping D q` over an
arbitrary field `K` (product laws, commutativity, shifts, $q$-Pascal identities, Lusztig's
divided-power commutator, divided-power quantum Serre relations, comultiplication, counit,
antipode, and involution actions). All results are proved unconditionally under standard Lean
axioms.

## Main declarations

* `LaurentRing`, `GenericField`, `genericV`, `laurentPowerEnd`, `GenericEnveloping`,
  `algebraMap_T`, `genericV_ne_zero`, `genericV_zpow_ne_one`, `qRoot_genericV_ne_zero`,
  `qRoot_genericV_sub_inv_ne_zero`, `quantumInteger_qRoot_genericV_ne_zero`,
  `quantumFactorial_qRoot_genericV_ne_zero`, `algebraMap_laurentPowerEnd_quantumInteger`,
  `algebraMap_laurentPowerEnd_quantumFactorial`, `algebraMap_laurentPowerEnd_quantumBinomial`.
* `eDiv`, `fDiv`, `cartanBrace`, `cartanFalling`, `cartanBinomial`, `eDiv_mul_eDiv`,
  `fDiv_mul_fDiv`, `commute_cartanBrace`, `commute_cartanBrace_cartanFalling`,
  `commute_cartanFalling`, `commute_cartanBinomial`, `cartanBrace_mul_e`, `cartanBrace_mul_f`,
  `cartanBinomial_mul_eDiv`, `cartanBinomial_mul_fDiv`, `cartanBinomial_shift_up`,
  `cartanBinomial_shift_down`, `cartanBinomial_mul_cartanBinomial_shift`, `eDiv_mul_fDiv_of_ne`,
  `eDiv_mul_fDiv_same`, `serre_eDiv`, `serre_fDiv`, `comul_eDiv`, `comul_fDiv`, `counit_eDiv`,
  `counit_fDiv`, `antipode_eDiv`, `antipode_fDiv`, `chevalley_eDiv`, `chevalley_fDiv`,
  `cartanInvolution_eDiv`, `cartanInvolution_fDiv`, `cartanInvolution_cartanBinomial`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113,
  doi:10.1007/BF00147341.
* G. Lusztig, *Introduction to Quantum Groups*, Modern Birkhäuser Classics, Birkhäuser Boston,
  2010, doi:10.1007/978-0-8176-4717-9.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1995,
  doi:10.1090/gsm/006.
* V. Chari and A. Pressley, *A Guide to Quantum Groups*, Cambridge University Press, 1994.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, 1995,
  ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2.

## Tags

quantum group, Drinfeld-Jimbo, Lusztig divided powers, Cartan binomials, quantum Serre
-/

public noncomputable section

open scoped BigOperators TensorProduct

namespace PaperLib.DrinfeldJimbo.Lusztig

open PaperLib.DrinfeldJimbo

universe u v w

/-! ### 1. Generic Laurent ground ring and rational function field -/

section GenericLaurent

/-- The integral Laurent polynomial ring $\mathcal{A} = \mathbb{Z}[v, v^{-1}]$. -/
abbrev LaurentRing : Type := LaurentPolynomial ℤ

/-- The generic rational function field $\mathbb{Q}(v) = \mathrm{Frac}(\mathbb{Z}[v, v^{-1}])$. -/
abbrev GenericField : Type := FractionRing LaurentRing

/-- The generic indeterminate $v = \iota(T_1) \in \mathbb{Q}(v)$. -/
def genericV : GenericField := algebraMap LaurentRing GenericField (LaurentPolynomial.T 1)

/-- Definitional formula for `genericV`. -/
theorem genericV_def :
    genericV = algebraMap LaurentRing GenericField (LaurentPolynomial.T 1) := by rfl

private abbrev lT (m : ℤ) : LaurentRing := LaurentPolynomial.T m

private def laurentTUnit (m : ℤ) : LaurentRingˣ where
  val := lT m
  inv := lT (-m)
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

private lemma laurentTUnit_zpow_val (m n : ℤ) :
    ((laurentTUnit m ^ n : LaurentRingˣ) : LaurentRing) = lT (n * m) := by
  induction n using Int.induction_on with
  | zero => simp [lT, LaurentPolynomial.T_zero]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih]
    exact (LaurentPolynomial.T_add _ _).symm.trans (congrArg LaurentPolynomial.T (by ring))
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih]
    exact (LaurentPolynomial.T_add _ _).symm.trans (congrArg LaurentPolynomial.T (by ring))

/-- The $\mathbb{Z}$-algebra endomorphism $\sigma_d : \mathcal{A} \to \mathcal{A}$ sending
$T_1 \mapsto T_d$. -/
def laurentPowerEnd (d : ℕ) : LaurentRing →ₐ[ℤ] LaurentRing :=
  TauCeti.laurentEval (laurentTUnit (d : ℤ))

/-- Action of `laurentPowerEnd d` on monomials $T_n$. -/
theorem laurentPowerEnd_T (d : ℕ) (n : ℤ) :
    laurentPowerEnd d (LaurentPolynomial.T n) = LaurentPolynomial.T (n * (d : ℤ)) := by
  rw [laurentPowerEnd, TauCeti.laurentEval_T, laurentTUnit_zpow_val]

/-- The quantized enveloping algebra $U_{\mathbb{Q}(v)}(D)$ viewed as an $\mathcal{A}$-algebra. -/
abbrev GenericEnveloping {I : Type u} (D : TauCeti.SymmetrizableDatum I) : Type u :=
  RestrictScalars LaurentRing GenericField (QuantizedEnveloping D genericV)

/-- The generic indeterminate $v \in \mathbb{Q}(v)$ is nonzero. -/
theorem genericV_ne_zero : genericV ≠ 0 := by
  intro h
  have hT : lT 1 = 0 :=
    IsFractionRing.injective LaurentRing GenericField (by simpa [genericV_def] using h)
  simpa [lT, LaurentPolynomial.T_apply] using congrArg (fun p : LaurentRing ↦ p.coeff 1) hT

/-- The canonical embedding $\mathcal{A} \hookrightarrow \mathbb{Q}(v)$ sends $T_n$ to $v^n$. -/
theorem algebraMap_T (n : ℤ) :
    algebraMap LaurentRing GenericField (LaurentPolynomial.T n) = genericV ^ n := by
  induction n using Int.induction_on with
  | zero => simp [LaurentPolynomial.T_zero]
  | succ k ih =>
    rw [LaurentPolynomial.T_add, map_mul, ih, ← genericV_def, zpow_add_one₀ genericV_ne_zero]
  | pred k ih =>
    rw [zpow_sub_one₀ genericV_ne_zero, eq_mul_inv_iff_mul_eq₀ genericV_ne_zero, ← ih,
      genericV_def, ← map_mul, ← LaurentPolynomial.T_add, sub_add_cancel]

/-- No nonzero integer power of $v$ equals $1$ in $\mathbb{Q}(v)$. -/
theorem genericV_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : genericV ^ n ≠ 1 := by
  intro h
  have hT : lT n = lT 0 := IsFractionRing.injective LaurentRing GenericField
    (by rw [lT, lT, algebraMap_T, algebraMap_T, zpow_zero, h])
  simpa [lT, LaurentPolynomial.T_apply, hn] using congrArg (fun p : LaurentRing ↦ p.coeff 0) hT

/-- For every symmetrizable Cartan datum $D$ and $i \in I$, $v_i = v^{d_i} \neq 0$. -/
theorem qRoot_genericV_ne_zero {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i : I) :
    qRoot D genericV i ≠ 0 := by rw [qRoot_def]; exact pow_ne_zero _ genericV_ne_zero

/-- For every symmetrizable Cartan datum $D$ and $i \in I$, $v_i - v_i^{-1} \neq 0$. -/
theorem qRoot_genericV_sub_inv_ne_zero {I : Type u} (D : TauCeti.SymmetrizableDatum I) (i : I) :
    qRoot D genericV i - (qRoot D genericV i)⁻¹ ≠ 0 := by
  have hvi := qRoot_genericV_ne_zero D i; intro h
  have hsq : (qRoot D genericV i) ^ (2 : ℤ) = 1 := by
    rw [zpow_two]; nth_rw 2 [sub_eq_zero.mp h]; exact mul_inv_cancel₀ hvi
  rw [qRoot_def, ← zpow_natCast, ← zpow_mul] at hsq
  have hpos := D.symmetrizer_pos i
  exact genericV_zpow_ne_one (by omega : ((D.symmetrizer i : ℤ) * 2) ≠ 0) hsq

/-- For every $i \in I$ and $n \in \mathbb{Z} \setminus \{0\}$, $[n]_{v_i} \neq 0$. -/
theorem quantumInteger_qRoot_genericV_ne_zero {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (i : I) {n : ℤ} (hn : n ≠ 0) : TauCeti.quantumInteger (qRoot D genericV i) n ≠ 0 := by
  rw [ne_eq, TauCeti.quantumInteger_eq_zero_iff (qRoot_genericV_ne_zero D i),
    qRoot_def, ← zpow_natCast, ← zpow_mul]
  have hpos := D.symmetrizer_pos i
  exact genericV_zpow_ne_one (mul_ne_zero (by omega) (mul_ne_zero two_ne_zero hn))

/-- For every $i \in I$ and $m \in \mathbb{N}$, $[m]_{v_i}! \neq 0$. -/
theorem quantumFactorial_qRoot_genericV_ne_zero {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (i : I) (m : ℕ) : TauCeti.quantumFactorial (qRoot D genericV i) m ≠ 0 := by
  rw [ne_eq, TauCeti.quantumFactorial_eq_zero_iff]
  rintro ⟨j, _, hj⟩; exact quantumInteger_qRoot_genericV_ne_zero D i (by omega) hj

private lemma ringHom_eq_laurentEval {K : Type} [Field K] (f : LaurentRing →+* K) (u : Kˣ)
    (hT : ∀ n : ℤ, f (lT n) = (u ^ n : Kˣ)) (p : LaurentRing) : f p = TauCeti.laurentEval u p := by
  let φ : LaurentRing →ₐ[ℤ] K := { f with commutes' := fun z ↦ by simp }
  suffices h : φ = TauCeti.laurentEval u from DFunLike.congr_fun h p
  refine AddMonoidAlgebra.algHom_ext (fun n ↦ ?_) (Subsingleton.elim _ _)
  rw [show (AddMonoidAlgebra.single n (1 : ℤ) : LaurentRing) = lT n by
    rw [LaurentPolynomial.single_eq_C_mul_T, map_one, one_mul], lT, TauCeti.laurentEval_T]
  exact hT n

private lemma algebraMap_laurentPowerEnd_eq_eval {I : Type u}
    (D : TauCeti.SymmetrizableDatum I) (i : I) (p : LaurentRing) :
    algebraMap LaurentRing GenericField (laurentPowerEnd (D.symmetrizer i) p) =
      @TauCeti.laurentEval ℤ _ GenericField _ (Ring.toIntAlgebra GenericField)
        (Units.mk0 (qRoot D genericV i) (qRoot_genericV_ne_zero D i)) p := by
  refine ringHom_eq_laurentEval ((algebraMap LaurentRing GenericField).comp
    (laurentPowerEnd (D.symmetrizer i)).toRingHom) _ (fun n ↦ ?_) p
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lT, laurentPowerEnd_T,
    Units.val_zpow_eq_zpow_val, Units.val_mk0, qRoot_def, ← zpow_natCast, ← zpow_mul, mul_comm]
  exact algebraMap_T _

/-- Laurent-to-field bridge for universal quantum integers. -/
theorem algebraMap_laurentPowerEnd_quantumInteger {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (i : I) (n : ℤ) :
    algebraMap LaurentRing GenericField
        (laurentPowerEnd (D.symmetrizer i) (TauCeti.laurentQuantumInteger n)) =
      TauCeti.quantumInteger (qRoot D genericV i) n := by
  rw [algebraMap_laurentPowerEnd_eq_eval]
  exact TauCeti.laurentEval_laurentQuantumInteger
    (u := Units.mk0 (qRoot D genericV i) (qRoot_genericV_ne_zero D i))
    (qRoot_genericV_sub_inv_ne_zero D i) n

/-- Laurent-to-field bridge for universal quantum factorials. -/
theorem algebraMap_laurentPowerEnd_quantumFactorial {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (i : I) (m : ℕ) :
    algebraMap LaurentRing GenericField
        (laurentPowerEnd (D.symmetrizer i) (TauCeti.laurentQuantumFactorial m)) =
      TauCeti.quantumFactorial (qRoot D genericV i) m := by
  rw [algebraMap_laurentPowerEnd_eq_eval]
  exact TauCeti.laurentEval_laurentQuantumFactorial
    (u := Units.mk0 (qRoot D genericV i) (qRoot_genericV_ne_zero D i))
    (qRoot_genericV_sub_inv_ne_zero D i) m

/-- Laurent-to-field bridge for universal Gaussian binomial coefficients. -/
theorem algebraMap_laurentPowerEnd_quantumBinomial {I : Type u} (D : TauCeti.SymmetrizableDatum I)
    (i : I) (m r : ℕ) :
    algebraMap LaurentRing GenericField
        (laurentPowerEnd (D.symmetrizer i) (TauCeti.laurentQuantumBinomial m r)) =
      TauCeti.quantumBinomial (qRoot D genericV i) m r := by
  rw [algebraMap_laurentPowerEnd_eq_eval]
  exact TauCeti.laurentEval_laurentQuantumBinomial
    (Units.mk0 (qRoot D genericV i) (qRoot_genericV_ne_zero D i)) m r

end GenericLaurent

/-! ### 2. General-rank divided powers and Cartan binomial calculus -/

section DividedPowerDefs

variable {I : Type u} (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K)

/-- Lusztig's raising divided power $E_i^{(n)} = ([n]_{q_i}!)^{-1} E_i^n$ in $U_q(D)$. -/
def eDiv (i : I) (n : ℕ) : QuantizedEnveloping D q :=
  (TauCeti.quantumFactorial (qRoot D q i) n)⁻¹ • e D q i ^ n

/-- Definitional formula for `eDiv`. -/
theorem eDiv_def (i : I) (n : ℕ) :
    eDiv D q i n = (TauCeti.quantumFactorial (qRoot D q i) n)⁻¹ • e D q i ^ n := by rfl

/-- $E_i^{(0)} = 1$. -/
@[simp, grind =] theorem eDiv_zero (i : I) : eDiv D q i 0 = 1 := by simp [eDiv_def]

/-- Whenever $q_i - q_i^{-1} \neq 0$, $E_i^{(1)} = E_i$. -/
@[simp, grind =] theorem eDiv_one {i : I} (hqi : qRoot D q i - (qRoot D q i)⁻¹ ≠ 0) :
    eDiv D q i 1 = e D q i := by simp [eDiv_def, TauCeti.quantumInteger_one hqi]

/-- Lusztig's lowering divided power $F_i^{(n)} = ([n]_{q_i}!)^{-1} F_i^n$ in $U_q(D)$. -/
def fDiv (i : I) (n : ℕ) : QuantizedEnveloping D q :=
  (TauCeti.quantumFactorial (qRoot D q i) n)⁻¹ • f D q i ^ n

/-- Definitional formula for `fDiv`. -/
theorem fDiv_def (i : I) (n : ℕ) :
    fDiv D q i n = (TauCeti.quantumFactorial (qRoot D q i) n)⁻¹ • f D q i ^ n := by rfl

/-- $F_i^{(0)} = 1$. -/
@[simp, grind =] theorem fDiv_zero (i : I) : fDiv D q i 0 = 1 := by simp [fDiv_def]

/-- Whenever $q_i - q_i^{-1} \neq 0$, $F_i^{(1)} = F_i$. -/
@[simp, grind =] theorem fDiv_one {i : I} (hqi : qRoot D q i - (qRoot D q i)⁻¹ ≠ 0) :
    fDiv D q i 1 = f D q i := by simp [fDiv_def, TauCeti.quantumInteger_one hqi]

/-- The Cartan quantum brace $[K_i; c]_{q_i} = (q_i - q_i^{-1})^{-1} (q_i^c K_i - q_i^{-c}
K_i^{-1})$. -/
def cartanBrace (i : I) (c : ℤ) : QuantizedEnveloping D q :=
  (qRoot D q i - (qRoot D q i)⁻¹)⁻¹ •
    ((qRoot D q i) ^ c • k D q i - (qRoot D q i) ^ (-c) • kInv D q i)

/-- Definitional formula for `cartanBrace`. -/
theorem cartanBrace_def (i : I) (c : ℤ) :
    cartanBrace D q i c = (qRoot D q i - (qRoot D q i)⁻¹)⁻¹ •
      ((qRoot D q i) ^ c • k D q i - (qRoot D q i) ^ (-c) • kInv D q i) := by rfl

/-- At shift $0$, $[K_i; 0]_{q_i} = E_i F_i - F_i E_i$. -/
@[simp, grind =] theorem cartanBrace_zero (i : I) :
    cartanBrace D q i 0 = e D q i * f D q i - f D q i * e D q i := by
  simp [cartanBrace_def, e_mul_f_same]

/-- The Cartan falling product $\Pi(K_i; c, t) = \prod_{s = 0}^{t - 1} [K_i; c - s]_{q_i}$. -/
def cartanFalling (i : I) (c : ℤ) (t : ℕ) : QuantizedEnveloping D q :=
  ((List.range t).map fun s : ℕ ↦ cartanBrace D q i (c - s)).prod

/-- Definitional list-product formula for `cartanFalling`. -/
theorem cartanFalling_def (i : I) (c : ℤ) (t : ℕ) :
    cartanFalling D q i c t = ((List.range t).map fun s : ℕ ↦ cartanBrace D q i (c - s)).prod := by
  rfl

/-- $\Pi(K_i; c, 0) = 1$. -/
@[simp, grind =] theorem cartanFalling_zero (i : I) (c : ℤ) : cartanFalling D q i c 0 = 1 := by
  simp [cartanFalling_def]

/-- Right-step recursion $\Pi(K_i; c, t + 1) = \Pi(K_i; c, t) [K_i; c - t]_{q_i}$. -/
theorem cartanFalling_succ (i : I) (c : ℤ) (t : ℕ) :
    cartanFalling D q i c (t + 1) = cartanFalling D q i c t * cartanBrace D q i (c - t) := by
  simp [cartanFalling_def, List.range_succ]

/-- $\Pi(K_i; c, 1) = [K_i; c]_{q_i}$. -/
@[simp, grind =] theorem cartanFalling_one (i : I) (c : ℤ) :
    cartanFalling D q i c 1 = cartanBrace D q i c := by simp [cartanFalling_succ]

private lemma cartanBrace_mul_cartanFalling (i : I) (c : ℤ) (t : ℕ) :
    cartanBrace D q i (c + 1) * cartanFalling D q i c t =
      cartanFalling D q i (c + 1) (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [cartanFalling_succ, ← mul_assoc, ih, cartanFalling_succ (c := c + 1) (t := t + 1)]
    exact congrArg (cartanFalling D q i (c + 1) (t + 1) * cartanBrace D q i ·) (by push_cast; ring)

/-- The Cartan binomial element $\binom{K_i; c}{t}_{q_i} = ([t]_{q_i}!)^{-1} \Pi(K_i; c, t)$. -/
def cartanBinomial (i : I) (c : ℤ) (t : ℕ) : QuantizedEnveloping D q :=
  (TauCeti.quantumFactorial (qRoot D q i) t)⁻¹ • cartanFalling D q i c t

/-- Definitional formula for `cartanBinomial`. -/
theorem cartanBinomial_def (i : I) (c : ℤ) (t : ℕ) :
    cartanBinomial D q i c t =
      (TauCeti.quantumFactorial (qRoot D q i) t)⁻¹ • cartanFalling D q i c t := by rfl

/-- $\binom{K_i; c}{0}_{q_i} = 1$. -/
@[simp, grind =] theorem cartanBinomial_zero (i : I) (c : ℤ) : cartanBinomial D q i c 0 = 1 := by
  simp [cartanBinomial_def]

/-- Whenever $q_i - q_i^{-1} \neq 0$, $\binom{K_i; c}{1}_{q_i} = [K_i; c]_{q_i}$. -/
@[simp, grind =] theorem cartanBinomial_one {i : I} (hqi : qRoot D q i - (qRoot D q i)⁻¹ ≠ 0)
    (c : ℤ) : cartanBinomial D q i c 1 = cartanBrace D q i c := by
  simp [cartanBinomial_def, TauCeti.quantumInteger_one hqi]

end DividedPowerDefs

section DividedPowerCalculus

variable {I : Type u} (D : TauCeti.SymmetrizableDatum I) {K : Type v} [Field K] (q : K)

private lemma ne_zero_of_sub_inv_ne_zero {x : K} (hx : x - x⁻¹ ≠ 0) : x ≠ 0 := by
  rintro rfl; simp at hx

private lemma inv_quantumFactorial_mul_quantumBinomial {qi : K} {r s : ℕ}
    (hr : TauCeti.quantumFactorial qi r ≠ 0) (hsr : s ≤ r) :
    (TauCeti.quantumFactorial qi r)⁻¹ * TauCeti.quantumBinomial qi r s =
      (TauCeti.quantumFactorial qi s)⁻¹ * (TauCeti.quantumFactorial qi (r - s))⁻¹ := by
  have hs_ne := TauCeti.quantumFactorial_ne_zero_of_le hsr hr
  have hsub_ne := TauCeti.quantumFactorial_ne_zero_of_le (Nat.sub_le r s) hr
  rw [TauCeti.quantumBinomial_eq_div hr hsr]; field_simp

private lemma inv_quantumFactorial_smul_pow_mul {A : Type w} [Semiring A] [Algebra K A]
    {qi : K} {m n : ℕ} (h : TauCeti.quantumFactorial qi (m + n) ≠ 0) (x : A) :
    ((TauCeti.quantumFactorial qi m)⁻¹ • x ^ m) * ((TauCeti.quantumFactorial qi n)⁻¹ • x ^ n) =
      TauCeti.quantumBinomial qi (m + n) m •
        ((TauCeti.quantumFactorial qi (m + n))⁻¹ • x ^ (m + n)) := by
  have hfac := inv_quantumFactorial_mul_quantumBinomial h (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at hfac
  rw [smul_mul_smul_comm, ← pow_add, smul_smul,
    mul_comm (TauCeti.quantumBinomial qi (m + n) m), hfac]

/-- Product law for raising divided powers. -/
theorem eDiv_mul_eDiv {i : I} {m n : ℕ}
    (h : TauCeti.quantumFactorial (qRoot D q i) (m + n) ≠ 0) :
    eDiv D q i m * eDiv D q i n =
      TauCeti.quantumBinomial (qRoot D q i) (m + n) m • eDiv D q i (m + n) :=
  inv_quantumFactorial_smul_pow_mul h (e D q i)

/-- Product law for lowering divided powers. -/
theorem fDiv_mul_fDiv {i : I} {m n : ℕ}
    (h : TauCeti.quantumFactorial (qRoot D q i) (m + n) ≠ 0) :
    fDiv D q i m * fDiv D q i n =
      TauCeti.quantumBinomial (qRoot D q i) (m + n) m • fDiv D q i (m + n) :=
  inv_quantumFactorial_smul_pow_mul h (f D q i)

/-- All Cartan quantum braces commute pairwise across all indices $i, j \in I$. -/
theorem commute_cartanBrace (i j : I) (c d : ℤ) :
    Commute (cartanBrace D q i c) (cartanBrace D q j d) :=
  ((((Commute.smul_left (k_mul_k D q i j) _).smul_right _).sub_right
    ((Commute.smul_left (k_mul_kInv_comm D q i j) _).smul_right _)).sub_left
    (((Commute.smul_left (k_mul_kInv_comm D q j i).symm _).smul_right _).sub_right
    ((Commute.smul_left (kInv_mul_kInv D q i j) _).smul_right _))).smul_left _ |>.smul_right _

/-- Every Cartan quantum brace commutes with every Cartan falling product. -/
theorem commute_cartanBrace_cartanFalling (i j : I) (c d : ℤ) (t : ℕ) :
    Commute (cartanBrace D q i c) (cartanFalling D q j d t) := by
  induction t with
  | zero => simp
  | succ t ih => rw [cartanFalling_succ]; exact ih.mul_right (commute_cartanBrace D q i j c _)

/-- All Cartan falling products commute pairwise across all indices $i, j \in I$. -/
theorem commute_cartanFalling (i j : I) (c d : ℤ) (s t : ℕ) :
    Commute (cartanFalling D q i c s) (cartanFalling D q j d t) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [cartanFalling_succ]; exact ih.mul_left (commute_cartanBrace_cartanFalling D q i j _ d t)

/-- All Cartan binomial elements commute pairwise across all indices $i, j \in I$. -/
theorem commute_cartanBinomial (i j : I) (c d : ℤ) (s t : ℕ) :
    Commute (cartanBinomial D q i c s) (cartanBinomial D q j d t) :=
  ((commute_cartanFalling D q i j c d s t).smul_left _).smul_right _

private lemma q_zpow_symm_eq_qRoot_zpow (i j : I) :
    q ^ D.symmetrizedMatrix i j = (qRoot D q i) ^ D.cartan i j := by
  rw [D.symmetrizedMatrix_apply, qRoot_def, ← zpow_natCast, ← zpow_mul]

private lemma q_zpow_neg_symm_eq_qRoot_zpow (i j : I) :
    q ^ (-D.symmetrizedMatrix i j) = (qRoot D q i) ^ (-D.cartan i j) := by
  rw [D.symmetrizedMatrix_apply, qRoot_def, ← zpow_natCast, ← zpow_mul, mul_neg]

private lemma cartanBrace_mul_of_k_shift {q : K} (hq : q ≠ 0) {i : I} {δ : ℤ}
    {x : QuantizedEnveloping D q}
    (hk : k D q i * x = (qRoot D q i) ^ δ • (x * k D q i))
    (hkI : kInv D q i * x = (qRoot D q i) ^ (-δ) • (x * kInv D q i)) (c : ℤ) :
    cartanBrace D q i c * x = x * cartanBrace D q i (c + δ) := by
  have hqi : qRoot D q i ≠ 0 := by rw [qRoot_def]; exact pow_ne_zero _ hq
  rw [cartanBrace_def, cartanBrace_def, smul_mul_assoc, mul_smul_comm]; congr 1
  rw [sub_mul, mul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, hk, hkI,
    smul_smul, smul_smul, ← zpow_add₀ hqi, ← zpow_add₀ hqi, show -c + -δ = -(c + δ) by ring]

/-- General-rank Cartan brace shift past $E_j$. -/
theorem cartanBrace_mul_e {q : K} (hq : q ≠ 0) (i j : I) (c : ℤ) :
    cartanBrace D q i c * e D q j = e D q j * cartanBrace D q i (c + D.cartan i j) :=
  cartanBrace_mul_of_k_shift D hq
    (by rw [k_mul_e, q_zpow_symm_eq_qRoot_zpow])
    (by rw [kInv_mul_e, q_zpow_neg_symm_eq_qRoot_zpow]) c

/-- General-rank Cartan brace shift past $F_j$. -/
theorem cartanBrace_mul_f {q : K} (hq : q ≠ 0) (i j : I) (c : ℤ) :
    cartanBrace D q i c * f D q j = f D q j * cartanBrace D q i (c - D.cartan i j) := by
  simpa [sub_eq_add_neg] using cartanBrace_mul_of_k_shift D hq (δ := -D.cartan i j)
    (by rw [k_mul_f, q_zpow_neg_symm_eq_qRoot_zpow])
    (by rw [kInv_mul_f, q_zpow_symm_eq_qRoot_zpow, neg_neg]) c

private lemma cartanFalling_mul_pow_of_shift {i : I} {δ : ℤ} {x : QuantizedEnveloping D q}
    (hx : ∀ c, cartanBrace D q i c * x = x * cartanBrace D q i (c + δ)) (c : ℤ) (t n : ℕ) :
    cartanFalling D q i c t * x ^ n = x ^ n * cartanFalling D q i (c + (n : ℤ) * δ) t := by
  have hstep (c' : ℤ) : cartanFalling D q i c' t * x = x * cartanFalling D q i (c' + δ) t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [cartanFalling_succ, cartanFalling_succ, mul_assoc, hx, ← mul_assoc, ih, mul_assoc]
      exact congrArg (fun d ↦ x * (cartanFalling D q i (c' + δ) t * cartanBrace D q i d)) (by ring)
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mul_assoc, hstep, mul_assoc, ih, ← mul_assoc]
    exact congrArg (fun d ↦ x * x ^ n * cartanFalling D q i d t) (by push_cast; ring)

/-- General-rank Cartan binomial shift past $E_j^{(n)}$. -/
theorem cartanBinomial_mul_eDiv {q : K} (hq : q ≠ 0) (i j : I) (c : ℤ) (t n : ℕ) :
    cartanBinomial D q i c t * eDiv D q j n =
      eDiv D q j n * cartanBinomial D q i (c + (n : ℤ) * D.cartan i j) t := by
  rw [cartanBinomial_def, cartanBinomial_def, eDiv_def, smul_mul_smul_comm,
    cartanFalling_mul_pow_of_shift D q (cartanBrace_mul_e D hq i j) c t n,
    smul_mul_smul_comm, mul_comm]

/-- General-rank Cartan binomial shift past $F_j^{(n)}$. -/
theorem cartanBinomial_mul_fDiv {q : K} (hq : q ≠ 0) (i j : I) (c : ℤ) (t n : ℕ) :
    cartanBinomial D q i c t * fDiv D q j n =
      fDiv D q j n * cartanBinomial D q i (c - (n : ℤ) * D.cartan i j) t := by
  have hsh (c' : ℤ) :
      cartanBrace D q i c' * f D q j = f D q j * cartanBrace D q i (c' + -D.cartan i j) := by
    simpa [sub_eq_add_neg] using cartanBrace_mul_f D hq i j c'
  rw [cartanBinomial_def, cartanBinomial_def, fDiv_def, smul_mul_smul_comm,
    cartanFalling_mul_pow_of_shift D q hsh c t n, smul_mul_smul_comm, mul_comm]
  congr 3; ring

/-- Upward $q$-Pascal shift for Cartan binomial elements. -/
theorem cartanBinomial_shift_up {i : I} (hqi : qRoot D q i - (qRoot D q i)⁻¹ ≠ 0)
    {t : ℕ} (ht : TauCeti.quantumFactorial (qRoot D q i) (t + 1) ≠ 0) (c : ℤ) :
    cartanBinomial D q i (c + 1) (t + 1) =
      (qRoot D q i) ^ (t + 1) • cartanBinomial D q i c (t + 1) +
        (qRoot D q i) ^ ((t : ℤ) - c) • (kInv D q i * cartanBinomial D q i c t) := by
  set qi := qRoot D q i
  have hqi0 := ne_zero_of_sub_inv_ne_zero hqi
  have hbrace : cartanBrace D q i (c + 1) - qi ^ (t + 1) • cartanBrace D q i (c - t) =
      (qi ^ ((t : ℤ) - c) * TauCeti.quantumInteger qi ((t : ℤ) + 1)) • kInv D q i := by
    simp only [cartanBrace_def, smul_sub, smul_smul]
    have hk : (qi - qi⁻¹)⁻¹ * qi ^ (c + 1) -
        qi ^ (t + 1) * ((qi - qi⁻¹)⁻¹ * qi ^ (c - (t : ℤ))) = 0 := by
      rw [← zpow_natCast qi (t + 1), mul_left_comm (qi ^ ((t + 1 : ℕ) : ℤ)), ← zpow_add₀ hqi0,
        show ((t + 1 : ℕ) : ℤ) + (c - (t : ℤ)) = c + 1 by push_cast; ring, sub_self]
    have hkInv : -((qi - qi⁻¹)⁻¹ * qi ^ (-(c + 1))) +
        qi ^ (t + 1) * ((qi - qi⁻¹)⁻¹ * qi ^ (-(c - (t : ℤ)))) =
        qi ^ ((t : ℤ) - c) * TauCeti.quantumInteger qi ((t : ℤ) + 1) := by
      rw [TauCeti.quantumInteger_def, div_eq_inv_mul, ← zpow_natCast qi (t + 1),
        mul_left_comm (qi ^ ((t + 1 : ℕ) : ℤ)), ← zpow_add₀ hqi0,
        mul_left_comm (qi ^ ((t : ℤ) - c)), mul_sub, ← zpow_add₀ hqi0, ← zpow_add₀ hqi0,
        show ((t : ℤ) - c) + ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) + -(c - (t : ℤ)) by push_cast; ring,
        show ((t : ℤ) - c) + -((t : ℤ) + 1) = -(c + 1) by ring]; ring
    linear_combination (norm := module) hk • k D q i + hkInv • kInv D q i
  have hfac_t := TauCeti.quantumFactorial_ne_zero_of_le (Nat.le_succ t) ht
  have hint_ne : TauCeti.quantumInteger qi ((t : ℤ) + 1) ≠ 0 := fun h0 ↦
    ht (by rw [TauCeti.quantumFactorial_succ, h0, mul_zero])
  refine eq_add_of_sub_eq' ?_
  rw [cartanBinomial_def, cartanBinomial_def, cartanBinomial_def, smul_comm (qi ^ (t + 1)),
    ← smul_sub, ← cartanBrace_mul_cartanFalling, cartanFalling_succ D q i c t,
    (commute_cartanBrace_cartanFalling D q i i (c - t) c t).eq.symm,
    ← smul_mul_assoc, ← sub_mul, hbrace, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  change (TauCeti.quantumFactorial qi (t + 1))⁻¹ *
    (qi ^ ((t : ℤ) - c) * TauCeti.quantumInteger qi ((t : ℤ) + 1)) =
    qi ^ ((t : ℤ) - c) * (TauCeti.quantumFactorial qi t)⁻¹
  rw [TauCeti.quantumFactorial_succ]; field_simp [hfac_t, hint_ne]

/-- Downward $q$-Pascal shift for Cartan binomial elements. -/
theorem cartanBinomial_shift_down {i : I} (hqi : qRoot D q i - (qRoot D q i)⁻¹ ≠ 0)
    {t : ℕ} (ht : TauCeti.quantumFactorial (qRoot D q i) (t + 1) ≠ 0) (c : ℤ) :
    cartanBinomial D q i (c - 1) (t + 1) =
      (qRoot D q i) ^ (-((t + 1 : ℕ) : ℤ)) • cartanBinomial D q i c (t + 1) -
        (qRoot D q i) ^ (-c) • (kInv D q i * cartanBinomial D q i (c - 1) t) := by
  set qi := qRoot D q i
  have hqi0 := ne_zero_of_sub_inv_ne_zero hqi
  have hup := cartanBinomial_shift_up D q hqi ht (c - 1); rw [sub_add_cancel] at hup
  have hmul := congrArg (qi ^ (-((t + 1 : ℕ) : ℤ)) • ·) hup
  simp only [smul_add, smul_smul] at hmul
  rw [← zpow_natCast qi (t + 1), ← zpow_add₀ hqi0, neg_add_cancel, zpow_zero, one_smul,
    ← zpow_add₀ hqi0, show -((t + 1 : ℕ) : ℤ) + ((t : ℤ) - (c - 1)) = -c by push_cast; ring] at hmul
  exact eq_sub_of_add_eq hmul.symm

/-- Shifted product law for Cartan binomial elements. -/
theorem cartanBinomial_mul_cartanBinomial_shift {i : I} {s t : ℕ}
    (h : TauCeti.quantumFactorial (qRoot D q i) (s + t) ≠ 0) (c : ℤ) :
    cartanBinomial D q i c s * cartanBinomial D q i (c - s) t =
      TauCeti.quantumBinomial (qRoot D q i) (s + t) s • cartanBinomial D q i c (s + t) := by
  have hfall : ∀ u : ℕ, cartanFalling D q i c s * cartanFalling D q i (c - s) u =
      cartanFalling D q i c (s + u) := fun u ↦ by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [cartanFalling_succ, ← mul_assoc, ih, ← Nat.add_assoc, cartanFalling_succ]
      congr 2; push_cast; ring
  have hfac := inv_quantumFactorial_mul_quantumBinomial h (Nat.le_add_right s t)
  rw [Nat.add_sub_cancel_left] at hfac
  rw [cartanBinomial_def, cartanBinomial_def, cartanBinomial_def, smul_mul_smul_comm, hfall,
    smul_smul, mul_comm (TauCeti.quantumBinomial (qRoot D q i) (s + t) s), hfac]

/-- Off-diagonal divided powers commute. -/
theorem eDiv_mul_fDiv_of_ne {i j : I} (hij : i ≠ j) (m n : ℕ) :
    eDiv D q i m * fDiv D q j n = fDiv D q j n * eDiv D q i m := by
  have hcomm : Commute (e D q i) (f D q j) := sub_eq_zero.mp (e_mul_f_of_ne D q hij)
  rw [eDiv_def, fDiv_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm,
    (hcomm.pow_left m).pow_right n]

private lemma quantumInteger_smul_cartanBrace_add {i : I} (hqi0 : qRoot D q i ≠ 0) (a b c : ℤ) :
    TauCeti.quantumInteger (qRoot D q i) a • cartanBrace D q i (c - b) +
      TauCeti.quantumInteger (qRoot D q i) b • cartanBrace D q i (c + a) =
      TauCeti.quantumInteger (qRoot D q i) (a + b) • cartanBrace D q i c := by
  set qi := qRoot D q i; simp only [cartanBrace_def, smul_sub, smul_smul]
  have h1 := TauCeti.quantumInteger_add qi a b
  have h2 := TauCeti.quantumInteger_add qi b a; rw [add_comm b a] at h2
  have hk : TauCeti.quantumInteger qi a * ((qi - qi⁻¹)⁻¹ * qi ^ (c - b)) +
      TauCeti.quantumInteger qi b * ((qi - qi⁻¹)⁻¹ * qi ^ (c + a)) =
      TauCeti.quantumInteger qi (a + b) * ((qi - qi⁻¹)⁻¹ * qi ^ c) := by
    rw [show c - b = c + -b by ring, zpow_add₀ hqi0 c (-b), zpow_add₀ hqi0 c a, h1]; ring
  have hkI : TauCeti.quantumInteger qi a * ((qi - qi⁻¹)⁻¹ * qi ^ (-(c - b))) +
      TauCeti.quantumInteger qi b * ((qi - qi⁻¹)⁻¹ * qi ^ (-(c + a))) =
      TauCeti.quantumInteger qi (a + b) * ((qi - qi⁻¹)⁻¹ * qi ^ (-c)) := by
    rw [show -(c - b) = -c + b by ring, show -(c + a) = -c + -a by ring,
      zpow_add₀ hqi0 (-c) b, zpow_add₀ hqi0 (-c) (-a), h2]; ring
  linear_combination (norm := module) hk • k D q i - hkI • kInv D q i

private lemma e_mul_fDiv_same {i : I} (hqi : qRoot D q i - (qRoot D q i)⁻¹ ≠ 0) {n : ℕ}
    (hn : TauCeti.quantumFactorial (qRoot D q i) n ≠ 0) :
    e D q i * fDiv D q i n = fDiv D q i n * e D q i +
      if n = 0 then 0 else fDiv D q i (n - 1) * cartanBrace D q i (1 - n) := by
  set qi := qRoot D q i
  have hqi0 := ne_zero_of_sub_inv_ne_zero hqi
  have hq0 : q ≠ 0 := by
    rintro rfl; dsimp only [qi] at hqi0
    rw [qRoot_def, zero_pow (D.symmetrizer_pos i).ne'] at hqi0; exact hqi0 rfl
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_fac := TauCeti.quantumFactorial_ne_zero_of_le (Nat.le_succ n) hn
    have hstep : fDiv D q i (n + 1) =
        (TauCeti.quantumInteger qi ((n : ℤ) + 1))⁻¹ • (fDiv D q i n * f D q i) := by
      rw [fDiv_def, fDiv_def, smul_mul_assoc, ← pow_succ, smul_smul,
        TauCeti.quantumFactorial_succ, mul_inv, mul_comm]
    have hbf (c : ℤ) : cartanBrace D q i c * f D q i = f D q i * cartanBrace D q i (c - 2) := by
      simpa [D.diag i] using cartanBrace_mul_f D hq0 i i c
    have hef : e D q i * f D q i = f D q i * e D q i + cartanBrace D q i 0 := by
      rw [cartanBrace_zero]; abel
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rcases n with _ | n
    · rw [zero_add, fDiv_one D q hqi, fDiv_zero, one_mul, Nat.cast_one, sub_self, hef]
    · have hint_ne : TauCeti.quantumInteger qi (((n + 1 : ℕ) : ℤ) + 1) ≠ 0 := fun h0 ↦
        hn (by rw [TauCeti.quantumFactorial_succ, h0, mul_zero])
      have hfd : fDiv D q i n * f D q i =
          TauCeti.quantumInteger qi ((n : ℤ) + 1) • fDiv D q i (n + 1) := by
        have hn1 : TauCeti.quantumInteger qi ((n : ℤ) + 1) ≠ 0 := fun h0 ↦
          hn_fac (by rw [TauCeti.quantumFactorial_succ, h0, mul_zero])
        rw [fDiv_def, fDiv_def, smul_mul_assoc, ← pow_succ, smul_smul]; congr 1
        change (TauCeti.quantumFactorial qi n)⁻¹ =
          TauCeti.quantumInteger qi ((n : ℤ) + 1) * (TauCeti.quantumFactorial qi (n + 1))⁻¹
        rw [TauCeti.quantumFactorial_succ]; field_simp [hn1]
      rw [hstep, mul_smul_comm, ← mul_assoc, ih hn_fac]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_mul, mul_assoc, hef,
        mul_add, hbf, ← mul_assoc (fDiv D q i n) (f D q i), hfd, smul_mul_assoc, smul_add]
      rw [add_assoc ((TauCeti.quantumInteger qi (((n + 1 : ℕ) : ℤ) + 1))⁻¹ •
        (fDiv D q i (n + 1) * (f D q i * e D q i))), ← mul_assoc (fDiv D q i (n + 1))]
      congr 1
      rw [← smul_add, ← mul_smul_comm (TauCeti.quantumInteger qi _), ← mul_add,
        ← one_smul K (cartanBrace D q i 0), ← TauCeti.quantumInteger_one hqi]
      have hbr := quantumInteger_smul_cartanBrace_add D q hqi0 ((n : ℤ) + 1) 1 (-((n : ℤ) + 1))
      rw [show -((n : ℤ) + 1) - 1 = 1 - ((n + 1 : ℕ) : ℤ) - 2 by push_cast; ring,
        show -((n : ℤ) + 1) + ((n : ℤ) + 1) = 0 by ring] at hbr
      rw [show 1 - ((n + 1 + 1 : ℕ) : ℤ) = -((n : ℤ) + 1) by push_cast; ring,
        add_comm (TauCeti.quantumInteger qi 1 • _), hbr, mul_smul_comm, smul_smul,
        show ((n : ℤ) + 1 + 1) = (((n + 1 : ℕ) : ℤ) + 1) by push_cast; ring,
        inv_mul_cancel₀ hint_ne, one_smul]

/-- **Lusztig's divided-power commutation formula** for same index $i \in I$. -/
theorem eDiv_mul_fDiv_same {i : I} (hqi : qRoot D q i - (qRoot D q i)⁻¹ ≠ 0) {m n : ℕ}
    (hm : TauCeti.quantumFactorial (qRoot D q i) m ≠ 0)
    (hn : TauCeti.quantumFactorial (qRoot D q i) n ≠ 0) :
    eDiv D q i m * fDiv D q i n = ∑ r ∈ Finset.range (min m n + 1),
      fDiv D q i (n - r) * cartanBinomial D q i (2 * (r : ℤ) - m - n) r *
        eDiv D q i (m - r) := by
  set qi := qRoot D q i
  have hqi0 := ne_zero_of_sub_inv_ne_zero hqi
  have hq0 : q ≠ 0 := by
    rintro rfl; dsimp only [qi] at hqi0
    rw [qRoot_def, zero_pow (D.symmetrizer_pos i).ne'] at hqi0; exact hqi0 rfl
  have he_bin (c : ℤ) (t : ℕ) :
      e D q i * cartanBinomial D q i c t = cartanBinomial D q i (c - 2) t * e D q i := by
    simpa [D.diag i, eDiv_one D q hqi] using (cartanBinomial_mul_eDiv D hq0 i i (c - 2) t 1).symm
  suffices hleft : eDiv D q i m * fDiv D q i n = ∑ r ∈ Finset.range (m + 1),
      if r ≤ n then
        fDiv D q i (n - r) * cartanBinomial D q i (2 * (r : ℤ) - m - n) r * eDiv D q i (m - r)
      else 0 by
    rw [hleft]; symm
    refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans
      (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.min_le_left m n))) fun r hr h ↦
        by simp [show ¬ r ≤ n by rw [Finset.mem_range] at hr h; omega])
    simp [Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (Nat.min_le_right m n)]
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_fac := TauCeti.quantumFactorial_ne_zero_of_le (Nat.le_succ m) hm
    have hm1_ne : TauCeti.quantumInteger qi ((m : ℤ) + 1) ≠ 0 := fun h0 ↦
      hm (by rw [TauCeti.quantumFactorial_succ, h0, mul_zero])
    have he_succ : eDiv D q i (m + 1) =
        (TauCeti.quantumInteger qi ((m : ℤ) + 1))⁻¹ • (e D q i * eDiv D q i m) := by
      rw [eDiv_def, eDiv_def, mul_smul_comm, ← pow_succ', smul_smul,
        TauCeti.quantumFactorial_succ, mul_inv, mul_comm]
    rw [he_succ, smul_mul_assoc, mul_assoc, ih hm_fac, Finset.mul_sum]
    let g : ℕ → QuantizedEnveloping D q := fun r ↦
      if r ≤ n then TauCeti.quantumInteger qi ((m + 1 - r : ℕ) : ℤ) •
        (fDiv D q i (n - r) * cartanBinomial D q i (2 * (r : ℤ) - m - n - 2) r *
          eDiv D q i (m + 1 - r)) else 0
    let h : ℕ → QuantizedEnveloping D q := fun r ↦
      if r + 1 ≤ n then fDiv D q i (n - (r + 1)) * (cartanBrace D q i ((r + 1 : ℕ) - n) *
        cartanBinomial D q i (2 * (r : ℤ) - m - n) r) * eDiv D q i (m - r) else 0
    have hterm (r : ℕ) (hr : r ∈ Finset.range (m + 1)) :
        e D q i * (if r ≤ n then fDiv D q i (n - r) * cartanBinomial D q i (2 * (r : ℤ) - m - n) r *
          eDiv D q i (m - r) else 0) = g r + h r := by
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      dsimp only [g, h]
      by_cases hrn : r ≤ n
      · simp only [hrn, ↓reduceIte]
        rw [← mul_assoc, ← mul_assoc,
          e_mul_fDiv_same D q hqi (TauCeti.quantumFactorial_ne_zero_of_le (Nat.sub_le n r) hn),
          add_mul, add_mul, mul_assoc (fDiv D q i (n - r)), he_bin,
          ← mul_assoc (fDiv D q i (n - r)), mul_assoc _ (e D q i)]
        have he_mul : e D q i * eDiv D q i (m - r) =
            TauCeti.quantumInteger qi ((m + 1 - r : ℕ) : ℤ) • eDiv D q i (m + 1 - r) := by
          have hsub : m + 1 - r = (m - r) + 1 := by omega
          have hmr1 := TauCeti.quantumFactorial_ne_zero_of_le (by omega : m + 1 - r ≤ m + 1) hm
          rw [hsub] at hmr1 ⊢
          have hint : TauCeti.quantumInteger qi (((m - r : ℕ) : ℤ) + 1) ≠ 0 := fun h0 ↦
            hmr1 (by rw [TauCeti.quantumFactorial_succ, h0, mul_zero])
          rw [eDiv_def, eDiv_def, mul_smul_comm, ← pow_succ', smul_smul]; congr 1
          change (TauCeti.quantumFactorial qi (m - r))⁻¹ =
            TauCeti.quantumInteger qi (((m - r : ℕ) + 1 : ℕ) : ℤ) *
              (TauCeti.quantumFactorial qi (m - r + 1))⁻¹
          rw [Nat.cast_add, Nat.cast_one, TauCeti.quantumFactorial_succ]; field_simp [hint]
        rw [he_mul, mul_smul_comm]; congr 1
        by_cases hlt : r + 1 ≤ n
        · simp only [show n - r ≠ 0 by omega, hlt, ↓reduceIte,
            show n - r - 1 = n - (r + 1) by omega,
            show 1 - ((n - r : ℕ) : ℤ) = ((r + 1 : ℕ) : ℤ) - n by omega, mul_assoc]
        · simp [show n - r = 0 by omega, hlt]
      · simp [hrn, show ¬ r + 1 ≤ n by omega]
    rw [Finset.sum_congr rfl hterm]; symm; rw [eq_inv_smul_iff₀ hm1_ne, Finset.smul_sum]
    refine (Finset.sum_range_succ_eq_sum_range_add (n := m + 1) (g := g) (h := h) ?_ ?_).trans ?_
    · simp [g]
    · intro k hk; dsimp only [g, h]; rw [Nat.add_sub_add_right]
      by_cases hkn : k + 1 ≤ n
      · simp only [hkn, ↓reduceIte]
        have hmid : TauCeti.quantumInteger qi ((m : ℤ) + 1) •
            cartanBinomial D q i (2 * ((k + 1 : ℕ) : ℤ) - (m + 1 : ℕ) - n) (k + 1) =
            TauCeti.quantumInteger qi ((m - k : ℕ) : ℤ) •
              cartanBinomial D q i (2 * ((k + 1 : ℕ) : ℤ) - m - n - 2) (k + 1) +
            cartanBrace D q i ((k + 1 : ℕ) - n) *
              cartanBinomial D q i (2 * (k : ℤ) - m - n) k := by
          set c : ℤ := 2 * ((k + 1 : ℕ) : ℤ) - (m + 1 : ℕ) - n
          rw [show 2 * ((k + 1 : ℕ) : ℤ) - m - n - 2 = c - 1 by dsimp [c]; ring,
            show 2 * (k : ℤ) - m - n = c - 1 by dsimp [c]; ring]
          have hbr := quantumInteger_smul_cartanBrace_add D q hqi0 ((m : ℤ) - k) ((k : ℤ) + 1) c
          rw [show ((m : ℤ) - k) + ((k : ℤ) + 1) = (m : ℤ) + 1 by ring,
            show c - ((k : ℤ) + 1) = c - 1 - k by ring,
            show c + ((m : ℤ) - k) = ((k + 1 : ℕ) : ℤ) - n by dsimp [c]; ring] at hbr
          have hfall1 : cartanFalling D q i (c - 1) (k + 1) =
              cartanBrace D q i (c - 1 - k) * cartanFalling D q i (c - 1) k := by
            rw [cartanFalling_succ, (commute_cartanBrace_cartanFalling D q i i _ _ _).eq]
          have hfall2 : cartanFalling D q i c (k + 1) =
              cartanBrace D q i c * cartanFalling D q i (c - 1) k := by
            simpa [sub_add_cancel] using (cartanBrace_mul_cartanFalling D q i (c - 1) k).symm
          have hk1_fac := TauCeti.quantumFactorial_ne_zero_of_le (by omega : k + 1 ≤ m + 1) hm
          have hk1_int : TauCeti.quantumInteger qi ((k : ℤ) + 1) ≠ 0 := fun h0 ↦
            hk1_fac (by rw [TauCeti.quantumFactorial_succ, h0, mul_zero])
          have hsc : (TauCeti.quantumFactorial qi (k + 1))⁻¹ *
              TauCeti.quantumInteger qi ((k : ℤ) + 1) = (TauCeti.quantumFactorial qi k)⁻¹ := by
            rw [TauCeti.quantumFactorial_succ]; field_simp [hk1_int]
          have hstep := congrArg (fun x ↦ (TauCeti.quantumFactorial qi (k + 1))⁻¹ •
            (x * cartanFalling D q i (c - 1) k)) hbr
          simp only [add_mul, smul_mul_assoc, smul_add, smul_smul] at hstep
          rw [cartanBinomial_def, cartanBinomial_def, cartanBinomial_def, hfall1, hfall2,
            mul_smul_comm, smul_smul, smul_smul, show ((m - k : ℕ) : ℤ) = (m : ℤ) - k by omega,
            mul_comm (TauCeti.quantumInteger qi ((m : ℤ) + 1)),
            mul_comm (TauCeti.quantumInteger qi ((m : ℤ) - k)), ← hsc]
          exact hstep.symm
        simpa only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul] using
          congrArg (fun x ↦ fDiv D q i (n - (k + 1)) * x * eDiv D q i (m - k)) hmid
      · simp [hkn]
    · simp [g]

private lemma serre_div_aux {qi : K} {m : ℕ} (hm : TauCeti.quantumFactorial qi m ≠ 0)
    {x y : QuantizedEnveloping D q} (hserre : quantumSerreTerm qi m x y = 0) :
    ∑ r ∈ Finset.range (m + 1), (-1 : K) ^ r •
      (((TauCeti.quantumFactorial qi (m - r))⁻¹ • x ^ (m - r)) * y *
        ((TauCeti.quantumFactorial qi r)⁻¹ • x ^ r)) = 0 := by
  have h := congrArg ((TauCeti.quantumFactorial qi m)⁻¹ • ·) hserre
  rw [quantumSerreTerm_def, Finset.smul_sum, smul_zero] at h
  rw [← h]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; congr 1
  have hfac :=
    inv_quantumFactorial_mul_quantumBinomial hm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
  linear_combination -(-1 : K) ^ r * hfac

/-- Divided-power positive quantum Serre relation. -/
theorem serre_eDiv {i j : I} (hij : i ≠ j)
    (hm : TauCeti.quantumFactorial (qRoot D q i) (serreExponent D i j) ≠ 0) :
    ∑ r ∈ Finset.range (serreExponent D i j + 1),
      (-1 : K) ^ r • (eDiv D q i (serreExponent D i j - r) * e D q j * eDiv D q i r) = 0 :=
  serre_div_aux D q hm (serre_e D q hij)

/-- Divided-power negative quantum Serre relation. -/
theorem serre_fDiv {i j : I} (hij : i ≠ j)
    (hm : TauCeti.quantumFactorial (qRoot D q i) (serreExponent D i j) ≠ 0) :
    ∑ r ∈ Finset.range (serreExponent D i j + 1),
      (-1 : K) ^ r • (fDiv D q i (serreExponent D i j - r) * f D q j * fDiv D q i r) = 0 :=
  serre_div_aux D q hm (serre_f D q hij)

private lemma pow_comm_scalar {A : Type w} [Semiring A] [Algebra K A] {c : K} {x u : A}
    (h : x * u = c • (u * x)) (r : ℕ) : x ^ r * u = c ^ r • (u * x ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, mul_assoc,
      smul_smul, pow_succ']

private lemma scalar_comm_pow {A : Type w} [Semiring A] [Algebra K A] {c : K} {u x : A}
    (h : u * x = c • (x * u)) (r : ℕ) : u * x ^ r = c ^ r • (x ^ r * u) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← mul_assoc, h, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
      ← mul_assoc, ← pow_succ', pow_succ']

private lemma qBinomial_add_pow {A : Type w} [Ring A] [Algebra K A] {qi : K} (hqi0 : qi ≠ 0)
    {x y : A} (hyx : y * x = qi ^ 2 • (x * y)) (r : ℕ) :
    (x + y) ^ r = ∑ s ∈ Finset.range (r + 1),
      (qi ^ (s * (r - s)) * TauCeti.quantumBinomial qi r s) • (x ^ s * y ^ (r - s)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hx_sum : ∑ s ∈ Finset.range (r + 1),
        x * ((qi ^ (s * (r - s)) * TauCeti.quantumBinomial qi r s) • (x ^ s * y ^ (r - s))) =
        ∑ s ∈ Finset.range (r + 1),
          (qi ^ (s * (r - s)) * TauCeti.quantumBinomial qi r s) • (x ^ (s + 1) * y ^ (r - s)) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [mul_smul_comm, ← mul_assoc, ← pow_succ']
    have hy_sum : ∑ s ∈ Finset.range (r + 1),
        y * ((qi ^ (s * (r - s)) * TauCeti.quantumBinomial qi r s) • (x ^ s * y ^ (r - s))) =
        ∑ s ∈ Finset.range (r + 1),
          (qi ^ (2 * s + s * (r - s)) * TauCeti.quantumBinomial qi r s) •
            (x ^ s * y ^ (r + 1 - s)) :=
      Finset.sum_congr rfl fun s hs ↦ by
        have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [mul_smul_comm, ← mul_assoc, scalar_comm_pow hyx, smul_mul_assoc, mul_assoc, ← pow_succ',
          show r - s + 1 = r + 1 - s by omega, smul_smul, ← pow_mul, mul_right_comm, ← pow_add,
          add_comm (s * (r - s))]
    rw [hx_sum, hy_sum, add_comm, ← Finset.sum_add_distrib]; symm
    refine (Finset.sum_range_succ_eq_sum_range_add (n := r + 1)
      (g := fun s ↦ (qi ^ (2 * s + s * (r - s)) * TauCeti.quantumBinomial qi r s) •
        (x ^ s * y ^ (r + 1 - s)))
      (h := fun s ↦ (qi ^ (s * (r - s)) * TauCeti.quantumBinomial qi r s) •
        (x ^ (s + 1) * y ^ (r - s))) (by simp) (fun k hk ↦ ?_)).trans (by simp)
    rw [Nat.add_sub_add_right, ← add_smul]; congr 1
    have hpas : TauCeti.quantumBinomial qi (r + 1) (k + 1) =
        qi ^ (-((r : ℤ) - k)) * TauCeti.quantumBinomial qi r k +
          qi ^ ((k : ℤ) + 1) * TauCeti.quantumBinomial qi r (k + 1) := by
      simpa only [TauCeti.quantumBinomial_inv, inv_zpow, ← zpow_neg, neg_neg] using
        TauCeti.quantumBinomial_succ_succ_zpow qi⁻¹ r k
    by_cases hkr : k < r
    · have h1 : qi ^ ((k + 1) * (r - k)) * qi ^ (-((r : ℤ) - k)) = qi ^ (k * (r - k)) := by
        rw [← zpow_natCast, ← zpow_add₀ hqi0, ← zpow_natCast]; congr 1; zify [hkr.le]; ring
      have h2 : qi ^ ((k + 1) * (r - k)) * qi ^ ((k : ℤ) + 1) =
          qi ^ (2 * (k + 1) + (k + 1) * (r - (k + 1))) := by
        rw [← zpow_natCast, ← zpow_add₀ hqi0, ← zpow_natCast]; congr 1
        have hs1 : ((r - (k + 1) : ℕ) : ℤ) = (r : ℤ) - ((k : ℤ) + 1) := by omega
        have hs2 : ((r - k : ℕ) : ℤ) = (r : ℤ) - k := by omega
        push_cast; rw [hs1, hs2]; ring
      rw [hpas, mul_add, ← mul_assoc, ← mul_assoc, h1, h2, add_comm]
    · have heq : k = r := by omega
      subst heq; simp

/-- Divided-power comultiplication for $E_i^{(r)}$. -/
theorem comul_eDiv {q : K} (hq : q ≠ 0) {i : I} {r : ℕ}
    (hr : TauCeti.quantumFactorial (qRoot D q i) r ≠ 0) :
    Coalgebra.comul (R := K) (eDiv D q i r) =
      ∑ s ∈ Finset.range (r + 1),
        (qRoot D q i) ^ (s * (r - s)) •
          ((eDiv D q i s * k D q i ^ (r - s)) ⊗ₜ[K] eDiv D q i (r - s)) := by
  have hqi0 : qRoot D q i ≠ 0 := by rw [qRoot_def]; exact pow_ne_zero _ hq
  have hyx : (k D q i ⊗ₜ[K] e D q i) * (e D q i ⊗ₜ[K] (1 : QuantizedEnveloping D q)) =
      (qRoot D q i) ^ 2 • ((e D q i ⊗ₜ[K] 1) * (k D q i ⊗ₜ[K] e D q i)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, k_mul_e,
      q_zpow_symm_eq_qRoot_zpow, D.diag i, zpow_two, sq, TensorProduct.smul_tmul']
  rw [eDiv_def, LinearMap.map_smul, ← comul_apply, map_pow, comul_apply, comul_e,
    qBinomial_add_pow hqi0 hyx r, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul,
    eDiv_def, smul_mul_assoc, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
  congr 1; rw [mul_left_comm, inv_quantumFactorial_mul_quantumBinomial hr
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; ring

/-- Divided-power comultiplication for $F_i^{(r)}$. -/
theorem comul_fDiv {q : K} (hq : q ≠ 0) {i : I} {r : ℕ}
    (hr : TauCeti.quantumFactorial (qRoot D q i) r ≠ 0) :
    Coalgebra.comul (R := K) (fDiv D q i r) =
      ∑ s ∈ Finset.range (r + 1),
        (qRoot D q i) ^ (s * (r - s)) •
          (fDiv D q i (r - s) ⊗ₜ[K] (fDiv D q i s * kInv D q i ^ (r - s))) := by
  have hqi0 : qRoot D q i ≠ 0 := by rw [qRoot_def]; exact pow_ne_zero _ hq
  have hyx : (f D q i ⊗ₜ[K] kInv D q i) * ((1 : QuantizedEnveloping D q) ⊗ₜ[K] f D q i) =
      (qRoot D q i) ^ 2 • ((1 ⊗ₜ[K] f D q i) * (f D q i ⊗ₜ[K] kInv D q i)) := by
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, kInv_mul_f,
      q_zpow_symm_eq_qRoot_zpow, D.diag i, zpow_two, sq, TensorProduct.tmul_smul]
  rw [fDiv_def, LinearMap.map_smul, ← comul_apply, map_pow, comul_apply, comul_f, add_comm,
    qBinomial_add_pow hqi0 hyx r, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul,
    fDiv_def, smul_mul_assoc, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
  congr 1; rw [mul_left_comm, inv_quantumFactorial_mul_quantumBinomial hr
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]

/-- Counit of $E_i^{(n)}$: $1$ if $n = 0$ and $0$ otherwise. -/
@[simp, grind =] theorem counit_eDiv (i : I) (n : ℕ) :
    Coalgebra.counit (R := K) (eDiv D q i n) = if n = 0 then 1 else 0 := by
  cases n with | zero => simp | succ n =>
    rw [eDiv_def, LinearMap.map_smul, ← counit_apply, map_pow, counit_apply, counit_e,
      zero_pow (Nat.succ_ne_zero n), smul_zero]; simp

/-- Counit of $F_i^{(n)}$: $1$ if $n = 0$ and $0$ otherwise. -/
@[simp, grind =] theorem counit_fDiv (i : I) (n : ℕ) :
    Coalgebra.counit (R := K) (fDiv D q i n) = if n = 0 then 1 else 0 := by
  cases n with | zero => simp | succ n =>
    rw [fDiv_def, LinearMap.map_smul, ← counit_apply, map_pow, counit_apply, counit_f,
      zero_pow (Nat.succ_ne_zero n), smul_zero]; simp

private lemma antipode_pow_aux {d : K} {x u v : QuantizedEnveloping D q}
    (hS : HopfAlgebra.antipode K x = -(u * v)) (hvu : v * u = d ^ 2 • (u * v)) (r : ℕ) :
    HopfAlgebra.antipode K (x ^ r) = ((-1 : K) ^ r * d ^ (r * (r - 1))) • (u ^ r * v ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hexp : r * (r - 1) + 2 * r = (r + 1) * r := by
      cases r with | zero => simp | succ n => simp only [Nat.add_sub_cancel]; ring
    nth_rw 1 [pow_succ' x r]
    rw [HopfAlgebra.antipode_mul_antidistrib, ih, hS, smul_mul_assoc, mul_neg, smul_neg, ← neg_smul,
      mul_assoc (u ^ r), ← mul_assoc (v ^ r), pow_comm_scalar hvu, smul_mul_assoc, mul_smul_comm,
      mul_assoc u, ← mul_assoc (u ^ r), ← pow_succ u r, ← pow_succ v r, smul_smul,
      Nat.add_sub_cancel]
    congr 1; rw [← pow_mul, ← neg_one_mul ((-1 : K) ^ r * _), ← mul_assoc (-1 : K),
      ← pow_succ' (-1 : K) r, mul_assoc, ← pow_add, hexp]

/-- Antipode of a raising divided power. -/
theorem antipode_eDiv (i : I) (r : ℕ) :
    HopfAlgebra.antipode K (eDiv D q i r) =
      ((-1 : K) ^ r * (qRoot D q i) ^ (r * (r - 1))) • (kInv D q i ^ r * eDiv D q i r) := by
  have hek : e D q i * kInv D q i = (qRoot D q i) ^ 2 • (kInv D q i * e D q i) := by
    rw [e_mul_kInv, q_zpow_symm_eq_qRoot_zpow, D.diag i, zpow_two, ← sq]
  rw [eDiv_def, LinearMap.map_smul, antipode_pow_aux D q (antipode_e D q i) hek r, mul_smul_comm,
    smul_comm]

/-- Antipode of a lowering divided power. -/
theorem antipode_fDiv (i : I) (r : ℕ) :
    HopfAlgebra.antipode K (fDiv D q i r) =
      ((-1 : K) ^ r * (qRoot D q i) ^ (-((r * (r - 1) : ℕ) : ℤ))) •
        (fDiv D q i r * k D q i ^ r) := by
  have hkf : k D q i * f D q i = (qRoot D q i)⁻¹ ^ 2 • (f D q i * k D q i) := by
    rw [k_mul_f, q_zpow_neg_symm_eq_qRoot_zpow, D.diag i, zpow_neg, zpow_two, ← sq, ← inv_pow]
  rw [fDiv_def, LinearMap.map_smul, antipode_pow_aux D q (antipode_f D q i) hkf r, smul_mul_assoc,
    smul_comm, zpow_neg, zpow_natCast, inv_pow]

/-- Signed Chevalley involution on raising divided powers. -/
@[simp] theorem chevalley_eDiv (i : I) (n : ℕ) :
    chevalley D q (eDiv D q i n) = (-1 : K) ^ n • fDiv D q i n := by
  rw [eDiv_def, fDiv_def, map_smul, map_pow, chevalley_e, ← neg_one_smul K (f D q i),
    smul_pow, smul_comm]

/-- Signed Chevalley involution on lowering divided powers. -/
@[simp] theorem chevalley_fDiv (i : I) (n : ℕ) :
    chevalley D q (fDiv D q i n) = (-1 : K) ^ n • eDiv D q i n := by
  rw [fDiv_def, eDiv_def, map_smul, map_pow, chevalley_f, ← neg_one_smul K (e D q i),
    smul_pow, smul_comm]

/-- Cartan involution on raising divided powers. -/
@[simp] theorem cartanInvolution_eDiv (i : I) (n : ℕ) :
    cartanInvolution D q (eDiv D q i n) = fDiv D q i n := by
  rw [eDiv_def, fDiv_def, map_smul, map_pow, cartanInvolution_e]

/-- Cartan involution on lowering divided powers. -/
@[simp] theorem cartanInvolution_fDiv (i : I) (n : ℕ) :
    cartanInvolution D q (fDiv D q i n) = eDiv D q i n := by
  rw [fDiv_def, eDiv_def, map_smul, map_pow, cartanInvolution_f]

/-- Cartan involution on Cartan binomial elements. -/
@[simp] theorem cartanInvolution_cartanBinomial (i : I) (c : ℤ) (t : ℕ) :
    cartanInvolution D q (cartanBinomial D q i c t) =
      (-1 : K) ^ t • cartanBinomial D q i ((t : ℤ) - 1 - c) t := by
  have hbr (d : ℤ) : cartanInvolution D q (cartanBrace D q i d) = -cartanBrace D q i (-d) := by
    rw [cartanBrace_def, cartanBrace_def, map_smul, map_sub, map_smul, map_smul,
      cartanInvolution_k, cartanInvolution_kInv, neg_neg, ← smul_neg, neg_sub]
  have hfall : cartanInvolution D q (cartanFalling D q i c t) =
      (-1 : K) ^ t • cartanFalling D q i ((t : ℤ) - 1 - c) t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [cartanFalling_succ, map_mul, ih, hbr, mul_neg, smul_mul_assoc, ← neg_smul,
        (commute_cartanBrace_cartanFalling D q i i _ _ _).eq.symm,
        show -(c - (t : ℤ)) = ((t : ℤ) - 1 - c) + 1 by ring, cartanBrace_mul_cartanFalling,
        show ((t + 1 : ℕ) : ℤ) - 1 - c = ((t : ℤ) - 1 - c) + 1 by push_cast; ring]
      congr 1; rw [pow_succ', neg_one_mul]
  rw [cartanBinomial_def, cartanBinomial_def, map_smul, hfall, smul_comm]

-- Non-vacuity and non-degeneracy witness
example : qRoot sl2Datum genericV () - (qRoot sl2Datum genericV ())⁻¹ ≠ 0 :=
  qRoot_genericV_sub_inv_ne_zero sl2Datum ()

end DividedPowerCalculus

end PaperLib.DrinfeldJimbo.Lusztig
