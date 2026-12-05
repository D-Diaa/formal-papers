module

public import PaperLib.Algebra.QuantumGroup.DrinfeldJimbo
public import PaperLib.Algebra.QuantumGroup.QuantumMatrix
public import PaperLib.Analysis.LocallyCompactQuantumGroups.CompactHaar.Basic
public import Mathlib.Algebra.Star.TensorProduct
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import TauCeti.Algebra.HopfAlgebra.Star
public import TauCeti.LinearAlgebra.Matrix.Cartan.Symmetrizable
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.QuantumGroups.UqSl2.Basic
public import TauCeti.QuantumGroups.UqSl2.Hopf

import all PaperLib.Algebra.QuantumGroup.DrinfeldJimbo
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hopf Structure, Lusztig Integral Forms, Highest-Weight Modules, and Compact $\mathrm{SU}_q(2)$

Extending `DrinfeldJimbo.QuantizedEnveloping`, this module establishes quantum Serre commutation
identities, the unconditional Hopf algebra structure on $U_q(D)$, rank-one Hopf intertwining with
`TauCeti.UqSl2` (`q ≠ 0`), Lusztig divided powers and $\mathbb{Z}$-form for generic $q$, type-1
integrable modules and Verma quotients, compact $\mathcal{O}(\mathrm{SU}_q(2))$ with
spin-$\tfrac{1}{2}$ Haar orthogonality, and non-degenerate witnesses in types $A_2$, $B_2$, and
$\mathrm{SU}_q(2)$.

## Main declarations

* Quantum Serre identities: `quantumSerreTerm_add_right`, `quantumSerreTerm_smul`,
  `quantumSerreTerm_op`, `quantumSerreTerm_add_left_eq_left`, `quantumSerreTerm_add_left_eq_right`,
  `quantumSerreTerm_mul_left`.
* Hopf algebra & rank-1 map: `adjoin_range_generator`, `instNontrivial`, `comul`, `instBialgebra`,
  `antipodeOp`, `instHopfAlgebra`, `antipode`, `uqSl2AlgEquiv_{counit,comul,antipode}`.
* Lusztig $\mathbb{Z}$-form: `quantumFactorial_qRoot_ne_zero`, `qRoot_pow_sub_inv_ne_zero`,
  `eDivPow`, `fDivPow`, `cartanBinomial`, `lusztigSubalgebra`, `chevalley_mem_lusztigSubalgebra`.
* Highest-weight modules: `IsHighestWeightVector`, `weightSpace`, `IsTypeOneModule`,
  `IsIntegrableModule`, `VermaModule`, `IntegrableQuotient`, `vermaLift`, `integrableLift`.
* Compact $\mathrm{SU}_q(2)$ & witnesses: `QuantumSU2`, `QuantumSU2.instStar{Ring,Coalgebra}`,
  `QuantumSU2.haar_star_mul_fundMatrix`, `sl3Datum`, `sl3FundRep`, `so5Datum`,
  `sl3FundRep_highestWeight_typeOne_integrable`, `sl3_two_rat_eDivPow_mem_and_ne_zero`,
  `quantumSU2_two_a_mul_b_ne_b_mul_a`.
-/

public noncomputable section

open scoped TensorProduct

namespace QuantizedEnveloping

open PaperLib
open DrinfeldJimbo

/-! ### 1. Quantum Serre $q$-commutation and opposite-algebra identities -/

section QuantumSerre

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]

/-- Right additivity of `DrinfeldJimbo.quantumSerreTerm` in its second algebra argument. -/
theorem quantumSerreTerm_add_right (qi : K) (m : ℕ) (x y₁ y₂ : A) :
    quantumSerreTerm qi m x (y₁ + y₂) =
      quantumSerreTerm qi m x y₁ + quantumSerreTerm qi m x y₂ :=
  DrinfeldJimbo.quantumSerreTerm_add_right qi m x y₁ y₂

/-- Homogeneous scalar scaling of `DrinfeldJimbo.quantumSerreTerm`. -/
theorem quantumSerreTerm_smul (qi a b : K) (m : ℕ) (x y : A) :
    quantumSerreTerm qi m (a • x) (b • y) =
      (a ^ m * b) • quantumSerreTerm qi m x y :=
  DrinfeldJimbo.quantumSerreTerm_smul qi a b m x y

open MulOpposite in
/-- Opposite-algebra reversal identity for `DrinfeldJimbo.quantumSerreTerm`. -/
theorem quantumSerreTerm_op (qi : K) (m : ℕ) (x y : A) :
    quantumSerreTerm qi m (op x) (op y) =
      (-1 : K) ^ m • op (quantumSerreTerm qi m x y) :=
  DrinfeldJimbo.quantumSerreTerm_op qi m x y

/-- Shift invariance of `DrinfeldJimbo.quantumSerreTerm` under $q$-commutation on the left
summand. -/
theorem quantumSerreTerm_add_left_eq_left {qi : K} (hqi : qi ≠ 0) (m : ℕ)
    {x y z : A} (hyx : y * x = qi ^ 2 • (x * y)) (hyz : y * z = qi ^ ((1 : ℤ) - m) • (z * y)) :
    quantumSerreTerm qi m (x + y) z = quantumSerreTerm qi m x z :=
  DrinfeldJimbo.quantumSerreTerm_add_left_eq_left hqi m hyx hyz

/-- Shift invariance of `DrinfeldJimbo.quantumSerreTerm` under $q$-commutation on the right
summand. -/
theorem quantumSerreTerm_add_left_eq_right {qi : K} (hqi : qi ≠ 0) (m : ℕ)
    {x y z : A} (hyx : y * x = qi ^ 2 • (x * y)) (hzx : z * x = qi ^ ((1 : ℤ) - m) • (x * z)) :
    quantumSerreTerm qi m (x + y) z = quantumSerreTerm qi m y z :=
  DrinfeldJimbo.quantumSerreTerm_add_left_eq_right hqi m hyx hzx

private lemma mul_pow_comm_scalar {c : K} {u x : A} (h : x * u = c • (u * x)) (n : ℕ) :
    x * u ^ n = c ^ n • (u ^ n * x) := by
  induction n with | zero => simp | succ n ih =>
    rw [pow_succ', ← mul_assoc, h, smul_mul_assoc, mul_assoc, ih, mul_smul_comm, smul_smul,
      pow_succ', mul_assoc]

/-- Left scaling cancellation in `DrinfeldJimbo.quantumSerreTerm` under $q$-commutation. -/
theorem quantumSerreTerm_mul_left {qi : K} (hqi : qi ≠ 0) (m : ℕ)
    {u v x y : A} (huv : Commute u v) (hxu : x * u = qi ^ 2 • (u * x))
    (hxv : x * v = qi ^ ((1 : ℤ) - m) • (v * x)) (hyu : y * u = qi ^ ((1 : ℤ) - m) • (u * y)) :
    quantumSerreTerm qi m (u * x) (v * y) = u ^ m * v * quantumSerreTerm qi m x y :=
  DrinfeldJimbo.quantumSerreTerm_mul_left hqi m huv hxu hxv hyu

end QuantumSerre

/-! ### 2. Hopf algebra structure on `DrinfeldJimbo.QuantizedEnveloping D q` -/

section Core

variable {I : Type*} (D : TauCeti.SymmetrizableDatum I) {K : Type*} [Field K]

/-- The images of `DrinfeldJimbo.generator D q` generate `DrinfeldJimbo.QuantizedEnveloping D q`
as a `K`-algebra. -/
theorem adjoin_range_generator (q : K) :
    Algebra.adjoin K (Set.range (DrinfeldJimbo.generator D q)) = ⊤ :=
  DrinfeldJimbo.adjoin_range_generator D q

/-- `DrinfeldJimbo.QuantizedEnveloping D q` is nontrivial over every field `K`. -/
theorem instNontrivial (q : K) : Nontrivial (DrinfeldJimbo.QuantizedEnveloping D q) :=
  DrinfeldJimbo.instNontrivial D q

section Hopf

variable (q : K)

/-- Coproduct `Δ : U_q(D) →ₐ[K] U_q(D) ⊗[K] U_q(D)` for `U_q(D)`. -/
def comul : DrinfeldJimbo.QuantizedEnveloping D q →ₐ[K]
    DrinfeldJimbo.QuantizedEnveloping D q ⊗[K] DrinfeldJimbo.QuantizedEnveloping D q :=
  DrinfeldJimbo.comul D q

/-- Bialgebra structure on `DrinfeldJimbo.QuantizedEnveloping D q`. -/
@[instance_reducible] def instBialgebra :
    Bialgebra K (DrinfeldJimbo.QuantizedEnveloping D q) :=
  DrinfeldJimbo.instBialgebra D q

/-- Antipode on `DrinfeldJimbo.QuantizedEnveloping D q` as an algebra homomorphism into the opposite
algebra. -/
def antipodeOp :
    DrinfeldJimbo.QuantizedEnveloping D q →ₐ[K] (DrinfeldJimbo.QuantizedEnveloping D q)ᵐᵒᵖ :=
  DrinfeldJimbo.antipodeOp D q

/-- Hopf algebra structure on `DrinfeldJimbo.QuantizedEnveloping D q`. -/
@[instance_reducible] def instHopfAlgebra :
    HopfAlgebra K (DrinfeldJimbo.QuantizedEnveloping D q) :=
  DrinfeldJimbo.instHopfAlgebra D q

/-- Linear antipode map `S : U_q(D) →ₗ[K] U_q(D)`. -/
@[expose] def antipode :
    DrinfeldJimbo.QuantizedEnveloping D q →ₗ[K] DrinfeldJimbo.QuantizedEnveloping D q :=
  DrinfeldJimbo.antipode D q

/-- Coproduct of `e D q i`. -/
@[grind =] theorem comul_e (i : I) :
    Coalgebra.comul (R := K) (e D q i) = e D q i ⊗ₜ[K] 1 + k D q i ⊗ₜ[K] e D q i :=
  DrinfeldJimbo.comul_e D q i

/-- Coproduct of `f D q i`. -/
@[grind =] theorem comul_f (i : I) :
    Coalgebra.comul (R := K) (f D q i) = f D q i ⊗ₜ[K] kInv D q i + 1 ⊗ₜ[K] f D q i :=
  DrinfeldJimbo.comul_f D q i

/-- Coproduct of `k D q i`. -/
@[grind =] theorem comul_k (i : I) :
    Coalgebra.comul (R := K) (k D q i) = k D q i ⊗ₜ[K] k D q i := DrinfeldJimbo.comul_k D q i

/-- Coproduct of `kInv D q i`. -/
@[grind =] theorem comul_kInv (i : I) :
    Coalgebra.comul (R := K) (kInv D q i) = kInv D q i ⊗ₜ[K] kInv D q i :=
  DrinfeldJimbo.comul_kInv D q i

/-- Coproduct of any generator `g : DrinfeldJimbo.Generator I`. -/
theorem comul_generator (g : DrinfeldJimbo.Generator I) :
    Coalgebra.comul (R := K) (DrinfeldJimbo.generator D q g) = match g with
      | .e i => e D q i ⊗ₜ[K] 1 + k D q i ⊗ₜ[K] e D q i
      | .f i => f D q i ⊗ₜ[K] kInv D q i + 1 ⊗ₜ[K] f D q i
      | .k i => k D q i ⊗ₜ[K] k D q i | .kInv i => kInv D q i ⊗ₜ[K] kInv D q i :=
  DrinfeldJimbo.comul_generator D q g

/-- Antipode of `e D q i`. -/
@[grind =] theorem antipode_e (i : I) :
    HopfAlgebra.antipode K (e D q i) = -(kInv D q i * e D q i) := DrinfeldJimbo.antipode_e D q i

/-- Antipode of `f D q i`. -/
@[grind =] theorem antipode_f (i : I) :
    HopfAlgebra.antipode K (f D q i) = -(f D q i * k D q i) := DrinfeldJimbo.antipode_f D q i

/-- Antipode of `k D q i`. -/
@[grind =] theorem antipode_k (i : I) :
    HopfAlgebra.antipode K (k D q i) = kInv D q i := DrinfeldJimbo.antipode_k D q i

/-- Antipode of `kInv D q i`. -/
@[grind =] theorem antipode_kInv (i : I) :
    HopfAlgebra.antipode K (kInv D q i) = k D q i := DrinfeldJimbo.antipode_kInv D q i

/-- Antipode of any generator `g : DrinfeldJimbo.Generator I`. -/
theorem antipode_generator (g : DrinfeldJimbo.Generator I) :
    HopfAlgebra.antipode K (DrinfeldJimbo.generator D q g) = match g with
      | .e i => -(kInv D q i * e D q i) | .f i => -(f D q i * k D q i)
      | .k i => kInv D q i | .kInv i => k D q i := DrinfeldJimbo.antipode_generator D q g

/-- `comul D q` agrees with `Coalgebra.comul`. -/
@[simp] theorem comul_apply (x : DrinfeldJimbo.QuantizedEnveloping D q) :
    comul D q x = Coalgebra.comul x := DrinfeldJimbo.comul_apply D q x

/-- `antipode D q` agrees with `HopfAlgebra.antipode K`. -/
@[simp] theorem antipode_apply (x : DrinfeldJimbo.QuantizedEnveloping D q) :
    antipode D q x = HopfAlgebra.antipode K x := DrinfeldJimbo.antipode_apply D q x

/-- `antipodeOp D q` agrees with `MulOpposite.op ∘ HopfAlgebra.antipode K`. -/
@[simp] theorem antipodeOp_apply (x : DrinfeldJimbo.QuantizedEnveloping D q) :
    antipodeOp D q x = MulOpposite.op (HopfAlgebra.antipode K x) :=
  DrinfeldJimbo.antipodeOp_apply D q x

end Hopf

/-! ### 3. Lusztig divided powers and integral subalgebra -/

section Lusztig

variable (q : K)

private def cartanNum (i : I) (c : ℤ) : ℕ → DrinfeldJimbo.QuantizedEnveloping D q
  | 0 => 1
  | t + 1 => cartanNum i c t *
      (qRoot D q i ^ (c - t) • k D q i - qRoot D q i ^ (-(c - t)) • kInv D q i)

private lemma cartanNum_comm_linear (i : I) (c : ℤ) (a b : K) (t : ℕ) :
    cartanNum D q i c t * (a • k D q i - b • kInv D q i) =
      (a • k D q i - b • kInv D q i) * cartanNum D q i c t := by
  induction t with | zero => simp [cartanNum] | succ t ih =>
    have hc (x y : K) : (x • k D q i - y • kInv D q i) * (a • k D q i - b • kInv D q i) =
        (a • k D q i - b • kInv D q i) * (x • k D q i - y • kInv D q i) := by
      simp only [sub_mul, mul_sub, smul_mul_smul_comm]
      rw [mul_comm x a, mul_comm y b, mul_comm x b, mul_comm y a, k_mul_kInv_comm D q i i]; abel
    rw [cartanNum, mul_assoc, hc, ← mul_assoc, ih, mul_assoc]

private lemma cartanNum_succ' (i : I) (c : ℤ) (t : ℕ) : cartanNum D q i c (t + 1) =
    (qRoot D q i ^ c • k D q i - qRoot D q i ^ (-c) • kInv D q i) * cartanNum D q i (c - 1) t := by
  induction t with | zero => simp [cartanNum] | succ t ih =>
    rw [cartanNum, ih, mul_assoc, cartanNum]; congr 2; congr 2 <;> congr 1 <;> push_cast <;> ring

private lemma neg_one_pow_zsmul {n : ℕ} (x : DrinfeldJimbo.QuantizedEnveloping D q) :
    (-1 : K) ^ n • x = ((-1 : ℤ) ^ n : ℤ) • x := by rw [← Int.cast_smul_eq_zsmul K]; simp

section Generic

variable (hq : TauCeti.IsGenericQuantumParameter q)
include hq

/-- For generic `q`, every root-scaled parameter `q_i = q^{d_i}` is also generic. -/
theorem isGenericQuantumParameter_qRoot (i : I) :
    TauCeti.IsGenericQuantumParameter (qRoot D q i) := by
  rw [qRoot_def]; exact hq.pow (D.symmetrizer_pos i)

/-- For generic `q`, `[n]_{q_i}! ≠ 0` for every `i : I` and `n : ℕ`. -/
theorem quantumFactorial_qRoot_ne_zero (i : I) (n : ℕ) :
    TauCeti.quantumFactorial (qRoot D q i) n ≠ 0 :=
  TauCeti.quantumFactorial_ne_zero (isGenericQuantumParameter_qRoot D q hq i) n

/-- For generic `q`, `q_i^{r + 1} - q_i^{-(r + 1)} ≠ 0` for every `i : I` and `r : ℕ`. -/
theorem qRoot_pow_sub_inv_ne_zero (i : I) (r : ℕ) :
    qRoot D q i ^ (r + 1) - (qRoot D q i ^ (r + 1))⁻¹ ≠ 0 :=
  ((isGenericQuantumParameter_qRoot D q hq i).pow (Nat.succ_pos r)).sub_inv_ne_zero

/-- Lusztig divided power `E_i^{(n)} = ([n]_{q_i}!)⁻¹ • E_i^n` for generic `q`. -/
def eDivPow (i : I) (n : ℕ) : DrinfeldJimbo.QuantizedEnveloping D q :=
  ((Units.mk0 (TauCeti.quantumFactorial (qRoot D q i) n)
    (quantumFactorial_qRoot_ne_zero D q hq i n))⁻¹ : K) • e D q i ^ n

/-- Lusztig divided power `F_i^{(n)} = ([n]_{q_i}!)⁻¹ • F_i^n` for generic `q`. -/
def fDivPow (i : I) (n : ℕ) : DrinfeldJimbo.QuantizedEnveloping D q :=
  ((Units.mk0 (TauCeti.quantumFactorial (qRoot D q i) n)
    (quantumFactorial_qRoot_ne_zero D q hq i n))⁻¹ : K) • f D q i ^ n

/-- Formula for `eDivPow`. -/
theorem eDivPow_def (i : I) (n : ℕ) :
    eDivPow D q hq i n = (TauCeti.quantumFactorial (qRoot D q i) n)⁻¹ • e D q i ^ n := by
  dsimp only [eDivPow]; rfl

/-- Formula for `fDivPow`. -/
theorem fDivPow_def (i : I) (n : ℕ) :
    fDivPow D q hq i n = (TauCeti.quantumFactorial (qRoot D q i) n)⁻¹ • f D q i ^ n := by
  dsimp only [fDivPow]; rfl

/-- Degree-`0` divided power `E_i^{(0)} = 1`. -/
@[simp, grind =] theorem eDivPow_zero (i : I) : eDivPow D q hq i 0 = 1 := by
  simp [eDivPow_def, TauCeti.quantumFactorial_zero]

/-- Degree-`0` divided power `F_i^{(0)} = 1`. -/
@[simp, grind =] theorem fDivPow_zero (i : I) : fDivPow D q hq i 0 = 1 := by
  simp [fDivPow_def, TauCeti.quantumFactorial_zero]

/-- Degree-`1` divided power `E_i^{(1)} = E_i`. -/
@[simp, grind =] theorem eDivPow_one (i : I) : eDivPow D q hq i 1 = e D q i := by
  rw [eDivPow_def, TauCeti.quantumFactorial_one, TauCeti.quantumInteger_one
    (isGenericQuantumParameter_qRoot D q hq i).sub_inv_ne_zero, inv_one, one_smul, pow_one]

/-- Degree-`1` divided power `F_i^{(1)} = F_i`. -/
@[simp, grind =] theorem fDivPow_one (i : I) : fDivPow D q hq i 1 = f D q i := by
  rw [fDivPow_def, TauCeti.quantumFactorial_one, TauCeti.quantumInteger_one
    (isGenericQuantumParameter_qRoot D q hq i).sub_inv_ne_zero, inv_one, one_smul, pow_one]

/-- Cartan commutation with `E_i^{(n)}`. -/
theorem k_mul_eDivPow (j i : I) (n : ℕ) : k D q j * eDivPow D q hq i n =
    (q ^ D.symmetrizedMatrix j i) ^ n • (eDivPow D q hq i n * k D q j) := by
  rw [eDivPow_def, mul_smul_comm, smul_mul_assoc,
    mul_pow_comm_scalar (A := DrinfeldJimbo.QuantizedEnveloping D q) (k_mul_e D q j i) n, smul_comm]

/-- Cartan commutation with `F_i^{(n)}`. -/
theorem k_mul_fDivPow (j i : I) (n : ℕ) : k D q j * fDivPow D q hq i n =
    (q ^ (-D.symmetrizedMatrix j i)) ^ n • (fDivPow D q hq i n * k D q j) := by
  rw [fDivPow_def, mul_smul_comm, smul_mul_assoc,
    mul_pow_comm_scalar (A := DrinfeldJimbo.QuantizedEnveloping D q) (k_mul_f D q j i) n, smul_comm]

/-- Action of `DrinfeldJimbo.chevalley` on `eDivPow`. -/
@[simp, grind =] theorem chevalley_eDivPow (i : I) (n : ℕ) :
    chevalley D q (eDivPow D q hq i n) = (-1 : K) ^ n • fDivPow D q hq i n := by
  rw [eDivPow_def, fDivPow_def, map_smul, map_pow, chevalley_e, ← neg_one_smul K (f D q i),
    smul_pow, smul_comm]

/-- Action of `DrinfeldJimbo.chevalley` on `fDivPow`. -/
@[simp, grind =] theorem chevalley_fDivPow (i : I) (n : ℕ) :
    chevalley D q (fDivPow D q hq i n) = (-1 : K) ^ n • eDivPow D q hq i n := by
  rw [eDivPow_def, fDivPow_def, map_smul, map_pow, chevalley_f, ← neg_one_smul K (e D q i),
    smul_pow, smul_comm]

/-- Lusztig's quantum Cartan binomial $\begin{bmatrix} K_i; c \\ t \end{bmatrix}_{q_i}$ for
generic `q`. -/
def cartanBinomial (i : I) (c : ℤ) (t : ℕ) : DrinfeldJimbo.QuantizedEnveloping D q :=
  (∏ r ∈ Finset.range t, ((Units.mk0 (qRoot D q i ^ (r + 1) - (qRoot D q i ^ (r + 1))⁻¹)
    (qRoot_pow_sub_inv_ne_zero D q hq i r))⁻¹ : K)) • cartanNum D q i c t

private lemma cartanBinomial_def (i : I) (c : ℤ) (t : ℕ) : cartanBinomial D q hq i c t =
    (∏ r ∈ Finset.range t, (qRoot D q i ^ (r + 1) - (qRoot D q i ^ (r + 1))⁻¹)⁻¹) •
      cartanNum D q i c t := by dsimp only [cartanBinomial]; rfl

/-- Degree-`0` Cartan binomial equals `1`. -/
@[simp, grind =] theorem cartanBinomial_zero (i : I) (c : ℤ) :
    cartanBinomial D q hq i c 0 = 1 := by simp [cartanBinomial_def, cartanNum]

/-- Step recurrence for `cartanBinomial`. -/
theorem cartanBinomial_succ (i : I) (c : ℤ) (t : ℕ) : cartanBinomial D q hq i c (t + 1) =
    cartanBinomial D q hq i c t * ((qRoot D q i ^ (t + 1) - (qRoot D q i ^ (t + 1))⁻¹)⁻¹ •
      (qRoot D q i ^ (c - t) • k D q i - qRoot D q i ^ (-(c - t)) • kInv D q i)) := by
  simp only [cartanBinomial_def, cartanNum, Finset.prod_range_succ, smul_mul_smul_comm]

/-- Cartan generators commute with all Cartan binomials. -/
theorem k_mul_cartanBinomial (j i : I) (c : ℤ) (t : ℕ) :
    k D q j * cartanBinomial D q hq i c t = cartanBinomial D q hq i c t * k D q j := by
  induction t with | zero => simp | succ t ih =>
    rw [cartanBinomial_succ, ← mul_assoc, ih, mul_assoc, mul_assoc]; congr 1
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, k_mul_k D q j i,
      k_mul_kInv_comm D q j i]

/-- Action of `DrinfeldJimbo.chevalley` on Cartan binomials. -/
@[simp, grind =] theorem chevalley_cartanBinomial (i : I) (c : ℤ) (t : ℕ) :
    chevalley D q (cartanBinomial D q hq i c t) =
      (-1 : K) ^ t • cartanBinomial D q hq i ((t : ℤ) - 1 - c) t := by
  suffices h : chevalley D q (cartanNum D q i c t) =
      (-1 : K) ^ t • cartanNum D q i ((t : ℤ) - 1 - c) t by
    rw [cartanBinomial_def, cartanBinomial_def, map_smul, h, smul_comm]
  induction t with | zero => simp [cartanNum] | succ t ih =>
    rw [cartanNum, map_mul, ih, map_sub, map_smul, map_smul, chevalley_k, chevalley_kInv,
      show qRoot D q i ^ (c - t) • kInv D q i - qRoot D q i ^ (-(c - t)) • k D q i =
          (-1 : K) • (qRoot D q i ^ (((t + 1 : ℕ) : ℤ) - 1 - c) • k D q i -
            qRoot D q i ^ (-(((t + 1 : ℕ) : ℤ) - 1 - c)) • kInv D q i) by
        rw [show -(c - (t : ℤ)) = ((t + 1 : ℕ) : ℤ) - 1 - c by push_cast; ring,
          show -(((t + 1 : ℕ) : ℤ) - 1 - c) = c - (t : ℤ) by push_cast; ring, neg_one_smul,
          neg_sub], smul_mul_smul_comm, ← pow_succ, cartanNum_comm_linear]
    congr 1; rw [cartanNum_succ']; congr 2; push_cast; ring

/-- Lusztig's integral subalgebra generated over `ℤ` by divided powers, Cartan generators, and
Cartan binomials for generic `q`. -/
def lusztigSubalgebra : Subalgebra ℤ (DrinfeldJimbo.QuantizedEnveloping D q) :=
  Algebra.adjoin ℤ ((Set.range fun p : I × ℕ ↦ eDivPow D q hq p.1 p.2) ∪
    (Set.range fun p : I × ℕ ↦ fDivPow D q hq p.1 p.2) ∪ Set.range (k D q) ∪
    Set.range (kInv D q) ∪ (Set.range fun p : I × ℤ × ℕ ↦ cartanBinomial D q hq p.1 p.2.1 p.2.2))

/-- `lusztigSubalgebra` is stable under `DrinfeldJimbo.chevalley` for generic `q`. -/
theorem chevalley_mem_lusztigSubalgebra {x : DrinfeldJimbo.QuantizedEnveloping D q}
    (hx : x ∈ lusztigSubalgebra D q hq) :
    chevalley D q x ∈ lusztigSubalgebra D q hq := by
  refine Algebra.adjoin_induction ?_
    (fun r ↦ by change chevalley D q (r : DrinfeldJimbo.QuantizedEnveloping D q) ∈ _
                rw [map_intCast]; exact (lusztigSubalgebra D q hq).intCast_mem r)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact (lusztigSubalgebra D q hq).add_mem ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact (lusztigSubalgebra D q hq).mul_mem ha hb) hx
  rintro _ ((((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨⟨i, c, t⟩, rfl⟩)
  · rw [chevalley_eDivPow, neg_one_pow_zsmul]; exact (lusztigSubalgebra D q hq).smul_mem
      (Algebra.subset_adjoin (.inl (.inl (.inl (.inr ⟨⟨i, n⟩, rfl⟩))))) _
  · rw [chevalley_fDivPow, neg_one_pow_zsmul]; exact (lusztigSubalgebra D q hq).smul_mem
      (Algebra.subset_adjoin (.inl (.inl (.inl (.inl ⟨⟨i, n⟩, rfl⟩))))) _
  · rw [chevalley_k]; exact Algebra.subset_adjoin (.inl (.inr ⟨i, rfl⟩))
  · rw [chevalley_kInv]; exact Algebra.subset_adjoin (.inl (.inl (.inr ⟨i, rfl⟩)))
  · rw [chevalley_cartanBinomial, neg_one_pow_zsmul]; exact (lusztigSubalgebra D q hq).smul_mem
      (Algebra.subset_adjoin (.inr ⟨(i, (t : ℤ) - 1 - c, t), rfl⟩)) _

end Generic

end Lusztig

/-! ### 4. Type-1 integrable highest-weight modules, Verma modules, and integrable quotients -/

section HighestWeight

variable (q : K)

/-- Type-1 weight character `i ↦ q^{d_i λ_i}` associated to an integral weight `λ : I → ℤ`. -/
def typeOneWeight (lam : I → ℤ) : I → K := fun i ↦ q ^ ((D.symmetrizer i : ℤ) * lam i)

/-- Evaluation of `typeOneWeight`. -/
@[simp, grind =] theorem typeOneWeight_apply (lam : I → ℤ) (i : I) :
    typeOneWeight D q lam i = q ^ ((D.symmetrizer i : ℤ) * lam i) := by rfl

/-- Nonzero vector `v : V` satisfying `E_i • v = 0` and `K_i • v = μ_i • v` for all `i`. -/
def IsHighestWeightVector {V : Type*} [AddCommGroup V] [Module K V]
    [Module (DrinfeldJimbo.QuantizedEnveloping D q) V] (μ : I → K) (v : V) : Prop :=
  v ≠ 0 ∧ (∀ i : I, e D q i • v = 0) ∧ (∀ i : I, k D q i • v = μ i • v)

/-- Characterization of `IsHighestWeightVector`. -/
@[simp] theorem isHighestWeightVector_iff {V : Type*} [AddCommGroup V] [Module K V]
    [Module (DrinfeldJimbo.QuantizedEnveloping D q) V] (μ : I → K) (v : V) :
    IsHighestWeightVector D q μ v ↔
      v ≠ 0 ∧ (∀ i : I, e D q i • v = 0) ∧ (∀ i : I, k D q i • v = μ i • v) := Iff.rfl

section WeightModules

variable (V : Type*) [AddCommGroup V] [Module K V]
  [Module (DrinfeldJimbo.QuantizedEnveloping D q) V]
  [IsScalarTower K (DrinfeldJimbo.QuantizedEnveloping D q) V]

/-- Joint Cartan weight space `{v ∈ V | ∀ i, K_i • v = μ_i • v}`. -/
def weightSpace (μ : I → K) : Submodule K V where
  carrier := {v : V | ∀ i : I, k D q i • v = μ i • v}
  add_mem' ha hb i := by rw [smul_add, ha i, hb i, smul_add]
  zero_mem' _ := by simp
  smul_mem' _ _ hv i := by rw [smul_comm, hv i, smul_comm]

/-- Membership criterion for `weightSpace`. -/
@[simp, grind =] theorem mem_weightSpace_iff {μ : I → K} {v : V} :
    v ∈ weightSpace D q V μ ↔ ∀ i : I, k D q i • v = μ i • v := Iff.rfl

/-- A `DrinfeldJimbo.QuantizedEnveloping D q`-module is of type 1 if it is spanned by its type-1
weight spaces. -/
def IsTypeOneModule : Prop := ⨆ lam : I → ℤ, weightSpace D q V (typeOneWeight D q lam) = ⊤

/-- Characterization of `IsTypeOneModule`. -/
@[simp] theorem isTypeOneModule_iff : IsTypeOneModule D q V ↔
    ⨆ lam : I → ℤ, weightSpace D q V (typeOneWeight D q lam) = ⊤ := Iff.rfl

/-- A `DrinfeldJimbo.QuantizedEnveloping D q`-module is integrable if it is of type 1 and
`E_i, F_i` act locally nilpotently. -/
def IsIntegrableModule : Prop := IsTypeOneModule D q V ∧
    (∀ (i : I) (v : V), ∃ n : ℕ, e D q i ^ n • v = 0) ∧
    (∀ (i : I) (v : V), ∃ n : ℕ, f D q i ^ n • v = 0)

/-- Characterization of `IsIntegrableModule`. -/
@[simp] theorem isIntegrableModule_iff : IsIntegrableModule D q V ↔ IsTypeOneModule D q V ∧
    (∀ (i : I) (v : V), ∃ n : ℕ, e D q i ^ n • v = 0) ∧
    (∀ (i : I) (v : V), ∃ n : ℕ, f D q i ^ n • v = 0) := Iff.rfl

end WeightModules

/-- Left ideal defining the type-1 Verma module of highest weight `λ : I → ℤ`. -/
def vermaIdeal (lam : I → ℤ) :
    Submodule (DrinfeldJimbo.QuantizedEnveloping D q) (DrinfeldJimbo.QuantizedEnveloping D q) :=
  Submodule.span (DrinfeldJimbo.QuantizedEnveloping D q) (Set.range (e D q) ∪
    Set.range fun i ↦ k D q i -
      algebraMap K (DrinfeldJimbo.QuantizedEnveloping D q) (typeOneWeight D q lam i))

/-- Left ideal defining the integrable highest-weight quotient for dominant weight `λ : I → ℕ`. -/
def integrableIdeal (lam : I → ℕ) :
    Submodule (DrinfeldJimbo.QuantizedEnveloping D q) (DrinfeldJimbo.QuantizedEnveloping D q) :=
  vermaIdeal D q (fun i ↦ (lam i : ℤ)) ⊔
    Submodule.span (DrinfeldJimbo.QuantizedEnveloping D q) (Set.range fun i ↦ f D q i ^ (lam i + 1))

end HighestWeight

end Core

/-- Type-1 Verma module $M(\lambda)$ of highest weight `λ : I → ℤ`. -/
abbrev VermaModule {I : Type*} (D : TauCeti.SymmetrizableDatum I) {K : Type*} [Field K]
    (q : K) (lam : I → ℤ) : Type _ := DrinfeldJimbo.QuantizedEnveloping D q ⧸ vermaIdeal D q lam

/-- Integrable highest-weight quotient module of dominant integral weight `λ : I → ℕ`. -/
abbrev IntegrableQuotient {I : Type*} (D : TauCeti.SymmetrizableDatum I) {K : Type*} [Field K]
    (q : K) (lam : I → ℕ) : Type _ :=
      DrinfeldJimbo.QuantizedEnveloping D q ⧸ integrableIdeal D q lam

section VermaAndIntegrable

variable {I : Type*} (D : TauCeti.SymmetrizableDatum I) {K : Type*} [Field K] (q : K)

private lemma smul_mkQ_one
    {L : Submodule (DrinfeldJimbo.QuantizedEnveloping D q) (DrinfeldJimbo.QuantizedEnveloping D q)}
    {u : DrinfeldJimbo.QuantizedEnveloping D q} (hu : u ∈ L) : u • Submodule.mkQ L 1 = 0 := by
  change Submodule.mkQ L (u * 1) = 0
  rw [mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hu

/-- Canonical highest-weight generator `v_λ = 1 + vermaIdeal` of `VermaModule`. -/
def vermaGen (lam : I → ℤ) : VermaModule D q lam := Submodule.mkQ (vermaIdeal D q lam) 1

/-- Raising generators annihilate `vermaGen`. -/
@[simp, grind =] theorem e_smul_vermaGen (lam : I → ℤ) (i : I) :
    e D q i • vermaGen D q lam = 0 := smul_mkQ_one D q (Submodule.subset_span (.inl ⟨i, rfl⟩))

/-- Cartan generators act on `vermaGen` by `typeOneWeight D q lam`. -/
@[simp, grind =] theorem k_smul_vermaGen (lam : I → ℤ) (i : I) :
    k D q i • vermaGen D q lam = typeOneWeight D q lam i • vermaGen D q lam := by
  rw [← sub_eq_zero, ← algebraMap_smul (DrinfeldJimbo.QuantizedEnveloping D q), ← sub_smul]
  exact smul_mkQ_one D q (Submodule.subset_span (.inr ⟨i, rfl⟩))

/-- Canonical highest-weight generator of `IntegrableQuotient`. -/
def integrableGen (lam : I → ℕ) : IntegrableQuotient D q lam :=
  Submodule.mkQ (integrableIdeal D q lam) 1

/-- `E_i` annihilates `integrableGen`. -/
@[simp, grind =] theorem e_smul_integrableGen (lam : I → ℕ) (i : I) :
    e D q i • integrableGen D q lam = 0 :=
  smul_mkQ_one D q (Submodule.mem_sup_left (Submodule.subset_span (.inl ⟨i, rfl⟩)))

/-- `K_i` acts on `integrableGen` by `typeOneWeight D q (fun j ↦ (lam j : ℤ))`. -/
@[simp, grind =] theorem k_smul_integrableGen (lam : I → ℕ) (i : I) :
    k D q i • integrableGen D q lam =
      typeOneWeight D q (fun j ↦ (lam j : ℤ)) i • integrableGen D q lam := by
  rw [← sub_eq_zero, ← algebraMap_smul (DrinfeldJimbo.QuantizedEnveloping D q), ← sub_smul]
  exact smul_mkQ_one D q (Submodule.mem_sup_left (Submodule.subset_span (.inr ⟨i, rfl⟩)))

/-- Integrability relation `F_i^{λ_i + 1} • integrableGen = 0`. -/
@[simp, grind =] theorem f_pow_smul_integrableGen (lam : I → ℕ) (i : I) :
    f D q i ^ (lam i + 1) • integrableGen D q lam = 0 :=
  smul_mkQ_one D q (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))

section CyclicLift

variable {V : Type*} [AddCommGroup V] [Module K V]
  [Module (DrinfeldJimbo.QuantizedEnveloping D q) V]
  [IsScalarTower K (DrinfeldJimbo.QuantizedEnveloping D q) V]

private lemma vermaIdeal_le_ker (lam : I → ℤ) (v : V) (he : ∀ i, e D q i • v = 0)
    (hk : ∀ i, k D q i • v = typeOneWeight D q lam i • v) :
    vermaIdeal D q lam ≤
      LinearMap.ker (LinearMap.toSpanSingleton (DrinfeldJimbo.QuantizedEnveloping D q) V v) := by
  rw [vermaIdeal, Submodule.span_le]; rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · simpa [LinearMap.mem_ker] using he i
  · simp [LinearMap.mem_ker, sub_smul, algebraMap_smul, hk i]

/-- Universal property of `VermaModule D q lam`. -/
def vermaLift (lam : I → ℤ) (v : V) (he : ∀ i, e D q i • v = 0)
    (hk : ∀ i, k D q i • v = typeOneWeight D q lam i • v) :
    VermaModule D q lam →ₗ[DrinfeldJimbo.QuantizedEnveloping D q] V :=
  Submodule.liftQ _ _ (vermaIdeal_le_ker D q lam v he hk)

/-- Evaluation of `vermaLift` on `vermaGen`. -/
@[simp, grind =] theorem vermaLift_vermaGen (lam : I → ℤ) (v : V) {he hk} :
    vermaLift D q lam v he hk (vermaGen D q lam) = v := one_smul _ v

omit [Module K V] [IsScalarTower K (DrinfeldJimbo.QuantizedEnveloping D q) V] in
/-- Two `U_q(D)`-linear maps out of `VermaModule D q lam` agreeing on `vermaGen` are equal. -/
theorem vermaHom_ext {lam : I → ℤ}
    {φ ψ : VermaModule D q lam →ₗ[DrinfeldJimbo.QuantizedEnveloping D q] V}
    (h : φ (vermaGen D q lam) = ψ (vermaGen D q lam)) : φ = ψ := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [show (Submodule.Quotient.mk a : VermaModule D q lam) = a • vermaGen D q lam by
    rw [vermaGen, ← map_smul, smul_eq_mul, mul_one]; rfl, map_smul, map_smul, h]

/-- Uniqueness of the universal `U_q(D)`-linear map out of `VermaModule D q lam`. -/
theorem vermaLift_unique (lam : I → ℤ) (v : V) (he : ∀ i, e D q i • v = 0)
    (hk : ∀ i, k D q i • v = typeOneWeight D q lam i • v)
    (φ : VermaModule D q lam →ₗ[DrinfeldJimbo.QuantizedEnveloping D q] V)
    (hφ : φ (vermaGen D q lam) = v) : φ = vermaLift D q lam v he hk :=
  vermaHom_ext D q (by rw [hφ, vermaLift_vermaGen])

/-- Universal property of `IntegrableQuotient D q lam`. -/
def integrableLift (lam : I → ℕ) (v : V) (he : ∀ i, e D q i • v = 0)
    (hk : ∀ i, k D q i • v = typeOneWeight D q (fun j ↦ (lam j : ℤ)) i • v)
    (hf : ∀ i, f D q i ^ (lam i + 1) • v = 0) :
    IntegrableQuotient D q lam →ₗ[DrinfeldJimbo.QuantizedEnveloping D q] V :=
  Submodule.liftQ _ _ (sup_le (vermaIdeal_le_ker D q _ v he hk)
    (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by subst hi; simpa [LinearMap.mem_ker] using hf i))

/-- Evaluation of `integrableLift` on `integrableGen`. -/
@[simp, grind =] theorem integrableLift_integrableGen (lam : I → ℕ) (v : V) {he hk hf} :
    integrableLift D q lam v he hk hf (integrableGen D q lam) = v := one_smul _ v

omit [Module K V] [IsScalarTower K (DrinfeldJimbo.QuantizedEnveloping D q) V] in
/-- Two `U_q(D)`-maps out of `IntegrableQuotient D q lam` agreeing on `integrableGen` are equal. -/
theorem integrableHom_ext {lam : I → ℕ}
    {φ ψ : IntegrableQuotient D q lam →ₗ[DrinfeldJimbo.QuantizedEnveloping D q] V}
    (h : φ (integrableGen D q lam) = ψ (integrableGen D q lam)) : φ = ψ := by
  refine LinearMap.ext fun x ↦ ?_; obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [show (Submodule.Quotient.mk a : IntegrableQuotient D q lam) = a • integrableGen D q lam by
    rw [integrableGen, ← map_smul, smul_eq_mul, mul_one]; rfl, map_smul, map_smul, h]

/-- Uniqueness of the universal `U_q(D)`-linear map out of `IntegrableQuotient D q lam`. -/
theorem integrableLift_unique (lam : I → ℕ) (v : V) (he : ∀ i, e D q i • v = 0)
    (hk : ∀ i, k D q i • v = typeOneWeight D q (fun j ↦ (lam j : ℤ)) i • v)
    (hf : ∀ i, f D q i ^ (lam i + 1) • v = 0)
    (φ : IntegrableQuotient D q lam →ₗ[DrinfeldJimbo.QuantizedEnveloping D q] V)
    (hφ : φ (integrableGen D q lam) = v) : φ = integrableLift D q lam v he hk hf :=
  integrableHom_ext D q (by rw [hφ, integrableLift_integrableGen])

end CyclicLift

end VermaAndIntegrable

/-! ### 5. Rank-one Hopf algebra intertwining with `TauCeti.UqSl2` -/

section RankOne

private lemma sl2UqFamily (q : ℂ) :
    IsDrinfeldJimboFamily sl2Datum q (fun _ ↦ TauCeti.UqSl2.e q) (fun _ ↦ TauCeti.UqSl2.f q)
      (fun _ ↦ TauCeti.UqSl2.k q) (fun _ ↦ TauCeti.UqSl2.kInv q) :=
  ⟨fun _ ↦ TauCeti.UqSl2.k_mul_kInv, fun _ ↦ TauCeti.UqSl2.kInv_mul_k, fun _ _ ↦ rfl,
    fun _ _ ↦ by
      rw [TauCeti.SymmetrizableDatum.symmetrizedMatrix_apply_self,
        show sl2Datum.symmetrizer () = 1 from rfl, Nat.cast_one, mul_one,
        show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast]; exact TauCeti.UqSl2.k_mul_e,
    fun _ _ ↦ by
      rw [TauCeti.SymmetrizableDatum.symmetrizedMatrix_apply_self,
        show sl2Datum.symmetrizer () = 1 from rfl, Nat.cast_one, mul_one, zpow_neg,
        show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, ← inv_pow]; exact TauCeti.UqSl2.k_mul_f,
    fun _ ↦ by
      rw [qRoot_def, show sl2Datum.symmetrizer () = 1 from rfl, pow_one]
      exact TauCeti.UqSl2.e_mul_f_sub_f_mul_e,
    fun hij ↦ (hij rfl).elim, fun hij ↦ (hij rfl).elim, fun hij ↦ (hij rfl).elim⟩

private lemma uqSl2AlgEquiv_apply_eq (q : ℂ) (x : DrinfeldJimbo.QuantizedEnveloping sl2Datum q) :
    uqSl2AlgEquiv q x = lift sl2Datum q (fun _ ↦ TauCeti.UqSl2.e q) (fun _ ↦ TauCeti.UqSl2.f q)
      (fun _ ↦ TauCeti.UqSl2.k q) (fun _ ↦ TauCeti.UqSl2.kInv q) (sl2UqFamily q) x := rfl

/-- Action of `DrinfeldJimbo.uqSl2AlgEquiv` on the raising generator `E`. -/
@[simp] theorem uqSl2AlgEquiv_e (q : ℂ) : uqSl2AlgEquiv q (e sl2Datum q ()) = TauCeti.UqSl2.e q :=
  by rw [uqSl2AlgEquiv_apply_eq]; exact lift_e sl2Datum q _ _ _ _ _ ()

/-- Action of `DrinfeldJimbo.uqSl2AlgEquiv` on the lowering generator `F`. -/
@[simp] theorem uqSl2AlgEquiv_f (q : ℂ) : uqSl2AlgEquiv q (f sl2Datum q ()) = TauCeti.UqSl2.f q :=
  by rw [uqSl2AlgEquiv_apply_eq]; exact lift_f sl2Datum q _ _ _ _ _ ()

/-- Action of `DrinfeldJimbo.uqSl2AlgEquiv` on the Cartan generator `K`. -/
@[simp] theorem uqSl2AlgEquiv_k (q : ℂ) : uqSl2AlgEquiv q (k sl2Datum q ()) = TauCeti.UqSl2.k q :=
  by rw [uqSl2AlgEquiv_apply_eq]; exact lift_k sl2Datum q _ _ _ _ _ ()

/-- Action of `DrinfeldJimbo.uqSl2AlgEquiv` on the inverse Cartan generator `K⁻¹`. -/
@[simp] theorem uqSl2AlgEquiv_kInv (q : ℂ) :
    uqSl2AlgEquiv q (kInv sl2Datum q ()) = TauCeti.UqSl2.kInv q := by
  rw [uqSl2AlgEquiv_apply_eq]; exact lift_kInv sl2Datum q _ _ _ _ _ ()

/-- `DrinfeldJimbo.uqSl2AlgEquiv` intertwines the counits. -/
theorem uqSl2AlgEquiv_counit (q : ℂ) (x : DrinfeldJimbo.QuantizedEnveloping sl2Datum q) :
    TauCeti.UqSl2.counit q (uqSl2AlgEquiv q x) = counit sl2Datum q x :=
  DFunLike.congr_fun (show (TauCeti.UqSl2.counit q).comp (uqSl2AlgEquiv q).toAlgHom =
      counit sl2Datum q from by
    apply DrinfeldJimbo.hom_ext <;> rintro ⟨⟩ <;> simp) x

/-- `DrinfeldJimbo.uqSl2AlgEquiv` intertwines the coproducts for `q ≠ 0`. -/
theorem uqSl2AlgEquiv_comul (q : ℂ) [Fact (q ≠ 0)]
    (x : DrinfeldJimbo.QuantizedEnveloping sl2Datum q) :
    Coalgebra.comul (R := ℂ) (uqSl2AlgEquiv q x) =
      Algebra.TensorProduct.map (uqSl2AlgEquiv q).toAlgHom (uqSl2AlgEquiv q).toAlgHom
        (Coalgebra.comul (R := ℂ) x) := by
  let equivHom := (uqSl2AlgEquiv q).toAlgHom
  have heq : (TauCeti.UqSl2.comul q).comp equivHom =
      (Algebra.TensorProduct.map equivHom equivHom).comp (comul sl2Datum q) := by
    apply DrinfeldJimbo.hom_ext <;> rintro ⟨⟩ <;> simp [equivHom, TauCeti.UqSl2.comul_apply]
  simpa [equivHom, TauCeti.UqSl2.comul_apply] using DFunLike.congr_fun heq x

/-- `DrinfeldJimbo.uqSl2AlgEquiv` intertwines the antipodes for `q ≠ 0`. -/
theorem uqSl2AlgEquiv_antipode (q : ℂ) [Fact (q ≠ 0)]
    (x : DrinfeldJimbo.QuantizedEnveloping sl2Datum q) :
    HopfAlgebra.antipode ℂ (uqSl2AlgEquiv q x) = uqSl2AlgEquiv q (HopfAlgebra.antipode ℂ x) := by
  let opMap := (uqSl2AlgEquiv q).toAlgHom.op
  have heq : (TauCeti.UqSl2.antipodeOp q).comp (uqSl2AlgEquiv q).toAlgHom =
      opMap.comp (antipodeOp sl2Datum q) := by
    apply DrinfeldJimbo.hom_ext <;> rintro ⟨⟩ <;> simp [opMap, TauCeti.UqSl2.antipodeOp_apply]
  simpa [TauCeti.UqSl2.antipodeOp_apply, opMap] using
    congrArg MulOpposite.unop (DFunLike.congr_fun heq x)

end RankOne

/-! ### 6. Compact quantum group $\mathrm{SU}_q(2)$ and Haar state Peter--Weyl orthogonality -/

/-- Embed a real unit `q : ℝˣ` as a complex unit via `Complex.ofRealHom`. -/
def realUnitToComplex (q : ℝˣ) : ℂˣ := Units.map Complex.ofRealHom.toMonoidHom q

/-- Underlying value of `realUnitToComplex q`. -/
@[simp, grind =] theorem realUnitToComplex_val (q : ℝˣ) :
    ((realUnitToComplex q : ℂˣ) : ℂ) = ((q : ℝ) : ℂ) := by rfl

private theorem realUnitToComplex_inv_val (q : ℝˣ) :
    (((realUnitToComplex q)⁻¹ : ℂˣ) : ℂ) = ((q : ℝ) : ℂ)⁻¹ := by simp

/-- Coordinate Hopf $\star$-algebra $\mathcal{O}(\mathrm{SU}_q(2))$ for a real unit `q : ℝˣ`,
defined as the compact real form of `QuantumSL2 ℂ (realUnitToComplex q)`. -/
@[expose] def QuantumSU2 (q : ℝˣ) : Type := QuantumSL2 ℂ (realUnitToComplex q)

namespace QuantumSU2

variable (q : ℝˣ)

/-- Ring structure on `QuantumSU2 q`. -/
instance instRing : Ring (QuantumSU2 q) := inferInstanceAs (Ring (QuantumSL2 ℂ _))

/-- Hopf algebra (and `ℂ`-algebra) structure on `QuantumSU2 q`. -/
instance instHopfAlgebra : HopfAlgebra ℂ (QuantumSU2 q) :=
  inferInstanceAs (HopfAlgebra ℂ (QuantumSL2 ℂ _))

/-- `QuantumSU2 q` is nontrivial. -/
instance instNontrivial : Nontrivial (QuantumSU2 q) :=
  inferInstanceAs (Nontrivial (QuantumSL2 ℂ _))

/-- Canonical `ℂ`-algebra isomorphism `QuantumSU2 q ≃ₐ[ℂ] QuantumSL2 ℂ (realUnitToComplex q)`. -/
def toQuantumSL2Equiv : QuantumSU2 q ≃ₐ[ℂ] QuantumSL2 ℂ (realUnitToComplex q) := AlgEquiv.refl

/-- Matrix coefficient generator `a = t_{00}` of `QuantumSU2 q`. -/
def a : QuantumSU2 q := QuantumSL2.a (R := ℂ) (realUnitToComplex q)

/-- Matrix coefficient generator `b = t_{01}` of `QuantumSU2 q`. -/
def b : QuantumSU2 q := QuantumSL2.b (R := ℂ) (realUnitToComplex q)

/-- Matrix coefficient generator `c = t_{10}` of `QuantumSU2 q`. -/
def c : QuantumSU2 q := QuantumSL2.c (R := ℂ) (realUnitToComplex q)

/-- Matrix coefficient generator `d = t_{11}` of `QuantumSU2 q`. -/
def d : QuantumSU2 q := QuantumSL2.d (R := ℂ) (realUnitToComplex q)

/-- Fundamental `2 × 2` corepresentation matrix `!![a, b; c, d]` of `QuantumSU2 q`. -/
def fundMatrix : Matrix (Fin 2) (Fin 2) (QuantumSU2 q) := !![a q, b q; c q, d q]

private lemma qQuad : IsQuantumMatrixQuadruple (realUnitToComplex q) (a q) (b q) (c q) (d q) :=
  QuantumSL2.isQuantumMatrixQuadruple_generators _

private lemma comul_gens :
    Coalgebra.comul (R := ℂ) (a q) = a q ⊗ₜ a q + b q ⊗ₜ c q ∧
    Coalgebra.comul (R := ℂ) (b q) = a q ⊗ₜ b q + b q ⊗ₜ d q ∧
    Coalgebra.comul (R := ℂ) (c q) = c q ⊗ₜ a q + d q ⊗ₜ c q ∧
    Coalgebra.comul (R := ℂ) (d q) = c q ⊗ₜ b q + d q ⊗ₜ d q :=
  ⟨QuantumSL2.comul_a _, QuantumSL2.comul_b _, QuantumSL2.comul_c _, QuantumSL2.comul_d _⟩

private def ConjOpp (A : Type*) : Type _ := Aᵐᵒᵖ

private def toC {A : Type*} (x : A) : ConjOpp A := MulOpposite.op x

private def ofC {A : Type*} (x : ConjOpp A) : A := MulOpposite.unop x

private lemma ofC_inj {A : Type*} : Function.Injective (ofC (A := A)) :=
  MulOpposite.unop_injective

private local instance instConjOppRing {A : Type*} [Ring A] : Ring (ConjOpp A) :=
  inferInstanceAs (Ring Aᵐᵒᵖ)

@[local simp] private lemma ofC_to {A : Type*} (x : A) : ofC (toC x) = x := rfl

@[local simp] private lemma ofC_zero {A : Type*} [Ring A] : ofC (0 : ConjOpp A) = 0 := rfl

@[local simp] private lemma ofC_one {A : Type*} [Ring A] : ofC (1 : ConjOpp A) = 1 := rfl

@[local simp] private lemma ofC_add {A : Type*} [Ring A] (x y : ConjOpp A) :
    ofC (x + y) = ofC x + ofC y := rfl

@[local simp] private lemma ofC_sub {A : Type*} [Ring A] (x y : ConjOpp A) :
    ofC (x - y) = ofC x - ofC y := rfl

@[local simp] private lemma ofC_mul {A : Type*} [Ring A] (x y : ConjOpp A) :
    ofC (x * y) = ofC y * ofC x := rfl

private local instance instConjOppAlg {A : Type*} [Ring A] [Algebra ℂ A] :
    Algebra ℂ (ConjOpp A) :=
  RingHom.toAlgebra'
    { toFun := fun z ↦ toC (algebraMap ℂ A (star z)), map_one' := ofC_inj (by simp)
      map_mul' := fun _ _ ↦ ofC_inj (by simp [star_mul]), map_zero' := ofC_inj (by simp)
      map_add' := fun _ _ ↦ ofC_inj (by simp) } (fun _ _ ↦ ofC_inj (by simp [Algebra.commutes]))

private lemma ofC_smul {A : Type*} [Ring A] [Algebra ℂ A] (z : ℂ) (x : ConjOpp A) :
    ofC (z • x) = star z • ofC x := by
  change ofC (toC (algebraMap ℂ A (star z)) * x) = _
  rw [ofC_mul, ofC_to, ← Algebra.commutes, ← Algebra.smul_def]

private lemma starHomQuad : IsQuantumMatrixQuadruple (realUnitToComplex q) (toC (d q))
    (toC (-((q : ℝ) : ℂ) • c q)) (toC (-((q : ℝ) : ℂ)⁻¹ • b q)) (toC (a q)) := by
  let h := qQuad q; have hq0 : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply ofC_inj <;>
    simp only [ofC_sub, ofC_mul, ofC_smul, ofC_to, realUnitToComplex_val,
      realUnitToComplex_inv_val, Complex.star_def, map_sub, map_inv₀, Complex.conj_ofReal,
      neg_smul, neg_mul, mul_neg, smul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul]
  · rw [h.2.2.2.1]; simp [-Complex.coe_smul, smul_smul]
  · rw [h.2.2.1]; simp [-Complex.coe_smul, smul_smul, hq0]
  · rw [h.2.1]; simp [-Complex.coe_smul, smul_smul]
  · rw [h.1]; simp [-Complex.coe_smul, smul_smul, hq0]
  · rw [h.2.2.2.2.1, inv_mul_cancel₀ hq0, mul_inv_cancel₀ hq0]
  · rw [mul_inv_cancel₀ hq0, mul_one]; simpa using h.2.2.2.2.2

private lemma starHomDet : toC (d q) * toC (a q) - (realUnitToComplex q : ℂ) •
    (toC (-((q : ℝ) : ℂ) • c q) * toC (-((q : ℝ) : ℂ)⁻¹ • b q)) = 1 := by
  have hq0 : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.ne_zero
  apply ofC_inj; simp only [ofC_sub, ofC_mul, ofC_smul, ofC_to, ofC_one, realUnitToComplex_val,
    Complex.star_def, Complex.conj_ofReal, neg_smul, neg_mul, mul_neg, smul_neg, neg_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hq0, mul_one]
  exact QuantumSL2.a_mul_d_sub_q_b_mul_c (realUnitToComplex q)

private def starHom : QuantumSU2 q →ₐ[ℂ] ConjOpp (QuantumSU2 q) :=
  QuantumSL2.lift (realUnitToComplex q) _ _ _ _ (starHomQuad q) (starHomDet q)

/-- Compact $\star$-involution operation on `QuantumSU2 q`. -/
def starOp (x : QuantumSU2 q) : QuantumSU2 q := ofC (starHom q x)

private lemma starOp_smul (z : ℂ) (x : QuantumSU2 q) :
    starOp q (z • x) = star z • starOp q x := by dsimp only [starOp]; rw [map_smul, ofC_smul]

private lemma starOp_gens : starOp q (a q) = d q ∧ starOp q (b q) = -((q : ℝ) : ℂ) • c q ∧
    starOp q (c q) = -((q : ℝ) : ℂ)⁻¹ • b q ∧ starOp q (d q) = a q :=
  ⟨congrArg ofC (QuantumSL2.lift_a (R := ℂ) _ (starHomQuad q) (starHomDet q)), congrArg ofC
    (QuantumSL2.lift_b (R := ℂ) _ (starHomQuad q) (starHomDet q)), congrArg ofC
    (QuantumSL2.lift_c (R := ℂ) _ (starHomQuad q) (starHomDet q)), congrArg ofC
    (QuantumSL2.lift_d (R := ℂ) _ (starHomQuad q) (starHomDet q))⟩

/-- Compact $\star$-ring involution on `QuantumSU2 q`. -/
instance instStarRing : StarRing (QuantumSU2 q) where
  star := starOp q
  star_involutive := by
    have hq0 : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.ne_zero
    have h1 : starOp q 1 = 1 := by simp [starOp]
    obtain ⟨ha, hb, hc, hd⟩ := starOp_gens q
    let f : QuantumSU2 q →ₐ[ℂ] QuantumSU2 q :=
      { toFun := fun x ↦ starOp q (starOp q x), map_one' := by rw [h1, h1],
        map_mul' := fun _ _ ↦ by simp [starOp], map_zero' := by simp [starOp],
        map_add' := fun _ _ ↦ by simp [starOp], commutes' := fun z ↦ by
          rw [Algebra.algebraMap_eq_smul_one, starOp_smul, starOp_smul, h1, h1, star_star] }
    exact fun x ↦ DFunLike.congr_fun (QuantumSL2.algHom_ext (f := f) (g := AlgHom.id ℂ _)
      (realUnitToComplex q) (by change starOp q (starOp q (a q)) = a q; rw [ha, hd])
      (by
        change starOp q (starOp q (b q)) = b q
        rw [hb, starOp_smul, hc, smul_smul]; simp [-Complex.coe_smul, hq0])
      (by
        change starOp q (starOp q (c q)) = c q
        rw [hc, starOp_smul, hb, smul_smul]; simp [-Complex.coe_smul, hq0])
      (by change starOp q (starOp q (d q)) = d q; rw [hd, ha])) x
  star_mul _ _ := by simp [starOp]
  star_add _ _ := by simp [starOp]

/-- Conjugate-linearity of `star` on `QuantumSU2 q`. -/
instance instStarModule : StarModule ℂ (QuantumSU2 q) where star_smul z x := starOp_smul q z x

/-- `a* = d` in `QuantumSU2 q`. -/
@[simp, grind =] theorem star_a : star (a q) = d q := (starOp_gens q).1

/-- `b* = -q • c` in `QuantumSU2 q`. -/
theorem star_b : star (b q) = -((q : ℝ) : ℂ) • c q := (starOp_gens q).2.1

/-- `c* = -q⁻¹ • b` in `QuantumSU2 q`. -/
theorem star_c : star (c q) = -((q : ℝ) : ℂ)⁻¹ • b q := (starOp_gens q).2.2.1

/-- `d* = a` in `QuantumSU2 q`. -/
@[simp, grind =] theorem star_d : star (d q) = a q := (starOp_gens q).2.2.2

open TensorProduct in
/-- Compact Hopf $\star$-coalgebra structure on `QuantumSU2 q`. -/
instance instStarCoalgebra : TauCeti.StarCoalgebra ℂ (QuantumSU2 q) where
  comul_star x := by
    have hq0 : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.ne_zero
    obtain ⟨ca, cb, cc, cd⟩ := comul_gens q
    have hx : x ∈ Algebra.adjoin ℂ ({a q, b q, c q, d q} : Set (QuantumSU2 q)) := by
      change _ ∈ Algebra.adjoin ℂ ({QuantumSL2.a _, QuantumSL2.b _, QuantumSL2.c _,
        QuantumSL2.d _} : Set (QuantumSL2 ℂ (realUnitToComplex q)))
      rw [QuantumSL2.adjoin_generators_eq_top]; trivial
    refine Algebra.adjoin_induction ?_ (fun _ ↦ by
        rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, map_smul, map_smul,
          Bialgebra.comul_one, star_smul, star_one])
      (fun _ _ _ _ ha hb ↦ by rw [star_add, map_add, map_add, star_add, ha, hb])
      (fun _ _ _ _ ha hb ↦ by
        rw [star_mul, Bialgebra.comul_mul, Bialgebra.comul_mul, star_mul, ha, hb]) hx
    rintro _ (rfl | rfl | rfl | rfl) <;> simp [-Complex.coe_smul, -neg_smul, ca, cb, cc, cd,
      star_b, star_c, star_tmul, smul_tmul', tmul_smul, smul_smul, smul_add, hq0, add_comm]

private def m3A : Matrix (Fin 3) (Fin 3) ℂ :=
  !![((q : ℝ) : ℂ) ^ 2, 0, 0; 0, ((q : ℝ) : ℂ), 0; 0, 0, 1]

private def m3B : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]

private def m3D : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(((q : ℝ) : ℂ)⁻¹) ^ 2, 0, ((q : ℝ) : ℂ)⁻¹; 0, ((q : ℝ) : ℂ)⁻¹, 0; 0, 0, 1]

private lemma matrixThreeQuad :
    IsQuantumMatrixQuadruple (realUnitToComplex q) (m3A q) m3B m3B (m3D q) := by
  have hq0 : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.ne_zero
  have hAB : m3A q * m3B = (realUnitToComplex q : ℂ) • (m3B * m3A q) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m3A, m3B, sq]
  have hBD : m3B * m3D q = (realUnitToComplex q : ℂ) • (m3D q * m3B) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [m3B, m3D, sq, hq0]
  refine ⟨hAB, hAB, hBD, hBD, rfl, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [m3A, m3B, m3D, sq, mul_assoc, hq0]

private lemma matrixThreeDet : m3A q * m3D q - (realUnitToComplex q : ℂ) • (m3B * m3B) = 1 := by
  have hq0 : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.ne_zero
  ext i j; fin_cases i <;> fin_cases j <;> simp [m3A, m3B, m3D, sq, mul_assoc, hq0]

private def matrixThreeAlgHom : QuantumSU2 q →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  QuantumSL2.lift (realUnitToComplex q) _ _ _ _ (matrixThreeQuad q) (matrixThreeDet q)

private lemma matrixThree_gens : matrixThreeAlgHom q (a q) = m3A q ∧
    matrixThreeAlgHom q (b q) = m3B ∧ matrixThreeAlgHom q (c q) = m3B :=
  ⟨QuantumSL2.lift_a (R := ℂ) _ (matrixThreeQuad q) (matrixThreeDet q), QuantumSL2.lift_b
    (R := ℂ) _ (matrixThreeQuad q) (matrixThreeDet q), QuantumSL2.lift_c (R := ℂ) _
    (matrixThreeQuad q) (matrixThreeDet q)⟩

private lemma b_mul_c_ne_zero : b q * c q ≠ 0 := fun h ↦ by
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 2) (congrArg (matrixThreeAlgHom q) h)
  rw [map_mul, map_zero, (matrixThree_gens q).2.1, (matrixThree_gens q).2.2] at h02
  simp [m3B, Matrix.mul_apply, Fin.sum_univ_three] at h02

section Torus

private def torusAlgHom (u : ℂˣ) : QuantumSU2 q →ₐ[ℂ] ℂ :=
  QuantumSL2.torusAlgHom (realUnitToComplex q) u

private lemma torus_gens (u : ℂˣ) : torusAlgHom q u (a q) = u ∧ torusAlgHom q u (b q) = 0 ∧
    torusAlgHom q u (c q) = 0 ∧ torusAlgHom q u (d q) = (u⁻¹ : ℂˣ) :=
  ⟨QuantumSL2.torusAlgHom_a _ u, QuantumSL2.torusAlgHom_b _ u,
   QuantumSL2.torusAlgHom_c _ u, QuantumSL2.torusAlgHom_d _ u⟩

private def leftTorusMap (u : ℂˣ) : QuantumSU2 q ⊗[ℂ] QuantumSU2 q →ₐ[ℂ] QuantumSU2 q :=
  Algebra.TensorProduct.lift ((Algebra.ofId ℂ _).comp (torusAlgHom q u)) (AlgHom.id ℂ _)
    fun x y ↦ Algebra.commutes (torusAlgHom q u x) y

private def rightTorusMap (u : ℂˣ) : QuantumSU2 q ⊗[ℂ] QuantumSU2 q →ₐ[ℂ] QuantumSU2 q :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ _) ((Algebra.ofId ℂ _).comp (torusAlgHom q u))
    fun x y ↦ (Algebra.commutes (torusAlgHom q u y) x).symm

private lemma leftTorusMap_tmul (u : ℂˣ) (x y : QuantumSU2 q) :
    leftTorusMap q u (x ⊗ₜ[ℂ] y) = torusAlgHom q u x • y := by
  change (Algebra.ofId ℂ _) (torusAlgHom q u x) * y = _; rw [Algebra.ofId_apply, Algebra.smul_def]

private lemma rightTorusMap_tmul (u : ℂˣ) (x y : QuantumSU2 q) :
    rightTorusMap q u (x ⊗ₜ[ℂ] y) = torusAlgHom q u y • x := by
  change x * (Algebra.ofId ℂ _) (torusAlgHom q u y) = _
  rw [Algebra.ofId_apply, ← Algebra.commutes, Algebra.smul_def]

private def leftTorusEnd (u : ℂˣ) : QuantumSU2 q →ₐ[ℂ] QuantumSU2 q :=
  (leftTorusMap q u).comp (Bialgebra.comulAlgHom ℂ (QuantumSU2 q))

private def rightTorusEnd (u : ℂˣ) : QuantumSU2 q →ₐ[ℂ] QuantumSU2 q :=
  (rightTorusMap q u).comp (Bialgebra.comulAlgHom ℂ (QuantumSU2 q))

private lemma leftTorusEnd_fundMatrix (u : ℂˣ) (i j : Fin 2) : leftTorusEnd q u (fundMatrix q i j) =
    (if i = 0 then (u : ℂ) else ((u⁻¹ : ℂˣ) : ℂ)) • fundMatrix q i j := by
  obtain ⟨ha, hb, hc, hd⟩ := torus_gens q u; obtain ⟨ca, cb, cc, cd⟩ := comul_gens q
  change leftTorusMap q u (Coalgebra.comul (R := ℂ) (fundMatrix q i j)) = _
  fin_cases i <;> fin_cases j <;> simp [fundMatrix, ca, cb, cc, cd, leftTorusMap_tmul, ha, hb,
    hc, hd]

private lemma rightTorusEnd_fundMatrix (u : ℂˣ) (i j : Fin 2) :
    rightTorusEnd q u (fundMatrix q i j) =
      (if j = 0 then (u : ℂ) else ((u⁻¹ : ℂˣ) : ℂ)) • fundMatrix q i j := by
  obtain ⟨ha, hb, hc, hd⟩ := torus_gens q u; obtain ⟨ca, cb, cc, cd⟩ := comul_gens q
  change rightTorusMap q u (Coalgebra.comul (R := ℂ) (fundMatrix q i j)) = _
  fin_cases i <;> fin_cases j <;> simp [fundMatrix, ca, cb, cc, cd, rightTorusMap_tmul, ha, hb,
    hc, hd]

private lemma haar_leftTorusEnd (φ : TauCeti.StarPositiveFunctional (QuantumSU2 q))
    (hφ : φ.IsHaarState) (u : ℂˣ) (x : QuantumSU2 q) : φ (leftTorusEnd q u x) = φ x := by
  have h := DFunLike.congr_fun (show φ.toLinearMap.comp (leftTorusMap q u).toLinearMap =
      (torusAlgHom q u).toLinearMap.comp ((TensorProduct.rid ℂ _).toLinearMap.comp
        (φ.toLinearMap.lTensor _)) from
      TensorProduct.ext' fun _ _ ↦ by simp [leftTorusMap_tmul, mul_comm]) (Coalgebra.comul x)
  dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe] at h
  rwa [LinearMap.isLeftInvariantIntegral_iff.mp hφ.isLeftInvariantIntegral x, map_smul, map_one,
    smul_eq_mul, mul_one] at h

private lemma haar_rightTorusEnd (φ : TauCeti.StarPositiveFunctional (QuantumSU2 q))
    (hφ : φ.IsHaarState) (u : ℂˣ) (x : QuantumSU2 q) : φ (rightTorusEnd q u x) = φ x := by
  have h := DFunLike.congr_fun (show φ.toLinearMap.comp (rightTorusMap q u).toLinearMap =
      (torusAlgHom q u).toLinearMap.comp ((TensorProduct.lid ℂ _).toLinearMap.comp
        (φ.toLinearMap.rTensor _)) from
      TensorProduct.ext' fun _ _ ↦ by simp [rightTorusMap_tmul, mul_comm]) (Coalgebra.comul x)
  dsimp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe] at h
  rwa [LinearMap.isRightInvariantIntegral_iff.mp hφ.isRightInvariantIntegral x, map_smul, map_one,
    smul_eq_mul, mul_one] at h

private lemma haar_eq_zero_of_scale {φ : TauCeti.StarPositiveFunctional (QuantumSU2 q)}
    {x : QuantumSU2 q} {c : ℂ} (hc : c ≠ 1) (h : φ (c • x) = φ x) : φ x = 0 := by
  rw [map_smul, smul_eq_mul] at h; exact (mul_eq_zero.mp (by linear_combination h : (c - 1) *
    φ x = 0)).resolve_left (sub_ne_zero.mpr hc)

end Torus

private lemma su2_a_mul_d_sub : a q * d q - ((q : ℝ) : ℂ) • (b q * c q) = 1 :=
  QuantumSL2.a_mul_d_sub_q_b_mul_c (realUnitToComplex q)

private lemma su2_d_mul_a_sub : d q * a q - ((q : ℝ) : ℂ)⁻¹ • (b q * c q) = 1 := by
  have h : QuantumSL2.d (realUnitToComplex q) * QuantumSL2.a (realUnitToComplex q) -
      ((q : ℝ) : ℂ)⁻¹ • (QuantumSL2.b (realUnitToComplex q) *
        QuantumSL2.c (realUnitToComplex q)) = 1 := by
    simpa [realUnitToComplex_inv_val] using
      QuantumSL2.d_mul_a_sub_qInv_b_mul_c (realUnitToComplex q)
  exact h

section HaarState

variable {q} (φ : TauCeti.StarPositiveFunctional (QuantumSU2 q)) (hφ : φ.IsHaarState)
include hφ

private lemma haar_fundMatrix (i j : Fin 2) : φ (fundMatrix q i j) = 0 :=
  haar_eq_zero_of_scale q (by fin_cases i <;> norm_num)
    (leftTorusEnd_fundMatrix q (Units.mk0 2 (by norm_num)) i j ▸
      haar_leftTorusEnd q φ hφ (Units.mk0 2 (by norm_num)) (fundMatrix q i j))

/-- Any Haar state on `QuantumSU2 q` vanishes on `a`. -/
theorem haar_a : φ (a q) = 0 := haar_fundMatrix φ hφ 0 0

/-- Any Haar state on `QuantumSU2 q` vanishes on `b`. -/
theorem haar_b : φ (b q) = 0 := haar_fundMatrix φ hφ 0 1

/-- Any Haar state on `QuantumSU2 q` vanishes on `c`. -/
theorem haar_c : φ (c q) = 0 := haar_fundMatrix φ hφ 1 0

/-- Any Haar state on `QuantumSU2 q` vanishes on `d`. -/
theorem haar_d : φ (d q) = 0 := haar_fundMatrix φ hφ 1 1

private lemma haar_fundMatrix_mul_of_eq (i j k l : Fin 2) (h : i = k ∨ j = l) :
    φ (fundMatrix q i j * fundMatrix q k l) = 0 := by
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  rcases h with rfl | rfl
  · refine haar_eq_zero_of_scale q ?_ (by
      have hL := haar_leftTorusEnd q φ hφ u (fundMatrix q i j * fundMatrix q i l)
      rwa [map_mul, leftTorusEnd_fundMatrix, leftTorusEnd_fundMatrix, smul_mul_smul_comm] at hL)
    fin_cases i <;> norm_num [u]
  · refine haar_eq_zero_of_scale q ?_ (by
      have hR := haar_rightTorusEnd q φ hφ u (fundMatrix q i j * fundMatrix q k j)
      rwa [map_mul, rightTorusEnd_fundMatrix, rightTorusEnd_fundMatrix, smul_mul_smul_comm] at hR)
    fin_cases j <;> norm_num [u]

/-- Any Haar state on `QuantumSU2 q` vanishes on `a * b`. -/
theorem haar_a_mul_b : φ (a q * b q) = 0 := haar_fundMatrix_mul_of_eq φ hφ 0 0 0 1 (.inl rfl)

/-- Any Haar state on `QuantumSU2 q` vanishes on `a * c`. -/
theorem haar_a_mul_c : φ (a q * c q) = 0 := haar_fundMatrix_mul_of_eq φ hφ 0 0 1 0 (.inr rfl)

/-- Any Haar state on `QuantumSU2 q` vanishes on `b ^ 2`. -/
theorem haar_b_sq : φ (b q ^ 2) = 0 := sq (b q) ▸ haar_fundMatrix_mul_of_eq φ hφ 0 1 0 1 (.inl rfl)

/-- Any Haar state on `QuantumSU2 q` vanishes on `c ^ 2`. -/
theorem haar_c_sq : φ (c q ^ 2) = 0 := sq (c q) ▸ haar_fundMatrix_mul_of_eq φ hφ 1 0 1 0 (.inl rfl)

private lemma haar_bc_eq_neg_q_ad : φ (b q * c q) = -((q : ℝ) : ℂ) * φ (a q * d q) := by
  have hinv := LinearMap.isLeftInvariantIntegral_iff.mp hφ.isLeftInvariantIntegral (a q * d q)
  have hcd : φ (c q * d q) = 0 := haar_fundMatrix_mul_of_eq φ hφ 1 0 1 1 (.inl rfl)
  rw [show Coalgebra.comul (R := ℂ) (a q * d q) = (a q * c q) ⊗ₜ[ℂ] (a q * b q) +
      (a q * d q) ⊗ₜ[ℂ] (a q * d q) + (b q * c q) ⊗ₜ[ℂ] (c q * b q) +
      (b q * d q) ⊗ₜ[ℂ] (c q * d q) by
    rw [Bialgebra.comul_mul, (comul_gens q).1, (comul_gens q).2.2.2]
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul]; abel] at hinv
  simp only [map_add, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    TauCeti.StarPositiveFunctional.toLinearMap_apply, (qQuad q).2.2.2.2.1.symm,
    haar_a_mul_b φ hφ, hcd, zero_smul, zero_add, add_zero] at hinv
  rw [← su2_a_mul_d_sub q, smul_sub, smul_smul] at hinv
  have hzero : (φ (b q * c q) + φ (a q * d q) * ((q : ℝ) : ℂ)) • (b q * c q) = 0 := by
    rw [add_smul]; exact add_left_cancel (show φ (a q * d q) • (a q * d q) + _ =
      φ (a q * d q) • (a q * d q) + 0 by rw [add_zero, ← add_assoc, hinv, sub_add_cancel])
  linear_combination (smul_eq_zero.mp hzero).resolve_right (b_mul_c_ne_zero q)

/-- Exact Haar state value `φ (a * d) = (1 + q²)⁻¹`. -/
theorem haar_a_mul_d : φ (a q * d q) = (1 + ((q : ℝ) : ℂ) ^ 2)⁻¹ := by
  have hdet := congrArg φ (su2_a_mul_d_sub q)
  rw [map_sub, map_smul, smul_eq_mul, hφ.map_one, haar_bc_eq_neg_q_ad φ hφ] at hdet
  exact eq_inv_of_mul_eq_one_right (by linear_combination hdet)

/-- Exact Haar state value `φ (b * c) = -q / (1 + q²)`. -/
theorem haar_b_mul_c : φ (b q * c q) = -((q : ℝ) : ℂ) / (1 + ((q : ℝ) : ℂ) ^ 2) := by
  rw [haar_bc_eq_neg_q_ad φ hφ, haar_a_mul_d φ hφ, div_eq_mul_inv]

/-- Exact Haar state value `φ (d * a) = q² / (1 + q²)`. -/
theorem haar_d_mul_a : φ (d q * a q) = ((q : ℝ) : ℂ) ^ 2 / (1 + ((q : ℝ) : ℂ) ^ 2) := by
  have hq0 : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.ne_zero
  have hne : (1 : ℂ) + ((q : ℝ) : ℂ) ^ 2 ≠ 0 :=
    mod_cast (by positivity : (0 : ℝ) < 1 + (q : ℝ) ^ 2).ne'
  have hdet := congrArg φ (su2_d_mul_a_sub q)
  rw [map_sub, map_smul, smul_eq_mul, hφ.map_one, haar_b_mul_c φ hφ] at hdet
  field_simp [hq0, hne] at hdet ⊢; linear_combination hdet

/-- Spin-$\tfrac{1}{2}$ Peter--Weyl orthogonality for any Haar state on `QuantumSU2 q`. -/
theorem haar_star_mul_fundMatrix (i j k l : Fin 2) :
    φ (star (fundMatrix q i j) * fundMatrix q k l) =
      if i = k ∧ j = l then
        if i = 0 then ((q : ℝ) : ℂ) ^ 2 / (1 + ((q : ℝ) : ℂ) ^ 2)
        else 1 / (1 + ((q : ℝ) : ℂ) ^ 2)
      else 0 := by
  have hstar : star (fundMatrix q i j) = (if i = j then 1 else if i = 0 then -((q : ℝ) : ℂ)
      else -((q : ℝ) : ℂ)⁻¹) • fundMatrix q (i + 1) (j + 1) := by
    fin_cases i <;> fin_cases j <;> simp [-Complex.coe_smul, fundMatrix, star_b, star_c]
  by_cases h : i = k ∧ j = l
  · rcases h with ⟨rfl, rfl⟩
    have hq0 : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q.ne_zero
    have hne : (1 : ℂ) + ((q : ℝ) : ℂ) ^ 2 ≠ 0 :=
      mod_cast (by positivity : (0 : ℝ) < 1 + (q : ℝ) ^ 2).ne'
    fin_cases i <;> fin_cases j <;> simp [-Complex.coe_smul, fundMatrix, star_b, star_c, map_smul,
      smul_eq_mul, (qQuad q).2.2.2.2.1.symm, haar_a_mul_d φ hφ, haar_b_mul_c φ hφ,
      haar_d_mul_a φ hφ] <;> field_simp [hq0, hne]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, hstar, smul_mul_assoc, map_smul, smul_eq_mul,
      haar_fundMatrix_mul_of_eq φ hφ (i + 1) (j + 1) k l (by fin_cases i <;> fin_cases j <;>
        fin_cases k <;> fin_cases l <;> simp_all), mul_zero]

end HaarState

end QuantumSU2

/-! ### 7. Non-degenerate higher-rank and compact real form witnesses -/

section Witnesses

/-- Rank-`2` simply-laced Cartan datum of type $A_2$ ($\mathfrak{sl}_3$). -/
@[expose] def sl3Datum : TauCeti.SymmetrizableDatum (Fin 2) where
  cartan := !![2, -1; -1, 2]; diag i := by fin_cases i <;> rfl
  offDiag_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp_all
  zero_comm i j := by fin_cases i <;> fin_cases j <;> simp
  symmetrizer _ := 1; symmetrizer_pos _ := Nat.one_pos
  symmetrizes i j := by fin_cases i <;> fin_cases j <;> rfl

private def sl3E (K : Type*) [Field K] : Fin 2 → Matrix (Fin 3) (Fin 3) K
  | 0 => !![0, 1, 0; 0, 0, 0; 0, 0, 0] | 1 => !![0, 0, 0; 0, 0, 1; 0, 0, 0]

private def sl3F (K : Type*) [Field K] : Fin 2 → Matrix (Fin 3) (Fin 3) K
  | 0 => !![0, 0, 0; 1, 0, 0; 0, 0, 0] | 1 => !![0, 0, 0; 0, 0, 0; 0, 1, 0]

private def sl3K {K : Type*} [Field K] (q : K) : Fin 2 → Matrix (Fin 3) (Fin 3) K
  | 0 => !![q, 0, 0; 0, q⁻¹, 0; 0, 0, 1] | 1 => !![1, 0, 0; 0, q, 0; 0, 0, q⁻¹]

private def sl3KInv {K : Type*} [Field K] (q : K) : Fin 2 → Matrix (Fin 3) (Fin 3) K
  | 0 => !![q⁻¹, 0, 0; 0, q, 0; 0, 0, 1] | 1 => !![1, 0, 0; 0, q⁻¹, 0; 0, 0, q]

private lemma sl3E_sq {K : Type*} [Field K] (i : Fin 2) : sl3E K i ^ 2 = 0 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [sl3E, sq, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3F_sq {K : Type*} [Field K] (i : Fin 2) : sl3F K i ^ 2 = 0 := by
  fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [sl3F, sq, Matrix.mul_apply, Fin.sum_univ_three]

private lemma sl3E_triple {K : Type*} [Field K] {i j : Fin 2} (h : i ≠ j) :
    sl3E K i * sl3E K j * sl3E K i = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    (ext r c; fin_cases r <;> fin_cases c <;> simp [sl3E, Matrix.mul_apply, Fin.sum_univ_three])

private lemma sl3F_triple {K : Type*} [Field K] {i j : Fin 2} (h : i ≠ j) :
    sl3F K i * sl3F K j * sl3F K i = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    (ext r c; fin_cases r <;> fin_cases c <;> simp [sl3F, Matrix.mul_apply, Fin.sum_univ_three])

private lemma sl3_serre_of_nilp {K : Type*} [Field K] (q : K)
    (M : Fin 2 → Matrix (Fin 3) (Fin 3) K) (h2 : ∀ i, M i ^ 2 = 0)
    (h3 : ∀ i j, i ≠ j → M i * M j * M i = 0) {i j : Fin 2} (h : i ≠ j) :
    quantumSerreTerm (qRoot sl3Datum q i) (serreExponent sl3Datum i j) (M i) (M j) = 0 := by
  have hdeg : serreExponent sl3Datum i j = 2 := by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | rfl
  simp [hdeg, DrinfeldJimbo.quantumSerreTerm_def, Finset.sum_range_succ, h2 i, h3 i j h]

/-- Three-dimensional fundamental representation of $U_q(\mathfrak{sl}_3)$ for `q - q⁻¹ ≠ 0`. -/
def sl3FundRep {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) :
    DrinfeldJimbo.QuantizedEnveloping sl3Datum q →ₐ[K] Matrix (Fin 3) (Fin 3) K :=
  have hq0 : q ≠ 0 := TauCeti.ne_zero_of_sub_inv_ne_zero hq
  DrinfeldJimbo.lift sl3Datum q (sl3E K) (sl3F K) (sl3K q) (sl3KInv q)
    ⟨fun i ↦ by fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [sl3K, sl3KInv, Matrix.mul_apply, Fin.sum_univ_three, hq0],
    fun i ↦ by fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [sl3K, sl3KInv, Matrix.mul_apply, Fin.sum_univ_three, hq0],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [sl3K, Matrix.mul_apply, Fin.sum_univ_three, mul_comm],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [sl3E, sl3K, sl3Datum, TauCeti.SymmetrizableDatum.symmetrizedMatrix_apply,
        Matrix.mul_apply, Fin.sum_univ_three, hq0] <;> field_simp [hq0],
    fun i j ↦ by fin_cases i <;> fin_cases j <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [sl3F, sl3K, sl3Datum, TauCeti.SymmetrizableDatum.symmetrizedMatrix_apply,
        Matrix.mul_apply, Fin.sum_univ_three, zpow_neg] <;> field_simp [hq0],
    fun i ↦ by
      have h1 : (q - q⁻¹)⁻¹ * (q - q⁻¹) = 1 := inv_mul_cancel₀ hq
      have h2 : (q - q⁻¹)⁻¹ * (q⁻¹ - q) = -1 := by rw [← neg_sub q q⁻¹, mul_neg, h1]
      fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
        simp [sl3E, sl3F, sl3K, sl3KInv, sl3Datum, qRoot_def, h1, h2],
    fun {i j} h ↦ by fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
      (ext r c; fin_cases r <;> fin_cases c <;> simp [sl3E, sl3F]),
    fun {_ _} h ↦ sl3_serre_of_nilp q (sl3E K) sl3E_sq (fun _ _ hij ↦ sl3E_triple hij) h,
    fun {_ _} h ↦ sl3_serre_of_nilp q (sl3F K) sl3F_sq (fun _ _ hij ↦ sl3F_triple hij) h⟩

private lemma sl3FundRep_e {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) (i : Fin 2) :
    sl3FundRep hq (e sl3Datum q i) = sl3E K i := by dsimp only [sl3FundRep]; exact lift_e ..

private lemma sl3FundRep_f {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) (i : Fin 2) :
    sl3FundRep hq (f sl3Datum q i) = sl3F K i := by dsimp only [sl3FundRep]; exact lift_f ..

private lemma sl3FundRep_k {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) (i : Fin 2) :
    sl3FundRep hq (k sl3Datum q i) = sl3K q i := by dsimp only [sl3FundRep]; exact lift_k ..

/-- In $U_q(\mathfrak{sl}_3)$ with `q - q⁻¹ ≠ 0`, `E_0` and `E_1` do not commute. -/
theorem sl3_e_mul_ne_comm {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0) :
    e sl3Datum q 0 * e sl3Datum q 1 ≠ e sl3Datum q 1 * e sl3Datum q 0 := fun h ↦ by
  have h02 := congrArg (fun M : Matrix (Fin 3) (Fin 3) K ↦ M 0 2) (congrArg (sl3FundRep hq) h)
  rw [map_mul, map_mul, sl3FundRep_e, sl3FundRep_e] at h02
  simp [sl3E, Matrix.mul_apply, Fin.sum_univ_three] at h02

/-- `2 : ℚ` is a generic quantum parameter (`2 ^ n ≠ 1` for all `n > 0`). -/
theorem isGenericQuantumParameter_two_rat : TauCeti.IsGenericQuantumParameter (2 : ℚ) := by
  rw [TauCeti.isGenericQuantumParameter_iff]
  exact ⟨by norm_num, fun n hn ↦ (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne'⟩

/-- In $U_2(\mathfrak{sl}_3)$ over `ℚ`, the Lusztig divided power `E_0^{(1)}` lies in
`lusztigSubalgebra` and is nonzero (witnessed by `sl3FundRep`). -/
theorem sl3_two_rat_eDivPow_mem_and_ne_zero :
    eDivPow sl3Datum (2 : ℚ) isGenericQuantumParameter_two_rat 0 1 ∈
        lusztigSubalgebra sl3Datum (2 : ℚ) isGenericQuantumParameter_two_rat ∧
      eDivPow sl3Datum (2 : ℚ) isGenericQuantumParameter_two_rat 0 1 ≠ 0 := by
  refine ⟨Algebra.subset_adjoin (.inl (.inl (.inl (.inl ⟨⟨0, 1⟩, rfl⟩)))), fun h ↦ ?_⟩
  have hq : (2 : ℚ) - (2 : ℚ)⁻¹ ≠ 0 := isGenericQuantumParameter_two_rat.sub_inv_ne_zero
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ ↦ M 0 1) (congrArg (sl3FundRep hq) h)
  rw [eDivPow_one, map_zero, sl3FundRep_e] at h01; simp [sl3E] at h01

/-- `sl3FundRep hq` on `Fin 3 → K` has highest-weight vector `![1, 0, 0]`, is type-1 integrable,
and has nilpotency index `2` on all Chevalley generators. -/
theorem sl3FundRep_highestWeight_typeOne_integrable {K : Type*} [Field K] {q : K}
    (hq : q - q⁻¹ ≠ 0) :
    let _ : Module (DrinfeldJimbo.QuantizedEnveloping sl3Datum q) (Fin 3 → K) :=
      Module.compHom (Fin 3 → K) (sl3FundRep hq).toRingHom
    let _ : IsScalarTower K (DrinfeldJimbo.QuantizedEnveloping sl3Datum q) (Fin 3 → K) :=
      IsScalarTower.of_algebraMap_smul fun c v ↦ by
        change (sl3FundRep hq (algebraMap K _ c)) • v = c • v; simp
    IsHighestWeightVector sl3Datum q (typeOneWeight sl3Datum q ![1, 0])
      (![1, 0, 0] : Fin 3 → K) ∧
      IsTypeOneModule sl3Datum q (Fin 3 → K) ∧ IsIntegrableModule sl3Datum q (Fin 3 → K) ∧
      (∀ (i : Fin 2) (v : Fin 3 → K),
        e sl3Datum q i ^ 2 • v = 0 ∧ f sl3Datum q i ^ 2 • v = 0) := by
  intro _ _
  have hwt : ![1, 0, 0] ∈ weightSpace sl3Datum q (Fin 3 → K) (typeOneWeight sl3Datum q ![1, 0]) ∧
      ![0, 1, 0] ∈ weightSpace sl3Datum q (Fin 3 → K) (typeOneWeight sl3Datum q ![-1, 1]) ∧
      ![0, 0, 1] ∈ weightSpace sl3Datum q (Fin 3 → K) (typeOneWeight sl3Datum q ![0, -1]) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro i <;>
      change Matrix.mulVec (sl3FundRep hq (k sl3Datum q i)) _ = _ <;>
      rw [sl3FundRep_k, typeOneWeight_apply, show sl3Datum.symmetrizer i = 1 from rfl,
        Nat.cast_one, one_mul] <;>
      fin_cases i <;> ext r <;> fin_cases r <;>
      simp [sl3K, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hT1 : IsTypeOneModule sl3Datum q (Fin 3 → K) := by
    rw [isTypeOneModule_iff, eq_top_iff]; intro v _
    rw [show v = v 0 • ![1, 0, 0] + v 1 • ![0, 1, 0] + v 2 • ![0, 0, 1] by
      ext r; fin_cases r <;> simp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ![1, 0] hwt.1))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ![-1, 1] hwt.2.1)))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem ![0, -1] hwt.2.2))
  have hNilp : ∀ (i : Fin 2) (v : Fin 3 → K),
      e sl3Datum q i ^ 2 • v = 0 ∧ f sl3Datum q i ^ 2 • v = 0 := fun i v ↦
    ⟨by change Matrix.mulVec (sl3FundRep hq (e sl3Datum q i ^ 2)) v = 0
        rw [map_pow, sl3FundRep_e, sl3E_sq, Matrix.zero_mulVec],
     by change Matrix.mulVec (sl3FundRep hq (f sl3Datum q i ^ 2)) v = 0
        rw [map_pow, sl3FundRep_f, sl3F_sq, Matrix.zero_mulVec]⟩
  refine ⟨⟨fun h ↦ one_ne_zero (congrFun h 0), fun i ↦ ?_, hwt.1⟩, hT1,
    ⟨hT1, fun i v ↦ ⟨2, (hNilp i v).1⟩, fun i v ↦ ⟨2, (hNilp i v).2⟩⟩, hNilp⟩
  change Matrix.mulVec (sl3FundRep hq (e sl3Datum q i)) ![1, 0, 0] = 0
  rw [sl3FundRep_e]; fin_cases i <;> ext r <;> fin_cases r <;>
    simp [sl3E, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Specialization of `sl3FundRep_highestWeight_typeOne_integrable` at `K = ℚ` and `q = 2`. -/
theorem sl3FundRep_two_rat_integrable :
    let _ : Module (DrinfeldJimbo.QuantizedEnveloping sl3Datum (2 : ℚ)) (Fin 3 → ℚ) :=
      Module.compHom (Fin 3 → ℚ)
        (sl3FundRep isGenericQuantumParameter_two_rat.sub_inv_ne_zero).toRingHom
    let _ : IsScalarTower ℚ (DrinfeldJimbo.QuantizedEnveloping sl3Datum (2 : ℚ)) (Fin 3 → ℚ) :=
      IsScalarTower.of_algebraMap_smul fun c v ↦ by
        change (sl3FundRep isGenericQuantumParameter_two_rat.sub_inv_ne_zero
          (algebraMap ℚ _ c)) • v = c • v; simp
    IsHighestWeightVector sl3Datum (2 : ℚ) (typeOneWeight sl3Datum (2 : ℚ) ![1, 0])
      (![1, 0, 0] : Fin 3 → ℚ) ∧ IsTypeOneModule sl3Datum (2 : ℚ) (Fin 3 → ℚ) ∧
      IsIntegrableModule sl3Datum (2 : ℚ) (Fin 3 → ℚ) ∧ (∀ (i : Fin 2) (v : Fin 3 → ℚ),
        e sl3Datum (2 : ℚ) i ^ 2 • v = 0 ∧ f sl3Datum (2 : ℚ) i ^ 2 • v = 0) :=
  sl3FundRep_highestWeight_typeOne_integrable isGenericQuantumParameter_two_rat.sub_inv_ne_zero

/-- Type-$B_2$ ($\mathfrak{so}_5$) symmetrizable Cartan datum with symmetrizer `![2, 1]`. -/
@[expose] def so5Datum : TauCeti.SymmetrizableDatum (Fin 2) where
  cartan := !![2, -1; -2, 2]; diag i := by fin_cases i <;> rfl
  offDiag_nonpos i j h := by fin_cases i <;> fin_cases j <;> simp_all
  zero_comm i j := by fin_cases i <;> fin_cases j <;> simp
  symmetrizer := ![2, 1]; symmetrizer_pos i := by fin_cases i <;> decide
  symmetrizes i j := by fin_cases i <;> fin_cases j <;> rfl

/-- Asymmetric type-$B_2$ quantum Serre exponents: `(0, 1) ↦ 2` and `(1, 0) ↦ 3`. -/
theorem so5Datum_serreExponent :
    serreExponent so5Datum 0 1 = 2 ∧ serreExponent so5Datum 1 0 = 3 := ⟨by decide, by decide⟩

/-- The real unit `2 : ℝˣ` used for concrete `QuantumSU2` witnesses. -/
def twoRealUnit : ℝˣ := Units.mk0 (2 : ℝ) (by norm_num)

/-- At `q = 2`, `QuantumSU2` is genuinely non-commutative (`a * b ≠ b * a`). -/
theorem quantumSU2_two_a_mul_b_ne_b_mul_a : QuantumSU2.a twoRealUnit * QuantumSU2.b twoRealUnit ≠
    QuantumSU2.b twoRealUnit * QuantumSU2.a twoRealUnit := fun h ↦ by
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1)
    (congrArg (QuantumSU2.matrixThreeAlgHom twoRealUnit) h)
  rw [map_mul, map_mul, (QuantumSU2.matrixThree_gens _).1, (QuantumSU2.matrixThree_gens _).2.1]
    at h01
  norm_num [QuantumSU2.m3A, QuantumSU2.m3B, Matrix.mul_apply, Fin.sum_univ_three, twoRealUnit]
    at h01

/-- At `q = 2`, the compact $\star$-involution on `QuantumSU2` is nontrivial (`star a ≠ a`). -/
theorem quantumSU2_two_star_a_ne_a :
    star (QuantumSU2.a twoRealUnit) ≠ QuantumSU2.a twoRealUnit := fun h ↦ by
  rw [QuantumSU2.star_a] at h
  have h2 := congrArg (QuantumSL2.torusAlgHom _ (Units.mk0 (2 : ℂ) (by norm_num))) h
  dsimp only [QuantumSU2.d, QuantumSU2.a] at h2
  rw [QuantumSL2.torusAlgHom_d, QuantumSL2.torusAlgHom_a] at h2; norm_num at h2

end Witnesses

end QuantizedEnveloping
