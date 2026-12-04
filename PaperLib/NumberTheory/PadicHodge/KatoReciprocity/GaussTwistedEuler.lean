module

public import PaperLib.NumberTheory.PadicHodge.KatoReciprocity.KubotaTwistedFactor
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.LSeries.Linearity

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Primitive Gauss Sums, Pro-$p$ Hecke Euler Stripping, and Crystalline Multipliers

Gauss-sum Fourier inversion on $(\mathbb{Z}/M\mathbb{Z})^\times$, Satake Hecke recurrences across
pro-$p$ cyclotomic towers $M = N p^n$ ($n \ge 1$), and Kato's two-regime $p$-stabilized twisted
$L$-series trace and crystalline Frobenius multiplier identities across critical twists
$1 \le r \le k - 1$ ($k \ge 2$):

1. **Primitive Gauss sums and Fourier factorization**: `rootAddChar`, `tau`, `twistedExpSum`,
   coprime factorization, primitive non-coprime vanishing, Gauss-sum duality `tau_mul_tau_inv`,
   nonvanishing `tau_ne_zero`, and Euclidean norm `norm_tau_eq_sqrt`.
2. **Satake Hecke polynomials and pro-$p$ $U_p^n$ recurrences**: `SatakeRootPair`, `heckePoly`,
   `satakeSymPower`, `IsHeckeEigenSequence`, `pStabilizedCoeff`, $U_p^n$-eigenform scaling
   $a_{p^n m}(f_\alpha) = \alpha_p^n a_m(f_\alpha)$, and the general $U_p^n$ recurrence.
3. **Kato's two-regime twisted trace and crystalline multipliers**: Dirichlet convolution Euler
   stripping, ramified $p^n$-conductor tower trace (`ramified_tower_coeff_trace`,
   `ramified_tower_LSeries_trace`), unramified Euler factor (`unramifiedEulerFactor_eq_hecke_zpow`),
   Perrin-Riou / Kato crystalline multiplier (`crystallineMultiplier_mul_unramifiedEulerFactor`),
   the Cayley-Hamilton crystalline resolvent, and smoothed parity-projected synthesis.
4. **Concrete producers and sharpness counterexamples**: canonical Hecke eigen-sequences, closed
   ground `SatakeRootPair` producers at $p = 5$ ($k = 2, 4$), cuspidal Weil-number producers with
   convergent critical `LSeries`, imprimitive mod-$25$ Fourier non-vanishing, and exceptional-zero
   crystalline non-invertibility at $\alpha_p = p^r$.
-/

@[expose] public section

open Complex LSeries NumberTheory.KubotaTwistedFactor
open scoped LSeries.notation Real
open scoped NumberTheory.KubotaTwistedFactor NumberTheory.KubotaTwistedFactor.TowerModulus

namespace NumberTheory.GaussTwistedEuler

/-! ### 1. Primitive Gauss Sums and Exact Fourier-Galois Inversion on
$(\mathbb{Z}/M\mathbb{Z})^\times$ -/

section GaussAndGaloisInversion

/-- Additive character $x \mapsto \zeta^{x.\mathrm{val}}$ on `ZMod f` attached to a primitive
$f$-th root of unity $\zeta$. -/
noncomputable def rootAddChar {R : Type*} [CommRing R] (f : ℕ) [NeZero f] {ζ : R}
    (hζ : IsPrimitiveRoot ζ f) : AddChar (ZMod f) R :=
  AddChar.zmodChar f hζ.pow_eq_one

/-- Evaluation of `rootAddChar` at $x \in \mathbb{Z}/f\mathbb{Z}$. -/
@[scoped simp]
theorem rootAddChar_apply {R : Type*} [CommRing R] (f : ℕ) [NeZero f] {ζ : R}
    (hζ : IsPrimitiveRoot ζ f) (x : ZMod f) :
    rootAddChar f hζ x = ζ ^ x.val :=
  AddChar.zmodChar_apply hζ.pow_eq_one x

/-- For any commutative ring, `rootAddChar` attached to a primitive $f$-th root of unity is a
primitive additive character of `ZMod f`. -/
theorem isPrimitive_rootAddChar {R : Type*} [CommRing R] (f : ℕ) [NeZero f]
    {ζ : R} (hζ : IsPrimitiveRoot ζ f) :
    (rootAddChar f hζ).IsPrimitive :=
  AddChar.zmodChar_primitive_of_primitive_root f hζ

/-- Gauss sum $\tau(\chi, \zeta) = \sum_{u \in (\mathbb{Z}/f\mathbb{Z})^\times} \chi(u)\,\zeta^u$
summed over the unit group $(\mathbb{Z}/f\mathbb{Z})^\times$. -/
noncomputable def tau {R : Type*} [CommRing R] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter R f) {ζ : R} (hζ : IsPrimitiveRoot ζ f) : R :=
  ∑ u : (ZMod f)ˣ, χ (u : ZMod f) * rootAddChar f hζ (u : ZMod f)

/-- Definitional unfolding of `tau` in terms of powers of $\zeta$. -/
@[scoped simp]
theorem tau_def {R : Type*} [CommRing R] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter R f) {ζ : R} (hζ : IsPrimitiveRoot ζ f) :
    tau χ hζ = ∑ u : (ZMod f)ˣ, χ (u : ZMod f) * ζ ^ (u : ZMod f).val := by
  simp only [tau, rootAddChar_apply]

private lemma sum_units_mul_eq_sum_zmod {R : Type*} [CommRing R] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter R f) (g : ZMod f → R) :
    ∑ u : (ZMod f)ˣ, χ (u : ZMod f) * g (u : ZMod f) = ∑ x : ZMod f, χ x * g x := by
  classical
  have hmap : ∑ u : (ZMod f)ˣ, χ (u : ZMod f) * g (u : ZMod f) =
      ∑ x ∈ Finset.univ.map ⟨Units.val, fun _ _ h ↦ Units.ext h⟩, χ x * g x := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x _ hx_not_mem
  have hnot_unit : ¬ IsUnit x := fun hxu ↦
    hx_not_mem (Finset.mem_map.mpr ⟨hxu.unit, Finset.mem_univ _, hxu.unit_spec⟩)
  rw [MulChar.map_nonunit χ hnot_unit, zero_mul]

/-- Identification of the unit-group Gauss sum `tau χ hζ` with Mathlib's full-ring `gaussSum`. -/
theorem tau_eq_gaussSum {R : Type*} [CommRing R] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter R f) {ζ : R} (hζ : IsPrimitiveRoot ζ f) :
    tau χ hζ = gaussSum χ (rootAddChar f hζ) :=
  sum_units_mul_eq_sum_zmod χ (rootAddChar f hζ)

/-- Character-twisted exponential sum
$\sum_{u \in (\mathbb{Z}/f\mathbb{Z})^\times} \chi(u)\,\zeta^{u m}$ at $m \in \mathbb{N}$. -/
noncomputable def twistedExpSum {R : Type*} [CommRing R] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter R f) {ζ : R} (hζ : IsPrimitiveRoot ζ f) (m : ℕ) : R :=
  ∑ u : (ZMod f)ˣ, χ (u : ZMod f) * rootAddChar f hζ ((m : ZMod f) * (u : ZMod f))

/-- Identification of `twistedExpSum` with a shifted Dirichlet `gaussSum`. -/
theorem twistedExpSum_eq_gaussSum_mulShift {R : Type*} [CommRing R] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter R f) {ζ : R} (hζ : IsPrimitiveRoot ζ f) (m : ℕ) :
    twistedExpSum χ hζ m = gaussSum χ ((rootAddChar f hζ).mulShift (m : ZMod f)) :=
  sum_units_mul_eq_sum_zmod χ (fun x ↦ rootAddChar f hζ ((m : ZMod f) * x))

/-- Explicit expansion of `twistedExpSum` via natural-number powers $\zeta^{u \cdot m}$. -/
theorem twistedExpSum_eq_sum_units_pow {R : Type*} [CommRing R] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter R f) {ζ : R} (hζ : IsPrimitiveRoot ζ f) (m : ℕ) :
    twistedExpSum χ hζ m = ∑ u : (ZMod f)ˣ, χ (u : ZMod f) * ζ ^ ((u : ZMod f).val * m) := by
  rw [twistedExpSum]
  refine Finset.sum_congr rfl ?_
  intro u _
  congr 1
  rw [rootAddChar_apply]
  apply pow_eq_pow_of_modEq _ hζ.pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, Nat.cast_mul, mul_comm]

/-- At frequency $m = 1$, `twistedExpSum` recovers $\tau(\chi, \zeta)$. -/
@[scoped simp]
theorem twistedExpSum_one {R : Type*} [CommRing R] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter R f) {ζ : R} (hζ : IsPrimitiveRoot ζ f) :
    twistedExpSum χ hζ 1 = tau χ hζ := by
  rw [twistedExpSum_eq_gaussSum_mulShift, tau_eq_gaussSum, Nat.cast_one, AddChar.mulShift_one]

/-- **Coprime Gauss-sum factorization**: whenever $\gcd(m, f) = 1$,
`twistedExpSum χ hζ m = χ⁻¹ m * tau χ hζ` for every Dirichlet character $\chi$ modulo $f$. -/
theorem twistedExpSum_of_coprime {R : Type*} [CommRing R] {f : ℕ} [NeZero f]
    (χ : DirichletCharacter R f) {ζ : R} (hζ : IsPrimitiveRoot ζ f) {m : ℕ}
    (hm : m.Coprime f) :
    twistedExpSum χ hζ m = χ⁻¹ (m : ZMod f) * tau χ hζ := by
  let um : (ZMod f)ˣ := ZMod.unitOfCoprime m hm
  have hum : (um : ZMod f) = (m : ZMod f) := ZMod.coe_unitOfCoprime m hm
  rw [twistedExpSum_eq_gaussSum_mulShift, tau_eq_gaussSum, ← hum, gaussSum_mulShift_eq]

/-- **Non-coprime Fourier vanishing**: for a primitive Dirichlet character $\chi$ modulo $f$ over
an integral domain, `twistedExpSum χ hζ m = 0` whenever $\neg \mathrm{Coprime}\ m\ f$. -/
theorem twistedExpSum_eq_zero_of_not_coprime {R : Type*} [CommRing R] [IsDomain R]
    {f : ℕ} [NeZero f] {χ : DirichletCharacter R f} (hχ : χ.IsPrimitive)
    {ζ : R} (hζ : IsPrimitiveRoot ζ f) {m : ℕ} (hm : ¬ m.Coprime f) :
    twistedExpSum χ hζ m = 0 := by
  have hnot_unit : ¬ IsUnit (m : ZMod f) := by
    rwa [ZMod.isUnit_iff_coprime]
  rw [twistedExpSum_eq_gaussSum_mulShift]
  exact gaussSum_eq_zero_of_isPrimitive_of_not_isPrimitive
    ((rootAddChar f hζ).mulShift (m : ZMod f)) hχ
    (AddChar.not_isPrimitive_mulShift (rootAddChar f hζ) hnot_unit)

/-- **Unified primitive Fourier factorization**: for a primitive Dirichlet character $\chi$ modulo
$f$ over an integral domain and every $m \in \mathbb{N}$,
`twistedExpSum χ hζ m = χ⁻¹ m * tau χ hζ`. -/
theorem twistedExpSum_eq_inv_mul_tau {R : Type*} [CommRing R] [IsDomain R]
    {f : ℕ} [NeZero f] {χ : DirichletCharacter R f} (hχ : χ.IsPrimitive)
    {ζ : R} (hζ : IsPrimitiveRoot ζ f) (m : ℕ) :
    twistedExpSum χ hζ m = χ⁻¹ (m : ZMod f) * tau χ hζ := by
  rw [twistedExpSum_eq_gaussSum_mulShift, tau_eq_gaussSum]
  exact gaussSum_mulShift_of_isPrimitive (rootAddChar f hζ) hχ (m : ZMod f)

/-- **Gauss-sum duality (`tau_mul_tau_inv`)**: for a primitive Dirichlet character $\chi$ modulo
$f$
and primitive $f$-th root of unity $\zeta$ in an integral domain,
$\tau(\chi, \zeta)\,\tau(\chi^{-1}, \zeta) = \chi(-1)\,f$. -/
theorem tau_mul_tau_inv {R : Type*} [CommRing R] [IsDomain R]
    {f : ℕ} [NeZero f] {χ : DirichletCharacter R f} (hχ : χ.IsPrimitive)
    {ζ : R} (hζ : IsPrimitiveRoot ζ f) :
    tau χ hζ * tau χ⁻¹ hζ = χ (-1) * (f : R) := by
  rw [tau_eq_gaussSum, tau_eq_gaussSum]
  have hprod :=
    DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
      hχ (isPrimitive_rootAddChar f hζ)
  rwa [ZMod.card] at hprod

/-- Nonvanishing of $\tau(\chi, \zeta)$ for primitive $\chi$ modulo $f$ over an integral domain. -/
theorem tau_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {f : ℕ} [NeZero f] {χ : DirichletCharacter R f} (hχ : χ.IsPrimitive)
    {ζ : R} (hζ : IsPrimitiveRoot ζ f) :
    tau χ hζ ≠ 0 := by
  rw [tau_eq_gaussSum]
  exact DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hχ (isPrimitive_rootAddChar f hζ)

/-- Euclidean norm $\lvert \tau(\chi, \zeta) \rvert = \sqrt{f}$ of a primitive complex Gauss
sum. -/
theorem norm_tau_eq_sqrt {f : ℕ} [NeZero f] {χ : DirichletCharacter ℂ f}
    (hχ : χ.IsPrimitive) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ f) :
    ‖tau χ hζ‖ = Real.sqrt f := by
  rw [tau_eq_gaussSum]
  exact hχ.norm_gaussSum (isPrimitive_rootAddChar f hζ)

end GaussAndGaloisInversion

/-! ### 2. Satake Hecke Polynomials, $p$-Stabilization, and Pro-$p$ $U_p^n$ Recurrences -/

section SatakeAndHeckeRecurrence

/-- Satake root parameters $(\alpha_p, \beta_p)$ in a commutative ring $E$ attached to a prime
$p$,
weight $k \ge 2$, Hecke eigenvalue $a_p$, and nebentypus value $\varepsilon(p)$, satisfying
$\alpha_p + \beta_p = a_p$ and $\alpha_p \beta_p = \varepsilon(p) p^{k - 1}$. -/
structure SatakeRootPair (E : Type*) [CommRing E] where
  /-- Prime $p$ of the local Hecke polynomial. -/
  prime : ℕ
  /-- Modular weight $k \ge 2$. -/
  weight : ℕ
  /-- Eigenvalue $a_p$ of the Hecke operator $T_p$. -/
  ap : E
  /-- Nebentypus character value $\varepsilon(p)$ at $p$. -/
  epsP : E
  /-- First Satake root $\alpha_p$. -/
  alpha : E
  /-- Second Satake root $\beta_p$. -/
  beta : E
  /-- Primality of $p$. -/
  prime_isPrime : prime.Prime
  /-- Weight bound $k \ge 2$. -/
  two_le_weight : 2 ≤ weight
  /-- Elementary symmetric sum $\alpha_p + \beta_p = a_p$. -/
  sum_roots : alpha + beta = ap
  /-- Elementary symmetric product $\alpha_p \beta_p = \varepsilon(p) p^{k - 1}$. -/
  prod_roots : alpha * beta = epsP * (prime : E) ^ (weight - 1)

/-- Local Hecke polynomial $H_p(X) = 1 - a_p X + \varepsilon(p) p^{k - 1} X^2$ at $X \in E$. -/
def heckePoly {E : Type*} [CommRing E] (S : SatakeRootPair E) (X : E) : E :=
  1 - S.ap * X + S.epsP * (S.prime : E) ^ (S.weight - 1) * X ^ 2

/-- At $X = 0$, the local Hecke polynomial evaluates to $1$. -/
@[scoped simp]
theorem heckePoly_zero {E : Type*} [CommRing E] (S : SatakeRootPair E) :
    heckePoly S 0 = 1 := by
  simp only [heckePoly, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]

/-- **Satake Hecke polynomial factorization**:
$1 - a_p X + \varepsilon(p) p^{k - 1} X^2 = (1 - \alpha_p X)(1 - \beta_p X)$. -/
theorem heckePoly_eq_mul_linear {E : Type*} [CommRing E] (S : SatakeRootPair E) (X : E) :
    heckePoly S X = (1 - S.alpha * X) * (1 - S.beta * X) := by
  rw [heckePoly, ← S.sum_roots, ← S.prod_roots]
  ring

/-- Homogeneous degree-$n$ symmetric sum
$s_n(\alpha_p, \beta_p) = \sum_{j = 0}^{n} \alpha_p^j \beta_p^{n - j}$ governing $U_p^n$. -/
def satakeSymPower {E : Type*} [CommRing E] (S : SatakeRootPair E) (n : ℕ) : E :=
  ∑ j ∈ Finset.range (n + 1), S.alpha ^ j * S.beta ^ (n - j)

/-- At $n = 0$, $s_0(\alpha_p, \beta_p) = 1$. -/
@[scoped simp]
theorem satakeSymPower_zero {E : Type*} [CommRing E] (S : SatakeRootPair E) :
    satakeSymPower S 0 = 1 := by
  simp only [satakeSymPower, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    pow_zero, mul_one]

/-- At $n = 1$, $s_1(\alpha_p, \beta_p) = a_p$. -/
@[scoped simp]
theorem satakeSymPower_one {E : Type*} [CommRing E] (S : SatakeRootPair E) :
    satakeSymPower S 1 = S.ap := by
  rw [satakeSymPower, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, pow_zero, one_mul, Nat.sub_self, pow_one, mul_one]
  rw [add_comm, S.sum_roots]

/-- Step decomposition $s_{n + 1} = \alpha_p\,s_n + \beta_p^{n + 1}$. -/
theorem satakeSymPower_succ_left {E : Type*} [CommRing E] (S : SatakeRootPair E) (n : ℕ) :
    satakeSymPower S (n + 1) = S.alpha * satakeSymPower S n + S.beta ^ (n + 1) := by
  have hsum : satakeSymPower S (n + 1) =
      (∑ j ∈ Finset.range (n + 1), S.alpha ^ (j + 1) * S.beta ^ (n + 1 - (j + 1))) +
        S.alpha ^ 0 * S.beta ^ (n + 1 - 0) :=
    Finset.sum_range_succ' (fun j ↦ S.alpha ^ j * S.beta ^ (n + 1 - j)) (n + 1)
  rw [hsum, pow_zero, one_mul, Nat.sub_zero]
  congr 1
  rw [satakeSymPower, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [Nat.succ_sub_succ_eq_sub, pow_succ]
  ring

/-- Telescoping identity
$(\alpha_p - \beta_p)\,s_n(\alpha_p, \beta_p) = \alpha_p^{n + 1} - \beta_p^{n + 1}$. -/
theorem sub_mul_satakeSymPower {E : Type*} [CommRing E] (S : SatakeRootPair E) (n : ℕ) :
    (S.alpha - S.beta) * satakeSymPower S n = S.alpha ^ (n + 1) - S.beta ^ (n + 1) := by
  induction n with
  | zero => rw [satakeSymPower_zero, mul_one, zero_add, pow_one, pow_one]
  | succ n ih =>
    rw [satakeSymPower_succ_left, mul_add, ← mul_assoc, mul_comm (S.alpha - S.beta) S.alpha,
      mul_assoc, ih]
    ring

/-- Two-term Hecke recurrence $s_{n + 2} = a_p\,s_{n + 1} - \varepsilon(p) p^{k - 1}\,s_n$. -/
theorem satakeSymPower_recurrence {E : Type*} [CommRing E] (S : SatakeRootPair E) (n : ℕ) :
    satakeSymPower S (n + 2) =
      S.ap * satakeSymPower S (n + 1) -
        S.epsP * (S.prime : E) ^ (S.weight - 1) * satakeSymPower S n := by
  rw [satakeSymPower_succ_left S (n + 1), satakeSymPower_succ_left S n, ← S.sum_roots,
    ← S.prod_roots]
  ring

/-- Normalized Fourier sequence $a : \mathbb{N} \to E$ satisfying the $T_p$ Hecke recurrence. -/
def IsHeckeEigenSequence {E : Type*} [CommRing E] (S : SatakeRootPair E) (a : ℕ → E) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧
    ∀ m : ℕ, a (S.prime * m) =
      S.ap * a m -
        if S.prime ∣ m then S.epsP * (S.prime : E) ^ (S.weight - 1) * a (m / S.prime) else 0

/-- $p$-stabilized Fourier coefficients
$a_m(f_\alpha) = a_m - \mathbf{1}_{p \mid m}\,\beta_p\,a_{m / p}$ attached to $\alpha_p$. -/
def pStabilizedCoeff {E : Type*} [CommRing E] (S : SatakeRootPair E) (a : ℕ → E) (m : ℕ) : E :=
  a m - if S.prime ∣ m then S.beta * a (m / S.prime) else 0

/-- At $m = 0$, $p$-stabilization preserves $a_0 = 0$. -/
@[scoped simp]
theorem pStabilizedCoeff_zero {E : Type*} [CommRing E] (S : SatakeRootPair E)
    {a : ℕ → E} (ha : IsHeckeEigenSequence S a) :
    pStabilizedCoeff S a 0 = 0 := by
  simp only [pStabilizedCoeff, dvd_zero, ↓reduceIte, Nat.zero_div, ha.1, mul_zero, sub_self]

/-- Whenever $p \nmid m$, $a_m(f_\alpha) = a_m$. -/
theorem pStabilizedCoeff_of_not_dvd {E : Type*} [CommRing E] (S : SatakeRootPair E)
    (a : ℕ → E) {m : ℕ} (hm : ¬ S.prime ∣ m) :
    pStabilizedCoeff S a m = a m := by
  simp only [pStabilizedCoeff, hm, ↓reduceIte, sub_zero]

/-- Normalization $a_1(f_\alpha) = 1$ of the $p$-stabilized eigenform. -/
@[scoped simp]
theorem pStabilizedCoeff_one {E : Type*} [CommRing E] (S : SatakeRootPair E)
    {a : ℕ → E} (ha : IsHeckeEigenSequence S a) :
    pStabilizedCoeff S a 1 = 1 := by
  rw [pStabilizedCoeff_of_not_dvd S a S.prime_isPrime.not_dvd_one, ha.2.1]

/-- **Exact $U_p$-eigenform identity**: $a_{p m}(f_\alpha) = \alpha_p\,a_m(f_\alpha)$ for all
$m \in \mathbb{N}$. -/
theorem pStabilizedCoeff_mul_prime {E : Type*} [CommRing E] (S : SatakeRootPair E)
    {a : ℕ → E} (ha : IsHeckeEigenSequence S a) (m : ℕ) :
    pStabilizedCoeff S a (S.prime * m) = S.alpha * pStabilizedCoeff S a m := by
  rw [pStabilizedCoeff, ite_eq_left (Nat.dvd_mul_right S.prime m),
    Nat.mul_div_cancel_left m S.prime_isPrime.pos, ha.2.2 m, ← S.sum_roots, ← S.prod_roots,
    pStabilizedCoeff]
  by_cases hm : S.prime ∣ m
  · simp only [hm, ↓reduceIte]
    ring
  · simp only [hm, ↓reduceIte]
    ring

/-- **Pro-$p$ tower $U_p^n$-eigenform law**: $a_{p^n m}(f_\alpha) = \alpha_p^n\,a_m(f_\alpha)$
across all $n, m \in \mathbb{N}$. -/
theorem pStabilizedCoeff_pow_mul {E : Type*} [CommRing E] (S : SatakeRootPair E)
    {a : ℕ → E} (ha : IsHeckeEigenSequence S a) (n m : ℕ) :
    pStabilizedCoeff S a (S.prime ^ n * m) = S.alpha ^ n * pStabilizedCoeff S a m := by
  induction n generalizing m with
  | zero => rw [pow_zero, one_mul, pow_zero, one_mul]
  | succ n ih =>
    have hmul : S.prime ^ (n + 1) * m = S.prime ^ n * (S.prime * m) := by
      rw [pow_succ]
      ring
    rw [hmul, ih (S.prime * m), pStabilizedCoeff_mul_prime S ha m, pow_succ]
    ring

/-- **General $U_p^n$ recurrence across pro-$p$ towers ($n \ge 1$)**: for every $n \ge 1$ and $m$,
$a_{p^n m} = s_n(\alpha_p, \beta_p)\,a_m
- \mathbf{1}_{p \mid m}\,\varepsilon(p) p^{k - 1}\,s_{n - 1}(\alpha_p, \beta_p)\,a_{m / p}$. -/
theorem hecke_up_iter_formula {E : Type*} [CommRing E] (S : SatakeRootPair E)
    {a : ℕ → E} (ha : IsHeckeEigenSequence S a) :
    ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
      a (S.prime ^ n * m) =
        satakeSymPower S n * a m -
          if S.prime ∣ m then
            S.epsP * (S.prime : E) ^ (S.weight - 1) * satakeSymPower S (n - 1) * a (m / S.prime)
          else 0 := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction d with
  | zero =>
    intro m
    rw [zero_add, pow_one, satakeSymPower_one, Nat.sub_self, satakeSymPower_zero, mul_one]
    exact ha.2.2 m
  | succ d ih =>
    intro m
    have hmul : S.prime ^ (d + 1 + 1) * m = S.prime ^ (d + 1) * (S.prime * m) := by
      rw [pow_succ]
      ring
    rw [hmul, ih (Nat.le_add_left 1 d) (S.prime * m), ite_eq_left (Nat.dvd_mul_right S.prime m),
      Nat.mul_div_cancel_left m S.prime_isPrime.pos, ha.2.2 m,
      show d + 1 - 1 = d by omega, show d + 1 + 1 - 1 = d + 1 by omega,
      show d + 1 + 1 = d + 2 by omega, satakeSymPower_recurrence S d]
    by_cases hm : S.prime ∣ m
    · simp only [hm, ↓reduceIte]
      ring
    · simp only [hm, ↓reduceIte]
      ring

/-- Specialization of the $U_p^n$ recurrence to $p \nmid m$:
$a_{p^n m} = s_n(\alpha_p, \beta_p)\,a_m$. -/
theorem hecke_up_iter_of_not_dvd {E : Type*} [CommRing E] (S : SatakeRootPair E)
    {a : ℕ → E} (ha : IsHeckeEigenSequence S a) (n : ℕ) {m : ℕ} (hm : ¬ S.prime ∣ m) :
    a (S.prime ^ n * m) = satakeSymPower S n * a m := by
  rcases eq_or_ne n 0 with rfl | hn_ne
  · rw [pow_zero, one_mul, satakeSymPower_zero, one_mul]
  · rw [hecke_up_iter_formula S ha n (Nat.one_le_iff_ne_zero.mpr hn_ne) m,
      ite_eq_right hm, sub_zero]

end SatakeAndHeckeRecurrence

/-! ### 3. Kato's Two-Regime $p$-Stabilized Twisted Trace and Crystalline Multiplier Algebra -/

section TwoRegimeTwistedEuler

/-- $p$-depleted arithmetic sequence setting all $p$-divisible indices to $0$. -/
def pDepletedSeq {R : Type*} [Zero R] (p : ℕ) (f : ℕ → R) (m : ℕ) : R :=
  if p ∣ m then 0 else f m

/-- At $m = 0$, the $p$-depleted sequence vanishes because $p \mid 0$. -/
@[scoped simp]
theorem pDepletedSeq_zero {R : Type*} [Zero R] (p : ℕ) (f : ℕ → R) :
    pDepletedSeq p f 0 = 0 := by
  simp only [pDepletedSeq, dvd_zero, ↓reduceIte]

/-- Three-term Dirichlet sequence supported on $\{1, p, p^2\}$ encoding the twisted local Hecke
Euler polynomial $1 - a_p \psi(p) p^{-s} + \varepsilon(p) p^{k - 1} \psi(p)^2 p^{-2 s}$. -/
def heckeEulerSeq {E : Type*} [CommRing E] (S : SatakeRootPair E) (ψ : ℕ → E) (d : ℕ) : E :=
  if d = 1 then 1
  else if d = S.prime then -S.ap * ψ S.prime
  else if d = S.prime ^ 2 then S.epsP * (S.prime : E) ^ (S.weight - 1) * ψ S.prime ^ 2
  else 0

private def betaStabilizerSeq {E : Type*} [CommRing E]
    (S : SatakeRootPair E) (ψ : ℕ → E) (d : ℕ) : E :=
  if d = 1 then 1 else if d = S.prime then -S.beta * ψ S.prime else 0

private lemma prime_three_distinct {p : ℕ} (hp : p.Prime) :
    1 ≠ p ∧ 1 ≠ p ^ 2 ∧ p ≠ p ^ 2 := by
  have hpp2 : p ^ 1 < p ^ 2 := Nat.pow_lt_pow_right hp.one_lt (by omega)
  exact ⟨hp.one_lt.ne, (one_lt_pow₀ hp.one_lt two_ne_zero).ne,
    by simpa only [pow_one] using hpp2.ne⟩

private lemma sum_three_support {E : Type*} [AddCommMonoid E] {p : ℕ} (hp : p.Prime)
    (g : ℕ → E) :
    ∑ d ∈ ({1, p, p ^ 2} : Finset ℕ), g d = g 1 + g p + g (p ^ 2) := by
  rcases prime_three_distinct hp with ⟨h1p, h1p2, hpp2⟩
  have h1 : 1 ∉ ({p, p ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1p, h1p2⟩
  have hp2 : p ∉ ({p ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    exact hpp2
  rw [Finset.sum_insert h1, Finset.sum_insert hp2, Finset.sum_singleton, ← add_assoc]

private lemma sum_divisors_eq_three_terms {E : Type*} [CommRing E]
    (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) (g : ℕ → E)
    (hg : ∀ d : ℕ, d ≠ 1 → d ≠ p → d ≠ p ^ 2 → g d = 0) :
    ∑ d ∈ n.divisors, g d =
      (if 1 ∣ n then g 1 else 0) + (if p ∣ n then g p else 0) +
        (if p ^ 2 ∣ n then g (p ^ 2) else 0) := by
  classical
  let T : Finset ℕ := {1, p, p ^ 2}
  have hsub : ∑ d ∈ n.divisors, g d = ∑ d ∈ T.filter (fun d ↦ d ∣ n), g d := by
    symm
    refine Finset.sum_subset (fun d hd ↦ Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hn⟩) ?_
    intro d hd hnot
    have hd_not : d ∉ T := fun hdT ↦ hnot (Finset.mem_filter.mpr ⟨hdT, (Nat.mem_divisors.mp hd).1⟩)
    simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
    exact hg d hd_not.1 hd_not.2.1 hd_not.2.2
  rw [hsub, Finset.sum_filter]
  exact sum_three_support hp (fun d ↦ if d ∣ n then g d else 0)

private lemma convolution_betaStabilizerSeq_eq_pStabilized {E : Type*} [CommRing E]
    (S : SatakeRootPair E) {a : ℕ → E} (ha : IsHeckeEigenSequence S a)
    {ψ : ℕ → E} (hψ_mul : ∀ x y : ℕ, ψ (x * y) = ψ x * ψ y) (n : ℕ) :
    (betaStabilizerSeq S ψ ⍟ (fun m ↦ ψ m * a m)) n = ψ n * pStabilizedCoeff S a n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.convolution_map_zero, pStabilizedCoeff_zero S ha, mul_zero]
  · rw [LSeries.convolution_def]
    change (∑ x ∈ n.divisorsAntidiagonal,
      betaStabilizerSeq S ψ x.1 * (ψ x.2 * a x.2)) = ψ n * pStabilizedCoeff S a n
    rw [Nat.sum_divisorsAntidiagonal (fun d q ↦ betaStabilizerSeq S ψ d * (ψ q * a q))]
    rcases prime_three_distinct S.prime_isPrime with ⟨h1p, h1p2, hpp2⟩
    rw [sum_divisors_eq_three_terms S.prime S.prime_isPrime n hn _
      (fun d hd1 hdp _ ↦ by simp only [betaStabilizerSeq, hd1, hdp, ↓reduceIte, zero_mul])]
    simp only [one_dvd, ↓reduceIte, Nat.div_one, betaStabilizerSeq, h1p.symm, h1p2.symm,
      hpp2.symm, zero_mul, ite_self, add_zero]
    rw [pStabilizedCoeff]
    by_cases hpn : S.prime ∣ n
    · obtain ⟨q, rfl⟩ := hpn
      have hdvd_pq : S.prime ∣ S.prime * q := Nat.dvd_mul_right S.prime q
      rw [ite_eq_left hdvd_pq, ite_eq_left hdvd_pq,
        Nat.mul_div_cancel_left q S.prime_isPrime.pos, hψ_mul S.prime q]
      ring
    · rw [ite_eq_right hpn, ite_eq_right hpn]
      ring

/-- **Dirichlet convolution $p$-Euler stripping identity**: for any completely multiplicative
sequence $\psi : \mathbb{N} \to E$ and Hecke eigen-sequence $a$, convolving $\psi \cdot a$ with
`heckeEulerSeq S ψ` kills all $p$-divisible indices and recovers `pDepletedSeq S.prime (ψ *
a)`. -/
theorem convolution_heckeEulerSeq_eq_pDepleted {E : Type*} [CommRing E]
    (S : SatakeRootPair E) {a : ℕ → E} (ha : IsHeckeEigenSequence S a)
    {ψ : ℕ → E} (hψ_mul : ∀ x y : ℕ, ψ (x * y) = ψ x * ψ y) (n : ℕ) :
    (heckeEulerSeq S ψ ⍟ (fun m ↦ ψ m * a m)) n =
      pDepletedSeq S.prime (fun m ↦ ψ m * a m) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [LSeries.convolution_map_zero, pDepletedSeq_zero]
  · rw [LSeries.convolution_def]
    change (∑ x ∈ n.divisorsAntidiagonal,
      heckeEulerSeq S ψ x.1 * (ψ x.2 * a x.2)) = pDepletedSeq S.prime (fun m ↦ ψ m * a m) n
    rw [Nat.sum_divisorsAntidiagonal (fun d q ↦ heckeEulerSeq S ψ d * (ψ q * a q))]
    rcases prime_three_distinct S.prime_isPrime with ⟨h1p, h1p2, hpp2⟩
    rw [sum_divisors_eq_three_terms S.prime S.prime_isPrime n hn _
      (fun d hd1 hdp hdp2 ↦ by simp only [heckeEulerSeq, hd1, hdp, hdp2, ↓reduceIte, zero_mul])]
    simp only [one_dvd, ↓reduceIte, Nat.div_one, heckeEulerSeq, h1p.symm, h1p2.symm, hpp2.symm]
    have hp_pos : 0 < S.prime := S.prime_isPrime.pos
    by_cases hpn : S.prime ∣ n
    · simp only [pDepletedSeq, hpn, ↓reduceIte]
      by_cases hp2n : S.prime ^ 2 ∣ n
      · obtain ⟨m₀, rfl⟩ := hp2n
        have hn_eq : S.prime ^ 2 * m₀ = S.prime * (S.prime * m₀) := by ring
        have hdiv1 : S.prime ^ 2 * m₀ / S.prime = S.prime * m₀ :=
          hn_eq ▸ Nat.mul_div_cancel_left (S.prime * m₀) hp_pos
        rw [ite_eq_left (Nat.dvd_mul_right (S.prime ^ 2) m₀), hdiv1,
          Nat.mul_div_cancel_left m₀ (pow_pos hp_pos 2), hn_eq, hψ_mul S.prime (S.prime * m₀),
          hψ_mul S.prime m₀, ha.2.2 (S.prime * m₀),
          ite_eq_left (Nat.dvd_mul_right S.prime m₀), Nat.mul_div_cancel_left m₀ hp_pos]
        ring
      · obtain ⟨q, rfl⟩ := hpn
        have hnot_pq : ¬ S.prime ∣ q := by
          rintro ⟨m₀, rfl⟩
          refine hp2n ⟨m₀, ?_⟩
          ring
        rw [ite_eq_right hp2n, Nat.mul_div_cancel_left q hp_pos, hψ_mul S.prime q, ha.2.2 q,
          ite_eq_right hnot_pq]
        ring
    · have hnot_p2n : ¬ S.prime ^ 2 ∣ n := fun hp2n ↦
        hpn (dvd_trans (dvd_pow_self S.prime two_ne_zero) hp2n)
      simp only [pDepletedSeq, hpn, hnot_p2n, ↓reduceIte]
      ring

private lemma three_term_lseries {p : ℕ} (hp : p.Prime) (g : ℕ → ℂ)
    (hg : ∀ d : ℕ, d ≠ 1 → d ≠ p → d ≠ p ^ 2 → g d = 0) (s : ℂ) :
    LSeriesSummable g s ∧
      LSeries g s = g 1 + g p * (p : ℂ) ^ (-s) + g (p ^ 2) * ((p : ℂ) ^ (-s)) ^ 2 := by
  have hvanish : ∀ n ∉ ({1, p, p ^ 2} : Finset ℕ), LSeries.term g s n = 0 := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · exact LSeries.term_zero _ _
    · rw [LSeries.term_of_ne_zero hn0, hg n hn.1 hn.2.1 hn.2.2, zero_div]
  refine ⟨summable_of_ne_finset_zero hvanish, ?_⟩
  have hp2_cpow : ((p ^ 2 : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ 2 := by
    rw [pow_two, Nat.cast_mul, Complex.natCast_mul_natCast_cpow p p s, pow_two]
  rw [LSeries, tsum_eq_sum hvanish, sum_three_support hp,
    LSeries.term_of_ne_zero one_ne_zero, LSeries.term_of_ne_zero hp.ne_zero,
    LSeries.term_of_ne_zero (pow_ne_zero 2 hp.ne_zero), Nat.cast_one, one_cpow, div_one,
    hp2_cpow, cpow_neg, div_eq_mul_inv, div_eq_mul_inv, inv_pow]

/-- Exact evaluation of `LSeries (heckeEulerSeq S ψ) s` as the factored Satake Euler polynomial
$(1 - \alpha_p\,\psi(p)\,p^{-s})(1 - \beta_p\,\psi(p)\,p^{-s})$. -/
theorem LSeries_heckeEulerSeq (S : SatakeRootPair ℂ) (ψ : ℕ → ℂ) (s : ℂ) :
    LSeries (heckeEulerSeq S ψ) s =
      (1 - S.alpha * ψ S.prime * (S.prime : ℂ) ^ (-s)) *
        (1 - S.beta * ψ S.prime * (S.prime : ℂ) ^ (-s)) := by
  rcases prime_three_distinct S.prime_isPrime with ⟨h1p, h1p2, hpp2⟩
  rw [(three_term_lseries S.prime_isPrime (heckeEulerSeq S ψ)
    (fun d hd1 hdp hdp2 ↦ by simp only [heckeEulerSeq, hd1, hdp, hdp2, ↓reduceIte]) s).2]
  simp only [heckeEulerSeq, ↓reduceIte, h1p.symm, h1p2.symm, hpp2.symm]
  rw [← S.sum_roots, ← S.prod_roots]
  ring

/-- **$p$-stabilized twisted $L$-series Euler identity**: for any Dirichlet character $\chi$
modulo
$M$ and convergent twisted $L$-series $L(f, \chi^{-1}, s)$,
$L(f_\alpha, \chi^{-1}, s) = (1 - \beta_p\,\chi^{-1}(p)\,p^{-s})\,L(f, \chi^{-1}, s)$. -/
theorem LSeries_pStabilized_eq_one_sub_beta_mul {M : ℕ} (S : SatakeRootPair ℂ)
    {a : ℕ → ℂ} (ha : IsHeckeEigenSequence S a) (χ : DirichletCharacter ℂ M) {s : ℂ}
    (hsum : LSeriesSummable (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m) s) :
    LSeries (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * pStabilizedCoeff S a m) s =
      (1 - S.beta * χ⁻¹ (S.prime : ZMod M) * (S.prime : ℂ) ^ (-s)) *
        LSeries (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m) s := by
  let ψ : ℕ → ℂ := fun m ↦ χ⁻¹ (m : ZMod M)
  rcases prime_three_distinct S.prime_isPrime with ⟨h1p, h1p2, hpp2⟩
  have hbeta := three_term_lseries S.prime_isPrime (betaStabilizerSeq S ψ)
    (fun d hd1 hdp _ ↦ by simp only [betaStabilizerSeq, hd1, hdp, ↓reduceIte]) s
  have hconv : (fun m ↦ ψ m * pStabilizedCoeff S a m) =
      betaStabilizerSeq S ψ ⍟ (fun m ↦ ψ m * a m) := by
    ext m
    exact (convolution_betaStabilizerSeq_eq_pStabilized S ha
      (fun x y ↦ by simp only [ψ, Nat.cast_mul, map_mul]) m).symm
  change LSeries (fun m ↦ ψ m * pStabilizedCoeff S a m) s = _
  rw [hconv, LSeries_convolution' hbeta.1 hsum, hbeta.2]
  simp only [betaStabilizerSeq, ↓reduceIte, h1p.symm, h1p2.symm, hpp2.symm, zero_mul, add_zero]
  ring

/-- **Full $p$-Euler factor stripping on twisted $L$-series**: for any Dirichlet character $\chi$
modulo $M$ and convergent twisted $L$-series $L(f, \chi^{-1}, s)$,
$L_{\{p\}}(f, \chi^{-1}, s)
= (1 - \alpha_p\,\chi^{-1}(p)\,p^{-s})(1 - \beta_p\,\chi^{-1}(p)\,p^{-s})\,L(f, \chi^{-1}, s)$. -/
theorem LSeries_pDepleted_eq_eulerFactor_mul {M : ℕ} (S : SatakeRootPair ℂ)
    {a : ℕ → ℂ} (ha : IsHeckeEigenSequence S a) (χ : DirichletCharacter ℂ M) {s : ℂ}
    (hsum : LSeriesSummable (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m) s) :
    LSeries (pDepletedSeq S.prime (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m)) s =
      (1 - S.alpha * χ⁻¹ (S.prime : ZMod M) * (S.prime : ℂ) ^ (-s)) *
        (1 - S.beta * χ⁻¹ (S.prime : ZMod M) * (S.prime : ℂ) ^ (-s)) *
          LSeries (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m) s := by
  let ψ : ℕ → ℂ := fun m ↦ χ⁻¹ (m : ZMod M)
  have hhecke := (three_term_lseries S.prime_isPrime (heckeEulerSeq S ψ)
    (fun d hd1 hdp hdp2 ↦ by simp only [heckeEulerSeq, hd1, hdp, hdp2, ↓reduceIte]) s).1
  have hconv : pDepletedSeq S.prime (fun m ↦ ψ m * a m) =
      heckeEulerSeq S ψ ⍟ (fun m ↦ ψ m * a m) := by
    ext m
    exact (convolution_heckeEulerSeq_eq_pDepleted S ha
      (fun x y ↦ by simp only [ψ, Nat.cast_mul, map_mul]) m).symm
  change LSeries (pDepletedSeq S.prime (fun m ↦ ψ m * a m)) s = _
  rw [hconv, LSeries_convolution' hhecke hsum, LSeries_heckeEulerSeq, mul_assoc]

/-- **Kato Regime I (Ramified Pro-$p$ Tower Coefficient Trace, $n \ge 1$)**: for an arbitrary
pro-$p$ tower modulus $M = N p^n$ ($n \ge 1$), primitive character $\chi$ modulo $M$, primitive
$M$-th root of unity $\zeta$, and nonzero $\alpha_p \in E^\times$, summing
$\alpha_p^{-n}\,\chi(u)\,a_{p^n m}(f_\alpha)\,\zeta^{u m}$ over
$(\mathbb{Z}/N p^n\mathbb{Z})^\times$ annihilates all $p \mid m$ terms and extracts
$\tau(\chi, \zeta)\,\mathbf{1}_{p \nmid m}\,\chi^{-1}(m)\,a_m$. -/
theorem ramified_tower_coeff_trace {E : Type*} [Field E] (M : TowerModulus)
    (S : SatakeRootPair E) (hp_eq : S.prime = M.prime)
    {a : ℕ → E} (ha : IsHeckeEigenSequence S a) (hα : S.alpha ≠ 0)
    (χ : DirichletCharacter E M.modulus) (hχ : χ.IsPrimitive)
    {ζ : E} (hζ : IsPrimitiveRoot ζ M.modulus) (m : ℕ) :
    let hM : NeZero M.modulus := ⟨M.modulus_ne_zero⟩
    S.alpha⁻¹ ^ M.exponent *
        @galoisTwistedTrace E _ M.modulus hM χ
          (fun u ↦ pStabilizedCoeff S a (M.prime ^ M.exponent * m) *
            @rootAddChar E _ M.modulus hM ζ hζ ((m : ZMod M.modulus) * (u : ZMod M.modulus))) =
      @tau E _ M.modulus hM χ ζ hζ *
        pDepletedSeq M.prime (fun q : ℕ ↦ χ⁻¹ (q : ZMod M.modulus) * a q) m := by
  intro hM
  have htrace :
      @galoisTwistedTrace E _ M.modulus hM χ
          (fun u ↦ pStabilizedCoeff S a (M.prime ^ M.exponent * m) *
            @rootAddChar E _ M.modulus hM ζ hζ ((m : ZMod M.modulus) * (u : ZMod M.modulus))) =
        pStabilizedCoeff S a (M.prime ^ M.exponent * m) *
          @twistedExpSum E _ M.modulus hM χ ζ hζ m := by
    rw [galoisTwistedTrace_def, twistedExpSum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  rw [htrace]
  by_cases hpm : M.prime ∣ m
  · have hnot_cop : ¬ m.Coprime M.modulus :=
      Nat.not_coprime_of_dvd_of_dvd M.prime_isPrime.one_lt hpm M.prime_dvd_modulus.1
    simp only [pDepletedSeq, hpm, ↓reduceIte,
      @twistedExpSum_eq_zero_of_not_coprime E _ _ M.modulus hM χ hχ ζ hζ m hnot_cop, mul_zero]
  · have hstab : pStabilizedCoeff S a (M.prime ^ M.exponent * m) = S.alpha ^ M.exponent * a m := by
      rw [← hp_eq, pStabilizedCoeff_pow_mul S ha M.exponent m,
        pStabilizedCoeff_of_not_dvd S a (hp_eq ▸ hpm)]
    have hcancel : S.alpha⁻¹ ^ M.exponent * S.alpha ^ M.exponent = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero M.exponent hα)]
    simp only [pDepletedSeq, hpm, ↓reduceIte]
    rw [hstab, @twistedExpSum_eq_inv_mul_tau E _ _ M.modulus hM χ hχ ζ hζ m]
    calc
      S.alpha⁻¹ ^ M.exponent * (S.alpha ^ M.exponent * a m *
          (χ⁻¹ (m : ZMod M.modulus) * @tau E _ M.modulus hM χ ζ hζ)) =
          (S.alpha⁻¹ ^ M.exponent * S.alpha ^ M.exponent) *
            (@tau E _ M.modulus hM χ ζ hζ * (χ⁻¹ (m : ZMod M.modulus) * a m)) := by ring
      _ = @tau E _ M.modulus hM χ ζ hζ * (χ⁻¹ (m : ZMod M.modulus) * a m) := by
        rw [hcancel, one_mul]

/-- At any pro-$p$ tower modulus $M = N p^n$ ($n \ge 1$), $\chi^{-1}(m)$ vanishes on $p \mid m$,
so
$L_{\{p\}}(f, \chi^{-1}, s) = L(f, \chi^{-1}, s)$. -/
theorem LSeries_pDepleted_eq_self_of_towerModulus (M : TowerModulus)
    (a : ℕ → ℂ) (χ : DirichletCharacter ℂ M.modulus) (s : ℂ) :
    LSeries (pDepletedSeq M.prime (fun m : ℕ ↦ χ⁻¹ (m : ZMod M.modulus) * a m)) s =
      LSeries (fun m : ℕ ↦ χ⁻¹ (m : ZMod M.modulus) * a m) s := by
  congr 1
  ext m
  by_cases hpm : M.prime ∣ m
  · have hnot_cop : ¬ m.Coprime M.modulus :=
      Nat.not_coprime_of_dvd_of_dvd M.prime_isPrime.one_lt hpm M.prime_dvd_modulus.1
    have hnot_unit : ¬ IsUnit (m : ZMod M.modulus) := by
      rwa [ZMod.isUnit_iff_coprime]
    simp only [pDepletedSeq, hpm, ↓reduceIte, MulChar.map_nonunit χ⁻¹ hnot_unit, zero_mul]
  · simp only [pDepletedSeq, hpm, ↓reduceIte]

/-- **Kato Regime I (Ramified Pro-$p$ Tower $L$-Series Trace Formula, $n \ge 1$)**: for an
arbitrary tower modulus $M = N p^n$ ($n \ge 1$), primitive $\chi$ modulo $M$, primitive $M$-th root
of unity $\zeta \in \mathbb{C}$, $\alpha_p \neq 0$, and `LSeriesSummable a s`,
$\alpha_p^{-n} \sum_{u \in (\mathbb{Z}/M\mathbb{Z})^\times}
\chi(u)\,L(m \mapsto a_{p^n m}(f_\alpha)\,\zeta^{u m}, s)
= \tau(\chi, \zeta)\,L_{\{p\}}(f, \chi^{-1}, s)$. -/
theorem ramified_tower_LSeries_trace (M : TowerModulus)
    (S : SatakeRootPair ℂ) (hp_eq : S.prime = M.prime)
    {a : ℕ → ℂ} (ha : IsHeckeEigenSequence S a) (hα : S.alpha ≠ 0)
    (χ : DirichletCharacter ℂ M.modulus) (hχ : χ.IsPrimitive)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M.modulus) {s : ℂ} (hsum_a : LSeriesSummable a s) :
    let hM : NeZero M.modulus := ⟨M.modulus_ne_zero⟩
    S.alpha⁻¹ ^ M.exponent *
        ∑ u : (ZMod M.modulus)ˣ,
          χ (u : ZMod M.modulus) *
            LSeries (fun m : ℕ ↦ pStabilizedCoeff S a (M.prime ^ M.exponent * m) *
              @rootAddChar ℂ _ M.modulus hM ζ hζ
                ((m : ZMod M.modulus) * (u : ZMod M.modulus))) s =
      @tau ℂ _ M.modulus hM χ ζ hζ *
        LSeries (pDepletedSeq M.prime (fun m : ℕ ↦ χ⁻¹ (m : ZMod M.modulus) * a m)) s := by
  intro hM
  have hnorm_zeta (x : ZMod M.modulus) : ‖@rootAddChar ℂ _ M.modulus hM ζ hζ x‖ = 1 := by
    rw [@rootAddChar_apply ℂ _ M.modulus hM ζ hζ x, norm_pow,
      Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one M.modulus_ne_zero, one_pow]
  have hbeta := (three_term_lseries S.prime_isPrime (betaStabilizerSeq S (fun _ ↦ 1))
    (fun d hd1 hdp _ ↦ by simp only [betaStabilizerSeq, hd1, hdp, ↓reduceIte]) s).1
  have hstab_conv : pStabilizedCoeff S a = betaStabilizerSeq S (fun _ ↦ 1) ⍟ a := by
    ext m
    simpa only [one_mul] using
      (convolution_betaStabilizerSeq_eq_pStabilized S ha (ψ := fun _ ↦ (1 : ℂ))
        (fun _ _ ↦ (mul_one 1).symm) m).symm
  have hsum_stab : LSeriesSummable (pStabilizedCoeff S a) s := by
    rw [hstab_conv]
    exact (hbeta.LSeriesHasSum.convolution hsum_a.LSeriesHasSum).LSeriesSummable
  let fShift (u : (ZMod M.modulus)ˣ) (m : ℕ) : ℂ :=
    χ (u : ZMod M.modulus) * (pStabilizedCoeff S a (M.prime ^ M.exponent * m) *
      @rootAddChar ℂ _ M.modulus hM ζ hζ ((m : ZMod M.modulus) * (u : ZMod M.modulus)))
  have hsum_shift (u : (ZMod M.modulus)ˣ) : LSeriesSummable (fShift u) s := by
    refine Summable.of_norm_bounded
      (hsum_stab.norm.mul_left (‖χ (u : ZMod M.modulus)‖ * ‖S.alpha ^ M.exponent‖)) (fun m ↦ ?_)
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [LSeries.term_zero, norm_zero, mul_zero, le_rfl]
    · have hpow_eq : pStabilizedCoeff S a (M.prime ^ M.exponent * m) =
          S.alpha ^ M.exponent * pStabilizedCoeff S a m :=
        hp_eq ▸ pStabilizedCoeff_pow_mul S ha M.exponent m
      rw [LSeries.norm_term_eq, ite_eq_right hm0, LSeries.norm_term_eq, ite_eq_right hm0]
      simp only [fShift, hpow_eq, norm_mul, hnorm_zeta, mul_one, mul_div_assoc]
      exact le_of_eq (mul_assoc _ _ _).symm
  have hpull (u : (ZMod M.modulus)ˣ) :
      χ (u : ZMod M.modulus) *
          LSeries (fun m : ℕ ↦ pStabilizedCoeff S a (M.prime ^ M.exponent * m) *
            @rootAddChar ℂ _ M.modulus hM ζ hζ ((m : ZMod M.modulus) * (u : ZMod M.modulus))) s =
        LSeries (fShift u) s :=
    (LSeries_smul _ _ s).symm
  simp_rw [hpull]
  rw [← (LSeriesHasSum.sum (S := Finset.univ)
    (fun u _ ↦ (hsum_shift u).LSeriesHasSum)).LSeries_eq, ← LSeries_smul, ← LSeries_smul]
  congr 1
  ext m
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, fShift]
  exact ramified_tower_coeff_trace M S hp_eq ha hα χ hχ hζ m

/-- Unramified local $p$-Euler factor $(1 - \alpha_p p^{-r})(1 - \beta_p p^{-r})$ in $E$. -/
def unramifiedEulerFactor {E : Type*} [Field E] (S : SatakeRootPair E) (r : ℤ) : E :=
  (1 - S.alpha * (S.prime : E) ^ (-r)) * (1 - S.beta * (S.prime : E) ^ (-r))

/-- **Kato Regime II (Unramified $\chi_p = 1$ Euler Factor Identity)**: whenever $(p : E) \neq 0$,
$(1 - \alpha_p p^{-r})(1 - \beta_p p^{-r}) = 1 - a_p p^{-r} + \varepsilon(p) p^{k - 1 - 2 r}$
for every integer $r \in \mathbb{Z}$ (in particular every critical $1 \le r \le k - 1$). -/
theorem unramifiedEulerFactor_eq_hecke_zpow {E : Type*} [Field E] (S : SatakeRootPair E)
    (hp_ne : (S.prime : E) ≠ 0) (r : ℤ) :
    unramifiedEulerFactor S r =
      1 - S.ap * (S.prime : E) ^ (-r) +
        S.epsP * (S.prime : E) ^ ((S.weight : ℤ) - 1 - 2 * r) := by
  have hk_sub : ((S.weight - 1 : ℕ) : ℤ) = (S.weight : ℤ) - 1 :=
    Nat.cast_sub (le_trans (by omega) S.two_le_weight)
  have hzpow :
      (S.prime : E) ^ (S.weight - 1) * ((S.prime : E) ^ (-r)) ^ 2 =
        (S.prime : E) ^ ((S.weight : ℤ) - 1 - 2 * r) := by
    rw [← zpow_natCast (S.prime : E) (S.weight - 1), hk_sub, sq, ← zpow_add₀ hp_ne,
      ← zpow_add₀ hp_ne]
    congr 1
    ring
  rw [unramifiedEulerFactor]
  calc
    (1 - S.alpha * (S.prime : E) ^ (-r)) * (1 - S.beta * (S.prime : E) ^ (-r)) =
        1 - (S.alpha + S.beta) * (S.prime : E) ^ (-r) +
          (S.alpha * S.beta) * ((S.prime : E) ^ (-r)) ^ 2 := by ring
    _ = 1 - S.ap * (S.prime : E) ^ (-r) +
          S.epsP * (S.prime : E) ^ ((S.weight : ℤ) - 1 - 2 * r) := by
      rw [S.sum_roots, S.prod_roots, mul_assoc, hzpow]

/-- **Unramified $\chi_p = 1$ $L$-series Euler-factor identity**: when $\chi(p) = 1$ and
$L(f, \chi^{-1}, r)$ converges at $r \in \mathbb{Z}$,
$L_{\{p\}}(f, \chi^{-1}, r) = \mathrm{unramifiedEulerFactor}(S, r)\,L(f, \chi^{-1}, r)$. -/
theorem LSeries_pDepleted_unramified_eq_eulerFactor_mul {M : ℕ} (S : SatakeRootPair ℂ)
    {a : ℕ → ℂ} (ha : IsHeckeEigenSequence S a) (χ : DirichletCharacter ℂ M)
    (hχp : χ (S.prime : ZMod M) = 1) (r : ℤ)
    (hsum : LSeriesSummable (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m) (r : ℂ)) :
    LSeries (pDepletedSeq S.prime (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m)) (r : ℂ) =
      unramifiedEulerFactor S r * LSeries (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m) (r : ℂ) := by
  have hχp_inv : χ⁻¹ (S.prime : ZMod M) = 1 := by
    rw [MulChar.inv_apply_eq_inv, hχp, Ring.inverse_one]
  have hcpow : (S.prime : ℂ) ^ (-(r : ℂ)) = (S.prime : ℂ) ^ (-r) := by
    rw [← Int.cast_neg, Complex.cpow_intCast]
  rw [LSeries_pDepleted_eq_eulerFactor_mul S ha χ hsum, hχp_inv, mul_one, mul_one, hcpow,
    unramifiedEulerFactor]

/-- Perrin-Riou / Kato crystalline Frobenius multiplier
$(1 - p^{r - 1} \varphi^{-1})(1 - p^{-r} \varphi)^{-1}$ in $E$ at integer twist $r \in
\mathbb{Z}$. -/
def crystallineMultiplier {E : Type*} [Field E] (p : ℕ) (r : ℤ) (phi : E) : E :=
  (1 - (p : E) ^ (r - 1) * phi⁻¹) * (1 - (p : E) ^ (-r) * phi)⁻¹

/-- Unfolding of `crystallineMultiplier`. -/
@[scoped simp]
theorem crystallineMultiplier_def {E : Type*} [Field E] (p : ℕ) (r : ℤ) (phi : E) :
    crystallineMultiplier p r phi =
      (1 - (p : E) ^ (r - 1) * phi⁻¹) * (1 - (p : E) ^ (-r) * phi)⁻¹ :=
  rfl

/-- **Crystalline multiplier cancellation against the unramified $p$-Euler factor**: when
$1 - \alpha_p p^{-r} \neq 0$, multiplying `unramifiedEulerFactor S r` by
`crystallineMultiplier S.prime r S.alpha` leaves
$(1 - p^{r - 1} \alpha_p^{-1})(1 - \beta_p p^{-r})$. -/
theorem crystallineMultiplier_mul_unramifiedEulerFactor {E : Type*} [Field E]
    (S : SatakeRootPair E) (r : ℤ)
    (hnondeg : 1 - S.alpha * (S.prime : E) ^ (-r) ≠ 0) :
    crystallineMultiplier S.prime r S.alpha * unramifiedEulerFactor S r =
      (1 - (S.prime : E) ^ (r - 1) * S.alpha⁻¹) * (1 - S.beta * (S.prime : E) ^ (-r)) := by
  have hcomm : 1 - (S.prime : E) ^ (-r) * S.alpha = 1 - S.alpha * (S.prime : E) ^ (-r) := by
    ring
  rw [crystallineMultiplier_def, unramifiedEulerFactor, hcomm]
  calc
    (1 - (S.prime : E) ^ (r - 1) * S.alpha⁻¹) * (1 - S.alpha * (S.prime : E) ^ (-r))⁻¹ *
        ((1 - S.alpha * (S.prime : E) ^ (-r)) * (1 - S.beta * (S.prime : E) ^ (-r))) =
        (1 - (S.prime : E) ^ (r - 1) * S.alpha⁻¹) *
          ((1 - S.alpha * (S.prime : E) ^ (-r))⁻¹ * (1 - S.alpha * (S.prime : E) ^ (-r))) *
            (1 - S.beta * (S.prime : E) ^ (-r)) := by ring
    _ = (1 - (S.prime : E) ^ (r - 1) * S.alpha⁻¹) * (1 - S.beta * (S.prime : E) ^ (-r)) := by
      rw [inv_mul_cancel₀ hnondeg, mul_one]

/-- **Crystalline multiplier on $L_{\{p\}}(f, \chi^{-1}, r)$ in the unramified regime**: when
$\chi(p) = 1$ and $1 - \alpha_p p^{-r} \neq 0$, multiplying $L_{\{p\}}(f, \chi^{-1}, r)$ by
`crystallineMultiplier S.prime r S.alpha` yields
$(1 - p^{r - 1} \alpha_p^{-1})(1 - \beta_p p^{-r})\,L(f, \chi^{-1}, r)$. -/
theorem crystallineMultiplier_mul_LSeries_pDepleted {M : ℕ} (S : SatakeRootPair ℂ)
    {a : ℕ → ℂ} (ha : IsHeckeEigenSequence S a) (χ : DirichletCharacter ℂ M)
    (hχp : χ (S.prime : ZMod M) = 1) (r : ℤ)
    (hnondeg : 1 - S.alpha * (S.prime : ℂ) ^ (-r) ≠ 0)
    (hsum : LSeriesSummable (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m) (r : ℂ)) :
    crystallineMultiplier S.prime r S.alpha *
        LSeries (pDepletedSeq S.prime (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m)) (r : ℂ) =
      (1 - (S.prime : ℂ) ^ (r - 1) * S.alpha⁻¹) * (1 - S.beta * (S.prime : ℂ) ^ (-r)) *
        LSeries (fun m : ℕ ↦ χ⁻¹ (m : ZMod M) * a m) (r : ℂ) := by
  rw [LSeries_pDepleted_unramified_eq_eulerFactor_mul S ha χ hχp r hsum, ← mul_assoc,
    crystallineMultiplier_mul_unramifiedEulerFactor S r hnondeg]

/-- **Operator-level Cayley-Hamilton crystalline resolvent**: for any $E$-linear endomorphism
$\Phi : D \to_E D$ satisfying
$\Phi^2 - a_p \Phi + \varepsilon(p) p^{k - 1} \cdot \mathrm{id}_D = 0$,
$(1 - a_p p^{-r}) \cdot \mathrm{id}_D + p^{-r} \Phi$ is the adjugate inverse of
$\mathrm{id}_D - p^{-r} \Phi$ with determinant `unramifiedEulerFactor S r`. -/
theorem cayley_hamilton_crystalline_resolvent {E : Type*} [Field E]
    {D : Type*} [AddCommGroup D] [Module E D]
    (S : SatakeRootPair E) (hp_ne : (S.prime : E) ≠ 0) (r : ℤ)
    (Phi : Module.End E D)
    (hCH : Phi * Phi - S.ap • Phi + (S.epsP * (S.prime : E) ^ (S.weight - 1)) •
      (1 : Module.End E D) = 0) :
    ((1 : Module.End E D) - ((S.prime : E) ^ (-r)) • Phi) *
        ((1 - S.ap * (S.prime : E) ^ (-r)) • (1 : Module.End E D) +
          ((S.prime : E) ^ (-r)) • Phi) =
      unramifiedEulerFactor S r • (1 : Module.End E D) := by
  ext v
  have hv : Phi (Phi v) = S.ap • Phi v - (S.epsP * (S.prime : E) ^ (S.weight - 1)) • v := by
    have h0 := LinearMap.congr_fun hCH v
    change (Phi (Phi v) - S.ap • Phi v) + (S.epsP * (S.prime : E) ^ (S.weight - 1)) • v = 0 at h0
    calc
      Phi (Phi v) = ((Phi (Phi v) - S.ap • Phi v) +
          (S.epsP * (S.prime : E) ^ (S.weight - 1)) • v) +
          (S.ap • Phi v - (S.epsP * (S.prime : E) ^ (S.weight - 1)) • v) := by abel
      _ = S.ap • Phi v - (S.epsP * (S.prime : E) ^ (S.weight - 1)) • v := by
        rw [h0, zero_add]
  rw [unramifiedEulerFactor_eq_hecke_zpow S hp_ne r]
  have hk_sub : ((S.weight - 1 : ℕ) : ℤ) = (S.weight : ℤ) - 1 :=
    Nat.cast_sub (le_trans (by omega) S.two_le_weight)
  have hzpow :
      (S.prime : E) ^ (-r) * ((S.prime : E) ^ (-r) * (S.epsP * (S.prime : E) ^ (S.weight - 1))) =
        S.epsP * (S.prime : E) ^ ((S.weight : ℤ) - 1 - 2 * r) := by
    rw [← zpow_natCast (S.prime : E) (S.weight - 1), hk_sub]
    calc
      (S.prime : E) ^ (-r) *
          ((S.prime : E) ^ (-r) * (S.epsP * (S.prime : E) ^ ((S.weight : ℤ) - 1))) =
          S.epsP * ((S.prime : E) ^ ((S.weight : ℤ) - 1) *
            ((S.prime : E) ^ (-r) * (S.prime : E) ^ (-r))) := by ring
      _ = S.epsP * (S.prime : E) ^ ((S.weight : ℤ) - 1 - 2 * r) := by
        rw [← zpow_add₀ hp_ne, ← zpow_add₀ hp_ne]
        congr 2
        ring
  change ((1 - S.ap * (S.prime : E) ^ (-r)) • v + ((S.prime : E) ^ (-r)) • Phi v) -
      ((S.prime : E) ^ (-r)) • Phi ((1 - S.ap * (S.prime : E) ^ (-r)) • v +
        ((S.prime : E) ^ (-r)) • Phi v) =
    (1 - S.ap * (S.prime : E) ^ (-r) + S.epsP * (S.prime : E) ^ ((S.weight : ℤ) - 1 - 2 * r)) • v
  rw [map_add, map_smul, map_smul, hv, ← hzpow]
  module

/-- **Smoothed parity-projected ramified Kato trace synthesis**: combining
`katoSmoothingMultiplier`,
`criticalParityProjector`, and the ramified pro-$p$ tower `LSeries` trace at arbitrary $M = N p^n$
($n \ge 1$) and critical $r$ on a matching Betti eigenclass $\iota(\omega) = \epsilon(r,
\chi)\,\omega$. -/
theorem smoothed_parity_ramified_LSeries_trace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (M : TowerModulus) (S : SatakeRootPair ℂ) (hp_eq : S.prime = M.prime)
    {a : ℕ → ℂ} (ha : IsHeckeEigenSequence S a) (hα : S.alpha ≠ 0)
    (χ : DirichletCharacter ℂ M.modulus) (hχ : χ.IsPrimitive)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M.modulus) (r c d : ℕ)
    (hsum_a : LSeriesSummable a (r : ℂ)) (iota : Module.End ℂ V)
    (hiota : ∀ v : V, iota (iota v) = v) {ω : V}
    (hω : iota ω = criticalParitySign r χ • ω) :
    let hM : NeZero M.modulus := ⟨M.modulus_ne_zero⟩
    (katoSmoothingMultiplier S.weight r χ c d * S.alpha⁻¹ ^ M.exponent *
        ∑ u : (ZMod M.modulus)ˣ,
          χ (u : ZMod M.modulus) *
            LSeries (fun m : ℕ ↦ pStabilizedCoeff S a (M.prime ^ M.exponent * m) *
              @rootAddChar ℂ _ M.modulus hM ζ hζ
                ((m : ZMod M.modulus) * (u : ZMod M.modulus))) (r : ℂ)) •
      criticalParityProjector r χ iota ω =
      (katoSmoothingMultiplier S.weight r χ c d * @tau ℂ _ M.modulus hM χ ζ hζ *
        LSeries (pDepletedSeq M.prime
          (fun m : ℕ ↦ χ⁻¹ (m : ZMod M.modulus) * a m)) (r : ℂ)) • ω := by
  intro hM
  have hfix : criticalParityProjector r χ iota ω = ω :=
    (parityProjector_eq_self_iff (two_ne_zero : (2 : ℂ) ≠ 0)
      (criticalParitySign_sq_eq_one r χ) hiota ω).mpr hω
  rw [hfix, mul_assoc (katoSmoothingMultiplier S.weight r χ c d),
    ramified_tower_LSeries_trace M S hp_eq ha hα χ hχ hζ hsum_a, mul_assoc]

end TwoRegimeTwistedEuler

/-! ### 4. Concrete Non-Degenerate Producers and Sharpness Counterexamples -/

section ConcreteProducersAndSharpness

/-- Canonical prime-power-supported Hecke eigen-sequence $m \mapsto s_{v_p(m)}(\alpha_p, \beta_p)$
on pure powers $m = p^e$ ($e \ge 0$) and $0$ off powers of $p$. -/
def localHeckeEigenSeq {E : Type*} [CommRing E] (S : SatakeRootPair E) (m : ℕ) : E :=
  if S.prime ^ Nat.log S.prime m = m then satakeSymPower S (Nat.log S.prime m) else 0

/-- Evaluation of `localHeckeEigenSeq` on pure prime powers $p^e$. -/
@[scoped simp]
theorem localHeckeEigenSeq_pow {E : Type*} [CommRing E] (S : SatakeRootPair E) (e : ℕ) :
    localHeckeEigenSeq S (S.prime ^ e) = satakeSymPower S e := by
  simp only [localHeckeEigenSeq, Nat.log_pow S.prime_isPrime.one_lt e, ↓reduceIte]

/-- **General producer for `IsHeckeEigenSequence`**: for every `S : SatakeRootPair E`,
`localHeckeEigenSeq S` satisfies the exact normalized $T_p$ Hecke recurrence. -/
theorem isHeckeEigenSequence_localHeckeEigenSeq {E : Type*} [CommRing E]
    (S : SatakeRootPair E) :
    IsHeckeEigenSequence S (localHeckeEigenSeq S) := by
  have hp1 : 1 < S.prime := S.prime_isPrime.one_lt
  have ha0 : localHeckeEigenSeq S 0 = 0 := by
    simp only [localHeckeEigenSeq, pow_ne_zero _ S.prime_isPrime.ne_zero, ↓reduceIte]
  have ha1 : localHeckeEigenSeq S 1 = 1 := by
    simpa only [pow_zero, satakeSymPower_zero] using localHeckeEigenSeq_pow S 0
  refine ⟨ha0, ha1, fun m ↦ ?_⟩
  by_cases hpow : S.prime ^ Nat.log S.prime m = m
  · let e : ℕ := Nat.log S.prime m
    have hm_eq : m = S.prime ^ e := hpow.symm
    have hpm : S.prime * S.prime ^ e = S.prime ^ (e + 1) := by rw [pow_succ, mul_comm]
    rw [hm_eq, hpm, localHeckeEigenSeq_pow S (e + 1), localHeckeEigenSeq_pow S e]
    rcases eq_or_ne e 0 with he0 | he0
    · rw [he0, pow_zero, ite_eq_right S.prime_isPrime.not_dvd_one, sub_zero, zero_add,
        satakeSymPower_one, satakeSymPower_zero, mul_one]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr he0)
      have hdiv : S.prime ^ (d + 1) / S.prime = S.prime ^ d := by
        rw [pow_succ, mul_comm, Nat.mul_div_cancel_left _ S.prime_isPrime.pos]
      rw [hd, ite_eq_left (dvd_pow_self S.prime (by omega)), hdiv, localHeckeEigenSeq_pow S d,
        show d + 1 + 1 = d + 2 by omega, satakeSymPower_recurrence S d]
  · have hnot_pm : S.prime ^ Nat.log S.prime (S.prime * m) ≠ S.prime * m := by
      intro hpm_eq
      rcases eq_or_ne m 0 with rfl | hm0
      · exact pow_ne_zero _ S.prime_isPrime.ne_zero (by simpa only [mul_zero] using hpm_eq)
      · have hle_pm : S.prime ≤ S.prime * m :=
          Nat.le_mul_of_pos_right S.prime (Nat.pos_of_ne_zero hm0)
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.log_pos hp1 hle_pm)
        rw [hk, pow_succ, mul_comm] at hpm_eq
        have hm_pow : S.prime ^ k = m := mul_left_cancel₀ S.prime_isPrime.ne_zero hpm_eq
        rw [← hm_pow, Nat.log_pow hp1 k] at hpow
        exact hpow rfl
    simp only [localHeckeEigenSeq, hpow, hnot_pm, ↓reduceIte, mul_zero, zero_sub]
    by_cases hdiv_m : S.prime ∣ m
    · obtain ⟨q, rfl⟩ := hdiv_m
      have hnot_q : S.prime ^ Nat.log S.prime q ≠ q := by
        intro hq
        apply hpow
        have hsq : S.prime * q = S.prime ^ (Nat.log S.prime q + 1) := by
          conv_lhs => rw [← hq, mul_comm, ← pow_succ]
        rw [hsq, Nat.log_pow hp1]
      rw [ite_eq_left (Nat.dvd_mul_right S.prime q),
        Nat.mul_div_cancel_left q S.prime_isPrime.pos]
      simp only [hnot_q, ↓reduceIte, mul_zero, neg_zero]
    · rw [ite_eq_right hdiv_m, neg_zero]

private lemma rpow_pow_nat_comm {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (e : ℕ) :
    (x ^ e) ^ y = (x ^ y) ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, Real.one_rpow]
  | succ e ih =>
    rw [pow_succ, Real.mul_rpow (pow_nonneg hx e) hx, ih, pow_succ]

/-- **Analytic convergence producer**: whenever $\alpha_p \neq \beta_p$,
$\lvert \alpha_p \rvert < p^{\mathrm{re}(s)}$, $\lvert \beta_p \rvert < p^{\mathrm{re}(s)}$, and
$\lvert \psi(m) \rvert \le 1$, `LSeries (fun m ↦ ψ m * localHeckeEigenSeq S m) s` converges. -/
theorem LSeriesSummable_twisted_localHeckeEigenSeq (S : SatakeRootPair ℂ)
    (hdist : S.alpha ≠ S.beta) {ψ : ℕ → ℂ} (hψ : ∀ m : ℕ, ‖ψ m‖ ≤ 1) {s : ℂ}
    (hα : ‖S.alpha‖ < (S.prime : ℝ) ^ s.re) (hβ : ‖S.beta‖ < (S.prime : ℝ) ^ s.re) :
    LSeriesSummable (fun m : ℕ ↦ ψ m * localHeckeEigenSeq S m) s := by
  have hp_pos : (0 : ℝ) < (S.prime : ℝ) := Nat.cast_pos.mpr S.prime_isPrime.pos
  have hpr_pos : 0 < (S.prime : ℝ) ^ s.re := Real.rpow_pos_of_pos hp_pos s.re
  rw [LSeriesSummable, ← (Nat.pow_right_injective S.prime_isPrime.two_le).summable_iff]
  · let C : ℝ := (‖S.alpha‖ + ‖S.beta‖) / ‖S.alpha - S.beta‖
    let q : ℝ := max ‖S.alpha‖ ‖S.beta‖ / (S.prime : ℝ) ^ s.re
    have hq0 : 0 ≤ q := div_nonneg (le_max_of_le_left (norm_nonneg _)) hpr_pos.le
    have hq1 : q < 1 := (div_lt_one hpr_pos).mpr (max_lt hα hβ)
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq0 hq1).mul_left C) (fun e ↦ ?_)
    rw [Function.comp_apply, LSeries.norm_term_eq,
      ite_eq_right (pow_ne_zero e S.prime_isPrime.ne_zero), norm_mul, localHeckeEigenSeq_pow]
    have hsym_bound : ‖satakeSymPower S e‖ ≤ C * max ‖S.alpha‖ ‖S.beta‖ ^ e := by
      have heq : satakeSymPower S e =
          (S.alpha ^ (e + 1) - S.beta ^ (e + 1)) / (S.alpha - S.beta) := by
        rw [eq_div_iff (sub_ne_zero.mpr hdist), mul_comm]
        exact sub_mul_satakeSymPower S e
      rw [heq, norm_div]
      have htri : ‖S.alpha ^ (e + 1) - S.beta ^ (e + 1)‖ ≤
          ‖S.alpha‖ ^ (e + 1) + ‖S.beta‖ ^ (e + 1) := by
        simpa only [norm_pow] using norm_sub_le (S.alpha ^ (e + 1)) (S.beta ^ (e + 1))
      have ha_le : ‖S.alpha‖ ^ (e + 1) ≤ ‖S.alpha‖ * max ‖S.alpha‖ ‖S.beta‖ ^ e := by
        rw [pow_succ']
        gcongr
        exact le_max_left _ _
      have hb_le : ‖S.beta‖ ^ (e + 1) ≤ ‖S.beta‖ * max ‖S.alpha‖ ‖S.beta‖ ^ e := by
        rw [pow_succ']
        gcongr
        exact le_max_right _ _
      have hnum : ‖S.alpha ^ (e + 1) - S.beta ^ (e + 1)‖ ≤
          (‖S.alpha‖ + ‖S.beta‖) * max ‖S.alpha‖ ‖S.beta‖ ^ e := by linarith
      simpa only [C, mul_div_right_comm] using
        div_le_div_of_nonneg_right hnum (norm_nonneg (S.alpha - S.beta))
    have hrpow : ((S.prime ^ e : ℕ) : ℝ) ^ s.re = ((S.prime : ℝ) ^ s.re) ^ e := by
      rw [Nat.cast_pow, rpow_pow_nat_comm hp_pos.le]
    have hprod_le : ‖ψ (S.prime ^ e)‖ * ‖satakeSymPower S e‖ ≤ C * max ‖S.alpha‖ ‖S.beta‖ ^ e := by
      calc
        ‖ψ (S.prime ^ e)‖ * ‖satakeSymPower S e‖ ≤ 1 * ‖satakeSymPower S e‖ :=
          mul_le_mul_of_nonneg_right (hψ _) (norm_nonneg _)
        _ = ‖satakeSymPower S e‖ := one_mul _
        _ ≤ C * max ‖S.alpha‖ ‖S.beta‖ ^ e := hsym_bound
    rw [hrpow, show C * q ^ e = C * max ‖S.alpha‖ ‖S.beta‖ ^ e / ((S.prime : ℝ) ^ s.re) ^ e by
      simp only [q, div_pow, mul_div_assoc]]
    exact div_le_div_of_nonneg_right hprod_le (pow_nonneg hpr_pos.le e)
  · intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · exact LSeries.term_zero _ _
    · have hnot : S.prime ^ Nat.log S.prime m ≠ m := fun heq ↦ hm ⟨Nat.log S.prime m, heq⟩
      rw [LSeries.term_of_ne_zero hm0]
      simp only [localHeckeEigenSeq, hnot, ↓reduceIte, mul_zero, zero_div]

/-- Closed computable `SatakeRootPair ℤ` ground producer #1 at $(p, k) = (5, 2)$:
$(\alpha_5, \beta_5) = (1, 5)$ with $a_5 = 6$ and $\varepsilon(5) = 1$. -/
def eisensteinSatakeFiveTwo : SatakeRootPair ℤ where
  prime := 5
  weight := 2
  ap := 6
  epsP := 1
  alpha := 1
  beta := 5
  prime_isPrime := Nat.prime_five
  two_le_weight := by decide
  sum_roots := rfl
  prod_roots := rfl

/-- Closed computable `SatakeRootPair ℤ` ground producer #2 at $(p, k) = (5, 4)$:
$(\alpha_5, \beta_5) = (1, 125)$ with $a_5 = 126$ and $\varepsilon(5) = 1$. -/
def eisensteinSatakeFiveFour : SatakeRootPair ℤ where
  prime := 5
  weight := 4
  ap := 126
  epsP := 1
  alpha := 1
  beta := 125
  prime_isPrime := Nat.prime_five
  two_le_weight := by decide
  sum_roots := rfl
  prod_roots := rfl

/-- Closed ground witness #1: `localHeckeEigenSeq eisensteinSatakeFiveTwo` is a Hecke
eigen-sequence for `eisensteinSatakeFiveTwo`. -/
theorem isHeckeEigenSequence_eisensteinSatakeFiveTwo :
    IsHeckeEigenSequence eisensteinSatakeFiveTwo
      (localHeckeEigenSeq eisensteinSatakeFiveTwo) :=
  isHeckeEigenSequence_localHeckeEigenSeq eisensteinSatakeFiveTwo

/-- Closed ground witness #2: `localHeckeEigenSeq eisensteinSatakeFiveFour` is a Hecke
eigen-sequence for `eisensteinSatakeFiveFour`. -/
theorem isHeckeEigenSequence_eisensteinSatakeFiveFour :
    IsHeckeEigenSequence eisensteinSatakeFiveFour
      (localHeckeEigenSeq eisensteinSatakeFiveFour) :=
  isHeckeEigenSequence_localHeckeEigenSeq eisensteinSatakeFiveFour

/-- Verification of closed computable ground `SatakeRootPair ℤ` producers at $(5, 2)$ and $(5,
4)$. -/
theorem ground_satake_producers_nondegenerate :
    IsHeckeEigenSequence eisensteinSatakeFiveTwo
      (localHeckeEigenSeq eisensteinSatakeFiveTwo) ∧
      IsHeckeEigenSequence eisensteinSatakeFiveFour
        (localHeckeEigenSeq eisensteinSatakeFiveFour) ∧
      localHeckeEigenSeq eisensteinSatakeFiveTwo 25 = 31 ∧
      localHeckeEigenSeq eisensteinSatakeFiveFour 25 = 15751 := by
  refine ⟨isHeckeEigenSequence_localHeckeEigenSeq eisensteinSatakeFiveTwo,
    isHeckeEigenSequence_localHeckeEigenSeq eisensteinSatakeFiveFour, ?_, ?_⟩
  · have h25 : (25 : ℕ) = eisensteinSatakeFiveTwo.prime ^ 2 := rfl
    rw [h25, localHeckeEigenSeq_pow]
    decide
  · have h25 : (25 : ℕ) = eisensteinSatakeFiveFour.prime ^ 2 := rfl
    rw [h25, localHeckeEigenSeq_pow]
    decide

/-- Cuspidal Weil-number `SatakeRootPair ℂ` producer #1 at $(p, k) = (5, 2)$:
$\alpha_5 = -1 + 2 i$, $\beta_5 = -1 - 2 i$ ($a_5 = -2$, $\varepsilon(5) = 1$). -/
noncomputable def satakeFiveWeightTwo : SatakeRootPair ℂ where
  prime := 5
  weight := 2
  ap := -2
  epsP := 1
  alpha := -1 + 2 * Complex.I
  beta := -1 - 2 * Complex.I
  prime_isPrime := Nat.prime_five
  two_le_weight := by decide
  sum_roots := by ring
  prod_roots := by norm_num [Complex.ext_iff, sq]

/-- Cuspidal Weil-number `SatakeRootPair ℂ` producer #2 at $(p, k) = (5, 4)$:
$\alpha_5 = -2 + 11 i$, $\beta_5 = -2 - 11 i$ ($a_5 = -4$, $\alpha_5 \beta_5 = 125 = 5^3$). -/
noncomputable def satakeFiveWeightFour : SatakeRootPair ℂ where
  prime := 5
  weight := 4
  ap := -4
  epsP := 1
  alpha := -2 + 11 * Complex.I
  beta := -2 - 11 * Complex.I
  prime_isPrime := Nat.prime_five
  two_le_weight := by decide
  sum_roots := by ring
  prod_roots := by norm_num [Complex.ext_iff, sq]

/-- **Cuspidal Satake, Hecke, and Gauss-sum producer ($p = 5$, $n = 1, 2$, $k = 2, 4$)**:
nonvanishing Euler factors, crystalline multiplier, primitive Gauss-sum norms $\sqrt{5}$ and $5$,
and convergent critical `LSeries` at $r = 1$ ($k = 2$) and $r = 2, 3$ ($k = 4$). -/
theorem producer_cuspidal_satake_and_gauss :
    let ζ₅ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)
    let ζ₂₅ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 25)
    unramifiedEulerFactor satakeFiveWeightTwo 1 ≠ 0 ∧
      crystallineMultiplier 5 1 satakeFiveWeightTwo.alpha ≠ 0 ∧
      LSeriesSummable (localHeckeEigenSeq satakeFiveWeightTwo) 1 ∧
      LSeriesSummable (localHeckeEigenSeq satakeFiveWeightFour) 2 ∧
      LSeriesSummable (localHeckeEigenSeq satakeFiveWeightFour) 3 ∧
      ‖tau quadCharFive (Complex.isPrimitiveRoot_exp 5 (by omega) : IsPrimitiveRoot ζ₅ 5)‖ = √5 ∧
      ‖tau wildCharTwentyFive
        (Complex.isPrimitiveRoot_exp 25 (by omega) : IsPrimitiveRoot ζ₂₅ 25)‖ = 5 := by
  have hd2 : satakeFiveWeightTwo.alpha ≠ satakeFiveWeightTwo.beta := fun h ↦ by
    have him := congrArg Complex.im h
    norm_num [satakeFiveWeightTwo] at him
  have hd4 : satakeFiveWeightFour.alpha ≠ satakeFiveWeightFour.beta := fun h ↦ by
    have him := congrArg Complex.im h
    norm_num [satakeFiveWeightFour] at him
  have h1a : 1 - satakeFiveWeightTwo.alpha * (5 : ℂ) ^ (-1 : ℤ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    norm_num [satakeFiveWeightTwo, zpow_neg_one] at him
  have h1b : 1 - satakeFiveWeightTwo.beta * (5 : ℂ) ^ (-1 : ℤ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h
    norm_num [satakeFiveWeightTwo, zpow_neg_one] at him
  have h1ainv : 1 - (5 : ℂ) ^ ((1 : ℤ) - 1) * satakeFiveWeightTwo.alpha⁻¹ ≠ 0 := fun h ↦ by
    have ha_ne : satakeFiveWeightTwo.alpha ≠ 0 := fun ha0 ↦ by
      have him := congrArg Complex.im ha0
      norm_num [satakeFiveWeightTwo] at him
    have h' := congrArg (fun z ↦ z * satakeFiveWeightTwo.alpha) h
    simp only [sub_self, zpow_zero, one_mul, sub_mul, inv_mul_cancel₀ ha_ne, zero_mul] at h'
    have him := congrArg Complex.im h'
    norm_num [satakeFiveWeightTwo] at him
  have h5_sqrt : (5 : ℝ) = √25 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h25_sqrt : (25 : ℝ) = √625 := by
    rw [show (625 : ℝ) = 25 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hn2a : ‖satakeFiveWeightTwo.alpha‖ < (5 : ℝ) ^ (1 : ℂ).re := by
    rw [Complex.one_re, Real.rpow_one, Complex.norm_def, Complex.normSq_apply, h5_sqrt]
    exact Real.sqrt_lt_sqrt (by norm_num [satakeFiveWeightTwo]) (by norm_num [satakeFiveWeightTwo])
  have hn2b : ‖satakeFiveWeightTwo.beta‖ < (5 : ℝ) ^ (1 : ℂ).re := by
    rw [Complex.one_re, Real.rpow_one, Complex.norm_def, Complex.normSq_apply, h5_sqrt]
    exact Real.sqrt_lt_sqrt (by norm_num [satakeFiveWeightTwo]) (by norm_num [satakeFiveWeightTwo])
  have hnorm4 (s : ℂ) (hs : (25 : ℝ) ≤ (5 : ℝ) ^ s.re) :
      ‖satakeFiveWeightFour.alpha‖ < (5 : ℝ) ^ s.re ∧
        ‖satakeFiveWeightFour.beta‖ < (5 : ℝ) ^ s.re := by
    have h25 : √125 < (25 : ℝ) := by
      rw [h25_sqrt]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hna : ‖satakeFiveWeightFour.alpha‖ = √125 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num [satakeFiveWeightFour]
    have hnb : ‖satakeFiveWeightFour.beta‖ = √125 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num [satakeFiveWeightFour]
    exact ⟨hna.trans_lt (h25.trans_le hs), hnb.trans_lt (h25.trans_le hs)⟩
  refine ⟨mul_ne_zero h1a h1b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [crystallineMultiplier_def, mul_comm (((5 : ℕ) : ℂ) ^ (-1 : ℤ)) satakeFiveWeightTwo.alpha]
    exact mul_ne_zero h1ainv (inv_ne_zero h1a)
  · simpa only [one_mul] using LSeriesSummable_twisted_localHeckeEigenSeq satakeFiveWeightTwo hd2
      (ψ := fun _ ↦ 1) (fun _ ↦ by norm_num) hn2a hn2b
  · simpa only [one_mul] using LSeriesSummable_twisted_localHeckeEigenSeq satakeFiveWeightFour hd4
      (ψ := fun _ ↦ 1) (fun _ ↦ by norm_num) (hnorm4 2 (by norm_num)).1 (hnorm4 2 (by norm_num)).2
  · simpa only [one_mul] using LSeriesSummable_twisted_localHeckeEigenSeq satakeFiveWeightFour hd4
      (ψ := fun _ ↦ 1) (fun _ ↦ by norm_num) (hnorm4 3 (by norm_num)).1 (hnorm4 3 (by norm_num)).2
  · simpa only [Nat.cast_ofNat] using
      norm_tau_eq_sqrt isPrimitive_quadCharFive (Complex.isPrimitiveRoot_exp 5 (by omega))
  · rw [norm_tau_eq_sqrt isPrimitive_wildCharTwentyFive (Complex.isPrimitiveRoot_exp 25 (by omega)),
      Nat.cast_ofNat, ← h5_sqrt]

/-- **Hypothesis Sharpness #1 (Imprimitive breakdown of $\gcd(m, M) > 1$ Fourier vanishing)**:
for the nonprincipal imprimitive character $\chi_{\mathrm{imp}}$ modulo $25 = 5^2$ induced from
`quadCharFive` and frequency $m = 5$ ($\gcd(5, 25) = 5 > 1$), `twistedExpSum` evaluates to
$5\,\tau(\mathrm{quadCharFive}, \zeta_5) \neq 0$, proving primitivity in
`twistedExpSum_eq_zero_of_not_coprime` cannot be omitted. -/
theorem sharpness_imprimitive_twentyFive_fourier :
    let hd : 5 ∣ 25 := by decide
    let χ_imp : DirichletCharacter ℂ 25 := DirichletCharacter.changeLevel hd quadCharFive
    let ζ₂₅ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 25)
    let hζ₂₅ : IsPrimitiveRoot ζ₂₅ 25 := Complex.isPrimitiveRoot_exp 25 (by omega)
    ¬ χ_imp.IsPrimitive ∧ χ_imp ≠ 1 ∧ 1 < Nat.gcd 5 25 ∧
      twistedExpSum χ_imp hζ₂₅ 5 ≠ 0 := by
  intro hd χ_imp ζ₂₅ hζ₂₅
  have hcond : χ_imp.conductor = 5 := by
    rw [DirichletCharacter.conductor_changeLevel,
      (DirichletCharacter.isPrimitive_def _).mp isPrimitive_quadCharFive]
  have hnot_prim : ¬ χ_imp.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, hcond]
    decide
  have hne1 : χ_imp ≠ 1 := by
    intro heq
    have h1 : χ_imp.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp heq
    omega
  let ζ₅ : ℂ := ζ₂₅ ^ 5
  have hζ₅ : IsPrimitiveRoot ζ₅ 5 := hζ₂₅.pow (by omega) (by norm_num : 25 = 5 * 5)
  have hfiber : twistedExpSum χ_imp hζ₂₅ 5 = (5 : ℂ) * tau quadCharFive hζ₅ := by
    rw [twistedExpSum, tau, ← Finset.sum_fiberwise_of_maps_to
      (fun u : (ZMod 25)ˣ ↦ fun _ ↦ Finset.mem_univ (ZMod.unitsMap hd u)), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    have hterm (u : (ZMod 25)ˣ)
        (hu : u ∈ Finset.univ.filter (fun u : (ZMod 25)ˣ ↦ ZMod.unitsMap hd u = v)) :
        χ_imp (u : ZMod 25) * rootAddChar 25 hζ₂₅ (((5 : ℕ) : ZMod 25) * (u : ZMod 25)) =
          quadCharFive (v : ZMod 5) * rootAddChar 5 hζ₅ (v : ZMod 5) := by
      have huv := (Finset.mem_filter.mp hu).2
      have hchar : χ_imp (u : ZMod 25) = quadCharFive (v : ZMod 5) := by
        rw [← huv, ← MulChar.coe_toUnitHom, ← MulChar.coe_toUnitHom,
          DirichletCharacter.changeLevel_toUnitHom, MonoidHom.comp_apply]
      have huv_mod : (u : ZMod 25).val ≡ (v : ZMod 5).val [MOD 5] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simpa only [ZMod.natCast_val, ZMod.cast_natCast hd, ZMod.cast_id', id_eq,
          ZMod.unitsMap_val] using congrArg Units.val huv
      have hmul_mod : 5 * (u : ZMod 25).val ≡ 5 * (v : ZMod 5).val [MOD 25] := by
        obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr huv_mod).symm
        apply Int.natCast_modEq_iff.mp
        refine (Int.modEq_iff_dvd.mpr ⟨k, ?_⟩).symm
        push_cast at hk ⊢
        linarith
      have hval_mod :
          (((5 : ℕ) : ZMod 25) * (u : ZMod 25)).val ≡ 5 * (u : ZMod 25).val [MOD 25] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, Nat.cast_mul]
      rw [hchar, rootAddChar_apply, rootAddChar_apply]
      congr 1
      change ζ₂₅ ^ (((5 : ℕ) : ZMod 25) * (u : ZMod 25)).val = (ζ₂₅ ^ 5) ^ (v : ZMod 5).val
      rw [← pow_mul]
      exact pow_eq_pow_of_modEq (hval_mod.trans hmul_mod) hζ₂₅.pow_eq_one
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨u₀, hu₀⟩ := ZMod.unitsMap_surjective hd v
    have hcard :
        (Finset.univ.filter (fun u : (ZMod 25)ˣ ↦ ZMod.unitsMap hd u = v)).card = 5 := by
      have hker :
          (Finset.univ.filter (fun k : (ZMod 25)ˣ ↦ ZMod.unitsMap hd k = 1)).card = 5 := by
        decide
      refine Eq.trans ?_ hker
      refine Finset.card_bij (fun u _ ↦ u₀⁻¹ * u) (fun u hu ↦ ?_)
        (fun _ _ _ _ heq ↦ mul_left_cancel heq) (fun k hk ↦ ?_)
      · rw [Finset.mem_filter] at hu ⊢
        exact ⟨Finset.mem_univ _, by rw [map_mul, map_inv, hu₀, hu.2, inv_mul_cancel]⟩
      · refine ⟨u₀ * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left u₀ k⟩
        rw [map_mul, hu₀, (Finset.mem_filter.mp hk).2, mul_one]
    rw [hcard, Nat.cast_ofNat]
  refine ⟨hnot_prim, hne1, by decide, ?_⟩
  rw [hfiber]
  exact mul_ne_zero (by norm_num) (tau_ne_zero isPrimitive_quadCharFive hζ₅)

/-- **Hypothesis Sharpness #2 (Mazur–Tate–Teitelbaum exceptional zero at $\alpha_p = p^r$)**:
for the rational Satake pair $(\alpha_5, \beta_5) = (5, 1)$ at $(p, k, r) = (5, 2, 1)$,
$1 - \alpha_5 5^{-1} = 0$, causing `unramifiedEulerFactor` and `crystallineMultiplier` to vanish
while $(1 - 5^{1 - 1} \alpha_5^{-1})(1 - \beta_5 5^{-1}) = \frac{16}{25} \neq 0$, proving that the
non-exceptionality hypothesis $1 - \alpha_p p^{-r} \neq 0$ in
`crystallineMultiplier_mul_unramifiedEulerFactor` cannot be omitted. -/
theorem sharpness_exceptional_zero_crystalline_multiplier :
    let S_exc : SatakeRootPair ℚ :=
      { prime := 5
        weight := 2
        ap := 6
        epsP := 1
        alpha := 5
        beta := 1
        prime_isPrime := Nat.prime_five
        two_le_weight := by decide
        sum_roots := by norm_num
        prod_roots := by norm_num }
    1 - S_exc.alpha * (S_exc.prime : ℚ) ^ (-1 : ℤ) = 0 ∧
      crystallineMultiplier S_exc.prime 1 S_exc.alpha * unramifiedEulerFactor S_exc 1 = 0 ∧
      (1 - (S_exc.prime : ℚ) ^ ((1 : ℤ) - 1) * S_exc.alpha⁻¹) *
        (1 - S_exc.beta * (S_exc.prime : ℚ) ^ (-1 : ℤ)) = 16 / 25 := by
  intro S_exc
  refine ⟨by norm_num [S_exc], ?_, by norm_num [S_exc]⟩
  have hz : unramifiedEulerFactor S_exc 1 = 0 := by
    rw [unramifiedEulerFactor]
    norm_num [S_exc]
  rw [hz, mul_zero]

end ConcreteProducersAndSharpness

end NumberTheory.GaussTwistedEuler
