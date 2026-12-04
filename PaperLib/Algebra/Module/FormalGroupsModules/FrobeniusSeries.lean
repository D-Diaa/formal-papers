module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.FormalGroup.Height.Basic

import Mathlib.Algebra.CharP.Quotient
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.Expand
import TauCeti.RingTheory.FormalGroup.NSMul.BaseChange
import TauCeti.RingTheory.MvPowerSeries.Equiv
import TauCeti.RingTheory.MvPowerSeries.Rename

/-!
# Lubin–Tate Uniformizers and Frobenius Series

Let $A$ be a commutative ring, $p$ a prime number, and $r$ a natural number. A **Lubin–Tate
uniformizer** (`PaperLib.IsLubinTateUniformizer p r π`) is a non-zero-divisor $\pi \in A$ dividing
$p$ such that $a^{p^r} \equiv a \pmod{\pi}$ for all $a \in A$ and $1 - \pi^d \in A^\times$ for all
$d \ge 1$. Over a local ring, any non-zero-divisor $\pi$ in the maximal ideal dividing $p$ and
inducing the $p^r$-power Frobenius on $A / (\pi)$ satisfies the unit condition automatically
(`PaperLib.IsLubinTateUniformizer.ofIsLocalRing`). Standard mixed-characteristic and
equal-characteristic instances are $(p : \mathbb{Z}_p)$
(`PaperLib.PadicInt.instIsLubinTateUniformizer`) and $X \in \mathbb{F}_p\llbracket X \rrbracket$
(`PaperLib.PowerSeries.instIsLubinTateUniformizerX`).

A **Frobenius series** (`PaperLib.FrobeniusSeries p r π`) is a formal power series
$f(T) \in A\llbracket T \rrbracket$ satisfying $f(0) = 0$, $[T^1]f(T) = \pi$, and
$f(T) \equiv T^{p^r} \pmod{\pi}$ coefficientwise. The fundamental Lubin–Tate multivariate
intertwining theorem (`PaperLib.FrobeniusSeries.existsUnique_intertwiner`) asserts that for any two
Frobenius series $f, g$ and any linear coefficients $c : \mathrm{Fin}\, m \to A$, there is a unique
$m$-variable power series $\Phi \in A\llbracket X_0, \dots, X_{m-1} \rrbracket$ with $\Phi(0) = 0$,
$[X_i]\Phi = c_i$, and $f(\Phi(X)) = \Phi(g(X_0), \dots, g(X_{m-1}))$.

Specializing this unique intertwiner constructs the commutative Lubin–Tate formal group law
`PaperLib.FrobeniusSeries.formalGroup`, the $A$-indexed family of intertwining formal group
homomorphisms `PaperLib.FrobeniusSeries.intertwineHom`, the canonical strict isomorphisms
`PaperLib.FrobeniusSeries.strictIso`, the identification of the cyclotomic Frobenius series
$(1 + T)^p - 1$ with $\mathbb{G}_m$ (`PaperLib.FrobeniusSeries.formalGroup_cyclotomic`), and the
residue-field height formula $h = r e$ when $\mathfrak{m}_A = (\pi)$ and $p = u \pi^e$
(`PaperLib.FrobeniusSeries.height_map_residue_formalGroup`).

## Main definitions

- `PaperLib.IsLubinTateUniformizer`: axiomatic Lubin–Tate uniformizer mixin over a commutative ring.
- `PaperLib.FrobeniusSeries`, `PaperLib.FrobeniusSeries.polynomial`,
  `PaperLib.FrobeniusSeries.cyclotomic`: bundled Frobenius series and canonical polynomial and
  cyclotomic examples.
- `PaperLib.FrobeniusSeries.intertwiner`: unique multivariate intertwining power series for a pair
  of Frobenius series and prescribed linear coefficients.
- `PaperLib.FrobeniusSeries.formalGroup`, `PaperLib.FrobeniusSeries.intertwineHom`,
  `PaperLib.FrobeniusSeries.strictIso`: Lubin–Tate formal group laws, intertwining homomorphisms,
  and canonical strict isomorphisms.

## Main results

- `PaperLib.IsLubinTateUniformizer.ofIsLocalRing`, `PaperLib.IsLubinTateUniformizer.mul_right`,
  `PaperLib.PadicInt.instIsLubinTateUniformizer`,
  `PaperLib.PowerSeries.instIsLubinTateUniformizerX`,
  `PaperLib.not_isLubinTateUniformizer_two_int`, `PaperLib.two_int_lubinTateUniformizer_sharpness`:
  local-ring criterion, parameter multiples, mixed-characteristic and equal-characteristic
  instances, and sharpness witnesses for `PaperLib.IsLubinTateUniformizer`.
- `PaperLib.FrobeniusSeries.existsUnique_intertwiner`,
  `PaperLib.FrobeniusSeries.subst_intertwiner_eq_intertwiner`: existence, uniqueness, and
  composition law for Lubin–Tate multivariate intertwining series.
- `PaperLib.FrobeniusSeries.instIsCommFormalGroup`, `PaperLib.FrobeniusSeries.intertwineHom_add`,
  `PaperLib.FrobeniusSeries.intertwineHom_comp`, `PaperLib.FrobeniusSeries.intertwineHom_pi`,
  `PaperLib.FrobeniusSeries.nsmulSeries_formalGroup`: commutativity and homomorphism laws for
  Lubin–Tate formal group laws.
- `PaperLib.FrobeniusSeries.formalGroup_cyclotomic`,
  `PaperLib.FrobeniusSeries.height_map_residue_formalGroup`,
  `PaperLib.FrobeniusSeries.exists_formalGroup_padicInt_height_eq`: cyclotomic identification with
  `FormalGroup.𝔾ₘ`, residue-field height formula $h = r e$, and arbitrary finite height existence
  over $\mathbb{Z}_p$.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. (2) 81
  (1965), 380–387, doi:10.2307/1970622.
* M. Hazewinkel, *Formal Groups and Applications*, 2nd ed., AMS Chelsea Publishing 375, American
  Mathematical Society, Providence, RI, 2012, ISBN 978-0-8218-5349-8, doi:10.1090/chel/375.
* A. Fröhlich, *Formal Groups*, Lecture Notes in Mathematics 74, Springer, Berlin, 1968,
  ISBN 3-540-04244-X, doi:10.1007/bfb0074373.

## Tags

Lubin-Tate, uniformizer, Frobenius series, formal group, height
-/

public section

open scoped nonZeroDivisors

namespace PaperLib

/-! ### Lubin–Tate uniformizers -/

section Uniformizer

/-- An element `π` of a commutative ring `A` is a Lubin–Tate uniformizer of parameters `(p, r)` if
`π` divides `p`, every element `a : A` satisfies `a ^ p ^ r ≡ a (mod π)`, `π` is a
non-zero-divisor, and `1 - π ^ d` is a unit in `A` for every positive exponent `d`. -/
class IsLubinTateUniformizer {A : Type*} [CommRing A] (p r : ℕ) (π : A) : Prop where
  /-- The uniformizer `π` divides `(p : A)`. -/
  dvd_prime_cast : π ∣ (p : A)
  /-- Every element of `A` equals its `p ^ r`-th power modulo `π`. -/
  dvd_pow_sub_self : ∀ a : A, π ∣ a ^ p ^ r - a
  /-- The uniformizer `π` is not a zero divisor in `A`. -/
  mem_nonZeroDivisors : π ∈ A⁰
  /-- Every element `1 - π ^ d` with `d ≠ 0` is a unit in `A`. -/
  isUnit_one_sub_pow : ∀ d : ℕ, d ≠ 0 → IsUnit (1 - π ^ d)

/-- Unpack `IsLubinTateUniformizer` into its four defining conditions. -/
@[grind =] theorem isLubinTateUniformizer_iff {A : Type*} [CommRing A] {p r : ℕ} {π : A} :
    IsLubinTateUniformizer p r π ↔
      π ∣ (p : A) ∧ (∀ a : A, π ∣ a ^ p ^ r - a) ∧
        π ∈ A⁰ ∧ ∀ d : ℕ, d ≠ 0 → IsUnit (1 - π ^ d) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Left multiplication by a Lubin–Tate uniformizer is cancellative. -/
theorem mul_left_cancel_of_isLubinTateUniformizer {A : Type*} [CommRing A] (p r : ℕ) {π x y : A}
    [IsLubinTateUniformizer p r π] (h : π * x = π * y) : x = y := by
  have hπ := IsLubinTateUniformizer.mem_nonZeroDivisors (p := p) (r := r) (π := π)
  exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hπ).1 (x - y) (by linear_combination h))

/-- Over a local ring, any non-zero-divisor `π` in the maximal ideal dividing `p` and satisfying
`∀ a, π ∣ a ^ p ^ r - a` is a Lubin–Tate uniformizer: for `d ≠ 0`, `π ^ d` lies in the maximal
ideal, so `1 - π ^ d` is automatically a unit. -/
theorem IsLubinTateUniformizer.ofIsLocalRing {A : Type*} [CommRing A] [IsLocalRing A]
    {p r : ℕ} {π : A} (hdvd_p : π ∣ (p : A)) (hdvd_pow : ∀ a : A, π ∣ a ^ p ^ r - a)
    (hreg : π ∈ A⁰) (hmax : π ∈ IsLocalRing.maximalIdeal A) :
    IsLubinTateUniformizer p r π where
  dvd_prime_cast := hdvd_p
  dvd_pow_sub_self := hdvd_pow
  mem_nonZeroDivisors := hreg
  isUnit_one_sub_pow d hd := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have hpow := Ideal.pow_mem_of_mem _ hmax d (Nat.pos_of_ne_zero hd)
    have hone : (1 : A) ∈ IsLocalRing.maximalIdeal A := by simpa using Ideal.add_mem _ hmem hpow
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr hone)

/-- If `π` is a Lubin–Tate uniformizer for `(p, r)`, then `π` is also a Lubin–Tate uniformizer for
`(p, r * k)` for every `k : ℕ`. -/
theorem IsLubinTateUniformizer.mul_right {A : Type*} [CommRing A] {p r : ℕ} {π : A}
    (h : IsLubinTateUniformizer p r π) (k : ℕ) : IsLubinTateUniformizer p (r * k) π where
  dvd_prime_cast := h.dvd_prime_cast
  dvd_pow_sub_self a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, pow_mul]
      simpa using dvd_add (h.dvd_pow_sub_self (a ^ p ^ (r * k))) ih
  mem_nonZeroDivisors := h.mem_nonZeroDivisors
  isUnit_one_sub_pow := h.isUnit_one_sub_pow

/-- Mixed-characteristic witness: for a prime `p`, `(p : ℤ_[p])` is a Lubin–Tate uniformizer of
parameters `(p, 1)` in the ring of `p`-adic integers `ℤ_[p]`. -/
instance PadicInt.instIsLubinTateUniformizer (p : ℕ) [Fact p.Prime] :
    IsLubinTateUniformizer p 1 (p : ℤ_[p]) :=
  IsLubinTateUniformizer.ofIsLocalRing dvd_rfl
    (fun a ↦ by
      rw [pow_one, ← Ideal.mem_span_singleton, ← _root_.PadicInt.maximalIdeal_eq_span_p,
        ← _root_.PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self])
    (mem_nonZeroDivisors_iff_ne_zero.mpr (NeZero.ne (p : ℤ_[p])))
    (by rw [_root_.PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _)

/-- Equal-characteristic witness: for a prime `p`, `X` is a Lubin–Tate uniformizer of parameters
`(p, 1)` in the formal power series ring `(ZMod p)⟦X⟧`. -/
instance PowerSeries.instIsLubinTateUniformizerX (p : ℕ) [Fact p.Prime] :
    IsLubinTateUniformizer p 1 (_root_.PowerSeries.X : _root_.PowerSeries (ZMod p)) where
  dvd_prime_cast := by
    rw [← map_natCast _root_.PowerSeries.C, CharP.cast_eq_zero, map_zero]; exact dvd_zero _
  dvd_pow_sub_self f := by
    rw [pow_one, _root_.PowerSeries.X_dvd_iff, map_sub, map_pow, ZMod.pow_card, sub_self]
  mem_nonZeroDivisors := mem_nonZeroDivisors_iff_ne_zero.mpr _root_.PowerSeries.X_ne_zero
  isUnit_one_sub_pow d hd := by
    rw [_root_.PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, map_pow,
      _root_.PowerSeries.constantCoeff_X, zero_pow hd, sub_zero]; exact isUnit_one

/-- Negative witness: `(2 : ℤ)` is not a Lubin–Tate uniformizer for `(2, 1)` over `ℤ`. -/
theorem not_isLubinTateUniformizer_two_int : ¬ IsLubinTateUniformizer 2 1 (2 : ℤ) := fun h ↦ by
  have hu := Int.isUnit_iff.mp (h.isUnit_one_sub_pow 2 (by decide))
  omega

/-- Sharpness witness over `ℤ`: `(2 : ℤ)` satisfies divisibility of `2`, the `(2, 1)`-Frobenius
congruence `2 ∣ a ^ 2 ^ 1 - a`, and regularity `2 ∈ ℤ⁰`, yet fails `IsUnit (1 - 2 ^ 2)` and hence
`IsLubinTateUniformizer 2 1 (2 : ℤ)`. -/
theorem two_int_lubinTateUniformizer_sharpness :
    (2 : ℤ) ∣ ((2 : ℕ) : ℤ) ∧ (∀ a : ℤ, (2 : ℤ) ∣ a ^ 2 ^ 1 - a) ∧ (2 : ℤ) ∈ ℤ⁰ ∧
      ¬ IsUnit (1 - (2 : ℤ) ^ 2) ∧ ¬ IsLubinTateUniformizer 2 1 (2 : ℤ) :=
  ⟨dvd_rfl, fun a ↦ by
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
      · exact ⟨2 * k ^ 2 - k, by ring⟩
      · exact ⟨2 * k ^ 2 + k, by ring⟩,
    mem_nonZeroDivisors_iff_ne_zero.mpr (by decide),
    fun hu ↦ by have := Int.isUnit_iff.mp hu; omega,
    not_isLubinTateUniformizer_two_int⟩

end Uniformizer

/-! ### Frobenius series -/

/-- A Frobenius series of parameters `(p, r)` and uniformizer `π` over a commutative ring `A` is a
formal power series `f(X) ∈ A⟦X⟧` with zero constant term, linear coefficient `π`, and
`f(X) ≡ X ^ (p ^ r) (mod π)` coefficientwise. -/
@[ext]
structure FrobeniusSeries {A : Type*} [CommRing A] (p r : ℕ) (π : A) where
  /-- The underlying univariate formal power series in `A⟦X⟧`. -/
  toPowerSeries : PowerSeries A
  /-- A Frobenius series has zero constant term. -/
  zero_constantCoeff : toPowerSeries.constantCoeff = 0
  /-- The linear coefficient of a Frobenius series equals `π`. -/
  coeff_one : PowerSeries.coeff 1 toPowerSeries = π
  /-- Every coefficient of `f(X) - X ^ (p ^ r)` is divisible by `π`. -/
  dvd_coeff_sub_X_pow : ∀ n : ℕ, π ∣ PowerSeries.coeff n (toPowerSeries - PowerSeries.X ^ p ^ r)

attribute [simp] FrobeniusSeries.zero_constantCoeff FrobeniusSeries.coeff_one

namespace FrobeniusSeries

section Basic

variable {A : Type*} [CommRing A] {p r : ℕ} {π : A}

/-- The underlying power series of a Frobenius series can be substituted into power series. -/
theorem hasSubst (f : FrobeniusSeries p r π) : PowerSeries.HasSubst f.toPowerSeries :=
  .of_constantCoeff_zero' f.zero_constantCoeff

/-- Modulo the principal ideal `(π)`, a Frobenius series reduces to the pure power `X ^ (p ^ r)`. -/
theorem map_quotient_mk (f : FrobeniusSeries p r π) :
    f.toPowerSeries.map (Ideal.Quotient.mk (Ideal.span {π})) = PowerSeries.X ^ p ^ r := by
  rw [← PowerSeries.map_X (Ideal.Quotient.mk (Ideal.span {π})), ← map_pow]
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    ← map_sub]
  exact f.dvd_coeff_sub_X_pow n

/-- If the uniformizer `π` is not a unit in `A`, any Frobenius series of parameters `(p, r)` and
uniformizer `π` forces `r ≠ 0`. -/
theorem ne_zero_of_not_isUnit (f : FrobeniusSeries p r π) (hπ : ¬ IsUnit π) : r ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc⟩ := f.dvd_coeff_sub_X_pow 1
  simp only [pow_zero, pow_one, map_sub, f.coeff_one, PowerSeries.coeff_one_X] at hc
  exact hπ (IsUnit.of_mul_eq_one (1 - c) (by linear_combination hc))

end Basic

section Examples

/-- The minimal polynomial Frobenius series `π X + X ^ (p ^ r)` for `p` prime and `r ≠ 0`. -/
noncomputable def polynomial {A : Type*} [CommRing A] (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0)
    (π : A) : FrobeniusSeries p r π where
  toPowerSeries := π • PowerSeries.X + PowerSeries.X ^ p ^ r
  zero_constantCoeff := by
    rw [map_add, PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_X, smul_zero, zero_add,
      map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero r (Fact.out : p.Prime).ne_zero)]
  coeff_one := by
    have hgt : 1 < p ^ r := Nat.one_lt_pow hr (Fact.out : p.Prime).one_lt
    simp [PowerSeries.coeff_X_pow, hgt.ne]
  dvd_coeff_sub_X_pow n := by
    simp only [add_sub_cancel_right, PowerSeries.coeff_smul, smul_eq_mul]; exact dvd_mul_right π _

/-- The underlying power series of `FrobeniusSeries.polynomial` is `π • X + X ^ (p ^ r)`. -/
@[simp, grind =] theorem polynomial_toPowerSeries {A : Type*} [CommRing A] (p r : ℕ) [Fact p.Prime]
    (hr : r ≠ 0) (π : A) :
    (polynomial p r hr π).toPowerSeries = π • PowerSeries.X + PowerSeries.X ^ p ^ r := by rfl

/-- For a prime `p`, the cyclotomic Frobenius series `(1 + X) ^ p - 1` of parameters `(p, 1)` and
uniformizer `(p : A)`. -/
noncomputable def cyclotomic (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] :
    FrobeniusSeries p 1 (p : A) where
  toPowerSeries := (1 + PowerSeries.X) ^ p - 1
  zero_constantCoeff := by simp
  coeff_one := by
    rw [← FormalGroup.nsmulSeries_𝔾ₘ]; exact (FormalGroup.𝔾ₘ (R := A)).coeff_one_nsmulSeries p
  dvd_coeff_sub_X_pow n := by
    by_cases hp_unit : IsUnit (p : A)
    · exact hp_unit.dvd
    set I : Ideal A := Ideal.span {(p : A)}
    have : CharP (A ⧸ I) p := CharP.quotient A p hp_unit
    rw [pow_one, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      ← PowerSeries.coeff_map]
    have hpoly : ((1 + Polynomial.X : Polynomial (A ⧸ I)) ^ p - 1 - Polynomial.X ^ p) = 0 := by
      rw [add_pow_char, one_pow, add_sub_cancel_left, sub_self]
    have hps : PowerSeries.map (Ideal.Quotient.mk I)
        ((1 + PowerSeries.X : PowerSeries A) ^ p - 1 - PowerSeries.X ^ p) = 0 := by
      simpa only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one,
        Polynomial.coe_zero, Polynomial.coe_X, map_sub, map_pow, map_add, map_one,
        PowerSeries.map_X] using congrArg (↑· : Polynomial (A ⧸ I) → PowerSeries (A ⧸ I)) hpoly
    rw [hps, map_zero]

/-- The underlying power series of `FrobeniusSeries.cyclotomic` is `(1 + X) ^ p - 1`. -/
@[simp, grind =] theorem cyclotomic_toPowerSeries (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime] :
    (cyclotomic A p).toPowerSeries = (1 + PowerSeries.X) ^ p - 1 := by rfl

end Examples

/-! ### Lubin–Tate multivariate intertwining theorem -/

section IntertwineDefect

open MvPowerSeries Finsupp

variable {A : Type*} [CommRing A] {p r : ℕ} {π : A}

private noncomputable def intertwineDefect (f g : FrobeniusSeries p r π) {m : ℕ}
    (Ψ : MvPowerSeries (Fin m) A) : MvPowerSeries (Fin m) A :=
  PowerSeries.subst Ψ f.toPowerSeries -
    MvPowerSeries.subst (fun i ↦ g.toPowerSeries.toMvPowerSeries i) Ψ

private theorem intertwineDefect_zero (f g : FrobeniusSeries p r π) {m : ℕ} :
    intertwineDefect f g (0 : MvPowerSeries (Fin m) A) = 0 := by
  have hG := MvPowerSeries.HasSubst.toMvPowerSeries (σ := Fin m) g.zero_constantCoeff
  rw [intertwineDefect, PowerSeries.subst_zero_of_constantCoeff_zero f.zero_constantCoeff,
    ← MvPowerSeries.coe_substAlgHom hG, map_zero, sub_self]

private theorem constantCoeff_toMvPowerSeries_zero (g : FrobeniusSeries p r π) {σ : Type*}
    (i : σ) : (g.toPowerSeries.toMvPowerSeries i).constantCoeff = 0 := by
  rw [PowerSeries.toMvPowerSeries_eq_subst,
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ g.zero_constantCoeff]

private theorem constantCoeff_intertwineDefect (f g : FrobeniusSeries p r π) {m : ℕ}
    {Ψ : MvPowerSeries (Fin m) A} (hΨ : Ψ.constantCoeff = 0) :
    (intertwineDefect f g Ψ).constantCoeff = 0 := by
  rw [intertwineDefect, map_sub, PowerSeries.constantCoeff_subst_eq_zero hΨ _ f.zero_constantCoeff,
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (.toMvPowerSeries g.zero_constantCoeff) g.constantCoeff_toMvPowerSeries_zero,
    Algebra.algebraMap_self_apply, hΨ, sub_self]

private theorem coeff_subst_toMvPowerSeries_of_le_order (g : FrobeniusSeries p r π) {m n : ℕ}
    {Δ : MvPowerSeries (Fin m) A} (hord : (n : ℕ∞) ≤ Δ.order) {e : Fin m →₀ ℕ}
    (he : e.degree ≤ n) :
    coeff e (MvPowerSeries.subst (fun i ↦ g.toPowerSeries.toMvPowerSeries i) Δ) =
      π ^ n * coeff e Δ := by
  set G : Fin m → MvPowerSeries (Fin m) A := fun i ↦ g.toPowerSeries.toMvPowerSeries i
  have hG₀ : ∀ i : Fin m, (G i).constantCoeff = 0 := g.constantCoeff_toMvPowerSeries_zero
  have hG := MvPowerSeries.hasSubst_of_constantCoeff_zero hG₀
  rcases he.lt_or_eq with hlt | heq
  · rw [coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le hord), mul_zero, coeff_subst hG]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rcases lt_or_ge d.degree n with hdn | hnd
    · rw [coeff_of_lt_order ((Nat.cast_lt.mpr hdn).trans_le hord), zero_smul]
    · rw [coeff_of_lt_order ((Nat.cast_lt.mpr (hlt.trans_le hnd)).trans_le
        (MvPowerSeries.degree_le_order_prod_pow hG₀ d)), smul_zero]
  · have hlin : (fun i : Fin m ↦ homogeneousComponent 1 (G i)) = ((fun _ : Fin m ↦ π) • X) := by
      funext i
      have hg1 : (1 : ℕ∞) ≤ g.toPowerSeries.order :=
        PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr g.zero_constantCoeff
      simp only [G, PowerSeries.toMvPowerSeries_eq_subst]
      rw [PowerSeries.homogeneousComponent_subst_of_le_order (constantCoeff_X i) hg1,
        Algebra.algebraMap_self_apply, g.coeff_one, homogeneousComponent_one_X, pow_one]
      simp [smul_eq_C_mul]
    have hcomp :=
      congrArg (coeff e) (MvPowerSeries.homogeneousComponent_subst_of_le_order hord hG hG₀)
    rw [coeff_homogeneousComponent, ite_eq_left heq, hlin, ← rescale_eq_subst,
      coeff_rescale, coeff_homogeneousComponent, ite_eq_left heq] at hcomp
    rw [hcomp, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, heq]

private theorem coeff_intertwineDefect_sub_of_degree_le (f g : FrobeniusSeries p r π) {m n : ℕ}
    {Ψ₁ Ψ₂ : MvPowerSeries (Fin m) A} (h₁ : Ψ₁.constantCoeff = 0) (h₂ : Ψ₂.constantCoeff = 0)
    (hord : (n : ℕ∞) ≤ (Ψ₁ - Ψ₂).order) {e : Fin m →₀ ℕ} (he : e.degree ≤ n) :
    coeff e (intertwineDefect f g Ψ₁ - intertwineDefect f g Ψ₂) =
      (π - π ^ n) * coeff e (Ψ₁ - Ψ₂) := by
  have hG := MvPowerSeries.HasSubst.toMvPowerSeries (σ := Fin m) g.zero_constantCoeff
  have hf_sub : coeff e (PowerSeries.subst Ψ₁ f.toPowerSeries -
      PowerSeries.subst Ψ₂ f.toPowerSeries) = π * coeff e (Ψ₁ - Ψ₂) := by
    rw [PowerSeries.subst_def, PowerSeries.subst_def,
      MvPowerSeries.coeff_subst_sub_subst_of_degree_le f.toPowerSeries
        (fun _ ↦ h₁) (fun _ ↦ h₂) (fun _ ↦ hord) he,
      Fintype.sum_unique, ← PowerSeries.coeff_def rfl]
    simp [f.coeff_one]
  have hsplit : intertwineDefect f g Ψ₁ - intertwineDefect f g Ψ₂ =
      (PowerSeries.subst Ψ₁ f.toPowerSeries - PowerSeries.subst Ψ₂ f.toPowerSeries) -
        MvPowerSeries.subst (fun i ↦ g.toPowerSeries.toMvPowerSeries i) (Ψ₁ - Ψ₂) := by
    rw [intertwineDefect, intertwineDefect, ← MvPowerSeries.coe_substAlgHom hG, map_sub]
    ring
  rw [hsplit, map_sub, hf_sub, coeff_subst_toMvPowerSeries_of_le_order g hord he, sub_mul]

private theorem two_le_order_intertwineDefect (f g : FrobeniusSeries p r π) {m : ℕ}
    {Ψ : MvPowerSeries (Fin m) A} (hΨ : Ψ.constantCoeff = 0) :
    (2 : ℕ∞) ≤ (intertwineDefect f g Ψ).order := by
  refine nat_le_order (n := 2) fun e he ↦ ?_
  rcases (by omega : e.degree = 0 ∨ e.degree = 1) with h0 | h1
  · rw [(Finsupp.degree_eq_zero_iff e).mp h0, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_intertwineDefect f g hΨ]
  · have hΨ1 : (1 : ℕ∞) ≤ (Ψ - 0).order := by
      simpa using one_le_order_iff_constCoeff_eq_zero.mpr hΨ
    simpa [intertwineDefect_zero] using
      coeff_intertwineDefect_sub_of_degree_le f g hΨ (map_zero _) hΨ1 h1.le

end IntertwineDefect

section Intertwiner

open MvPowerSeries Finsupp

variable {A : Type*} [CommRing A] {p r : ℕ} [Fact p.Prime] {π : A} [IsLubinTateUniformizer p r π]

private theorem dvd_coeff_intertwineDefect
    (f g : FrobeniusSeries p r π) {m : ℕ} {Ψ : MvPowerSeries (Fin m) A}
    (hΨ : Ψ.constantCoeff = 0) (e : Fin m →₀ ℕ) :
    π ∣ coeff e (intertwineDefect f g Ψ) := by
  set I : Ideal A := Ideal.span {π}
  set mk : A →+* A ⧸ I := Ideal.Quotient.mk I
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map]
  by_cases hsub : Subsingleton (A ⧸ I)
  · exact Subsingleton.elim _ _
  suffices hmap : MvPowerSeries.map mk (intertwineDefect f g Ψ) = 0 by rw [hmap, map_zero]
  have hnt : Nontrivial (A ⧸ I) := not_subsingleton_iff_nontrivial.mp hsub
  have hp : p.Prime := Fact.out
  have hp0 : ((p : ℕ) : A ⧸ I) = 0 := by
    rw [← map_natCast mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact IsLubinTateUniformizer.dvd_prime_cast (p := p) (r := r) (π := π)
  have hchar : CharP (A ⧸ I) p := by
    rcases hp.eq_one_or_self_of_dvd _ (ringChar.dvd hp0) with h1 | hpeq
    · have : CharP (A ⧸ I) 1 := h1 ▸ ringChar.charP (A ⧸ I)
      exact absurd (by exact_mod_cast CharP.cast_eq_zero (A ⧸ I) 1 : (1 : A ⧸ I) = 0) one_ne_zero
    · exact hpeq ▸ ringChar.charP (A ⧸ I)
  have hfrob : iterateFrobenius (A ⧸ I) p r = RingHom.id (A ⧸ I) := by
    ext a
    simp only [RingHom.comp_apply, iterateFrobenius_def, RingHom.id_apply, ← map_pow,
      Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr
      (IsLubinTateUniformizer.dvd_pow_sub_self (p := p) (r := r) (π := π) a)
  have hG := MvPowerSeries.HasSubst.toMvPowerSeries (σ := Fin m) g.zero_constantCoeff
  have hΨ' : (Ψ.map mk).constantCoeff = 0 := by rw [constantCoeff_map, hΨ, map_zero]
  have hΨsub : PowerSeries.HasSubst (Ψ.map mk) := .of_constantCoeff_zero hΨ'
  have hpr : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
  rw [intertwineDefect, map_sub, PowerSeries.map_subst (.of_constantCoeff_zero hΨ),
    MvPowerSeries.map_subst hG, f.map_quotient_mk, PowerSeries.subst_pow hΨsub,
    PowerSeries.subst_X hΨsub]
  have hcoords : (fun i : Fin m ↦ MvPowerSeries.map mk (g.toPowerSeries.toMvPowerSeries i)) =
      fun i ↦ (X i : MvPowerSeries (Fin m) (A ⧸ I)) ^ p ^ r := funext fun i ↦ by
    rw [PowerSeries.map_toMvPowerSeries, g.map_quotient_mk, PowerSeries.toMvPowerSeries_eq_subst,
      PowerSeries.subst_pow (.X i), PowerSeries.subst_X (.X i)]
  rw [hcoords, ← MvPowerSeries.substAlgHom_apply (HasSubst.X_pow hpr) (Ψ.map mk),
    ← show MvPowerSeries.expand (p ^ r) hpr = MvPowerSeries.substAlgHom (HasSubst.X_pow hpr) from
      rfl,
    ← MvPowerSeries.map_iterateFrobenius_expand p hp.ne_zero (Ψ.map mk) r, hfrob,
    MvPowerSeries.map_id, RingHom.id_apply, sub_self]

private theorem exists_intertwiner_step (f g : FrobeniusSeries p r π) {m : ℕ} (k : ℕ)
    {Ψ : MvPowerSeries (Fin m) A} (hΨ0 : Ψ.constantCoeff = 0)
    (hord : ((k + 2 : ℕ) : ℕ∞) ≤ (intertwineDefect f g Ψ).order) :
    ∃ Ψ' : MvPowerSeries (Fin m) A,
      Ψ'.constantCoeff = 0 ∧
      (∀ e : Fin m →₀ ℕ, e.degree ≠ k + 2 → coeff e Ψ' = coeff e Ψ) ∧
      ((k + 3 : ℕ) : ℕ∞) ≤ (intertwineDefect f g Ψ').order := by
  choose q hq using fun e ↦ dvd_coeff_intertwineDefect f g hΨ0 e
  set u : Aˣ :=
    (IsLubinTateUniformizer.isUnit_one_sub_pow (p := p) (r := r) (π := π) (k + 1)
      (Nat.succ_ne_zero k)).unit
  have hu_val : (u : A) = 1 - π ^ (k + 1) := IsUnit.unit_spec _
  let corrFun : (Fin m →₀ ℕ) → A :=
    fun e ↦ if e.degree = k + 2 then -(((u⁻¹ : Aˣ) : A) * q e) else 0
  let corr : MvPowerSeries (Fin m) A := corrFun
  have hcorr_coeff : ∀ e : Fin m →₀ ℕ, coeff e corr = corrFun e := coeff_apply corrFun
  have hcorr_ne : ∀ e : Fin m →₀ ℕ, e.degree ≠ k + 2 → coeff e corr = 0 := fun e he ↦ by
    rw [hcorr_coeff]; simp only [corrFun, ite_eq_right he]
  have hΨ'0 : (Ψ + corr).constantCoeff = 0 := by
    rw [map_add, hΨ0, zero_add, ← coeff_zero_eq_constantCoeff_apply, hcorr_ne 0 (by simp)]
  have hord_corr : ((k + 2 : ℕ) : ℕ∞) ≤ ((Ψ + corr) - Ψ).order := by
    rw [add_sub_cancel_left]
    exact nat_le_order (n := k + 2) fun e he ↦ hcorr_ne e (by omega)
  refine ⟨Ψ + corr, hΨ'0, fun e he ↦ by rw [map_add, hcorr_ne e he, add_zero],
    nat_le_order (n := k + 3) fun e he ↦ ?_⟩
  have hc := coeff_intertwineDefect_sub_of_degree_le f g hΨ'0 hΨ0 hord_corr
    (by omega : e.degree ≤ k + 2)
  rcases (by omega : e.degree < k + 2 ∨ e.degree = k + 2) with hlt | heq
  · have hprev := coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le hord)
    rw [map_sub, hprev, sub_zero, add_sub_cancel_left, hcorr_ne e hlt.ne, mul_zero] at hc
    exact hc
  · rw [map_sub, add_sub_cancel_left, hcorr_coeff] at hc
    simp only [corrFun, ite_eq_left heq] at hc
    have hkill : (π - π ^ (k + 2)) * -(((u⁻¹ : Aˣ) : A) * q e) = -(π * q e) := by
      calc (π - π ^ (k + 2)) * -(((u⁻¹ : Aˣ) : A) * q e)
          = -(π * ((u : A) * ((u⁻¹ : Aˣ) : A)) * q e) := by rw [hu_val, pow_succ']; ring
        _ = -(π * q e) := by simp
    rw [hkill, ← hq e] at hc
    linear_combination hc

/-- **Lubin–Tate Fundamental Multivariate Intertwining Theorem.** For a prime `p` and a Lubin–Tate
uniformizer `π` of parameters `(p, r)` in `A`, given Frobenius series `f` and `g` for `(p, r, π)`
and linear coefficients `c : Fin m → A`, there exists a unique `m`-variable formal power series
`Φ ∈ A⟦X₀, …, Xₘ₋₁⟧` with zero constant term, linear coefficients `c`, and
`f(Φ(X)) = Φ(g(X₀), …, g(Xₘ₋₁))`. -/
theorem existsUnique_intertwiner (f g : FrobeniusSeries p r π) {m : ℕ} (c : Fin m → A) :
    ∃! Φ : MvPowerSeries (Fin m) A,
      Φ.constantCoeff = 0 ∧
      (∀ i : Fin m, MvPowerSeries.coeff (Finsupp.single i 1) Φ = c i) ∧
      PowerSeries.subst Φ f.toPowerSeries =
        MvPowerSeries.subst (fun i ↦ g.toPowerSeries.toMvPowerSeries i) Φ := by
  let approx : (k : ℕ) →
      {Ψ : MvPowerSeries (Fin m) A // Ψ.constantCoeff = 0 ∧
        ((k + 2 : ℕ) : ℕ∞) ≤ (intertwineDefect f g Ψ).order} :=
    Nat.rec ⟨∑ i : Fin m, c i • X i, by simp, two_le_order_intertwineDefect f g (by simp)⟩
      fun k prev ↦
        let step := exists_intertwiner_step f g k prev.2.1 prev.2.2
        ⟨step.choose, step.choose_spec.1, step.choose_spec.2.2⟩
  have happrox_succ : ∀ (k : ℕ) {e : Fin m →₀ ℕ}, e.degree ≠ k + 2 →
      coeff e (approx (k + 1)).1 = coeff e (approx k).1 := fun k _ he ↦
    (exists_intertwiner_step f g k (approx k).2.1 (approx k).2.2).choose_spec.2.1 _ he
  let Φfun : (Fin m →₀ ℕ) → A := fun e ↦ coeff e (approx e.degree).1
  let Φ : MvPowerSeries (Fin m) A := Φfun
  have hΦcoeff : ∀ e : Fin m →₀ ℕ, coeff e Φ = coeff e (approx e.degree).1 := coeff_apply Φfun
  have hstab : ∀ (e : Fin m →₀ ℕ) (k : ℕ), e.degree ≤ k + 1 →
      coeff e (approx k).1 = coeff e Φ := by
    intro e k hek
    have hge : ∀ d : ℕ, coeff e (approx (e.degree + d)).1 = coeff e Φ := fun d ↦ by
      induction d with
      | zero => exact (hΦcoeff e).symm
      | succ d ih => rw [← Nat.add_assoc, happrox_succ _ (by omega), ih]
    rcases le_or_gt e.degree k with hle | hgt
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      exact hge d
    · have hk : e.degree = k + 1 := by omega
      rw [← happrox_succ k (by omega), ← hk]
      exact (hΦcoeff e).symm
  have hΦ0 : Φ.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← hstab 0 0 (by simp),
      coeff_zero_eq_constantCoeff_apply, (approx 0).2.1]
  have hΦ1 : ∀ i : Fin m, coeff (single i 1) Φ = c i := fun i ↦ by
    rw [← hstab (single i 1) 0 (by simp)]
    simp [approx, coeff_X, single_eq_single_iff]
  have hordΦ : ∀ k : ℕ, ((k + 2 : ℕ) : ℕ∞) ≤ (Φ - (approx k).1).order := fun k ↦
    nat_le_order (n := k + 2) fun e he ↦ by rw [map_sub, hstab e k (by omega), sub_self]
  have hdefΦ : intertwineDefect f g Φ = 0 := by
    ext e
    have h1 := coeff_intertwineDefect_sub_of_degree_le f g hΦ0 (approx e.degree).2.1
      (hordΦ e.degree) (by omega : e.degree ≤ e.degree + 2)
    have h2 := coeff_of_lt_order ((Nat.cast_lt.mpr (by omega : e.degree < e.degree + 2)).trans_le
      (approx e.degree).2.2)
    have h3 := coeff_of_lt_order ((Nat.cast_lt.mpr (by omega : e.degree < e.degree + 2)).trans_le
      (hordΦ e.degree))
    simpa [h2, h3] using h1
  refine ⟨Φ, ⟨hΦ0, hΦ1, sub_eq_zero.mp hdefΦ⟩, ?_⟩
  rintro Ψ ⟨hΨ0, hΨ1, hΨeq⟩
  have hdefΨ : intertwineDefect f g Ψ = 0 := sub_eq_zero.mpr hΨeq
  have hord_diff : ∀ k : ℕ, ((k + 2 : ℕ) : ℕ∞) ≤ (Ψ - Φ).order := fun k ↦ by
    induction k with
    | zero =>
      refine nat_le_order (n := 2) fun e he ↦ ?_
      rcases (by omega : e.degree = 0 ∨ e.degree = 1) with hd0 | hd1
      · rw [(Finsupp.degree_eq_zero_iff e).mp hd0, map_sub, coeff_zero_eq_constantCoeff_apply,
          coeff_zero_eq_constantCoeff_apply, hΨ0, hΦ0, sub_self]
      · obtain ⟨i, rfl⟩ := (Set.ext_iff.mp Finsupp.range_single_one e).mpr hd1
        rw [map_sub, hΨ1 i, hΦ1 i, sub_self]
    | succ k ih =>
      refine nat_le_order (n := k + 3) fun e he ↦ ?_
      rcases (by omega : e.degree < k + 2 ∨ e.degree = k + 2) with hlt | heq
      · exact coeff_of_lt_order ((Nat.cast_lt.mpr hlt).trans_le ih)
      · have hc := coeff_intertwineDefect_sub_of_degree_le f g hΨ0 hΦ0 ih heq.le
        rw [hdefΨ, hdefΦ, sub_self, map_zero] at hc
        have hπ0 : π * ((1 - π ^ (k + 1)) * coeff e (Ψ - Φ)) = π * 0 := by
          rw [mul_zero]
          linear_combination -hc + (by ring : (π - π ^ (k + 2) - π * (1 - π ^ (k + 1))) *
            coeff e (Ψ - Φ) = 0)
        exact (IsLubinTateUniformizer.isUnit_one_sub_pow (p := p) (r := r) (π := π) (k + 1)
          (Nat.succ_ne_zero k)).mul_right_eq_zero.mp
          (mul_left_cancel_of_isLubinTateUniformizer p r hπ0)
  ext e; rw [← sub_eq_zero, ← map_sub]
  exact coeff_of_lt_order ((Nat.cast_lt.mpr (by omega : e.degree < e.degree + 2)).trans_le
    (hord_diff e.degree))

/-- For a prime `p` and Lubin–Tate uniformizer `π`, the unique `m`-variable power series
intertwining Frobenius series `f` and `g` with linear coefficients `c : Fin m → A`. -/
noncomputable def intertwiner (f g : FrobeniusSeries p r π) {m : ℕ} (c : Fin m → A) :
    MvPowerSeries (Fin m) A := (existsUnique_intertwiner f g c).choose

/-- The constant term of `f.intertwiner g c` vanishes. -/
@[simp, grind =] theorem constantCoeff_intertwiner (f g : FrobeniusSeries p r π) {m : ℕ}
    (c : Fin m → A) : (f.intertwiner g c).constantCoeff = 0 :=
  (existsUnique_intertwiner f g c).choose_spec.1.1

/-- The Lubin–Tate intertwiner `f.intertwiner g c` admits univariate substitution. -/
theorem hasSubst_intertwiner (f g : FrobeniusSeries p r π) {m : ℕ} (c : Fin m → A) :
    PowerSeries.HasSubst (f.intertwiner g c) :=
  .of_constantCoeff_zero (f.constantCoeff_intertwiner g c)

/-- The degree-`1` coefficient of `f.intertwiner g c` in variable `i` equals `c i`. -/
@[simp, grind =] theorem coeff_single_one_intertwiner (f g : FrobeniusSeries p r π) {m : ℕ}
    (c : Fin m → A) (i : Fin m) :
    MvPowerSeries.coeff (Finsupp.single i 1) (f.intertwiner g c) = c i :=
  (existsUnique_intertwiner f g c).choose_spec.1.2.1 i

/-- The Lubin–Tate intertwiner satisfies `f(Φ(X)) = Φ(g(X₀), …, g(Xₘ₋₁))`. -/
theorem subst_intertwiner (f g : FrobeniusSeries p r π) {m : ℕ} (c : Fin m → A) :
    PowerSeries.subst (f.intertwiner g c) f.toPowerSeries =
      MvPowerSeries.subst (fun i ↦ g.toPowerSeries.toMvPowerSeries i) (f.intertwiner g c) :=
  (existsUnique_intertwiner f g c).choose_spec.1.2.2

/-- Uniqueness of the Lubin–Tate intertwiner: any `m`-variable power series without constant term,
with linear coefficients `c`, and intertwining `f` with `g` equals `f.intertwiner g c`. -/
theorem eq_intertwiner_of_subst_eq (f g : FrobeniusSeries p r π) {m : ℕ} (c : Fin m → A)
    {Φ : MvPowerSeries (Fin m) A} (h0 : Φ.constantCoeff = 0)
    (h1 : ∀ i : Fin m, MvPowerSeries.coeff (Finsupp.single i 1) Φ = c i)
    (hsubst : PowerSeries.subst Φ f.toPowerSeries =
      MvPowerSeries.subst (fun i ↦ g.toPowerSeries.toMvPowerSeries i) Φ) :
    Φ = f.intertwiner g c :=
  (existsUnique_intertwiner f g c).choose_spec.2 Φ ⟨h0, h1, hsubst⟩

/-- Substituting a family of `(g, h)`-intertwiners into an `(f, g)`-intertwiner yields the unique
`(f, h)`-intertwiner whose linear coefficient vector is the matrix-vector product of the linear
coefficients. -/
theorem subst_intertwiner_eq_intertwiner (f g h : FrobeniusSeries p r π) {k m : ℕ}
    (c : Fin k → A) (d : Fin k → Fin m → A) :
    MvPowerSeries.subst (fun j ↦ g.intertwiner h (d j)) (f.intertwiner g c) =
      f.intertwiner h (fun i ↦ ∑ j, c j * d j i) := by
  set Ψ : Fin k → MvPowerSeries (Fin m) A := fun j ↦ g.intertwiner h (d j)
  have hΨ₀ : ∀ j : Fin k, (Ψ j).constantCoeff = 0 := fun j ↦ g.constantCoeff_intertwiner h (d j)
  have hΨ : MvPowerSeries.HasSubst Ψ := MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ₀
  refine eq_intertwiner_of_subst_eq f h _ ?_ ?_ ?_
  · rw [MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero hΨ hΨ₀,
      Algebra.algebraMap_self_apply, f.constantCoeff_intertwiner g c]
  · intro i
    have hordΨ : ∀ j : Fin k, (1 : ℕ∞) ≤ (Ψ j - (0 : Fin k → MvPowerSeries (Fin m) A) j).order :=
      fun j ↦ by simpa using one_le_order_iff_constCoeff_eq_zero.mpr (hΨ₀ j)
    have hlin := MvPowerSeries.coeff_subst_sub_subst_of_degree_le (n := 1)
      (b := (0 : Fin k → MvPowerSeries (Fin m) A)) (f.intertwiner g c) hΨ₀
      (fun _ ↦ map_zero _) hordΨ (e := single i 1) (by simp)
    rw [MvPowerSeries.subst_zero_of_constantCoeff_zero (f.constantCoeff_intertwiner g c),
      sub_zero] at hlin
    rw [hlin]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.zero_apply, sub_zero, f.coeff_single_one_intertwiner g c j,
      g.coeff_single_one_intertwiner h (d j) i]
  · rw [← MvPowerSeries.subst_powerSeriesSubst hΨ (f.hasSubst_intertwiner g c),
      f.subst_intertwiner g c,
      MvPowerSeries.subst_comp_subst_apply (.toMvPowerSeries g.zero_constantCoeff) hΨ]
    have hmid : (fun j : Fin k ↦ MvPowerSeries.subst Ψ (g.toPowerSeries.toMvPowerSeries j)) =
        fun j ↦ MvPowerSeries.subst (fun i ↦ h.toPowerSeries.toMvPowerSeries i) (Ψ j) :=
      funext fun j ↦ by rw [PowerSeries.subst_toMvPowerSeries hΨ, g.subst_intertwiner h (d j)]
    rw [hmid, ← MvPowerSeries.subst_comp_subst_apply hΨ (.toMvPowerSeries h.zero_constantCoeff)]

private theorem X_eq_intertwiner (f : FrobeniusSeries p r π) {m : ℕ} (s : Fin m) :
    (X s : MvPowerSeries (Fin m) A) = f.intertwiner f (fun i ↦ if i = s then 1 else 0) := by
  refine eq_intertwiner_of_subst_eq f f _ (constantCoeff_X s) (fun i ↦ ?_) ?_
  · simp [coeff_X, single_eq_single_iff, eq_comm]
  · rw [← PowerSeries.toMvPowerSeries_eq_subst,
      MvPowerSeries.subst_X (.toMvPowerSeries f.zero_constantCoeff)]

end Intertwiner

/-! ### Lubin–Tate formal group laws, homomorphisms, and strict isomorphisms -/

section UnivariateBridge

variable {A : Type*} [CommRing A] {p r : ℕ} {π : A}

private theorem toMvPowerSeries_zero_rename_finOne (Φ : MvPowerSeries (Fin 1) A) :
    PowerSeries.toMvPowerSeries (0 : Fin 1)
      (MvPowerSeries.rename finOneEquiv Φ : PowerSeries A) = Φ := by
  rw [PowerSeries.toMvPowerSeries_apply]
  exact (MvPowerSeries.renameEquiv A finOneEquiv).symm_apply_apply Φ

private theorem toMvPowerSeries_zero_intertwine_iff (f g : FrobeniusSeries p r π)
    {φ : PowerSeries A} (h0 : φ.constantCoeff = 0) :
    PowerSeries.subst φ f.toPowerSeries = PowerSeries.subst g.toPowerSeries φ ↔
      PowerSeries.subst (φ.toMvPowerSeries (0 : Fin 1)) f.toPowerSeries =
        MvPowerSeries.subst (fun i : Fin 1 ↦ g.toPowerSeries.toMvPowerSeries i)
          (φ.toMvPowerSeries (0 : Fin 1)) := by
  have hφ : PowerSeries.HasSubst φ := .of_constantCoeff_zero' h0
  have hLHS : PowerSeries.toMvPowerSeries (0 : Fin 1)
      (PowerSeries.subst φ f.toPowerSeries : PowerSeries A) =
      PowerSeries.subst (φ.toMvPowerSeries (0 : Fin 1)) f.toPowerSeries := by
    rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.toMvPowerSeries_eq_subst,
      PowerSeries.subst_comp_subst_apply hφ (.X 0)]
  have hRHS : PowerSeries.toMvPowerSeries (0 : Fin 1)
      (PowerSeries.subst g.toPowerSeries φ : PowerSeries A) =
      MvPowerSeries.subst (fun i : Fin 1 ↦ g.toPowerSeries.toMvPowerSeries i)
        (φ.toMvPowerSeries (0 : Fin 1)) := by
    symm
    rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.toMvPowerSeries_eq_subst,
      MvPowerSeries.subst_powerSeriesSubst (.toMvPowerSeries g.zero_constantCoeff) (.X 0),
      MvPowerSeries.subst_X (.toMvPowerSeries g.zero_constantCoeff),
      PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.subst_comp_subst_apply g.hasSubst (.X 0)]
  rw [← (PowerSeries.toMvPowerSeries_injective (0 : Fin 1)).eq_iff, hLHS, hRHS]

end UnivariateBridge

section FormalGroup

open MvPowerSeries Finsupp

variable {A : Type*} [CommRing A] {p r : ℕ} [Fact p.Prime] {π : A} [IsLubinTateUniformizer p r π]

/-- For a prime `p` and Lubin–Tate uniformizer `π`, the Lubin–Tate formal group law `F_f(X, Y)`
associated to a Frobenius series `f`, defined as `f.intertwiner f ![1, 1]`. -/
noncomputable def formalGroup (f : FrobeniusSeries p r π) : FormalGroup A where
  toPowerSeries := f.intertwiner f ![1, 1]
  zero_constantCoeff := f.constantCoeff_intertwiner f ![1, 1]
  lin_coeff_X := f.coeff_single_one_intertwiner f ![1, 1] 0
  lin_coeff_Y := f.coeff_single_one_intertwiner f ![1, 1] 1
  assoc := by
    let δ : Fin 3 → Fin 3 → A := fun s i ↦ if i = s then 1 else 0
    have hpair (a b : Fin 3) : ![(X a : MvPowerSeries (Fin 3) A), X b] =
        fun j : Fin 2 ↦ f.intertwiner f (![δ a, δ b] j) := by
      funext j; fin_cases j <;> exact X_eq_intertwiner f _
    let e01 : Fin 3 → A := fun i ↦ ∑ j : Fin 2, (![1, 1] : Fin 2 → A) j * (![δ 0, δ 1] j) i
    let e12 : Fin 3 → A := fun i ↦ ∑ j : Fin 2, (![1, 1] : Fin 2 → A) j * (![δ 1, δ 2] j) i
    have hL : ![MvPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) A), X 1]
        (f.intertwiner f ![1, 1]), X 2] =
        fun j : Fin 2 ↦ f.intertwiner f (![e01, δ 2] j) := by
      funext j; fin_cases j
      · simp [hpair 0 1, subst_intertwiner_eq_intertwiner, e01]
      · exact X_eq_intertwiner f 2
    have hR : ![(X 0 : MvPowerSeries (Fin 3) A),
        MvPowerSeries.subst ![X 1, X 2] (f.intertwiner f ![1, 1])] =
        fun j : Fin 2 ↦ f.intertwiner f (![δ 0, e12] j) := by
      funext j; fin_cases j
      · exact X_eq_intertwiner f 0
      · simp [hpair 1 2, subst_intertwiner_eq_intertwiner, e12]
    rw [hL, hR, subst_intertwiner_eq_intertwiner, subst_intertwiner_eq_intertwiner]
    congr 1; funext i; fin_cases i <;> simp [Fin.sum_univ_two, e01, e12, δ]

/-- Unfold the underlying two-variable power series of `f.formalGroup`. -/
theorem formalGroup_toPowerSeries (f : FrobeniusSeries p r π) :
    f.formalGroup.toPowerSeries = f.intertwiner f ![1, 1] := by rfl

/-- Every Lubin–Tate formal group law is commutative. -/
instance instIsCommFormalGroup (f : FrobeniusSeries p r π) : f.formalGroup.IsComm where
  comm := by
    let δ : Fin 2 → Fin 2 → A := fun s i ↦ if i = s then 1 else 0
    have hswap : ![(X 1 : MvPowerSeries (Fin 2) A), X 0] =
        fun j : Fin 2 ↦ f.intertwiner f (![δ 1, δ 0] j) := by
      funext j; fin_cases j <;> exact X_eq_intertwiner f _
    rw [formalGroup_toPowerSeries, hswap, subst_intertwiner_eq_intertwiner]
    congr 1; funext i; fin_cases i <;> simp [Fin.sum_univ_two, δ]

/-- The unique formal group homomorphism `[a]_{g, f} : g.formalGroup → f.formalGroup` with linear
coefficient `a` intertwining `g` and `f`, constructed from `f.intertwiner g ![a]`. -/
noncomputable def intertwineHom (f g : FrobeniusSeries p r π) (a : A) :
    TauCeti.FormalGroupHom g.formalGroup f.formalGroup where
  toPowerSeries := (MvPowerSeries.rename finOneEquiv (f.intertwiner g ![a]) : PowerSeries A)
  zero_constantCoeff := by simp [PowerSeries.constantCoeff]
  hom := by
    have hsubG : MvPowerSeries.HasSubst (fun _ : Unit ↦ g.formalGroup.toPowerSeries) :=
      PowerSeries.HasSubst.const (.of_constantCoeff_zero g.formalGroup.zero_constantCoeff)
    have hL : PowerSeries.subst g.formalGroup.toPowerSeries
        (MvPowerSeries.rename finOneEquiv (f.intertwiner g ![a]) : PowerSeries A) =
        f.intertwiner g ![a, a] := by
      rw [PowerSeries.subst_def, MvPowerSeries.subst_rename _ _ hsubG]
      change MvPowerSeries.subst (fun _ : Fin 1 ↦ g.intertwiner g ![1, 1]) (f.intertwiner g ![a]) =
        f.intertwiner g ![a, a]
      rw [subst_intertwiner_eq_intertwiner]; congr 1; funext i; fin_cases i <;> simp
    let d : Fin 2 → Fin 2 → A := fun j i ↦ if i = j then a else 0
    have hcoords : (fun j : Fin 2 ↦ PowerSeries.toMvPowerSeries j
        (MvPowerSeries.rename finOneEquiv (f.intertwiner g ![a]) : PowerSeries A)) =
        fun j : Fin 2 ↦ f.intertwiner g (d j) := funext fun j ↦ by
      rw [PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.subst_def,
        MvPowerSeries.subst_rename _ _ (PowerSeries.HasSubst.X j).const]
      change MvPowerSeries.subst (fun _ : Fin 1 ↦ (X j : MvPowerSeries (Fin 2) A))
        (f.intertwiner g ![a]) = f.intertwiner g (d j)
      rw [show (fun _ : Fin 1 ↦ (X j : MvPowerSeries (Fin 2) A)) =
          fun _ : Fin 1 ↦ g.intertwiner g (fun i ↦ if i = j then 1 else 0) from
          funext fun _ ↦ X_eq_intertwiner g j, subst_intertwiner_eq_intertwiner]
      congr 1; funext i; simp [d]
    rw [hL, formalGroup_toPowerSeries, hcoords, subst_intertwiner_eq_intertwiner]
    congr 1; funext i; fin_cases i <;> simp [d]

private theorem intertwineHom_toPowerSeries_eq (f g : FrobeniusSeries p r π) (a : A) :
    (f.intertwineHom g a).toPowerSeries =
      (MvPowerSeries.rename finOneEquiv (f.intertwiner g ![a]) : PowerSeries A) := rfl

/-- The linear coefficient of `f.intertwineHom g a` equals `a`. -/
@[simp, grind =] theorem coeff_one_intertwineHom (f g : FrobeniusSeries p r π) (a : A) :
    PowerSeries.coeff 1 (f.intertwineHom g a).toPowerSeries = a := by
  rw [intertwineHom_toPowerSeries_eq, PowerSeries.coeff_rename,
    Subsingleton.elim (finOneEquiv.symm ()) 0, f.coeff_single_one_intertwiner g ![a] 0]; rfl

/-- `f.intertwineHom g a` intertwines the Frobenius series `f` and `g`:
`f([a]_{g, f}(X)) = [a]_{g, f}(g(X))`. -/
theorem subst_intertwineHom (f g : FrobeniusSeries p r π) (a : A) :
    PowerSeries.subst (f.intertwineHom g a).toPowerSeries f.toPowerSeries =
      PowerSeries.subst g.toPowerSeries (f.intertwineHom g a).toPowerSeries := by
  rw [toMvPowerSeries_zero_intertwine_iff f g (f.intertwineHom g a).zero_constantCoeff,
    intertwineHom_toPowerSeries_eq, toMvPowerSeries_zero_rename_finOne]
  exact f.subst_intertwiner g ![a]

/-- Uniqueness of the univariate Lubin–Tate intertwiner: any power series `φ` with zero constant
term, linear coefficient `a`, and `f(φ(X)) = φ(g(X))` equals `(f.intertwineHom g a).toPowerSeries`.
-/
theorem eq_intertwineHom_of_commute (f g : FrobeniusSeries p r π) (a : A) {φ : PowerSeries A}
    (h0 : φ.constantCoeff = 0) (h1 : PowerSeries.coeff 1 φ = a)
    (hcomm : PowerSeries.subst φ f.toPowerSeries = PowerSeries.subst g.toPowerSeries φ) :
    φ = (f.intertwineHom g a).toPowerSeries := by
  apply PowerSeries.toMvPowerSeries_injective (0 : Fin 1)
  rw [intertwineHom_toPowerSeries_eq, toMvPowerSeries_zero_rename_finOne]
  refine eq_intertwiner_of_subst_eq f g ![a] ?_ (fun i ↦ ?_)
    ((toMvPowerSeries_zero_intertwine_iff f g h0).mp hcomm)
  · rw [PowerSeries.toMvPowerSeries_eq_subst]
    exact PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X 0) _ h0
  · fin_cases i; simp [h1]

/-- At `a = 1` and `g = f`, `f.intertwineHom f 1` is the identity formal group homomorphism. -/
@[simp, grind =] theorem intertwineHom_self_one (f : FrobeniusSeries p r π) :
    f.intertwineHom f 1 = .id f.formalGroup := by
  apply TauCeti.FormalGroupHom.ext
  rw [TauCeti.FormalGroupHom.id_toPowerSeries]
  symm
  refine eq_intertwineHom_of_commute f f 1 PowerSeries.constantCoeff_X PowerSeries.coeff_one_X ?_
  rw [PowerSeries.X_subst, PowerSeries.subst_X f.hasSubst]

/-- At `a = 0`, the underlying series of `f.intertwineHom g 0` vanishes. -/
@[simp, grind =] theorem intertwineHom_zero (f g : FrobeniusSeries p r π) :
    (f.intertwineHom g 0).toPowerSeries = 0 := by
  symm
  refine eq_intertwineHom_of_commute f g 0 (map_zero _) (map_zero _) ?_
  rw [PowerSeries.subst_zero_of_constantCoeff_zero f.zero_constantCoeff, PowerSeries.subst_zero]

/-- Addition law for Lubin–Tate intertwining homomorphisms: `[a + b]_{g, f}` is the formal-group sum
of `[a]_{g, f}` and `[b]_{g, f}` under `f.formalGroup`. -/
theorem intertwineHom_add (f g : FrobeniusSeries p r π) (a b : A) :
    (f.intertwineHom g (a + b)).toPowerSeries =
      f.formalGroup.toPowerSeries.subst
        ![(f.intertwineHom g a).toPowerSeries, (f.intertwineHom g b).toPowerSeries] := by
  apply PowerSeries.toMvPowerSeries_injective (0 : Fin 1)
  have hpair : MvPowerSeries.HasSubst
      ![(f.intertwineHom g a).toPowerSeries, (f.intertwineHom g b).toPowerSeries] :=
    MvPowerSeries.hasSubst_finTwo (f.intertwineHom g a).hasSubst (f.intertwineHom g b).hasSubst
  rw [intertwineHom_toPowerSeries_eq f g (a + b), toMvPowerSeries_zero_rename_finOne,
    PowerSeries.toMvPowerSeries_eq_subst, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply hpair (PowerSeries.HasSubst.X (0 : Fin 1)).const]
  have hfam : (fun j : Fin 2 ↦ MvPowerSeries.subst (fun _ : Unit ↦ X (0 : Fin 1))
      (![(f.intertwineHom g a).toPowerSeries, (f.intertwineHom g b).toPowerSeries] j)) =
      fun j : Fin 2 ↦ f.intertwiner g (![![a], ![b]] j) := by
    funext j
    rw [← PowerSeries.subst_def, ← PowerSeries.toMvPowerSeries_eq_subst]
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, intertwineHom_toPowerSeries_eq,
        toMvPowerSeries_zero_rename_finOne]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        intertwineHom_toPowerSeries_eq, toMvPowerSeries_zero_rename_finOne]
  rw [formalGroup_toPowerSeries, hfam, subst_intertwiner_eq_intertwiner]
  congr 1; funext i; fin_cases i; simp [Fin.sum_univ_two]

/-- Composition law for Lubin–Tate intertwining homomorphisms:
`[a]_{g, f} ∘ [b]_{h, g} = [a * b]_{h, f}`. -/
@[simp, grind =] theorem intertwineHom_comp (f g h : FrobeniusSeries p r π) (a b : A) :
    (f.intertwineHom g a).comp (g.intertwineHom h b) = f.intertwineHom h (a * b) := by
  apply TauCeti.FormalGroupHom.ext
  refine eq_intertwineHom_of_commute f h (a * b)
    ((f.intertwineHom g a).comp (g.intertwineHom h b)).zero_constantCoeff ?_ ?_
  · rw [TauCeti.FormalGroupHom.coeff_one_comp, coeff_one_intertwineHom, coeff_one_intertwineHom]
  · simp only [TauCeti.FormalGroupHom.comp_toPowerSeries]
    rw [← PowerSeries.subst_comp_subst_apply (f.intertwineHom g a).hasSubst
      (g.intertwineHom h b).hasSubst, f.subst_intertwineHom g a,
      PowerSeries.subst_comp_subst_apply g.hasSubst (g.intertwineHom h b).hasSubst,
      g.subst_intertwineHom h b,
      ← PowerSeries.subst_comp_subst_apply (g.intertwineHom h b).hasSubst h.hasSubst]

/-- At `a = π` and `g = f`, the endomorphism `[π]_f` has underlying series `f.toPowerSeries`. -/
@[simp, grind =] theorem intertwineHom_pi (f : FrobeniusSeries p r π) :
    (f.intertwineHom f π).toPowerSeries = f.toPowerSeries :=
  (eq_intertwineHom_of_commute f f π f.zero_constantCoeff f.coeff_one rfl).symm

/-- Multiplication by `n : ℕ` on `f.formalGroup` coincides with `f.intertwineHom f (n : A)`. -/
@[simp, grind =] theorem nsmulSeries_formalGroup (f : FrobeniusSeries p r π) (n : ℕ) :
    f.formalGroup.nsmulSeries n = (f.intertwineHom f (n : A)).toPowerSeries := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [FormalGroup.nsmulSeries_succ, ih, Nat.cast_succ, f.intertwineHom_add f n 1,
      intertwineHom_self_one, TauCeti.FormalGroupHom.id_toPowerSeries]

/-- The canonical strict isomorphism `g.formalGroup ≅ f.formalGroup` between the formal group laws
attached to any two Frobenius series `f` and `g` for the same `(p, r, π)`. -/
noncomputable def strictIso (f g : FrobeniusSeries p r π) :
    TauCeti.FormalGroupIso g.formalGroup f.formalGroup :=
  .ofSubstEqX (f.intertwineHom g 1) (g.intertwineHom f 1)
    (by simp [← TauCeti.FormalGroupHom.comp_toPowerSeries])
    (by simp [← TauCeti.FormalGroupHom.comp_toPowerSeries])

/-- The forward homomorphism of `f.strictIso g` is `f.intertwineHom g 1`. -/
@[simp, grind =] theorem strictIso_toHom (f g : FrobeniusSeries p r π) :
    (f.strictIso g).toHom = f.intertwineHom g 1 := by simp [strictIso]

/-- The inverse homomorphism of `f.strictIso g` is `g.intertwineHom f 1`. -/
@[simp, grind =] theorem strictIso_invHom (f g : FrobeniusSeries p r π) :
    (f.strictIso g).invHom = g.intertwineHom f 1 := by simp [strictIso]

/-- The canonical Lubin–Tate isomorphism `f.strictIso g` is strict (linear coefficient `1`). -/
instance instIsStrictStrictIso (f g : FrobeniusSeries p r π) : (f.strictIso g).IsStrict where
  coeff_one := by simp

/-- The canonical Lubin–Tate strict isomorphism from `f` to `f` is `FormalGroupIso.refl`. -/
@[simp, grind =] theorem strictIso_self (f : FrobeniusSeries p r π) :
    f.strictIso f = .refl f.formalGroup := by ext; simp

/-- Transitivity of canonical Lubin–Tate strict isomorphisms. -/
theorem strictIso_trans (f g h : FrobeniusSeries p r π) :
    (g.strictIso h).trans (f.strictIso g) = f.strictIso h := by ext; simp

/-- Symmetry of canonical Lubin–Tate strict isomorphisms swaps `f` and `g`. -/
@[simp, grind =] theorem strictIso_symm (f g : FrobeniusSeries p r π) :
    (f.strictIso g).symm = g.strictIso f := by ext; simp

/-- Left composition with `f.strictIso g` transports `g.intertwineHom h a` to
`f.intertwineHom h a`. -/
theorem strictIso_toHom_comp_intertwineHom (f g h : FrobeniusSeries p r π) (a : A) :
    (f.strictIso g).toHom.comp (g.intertwineHom h a) = f.intertwineHom h a := by simp

/-- Right composition with `g.strictIso h` transports `f.intertwineHom g a` to
`f.intertwineHom h a`. -/
theorem intertwineHom_comp_strictIso_toHom (f g h : FrobeniusSeries p r π) (a : A) :
    (f.intertwineHom g a).comp (g.strictIso h).toHom = f.intertwineHom h a := by simp

/-- Conjugating `[a]_{g, g}` by `f.strictIso g` produces `[a]_{f, f}`. -/
theorem strictIso_conj_intertwineHom (f g : FrobeniusSeries p r π) (a : A) :
    ((f.strictIso g).toHom.comp (g.intertwineHom g a)).comp (f.strictIso g).invHom =
      f.intertwineHom f a := by simp

end FormalGroup

/-! ### Cyclotomic identification and residue-field height formula -/

section CyclotomicAndHeight

/-- **Cyclotomic Lubin–Tate formal group law.** For a prime `p`, whenever `(p : A)` is a Lubin–Tate
uniformizer of parameters `(p, 1)`, the formal group law attached to `(1 + X) ^ p - 1` is
`FormalGroup.𝔾ₘ`. -/
@[simp, grind =] theorem formalGroup_cyclotomic (A : Type*) [CommRing A] (p : ℕ) [Fact p.Prime]
    [IsLubinTateUniformizer p 1 (p : A)] :
    (cyclotomic A p).formalGroup = FormalGroup.𝔾ₘ := by
  apply FormalGroup.ext; symm
  refine eq_intertwiner_of_subst_eq (cyclotomic A p) (cyclotomic A p) ![1, 1]
    (FormalGroup.𝔾ₘ (R := A)).zero_constantCoeff (fun i ↦ ?_) ?_
  · fin_cases i
    exacts [(FormalGroup.𝔾ₘ (R := A)).lin_coeff_X, (FormalGroup.𝔾ₘ (R := A)).lin_coeff_Y]
  · simpa only [cyclotomic_toPowerSeries, ← FormalGroup.nsmulSeries_𝔾ₘ] using
      (FormalGroup.𝔾ₘ (R := A)).subst_toPowerSeries_nsmulSeries p

/-- For a prime `p`, over the `p`-adic integers `ℤ_[p]`, `(cyclotomic ℤ_[p] p).formalGroup = 𝔾ₘ`. -/
theorem formalGroup_cyclotomic_padicInt (p : ℕ) [Fact p.Prime] :
    (cyclotomic ℤ_[p] p).formalGroup = FormalGroup.𝔾ₘ :=
  formalGroup_cyclotomic ℤ_[p] p

/-- **Residue height formula for Lubin–Tate formal group laws.** Let `A` be a local commutative ring
with residue field of prime characteristic `p`, and let `π` be a Lubin–Tate uniformizer of
parameters `(p, r)` generating the maximal ideal of `A`. If `(p : A) = u * π ^ e` for a unit `u` in
`A`, then for every Frobenius series `f` for `(p, r, π)`, the reduction of `f.formalGroup` to the
residue field has height `r * e`. -/
theorem height_map_residue_formalGroup {A : Type*} [CommRing A] [IsLocalRing A]
    {p r e : ℕ} [Fact p.Prime] {π u : A} [IsLubinTateUniformizer p r π]
    (hmax : IsLocalRing.maximalIdeal A = Ideal.span {π}) [CharP (IsLocalRing.ResidueField A) p]
    (hu : IsUnit u) (hp_eq : (p : A) = u * π ^ e) (f : FrobeniusSeries p r π) :
    (f.formalGroup.map (IsLocalRing.residue A)).height p = (r * e : ℕ) := by
  set res := IsLocalRing.residue A
  have hp : p.Prime := Fact.out
  have hmap_subst {a : PowerSeries A} (ha : PowerSeries.HasSubst a) (P : PowerSeries A) :
      PowerSeries.map res (PowerSeries.subst a P) = PowerSeries.subst (a.map res) (P.map res) :=
    PowerSeries.map_subst ha P
  have hf_res : f.toPowerSeries.map res = PowerSeries.X ^ p ^ r := by
    ext n
    rw [PowerSeries.coeff_map, ← PowerSeries.map_X res, ← map_pow, PowerSeries.coeff_map,
      ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hmax, Ideal.mem_span_singleton,
      ← map_sub]
    exact f.dvd_coeff_sub_X_pow n
  have hpow_res : ∀ d : ℕ, ((f.intertwineHom f (π ^ d)).toPowerSeries).map res =
      PowerSeries.X ^ p ^ (r * d) := fun d ↦ by
    induction d with
    | zero =>
      simp only [pow_zero, mul_zero, pow_one, intertwineHom_self_one,
        TauCeti.FormalGroupHom.id_toPowerSeries, PowerSeries.map_X]
    | succ d ih =>
      have hcomp : f.intertwineHom f (π ^ (d + 1)) =
          (f.intertwineHom f (π ^ d)).comp (f.intertwineHom f π) := by
        rw [intertwineHom_comp, pow_succ]
      have hpr : p ^ r ≠ 0 := pow_ne_zero r hp.ne_zero
      rw [hcomp, TauCeti.FormalGroupHom.comp_toPowerSeries,
        hmap_subst (f.intertwineHom f π).hasSubst, intertwineHom_pi, hf_res, ih,
        PowerSeries.subst_pow (.X_pow hpr), PowerSeries.subst_X (.X_pow hpr), ← pow_mul, ← pow_add,
        show r + r * d = r * (d + 1) by ring]
  have hnsmul : ((f.formalGroup.map res).nsmulSeries p) =
      PowerSeries.subst (PowerSeries.X ^ p ^ (r * e))
        (((f.intertwineHom f u).toPowerSeries).map res) := by
    rw [← FormalGroup.map_nsmulSeries, nsmulSeries_formalGroup, hp_eq,
      ← intertwineHom_comp f f f u (π ^ e), TauCeti.FormalGroupHom.comp_toPowerSeries,
      hmap_subst (f.intertwineHom f (π ^ e)).hasSubst, hpow_res e]
  set ψ := ((f.intertwineHom f u).toPowerSeries).map res
  have hψ_ord : ψ.order = 1 := PowerSeries.order_eq_nat.mpr ⟨by
      rw [PowerSeries.coeff_map, coeff_one_intertwineHom]; exact (hu.map res).ne_zero,
    fun i hi ↦ by
      rw [show i = 0 by omega, PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        (f.intertwineHom f u).zero_constantCoeff, map_zero]⟩
  have hX0 : (PowerSeries.X ^ p ^ (r * e) :
      PowerSeries (IsLocalRing.ResidueField A)).constantCoeff = 0 := by
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ hp.ne_zero)]
  rw [FormalGroup.height_eq_natCast_iff, hnsmul, PowerSeries.order_subst hX0,
    PowerSeries.order_X_pow, hψ_ord, mul_one]

/-- Non-vacuity witness for arbitrary finite height `r ≠ 0` over `ℤ_[p]`: for any prime `p` and
`r ≠ 0`, there exists a commutative formal group law over `ℤ_[p]` whose reduction modulo `p` has
height `r`. -/
theorem exists_formalGroup_padicInt_height_eq (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) :
    ∃ F : FormalGroup ℤ_[p], F.IsComm ∧ (F.map (IsLocalRing.residue ℤ_[p])).height p = r := by
  have hlt : IsLubinTateUniformizer p r (p : ℤ_[p]) := by
    simpa only [one_mul] using (PadicInt.instIsLubinTateUniformizer p).mul_right r
  have hchar : CharP (IsLocalRing.ResidueField ℤ_[p]) p :=
    charP_of_injective_ringHom (PadicInt.residueField (p := p)).symm.toRingHom.injective p
  refine ⟨(polynomial p r hr (p : ℤ_[p])).formalGroup, inferInstance, ?_⟩
  simpa only [mul_one] using height_map_residue_formalGroup PadicInt.maximalIdeal_eq_span_p
    isUnit_one (by simp : (p : ℤ_[p]) = 1 * (p : ℤ_[p]) ^ 1) (polynomial p r hr (p : ℤ_[p]))

end CyclotomicAndHeight

end FrobeniusSeries

end PaperLib
