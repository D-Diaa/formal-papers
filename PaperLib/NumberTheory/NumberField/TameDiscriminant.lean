module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Ideal.Over
import Mathlib.FieldTheory.Perfect
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.DedekindDomain.Discriminant.Valuation

/-!
# Tame Prime-Power Valuation of Number Field Discriminants

This file establishes the exact prime-power valuation formula for the absolute discriminant
`NumberField.discr K` of a number field `K` at a tamely ramified prime `p`.

## Main results

* `NumberField.padicValNat_discr_eq_sum_tame`: if a rational prime `p` is tamely ramified in
  `K` (`p ∤ e(P / p)` for every prime ideal `P` of `𝓞 K` lying over `(p)`), then
  `padicValNat p |d_K| = ∑_{P ∣ p} f(P / p) * (e(P / p) - 1)`.

## References

* W. Narkiewicz, *Elementary and Analytic Theory of Algebraic Numbers*, 3rd ed., Springer,
  2004, Theorem 4.24.
-/

public section

open scoped NumberField

namespace NumberField

/-- Helper identifying the multiplicity of the prime ideal `(p)` in `Ideal.span {d}` (`d ≠ 0`)
with `padicValNat p d.natAbs`. -/
private theorem multiplicity_span_int_eq_padicValNat {p : ℕ} [Fact p.Prime] {d : ℤ}
    (hd : d ≠ 0) :
    multiplicity (Ideal.span {(p : ℤ)}) (Ideal.span {d}) = padicValNat p d.natAbs := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hp_bot : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hp_prime.ne_zero
  have hd_abs : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  rw [Nat.padicValNat_def]
  set v : ℕ := multiplicity p d.natAbs
  set q : ℕ := d.natAbs / p ^ v
  have hq_mul : p ^ v * q = d.natAbs :=
    Nat.mul_div_cancel' (pow_multiplicity_dvd p d.natAbs)
  have hq_ndvd : ¬ p ∣ q := by
    intro hq
    have hdvd1 : p ^ (v + 1) ∣ d.natAbs := by
      rw [pow_succ, ← hq_mul]
      exact Nat.mul_dvd_mul_left (p ^ v) hq
    exact pow_succ_multiplicity_not_dvd hd_abs hdvd1
  have hspan_eq : Ideal.span {d} = Ideal.span {(p : ℤ)} ^ v * Ideal.span {(q : ℤ)} := by
    rw [← Int.span_natAbs, ← hq_mul, Nat.cast_mul, Nat.cast_pow,
      ← Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_pow]
  have hnot_dvd_ideal : ¬ Ideal.span {(p : ℤ)} ∣ Ideal.span {(q : ℤ)} := by
    rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd, Int.natCast_dvd_natCast]
    exact hq_ndvd
  have hem : emultiplicity (Ideal.span {(p : ℤ)}) (Ideal.span {d}) = (v : ℕ∞) := by
    refine le_antisymm ?_ (pow_dvd_iff_le_emultiplicity.mp ⟨Ideal.span {(q : ℤ)}, hspan_eq⟩)
    by_contra! hgt
    have hle1 : (v : ℕ∞) + 1 ≤ emultiplicity (Ideal.span {(p : ℤ)}) (Ideal.span {d}) :=
      (ENat.add_one_le_iff (ENat.natCast_ne_top v)).mpr hgt
    have hle1' : ((v + 1 : ℕ) : ℕ∞) ≤ emultiplicity (Ideal.span {(p : ℤ)}) (Ideal.span {d}) := by
      push_cast
      exact hle1
    have hdvd := pow_dvd_iff_le_emultiplicity.mpr hle1'
    rw [hspan_eq, pow_succ] at hdvd
    exact hnot_dvd_ideal ((mul_dvd_mul_iff_left (pow_ne_zero v hp_bot)).mp hdvd)
  rw [multiplicity, hem, ENat.toNat_natCast]

/-- If `p` is a rational prime such that `p ∤ e(P / p)` for every prime ideal `P` of `𝓞 K`
lying over `(p)`, then `padicValNat p |d_K| = ∑_{P ∣ p} f(P / p) * (e(P / p) - 1)`. -/
theorem padicValNat_discr_eq_sum_tame (K : Type*) [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime]
    (htame : ∀ P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K), ¬ p ∣ P.ramificationIdx ℤ) :
    padicValNat p (NumberField.discr K).natAbs =
      ∑ P ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset,
        P.inertiaDeg ℤ * (P.ramificationIdx ℤ - 1) := by
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible hp_prime.irreducible
  have hp_bot : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hp_prime.ne_zero
  have hrel := TauCeti.multiplicity_relDiscr (𝓞 K) (Ideal.span {(p : ℤ)})
  rw [TauCeti.NumberField.relDiscr_int_ringOfIntegers K,
    multiplicity_span_int_eq_padicValNat (NumberField.discr_ne_zero K)] at hrel
  rw [hrel]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  have hP_mem : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 K) := Set.mem_toFinset.mp hP
  have hP_prime : P.IsPrime := hP_mem.1
  have hP_lies : P.LiesOver (Ideal.span {(p : ℤ)}) := hP_mem.2
  have hP_max : P.IsMaximal := hP_prime.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hp_bot P)
  have h_not_dvd : ¬ p ∣ P.ramificationIdx ℤ := htame P hP_mem
  have h_ne_zero : ((P.ramificationIdx ℤ : ℕ) : ℤ ⧸ Ideal.span {(p : ℤ)}) ≠ 0 := by
    intro h0
    have h0' : Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) (P.ramificationIdx ℤ : ℤ) = 0 := by
      simpa using h0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at h0'
    exact h_not_dvd h0'
  have h_sep : Algebra.IsSeparable (ℤ ⧸ Ideal.span {(p : ℤ)}) (𝓞 K ⧸ P) := inferInstance
  have h_diff := (TauCeti.multiplicity_differentIdeal_eq_ramificationIdx_sub_one_iff
    (A := ℤ) (B := 𝓞 K) P).mpr ⟨h_sep, h_ne_zero⟩
  rw [h_diff]

end NumberField
