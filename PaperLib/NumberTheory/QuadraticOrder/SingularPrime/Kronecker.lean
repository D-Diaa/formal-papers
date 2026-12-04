module

public import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Defs
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
public import TauCeti.NumberTheory.QuadraticOrder.Field

import PaperLib.NumberTheory.QuadraticOrder.SingularPrime.Structure
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.QuadraticOrder.PrimeIdeal

/-!
# Canonical Quadratic Orders and Kronecker Symbol Prime Trichotomy

Canonical isomorphism between `QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D` and
`(numberFieldOrder D hD).toSubalgebra`, fundamental-discriminant Dedekind criteria, the full
Kronecker symbol prime trichotomy (`(D / p) ∈ {1, -1, 0}`) above all rational primes (including
`p = 2`), and non-vacuity witnesses for regular and singular primes in `ℤ[2i]`.

## Main declarations

- **Canonical order & Dedekind criteria**: `QuadraticOrder.equivNumberFieldOrder`,
  `QuadraticOrder.equivNumberFieldOrder_def`, `QuadraticOrder.coe_equivNumberFieldOrder_apply`,
  `QuadraticOrder.isDedekindDomain_toSubalgebra_iff_isFundamentalDiscr`,
  `QuadraticOrder.isIntegrallyClosed_toSubalgebra_iff_isFundamentalDiscr`.
- **Kronecker prime trichotomy**:
  `QuadraticOrder.exists_root_mod_prime_iff_kroneckerSym_ne_neg_one`,
  `QuadraticOrder.kroneckerSym_eq_zero_iff_dvd`, `QuadraticOrder.kroneckerSym_eq_ite_dvd_index`,
  `QuadraticOrder.kroneckerSym_eq_one_iff`,
  `QuadraticOrder.exists_split_primes_of_kroneckerSym_eq_one`,
  `QuadraticOrder.kroneckerSym_eq_neg_one_iff`,
  `QuadraticOrder.isMaximal_span_natCast_of_kroneckerSym_eq_neg_one`,
  `QuadraticOrder.kroneckerSym_eq_zero_iff_dvd_index_or_ramified`,
  `QuadraticOrder.existsUnique_ramified_prime_of_kroneckerSym_eq_zero`,
  `QuadraticOrder.existsUnique_singular_prime_of_dvd_index`.
- **Non-vacuity witnesses**: `QuadraticOrder.exists_isRegularPrime`,
  `QuadraticOrder.exists_not_isSingularPrime`, `QuadraticOrder.exists_isSingularPrime`,
  `QuadraticOrder.exists_not_isRegularPrime`.
-/

public section
noncomputable section

open NumberField QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauCeti.QuadraticOrder

open TauCeti.GlobalNumberFields
open TauCeti.Multiquadratic (fundamentalDiscriminantChar isFundamentalDiscr_discr)

section CanonicalOrder

/-- Canonical ring isomorphism from `QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D` onto
`(numberFieldOrder D hD).toSubalgebra`. -/
def equivNumberFieldOrder (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D ≃+* (numberFieldOrder D hD).toSubalgebra :=
  (equivToSubalgebra D hD).toRingEquiv.trans
    (Subalgebra.equivOfEq _ _ (numberFieldOrder_toSubalgebra D hD).symm).toRingEquiv

/-- Definitional unfolding of `equivNumberFieldOrder`. -/
theorem equivNumberFieldOrder_def (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    equivNumberFieldOrder D hD =
      (equivToSubalgebra D hD).toRingEquiv.trans
        (Subalgebra.equivOfEq _ _ (numberFieldOrder_toSubalgebra D hD).symm).toRingEquiv := by rfl

/-- Coercing `equivNumberFieldOrder D hD z` into `QuadraticAlgebra ℚ (D : ℚ) 0` agrees with
`lift D hD z`. -/
@[simp]
theorem coe_equivNumberFieldOrder_apply (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)]
    (z : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
    (equivNumberFieldOrder D hD z : QuadraticAlgebra ℚ (D : ℚ) 0) = lift D hD z := by
  simp [equivNumberFieldOrder]

/-- **Dedekind characterization for `numberFieldOrder D hD`**. -/
theorem isDedekindDomain_toSubalgebra_iff_isFundamentalDiscr (D : ℤ)
    (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    IsDedekindDomain (numberFieldOrder D hD).toSubalgebra ↔ Int.IsFundamentalDiscr D := by
  rw [(numberFieldOrder D hD).isDedekindDomain_toSubalgebra_iff, numberFieldOrder_eq_maximal_iff]

/-- **Integral closure characterization for `numberFieldOrder D hD`**. -/
theorem isIntegrallyClosed_toSubalgebra_iff_isFundamentalDiscr (D : ℤ)
    (hD : D % 4 = 0 ∨ D % 4 = 1) [Fact (¬ IsSquare D)] :
    IsIntegrallyClosed (numberFieldOrder D hD).toSubalgebra ↔ Int.IsFundamentalDiscr D := by
  rw [(numberFieldOrder D hD).isIntegrallyClosed_toSubalgebra_iff, numberFieldOrder_eq_maximal_iff]

end CanonicalOrder

section KroneckerTrichotomy

private theorem card_quotient_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (Q : Ideal A) : Nat.card (B ⧸ Q.map e) = Nat.card (A ⧸ Q) :=
  Nat.card_congr
    (Ideal.quotientEquiv (Q.map e) Q e.symm (Ideal.map_of_equiv e).symm).toEquiv

private theorem le_of_sq_le_mul_of_isUnit {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {P S : Ideal R}
    (hu : IsUnit (P : FractionalIdeal R⁰ K)) (hle : P ^ 2 ≤ S * P) : P ≤ S := by
  obtain ⟨U, hU⟩ := hu
  have hcoe : ((P ^ 2 : Ideal R) : FractionalIdeal R⁰ K) ≤
      ((S * P : Ideal R) : FractionalIdeal R⁰ K) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal K).mpr hle
  rw [FractionalIdeal.coeIdeal_pow, FractionalIdeal.coeIdeal_mul, sq, ← hU] at hcoe
  have hmul := mul_le_mul_right hcoe ↑U⁻¹
  have hlhs : ↑U⁻¹ * ((U : FractionalIdeal R⁰ K) * U) = (P : FractionalIdeal R⁰ K) := by
    rw [← mul_assoc, Units.inv_mul, one_mul, hU]
  have hrhs : ↑U⁻¹ * ((S : FractionalIdeal R⁰ K) * U) = (S : FractionalIdeal R⁰ K) := by
    rw [mul_comm (S : FractionalIdeal R⁰ K) U, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hlhs, hrhs] at hmul
  exact (FractionalIdeal.coeIdeal_le_coeIdeal K).mp hmul

/-- Root-existence criterion modulo `p` (including `p = 2`) via `(D / p) ≠ -1`. -/
theorem exists_root_mod_prime_iff_kroneckerSym_ne_neg_one (D : ℤ)
    (hD : D % 4 = 0 ∨ D % 4 = 1) (p : ℕ) [hp : Fact p.Prime] :
    (∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - D * r - (D - D ^ 2) / 4) ↔
      TauCeti.kroneckerSym D p ≠ -1 := by
  have hdiv4 : (4 : ℤ) ∣ D - D ^ 2 := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, pow_two, Int.mul_emod]
    rcases hD with h | h <;> simp [h]
  set a : ℤ := (D - D ^ 2) / 4
  have h4a : 4 * a = D - D ^ 2 := Int.mul_ediv_cancel' hdiv4
  by_cases hp2 : p = 2
  · subst hp2
    rw [Nat.cast_ofNat, TauCeti.kroneckerSym_two_right, ZMod.χ₈_int_eq_if_mod_eight]
    rcases hD with hD4 | hD4
    · rw [ite_eq_left (by omega : D % 2 = 0)]
      refine ⟨fun _ ↦ by decide, fun _ ↦ ?_⟩
      rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨0, -k, by linear_combination -hk⟩
      · obtain ⟨m, rfl⟩ : ∃ m : ℤ, D = 2 * m := ⟨D / 2, by omega⟩
        exact ⟨1, -m - k, by linear_combination -hk⟩
    · rw [ite_eq_right (by omega : D % 2 ≠ 0)]
      by_cases hD8 : D % 8 = 1 ∨ D % 8 = 7
      · rw [ite_eq_left hD8]
        refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨0, ?_⟩⟩
        obtain ⟨m, rfl⟩ : ∃ m : ℤ, D = 8 * m + 1 := ⟨D / 8, by omega⟩
        have ha : 4 * a = 4 * (2 * (-8 * m ^ 2 - m)) := by linear_combination h4a
        exact ⟨8 * m ^ 2 + m, by omega⟩
      · rw [ite_eq_right hD8]
        obtain ⟨m, rfl⟩ : ∃ m : ℤ, D = 8 * m + 5 := ⟨D / 8, by omega⟩
        have ha : a = 2 * (-8 * m ^ 2 - 9 * m - 2) - 1 := by
          have : 4 * a = 4 * (2 * (-8 * m ^ 2 - 9 * m - 2) - 1) := by linear_combination h4a
          omega
        simp only [ne_eq, not_true_eq_false, iff_false, not_exists]
        intro r
        rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> rintro ⟨q, hq⟩
        · have : 2 * (2 * k ^ 2 - 8 * m * k - 5 * k + 8 * m ^ 2 + 9 * m + 2 - q) = -1 := by
            linear_combination hq + ha
          omega
        · have : 2 * (2 * k ^ 2 - 8 * m * k - 3 * k + 8 * m ^ 2 + 5 * m - q) = -1 := by
            linear_combination hq + ha
          omega
  · have hp_not_2 : ¬ p ∣ 2 := fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
    rw [TauCeti.kroneckerSym_eq_legendreSym D p hp2, Ne, legendreSym.eq_neg_one_iff]
    push Not
    constructor
    · rintro ⟨r, hr⟩
      have hr4 : (p : ℤ) ∣ (2 * r - D) ^ 2 - D :=
        (show (2 * r - D) ^ 2 - D = 4 * (r ^ 2 - D * r - a) by linear_combination h4a) ▸
          dvd_mul_of_dvd_right hr 4
      refine ⟨((2 * r - D : ℤ) : ZMod p), ?_⟩
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hr4
      push_cast at hz ⊢; linear_combination -hz
    · rintro ⟨s, hs⟩
      have h2_cop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
        fun h2p ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp h2p).symm
      obtain ⟨u, hu⟩ := ((ZMod.isUnit_iff_coprime 2 p).mpr h2_cop).exists_left_inv
      set t : ZMod p := u * (s + D)
      have h2t : (2 : ZMod p) * t = s + D := by
        calc (2 : ZMod p) * (u * (s + D)) = (u * ((2 : ℕ) : ZMod p)) * (s + D) := by norm_num; ring
          _ = s + D := by rw [hu, one_mul]
      have h4_cop : IsCoprime (p : ℤ) 4 :=
        (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd.mpr fun h4 ↦
          hp_not_2 (hp.out.dvd_of_dvd_pow
            (by simpa using Int.natCast_dvd_natCast.mp h4 : p ∣ 2 ^ 2))
      refine ⟨t.val, h4_cop.dvd_of_dvd_mul_left ?_⟩
      rw [show 4 * ((t.val : ℤ) ^ 2 - D * (t.val : ℤ) - a) = (2 * (t.val : ℤ) - D) ^ 2 - D by
        linear_combination -h4a, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rw [ZMod.natCast_zmod_val, h2t]; linear_combination -hs

private theorem b_sq_add_four_mul_parameter (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1) :
    D ^ 2 + 4 * ((D - D ^ 2) / 4) = D := by
  have hd := parameter_discr D hD; rwa [QuadraticAlgebra.discr_def] at hd

private theorem span_omega_sub_sq_eq_or_le {a b : ℤ} {p : ℕ} [Fact p.Prime] {r : ℤ}
    (hr : (p : ℤ) ∣ r ^ 2 - b * r - a) (hs : (p : ℤ) ∣ 2 * r - b) :
    Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ^ 2 =
        Ideal.span {(p : QuadraticAlgebra ℤ a b)} ∨
      Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} ^ 2 ≤
        Ideal.span {(p : QuadraticAlgebra ℤ a b)} *
          Ideal.span {(p : QuadraticAlgebra ℤ a b), ω - (r : QuadraticAlgebra ℤ a b)} := by
  by_cases hp2 : (p : ℤ) ^ 2 ∣ r ^ 2 - b * r - a
  · refine Or.inr ?_
    obtain ⟨t, ht⟩ := hs
    obtain ⟨k, hk⟩ := hp2
    set P : QuadraticAlgebra ℤ a b := (p : QuadraticAlgebra ℤ a b)
    set R : QuadraticAlgebra ℤ a b := (r : QuadraticAlgebra ℤ a b)
    set 𝔭 := Ideal.span {P, ω - R}
    have hP𝔭 : P ∈ 𝔭 := Ideal.subset_span (by simp)
    have hω𝔭 : ω - R ∈ 𝔭 := Ideal.subset_span (by simp)
    have hsq : (ω - R) * (ω - R) =
        P * (-(t : QuadraticAlgebra ℤ a b) * (ω - R) - P * (k : QuadraticAlgebra ℤ a b)) := by
      have ht' : ((2 * r - b : ℤ) : QuadraticAlgebra ℤ a b) = P * (t : QuadraticAlgebra ℤ a b) := by
        simp only [P]; exact_mod_cast ht
      have hk' : ((r ^ 2 - b * r - a : ℤ) : QuadraticAlgebra ℤ a b) =
          P ^ 2 * (k : QuadraticAlgebra ℤ a b) := by
        simp only [P]; exact_mod_cast hk
      have hid : (ω - R) * (ω - R) =
          -((2 * r - b : ℤ) : QuadraticAlgebra ℤ a b) * (ω - R) -
            ((r ^ 2 - b * r - a : ℤ) : QuadraticAlgebra ℤ a b) := by
        simp only [R]; push_cast; ext <;> simp [sq] <;> ring
      rw [hid, ht', hk']; ring
    rw [sq]
    have hmul : ∀ x ∈ 𝔭, P * x ∈ Ideal.span {P} * 𝔭 :=
      fun x hx ↦ Ideal.mul_mem_mul (Ideal.mem_span_singleton_self P) hx
    refine (Ideal.span_pair_mul_span_pair P (ω - R) P (ω - R)).le.trans ?_
    simp only [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    exact ⟨hmul _ hP𝔭, hmul _ hω𝔭, mul_comm P (ω - R) ▸ hmul _ hω𝔭,
      hsq ▸ hmul _ (sub_mem (Ideal.mul_mem_left _ _ hω𝔭) (Ideal.mul_mem_right _ _ hP𝔭))⟩
  · exact Or.inl ((QuadraticAlgebra.span_natCast_omega_sub_sq_eq_iff hr hs).mpr hp2)

/-- **Zero branch `(D / p) = 0` divisibility criterion**: `(D / p) = 0` iff `p ∣ D`. -/
theorem kroneckerSym_eq_zero_iff_dvd (D : ℤ) (p : ℕ) [hp : Fact p.Prime] :
    TauCeti.kroneckerSym D p = 0 ↔ (p : ℤ) ∣ D := by
  rw [TauCeti.kroneckerSym_eq_zero_iff, Int.gcd_comm, Int.gcd_eq_natAbs_gcd_natAbs,
    Int.natAbs_natCast, Ne, ← Nat.coprime_iff_gcd_eq_one, hp.out.coprime_iff_not_dvd, not_not,
    ← Int.natCast_dvd]

/-- **Kronecker symbol conductor reduction**: `(D / p)` vanishes if `p ∣ O.index`, and equals
`χ_{D_0}(p)` otherwise. -/
theorem kroneckerSym_eq_ite_dvd_index (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (p : ℕ) [hp : Fact p.Prime] :
    TauCeti.kroneckerSym D p =
      if p ∣ (numberFieldOrder D hD).index then 0
      else fundamentalDiscriminantChar
        (NumberField.discr (QuadraticAlgebra ℚ (D : ℚ) 0))
        (isFundamentalDiscr_discr (QuadraticAlgebra.finrank_eq_two _ _)) p := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let O := numberFieldOrder D hD
  have hD_eq : D = (O.index : ℤ) ^ 2 * NumberField.discr K :=
    (numberFieldOrder_discr D hD).symm.trans O.discr_eq_index_sq_mul
  have hchar : (fundamentalDiscriminantChar (NumberField.discr K)
      (isFundamentalDiscr_discr (QuadraticAlgebra.finrank_eq_two _ _)) p : ℤ) =
        TauCeti.kroneckerSym (NumberField.discr K) p := by
    simpa using TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast
      (isFundamentalDiscr_discr (QuadraticAlgebra.finrank_eq_two _ _)) p
  rw [hchar, congrArg (fun x ↦ TauCeti.kroneckerSym x p) hD_eq,
    TauCeti.kroneckerSym_mul_left (pow_ne_zero 2 (Nat.cast_ne_zero.mpr O.index_ne_zero))
      (NumberField.discr_ne_zero K)]
  by_cases hpf : p ∣ O.index
  · rw [ite_eq_left hpf, TauCeti.kroneckerSym_pow_left,
      (kroneckerSym_eq_zero_iff_dvd (O.index : ℤ) p).mpr (Int.natCast_dvd_natCast.mpr hpf)]
    simp
  · rw [ite_eq_right hpf]
    have hcop : Int.gcd (O.index : ℤ) p = 1 := by
      rw [Int.gcd_comm, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast,
        ← Nat.coprime_iff_gcd_eq_one, hp.out.coprime_iff_not_dvd]
      exact hpf
    rw [TauCeti.kroneckerSym_sq_one hcop, one_mul]

/-- **Split branch `(D / p) = 1` criterion**: `(D / p) = 1` iff `¬ p ∣ O.index` and `p` splits in
`𝓞 K`. -/
theorem kroneckerSym_eq_one_iff (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (p : ℕ) [Fact p.Prime] :
    TauCeti.kroneckerSym D p = 1 ↔
      ¬ p ∣ (numberFieldOrder D hD).index ∧
        ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver
          (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))).ncard = 2 := by
  rw [kroneckerSym_eq_ite_dvd_index D hD p]
  by_cases hpf : p ∣ (numberFieldOrder D hD).index
  · simp [hpf]
  · simp only [hpf, ↓reduceIte, not_false_eq_true, true_and]
    exact TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff
      (QuadraticAlgebra.finrank_eq_two _ _) p

/-- **Split branch `(D / p) = 1` prime factorization in `O`**: `p O = P₁ * P₂` for two distinct
invertible maximal ideals `P₁, P₂` of residue cardinality `p`. -/
theorem exists_split_primes_of_kroneckerSym_eq_one (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (p : ℕ) [Fact p.Prime] (hkr : TauCeti.kroneckerSym D p = 1) :
    let O := numberFieldOrder D hD
    ∃ P₁ P₂ : Ideal O.toSubalgebra,
      P₁ ≠ P₂ ∧ P₁.IsMaximal ∧ P₂.IsMaximal ∧
      IsUnit (P₁ : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) ∧
      IsUnit (P₂ : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) ∧
      Nat.card (O.toSubalgebra ⧸ P₁) = p ∧
      Nat.card (O.toSubalgebra ⧸ P₂) = p ∧
      P₁ * P₂ = Ideal.span {(p : O.toSubalgebra)} := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  set O := numberFieldOrder D hD
  have hndvd : ¬ (p : ℤ) ∣ D := by rw [← kroneckerSym_eq_zero_iff_dvd D p, hkr]; decide
  have hnpf : ¬ p ∣ O.index := ((kroneckerSym_eq_one_iff D hD p).mp hkr).1
  obtain ⟨r, hr⟩ := (exists_root_mod_prime_iff_kroneckerSym_ne_neg_one D hD p).mpr
    (by rw [hkr]; decide)
  have hr' : (p : ℤ) ∣ (D - r) ^ 2 - D * (D - r) - (D - D ^ 2) / 4 := by convert hr using 1; ring
  set M := QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D
  set Q₁ : Ideal M := Ideal.span {(p : M), ω - (r : M)}
  set Q₂ : Ideal M := Ideal.span {(p : M), ω - ((D - r : ℤ) : M)}
  have hQne : Q₁ ≠ Q₂ := by
    rw [Ne, QuadraticAlgebra.span_natCast_omega_sub_eq_span_natCast_omega_sub_iff hr,
      b_sq_add_four_mul_parameter D hD]
    exact hndvd
  have hnd2r : ¬ (p : ℤ) ∣ 2 * r - D := fun h2r ↦ hQne
    ((QuadraticAlgebra.span_natCast_omega_sub_eq_iff hr).mpr (by convert h2r using 1; ring)).symm
  have hQprod : Q₁ * Q₂ = Ideal.span {(p : M)} :=
    (QuadraticAlgebra.span_natCast_omega_sub_mul_span_natCast_omega_sub_eq_iff hr).mpr
      fun ⟨h1, _⟩ ↦ hnd2r h1
  set e : M ≃+* O.toSubalgebra := equivNumberFieldOrder D hD
  set P₁ : Ideal O.toSubalgebra := Q₁.map e
  set P₂ : Ideal O.toSubalgebra := Q₂.map e
  have hP1max : P₁.IsMaximal :=
    (Ideal.isMaximal_map_iff_of_bijective e e.bijective).mpr
      (QuadraticAlgebra.isMaximal_span_natCast_omega_sub hr)
  have hP2max : P₂.IsMaximal :=
    (Ideal.isMaximal_map_iff_of_bijective e e.bijective).mpr
      (QuadraticAlgebra.isMaximal_span_natCast_omega_sub hr')
  let _ : P₁.IsPrime := hP1max.isPrime
  let _ : P₂.IsPrime := hP2max.isPrime
  have hPne : P₁ ≠ P₂ := fun heq ↦ hQne <| by
    have hm := congrArg (Ideal.map e.symm) heq
    simpa [P₁, P₂, Ideal.comap_map_of_bijective _ e.bijective] using hm
  have hpP1 : (p : O.toSubalgebra) ∈ P₁ :=
    (Ideal.mem_map_iff_of_surjective _ e.surjective).mpr
      ⟨p, Ideal.subset_span (by simp), map_natCast e p⟩
  have hpP2 : (p : O.toSubalgebra) ∈ P₂ :=
    (Ideal.mem_map_iff_of_surjective _ e.surjective).mpr
      ⟨p, Ideal.subset_span (by simp), map_natCast e p⟩
  have hc1 := (card_quotient_map_ringEquiv e Q₁).trans
    (QuadraticAlgebra.card_quotient_span_natCast_omega_sub hr)
  have hc2 := (card_quotient_map_ringEquiv e Q₂).trans
    (QuadraticAlgebra.card_quotient_span_natCast_omega_sub hr')
  exact ⟨P₁, P₂, hPne, hP1max, hP2max,
    (O.isUnit_coeIdeal_iff_not_dvd_index_of_natCast_mem hK hpP1).mpr hnpf,
    (O.isUnit_coeIdeal_iff_not_dvd_index_of_natCast_mem hK hpP2).mpr hnpf, hc1, hc2,
    by rw [← Ideal.map_mul, hQprod, Ideal.map_span, Set.image_singleton, map_natCast]⟩

/-- **Inert branch `(D / p) = -1` criterion**: `(D / p) = -1` iff `¬ p ∣ O.index` and `p` is inert
in `K`. -/
theorem kroneckerSym_eq_neg_one_iff (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (p : ℕ) [Fact p.Prime] :
    TauCeti.kroneckerSym D p = -1 ↔
      ¬ p ∣ (numberFieldOrder D hD).index ∧
        p ∉ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (D : ℚ) 0) ∧
        ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver
          (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))).ncard = 1 := by
  rw [kroneckerSym_eq_ite_dvd_index D hD p]
  by_cases hpf : p ∣ (numberFieldOrder D hD).index
  · simp [hpf]
  · simp only [hpf, ↓reduceIte, not_false_eq_true, true_and]
    exact TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_neg_one_iff
      (QuadraticAlgebra.finrank_eq_two _ _) p

/-- **Inert branch `(D / p) = -1` prime ideal structure in `O`**: `(D / p) = -1` iff `p O` is
maximal in `O`, in which case `p O` is invertible and has residue cardinality `p ^ 2`. -/
theorem isMaximal_span_natCast_of_kroneckerSym_eq_neg_one (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (p : ℕ) [Fact p.Prime] :
    let O := numberFieldOrder D hD
    (TauCeti.kroneckerSym D p = -1 ↔ (Ideal.span {(p : O.toSubalgebra)}).IsMaximal) ∧
      (TauCeti.kroneckerSym D p = -1 →
        IsUnit ((Ideal.span {(p : O.toSubalgebra)} : Ideal O.toSubalgebra) :
          FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) ∧
        Nat.card (O.toSubalgebra ⧸ Ideal.span {(p : O.toSubalgebra)}) = p ^ 2) := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  set O := numberFieldOrder D hD
  set M := QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D
  set e : M ≃+* O.toSubalgebra := equivNumberFieldOrder D hD
  have hspan_map : (Ideal.span {(p : M)}).map e = Ideal.span {(p : O.toSubalgebra)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hmax_iff :
      (Ideal.span {(p : O.toSubalgebra)}).IsMaximal ↔ TauCeti.kroneckerSym D p = -1 := by
    rw [← hspan_map, Ideal.isMaximal_map_iff_of_bijective e e.bijective,
      QuadraticAlgebra.isMaximal_span_natCast_iff]
    have hnot := (exists_root_mod_prime_iff_kroneckerSym_ne_neg_one D hD p).not
    rwa [not_exists, not_ne_iff] at hnot
  refine ⟨hmax_iff.symm, fun hkr ↦ ?_⟩
  let _ : (Ideal.span {(p : O.toSubalgebra)}).IsPrime := (hmax_iff.mpr hkr).isPrime
  refine ⟨(O.isUnit_coeIdeal_iff_not_dvd_index_of_natCast_mem hK
      (Ideal.mem_span_singleton_self _)).mpr (((kroneckerSym_eq_neg_one_iff D hD p).mp hkr).1), ?_⟩
  rw [← hspan_map, card_quotient_map_ringEquiv e]
  exact QuadraticAlgebra.card_quotient_span_natCast ((D - D ^ 2) / 4) D p

/-- **Zero branch `(D / p) = 0` dichotomy**: `p ∣ O.index` or (`¬ p ∣ O.index` and `p` ramifies). -/
theorem kroneckerSym_eq_zero_iff_dvd_index_or_ramified (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (p : ℕ) [Fact p.Prime] :
    TauCeti.kroneckerSym D p = 0 ↔
      p ∣ (numberFieldOrder D hD).index ∨
        (¬ p ∣ (numberFieldOrder D hD).index ∧
          p ∈ NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (D : ℚ) 0)) := by
  rw [kroneckerSym_eq_ite_dvd_index D hD p]
  by_cases hpf : p ∣ (numberFieldOrder D hD).index
  · simp [hpf]
  · simp only [hpf, ↓reduceIte, false_or, not_false_eq_true, true_and]
    exact TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_zero_iff
      (QuadraticAlgebra.finrank_eq_two _ _) p

/-- **Regular ramified subcase (`(D / p) = 0` and `¬ p ∣ f`)**: unique prime ideal `P` above `p`,
maximal, invertible, of residue cardinality `p`, satisfying `P ^ 2 = p O`. -/
theorem existsUnique_ramified_prime_of_kroneckerSym_eq_zero (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (p : ℕ) [hp : Fact p.Prime] (hkr : TauCeti.kroneckerSym D p = 0)
    (hnpf : ¬ p ∣ (numberFieldOrder D hD).index) :
    let O := numberFieldOrder D hD
    ∃! P : Ideal O.toSubalgebra, P.IsPrime ∧ (p : O.toSubalgebra) ∈ P ∧
      P.IsMaximal ∧
      IsUnit (P : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) ∧
      Nat.card (O.toSubalgebra ⧸ P) = p ∧
      P ^ 2 = Ideal.span {(p : O.toSubalgebra)} := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  set O := numberFieldOrder D hD
  have hdvd : (p : ℤ) ∣ D := (kroneckerSym_eq_zero_iff_dvd D p).mp hkr
  obtain ⟨r, hr⟩ := (exists_root_mod_prime_iff_kroneckerSym_ne_neg_one D hD p).mpr
    (by rw [hkr]; decide)
  set M := QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D
  set Q : Ideal M := Ideal.span {(p : M), ω - (r : M)}
  have hQeq : Q = Ideal.span {(p : M), ω - ((D - r : ℤ) : M)} :=
    (QuadraticAlgebra.span_natCast_omega_sub_eq_span_natCast_omega_sub_iff hr).mpr
      (by rw [b_sq_add_four_mul_parameter D hD]; exact hdvd)
  have hs : (p : ℤ) ∣ 2 * r - D := by
    convert (QuadraticAlgebra.span_natCast_omega_sub_eq_iff hr).mp hQeq.symm using 1; ring
  set e : M ≃+* O.toSubalgebra := equivNumberFieldOrder D hD
  set P : Ideal O.toSubalgebra := Q.map e
  have hPmax : P.IsMaximal :=
    (Ideal.isMaximal_map_iff_of_bijective e e.bijective).mpr
      (QuadraticAlgebra.isMaximal_span_natCast_omega_sub hr)
  let _ : P.IsPrime := hPmax.isPrime
  have hpP : (p : O.toSubalgebra) ∈ P :=
    (Ideal.mem_map_iff_of_surjective _ e.surjective).mpr
      ⟨p, Ideal.subset_span (by simp), map_natCast e p⟩
  have hu := (O.isUnit_coeIdeal_iff_not_dvd_index_of_natCast_mem hK hpP).mpr hnpf
  have hcard := (card_quotient_map_ringEquiv e Q).trans
    (QuadraticAlgebra.card_quotient_span_natCast_omega_sub hr)
  have hspan_map : (Ideal.span {(p : M)}).map e = Ideal.span {(p : O.toSubalgebra)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hPsq : P ^ 2 = Ideal.span {(p : O.toSubalgebra)} := by
    rcases span_omega_sub_sq_eq_or_le hr hs with hQsq | hQle
    · exact (Ideal.map_pow e Q 2).symm.trans ((congrArg (Ideal.map e) hQsq).trans hspan_map)
    · exfalso
      have hPle : P ^ 2 ≤ Ideal.span {(p : O.toSubalgebra)} * P := by
        have hm := Ideal.map_mono (f := e) hQle
        rwa [Ideal.map_pow, Ideal.map_mul, hspan_map] at hm
      have hm := Ideal.map_mono (f := e.symm) (le_of_sq_le_mul_of_isUnit hu hPle)
      rw [← hspan_map] at hm
      simp only [P, Ideal.map_symm, Ideal.comap_map_of_bijective _ e.bijective] at hm
      have hω : ω - (r : M) ∈ Ideal.span {(p : M)} := hm (Ideal.subset_span (by simp))
      have h1 := (QuadraticAlgebra.mem_span_natCast_iff.mp hω).2
      exact hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa [M] using h1))
  refine ⟨P, ⟨inferInstance, hpP, hPmax, hu, hcard, hPsq⟩, ?_⟩
  rintro P' ⟨_, hpP', _⟩
  let _ : (P'.map e.symm).IsPrime := Ideal.map_isPrime_of_equiv e.symm
  have hpQ' : (p : M) ∈ P'.map e.symm :=
    (Ideal.mem_map_iff_of_surjective _ e.symm.surjective).mpr ⟨p, hpP', map_natCast e.symm p⟩
  have hQ'eq : P'.map e.symm = Q :=
    (QuadraticAlgebra.eq_or_eq_of_natCast_mem hr hpQ').elim id fun h2 ↦ h2.trans hQeq.symm
  have hm := congrArg (Ideal.map e) hQ'eq
  simpa [P, Ideal.map_comap_of_surjective _ e.surjective] using hm

/-- **Singular subcase (`p ∣ f`, hence `(D / p) = 0`)**: unique prime ideal `P` above `p`, maximal
of residue cardinality `p`, singular, non-invertible, satisfying `P ^ 2 ≠ p O`. -/
theorem existsUnique_singular_prime_of_dvd_index (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)
    [Fact (¬ IsSquare D)] (p : ℕ) [Fact p.Prime] (hpf : p ∣ (numberFieldOrder D hD).index) :
    let O := numberFieldOrder D hD
    ∃! P : Ideal O.toSubalgebra, P.IsPrime ∧ (p : O.toSubalgebra) ∈ P ∧
      P.IsMaximal ∧
      O.IsSingularPrime P ∧
      ¬ IsUnit (P : FractionalIdeal O.toSubalgebra⁰ (QuadraticAlgebra ℚ (D : ℚ) 0)) ∧
      Nat.card (O.toSubalgebra ⧸ P) = p ∧
      P ^ 2 ≠ Ideal.span {(p : O.toSubalgebra)} := by
  set K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  set O := numberFieldOrder D hD
  set e : O.toSubalgebra ≃+* (intAddMulOrder K O.index).toSubalgebra :=
    (Subalgebra.equivOfEq _ _
      (congrArg NumberFieldOrder.toSubalgebra
        (NumberFieldOrder.eq_intAddMulOrder_index hK O))).toRingEquiv
  set S := singularPrime K O.index p
  set P : Ideal O.toSubalgebra := S.map e.symm
  have hPmax : P.IsMaximal :=
    (Ideal.isMaximal_map_iff_of_bijective e.symm e.symm.bijective).mpr
      (NumberFieldOrder.isMaximal_singularPrime hK hpf)
  let _ : P.IsPrime := hPmax.isPrime
  have hleS : Ideal.span {(p : (intAddMulOrder K O.index).toSubalgebra)} ≤ S := by
    dsimp only [S]; rw [NumberFieldOrder.singularPrime_def]; exact le_sup_left
  have hpP : (p : O.toSubalgebra) ∈ P :=
    (Ideal.mem_map_iff_of_surjective _ e.symm.surjective).mpr
      ⟨p, hleS (Ideal.mem_span_singleton_self _), map_natCast e.symm p⟩
  have hP0 : P ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective e.symm.injective).not.mpr
    NumberFieldOrder.singularPrime_ne_bot
  have hnu : ¬ IsUnit (P : FractionalIdeal O.toSubalgebra⁰ K) := by
    rw [O.isUnit_coeIdeal_iff_not_dvd_index_of_natCast_mem hK hpP]; exact not_not.mpr hpf
  have hPsing : O.IsSingularPrime P :=
    (O.isRegularPrime_or_isSingularPrime hP0).resolve_left fun hreg ↦
      hnu (O.isUnit_coeIdeal_of_sup_conductorContraction_eq_top hP0
        (O.isRegularPrime_iff.mp hreg).2.2)
  have hcard := (card_quotient_map_ringEquiv e.symm S).trans
    (NumberFieldOrder.card_quotient_singularPrime hK hpf)
  have hPsq : P ^ 2 ≠ Ideal.span {(p : O.toSubalgebra)} := fun heq ↦ by
    apply NumberFieldOrder.singularPrime_sq_ne_span hK hpf
    have hm := congrArg (Ideal.map e) heq
    simpa [P, Ideal.map_pow, Ideal.map_span, Ideal.map_comap_of_surjective _ e.surjective] using hm
  refine ⟨P, ⟨inferInstance, hpP, hPmax, hPsing, hnu, hcard, hPsq⟩, ?_⟩
  rintro P' ⟨_, hpP', _⟩
  let _ : (P'.map e).IsPrime := Ideal.map_isPrime_of_equiv e
  have hpP'e : (p : (intAddMulOrder K O.index).toSubalgebra) ∈ P'.map e :=
    (Ideal.mem_map_iff_of_surjective _ e.surjective).mpr ⟨p, hpP', map_natCast e p⟩
  have heqS : P'.map e = S :=
    (NumberFieldOrder.isPrime_and_natCast_mem_iff_eq_singularPrime hK hpf).mp ⟨inferInstance, hpP'e⟩
  have hm := congrArg (Ideal.map e.symm) heqS
  simpa [P, Ideal.comap_map_of_bijective _ e.bijective] using hm

end KroneckerTrichotomy

section NonVacuityWitnesses

/-- Active witness: `ℤ[2i]` (`D = -16`) admits a regular prime ideal (namely `(3)`). -/
theorem exists_isRegularPrime :
    ∃ P : Ideal (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).toSubalgebra,
      (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).IsRegularPrime P := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  set O := numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))
  have hkr : TauCeti.kroneckerSym (-(16 : ℕ)) ((3 : ℕ) : ℤ) = -1 := by
    rw [TauCeti.kroneckerSym_eq_legendreSym _ 3 (by decide)]
    exact (legendreSym.eq_neg_one_iff 3).mpr (by decide)
  obtain ⟨hmax_iff, hunit_card⟩ :=
    isMaximal_span_natCast_of_kroneckerSym_eq_neg_one (-(16 : ℕ)) (Or.inl (by decide)) 3
  let _ : (Ideal.span {((3 : ℕ) : O.toSubalgebra)}).IsPrime := (hmax_iff.mp hkr).isPrime
  have hP0 : (Ideal.span {((3 : ℕ) : O.toSubalgebra)}) ≠ ⊥ := fun h0 ↦ absurd
    (Nat.cast_eq_zero.mp (Ideal.mem_bot.mp (h0 ▸ Ideal.mem_span_singleton_self _))) (by decide)
  exact ⟨_, (O.isUnit_coeIdeal_iff_isRegularPrime_of_finrank_eq_two
    (QuadraticAlgebra.finrank_eq_two _ _) hP0).mp (hunit_card hkr).1⟩

/-- Non-tautology witness: `ℤ[2i]` has a nonzero prime ideal that is not singular. -/
theorem exists_not_isSingularPrime :
    ∃ P : Ideal (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).toSubalgebra,
      P ≠ ⊥ ∧ P.IsPrime ∧
        ¬ (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).IsSingularPrime P := by
  obtain ⟨P, hP⟩ := exists_isRegularPrime
  have hP' := (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).isRegularPrime_iff.mp hP
  exact ⟨P, hP'.1, hP'.2.1, fun hs ↦
    (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).not_isRegularPrime_and_isSingularPrime P
      ⟨hP, hs⟩⟩

/-- Active witness: `ℤ[2i]` (`D = -16`) admits a singular prime ideal above `2`. -/
theorem exists_isSingularPrime :
    ∃ P : Ideal (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).toSubalgebra,
      (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).IsSingularPrime P := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set O := numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))
  have h2dvd : 2 ∣ O.index := by
    by_contra hndvd
    have hnot_fund : ¬ Int.IsFundamentalDiscr (-(16 : ℕ) : ℤ) := fun hf ↦
      (Int.isFundamentalDiscr_iff_forall_prime.mp hf).2 2 Nat.prime_two
        ⟨-4, by norm_num, Or.inl (by decide)⟩
    have hne1 : O.index ≠ 1 := mt O.index_eq_one_iff.mp
      (mt (numberFieldOrder_eq_maximal_iff (-(16 : ℕ)) _).mp hnot_fund)
    obtain ⟨q, hq, hqi⟩ := Nat.ne_one_iff_exists_prime_dvd.mp hne1
    have hdisc : (-16 : ℤ) = (O.index : ℤ) ^ 2 *
        NumberField.discr (QuadraticAlgebra ℚ ((-(16 : ℕ) : ℤ) : ℚ) 0) := by
      simpa using (numberFieldOrder_discr (-(16 : ℕ)) _).symm.trans O.discr_eq_index_sq_mul
    have hq16 : (q : ℤ) ∣ 16 := by
      obtain ⟨k, hk⟩ := hqi
      refine ⟨-(k : ℤ) * (q : ℤ) * (k : ℤ) *
        NumberField.discr (QuadraticAlgebra ℚ ((-(16 : ℕ) : ℤ) : ℚ) 0), ?_⟩
      rw [hk, Nat.cast_mul] at hdisc
      linear_combination -hdisc
    have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow
      (by simpa using Int.natCast_dvd_natCast.mp hq16 : q ∣ 2 ^ 4)
    exact hndvd (((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2) ▸ hqi)
  obtain ⟨P, ⟨_, _, _, hsing, -⟩, -⟩ :=
    existsUnique_singular_prime_of_dvd_index (-(16 : ℕ)) (Or.inl (by decide)) 2 h2dvd
  exact ⟨P, hsing⟩

/-- Non-tautology witness: `ℤ[2i]` has a nonzero prime ideal that is not regular. -/
theorem exists_not_isRegularPrime :
    ∃ P : Ideal (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).toSubalgebra,
      P ≠ ⊥ ∧ P.IsPrime ∧
        ¬ (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).IsRegularPrime P := by
  obtain ⟨P, hP⟩ := exists_isSingularPrime
  have hP' := (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).isSingularPrime_iff.mp hP
  exact ⟨P, hP'.1, hP'.2.1, fun hr ↦
    (numberFieldOrder (-(16 : ℕ)) (Or.inl (by decide))).not_isRegularPrime_and_isSingularPrime P
      ⟨hr, hP⟩⟩

end NonVacuityWitnesses

end TauCeti.QuadraticOrder
