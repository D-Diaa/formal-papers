module

public import PaperLib.RingTheory.Derivation.HigherDerivation
public import PaperLib.RingTheory.Etale.Infinitesimal
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.PowerSeries.HasseDeriv.Basic

import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Higher Derivations on Étale Algebras and Monogenic Extensions

This module develops Taylor-series morphisms for Hasse--Schmidt higher derivations, idempotent
annihilation, and unique extension and iterativity persistence along formally étale and separable
monogenic extensions.

1. **Power-series Taylor morphisms (`Algebra.HigherDerivation.taylorAlgHom`,
   `Algebra.HigherDerivation.comulSeriesAlgHom`)**: bijection between `HigherDerivation R A` and
   `A →ₐ[R] PowerSeries A`, identifying normalization with `constantCoeff ∘ Φ = id` and iterativity
   with coassociativity against `comulSeriesAlgHom`.
2. **Idempotent vanishing and prime-power carry laws**: for any normalized `D`, `D n e = 0` for
   all `n > 0` whenever `e * e = e`, and in prime characteristic `p`, `D i (a ^ p ^ e) = 0` for
   `0 < i < p ^ e` while Kummer's carry congruence yields truncated iterativity modulo `p ^ e`.
3. **Unique extension along formally étale extensions**: lifting across nilpotent truncations
   `(PowerSeries B) ⧸ (X ^ n)` extends every normalized higher derivation uniquely to a formally
   étale algebra preserving iterativity and intertwining homomorphisms.
4. **Explicit Newton extension on `AdjoinRoot`**: constructive Newton lifting gives the concrete
   recursion for `AdjoinRoot G` when `G'` is invertible modulo `G`, together with uniqueness and
   preservation of iterativity.

## Main declarations

* `Algebra.HigherDerivation.taylorAlgHom`, `Algebra.HigherDerivation.ofPowerSeriesAlgHom`,
  `Algebra.HigherDerivation.comulSeriesAlgHom`,
  `Algebra.HigherDerivation.isIterative_ofPowerSeriesAlgHom_iff`
* `Algebra.HigherDerivation.IsNormalized.apply_eq_zero_of_isIdempotentElem`,
  `Algebra.HigherDerivation.IsNormalized.apply_isIdempotentElem_mul`,
  `Algebra.HigherDerivation.IsNormalized.apply_pow_char_pow_eq_zero`,
  `Algebra.HigherDerivation.IsTruncatedIterative`,
  `Algebra.HigherDerivation.IsIterative.isTruncatedIterative_prime_pow`
* `Algebra.HigherDerivation.intertwine_of_formallyUnramified`,
  `Algebra.HigherDerivation.eq_of_formallyUnramified`,
  `Algebra.HigherDerivation.extendOfFormallyEtale`,
  `Algebra.HigherDerivation.extendOfFormallyEtale_algebraMap`,
  `Algebra.HigherDerivation.eq_extendOfFormallyEtale`,
  `Algebra.HigherDerivation.IsIterative.extendOfFormallyEtale`
* `Algebra.HigherDerivation.extendAdjoinRoot`,
  `Algebra.HigherDerivation.extendAdjoinRoot_succ_root`,
  `Algebra.HigherDerivation.eq_extendAdjoinRoot`,
  `Algebra.HigherDerivation.IsIterative.extendAdjoinRoot`
-/

public section

open scoped Polynomial

namespace Algebra
namespace HigherDerivation

/-! ### 1. Power-Series Taylor Homomorphism and Comultiplication -/

section TaylorSeries

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- The Taylor series `R`-algebra homomorphism `A →ₐ[R] PowerSeries A` sending `a` to
`∑ n, D n a * X ^ n`. -/
@[expose] noncomputable def taylorAlgHom (D : HigherDerivation R A) : A →ₐ[R] PowerSeries A where
  toFun a := PowerSeries.mk fun n ↦ D n a
  map_one' := by ext n; simp [PowerSeries.coeff_one, D.apply_one]
  map_mul' a b := by
    ext n
    simp [PowerSeries.coeff_mul, D.apply_mul]
  map_zero' := by ext n; simp
  map_add' a b := by ext n; simp
  commutes' r := by
    ext n
    simp [D.apply_algebraMap, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]

theorem taylorAlgHom_def (D : HigherDerivation R A) (a : A) :
    D.taylorAlgHom a = PowerSeries.mk fun n ↦ D n a := rfl

@[simp, grind =] theorem coeff_taylorAlgHom (D : HigherDerivation R A) (n : ℕ) (a : A) :
    PowerSeries.coeff n (D.taylorAlgHom a) = D n a := by
  simp [taylorAlgHom_def]

@[simp, grind =] theorem constantCoeff_taylorAlgHom (D : HigherDerivation R A) (a : A) :
    PowerSeries.constantCoeff (D.taylorAlgHom a) = D 0 a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylorAlgHom]

/-- `D` is normalized iff `constantCoeff.comp D.taylorAlgHom = id`. -/
theorem isNormalized_iff_constantCoeff_comp_taylorAlgHom (D : HigherDerivation R A) :
    D.IsNormalized ↔ PowerSeries.constantCoeff.comp D.taylorAlgHom.toRingHom = RingHom.id A := by
  rw [isNormalized_iff, LinearMap.ext_iff, RingHom.ext_iff]
  exact forall_congr' fun a ↦ by simp

/-- Construct a `HigherDerivation R A` from an `R`-algebra homomorphism `Φ : A →ₐ[R] PowerSeries A`
by extracting `n ↦ coeff n ∘ Φ`. -/
@[expose] noncomputable def ofPowerSeriesAlgHom (Φ : A →ₐ[R] PowerSeries A) :
    HigherDerivation R A where
  toFun n :=
    { toFun := fun a ↦ PowerSeries.coeff n (Φ a)
      map_add' := fun a b ↦ by simp
      map_smul' := fun r a ↦ by simp [Algebra.smul_def, PowerSeries.algebraMap_apply] }
  map_one' n := by simp [PowerSeries.coeff_one]
  leibniz' n a b := by
    simp [map_mul, PowerSeries.coeff_mul]

theorem ofPowerSeriesAlgHom_def (Φ : A →ₐ[R] PowerSeries A) (n : ℕ) :
    ofPowerSeriesAlgHom Φ n =
      ((PowerSeries.coeff n).restrictScalars R).comp Φ.toLinearMap := by
  ext a; rfl

@[simp, grind =] theorem ofPowerSeriesAlgHom_apply (Φ : A →ₐ[R] PowerSeries A) (n : ℕ) (a : A) :
    ofPowerSeriesAlgHom Φ n a = PowerSeries.coeff n (Φ a) := rfl

@[simp, grind =] theorem ofPowerSeriesAlgHom_taylorAlgHom (D : HigherDerivation R A) :
    ofPowerSeriesAlgHom D.taylorAlgHom = D := by
  ext n a; simp

@[simp, grind =] theorem taylorAlgHom_ofPowerSeriesAlgHom (Φ : A →ₐ[R] PowerSeries A) :
    (ofPowerSeriesAlgHom Φ).taylorAlgHom = Φ := by
  ext a n; simp

/-- `ofPowerSeriesAlgHom Φ` is normalized iff `constantCoeff ∘ Φ = RingHom.id A`. -/
theorem isNormalized_ofPowerSeriesAlgHom_iff (Φ : A →ₐ[R] PowerSeries A) :
    (ofPowerSeriesAlgHom Φ).IsNormalized ↔
      PowerSeries.constantCoeff.comp Φ.toRingHom = RingHom.id A := by
  rw [isNormalized_iff_constantCoeff_comp_taylorAlgHom, taylorAlgHom_ofPowerSeriesAlgHom]

/-- If `∀ a, PowerSeries.constantCoeff (Φ a) = a`, then `ofPowerSeriesAlgHom Φ` is normalized. -/
theorem isNormalized_ofPowerSeriesAlgHom (Φ : A →ₐ[R] PowerSeries A)
    (h0 : ∀ a : A, PowerSeries.constantCoeff (Φ a) = a) :
    (ofPowerSeriesAlgHom Φ).IsNormalized :=
  (isNormalized_ofPowerSeriesAlgHom_iff Φ).mpr (RingHom.ext h0)

/-- Intertwining between two higher derivations along a ring homomorphism `f : A →+* B` holds iff
`(PowerSeries.map f).comp D_A.taylorAlgHom = D_B.taylorAlgHom.comp f`. -/
theorem intertwine_iff_map_comp_taylorAlgHom {B : Type*} [CommSemiring B] [Algebra R B]
    (D_A : HigherDerivation R A) (D_B : HigherDerivation R B) (f : A →+* B) :
    (∀ n a, f (D_A n a) = D_B n (f a)) ↔
      (PowerSeries.map f).comp D_A.taylorAlgHom.toRingHom =
        D_B.taylorAlgHom.toRingHom.comp f := by
  simp only [RingHom.ext_iff, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    PowerSeries.ext_iff, PowerSeries.coeff_map, coeff_taylorAlgHom]
  exact ⟨fun h a n ↦ h n a, fun h n a ↦ h a n⟩

/-- The formal power-series comultiplication `PowerSeries A →ₐ[R] PowerSeries (PowerSeries A)`
sending `f(Z)` to `∑ j, (PowerSeries.hasseDeriv j f) * W ^ j`. -/
@[expose] noncomputable def comulSeriesAlgHom :
    PowerSeries A →ₐ[R] PowerSeries (PowerSeries A) where
  toFun f := PowerSeries.mk fun j ↦ PowerSeries.hasseDeriv j f
  map_one' := by
    ext j
    rcases j with _ | j
    · simp [PowerSeries.coeff_one]
    · simp
  map_mul' f g := by
    ext j
    simp [PowerSeries.hasseDeriv_mul, PowerSeries.coeff_mul]
  map_zero' := by ext j; simp
  map_add' f g := by ext j; simp
  commutes' r := by
    ext j
    rcases j with _ | j
    · simp [PowerSeries.algebraMap_apply]
    · simp [PowerSeries.algebraMap_apply, PowerSeries.hasseDeriv_C]

theorem comulSeriesAlgHom_def (f : PowerSeries A) :
    comulSeriesAlgHom (R := R) f = PowerSeries.mk fun j ↦ PowerSeries.hasseDeriv j f := rfl

@[simp, grind =] theorem coeff_comulSeriesAlgHom (f : PowerSeries A) (j : ℕ) :
    PowerSeries.coeff j (comulSeriesAlgHom (R := R) f) = PowerSeries.hasseDeriv j f := by
  simp [comulSeriesAlgHom_def]

/-- Iterated coefficient formula for `comulSeriesAlgHom`: the `(j, i)`-coefficient of
`comulSeriesAlgHom f` equals `(i + j).choose i • f.coeff (i + j)`. -/
theorem coeff_coeff_comulSeriesAlgHom (f : PowerSeries A) (j i : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (comulSeriesAlgHom (R := R) f)) =
      (i + j).choose i • PowerSeries.coeff (i + j) f := by
  rw [coeff_comulSeriesAlgHom, PowerSeries.coeff_hasseDeriv, Nat.choose_symm_add, nsmul_eq_mul]

/-- `ofPowerSeriesAlgHom Φ` is iterative iff
`(PowerSeries.map Φ.toRingHom).comp Φ.toRingHom = comulSeriesAlgHom.toRingHom.comp Φ.toRingHom`. -/
theorem isIterative_ofPowerSeriesAlgHom_iff (Φ : A →ₐ[R] PowerSeries A) :
    (ofPowerSeriesAlgHom Φ).IsIterative ↔
      (PowerSeries.map Φ.toRingHom).comp Φ.toRingHom =
        (comulSeriesAlgHom (R := R) (A := A)).toRingHom.comp Φ.toRingHom := by
  rw [isIterative_iff]
  refine ⟨fun h ↦ RingHom.ext fun a ↦ PowerSeries.ext fun j ↦ PowerSeries.ext fun i ↦ ?_,
    fun h i j a ↦ ?_⟩
  · change PowerSeries.coeff i (PowerSeries.coeff j (PowerSeries.map Φ.toRingHom (Φ a))) =
      PowerSeries.coeff i (PowerSeries.coeff j (comulSeriesAlgHom (R := R) (Φ a)))
    rw [PowerSeries.coeff_map, coeff_coeff_comulSeriesAlgHom]
    exact h i j a
  · have hc := congr_arg
      (fun s : PowerSeries (PowerSeries A) ↦ PowerSeries.coeff i (PowerSeries.coeff j s))
      (RingHom.congr_fun h a)
    change PowerSeries.coeff i (PowerSeries.coeff j (PowerSeries.map Φ.toRingHom (Φ a))) =
      PowerSeries.coeff i (PowerSeries.coeff j (comulSeriesAlgHom (R := R) (Φ a))) at hc
    rw [PowerSeries.coeff_map, coeff_coeff_comulSeriesAlgHom] at hc
    exact hc

end TaylorSeries

/-! ### 2. Idempotent Vanishing and Characteristic-`p` Carry Identities -/

section IdempotentAndCharP

/-- For any normalized higher derivation `D` on a commutative ring `A` and any idempotent `e : A`,
all positive components `D n e` (`n > 0`) vanish. -/
theorem IsNormalized.apply_eq_zero_of_isIdempotentElem {R A : Type*} [CommSemiring R]
    [CommRing A] [Algebra R A] {D : HigherDerivation R A} (hN : D.IsNormalized) {e : A}
    (he : IsIdempotentElem e) : ∀ {n : ℕ}, 0 < n → D n e = 0 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hmul := D.apply_mul_eq_sum_range n e e
    rw [he.eq] at hmul
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hmul
    have hmid : ∑ i ∈ Finset.range m, D (i + 1) e * D (m + 1 - (i + 1)) e = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [ih (i + 1) (by omega) (Nat.succ_pos i), zero_mul]
    simp only [Nat.sub_zero, Nat.sub_self, hN.apply_zero, hmid] at hmul
    have hinv : (1 - 2 * e) * (1 - 2 * e) = 1 := by
      calc (1 - 2 * e) * (1 - 2 * e) = 1 - 4 * e + 4 * (e * e) := by ring
        _ = 1 - 4 * e + 4 * e := by rw [he.eq]
        _ = 1 := by ring
    have hkill : (1 - 2 * e) * D (m + 1) e = 0 := by
      linear_combination hmul
    calc D (m + 1) e = (1 - 2 * e) * ((1 - 2 * e) * D (m + 1) e) := by
          rw [← mul_assoc, hinv, one_mul]
      _ = 0 := by rw [hkill, mul_zero]

/-- Successor form of idempotent annihilation for normalized higher derivations. -/
theorem IsNormalized.apply_succ_eq_zero_of_isIdempotentElem {R A : Type*} [CommSemiring R]
    [CommRing A] [Algebra R A] {D : HigherDerivation R A} (hN : D.IsNormalized) {e : A}
    (he : IsIdempotentElem e) (n : ℕ) : D (n + 1) e = 0 :=
  hN.apply_eq_zero_of_isIdempotentElem he (Nat.succ_pos n)

/-- Every normalized higher derivation on a commutative ring commutes with multiplication by any
idempotent `e`. -/
theorem IsNormalized.apply_isIdempotentElem_mul {R A : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] {D : HigherDerivation R A} (hN : D.IsNormalized) {e : A}
    (he : IsIdempotentElem e) (n : ℕ) (a : A) : D n (e * a) = e * D n a := by
  rw [D.apply_mul_eq_sum_range, Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range n, D (i + 1) e * D (n - (i + 1)) a = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [hN.apply_succ_eq_zero_of_isIdempotentElem he, zero_mul]
  simp [htail, hN.apply_zero]

/-- In prime characteristic `p`, any normalized higher derivation `D` satisfies
`D i (a ^ p ^ e) = 0` for all `0 < i < p ^ e`. -/
theorem IsNormalized.apply_pow_char_pow_eq_zero {R A : Type*} [CommSemiring R] [CommRing A]
    [Algebra R A] {D : HigherDerivation R A} (hN : D.IsNormalized) {p : ℕ} [Fact p.Prime]
    [CharP A p] (a : A) (e : ℕ) {i : ℕ} (hi0 : 0 < i) (hiq : i < p ^ e) :
    D i (a ^ p ^ e) = 0 := by
  let g : PowerSeries A := PowerSeries.mk fun k ↦ D (k + 1) a
  have hsplit : D.taylorAlgHom a = PowerSeries.C a + PowerSeries.X * g := by
    ext n
    rcases n with _ | n
    · simp [hN.apply_zero]
    · simp [g, PowerSeries.coeff_succ_X_mul]
  have hchar : CharP (PowerSeries A) p := ⟨fun n ↦ by
    rw [← map_natCast PowerSeries.C, PowerSeries.ext_iff]
    refine ⟨fun h ↦ (CharP.cast_eq_zero_iff A p n).mp ?_,
      fun h ↦ fun k ↦ by simp [(CharP.cast_eq_zero_iff A p n).mpr h]⟩
    simpa [PowerSeries.coeff_C] using h 0⟩
  have hpow : D.taylorAlgHom (a ^ p ^ e) =
      PowerSeries.C (a ^ p ^ e) + PowerSeries.X ^ p ^ e * g ^ p ^ e := by
    rw [map_pow, hsplit, add_pow_char_pow, ← map_pow, mul_pow]
  have hc := congr_arg (PowerSeries.coeff i) hpow
  rw [coeff_taylorAlgHom, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul'] at hc
  simpa [hi0.ne', not_le_of_gt hiq] using hc

/-- Kummer carry divisibility: if `p` is prime and `n, i < p ^ e` satisfy `p ^ e ≤ n + i`, then
`p ∣ (n + i).choose i`. -/
theorem nat_dvd_choose_add_of_lt_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ {e n i : ℕ}, n < p ^ e → i < p ^ e → p ^ e ≤ n + i → p ∣ (n + i).choose i
  | 0, n, i, hn, hi, hsum => by simp at hn hi hsum; omega
  | e + 1, n, i, hn, hi, hsum => by
    let _ : Fact p.Prime := ⟨hp⟩
    have hmod : (n + i).choose i ≡ ((n + i) % p).choose (i % p) *
        ((n + i) / p).choose (i / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    by_cases hcarry : p ≤ n % p + i % p
    · have hmod_lt : (n + i) % p < i % p := by
        have hnp : n % p < p := Nat.mod_lt n hp.pos
        have hip : i % p < p := Nat.mod_lt i hp.pos
        rw [Nat.add_mod]
        have heq : (n % p + i % p) % p = n % p + i % p - p := by
          rw [Nat.mod_eq_sub_mod hcarry, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [Nat.choose_eq_zero_of_lt hmod_lt, zero_mul] at hmod
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
    · have hnd : n / p < p ^ e := by
        rw [pow_succ'] at hn
        exact Nat.div_lt_of_lt_mul hn
      have hid : i / p < p ^ e := by
        rw [pow_succ'] at hi
        exact Nat.div_lt_of_lt_mul hi
      have hdiv : (n + i) / p = n / p + i / p := by
        have h1 : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        have h2 : i = p * (i / p) + i % p := (Nat.div_add_mod i p).symm
        calc (n + i) / p = (p * (n / p + i / p) + (n % p + i % p)) / p := by
              congr 1; rw [Nat.mul_add]; omega
          _ = n / p + i / p + (n % p + i % p) / p := by
              rw [Nat.mul_add_div hp.pos]
          _ = n / p + i / p := by
              rw [Nat.div_eq_of_lt (not_le.mp hcarry), add_zero]
      have hge : p ^ e ≤ n / p + i / p := by
        rw [pow_succ'] at hsum
        have h1 := Nat.div_add_mod n p
        have h2 := Nat.div_add_mod i p
        have hc : n % p + i % p < p := not_le.mp hcarry
        have : p * (n / p + i / p) + (n % p + i % p) = n + i := by
          rw [Nat.mul_add]; omega
        nlinarith
      have hih := nat_dvd_choose_add_of_lt_prime_pow hp hnd hid hge
      rw [hdiv] at hmod
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mpr (dvd_mul_of_dvd_right hih _)

/-- Truncated iterativity up to order `q`: `D i (D j a) = (i + j).choose i • D (i + j) a` when
`i + j < q`, and `0` when `i < q`, `j < q`, and `q ≤ i + j`. -/
@[expose] def IsTruncatedIterative {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : HigherDerivation R A) (q : ℕ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i < q → j < q → ∀ a : A,
    D i (D j a) = if i + j < q then (i + j).choose i • D (i + j) a else 0

@[simp, grind =] theorem isTruncatedIterative_iff {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (D : HigherDerivation R A) (q : ℕ) :
    D.IsTruncatedIterative q ↔
      ∀ ⦃i j : ℕ⦄, i < q → j < q → ∀ a : A,
        D i (D j a) = if i + j < q then (i + j).choose i • D (i + j) a else 0 := Iff.rfl

/-- In prime characteristic `p`, any iterative higher derivation satisfies
`IsTruncatedIterative (p ^ e)` for every `e : ℕ`. -/
theorem IsIterative.isTruncatedIterative_prime_pow {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] {D : HigherDerivation R A} (hIt : D.IsIterative) {p : ℕ} [Fact p.Prime]
    [CharP A p] (e : ℕ) : D.IsTruncatedIterative (p ^ e) := by
  intro i j hi hj a
  rw [hIt i j a]
  split_ifs with hsum
  · rfl
  · obtain ⟨k, hk⟩ := nat_dvd_choose_add_of_lt_prime_pow (Fact.out : p.Prime) hi hj (not_lt.mp hsum)
    rw [Nat.choose_symm_add, ← Nat.cast_smul_eq_nsmul A, hk, Nat.cast_mul, CharP.cast_eq_zero,
      zero_mul, zero_smul]

end IdempotentAndCharP

/-! ### 3. Unique Extension along Formally Étale Algebras -/

section FormallyEtaleExtension

variable {R : Type*} [CommRing R]

private structure TaylorRing (S : Type*) where
  val : S

private def TaylorRing.equiv (S : Type*) : TaylorRing S ≃ S :=
  ⟨TaylorRing.val, TaylorRing.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instCommRingTaylorRing (S : Type*) [CommRing S] : CommRing (TaylorRing S) :=
  (TaylorRing.equiv S).commRing

private noncomputable def TaylorRing.ringEquiv (S : Type*) [CommRing S] :
    TaylorRing S ≃+* S :=
  Equiv.ringEquiv (TaylorRing.equiv S)

private lemma ideal_mk_out {S : Type*} [CommRing S] (I : Ideal S) (q : S ⧸ I) :
    Ideal.Quotient.mk I (Quotient.out q) = q :=
  Quotient.out_eq' q

private lemma taylorRing_ker_isNilpotent {Q₂ Q₁ : Type*} [CommRing Q₂] [CommRing Q₁]
    (π₀ : Q₂ →+* Q₁) (hsq : (RingHom.ker π₀) ^ 2 = 0) :
    IsNilpotent (RingHom.ker
      ((TaylorRing.ringEquiv Q₁).symm.toRingHom.comp
        (π₀.comp (TaylorRing.ringEquiv Q₂).toRingHom))) := by
  let e₁ := TaylorRing.ringEquiv Q₁
  let e₂ := TaylorRing.ringEquiv Q₂
  refine ⟨2, ?_⟩
  rw [sq, Ideal.zero_eq_bot, eq_bot_iff]
  intro x hx
  refine Submodule.mul_induction_on hx ?_ (fun _ _ hx hy ↦ Ideal.add_mem _ hx hy)
  intro a ha b hb
  have ha0 : e₂ a ∈ RingHom.ker π₀ := by
    simpa [RingHom.mem_ker, e₁.symm.injective.eq_iff] using ha
  have hb0 : e₂ b ∈ RingHom.ker π₀ := by
    simpa [RingHom.mem_ker, e₁.symm.injective.eq_iff] using hb
  have hmem : e₂ a * e₂ b ∈ (RingHom.ker π₀) ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul ha0 hb0
  rw [hsq, Ideal.zero_eq_bot, Ideal.mem_bot, ← map_mul] at hmem
  exact Ideal.mem_bot.mpr (e₂.injective (hmem.trans (map_zero e₂).symm))

private lemma powerSeries_X_pow_succ_ker_sq (S : Type*) [CommRing S] (n : ℕ) :
    (RingHom.ker (Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.mpr
        (pow_dvd_pow (PowerSeries.X : PowerSeries S) (Nat.le_succ (n + 1)))))) ^ 2 = 0 := by
  rw [sq, Ideal.zero_eq_bot, eq_bot_iff]
  intro x hx
  refine Submodule.mul_induction_on hx ?_ (fun _ _ hx hy ↦ Ideal.add_mem _ hx hy)
  intro a ha b hb
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at ha hb
  rcases ha with ⟨u, hu⟩
  rcases hb with ⟨v, hv⟩
  change (Ideal.Quotient.mk _ _ * Ideal.Quotient.mk _ _) ∈ (⊥ : Ideal _)
  rw [← map_mul, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  refine ⟨u * v * PowerSeries.X ^ n, ?_⟩
  rw [hu, hv, Nat.succ_eq_add_one]
  calc
    PowerSeries.X ^ (n + 1) * u * (PowerSeries.X ^ (n + 1) * v)
      = PowerSeries.X ^ ((n + 1) + (n + 1)) * (u * v) := by rw [pow_add]; ring
    _ = PowerSeries.X ^ (n + 1 + 1 + n) * (u * v) := by
          rw [show (n + 1) + (n + 1) = n + 1 + 1 + n by omega]
    _ = PowerSeries.X ^ (n + 1 + 1) * (u * v * PowerSeries.X ^ n) := by rw [pow_add]; ring

private lemma ideal_pow_succ_ker_sq {S : Type*} [CommRing S] (M : Ideal S) (n : ℕ) :
    (RingHom.ker (Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := M) (Nat.le_succ (n + 1))))) ^ 2 = 0 := by
  rw [sq, Ideal.zero_eq_bot, eq_bot_iff]
  intro x hx
  refine Submodule.mul_induction_on hx ?_ (fun _ _ hx hy ↦ Ideal.add_mem _ hx hy)
  intro a ha b hb
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
  simp only [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at ha hb
  have hmul : a₀ * b₀ ∈ M ^ (n + 2) :=
    Ideal.pow_le_pow_right (by omega : n + 2 ≤ (n + 1) + (n + 1))
      (pow_add M (n + 1) (n + 1) ▸ Ideal.mul_mem_mul ha hb)
  change (Ideal.Quotient.mk _ a₀ * Ideal.Quotient.mk _ b₀) ∈ (⊥ : Ideal _)
  rw [← map_mul, Ideal.mem_bot]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmul

/-- Uniqueness and homomorphism intertwining along a formally unramified extension `B / A`:
if `B` is formally unramified over `A`, any two normalized higher derivations `D_B` on `B` and
`D_C` on `C` extending `D_A` (in the sense that `ψ ∘ D_B` and `D_C ∘ ψ` agree on `A`) satisfy
`ψ (D_B n b) = D_C n (ψ b)` for all `n` and `b`. -/
theorem intertwine_of_formallyUnramified {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra R B] [Algebra R C] [Algebra.FormallyUnramified A B]
    (ψ : B →ₐ[R] C) (D_B : HigherDerivation R B) (D_C : HigherDerivation R C)
    (hNB : D_B.IsNormalized) (hNC : D_C.IsNormalized)
    (hA : ∀ n (a : A), ψ (D_B n (algebraMap A B a)) = D_C n (ψ (algebraMap A B a))) :
    ∀ n (b : B), ψ (D_B n b) = D_C n (ψ b) := by
  let Φ₁ : B →+* PowerSeries C :=
    (PowerSeries.map ψ.toRingHom).comp D_B.taylorAlgHom.toRingHom
  let Φ₂ : B →+* PowerSeries C :=
    D_C.taylorAlgHom.toRingHom.comp ψ.toRingHom
  have hΦ₂_A (a : A) : Φ₂ (algebraMap A B a) = Φ₁ (algebraMap A B a) := by
    change D_C.taylorAlgHom (ψ (algebraMap A B a)) =
      PowerSeries.map ψ.toRingHom (D_B.taylorAlgHom (algebraMap A B a))
    ext n
    simp [hA n a]
  have hmod : ∀ n : ℕ, ∀ b : B,
      Φ₁ b - Φ₂ b ∈ Ideal.span {(PowerSeries.X : PowerSeries C) ^ (n + 1)} := by
    intro n
    induction n with
    | zero =>
      intro b
      rw [pow_one, Ideal.mem_span_singleton, ← pow_one (PowerSeries.X : PowerSeries C),
        PowerSeries.X_pow_dvd_iff]
      intro m hm
      obtain rfl : m = 0 := by omega
      have h0 : PowerSeries.coeff 0 (Φ₁ b) = ψ b := by
        change PowerSeries.coeff 0 (PowerSeries.map ψ.toRingHom (D_B.taylorAlgHom b)) = ψ b
        rw [PowerSeries.coeff_map, coeff_taylorAlgHom, hNB.apply_zero]
        rfl
      have h1 : PowerSeries.coeff 0 (Φ₂ b) = ψ b := by
        change PowerSeries.coeff 0 (D_C.taylorAlgHom (ψ b)) = ψ b
        rw [coeff_taylorAlgHom, hNC.apply_zero]
      rw [map_sub, h0, h1, sub_self]
    | succ n ih =>
      let I₁ := Ideal.span {(PowerSeries.X : PowerSeries C) ^ (n + 1)}
      let I₂ := Ideal.span {(PowerSeries.X : PowerSeries C) ^ (n + 2)}
      let e₁ := TaylorRing.ringEquiv (PowerSeries C ⧸ I₁)
      let e₂ := TaylorRing.ringEquiv (PowerSeries C ⧸ I₂)
      let _ : Algebra A (TaylorRing (PowerSeries C ⧸ I₁)) :=
        (e₁.symm.toRingHom.comp ((Ideal.Quotient.mk I₁).comp (Φ₁.comp (algebraMap A B)))).toAlgebra
      let _ : Algebra A (TaylorRing (PowerSeries C ⧸ I₂)) :=
        (e₂.symm.toRingHom.comp ((Ideal.Quotient.mk I₂).comp (Φ₁.comp (algebraMap A B)))).toAlgebra
      let π₀ := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
        (pow_dvd_pow (PowerSeries.X : PowerSeries C) (Nat.le_succ (n + 1))))
      let π : TaylorRing (PowerSeries C ⧸ I₂) →ₐ[A] TaylorRing (PowerSeries C ⧸ I₁) :=
        { toRingHom := e₁.symm.toRingHom.comp (π₀.comp e₂.toRingHom)
          commutes' := fun a ↦ by
            apply e₁.injective
            change π₀ (Ideal.Quotient.mk I₂ _) = Ideal.Quotient.mk I₁ _
            rw [Ideal.Quotient.factor_mk] }
      let f₁ : B →ₐ[A] TaylorRing (PowerSeries C ⧸ I₂) :=
        { toRingHom := e₂.symm.toRingHom.comp ((Ideal.Quotient.mk I₂).comp Φ₁)
          commutes' := fun a ↦ rfl }
      let f₂ : B →ₐ[A] TaylorRing (PowerSeries C ⧸ I₂) :=
        { toRingHom := e₂.symm.toRingHom.comp ((Ideal.Quotient.mk I₂).comp Φ₂)
          commutes' := fun a ↦ by
            change e₂.symm (Ideal.Quotient.mk I₂ (Φ₂ (algebraMap A B a))) =
              e₂.symm (Ideal.Quotient.mk I₂ (Φ₁ (algebraMap A B a)))
            rw [hΦ₂_A] }
      have hker : IsNilpotent (RingHom.ker π.toRingHom) :=
        taylorRing_ker_isNilpotent π₀ (powerSeries_X_pow_succ_ker_sq C n)
      have heq_quot : π.comp f₁ = π.comp f₂ := by
        ext b
        apply e₁.injective
        change π₀ (Ideal.Quotient.mk I₂ (Φ₁ b)) = π₀ (Ideal.Quotient.mk I₂ (Φ₂ b))
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
        exact Ideal.Quotient.eq.mpr (ih b)
      have heq := Algebra.FormallyUnramified.lift_unique' π hker f₁ f₂ heq_quot
      intro b
      exact Ideal.Quotient.eq.mp (e₂.symm.injective (AlgHom.congr_fun heq b))
  intro n b
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hmod n b)
  have hc := congr_arg (PowerSeries.coeff n) hu
  have hX : PowerSeries.coeff n ((PowerSeries.X : PowerSeries C) ^ (n + 1) * u) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    simp [show ¬ n + 1 ≤ n by omega]
  rw [map_sub, hX] at hc
  simpa [Φ₁, Φ₂] using sub_eq_zero.mp hc

/-- Any two normalized higher derivations on a formally unramified `A`-algebra `B` that agree on
the image of `A` are equal. -/
theorem eq_of_formallyUnramified (A : Type*) {B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra R B] [Algebra.FormallyUnramified A B] {D₁ D₂ : HigherDerivation R B}
    (hN₁ : D₁.IsNormalized) (hN₂ : D₂.IsNormalized)
    (hA : ∀ n (a : A), D₁ n (algebraMap A B a) = D₂ n (algebraMap A B a)) : D₁ = D₂ := by
  ext n b
  exact intertwine_of_formallyUnramified (A := A) (AlgHom.id R B) D₁ D₂ hN₁ hN₂ hA n b

private noncomputable def liftPowerSeriesStep {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra.FormallyEtale A B]
    (D : HigherDerivation R A) (hN : D.IsNormalized) :
    ∀ n : ℕ, { f : B →+* PowerSeries B ⧸ Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)} //
      ∀ a : A, f (algebraMap A B a) =
        Ideal.Quotient.mk _ (PowerSeries.map (algebraMap A B) (D.taylorAlgHom a)) }
  | 0 =>
    ⟨(Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries B) ^ 1})).comp PowerSeries.C,
      fun a ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq, pow_one, Ideal.mem_span_singleton,
          ← pow_one (PowerSeries.X : PowerSeries B), PowerSeries.X_pow_dvd_iff]
        intro m hm
        obtain rfl : m = 0 := by omega
        rw [map_sub, PowerSeries.coeff_C, ite_eq_left rfl, PowerSeries.coeff_map,
          coeff_taylorAlgHom, hN.apply_zero, sub_self]⟩
  | n + 1 =>
    let I₁ := Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)}
    let I₂ := Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 2)}
    let e₁ := TaylorRing.ringEquiv (PowerSeries B ⧸ I₁)
    let e₂ := TaylorRing.ringEquiv (PowerSeries B ⧸ I₂)
    let Φ₀ : A →+* PowerSeries B :=
      (PowerSeries.map (algebraMap A B)).comp D.taylorAlgHom.toRingHom
    let _ : Algebra A (TaylorRing (PowerSeries B ⧸ I₁)) :=
      (e₁.symm.toRingHom.comp ((Ideal.Quotient.mk I₁).comp Φ₀)).toAlgebra
    let _ : Algebra A (TaylorRing (PowerSeries B ⧸ I₂)) :=
      (e₂.symm.toRingHom.comp ((Ideal.Quotient.mk I₂).comp Φ₀)).toAlgebra
    let prev := liftPowerSeriesStep D hN n
    let π₀ := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
      (pow_dvd_pow (PowerSeries.X : PowerSeries B) (Nat.le_succ (n + 1))))
    let π : TaylorRing (PowerSeries B ⧸ I₂) →ₐ[A] TaylorRing (PowerSeries B ⧸ I₁) :=
      { toRingHom := e₁.symm.toRingHom.comp (π₀.comp e₂.toRingHom)
        commutes' := fun a ↦ by
          apply e₁.injective
          change π₀ (Ideal.Quotient.mk I₂ (Φ₀ a)) = Ideal.Quotient.mk I₁ (Φ₀ a)
          rw [Ideal.Quotient.factor_mk] }
    let g : B →ₐ[A] TaylorRing (PowerSeries B ⧸ I₁) :=
      { toRingHom := e₁.symm.toRingHom.comp prev.1
        commutes' := fun a ↦ by
          apply e₁.injective
          exact prev.2 a }
    have hsurj : Function.Surjective π := fun y ↦ by
      obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e₁ y)
      refine ⟨e₂.symm (Ideal.Quotient.mk I₂ x), e₁.injective ?_⟩
      change π₀ (Ideal.Quotient.mk I₂ x) = e₁ y
      rw [Ideal.Quotient.factor_mk, hx]
    have hker : IsNilpotent (RingHom.ker π.toRingHom) :=
      taylorRing_ker_isNilpotent π₀ (powerSeries_X_pow_succ_ker_sq B n)
    let lift := Algebra.FormallyEtale.surjectiveLift (R := A) (A := B) π hsurj hker g
    ⟨e₂.toRingHom.comp lift.toRingHom, fun a ↦ congr_arg e₂ (lift.commutes a)⟩

private lemma liftPowerSeriesStep_compat {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra.FormallyEtale A B]
    (D : HigherDerivation R A) (hN : D.IsNormalized) (n : ℕ) (b : B) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)})
        (Quotient.out ((liftPowerSeriesStep (B := B) D hN (n + 1)).1 b)) =
      (liftPowerSeriesStep (B := B) D hN n).1 b := by
  let I₁ := Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)}
  let I₂ := Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 2)}
  let e₁ := TaylorRing.ringEquiv (PowerSeries B ⧸ I₁)
  let e₂ := TaylorRing.ringEquiv (PowerSeries B ⧸ I₂)
  let Φ₀ : A →+* PowerSeries B :=
    (PowerSeries.map (algebraMap A B)).comp D.taylorAlgHom.toRingHom
  let _ : Algebra A (TaylorRing (PowerSeries B ⧸ I₁)) :=
    (e₁.symm.toRingHom.comp ((Ideal.Quotient.mk I₁).comp Φ₀)).toAlgebra
  let _ : Algebra A (TaylorRing (PowerSeries B ⧸ I₂)) :=
    (e₂.symm.toRingHom.comp ((Ideal.Quotient.mk I₂).comp Φ₀)).toAlgebra
  let prev := liftPowerSeriesStep (B := B) D hN n
  let π₀ := Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr
    (pow_dvd_pow (PowerSeries.X : PowerSeries B) (Nat.le_succ (n + 1))))
  let π : TaylorRing (PowerSeries B ⧸ I₂) →ₐ[A] TaylorRing (PowerSeries B ⧸ I₁) :=
    { toRingHom := e₁.symm.toRingHom.comp (π₀.comp e₂.toRingHom)
      commutes' := fun a ↦ by
        apply e₁.injective
        change π₀ (Ideal.Quotient.mk I₂ (Φ₀ a)) = Ideal.Quotient.mk I₁ (Φ₀ a)
        rw [Ideal.Quotient.factor_mk] }
  let g : B →ₐ[A] TaylorRing (PowerSeries B ⧸ I₁) :=
    { toRingHom := e₁.symm.toRingHom.comp prev.1
      commutes' := fun a ↦ by
        apply e₁.injective
        exact prev.2 a }
  have hsurj : Function.Surjective π := fun y ↦ by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (e₁ y)
    refine ⟨e₂.symm (Ideal.Quotient.mk I₂ x), e₁.injective ?_⟩
    change π₀ (Ideal.Quotient.mk I₂ x) = e₁ y
    rw [Ideal.Quotient.factor_mk, hx]
  have hker : IsNilpotent (RingHom.ker π.toRingHom) :=
    taylorRing_ker_isNilpotent π₀ (powerSeries_X_pow_succ_ker_sq B n)
  have hq := AlgHom.congr_fun
    (Algebra.FormallyEtale.comp_surjectiveLift (R := A) (A := B) π hsurj hker g) b
  have hq' := congr_arg e₁ hq
  change π₀ ((liftPowerSeriesStep (B := B) D hN (n + 1)).1 b) = prev.1 b at hq'
  rw [← ideal_mk_out I₂ ((liftPowerSeriesStep (B := B) D hN (n + 1)).1 b),
    Ideal.Quotient.factor_mk] at hq'
  exact hq'

private lemma coeff_liftPowerSeriesStep_eq {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra.FormallyEtale A B]
    (D : HigherDerivation R A) (hN : D.IsNormalized) {k n : ℕ} (hkn : k ≤ n) (b : B) :
    PowerSeries.coeff k (Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 b)) =
      PowerSeries.coeff k (Quotient.out ((liftPowerSeriesStep (B := B) D hN k).1 b)) := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih]
    have hdiff : Quotient.out ((liftPowerSeriesStep (B := B) D hN (m + 1)).1 b) -
        Quotient.out ((liftPowerSeriesStep (B := B) D hN m).1 b) ∈
          Ideal.span {(PowerSeries.X : PowerSeries B) ^ (m + 1)} := by
      rw [← Ideal.Quotient.eq, ideal_mk_out]
      exact liftPowerSeriesStep_compat D hN m b
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdiff
    have hc := congr_arg (PowerSeries.coeff k) hu
    have h0 : PowerSeries.coeff k ((PowerSeries.X : PowerSeries B) ^ (m + 1) * u) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp [show ¬ m + 1 ≤ k by omega]
    rw [map_sub, h0] at hc
    exact sub_eq_zero.mp hc

/-- Unique extension of a normalized higher `R`-derivation `D` from `A` to a formally étale
`A`-algebra `B`. -/
noncomputable def extendOfFormallyEtale {A : Type*} (B : Type*) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]
    (D : HigherDerivation R A) (hN : D.IsNormalized) : HigherDerivation R B :=
  ofPowerSeriesAlgHom
    { toFun := fun b ↦
        PowerSeries.mk fun n ↦
          PowerSeries.coeff n (Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 b))
      map_one' := by
        ext n
        rw [PowerSeries.coeff_mk]
        have hdiff : Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 1) - 1 ∈
            Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)} := by
          rw [← Ideal.Quotient.eq, ideal_mk_out, map_one, map_one]
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdiff
        have hc := congr_arg (PowerSeries.coeff n) hu
        rw [map_sub, PowerSeries.coeff_X_pow_mul'] at hc
        simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte] at hc
        exact sub_eq_zero.mp hc
      map_mul' := fun b₁ b₂ ↦ by
        ext n
        simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
        have h1 : Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 (b₁ * b₂)) -
            Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 b₁) *
              Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 b₂) ∈
              Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)} := by
          rw [← Ideal.Quotient.eq, ideal_mk_out, map_mul, map_mul, ideal_mk_out, ideal_mk_out]
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h1
        have hc := congr_arg (PowerSeries.coeff n) hu
        rw [map_sub, PowerSeries.coeff_X_pow_mul'] at hc
        simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte] at hc
        rw [sub_eq_zero.mp hc, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun ij hij ↦ ?_
        rw [Finset.mem_antidiagonal] at hij
        rw [coeff_liftPowerSeriesStep_eq (B := B) D hN (by omega : ij.1 ≤ n),
          coeff_liftPowerSeriesStep_eq (B := B) D hN (by omega : ij.2 ≤ n)]
      map_zero' := by
        ext n
        rw [PowerSeries.coeff_mk, map_zero]
        have hdiff : Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 0) - 0 ∈
            Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)} := by
          rw [← Ideal.Quotient.eq, ideal_mk_out, map_zero, map_zero]
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdiff
        have hc := congr_arg (PowerSeries.coeff n) hu
        rw [sub_zero, PowerSeries.coeff_X_pow_mul'] at hc
        simpa [show ¬ n + 1 ≤ n by omega] using hc
      map_add' := fun b₁ b₂ ↦ by
        ext n
        rw [PowerSeries.coeff_mk, map_add (PowerSeries.coeff n), PowerSeries.coeff_mk,
          PowerSeries.coeff_mk]
        have hdiff : Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 (b₁ + b₂)) -
            (Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 b₁) +
              Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 b₂)) ∈
              Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)} := by
          rw [← Ideal.Quotient.eq, ideal_mk_out, map_add, map_add, ideal_mk_out, ideal_mk_out]
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdiff
        have hc := congr_arg (PowerSeries.coeff n) hu
        rw [map_sub, PowerSeries.coeff_X_pow_mul'] at hc
        simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte] at hc
        rw [sub_eq_zero.mp hc, map_add]
      commutes' := fun r ↦ by
        ext n
        rw [PowerSeries.coeff_mk, IsScalarTower.algebraMap_apply R A B]
        have hdiff : Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1
              (algebraMap A B (algebraMap R A r))) -
            PowerSeries.map (algebraMap A B) (D.taylorAlgHom (algebraMap R A r)) ∈
              Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)} := by
          rw [← Ideal.Quotient.eq, ideal_mk_out]
          exact (liftPowerSeriesStep (B := B) D hN n).2 (algebraMap R A r)
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdiff
        have hc := congr_arg (PowerSeries.coeff n) hu
        rw [map_sub, PowerSeries.coeff_X_pow_mul'] at hc
        simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte] at hc
        rw [sub_eq_zero.mp hc, PowerSeries.coeff_map, coeff_taylorAlgHom, D.apply_algebraMap,
          PowerSeries.algebraMap_apply, PowerSeries.coeff_C, IsScalarTower.algebraMap_apply R A B]
        cases n <;> simp }

/-- The formally étale extension of a normalized higher derivation is normalized. -/
theorem extendOfFormallyEtale_isNormalized {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]
    (D : HigherDerivation R A) (hN : D.IsNormalized) :
    (D.extendOfFormallyEtale B hN).IsNormalized := by
  rw [isNormalized_iff]
  ext b
  rw [LinearMap.id_apply]
  change PowerSeries.coeff 0
    (PowerSeries.mk fun n ↦
      PowerSeries.coeff n (Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 b))) = b
  rw [PowerSeries.coeff_mk]
  have hdiff : Quotient.out ((liftPowerSeriesStep (B := B) D hN 0).1 b) -
      PowerSeries.C b ∈ Ideal.span {(PowerSeries.X : PowerSeries B) ^ 1} := by
    rw [← Ideal.Quotient.eq, ideal_mk_out]
    rfl
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdiff
  have hc := congr_arg (PowerSeries.coeff 0) hu
  rw [map_sub, PowerSeries.coeff_X_pow_mul'] at hc
  simp only [show ¬ 1 ≤ 0 by omega, ↓reduceIte] at hc
  simpa [PowerSeries.coeff_C] using sub_eq_zero.mp hc

@[simp, grind =] theorem extendOfFormallyEtale_algebraMap {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]
    (D : HigherDerivation R A) (hN : D.IsNormalized) (n : ℕ) (a : A) :
    D.extendOfFormallyEtale B hN n (algebraMap A B a) = algebraMap A B (D n a) := by
  change PowerSeries.coeff n
    (PowerSeries.mk fun k ↦
      PowerSeries.coeff k
        (Quotient.out ((liftPowerSeriesStep (B := B) D hN k).1 (algebraMap A B a)))) =
    algebraMap A B (D n a)
  rw [PowerSeries.coeff_mk]
  have hdiff : Quotient.out ((liftPowerSeriesStep (B := B) D hN n).1 (algebraMap A B a)) -
      PowerSeries.map (algebraMap A B) (D.taylorAlgHom a) ∈
        Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)} := by
    rw [← Ideal.Quotient.eq, ideal_mk_out]
    exact (liftPowerSeriesStep (B := B) D hN n).2 a
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hdiff
  have hc := congr_arg (PowerSeries.coeff n) hu
  rw [map_sub, PowerSeries.coeff_X_pow_mul'] at hc
  simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte] at hc
  rw [sub_eq_zero.mp hc, PowerSeries.coeff_map, coeff_taylorAlgHom]

/-- Any normalized higher derivation on a formally étale `A`-algebra `B` extending `D` coincides
with `D.extendOfFormallyEtale B hN`. -/
theorem eq_extendOfFormallyEtale {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]
    (D : HigherDerivation R A) (hN : D.IsNormalized) (D' : HigherDerivation R B)
    (hN' : D'.IsNormalized)
    (hA : ∀ n (a : A), D' n (algebraMap A B a) = algebraMap A B (D n a)) :
    D' = D.extendOfFormallyEtale B hN :=
  eq_of_formallyUnramified A hN' (extendOfFormallyEtale_isNormalized D hN)
    fun n a ↦ (hA n a).trans (extendOfFormallyEtale_algebraMap D hN n a).symm

private lemma coeff_coeff_eq_zero_of_mem_pow {S : Type*} [CommRing S] :
    ∀ {n : ℕ} {f : PowerSeries (PowerSeries S)},
      f ∈ (Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries S)),
        PowerSeries.C (PowerSeries.X : PowerSeries S)}) ^ n →
        ∀ i j : ℕ, i + j < n → PowerSeries.coeff i (PowerSeries.coeff j f) = 0
  | 0, _, _, _, _, h => by omega
  | n + 1, f, hf, i, j, hij => by
    let M : Ideal (PowerSeries (PowerSeries S)) :=
      Ideal.span {(PowerSeries.X : PowerSeries (PowerSeries S)),
        PowerSeries.C (PowerSeries.X : PowerSeries S)}
    change f ∈ M ^ (n + 1) at hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf ?_
      (fun _ _ hx hy ↦ by rw [map_add, map_add, hx, hy, add_zero])
    intro g hg h hh
    have hh0 : PowerSeries.coeff 0 (PowerSeries.coeff 0 h) = 0 := by
      have hM : ∀ x ∈ M, PowerSeries.constantCoeff (PowerSeries.constantCoeff x) = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
          (fun r y _ hy ↦ by rw [smul_eq_mul, map_mul, map_mul, hy, mul_zero]) hx
        intro z hz
        rcases hz with rfl | rfl <;> simp
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hM h hh
    rw [PowerSeries.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun bj hbj ↦ ?_
    rw [Finset.mem_antidiagonal] at hbj
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ai hai ↦ ?_
    rw [Finset.mem_antidiagonal] at hai
    by_cases hzero : bj.2 = 0 ∧ ai.2 = 0
    · rw [hzero.1, hzero.2, hh0, mul_zero]
    · have ihg := coeff_coeff_eq_zero_of_mem_pow hg ai.1 bj.1 (by omega)
      rw [ihg, zero_mul]

/-- Unique extension along a formally étale algebra preserves iterativity. -/
theorem IsIterative.extendOfFormallyEtale {A : Type*} (B : Type*) [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Algebra.FormallyEtale A B]
    {D : HigherDerivation R A} (hN : D.IsNormalized) (hIt : D.IsIterative) :
    (D.extendOfFormallyEtale B hN).IsIterative := by
  let E := D.extendOfFormallyEtale B hN
  rw [show D.extendOfFormallyEtale B hN = E from rfl, ← ofPowerSeriesAlgHom_taylorAlgHom E,
    isIterative_ofPowerSeriesAlgHom_iff]
  let Φ := E.taylorAlgHom
  let S := PowerSeries (PowerSeries B)
  let ψ₁ : B →+* S := (PowerSeries.map Φ.toRingHom).comp Φ.toRingHom
  let ψ₂ : B →+* S := (comulSeriesAlgHom (R := R) (A := B)).toRingHom.comp Φ.toRingHom
  let M : Ideal S :=
    Ideal.span {(PowerSeries.X : S), PowerSeries.C (PowerSeries.X : PowerSeries B)}
  have hψA (a : A) : ψ₂ (algebraMap A B a) = ψ₁ (algebraMap A B a) := by
    ext j i
    have h1 : PowerSeries.coeff i (PowerSeries.coeff j (ψ₁ (algebraMap A B a))) =
        algebraMap A B (D i (D j a)) := by
      simp [ψ₁, Φ, E]
    have h2 : PowerSeries.coeff i (PowerSeries.coeff j (ψ₂ (algebraMap A B a))) =
        (i + j).choose i • algebraMap A B (D (i + j) a) := by
      change PowerSeries.coeff i
        (PowerSeries.coeff j (comulSeriesAlgHom (R := R) (Φ (algebraMap A B a)))) = _
      rw [coeff_coeff_comulSeriesAlgHom, coeff_taylorAlgHom]
      simp [E]
    rw [h1, h2, hIt i j a, map_nsmul]
  have hmod : ∀ n : ℕ, ∀ b : B, ψ₁ b - ψ₂ b ∈ M ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro b
      rw [pow_one]
      have h00 : PowerSeries.constantCoeff (PowerSeries.constantCoeff (ψ₁ b - ψ₂ b)) = 0 := by
        have hE0 := (extendOfFormallyEtale_isNormalized (B := B) D hN).apply_zero b
        rw [map_sub, map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hs1 : PowerSeries.coeff 0 (PowerSeries.coeff 0 (ψ₁ b)) = b := by
          simp [ψ₁, Φ, E, hE0]
        have hs2 : PowerSeries.coeff 0 (PowerSeries.coeff 0 (ψ₂ b)) = b := by
          change PowerSeries.coeff 0
            (PowerSeries.coeff 0 (comulSeriesAlgHom (R := R) (Φ b))) = _
          rw [coeff_coeff_comulSeriesAlgHom, coeff_taylorAlgHom, hE0]
          simp
        rw [hs1, hs2, sub_self]
      have hd1 : (ψ₁ b - ψ₂ b) - PowerSeries.C (PowerSeries.constantCoeff (ψ₁ b - ψ₂ b)) ∈
          Ideal.span {(PowerSeries.X : S)} := by
        rw [Ideal.mem_span_singleton, ← pow_one (PowerSeries.X : S), PowerSeries.X_pow_dvd_iff]
        intro m hm
        obtain rfl : m = 0 := by omega
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hd2 : PowerSeries.constantCoeff (ψ₁ b - ψ₂ b) ∈
          Ideal.span {(PowerSeries.X : PowerSeries B)} := by
        rw [Ideal.mem_span_singleton, ← pow_one (PowerSeries.X : PowerSeries B),
          PowerSeries.X_pow_dvd_iff]
        intro m hm
        obtain rfl : m = 0 := by omega
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact h00
      have hd3 : PowerSeries.C (PowerSeries.constantCoeff (ψ₁ b - ψ₂ b)) ∈
          Ideal.span {PowerSeries.C (PowerSeries.X : PowerSeries B)} := by
        obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hd2
        rw [hv, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      rw [show ψ₁ b - ψ₂ b =
          ((ψ₁ b - ψ₂ b) - PowerSeries.C (PowerSeries.constantCoeff (ψ₁ b - ψ₂ b))) +
            PowerSeries.C (PowerSeries.constantCoeff (ψ₁ b - ψ₂ b)) by ring]
      exact Ideal.add_mem _ (Ideal.span_mono (by simp) hd1)
        (Ideal.span_mono (by simp) hd3)
    | succ n ih =>
      let I₁ := M ^ (n + 1)
      let I₂ := M ^ (n + 2)
      let e₁ := TaylorRing.ringEquiv (S ⧸ I₁)
      let e₂ := TaylorRing.ringEquiv (S ⧸ I₂)
      let _ : Algebra A (TaylorRing (S ⧸ I₁)) :=
        (e₁.symm.toRingHom.comp ((Ideal.Quotient.mk I₁).comp (ψ₁.comp (algebraMap A B)))).toAlgebra
      let _ : Algebra A (TaylorRing (S ⧸ I₂)) :=
        (e₂.symm.toRingHom.comp ((Ideal.Quotient.mk I₂).comp (ψ₁.comp (algebraMap A B)))).toAlgebra
      let π₀ := Ideal.Quotient.factor
        (Ideal.pow_le_pow_right (I := M) (Nat.le_succ (n + 1)))
      let π : TaylorRing (S ⧸ I₂) →ₐ[A] TaylorRing (S ⧸ I₁) :=
        { toRingHom := e₁.symm.toRingHom.comp (π₀.comp e₂.toRingHom)
          commutes' := fun a ↦ by
            apply e₁.injective
            change π₀ (Ideal.Quotient.mk I₂ _) = Ideal.Quotient.mk I₁ _
            rw [Ideal.Quotient.factor_mk] }
      let f₁ : B →ₐ[A] TaylorRing (S ⧸ I₂) :=
        { toRingHom := e₂.symm.toRingHom.comp ((Ideal.Quotient.mk I₂).comp ψ₁)
          commutes' := fun a ↦ rfl }
      let f₂ : B →ₐ[A] TaylorRing (S ⧸ I₂) :=
        { toRingHom := e₂.symm.toRingHom.comp ((Ideal.Quotient.mk I₂).comp ψ₂)
          commutes' := fun a ↦ by
            change e₂.symm (Ideal.Quotient.mk I₂ (ψ₂ (algebraMap A B a))) =
              e₂.symm (Ideal.Quotient.mk I₂ (ψ₁ (algebraMap A B a)))
            rw [hψA] }
      have hker : IsNilpotent (RingHom.ker π.toRingHom) :=
        taylorRing_ker_isNilpotent π₀ (ideal_pow_succ_ker_sq M n)
      have heq_quot : π.comp f₁ = π.comp f₂ := by
        ext b
        apply e₁.injective
        change π₀ (Ideal.Quotient.mk I₂ (ψ₁ b)) = π₀ (Ideal.Quotient.mk I₂ (ψ₂ b))
        rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk]
        exact Ideal.Quotient.eq.mpr (ih b)
      have heq := Algebra.FormallyUnramified.lift_unique' π hker f₁ f₂ heq_quot
      intro b
      exact Ideal.Quotient.eq.mp (e₂.symm.injective (AlgHom.congr_fun heq b))
  ext a j i
  have hc := coeff_coeff_eq_zero_of_mem_pow (hmod (i + j) a) i j (by omega)
  rw [map_sub, map_sub] at hc
  exact sub_eq_zero.mp hc

end FormallyEtaleExtension

/-! ### 4. Explicit Newton Extension on `AdjoinRoot` -/

section AdjoinRootExtension

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private lemma map_eval_eq_eval_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (p : S[X]) (x : S) : f (p.eval x) = (p.map f).eval (f x) := by
  rw [Polynomial.eval_map, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id]

private lemma coeff_eval_add_C_mul_X_pow {B : Type*} [CommRing B] (P : (PowerSeries B)[X])
    (s : PowerSeries B) (d : B) (n : ℕ) :
    (∀ k ≤ n, PowerSeries.coeff k (P.eval (s + PowerSeries.C d * PowerSeries.X ^ (n + 1))) =
      PowerSeries.coeff k (P.eval s)) ∧
    PowerSeries.coeff (n + 1) (P.eval (s + PowerSeries.C d * PowerSeries.X ^ (n + 1))) =
      PowerSeries.coeff (n + 1) (P.eval s) +
        (P.map PowerSeries.constantCoeff).derivative.eval (PowerSeries.constantCoeff s) * d := by
  let y : PowerSeries B := PowerSeries.C d * PowerSeries.X ^ (n + 1)
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add P s y
  have hsq : c * y ^ 2 = PowerSeries.X ^ (n + 2) *
      (c * PowerSeries.C (d ^ 2) * PowerSeries.X ^ n) := by
    dsimp [y]; rw [mul_pow, ← map_pow, ← pow_mul]; ring
  have hsq_coeff : ∀ k ≤ n + 1, PowerSeries.coeff k (c * y ^ 2) = 0 := by
    intro k hk
    rw [hsq, PowerSeries.coeff_X_pow_mul']
    simp [show ¬ n + 2 ≤ k by omega]
  have hlin : P.derivative.eval s * y =
      PowerSeries.X ^ (n + 1) * (P.derivative.eval s * PowerSeries.C d) := by
    dsimp [y]; ring
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hkc := congr_arg (PowerSeries.coeff k) hc.symm
    rw [map_add, map_add, hsq_coeff k (by omega), zero_add, hlin,
      PowerSeries.coeff_X_pow_mul'] at hkc
    simpa [show ¬ n + 1 ≤ k by omega] using hkc
  · have hkc := congr_arg (PowerSeries.coeff (n + 1)) hc.symm
    rw [map_add, map_add, hsq_coeff (n + 1) (le_refl _), zero_add, hlin,
      PowerSeries.coeff_X_pow_mul'] at hkc
    simp only [le_refl, ↓reduceIte, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, PowerSeries.constantCoeff_C] at hkc
    rw [hkc, map_eval_eq_eval_map PowerSeries.constantCoeff P.derivative s,
      Polynomial.derivative_map]
    ring

private noncomputable def newtonStep {B : Type*} [CommRing B] (P : (PowerSeries B)[X])
    (s₀ u : B) : ℕ → PowerSeries B
  | 0 => PowerSeries.C s₀
  | n + 1 =>
    let prev := newtonStep P s₀ u n
    prev + PowerSeries.C (-(u * PowerSeries.coeff (n + 1) (P.eval prev))) *
      PowerSeries.X ^ (n + 1)

private lemma constantCoeff_newtonStep {B : Type*} [CommRing B] (P : (PowerSeries B)[X])
    (s₀ u : B) (n : ℕ) : PowerSeries.constantCoeff (newtonStep P s₀ u n) = s₀ := by
  induction n with
  | zero => simp [newtonStep]
  | succ n ih =>
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at ih ⊢
    rw [newtonStep, map_add, mul_comm (PowerSeries.C _), PowerSeries.coeff_X_pow_mul']
    simpa using ih

private lemma coeff_newtonStep_eq {B : Type*} [CommRing B] (P : (PowerSeries B)[X])
    (s₀ u : B) {k n : ℕ} (hkn : k ≤ n) :
    PowerSeries.coeff k (newtonStep P s₀ u n) = PowerSeries.coeff k (newtonStep P s₀ u k) := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih, newtonStep, map_add, mul_comm (PowerSeries.C _), PowerSeries.coeff_X_pow_mul']
    simp [show ¬ m + 1 ≤ k by omega]

private lemma coeff_newtonStep_gt_eq_zero {B : Type*} [CommRing B] (P : (PowerSeries B)[X])
    (s₀ u : B) {k n : ℕ} (hnk : n < k) :
    PowerSeries.coeff k (newtonStep P s₀ u n) = 0 := by
  induction n generalizing k with
  | zero => simp [newtonStep, PowerSeries.coeff_C, show k ≠ 0 by omega]
  | succ m ih =>
    rw [newtonStep, map_add, ih (by omega), zero_add, mul_comm (PowerSeries.C _),
      PowerSeries.coeff_X_pow_mul']
    simp only [show m + 1 ≤ k by omega, ↓reduceIte, PowerSeries.coeff_C]
    simp [show k - (m + 1) ≠ 0 by omega]

private lemma coeff_eval_newtonStep {B : Type*} [CommRing B] (P : (PowerSeries B)[X])
    (s₀ u : B) (h0 : PowerSeries.constantCoeff (P.eval (PowerSeries.C s₀)) = 0)
    (hu : (P.map PowerSeries.constantCoeff).derivative.eval s₀ * u = 1) :
    ∀ n k : ℕ, k ≤ n → PowerSeries.coeff k (P.eval (newtonStep P s₀ u n)) = 0
  | 0, k, hk => by
    obtain rfl : k = 0 := by omega
    simpa [newtonStep, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h0
  | n + 1, k, hk => by
    have ⟨hlt, hsucc⟩ := coeff_eval_add_C_mul_X_pow P (newtonStep P s₀ u n)
      (-(u * PowerSeries.coeff (n + 1) (P.eval (newtonStep P s₀ u n)))) n
    by_cases hkn : k ≤ n
    · rw [newtonStep, hlt k hkn]
      exact coeff_eval_newtonStep P s₀ u h0 hu n k hkn
    · obtain rfl : k = n + 1 := by omega
      rw [newtonStep, hsucc, constantCoeff_newtonStep]
      linear_combination -PowerSeries.coeff (n + 1) (P.eval (newtonStep P s₀ u n)) * hu

private noncomputable def newtonSeries {B : Type*} [CommRing B] (P : (PowerSeries B)[X])
    (s₀ u : B) : PowerSeries B :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff n (newtonStep P s₀ u n)

private lemma trunc_newtonSeries {B : Type*} [CommRing B] (P : (PowerSeries B)[X])
    (s₀ u : B) (n : ℕ) :
    (PowerSeries.trunc (n + 1) (newtonSeries P s₀ u) : PowerSeries B) = newtonStep P s₀ u n := by
  ext k
  rw [Polynomial.coeff_coe]
  by_cases hk : k < n + 1
  · simp [PowerSeries.coeff_trunc, hk, newtonSeries, coeff_newtonStep_eq P s₀ u (by omega : k ≤ n)]
  · simp [PowerSeries.coeff_trunc, hk, coeff_newtonStep_gt_eq_zero P s₀ u (by omega : n < k)]

private lemma eval_newtonSeries {B : Type*} [CommRing B] (P : (PowerSeries B)[X])
    (s₀ u : B) (h0 : PowerSeries.constantCoeff (P.eval (PowerSeries.C s₀)) = 0)
    (hu : (P.map PowerSeries.constantCoeff).derivative.eval s₀ * u = 1) :
    P.eval (newtonSeries P s₀ u) = 0 := by
  ext n
  have hdiff : newtonSeries P s₀ u - newtonStep P s₀ u n ∈
      Ideal.span {(PowerSeries.X : PowerSeries B) ^ (n + 1)} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, newtonSeries, PowerSeries.coeff_mk, coeff_newtonStep_eq P s₀ u (by omega : k ≤ n),
      sub_self]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hdiff
  have hadd : newtonSeries P s₀ u = newtonStep P s₀ u n + PowerSeries.X ^ (n + 1) * w := by
    linear_combination hw
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add P
    (newtonStep P s₀ u n) (PowerSeries.X ^ (n + 1) * w)
  have hpe : PowerSeries.coeff n (P.eval (newtonSeries P s₀ u)) =
      PowerSeries.coeff n (P.eval (newtonStep P s₀ u n)) := by
    rw [hadd, ← hc]
    have h1 : PowerSeries.coeff n (c * (PowerSeries.X ^ (n + 1) * w) ^ 2) = 0 := by
      rw [mul_pow, ← pow_mul, show c * (PowerSeries.X ^ ((n + 1) * 2) * w ^ 2) =
          PowerSeries.X ^ (n + 1) * (c * w ^ 2 * PowerSeries.X ^ (n + 1)) by ring,
        PowerSeries.coeff_X_pow_mul']
      simp [show ¬ n + 1 ≤ n by omega]
    have h2 : PowerSeries.coeff n (P.derivative.eval (newtonStep P s₀ u n) *
        (PowerSeries.X ^ (n + 1) * w)) = 0 := by
      rw [show P.derivative.eval (newtonStep P s₀ u n) * (PowerSeries.X ^ (n + 1) * w) =
          PowerSeries.X ^ (n + 1) * (P.derivative.eval (newtonStep P s₀ u n) * w) by ring,
        PowerSeries.coeff_X_pow_mul']
      simp [show ¬ n + 1 ≤ n by omega]
    simp [map_add, h1, h2]
  rw [hpe, coeff_eval_newtonStep P s₀ u h0 hu n n (le_refl n), map_zero]

private lemma eval₂_of_root_eq {G : A[X]} (p : A[X]) :
    p.eval₂ (AdjoinRoot.of G) (AdjoinRoot.root G) = AdjoinRoot.mk G p := by
  rw [← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

private noncomputable def adjoinRootBaseAlgHom (D : HigherDerivation R A) (G : A[X]) :
    A →ₐ[R] PowerSeries (AdjoinRoot G) where
  toRingHom := (PowerSeries.map (AdjoinRoot.of G)).comp D.taylorAlgHom.toRingHom
  commutes' r := by
    ext n
    simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C,
      IsScalarTower.algebraMap_apply R A (AdjoinRoot G)]

private lemma adjoinRootNewtonEvalZero (D : HigherDerivation R A) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    G.eval₂ (↑(adjoinRootBaseAlgHom D G) : A →+* PowerSeries (AdjoinRoot G))
      (newtonSeries (G.map (adjoinRootBaseAlgHom D G).toRingHom)
        (AdjoinRoot.root G) ↑(hu.unit⁻¹)) = 0 := by
  let Φ_A := adjoinRootBaseAlgHom D G
  let P : (PowerSeries (AdjoinRoot G))[X] := G.map Φ_A.toRingHom
  let s₀ : AdjoinRoot G := AdjoinRoot.root G
  let u : AdjoinRoot G := ↑(hu.unit⁻¹)
  have hcomp : PowerSeries.constantCoeff.comp Φ_A.toRingHom = AdjoinRoot.of G := by
    ext a
    rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [Φ_A, adjoinRootBaseAlgHom, hN.apply_zero]
  have h0 : PowerSeries.constantCoeff (P.eval (PowerSeries.C s₀)) = 0 := by
    rw [map_eval_eq_eval_map PowerSeries.constantCoeff P, Polynomial.map_map, hcomp,
      PowerSeries.constantCoeff_C, Polynomial.eval_map]
    exact AdjoinRoot.eval₂_root G
  have hu1 : (P.map PowerSeries.constantCoeff).derivative.eval s₀ * u = 1 := by
    have hmap : P.map PowerSeries.constantCoeff = G.map (AdjoinRoot.of G) := by
      rw [Polynomial.map_map, hcomp]
    rw [hmap, Polynomial.derivative_map, Polynomial.eval_map, eval₂_of_root_eq]
    exact hu.unit.mul_inv
  change G.eval₂ Φ_A.toRingHom (newtonSeries P s₀ u) = 0
  rw [← Polynomial.eval_map]
  exact eval_newtonSeries P s₀ u h0 hu1

private noncomputable def adjoinRootTaylorAlgHom (D : HigherDerivation R A) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    AdjoinRoot G →ₐ[R] PowerSeries (AdjoinRoot G) :=
  AdjoinRoot.liftAlgHom G (adjoinRootBaseAlgHom D G)
    (newtonSeries (G.map (adjoinRootBaseAlgHom D G).toRingHom) (AdjoinRoot.root G) ↑(hu.unit⁻¹))
    (adjoinRootNewtonEvalZero D hN G hu)

/-- Constructive Newton extension of a normalized higher `R`-derivation `D` from `A` to
`AdjoinRoot G`, assuming `G' (root G)` is a unit in `AdjoinRoot G`. -/
noncomputable def extendAdjoinRoot (D : HigherDerivation R A) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    HigherDerivation R (AdjoinRoot G) :=
  ofPowerSeriesAlgHom (adjoinRootTaylorAlgHom D hN G hu)

/-- The Newton `AdjoinRoot` extension of a normalized higher derivation is normalized. -/
theorem extendAdjoinRoot_isNormalized (D : HigherDerivation R A) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    (D.extendAdjoinRoot hN G hu).IsNormalized := by
  rw [extendAdjoinRoot, isNormalized_ofPowerSeriesAlgHom_iff]
  apply AdjoinRoot.ringHom_ext
  · ext a
    simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [adjoinRootTaylorAlgHom, AdjoinRoot.liftAlgHom_of,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [adjoinRootBaseAlgHom, hN.apply_zero]
  · simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [adjoinRootTaylorAlgHom, AdjoinRoot.liftAlgHom_root,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, newtonSeries, PowerSeries.coeff_mk,
      newtonStep, PowerSeries.coeff_C, ite_eq_left rfl]

@[simp, grind =] theorem extendAdjoinRoot_of (D : HigherDerivation R A) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) (n : ℕ) (a : A) :
    D.extendAdjoinRoot hN G hu n (AdjoinRoot.of G a) = AdjoinRoot.of G (D n a) := by
  change PowerSeries.coeff n (adjoinRootTaylorAlgHom D hN G hu (AdjoinRoot.of G a)) =
    AdjoinRoot.of G (D n a)
  rw [adjoinRootTaylorAlgHom, AdjoinRoot.liftAlgHom_of]
  simp [adjoinRootBaseAlgHom]

/-- Explicit Newton recursion for `D^{(n+1)}(t)` on `AdjoinRoot G`, realizing Voloch's
derivative relation `0 = D^{(n+1)}(G(t))`. -/
theorem extendAdjoinRoot_succ_root (D : HigherDerivation R A) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) (n : ℕ) :
    D.extendAdjoinRoot hN G hu (n + 1) (AdjoinRoot.root G) =
      -↑(hu.unit⁻¹) *
        PowerSeries.coeff (n + 1)
          ((G.map ((PowerSeries.map (AdjoinRoot.of G)).comp D.taylorAlgHom.toRingHom)).eval
            (PowerSeries.trunc (n + 1)
              ((D.extendAdjoinRoot hN G hu).taylorAlgHom (AdjoinRoot.root G)) :
              PowerSeries (AdjoinRoot G))) := by
  let P : (PowerSeries (AdjoinRoot G))[X] := G.map (adjoinRootBaseAlgHom D G).toRingHom
  let s := newtonSeries P (AdjoinRoot.root G) ↑(hu.unit⁻¹)
  have hroot : (D.extendAdjoinRoot hN G hu).taylorAlgHom (AdjoinRoot.root G) = s := by
    rw [extendAdjoinRoot, taylorAlgHom_ofPowerSeriesAlgHom, adjoinRootTaylorAlgHom,
      AdjoinRoot.liftAlgHom_root]
  rw [hroot, trunc_newtonSeries]
  change PowerSeries.coeff (n + 1) (adjoinRootTaylorAlgHom D hN G hu (AdjoinRoot.root G)) = _
  rw [adjoinRootTaylorAlgHom, AdjoinRoot.liftAlgHom_root]
  change PowerSeries.coeff (n + 1) s = _
  simp only [s, newtonSeries, PowerSeries.coeff_mk, newtonStep, map_add,
    mul_comm (PowerSeries.C _), PowerSeries.coeff_X_pow_mul', le_refl, ↓reduceIte,
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C]
  rw [coeff_newtonStep_gt_eq_zero _ _ _ (Nat.lt_succ_self n), zero_add]
  ring_nf
  rfl

/-- Uniqueness of normalized extension of `D` to `AdjoinRoot G` when `G'(t)` is a unit. -/
theorem eq_extendAdjoinRoot (D : HigherDerivation R A) (hN : D.IsNormalized)
    (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative))
    (D' : HigherDerivation R (AdjoinRoot G)) (hN' : D'.IsNormalized)
    (hA : ∀ n (a : A), D' n (AdjoinRoot.of G a) = AdjoinRoot.of G (D n a)) :
    D' = D.extendAdjoinRoot hN G hu := by
  let E := D.extendAdjoinRoot hN G hu
  have hEN : E.IsNormalized := extendAdjoinRoot_isNormalized D hN G hu
  let Φ_A : A →+* PowerSeries (AdjoinRoot G) :=
    (PowerSeries.map (AdjoinRoot.of G)).comp D.taylorAlgHom.toRingHom
  let P : (PowerSeries (AdjoinRoot G))[X] := G.map Φ_A
  have hcomp₁ : D'.taylorAlgHom.toRingHom.comp (AdjoinRoot.of G) = Φ_A := by
    ext a n; simp [Φ_A, hA n a]
  have hcomp₂ : E.taylorAlgHom.toRingHom.comp (AdjoinRoot.of G) = Φ_A := by
    ext a n; simp [Φ_A, E]
  have heval₁ : P.eval (D'.taylorAlgHom (AdjoinRoot.root G)) = 0 := by
    have h0 := congr_arg D'.taylorAlgHom.toRingHom (AdjoinRoot.eval₂_root G)
    rw [Polynomial.hom_eval₂, map_zero, hcomp₁, ← Polynomial.eval_map] at h0
    exact h0
  have heval₂ : P.eval (E.taylorAlgHom (AdjoinRoot.root G)) = 0 := by
    have h0 := congr_arg E.taylorAlgHom.toRingHom (AdjoinRoot.eval₂_root G)
    rw [Polynomial.hom_eval₂, map_zero, hcomp₂, ← Polynomial.eval_map] at h0
    exact h0
  have hunit : IsUnit (P.derivative.eval (E.taylorAlgHom (AdjoinRoot.root G))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff,
      map_eval_eq_eval_map PowerSeries.constantCoeff P.derivative, ← Polynomial.derivative_map]
    have hc : P.map PowerSeries.constantCoeff = G.map (AdjoinRoot.of G) := by
      rw [Polynomial.map_map]
      congr 1
      ext a
      rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [Φ_A, hN.apply_zero]
    rw [hc, Polynomial.derivative_map, Polynomial.eval_map, constantCoeff_taylorAlgHom,
      hEN.apply_zero, eval₂_of_root_eq]
    exact hu
  let s₁ := D'.taylorAlgHom (AdjoinRoot.root G)
  let s₂ := E.taylorAlgHom (AdjoinRoot.root G)
  have hdiff : ∀ n : ℕ,
      s₁ - s₂ ∈ Ideal.span {(PowerSeries.X : PowerSeries (AdjoinRoot G)) ^ (n + 1)} := by
    intro n
    induction n with
    | zero =>
      rw [pow_one, Ideal.mem_span_singleton,
        ← pow_one (PowerSeries.X : PowerSeries (AdjoinRoot G)), PowerSeries.X_pow_dvd_iff]
      intro m hm
      obtain rfl : m = 0 := by omega
      simp [s₁, s₂, hN'.apply_zero, hEN.apply_zero]
    | succ n ih =>
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp ih
      obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add P s₂ (s₁ - s₂)
      rw [add_sub_cancel, heval₁, heval₂, add_zero] at hc
      have hsq : (s₁ - s₂) ^ 2 ∈
          Ideal.span {(PowerSeries.X : PowerSeries (AdjoinRoot G)) ^ (n + 2)} := by
        rw [Ideal.mem_span_singleton, hy, mul_pow, ← pow_mul]
        exact ⟨y ^ 2 * PowerSeries.X ^ n, by ring⟩
      have hprod : P.derivative.eval s₂ * (s₁ - s₂) ∈
          Ideal.span {(PowerSeries.X : PowerSeries (AdjoinRoot G)) ^ (n + 2)} := by
        rw [show P.derivative.eval s₂ * (s₁ - s₂) = -(c * (s₁ - s₂) ^ 2) by linear_combination hc]
        exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hsq)
      obtain ⟨v, hv⟩ := hunit.exists_left_inv
      rw [show s₁ - s₂ = v * (P.derivative.eval s₂ * (s₁ - s₂)) by
        rw [← mul_assoc, hv, one_mul]]
      exact Ideal.mul_mem_left _ _ hprod
  have hroot_eq : D'.taylorAlgHom (AdjoinRoot.root G) = E.taylorAlgHom (AdjoinRoot.root G) := by
    ext n
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (hdiff n)
    have hc := congr_arg (PowerSeries.coeff n) hw
    rw [map_sub, PowerSeries.coeff_X_pow_mul'] at hc
    simp only [show ¬ n + 1 ≤ n by omega, ↓reduceIte] at hc
    exact sub_eq_zero.mp hc
  have hhom : D'.taylorAlgHom = E.taylorAlgHom := by
    apply AlgHom.toRingHom_injective
    exact AdjoinRoot.ringHom_ext (hcomp₁.trans hcomp₂.symm) hroot_eq
  ext n x
  simpa using congr_arg (PowerSeries.coeff n) (AlgHom.congr_fun hhom x)

/-- Extending along `AdjoinRoot G` (with `G'` invertible modulo `G`) preserves iterativity. -/
theorem IsIterative.extendAdjoinRoot {D : HigherDerivation R A} (hN : D.IsNormalized)
    (hIt : D.IsIterative) (G : A[X]) (hu : IsUnit (AdjoinRoot.mk G G.derivative)) :
    (D.extendAdjoinRoot hN G hu).IsIterative := by
  let E := D.extendAdjoinRoot hN G hu
  have hEN : E.IsNormalized := extendAdjoinRoot_isNormalized D hN G hu
  rw [show D.extendAdjoinRoot hN G hu = E from rfl, ← ofPowerSeriesAlgHom_taylorAlgHom E,
    isIterative_ofPowerSeriesAlgHom_iff]
  let Φ := E.taylorAlgHom
  let S := PowerSeries (PowerSeries (AdjoinRoot G))
  let ψ₁ : AdjoinRoot G →+* S := (PowerSeries.map Φ.toRingHom).comp Φ.toRingHom
  let ψ₂ : AdjoinRoot G →+* S :=
    (comulSeriesAlgHom (R := R) (A := AdjoinRoot G)).toRingHom.comp Φ.toRingHom
  let M : Ideal S :=
    Ideal.span {(PowerSeries.X : S), PowerSeries.C (PowerSeries.X : PowerSeries (AdjoinRoot G))}
  have hψA (a : A) : ψ₁ (AdjoinRoot.of G a) = ψ₂ (AdjoinRoot.of G a) := by
    ext j i
    have h1 : PowerSeries.coeff i (PowerSeries.coeff j (ψ₁ (AdjoinRoot.of G a))) =
        AdjoinRoot.of G (D i (D j a)) := by
      simp [ψ₁, Φ, E]
    have h2 : PowerSeries.coeff i (PowerSeries.coeff j (ψ₂ (AdjoinRoot.of G a))) =
        (i + j).choose i • AdjoinRoot.of G (D (i + j) a) := by
      change PowerSeries.coeff i
        (PowerSeries.coeff j (comulSeriesAlgHom (R := R) (Φ (AdjoinRoot.of G a)))) = _
      rw [coeff_coeff_comulSeriesAlgHom, coeff_taylorAlgHom]
      simp [E]
    rw [h1, h2, hIt i j a, map_nsmul]
  let Φ_AA : A →+* S := ψ₁.comp (AdjoinRoot.of G)
  let P : S[X] := G.map Φ_AA
  have hcomp₂ : ψ₂.comp (AdjoinRoot.of G) = Φ_AA := (RingHom.ext hψA).symm
  have heval₁ : P.eval (ψ₁ (AdjoinRoot.root G)) = 0 := by
    have h0 := congr_arg ψ₁ (AdjoinRoot.eval₂_root G)
    rw [Polynomial.hom_eval₂, map_zero, ← Polynomial.eval_map] at h0
    exact h0
  have heval₂ : P.eval (ψ₂ (AdjoinRoot.root G)) = 0 := by
    have h0 := congr_arg ψ₂ (AdjoinRoot.eval₂_root G)
    rw [Polynomial.hom_eval₂, map_zero, hcomp₂, ← Polynomial.eval_map] at h0
    exact h0
  have hunit : IsUnit (P.derivative.eval (ψ₂ (AdjoinRoot.root G))) := by
    let cc : S →+* AdjoinRoot G :=
      PowerSeries.constantCoeff.comp PowerSeries.constantCoeff
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (cc (P.derivative.eval (ψ₂ (AdjoinRoot.root G))))
    rw [map_eval_eq_eval_map cc P.derivative, ← Polynomial.derivative_map, Polynomial.map_map]
    have hccA : cc.comp Φ_AA = AdjoinRoot.of G := by
      ext a
      change PowerSeries.constantCoeff (PowerSeries.constantCoeff (Φ_AA a)) = AdjoinRoot.of G a
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [Φ_AA, ψ₁, Φ, E, hN.apply_zero]
    have hcc_s : cc (ψ₂ (AdjoinRoot.root G)) = AdjoinRoot.root G := by
      change PowerSeries.constantCoeff (PowerSeries.constantCoeff (ψ₂ (AdjoinRoot.root G))) =
        AdjoinRoot.root G
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      change PowerSeries.coeff 0
        (PowerSeries.coeff 0 (comulSeriesAlgHom (R := R) (Φ (AdjoinRoot.root G)))) = _
      rw [coeff_coeff_comulSeriesAlgHom, coeff_taylorAlgHom, hEN.apply_zero]
      simp
    rw [hccA, hcc_s, Polynomial.derivative_map, Polynomial.eval_map, eval₂_of_root_eq]
    exact hu
  let s₁ := ψ₁ (AdjoinRoot.root G)
  let s₂ := ψ₂ (AdjoinRoot.root G)
  have hmod : ∀ n : ℕ, s₁ - s₂ ∈ M ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      rw [pow_one]
      have h00 : PowerSeries.constantCoeff (PowerSeries.constantCoeff (s₁ - s₂)) = 0 := by
        rw [map_sub, map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
          ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hs1 : PowerSeries.coeff 0 (PowerSeries.coeff 0 s₁) = AdjoinRoot.root G := by
          simp [s₁, ψ₁, Φ, hEN.apply_zero]
        have hs2 : PowerSeries.coeff 0 (PowerSeries.coeff 0 s₂) = AdjoinRoot.root G := by
          change PowerSeries.coeff 0
            (PowerSeries.coeff 0 (comulSeriesAlgHom (R := R) (Φ (AdjoinRoot.root G)))) = _
          rw [coeff_coeff_comulSeriesAlgHom, coeff_taylorAlgHom, hEN.apply_zero]
          simp
        rw [hs1, hs2, sub_self]
      have hd1 : (s₁ - s₂) - PowerSeries.C (PowerSeries.constantCoeff (s₁ - s₂)) ∈
          Ideal.span {(PowerSeries.X : S)} := by
        rw [Ideal.mem_span_singleton, ← pow_one (PowerSeries.X : S), PowerSeries.X_pow_dvd_iff]
        intro m hm
        obtain rfl : m = 0 := by omega
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hd2 : PowerSeries.constantCoeff (s₁ - s₂) ∈
          Ideal.span {(PowerSeries.X : PowerSeries (AdjoinRoot G))} := by
        rw [Ideal.mem_span_singleton, ← pow_one (PowerSeries.X : PowerSeries (AdjoinRoot G)),
          PowerSeries.X_pow_dvd_iff]
        intro m hm
        obtain rfl : m = 0 := by omega
        simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using h00
      have hd3 : PowerSeries.C (PowerSeries.constantCoeff (s₁ - s₂)) ∈
          Ideal.span {PowerSeries.C (PowerSeries.X : PowerSeries (AdjoinRoot G))} := by
        obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hd2
        rw [hv, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      rw [show s₁ - s₂ = ((s₁ - s₂) - PowerSeries.C (PowerSeries.constantCoeff (s₁ - s₂))) +
          PowerSeries.C (PowerSeries.constantCoeff (s₁ - s₂)) by ring]
      exact Ideal.add_mem _ (Ideal.span_mono (by simp) hd1)
        (Ideal.span_mono (by simp) hd3)
    | succ n ih =>
      obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add P s₂ (s₁ - s₂)
      rw [add_sub_cancel, heval₁, heval₂, add_zero] at hc
      have hsq : (s₁ - s₂) ^ 2 ∈ M ^ (n + 2) :=
        Ideal.pow_le_pow_right (by omega : n + 2 ≤ (n + 1) + (n + 1))
          (pow_add M (n + 1) (n + 1) ▸ sq (s₁ - s₂) ▸ Ideal.mul_mem_mul ih ih)
      have hprod : P.derivative.eval s₂ * (s₁ - s₂) ∈ M ^ (n + 2) := by
        rw [show P.derivative.eval s₂ * (s₁ - s₂) = -(c * (s₁ - s₂) ^ 2) by linear_combination hc]
        exact Submodule.neg_mem _ (Ideal.mul_mem_left _ _ hsq)
      obtain ⟨v, hv⟩ := hunit.exists_left_inv
      rw [show s₁ - s₂ = v * (P.derivative.eval s₂ * (s₁ - s₂)) by
        rw [← mul_assoc, hv, one_mul]]
      exact Ideal.mul_mem_left _ _ hprod
  have hs_eq : s₁ = s₂ := by
    ext j i
    have hc := coeff_coeff_eq_zero_of_mem_pow (hmod (i + j)) i j (by omega)
    rw [map_sub, map_sub] at hc
    exact sub_eq_zero.mp hc
  exact AdjoinRoot.ringHom_ext (RingHom.ext hψA) hs_eq

end AdjoinRootExtension

end HigherDerivation
end Algebra
