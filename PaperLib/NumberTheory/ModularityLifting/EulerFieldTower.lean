module

public import PaperLib.NumberTheory.ModularityLifting.RealClassFormula
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Galois

import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius

/-!
# Cyclotomic Euler System Field Tower and Galois Structure

This module constructs the Rubin–Kolyvagin cyclotomic Euler system tower over `K⁺ = ℚ(ζ_p)⁺`
explicitly inside `ℂ`, avoiding dependent-type transport across varying conductors:

* `eulerFullField p S = ℚ(ζ_p · ∏_{ℓ ∈ S} ζ_ℓ)` (`L_S`),
* `eulerRealField p S = ℚ(ζ_p + ζ_p⁻¹, {ζ_ℓ : ℓ ∈ S})` (`K_S = L_S^{⟨τ_p⟩}`),
  identified with `realCyclotomicField p` at `S = ∅` via `eulerRealEquivEmpty`,
* relative Galois equivalences `eulerGalRelEquiv` (`(ZMod (eulerCond S))ˣ ≃* Gal(K_S / K_∅)`)
  and `eulerGalInsertEquiv` (`(ZMod q)ˣ ≃* Gal(K_{insert q S} / K_S)`),
* arithmetic Frobenius `eulerFrob` at primes `q ∉ insert p S` (`eulerFrob_spec_mod_prime`),
* triviality of `p`-power roots of unity in `eulerRealField p S`
  (`rootsOfUnity_eulerRealField_trivial`).
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open IsCyclotomicExtension.Rat TauCeti TauCeti.NumberField
open scoped NumberField

public section

namespace Iwasawa

/-! ### 1. Squarefree Prime Conductors and Complex Roots of Unity -/

/-- A finite set of primes distinct from `p`. -/
def IsDistinctPrimeSet (p : ℕ) (S : Finset ℕ) : Prop :=
  ∀ ℓ ∈ S, ℓ.Prime ∧ ℓ ≠ p

/-- A finite set of primes `ℓ` satisfying `M ∣ ℓ - 1`. -/
def IsEulerPrimeSet (M : ℕ) (S : Finset ℕ) : Prop :=
  ∀ ℓ ∈ S, ℓ.Prime ∧ M ∣ ℓ - 1

lemma IsEulerPrimeSet.toDistinctPrimeSet {p M : ℕ} [hp : Fact p.Prime] (hM : p ∣ M)
    {S : Finset ℕ} (hS : IsEulerPrimeSet M S) : IsDistinctPrimeSet p S := by
  intro ℓ hℓ
  obtain ⟨hℓp, hMdvd⟩ := hS ℓ hℓ
  refine ⟨hℓp, ?_⟩
  intro h
  rw [h] at hMdvd
  have hpdvd : p ∣ p - 1 := hM.trans hMdvd
  have h1 : p ∣ 1 := by
    have hsub : p - (p - 1) = 1 := by have := hp.out.two_le; omega
    rw [← hsub]
    exact Nat.dvd_sub (dvd_refl p) hpdvd
  exact hp.out.not_dvd_one h1

lemma IsDistinctPrimeSet.empty (p : ℕ) : IsDistinctPrimeSet p ∅ :=
  fun _ h ↦ absurd h (Finset.notMem_empty _)

lemma IsDistinctPrimeSet.subset {p : ℕ} {S T : Finset ℕ} (hT : IsDistinctPrimeSet p T)
    (hST : S ⊆ T) : IsDistinctPrimeSet p S :=
  fun ℓ hℓ ↦ hT ℓ (hST hℓ)

lemma IsDistinctPrimeSet.insert {p q : ℕ} {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p)
    (hS : IsDistinctPrimeSet p S) : IsDistinctPrimeSet p (insert q S) := by
  intro ℓ hℓ
  rcases Finset.mem_insert.mp hℓ with rfl | hℓS
  · exact ⟨hq, hqp⟩
  · exact hS ℓ hℓS

lemma IsDistinctPrimeSet.erase {p q : ℕ} {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) :
    IsDistinctPrimeSet p (S.erase q) :=
  hS.subset (Finset.erase_subset q S)

lemma IsDistinctPrimeSet.prime_of_mem {p ℓ : ℕ} {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hℓ : ℓ ∈ S) : ℓ.Prime :=
  (hS ℓ hℓ).1

lemma IsDistinctPrimeSet.ne_p_of_mem {p ℓ : ℕ} {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hℓ : ℓ ∈ S) : ℓ ≠ p :=
  (hS ℓ hℓ).2

lemma IsEulerPrimeSet.prime_of_mem {M ℓ : ℕ} {S : Finset ℕ}
    (hS : IsEulerPrimeSet M S) (hℓ : ℓ ∈ S) : ℓ.Prime :=
  (hS ℓ hℓ).1

lemma IsEulerPrimeSet.dvd_sub_one_of_mem {M ℓ : ℕ} {S : Finset ℕ}
    (hS : IsEulerPrimeSet M S) (hℓ : ℓ ∈ S) : M ∣ ℓ - 1 :=
  (hS ℓ hℓ).2

lemma IsEulerPrimeSet.empty (M : ℕ) : IsEulerPrimeSet M ∅ :=
  fun _ h ↦ absurd h (Finset.notMem_empty _)

lemma IsEulerPrimeSet.subset {M : ℕ} {S T : Finset ℕ} (hT : IsEulerPrimeSet M T)
    (hST : S ⊆ T) : IsEulerPrimeSet M S :=
  fun ℓ hℓ ↦ hT ℓ (hST hℓ)

lemma IsEulerPrimeSet.insert {M q : ℕ} {S : Finset ℕ} (hq : q.Prime) (hMq : M ∣ q - 1)
    (hS : IsEulerPrimeSet M S) : IsEulerPrimeSet M (insert q S) := by
  intro ℓ hℓ
  rcases Finset.mem_insert.mp hℓ with rfl | hℓS
  · exact ⟨hq, hMq⟩
  · exact hS ℓ hℓS

lemma IsEulerPrimeSet.erase {M q : ℕ} {S : Finset ℕ} (hS : IsEulerPrimeSet M S) :
    IsEulerPrimeSet M (S.erase q) :=
  hS.subset (Finset.erase_subset q S)

/-- The squarefree conductor `∏ ℓ ∈ S, ℓ`. -/
def eulerCond (S : Finset ℕ) : ℕ := ∏ ℓ ∈ S, ℓ

@[simp]
lemma eulerCond_empty : eulerCond ∅ = 1 := Finset.prod_empty

lemma eulerCond_insert {q : ℕ} {S : Finset ℕ} (hqS : q ∉ S) :
    eulerCond (insert q S) = q * eulerCond S :=
  Finset.prod_insert hqS

lemma eulerCond_pos {p : ℕ} {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) :
    0 < eulerCond S :=
  Finset.prod_pos fun ℓ hℓ ↦ (hS ℓ hℓ).1.pos

lemma eulerCond_ne_zero {p : ℕ} {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) :
    eulerCond S ≠ 0 :=
  (eulerCond_pos hS).ne'

lemma dvd_eulerCond_of_mem {S : Finset ℕ} {ℓ : ℕ} (hℓ : ℓ ∈ S) : ℓ ∣ eulerCond S :=
  Finset.dvd_prod_of_mem _ hℓ

lemma eulerCond_dvd_of_subset {S T : Finset ℕ} (hST : S ⊆ T) : eulerCond S ∣ eulerCond T :=
  Finset.prod_dvd_prod_of_subset S T id hST

lemma coprime_of_prime_not_mem_eulerCond {p q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hqS : q ∉ S) : q.Coprime (eulerCond S) := by
  refine Nat.Coprime.prod_right fun ℓ hℓ ↦ ?_
  exact (Nat.coprime_primes hq (hS ℓ hℓ).1).mpr fun h ↦ hqS (h ▸ hℓ)

lemma coprime_p_eulerCond {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : p.Coprime (eulerCond S) :=
  coprime_of_prime_not_mem_eulerCond hp.out hS fun hpS ↦ (hS p hpS).2 rfl

lemma not_dvd_eulerCond_of_not_mem {p q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hqS : q ∉ S) : ¬ q ∣ eulerCond S :=
  hq.coprime_iff_not_dvd.mp (coprime_of_prime_not_mem_eulerCond hq hS hqS)

lemma eulerCond_totient_insert {p q : ℕ} (hq : q.Prime) {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hqS : q ∉ S) :
    (eulerCond (insert q S)).totient = (q - 1) * (eulerCond S).totient := by
  rw [eulerCond_insert hqS, Nat.totient_mul (coprime_of_prime_not_mem_eulerCond hq hS hqS),
    Nat.totient_prime hq]

/-- The canonical complex `n`-th root of unity `exp(2πi / n)`. -/
noncomputable def zetaComplex (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / n)

lemma zetaComplex_eq_exp (n : ℕ) :
    zetaComplex n = Complex.exp (2 * Real.pi * Complex.I / n) := by rfl

/-- Product `∏ ℓ ∈ S, zetaComplex ℓ`. -/
noncomputable def zetaProd (S : Finset ℕ) : ℂ :=
  ∏ ℓ ∈ S, zetaComplex ℓ

lemma isPrimitiveRoot_zetaComplex {n : ℕ} (hn : n ≠ 0) :
    IsPrimitiveRoot (zetaComplex n) n :=
  Complex.isPrimitiveRoot_exp n hn

@[simp]
lemma zetaProd_empty : zetaProd ∅ = 1 := Finset.prod_empty

lemma zetaProd_insert {q : ℕ} {S : Finset ℕ} (hqS : q ∉ S) :
    zetaProd (insert q S) = zetaComplex q * zetaProd S :=
  Finset.prod_insert hqS

lemma isPrimitiveRoot_mul_of_coprime {a b : ℂ} {m n : ℕ}
    (ha : IsPrimitiveRoot a m) (hb : IsPrimitiveRoot b n) (hcop : m.Coprime n) :
    IsPrimitiveRoot (a * b) (m * n) := by
  rw [IsPrimitiveRoot.iff_orderOf]
  have h1 := (Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rwa [← ha.eq_orderOf, ← hb.eq_orderOf])
  rw [h1, ← ha.eq_orderOf, ← hb.eq_orderOf]

lemma isPrimitiveRoot_zetaProd {p : ℕ} {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) :
    IsPrimitiveRoot (zetaProd S) (eulerCond S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [zetaProd_empty, eulerCond_empty]
    exact IsPrimitiveRoot.one
  | @insert q S hqS ih =>
    have hq : q.Prime := (hS q (Finset.mem_insert_self q S)).1
    have hS' : IsDistinctPrimeSet p S := hS.subset (Finset.subset_insert q S)
    rw [zetaProd_insert hqS, eulerCond_insert hqS]
    exact isPrimitiveRoot_mul_of_coprime
      (isPrimitiveRoot_zetaComplex hq.ne_zero) (ih hS')
      (coprime_of_prime_not_mem_eulerCond hq hS' hqS)

lemma isPrimitiveRoot_zeta_mul_zetaProd {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) :
    IsPrimitiveRoot (zetaComplex p * zetaProd S) (p * eulerCond S) :=
  isPrimitiveRoot_mul_of_coprime
    (isPrimitiveRoot_zetaComplex hp.out.ne_zero) (isPrimitiveRoot_zetaProd hS)
    (coprime_p_eulerCond hS)

/-! ### 2. The Cyclotomic and Real-Subfield Tower Inside `ℂ` -/

/-- The full cyclotomic field `ℚ(ζ_p · ∏_{ℓ ∈ S} ζ_ℓ)` inside `ℂ`. -/
noncomputable def eulerFullField (p : ℕ) (S : Finset ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zetaComplex p * zetaProd S}

/-- The Kolyvagin real-base layer `K_S = ℚ(ζ_p + ζ_p⁻¹, {ζ_ℓ : ℓ ∈ S})` inside `ℂ`. -/
noncomputable def eulerRealField (p : ℕ) (S : Finset ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ
    (insert (zetaComplex p + (zetaComplex p)⁻¹) (zetaComplex '' (S : Set ℕ)))

lemma isCyclotomicExtension_eulerFullField {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) :
    IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  exact (isPrimitiveRoot_zeta_mul_zetaProd hS).isCyclotomicExtension_adjoin_singleton

lemma numberField_eulerFullField {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : NumberField (eulerFullField p S) := by
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : FiniteDimensional ℚ (eulerFullField p S) :=
    IsCyclotomicExtension.finiteDimensional {p * eulerCond S} ℚ _
  exact NumberField.mk

lemma eulerFullField_eq_adjoin_nth_roots {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) :
    eulerFullField p S = IntermediateField.adjoin ℚ {b : ℂ | b ^ (p * eulerCond S) = 1} := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  exact (isPrimitiveRoot_zeta_mul_zetaProd hS).adjoin_singleton_eq_adjoin_nth_roots

lemma mem_eulerFullField_of_pow_eq_one {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) {b : ℂ} (hb : b ^ (p * eulerCond S) = 1) :
    b ∈ eulerFullField p S := by
  rw [eulerFullField_eq_adjoin_nth_roots hS]
  exact IntermediateField.subset_adjoin ℚ _ hb

lemma zetaComplex_p_mem_eulerFullField {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : zetaComplex p ∈ eulerFullField p S := by
  refine mem_eulerFullField_of_pow_eq_one hS ?_
  rw [pow_mul, (isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_eq_one, one_pow]

lemma zetaComplex_mem_eulerFullField {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) {ℓ : ℕ} (hℓ : ℓ ∈ S) :
    zetaComplex ℓ ∈ eulerFullField p S := by
  refine mem_eulerFullField_of_pow_eq_one hS ?_
  obtain ⟨k, hk⟩ := dvd_eulerCond_of_mem hℓ
  have hk' : p * eulerCond S = ℓ * (p * k) := by rw [hk]; ring
  rw [hk', pow_mul, (isPrimitiveRoot_zetaComplex (hS ℓ hℓ).1.ne_zero).pow_eq_one, one_pow]

lemma eulerFullField_mono {p : ℕ} [hp : Fact p.Prime] {S T : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hT : IsDistinctPrimeSet p T) (hST : S ⊆ T) :
    eulerFullField p S ≤ eulerFullField p T := by
  rw [eulerFullField_eq_adjoin_nth_roots hS, eulerFullField_eq_adjoin_nth_roots hT]
  refine IntermediateField.adjoin.mono ℚ _ _ fun b hb ↦ ?_
  obtain ⟨k, hk⟩ := eulerCond_dvd_of_subset hST
  have hk' : p * eulerCond T = p * eulerCond S * k := by rw [hk]; ring
  have hb' : b ^ (p * eulerCond S) = 1 := hb
  change b ^ (p * eulerCond T) = 1
  rw [hk', pow_mul, hb', one_pow]

lemma eulerRealField_mono (p : ℕ) {S T : Finset ℕ} (hST : S ⊆ T) :
    eulerRealField p S ≤ eulerRealField p T := by
  refine IntermediateField.adjoin.mono ℚ _ _ ?_
  exact Set.insert_subset_insert
    (Set.image_mono (f := zetaComplex) (Finset.coe_subset.mpr hST))

lemma eulerRealField_le_eulerFullField {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : eulerRealField p S ≤ eulerFullField p S := by
  rw [eulerRealField, IntermediateField.adjoin_le_iff]
  rintro x (rfl | ⟨ℓ, hℓ, rfl⟩)
  · exact add_mem (zetaComplex_p_mem_eulerFullField hS)
      (inv_mem (zetaComplex_p_mem_eulerFullField hS))
  · exact zetaComplex_mem_eulerFullField hS hℓ

lemma zetaComplex_p_add_inv_mem_eulerRealField (p : ℕ) (S : Finset ℕ) :
    zetaComplex p + (zetaComplex p)⁻¹ ∈ eulerRealField p S :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)

lemma zetaComplex_mem_eulerRealField (p : ℕ) {S : Finset ℕ} {ℓ : ℕ} (hℓ : ℓ ∈ S) :
    zetaComplex ℓ ∈ eulerRealField p S :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨ℓ, hℓ, rfl⟩)

lemma zetaProd_mem_eulerRealField (p : ℕ) (S : Finset ℕ) :
    zetaProd S ∈ eulerRealField p S :=
  prod_mem fun _ hℓ ↦ zetaComplex_mem_eulerRealField p hℓ

lemma numberField_eulerRealField {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : NumberField (eulerRealField p S) := by
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  have : FiniteDimensional ℚ (eulerRealField p S) :=
    FiniteDimensional.of_injective
      (IntermediateField.inclusion (eulerRealField_le_eulerFullField hS)).toLinearMap
      (IntermediateField.inclusion (eulerRealField_le_eulerFullField hS)).injective
  exact NumberField.mk

/-! ### 3. Galois Groups, Chinese Remainder Decomposition, and Fixed-Field Identification -/

/-- Chinese Remainder multiplicative equivalence `(ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ`. -/
noncomputable def zmodUnitsProdEquiv {m n : ℕ} (hcop : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits

lemma zmodUnitsProdEquiv_fst {m n : ℕ} (hcop : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (zmodUnitsProdEquiv hcop u).1 = ZMod.unitsMap (dvd_mul_right m n) u := by
  ext
  change (ZMod.chineseRemainder hcop (u : ZMod (m * n))).1 =
    ZMod.castHom (dvd_mul_right m n) (ZMod m) (u : ZMod (m * n))
  simp [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.fst_zmod_cast]

lemma zmodUnitsProdEquiv_snd {m n : ℕ} (hcop : m.Coprime n) (u : (ZMod (m * n))ˣ) :
    (zmodUnitsProdEquiv hcop u).2 = ZMod.unitsMap (dvd_mul_left n m) u := by
  ext
  change (ZMod.chineseRemainder hcop (u : ZMod (m * n))).2 =
    ZMod.castHom (dvd_mul_left n m) (ZMod n) (u : ZMod (m * n))
  simp [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.snd_zmod_cast]

private lemma pow_zmod_val_eq_of_dvd {M : Type*} [Monoid M] {d n : ℕ} [NeZero d] [NeZero n]
    (hdn : d ∣ n) {z : M} (hz : z ^ d = 1) (u : (ZMod n)ˣ) :
    z ^ (u : ZMod n).val = z ^ (ZMod.unitsMap hdn u : ZMod d).val := by
  have hcast : ((u : ZMod n).val : ZMod d) = ((ZMod.unitsMap hdn u : ZMod d).val : ZMod d) := by
    rw [ZMod.natCast_zmod_val, ← map_natCast (ZMod.castHom hdn (ZMod d)), ZMod.natCast_zmod_val]
    rfl
  have hmod : (u : ZMod n).val ≡ (ZMod.unitsMap hdn u : ZMod d).val [MOD d] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  rw [← Nat.mod_add_div (u : ZMod n).val d, pow_add, pow_mul, hz, one_pow, mul_one,
    ← Nat.mod_add_div (ZMod.unitsMap hdn u : ZMod d).val d, pow_add, pow_mul, hz, one_pow, mul_one,
    hmod]

lemma eulerFull_gal_apply_root {p : ℕ} {S : Finset ℕ}
    [NeZero (p * eulerCond S)]
    [IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S)]
    [NumberField (eulerFullField p S)]
    {d : ℕ} [NeZero d] (hd : d ∣ p * eulerCond S)
    (σ : Gal(eulerFullField p S/ℚ)) {z : eulerFullField p S} (hz : z ^ d = 1) :
    σ z = z ^
      (ZMod.unitsMap hd (galEquivZMod (p * eulerCond S) (eulerFullField p S) σ) : ZMod d).val := by
  have ⟨k, hk⟩ := hd
  have hzn : z ^ (p * eulerCond S) = 1 := by rw [hk, pow_mul, hz, one_pow]
  rw [galEquivZMod_apply_of_pow_eq (p * eulerCond S) (eulerFullField p S) σ hzn]
  exact pow_zmod_val_eq_of_dvd hd hz _

lemma isAbelianGalois_eulerFullField {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : IsAbelianGalois ℚ (eulerFullField p S) := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  have : IsGalois ℚ (eulerFullField p S) := IsCyclotomicExtension.isGalois {p * eulerCond S} ℚ _
  exact
    { toIsGalois := inferInstance
      is_comm := ⟨fun σ τ ↦ (galEquivZMod (p * eulerCond S) (eulerFullField p S)).injective (by
        rw [map_mul, map_mul]; exact mul_comm _ _)⟩ }

/-- The automorphism `τ_p ∈ Gal(eulerFullField p S/ℚ)` sending `ζ_p ↦ ζ_p⁻¹` and fixing `ζ_ℓ`
for all `ℓ ∈ S`. -/
noncomputable def eulerFullConj {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : Gal(eulerFullField p S/ℚ) :=
  let : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  let : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  let : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  (galEquivZMod (p * eulerCond S) (eulerFullField p S)).symm
    ((zmodUnitsProdEquiv (coprime_p_eulerCond hS)).symm (-1, 1))

private lemma val_neg_one_units (p : ℕ) [hp : Fact p.Prime] :
    ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
  rw [Units.val_neg, Units.val_one]
  have h : (-1 : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
    rw [Nat.cast_sub hp.out.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [h, ZMod.val_natCast_of_lt (Nat.sub_lt hp.out.pos Nat.one_pos)]

lemma eulerFullConj_zeta_p {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) :
    (eulerFullConj hS ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩ : ℂ) =
      (zetaComplex p)⁻¹ := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  let z : eulerFullField p S := ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩
  have hzp : z ^ p = 1 := Subtype.ext (isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_eq_one
  have h1 := eulerFull_gal_apply_root (dvd_mul_right p (eulerCond S)) (eulerFullConj hS) hzp
  have h2 : ZMod.unitsMap (dvd_mul_right p (eulerCond S))
      (galEquivZMod (p * eulerCond S) (eulerFullField p S) (eulerFullConj hS)) = -1 := by
    rw [eulerFullConj, MulEquiv.apply_symm_apply, ← zmodUnitsProdEquiv_fst (coprime_p_eulerCond hS),
      MulEquiv.apply_symm_apply]
  rw [h2] at h1
  have h3 := congrArg Subtype.val h1
  rw [val_neg_one_units p] at h3
  change (eulerFullConj hS z : ℂ) = (zetaComplex p) ^ (p - 1) at h3
  rw [h3]
  have hzpC : (zetaComplex p) ^ p = 1 := (isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_eq_one
  have hmul : (zetaComplex p) ^ (p - 1) * zetaComplex p = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hzpC]
  exact eq_inv_of_mul_eq_one_left hmul

lemma eulerFullConj_zeta_mem {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) {ℓ : ℕ} (hℓ : ℓ ∈ S) :
    (eulerFullConj hS ⟨zetaComplex ℓ, zetaComplex_mem_eulerFullField hS hℓ⟩ : ℂ) =
      zetaComplex ℓ := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
  let z : eulerFullField p S := ⟨zetaComplex ℓ, zetaComplex_mem_eulerFullField hS hℓ⟩
  have hze : z ^ eulerCond S = 1 := by
    apply Subtype.ext
    obtain ⟨k, hk⟩ := dvd_eulerCond_of_mem hℓ
    change (zetaComplex ℓ) ^ eulerCond S = 1
    rw [hk, pow_mul, (isPrimitiveRoot_zetaComplex (hS ℓ hℓ).1.ne_zero).pow_eq_one, one_pow]
  have h1 := eulerFull_gal_apply_root (dvd_mul_left (eulerCond S) p) (eulerFullConj hS) hze
  have h2 : ZMod.unitsMap (dvd_mul_left (eulerCond S) p)
      (galEquivZMod (p * eulerCond S) (eulerFullField p S) (eulerFullConj hS)) = 1 := by
    rw [eulerFullConj, MulEquiv.apply_symm_apply, ← zmodUnitsProdEquiv_snd (coprime_p_eulerCond hS),
      MulEquiv.apply_symm_apply]
  rw [h2] at h1
  have h3 := congrArg Subtype.val h1
  have hpow : (zetaComplex ℓ) ^ ((1 : (ZMod (eulerCond S))ˣ) : ZMod (eulerCond S)).val =
      zetaComplex ℓ := by
    by_cases h1e : eulerCond S = 1
    · exfalso
      have := (hS ℓ hℓ).1.two_le
      have := Nat.le_of_dvd (eulerCond_pos hS) (dvd_eulerCond_of_mem hℓ)
      omega
    · have : Fact (1 < eulerCond S) := ⟨by have := eulerCond_pos hS; omega⟩
      simp [ZMod.val_one]
  exact h3.trans hpow

lemma eulerFullConj_sq {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : eulerFullConj hS ^ 2 = 1 := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  apply (galEquivZMod (p * eulerCond S) (eulerFullField p S)).injective
  rw [map_pow, map_one, eulerFullConj, MulEquiv.apply_symm_apply, ← map_pow]
  have hsq : ((-1, 1) : (ZMod p)ˣ × (ZMod (eulerCond S))ˣ) ^ 2 = 1 := by
    ext <;> simp
  rw [hsq, map_one]

lemma eulerFullConj_ne_one {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : eulerFullConj hS ≠ 1 := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  intro h
  have h1 := congrArg (zmodUnitsProdEquiv (coprime_p_eulerCond hS))
    (congrArg (galEquivZMod (p * eulerCond S) (eulerFullField p S)) h)
  rw [eulerFullConj, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_one, map_one] at h1
  have h2 : (-1 : (ZMod p)ˣ) = 1 := congrArg Prod.fst h1
  have h3 : ((-1 : (ZMod p)ˣ) : ZMod p) = ((1 : (ZMod p)ˣ) : ZMod p) := congrArg Units.val h2
  have h4 : (2 : ZMod p) = 0 := by
    have h3' : (-1 : ZMod p) = 1 := h3
    linear_combination -h3'
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h4)
  have := Nat.le_of_dvd (by decide) hdvd
  omega

/-- `eulerRealField p S` viewed as an intermediate field of `eulerFullField p S`. -/
noncomputable def eulerRealInFull {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : IntermediateField ℚ (eulerFullField p S) :=
  (eulerRealField p S).restrict (eulerRealField_le_eulerFullField hS)

/-- Canonical `ℚ`-algebra isomorphism `eulerRealField p S ≃ₐ[ℚ] eulerRealInFull hS`. -/
noncomputable def eulerRealInFullEquiv {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : eulerRealField p S ≃ₐ[ℚ] eulerRealInFull hS :=
  IntermediateField.restrictAlgEquiv (eulerRealField_le_eulerFullField hS)

lemma mem_eulerRealInFull_iff {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (x : eulerFullField p S) :
    x ∈ eulerRealInFull hS ↔ (x : ℂ) ∈ eulerRealField p S :=
  IntermediateField.mem_restrict _ _

lemma eulerRealInFull_eq_fixedField {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) :
    eulerRealInFull hS =
      IntermediateField.fixedField (Subgroup.zpowers (eulerFullConj hS)) := by
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  have : IsAbelianGalois ℚ (eulerFullField p S) := isAbelianGalois_eulerFullField hS
  let L := eulerFullField p S
  let K : IntermediateField ℚ L := eulerRealInFull hS
  let H : Subgroup Gal(L/ℚ) := Subgroup.zpowers (eulerFullConj hS)
  let F : IntermediateField ℚ L := IntermediateField.fixedField H
  have hK_le_F : K ≤ F := by
    intro x hx
    rw [IntermediateField.mem_fixedField_iff]
    have hx_real : (x : ℂ) ∈ eulerRealField p S :=
      (IntermediateField.mem_restrict (eulerRealField_le_eulerFullField hS) x).mp hx
    have hfix_gen : eulerRealField p S ≤ F.map L.val := by
      rw [eulerRealField, IntermediateField.adjoin_le_iff]
      rintro c (rfl | ⟨ℓ, hℓ, rfl⟩)
      · refine ⟨⟨zetaComplex p + (zetaComplex p)⁻¹,
          add_mem (zetaComplex_p_mem_eulerFullField hS)
            (inv_mem (zetaComplex_p_mem_eulerFullField hS))⟩, ?_, rfl⟩
        change _ ∈ IntermediateField.fixedField H
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        rw [Subgroup.mem_zpowers_iff] at hg
        obtain ⟨n, rfl⟩ := hg
        let aL : L := ⟨zetaComplex p + (zetaComplex p)⁻¹,
          add_mem (zetaComplex_p_mem_eulerFullField hS)
            (inv_mem (zetaComplex_p_mem_eulerFullField hS))⟩
        suffices h1 : eulerFullConj hS aL = aL by
          induction n using Int.induction_on with
          | zero => simp
          | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, h1, ih]
          | pred m ih =>
            rw [zpow_sub_one, AlgEquiv.mul_apply]
            have hinv : (eulerFullConj hS)⁻¹ aL = aL :=
              (eulerFullConj hS).injective
                (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, h1])
            rw [hinv, ih]
        apply Subtype.ext
        have hz := eulerFullConj_zeta_p hS
        have hz' : (eulerFullConj hS ⟨(zetaComplex p)⁻¹,
            inv_mem (zetaComplex_p_mem_eulerFullField hS)⟩ : ℂ) = zetaComplex p := by
          have : (⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hS)⟩ : L) =
              (⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩ : L)⁻¹ := rfl
          rw [this, map_inv₀]
          change ((eulerFullConj hS ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩ : ℂ))⁻¹ = _
          rw [hz, inv_inv]
        change (eulerFullConj hS (⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩ +
            ⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hS)⟩) : ℂ) = _
        rw [map_add]
        change (eulerFullConj hS ⟨zetaComplex p, _⟩ : ℂ) +
            (eulerFullConj hS ⟨(zetaComplex p)⁻¹, _⟩ : ℂ) = _
        rw [hz, hz', add_comm]
      · refine ⟨⟨zetaComplex ℓ, zetaComplex_mem_eulerFullField hS hℓ⟩, ?_, rfl⟩
        change _ ∈ IntermediateField.fixedField H
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        rw [Subgroup.mem_zpowers_iff] at hg
        obtain ⟨n, rfl⟩ := hg
        have h1 : eulerFullConj hS ⟨zetaComplex ℓ, zetaComplex_mem_eulerFullField hS hℓ⟩ =
            ⟨zetaComplex ℓ, zetaComplex_mem_eulerFullField hS hℓ⟩ :=
          Subtype.ext (eulerFullConj_zeta_mem hS hℓ)
        induction n using Int.induction_on with
        | zero => simp
        | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, h1, ih]
        | pred m ih =>
          rw [zpow_sub_one, AlgEquiv.mul_apply]
          have hinv : (eulerFullConj hS)⁻¹ ⟨zetaComplex ℓ, zetaComplex_mem_eulerFullField hS hℓ⟩ =
              ⟨zetaComplex ℓ, zetaComplex_mem_eulerFullField hS hℓ⟩ :=
            (eulerFullConj hS).injective
              (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, h1])
          rw [hinv, ih]
    obtain ⟨y, hyF, hyx⟩ := hfix_gen hx_real
    have hxy : x = y := Subtype.ext hyx.symm
    rw [hxy]
    exact (IntermediateField.mem_fixedField_iff H y).mp hyF
  have hord : orderOf (eulerFullConj hS) = 2 := by
    have hdvd : orderOf (eulerFullConj hS) ∣ 2 := orderOf_dvd_of_pow_eq_one (eulerFullConj_sq hS)
    have hne1 : orderOf (eulerFullConj hS) ≠ 1 :=
      mt orderOf_eq_one_iff.mp (eulerFullConj_ne_one hp3 hS)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd h1 hne1
    · exact h2
  have hF_deg : Module.finrank F L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card H, Nat.card_zpowers, hord]
  let zL : L := ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩
  have hadj_top : IntermediateField.adjoin K ({zL} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_mem : (x : ℂ) ∈ IntermediateField.adjoin ℚ {zetaComplex p * zetaProd S} := x.2
    have hle : eulerFullField p S ≤
        ((IntermediateField.adjoin K ({zL} : Set L)).restrictScalars ℚ).map L.val := by
      rw [eulerFullField, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      refine ⟨zL * ⟨zetaProd S, (eulerRealField_le_eulerFullField hS)
        (zetaProd_mem_eulerRealField p S)⟩, ?_, rfl⟩
      exact mul_mem (IntermediateField.subset_adjoin K {zL} rfl)
        ((IntermediateField.adjoin K {zL}).algebraMap_mem
          ⟨⟨zetaProd S, (eulerRealField_le_eulerFullField hS)
            (zetaProd_mem_eulerRealField p S)⟩,
            (IntermediateField.mem_restrict _ _).mpr (zetaProd_mem_eulerRealField p S)⟩)
    obtain ⟨y, hy, hyx⟩ := hle hx_mem
    have : y = x := Subtype.ext hyx
    rwa [← this]
  let aK : K := ⟨⟨zetaComplex p + (zetaComplex p)⁻¹,
    (eulerRealField_le_eulerFullField hS) (zetaComplex_p_add_inv_mem_eulerRealField p S)⟩,
    (IntermediateField.mem_restrict _ _).mpr (zetaComplex_p_add_inv_mem_eulerRealField p S)⟩
  let P : K[X] := X ^ 2 - C aK * X + 1
  have hP_monic : P.Monic := by
    have hdeg : (C aK * X).natDegree < (X ^ 2 : K[X]).natDegree := by
      rw [natDegree_X_pow]
      calc (C aK * X).natDegree ≤ (C aK).natDegree + X.natDegree := natDegree_mul_le
        _ = 0 + 1 := by simp
        _ < 2 := by decide
    have hsub : (X ^ 2 - C aK * X).Monic :=
      (monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree hdeg)
    have hdeg1 : (1 : K[X]).natDegree < (X ^ 2 - C aK * X).natDegree := by
      rw [natDegree_one, natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]; decide
    exact hsub.add_of_left (Polynomial.degree_lt_degree hdeg1)
  have hP_deg : P.natDegree = 2 := by
    have hdeg : (C aK * X).natDegree < (X ^ 2 : K[X]).natDegree := by
      rw [natDegree_X_pow]
      calc (C aK * X).natDegree ≤ (C aK).natDegree + X.natDegree := natDegree_mul_le
        _ = 0 + 1 := by simp
        _ < 2 := by decide
    have hdeg1 : (1 : K[X]).natDegree < (X ^ 2 - C aK * X).natDegree := by
      rw [natDegree_one, natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]; decide
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg1,
      natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_X_pow]
  have hP_root : aeval zL P = 0 := by
    apply Subtype.ext
    simp only [P, aK, zL, map_add, map_sub, map_pow, map_mul, map_one, aeval_X, aeval_C]
    change (zetaComplex p) ^ 2 - (zetaComplex p + (zetaComplex p)⁻¹) * zetaComplex p + 1 = 0
    have hne : zetaComplex p ≠ 0 :=
      (isPrimitiveRoot_zetaComplex hp.out.ne_zero).ne_zero hp.out.ne_zero
    field_simp [hne]; ring
  have hK_deg_le : Module.finrank K L ≤ 2 := by
    have h1 : Module.finrank K (IntermediateField.adjoin K ({zL} : Set L)) =
        (minpoly K zL).natDegree :=
      IntermediateField.adjoin.finrank (IsIntegral.of_finite K zL)
    have h2 : Module.finrank K L =
        Module.finrank K (IntermediateField.adjoin K ({zL} : Set L)) := by
      rw [hadj_top]; exact (IntermediateField.topEquiv.toLinearEquiv.finrank_eq).symm
    rw [h2, h1]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd K zL hP_root) hP_monic.ne_zero).trans_eq
      hP_deg
  have hKF_eq : Module.finrank ℚ K = Module.finrank ℚ F := by
    have hmK := Module.finrank_mul_finrank ℚ K L
    have hmF := Module.finrank_mul_finrank ℚ F L
    rw [hF_deg] at hmF
    have hle : Module.finrank ℚ K ≤ Module.finrank ℚ F :=
      Submodule.finrank_mono (show K.toSubmodule ≤ F.toSubmodule from hK_le_F)
    have hge : Module.finrank ℚ F * 2 ≤ Module.finrank ℚ K * 2 := by
      calc Module.finrank ℚ F * 2 = Module.finrank ℚ L := hmF
        _ = Module.finrank ℚ K * Module.finrank K L := hmK.symm
        _ ≤ Module.finrank ℚ K * 2 := Nat.mul_le_mul_left _ hK_deg_le
    omega
  have hsub : K.toSubmodule = F.toSubmodule :=
    Submodule.eq_of_le_of_finrank_eq hK_le_F hKF_eq
  exact SetLike.ext fun x ↦ SetLike.ext_iff.mp hsub x

lemma isAbelianGalois_eulerRealField {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : IsAbelianGalois ℚ (eulerRealField p S) := by
  have : IsAbelianGalois ℚ (eulerFullField p S) := isAbelianGalois_eulerFullField hS
  have : IsAbelianGalois ℚ (eulerRealInFull hS) :=
    IsAbelianGalois.of_algHom (eulerRealInFull hS).val
  exact IsAbelianGalois.of_algHom
    (IntermediateField.restrictAlgEquiv (eulerRealField_le_eulerFullField hS)).toAlgHom

lemma finrank_eulerFullField_over_eulerRealInFull {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) :
    Module.finrank (eulerRealInFull hS) (eulerFullField p S) = 2 := by
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  have : IsAbelianGalois ℚ (eulerFullField p S) := isAbelianGalois_eulerFullField hS
  rw [eulerRealInFull_eq_fixedField hp3 hS, IntermediateField.finrank_fixedField_eq_card,
    Nat.card_zpowers]
  have hdvd : orderOf (eulerFullConj hS) ∣ 2 := orderOf_dvd_of_pow_eq_one (eulerFullConj_sq hS)
  have hne1 : orderOf (eulerFullConj hS) ≠ 1 :=
    mt orderOf_eq_one_iff.mp (eulerFullConj_ne_one hp3 hS)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd h1 hne1
  · exact h2

lemma finrank_eulerRealField {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) :
    Module.finrank ℚ (eulerRealField p S) = (p - 1) / 2 * (eulerCond S).totient := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have hL : Module.finrank ℚ (eulerFullField p S) = (p - 1) * (eulerCond S).totient := by
    rw [IsCyclotomicExtension.Rat.finrank (p * eulerCond S) (eulerFullField p S),
      Nat.totient_mul (coprime_p_eulerCond hS), Nat.totient_prime hp.out]
  have hmul := Module.finrank_mul_finrank ℚ (eulerRealInFull hS) (eulerFullField p S)
  rw [finrank_eulerFullField_over_eulerRealInFull hp3 hS, hL] at hmul
  have heq : Module.finrank ℚ (eulerRealField p S) = Module.finrank ℚ (eulerRealInFull hS) :=
    (IntermediateField.restrictAlgEquiv
      (eulerRealField_le_eulerFullField hS)).toLinearEquiv.finrank_eq
  have heven : 2 * ((p - 1) / 2) = p - 1 := by
    rcases hp.out.odd_of_ne_two (by omega) with ⟨m, rfl⟩; omega
  rw [heq]
  have hmul' : Module.finrank ℚ (eulerRealInFull hS) * 2 =
      ((p - 1) / 2 * (eulerCond S).totient) * 2 := by
    calc Module.finrank ℚ (eulerRealInFull hS) * 2 = (p - 1) * (eulerCond S).totient := hmul
      _ = (2 * ((p - 1) / 2)) * (eulerCond S).totient := by rw [heven]
      _ = ((p - 1) / 2 * (eulerCond S).totient) * 2 := by ring
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul'

private lemma cyclotomicComplexEmbedding_mem_eulerRealEmpty (p : ℕ) [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (x : realCyclotomicField p) :
    cyclotomicComplexEmbedding p x.1 ∈ eulerRealField p ∅ := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let ι : CyclotomicField p ℚ →ₐ[ℚ] ℂ := cyclotomicComplexEmbedding p
  have hL0 : ι.fieldRange = eulerFullField p ∅ := by
    have hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have hy : y ∈ Algebra.adjoin ℚ ({IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)} :
          Set (CyclotomicField p ℚ)) := by
        rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; trivial
      refine Algebra.adjoin_induction (hx := hy) ?_ ?_ ?_ ?_
      · rintro _ rfl
        change ι _ ∈ _
        rw [cyclotomicComplexEmbedding_zeta]
        exact zetaComplex_p_mem_eulerFullField (IsDistinctPrimeSet.empty p)
      · intro q
        change ι _ ∈ _
        rw [ι.commutes]
        exact (eulerFullField p ∅).algebraMap_mem q
      · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
      · intro a b _ _ ha hb; rw [map_mul]; exact mul_mem ha hb
    · rw [eulerFullField, zetaProd_empty, mul_one, IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ),
        cyclotomicComplexEmbedding_zeta p⟩
  have hxL : ι x.1 ∈ eulerFullField p ∅ := hL0 ▸ ⟨x.1, rfl⟩
  let yL : eulerFullField p ∅ := ⟨ι x.1, hxL⟩
  suffices hy : yL ∈ eulerRealInFull (IsDistinctPrimeSet.empty p) by
    exact (IntermediateField.mem_restrict _ _).mp hy
  rw [eulerRealInFull_eq_fixedField hp3 (IsDistinctPrimeSet.empty p),
    IntermediateField.mem_fixedField_iff]
  have hcomm : ∀ z : CyclotomicField p ℚ,
      (eulerFullConj (IsDistinctPrimeSet.empty p) ⟨ι z, hL0 ▸ ⟨z, rfl⟩⟩ : ℂ) =
        ι (cyclotomicComplexConj p z) := by
    intro z
    have hζ := IsCyclotomicExtension.zeta_spec p ℚ (CyclotomicField p ℚ)
    have hz : z ∈ Algebra.adjoin ℚ ({IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)} :
        Set (CyclotomicField p ℚ)) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ]; trivial
    refine Algebra.adjoin_induction (hx := hz) ?_ ?_ ?_ ?_
    · rintro _ rfl
      have h1 : (⟨ι (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)),
          hL0 ▸ ⟨IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ), rfl⟩⟩ :
          eulerFullField p ∅) =
          ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField (IsDistinctPrimeSet.empty p)⟩ :=
        Subtype.ext (cyclotomicComplexEmbedding_zeta p)
      have hconj_ζ : cyclotomicComplexConj p
          (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) =
          (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ))⁻¹ := by
        have hpow : (IsCyclotomicExtension.zeta p ℚ (CyclotomicField p ℚ)) ^ p = 1 :=
          hζ.pow_eq_one
        have h2 := galEquivZMod_apply_of_pow_eq p (CyclotomicField p ℚ)
          (cyclotomicComplexConj p) hpow
        have h3 : galEquivZMod p (CyclotomicField p ℚ) (cyclotomicComplexConj p) = -1 := by
          rw [cyclotomicComplexConj_eq, MulEquiv.apply_symm_apply]
        rw [h3, val_neg_one_units p] at h2
        rw [h2]
        exact eq_inv_of_mul_eq_one_left
          (by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hpow])
      rw [h1, eulerFullConj_zeta_p, hconj_ζ, map_inv₀, cyclotomicComplexEmbedding_zeta]; rfl
    · intro q
      have hq : (⟨ι (algebraMap ℚ _ q), hL0 ▸ ⟨algebraMap ℚ _ q, rfl⟩⟩ : eulerFullField p ∅) =
          algebraMap ℚ (eulerFullField p ∅) q := Subtype.ext (ι.commutes q)
      rw [hq, AlgEquiv.commutes, AlgEquiv.commutes, ι.commutes]; rfl
    · intro a b _ _ ha hb
      have hadd : (⟨ι (a + b), hL0 ▸ ⟨a + b, rfl⟩⟩ : eulerFullField p ∅) =
          ⟨ι a, hL0 ▸ ⟨a, rfl⟩⟩ + ⟨ι b, hL0 ▸ ⟨b, rfl⟩⟩ := Subtype.ext (map_add ι a b)
      rw [hadd, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ha hb
    · intro a b _ _ ha hb
      have hmul : (⟨ι (a * b), hL0 ▸ ⟨a * b, rfl⟩⟩ : eulerFullField p ∅) =
          ⟨ι a, hL0 ▸ ⟨a, rfl⟩⟩ * ⟨ι b, hL0 ▸ ⟨b, rfl⟩⟩ := Subtype.ext (map_mul ι a b)
      rw [hmul, map_mul, map_mul, map_mul]
      exact congrArg₂ (· * ·) ha hb
  have hfix1 : eulerFullConj (IsDistinctPrimeSet.empty p) yL = yL := by
    apply Subtype.ext
    rw [hcomm x.1]
    have hxfix : cyclotomicComplexConj p x.1 = x.1 :=
      (IntermediateField.mem_fixedField_iff _ _).mp x.2 (cyclotomicComplexConj p)
        (Subgroup.mem_zpowers _)
    rw [hxfix]
  intro g hg
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  clear hg
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix1, ih]
  | pred m ih =>
    rw [zpow_sub_one, AlgEquiv.mul_apply]
    have hinv : (eulerFullConj (IsDistinctPrimeSet.empty p))⁻¹ yL = yL :=
      (eulerFullConj (IsDistinctPrimeSet.empty p)).injective
        (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hfix1])
    rw [hinv, ih]

private noncomputable def eulerRealHomEmpty (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    realCyclotomicField p →ₐ[ℚ] eulerRealField p ∅ :=
  { toFun := fun x ↦ ⟨cyclotomicComplexEmbedding p x.1,
      cyclotomicComplexEmbedding_mem_eulerRealEmpty p hp3 x⟩
    map_one' := Subtype.ext (map_one (cyclotomicComplexEmbedding p))
    map_mul' := fun x y ↦ Subtype.ext (map_mul (cyclotomicComplexEmbedding p) x.1 y.1)
    map_zero' := Subtype.ext (map_zero (cyclotomicComplexEmbedding p))
    map_add' := fun x y ↦ Subtype.ext (map_add (cyclotomicComplexEmbedding p) x.1 y.1)
    commutes' := fun q ↦ Subtype.ext ((cyclotomicComplexEmbedding p).commutes q) }

/-- Canonical `ℚ`-algebra isomorphism `realCyclotomicField p ≃ₐ[ℚ] eulerRealField p ∅`. -/
noncomputable def eulerRealEquivEmpty (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    realCyclotomicField p ≃ₐ[ℚ] eulerRealField p ∅ :=
  AlgEquiv.ofBijective (eulerRealHomEmpty p hp3) <| by
    have : NumberField (eulerRealField p ∅) :=
      numberField_eulerRealField (IsDistinctPrimeSet.empty p)
    have hfin : Module.finrank ℚ (realCyclotomicField p) =
        Module.finrank ℚ (eulerRealField p ∅) := by
      rw [finrank_realCyclotomicField hp3,
        finrank_eulerRealField hp3 (IsDistinctPrimeSet.empty p),
        eulerCond_empty, Nat.totient_one, mul_one]
    have hinj := (eulerRealHomEmpty p hp3).injective
    exact ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (eulerRealHomEmpty p hp3).toLinearMap) hfin).mp hinj⟩

lemma eulerRealEquivEmpty_coe (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (x : realCyclotomicField p) :
    ((eulerRealEquivEmpty p hp3 x : eulerRealField p ∅) : ℂ) =
      cyclotomicComplexEmbedding p x.1 := by
  rfl

/-! ### 4. Relative Galois Actions and Arithmetic Frobenius on `eulerRealField` -/

/-- Canonical embedding of `eulerRealField p S` as an intermediate field of `eulerRealField p T`
for `S ⊆ T`. -/
noncomputable def eulerRealSub (p : ℕ) {S T : Finset ℕ} (hST : S ⊆ T) :
    IntermediateField ℚ (eulerRealField p T) :=
  (eulerRealField p S).restrict (eulerRealField_mono p hST)

/-- Canonical `ℚ`-algebra isomorphism `eulerRealField p S ≃ₐ[ℚ] eulerRealSub p hST`. -/
noncomputable def eulerRealSubEquiv (p : ℕ) {S T : Finset ℕ} (hST : S ⊆ T) :
    eulerRealField p S ≃ₐ[ℚ] eulerRealSub p hST :=
  IntermediateField.restrictAlgEquiv (eulerRealField_mono p hST)

lemma eulerRealSubEquiv_coe (p : ℕ) {S T : Finset ℕ} (hST : S ⊆ T) (x : eulerRealField p S) :
    ((eulerRealSubEquiv p hST x : eulerRealField p T) : ℂ) = (x : ℂ) := by
  rfl

lemma eulerRealInFullEquiv_coe {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (x : eulerRealField p S) :
    ((eulerRealInFullEquiv hS x : eulerFullField p S) : ℂ) = (x : ℂ) := by
  rfl

/-- Restriction homomorphism `Gal(eulerFullField p S/ℚ) →* Gal(eulerRealField p S/ℚ)`. -/
noncomputable def eulerFullToRealGal {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) :
    Gal(eulerFullField p S/ℚ) →* Gal(eulerRealField p S/ℚ) := by
  have : IsAbelianGalois ℚ (eulerFullField p S) := isAbelianGalois_eulerFullField hS
  have : IsAbelianGalois ℚ (eulerRealField p S) := isAbelianGalois_eulerRealField hS
  let e : eulerRealField p S ≃ₐ[ℚ] eulerRealInFull hS :=
    IntermediateField.restrictAlgEquiv (eulerRealField_le_eulerFullField hS)
  have : IsGalois ℚ (eulerRealInFull hS) := IsGalois.of_algEquiv e
  exact (AlgEquiv.autCongr e.symm).toMonoidHom.comp
    (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := eulerFullField p S) (eulerRealInFull hS))

lemma eulerFullToRealGal_coe {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (σ : Gal(eulerFullField p S/ℚ)) (x : eulerRealField p S) :
    ((eulerFullToRealGal hS σ x : eulerRealField p S) : ℂ) =
      (σ ⟨x.1, eulerRealField_le_eulerFullField hS x.2⟩ : ℂ) := by
  have : IsAbelianGalois ℚ (eulerFullField p S) := isAbelianGalois_eulerFullField hS
  have : IsAbelianGalois ℚ (eulerRealField p S) := isAbelianGalois_eulerRealField hS
  let e : eulerRealField p S ≃ₐ[ℚ] eulerRealInFull hS :=
    IntermediateField.restrictAlgEquiv (eulerRealField_le_eulerFullField hS)
  have : IsGalois ℚ (eulerRealInFull hS) := IsGalois.of_algEquiv e
  have h1 := AlgEquiv.restrictNormal_commutes σ (eulerRealInFull hS) (e x)
  have he_coe : ∀ z : eulerRealField p S, ((e z : eulerFullField p S) : ℂ) = z.1 := fun _ ↦ rfl
  have hesymm_coe : ∀ y : eulerRealInFull hS, (e.symm y : ℂ) = ((y : eulerFullField p S) : ℂ) :=
    fun y ↦ by rw [← he_coe (e.symm y), e.apply_symm_apply]
  have hsymm2 : e.symm.symm x = e x :=
    e.symm.injective (by rw [e.symm.apply_symm_apply, e.symm_apply_apply])
  have h2 : (eulerFullToRealGal hS σ x : ℂ) =
      ((algebraMap (eulerRealInFull hS) (eulerFullField p S)
        ((σ.restrictNormal (eulerRealInFull hS)) (e x)) : eulerFullField p S) : ℂ) := by
    simp only [eulerFullToRealGal, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      AlgEquiv.autCongr_apply, AlgEquiv.trans_apply]
    change (e.symm ((σ.restrictNormal (eulerRealInFull hS)) (e.symm.symm x)) : ℂ) = _
    rw [hsymm2, hesymm_coe]
    rfl
  rw [h2]
  exact congrArg (fun z : eulerFullField p S ↦ (z : ℂ)) h1

/-- The homomorphism `(ZMod (eulerCond S))ˣ →* Gal(eulerRealField p S/ℚ)` fixing `K_∅` and
acting by `ζ_ℓ ↦ ζ_ℓ^b` for `ℓ ∈ S`. -/
noncomputable def eulerGalRel {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) :
    (ZMod (eulerCond S))ˣ →* Gal(eulerRealField p S/ℚ) :=
  let : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  let : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  let : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  (eulerFullToRealGal hS).comp
    ((galEquivZMod (p * eulerCond S) (eulerFullField p S)).symm.toMonoidHom.comp
      ((zmodUnitsProdEquiv (coprime_p_eulerCond hS)).symm.toMonoidHom.comp
        (MonoidHom.inr (ZMod p)ˣ (ZMod (eulerCond S))ˣ)))

lemma eulerGalRel_fixes_empty {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (b : (ZMod (eulerCond S))ˣ) (x : eulerRealField p ∅) :
    ((eulerGalRel hS b ⟨x.1, eulerRealField_mono p (Finset.empty_subset S) x.2⟩ :
      eulerRealField p S) : ℂ) = x.1 := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  let σL : Gal(eulerFullField p S/ℚ) :=
    (galEquivZMod (p * eulerCond S) (eulerFullField p S)).symm
      ((zmodUnitsProdEquiv (coprime_p_eulerCond hS)).symm (1, b))
  have hzp : (σL ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩ : ℂ) = zetaComplex p := by
    let z : eulerFullField p S := ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩
    have hzpow : z ^ p = 1 := Subtype.ext (isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_eq_one
    have h1 := eulerFull_gal_apply_root (dvd_mul_right p (eulerCond S)) σL hzpow
    have h2 : ZMod.unitsMap (dvd_mul_right p (eulerCond S))
        (galEquivZMod (p * eulerCond S) (eulerFullField p S) σL) = 1 := by
      simp [σL, ← zmodUnitsProdEquiv_fst (coprime_p_eulerCond hS)]
    rw [h2] at h1
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    simpa [z, ZMod.val_one] using congrArg Subtype.val h1
  let eqSub : IntermediateField ℚ (eulerFullField p S) :=
    { toSubalgebra := σL.toAlgHom.equalizer (AlgHom.id ℚ _)
      inv_mem' := fun y hy ↦ by
        change σL y = y at hy; change σL y⁻¹ = y⁻¹; rw [map_inv₀, hy] }
  have hle : eulerRealField p ∅ ≤ eqSub.map (eulerFullField p S).val := by
    rw [eulerRealField, Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_le_iff]
    rintro _ (rfl | h)
    · refine ⟨⟨zetaComplex p + (zetaComplex p)⁻¹,
        add_mem (zetaComplex_p_mem_eulerFullField hS)
          (inv_mem (zetaComplex_p_mem_eulerFullField hS))⟩, ?_, rfl⟩
      change σL _ = _
      apply Subtype.ext
      have hzp' : (σL ⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hS)⟩ : ℂ) =
          (zetaComplex p)⁻¹ := by
        have : (⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hS)⟩ :
            eulerFullField p S) =
            (⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩ : eulerFullField p S)⁻¹ := rfl
        rw [this, map_inv₀]
        change ((σL ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩ : ℂ))⁻¹ = _; rw [hzp]
      change (σL (⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩ +
        ⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hS)⟩) : ℂ) = _
      rw [map_add]
      change (σL ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩ : ℂ) +
        (σL ⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hS)⟩ : ℂ) = _
      rw [hzp, hzp']
      rfl
    · exact False.elim h
  obtain ⟨y, hy, hyx⟩ := hle x.2
  rw [eulerGalRel, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.inr_apply]
  change ((eulerFullToRealGal hS σL ⟨x.1, _⟩ : eulerRealField p S) : ℂ) = x.1
  rw [eulerFullToRealGal_coe]
  have hy_eq : (⟨x.1, eulerRealField_le_eulerFullField hS
      (eulerRealField_mono p (Finset.empty_subset S) x.2)⟩ : eulerFullField p S) = y :=
    Subtype.ext hyx.symm
  rw [hy_eq, show σL y = y from hy]
  exact hyx

lemma eulerGalRel_apply_zeta {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (b : (ZMod (eulerCond S))ˣ) {ℓ : ℕ} (hℓ : ℓ ∈ S) :
    ((eulerGalRel hS b ⟨zetaComplex ℓ, zetaComplex_mem_eulerRealField p hℓ⟩ :
      eulerRealField p S) : ℂ) =
      (zetaComplex ℓ) ^ (ZMod.unitsMap (dvd_eulerCond_of_mem hℓ) b : ZMod ℓ).val := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : NeZero ℓ := ⟨(hS ℓ hℓ).1.ne_zero⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  let σL : Gal(eulerFullField p S/ℚ) :=
    (galEquivZMod (p * eulerCond S) (eulerFullField p S)).symm
      ((zmodUnitsProdEquiv (coprime_p_eulerCond hS)).symm (1, b))
  have hldvd : ℓ ∣ p * eulerCond S := dvd_mul_of_dvd_right (dvd_eulerCond_of_mem hℓ) p
  let z : eulerFullField p S := ⟨zetaComplex ℓ, zetaComplex_mem_eulerFullField hS hℓ⟩
  have hzpow : z ^ ℓ = 1 := Subtype.ext (isPrimitiveRoot_zetaComplex (hS ℓ hℓ).1.ne_zero).pow_eq_one
  have h1 := eulerFull_gal_apply_root hldvd σL hzpow
  have hmap : ZMod.unitsMap hldvd
      (galEquivZMod (p * eulerCond S) (eulerFullField p S) σL) =
      ZMod.unitsMap (dvd_eulerCond_of_mem hℓ) b := by
    have hcomp := ZMod.unitsMap_comp (dvd_eulerCond_of_mem hℓ) (dvd_mul_left (eulerCond S) p)
    have h2 := congrArg (fun f : (ZMod (p * eulerCond S))ˣ →* (ZMod ℓ)ˣ ↦
      f (galEquivZMod (p * eulerCond S) (eulerFullField p S) σL)) hcomp.symm
    rw [MonoidHom.comp_apply] at h2
    rw [h2]
    congr 1
    simp [σL, ← zmodUnitsProdEquiv_snd (coprime_p_eulerCond hS)]
  rw [hmap] at h1
  change ((eulerFullToRealGal hS σL ⟨zetaComplex ℓ, _⟩ : eulerRealField p S) : ℂ) = _
  rw [eulerFullToRealGal_coe]
  exact congrArg Subtype.val h1

lemma eulerGalRel_injective {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : Function.Injective (eulerGalRel hS) := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  rw [injective_iff_map_eq_one]
  intro b hb
  let σL : Gal(eulerFullField p S/ℚ) :=
    (galEquivZMod (p * eulerCond S) (eulerFullField p S)).symm
      ((zmodUnitsProdEquiv (coprime_p_eulerCond hS)).symm (1, b))
  have hfix : ∀ x ∈ eulerRealInFull hS, σL x = x := by
    intro x hx
    have h1 := congrArg (fun g : Gal(eulerRealField p S/ℚ) ↦
      ((g ⟨x.1, (IntermediateField.mem_restrict _ _).mp hx⟩ : eulerRealField p S) : ℂ)) hb
    simp only [AlgEquiv.one_apply] at h1
    change ((eulerFullToRealGal hS σL ⟨x.1, _⟩ : eulerRealField p S) : ℂ) = x.1 at h1
    rw [eulerFullToRealGal_coe] at h1
    exact Subtype.ext h1
  have hmem : σL ∈ Subgroup.zpowers (eulerFullConj hS) := by
    have : IsAbelianGalois ℚ (eulerFullField p S) := isAbelianGalois_eulerFullField hS
    have hfix' : σL ∈ (eulerRealInFull hS).fixingSubgroup := fun ⟨x, hx⟩ ↦ hfix x hx
    rw [eulerRealInFull_eq_fixedField hp3 hS,
      IntermediateField.fixingSubgroup_fixedField] at hfix'
    exact hfix'
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have h1 := congrArg (zmodUnitsProdEquiv (coprime_p_eulerCond hS))
    (congrArg (galEquivZMod (p * eulerCond S) (eulerFullField p S)) hk)
  simp only [σL, eulerFullConj, map_zpow, MulEquiv.apply_symm_apply] at h1
  have h2 : (1 : (ZMod (eulerCond S))ˣ) ^ k = b := by
    have := congrArg Prod.snd h1
    simpa using this
  simpa using h2.symm

/-- Multiplicative equivalence `(ZMod (eulerCond S))ˣ ≃* Gal(K_S / K_∅)` viewing `K_∅` as
`eulerRealSub p (Finset.empty_subset S)`. -/
noncomputable def eulerGalRelEquiv {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) :
    (ZMod (eulerCond S))ˣ ≃*
      Gal(eulerRealField p S/↥(eulerRealSub p (Finset.empty_subset S))) := by
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : NumberField (eulerRealField p ∅) := numberField_eulerRealField (IsDistinctPrimeSet.empty p)
  have : IsAbelianGalois ℚ (eulerRealField p S) := isAbelianGalois_eulerRealField hS
  let K0 := eulerRealSub p (Finset.empty_subset S)
  have : IsGalois K0 (eulerRealField p S) := IsGalois.tower_top_of_isGalois ℚ K0 _
  let φ : (ZMod (eulerCond S))ˣ →* Gal(eulerRealField p S/K0) :=
    { toFun := fun b ↦
        { toRingEquiv := (eulerGalRel hS b).toRingEquiv
          commutes' := fun x ↦ Subtype.ext (eulerGalRel_fixes_empty hS b
            ⟨x.1.1, (IntermediateField.mem_restrict _ _).mp x.2⟩) }
      map_one' := by ext x; simp [AlgEquiv.one_apply]
      map_mul' := fun b₁ b₂ ↦ by ext x; simp [AlgEquiv.mul_apply] }
  have hinj : Function.Injective φ := fun b₁ b₂ h ↦
    eulerGalRel_injective hp3 hS (AlgEquiv.ext fun x ↦ congrArg (fun g ↦ g x) h)
  have hcard : Nat.card (ZMod (eulerCond S))ˣ = Nat.card Gal(eulerRealField p S/K0) := by
    rw [IsGalois.card_aut_eq_finrank]
    have hmul := Module.finrank_mul_finrank ℚ K0 (eulerRealField p S)
    have hK0 : Module.finrank ℚ K0 = (p - 1) / 2 := by
      have e0 : eulerRealField p ∅ ≃ₐ[ℚ] K0 :=
        IntermediateField.restrictAlgEquiv (eulerRealField_mono p (Finset.empty_subset S))
      rw [← e0.toLinearEquiv.finrank_eq, finrank_eulerRealField hp3 (IsDistinctPrimeSet.empty p),
        eulerCond_empty, Nat.totient_one, mul_one]
    rw [hK0, finrank_eulerRealField hp3 hS] at hmul
    have hpos : 0 < (p - 1) / 2 := by omega
    have hfin : Module.finrank K0 (eulerRealField p S) = (eulerCond S).totient :=
      Nat.eq_of_mul_eq_mul_left hpos hmul
    have : NeZero (eulerCond S) := ⟨eulerCond_ne_zero hS⟩
    rw [hfin, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  exact MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)

lemma eulerGalRelEquiv_apply {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (b : (ZMod (eulerCond S))ˣ) (x : eulerRealField p S) :
    eulerGalRelEquiv hp3 hS b x = eulerGalRel hS b x := by
  rfl

/-- The relative Galois action `(ZMod q)ˣ →* Gal(eulerRealField p (insert q S)/ℚ)` fixing
`eulerRealField p S` and sending `ζ_q ↦ ζ_q^c`. -/
noncomputable def eulerGalInsert {p q : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S) :
    (ZMod q)ˣ →* Gal(eulerRealField p (insert q S)/ℚ) :=
  let hT := hS.insert hq hqp
  let e := zmodUnitsProdEquiv (coprime_of_prime_not_mem_eulerCond hq hS hqS)
  let eCond : (ZMod (q * eulerCond S))ˣ ≃* (ZMod (eulerCond (insert q S)))ˣ :=
    (Units.mapEquiv (ZMod.ringEquivCongr (eulerCond_insert hqS)).toMulEquiv).symm
  (eulerGalRel hT).comp (eCond.toMonoidHom.comp (e.symm.toMonoidHom.comp
    (MonoidHom.inl (ZMod q)ˣ (ZMod (eulerCond S))ˣ)))

lemma eulerGalInsert_fixes_sub {p q : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (c : (ZMod q)ˣ) (x : eulerRealField p S) :
    ((eulerGalInsert hq hqp hqS hS c
      ⟨x.1, eulerRealField_mono p (Finset.subset_insert q S) x.2⟩ :
        eulerRealField p (insert q S)) : ℂ) = x.1 := by
  let T := insert q S
  have hT := hS.insert hq hqp
  let σ := eulerGalInsert hq hqp hqS hS c
  let eqSub : IntermediateField ℚ (eulerRealField p T) :=
    { toSubalgebra := σ.toAlgHom.equalizer (AlgHom.id ℚ _)
      inv_mem' := fun y hy ↦ by
        change σ y = y at hy; change σ y⁻¹ = y⁻¹; rw [map_inv₀, hy] }
  have hle : eulerRealField p S ≤ eqSub.map (eulerRealField p T).val := by
    rw [eulerRealField, IntermediateField.adjoin_le_iff]
    rintro z (rfl | ⟨ℓ, hℓ, rfl⟩)
    · refine ⟨⟨zetaComplex p + (zetaComplex p)⁻¹,
        zetaComplex_p_add_inv_mem_eulerRealField p T⟩, ?_, rfl⟩
      change σ _ = _
      apply Subtype.ext
      exact eulerGalRel_fixes_empty hT _
        ⟨zetaComplex p + (zetaComplex p)⁻¹, zetaComplex_p_add_inv_mem_eulerRealField p ∅⟩
    · have hℓT : ℓ ∈ T := Finset.mem_insert_of_mem hℓ
      refine ⟨⟨zetaComplex ℓ, zetaComplex_mem_eulerRealField p hℓT⟩, ?_, rfl⟩
      change σ _ = _
      apply Subtype.ext
      dsimp only [σ, eulerGalInsert]
      change ((eulerGalRel hT _ ⟨zetaComplex ℓ, _⟩ : eulerRealField p T) : ℂ) = _
      rw [eulerGalRel_apply_zeta hT _ hℓT]
      have hunit : ZMod.unitsMap (dvd_eulerCond_of_mem hℓT)
          ((Units.mapEquiv (ZMod.ringEquivCongr (eulerCond_insert hqS)).toMulEquiv).symm
            ((zmodUnitsProdEquiv (coprime_of_prime_not_mem_eulerCond hq hS hqS)).symm (c, 1))) =
          1 := by
        have hcomp : ZMod.unitsMap (dvd_eulerCond_of_mem hℓT) =
            (ZMod.unitsMap (dvd_eulerCond_of_mem hℓ)).comp
              ((ZMod.unitsMap (dvd_mul_left (eulerCond S) q)).comp
                (Units.mapEquiv
                  (ZMod.ringEquivCongr (eulerCond_insert hqS)).toMulEquiv).toMonoidHom) := by
          ext u
          change ZMod.castHom (dvd_eulerCond_of_mem hℓT) (ZMod ℓ) (u : ZMod (eulerCond T)) =
            ZMod.castHom (dvd_eulerCond_of_mem hℓ) (ZMod ℓ)
              (ZMod.castHom (dvd_mul_left (eulerCond S) q) (ZMod (eulerCond S))
                (ZMod.ringEquivCongr (eulerCond_insert hqS) (u : ZMod (eulerCond T))))
          have : NeZero (eulerCond T) := ⟨eulerCond_ne_zero hT⟩
          have hval : (u : ZMod (eulerCond T)) =
              ((u : ZMod (eulerCond T)).val : ZMod (eulerCond T)) :=
            (ZMod.natCast_zmod_val _).symm
          rw [hval, map_natCast, map_natCast, map_natCast, map_natCast]
        rw [hcomp, MonoidHom.comp_apply, MonoidHom.comp_apply]
        dsimp only [MulEquiv.coe_toMonoidHom]
        rw [MulEquiv.apply_symm_apply,
          ← zmodUnitsProdEquiv_snd (coprime_of_prime_not_mem_eulerCond hq hS hqS),
          MulEquiv.apply_symm_apply, map_one]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.inl_apply]
      rw [hunit]
      have : Fact (1 < ℓ) := ⟨(hS ℓ hℓ).1.one_lt⟩
      simp [ZMod.val_one]
  obtain ⟨y, hy, hyx⟩ := hle x.2
  have hy_eq : (⟨x.1, eulerRealField_mono p (Finset.subset_insert q S) x.2⟩ :
      eulerRealField p T) = y := Subtype.ext hyx.symm
  rw [hy_eq, show σ y = y from hy]
  exact hyx

lemma eulerGalInsert_apply_zeta_q {p q : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (c : (ZMod q)ˣ) :
    ((eulerGalInsert hq hqp hqS hS c
      ⟨zetaComplex q, zetaComplex_mem_eulerRealField p (Finset.mem_insert_self q S)⟩ :
        eulerRealField p (insert q S)) : ℂ) =
      (zetaComplex q) ^ (c : ZMod q).val := by
  let T := insert q S
  have hT := hS.insert hq hqp
  rw [eulerGalInsert]
  change ((eulerGalRel hT _ ⟨zetaComplex q, _⟩ : eulerRealField p T) : ℂ) = _
  rw [eulerGalRel_apply_zeta hT _ (Finset.mem_insert_self q S)]
  congr 2
  have hcomp : ZMod.unitsMap (dvd_eulerCond_of_mem (Finset.mem_insert_self q S)) =
      (ZMod.unitsMap (dvd_mul_right q (eulerCond S))).comp
        (Units.mapEquiv (ZMod.ringEquivCongr (eulerCond_insert hqS)).toMulEquiv).toMonoidHom := by
    ext u
    have : NeZero (eulerCond T) := ⟨eulerCond_ne_zero hT⟩
    have hval : (u : ZMod (eulerCond T)) = ((u : ZMod (eulerCond T)).val : ZMod (eulerCond T)) :=
      (ZMod.natCast_zmod_val _).symm
    change ZMod.castHom (dvd_eulerCond_of_mem (Finset.mem_insert_self q S)) (ZMod q)
        (u : ZMod (eulerCond T)) =
      ZMod.castHom (dvd_mul_right q (eulerCond S)) (ZMod q)
        (ZMod.ringEquivCongr (eulerCond_insert hqS) (u : ZMod (eulerCond T)))
    rw [hval, map_natCast, map_natCast, map_natCast]
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inl_apply,
    hcomp, MonoidHom.comp_apply]
  dsimp only [MulEquiv.coe_toMonoidHom]
  rw [MulEquiv.apply_symm_apply,
    ← zmodUnitsProdEquiv_fst (coprime_of_prime_not_mem_eulerCond hq hS hqS),
    MulEquiv.apply_symm_apply]

/-- Relative Galois equivalence `(ZMod q)ˣ ≃* Gal(K_{insert q S} / K_S)`. -/
noncomputable def eulerGalInsertEquiv {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S) :
    (ZMod q)ˣ ≃*
      Gal(eulerRealField p (insert q S)/↥(eulerRealSub p (Finset.subset_insert q S))) := by
  have hT := hS.insert hq hqp
  have : NumberField (eulerRealField p (insert q S)) := numberField_eulerRealField hT
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : IsAbelianGalois ℚ (eulerRealField p (insert q S)) := isAbelianGalois_eulerRealField hT
  let KS := eulerRealSub p (Finset.subset_insert q S)
  have : IsGalois KS (eulerRealField p (insert q S)) := IsGalois.tower_top_of_isGalois ℚ KS _
  let φ : (ZMod q)ˣ →* Gal(eulerRealField p (insert q S)/KS) :=
    { toFun := fun c ↦
        { toRingEquiv := (eulerGalInsert hq hqp hqS hS c).toRingEquiv
          commutes' := fun x ↦ Subtype.ext (eulerGalInsert_fixes_sub hq hqp hqS hS c
            ⟨x.1.1, (IntermediateField.mem_restrict _ _).mp x.2⟩) }
      map_one' := by ext x; simp [AlgEquiv.one_apply]
      map_mul' := fun c₁ c₂ ↦ by ext x; simp [AlgEquiv.mul_apply] }
  have hinj : Function.Injective φ := fun c₁ c₂ h ↦ by
    have h1 := eulerGalRel_injective hp3 hT
      (AlgEquiv.ext fun x ↦ congrArg (fun g ↦ g x) h)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.inl_apply] at h1
    have h2 : (c₁, (1 : (ZMod (eulerCond S))ˣ)) = (c₂, 1) := by
      let e1 := (Units.mapEquiv (ZMod.ringEquivCongr (eulerCond_insert hqS)).toMulEquiv).symm
      let e2 := (zmodUnitsProdEquiv (coprime_of_prime_not_mem_eulerCond hq hS hqS)).symm
      exact e2.injective (e1.injective h1)
    exact congrArg Prod.fst h2
  have hcard : Nat.card (ZMod q)ˣ = Nat.card Gal(eulerRealField p (insert q S)/KS) := by
    rw [IsGalois.card_aut_eq_finrank]
    have hmul := Module.finrank_mul_finrank ℚ KS (eulerRealField p (insert q S))
    have hKS : Module.finrank ℚ KS = (p - 1) / 2 * (eulerCond S).totient := by
      have eS : eulerRealField p S ≃ₐ[ℚ] KS := IntermediateField.restrictAlgEquiv
        (eulerRealField_mono p (Finset.subset_insert q S))
      rw [← eS.toLinearEquiv.finrank_eq, finrank_eulerRealField hp3 hS]
    rw [hKS, finrank_eulerRealField hp3 hT, eulerCond_totient_insert hq hS hqS] at hmul
    have hpos : 0 < (p - 1) / 2 * (eulerCond S).totient :=
      mul_pos (by omega) (Nat.totient_pos.mpr (eulerCond_pos hS))
    have hfin : Module.finrank KS (eulerRealField p (insert q S)) = q - 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (by linarith)
    have : NeZero q := ⟨hq.ne_zero⟩
    rw [hfin, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
  exact MulEquiv.ofBijective φ ((Nat.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩)

lemma eulerGalInsertEquiv_apply {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S) (c : (ZMod q)ˣ)
    (x : eulerRealField p (insert q S)) :
    eulerGalInsertEquiv hp3 hq hqp hqS hS c x = eulerGalInsert hq hqp hqS hS c x := by
  rfl

lemma eulerGalInsert_eq_eulerFullToRealGal {p q : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S) (c : (ZMod q)ˣ) :
    let hT := hS.insert hq hqp
    let : NeZero (p * eulerCond (insert q S)) :=
      ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hT)⟩
    let : IsCyclotomicExtension {p * eulerCond (insert q S)} ℚ (eulerFullField p (insert q S)) :=
      isCyclotomicExtension_eulerFullField hT
    let : NumberField (eulerFullField p (insert q S)) := numberField_eulerFullField hT
    let bT : (ZMod (eulerCond (insert q S)))ˣ :=
      (Units.mapEquiv (ZMod.ringEquivCongr (eulerCond_insert hqS)).toMulEquiv).symm
        ((zmodUnitsProdEquiv (coprime_of_prime_not_mem_eulerCond hq hS hqS)).symm (c, 1))
    eulerGalInsert hq hqp hqS hS c =
      eulerFullToRealGal hT
        ((galEquivZMod (p * eulerCond (insert q S)) (eulerFullField p (insert q S))).symm
          ((zmodUnitsProdEquiv (coprime_p_eulerCond hT)).symm (1, bT))) := by
  rfl

/-- Arithmetic Frobenius at a prime `q ∉ insert p S` acting on `eulerRealField p S`. -/
noncomputable def eulerFrob {p q : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) :
    Gal(eulerRealField p S/ℚ) :=
  let : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  let : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  let : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  let hcop : q.Coprime (p * eulerCond S) :=
    ((Nat.coprime_primes hq hp.out).mpr hqp).mul_right
      (coprime_of_prime_not_mem_eulerCond hq hS hqS)
  eulerFullToRealGal hS
    ((galEquivZMod (p * eulerCond S) (eulerFullField p S)).symm (ZMod.unitOfCoprime q hcop))

lemma eulerFrob_eq_eulerFullToRealGal {p q : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) :
    let : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
    let : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
      isCyclotomicExtension_eulerFullField hS
    let : NumberField (eulerFullField p S) := numberField_eulerFullField hS
    let hcop : q.Coprime (p * eulerCond S) :=
      ((Nat.coprime_primes hq hp.out).mpr hqp).mul_right
        (coprime_of_prime_not_mem_eulerCond hq hS hqS)
    eulerFrob hS hq hqp hqS =
      eulerFullToRealGal hS
        ((galEquivZMod (p * eulerCond S) (eulerFullField p S)).symm
          (ZMod.unitOfCoprime q hcop)) := by
  rfl

lemma eulerFrob_eq_eulerGalRel_of_dvd {p q : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S)
    (hpq : p ∣ q - 1) :
    eulerFrob hS hq hqp hqS =
      eulerGalRel hS (ZMod.unitOfCoprime q (coprime_of_prime_not_mem_eulerCond hq hS hqS)) := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  have hcop : q.Coprime (p * eulerCond S) :=
    ((Nat.coprime_primes hq hp.out).mpr hqp).mul_right
      (coprime_of_prime_not_mem_eulerCond hq hS hqS)
  rw [eulerFrob, eulerGalRel]
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.inr_apply]
  congr 2
  apply (zmodUnitsProdEquiv (coprime_p_eulerCond hS)).injective
  rw [MulEquiv.apply_symm_apply]
  apply Prod.ext
  · rw [zmodUnitsProdEquiv_fst]
    ext
    change (ZMod.castHom (dvd_mul_right p (eulerCond S)) (ZMod p) (q : ZMod (p * eulerCond S))) = 1
    rw [map_natCast]
    obtain ⟨k, hk⟩ := hpq
    have hq1 : q = 1 + p * k := by have := hq.one_lt; omega
    rw [hq1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_one]
  · rw [zmodUnitsProdEquiv_snd]
    ext
    change (ZMod.castHom (dvd_mul_left (eulerCond S) p) (ZMod (eulerCond S))
      (q : ZMod (p * eulerCond S))) = (q : ZMod (eulerCond S))
    rw [map_natCast]

lemma eulerFrob_spec_mod_prime {p q : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S)
    (Q : Ideal (𝓞 (eulerRealField p S))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(q : ℤ)})] (x : 𝓞 (eulerRealField p S)) :
    eulerFrob hS hq hqp hqS • x - x ^ q ∈ Q := by
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : IsAbelianGalois ℚ (eulerFullField p S) := isAbelianGalois_eulerFullField hS
  let hcop : q.Coprime (p * eulerCond S) :=
    ((Nat.coprime_primes hq hp.out).mpr hqp).mul_right
      (coprime_of_prime_not_mem_eulerCond hq hS hqS)
  let σL : Gal(eulerFullField p S/ℚ) :=
    (galEquivZMod (p * eulerCond S) (eulerFullField p S)).symm (ZMod.unitOfCoprime q hcop)
  let e := IntermediateField.restrictAlgEquiv (eulerRealField_le_eulerFullField hS)
  let eO : 𝓞 (eulerRealField p S) ≃+* 𝓞 (eulerRealInFull hS) :=
    RingOfIntegers.mapRingEquiv e.toRingEquiv
  let Q' : Ideal (𝓞 (eulerRealInFull hS)) := Q.map eO.toRingHom
  have hQ'_prime : Q'.IsPrime := Ideal.map_isPrime_of_equiv eO
  have hQ'_ne_top : Q' ≠ ⊤ := hQ'_prime.ne_top
  have hle_bot : (⊥ : Ideal (𝓞 (eulerFullField p S))).comap
      (algebraMap (𝓞 (eulerRealInFull hS)) (𝓞 (eulerFullField p S))) ≤ Q' := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot] at ha
    have ha0 : a = 0 := Subtype.ext
      ((algebraMap (eulerRealInFull hS) (eulerFullField p S)).injective
        ((congrArg Subtype.val ha).trans (map_zero _).symm))
    rw [ha0]
    exact zero_mem _
  obtain ⟨QL, hQL_le, hQL_prime, hQL_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral Q' ⊥ hle_bot
  have : QL.LiesOver Q' := ⟨hQL_over.symm⟩
  have hQ'_over_q : Q'.LiesOver (Ideal.span {(q : ℤ)}) := by
    constructor
    rw [Ideal.under_def]
    have h1 : Q.under ℤ = Ideal.span {(q : ℤ)} := (Q.over_def (Ideal.span {(q : ℤ)})).symm
    ext z
    simp only [Ideal.mem_comap, ← h1, Ideal.under_def, Q']
    have hz : algebraMap ℤ (𝓞 (eulerRealInFull hS)) z =
        eO (algebraMap ℤ (𝓞 (eulerRealField p S)) z) :=
      (map_intCast eO z).symm
    rw [hz, Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective]
    exact ⟨fun ha ↦ ⟨_, ha, rfl⟩, fun ⟨a, ha, hab⟩ ↦ eO.injective hab ▸ ha⟩
  have : QL.LiesOver (Ideal.span {(q : ℤ)}) := Ideal.LiesOver.trans QL Q' (Ideal.span {(q : ℤ)})
  have hfrob : IsArithFrobAt ℤ σL QL :=
    (TauCeti.NumberField.isArithFrobAt_iff_galEquivZMod_eq_unitOfCoprime hcop QL σL).mpr
      (by simp [σL])
  let xL : 𝓞 (eulerFullField p S) :=
    algebraMap (𝓞 (eulerRealInFull hS)) (𝓞 (eulerFullField p S)) (eO x)
  have hcard : Nat.card (ℤ ⧸ Ideal.span {(q : ℤ)}) = q := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
      Algebra.norm_self, MonoidHom.id_apply, Int.natAbs_natCast]
  have hmemL : σL • xL - xL ^ q ∈ QL := by
    have h1 := hfrob xL
    rw [← QL.over_def (Ideal.span {(q : ℤ)}), hcard] at h1
    exact h1
  have hsmul_eq : σL • xL =
      algebraMap (𝓞 (eulerRealInFull hS)) (𝓞 (eulerFullField p S))
        (eO (eulerFrob hS hq hqp hqS • x)) := by
    apply RingOfIntegers.coe_injective
    apply Subtype.ext
    change (σL ⟨x.1.1, eulerRealField_le_eulerFullField hS x.1.2⟩ : ℂ) =
      ((eulerFrob hS hq hqp hqS x.1 : eulerRealField p S) : ℂ)
    exact (eulerFullToRealGal_coe hS σL x.1).symm
  have hmemQ' : eO (eulerFrob hS hq hqp hqS • x - x ^ q) ∈ Q' := by
    rw [← hQL_over, Ideal.mem_comap, map_sub, map_pow, map_sub, map_pow, ← hsmul_eq]
    exact hmemL
  rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective] at hmemQ'
  obtain ⟨y, hyQ, hy_eq⟩ := hmemQ'
  exact eO.injective hy_eq ▸ hyQ

/-! ### 5. Triviality of `p`-Power Roots of Unity in `eulerRealField p S` -/

lemma rootsOfUnity_eulerRealField_trivial {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) {m : ℕ} {x : eulerRealField p S}
    (hx : x ^ (p ^ m) = 1) : x = 1 := by
  by_contra hne
  have hord_dvd : orderOf x ∣ p ^ m := orderOf_dvd_of_pow_eq_one hx
  have hord_ne1 : orderOf x ≠ 1 := by rwa [ne_eq, orderOf_eq_one_iff]
  have hp_dvd : p ∣ orderOf x := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp hord_dvd
    rcases k with _ | k
    · exact absurd hk hord_ne1
    · rw [hk, pow_succ']; exact dvd_mul_right p _
  obtain ⟨r, hr⟩ := hp_dvd
  let z : eulerRealField p S := x ^ r
  have hzp : z ^ p = 1 := by
    change (x ^ r) ^ p = 1
    rw [← pow_mul, mul_comm, ← hr, pow_orderOf_eq_one]
  have hz_ne1 : z ≠ 1 := by
    intro hz1
    have hdvd : orderOf x ∣ r := orderOf_dvd_of_pow_eq_one hz1
    have hpos : 0 < orderOf x :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ m, pow_pos hp.out.pos m, hx⟩)
    have hle : orderOf x ≤ r := Nat.le_of_dvd (by nlinarith [hp.out.two_le]) hdvd
    nlinarith [hp.out.two_le]
  let zL : eulerFullField p S := ⟨z.1, eulerRealField_le_eulerFullField hS z.2⟩
  have hzLp : zL ^ p = 1 := Subtype.ext (by simpa [zL] using congrArg Subtype.val hzp)
  have hfix : eulerFullConj hS zL = zL := by
    have hz_in : zL ∈ eulerRealInFull hS :=
      (IntermediateField.mem_restrict (eulerRealField_le_eulerFullField hS) zL).mpr z.2
    rw [eulerRealInFull_eq_fixedField hp3 hS, IntermediateField.mem_fixedField_iff] at hz_in
    exact hz_in (eulerFullConj hS) (Subgroup.mem_zpowers _)
  have hinv : eulerFullConj hS zL = zL⁻¹ := by
    have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
    have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
      isCyclotomicExtension_eulerFullField hS
    have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
    have h1 := eulerFull_gal_apply_root (dvd_mul_right p (eulerCond S)) (eulerFullConj hS) hzLp
    have h2 : ZMod.unitsMap (dvd_mul_right p (eulerCond S))
        (galEquivZMod (p * eulerCond S) (eulerFullField p S) (eulerFullConj hS)) = -1 := by
      rw [eulerFullConj, MulEquiv.apply_symm_apply,
        ← zmodUnitsProdEquiv_fst (coprime_p_eulerCond hS),
        MulEquiv.apply_symm_apply]
    rw [h2, val_neg_one_units p] at h1
    rw [h1]
    exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hzLp])
  have hzL2 : zL ^ 2 = 1 := by
    have hzL_ne : zL ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow hp.out.ne_zero] at hzLp
      exact zero_ne_one hzLp
    rw [sq]
    conv_lhs => arg 2; rw [← hfix, hinv]
    exact mul_inv_cancel₀ hzL_ne
  have hzL1 : zL = 1 := by
    have hcop : Nat.Coprime p 2 := hp.out.coprime_iff_not_dvd.mpr fun h ↦ by
      have := Nat.le_of_dvd (by decide) h; omega
    have hordL : orderOf zL ∣ Nat.gcd p 2 :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hzLp) (orderOf_dvd_of_pow_eq_one hzL2)
    rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hordL
    exact hordL
  exact hz_ne1 (Subtype.ext (by simpa [zL] using congrArg Subtype.val hzL1))


end Iwasawa

end
