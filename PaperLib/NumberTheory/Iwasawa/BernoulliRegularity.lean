/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Bernoulli Regularity, Archimedean Place Counts, and Brauer Invariant Exactness

Develops elementary textbook arithmetic foundations for Iwasawa theory and global duality under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Archimedean place counts (`realArchimedeanCount`, `complexArchimedeanCount`,
   `GaussianNumberField`), the `cd_p(U) ≤ 2` criterion (`HasPoitouTateCohomDimLeTwo`),
   Cartier--Tate twists `i ↦ 1 - i` (`cartierTateDualTwist`), and 2-periodic
   `Gal(ℂ/ℝ)`-cohomology (`RealTwoAdicCochain`).
2. Coates--Lichtenbaum cyclotomic weights `w_i(ℚ)`, von Staudt--Clausen `p`-integrality,
   Kummer--Voronoi power-sum irregularity (`IsRegularPrime`,
   `regular_primes_three_five_seven_eleven`, `irregular_thirtySeven_bernoulli32`), and the
   `ℚ/ℤ` Brauer invariant short exact sequence (`RatModInt`, `BrauerSumZeroH2`,
   `brauerInvariant_shortExact_and_infinite_pole`).
-/

public section

namespace PaperLib.NumberTheory.Iwasawa.BernoulliRegularity

open NumberField
open scoped BigOperators

/-! ### 1. Infinite places, `S`-prime inversion, `cd_p(U) ≤ 2`, and Cartier–Tate twists -/

/-- Number `r_1(F)` of real archimedean places of a number field `F`. -/
@[expose] noncomputable def realArchimedeanCount (F : Type*) [Field F] [NumberField F] : ℕ :=
  NumberField.InfinitePlace.nrRealPlaces F

/-- Number `r_2(F)` of complex conjugate pairs of archimedean places of a number field `F`. -/
@[expose] noncomputable def complexArchimedeanCount (F : Type*) [Field F] [NumberField F] : ℕ :=
  NumberField.InfinitePlace.nrComplexPlaces F

/-- Degree decomposition `r_1(F) + 2 r_2(F) = [F : ℚ]`. -/
theorem realArchimedeanCount_add_two_mul_complex (F : Type*) [Field F] [NumberField F] :
    realArchimedeanCount F + 2 * complexArchimedeanCount F = Module.finrank ℚ F :=
  NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F

@[simp] theorem realArchimedeanCount_rat : realArchimedeanCount ℚ = 1 :=
  NumberField.InfinitePlace.nrRealPlaces_eq_one_of_finrank_eq_one (Module.finrank_self ℚ)

@[simp] theorem complexArchimedeanCount_rat : complexArchimedeanCount ℚ = 0 :=
  NumberField.InfinitePlace.nrComplexPlaces_eq_zero_of_finrank_eq_one (Module.finrank_self ℚ)

/-- Totally imaginary Gaussian rational field `ℚ(i) = CyclotomicField 4 ℚ` (`r_1 = 0, r_2 = 1`). -/
@[expose] def GaussianNumberField : Type :=
  CyclotomicField 4 ℚ

noncomputable instance instFieldGaussianNumberField : Field GaussianNumberField :=
  CyclotomicField.instField 4 ℚ

instance instNumberFieldGaussianNumberField : NumberField GaussianNumberField :=
  CyclotomicField.instNumberField 4 ℚ

/-- Degree `[ℚ(i) : ℚ] = 2`. -/
theorem finrank_gaussianNumberField : Module.finrank ℚ GaussianNumberField = 2 := by
  unfold GaussianNumberField
  have instNe : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hCyc : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hirr : Irreducible (Polynomial.cyclotomic 4 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  rw [@IsCyclotomicExtension.finrank 4 instNe ℚ (CyclotomicField 4 ℚ) _ _ _ _ hCyc hirr]
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
  norm_num

@[simp] theorem realArchimedeanCount_gaussian : realArchimedeanCount GaussianNumberField = 0 := by
  unfold realArchimedeanCount GaussianNumberField
  have hζ : IsPrimitiveRoot
      (@IsCyclotomicExtension.zeta 4 ⟨by norm_num⟩ ℚ (CyclotomicField 4 ℚ) _ _ _
        (CyclotomicField.isCyclotomicExtension 4 ℚ)) 4 :=
    @IsCyclotomicExtension.zeta_spec 4 ⟨by norm_num⟩ ℚ (CyclotomicField 4 ℚ) _ _ _
      (CyclotomicField.isCyclotomicExtension 4 ℚ)
  exact NumberField.InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) hζ

@[simp] theorem complexArchimedeanCount_gaussian :
    complexArchimedeanCount GaussianNumberField = 1 := by
  have hsum := realArchimedeanCount_add_two_mul_complex GaussianNumberField
  rw [realArchimedeanCount_gaussian, finrank_gaussianNumberField] at hsum
  omega

/-- Predicate asserting that `p` is a rational prime inverted in the finite place locus `S` of
`U = Spec(O_F[1/S])` (`p ∈ S`). -/
@[expose] def InvertsPrimeLocus (S : Set ℕ) (p : ℕ) : Prop :=
  Nat.Prime p ∧ p ∈ S

/-- **Poitou–Tate / Artin–Verdier `cd_p(U) ≤ 2` local-global hypothesis**: `p` is prime, `p ∈ S`
(so multiplication by `p` is invertible on `O_F[1/S]`), and either `p` is odd or `F` is totally
imaginary (`r_1(F) = 0`). -/
@[expose] def HasPoitouTateCohomDimLeTwo (F : Type*) [Field F] [NumberField F]
    (S : Set ℕ) (p : ℕ) : Prop :=
  InvertsPrimeLocus S p ∧ (Odd p ∨ realArchimedeanCount F = 0)

theorem hasPoitouTateCohomDimLeTwo_prime {F : Type*} [Field F] [NumberField F]
    {S : Set ℕ} {p : ℕ} (h : HasPoitouTateCohomDimLeTwo F S p) : Nat.Prime p := h.1.1

theorem hasPoitouTateCohomDimLeTwo_mem {F : Type*} [Field F] [NumberField F]
    {S : Set ℕ} {p : ℕ} (h : HasPoitouTateCohomDimLeTwo F S p) : p ∈ S := h.1.2

theorem hasPoitouTateCohomDimLeTwo_of_odd (F : Type*) [Field F] [NumberField F]
    {S : Set ℕ} {p : ℕ} (hp : Nat.Prime p) (hmem : p ∈ S) (hodd : Odd p) :
    HasPoitouTateCohomDimLeTwo F S p := ⟨⟨hp, hmem⟩, Or.inl hodd⟩

theorem hasPoitouTateCohomDimLeTwo_of_totallyImaginary {F : Type*} [Field F] [NumberField F]
    {S : Set ℕ} {p : ℕ} (hp : Nat.Prime p) (hmem : p ∈ S) (hr : realArchimedeanCount F = 0) :
    HasPoitouTateCohomDimLeTwo F S p := ⟨⟨hp, hmem⟩, Or.inr hr⟩

theorem not_hasPoitouTateCohomDimLeTwo_of_not_mem (F : Type*) [Field F] [NumberField F]
    {S : Set ℕ} {p : ℕ} (hnot : p ∉ S) : ¬ HasPoitouTateCohomDimLeTwo F S p :=
  fun h => hnot h.1.2

theorem not_hasPoitouTateCohomDimLeTwo_rat_two (S : Set ℕ) :
    ¬ HasPoitouTateCohomDimLeTwo ℚ S 2 := by
  rintro ⟨_, ⟨k, hk⟩ | hr⟩
  · omega
  · rw [realArchimedeanCount_rat] at hr; omega

/-- **Cartier–Tate dual twist involution**: `M^D = Hom(M, 𝔾_m) ≅ M^*(1)` sends Tate twist weight
`i ∈ ℤ` (`ℤ/p^v(i)`) to `1 - i` (`ℤ/p^v(1 - i)`). -/
@[expose] def cartierTateDualTwist (i : ℤ) : ℤ := 1 - i

@[simp] theorem cartierTateDualTwist_involutive (i : ℤ) :
    cartierTateDualTwist (cartierTateDualTwist i) = i := by unfold cartierTateDualTwist; ring

/-- Cartier–Tate duality flips integer parity (`i` even iff `1 - i` is odd), exchanging `+1` and
`-1` eigenspaces of complex conjugation at every real place of `F`. -/
theorem cartierTateDualTwist_even_iff_odd (i : ℤ) : Even i ↔ Odd (cartierTateDualTwist i) := by
  unfold cartierTateDualTwist
  exact ⟨fun ⟨k, hk⟩ => ⟨-k, by linarith⟩, fun ⟨k, hk⟩ => ⟨-k, by linarith⟩⟩

theorem cartierTateDualTwist_examples :
    cartierTateDualTwist 2 = -1 ∧ cartierTateDualTwist 3 = -2 ∧ cartierTateDualTwist 16 = -15 := by
  unfold cartierTateDualTwist; omega

/-- Standard 2-periodic `Gal(ℂ/ℝ) ≅ ℤ/2ℤ` differential `d^k : M →+ M` on a trivial `Gal(ℂ/ℝ)`-module
`M` (`0` in even degrees `k`, `x ↦ 2 • x` in odd degrees `k`). -/
@[expose] def realArchimedeanPeriodicDiff (M : Type*) [AddCommGroup M] (k : ℕ) : M →+ M :=
  if Even k then 0
  else
    { toFun := fun x => (2 : ℕ) • x
      map_zero' := smul_zero 2
      map_add' := fun a b => smul_add 2 a b }

/-- Periodic archimedean group cohomology `H^k(Gal(ℂ/ℝ), M) = ker(d^k) ⧸ im(d^{k-1})` (`k ≥ 1`). -/
@[expose] def RealTwoAdicCochain (M : Type*) [AddCommGroup M] (k : ℕ) : Type _ :=
  ↥(realArchimedeanPeriodicDiff M k).ker ⧸
    ((realArchimedeanPeriodicDiff M (k - 1)).range.comap
      (realArchimedeanPeriodicDiff M k).ker.subtype)

instance instAddCommGroupRealTwoAdicCochain (M : Type*) [AddCommGroup M] (k : ℕ) :
    AddCommGroup (RealTwoAdicCochain M k) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- **Sharpness Counterexample 2 (`p = 2` real archimedean `H^k(ℝ, ℤ/2ℤ)` infinite tail vs odd `p`
vanishing)**: over `ℚ` at `p = 2`, `HasPoitouTateCohomDimLeTwo ℚ {2} 2` fails, and
`RealTwoAdicCochain (ZMod 2) k` has non-trivial order `2` in EVERY degree `k ≥ 3` (obstructing
nine-term termination at `k = 2`), whereas `RealTwoAdicCochain (ZMod 5) k` vanishes (`|·| = 1`) for
every `k ≥ 1`. -/
theorem realArchimedean_twoAdic_infinite_tail_sharpness :
    ¬ HasPoitouTateCohomDimLeTwo ℚ {2} 2 ∧
    (∀ k : ℕ, 3 ≤ k → Nat.card (RealTwoAdicCochain (ZMod 2) k) = 2) ∧
    (∀ k : ℕ, 1 ≤ k → Nat.card (RealTwoAdicCochain (ZMod 5) k) = 1) := by
  have hDiffZ2Zero : ∀ m : ℕ, realArchimedeanPeriodicDiff (ZMod 2) m = 0 := fun m => by
    unfold realArchimedeanPeriodicDiff
    split_ifs
    · rfl
    · ext x
      change (2 : ℕ) • x = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hCard2 : ∀ k : ℕ, 3 ≤ k → Nat.card (RealTwoAdicCochain (ZMod 2) k) = 2 := fun k _ => by
    let K := (realArchimedeanPeriodicDiff (ZMod 2) k).ker
    let R := (realArchimedeanPeriodicDiff (ZMod 2) (k - 1)).range.comap K.subtype
    have hKTop : K = ⊤ := (congrArg AddMonoidHom.ker (hDiffZ2Zero k)).trans AddMonoidHom.ker_zero
    have hRBot : R = ⊥ := eq_bot_iff.mpr (fun x hx => by
      change x.1 ∈ (realArchimedeanPeriodicDiff (ZMod 2) (k - 1)).range at hx
      rw [hDiffZ2Zero (k - 1), AddMonoidHom.range_zero, AddSubgroup.mem_bot] at hx
      exact Subtype.ext hx)
    have hLag := AddSubgroup.card_mul_index R
    rw [AddSubgroup.index_eq_card] at hLag
    have hCardR : Nat.card ↥R = 1 := hRBot ▸ Nat.card_unique
    have hCardK : Nat.card ↥K = 2 := by
      rw [hKTop]
      exact (Nat.card_congr ⟨Subtype.val, fun z => ⟨z, trivial⟩,
        fun _ => Subtype.ext rfl, fun _ => rfl⟩).trans (Nat.card_zmod 2)
    change Nat.card (↥K ⧸ R) = 2
    rw [hCardR, one_mul, hCardK] at hLag
    exact hLag
  have hCard5 : ∀ k : ℕ, 1 ≤ k → Nat.card (RealTwoAdicCochain (ZMod 5) k) = 1 := fun k _ => by
    let K := (realArchimedeanPeriodicDiff (ZMod 5) k).ker
    let R := (realArchimedeanPeriodicDiff (ZMod 5) (k - 1)).range.comap K.subtype
    have h2Bij : Function.Bijective
        ({ toFun := fun x : ZMod 5 => (2 : ℕ) • x, map_zero' := smul_zero 2,
           map_add' := fun a b => smul_add 2 a b } : ZMod 5 →+ ZMod 5) := by
      have h32 : ((3 * 2 : ℕ) : ZMod 5) = 1 := ZMod.val_injective 5 rfl
      have h23 : ((2 * 3 : ℕ) : ZMod 5) = 1 := ZMod.val_injective 5 rfl
      refine ⟨fun a b hab => ?_, fun y => ⟨(3 : ℕ) • y, ?_⟩⟩
      · have h3 : (3 * 2 : ℕ) • a = (3 * 2 : ℕ) • b := by
          rw [mul_smul, mul_smul]
          exact congrArg ((3 : ℕ) • ·) hab
        rwa [nsmul_eq_mul, nsmul_eq_mul, h32, one_mul, one_mul] at h3
      · change (2 : ℕ) • ((3 : ℕ) • y) = y
        rw [← mul_smul, nsmul_eq_mul, h23, one_mul]
    have hSub : Subsingleton (RealTwoAdicCochain (ZMod 5) k) := by
      by_cases hev : Even k
      · have hnotEv : ¬ Even (k - 1) := by rcases hev with ⟨m, hm⟩; rintro ⟨t, ht⟩; omega
        have hRangeTop : (realArchimedeanPeriodicDiff (ZMod 5) (k - 1)).range = ⊤ := by
          unfold realArchimedeanPeriodicDiff; simp only [hnotEv, ↓reduceIte]
          exact AddMonoidHom.range_eq_top.mpr h2Bij.2
        refine ⟨fun q₁ q₂ => ?_⟩
        obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
        obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
        have hmem : x₁ - x₂ ∈ R := by
          change (x₁ - x₂).1 ∈ (realArchimedeanPeriodicDiff (ZMod 5) (k - 1)).range
          rw [hRangeTop]; trivial
        have hq0 : QuotientAddGroup.mk' R (x₁ - x₂) = 0 :=
          (QuotientAddGroup.eq_zero_iff (x₁ - x₂)).mpr hmem
        rw [map_sub] at hq0; exact sub_eq_zero.mp hq0
      · have hKerBot : K = ⊥ := by
          dsimp [K]; unfold realArchimedeanPeriodicDiff; simp only [hev, ↓reduceIte]
          exact eq_bot_iff.mpr (fun x hx => h2Bij.1 hx)
        have hSubK : Subsingleton ↥K := hKerBot ▸ inferInstance
        refine ⟨fun q₁ q₂ => ?_⟩
        obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
        obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
        rw [Subsingleton.elim x₁ x₂]
    exact @Nat.card_unique _ ⟨0⟩ hSub
  exact ⟨not_hasPoitouTateCohomDimLeTwo_rat_two {2}, hCard2, hCard5⟩

/-! ### 1. Coates–Lichtenbaum cyclotomic invariants `w_i(ℚ)` and Bernoulli denominators -/

/-- Global Harris–Segal / Coates–Lichtenbaum cyclotomic invariant `w_i(ℚ) = |H^0(ℚ, ℚ/ℤ(i))|`
(`0` at `i = 0`, `2` for odd `i ≥ 1`, and `2^{2 + v_2(i)} · ∏_{p ≥ 3, (p-1) ∣ i} p^{1 + v_p(i)}` for
even `i ≥ 2`). -/
@[expose] def ratCyclotomicWeight (i : ℕ) : ℕ :=
  if i = 0 then 0
  else if Even i then
    2 ^ (2 + i.factorization 2) *
      ∏ p ∈ (Finset.range (i + 2)).filter (fun p => Nat.Prime p ∧ 3 ≤ p ∧ (p - 1) ∣ i),
        p ^ (1 + i.factorization p)
  else 2

/-- Finite-level cyclic `H^0(F, ℤ/p^v(i))` carrier `ℤ / gcd(p^v, w)ℤ` for `w = w_i(F)`. -/
@[expose] def CyclotomicTwistH0 (p v w : ℕ) : Type :=
  ZMod (Nat.gcd (p ^ v) w)

instance instAddCommGroupCyclotomicTwistH0 (p v w : ℕ) :
    AddCommGroup (CyclotomicTwistH0 p v w) :=
  inferInstanceAs (AddCommGroup (ZMod (Nat.gcd (p ^ v) w)))

/-- Exact `p`-adic stabilization `|CyclotomicTwistH0 p v w| = p ^ min(v, v_p(w))` for `w ≠ 0`. -/
theorem natCard_cyclotomicTwistH0_eq_pow_min {p : ℕ} (hp : Nat.Prime p) (v : ℕ)
    {w : ℕ} (hw : w ≠ 0) :
    Nat.card (CyclotomicTwistH0 p v w) = p ^ min v (w.factorization p) := by
  unfold CyclotomicTwistH0
  rcases (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p ^ v) w) with ⟨k, hkv, hgk⟩
  have hk_fac : k ≤ w.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hw, ← hgk]
    exact Nat.gcd_dvd_right (p ^ v) w
  have hmin_dvd : p ^ min v (w.factorization p) ∣ p ^ k := by
    rw [← hgk]
    exact Nat.dvd_gcd (pow_dvd_pow p (min_le_left _ _))
      ((hp.pow_dvd_iff_le_factorization hw).mpr (min_le_right _ _))
  have hkeq : k = min v (w.factorization p) :=
    le_antisymm (le_min hkv hk_fac) ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hmin_dvd)
  rw [Nat.card_zmod, hgk, hkeq]

/-- Closed evaluations `w_2(ℚ) = 24`, `w_4(ℚ) = 240`, and `w_6(ℚ) = 504`. -/
theorem ratCyclotomicWeight_values :
    ratCyclotomicWeight 2 = 24 ∧
    ratCyclotomicWeight 4 = 240 ∧
    ratCyclotomicWeight 6 = 504 := by
  have hf2_2 : (2 : ℕ).factorization 2 = 1 := by
    simpa using Nat.Prime.factorization_self Nat.prime_two
  have hf2_3 : (2 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hf4_2 : (4 : ℕ).factorization 2 = 2 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hf4_3 : (4 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hf4_5 : (4 : ℕ).factorization 5 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hf6_2 : (6 : ℕ).factorization 2 = 1 := by
    have h6 : (6 : ℕ) = 2 ^ 1 * 3 := by norm_num
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ (2 ∣ 3)), add_zero]
  have hf6_3 : (6 : ℕ).factorization 3 = 1 := by
    have h6 : (6 : ℕ) = 3 ^ 1 * 2 := by norm_num
    rw [h6, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      Nat.Prime.factorization_pow (by norm_num), Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ (3 ∣ 2)), add_zero]
  have hf6_7 : (6 : ℕ).factorization 7 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hS2 : (Finset.range 4).filter (fun p => Nat.Prime p ∧ 3 ≤ p ∧ (p - 1) ∣ 2) = {3} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hp4, _, hp3, _⟩
      omega
    · rintro rfl
      exact ⟨by omega, by norm_num, by omega, by norm_num⟩
  have hS4 : (Finset.range 6).filter (fun p => Nat.Prime p ∧ 3 ≤ p ∧ (p - 1) ∣ 4) = {3, 5} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp6, hpr, hp3, _⟩
      have hcases : p = 3 ∨ p = 4 ∨ p = 5 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        exact (by norm_num : ¬ Nat.Prime 4) hpr
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by omega, by norm_num, by omega, by norm_num⟩
      · exact ⟨by omega, by norm_num, by omega, by norm_num⟩
  have hS6 : (Finset.range 8).filter (fun p => Nat.Prime p ∧ 3 ≤ p ∧ (p - 1) ∣ 6) = {3, 7} := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp8, hpr, hp3, hdvd⟩
      have hcases : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        exact (by norm_num : ¬ Nat.Prime 4) hpr
      · exfalso
        omega
      · exfalso
        exact (by norm_num : ¬ Nat.Prime 6) hpr
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨by omega, by norm_num, by omega, by norm_num⟩
      · exact ⟨by omega, by norm_num, by omega, by norm_num⟩
  have hw2 : ratCyclotomicWeight 2 = 24 := by
    unfold ratCyclotomicWeight
    have hev : Even (2 : ℕ) := ⟨1, rfl⟩
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hev, hS2, Finset.prod_singleton, hf2_2, hf2_3]
    norm_num
  have hw4 : ratCyclotomicWeight 4 = 240 := by
    unfold ratCyclotomicWeight
    have hev : Even (4 : ℕ) := ⟨2, rfl⟩
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hev, hS4]
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, hf4_2, hf4_3, hf4_5]
    norm_num
  have hw6 : ratCyclotomicWeight 6 = 504 := by
    unfold ratCyclotomicWeight
    have hev : Even (6 : ℕ) := ⟨3, rfl⟩
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hev, hS6]
    rw [Finset.prod_insert (by norm_num), Finset.prod_singleton, hf6_2, hf6_3, hf6_7]
    norm_num
  exact ⟨hw2, hw4, hw6⟩

/-- Scaled Bernoulli zeta ratio `B_n / n` (`= -ζ_ℚ(1 - n)` for even `n ≥ 2`). -/
@[expose] noncomputable def bernoulliDivWeight (n : ℕ) : ℚ :=
  bernoulli n / (n : ℚ)

/-- Exact evaluation `bernoulli 4 = -1 / 30` and `bernoulli 6 = 1 / 42` on Mathlib's `bernoulli`. -/
theorem bernoulli_four_and_six_eq :
    bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 := by
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_four]
  have hb5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, by ring⟩ (by omega)
  have hb6 : bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega), bernoulli'_def 6]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, hb5]
    norm_num [Nat.choose_succ_succ]
  exact ⟨hb4, hb6⟩

/-- **Exact Adams–Harris–Segal denominator agreement**: for `i ∈ {2, 4, 6}`, the reduced denominator
of `B_i / (2i)` equals `w_i(ℚ)` (`24, 240, 504`). -/
theorem bernoulli_den_eq_ratCyclotomicWeight :
    (bernoulli 2 / (2 * 2 : ℚ)).den = ratCyclotomicWeight 2 ∧
    (bernoulli 4 / (2 * 4 : ℚ)).den = ratCyclotomicWeight 4 ∧
    (bernoulli 6 / (2 * 6 : ℚ)).den = ratCyclotomicWeight 6 := by
  have hw := ratCyclotomicWeight_values
  have hb := bernoulli_four_and_six_eq
  rw [hw.1, hw.2.1, hw.2.2, bernoulli_two, hb.1, hb.2]
  have h1 : ((6⁻¹ : ℚ) / (2 * 2 : ℚ)) = (1 : ℚ) / 24 := by norm_num
  have h2 : ((-1 / 30 : ℚ) / (2 * 4 : ℚ)) = (-1 : ℚ) / 240 := by norm_num
  have h3 : ((1 / 42 : ℚ) / (2 * 6 : ℚ)) = (1 : ℚ) / 504 := by norm_num
  rw [h1, h2, h3]
  norm_num

/-! ### 2. Von Staudt–Clausen `p`-integrality and Voronoi–Kummer power-sum irregularity -/

/-- **Von Staudt–Clausen `p`-integrality below `p - 1`**: for every prime `p` and every index
`j` with `j + 2 ≤ p`, `p` does not divide `(bernoulli j).den`. -/
theorem not_dvd_bernoulli_den_of_lt {p : ℕ} (hp : Nat.Prime p)
    {j : ℕ} (hj : j + 2 ≤ p) :
    ¬ (p ∣ (bernoulli j).den) := by
  by_cases hj0 : j = 0
  · subst hj0
    rw [bernoulli_zero]
    intro hd
    have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hd
    omega
  · by_cases hj1 : j = 1
    · subst hj1
      rw [bernoulli_one]
      have hd2 : (-1 / 2 : ℚ).den = 2 := by norm_num
      rw [hd2]
      intro hd
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
      · omega
      · omega
    · by_cases hjOdd : Odd j
      · rw [bernoulli_eq_zero_of_odd hjOdd (by omega)]
        intro hd
        have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hd
        have hp2 := hp.two_le
        omega
      · have hjEven : Even j := Nat.not_odd_iff_even.mp hjOdd
        rcases hjEven with ⟨m, hjm⟩
        have hj2m : j = 2 * m := by omega
        subst hj2m
        rcases Bernoulli.vonStaudt_clausen m with ⟨z, hz⟩
        let S := (Finset.range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m)
        let P : ℕ := ∏ q ∈ S, q
        have hCopP : Nat.Coprime p P := by
          rw [Nat.coprime_prod_right_iff]
          intro q hq
          have hqRange : q < 2 * m + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
          have hqPrime : q.Prime := (Finset.mem_filter.mp hq).2.1
          exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => by
            have hle : p ≤ q := Nat.le_of_dvd hqPrime.pos hdvd
            omega)
        have hSumInt : ∃ s : ℤ,
            (∑ q ∈ S, (1 : ℚ) / q) * (P : ℚ) = (s : ℚ) := by
          refine ⟨∑ q ∈ S, ((P / q : ℕ) : ℤ), ?_⟩
          rw [Finset.sum_mul, Int.cast_sum]
          refine Finset.sum_congr rfl (fun q hq => ?_)
          have hqPrime : q.Prime := (Finset.mem_filter.mp hq).2.1
          have hqNe : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hqPrime.ne_zero
          have hqDvd : q ∣ P := Finset.dvd_prod_of_mem (fun x => x) hq
          have hmul : (q : ℚ) * ((P / q : ℕ) : ℚ) = (P : ℚ) := by
            exact_mod_cast Nat.mul_div_cancel' hqDvd
          rw [Int.cast_natCast, one_div_mul_eq_div, div_eq_iff hqNe, mul_comm, hmul]
        rcases hSumInt with ⟨s, hs⟩
        have hBernMul : bernoulli (2 * m) * (P : ℚ) = ((z * (P : ℤ) - s : ℤ) : ℚ) := by
          have hz' : bernoulli (2 * m) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by linarith
          rw [hz', sub_mul, hs]
          push_cast
          ring
        let b := bernoulli (2 * m)
        have hbEq : (b.num : ℚ) / (b.den : ℚ) * (P : ℚ) = ((z * (P : ℤ) - s : ℤ) : ℚ) := by
          rwa [Rat.num_div_den b]
        have hbDenNe : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
        have hCrossQ : (b.num : ℚ) * (P : ℚ) = (((z * (P : ℤ) - s : ℤ)) : ℚ) * (b.den : ℚ) := by
          rw [div_mul_eq_mul_div, div_eq_iff hbDenNe] at hbEq
          exact hbEq
        have hCrossZ : b.num * (P : ℤ) = (z * (P : ℤ) - s) * (b.den : ℤ) := by
          exact_mod_cast hCrossQ
        have hCrossNat : b.den ∣ b.num.natAbs * P := by
          refine ⟨(z * (P : ℤ) - s).natAbs, ?_⟩
          have hAbs := congrArg Int.natAbs hCrossZ
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hAbs
          rw [hAbs, mul_comm]
        have hDenDvdP : b.den ∣ P := b.reduced.symm.dvd_of_dvd_mul_left hCrossNat
        intro hpDen
        have hpGcd : p ∣ Nat.gcd p P := Nat.dvd_gcd dvd_rfl (dvd_trans hpDen hDenDvdP)
        rw [hCopP.gcd_eq_one, Nat.dvd_one] at hpGcd
        omega

/-- **Voronoi–Kummer Power-Sum Irregularity Theorem**: for every prime `p` and `1 ≤ k` with
`2k + 3 ≤ p`, `(p : ℤ)` divides `(bernoulli (2 * k)).num` (and equivalently
`(bernoulliDivWeight (2 * k)).num`) if and only if `p^2` divides `∑_{a=0}^{p-1} a^{2k}`. -/
theorem kummer_bernoulli_num_dvd_iff_powerSum {p : ℕ} (hp : Nat.Prime p)
    {k : ℕ} (hk : 1 ≤ k) (hkp : 2 * k + 3 ≤ p) :
    (((p : ℤ) ∣ (bernoulli (2 * k)).num) ↔
      p ^ 2 ∣ ∑ a ∈ Finset.range p, a ^ (2 * k)) ∧
    (((p : ℤ) ∣ (bernoulliDivWeight (2 * k)).num) ↔
      ((p : ℤ) ∣ (bernoulli (2 * k)).num)) := by
  let D : ℕ := ∏ j ∈ Finset.range (2 * k + 1), (bernoulli j).den
  have hNoDen : ∀ j ∈ Finset.range (2 * k + 1), ¬ (p ∣ (bernoulli j).den) := by
    intro j hj
    have hjlt : j < 2 * k + 1 := Finset.mem_range.mp hj
    exact not_dvd_bernoulli_den_of_lt hp (by omega)
  have hCopD : Nat.Coprime p D :=
    Nat.coprime_prod_right_iff.mpr (fun j hj => (hp.coprime_iff_not_dvd).mpr (hNoDen j hj))
  have hCop2k1 : Nat.Coprime p (2 * k + 1) :=
    (hp.coprime_iff_not_dvd).mpr (fun hd => by
      have hle := Nat.le_of_dvd (by omega) hd
      omega)
  let b2k := bernoulli (2 * k)
  have hMem2k : 2 * k ∈ Finset.range (2 * k + 1) := Finset.mem_range.mpr (by omega)
  have hDenDvdD : b2k.den ∣ D := Finset.dvd_prod_of_mem (fun j => (bernoulli j).den) hMem2k
  let D' : ℕ := D / b2k.den
  have hDD' : b2k.den * D' = D := Nat.mul_div_cancel' hDenDvdD
  have hCopD' : Nat.Coprime p D' := by
    apply (hp.coprime_iff_not_dvd).mpr
    intro hd'
    have hdD : p ∣ D := by
      rw [← hDD']
      exact dvd_mul_of_dvd_right hd' b2k.den
    have hg : p ∣ Nat.gcd p D := Nat.dvd_gcd dvd_rfl hdD
    rw [hCopD.gcd_eq_one, Nat.dvd_one] at hg
    have hp2 := hp.two_le
    omega
  have hTermInt : ∀ j ∈ Finset.range (2 * k + 1),
      bernoulli j * (D : ℚ) =
        ((bernoulli j).num * ((D / (bernoulli j).den : ℕ) : ℤ) : ℚ) := by
    intro j hj
    have hjdvd : (bernoulli j).den ∣ D := Finset.dvd_prod_of_mem (fun t => (bernoulli t).den) hj
    have hjNe : ((bernoulli j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bernoulli j).den_nz
    have hmul : ((bernoulli j).den : ℚ) * ((D / (bernoulli j).den : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hjdvd
    conv_lhs => rw [← Rat.num_div_den (bernoulli j)]
    rw [div_mul_eq_mul_div, div_eq_iff hjNe, Int.cast_natCast,
      mul_assoc, mul_comm ((D / (bernoulli j).den : ℕ) : ℚ), hmul]
  let S_pow : ℕ := ∑ a ∈ Finset.range p, a ^ (2 * k)
  have hFaul := sum_range_pow p (2 * k)
  have h2k1Ne : ((2 * k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hClearedQ :
      (((2 * k + 1) * D * S_pow : ℕ) : ℚ) =
        ∑ j ∈ Finset.range (2 * k + 1),
          ((bernoulli j).num * ((D / (bernoulli j).den : ℕ) : ℤ) : ℚ) *
            (((2 * k + 1).choose j : ℕ) : ℚ) * (p : ℚ) ^ (2 * k + 1 - j) := by
    have hLHS : (((2 * k + 1) * D * S_pow : ℕ) : ℚ) =
        ((2 * k + 1 : ℕ) : ℚ) * (D : ℚ) * (∑ a ∈ Finset.range p, (a : ℚ) ^ (2 * k)) := by
      dsimp [S_pow]
      push_cast
      ring
    rw [hLHS, hFaul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hc : ((2 * k : ℕ) : ℚ) + 1 = ((2 * k + 1 : ℕ) : ℚ) := by norm_cast
    have heq : ((2 * k + 1 : ℕ) : ℚ) * (D : ℚ) *
        (bernoulli j * ↑((2 * k + 1).choose j) * (p : ℚ) ^ (2 * k + 1 - j) / (↑(2 * k) + 1)) =
        (bernoulli j * (D : ℚ)) * ↑((2 * k + 1).choose j) * (p : ℚ) ^ (2 * k + 1 - j) := by
      rw [hc]
      apply mul_right_cancel₀ h2k1Ne
      calc ((2 * k + 1 : ℕ) : ℚ) * (D : ℚ) *
            (bernoulli j * ↑((2 * k + 1).choose j) * (p : ℚ) ^ (2 * k + 1 - j) / ↑(2 * k + 1)) *
              ↑(2 * k + 1)
          = ((2 * k + 1 : ℕ) : ℚ) * (D : ℚ) *
              ((bernoulli j * ↑((2 * k + 1).choose j) * (p : ℚ) ^ (2 * k + 1 - j) /
                ↑(2 * k + 1)) * ↑(2 * k + 1)) := by ring
        _ = ((2 * k + 1 : ℕ) : ℚ) * (D : ℚ) *
              (bernoulli j * ↑((2 * k + 1).choose j) * (p : ℚ) ^ (2 * k + 1 - j)) := by
              rw [div_mul_cancel₀ _ h2k1Ne]
        _ = (bernoulli j * (D : ℚ)) * ↑((2 * k + 1).choose j) *
              (p : ℚ) ^ (2 * k + 1 - j) * ↑(2 * k + 1) := by ring
    rw [heq, hTermInt j hj]
  rw [Finset.sum_range_succ] at hClearedQ
  have hChooseLast : (2 * k + 1).choose (2 * k) = 2 * k + 1 := by
    have hsub : 2 * k + 1 - 2 * k = 1 := by omega
    rw [← Nat.choose_symm (by omega : 2 * k ≤ 2 * k + 1), hsub, Nat.choose_one_right]
  have hSubLast : 2 * k + 1 - 2 * k = 1 := by omega
  let lowSumZ : ℤ := ∑ j ∈ Finset.range (2 * k),
    (bernoulli j).num * ((D / (bernoulli j).den : ℕ) : ℤ) *
      (((2 * k + 1).choose j : ℕ) : ℤ) * (p : ℤ) ^ (2 * k + 1 - j)
  have hClearedZ :
      (((2 * k + 1) * D * S_pow : ℕ) : ℤ) =
        lowSumZ + b2k.num * (D' : ℤ) * ((2 * k + 1 : ℕ) : ℤ) * (p : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_natCast, hClearedQ, hChooseLast, hSubLast, pow_one]
    dsimp [lowSumZ, b2k, D']
    push_cast
    ring
  have hp2DvdLow : ((p ^ 2 : ℕ) : ℤ) ∣ lowSumZ := by
    refine Finset.dvd_sum (fun j hj => ?_)
    have hjlt : j < 2 * k := Finset.mem_range.mp hj
    have hexp : 2 ≤ 2 * k + 1 - j := by omega
    have hp2pow : (p : ℤ) ^ 2 ∣ (p : ℤ) ^ (2 * k + 1 - j) := pow_dvd_pow (p : ℤ) hexp
    have hcastp2 : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) ^ 2 := by
      push_cast
      rfl
    rw [hcastp2]
    exact dvd_mul_of_dvd_right hp2pow _
  have hIff1 : ((p : ℤ) ∣ b2k.num) ↔ p ^ 2 ∣ S_pow := by
    constructor
    · rintro ⟨t, ht⟩
      have hp2Term : ((p ^ 2 : ℕ) : ℤ) ∣
          b2k.num * (D' : ℤ) * ((2 * k + 1 : ℕ) : ℤ) * (p : ℤ) := by
        refine ⟨t * (D' : ℤ) * ((2 * k + 1 : ℕ) : ℤ), ?_⟩
        rw [ht]
        push_cast
        ring
      have hp2LHS : ((p ^ 2 : ℕ) : ℤ) ∣ (((2 * k + 1) * D * S_pow : ℕ) : ℤ) := by
        rw [hClearedZ]
        exact dvd_add hp2DvdLow hp2Term
      have hp2Nat : p ^ 2 ∣ ((2 * k + 1) * D) * S_pow := by exact_mod_cast hp2LHS
      have hCopProd : Nat.Coprime (p ^ 2) ((2 * k + 1) * D) :=
        (hCop2k1.mul_right hCopD).pow_left 2
      exact hCopProd.dvd_of_dvd_mul_left hp2Nat
    · intro hSpow
      have hp2LHS : ((p ^ 2 : ℕ) : ℤ) ∣ (((2 * k + 1) * D * S_pow : ℕ) : ℤ) := by
        rcases hSpow with ⟨u, hu⟩
        refine ⟨(((2 * k + 1) * D * u : ℕ) : ℤ), ?_⟩
        rw [hu]
        push_cast
        ring
      have hp2Term : ((p ^ 2 : ℕ) : ℤ) ∣
          b2k.num * (D' : ℤ) * ((2 * k + 1 : ℕ) : ℤ) * (p : ℤ) := by
        have hsub : b2k.num * (D' : ℤ) * ((2 * k + 1 : ℕ) : ℤ) * (p : ℤ) =
            (((2 * k + 1) * D * S_pow : ℕ) : ℤ) - lowSumZ := by linarith
        rw [hsub]
        exact dvd_sub hp2LHS hp2DvdLow
      rcases hp2Term with ⟨m, hm⟩
      have hpCancel : b2k.num * ((D' * (2 * k + 1) : ℕ) : ℤ) * (p : ℤ) =
          ((p : ℤ) * m) * (p : ℤ) := by
        push_cast at hm ⊢
        linarith
      have hpNeZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hDivP : (p : ℤ) ∣ ((D' * (2 * k + 1) : ℕ) : ℤ) * b2k.num :=
        ⟨m, by linarith [mul_right_cancel₀ hpNeZ hpCancel]⟩
      have hCopInt : IsCoprime (p : ℤ) (((D' * (2 * k + 1) : ℕ) : ℤ)) :=
        Nat.isCoprime_iff_coprime.mpr (hCopD'.mul_right hCop2k1)
      exact hCopInt.dvd_of_dvd_mul_left hDivP
  refine ⟨hIff1, ?_⟩
  let q := bernoulliDivWeight (2 * k)
  have hqDenNeQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hqEq : (q.num : ℚ) / (q.den : ℚ) =
      (b2k.num : ℚ) / ((b2k.den * (2 * k) : ℕ) : ℚ) := by
    rw [Rat.num_div_den q]
    change b2k / ((2 * k : ℕ) : ℚ) = _
    conv_lhs => rw [← Rat.num_div_den b2k]
    rw [div_div]
    push_cast
    rfl
  have hCrossQ : (q.num : ℚ) * ((b2k.den * (2 * k) : ℕ) : ℚ) =
      (b2k.num : ℚ) * (q.den : ℚ) := by
    rw [div_eq_div_iff hqDenNeQ (by positivity)] at hqEq
    exact hqEq
  have hCrossZ : ((b2k.den * (2 * k) : ℕ) : ℤ) * q.num = (q.den : ℤ) * b2k.num := by
    have h1 : q.num * ((b2k.den * (2 * k) : ℕ) : ℤ) = b2k.num * (q.den : ℤ) := by
      exact_mod_cast hCrossQ
    linarith
  have hCop2k : Nat.Coprime p (2 * k) :=
    (hp.coprime_iff_not_dvd).mpr (fun hd => by
      have hle := Nat.le_of_dvd (by omega) hd
      omega)
  have hCopB : Nat.Coprime p (b2k.den * (2 * k)) :=
    ((hp.coprime_iff_not_dvd).mpr (hNoDen (2 * k) hMem2k)).mul_right hCop2k
  have hqDenDvd : q.den ∣ b2k.den * (2 * k) := by
    have hAbs := congrArg Int.natAbs hCrossZ
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hAbs
    exact q.reduced.symm.dvd_of_dvd_mul_right ⟨b2k.num.natAbs, by linarith⟩
  have hCopQDen : Nat.Coprime p q.den :=
    (hp.coprime_iff_not_dvd).mpr (fun hd => by
      have hdB : p ∣ b2k.den * (2 * k) := dvd_trans hd hqDenDvd
      have hg : p ∣ Nat.gcd p (b2k.den * (2 * k)) := Nat.dvd_gcd dvd_rfl hdB
      rw [hCopB.gcd_eq_one, Nat.dvd_one] at hg
      have hp2 := hp.two_le
      omega)
  constructor
  · intro hpQ
    have hdR : (p : ℤ) ∣ (q.den : ℤ) * b2k.num := by
      rw [← hCrossZ]
      exact dvd_mul_of_dvd_right hpQ _
    exact (Nat.isCoprime_iff_coprime.mpr hCopQDen).dvd_of_dvd_mul_left hdR
  · intro hpB
    have hdL : (p : ℤ) ∣ ((b2k.den * (2 * k) : ℕ) : ℤ) * q.num := by
      rw [hCrossZ]
      exact dvd_mul_of_dvd_right hpB _
    exact (Nat.isCoprime_iff_coprime.mpr hCopB).dvd_of_dvd_mul_left hdL

/-- Kummer's regular prime predicate: an odd prime `p` is regular when `p` divides no even
Bernoulli numerator `(bernoulli (2 * k)).num` for `2 ≤ 2 * k ≤ p - 3`. -/
@[expose] def IsRegularPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ Odd p ∧ ∀ k : ℕ, 1 ≤ k → 2 * k + 3 ≤ p → ¬ ((p : ℤ) ∣ (bernoulli (2 * k)).num)

/-- **Regularity of `p = 3, 5, 7, 11`** proved directly on Mathlib's `bernoulli`. -/
theorem regular_primes_three_five_seven_eleven :
    IsRegularPrime 3 ∧ IsRegularPrime 5 ∧ IsRegularPrime 7 ∧ IsRegularPrime 11 := by
  have h3 : IsRegularPrime 3 := ⟨by norm_num, ⟨1, by ring⟩, fun k hk hkp => by omega⟩
  have h5 : IsRegularPrime 5 := by
    refine ⟨by norm_num, ⟨2, by ring⟩, fun k hk hkp => ?_⟩
    have hk1 : k = 1 := by omega
    subst hk1
    rw [bernoulli_two]
    norm_num
  have h7 : IsRegularPrime 7 := by
    refine ⟨by norm_num, ⟨3, by ring⟩, fun k hk hkp => ?_⟩
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · rw [bernoulli_two]
      norm_num
    · rw [bernoulli_four_and_six_eq.1]
      norm_num
  have h11 : IsRegularPrime 11 := by
    refine ⟨by norm_num, ⟨5, by ring⟩, fun k hk hkp => ?_⟩
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · rw [bernoulli_two]
      norm_num
    · rw [bernoulli_four_and_six_eq.1]
      norm_num
    · rw [bernoulli_four_and_six_eq.2]
      norm_num
    · rw [(kummer_bernoulli_num_dvd_iff_powerSum (p := 11) (by norm_num)
        (k := 4) (by omega) (by omega)).1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
  exact ⟨h3, h5, h7, h11⟩

/-- **Kummer's Irregular Prime `p = 37` at `2i = 32` (`37 ∣ B_{32}/32`)**: proved directly on
Mathlib's `bernoulli 32` via `kummer_bernoulli_num_dvd_iff_powerSum`. -/
theorem irregular_thirtySeven_bernoulli32 :
    (37 : ℤ) ∣ (bernoulli 32).num ∧
    (37 : ℤ) ∣ (bernoulliDivWeight 32).num ∧
    ¬ IsRegularPrime 37 := by
  have hEqv := kummer_bernoulli_num_dvd_iff_powerSum (p := 37) (by norm_num)
    (k := 16) (by omega) (by omega)
  have hPowSum : 37 ^ 2 ∣ ∑ a ∈ Finset.range 37, a ^ (2 * 16) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have hNum32 : (37 : ℤ) ∣ (bernoulli 32).num := hEqv.1.mpr hPowSum
  have hDiv32 : (37 : ℤ) ∣ (bernoulliDivWeight 32).num := hEqv.2.mpr hNum32
  have hIrreg : ¬ IsRegularPrime 37 := fun hReg => hReg.2.2 16 (by omega) (by omega) hNum32
  exact ⟨hNum32, hDiv32, hIrreg⟩

/-- Quotient group `ℚ / ℤ` modeling divisible local Brauer invariant groups at `i = 1`. -/
@[expose] def RatModInt : Type :=
  ℚ ⧸ (Int.castAddHom ℚ).range

instance instAddCommGroupRatModInt : AddCommGroup RatModInt :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- Local Brauer invariant sum homomorphism `⨁_{j=1}^g A →+ A` (`f ↦ ∑_j f(j)`). -/
@[expose] def brauerInvariantSumHom (A : Type*) [AddCommGroup A] (g : ℕ) : (Fin g → A) →+ A where
  toFun f := ∑ j : Fin g, f j
  map_zero' := Finset.sum_const_zero
  map_add' _ _ := Finset.sum_add_distrib

/-- Weight `i = 1` Brauer / `ζ_F(0)` pole `H^2` kernel `ker(∑_{w | p} inv_w : A^g →+ A)`. -/
@[expose] def BrauerSumZeroH2 (A : Type*) [AddCommGroup A] (g : ℕ) : Type _ :=
  ↥(brauerInvariantSumHom A g).ker

instance instAddCommGroupBrauerSumZeroH2 (A : Type*) [AddCommGroup A] (g : ℕ) :
    AddCommGroup (BrauerSumZeroH2 A g) :=
  AddSubgroup.toAddCommGroup _

/-- **Sharpness at the `i = 1` pole (`s = 1 - i = 0`)**:
1. For every `g ≥ 1`, `0 → BrauerSumZeroH2 A g → (Fin g → A) --sum--> A → 0` is short exact
   (`brauerInvariantSumHom A g` is surjective).
2. Whenever `g = 2` primes of `F` lie above `p` (e.g. `p = 5` in `ℚ(i)`), mod-`p^v` orders
   `|BrauerSumZeroH2 (ZMod (p^v)) 2| = p^v` diverge as `v → ∞`, and with divisible coefficients
   `RatModInt = ℚ/ℤ`, `BrauerSumZeroH2 RatModInt 2` is **infinite** (`¬ Finite`)! -/
theorem brauerInvariant_shortExact_and_infinite_pole :
    (∀ (A : Type) [AddCommGroup A] {g : ℕ}, 1 ≤ g →
      Function.Surjective (brauerInvariantSumHom A g)) ∧
    (∀ {p v : ℕ}, 1 ≤ p →
      Nat.card (BrauerSumZeroH2 (ZMod (p ^ v)) 2) = p ^ v) ∧
    ¬ Finite (BrauerSumZeroH2 RatModInt 2) := by
  have hSurj : ∀ (A : Type) [AddCommGroup A] {g : ℕ}, 1 ≤ g →
      Function.Surjective (brauerInvariantSumHom A g) := by
    intro A _ g hg a
    let j0 : Fin g := ⟨0, hg⟩
    refine ⟨fun j => if j = j0 then a else 0, ?_⟩
    change ∑ j : Fin g, (if j = j0 then a else 0) = a
    simp
  have hCardMod : ∀ {p v : ℕ}, 1 ≤ p →
      Nat.card (BrauerSumZeroH2 (ZMod (p ^ v)) 2) = p ^ v := by
    intro p v _
    let eqv : ZMod (p ^ v) ≃+ BrauerSumZeroH2 (ZMod (p ^ v)) 2 :=
      { toFun := fun x => ⟨fun j => if j.1 = 0 then x else -x, by
          change ∑ j : Fin 2, (if j.1 = 0 then x else -x) = 0
          rw [Fin.sum_univ_two]
          exact add_neg_cancel x⟩
        invFun := fun y => y.1 ⟨0, by omega⟩
        left_inv := fun x => rfl
        right_inv := fun y => Subtype.ext (funext fun j => by
          have hsum : y.1 ⟨0, by omega⟩ + y.1 ⟨1, by omega⟩ = 0 := by
            have hy := y.2
            change ∑ t : Fin 2, y.1 t = 0 at hy
            rwa [Fin.sum_univ_two] at hy
          rcases j with ⟨m, hm⟩
          by_cases hm0 : m = 0
          · subst hm0
            rfl
          · have hm1 : m = 1 := by omega
            subst hm1
            change -y.1 ⟨0, by omega⟩ = y.1 ⟨1, by omega⟩
            exact neg_eq_of_add_eq_zero_right hsum)
        map_add' := fun a b => Subtype.ext (funext fun j => by
          change (if j.1 = 0 then a + b else -(a + b)) =
            (if j.1 = 0 then a else -a) + (if j.1 = 0 then b else -b)
          split_ifs
          · rfl
          · exact neg_add a b) }
    rw [← Nat.card_congr eqv.toEquiv]
    exact Nat.card_zmod (p ^ v)
  have hInf : ¬ Finite (BrauerSumZeroH2 RatModInt 2) := by
    let mkQ := QuotientAddGroup.mk' (Int.castAddHom ℚ).range
    let seq : ℕ → BrauerSumZeroH2 RatModInt 2 := fun n =>
      ⟨fun j => if j.1 = 0 then mkQ (1 / ((n + 2 : ℕ) : ℚ)) else -mkQ (1 / ((n + 2 : ℕ) : ℚ)), by
        change ∑ j : Fin 2,
          (if j.1 = 0 then mkQ (1 / ((n + 2 : ℕ) : ℚ)) else -mkQ (1 / ((n + 2 : ℕ) : ℚ))) = 0
        rw [Fin.sum_univ_two]
        exact add_neg_cancel _⟩
    have hinj : Function.Injective seq := by
      intro m n hmn
      have h0 : (seq m).1 ⟨0, by omega⟩ = (seq n).1 ⟨0, by omega⟩ :=
        congrArg (fun z => z.1 ⟨0, by omega⟩) hmn
      change mkQ (1 / ((m + 2 : ℕ) : ℚ)) = mkQ (1 / ((n + 2 : ℕ) : ℚ)) at h0
      have hdiff0 : mkQ (1 / ((m + 2 : ℕ) : ℚ) - 1 / ((n + 2 : ℕ) : ℚ)) = 0 := by
        rw [map_sub, h0, sub_self]
      rcases (QuotientAddGroup.eq_zero_iff _).mp hdiff0 with ⟨z, hz⟩
      change (z : ℚ) = 1 / ((m + 2 : ℕ) : ℚ) - 1 / ((n + 2 : ℕ) : ℚ) at hz
      have hmPos : (0 : ℚ) < ((m + 2 : ℕ) : ℚ) := by positivity
      have hnPos : (0 : ℚ) < ((n + 2 : ℕ) : ℚ) := by positivity
      have hmLt1 : 1 / ((m + 2 : ℕ) : ℚ) < 1 :=
        (div_lt_one hmPos).mpr (by exact_mod_cast (by omega : 1 < m + 2))
      have hnLt1 : 1 / ((n + 2 : ℕ) : ℚ) < 1 :=
        (div_lt_one hnPos).mpr (by exact_mod_cast (by omega : 1 < n + 2))
      have hmNonneg : (0 : ℚ) < 1 / ((m + 2 : ℕ) : ℚ) := by positivity
      have hnNonneg : (0 : ℚ) < 1 / ((n + 2 : ℕ) : ℚ) := by positivity
      have hzGt : (-1 : ℚ) < (z : ℚ) := by linarith
      have hzLt : (z : ℚ) < 1 := by linarith
      have hzBounds : -1 < z ∧ z < 1 := ⟨by exact_mod_cast hzGt, by exact_mod_cast hzLt⟩
      have hz0 : z = 0 := by omega
      rw [hz0, Int.cast_zero] at hz
      have hEqDiv : 1 / ((m + 2 : ℕ) : ℚ) = 1 / ((n + 2 : ℕ) : ℚ) := sub_eq_zero.mp hz.symm
      rw [one_div, one_div] at hEqDiv
      have hEqCast : ((m + 2 : ℕ) : ℚ) = ((n + 2 : ℕ) : ℚ) := inv_inj.mp hEqDiv
      have hEqNat : m + 2 = n + 2 := Nat.cast_injective hEqCast
      omega
    intro hFin
    have hFinNat : Finite ℕ := Finite.of_injective seq hinj
    exact Infinite.not_finite hFinNat
  exact ⟨hSurj, hCardMod, hInf⟩

end PaperLib.NumberTheory.Iwasawa.BernoulliRegularity

end
