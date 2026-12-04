module

public import PaperLib.LinearAlgebra.Matrix.HadamardMatrix.Circulant
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Obstructions for Circulant Hadamard Matrices

This module proves the classical cyclotomic obstructions to circulant Hadamard matrices under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Prime-power cyclotomic divisibility**: in the ring of integers `𝓞 K` of
   `K = CyclotomicField (p ^ (k + 1)) ℚ`, if `x * conj x = p ^ (2 * r) * M` (for the Galois
   automorphism `ζ ↦ ζ⁻¹`), then `p ^ r ∣ x` in `𝓞 K`. Extracting basis coordinates gives integer
   congruences for `p = 2` (all powers `2 ^ (k + 1)`) and `p ^ (k + 1) = 9` (`p = 3, k = 1`).
2. **Storer–Turyn parity theorem (1961 / Turyn 1965)**: every cyclic circulant Hadamard matrix of
   order `N > 1` satisfies `N = 4 * h ^ 2` with `Odd h`. In particular, no circulant Hadamard matrix
   exists when `h` is even (such as order `16`).
3. **Order `36` nonexistence (Turyn 1965)**: no circulant Hadamard matrix of order `36` exists.
   Combined with Storer–Turyn parity, no circulant Hadamard matrix exists of any order
   `4 < N < 100`.

## Main declarations

- `PaperLib.Matrix.cyclotomicConjInt`, `PaperLib.Matrix.cyclotomicConjInt_mul_self_eq_one`,
  `PaperLib.Matrix.cyclotomicConjInt_pow_mul`,
  `PaperLib.Matrix.cyclotomic_prime_pow_dvd_of_mul_conj_eq`,
  `PaperLib.Matrix.two_pow_cyclotomic_dvd_coeff_sub`,
  `PaperLib.Matrix.nine_cyclotomic_three_dvd_coeff_diff`:
  cyclotomic conjugation, prime-power divisibility from norm equations in
  `𝓞 (CyclotomicField (p ^ (k + 1)) ℚ)`, and basis-coordinate congruence extraction.
- `PaperLib.Matrix.IsHadamard.circulant_zmod_odd_of_card_eq_four_mul_sq`,
  `PaperLib.Matrix.IsHadamard.circulant_zmod_exists_odd_sq_four_mul`,
  `PaperLib.Matrix.ExistsCirculantHadamard.exists_odd_sq_four_mul`,
  `PaperLib.Matrix.not_existsCirculantHadamard_of_gt_one_of_even_sqrt`,
  `PaperLib.Matrix.not_existsCirculantHadamard_sixteen`:
  Storer–Turyn parity theorem (`Odd h` in `N = 4 * h ^ 2`) and order-`16` obstruction.
- `PaperLib.Matrix.not_isHadamard_circulant_zmod_36`,
  `PaperLib.Matrix.not_existsCirculantHadamard_thirtySix`,
  `PaperLib.Matrix.not_existsCirculantHadamard_four_mul_of_gt_one_of_lt_twentyFive`:
  Turyn's order-`36` nonexistence theorem and exclusion of all orders `4 < 4 * m < 100`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open Algebra IsCyclotomicExtension NumberField Polynomial

/-! ### 1. Prime-Power Cyclotomic Divisibility and Coordinate Extraction -/

section CyclotomicDivisibility

open scoped Cyclotomic

/-- Ring automorphism on the ring of integers of `CyclotomicField n ℚ` sending every `n`-th root
of unity to its inverse. -/
noncomputable def cyclotomicConjInt (n : ℕ) [NeZero n] :
    𝓞 (CyclotomicField n ℚ) ≃+* 𝓞 (CyclotomicField n ℚ) :=
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let τ : CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ :=
    (IsCyclotomicExtension.autEquivPow (CyclotomicField n ℚ)
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos n))).symm (-1)
  { toFun := NumberField.RingOfIntegers.mapRingHom τ.toRingHom
    invFun := NumberField.RingOfIntegers.mapRingHom τ.symm.toRingHom
    left_inv := fun x ↦ by
      ext
      change τ.symm (τ (x : CyclotomicField n ℚ)) = x
      simp
    right_inv := fun x ↦ by
      ext
      change τ (τ.symm (x : CyclotomicField n ℚ)) = x
      simp
    map_mul' := map_mul _
    map_add' := map_add _ }

/-- `cyclotomicConjInt n` sends any `n`-th root of unity in `𝓞 (CyclotomicField n ℚ)` to its
multiplicative inverse. -/
theorem cyclotomicConjInt_mul_self_eq_one {n : ℕ} [NeZero n]
    {u : 𝓞 (CyclotomicField n ℚ)} (hu : u ^ n = 1) :
    cyclotomicConjInt n u * u = 1 := by
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  have : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
    CyclotomicField.isCyclotomicExtension n ℚ
  let hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  let τ : CyclotomicField n ℚ ≃ₐ[ℚ] CyclotomicField n ℚ :=
    (IsCyclotomicExtension.autEquivPow (CyclotomicField n ℚ) hirr).symm (-1)
  have huK : (u : CyclotomicField n ℚ) ^ n = 1 := by
    exact_mod_cast hu
  have hpow : τ (u : CyclotomicField n ℚ) = (u : CyclotomicField n ℚ) ^ ((-1 : ZMod n).val) := by
    change ((IsCyclotomicExtension.autEquivPow (CyclotomicField n ℚ) hirr).symm (-1))
        (u : CyclotomicField n ℚ) = _
    rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one _ hirr _ huK,
      MulEquiv.apply_symm_apply]
    simp
  have hmulK : τ (u : CyclotomicField n ℚ) * (u : CyclotomicField n ℚ) = 1 := by
    rw [hpow, ← pow_succ]
    have hdvd : n ∣ ((-1 : ZMod n).val + 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      simp
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, pow_mul, huK, one_pow]
  ext
  simpa [cyclotomicConjInt, τ] using hmulK

/-- `cyclotomicConjInt n` sends `u ^ k` to `(u ^ k)⁻¹` whenever `cyclotomicConjInt n u * u = 1`. -/
theorem cyclotomicConjInt_pow_mul {n : ℕ} [NeZero n]
    {u : 𝓞 (CyclotomicField n ℚ)} (hu : cyclotomicConjInt n u * u = 1) (k : ℕ) :
    cyclotomicConjInt n (u ^ k) * u ^ k = 1 := by
  rw [map_pow, ← mul_pow, hu, one_pow]

/-- In `𝓞 (CyclotomicField (p ^ (k + 1)) ℚ)`, if `x * cyclotomicConjInt _ x = p ^ (2 * r) * M`,
then `p ^ r` divides `x` in `𝓞 (CyclotomicField (p ^ (k + 1)) ℚ)`. -/
theorem cyclotomic_prime_pow_dvd_of_mul_conj_eq (p k r : ℕ) [Fact p.Prime]
    {x M : 𝓞 (CyclotomicField (p ^ (k + 1)) ℚ)}
    (hx : x * cyclotomicConjInt (p ^ (k + 1)) x =
      (p : 𝓞 (CyclotomicField (p ^ (k + 1)) ℚ)) ^ (2 * r) * M) :
    (p : 𝓞 (CyclotomicField (p ^ (k + 1)) ℚ)) ^ r ∣ x := by
  have hnz_rat : NeZero ((p ^ (k + 1) : ℕ) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)⟩
  have hcyc : IsCyclotomicExtension {p ^ (k + 1)} ℚ (CyclotomicField (p ^ (k + 1)) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p ^ (k + 1)) ℚ
  let ζ := IsCyclotomicExtension.zeta (p ^ (k + 1)) ℚ (CyclotomicField (p ^ (k + 1)) ℚ)
  have hζ : IsPrimitiveRoot ζ (p ^ (k + 1)) :=
    IsCyclotomicExtension.zeta_spec (p ^ (k + 1)) ℚ (CyclotomicField (p ^ (k + 1)) ℚ)
  let π : 𝓞 (CyclotomicField (p ^ (k + 1)) ℚ) := hζ.toInteger - 1
  have hπ_prime : Prime π := hζ.zeta_sub_one_prime
  let N := Module.finrank ℚ (CyclotomicField (p ^ (k + 1)) ℚ)
  have hspan_p :
      Ideal.span {(p : 𝓞 (CyclotomicField (p ^ (k + 1)) ℚ))} = Ideal.span {π ^ N} := by
    have hmap := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow p k hζ
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_pow] at hmap
    simpa [π, N] using hmap
  have hassoc_p : Associated (p : 𝓞 (CyclotomicField (p ^ (k + 1)) ℚ)) (π ^ N) :=
    Ideal.span_singleton_eq_span_singleton.mp hspan_p
  have hassoc_pow :
      ∀ e : ℕ, Associated ((p : 𝓞 (CyclotomicField (p ^ (k + 1)) ℚ)) ^ e) (π ^ (e * N)) :=
    fun e ↦ by
      obtain ⟨u, hu⟩ := hassoc_p
      refine ⟨u ^ e, ?_⟩
      rw [Units.val_pow_eq_pow_val, ← mul_pow, hu, ← pow_mul, mul_comm N e]
  have hconj_pi : Associated π (cyclotomicConjInt (p ^ (k + 1)) π) := by
    have hu1 : hζ.toInteger ^ (p ^ (k + 1)) = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
    have hmul : cyclotomicConjInt (p ^ (k + 1)) hζ.toInteger * hζ.toInteger = 1 :=
      cyclotomicConjInt_mul_self_eq_one hu1
    have hEq :
        π * (-cyclotomicConjInt (p ^ (k + 1)) hζ.toInteger) =
          cyclotomicConjInt (p ^ (k + 1)) π := by
      dsimp [π]
      rw [map_sub, map_one]
      calc
        (hζ.toInteger - 1) * (-cyclotomicConjInt (p ^ (k + 1)) hζ.toInteger)
          = cyclotomicConjInt (p ^ (k + 1)) hζ.toInteger -
              cyclotomicConjInt (p ^ (k + 1)) hζ.toInteger * hζ.toInteger := by ring
        _ = cyclotomicConjInt (p ^ (k + 1)) hζ.toInteger - 1 := by rw [hmul]
    have hunit : IsUnit (-cyclotomicConjInt (p ^ (k + 1)) hζ.toInteger) :=
      (IsUnit.of_mul_eq_one _ hmul).neg
    exact ⟨hunit.unit, hEq⟩
  have heq_mult : emultiplicity π (cyclotomicConjInt (p ^ (k + 1)) x) = emultiplicity π x := by
    have hiff : ∀ m : ℕ, (m : ℕ∞) ≤ emultiplicity π (cyclotomicConjInt (p ^ (k + 1)) x) ↔
        (m : ℕ∞) ≤ emultiplicity π x := fun m ↦ by
      rw [← pow_dvd_iff_le_emultiplicity, ← pow_dvd_iff_le_emultiplicity]
      have hpow_assoc : Associated (π ^ m) ((cyclotomicConjInt (p ^ (k + 1)) π) ^ m) := by
        obtain ⟨u, hu⟩ := hconj_pi
        refine ⟨u ^ m, ?_⟩
        rw [Units.val_pow_eq_pow_val, ← mul_pow, hu]
      constructor
      · intro hm
        have hm' :
            (cyclotomicConjInt (p ^ (k + 1)) π) ^ m ∣ cyclotomicConjInt (p ^ (k + 1)) x :=
          hpow_assoc.symm.dvd.trans hm
        rw [← map_pow] at hm'
        exact (_root_.map_dvd_iff (cyclotomicConjInt (p ^ (k + 1)))).mp hm'
      · intro hm
        have hm' :
            cyclotomicConjInt (p ^ (k + 1)) (π ^ m) ∣ cyclotomicConjInt (p ^ (k + 1)) x :=
          (_root_.map_dvd_iff (cyclotomicConjInt (p ^ (k + 1)))).mpr hm
        rw [map_pow] at hm'
        exact hpow_assoc.dvd.trans hm'
    cases h1 : emultiplicity π (cyclotomicConjInt (p ^ (k + 1)) x) with
    | top =>
      cases h2 : emultiplicity π x with
      | top => rfl
      | coe b =>
        exfalso
        have := (hiff (b + 1)).mp (by simp [h1])
        rw [h2] at this
        norm_cast at this
        omega
    | coe a =>
      cases h2 : emultiplicity π x with
      | top =>
        exfalso
        have := (hiff (a + 1)).mpr (by simp [h2])
        rw [h1] at this
        norm_cast at this
        omega
      | coe b =>
        have hab : a ≤ b := by
          have := (hiff a).mp (by rw [h1])
          rw [h2] at this
          exact_mod_cast this
        have hba : b ≤ a := by
          have := (hiff b).mpr (by rw [h2])
          rw [h1] at this
          exact_mod_cast this
        congr 1
        omega
  have hdvd_prod : π ^ (2 * (r * N)) ∣ x * cyclotomicConjInt (p ^ (k + 1)) x := by
    rw [hx, ← mul_assoc 2 r N]
    exact dvd_mul_of_dvd_left (hassoc_pow (2 * r)).symm.dvd M
  have hle_prod :
      ((2 * (r * N) : ℕ) : ℕ∞) ≤ emultiplicity π (x * cyclotomicConjInt (p ^ (k + 1)) x) :=
    le_emultiplicity_of_pow_dvd hdvd_prod
  rw [emultiplicity_mul hπ_prime, heq_mult] at hle_prod
  have hle_x : ((r * N : ℕ) : ℕ∞) ≤ emultiplicity π x := by
    rcases eq_or_ne (emultiplicity π x) ⊤ with htop | hne
    · simp [htop]
    · lift emultiplicity π x to ℕ using hne with a
      have hle_nat : 2 * (r * N) ≤ a + a := by
        exact_mod_cast hle_prod
      have hrN : r * N ≤ a := by omega
      exact_mod_cast hrN
  exact (hassoc_pow r).dvd.trans (pow_dvd_iff_le_emultiplicity.mpr hle_x)

/-- If `(d : 𝓞 K)` divides `∑ r ∈ Finset.range (2 ^ (k + 1)), c r * hζ.toInteger ^ r` in a
`2 ^ (k + 1)`-th cyclotomic extension `K / ℚ`, then `d` divides `c i - c (i + 2 ^ k)` in `ℤ` for
all `i < 2 ^ k`. -/
theorem two_pow_cyclotomic_dvd_coeff_sub (k : ℕ) {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {2 ^ (k + 1)} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 ^ (k + 1)))
    (d : ℤ) (c : ℕ → ℤ)
    (hdvd : (d : 𝓞 K) ∣
      ∑ r ∈ Finset.range (2 ^ (k + 1)), (c r : 𝓞 K) * hζ.toInteger ^ r) :
    ∀ i < 2 ^ k, d ∣ c i - c (i + 2 ^ k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let pB := hζ.integralPowerBasisOfPrimePow
  have hdim : pB.dim = 2 ^ k := by
    dsimp [pB]
    rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim, Nat.totient_prime_pow Nat.prime_two
      (Nat.zero_lt_succ k)]
    simp
  have hhalf : hζ.toInteger ^ (2 ^ k) = -1 := by
    have h2 : IsPrimitiveRoot (hζ.toInteger ^ (2 ^ k)) 2 := by
      have hp := hζ.toInteger_isPrimitiveRoot.pow_of_dvd (pow_ne_zero k two_ne_zero)
        (pow_dvd_pow 2 (Nat.le_succ k))
      have hdiv : 2 ^ (k + 1) / 2 ^ k = 2 := by
        rw [pow_succ, Nat.mul_div_cancel_left _ (pow_pos two_pos k)]
      simpa [hdiv] using hp
    exact h2.eq_neg_one_of_two_right
  have hsplit : (∑ r ∈ Finset.range (2 ^ (k + 1)), (c r : 𝓞 K) * hζ.toInteger ^ r) =
      ∑ i ∈ Finset.range (2 ^ k), (c i - c (i + 2 ^ k) : ℤ) • pB.gen ^ i := by
    have hr : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    have hgen : pB.gen = hζ.toInteger := IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen hζ
    calc
      ∑ r ∈ Finset.range (2 ^ (k + 1)), (c r : 𝓞 K) * hζ.toInteger ^ r
        = ∑ r ∈ Finset.range (2 ^ k + 2 ^ k), (c r : 𝓞 K) * hζ.toInteger ^ r := by
          rw [congrArg Finset.range hr]
      _ = (∑ i ∈ Finset.range (2 ^ k), (c i : 𝓞 K) * hζ.toInteger ^ i) +
            ∑ i ∈ Finset.range (2 ^ k), (c (2 ^ k + i) : 𝓞 K) * hζ.toInteger ^ (2 ^ k + i) :=
          Finset.sum_range_add _ _ _
      _ = ∑ i ∈ Finset.range (2 ^ k), (c i - c (i + 2 ^ k) : ℤ) • pB.gen ^ i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add hζ.toInteger (2 ^ k) i, hhalf, hgen, zsmul_eq_mul, add_comm (2 ^ k) i]
          push_cast
          ring
  obtain ⟨z, hz⟩ := hdvd
  have hz' : (∑ i : Fin pB.dim, (c i - c (i + 2 ^ k) : ℤ) • pB.basis i) = d • z := by
    rw [zsmul_eq_mul, ← hz]
    simp_rw [pB.basis_eq_pow]
    have hsumFin : (∑ i : Fin pB.dim, (c i - c (i + 2 ^ k) : ℤ) • pB.gen ^ (i : ℕ)) =
        ∑ i ∈ Finset.range (2 ^ k), (c i - c (i + 2 ^ k) : ℤ) • pB.gen ^ i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (c i - c (i + 2 ^ k) : ℤ) • pB.gen ^ i)]
      exact Fintype.sum_equiv (finCongr hdim) _ _ fun _ ↦ rfl
    rw [hsumFin, ← hsplit]
  intro i hi
  let idx : Fin pB.dim := ⟨i, hdim ▸ hi⟩
  have hcoord := congrArg (fun y ↦ pB.basis.repr y idx) hz'
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul] at hcoord
  have hsum_apply : (pB.basis.repr (∑ j : Fin pB.dim,
      (c j - c (j + 2 ^ k) : ℤ) • pB.basis j)) idx = c i - c (i + 2 ^ k) := by
    rw [map_sum]
    simp_rw [map_zsmul]
    change (∑ j : Fin pB.dim, (c j - c (j + 2 ^ k) : ℤ) • pB.basis.repr (pB.basis j)) idx = _
    rw [Finset.sum_apply']
    simp_rw [Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply]
    simp [idx]
  rw [hsum_apply] at hcoord
  exact ⟨pB.basis.repr z idx, hcoord⟩

/-- If `3` divides `∑ r ∈ Finset.range 9, c r * hζ.toInteger ^ r` in a `9`-th cyclotomic
extension `K / ℚ`, then for `r < 3`, `3 ∣ c r - c (r + 6)` and `3 ∣ c (r + 3) - c (r + 6)`. -/
theorem nine_cyclotomic_three_dvd_coeff_diff {K : Type*} [Field K] [CharZero K]
    [IsCyclotomicExtension {3 ^ (1 + 1)} ℚ K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (3 ^ (1 + 1))) (c : ℕ → ℤ)
    (hdvd : (3 : 𝓞 K) ∣ ∑ r ∈ Finset.range 9, (c r : 𝓞 K) * hζ.toInteger ^ r) :
    ∀ r < 3, (3 : ℤ) ∣ c r - c (r + 6) ∧ (3 : ℤ) ∣ c (r + 3) - c (r + 6) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let pB := hζ.integralPowerBasisOfPrimePow
  have hdim : pB.dim = 6 := by
    dsimp [pB]
    rw [IsPrimitiveRoot.integralPowerBasisOfPrimePow_dim, Nat.totient_prime_pow (by decide)
      (by decide)]
    decide
  have hcyc9 : hζ.toInteger ^ 6 + hζ.toInteger ^ 3 + 1 = 0 := by
    have hroot : (Polynomial.cyclotomic (3 ^ (1 + 1)) K).IsRoot ζ :=
      hζ.isRoot_cyclotomic (by decide)
    have hpoly : Polynomial.cyclotomic (3 ^ (1 + 1)) K = (X : K[X]) ^ 6 + X ^ 3 + 1 := by
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
      simp [Finset.sum_range_succ]
      ring
    rw [Polynomial.IsRoot.def, hpoly] at hroot
    simp only [eval_add, eval_pow, eval_X, eval_one] at hroot
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    have hcoe : algebraMap (𝓞 K) K hζ.toInteger = ζ := hζ.coe_toInteger
    simpa [hcoe] using hroot
  have hpow6 : hζ.toInteger ^ 6 = -1 - hζ.toInteger ^ 3 := by
    linear_combination hcyc9
  have hgen : pB.gen = hζ.toInteger := IsPrimitiveRoot.integralPowerBasisOfPrimePow_gen hζ
  have hsum : (∑ r ∈ Finset.range 9, (c r : 𝓞 K) * hζ.toInteger ^ r) =
      ∑ j ∈ Finset.range 3,
        ((c j - c (j + 6) : ℤ) • pB.gen ^ j +
          (c (j + 3) - c (j + 6) : ℤ) • pB.gen ^ (j + 3)) := by
    have h9 : 9 = 3 + 3 + 3 := by decide
    calc
      ∑ r ∈ Finset.range 9, (c r : 𝓞 K) * hζ.toInteger ^ r
        = ∑ r ∈ Finset.range (3 + 3 + 3), (c r : 𝓞 K) * hζ.toInteger ^ r := by rw [h9]
      _ = (∑ j ∈ Finset.range 3, (c j : 𝓞 K) * hζ.toInteger ^ j) +
            (∑ j ∈ Finset.range 3, (c (3 + j) : 𝓞 K) * hζ.toInteger ^ (3 + j)) +
            ∑ j ∈ Finset.range 3, (c (3 + 3 + j) : 𝓞 K) * hζ.toInteger ^ (3 + 3 + j) := by
          rw [Finset.sum_range_add, Finset.sum_range_add]
      _ = ∑ j ∈ Finset.range 3, ((c j - c (j + 6) : ℤ) • pB.gen ^ j +
            (c (j + 3) - c (j + 6) : ℤ) • pB.gen ^ (j + 3)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show 3 + 3 + j = j + 6 by omega, show 3 + j = j + 3 by omega,
            pow_add hζ.toInteger j 6, hpow6, pow_add hζ.toInteger j 3, hgen]
          simp only [zsmul_eq_mul, Int.cast_sub]
          ring
  let f : ℕ → ℤ := fun i ↦ if i < 3 then c i - c (i + 6) else c i - c (i + 3)
  have hsum6 : (∑ r ∈ Finset.range 9, (c r : 𝓞 K) * hζ.toInteger ^ r) =
      ∑ i ∈ Finset.range 6, (f i : ℤ) • pB.gen ^ i := by
    have h6 : 6 = 3 + 3 := by decide
    calc
      ∑ r ∈ Finset.range 9, (c r : 𝓞 K) * hζ.toInteger ^ r
        = ∑ j ∈ Finset.range 3, ((c j - c (j + 6) : ℤ) • pB.gen ^ j +
            (c (j + 3) - c (j + 6) : ℤ) • pB.gen ^ (j + 3)) := hsum
      _ = (∑ j ∈ Finset.range 3, (f j : ℤ) • pB.gen ^ j) +
            ∑ j ∈ Finset.range 3, (f (3 + j) : ℤ) • pB.gen ^ (3 + j) := by
          rw [Finset.sum_add_distrib]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
            (Finset.sum_congr rfl fun j _ ↦ ?_)
          · simp [f, Finset.mem_range.mp hj]
          · simp [f, add_comm 3 j, show j + 3 + 3 = j + 6 by omega]
      _ = ∑ i ∈ Finset.range 6, (f i : ℤ) • pB.gen ^ i := by
          rw [← Finset.sum_range_add, h6]
  obtain ⟨z, hz⟩ := hdvd
  have hz' : (∑ i : Fin pB.dim, (f i : ℤ) • pB.basis i) = (3 : ℤ) • z := by
    rw [zsmul_eq_mul, show ((3 : ℤ) : 𝓞 K) = 3 by norm_num, ← hz]
    simp_rw [pB.basis_eq_pow]
    have hsumFin : (∑ i : Fin pB.dim, (f i : ℤ) • pB.gen ^ (i : ℕ)) =
        ∑ i ∈ Finset.range 6, (f i : ℤ) • pB.gen ^ i := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (f i : ℤ) • pB.gen ^ i)]
      exact Fintype.sum_equiv (finCongr hdim) _ _ fun _ ↦ rfl
    rw [hsumFin, ← hsum6]
  have hrepr : ∀ idx : Fin pB.dim,
      (pB.basis.repr (∑ i : Fin pB.dim, (f i : ℤ) • pB.basis i)) idx = f idx := fun idx ↦ by
    rw [map_sum]
    simp_rw [map_zsmul]
    change (∑ i : Fin pB.dim, (f i : ℤ) • pB.basis.repr (pB.basis i)) idx = f idx
    rw [Finset.sum_apply']
    simp_rw [Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply]
    simp
  intro r hr
  let idx1 : Fin pB.dim := ⟨r, hdim ▸ (by omega : r < 6)⟩
  let idx2 : Fin pB.dim := ⟨r + 3, hdim ▸ (by omega : r + 3 < 6)⟩
  have hc1 := congrArg (fun y ↦ pB.basis.repr y idx1) hz'
  have hc2 := congrArg (fun y ↦ pB.basis.repr y idx2) hz'
  rw [hrepr idx1, map_zsmul, Finsupp.smul_apply, smul_eq_mul] at hc1
  rw [hrepr idx2, map_zsmul, Finsupp.smul_apply, smul_eq_mul] at hc2
  have hf1 : f idx1 = c r - c (r + 6) := by simp [f, idx1, hr]
  have hf2 : f idx2 = c (r + 3) - c (r + 6) := by
    have hnot : ¬ (r + 3 < 3) := by omega
    simp [f, idx2, hnot, show r + 3 + 3 = r + 6 by omega]
  exact ⟨⟨pB.basis.repr z idx1, hf1 ▸ hc1⟩, ⟨pB.basis.repr z idx2, hf2 ▸ hc2⟩⟩

end CyclotomicDivisibility

/-! ### 2. Modular Projections and Autocorrelation Identities on `ZMod N` -/

section ZModProjections

private def modProj {N M : ℕ} [NeZero N] (hMN : M ∣ N) (v : ZMod N → ℤ)
    (r : ZMod M) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j : ZMod N ↦ ZMod.castHom hMN (ZMod M) j = r), v j

private lemma val_castHom_eq_mod {N M : ℕ} [NeZero N] (hMN : M ∣ N) (j : ZMod N) :
    (ZMod.castHom hMN (ZMod M) j).val = j.val % M := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

private lemma sum_zmod_eq_range {M : ℕ} [NeZero M] {R : Type*} [AddCommMonoid R]
    (f : ZMod M → R) :
    ∑ k : ZMod M, f k = ∑ r ∈ Finset.range M, f (r : ZMod M) := by
  symm
  refine Finset.sum_bij (fun r _ ↦ (r : ZMod M)) (fun _ _ ↦ Finset.mem_univ _)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] at this)
    (fun k _ ↦ ⟨k.val, Finset.mem_range.mpr (ZMod.val_lt k), by simp⟩)
    (fun _ _ ↦ rfl)

private lemma fiber_equiv_fin {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N) (r : ZMod M) :
    Nonempty (Fin (N / M) ≃ {j : ZMod N // ZMod.castHom hMN (ZMod M) j = r}) := by
  classical
  let q := N / M
  have hNq : N = M * q := (Nat.mul_div_cancel' hMN).symm
  have hMpos : 0 < M := NeZero.pos M
  let f : Fin q → {j : ZMod N // ZMod.castHom hMN (ZMod M) j = r} := fun t ↦
    ⟨((r.val + M * t.val : ℕ) : ZMod N), by
      rw [map_natCast]
      simp⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro t₁ t₂ ht
    have hval := congrArg (fun x ↦ x.1.val) ht
    dsimp [f] at hval
    have hr : r.val < M := ZMod.val_lt r
    have hlt₁ : r.val + M * t₁.val < N := by
      have ht1 : M * t₁.val + M ≤ N := by
        calc M * t₁.val + M = M * (t₁.val + 1) := by ring
        _ ≤ M * q := Nat.mul_le_mul_left M t₁.isLt
        _ = N := hNq.symm
      omega
    have hlt₂ : r.val + M * t₂.val < N := by
      have ht2 : M * t₂.val + M ≤ N := by
        calc M * t₂.val + M = M * (t₂.val + 1) := by ring
        _ ≤ M * q := Nat.mul_le_mul_left M t₂.isLt
        _ = N := hNq.symm
      omega
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
    ext
    nlinarith
  · rintro ⟨j, hj⟩
    have hjN : j.val < N := ZMod.val_lt j
    have hmod : j.val % M = r.val := by
      have := congrArg ZMod.val hj
      rwa [val_castHom_eq_mod] at this
    let tNat := j.val / M
    have htLt : tNat < q := by
      rw [Nat.div_lt_iff_lt_mul hMpos, mul_comm, ← hNq]
      exact hjN
    refine ⟨⟨tNat, htLt⟩, Subtype.ext ?_⟩
    have hdecomp : r.val + M * tNat = j.val := by
      rw [← hmod, add_comm, Nat.div_add_mod]
    simp [f, hdecomp]

private lemma card_fiber_eq_div {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N) (r : ZMod M) :
    (Finset.univ.filter (fun j : ZMod N ↦ ZMod.castHom hMN (ZMod M) j = r)).card = N / M := by
  classical
  obtain ⟨e⟩ := fiber_equiv_fin hMN r
  have hsub : (Finset.univ.filter (fun j : ZMod N ↦ ZMod.castHom hMN (ZMod M) j = r)).card =
      Fintype.card {j : ZMod N // ZMod.castHom hMN (ZMod M) j = r} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hsub, ← Fintype.card_congr e, Fintype.card_fin]

private lemma modProj_odd_of_odd_div {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    {v : ZMod N → ℤ} (hpm : ∀ j, v j = 1 ∨ v j = -1) (hodd : Odd (N / M)) (r : ZMod M) :
    Odd (modProj hMN v r) := by
  classical
  let s := Finset.univ.filter (fun j : ZMod N ↦ ZMod.castHom hMN (ZMod M) j = r)
  have hdvd : (2 : ℤ) ∣ modProj hMN v r - (s.card : ℤ) := by
    have hsub : modProj hMN v r - (s.card : ℤ) = ∑ j ∈ s, (v j - 1) := by
      dsimp [modProj, s]
      rw [Finset.sum_sub_distrib]
      simp
    rw [hsub]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rcases hpm j with h | h <;> simp [h]
  obtain ⟨k, hk⟩ := hdvd
  have hcard : (s.card : ℤ) = ((N / M : ℕ) : ℤ) := by
    exact_mod_cast card_fiber_eq_div hMN r
  obtain ⟨t, ht⟩ := hodd
  have hs_odd : (s.card : ℤ) = 2 * (t : ℤ) + 1 := by
    rw [hcard, ht]
    push_cast
    ring
  refine ⟨t + k, ?_⟩
  linarith

private lemma modProj_two_pow_add {N k : ℕ} [NeZero N]
    (hk1 : 2 ^ (k + 1) ∣ N) (hk : 2 ^ k ∣ N) (v : ZMod N → ℤ) (r : ZMod (2 ^ k)) :
    modProj hk v r =
      modProj hk1 v (r.val : ZMod (2 ^ (k + 1))) +
        modProj hk1 v ((r.val + 2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
  let r₀ : ZMod (2 ^ (k + 1)) := (r.val : ZMod (2 ^ (k + 1)))
  let r₁ : ZMod (2 ^ (k + 1)) := ((r.val + 2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))
  have hr₀_lt : r.val < 2 ^ k := ZMod.val_lt r
  have hr₁_lt : r.val + 2 ^ k < 2 ^ (k + 1) := by
    rw [pow_succ, mul_two]
    omega
  have hne : r₀ ≠ r₁ := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hr₁_lt] at hv
    have : 0 < 2 ^ k := pow_pos two_pos k
    omega
  have hdisj : Disjoint
      (Finset.univ.filter fun j : ZMod N ↦ ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j = r₀)
      (Finset.univ.filter fun j : ZMod N ↦ ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j = r₁) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact hne (h1.symm.trans h2)
  have hunion : Finset.univ.filter (fun j : ZMod N ↦ ZMod.castHom hk (ZMod (2 ^ k)) j = r) =
      Finset.univ.filter (fun j : ZMod N ↦ ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j = r₀) ∪
        Finset.univ.filter (fun j : ZMod N ↦ ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j = r₁) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have hmod_rel : (ZMod.castHom hk (ZMod (2 ^ k)) j).val =
        (ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j).val % 2 ^ k := by
      rw [val_castHom_eq_mod, val_castHom_eq_mod,
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ k))]
    have hj_lt : (ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j).val < 2 ^ (k + 1) := ZMod.val_lt _
    constructor
    · intro hj
      have hval : (ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j).val % 2 ^ k = r.val := by
        rw [← hmod_rel, hj]
      let q := (ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j).val / 2 ^ k
      have hq_lt : q < 2 := by
        dsimp only [q]
        rw [Nat.div_lt_iff_lt_mul (pow_pos two_pos k), mul_comm, ← pow_succ]
        exact hj_lt
      have hq_cases : q = 0 ∨ q = 1 := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq_lt with hq0 | hq1
        · exact Or.inl (Nat.lt_one_iff.mp hq0)
        · exact Or.inr hq1
      rcases hq_cases with hq0 | hq1
      · left
        apply ZMod.val_injective
        have hdecomp := Nat.div_add_mod (ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j).val (2 ^ k)
        change 2 ^ k * q + _ = _ at hdecomp
        rw [hq0, mul_zero, zero_add, hval] at hdecomp
        dsimp only [r₀]
        rw [← hdecomp, ZMod.val_natCast_of_lt (by omega)]
      · right
        apply ZMod.val_injective
        have hdecomp := Nat.div_add_mod (ZMod.castHom hk1 (ZMod (2 ^ (k + 1))) j).val (2 ^ k)
        change 2 ^ k * q + _ = _ at hdecomp
        rw [hq1, mul_one, hval] at hdecomp
        dsimp only [r₁]
        rw [← hdecomp, add_comm, ZMod.val_natCast_of_lt hr₁_lt]
    · rintro (hj | hj) <;> apply ZMod.val_injective <;> rw [hmod_rel, hj]
      · dsimp only [r₀]
        rw [ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt hr₀_lt]
      · dsimp only [r₁]
        rw [ZMod.val_natCast_of_lt hr₁_lt, Nat.add_mod_right, Nat.mod_eq_of_lt hr₀_lt]
  dsimp only [modProj]
  rw [hunion, Finset.sum_union hdisj]

private lemma sum_modProj_sq_eq {N M : ℕ} [NeZero N] [NeZero M] (hMN : M ∣ N)
    {v : ZMod N → ℤ} (hv : (circulant v).IsHadamard) :
    ∑ r : ZMod M, (modProj hMN v r) ^ 2 = (N : ℤ) := by
  classical
  let π := ZMod.castHom hMN (ZMod M)
  have hauto := (isHadamard_circulant_int_iff v).mp hv
  calc
    ∑ r : ZMod M, (modProj hMN v r) ^ 2
      = ∑ r : ZMod M, (∑ j₁ ∈ Finset.univ.filter (fun j ↦ π j = r), v j₁) *
          (∑ j₂ ∈ Finset.univ.filter (fun j ↦ π j = r), v j₂) := by
        refine Finset.sum_congr rfl fun r _ ↦ by rw [sq]; rfl
    _ = ∑ r : ZMod M, ∑ j₁ ∈ Finset.univ.filter (fun j ↦ π j = r),
          ∑ j₂ ∈ Finset.univ.filter (fun j ↦ π j = r), v j₁ * v j₂ := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_mul_sum _ _ _ _
    _ = ∑ r : ZMod M, ∑ j₁ ∈ Finset.univ.filter (fun j ↦ π j = r),
          ∑ j₂ : ZMod N, (if π j₁ = π j₂ then v j₁ * v j₂ else 0) := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
        have hj₁' : π j₁ = r := (Finset.mem_filter.mp hj₁).2
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j₂ _ ↦ by simp [hj₁', eq_comm]
    _ = ∑ j₁ : ZMod N, ∑ j₂ : ZMod N, (if π j₁ = π j₂ then v j₁ * v j₂ else 0) := by
        exact Finset.sum_fiberwise Finset.univ π
          (fun j₁ ↦ ∑ j₂ : ZMod N, (if π j₁ = π j₂ then v j₁ * v j₂ else 0))
    _ = ∑ j₂ : ZMod N, ∑ j₁ : ZMod N, (if π (j₁ - j₂) = 0 then v j₁ * v j₂ else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
        simp [map_sub, sub_eq_zero]
    _ = ∑ j₂ : ZMod N, ∑ d : ZMod N, (if π d = 0 then v (j₂ + d) * v j₂ else 0) := by
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.subRight j₂) _ _ fun j₁ ↦ ?_
        simp
    _ = ∑ d : ZMod N, (if π d = 0 then ∑ j₂ : ZMod N, v j₂ * v (j₂ + d) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        split_ifs
        · refine Finset.sum_congr rfl fun j₂ _ ↦ mul_comm _ _
        · simp
    _ = ∑ j₂ : ZMod N, v j₂ * v (j₂ + 0) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro d _ hd0
          split_ifs
          · exact hauto.2 d hd0
          · rfl
        · intro h0; exact absurd (Finset.mem_univ 0) h0
    _ = (N : ℤ) := by
        have h1 : ∀ j₂ : ZMod N, v j₂ * v (j₂ + 0) = 1 := fun j₂ ↦ by
          rw [add_zero]
          rcases hauto.1 j₂ with h | h <;> simp [h]
        rw [Finset.sum_congr rfl fun j₂ _ ↦ h1 j₂]
        simp [ZMod.card]

private lemma modProj_character_prod_eq {N M n : ℕ} [NeZero N] [NeZero M] [NeZero n]
    (hMN : M ∣ N) {v : ZMod N → ℤ} (hv : (circulant v).IsHadamard)
    {u : 𝓞 (CyclotomicField n ℚ)} (huM : u ^ M = 1)
    (huConj : cyclotomicConjInt n u * u = 1) :
    (∑ r : ZMod M, (modProj hMN v r : 𝓞 (CyclotomicField n ℚ)) * u ^ r.val) *
      cyclotomicConjInt n
        (∑ r : ZMod M, (modProj hMN v r : 𝓞 (CyclotomicField n ℚ)) * u ^ r.val) =
      (N : 𝓞 (CyclotomicField n ℚ)) := by
  classical
  let K := CyclotomicField n ℚ
  let π := ZMod.castHom hMN (ZMod M)
  have hauto := (isHadamard_circulant_int_iff v).mp hv
  let χ : ZMod M → 𝓞 K := fun r ↦ u ^ r.val
  have hχ_add : ∀ a b : ZMod M, χ (a + b) = χ a * χ b := fun a b ↦ by
    dsimp [χ]
    rw [ZMod.val_add, ← pow_add]
    have hdiv := Nat.div_add_mod (a.val + b.val) M
    nth_rw 2 [← hdiv]
    rw [pow_add, pow_mul, huM, one_pow, one_mul]
  have hχ_conj : ∀ a b : ZMod M, χ a * cyclotomicConjInt n (χ b) = χ (a - b) := fun a b ↦ by
    have hmul : cyclotomicConjInt n (χ b) * χ b = 1 := cyclotomicConjInt_pow_mul huConj b.val
    calc
      χ a * cyclotomicConjInt n (χ b)
        = χ ((a - b) + b) * cyclotomicConjInt n (χ b) := by rw [sub_add_cancel]
      _ = χ (a - b) * (χ b * cyclotomicConjInt n (χ b)) := by rw [hχ_add, mul_assoc]
      _ = χ (a - b) := by rw [mul_comm (χ b), hmul, mul_one]
  have hS : (∑ r : ZMod M, (modProj hMN v r : 𝓞 K) * χ r) =
      ∑ j : ZMod N, (v j : 𝓞 K) * χ (π j) := by
    have hfib := Finset.sum_fiberwise (Finset.univ : Finset (ZMod N)) π
      (fun j ↦ (v j : 𝓞 K) * χ (π j))
    rw [← hfib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp [modProj]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Finset.mem_filter.mp hj).2]
  rw [hS, map_sum]
  simp_rw [map_mul, map_intCast]
  calc
    (∑ j₁ : ZMod N, (v j₁ : 𝓞 K) * χ (π j₁)) *
        ∑ j₂ : ZMod N, (v j₂ : 𝓞 K) * cyclotomicConjInt n (χ (π j₂))
      = ∑ j₁ : ZMod N, ∑ j₂ : ZMod N,
          ((v j₁ * v j₂ : ℤ) : 𝓞 K) * (χ (π j₁) * cyclotomicConjInt n (χ (π j₂))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        push_cast
        ring
    _ = ∑ j₂ : ZMod N, ∑ j₁ : ZMod N,
          ((v j₁ * v j₂ : ℤ) : 𝓞 K) * χ (π (j₁ - j₂)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [hχ_conj, map_sub]
    _ = ∑ j₂ : ZMod N, ∑ d : ZMod N,
          ((v (j₂ + d) * v j₂ : ℤ) : 𝓞 K) * χ (π d) := by
        refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.subRight j₂) _ _ fun j₁ ↦ ?_
        simp
    _ = ∑ d : ZMod N, ((∑ j₂ : ZMod N, v j₂ * v (j₂ + d) : ℤ) : 𝓞 K) * χ (π d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
    _ = ((∑ j₂ : ZMod N, v j₂ * v (j₂ + 0) : ℤ) : 𝓞 K) * χ (π 0) := by
        rw [Finset.sum_eq_single 0]
        · intro d _ hd0
          rw [hauto.2 d hd0]
          simp
        · intro h0; exact absurd (Finset.mem_univ 0) h0
    _ = (N : 𝓞 K) := by
        have h1 : ∀ j₂ : ZMod N, v j₂ * v (j₂ + 0) = 1 := fun j₂ ↦ by
          rw [add_zero]
          rcases hauto.1 j₂ with h | h <;> simp [h]
        have hzero : χ (π 0) = 1 := by
          simp [χ, map_zero]
        rw [Finset.sum_congr rfl fun j₂ _ ↦ h1 j₂, hzero, mul_one]
        simp [ZMod.card]

end ZModProjections

/-! ### 3. Storer–Turyn Parity Theorem (`Odd h` for `N = 4 * h ^ 2 > 1`) -/

section StorerTuryn

private lemma sq_emod_eight_of_odd {x : ℤ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hx
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  have heven : 2 ∣ k * (k + 1) := (Int.even_mul_succ_self k).two_dvd
  obtain ⟨m, hm⟩ := heven
  rw [h1, hm]
  omega

private lemma two_pow_cyclotomic_modProj_dvd {N k a : ℕ} [NeZero N]
    (hk1 : 2 ^ (k + 1) ∣ N) (hNa : 2 ^ (2 * a + 2) ∣ N)
    {v : ZMod N → ℤ} (hv : (circulant v).IsHadamard) (r : ZMod (2 ^ (k + 1))) :
    (2 : ℤ) ^ (a + 1) ∣
      modProj hk1 v r - modProj hk1 v (r + ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnz_rat : NeZero ((2 ^ (k + 1) : ℕ) : ℚ) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero (k + 1) two_ne_zero)⟩
  have hcyc : IsCyclotomicExtension {2 ^ (k + 1)} ℚ (CyclotomicField (2 ^ (k + 1)) ℚ) :=
    CyclotomicField.isCyclotomicExtension (2 ^ (k + 1)) ℚ
  let hζ : IsPrimitiveRoot
      (IsCyclotomicExtension.zeta (2 ^ (k + 1)) ℚ (CyclotomicField (2 ^ (k + 1)) ℚ))
      (2 ^ (k + 1)) :=
    IsCyclotomicExtension.zeta_spec (2 ^ (k + 1)) ℚ (CyclotomicField (2 ^ (k + 1)) ℚ)
  let u := hζ.toInteger
  have huM : u ^ (2 ^ (k + 1)) = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have huConj : cyclotomicConjInt (2 ^ (k + 1)) u * u = 1 := cyclotomicConjInt_mul_self_eq_one huM
  let S := ∑ s : ZMod (2 ^ (k + 1)),
    (modProj hk1 v s : 𝓞 (CyclotomicField (2 ^ (k + 1)) ℚ)) * u ^ s.val
  have hprod : S * cyclotomicConjInt (2 ^ (k + 1)) S =
      (N : 𝓞 (CyclotomicField (2 ^ (k + 1)) ℚ)) :=
    modProj_character_prod_eq hk1 hv huM huConj
  obtain ⟨Q, hQ⟩ := hNa
  have hprod' : S * cyclotomicConjInt (2 ^ (k + 1)) S =
      (2 : 𝓞 (CyclotomicField (2 ^ (k + 1)) ℚ)) ^ (2 * (a + 1)) *
        (Q : 𝓞 (CyclotomicField (2 ^ (k + 1)) ℚ)) := by
    rw [hprod, hQ]
    push_cast
    rw [show 2 * (a + 1) = 2 * a + 2 by omega]
  have hdvd : (2 : 𝓞 (CyclotomicField (2 ^ (k + 1)) ℚ)) ^ (a + 1) ∣ S :=
    cyclotomic_prime_pow_dvd_of_mul_conj_eq 2 k (a + 1) hprod'
  let c : ℕ → ℤ := fun s ↦ modProj hk1 v (s : ZMod (2 ^ (k + 1)))
  have hS_range : S = ∑ s ∈ Finset.range (2 ^ (k + 1)),
      (c s : 𝓞 (CyclotomicField (2 ^ (k + 1)) ℚ)) * u ^ s := by
    have hbij := sum_zmod_eq_range (fun s : ZMod (2 ^ (k + 1)) ↦
      (modProj hk1 v s : 𝓞 (CyclotomicField (2 ^ (k + 1)) ℚ)) * u ^ s.val)
    refine hbij.trans (Finset.sum_congr rfl fun s hs ↦ ?_)
    simp [c, ZMod.val_natCast_of_lt (Finset.mem_range.mp hs)]
  rw [hS_range] at hdvd
  have hc_dvd := two_pow_cyclotomic_dvd_coeff_sub k hζ ((2 : ℤ) ^ (a + 1)) c
    (by simpa using hdvd)
  rcases lt_or_ge r.val (2 ^ k) with hrlt | hrge
  · have hstep := hc_dvd r.val hrlt
    dsimp only [c] at hstep
    simpa [ZMod.natCast_zmod_val, Nat.cast_add] using hstep
  · have hrv : r.val < 2 ^ (k + 1) := ZMod.val_lt r
    have hlt2 : r.val - 2 ^ k < 2 ^ k := by omega
    have hstep := hc_dvd (r.val - 2 ^ k) hlt2
    have hr1 : ((r.val - 2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) =
        r + ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) := by
      apply ZMod.val_injective
      have hsub : r.val - 2 ^ k < 2 ^ (k + 1) := by omega
      have hadd : (r + ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1)))).val = r.val - 2 ^ k := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : 2 ^ k < 2 ^ (k + 1))]
        have hle : 2 ^ (k + 1) ≤ r.val + 2 ^ k := by omega
        have hlt3 : r.val + 2 ^ k - 2 ^ (k + 1) < 2 ^ (k + 1) := by omega
        rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt3]
        omega
      rw [hadd, ZMod.val_natCast_of_lt hsub]
    have hr2 : ((r.val - 2 ^ k + 2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = r := by
      rw [Nat.sub_add_cancel hrge, ZMod.natCast_zmod_val]
    dsimp only [c] at hstep
    rw [hr1, hr2] at hstep
    exact dvd_neg.mp (by simpa [neg_sub] using hstep)

/-- **Storer–Turyn Parity Theorem** (1961 / Turyn 1965): if `v : ZMod N → ℝ` defines a circulant
Hadamard matrix of order `N = 4 * h ^ 2 > 1`, then `h` is odd. -/
theorem IsHadamard.circulant_zmod_odd_of_card_eq_four_mul_sq {N : ℕ} [NeZero N]
    {v : ZMod N → ℝ} (hv : (circulant v).IsHadamard) (hN : 1 < N) {h : ℕ}
    (hh : N = 4 * h ^ 2) : Odd h := by
  obtain ⟨b, hb, _⟩ := IsHadamard.circulant_exists_int hv
  have hauto := (isHadamard_circulant_int_iff b).mp hb
  by_contra hnotodd
  have heven : Even h := Nat.not_odd_iff_even.mp hnotodd
  have hhpos : 0 < h := by
    by_contra h0
    have : h = 0 := by omega
    subst this
    omega
  let a := multiplicity 2 h
  have ha_pos : 1 ≤ a := one_le_multiplicity_of_dvd hhpos.ne' heven.two_dvd
  have h2a_dvd : 2 ^ a ∣ h := pow_multiplicity_dvd 2 h
  obtain ⟨u, hu⟩ := h2a_dvd
  have hu_odd : Odd u := by
    by_contra hu_even
    have hu2 : 2 ∣ u := (Nat.not_odd_iff_even.mp hu_even).two_dvd
    have hdvd_succ : 2 ^ (a + 1) ∣ h := by
      rw [hu, pow_succ]
      exact mul_dvd_mul_left (2 ^ a) hu2
    have hnot : ¬ 2 ^ (a + 1) ∣ h := pow_succ_multiplicity_not_dvd hhpos.ne'
    exact hnot hdvd_succ
  have hN_eq : N = 2 ^ (2 * a + 2) * u ^ 2 := by
    rw [hh, hu, mul_pow, ← pow_mul, mul_comm a 2, show 4 = 2 ^ 2 by decide]
    rw [← mul_assoc, ← pow_add]
    ring
  have hN_pow_dvd : ∀ m : ℕ, m ≤ 2 * a + 2 → 2 ^ m ∣ N := fun m hm ↦ by
    rw [hN_eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hm) _
  have hstep : ∀ t : ℕ, t ≤ a → ∀ m : ℕ, (hm : m + t = 2 * a + 2) →
      ∀ r : ZMod (2 ^ m), ∃ s : ℤ, Odd s ∧
        modProj (hN_pow_dvd m (by omega)) b r = (2 : ℤ) ^ t * s := by
    intro t
    induction t with
    | zero =>
      intro _ m hm r
      have hm_eq : m = 2 * a + 2 := by omega
      subst hm_eq
      have hdiv : N / 2 ^ (2 * a + 2) = u ^ 2 := by
        rw [hN_eq, Nat.mul_div_cancel_left _ (pow_pos two_pos _)]
      have hodd_proj := modProj_odd_of_odd_div (hN_pow_dvd (2 * a + 2) le_rfl)
        hauto.1 (hdiv ▸ hu_odd.pow) r
      exact ⟨_, hodd_proj, by simp⟩
    | succ t ih =>
      intro hta m hm r
      have ht_le : t ≤ a := by omega
      let r₀ : ZMod (2 ^ (m + 1)) := (r.val : ZMod (2 ^ (m + 1)))
      let r₁ : ZMod (2 ^ (m + 1)) := ((r.val + 2 ^ m : ℕ) : ZMod (2 ^ (m + 1)))
      obtain ⟨s₀, hs₀_odd, hs₀_eq⟩ := ih ht_le (m + 1) (by omega) r₀
      have hdiff_dvd := two_pow_cyclotomic_modProj_dvd (hN_pow_dvd (m + 1) (by omega))
        (hN_pow_dvd (2 * a + 2) le_rfl) hb r₀
      have hr₁_eq : r₁ = r₀ + ((2 ^ m : ℕ) : ZMod (2 ^ (m + 1))) := by
        dsimp [r₀, r₁]; push_cast; rfl
      rw [← hr₁_eq] at hdiff_dvd
      obtain ⟨q, hq⟩ := hdiff_dvd
      have hsum_eq := modProj_two_pow_add (hN_pow_dvd (m + 1) (by omega))
        (hN_pow_dvd m (by omega)) b r
      have hval_eq : modProj (hN_pow_dvd m (by omega)) b r =
          2 * modProj (hN_pow_dvd (m + 1) (by omega)) b r₀ - (2 : ℤ) ^ (a + 1) * q := by
        linarith [hsum_eq, hq]
      rw [hval_eq, hs₀_eq]
      have ha_split : a + 1 = (t + 1) + (a - t) := by omega
      rw [ha_split, pow_add]
      have hpow_even : Even ((2 : ℤ) ^ (a - t) * q) := by
        have hpos : 0 < a - t := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hd, pow_succ']
        exact (even_two.mul_right _).mul_right q
      refine ⟨s₀ - (2 : ℤ) ^ (a - t) * q, hs₀_odd.sub_even hpow_even, ?_⟩
      rw [pow_succ']
      ring
  let M := 2 ^ (a + 2)
  have hM_dvd : M ∣ N := hN_pow_dvd (a + 2) (by omega)
  have hs_all : ∀ r : ZMod M, ∃ s : ℤ, Odd s ∧ modProj hM_dvd b r = (2 : ℤ) ^ a * s :=
    hstep a le_rfl (a + 2) (by omega)
  choose s hs_odd hs_eq using hs_all
  have hsq_sum := sum_modProj_sq_eq hM_dvd hb
  have hsum_s : (N : ℤ) = (2 : ℤ) ^ (2 * a) * ∑ r : ZMod M, (s r) ^ 2 := by
    rw [← hsq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hs_eq r, mul_pow, ← pow_mul, mul_comm a 2]
  have h4u : (4 * u ^ 2 : ℤ) = ∑ r : ZMod M, (s r) ^ 2 := by
    have hN_cast : (N : ℤ) = (2 : ℤ) ^ (2 * a) * (4 * u ^ 2) := by
      rw [hN_eq]
      push_cast
      rw [pow_add, show (2 : ℤ) ^ 2 = 4 by norm_num]
      ring
    rw [hN_cast] at hsum_s
    exact mul_left_cancel₀ (pow_ne_zero (2 * a) two_ne_zero) hsum_s
  have hmod_rhs : (∑ r : ZMod M, (s r) ^ 2) % 8 = 0 := by
    have hcongr : (∑ r : ZMod M, (s r) ^ 2) ≡ ∑ _ : ZMod M, (1 : ℤ) [ZMOD 8] := by
      refine Int.modEq_iff_dvd.mpr ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun r _ ↦ ?_
      exact Int.modEq_iff_dvd.mp (sq_emod_eight_of_odd (hs_odd r))
    have hcard_dvd : (8 : ℤ) ∣ (∑ _ : ZMod M, (1 : ℤ)) := by
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      have h8M : 8 ∣ M := by
        have h3 : 3 ≤ a + 2 := by omega
        exact (show 8 = 2 ^ 3 by decide) ▸ pow_dvd_pow 2 h3
      exact_mod_cast h8M
    exact Int.ModEq.eq (hcongr.trans (Int.modEq_zero_iff_dvd.mpr hcard_dvd))
  have hmod_lhs : (4 * (u : ℤ) ^ 2) % 8 = 4 := by
    obtain ⟨m, hm⟩ := hu_odd
    have huZ : Odd (u : ℤ) := ⟨(m : ℤ), by exact_mod_cast hm⟩
    have husq : (u : ℤ) ^ 2 % 8 = 1 := sq_emod_eight_of_odd huZ
    omega
  rw [← h4u] at hmod_rhs
  omega

/-- Every cyclic circulant Hadamard matrix of order `N > 1` satisfies `N = 4 * h ^ 2` for some
positive odd natural number `h`. -/
theorem IsHadamard.circulant_zmod_exists_odd_sq_four_mul {N : ℕ} [NeZero N]
    {v : ZMod N → ℝ} (hv : (circulant v).IsHadamard) (hN : 1 < N) :
    ∃ h : ℕ, 0 < h ∧ Odd h ∧ N = 4 * h ^ 2 := by
  obtain ⟨h, hh0, hh⟩ := IsHadamard.circulant_exists_sq_four_mul hv (by simpa [ZMod.card] using hN)
  rw [ZMod.card] at hh
  exact ⟨h, hh0, IsHadamard.circulant_zmod_odd_of_card_eq_four_mul_sq hv hN hh, hh⟩

/-- Every order `N > 1` admitting a real circulant Hadamard matrix has the form `4 * h ^ 2` with
`h` positive and odd. -/
theorem ExistsCirculantHadamard.exists_odd_sq_four_mul {N : ℕ}
    (hN : 1 < N) (hex : ExistsCirculantHadamard N) :
    ∃ h : ℕ, 0 < h ∧ Odd h ∧ N = 4 * h ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨v, hv⟩ := (existsCirculantHadamard_iff_zmod N).mp hex
  exact IsHadamard.circulant_zmod_exists_odd_sq_four_mul hv hN

/-- No real circulant Hadamard matrix exists of order `N = 4 * h ^ 2 > 1` when `h` is even. -/
theorem not_existsCirculantHadamard_of_gt_one_of_even_sqrt {N h : ℕ}
    (hN : 1 < N) (hh : N = 4 * h ^ 2) (heven : Even h) :
    ¬ ExistsCirculantHadamard N := by
  intro hex
  obtain ⟨h', _, hh'_odd, hh'⟩ := hex.exists_odd_sq_four_mul hN
  have hsq : h ^ 2 = h' ^ 2 := by omega
  have heq : h = h' := Nat.pow_left_injective (by decide : 2 ≠ 0) hsq
  subst heq
  exact (Nat.not_odd_iff_even.mpr heven) hh'_odd

/-- Unconditional negative witness: no real circulant Hadamard matrix of order `16` exists. -/
theorem not_existsCirculantHadamard_sixteen : ¬ ExistsCirculantHadamard 16 :=
  not_existsCirculantHadamard_of_gt_one_of_even_sqrt (h := 2) (by decide) rfl (by decide)

end StorerTuryn

/-! ### 4. Order `36` Nonexistence and Small-Order Exhaustion (`4 < 4 * m < 100`) -/

section OrderThirtySix

private lemma mod_three_eq_of_mem_negOne_zero_one {x y : ℤ}
    (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1) (hdvd : (3 : ℤ) ∣ x - y) :
    x = y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> omega

private lemma avg18_auto {b : ZMod 36 → ℤ}
    (hauto : (∀ i : ZMod 36, b i = 1 ∨ b i = -1) ∧ ∀ d : ZMod 36, d ≠ 0 →
      ∑ i : ZMod 36, b i * b (i + d) = 0)
    (w : ZMod 18 → ℤ)
    (hw_twice : ∀ k : ZMod 18, 2 * w k = b (k.val : ZMod 36) + b ((k.val + 18 : ℕ) : ZMod 36))
    (d : ZMod 18) :
    ∑ k : ZMod 18, w k * w (k + d) = if d = 0 then 9 else 0 := by
  have hw_shift : ∀ k : ZMod 18,
      b (((k + d).val : ℕ) : ZMod 36) + b ((((k + d).val + 18 : ℕ)) : ZMod 36) =
        b (((k.val + d.val : ℕ)) : ZMod 36) + b (((k.val + d.val + 18 : ℕ)) : ZMod 36) := by
    intro k
    have hkd : (k + d).val = (k.val + d.val) % 18 := ZMod.val_add k d
    rcases lt_or_ge (k.val + d.val) 18 with hlt | hge
    · rw [hkd, Nat.mod_eq_of_lt hlt]
    · have hlt36 : k.val + d.val < 36 := by
        have hk : k.val < 18 := ZMod.val_lt k
        have hd : d.val < 18 := ZMod.val_lt d
        omega
      have hmod : (k.val + d.val) % 18 = k.val + d.val - 18 := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hkd, hmod]
      have heq1 : ((k.val + d.val - 18 : ℕ) : ZMod 36) =
          ((k.val + d.val + 18 : ℕ) : ZMod 36) := by
        apply ZMod.val_injective
        have hlt1 : k.val + d.val - 18 < 36 := by omega
        rw [ZMod.val_natCast_of_lt hlt1]
        have hadd : ((k.val + d.val + 18 : ℕ) : ZMod 36) =
            ((k.val + d.val - 18 + 36 : ℕ) : ZMod 36) := by
          congr 1; omega
        rw [hadd, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.val_natCast_of_lt hlt1]
      have heq2 : ((k.val + d.val - 18 + 18 : ℕ) : ZMod 36) =
          ((k.val + d.val : ℕ) : ZMod 36) := by
        rw [Nat.sub_add_cancel hge]
      rw [heq1, heq2, add_comm]
  have hsum_b : ∀ s : ZMod 36,
      (∑ k : ZMod 18, (b (k.val : ZMod 36) * b ((k.val : ZMod 36) + s) +
        b ((k.val + 18 : ℕ) : ZMod 36) * b (((k.val + 18 : ℕ) : ZMod 36) + s))) =
      ∑ i : ZMod 36, b i * b (i + s) := by
    intro s
    have hdisj : Disjoint
        (Finset.image (fun k : ZMod 18 ↦ (k.val : ZMod 36)) Finset.univ)
        (Finset.image (fun k : ZMod 18 ↦ ((k.val + 18 : ℕ) : ZMod 36)) Finset.univ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx1 hx2
      obtain ⟨k₁, hk₁⟩ := hx1
      obtain ⟨k₂, hk₂⟩ := hx2
      have hv1 := congrArg ZMod.val (hk₁.trans hk₂.symm)
      have h1lt : k₁.val < 36 := lt_trans (ZMod.val_lt k₁) (by decide)
      have h2lt : k₂.val + 18 < 36 := by have := ZMod.val_lt k₂; omega
      rw [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at hv1
      have := ZMod.val_lt k₁
      omega
    have huniv : Finset.univ =
        Finset.image (fun k : ZMod 18 ↦ (k.val : ZMod 36)) Finset.univ ∪
          Finset.image (fun k : ZMod 18 ↦ ((k.val + 18 : ℕ) : ZMod 36)) Finset.univ := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      rcases lt_or_ge i.val 18 with hlt | hge
      · left
        refine ⟨(i.val : ZMod 18), ?_⟩
        rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]
      · right
        refine ⟨((i.val - 18 : ℕ) : ZMod 18), ?_⟩
        have hlt2 : i.val - 18 < 18 := by have := ZMod.val_lt i; omega
        rw [ZMod.val_natCast_of_lt hlt2, Nat.sub_add_cancel hge, ZMod.natCast_zmod_val]
    have hinj1 : Function.Injective (fun k : ZMod 18 ↦ (k.val : ZMod 36)) := fun k₁ k₂ hk ↦ by
      have hv := congrArg ZMod.val hk
      rw [ZMod.val_natCast_of_lt (lt_trans (ZMod.val_lt k₁) (by decide)),
        ZMod.val_natCast_of_lt (lt_trans (ZMod.val_lt k₂) (by decide))] at hv
      exact ZMod.val_injective 18 hv
    have hinj2 : Function.Injective (fun k : ZMod 18 ↦ ((k.val + 18 : ℕ) : ZMod 36)) :=
      fun k₁ k₂ hk ↦ by
        have hv := congrArg ZMod.val hk
        have h1 : k₁.val + 18 < 36 := by have := ZMod.val_lt k₁; omega
        have h2 : k₂.val + 18 < 36 := by have := ZMod.val_lt k₂; omega
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        exact ZMod.val_injective 18 (by omega)
    rw [Finset.sum_add_distrib, ← Finset.sum_image (f := fun i ↦ b i * b (i + s))
      (fun k₁ _ k₂ _ h ↦ hinj1 h), ← Finset.sum_image (f := fun i ↦ b i * b (i + s))
      (fun k₁ _ k₂ _ h ↦ hinj2 h), ← Finset.sum_union hdisj, ← huniv]
  have h4 : 4 * ∑ k : ZMod 18, w k * w (k + d) =
      (∑ i : ZMod 36, b i * b (i + (d.val : ZMod 36))) +
        (∑ i : ZMod 36, b i * b (i + ((d.val + 18 : ℕ) : ZMod 36))) := by
    calc
      4 * ∑ k : ZMod 18, w k * w (k + d)
        = ∑ k : ZMod 18, (2 * w k) * (2 * w (k + d)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : ZMod 18,
            (b (k.val : ZMod 36) + b ((k.val + 18 : ℕ) : ZMod 36)) *
            (b ((k.val + d.val : ℕ) : ZMod 36) + b ((k.val + d.val + 18 : ℕ) : ZMod 36)) := by
          refine Finset.sum_congr rfl fun k _ ↦ by
            rw [hw_twice k, hw_twice (k + d), hw_shift k]
      _ = (∑ k : ZMod 18, (b (k.val : ZMod 36) * b ((k.val : ZMod 36) + (d.val : ZMod 36)) +
            b ((k.val + 18 : ℕ) : ZMod 36) *
              b (((k.val + 18 : ℕ) : ZMod 36) + (d.val : ZMod 36)))) +
          (∑ k : ZMod 18, (b (k.val : ZMod 36) *
              b ((k.val : ZMod 36) + ((d.val + 18 : ℕ) : ZMod 36)) +
            b ((k.val + 18 : ℕ) : ZMod 36) *
              b (((k.val + 18 : ℕ) : ZMod 36) + ((d.val + 18 : ℕ) : ZMod 36)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have h36 : (((k.val + 18 : ℕ) : ZMod 36) + ((d.val + 18 : ℕ) : ZMod 36)) =
              ((k.val + d.val : ℕ) : ZMod 36) := by
            have : (k.val + 18 + (d.val + 18) : ℕ) = k.val + d.val + 36 := by omega
            calc
              (((k.val + 18 : ℕ) : ZMod 36) + ((d.val + 18 : ℕ) : ZMod 36))
                = ((k.val + 18 + (d.val + 18) : ℕ) : ZMod 36) := by push_cast; rfl
              _ = ((k.val + d.val + 36 : ℕ) : ZMod 36) := by rw [this]
              _ = ((k.val + d.val : ℕ) : ZMod 36) := by
                  rw [Nat.cast_add, ZMod.natCast_self, add_zero]
          have h18a : ((k.val : ZMod 36) + (d.val : ZMod 36)) =
              ((k.val + d.val : ℕ) : ZMod 36) := by push_cast; rfl
          have h18b : (((k.val + 18 : ℕ) : ZMod 36) + (d.val : ZMod 36)) =
              ((k.val + d.val + 18 : ℕ) : ZMod 36) := by push_cast; ring
          have h18c : ((k.val : ZMod 36) + ((d.val + 18 : ℕ) : ZMod 36)) =
              ((k.val + d.val + 18 : ℕ) : ZMod 36) := by push_cast; ring
          rw [h18a, h18b, h18c, h36]
          ring
      _ = (∑ i : ZMod 36, b i * b (i + (d.val : ZMod 36))) +
            (∑ i : ZMod 36, b i * b (i + ((d.val + 18 : ℕ) : ZMod 36))) := by
          rw [hsum_b, hsum_b]
  by_cases hd0 : d = 0
  · subst hd0
    have h0sum : ∑ i : ZMod 36, b i * b (i + 0) = 36 := by
      have h1 : ∀ i : ZMod 36, b i * b (i + 0) = 1 := fun i ↦ by
        rw [add_zero]
        rcases hauto.1 i with h | h <;> simp [h]
      rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
      simp [ZMod.card]
    have h18ne : ((18 : ℕ) : ZMod 36) ≠ 0 := by decide
    have h18sum : ∑ i : ZMod 36, b i * b (i + ((18 : ℕ) : ZMod 36)) = 0 :=
      hauto.2 _ h18ne
    rw [ZMod.val_zero, Nat.cast_zero, zero_add, h0sum, h18sum, add_zero] at h4
    simp only [↓reduceIte]
    omega
  · have hd1_ne : (d.val : ZMod 36) ≠ 0 := by
      intro heq
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (lt_trans (ZMod.val_lt d) (by decide)), ZMod.val_zero] at hv
      exact hd0 (ZMod.val_injective 18 (by simpa using hv))
    have hd2_ne : ((d.val + 18 : ℕ) : ZMod 36) ≠ 0 := by
      intro heq
      have hv := congrArg ZMod.val heq
      have hlt : d.val + 18 < 36 := by have := ZMod.val_lt d; omega
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      omega
    rw [hauto.2 _ hd1_ne, hauto.2 _ hd2_ne, add_zero] at h4
    simp only [hd0, ↓reduceIte]
    omega

/-- No real circulant Hadamard matrix exists over `ZMod 36`. -/
theorem not_isHadamard_circulant_zmod_36 (v : ZMod 36 → ℝ) :
    ¬ (circulant v).IsHadamard := by
  intro hv
  obtain ⟨b, hb, _⟩ := IsHadamard.circulant_exists_int hv
  have hauto := (isHadamard_circulant_int_iff b).mp hb
  let w : ZMod 18 → ℤ := fun k ↦
    if b (k.val : ZMod 36) = b ((k.val + 18 : ℕ) : ZMod 36) then b (k.val : ZMod 36) else 0
  have hw_range : ∀ k : ZMod 18, w k = -1 ∨ w k = 0 ∨ w k = 1 := fun k ↦ by
    dsimp [w]
    split_ifs
    · rcases hauto.1 (k.val : ZMod 36) with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · exact Or.inr (Or.inl rfl)
  have hw_twice : ∀ k : ZMod 18,
      2 * w k = b (k.val : ZMod 36) + b ((k.val + 18 : ℕ) : ZMod 36) := fun k ↦ by
    dsimp [w]
    split_ifs with heq
    · rw [heq]; ring
    · rcases hauto.1 (k.val : ZMod 36) with h1 | h1 <;>
        rcases hauto.1 ((k.val + 18 : ℕ) : ZMod 36) with h2 | h2
      · exact absurd (h1.trans h2.symm) heq
      · rw [h1, h2]; ring
      · rw [h1, h2]; ring
      · exact absurd (h1.trans h2.symm) heq
  have hw_auto : ∀ d : ZMod 18,
      ∑ k : ZMod 18, w k * w (k + d) = if d = 0 then 9 else 0 :=
    avg18_auto hauto w hw_twice
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnz_rat9 : NeZero ((3 ^ (1 + 1) : ℕ) : ℚ) := ⟨by norm_num⟩
  have hcyc9 :
      IsCyclotomicExtension {3 ^ (1 + 1)} ℚ (CyclotomicField (3 ^ (1 + 1)) ℚ) :=
    CyclotomicField.isCyclotomicExtension (3 ^ (1 + 1)) ℚ
  let hζ : IsPrimitiveRoot
      (IsCyclotomicExtension.zeta (3 ^ (1 + 1)) ℚ (CyclotomicField (3 ^ (1 + 1)) ℚ))
      (3 ^ (1 + 1)) :=
    IsCyclotomicExtension.zeta_spec (3 ^ (1 + 1)) ℚ (CyclotomicField (3 ^ (1 + 1)) ℚ)
  let ζ := hζ.toInteger
  have hζ9 : ζ ^ 9 = 1 := by
    simpa [ζ] using hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hζConj : cyclotomicConjInt (3 ^ (1 + 1)) ζ * ζ = 1 :=
    cyclotomicConjInt_mul_self_eq_one hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hprod_eval : ∀ u : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ),
      u ^ 18 = 1 → cyclotomicConjInt (3 ^ (1 + 1)) u * u = 1 →
      (∑ k : ZMod 18, (w k : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * u ^ k.val) *
        cyclotomicConjInt (3 ^ (1 + 1))
          (∑ k : ZMod 18, (w k : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * u ^ k.val) = 9 := by
    intro u hu18 huC
    let χ : ZMod 18 → 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ) := fun k ↦ u ^ k.val
    have hχ_add : ∀ a b : ZMod 18, χ (a + b) = χ a * χ b := fun a b ↦ by
      dsimp only [χ]
      have hpow : u ^ ((a.val + b.val) % 18) = u ^ (a.val + b.val) := by
        calc
          u ^ ((a.val + b.val) % 18)
            = 1 ^ ((a.val + b.val) / 18) * u ^ ((a.val + b.val) % 18) := by simp
          _ = (u ^ 18) ^ ((a.val + b.val) / 18) * u ^ ((a.val + b.val) % 18) :=
              congrArg (· ^ ((a.val + b.val) / 18) * u ^ ((a.val + b.val) % 18)) hu18.symm
          _ = u ^ (18 * ((a.val + b.val) / 18)) * u ^ ((a.val + b.val) % 18) :=
              congrArg (· * u ^ ((a.val + b.val) % 18)) (pow_mul u 18 _).symm
          _ = u ^ (18 * ((a.val + b.val) / 18) + (a.val + b.val) % 18) :=
              (pow_add u (18 * ((a.val + b.val) / 18)) ((a.val + b.val) % 18)).symm
          _ = u ^ (a.val + b.val) := congrArg (u ^ ·) (Nat.div_add_mod (a.val + b.val) 18)
      exact (congrArg (u ^ ·) (ZMod.val_add a b)).trans (hpow.trans (pow_add u a.val b.val))
    have hχ_conj : ∀ a b : ZMod 18,
        χ a * cyclotomicConjInt (3 ^ (1 + 1)) (χ b) = χ (a - b) := fun a b ↦ by
      have hmul := cyclotomicConjInt_pow_mul huC b.val
      calc
        χ a * cyclotomicConjInt (3 ^ (1 + 1)) (χ b)
          = χ ((a - b) + b) * cyclotomicConjInt (3 ^ (1 + 1)) (χ b) := by rw [sub_add_cancel]
        _ = χ (a - b) * (χ b * cyclotomicConjInt (3 ^ (1 + 1)) (χ b)) := by
            rw [hχ_add, mul_assoc]
        _ = χ (a - b) := by rw [mul_comm (χ b), hmul, mul_one]
    change (∑ k : ZMod 18, (w k : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * χ k) *
        cyclotomicConjInt (3 ^ (1 + 1))
          (∑ k : ZMod 18, (w k : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * χ k) = 9
    rw [map_sum]
    simp_rw [map_mul, map_intCast]
    calc
      (∑ k₁ : ZMod 18, (w k₁ : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * χ k₁) *
          ∑ k₂ : ZMod 18,
            (w k₂ : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) *
              cyclotomicConjInt (3 ^ (1 + 1)) (χ k₂)
        = ∑ k₁ : ZMod 18, ∑ k₂ : ZMod 18,
            ((w k₁ * w k₂ : ℤ) : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) *
              (χ k₁ * cyclotomicConjInt (3 ^ (1 + 1)) (χ k₂)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          push_cast; ring
      _ = ∑ k₂ : ZMod 18, ∑ k₁ : ZMod 18,
            ((w k₁ * w k₂ : ℤ) : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * χ (k₁ - k₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
          rw [hχ_conj]
      _ = ∑ k₂ : ZMod 18, ∑ d : ZMod 18,
            ((w (k₂ + d) * w k₂ : ℤ) : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * χ d := by
          refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          refine Fintype.sum_equiv (Equiv.subRight k₂) _ _ fun k₁ ↦ ?_
          simp
      _ = ∑ d : ZMod 18,
            ((∑ k₂ : ZMod 18, w k₂ * w (k₂ + d) : ℤ) :
              𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * χ d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k₂ _ ↦ by ring
      _ = ((∑ k₂ : ZMod 18, w k₂ * w (k₂ + 0) : ℤ) :
            𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * χ 0 := by
          rw [Finset.sum_eq_single 0]
          · intro d _ hd0
            simp [hw_auto d, hd0]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
      _ = 9 := by
          have hw0 : ∑ k₂ : ZMod 18, w k₂ * w (k₂ + 0) = 9 := by
            simpa using hw_auto 0
          rw [hw0]
          simp [χ]
  have hS1_dvd : (3 : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) ∣
      ∑ k : ZMod 18, (w k : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * ζ ^ k.val := by
    have hζ18 : ζ ^ 18 = 1 := by
      have h18 : 18 = 9 * 2 := by decide
      calc
        ζ ^ 18 = ζ ^ (9 * 2) := congrArg (ζ ^ ·) h18
        _ = (ζ ^ 9) ^ 2 := pow_mul ζ 9 2
        _ = 1 ^ 2 := congrArg (· ^ 2) hζ9
        _ = 1 := one_pow 2
    have hp := hprod_eval ζ hζ18 hζConj
    have hpow : (3 : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) ^ (2 * 1) * 1 = 9 := by norm_num
    have hd := cyclotomic_prime_pow_dvd_of_mul_conj_eq 3 1 1 (M := 1) (hp.trans hpow.symm)
    simpa [pow_one] using hd
  have hS2_dvd : (3 : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) ∣
      ∑ k : ZMod 18, (w k : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * (-ζ) ^ k.val := by
    have hneg18 : (-ζ) ^ 18 = 1 := by
      have h18 : 18 = 9 * 2 := by decide
      have hζ18 : ζ ^ 18 = 1 := by
        calc
          ζ ^ 18 = ζ ^ (9 * 2) := congrArg (ζ ^ ·) h18
          _ = (ζ ^ 9) ^ 2 := pow_mul ζ 9 2
          _ = 1 ^ 2 := congrArg (· ^ 2) hζ9
          _ = 1 := one_pow 2
      rw [neg_pow, show ((-1 : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) ^ 18) = 1 by norm_num,
        one_mul, hζ18]
    have hnegC : cyclotomicConjInt (3 ^ (1 + 1)) (-ζ) * (-ζ) = 1 := by
      rw [map_neg, neg_mul_neg, hζConj]
    have hp := hprod_eval (-ζ) hneg18 hnegC
    have hpow : (3 : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) ^ (2 * 1) * 1 = 9 := by norm_num
    have hd := cyclotomic_prime_pow_dvd_of_mul_conj_eq 3 1 1 (M := 1) (hp.trans hpow.symm)
    simpa [pow_one] using hd
  let A : ℕ → ℤ := fun r ↦ w (r : ZMod 18) + w ((r + 9 : ℕ) : ZMod 18)
  let B : ℕ → ℤ := fun r ↦ (-1 : ℤ) ^ r * (w (r : ZMod 18) - w ((r + 9 : ℕ) : ZMod 18))
  have h18_gen : ∀ (x : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)),
      (∑ k : ZMod 18, (w k : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * x ^ k.val) =
      ∑ r ∈ Finset.range 9,
        ((w (r : ZMod 18) : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * x ^ r +
          (w ((r + 9 : ℕ) : ZMod 18) : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * x ^ (9 + r)) :=
    fun x ↦ by
      rw [sum_zmod_eq_range]
      have h1 : (∑ r ∈ Finset.range 18,
            (w (r : ZMod 18) : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) *
              x ^ ((r : ZMod 18)).val) =
          ∑ r ∈ Finset.range 18,
            (w (r : ZMod 18) : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * x ^ r :=
        Finset.sum_congr rfl fun r hr ↦ by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr)]
      rw [h1, show Finset.range 18 = Finset.range (9 + 9) from rfl, Finset.sum_range_add,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [add_comm 9 r]
  have hS1_eq : (∑ k : ZMod 18, (w k : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * ζ ^ k.val) =
      ∑ r ∈ Finset.range 9, (A r : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * ζ ^ r := by
    rw [h18_gen]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hadd9 : ζ ^ (9 + r) = ζ ^ r :=
      (pow_add ζ 9 r).trans ((congrArg (· * ζ ^ r) hζ9).trans (one_mul _))
    rw [hadd9]; dsimp only [A]; push_cast; ring
  have hS2_eq : (∑ k : ZMod 18, (w k : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * (-ζ) ^ k.val) =
      ∑ r ∈ Finset.range 9, (B r : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * ζ ^ r := by
    rw [h18_gen]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hneg_pow9 : (-ζ) ^ 9 = -1 := by
      calc (-ζ) ^ 9 = (-1 : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) ^ 9 * ζ ^ 9 := neg_pow ζ 9
        _ = (-1 : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * 1 := by
          rw [show ((-1 : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) ^ 9) = -1 by norm_num]
          exact congrArg ((-1 : 𝓞 (CyclotomicField (3 ^ (1 + 1)) ℚ)) * ·) hζ9
        _ = -1 := mul_one _
    have hadd9 : (-ζ) ^ (9 + r) = -((-ζ) ^ r) :=
      (pow_add (-ζ) 9 r).trans ((congrArg (· * (-ζ) ^ r) hneg_pow9).trans (neg_one_mul _))
    rw [hadd9, neg_pow]; dsimp only [B]; push_cast; ring
  have hA := nine_cyclotomic_three_dvd_coeff_diff hζ A (hS1_eq ▸ hS1_dvd)
  have hB := nine_cyclotomic_three_dvd_coeff_diff hζ B (hS2_eq ▸ hS2_dvd)
  have hw_mod3 : ∀ r : ℕ, r < 3 →
      (3 : ℤ) ∣ w (r : ZMod 18) - w ((r + 6 : ℕ) : ZMod 18) ∧
      (3 : ℤ) ∣ w ((r + 3 : ℕ) : ZMod 18) - w ((r + 9 : ℕ) : ZMod 18) ∧
      (3 : ℤ) ∣ w ((r + 6 : ℕ) : ZMod 18) - w ((r + 12 : ℕ) : ZMod 18) ∧
      (3 : ℤ) ∣ w ((r + 9 : ℕ) : ZMod 18) - w ((r + 15 : ℕ) : ZMod 18) := by
    intro r hr
    obtain ⟨hA1, hA2⟩ := hA r hr
    obtain ⟨hB1, hB2⟩ := hB r hr
    have hB1' : (3 : ℤ) ∣ (w (r : ZMod 18) - w ((r + 9 : ℕ) : ZMod 18)) -
        (w ((r + 6 : ℕ) : ZMod 18) - w ((r + 15 : ℕ) : ZMod 18)) := by
      have hsign : (-1 : ℤ) ^ (r + 6) = (-1 : ℤ) ^ r := by
        rw [pow_add, show ((-1 : ℤ) ^ 6) = 1 by norm_num, mul_one]
      have heq : B r - B (r + 6) = (-1 : ℤ) ^ r *
          ((w (r : ZMod 18) - w ((r + 9 : ℕ) : ZMod 18)) -
            (w ((r + 6 : ℕ) : ZMod 18) - w ((r + 15 : ℕ) : ZMod 18))) := by
        dsimp only [B]
        rw [hsign, show r + 6 + 9 = r + 15 by omega]
        ring
      rw [heq] at hB1
      rcases Nat.even_or_odd' r with ⟨t, rfl | rfl⟩
      · rw [pow_mul, show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow, one_mul] at hB1
        exact hB1
      · rw [pow_succ, pow_mul, show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow, one_mul,
          neg_one_mul] at hB1
        exact dvd_neg.mp hB1
    have hB2' : (3 : ℤ) ∣ (w ((r + 3 : ℕ) : ZMod 18) - w ((r + 12 : ℕ) : ZMod 18)) +
        (w ((r + 6 : ℕ) : ZMod 18) - w ((r + 15 : ℕ) : ZMod 18)) := by
      have hsign3 : (-1 : ℤ) ^ (r + 3) = -(-1 : ℤ) ^ r := by
        rw [pow_add, show ((-1 : ℤ) ^ 3) = -1 by norm_num]; ring
      have hsign6 : (-1 : ℤ) ^ (r + 6) = (-1 : ℤ) ^ r := by
        rw [pow_add, show ((-1 : ℤ) ^ 6) = 1 by norm_num, mul_one]
      have heq : B (r + 3) - B (r + 6) = -((-1 : ℤ) ^ r) *
          ((w ((r + 3 : ℕ) : ZMod 18) - w ((r + 12 : ℕ) : ZMod 18)) +
            (w ((r + 6 : ℕ) : ZMod 18) - w ((r + 15 : ℕ) : ZMod 18))) := by
        dsimp only [B]
        rw [hsign3, hsign6, show r + 3 + 9 = r + 12 by omega, show r + 6 + 9 = r + 15 by omega]
        ring
      rw [heq] at hB2
      rcases Nat.even_or_odd' r with ⟨t, rfl | rfl⟩
      · rw [pow_mul, show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow, neg_one_mul] at hB2
        exact dvd_neg.mp hB2
      · rw [pow_succ, pow_mul, show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_pow, one_mul, neg_neg,
          one_mul] at hB2
        exact hB2
    have hA1' : (3 : ℤ) ∣ (w (r : ZMod 18) + w ((r + 9 : ℕ) : ZMod 18)) -
        (w ((r + 6 : ℕ) : ZMod 18) + w ((r + 15 : ℕ) : ZMod 18)) := by
      dsimp only [A] at hA1
      rwa [show r + 6 + 9 = r + 15 by omega] at hA1
    have hA2' : (3 : ℤ) ∣ (w ((r + 3 : ℕ) : ZMod 18) + w ((r + 12 : ℕ) : ZMod 18)) -
        (w ((r + 6 : ℕ) : ZMod 18) + w ((r + 15 : ℕ) : ZMod 18)) := by
      dsimp only [A] at hA2
      rwa [show r + 3 + 9 = r + 12 by omega, show r + 6 + 9 = r + 15 by omega] at hA2
    have hd1 : (3 : ℤ) ∣ w (r : ZMod 18) - w ((r + 6 : ℕ) : ZMod 18) := by
      obtain ⟨k₁, hk₁⟩ := hA1'
      obtain ⟨k₂, hk₂⟩ := hB1'
      have _h2x : 2 * (w (r : ZMod 18) - w ((r + 6 : ℕ) : ZMod 18)) = 3 * (k₁ + k₂) := by
        linarith
      omega
    have hd4 : (3 : ℤ) ∣ w ((r + 9 : ℕ) : ZMod 18) - w ((r + 15 : ℕ) : ZMod 18) := by
      obtain ⟨k₁, hk₁⟩ := hA1'
      obtain ⟨k₂, hk₂⟩ := hB1'
      have _h2x : 2 * (w ((r + 9 : ℕ) : ZMod 18) - w ((r + 15 : ℕ) : ZMod 18)) =
          3 * (k₁ - k₂) := by linarith
      omega
    have hA12 : (3 : ℤ) ∣ (w (r : ZMod 18) + w ((r + 9 : ℕ) : ZMod 18)) -
        (w ((r + 3 : ℕ) : ZMod 18) + w ((r + 12 : ℕ) : ZMod 18)) := by
      simpa using dvd_sub hA1' hA2'
    have hB12 : (3 : ℤ) ∣ (w (r : ZMod 18) - w ((r + 9 : ℕ) : ZMod 18)) +
        (w ((r + 3 : ℕ) : ZMod 18) - w ((r + 12 : ℕ) : ZMod 18)) := by
      simpa using dvd_add hB1' hB2'
    have hd_r_12 : (3 : ℤ) ∣ w (r : ZMod 18) - w ((r + 12 : ℕ) : ZMod 18) := by
      obtain ⟨k₁, hk₁⟩ := hA12
      obtain ⟨k₂, hk₂⟩ := hB12
      have _h2x : 2 * (w (r : ZMod 18) - w ((r + 12 : ℕ) : ZMod 18)) = 3 * (k₁ + k₂) := by
        linarith
      omega
    have hd_3_9 : (3 : ℤ) ∣ w ((r + 3 : ℕ) : ZMod 18) - w ((r + 9 : ℕ) : ZMod 18) := by
      obtain ⟨k₁, hk₁⟩ := hA12
      obtain ⟨k₂, hk₂⟩ := hB12
      have _h2x : 2 * (w ((r + 9 : ℕ) : ZMod 18) - w ((r + 3 : ℕ) : ZMod 18)) =
          3 * (k₁ - k₂) := by linarith
      omega
    have hd_6_12 : (3 : ℤ) ∣ w ((r + 6 : ℕ) : ZMod 18) - w ((r + 12 : ℕ) : ZMod 18) := by
      simpa using dvd_sub hd_r_12 hd1
    exact ⟨hd1, hd_3_9, hd_6_12, hd4⟩
  have hw_periodic : ∀ k : ZMod 18, w k = w (k + 6) := fun k ↦ by
    apply mod_three_eq_of_mem_negOne_zero_one (hw_range _) (hw_range _)
    have hk18 : k.val < 18 := ZMod.val_lt k
    have hcast : ((k.val : ℕ) : ZMod 18) = k := ZMod.natCast_zmod_val k
    have hcast6 : ((k.val + 6 : ℕ) : ZMod 18) = k + 6 := by push_cast; rw [hcast]
    rw [show w k - w (k + 6) =
        w (k.val : ZMod 18) - w ((k.val + 6 : ℕ) : ZMod 18) from by rw [hcast, hcast6]]
    rcases lt_or_ge k.val 3 with h0 | h1
    · exact (hw_mod3 k.val h0).1
    rcases lt_or_ge k.val 6 with h2 | h3
    · have := (hw_mod3 (k.val - 3) (by omega)).2.1
      rwa [show k.val - 3 + 3 = k.val by omega, show k.val - 3 + 9 = k.val + 6 by omega] at this
    rcases lt_or_ge k.val 9 with h4 | h5
    · have := (hw_mod3 (k.val - 6) (by omega)).2.2.1
      rwa [show k.val - 6 + 6 = k.val by omega, show k.val - 6 + 12 = k.val + 6 by omega] at this
    rcases lt_or_ge k.val 12 with h6 | h7
    · have := (hw_mod3 (k.val - 9) (by omega)).2.2.2
      rwa [show k.val - 9 + 9 = k.val by omega, show k.val - 9 + 15 = k.val + 6 by omega] at this
    rcases lt_or_ge k.val 15 with h8 | h9
    · obtain ⟨d1, _, d3, _⟩ := hw_mod3 (k.val - 12) (by omega)
      have hd1 : (3 : ℤ) ∣ w ((k.val - 12 : ℕ) : ZMod 18) -
          w ((k.val - 12 + 12 : ℕ) : ZMod 18) := by
        simpa using dvd_add d1 d3
      have hwrap : ((k.val + 6 : ℕ) : ZMod 18) = ((k.val - 12 : ℕ) : ZMod 18) := by
        apply ZMod.val_injective
        rw [ZMod.val_natCast_of_lt (by omega : k.val - 12 < 18)]
        have hadd : ((k.val + 6 : ℕ) : ZMod 18) = ((k.val - 12 + 18 : ℕ) : ZMod 18) := by
          congr 1; omega
        rw [hadd, Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.val_natCast_of_lt (by omega : k.val - 12 < 18)]
      rw [← hwrap, show k.val - 12 + 12 = k.val by omega] at hd1
      exact dvd_neg.mp (by simpa [neg_sub] using hd1)
    · have hr := (hw_mod3 (k.val - 15) (by omega)).2.1
      have h4 := (hw_mod3 (k.val - 15) (by omega)).2.2.2
      have hd3_15 : (3 : ℤ) ∣ w ((k.val - 15 + 3 : ℕ) : ZMod 18) -
          w ((k.val - 15 + 15 : ℕ) : ZMod 18) := by
        simpa using dvd_add hr h4
      have hwrap : ((k.val + 6 : ℕ) : ZMod 18) = ((k.val - 15 + 3 : ℕ) : ZMod 18) := by
        apply ZMod.val_injective
        rw [ZMod.val_natCast_of_lt (by omega : k.val - 15 + 3 < 18)]
        have hadd : ((k.val + 6 : ℕ) : ZMod 18) = ((k.val - 15 + 3 + 18 : ℕ) : ZMod 18) := by
          congr 1; omega
        rw [hadd, Nat.cast_add, ZMod.natCast_self, add_zero,
          ZMod.val_natCast_of_lt (by omega : k.val - 15 + 3 < 18)]
      rw [← hwrap, show k.val - 15 + 15 = k.val by omega] at hd3_15
      exact dvd_neg.mp (by simpa [neg_sub] using hd3_15)
  have hzero6 : ∑ k : ZMod 18, w k * w (k + 6) = 0 := by
    have h6ne : (6 : ZMod 18) ≠ 0 := by decide
    simpa [h6ne] using hw_auto 6
  have hnine : ∑ k : ZMod 18, w k * w (k + 6) = 9 := by
    calc
      ∑ k : ZMod 18, w k * w (k + 6) = ∑ k : ZMod 18, w k * w (k + 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hw_periodic k, add_zero]
      _ = 9 := by simpa using hw_auto 0
  omega

/-- Unconditional negative witness: no real circulant Hadamard matrix of order `36` exists. -/
theorem not_existsCirculantHadamard_thirtySix : ¬ ExistsCirculantHadamard 36 := by
  rw [existsCirculantHadamard_iff_zmod]
  rintro ⟨v, hv⟩
  exact not_isHadamard_circulant_zmod_36 v hv

/-- No real circulant Hadamard matrix exists of order `4 * m` with `1 < m < 25` (equivalently
`4 < N < 100`). -/
theorem not_existsCirculantHadamard_four_mul_of_gt_one_of_lt_twentyFive {m : ℕ}
    (hm1 : 1 < m) (hm25 : m < 25) : ¬ ExistsCirculantHadamard (4 * m) := by
  intro hex
  obtain ⟨h, hh0, hh_odd, hh⟩ := hex.exists_odd_sq_four_mul (by omega)
  have hm_eq : m = h ^ 2 := by omega
  have hh_gt1 : 1 < h := by
    by_contra hle
    have : h = 1 := by omega
    subst this
    omega
  have hh_lt5 : h < 5 := by
    by_contra hge
    have _h5 : 5 ≤ h := by omega
    nlinarith
  obtain ⟨k, hk⟩ := hh_odd
  have hh3 : h = 3 := by omega
  subst hh3
  have h36 : 4 * m = 36 := by omega
  rw [h36] at hex
  exact not_existsCirculantHadamard_thirtySix hex

end OrderThirtySix

end PaperLib.Matrix

end
