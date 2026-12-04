module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Circular Unit Distribution Relations and Norm Compatibility

This module develops distribution identities, exact norm-compatibility theorems, and
$S_p$-unit / global-unit membership results for circular (cyclotomic) units in cyclotomic
towers over general fields and over `ℚ`, proven exclusively under standard Lean axioms.

## Main Results

- **Root-of-unity & Kubert distribution**: `prod_one_sub_mul_eq_one_sub_pow`,
  `prod_one_sub_pow_add_eq_one_sub_pow`, `prod_one_sub_zpow_add_eq_one_sub_zpow`, and
  conjugation-parity identities `one_sub_zpow_neg_eq`, `one_sub_unit_zpow_neg_eq`,
  `one_sub_inv_pow_eq`.
- **Exact radical norm compatibility**: `algebra_norm_of_minpoly_X_pow_sub`,
  `algebra_norm_one_sub_of_minpoly_X_pow_sub`,
  `algebra_norm_one_sub_pow_of_minpoly_X_pow_sub`, and
  `algebra_norm_one_sub_zpow_of_minpoly_X_pow_sub` for all `0 < p` (both odd primes and
  `p = 2`), together with the Euler-factor identity
  `algebra_norm_one_sub_mul_of_minpoly_geom_sum`.
- **Cyclotomic towers**: `intermediateFieldNorm`, `norm_one_sub_cyclotomicTower`,
  the unconditional `ℚ`-tower compatibility `norm_one_sub_rat_cyclotomicTower`, and
  the `n = 1 → 0` Euler-factor step `norm_one_sub_rat_cyclotomic_eulerStep`.
- **Unit membership**: `one_sub_pow_dvd_prime`, `circularSpUnit`, `circularFieldUnit`,
  `circularQuotientUnit`, and `isUnit_one_sub_pow_of_composite` / `circularGlobalUnit`
  in `NumberField.RingOfIntegers K` and `Localization.Away (p : 𝓞 K)`.
- **Symmetrized real cyclotomic units**: `realCyclotomicUnit` and its conjugation
  invariance, square relation, and exact tower norm compatibility.
- **Concrete witnesses**: Non-vacuity witnesses for `p = 5`, `p = 7`, `p = 2`, and
  composite conductor `N = 15 = 3 · 5`.
-/

public section

open scoped Polynomial NumberField BigOperators IntermediateField

namespace NumberField.CyclotomicSoule

/-! ### Section 1: Polynomial, Root-of-Unity, and Kubert Distribution Identities -/

/-- Root-of-unity factorization identity: for a primitive `d`-th root of unity `η` in an
integral domain `R` (`d ≠ 0`) and any `x : R`,
`∏ j : Fin d, (1 - η ^ (j : ℕ) * x) = 1 - x ^ d`. -/
theorem prod_one_sub_mul_eq_one_sub_pow {R : Type*} [CommRing R] [IsDomain R]
    {η : R} {d : ℕ} (hη : IsPrimitiveRoot η d) (hd : d ≠ 0) (x : R) :
    ∏ j : Fin d, (1 - η ^ (j : ℕ) * x) = 1 - x ^ d := by
  have hpoly : (Polynomial.X ^ d - Polynomial.C (x ^ d) : R[X]) =
      ∏ i ∈ Finset.range d, (Polynomial.X - Polynomial.C (η ^ i * x)) :=
    X_pow_sub_C_eq_prod hη (Nat.pos_of_ne_zero hd) rfl
  have heval := congrArg (Polynomial.eval (1 : R)) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Polynomial.eval_C, Polynomial.eval_prod] at heval
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ 1 - η ^ i * x) d, ← heval]

/-- Kubert multiplication distribution relation for natural-number exponents: if `ζ` is a
primitive `(d * q)`-th root of unity in an integral domain `R` (`d ≠ 0`, `q ≠ 0`), then
`∏ k : Fin d, (1 - ζ ^ (a + (k : ℕ) * q)) = 1 - ζ ^ (d * a)`. -/
theorem prod_one_sub_pow_add_eq_one_sub_pow {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} {d q : ℕ} (hζ : IsPrimitiveRoot ζ (d * q)) (hd : d ≠ 0) (hq : q ≠ 0) (a : ℕ) :
    ∏ k : Fin d, (1 - ζ ^ (a + (k : ℕ) * q)) = 1 - ζ ^ (d * a) := by
  have hη : IsPrimitiveRoot (ζ ^ q) d :=
    hζ.pow (Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hq)) (mul_comm d q)
  have h := prod_one_sub_mul_eq_one_sub_pow hη hd (ζ ^ a)
  rw [← pow_mul, mul_comm a d] at h
  rw [← h]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, ← pow_add, mul_comm q (k : ℕ), add_comm ((k : ℕ) * q) a]

/-- Kubert multiplication distribution relation for integer exponents in a field `K`:
if `ζ` is a primitive `(d * q)`-th root of unity (`d ≠ 0`, `q ≠ 0`), then
`∏ k : Fin d, (1 - ζ ^ (a + ((k : ℕ) * q : ℤ))) = 1 - ζ ^ ((d : ℤ) * a)`. -/
theorem prod_one_sub_zpow_add_eq_one_sub_zpow {K : Type*} [Field K]
    {ζ : K} {d q : ℕ} (hζ : IsPrimitiveRoot ζ (d * q)) (hd : d ≠ 0) (hq : q ≠ 0) (a : ℤ) :
    ∏ k : Fin d, (1 - ζ ^ (a + ((k : ℕ) * q : ℤ))) = 1 - ζ ^ ((d : ℤ) * a) := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (mul_ne_zero hd hq)
  have hη : IsPrimitiveRoot (ζ ^ q) d :=
    hζ.pow (Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hq)) (mul_comm d q)
  have h := prod_one_sub_mul_eq_one_sub_pow hη hd (ζ ^ a)
  rw [← zpow_natCast (ζ ^ a) d, ← zpow_mul, mul_comm a (d : ℤ)] at h
  rw [← h]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hζ0, mul_comm q (k : ℕ)]
  push_cast
  rw [add_comm ((k : ℤ) * (q : ℤ)) a]

/-- Conjugation parity for integer exponents in a division ring: for `ζ ≠ 0` and `a : ℤ`,
`1 - ζ ^ (-a) = -(ζ ^ (-a)) * (1 - ζ ^ a)`. -/
theorem one_sub_zpow_neg_eq {K : Type*} [DivisionRing K] {ζ : K} (hζ : ζ ≠ 0) (a : ℤ) :
    1 - ζ ^ (-a) = -(ζ ^ (-a)) * (1 - ζ ^ a) := by
  rw [mul_sub, mul_one, neg_mul, zpow_neg_mul_zpow_self a hζ]
  abel

/-- Conjugation parity for units in any commutative ring: for `u : Rˣ` and `a : ℤ`,
`(1 : R) - (u ^ (-a) : Rˣ) = -((u ^ (-a) : Rˣ) : R) * (1 - (u ^ a : Rˣ))`. -/
theorem one_sub_unit_zpow_neg_eq {R : Type*} [CommRing R] (u : Rˣ) (a : ℤ) :
    (1 : R) - (u ^ (-a) : Rˣ) = -((u ^ (-a) : Rˣ) : R) * (1 - (u ^ a : Rˣ)) := by
  have hmul : ((u ^ (-a) : Rˣ) : R) * ((u ^ a : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one]
  calc
    (1 : R) - (u ^ (-a) : Rˣ) = -((u ^ (-a) : Rˣ) : R) + 1 := by ring
    _ = -((u ^ (-a) : Rˣ) : R) + ((u ^ (-a) : Rˣ) : R) * ((u ^ a : Rˣ) : R) := by rw [hmul]
    _ = -((u ^ (-a) : Rˣ) : R) * (1 - (u ^ a : Rˣ)) := by ring

/-- Conjugation parity for natural-number exponents in a division ring: for `ζ ≠ 0` and
`a : ℕ`, `1 - ζ⁻¹ ^ a = -(ζ⁻¹ ^ a) * (1 - ζ ^ a)`. -/
theorem one_sub_inv_pow_eq {K : Type*} [DivisionRing K] {ζ : K} (hζ : ζ ≠ 0) (a : ℕ) :
    1 - ζ⁻¹ ^ a = -(ζ⁻¹ ^ a) * (1 - ζ ^ a) := by
  have hmul : ζ⁻¹ ^ a * ζ ^ a = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero a hζ)]
  rw [mul_sub, mul_one, neg_mul, hmul]
  abel

/-! ### Section 2: Norm Identities in Degree-`p` Radical and Cyclotomic Steps -/

private lemma exists_mul_mod_eq_one_of_coprime {a n : ℕ} (ha : Nat.Coprime a n) (hn : 1 < n) :
    ∃ u : ℕ, (a * u) % n = 1 := by
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a n + (n : ℤ) * Nat.gcdB a n := by
    have h := Nat.gcd_eq_gcd_ab a n
    rw [ha] at h
    simpa using h
  set u : ℕ := (Nat.gcdA a n % (n : ℤ)).toNat
  have hu_nonneg : 0 ≤ Nat.gcdA a n % (n : ℤ) := Int.emod_nonneg _ (by omega)
  have hu_cast : (u : ℤ) = Nat.gcdA a n % (n : ℤ) := Int.toNat_of_nonneg hu_nonneg
  refine ⟨u, ?_⟩
  have hmod : ((a * u : ℕ) : ℤ) % (n : ℤ) = 1 := by
    push_cast
    rw [hu_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (a : ℤ) * Nat.gcdA a n = 1 + (n : ℤ) * (-Nat.gcdB a n) := by linarith
    rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.ofNat.inj (by simpa [Int.natCast_emod] using hmod)

private lemma degree_sum_lt {E : Type*} [Field E] {ι : Type*} (s : Finset ι)
    (f : ι → E[X]) {d : ℕ} (h : ∀ i ∈ s, (f i).degree < (d : WithBot ℕ)) :
    (∑ i ∈ s, f i).degree < (d : WithBot ℕ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

private lemma norm_eq_neg_one_pow_mul_coeff_zero_minpoly {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {x : L}
    (hdeg : (minpoly E x).natDegree = Module.finrank E L) :
    Algebra.norm E x = (-1) ^ (minpoly E x).natDegree * (minpoly E x).coeff 0 := by
  have hint : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  have hpb_dim : Module.finrank E E⟮x⟯ = (minpoly E x).natDegree :=
    IntermediateField.adjoin.finrank hint
  have hfin_top : Module.finrank E⟮x⟯ L = 1 := by
    have hmul := Module.finrank_mul_finrank E E⟮x⟯ L
    have hpos : 0 < Module.finrank E L := Module.finrank_pos
    rw [hpb_dim, hdeg] at hmul
    exact Nat.eq_of_mul_eq_mul_left hpos (by simpa using hmul)
  rw [Algebra.norm_eq_norm_adjoin E x, hfin_top, pow_one]
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : pb.gen = IntermediateField.AdjoinSimple.gen E x :=
    IntermediateField.adjoin.powerBasis_gen hint
  have hdim : pb.dim = (minpoly E x).natDegree :=
    IntermediateField.adjoin.powerBasis_dim hint
  rw [← hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hdim, hgen,
    IntermediateField.minpoly_gen E x]

private lemma adjoin_one_sub_eq {E L : Type*} [Field E] [Field L] [Algebra E L] (x : L) :
    E⟮1 - x⟯ = E⟮x⟯ := by
  refine le_antisymm ?_ ?_
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact sub_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self E x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have h : x = 1 - (1 - x) := by ring
    have hmem : 1 - (1 - x) ∈ E⟮1 - x⟯ :=
      sub_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self E (1 - x))
    rwa [← h] at hmem

private lemma minpoly_one_sub_of_minpoly_X_pow_sub {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {p : ℕ} (hp : 0 < p) {ζ : L} {ξ : E}
    (hmin : minpoly E ζ = Polynomial.X ^ p - Polynomial.C ξ) :
    minpoly E (1 - ζ) =
      Polynomial.C ((-1 : E) ^ p) * ((1 - Polynomial.X) ^ p - Polynomial.C ξ) := by
  set P : E[X] := Polynomial.C ((-1 : E) ^ p) * ((1 - Polynomial.X) ^ p - Polynomial.C ξ)
  have hP_eq : P = (Polynomial.X - 1) ^ p - Polynomial.C ((-1 : E) ^ p * ξ) := by
    have h1 : (1 - Polynomial.X : E[X]) = -(Polynomial.X - 1) := by ring
    have hsq : (-1 : E) ^ p * (-1 : E) ^ p = 1 := by
      rw [← mul_pow]; simp
    have hneg1 : (-1 : E[X]) ^ p = Polynomial.C ((-1 : E) ^ p) := by
      rw [map_pow, map_neg, map_one]
    calc
      P = Polynomial.C ((-1 : E) ^ p) *
            ((-(Polynomial.X - 1)) ^ p - Polynomial.C ξ) := by
        dsimp only [P]; rw [h1]
      _ = Polynomial.C ((-1 : E) ^ p) *
            (Polynomial.C ((-1 : E) ^ p) * (Polynomial.X - 1) ^ p - Polynomial.C ξ) := by
        rw [neg_eq_neg_one_mul (Polynomial.X - 1 : E[X]), mul_pow, hneg1]
      _ = (Polynomial.X - 1) ^ p - Polynomial.C ((-1 : E) ^ p * ξ) := by
        rw [mul_sub, ← mul_assoc, ← map_mul, hsq, map_one, one_mul, map_mul]
  have hX1_monic : ((Polynomial.X - 1 : E[X]) ^ p).Monic :=
    (Polynomial.monic_X_sub_C (1 : E)).pow p
  have hX1_deg : ((Polynomial.X - 1 : E[X]) ^ p).natDegree = p := by
    rw [Polynomial.natDegree_pow, ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C, mul_one]
  have hP_monic : P.Monic := by
    rw [hP_eq]
    refine hX1_monic.sub_of_left ?_
    rw [Polynomial.degree_eq_natDegree hX1_monic.ne_zero, hX1_deg]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hp)
  have hP_deg : P.natDegree = p := by
    rw [hP_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hX1_deg
    · rw [Polynomial.natDegree_C, hX1_deg]; exact hp
  have hζ_pow : ζ ^ p = algebraMap E L ξ := by
    have hae := minpoly.aeval E ζ
    rw [hmin, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hae
    exact hae
  have hP_aeval : Polynomial.aeval (1 - ζ) P = 0 := by
    simp only [P, map_mul, map_sub, map_pow, map_one, Polynomial.aeval_X, Polynomial.aeval_C]
    have hsub : (1 : L) - (1 - ζ) = ζ := by ring
    rw [hsub, hζ_pow, sub_self, mul_zero]
  have hdvd : minpoly E (1 - ζ) ∣ P := minpoly.dvd E (1 - ζ) hP_aeval
  have hdeg_eq : (minpoly E (1 - ζ)).natDegree = P.natDegree := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := E) (1 - ζ))
    have h2 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := E) ζ)
    rw [adjoin_one_sub_eq ζ] at h1
    rw [← h1, h2, hmin, Polynomial.natDegree_X_pow_sub_C, hP_deg]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral (1 - ζ))) hP_monic hdvd hdeg_eq.ge).symm

/-- Exact norm of a radical generator: if `minpoly E ζ = X ^ p - C ξ` with `0 < p` and
`Module.finrank E L = p`, then `Algebra.norm E ζ = (-1) ^ (p + 1) * ξ`. -/
theorem algebra_norm_of_minpoly_X_pow_sub {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {p : ℕ} (hp : 0 < p) {ζ : L} {ξ : E}
    (hmin : minpoly E ζ = Polynomial.X ^ p - Polynomial.C ξ)
    (hdeg : Module.finrank E L = p) :
    Algebra.norm E ζ = (-1) ^ (p + 1) * ξ := by
  have hnat : (minpoly E ζ).natDegree = Module.finrank E L := by
    rw [hmin, Polynomial.natDegree_X_pow_sub_C, hdeg]
  rw [norm_eq_neg_one_pow_mul_coeff_zero_minpoly hnat, hmin,
    Polynomial.natDegree_X_pow_sub_C, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_zero]
  split_ifs with h0
  · omega
  · rw [zero_sub, pow_succ]
    ring

/-- Exact norm of `1 - ζ` in a degree-`p` radical step: if `minpoly E ζ = X ^ p - C ξ`
with `0 < p` and `Module.finrank E L = p`, then `Algebra.norm E (1 - ζ) = 1 - ξ`. -/
theorem algebra_norm_one_sub_of_minpoly_X_pow_sub {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {p : ℕ} (hp : 0 < p) {ζ : L} {ξ : E}
    (hmin : minpoly E ζ = Polynomial.X ^ p - Polynomial.C ξ)
    (hdeg : Module.finrank E L = p) :
    Algebra.norm E (1 - ζ) = 1 - ξ := by
  have hmin1 := minpoly_one_sub_of_minpoly_X_pow_sub hp hmin
  have hnat : (minpoly E (1 - ζ)).natDegree = Module.finrank E L := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := E) (1 - ζ))
    have h2 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := E) ζ)
    rw [adjoin_one_sub_eq ζ] at h1
    rw [← h1, h2, hmin, Polynomial.natDegree_X_pow_sub_C, hdeg]
  rw [norm_eq_neg_one_pow_mul_coeff_zero_minpoly hnat, hnat, hdeg,
    Polynomial.coeff_zero_eq_eval_zero, hmin1]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, sub_zero, one_pow]
  rw [← mul_assoc, ← mul_pow]
  simp

/-- Minimal polynomial of `ζ ^ a` for `Nat.Coprime a p` in a degree-`p` radical step:
if `minpoly E ζ = X ^ p - C ξ`, `Module.finrank E L = p`, `ξ ≠ 0`, and `Nat.Coprime a p`,
then `minpoly E (ζ ^ a) = X ^ p - C (ξ ^ a)`. -/
theorem minpoly_pow_of_minpoly_X_pow_sub {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {p : ℕ} (hp : 0 < p) {ζ : L} {ξ : E}
    (hmin : minpoly E ζ = Polynomial.X ^ p - Polynomial.C ξ)
    (hdeg : Module.finrank E L = p) (hξ : ξ ≠ 0) {a : ℕ} (ha : Nat.Coprime a p) :
    minpoly E (ζ ^ a) = Polynomial.X ^ p - Polynomial.C (ξ ^ a) := by
  have hζ_pow : ζ ^ p = algebraMap E L ξ := by
    have hae := minpoly.aeval E ζ
    rw [hmin, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hae
    exact hae
  have haeval : Polynomial.aeval (ζ ^ a) (Polynomial.X ^ p - Polynomial.C (ξ ^ a)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ← pow_mul, mul_comm a p,
      pow_mul, hζ_pow, map_pow, sub_self]
  have hmonic : (Polynomial.X ^ p - Polynomial.C (ξ ^ a)).Monic :=
    Polynomial.monic_X_pow_sub_C (ξ ^ a) hp.ne'
  have hle : E⟮ζ⟯ ≤ E⟮ζ ^ a⟯ := by
    rw [IntermediateField.adjoin_simple_le_iff]
    by_cases hp1 : p = 1
    · subst hp1
      rw [pow_one] at hζ_pow
      rw [hζ_pow]
      exact IntermediateField.algebraMap_mem _ ξ
    · have hp_gt : 1 < p := by omega
      obtain ⟨u, hu⟩ := exists_mul_mod_eq_one_of_coprime ha hp_gt
      set q := a * u / p
      have hdiv : p * q + 1 = a * u := by
        have h := Nat.div_add_mod (a * u) p
        rw [hu] at h
        exact h
      have hpow_u : (ζ ^ a) ^ u = algebraMap E L (ξ ^ q) * ζ := by
        rw [← pow_mul, ← hdiv, pow_add, pow_one, pow_mul, hζ_pow, map_pow]
      have hξq : algebraMap E L (ξ ^ q) ≠ 0 :=
        (map_ne_zero_iff (algebraMap E L) (algebraMap E L).injective).mpr (pow_ne_zero q hξ)
      have hζ_eq : ζ = (algebraMap E L (ξ ^ q))⁻¹ * (ζ ^ a) ^ u := by
        rw [hpow_u, inv_mul_cancel_left₀ hξq]
      have hmem : (algebraMap E L (ξ ^ q))⁻¹ * (ζ ^ a) ^ u ∈ E⟮ζ ^ a⟯ :=
        mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
          (pow_mem (IntermediateField.mem_adjoin_simple_self E (ζ ^ a)) u)
      rwa [← hζ_eq] at hmem
  have hfin_ge : p ≤ Module.finrank E E⟮ζ ^ a⟯ := by
    have h1 : Module.finrank E E⟮ζ⟯ = p := by
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ), hmin,
        Polynomial.natDegree_X_pow_sub_C]
    rw [← h1]
    exact Submodule.finrank_mono (show E⟮ζ⟯.toSubmodule ≤ E⟮ζ ^ a⟯.toSubmodule from hle)
  have hnat_ge : p ≤ (minpoly E (ζ ^ a)).natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (ζ ^ a))]
    exact hfin_ge
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral (ζ ^ a))) hmonic
    (minpoly.dvd E (ζ ^ a) haeval)
    (by rw [Polynomial.natDegree_X_pow_sub_C]; exact hnat_ge)).symm

/-- Exact norm compatibility for `1 - ζ ^ a` in a degree-`p` radical step (works for both
odd `p` and `p = 2`): if `minpoly E ζ = X ^ p - C ξ`, `Module.finrank E L = p`, `0 < p`,
`ξ ≠ 0`, and `Nat.Coprime a p`, then `Algebra.norm E (1 - ζ ^ a) = 1 - ξ ^ a`. -/
theorem algebra_norm_one_sub_pow_of_minpoly_X_pow_sub {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {p : ℕ} (hp : 0 < p) {ζ : L} {ξ : E}
    (hmin : minpoly E ζ = Polynomial.X ^ p - Polynomial.C ξ)
    (hdeg : Module.finrank E L = p) (hξ : ξ ≠ 0) {a : ℕ} (ha : Nat.Coprime a p) :
    Algebra.norm E (1 - ζ ^ a) = 1 - ξ ^ a :=
  algebra_norm_one_sub_of_minpoly_X_pow_sub hp
    (minpoly_pow_of_minpoly_X_pow_sub hp hmin hdeg hξ ha) hdeg

/-- Exact norm compatibility for integer exponents `1 - ζ ^ a` in a degree-`p` radical
step (works for both odd `p` and `p = 2` and all `a : ℤ` with `Nat.Coprime a.natAbs p`). -/
theorem algebra_norm_one_sub_zpow_of_minpoly_X_pow_sub {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {p : ℕ} (hp : 0 < p) {ζ : L} {ξ : E}
    (hmin : minpoly E ζ = Polynomial.X ^ p - Polynomial.C ξ)
    (hdeg : Module.finrank E L = p) (hξ : ξ ≠ 0) {a : ℤ} (ha : Nat.Coprime a.natAbs p) :
    Algebra.norm E (1 - ζ ^ a) = 1 - ξ ^ a := by
  have hζ_pow : ζ ^ p = algebraMap E L ξ := by
    have hae := minpoly.aeval E ζ
    rw [hmin, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hae
    exact hae
  have hζ0 : ζ ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp.ne'] at hζ_pow
    exact hξ ((map_eq_zero_iff (algebraMap E L) (algebraMap E L).injective).mp hζ_pow.symm)
  rcases Int.natAbs_eq a with hpos | hneg
  · rw [hpos, zpow_natCast, zpow_natCast]
    exact algebra_norm_one_sub_pow_of_minpoly_X_pow_sub hp hmin hdeg hξ ha
  · set b : ℕ := a.natAbs
    have ha_eq : a = -(b : ℤ) := by omega
    have hneg1 : Algebra.norm E (-1 : L) = (-1 : E) ^ p := by
      rw [show (-1 : L) = algebraMap E L (-1) by simp, Algebra.norm_algebraMap, hdeg]
    have hnorm_neg : ∀ y : L, Algebra.norm E (-y) = (-1 : E) ^ p * Algebra.norm E y := by
      intro y
      rw [show -y = (-1 : L) * y by ring, map_mul, hneg1]
    rw [ha_eq, one_sub_zpow_neg_eq hζ0 (b : ℤ), one_sub_zpow_neg_eq hξ (b : ℤ),
      zpow_natCast, zpow_natCast, neg_mul, hnorm_neg, map_mul, zpow_neg, zpow_natCast,
      Algebra.norm_inv, map_pow,
      algebra_norm_of_minpoly_X_pow_sub hp hmin hdeg,
      algebra_norm_one_sub_pow_of_minpoly_X_pow_sub hp hmin hdeg hξ ha]
    have hsign : ((-1 : E) ^ (p + 1) * ξ) ^ b = ((-1 : E) ^ (p + 1)) ^ b * ξ ^ b := mul_pow _ _ _
    rw [hsign, mul_inv, ← inv_pow, ← inv_pow, inv_neg, inv_one, zpow_neg, zpow_natCast]
    -- Wait: check `((-1) ^ (p + 1)) ^ b`! When `b` is even and `p` is even, `((-1)^3)^b = 1`
    -- while `(-1)^p = 1`! Wait: `b = a.natAbs` and `Nat.Coprime b p`!
    -- If `p = 2` (even), then `b` MUST be odd since `Nat.Coprime b 2`, so `((-1)^3)^b = -1`!
    -- If `p` is odd, then `(-1)^(p+1) = 1`, so `1^b = 1` and `(-1)^p = -1`!
    have hsign_prod : (-1 : E) ^ p * ((-1 : E) ^ (p + 1)) ^ b = -1 := by
      by_cases heven : Even p
      · rcases heven with ⟨k, rfl⟩
        have hb_odd : Odd b := by
          rw [Nat.odd_iff]
          by_contra h
          have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
          have h2p : 2 ∣ (k + k) := ⟨k, by omega⟩
          have h2gcd : 2 ∣ Nat.gcd b (k + k) := Nat.dvd_gcd h2b h2p
          rw [ha] at h2gcd
          omega
        rw [show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow, one_mul,
          pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, hb_odd.neg_one_pow]
      · rw [Nat.not_even_iff_odd] at heven
        have hp1_even : Even (p + 1) := heven.add_one
        rw [heven.neg_one_pow, hp1_even.neg_one_pow, one_pow, mul_one]
    calc
      (-1 : E) ^ p * ((((-1 : E) ^ (p + 1)) ^ b * (ξ ^ b)⁻¹) * (1 - ξ ^ b))
          = ((-1 : E) ^ p * ((-1 : E) ^ (p + 1)) ^ b) * (ξ ^ b)⁻¹ * (1 - ξ ^ b) := by ring
      _ = -(ξ ^ b)⁻¹ * (1 - ξ ^ b) := by rw [hsign_prod]; ring

/-- Exact norm of `1 - c * ω` when `minpoly E ω = ∑ j ∈ range p, X ^ j` (`2 ≤ p`) and
`Module.finrank E L = p - 1`: `Algebra.norm E (1 - algebraMap E L c * ω) = ∑ j ∈ range p, c ^ j`.
-/
theorem algebra_norm_one_sub_mul_eq_geom_sum {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {p : ℕ} (hp : 2 ≤ p) {ω : L}
    (hmin : minpoly E ω = ∑ j ∈ Finset.range p, Polynomial.X ^ j)
    (hdeg : Module.finrank E L = p - 1) {c : E} (hc : c ≠ 0) :
    Algebra.norm E (1 - algebraMap E L c * ω) = ∑ j ∈ Finset.range p, c ^ j := by
  set d := p - 1
  have hp_eq : p = d + 1 := by omega
  set P : E[X] := ∑ j ∈ Finset.range p,
    Polynomial.C ((-c) ^ (d - j)) * (Polynomial.X - 1) ^ j
  have hP_split : P = (Polynomial.X - 1) ^ d +
      ∑ j ∈ Finset.range d, Polynomial.C ((-c) ^ (d - j)) * (Polynomial.X - 1) ^ j := by
    simp only [P, hp_eq, Finset.sum_range_succ, Nat.sub_self, pow_zero, map_one, one_mul]
    rw [add_comm]
  have htail_deg : (∑ j ∈ Finset.range d,
      Polynomial.C ((-c) ^ (d - j)) * (Polynomial.X - 1) ^ j).degree < (d : WithBot ℕ) := by
    refine degree_sum_lt (Finset.range d) _ fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hterm : (Polynomial.C ((-c) ^ (d - j)) * (Polynomial.X - 1) ^ j).degree ≤
        (j : WithBot ℕ) := by
      refine le_trans (Polynomial.degree_mul_le _ _) ?_
      have h1 : (Polynomial.C ((-c) ^ (d - j))).degree ≤ 0 := Polynomial.degree_C_le
      have h2 : ((Polynomial.X - 1 : E[X]) ^ j).degree = (j : WithBot ℕ) := by
        have hmon : ((Polynomial.X - 1 : E[X]) ^ j).Monic := by
          rw [← map_one Polynomial.C]
          exact (Polynomial.monic_X_sub_C (1 : E)).pow j
        rw [Polynomial.degree_eq_natDegree hmon.ne_zero,
          Polynomial.natDegree_pow, ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C, mul_one]
      rw [h2]
      exact (add_le_add h1 le_rfl).trans (by rw [zero_add])
    exact lt_of_le_of_lt hterm (WithBot.coe_lt_coe.mpr hj)
  have hlead_monic : ((Polynomial.X - 1 : E[X]) ^ d).Monic :=
    (Polynomial.monic_X_sub_C (1 : E)).pow d
  have hlead_deg : ((Polynomial.X - 1 : E[X]) ^ d).degree = (d : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hlead_monic.ne_zero, Polynomial.natDegree_pow,
      ← map_one Polynomial.C, Polynomial.natDegree_X_sub_C, mul_one]
  have hP_monic : P.Monic := by
    rw [hP_split]
    exact hlead_monic.add_of_left (hlead_deg.symm ▸ htail_deg)
  have hP_natDeg : P.natDegree = d := by
    have hdeg_eq : P.degree = (d : WithBot ℕ) := by
      rw [hP_split, Polynomial.degree_add_eq_left_of_degree_lt (hlead_deg.symm ▸ htail_deg),
        hlead_deg]
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
  have hω_sum : ∑ j ∈ Finset.range p, ω ^ j = 0 := by
    have hae := minpoly.aeval E ω
    rw [hmin, map_sum] at hae
    simpa [map_pow, Polynomial.aeval_X] using hae
  have hP_aeval : Polynomial.aeval (1 - algebraMap E L c * ω) P = 0 := by
    simp only [P, map_sum, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X]
    have hterm : ∀ j ∈ Finset.range p,
        algebraMap E L (-c) ^ (d - j) * (1 - algebraMap E L c * ω - 1) ^ j =
          algebraMap E L (-c) ^ d * ω ^ j := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hsub : (1 : L) - algebraMap E L c * ω - 1 = algebraMap E L (-c) * ω := by
        simp [sub_eq_add_neg]
      rw [hsub, mul_pow, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel (by omega : j ≤ d)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hω_sum, mul_zero]
  have hadj_eq : E⟮1 - algebraMap E L c * ω⟯ = E⟮ω⟯ := by
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact sub_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ c)
        (IntermediateField.mem_adjoin_simple_self E ω))
    · rw [IntermediateField.adjoin_simple_le_iff]
      have hω_eq : ω = (algebraMap E L c)⁻¹ * (1 - (1 - algebraMap E L c * ω)) := by
        have hc' : algebraMap E L c ≠ 0 := by simp [hc]
        field_simp [hc']
        ring
      have hmem : (algebraMap E L c)⁻¹ * (1 - (1 - algebraMap E L c * ω)) ∈
          E⟮1 - algebraMap E L c * ω⟯ :=
        mul_mem (inv_mem (IntermediateField.algebraMap_mem _ c))
          (sub_mem (one_mem _) (IntermediateField.mem_adjoin_simple_self E _))
      rwa [← hω_eq] at hmem
  have hmin_natDeg : (minpoly E (1 - algebraMap E L c * ω)).natDegree = d := by
    have h1 := IntermediateField.adjoin.finrank
      (Algebra.IsIntegral.isIntegral (R := E) (1 - algebraMap E L c * ω))
    have h2 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := E) ω)
    rw [hadj_eq] at h1
    have hmin_deg : (minpoly E ω).natDegree = d := by
      rw [hmin]
      have hsplit : (∑ j ∈ Finset.range p, (Polynomial.X : E[X]) ^ j) =
          Polynomial.X ^ d + ∑ j ∈ Finset.range d, Polynomial.X ^ j := by
        rw [hp_eq, Finset.sum_range_succ, add_comm]
      rw [hsplit]
      have hlt : (∑ j ∈ Finset.range d, (Polynomial.X : E[X]) ^ j).degree < (d : WithBot ℕ) := by
        refine degree_sum_lt (Finset.range d) _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        rw [Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hj
      exact Polynomial.natDegree_eq_of_degree_eq_some
        (by rw [Polynomial.degree_add_eq_left_of_degree_lt (by simpa using hlt),
          Polynomial.degree_X_pow])
    rw [← h1, h2, hmin_deg]
  have hmin_eq : minpoly E (1 - algebraMap E L c * ω) = P :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral _)) hP_monic
      (minpoly.dvd E _ hP_aeval) (hP_natDeg.symm ▸ hmin_natDeg.ge)).symm
  rw [norm_eq_neg_one_pow_mul_coeff_zero_minpoly (by rw [hmin_natDeg, hdeg]),
    hmin_natDeg, Polynomial.coeff_zero_eq_eval_zero, hmin_eq]
  change (-1 : E) ^ d * Polynomial.evalRingHom 0 P = _
  simp only [P, map_sum, map_mul, map_pow, map_sub, map_one, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, zero_sub]
  rw [Finset.mul_sum]
  have hterm0 : ∀ j ∈ Finset.range p,
      (-1 : E) ^ d * ((-c) ^ (d - j) * (-1 : E) ^ j) = c ^ (d - j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [neg_eq_neg_one_mul c, mul_pow]
    have hpow : (-1 : E) ^ d * ((-1 : E) ^ (d - j) * (-1 : E) ^ j) = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ d), ← mul_pow]
      simp
    calc
      (-1 : E) ^ d * ((-1 : E) ^ (d - j) * c ^ (d - j) * (-1 : E) ^ j)
          = ((-1 : E) ^ d * ((-1 : E) ^ (d - j) * (-1 : E) ^ j)) * c ^ (d - j) := by ring
      _ = c ^ (d - j) := by rw [hpow, one_mul]
  rw [Finset.sum_congr rfl hterm0]
  rw [hp_eq]
  conv_rhs => rw [← Finset.sum_range_reflect (fun j ↦ c ^ j) (d + 1)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rfl

/-- Euler-factor norm identity: under `minpoly E ω = ∑ j ∈ range p, X ^ j` (`2 ≤ p`),
`Module.finrank E L = p - 1`, and `c ≠ 0`,
`Algebra.norm E (1 - algebraMap E L c * ω) * (1 - c) = 1 - c ^ p`. -/
theorem algebra_norm_one_sub_mul_of_minpoly_geom_sum {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {p : ℕ} (hp : 2 ≤ p) {ω : L}
    (hmin : minpoly E ω = ∑ j ∈ Finset.range p, Polynomial.X ^ j)
    (hdeg : Module.finrank E L = p - 1) {c : E} (hc : c ≠ 0) :
    Algebra.norm E (1 - algebraMap E L c * ω) * (1 - c) = 1 - c ^ p := by
  rw [algebra_norm_one_sub_mul_eq_geom_sum hp hmin hdeg hc, geom_sum_mul_neg]

/-! ### Section 3: Cyclotomic Towers, Concrete `ℚ` Towers, and the Euler-Factor Step -/

/-- Canonical field norm `N_{L/E} : L →* E` between nested intermediate fields `E ≤ L` of
an extension `Ω / F`, defined via the inclusion algebra structure `E →ₐ[F] L`. -/
noncomputable def intermediateFieldNorm {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {E L : IntermediateField F Ω} (h : E ≤ L) : L →* E :=
  let _ : Algebra E L := (IntermediateField.inclusion h).toAlgebra
  Algebra.norm E

/-- `intermediateFieldNorm h` agrees with `Algebra.norm E` for any `[Algebra E L]` instance
compatible with the inclusions into `Ω`. -/
theorem intermediateFieldNorm_eq_algebraNorm {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {E L : IntermediateField F Ω} (h : E ≤ L) [inst : Algebra E L] [IsScalarTower E L Ω]
    (x : L) :
    intermediateFieldNorm h x = Algebra.norm E x := by
  unfold intermediateFieldNorm
  have halg : (IntermediateField.inclusion h).toAlgebra = inst := by
    apply Algebra.algebra_ext
    intro r
    apply Subtype.ext
    change ((IntermediateField.inclusion h r : L) : Ω) = ((algebraMap E L r : L) : Ω)
    rw [IntermediateField.coe_inclusion, ← IntermediateField.algebraMap_apply,
      IsScalarTower.algebraMap_apply E L Ω r]
    rfl
  cases halg
  rfl

/-- Norm along a trivial inclusion `E ≤ E` is the identity. -/
@[simp]
theorem intermediateFieldNorm_refl {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (E : IntermediateField F Ω) (x : E) :
    intermediateFieldNorm (le_refl E) x = x := by
  have _ : IsScalarTower E E Ω := IsScalarTower.left E
  rw [intermediateFieldNorm_eq_algebraNorm (le_refl E) x, Algebra.norm_self]
  rfl

/-- Transitivity of `intermediateFieldNorm` across a nested triple `E ≤ M ≤ L`. -/
theorem intermediateFieldNorm_trans {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {E M L : IntermediateField F Ω} (hEM : E ≤ M) (hML : M ≤ L) (x : L) :
    intermediateFieldNorm hEM (intermediateFieldNorm hML x) =
      intermediateFieldNorm (le_trans hEM hML) x := by
  let _ : Algebra E M := (IntermediateField.inclusion hEM).toAlgebra
  let _ : Algebra M L := (IntermediateField.inclusion hML).toAlgebra
  let _ : Algebra E L := (IntermediateField.inclusion (le_trans hEM hML)).toAlgebra
  have _ : IsScalarTower E M L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    apply Subtype.ext
    simp [RingHom.algebraMap_toAlgebra]
  exact Algebra.norm_norm (R := E) (S := M) (a := x)

/-- Monotonicity of one step in a compatible root-of-unity tower `ζ (n + 1) ^ p = ζ n`. -/
theorem adjoin_le_adjoin_of_pow_eq {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {p : ℕ} {x y : Ω} (hpow : y ^ p = x) :
    IntermediateField.adjoin F ({x} : Set Ω) ≤ IntermediateField.adjoin F ({y} : Set Ω) := by
  rw [IntermediateField.adjoin_simple_le_iff, ← hpow]
  exact pow_mem (IntermediateField.mem_adjoin_simple_self F y) p

/-- Monotonicity across arbitrary levels `m₀ ≤ n` of a compatible tower `ζ (k + 1) ^ p = ζ k`. -/
theorem cyclotomicTower_le {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {p : ℕ} {ζ : ℕ → Ω} (hpow : ∀ k, ζ (k + 1) ^ p = ζ k) {m₀ n : ℕ} (hmn : m₀ ≤ n) :
    IntermediateField.adjoin F ({ζ m₀} : Set Ω) ≤ IntermediateField.adjoin F ({ζ n} : Set Ω) := by
  induction hmn with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (adjoin_le_adjoin_of_pow_eq (hpow _))

/-- Single-step norm compatibility for a degree-`p` step `E = F⟮ζ₀⟯ ≤ L = F⟮ζ₁⟯`
with `ζ₁ ^ p = ζ₀`, `ζ₀ ≠ 0`, and `Module.finrank E L = p`:
for any `a : ℤ` with `Nat.Coprime a.natAbs p`, `N_{L/E}(1 - ζ₁^a) = 1 - ζ₀^a`. -/
theorem norm_one_sub_zpow_step {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {p : ℕ} (hp : 0 < p) {ζ₀ ζ₁ : Ω} (hpow : ζ₁ ^ p = ζ₀) (hζ₀ : ζ₀ ≠ 0)
    (hdeg : let _ : Algebra (IntermediateField.adjoin F ({ζ₀} : Set Ω))
              (IntermediateField.adjoin F ({ζ₁} : Set Ω)) :=
              (IntermediateField.inclusion (adjoin_le_adjoin_of_pow_eq hpow)).toAlgebra
            Module.finrank (IntermediateField.adjoin F ({ζ₀} : Set Ω))
              (IntermediateField.adjoin F ({ζ₁} : Set Ω)) = p)
    {a : ℤ} (ha : Nat.Coprime a.natAbs p) :
    let E := IntermediateField.adjoin F ({ζ₀} : Set Ω)
    let L := IntermediateField.adjoin F ({ζ₁} : Set Ω)
    let z₁ : L := ⟨ζ₁, IntermediateField.mem_adjoin_simple_self F ζ₁⟩
    ((intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq hpow) (1 - z₁ ^ a) : E) : Ω) =
      1 - ζ₀ ^ a := by
  intro E L z₁
  have hle : E ≤ L := adjoin_le_adjoin_of_pow_eq hpow
  let _ : Algebra E L := (IntermediateField.inclusion hle).toAlgebra
  have hdeg' : Module.finrank E L = p := hdeg
  have _ : FiniteDimensional E L := Module.finite_of_finrank_pos (by omega)
  let z₀ : E := ⟨ζ₀, IntermediateField.mem_adjoin_simple_self F ζ₀⟩
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hζ₀ (congrArg Subtype.val h)
  have hz₁_pow : z₁ ^ p = algebraMap E L z₀ := by
    apply Subtype.ext
    simpa [z₀, z₁, RingHom.algebraMap_toAlgebra] using hpow
  have hadj_top : E⟮z₁⟯ = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hx : (x : Ω) ∈ IntermediateField.adjoin F ({ζ₁} : Set Ω) := x.2
    have hle_lift : IntermediateField.adjoin F ({ζ₁} : Set Ω) ≤
        L.lift (E⟮z₁⟯.restrictScalars F) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨z₁, IntermediateField.mem_adjoin_simple_self E z₁, rfl⟩
    have hx' := hle_lift hx
    rw [IntermediateField.mem_lift] at hx'
    exact hx'
  have hmin_deg : (minpoly E z₁).natDegree = p := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := E) z₁)
    rw [hadj_top, IntermediateField.finrank_top'] at h1
    rw [← h1, hdeg']
  have hmin : minpoly E z₁ = Polynomial.X ^ p - Polynomial.C z₀ := by
    have hae : Polynomial.aeval z₁ (Polynomial.X ^ p - Polynomial.C z₀) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hz₁_pow, sub_self]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral z₁))
      (Polynomial.monic_X_pow_sub_C z₀ hp.ne')
      (minpoly.dvd E z₁ hae)
      (by rw [Polynomial.natDegree_X_pow_sub_C, hmin_deg])).symm
  have hnorm := algebra_norm_one_sub_zpow_of_minpoly_X_pow_sub hp hmin hdeg' hz₀_ne ha
  change ((Algebra.norm E (1 - z₁ ^ a) : E) : Ω) = 1 - ζ₀ ^ a
  rw [hnorm]
  change ((1 : E) : Ω) - ((z₀ ^ a : E) : Ω) = 1 - ζ₀ ^ a
  rw [IntermediateField.coe_one]
  exact congrArg (1 - ·) (map_zpow₀ E.val z₀ a)

/-- Multi-step tower norm compatibility for integer exponents: in a compatible tower
`F_n = F⟮ζ_n⟯` (`ζ (k + 1) ^ p = ζ k`) with `IsPrimitiveRoot (ζ k) (m * p ^ k)` (`0 < m`,
`0 < p`) and degree-`p` steps above `n₀`, for all `n₀ ≤ m₀ ≤ n` and `Nat.Coprime a.natAbs p`,
`N_{F_n / F_{m₀}}(1 - ζ_n^a) = 1 - ζ_{m₀}^a`. -/
theorem norm_one_sub_zpow_cyclotomicTower {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {p m n₀ : ℕ} (hp : 0 < p) (hm : 0 < m) {ζ : ℕ → Ω}
    (hpow : ∀ k, ζ (k + 1) ^ p = ζ k)
    (hprim : ∀ k, IsPrimitiveRoot (ζ k) (m * p ^ k))
    (hdeg : ∀ k, n₀ ≤ k →
      let _ : Algebra (IntermediateField.adjoin F ({ζ k} : Set Ω))
                (IntermediateField.adjoin F ({ζ (k + 1)} : Set Ω)) :=
                (IntermediateField.inclusion (adjoin_le_adjoin_of_pow_eq (hpow k))).toAlgebra
      Module.finrank (IntermediateField.adjoin F ({ζ k} : Set Ω))
        (IntermediateField.adjoin F ({ζ (k + 1)} : Set Ω)) = p)
    {m₀ n : ℕ} (hm₀ : n₀ ≤ m₀) (hmn : m₀ ≤ n) {a : ℤ} (ha : Nat.Coprime a.natAbs p) :
    let Fm := IntermediateField.adjoin F ({ζ m₀} : Set Ω)
    let Fn := IntermediateField.adjoin F ({ζ n} : Set Ω)
    let zn : Fn := ⟨ζ n, IntermediateField.mem_adjoin_simple_self F (ζ n)⟩
    ((intermediateFieldNorm (cyclotomicTower_le hpow hmn) (1 - zn ^ a) : Fm) : Ω) =
      1 - ζ m₀ ^ a := by
  induction hmn with
  | refl =>
    dsimp only
    rw [intermediateFieldNorm_refl]
    change ((1 : IntermediateField.adjoin F ({ζ m₀} : Set Ω)) : Ω) -
      (((⟨ζ m₀, IntermediateField.mem_adjoin_simple_self F (ζ m₀)⟩ :
        IntermediateField.adjoin F ({ζ m₀} : Set Ω)) ^ a :
        IntermediateField.adjoin F ({ζ m₀} : Set Ω)) : Ω) = 1 - ζ m₀ ^ a
    rw [IntermediateField.coe_one]
    exact congrArg (1 - ·) (map_zpow₀ (IntermediateField.adjoin F ({ζ m₀} : Set Ω)).val
      ⟨ζ m₀, IntermediateField.mem_adjoin_simple_self F (ζ m₀)⟩ a)
  | @step k hmk ih =>
    have hstep := norm_one_sub_zpow_step (F := F) hp (hpow k)
      ((hprim k).ne_zero (mul_ne_zero hm.ne' (pow_ne_zero k hp.ne')))
      (hdeg k (le_trans hm₀ hmk)) ha
    have hstep_sub : intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq (F := F) (hpow k))
        (1 - (⟨ζ (k + 1), IntermediateField.mem_adjoin_simple_self F (ζ (k + 1))⟩ :
          IntermediateField.adjoin F ({ζ (k + 1)} : Set Ω)) ^ a) =
        1 - (⟨ζ k, IntermediateField.mem_adjoin_simple_self F (ζ k)⟩ :
          IntermediateField.adjoin F ({ζ k} : Set Ω)) ^ a := by
      apply Subtype.ext
      change ((intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq (F := F) (hpow k))
          (1 - (⟨ζ (k + 1), IntermediateField.mem_adjoin_simple_self F (ζ (k + 1))⟩ :
            IntermediateField.adjoin F ({ζ (k + 1)} : Set Ω)) ^ a) :
          IntermediateField.adjoin F ({ζ k} : Set Ω)) : Ω) =
        ((1 : IntermediateField.adjoin F ({ζ k} : Set Ω)) : Ω) -
          (((⟨ζ k, IntermediateField.mem_adjoin_simple_self F (ζ k)⟩ :
            IntermediateField.adjoin F ({ζ k} : Set Ω)) ^ a :
            IntermediateField.adjoin F ({ζ k} : Set Ω)) : Ω)
      rw [IntermediateField.coe_one,
        show (((⟨ζ k, IntermediateField.mem_adjoin_simple_self F (ζ k)⟩ :
          IntermediateField.adjoin F ({ζ k} : Set Ω)) ^ a :
          IntermediateField.adjoin F ({ζ k} : Set Ω)) : Ω) = ζ k ^ a from
          map_zpow₀ (IntermediateField.adjoin F ({ζ k} : Set Ω)).val _ a]
      exact hstep
    have htr := intermediateFieldNorm_trans (cyclotomicTower_le (F := F) hpow hmk)
      (adjoin_le_adjoin_of_pow_eq (F := F) (hpow k))
      (1 - (⟨ζ (k + 1), IntermediateField.mem_adjoin_simple_self F (ζ (k + 1))⟩ :
        IntermediateField.adjoin F ({ζ (k + 1)} : Set Ω)) ^ a)
    dsimp only
    rw [← htr, hstep_sub]
    exact ih

/-- Multi-step tower norm compatibility for natural-number exponents:
`N_{F_n / F_{m₀}}(1 - ζ_n^a) = 1 - ζ_{m₀}^a` for all `n₀ ≤ m₀ ≤ n` and `Nat.Coprime a p`. -/
theorem norm_one_sub_cyclotomicTower {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {p m n₀ : ℕ} (hp : 0 < p) (hm : 0 < m) {ζ : ℕ → Ω}
    (hpow : ∀ k, ζ (k + 1) ^ p = ζ k)
    (hprim : ∀ k, IsPrimitiveRoot (ζ k) (m * p ^ k))
    (hdeg : ∀ k, n₀ ≤ k →
      let _ : Algebra (IntermediateField.adjoin F ({ζ k} : Set Ω))
                (IntermediateField.adjoin F ({ζ (k + 1)} : Set Ω)) :=
                (IntermediateField.inclusion (adjoin_le_adjoin_of_pow_eq (hpow k))).toAlgebra
      Module.finrank (IntermediateField.adjoin F ({ζ k} : Set Ω))
        (IntermediateField.adjoin F ({ζ (k + 1)} : Set Ω)) = p)
    {m₀ n : ℕ} (hm₀ : n₀ ≤ m₀) (hmn : m₀ ≤ n) {a : ℕ} (ha : Nat.Coprime a p) :
    let Fm := IntermediateField.adjoin F ({ζ m₀} : Set Ω)
    let Fn := IntermediateField.adjoin F ({ζ n} : Set Ω)
    let zn : Fn := ⟨ζ n, IntermediateField.mem_adjoin_simple_self F (ζ n)⟩
    ((intermediateFieldNorm (cyclotomicTower_le hpow hmn) (1 - zn ^ a) : Fm) : Ω) =
      1 - ζ m₀ ^ a := by
  have h := norm_one_sub_zpow_cyclotomicTower (F := F) hp hm hpow hprim hdeg hm₀ hmn
    (a := (a : ℤ)) (by simpa using ha)
  simpa only [zpow_natCast] using h

/-- Over `ℚ`, adjoining a primitive `N`-th root of unity (`0 < N`) inside any
characteristic-zero field `Ω` produces an extension of degree `Nat.totient N`. -/
theorem finrank_rat_adjoin_primitiveRoot {Ω : Type*} [Field Ω] [CharZero Ω]
    {N : ℕ} (hN : 0 < N) {ζ : Ω} (hζ : IsPrimitiveRoot ζ N) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({ζ} : Set Ω)) = N.totient := by
  have _ : NeZero N := ⟨hN.ne'⟩
  have _ : IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ ({ζ} : Set Ω)) :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin N ℚ Ω _ hζ).mpr rfl
  exact IsCyclotomicExtension.finrank (IntermediateField.adjoin ℚ ({ζ} : Set Ω))
    (Polynomial.cyclotomic.irreducible_rat hN)

/-- Over `ℚ`, for any prime `p`, `m ≥ 1` with `¬ p ∣ m`, and `n ≥ 1`, a compatible step
`ζ₁ ^ p = ζ₀` from level `m * p ^ n` to `m * p ^ (n + 1)` has relative degree `p`. -/
theorem finrank_rat_cyclotomicTower_step {Ω : Type*} [Field Ω] [CharZero Ω]
    {p m n : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) (hn : 1 ≤ n)
    {ζ₀ ζ₁ : Ω} (hζ₀ : IsPrimitiveRoot ζ₀ (m * p ^ n))
    (hζ₁ : IsPrimitiveRoot ζ₁ (m * p ^ (n + 1))) (hpow : ζ₁ ^ p = ζ₀) :
    let _ : Algebra (IntermediateField.adjoin ℚ ({ζ₀} : Set Ω))
              (IntermediateField.adjoin ℚ ({ζ₁} : Set Ω)) :=
              (IntermediateField.inclusion (adjoin_le_adjoin_of_pow_eq hpow)).toAlgebra
    Module.finrank (IntermediateField.adjoin ℚ ({ζ₀} : Set Ω))
      (IntermediateField.adjoin ℚ ({ζ₁} : Set Ω)) = p := by
  set E := IntermediateField.adjoin ℚ ({ζ₀} : Set Ω)
  set L := IntermediateField.adjoin ℚ ({ζ₁} : Set Ω)
  have hle : E ≤ L := adjoin_le_adjoin_of_pow_eq hpow
  let _ : Algebra E L := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    apply Subtype.ext
    simp [RingHom.algebraMap_toAlgebra]
  have hN₀ : 0 < m * p ^ n := Nat.mul_pos hm (pow_pos hp.pos n)
  have hN₁ : 0 < m * p ^ (n + 1) := Nat.mul_pos hm (pow_pos hp.pos (n + 1))
  have hfinE : Module.finrank ℚ E = (m * p ^ n).totient :=
    finrank_rat_adjoin_primitiveRoot hN₀ hζ₀
  have hfinL : Module.finrank ℚ L = (m * p ^ (n + 1)).totient :=
    finrank_rat_adjoin_primitiveRoot hN₁ hζ₁
  have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
  have htot : (m * p ^ (n + 1)).totient = (m * p ^ n).totient * p := by
    rw [Nat.totient_mul (hcop.pow_right (n + 1)), Nat.totient_mul (hcop.pow_right n),
      Nat.totient_prime_pow hp (by omega : 0 < n + 1),
      Nat.totient_prime_pow hp (by omega : 0 < n)]
    have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  have hmul := Module.finrank_mul_finrank ℚ E L
  rw [hfinE, hfinL, htot] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hN₀) hmul

/-- Unconditional norm compatibility in the concrete `ℚ`-cyclotomic tower:
for any prime `p`, `m ≥ 1` with `¬ p ∣ m`, compatible system `ζ (k + 1) ^ p = ζ k` of
primitive `(m * p ^ k)`-th roots of unity in a characteristic-zero field `Ω`, all
`1 ≤ m₀ ≤ n`, and `Nat.Coprime a.natAbs p`,
`N_{ℚ(ζ_n)/ℚ(ζ_{m₀})}(1 - ζ_n^a) = 1 - ζ_{m₀}^a`. -/
theorem norm_one_sub_zpow_rat_cyclotomicTower {Ω : Type*} [Field Ω] [CharZero Ω]
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) {ζ : ℕ → Ω}
    (hpow : ∀ k, ζ (k + 1) ^ p = ζ k)
    (hprim : ∀ k, IsPrimitiveRoot (ζ k) (m * p ^ k))
    {m₀ n : ℕ} (hm₀ : 1 ≤ m₀) (hmn : m₀ ≤ n) {a : ℤ} (ha : Nat.Coprime a.natAbs p) :
    let Fm := IntermediateField.adjoin ℚ ({ζ m₀} : Set Ω)
    let Fn := IntermediateField.adjoin ℚ ({ζ n} : Set Ω)
    let zn : Fn := ⟨ζ n, IntermediateField.mem_adjoin_simple_self ℚ (ζ n)⟩
    ((intermediateFieldNorm (cyclotomicTower_le hpow hmn) (1 - zn ^ a) : Fm) : Ω) =
      1 - ζ m₀ ^ a :=
  norm_one_sub_zpow_cyclotomicTower (F := ℚ) hp.pos hm hpow hprim
    (fun k hk ↦ finrank_rat_cyclotomicTower_step hp hm hpm hk (hprim k) (hprim (k + 1)) (hpow k))
    hm₀ hmn ha

/-- Natural-number exponent specialization of `norm_one_sub_zpow_rat_cyclotomicTower`. -/
theorem norm_one_sub_rat_cyclotomicTower {Ω : Type*} [Field Ω] [CharZero Ω]
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) {ζ : ℕ → Ω}
    (hpow : ∀ k, ζ (k + 1) ^ p = ζ k)
    (hprim : ∀ k, IsPrimitiveRoot (ζ k) (m * p ^ k))
    {m₀ n : ℕ} (hm₀ : 1 ≤ m₀) (hmn : m₀ ≤ n) {a : ℕ} (ha : Nat.Coprime a p) :
    let Fm := IntermediateField.adjoin ℚ ({ζ m₀} : Set Ω)
    let Fn := IntermediateField.adjoin ℚ ({ζ n} : Set Ω)
    let zn : Fn := ⟨ζ n, IntermediateField.mem_adjoin_simple_self ℚ (ζ n)⟩
    ((intermediateFieldNorm (cyclotomicTower_le hpow hmn) (1 - zn ^ a) : Fm) : Ω) =
      1 - ζ m₀ ^ a := by
  have h := norm_one_sub_zpow_rat_cyclotomicTower hp hm hpm hpow hprim hm₀ hmn
    (a := (a : ℤ)) (by simpa using ha)
  simpa only [zpow_natCast] using h

/-- Existence of the canonical `p`-th root `ξ₀ ∈ F⟮ζ_m⟯` of `ζ_m` satisfying both
`ξ₀ ^ p = ζ_m` and `ξ₀ ^ m = 1` when `p` is prime, `1 < m`, and `¬ p ∣ m`. -/
theorem exists_pth_root_in_adjoin {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {p m : ℕ} (hp : p.Prime) (hm : 1 < m) (hpm : ¬ p ∣ m)
    {ζ_m : Ω} (hζm : IsPrimitiveRoot ζ_m m) :
    ∃ ξ₀ : IntermediateField.adjoin F ({ζ_m} : Set Ω),
      (ξ₀ : Ω) ^ p = ζ_m ∧ (ξ₀ : Ω) ^ m = 1 := by
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
  obtain ⟨u, hu⟩ := exists_mul_mod_eq_one_of_coprime hcop hm
  refine ⟨⟨ζ_m ^ u, pow_mem (IntermediateField.mem_adjoin_simple_self F ζ_m) u⟩, ?_, ?_⟩
  · change (ζ_m ^ u) ^ p = ζ_m
    rw [← pow_mul, mul_comm u p]
    have hdiv := Nat.div_add_mod (p * u) m
    rw [hu] at hdiv
    rw [← hdiv, pow_add, pow_one, pow_mul, hζm.pow_eq_one, one_pow, one_mul]
  · change (ζ_m ^ u) ^ m = 1
    rw [← pow_mul, mul_comm u m, pow_mul, hζm.pow_eq_one, one_pow]

/-- Over `ℚ`, for `p` prime and `1 < m` with `¬ p ∣ m`, the Euler-factor step
`ℚ(ζ_{mp}) / ℚ(ζ_m)` has relative degree `p - 1`. -/
theorem finrank_rat_cyclotomic_eulerStep {Ω : Type*} [Field Ω] [CharZero Ω]
    {p m : ℕ} (hp : p.Prime) (hm : 1 < m) (hpm : ¬ p ∣ m)
    {ζ_m ζ_mp : Ω} (hζm : IsPrimitiveRoot ζ_m m) (hζmp : IsPrimitiveRoot ζ_mp (m * p))
    (hpow : ζ_mp ^ p = ζ_m) :
    let _ : Algebra (IntermediateField.adjoin ℚ ({ζ_m} : Set Ω))
              (IntermediateField.adjoin ℚ ({ζ_mp} : Set Ω)) :=
              (IntermediateField.inclusion (adjoin_le_adjoin_of_pow_eq hpow)).toAlgebra
    Module.finrank (IntermediateField.adjoin ℚ ({ζ_m} : Set Ω))
      (IntermediateField.adjoin ℚ ({ζ_mp} : Set Ω)) = p - 1 := by
  set E := IntermediateField.adjoin ℚ ({ζ_m} : Set Ω)
  set L := IntermediateField.adjoin ℚ ({ζ_mp} : Set Ω)
  have hle : E ≤ L := adjoin_le_adjoin_of_pow_eq hpow
  let _ : Algebra E L := (IntermediateField.inclusion hle).toAlgebra
  have _ : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    apply Subtype.ext
    simp [RingHom.algebraMap_toAlgebra]
  have hm0 : 0 < m := by omega
  have hmp0 : 0 < m * p := Nat.mul_pos hm0 hp.pos
  have hfinE : Module.finrank ℚ E = m.totient := finrank_rat_adjoin_primitiveRoot hm0 hζm
  have hfinL : Module.finrank ℚ L = (m * p).totient := finrank_rat_adjoin_primitiveRoot hmp0 hζmp
  have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
  have htot : (m * p).totient = m.totient * (p - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime hp]
  have hmul := Module.finrank_mul_finrank ℚ E L
  rw [hfinE, hfinL, htot] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hm0) hmul

/-- Euler-factor norm relation for the `n = 1 → 0` step over `ℚ`:
for `p` prime, `1 < m`, `¬ p ∣ m`, `ζ_{mp}^p = ζ_m`, the canonical `p`-th root
`ξ₀ ∈ ℚ(ζ_m)` with `ξ₀^p = ζ_m` and `ξ₀^m = 1`, and any `a : ℤ` with
`Nat.Coprime a.natAbs p`,
`N_{ℚ(ζ_{mp})/ℚ(ζ_m)}(1 - ζ_{mp}^a) * (1 - ξ₀^a) = 1 - ζ_m^a`. -/
theorem norm_one_sub_zpow_rat_cyclotomic_eulerStep {Ω : Type*} [Field Ω] [CharZero Ω]
    {p m : ℕ} (hp : p.Prime) (hm : 1 < m) (hpm : ¬ p ∣ m)
    {ζ_m ζ_mp : Ω} (hζm : IsPrimitiveRoot ζ_m m) (hζmp : IsPrimitiveRoot ζ_mp (m * p))
    (hpow : ζ_mp ^ p = ζ_m)
    {ξ₀ : IntermediateField.adjoin ℚ ({ζ_m} : Set Ω)}
    (hξ₀ : (ξ₀ : Ω) ^ p = ζ_m) (hξ₀_m : (ξ₀ : Ω) ^ m = 1)
    {a : ℤ} (ha : Nat.Coprime a.natAbs p) :
    let E := IntermediateField.adjoin ℚ ({ζ_m} : Set Ω)
    let L := IntermediateField.adjoin ℚ ({ζ_mp} : Set Ω)
    let zmp : L := ⟨ζ_mp, IntermediateField.mem_adjoin_simple_self ℚ ζ_mp⟩
    ((intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq hpow) (1 - zmp ^ a) : E) : Ω) *
      (1 - (ξ₀ : Ω) ^ a) = 1 - ζ_m ^ a := by
  intro E L zmp
  have hle : E ≤ L := adjoin_le_adjoin_of_pow_eq hpow
  let _ : Algebra E L := (IntermediateField.inclusion hle).toAlgebra
  have hdeg : Module.finrank E L = p - 1 :=
    finrank_rat_cyclotomic_eulerStep hp hm hpm hζm hζmp hpow
  have hp2 : 2 ≤ p := hp.two_le
  have hfd : FiniteDimensional E L := Module.finite_of_finrank_pos (by omega)
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0
    have h0' : (ξ₀ : Ω) = 0 := congrArg Subtype.val h0
    rw [h0', zero_pow hp.ne_zero] at hξ₀
    exact hζm.ne_zero (by omega) hξ₀.symm
  let ω : L := zmp / algebraMap E L ξ₀
  have hω_pow : ω ^ p = 1 := by
    apply Subtype.ext
    change (ζ_mp / (ξ₀ : Ω)) ^ p = 1
    rw [div_pow, hpow, hξ₀, div_self (hζm.ne_zero (by omega))]
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    have h1' : ζ_mp = (ξ₀ : Ω) := by
      have hsub : ζ_mp / (ξ₀ : Ω) = 1 := congrArg Subtype.val h1
      exact (div_eq_one_iff_eq (fun h ↦ hξ₀_ne (Subtype.ext h))).mp hsub
    have hpow_m : ζ_mp ^ m = 1 := by rw [h1', hξ₀_m]
    have hdvd := hζmp.dvd_of_pow_eq_one m hpow_m
    have hle_m : m * p ≤ m := Nat.le_of_dvd (by omega) hdvd
    nlinarith
  have hω_prim : IsPrimitiveRoot ω p := by
    refine IsPrimitiveRoot.mk_of_lt ω hp.pos hω_pow fun l hl0 hlt hl1 ↦ ?_
    have hdvd : orderOf ω ∣ p := orderOf_dvd_of_pow_eq_one hω_pow
    rcases (Nat.dvd_prime hp).mp hdvd with hord1 | hordp
    · exact hω_ne_one (orderOf_eq_one_iff.mp hord1)
    · have hl_dvd : p ∣ l := hordp ▸ orderOf_dvd_of_pow_eq_one hl1
      exact absurd (Nat.le_of_dvd hl0 hl_dvd) (not_le_of_gt hlt)
  have hωa_prim : IsPrimitiveRoot (ω ^ a) p := by
    have hgcd : a.gcd p = 1 := by
      simpa [Int.gcd] using ha
    exact hω_prim.zpow_of_gcd_eq_one a hgcd
  have hωa_sum : ∑ j ∈ Finset.range p, (ω ^ a) ^ j = 0 :=
    hωa_prim.geom_sum_eq_zero hp.one_lt
  have hω_in_adjoin : ω ∈ E⟮ω ^ a⟯ := by
    obtain ⟨u, hu⟩ := exists_mul_mod_eq_one_of_coprime ha hp.one_lt
    have hdiv := Nat.div_add_mod (a.natAbs * u) p
    rw [hu] at hdiv
    rcases Int.natAbs_eq a with hpos | hneg
    · have hpow_u : (ω ^ a) ^ u = ω := by
        rw [hpos, zpow_natCast, ← pow_mul, ← hdiv, pow_add, pow_one, pow_mul, hω_pow, one_pow,
          one_mul]
      have hmem := pow_mem (IntermediateField.mem_adjoin_simple_self E (ω ^ a)) u
      rwa [hpow_u] at hmem
    · have ha_eq : a = -(a.natAbs : ℤ) := by omega
      have hpow_u : ((ω ^ a)⁻¹) ^ u = ω := by
        rw [ha_eq, zpow_neg, zpow_natCast, inv_inv, ← pow_mul, ← hdiv, pow_add, pow_one, pow_mul,
          hω_pow, one_pow, one_mul]
      have hmem := pow_mem (inv_mem (IntermediateField.mem_adjoin_simple_self E (ω ^ a))) u
      rwa [hpow_u] at hmem
  have hadj_top : E⟮ω ^ a⟯ = ⊤ := by
    apply le_antisymm le_top
    intro x _
    have hx : (x : Ω) ∈ IntermediateField.adjoin ℚ ({ζ_mp} : Set Ω) := x.2
    have hzmp_mem : zmp ∈ E⟮ω ^ a⟯ := by
      have hz : zmp = algebraMap E L ξ₀ * ω := by
        have hξ' : algebraMap E L ξ₀ ≠ 0 := by simp [hξ₀_ne]
        dsimp only [ω]
        exact (mul_div_cancel₀ zmp hξ').symm
      rw [hz]
      exact mul_mem (IntermediateField.algebraMap_mem _ ξ₀) hω_in_adjoin
    have hle_lift : IntermediateField.adjoin ℚ ({ζ_mp} : Set Ω) ≤
        L.lift (E⟮ω ^ a⟯.restrictScalars ℚ) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨zmp, hzmp_mem, rfl⟩
    have hx' := hle_lift hx
    rw [IntermediateField.mem_lift] at hx'
    exact hx'
  have hmin_ωa : minpoly E (ω ^ a) = ∑ j ∈ Finset.range p, Polynomial.X ^ j := by
    have hdeg_min : (minpoly E (ω ^ a)).natDegree = p - 1 := by
      have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := E) (ω ^ a))
      rw [hadj_top, IntermediateField.finrank_top'] at h1
      rw [← h1, hdeg]
    set Q : E[X] := ∑ j ∈ Finset.range p, Polynomial.X ^ j
    have hQ_aeval : Polynomial.aeval (ω ^ a) Q = 0 := by
      simpa [Q, map_sum, map_pow, Polynomial.aeval_X] using hωa_sum
    have hQ_split : Q = Polynomial.X ^ (p - 1) + ∑ j ∈ Finset.range (p - 1), Polynomial.X ^ j := by
      have hp1 : p = (p - 1) + 1 := by omega
      dsimp only [Q]
      conv_lhs => rw [hp1]
      rw [Finset.sum_range_succ, add_comm]
    have htail : (∑ j ∈ Finset.range (p - 1), (Polynomial.X : E[X]) ^ j).degree <
        ((p - 1 : ℕ) : WithBot ℕ) := by
      refine degree_sum_lt (Finset.range (p - 1)) _ fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hj
    have hQ_monic : Q.Monic := by
      rw [hQ_split]
      exact (Polynomial.monic_X_pow (p - 1)).add_of_left (by simpa using htail)
    have hQ_natDeg : Q.natDegree = p - 1 := by
      have hQ_deg : Q.degree = ((p - 1 : ℕ) : WithBot ℕ) := by
        rw [hQ_split, Polynomial.degree_add_eq_left_of_degree_lt (by simpa using htail),
          Polynomial.degree_X_pow]
      exact Polynomial.natDegree_eq_of_degree_eq_some hQ_deg
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral (ω ^ a))) hQ_monic
      (minpoly.dvd E (ω ^ a) hQ_aeval) (hQ_natDeg.symm ▸ hdeg_min.ge)).symm
  have hzmp_eq : zmp ^ a = algebraMap E L (ξ₀ ^ a) * ω ^ a := by
    have hz : zmp = algebraMap E L ξ₀ * ω := by
      have hξ' : algebraMap E L ξ₀ ≠ 0 := by simp [hξ₀_ne]
      dsimp only [ω]
      exact (mul_div_cancel₀ zmp hξ').symm
    rw [hz, mul_zpow, map_zpow₀]
  have hnorm := algebra_norm_one_sub_mul_of_minpoly_geom_sum hp2 hmin_ωa hdeg
    (zpow_ne_zero a hξ₀_ne)
  have hnorm_coe := congrArg (Subtype.val : E → Ω) hnorm
  change ((Algebra.norm E (1 - zmp ^ a) : E) : Ω) * (1 - (ξ₀ : Ω) ^ a) = 1 - ζ_m ^ a
  rw [hzmp_eq]
  have hpow_zpow : ((ξ₀ : Ω) ^ a) ^ p = ζ_m ^ a := by
    rw [← zpow_natCast ((ξ₀ : Ω) ^ a) p, ← zpow_mul, mul_comm a (p : ℤ), zpow_mul,
      zpow_natCast, hξ₀]
  have hcoe_zpow : ((ξ₀ ^ a : E) : Ω) = (ξ₀ : Ω) ^ a := map_zpow₀ E.val ξ₀ a
  simpa [hcoe_zpow, hpow_zpow] using hnorm_coe

/-- Natural-number exponent specialization of `norm_one_sub_zpow_rat_cyclotomic_eulerStep`. -/
theorem norm_one_sub_rat_cyclotomic_eulerStep {Ω : Type*} [Field Ω] [CharZero Ω]
    {p m : ℕ} (hp : p.Prime) (hm : 1 < m) (hpm : ¬ p ∣ m)
    {ζ_m ζ_mp : Ω} (hζm : IsPrimitiveRoot ζ_m m) (hζmp : IsPrimitiveRoot ζ_mp (m * p))
    (hpow : ζ_mp ^ p = ζ_m)
    {ξ₀ : IntermediateField.adjoin ℚ ({ζ_m} : Set Ω)}
    (hξ₀ : (ξ₀ : Ω) ^ p = ζ_m) (hξ₀_m : (ξ₀ : Ω) ^ m = 1)
    {a : ℕ} (ha : Nat.Coprime a p) :
    let E := IntermediateField.adjoin ℚ ({ζ_m} : Set Ω)
    let L := IntermediateField.adjoin ℚ ({ζ_mp} : Set Ω)
    let zmp : L := ⟨ζ_mp, IntermediateField.mem_adjoin_simple_self ℚ ζ_mp⟩
    ((intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq hpow) (1 - zmp ^ a) : E) : Ω) *
      (1 - (ξ₀ : Ω) ^ a) = 1 - ζ_m ^ a := by
  have h := norm_one_sub_zpow_rat_cyclotomic_eulerStep hp hm hpm hζm hζmp hpow hξ₀ hξ₀_m
    (a := (a : ℤ)) (by simpa using ha)
  simpa only [zpow_natCast] using h

/-! ### Section 4: Genuine $S_p$-Units, Quotient Units, and Composite Global Units -/

/-- Prime-power divisibility: in any integral domain `R` (in particular `𝓞 K`), if `ζ` is a
primitive `p ^ n`-th root of unity (`p` prime, `1 ≤ n`) and `Nat.Coprime a p`, then
`(1 - ζ ^ a) ∣ (p : R)`. -/
theorem one_sub_pow_dvd_prime {R : Type*} [CommRing R] [IsDomain R]
    {p n a : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : R} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) :
    (1 - ζ ^ a) ∣ (p : R) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have hζa : IsPrimitiveRoot (ζ ^ a) (p ^ n) := hζ.pow_of_coprime a (ha.pow_right n)
  have hpos : 0 < p ^ n := pow_pos hp.pos n
  have hroot : (Polynomial.cyclotomic (p ^ n) R).IsRoot (ζ ^ a) :=
    hζa.isRoot_cyclotomic hpos
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have heval := congrArg (Polynomial.eval (1 : R)) hQ
  have hne : n = (n - 1) + 1 := by omega
  rw [hne, Polynomial.eval_one_cyclotomic_prime_pow (n - 1)] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at heval
  exact ⟨Polynomial.eval 1 Q, heval⟩

/-- `1 - ζ ^ a` maps to a unit in `Localization.Away (p : 𝓞 K)` for a primitive `p ^ n`-th
root of unity `ζ : 𝓞 K` (`p` prime, `1 ≤ n`, `Nat.Coprime a p`). -/
theorem isUnit_algebraMap_one_sub_pow_away_prime {K : Type*} [Field K]
    {p n a : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) :
    IsUnit (algebraMap (𝓞 K) (Localization.Away (p : 𝓞 K)) (1 - ζ ^ a)) := by
  have hdvd : algebraMap (𝓞 K) (Localization.Away (p : 𝓞 K)) (1 - ζ ^ a) ∣
      algebraMap (𝓞 K) (Localization.Away (p : 𝓞 K)) (p : 𝓞 K) :=
    map_dvd _ (one_sub_pow_dvd_prime hp hn hζ ha)
  exact isUnit_of_dvd_unit hdvd (IsLocalization.Away.algebraMap_isUnit (p : 𝓞 K))

/-- The genuine $S_p$-unit in `(Localization.Away (p : 𝓞 K))ˣ` represented by `1 - ζ ^ a`
for a primitive `p ^ n`-th root of unity `ζ : 𝓞 K` (`p` prime, `1 ≤ n`, `Nat.Coprime a p`). -/
noncomputable def circularSpUnit {K : Type*} [Field K]
    {p n a : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) : (Localization.Away (p : 𝓞 K))ˣ :=
  (isUnit_algebraMap_one_sub_pow_away_prime hp hn hζ ha).unit

/-- Coercion of `circularSpUnit` back to `Localization.Away (p : 𝓞 K)`. -/
@[simp]
theorem coe_circularSpUnit {K : Type*} [Field K]
    {p n a : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) :
    (circularSpUnit hp hn hζ ha : Localization.Away (p : 𝓞 K)) =
      algebraMap (𝓞 K) (Localization.Away (p : 𝓞 K)) (1 - ζ ^ a) :=
  (isUnit_algebraMap_one_sub_pow_away_prime hp hn hζ ha).unit_spec

/-- Non-vanishing of `1 - (ζ : K) ^ a` in `K` for a primitive `p ^ n`-th root `ζ : 𝓞 K`. -/
theorem one_sub_coe_pow_ne_zero {K : Type*} [Field K] [NumberField K]
    {p n a : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) :
    1 - (ζ : K) ^ a ≠ 0 := by
  have hζa : IsPrimitiveRoot (ζ ^ a) (p ^ n) := hζ.pow_of_coprime a (ha.pow_right n)
  have hgt : 1 < p ^ n := one_lt_pow₀ hp.one_lt (by omega)
  have hne : (1 : 𝓞 K) - ζ ^ a ≠ 0 := sub_ne_zero.mpr (hζa.ne_one hgt).symm
  intro h0
  apply hne
  apply IsFractionRing.injective (𝓞 K) K
  simpa [map_sub, map_one, map_pow, NumberField.RingOfIntegers.coe_eq_algebraMap] using h0

/-- The genuine field unit `1 - (ζ : K) ^ a` in `Kˣ`. -/
noncomputable def circularFieldUnit {K : Type*} [Field K] [NumberField K]
    {p n a : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) : Kˣ :=
  Units.mk0 (1 - (ζ : K) ^ a) (one_sub_coe_pow_ne_zero hp hn hζ ha)

/-- Coercion of `circularFieldUnit` back to `K`. -/
@[simp]
theorem coe_circularFieldUnit {K : Type*} [Field K] [NumberField K]
    {p n a : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) :
    (circularFieldUnit hp hn hζ ha : K) = 1 - (ζ : K) ^ a := by
  unfold circularFieldUnit
  rfl

private lemma one_sub_pow_dvd_one_sub_pow {R : Type*} [CommRing R]
    {N a b : ℕ} (hN : 1 < N) {ζ : R} (hζ : IsPrimitiveRoot ζ N)
    (hb : Nat.Coprime b N) :
    (1 - ζ ^ b) ∣ (1 - ζ ^ a) := by
  obtain ⟨u, hu⟩ := exists_mul_mod_eq_one_of_coprime hb hN
  have hdiv := Nat.div_add_mod (b * u) N
  rw [hu] at hdiv
  have hζ_eq : (ζ ^ b) ^ u = ζ := by
    rw [← pow_mul, ← hdiv, pow_add, pow_one, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hζa : ζ ^ a = (ζ ^ b) ^ (u * a) := by
    rw [pow_mul, hζ_eq]
  rw [hζa]
  have hd := sub_one_dvd_pow_sub_one (ζ ^ b) (u * a)
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  linear_combination -hc

/-- For `Nat.Coprime a p` and `Nat.Coprime b p`, the circular quotient
`(1 - ζ ^ a) / (1 - ζ ^ b)` is a genuine global unit in `(𝓞 K)ˣ`. -/
noncomputable def circularQuotientUnit {K : Type*} [Field K]
    {p n a b : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) (hb : Nat.Coprime b p) : (𝓞 K)ˣ := by
  have hgt : 1 < p ^ n := one_lt_pow₀ hp.one_lt (by omega)
  have h1 : (1 - ζ ^ b) ∣ (1 - ζ ^ a) :=
    one_sub_pow_dvd_one_sub_pow hgt hζ (hb.pow_right n)
  have h2 : (1 - ζ ^ a) ∣ (1 - ζ ^ b) :=
    one_sub_pow_dvd_one_sub_pow hgt hζ (ha.pow_right n)
  let u₁ : 𝓞 K := h1.choose
  let u₂ : 𝓞 K := h2.choose
  have hu₁ : 1 - ζ ^ a = (1 - ζ ^ b) * u₁ := h1.choose_spec
  have hu₂ : 1 - ζ ^ b = (1 - ζ ^ a) * u₂ := h2.choose_spec
  have hne : 1 - ζ ^ b ≠ 0 := by
    have hζb : IsPrimitiveRoot (ζ ^ b) (p ^ n) := hζ.pow_of_coprime b (hb.pow_right n)
    exact sub_ne_zero.mpr (hζb.ne_one hgt).symm
  have hmul : u₁ * u₂ = 1 := by
    apply mul_left_cancel₀ hne
    rw [← mul_assoc, ← hu₁, ← hu₂, mul_one]
  exact ⟨u₁, u₂, hmul, mul_comm u₁ u₂ ▸ hmul⟩

/-- Multiplicative defining property of `circularQuotientUnit` in `𝓞 K`. -/
theorem one_sub_pow_mul_circularQuotientUnit {K : Type*} [Field K]
    {p n a b : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) (hb : Nat.Coprime b p) :
    (1 - ζ ^ b) * (circularQuotientUnit hp hn hζ ha hb : 𝓞 K) = 1 - ζ ^ a := by
  dsimp only [circularQuotientUnit]
  exact (one_sub_pow_dvd_one_sub_pow (one_lt_pow₀ hp.one_lt (by omega)) hζ
    (hb.pow_right n)).choose_spec.symm

/-- Value of `circularQuotientUnit` in `K`: it lifts `(1 - (ζ : K) ^ a) / (1 - (ζ : K) ^ b)`. -/
theorem coe_circularQuotientUnit {K : Type*} [Field K] [NumberField K]
    {p n a b : ℕ} (hp : p.Prime) (hn : 1 ≤ n) {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (ha : Nat.Coprime a p) (hb : Nat.Coprime b p) :
    ((circularQuotientUnit hp hn hζ ha hb : 𝓞 K) : K) =
      (1 - (ζ : K) ^ a) / (1 - (ζ : K) ^ b) := by
  have hne : 1 - (ζ : K) ^ b ≠ 0 := one_sub_coe_pow_ne_zero hp hn hζ hb
  rw [eq_div_iff hne]
  have h := congrArg (algebraMap (𝓞 K) K)
    (one_sub_pow_mul_circularQuotientUnit hp hn hζ ha hb)
  simpa [mul_comm, NumberField.RingOfIntegers.coe_eq_algebraMap] using h

/-- Composite-conductor global unit theorem: in any integral domain `R` (in particular `𝓞 K`),
if `N = m * p ^ n` with `p` prime, `1 < m`, `¬ p ∣ m`, `1 ≤ n`, `IsPrimitiveRoot ζ N`, and
`Nat.Coprime a N`, then `1 - ζ ^ a` is a unit in `R`. -/
theorem isUnit_one_sub_pow_of_composite {R : Type*} [CommRing R] [IsDomain R]
    {p m n a : ℕ} (hp : p.Prime) (hm : 1 < m) (hpm : ¬ p ∣ m) (hn : 1 ≤ n)
    {ζ : R} (hζ : IsPrimitiveRoot ζ (m * p ^ n)) (ha : Nat.Coprime a (m * p ^ n)) :
    IsUnit (1 - ζ ^ a) := by
  have hN_pos : 0 < m * p ^ n := Nat.mul_pos (by omega) (pow_pos hp.pos n)
  have hζa : IsPrimitiveRoot (ζ ^ a) (m * p ^ n) := hζ.pow_of_coprime a ha
  have hnot_pp : ∀ {q : ℕ}, q.Prime → ∀ k : ℕ, q ^ k ≠ m * p ^ n := by
    intro q hq k hqk
    have hp_dvd : p ∣ q ^ k := by
      rw [hqk]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp_dvd)
    subst hpq
    have hm_dvd : m ∣ p ^ k := by
      rw [hqk]
      exact dvd_mul_right m (p ^ n)
    set r := m.minFac
    have hr_prime : r.Prime := Nat.minFac_prime (by omega)
    have hr_dvd_m : r ∣ m := Nat.minFac_dvd m
    have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr_prime hp).mp
      (hr_prime.dvd_of_dvd_pow (dvd_trans hr_dvd_m hm_dvd))
    exact hpm (hrp ▸ hr_dvd_m)
  have hroot : (Polynomial.cyclotomic (m * p ^ n) R).IsRoot (ζ ^ a) :=
    hζa.isRoot_cyclotomic hN_pos
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have heval := congrArg (Polynomial.eval (1 : R)) hQ
  rw [Polynomial.eval_one_cyclotomic_not_prime_pow hnot_pp] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at heval
  exact isUnit_of_dvd_one ⟨Polynomial.eval 1 Q, heval⟩

/-- The genuine global unit `1 - ζ ^ a ∈ (𝓞 K)ˣ` for a composite conductor `m * p ^ n`
(`p` prime, `1 < m`, `¬ p ∣ m`, `1 ≤ n`, `Nat.Coprime a (m * p ^ n)`). -/
noncomputable def circularGlobalUnit {K : Type*} [Field K]
    {p m n a : ℕ} (hp : p.Prime) (hm : 1 < m) (hpm : ¬ p ∣ m) (hn : 1 ≤ n)
    {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (m * p ^ n)) (ha : Nat.Coprime a (m * p ^ n)) : (𝓞 K)ˣ :=
  (isUnit_one_sub_pow_of_composite hp hm hpm hn hζ ha).unit

/-- Coercion of `circularGlobalUnit` back to `𝓞 K`. -/
@[simp]
theorem coe_circularGlobalUnit {K : Type*} [Field K]
    {p m n a : ℕ} (hp : p.Prime) (hm : 1 < m) (hpm : ¬ p ∣ m) (hn : 1 ≤ n)
    {ζ : 𝓞 K} (hζ : IsPrimitiveRoot ζ (m * p ^ n)) (ha : Nat.Coprime a (m * p ^ n)) :
    (circularGlobalUnit hp hm hpm hn hζ ha : 𝓞 K) = 1 - ζ ^ a :=
  (isUnit_one_sub_pow_of_composite hp hm hpm hn hζ ha).unit_spec

/-! ### Section 5: Symmetrized Real Cyclotomic Units -/

/-- The symmetrized real cyclotomic unit `u_a^+ = (1 - ζ ^ a) * (1 - ζ ^ (-a))` for an
element `ζ` of a field `K` and integer exponent `a : ℤ`. -/
def realCyclotomicUnit {K : Type*} [Field K] (ζ : K) (a : ℤ) : K :=
  (1 - ζ ^ a) * (1 - ζ ^ (-a))

/-- Unfolding lemma for `realCyclotomicUnit`. -/
@[simp]
theorem realCyclotomicUnit_apply {K : Type*} [Field K] (ζ : K) (a : ℤ) :
    realCyclotomicUnit ζ a = (1 - ζ ^ a) * (1 - ζ ^ (-a)) := by
  unfold realCyclotomicUnit
  rfl

/-- Conjugation invariance in the exponent: `realCyclotomicUnit ζ (-a) = realCyclotomicUnit ζ a`.
-/
theorem realCyclotomicUnit_neg {K : Type*} [Field K] (ζ : K) (a : ℤ) :
    realCyclotomicUnit ζ (-a) = realCyclotomicUnit ζ a := by
  simp only [realCyclotomicUnit_apply, neg_neg, mul_comm]

/-- Conjugation invariance in the root: `realCyclotomicUnit ζ⁻¹ a = realCyclotomicUnit ζ a`. -/
theorem realCyclotomicUnit_inv {K : Type*} [Field K] (ζ : K) (a : ℤ) :
    realCyclotomicUnit ζ⁻¹ a = realCyclotomicUnit ζ a := by
  simp only [realCyclotomicUnit_apply, inv_zpow, zpow_neg, inv_inv, mul_comm]

/-- Relation between the symmetrized real cyclotomic unit and the square of `1 - ζ ^ a`:
for `ζ ≠ 0`, `realCyclotomicUnit ζ a = -(ζ ^ (-a)) * (1 - ζ ^ a) ^ 2`. -/
theorem realCyclotomicUnit_eq_neg_zpow_mul_sq {K : Type*} [Field K]
    {ζ : K} (hζ : ζ ≠ 0) (a : ℤ) :
    realCyclotomicUnit ζ a = -(ζ ^ (-a)) * (1 - ζ ^ a) ^ 2 := by
  rw [realCyclotomicUnit_apply, one_sub_zpow_neg_eq hζ a]
  ring

/-- Exact norm compatibility of `realCyclotomicUnit` in a degree-`p` radical step
(works for both odd `p` and `p = 2`). -/
theorem algebra_norm_realCyclotomicUnit_of_minpoly_X_pow_sub {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {p : ℕ} (hp : 0 < p) {ζ : L} {ξ : E}
    (hmin : minpoly E ζ = Polynomial.X ^ p - Polynomial.C ξ)
    (hdeg : Module.finrank E L = p) (hξ : ξ ≠ 0) {a : ℤ} (ha : Nat.Coprime a.natAbs p) :
    Algebra.norm E (realCyclotomicUnit ζ a) = realCyclotomicUnit ξ a := by
  have hneg : Nat.Coprime (-a).natAbs p := by simpa using ha
  rw [realCyclotomicUnit_apply, realCyclotomicUnit_apply, map_mul,
    algebra_norm_one_sub_zpow_of_minpoly_X_pow_sub hp hmin hdeg hξ ha,
    algebra_norm_one_sub_zpow_of_minpoly_X_pow_sub hp hmin hdeg hξ hneg]

/-- Exact multi-step tower norm compatibility of `realCyclotomicUnit` over `ℚ`:
for `p` prime, `m ≥ 1`, `¬ p ∣ m`, `1 ≤ m₀ ≤ n`, and `Nat.Coprime a.natAbs p`,
`N_{ℚ(ζ_n)/ℚ(ζ_{m₀})}(realCyclotomicUnit ζ_n a) = realCyclotomicUnit ζ_{m₀} a`. -/
theorem norm_realCyclotomicUnit_rat_cyclotomicTower {Ω : Type*} [Field Ω] [CharZero Ω]
    {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) {ζ : ℕ → Ω}
    (hpow : ∀ k, ζ (k + 1) ^ p = ζ k)
    (hprim : ∀ k, IsPrimitiveRoot (ζ k) (m * p ^ k))
    {m₀ n : ℕ} (hm₀ : 1 ≤ m₀) (hmn : m₀ ≤ n) {a : ℤ} (ha : Nat.Coprime a.natAbs p) :
    let Fm := IntermediateField.adjoin ℚ ({ζ m₀} : Set Ω)
    let Fn := IntermediateField.adjoin ℚ ({ζ n} : Set Ω)
    let zn : Fn := ⟨ζ n, IntermediateField.mem_adjoin_simple_self ℚ (ζ n)⟩
    ((intermediateFieldNorm (cyclotomicTower_le hpow hmn) (realCyclotomicUnit zn a) : Fm) : Ω) =
      realCyclotomicUnit (ζ m₀) a := by
  intro Fm Fn zn
  have hneg : Nat.Coprime (-a).natAbs p := by simpa using ha
  have h1 := norm_one_sub_zpow_rat_cyclotomicTower hp hm hpm hpow hprim hm₀ hmn ha
  have h2 := norm_one_sub_zpow_rat_cyclotomicTower hp hm hpm hpow hprim hm₀ hmn hneg
  rw [realCyclotomicUnit_apply, map_mul, IntermediateField.coe_mul, h1, h2,
    realCyclotomicUnit_apply]

/-- Euler-factor norm relation for `realCyclotomicUnit` at `n = 1 → 0` over `ℚ`. -/
theorem norm_realCyclotomicUnit_rat_cyclotomic_eulerStep {Ω : Type*} [Field Ω] [CharZero Ω]
    {p m : ℕ} (hp : p.Prime) (hm : 1 < m) (hpm : ¬ p ∣ m)
    {ζ_m ζ_mp : Ω} (hζm : IsPrimitiveRoot ζ_m m) (hζmp : IsPrimitiveRoot ζ_mp (m * p))
    (hpow : ζ_mp ^ p = ζ_m)
    {ξ₀ : IntermediateField.adjoin ℚ ({ζ_m} : Set Ω)}
    (hξ₀ : (ξ₀ : Ω) ^ p = ζ_m) (hξ₀_m : (ξ₀ : Ω) ^ m = 1)
    {a : ℤ} (ha : Nat.Coprime a.natAbs p) :
    let E := IntermediateField.adjoin ℚ ({ζ_m} : Set Ω)
    let L := IntermediateField.adjoin ℚ ({ζ_mp} : Set Ω)
    let zmp : L := ⟨ζ_mp, IntermediateField.mem_adjoin_simple_self ℚ ζ_mp⟩
    ((intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq hpow)
        (realCyclotomicUnit zmp a) : E) : Ω) *
      realCyclotomicUnit (ξ₀ : Ω) a = realCyclotomicUnit ζ_m a := by
  intro E L zmp
  have hneg : Nat.Coprime (-a).natAbs p := by simpa using ha
  have h1 := norm_one_sub_zpow_rat_cyclotomic_eulerStep hp hm hpm hζm hζmp hpow hξ₀ hξ₀_m ha
  have h2 := norm_one_sub_zpow_rat_cyclotomic_eulerStep hp hm hpm hζm hζmp hpow hξ₀ hξ₀_m hneg
  rw [realCyclotomicUnit_apply, map_mul, IntermediateField.coe_mul,
    realCyclotomicUnit_apply, realCyclotomicUnit_apply]
  calc
    (((intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq hpow) (1 - zmp ^ a) : E) : Ω) *
        ((intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq hpow) (1 - zmp ^ (-a)) : E) : Ω)) *
      ((1 - (ξ₀ : Ω) ^ a) * (1 - (ξ₀ : Ω) ^ (-a)))
        = (((intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq hpow) (1 - zmp ^ a) : E) : Ω) *
            (1 - (ξ₀ : Ω) ^ a)) *
          (((intermediateFieldNorm (adjoin_le_adjoin_of_pow_eq hpow) (1 - zmp ^ (-a)) : E) : Ω) *
            (1 - (ξ₀ : Ω) ^ (-a))) := by ring
    _ = (1 - ζ_m ^ a) * (1 - ζ_m ^ (-a)) := by rw [h1, h2]

/-! ### Section 6: Concrete Non-Vacuity and Sanity Witnesses -/

private lemma exists_primitiveRoot_ringOfIntegers (N : ℕ) (hN : 0 < N) :
    ∃ ζ : 𝓞 (CyclotomicField N ℚ), IsPrimitiveRoot ζ N := by
  have _ : NeZero N := ⟨hN.ne'⟩
  have _ : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  let z : CyclotomicField N ℚ := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)
  have hz : IsPrimitiveRoot z N := IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)
  have hint : IsIntegral ℤ z := hz.isIntegral hN
  refine ⟨⟨z, hint⟩, ?_⟩
  exact hz.of_map_of_injective
    (IsFractionRing.injective (𝓞 (CyclotomicField N ℚ)) (CyclotomicField N ℚ))

/-- Concrete non-vacuity witness for `p = 5`: `1 - ζ_5` is a genuine $S_5$-unit in
`Localization.Away (5 : 𝓞 (CyclotomicField 5 ℚ))` and a genuine field unit. -/
theorem witness_prime_five_spUnit :
    ∃ (ζ : 𝓞 (CyclotomicField 5 ℚ)) (u : (Localization.Away (5 : 𝓞 (CyclotomicField 5 ℚ)))ˣ)
      (v : (CyclotomicField 5 ℚ)ˣ),
      IsPrimitiveRoot ζ 5 ∧
      (u : Localization.Away (5 : 𝓞 (CyclotomicField 5 ℚ))) =
        algebraMap (𝓞 (CyclotomicField 5 ℚ)) _ (1 - ζ) ∧
      (v : CyclotomicField 5 ℚ) = 1 - (ζ : CyclotomicField 5 ℚ) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_ringOfIntegers 5 (by decide)
  have hζ' : IsPrimitiveRoot ζ (5 ^ 1) := by simpa using hζ
  refine ⟨ζ, circularSpUnit (by decide) (le_refl 1) hζ' (by decide : Nat.Coprime 1 5),
    circularFieldUnit (by decide) (le_refl 1) hζ' (by decide : Nat.Coprime 1 5), hζ, ?_, ?_⟩
  · simp [coe_circularSpUnit]
  · simp [coe_circularFieldUnit]

/-- Concrete non-vacuity witness for `p = 7`: `1 - ζ_7` is a genuine $S_7$-unit and
`(1 - ζ_7 ^ 2) / (1 - ζ_7)` lifts to a genuine global unit in `(𝓞 (CyclotomicField 7 ℚ))ˣ`. -/
theorem witness_prime_seven_spUnit_and_quotient :
    ∃ (ζ : 𝓞 (CyclotomicField 7 ℚ)) (u : (Localization.Away (7 : 𝓞 (CyclotomicField 7 ℚ)))ˣ)
      (w : (𝓞 (CyclotomicField 7 ℚ))ˣ),
      IsPrimitiveRoot ζ 7 ∧
      (u : Localization.Away (7 : 𝓞 (CyclotomicField 7 ℚ))) =
        algebraMap (𝓞 (CyclotomicField 7 ℚ)) _ (1 - ζ) ∧
      ((w : 𝓞 (CyclotomicField 7 ℚ)) : CyclotomicField 7 ℚ) =
        (1 - (ζ : CyclotomicField 7 ℚ) ^ 2) / (1 - (ζ : CyclotomicField 7 ℚ)) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_ringOfIntegers 7 (by decide)
  have hζ' : IsPrimitiveRoot ζ (7 ^ 1) := by simpa using hζ
  refine ⟨ζ, circularSpUnit (by decide) (le_refl 1) hζ' (by decide : Nat.Coprime 1 7),
    circularQuotientUnit (by decide) (le_refl 1) hζ'
      (by decide : Nat.Coprime 2 7) (by decide : Nat.Coprime 1 7), hζ, ?_, ?_⟩
  · simp [coe_circularSpUnit]
  · simpa using coe_circularQuotientUnit (by decide) (le_refl 1) hζ'
      (by decide : Nat.Coprime 2 7) (by decide : Nat.Coprime 1 7)

/-- Concrete non-vacuity witness for `p = 2` (`N = 4 = 2 ^ 2`): `1 - ζ_4` divides `2` in
`𝓞 (CyclotomicField 4 ℚ)` and yields a genuine $S_2$-unit. -/
theorem witness_prime_two_spUnit :
    ∃ (ζ : 𝓞 (CyclotomicField 4 ℚ)) (u : (Localization.Away (2 : 𝓞 (CyclotomicField 4 ℚ)))ˣ),
      IsPrimitiveRoot ζ 4 ∧ (1 - ζ) ∣ (2 : 𝓞 (CyclotomicField 4 ℚ)) ∧
      (u : Localization.Away (2 : 𝓞 (CyclotomicField 4 ℚ))) =
        algebraMap (𝓞 (CyclotomicField 4 ℚ)) _ (1 - ζ) := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_ringOfIntegers 4 (by decide)
  have hζ' : IsPrimitiveRoot ζ (2 ^ 2) := by simpa using hζ
  refine ⟨ζ, circularSpUnit (by decide) (by decide : 1 ≤ 2) hζ' (by decide : Nat.Coprime 1 2),
    hζ, ?_, ?_⟩
  · simpa using one_sub_pow_dvd_prime (by decide) (by decide : 1 ≤ 2) hζ'
      (by decide : Nat.Coprime 1 2)
  · simp [coe_circularSpUnit]

private lemma witness_norm_compat_prime_sq (p : ℕ) (hp : p.Prime) :
    ∃ (ζ₁ ζ₂ : CyclotomicField (p ^ 2) ℚ) (hpow : ζ₂ ^ p = ζ₁),
      IsPrimitiveRoot ζ₁ p ∧ IsPrimitiveRoot ζ₂ (p ^ 2) ∧
      ((intermediateFieldNorm (F := ℚ) (adjoin_le_adjoin_of_pow_eq hpow)
        (1 - (⟨ζ₂, IntermediateField.mem_adjoin_simple_self ℚ ζ₂⟩ :
          IntermediateField.adjoin ℚ ({ζ₂} : Set (CyclotomicField (p ^ 2) ℚ)))) :
        IntermediateField.adjoin ℚ ({ζ₁} : Set (CyclotomicField (p ^ 2) ℚ))) :
        CyclotomicField (p ^ 2) ℚ) = 1 - ζ₁ := by
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have _ : NeZero (p ^ 2) := ⟨hp2_pos.ne'⟩
  have _ : IsCyclotomicExtension {p ^ 2} ℚ (CyclotomicField (p ^ 2) ℚ) :=
    CyclotomicField.isCyclotomicExtension (p ^ 2) ℚ
  let ζ₂ : CyclotomicField (p ^ 2) ℚ :=
    IsCyclotomicExtension.zeta (p ^ 2) ℚ (CyclotomicField (p ^ 2) ℚ)
  have hζ₂ : IsPrimitiveRoot ζ₂ (p ^ 2) :=
    IsCyclotomicExtension.zeta_spec (p ^ 2) ℚ (CyclotomicField (p ^ 2) ℚ)
  let ζ₁ : CyclotomicField (p ^ 2) ℚ := ζ₂ ^ p
  have hζ₁ : IsPrimitiveRoot ζ₁ p := hζ₂.pow hp2_pos (sq p)
  have hdeg := finrank_rat_cyclotomicTower_step hp (by decide : 0 < 1)
    (by exact hp.not_dvd_one) (le_refl 1)
    (by simpa using hζ₁) (by simpa using hζ₂) rfl
  have hstep := norm_one_sub_zpow_step (F := ℚ) hp.pos (rfl : ζ₂ ^ p = ζ₁)
    (hζ₁.ne_zero hp.ne_zero) hdeg (a := (1 : ℤ)) (by simp)
  refine ⟨ζ₁, ζ₂, rfl, hζ₁, hζ₂, ?_⟩
  simpa using hstep

/-- Concrete norm-compatibility witness for `p = 5`: `N_{ℚ(ζ_25)/ℚ(ζ_5)}(1 - ζ_25) = 1 - ζ_5`. -/
theorem witness_norm_compat_p5 :
    ∃ (ζ₁ ζ₂ : CyclotomicField 25 ℚ) (hpow : ζ₂ ^ 5 = ζ₁),
      IsPrimitiveRoot ζ₁ 5 ∧ IsPrimitiveRoot ζ₂ 25 ∧
      ((intermediateFieldNorm (F := ℚ) (adjoin_le_adjoin_of_pow_eq hpow)
        (1 - (⟨ζ₂, IntermediateField.mem_adjoin_simple_self ℚ ζ₂⟩ :
          IntermediateField.adjoin ℚ ({ζ₂} : Set (CyclotomicField 25 ℚ)))) :
        IntermediateField.adjoin ℚ ({ζ₁} : Set (CyclotomicField 25 ℚ))) :
        CyclotomicField 25 ℚ) = 1 - ζ₁ :=
  witness_norm_compat_prime_sq 5 (by decide)

/-- Concrete norm-compatibility witness for `p = 7`: `N_{ℚ(ζ_49)/ℚ(ζ_7)}(1 - ζ_49) = 1 - ζ_7`. -/
theorem witness_norm_compat_p7 :
    ∃ (ζ₁ ζ₂ : CyclotomicField 49 ℚ) (hpow : ζ₂ ^ 7 = ζ₁),
      IsPrimitiveRoot ζ₁ 7 ∧ IsPrimitiveRoot ζ₂ 49 ∧
      ((intermediateFieldNorm (F := ℚ) (adjoin_le_adjoin_of_pow_eq hpow)
        (1 - (⟨ζ₂, IntermediateField.mem_adjoin_simple_self ℚ ζ₂⟩ :
          IntermediateField.adjoin ℚ ({ζ₂} : Set (CyclotomicField 49 ℚ)))) :
        IntermediateField.adjoin ℚ ({ζ₁} : Set (CyclotomicField 49 ℚ))) :
        CyclotomicField 49 ℚ) = 1 - ζ₁ :=
  witness_norm_compat_prime_sq 7 (by decide)

/-- Concrete norm-compatibility witness for `p = 2`: `N_{ℚ(ζ_4)/ℚ(ζ_2)}(1 - ζ_4) = 1 - ζ_2`. -/
theorem witness_norm_compat_p2 :
    ∃ (ζ₁ ζ₂ : CyclotomicField 4 ℚ) (hpow : ζ₂ ^ 2 = ζ₁),
      IsPrimitiveRoot ζ₁ 2 ∧ IsPrimitiveRoot ζ₂ 4 ∧
      ((intermediateFieldNorm (F := ℚ) (adjoin_le_adjoin_of_pow_eq hpow)
        (1 - (⟨ζ₂, IntermediateField.mem_adjoin_simple_self ℚ ζ₂⟩ :
          IntermediateField.adjoin ℚ ({ζ₂} : Set (CyclotomicField 4 ℚ)))) :
        IntermediateField.adjoin ℚ ({ζ₁} : Set (CyclotomicField 4 ℚ))) :
        CyclotomicField 4 ℚ) = 1 - ζ₁ :=
  witness_norm_compat_prime_sq 2 (by decide)

/-- Concrete composite-conductor witness (`m = 3`, `p = 5`, `N = 15`):
`1 - ζ_15` is a genuine global unit in `(𝓞 (CyclotomicField 15 ℚ))ˣ`. -/
theorem witness_composite_fifteen_globalUnit :
    ∃ (ζ : 𝓞 (CyclotomicField 15 ℚ)) (u : (𝓞 (CyclotomicField 15 ℚ))ˣ),
      IsPrimitiveRoot ζ 15 ∧ (u : 𝓞 (CyclotomicField 15 ℚ)) = 1 - ζ := by
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_ringOfIntegers 15 (by decide)
  have hζ' : IsPrimitiveRoot ζ (3 * 5 ^ 1) := by simpa using hζ
  refine ⟨ζ, circularGlobalUnit (by decide : Nat.Prime 5) (by decide : 1 < 3)
    (by decide : ¬ 5 ∣ 3) (le_refl 1) hζ' (by decide : Nat.Coprime 1 (3 * 5 ^ 1)), hζ, ?_⟩
  simp [coe_circularGlobalUnit]

end NumberField.CyclotomicSoule
