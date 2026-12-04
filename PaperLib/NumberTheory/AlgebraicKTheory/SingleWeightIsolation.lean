module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Exact Cross-Weight Adams Disappearance and Single-Weight Chern Isolation

This module develops C. Soulé's operator-theoretic and $\ell$-adic arithmetic theory of
single-weight Adams isolation and strict diagonality of the total Chern character on higher
algebraic $K$-groups of rings of $\ell$-integers of number fields, following Soulé (1985),
Theorem 5 and Corollary p. 534, and Soulé (1979), Section III.1 and Theorem 4.

1. **Lagrange–Vandermonde eigenprojectors**: Over any commutative ring $R$, we construct
   $E_{i, S}(\psi^k)$ via `Ring.inverse` under explicit `IsUnit` denominator guards and prove
   cross-weight annihilation, weight-$i$ identity, idempotence, orthogonality, and direct-sum
   splitting $x = \sum_{i \in S} E_{i, S}(\psi^k)(x)$.
2. **Rational vs. integral weight separation**: We prove unconditional unit separation over
   characteristic-zero fields and `ℚ_[l]` for $k \ge 2$, the exact `ZMod l` unit criteria
   `isUnit_natCast_padicInt_iff`, `isUnit_pow_sub_pow_padicInt_iff`, and
   `isUnit_tame_residue_padicInt` in `ℤ_[l]`, Soulé's integral bound `i + 1 < l`, and
   `isUnit_prime_away_integers`.
3. **Cross-weight Chern disappearance and sharpness**: Deriving vanishing from
   `chern_eigenvalue_diff_zero`, we prove rational concentration, integral Kronecker-delta
   diagonality for $\ell > i + 1$, concrete rank-$2$ and rank-$3$ gradings, and sharpness
   including `sharpness_base_one_five_seven`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace NumberTheory.AlgebraicKTheory.SingleWeightIsolation

/-! ### 1. Lagrange–Vandermonde Adams Eigenprojectors Over Commutative Rings -/

/-- Linear polynomial factor `X - k^j` encoding weight-`j` Adams annihilation over `R`. -/
def adamsFactorPoly (R : Type*) [CommRing R] (k j : ℕ) : Polynomial R :=
  Polynomial.X - Polynomial.C ((k : R) ^ j)

/-- Master Adams annihilator polynomial `∏ j ∈ S, (X - k^j)` over a finite weight set `S`. -/
def masterAdamsPoly (R : Type*) [CommRing R] (S : Finset ℕ) (k : ℕ) : Polynomial R :=
  ∏ j ∈ S, adamsFactorPoly R k j

/-- Over the empty weight set, `masterAdamsPoly` is the unit polynomial `1`. -/
@[scoped simp]
theorem masterAdamsPoly_empty (R : Type*) [CommRing R] (k : ℕ) :
    masterAdamsPoly R ∅ k = 1 := by
  simp [masterAdamsPoly]

/-- Lagrange–Vandermonde polynomial isolating Adams weight `i` inside `S`: `∏ j ∈ S.erase
i, Ring.inverse (k^i - k^j) * (X - k^j)`. -/
def lagrangeAdamsPoly (R : Type*) [CommRing R] (S : Finset ℕ) (k i : ℕ) : Polynomial R :=
  ∏ j ∈ S.erase i,
    Polynomial.C (Ring.inverse ((k : R) ^ i - (k : R) ^ j)) * adamsFactorPoly R k j

section CommRingProjectors

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Evaluation of `adamsFactorPoly R k j` at any scalar `c : R`. -/
@[scoped simp]
theorem adamsFactorPoly_eval (k j : ℕ) (c : R) :
    (adamsFactorPoly R k j).eval c = c - (k : R) ^ j := by
  simp [adamsFactorPoly]

/-- Shifted Adams linear endomorphism `ψ - k^j • 1` on an `R`-module `M`. -/
def adamsShiftEnd (ψ : Module.End R M) (k j : ℕ) : Module.End R M :=
  ψ - algebraMap R (Module.End R M) ((k : R) ^ j)

/-- Pointwise evaluation of `adamsShiftEnd ψ k j`. -/
@[scoped simp]
theorem adamsShiftEnd_apply (ψ : Module.End R M) (k j : ℕ) (m : M) :
    adamsShiftEnd ψ k j m = ψ m - ((k : R) ^ j) • m := by
  simp [adamsShiftEnd, Algebra.algebraMap_eq_smul_one]

/-- Algebra evaluation of `adamsFactorPoly R k j` at `ψ` recovers `adamsShiftEnd ψ k j`. -/
theorem aeval_adamsFactorPoly (ψ : Module.End R M) (k j : ℕ) :
    Polynomial.aeval ψ (adamsFactorPoly R k j) = adamsShiftEnd ψ k j := by
  simp [adamsFactorPoly, adamsShiftEnd]

/-- Master Adams operator `∏ j ∈ S, (ψ - k^j • 1)` defined via polynomial evaluation. -/
def masterAdamsEnd (ψ : Module.End R M) (S : Finset ℕ) (k : ℕ) : Module.End R M :=
  Polynomial.aeval ψ (masterAdamsPoly R S k)

/-- Unfolding `masterAdamsEnd` on the empty weight set gives the unit endomorphism `1`. -/
@[scoped simp]
theorem masterAdamsEnd_empty (ψ : Module.End R M) (k : ℕ) :
    masterAdamsEnd ψ ∅ k = 1 := by
  simp [masterAdamsEnd]

/-- Lagrange–Vandermonde Adams eigenprojector `E_{i, S}(ψ)` obtained by evaluating
`lagrangeAdamsPoly R S k i` at the endomorphism `ψ`. -/
def lagrangeAdamsProj (ψ : Module.End R M) (S : Finset ℕ) (k i : ℕ) : Module.End R M :=
  Polynomial.aeval ψ (lagrangeAdamsPoly R S k i)

/-- Every Adams eigenprojector maps `0` to `0`. -/
@[scoped simp]
theorem lagrangeAdamsProj_zero (ψ : Module.End R M) (S : Finset ℕ) (k i : ℕ) :
    lagrangeAdamsProj ψ S k i 0 = 0 :=
  map_zero (lagrangeAdamsProj ψ S k i)

/-- On a `c`-eigenvector `m` of `ψ`, every polynomial operator `aeval ψ P` acts as scalar
multiplication by `P.eval c`. -/
theorem aeval_end_apply_of_eigenvec (ψ : Module.End R M) (P : Polynomial R) {c : R} {m : M}
    (hm : ψ m = c • m) :
    (Polynomial.aeval ψ P) m = (P.eval c) • m := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    simp only [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [smul_mul_assoc, one_mul, LinearMap.smul_apply]
    have hpow : (ψ ^ n) m = (c ^ n) • m := by
      induction n with
      | zero => simp [one_apply_eq_self]
      | succ d hd =>
        rw [pow_succ', mul_apply_eq_comp, hd, map_smul, hm, smul_smul, pow_succ]
    rw [hpow, smul_smul]

/-- Evaluating `lagrangeAdamsPoly R S k i` at `k^j` for any cross-weight `j ∈ S` with `j ≠
i` yields `0`. -/
theorem lagrangeAdamsPoly_eval_ne (S : Finset ℕ) (k i : ℕ) {j : ℕ}
    (hjS : j ∈ S) (hji : j ≠ i) :
    (lagrangeAdamsPoly R S k i).eval ((k : R) ^ j) = 0 := by
  unfold lagrangeAdamsPoly
  rw [← Polynomial.coe_evalRingHom, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hjS⟩)
  simp [adamsFactorPoly]

/-- Evaluating `lagrangeAdamsPoly R S k i` at `k^i` yields `1` whenever every weight
difference `k^i - k^j` (`j ∈ S.erase i`) is a unit in `R`. -/
theorem lagrangeAdamsPoly_eval_self (S : Finset ℕ) (k i : ℕ)
    (hunit : ∀ j ∈ S.erase i, IsUnit ((k : R) ^ i - (k : R) ^ j)) :
    (lagrangeAdamsPoly R S k i).eval ((k : R) ^ i) = 1 := by
  unfold lagrangeAdamsPoly
  rw [← Polynomial.coe_evalRingHom, map_prod]
  apply Finset.prod_eq_one
  intro j hj
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    adamsFactorPoly_eval]
  exact Ring.inverse_mul_cancel ((k : R) ^ i - (k : R) ^ j) (hunit j hj)

/-- **Exact cross-weight eigenvector annihilation**: if `j ∈ S`, `j ≠ i`, and `ψ m = (k :
R)^j • m`, then `lagrangeAdamsProj ψ S k i m = 0`. -/
theorem lagrangeAdamsProj_eigenvec_ne (ψ : Module.End R M) (S : Finset ℕ) (k i : ℕ)
    {j : ℕ} {m : M} (hjS : j ∈ S) (hji : j ≠ i) (hm : ψ m = ((k : R) ^ j) • m) :
    lagrangeAdamsProj ψ S k i m = 0 := by
  unfold lagrangeAdamsProj
  rw [aeval_end_apply_of_eigenvec ψ _ hm, lagrangeAdamsPoly_eval_ne S k i hjS hji, zero_smul]

/-- **Exact weight-`i` eigenvector identity**: if `ψ m = (k : R)^i • m` and every
denominator `k^i - k^j` for `j ∈ S.erase i` is a unit in `R`, then `lagrangeAdamsProj ψ S k
i m = m`. -/
theorem lagrangeAdamsProj_eigenvec_self (ψ : Module.End R M) (S : Finset ℕ) (k i : ℕ)
    {m : M} (hm : ψ m = ((k : R) ^ i) • m)
    (hunit : ∀ j ∈ S.erase i, IsUnit ((k : R) ^ i - (k : R) ^ j)) :
    lagrangeAdamsProj ψ S k i m = m := by
  unfold lagrangeAdamsProj
  rw [aeval_end_apply_of_eigenvec ψ _ hm, lagrangeAdamsPoly_eval_self S k i hunit, one_smul]

/-- Multiplying `lagrangeAdamsPoly R S k i` by `adamsFactorPoly R k i` for `i ∈ S` yields a
scalar multiple of `masterAdamsPoly R S k`. -/
theorem adamsFactor_mul_lagrangePoly (S : Finset ℕ) (k : ℕ) {i : ℕ} (hi : i ∈ S) :
    adamsFactorPoly R k i * lagrangeAdamsPoly R S k i =
      Polynomial.C (∏ j ∈ S.erase i, Ring.inverse ((k : R) ^ i - (k : R) ^ j)) *
        masterAdamsPoly R S k := by
  unfold lagrangeAdamsPoly masterAdamsPoly
  rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc,
    mul_comm (adamsFactorPoly R k i), mul_assoc,
    Finset.mul_prod_erase S (fun j ↦ adamsFactorPoly R k j) hi]

/-- **Polynomial annihilation transfer to eigenvalue law**: if `i ∈ S` and `x` is
annihilated by `masterAdamsEnd ψ S k`, then `lagrangeAdamsProj ψ S k i x` is a weight-`i`
eigenvector of `ψ` with eigenvalue `k^i`. -/
theorem lagrangeAdamsProj_eigenvalue (ψ : Module.End R M) (S : Finset ℕ) (k : ℕ)
    {i : ℕ} {x : M} (hi : i ∈ S) (hkill : masterAdamsEnd ψ S k x = 0) :
    ψ (lagrangeAdamsProj ψ S k i x) = ((k : R) ^ i) • lagrangeAdamsProj ψ S k i x := by
  have hshift : adamsShiftEnd ψ k i (lagrangeAdamsProj ψ S k i x) = 0 := by
    rw [← aeval_adamsFactorPoly]
    change ((Polynomial.aeval ψ (adamsFactorPoly R k i)) *
      (Polynomial.aeval ψ (lagrangeAdamsPoly R S k i))) x = 0
    rw [← map_mul, adamsFactor_mul_lagrangePoly S k hi, map_mul, mul_apply_eq_comp]
    change (Polynomial.aeval ψ (Polynomial.C _)) (masterAdamsEnd ψ S k x) = 0
    rw [hkill, map_zero]
  rw [adamsShiftEnd_apply, sub_eq_zero] at hshift
  exact hshift

/-- **Idempotence under master-polynomial annihilation**: when `i ∈ S`, all weight
differences `k^i - k^j` (`j ∈ S.erase i`) are units, and `masterAdamsEnd ψ S k x = 0`,
applying `lagrangeAdamsProj ψ S k i` twice fixes `lagrangeAdamsProj ψ S k i x`. -/
theorem lagrangeAdamsProj_idem (ψ : Module.End R M) (S : Finset ℕ) (k : ℕ)
    {i : ℕ} {x : M} (hi : i ∈ S)
    (hunit : ∀ j ∈ S.erase i, IsUnit ((k : R) ^ i - (k : R) ^ j))
    (hkill : masterAdamsEnd ψ S k x = 0) :
    lagrangeAdamsProj ψ S k i (lagrangeAdamsProj ψ S k i x) =
      lagrangeAdamsProj ψ S k i x :=
  lagrangeAdamsProj_eigenvec_self ψ S k i (lagrangeAdamsProj_eigenvalue ψ S k hi hkill) hunit

/-- **Pairwise orthogonality under master-polynomial annihilation**: for `j ∈ S` with `i ≠
j` and `masterAdamsEnd ψ S k x = 0`, we have `lagrangeAdamsProj ψ S k i (lagrangeAdamsProj
ψ S k j x) = 0`. -/
theorem lagrangeAdamsProj_orthog (ψ : Module.End R M) (S : Finset ℕ) (k : ℕ)
    {i j : ℕ} {x : M} (hj : j ∈ S) (hij : i ≠ j) (hkill : masterAdamsEnd ψ S k x = 0) :
    lagrangeAdamsProj ψ S k i (lagrangeAdamsProj ψ S k j x) = 0 :=
  lagrangeAdamsProj_eigenvec_ne ψ S k i hj hij.symm
    (lagrangeAdamsProj_eigenvalue ψ S k hj hkill)

/-- Over any commutative ring `R`, if `Q : Polynomial R` vanishes at `a r` for every `r ∈
T` and all pairwise root differences `a r - a s` (`r ≠ s` in `T`) are units in `R`, then
`Q` is divisible by `∏ r ∈ T, (X - C (a r))`. -/
theorem dvd_prod_linear_of_eval_zero (T : Finset ℕ) (a : ℕ → R) (Q : Polynomial R)
    (hroot : ∀ r ∈ T, Q.eval (a r) = 0)
    (hsep : ∀ r ∈ T, ∀ s ∈ T, r ≠ s → IsUnit (a r - a s)) :
    (∏ r ∈ T, (Polynomial.X - Polynomial.C (a r))) ∣ Q := by
  classical
  induction T using Finset.induction_on generalizing Q with
  | empty => simp
  | @insert r₀ U hr₀ ih =>
    have hr₀_mem : r₀ ∈ insert r₀ U := Finset.mem_insert_self r₀ U
    rcases Polynomial.dvd_iff_isRoot.mpr (hroot r₀ hr₀_mem) with ⟨Q₁, rfl⟩
    rw [Finset.prod_insert hr₀]
    apply mul_dvd_mul_left
    apply ih Q₁
    · intro s hsU
      have hs_mem : s ∈ insert r₀ U := Finset.mem_insert_of_mem hsU
      have hsr₀ : s ≠ r₀ := fun h ↦ hr₀ (h ▸ hsU)
      have hev := hroot s hs_mem
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hev
      have hu : IsUnit (a s - a r₀) := hsep s hs_mem r₀ hr₀_mem hsr₀
      have hmul := congrArg (fun z ↦ Ring.inverse (a s - a r₀) * z) hev
      simpa [← mul_assoc, Ring.inverse_mul_cancel _ hu] using hmul
    · intro r hr s hs hrs
      exact hsep r (Finset.mem_insert_of_mem hr) s (Finset.mem_insert_of_mem hs) hrs

/-- **Lagrange–Vandermonde direct-sum decomposition**: if all pairwise weight differences
`k^i - k^j` (`i ≠ j` in `S`) are units in `R` and `masterAdamsEnd ψ S k x = 0`, then `x`
decomposes as `∑ i ∈ S, lagrangeAdamsProj ψ S k i x`. -/
theorem sum_lagrangeAdamsProj_eq_self (ψ : Module.End R M) (S : Finset ℕ) (k : ℕ) {x : M}
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsUnit ((k : R) ^ i - (k : R) ^ j))
    (hkill : masterAdamsEnd ψ S k x = 0) :
    (∑ i ∈ S, lagrangeAdamsProj ψ S k i x) = x := by
  have hdvd : masterAdamsPoly R S k ∣ (1 - ∑ i ∈ S, lagrangeAdamsPoly R S k i) := by
    unfold masterAdamsPoly
    apply dvd_prod_linear_of_eval_zero S (fun r ↦ (k : R) ^ r)
    · intro r hr
      rw [Polynomial.eval_sub, Polynomial.eval_one, ← Polynomial.coe_evalRingHom, map_sum]
      rw [Finset.sum_eq_single r]
      · have hunit_r : ∀ j ∈ S.erase r, IsUnit ((k : R) ^ r - (k : R) ^ j) := by
          intro j hj
          rcases Finset.mem_erase.mp hj with ⟨hjr, hjS⟩
          exact hsep r hr j hjS hjr.symm
        rw [Polynomial.coe_evalRingHom, lagrangeAdamsPoly_eval_self S k r hunit_r, sub_self]
      · intro i _ hir
        rw [Polynomial.coe_evalRingHom]
        exact lagrangeAdamsPoly_eval_ne S k i hr hir.symm
      · intro hrn
        exact False.elim (hrn hr)
    · exact hsep
  rcases hdvd with ⟨H, hH⟩
  rw [mul_comm] at hH
  have happ := congrArg (fun P ↦ (Polynomial.aeval ψ P) x) hH
  simp only [map_sub, map_one, map_sum, map_mul, LinearMap.sub_apply, one_apply_eq_self,
    LinearMap.sum_apply, mul_apply_eq_comp] at happ
  change x - (∑ i ∈ S, lagrangeAdamsProj ψ S k i x) =
    (Polynomial.aeval ψ H) (masterAdamsEnd ψ S k x) at happ
  rw [hkill, map_zero] at happ
  exact (sub_eq_zero.mp happ).symm

/-- Any endomorphism `φ` commuting with `ψ` commutes with every Adams eigenprojector
`lagrangeAdamsProj ψ S k i`. -/
theorem lagrangeAdamsProj_comm_of_comm {ψ φ : Module.End R M} (hcomm : φ * ψ = ψ * φ)
    (S : Finset ℕ) (k i : ℕ) (x : M) :
    φ (lagrangeAdamsProj ψ S k i x) = lagrangeAdamsProj ψ S k i (φ x) := by
  suffices hP : ∀ P : Polynomial R, φ * Polynomial.aeval ψ P = Polynomial.aeval ψ P * φ by
    exact congrArg (fun f : Module.End R M ↦ f x) (hP (lagrangeAdamsPoly R S k i))
  intro P
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, hp, hq, add_mul]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [smul_mul_assoc, one_mul, mul_smul_comm, smul_mul_assoc]
    exact congrArg (a • ·) (Commute.pow_right hcomm n)

end CommRingProjectors

/-! ### 2. Rational Weight Separation Over Characteristic-Zero Fields and `ℚ_[l]` -/

/-- Over any characteristic-zero field `K`, `(k : K)^i - (k : K)^j ≠ 0` for `2 ≤ k`, `i ≠ j`. -/
theorem pow_sub_pow_ne_zero_of_charZero {K : Type*} [Field K] [CharZero K] {k i j : ℕ}
    (hk : 2 ≤ k) (hij : i ≠ j) : (k : K) ^ i - (k : K) ^ j ≠ 0 := by
  intro hsub
  have heqK : (k : K) ^ i = (k : K) ^ j := sub_eq_zero.mp hsub
  norm_cast at heqK
  have hk1 : 1 < k := Nat.lt_of_lt_of_le (by decide : 1 < 2) hk
  rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
  · exact absurd heqK (ne_of_lt (Nat.pow_lt_pow_right hk1 hij_lt))
  · exact hij rfl
  · exact absurd heqK (ne_of_gt (Nat.pow_lt_pow_right hk1 hji_lt))

/-- Over any characteristic-zero field `K`, `(k : K)^i - (k : K)^j` is a unit for `2 ≤ k`,
`i ≠ j`. -/
theorem isUnit_pow_sub_pow_of_charZero {K : Type*} [Field K] [CharZero K] {k i j : ℕ}
    (hk : 2 ≤ k) (hij : i ≠ j) : IsUnit ((k : K) ^ i - (k : K) ^ j) :=
  (pow_sub_pow_ne_zero_of_charZero hk hij).isUnit

/-- Over `ℚ_[l]`, `(k : ℚ_[l])^i - (k : ℚ_[l])^j ≠ 0` holds for all `2 ≤ k` and `i ≠ j`. -/
theorem padic_pow_sub_pow_ne_zero (l : ℕ) [Fact (Nat.Prime l)] {k i j : ℕ}
    (hk : 2 ≤ k) (hij : i ≠ j) : (k : ℚ_[l]) ^ i - (k : ℚ_[l]) ^ j ≠ 0 :=
  pow_sub_pow_ne_zero_of_charZero hk hij

/-- Over `ℚ_[l]`, `(k : ℚ_[l])^i - (k : ℚ_[l])^j` is a unit for all `2 ≤ k` and `i ≠ j`. -/
theorem isUnit_padic_pow_sub_pow (l : ℕ) [Fact (Nat.Prime l)] {k i j : ℕ}
    (hk : 2 ≤ k) (hij : i ≠ j) : IsUnit ((k : ℚ_[l]) ^ i - (k : ℚ_[l]) ^ j) :=
  isUnit_pow_sub_pow_of_charZero hk hij

/-- Unconditional rational Adams direct-sum decomposition over `ℚ_[l]` for `2 ≤ k`. -/
theorem lagrangeAdamsProj_padic_decomp {l : ℕ} [Fact (Nat.Prime l)] {M : Type*}
    [AddCommGroup M] [Module ℚ_[l] M] (ψ : Module.End ℚ_[l] M) (S : Finset ℕ) {k : ℕ}
    (hk : 2 ≤ k) {x : M} (hkill : masterAdamsEnd ψ S k x = 0) :
    (∑ i ∈ S, lagrangeAdamsProj ψ S k i x) = x :=
  sum_lagrangeAdamsProj_eq_self ψ S k
    (fun _ _ _ _ hij ↦ isUnit_padic_pow_sub_pow l hk hij) hkill

/-! ### 3. Prime-to-`l` Unit Denominators Under `l > i + 1` in `ℤ_[l]` and Tame Frobenius -/

/-- Exact residue-field unit criterion in `ℤ_[l]`: `IsUnit z ↔ PadicInt.toZMod z ≠ 0`. -/
theorem isUnit_padicInt_iff_toZMod {l : ℕ} [Fact (Nat.Prime l)] (z : ℤ_[l]) :
    IsUnit z ↔ PadicInt.toZMod z ≠ 0 := by
  rw [← not_iff_not, not_ne_iff, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

/-- A natural number `n` cast to `ℤ_[l]` is a unit iff `(n : ZMod l) ≠ 0`. -/
theorem isUnit_natCast_padicInt_iff {l : ℕ} [Fact (Nat.Prime l)] (n : ℕ) :
    IsUnit (n : ℤ_[l]) ↔ (n : ZMod l) ≠ 0 := by
  rw [isUnit_padicInt_iff_toZMod, map_natCast]

/-- `(k : ℤ_[l])^i - (k : ℤ_[l])^j` is a unit in `ℤ_[l]` iff `(k : ZMod l)^i ≠ (k : ZMod l)^j`. -/
theorem isUnit_pow_sub_pow_padicInt_iff {l : ℕ} [Fact (Nat.Prime l)] (k i j : ℕ) :
    IsUnit ((k : ℤ_[l]) ^ i - (k : ℤ_[l]) ^ j) ↔ (k : ZMod l) ^ i ≠ (k : ZMod l) ^ j := by
  rw [isUnit_padicInt_iff_toZMod, map_sub, map_pow, map_pow, map_natCast, sub_ne_zero]

/-- When `orderOf (k : ZMod l) = d > 0`, `(k : ZMod l)^j₁ = (k : ZMod l)^j₂ ↔ j₁ ≡ j₂ [MOD d]`. -/
theorem zmod_pow_eq_iff_modEq_of_order {l k d j₁ j₂ : ℕ} [Fact (Nat.Prime l)]
    (hord : orderOf (k : ZMod l) = d) (hd : 0 < d) :
    (k : ZMod l) ^ j₁ = (k : ZMod l) ^ j₂ ↔ j₁ ≡ j₂ [MOD d] := by
  have hk_ne : (k : ZMod l) ≠ 0 := fun h0 ↦
    Nat.ne_of_gt hd ((h0 ▸ hord).symm.trans (orderOf_zero (ZMod l)))
  have hu_ord : orderOf (Units.mk0 (k : ZMod l) hk_ne) = d := by
    rw [← orderOf_units, Units.val_mk0, hord]
  have hu_iff : Units.mk0 (k : ZMod l) hk_ne ^ j₁ =
      Units.mk0 (k : ZMod l) hk_ne ^ j₂ ↔ j₁ ≡ j₂ [MOD d] := by
    rw [pow_eq_pow_iff_modEq, hu_ord]
  rwa [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_mk0] at hu_iff

/-- **Integral mod-`(l - 1)` denominator criterion**: when `orderOf (k : ZMod l) = l - 1`
and `j ≤ i`, `IsUnit ((k : ℤ_[l])^i - (k : ℤ_[l])^j) ↔ ¬ (l - 1 ∣ i - j)`. -/
theorem isUnit_pow_sub_pow_mod_sub_one {l k i j : ℕ} [hp : Fact (Nat.Prime l)]
    (hord : orderOf (k : ZMod l) = l - 1) (hji : j ≤ i) :
    IsUnit ((k : ℤ_[l]) ^ i - (k : ℤ_[l]) ^ j) ↔ ¬ (l - 1 ∣ i - j) := by
  have hd : 0 < l - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  rw [isUnit_pow_sub_pow_padicInt_iff, ne_eq, eq_comm,
    zmod_pow_eq_iff_modEq_of_order hord hd, Nat.modEq_iff_dvd' hji]

/-- Under `j₁ + 1 < l`, `j₂ + 1 < l`, `j₁ ≠ j₂`, and `orderOf (k : ZMod l) = l - 1`,
`(k : ZMod l)^j₁ ≠ (k : ZMod l)^j₂`. -/
theorem zmod_pow_ne_of_lt_pred {l k j₁ j₂ : ℕ} [hp : Fact (Nat.Prime l)]
    (hord : orderOf (k : ZMod l) = l - 1) (hj₁ : j₁ + 1 < l) (hj₂ : j₂ + 1 < l)
    (hne : j₁ ≠ j₂) : (k : ZMod l) ^ j₁ ≠ (k : ZMod l) ^ j₂ := by
  have hd : 0 < l - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  intro heq
  rw [zmod_pow_eq_iff_modEq_of_order hord hd, Nat.ModEq,
    Nat.mod_eq_of_lt (by omega : j₁ < l - 1),
    Nat.mod_eq_of_lt (by omega : j₂ < l - 1)] at heq
  exact hne heq

/-- **Soulé's integral unit denominator theorem (`l > i + 1`)**: for `i + 1 < l`,
`orderOf (k : ZMod l) = l - 1`, and distinct `j₁, j₂ ≤ i`, `(k : ℤ_[l])^j₁ - (k : ℤ_[l])^j₂`
is a unit in `ℤ_[l]`. -/
theorem isUnit_pow_sub_pow_of_soule_bound {l k i j₁ j₂ : ℕ} [Fact (Nat.Prime l)]
    (hbound : i + 1 < l) (hord : orderOf (k : ZMod l) = l - 1)
    (hj₁ : j₁ ≤ i) (hj₂ : j₂ ≤ i) (hne : j₁ ≠ j₂) :
    IsUnit ((k : ℤ_[l]) ^ j₁ - (k : ℤ_[l]) ^ j₂) :=
  (isUnit_pow_sub_pow_padicInt_iff k j₁ j₂).mpr
    (zmod_pow_ne_of_lt_pred hord (by omega) (by omega) hne)

/-- Every prime `l` with `2 ≤ i` and `i + 1 < l` satisfies `5 ≤ l`. -/
theorem five_le_prime_of_soule_bound {l i : ℕ} [hp : Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hbound : i + 1 < l) : 5 ≤ l := by
  by_contra hlt5
  have hl_eq : l = 4 := by omega
  rw [hl_eq] at hp
  exact absurd hp.out (by decide)

/-- Cross-weight Soulé unit lemma: for `2 ≤ i`, `i + 1 < l`, `orderOf (k : ZMod l) = l - 1`,
`j + 1 < l`, and `j ≠ i`, we have `5 ≤ l` and `IsUnit ((k : ℤ_[l])^i - (k : ℤ_[l])^j)`. -/
theorem isUnit_soule_cross_weight {l k i j : ℕ} [Fact (Nat.Prime l)]
    (hi : 2 ≤ i) (hbound : i + 1 < l) (hord : orderOf (k : ZMod l) = l - 1)
    (hj : j + 1 < l) (hji : j ≠ i) :
    5 ≤ l ∧ IsUnit ((k : ℤ_[l]) ^ i - (k : ℤ_[l]) ^ j) :=
  ⟨five_le_prime_of_soule_bound hi hbound,
    (isUnit_pow_sub_pow_padicInt_iff k i j).mpr
      (zmod_pow_ne_of_lt_pred hord hbound hj hji.symm)⟩

/-- Every prime `l` admits an Adams base `k ≥ 2` with `orderOf (k : ZMod l) = l - 1`. -/
theorem exists_primitive_adams_base (l : ℕ) [hp : Fact (Nat.Prime l)] :
    ∃ k : ℕ, 2 ≤ k ∧ orderOf (k : ZMod l) = l - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod l)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units l] at hg
  refine ⟨(g : ZMod l).val + l, le_trans hp.out.two_le (Nat.le_add_left l _), ?_⟩
  have hcast : (((g : ZMod l).val + l : ℕ) : ZMod l) = (g : ZMod l) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]
  rw [hcast, orderOf_units, hg]

/-- For `Nat.Coprime l q_v`, `(q_v : ℤ_[l])` is an integral `l`-adic unit. -/
theorem isUnit_tame_residue_padicInt {l q_v : ℕ} [Fact (Nat.Prime l)]
    (hcop : Nat.Coprime l q_v) : IsUnit (q_v : ℤ_[l]) :=
  PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)

/-- Rational tame Frobenius weight separation: `IsUnit ((q_v : ℚ_[l])^i - (q_v : ℚ_[l])^j)`. -/
theorem isUnit_tame_frob_padic (l : ℕ) [Fact (Nat.Prime l)] {q_v i j : ℕ}
    (hq : 1 < q_v) (hij : i ≠ j) : IsUnit ((q_v : ℚ_[l]) ^ i - (q_v : ℚ_[l]) ^ j) :=
  isUnit_padic_pow_sub_pow l hq hij

/-- Integral tame Frobenius separation: when `Nat.Coprime l q_v` and `j ≤ i`,
`IsUnit ((q_v : ℤ_[l])^i - (q_v : ℤ_[l])^j) ↔ ¬ (orderOf (q_v : ZMod l) ∣ i - j)`. -/
theorem isUnit_tame_frob_padicInt_iff {l q_v i j : ℕ} [hp : Fact (Nat.Prime l)]
    (hcop : Nat.Coprime l q_v) (hji : j ≤ i) :
    IsUnit ((q_v : ℤ_[l]) ^ i - (q_v : ℤ_[l]) ^ j) ↔
      ¬ (orderOf (q_v : ZMod l) ∣ i - j) := by
  have hne : (q_v : ZMod l) ≠ 0 := fun h0 ↦
    hp.out.not_dvd_one (hcop ▸ Nat.dvd_gcd dvd_rfl ((ZMod.natCast_eq_zero_iff q_v l).mp h0))
  have hd : 0 < orderOf (q_v : ZMod l) := by
    have hu_pos : 0 < orderOf (Units.mk0 (q_v : ZMod l) hne) := orderOf_pos _
    rwa [← orderOf_units, Units.val_mk0] at hu_pos
  rw [isUnit_pow_sub_pow_padicInt_iff, ne_eq, eq_comm,
    zmod_pow_eq_iff_modEq_of_order rfl hd, Nat.modEq_iff_dvd' hji]

/-- Tame local Frobenius grading on an `R`-module `M`, recording the Frobenius
endomorphism, candidate finite weight set, residue-field cardinality `q_v`, and target Tate
twist `i`. -/
structure TameFrobeniusGrading (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- Geometric or arithmetic Frobenius endomorphism on the local module `M`. -/
  frobEnd : Module.End R M
  /-- Candidate finite set of Frobenius weights present on `M`. -/
  frobWeights : Finset ℕ
  /-- Cardinality `q_v` of the tame finite residue field. -/
  residueCard : ℕ
  /-- Target Tate twist weight `i` isolated by the Frobenius projector. -/
  twistWeight : ℕ

/-- Lagrange–Vandermonde Frobenius eigenprojector associated to a `TameFrobeniusGrading`. -/
def tameFrobProj {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : TameFrobeniusGrading R M) : Module.End R M :=
  lagrangeAdamsProj T.frobEnd T.frobWeights T.residueCard T.twistWeight

/-- Unfolding `tameFrobProj` on `0` gives `0`. -/
@[scoped simp]
theorem tameFrobProj_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : TameFrobeniusGrading R M) :
    tameFrobProj T 0 = 0 :=
  map_zero (tameFrobProj T)

/-- Well-separated tame Frobenius grading predicate: `1 < q_v`, target weight membership,
pairwise unit Frobenius eigenvalue differences on `frobWeights`, and master annihilation. -/
def IsSeparatedTameFrobenius {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : TameFrobeniusGrading R M) : Prop :=
  1 < T.residueCard ∧
    T.twistWeight ∈ T.frobWeights ∧
    (∀ j ∈ T.frobWeights, ∀ r ∈ T.frobWeights, j ≠ r →
      IsUnit ((T.residueCard : R) ^ j - (T.residueCard : R) ^ r)) ∧
    (∀ x : M, masterAdamsEnd T.frobEnd T.frobWeights T.residueCard x = 0)

/-- Every well-separated tame Frobenius grading projects idempotently onto its pure
`(q_v)^(twistWeight)` Frobenius eigensummand. -/
theorem tameFrobProj_isolates {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {T : TameFrobeniusGrading R M} (hT : IsSeparatedTameFrobenius T) (x : M) :
    T.frobEnd (tameFrobProj T x) = ((T.residueCard : R) ^ T.twistWeight) • tameFrobProj T x ∧
      tameFrobProj T (tameFrobProj T x) = tameFrobProj T x := by
  rcases hT with ⟨_, hmem, hsep, hkill⟩
  refine ⟨lagrangeAdamsProj_eigenvalue T.frobEnd T.frobWeights T.residueCard hmem (hkill x),
    lagrangeAdamsProj_idem T.frobEnd T.frobWeights T.residueCard hmem ?_ (hkill x)⟩
  intro j hj
  rcases Finset.mem_erase.mp hj with ⟨hjt, hjw⟩
  exact hsep T.twistWeight hmem j hjw hjt.symm

/-! ### 4. Number-Field Borel–Soulé Ranks, Cross-Weight Vanishing, and Diagonal Chern Map -/

/-- For any number field `F`, `𝓞 F` has `ℤ`-rank `[F : ℚ]` and `l` becomes a unit in
`Localization.Away (l : 𝓞 F)`, modeling `Spec 𝓞_F[1/l]`. -/
theorem isUnit_prime_away_integers (F : Type*) [Field F] [NumberField F] (l : ℕ) :
    Module.finrank ℤ (NumberField.RingOfIntegers F) = Module.finrank ℚ F ∧
      IsUnit (algebraMap (NumberField.RingOfIntegers F)
        (Localization.Away (l : NumberField.RingOfIntegers F))
        (l : NumberField.RingOfIntegers F)) :=
  ⟨NumberField.RingOfIntegers.rank F,
    IsLocalization.Away.algebraMap_isUnit (l : NumberField.RingOfIntegers F)⟩

/-- Borel–Soulé rational rank `d_i(r₁, r₂)` associated to signature `(r₁, r₂)`: equal to
`r₁ + r₂` when `i` is odd and `r₂` when `i` is even. -/
def borelSouleRank (r₁ r₂ i : ℕ) : ℕ :=
  if Odd i then r₁ + r₂ else r₂

/-- At odd weight `2 * m + 1`, `borelSouleRank r₁ r₂ (2 * m + 1) = r₁ + r₂`. -/
@[scoped simp]
theorem borelSouleRank_odd_succ (r₁ r₂ m : ℕ) :
    borelSouleRank r₁ r₂ (2 * m + 1) = r₁ + r₂ := by
  have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
  simp [borelSouleRank, hodd]

/-- At even weight `2 * m`, `borelSouleRank r₁ r₂ (2 * m) = r₂`. -/
@[scoped simp]
theorem borelSouleRank_even_two_mul (r₁ r₂ m : ℕ) :
    borelSouleRank r₁ r₂ (2 * m) = r₂ := by
  have hnot_odd : ¬ Odd (2 * m) := Nat.not_odd_iff_even.mpr ⟨m, by ring⟩
  simp [borelSouleRank, hnot_odd]

/-- For any number field `F` of signature `(r₁, r₂)` satisfying `r₁ + 2 * r₂ = [F : ℚ]`,
adjacent odd and even Borel–Soulé ranks sum to `Module.finrank ℤ (𝓞 F)`. -/
theorem borelSouleRank_adjacent_sum (F : Type*) [Field F] [NumberField F] {r₁ r₂ : ℕ}
    (hsig : r₁ + 2 * r₂ = Module.finrank ℚ F) (m : ℕ) :
    borelSouleRank r₁ r₂ (2 * m + 1) + borelSouleRank r₁ r₂ (2 * (m + 1)) =
      Module.finrank ℤ (NumberField.RingOfIntegers F) := by
  rw [borelSouleRank_odd_succ, borelSouleRank_even_two_mul, NumberField.RingOfIntegers.rank,
    ← hsig]
  ring

/-- Over `ℚ` (`r₁ + 2 * r₂ = [ℚ : ℚ] = 1`), every even Borel–Soulé rank vanishes. -/
theorem borelSouleRank_rat_even {r₁ r₂ : ℕ}
    (hsig : r₁ + 2 * r₂ = Module.finrank ℚ ℚ) (m : ℕ) :
    borelSouleRank r₁ r₂ (2 * m) = 0 := by
  rw [Module.finrank_self ℚ] at hsig
  rw [borelSouleRank_even_two_mul]
  omega

/-- Over `ℚ` (`r₁ + 2 * r₂ = [ℚ : ℚ] = 1`), every odd Borel–Soulé rank equals `1`. -/
theorem borelSouleRank_rat_odd {r₁ r₂ : ℕ}
    (hsig : r₁ + 2 * r₂ = Module.finrank ℚ ℚ) (m : ℕ) :
    borelSouleRank r₁ r₂ (2 * m + 1) = 1 := by
  rw [Module.finrank_self ℚ] at hsig
  rw [borelSouleRank_odd_succ]
  omega

/-- Graded Adams–Chern comparison object over a commutative ring `R`, pairing a module `M`
carrying an Adams operation family `m ↦ ψ^m` with Soulé's multi-weight Chern character
family `j ↦ ch_j : M →ₗ[R] H`, candidate weight support `S`, Adams base `k`, and target
weight `i`. -/
structure AdamsChernGrading (R M H : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup H] [Module R H] where
  /-- Family of Adams linear endomorphisms `m ↦ ψ^m` on the algebraic K-module `M`. -/
  adamsEnd : ℕ → Module.End R M
  /-- Multi-weight Soulé Chern character components `j ↦ ch_{j, 1} : M →ₗ[R] H`. -/
  chernMap : ℕ → (M →ₗ[R] H)
  /-- Finite set of candidate Adams weights annihilating `M` at `adamsBase`. -/
  weightSupport : Finset ℕ
  /-- Distinguished Adams base `k` used to build Lagrange–Vandermonde projectors. -/
  adamsBase : ℕ
  /-- Target Borel–Soulé weight `i` isolated by the projector. -/
  targetWeight : ℕ

section GeneralChernIsolation

variable {R M H : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup H] [Module R H]

/-- Soulé's total multi-weight Chern character `ch_tot = (ch_j)_{j ∈ ℕ} : M →ₗ[R] (ℕ → H)`. -/
def totalChernMap (G : AdamsChernGrading R M H) : M →ₗ[R] (ℕ → H) :=
  LinearMap.pi G.chernMap

/-- Evaluating `totalChernMap G x` at weight `j` returns `G.chernMap j x`. -/
@[scoped simp]
theorem totalChernMap_apply (G : AdamsChernGrading R M H) (x : M) (j : ℕ) :
    totalChernMap G x j = G.chernMap j x :=
  rfl

/-- Target-weight Lagrange–Vandermonde Adams eigenprojector `E_{i, S}(ψ^k)` of `G`. -/
def isolatedProj (G : AdamsChernGrading R M H) : Module.End R M :=
  lagrangeAdamsProj (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase G.targetWeight

/-- **Fundamental Adams–Chern eigenvalue difference identity**: if `ψ x = k^i • x` and
`ch_j` satisfies weight-`j` Adams equivariance `ch_j (ψ x) = k^j • ch_j x`, then `((k :
R)^i - (k : R)^j) • ch_j x = 0`. -/
theorem chern_eigenvalue_diff_zero (ψ : Module.End R M) (ch_j : M →ₗ[R] H) (k i j : ℕ)
    {x : M} (heig : ψ x = ((k : R) ^ i) • x)
    (hequiv : ch_j (ψ x) = ((k : R) ^ j) • ch_j x) :
    ((k : R) ^ i - (k : R) ^ j) • ch_j x = 0 := by
  rw [sub_smul, ← map_smul, ← heig, hequiv, sub_self]

/-- **Exact cross-weight Chern annihilation**: whenever `ψ x = k^i • x`, `ch_j` is
weight-`j` Adams-equivariant, and `(k : R)^i - (k : R)^j` is a unit in `R`, we have `ch_j x
= 0`. -/
theorem cross_weight_chern_eq_zero (ψ : Module.End R M) (ch_j : M →ₗ[R] H) (k i j : ℕ)
    {x : M} (heig : ψ x = ((k : R) ^ i) • x)
    (hequiv : ch_j (ψ x) = ((k : R) ^ j) • ch_j x)
    (hunit : IsUnit ((k : R) ^ i - (k : R) ^ j)) :
    ch_j x = 0 := by
  have hdiff := chern_eigenvalue_diff_zero ψ ch_j k i j heig hequiv
  have hinv := congrArg (fun y : H ↦ Ring.inverse ((k : R) ^ i - (k : R) ^ j) • y) hdiff
  simpa [smul_smul, Ring.inverse_mul_cancel _ hunit] using hinv

/-- Adams-equivariant Chern grading predicate (with zero cross-weight vanishing assumed):
`targetWeight ∈ weightSupport`, pairwise commuting Adams operations, weight-`j`
equivariance of `chernMap j` for `m ≥ 1`, and annihilation of `M` by `masterAdamsEnd` at
`adamsBase`. -/
def IsEquivariantChernGrading (G : AdamsChernGrading R M H) : Prop :=
  G.targetWeight ∈ G.weightSupport ∧
    (∀ m n : ℕ, G.adamsEnd m * G.adamsEnd n = G.adamsEnd n * G.adamsEnd m) ∧
    (∀ j m : ℕ, 1 ≤ m → ∀ x : M,
      G.chernMap j (G.adamsEnd m x) = ((m : R) ^ j) • G.chernMap j x) ∧
    (∀ x : M, masterAdamsEnd (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase x = 0)

/-- When all candidate weights in `G.weightSupport` have pairwise unit `k`-power
differences and `1 ≤ G.adamsBase`, `G.chernMap G.targetWeight` agrees on `isolatedProj G x`
and `x`. -/
theorem target_chern_isolatedProj_eq {G : AdamsChernGrading R M H}
    (hG : IsEquivariantChernGrading G) (hk : 1 ≤ G.adamsBase)
    (hsep : ∀ r ∈ G.weightSupport, ∀ s ∈ G.weightSupport, r ≠ s →
      IsUnit ((G.adamsBase : R) ^ r - (G.adamsBase : R) ^ s))
    (x : M) :
    G.chernMap G.targetWeight (isolatedProj G x) = G.chernMap G.targetWeight x := by
  rcases hG with ⟨hi_mem, _, hequiv, hkill⟩
  have hdecomp := sum_lagrangeAdamsProj_eq_self (G.adamsEnd G.adamsBase) G.weightSupport
    G.adamsBase hsep (hkill x)
  conv_rhs => rw [← hdecomp]
  rw [map_sum, Finset.sum_eq_single G.targetWeight]
  · rfl
  · intro r hr hri
    have heig_r := lagrangeAdamsProj_eigenvalue (G.adamsEnd G.adamsBase) G.weightSupport
      G.adamsBase hr (hkill x)
    exact cross_weight_chern_eq_zero (G.adamsEnd G.adamsBase) (G.chernMap G.targetWeight)
      G.adamsBase r G.targetWeight heig_r (hequiv G.targetWeight G.adamsBase hk _)
      (hsep r hr G.targetWeight hi_mem hri)
  · intro hnot
    exact False.elim (hnot hi_mem)

end GeneralChernIsolation

section RationalConcentration

variable {l : ℕ} [Fact (Nat.Prime l)] {M H : Type*}
  [AddCommGroup M] [Module ℚ_[l] M] [AddCommGroup H] [Module ℚ_[l] H]

/-- Over `ℚ_[l]`, every weight-`i` Adams eigenvector `x` (`ψ x = k^i • x` with `k ≥ 2`) is
annihilated by every cross-weight Adams-equivariant Chern character `ch_j` (`j ≠ i`). -/
theorem cross_weight_chern_padic_zero (ψ : Module.End ℚ_[l] M) (ch_j : M →ₗ[ℚ_[l]] H)
    {k i j : ℕ} {x : M} (hk : 2 ≤ k) (hji : j ≠ i)
    (heig : ψ x = ((k : ℚ_[l]) ^ i) • x)
    (hequiv : ch_j (ψ x) = ((k : ℚ_[l]) ^ j) • ch_j x) :
    ch_j x = 0 :=
  cross_weight_chern_eq_zero ψ ch_j k i j heig hequiv
    (isUnit_padic_pow_sub_pow l hk hji.symm)

/-- Rational Borel–Soulé single-weight concentration predicate over `ℚ_[l]`: an equivariant
Chern grading with `2 ≤ targetWeight`, `2 ≤ adamsBase`, and injective target-weight Chern
character `G.chernMap G.targetWeight`. -/
def IsRationalConcentratedGrading (G : AdamsChernGrading ℚ_[l] M H) : Prop :=
  IsEquivariantChernGrading G ∧
    2 ≤ G.targetWeight ∧
    2 ≤ G.adamsBase ∧
    Function.Injective (G.chernMap G.targetWeight)

/-- **Rational cross-weight Adams disappearance**: in any `IsRationalConcentratedGrading`,
every cross-weight Adams summand `lagrangeAdamsProj ... j x` (`j ∈ weightSupport`, `j ≠ i`)
vanishes identically. -/
theorem rational_cross_proj_eq_zero {G : AdamsChernGrading ℚ_[l] M H}
    (hG : IsRationalConcentratedGrading G) {j : ℕ}
    (hj : j ∈ G.weightSupport) (hji : j ≠ G.targetWeight) (x : M) :
    lagrangeAdamsProj (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase j x = 0 := by
  rcases hG with ⟨⟨_, _, hequiv, hkill⟩, _, hk2, hinj⟩
  have hk1 : 1 ≤ G.adamsBase := by omega
  have heig_j := lagrangeAdamsProj_eigenvalue (G.adamsEnd G.adamsBase) G.weightSupport
    G.adamsBase hj (hkill x)
  have hch_zero : G.chernMap G.targetWeight
      (lagrangeAdamsProj (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase j x) = 0 :=
    cross_weight_chern_padic_zero (G.adamsEnd G.adamsBase) (G.chernMap G.targetWeight)
      hk2 hji.symm heig_j (hequiv G.targetWeight G.adamsBase hk1 _)
  exact hinj (hch_zero.trans (map_zero _).symm)

/-- In any `IsRationalConcentratedGrading`, the target-weight projector `isolatedProj G`
acts as the identity on `M`. -/
theorem rational_isolatedProj_eq_self {G : AdamsChernGrading ℚ_[l] M H}
    (hG : IsRationalConcentratedGrading G) (x : M) :
    isolatedProj G x = x := by
  have hi_mem : G.targetWeight ∈ G.weightSupport := hG.1.1
  have hdecomp := lagrangeAdamsProj_padic_decomp (G.adamsEnd G.adamsBase) G.weightSupport
    hG.2.2.1 (hG.1.2.2.2 x)
  rw [Finset.sum_eq_single G.targetWeight] at hdecomp
  · exact hdecomp
  · intro j hj hji
    exact rational_cross_proj_eq_zero hG hj hji x
  · intro hnot
    exact False.elim (hnot hi_mem)

/-- **Soulé's rational single-weight theorem (1985 Cor. p. 534)**: in any
`IsRationalConcentratedGrading`, every Adams operation `ψ^m` (`m ≥ 1`) acts on the entire
module `M` purely by multiplication by `(m : ℚ_[l]) ^ G.targetWeight`. -/
theorem rational_pure_adams_weight {G : AdamsChernGrading ℚ_[l] M H}
    (hG : IsRationalConcentratedGrading G) {m : ℕ} (hm : 1 ≤ m) (x : M) :
    G.adamsEnd m x = ((m : ℚ_[l]) ^ G.targetWeight) • x := by
  apply hG.2.2.2
  rw [hG.1.2.2.1 G.targetWeight m hm x, map_smul]

/-- **Derived cross-weight rational Chern vanishing**: in any
`IsRationalConcentratedGrading`, every cross-weight Chern component `G.chernMap j` (`j ≠
G.targetWeight`) vanishes identically. -/
theorem rational_cross_chern_eq_zero {G : AdamsChernGrading ℚ_[l] M H}
    (hG : IsRationalConcentratedGrading G) {j : ℕ} (hji : j ≠ G.targetWeight) :
    G.chernMap j = 0 := by
  ext x
  have hk2 : 2 ≤ G.adamsBase := hG.2.2.1
  have hk1 : 1 ≤ G.adamsBase := by omega
  exact cross_weight_chern_padic_zero (G.adamsEnd G.adamsBase) (G.chernMap j)
    hk2 hji (rational_pure_adams_weight hG hk1 x) (hG.1.2.2.1 j G.adamsBase hk1 x)

/-- **Strict diagonality of Soulé's rational total Chern character**: on any
`IsRationalConcentratedGrading`, `totalChernMap G x j` vanishes outside `G.targetWeight`
and equals `G.chernMap G.targetWeight x` at `j = G.targetWeight`. -/
theorem rational_totalChern_diagonal {G : AdamsChernGrading ℚ_[l] M H}
    (hG : IsRationalConcentratedGrading G) (x : M) (j : ℕ) :
    totalChernMap G x j =
      if j = G.targetWeight then G.chernMap G.targetWeight x else 0 := by
  by_cases hj : j = G.targetWeight
  · subst hj
    simp
  · simp only [hj, ↓reduceIte, totalChernMap_apply]
    rw [rational_cross_chern_eq_zero hG hj, LinearMap.zero_apply]

/-- Injectivity of `totalChernMap G` together with vanishing of cross-weight étale
cohomology images implies `IsRationalConcentratedGrading G`. -/
theorem isRationalConcentrated_of_total {G : AdamsChernGrading ℚ_[l] M H}
    (heq : IsEquivariantChernGrading G) (hi : 2 ≤ G.targetWeight) (hk : 2 ≤ G.adamsBase)
    (htot : Function.Injective (totalChernMap G))
    (hvan : ∀ j : ℕ, j ≠ G.targetWeight → G.chernMap j = 0) :
    IsRationalConcentratedGrading G := by
  refine ⟨heq, hi, hk, fun x y hxy ↦ htot ?_⟩
  ext j
  by_cases hj : j = G.targetWeight
  · subst hj
    exact hxy
  · simp [hvan j hj]

/-- Number-field Borel–Soulé specialization: for any number field `F` and rational
concentrated grading `G` modeling `K_{2i-1}(𝓞_F[1/l]) ⊗ ℚ_l`, `𝓞 F` has `ℤ`-rank `[F : ℚ]`,
`l` is a unit in `Localization.Away (l : 𝓞 F)`, and every `ψ^m` (`m ≥ 1`) acts by `m^i`. -/
theorem numberField_rational_isolation (F : Type*) [Field F] [NumberField F]
    {G : AdamsChernGrading ℚ_[l] M H} (hG : IsRationalConcentratedGrading G) :
    Module.finrank ℤ (NumberField.RingOfIntegers F) = Module.finrank ℚ F ∧
      IsUnit (algebraMap (NumberField.RingOfIntegers F)
        (Localization.Away (l : NumberField.RingOfIntegers F))
        (l : NumberField.RingOfIntegers F)) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ x : M, G.adamsEnd m x = ((m : ℚ_[l]) ^ G.targetWeight) • x) :=
  ⟨(isUnit_prime_away_integers F l).1,
    (isUnit_prime_away_integers F l).2,
    fun _ hm x ↦ rational_pure_adams_weight hG hm x⟩

end RationalConcentration

section IntegralIsolation

variable {l : ℕ} [Fact (Nat.Prime l)] {M H : Type*}
  [AddCommGroup M] [Module ℤ_[l] M] [AddCommGroup H] [Module ℤ_[l] H]

/-- Canonical integral Soulé eigenprojector `E_{i, {0, ..., i}}(ψ^k)` over `ℤ_[l]`. -/
def souleIntegralProj (ψk : Module.End ℤ_[l] M) (k i : ℕ) : Module.End ℤ_[l] M :=
  lagrangeAdamsProj ψk (Finset.range (i + 1)) k i

/-- Over `ℤ_[l]`, under Soulé's bound `2 ≤ i`, `i + 1 < l`, and `orderOf (k : ZMod l) = l -
1`, every weight-`i` Adams eigenvector `x` is annihilated by `ch_j` for all `j + 1 < l`
with `j ≠ i`. -/
theorem cross_weight_chern_padicInt_zero (ψ : Module.End ℤ_[l] M) (ch_j : M →ₗ[ℤ_[l]] H)
    {k i j : ℕ} {x : M} (hi : 2 ≤ i) (hbound : i + 1 < l) (hj : j + 1 < l) (hji : j ≠ i)
    (hord : orderOf (k : ZMod l) = l - 1) (heig : ψ x = ((k : ℤ_[l]) ^ i) • x)
    (hequiv : ch_j (ψ x) = ((k : ℤ_[l]) ^ j) • ch_j x) :
    ch_j x = 0 :=
  cross_weight_chern_eq_zero ψ ch_j k i j heig hequiv
    (isUnit_soule_cross_weight hi hbound hord hj hji).2

/-- Soulé's integral `l`-adic isolation predicate over `ℤ_[l]` for `l > i + 1`: an
equivariant Chern grading with `targetWeight ∈ Finset.Ico 2 (l - 1)` (i.e. `2 ≤ i` and
`i + 1 < l`), full support `{0, ..., i}`, and `orderOf (adamsBase : ZMod l) = l - 1`. -/
def IsIntegralIsolatedGrading (G : AdamsChernGrading ℤ_[l] M H) : Prop :=
  IsEquivariantChernGrading G ∧
    G.targetWeight ∈ Finset.Ico 2 (l - 1) ∧
    G.weightSupport = Finset.range (G.targetWeight + 1) ∧
    orderOf (G.adamsBase : ZMod l) = l - 1

/-- For any `IsIntegralIsolatedGrading G`, `isolatedProj G` coincides with
`souleIntegralProj`. -/
theorem isolatedProj_eq_souleIntegralProj {G : AdamsChernGrading ℤ_[l] M H}
    (hG : IsIntegralIsolatedGrading G) :
    isolatedProj G = souleIntegralProj (G.adamsEnd G.adamsBase) G.adamsBase G.targetWeight := by
  rw [isolatedProj, souleIntegralProj, hG.2.2.1]

/-- **Integral idempotence (`l > i + 1`)**: for any `IsIntegralIsolatedGrading G`, the
integral Soulé projector `isolatedProj G` (`= souleIntegralProj`) is idempotent on `M`. -/
theorem integral_isolatedProj_idem {G : AdamsChernGrading ℤ_[l] M H}
    (hG : IsIntegralIsolatedGrading G) (x : M) :
    isolatedProj G (isolatedProj G x) = isolatedProj G x := by
  have hl1 : 1 < l := (Fact.out : Nat.Prime l).one_lt
  rcases hG with ⟨⟨hi_mem, _, _, hkill⟩, hIco, hsupp, hord⟩
  rcases Finset.mem_Ico.mp hIco with ⟨hi2, hlt⟩
  apply lagrangeAdamsProj_idem (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase hi_mem
  · intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hji, hj_mem⟩
    rw [hsupp, Finset.mem_range] at hj_mem
    exact (isUnit_soule_cross_weight hi2 (by omega) hord (by omega) hji).2
  · exact hkill x

/-- **Integral cross-weight orthogonality (`l > i + 1`)**: for any `j ≤ G.targetWeight`
with `j ≠ G.targetWeight`, `isolatedProj G` and the weight-`j` Adams projector mutually
annihilate each other on `M`. -/
theorem integral_cross_proj_orthog {G : AdamsChernGrading ℤ_[l] M H}
    (hG : IsIntegralIsolatedGrading G) {j : ℕ}
    (hj : j ≤ G.targetWeight) (hji : j ≠ G.targetWeight) (x : M) :
    lagrangeAdamsProj (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase j
        (isolatedProj G x) = 0 ∧
      isolatedProj G
        (lagrangeAdamsProj (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase j x) = 0 := by
  rcases hG with ⟨⟨hi_mem, _, _, hkill⟩, _, hsupp, _⟩
  have hj_mem : j ∈ G.weightSupport := by
    rw [hsupp, Finset.mem_range]
    omega
  exact ⟨lagrangeAdamsProj_orthog (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase
      hi_mem hji (hkill x),
    lagrangeAdamsProj_orthog (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase
      hj_mem hji.symm (hkill x)⟩

/-- **Integral direct-sum decomposition (`l > i + 1`)**: every `x : M` splits over `ℤ_[l]`
as the sum of its Adams weight projections across `{0, ..., G.targetWeight}`. -/
theorem integral_soule_decomp {G : AdamsChernGrading ℤ_[l] M H}
    (hG : IsIntegralIsolatedGrading G) (x : M) :
    (∑ j ∈ Finset.range (G.targetWeight + 1),
      lagrangeAdamsProj (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase j x) = x := by
  have hl1 : 1 < l := (Fact.out : Nat.Prime l).one_lt
  rcases hG with ⟨⟨_, _, _, hkill⟩, hIco, hsupp, hord⟩
  rcases Finset.mem_Ico.mp hIco with ⟨_, hlt⟩
  have hbound : G.targetWeight + 1 < l := by omega
  rw [← hsupp]
  apply sum_lagrangeAdamsProj_eq_self (G.adamsEnd G.adamsBase) G.weightSupport G.adamsBase
  · intro r hr s hs hrs
    rw [hsupp, Finset.mem_range] at hr hs
    exact isUnit_pow_sub_pow_of_soule_bound hbound hord (by omega) (by omega) hrs
  · exact hkill x

/-- **Strict diagonality of Soulé's integral total Chern character (`l > i + 1`)**: for
every weight `j` with `j + 1 < l` (in particular all `0 ≤ j ≤ G.targetWeight`),
`totalChernMap G (isolatedProj G x) j = δ_{i, j} G.chernMap G.targetWeight x`. -/
theorem integral_totalChern_diagonal {G : AdamsChernGrading ℤ_[l] M H}
    (hG : IsIntegralIsolatedGrading G) (x : M) {j : ℕ} (hj : j + 1 < l) :
    totalChernMap G (isolatedProj G x) j =
      if j = G.targetWeight then G.chernMap G.targetWeight x else 0 := by
  have hl1 : 1 < l := (Fact.out : Nat.Prime l).one_lt
  have heqG : IsEquivariantChernGrading G := hG.1
  rcases hG with ⟨⟨hi_mem, _, hequiv, hkill⟩, hIco, hsupp, hord⟩
  rcases Finset.mem_Ico.mp hIco with ⟨hi2, hlt⟩
  have hbound : G.targetWeight + 1 < l := by omega
  have hk1 : 1 ≤ G.adamsBase := by
    by_contra hk0
    have h0 : G.adamsBase = 0 := by omega
    rw [h0, Nat.cast_zero, orderOf_zero] at hord
    omega
  by_cases hji : j = G.targetWeight
  · subst hji
    simp only [↓reduceIte, totalChernMap_apply]
    apply target_chern_isolatedProj_eq heqG hk1 _ x
    intro r hr s hs hrs
    rw [hsupp, Finset.mem_range] at hr hs
    exact isUnit_pow_sub_pow_of_soule_bound hbound hord (by omega) (by omega) hrs
  · simp only [hji, ↓reduceIte, totalChernMap_apply]
    have heig := lagrangeAdamsProj_eigenvalue (G.adamsEnd G.adamsBase) G.weightSupport
      G.adamsBase hi_mem (hkill x)
    exact cross_weight_chern_padicInt_zero (G.adamsEnd G.adamsBase) (G.chernMap j)
      hi2 hbound hj hji hord heig (hequiv j G.adamsBase hk1 _)

/-- When `G.chernMap G.targetWeight` is injective on `LinearMap.range (isolatedProj G)`,
every Adams operation `ψ^m` (`1 ≤ m`) acts on the isolated weight-`i` summand `isolatedProj
G x` purely by multiplication by `(m : ℤ_[l]) ^ G.targetWeight`. -/
theorem integral_pure_adams_on_range {G : AdamsChernGrading ℤ_[l] M H}
    (hG : IsIntegralIsolatedGrading G)
    (hinj : Set.InjOn (G.chernMap G.targetWeight) (LinearMap.range (isolatedProj G)))
    {m : ℕ} (hm : 1 ≤ m) (x : M) :
    G.adamsEnd m (isolatedProj G x) =
      ((m : ℤ_[l]) ^ G.targetWeight) • isolatedProj G x := by
  have hcomm := hG.1.2.1 m G.adamsBase
  have hmem_lhs : G.adamsEnd m (isolatedProj G x) ∈ LinearMap.range (isolatedProj G) := by
    rw [isolatedProj, lagrangeAdamsProj_comm_of_comm hcomm]
    exact ⟨G.adamsEnd m x, rfl⟩
  have hmem_rhs : ((m : ℤ_[l]) ^ G.targetWeight) • isolatedProj G x ∈
      LinearMap.range (isolatedProj G) :=
    Submodule.smul_mem _ _ ⟨x, rfl⟩
  apply hinj hmem_lhs hmem_rhs
  rw [hG.1.2.2.1 G.targetWeight m hm (isolatedProj G x), map_smul]

end IntegralIsolation

/-! ### 5. Concrete Higher-Rank Ground Producers and Witness Theorems -/

/-- Scoped primality instance for `3`, enabling `ℤ_[3]` and `ℚ_[3]`. -/
scoped instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Scoped primality instance for `5`, enabling `ℤ_[5]` and `ℚ_[5]`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Scoped primality instance for `7`, enabling `ℤ_[7]` and `ℚ_[7]`. -/
scoped instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Diagonal coordinate-wise Adams endomorphism on `Fin n → R` with coordinate weight tuple
`w : Fin n → ℕ`, sending `v` at base `m` to `r ↦ (m : R)^(w r) * v r`. -/
def diagWeightEnd (R : Type*) [CommRing R] {n : ℕ} (w : Fin n → ℕ) (m : ℕ) :
    Module.End R (Fin n → R) where
  toFun v r := ((m : R) ^ w r) * v r
  map_add' u v := by
    ext r
    exact mul_add _ _ _
  map_smul' c v := by
    ext r
    simp [mul_left_comm]

/-- Pointwise evaluation of `diagWeightEnd R w m` at coordinate `r`. -/
@[scoped simp]
theorem diagWeightEnd_apply {R : Type*} [CommRing R] {n : ℕ} (w : Fin n → ℕ) (m : ℕ)
    (v : Fin n → R) (r : Fin n) :
    diagWeightEnd R w m v r = ((m : R) ^ w r) * v r :=
  rfl

/-- Pure weight-`i` coordinatewise Adams endomorphism `v r ↦ (m : R)^i * v r` on `Fin n → R`. -/
def pureWeightEnd (R : Type*) [CommRing R] (n i m : ℕ) :
    Module.End R (Fin n → R) where
  toFun v r := ((m : R) ^ i) * v r
  map_add' u v := by
    ext r
    exact mul_add _ _ _
  map_smul' c v := by
    ext r
    simp [mul_left_comm]

/-- Coordinate-filtered multi-weight Chern map on `Fin n → R`, extracting coordinates of
weight `w r = j` scaled by `scale r`. -/
def coordWeightMap (R : Type*) [CommRing R] {n : ℕ} (w : Fin n → ℕ)
    (scale : Fin n → R) (j : ℕ) : (Fin n → R) →ₗ[R] (Fin n → R) where
  toFun v r := if w r = j then scale r * v r else 0
  map_add' u v := by
    ext r
    by_cases h : w r = j
    · simp [h, mul_add]
    · simp [h]
  map_smul' c v := by
    ext r
    by_cases h : w r = j
    · simp [h, mul_left_comm]
    · simp [h]

/-- Any two diagonal Adams endomorphisms with the same weight profile commute. -/
theorem diagWeightEnd_comm (R : Type*) [CommRing R] {n : ℕ} (w : Fin n → ℕ) (m₁ m₂ : ℕ) :
    diagWeightEnd R w m₁ * diagWeightEnd R w m₂ =
      diagWeightEnd R w m₂ * diagWeightEnd R w m₁ := by
  ext v r
  simp [mul_left_comm]

/-- Polynomial evaluation at `diagWeightEnd R w k` acts coordinate-wise by `P.eval (k^(w
r))`. -/
theorem aeval_diagWeightEnd_apply (R : Type*) [CommRing R] {n : ℕ} (w : Fin n → ℕ) (k : ℕ)
    (P : Polynomial R) (v : Fin n → R) (r : Fin n) :
    (Polynomial.aeval (diagWeightEnd R w k) P v) r = P.eval ((k : R) ^ w r) * v r := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial d a =>
    simp only [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one]
    rw [smul_mul_assoc, one_mul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    have hpow : ∀ t : ℕ, ((diagWeightEnd R w k ^ t) v) r = (((k : R) ^ w r) ^ t) * v r := by
      intro t
      induction t with
      | zero => simp [one_apply_eq_self]
      | succ s hs =>
        rw [pow_succ', mul_apply_eq_comp, diagWeightEnd_apply, hs]
        ring
    rw [hpow d]
    ring

/-- Whenever every coordinate weight `w r` lies in `S`, `masterAdamsEnd (diagWeightEnd R w
k) S k` annihilates every vector `x : Fin n → R`. -/
theorem masterAdamsEnd_diagWeightEnd (R : Type*) [CommRing R] {n : ℕ} (w : Fin n → ℕ)
    (S : Finset ℕ) (k : ℕ) (hw : ∀ r : Fin n, w r ∈ S) (x : Fin n → R) :
    masterAdamsEnd (diagWeightEnd R w k) S k x = 0 := by
  ext r
  change (Polynomial.aeval (diagWeightEnd R w k) (masterAdamsPoly R S k) x) r = 0
  rw [aeval_diagWeightEnd_apply]
  have hev0 : (masterAdamsPoly R S k).eval ((k : R) ^ w r) = 0 := by
    unfold masterAdamsPoly
    rw [← Polynomial.coe_evalRingHom, map_prod]
    exact Finset.prod_eq_zero (hw r) (by simp)
  rw [hev0, zero_mul]

/-- Coordinate-wise action of `lagrangeAdamsProj` on `diagWeightEnd`: retains weight `i`
coordinates and annihilates all other coordinates in `S`. -/
theorem lagrangeAdamsProj_diagWeightEnd (R : Type*) [CommRing R] {n : ℕ} (w : Fin n → ℕ)
    (S : Finset ℕ) (k i : ℕ) (hw : ∀ r : Fin n, w r ∈ S)
    (hunit : ∀ j ∈ S.erase i, IsUnit ((k : R) ^ i - (k : R) ^ j))
    (v : Fin n → R) (r : Fin n) :
    lagrangeAdamsProj (diagWeightEnd R w k) S k i v r = if w r = i then v r else 0 := by
  change (Polynomial.aeval (diagWeightEnd R w k) (lagrangeAdamsPoly R S k i) v) r = _
  rw [aeval_diagWeightEnd_apply]
  by_cases h : w r = i
  · subst h
    simp [lagrangeAdamsPoly_eval_self S k (w r) hunit]
  · simp [h, lagrangeAdamsPoly_eval_ne S k i (hw r) h]

/-- `coordWeightMap R w scale j` is weight-`j` equivariant under `diagWeightEnd R w m`. -/
theorem coordWeightMap_equivariant (R : Type*) [CommRing R] {n : ℕ} (w : Fin n → ℕ)
    (scale : Fin n → R) (j m : ℕ) (x : Fin n → R) :
    coordWeightMap R w scale j (diagWeightEnd R w m x) =
      ((m : R) ^ j) • coordWeightMap R w scale j x := by
  ext r
  simp only [coordWeightMap, diagWeightEnd_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul]
  by_cases h : w r = j
  · subst h
    simp only [↓reduceIte]
    ring
  · simp [h]

/-- Rank-2 concrete tame Frobenius producer over `ℤ_[5]` with residue cardinality `q_v =
7`, weights `{1, 2}`, and isolated Tate twist weight `2`. -/
def tameFiveFrobGrading : TameFrobeniusGrading ℤ_[5] (Fin 2 → ℤ_[5]) where
  frobEnd := diagWeightEnd ℤ_[5] ![1, 2] 7
  frobWeights := {1, 2}
  residueCard := 7
  twistWeight := 2

/-- Rank-3 concrete tame Frobenius producer over `ℤ_[7]` with residue cardinality `q_v =
3`, weights `{1, 2, 4}`, and isolated Tate twist weight `4`. -/
def tameSevenFrobGrading : TameFrobeniusGrading ℤ_[7] (Fin 3 → ℤ_[7]) where
  frobEnd := diagWeightEnd ℤ_[7] ![1, 2, 4] 3
  frobWeights := {1, 2, 4}
  residueCard := 3
  twistWeight := 4

/-- `tameFiveFrobGrading` satisfies `IsSeparatedTameFrobenius`. -/
theorem isSeparatedTameFrobenius_five : IsSeparatedTameFrobenius tameFiveFrobGrading := by
  refine ⟨by decide, by decide, ?_,
    fun x ↦ masterAdamsEnd_diagWeightEnd ℤ_[5] ![1, 2] {1, 2} 7 (by decide) x⟩
  have hmod : ∀ j ∈ ({1, 2} : Finset ℕ), ∀ r ∈ ({1, 2} : Finset ℕ),
      j ≠ r → (7 : ZMod 5) ^ j ≠ (7 : ZMod 5) ^ r := by decide
  intro j hj r hr hjr
  exact (isUnit_pow_sub_pow_padicInt_iff 7 j r).mpr (hmod j hj r hr hjr)

/-- `tameSevenFrobGrading` satisfies `IsSeparatedTameFrobenius`. -/
theorem isSeparatedTameFrobenius_seven : IsSeparatedTameFrobenius tameSevenFrobGrading := by
  refine ⟨by decide, by decide, ?_,
    fun x ↦ masterAdamsEnd_diagWeightEnd ℤ_[7] ![1, 2, 4] {1, 2, 4} 3 (by decide) x⟩
  have hmod : ∀ j ∈ ({1, 2, 4} : Finset ℕ), ∀ r ∈ ({1, 2, 4} : Finset ℕ),
      j ≠ r → (3 : ZMod 7) ^ j ≠ (3 : ZMod 7) ^ r := by decide
  intro j hj r hr hjr
  exact (isUnit_pow_sub_pow_padicInt_iff 3 j r).mpr (hmod j hj r hr hjr)

/-- Ground evaluation of `tameFrobProj` on `tameFiveFrobGrading`: `![1, 1]` maps to `![0, 1]`. -/
theorem tameFiveFrob_eval :
    tameFrobProj tameFiveFrobGrading ![1, 1] = ![0, 1] := by
  funext r
  have hu : ∀ j ∈ ({1, 2} : Finset ℕ).erase 2,
      IsUnit ((7 : ℤ_[5]) ^ 2 - (7 : ℤ_[5]) ^ j) := fun j hj ↦ by
    rcases Finset.mem_erase.mp hj with ⟨hj2, hjw⟩
    exact isSeparatedTameFrobenius_five.2.2.1 2 (by decide) j hjw hj2.symm
  change lagrangeAdamsProj (diagWeightEnd ℤ_[5] ![1, 2] 7) {1, 2} 7 2 ![1, 1] r = _
  rw [lagrangeAdamsProj_diagWeightEnd ℤ_[5] ![1, 2] {1, 2} 7 2 (by decide) hu]
  fin_cases r
  · simp
  · simp

/-- Ground evaluation of `tameFrobProj` on `tameSevenFrobGrading`: `![1, 1, 1]` maps to
`![0, 0, 1]`. -/
theorem tameSevenFrob_eval :
    tameFrobProj tameSevenFrobGrading ![1, 1, 1] = ![0, 0, 1] := by
  funext r
  have hu : ∀ j ∈ ({1, 2, 4} : Finset ℕ).erase 4,
      IsUnit ((3 : ℤ_[7]) ^ 4 - (3 : ℤ_[7]) ^ j) := fun j hj ↦ by
    rcases Finset.mem_erase.mp hj with ⟨hj4, hjw⟩
    exact isSeparatedTameFrobenius_seven.2.2.1 4 (by decide) j hjw hj4.symm
  change lagrangeAdamsProj (diagWeightEnd ℤ_[7] ![1, 2, 4] 3) {1, 2, 4} 3 4 ![1, 1, 1] r = _
  rw [lagrangeAdamsProj_diagWeightEnd ℤ_[7] ![1, 2, 4] {1, 2, 4} 3 4 (by decide) hu]
  fin_cases r
  · simp
  · simp
  · simp

/-- Residue `3 : ZMod 5` is a primitive root modulo `5` of multiplicative order `4`. -/
theorem orderOf_three_zmod_five : orderOf (3 : ZMod 5) = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm4 hm0 ↦ ?_⟩
  interval_cases m
  · decide
  · decide
  · decide

/-- Residue `5 : ZMod 7` is a primitive root modulo `7` of multiplicative order `6`. -/
theorem orderOf_five_zmod_seven : orderOf (5 : ZMod 7) = 6 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨by decide, fun m hm6 hm0 ↦ ?_⟩
  interval_cases m
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Concrete rank-2 integral Soulé grading over `ℤ_[5]` at weight `i = 2` (`2 + 1 < 5`),
primitive Adams base `k = 3`, and multi-weight components on `{1, 2} ⊆ {0, 1, 2}`. -/
def padicFiveGrading : AdamsChernGrading ℤ_[5] (Fin 2 → ℤ_[5]) (Fin 2 → ℤ_[5]) where
  adamsEnd := diagWeightEnd ℤ_[5] ![1, 2]
  chernMap := coordWeightMap ℤ_[5] ![1, 2] ![2, 3]
  weightSupport := Finset.range 3
  adamsBase := 3
  targetWeight := 2

/-- Concrete rank-3 integral Soulé grading over `ℤ_[7]` at weight `i = 4` (`4 + 1 < 7`),
primitive Adams base `k = 5`, and multi-weight components on `{2, 3, 4} ⊆ {0, ..., 4}`. -/
def padicSevenGrading : AdamsChernGrading ℤ_[7] (Fin 3 → ℤ_[7]) (Fin 3 → ℤ_[7]) where
  adamsEnd := diagWeightEnd ℤ_[7] ![2, 3, 4]
  chernMap := coordWeightMap ℤ_[7] ![2, 3, 4] ![2, 3, 5]
  weightSupport := Finset.range 5
  adamsBase := 5
  targetWeight := 4

/-- `padicFiveGrading` satisfies `IsEquivariantChernGrading`. -/
theorem isEquivariantChernGrading_five : IsEquivariantChernGrading padicFiveGrading :=
  ⟨by decide, diagWeightEnd_comm ℤ_[5] ![1, 2],
    fun j m _ x ↦ coordWeightMap_equivariant ℤ_[5] ![1, 2] ![2, 3] j m x,
    fun x ↦ masterAdamsEnd_diagWeightEnd ℤ_[5] ![1, 2] (Finset.range 3) 3 (by decide) x⟩

/-- `padicSevenGrading` satisfies `IsEquivariantChernGrading`. -/
theorem isEquivariantChernGrading_seven : IsEquivariantChernGrading padicSevenGrading :=
  ⟨by decide, diagWeightEnd_comm ℤ_[7] ![2, 3, 4],
    fun j m _ x ↦ coordWeightMap_equivariant ℤ_[7] ![2, 3, 4] ![2, 3, 5] j m x,
    fun x ↦ masterAdamsEnd_diagWeightEnd ℤ_[7] ![2, 3, 4] (Finset.range 5) 5 (by decide) x⟩

/-- `padicFiveGrading` satisfies `IsIntegralIsolatedGrading` (`l = 5, i = 2`). -/
theorem isIntegralIsolatedGrading_five : IsIntegralIsolatedGrading padicFiveGrading :=
  ⟨isEquivariantChernGrading_five, by decide, rfl, orderOf_three_zmod_five⟩

/-- `padicSevenGrading` satisfies `IsIntegralIsolatedGrading` (`l = 7, i = 4`). -/
theorem isIntegralIsolatedGrading_seven : IsIntegralIsolatedGrading padicSevenGrading :=
  ⟨isEquivariantChernGrading_seven, by decide, rfl, orderOf_five_zmod_seven⟩

/-- Ground witness on `padicFiveGrading`: `![1, 1]` has nonzero weight-1 Chern image before
isolation, whereas after `isolatedProj` weight-1 vanishes and weight-2 equals `![0, 3]`. -/
theorem padicFiveGrading_diagonal_eval :
    padicFiveGrading.chernMap 1 ![1, 1] ≠ 0 ∧
      totalChernMap padicFiveGrading (isolatedProj padicFiveGrading ![1, 1]) 1 = 0 ∧
      totalChernMap padicFiveGrading (isolatedProj padicFiveGrading ![1, 1]) 2 = ![0, 3] := by
  refine ⟨fun h0 ↦ ?_, ?_, ?_⟩
  · have hc := congrFun h0 0
    simp only [padicFiveGrading, coordWeightMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, ↓reduceIte, mul_one, Pi.zero_apply] at hc
    exact absurd hc (by norm_num)
  · simpa [padicFiveGrading] using
      integral_totalChern_diagonal isIntegralIsolatedGrading_five ![1, 1] (j := 1) (by decide)
  · rw [integral_totalChern_diagonal isIntegralIsolatedGrading_five ![1, 1]
      (j := 2) (by decide)]
    simp only [padicFiveGrading, ↓reduceIte, coordWeightMap, LinearMap.coe_mk, AddHom.coe_mk]
    ext r
    fin_cases r
    · simp
    · simp

/-- Prior to isolation, `![1, 2, 3]` in `padicSevenGrading` has nonzero cross-weight-2 and
cross-weight-3 Chern images. -/
theorem padicSevenGrading_pre_eval :
    padicSevenGrading.chernMap 2 ![1, 2, 3] ≠ 0 ∧
      padicSevenGrading.chernMap 3 ![1, 2, 3] ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hc := congrFun h0 0
    simp only [padicSevenGrading, coordWeightMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, ↓reduceIte, mul_one, Pi.zero_apply] at hc
    exact absurd hc (by norm_num)
  · have hc := congrFun h0 1
    simp only [padicSevenGrading, coordWeightMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, Pi.zero_apply] at hc
    exact absurd hc (by norm_num)

/-- After `isolatedProj` on `padicSevenGrading`, cross-weights `2` and `3` vanish and
weight `4` equals `![0, 0, 15]`. -/
theorem padicSevenGrading_diagonal_eval :
    totalChernMap padicSevenGrading (isolatedProj padicSevenGrading ![1, 2, 3]) 2 = 0 ∧
      totalChernMap padicSevenGrading (isolatedProj padicSevenGrading ![1, 2, 3]) 3 = 0 ∧
      totalChernMap padicSevenGrading (isolatedProj padicSevenGrading ![1, 2, 3]) 4 =
        ![0, 0, 15] := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [padicSevenGrading] using
      integral_totalChern_diagonal isIntegralIsolatedGrading_seven
        ![1, 2, 3] (j := 2) (by decide)
  · simpa [padicSevenGrading] using
      integral_totalChern_diagonal isIntegralIsolatedGrading_seven
        ![1, 2, 3] (j := 3) (by decide)
  · rw [integral_totalChern_diagonal isIntegralIsolatedGrading_seven ![1, 2, 3]
      (j := 4) (by decide)]
    simp only [padicSevenGrading, ↓reduceIte, coordWeightMap, LinearMap.coe_mk, AddHom.coe_mk]
    ext r
    fin_cases r
    · simp
    · simp
    · norm_num

/-- Concrete rank-2 rational concentrated grading over `ℚ_[5]` in weight `i = 3`, `k = 2`. -/
def ratFiveOddKGrading : AdamsChernGrading ℚ_[5] (Fin 2 → ℚ_[5]) (Fin 2 → ℚ_[5]) where
  adamsEnd := pureWeightEnd ℚ_[5] 2 3
  chernMap j := if j = 3 then diagWeightEnd ℚ_[5] ![1, 2] 2 else 0
  weightSupport := {1, 2, 3}
  adamsBase := 2
  targetWeight := 3

/-- Concrete rank-3 rational concentrated grading over `ℚ_[7]` in weight `i = 5`, `k = 3`. -/
def ratSevenOddKGrading : AdamsChernGrading ℚ_[7] (Fin 3 → ℚ_[7]) (Fin 3 → ℚ_[7]) where
  adamsEnd := pureWeightEnd ℚ_[7] 3 5
  chernMap j := if j = 5 then diagWeightEnd ℚ_[7] ![1, 2, 3] 3 else 0
  weightSupport := {2, 4, 5}
  adamsBase := 3
  targetWeight := 5

/-- `ratFiveOddKGrading` satisfies `IsEquivariantChernGrading`. -/
theorem isEquivariantChern_ratFive : IsEquivariantChernGrading ratFiveOddKGrading := by
  refine ⟨by decide, fun m n ↦ ?_, fun j m _ x ↦ ?_, fun x ↦ ?_⟩
  · ext v r
    simp [ratFiveOddKGrading, pureWeightEnd, mul_left_comm]
  · by_cases hj : j = 3
    · subst hj
      ext r
      simp [ratFiveOddKGrading, pureWeightEnd, mul_left_comm]
    · simp [ratFiveOddKGrading, hj]
  · have hev : (masterAdamsPoly ℚ_[5] {1, 2, 3} 2).eval ((2 : ℚ_[5]) ^ 3) = 0 := by
      unfold masterAdamsPoly
      rw [← Polynomial.coe_evalRingHom, map_prod]
      exact Finset.prod_eq_zero (by decide : 3 ∈ ({1, 2, 3} : Finset ℕ)) (by simp)
    have heig : pureWeightEnd ℚ_[5] 2 3 2 x = ((2 : ℚ_[5]) ^ 3) • x := by
      ext r
      simp [pureWeightEnd]
    change (Polynomial.aeval (pureWeightEnd ℚ_[5] 2 3 2)
      (masterAdamsPoly ℚ_[5] {1, 2, 3} 2)) x = 0
    rw [aeval_end_apply_of_eigenvec _ _ heig, hev, zero_smul]

/-- `ratSevenOddKGrading` satisfies `IsEquivariantChernGrading`. -/
theorem isEquivariantChern_ratSeven : IsEquivariantChernGrading ratSevenOddKGrading := by
  refine ⟨by decide, fun m n ↦ ?_, fun j m _ x ↦ ?_, fun x ↦ ?_⟩
  · ext v r
    simp [ratSevenOddKGrading, pureWeightEnd, mul_left_comm]
  · by_cases hj : j = 5
    · subst hj
      ext r
      simp [ratSevenOddKGrading, pureWeightEnd, mul_left_comm]
    · simp [ratSevenOddKGrading, hj]
  · have hev : (masterAdamsPoly ℚ_[7] {2, 4, 5} 3).eval ((3 : ℚ_[7]) ^ 5) = 0 := by
      unfold masterAdamsPoly
      rw [← Polynomial.coe_evalRingHom, map_prod]
      exact Finset.prod_eq_zero (by decide : 5 ∈ ({2, 4, 5} : Finset ℕ)) (by simp)
    have heig : pureWeightEnd ℚ_[7] 3 5 3 x = ((3 : ℚ_[7]) ^ 5) • x := by
      ext r
      simp [pureWeightEnd]
    change (Polynomial.aeval (pureWeightEnd ℚ_[7] 3 5 3)
      (masterAdamsPoly ℚ_[7] {2, 4, 5} 3)) x = 0
    rw [aeval_end_apply_of_eigenvec _ _ heig, hev, zero_smul]

/-- `ratFiveOddKGrading` satisfies `IsRationalConcentratedGrading`. -/
theorem isRationalConcentrated_five : IsRationalConcentratedGrading ratFiveOddKGrading := by
  refine ⟨isEquivariantChern_ratFive, by decide, by decide, fun u v huv ↦ ?_⟩
  simp only [ratFiveOddKGrading, ↓reduceIte] at huv
  ext r
  have hr := congrFun huv r
  simp only [diagWeightEnd_apply] at hr
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hr

/-- `ratSevenOddKGrading` satisfies `IsRationalConcentratedGrading`. -/
theorem isRationalConcentrated_seven : IsRationalConcentratedGrading ratSevenOddKGrading := by
  refine ⟨isEquivariantChern_ratSeven, by decide, by decide, fun u v huv ↦ ?_⟩
  simp only [ratSevenOddKGrading, ↓reduceIte] at huv
  ext r
  have hr := congrFun huv r
  simp only [diagWeightEnd_apply] at hr
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hr

/-- Ground evaluation on `ratFiveOddKGrading`: cross-weight projector `j = 1` vanishes on
`![1, 2]`, while `ψ^2 ![1, 2] = ![8, 16]`. -/
theorem ratFiveOddKGrading_eval :
    lagrangeAdamsProj (ratFiveOddKGrading.adamsEnd 2) ratFiveOddKGrading.weightSupport 2 1
        ![1, 2] = 0 ∧
      ratFiveOddKGrading.adamsEnd 2 ![1, 2] = ![8, 16] := by
  refine ⟨rational_cross_proj_eq_zero isRationalConcentrated_five (by decide) (by decide)
    ![1, 2], ?_⟩
  rw [rational_pure_adams_weight isRationalConcentrated_five (by decide : 1 ≤ 2) ![1, 2]]
  ext r
  fin_cases r
  · norm_num [ratFiveOddKGrading]
  · norm_num [ratFiveOddKGrading]

/-- Ground evaluation on `ratSevenOddKGrading`: cross-weight projector `j = 2` vanishes on
`![1, 0, 2]`, while `ψ^2 ![1, 0, 2] = ![32, 0, 64]`. -/
theorem ratSevenOddKGrading_eval :
    lagrangeAdamsProj (ratSevenOddKGrading.adamsEnd 3) ratSevenOddKGrading.weightSupport 3 2
        ![1, 0, 2] = 0 ∧
      ratSevenOddKGrading.adamsEnd 2 ![1, 0, 2] = ![32, 0, 64] := by
  refine ⟨rational_cross_proj_eq_zero isRationalConcentrated_seven (by decide) (by decide)
    ![1, 0, 2], ?_⟩
  rw [rational_pure_adams_weight isRationalConcentrated_seven (by decide : 1 ≤ 2) ![1, 0, 2]]
  ext r
  fin_cases r
  · norm_num [ratSevenOddKGrading]
  · norm_num [ratSevenOddKGrading]
  · norm_num [ratSevenOddKGrading]

/-! ### 6. Sharpness Counterexamples: `l = i + 1` Collision and Base `k = 1` -/

/-- **Fermat collision at `i = l - 1`**: `IsCoprime k l` implies non-unit denominator. -/
theorem not_isUnit_fermat_collision {l : ℕ} [hp : Fact (Nat.Prime l)] {k : ℤ}
    (hcop : IsCoprime k (l : ℤ)) :
    (k : ZMod l) ^ (l - 1) - (k : ZMod l) ^ 0 = 0 ∧
      ¬ IsUnit ((k : ℤ_[l]) ^ (l - 1) - (k : ℤ_[l]) ^ 0) := by
  have hk_ne : (k : ZMod l) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff _ l,
      ← (Nat.prime_iff_prime_int.mp hp.out).coprime_iff_not_dvd]
    exact hcop.symm
  have hfermat : (k : ZMod l) ^ (l - 1) - (k : ZMod l) ^ 0 = 0 := by
    rw [ZMod.pow_card_sub_one_eq_one hk_ne, pow_zero, sub_self]
  refine ⟨hfermat, ?_⟩
  rw [isUnit_padicInt_iff_toZMod, map_sub, map_pow, map_pow, map_intCast, hfermat]
  exact not_not.mpr rfl

/-- **Positive-weight mod-`(l - 1)` collision**: for `1 ≤ j ≤ i`, `l - 1 ∣ i - j`, and every
`k : ℤ`, `¬ IsUnit ((k : ℤ_[l])^i - (k : ℤ_[l])^j)`. -/
theorem not_isUnit_congruent_pos_weights {l i j : ℕ} [Fact (Nat.Prime l)]
    (hj1 : 1 ≤ j) (hji : j ≤ i) (hdvd : l - 1 ∣ i - j) (k : ℤ) :
    ¬ IsUnit ((k : ℤ_[l]) ^ i - (k : ℤ_[l]) ^ j) := by
  rw [isUnit_padicInt_iff_toZMod, map_sub, map_pow, map_pow, map_intCast, not_ne_iff,
    sub_eq_zero]
  by_cases hk0 : (k : ZMod l) = 0
  · rw [hk0, zero_pow (by omega), zero_pow (by omega)]
  · rcases hdvd with ⟨q, hq⟩
    rw [show i = j + (l - 1) * q by omega, pow_add, pow_mul,
      ZMod.pow_card_sub_one_eq_one hk0, one_pow, mul_one]

/-- **Sharpness at `l = 5, i = 4` (`5 = i + 1`)** over `ℤ_[5]`. -/
theorem sharpness_padicInt_five_four :
    (∀ k : ℤ, IsCoprime k 5 →
      (k : ZMod 5) ^ 4 - (k : ZMod 5) ^ 0 = 0 ∧
        ¬ IsUnit ((k : ℤ_[5]) ^ 4 - (k : ℤ_[5]) ^ 0)) ∧
      (∀ k : ℤ, ¬ IsUnit ((k : ℤ_[5]) ^ 5 - (k : ℤ_[5]) ^ 1)) :=
  ⟨fun _ hcop ↦ not_isUnit_fermat_collision (l := 5) hcop,
    fun k ↦ not_isUnit_congruent_pos_weights (l := 5) (i := 5) (j := 1)
      (by decide) (by decide) (by decide) k⟩

/-- **Sharpness at `l = 3, i = 2` (`3 = i + 1`)** and weight-`3 ≡ 1 (mod 2)` collapse. -/
theorem sharpness_padicInt_three_two {M : Type*} [AddCommGroup M] [Module ℤ_[3] M]
    (ψ : Module.End ℤ_[3] M) (n : ℕ) :
    (∀ k : ℤ, IsCoprime k 3 →
      (k : ZMod 3) ^ 2 - (k : ZMod 3) ^ 0 = 0 ∧
        ¬ IsUnit ((k : ℤ_[3]) ^ 2 - (k : ℤ_[3]) ^ 0)) ∧
      (∀ k : ℤ, ¬ IsUnit ((k : ℤ_[3]) ^ 3 - (k : ℤ_[3]) ^ 1)) ∧
      lagrangeAdamsProj ψ {1, 3} n 3 = 0 := by
  refine ⟨fun _ hcop ↦ not_isUnit_fermat_collision (l := 3) hcop,
    fun k ↦ not_isUnit_congruent_pos_weights (l := 3) (i := 3) (j := 1)
      (by decide) (by decide) (by decide) k, ?_⟩
  have hnu : ¬ IsUnit ((n : ℤ_[3]) ^ 3 - (n : ℤ_[3]) ^ 1) := by
    simpa using not_isUnit_congruent_pos_weights (l := 3) (i := 3) (j := 1)
      (by decide) (by decide) (by decide) (n : ℤ)
  have herase : ({1, 3} : Finset ℕ).erase 3 = {1} := by decide
  unfold lagrangeAdamsProj lagrangeAdamsPoly
  rw [herase, Finset.prod_singleton, Ring.inverse_non_unit _ hnu,
    map_zero, zero_mul, map_zero]

/-- **Sharpness of `2 ≤ k` at degenerate base `k = 1`** over `ℚ_[l]`. -/
theorem sharpness_base_one_padic {l : ℕ} [Fact (Nat.Prime l)] {M : Type*}
    [AddCommGroup M] [Module ℚ_[l] M] (ψ : Module.End ℚ_[l] M) (S : Finset ℕ) {i j : ℕ}
    (hjS : j ∈ S) (hji : j ≠ i) :
    (1 : ℚ_[l]) ^ i - (1 : ℚ_[l]) ^ j = 0 ∧
      ¬ IsUnit ((1 : ℚ_[l]) ^ i - (1 : ℚ_[l]) ^ j) ∧
      lagrangeAdamsProj ψ S 1 i = 0 := by
  have hzero : (1 : ℚ_[l]) ^ i - (1 : ℚ_[l]) ^ j = 0 := by simp
  refine ⟨hzero, hzero ▸ not_isUnit_zero, ?_⟩
  have hpoly0 : lagrangeAdamsPoly ℚ_[l] S 1 i = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, hjS⟩) (by simp)
  unfold lagrangeAdamsProj
  rw [hpoly0, map_zero]

/-- Ground instantiation of degenerate-base `k = 1` failure over `ℚ_[5]` and `ℚ_[7]`. -/
theorem sharpness_base_one_five_seven :
    ¬ IsUnit ((1 : ℚ_[5]) ^ 3 - (1 : ℚ_[5]) ^ 1) ∧
      ¬ IsUnit ((1 : ℚ_[7]) ^ 5 - (1 : ℚ_[7]) ^ 2) := by
  simp

end NumberTheory.AlgebraicKTheory.SingleWeightIsolation
