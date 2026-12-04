module

public import PaperLib.RingTheory.PowerSeries.Ideal
public import PaperLib.RingTheory.Ideal.StrongFiniteType.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Set.Countable
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Extended Strong Finite Type Ideals and Formal Power Series Radicals

This module establishes the extension and formal power series radical theory of strong finite
type (SFT) ideals over commutative rings, all proved under standard Lean axioms:

1. **Bounded elementwise nilpotency under extension and power series formation**: for an ideal
   `J` of a commutative ring `A` satisfying `x ^ N = 0` for all `x ∈ J` (`N ≥ 1`), multilinear
   polarization yields `(N! : A) * ∏ i, x i = 0` and `(N! : A) * z = 0` for all `z ∈ J ^ N`
   (`PaperLib.Ideal.factorial_mul_prod_eq_zero_of_pow_eq_zero`,
   `PaperLib.Ideal.factorial_mul_eq_zero_of_mem_pow`,
   `PaperLib.Ideal.span_factorial_mul_pow_eq_bot`). Combined with prime-power binomial
   decomposition modulo `p • K` (`PaperLib.Ideal.sum_pow_prime_pow_sub_mem_mulLeft`), every
   element of an arbitrary ring extension `J.map ψ` or coefficientwise power series ideal
   `J.powerSeriesCoeff` is nilpotent of uniform exponent `N * m ^ N` whenever `m ≥ 1` annihilates
   `J ^ N`, and unconditionally of exponent `N * (N!) ^ N`.
2. **Coykendall–Dutta extension theorem**: for any ring homomorphism `φ : R →+* S` between
   commutative rings and any SFT ideal `I` of `R`, the extended ideal `I.map φ` is SFT in `S`
   (`PaperLib.Ideal.IsSFT.map`), with specializations to polynomial rings
   (`PaperLib.Ideal.IsSFT.map_polynomial_C`, `PaperLib.Ideal.IsSFT.map_mvPolynomial_C`), power
   series rings (`PaperLib.Ideal.IsSFT.map_powerSeries_C`,
   `PaperLib.Ideal.IsSFT.map_mvPowerSeries_C`), and arbitrary `R`-algebras
   (`PaperLib.Ideal.IsSFT.algebraMap`).
3. **Arnold's power series radical theorem**: if `I` is an SFT ideal of `R`, then some uniform
   positive power of every element of `I.powerSeriesCoeff` lies in `B.map PowerSeries.C` for a
   finitely generated subideal `B ≤ I` (`PaperLib.Ideal.IsSFT.exists_fg_pow_mem_map_powerSeries_C`),
   implying `I.powerSeriesCoeff ≤ (I.map PowerSeries.C).radical`
   (`PaperLib.Ideal.IsSFT.powerSeriesCoeff_le_radical_map_C`), and equality when `I` is radical or
   prime (`PaperLib.Ideal.IsSFT.powerSeriesCoeff_eq_radical_map_C_of_isRadical`,
   `PaperLib.Ideal.IsSFT.powerSeriesCoeff_eq_radical_map_C_of_isPrime`,
   `PaperLib.Ring.IsSFT.powerSeriesCoeff_eq_radical_map_C`).
4. **Single-prime counterexample**: an explicit non-SFT Boolean subring of `Set ℕ → ZMod 2`
   containing a maximal ideal `P` that is not SFT despite satisfying
   `P.powerSeriesCoeff = P.map PowerSeries.C = (P.map PowerSeries.C).radical`, together with an
   ultrafilter prime `Q` failing radical equality
   (`PaperLib.Ideal.exists_isPrime_powerSeriesCoeff_eq_radical_map_C_not_isSFT`).

## Main results

* `PaperLib.Ideal.factorial_mul_prod_eq_zero_of_pow_eq_zero`,
  `PaperLib.Ideal.factorial_mul_eq_zero_of_mem_pow`,
  `PaperLib.Ideal.span_factorial_mul_pow_eq_bot`.
* `PaperLib.Ideal.sum_pow_prime_pow_sub_mem_mulLeft`,
  `PaperLib.Ideal.exists_mem_map_pow_prime_pow_eq_mul`,
  `PaperLib.Ideal.exists_mem_powerSeriesCoeff_pow_prime_pow_eq_mul`.
* `PaperLib.Ideal.map_pow_mul_pow_eq_zero_of_mul_pow_eq_zero`,
  `PaperLib.Ideal.powerSeriesCoeff_pow_mul_pow_eq_zero_of_mul_pow_eq_zero`,
  `PaperLib.Ideal.map_pow_mul_factorial_pow_eq_zero`,
  `PaperLib.Ideal.powerSeriesCoeff_pow_mul_factorial_pow_eq_zero`.
* `PaperLib.Ideal.pow_mul_factorial_pow_mem_map_of_pow_mem`, `PaperLib.Ideal.IsSFT.map`,
  `PaperLib.Ideal.IsSFT.map_polynomial_C`, `PaperLib.Ideal.IsSFT.map_mvPolynomial_C`,
  `PaperLib.Ideal.IsSFT.map_powerSeries_C`, `PaperLib.Ideal.IsSFT.map_mvPowerSeries_C`,
  `PaperLib.Ideal.IsSFT.algebraMap`.
* `PaperLib.Ideal.pow_mul_factorial_pow_mem_map_powerSeries_C_of_pow_mem`,
  `PaperLib.Ideal.IsSFT.exists_fg_pow_mem_map_powerSeries_C`,
  `PaperLib.Ideal.IsSFT.powerSeriesCoeff_le_radical_map_C`,
  `PaperLib.Ideal.IsRadical.powerSeriesCoeff`,
  `PaperLib.Ideal.IsSFT.powerSeriesCoeff_eq_radical_map_C_of_isRadical`,
  `PaperLib.Ideal.IsSFT.powerSeriesCoeff_eq_radical_map_C_of_isPrime`,
  `PaperLib.Ring.IsSFT.powerSeriesCoeff_eq_radical_map_C`.
* `PaperLib.Ideal.exists_isPrime_powerSeriesCoeff_eq_radical_map_C_not_isSFT`.

## References

* Jimmy T. Arnold, *Krull Dimension in Power Series Rings*, Transactions of the American
  Mathematical Society, 1973, `doi:10.1090/s0002-9947-1973-0316451-8`.
* Nicolas Bourbaki, *Commutative Algebra. Chapters 1--7*, Elements of Mathematics, Springer,
  Berlin, 1989, `ISBN 3-540-19371-5`.
* John T. Condo, Jim Coykendall, and David E. Dobbs, *Formal power series rings over
  zero-dimensional SFT-rings*, Communications in Algebra, 1996, `doi:10.1080/00927879608542649`.
* Robert Gilmer, *Multiplicative Ideal Theory*, Queen's University, Kingston, Ontario, 1968.
* Hideyuki Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics,
  vol. 8, Cambridge University Press, 1987, `ISBN 978-1-139-17176-2`,
  `doi:10.1017/cbo9781139171762`.
-/

public section

open scoped Polynomial PowerSeries

/-! ### 1. Bounded Elementwise Nilpotency for Extensions and Power Series -/

section IdealSection

open Ideal

namespace PaperLib.Ideal

section Polarization

private lemma polarization_mul_eq_factorial_mul_prod {A : Type*} [CommRing A] (N : ℕ)
    (x : Fin N → A) :
    ∑ S : Finset (Fin N), (-1 : A) ^ S.card * (∑ i ∈ Sᶜ, x i) ^ N =
      (N.factorial : A) * ∏ i : Fin N, x i := by
  have hpol := MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl
    (MultilinearMap.mkPiRing A (Fin N) (1 : A)) x
  simp only [MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hpol
  have hrhs : ∑ σ : Equiv.Perm (Fin N), ∏ i : Fin N, x (σ i) =
      (N.factorial : A) * ∏ i : Fin N, x i := by
    have hterm : ∀ σ : Equiv.Perm (Fin N), ∏ i : Fin N, x (σ i) = ∏ i : Fin N, x i :=
      fun σ ↦ Equiv.prod_comp σ x
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  exact hpol.trans hrhs

private lemma pow_le_of_prod_mem {A : Type*} [CommSemiring A] (J K : Ideal A) :
    ∀ k : ℕ, (∀ f : Fin k → A, (∀ i, f i ∈ J) → (∏ i, f i) ∈ K) → J ^ k ≤ K
  | 0, h => by
    rw [pow_zero, one_eq_top, top_le_iff, eq_top_iff_one]
    simpa using h Fin.elim0 fun i ↦ Fin.elim0 i
  | k + 1, h => by
    rw [pow_succ, mul_le]
    intro a ha b hb
    have ha' : a ∈ K.colon (span {b}) := by
      refine pow_le_of_prod_mem J (K.colon (span {b})) k (fun g hg ↦ ?_) ha
      rw [mem_colon_span_singleton]
      have hsnoc : (∏ i : Fin (k + 1), Fin.snoc g b i) ∈ K := by
        refine h (Fin.snoc g b) fun i ↦ ?_
        induction i using Fin.lastCases with
        | last => simpa using hb
        | cast j => simpa using hg j
      simpa [Fin.prod_univ_castSucc] using hsnoc
    exact mem_colon_span_singleton.mp ha'

/-- **Polarization bound (elementwise form)**: if every element `x ∈ J` of an ideal `J` in a
commutative ring `A` satisfies `x ^ N = 0` (`1 ≤ N`), then `(N! : A) * ∏ i, x i = 0` for every
`N`-tuple `x : Fin N → A` with entries in `J`. -/
theorem factorial_mul_prod_eq_zero_of_pow_eq_zero {A : Type*} [CommRing A] {J : Ideal A}
    {N : ℕ} (hN : 1 ≤ N) (hJ : ∀ x ∈ J, x ^ N = 0) (x : Fin N → A) (hx : ∀ i, x i ∈ J) :
    (N.factorial : A) * ∏ i : Fin N, x i = 0 := by
  rw [← polarization_mul_eq_factorial_mul_prod N x]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  by_cases hS : Sᶜ = ∅
  · rw [hS, Finset.sum_empty, zero_pow (by omega), mul_zero]
  · rw [hJ _ (J.sum_mem fun i _ ↦ hx i), mul_zero]

/-- **Polarization bound (ideal-power form)**: if every element `x ∈ J` of an ideal `J` in a
commutative ring `A` satisfies `x ^ N = 0` (`1 ≤ N`), then `(N! : A) * z = 0` for every
`z ∈ J ^ N`. -/
theorem factorial_mul_eq_zero_of_mem_pow {A : Type*} [CommRing A] {J : Ideal A}
    {N : ℕ} (hN : 1 ≤ N) (hJ : ∀ x ∈ J, x ^ N = 0) {z : A} (hz : z ∈ J ^ N) :
    (N.factorial : A) * z = 0 := by
  let K : Ideal A := (⊥ : Ideal A).colon (span {(N.factorial : A)})
  have hle : J ^ N ≤ K := pow_le_of_prod_mem J K N fun x hx ↦ by
    rw [mem_colon_span_singleton, mem_bot, mul_comm]
    exact factorial_mul_prod_eq_zero_of_pow_eq_zero hN hJ x hx
  have hzK : z ∈ K := hle hz
  rw [mem_colon_span_singleton, mem_bot, mul_comm] at hzK
  exact hzK

/-- Ideal-product form of the polarization bound: `Ideal.span {(N! : A)} * J ^ N = ⊥` whenever
`x ^ N = 0` for all `x ∈ J` (`1 ≤ N`). -/
theorem span_factorial_mul_pow_eq_bot {A : Type*} [CommRing A] {J : Ideal A}
    {N : ℕ} (hN : 1 ≤ N) (hJ : ∀ x ∈ J, x ^ N = 0) :
    span {(N.factorial : A)} * J ^ N = ⊥ := by
  rw [eq_bot_iff, mul_le]
  intro a ha z hz
  rw [mem_span_singleton] at ha
  obtain ⟨r, rfl⟩ := ha
  rw [mem_bot]
  calc (N.factorial : A) * r * z
      = r * ((N.factorial : A) * z) := by ring
    _ = 0 := by rw [factorial_mul_eq_zero_of_mem_pow hN hJ hz, mul_zero]

end Polarization

section PrimePowerDecomposition

private lemma add_pow_prime_sub_mem {R' : Type*} [CommRing R'] (K : Ideal R') {p : ℕ}
    (hp : p.Prime) {a : R'} (ha : a ∈ K) (b : R') :
    (a + b) ^ p - a ^ p - b ^ p ∈ Submodule.map (LinearMap.mulLeft R' (p : R')) K := by
  have hp_pos : 0 < p := hp.pos
  have hexp : (a + b) ^ p - a ^ p - b ^ p =
      ∑ m ∈ Finset.Ico 1 p, a ^ m * b ^ (p - m) * (p.choose m : R') := by
    rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_one, mul_one]
    have hsplit : Finset.range p = insert 0 (Finset.Ico 1 p) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), pow_zero, one_mul, tsub_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  rw [hexp]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [Finset.mem_Ico] at hm
  obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega) hm.2
  refine ⟨a ^ m * b ^ (p - m) * (c : R'), ?_, ?_⟩
  · exact K.mul_mem_right _ (K.mul_mem_right _ (K.pow_mem_of_mem ha m hm.1))
  · change (p : R') * (a ^ m * b ^ (p - m) * (c : R')) = a ^ m * b ^ (p - m) * (p.choose m : R')
    rw [hc, Nat.cast_mul]
    ring

private lemma sum_pow_prime_sub_mem {R' ι : Type*} [CommRing R'] (K : Ideal R') {p : ℕ}
    (hp : p.Prime) (s : Finset ι) (f : ι → R') (hf : ∀ i ∈ s, f i ∈ K) :
    (∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p ∈
      Submodule.map (LinearMap.mulLeft R' (p : R')) K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow hp.ne_zero]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have hfa : f a ∈ K := hf a (Finset.mem_insert_self a s)
    have h1 := add_pow_prime_sub_mem K hp hfa (∑ i ∈ s, f i)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (f a + ∑ i ∈ s, f i) ^ p - (f a ^ p + ∑ i ∈ s, f i ^ p) =
        ((f a + ∑ i ∈ s, f i) ^ p - f a ^ p - (∑ i ∈ s, f i) ^ p) +
          ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) := by ring
    rw [heq]
    exact Submodule.add_mem _ h1 h2

/-- **Prime-power decomposition modulo `p • K`**: for any ideal `K` of a commutative ring `R'`,
prime `p`, `k : ℕ`, and finite family `f : ι → R'` taking values in `K` on `s : Finset ι`, the
difference `(∑ i ∈ s, f i) ^ (p ^ k) - ∑ i ∈ s, (f i) ^ (p ^ k)` lies in the `p`-multiple
subideal `Submodule.map (LinearMap.mulLeft R' (p : R')) K`. -/
theorem sum_pow_prime_pow_sub_mem_mulLeft {R' ι : Type*} [CommRing R'] (K : Ideal R') {p : ℕ}
    (hp : p.Prime) :
    ∀ (k : ℕ) (s : Finset ι) (f : ι → R'), (∀ i ∈ s, f i ∈ K) →
      (∑ i ∈ s, f i) ^ (p ^ k) - ∑ i ∈ s, f i ^ (p ^ k) ∈
        Submodule.map (LinearMap.mulLeft R' (p : R')) K
  | 0, s, f, _ => by simp
  | k + 1, s, f, hf => by
    let M : Ideal R' := Submodule.map (LinearMap.mulLeft R' (p : R')) K
    have hih := sum_pow_prime_pow_sub_mem_mulLeft K hp k s f hf
    obtain ⟨u, huK, hu_eq⟩ := Submodule.mem_map.mp hih
    change (p : R') * u = (∑ i ∈ s, f i) ^ (p ^ k) - ∑ i ∈ s, f i ^ (p ^ k) at hu_eq
    let S : R' := ∑ i ∈ s, f i ^ (p ^ k)
    have hpow_pos : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have hSK : S ∈ K := K.sum_mem fun i hi ↦ K.pow_mem_of_mem (hf i hi) (p ^ k) hpow_pos
    have hsum_eq : (∑ i ∈ s, f i) ^ (p ^ k) = S + (p : R') * u := by
      rw [hu_eq]
      dsimp only [S]
      ring
    have h1 : (S + (p : R') * u) ^ p - S ^ p - ((p : R') * u) ^ p ∈ M :=
      add_pow_prime_sub_mem K hp hSK ((p : R') * u)
    have h2 : ((p : R') * u) ^ p ∈ M := by
      refine ⟨(p : R') ^ (p - 1) * u ^ p, K.mul_mem_left _ (K.pow_mem_of_mem huK p hp.pos), ?_⟩
      change (p : R') * ((p : R') ^ (p - 1) * u ^ p) = ((p : R') * u) ^ p
      rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_le]
    have h3 : S ^ p - ∑ i ∈ s, (f i ^ (p ^ k)) ^ p ∈ M :=
      sum_pow_prime_sub_mem K hp s (fun i ↦ f i ^ (p ^ k)) fun i hi ↦
        K.pow_mem_of_mem (hf i hi) (p ^ k) hpow_pos
    have hsplit : (∑ i ∈ s, f i) ^ (p ^ (k + 1)) - ∑ i ∈ s, f i ^ (p ^ (k + 1)) =
        ((S + (p : R') * u) ^ p - S ^ p - ((p : R') * u) ^ p) + ((p : R') * u) ^ p +
          (S ^ p - ∑ i ∈ s, (f i ^ (p ^ k)) ^ p) := by
      have hexp1 : (∑ i ∈ s, f i) ^ (p ^ (k + 1)) = (S + (p : R') * u) ^ p := by
        rw [pow_succ, pow_mul, hsum_eq]
      have hexp2 : ∑ i ∈ s, f i ^ (p ^ (k + 1)) = ∑ i ∈ s, (f i ^ (p ^ k)) ^ p := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ, pow_mul]
      rw [hexp1, hexp2]
      ring
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.add_mem _ h1 h2) h3

/-- If every element `x ∈ J` satisfies `x ^ N = 0`, then for any commutative ring homomorphism
`ψ : A →+* B`, prime `p`, and `y ∈ J.map ψ`, there exists `w ∈ J.map ψ` such that
`y ^ (p ^ N) = (p : B) * w`. -/
theorem exists_mem_map_pow_prime_pow_eq_mul {A B : Type*} [CommRing A] [CommRing B]
    {J : Ideal A} {N : ℕ} (hJ : ∀ x ∈ J, x ^ N = 0) (ψ : A →+* B)
    {p : ℕ} (hp : p.Prime) {y : B} (hy : y ∈ J.map ψ) :
    ∃ w ∈ J.map ψ, y ^ (p ^ N) = (p : B) * w := by
  let M : Ideal B := Submodule.map (LinearMap.mulLeft B (p : B)) (J.map ψ)
  have hspan_eq : span (ψ '' (J : Set A)) = J.map ψ := by
    rw [← map_span, J.span_eq]
  have hy_span : y ∈ span (ψ '' (J : Set A)) := hspan_eq.symm ▸ hy
  have hyM : y ^ (p ^ N) ∈ M := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
    · rintro _ ⟨a, ha, rfl⟩
      have hlt : N < p ^ N := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le N)
      have ha_pow : a ^ (p ^ N) = 0 := by
        rw [← Nat.add_sub_of_le hlt.le, pow_add, hJ a ha, zero_mul]
      rw [← map_pow, ha_pow, map_zero]
      exact M.zero_mem
    · rw [zero_pow (pow_ne_zero N hp.ne_zero)]
      exact M.zero_mem
    · intro u v hu hv ihu ihv
      have hu' : u ∈ J.map ψ := hspan_eq ▸ hu
      have hv' : v ∈ J.map ψ := hspan_eq ▸ hv
      have hdiff := sum_pow_prime_pow_sub_mem_mulLeft (J.map ψ) hp N
        (Finset.univ : Finset (Fin 2)) ![u, v] fun i _ ↦ by fin_cases i <;> assumption
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hdiff
      have heq : (u + v) ^ (p ^ N) =
          (u ^ (p ^ N) + v ^ (p ^ N)) + ((u + v) ^ (p ^ N) - (u ^ (p ^ N) + v ^ (p ^ N))) := by
        ring
      rw [heq]
      exact M.add_mem (M.add_mem ihu ihv) hdiff
    · intro b u _ ihu
      rw [smul_eq_mul, mul_pow]
      exact M.mul_mem_left _ ihu
  obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp hyM
  exact ⟨w, hw, hweq.symm⟩

/-- If every element `x ∈ J` satisfies `x ^ N = 0`, then for any prime `p` and coefficientwise
power series `f ∈ J.powerSeriesCoeff`, there exists `h ∈ J.powerSeriesCoeff` such that
`f ^ (p ^ N) = (p : A⟦X⟧) * h`. -/
theorem exists_mem_powerSeriesCoeff_pow_prime_pow_eq_mul {A : Type*} [CommRing A]
    {J : Ideal A} {N : ℕ} (hJ : ∀ x ∈ J, x ^ N = 0) {p : ℕ} (hp : p.Prime)
    {f : A⟦X⟧} (hf : f ∈ J.powerSeriesCoeff) :
    ∃ h ∈ J.powerSeriesCoeff, f ^ (p ^ N) = (p : A⟦X⟧) * h := by
  have hcoeff : ∀ d : ℕ, ∃ c ∈ J, PowerSeries.coeff d (f ^ (p ^ N)) = (p : A) * c := by
    intro d
    let t : A⟦X⟧ := (PowerSeries.trunc (d + 1) f : A⟦X⟧)
    have htrunc : PowerSeries.trunc (d + 1) (t ^ (p ^ N)) =
        PowerSeries.trunc (d + 1) (f ^ (p ^ N)) :=
      PowerSeries.trunc_trunc_pow f (d + 1) (p ^ N)
    have hcoeff_eq : PowerSeries.coeff d (f ^ (p ^ N)) = PowerSeries.coeff d (t ^ (p ^ N)) := by
      rw [← PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self d) (f := f ^ (p ^ N)),
        ← htrunc, PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self d)]
    let x : ℕ → A⟦X⟧ := fun n ↦ PowerSeries.C (PowerSeries.coeff n f) * PowerSeries.X ^ n
    have ht_eq : t = ∑ n ∈ Finset.range (d + 1), x n := by
      ext m
      dsimp only [t, x]
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, map_sum]
      by_cases hm : m < d + 1
      · rw [ite_eq_left hm, Finset.sum_eq_single m (fun n _ hnm ↦ ?_)
          (fun hnot ↦ absurd (Finset.mem_range.mpr hm) hnot)]
        · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
        · rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hnm.symm]
      · rw [ite_eq_right hm]
        symm
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        have hmn : m ≠ n := by
          rw [Finset.mem_range] at hn
          omega
        rw [PowerSeries.coeff_C_mul_X_pow, ite_eq_right hmn]
    have hx_mem : ∀ n ∈ Finset.range (d + 1), x n ∈ J.powerSeriesCoeff := fun n _ ↦
      J.powerSeriesCoeff.mul_mem_right _
        (map_powerSeries_C_le_powerSeriesCoeff J
          (mem_map_of_mem _ (mem_powerSeriesCoeff_iff.mp hf n)))
    have hx_pow : ∀ n ∈ Finset.range (d + 1), (x n) ^ (p ^ N) = 0 := fun n _ ↦ by
      have hlt : N < p ^ N := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le N)
      have ha_pow : (PowerSeries.coeff n f) ^ (p ^ N) = 0 := by
        rw [← Nat.add_sub_of_le hlt.le, pow_add, hJ _ (mem_powerSeriesCoeff_iff.mp hf n),
          zero_mul]
      dsimp only [x]
      rw [mul_pow, ← map_pow, ha_pow, map_zero, zero_mul]
    have hsub := sum_pow_prime_pow_sub_mem_mulLeft J.powerSeriesCoeff hp N (Finset.range (d + 1))
      x hx_mem
    have hsum0 : ∑ n ∈ Finset.range (d + 1), (x n) ^ (p ^ N) = 0 := Finset.sum_eq_zero hx_pow
    rw [← ht_eq, hsum0, sub_zero] at hsub
    obtain ⟨g, hg, hg_eq⟩ := Submodule.mem_map.mp hsub
    change (p : A⟦X⟧) * g = t ^ (p ^ N) at hg_eq
    refine ⟨PowerSeries.coeff d g, mem_powerSeriesCoeff_iff.mp hg d, ?_⟩
    rw [hcoeff_eq, ← hg_eq, ← map_natCast (PowerSeries.C : A →+* A⟦X⟧), PowerSeries.coeff_C_mul]
  choose c hc_mem hc_eq using hcoeff
  refine ⟨PowerSeries.mk c, mem_powerSeriesCoeff_iff.mpr fun d ↦ by simp [hc_mem d], ?_⟩
  ext d
  rw [hc_eq d, ← map_natCast (PowerSeries.C : A →+* A⟦X⟧), PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mk]

end PrimePowerDecomposition

section UniformExponent

private lemma pow_mul_pow_eq_zero_of_forall_prime {R' : Type*} [CommRing R'] (K : Ideal R')
    {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m)
    (hKN : ∀ z ∈ K ^ N, (m : R') * z = 0)
    (hprime : ∀ p : ℕ, p.Prime → ∀ y ∈ K, ∃ w ∈ K, y ^ (p ^ N) = (p : R') * w)
    {y : R'} (hy : y ∈ K) :
    y ^ (N * m ^ N) = 0 := by
  have hlist : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) → ∀ u ∈ K,
      ∃ z ∈ K, u ^ (l.prod ^ N) = (l.prod : R') * z := by
    intro l hl
    induction l with
    | nil =>
      intro u hu
      exact ⟨u, hu, by simp⟩
    | cons p l ih =>
      intro u hu
      have hp : p.Prime := hl p (by simp)
      obtain ⟨z, hz, huz⟩ := ih (fun q hq ↦ hl q (by simp [hq])) u hu
      obtain ⟨w, hw, hzw⟩ := hprime p hp z hz
      have hpow_pos : 1 ≤ p ^ N := Nat.one_le_pow N p hp.pos
      refine ⟨(l.prod : R') ^ (p ^ N - 1) * w, K.mul_mem_left _ hw, ?_⟩
      calc u ^ ((p :: l).prod ^ N)
          = u ^ ((p * l.prod) ^ N) := by rw [List.prod_cons]
        _ = (u ^ (l.prod ^ N)) ^ (p ^ N) := by rw [mul_comm p, mul_pow, pow_mul]
        _ = ((l.prod : R') * z) ^ (p ^ N) := by rw [huz]
        _ = (l.prod : R') ^ (p ^ N) * ((p : R') * w) := by rw [mul_pow, hzw]
        _ = (l.prod : R') ^ ((p ^ N - 1) + 1) * ((p : R') * w) := by
          rw [Nat.sub_add_cancel hpow_pos]
        _ = ((p * l.prod : ℕ) : R') * ((l.prod : R') ^ (p ^ N - 1) * w) := by
          rw [pow_succ, Nat.cast_mul]
          ring
        _ = ((p :: l).prod : R') * ((l.prod : R') ^ (p ^ N - 1) * w) := by
          rw [List.prod_cons]
  obtain ⟨z, hz, hyz⟩ := hlist m.primeFactorsList
    (fun p hp ↦ Nat.prime_of_mem_primeFactorsList hp) y hy
  rw [Nat.prod_primeFactorsList (by omega)] at hyz
  calc y ^ (N * m ^ N)
      = (y ^ (m ^ N)) ^ N := by rw [mul_comm, pow_mul]
    _ = ((m : R') * z) ^ N := by rw [hyz]
    _ = (m : R') ^ ((N - 1) + 1) * z ^ N := by rw [mul_pow, Nat.sub_add_cancel hN]
    _ = (m : R') ^ (N - 1) * ((m : R') * z ^ N) := by rw [pow_succ]; ring
    _ = 0 := by rw [hKN (z ^ N) (pow_mem_pow hz N), mul_zero]

/-- **Uniform nilpotency exponent for ring extensions**: if `x ^ N = 0` for all `x ∈ J` (`1 ≤ N`)
and `m ≥ 1` annihilates `J ^ N`, then every `y ∈ J.map ψ` satisfies `y ^ (N * m ^ N) = 0`. -/
theorem map_pow_mul_pow_eq_zero_of_mul_pow_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    {J : Ideal A} {N m : ℕ} (hN : 1 ≤ N) (hJ : ∀ x ∈ J, x ^ N = 0)
    (hm : 1 ≤ m) (hmJ : ∀ z ∈ J ^ N, (m : A) * z = 0) (ψ : A →+* B)
    {y : B} (hy : y ∈ J.map ψ) :
    y ^ (N * m ^ N) = 0 := by
  refine pow_mul_pow_eq_zero_of_forall_prime (J.map ψ) hN hm (fun z hz ↦ ?_)
    (fun p hp u hu ↦ exists_mem_map_pow_prime_pow_eq_mul hJ ψ hp hu) hy
  let K : Ideal B := (⊥ : Ideal B).colon (span {(m : B)})
  have hle : (J.map ψ) ^ N ≤ K := by
    rw [← _root_.Ideal.map_pow, map_le_iff_le_comap]
    intro w hw
    rw [mem_comap, mem_colon_span_singleton, mem_bot, mul_comm,
      ← map_natCast ψ m, ← map_mul, hmJ w hw, map_zero]
  have hzK : z ∈ K := hle hz
  rw [mem_colon_span_singleton, mem_bot, mul_comm] at hzK
  exact hzK

/-- **Uniform nilpotency exponent for formal power series**: if `x ^ N = 0` for all `x ∈ J`
(`1 ≤ N`) and `m ≥ 1` annihilates `J ^ N`, then every `f ∈ J.powerSeriesCoeff` satisfies
`f ^ (N * m ^ N) = 0`. -/
theorem powerSeriesCoeff_pow_mul_pow_eq_zero_of_mul_pow_eq_zero {A : Type*} [CommRing A]
    {J : Ideal A} {N m : ℕ} (hN : 1 ≤ N) (hJ : ∀ x ∈ J, x ^ N = 0)
    (hm : 1 ≤ m) (hmJ : ∀ z ∈ J ^ N, (m : A) * z = 0)
    {f : A⟦X⟧} (hf : f ∈ J.powerSeriesCoeff) :
    f ^ (N * m ^ N) = 0 := by
  refine pow_mul_pow_eq_zero_of_forall_prime J.powerSeriesCoeff hN hm (fun z hz ↦ ?_)
    (fun p hp u hu ↦ exists_mem_powerSeriesCoeff_pow_prime_pow_eq_mul hJ hp hu) hf
  rw [powerSeriesCoeff_eq_mvPowerSeries] at hz
  have hz_pow : z ∈ (J ^ N).powerSeriesCoeff := by
    rw [powerSeriesCoeff_eq_mvPowerSeries]
    exact mvPowerSeriesCoeff_pow_le Unit J N hz
  ext d
  rw [← map_natCast (PowerSeries.C : A →+* A⟦X⟧), PowerSeries.coeff_C_mul, map_zero]
  exact hmJ _ (mem_powerSeriesCoeff_iff.mp hz_pow d)

/-- **Unconditional nilpotency exponent for ring extensions**: if `x ^ N = 0` for all `x ∈ J`
(`1 ≤ N`), then for every homomorphism `ψ : A →+* B` and `y ∈ J.map ψ`,
`y ^ (N * (N!) ^ N) = 0`. -/
theorem map_pow_mul_factorial_pow_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    {J : Ideal A} {N : ℕ} (hN : 1 ≤ N) (hJ : ∀ x ∈ J, x ^ N = 0) (ψ : A →+* B)
    {y : B} (hy : y ∈ J.map ψ) :
    y ^ (N * (N.factorial) ^ N) = 0 :=
  map_pow_mul_pow_eq_zero_of_mul_pow_eq_zero hN hJ (Nat.factorial_pos N)
    (fun _ hz ↦ factorial_mul_eq_zero_of_mem_pow hN hJ hz) ψ hy

/-- **Unconditional nilpotency exponent for formal power series**: if `x ^ N = 0` for all `x ∈ J`
(`1 ≤ N`), then every `f ∈ J.powerSeriesCoeff` satisfies `f ^ (N * (N!) ^ N) = 0`. -/
theorem powerSeriesCoeff_pow_mul_factorial_pow_eq_zero {A : Type*} [CommRing A]
    {J : Ideal A} {N : ℕ} (hN : 1 ≤ N) (hJ : ∀ x ∈ J, x ^ N = 0)
    {f : A⟦X⟧} (hf : f ∈ J.powerSeriesCoeff) :
    f ^ (N * (N.factorial) ^ N) = 0 :=
  powerSeriesCoeff_pow_mul_pow_eq_zero_of_mul_pow_eq_zero hN hJ (Nat.factorial_pos N)
    (fun _ hz ↦ factorial_mul_eq_zero_of_mem_pow hN hJ hz) hf

end UniformExponent

/-! ### 2. Coykendall–Dutta Extension Theorem and Arnold's Power Series Radical Theorem -/

section CoykendallDutta

private lemma quotient_map_pow_eq_zero {R : Type*} [CommRing R] {I B : Ideal R} {N : ℕ}
    (hpow : ∀ a ∈ I, a ^ N ∈ B) :
    ∀ x ∈ I.map (_root_.Ideal.Quotient.mk B), x ^ N = 0 := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ :=
    (mem_map_iff_of_surjective _ _root_.Ideal.Quotient.mk_surjective).mp hx
  rw [← map_pow, _root_.Ideal.Quotient.eq_zero_iff_mem]
  exact hpow a ha

/-- Witness-explicit form of the Coykendall–Dutta extension theorem: if `a ^ N ∈ B` for every
`a ∈ I` (`1 ≤ N`), then for any ring homomorphism `φ : R →+* S` between commutative rings and
every `y ∈ I.map φ`, `y ^ (N * (N!) ^ N) ∈ B.map φ`. -/
theorem pow_mul_factorial_pow_mem_map_of_pow_mem {R S : Type*} [CommRing R] [CommRing S]
    {I B : Ideal R} {N : ℕ} (hN : 1 ≤ N) (hpow : ∀ a ∈ I, a ^ N ∈ B) (φ : R →+* S)
    {y : S} (hy : y ∈ I.map φ) :
    y ^ (N * (N.factorial) ^ N) ∈ B.map φ := by
  let πR : R →+* R ⧸ B := _root_.Ideal.Quotient.mk B
  let πS : S →+* S ⧸ B.map φ := _root_.Ideal.Quotient.mk (B.map φ)
  let ψ : R ⧸ B →+* S ⧸ B.map φ := _root_.Ideal.Quotient.lift B (πS.comp φ) fun b hb ↦
    _root_.Ideal.Quotient.eq_zero_iff_mem.mpr (mem_map_of_mem φ hb)
  have hcomm : ψ.comp πR = πS.comp φ := by
    ext r
    rfl
  have hy_mem : πS y ∈ (I.map πR).map ψ := by
    rw [map_map, hcomm, ← map_map]
    exact mem_map_of_mem πS hy
  have hzero := map_pow_mul_factorial_pow_eq_zero hN (quotient_map_pow_eq_zero hpow) ψ hy_mem
  rw [← map_pow] at hzero
  exact _root_.Ideal.Quotient.eq_zero_iff_mem.mp hzero

/-- **Coykendall–Dutta theorem**: for any ring homomorphism `φ : R →+* S` between commutative
rings and any SFT ideal `I` of `R`, the extended ideal `I.map φ` is SFT in `S`. -/
theorem IsSFT.map {R S : Type*} [CommRing R] [CommRing S] {I : Ideal R} (hI : IsSFT I)
    (φ : R →+* S) :
    IsSFT (I.map φ) := by
  obtain ⟨B, hB_fg, hBI, N, hN, hpow⟩ := isSFT_iff.mp hI
  refine isSFT_iff.mpr ⟨B.map φ, hB_fg.map φ, map_mono hBI, N * (N.factorial) ^ N,
    Nat.mul_pos hN (pow_pos (Nat.factorial_pos N) N), fun y hy ↦ ?_⟩
  exact pow_mul_factorial_pow_mem_map_of_pow_mem hN hpow φ hy

/-- Extension of an SFT ideal to the univariate polynomial ring `R[X]` is SFT. -/
theorem IsSFT.map_polynomial_C {R : Type*} [CommRing R] {I : Ideal R} (hI : IsSFT I) :
    IsSFT (I.map (Polynomial.C : R →+* R[X])) :=
  hI.map Polynomial.C

/-- Extension of an SFT ideal to any multivariate polynomial ring `MvPolynomial σ R` is SFT. -/
theorem IsSFT.map_mvPolynomial_C {σ R : Type*} [CommRing R] {I : Ideal R} (hI : IsSFT I) :
    IsSFT (I.map (MvPolynomial.C : R →+* MvPolynomial σ R)) :=
  hI.map MvPolynomial.C

/-- Extension of an SFT ideal to the univariate formal power series ring `R⟦X⟧` is SFT. -/
theorem IsSFT.map_powerSeries_C {R : Type*} [CommRing R] {I : Ideal R} (hI : IsSFT I) :
    IsSFT (I.map (PowerSeries.C : R →+* R⟦X⟧)) :=
  hI.map PowerSeries.C

/-- Extension of an SFT ideal to any multivariate formal power series ring `MvPowerSeries σ R`
is SFT. -/
theorem IsSFT.map_mvPowerSeries_C {σ R : Type*} [CommRing R] {I : Ideal R} (hI : IsSFT I) :
    IsSFT (I.map (MvPowerSeries.C (σ := σ) : R →+* MvPowerSeries σ R)) :=
  hI.map (MvPowerSeries.C (σ := σ))

/-- Extension of an SFT ideal along `algebraMap R S` to any commutative `R`-algebra `S` is SFT. -/
theorem IsSFT.algebraMap {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {I : Ideal R} (hI : IsSFT I) :
    IsSFT (I.map (Algebra.algebraMap R S)) :=
  hI.map (Algebra.algebraMap R S)

end CoykendallDutta

section ArnoldPowerSeriesRadical

/-- Witness-explicit form of Arnold's power series radical theorem: if `B` is finitely generated
and `a ^ N ∈ B` for all `a ∈ I` (`1 ≤ N`), then every `f ∈ I.powerSeriesCoeff` satisfies
`f ^ (N * (N!) ^ N) ∈ B.map PowerSeries.C`. -/
theorem pow_mul_factorial_pow_mem_map_powerSeries_C_of_pow_mem {R : Type*} [CommRing R]
    {I B : Ideal R} (hB : B.FG) {N : ℕ} (hN : 1 ≤ N) (hpow : ∀ a ∈ I, a ^ N ∈ B)
    {f : R⟦X⟧} (hf : f ∈ I.powerSeriesCoeff) :
    f ^ (N * (N.factorial) ^ N) ∈ B.map PowerSeries.C := by
  let πR : R →+* R ⧸ B := _root_.Ideal.Quotient.mk B
  have hf_map : f.map πR ∈ (I.map πR).powerSeriesCoeff := by
    rw [mem_powerSeriesCoeff_iff]
    intro n
    rw [PowerSeries.coeff_map]
    exact mem_map_of_mem πR (mem_powerSeriesCoeff_iff.mp hf n)
  have hzero := powerSeriesCoeff_pow_mul_factorial_pow_eq_zero hN
    (quotient_map_pow_eq_zero hpow) hf_map
  rw [← map_pow] at hzero
  rw [map_powerSeries_C_eq_powerSeriesCoeff_of_fg hB, powerSeriesCoeff_eq_ker_map B,
    RingHom.mem_ker]
  exact hzero

/-- **Arnold's power series uniform-power theorem**: if `I` is an SFT ideal of a commutative
ring `R`, then there exist a finitely generated subideal `B ≤ I` and `M ≥ 1` such that
`f ^ M ∈ B.map PowerSeries.C` for every `f ∈ I.powerSeriesCoeff`. -/
theorem IsSFT.exists_fg_pow_mem_map_powerSeries_C {R : Type*} [CommRing R] {I : Ideal R}
    (hI : IsSFT I) :
    ∃ B : Ideal R, B.FG ∧ B ≤ I ∧ ∃ M : ℕ, 1 ≤ M ∧
      ∀ f ∈ I.powerSeriesCoeff, f ^ M ∈ B.map PowerSeries.C := by
  obtain ⟨B, hB_fg, hBI, N, hN, hpow⟩ := isSFT_iff.mp hI
  refine ⟨B, hB_fg, hBI, N * (N.factorial) ^ N,
    Nat.mul_pos hN (pow_pos (Nat.factorial_pos N) N), fun f hf ↦ ?_⟩
  exact pow_mul_factorial_pow_mem_map_powerSeries_C_of_pow_mem hB_fg hN hpow hf

/-- **Arnold's radical inclusion**: for any SFT ideal `I` of a commutative ring `R`,
`I.powerSeriesCoeff ≤ (I.map PowerSeries.C).radical`. -/
theorem IsSFT.powerSeriesCoeff_le_radical_map_C {R : Type*} [CommRing R] {I : Ideal R}
    (hI : IsSFT I) :
    I.powerSeriesCoeff ≤ (I.map PowerSeries.C).radical := by
  obtain ⟨B, _, hBI, M, _, hpow⟩ := hI.exists_fg_pow_mem_map_powerSeries_C
  intro f hf
  exact mem_radical_iff.mpr ⟨M, map_mono hBI (hpow f hf)⟩

/-- If an ideal `I` of a commutative ring `R` is radical, then `I.powerSeriesCoeff` is radical
in `R⟦X⟧`. -/
theorem IsRadical.powerSeriesCoeff {R : Type*} [CommRing R] {I : Ideal R} (hI : I.IsRadical) :
    I.powerSeriesCoeff.IsRadical := by
  intro f hf
  obtain ⟨k, hk⟩ := mem_radical_iff.mp hf
  rw [powerSeriesCoeff_eq_ker_map, RingHom.mem_ker, map_pow] at hk
  have hnil : f.map (_root_.Ideal.Quotient.mk I) ∈ nilradical (R ⧸ I)⟦X⟧ :=
    mem_nilradical.mpr ⟨k, hk⟩
  have hcoeff := PowerSeries.nilradical_le_powerSeriesCoeff (R ⧸ I) hnil
  rw [mem_powerSeriesCoeff_iff] at hcoeff ⊢
  intro n
  have hn := hcoeff n
  rw [PowerSeries.coeff_map, mem_nilradical] at hn
  obtain ⟨m, hm⟩ := hn
  rw [← map_pow, _root_.Ideal.Quotient.eq_zero_iff_mem] at hm
  exact hI ⟨m, hm⟩

/-- If `I` is a radical SFT ideal of a commutative ring `R`, then
`I.powerSeriesCoeff = (I.map PowerSeries.C).radical`. -/
theorem IsSFT.powerSeriesCoeff_eq_radical_map_C_of_isRadical {R : Type*} [CommRing R]
    {I : Ideal R} (hI : IsSFT I) (hrad : I.IsRadical) :
    I.powerSeriesCoeff = (I.map PowerSeries.C).radical :=
  le_antisymm hI.powerSeriesCoeff_le_radical_map_C
    ((IsRadical.powerSeriesCoeff hrad).radical_le_iff.mpr
      (map_powerSeries_C_le_powerSeriesCoeff I))

/-- If `P` is an SFT prime ideal of a commutative ring `R`, then
`P.powerSeriesCoeff = (P.map PowerSeries.C).radical`. -/
theorem IsSFT.powerSeriesCoeff_eq_radical_map_C_of_isPrime {R : Type*} [CommRing R]
    {P : Ideal R} [hprime : P.IsPrime] (hP : IsSFT P) :
    P.powerSeriesCoeff = (P.map PowerSeries.C).radical :=
  hP.powerSeriesCoeff_eq_radical_map_C_of_isRadical hprime.isRadical

end ArnoldPowerSeriesRadical

end PaperLib.Ideal

end IdealSection

namespace PaperLib.Ring

/-- Over an SFT commutative ring `R`, every prime ideal `P` satisfies
`P.powerSeriesCoeff = (P.map PowerSeries.C).radical`. -/
theorem IsSFT.powerSeriesCoeff_eq_radical_map_C {R : Type*} [CommRing R] [IsSFT R]
    (P : Ideal R) [P.IsPrime] :
    P.powerSeriesCoeff = (P.map PowerSeries.C).radical :=
  (PaperLib.Ideal.IsSFT.of_isSFT P).powerSeriesCoeff_eq_radical_map_C_of_isPrime

end PaperLib.Ring

/-! ### 3. Single-Prime Counterexample to the Converse of Arnold's Theorem -/

section SinglePrimeCounterexample

private def countableCocountableSubring (α : Type*) : Subring (α → ZMod 2) where
  carrier := {x | ∃ c : ZMod 2, {a | x a ≠ c}.Countable}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' {x} := fun ⟨c, hc⟩ ↦ ⟨-c, by simpa using hc⟩
  add_mem' {x y} := fun ⟨c₁, hx⟩ ⟨c₂, hy⟩ ↦ ⟨c₁ + c₂, (hx.union hy).mono fun a ha ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    change x a + y a ≠ c₁ + c₂ at ha
    exact ha (by rw [hnot.1, hnot.2])⟩
  mul_mem' {x y} := fun ⟨c₁, hx⟩ ⟨c₂, hy⟩ ↦ ⟨c₁ * c₂, (hx.union hy).mono fun a ha ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    change x a * y a ≠ c₁ * c₂ at ha
    exact ha (by rw [hnot.1, hnot.2])⟩

private lemma uncountable_set_nat : Uncountable (Set ℕ) :=
  ⟨fun _ ↦ by
    obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
    exact Function.cantor_surjective f hf⟩

private noncomputable def ccLimitVal {α : Type*} (x : countableCocountableSubring α) : ZMod 2 :=
  Classical.choose x.2

private lemma ccLimitVal_spec {α : Type*} (x : countableCocountableSubring α) :
    {a | x.1 a ≠ ccLimitVal x}.Countable :=
  Classical.choose_spec x.2

private lemma ccLimitVal_eq_of_countable {α : Type*} [Uncountable α]
    (x : countableCocountableSubring α) {c : ZMod 2} (hc : {a | x.1 a ≠ c}.Countable) :
    ccLimitVal x = c := by
  by_contra hne
  have huniv : (Set.univ : Set α) ⊆ {a | x.1 a ≠ ccLimitVal x} ∪ {a | x.1 a ≠ c} := fun a _ ↦ by
    by_cases h1 : x.1 a = ccLimitVal x
    · exact Or.inr fun h2 ↦ hne (h1.symm.trans h2)
    · exact Or.inl h1
  exact Set.not_countable_univ (((ccLimitVal_spec x).union hc).mono huniv)

private noncomputable def ccLimitHom (α : Type*) [Uncountable α] :
    countableCocountableSubring α →+* ZMod 2 where
  toFun := ccLimitVal
  map_one' := ccLimitVal_eq_of_countable 1 (by simp)
  map_mul' x y := ccLimitVal_eq_of_countable (x * y)
    (((ccLimitVal_spec x).union (ccLimitVal_spec y)).mono fun a ha ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      change x.1 a * y.1 a ≠ ccLimitVal x * ccLimitVal y at ha
      exact ha (by rw [hnot.1, hnot.2]))
  map_zero' := ccLimitVal_eq_of_countable 0 (by simp)
  map_add' x y := ccLimitVal_eq_of_countable (x + y)
    (((ccLimitVal_spec x).union (ccLimitVal_spec y)).mono fun a ha ↦ by
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
      change x.1 a + y.1 a ≠ ccLimitVal x + ccLimitVal y at ha
      exact ha (by rw [hnot.1, hnot.2]))

private noncomputable def ccIndicator {α : Type*} (E : Set α) (hE : E.Countable) :
    countableCocountableSubring α :=
  ⟨fun a ↦ by classical exact if a ∈ E then 1 else 0, ⟨0, hE.mono fun a ha ↦ by
    classical
    change (if a ∈ E then (1 : ZMod 2) else 0) ≠ 0 at ha
    by_contra hnot
    rw [ite_eq_right hnot] at ha
    exact ha rfl⟩⟩

private lemma ccIndicator_apply_of_mem {α : Type*} {E : Set α} (hE : E.Countable) {a : α}
    (ha : a ∈ E) : (ccIndicator E hE).1 a = 1 := by
  classical
  change (if a ∈ E then (1 : ZMod 2) else 0) = 1
  exact ite_eq_left ha

private lemma ccIndicator_apply_of_notMem {α : Type*} {E : Set α} (hE : E.Countable) {a : α}
    (ha : a ∉ E) : (ccIndicator E hE).1 a = 0 := by
  classical
  change (if a ∈ E then (1 : ZMod 2) else 0) = 0
  exact ite_eq_right ha

private lemma ccIndicator_pow {α : Type*} {E : Set α} (hE : E.Countable) {N : ℕ} (hN : 1 ≤ N) :
    ccIndicator E hE ^ N = ccIndicator E hE := by
  ext a
  simp only [SubmonoidClass.coe_pow, Pi.pow_apply]
  by_cases ha : a ∈ E
  · rw [ccIndicator_apply_of_mem hE ha, one_pow]
  · rw [ccIndicator_apply_of_notMem hE ha, zero_pow (by omega)]

private lemma ccIndicator_singleton_mul_self {α : Type*} (a : α) :
    ccIndicator {a} (Set.countable_singleton a) * ccIndicator {a} (Set.countable_singleton a) =
      ccIndicator {a} (Set.countable_singleton a) := by
  have h := ccIndicator_pow (Set.countable_singleton a) (N := 2) (by decide)
  rwa [sq] at h

private lemma ccIndicator_singleton_mul_of_ne {α : Type*} {a b : α} (hab : a ≠ b) :
    ccIndicator {a} (Set.countable_singleton a) *
      ccIndicator {b} (Set.countable_singleton b) = 0 := by
  ext c
  simp only [Subring.coe_mul, Pi.mul_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  by_cases hca : c = a
  · subst hca
    rw [ccIndicator_apply_of_notMem _ (Set.notMem_singleton_iff.mpr hab), mul_zero]
  · rw [ccIndicator_apply_of_notMem _ (Set.notMem_singleton_iff.mpr hca), zero_mul]

private lemma cc_coeff_pow_succ_indicator {α : Type*} (E₀ : ℕ → α) (hE₀ : Function.Injective E₀) :
    let e : ℕ → countableCocountableSubring α := fun n ↦
      ccIndicator {E₀ n} (Set.countable_singleton (E₀ n))
    let f : (countableCocountableSubring α)⟦X⟧ := PowerSeries.mk e
    ∀ M k : ℕ, PowerSeries.coeff k (f ^ (M + 1)) = if (M + 1) ∣ k then e (k / (M + 1)) else 0 := by
  intro e f M
  induction M with
  | zero =>
    intro k
    simp [f]
  | succ M ih =>
    intro k
    rw [pow_succ, PowerSeries.coeff_mul]
    by_cases hdvd : M + 2 ∣ k
    · rw [ite_eq_left hdvd]
      obtain ⟨q, rfl⟩ := hdvd
      have hq_mem : ((M + 1) * q, q) ∈ Finset.antidiagonal ((M + 2) * q) := by
        rw [Finset.mem_antidiagonal]
        ring
      rw [Finset.sum_eq_single ((M + 1) * q, q) (fun uv huv hne ↦ ?_) (fun h ↦ absurd hq_mem h)]
      · rw [ih, ite_eq_left ⟨q, rfl⟩, Nat.mul_div_cancel_left q (by omega), PowerSeries.coeff_mk,
          ccIndicator_singleton_mul_self, Nat.mul_div_cancel_left q (by omega)]
      · rw [Finset.mem_antidiagonal] at huv
        rw [ih, PowerSeries.coeff_mk]
        split_ifs with h1
        · obtain ⟨m, hm⟩ := h1
          by_cases hmq : m = uv.2
          · exfalso
            apply hne
            have hq_eq : uv.2 = q := by
              rw [hm, hmq] at huv
              have hmul_eq : (M + 2) * uv.2 = (M + 2) * q := by linarith
              exact mul_left_cancel₀ (by omega) hmul_eq
            exact Prod.ext (by rw [hm, hmq, hq_eq]) hq_eq
          · rw [hm, Nat.mul_div_cancel_left m (by omega)]
            exact ccIndicator_singleton_mul_of_ne (fun heq ↦ hmq (hE₀ heq))
        · rw [zero_mul]
    · rw [ite_eq_right hdvd]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      rw [Finset.mem_antidiagonal] at huv
      rw [ih, PowerSeries.coeff_mk]
      split_ifs with h1
      · obtain ⟨m, hm⟩ := h1
        have hne : m ≠ uv.2 := by
          intro hmq
          apply hdvd
          refine ⟨uv.2, ?_⟩
          rw [hm, hmq] at huv
          linarith
        rw [hm, Nat.mul_div_cancel_left m (by omega)]
        exact ccIndicator_singleton_mul_of_ne (fun heq ↦ hne (hE₀ heq))
      · rw [zero_mul]

private lemma eval_eq_zero_of_mem_span {α : Type*} {S : Set (countableCocountableSubring α)}
    {a : α} (hS : ∀ b ∈ S, b.1 a = 0) {y : countableCocountableSubring α}
    (hy : y ∈ Ideal.span S) : y.1 a = 0 := by
  refine Submodule.span_induction (p := fun z _ ↦ z.1 a = 0) hS rfl
    (fun x z _ _ hx hz ↦ ?_) (fun r x _ hx ↦ ?_) hy
  · change x.1 a + z.1 a = 0
    rw [hx, hz, add_zero]
  · change r.1 a * x.1 a = 0
    rw [hx, mul_zero]

/-- **Sharpness of Arnold's theorem (single-prime counterexample)**: there exist a nontrivial
commutative ring `R` and prime ideals `P, Q : Ideal R` such that `P` fails to be SFT even though
`P.powerSeriesCoeff = P.map PowerSeries.C = (P.map PowerSeries.C).radical`, while at `Q` one has
`Q.powerSeriesCoeff ≠ (Q.map PowerSeries.C).radical` (so `R` is not an SFT ring). -/
theorem PaperLib.Ideal.exists_isPrime_powerSeriesCoeff_eq_radical_map_C_not_isSFT :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (P Q : Ideal R),
      P.IsPrime ∧ Q.IsPrime ∧
      P.powerSeriesCoeff = P.map PowerSeries.C ∧
      P.powerSeriesCoeff = (P.map PowerSeries.C).radical ∧
      ¬ PaperLib.Ideal.IsSFT P ∧
      Q.powerSeriesCoeff ≠ (Q.map PowerSeries.C).radical ∧
      ¬ PaperLib.Ring.IsSFT R := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Uncountable (Set ℕ) := uncountable_set_nat
  let R := countableCocountableSubring (Set ℕ)
  have hR_nontriv : Nontrivial R := ⟨⟨0, 1, fun h ↦ by
    have h01 : (0 : ZMod 2) = 1 := congrFun (congrArg Subtype.val h) ∅
    exact zero_ne_one h01⟩⟩
  let P : Ideal R := RingHom.ker (ccLimitHom (Set ℕ))
  have hP_prime : P.IsPrime := RingHom.ker_isPrime (ccLimitHom (Set ℕ))
  have hP_mem_iff : ∀ x : R, x ∈ P ↔ {a | x.1 a ≠ 0}.Countable := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h0 : ccLimitVal x = 0 := hx
      simpa [h0] using ccLimitVal_spec x
    · exact ccLimitVal_eq_of_countable x hx
  have hP_eq_map : P.powerSeriesCoeff = P.map PowerSeries.C := by
    refine le_antisymm (fun f hf ↦ ?_) (Ideal.map_powerSeries_C_le_powerSeriesCoeff P)
    have hE_cnt : (⋃ n : ℕ, {a | (PowerSeries.coeff n f).1 a ≠ 0}).Countable :=
      Set.countable_iUnion fun n ↦ (hP_mem_iff _).mp (Ideal.mem_powerSeriesCoeff_iff.mp hf n)
    let E : Set (Set ℕ) := ⋃ n : ℕ, {a | (PowerSeries.coeff n f).1 a ≠ 0}
    let eE : R := ccIndicator E hE_cnt
    have heE_mem : eE ∈ P := (hP_mem_iff eE).mpr (hE_cnt.mono fun a ha ↦ by
      by_contra haE
      exact ha (ccIndicator_apply_of_notMem hE_cnt haE))
    have hmul : f = f * PowerSeries.C eE := by
      ext n a
      rw [PowerSeries.coeff_mul_C, Subring.coe_mul, Pi.mul_apply]
      by_cases ha : (PowerSeries.coeff n f).1 a = 0
      · rw [ha, zero_mul]
      · have haE : a ∈ E := Set.mem_iUnion.mpr ⟨n, ha⟩
        rw [ccIndicator_apply_of_mem hE_cnt haE, mul_one]
    rw [hmul]
    exact Ideal.mul_mem_left _ f (Ideal.mem_map_of_mem _ heE_mem)
  have hP_rad : P.powerSeriesCoeff = (P.map PowerSeries.C).radical := by
    rw [← hP_eq_map]
    exact (Ideal.isPrime_powerSeriesCoeff_iff.mpr hP_prime).isRadical.radical.symm
  have hP_not_sft : ¬ PaperLib.Ideal.IsSFT P := by
    intro hSFT
    obtain ⟨B, ⟨s, hs⟩, hBI, N, hN, hpow⟩ := PaperLib.Ideal.isSFT_iff.mp hSFT
    have hS_cnt : (⋃ b ∈ s, {a | b.1 a ≠ 0}).Countable :=
      s.countable_toSet.biUnion fun b hb ↦
        (hP_mem_iff b).mp (hBI (hs ▸ Ideal.subset_span hb))
    let S : Set (Set ℕ) := ⋃ b ∈ s, {a | b.1 a ≠ 0}
    have hex : ∃ a₀ : Set ℕ, a₀ ∉ S := by
      by_contra hnot
      push Not at hnot
      exact Set.not_countable_univ (hS_cnt.mono fun a _ ↦ hnot a)
    obtain ⟨a₀, ha₀⟩ := hex
    let e₀ : R := ccIndicator {a₀} (Set.countable_singleton a₀)
    have he₀_mem : e₀ ∈ P := (hP_mem_iff e₀).mpr ((Set.countable_singleton a₀).mono fun a ha ↦ by
      by_contra hne
      exact ha (ccIndicator_apply_of_notMem _ hne))
    have he₀_B : e₀ ∈ Ideal.span (s : Set R) := by
      have hpow_mem : e₀ ^ N ∈ Ideal.span (s : Set R) := hs ▸ hpow e₀ he₀_mem
      have hpow_eq : e₀ ^ N = e₀ := ccIndicator_pow (Set.countable_singleton a₀) hN
      rwa [hpow_eq] at hpow_mem
    have hvanish : e₀.1 a₀ = 0 :=
      eval_eq_zero_of_mem_span (fun b hb ↦ by
        by_contra hb0
        exact ha₀ (Set.mem_biUnion hb hb0)) he₀_B
    have h10 : (1 : ZMod 2) = 0 :=
      (ccIndicator_apply_of_mem (Set.countable_singleton a₀) rfl).symm.trans hvanish
    exact one_ne_zero h10
  let E₀ : ℕ → Set ℕ := (Infinite.natEmbedding (Set ℕ) : ℕ → Set ℕ)
  have hE₀_inj : Function.Injective E₀ := (Infinite.natEmbedding (Set ℕ)).injective
  let U : Ultrafilter ℕ := Filter.hyperfilter ℕ
  let Q : Ideal R :=
    { carrier := {x | {n : ℕ | x.1 (E₀ n) = 0} ∈ (U : Filter ℕ)}
      zero_mem' := by
        change {_n : ℕ | (0 : ZMod 2) = 0} ∈ (U : Filter ℕ)
        simp
      add_mem' := fun {x y} hx hy ↦ Filter.mem_of_superset (Filter.inter_mem hx hy)
        fun n ⟨hnx, hny⟩ ↦ by
          change x.1 (E₀ n) = 0 at hnx
          change y.1 (E₀ n) = 0 at hny
          change x.1 (E₀ n) + y.1 (E₀ n) = 0
          rw [hnx, hny, add_zero]
      smul_mem' := fun r {x} hx ↦ Filter.mem_of_superset hx fun n hn ↦ by
        change x.1 (E₀ n) = 0 at hn
        change r.1 (E₀ n) * x.1 (E₀ n) = 0
        rw [hn, mul_zero] }
  have hQ_prime : Q.IsPrime := by
    refine Ideal.isPrime_iff.mpr ⟨fun htop ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · have h1Q : (1 : R) ∈ Q := htop ▸ Submodule.mem_top
      have h1 : ({n : ℕ | (1 : R).1 (E₀ n) = 0} : Set ℕ) ∈ U := h1Q
      have hemp : ({n : ℕ | (1 : R).1 (E₀ n) = 0} : Set ℕ) = ∅ := by
        ext n
        simp
      rw [hemp] at h1
      exact U.empty_notMem h1
    · have hmem : {n : ℕ | x.1 (E₀ n) = 0} ∪ {n : ℕ | y.1 (E₀ n) = 0} ∈ U := by
        refine Filter.mem_of_superset hxy fun n hn ↦ ?_
        change x.1 (E₀ n) * y.1 (E₀ n) = 0 at hn
        exact mul_eq_zero.mp hn
      exact (Ultrafilter.union_mem_iff.mp hmem).imp id id
  let e : ℕ → R := fun n ↦ ccIndicator {E₀ n} (Set.countable_singleton (E₀ n))
  have he_Q : ∀ n : ℕ, e n ∈ Q := fun n ↦ by
    have hcompl : ({n}ᶜ : Set ℕ) ⊆ {k : ℕ | (e n).1 (E₀ k) = 0} := fun k hk ↦ by
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hk
      exact ccIndicator_apply_of_notMem _ fun heq ↦ hk (hE₀_inj (Set.mem_singleton_iff.mp heq))
    exact Filter.mem_of_superset (Set.finite_singleton n).compl_mem_hyperfilter hcompl
  let f : R⟦X⟧ := PowerSeries.mk e
  have hf_coeff : f ∈ Q.powerSeriesCoeff :=
    Ideal.mem_powerSeriesCoeff_iff.mpr fun n ↦ by simp [f, he_Q n]
  have hQ_ne : Q.powerSeriesCoeff ≠ (Q.map PowerSeries.C).radical := by
    intro heq
    obtain ⟨M, hM⟩ := Ideal.mem_radical_iff.mp (heq ▸ hf_coeff)
    cases M with
    | zero =>
      rw [pow_zero] at hM
      have h1Q : (1 : R) ∈ Q := by
        rw [← Ideal.comap_powerSeries_C_map_C Q, Ideal.mem_comap, map_one]
        exact hM
      exact hQ_prime.ne_top ((Ideal.eq_top_iff_one Q).mpr h1Q)
    | succ M =>
      have hspan_Q : Q.map PowerSeries.C = Ideal.span (PowerSeries.C '' (Q : Set R)) := by
        rw [← Ideal.map_span, Q.span_eq]
      have hM_span : f ^ (M + 1) ∈ Ideal.span (PowerSeries.C '' (Q : Set R)) := hspan_Q ▸ hM
      obtain ⟨s, hs_sub, hf_s⟩ := Submodule.mem_span_finite_of_mem_span hM_span
      have hs_Q : ∀ g ∈ s, ∃ b ∈ Q, PowerSeries.C b = g := fun g hg ↦ hs_sub hg
      choose b hbQ hb_eq using hs_Q
      let φ : {g // g ∈ s} → R := fun g ↦ b g.1 g.2
      let t : Finset R := s.attach.image φ
      have hle : Ideal.span (s : Set R⟦X⟧) ≤ (Ideal.span (t : Set R)).powerSeriesCoeff := by
        refine Ideal.span_le.mpr fun g hg ↦ ?_
        rw [← hb_eq g hg]
        refine Ideal.map_powerSeries_C_le_powerSeriesCoeff _
          (Ideal.mem_map_of_mem _ (Ideal.subset_span ?_))
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem φ (Finset.mem_attach s ⟨g, hg⟩))
      have hinter : (⋂ x ∈ t, {k : ℕ | x.1 (E₀ k) = 0}) ∈ (U : Filter ℕ) :=
        (Filter.biInter_mem t.finite_toSet).mpr fun x hx ↦ by
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
          exact hbQ g.1 g.2
      obtain ⟨n, hn⟩ := U.nonempty_of_mem hinter
      have he_span : e n ∈ Ideal.span (t : Set R) := by
        have hcoeff_pow : PowerSeries.coeff ((M + 1) * n) (f ^ (M + 1)) =
            if (M + 1) ∣ (M + 1) * n then e (((M + 1) * n) / (M + 1)) else 0 :=
          cc_coeff_pow_succ_indicator E₀ hE₀_inj M ((M + 1) * n)
        rw [ite_eq_left ⟨n, rfl⟩, Nat.mul_div_cancel_left n (by omega)] at hcoeff_pow
        rw [← hcoeff_pow]
        exact Ideal.mem_powerSeriesCoeff_iff.mp (hle hf_s) ((M + 1) * n)
      have hvanish : (e n).1 (E₀ n) = 0 :=
        eval_eq_zero_of_mem_span (fun x hx ↦ (Set.mem_iInter₂.mp hn) x hx) he_span
      have h10 : (1 : ZMod 2) = 0 :=
        (ccIndicator_apply_of_mem (Set.countable_singleton (E₀ n)) rfl).symm.trans hvanish
      exact one_ne_zero h10
  have hR_not_sft : ¬ PaperLib.Ring.IsSFT R := fun hR ↦ hP_not_sft (hR.isSFT_ideal P)
  exact ⟨R, inferInstance, hR_nontriv, P, Q, hP_prime, hQ_prime, hP_eq_map, hP_rad, hP_not_sft,
    hQ_ne, hR_not_sft⟩

end SinglePrimeCounterexample
