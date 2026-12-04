module

public import PaperLib.Algebra.BrauerGroup.Torsion
public import Mathlib.RingTheory.PiTensorProduct

import Mathlib.RingTheory.SimpleRing.Congr
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.Subalgebra.Center
import TauCeti.RingTheory.PiTensorProduct.Equiv

/-!
# Canonical Primary Projections and Tensor-Product Decomposition of Brauer Groups

This module constructs canonical `p`-primary Bézout projections on `BrauerGroup K`, proves the
direct-sum decomposition `BrauerGroup K ≃+ ⨁ p : Nat.Primes, Br(K){p}` over all primes, and
establishes the primary tensor-product factorization and factorwise uniqueness of finite-dimensional
central division `K`-algebras, following:

1. **Canonical `p`-primary Bézout projections and direct-sum decomposition**
   (`TauCeti.BrauerGroup.primaryProj`, `TauCeti.BrauerGroup.brauerGroupEquivDirectSumPrimary`):
   Bézout formula independence, idempotence and orthogonality, prime-factor support and canonical
   factorization `x = ∏ p ∈ (orderOf x).primeFactors, primaryProj K p hp x`, exact local period and
   Schur-index formulas `orderOf (primaryProj K p hp x) = p ^ (orderOf x).factorization p` and
   `index (primaryProj K p hp x) = p ^ (index x).factorization p`, and the direct-sum isomorphism
   `Additive (BrauerGroup K) ≃+ ⨁ p : Nat.Primes, Additive (primaryComponent K p.1)`.
2. **Primary tensor-product decomposition of central division algebras**: existence and `K`-algebra
   uniqueness of `p`-primary central division components `D_p` of degree `p ^ d.factorization p`,
   central-division structure on finite indexed tensor products `⨂[K] i, E i` of pairwise coprime
   degrees, canonical isomorphism `D ≃ₐ[K] ⨂[K] p : d.primeFactors, D_p`, factorwise uniqueness,
   and active witnesses on Hamilton's real quaternions `ℍ[ℝ]`.

## Main declarations

* `TauCeti.BrauerGroup.primaryProj`, `TauCeti.BrauerGroup.primaryProj_eq_zpow`,
  `TauCeti.BrauerGroup.prod_primaryProj_primeFactors_orderOf`,
  `TauCeti.BrauerGroup.orderOf_primaryProj`, `TauCeti.BrauerGroup.index_primaryProj`,
  `TauCeti.BrauerGroup.brauerGroupEquivDirectSumPrimary`: canonical `p`-primary projections, local
  period/index formulas, and direct-sum decomposition over `Nat.Primes`.
* `TauCeti.BrauerGroup.exists_centralDivisionRing_primaryProj`,
  `TauCeti.Algebra.isCentral_piTensorProduct`, `TauCeti.Algebra.isSimpleRing_piTensorProduct`,
  `TauCeti.Algebra.forall_isUnit_piTensorProduct_of_pairwise_coprime_deg`,
  `TauCeti.BrauerGroup.exists_piTensorProduct_primary_centralDivisionRing`,
  `TauCeti.BrauerGroup.nonempty_algEquiv_of_piTensorProduct_primary_centralDivisionRing`: primary
  tensor-product decomposition and uniqueness for central division algebras.
* `TauCeti.BrauerGroup.primaryProj_two_mk_real_quaternion`,
  `TauCeti.BrauerGroup.primaryProj_two_mk_real_quaternion_ne_one`,
  `TauCeti.BrauerGroup.primaryProj_three_mk_real_quaternion`: active witnesses on `ℍ[ℝ]`.
-/

public section

open scoped TensorProduct DirectSum Quaternion
open Module

universe u

/-! ### 1. Canonical `p`-primary projections and direct-sum decomposition -/

namespace TauCeti.BrauerGroup

section PrimaryProjections

private def bezoutCoeff (p N : ℕ) : ℤ :=
  let m := N / p ^ N.factorization p
  Nat.gcdA m (p ^ N.factorization p) * (m : ℤ)

private lemma coprime_div_pow_factorization {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) :
    Nat.Coprime (N / p ^ N.factorization p) (p ^ N.factorization p) :=
  (Nat.coprime_ordCompl hp hN).symm.pow_right (N.factorization p)

private lemma bezoutCoeff_modEq_one {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) :
    bezoutCoeff p N ≡ 1 [ZMOD (p ^ N.factorization p : ℕ)] := by
  dsimp only [bezoutCoeff]
  have hcop : Nat.Coprime (N / p ^ N.factorization p) (p ^ N.factorization p) :=
    coprime_div_pow_factorization hp hN
  have hmod := Int.gcd_a_modEq (N / p ^ N.factorization p) (p ^ N.factorization p)
  rwa [hcop.gcd_eq_one, mul_comm] at hmod

private lemma zpow_eq_of_pow_eq_one_of_modEq {G : Type*} [CommGroup G] {x : G} {p : ℕ}
    (hp : p.Prime) {w : ℕ} {m : ℕ} (hpm : ¬ p ∣ m) (hM : x ^ (p ^ w * m) = 1)
    {u : ℤ} (hu : u * (m : ℤ) ≡ 1 [ZMOD (p ^ w : ℕ)]) :
    x ^ (u * (m : ℤ)) = x ^ bezoutCoeff p (_root_.orderOf x) := by
  set N := _root_.orderOf x
  have hMw_pos : 0 < p ^ w * m := by
    refine Nat.pos_of_ne_zero fun hz ↦ ?_
    rcases mul_eq_zero.mp hz with hpz | hmz
    · exact (pow_ne_zero w hp.ne_zero) hpz
    · exact hpm (hmz ▸ dvd_zero p)
  have hN_pos : 0 < N := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hMw_pos, hM⟩)
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have hN_dvd : N ∣ p ^ w * m := orderOf_dvd_of_pow_eq_one hM
  set v := N.factorization p
  set m₀ := N / p ^ v
  have hN_split : p ^ v * m₀ = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
  have hcop₀ : Nat.Coprime (p ^ v) m₀ := (coprime_div_pow_factorization hp hN_ne).symm
  have hcop_pm : Nat.Coprime (p ^ v) m := (hp.coprime_iff_not_dvd.mpr hpm).pow_left v
  have hpv_dvd_pw : p ^ v ∣ p ^ w := by
    have hpv_dvd : p ^ v ∣ p ^ w * m := (Dvd.intro m₀ hN_split).trans hN_dvd
    exact hcop_pm.dvd_of_dvd_mul_right hpv_dvd
  have hm₀_dvd_m : m₀ ∣ m := by
    have hm₀_dvd : m₀ ∣ m * p ^ w := by
      rw [mul_comm]
      exact (Dvd.intro_left (p ^ v) hN_split).trans hN_dvd
    have hcop_m₀_pw : Nat.Coprime m₀ (p ^ w) :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hN_ne)).symm.pow_right w
    exact hcop_m₀_pw.dvd_of_dvd_mul_right hm₀_dvd
  have hu_mod_pv : u * (m : ℤ) ≡ 1 [ZMOD (p ^ v : ℕ)] :=
    hu.of_dvd (Int.ofNat_dvd.mpr hpv_dvd_pw)
  have hbez_mod_pv : bezoutCoeff p N ≡ 1 [ZMOD (p ^ v : ℕ)] :=
    bezoutCoeff_modEq_one hp hN_ne
  have hdiff_pv : ((p ^ v : ℕ) : ℤ) ∣ u * (m : ℤ) - bezoutCoeff p N :=
    Int.ModEq.dvd (hbez_mod_pv.trans hu_mod_pv.symm)
  have hdiff_m₀ : (m₀ : ℤ) ∣ u * (m : ℤ) - bezoutCoeff p N := by
    refine dvd_sub ?_ ?_
    · exact (Int.ofNat_dvd.mpr hm₀_dvd_m).trans (dvd_mul_left (m : ℤ) u)
    · exact dvd_mul_left (m₀ : ℤ) _
  have hN_int_dvd : (N : ℤ) ∣ u * (m : ℤ) - bezoutCoeff p N := by
    have hcop_int : IsCoprime ((p ^ v : ℕ) : ℤ) (m₀ : ℤ) := hcop₀.cast
    have hmul_dvd := hcop_int.mul_dvd hdiff_pv hdiff_m₀
    rwa [← Nat.cast_mul, hN_split] at hmul_dvd
  obtain ⟨k, hk⟩ := hN_int_dvd
  have heq : u * (m : ℤ) = bezoutCoeff p N + (N : ℤ) * k := sub_eq_iff_eq_add'.mp hk
  rw [heq, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]

/-- Canonical `p`-primary projection homomorphism `π_p : BrauerGroup K →* BrauerGroup K` for a
prime `p`, sending `x` of period `N = p^v m` (`p ∤ m`) to `x ^ (u * m)` where
`u * m ≡ 1 [ZMOD p^v]`. -/
noncomputable def primaryProj (K : Type u) [Field K] (p : ℕ) (hp : p.Prime) :
    BrauerGroup.{u, u} K →* BrauerGroup.{u, u} K where
  toFun x := x ^ bezoutCoeff p (_root_.orderOf x)
  map_one' := one_zpow _
  map_mul' x y := by
    set M := _root_.orderOf x * _root_.orderOf y
    have hM_ne : M ≠ 0 := mul_ne_zero (orderOf_pos x).ne' (orderOf_pos y).ne'
    set w := M.factorization p
    set m := M / p ^ w
    have hM_eq : p ^ w * m = M := Nat.mul_div_cancel' (Nat.ordProj_dvd M p)
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hM_ne
    let u : ℤ := Nat.gcdA m (p ^ w)
    have hu : u * (m : ℤ) ≡ 1 [ZMOD (p ^ w : ℕ)] := by
      have hcop : Nat.Coprime m (p ^ w) := coprime_div_pow_factorization hp hM_ne
      have hmod := Int.gcd_a_modEq m (p ^ w)
      rwa [hcop.gcd_eq_one, mul_comm] at hmod
    have hxM : x ^ (p ^ w * m) = 1 := by
      rw [hM_eq]; change x ^ (_root_.orderOf x * _root_.orderOf y) = 1
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
    have hyM : y ^ (p ^ w * m) = 1 := by
      rw [hM_eq]; change y ^ (_root_.orderOf x * _root_.orderOf y) = 1
      rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    have hxyM : (x * y) ^ (p ^ w * m) = 1 := by rw [mul_pow, hxM, hyM, one_mul]
    rw [← zpow_eq_of_pow_eq_one_of_modEq hp hpm hxyM hu,
      ← zpow_eq_of_pow_eq_one_of_modEq hp hpm hxM hu,
      ← zpow_eq_of_pow_eq_one_of_modEq hp hpm hyM hu, mul_zpow]

variable {K : Type u} [Field K]

/-- **Bézout formula and choice-independence for `primaryProj`**: if `x ^ (p ^ w * m) = 1` with
`¬ p ∣ m` and `u * m ≡ 1 [ZMOD p ^ w]`, then `primaryProj K p hp x = x ^ (u * m)`. -/
theorem primaryProj_eq_zpow {p : ℕ} (hp : p.Prime) (x : BrauerGroup.{u, u} K)
    {w m : ℕ} (hpm : ¬ p ∣ m) (hM : x ^ (p ^ w * m) = 1)
    {u : ℤ} (hu : u * (m : ℤ) ≡ 1 [ZMOD (p ^ w : ℕ)]) :
    primaryProj K p hp x = x ^ (u * (m : ℤ)) :=
  (zpow_eq_of_pow_eq_one_of_modEq hp hpm hM hu).symm

/-- On an element `x` of period `N = p^v * m`, `primaryProj K p hp x` is annihilated by
`p ^ (orderOf x).factorization p`. -/
theorem pow_primaryProj_factorization_orderOf_eq_one {p : ℕ} (hp : p.Prime)
    (x : BrauerGroup.{u, u} K) :
    (primaryProj K p hp x) ^ (p ^ (_root_.orderOf x).factorization p) = 1 := by
  set N := _root_.orderOf x
  set v := N.factorization p
  set m := N / p ^ v
  have hN_eq : p ^ v * m = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
  change (x ^ (Nat.gcdA m (p ^ v) * (m : ℤ))) ^ (p ^ v) = 1
  rw [← zpow_natCast, ← zpow_mul]
  have hexp : Nat.gcdA m (p ^ v) * (m : ℤ) * (p ^ v : ℕ) = (N : ℤ) * Nat.gcdA m (p ^ v) := by
    rw [← hN_eq, Nat.cast_mul]
    ring
  rw [hexp, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]

/-- For every `x : BrauerGroup K`, `primaryProj K p hp x` lies in `primaryComponent K p`. -/
theorem primaryProj_mem_primaryComponent {p : ℕ} (hp : p.Prime) (x : BrauerGroup.{u, u} K) :
    primaryProj K p hp x ∈ primaryComponent K p :=
  mem_primaryComponent_iff.mpr ⟨(_root_.orderOf x).factorization p,
    pow_primaryProj_factorization_orderOf_eq_one hp x⟩

/-- `primaryProj K p hp` fixes every element of `primaryComponent K p`. -/
@[simp, grind =]
theorem primaryProj_eq_self_of_mem {p : ℕ} (hp : p.Prime) {x : BrauerGroup.{u, u} K}
    (hx : x ∈ primaryComponent K p) :
    primaryProj K p hp x = x := by
  obtain ⟨k, hk⟩ := mem_primaryComponent_iff.mp hx
  have h1 : ¬ p ∣ 1 := hp.not_dvd_one
  have hM : x ^ (p ^ k * 1) = 1 := by rwa [mul_one]
  have hu : (1 : ℤ) * (1 : ℕ) ≡ 1 [ZMOD (p ^ k : ℕ)] := by simp
  rw [primaryProj_eq_zpow hp x h1 hM hu]
  simp

/-- `primaryProj K p hp` is idempotent: `π_p(π_p(x)) = π_p(x)`. -/
@[simp, grind =]
theorem primaryProj_idem {p : ℕ} (hp : p.Prime) (x : BrauerGroup.{u, u} K) :
    primaryProj K p hp (primaryProj K p hp x) = primaryProj K p hp x :=
  primaryProj_eq_self_of_mem hp (primaryProj_mem_primaryComponent hp x)

/-- For distinct primes `p ≠ q`, `primaryProj K p hp` annihilates every element of
`primaryComponent K q`. -/
theorem primaryProj_eq_one_of_mem_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    {x : BrauerGroup.{u, u} K} (hx : x ∈ primaryComponent K q) :
    primaryProj K p hp x = 1 := by
  obtain ⟨k, hk⟩ := mem_primaryComponent_iff.mp hx
  have hpm : ¬ p ∣ q ^ k := fun hdvd ↦
    hne ((Nat.Prime.dvd_iff_eq hq hp.ne_one).mp (hp.dvd_of_dvd_pow hdvd)).symm
  have hM : x ^ (p ^ 0 * q ^ k) = 1 := by simpa using hk
  have hu : (0 : ℤ) * (q ^ k : ℕ) ≡ 1 [ZMOD (p ^ 0 : ℕ)] := by
    simp [Int.ModEq]
  rw [primaryProj_eq_zpow hp x hpm hM hu, zero_mul, zpow_zero]

/-- Orthogonality of primary projections: `π_p(π_q(x)) = 1` for primes `p ≠ q`. -/
@[simp, grind =]
theorem primaryProj_primaryProj_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (x : BrauerGroup.{u, u} K) :
    primaryProj K p hp (primaryProj K q hq x) = 1 :=
  primaryProj_eq_one_of_mem_ne hp hq hne (primaryProj_mem_primaryComponent hq x)

/-- **Exact local period of `primaryProj`**: for every prime `p` and `x : BrauerGroup K`,
`orderOf (primaryProj K p hp x) = p ^ (orderOf x).factorization p`. -/
@[simp, grind =]
theorem orderOf_primaryProj {p : ℕ} (hp : p.Prime) (x : BrauerGroup.{u, u} K) :
    _root_.orderOf (primaryProj K p hp x) = p ^ (_root_.orderOf x).factorization p := by
  set N := _root_.orderOf x
  have hN_ne : N ≠ 0 := (orderOf_pos x).ne'
  set v := N.factorization p
  set m := N / p ^ v
  have hN_eq : p ^ v * m = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N p)
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one (pow_primaryProj_factorization_orderOf_eq_one hp x)
  · set d := _root_.orderOf (primaryProj K p hp x)
    have hcop : Nat.Coprime m (p ^ v) := coprime_div_pow_factorization hp hN_ne
    have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m (p ^ v) + (p ^ v : ℕ) * Nat.gcdB m (p ^ v) := by
      have h0 := Nat.gcd_eq_gcd_ab m (p ^ v)
      rwa [hcop.gcd_eq_one, Nat.cast_one] at h0
    set a : ℤ := Nat.gcdA m (p ^ v)
    set b : ℤ := Nat.gcdB m (p ^ v)
    have hxdm : x ^ (d * m) = 1 := by
      have hcast : (x : BrauerGroup K) ^ ((d * m : ℕ) : ℤ) = 1 := by
        have h1 : ((d * m : ℕ) : ℤ) = (1 : ℤ) * (d * m : ℕ) := (one_mul _).symm
        rw [h1, hbez]
        have hexp : ((m : ℤ) * a + (p ^ v : ℕ) * b) * (d * m : ℕ) =
            (a * m) * (d : ℤ) * (m : ℤ) + (N : ℤ) * (b * d) := by
          rw [← hN_eq]; push_cast; ring
        rw [hexp, zpow_add, zpow_mul, zpow_mul]
        have hproj : x ^ (a * (m : ℤ)) = primaryProj K p hp x := (rfl)
        have hd_pow : (primaryProj K p hp x) ^ (d : ℤ) = 1 :=
          (zpow_natCast _ d).trans (pow_orderOf_eq_one _)
        have hN_pow : x ^ (N : ℤ) = 1 := (zpow_natCast x N).trans (pow_orderOf_eq_one x)
        rw [hproj, hd_pow, one_zpow, one_mul, zpow_mul, hN_pow, one_zpow]
      rwa [zpow_natCast] at hcast
    have hN_dvd_dm : p ^ v * m ∣ d * m := hN_eq.symm ▸ orderOf_dvd_of_pow_eq_one hxdm
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (orderOf_pos x) (Nat.ordProj_dvd N p))
      (pow_pos hp.pos v)
    exact (mul_dvd_mul_iff_right hm_pos.ne').mp hN_dvd_dm

/-- For any prime `p`, `primaryProj K p hp x ≠ 1 ↔ p ∣ orderOf x`. -/
theorem primaryProj_ne_one_iff_dvd_orderOf {p : ℕ} (hp : p.Prime) (x : BrauerGroup.{u, u} K) :
    primaryProj K p hp x ≠ 1 ↔ p ∣ _root_.orderOf x := by
  rw [Ne, ← orderOf_eq_one_iff, orderOf_primaryProj hp x]
  rcases eq_or_ne ((_root_.orderOf x).factorization p) 0 with h0 | hne
  · rw [h0, pow_zero]
    refine ⟨fun h ↦ False.elim (h rfl), fun hdvd ↦ ?_⟩
    have hpos : 0 < (_root_.orderOf x).factorization p :=
      hp.factorization_pos_of_dvd (orderOf_pos x).ne' hdvd
    exact False.elim (hpos.ne' h0)
  · refine ⟨fun _ ↦ Nat.dvd_of_factorization_pos hne, fun _ hc ↦ ?_⟩
    have hp1 : p ≤ 1 := by
      have hge : p ^ 1 ≤ p ^ (_root_.orderOf x).factorization p :=
        Nat.pow_le_pow_right hp.pos (Nat.one_le_iff_ne_zero.mpr hne)
      simpa [hc] using hge
    exact not_lt_of_ge hp1 hp.one_lt

/-- A prime `p` lies in `(orderOf x).primeFactors` iff `primaryProj K p hp x ≠ 1`. -/
theorem mem_primeFactors_orderOf_iff_primaryProj_ne_one {p : ℕ} (hp : p.Prime)
    (x : BrauerGroup.{u, u} K) :
    p ∈ (_root_.orderOf x).primeFactors ↔ primaryProj K p hp x ≠ 1 := by
  rw [Nat.mem_primeFactors, primaryProj_ne_one_iff_dvd_orderOf hp]
  exact ⟨fun h ↦ h.2.1, fun hdvd ↦ ⟨hp, hdvd, (orderOf_pos x).ne'⟩⟩

/-- A prime `p` lies in `(index x).primeFactors` iff `primaryProj K p hp x ≠ 1`. -/
theorem mem_primeFactors_index_iff_primaryProj_ne_one {p : ℕ} (hp : p.Prime)
    (x : BrauerGroup.{u, u} K) :
    p ∈ (PaperLib.BrauerGroup.index x).primeFactors ↔ primaryProj K p hp x ≠ 1 := by
  rw [Nat.mem_primeFactors, primaryProj_ne_one_iff_dvd_orderOf hp,
    ← prime_dvd_index_iff_dvd_orderOf hp]
  exact ⟨fun h ↦ h.2.1, fun hdvd ↦ ⟨hp, hdvd, PaperLib.BrauerGroup.index_ne_zero x⟩⟩

/-- **Canonical primary factorization**: every Brauer class `x : BrauerGroup K` is the product of
its `p`-primary projections over the prime factors of `orderOf x`. -/
theorem prod_primaryProj_primeFactors_orderOf (x : BrauerGroup.{u, u} K) :
    (∏ p ∈ (_root_.orderOf x).primeFactors.attach,
      primaryProj K p.1 (Nat.prime_of_mem_primeFactors p.2) x) = x := by
  set N := _root_.orderOf x
  have hN_ne : N ≠ 0 := (orderOf_pos x).ne'
  let S : ℤ := ∑ p ∈ N.primeFactors.attach, bezoutCoeff p.1 N
  have hprod : (∏ p ∈ N.primeFactors.attach,
      primaryProj K p.1 (Nat.prime_of_mem_primeFactors p.2) x) = x ^ S := by
    dsimp only [S]
    induction N.primeFactors.attach using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ← ih]
      rfl
  rw [hprod]
  have hmod_all : ∀ p ∈ N.primeFactors.attach,
      S ≡ 1 [ZMOD (p.1 ^ N.factorization p.1 : ℕ)] := by
    rintro ⟨q, hq⟩ hq_mem
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    dsimp only [S]
    rw [← Finset.add_sum_erase _ _ hq_mem]
    have h1 : bezoutCoeff q N ≡ 1 [ZMOD (q ^ N.factorization q : ℕ)] :=
      bezoutCoeff_modEq_one hq_prime hN_ne
    have h0 : (∑ r ∈ N.primeFactors.attach.erase ⟨q, hq⟩, bezoutCoeff r.1 N) ≡
        0 [ZMOD (q ^ N.factorization q : ℕ)] := by
      rw [Int.modEq_zero_iff_dvd]
      refine Finset.dvd_sum fun ⟨r, hr⟩ hr_er ↦ ?_
      have hne_qr : r ≠ q := fun heq ↦ by
        subst heq
        exact (Finset.mem_erase.mp hr_er).1 rfl
      set eq := q ^ N.factorization q
      set er := r ^ N.factorization r
      have hmul : eq * er ∣ N :=
        ((Nat.coprime_primes hq_prime (Nat.prime_of_mem_primeFactors hr)).mpr
          hne_qr.symm).pow _ _ |>.mul_dvd_of_dvd_of_dvd
          (Nat.ordProj_dvd N q) (Nat.ordProj_dvd N r)
      have hdiv : eq ∣ N / er := by
        obtain ⟨c, hc⟩ := hmul
        have hr_pos : 0 < er := pow_pos (Nat.prime_of_mem_primeFactors hr).pos _
        refine ⟨c, ?_⟩
        apply Nat.eq_of_mul_eq_mul_right hr_pos
        calc
          N / er * er = N := Nat.div_mul_cancel (Nat.ordProj_dvd N r)
          _ = eq * er * c := hc
          _ = eq * c * er := by ring
      exact (Int.ofNat_dvd.mpr hdiv).trans (dvd_mul_left _ _)
    simpa using h1.add h0
  have hN_dvd : (N : ℤ) ∣ S - 1 := by
    have hfact : N = ∏ p ∈ N.primeFactors.attach, p.1 ^ N.factorization p.1 := by
      have h0 : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        Nat.prod_primeFactors_pow_factorization (n := N) hN_ne
      exact h0.trans (Finset.prod_attach N.primeFactors fun p ↦ p ^ N.factorization p).symm
    rw [hfact, Nat.cast_prod]
    have hpair : (N.primeFactors.attach : Set {p // p ∈ N.primeFactors}).Pairwise
        fun a b ↦ IsCoprime ((a.1 ^ N.factorization a.1 : ℕ) : ℤ)
          ((b.1 ^ N.factorization b.1 : ℕ) : ℤ) := by
      intro a _ b _ hab
      exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors a.2)
        (Nat.prime_of_mem_primeFactors b.2)).mpr (Subtype.coe_ne_coe.mpr hab)).pow _ _).cast
    exact Finset.prod_dvd_of_coprime hpair fun p hp ↦ (hmod_all p hp).symm.dvd
  obtain ⟨k, hk⟩ := hN_dvd
  have hS : S = 1 + (N : ℤ) * k := sub_eq_iff_eq_add'.mp hk
  rw [hS, zpow_add, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]

/-- **Exact local Schur index of `primaryProj`**: for every prime `p` and `x : BrauerGroup K`,
`index (primaryProj K p hp x) = p ^ (index x).factorization p`. -/
@[simp, grind =]
theorem index_primaryProj {p : ℕ} (hp : p.Prime) (x : BrauerGroup.{u, u} K) :
    PaperLib.BrauerGroup.index (primaryProj K p hp x) =
      p ^ (PaperLib.BrauerGroup.index x).factorization p := by
  by_cases hp_ord : p ∣ _root_.orderOf x
  · have hp_mem_ord : p ∈ (_root_.orderOf x).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hp_ord, (orderOf_pos x).ne'⟩
    choose e he using fun q : (_root_.orderOf x).primeFactors ↦
      (mem_primaryComponent_iff_exists_index_eq_pow (Nat.prime_of_mem_primeFactors q.2)).mp
        (primaryProj_mem_primaryComponent (Nat.prime_of_mem_primeFactors q.2) x)
    have hcop : ((_root_.orderOf x).primeFactors.attach :
        Set {q // q ∈ (_root_.orderOf x).primeFactors}).Pairwise
        fun (a b : {q // q ∈ (_root_.orderOf x).primeFactors}) ↦
          Nat.Coprime
            (PaperLib.BrauerGroup.index
              (primaryProj K a.1 (Nat.prime_of_mem_primeFactors a.2) x))
            (PaperLib.BrauerGroup.index
              (primaryProj K b.1 (Nat.prime_of_mem_primeFactors b.2) x)) := by
      intro a _ b _ hab
      rw [he a, he b]
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors a.2)
        (Nat.prime_of_mem_primeFactors b.2)).mpr (Subtype.coe_ne_coe.mpr hab)).pow _ _
    have hidx_prod : PaperLib.BrauerGroup.index x =
        ∏ q ∈ (_root_.orderOf x).primeFactors.attach, q.1 ^ e q := by
      conv_lhs => rw [← prod_primaryProj_primeFactors_orderOf x]
      rw [index_finset_prod_of_pairwise_coprime _ _ hcop]
      exact Finset.prod_congr rfl fun q _ ↦ he q
    have hfact_prod : (∏ q ∈ (_root_.orderOf x).primeFactors.attach, q.1 ^ e q).factorization p =
        e ⟨p, hp_mem_ord⟩ := by
      have hne0 : ∀ q ∈ (_root_.orderOf x).primeFactors.attach, q.1 ^ e q ≠ 0 :=
        fun q _ ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors q.2).ne_zero
      rw [Nat.factorization_prod_apply hne0]
      rw [Finset.sum_eq_single ⟨p, hp_mem_ord⟩]
      · simp [(Nat.prime_of_mem_primeFactors hp_mem_ord).factorization_pow]
      · intro q _ hqp
        rw [(Nat.prime_of_mem_primeFactors q.2).factorization_pow,
          Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hqp.symm)]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_attach _ _))
    rw [hidx_prod, hfact_prod, ← he ⟨p, hp_mem_ord⟩]
  · have hproj1 : primaryProj K p hp x = 1 :=
      not_not.mp (mt (primaryProj_ne_one_iff_dvd_orderOf hp x).mp hp_ord)
    have hp_idx : ¬ p ∣ PaperLib.BrauerGroup.index x :=
      mt (prime_dvd_index_iff_dvd_orderOf hp x).mp hp_ord
    have hfact0 : (PaperLib.BrauerGroup.index x).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hp_idx
    rw [hproj1, PaperLib.BrauerGroup.index_one, hfact0, pow_zero]

end PrimaryProjections

section DirectSumPrimary

private abbrev PrimarySummand (K : Type u) [Field K] (p : Nat.Primes) : Type (u + 1) :=
  Additive (primaryComponent K (p : ℕ))

private noncomputable def toPrimaryDirectSumFun (K : Type u) [Field K]
    (x : Additive (BrauerGroup.{u, u} K)) :
    ⨁ p : Nat.Primes, PrimarySummand K p :=
  ∑ q ∈ (_root_.orderOf x.toMul).primeFactors.attach,
    DirectSum.of (PrimarySummand K) (⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ : Nat.Primes)
      (Additive.ofMul ⟨primaryProj K q.1 (Nat.prime_of_mem_primeFactors q.2) x.toMul,
        primaryProj_mem_primaryComponent (Nat.prime_of_mem_primeFactors q.2) x.toMul⟩)

private lemma primarySummand_eq {K : Type u} [Field K] {p : Nat.Primes}
    {a b : PrimarySummand K p}
    (h : (a.toMul : BrauerGroup.{u, u} K) = (b.toMul : BrauerGroup.{u, u} K)) :
    a = b :=
  Additive.toMul.injective (Subtype.ext h)

private lemma toPrimaryDirectSumFun_apply (K : Type u) [Field K]
    (x : Additive (BrauerGroup.{u, u} K)) (p : Nat.Primes) :
    toPrimaryDirectSumFun K x p =
      Additive.ofMul ⟨primaryProj K (p : ℕ) p.prop x.toMul,
        primaryProj_mem_primaryComponent p.prop x.toMul⟩ := by
  dsimp only [toPrimaryDirectSumFun]
  rw [DirectSum.sum_apply]
  by_cases hp : (p : ℕ) ∈ (_root_.orderOf x.toMul).primeFactors
  · rw [Finset.sum_eq_single ⟨(p : ℕ), hp⟩]
    · have hp_eq : (⟨(p : ℕ), Nat.prime_of_mem_primeFactors hp⟩ : Nat.Primes) = p :=
        Subtype.ext rfl
      have hterm : DirectSum.of (PrimarySummand K)
          (⟨(p : ℕ), Nat.prime_of_mem_primeFactors hp⟩ : Nat.Primes)
          (Additive.ofMul ⟨primaryProj K (p : ℕ) (Nat.prime_of_mem_primeFactors hp) x.toMul,
            primaryProj_mem_primaryComponent (Nat.prime_of_mem_primeFactors hp) x.toMul⟩) =
          DirectSum.of (PrimarySummand K) p
            (Additive.ofMul ⟨primaryProj K (p : ℕ) p.prop x.toMul,
              primaryProj_mem_primaryComponent p.prop x.toMul⟩) := by
        cases p with
        | mk pv pp =>
          have hpp : Nat.prime_of_mem_primeFactors hp = pp := Subsingleton.elim _ _
          cases hpp
          rfl
      rw [hterm]
      exact DirectSum.of_eq_same p _
    · intro q _ hqp
      have hne : (⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ : Nat.Primes) ≠ p :=
        fun h ↦ hqp (Subtype.ext (congrArg (fun r : Nat.Primes ↦ (r : ℕ)) h))
      exact DirectSum.of_eq_of_ne _ _ _ hne.symm
    · intro hnot
      exact False.elim (hnot (Finset.mem_attach _ _))
  · have hproj1 : primaryProj K (p : ℕ) p.prop x.toMul = 1 :=
      not_not.mp (mt (mem_primeFactors_orderOf_iff_primaryProj_ne_one p.prop x.toMul).mpr hp)
    have hrhs : (Additive.ofMul ⟨primaryProj K (p : ℕ) p.prop x.toMul,
        primaryProj_mem_primaryComponent p.prop x.toMul⟩ : PrimarySummand K p) = 0 := by
      refine primarySummand_eq ?_
      simpa using hproj1
    rw [hrhs]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hne : (⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ : Nat.Primes) ≠ p :=
      fun h ↦ hp ((congrArg (fun r : Nat.Primes ↦ (r : ℕ)) h) ▸ q.2)
    exact DirectSum.of_eq_of_ne _ _ _ hne.symm

private noncomputable def toPrimaryDirectSumHom (K : Type u) [Field K] :
    Additive (BrauerGroup.{u, u} K) →+ ⨁ p : Nat.Primes, PrimarySummand K p where
  toFun := toPrimaryDirectSumFun K
  map_zero' := DirectSum.ext fun p ↦ primarySummand_eq <| by
    rw [toPrimaryDirectSumFun_apply, DirectSum.zero_apply]; simp
  map_add' x y := DirectSum.ext fun p ↦ primarySummand_eq <| by
    rw [DirectSum.add_apply, toPrimaryDirectSumFun_apply, toPrimaryDirectSumFun_apply,
      toPrimaryDirectSumFun_apply]; simp [toMul_add, map_mul]

private noncomputable def fromPrimaryDirectSumHom (K : Type u) [Field K] :
    (⨁ p : Nat.Primes, PrimarySummand K p) →+ Additive (BrauerGroup.{u, u} K) :=
  DirectSum.toAddMonoid fun p : Nat.Primes ↦
    (Subgroup.subtype (primaryComponent K (p : ℕ))).toAdditive

private lemma fromPrimaryDirectSumHom_of (K : Type u) [Field K] (p : Nat.Primes)
    (z : PrimarySummand K p) :
    (fromPrimaryDirectSumHom K (DirectSum.of (PrimarySummand K) p z)).toMul =
      (z.toMul : BrauerGroup.{u, u} K) := by
  dsimp only [fromPrimaryDirectSumHom]
  rw [DirectSum.toAddMonoid_of]
  rfl

/-- **Canonical primary direct-sum decomposition of `BrauerGroup K`**: assembling the `p`-primary
projections `(primaryProj K (p : ℕ) p.prop)_{p : Nat.Primes}` yields an additive group isomorphism
`Additive (BrauerGroup K) ≃+ ⨁ p : Nat.Primes, Additive (primaryComponent K (p : ℕ))`. -/
noncomputable def brauerGroupEquivDirectSumPrimary (K : Type u) [Field K] :
    Additive (BrauerGroup.{u, u} K) ≃+
      ⨁ p : Nat.Primes, Additive (primaryComponent K (p : ℕ)) :=
  AddMonoidHom.toAddEquiv (toPrimaryDirectSumHom K) (fromPrimaryDirectSumHom K)
    (AddMonoidHom.ext fun x ↦ by
      apply Additive.toMul.injective
      change (fromPrimaryDirectSumHom K (toPrimaryDirectSumFun K x)).toMul = x.toMul
      dsimp only [toPrimaryDirectSumFun]
      rw [map_sum, toMul_sum]
      refine Eq.trans (Finset.prod_congr rfl fun q _ ↦ ?_)
        (prod_primaryProj_primeFactors_orderOf x.toMul)
      exact fromPrimaryDirectSumHom_of K ⟨q.1, Nat.prime_of_mem_primeFactors q.2⟩ _)
    (AddMonoidHom.ext fun f ↦ by
      refine DirectSum.induction_on f (map_zero _) (fun q z ↦ ?_) (fun g₁ g₂ hg₁ hg₂ ↦ ?_)
      · refine DirectSum.ext fun p ↦ primarySummand_eq ?_
        have hlhs : ((toPrimaryDirectSumHom K
            (fromPrimaryDirectSumHom K (DirectSum.of (PrimarySummand K) q z)) p).toMul :
            BrauerGroup K) =
            primaryProj K (p : ℕ) p.prop (z.toMul : BrauerGroup K) := by
          change ((toPrimaryDirectSumFun K
            (fromPrimaryDirectSumHom K (DirectSum.of (PrimarySummand K) q z)) p).toMul :
              BrauerGroup K) = _
          rw [toPrimaryDirectSumFun_apply, fromPrimaryDirectSumHom_of]
          rfl
        rw [AddMonoidHom.comp_apply, hlhs, AddMonoidHom.id_apply]
        by_cases hpq : p = q
        · subst hpq
          rw [DirectSum.of_eq_same]
          exact primaryProj_eq_self_of_mem p.prop z.toMul.2
        · have hzero : (DirectSum.of (PrimarySummand K) q z) p = 0 :=
            DirectSum.of_eq_of_ne (β := PrimarySummand K) q p z hpq
          rw [hzero, toMul_zero, Subgroup.coe_one]
          have hne_nat : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Subtype.ext h)
          exact primaryProj_eq_one_of_mem_ne p.prop q.prop hne_nat z.toMul.2
      · simp only [AddMonoidHom.comp_apply, map_add] at hg₁ hg₂ ⊢; rw [hg₁, hg₂])

/-- Coordinate evaluation of `brauerGroupEquivDirectSumPrimary K` at a prime `p : Nat.Primes`
recovers `primaryProj K (p : ℕ) p.prop`. -/
@[simp, grind =]
theorem brauerGroupEquivDirectSumPrimary_apply (K : Type u) [Field K]
    (x : BrauerGroup.{u, u} K) (p : Nat.Primes) :
    (((brauerGroupEquivDirectSumPrimary K (Additive.ofMul x) p).toMul :
      primaryComponent K (p : ℕ)) : BrauerGroup.{u, u} K) = primaryProj K (p : ℕ) p.prop x := by
  have h := toPrimaryDirectSumFun_apply K (Additive.ofMul x) p
  exact congrArg (fun z : PrimarySummand K p ↦ (z.toMul : BrauerGroup K)) h

/-- Inverse evaluation of `brauerGroupEquivDirectSumPrimary K` on a single `p`-primary summand
recovers the subgroup inclusion into `BrauerGroup K`. -/
@[simp, grind =]
theorem brauerGroupEquivDirectSumPrimary_symm_of (K : Type u) [Field K]
    (p : Nat.Primes) (y : primaryComponent K (p : ℕ)) :
    ((brauerGroupEquivDirectSumPrimary K).symm
      (DirectSum.of (fun q : Nat.Primes ↦ Additive (primaryComponent K (q : ℕ)))
        p (Additive.ofMul y))).toMul = (y : BrauerGroup.{u, u} K) :=
  fromPrimaryDirectSumHom_of K p (Additive.ofMul y)

end DirectSumPrimary

end TauCeti.BrauerGroup

/-! ### 2. Primary tensor-product decomposition of central division algebras -/

namespace TauCeti.Algebra

section PiTensorCentralDivision

/-- Any finite indexed tensor product `⨂[K] i, A i` of finite-dimensional `K`-algebras is
finite-dimensional over `K`. -/
theorem finiteDimensional_piTensorProduct {K : Type u} [Field K] {ι : Type*} [Finite ι]
    (A : ι → Type u) [∀ i, Ring (A i)] [∀ i, _root_.Algebra K (A i)]
    [∀ i, FiniteDimensional K (A i)] :
    FiniteDimensional K (⨂[K] i, A i) := by
  refine Finite.induction_empty_option
    (P := fun α ↦ ∀ (B : α → Type u) [∀ i, Ring (B i)] [∀ i, _root_.Algebra K (B i)]
      [∀ i, FiniteDimensional K (B i)], FiniteDimensional K (⨂[K] i, B i))
    (fun {α β} e ih B _ _ _ ↦ ?_)
    (fun B _ _ _ ↦ ?_)
    (fun {α} _ ih B _ _ _ ↦ ?_)
    ι A
  · have _ : FiniteDimensional K (⨂[K] i : α, B (e i)) := ih (fun i ↦ B (e i))
    exact Module.Finite.equiv (PiTensorProduct.reindexAlgEquiv (R := K) B e.symm).symm.toLinearEquiv
  · exact Module.Finite.equiv (PiTensorProduct.isEmptyAlgEquiv (R := K) PEmpty B).symm.toLinearEquiv
  · have _ : FiniteDimensional K (⨂[K] i : α, B (some i)) := ih (fun i ↦ B (some i))
    exact Module.Finite.equiv (PiTensorProduct.optionAlgEquiv (R := K) B).symm.toLinearEquiv

/-- Any finite indexed tensor product `⨂[K] i, A i` of central `K`-algebras over a field `K` is
central over `K`. -/
theorem isCentral_piTensorProduct {K : Type u} [Field K] {ι : Type*} [Finite ι]
    (A : ι → Type u) [∀ i, Ring (A i)] [∀ i, _root_.Algebra K (A i)]
    [∀ i, _root_.Algebra.IsCentral K (A i)] :
    _root_.Algebra.IsCentral K (⨂[K] i, A i) := by
  refine Finite.induction_empty_option
    (P := fun α ↦ ∀ (B : α → Type u) [∀ i, Ring (B i)] [∀ i, _root_.Algebra K (B i)]
      [∀ i, _root_.Algebra.IsCentral K (B i)], _root_.Algebra.IsCentral K (⨂[K] i, B i))
    (fun {α β} e ih B _ _ _ ↦ ?_)
    (fun B _ _ _ ↦ ?_)
    (fun {α} _ ih B _ _ _ ↦ ?_)
    ι A
  · have _ := ih (fun i ↦ B (e i))
    exact _root_.Algebra.IsCentral.of_algEquiv' K
      (PiTensorProduct.reindexAlgEquiv (R := K) B e.symm).symm
  · exact _root_.Algebra.IsCentral.of_algEquiv' K
      (PiTensorProduct.isEmptyAlgEquiv (R := K) PEmpty B).symm
  · have _ := ih (fun i ↦ B (some i))
    exact _root_.Algebra.IsCentral.of_algEquiv' K
      (PiTensorProduct.optionAlgEquiv (R := K) B).symm

/-- Any finite indexed tensor product `⨂[K] i, A i` of central simple `K`-algebras over a field `K`
is a simple ring. -/
theorem isSimpleRing_piTensorProduct {K : Type u} [Field K] {ι : Type*} [Finite ι]
    (A : ι → Type u) [∀ i, Ring (A i)] [∀ i, _root_.Algebra K (A i)]
    [∀ i, _root_.Algebra.IsCentral K (A i)] [∀ i, IsSimpleRing (A i)] :
    IsSimpleRing (⨂[K] i, A i) := by
  refine Finite.induction_empty_option
    (P := fun α ↦ ∀ (B : α → Type u) [∀ i, Ring (B i)] [∀ i, _root_.Algebra K (B i)]
      [∀ i, _root_.Algebra.IsCentral K (B i)] [∀ i, IsSimpleRing (B i)],
      IsSimpleRing (⨂[K] i, B i))
    (fun {α β} e ih B _ _ _ _ ↦ ?_)
    (fun B _ _ _ _ ↦ ?_)
    (fun {α} _ ih B _ _ _ _ ↦ ?_)
    ι A
  · exact IsSimpleRing.of_ringEquiv
      (PiTensorProduct.reindexAlgEquiv (R := K) B e.symm).symm.toRingEquiv
      (ih (fun i ↦ B (e i)))
  · exact IsSimpleRing.of_ringEquiv
      (PiTensorProduct.isEmptyAlgEquiv (R := K) PEmpty B).symm.toRingEquiv
      inferInstance
  · have _ := isCentral_piTensorProduct (K := K) (fun i : α ↦ B (some i))
    have _ := ih (fun i ↦ B (some i))
    exact IsSimpleRing.of_ringEquiv
      (PiTensorProduct.optionAlgEquiv (R := K) B).symm.toRingEquiv
      inferInstance

/-- The degree of a finite indexed tensor product `⨂[K] i, A i` of finite-dimensional central simple
`K`-algebras is the product of the degrees `∏ i, deg K (A i)`. -/
theorem deg_piTensorProduct {K : Type u} [Field K] {ι : Type*} [Fintype ι]
    (A : ι → Type u) [∀ i, Ring (A i)] [∀ i, _root_.Algebra K (A i)]
    [∀ i, _root_.Algebra.IsCentral K (A i)] [∀ i, IsSimpleRing (A i)]
    [∀ i, FiniteDimensional K (A i)] :
    deg K (⨂[K] i, A i) = ∏ i, deg K (A i) := by
  refine Fintype.induction_empty_option
    (P := fun α ↦ ∀ (B : α → Type u) [∀ i, Ring (B i)] [∀ i, _root_.Algebra K (B i)]
      [∀ i, _root_.Algebra.IsCentral K (B i)] [∀ i, IsSimpleRing (B i)]
      [∀ i, FiniteDimensional K (B i)], deg K (⨂[K] i, B i) = ∏ i, deg K (B i))
    (fun α β _ e ih B _ _ _ _ _ ↦ ?_)
    (fun B _ _ _ _ _ ↦ ?_)
    (fun α _ ih B _ _ _ _ _ ↦ ?_)
    ι A
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    have hdeg_e : deg K (⨂[K] i : β, B i) = deg K (⨂[K] i : α, B (e i)) :=
      deg_eq_of_algEquiv (PiTensorProduct.reindexAlgEquiv (R := K) B e.symm)
    rw [hdeg_e, ih (fun i ↦ B (e i))]
    exact Equiv.prod_comp e fun j ↦ deg K (B j)
  · rw [deg_eq_of_algEquiv (PiTensorProduct.isEmptyAlgEquiv (R := K) PEmpty B), deg_self]
    simp
  · classical
    have _ := finiteDimensional_piTensorProduct (K := K) (fun i : α ↦ B (some i))
    have _ := isCentral_piTensorProduct (K := K) (fun i : α ↦ B (some i))
    have _ := isSimpleRing_piTensorProduct (K := K) (fun i : α ↦ B (some i))
    rw [deg_eq_of_algEquiv (PiTensorProduct.optionAlgEquiv (R := K) B),
      deg_tensorProduct, ih (fun i ↦ B (some i)), Fintype.prod_option, mul_comm]

/-- In `BrauerGroup K`, the class of a finite indexed tensor product `⨂[K] i, A i` of
finite-dimensional central simple `K`-algebras (indexed by `ι : Type u`) equals
`∏ i, mk (CSA.of K (A i))`. -/
theorem mk_piTensorProduct {K : Type u} [Field K] {ι : Type u} [Fintype ι]
    (A : ι → Type u) [∀ i, Ring (A i)] [∀ i, _root_.Algebra K (A i)]
    [∀ i, _root_.Algebra.IsCentral K (A i)] [∀ i, IsSimpleRing (A i)]
    [∀ i, FiniteDimensional K (A i)] :
    @BrauerGroup.mk K _ (@CSA.of K _ (⨂[K] i, A i) _ _
      (isCentral_piTensorProduct (K := K) A) (isSimpleRing_piTensorProduct (K := K) A)
      (finiteDimensional_piTensorProduct (K := K) A)) =
      ∏ i, BrauerGroup.mk (CSA.of K (A i)) := by
  refine Fintype.induction_empty_option
    (P := fun α ↦ ∀ (B : α → Type u) [∀ i, Ring (B i)] [∀ i, _root_.Algebra K (B i)]
      [∀ i, _root_.Algebra.IsCentral K (B i)] [∀ i, IsSimpleRing (B i)]
      [∀ i, FiniteDimensional K (B i)],
      @BrauerGroup.mk K _ (@CSA.of K _ (⨂[K] i, B i) _ _
        (isCentral_piTensorProduct (K := K) B) (isSimpleRing_piTensorProduct (K := K) B)
        (finiteDimensional_piTensorProduct (K := K) B)) =
        ∏ i, BrauerGroup.mk (CSA.of K (B i)))
    (fun α β _ e ih B _ _ _ _ _ ↦ ?_)
    (fun B _ _ _ _ _ ↦ ?_)
    (fun α _ ih B _ _ _ _ _ ↦ ?_)
    ι A
  · let _ : Fintype α := Fintype.ofEquiv β e.symm
    let cB : CSA.{u, u} K := @CSA.of K _ (⨂[K] i, B i) _ _
      (isCentral_piTensorProduct (K := K) B) (isSimpleRing_piTensorProduct (K := K) B)
      (finiteDimensional_piTensorProduct (K := K) B)
    let cBe : CSA.{u, u} K := @CSA.of K _ (⨂[K] i : α, B (e i)) _ _
      (isCentral_piTensorProduct (K := K) (fun i ↦ B (e i)))
      (isSimpleRing_piTensorProduct (K := K) (fun i ↦ B (e i)))
      (finiteDimensional_piTensorProduct (K := K) (fun i ↦ B (e i)))
    have hmk_e : BrauerGroup.mk cB = BrauerGroup.mk cBe :=
      BrauerGroup.mk_eq_mk_of_algEquiv (A := cB) (B := cBe)
        (PiTensorProduct.reindexAlgEquiv (R := K) B e.symm)
    exact hmk_e.trans ((ih (fun i ↦ B (e i))).trans
      (Equiv.prod_comp e fun j ↦ BrauerGroup.mk (CSA.of K (B j))))
  · let cB : CSA.{u, u} K := @CSA.of K _ (⨂[K] i, B i) _ _
      (isCentral_piTensorProduct (K := K) B) (isSimpleRing_piTensorProduct (K := K) B)
      (finiteDimensional_piTensorProduct (K := K) B)
    have hmk_0 : BrauerGroup.mk cB = BrauerGroup.mk (CSA.base K) :=
      BrauerGroup.mk_eq_mk_of_algEquiv (A := cB) (B := CSA.base K)
        (PiTensorProduct.isEmptyAlgEquiv (R := K) PEmpty B)
    exact hmk_0.trans (by simp)
  · classical
    let cB : CSA.{u, u} K := @CSA.of K _ (⨂[K] i, B i) _ _
      (isCentral_piTensorProduct (K := K) B) (isSimpleRing_piTensorProduct (K := K) B)
      (finiteDimensional_piTensorProduct (K := K) B)
    let cSome : CSA.{u, u} K := @CSA.of K _ (⨂[K] i : α, B (some i)) _ _
      (isCentral_piTensorProduct (K := K) (fun i : α ↦ B (some i)))
      (isSimpleRing_piTensorProduct (K := K) (fun i : α ↦ B (some i)))
      (finiteDimensional_piTensorProduct (K := K) (fun i : α ↦ B (some i)))
    let cNone : CSA.{u, u} K := CSA.of K (B none)
    have hmk_opt : BrauerGroup.mk cB = BrauerGroup.mk (CSA.tensorProduct cSome cNone) :=
      BrauerGroup.mk_eq_mk_of_algEquiv (A := cB) (B := CSA.tensorProduct cSome cNone)
        (PiTensorProduct.optionAlgEquiv (R := K) B)
    exact hmk_opt.trans <| by
      rw [BrauerGroup.mk_tensorProduct, ih (fun i ↦ B (some i)), Fintype.prod_option, mul_comm]

/-- **Finite tensor product of central division algebras of pairwise coprime degrees**: for any
finite family `(E i)_{i : ι}` of finite-dimensional central division `K`-algebras whose degrees
`deg K (E i)` are pairwise coprime, every nonzero element of `⨂[K] i, E i` is a unit (so
`⨂[K] i, E i` is a central division `K`-algebra). -/
theorem forall_isUnit_piTensorProduct_of_pairwise_coprime_deg {K : Type u} [Field K]
    {ι : Type*} [Finite ι] (E : ι → Type u)
    [∀ i, DivisionRing (E i)] [∀ i, _root_.Algebra K (E i)]
    [∀ i, _root_.Algebra.IsCentral K (E i)] [∀ i, FiniteDimensional K (E i)]
    (hcop : Pairwise fun i j ↦ Nat.Coprime (deg K (E i)) (deg K (E j))) :
    ∀ z : (⨂[K] i, E i), z ≠ 0 → IsUnit z := by
  classical
  cases nonempty_fintype ι
  let eFin : ι ≃ ULift.{u} (Fin (Fintype.card ι)) :=
    (Fintype.equivFin ι).trans Equiv.ulift.symm
  let E' : ULift.{u} (Fin (Fintype.card ι)) → Type u := fun j ↦ E (eFin.symm j)
  let _ := finiteDimensional_piTensorProduct (K := K) E
  let _ := isCentral_piTensorProduct (K := K) E
  let _ := isSimpleRing_piTensorProduct (K := K) E
  let _ := finiteDimensional_piTensorProduct (K := K) E'
  let _ := isCentral_piTensorProduct (K := K) E'
  let _ := isSimpleRing_piTensorProduct (K := K) E'
  rw [PaperLib.Algebra.forall_isUnit_of_ne_zero_iff_index_eq_deg K (⨂[K] i, E i),
    index_eq_of_algEquiv (PiTensorProduct.reindexAlgEquiv (R := K) E eFin),
    deg_piTensorProduct E]
  change Algebra.index K (CSA.of K (⨂[K] j, E' j)) = ∏ i, deg K (E i)
  rw [← PaperLib.BrauerGroup.index_mk, mk_piTensorProduct (K := K) E']
  let U : Finset (ULift.{u} (Fin (Fintype.card ι))) := Finset.univ
  have hcop_idx : (U : Set (ULift.{u} (Fin (Fintype.card ι)))).Pairwise fun i j ↦
      Nat.Coprime (PaperLib.BrauerGroup.index (BrauerGroup.mk (CSA.of K (E' i))))
        (PaperLib.BrauerGroup.index (BrauerGroup.mk (CSA.of K (E' j)))) := by
    intro i _ j _ hij
    rw [PaperLib.BrauerGroup.index_mk, index_eq_deg_of_divisionRing,
      PaperLib.BrauerGroup.index_mk, index_eq_deg_of_divisionRing]
    exact hcop (eFin.symm.injective.ne hij)
  rw [BrauerGroup.index_finset_prod_of_pairwise_coprime U _ hcop_idx]
  have hprod_eq : (∏ j ∈ U,
      PaperLib.BrauerGroup.index (BrauerGroup.mk (CSA.of K (E' j)))) =
      ∏ j : ULift.{u} (Fin (Fintype.card ι)), deg K (E (eFin.symm j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [PaperLib.BrauerGroup.index_mk, index_eq_deg_of_divisionRing]
  rw [hprod_eq]
  exact Equiv.prod_comp eFin.symm fun i ↦ deg K (E i)

end PiTensorCentralDivision

end TauCeti.Algebra

namespace TauCeti.BrauerGroup

section DivisionFactorization

/-- For a finite-dimensional central division `K`-algebra `D` of degree `d = Algebra.deg K D` and
each prime `p`, there exists a finite-dimensional central division `K`-algebra `D_p` representing
`primaryProj K p hp (mk (CSA.of K D))`, and its degree satisfies
`Algebra.deg K D_p = p ^ d.factorization p`. -/
theorem exists_centralDivisionRing_primaryProj (K D : Type u) [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] {p : ℕ} (hp : p.Prime) :
    ∃ (Dp : Type u) (_ : DivisionRing Dp) (_ : Algebra K Dp) (_ : Algebra.IsCentral K Dp)
      (_ : FiniteDimensional K Dp),
      mk (CSA.of K Dp) = primaryProj K p hp (mk (CSA.of K D)) ∧
        Algebra.deg K Dp = p ^ (Algebra.deg K D).factorization p := by
  obtain ⟨Dp, hdiv, halg, hcent, hfin, hmk⟩ :=
    exists_eq_mk_centralDivisionRing K (primaryProj K p hp (mk (CSA.of K D)))
  let _ := hdiv; let _ := halg; let _ := hcent; let _ := hfin
  refine ⟨Dp, inferInstance, inferInstance, inferInstance, inferInstance, hmk.symm, ?_⟩
  have hdeg : Algebra.deg K Dp =
      PaperLib.BrauerGroup.index (primaryProj K p hp (mk (CSA.of K D))) :=
    (PaperLib.BrauerGroup.index_eq_deg_of_mk_eq_mk_divisionRing hmk).symm
  rw [hdeg, index_primaryProj hp, PaperLib.BrauerGroup.index_mk,
    Algebra.index_eq_deg_of_divisionRing]

/-- Uniqueness up to `K`-algebra isomorphism of the `p`-primary central division `K`-algebra `D_p`
representing `primaryProj K p hp (mk (CSA.of K D))`. -/
theorem nonempty_algEquiv_of_mk_eq_primaryProj {K D D₁ D₂ : Type u} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    [DivisionRing D₁] [Algebra K D₁] [Algebra.IsCentral K D₁] [FiniteDimensional K D₁]
    [DivisionRing D₂] [Algebra K D₂] [Algebra.IsCentral K D₂] [FiniteDimensional K D₂]
    {p : ℕ} (hp : p.Prime) (h₁ : mk (CSA.of K D₁) = primaryProj K p hp (mk (CSA.of K D)))
    (h₂ : mk (CSA.of K D₂) = primaryProj K p hp (mk (CSA.of K D))) :
    Nonempty (D₁ ≃ₐ[K] D₂) :=
  nonempty_algEquiv_of_mk_eq_mk (h₁.trans h₂.symm)

/-- **Primary tensor-product decomposition of central division algebras**: for any
finite-dimensional central division `K`-algebra `D` of degree `d = Algebra.deg K D`, there exists a
family `(Dp p)_{p : d.primeFactors}` of central division `K`-algebras with
`mk (CSA.of K (Dp p)) = primaryProj K p.1 _ (mk (CSA.of K D))` and
`Algebra.deg K (Dp p) = p.1 ^ d.factorization p.1` such that `⨂[K] p : d.primeFactors, Dp p` is a
central simple `K`-algebra in which every nonzero element is a unit and is isomorphic as a
`K`-algebra to `D`. -/
theorem exists_piTensorProduct_primary_centralDivisionRing (K D : Type u) [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D] :
    ∃ (Dp : ∀ _ : (Algebra.deg K D).primeFactors, Type u) (_ : ∀ p, DivisionRing (Dp p))
      (_ : ∀ p, Algebra K (Dp p)) (_ : ∀ p, Algebra.IsCentral K (Dp p))
      (_ : ∀ p, FiniteDimensional K (Dp p)),
      (∀ p : (Algebra.deg K D).primeFactors,
        mk (CSA.of K (Dp p)) =
          primaryProj K p.1 (Nat.prime_of_mem_primeFactors p.2) (mk (CSA.of K D)) ∧
        Algebra.deg K (Dp p) = p.1 ^ (Algebra.deg K D).factorization p.1) ∧
      (∀ z : (⨂[K] p, Dp p), z ≠ 0 → IsUnit z) ∧
      Nonempty (D ≃ₐ[K] ⨂[K] p, Dp p) := by
  classical
  set d := Algebra.deg K D
  choose Dp hdiv halg hcent hfin hspec using fun p : d.primeFactors ↦
    exists_centralDivisionRing_primaryProj K D (Nat.prime_of_mem_primeFactors p.2)
  let _ := hdiv; let _ := halg; let _ := hcent; let _ := hfin
  have hcop : Pairwise fun p q : d.primeFactors ↦
      Nat.Coprime (Algebra.deg K (Dp p)) (Algebra.deg K (Dp q)) := by
    intro p q hpq
    rw [(hspec p).2, (hspec q).2]
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
      (Nat.prime_of_mem_primeFactors q.2)).mpr (Subtype.coe_ne_coe.mpr hpq)).pow _ _
  have hunit : ∀ z : (⨂[K] p, Dp p), z ≠ 0 → IsUnit z :=
    Algebra.forall_isUnit_piTensorProduct_of_pairwise_coprime_deg Dp hcop
  let T := ⨂[K] p, Dp p
  let _ : Algebra.IsCentral K T := Algebra.isCentral_piTensorProduct Dp
  let _ : IsSimpleRing T := Algebra.isSimpleRing_piTensorProduct Dp
  let _ : FiniteDimensional K T := Algebra.finiteDimensional_piTensorProduct Dp
  let _ : DivisionRing T :=
    { (inferInstance : Ring T), (inferInstance : Nontrivial T) with
      inv := fun z ↦ if hz : z = 0 then 0 else ↑(hunit z hz).unit⁻¹
      mul_inv_cancel := fun z hz ↦ by
        simp only [hz, ↓reduceDIte]
        exact (hunit z hz).mul_val_inv
      inv_zero := by simp
      nnqsmul := _, nnqsmul_def := fun _ _ ↦ rfl, qsmul := _, qsmul_def := fun _ _ ↦ rfl }
  have hpf_eq : d.primeFactors = (_root_.orderOf (mk (CSA.of K D))).primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, d]
    refine ⟨fun ⟨hp, hdvd, _⟩ ↦ ⟨hp, ?_, (orderOf_pos _).ne'⟩,
      fun ⟨hp, hdvd, _⟩ ↦ ⟨hp, ?_, (Algebra.deg_pos K D).ne'⟩⟩
    · rw [← prime_dvd_index_iff_dvd_orderOf hp, PaperLib.BrauerGroup.index_mk,
        Algebra.index_eq_deg_of_divisionRing]
      exact hdvd
    · have hdvd' : p ∣ PaperLib.BrauerGroup.index (mk (CSA.of K D)) :=
        (prime_dvd_index_iff_dvd_orderOf hp _).mpr hdvd
      rwa [PaperLib.BrauerGroup.index_mk, Algebra.index_eq_deg_of_divisionRing] at hdvd'
  let eLift : d.primeFactors ≃ ULift.{u} d.primeFactors := Equiv.ulift.symm
  let Dp' : ULift.{u} d.primeFactors → Type u := fun p ↦ Dp (eLift.symm p)
  let _ := Algebra.isCentral_piTensorProduct (K := K) Dp'
  let _ := Algebra.isSimpleRing_piTensorProduct (K := K) Dp'
  let _ := Algebra.finiteDimensional_piTensorProduct (K := K) Dp'
  have hmk_T : mk (CSA.of K T) = mk (CSA.of K D) := by
    have h0 : mk (CSA.of K T) = mk (CSA.of K (⨂[K] p, Dp' p)) :=
      mk_eq_mk_of_algEquiv (PiTensorProduct.reindexAlgEquiv (R := K) Dp eLift)
    rw [h0, Algebra.mk_piTensorProduct (K := K) Dp']
    have h1 : (∏ p : ULift.{u} d.primeFactors, mk (CSA.of K (Dp' p))) =
        ∏ p : d.primeFactors, mk (CSA.of K (Dp p)) :=
      Equiv.prod_comp eLift.symm fun p ↦ mk (CSA.of K (Dp p))
    rw [h1]
    have h2 : (∏ p : d.primeFactors, mk (CSA.of K (Dp p))) =
        ∏ p ∈ d.primeFactors.attach,
          primaryProj K p.1 (Nat.prime_of_mem_primeFactors p.2) (mk (CSA.of K D)) := by
      rw [← Finset.univ_eq_attach]
      exact Finset.prod_congr rfl fun p _ ↦ (hspec p).1
    rw [h2]
    have h3 : (∏ p ∈ d.primeFactors.attach,
        primaryProj K p.1 (Nat.prime_of_mem_primeFactors p.2) (mk (CSA.of K D))) =
        ∏ p ∈ (_root_.orderOf (mk (CSA.of K D))).primeFactors.attach,
          primaryProj K p.1 (Nat.prime_of_mem_primeFactors p.2) (mk (CSA.of K D)) := by
      refine Finset.prod_bij (fun p _ ↦ ⟨p.1, hpf_eq ▸ p.2⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun a _ b _ h ↦ Subtype.ext (congrArg (·.1) h))
        (fun b _ ↦ ⟨⟨b.1, hpf_eq.symm ▸ b.2⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [h3, prod_primaryProj_primeFactors_orderOf]
  obtain ⟨eTD⟩ := nonempty_algEquiv_of_mk_eq_mk hmk_T.symm
  exact ⟨Dp, hdiv, halg, hcent, hfin, hspec, hunit, ⟨eTD⟩⟩

/-- **Factorwise uniqueness of primary division-algebra decompositions**: if
`D ≃ₐ[K] ⨂[K] q : d.primeFactors, E q` for central division `K`-algebras `E q` of `q`-power degree
and `Dp p` represents `primaryProj K p.1 _ (mk (CSA.of K D))`, then `Nonempty (E p ≃ₐ[K] Dp p)` for
every `p : d.primeFactors`. -/
theorem nonempty_algEquiv_of_piTensorProduct_primary_centralDivisionRing
    {K D : Type u} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (E : ∀ _ : (Algebra.deg K D).primeFactors, Type u)
    [∀ q, DivisionRing (E q)] [∀ q, Algebra K (E q)] [∀ q, Algebra.IsCentral K (E q)]
    [∀ q, FiniteDimensional K (E q)]
    (hpow : ∀ q : (Algebra.deg K D).primeFactors, ∃ k : ℕ, Algebra.deg K (E q) = q.1 ^ k)
    (eDE : D ≃ₐ[K] ⨂[K] q, E q) (p : (Algebra.deg K D).primeFactors)
    {Dp : Type u} [DivisionRing Dp] [Algebra K Dp] [Algebra.IsCentral K Dp]
    [FiniteDimensional K Dp]
    (hDp : mk (CSA.of K Dp) =
      primaryProj K p.1 (Nat.prime_of_mem_primeFactors p.2) (mk (CSA.of K D))) :
    Nonempty (E p ≃ₐ[K] Dp) := by
  let eLift : (Algebra.deg K D).primeFactors ≃ ULift.{u} (Algebra.deg K D).primeFactors :=
    Equiv.ulift.symm
  let E' : ULift.{u} (Algebra.deg K D).primeFactors → Type u := fun q ↦ E (eLift.symm q)
  let _ := Algebra.isCentral_piTensorProduct (K := K) E
  let _ := Algebra.isSimpleRing_piTensorProduct (K := K) E
  let _ := Algebra.finiteDimensional_piTensorProduct (K := K) E
  let _ := Algebra.isCentral_piTensorProduct (K := K) E'
  let _ := Algebra.isSimpleRing_piTensorProduct (K := K) E'
  let _ := Algebra.finiteDimensional_piTensorProduct (K := K) E'
  have hmk_D : mk (CSA.of K D) =
      ∏ q : (Algebra.deg K D).primeFactors, mk (CSA.of K (E q)) := by
    have h0 : mk (CSA.of K D) = mk (CSA.of K (⨂[K] q, E' q)) :=
      mk_eq_mk_of_algEquiv (eDE.trans (PiTensorProduct.reindexAlgEquiv (R := K) E eLift))
    rw [h0, Algebra.mk_piTensorProduct (K := K) E']
    exact Equiv.prod_comp eLift.symm fun q ↦ mk (CSA.of K (E q))
  have hp_prime : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
  have hproj_D : primaryProj K p.1 hp_prime (mk (CSA.of K D)) = mk (CSA.of K (E p)) := by
    rw [hmk_D, map_prod, Finset.prod_eq_single p]
    · have hmem : mk (CSA.of K (E p)) ∈ primaryComponent K p.1 := by
        rw [mem_primaryComponent_iff_exists_index_eq_pow hp_prime, PaperLib.BrauerGroup.index_mk,
          Algebra.index_eq_deg_of_divisionRing]
        exact hpow p
      exact primaryProj_eq_self_of_mem hp_prime hmem
    · intro q _ hqp
      have hq_prime : q.1.Prime := Nat.prime_of_mem_primeFactors q.2
      have hmem : mk (CSA.of K (E q)) ∈ primaryComponent K q.1 := by
        rw [mem_primaryComponent_iff_exists_index_eq_pow hq_prime, PaperLib.BrauerGroup.index_mk,
          Algebra.index_eq_deg_of_divisionRing]
        exact hpow q
      exact primaryProj_eq_one_of_mem_ne hp_prime hq_prime (Subtype.coe_ne_coe.mpr hqp.symm) hmem
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ p))
  exact nonempty_algEquiv_of_mk_eq_mk (hproj_D.symm.trans hDp.symm)

end DivisionFactorization

/-! ### 3. Active nontrivial witnesses on Hamilton's real quaternions `ℍ[ℝ]` -/

section RealQuaternionWitnesses

/-- On Hamilton's real quaternion algebra `ℍ[ℝ]`, the `2`-primary projection fixes the nontrivial
class `mk (CSA.of ℝ ℍ[ℝ])`. -/
@[grind =]
theorem primaryProj_two_mk_real_quaternion :
    primaryProj ℝ 2 Nat.prime_two (mk (CSA.of ℝ ℍ[ℝ])) = mk (CSA.of ℝ ℍ[ℝ]) := by
  refine primaryProj_eq_self_of_mem Nat.prime_two ?_
  rw [mem_primaryComponent_iff_exists_orderOf_eq_pow Nat.prime_two, orderOf_mk_real_quaternion]
  exact ⟨1, rfl⟩

/-- Active positive witness: `primaryProj ℝ 2 Nat.prime_two (mk (CSA.of ℝ ℍ[ℝ])) ≠ 1`. -/
theorem primaryProj_two_mk_real_quaternion_ne_one :
    primaryProj ℝ 2 Nat.prime_two (mk (CSA.of ℝ ℍ[ℝ])) ≠ 1 :=
  primaryProj_two_mk_real_quaternion.symm ▸ TauCeti.Quaternion.mk_ne_one

/-- Active negative witness: the `3`-primary projection annihilates `mk (CSA.of ℝ ℍ[ℝ])`. -/
@[grind =]
theorem primaryProj_three_mk_real_quaternion :
    primaryProj ℝ 3 Nat.prime_three (mk (CSA.of ℝ ℍ[ℝ])) = 1 := by
  refine primaryProj_eq_one_of_mem_ne Nat.prime_three Nat.prime_two (by decide) ?_
  rw [mem_primaryComponent_iff_exists_orderOf_eq_pow Nat.prime_two, orderOf_mk_real_quaternion]
  exact ⟨1, rfl⟩

end RealQuaternionWitnesses

end TauCeti.BrauerGroup
