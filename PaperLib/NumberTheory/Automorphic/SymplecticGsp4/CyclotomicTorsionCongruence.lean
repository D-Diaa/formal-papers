/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Root-of-Unity Residue Surjectivity and Unramified Spinor Torsion Congruences

Establishes the arithmetic of the $(\ell - 1)$-th cyclotomic field $\mathbb{Q}(\zeta_{\ell - 1})$
and universal unramified reducible spinor congruences modulo primes above $\ell$ under standard
Lean axioms.

## Main definitions

* `spinorCongruenceElt`: unramified reducible spinor congruence difference
  $A(q) - (q^{2 m + 2} \zeta_1 \zeta_2 + q^{2 m + 1} \zeta_2 + q \zeta_1 + 1) \in \mathcal{O}_K$.

## Main results

* `finrank_and_primeAbove`: proves
  $\mathrm{finrank}_{\mathbb{Q}}(\mathbb{Q}(\zeta_{\ell - 1})) = \varphi(\ell - 1) \le \ell - 1$
  and constructs a height-one prime ideal $\mathfrak{p}$ of
  $\mathcal{O}_{\mathbb{Q}(\zeta_{\ell - 1})}$ containing $\ell$.
* `exists_torsion_unit_mod`: proves that every integer $c$ not divisible by $\ell$ is congruent
  modulo $\mathfrak{p}$ to a finite-order unit
  $\zeta \in (\mathcal{O}_{\mathbb{Q}(\zeta_{\ell - 1})})^\times$.
* `exists_int_spinor_factors` and `exists_spinor_torsion_units`: factor
  $(q c_1 + 1)(q^{2 m + 1} c_2 + 1) \equiv t \pmod{\ell}$ for $\ell \ge 5$ and $\gcd(q, \ell) = 1$
  with $\ell \nmid c_1, c_2$.
* `cyclotomic_torsion_root_and_spinorCongruence`: combined cyclotomic degree bound and root-of-unity
  spinor congruence factorization for primes $\ell \ge 5$.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Springer, 1997, Chapter 2.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter I (§10).
-/

public section

noncomputable section

open IsDedekindDomain NumberField Polynomial
open scoped BigOperators NumberField

namespace PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CyclotomicTorsionCongruence

/-- Unramified reducible spinor congruence difference
`A q - (q ^ (2 * m + 2) * ζ₁ * ζ₂ + q ^ (2 * m + 1) * ζ₂ + q * ζ₁ + 1) ∈ 𝓞 K`. -/
@[expose]
def spinorCongruenceElt {K : Type*} [Field K] (m : ℕ) (A : ℕ → 𝓞 K) (ζ₁ ζ₂ : (𝓞 K)ˣ)
    (q : ℕ) : 𝓞 K :=
  A q - ((q : 𝓞 K) ^ (2 * m + 2) * (ζ₁ : 𝓞 K) * (ζ₂ : 𝓞 K) +
    (q : 𝓞 K) ^ (2 * m + 1) * (ζ₂ : 𝓞 K) + (q : 𝓞 K) * (ζ₁ : 𝓞 K) + 1)

/-- For any prime $\ell$ with $\ell - 1 \ne 0$, the cyclotomic field
$\mathbb{Q}(\zeta_{\ell - 1})$ has $\mathbb{Q}$-dimension $\varphi(\ell - 1) \le \ell - 1$ and its
ring of integers possesses a height-one prime ideal $\mathfrak{p}$ containing $\ell$. -/
theorem finrank_and_primeAbove (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [NeZero (ℓ - 1)] :
    Module.finrank ℚ (CyclotomicField (ℓ - 1) ℚ) = (ℓ - 1).totient ∧
      (ℓ - 1).totient ≤ ℓ - 1 ∧
      ∃ 𝔭 : HeightOneSpectrum (𝓞 (CyclotomicField (ℓ - 1) ℚ)),
        (ℓ : 𝓞 (CyclotomicField (ℓ - 1) ℚ)) ∈ 𝔭.asIdeal := by
  let K := CyclotomicField (ℓ - 1) ℚ
  let _ : IsCyclotomicExtension {ℓ - 1} ℚ K :=
    CyclotomicField.isCyclotomicExtension (ℓ - 1) ℚ
  let _ : NumberField K := IsCyclotomicExtension.numberField {ℓ - 1} ℚ K
  have hpos : 0 < ℓ - 1 := Nat.pos_of_ne_zero (NeZero.ne (ℓ - 1))
  have hirr : Irreducible (Polynomial.cyclotomic (ℓ - 1) ℚ) :=
    Polynomial.cyclotomic.irreducible_rat hpos
  have hdeg : Module.finrank ℚ K = (ℓ - 1).totient :=
    IsCyclotomicExtension.finrank K hirr
  have htot_le : (ℓ - 1).totient ≤ ℓ - 1 := Nat.totient_le (ℓ - 1)
  have hne0 : (ℓ : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  have hnu : ¬ IsUnit (ℓ : 𝓞 K) := by
    intro hu
    have hnorm : IsUnit (Algebra.norm ℤ (ℓ : 𝓞 K)) := hu.map (Algebra.norm ℤ)
    have hcast : (ℓ : 𝓞 K) = algebraMap ℤ (𝓞 K) (ℓ : ℤ) := (map_natCast _ ℓ).symm
    rw [hcast, Algebra.norm_algebraMap] at hnorm
    have habs : ((ℓ : ℤ) ^ Module.finrank ℤ (𝓞 K)).natAbs = 1 :=
      Int.isUnit_iff_natAbs_eq.mp hnorm
    rw [Int.natAbs_pow, Int.natAbs_natCast] at habs
    have hrk : 1 ≤ Module.finrank ℤ (𝓞 K) := by
      rw [RingOfIntegers.rank]
      exact Module.finrank_pos
    have hpow : ℓ ≤ ℓ ^ Module.finrank ℤ (𝓞 K) := Nat.le_self_pow (by omega) ℓ
    have h2 : 2 ≤ ℓ := hℓ.out.two_le
    omega
  obtain ⟨𝔪, h𝔪_max, hle⟩ :=
    Ideal.exists_le_maximal (Ideal.span {(ℓ : 𝓞 K)}) (Ideal.span_singleton_ne_top hnu)
  have hℓ_mem : (ℓ : 𝓞 K) ∈ 𝔪 := hle (Ideal.mem_span_singleton_self _)
  have h𝔪_ne_bot : 𝔪 ≠ ⊥ := fun hb ↦ hne0 ((Submodule.mem_bot (R := 𝓞 K)).mp (hb ▸ hℓ_mem))
  exact ⟨hdeg, htot_le, ⟨⟨𝔪, h𝔪_max.isPrime, h𝔪_ne_bot⟩, hℓ_mem⟩⟩

/-- At any height-one prime ideal $\mathfrak{p}$ of $\mathcal{O}_{\mathbb{Q}(\zeta_{\ell - 1})}$
above a prime $\ell$ ($\ell - 1 \ne 0$), every integer $c \in \mathbb{Z}$ not divisible by $\ell$
is congruent modulo $\mathfrak{p}$ to a finite-order unit
$\zeta \in (\mathcal{O}_{\mathbb{Q}(\zeta_{\ell - 1})})^\times$. -/
theorem exists_torsion_unit_mod {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [NeZero (ℓ - 1)]
    (𝔭 : HeightOneSpectrum (𝓞 (CyclotomicField (ℓ - 1) ℚ)))
    (hℓ𝔭 : (ℓ : 𝓞 (CyclotomicField (ℓ - 1) ℚ)) ∈ 𝔭.asIdeal)
    {c : ℤ} (hc : ¬ ((ℓ : ℤ) ∣ c)) :
    ∃ ζ : (𝓞 (CyclotomicField (ℓ - 1) ℚ))ˣ,
      IsOfFinOrder ζ ∧
        (ζ : 𝓞 (CyclotomicField (ℓ - 1) ℚ)) - (c : 𝓞 (CyclotomicField (ℓ - 1) ℚ)) ∈
          𝔭.asIdeal := by
  let K := CyclotomicField (ℓ - 1) ℚ
  let _ : IsCyclotomicExtension {ℓ - 1} ℚ K :=
    CyclotomicField.isCyclotomicExtension (ℓ - 1) ℚ
  let _ : NumberField K := IsCyclotomicExtension.numberField {ℓ - 1} ℚ K
  have hpos : 0 < ℓ - 1 := Nat.pos_of_ne_zero (NeZero.ne (ℓ - 1))
  let ζ₀ : K := IsCyclotomicExtension.zeta (ℓ - 1) ℚ K
  have hζ₀ : IsPrimitiveRoot ζ₀ (ℓ - 1) := IsCyclotomicExtension.zeta_spec (ℓ - 1) ℚ K
  have hζ₀_ne : ζ₀ ≠ 0 := hζ₀.ne_zero hpos.ne'
  let u₀ : (𝓞 K)ˣ :=
    { val := ⟨ζ₀, hζ₀.isIntegral hpos⟩
      inv := ⟨ζ₀⁻¹, hζ₀.inv.isIntegral hpos⟩
      val_inv := Subtype.ext (mul_inv_cancel₀ hζ₀_ne)
      inv_val := Subtype.ext (inv_mul_cancel₀ hζ₀_ne) }
  have hu₀_pow : u₀ ^ (ℓ - 1) = 1 := Units.ext (Subtype.ext hζ₀.pow_eq_one)
  have hu₀_fin : ∀ k : ℕ, IsOfFinOrder (u₀ ^ k) := fun k ↦
    isOfFinOrder_iff_pow_eq_one.mpr ⟨ℓ - 1, hpos, by
      rw [← pow_mul, mul_comm, pow_mul, hu₀_pow, one_pow]⟩
  have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  let 𝔽 := 𝓞 K ⧸ 𝔭.asIdeal
  let _ : Field 𝔽 := Ideal.Quotient.field 𝔭.asIdeal
  let _ : DecidableEq 𝔽 := Classical.decEq 𝔽
  let π : 𝓞 K →+* 𝔽 := Ideal.Quotient.mk 𝔭.asIdeal
  have hπ_ℓ : ((ℓ : ℕ) : 𝔽) = 0 := by
    rw [← map_natCast π]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hℓ𝔭
  have _ : CharP 𝔽 ℓ := ⟨fun x ↦ ⟨fun hx ↦ by
    by_contra hnd
    have hcop : Nat.Coprime ℓ x := hℓ.out.coprime_iff_not_dvd.mpr hnd
    have hbez := Nat.gcd_eq_gcd_ab ℓ x
    rw [hcop.gcd_eq_one, Int.natCast_one] at hbez
    have h1 : (1 : 𝔽) = (ℓ : 𝔽) * (Nat.gcdA ℓ x : 𝔽) + (x : 𝔽) * (Nat.gcdB ℓ x : 𝔽) := by
      have hcast := congrArg (Int.cast : ℤ → 𝔽) hbez
      simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hcast
    rw [hπ_ℓ, hx, zero_mul, zero_mul, add_zero] at h1
    exact one_ne_zero h1,
    fun ⟨d, hd⟩ ↦ by
      rw [hd, Nat.cast_mul, hπ_ℓ, zero_mul]⟩⟩
  let ι𝔽 : ZMod ℓ →+* 𝔽 := ZMod.castHom (dvd_refl ℓ) 𝔽
  let g : Fin (ℓ - 1) → 𝔽 := fun k ↦ π ((u₀ ^ k.1 : (𝓞 K)ˣ) : 𝓞 K)
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    have hkill : ∀ {i j : ℕ}, i < j → j < ℓ - 1 →
        π ((u₀ ^ i : (𝓞 K)ˣ) : 𝓞 K) = π ((u₀ ^ j : (𝓞 K)ˣ) : 𝓞 K) → False := by
      intro i j hij hjlt heq_ij
      let d : ℕ := j - i
      let ζ' : 𝓞 K := ((u₀ ^ d : (𝓞 K)ˣ) : 𝓞 K)
      have hmul_pow : u₀ ^ i * u₀ ^ d = u₀ ^ j := by
        rw [← pow_add, Nat.add_sub_of_le hij.le]
      have hπ_unit : π ((u₀ ^ i : (𝓞 K)ˣ) : 𝓞 K) ≠ 0 := by
        intro h0
        have h1 : π (((u₀ ^ i)⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * π ((u₀ ^ i : (𝓞 K)ˣ) : 𝓞 K) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        rw [h0, mul_zero] at h1
        exact zero_ne_one h1
      have hπ_ζ' : π ζ' = 1 := by
        apply mul_left_cancel₀ hπ_unit
        rw [mul_one, ← map_mul, show ((u₀ ^ i : (𝓞 K)ˣ) : 𝓞 K) * ζ' =
          ((u₀ ^ i * u₀ ^ d : (𝓞 K)ˣ) : 𝓞 K) from rfl, hmul_pow, heq_ij]
      have hζ'_pow : ζ' ^ (ℓ - 1) = 1 := by
        change (((u₀ ^ d) ^ (ℓ - 1) : (𝓞 K)ˣ) : 𝓞 K) = 1
        rw [← pow_mul, mul_comm, pow_mul, hu₀_pow, one_pow, Units.val_one]
      have hζ'_ne1 : ζ' - 1 ≠ 0 := fun hsub ↦ by
        have hval1 : (ζ' : K) = 1 := congrArg Subtype.val (sub_eq_zero.mp hsub)
        have hpow_d : ζ₀ ^ d = 1 := hval1
        exact hζ₀.pow_ne_one_of_pos_of_lt (by omega) (by omega) hpow_d
      have hgeom : (∑ t ∈ Finset.range (ℓ - 1), ζ' ^ t) * (ζ' - 1) = 0 := by
        rw [geom_sum_mul, hζ'_pow, sub_self]
      have hsum0 : ∑ t ∈ Finset.range (ℓ - 1), ζ' ^ t = 0 :=
        (mul_eq_zero.mp hgeom).resolve_right hζ'_ne1
      have hπ_sum : π (∑ t ∈ Finset.range (ℓ - 1), ζ' ^ t) = ((ℓ - 1 : ℕ) : 𝔽) := by
        rw [map_sum]
        have hones : ∀ t ∈ Finset.range (ℓ - 1), π (ζ' ^ t) = (1 : 𝔽) := fun t _ ↦ by
          rw [map_pow, hπ_ζ', one_pow]
        rw [Finset.sum_congr rfl hones, Finset.sum_const, Finset.card_range, nsmul_one]
      rw [hsum0, map_zero] at hπ_sum
      have h10 : (1 : 𝔽) = 0 := by
        have hℓ_eq : ℓ = (ℓ - 1) + 1 := (Nat.sub_add_cancel hℓ.out.one_le).symm
        have hsplit : ((ℓ : ℕ) : 𝔽) = ((ℓ - 1 : ℕ) : 𝔽) + 1 :=
          (congrArg Nat.cast hℓ_eq).trans (by rw [Nat.cast_add, Nat.cast_one])
        rw [hπ_ℓ, ← hπ_sum, zero_add] at hsplit
        exact hsplit.symm
      exact one_ne_zero h10
    rcases hlt_or with hab_lt | hba_lt
    · exact hkill hab_lt b.2 hab
    · exact hkill hba_lt a.2 hab.symm
  let P : 𝔽[X] := X ^ (ℓ - 1) - 1
  have hP_ne : P ≠ 0 := X_pow_sub_C_ne_zero hpos (1 : 𝔽)
  have hsub_roots : Finset.univ.image g ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    dsimp only [P, g]
    rw [eval_sub, eval_pow, eval_X, eval_one, ← map_pow]
    have hpow1 : (((u₀ ^ k.1 : (𝓞 K)ˣ) : 𝓞 K)) ^ (ℓ - 1) = 1 := by
      change (((u₀ ^ k.1) ^ (ℓ - 1) : (𝓞 K)ˣ) : 𝓞 K) = 1
      rw [← pow_mul, mul_comm, pow_mul, hu₀_pow, one_pow, Units.val_one]
    rw [hpow1, map_one, sub_self]
  have hcard_img : (Finset.univ.image g).card = ℓ - 1 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
  have hcard_roots : P.roots.toFinset.card ≤ ℓ - 1 := by
    calc P.roots.toFinset.card
        ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := card_roots' P
      _ = ℓ - 1 := by
          change (X ^ (ℓ - 1) - C (1 : 𝔽)).natDegree = ℓ - 1
          exact natDegree_X_pow_sub_C (n := ℓ - 1) (1 : 𝔽)
  have himg_eq : Finset.univ.image g = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub_roots (hcard_roots.trans hcard_img.symm.le)
  let z : ZMod ℓ := (c : ZMod ℓ)
  have hz_ne0 : z ≠ 0 := fun hz0 ↦ hc (ZMod.intCast_zmod_eq_zero_iff_dvd c ℓ |>.mp hz0)
  have hz_pow : z ^ (ℓ - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz_ne0
  have hmem_P : ι𝔽 z ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
    dsimp only [P]
    rw [eval_sub, eval_pow, eval_X, eval_one, ← map_pow, hz_pow, map_one, sub_self]
  rw [← himg_eq] at hmem_P
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem_P
  refine ⟨u₀ ^ k.1, hu₀_fin k.1, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
  change g k - π (c : 𝓞 K) = 0
  have hπc : π (c : 𝓞 K) = ι𝔽 z := by
    rw [map_intCast, map_intCast]
  rw [hk, hπc, sub_self]

/-- Over any prime $\ell \ge 5$, given a weight parameter $m \in \mathbb{N}$, target integer
$t \in \mathbb{Z}$, and natural number $q$ coprime to $\ell$, there exist integers
$c_1, c_2 \in \mathbb{Z}$ prime to $\ell$ factoring the reducible spinor polynomial
$q^{2 m + 2} c_1 c_2 + q^{2 m + 1} c_2 + q c_1 + 1 \equiv t \pmod{\ell}$. -/
theorem exists_int_spinor_factors {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ ℓ) (m : ℕ)
    (t : ℤ) {q : ℕ} (hq : Nat.Coprime q ℓ) :
    ∃ c₁ c₂ : ℤ, ¬ ((ℓ : ℤ) ∣ c₁) ∧ ¬ ((ℓ : ℤ) ∣ c₂) ∧
      (ℓ : ℤ) ∣
        (t - ((q : ℤ) ^ (2 * m + 2) * c₁ * c₂ +
          (q : ℤ) ^ (2 * m + 1) * c₂ + (q : ℤ) * c₁ + 1)) := by
  have hnot_dvd_q : ¬ (ℓ ∣ q) := fun hd ↦
    hℓ.out.not_dvd_one (hq.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl ℓ))
  have hqZ : (q : ZMod ℓ) ≠ 0 := (ZMod.natCast_eq_zero_iff q ℓ).not.mpr hnot_dvd_q
  have h1Z_ne0 : (1 : ZMod ℓ) ≠ 0 := one_ne_zero
  have h2Z_ne0 : (2 : ZMod ℓ) ≠ 0 := by
    change ((2 : ℕ) : ZMod ℓ) ≠ 0
    refine (ZMod.natCast_eq_zero_iff 2 ℓ).not.mpr fun hd ↦ ?_
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by omega) hd
    omega
  have h3Z_ne0 : (3 : ZMod ℓ) ≠ 0 := by
    change ((3 : ℕ) : ZMod ℓ) ≠ 0
    refine (ZMod.natCast_eq_zero_iff 3 ℓ).not.mpr fun hd ↦ ?_
    have hle : ℓ ≤ 3 := Nat.le_of_dvd (by omega) hd
    omega
  have h2Z_ne1 : (2 : ZMod ℓ) ≠ 1 := fun h21 ↦ h1Z_ne0 <| by
    have hsub : (2 : ZMod ℓ) - 1 = 0 := sub_eq_zero.mpr h21
    norm_num at hsub
  have h3Z_ne1 : (3 : ZMod ℓ) ≠ 1 := fun h31 ↦ h2Z_ne0 <| by
    have hsub : (3 : ZMod ℓ) - 1 = 0 := sub_eq_zero.mpr h31
    norm_num at hsub
    exact hsub
  have h3Z_ne2 : (3 : ZMod ℓ) ≠ 2 := fun h32 ↦ h1Z_ne0 <| by
    have hsub : (3 : ZMod ℓ) - 2 = 0 := sub_eq_zero.mpr h32
    norm_num at hsub
  let tZ : ZMod ℓ := (t : ZMod ℓ)
  let x₁ : ZMod ℓ := if (2 : ZMod ℓ) = tZ then 3 else 2
  have hx₁_ne0 : x₁ ≠ 0 := by
    dsimp only [x₁]
    split_ifs
    · exact h3Z_ne0
    · exact h2Z_ne0
  have hx₁_ne1 : x₁ ≠ 1 := by
    dsimp only [x₁]
    split_ifs
    · exact h3Z_ne1
    · exact h2Z_ne1
  have hx₁_net : x₁ ≠ tZ := by
    dsimp only [x₁]
    split_ifs with h2t
    · rw [← h2t]
      exact h3Z_ne2
    · exact h2t
  let x₂ : ZMod ℓ := tZ * x₁⁻¹
  have hx12 : x₁ * x₂ = tZ := by
    dsimp only [x₂]
    rw [mul_comm x₁, inv_mul_cancel_right₀ hx₁_ne0]
  have hx₂_ne1 : x₂ ≠ 1 := fun h1 ↦ hx₁_net <| by
    have hmul : x₁ * x₂ = tZ := hx12
    rw [h1, mul_one] at hmul
    exact hmul
  let z₁ : ZMod ℓ := (x₁ - 1) * (q : ZMod ℓ)⁻¹
  let z₂ : ZMod ℓ := (x₂ - 1) * ((q : ZMod ℓ) ^ (2 * m + 1))⁻¹
  have hz₁_ne0 : z₁ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hx₁_ne1) (inv_ne_zero hqZ)
  have hz₂_ne0 : z₂ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hx₂_ne1) (inv_ne_zero (pow_ne_zero (2 * m + 1) hqZ))
  let c₁ : ℤ := (z₁.val : ℤ)
  let c₂ : ℤ := (z₂.val : ℤ)
  have hc₁_cast : (c₁ : ZMod ℓ) = z₁ := by
    dsimp only [c₁]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hc₂_cast : (c₂ : ZMod ℓ) = z₂ := by
    dsimp only [c₂]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hc₁_ndvd : ¬ ((ℓ : ℤ) ∣ c₁) := fun hd ↦
    hz₁_ne0 (hc₁_cast ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd c₁ ℓ).mpr hd)
  have hc₂_ndvd : ¬ ((ℓ : ℤ) ∣ c₂) := fun hd ↦
    hz₂_ne0 (hc₂_cast ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd c₂ ℓ).mpr hd)
  refine ⟨c₁, c₂, hc₁_ndvd, hc₂_ndvd, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [hc₁_cast, hc₂_cast]
  have hqz₁ : (q : ZMod ℓ) * z₁ + 1 = x₁ := by
    dsimp only [z₁]
    rw [mul_comm (q : ZMod ℓ), inv_mul_cancel_right₀ hqZ, sub_add_cancel]
  have hqz₂ : (q : ZMod ℓ) ^ (2 * m + 1) * z₂ + 1 = x₂ := by
    dsimp only [z₂]
    rw [mul_comm ((q : ZMod ℓ) ^ (2 * m + 1)),
      inv_mul_cancel_right₀ (pow_ne_zero (2 * m + 1) hqZ), sub_add_cancel]
  have hfac :
      (q : ZMod ℓ) ^ (2 * m + 2) * z₁ * z₂ +
        (q : ZMod ℓ) ^ (2 * m + 1) * z₂ + (q : ZMod ℓ) * z₁ + 1 =
      ((q : ZMod ℓ) * z₁ + 1) * ((q : ZMod ℓ) ^ (2 * m + 1) * z₂ + 1) := by
    have hpow_split : (q : ZMod ℓ) ^ (2 * m + 2) = (q : ZMod ℓ) * (q : ZMod ℓ) ^ (2 * m + 1) :=
      pow_succ' (q : ZMod ℓ) (2 * m + 1)
    rw [hpow_split]
    ring
  rw [hfac, hqz₁, hqz₂, hx12, sub_self]

/-- At any prime $\ell \ge 5$ and height-one prime ideal $\mathfrak{p}$ of
$\mathcal{O}_{\mathbb{Q}(\zeta_{\ell - 1})}$ above $\ell$, every integer sequence
$A : \mathbb{N} \to \mathbb{Z}$ and every natural number $q$ coprime to $\ell$ possess finite-order
units $\zeta_1, \zeta_2 \in (\mathcal{O}_{\mathbb{Q}(\zeta_{\ell - 1})})^\times$ whose reducible
spinor congruence element lies in $\mathfrak{p}$. -/
theorem exists_spinor_torsion_units {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ - 1)]
    (h5 : 5 ≤ ℓ) (m : ℕ)
    (𝔭 : HeightOneSpectrum (𝓞 (CyclotomicField (ℓ - 1) ℚ)))
    (hℓ𝔭 : (ℓ : 𝓞 (CyclotomicField (ℓ - 1) ℚ)) ∈ 𝔭.asIdeal)
    (A : ℕ → ℤ) {q : ℕ} (hq : Nat.Coprime q ℓ) :
    ∃ ζ₁ ζ₂ : (𝓞 (CyclotomicField (ℓ - 1) ℚ))ˣ,
      IsOfFinOrder ζ₁ ∧ IsOfFinOrder ζ₂ ∧
        spinorCongruenceElt m
          (fun n ↦ (A n : 𝓞 (CyclotomicField (ℓ - 1) ℚ))) ζ₁ ζ₂ q ∈ 𝔭.asIdeal := by
  let K := CyclotomicField (ℓ - 1) ℚ
  obtain ⟨c₁, c₂, hc₁, hc₂, hdvd⟩ := exists_int_spinor_factors h5 m (A q) hq
  obtain ⟨ζ₁, hζ₁_fin, hζ₁_mem⟩ := exists_torsion_unit_mod 𝔭 hℓ𝔭 hc₁
  obtain ⟨ζ₂, hζ₂_fin, hζ₂_mem⟩ := exists_torsion_unit_mod 𝔭 hℓ𝔭 hc₂
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨ζ₁, ζ₂, hζ₁_fin, hζ₂_fin, ?_⟩
  let π : 𝓞 K →+* 𝓞 K ⧸ 𝔭.asIdeal := Ideal.Quotient.mk 𝔭.asIdeal
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hπ₁ : π (ζ₁ : 𝓞 K) = π (c₁ : 𝓞 K) :=
    sub_eq_zero.mp (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hζ₁_mem])
  have hπ₂ : π (ζ₂ : 𝓞 K) = π (c₂ : 𝓞 K) :=
    sub_eq_zero.mp (by rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hζ₂_mem])
  have hπℓ : π (ℓ : 𝓞 K) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hℓ𝔭
  have hcast_eq :
      (A q : 𝓞 K) - ((q : 𝓞 K) ^ (2 * m + 2) * (c₁ : 𝓞 K) * (c₂ : 𝓞 K) +
        (q : 𝓞 K) ^ (2 * m + 1) * (c₂ : 𝓞 K) + (q : 𝓞 K) * (c₁ : 𝓞 K) + 1) =
      (ℓ : 𝓞 K) * (k : 𝓞 K) := by
    have hmap := congrArg (Int.castRingHom (𝓞 K)) hk
    simpa only [map_sub, map_add, map_mul, map_pow, map_natCast, map_one,
      Int.coe_castRingHom] using hmap
  have h0_c :
      π ((A q : 𝓞 K) - ((q : 𝓞 K) ^ (2 * m + 2) * (c₁ : 𝓞 K) * (c₂ : 𝓞 K) +
        (q : 𝓞 K) ^ (2 * m + 1) * (c₂ : 𝓞 K) + (q : 𝓞 K) * (c₁ : 𝓞 K) + 1)) = 0 := by
    rw [hcast_eq, map_mul, hπℓ, zero_mul]
  have heq_π :
      π ((A q : 𝓞 K) - ((q : 𝓞 K) ^ (2 * m + 2) * (ζ₁ : 𝓞 K) * (ζ₂ : 𝓞 K) +
        (q : 𝓞 K) ^ (2 * m + 1) * (ζ₂ : 𝓞 K) + (q : 𝓞 K) * (ζ₁ : 𝓞 K) + 1)) =
      π ((A q : 𝓞 K) - ((q : 𝓞 K) ^ (2 * m + 2) * (c₁ : 𝓞 K) * (c₂ : 𝓞 K) +
        (q : 𝓞 K) ^ (2 * m + 1) * (c₂ : 𝓞 K) + (q : 𝓞 K) * (c₁ : 𝓞 K) + 1)) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_one, hπ₁, hπ₂]
  change π ((A q : 𝓞 K) -
      ((q : 𝓞 K) ^ (2 * m + 2) * (ζ₁ : 𝓞 K) * (ζ₂ : 𝓞 K) +
        (q : 𝓞 K) ^ (2 * m + 1) * (ζ₂ : 𝓞 K) + (q : 𝓞 K) * (ζ₁ : 𝓞 K) + 1)) = 0
  rw [heq_π, h0_c]

/-- Cyclotomic degree bound $\mathrm{finrank}_{\mathbb{Q}}(\mathbb{Q}(\zeta_{\ell - 1})) =
\varphi(\ell - 1) \le \ell - 1$ and $(\ell - 1)$-th root-of-unity residue surjectivity in
$\mathbb{Q}(\zeta_{\ell - 1})$ ($\ell \ge 5$) yielding torsion units factoring any integer spinor
trace modulo $\mathfrak{p} \mid \ell$. -/
theorem cyclotomic_torsion_root_and_spinorCongruence (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ - 1)]
    (m : ℕ) :
    5 ≤ ℓ →
      Module.finrank ℚ (CyclotomicField (ℓ - 1) ℚ) = (ℓ - 1).totient ∧
      (ℓ - 1).totient ≤ ℓ - 1 ∧
      ∃ 𝔭 : HeightOneSpectrum (𝓞 (CyclotomicField (ℓ - 1) ℚ)),
        (ℓ : 𝓞 (CyclotomicField (ℓ - 1) ℚ)) ∈ 𝔭.asIdeal ∧
        ∀ (A : ℕ → ℤ) {q : ℕ}, Nat.Coprime q ℓ →
          ∃ ζ₁ ζ₂ : (𝓞 (CyclotomicField (ℓ - 1) ℚ))ˣ,
            IsOfFinOrder ζ₁ ∧ IsOfFinOrder ζ₂ ∧
              spinorCongruenceElt m
                (fun n ↦ (A n : 𝓞 (CyclotomicField (ℓ - 1) ℚ))) ζ₁ ζ₂ q ∈ 𝔭.asIdeal := by
  intro h5
  obtain ⟨hdeg, htot_le, 𝔭, hℓ𝔭⟩ := finrank_and_primeAbove ℓ
  exact ⟨hdeg, htot_le, 𝔭, hℓ𝔭, fun A {q} hq ↦
    exists_spinor_torsion_units h5 m 𝔭 hℓ𝔭 A hq⟩

end PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CyclotomicTorsionCongruence

end
