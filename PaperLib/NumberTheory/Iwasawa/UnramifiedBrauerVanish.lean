module

public import PaperLib.NumberTheory.GaloisCohomology.BrauerTorsionSequence
public import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.NatCastValuation
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Basic
import TauCeti.RingTheory.RootsOfUnity.Adjoin
import TauCeti.RingTheory.RootsOfUnity.LocalRing

/-!
# Cyclotomic Splitting and Vanishing of $S$-Supported Brauer Groups

For an algebraic number field $F$, an odd prime $\ell$, and a finite set $S$ of height-one prime
ideals of $\mathcal{O}_F$ containing all primes dividing $\ell$, this module proves unconditionally
from standard Lean axioms that the $\ell$-primary $S$-supported global Brauer group vanishes in the
directed colimit over the family `unramifiedSepSet F S` of finite Galois extensions unramified
outside $S$ (and hence upon base change to `maximalUnramifiedSep F S`).

## Main definitions

* `UnramifiedBrauerVanish.localCyclotomicThreshold`: explicit level threshold $N_0(K, \ell, m)$
  ensuring $\ell^m \mid [L : K]$ once $L$ contains a primitive $\ell^N$-th root of unity.
* `UnramifiedBrauerVanish.finsetCyclotomicThreshold`: maximum of the local cyclotomic thresholds
  over a finite set $S$ of finite places of $F$.
* `UnramifiedBrauerVanish.primesAboveFinset`: finite set $S_L$ of height-one primes of
  $\mathcal{O}_L$ lying over a finite set $S$ of primes of $\mathcal{O}_F$.
* `UnramifiedBrauerVanish.brBaseChangeOfLe`: Brauer base change along an inclusion $K \le L$ of
  intermediate fields.

## Main results

* `UnramifiedBrauerVanish.pow_dvd_ramificationIndex_of_isPrimitiveRoot`,
  `UnramifiedBrauerVanish.pow_dvd_inertiaDegree_of_isPrimitiveRoot`,
  `UnramifiedBrauerVanish.pow_dvd_finrank_of_isPrimitiveRoot`: adjoining a sufficiently high
  $\ell^N$-th root of unity makes $\ell^m$ divide the ramification index (when
  $\mathrm{char}(k_K) = \ell$), the inertia degree (when $\mathrm{char}(k_K) \neq \ell$), and hence
  the local degree $[L : K]$.
* `UnramifiedBrauerVanish.adjoin_isPrimitiveRoot_mem_unramifiedSepSet`,
  `UnramifiedBrauerVanish.exists_mem_unramifiedSepSet_dvd_local_finrank`: cyclotomic subextensions
  lie in `unramifiedSepSet F S` and achieve $\ell^m \mid [L_w : F_v]$ at every $v \in S$ and every
  $w \mid v$.
* `UnramifiedBrauerVanish.exists_mem_unramifiedSepSet_forall_brBaseChange_eq_zero`,
  `UnramifiedBrauerVanish.exists_mem_unramifiedSepSet_brBaseChange_eq_zero`,
  `UnramifiedBrauerVanish.brBaseChange_maximalUnramifiedSep_eq_zero`: uniform splitting of
  `sBrauerTorsion F S (ℓ ^ m)` by a finite Galois subextension in `unramifiedSepSet F S` and
  vanishing in `Br (maximalUnramifiedSep F S)`.
* `UnramifiedBrauerVanish.exists_mem_unramifiedSepSet_le_forall_brBaseChange_eq_zero`,
  `UnramifiedBrauerVanish.exists_mem_unramifiedSepSet_le_brBaseChange_eq_zero`,
  `UnramifiedBrauerVanish.exists_mem_unramifiedSepSet_le_splits_of_nsmul_eq_zero`,
  `UnramifiedBrauerVanish.brBaseChangeOfLe_maximalUnramifiedSep_eq_zero`: tower and directed-colimit
  splitting of $\ell^m$-torsion Brauer classes over any finite Galois layer
  $K \in \mathrm{unramifiedSepSet}\ F\ S$.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter II, §2.9,
  ISBN 1-4196-4274-X, MR 2261462, Zbl 1127.14001.
* M. Artin and J.-L. Verdier, *Seminar on Étale Cohomology of Number Fields*, Woods Hole Summer
  Institute on Algebraic Geometry, 1964.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften 323, Springer, 2008, Chapter VIII, §§1 and 3,
  DOI 10.1007/978-3-540-37889-1.

## Tags

Brauer group, cyclotomic extension, lifting the exponent, maximal S-ramified extension,
Artin-Verdier duality
-/

public section

noncomputable section

open IsDedekindDomain NumberField Polynomial TauCeti ValuativeRel
open PaperLib.GaloisCohomology.BrauerTorsion
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open scoped AdicCompletionExtension NumberField

namespace PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerVanish

universe u v

/-! ### 1. Local Cyclotomic Degree Divisibility -/

section LocalCyclotomicDegree

private lemma associated_sub_one_pow_totient_prime_pow {A : Type*} [CommRing A] [IsDomain A]
    {ℓ k : ℕ} [hℓ : Fact ℓ.Prime] {ζ : A} (hζ : IsPrimitiveRoot ζ (ℓ ^ (k + 1))) :
    Associated ((ζ - 1) ^ (ℓ ^ (k + 1)).totient) (ℓ : A) := by
  rw [← eval_one_cyclotomic_prime_pow (R := A) (p := ℓ) (k := k),
    cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  rw [← hζ.card_primitiveRoots, ← Finset.prod_const]
  refine Associated.prod _ _ _ fun η hη ↦ ?_
  have : NeZero (ℓ ^ (k + 1)) := ⟨pow_ne_zero _ hℓ.out.ne_zero⟩
  obtain ⟨i, -, hi, rfl⟩ := hζ.isPrimitiveRoot_iff.mp (isPrimitiveRoot_of_mem_primitiveRoots hη)
  simpa using (hζ.associated_sub_one_pow_sub_one_of_coprime hi).neg_right

private lemma isPrimitiveRoot_integer_of_isPrimitiveRoot {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] {n : ℕ} (hn : n ≠ 0) {ζ : L}
    (hζ : IsPrimitiveRoot ζ n) :
    ∃ ζ₀ : 𝒪[L], (ζ₀ : L) = ζ ∧ IsPrimitiveRoot ζ₀ n := by
  let u : Lˣ := (hζ.isUnit hn).unit
  have hu_mem : u ∈ rootsOfUnity n L := by
    rw [mem_rootsOfUnity]
    apply Units.ext
    simpa [u] using hζ.pow_eq_one
  have hval : valuation L (u : L) = 1 :=
    (mem_unitFiltration_zero u).mp (rootsOfUnity_le_unitFiltration_zero L hn hu_mem)
  have hu_val : normalizedValuation L u = 1 := (normalizedValuation_eq_one_iff u).mpr hval
  have hζ_mem : ζ ∈ 𝒪[L] := by
    have hmem := (mem_integer_iff_toAdd_normalizedValuation_nonneg u).mpr
      (by rw [hu_val, toAdd_one])
    simpa [u] using hmem
  let ζ₀ : 𝒪[L] := ⟨ζ, hζ_mem⟩
  refine ⟨ζ₀, rfl, ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective hζ (f := Subring.subtype 𝒪[L]) Subtype.val_injective

private lemma pow_one_add_mul_prime_pow_prime {ℓ r c : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hr : 1 ≤ r) (hc : ¬ ℓ ∣ c) :
    ∃ c' : ℕ, ¬ ℓ ∣ c' ∧ (1 + c * ℓ ^ r) ^ ℓ = 1 + c' * ℓ ^ (r + 1) := by
  have hℓ3 : 3 ≤ ℓ := by
    have := hℓ.two_le
    omega
  have hbin : (1 + c * ℓ ^ r) ^ ℓ =
      ∑ j ∈ Finset.range (ℓ + 1), (c * ℓ ^ r) ^ j * ℓ.choose j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, Nat.cast_id]
  rw [hbin, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, mul_one]
  have hℓ_split : ℓ = (ℓ - 1) + 1 := by omega
  rw [hℓ_split, Finset.sum_range_succ']
  simp only [Nat.zero_add, pow_one, Nat.choose_one_right, ← hℓ_split]
  have hdvd_tail : ℓ ^ (r + 2) ∣
      ∑ j ∈ Finset.range (ℓ - 1), (c * ℓ ^ r) ^ (j + 2) * ℓ.choose (j + 2) := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    cases j with
    | zero =>
      have hchoose : ℓ ∣ ℓ.choose 2 := hℓ.dvd_choose_self (by omega) (by omega)
      have hpow_le : r + 2 ≤ 2 * r + 1 := by omega
      have hd1 : ℓ ^ (r + 2) ∣ ℓ ^ (2 * r + 1) := pow_dvd_pow ℓ hpow_le
      have hd2 : ℓ ^ (2 * r + 1) ∣ (c * ℓ ^ r) ^ 2 * ℓ.choose 2 := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, pow_succ]
        calc
          ℓ ^ (2 * r) * ℓ ∣ ℓ ^ (2 * r) * (c ^ 2 * ℓ.choose 2) :=
            mul_dvd_mul_left _ (dvd_mul_of_dvd_right hchoose _)
          _ = c ^ 2 * ℓ ^ (2 * r) * ℓ.choose 2 := by ring
      exact hd1.trans hd2
    | succ j' =>
      have hpow_le : r + 2 ≤ r * (j' + 3) := by nlinarith
      have hd1 : ℓ ^ (r + 2) ∣ ℓ ^ (r * (j' + 3)) := pow_dvd_pow ℓ hpow_le
      have hd2 : ℓ ^ (r * (j' + 3)) ∣ (c * ℓ ^ r) ^ (j' + 3) * ℓ.choose (j' + 3) := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      exact hd1.trans hd2
  obtain ⟨d, hd⟩ := hdvd_tail
  refine ⟨c + d * ℓ, fun hdiv ↦ hc ?_, ?_⟩
  · have : ℓ ∣ d * ℓ := dvd_mul_left ℓ d
    exact (Nat.dvd_add_left this).mp hdiv
  · rw [hd]
    ring

private lemma pow_one_add_mul_prime_pow_prime_pow {ℓ r c : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hr : 1 ≤ r) (hc : ¬ ℓ ∣ c) (k : ℕ) :
    ∃ c' : ℕ, ¬ ℓ ∣ c' ∧ (1 + c * ℓ ^ r) ^ (ℓ ^ k) = 1 + c' * ℓ ^ (r + k) := by
  induction k with
  | zero =>
    exact ⟨c, hc, by simp⟩
  | succ k ih =>
    obtain ⟨c₁, hc₁, heq₁⟩ := ih
    obtain ⟨c₂, hc₂, heq₂⟩ :=
      pow_one_add_mul_prime_pow_prime (r := r + k) hℓ hℓ2 (by omega) hc₁
    refine ⟨c₂, hc₂, ?_⟩
    rw [pow_succ, pow_mul, heq₁, heq₂, add_assoc]

private lemma not_dvd_one_add_mul_prime_pow_sub_one {ℓ r c t : ℕ} (hℓ : ℓ.Prime)
    (hr : 1 ≤ r) (hc : ¬ ℓ ∣ c) (ht : ¬ ℓ ∣ t) :
    ¬ ℓ ^ (r + 1) ∣ (1 + c * ℓ ^ r) ^ t - 1 := by
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have : t = 0 := by omega
    exact ht (this ▸ dvd_zero ℓ)
  have hbin : (1 + c * ℓ ^ r) ^ t =
      ∑ j ∈ Finset.range (t + 1), (c * ℓ ^ r) ^ j * t.choose j := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, Nat.cast_id]
  rw [hbin, Finset.sum_range_succ']
  simp only [pow_zero, Nat.choose_zero_right, mul_one]
  have ht_split : t = (t - 1) + 1 := by omega
  rw [ht_split, Finset.sum_range_succ']
  simp only [Nat.zero_add, pow_one, Nat.choose_one_right, ← ht_split]
  have hdvd_tail : ℓ ^ (r + 1) ∣
      ∑ j ∈ Finset.range (t - 1), (c * ℓ ^ r) ^ (j + 2) * t.choose (j + 2) := by
    refine Finset.dvd_sum fun j _ ↦ ?_
    have hpow_le : r + 1 ≤ r * (j + 2) := by nlinarith
    have hd1 : ℓ ^ (r + 1) ∣ ℓ ^ (r * (j + 2)) := pow_dvd_pow ℓ hpow_le
    rw [mul_pow, ← pow_mul]
    exact hd1.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨d, hd⟩ := hdvd_tail
  rw [hd, Nat.add_sub_cancel]
  intro hdiv
  have hdiv_lin : ℓ ^ (r + 1) ∣ c * ℓ ^ r * t := by
    have hd' : ℓ ^ (r + 1) ∣ ℓ ^ (r + 1) * d := dvd_mul_right _ d
    exact (Nat.dvd_add_right hd').mp (by simpa only [add_comm] using hdiv)
  have hdiv_tc : ℓ ∣ c * t := by
    rw [pow_succ] at hdiv_lin
    have hrew : c * ℓ ^ r * t = ℓ ^ r * (c * t) := by ring
    rw [hrew] at hdiv_lin
    exact (mul_dvd_mul_iff_left (pow_ne_zero r hℓ.ne_zero)).mp hdiv_lin
  rcases hℓ.dvd_mul.mp hdiv_tc with hℓc | hℓt
  · exact hc hℓc
  · exact ht hℓt

private lemma pow_dvd_of_pow_dvd_pow_sub_one {ℓ q f m N : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hq : 2 ≤ q) (hcop : ℓ.Coprime q) (hf : 0 < f)
    (hN : m + multiplicity ℓ (q ^ (ℓ - 1) - 1) ≤ N) (hdvd : ℓ ^ N ∣ q ^ f - 1) :
    ℓ ^ m ∣ f := by
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero, one_dvd]
  have hℓ3 : 3 ≤ ℓ := by
    have := hℓ.out.two_le
    omega
  set a := q ^ (ℓ - 1)
  have ha_gt : 1 < a := Nat.one_lt_pow (by omega) (by omega)
  have ha_sub_ne : a - 1 ≠ 0 := by omega
  have hfermat : ℓ ∣ a - 1 := by
    have hmod : q ^ (ℓ - 1) ≡ 1 [MOD ℓ] := by
      rw [← Nat.totient_prime hℓ.out]
      exact Nat.ModEq.pow_totient hcop.symm
    exact (Nat.modEq_iff_dvd' (Nat.le_of_lt ha_gt)).mp hmod.symm
  set r := multiplicity ℓ (a - 1)
  have hr_pos : 1 ≤ r := one_le_multiplicity_of_dvd ha_sub_ne hfermat
  obtain ⟨c, hc_eq⟩ := pow_multiplicity_dvd ℓ (a - 1)
  have hc_ndvd : ¬ ℓ ∣ c := by
    intro hℓc
    obtain ⟨c₀, rfl⟩ := hℓc
    have hsucc : ℓ ^ (r + 1) ∣ a - 1 := ⟨c₀, by rw [hc_eq, pow_succ]; ring⟩
    exact pow_succ_multiplicity_not_dvd ha_sub_ne hsucc
  have ha_eq : a = 1 + c * ℓ ^ r := by
    have : 1 + (a - 1) = a := Nat.add_sub_of_le (Nat.le_of_lt ha_gt)
    rw [← this, hc_eq, mul_comm]
  have hdvd_a : ℓ ^ N ∣ a ^ f - 1 := by
    have hsub_dvd : q ^ f - 1 ∣ (q ^ f) ^ (ℓ - 1) - 1 ^ (ℓ - 1) :=
      Nat.sub_dvd_pow_sub_pow (q ^ f) 1 (ℓ - 1)
    rw [one_pow, ← pow_mul, mul_comm f (ℓ - 1), pow_mul] at hsub_dvd
    exact hdvd.trans hsub_dvd
  set k := multiplicity ℓ f
  obtain ⟨t, ht_eq⟩ := pow_multiplicity_dvd ℓ f
  have ht_ndvd : ¬ ℓ ∣ t := by
    intro hℓt
    obtain ⟨t₀, rfl⟩ := hℓt
    have hsucc : ℓ ^ (k + 1) ∣ f := ⟨t₀, by rw [ht_eq, pow_succ]; ring⟩
    exact pow_succ_multiplicity_not_dvd hf.ne' hsucc
  obtain ⟨c', hc'_ndvd, ha_pow⟩ :=
    pow_one_add_mul_prime_pow_prime_pow hℓ.out hℓ2 hr_pos hc_ndvd k
  have hnot_dvd : ¬ ℓ ^ (r + k + 1) ∣ a ^ f - 1 := by
    rw [ht_eq, pow_mul, ha_eq, ha_pow]
    exact not_dvd_one_add_mul_prime_pow_sub_one hℓ.out (by omega) hc'_ndvd ht_ndvd
  have hm_le_k : m ≤ k := by
    by_contra hlt
    have hle : r + k + 1 ≤ N := by omega
    exact hnot_dvd ((pow_dvd_pow ℓ hle).trans hdvd_a)
  exact (pow_dvd_pow ℓ hm_le_k).trans ⟨t, ht_eq⟩

/-- **Local cyclotomic ramification divisibility**: in a compatible extension `L / K` of
characteristic-zero nonarchimedean local fields with residue characteristic `ℓ`, containing a
primitive `ℓ ^ N`-th root of unity with `N ≥ m + multiplicity ℓ (v_K(ℓ)) + 1` forces
`ℓ ^ m ∣ ramificationIndex K L`. -/
theorem pow_dvd_ramificationIndex_of_isPrimitiveRoot
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hchar : ringChar 𝓀[K] = ℓ)
    {m N : ℕ}
    (hN : m + multiplicity ℓ
      (TauCeti.natCastValuation K ℓ (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) + 1 ≤ N)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (ℓ ^ N)) :
    ℓ ^ m ∣ TauCeti.ramificationIndex K L := by
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero, one_dvd]
  have hN_pos : 1 ≤ N := by omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hℓK : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.out.ne_zero
  have hℓL : (ℓ : L) ≠ 0 := by simpa using (map_ne_zero (algebraMap K L)).mpr hℓK
  obtain ⟨ζ₀, hζ₀_val, hζ₀_prim⟩ :=
    isPrimitiveRoot_integer_of_isPrimitiveRoot (pow_ne_zero _ hℓ.out.ne_zero) hζ
  obtain ⟨u, hu⟩ := associated_sub_one_pow_totient_prime_pow hζ₀_prim
  have hζ_ne_one : ζ ≠ 1 := hζ.ne_one (Nat.one_lt_pow (Nat.succ_ne_zero n) hℓ.out.one_lt)
  have hd_ne : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ_ne_one
  let d : Lˣ := Units.mk0 (ζ - 1) hd_ne
  let uL : Lˣ := Units.map (Subring.subtype 𝒪[L] : 𝒪[L] →* L) u
  have huL_eq : d ^ (ℓ ^ (n + 1)).totient * uL = Units.mk0 (ℓ : L) hℓL := by
    apply Units.ext
    have hcoe := congrArg (fun x : 𝒪[L] ↦ (x : L)) hu
    simpa [d, uL, hζ₀_val] using hcoe
  have huL_val : normalizedValuation L uL = 1 := by
    rw [normalizedValuation_eq_one_iff]
    exact (Valuation.integer.integers (valuation L)).isUnit_iff_valuation_eq_one.mp u.isUnit
  have hd_nonneg : (0 : ℤ) ≤ (normalizedValuation L d).toAdd :=
    (mem_integer_iff_toAdd_normalizedValuation_nonneg d).mp <| by
      simpa [d, hζ₀_val] using (ζ₀ - 1).property
  have hval_eq := congrArg (fun x : Lˣ ↦ (normalizedValuation L x).toAdd) huL_eq
  simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, huL_val, toAdd_one, add_zero,
    nsmul_eq_mul, toAdd_normalizedValuation_natCast L ℓ hℓL] at hval_eq
  have hnat_eq : (ℓ ^ (n + 1)).totient * (normalizedValuation L d).toAdd.toNat =
      TauCeti.ramificationIndex K L * TauCeti.natCastValuation K ℓ hℓK := by
    have hL_ram := TauCeti.natCastValuation_eq_ramificationIndex_mul (K := K) (L := L) ℓ hℓK
    rw [hL_ram] at hval_eq
    have hcast : (((ℓ ^ (n + 1)).totient * (normalizedValuation L d).toAdd.toNat : ℕ) : ℤ) =
        ((TauCeti.ramificationIndex K L * TauCeti.natCastValuation K ℓ hℓK : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg hd_nonneg]
      exact hval_eq
    exact_mod_cast hcast
  have htot_dvd : ℓ ^ n ∣ (ℓ ^ (n + 1)).totient := by
    rw [Nat.totient_prime_pow hℓ.out (Nat.succ_pos n), Nat.succ_sub_one]
    exact dvd_mul_right (ℓ ^ n) (ℓ - 1)
  have hdvd_prod : ℓ ^ n ∣ TauCeti.ramificationIndex K L * TauCeti.natCastValuation K ℓ hℓK :=
    htot_dvd.trans ⟨(normalizedValuation L d).toAdd.toNat, hnat_eq.symm⟩
  set e₀ := TauCeti.natCastValuation K ℓ hℓK
  have he₀_ne : e₀ ≠ 0 := (TauCeti.natCastValuation_ne_zero_iff_ringChar_eq K hℓ.out hℓK).mpr hchar
  set r := multiplicity ℓ e₀
  obtain ⟨u₀, hu₀_eq⟩ := pow_multiplicity_dvd ℓ e₀
  have hu₀_ndvd : ¬ ℓ ∣ u₀ := by
    intro hℓu
    obtain ⟨w, rfl⟩ := hℓu
    exact pow_succ_multiplicity_not_dvd he₀_ne
      ⟨w, by
        calc
          e₀ = ℓ ^ r * (ℓ * w) := hu₀_eq
          _ = ℓ ^ (r + 1) * w := by rw [pow_succ]; ring⟩
  have hcop : (ℓ ^ m).Coprime u₀ := (hℓ.out.coprime_iff_not_dvd.mpr hu₀_ndvd).pow_left m
  have hmr_le : m + r ≤ n := by omega
  have hdvd_mr : ℓ ^ (m + r) ∣ TauCeti.ramificationIndex K L * (ℓ ^ r * u₀) := by
    rw [← hu₀_eq]
    exact (pow_dvd_pow ℓ hmr_le).trans hdvd_prod
  have hdvd_cancel : ℓ ^ m ∣ TauCeti.ramificationIndex K L * u₀ := by
    rw [pow_add] at hdvd_mr
    have hrew : TauCeti.ramificationIndex K L * (ℓ ^ r * u₀) =
        ℓ ^ r * (TauCeti.ramificationIndex K L * u₀) := by ring
    rw [hrew, mul_comm (ℓ ^ m) (ℓ ^ r)] at hdvd_mr
    exact (mul_dvd_mul_iff_left (pow_ne_zero r hℓ.out.ne_zero)).mp hdvd_mr
  exact hcop.dvd_of_dvd_mul_right hdvd_cancel

/-- **Local cyclotomic inertia divisibility**: in a compatible extension `L / K` of nonarchimedean
local fields whose residue characteristic differs from an odd prime `ℓ`, containing a primitive
`ℓ ^ N`-th root of unity with `N ≥ m + multiplicity ℓ (|𝓀[K]| ^ (ℓ - 1) - 1)` forces
`ℓ ^ m ∣ inertiaDegree K L`. -/
theorem pow_dvd_inertiaDegree_of_isPrimitiveRoot
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hchar : ringChar 𝓀[K] ≠ ℓ)
    {m N : ℕ} (hN : m + multiplicity ℓ (Nat.card 𝓀[K] ^ (ℓ - 1) - 1) ≤ N)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (ℓ ^ N)) :
    ℓ ^ m ∣ TauCeti.inertiaDegree K L := by
  by_cases hm : m = 0
  · subst hm
    simp only [pow_zero, one_dvd]
  obtain ⟨ζ₀, -, hζ₀_prim⟩ :=
    isPrimitiveRoot_integer_of_isPrimitiveRoot (pow_ne_zero N hℓ.out.ne_zero) hζ
  have hcharL : ringChar 𝓀[L] = ringChar 𝓀[K] := by
    have hinj := (algebraMap 𝓀[K] 𝓀[L]).injective
    have hcharP : CharP 𝓀[L] (ringChar 𝓀[K]) :=
      (RingHom.charP_iff (algebraMap 𝓀[K] 𝓀[L]) hinj (ringChar 𝓀[K])).mp (ringChar.charP 𝓀[K])
    exact ringChar.eq 𝓀[L] (ringChar 𝓀[K])
  have hpK : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  have hcop_char : ℓ.Coprime (ringChar 𝓀[K]) :=
    (Nat.coprime_primes hℓ.out hpK).mpr hchar.symm
  have hunit : IsUnit ((ℓ ^ N : ℕ) : 𝒪[L]) := by
    rw [IsLocalRing.isUnit_natCast_iff_not_dvd, hcharL]
    intro hdvd
    exact hpK.ne_one ((hcop_char.pow_left N).symm.eq_one_of_dvd hdvd)
  have hres_prim : IsPrimitiveRoot (IsLocalRing.residue 𝒪[L] ζ₀) (ℓ ^ N) :=
    hζ₀_prim.map_residue hunit
  have hdvd_card : ℓ ^ N ∣ Nat.card 𝓀[L] - 1 := by
    classical
    let u : 𝓀[L]ˣ := (hres_prim.isUnit (pow_ne_zero N hℓ.out.ne_zero)).unit
    have hu_prim : IsPrimitiveRoot u (ℓ ^ N) :=
      hres_prim.isUnit_unit (pow_ne_zero N hℓ.out.ne_zero)
    have hord : orderOf u = ℓ ^ N := hu_prim.eq_orderOf.symm
    have hdvd_u : ℓ ^ N ∣ Nat.card 𝓀[L]ˣ := hord ▸ orderOf_dvd_natCard u
    let _ := Fintype.ofFinite 𝓀[L]
    rwa [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card] at hdvd_u
  rw [TauCeti.natCard_residueField K L] at hdvd_card
  have hcop_q : ℓ.Coprime (Nat.card 𝓀[K]) := by
    let _ := Fintype.ofFinite 𝓀[K]
    obtain ⟨d, -, hd⟩ := FiniteField.card 𝓀[K] (ringChar 𝓀[K])
    rw [Nat.card_eq_fintype_card, hd]
    exact hcop_char.pow_right d
  have hq : 2 ≤ Nat.card 𝓀[K] := Finite.one_lt_card
  exact pow_dvd_of_pow_dvd_pow_sub_one hℓ2 hq hcop_q (TauCeti.inertiaDegree_pos (K := K) (L := L))
    hN hdvd_card

/-- Explicit cyclotomic level threshold for a characteristic-zero nonarchimedean local field `K`
at a prime `ℓ` and target exponent `m`. -/
def localCyclotomicThreshold (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (m : ℕ) : ℕ :=
  if ringChar 𝓀[K] = ℓ then
    m + multiplicity ℓ (TauCeti.natCastValuation K ℓ (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) + 1
  else
    m + multiplicity ℓ (Nat.card 𝓀[K] ^ (ℓ - 1) - 1)

/-- **Unified local cyclotomic degree divisibility**: in any compatible extension `L / K` of
characteristic-zero nonarchimedean local fields, for an odd prime `ℓ` and any `N` at least
`localCyclotomicThreshold K ℓ m`, containing a primitive `ℓ ^ N`-th root of unity forces
`ℓ ^ m ∣ Module.finrank K L`. -/
theorem pow_dvd_finrank_of_isPrimitiveRoot
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {m N : ℕ}
    (hN : localCyclotomicThreshold K ℓ m ≤ N)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (ℓ ^ N)) :
    ℓ ^ m ∣ Module.finrank K L := by
  rw [← TauCeti.ramificationIndex_mul_inertiaDegree K L]
  by_cases hchar : ringChar 𝓀[K] = ℓ
  · simp only [localCyclotomicThreshold, hchar, ↓reduceIte] at hN
    exact dvd_mul_of_dvd_left (pow_dvd_ramificationIndex_of_isPrimitiveRoot hchar hN hζ) _
  · simp only [localCyclotomicThreshold, hchar, ↓reduceIte] at hN
    exact dvd_mul_of_dvd_right (pow_dvd_inertiaDegree_of_isPrimitiveRoot hℓ2 hchar hN hζ) _

end LocalCyclotomicDegree

/-! ### 2. Cyclotomic Subextensions in `unramifiedSepSet` and Local Degrees -/

section GlobalCyclotomicExtensions

private lemma normal_adjoin_isPrimitiveRoot {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {n : ℕ} [NeZero n] {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) :
    Normal F ↥(IntermediateField.adjoin F ({ζ} : Set Ω)) := by
  let E : IntermediateField F Ω := IntermediateField.adjoin F ({ζ} : Set Ω)
  let ζE : E := ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩
  have hζE : IsPrimitiveRoot ζE n :=
    IsPrimitiveRoot.of_map_of_injective hζ (f := E.val.toRingHom) E.val.injective
  have hsplit : Polynomial.Splits (Polynomial.map (algebraMap F E) (X ^ n - 1)) := by
    have hmap : Polynomial.map (algebraMap F E) (X ^ n - 1) = X ^ n - 1 := by
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    rw [hmap]
    exact Polynomial.X_pow_sub_one_splits hζE
  have hadj : Algebra.adjoin F ((X ^ n - 1 : F[X]).rootSet E) = ⊤ := by
    rw [eq_top_iff]
    have hζE_mem : ζE ∈ (X ^ n - 1 : F[X]).rootSet E := by
      rw [Polynomial.mem_rootSet_of_ne]
      · simp only [map_sub, map_pow, aeval_X, map_one, hζE.pow_eq_one, sub_self]
      · exact Polynomial.X_pow_sub_C_ne_zero (NeZero.pos n) (1 : F)
    have htop : (⊤ : IntermediateField F E) = IntermediateField.adjoin F ({ζE} : Set E) := by
      apply IntermediateField.lift_injective E
      rw [IntermediateField.lift_top, IntermediateField.lift_adjoin_simple]
    have halg_ζ : IsAlgebraic F ζE :=
      ⟨X ^ n - 1, Polynomial.X_pow_sub_C_ne_zero (NeZero.pos n) (1 : F), by
        simp only [map_sub, map_pow, aeval_X, map_one, hζE.pow_eq_one, sub_self]⟩
    have hsub_eq : (IntermediateField.adjoin F ({ζE} : Set E)).toSubalgebra =
        Algebra.adjoin F ({ζE} : Set E) :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy]
        exact halg_ζ
    have htop_sub : (⊤ : Subalgebra F E) = Algebra.adjoin F ({ζE} : Set E) := by
      rw [← hsub_eq, ← htop]
      rfl
    rw [htop_sub]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hζE_mem)
  have : Polynomial.IsSplittingField F E (X ^ n - 1) :=
    { splits' := hsplit
      adjoin_rootSet' := hadj }
  exact Normal.of_isSplittingField (X ^ n - 1)

/-- Adjoining a primitive `n`-th root of unity in `SeparableClosure F` produces a finite Galois
subextension in `unramifiedSepSet F S` whenever `n` is invertible modulo every prime outside `S`. -/
theorem adjoin_isPrimitiveRoot_mem_unramifiedSepSet {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {n : ℕ} [NeZero n]
    (hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (n : 𝓞 F) ∉ v.asIdeal)
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ n) :
    IntermediateField.adjoin F ({ζ} : Set (SeparableClosure F)) ∈ unramifiedSepSet F S := by
  let E : IntermediateField F (SeparableClosure F) := IntermediateField.adjoin F ({ζ} : Set _)
  have : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  have hnorm : Normal F E := normal_adjoin_isPrimitiveRoot hζ
  have : IsGalois F E :=
    { to_isSeparable := Algebra.IsSeparable.of_algHom (f := E.val)
      to_normal := hnorm }
  have hle : E ≤ maximalUnramifiedSep F S := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact rootOfUnity_mem_maximalSep hSn hζ.pow_eq_one
  exact mem_unramifiedSepSet_of_le E hle

/-- Whenever `S` contains all primes dividing a prime `ℓ`, for every `N : ℕ` there exists a finite
Galois subextension `L ∈ unramifiedSepSet F S` containing a primitive `ℓ ^ N`-th root of unity. -/
theorem exists_mem_unramifiedSepSet_isPrimitiveRoot (F : Type*) [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hSℓ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal) (N : ℕ) :
    ∃ L ∈ unramifiedSepSet F S, ∃ ζ : L, IsPrimitiveRoot ζ (ℓ ^ N) := by
  have hN_ne : ℓ ^ N ≠ 0 := pow_ne_zero N hℓ.out.ne_zero
  have : NeZero (ℓ ^ N) := ⟨hN_ne⟩
  have : NeZero ((ℓ ^ N : ℕ) : SeparableClosure F) := ⟨Nat.cast_ne_zero.mpr hN_ne⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure F) (ℓ ^ N)
  have hSn : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → ((ℓ ^ N : ℕ) : 𝓞 F) ∉ v.asIdeal := by
    intro v hv hmem
    rw [Nat.cast_pow] at hmem
    exact hSℓ v hv (v.isPrime.mem_of_pow_mem N hmem)
  let L : IntermediateField F (SeparableClosure F) := IntermediateField.adjoin F ({ζ} : Set _)
  refine ⟨L, adjoin_isPrimitiveRoot_mem_unramifiedSepSet hSn hζ,
    ⟨ζ, IntermediateField.mem_adjoin_simple_self F ζ⟩, ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective hζ (f := L.val.toRingHom) L.val.injective

/-- Maximum of the local cyclotomic thresholds over a finite set `S` of finite places of `F`. -/
def finsetCyclotomicThreshold (F : Type*) [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ) : ℕ :=
  S.sup fun v ↦
    have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have : CharZero (v.adicCompletion F) := v.adicCompletion_charZero
    localCyclotomicThreshold (v.adicCompletion F) ℓ m

/-- **Global-to-local cyclotomic degree divisibility**: any number field extension `L / F`
containing a primitive `ℓ ^ N`-th root of unity with `N ≥ finsetCyclotomicThreshold F S ℓ m`
satisfies `ℓ ^ m ∣ [L_w : F_v]` at every `v ∈ S` and every place `w` of `L` lying over `v`. -/
theorem pow_dvd_local_finrank_of_isPrimitiveRoot
    {F : Type u} [Field F] [NumberField F]
    {L : Type v} [Field L] [NumberField L] [Algebra F L]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {m N : ℕ}
    (hN : finsetCyclotomicThreshold F S ℓ m ≤ N)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (ℓ ^ N))
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ S)
    (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal] :
    ℓ ^ m ∣ Module.finrank (v.adicCompletion F) (w.adicCompletion L) := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have : CharZero (v.adicCompletion F) := v.adicCompletion_charZero
  have hNv : localCyclotomicThreshold (v.adicCompletion F) ℓ m ≤ N :=
    (Finset.le_sup (f := fun u : HeightOneSpectrum (𝓞 F) ↦
      have : Finite (𝓞 F ⧸ u.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient u.ne_bot
      have : CharZero (u.adicCompletion F) := u.adicCompletion_charZero
      localCyclotomicThreshold (u.adicCompletion F) ℓ m) hv).trans hN
  have hζw : IsPrimitiveRoot (algebraMap L (w.adicCompletion L) ζ) (ℓ ^ N) :=
    hζ.map_of_injective (algebraMap L (w.adicCompletion L)).injective
  exact pow_dvd_finrank_of_isPrimitiveRoot hℓ2 hNv hζw

/-- **Cyclotomic local-degree divisibility inside `unramifiedSepSet F S`**: for any number field
`F`, odd prime `ℓ`, finite set `S` of finite places of `F` containing all primes dividing `ℓ`, and
exponent `m`, there exists a finite Galois subextension `L ∈ unramifiedSepSet F S` whose local
degree `[L_w : F_v]` is divisible by `ℓ ^ m` at every `v ∈ S` and every place `w` of `L` above `v`.
-/
theorem exists_mem_unramifiedSepSet_dvd_local_finrank (F : Type*) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal) (m : ℕ) :
    ∃ L ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))),
      ∀ [NumberField L], ∀ v ∈ S,
        ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
          ℓ ^ m ∣ Module.finrank (v.adicCompletion F) (w.adicCompletion L) := by
  obtain ⟨L, hL, ζ, hζ⟩ :=
    exists_mem_unramifiedSepSet_isPrimitiveRoot F (S := (S : Set _))
      (fun v hv ↦ hSℓ v (by simpa using hv)) (finsetCyclotomicThreshold F S ℓ m)
  refine ⟨L, hL, fun v hv w _ ↦ ?_⟩
  exact pow_dvd_local_finrank_of_isPrimitiveRoot hℓ2 le_rfl hζ hv w

end GlobalCyclotomicExtensions

/-! ### 3. Global $S$-Brauer Splitting Inside `maximalUnramifiedSep` -/

section GlobalBrauerSplitting

/-- Finite set of height-one primes of `𝓞 L` lying over a finite set `S` of primes of `𝓞 F`. -/
def primesAboveFinset (F L : Type*) [Field F] [Field L] [NumberField L] [Algebra F L]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Finset (HeightOneSpectrum (𝓞 L)) :=
  (HeightOneSpectrum.primesAbove_finite (𝓞 F) (𝓞 L) S.finite_toSet).toFinset

/-- A height-one prime of `𝓞 L` belongs to `primesAboveFinset F L S` if and only if its contraction
to `𝓞 F` belongs to `S`. -/
@[simp]
theorem mem_primesAboveFinset_iff {F L : Type*} [Field F] [Field L] [NumberField L] [Algebra F L]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)} :
    w ∈ primesAboveFinset F L S ↔ w.under (𝓞 F) ∈ S := by
  simp only [primesAboveFinset, Set.Finite.mem_toFinset, HeightOneSpectrum.mem_primesAbove_iff,
    Finset.mem_coe]

/-- **Archimedean vanishing for odd torsion**: every odd-torsion global Brauer class has zero local
invariant at every infinite place. -/
theorem infiniteInvAt_eq_zero_of_odd_torsion (F : Type) [Field F] {n : ℕ} (hn : Odd n)
    {x : ClassFieldTheory.Br F} (hx : n • x = 0) (w : InfinitePlace F) :
    ClassFieldTheory.infiniteInvAt F w x = 0 := by
  have h1 : n • ClassFieldTheory.infiniteInvAt F w x = 0 := by
    rw [← map_nsmul, hx, map_zero]
  have h2 : (2 : ℤ) • ClassFieldTheory.infiniteInvAt F w x = 0 :=
    ClassFieldTheory.infiniteInvAt_mem_torsionBy_two F w x
  have hcop : Nat.gcd n 2 = 1 := by
    rcases hn with ⟨k, rfl⟩
    rw [Nat.gcd_comm]
    exact Nat.coprime_two_left.mpr (odd_two_mul_add_one k)
  have hbez : (1 : ℤ) = (n : ℤ) * Nat.gcdA n 2 + (2 : ℤ) * Nat.gcdB n 2 := by
    have h := Nat.gcd_eq_gcd_ab n 2
    rwa [hcop, Nat.cast_one] at h
  calc
    ClassFieldTheory.infiniteInvAt F w x
        = (1 : ℤ) • ClassFieldTheory.infiniteInvAt F w x := (one_zsmul _).symm
    _ = ((n : ℤ) * Nat.gcdA n 2 + (2 : ℤ) * Nat.gcdB n 2) •
          ClassFieldTheory.infiniteInvAt F w x := by rw [hbez]
    _ = Nat.gcdA n 2 • (n • ClassFieldTheory.infiniteInvAt F w x) +
          Nat.gcdB n 2 • ((2 : ℤ) • ClassFieldTheory.infiniteInvAt F w x) := by
          rw [add_zsmul, mul_comm (n : ℤ), mul_comm (2 : ℤ), mul_zsmul, mul_zsmul, natCast_zsmul]
    _ = 0 := by rw [h1, h2, zsmul_zero, zsmul_zero, add_zero]

private lemma brBaseChange_adicCompletion_comm (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) (x : ClassFieldTheory.Br F) :
    ClassFieldTheory.brBaseChange L (w.adicCompletion L) (ClassFieldTheory.brBaseChange F L x) =
      ClassFieldTheory.brBaseChange ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion L)
        (ClassFieldTheory.brBaseChange F ((w.under (𝓞 F)).adicCompletion F) x) := by
  let v := w.under (𝓞 F)
  have : w.asIdeal.LiesOver v.asIdeal := HeightOneSpectrum.liesOver_under (𝓞 F) (𝓞 L) w
  rw [ClassFieldTheory.brBaseChange_brBaseChange F L (w.adicCompletion L),
    ClassFieldTheory.brBaseChange_brBaseChange F (v.adicCompletion F) (w.adicCompletion L)]

/-- Base change of Brauer classes along an extension `L / F` of number fields maps
`sBrauerTorsion F S n` into `sBrauerTorsion L (primesAboveFinset F L S) n`. -/
theorem brBaseChange_mem_sBrauerTorsion (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {n : ℕ}
    {α : ClassFieldTheory.Br F} (hα : α ∈ sBrauerTorsion F S n) :
    ClassFieldTheory.brBaseChange F L α ∈ sBrauerTorsion L (primesAboveFinset F L S) n := by
  rw [mem_sBrauerTorsion_iff] at hα ⊢
  refine ⟨by rw [← map_nsmul, hα.left, map_zero], fun w hw ↦ ?_⟩
  have hv : w.under (𝓞 F) ∉ S := fun hmem ↦ hw (mem_primesAboveFinset_iff.mpr hmem)
  rw [ClassFieldTheory.finiteInvAt_eq_zero_iff, brBaseChange_adicCompletion_comm F L w α]
  have hzero : ClassFieldTheory.brBaseChange F ((w.under (𝓞 F)).adicCompletion F) α = 0 :=
    (ClassFieldTheory.finiteInvAt_eq_zero_iff F (w.under (𝓞 F)) α).mp (hα.right _ hv)
  rw [hzero, map_zero]

/-- **Global splitting criterion from local degrees**: an odd-torsion `S`-supported Brauer class
`α ∈ sBrauerTorsion F S n` becomes zero in `Br L` whenever `n` divides every local degree
`[L_w : F_v]` above `v ∈ S`. -/
theorem brBaseChange_eq_zero_of_dvd_local_finrank (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {n : ℕ} (hn : Odd n)
    {α : ClassFieldTheory.Br F} (hα : α ∈ sBrauerTorsion F S n)
    (hdvd : ∀ v ∈ S, ∀ (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal],
      n ∣ Module.finrank (v.adicCompletion F) (w.adicCompletion L)) :
    ClassFieldTheory.brBaseChange F L α = 0 := by
  let S_L := primesAboveFinset F L S
  let β : sBrauerTorsion L S_L n :=
    ⟨ClassFieldTheory.brBaseChange F L α, brBaseChange_mem_sBrauerTorsion F L hα⟩
  have hβ_zero : β = 0 := by
    apply sBrauerLoc_injective L S_L n
    rw [map_zero]
    apply Prod.ext
    · funext w
      apply Subtype.ext
      rw [coe_sBrauerLoc_fst_apply]
      change ClassFieldTheory.brBaseChange L (w.val.adicCompletion L)
          (ClassFieldTheory.brBaseChange F L α) = 0
      rw [brBaseChange_adicCompletion_comm F L w.val α]
      let v := w.val.under (𝓞 F)
      have hv : v ∈ S := mem_primesAboveFinset_iff.mp w.property
      have : w.val.asIdeal.LiesOver v.asIdeal :=
        HeightOneSpectrum.liesOver_under (𝓞 F) (𝓞 L) w.val
      have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      have : Finite (𝓞 L ⧸ w.val.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.val.ne_bot
      have : Algebra.IsSeparable (v.adicCompletion F) (w.val.adicCompletion L) := by
        let hchar : CharZero (v.adicCompletion F) := v.adicCompletion_charZero
        exact ⟨fun y ↦ @_root_.Irreducible.separable _ inferInstance hchar _
          (minpoly.irreducible (IsIntegral.of_finite _ y))⟩
      have hα_tor : n • ClassFieldTheory.brBaseChange F (v.adicCompletion F) α = 0 := by
        rw [← map_nsmul, (mem_sBrauerTorsion_iff.mp hα).left, map_zero]
      exact ClassFieldTheory.brBaseChange_eq_zero_of_dvd_finrank
        (v.adicCompletion F) (w.val.adicCompletion L) (hdvd v hv w.val) _ hα_tor
    · funext u
      apply Subtype.ext
      rw [coe_sBrauerLoc_snd_apply]
      change ClassFieldTheory.brBaseChange L u.Completion (ClassFieldTheory.brBaseChange F L α) = 0
      rw [← ClassFieldTheory.infiniteInvAt_eq_zero_iff]
      exact infiniteInvAt_eq_zero_of_odd_torsion L hn
        (by rw [← map_nsmul, (mem_sBrauerTorsion_iff.mp hα).left, map_zero]) u
  exact congrArg Subtype.val hβ_zero

/-- **Uniform global `S`-Brauer splitting inside `unramifiedSepSet F S`**: for any number field `F`,
odd prime `ℓ`, finite set `S` containing all primes dividing `ℓ`, and exponent `m`, a single finite
Galois subextension `L ∈ unramifiedSepSet F S` splits every class in `sBrauerTorsion F S (ℓ ^ m)`.
-/
theorem exists_mem_unramifiedSepSet_forall_brBaseChange_eq_zero
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal) (m : ℕ) :
    ∃ L ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))),
      ∀ α : sBrauerTorsion F S (ℓ ^ m), ClassFieldTheory.brBaseChange F L α.val = 0 := by
  obtain ⟨L, hL, hdvd⟩ := exists_mem_unramifiedSepSet_dvd_local_finrank F ℓ hℓ2 S hSℓ m
  have : FiniteDimensional F L := hL.left
  have : NumberField L := NumberField.of_module_finite F L
  have hodd : Odd (ℓ ^ m) := (hℓ.out.odd_of_ne_two hℓ2).pow
  refine ⟨L, hL, fun α ↦ ?_⟩
  exact brBaseChange_eq_zero_of_dvd_local_finrank F L hodd α.property hdvd

/-- **Pointwise global `S`-Brauer splitting inside `unramifiedSepSet F S`**: every class
`α ∈ sBrauerTorsion F S (ℓ ^ m)` is split by some finite Galois subextension
`L ∈ unramifiedSepSet F S` (hence `L ≤ maximalUnramifiedSep F S`). -/
theorem exists_mem_unramifiedSepSet_brBaseChange_eq_zero
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal)
    (m : ℕ) (α : sBrauerTorsion F S (ℓ ^ m)) :
    ∃ L ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))),
      ClassFieldTheory.brBaseChange F L α.val = 0 := by
  obtain ⟨L, hL, hall⟩ := exists_mem_unramifiedSepSet_forall_brBaseChange_eq_zero F ℓ hℓ2 S hSℓ m
  exact ⟨L, hL, hall α⟩

/-- **Vanishing in `Br (maximalUnramifiedSep F S)`**: every class `α ∈ sBrauerTorsion F S (ℓ ^ m)`
maps to `0` under Brauer base change to `maximalUnramifiedSep F S`. -/
theorem brBaseChange_maximalUnramifiedSep_eq_zero
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal)
    (m : ℕ) (α : sBrauerTorsion F S (ℓ ^ m)) :
    ClassFieldTheory.brBaseChange F
      (maximalUnramifiedSep F (S : Set (HeightOneSpectrum (𝓞 F)))) α.val = 0 := by
  obtain ⟨L, hL, hsplit⟩ :=
    exists_mem_unramifiedSepSet_brBaseChange_eq_zero F ℓ hℓ2 S hSℓ m α
  exact ClassFieldTheory.brBaseChange_eq_zero_of_algHom
    (IntermediateField.inclusion (le_sSup hL)) hsplit

end GlobalBrauerSplitting

/-! ### 4. Tower and Directed-Colimit Brauer Vanishing -/

section TowerBrauerVanishing

/-- Brauer base change `Br K →+ Br L` along an inclusion `hKL : K ≤ L` of intermediate fields. -/
@[expose]
def brBaseChangeOfLe {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {K L : IntermediateField F Ω} (hKL : K ≤ L) :
    ClassFieldTheory.Br K →+ ClassFieldTheory.Br L :=
  let _ : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  ClassFieldTheory.brBaseChange K L

/-- `brBaseChangeOfLe hKL` coincides with `brBaseChange K L` for any `Algebra K L` structure whose
structure map is the inclusion `K ↪ L`. -/
theorem brBaseChangeOfLe_eq_brBaseChange {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {K L : IntermediateField F Ω} (hKL : K ≤ L) [inst : Algebra K L]
    (h : algebraMap K L = (IntermediateField.inclusion hKL).toRingHom)
    (x : ClassFieldTheory.Br K) :
    brBaseChangeOfLe hKL x = ClassFieldTheory.brBaseChange K L x := by
  have heq : (IntermediateField.inclusion hKL).toAlgebra = inst := by
    apply Algebra.algebra_ext
    intro r
    exact (DFunLike.congr_fun h r).symm
  dsimp only [brBaseChangeOfLe]
  cases heq
  rfl

/-- Functoriality of `brBaseChangeOfLe` across a chain `K ≤ L ≤ M` of intermediate fields. -/
theorem brBaseChangeOfLe_comp {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    {K L M : IntermediateField F Ω} (hKL : K ≤ L) (hLM : L ≤ M)
    (x : ClassFieldTheory.Br K) :
    brBaseChangeOfLe hLM (brBaseChangeOfLe hKL x) = brBaseChangeOfLe (hKL.trans hLM) x := by
  let _ : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  let _ : Algebra L M := (IntermediateField.inclusion hLM).toAlgebra
  let _ : Algebra K M := (IntermediateField.inclusion (hKL.trans hLM)).toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ClassFieldTheory.brBaseChange_brBaseChange K L M x

/-- **Uniform tower splitting over any finite Galois layer `K ∈ unramifiedSepSet F S`**: for any
finite set `T` of finite places of `K` and any `m : ℕ`, there exists `L ∈ unramifiedSepSet F S`
with `K ≤ L` splitting every class in `sBrauerTorsion K T (ℓ ^ m)`. -/
theorem exists_mem_unramifiedSepSet_le_forall_brBaseChange_eq_zero
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal)
    (K : IntermediateField F (SeparableClosure F)) [NumberField K]
    (hK : K ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (m : ℕ) :
    ∃ L ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))),
      ∃ hKL : K ≤ L,
        ∀ α : sBrauerTorsion K T (ℓ ^ m), brBaseChangeOfLe hKL α.val = 0 := by
  set N := finsetCyclotomicThreshold K T ℓ m
  obtain ⟨E, hE, ζE, hζE⟩ :=
    exists_mem_unramifiedSepSet_isPrimitiveRoot F (S := (S : Set _))
      (fun v hv ↦ hSℓ v (by simpa using hv)) N
  let L : IntermediateField F (SeparableClosure F) := K ⊔ E
  have hL : L ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))) :=
    sup_mem_unramifiedSepSet hK hE
  have hKL : K ≤ L := le_sup_left
  have hEL : E ≤ L := le_sup_right
  have : FiniteDimensional F L := hL.left
  have : NumberField L := NumberField.of_module_finite F L
  let _ : Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have hζL : IsPrimitiveRoot (IntermediateField.inclusion hEL ζE) (ℓ ^ N) :=
    hζE.map_of_injective (IntermediateField.inclusion hEL).injective
  have hodd : Odd (ℓ ^ m) := (hℓ.out.odd_of_ne_two hℓ2).pow
  refine ⟨L, hL, hKL, fun α ↦ ?_⟩
  exact brBaseChange_eq_zero_of_dvd_local_finrank K L hodd α.property fun u hu w _ ↦
    pow_dvd_local_finrank_of_isPrimitiveRoot hℓ2 le_rfl hζL hu w

/-- **Tower `S_K`-Brauer splitting**: for any finite Galois subextension
`K ∈ unramifiedSepSet F S`, any `m : ℕ`, and any
`α ∈ sBrauerTorsion K (primesAboveFinset F K S) (ℓ ^ m)`, there exists `L ∈ unramifiedSepSet F S`
with `K ≤ L` splitting `α`. -/
theorem exists_mem_unramifiedSepSet_le_brBaseChange_eq_zero
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal)
    (K : IntermediateField F (SeparableClosure F)) [NumberField K]
    (hK : K ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))))
    (m : ℕ) (α : sBrauerTorsion K (primesAboveFinset F K S) (ℓ ^ m)) :
    ∃ L ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))),
      ∃ hKL : K ≤ L, brBaseChangeOfLe hKL α.val = 0 := by
  obtain ⟨L, hL, hKL, hall⟩ :=
    exists_mem_unramifiedSepSet_le_forall_brBaseChange_eq_zero F ℓ hℓ2 S hSℓ K hK
      (primesAboveFinset F K S) m
  exact ⟨L, hL, hKL, hall α⟩

/-- **Directed-colimit vanishing of arbitrary `ℓ ^ m`-torsion Brauer classes**: for any
`K ∈ unramifiedSepSet F S`, any `m : ℕ`, and any `α : Br K` killed by `ℓ ^ m`, there exists
`L ∈ unramifiedSepSet F S` with `K ≤ L` splitting `α`. -/
theorem exists_mem_unramifiedSepSet_le_splits_of_nsmul_eq_zero
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal)
    (K : IntermediateField F (SeparableClosure F)) [NumberField K]
    (hK : K ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))))
    (m : ℕ) {α : ClassFieldTheory.Br K} (hα : (ℓ ^ m) • α = 0) :
    ∃ L ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))),
      ∃ hKL : K ≤ L, brBaseChangeOfLe hKL α = 0 := by
  have hmem : α ∈ sBrauerTorsion K (ClassFieldTheory.brauerSupport K α) (ℓ ^ m) :=
    ⟨hα, fun v hv ↦ ClassFieldTheory.finiteInvAt_eq_zero_of_notMem_brauerSupport K hv⟩
  obtain ⟨L, hL, hKL, hall⟩ :=
    exists_mem_unramifiedSepSet_le_forall_brBaseChange_eq_zero F ℓ hℓ2 S hSℓ K hK
      (ClassFieldTheory.brauerSupport K α) m
  exact ⟨L, hL, hKL, hall ⟨α, hmem⟩⟩

/-- **Vanishing in `Br (maximalUnramifiedSep F S)` from any finite Galois layer**: for every
`K ∈ unramifiedSepSet F S` and every `α : Br K` killed by `ℓ ^ m`, the image of `α` in
`Br (maximalUnramifiedSep F S)` vanishes. -/
theorem brBaseChangeOfLe_maximalUnramifiedSep_eq_zero
    (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hSℓ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (ℓ : 𝓞 F) ∉ v.asIdeal)
    (K : IntermediateField F (SeparableClosure F)) [NumberField K]
    (hK : K ∈ unramifiedSepSet F (S : Set (HeightOneSpectrum (𝓞 F))))
    (m : ℕ) {α : ClassFieldTheory.Br K} (hα : (ℓ ^ m) • α = 0) :
    brBaseChangeOfLe (le_sSup hK) α = 0 := by
  obtain ⟨L, hL, hKL, hsplit⟩ :=
    exists_mem_unramifiedSepSet_le_splits_of_nsmul_eq_zero F ℓ hℓ2 S hSℓ K hK m hα
  rw [← brBaseChangeOfLe_comp hKL (le_sSup hL), hsplit, map_zero]

end TowerBrauerVanishing

/-! ### 5. Non-Vacuity Verification -/

section NonVacuity

-- Concrete intended-domain witness over `ℚ` at the odd prime `ℓ = 3` and two-place set
-- `S = {v₃, v₅}`, where `sBrauerTorsion ℚ S 3` is nontrivial and splits in `unramifiedSepSet ℚ S`.
example :
    ∃ S : Finset (HeightOneSpectrum (𝓞 ℚ)),
      (∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S → (3 : 𝓞 ℚ) ∉ v.asIdeal) ∧
      Nontrivial (sBrauerTorsion ℚ S 3) ∧
      ∃ L ∈ unramifiedSepSet ℚ (S : Set (HeightOneSpectrum (𝓞 ℚ))),
        ∀ α : sBrauerTorsion ℚ S 3, ClassFieldTheory.brBaseChange ℚ L α.val = 0 := by
  classical
  let e : ℤ ≃+* 𝓞 ℚ := Rat.ringOfIntegersEquiv.symm
  have hp3_int : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hp5_int : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have prime_map : ∀ {k : ℤ}, Prime k → Prime (e k) := fun {k} hk ↦
    ⟨fun h0 ↦ hk.ne_zero (e.injective (h0.trans (map_zero e).symm)),
      fun hu ↦ hk.not_isUnit (by simpa using hu.map e.symm),
      fun a b hab ↦ by
        obtain ⟨q, hq⟩ := hab
        have hdiv : k ∣ e.symm a * e.symm b :=
          ⟨e.symm q, by
            have h := congrArg e.symm hq
            simpa only [map_mul, RingEquiv.symm_apply_apply] using h⟩
        rcases hk.dvd_or_dvd hdiv with ⟨c, hc⟩ | ⟨c, hc⟩
        · exact Or.inl ⟨e c, by
            have h := congrArg e hc
            simpa only [map_mul, RingEquiv.apply_symm_apply] using h⟩
        · exact Or.inr ⟨e c, by
            have h := congrArg e hc
            simpa only [map_mul, RingEquiv.apply_symm_apply] using h⟩⟩
  have hp3 : Prime (3 : 𝓞 ℚ) := by
    have hmap := prime_map hp3_int
    rwa [map_ofNat] at hmap
  have hp5 : Prime (5 : 𝓞 ℚ) := by
    have hmap := prime_map hp5_int
    rwa [map_ofNat] at hmap
  let v₃ : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨Ideal.span {(3 : 𝓞 ℚ)}, (Ideal.span_singleton_prime hp3.ne_zero).mpr hp3,
      mt Ideal.span_singleton_eq_bot.mp hp3.ne_zero⟩
  let v₅ : HeightOneSpectrum (𝓞 ℚ) :=
    ⟨Ideal.span {(5 : 𝓞 ℚ)}, (Ideal.span_singleton_prime hp5.ne_zero).mpr hp5,
      mt Ideal.span_singleton_eq_bot.mp hp5.ne_zero⟩
  have hne : v₃ ≠ v₅ := by
    intro heq
    have h3_in_5 : (3 : 𝓞 ℚ) ∈ v₅.asIdeal := by
      rw [← heq]
      exact Ideal.subset_span (Set.mem_singleton _)
    have h5_dvd_3 : (5 : 𝓞 ℚ) ∣ (3 : 𝓞 ℚ) := Ideal.mem_span_singleton.mp h3_in_5
    have h5_dvd_3_int : (5 : ℤ) ∣ (3 : ℤ) := by
      obtain ⟨q, hq⟩ := h5_dvd_3
      refine ⟨e.symm q, ?_⟩
      have h := congrArg e.symm hq
      rwa [map_mul, map_ofNat, map_ofNat] at h
    omega
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := {v₃, v₅}
  have hS3 : ∀ v : HeightOneSpectrum (𝓞 ℚ), v ∉ S → (3 : 𝓞 ℚ) ∉ v.asIdeal := by
    intro v hv hmem
    have hle : v₃.asIdeal ≤ v.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have hmax : v₃.asIdeal.IsMaximal := v₃.isMaximal
    have heq : v₃ = v := HeightOneSpectrum.ext (hmax.eq_of_le v.isPrime.ne_top hle)
    exact hv (heq ▸ Finset.mem_insert_self v₃ {v₅})
  have hcard : 2 ≤ S.card := by
    rw [Finset.card_pair hne]
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hnt : Nontrivial (sBrauerTorsion ℚ S 3) := nontrivial_sBrauer_two_places ℚ 3 hcard
  obtain ⟨L, hL, hsplit⟩ :=
    exists_mem_unramifiedSepSet_forall_brBaseChange_eq_zero ℚ 3 (by decide) S hS3 1
  have h31 : (3 ^ 1 : ℕ) = 3 := pow_one 3
  rw [h31] at hsplit
  exact ⟨S, hS3, hnt, L, hL, hsplit⟩

end NonVacuity

end PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerVanish
