module

public import PaperLib.RingTheory.FormalGroup.Verschiebung
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.RingTheory.FormalGroup.Hazewinkel.Integral

import TauCeti.RingTheory.FormalGroup.Height.Classification
import TauCeti.RingTheory.FormalGroup.Logarithm.Naturality

/-!
# Honda Formal Group Models and Integral Height Realization

This module constructs Honda's canonical height-`h` commutative formal group laws over `ℤ` and
arbitrary commutative rings by specializing Hazewinkel's universal integral `p`-typical polynomial
law at the single parameter `v_h = 1` (`v_k = 0` for `k ≠ h`), derives their rational logarithm
and functional equation, computes their exact integral `p`-series coefficients up to degree
`p ^ h`, and establishes integral realization of every finite height `h ≥ 1`, Lazard
classification by Honda models over separably closed fields, and the step profile of Landweber
height ideals over arbitrary commutative rings:

1. **Definition, commutativity, and base change (`FormalGroup.hondaParam`,
   `FormalGroup.hondaFormalGroup`)**: parameter sequence `hondaParam h R` (`1` at `h`, `0` away
   from `h`), specialization `hondaFormalGroup p h R`, commutativity instance
   `FormalGroup.instIsCommHondaFormalGroup`, functoriality `FormalGroup.map_hondaFormalGroup` along
   arbitrary ring homomorphisms `ψ : R →+* S`, and integral descent presentation
   `FormalGroup.hondaFormalGroup_eq_map_intCast`.
2. **Rational logarithm, Honda functional equation, and exact integral `p`-series
   (`FormalGroup.hazewinkelLogCoeff_hondaParam`,
   `FormalGroup.log_hondaFormalGroup_sub_inv_smul_expand`,
   `FormalGroup.coeff_nsmulSeries_hondaFormalGroup_eq_zero`,
   `FormalGroup.coeff_pow_nsmulSeries_hondaFormalGroup`)**: closed-form Hazewinkel logarithm
   coefficients `p ^ (-(n / h))` when `h ∣ n` (and `0` otherwise), formal logarithm expansion
   `∑_{k ≥ 0} p ^ (-k) X ^ (p ^ (k * h))`, functional equation
   `log(X) - p⁻¹ • log(X ^ (p ^ h)) = X`, and exact integral `p`-series coefficients `[X ^ 1] = p`,
   `[X ^ m] = 0` (`2 ≤ m < p ^ h`), and `[X ^ (p ^ h)] = 1 - p ^ (p ^ h - 1)` over arbitrary
   commutative rings `R`.
3. **Hasse invariant, ordinariness, height realization, Lazard classification, and height ideals
   (`FormalGroup.hasseInvariant_hondaFormalGroup`, `FormalGroup.isOrdinary_hondaFormalGroup_iff`,
   `FormalGroup.height_hondaFormalGroup`, `FormalGroup.exists_formalGroup_int_height_map_eq`,
   `FormalGroup.nonempty_formalGroupIso_hondaFormalGroup_iff`,
   `FormalGroup.heightIdeal_hondaFormalGroup`)**: Hasse invariant `1` at `h = 1` and `0` for
   `h > 1` in characteristic `p`, characterization of `p`-ordinariness over nontrivial
   characteristic-`p` rings by `h = 1`, exact height `h` over characteristic-`p` fields (realizing
   every finite height `h ≥ 1` by reduction from `ℤ`), isomorphism classification against
   `hondaFormalGroup p h K` over separably closed fields, and the exact height-ideal step filtration
   `I_0 = ⊥`, `I_n = (p)` (`1 ≤ n ≤ h`), and `I_n = ⊤` (`n > h`) over arbitrary commutative rings.

## Main declarations

* `FormalGroup.hondaParam`: single-generator Hazewinkel parameter `k ↦ if k = h then 1 else 0`.
* `FormalGroup.hondaFormalGroup`: Honda's formal group law `F_{p, h, R}` over a commutative ring
  `R`.
* `FormalGroup.map_hondaFormalGroup`, `FormalGroup.hondaFormalGroup_eq_map_intCast`: functorial
  base change and canonical extension from `ℤ`.
* `FormalGroup.hazewinkelLogCoeff_hondaParam`, `FormalGroup.coeff_log_hondaFormalGroup_pow_mul`,
  `FormalGroup.coeff_log_hondaFormalGroup_eq_zero`, `FormalGroup.coeff_log_hondaFormalGroup`,
  `FormalGroup.log_hondaFormalGroup_sub_inv_smul_expand`: rational logarithm coefficients and
  Honda's functional equation over `ℚ`-algebras.
* `FormalGroup.coeff_one_nsmulSeries_hondaFormalGroup`,
  `FormalGroup.coeff_nsmulSeries_hondaFormalGroup_eq_zero`,
  `FormalGroup.coeff_pow_nsmulSeries_hondaFormalGroup`: exact integral `p`-series coefficients up
  to degree `p ^ h` over any commutative ring.
* `FormalGroup.hasseInvariant_hondaFormalGroup`, `FormalGroup.instIsOrdinaryHondaFormalGroupOne`,
  `FormalGroup.not_isOrdinary_hondaFormalGroup_of_one_lt`,
  `FormalGroup.isOrdinary_hondaFormalGroup_iff`: Hasse invariant and `p`-ordinariness in
  characteristic `p`.
* `FormalGroup.height_hondaFormalGroup`, `FormalGroup.exists_formalGroup_int_height_map_eq`,
  `FormalGroup.nonempty_formalGroupIso_hondaFormalGroup_iff`: exact height realization from `ℤ` and
  classification over separably closed fields of characteristic `p`.
* `FormalGroup.heightIdeal_hondaFormalGroup_of_le`,
  `FormalGroup.heightIdeal_hondaFormalGroup_of_lt`, `FormalGroup.heightIdeal_hondaFormalGroup`:
  step profile of Landweber height ideals over arbitrary commutative rings.
-/

@[expose] public section

namespace FormalGroup

/-! ### Honda parameter sequence, formal group law, and functorial base change -/

section Definition

/-- The Honda parameter sequence `v^{(h)} : ℕ+ → R` taking value `1` at `k = h` and `0` for
`k ≠ h`. -/
def hondaParam (h : ℕ+) (R : Type*) [CommRing R] : ℕ+ → R :=
  fun k ↦ if k = h then 1 else 0

/-- Explicit formula for `FormalGroup.hondaParam`. -/
@[simp, grind =]
theorem hondaParam_apply (h : ℕ+) (R : Type*) [CommRing R] (k : ℕ+) :
    hondaParam h R k = if k = h then 1 else 0 :=
  rfl

/-- Honda's canonical height-`h` formal group law `F_{p, h, R}` over a commutative ring `R`,
defined as the specialization of Hazewinkel's universal integral `p`-typical formal group law at
`FormalGroup.hondaParam h R`. -/
noncomputable def hondaFormalGroup (p : ℕ) [Fact p.Prime] (h : ℕ+) (R : Type*) [CommRing R] :
    FormalGroup R :=
  TauCeti.hazewinkelIntegralFormalGroup p (hondaParam h R)

/-- Explicit definition of `FormalGroup.hondaFormalGroup` via
`TauCeti.hazewinkelIntegralFormalGroup`. -/
theorem hondaFormalGroup_def (p : ℕ) [Fact p.Prime] (h : ℕ+) (R : Type*) [CommRing R] :
    hondaFormalGroup p h R = TauCeti.hazewinkelIntegralFormalGroup p (hondaParam h R) :=
  rfl

/-- Honda's formal group law `hondaFormalGroup p h R` is commutative over every commutative ring
`R`. -/
instance instIsCommHondaFormalGroup (p : ℕ) [Fact p.Prime] (h : ℕ+) (R : Type*) [CommRing R] :
    (hondaFormalGroup p h R).IsComm := by
  rw [hondaFormalGroup_def]
  infer_instance

/-- Base change of `hondaFormalGroup p h R` along any ring homomorphism `ψ : R →+* S` is
`hondaFormalGroup p h S`. -/
@[simp, grind =]
theorem map_hondaFormalGroup {R S : Type*} [CommRing R] [CommRing S] (p : ℕ) [Fact p.Prime]
    (h : ℕ+) (ψ : R →+* S) :
    (hondaFormalGroup p h R).map ψ = hondaFormalGroup p h S := by
  rw [hondaFormalGroup_def, hondaFormalGroup_def, TauCeti.map_hazewinkelIntegralFormalGroup]
  congr 1
  funext k
  by_cases hk : k = h <;> simp [hk]

/-- Over any commutative ring `R`, `hondaFormalGroup p h R` is obtained from the universal integral
model `hondaFormalGroup p h ℤ` by base change along `Int.castRingHom R`. -/
theorem hondaFormalGroup_eq_map_intCast (p : ℕ) [Fact p.Prime] (h : ℕ+) (R : Type*)
    [CommRing R] :
    hondaFormalGroup p h R = (hondaFormalGroup p h ℤ).map (Int.castRingHom R) :=
  (map_hondaFormalGroup p h (Int.castRingHom R)).symm

end Definition

/-! ### Rational logarithm and Honda's functional equation -/

section RationalLog

variable {K : Type*} [CommRing K] [Algebra ℚ K] (p : ℕ) [Fact p.Prime] (h : ℕ+)

/-- Over any commutative `ℚ`-algebra `K`, Hazewinkel's `n`-th logarithm coefficient for
`hondaParam h K` equals `algebraMap ℚ K ((p : ℚ)⁻¹ ^ (n / h))` when `h ∣ n` and `0` otherwise. -/
theorem hazewinkelLogCoeff_hondaParam (n : ℕ) :
    TauCeti.hazewinkelLogCoeff p (hondaParam h K) n =
      if (h : ℕ) ∣ n then algebraMap ℚ K ((p : ℚ)⁻¹ ^ (n / (h : ℕ))) else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp
    · rw [TauCeti.hazewinkelLogCoeff_succ]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          TauCeti.hazewinkelLogCoeff p (hondaParam h K) i *
            hondaParam h K (n - i).succPNat ^ p ^ i =
          if n + 1 - i = (h : ℕ) then TauCeti.hazewinkelLogCoeff p (hondaParam h K) i else 0 := by
        intro i hi
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsucc : ((n - i).succPNat : ℕ) = n + 1 - i := by
          simp [Nat.succPNat_coe]
          omega
        have hk : ((n - i).succPNat = h) ↔ (n + 1 - i = (h : ℕ)) := by
          rw [← PNat.coe_inj, hsucc]
        rw [hondaParam_apply]
        simp only [hk]
        split_ifs with heq
        · rw [one_pow, mul_one]
        · rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), mul_zero]
      rw [Finset.sum_congr rfl hterm]
      by_cases hle : (h : ℕ) ≤ n + 1
      · have hmem : n + 1 - (h : ℕ) ∈ Finset.range (n + 1) := by
          rw [Finset.mem_range]
          have := h.pos
          omega
        rw [Finset.sum_eq_single (n + 1 - (h : ℕ))]
        · have hsub : n + 1 - (n + 1 - (h : ℕ)) = (h : ℕ) := by omega
          rw [ite_eq_left hsub, ih (n + 1 - (h : ℕ)) (by have := h.pos; omega)]
          have hdvd_iff : ((h : ℕ) ∣ n + 1 - (h : ℕ)) ↔ ((h : ℕ) ∣ n + 1) :=
            Nat.dvd_sub_iff_left hle dvd_rfl
          simp only [hdvd_iff]
          split_ifs with hdvd
          · obtain ⟨k, hk⟩ := hdvd
            have hk_pos : 1 ≤ k := by
              rcases k with _ | k <;> omega
            have hdiv1 : (n + 1) / (h : ℕ) = k := by
              rw [hk, Nat.mul_div_cancel_left _ h.pos]
            have hdiv2 : (n + 1 - (h : ℕ)) / (h : ℕ) = k - 1 := by
              have : n + 1 - (h : ℕ) = (h : ℕ) * (k - 1) := by
                rw [Nat.mul_sub_one, ← hk]
              rw [this, Nat.mul_div_cancel_left _ h.pos]
            rw [hdiv1, hdiv2, Algebra.smul_def, ← map_mul, ← pow_succ', Nat.sub_add_cancel hk_pos]
          · exact smul_zero _
        · intro j hj hjne
          have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact ite_eq_right (by omega : n + 1 - j ≠ (h : ℕ))
        · intro hnot
          exact (hnot hmem).elim
      · have hndvd : ¬ ((h : ℕ) ∣ n + 1) :=
          fun hdvd ↦ hle (Nat.le_of_dvd (Nat.succ_pos n) hdvd)
        rw [ite_eq_right hndvd, Finset.sum_eq_zero, smul_zero]
        intro i _
        exact ite_eq_right (by omega : n + 1 - i ≠ (h : ℕ))

/-- Over any commutative `ℚ`-algebra `K`, the formal logarithm of `hondaFormalGroup p h K` equals
Hazewinkel's logarithm attached to `hondaParam h K`. -/
theorem log_hondaFormalGroup :
    (hondaFormalGroup p h K).log = (TauCeti.hazewinkelLog p (hondaParam h K)).toPowerSeries := by
  rw [hondaFormalGroup_def, TauCeti.hazewinkelIntegralFormalGroup_eq_hazewinkelFormalGroup,
    TauCeti.log_hazewinkelFormalGroup]

/-- For every `k : ℕ`, the degree-`p ^ (k * h)` coefficient of `(hondaFormalGroup p h K).log` is
`algebraMap ℚ K ((p : ℚ)⁻¹ ^ k)`. -/
@[simp, grind =]
theorem coeff_log_hondaFormalGroup_pow_mul (k : ℕ) :
    PowerSeries.coeff (p ^ (k * (h : ℕ))) (hondaFormalGroup p h K).log =
      algebraMap ℚ K ((p : ℚ)⁻¹ ^ k) := by
  rw [log_hondaFormalGroup, TauCeti.coeff_hazewinkelLog_pow _ (Fact.out : p.Prime).one_lt,
    hazewinkelLogCoeff_hondaParam, ite_eq_left (dvd_mul_left (h : ℕ) k),
    Nat.mul_div_cancel _ h.pos]

/-- Every coefficient of `(hondaFormalGroup p h K).log` in a degree `m` outside
`{p ^ (k * h) | k : ℕ}` vanishes. -/
theorem coeff_log_hondaFormalGroup_eq_zero {m : ℕ} (hm : ∀ k : ℕ, p ^ (k * (h : ℕ)) ≠ m) :
    PowerSeries.coeff m (hondaFormalGroup p h K).log = 0 := by
  rw [log_hondaFormalGroup]
  by_cases hp : ∃ n : ℕ, p ^ n = m
  · obtain ⟨n, rfl⟩ := hp
    rw [TauCeti.coeff_hazewinkelLog_pow _ (Fact.out : p.Prime).one_lt,
      hazewinkelLogCoeff_hondaParam]
    refine ite_eq_right fun hdvd ↦ ?_
    obtain ⟨k, rfl⟩ := hdvd
    exact hm k (by rw [mul_comm])
  · push Not at hp
    exact TauCeti.coeff_hazewinkelLog_eq_zero _ hp

/-- Explicit all-degree coefficient formula for `(hondaFormalGroup p h K).log`. -/
theorem coeff_log_hondaFormalGroup (m : ℕ) :
    PowerSeries.coeff m (hondaFormalGroup p h K).log =
      if p ^ Nat.log p m = m ∧ (h : ℕ) ∣ Nat.log p m then
        algebraMap ℚ K ((p : ℚ)⁻¹ ^ (Nat.log p m / (h : ℕ)))
      else 0 := by
  by_cases hp : p ^ Nat.log p m = m
  · conv_lhs => rw [← hp]
    rw [log_hondaFormalGroup, TauCeti.coeff_hazewinkelLog_pow _ (Fact.out : p.Prime).one_lt,
      hazewinkelLogCoeff_hondaParam]
    simp [hp]
  · have hm : ∀ n : ℕ, p ^ n ≠ m := by
      rintro n rfl
      exact hp (by rw [Nat.log_pow (Fact.out : p.Prime).one_lt])
    rw [log_hondaFormalGroup, TauCeti.coeff_hazewinkelLog_eq_zero _ hm]
    simp [hp]

/-- **Honda's functional equation**: over any commutative `ℚ`-algebra `K`, the formal logarithm `L`
of `hondaFormalGroup p h K` satisfies `L(X) - p⁻¹ • L(X ^ (p ^ h)) = X`. -/
theorem log_hondaFormalGroup_sub_inv_smul_expand :
    (hondaFormalGroup p h K).log -
      (p : ℚ)⁻¹ • PowerSeries.expand (p ^ (h : ℕ))
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) (hondaFormalGroup p h K).log =
      PowerSeries.X := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hph0 : p ^ (h : ℕ) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  ext m
  rw [map_sub, PowerSeries.coeff_smul]
  by_cases hm : ∃ k : ℕ, p ^ (k * (h : ℕ)) = m
  · obtain ⟨k, rfl⟩ := hm
    rcases k with _ | k
    · simp only [zero_mul, pow_zero, coeff_one_log, PowerSeries.coeff_X, ↓reduceIte]
      have hndvd : ¬ (p ^ (h : ℕ) ∣ 1) := by
        rw [Nat.dvd_one]
        exact (Nat.one_lt_pow h.ne_zero hp1).ne'
      rw [PowerSeries.coeff_expand_of_not_dvd _ hph0 _ hndvd, smul_zero, sub_zero]
    · have hexp : p ^ ((k + 1) * (h : ℕ)) = p ^ (h : ℕ) * p ^ (k * (h : ℕ)) := by
        rw [add_mul, one_mul, add_comm, pow_add]
      have hne1 : p ^ ((k + 1) * (h : ℕ)) ≠ 1 :=
        (Nat.one_lt_pow (mul_ne_zero (Nat.succ_ne_zero k) h.ne_zero) hp1).ne'
      rw [coeff_log_hondaFormalGroup_pow_mul, PowerSeries.coeff_X, ite_eq_right hne1, hexp,
        PowerSeries.coeff_expand_mul, coeff_log_hondaFormalGroup_pow_mul, Algebra.smul_def,
        ← map_mul, ← pow_succ', sub_self]
  · push Not at hm
    have hm1 : m ≠ 1 := by
      rintro rfl
      exact hm 0 (by simp)
    rw [coeff_log_hondaFormalGroup_eq_zero p h hm, PowerSeries.coeff_X, ite_eq_right hm1]
    by_cases hdvd : p ^ (h : ℕ) ∣ m
    · obtain ⟨r, rfl⟩ := hdvd
      rw [PowerSeries.coeff_expand_mul, coeff_log_hondaFormalGroup_eq_zero p h, smul_zero, sub_zero]
      rintro k rfl
      exact hm (k + 1) (by rw [add_mul, one_mul, add_comm, pow_add])
    · rw [PowerSeries.coeff_expand_of_not_dvd _ hph0 _ hdvd, smul_zero, sub_zero]

end RationalLog

/-! ### Exact integral `p`-series coefficients up to degree `p ^ h` -/

section IntegralNSMul

private theorem coeff_nsmulSeries_hondaFormalGroup_rat (p : ℕ) [Fact p.Prime] (h : ℕ+) :
    (∀ m : ℕ, 2 ≤ m → m < p ^ (h : ℕ) →
      PowerSeries.coeff m ((hondaFormalGroup p h ℚ).nsmulSeries p) = 0) ∧
    PowerSeries.coeff (p ^ (h : ℕ)) ((hondaFormalGroup p h ℚ).nsmulSeries p) =
      1 - (p : ℚ) ^ (p ^ (h : ℕ) - 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : 1 < p := hp.one_lt
  set F := hondaFormalGroup p h ℚ
  set S := F.nsmulSeries p
  have hS0 : S.constantCoeff = 0 := F.constantCoeff_nsmulSeries p
  have hS1 : PowerSeries.coeff 1 S = (p : ℚ) := F.coeff_one_nsmulSeries p
  obtain ⟨U, hSU⟩ := PowerSeries.X_dvd_iff.mpr hS0
  have hU0 : U.constantCoeff = (p : ℚ) := by
    have hc1 := congrArg (PowerSeries.coeff 1) hSU
    rw [hS1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc1
    exact hc1.symm
  have hLHS : ∀ m : ℕ, 1 ≤ m → m ≤ p ^ (h : ℕ) →
      PowerSeries.coeff m (PowerSeries.subst S F.log) =
        PowerSeries.coeff m S +
          if m = p ^ (h : ℕ) then (p : ℚ) ^ (p ^ (h : ℕ) - 1) else 0 := by
    intro m hm1 hmle
    rw [PowerSeries.coeff_subst_eq_sum_range F.log hS0 m]
    have hsplit : Finset.range (m + 1) = insert 1 (Finset.range (m + 1) \ {1}) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      omega
    rw [hsplit, Finset.sum_insert (by simp), pow_one, coeff_one_log, one_smul]
    congr 1
    by_cases hmeq : m = p ^ (h : ℕ)
    · subst hmeq
      rw [ite_eq_left rfl]
      have hmem : p ^ (h : ℕ) ∈ Finset.range (p ^ (h : ℕ) + 1) \ {1} := by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
        exact ⟨Nat.lt_succ_self _, (Nat.one_lt_pow h.ne_zero hp1).ne'⟩
      rw [Finset.sum_eq_single (p ^ (h : ℕ))]
      · have hlog_ph : PowerSeries.coeff (p ^ (h : ℕ)) F.log = (p : ℚ)⁻¹ := by
          simpa [F] using coeff_log_hondaFormalGroup_pow_mul (K := ℚ) p h 1
        have hSpow : PowerSeries.coeff (p ^ (h : ℕ)) (S ^ p ^ (h : ℕ)) =
            (p : ℚ) ^ p ^ (h : ℕ) := by
          rw [hSU, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
            PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hU0]
        have hph_ge1 : 1 ≤ p ^ (h : ℕ) := Nat.one_le_pow _ _ hp.pos
        rw [hlog_ph, hSpow, smul_eq_mul]
        conv_lhs => rw [← Nat.sub_add_cancel hph_ge1, pow_succ', ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero), one_mul]
      · intro j hj hjne
        have hj_le : j ≤ p ^ (h : ℕ) := by
          simp only [Finset.mem_sdiff, Finset.mem_range] at hj
          omega
        have hj_ne1 : j ≠ 1 := by
          simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
          exact hj.2
        have hlog0 : PowerSeries.coeff j F.log = 0 := by
          apply coeff_log_hondaFormalGroup_eq_zero p h
          rintro (_ | _ | k) rfl
          · exact hj_ne1 (by simp)
          · exact hjne (by simp)
          · have hgt : p ^ (h : ℕ) < p ^ ((k + 2) * (h : ℕ)) :=
              Nat.pow_lt_pow_right hp1 (by have := h.pos; nlinarith)
            exact (not_le_of_gt hgt hj_le).elim
        rw [hlog0, zero_smul]
      · intro hnot
        exact (hnot hmem).elim
    · rw [ite_eq_right hmeq]
      apply Finset.sum_eq_zero
      intro j hj
      have hj_lt : j < p ^ (h : ℕ) := by
        simp only [Finset.mem_sdiff, Finset.mem_range] at hj
        omega
      have hj_ne1 : j ≠ 1 := by
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
        exact hj.2
      have hlog0 : PowerSeries.coeff j F.log = 0 := by
        apply coeff_log_hondaFormalGroup_eq_zero p h
        rintro (_ | k) rfl
        · exact hj_ne1 (by simp)
        · have hge : p ^ (h : ℕ) ≤ p ^ ((k + 1) * (h : ℕ)) :=
            Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
          exact (not_lt_of_ge hge hj_lt).elim
      rw [hlog0, zero_smul]
  have hlin : PowerSeries.subst S F.log = p • F.log := F.subst_nsmulSeries_log p
  refine ⟨?_, ?_⟩
  · intro m hm2 hmlt
    have heq := congrArg (PowerSeries.coeff m) hlin
    rw [hLHS m (by omega) hmlt.le, ite_eq_right hmlt.ne, _root_.add_zero, map_nsmul] at heq
    have hlog0 : PowerSeries.coeff m F.log = 0 := by
      apply coeff_log_hondaFormalGroup_eq_zero p h
      rintro (_ | k) rfl
      · simp at hm2
      · have hge : p ^ (h : ℕ) ≤ p ^ ((k + 1) * (h : ℕ)) :=
          Nat.pow_le_pow_right hp.pos (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
        exact (not_lt_of_ge hge hmlt).elim
    rw [heq, hlog0, nsmul_zero]
  · have heq := congrArg (PowerSeries.coeff (p ^ (h : ℕ))) hlin
    have hph_ge1 : 1 ≤ p ^ (h : ℕ) := Nat.one_le_pow _ _ hp.pos
    have hlog_ph : PowerSeries.coeff (p ^ (h : ℕ)) F.log = (p : ℚ)⁻¹ := by
      simpa [F] using coeff_log_hondaFormalGroup_pow_mul (K := ℚ) p h 1
    rw [hLHS (p ^ (h : ℕ)) hph_ge1 le_rfl, ite_eq_left rfl, map_nsmul, hlog_ph,
      nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)] at heq
    linarith

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] (h : ℕ+)

/-- Over any commutative ring `R`, the linear coefficient of the `p`-series of
`hondaFormalGroup p h R` is `(p : R)`. -/
theorem coeff_one_nsmulSeries_hondaFormalGroup :
    PowerSeries.coeff 1 ((hondaFormalGroup p h R).nsmulSeries p) = (p : R) :=
  (hondaFormalGroup p h R).coeff_one_nsmulSeries p

/-- Over any commutative ring `R`, all coefficients of `(hondaFormalGroup p h R).nsmulSeries p` in
degrees `2 ≤ m < p ^ h` vanish. -/
theorem coeff_nsmulSeries_hondaFormalGroup_eq_zero {m : ℕ} (hm₁ : 2 ≤ m)
    (hm₂ : m < p ^ (h : ℕ)) :
    PowerSeries.coeff m ((hondaFormalGroup p h R).nsmulSeries p) = 0 := by
  have hint : PowerSeries.coeff m ((hondaFormalGroup p h ℤ).nsmulSeries p) = 0 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := (hondaFormalGroup p h ℤ).coeff_nsmulSeries_map (Int.castRingHom ℚ) p m
    rw [map_hondaFormalGroup, Int.coe_castRingHom] at hmap
    exact hmap.symm.trans ((coeff_nsmulSeries_hondaFormalGroup_rat p h).1 m hm₁ hm₂ |>.trans
      Int.cast_zero.symm)
  rw [hondaFormalGroup_eq_map_intCast p h R, coeff_nsmulSeries_map, hint, map_zero]

/-- Over any commutative ring `R`, the degree-`p ^ h` coefficient of
`(hondaFormalGroup p h R).nsmulSeries p` equals `1 - (p : R) ^ (p ^ h - 1)`. -/
@[simp]
theorem coeff_pow_nsmulSeries_hondaFormalGroup :
    PowerSeries.coeff (p ^ (h : ℕ)) ((hondaFormalGroup p h R).nsmulSeries p) =
      1 - (p : R) ^ (p ^ (h : ℕ) - 1) := by
  have hint : PowerSeries.coeff (p ^ (h : ℕ)) ((hondaFormalGroup p h ℤ).nsmulSeries p) =
      1 - (p : ℤ) ^ (p ^ (h : ℕ) - 1) := by
    apply Int.cast_injective (α := ℚ)
    have hmap := (hondaFormalGroup p h ℤ).coeff_nsmulSeries_map (Int.castRingHom ℚ) p (p ^ (h : ℕ))
    rw [map_hondaFormalGroup, Int.coe_castRingHom] at hmap
    push_cast
    exact hmap.symm.trans (coeff_nsmulSeries_hondaFormalGroup_rat p h).2
  rw [hondaFormalGroup_eq_map_intCast p h R, coeff_nsmulSeries_map, hint, map_sub, map_one,
    map_pow, map_natCast]

end IntegralNSMul

/-! ### Hasse invariant, ordinariness, height realization, classification, and height ideals -/

section HeightProfile

section CharP

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (h : ℕ+)

/-- Over any commutative ring `R` of prime characteristic `p`, the Hasse invariant of
`hondaFormalGroup p h R` at `p` is `1` when `h = 1` and `0` when `h ≠ 1`. -/
@[simp, grind =]
theorem hasseInvariant_hondaFormalGroup :
    (hondaFormalGroup p h R).hasseInvariant p = if h = 1 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  rw [hasseInvariant_def]
  by_cases hh : h = 1
  · subst hh
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    simpa [CharP.cast_eq_zero R p, zero_pow (by omega : p - 1 ≠ 0)] using
      coeff_pow_nsmulSeries_hondaFormalGroup (R := R) p 1
  · rw [ite_eq_right hh]
    have h1lt : 1 < (h : ℕ) := by
      have := h.pos
      have : (h : ℕ) ≠ 1 := fun hc ↦ hh (PNat.eq hc)
      omega
    exact coeff_nsmulSeries_hondaFormalGroup_eq_zero p h hp.two_le
      (by simpa using Nat.pow_lt_pow_right hp.one_lt h1lt)

/-- Over any commutative ring `R` of prime characteristic `p`, `hondaFormalGroup p 1 R` is
`p`-ordinary. -/
instance instIsOrdinaryHondaFormalGroupOne : (hondaFormalGroup p 1 R).IsOrdinary p :=
  ⟨by simp⟩

/-- Over any nontrivial commutative ring `R` of prime characteristic `p`, `hondaFormalGroup p h R`
is not `p`-ordinary whenever `1 < h`. -/
theorem not_isOrdinary_hondaFormalGroup_of_one_lt [Nontrivial R] {h : ℕ+} (hh : 1 < h) :
    ¬ (hondaFormalGroup p h R).IsOrdinary p := by
  simp [hh.ne']

/-- Over any nontrivial commutative ring `R` of prime characteristic `p`, `hondaFormalGroup p h R`
is `p`-ordinary if and only if `h = 1`. -/
theorem isOrdinary_hondaFormalGroup_iff [Nontrivial R] :
    (hondaFormalGroup p h R).IsOrdinary p ↔ h = 1 := by
  rw [isOrdinary_iff, hasseInvariant_hondaFormalGroup]
  split_ifs with hh <;> simp [hh]

end CharP

section Field

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (h : ℕ+)

/-- Over any field `K` of prime characteristic `p`, `hondaFormalGroup p h K` has height `(h : ℕ)` at
`p`. -/
@[simp, grind =]
theorem height_hondaFormalGroup : (hondaFormalGroup p h K).height p = (h : ℕ) := by
  have hp : p.Prime := Fact.out
  rw [height_eq_natCast_iff, PowerSeries.order_eq_nat]
  refine ⟨?_, ?_⟩
  · have hge1 : 1 ≤ p ^ (h : ℕ) - 1 := by
      have : 2 ≤ p ^ (h : ℕ) :=
        hp.two_le.trans (Nat.le_self_pow h.ne_zero p)
      omega
    rw [coeff_pow_nsmulSeries_hondaFormalGroup, CharP.cast_eq_zero K p,
      zero_pow (by omega : p ^ (h : ℕ) - 1 ≠ 0), sub_zero]
    exact one_ne_zero
  · intro m hm
    rcases m with _ | _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (hondaFormalGroup p h K).constantCoeff_nsmulSeries p
    · rw [coeff_one_nsmulSeries_hondaFormalGroup, CharP.cast_eq_zero K p]
    · exact coeff_nsmulSeries_hondaFormalGroup_eq_zero p h (by omega) hm

end Field

/-- **Integral realization of finite heights**: for every field `K` of prime characteristic `p` and
every integer `h ≥ 1`, there exists a commutative formal group law over `ℤ` whose base change to `K`
has height `h` at `p`. -/
theorem exists_formalGroup_int_height_map_eq (K : Type*) [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {h : ℕ} (hh : 1 ≤ h) :
    ∃ F : FormalGroup ℤ, F.IsComm ∧ (F.map (Int.castRingHom K)).height p = h := by
  let hP : ℕ+ := ⟨h, hh⟩
  refine ⟨hondaFormalGroup p hP ℤ, inferInstance, ?_⟩
  rw [map_hondaFormalGroup, height_hondaFormalGroup]
  rfl

section SepClosed

variable {K : Type*} [Field K] [IsSepClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
  (F : FormalGroup K) [F.IsComm] (h : ℕ+)

/-- Over a separably closed field `K` of prime characteristic `p`, a commutative formal group law
`F` is isomorphic to `hondaFormalGroup p h K` if and only if `F.height p = (h : ℕ)`. -/
theorem nonempty_formalGroupIso_hondaFormalGroup_iff :
    Nonempty (TauCeti.FormalGroupIso F (hondaFormalGroup p h K)) ↔ F.height p = (h : ℕ) := by
  rw [← height_eq_height_iff_nonempty_formalGroupIso F (hondaFormalGroup p h K),
    height_hondaFormalGroup]

end SepClosed

section HeightIdeals

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] (h : ℕ+)

/-- Over any commutative ring `R`, for `1 ≤ n ≤ h`, the `n`-th Landweber height ideal of
`hondaFormalGroup p h R` at `p` is `Ideal.span {(p : R)}`. -/
theorem heightIdeal_hondaFormalGroup_of_le {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ (h : ℕ)) :
    (hondaFormalGroup p h R).heightIdeal p n = Ideal.span {(p : R)} := by
  have hp : p.Prime := Fact.out
  refine le_antisymm ?_ ?_
  · rw [heightIdeal_le_iff]
    intro k hk
    have hk_lt_ph : k < p ^ (h : ℕ) := hk.trans_le (Nat.pow_le_pow_right hp.pos hn₂)
    rcases k with _ | _ | k
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        (hondaFormalGroup p h R).constantCoeff_nsmulSeries p]
      exact Ideal.zero_mem _
    · rw [coeff_one_nsmulSeries_hondaFormalGroup]
      exact Ideal.mem_span_singleton_self _
    · rw [coeff_nsmulSeries_hondaFormalGroup_eq_zero p h (by omega) hk_lt_ph]
      exact Ideal.zero_mem _
  · rw [← (hondaFormalGroup p h R).heightIdeal_one hp]
    exact (hondaFormalGroup p h R).heightIdeal_mono hn₁

/-- Over any commutative ring `R`, for `n > h`, the `n`-th Landweber height ideal of
`hondaFormalGroup p h R` at `p` is the unit ideal `⊤`. -/
theorem heightIdeal_hondaFormalGroup_of_lt {n : ℕ} (hn : (h : ℕ) < n) :
    (hondaFormalGroup p h R).heightIdeal p n = ⊤ := by
  have hp : p.Prime := Fact.out
  rw [Ideal.eq_top_iff_one]
  set I := (hondaFormalGroup p h R).heightIdeal p n
  have hp_mem : (p : R) ∈ I := by
    have h1lt : 1 < p ^ n := Nat.one_lt_pow (by omega) hp.one_lt
    simpa only [coeff_one_nsmulSeries_hondaFormalGroup] using
      coeff_nsmulSeries_mem_heightIdeal (F := hondaFormalGroup p h R) h1lt
  have hpow_lt : p ^ (h : ℕ) < p ^ n := Nat.pow_lt_pow_right hp.one_lt hn
  have hph_mem : (1 : R) - (p : R) ^ (p ^ (h : ℕ) - 1) ∈ I := by
    simpa only [coeff_pow_nsmulSeries_hondaFormalGroup] using
      coeff_nsmulSeries_mem_heightIdeal (F := hondaFormalGroup p h R) hpow_lt
  have hge1 : 1 ≤ p ^ (h : ℕ) - 1 := by
    have : 2 ≤ p ^ (h : ℕ) := hp.two_le.trans (Nat.le_self_pow h.ne_zero p)
    omega
  have hppow_mem : (p : R) ^ (p ^ (h : ℕ) - 1) ∈ I := by
    rw [← Nat.sub_add_cancel hge1, pow_succ]
    exact I.mul_mem_left _ hp_mem
  simpa using I.add_mem hph_mem hppow_mem

/-- Complete step profile of the Landweber height ideals of `hondaFormalGroup p h R` over any
commutative ring `R`: `⊥` at `n = 0`, `Ideal.span {(p : R)}` for `1 ≤ n ≤ h`, and `⊤` for `n > h`.
-/
theorem heightIdeal_hondaFormalGroup (n : ℕ) :
    (hondaFormalGroup p h R).heightIdeal p n =
      if n = 0 then ⊥ else if n ≤ (h : ℕ) then Ideal.span {(p : R)} else ⊤ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne']
    split_ifs with hle
    · exact heightIdeal_hondaFormalGroup_of_le p h hn hle
    · exact heightIdeal_hondaFormalGroup_of_lt p h (not_le.mp hle)

end HeightIdeals

end HeightProfile

end FormalGroup
