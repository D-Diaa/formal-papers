/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.FormalGroup.Honda
public import Mathlib.RingTheory.PowerSeries.Order

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FormalGroup.Height.Classification
import TauCeti.RingTheory.PowerSeries.Order

/-!
# Honda Parameter Support, Logarithm Shift Recurrence, and Characteristic-`p` Order

Building on `PaperLib.RingTheory.FormalGroup.Honda`, this module develops the support, functorial
base-change, and Hazewinkel logarithm shift properties of `FormalGroup.hondaParam`, the additive
Frobenius-shift equation and geometric coefficient recurrence for the formal logarithm of
`FormalGroup.hondaFormalGroup`, and the characteristic-`p` vanishing and exact power-series order
`p ^ h` of the `[p]`-series `(FormalGroup.hondaFormalGroup p h R).nsmulSeries p`.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.FormalGroup.hondaParam_self`, `PaperLib.FormalGroup.hondaParam_of_ne`,
  `PaperLib.FormalGroup.map_hondaParam_apply`, `PaperLib.FormalGroup.comp_hondaParam`: support and
  ring-homomorphism invariance of `FormalGroup.hondaParam`.
* `PaperLib.FormalGroup.hazewinkelLogCoeff_hondaParam_mul`,
  `PaperLib.FormalGroup.hazewinkelLogCoeff_hondaParam_eq_zero_of_not_dvd`,
  `PaperLib.FormalGroup.hazewinkelLogCoeff_hondaParam_add`: closed-form evaluation at multiples of
  `h`, off-lattice vanishing, and `h`-shift recurrence for `TauCeti.hazewinkelLogCoeff`.
* `PaperLib.FormalGroup.log_hondaFormalGroup_eq_add_inv_smul_expand`,
  `PaperLib.FormalGroup.coeff_log_hondaFormalGroup_pow_succ_mul`: Frobenius-shift fixed-point
  equation `L(X) = X + p⁻¹ • L(X ^ (p ^ h))` and geometric coefficient recurrence for the formal
  logarithm of `FormalGroup.hondaFormalGroup`.
* `PaperLib.FormalGroup.coeff_one_nsmulSeries_hondaFormalGroup_charP`,
  `PaperLib.FormalGroup.coeff_nsmulSeries_hondaFormalGroup_eq_zero_of_lt_charP`,
  `PaperLib.FormalGroup.coeff_pow_nsmulSeries_hondaFormalGroup_charP`,
  `PaperLib.FormalGroup.order_nsmulSeries_hondaFormalGroup_charP`: characteristic-`p` vanishing
  below degree `p ^ h`, leading unit coefficient `1` at degree `p ^ h`, and exact power-series
  order `p ^ h` over any nontrivial commutative ring of characteristic `p`.

## References

* T. Honda, *On the theory of commutative formal groups*, Journal of the Mathematical Society of
  Japan 22(2) (1970), 213--246, doi:10.2969/jmsj/02220213.
* [M. Hazewinkel, *Formal Groups and Applications*][hazewinkel1978], Pure and Applied Mathematics
  78, Academic Press, 1978, ISBN 0-12-335150-2.

## Tags

formal group, Honda formal group, Hazewinkel logarithm, p-series, characteristic p, height
-/

public section

namespace PaperLib.FormalGroup

section HondaParam

/-- At index `h`, `FormalGroup.hondaParam h R` takes value `1`. -/
@[scoped grind =]
theorem hondaParam_self (h : ℕ+) (R : Type*) [CommRing R] :
    _root_.FormalGroup.hondaParam h R h = 1 := by
  simp [_root_.FormalGroup.hondaParam_apply]

/-- Away from index `h`, `FormalGroup.hondaParam h R` vanishes. -/
@[scoped grind =]
theorem hondaParam_of_ne {h k : ℕ+} (R : Type*) [CommRing R] (hk : k ≠ h) :
    _root_.FormalGroup.hondaParam h R k = 0 := by
  simp [_root_.FormalGroup.hondaParam_apply, hk]

/-- Pointwise base-change invariance of `FormalGroup.hondaParam`. -/
@[scoped grind =]
theorem map_hondaParam_apply {R S : Type*} [CommRing R] [CommRing S] (h : ℕ+) (φ : R →+* S)
    (k : ℕ+) :
    φ (_root_.FormalGroup.hondaParam h R k) = _root_.FormalGroup.hondaParam h S k := by
  by_cases hk : k = h <;> simp [_root_.FormalGroup.hondaParam_apply, hk]

/-- Functional base-change invariance `φ ∘ hondaParam h R = hondaParam h S`. -/
theorem comp_hondaParam {R S : Type*} [CommRing R] [CommRing S] (h : ℕ+) (φ : R →+* S) :
    (fun k ↦ φ (_root_.FormalGroup.hondaParam h R k)) = _root_.FormalGroup.hondaParam h S := by
  funext k
  exact map_hondaParam_apply h φ k

end HondaParam

section FrobeniusLog

/-- At multiples `k * h`, the Hazewinkel logarithm coefficient of `hondaParam h K` equals
`algebraMap ℚ K ((p : ℚ)⁻¹ ^ k)`. -/
@[scoped simp, scoped grind =]
theorem hazewinkelLogCoeff_hondaParam_mul {K : Type*} [CommRing K] [Algebra ℚ K]
    (p : ℕ) [Fact p.Prime] (h : ℕ+) (k : ℕ) :
    TauCeti.hazewinkelLogCoeff p (_root_.FormalGroup.hondaParam h K) (k * (h : ℕ)) =
      algebraMap ℚ K ((p : ℚ)⁻¹ ^ k) := by
  rw [_root_.FormalGroup.hazewinkelLogCoeff_hondaParam,
    ite_eq_left_iff.mpr (fun hn ↦ (hn (dvd_mul_left (h : ℕ) k)).elim),
    Nat.mul_div_cancel _ h.pos]

/-- Away from multiples of `h`, the Hazewinkel logarithm coefficient of `hondaParam h K`
vanishes. -/
theorem hazewinkelLogCoeff_hondaParam_eq_zero_of_not_dvd {K : Type*} [CommRing K] [Algebra ℚ K]
    (p : ℕ) [Fact p.Prime] (h : ℕ+) {n : ℕ} (hn : ¬ (h : ℕ) ∣ n) :
    TauCeti.hazewinkelLogCoeff p (_root_.FormalGroup.hondaParam h K) n = 0 := by
  rw [_root_.FormalGroup.hazewinkelLogCoeff_hondaParam,
    ite_eq_right_iff.mpr (fun hd ↦ (hn hd).elim)]

/-- Shift recurrence for `TauCeti.hazewinkelLogCoeff` attached to `FormalGroup.hondaParam h K`:
shifting the index by `h` multiplies by `p⁻¹`. -/
theorem hazewinkelLogCoeff_hondaParam_add {K : Type*} [CommRing K] [Algebra ℚ K]
    (p : ℕ) [Fact p.Prime] (h : ℕ+) (n : ℕ) :
    TauCeti.hazewinkelLogCoeff p (_root_.FormalGroup.hondaParam h K) (n + (h : ℕ)) =
      algebraMap ℚ K (p : ℚ)⁻¹ *
        TauCeti.hazewinkelLogCoeff p (_root_.FormalGroup.hondaParam h K) n := by
  by_cases hd : (h : ℕ) ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have hadd : (h : ℕ) * k + (h : ℕ) = (k + 1) * (h : ℕ) := by ring
    rw [hadd, hazewinkelLogCoeff_hondaParam_mul, mul_comm (h : ℕ) k,
      hazewinkelLogCoeff_hondaParam_mul, pow_succ', map_mul]
  · have hd' : ¬ (h : ℕ) ∣ (n + (h : ℕ)) := by
      intro hsum
      exact hd ((Nat.dvd_add_left (dvd_refl (h : ℕ))).mp hsum)
    rw [hazewinkelLogCoeff_hondaParam_eq_zero_of_not_dvd p h hd',
      hazewinkelLogCoeff_hondaParam_eq_zero_of_not_dvd p h hd, mul_zero]

/-- Additive fixed-point form of Honda's functional equation: over any commutative `ℚ`-algebra `K`,
the formal logarithm `L` of `FormalGroup.hondaFormalGroup p h K` satisfies
`L(X) = X + p⁻¹ • L(X ^ (p ^ h))`. -/
theorem log_hondaFormalGroup_eq_add_inv_smul_expand {K : Type*} [CommRing K] [Algebra ℚ K]
    (p : ℕ) [Fact p.Prime] (h : ℕ+) :
    (_root_.FormalGroup.hondaFormalGroup p h K).log =
      PowerSeries.X +
        (p : ℚ)⁻¹ • PowerSeries.expand (p ^ (h : ℕ))
          (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
          (_root_.FormalGroup.hondaFormalGroup p h K).log :=
  sub_eq_iff_eq_add.mp (_root_.FormalGroup.log_hondaFormalGroup_sub_inv_smul_expand p h)

/-- Geometric shift recurrence for the degree-`p ^ (k * h)` logarithm coefficients of
`FormalGroup.hondaFormalGroup p h K`:
`[X ^ (p ^ ((k + 1) * h))] L = p⁻¹ * [X ^ (p ^ (k * h))] L`. -/
theorem coeff_log_hondaFormalGroup_pow_succ_mul {K : Type*} [CommRing K] [Algebra ℚ K]
    (p : ℕ) [Fact p.Prime] (h : ℕ+) (k : ℕ) :
    PowerSeries.coeff (p ^ ((k + 1) * (h : ℕ)))
        (_root_.FormalGroup.hondaFormalGroup p h K).log =
      algebraMap ℚ K (p : ℚ)⁻¹ *
        PowerSeries.coeff (p ^ (k * (h : ℕ)))
          (_root_.FormalGroup.hondaFormalGroup p h K).log := by
  rw [_root_.FormalGroup.coeff_log_hondaFormalGroup_pow_mul,
    _root_.FormalGroup.coeff_log_hondaFormalGroup_pow_mul, pow_succ', map_mul]

end FrobeniusLog

section CharPOrder

/-- In characteristic `p`, the linear coefficient of `[p]` on `hondaFormalGroup p h R` vanishes. -/
@[scoped grind =]
theorem coeff_one_nsmulSeries_hondaFormalGroup_charP {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (h : ℕ+) :
    PowerSeries.coeff 1 ((_root_.FormalGroup.hondaFormalGroup p h R).nsmulSeries p) = 0 := by
  rw [_root_.FormalGroup.coeff_one_nsmulSeries_hondaFormalGroup, CharP.cast_eq_zero]

/-- In characteristic `p`, every coefficient of `[p]` on `hondaFormalGroup p h R` strictly below
degree `p ^ h` vanishes. -/
theorem coeff_nsmulSeries_hondaFormalGroup_eq_zero_of_lt_charP {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (h : ℕ+) {m : ℕ} (hm : m < p ^ (h : ℕ)) :
    PowerSeries.coeff m ((_root_.FormalGroup.hondaFormalGroup p h R).nsmulSeries p) = 0 := by
  rcases m with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact _root_.FormalGroup.constantCoeff_nsmulSeries _ p
  · rcases m with _ | m
    · exact coeff_one_nsmulSeries_hondaFormalGroup_charP p h
    · exact _root_.FormalGroup.coeff_nsmulSeries_hondaFormalGroup_eq_zero p h (by omega) hm

/-- In characteristic `p`, the degree-`p ^ h` coefficient of `[p]` on `hondaFormalGroup p h R`
equals `1`. -/
@[scoped grind =]
theorem coeff_pow_nsmulSeries_hondaFormalGroup_charP {R : Type*} [CommRing R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (h : ℕ+) :
    PowerSeries.coeff (p ^ (h : ℕ))
        ((_root_.FormalGroup.hondaFormalGroup p h R).nsmulSeries p) = 1 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hgt1 : 1 < p ^ (h : ℕ) := Nat.one_lt_pow h.ne_zero hp1
  have hsub : p ^ (h : ℕ) - 1 ≠ 0 := by omega
  rw [_root_.FormalGroup.coeff_pow_nsmulSeries_hondaFormalGroup, CharP.cast_eq_zero,
    zero_pow hsub, sub_zero]

/-- Over any nontrivial commutative ring of characteristic `p`, the `[p]`-series of
`FormalGroup.hondaFormalGroup p h R` has exact power-series order `p ^ h`. -/
theorem order_nsmulSeries_hondaFormalGroup_charP {R : Type*} [CommRing R] [Nontrivial R]
    (p : ℕ) [Fact p.Prime] [CharP R p] (h : ℕ+) :
    ((_root_.FormalGroup.hondaFormalGroup p h R).nsmulSeries p).order = (p ^ (h : ℕ) : ℕ) := by
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi ↦ coeff_nsmulSeries_hondaFormalGroup_eq_zero_of_lt_charP p h hi⟩
  rw [coeff_pow_nsmulSeries_hondaFormalGroup_charP]
  exact one_ne_zero

-- Internal separation sanity check over `ZMod p`
example (p : ℕ) [Fact p.Prime] :
    ((_root_.FormalGroup.hondaFormalGroup p 1 (ZMod p)).nsmulSeries p).order = (p : ℕ) ∧
      ((_root_.FormalGroup.hondaFormalGroup p 2 (ZMod p)).nsmulSeries p).order = (p ^ 2 : ℕ) ∧
      IsEmpty (TauCeti.FormalGroupIso
        (_root_.FormalGroup.hondaFormalGroup p 1 (ZMod p))
        (_root_.FormalGroup.hondaFormalGroup p 2 (ZMod p))) := by
  refine ⟨?_, ?_, ⟨fun e ↦ ?_⟩⟩
  · simpa using order_nsmulSeries_hondaFormalGroup_charP (R := ZMod p) p 1
  · simpa using order_nsmulSeries_hondaFormalGroup_charP (R := ZMod p) p 2
  · have heq := e.height_eq p
    simp at heq

end CharPOrder

end PaperLib.FormalGroup
