module

public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.DyadicUnits
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Dyadic Stickelberger Power Series and Unconditional Vanishing of the Mu-Invariant

Building on the dyadic unit decomposition `(ℤ / 2^(n + 2)ℤ)ˣ ≃* (±1) × (ℤ / 2^n ℤ)`, the diamond
projection `dyadicDiamondProj`, and the inverse-limit-compatible half-folded finite-level sums
developed in `PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.DyadicUnits`, we construct the
dyadic Stickelberger formal power series in `O⟦X⟧` over any complete discrete valuation ring `O`
with `(2 : O) ∈ maximalIdeal O` and prove `PowerSeries.muInvariant = 0` unconditionally under
standard Lean axioms across both tame dyadic conductor regimes, following B. Ferrero and
L. C. Washington (*Ann. of Math.* (2) 109 (1979), §2) and L. C. Washington (*Introduction to
Cyclotomic Fields*, 2nd ed., GTM 83, §7.2 Theorem 7.10 and §7.5):

1. **Regime A (`d = 1`, conductor `4`, `c = 3`)**: `dyadicStickelbergerSeries` evaluates at
   level `0` to `1`, hence is a unit in `O⟦X⟧` with `muInvariant = 0`.
2. **Regime B (`d ≥ 3` odd, nontrivial `d`-component `dyadicCharOddPart d hd χ ≠ 1`)**: since
   `(d : O)` is a unit in `O` and character orthogonality modulo `d` cancels the fractional pole,
   we construct the unregularized half-folded series `dyadicUnregStickelbergerSeries : O⟦X⟧`,
   establish the single-flip cross-level unit difference formula for any `η' : ℤ_[2]ˣ` visiting
   sectors `0` and `1`, exhibit the explicit constructive `2`-adic unit witness
   `dyadicSectorWitnessUnit d` (`1 + 2 ^ (d + 2) * (2 ^ (d + 2) / d + 1)`), and conclude
   `muInvariant = 0` unconditionally.
3. **Concrete `ℤ_[2]` witnesses and regularizer sharpness**: we construct the concrete odd
   characters `dyadicChiFour` (modulo `4`) and `dyadicChiTwelve` (modulo `12`), verify all
   hypotheses over `ℤ_[2]`, and prove that at `d = 3, c = 5` (`m = 2`),
   `dyadicUnregStickelbergerSeries` is already a unit of `ℤ_[2]⟦X⟧` whereas
   `dyadicStickelbergerSeries` acquires constant coefficient `2 ∈ maximalIdeal ℤ_[2]` and is not a
   unit of `ℤ_[2]⟦X⟧`.

## Main declarations

* `Iwasawa.DigitMuVanishing.dyadicStickelbergerSeries`,
  `Iwasawa.DigitMuVanishing.levelCoordinate_dyadicStickelbergerSeries`,
  `Iwasawa.DigitMuVanishing.constantCoeff_dyadicStickelbergerSeries`: the half-folded regularized
  dyadic Stickelberger power series in `O⟦X⟧` and its finite-level coordinates.
* `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_of_isUnit_levelCoordinate_coeff`,
  `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_of_isUnit_crossLevel_sub`: DVR finite-level unit
  criteria for `PowerSeries.muInvariant = 0`.
* `Iwasawa.DigitMuVanishing.muInvariant_dyadicStickelbergerSeries_conductor_four`: Regime A
  (`d = 1`, conductor `4`) vanishing `muInvariant = 0`.
* `Iwasawa.DigitMuVanishing.dyadicOddUnit`, `Iwasawa.DigitMuVanishing.dyadicCharFourPart`,
  `Iwasawa.DigitMuVanishing.dyadicCharOddPart`,
  `Iwasawa.DigitMuVanishing.dyadicUnregStickelbergerSeries`: CRT character factorization and
  unregularized half-folded dyadic Stickelberger series in `O⟦X⟧`.
* `Iwasawa.DigitMuVanishing.dyadicUnreg_crossLevel_sub_eq_neg_unit`,
  `Iwasawa.DigitMuVanishing.dyadicSectorWitnessUnit`,
  `Iwasawa.DigitMuVanishing.muInvariant_dyadicUnregStickelbergerSeries`: single-flip unit
  difference, explicit `ℤ_[2]ˣ` sector witness, and unconditional Regime B `muInvariant = 0`.
* `Iwasawa.DigitMuVanishing.dyadicChiFour`, `Iwasawa.DigitMuVanishing.dyadicChiTwelve`,
  `Iwasawa.DigitMuVanishing.isUnit_dyadicUnregStickelbergerSeries_padicInt_chiTwelve`,
  `Iwasawa.DigitMuVanishing.not_isUnit_dyadicStickelbergerSeries_padicInt_chiTwelve_five`:
  concrete `ℤ_[2]` character witnesses and regularizer unit sharpness.
-/

@[expose] public section

open IsLocalRing PowerSeries

namespace Iwasawa.DigitMuVanishing

/-! ### 1. Regularized Dyadic Stickelberger Series and DVR Unit Criteria -/

/-- The half-folded regularized dyadic Stickelberger power series in `O⟦X⟧` attached to an odd
modulus factor `d`, an odd character `χ` modulo `4 * d`, and an odd auxiliary integer
`2 * m + 1` coprime to `4 * d`. -/
noncomputable def dyadicStickelbergerSeries (O : Type*) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    (d : ℕ) (hd : Odd d) (χ : MulChar (ZMod (4 * d)) O) (hχ_odd : χ (-1) = -1)
    (m : ℕ) (hc : Nat.Coprime (2 * m + 1) (4 * d)) : O⟦X⟧ :=
  (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm
    ⟨fun n ↦ dyadicHalfStickelbergerLevel O d χ m n,
      dyadicHalfStickelbergerLevel_mem_levelLimit O hd hχ_odd hc⟩

/-- The `n`-th Iwasawa level coordinate of `dyadicStickelbergerSeries` equals
`dyadicHalfStickelbergerLevel O d χ m n`. -/
@[scoped simp]
theorem levelCoordinate_dyadicStickelbergerSeries (O : Type*) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    (d : ℕ) (hd : Odd d) (χ : MulChar (ZMod (4 * d)) O) (hχ_odd : χ (-1) = -1)
    (m : ℕ) (hc : Nat.Coprime (2 * m + 1) (4 * d)) (n : ℕ) :
    TauCeti.Iwasawa.levelCoordinate hp n
      (dyadicStickelbergerSeries O hp d hd χ hχ_odd m hc) =
      dyadicHalfStickelbergerLevel O d χ m n :=
  TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm hp
    ⟨fun k ↦ dyadicHalfStickelbergerLevel O d χ m k,
      dyadicHalfStickelbergerLevel_mem_levelLimit O hd hχ_odd hc⟩ n

/-- The constant coefficient of `dyadicStickelbergerSeries` is the coefficient of `1` in
`dyadicHalfStickelbergerLevel` at level `0`. -/
theorem constantCoeff_dyadicStickelbergerSeries (O : Type*) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    (d : ℕ) (hd : Odd d) (χ : MulChar (ZMod (4 * d)) O) (hχ_odd : χ (-1) = -1)
    (m : ℕ) (hc : Nat.Coprime (2 * m + 1) (4 * d)) :
    constantCoeff (dyadicStickelbergerSeries O hp d hd χ hχ_odd m hc) =
      (dyadicHalfStickelbergerLevel O d χ m 0).coeff 1 := by
  have h0 := TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff hp
    (dyadicStickelbergerSeries O hp d hd χ hχ_odd m hc)
  rw [levelCoordinate_dyadicStickelbergerSeries] at h0
  have hc0 := congrArg (fun x ↦ x.coeff 1) h0
  simpa using hc0.symm

/-- Over a complete DVR `O` with `(2 : O) ∈ maximalIdeal O`, if `F.muInvariant ≠ 0`, then every
group-ring coefficient of `levelCoordinate hp n F` belongs to `maximalIdeal O`. -/
theorem levelCoordinate_coeff_mem_maximalIdeal_of_muInvariant_ne_zero
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    {F : O⟦X⟧} (hμ : F.muInvariant ≠ 0) (n : ℕ) (g : Multiplicative (ZMod (2 ^ n))) :
    (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∈ maximalIdeal O := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨m, G, hm_eq, _, rfl⟩ := PowerSeries.exists_eq_C_pow_mul hπ hF
    have hm_pos : 0 < m := by
      by_contra hm0
      have hmz : m = 0 := by omega
      apply hμ
      rw [hm_eq, hmz]
      rfl
    have hsmul : C (π ^ m) * G = (π ^ m) • G := by
      ext k
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul]
    rw [hsmul, map_smul]
    have hcoeff :
        ((π ^ m) • TauCeti.Iwasawa.levelCoordinate hp n G).coeff g =
          π ^ m * (TauCeti.Iwasawa.levelCoordinate hp n G).coeff g := by
      change ((MonoidAlgebra.coeffLinearEquiv O)
        ((π ^ m) • TauCeti.Iwasawa.levelCoordinate hp n G)) g = _
      rw [map_smul]
      rfl
    rw [hcoeff]
    have hπ_mem : π ∈ maximalIdeal O := (mem_maximalIdeal π).mpr hπ.not_isUnit
    have hπm_mem : π ^ m ∈ maximalIdeal O := Ideal.pow_mem_of_mem (maximalIdeal O) hπ_mem m hm_pos
    exact Ideal.mul_mem_right _ (maximalIdeal O) hπm_mem

/-- Single-level unit criterion: if a single group-ring coefficient of `levelCoordinate hp n F` is
a unit in `O`, then `F.muInvariant = 0`. -/
theorem muInvariant_eq_zero_of_isUnit_levelCoordinate_coeff
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    {F : O⟦X⟧} {n : ℕ} {g : Multiplicative (ZMod (2 ^ n))}
    (hu : IsUnit ((TauCeti.Iwasawa.levelCoordinate hp n F).coeff g)) :
    F.muInvariant = 0 := by
  by_contra hμ
  have hmem := levelCoordinate_coeff_mem_maximalIdeal_of_muInvariant_ne_zero hp hμ n g
  exact ((mem_maximalIdeal _).mp hmem) hu

/-- Cross-level difference unit criterion: if an `O`-linear combination of two finite-level
group-ring coefficients of `F` is a unit in `O`, then `F.muInvariant = 0`. -/
theorem muInvariant_eq_zero_of_isUnit_crossLevel_sub
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    {F : O⟦X⟧} {n₀ n₁ : ℕ} {g₀ : Multiplicative (ZMod (2 ^ n₀))}
    {g₁ : Multiplicative (ZMod (2 ^ n₁))} {u₀ u₁ : O}
    (hu : IsUnit (u₁ * (TauCeti.Iwasawa.levelCoordinate hp n₁ F).coeff g₁ -
      u₀ * (TauCeti.Iwasawa.levelCoordinate hp n₀ F).coeff g₀)) :
    F.muInvariant = 0 := by
  by_contra hμ
  have hm1 := levelCoordinate_coeff_mem_maximalIdeal_of_muInvariant_ne_zero hp hμ n₁ g₁
  have hm0 := levelCoordinate_coeff_mem_maximalIdeal_of_muInvariant_ne_zero hp hμ n₀ g₀
  have hsub :
      u₁ * (TauCeti.Iwasawa.levelCoordinate hp n₁ F).coeff g₁ -
        u₀ * (TauCeti.Iwasawa.levelCoordinate hp n₀ F).coeff g₀ ∈ maximalIdeal O :=
    Ideal.sub_mem (maximalIdeal O)
      (Ideal.mul_mem_left (maximalIdeal O) u₁ hm1)
      (Ideal.mul_mem_left (maximalIdeal O) u₀ hm0)
  exact ((mem_maximalIdeal _).mp hsub) hu

/-! ### 2. Regime A: Conductor-Four Unit Evaluation and `muInvariant = 0` -/

/-- At `d = 1` and `m = 1` (`c = 3`), `dyadicStickelbergerSeries` has constant coefficient `1`. -/
@[scoped simp]
theorem constantCoeff_dyadicStickelbergerSeries_conductor_four
    (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (4 * 1)) O) (hχ_odd : χ (-1) = -1) :
    constantCoeff (dyadicStickelbergerSeries O hp 1 odd_one χ hχ_odd 1 (by decide)) = 1 := by
  rw [constantCoeff_dyadicStickelbergerSeries, dyadicHalfStickelbergerLevel_one_zero]
  simp

/-- At `d = 1` and `m = 1` (`c = 3`), `dyadicStickelbergerSeries` is a unit of `O⟦X⟧`. -/
theorem isUnit_dyadicStickelbergerSeries_conductor_four
    (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (4 * 1)) O) (hχ_odd : χ (-1) = -1) :
    IsUnit (dyadicStickelbergerSeries O hp 1 odd_one χ hχ_odd 1 (by decide)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_dyadicStickelbergerSeries_conductor_four]
  exact isUnit_one

/-- In Regime A (`d = 1`, conductor `4`, auxiliary integer `c = 3`), the half-folded dyadic
Stickelberger series has `muInvariant = 0`. -/
theorem muInvariant_dyadicStickelbergerSeries_conductor_four
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (4 * 1)) O) (hχ_odd : χ (-1) = -1) :
    (dyadicStickelbergerSeries O hp 1 odd_one χ hχ_odd 1 (by decide)).muInvariant = 0 :=
  PowerSeries.muInvariant_eq_zero_of_isUnit
    (isUnit_dyadicStickelbergerSeries_conductor_four O hp χ hχ_odd)

/-! ### 3. CRT Character Decomposition and Unregularized Dyadic Stickelberger Series -/

/-- Any odd natural number `d` defines a unit `(d : O)` in any local ring `O` with
`(2 : O) ∈ maximalIdeal O`. -/
noncomputable def dyadicOddUnit (O : Type*) [CommRing O] [IsLocalRing O]
    (hp : (2 : O) ∈ maximalIdeal O) (d : ℕ) (hd : Odd d) : Oˣ :=
  (show IsUnit (d : O) by
    by_contra hnu
    have hmem : (d : O) ∈ maximalIdeal O := (mem_maximalIdeal (d : O)).mpr hnu
    obtain ⟨k, rfl⟩ := hd
    have h2k : (2 : O) * (k : O) ∈ maximalIdeal O :=
      Ideal.mul_mem_right (k : O) (maximalIdeal O) hp
    have h1 : (1 : O) ∈ maximalIdeal O := by
      have hsub := Ideal.sub_mem (maximalIdeal O) hmem h2k
      push_cast at hsub
      rwa [add_sub_cancel_left] at hsub
    exact ((mem_maximalIdeal (1 : O)).mp h1) isUnit_one).unit

/-- Coercing `dyadicOddUnit O hp d hd` to `O` recovers `(d : O)`. -/
@[scoped simp]
theorem coe_dyadicOddUnit (O : Type*) [CommRing O] [IsLocalRing O]
    (hp : (2 : O) ∈ maximalIdeal O) (d : ℕ) (hd : Odd d) :
    ((dyadicOddUnit O hp d hd : Oˣ) : O) = (d : O) :=
  IsUnit.unit_spec _

/-- Multiplying `(dyadicOddUnit O hp d hd)⁻¹` by `(d : O)` gives `1`. -/
@[scoped simp]
theorem inv_mul_dyadicOddUnit (O : Type*) [CommRing O] [IsLocalRing O]
    (hp : (2 : O) ∈ maximalIdeal O) (d : ℕ) (hd : Odd d) :
    (((dyadicOddUnit O hp d hd)⁻¹ : Oˣ) : O) * (d : O) = 1 := by
  rw [← coe_dyadicOddUnit O hp d hd, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- The element `2` lies in the maximal ideal of `ℤ_[2]`. -/
theorem padicTwo_mem_maximalIdeal : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] :=
  (mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := 2))

/-- The modulo-`4` CRT component `MulChar (ZMod 4) O` of a character `χ : MulChar (ZMod (4 * d)) O`
for odd `d`. -/
noncomputable def dyadicCharFourPart {O : Type*} [CommRing O] (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) : MulChar (ZMod 4) O where
  toFun y := χ ((ZMod.chineseRemainder ((Nat.coprime_two_left.mpr hd).pow_left 2)).symm (y, 1))
  map_one' := by
    have h1 : ((1 : ZMod 4), (1 : ZMod d)) = 1 := rfl
    rw [h1, map_one, map_one]
  map_mul' y₁ y₂ := by
    have hm : ((y₁ * y₂ : ZMod 4), (1 : ZMod d)) = (y₁, 1) * (y₂, 1) := by
      ext
      · rfl
      · simp
    rw [hm, map_mul, map_mul]
  map_nonunit' y hy := by
    apply MulChar.map_nonunit χ
    intro hu
    have hu_prod := hu.map (ZMod.chineseRemainder ((Nat.coprime_two_left.mpr hd).pow_left 2))
    rw [RingEquiv.apply_symm_apply] at hu_prod
    exact hy (hu_prod.map (RingHom.fst (ZMod 4) (ZMod d)))

/-- The modulo-`d` CRT component `MulChar (ZMod d) O` of a character `χ : MulChar (ZMod (4 * d)) O`
for odd `d`. -/
noncomputable def dyadicCharOddPart {O : Type*} [CommRing O] (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) : MulChar (ZMod d) O where
  toFun z := χ ((ZMod.chineseRemainder ((Nat.coprime_two_left.mpr hd).pow_left 2)).symm (1, z))
  map_one' := by
    have h1 : ((1 : ZMod 4), (1 : ZMod d)) = 1 := rfl
    rw [h1, map_one, map_one]
  map_mul' z₁ z₂ := by
    have hm : ((1 : ZMod 4), (z₁ * z₂ : ZMod d)) = (1, z₁) * (1, z₂) := by
      ext
      · simp
      · rfl
    rw [hm, map_mul, map_mul]
  map_nonunit' z hz := by
    apply MulChar.map_nonunit χ
    intro hu
    have hu_prod := hu.map (ZMod.chineseRemainder ((Nat.coprime_two_left.mpr hd).pow_left 2))
    rw [RingEquiv.apply_symm_apply] at hu_prod
    exact hz (hu_prod.map (RingHom.snd (ZMod 4) (ZMod d)))

/-- Chinese remainder factorization `χ(a) = χ₄(a) * χ_d(a)` on natural number casts. -/
theorem dyadicChar_natCast_eq_mul {O : Type*} [CommRing O] (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (a : ℕ) :
    χ (a : ZMod (4 * d)) =
      dyadicCharFourPart d hd χ (a : ZMod 4) * dyadicCharOddPart d hd χ (a : ZMod d) := by
  let e := ZMod.chineseRemainder ((Nat.coprime_two_left.mpr hd).pow_left 2)
  have he : e (a : ZMod (4 * d)) = ((a : ZMod 4), (a : ZMod d)) := map_natCast e a
  have hprod : ((a : ZMod 4), (a : ZMod d)) = ((a : ZMod 4), 1) * (1, (a : ZMod d)) := by
    ext
    · simp
    · simp
  have ha_eq : (a : ZMod (4 * d)) = e.symm ((a : ZMod 4), 1) * e.symm (1, (a : ZMod d)) := by
    calc
      (a : ZMod (4 * d)) = e.symm (e (a : ZMod (4 * d))) := (e.symm_apply_apply _).symm
      _ = e.symm (((a : ZMod 4), 1) * (1, (a : ZMod d))) := by rw [he, hprod]
      _ = e.symm ((a : ZMod 4), 1) * e.symm (1, (a : ZMod d)) := map_mul e.symm _ _
  rw [ha_eq, map_mul]
  rfl

/-- Chinese remainder factorization of `χ (-1)`. -/
theorem dyadicChar_neg_one_eq_mul {O : Type*} [CommRing O] (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) :
    χ (-1) = dyadicCharFourPart d hd χ (-1) * dyadicCharOddPart d hd χ (-1) := by
  let e := ZMod.chineseRemainder ((Nat.coprime_two_left.mpr hd).pow_left 2)
  have he : e (-1) = (-1, -1) := by
    rw [map_neg, map_one]
    rfl
  have hprod : ((-1 : ZMod 4), (-1 : ZMod d)) = (-1, 1) * (1, -1) := by
    ext
    · simp
    · simp
  have h_eq : (-1 : ZMod (4 * d)) = e.symm (-1, 1) * e.symm (1, -1) := by
    calc
      (-1 : ZMod (4 * d)) = e.symm (e (-1)) := (e.symm_apply_apply _).symm
      _ = e.symm ((-1, 1) * (1, -1)) := by rw [he, hprod]
      _ = e.symm (-1, 1) * e.symm (1, -1) := map_mul e.symm _ _
  rw [h_eq, map_mul]
  rfl

private theorem three_le_of_oddPart_ne_one {O : Type*} [CommRing O] {d : ℕ} (hd : Odd d)
    {χ : MulChar (ZMod (4 * d)) O} (hχ_d : dyadicCharOddPart d hd χ ≠ 1) :
    3 ≤ d := by
  rcases hd with ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · exfalso
    subst hk
    apply hχ_d
    ext u
    have hu1 : (u : ZMod (2 * 0 + 1)) = (1 : ZMod (2 * 0 + 1)) := by
      apply ZMod.val_injective (2 * 0 + 1)
      have hlt := ZMod.val_lt (u : ZMod (2 * 0 + 1))
      have h1_val : (1 : ZMod (2 * 0 + 1)).val = 0 := rfl
      omega
    rw [hu1, map_one, map_one]
  · omega

/-- Orthogonality of `χ` along arithmetic progressions of step `2 ^ (n + 2)` and length `d` when
`dyadicCharOddPart d hd χ ≠ 1`. -/
theorem sum_arithProg_eq_zero_of_oddPart_ne_one {O : Type*} [CommRing O] [IsDomain O]
    {d : ℕ} (hd : Odd d) {χ : MulChar (ZMod (4 * d)) O}
    (hχ_d : dyadicCharOddPart d hd χ ≠ 1) (n s : ℕ) :
    ∑ j ∈ Finset.range d, χ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) = 0 := by
  obtain ⟨k_d, rfl⟩ := hd
  have h_orth : ∑ z : ZMod (2 * k_d + 1), dyadicCharOddPart (2 * k_d + 1) ⟨k_d, rfl⟩ χ z = 0 :=
    MulChar.sum_eq_zero_of_ne_one hχ_d
  have hfactor :
      ∀ j : ℕ, χ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * (2 * k_d + 1))) =
        dyadicCharFourPart (2 * k_d + 1) ⟨k_d, rfl⟩ χ (s : ZMod 4) *
          dyadicCharOddPart (2 * k_d + 1) ⟨k_d, rfl⟩ χ
            ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (2 * k_d + 1)) := by
    intro j
    rw [dyadicChar_natCast_eq_mul (2 * k_d + 1) ⟨k_d, rfl⟩ χ]
    congr 2
    have hstep : s + j * 2 ^ (n + 2) = s + 4 * (j * 2 ^ n) := by ring
    rw [hstep, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  simp_rw [hfactor, ← Finset.mul_sum]
  suffices hsum0 :
      ∑ j ∈ Finset.range (2 * k_d + 1),
        dyadicCharOddPart (2 * k_d + 1) ⟨k_d, rfl⟩ χ
          ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (2 * k_d + 1)) = 0 by
    rw [hsum0, mul_zero]
  let u2 : (ZMod (2 * k_d + 1))ˣ :=
    ZMod.unitOfCoprime (2 ^ (n + 2))
      ((Nat.coprime_two_left.mpr ⟨k_d, rfl⟩).pow_left (n + 2))
  have hbij :
      ∑ j ∈ Finset.range (2 * k_d + 1),
        dyadicCharOddPart (2 * k_d + 1) ⟨k_d, rfl⟩ χ
          ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (2 * k_d + 1)) =
      ∑ z : ZMod (2 * k_d + 1), dyadicCharOddPart (2 * k_d + 1) ⟨k_d, rfl⟩ χ z := by
    refine Finset.sum_bij
      (fun j _ ↦ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (2 * k_d + 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
      (fun z _ ↦ ?_)
      (fun _ _ ↦ rfl)
    · have hj₁_lt : j₁ < 2 * k_d + 1 := Finset.mem_range.mp hj₁
      have hj₂_lt : j₂ < 2 * k_d + 1 := Finset.mem_range.mp hj₂
      push_cast at heq
      have hmul_eq :
          (j₁ : ZMod (2 * k_d + 1)) * (u2 : ZMod (2 * k_d + 1)) =
            (j₂ : ZMod (2 * k_d + 1)) * (u2 : ZMod (2 * k_d + 1)) := by
        simpa [u2] using add_left_cancel heq
      have hj_eq : (j₁ : ZMod (2 * k_d + 1)) = (j₂ : ZMod (2 * k_d + 1)) :=
        u2.isUnit.mul_right_cancel hmul_eq
      have hv1 := congrArg ZMod.val hj_eq
      rwa [ZMod.val_natCast_of_lt hj₁_lt, ZMod.val_natCast_of_lt hj₂_lt] at hv1
    · let w : ZMod (2 * k_d + 1) := (z - (s : ZMod (2 * k_d + 1))) * ↑u2⁻¹
      refine ⟨w.val, Finset.mem_range.mpr (ZMod.val_lt w), ?_⟩
      push_cast
      rw [ZMod.natCast_zmod_val]
      have hu2_coe : (u2 : ZMod (2 * k_d + 1)) = ((2 ^ (n + 2) : ℕ) : ZMod (2 * k_d + 1)) := by
        simp [u2]
      have hmul_u2 : w * ((2 ^ (n + 2) : ℕ) : ZMod (2 * k_d + 1)) = z - s := by
        dsimp [w]
        rw [← hu2_coe, mul_assoc, Units.inv_mul, mul_one]
      have hmul_cast : w * (2 : ZMod (2 * k_d + 1)) ^ (n + 2) = z - s := by
        simpa using hmul_u2
      linear_combination hmul_cast
  rw [hbij]
  exact h_orth

/-- The `O`-integral unregularized dyadic Stickelberger coefficient attached to level `n` and
residue `s : ℕ`, given by `(d : O)⁻¹ * ∑_{j < d} j * χ(s + j * 2 ^ (n + 2))`. -/
noncomputable def dyadicUnregWeight (O : Type*) [CommRing O] [IsLocalRing O]
    (hp : (2 : O) ∈ maximalIdeal O) (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (n s : ℕ) : O :=
  (((dyadicOddUnit O hp d hd)⁻¹ : Oˣ) : O) *
    ∑ j ∈ Finset.range d, (j : O) * χ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d))

/-- Definitional expansion of `dyadicUnregWeight`. -/
theorem dyadicUnregWeight_def (O : Type*) [CommRing O] [IsLocalRing O]
    (hp : (2 : O) ∈ maximalIdeal O) (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (n s : ℕ) :
    dyadicUnregWeight O hp d hd χ n s =
      (((dyadicOddUnit O hp d hd)⁻¹ : Oˣ) : O) *
        ∑ j ∈ Finset.range d, (j : O) * χ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) :=
  rfl

/-- Reflection symmetry `dyadicUnregWeight ... (2 ^ (n + 2) - s) = dyadicUnregWeight ... s` for
`s < 2 ^ (n + 2)` when `χ` is odd and has nontrivial `d`-component. -/
theorem dyadicUnregWeight_sub_two_pow {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
    (hp : (2 : O) ∈ maximalIdeal O) {d : ℕ} (hd : Odd d)
    {χ : MulChar (ZMod (4 * d)) O} (hχ_odd : χ (-1) = -1)
    (hχ_d : dyadicCharOddPart d hd χ ≠ 1) (n s : ℕ) (hs_lt : s < 2 ^ (n + 2)) :
    dyadicUnregWeight O hp d hd χ n (2 ^ (n + 2) - s) =
      dyadicUnregWeight O hp d hd χ n s := by
  rw [dyadicUnregWeight_def, dyadicUnregWeight_def]
  congr 1
  have hrefl := Finset.sum_range_reflect
    (fun j ↦ (j : O) * χ (((2 ^ (n + 2) - s) + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d))) d
  rw [← hrefl]
  have hterm :
      ∀ j ∈ Finset.range d,
        ((d - 1 - j : ℕ) : O) *
          χ (((2 ^ (n + 2) - s) + (d - 1 - j) * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) =
        (j : O) * χ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) -
          ((d - 1 : ℕ) : O) * χ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) := by
    intro j hj
    have hj_lt : j < d := Finset.mem_range.mp hj
    have hle_j : j ≤ d - 1 := by omega
    set M := d * 2 ^ (n + 2)
    have hsub_lt : s + j * 2 ^ (n + 2) ≤ M := by
      have hM_eq : M = (j + (d - 1 - j) + 1) * 2 ^ (n + 2) := by
        dsimp [M]
        have hdj : j + (d - 1 - j) + 1 = d := by omega
        rw [hdj]
      nlinarith
    have h_arg : (2 ^ (n + 2) - s) + (d - 1 - j) * 2 ^ (n + 2) = M - (s + j * 2 ^ (n + 2)) := by
      dsimp [M]
      have hdj : (d - 1 - j) * 2 ^ (n + 2) + j * 2 ^ (n + 2) + 2 ^ (n + 2) = d * 2 ^ (n + 2) := by
        have h1 : (d - 1 - j) + j + 1 = d := by omega
        calc
          (d - 1 - j) * 2 ^ (n + 2) + j * 2 ^ (n + 2) + 2 ^ (n + 2) =
              ((d - 1 - j) + j + 1) * 2 ^ (n + 2) := by ring
          _ = d * 2 ^ (n + 2) := by rw [h1]
      omega
    have hM0 : ((M : ℕ) : ZMod (4 * d)) = 0 := by
      have hmul : M = (4 * d) * 2 ^ n := by
        dsimp [M]
        ring
      rw [hmul, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hchi_neg :
        χ (((2 ^ (n + 2) - s) + (d - 1 - j) * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) =
          - χ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) := by
      rw [h_arg, Nat.cast_sub hsub_lt, hM0, zero_sub]
      have hneg_mul :
          (- ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d))) =
            (-1) * ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) := by ring
      rw [hneg_mul, map_mul, hχ_odd, neg_one_mul]
    rw [hchi_neg, Nat.cast_sub hle_j]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_arithProg_eq_zero_of_oddPart_ne_one hd hχ_d n s, mul_zero, sub_zero]

/-- Raabe doubling identity for `dyadicUnregWeight` from level `n + 1` to level `n`. -/
theorem dyadicUnregWeight_succ_add {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
    (hp : (2 : O) ∈ maximalIdeal O) {d : ℕ} (hd : Odd d)
    {χ : MulChar (ZMod (4 * d)) O} (hχ_d : dyadicCharOddPart d hd χ ≠ 1) (n s : ℕ) :
    dyadicUnregWeight O hp d hd χ (n + 1) s +
      dyadicUnregWeight O hp d hd χ (n + 1) (s + 2 ^ (n + 2)) =
      dyadicUnregWeight O hp d hd χ n s := by
  rw [dyadicUnregWeight_def, dyadicUnregWeight_def, dyadicUnregWeight_def, ← mul_add]
  congr 1
  let F : ℕ → O := fun m ↦ ((m / 2 : ℕ) : O) * χ ((s + m * 2 ^ (n + 2) : ℕ) : ZMod (4 * d))
  have hpair_gen :
      ∀ N : ℕ,
        (∑ k ∈ Finset.range N, (k : O) * χ ((s + k * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d))) +
          (∑ k ∈ Finset.range N,
            (k : O) * χ (((s + 2 ^ (n + 2)) + k * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d))) =
        ∑ m ∈ Finset.range (2 * N), F m := by
    intro N
    induction N with
    | zero =>
      simp
    | succ N ih =>
      have h2N : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h2N,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hlhs :
          (∑ x ∈ Finset.range N, (x : O) * χ ((s + x * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d)) +
              (N : O) * χ ((s + N * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d))) +
            (∑ x ∈ Finset.range N,
                (x : O) * χ (((s + 2 ^ (n + 2)) + x * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d)) +
              (N : O) * χ (((s + 2 ^ (n + 2)) + N * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d))) =
          ((∑ x ∈ Finset.range N, (x : O) * χ ((s + x * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d))) +
            (∑ x ∈ Finset.range N,
              (x : O) * χ (((s + 2 ^ (n + 2)) + x * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d)))) +
            (N : O) * χ ((s + N * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d)) +
            (N : O) * χ (((s + 2 ^ (n + 2)) + N * 2 ^ (n + 1 + 2) : ℕ) : ZMod (4 * d)) := by ring
      rw [hlhs, ih]
      dsimp [F]
      have hdiv0 : (2 * N) / 2 = N := by omega
      have hdiv1 : (2 * N + 1) / 2 = N := by omega
      have ha0 : s + N * 2 ^ (n + 1 + 2) = s + (2 * N) * 2 ^ (n + 2) := by ring
      have ha1 : (s + 2 ^ (n + 2)) + N * 2 ^ (n + 1 + 2) = s + (2 * N + 1) * 2 ^ (n + 2) := by ring
      rw [hdiv0, hdiv1, ha0, ha1]
  rw [hpair_gen d]
  have h2d_add : 2 * d = d + d := Nat.two_mul d
  rw [h2d_add, Finset.sum_range_add, ← Finset.sum_add_distrib]
  rcases hd with ⟨q, hq⟩
  have hcomb :
      ∀ j ∈ Finset.range d,
        F j + F (d + j) =
          (j : O) * χ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) +
            (q : O) * χ ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) := by
    intro j _
    dsimp [F]
    have hmod :
        ((s + (d + j) * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) =
          ((s + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d)) := by
      have hexp : s + (d + j) * 2 ^ (n + 2) = (s + j * 2 ^ (n + 2)) + (4 * d) * 2 ^ n := by ring
      rw [hexp, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    have hdiv_sum : j / 2 + (d + j) / 2 = j + q := by omega
    rw [hmod, ← add_mul, ← Nat.cast_add, hdiv_sum, Nat.cast_add, add_mul]
  rw [Finset.sum_congr rfl hcomb, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_arithProg_eq_zero_of_oddPart_ne_one ⟨q, hq⟩ hχ_d n s, mul_zero, add_zero]

/-- The finite-level half-folded unregularized dyadic Stickelberger element in
`MonoidAlgebra O (Multiplicative (ZMod (2 ^ n)))`. -/
noncomputable def dyadicUnregStickelbergerLevel (O : Type*) [CommRing O] [IsLocalRing O]
    (hp : (2 : O) ∈ maximalIdeal O) (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (n : ℕ) :
    MonoidAlgebra O (Multiplicative (ZMod (2 ^ n))) :=
  ∑ k ∈ Finset.range (2 ^ n),
    MonoidAlgebra.single
      (dyadicDiamondProj n (dyadicOddIndexUnit n k))
      (dyadicUnregWeight O hp d hd χ n (2 * k + 1))

/-- Definitional expansion of `dyadicUnregStickelbergerLevel`. -/
theorem dyadicUnregStickelbergerLevel_def (O : Type*) [CommRing O] [IsLocalRing O]
    (hp : (2 : O) ∈ maximalIdeal O) (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (n : ℕ) :
    dyadicUnregStickelbergerLevel O hp d hd χ n =
      ∑ k ∈ Finset.range (2 ^ n),
        MonoidAlgebra.single
          (dyadicDiamondProj n (dyadicOddIndexUnit n k))
          (dyadicUnregWeight O hp d hd χ n (2 * k + 1)) :=
  rfl

private theorem coeff_finset_sum {R G ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    change (MonoidAlgebra.coeffAddEquiv (f a + ∑ x ∈ s, f x)) g = _
    rw [map_add]
    rfl

private theorem dyadicOddIndexUnit_mem_dyadicHalfUnits (n k : ℕ) (hk : k < 2 ^ n) :
    dyadicOddIndexUnit n k ∈ dyadicHalfUnits n := by
  rw [mem_dyadicHalfUnits]
  have hlt2 : 2 * k + 1 < 2 ^ (n + 1) := by
    have hstep : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  have hlt4 : 2 * k + 1 < 2 ^ (n + 2) := by
    have hstep : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    omega
  rw [coe_dyadicOddIndexUnit, ZMod.val_natCast_of_lt hlt4]
  exact hlt2

/-- For every unit `u : (ZMod (2 ^ (n + 2)))ˣ` (regardless of sign), the coefficient of
`dyadicDiamondProj n u` in `dyadicUnregStickelbergerLevel` equals
`dyadicUnregWeight O hp d hd χ n (u : ZMod (2 ^ (n + 2))).val`. -/
theorem coeff_dyadicUnregStickelbergerLevel_diamond {O : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] (hp : (2 : O) ∈ maximalIdeal O) {d : ℕ} (hd : Odd d)
    {χ : MulChar (ZMod (4 * d)) O} (hχ_odd : χ (-1) = -1)
    (hχ_d : dyadicCharOddPart d hd χ ≠ 1) (n : ℕ) (u : (ZMod (2 ^ (n + 2)))ˣ) :
    (dyadicUnregStickelbergerLevel O hp d hd χ n).coeff (dyadicDiamondProj n u) =
      dyadicUnregWeight O hp d hd χ n (u : ZMod (2 ^ (n + 2))).val := by
  suffices hhalf :
      ∀ v ∈ dyadicHalfUnits n,
        (dyadicUnregStickelbergerLevel O hp d hd χ n).coeff (dyadicDiamondProj n v) =
          dyadicUnregWeight O hp d hd χ n (v : ZMod (2 ^ (n + 2))).val by
    rcases mem_dyadicHalfUnits_xor_neg n u with ⟨hu, _⟩ | ⟨_, hnu⟩
    · exact hhalf u hu
    · have h := hhalf (-u) hnu
      rw [dyadicDiamondProj_neg, neg_unit_val_dyadic] at h
      have hs_lt : (u : ZMod (2 ^ (n + 2))).val < 2 ^ (n + 2) := ZMod.val_lt _
      rw [h, dyadicUnregWeight_sub_two_pow hp hd hχ_odd hχ_d n _ hs_lt]
  intro v hv
  have hv_odd := unit_val_odd_dyadic n v
  obtain ⟨k₀, hk₀_eq⟩ := hv_odd
  have hv_lt : (v : ZMod (2 ^ (n + 2))).val < 2 ^ (n + 1) := (mem_dyadicHalfUnits n v).mp hv
  have hk₀_lt : k₀ < 2 ^ n := by
    have hstep : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  have hv_unit : dyadicOddIndexUnit n k₀ = v := by
    ext
    rw [coe_dyadicOddIndexUnit, ← hk₀_eq, ZMod.natCast_zmod_val]
  rw [dyadicUnregStickelbergerLevel_def, coeff_finset_sum, Finset.sum_eq_single k₀]
  · rw [hv_unit, hk₀_eq]
    simp
  · intro k hk_mem hne
    have hk_lt : k < 2 ^ n := Finset.mem_range.mp hk_mem
    have hne_proj : dyadicDiamondProj n (dyadicOddIndexUnit n k) ≠ dyadicDiamondProj n v := by
      intro heq
      rw [← hv_unit] at heq
      have hu_eq := (bijOn_dyadicDiamondProj_dyadicHalfUnits n).injOn
        (dyadicOddIndexUnit_mem_dyadicHalfUnits n k hk_lt)
        (dyadicOddIndexUnit_mem_dyadicHalfUnits n k₀ hk₀_lt) heq
      have hval_eq := congrArg (fun w : (ZMod (2 ^ (n + 2)))ˣ ↦ (w : ZMod (2 ^ (n + 2))).val) hu_eq
      have hlt_k : 2 * k + 1 < 2 ^ (n + 2) := by
        have hstep : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
        omega
      have hlt_k0 : 2 * k₀ + 1 < 2 ^ (n + 2) := by
        have hstep : 2 ^ (n + 2) = 4 * 2 ^ n := by ring
        omega
      rw [coe_dyadicOddIndexUnit, coe_dyadicOddIndexUnit,
        ZMod.val_natCast_of_lt hlt_k, ZMod.val_natCast_of_lt hlt_k0] at hval_eq
      exact hne (by omega)
    simp [hne_proj]
  · intro hk₀_not
    exact (hk₀_not (Finset.mem_range.mpr hk₀_lt)).elim

/-- The family `n ↦ dyadicUnregStickelbergerLevel O hp d hd χ n` lies in
`TauCeti.Iwasawa.levelLimit 2 O` when `χ` is odd and `dyadicCharOddPart d hd χ ≠ 1`. -/
theorem dyadicUnregStickelbergerLevel_mem_levelLimit {O : Type*} [CommRing O] [IsDomain O]
    [IsLocalRing O] (hp : (2 : O) ∈ maximalIdeal O) {d : ℕ} (hd : Odd d)
    {χ : MulChar (ZMod (4 * d)) O} (hχ_odd : χ (-1) = -1)
    (hχ_d : dyadicCharOddPart d hd χ ≠ 1) :
    (fun n ↦ dyadicUnregStickelbergerLevel O hp d hd χ n) ∈ TauCeti.Iwasawa.levelLimit 2 O := by
  have hsucc :
      ∀ n : ℕ,
        TauCeti.Iwasawa.levelTransition 2 O (Nat.le_succ n)
          (dyadicUnregStickelbergerLevel O hp d hd χ (n + 1)) =
          dyadicUnregStickelbergerLevel O hp d hd χ n := by
    intro n
    set K := 2 ^ n
    have h2K : 2 ^ (n + 1) = K + K := by
      dsimp [K]
      ring
    rw [dyadicUnregStickelbergerLevel_def, dyadicUnregStickelbergerLevel_def, map_sum]
    simp_rw [TauCeti.Iwasawa.levelTransition_single]
    have hrange_eq :
        (∑ x ∈ Finset.range (2 ^ (n + 1)),
          MonoidAlgebra.single
            ((TauCeti.FiniteQuotientTower.padicTower 2).t (Nat.le_succ n)
              (dyadicDiamondProj (n + 1) (dyadicOddIndexUnit (n + 1) x)))
            (dyadicUnregWeight O hp d hd χ (n + 1) (2 * x + 1))) =
        ∑ x ∈ Finset.range (K + K),
          MonoidAlgebra.single
            ((TauCeti.FiniteQuotientTower.padicTower 2).t (Nat.le_succ n)
              (dyadicDiamondProj (n + 1) (dyadicOddIndexUnit (n + 1) x)))
            (dyadicUnregWeight O hp d hd χ (n + 1) (2 * x + 1)) :=
      Finset.sum_congr (congrArg Finset.range h2K) (fun _ _ ↦ rfl)
    rw [hrange_eq, Finset.sum_range_add]
    let g : ℕ → MonoidAlgebra O (Multiplicative (ZMod (2 ^ n))) := fun j ↦
      MonoidAlgebra.single
        ((TauCeti.FiniteQuotientTower.padicTower 2).t (Nat.le_succ n)
          (dyadicDiamondProj (n + 1) (dyadicOddIndexUnit (n + 1) (K + j))))
        (dyadicUnregWeight O hp d hd χ (n + 1) (2 * (K + j) + 1))
    have hreflect := Finset.sum_range_reflect g K
    change (∑ k ∈ Finset.range K, _) + (∑ j ∈ Finset.range K, g j) = _
    rw [← hreflect, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk_mem ↦ ?_
    have hk : k < K := Finset.mem_range.mp hk_mem
    dsimp [g]
    have h_reflect_idx : K + (K - 1 - k) = 1 * 2 ^ (n + 1) - 1 - k := by
      have h1 : 1 * 2 ^ (n + 1) = K + K := by
        dsimp [K]
        ring
      omega
    have hu_neg := dyadicOddIndexUnit_reflect_eq_neg n 1 k (by simpa [K] using hk)
    have hproj2 :
        dyadicDiamondProj (n + 1) (dyadicOddIndexUnit (n + 1) (K + (K - 1 - k))) =
          dyadicDiamondProj (n + 1) (dyadicOddIndexUnit (n + 1) (k + 1 * 2 ^ (n + 1))) := by
      rw [h_reflect_idx, hu_neg, dyadicDiamondProj_neg]
    have hw_refl :
        dyadicUnregWeight O hp d hd χ (n + 1) (2 * (K + (K - 1 - k)) + 1) =
          dyadicUnregWeight O hp d hd χ (n + 1) ((2 * k + 1) + 2 ^ (n + 2)) := by
      have harg : 2 * (K + (K - 1 - k)) + 1 = 2 ^ (n + 3) - ((2 * k + 1) + 2 ^ (n + 2)) := by
        have hstep3 : 2 ^ (n + 3) = 8 * K := by
          dsimp [K]
          ring
        have hstep2 : 2 ^ (n + 2) = 4 * K := by
          dsimp [K]
          ring
        omega
      have hs_lt : (2 * k + 1) + 2 ^ (n + 2) < 2 ^ (n + 3) := by
        have hstep3 : 2 ^ (n + 3) = 8 * K := by
          dsimp [K]
          ring
        have hstep2 : 2 ^ (n + 2) = 4 * K := by
          dsimp [K]
          ring
        omega
      rw [harg]
      exact dyadicUnregWeight_sub_two_pow hp hd hχ_odd hχ_d (n + 1)
        ((2 * k + 1) + 2 ^ (n + 2)) hs_lt
    rw [hproj2, hw_refl]
    have hp1 :
        (TauCeti.FiniteQuotientTower.padicTower 2).t (Nat.le_succ n)
          (dyadicDiamondProj (n + 1) (dyadicOddIndexUnit (n + 1) k)) =
          dyadicDiamondProj n (dyadicOddIndexUnit n k) := by
      rw [← dyadicDiamondProj_unitsMap (Nat.le_succ n),
        unitsMap_dyadicOddIndexUnit (Nat.le_succ n)]
    have hp2 :
        (TauCeti.FiniteQuotientTower.padicTower 2).t (Nat.le_succ n)
          (dyadicDiamondProj (n + 1) (dyadicOddIndexUnit (n + 1) (k + 1 * 2 ^ (n + 1)))) =
          dyadicDiamondProj n (dyadicOddIndexUnit n k) := by
      rw [← dyadicDiamondProj_unitsMap (Nat.le_succ n),
        unitsMap_dyadicOddIndexUnit (Nat.le_succ n), dyadicOddIndexUnit_shift_eq]
    rw [hp1, hp2, ← MonoidAlgebra.single_add, dyadicUnregWeight_succ_add hp hd hχ_d n (2 * k + 1)]
  rw [TauCeti.Iwasawa.mem_levelLimit]
  intro k n hkn
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · simp
    · have hk_le : k ≤ n := Nat.lt_succ_iff.mp hlt
      have hstep : n ≤ n + 1 := Nat.le_succ n
      rw [← TauCeti.Iwasawa.levelTransition_comp_levelTransition 2 O hk_le hstep,
        AlgHom.comp_apply, hsucc n, ih hk_le]

/-- The half-folded unregularized dyadic Stickelberger power series in `O⟦X⟧` attached to an odd
modulus factor `d` and an odd character `χ` modulo `4 * d` with nontrivial `d`-component. -/
noncomputable def dyadicUnregStickelbergerSeries (O : Type*) [CommRing O] [IsDomain O]
    [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    (hp : (2 : O) ∈ maximalIdeal O) (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (hχ_odd : χ (-1) = -1)
    (hχ_d : dyadicCharOddPart d hd χ ≠ 1) : O⟦X⟧ :=
  (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm
    ⟨fun n ↦ dyadicUnregStickelbergerLevel O hp d hd χ n,
      dyadicUnregStickelbergerLevel_mem_levelLimit hp hd hχ_odd hχ_d⟩

/-- The `n`-th level coordinate of `dyadicUnregStickelbergerSeries` is
`dyadicUnregStickelbergerLevel O hp d hd χ n`. -/
@[scoped simp]
theorem levelCoordinate_dyadicUnregStickelbergerSeries (O : Type*) [CommRing O] [IsDomain O]
    [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O]
    (hp : (2 : O) ∈ maximalIdeal O) (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (hχ_odd : χ (-1) = -1)
    (hχ_d : dyadicCharOddPart d hd χ ≠ 1) (n : ℕ) :
    TauCeti.Iwasawa.levelCoordinate hp n
      (dyadicUnregStickelbergerSeries O hp d hd χ hχ_odd hχ_d) =
      dyadicUnregStickelbergerLevel O hp d hd χ n :=
  TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm hp
    ⟨fun k ↦ dyadicUnregStickelbergerLevel O hp d hd χ k,
      dyadicUnregStickelbergerLevel_mem_levelLimit hp hd hχ_odd hχ_d⟩ n

/-! ### 4. Single-Flip Difference Formula and Unconditional `muInvariant = 0` (`d ≥ 3`) -/

/-- Inverse unit scaling factor `χ_d(2 ^ (n + 2))⁻¹` in `O` at level `n`. -/
noncomputable def dyadicOddPartScaleInv {O : Type*} [CommRing O] (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (n : ℕ) : O :=
  dyadicCharOddPart d hd χ
    (((ZMod.unitOfCoprime (2 ^ (n + 2))
      ((Nat.coprime_two_left.mpr hd).pow_left (n + 2)))⁻¹ : (ZMod d)ˣ) : ZMod d)

/-- `dyadicOddPartScaleInv` multiplies `χ_d((2 : ZMod d) ^ (n + 2))` to `1`. -/
theorem dyadicOddPartScaleInv_mul_two_pow {O : Type*} [CommRing O] (d : ℕ) (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (n : ℕ) :
    dyadicOddPartScaleInv d hd χ n *
      dyadicCharOddPart d hd χ ((2 : ZMod d) ^ (n + 2)) = 1 := by
  unfold dyadicOddPartScaleInv
  let u2 : (ZMod d)ˣ :=
    ZMod.unitOfCoprime (2 ^ (n + 2)) ((Nat.coprime_two_left.mpr hd).pow_left (n + 2))
  have hu2 : (u2 : ZMod d) = (2 : ZMod d) ^ (n + 2) := by
    simp [u2]
  rw [← hu2, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]

private theorem shifted_char_sum_sub_one_zero {O : Type*} [CommRing O] [IsDomain O]
    {d : ℕ} (hd : Odd d) {χ : MulChar (ZMod (4 * d)) O}
    (hχ_d : dyadicCharOddPart d hd χ ≠ 1) :
    (∑ j ∈ Finset.range d,
      (j : O) * dyadicCharOddPart d hd χ ((j : ZMod d) - 1)) -
    (∑ j ∈ Finset.range d,
      (j : O) * dyadicCharOddPart d hd χ (j : ZMod d)) =
      - (d : O) * dyadicCharOddPart d hd χ (-1) := by
  obtain ⟨q, rfl⟩ := hd
  set χ_d := dyadicCharOddPart (2 * q + 1) ⟨q, rfl⟩ χ
  have h_orth : ∑ z : ZMod (2 * q + 1), χ_d z = 0 := MulChar.sum_eq_zero_of_ne_one hχ_d
  have hrange_orth : ∑ j ∈ Finset.range (2 * q + 1), χ_d (j : ZMod (2 * q + 1)) = 0 := by
    rw [← h_orth]
    refine Finset.sum_bij (fun j _ ↦ (j : ZMod (2 * q + 1))) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
      (fun z _ ↦ ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩)
      (fun _ _ ↦ rfl)
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at hv
  have h2q : ((2 * q : ℕ) : ZMod (2 * q + 1)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    have h1 : ((2 * q : ℕ) : ZMod (2 * q + 1)) + 1 = ((2 * q + 1 : ℕ) : ZMod (2 * q + 1)) := by
      push_cast
      rfl
    rw [h1, ZMod.natCast_self]
  rw [Finset.sum_range_succ, h2q] at hrange_orth
  have hs1 :
      ∑ j ∈ Finset.range (2 * q + 1), (j : O) * χ_d ((j : ZMod (2 * q + 1)) - 1) =
        (∑ i ∈ Finset.range (2 * q), (i : O) * χ_d (i : ZMod (2 * q + 1))) +
          (∑ i ∈ Finset.range (2 * q), χ_d (i : ZMod (2 * q + 1))) := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    rw [add_sub_cancel_right]
    ring
  have hs0 :
      ∑ j ∈ Finset.range (2 * q + 1), (j : O) * χ_d (j : ZMod (2 * q + 1)) =
        (∑ i ∈ Finset.range (2 * q), (i : O) * χ_d (i : ZMod (2 * q + 1))) +
          ((2 * q : ℕ) : O) * χ_d (-1) := by
    rw [Finset.sum_range_succ, h2q]
  rw [hs1, hs0]
  push_cast
  linear_combination hrange_orth

private theorem dyadicUnregWeight_scaled_at_unit_mul {O : Type*} [CommRing O]
    [IsLocalRing O] (hp : (2 : O) ∈ maximalIdeal O) {d : ℕ} (hd : Odd d)
    (χ : MulChar (ZMod (4 * d)) O) (η' : ℤ_[2]ˣ) (n : ℕ) :
    let u : ℤ_[2]ˣ := dyadicOddUnit ℤ_[2] padicTwo_mem_maximalIdeal d hd * η'
    let s_n := (u : ℤ_[2]).appr (n + 2)
    let k_n := (d * (η' : ℤ_[2]).appr (n + 2)) / 2 ^ (n + 2)
    dyadicOddPartScaleInv d hd χ n * dyadicUnregWeight O hp d hd χ n s_n =
      (((dyadicOddUnit O hp d hd)⁻¹ : Oˣ) : O) *
        dyadicCharFourPart d hd χ ((d : ZMod 4) * ((η' : ℤ_[2]).appr 2 : ZMod 4)) *
        (∑ j ∈ Finset.range d,
          (j : O) * dyadicCharOddPart d hd χ ((j : ZMod d) - (k_n : ZMod d))) := by
  intro u s_n k_n
  set a_n := (η' : ℤ_[2]).appr (n + 2)
  have hu_val : (u : ℤ_[2]) = (d : ℤ_[2]) * (η' : ℤ_[2]) := by
    dsimp [u]
    rw [coe_dyadicOddUnit]
  have hs_mod : s_n = (d * a_n) % 2 ^ (n + 2) := by
    have hm := PadicInt.appr_mul_modEq (d : ℤ_[2]) (η' : ℤ_[2]) (n + 2)
    rw [← hu_val, PadicInt.appr_natCast] at hm
    have hm2 : s_n % 2 ^ (n + 2) = (d * a_n) % 2 ^ (n + 2) := by
      rw [Nat.ModEq] at hm
      rw [hm, Nat.mod_mul_mod]
    rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt (u : ℤ_[2]) (n + 2))] at hm2
  have hdiv : 2 ^ (n + 2) * k_n + s_n = d * a_n := by
    dsimp [k_n]
    rw [hs_mod]
    exact Nat.div_add_mod (d * a_n) (2 ^ (n + 2))
  have ha_mod4 : a_n % 4 = (η' : ℤ_[2]).appr 2 := by
    change (η' : ℤ_[2]).appr (n + 2) % 2 ^ 2 = (η' : ℤ_[2]).appr 2
    exact PadicInt.appr_mod_pow (η' : ℤ_[2]) (Nat.le_add_left 2 n)
  rw [dyadicUnregWeight_def, ← mul_assoc,
    mul_comm (dyadicOddPartScaleInv d hd χ n) (((dyadicOddUnit O hp d hd)⁻¹ : Oˣ) : O),
    mul_assoc, Finset.mul_sum]
  have hterm :
      ∀ j ∈ Finset.range d,
        dyadicOddPartScaleInv d hd χ n *
          ((j : O) * χ ((s_n + j * 2 ^ (n + 2) : ℕ) : ZMod (4 * d))) =
        dyadicCharFourPart d hd χ ((d : ZMod 4) * ((η' : ℤ_[2]).appr 2 : ZMod 4)) *
          ((j : O) * dyadicCharOddPart d hd χ ((j : ZMod d) - (k_n : ZMod d))) := by
    intro j _
    rw [dyadicChar_natCast_eq_mul d hd χ]
    have h4_arg :
        ((s_n + j * 2 ^ (n + 2) : ℕ) : ZMod 4) =
          (d : ZMod 4) * ((η' : ℤ_[2]).appr 2 : ZMod 4) := by
      have h1 : ((s_n + j * 2 ^ (n + 2) : ℕ) : ZMod 4) = (s_n : ZMod 4) := by
        have hexp : s_n + j * 2 ^ (n + 2) = s_n + 4 * (j * 2 ^ n) := by ring
        rw [hexp, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      have h2 : ((2 ^ (n + 2) * k_n + s_n : ℕ) : ZMod 4) = ((d * a_n : ℕ) : ZMod 4) :=
        congrArg Nat.cast hdiv
      have h3 : ((2 ^ (n + 2) * k_n : ℕ) : ZMod 4) = 0 := by
        have hexp : 2 ^ (n + 2) * k_n = 4 * (2 ^ n * k_n) := by ring
        rw [hexp, Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [Nat.cast_add, h3, zero_add] at h2
      have h4 : (a_n : ZMod 4) = ((η' : ℤ_[2]).appr 2 : ZMod 4) := by
        rw [← Nat.mod_add_div a_n 4, ha_mod4, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_self, zero_mul, add_zero]
      rw [h1, h2, Nat.cast_mul, h4]
    have hd_arg :
        ((s_n + j * 2 ^ (n + 2) : ℕ) : ZMod d) =
          (2 : ZMod d) ^ (n + 2) * ((j : ZMod d) - (k_n : ZMod d)) := by
      have h1 : ((2 ^ (n + 2) * k_n + s_n : ℕ) : ZMod d) = ((d * a_n : ℕ) : ZMod d) :=
        congrArg Nat.cast hdiv
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_mul, ZMod.natCast_self, zero_mul] at h1
      push_cast
      linear_combination h1
    rw [h4_arg, hd_arg, map_mul (dyadicCharOddPart d hd χ)]
    have hinv := dyadicOddPartScaleInv_mul_two_pow d hd χ n
    calc
      dyadicOddPartScaleInv d hd χ n *
          ((j : O) * (dyadicCharFourPart d hd χ ((d : ZMod 4) * ↑((η' : ℤ_[2]).appr 2)) *
            (dyadicCharOddPart d hd χ ((2 : ZMod d) ^ (n + 2)) *
              dyadicCharOddPart d hd χ (↑j - ↑k_n)))) =
        (dyadicOddPartScaleInv d hd χ n *
          dyadicCharOddPart d hd χ ((2 : ZMod d) ^ (n + 2))) *
          (dyadicCharFourPart d hd χ ((d : ZMod 4) * ↑((η' : ℤ_[2]).appr 2)) *
            ((j : O) * dyadicCharOddPart d hd χ (↑j - ↑k_n))) := by ring
      _ = dyadicCharFourPart d hd χ ((d : ZMod 4) * ↑((η' : ℤ_[2]).appr 2)) *
            ((j : O) * dyadicCharOddPart d hd χ (↑j - ↑k_n)) := by rw [hinv, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_assoc]

/-- Single-flip cross-level difference formula: if `η' : ℤ_[2]ˣ` visits sector `0` at level `n₀`
and sector `1` at level `n₁`, then the unit-normalized difference of the corresponding group-ring
coefficients of `dyadicUnregStickelbergerSeries` equals `-χ₄(d * η'.appr 2) * χ_d(-1)`. -/
theorem dyadicUnreg_crossLevel_sub_eq_neg_unit
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    {d : ℕ} (hd : Odd d) {χ : MulChar (ZMod (4 * d)) O}
    (hχ_odd : χ (-1) = -1) (hχ_d : dyadicCharOddPart d hd χ ≠ 1)
    (η' : ℤ_[2]ˣ) {n₀ n₁ : ℕ}
    (hk0 : (d * (η' : ℤ_[2]).appr (n₀ + 2)) / 2 ^ (n₀ + 2) = 0)
    (hk1 : (d * (η' : ℤ_[2]).appr (n₁ + 2)) / 2 ^ (n₁ + 2) = 1) :
    let u : ℤ_[2]ˣ := dyadicOddUnit ℤ_[2] padicTwo_mem_maximalIdeal d hd * η'
    let g := fun n ↦ dyadicDiamondProj n (PadicInt.unitsToZModPow (n + 2) u)
    let F := dyadicUnregStickelbergerSeries O hp d hd χ hχ_odd hχ_d
    dyadicOddPartScaleInv d hd χ n₁ * (TauCeti.Iwasawa.levelCoordinate hp n₁ F).coeff (g n₁) -
      dyadicOddPartScaleInv d hd χ n₀ * (TauCeti.Iwasawa.levelCoordinate hp n₀ F).coeff (g n₀) =
      - dyadicCharFourPart d hd χ ((d : ZMod 4) * ((η' : ℤ_[2]).appr 2 : ZMod 4)) *
        dyadicCharOddPart d hd χ (-1) := by
  intro u g F
  have hc_eq :
      ∀ n : ℕ,
        (TauCeti.Iwasawa.levelCoordinate hp n F).coeff (g n) =
          dyadicUnregWeight O hp d hd χ n ((u : ℤ_[2]).appr (n + 2)) := by
    intro n
    dsimp [F, g]
    rw [levelCoordinate_dyadicUnregStickelbergerSeries,
      coeff_dyadicUnregStickelbergerLevel_diamond hp hd hχ_odd hχ_d n]
    have hval :
        ((PadicInt.unitsToZModPow (n + 2) u : (ZMod (2 ^ (n + 2)))ˣ) :
          ZMod (2 ^ (n + 2))).val = (u : ℤ_[2]).appr (n + 2) := by
      simp [PadicInt.val_toZModPow_eq_appr]
    rw [hval]
  rw [hc_eq n₁, hc_eq n₀]
  have hs_n1 := dyadicUnregWeight_scaled_at_unit_mul hp hd χ η' n₁
  have hs_n0 := dyadicUnregWeight_scaled_at_unit_mul hp hd χ η' n₀
  dsimp at hs_n1 hs_n0
  rw [hk1] at hs_n1
  rw [hk0] at hs_n0
  change dyadicOddPartScaleInv d hd χ n₁ *
      dyadicUnregWeight O hp d hd χ n₁
        (((dyadicOddUnit ℤ_[2] padicTwo_mem_maximalIdeal d hd : ℤ_[2]) * (η' : ℤ_[2])).appr
          (n₁ + 2)) -
    dyadicOddPartScaleInv d hd χ n₀ *
      dyadicUnregWeight O hp d hd χ n₀
        (((dyadicOddUnit ℤ_[2] padicTwo_mem_maximalIdeal d hd : ℤ_[2]) * (η' : ℤ_[2])).appr
          (n₀ + 2)) = _
  rw [hs_n1, hs_n0]
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero]
  rw [← mul_sub, shifted_char_sum_sub_one_zero hd hχ_d]
  have hinv := inv_mul_dyadicOddUnit O hp d hd
  calc
    (((dyadicOddUnit O hp d hd)⁻¹ : Oˣ) : O) *
        dyadicCharFourPart d hd χ ((d : ZMod 4) * ↑((η' : ℤ_[2]).appr 2)) *
        (-(d : O) * dyadicCharOddPart d hd χ (-1)) =
      -((((dyadicOddUnit O hp d hd)⁻¹ : Oˣ) : O) * (d : O)) *
        dyadicCharFourPart d hd χ ((d : ZMod 4) * ↑((η' : ℤ_[2]).appr 2)) *
        dyadicCharOddPart d hd χ (-1) := by ring
    _ = - dyadicCharFourPart d hd χ ((d : ZMod 4) * ↑((η' : ℤ_[2]).appr 2)) *
          dyadicCharOddPart d hd χ (-1) := by rw [hinv, neg_one_mul]

/-- Under the hypotheses of `dyadicUnreg_crossLevel_sub_eq_neg_unit`, the unit-normalized
cross-level difference is a unit of `O`. -/
theorem isUnit_dyadicUnreg_crossLevel_sub
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    {d : ℕ} (hd : Odd d) {χ : MulChar (ZMod (4 * d)) O}
    (hχ_odd : χ (-1) = -1) (hχ_d : dyadicCharOddPart d hd χ ≠ 1)
    (η' : ℤ_[2]ˣ) {n₀ n₁ : ℕ}
    (hk0 : (d * (η' : ℤ_[2]).appr (n₀ + 2)) / 2 ^ (n₀ + 2) = 0)
    (hk1 : (d * (η' : ℤ_[2]).appr (n₁ + 2)) / 2 ^ (n₁ + 2) = 1) :
    let u : ℤ_[2]ˣ := dyadicOddUnit ℤ_[2] padicTwo_mem_maximalIdeal d hd * η'
    let g := fun n ↦ dyadicDiamondProj n (PadicInt.unitsToZModPow (n + 2) u)
    let F := dyadicUnregStickelbergerSeries O hp d hd χ hχ_odd hχ_d
    IsUnit
      (dyadicOddPartScaleInv d hd χ n₁ * (TauCeti.Iwasawa.levelCoordinate hp n₁ F).coeff (g n₁) -
        dyadicOddPartScaleInv d hd χ n₀ *
          (TauCeti.Iwasawa.levelCoordinate hp n₀ F).coeff (g n₀)) := by
  intro u g F
  have hdiff := dyadicUnreg_crossLevel_sub_eq_neg_unit O hp hd hχ_odd hχ_d η' hk0 hk1
  dsimp at hdiff
  change IsUnit (dyadicOddPartScaleInv d hd χ n₁ * _ - dyadicOddPartScaleInv d hd χ n₀ * _)
  rw [hdiff]
  set v4 : ZMod 4 := (d : ZMod 4) * ((η' : ℤ_[2]).appr 2 : ZMod 4)
  have hodd_eta : Odd ((η' : ℤ_[2]).appr 2) := by
    have hval :
        ((PadicInt.unitsToZModPow (0 + 2) η' : (ZMod (2 ^ (0 + 2)))ˣ) :
          ZMod (2 ^ (0 + 2))).val = (η' : ℤ_[2]).appr (0 + 2) := by
      rw [PadicInt.coe_unitsToZModPow_apply (0 + 2) η', PadicInt.val_toZModPow_eq_appr]
    change Odd ((η' : ℤ_[2]).appr (0 + 2))
    rw [← hval]
    exact unit_val_odd_dyadic 0 (PadicInt.unitsToZModPow (0 + 2) η')
  have hv4_sq : v4 * v4 = 1 := by
    have hcop4 : Nat.Coprime (d * (η' : ℤ_[2]).appr 2) 4 := by
      have hcd : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hd
      have hce : Nat.Coprime ((η' : ℤ_[2]).appr 2) 2 := Nat.coprime_two_right.mpr hodd_eta
      exact (Nat.Coprime.mul_left hcd hce).pow_right 2
    let u4 : (ZMod 4)ˣ := ZMod.unitOfCoprime (d * (η' : ℤ_[2]).appr 2) hcop4
    have hu4_sq : ∀ x : (ZMod 4)ˣ, (x : ZMod 4) * (x : ZMod 4) = 1 := by decide
    have hv4_eq : v4 = (u4 : ZMod 4) := by
      dsimp [v4, u4]
      simp
    rw [hv4_eq]
    exact hu4_sq u4
  set w : O := - dyadicCharFourPart d hd χ v4 * dyadicCharOddPart d hd χ (-1)
  refine isUnit_iff_exists_inv.mpr ⟨w, ?_⟩
  have h1 : dyadicCharFourPart d hd χ v4 * dyadicCharFourPart d hd χ v4 = 1 := by
    rw [← map_mul, hv4_sq, map_one]
  have h2 : dyadicCharOddPart d hd χ (-1) * dyadicCharOddPart d hd χ (-1) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  calc
    w * w =
        (dyadicCharFourPart d hd χ v4 * dyadicCharFourPart d hd χ v4) *
          (dyadicCharOddPart d hd χ (-1) * dyadicCharOddPart d hd χ (-1)) := by
      dsimp [w]
      ring
    _ = 1 := by rw [h1, h2, one_mul]

/-- Explicit odd natural number `1 + 2 ^ (d + 2) * (2 ^ (d + 2) / d + 1)` witnessing both
sector `0` at level `n₀ = d` and sector `1` at level `n₁ = 2 * d + 2` for every odd `d ≥ 3`. -/
def dyadicSectorWitnessNat (d : ℕ) : ℕ :=
  1 + 2 ^ (d + 2) * (2 ^ (d + 2) / d + 1)

/-- `dyadicSectorWitnessNat d` is odd for every `d : ℕ`. -/
theorem odd_dyadicSectorWitnessNat (d : ℕ) : Odd (dyadicSectorWitnessNat d) := by
  refine ⟨2 ^ (d + 1) * (2 ^ (d + 2) / d + 1), ?_⟩
  unfold dyadicSectorWitnessNat
  ring

/-- The explicit `2`-adic unit in `ℤ_[2]ˣ` obtained by casting `dyadicSectorWitnessNat d`. -/
noncomputable def dyadicSectorWitnessUnit (d : ℕ) : ℤ_[2]ˣ :=
  dyadicOddUnit ℤ_[2] padicTwo_mem_maximalIdeal
    (dyadicSectorWitnessNat d) (odd_dyadicSectorWitnessNat d)

/-- Coercing `dyadicSectorWitnessUnit d` to `ℤ_[2]` yields `(dyadicSectorWitnessNat d : ℤ_[2])`. -/
@[scoped simp]
theorem coe_dyadicSectorWitnessUnit (d : ℕ) :
    ((dyadicSectorWitnessUnit d : ℤ_[2]ˣ) : ℤ_[2]) = (dyadicSectorWitnessNat d : ℤ_[2]) :=
  coe_dyadicOddUnit ℤ_[2] padicTwo_mem_maximalIdeal
    (dyadicSectorWitnessNat d) (odd_dyadicSectorWitnessNat d)

/-- For every `d ≥ 3`, `dyadicSectorWitnessUnit d` simultaneously lands in sector `0` at
level `n₀ = d` and sector `1` at level `n₁ = 2 * d + 2`. -/
theorem dyadicSectorWitnessUnit_sectors {d : ℕ} (hd3 : 3 ≤ d) :
    (d * (dyadicSectorWitnessUnit d : ℤ_[2]).appr (d + 2)) / 2 ^ (d + 2) = 0 ∧
      (d * (dyadicSectorWitnessUnit d : ℤ_[2]).appr ((2 * d + 2) + 2)) /
        2 ^ ((2 * d + 2) + 2) = 1 := by
  set B := 2 ^ (d + 2)
  have hd_lt_B : d < B := by
    have h1 : d < 2 ^ d := d.lt_two_pow_self
    have h2 : 2 ^ d < 2 ^ (d + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact lt_trans h1 h2
  have hd1_lt_B : d + 1 < B := by
    have h1 : d < 2 ^ d := d.lt_two_pow_self
    have h2 : 4 * 2 ^ d = B := by
      dsimp [B]
      ring
    omega
  rw [coe_dyadicSectorWitnessUnit]
  have happr0 : ((dyadicSectorWitnessNat d : ℤ_[2])).appr (d + 2) = 1 := by
    rw [PadicInt.appr_natCast]
    unfold dyadicSectorWitnessNat
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 1 < B)]
  have hB2_eq : 2 ^ ((2 * d + 2) + 2) = B * B := by
    dsimp [B]
    ring
  set q := B / d
  set r := B % d
  have hdivB : d * q + r = B := Nat.div_add_mod B d
  have hr_lt : r < d := Nat.mod_lt B (by omega)
  have hdq1 : d * (q + 1) = d * q + d := by ring
  have hdt_gt : B < d * (q + 1) := by linarith
  have hdt_le : d * (q + 1) ≤ B + d := by linarith
  have hdA_ge : B * B ≤ d * dyadicSectorWitnessNat d := by
    have hexp : d * dyadicSectorWitnessNat d = d + B * (d * (q + 1)) := by
      unfold dyadicSectorWitnessNat
      dsimp [B, q]
      ring
    have hBB : B * (B + 1) ≤ B * (d * (q + 1)) := Nat.mul_le_mul_left B hdt_gt
    nlinarith
  have hdA_lt : d * dyadicSectorWitnessNat d < 2 * (B * B) := by
    have hexp : d * dyadicSectorWitnessNat d = d + B * (d * (q + 1)) := by
      unfold dyadicSectorWitnessNat
      dsimp [B, q]
      ring
    have hBB1 : B * (d * (q + 1)) ≤ B * (B + d) := Nat.mul_le_mul_left B hdt_le
    have hBB2 : (d + 1) * B < B * B := Nat.mul_lt_mul_of_pos_right hd1_lt_B (by positivity)
    nlinarith
  have hA_lt_B2 : dyadicSectorWitnessNat d < B * B := by nlinarith
  have happr1 :
      ((dyadicSectorWitnessNat d : ℤ_[2])).appr ((2 * d + 2) + 2) =
        dyadicSectorWitnessNat d := by
    rw [PadicInt.appr_natCast, hB2_eq, Nat.mod_eq_of_lt hA_lt_B2]
  refine ⟨?_, ?_⟩
  · rw [happr0, mul_one]
    exact Nat.div_eq_of_lt hd_lt_B
  · rw [happr1, hB2_eq]
    have hsub_lt : d * dyadicSectorWitnessNat d - B * B < B * B := by omega
    have hsplit :
        d * dyadicSectorWitnessNat d = (d * dyadicSectorWitnessNat d - B * B) + (B * B) * 1 := by
      omega
    have hB2_pos : 0 < B * B := by positivity
    rw [hsplit, Nat.add_mul_div_left _ _ hB2_pos, Nat.div_eq_of_lt hsub_lt, zero_add]

/-- **Unconditional dyadic Ferrero–Washington vanishing (`d ≥ 3` odd)**: over any complete DVR `O`
with `(2 : O) ∈ maximalIdeal O`, for every odd `d` and every odd multiplicative character `χ`
modulo `4 * d` with nontrivial `d`-component `dyadicCharOddPart d hd χ ≠ 1`, the unregularized
half-folded dyadic Stickelberger series has `muInvariant = 0`. -/
theorem muInvariant_dyadicUnregStickelbergerSeries
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (2 : O) ∈ maximalIdeal O)
    (d : ℕ) (hd : Odd d) (χ : MulChar (ZMod (4 * d)) O)
    (hχ_odd : χ (-1) = -1) (hχ_d : dyadicCharOddPart d hd χ ≠ 1) :
    (dyadicUnregStickelbergerSeries O hp d hd χ hχ_odd hχ_d).muInvariant = 0 := by
  have hd3 : 3 ≤ d := three_le_of_oddPart_ne_one hd hχ_d
  obtain ⟨hk0, hk1⟩ := dyadicSectorWitnessUnit_sectors hd3
  have hu := isUnit_dyadicUnreg_crossLevel_sub O hp hd hχ_odd hχ_d
    (dyadicSectorWitnessUnit d) hk0 hk1
  dsimp at hu
  exact muInvariant_eq_zero_of_isUnit_crossLevel_sub hp hu

/-! ### 5. Concrete `ℤ_[2]` Character Witnesses and Regularizer Unit Sharpness -/

/-- The unique odd Dirichlet character modulo `4 = 4 * 1` over any commutative ring `R`, sending
`1 ↦ 1`, `3 ↦ -1`, and `0, 2 ↦ 0`. -/
def dyadicChiFour (R : Type*) [CommRing R] : MulChar (ZMod (4 * 1)) R where
  toFun x := ((if x.val = 1 then (1 : ℤ) else if x.val = 3 then -1 else 0 : ℤ) : R)
  map_one' := by
    have h1 : ((1 : ZMod (4 * 1)).val) = 1 := by decide
    simp [h1]
  map_mul' x y := by
    let f : ZMod (4 * 1) → ℤ := fun z ↦
      if z.val = 1 then 1 else if z.val = 3 then -1 else 0
    have hmulZ : ∀ a b : ZMod (4 * 1), f (a * b) = f a * f b := by decide
    change (f (x * y) : R) = (f x : R) * (f y : R)
    rw [hmulZ x y, Int.cast_mul]
  map_nonunit' a ha := by
    let f : ZMod (4 * 1) → ℤ := fun z ↦
      if z.val = 1 then 1 else if z.val = 3 then -1 else 0
    have hnuZ : ∀ z : ZMod (4 * 1), ¬ IsUnit z → f z = 0 := by decide
    change (f a : R) = 0
    rw [hnuZ a ha, Int.cast_zero]

/-- `dyadicChiFour R` evaluates to `1` at `1`. -/
@[scoped simp]
theorem dyadicChiFour_one (R : Type*) [CommRing R] :
    dyadicChiFour R 1 = 1 :=
  map_one (dyadicChiFour R)

/-- `dyadicChiFour R` is odd (`χ(-1) = -1`). -/
@[scoped simp]
theorem dyadicChiFour_neg_one (R : Type*) [CommRing R] :
    dyadicChiFour R (-1) = -1 := by
  have hv : ((-1 : ZMod (4 * 1)).val) = 3 := by decide
  change ((if (-1 : ZMod (4 * 1)).val = 1 then (1 : ℤ)
    else if (-1 : ZMod (4 * 1)).val = 3 then -1 else 0 : ℤ) : R) = -1
  rw [hv]
  simp

/-- Concrete `ℤ_[2]` witness for Regime A (`d = 1`, conductor `4`, `c = 3`): the Stickelberger
series of `dyadicChiFour ℤ_[2]` over `ℤ_[2]` has `muInvariant = 0`. -/
theorem muInvariant_dyadicStickelbergerSeries_padicInt_chiFour :
    (dyadicStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 1 odd_one
      (dyadicChiFour ℤ_[2]) (dyadicChiFour_neg_one ℤ_[2]) 1 (by decide)).muInvariant = 0 :=
  muInvariant_dyadicStickelbergerSeries_conductor_four ℤ_[2] padicTwo_mem_maximalIdeal
    (dyadicChiFour ℤ_[2]) (dyadicChiFour_neg_one ℤ_[2])

/-- The odd Dirichlet character modulo `12 = 4 * 3` induced by the nontrivial quadratic character
modulo `3`, sending `1, 7 ↦ 1`, `5, 11 ↦ -1`, and non-units to `0`. -/
def dyadicChiTwelve (R : Type*) [CommRing R] : MulChar (ZMod (4 * 3)) R where
  toFun x :=
    ((if x.val = 1 ∨ x.val = 7 then (1 : ℤ)
      else if x.val = 5 ∨ x.val = 11 then -1 else 0 : ℤ) : R)
  map_one' := by
    have h1 : ((1 : ZMod (4 * 3)).val) = 1 := by decide
    simp [h1]
  map_mul' x y := by
    let f : ZMod (4 * 3) → ℤ := fun z ↦
      if z.val = 1 ∨ z.val = 7 then 1 else if z.val = 5 ∨ z.val = 11 then -1 else 0
    have hmulZ : ∀ a b : ZMod (4 * 3), f (a * b) = f a * f b := by decide
    change (f (x * y) : R) = (f x : R) * (f y : R)
    rw [hmulZ x y, Int.cast_mul]
  map_nonunit' a ha := by
    let f : ZMod (4 * 3) → ℤ := fun z ↦
      if z.val = 1 ∨ z.val = 7 then 1 else if z.val = 5 ∨ z.val = 11 then -1 else 0
    have hnuZ : ∀ z : ZMod (4 * 3), ¬ IsUnit z → f z = 0 := by decide
    change (f a : R) = 0
    rw [hnuZ a ha, Int.cast_zero]

/-- `dyadicChiTwelve R` evaluates to `1` at `1`. -/
@[scoped simp]
theorem dyadicChiTwelve_one (R : Type*) [CommRing R] :
    dyadicChiTwelve R 1 = 1 :=
  map_one (dyadicChiTwelve R)

/-- `dyadicChiTwelve R` is odd (`χ(-1) = -1`). -/
@[scoped simp]
theorem dyadicChiTwelve_neg_one (R : Type*) [CommRing R] :
    dyadicChiTwelve R (-1) = -1 := by
  have hv : ((-1 : ZMod (4 * 3)).val) = 11 := by decide
  change ((if (-1 : ZMod (4 * 3)).val = 1 ∨ (-1 : ZMod (4 * 3)).val = 7 then (1 : ℤ)
    else if (-1 : ZMod (4 * 3)).val = 5 ∨ (-1 : ZMod (4 * 3)).val = 11 then -1
    else 0 : ℤ) : R) = -1
  rw [hv]
  simp

/-- Over any commutative ring `R` of characteristic zero, `dyadicChiTwelve R` has nontrivial
`3`-component `dyadicCharOddPart 3 _ (dyadicChiTwelve R) ≠ 1`. -/
theorem dyadicCharOddPart_dyadicChiTwelve_ne_one (R : Type*) [CommRing R] [CharZero R] :
    dyadicCharOddPart 3 (by decide) (dyadicChiTwelve R) ≠ 1 := by
  intro h1
  have eval2 := congrArg (fun ψ : MulChar (ZMod 3) R ↦ ψ (-1)) h1
  have h1_neg : (1 : MulChar (ZMod 3) R) (-1) = 1 :=
    MulChar.one_apply (Units.isUnit (-1 : (ZMod 3)ˣ))
  have hc4 : dyadicCharFourPart 3 (by decide) (dyadicChiTwelve R) (-1) = 1 := by
    let e := ZMod.chineseRemainder
      ((Nat.coprime_two_left.mpr (by decide : Odd 3)).pow_left 2)
    have he7 : e.symm (-1, 1) = ((7 : ℕ) : ZMod (4 * 3)) := by
      apply e.injective
      rw [RingEquiv.apply_symm_apply, map_natCast]
      decide
    change dyadicChiTwelve R (e.symm (-1, 1)) = 1
    rw [he7]
    have hv7 : (((7 : ℕ) : ZMod (4 * 3)).val) = 7 := by decide
    change ((if ((7 : ℕ) : ZMod (4 * 3)).val = 1 ∨ ((7 : ℕ) : ZMod (4 * 3)).val = 7 then (1 : ℤ)
      else if ((7 : ℕ) : ZMod (4 * 3)).val = 5 ∨ ((7 : ℕ) : ZMod (4 * 3)).val = 11 then -1
      else 0 : ℤ) : R) = 1
    rw [hv7]
    simp
  have hprod := dyadicChar_neg_one_eq_mul 3 (by decide) (dyadicChiTwelve R)
  rw [dyadicChiTwelve_neg_one, hc4, eval2, h1_neg, one_mul] at hprod
  have h2z : (2 : R) = 0 := by linear_combination -hprod
  exact two_ne_zero h2z

/-- Concrete `ℤ_[2]` witness for Regime B (`d = 3`, modulus `12`): the unregularized half-folded
dyadic Stickelberger series of `dyadicChiTwelve ℤ_[2]` over `ℤ_[2]` has `muInvariant = 0`. -/
theorem muInvariant_dyadicUnregStickelbergerSeries_padicInt_chiTwelve :
    (dyadicUnregStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
      (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2])
      (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])).muInvariant = 0 :=
  muInvariant_dyadicUnregStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal
    3 (by decide) (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2])
    (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])

/-- At `d = 3` (`dyadicChiTwelve ℤ_[2]`), `dyadicUnregStickelbergerSeries` is a unit of
`ℤ_[2]⟦X⟧` (its constant coefficient equals `-(3 : ℤ_[2])⁻¹ ∈ ℤ_[2]ˣ`). -/
theorem isUnit_dyadicUnregStickelbergerSeries_padicInt_chiTwelve :
    IsUnit (dyadicUnregStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
      (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2])
      (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  set G := dyadicUnregStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
    (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2])
    (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2])
  have h0 :=
    TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff padicTwo_mem_maximalIdeal G
  rw [levelCoordinate_dyadicUnregStickelbergerSeries] at h0
  have hc0 := congrArg (fun x ↦ x.coeff 1) h0
  have hc0_eq :
      constantCoeff G =
        (dyadicUnregStickelbergerLevel ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
          (dyadicChiTwelve ℤ_[2]) 0).coeff 1 := by
    simpa using hc0.symm
  rw [hc0_eq]
  have hg1 : dyadicDiamondProj 0 (dyadicOddIndexUnit 0 0) = 1 :=
    dyadicDiamondProj_zero (dyadicOddIndexUnit 0 0)
  rw [← hg1, coeff_dyadicUnregStickelbergerLevel_diamond padicTwo_mem_maximalIdeal (by decide)
    (dyadicChiTwelve_neg_one ℤ_[2]) (dyadicCharOddPart_dyadicChiTwelve_ne_one ℤ_[2]) 0]
  have hv0 : ((dyadicOddIndexUnit 0 0 : (ZMod (2 ^ (0 + 2)))ˣ) : ZMod (2 ^ (0 + 2))).val = 1 := by
    decide
  rw [hv0, dyadicUnregWeight_def]
  have hsum :
      ∑ j ∈ Finset.range 3,
        (j : ℤ_[2]) * dyadicChiTwelve ℤ_[2] ((1 + j * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)) = -1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hc5 : dyadicChiTwelve ℤ_[2] ((1 + 1 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)) = -1 := by
      have hv5 : (((1 + 1 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)).val) = 5 := by decide
      change ((if ((1 + 1 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)).val = 1 ∨ _ then (1 : ℤ)
        else if ((1 + 1 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)).val = 5 ∨ _ then -1
        else 0 : ℤ) : ℤ_[2]) = -1
      rw [hv5]
      simp
    have hc9 : dyadicChiTwelve ℤ_[2] ((1 + 2 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)) = 0 := by
      have hv9 : (((1 + 2 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)).val) = 9 := by decide
      change ((if ((1 + 2 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)).val = 1 ∨
          ((1 + 2 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)).val = 7 then (1 : ℤ)
        else if ((1 + 2 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)).val = 5 ∨
          ((1 + 2 * 2 ^ (0 + 2) : ℕ) : ZMod (4 * 3)).val = 11 then -1
        else 0 : ℤ) : ℤ_[2]) = 0
      rw [hv9]
      simp
    rw [hc5, hc9]
    simp
  rw [hsum, mul_neg_one]
  exact ((dyadicOddUnit ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide))⁻¹).isUnit.neg

/-- **Sharpness of passing to the unregularized series in Regime B**: at `d = 3` and auxiliary
parameter `m = 2` (`c = 5`, coprime to `12`), `dyadicStickelbergerSeries` for `dyadicChiTwelve`
over `ℤ_[2]` has constant coefficient `2`. -/
theorem constantCoeff_dyadicStickelbergerSeries_padicInt_chiTwelve_five :
    constantCoeff
      (dyadicStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
        (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2]) 2 (by decide)) = 2 := by
  rw [constantCoeff_dyadicStickelbergerSeries, dyadicHalfStickelbergerLevel_def]
  have hr : 3 * 2 ^ 0 = 3 := by norm_num
  rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hw0 : dyadicRegWeight (3 * 2 ^ (0 + 2)) 2 (2 * 0 + 1) = 2 := by decide
  have hw2 : dyadicRegWeight (3 * 2 ^ (0 + 2)) 2 (2 * 2 + 1) = 0 := by decide
  have hc0 : dyadicChiTwelve ℤ_[2] ((2 * 0 + 1 : ℕ) : ZMod (4 * 3)) = 1 := by
    simp
  have hc1 : dyadicChiTwelve ℤ_[2] ((2 * 1 + 1 : ℕ) : ZMod (4 * 3)) = 0 :=
    MulChar.map_nonunit _ (by decide)
  rw [dyadicDiamondProj_zero, hw0, hw2, hc0, hc1]
  simp

/-- Consequently, unlike `dyadicUnregStickelbergerSeries`, the regularized series
`dyadicStickelbergerSeries` for `dyadicChiTwelve` at `c = 5` is **not** a unit in `ℤ_[2]⟦X⟧`
(the `c = 5` regularizer introduces a non-unit factor at `X = 0` in residue characteristic `2`). -/
theorem not_isUnit_dyadicStickelbergerSeries_padicInt_chiTwelve_five :
    ¬ IsUnit
      (dyadicStickelbergerSeries ℤ_[2] padicTwo_mem_maximalIdeal 3 (by decide)
        (dyadicChiTwelve ℤ_[2]) (dyadicChiTwelve_neg_one ℤ_[2]) 2 (by decide)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,
    constantCoeff_dyadicStickelbergerSeries_padicInt_chiTwelve_five]
  exact (mem_maximalIdeal (2 : ℤ_[2])).mp padicTwo_mem_maximalIdeal

end Iwasawa.DigitMuVanishing
