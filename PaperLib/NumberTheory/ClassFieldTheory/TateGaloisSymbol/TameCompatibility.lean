/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.ClassFieldTheory.Local.TameSymbol
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Basic
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Formula
public import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
public import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
public import TauCeti.RingTheory.Henselian.Teichmuller
import Mathlib.RingTheory.Norm.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.FieldTheory.Kummer.Extension
import TauCeti.NumberTheory.ClassFieldTheory.Local.Quadratic
import TauCeti.NumberTheory.HilbertSymbol.NormSubgroup
import TauCeti.NumberTheory.LocalField.Frobenius
import TauCeti.NumberTheory.LocalField.PowerSubgroup.Basic
import TauCeti.NumberTheory.LocalField.UnitsDecomposition
import TauCeti.NumberTheory.LocalField.Unramified.Coordinate
import TauCeti.NumberTheory.LocalField.Unramified.Maximal
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Local Tame Compatibility of the Galois Symbol Away from `p`

For a nonarchimedean local field `K` with valuation ring `𝒪[K]`, maximal ideal `𝓂[K]`, finite
residue field `𝓀[K]` of cardinality `q = Nat.card 𝓀[K]`, and normalized discrete valuation
`localOrd K : Kˣ → ℤ`, this module develops the local discrete valuation tame symbol
`localTameSymbol K : Kˣ → Kˣ → 𝓀[K]ˣ` and proves its exact compatibility with the cohomological
local symbol, the Artin-normalized degree-`m` norm-residue symbol, and the quadratic Hilbert symbol
whenever the exponent `m` (in particular `m = p ^ n`) is coprime to `ringChar 𝓀[K]`.

## Main declarations

* `TateTameCompat.localOrd`, `TateTameCompat.unitResidue`, `TateTameCompat.localTameSymbol`:
  additively normalized valuation, unit reduction, and discrete valuation tame symbol with
  bimultiplicativity, antisymmetry, and Steinberg relation
  `TateTameCompat.localTameSymbol_eq_one_of_add_eq_one`.
* `TateTameCompat.tamePowerChar`, `TateTameCompat.tamePowerChar_eq_one_iff_mem_powerSubgroup`:
  the Kummer power character `x ↦ x ^ ((Nat.card F - 1) / m)` and its `m`-th power kernel.
* `TateTameCompat.residueRootsEquiv`, `TateTameCompat.residueRootsHom`: Henselian reduction of
  `m`-th roots of unity away from `ringChar 𝓀[K]` and divisibility `m ∣ Nat.card 𝓀[K] - 1`.
* `TateTameCompat.tame_unit_vanishing_prime_pow`: simultaneous vanishing of `localTameSymbol` and
  cohomological `localSymbol` on `unitFiltration K 0` for `m = p ^ n` away from `p`.
* `TateTameCompat.residueRootsHom_normResidueSymbol_eq_tamePowerChar`,
  `TateTameCompat.residueRootsHom_normResidueSymbol_prime_pow`: exact tame factorization of
  `TauCeti.normResidueSymbol K m a b` as `(localTameSymbol K b a) ^ ((Nat.card 𝓀[K] - 1) / m)`.
* `TateTameCompat.hilbertSymbol_eq_quadraticChar_localTameSymbol`: odd-residue `p = 2` Hilbert
  symbol formula via `quadraticChar 𝓀[K] (localTameSymbol K a b)`.
* `TateTameCompat.padicThree_tame_nontrivial`,
  `TateTameCompat.padicTwo_wild_unit_unit_counterexample`,
  `TateTameCompat.padicTwo_not_tame_factorization`: ternary witness at `(2, 3)` over `ℚ_[3]` and
  wild-ramification sharpness counterexample at `(-1, -1)` over `ℚ_[2]`.

## References

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Ch. XIV, §3.
* J. Tate, *Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), 257–274.
-/

public section

noncomputable section

namespace PaperLib.TateGaloisSymbol.TateTameCompat

open IsLocalRing ValuativeRel IntermediateField Polynomial
open TauCeti TauCeti.ClassFieldTheory

/-! ### Normalized valuation, unit reduction, and the local tame symbol -/

section LocalTameSymbol

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The additively normalized discrete valuation `ord_K : Kˣ → ℤ` of a nonarchimedean local field,
sending every uniformizer to `1` and vanishing on `unitFiltration K 0`. -/
@[expose]
def localOrd (a : Kˣ) : ℤ :=
  (normalizedValuation K a).toAdd

@[simp]
theorem localOrd_one : localOrd K 1 = 0 := by simp [localOrd]

@[simp]
theorem localOrd_mul (a b : Kˣ) : localOrd K (a * b) = localOrd K a + localOrd K b := by
  simp [localOrd]

@[simp]
theorem localOrd_inv (a : Kˣ) : localOrd K a⁻¹ = -localOrd K a := by simp [localOrd]

@[simp]
theorem localOrd_pow (a : Kˣ) (k : ℕ) : localOrd K (a ^ k) = k * localOrd K a := by simp [localOrd]

@[simp]
theorem localOrd_zpow (a : Kˣ) (r : ℤ) : localOrd K (a ^ r) = r * localOrd K a := by
  simp [localOrd]

@[simp]
theorem localOrd_neg (a : Kˣ) : localOrd K (-a) = localOrd K a := by simp [localOrd]

variable {K} in
/-- An element of `Kˣ` has normalized additive order `0` if and only if it lies in the valuation
unit group `unitFiltration K 0`. -/
theorem localOrd_eq_zero_iff_mem_unitFiltration_zero (a : Kˣ) :
    localOrd K a = 0 ↔ a ∈ unitFiltration K 0 := by
  rw [localOrd, toAdd_eq_zero, normalizedValuation_eq_one_iff, mem_unitFiltration_zero]

variable {K} in
/-- Every uniformizer of `K` has normalized additive order `1`. -/
theorem localOrd_of_isUniformizer {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    localOrd K ϖ = 1 := by
  rw [localOrd, (isUniformizer_def ϖ).mp hϖ, toAdd_ofAdd]

/-- The canonical reduction homomorphism `unitFiltration K 0 →* 𝓀[K]ˣ` sending a valuation unit to
its residue class modulo `𝓂[K]`. -/
@[expose]
def unitResidue : unitFiltration K 0 →* 𝓀[K]ˣ :=
  (Units.map (residue 𝒪[K] : 𝒪[K] →* 𝓀[K])).comp unitFiltrationZeroEquivIntegerUnits.toMonoidHom

variable {K} in
/-- The underlying residue-field element of `unitResidue K u` agrees with the residue modulo `𝓂[K]`
of any element `y : 𝒪[K]` representing `u` in `K`. -/
theorem coe_unitResidue_of_coe_eq (u : unitFiltration K 0) (y : 𝒪[K])
    (hy : (y : K) = ((u : Kˣ) : K)) :
    ((unitResidue K u : 𝓀[K]ˣ) : 𝓀[K]) = residue 𝒪[K] y := by
  have heq : (unitFiltrationZeroEquivIntegerUnits u : 𝒪[K]) = y :=
    Subtype.ext ((coe_unitFiltrationZeroEquivIntegerUnits u).trans hy.symm)
  simp only [unitResidue, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Units.coe_map,
    MonoidHom.coe_ofClass, heq]

variable {K} in
/-- A valuation unit lies in the kernel of `unitResidue K` if and only if it belongs to the
principal unit subgroup `unitFiltration K 1`. -/
theorem unitResidue_eq_one_iff_mem_unitFiltration_one (u : unitFiltration K 0) :
    unitResidue K u = 1 ↔ (u : Kˣ) ∈ unitFiltration K 1 := by
  let u₀ : 𝒪[K]ˣ := unitFiltrationZeroEquivIntegerUnits u
  have hu : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u₀ = (u : Kˣ) :=
    Units.ext (coe_unitFiltrationZeroEquivIntegerUnits u)
  rw [← hu, mem_unitFiltration_one_iff_residue_eq_one]
  simp only [unitResidue, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Units.ext_iff,
    Units.coe_map, MonoidHom.coe_ofClass, Units.val_one]
  rfl

/-- For any `a b : Kˣ`, the cross-power `a ^ ord_K(b) * b ^ (-ord_K(a))` has normalized additive
order zero and therefore lies in `unitFiltration K 0`. -/
theorem tameRatio_mem_unitFiltration_zero (a b : Kˣ) :
    a ^ localOrd K b * b ^ (-localOrd K a) ∈ unitFiltration K 0 := by
  rw [← localOrd_eq_zero_iff_mem_unitFiltration_zero, localOrd_mul, localOrd_zpow, localOrd_zpow]
  ring

/-- The local discrete valuation tame symbol `T_K(a, b) ∈ 𝓀[K]ˣ` on a nonarchimedean local field:
`(-1)^(ord_K(a) * ord_K(b)) * res_K(a ^ ord_K(b) * b ^ (-ord_K(a)))`. -/
@[expose]
def localTameSymbol (a b : Kˣ) : 𝓀[K]ˣ :=
  (-1 : 𝓀[K]ˣ) ^ (localOrd K a * localOrd K b) *
    unitResidue K ⟨a ^ localOrd K b * b ^ (-localOrd K a), tameRatio_mem_unitFiltration_zero K a b⟩

private lemma neg_one_zpow_inv {G : Type*} [Group G] [HasDistribNeg G] (n : ℤ) :
    ((-1 : G) ^ n)⁻¹ = (-1 : G) ^ n := by
  have h1 : (-1 : G)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  rw [← inv_zpow, h1]

private lemma neg_one_zpow_neg {G : Type*} [Group G] [HasDistribNeg G] (n : ℤ) :
    (-1 : G) ^ (-n) = (-1 : G) ^ n := by rw [zpow_neg, neg_one_zpow_inv]

private lemma neg_one_zpow_even {G : Type*} [Group G] [HasDistribNeg G] {n : ℤ} (hn : Even n) :
    (-1 : G) ^ n = 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hsq : (-1 : G) ^ (2 : ℤ) = 1 := by rw [zpow_two, neg_mul_neg, one_mul]
  rw [← two_mul, zpow_mul, hsq, one_zpow]

/-- The local tame symbol is multiplicative in its first argument. -/
theorem localTameSymbol_mul_left (a a' b : Kˣ) :
    localTameSymbol K (a * a') b = localTameSymbol K a b * localTameSymbol K a' b := by
  have hsub :
      (⟨(a * a') ^ localOrd K b * b ^ (-localOrd K (a * a')),
        tameRatio_mem_unitFiltration_zero K (a * a') b⟩ : unitFiltration K 0) =
      ⟨a ^ localOrd K b * b ^ (-localOrd K a), tameRatio_mem_unitFiltration_zero K a b⟩ *
      ⟨a' ^ localOrd K b * b ^ (-localOrd K a'), tameRatio_mem_unitFiltration_zero K a' b⟩ := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, localOrd_mul, mul_zpow, neg_add, zpow_add]
    ac_rfl
  simp only [localTameSymbol]
  rw [hsub, map_mul, localOrd_mul, add_mul, zpow_add, mul_mul_mul_comm]

/-- Antisymmetry of the local tame symbol: `T_K(b, a) = T_K(a, b)⁻¹`. -/
theorem localTameSymbol_symm (a b : Kˣ) :
    localTameSymbol K b a = (localTameSymbol K a b)⁻¹ := by
  have hsub :
      (⟨b ^ localOrd K a * a ^ (-localOrd K b),
        tameRatio_mem_unitFiltration_zero K b a⟩ : unitFiltration K 0) =
      (⟨a ^ localOrd K b * b ^ (-localOrd K a),
        tameRatio_mem_unitFiltration_zero K a b⟩ : unitFiltration K 0)⁻¹ := by
    apply Subtype.ext
    simp only [Subgroup.coe_inv, mul_inv_rev, zpow_neg, inv_inv]
  simp only [localTameSymbol]
  rw [hsub, map_inv, mul_inv, neg_one_zpow_inv, mul_comm (localOrd K b) (localOrd K a)]

/-- The local tame symbol is multiplicative in its second argument. -/
theorem localTameSymbol_mul_right (a b b' : Kˣ) :
    localTameSymbol K a (b * b') = localTameSymbol K a b * localTameSymbol K a b' := by
  rw [← inv_inj, ← localTameSymbol_symm K a (b * b'), localTameSymbol_mul_left, mul_inv,
    ← localTameSymbol_symm K a b, ← localTameSymbol_symm K a b']

@[simp]
theorem localTameSymbol_one_left (b : Kˣ) : localTameSymbol K 1 b = 1 := by
  apply mul_left_cancel (a := localTameSymbol K 1 b)
  rw [← localTameSymbol_mul_left, one_mul, mul_one]

@[simp]
theorem localTameSymbol_one_right (a : Kˣ) : localTameSymbol K a 1 = 1 := by
  rw [localTameSymbol_symm, localTameSymbol_one_left, inv_one]

/-- Integer powers pull out of the first argument of `localTameSymbol`. -/
theorem localTameSymbol_zpow_left (a b : Kˣ) (r : ℤ) :
    localTameSymbol K (a ^ r) b = localTameSymbol K a b ^ r := by
  let f : Kˣ →* 𝓀[K]ˣ :=
    { toFun := fun x ↦ localTameSymbol K x b
      map_one' := localTameSymbol_one_left K b
      map_mul' := fun x y ↦ localTameSymbol_mul_left K x y b }
  exact map_zpow f a r

/-- Integer powers pull out of the second argument of `localTameSymbol`. -/
theorem localTameSymbol_zpow_right (a b : Kˣ) (r : ℤ) :
    localTameSymbol K a (b ^ r) = localTameSymbol K a b ^ r := by
  let f : Kˣ →* 𝓀[K]ˣ :=
    { toFun := fun y ↦ localTameSymbol K a y
      map_one' := localTameSymbol_one_right K a
      map_mul' := fun x y ↦ localTameSymbol_mul_right K a x y }
  exact map_zpow f b r

variable {K} in
/-- Unit-unit vanishing of the local tame symbol: if `a, b ∈ unitFiltration K 0`, then
`localTameSymbol K a b = 1`. -/
theorem localTameSymbol_eq_one_of_mem_unitFiltration_zero {a b : Kˣ}
    (ha : a ∈ unitFiltration K 0) (hb : b ∈ unitFiltration K 0) :
    localTameSymbol K a b = 1 := by
  have hoa : localOrd K a = 0 := (localOrd_eq_zero_iff_mem_unitFiltration_zero a).mpr ha
  have hob : localOrd K b = 0 := (localOrd_eq_zero_iff_mem_unitFiltration_zero b).mpr hb
  have hsub :
      (⟨a ^ localOrd K b * b ^ (-localOrd K a),
        tameRatio_mem_unitFiltration_zero K a b⟩ : unitFiltration K 0) = 1 := by
    apply Subtype.ext
    simp [hoa, hob]
  unfold localTameSymbol
  rw [hsub, hoa, zero_mul, zpow_zero, map_one, one_mul]

variable {K} in
/-- On a valuation unit `a ∈ unitFiltration K 0` and a uniformizer `ϖ`, the local tame symbol
evaluates to the residue of `a`: `T_K(a, ϖ) = res_K(a)`. -/
theorem localTameSymbol_unit_uniformizer {a ϖ : Kˣ}
    (ha : a ∈ unitFiltration K 0) (hϖ : IsUniformizer K ϖ) :
    localTameSymbol K a ϖ = unitResidue K ⟨a, ha⟩ := by
  have hoa : localOrd K a = 0 := (localOrd_eq_zero_iff_mem_unitFiltration_zero a).mpr ha
  have hoϖ : localOrd K ϖ = 1 := localOrd_of_isUniformizer hϖ
  have hsub :
      (⟨a ^ localOrd K ϖ * ϖ ^ (-localOrd K a),
        tameRatio_mem_unitFiltration_zero K a ϖ⟩ : unitFiltration K 0) = ⟨a, ha⟩ := by
    apply Subtype.ext
    simp [hoa, hoϖ]
  unfold localTameSymbol
  rw [hsub, hoa, zero_mul, zpow_zero, one_mul]

variable {K} in
/-- On a uniformizer `ϖ` and a valuation unit `b ∈ unitFiltration K 0`, the local tame symbol
evaluates to `(res_K(b))⁻¹`. -/
theorem localTameSymbol_uniformizer_unit {ϖ b : Kˣ}
    (hϖ : IsUniformizer K ϖ) (hb : b ∈ unitFiltration K 0) :
    localTameSymbol K ϖ b = (unitResidue K ⟨b, hb⟩)⁻¹ := by
  rw [localTameSymbol_symm, localTameSymbol_unit_uniformizer hb hϖ]

variable {K} in
/-- On a uniformizer `ϖ` paired with itself, `T_K(ϖ, ϖ) = -1`. -/
theorem localTameSymbol_uniformizer_self {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    localTameSymbol K ϖ ϖ = -1 := by
  have hoϖ : localOrd K ϖ = 1 := localOrd_of_isUniformizer hϖ
  have hsub :
      (⟨ϖ ^ localOrd K ϖ * ϖ ^ (-localOrd K ϖ),
        tameRatio_mem_unitFiltration_zero K ϖ ϖ⟩ : unitFiltration K 0) = 1 := by
    apply Subtype.ext
    simp [hoϖ]
  unfold localTameSymbol
  rw [hsub, hoϖ, mul_one, zpow_one, map_one, mul_one]

private lemma localTameSymbol_eq_one_left_of_mem_unitFiltration_one {u b : Kˣ}
    (hu1 : u ∈ unitFiltration K 1) :
    localTameSymbol K u b = 1 := by
  have hu0 : u ∈ unitFiltration K 0 := unitFiltration_antitone (Nat.zero_le 1) hu1
  have hou : localOrd K u = 0 := (localOrd_eq_zero_iff_mem_unitFiltration_zero u).mpr hu0
  have hres : unitResidue K ⟨u, hu0⟩ = 1 :=
    (unitResidue_eq_one_iff_mem_unitFiltration_one ⟨u, hu0⟩).mpr hu1
  have hsub :
      (⟨u ^ localOrd K b * b ^ (-localOrd K u),
        tameRatio_mem_unitFiltration_zero K u b⟩ : unitFiltration K 0) =
      ⟨u, hu0⟩ ^ localOrd K b := by
    apply Subtype.ext
    simp [hou]
  unfold localTameSymbol
  rw [hsub, hou, zero_mul, zpow_zero, one_mul, map_zpow, hres, one_zpow]

private lemma one_sub_mem_unitFiltration_one_of_localOrd_pos {x b : Kˣ}
    (hx : 0 < localOrd K x) (hb : (b : K) = 1 - (x : K)) :
    b ∈ unitFiltration K 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hϖ : normalizedValuation K (Units.mk0 (π : K) (fun h ↦ hπ.ne_zero (Subtype.ext h))) =
      Multiplicative.ofAdd 1 := normalizedValuation_irreducible hπ
  have hv : valuation K (x : K) ≤ valuation K (π : K) ^ (1 : ℤ) :=
    (le_toAdd_normalizedValuation_iff_valuation_le_zpow hϖ 1 x).mp hx
  rw [mem_unitFiltration_iff_valuation_sub_one_le one_ne_zero hπ]
  have hdiff : (b : K) - 1 = -(x : K) := by
    rw [hb]
    ring
  rw [hdiff, Valuation.map_neg, pow_one]
  simpa using hv

/-- For every `a : Kˣ`, `T_K(a, -a) = 1`. -/
theorem localTameSymbol_neg_self (a : Kˣ) : localTameSymbol K a (-a) = 1 := by
  let α : ℤ := localOrd K a
  have hneg1 : (-1 : Kˣ) ∈ unitFiltration K 0 :=
    rootsOfUnity_le_unitFiltration_zero K two_ne_zero (by simp)
  have hres_neg1 : unitResidue K ⟨-1, hneg1⟩ = -1 := by
    apply Units.ext
    simpa using coe_unitResidue_of_coe_eq (⟨-1, hneg1⟩ : unitFiltration K 0) (-1 : 𝒪[K]) (by simp)
  have hsub :
      (⟨a ^ localOrd K (-a) * (-a) ^ (-localOrd K a),
        tameRatio_mem_unitFiltration_zero K a (-a)⟩ : unitFiltration K 0) =
      ⟨-1, hneg1⟩ ^ (-α) := by
    apply Subtype.ext
    have hna : (-a : Kˣ) = (-1 : Kˣ) * a := by
      ext
      simp
    simp only [localOrd_neg, Subgroup.coe_zpow, α]
    rw [hna, mul_zpow, mul_left_comm (a ^ localOrd K a), zpow_neg a, mul_inv_cancel, mul_one]
  unfold localTameSymbol
  rw [hsub, localOrd_neg, map_zpow, hres_neg1, neg_one_zpow_neg, ← zpow_add]
  apply neg_one_zpow_even
  rcases Int.even_or_odd α with hα | hα
  · exact (hα.mul_right α).add hα
  · exact (hα.mul hα).add_odd hα

/-- Diagonal identity for the local tame symbol: `T_K(a, a) = T_K(-1, a)`. -/
theorem localTameSymbol_self (a : Kˣ) :
    localTameSymbol K a a = localTameSymbol K (-1) a := by
  have ha : a = (-1 : Kˣ) * (-a) := by
    ext
    simp
  calc
    localTameSymbol K a a = localTameSymbol K a ((-1 : Kˣ) * (-a)) :=
      congrArg (localTameSymbol K a) ha
    _ = localTameSymbol K a (-1) * localTameSymbol K a (-a) :=
      localTameSymbol_mul_right K a (-1) (-a)
    _ = localTameSymbol K a (-1) := by rw [localTameSymbol_neg_self, mul_one]
    _ = (localTameSymbol K (-1) a)⁻¹ := localTameSymbol_symm K (-1) a
    _ = localTameSymbol K (-1) a := by
      have hsq : localTameSymbol K (-1) a ^ (2 : ℤ) = 1 := by
        rw [← localTameSymbol_zpow_left]
        have h1 : (-1 : Kˣ) ^ (2 : ℤ) = 1 := by
          ext
          simp
        rw [h1, localTameSymbol_one_left]
      rw [zpow_two] at hsq
      exact inv_eq_of_mul_eq_one_right hsq

variable {K} in
/-- **Steinberg relation for the local tame symbol**: if `a, b ∈ Kˣ` satisfy `a + b = 1` in `K`,
then `localTameSymbol K a b = 1`. -/
theorem localTameSymbol_eq_one_of_add_eq_one {a b : Kˣ} (hab : (a : K) + b = 1) :
    localTameSymbol K a b = 1 := by
  rcases lt_trichotomy (localOrd K a) 0 with ha_neg | ha_zero | ha_pos
  · have hainv_pos : 0 < localOrd K a⁻¹ := by
      rw [localOrd_inv]
      omega
    have hu_ne : (1 : K) - (a⁻¹ : Kˣ) ≠ 0 := by
      intro h0
      have ha_eq : a⁻¹ = 1 := Units.ext (sub_eq_zero.mp h0).symm
      rw [ha_eq, localOrd_one] at hainv_pos
      exact lt_irrefl 0 hainv_pos
    let u : Kˣ := Units.mk0 (1 - (a⁻¹ : Kˣ)) hu_ne
    have hu1 : u ∈ unitFiltration K 1 :=
      one_sub_mem_unitFiltration_one_of_localOrd_pos K hainv_pos rfl
    have hbu : b = (-a) * u := by
      apply Units.ext
      have hb_eq : (b : K) = 1 - a := by linear_combination hab
      simp only [Units.val_mul, Units.val_neg, u, Units.val_mk0, Units.val_inv_eq_inv_val, hb_eq]
      rw [mul_sub, mul_one, neg_mul, mul_inv_cancel₀ a.ne_zero]
      ring
    rw [hbu, localTameSymbol_mul_right, localTameSymbol_neg_self, one_mul, localTameSymbol_symm,
      localTameSymbol_eq_one_left_of_mem_unitFiltration_one K hu1, inv_one]
  · have ha0 : a ∈ unitFiltration K 0 :=
      (localOrd_eq_zero_iff_mem_unitFiltration_zero a).mp ha_zero
    have ha_int : (a : K) ∈ 𝒪[K] :=
      (mem_integer_iff_toAdd_normalizedValuation_nonneg a).mpr (by rw [← localOrd, ha_zero])
    have hb_eq : (b : K) = 1 - a := by linear_combination hab
    have hb_nonneg : 0 ≤ localOrd K b :=
      (mem_integer_iff_toAdd_normalizedValuation_nonneg b).mp
        (hb_eq ▸ sub_mem (one_mem 𝒪[K]) ha_int)
    rcases eq_or_lt_of_le hb_nonneg with hb_zero | hb_pos
    · exact localTameSymbol_eq_one_of_mem_unitFiltration_zero ha0
        ((localOrd_eq_zero_iff_mem_unitFiltration_zero b).mp hb_zero.symm)
    · have ha1 : a ∈ unitFiltration K 1 :=
        one_sub_mem_unitFiltration_one_of_localOrd_pos K hb_pos (by linear_combination hab)
      exact localTameSymbol_eq_one_left_of_mem_unitFiltration_one K ha1
  · have hb1 : b ∈ unitFiltration K 1 :=
      one_sub_mem_unitFiltration_one_of_localOrd_pos K ha_pos (by linear_combination hab)
    rw [localTameSymbol_symm, localTameSymbol_eq_one_left_of_mem_unitFiltration_one K hb1, inv_one]

end LocalTameSymbol

/-! ### Residue Kummer character and prime-to-`p` roots of unity -/

section ResidueKummer

/-- The Kummer power character `x ↦ x ^ ((Nat.card F - 1) / m)` on the multiplicative group of a
field `F` (primarily used when `F` is a finite residue field). -/
@[expose]
def tamePowerChar (F : Type*) [Field F] (m : ℕ) : Fˣ →* Fˣ :=
  powMonoidHom ((Nat.card F - 1) / m)

@[simp]
theorem tamePowerChar_apply (F : Type*) [Field F] (m : ℕ) (x : Fˣ) :
    tamePowerChar F m x = x ^ ((Nat.card F - 1) / m) := rfl

/-- On a finite field `F` with `m ∣ Nat.card F - 1`, the Kummer power character `tamePowerChar F m`
kills `x ∈ Fˣ` if and only if `x` is an `m`-th power in `Fˣ`. -/
theorem tamePowerChar_eq_one_iff_mem_powerSubgroup {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : m ∣ Nat.card F - 1) (x : Fˣ) :
    tamePowerChar F m x = 1 ↔ x ∈ powerSubgroup Fˣ m := by
  have hN_ne : Nat.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Finite.one_lt_card
  have hcard_units : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  rw [tamePowerChar_apply, mem_powerSubgroup_iff]
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    have htop : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hg]
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top x)
    let k₀ : ℕ := (z % (orderOf g : ℤ)).toNat
    have hg_pos : (0 : ℤ) < orderOf g := by
      rw [hg, hcard_units]
      exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero hN_ne)
    have hgk₀ : g ^ z = g ^ k₀ := by
      rw [← zpow_mod_orderOf, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hg_pos.ne')]
    rw [hgk₀, ← pow_mul] at hx
    have hdvd_ord : orderOf g ∣ k₀ * ((Nat.card F - 1) / m) := orderOf_dvd_iff_pow_eq_one.mpr hx
    have hord_eq : orderOf g = m * ((Nat.card F - 1) / m) :=
      hg.trans (hcard_units.trans (Nat.mul_div_cancel' hm).symm)
    rw [hord_eq] at hdvd_ord
    have hq_ne : (Nat.card F - 1) / m ≠ 0 :=
      (Nat.div_ne_zero_iff_of_dvd hm).mpr ⟨hN_ne, fun h0 ↦ hN_ne (eq_zero_of_zero_dvd (h0 ▸ hm))⟩
    obtain ⟨r, hr⟩ := Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hq_ne) hdvd_ord
    exact ⟨g ^ r, by rw [hgk₀, hr, mul_comm m r, pow_mul]⟩
  · rintro ⟨y, rfl⟩
    rw [← pow_mul, Nat.mul_div_cancel' hm, ← hcard_units]
    exact pow_card_eq_one'

/-- If `p` is prime and `ringChar 𝓀[K] ≠ p`, then `ringChar 𝓀[K]` does not divide `p ^ n`. -/
theorem not_ringChar_dvd_prime_pow (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {p : ℕ} (hp : p.Prime) (hchar : ringChar 𝓀[K] ≠ p) (n : ℕ) :
    ¬ ringChar 𝓀[K] ∣ p ^ n := by
  have hprime : (ringChar 𝓀[K]).Prime := CharP.prime_ringChar 𝓀[K]
  intro hdvd
  exact hchar ((Nat.prime_dvd_prime_iff_eq hprime hp).mp (hprime.dvd_of_dvd_pow hdvd))

/-- Away from `ringChar 𝓀[K]`, reduction modulo `𝓂[K]` identifies the `m`-th roots of unity of `K`
with the `m`-th roots of unity of `𝓀[K]`. -/
@[expose]
def residueRootsEquiv (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m] (hm : ¬ ringChar 𝓀[K] ∣ m) :
    rootsOfUnity m K ≃* rootsOfUnity m 𝓀[K] :=
  (rootsOfUnityMulEquiv 𝒪[K] K m).symm.trans
    (rootsOfUnityEquivResidueField (IsLocalRing.isUnit_natCast_iff_not_dvd.mpr hm))

/-- The injective reduction homomorphism `rootsOfUnity m K →* 𝓀[K]ˣ` away from `ringChar 𝓀[K]`. -/
@[expose]
def residueRootsHom (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m] (hm : ¬ ringChar 𝓀[K] ∣ m) :
    rootsOfUnity m K →* 𝓀[K]ˣ :=
  (rootsOfUnity m 𝓀[K]).subtype.comp (residueRootsEquiv K hm).toMonoidHom

/-- The underlying residue-field value of `residueRootsHom K hm ζ` is `residue 𝒪[K] y` for any
integral lift `y : 𝒪[K]` of `ζ`. -/
theorem coe_residueRootsHom {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m] (hm : ¬ ringChar 𝓀[K] ∣ m)
    (ζ : rootsOfUnity m K) {y : 𝒪[K]} (hy : (y : K) = ((ζ : Kˣ) : K)) :
    ((residueRootsHom K hm ζ : 𝓀[K]ˣ) : 𝓀[K]) = residue 𝒪[K] y := by
  have hsymm : (((rootsOfUnityMulEquiv 𝒪[K] K m).symm ζ : 𝒪[K]ˣ) : 𝒪[K]) = y :=
    Subtype.ext ((algebraMap_rootsOfUnityMulEquiv_symm_apply 𝒪[K] K m ζ).trans hy.symm)
  simp only [residueRootsHom, residueRootsEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.trans_apply, Subgroup.coe_subtype, coe_rootsOfUnityEquivResidueField, hsymm]

/-- Away from `ringChar 𝓀[K]`, the reduction homomorphism `residueRootsHom K hm` is injective. -/
theorem residueRootsHom_injective (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m] (hm : ¬ ringChar 𝓀[K] ∣ m) :
    Function.Injective (residueRootsHom K hm) :=
  Subtype.val_injective.comp (residueRootsEquiv K hm).injective

/-- If `¬ ringChar 𝓀[K] ∣ m` and `K` has enough `m`-th roots of unity, then `m` divides
`Nat.card 𝓀[K] - 1`. -/
theorem dvd_card_residueField_sub_one (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m] [HasEnoughRootsOfUnity K m]
    (hm : ¬ ringChar 𝓀[K] ∣ m) :
    m ∣ Nat.card 𝓀[K] - 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  have hdvd : Nat.card (rootsOfUnity m K) ∣ Nat.card 𝓀[K]ˣ :=
    Subgroup.card_dvd_of_injective (residueRootsHom K hm) (residueRootsHom_injective K hm)
  rwa [hζ.card_rootsOfUnity, Nat.card_units 𝓀[K]] at hdvd

/-- Prime-power specialization: if `p` is prime, `ringChar 𝓀[K] ≠ p`, and `K` contains `p ^ n`
distinct `p ^ n`-th roots of unity, then `p ^ n ∣ Nat.card 𝓀[K] - 1`. -/
theorem prime_pow_dvd_card_residueField_sub_one (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] (n : ℕ)
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p) :
    p ^ n ∣ Nat.card 𝓀[K] - 1 :=
  dvd_card_residueField_sub_one K (not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n)

end ResidueKummer

/-! ### Vanishing of the cohomological Galois symbol on units away from `p` -/

section CohomologicalVanishing

/-- Away from `ringChar 𝓀[K]`, the cohomological local symbol vanishes on pairs of valuation
units. -/
theorem localSymbol_unit_eq_zero_of_not_ringChar_dvd (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    (hm : ¬ ringChar 𝓀[K] ∣ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (tr : continuousCohomology 2 (muNRep m K) ≃+ ZMod m) {a b : Kˣ}
    (ha : a ∈ unitFiltration K 0) (hb : b ∈ unitFiltration K 0) :
    localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K hζ.neZero'.out.isUnit a)
      (kummerClass K hζ.neZero'.out.isUnit b) = 0 :=
  localSymbol_kummerClass_eq_zero_of_mem_unitFiltration hζ tr hm ha hb

/-- **Theorem A (Serre *Local Fields* XIV §3 Prop. 8(i))**: for `m = p ^ n` with `p` prime and
`ringChar 𝓀[K] ≠ p`, both the local tame symbol and the cohomological local symbol vanish on
valuation units `a, b ∈ unitFiltration K 0`. -/
theorem tame_unit_vanishing_prime_pow (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {p n : ℕ} [Fact p.Prime] (hchar : ringChar 𝓀[K] ≠ p)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ n))
    (tr : continuousCohomology 2 (muNRep (p ^ n) K) ≃+ ZMod (p ^ n)) {a b : Kˣ}
    (ha : a ∈ unitFiltration K 0) (hb : b ∈ unitFiltration K 0) :
    localTameSymbol K a b = 1 ∧
      localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit b) = 0 := by
  refine ⟨localTameSymbol_eq_one_of_mem_unitFiltration_zero ha hb, ?_⟩
  exact localSymbol_unit_eq_zero_of_not_ringChar_dvd K
    (not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n) hζ tr ha hb

/-- More generally, away from `ringChar 𝓀[K]`, the cohomological local symbol vanishes whenever `m`
divides the normalized additive valuations of both `a` and `b`. -/
theorem localSymbol_eq_zero_of_dvd_localOrd (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    (hm : ¬ ringChar 𝓀[K] ∣ m) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (tr : continuousCohomology 2 (muNRep m K) ≃+ ZMod m) {a b : Kˣ}
    (ha : (m : ℤ) ∣ localOrd K a) (hb : (m : ℤ) ∣ localOrd K b) :
    localSymbol (kummerCupPairing ζ hζ) tr (kummerClass K hζ.neZero'.out.isUnit a)
      (kummerClass K hζ.neZero'.out.isUnit b) = 0 := by
  have hn : IsUnit (m : K) := hζ.neZero'.out.isUnit
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have hϖ_val : normalizedValuation K ϖ = Multiplicative.ofAdd 1 := (isUniformizer_def ϖ).mp hϖ
  obtain ⟨ra, hra⟩ := ha
  obtain ⟨rb, hrb⟩ := hb
  obtain ⟨ua, hua, ha_eq⟩ : ∃ ua ∈ unitFiltration K 0, a = ua * (ϖ ^ ra) ^ m :=
    ⟨a * ϖ ^ (-(normalizedValuation K a).toAdd), mul_zpow_neg_mem_unitFiltration_zero hϖ_val a, by
      rw [← localOrd, ← zpow_natCast, ← zpow_mul, mul_comm ra (m : ℤ), ← hra, mul_assoc,
        ← zpow_add, neg_add_cancel, zpow_zero, mul_one]⟩
  obtain ⟨ub, hub, hb_eq⟩ : ∃ ub ∈ unitFiltration K 0, b = ub * (ϖ ^ rb) ^ m :=
    ⟨b * ϖ ^ (-(normalizedValuation K b).toAdd), mul_zpow_neg_mem_unitFiltration_zero hϖ_val b, by
      rw [← localOrd, ← zpow_natCast, ← zpow_mul, mul_comm rb (m : ℤ), ← hrb, mul_assoc,
        ← zpow_add, neg_add_cancel, zpow_zero, mul_one]⟩
  have hka : kummerClass K hn ((ϖ ^ ra) ^ m) = 0 :=
    (kummerClass_eq_zero_iff K hn).mpr ((mem_powerSubgroup_iff m).mpr ⟨ϖ ^ ra, rfl⟩)
  have hkb : kummerClass K hn ((ϖ ^ rb) ^ m) = 0 :=
    (kummerClass_eq_zero_iff K hn).mpr ((mem_powerSubgroup_iff m).mpr ⟨ϖ ^ rb, rfl⟩)
  rw [ha_eq, hb_eq, kummerClass_mul, kummerClass_mul, hka, hkb, add_zero, add_zero]
  exact localSymbol_unit_eq_zero_of_not_ringChar_dvd K hm hζ tr hua hub

end CohomologicalVanishing

/-! ### Exact tame factorization of the local norm-residue and Hilbert symbols -/

section NormResidueTameFactorization

private lemma normResidueSymbol_zpow_left {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (a b : Kˣ) (r : ℤ) :
    normResidueSymbol K m (a ^ r) b = normResidueSymbol K m a b ^ r := by
  let f : Kˣ →* rootsOfUnity m K :=
    { toFun := fun x ↦ normResidueSymbol K m x b
      map_one' := normResidueSymbol_one_left b
      map_mul' := fun x y ↦ normResidueSymbol_mul_left x y b }
  exact map_zpow f a r

private lemma normResidueSymbol_zpow_right {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (a b : Kˣ) (r : ℤ) :
    normResidueSymbol K m a (b ^ r) = normResidueSymbol K m a b ^ r := by
  let f : Kˣ →* rootsOfUnity m K :=
    { toFun := fun y ↦ normResidueSymbol K m a y
      map_one' := normResidueSymbol_one_right a
      map_mul' := fun x y ↦ normResidueSymbol_mul_right a x y }
  exact map_zpow f b r

/-- **Uniformizer Eisenstein norm identity**: for any uniformizer `ϖ` of `K` and any `m ≥ 1` with
`HasEnoughRootsOfUnity K m`, `normResidueSymbol K m (-ϖ) ϖ = 1`. -/
theorem normResidueSymbol_neg_self_uniformizer (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m : ℕ) [NeZero m]
    [HasEnoughRootsOfUnity K m] {ϖ : Kˣ} (hϖ : IsUniformizer K ϖ) :
    normResidueSymbol K m (-ϖ) ϖ = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (ϖ : K))
    (NeZero.pos m)
  let M : IntermediateField K (AlgebraicClosure K) := K⟮α⟯
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  have hFin : FiniteDimensional K M := adjoin.finiteDimensional hint
  let s : M := AdjoinSimple.gen K α
  have hs : s ^ m = algebraMap K M (ϖ : K) := Subtype.ext (by simpa [s] using hα)
  have hgen : K⟮s⟯ = ⊤ := adjoin_adjoinSimple_gen_eq_top (F := K) α
  have hGal : IsGalois K M := isGalois_of_pow_eq_of_adjoin_eq_top hζ hs hgen
  have hCyc : IsCyclic Gal(M/K) := isCyclic_of_pow_eq_of_adjoin_eq_top hζ hs hgen
  let _ : CommGroup Gal(M/K) := IsCyclic.commGroup
  obtain ⟨ϖ₀, hϖ₀_irr, hϖ₀_coe⟩ := (isUniformizer_iff_exists_irreducible K ϖ).mp hϖ
  have hirr : Irreducible (X ^ m - C (ϖ : K)) := by
    have h1 := X_pow_sub_C_irreducible_of_irreducible (K := K) hϖ₀_irr (NeZero.ne m)
    rw [show algebraMap 𝒪[K] K ϖ₀ = (ϖ₀ : K) from rfl, hϖ₀_coe] at h1
    exact h1
  have hroot : aeval α (X ^ m - C (ϖ : K)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hα, sub_self]
  have hmin : minpoly K α = X ^ m - C (ϖ : K) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C (ϖ : K) (NeZero.ne m))).symm
  let pb : PowerBasis K M := adjoin.powerBasis hint
  have hpb_gen : pb.gen = s := adjoin.powerBasis_gen hint
  have hpb_dim : pb.dim = m := by rw [adjoin.powerBasis_dim hint, hmin, natDegree_X_pow_sub_C]
  have hmin_s : minpoly K pb.gen = X ^ m - C (ϖ : K) := by
    rw [hpb_gen, ← minpoly.algebraMap_eq (algebraMap M (AlgebraicClosure K)).injective]
    exact hmin
  have hcoeff0 : (X ^ m - C (ϖ : K)).coeff 0 = -(ϖ : K) := by
    simp [coeff_X_pow, Ne.symm (NeZero.ne m)]
  have hnorm_s : Algebra.norm K s = (-1 : K) ^ m * (-(ϖ : K)) := by
    rw [← hpb_gen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hpb_dim, hmin_s, hcoeff0]
  have hnorm_neg_s : Algebra.norm K (-s) = -(ϖ : K) := by
    have hneg1 : (-s : M) = algebraMap K M (-1 : K) * s := by simp
    rw [hneg1, map_mul, Algebra.norm_algebraMap, pb.finrank, hpb_dim, hnorm_s, ← mul_assoc,
      ← mul_pow]
    simp
  have hs_ne : (-s : M) ≠ 0 := by
    intro h0
    rw [neg_eq_zero.mp h0, zero_pow (NeZero.ne m)] at hs
    exact ϖ.ne_zero ((map_eq_zero_iff _ (algebraMap K M).injective).mp hs.symm)
  have hmem_norm : (-ϖ : Kˣ) ∈ normGroup K M :=
    mem_normGroup_iff.mpr ⟨Units.mk0 (-s) hs_ne, by simpa using hnorm_neg_s⟩
  let ι : M →ₐ[K] SeparableClosure K :=
    M.val.codRestrict (separableClosure K (AlgebraicClosure K)).toSubalgebra
      fun z ↦ mem_separableClosure_iff.mpr
        ((Algebra.IsSeparable.isSeparable K z).map M.val M.val.injective)
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure K/K)) (artinMap K (-ϖ))
  have hartin : localArtinMap K M ι (Additive.ofMul (-ϖ)) = 0 :=
    (localArtinMap_eq_zero_iff K M ι (-ϖ)).mpr hmem_norm
  have hres_ab := artinMap_restrict K M ι (-ϖ) σ hσ
  rw [hartin] at hres_ab
  have hof : Group.Abelianization.of (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ)) =
    1 :=
    Additive.ofMul.injective hres_ab.symm
  have hres_one : ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K σ) = 1 :=
    Group.Abelianization.equivOfComm.injective (by simpa using hof)
  have hfix_s : σ α = α := by
    have heval := DFunLike.congr_fun hres_one s
    rw [AlgEquiv.one_apply] at heval
    have hcomm := (ι.restrictNormalHom_commutes (absoluteGaloisGroupRestrictEquiv K σ) s).symm
    rw [heval] at hcomm
    have hcoe := congrArg (fun z : SeparableClosure K ↦ (z : AlgebraicClosure K)) hcomm
    have hιs : ((ι s : SeparableClosure K) : AlgebraicClosure K) = α := rfl
    have hσs := (coe_absoluteGaloisGroupRestrictEquiv_apply K σ (ι s)).symm
    rw [hιs] at hσs hcoe
    exact hσs.trans hcoe
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [algebraMap_normResidueSymbol (-ϖ) ϖ σ hσ hα, hfix_s,
    div_self (ne_zero_of_pow_eq_algebraMap hα)]
  simp

/-- Away from `ringChar 𝓀[K]`, the norm-residue symbol vanishes on pairs of valuation units. -/
theorem normResidueSymbol_eq_one_of_mem_unitFiltration_zero (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (hm : ¬ ringChar 𝓀[K] ∣ m) {u w : Kˣ}
    (hu : u ∈ unitFiltration K 0) (hw : w ∈ unitFiltration K 0) :
    normResidueSymbol K m u w = 1 := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure K/K)) (artinMap K u)
  have hσ_inert : σ ∈ inertiaSubgroup K :=
    mem_inertiaSubgroup_of_mk_eq_artinMap K u ((mem_unitFiltration_zero u).mp hu) σ hσ
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (w : K))
    (NeZero.pos m)
  have hfix : σ β = β :=
    mem_inertiaSubgroup_iff.mp hσ_inert β (mem_maximalUnramifiedExtension_of_pow_eq hm hw hβ)
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [algebraMap_normResidueSymbol u w σ hσ hβ, hfix, div_self (ne_zero_of_pow_eq_algebraMap hβ)]
  simp

/-- Away from `ringChar 𝓀[K]`, the reduction of `normResidueSymbol K m ϖ u` for a uniformizer `ϖ`
and a valuation unit `u` equals `tamePowerChar 𝓀[K] m (unitResidue K ⟨u, hu⟩)`. -/
theorem residueRootsHom_normResidueSymbol_uniformizer_unit (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (hm : ¬ ringChar 𝓀[K] ∣ m) {ϖ u : Kˣ}
    (hϖ : IsUniformizer K ϖ) (hu : u ∈ unitFiltration K 0) :
    residueRootsHom K hm (normResidueSymbol K m ϖ u) =
      tamePowerChar 𝓀[K] m (unitResidue K ⟨u, hu⟩) := by
  have hdvd : m ∣ Nat.card 𝓀[K] - 1 := dvd_card_residueField_sub_one K hm
  have hmu : IsUnit (m : 𝒪[K]) := IsLocalRing.isUnit_natCast_iff_not_dvd.mpr hm
  let ζv := unitFiltrationZeroEquivProd K ⟨u, hu⟩
  have hu_split : u = (ζv.1 : Kˣ) * (ζv.2 : Kˣ) := by
    have h1 := coe_unitFiltrationZeroEquivProd_symm_apply K ζv
    rw [ContinuousMulEquiv.symm_apply_apply] at h1
    simpa using h1
  obtain ⟨c, hc⟩ := unitFiltration_one_le_range_powMonoidHom_of_isUnit hmu ζv.2.2
  rw [powMonoidHom_apply] at hc
  have hsym_eq : normResidueSymbol K m ϖ u = normResidueSymbol K m ϖ (ζv.1 : Kˣ) := by
    rw [hu_split, ← hc, normResidueSymbol_mul_right, normResidueSymbol_pow_right_eq_one, mul_one]
  rw [hsym_eq]
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure K/K)) (artinMap K ϖ)
  let σ' : Field.absoluteGaloisGroup K := σ
  have hσ_frob : IsArithFrobeniusLift K σ' :=
    isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer K hϖ σ' hσ
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap K (AlgebraicClosure K) ((ζv.1 : Kˣ) : K)) (NeZero.pos m)
  have hζ_pow : ((ζv.1 : Kˣ) : K) ^ (Nat.card 𝓀[K] - 1) = 1 := by
    simpa using congrArg Units.val ((mem_rootsOfUnity _ _).mp ζv.1.2)
  have hN_unit : IsUnit ((m * (Nat.card 𝓀[K] - 1) : ℕ) : 𝒪[K]) := by
    rw [Nat.cast_mul]
    exact hmu.mul (by simpa using isUnit_natCast_natCard_pow_sub_one K one_ne_zero)
  have hβ_pow : β ^ (m * (Nat.card 𝓀[K] - 1)) = 1 := by
    rw [pow_mul, hβ, ← map_pow, hζ_pow, map_one]
  have hβ_ur : β ∈ maximalUnramifiedExtension K (AlgebraicClosure K) :=
    mem_maximalUnramifiedExtension_of_pow_eq_one
      (IsLocalRing.isUnit_natCast_iff_not_dvd.mp hN_unit) hβ_pow
  obtain ⟨f, _, hβf⟩ := mem_maximalUnramifiedExtension_iff.mp hβ_ur
  let L := unramifiedExtension K (AlgebraicClosure K) f
  let _ := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L
  let _ := finiteIntermediateFieldTopology K (AlgebraicClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K) L
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L
  have : IsUnramified K L := isUnramified_unramifiedExtension
  have hcoord : unramifiedCoordinate K (σ' : Field.absoluteGaloisGroupAbelianization K) =
      zHat.gen ^ (1 : ℤ) := by
    rw [zpow_one]
    exact (unramifiedCoordinate_mk_eq_gen_iff σ').mpr hσ_frob
  have hσβ_L := apply_of_unramifiedCoordinate_mk_eq_gen_zpow hcoord hβf
  rw [zpow_one] at hσβ_L
  have hN_unit_L : IsUnit ((m * (Nat.card 𝓀[K] - 1) : ℕ) : 𝒪[L]) := by
    simpa using hN_unit.map (algebraMap 𝒪[K] 𝒪[L])
  have hβL_pow : (⟨β, hβf⟩ : L) ^ (m * (Nat.card 𝓀[K] - 1)) = 1 :=
    Subtype.ext (by rw [SubmonoidClass.coe_pow, hβ_pow, OneMemClass.coe_one])
  have hfrob_β := frobeniusAlgEquiv_apply_of_pow_eq_one (K := K) (L := L) hN_unit_L hβL_pow
  have hσβ : σ β = β ^ Nat.card 𝓀[K] :=
    hσβ_L.trans ((congrArg Subtype.val hfrob_β).trans (SubmonoidClass.coe_pow ⟨β, hβf⟩ _))
  have hq_eq : Nat.card 𝓀[K] = m * ((Nat.card 𝓀[K] - 1) / m) + 1 := by
    rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel (Nat.one_le_of_lt Finite.one_lt_card)]
  have hratio : σ β / β =
      algebraMap K (AlgebraicClosure K)
        ((((ζv.1 : Kˣ) ^ ((Nat.card 𝓀[K] - 1) / m) : Kˣ) : K)) := by
    rw [hσβ, congrArg (β ^ ·) hq_eq, pow_succ,
      mul_div_cancel_right₀ _ (ne_zero_of_pow_eq_algebraMap hβ), pow_mul, hβ,
      Units.val_pow_eq_pow_val, map_pow]
  have hval_K : ((normResidueSymbol K m ϖ (ζv.1 : Kˣ) : Kˣ) : K) =
      (((ζv.1 : Kˣ) ^ ((Nat.card 𝓀[K] - 1) / m) : Kˣ) : K) := by
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [algebraMap_normResidueSymbol ϖ (ζv.1 : Kˣ) σ hσ hβ, hratio]
  let α_res : 𝓀[K]ˣ := unitResidue K ⟨u, hu⟩
  have hζ_res : rootsOfUnityAlgebraMulEquivUnitsResidueField 𝒪[K] K ζv.1 = α_res := by
    rw [rootsOfUnityAlgebraMulEquivUnitsResidueField_unitFiltrationZeroEquivProd_apply_fst]
    apply Units.ext
    rw [coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk]
    exact (coe_unitResidue_of_coe_eq ⟨u, hu⟩ (unitFiltrationToIntegerUnits 0 ⟨u, hu⟩ : 𝒪[K])
      (coe_unitFiltrationToIntegerUnits 0 ⟨u, hu⟩)).symm
  have hζ_teich : ((ζv.1 : Kˣ) : K) = ((teichmuller 𝒪[K] α_res : 𝒪[K]ˣ) : K) := by
    have h1 := algebraMap_teichmuller_rootsOfUnityAlgebraMulEquivUnitsResidueField 𝒪[K] K ζv.1
    rw [hζ_res] at h1
    exact h1.symm
  let y : 𝒪[K] := ((teichmuller 𝒪[K] α_res ^ ((Nat.card 𝓀[K] - 1) / m) : 𝒪[K]ˣ) : 𝒪[K])
  have hy : (y : K) = ((normResidueSymbol K m ϖ (ζv.1 : Kˣ) : Kˣ) : K) := by
    rw [hval_K, Units.val_pow_eq_pow_val, hζ_teich]
    simp [y]
  apply Units.ext
  rw [coe_residueRootsHom hm _ hy]
  simp only [y, α_res, Units.val_pow_eq_pow_val, map_pow, residue_teichmuller, tamePowerChar_apply]

/-- Away from `ringChar 𝓀[K]`, the reduction of `normResidueSymbol K m u ϖ` for a valuation unit `u`
and a uniformizer `ϖ` equals `(tamePowerChar 𝓀[K] m (unitResidue K ⟨u, hu⟩))⁻¹`. -/
theorem residueRootsHom_normResidueSymbol_unit_uniformizer (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (hm : ¬ ringChar 𝓀[K] ∣ m) {u ϖ : Kˣ}
    (hu : u ∈ unitFiltration K 0) (hϖ : IsUniformizer K ϖ) :
    residueRootsHom K hm (normResidueSymbol K m u ϖ) =
      (tamePowerChar 𝓀[K] m (unitResidue K ⟨u, hu⟩))⁻¹ := by
  have huϖ : IsUniformizer K (u * ϖ) := by
    rw [isUniformizer_def, map_mul, (normalizedValuation_eq_one_iff u).mpr
      ((mem_unitFiltration_zero u).mp hu), one_mul]
    exact (isUniformizer_def ϖ).mp hϖ
  have h1 := normResidueSymbol_neg_self_uniformizer K m huϖ
  have hneg_uϖ : -(u * ϖ) = u * (-ϖ) := by
    ext
    simp
  rw [hneg_uϖ, normResidueSymbol_mul_left, normResidueSymbol_mul_right,
    normResidueSymbol_mul_right] at h1
  have huu : normResidueSymbol K m u u = 1 :=
    normResidueSymbol_eq_one_of_mem_unitFiltration_zero K hm hu hu
  have hnegϖ_ϖ : normResidueSymbol K m (-ϖ) ϖ = 1 :=
    normResidueSymbol_neg_self_uniformizer K m hϖ
  have hneg1 : (-1 : Kˣ) ∈ unitFiltration K 0 :=
    rootsOfUnity_le_unitFiltration_zero K two_ne_zero (by simp)
  have hnegϖ_u : normResidueSymbol K m (-ϖ) u = normResidueSymbol K m ϖ u := by
    have hsplit : (-ϖ : Kˣ) = (-1 : Kˣ) * ϖ := by
      ext
      simp
    rw [hsplit, normResidueSymbol_mul_left,
      normResidueSymbol_eq_one_of_mem_unitFiltration_zero K hm hneg1 hu, one_mul]
  rw [huu, one_mul, hnegϖ_ϖ, mul_one, hnegϖ_u] at h1
  rw [eq_inv_of_mul_eq_one_left h1, map_inv,
    residueRootsHom_normResidueSymbol_uniformizer_unit K hm hϖ hu]

/-- Away from `ringChar 𝓀[K]`, the reduction of `normResidueSymbol K m ϖ ϖ` for a uniformizer `ϖ`
equals `tamePowerChar 𝓀[K] m (-1)`. -/
theorem residueRootsHom_normResidueSymbol_uniformizer_self (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (hm : ¬ ringChar 𝓀[K] ∣ m) {ϖ : Kˣ}
    (hϖ : IsUniformizer K ϖ) :
    residueRootsHom K hm (normResidueSymbol K m ϖ ϖ) = tamePowerChar 𝓀[K] m (-1 : 𝓀[K]ˣ) := by
  have h1 := normResidueSymbol_neg_self_uniformizer K m hϖ
  have hsplit : (-ϖ : Kˣ) = (-1 : Kˣ) * ϖ := by
    ext
    simp
  rw [hsplit, normResidueSymbol_mul_left] at h1
  have hdiag : normResidueSymbol K m ϖ ϖ = (normResidueSymbol K m (-1) ϖ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right h1).symm
  have hneg1 : (-1 : Kˣ) ∈ unitFiltration K 0 :=
    rootsOfUnity_le_unitFiltration_zero K two_ne_zero (by simp)
  have hres_neg1 : unitResidue K ⟨-1, hneg1⟩ = -1 := by
    apply Units.ext
    simpa using coe_unitResidue_of_coe_eq (⟨-1, hneg1⟩ : unitFiltration K 0) (-1 : 𝒪[K]) (by simp)
  rw [hdiag, map_inv, residueRootsHom_normResidueSymbol_unit_uniformizer K hm hneg1 hϖ, inv_inv,
    hres_neg1]

/-- **Exact Local Tame Compatibility Away from `ringChar 𝓀[K]`** (Serre XIV §3 Prop. 8 & Tate 1976):
for all `a, b ∈ Kˣ`, the reduction of `normResidueSymbol K m a b` in `𝓀[K]ˣ` equals
`tamePowerChar 𝓀[K] m (localTameSymbol K b a)`. -/
theorem residueRootsHom_normResidueSymbol_eq_tamePowerChar (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (hm : ¬ ringChar 𝓀[K] ∣ m) (a b : Kˣ) :
    residueRootsHom K hm (normResidueSymbol K m a b) =
      tamePowerChar 𝓀[K] m (localTameSymbol K b a) := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have hϖ_val : normalizedValuation K ϖ = Multiplicative.ofAdd 1 := (isUniformizer_def ϖ).mp hϖ
  let α : ℤ := localOrd K a
  let β : ℤ := localOrd K b
  obtain ⟨u, hu, ha⟩ : ∃ u ∈ unitFiltration K 0, a = ϖ ^ α * u :=
    ⟨a * ϖ ^ (-α), mul_zpow_neg_mem_unitFiltration_zero hϖ_val a, by
      rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]⟩
  obtain ⟨w, hw, hb⟩ : ∃ w ∈ unitFiltration K 0, b = ϖ ^ β * w :=
    ⟨b * ϖ ^ (-β), mul_zpow_neg_mem_unitFiltration_zero hϖ_val b, by
      rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]⟩
  have hlhs :
      residueRootsHom K hm (normResidueSymbol K m a b) =
        tamePowerChar 𝓀[K] m (-1 : 𝓀[K]ˣ) ^ (α * β) *
          tamePowerChar 𝓀[K] m (unitResidue K ⟨w, hw⟩) ^ α *
          (tamePowerChar 𝓀[K] m (unitResidue K ⟨u, hu⟩))⁻¹ ^ β := by
    rw [ha, hb, normResidueSymbol_mul_left, normResidueSymbol_mul_right,
      normResidueSymbol_mul_right, normResidueSymbol_zpow_left, normResidueSymbol_zpow_right,
      normResidueSymbol_zpow_left, normResidueSymbol_zpow_right, ← zpow_mul, mul_comm β α,
      normResidueSymbol_eq_one_of_mem_unitFiltration_zero K hm hu hw, mul_one,
      map_mul, map_mul, map_zpow, map_zpow, map_zpow,
      residueRootsHom_normResidueSymbol_uniformizer_self K hm hϖ,
      residueRootsHom_normResidueSymbol_uniformizer_unit K hm hϖ hw,
      residueRootsHom_normResidueSymbol_unit_uniformizer K hm hu hϖ]
  have htame :
      localTameSymbol K b a =
        (-1 : 𝓀[K]ˣ) ^ (α * β) * unitResidue K ⟨w, hw⟩ ^ α * (unitResidue K ⟨u, hu⟩)⁻¹ ^ β := by
    rw [hb, ha, localTameSymbol_mul_left, localTameSymbol_mul_right, localTameSymbol_mul_right,
      localTameSymbol_zpow_left, localTameSymbol_zpow_right, localTameSymbol_zpow_left,
      localTameSymbol_zpow_right, ← zpow_mul,
      localTameSymbol_eq_one_of_mem_unitFiltration_zero hw hu, mul_one,
      localTameSymbol_uniformizer_self hϖ, localTameSymbol_uniformizer_unit hϖ hu,
      localTameSymbol_unit_uniformizer hw hϖ, mul_right_comm]
  rw [hlhs, htame, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_inv]

/-- Flipped orientation form of local tame compatibility: the reduction of
`normResidueSymbol K m b a` equals `tamePowerChar 𝓀[K] m (localTameSymbol K a b)`. -/
theorem residueRootsHom_normResidueSymbol_flip_eq_tamePowerChar (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {m : ℕ} [NeZero m]
    [HasEnoughRootsOfUnity K m] (hm : ¬ ringChar 𝓀[K] ∣ m) (a b : Kˣ) :
    residueRootsHom K hm (normResidueSymbol K m b a) =
      tamePowerChar 𝓀[K] m (localTameSymbol K a b) :=
  residueRootsHom_normResidueSymbol_eq_tamePowerChar K hm b a

/-- **Theorem B (Prime-Power `m = p ^ n` Tame Compatibility Away from `p`)**: for any prime `p`
with `ringChar 𝓀[K] ≠ p`, any `n : ℕ` with `[HasEnoughRootsOfUnity K (p ^ n)]`, and all `a b : Kˣ`,
the reduction of `normResidueSymbol K (p ^ n) a b` in `𝓀[K]ˣ` equals
`(localTameSymbol K b a) ^ ((Nat.card 𝓀[K] - 1) / p ^ n)`. -/
theorem residueRootsHom_normResidueSymbol_prime_pow (K : Type) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime] (n : ℕ)
    [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p) (a b : Kˣ) :
    residueRootsHom K (not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n)
        (normResidueSymbol K (p ^ n) a b) =
      localTameSymbol K b a ^ ((Nat.card 𝓀[K] - 1) / p ^ n) :=
  residueRootsHom_normResidueSymbol_eq_tamePowerChar K
    (not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n) a b

/-- Away from `p`, `normResidueSymbol K (p ^ n) a b = 1` if and only if `localTameSymbol K a b` is
a `p ^ n`-th power in `𝓀[K]ˣ`. -/
theorem normResidueSymbol_eq_one_iff_localTameSymbol_mem_powerSubgroup (K : Type) [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime]
    (n : ℕ) [HasEnoughRootsOfUnity K (p ^ n)] (hchar : ringChar 𝓀[K] ≠ p) (a b : Kˣ) :
    normResidueSymbol K (p ^ n) a b = 1 ↔
      localTameSymbol K a b ∈ powerSubgroup 𝓀[K]ˣ (p ^ n) := by
  have hm := not_ringChar_dvd_prime_pow K (Fact.out : p.Prime) hchar n
  have hdvd := prime_pow_dvd_card_residueField_sub_one K n hchar
  rw [← (residueRootsHom_injective K hm).eq_iff, map_one,
    residueRootsHom_normResidueSymbol_eq_tamePowerChar K hm a b,
    tamePowerChar_eq_one_iff_mem_powerSubgroup hdvd, localTameSymbol_symm, inv_mem_iff]

end NormResidueTameFactorization

/-! ### Odd-residue `p = 2` Hilbert symbol formula via the tame symbol -/

section OddResidueHilbert

private lemma isUnit_two_of_ringChar_ne_two {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) :
    IsUnit (2 : 𝒪[K]) := by
  have hndvd : ¬ ringChar 𝓀[K] ∣ 2 := fun hdvd ↦
    hchar ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar 𝓀[K]) Nat.prime_two).mp hdvd)
  exact_mod_cast IsLocalRing.isUnit_natCast_iff_not_dvd.mpr hndvd

private lemma int_units_zpow_neg (s : ℤˣ) (n : ℤ) : s ^ (-n) = s ^ n := by
  have hinv : s⁻¹ = s := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · rfl
    · rfl
  rw [zpow_neg, ← inv_zpow, hinv]

/-- **Theorem C (Odd-Residue Hilbert Symbol Formula, Teichmüller Sign Form)**: over a
nonarchimedean local field of odd residue characteristic (`ringChar 𝓀[K] ≠ 2`), the quadratic
Hilbert symbol `(a, b)_K` equals `oddResidueSign (teichmuller 𝒪[K] (localTameSymbol K a b))`. -/
theorem hilbertSymbol_eq_oddResidueSign_localTameSymbol (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) (a b : Kˣ) :
    hilbertSymbol a b =
      TauCeti.Units.oddResidueSign (teichmuller 𝒪[K] (localTameSymbol K a b)) := by
  have h2 : IsUnit (2 : 𝒪[K]) := isUnit_two_of_ringChar_ne_two hchar
  let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer K
  have hϖ_val : normalizedValuation K ϖ = Multiplicative.ofAdd 1 := (isUniformizer_def ϖ).mp hϖ
  let α : ℤ := localOrd K a
  let β : ℤ := localOrd K b
  obtain ⟨ua, ha'⟩ : ∃ ua : unitFiltration K 0, a = ϖ ^ α * (ua : Kˣ) :=
    ⟨⟨a * ϖ ^ (-α), mul_zpow_neg_mem_unitFiltration_zero hϖ_val a⟩, by
      rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]⟩
  obtain ⟨ub, hb'⟩ : ∃ ub : unitFiltration K 0, b = ϖ ^ β * (ub : Kˣ) :=
    ⟨⟨b * ϖ ^ (-β), mul_zpow_neg_mem_unitFiltration_zero hϖ_val b⟩, by
      rw [mul_left_comm, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]⟩
  let u : 𝒪[K]ˣ := unitFiltrationZeroEquivIntegerUnits ua
  let v : 𝒪[K]ˣ := unitFiltrationZeroEquivIntegerUnits ub
  have hu_map : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u = (ua : Kˣ) :=
    Units.ext (coe_unitFiltrationZeroEquivIntegerUnits ua)
  have hv_map : Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) v = (ub : Kˣ) :=
    Units.ext (coe_unitFiltrationZeroEquivIntegerUnits ub)
  have hserre : hilbertSymbol a b =
      ((-1 : ℤˣ) ^ ((Fintype.card 𝓀[K] - 1) / 2)) ^ (α * β) *
        TauCeti.Units.oddResidueSign u ^ β * TauCeti.Units.oddResidueSign v ^ α := by
    rw [ha', hb', ← hu_map, ← hv_map]
    exact hilbertSymbol_oddResidue_formula h2 hϖ α β u v
  have htame :
      localTameSymbol K a b =
        (-1 : 𝓀[K]ˣ) ^ (α * β) * unitResidue K ua ^ β * unitResidue K ub ^ (-α) := by
    rw [ha', hb', localTameSymbol_mul_left, localTameSymbol_mul_right, localTameSymbol_mul_right,
      localTameSymbol_zpow_left, localTameSymbol_zpow_right, localTameSymbol_zpow_left,
      localTameSymbol_zpow_right, ← zpow_mul, mul_comm β α,
      localTameSymbol_eq_one_of_mem_unitFiltration_zero ua.2 ub.2, mul_one,
      localTameSymbol_uniformizer_self hϖ, localTameSymbol_uniformizer_unit hϖ ub.2,
      localTameSymbol_unit_uniformizer ua.2 hϖ, inv_zpow, ← zpow_neg, Subtype.coe_eta,
      Subtype.coe_eta, mul_right_comm]
  have hsign_teich : ∀ x : unitFiltration K 0,
      TauCeti.Units.oddResidueSign (teichmuller 𝒪[K] (unitResidue K x)) =
        TauCeti.Units.oddResidueSign (unitFiltrationZeroEquivIntegerUnits x) := by
    intro x
    apply Units.ext
    rw [TauCeti.Units.oddResidueSign_int, TauCeti.Units.oddResidueSign_int,
      unitsMap_residue_teichmuller]
    rfl
  have hodd : Odd (Nat.card 𝓀[K]) := by
    rw [Nat.card_eq_fintype_card, Nat.odd_iff]
    exact FiniteField.odd_card_of_char_ne_two hchar
  rw [hserre, htame, map_mul, map_mul, map_zpow, map_zpow, map_zpow,
    TauCeti.Units.oddResidueSign_mul, TauCeti.Units.oddResidueSign_mul,
    TauCeti.Units.oddResidueSign_zpow, TauCeti.Units.oddResidueSign_zpow,
    TauCeti.Units.oddResidueSign_zpow, teichmuller_neg_one 𝒪[K] hodd,
    TauCeti.oddResidueSign_neg_one h2, hsign_teich ua, hsign_teich ub, int_units_zpow_neg]

/-- **Theorem C (Odd-Residue Hilbert Symbol Formula, Quadratic Character Form)**: over a
nonarchimedean local field of odd residue characteristic (`ringChar 𝓀[K] ≠ 2`), the quadratic
Hilbert symbol `(a, b)_K`, viewed as an integer, equals the quadratic character of
`localTameSymbol K a b`. -/
theorem hilbertSymbol_eq_quadraticChar_localTameSymbol (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Fintype 𝓀[K]] [DecidableEq 𝓀[K]]
    (hchar : ringChar 𝓀[K] ≠ 2) (a b : Kˣ) :
    ((hilbertSymbol a b : ℤˣ) : ℤ) =
      quadraticChar 𝓀[K] ((localTameSymbol K a b : 𝓀[K]ˣ) : 𝓀[K]) := by
  by_cases hs : IsSquare (localTameSymbol K a b)
  · have hsign1 : TauCeti.Units.oddResidueSign (teichmuller 𝒪[K] (localTameSymbol K a b)) = 1 :=
      (TauCeti.Units.oddResidueSign_eq_one_iff _).mpr (by rwa [unitsMap_residue_teichmuller])
    rw [hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar, hsign1, Units.val_one]
    exact ((quadraticChar_one_iff_isSquare (Units.ne_zero _)).mpr
      (Units.isSquare_coe_iff.mpr hs)).symm
  · have hne1 : TauCeti.Units.oddResidueSign (teichmuller 𝒪[K] (localTameSymbol K a b)) ≠ 1 := by
      rw [ne_eq, TauCeti.Units.oddResidueSign_eq_one_iff, unitsMap_residue_teichmuller]
      exact hs
    have hsign_neg1 :
        TauCeti.Units.oddResidueSign (teichmuller 𝒪[K] (localTameSymbol K a b)) = -1 :=
      (Int.units_eq_one_or _).resolve_left hne1
    rw [hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar, hsign_neg1, Units.val_neg,
      Units.val_one]
    exact (quadraticChar_neg_one_iff_not_isSquare.mpr (Units.isSquare_coe_iff.not.mpr hs)).symm

/-- In odd residue characteristic (`ringChar 𝓀[K] ≠ 2`), `hilbertSymbol a b = 1` if and only if
`tamePowerChar 𝓀[K] 2 (localTameSymbol K a b) = 1`. -/
theorem hilbertSymbol_eq_one_iff_tamePowerChar_two_eq_one (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ tamePowerChar 𝓀[K] 2 (localTameSymbol K a b) = 1 := by
  have hodd : Odd (Nat.card 𝓀[K]) := by
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    rw [Nat.card_eq_fintype_card, Nat.odd_iff]
    exact FiniteField.odd_card_of_char_ne_two hchar
  have hdvd : 2 ∣ Nat.card 𝓀[K] - 1 := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  rw [hilbertSymbol_eq_oddResidueSign_localTameSymbol K hchar a b,
    TauCeti.Units.oddResidueSign_eq_one_iff, unitsMap_residue_teichmuller,
    tamePowerChar_eq_one_iff_mem_powerSubgroup hdvd, mem_powerSubgroup_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [hx, sq]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [← hx, sq]⟩

end OddResidueHilbert

/-! ### Concrete ternary witness (`ℚ_[3]`) and wild-ramification sharpness (`ℚ_[2]`) -/

section ConcreteWitnessAndSharpness

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- For every prime `p`, the residue field of `ℚ_[p]` has characteristic `p`. -/
theorem ringChar_residueField_padic (p : ℕ) [Fact p.Prime] :
    ringChar 𝓀[ℚ_[p]] = p := by
  let _ : Fintype 𝓀[ℚ_[p]] := Fintype.ofFinite 𝓀[ℚ_[p]]
  have hcard : Fintype.card 𝓀[ℚ_[p]] = p := by
    rw [← Nat.card_eq_fintype_card, _root_.Padic.natCard_residueField]
  have hzero : (Fintype.card 𝓀[ℚ_[p]] : 𝓀[ℚ_[p]]) = 0 := Nat.cast_card_eq_zero 𝓀[ℚ_[p]]
  rw [hcard] at hzero
  have hdvd : ringChar 𝓀[ℚ_[p]] ∣ p := (ringChar.spec 𝓀[ℚ_[p]] p).mp hzero
  exact (Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar 𝓀[ℚ_[p]]) Fact.out).mp hdvd

/-- Over `ℚ_[3]`, the residue field has characteristic `3 ≠ 2`. -/
theorem padicThree_ringChar_ne_two :
    ringChar 𝓀[ℚ_[3]] = 3 ∧ ringChar 𝓀[ℚ_[3]] ≠ 2 := by
  refine ⟨ringChar_residueField_padic 3, ?_⟩
  rw [ringChar_residueField_padic 3]
  decide

/-- In any commutative ring where `2 ≠ 0`, `-1` is a primitive `2`-nd root of unity. -/
theorem isPrimitiveRoot_neg_one_two {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    IsPrimitiveRoot (-1 : R) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, fun l hl ↦ ?_⟩
  rcases Nat.even_or_odd' l with ⟨k, rfl | rfl⟩
  · exact ⟨k, rfl⟩
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hl
    exact absurd (by linear_combination -hl : (2 : R) = 0) h2

/-- Every integral domain of characteristic zero contains a cyclic group `{±1}` of `2`-nd roots of
unity generated by `-1`. -/
theorem hasEnoughRootsOfUnityTwo (R : Type*) [CommRing R] [IsDomain R] [CharZero R] :
    HasEnoughRootsOfUnity R 2 where
  prim := ⟨-1, isPrimitiveRoot_neg_one_two two_ne_zero⟩
  cyc := rootsOfUnity.isCyclic R 2

private lemma neg_one_mem_rootsOfUnity_two (R : Type*) [CommRing R] :
    (-1 : Rˣ) ∈ rootsOfUnity 2 R := by
  rw [mem_rootsOfUnity]
  ext
  norm_num

private lemma padicThree_two_mem_unitFiltration_zero :
    Units.mk0 (2 : ℚ_[3]) (by norm_num) ∈ unitFiltration ℚ_[3] 0 := by
  let u₀ : 𝒪[ℚ_[3]]ˣ := (_root_.Padic.isUnit_two_integerRing (p := 3) (by decide)).unit
  let x : unitFiltration ℚ_[3] 0 := unitFiltrationZeroEquivIntegerUnits.symm u₀
  have hx : (x : ℚ_[3]ˣ) = Units.mk0 (2 : ℚ_[3]) (by norm_num) := by
    apply Units.ext
    have h1 := (coe_unitFiltrationZeroEquivIntegerUnits x).symm
    rw [MulEquiv.apply_symm_apply] at h1
    simpa [u₀] using h1
  exact hx ▸ x.2

/-- **Concrete Tame Witness on `ℚ_[3]` at `p = 2`**: for the unit `2` and uniformizer `3` of
`ℚ_[3]`, `localTameSymbol ℚ_[3] 2 3 = -1 ≠ 1` in `𝓀[ℚ_[3]]ˣ`, `hilbertSymbol 2 3 = -1`, and
`normResidueSymbol ℚ_[3] 2 3 2` equals `-1` in `ℚ_[3]ˣ`. -/
theorem padicThree_tame_nontrivial :
    let _ : HasEnoughRootsOfUnity ℚ_[3] 2 := hasEnoughRootsOfUnityTwo ℚ_[3]
    let u₂ : ℚ_[3]ˣ := Units.mk0 (2 : ℚ_[3]) (by norm_num)
    let ϖ₃ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    localTameSymbol ℚ_[3] u₂ ϖ₃ = -1 ∧
      localTameSymbol ℚ_[3] u₂ ϖ₃ ≠ 1 ∧
      hilbertSymbol u₂ ϖ₃ = -1 ∧
      (normResidueSymbol ℚ_[3] 2 ϖ₃ u₂ : ℚ_[3]ˣ) = -1 := by
  intro _ u₂ ϖ₃
  let _ : HasEnoughRootsOfUnity ℚ_[3] 2 := hasEnoughRootsOfUnityTwo ℚ_[3]
  have hu₂ : u₂ ∈ unitFiltration ℚ_[3] 0 := padicThree_two_mem_unitFiltration_zero
  have hϖ₃ : IsUniformizer ℚ_[3] ϖ₃ := TauCeti.Padic.isUniformizer_natCast_self 3
  have h3_mem : (3 : 𝒪[ℚ_[3]]) ∈ 𝓂[ℚ_[3]] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact (TauCeti.Padic.irreducible_natCast_self 3).not_isUnit
  have hres3 : residue 𝒪[ℚ_[3]] (3 : 𝒪[ℚ_[3]]) = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr h3_mem
  have hres2 : residue 𝒪[ℚ_[3]] (2 : 𝒪[ℚ_[3]]) = -1 := by
    have hmap := congrArg (residue 𝒪[ℚ_[3]]) (by norm_num : (2 : 𝒪[ℚ_[3]]) + 1 = 3)
    rw [map_add, map_one, hres3] at hmap
    linear_combination hmap
  have htame : localTameSymbol ℚ_[3] u₂ ϖ₃ = -1 := by
    rw [localTameSymbol_unit_uniformizer hu₂ hϖ₃]
    apply Units.ext
    rw [coe_unitResidue_of_coe_eq ⟨u₂, hu₂⟩ (2 : 𝒪[ℚ_[3]]) (by simp [u₂]), hres2,
      Units.val_neg, Units.val_one]
  have hchar3 : ringChar 𝓀[ℚ_[3]] ≠ 2 := padicThree_ringChar_ne_two.2
  have htame_ne : localTameSymbol ℚ_[3] u₂ ϖ₃ ≠ 1 := by
    rw [htame]
    intro heq
    have hval : (-1 : 𝓀[ℚ_[3]]) = 1 := congrArg Units.val heq
    have hdvd : ringChar 𝓀[ℚ_[3]] ∣ 2 :=
      (ringChar.spec 𝓀[ℚ_[3]] 2).mp (by linear_combination -hval)
    exact hchar3 ((Nat.prime_dvd_prime_iff_eq (CharP.prime_ringChar _) Nat.prime_two).mp hdvd)
  have hhilb : hilbertSymbol u₂ ϖ₃ = -1 := by
    apply Units.ext
    have hleg := TauCeti.Padic.hilbertSymbol_intCast_self_eq_legendreSym (p := 3) (by decide)
      (n := 2) (by decide)
    have hleg_val : legendreSym 3 2 = -1 := by decide
    simpa [u₂, ϖ₃, hleg_val] using hleg
  have hm : ¬ ringChar 𝓀[ℚ_[3]] ∣ 2 := not_ringChar_dvd_prime_pow ℚ_[3] Nat.prime_two hchar3 1
  have hnrs_sub : normResidueSymbol ℚ_[3] 2 ϖ₃ u₂ = ⟨-1, neg_one_mem_rootsOfUnity_two ℚ_[3]⟩ := by
    apply residueRootsHom_injective ℚ_[3] hm
    rw [residueRootsHom_normResidueSymbol_eq_tamePowerChar ℚ_[3] hm ϖ₃ u₂, htame,
      tamePowerChar_apply, _root_.Padic.natCard_residueField 3]
    apply Units.ext
    rw [coe_residueRootsHom hm ⟨-1, neg_one_mem_rootsOfUnity_two ℚ_[3]⟩
      (y := (-1 : 𝒪[ℚ_[3]])) (by simp)]
    norm_num
  exact ⟨htame, htame_ne, hhilb, congrArg Subtype.val hnrs_sub⟩

private lemma not_mem_normGroup_adjoin_sqrt_of_hilbertSymbol_eq_neg_one
    {K : Type} [Field K] {a b : Kˣ} (h2 : (2 : K) ≠ 0) (hhilb : hilbertSymbol b a = -1)
    {s : AlgebraicClosure K} (hs : s ^ 2 = algebraMap K (AlgebraicClosure K) (b : K)) :
    have _ : FiniteDimensional K K⟮s⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
    a ∉ normGroup K K⟮s⟯ := by
  intro _ hmem
  let _ : Invertible (2 : K) := invertibleOfNonzero h2
  have hb_nsq : ¬ IsSquare b := by
    intro hsq
    have h1 := hilbertSymbol_eq_one_of_isSquare_left hsq a
    rw [hhilb] at h1
    norm_num at h1
  have hζ : IsPrimitiveRoot (-1 : K) 2 := isPrimitiveRoot_neg_one_two h2
  have hs_gen : (AdjoinSimple.gen K s) ^ 2 = algebraMap K K⟮s⟯ (b : K) :=
    Subtype.ext (by simpa using hs)
  have hnb : ∀ p : ℕ, p.Prime → p ∣ 2 → ∀ c : K, c ^ p ≠ (b : K) := by
    intro p hp hp2 c hc
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2] at hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hc
      exact b.ne_zero hc.symm
    exact hb_nsq ⟨Units.mk0 c hc0, Units.ext (by simpa [sq] using hc.symm)⟩
  have hirr : Irreducible (X ^ 2 - C (b : K)) :=
    X_pow_sub_C_irreducible_of_isPrimitiveRoot hζ hnb
  have hint : IsIntegral K s := Algebra.IsIntegral.isIntegral s
  have hroot : aeval s (X ^ 2 - C (b : K)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hs, sub_self]
  have hmin : minpoly K s = X ^ 2 - C (b : K) :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot (monic_X_pow_sub_C (b : K) two_ne_zero)).symm
  have hfin2 : Module.finrank K K⟮s⟯ = 2 := by
    rw [adjoin.finrank hint, hmin, natDegree_X_pow_sub_C]
  let _ : Algebra.IsQuadraticExtension K K⟮s⟯ :=
    { toFree := inferInstance
      finrank_eq_two' := hfin2 }
  have hnot_mem : AdjoinSimple.gen K s ∉ Set.range (algebraMap K K⟮s⟯) := by
    rintro ⟨c, hc⟩
    rw [← hc, ← map_pow] at hs_gen
    have hcb : c ^ 2 = b := (algebraMap K K⟮s⟯).injective hs_gen
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero] at hcb
      exact b.ne_zero hcb.symm
    exact hb_nsq ⟨Units.mk0 c hc0, Units.ext (by simpa [sq] using hcb.symm)⟩
  obtain ⟨u, v, huv⟩ := (mem_normGroup_iff_exists_sq_sub_mul_sq K⟮s⟯ hnot_mem hs_gen a).mp hmem
  have hhilb1 : hilbertSymbol b a = 1 := (hilbertSymbol_eq_one_iff b a).mpr ⟨u, v, huv⟩
  rw [hhilb] at hhilb1
  norm_num at hhilb1

private lemma localSymbol_two_eq_one_of_hilbertSymbol_eq_neg_one
    {K : Type} [Field K] {a b : Kˣ} (hζ : IsPrimitiveRoot (-1 : K) 2)
    (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
    (hhilb : hilbertSymbol b a = -1) :
    localSymbol (kummerCupPairing (-1) hζ) tr
      (kummerClass K hζ.neZero'.out.isUnit a)
      (kummerClass K hζ.neZero'.out.isUnit b) = 1 := by
  have hn : IsUnit ((2 : ℕ) : K) := hζ.neZero'.out.isUnit
  have h2 : (2 : K) ≠ 0 := by simpa using hn.ne_zero
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (b : K))
    two_pos
  have hFin : FiniteDimensional K K⟮s⟯ :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
  have hs_gen : (AdjoinSimple.gen K s) ^ 2 = algebraMap K K⟮s⟯ (b : K) :=
    Subtype.ext (by simpa using hs)
  have hgen : K⟮AdjoinSimple.gen K s⟯ = ⊤ := adjoin_adjoinSimple_gen_eq_top (F := K) s
  have hne_zero : localSymbol (kummerCupPairing (-1) hζ) tr
      (kummerClass K hn a) (kummerClass K hn b) ≠ 0 := by
    rw [ne_eq, localSymbol_eq_zero_iff_mem_normGroup hζ tr hn a b hs_gen hgen]
    exact not_mem_normGroup_adjoin_sqrt_of_hilbertSymbol_eq_neg_one h2 hhilb hs
  exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hne_zero

/-- On `ℚ_[3]`, the cohomological local symbol of `(2, 3)` equals `1 ≠ 0` in `ZMod 2` for every
invariant isomorphism `tr : H²(G_{ℚ_3}, μ₂) ≃+ ZMod 2`. -/
theorem padicThree_localSymbol_two_three_eq_one (hζ : IsPrimitiveRoot (-1 : ℚ_[3]) 2)
    (tr : continuousCohomology 2 (muNRep 2 ℚ_[3]) ≃+ ZMod 2) :
    localSymbol (kummerCupPairing (-1) hζ) tr
      (kummerClass ℚ_[3] hζ.neZero'.out.isUnit (Units.mk0 (2 : ℚ_[3]) (by norm_num)))
      (kummerClass ℚ_[3] hζ.neZero'.out.isUnit (Units.mk0 (3 : ℚ_[3]) (by norm_num))) = 1 := by
  let _ : Invertible (2 : ℚ_[3]) := invertibleOfNonzero (by norm_num)
  have hhilb :
      hilbertSymbol (Units.mk0 (3 : ℚ_[3]) (by norm_num))
        (Units.mk0 (2 : ℚ_[3]) (by norm_num)) = -1 := by
    rw [hilbertSymbol_comm]
    exact padicThree_tame_nontrivial.2.2.1
  exact localSymbol_two_eq_one_of_hilbertSymbol_eq_neg_one hζ tr hhilb

/-- Over `ℚ_[2]`, the residue field has characteristic `2`. -/
theorem padicTwo_ringChar_eq_two : ringChar 𝓀[ℚ_[2]] = 2 :=
  ringChar_residueField_padic 2

/-- Because `|𝓀[ℚ_[2]]| = 2`, `𝓀[ℚ_[2]]ˣ` is trivial and `localTameSymbol ℚ_[2] a b = 1`
identically for all `a, b ∈ ℚ_[2]ˣ`. -/
theorem padicTwo_localTameSymbol_eq_one (a b : ℚ_[2]ˣ) :
    localTameSymbol ℚ_[2] a b = 1 := by
  have hcard : Nat.card 𝓀[ℚ_[2]]ˣ = 1 := by
    rw [Nat.card_units 𝓀[ℚ_[2]], _root_.Padic.natCard_residueField 2]
  have hsub : Subsingleton 𝓀[ℚ_[2]]ˣ := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact Subsingleton.elim _ _

/-- **Wild-Ramification Unit-Unit Counterexample on `ℚ_[2]` at `p = 2`**: `-1` belongs to
`unitFiltration ℚ_[2] 0` and has `localTameSymbol ℚ_[2] (-1) (-1) = 1`, yet
`hilbertSymbol (-1) (-1) = -1` and `normResidueSymbol ℚ_[2] 2 (-1) (-1) ≠ 1`. -/
theorem padicTwo_wild_unit_unit_counterexample :
    let _ : HasEnoughRootsOfUnity ℚ_[2] 2 := hasEnoughRootsOfUnityTwo ℚ_[2]
    (-1 : ℚ_[2]ˣ) ∈ unitFiltration ℚ_[2] 0 ∧
      localTameSymbol ℚ_[2] (-1) (-1) = 1 ∧
      hilbertSymbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ) = -1 ∧
      normResidueSymbol ℚ_[2] 2 (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ) ≠ 1 := by
  intro _
  let _ : HasEnoughRootsOfUnity ℚ_[2] 2 := hasEnoughRootsOfUnityTwo ℚ_[2]
  have hmem : (-1 : ℚ_[2]ˣ) ∈ unitFiltration ℚ_[2] 0 :=
    rootsOfUnity_le_unitFiltration_zero ℚ_[2] two_ne_zero (neg_one_mem_rootsOfUnity_two ℚ_[2])
  have htame : localTameSymbol ℚ_[2] (-1) (-1) = 1 := padicTwo_localTameSymbol_eq_one (-1) (-1)
  have hhilb : hilbertSymbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ) = -1 :=
    hilbertSymbol_neg_one_neg_one_padicTwo
  refine ⟨hmem, htame, hhilb, fun hnrs_one ↦ ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap ℚ_[2] (AlgebraicClosure ℚ_[2]) ((-1 : ℚ_[2]ˣ) : ℚ_[2])) two_pos
  let M : IntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2]) := ℚ_[2]⟮s⟯
  have hFin : FiniteDimensional ℚ_[2] M :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral s)
  have hζ : IsPrimitiveRoot (-1 : ℚ_[2]) 2 := isPrimitiveRoot_neg_one_two two_ne_zero
  have hs_gen : (AdjoinSimple.gen ℚ_[2] s) ^ 2 = algebraMap ℚ_[2] M ((-1 : ℚ_[2]ˣ) : ℚ_[2]) :=
    Subtype.ext (by simpa using hs)
  have hgen : ℚ_[2]⟮AdjoinSimple.gen ℚ_[2] s⟯ = ⊤ := adjoin_adjoinSimple_gen_eq_top (F := ℚ_[2]) s
  have hGal : IsGalois ℚ_[2] M := isGalois_of_pow_eq_of_adjoin_eq_top hζ hs_gen hgen
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (α := Gal(AlgebraicClosure ℚ_[2]/ℚ_[2]))
    (artinMap ℚ_[2] (-1 : ℚ_[2]ˣ))
  have hratio := algebraMap_normResidueSymbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ) σ hσ hs
  rw [hnrs_one] at hratio
  simp only [OneMemClass.coe_one, Units.val_one, map_one] at hratio
  have hfix_s : σ s = s := (div_eq_one_iff_eq (ne_zero_of_pow_eq_algebraMap hs)).mp hratio.symm
  have hle : M ≤ IntermediateField.fixedField (Subgroup.zpowers σ) := by
    rw [adjoin_simple_le_iff, mem_fixedField_zpowers_iff]
    exact hfix_s
  have hfix_M : ∀ z : M,
      DFunLike.coe (F := Gal(AlgebraicClosure ℚ_[2]/ℚ_[2])) σ
        (z : AlgebraicClosure ℚ_[2]) = z :=
    fun z ↦ (mem_fixedField_zpowers_iff _ _).mp (hle z.2)
  have hnorm : (-1 : ℚ_[2]ˣ) ∈ normGroup ℚ_[2] M :=
    mem_normGroup_of_mk_eq_artinMap_of_fixes ℚ_[2] σ hσ M hfix_M
  exact not_mem_normGroup_adjoin_sqrt_of_hilbertSymbol_eq_neg_one two_ne_zero hhilb hs hnorm

/-- **Wild-Ramification Cohomological Counterexample on `ℚ_[2]` at `p = 2`**: on the valuation units
`-1, -1 ∈ unitFiltration ℚ_[2] 0`, the cohomological local symbol equals `1 ≠ 0` in `ZMod 2`. -/
theorem padicTwo_wild_localSymbol_ne_zero (hζ : IsPrimitiveRoot (-1 : ℚ_[2]) 2)
    (tr : continuousCohomology 2 (muNRep 2 ℚ_[2]) ≃+ ZMod 2) :
    localSymbol (kummerCupPairing (-1) hζ) tr
      (kummerClass ℚ_[2] hζ.neZero'.out.isUnit (-1))
      (kummerClass ℚ_[2] hζ.neZero'.out.isUnit (-1)) = 1 :=
  localSymbol_two_eq_one_of_hilbertSymbol_eq_neg_one hζ tr hilbertSymbol_neg_one_neg_one_padicTwo

/-- **Failure of Tame Factorization on `ℚ_[2]` at `p = 2`**: no map `f : 𝓀[ℚ_[2]]ˣ → ℤˣ` can
compute the dyadic Hilbert symbol from `localTameSymbol ℚ_[2]`. -/
theorem padicTwo_not_tame_factorization :
    ¬ ∃ f : 𝓀[ℚ_[2]]ˣ → ℤˣ, ∀ a b : ℚ_[2]ˣ,
      hilbertSymbol a b = f (localTameSymbol ℚ_[2] a b) := by
  rintro ⟨f, hf⟩
  have h11 : hilbertSymbol (1 : ℚ_[2]ˣ) (1 : ℚ_[2]ˣ) = 1 :=
    hilbertSymbol_eq_one_of_isSquare_left ⟨1, by simp⟩ 1
  have hnn : hilbertSymbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ) = -1 :=
    hilbertSymbol_neg_one_neg_one_padicTwo
  have heq : hilbertSymbol (1 : ℚ_[2]ˣ) (1 : ℚ_[2]ˣ) =
      hilbertSymbol (-1 : ℚ_[2]ˣ) (-1 : ℚ_[2]ˣ) := by
    rw [hf 1 1, hf (-1) (-1), padicTwo_localTameSymbol_eq_one, padicTwo_localTameSymbol_eq_one]
  rw [h11, hnn] at heq
  norm_num at heq

end ConcreteWitnessAndSharpness

end PaperLib.TateGaloisSymbol.TateTameCompat

end
