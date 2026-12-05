/-
Discrete-valuation tame symbols at height-one primes of Dedekind domains, ultrametric Steinberg
annihilation, global and S-integer Bass-Tate boundary homomorphisms, concrete evaluations over Z/Q,
and Milnor's Euclidean prime-filtration determination of the rational tame exact sequence and
odd-prime p-adic tame kernel vanishing (Milnor 1971, §11, Tate 1976, §3, Soule 1979, §III).
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Data.DFinsupp.Defs
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Height-One Prime Tame Symbols, Bass–Tate Boundaries, and the Tame Kernel over `ℤ` / `ℚ`

For a Dedekind domain `R` with fraction field `F` and `v : IsDedekindDomain.HeightOneSpectrum R`,
this module constructs the local discrete-valuation **tame symbol**
$$\tau_v(a, b) = (-1)^{\mathrm{ord}_v(a)\,\mathrm{ord}_v(b)}
  \overline{\left(\frac{a^{\mathrm{ord}_v(b)}}{b^{\mathrm{ord}_v(a)}}\right)}
  \in (R \mathbin{/} \mathfrak{p}_v)^\times,$$
proves its bimultiplicativity, skew-symmetry, uniformizer laws, and ultrametric Steinberg
annihilation, assembles the global and `S`-integer Bass–Tate boundaries, and proves Milnor's
Euclidean prime-filtration exact sequence over `ℤ` / `ℚ` (`Milnor 1971, Theorem 11.6`) together
with Tate's odd-prime `ℤ_ℓ`-vanishing of the tame kernel.

## Main declarations
* Valuation & residue map: `adicOrd`, `adicOrdAddHom`, `adicUnitResidueHom`.
* Local tame symbol: `tameUnit`, `tameSymbol`, `tameSymbol_mul_left`, `tameSymbol_mul_right`,
  `tameSymbol_swap`, `tameSymbol_unitsMap_algebraMap`, `tameSymbol_sUnit`,
  `tameSymbol_uniformizer_right`, `tameSymbol_eq_one_of_add_eq_one`, `tameSymbolBiaddHom`.
* Global & `S`-boundaries: `finite_setOf_tameSymbol_ne_one`, `globalTameBoundaryHom`,
  `sTameBoundaryHom`, `sTameBoundaryHom_sUnit`.
* Rational witnesses & Milnor filtration: `intPrimeSpectrum`, `tameSymbol_three_two_ne_one`,
  `tameSymbol_five_two_ne_one`, `realSignSteinbergHom`, `ratPrimeFiltration`,
  `euclidean_mod_prime_step`, `ratTameBoundary_ker_eq_zmultiples`, `ratTameBoundary_surjective`,
  `ratTameKernelAddEquivZModTwo`, `ratTameKernelTensorPadicIntLinearEquivZero`.
-/

public section
noncomputable section
namespace PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
open IsDedekindDomain

/-! ### Part 1: Normalized Discrete Valuation and Local Unit Residue Reduction -/

/-- Additive group structure on `Additive (R ⧸ I)ˣ` for `DFinsupp` fiber synthesis. -/
scoped instance instIdealQuotientUnitsAddCommGroup {R : Type*} [CommRing R] (I : Ideal R) :
    AddCommGroup (Additive (R ⧸ I)ˣ) := Additive.addCommGroup

section LocalValuationBasic
variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- Normalized additive discrete valuation `ord_v : Fˣ → ℤ` attached to `v`. -/
@[expose]
def adicOrd (v : HeightOneSpectrum R) (a : Fˣ) : ℤ := -WithZero.log (v.valuation F (a : F))

theorem adicOrd_def (v : HeightOneSpectrum R) (a : Fˣ) :
    adicOrd v a = -WithZero.log (v.valuation F (a : F)) := rfl

private lemma tame_valuation_unit_ne_zero (v : HeightOneSpectrum R) (a : Fˣ) :
    v.valuation F (a : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero

theorem valuation_eq_exp_neg_adicOrd (v : HeightOneSpectrum R) (a : Fˣ) :
    v.valuation F (a : F) = WithZero.exp (-adicOrd v a) := by
  rw [adicOrd, neg_neg, WithZero.exp_log (tame_valuation_unit_ne_zero v a)]

@[simp] theorem adicOrd_one (v : HeightOneSpectrum R) : adicOrd (F := F) v 1 = 0 := by
  simp [adicOrd]

@[simp] theorem adicOrd_neg_one (v : HeightOneSpectrum R) : adicOrd (F := F) v (-1) = 0 := by
  simp [adicOrd]

theorem adicOrd_mul (v : HeightOneSpectrum R) (a b : Fˣ) :
    adicOrd v (a * b) = adicOrd v a + adicOrd v b := by
  simp only [adicOrd, Units.val_mul, map_mul]
  rw [WithZero.log_mul (tame_valuation_unit_ne_zero v a) (tame_valuation_unit_ne_zero v b), neg_add]

theorem adicOrd_neg (v : HeightOneSpectrum R) (a : Fˣ) : adicOrd v (-a) = adicOrd v a := by
  rw [← neg_one_mul, adicOrd_mul, adicOrd_neg_one, zero_add]

theorem adicOrd_inv (v : HeightOneSpectrum R) (a : Fˣ) : adicOrd v a⁻¹ = -adicOrd v a :=
  eq_neg_of_add_eq_zero_left (by rw [← adicOrd_mul, inv_mul_cancel, adicOrd_one])

theorem adicOrd_div (v : HeightOneSpectrum R) (a b : Fˣ) :
    adicOrd v (a / b) = adicOrd v a - adicOrd v b := by
  rw [div_eq_mul_inv, adicOrd_mul, adicOrd_inv, sub_eq_add_neg]
end LocalValuationBasic

/-- Bundled additive homomorphism `Additive Fˣ →+ ℤ` given by `adicOrd`. -/
@[expose]
def adicOrdAddHom (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] (v : HeightOneSpectrum R) : Additive Fˣ →+ ℤ where
  toFun x := adicOrd v (Additive.toMul x)
  map_zero' := adicOrd_one v
  map_add' x y := adicOrd_mul v (Additive.toMul x) (Additive.toMul y)

section LocalValuationAndResidue
variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

@[simp] theorem adicOrdAddHom_apply (v : HeightOneSpectrum R) (a : Fˣ) :
    adicOrdAddHom R F v (Additive.ofMul a) = adicOrd v a := rfl

theorem adicOrd_pow (v : HeightOneSpectrum R) (a : Fˣ) (n : ℕ) :
    adicOrd v (a ^ n) = (n : ℤ) * adicOrd v a := by
  simpa [← ofMul_pow, nsmul_eq_mul] using map_nsmul (adicOrdAddHom R F v) n (Additive.ofMul a)

theorem adicOrd_zpow (v : HeightOneSpectrum R) (a : Fˣ) (n : ℤ) :
    adicOrd v (a ^ n) = n * adicOrd v a := by
  simpa [← ofMul_zpow, zsmul_eq_mul] using map_zsmul (adicOrdAddHom R F v) n (Additive.ofMul a)

theorem adicOrd_pos_iff (v : HeightOneSpectrum R) (a : Fˣ) :
    0 < adicOrd v a ↔ v.valuation F (a : F) < 1 := by
  rw [valuation_eq_exp_neg_adicOrd, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

theorem adicOrd_nonneg_iff (v : HeightOneSpectrum R) (a : Fˣ) :
    0 ≤ adicOrd v a ↔ v.valuation F (a : F) ≤ 1 := by
  rw [valuation_eq_exp_neg_adicOrd, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos]

theorem adicOrd_eq_zero_iff (v : HeightOneSpectrum R) (a : Fˣ) :
    adicOrd v a = 0 ↔ v.valuation F (a : F) = 1 := by
  rw [valuation_eq_exp_neg_adicOrd, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]

theorem adicOrd_neg_iff (v : HeightOneSpectrum R) (a : Fˣ) :
    adicOrd v a < 0 ↔ 1 < v.valuation F (a : F) := by
  rw [valuation_eq_exp_neg_adicOrd, ← WithZero.exp_zero, WithZero.exp_lt_exp, Left.neg_pos_iff]

theorem adicOrd_unitsMap_algebraMap (v : HeightOneSpectrum R) (u : Rˣ) :
    adicOrd v (Units.map (algebraMap R F).toMonoidHom u) = 0 := by
  rw [adicOrd_eq_zero_iff]
  have hmul : v.valuation F (algebraMap R F (u : R)) *
      v.valuation F (algebraMap R F ((u⁻¹ : Rˣ) : R)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  exact eq_one_of_one_le_mul_left (v.valuation_le_one _) (v.valuation_le_one _) hmul.ge

theorem adicOrd_sUnit {S : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R} (hv : v ∉ S)
    (u : S.unit F) : adicOrd v (u : Fˣ) = 0 :=
  (adicOrd_eq_zero_iff v (u : Fˣ)).mpr (S.unit_valuation_eq_one F u hv)

private lemma tame_valuationSubringAtPrime_isEquiv (v : HeightOneSpectrum R) :
    (v.valuationSubringAtPrime F).valuation.IsEquiv (v.valuation F) :=
  Valuation.isEquiv_of_val_le_one fun x => by
    rw [(v.valuationSubringAtPrime F).valuation_le_one_iff,
      v.valuationSubringAtPrime_eq_valuationSubring]
    rfl

theorem mem_unitGroup_iff_valuation_eq_one (v : HeightOneSpectrum R) (u : Fˣ) :
    u ∈ (v.valuationSubringAtPrime F).unitGroup ↔ v.valuation F (u : F) = 1 :=
  (tame_valuationSubringAtPrime_isEquiv v).eq_one_iff_eq_one

theorem mem_unitGroup_iff_adicOrd_eq_zero (v : HeightOneSpectrum R) (u : Fˣ) :
    u ∈ (v.valuationSubringAtPrime F).unitGroup ↔ adicOrd v u = 0 := by
  rw [mem_unitGroup_iff_valuation_eq_one, adicOrd_eq_zero_iff]

/-- Canonical residue reduction `(v.valuationSubringAtPrime F).unitGroup →* (R ⧸ v.asIdeal)ˣ`. -/
@[expose]
def adicUnitResidueHom (v : HeightOneSpectrum R) :
    (v.valuationSubringAtPrime F).unitGroup →* (R ⧸ v.asIdeal)ˣ :=
  (Units.mapEquiv (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (v.valuationSubringAtPrime F)).symm.toMulEquiv).toMonoidHom.comp
    ((Units.map (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal (v.valuationSubringAtPrime F))).toMonoidHom).comp
      (v.valuationSubringAtPrime F).unitGroupMulEquiv.toMonoidHom)

theorem adicUnitResidueHom_eq_one_iff (v : HeightOneSpectrum R)
    (u : (v.valuationSubringAtPrime F).unitGroup) :
    adicUnitResidueHom v u = 1 ↔ v.valuation F (((u : Fˣ) : F) - 1) < 1 := by
  rw [adicUnitResidueHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, MulEquiv.map_eq_one_iff]
  change (v.valuationSubringAtPrime F).unitGroupToResidueFieldUnits u = 1 ↔ _
  rw [← MonoidHom.mem_ker, ValuationSubring.ker_unitGroupToResidueFieldUnits, Subgroup.mem_comap,
    Subgroup.coe_subtype, ValuationSubring.mem_principalUnitGroup_iff,
    (tame_valuationSubringAtPrime_isEquiv v).lt_one_iff_lt_one]

theorem coe_adicUnitResidueHom_of_algebraMap (v : HeightOneSpectrum R)
    (u : (v.valuationSubringAtPrime F).unitGroup) (r : R)
    (hu : ((u : Fˣ) : F) = algebraMap R F r) :
    ((adicUnitResidueHom v u : (R ⧸ v.asIdeal)ˣ) : R ⧸ v.asIdeal) =
      Ideal.Quotient.mk v.asIdeal r := by
  simp only [adicUnitResidueHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Units.coe_mapEquiv, Units.coe_map]
  change (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
    (v.valuationSubringAtPrime F)).symm (Ideal.Quotient.mk _
      (((v.valuationSubringAtPrime F).unitGroupMulEquiv u) : v.valuationSubringAtPrime F)) = _
  have h_eq : (((v.valuationSubringAtPrime F).unitGroupMulEquiv u) :
      v.valuationSubringAtPrime F) = algebraMap R (v.valuationSubringAtPrime F) r :=
    Subtype.ext (by
      simpa [IsScalarTower.algebraMap_apply R (v.valuationSubringAtPrime F) F] using hu)
  rw [h_eq]
  exact AlgEquiv.symm_apply_apply
    (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal (v.valuationSubringAtPrime F))
    (Ideal.Quotient.mk v.asIdeal r)

theorem adicUnitResidueHom_unitsMap_algebraMap (v : HeightOneSpectrum R) (u : Rˣ) :
    adicUnitResidueHom v ⟨Units.map (algebraMap R F).toMonoidHom u,
      (mem_unitGroup_iff_adicOrd_eq_zero v _).mpr (adicOrd_unitsMap_algebraMap v u)⟩ =
      Units.map (Ideal.Quotient.mk v.asIdeal).toMonoidHom u :=
  Units.ext (coe_adicUnitResidueHom_of_algebraMap v _ (u : R) rfl)

theorem adicUnitResidueHom_neg_one (v : HeightOneSpectrum R) :
    adicUnitResidueHom (F := F) v
      ⟨-1, (mem_unitGroup_iff_adicOrd_eq_zero v (-1)).mpr (adicOrd_neg_one v)⟩ = -1 := by
  apply Units.ext
  have h_eq : (((⟨-1, (mem_unitGroup_iff_adicOrd_eq_zero v (-1)).mpr (adicOrd_neg_one v)⟩ :
      (v.valuationSubringAtPrime F).unitGroup) : Fˣ) : F) = algebraMap R F (-1 : R) := by simp
  rw [coe_adicUnitResidueHom_of_algebraMap v _ (-1 : R) h_eq]
  simp
end LocalValuationAndResidue

/-! ### Part 2: Abstract Steinberg Identities, Local Tame Symbol & Ultrametric Annihilation -/

section GeneralSteinbergIdentities
variable {K G : Type*} [Field K] [AddCommGroup G]

/-- Milnor Lemma 9.8 for arbitrary Steinberg biadditive maps: `σ(a, -a) = 0`. -/
theorem steinberg_neg_self (σ : Additive Kˣ →+ Additive Kˣ →+ G)
    (hσ : ∀ a b : Kˣ, (a : K) + (b : K) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (a : Kˣ) : σ (Additive.ofMul a) (Additive.ofMul (-a)) = 0 := by
  by_cases ha : a = 1
  · subst ha
    rw [ofMul_one, map_zero, AddMonoidHom.zero_apply]
  · have h1_sub : (1 : K) - (a : K) ≠ 0 := fun h => ha (Units.ext (sub_eq_zero.mp h).symm)
    have h1_inv : (1 : K) - ((a⁻¹ : Kˣ) : K) ≠ 0 :=
      fun h => (inv_ne_one.mpr ha) (Units.ext (sub_eq_zero.mp h).symm)
    let u : Kˣ := Units.mk0 (1 - (a : K)) h1_sub
    let w : Kˣ := Units.mk0 (1 - ((a⁻¹ : Kˣ) : K)) h1_inv
    have hau : σ (Additive.ofMul a) (Additive.ofMul u) = 0 := hσ a u (by simp [u])
    have haw : σ (Additive.ofMul a) (Additive.ofMul w) = 0 := by
      simpa [ofMul_inv] using hσ a⁻¹ w (by simp [w])
    have h_factor : -a = u * w⁻¹ := Units.ext (by
      rw [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val, eq_mul_inv_iff_mul_eq₀ w.ne_zero]
      simp only [u, w, Units.val_mk0, Units.val_inv_eq_inv_val]
      calc -(a : K) * (1 - (a : K)⁻¹) = -(a : K) + (a : K)⁻¹ * (a : K) := by ring
        _ = 1 - (a : K) := by rw [inv_mul_cancel₀ a.ne_zero, add_comm, sub_eq_add_neg])
    rw [h_factor, ofMul_mul, ofMul_inv, map_add, map_neg, hau, haw, neg_zero, add_zero]

theorem steinberg_two_nsmul_neg_one_right (σ : Additive Kˣ →+ Additive Kˣ →+ G) (a : Kˣ) :
    2 • σ (Additive.ofMul a) (Additive.ofMul (-1)) = 0 := by
  rw [two_nsmul, ← map_add, ← ofMul_mul]
  have hsq : (-1 : Kˣ) * (-1 : Kˣ) = 1 := by simp
  rw [hsq, ofMul_one, map_zero]

theorem steinberg_self_eq_neg_one (σ : Additive Kˣ →+ Additive Kˣ →+ G)
    (hσ : ∀ a b : Kˣ, (a : K) + (b : K) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (a : Kˣ) :
    σ (Additive.ofMul a) (Additive.ofMul a) = σ (Additive.ofMul a) (Additive.ofMul (-1)) := by
  have hneg := steinberg_neg_self σ hσ a
  have hsplit : (-a : Kˣ) = (-1 : Kˣ) * a := by simp
  rw [hsplit, ofMul_mul, map_add] at hneg
  have h2 := steinberg_two_nsmul_neg_one_right σ a
  rw [two_nsmul] at h2
  exact add_left_cancel (hneg.trans h2.symm)

theorem steinberg_swap (σ : Additive Kˣ →+ Additive Kˣ →+ G)
    (hσ : ∀ a b : Kˣ, (a : K) + (b : K) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (a b : Kˣ) :
    σ (Additive.ofMul b) (Additive.ofMul a) = -σ (Additive.ofMul a) (Additive.ofMul b) := by
  have hab := steinberg_self_eq_neg_one σ hσ (a * b)
  rw [ofMul_mul, map_add σ, AddMonoidHom.add_apply, map_add, map_add, AddMonoidHom.add_apply,
    ← steinberg_self_eq_neg_one σ hσ a, ← steinberg_self_eq_neg_one σ hσ b] at hab
  refine eq_neg_of_add_eq_zero_left ?_
  calc σ (Additive.ofMul b) (Additive.ofMul a) + σ (Additive.ofMul a) (Additive.ofMul b)
      = ((σ (Additive.ofMul a) (Additive.ofMul a) + σ (Additive.ofMul a) (Additive.ofMul b)) +
          (σ (Additive.ofMul b) (Additive.ofMul a) + σ (Additive.ofMul b) (Additive.ofMul b))) -
        (σ (Additive.ofMul a) (Additive.ofMul a) +
          σ (Additive.ofMul b) (Additive.ofMul b)) := by abel
    _ = 0 := by rw [hab, sub_self]
end GeneralSteinbergIdentities

section LocalTameSymbol
variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- The valuation-zero unit `a ^ ord_v(b) * (b ^ ord_v(a))⁻¹` in the local unit group. -/
@[expose]
def tameUnit (v : HeightOneSpectrum R) (a b : Fˣ) : (v.valuationSubringAtPrime F).unitGroup :=
  ⟨a ^ adicOrd v b * (b ^ adicOrd v a)⁻¹, by
    rw [mem_unitGroup_iff_adicOrd_eq_zero, adicOrd_mul, adicOrd_inv, adicOrd_zpow, adicOrd_zpow]
    ring⟩

@[simp] theorem coe_tameUnit (v : HeightOneSpectrum R) (a b : Fˣ) :
    (tameUnit v a b : Fˣ) = a ^ adicOrd v b * (b ^ adicOrd v a)⁻¹ := rfl

private lemma tame_tameUnit_mul_left (v : HeightOneSpectrum R) (a₁ a₂ b : Fˣ) :
    tameUnit v (a₁ * a₂) b = tameUnit v a₁ b * tameUnit v a₂ b := Subtype.ext (by
  simp only [Subgroup.coe_mul, coe_tameUnit, adicOrd_mul]
  rw [mul_zpow, zpow_add, mul_inv, mul_mul_mul_comm])

private lemma tame_tameUnit_mul_right (v : HeightOneSpectrum R) (a b₁ b₂ : Fˣ) :
    tameUnit v a (b₁ * b₂) = tameUnit v a b₁ * tameUnit v a b₂ := Subtype.ext (by
  simp only [Subgroup.coe_mul, coe_tameUnit, adicOrd_mul]
  rw [zpow_add, mul_zpow, mul_inv, mul_mul_mul_comm])

private lemma tame_tameUnit_swap (v : HeightOneSpectrum R) (a b : Fˣ) :
    tameUnit v b a = (tameUnit v a b)⁻¹ := Subtype.ext (by
  simp only [Subgroup.coe_inv, coe_tameUnit]
  rw [mul_inv, inv_inv, mul_comm])

/-- Discrete-valuation **tame symbol** at a height-one prime `v` of `R`. -/
@[expose]
def tameSymbol (v : HeightOneSpectrum R) (a b : Fˣ) : (R ⧸ v.asIdeal)ˣ :=
  (-1 : (R ⧸ v.asIdeal)ˣ) ^ (adicOrd v a * adicOrd v b) * adicUnitResidueHom v (tameUnit v a b)

theorem tameSymbol_def (v : HeightOneSpectrum R) (a b : Fˣ) :
    tameSymbol v a b = (-1 : (R ⧸ v.asIdeal)ˣ) ^ (adicOrd v a * adicOrd v b) *
      adicUnitResidueHom v (tameUnit v a b) := rfl

theorem tameSymbol_of_adicOrd_eq_zero (v : HeightOneSpectrum R) {a b : Fˣ}
    (ha : adicOrd v a = 0) (hb : adicOrd v b = 0) : tameSymbol v a b = 1 := by
  have htu : tameUnit v a b = 1 := Subtype.ext (by simp [tameUnit, ha, hb])
  simp [tameSymbol, ha, hb, htu]

@[simp] theorem tameSymbol_one_left (v : HeightOneSpectrum R) (b : Fˣ) : tameSymbol v 1 b = 1 := by
  have htu : tameUnit v 1 b = 1 := Subtype.ext (by simp [tameUnit])
  simp [tameSymbol, htu]

@[simp] theorem tameSymbol_one_right (v : HeightOneSpectrum R) (a : Fˣ) : tameSymbol v a 1 = 1 := by
  have htu : tameUnit v a 1 = 1 := Subtype.ext (by simp [tameUnit])
  simp [tameSymbol, htu]

theorem tameSymbol_mul_left (v : HeightOneSpectrum R) (a₁ a₂ b : Fˣ) :
    tameSymbol v (a₁ * a₂) b = tameSymbol v a₁ b * tameSymbol v a₂ b := by
  simp only [tameSymbol, adicOrd_mul, add_mul, zpow_add, tame_tameUnit_mul_left, map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem tameSymbol_mul_right (v : HeightOneSpectrum R) (a b₁ b₂ : Fˣ) :
    tameSymbol v a (b₁ * b₂) = tameSymbol v a b₁ * tameSymbol v a b₂ := by
  simp only [tameSymbol, adicOrd_mul, mul_add, zpow_add, tame_tameUnit_mul_right, map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem tameSymbol_inv_left (v : HeightOneSpectrum R) (a b : Fˣ) :
    tameSymbol v a⁻¹ b = (tameSymbol v a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← tameSymbol_mul_left, inv_mul_cancel, tameSymbol_one_left])

theorem tameSymbol_inv_right (v : HeightOneSpectrum R) (a b : Fˣ) :
    tameSymbol v a b⁻¹ = (tameSymbol v a b)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← tameSymbol_mul_right, inv_mul_cancel, tameSymbol_one_right])

/-- Skew-symmetry of the tame symbol: `τ_v(b, a) = τ_v(a, b)⁻¹`. -/
theorem tameSymbol_swap (v : HeightOneSpectrum R) (a b : Fˣ) :
    tameSymbol v b a = (tameSymbol v a b)⁻¹ := by
  rw [tameSymbol_def, tameSymbol_def, tame_tameUnit_swap, map_inv, mul_inv]
  congr 1
  have hsign : (-1 : (R ⧸ v.asIdeal)ˣ)⁻¹ = -1 := by simp
  rw [← inv_zpow, hsign, mul_comm (adicOrd v b) (adicOrd v a)]

theorem tameSymbol_unitsMap_algebraMap (v : HeightOneSpectrum R) (u₁ u₂ : Rˣ) :
    tameSymbol v (Units.map (algebraMap R F).toMonoidHom u₁)
      (Units.map (algebraMap R F).toMonoidHom u₂) = 1 :=
  tameSymbol_of_adicOrd_eq_zero v (adicOrd_unitsMap_algebraMap v u₁)
    (adicOrd_unitsMap_algebraMap v u₂)

theorem tameSymbol_sUnit {S : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R} (hv : v ∉ S)
    (u₁ u₂ : S.unit F) : tameSymbol v (u₁ : Fˣ) (u₂ : Fˣ) = 1 :=
  tameSymbol_of_adicOrd_eq_zero v (adicOrd_sUnit hv u₁) (adicOrd_sUnit hv u₂)

theorem tameSymbol_uniformizer_right (v : HeightOneSpectrum R) {π : Fˣ} (hπ : adicOrd v π = 1)
    (u : Rˣ) : tameSymbol v (Units.map (algebraMap R F).toMonoidHom u) π =
      Units.map (Ideal.Quotient.mk v.asIdeal).toMonoidHom u := by
  have hu0 := adicOrd_unitsMap_algebraMap (F := F) v u
  have htu : tameUnit v (Units.map (algebraMap R F).toMonoidHom u) π =
      ⟨Units.map (algebraMap R F).toMonoidHom u,
        (mem_unitGroup_iff_adicOrd_eq_zero v _).mpr hu0⟩ := Subtype.ext (by
    change (Units.map (algebraMap R F).toMonoidHom u) ^ adicOrd v π *
      (π ^ adicOrd v (Units.map (algebraMap R F).toMonoidHom u))⁻¹ =
      Units.map (algebraMap R F).toMonoidHom u
    rw [hπ, hu0, zpow_one, zpow_zero, inv_one, mul_one])
  rw [tameSymbol, hu0, zero_mul, zpow_zero, one_mul, htu, adicUnitResidueHom_unitsMap_algebraMap]

theorem tameSymbol_uniformizer_left (v : HeightOneSpectrum R) {π : Fˣ} (hπ : adicOrd v π = 1)
    (u : Rˣ) : tameSymbol v π (Units.map (algebraMap R F).toMonoidHom u) =
      (Units.map (Ideal.Quotient.mk v.asIdeal).toMonoidHom u)⁻¹ := by
  rw [tameSymbol_swap, tameSymbol_uniformizer_right v hπ u]

theorem coe_tameSymbol_algebraMap_uniformizer_right (v : HeightOneSpectrum R) {π : Fˣ}
    (hπ : adicOrd v π = 1) {r : R} (hr : r ∉ v.asIdeal) (ur : Fˣ)
    (hur : (ur : F) = algebraMap R F r) :
    ((tameSymbol v ur π : (R ⧸ v.asIdeal)ˣ) : R ⧸ v.asIdeal) = Ideal.Quotient.mk v.asIdeal r := by
  have hr_ord : adicOrd v ur = 0 := by
    rw [adicOrd_eq_zero_iff, hur, v.valuation_eq_one_iff_notMem]
    exact hr
  have htu : tameUnit v ur π = ⟨ur, (mem_unitGroup_iff_adicOrd_eq_zero v ur).mpr hr_ord⟩ :=
    Subtype.ext (by
      change ur ^ adicOrd v π * (π ^ adicOrd v ur)⁻¹ = ur
      rw [hπ, hr_ord, zpow_one, zpow_zero, inv_one, mul_one])
  rw [tameSymbol, hr_ord, zero_mul, zpow_zero, one_mul, htu]
  exact coe_adicUnitResidueHom_of_algebraMap v _ r hur

private lemma tame_eq_one_of_add_eq_one_pos (v : HeightOneSpectrum R) {a b : Fˣ}
    (hab : (a : F) + (b : F) = 1) (ha_pos : 0 < adicOrd v a) : tameSymbol v a b = 1 := by
  have hva_lt : v.valuation F (a : F) < 1 := (adicOrd_pos_iff v a).mp ha_pos
  have hvb_one : v.valuation F (b : F) = 1 := by
    rw [eq_sub_of_add_eq' hab, sub_eq_add_neg, add_comm]
    have hlt : v.valuation F (-(a : F)) < v.valuation F (1 : F) := by simpa using hva_lt
    simpa using Valuation.map_add_eq_of_lt_right (v.valuation F) hlt
  have hb_zero : adicOrd v b = 0 := (adicOrd_eq_zero_iff v b).mpr hvb_one
  let ub : (v.valuationSubringAtPrime F).unitGroup :=
    ⟨b, (mem_unitGroup_iff_adicOrd_eq_zero v b).mpr hb_zero⟩
  have hub_one : adicUnitResidueHom v ub = 1 := by
    rw [adicUnitResidueHom_eq_one_iff]
    have hb_sub : ((ub : Fˣ) : F) - 1 = -(a : F) := by
      change (b : F) - 1 = -(a : F)
      linear_combination hab
    rw [hb_sub, Valuation.map_neg]
    exact hva_lt
  have htu : tameUnit v a b = ub ^ (-adicOrd v a) :=
    Subtype.ext (by simp [tameUnit, ub, hb_zero, zpow_neg])
  rw [tameSymbol, hb_zero, mul_zero, zpow_zero, one_mul, htu, map_zpow, hub_one, one_zpow]

/-- **Ultrametric Steinberg Annihilation**: `(a : F) + (b : F) = 1 → tameSymbol v a b = 1`. -/
theorem tameSymbol_eq_one_of_add_eq_one (v : HeightOneSpectrum R) {a b : Fˣ}
    (hab : (a : F) + (b : F) = 1) : tameSymbol v a b = 1 := by
  rcases lt_trichotomy (adicOrd v a) 0 with ha_neg | ha_zero | ha_pos
  · have hva_gt : 1 < v.valuation F (a : F) := (adicOrd_neg_iff v a).mp ha_neg
    have hvb_eq_va : v.valuation F (b : F) = v.valuation F (a : F) := by
      rw [eq_sub_of_add_eq' hab, ← (v.valuation F).map_neg, neg_sub]
      have h1_lt : v.valuation F (1 : F) < v.valuation F (a : F) := by simpa using hva_gt
      rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ (by simpa using h1_lt)]
    have hord_eq : adicOrd v b = adicOrd v a := by simp only [adicOrd, hvb_eq_va]
    let u : (v.valuationSubringAtPrime F).unitGroup := ⟨b * a⁻¹, by
      rw [mem_unitGroup_iff_adicOrd_eq_zero, adicOrd_mul, adicOrd_inv, hord_eq, add_neg_cancel]⟩
    let neg_u : (v.valuationSubringAtPrime F).unitGroup :=
      ⟨-1, (mem_unitGroup_iff_adicOrd_eq_zero v (-1)).mpr (adicOrd_neg_one v)⟩ * u
    have h_neg_u_one : adicUnitResidueHom v neg_u = 1 := by
      rw [adicUnitResidueHom_eq_one_iff]
      have ha_inv : (a : F) * (a : F)⁻¹ = 1 := mul_inv_cancel₀ a.ne_zero
      have hval : (((neg_u : Fˣ) : F) - 1) = -(a : F)⁻¹ := by
        simp only [neg_u, Subgroup.coe_mul, Units.val_mul, Units.val_neg, Units.val_one, u,
          Units.val_inv_eq_inv_val]
        calc (-1 : F) * ((b : F) * (a : F)⁻¹) - 1
            = -((b : F) * (a : F)⁻¹) - (a : F) * (a : F)⁻¹ := by rw [ha_inv, neg_one_mul]
          _ = -(((a : F) + (b : F)) * (a : F)⁻¹) := by ring
          _ = -(a : F)⁻¹ := by rw [hab, one_mul]
      rw [hval, Valuation.map_neg, map_inv₀]
      exact inv_lt_one_of_one_lt₀ hva_gt
    have hu_res : adicUnitResidueHom v u = -1 := by
      rw [map_mul, adicUnitResidueHom_neg_one] at h_neg_u_one
      simpa using (mul_eq_one_iff_inv_eq.mp h_neg_u_one).symm
    set n : ℤ := -adicOrd v a
    have hm : adicOrd v a = -n := by simp [n]
    have htu : tameUnit v a b = u ^ n := Subtype.ext (by
      simp only [tameUnit, u, Subgroup.coe_zpow, hord_eq, hm]
      rw [mul_zpow, inv_zpow, zpow_neg, zpow_neg, inv_inv, zpow_neg, inv_inv, mul_comm])
    rw [tameSymbol, hord_eq, htu, map_zpow, hu_res, hm]
    have hsign : (-n) * (-n) + n = n * (n + 1) := by ring
    rw [← zpow_add, hsign]
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
    rw [hk, ← two_mul, zpow_mul]
    simp
  · rcases lt_trichotomy (adicOrd v b) 0 with hb_neg | hb_zero | hb_pos
    · exfalso
      have hvb_gt : 1 < v.valuation F (b : F) := (adicOrd_neg_iff v b).mp hb_neg
      have hva_one : v.valuation F (a : F) = 1 := (adicOrd_eq_zero_iff v a).mp ha_zero
      have hvb_le : v.valuation F (b : F) ≤ 1 := by
        rw [eq_sub_of_add_eq' hab]
        exact ((v.valuation F).map_sub 1 (a : F)).trans (by simp [hva_one])
      exact not_lt_of_ge hvb_le hvb_gt
    · exact tameSymbol_of_adicOrd_eq_zero v ha_zero hb_zero
    · rw [tameSymbol_swap, tame_eq_one_of_add_eq_one_pos v (add_comm (a : F) (b : F) ▸ hab) hb_pos,
        inv_one]
  · exact tame_eq_one_of_add_eq_one_pos v hab ha_pos
end LocalTameSymbol

/-- Bundled biadditive local tame symbol. -/
@[expose]
def tameSymbolBiaddHom (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] (v : HeightOneSpectrum R) :
    Additive Fˣ →+ Additive Fˣ →+ Additive (R ⧸ v.asIdeal)ˣ where
  toFun a :=
    { toFun := fun b => Additive.ofMul (tameSymbol v (Additive.toMul a) (Additive.toMul b))
      map_zero' := (congrArg Additive.ofMul (tameSymbol_one_right v _)).trans ofMul_one
      map_add' := fun _ _ =>
        (congrArg Additive.ofMul (tameSymbol_mul_right v _ _ _)).trans (ofMul_mul _ _) }
  map_zero' := AddMonoidHom.ext fun _ =>
    (congrArg Additive.ofMul (tameSymbol_one_left v _)).trans ofMul_one
  map_add' _ _ := AddMonoidHom.ext fun _ =>
    (congrArg Additive.ofMul (tameSymbol_mul_left v _ _ _)).trans (ofMul_mul _ _)

section LocalTameSymbolCorollaries
variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

@[simp] theorem tameSymbolBiaddHom_apply (v : HeightOneSpectrum R) (a b : Fˣ) :
    tameSymbolBiaddHom R F v (Additive.ofMul a) (Additive.ofMul b) =
      Additive.ofMul (tameSymbol v a b) := rfl

theorem tameSymbolBiaddHom_eq_zero_of_add_eq_one (v : HeightOneSpectrum R) {a b : Fˣ}
    (hab : (a : F) + (b : F) = 1) :
    tameSymbolBiaddHom R F v (Additive.ofMul a) (Additive.ofMul b) = 0 := by
  rw [tameSymbolBiaddHom_apply, tameSymbol_eq_one_of_add_eq_one v hab, ofMul_one]

@[simp] theorem tameSymbol_neg_self (v : HeightOneSpectrum R) (a : Fˣ) : tameSymbol v a (-a) = 1 :=
  Additive.ofMul.injective (steinberg_neg_self (tameSymbolBiaddHom R F v)
    (fun _ _ h => tameSymbolBiaddHom_eq_zero_of_add_eq_one v h) a)

theorem tameSymbol_self (v : HeightOneSpectrum R) (a : Fˣ) :
    tameSymbol v a a = tameSymbol v a (-1) :=
  Additive.ofMul.injective (steinberg_self_eq_neg_one (tameSymbolBiaddHom R F v)
    (fun _ _ h => tameSymbolBiaddHom_eq_zero_of_add_eq_one v h) a)
end LocalTameSymbolCorollaries

/-! ### Part 3: Finite Support, Global Bass–Tate Boundary, and `S`-Tame Boundary -/

section FiniteSupport
variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

private lemma tame_finite_intValuation_ne_one {r : R} (hr : r ≠ 0) :
    { v : HeightOneSpectrum R | v.intValuation r ≠ 1 }.Finite :=
  (Ideal.finite_factors (mt Ideal.span_singleton_eq_bot.mp hr)).subset fun v hv =>
    (v.intValuation_lt_one_iff_dvd r).mp (lt_of_le_of_ne (v.intValuation_le_one r) hv)

theorem finite_setOf_adicOrd_ne_zero (a : Fˣ) :
    { v : HeightOneSpectrum R | adicOrd v a ≠ 0 }.Finite := by
  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors R) (a : F)
  have hd0 : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.prop
  have hd_map0 : algebraMap R F (d : R) ≠ 0 :=
    fun h => hd0 ((IsFractionRing.injective R F) (h.trans (map_zero (algebraMap R F)).symm))
  have hn0 : n ≠ 0 := fun hn => mul_ne_zero a.ne_zero hd_map0 (hnd.trans (by rw [hn, map_zero]))
  refine ((tame_finite_intValuation_ne_one hn0).union
    (tame_finite_intValuation_ne_one hd0)).subset fun v hv => ?_
  by_contra hnot
  apply hv
  rw [adicOrd_eq_zero_iff]
  have hmul : v.valuation F (a : F) * v.valuation F (algebraMap R F (d : R)) =
      v.valuation F (algebraMap R F n) := by rw [← map_mul, hnd]
  rw [v.valuation_of_algebraMap, v.valuation_of_algebraMap,
    not_not.mp (not_or.mp hnot).2, not_not.mp (not_or.mp hnot).1, mul_one] at hmul
  exact hmul

theorem finite_setOf_tameSymbol_ne_one (a b : Fˣ) :
    { v : HeightOneSpectrum R | tameSymbol v a b ≠ 1 }.Finite :=
  ((finite_setOf_adicOrd_ne_zero a).union (finite_setOf_adicOrd_ne_zero b)).subset fun v hv => by
    by_contra hnot
    exact hv (tameSymbol_of_adicOrd_eq_zero v
      (not_not.mp (not_or.mp hnot).1) (not_not.mp (not_or.mp hnot).2))
end FiniteSupport

/-- The **global Bass–Tate tame boundary** biadditive homomorphism. -/
@[expose]
def globalTameBoundaryHom (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] :
    Additive Fˣ →+ Additive Fˣ →+ (Π₀ v : HeightOneSpectrum R, Additive (R ⧸ v.asIdeal)ˣ) where
  toFun a :=
    { toFun := fun b =>
        ⟨fun v => tameSymbolBiaddHom R F v a b,
          Trunc.mk ⟨(show { v : HeightOneSpectrum R | tameSymbolBiaddHom R F v a b ≠ 0 }.Finite from
            (finite_setOf_tameSymbol_ne_one (Additive.toMul a) (Additive.toMul b)).subset
              fun _ hv => mt (fun h1 => (congrArg Additive.ofMul h1).trans ofMul_one)
                hv).toFinset.val,
            fun v => (Classical.em (tameSymbolBiaddHom R F v a b = 0)).elim Or.inr fun hi =>
              Or.inl ((Set.Finite.mem_toFinset _).mpr hi)⟩⟩
      map_zero' := DFinsupp.ext fun v => map_zero (tameSymbolBiaddHom R F v a)
      map_add' := fun b₁ b₂ => DFinsupp.ext fun v => map_add (tameSymbolBiaddHom R F v a) b₁ b₂ }
  map_zero' := AddMonoidHom.ext fun b => DFinsupp.ext fun v =>
    (congrArg (fun f : Additive Fˣ →+ _ => f b) (map_zero (tameSymbolBiaddHom R F v)))
  map_add' a₁ a₂ := AddMonoidHom.ext fun b => DFinsupp.ext fun v =>
    (congrArg (fun f : Additive Fˣ →+ _ => f b) (map_add (tameSymbolBiaddHom R F v) a₁ a₂))

/-- The **away-from-`S` Bass–Tate tame boundary** biadditive homomorphism. -/
@[expose]
def sTameBoundaryHom (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] (S : Set (HeightOneSpectrum R)) :
    Additive Fˣ →+ Additive Fˣ →+
      (Π₀ v : { v : HeightOneSpectrum R // v ∉ S }, Additive (R ⧸ v.1.asIdeal)ˣ) where
  toFun a :=
    { toFun := fun b =>
        ⟨fun v => tameSymbolBiaddHom R F v.1 a b,
          Trunc.mk ⟨(show { v : { v : HeightOneSpectrum R // v ∉ S } |
              tameSymbolBiaddHom R F v.1 a b ≠ 0 }.Finite from
            ((finite_setOf_tameSymbol_ne_one (Additive.toMul a) (Additive.toMul b)).preimage
              Subtype.val_injective.injOn).subset
              fun _ hv => mt (fun h1 => (congrArg Additive.ofMul h1).trans ofMul_one)
                hv).toFinset.val,
            fun v => (Classical.em (tameSymbolBiaddHom R F v.1 a b = 0)).elim Or.inr fun hi =>
              Or.inl ((Set.Finite.mem_toFinset _).mpr hi)⟩⟩
      map_zero' := DFinsupp.ext fun v => map_zero (tameSymbolBiaddHom R F v.1 a)
      map_add' := fun b₁ b₂ => DFinsupp.ext fun v => map_add (tameSymbolBiaddHom R F v.1 a) b₁ b₂ }
  map_zero' := AddMonoidHom.ext fun b => DFinsupp.ext fun v =>
    (congrArg (fun f : Additive Fˣ →+ _ => f b) (map_zero (tameSymbolBiaddHom R F v.1)))
  map_add' a₁ a₂ := AddMonoidHom.ext fun b => DFinsupp.ext fun v =>
    (congrArg (fun f : Additive Fˣ →+ _ => f b) (map_add (tameSymbolBiaddHom R F v.1) a₁ a₂))

section GlobalAndSTameBoundaryLemmas
variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

@[simp] theorem globalTameBoundaryHom_apply (a b : Additive Fˣ) (v : HeightOneSpectrum R) :
    globalTameBoundaryHom R F a b v =
      Additive.ofMul (tameSymbol v (Additive.toMul a) (Additive.toMul b)) := rfl

theorem globalTameBoundaryHom_eq_zero_of_add_eq_one {a b : Fˣ} (hab : (a : F) + (b : F) = 1) :
    globalTameBoundaryHom R F (Additive.ofMul a) (Additive.ofMul b) = 0 :=
  DFinsupp.ext fun v => by simp [tameSymbol_eq_one_of_add_eq_one v hab]

theorem globalTameBoundaryHom_unitsMap_algebraMap (u₁ u₂ : Rˣ) :
    globalTameBoundaryHom R F
      (Additive.ofMul (Units.map (algebraMap R F).toMonoidHom u₁))
      (Additive.ofMul (Units.map (algebraMap R F).toMonoidHom u₂)) = 0 :=
  DFinsupp.ext fun v => by
    rw [globalTameBoundaryHom_apply, DFinsupp.zero_apply, toMul_ofMul, toMul_ofMul,
      tameSymbol_unitsMap_algebraMap, ofMul_one]

@[simp] theorem sTameBoundaryHom_apply (S : Set (HeightOneSpectrum R)) (a b : Additive Fˣ)
    (v : { v : HeightOneSpectrum R // v ∉ S }) :
    sTameBoundaryHom R F S a b v =
      Additive.ofMul (tameSymbol v.1 (Additive.toMul a) (Additive.toMul b)) := rfl

theorem sTameBoundaryHom_eq_zero_of_add_eq_one (S : Set (HeightOneSpectrum R)) {a b : Fˣ}
    (hab : (a : F) + (b : F) = 1) :
    sTameBoundaryHom R F S (Additive.ofMul a) (Additive.ofMul b) = 0 :=
  DFinsupp.ext fun v => by simp [tameSymbol_eq_one_of_add_eq_one v.1 hab]

theorem sTameBoundaryHom_sUnit (S : Set (HeightOneSpectrum R)) (u₁ u₂ : S.unit F) :
    sTameBoundaryHom R F S (Additive.ofMul (u₁ : Fˣ)) (Additive.ofMul (u₂ : Fˣ)) = 0 :=
  DFinsupp.ext fun v => by simp [tameSymbol_sUnit v.2 u₁ u₂]
end GlobalAndSTameBoundaryLemmas

/-! ### Part 4: Concrete Prime Evaluations over `ℤ` / `ℚ`, Sharpness & Archimedean Sign Symbol -/

section ConcreteRationalEvaluations
/-- The height-one prime ideal `(p) ⊂ ℤ` attached to a rational prime `p : ℕ`. -/
@[expose]
def intPrimeSpectrum (p : ℕ) (hp : p.Prime) : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)
  ne_bot := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast hp.ne_zero)

@[simp] theorem intPrimeSpectrum_asIdeal (p : ℕ) (hp : p.Prime) :
    (intPrimeSpectrum p hp).asIdeal = Ideal.span {(p : ℤ)} := rfl

theorem intPrimeSpectrum_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : intPrimeSpectrum p hp = intPrimeSpectrum q hq) : p = q := by
  have hspan : Ideal.span {(p : ℤ)} = Ideal.span {(q : ℤ)} := congrArg HeightOneSpectrum.asIdeal h
  simpa using Int.associated_iff_natAbs.mp (Ideal.span_singleton_eq_span_singleton.mp hspan)

theorem exists_intPrimeSpectrum (v : HeightOneSpectrum ℤ) :
    ∃ (p : ℕ) (hp : p.Prime), v = intPrimeSpectrum p hp := by
  let g : ℤ := Submodule.IsPrincipal.generator v.asIdeal
  have hg_span : Ideal.span {g} = v.asIdeal :=
    Submodule.IsPrincipal.span_singleton_generator v.asIdeal
  have hg_prime : Prime g := Submodule.IsPrincipal.prime_generator_of_isPrime v.asIdeal v.ne_bot
  refine ⟨g.natAbs, Int.prime_iff_natAbs_prime.mp hg_prime, ?_⟩
  ext1
  change v.asIdeal = Ideal.span {(g.natAbs : ℤ)}
  rw [← hg_span]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g)

/-- Nonzero natural number `n` packaged as a unit of `ℚ`. -/
@[expose]
def natRatUnit (n : ℕ) (hn : n ≠ 0) : ℚˣ := Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr hn)

@[simp] theorem coe_natRatUnit (n : ℕ) (hn : n ≠ 0) : ((natRatUnit n hn : ℚˣ) : ℚ) = (n : ℚ) := rfl

@[simp] theorem natRatUnit_one : natRatUnit 1 one_ne_zero = 1 := Units.ext (by simp)

theorem natRatUnit_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    natRatUnit (a * b) (mul_ne_zero ha hb) = natRatUnit a ha * natRatUnit b hb :=
  Units.ext (by simp)

theorem adicOrd_intPrimeSpectrum_self (p : ℕ) (hp : p.Prime) :
    adicOrd (intPrimeSpectrum p hp) (natRatUnit p hp.ne_zero) = 1 := by
  let v := intPrimeSpectrum p hp
  have hv : v.valuation ℚ (algebraMap ℤ ℚ (p : ℤ)) = WithZero.exp (-1 : ℤ) := by
    rw [v.valuation_of_algebraMap, v.intValuation_if_neg (by exact_mod_cast hp.ne_zero)]
    have hspan : Ideal.span {(p : ℤ)} = v.asIdeal := rfl
    have hirr : Irreducible (Associates.mk v.asIdeal) :=
      Associates.irreducible_mk.mpr v.irreducible
    rw [hspan, Associates.factors_self hirr, Associates.count_some hirr]
    simp
  simp only [adicOrd, coe_natRatUnit]
  have heq : ((p : ℕ) : ℚ) = algebraMap ℤ ℚ (p : ℤ) := by simp
  rw [heq, hv, WithZero.log_exp, neg_neg]

theorem adicOrd_intPrimeSpectrum_of_not_dvd {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hndvd : ¬ p ∣ n) : adicOrd (intPrimeSpectrum p hp) (natRatUnit n hn) = 0 := by
  rw [adicOrd_eq_zero_iff]
  have heq : ((natRatUnit n hn : ℚˣ) : ℚ) = algebraMap ℤ ℚ (n : ℤ) := by simp
  rw [heq, (intPrimeSpectrum p hp).valuation_eq_one_iff_notMem, intPrimeSpectrum_asIdeal,
    Ideal.mem_span_singleton]
  exact_mod_cast hndvd

/-- Canonical multiplicative equivalence `(ℤ ⧸ (p))ˣ ≃* (ZMod p)ˣ`. -/
@[expose]
def intPrimeResidueUnitsEquiv (p : ℕ) (hp : p.Prime) :
    (ℤ ⧸ (intPrimeSpectrum p hp).asIdeal)ˣ ≃* (ZMod p)ˣ :=
  Units.mapEquiv (Int.quotientSpanNatEquivZMod p).toMulEquiv

theorem coe_intPrimeResidueUnitsEquiv_mk (p : ℕ) (hp : p.Prime)
    (u : (ℤ ⧸ (intPrimeSpectrum p hp).asIdeal)ˣ) :
    ((intPrimeResidueUnitsEquiv p hp u : (ZMod p)ˣ) : ZMod p) =
      Int.quotientSpanNatEquivZMod p (u : ℤ ⧸ (intPrimeSpectrum p hp).asIdeal) := rfl

theorem intPrimeResidue_tameSymbol_nat_prime {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (hndvd : ¬ p ∣ n) :
    ((intPrimeResidueUnitsEquiv p hp
      (tameSymbol (intPrimeSpectrum p hp) (natRatUnit n hn) (natRatUnit p hp.ne_zero)) :
        (ZMod p)ˣ) : ZMod p) = (n : ZMod p) := by
  rw [coe_intPrimeResidueUnitsEquiv_mk]
  have hmem : ((n : ℤ) : ℤ) ∉ (intPrimeSpectrum p hp).asIdeal := by
    rw [intPrimeSpectrum_asIdeal, Ideal.mem_span_singleton]
    exact_mod_cast hndvd
  rw [coe_tameSymbol_algebraMap_uniformizer_right (intPrimeSpectrum p hp)
    (adicOrd_intPrimeSpectrum_self p hp) hmem (natRatUnit n hn) (by simp)]
  exact map_natCast (Int.quotientSpanNatEquivZMod p) n

private lemma tame_prime_nat_ne_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hndvd : ¬ p ∣ n)
    (hne : (1 : ZMod p) ≠ (n : ZMod p)) :
    tameSymbol (intPrimeSpectrum p hp) (natRatUnit p hp.ne_zero) (natRatUnit n hn) ≠ 1 := by
  intro h1
  have hval := intPrimeResidue_tameSymbol_nat_prime hp hn hndvd
  rw [tameSymbol_swap, h1, inv_one, map_one, Units.val_one] at hval
  exact hne hval

/-- **Concrete Witness 1 & Sharpness (`p = 3`)**: `tameSymbol v₃ 3 2 ≠ 1` (`3 + 2 ≠ 1`). -/
theorem tameSymbol_three_two_ne_one :
    tameSymbol (intPrimeSpectrum 3 (by decide))
      (Units.mk0 (3 : ℚ) (by norm_num)) (Units.mk0 (2 : ℚ) (by norm_num)) ≠ 1 :=
  tame_prime_nat_ne_one (p := 3) (n := 2) (by decide) (by decide) (by decide) (by decide)

/-- **Steinberg Partner at `p = 3`**: `3 + (-2) = 1` gives `tameSymbol v₃ 3 (-2) = 1`. -/
theorem tameSymbol_three_neg_two_eq_one :
    tameSymbol (intPrimeSpectrum 3 (by decide))
      (Units.mk0 (3 : ℚ) (by norm_num)) (Units.mk0 (-2 : ℚ) (by norm_num)) = 1 :=
  tameSymbol_eq_one_of_add_eq_one _ (by norm_num)

/-- **Concrete Witness 2 (`p = 5`)**: `tameSymbol v₅ 5 2 ≠ 1`. -/
theorem tameSymbol_five_two_ne_one :
    tameSymbol (intPrimeSpectrum 5 (by decide))
      (Units.mk0 (5 : ℚ) (by norm_num)) (Units.mk0 (2 : ℚ) (by norm_num)) ≠ 1 :=
  tame_prime_nat_ne_one (p := 5) (n := 2) (by decide) (by decide) (by decide) (by decide)

@[simp] theorem tameSymbol_int_neg_one_neg_one (v : HeightOneSpectrum ℤ) :
    tameSymbol v (-1 : ℚˣ) (-1 : ℚˣ) = 1 := by
  simpa using tameSymbol_unitsMap_algebraMap (F := ℚ) v (-1 : ℤˣ) (-1 : ℤˣ)

@[simp] theorem globalTameBoundaryHom_int_neg_one_neg_one :
    globalTameBoundaryHom ℤ ℚ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul (-1 : ℚˣ)) = 0 :=
  DFinsupp.ext fun v => by simp

/-- Archimedean sign homomorphism `Additive ℚˣ →+ ZMod 2`. -/
@[expose]
def ratSignHom : Additive ℚˣ →+ ZMod 2 where
  toFun x := if ((Additive.toMul x : ℚˣ) : ℚ) < 0 then 1 else 0
  map_zero' := by
    change (if (1 : ℚ) < 0 then (1 : ZMod 2) else 0) = 0
    norm_num
  map_add' x y := by
    change (if ((Additive.toMul x : ℚˣ) : ℚ) * ((Additive.toMul y : ℚˣ) : ℚ) < 0 then
        (1 : ZMod 2) else 0) =
      (if ((Additive.toMul x : ℚˣ) : ℚ) < 0 then 1 else 0) +
      (if ((Additive.toMul y : ℚˣ) : ℚ) < 0 then 1 else 0)
    rcases lt_or_gt_of_ne (Additive.toMul x).ne_zero with ha_neg | ha_pos
    · rcases lt_or_gt_of_ne (Additive.toMul y).ne_zero with hb_neg | hb_pos
      · have hnot := not_lt.mpr (mul_pos_of_neg_of_neg ha_neg hb_neg).le
        rw [ite_eq_right_iff.mpr fun h => (hnot h).elim,
          ite_eq_left_iff.mpr fun h => (h ha_neg).elim,
          ite_eq_left_iff.mpr fun h => (h hb_neg).elim]
        decide
      · simp [mul_neg_of_neg_of_pos ha_neg hb_pos, ha_neg, not_lt.mpr hb_pos.le]
    · rcases lt_or_gt_of_ne (Additive.toMul y).ne_zero with hb_neg | hb_pos
      · simp [mul_neg_of_pos_of_neg ha_pos hb_neg, not_lt.mpr ha_pos.le, hb_neg]
      · simp [not_lt.mpr (mul_pos ha_pos hb_pos).le, not_lt.mpr ha_pos.le, not_lt.mpr hb_pos.le]

@[simp] theorem ratSignHom_apply_neg_one : ratSignHom (Additive.ofMul (-1 : ℚˣ)) = 1 := by
  change (if (-1 : ℚ) < 0 then (1 : ZMod 2) else 0) = 1
  norm_num

/-- The **archimedean real sign Steinberg symbol** on `ℚˣ`. -/
@[expose]
def realSignSteinbergHom : Additive ℚˣ →+ Additive ℚˣ →+ ZMod 2 where
  toFun a :=
    { toFun := fun b => ratSignHom a * ratSignHom b
      map_zero' := by simp
      map_add' := fun b₁ b₂ => by rw [map_add, mul_add] }
  map_zero' := AddMonoidHom.ext fun _ => by simp
  map_add' a₁ a₂ := AddMonoidHom.ext fun _ => by simp [map_add, add_mul]

@[simp] theorem realSignSteinbergHom_apply (a b : Additive ℚˣ) :
    realSignSteinbergHom a b = ratSignHom a * ratSignHom b := rfl

theorem realSignSteinbergHom_eq_zero_of_add_eq_one {a b : ℚˣ} (hab : (a : ℚ) + (b : ℚ) = 1) :
    realSignSteinbergHom (Additive.ofMul a) (Additive.ofMul b) = 0 := by
  by_cases ha : (a : ℚ) < 0
  · have hb : ¬ (b : ℚ) < 0 := not_lt.mpr (by linarith : 0 < (b : ℚ)).le
    simp [realSignSteinbergHom, ratSignHom, hb]
  · simp [realSignSteinbergHom, ratSignHom, ha]

theorem realSignSteinbergHom_neg_one_neg_one :
    realSignSteinbergHom (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul (-1 : ℚˣ)) = 1 := by simp
end ConcreteRationalEvaluations

/-! ### Part 5: Milnor's Euclidean Prime-Filtration Theorem & Odd-Prime Tame Kernel Vanishing -/

section MilnorPrimeFiltration

/-- Subgroup of `ℚˣ` generated by `-1` and all rational primes `q ≤ m`. -/
@[expose]
def ratPrimeBoundedSubgroup (m : ℕ) : Subgroup ℚˣ :=
  Subgroup.closure
    ({-1} ∪ { u : ℚˣ | ∃ (q : ℕ) (hq : q.Prime), q ≤ m ∧ u = natRatUnit q hq.ne_zero })

theorem neg_one_mem_ratPrimeBoundedSubgroup (m : ℕ) : (-1 : ℚˣ) ∈ ratPrimeBoundedSubgroup m :=
  Subgroup.subset_closure (Or.inl rfl)

theorem prime_mem_ratPrimeBoundedSubgroup {m q : ℕ} (hq : q.Prime) (hqm : q ≤ m) :
    natRatUnit q hq.ne_zero ∈ ratPrimeBoundedSubgroup m :=
  Subgroup.subset_closure (Or.inr ⟨q, hq, hqm, rfl⟩)

theorem ratPrimeBoundedSubgroup_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ratPrimeBoundedSubgroup m₁ ≤ ratPrimeBoundedSubgroup m₂ :=
  Subgroup.closure_mono fun _ hu =>
    hu.imp id fun ⟨q, hq, hqm, h_eq⟩ => ⟨q, hq, hqm.trans h, h_eq⟩

theorem natRatUnit_mem_ratPrimeBoundedSubgroup :
    ∀ {n m : ℕ} (hn : n ≠ 0), n ≤ m → natRatUnit n hn ∈ ratPrimeBoundedSubgroup m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hn hnm
    rcases eq_or_ne n 1 with rfl | hn1
    · rw [natRatUnit_one]
      exact Subgroup.one_mem _
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      have hpos : 0 < n := Nat.pos_of_ne_zero hn
      let k : ℕ := n / n.minFac
      have hnk : n.minFac * k = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hk0 : k ≠ 0 := fun hk => hn (by rw [← hnk, hk, mul_zero])
      have hk_lt : k < n := Nat.div_lt_self hpos hp.one_lt
      have heq : natRatUnit n hn = natRatUnit n.minFac hp.ne_zero * natRatUnit k hk0 := by
        rw [← natRatUnit_mul]
        exact Units.ext (congrArg Nat.cast hnk.symm)
      rw [heq]
      exact Subgroup.mul_mem _
        (prime_mem_ratPrimeBoundedSubgroup hp ((Nat.minFac_le hpos).trans hnm))
        (ih k hk_lt hk0 (hk_lt.le.trans hnm))

theorem exists_mem_ratPrimeBoundedSubgroup (x : ℚˣ) : ∃ m : ℕ, x ∈ ratPrimeBoundedSubgroup m := by
  let q : ℚ := (x : ℚ)
  have habs0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr x.ne_zero)
  let M : ℕ := max q.num.natAbs q.den
  have hnum := natRatUnit_mem_ratPrimeBoundedSubgroup habs0 (le_max_left _ q.den)
  have hden := natRatUnit_mem_ratPrimeBoundedSubgroup q.den_nz (le_max_right q.num.natAbs _)
  refine ⟨M, ?_⟩
  rcases Int.natAbs_eq q.num with hpos | hneg
  · have hx_eq : x = natRatUnit q.num.natAbs habs0 * (natRatUnit q.den q.den_nz)⁻¹ := Units.ext (by
      simp only [coe_natRatUnit, Units.val_mul, Units.val_inv_eq_inv_val]
      have hcast : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
        simpa using congrArg (Int.cast (R := ℚ)) hpos.symm
      rw [hcast, ← div_eq_mul_inv, Rat.num_div_den])
    rw [hx_eq]
    exact Subgroup.mul_mem _ hnum (Subgroup.inv_mem _ hden)
  · have hx_eq : x = (-1) * natRatUnit q.num.natAbs habs0 * (natRatUnit q.den q.den_nz)⁻¹ :=
      Units.ext (by
        simp only [coe_natRatUnit, Units.val_mul, Units.val_neg, Units.val_one,
          Units.val_inv_eq_inv_val]
        have h1 : (q.num : ℚ) = -((q.num.natAbs : ℕ) : ℚ) := by
          simpa using congrArg (Int.cast (R := ℚ)) hneg
        rw [show (-1 : ℚ) * (q.num.natAbs : ℚ) = (q.num : ℚ) by linarith,
          ← div_eq_mul_inv, Rat.num_div_den])
    rw [hx_eq]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (neg_one_mem_ratPrimeBoundedSubgroup M) hnum) (Subgroup.inv_mem _ hden)

theorem adicOrd_eq_zero_of_mem_ratPrimeBoundedSubgroup {m p : ℕ} (hp : p.Prime) (hmp : m < p)
    {u : ℚˣ} (hu : u ∈ ratPrimeBoundedSubgroup m) : adicOrd (intPrimeSpectrum p hp) u = 0 := by
  refine Subgroup.closure_induction ?_ (adicOrd_one _) ?_ ?_ hu
  · rintro x (rfl | ⟨q, hq, hqm, rfl⟩)
    · exact adicOrd_neg_one _
    · exact adicOrd_intPrimeSpectrum_of_not_dvd hp hq.ne_zero
        (Nat.not_dvd_of_pos_of_lt hq.pos (lt_of_le_of_lt hqm hmp))
  · intro x y _ _ hx hy
    rw [adicOrd_mul, hx, hy, add_zero]
  · intro x _ hx
    rw [adicOrd_inv, hx, neg_zero]

variable {G : Type*} [AddCommGroup G]

/-- Milnor's prime filtration `L_m ≤ G` attached to `σ : Additive ℚˣ →+ Additive ℚˣ →+ G`. -/
@[expose]
def ratPrimeFiltration (σ : Additive ℚˣ →+ Additive ℚˣ →+ G) (m : ℕ) : AddSubgroup G :=
  AddSubgroup.closure { g : G | ∃ u ∈ ratPrimeBoundedSubgroup m, ∃ w ∈ ratPrimeBoundedSubgroup m,
    σ (Additive.ofMul u) (Additive.ofMul w) = g }

theorem symbol_mem_ratPrimeFiltration (σ : Additive ℚˣ →+ Additive ℚˣ →+ G) {m : ℕ} {u w : ℚˣ}
    (hu : u ∈ ratPrimeBoundedSubgroup m) (hw : w ∈ ratPrimeBoundedSubgroup m) :
    σ (Additive.ofMul u) (Additive.ofMul w) ∈ ratPrimeFiltration σ m :=
  AddSubgroup.subset_closure ⟨u, hu, w, hw, rfl⟩

theorem ratPrimeFiltration_mono (σ : Additive ℚˣ →+ Additive ℚˣ →+ G) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ratPrimeFiltration σ m₁ ≤ ratPrimeFiltration σ m₂ :=
  AddSubgroup.closure_mono fun _ ⟨u, hu, w, hw, h_eq⟩ =>
    ⟨u, ratPrimeBoundedSubgroup_mono h hu, w, ratPrimeBoundedSubgroup_mono h hw, h_eq⟩

theorem exists_mem_ratPrimeFiltration (σ : Additive ℚˣ →+ Additive ℚˣ →+ G) {z : G}
    (hz : z ∈ AddSubgroup.closure { g : G | ∃ a b : Additive ℚˣ, σ a b = g }) :
    ∃ m : ℕ, z ∈ ratPrimeFiltration σ m := by
  refine AddSubgroup.closure_induction ?_ ⟨1, AddSubgroup.zero_mem _⟩ ?_ ?_ hz
  · rintro g ⟨a, b, rfl⟩
    obtain ⟨m₁, hm₁⟩ := exists_mem_ratPrimeBoundedSubgroup (Additive.toMul a)
    obtain ⟨m₂, hm₂⟩ := exists_mem_ratPrimeBoundedSubgroup (Additive.toMul b)
    exact ⟨max m₁ m₂, symbol_mem_ratPrimeFiltration σ
      (ratPrimeBoundedSubgroup_mono (le_max_left _ _) hm₁)
      (ratPrimeBoundedSubgroup_mono (le_max_right _ _) hm₂)⟩
  · rintro x y _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
    exact ⟨max m₁ m₂, AddSubgroup.add_mem _
      (ratPrimeFiltration_mono σ (le_max_left _ _) hm₁)
      (ratPrimeFiltration_mono σ (le_max_right _ _) hm₂)⟩
  · rintro x _ ⟨m, hm⟩
    exact ⟨m, AddSubgroup.neg_mem _ hm⟩

private lemma tame_mem_ratPrimeBounded_one {u : ℚˣ} (hu : u ∈ ratPrimeBoundedSubgroup 1) :
    u = 1 ∨ u = -1 := by
  refine Subgroup.closure_induction ?_ (Or.inl rfl) ?_ ?_ hu
  · rintro x (rfl | ⟨q, hq, hq1, rfl⟩)
    · exact Or.inr rfl
    · exact (not_lt_of_ge hq1 hq.one_lt).elim
  · rintro x y _ _ (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul (-1))
    · exact Or.inr (mul_one (-1))
    · exact Or.inl (by simp)
  · rintro x _ (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (by simp)

theorem ratPrimeFiltration_one_eq_zmultiples (σ : Additive ℚˣ →+ Additive ℚˣ →+ G) :
    ratPrimeFiltration σ 1 =
      AddSubgroup.zmultiples (σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul (-1 : ℚˣ))) := by
  apply le_antisymm
  · rw [ratPrimeFiltration, AddSubgroup.closure_le]
    rintro g ⟨u, hu, w, hw, rfl⟩
    rcases tame_mem_ratPrimeBounded_one hu with rfl | rfl
    · rw [ofMul_one, map_zero, AddMonoidHom.zero_apply]
      exact AddSubgroup.zero_mem _
    · rcases tame_mem_ratPrimeBounded_one hw with rfl | rfl
      · rw [ofMul_one, map_zero]
        exact AddSubgroup.zero_mem _
      · exact AddSubgroup.mem_zmultiples _
  · rw [AddSubgroup.zmultiples_le]
    exact symbol_mem_ratPrimeFiltration σ (neg_one_mem_ratPrimeBoundedSubgroup 1)
      (neg_one_mem_ratPrimeBoundedSubgroup 1)

private lemma tame_ratPrimeFiltration_of_not_prime (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    {m : ℕ} (hnp : ¬ m.Prime) : ratPrimeFiltration σ m = ratPrimeFiltration σ (m - 1) := by
  have hsub : ratPrimeBoundedSubgroup m = ratPrimeBoundedSubgroup (m - 1) := le_antisymm
    (Subgroup.closure_mono fun _ hu => hu.imp id fun ⟨q, hq, hqm, h_eq⟩ =>
      ⟨q, hq, Nat.le_sub_one_of_lt (lt_of_le_of_ne hqm fun he => hnp (he ▸ hq)), h_eq⟩)
    (ratPrimeBoundedSubgroup_mono (Nat.sub_le m 1))
  simp only [ratPrimeFiltration, hsub]

private lemma tame_decomp_ratPrimeBounded_prime {p : ℕ} (hp : p.Prime) {x : ℚˣ}
    (hx : x ∈ ratPrimeBoundedSubgroup p) :
    ∃ u ∈ ratPrimeBoundedSubgroup (p - 1), ∃ k : ℤ, x = u * (natRatUnit p hp.ne_zero) ^ k := by
  refine Subgroup.closure_induction ?_ ⟨1, Subgroup.one_mem _, 0, by simp⟩ ?_ ?_ hx
  · rintro y (rfl | ⟨q, hq, hqp, rfl⟩)
    · exact ⟨-1, neg_one_mem_ratPrimeBoundedSubgroup _, 0, by simp⟩
    · rcases eq_or_lt_of_le hqp with rfl | hlt
      · exact ⟨1, Subgroup.one_mem _, 1, by simp⟩
      · exact ⟨natRatUnit q hq.ne_zero,
          prime_mem_ratPrimeBoundedSubgroup hq (Nat.le_sub_one_of_lt hlt), 0, by simp⟩
  · rintro x₁ x₂ _ _ ⟨u₁, hu₁, k₁, rfl⟩ ⟨u₂, hu₂, k₂, rfl⟩
    exact ⟨u₁ * u₂, Subgroup.mul_mem _ hu₁ hu₂, k₁ + k₂, by rw [zpow_add, mul_mul_mul_comm]⟩
  · rintro x₁ _ ⟨u₁, hu₁, k₁, rfl⟩
    exact ⟨u₁⁻¹, Subgroup.inv_mem _ hu₁, -k₁, by rw [mul_inv, zpow_neg]⟩

theorem exists_add_symbol_prime_of_mem_ratPrimeFiltration (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    {p : ℕ} (hp : p.Prime) {z : G} (hz : z ∈ ratPrimeFiltration σ p) :
    ∃ z₀ ∈ ratPrimeFiltration σ (p - 1), ∃ u ∈ ratPrimeBoundedSubgroup (p - 1),
      z = z₀ + σ (Additive.ofMul u) (Additive.ofMul (natRatUnit p hp.ne_zero)) := by
  let π : ℚˣ := natRatUnit p hp.ne_zero
  refine AddSubgroup.closure_induction ?_
    ⟨0, AddSubgroup.zero_mem _, 1, Subgroup.one_mem _, by simp⟩ ?_ ?_ hz
  · rintro g ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    obtain ⟨u₁, hu₁, k₁, rfl⟩ := tame_decomp_ratPrimeBounded_prime hp hx₁
    obtain ⟨u₂, hu₂, k₂, rfl⟩ := tame_decomp_ratPrimeBounded_prime hp hx₂
    let u : ℚˣ := u₁ ^ k₂ * u₂ ^ (-k₁) * (-1 : ℚˣ) ^ (-(k₁ * k₂))
    have hu : u ∈ ratPrimeBoundedSubgroup (p - 1) := Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hu₁ k₂) (Subgroup.zpow_mem _ hu₂ (-k₁)))
      (Subgroup.zpow_mem _ (neg_one_mem_ratPrimeBoundedSubgroup _) (-(k₁ * k₂)))
    refine ⟨σ (Additive.ofMul u₁) (Additive.ofMul u₂),
      symbol_mem_ratPrimeFiltration σ hu₁ hu₂, u, hu, ?_⟩
    have hswap1 := steinberg_swap σ hσ u₂ π
    have hself : σ (Additive.ofMul π) (Additive.ofMul π) =
        -σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul π) :=
      (steinberg_self_eq_neg_one σ hσ π).trans (steinberg_swap σ hσ (-1) π)
    have h_lhs : σ (Additive.ofMul (u₁ * π ^ k₁)) (Additive.ofMul (u₂ * π ^ k₂)) =
        σ (Additive.ofMul u₁) (Additive.ofMul u₂) +
        (k₂ • σ (Additive.ofMul u₁) (Additive.ofMul π) -
          k₁ • σ (Additive.ofMul u₂) (Additive.ofMul π) -
          (k₁ * k₂) • σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul π)) := by
      simp only [ofMul_mul, ofMul_zpow, map_add σ, map_zsmul σ, AddMonoidHom.add_apply,
        AddMonoidHom.zsmul_apply, map_add, map_zsmul, hswap1, hself, smul_add, smul_neg,
        ← mul_zsmul]
      rw [mul_comm k₂ k₁]
      abel
    have h_rhs : σ (Additive.ofMul u) (Additive.ofMul π) =
        k₂ • σ (Additive.ofMul u₁) (Additive.ofMul π) -
          k₁ • σ (Additive.ofMul u₂) (Additive.ofMul π) -
          (k₁ * k₂) • σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul π) := by
      simp only [u, ofMul_mul, ofMul_zpow, map_add σ, map_zsmul σ, AddMonoidHom.add_apply,
        AddMonoidHom.zsmul_apply]
      rw [neg_zsmul, neg_zsmul]
      abel
    rw [h_lhs, h_rhs]
  · rintro g₁ g₂ _ _ ⟨z₁, hz₁, u₁, hu₁, rfl⟩ ⟨z₂, hz₂, u₂, hu₂, rfl⟩
    refine ⟨z₁ + z₂, AddSubgroup.add_mem _ hz₁ hz₂, u₁ * u₂, Subgroup.mul_mem _ hu₁ hu₂, ?_⟩
    rw [ofMul_mul, map_add σ, AddMonoidHom.add_apply]
    abel
  · rintro g₁ _ ⟨z₁, hz₁, u₁, hu₁, rfl⟩
    refine ⟨-z₁, AddSubgroup.neg_mem _ hz₁, u₁⁻¹, Subgroup.inv_mem _ hu₁, ?_⟩
    rw [ofMul_inv, map_neg σ, AddMonoidHom.neg_apply]
    abel

/-- **Milnor's Euclidean Modular Multiplicativity Lemma**: for a prime `p` and integers
`1 ≤ a, b < p` with `r = (a * b) % p`, `σ(a, p) + σ(b, p) - σ(r, p) ∈ ratPrimeFiltration σ (p-1)`.
-/
theorem euclidean_mod_prime_step (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    {p a b : ℕ} (hp : p.Prime) (ha0 : a ≠ 0) (ha : a < p) (hb0 : b ≠ 0) (hb : b < p)
    (hr0 : (a * b) % p ≠ 0) :
    σ (Additive.ofMul (natRatUnit a ha0)) (Additive.ofMul (natRatUnit p hp.ne_zero)) +
      σ (Additive.ofMul (natRatUnit b hb0)) (Additive.ofMul (natRatUnit p hp.ne_zero)) -
      σ (Additive.ofMul (natRatUnit ((a * b) % p) hr0))
        (Additive.ofMul (natRatUnit p hp.ne_zero)) ∈
      ratPrimeFiltration σ (p - 1) := by
  set q : ℕ := (a * b) / p
  set r : ℕ := (a * b) % p
  have hdiv : p * q + r = a * b := Nat.div_add_mod (a * b) p
  let π : ℚˣ := natRatUnit p hp.ne_zero
  rcases eq_or_ne q 0 with hq0 | hq0
  · rw [hq0, mul_zero, zero_add] at hdiv
    have hu_eq : natRatUnit a ha0 * natRatUnit b hb0 = natRatUnit r hr0 := by
      rw [← natRatUnit_mul ha0 hb0]
      exact Units.ext (congrArg Nat.cast hdiv.symm)
    rw [← AddMonoidHom.add_apply, ← map_add σ, ← ofMul_mul, hu_eq, sub_self]
    exact AddSubgroup.zero_mem _
  · have hq_lt : q < p := lt_of_mul_lt_mul_left
      (lt_of_le_of_lt (Nat.le.intro hdiv) (Nat.mul_lt_mul'' ha hb)) hp.pos.le
    have ha_mem := natRatUnit_mem_ratPrimeBoundedSubgroup ha0 (Nat.le_sub_one_of_lt ha)
    have hb_mem := natRatUnit_mem_ratPrimeBoundedSubgroup hb0 (Nat.le_sub_one_of_lt hb)
    have hq_mem := natRatUnit_mem_ratPrimeBoundedSubgroup hq0 (Nat.le_sub_one_of_lt hq_lt)
    have hr_mem := natRatUnit_mem_ratPrimeBoundedSubgroup hr0
      (Nat.le_sub_one_of_lt (Nat.mod_lt (a * b) hp.pos))
    let u : ℚˣ := natRatUnit q hq0 * (natRatUnit a ha0 * natRatUnit b hb0)⁻¹
    let w : ℚˣ := natRatUnit r hr0 * (natRatUnit a ha0 * natRatUnit b hb0)⁻¹
    have hu_mem := Subgroup.mul_mem _ hq_mem (Subgroup.inv_mem _ (Subgroup.mul_mem _ ha_mem hb_mem))
    have hw_mem := Subgroup.mul_mem _ hr_mem (Subgroup.inv_mem _ (Subgroup.mul_mem _ ha_mem hb_mem))
    have hstein : σ (Additive.ofMul (u * π)) (Additive.ofMul w) = 0 := hσ (u * π) w (by
      simp only [u, w, π, Units.val_mul, Units.val_inv_eq_inv_val, coe_natRatUnit]
      have hab_ne : ((a : ℚ) * (b : ℚ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb0)
      have hdiv_q : (p : ℚ) * (q : ℚ) + (r : ℚ) = (a : ℚ) * (b : ℚ) := by exact_mod_cast hdiv
      calc (q : ℚ) * ((a : ℚ) * (b : ℚ))⁻¹ * (p : ℚ) + (r : ℚ) * ((a : ℚ) * (b : ℚ))⁻¹
          = ((p : ℚ) * (q : ℚ) + (r : ℚ)) * ((a : ℚ) * (b : ℚ))⁻¹ := by ring
        _ = 1 := by rw [hdiv_q, mul_inv_cancel₀ hab_ne])
    rw [ofMul_mul, map_add σ, AddMonoidHom.add_apply] at hstein
    have hpw : σ (Additive.ofMul π) (Additive.ofMul w) =
        σ (Additive.ofMul (natRatUnit a ha0)) (Additive.ofMul π) +
        σ (Additive.ofMul (natRatUnit b hb0)) (Additive.ofMul π) -
        σ (Additive.ofMul (natRatUnit r hr0)) (Additive.ofMul π) := by
      rw [steinberg_swap σ hσ w π]
      simp only [w, ofMul_mul, ofMul_inv, map_add σ, map_neg σ, AddMonoidHom.add_apply,
        AddMonoidHom.neg_apply]
      abel
    have hrel := eq_neg_of_add_eq_zero_right hstein
    rw [hpw] at hrel
    rw [hrel]
    exact AddSubgroup.neg_mem _ (symbol_mem_ratPrimeFiltration σ hu_mem hw_mem)

private lemma tame_symbol_pred_prime_eq_neg_one (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    {p : ℕ} (hp : p.Prime) (hp1 : p - 1 ≠ 0) :
    σ (Additive.ofMul (natRatUnit (p - 1) hp1)) (Additive.ofMul (natRatUnit p hp.ne_zero)) =
      σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul (natRatUnit p hp.ne_zero)) := by
  let π : ℚˣ := natRatUnit p hp.ne_zero
  let a : ℚˣ := natRatUnit (p - 1) hp1
  have hstein : σ (Additive.ofMul (a * π⁻¹)) (Additive.ofMul π⁻¹) = 0 := hσ (a * π⁻¹) π⁻¹ (by
    simp only [a, π, Units.val_mul, Units.val_inv_eq_inv_val, coe_natRatUnit]
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hp_sub : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hp.one_lt.le
    calc ((p - 1 : ℕ) : ℚ) * (p : ℚ)⁻¹ + (p : ℚ)⁻¹
        = (((p - 1 : ℕ) : ℚ) + 1) * (p : ℚ)⁻¹ := by ring
      _ = 1 := by rw [hp_sub, mul_inv_cancel₀ hp_ne])
  rw [ofMul_mul, ofMul_inv, map_add σ, map_neg σ, AddMonoidHom.add_apply,
    AddMonoidHom.neg_apply, map_neg, map_neg, neg_neg,
    steinberg_self_eq_neg_one σ hσ π, steinberg_swap σ hσ (-1) π] at hstein
  have h2 : 2 • σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul π) = 0 := by
    rw [two_nsmul, ← AddMonoidHom.add_apply, ← map_add σ, ← ofMul_mul]
    have hsq : (-1 : ℚˣ) * (-1 : ℚˣ) = 1 := by simp
    rw [hsq, ofMul_one, map_zero, AddMonoidHom.zero_apply]
  rw [two_nsmul] at h2
  rw [← eq_neg_of_add_eq_zero_left h2] at hstein
  exact (eq_of_sub_eq_zero (by
    calc σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul π) - σ (Additive.ofMul a) (Additive.ofMul π)
        = -σ (Additive.ofMul a) (Additive.ofMul π) +
            σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul π) := by abel
      _ = 0 := hstein)).symm

private lemma tame_zmodUnitValNeZero {p : ℕ} (hp : p.Prime) (α : (ZMod p)ˣ) :
    (α : ZMod p).val ≠ 0 := by
  have _hFact : Fact p.Prime := ⟨hp⟩
  exact fun h0 => α.ne_zero ((ZMod.val_eq_zero (α : ZMod p)).mp h0)

private def tame_zmodToQuotFiltrationHom (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    {p : ℕ} (hp : p.Prime) :
    (ZMod p)ˣ →* Multiplicative (G ⧸ ratPrimeFiltration σ (p - 1)) where
  toFun α := Multiplicative.ofAdd (QuotientAddGroup.mk
    (σ (Additive.ofMul (natRatUnit (α : ZMod p).val (tame_zmodUnitValNeZero hp α)))
      (Additive.ofMul (natRatUnit p hp.ne_zero))))
  map_one' := by
    have _hFact : Fact p.Prime := ⟨hp⟩
    have h1 : natRatUnit ((1 : (ZMod p)ˣ) : ZMod p).val (tame_zmodUnitValNeZero hp 1) = 1 :=
      Units.ext (by simp only [coe_natRatUnit, Units.val_one, ZMod.val_one p, Nat.cast_one])
    rw [h1, ofMul_one, map_zero σ, AddMonoidHom.zero_apply, QuotientAddGroup.mk_zero, ofAdd_zero]
  map_mul' α β := by
    have _hFact : Fact p.Prime := ⟨hp⟩
    change Multiplicative.ofAdd (QuotientAddGroup.mk _) =
      Multiplicative.ofAdd (QuotientAddGroup.mk _ + QuotientAddGroup.mk _)
    rw [← QuotientAddGroup.mk_add]
    congr 1
    rw [QuotientAddGroup.eq_iff_sub_mem]
    have hmul_val : (((α * β : (ZMod p)ˣ) : ZMod p)).val =
        ((α : ZMod p).val * (β : ZMod p).val) % p := ZMod.val_mul (α : ZMod p) (β : ZMod p)
    have hmem := euclidean_mod_prime_step σ hσ hp (tame_zmodUnitValNeZero hp α)
      (ZMod.val_lt (α : ZMod p)) (tame_zmodUnitValNeZero hp β) (ZMod.val_lt (β : ZMod p))
      (hmul_val ▸ tame_zmodUnitValNeZero hp (α * β))
    have hunit_eq : natRatUnit ((α * β : (ZMod p)ˣ) : ZMod p).val
        (tame_zmodUnitValNeZero hp (α * β)) =
        natRatUnit (((α : ZMod p).val * (β : ZMod p).val) % p)
          (hmul_val ▸ tame_zmodUnitValNeZero hp (α * β)) := Units.ext (congrArg Nat.cast hmul_val)
    rw [hunit_eq]
    convert AddSubgroup.neg_mem _ hmem using 1
    abel

private lemma tame_symbol_prime_mem_filtration_of_tameSymbol_eq_one
    (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    {p : ℕ} (hp : p.Prime) {u : ℚˣ} (hu : u ∈ ratPrimeBoundedSubgroup (p - 1))
    (htame : tameSymbol (intPrimeSpectrum p hp) u (natRatUnit p hp.ne_zero) = 1) :
    σ (Additive.ofMul u) (Additive.ofMul (natRatUnit p hp.ne_zero)) ∈
      ratPrimeFiltration σ (p - 1) := by
  have _hFact : Fact p.Prime := ⟨hp⟩
  let v := intPrimeSpectrum p hp
  let π := natRatUnit p hp.ne_zero
  let φ₁ : ratPrimeBoundedSubgroup (p - 1) →*
      Multiplicative (G ⧸ ratPrimeFiltration σ (p - 1)) :=
    { toFun := fun x => Multiplicative.ofAdd
        (QuotientAddGroup.mk (σ (Additive.ofMul (x : ℚˣ)) (Additive.ofMul π)))
      map_one' := by
        rw [Subgroup.coe_one, ofMul_one, map_zero σ, AddMonoidHom.zero_apply,
          QuotientAddGroup.mk_zero, ofAdd_zero]
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (QuotientAddGroup.mk _) =
          Multiplicative.ofAdd (QuotientAddGroup.mk _ + QuotientAddGroup.mk _)
        rw [Subgroup.coe_mul, ofMul_mul, map_add σ, AddMonoidHom.add_apply,
          QuotientAddGroup.mk_add] }
  let resHom : ratPrimeBoundedSubgroup (p - 1) →* (ZMod p)ˣ :=
    (intPrimeResidueUnitsEquiv p hp).toMonoidHom.comp
      { toFun := fun x => tameSymbol v (x : ℚˣ) π
        map_one' := tameSymbol_one_left v π
        map_mul' := fun x y => tameSymbol_mul_left v (x : ℚˣ) (y : ℚˣ) π }
  let φ₂ := (tame_zmodToQuotFiltrationHom σ hσ hp).comp resHom
  have hφ_eq : ∀ x : ℚˣ, (hx : x ∈ ratPrimeBoundedSubgroup (p - 1)) → φ₁ ⟨x, hx⟩ = φ₂ ⟨x, hx⟩ := by
    intro x hx
    refine Subgroup.closure_induction ?_ (φ₁.map_one.trans φ₂.map_one.symm) ?_ ?_ hx
    · rintro y (rfl | ⟨q, hq, hqp, rfl⟩)
      · have hmem_neg := neg_one_mem_ratPrimeBoundedSubgroup (p - 1)
        have hres_neg : resHom ⟨-1, hmem_neg⟩ = -1 := Units.ext (by
          simp only [resHom, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe,
            MonoidHom.coe_ofClass, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_neg, Units.val_one]
          have h_unif : tameSymbol v (-1 : ℚˣ) π =
              Units.map (Ideal.Quotient.mk v.asIdeal).toMonoidHom (-1 : ℤˣ) := by
            simpa using tameSymbol_uniformizer_right v (adicOrd_intPrimeSpectrum_self p hp) (-1)
          rw [h_unif, coe_intPrimeResidueUnitsEquiv_mk]
          change Int.quotientSpanNatEquivZMod p (-1 : ℤ ⧸ Ideal.span {(p : ℤ)}) = -1
          simp)
        change φ₁ ⟨-1, hmem_neg⟩ = tame_zmodToQuotFiltrationHom σ hσ hp (resHom ⟨-1, hmem_neg⟩)
        rw [hres_neg]
        change Multiplicative.ofAdd (QuotientAddGroup.mk _) =
          Multiplicative.ofAdd (QuotientAddGroup.mk _)
        congr 2
        have hval_neg1 : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
          rw [Units.val_neg, Units.val_one, ZMod.neg_val, ZMod.val_one,
            ite_eq_right_iff.mpr fun h => (one_ne_zero h).elim]
        have hu_eq : natRatUnit ((-1 : (ZMod p)ˣ) : ZMod p).val
            (tame_zmodUnitValNeZero hp (-1)) =
            natRatUnit (p - 1) (Nat.sub_ne_zero_of_lt hp.one_lt) :=
          Units.ext (congrArg Nat.cast hval_neg1)
        rw [hu_eq, tame_symbol_pred_prime_eq_neg_one σ hσ hp (Nat.sub_ne_zero_of_lt hp.one_lt)]
      · have hqp_lt : q < p := Nat.lt_of_le_sub_one hp.pos hqp
        have hmem_q := prime_mem_ratPrimeBoundedSubgroup hq hqp
        have hres_q : ((resHom ⟨natRatUnit q hq.ne_zero, hmem_q⟩ : (ZMod p)ˣ) : ZMod p) =
            (q : ZMod p) := intPrimeResidue_tameSymbol_nat_prime hp hq.ne_zero
          (Nat.not_dvd_of_pos_of_lt hq.pos hqp_lt)
        change Multiplicative.ofAdd (QuotientAddGroup.mk _) =
          Multiplicative.ofAdd (QuotientAddGroup.mk _)
        congr 2
        have hval_q : ((resHom ⟨natRatUnit q hq.ne_zero, hmem_q⟩ : (ZMod p)ˣ) : ZMod p).val =
            q := by rw [hres_q, ZMod.val_natCast, Nat.mod_eq_of_lt hqp_lt]
        have hu_eq : natRatUnit
            ((resHom ⟨natRatUnit q hq.ne_zero, hmem_q⟩ : (ZMod p)ˣ) : ZMod p).val
            (tame_zmodUnitValNeZero hp _) = natRatUnit q hq.ne_zero :=
          Units.ext (congrArg Nat.cast hval_q)
        rw [hu_eq]
    · intro x₁ x₂ hx₁ hx₂ ih₁ ih₂
      change φ₁ (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩) = φ₂ (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩)
      rw [map_mul, map_mul, ih₁, ih₂]
    · intro x₁ hx₁ ih₁
      change φ₁ ⟨x₁, hx₁⟩⁻¹ = φ₂ ⟨x₁, hx₁⟩⁻¹
      rw [map_inv, map_inv, ih₁]
  have heq := hφ_eq u hu
  have hres_one : resHom ⟨u, hu⟩ = 1 := by
    change (intPrimeResidueUnitsEquiv p hp).toMonoidHom (tameSymbol v u π) = 1
    rw [htame, map_one]
  change φ₁ ⟨u, hu⟩ = tame_zmodToQuotFiltrationHom σ hσ hp (resHom ⟨u, hu⟩) at heq
  rw [hres_one, map_one] at heq
  exact (QuotientAddGroup.eq_zero_iff _).mp (Multiplicative.ofAdd.injective heq)

private lemma tame_boundary_eq_zero_at_gt_prime (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (bdry : G →+ (Π₀ v : HeightOneSpectrum ℤ, Additive (ℤ ⧸ v.asIdeal)ˣ))
    (hbdry : ∀ a b : Additive ℚˣ, bdry (σ a b) = globalTameBoundaryHom ℤ ℚ a b)
    {m p : ℕ} (hp : p.Prime) (hmp : m < p) {z : G} (hz : z ∈ ratPrimeFiltration σ m) :
    bdry z (intPrimeSpectrum p hp) = 0 := by
  let evalHom : G →+ Additive (ℤ ⧸ (intPrimeSpectrum p hp).asIdeal)ˣ :=
    { toFun := fun g => bdry g (intPrimeSpectrum p hp)
      map_zero' := by rw [map_zero, DFinsupp.zero_apply]
      map_add' := fun g₁ g₂ => by rw [map_add, DFinsupp.add_apply] }
  change evalHom z = 0
  refine AddSubgroup.closure_induction ?_ (map_zero evalHom) ?_ ?_ hz
  · rintro g ⟨u, hu, w, hw, rfl⟩
    change bdry (σ (Additive.ofMul u) (Additive.ofMul w)) (intPrimeSpectrum p hp) = 0
    rw [hbdry, globalTameBoundaryHom_apply]
    simp only [toMul_ofMul]
    rw [tameSymbol_of_adicOrd_eq_zero _
      (adicOrd_eq_zero_of_mem_ratPrimeBoundedSubgroup hp hmp hu)
      (adicOrd_eq_zero_of_mem_ratPrimeBoundedSubgroup hp hmp hw), ofMul_one]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro x _ hx
    rw [map_neg, hx, neg_zero]

/-- **Milnor's Theorem 11.6 (Tame Kernel Determination over `ℤ` / `ℚ`)**. -/
theorem ratTameBoundary_ker_eq_zmultiples (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (hgen : AddSubgroup.closure { g : G | ∃ a b : Additive ℚˣ, σ a b = g } = ⊤)
    (bdry : G →+ (Π₀ v : HeightOneSpectrum ℤ, Additive (ℤ ⧸ v.asIdeal)ˣ))
    (hbdry : ∀ a b : Additive ℚˣ, bdry (σ a b) = globalTameBoundaryHom ℤ ℚ a b) :
    bdry.ker =
      AddSubgroup.zmultiples (σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul (-1 : ℚˣ))) := by
  apply le_antisymm
  · intro z hz
    rw [AddMonoidHom.mem_ker] at hz
    have hz_top : z ∈ AddSubgroup.closure { g : G | ∃ a b : Additive ℚˣ, σ a b = g } := by
      rw [hgen]
      trivial
    obtain ⟨M, hM⟩ := exists_mem_ratPrimeFiltration σ hz_top
    have hdesc : ∀ m : ℕ, z ∈ ratPrimeFiltration σ m → bdry z = 0 → z ∈ ratPrimeFiltration σ 1 := by
      intro m
      induction m with
      | zero => exact fun hm _ => ratPrimeFiltration_mono σ (by decide : 0 ≤ 1) hm
      | succ k ih =>
        intro hm hker
        rcases eq_or_ne k 0 with rfl | _hk0
        · exact hm
        · by_cases hp : (k + 1).Prime
          · obtain ⟨z₀, hz₀, u, hu, rfl⟩ :=
              exists_add_symbol_prime_of_mem_ratPrimeFiltration σ hσ hp hm
            have h_eval : (bdry (z₀ + σ (Additive.ofMul u)
                (Additive.ofMul (natRatUnit (k + 1) hp.ne_zero))))
                (intPrimeSpectrum (k + 1) hp) = 0 := by rw [hker, DFinsupp.zero_apply]
            rw [map_add, DFinsupp.add_apply,
              tame_boundary_eq_zero_at_gt_prime σ bdry hbdry hp (Nat.lt_succ_self k) hz₀,
              zero_add, hbdry, globalTameBoundaryHom_apply] at h_eval
            have htame : tameSymbol (intPrimeSpectrum (k + 1) hp) u
                (natRatUnit (k + 1) hp.ne_zero) = 1 := Additive.ofMul.injective h_eval
            exact ih (AddSubgroup.add_mem _ hz₀
              (tame_symbol_prime_mem_filtration_of_tameSymbol_eq_one σ hσ hp hu htame)) hker
          · rw [tame_ratPrimeFiltration_of_not_prime σ hp] at hm
            exact ih hm hker
    rw [← ratPrimeFiltration_one_eq_zmultiples σ]
    exact hdesc M hM hz
  · rw [AddSubgroup.zmultiples_le, AddMonoidHom.mem_ker, hbdry,
      globalTameBoundaryHom_int_neg_one_neg_one]

/-- Every element of the global tame kernel over `ℤ` is `2`-torsion (`2 • z = 0`). -/
theorem two_nsmul_eq_zero_of_mem_ratTameBoundary_ker (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (hgen : AddSubgroup.closure { g : G | ∃ a b : Additive ℚˣ, σ a b = g } = ⊤)
    (bdry : G →+ (Π₀ v : HeightOneSpectrum ℤ, Additive (ℤ ⧸ v.asIdeal)ˣ))
    (hbdry : ∀ a b : Additive ℚˣ, bdry (σ a b) = globalTameBoundaryHom ℤ ℚ a b)
    {z : G} (hz : z ∈ bdry.ker) : 2 • z = 0 := by
  rw [ratTameBoundary_ker_eq_zmultiples σ hσ hgen bdry hbdry, AddSubgroup.mem_zmultiples_iff] at hz
  rcases hz with ⟨k, rfl⟩
  rw [← natCast_zsmul, zsmul_comm, natCast_zsmul, steinberg_two_nsmul_neg_one_right σ (-1),
    zsmul_zero]

/-- **Milnor's Theorem 11.6 (Surjectivity of the Global Bass–Tate Boundary over `ℤ`)**. -/
theorem ratTameBoundary_surjective (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (bdry : G →+ (Π₀ v : HeightOneSpectrum ℤ, Additive (ℤ ⧸ v.asIdeal)ˣ))
    (hbdry : ∀ a b : Additive ℚˣ, bdry (σ a b) = globalTameBoundaryHom ℤ ℚ a b) :
    Function.Surjective bdry := by
  have h_bounded : ∀ M : ℕ, ∀ f : Π₀ v : HeightOneSpectrum ℤ, Additive (ℤ ⧸ v.asIdeal)ˣ,
      (∀ (q : ℕ) (hq : q.Prime), M < q → f (intPrimeSpectrum q hq) = 0) → f ∈ bdry.range := by
    intro M
    induction M with
    | zero =>
      intro f hf
      have hf0 : f = 0 := DFinsupp.ext fun w => by
        obtain ⟨q, hq, rfl⟩ := exists_intPrimeSpectrum w
        exact hf q hq hq.pos
      rw [hf0]
      exact AddSubgroup.zero_mem _
    | succ k ih =>
      intro f hf
      by_cases hp : (k + 1).Prime
      · have _hFact : Fact (k + 1).Prime := ⟨hp⟩
        let v := intPrimeSpectrum (k + 1) hp
        let uZ : (ZMod (k + 1))ˣ := intPrimeResidueUnitsEquiv (k + 1) hp (Additive.toMul (f v))
        let a : ℕ := (uZ : ZMod (k + 1)).val
        have ha0 : a ≠ 0 := tame_zmodUnitValNeZero hp uZ
        have ha_lt : a < k + 1 := ZMod.val_lt (uZ : ZMod (k + 1))
        let g₀ : G :=
          σ (Additive.ofMul (natRatUnit a ha0)) (Additive.ofMul (natRatUnit (k + 1) hp.ne_zero))
        have hg₀_at : bdry g₀ v = f v := by
          rw [hbdry, globalTameBoundaryHom_apply]
          refine Additive.toMul.injective ((intPrimeResidueUnitsEquiv (k + 1) hp).injective
            (Units.ext ?_))
          simp only [toMul_ofMul]
          rw [intPrimeResidue_tameSymbol_nat_prime hp ha0
            (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) ha_lt)]
          exact ZMod.natCast_zmod_val (uZ : ZMod (k + 1))
        have hf_sub : f - bdry g₀ ∈ bdry.range := ih (f - bdry g₀) fun q hq hkq => by
          rw [DFinsupp.sub_apply]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkq) with heq | hgt
          · subst heq
            have hhq : hq = hp := Subsingleton.elim _ _
            subst hhq
            exact sub_eq_zero.mpr hg₀_at.symm
          · rw [hf q hq hgt, zero_sub, neg_eq_zero, hbdry, globalTameBoundaryHom_apply]
            simp only [toMul_ofMul]
            rw [tameSymbol_of_adicOrd_eq_zero _
              (adicOrd_intPrimeSpectrum_of_not_dvd hq ha0
                (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ha0) (ha_lt.trans hgt)))
              (adicOrd_intPrimeSpectrum_of_not_dvd hq hp.ne_zero
                (Nat.not_dvd_of_pos_of_lt hp.pos hgt)), ofMul_one]
        simpa using AddSubgroup.add_mem _ hf_sub ⟨g₀, rfl⟩
      · exact ih f fun q hq hkq =>
          hf q hq (lt_of_le_of_ne (Nat.succ_le_of_lt hkq) fun heq => hp (heq ▸ hq))
  intro f
  rcases f with ⟨toFun, supportTrunc⟩
  refine Trunc.induction_on supportTrunc fun ⟨s, hs⟩ => ?_
  let genNat : HeightOneSpectrum ℤ → ℕ :=
    fun w => (Submodule.IsPrincipal.generator w.asIdeal).natAbs
  refine h_bounded (s.map genNat).sum ⟨toFun, Trunc.mk ⟨s, hs⟩⟩ fun q hq hMq => ?_
  rcases hs (intPrimeSpectrum q hq) with hmem | hz
  · exfalso
    have hgen_eq : genNat (intPrimeSpectrum q hq) = q := by
      have hspan : Ideal.span {Submodule.IsPrincipal.generator (intPrimeSpectrum q hq).asIdeal} =
          Ideal.span {(q : ℤ)} :=
        Submodule.IsPrincipal.span_singleton_generator (intPrimeSpectrum q hq).asIdeal
      simpa [genNat] using Int.associated_iff_natAbs.mp
        (Ideal.span_singleton_eq_span_singleton.mp hspan)
    exact not_lt_of_ge (hgen_eq ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem genNat hmem)) hMq
  · exact hz

/-- **Tate's Isomorphism $K_2^{\mathrm{tame}}(\mathbb{Z}) \simeq \mathbb{Z}/2\mathbb{Z}$**. -/
@[expose]
def ratTameKernelAddEquivZModTwo (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (hgen : AddSubgroup.closure { g : G | ∃ a b : Additive ℚˣ, σ a b = g } = ⊤)
    (bdry : G →+ (Π₀ v : HeightOneSpectrum ℤ, Additive (ℤ ⧸ v.asIdeal)ˣ))
    (hbdry : ∀ a b : Additive ℚˣ, bdry (σ a b) = globalTameBoundaryHom ℤ ℚ a b)
    (ε : G →+ ZMod 2)
    (hε : ∀ a b : Additive ℚˣ, ε (σ a b) = realSignSteinbergHom a b) :
    bdry.ker ≃+ ZMod 2 where
  toFun x := ε x.1
  invFun c :=
    ⟨c.val • σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul (-1 : ℚˣ)), by
      rw [AddMonoidHom.mem_ker, map_nsmul, hbdry, globalTameBoundaryHom_int_neg_one_neg_one,
        nsmul_zero]⟩
  left_inv x := Subtype.ext (by
    have hx_mem : x.1 ∈ AddSubgroup.zmultiples
        (σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul (-1 : ℚˣ))) := by
      rw [← ratTameBoundary_ker_eq_zmultiples σ hσ hgen bdry hbdry]
      exact x.2
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx_mem
    let c₀ := σ (Additive.ofMul (-1 : ℚˣ)) (Additive.ofMul (-1 : ℚˣ))
    have hc2 : (2 : ℤ) • c₀ = 0 := by
      rw [two_zsmul, ← two_nsmul]
      exact steinberg_two_nsmul_neg_one_right σ (-1)
    have hε_c : ε c₀ = 1 := by simp [c₀, hε]
    have hmod : k • c₀ = (k % 2) • c₀ := by
      have hdiv : (k / 2) * 2 + k % 2 = k := by omega
      conv_lhs => rw [← hdiv]
      rw [add_zsmul, mul_zsmul, hc2, smul_zero, zero_add]
    rcases Int.emod_two_eq_zero_or_one k with hm0 | hm1
    · have hx0 : x.1 = 0 := by rw [← hk, hmod, hm0, zero_zsmul]
      simp [hx0]
    · have hx1 : x.1 = c₀ := by rw [← hk, hmod, hm1, one_zsmul]
      change (ε x.1).val • c₀ = x.1
      rw [hx1, hε_c, ZMod.val_one, one_nsmul])
  right_inv c := by
    simp only [map_nsmul, hε, realSignSteinbergHom_neg_one_neg_one, nsmul_eq_mul, mul_one]
    exact ZMod.natCast_zmod_val c
  map_add' x y := map_add ε x.1 y.1

private lemma tame_isUnit_two_padicInt (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    IsUnit (2 : ℤ_[ℓ]) := by
  rw [PadicInt.isUnit_iff]
  exact PadicInt.norm_intCast_eq_one_iff.mpr (Nat.isCoprime_iff_coprime.mpr
    ((Nat.coprime_primes Nat.prime_two (Fact.out : ℓ.Prime)).mpr hℓ.symm))

/-- **Tate's Odd-Prime `ℤ_ℓ`-Tame Kernel Vanishing (`Subsingleton` form)**. -/
theorem ratTameKernelTensorPadicIntSubsingleton (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (hgen : AddSubgroup.closure { g : G | ∃ a b : Additive ℚˣ, σ a b = g } = ⊤)
    (bdry : G →+ (Π₀ v : HeightOneSpectrum ℤ, Additive (ℤ ⧸ v.asIdeal)ˣ))
    (hbdry : ∀ a b : Additive ℚˣ, bdry (σ a b) = globalTameBoundaryHom ℤ ℚ a b)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    Subsingleton (TensorProduct ℤ bdry.ker ℤ_[ℓ]) := by
  obtain ⟨u, hu⟩ := tame_isUnit_two_padicInt ℓ hℓ
  refine (subsingleton_iff_forall_eq 0).mpr fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul x c =>
    have hx2 : (2 : ℤ) • x = 0 := Subtype.ext (by
      change ((2 : ℤ) • x : bdry.ker).1 = 0
      rw [AddSubgroup.coe_zsmul, two_zsmul, ← two_nsmul]
      exact two_nsmul_eq_zero_of_mem_ratTameBoundary_ker σ hσ hgen bdry hbdry x.2)
    have h2u : (2 : ℤ_[ℓ]) * (↑u⁻¹ : ℤ_[ℓ]) = 1 := by simp [← hu]
    have hc_eq : c = (2 : ℤ) • ((↑u⁻¹ : ℤ_[ℓ]) * c) := by
      rw [zsmul_eq_mul, Int.cast_ofNat, ← mul_assoc, h2u, one_mul]
    calc x ⊗ₜ[ℤ] c = x ⊗ₜ[ℤ] ((2 : ℤ) • ((↑u⁻¹ : ℤ_[ℓ]) * c)) := by rw [← hc_eq]
      _ = (2 : ℤ) • (x ⊗ₜ[ℤ] ((↑u⁻¹ : ℤ_[ℓ]) * c)) := TensorProduct.tmul_smul (2 : ℤ) x _
      _ = ((2 : ℤ) • x) ⊗ₜ[ℤ] ((↑u⁻¹ : ℤ_[ℓ]) * c) := (TensorProduct.smul_tmul' _ _ _).symm
      _ = 0 := by rw [hx2, TensorProduct.zero_tmul]
  | add t₁ t₂ ih₁ ih₂ => rw [ih₁, ih₂, add_zero]

/-- **Tate's Odd-Prime `ℤ_ℓ`-Tame Kernel Vanishing (`LinearEquiv` form)**:
For every odd prime `ℓ ≠ 2`, `bdry.ker ⊗[ℤ] ℤ_[ℓ] ≃ₗ[ℤ] PUnit`. -/
@[expose]
def ratTameKernelTensorPadicIntLinearEquivZero (σ : Additive ℚˣ →+ Additive ℚˣ →+ G)
    (hσ : ∀ a b : ℚˣ, (a : ℚ) + (b : ℚ) = 1 → σ (Additive.ofMul a) (Additive.ofMul b) = 0)
    (hgen : AddSubgroup.closure { g : G | ∃ a b : Additive ℚˣ, σ a b = g } = ⊤)
    (bdry : G →+ (Π₀ v : HeightOneSpectrum ℤ, Additive (ℤ ⧸ v.asIdeal)ˣ))
    (hbdry : ∀ a b : Additive ℚˣ, bdry (σ a b) = globalTameBoundaryHom ℤ ℚ a b)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    TensorProduct ℤ bdry.ker ℤ_[ℓ] ≃ₗ[ℤ] PUnit where
  toFun _ := PUnit.unit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun _ := 0
  left_inv x :=
    @Subsingleton.elim _ (ratTameKernelTensorPadicIntSubsingleton σ hσ hgen bdry hbdry ℓ hℓ) 0 x
  right_inv u := Subsingleton.elim _ u

end MilnorPrimeFiltration

end PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
